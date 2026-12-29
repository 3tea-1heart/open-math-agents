import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1

-- Higher-genus Zieve three-branch-point conjecture (h >= 2, min(r) = 2, a = (p, q, 1^s))
-- Credit: @pokemonlover1234
--
-- Proves realizability of all admissible triples (a, b, c) with genus h >= 2, degree d >= 11,
-- a = (p, q, 1^s) where 4 <= p <= q and s >= 1, and min(r) = 2 (neither b nor c is 1-heavy
-- and not both lie in {w, w-1} after erasing one 1).
--
-- Strategy:
-- 1. Primary engine (GC_p): split along f1 = p using gc_master_avoid11 and higher-genus gluing
-- gc_glue_both_hg. The step condition holds unconditionally from not-SP1 and head-super-crossing;
-- the midpoint condition holds unconditionally; and an interval dichotomy eliminates all cases
-- except hi = 0, single-point parity skips lo = hi = T, or tight left endpoints (p <= 9).
-- 2. HI0 engine (p even, 4 <= p <= 2h - 2, hi = 0): attach a direct-sum handle via cross_lift_handle_2.
-- 3. Parity-skip and small-p engines (non-K1): resolve lo = hi = T via r2_lift_opWB (or symmetric),
-- and close p in {4, 5, 6} with bounded max parts via explicit opWB and leaf witnesses.
-- 4. K1 family (c = (3, 2^c2, 1^m)): resolve parity skips and tight low endpoints via analytic
-- opWB/opWW/genus-0 edge lifts, plus a 1-swap cubic handle H_12 (Fin 12, +12 degree, +1 genus,
-- +{3^4} to b, +{2^6} to c) spliced onto concrete Base_11 (Fin 11) and double-self-edge Base_15
-- (Fin 15) base maps for the infinite exceptional subfamilies.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2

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

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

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

private lemma maxGapOk_dropLast {G : ℕ} {L : List ℕ} (h : maxGapOk G L) :
    maxGapOk G L.dropLast := by
  intro i hi
  have hlen : L.dropLast.length = L.length - 1 := List.length_dropLast
  have hi' : i + 1 < L.length := by omega
  have h1 : L.dropLast[i + 1] = L[i + 1] := List.getElem_dropLast (by omega)
  have h2 : L.dropLast[i] = L[i] := List.getElem_dropLast (by omega)
  rw [h1, h2]
  exact h i hi'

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

/-- Golden Crossing Lemma: for any sorted ascending list `L` with `L[0] = 1` and `k < L.length`,
    `minSum L (k + 1) ≤ maxSum L k + 1`. -/
private lemma minSum_succ_le_maxSum_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) (h0 : L[0]'(by omega) = 1) :
    minSum L (k + 1) ≤ maxSum L k + 1 := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    have ha : a = 1 := by simpa using h0
    subst ha
    have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin : minSum (1 :: t) (k + 1) = 1 + minSum t k := by
      simp [minSum]
    have hmax : maxSum (1 :: t) k = maxSum t k := by
      rw [maxSum, maxSum, List.length_cons]
      have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
      rw [hpos, List.drop_succ_cons]
    rw [hmin, hmax]
    have := minSum_le_maxSum ht_sort hk'
    omega

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

/-- If a sorted ascending list of positive integers has `L.length < L.sum`, then its top `k ≥ 1`
    elements sum to at least `k + 1`. -/
private lemma maxSum_ge_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) (hgt : L.length < L.sum) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    k + 1 ≤ maxSum L k := by
  have hne : L ≠ [] := by intro h; subst h; simp at hk1 hk; omega
  have hlast_ge2 : 2 ≤ L[L.length - 1]'(by omega) := by
    by_contra hle1
    have hall1 : ∀ x ∈ L, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hsort (show i ≤ L.length - 1 by omega) (by omega)
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le L hall1
    omega
  have hdrop : L.drop (L.length - k) =
      (L.drop (L.length - k)).dropLast ++ [L[L.length - 1]'(by omega)] := by
    have hdne : L.drop (L.length - k) ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    have hlast : (L.drop (L.length - k)).getLast hdne = L[L.length - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]
      congr 1; omega
    rw [← hlast, List.dropLast_append_getLast hdne]
  have hdl_len : ((L.drop (L.length - k)).dropLast).length = k - 1 := by
    rw [List.length_dropLast, List.length_drop]; omega
  have hdl_ge : k - 1 ≤ ((L.drop (L.length - k)).dropLast).sum := by
    have hpos_dl : ∀ x ∈ (L.drop (L.length - k)).dropLast, 1 ≤ x := fun x hx =>
      hpos x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    have hsum_ge : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_ge _ hpos_dl
    omega
  rw [maxSum, hdrop, List.sum_append, List.sum_singleton]
  omega

/-- `t`-ones-peeled bounds for a sorted ascending list `L` with `∀ x ∈ L, 1 ≤ x` and `t = L.count 1`. -/
private lemma sorted_split_ones {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) :
    ∃ R : List ℕ, L = List.replicate (L.count 1) 1 ++ R ∧
      R.Pairwise (· ≤ ·) ∧ (∀ x ∈ R, 2 ≤ x) := by
  induction L with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | cons a t ih =>
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (by simp [hx]); have ha_pos : 1 ≤ a := hpos a (by simp)
    by_cases ha1 : a = 1
    · subst ha1
      rcases ih ht_sort ht_pos with ⟨R, hR, hRsort, hR2⟩; refine ⟨R, ?_, hRsort, hR2⟩
      simp only [List.count_cons_self, List.replicate_succ, List.cons_append]
      exact congrArg (1 :: ·) hR
    · have ha2 : 2 ≤ a := by omega
      have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => by
        have := (List.pairwise_cons.mp hsort).1 x hx; omega
      have hcnt : (a :: t).count 1 = 0 := by
        rw [List.count_eq_zero]; intro hmem; rcases List.mem_cons.mp hmem with rfl | h1
        · omega
        · have := ht2 1 h1; omega
      refine ⟨a :: t, ?_, hsort, fun x hx => ?_⟩
      · rw [hcnt]; simp
      · rcases List.mem_cons.mp hx with rfl | h1
        · exact ha2
        · exact ht2 x h1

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

/-- Upper step bound: `maxSum L (k + 1) ≤ maxSum L k + w` when `∀ x ∈ L, x ≤ w`. -/
private lemma maxSum_succ_le_add_max {L : List ℕ} {k w : ℕ} (hk : k < L.length)
    (hle : ∀ x ∈ L, x ≤ w) : maxSum L (k + 1) ≤ maxSum L k + w := by
  have h1 := minSum_add_maxSum_compl L (by omega : L.length - (k + 1) ≤ L.length)
  have h2 := minSum_add_maxSum_compl L (by omega : L.length - k ≤ L.length)
  rw [Nat.sub_sub_self (by omega : k + 1 ≤ L.length)] at h1
  rw [Nat.sub_sub_self (by omega : k ≤ L.length)] at h2
  let i := L.length - (k + 1)
  change minSum L i + maxSum L (k + 1) = L.sum at h1
  have hi : i < L.length := by omega
  have htake : minSum L (i + 1) = minSum L i + L[i]'hi := by
    simp only [minSum, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
  have hlen_eq : L.length - k = i + 1 := by omega
  have hLi : L[i]'hi ≤ w := hle L[i] (List.getElem_mem hi)
  rw [hlen_eq, htake] at h2; omega

/-- If `A, B : List ℕ` have equal length, `A.sum = B.sum`, and `A[t] ≤ B[t]` pointwise,
    then `A[t] = B[t]` for every index `t`. -/
private lemma list_getElem_eq_of_sum_eq_le {A B : List ℕ} (hlen : A.length = B.length)
    (hsum : A.sum = B.sum) (hle : ∀ t (ht : t < A.length), A[t]'ht ≤ B[t]'(hlen ▸ ht)) :
    ∀ t (ht : t < A.length), A[t]'ht = B[t]'(hlen ▸ ht) := by
  induction A generalizing B with
  | nil => intro t ht; simp at ht
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (by simp)
      have hle' : ∀ t (ht : t < as.length), as[t]'ht ≤ bs[t]'(hlen' ▸ ht) :=
        fun t ht => hle (t + 1) (by simp; omega)
      have hsum_le : as.sum ≤ bs.sum := list_sum_le_of_getElem_le hlen' hle'
      simp only [List.sum_cons] at hsum
      have ha_eq : a = b := by omega
      have hsum' : as.sum = bs.sum := by omega
      intro t ht
      cases t with
      | zero => exact ha_eq
      | succ t' => exact ih hlen' hsum' hle' t' (by simpa using ht)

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

/-- Self-preserving cross handle lift: raises `(d, p, q, w, v)` to `(d + 2, p + 1, q + 1, w + 2, v + 2)`
    and genus `h → h + 1`. -/
private lemma cross_lift_handle_2 {d p q w v : ℕ} {br cr : Multiset ℕ}
    (_hpq : p + q ≤ d) (hr : HasR2Cross d p q (w ::ₘ br) (v ::ₘ cr) w v) :
    HasR2Cross (d + 2) (p + 1) (q + 1) ((w + 2) ::ₘ br) ((v + 2) ::ₘ cr) (w + 2) (v + 2) := by
  rcases hr with ⟨x, y, z, g₁, g₂, e₁, e₂, hxyz, htr, hfx, hfy, hfz,
    hg₁, hg₂, hng, he₁, hxe₁, he₂, hxe₂⟩
  have hox_e1 : oL x (y e₁) = p := (oL_of_sameCycle hxe₁).symm.trans hg₁
  have hox_e2 : oL x (y e₂) = q := (oL_of_sameCycle hxe₂).symm.trans hg₂
  have he12_ne : e₁ ≠ e₂ := fun h => by
    subst h; exact hng (hxe₁.trans hxe₂.symm)
  rcases lift_opW hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, hz1_succ⟩
  set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
  set y₁ := ext0 y * swap e₁.succ (0 : Fin (d + 1))
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hox_e1, hfx] at hfx₁
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = (w + 1) ::ₘ br := by
    rw [he₁, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
  have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
  have hy1_e2 : y₁ e₂.succ = (y e₂).succ := by
    show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
    rw [swap_apply_of_ne_of_ne (fun h => he12_ne (Fin.succ_injective _ h).symm) (Fin.succ_ne_zero e₂), ext0_succ]
  have hnx1_e12 : ¬ (ext0 x).SameCycle (y e₁).succ (y e₂).succ := fun h =>
    hng (hxe₁.trans (((ext0_sameCycle_succ x (y e₁) (y e₂)).mp h).trans hxe₂.symm))
  have hnx1_0e2 : ¬ (ext0 x).SameCycle 0 (y e₂).succ := fun h =>
    ext0_not_sameCycle_zero x (y e₂) h.symm
  have hox1_ye2 : oL x₁ (y₁ e₂.succ) = q := by
    rw [hy1_e2, oL_mul_swap_other (ext0 x) hnx1_e12 hnx1_0e2, ext0_oL_succ, hox_e2]
  have hoz1_e2 : oL z₁ e₂.succ = v := (hz1_succ e₂).1.trans he₂
  have hox1_g1 : oL x₁ g₁.succ = p + 1 := by
    have h1 : x₁.SameCycle (y e₁).succ g₁.succ :=
      (sameCycle_mul_swap (ext0 x) hnx₁ g₁.succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y e₁) g₁).mpr hxe₁.symm))
    rw [← oL_of_sameCycle h1, oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hox_e1]
  have hx1_sc_g2_ye2 : x₁.SameCycle g₂.succ (y₁ e₂.succ) := by
    rw [hy1_e2]
    have hnx1_g2 : ¬ (ext0 x).SameCycle (y e₁).succ g₂.succ := fun h =>
      hng (hxe₁.trans ((ext0_sameCycle_succ x (y e₁) g₂).mp h))
    have hnx1_0g2 : ¬ (ext0 x).SameCycle 0 g₂.succ := fun h =>
      ext0_not_sameCycle_zero x g₂ h.symm
    exact (sameCycle_mul_swap_other (ext0 x) hnx1_g2 hnx1_0g2).mpr
      ((ext0_sameCycle_succ x g₂ (y e₂)).mpr hxe₂)
  have hnx1_g1g2 : ¬ x₁.SameCycle g₁.succ g₂.succ := fun h => by
    have h1 : x₁.SameCycle (y e₁).succ g₁.succ :=
      (sameCycle_mul_swap (ext0 x) hnx₁ g₁.succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y e₁) g₁).mpr hxe₁.symm))
    have h2 := (sameCycle_mul_swap (ext0 x) hnx₁ g₂.succ).mp (h1.trans h)
    rcases h2 with ha | hb
    · exact hng (hxe₁.trans ((ext0_sameCycle_succ x (y e₁) g₂).mp ha))
    · exact ext0_not_sameCycle_zero x g₂ hb.symm
  rcases lift_opB hxyz₁ htr₁ e₂.succ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_0, hz2_0, hz2_sc0, hz2_other, _, hy2_succ⟩
  set x₂ := ext0 x₁ * swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
  set y₂ := ext0 y₁
  set z₂ := swap e₂.succ.succ (0 : Fin (d + 2)) * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (p + 1) ::ₘ (q + 1) ::ₘ Multiset.replicate (d + 2 - (p + 1) - (q + 1)) 1 := by
    rw [hox1_ye2, hfx₁_eq] at hfx₂
    rw [show d + 2 - (p + 1) - (q + 1) = d - p - q by omega]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ (w + 1) ::ₘ br := by
    rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ (v + 1) ::ₘ cr := by
    rw [hoz1_e2, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
  have hz2_p1 := hz2_other (0 : Fin (d + 1)) hnz₁
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz2_p1.2 (hz2_sc0.trans hsc.symm)
  have hy2_p1 : oL y₂ p₁ = w + 1 := by rw [(hy2_succ 0).1, hy1_0, he₁]
  have hz2_p1_oL : oL z₂ p₁ = 1 := by rw [hz2_p1.1, hz1_0]
  have hz2_p2_oL : oL z₂ p₂ = v + 1 := by rw [hz2_0, hoz1_e2]
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = (w + 2) ::ₘ br := by
    rw [hy2_p1, hy2_0, hfy₂_eq] at hfy₃
    have hpair : ({w + 1, 1} : Multiset ℕ) = {w + 1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = (v + 2) ::ₘ cr := by
    rw [hz2_p1_oL, hz2_p2_oL, hfz₂_eq] at hfz₃
    have hpair : ({1, v + 1} : Multiset ℕ) = {1} + {v + 1} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 1 + (v + 1) = v + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hnx₂ : ¬ (ext0 x₁).SameCycle (y₁ e₂.succ).succ 0 := ext0_not_sameCycle_zero x₁ (y₁ e₂.succ)
  have hnx2_ye2_g1 : ¬ (ext0 x₁).SameCycle (y₁ e₂.succ).succ g₁.succ.succ := fun h =>
    hnx1_g1g2 ((hx1_sc_g2_ye2.trans ((ext0_sameCycle_succ x₁ (y₁ e₂.succ) g₁.succ).mp h)).symm)
  have hnx2_0_g1 : ¬ (ext0 x₁).SameCycle 0 g₁.succ.succ := fun h =>
    ext0_not_sameCycle_zero x₁ g₁.succ h.symm
  have hox2_g1 : oL x₂ g₁.succ.succ = p + 1 := by
    rw [oL_mul_swap_other (ext0 x₁) hnx2_ye2_g1 hnx2_0_g1, ext0_oL_succ, hox1_g1]
  have hx2_sc_g2_0 : x₂.SameCycle g₂.succ.succ 0 := by
    have h1 : x₂.SameCycle (y₁ e₂.succ).succ g₂.succ.succ :=
      (sameCycle_mul_swap (ext0 x₁) hnx₂ g₂.succ.succ).mpr
        (Or.inl ((ext0_sameCycle_succ x₁ (y₁ e₂.succ) g₂.succ).mpr hx1_sc_g2_ye2.symm))
    have h2 : x₂.SameCycle (y₁ e₂.succ).succ 0 :=
      (sameCycle_mul_swap (ext0 x₁) hnx₂ 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans h2
  have hox2_g2 : oL x₂ g₂.succ.succ = q + 1 := by
    have h1 : x₂.SameCycle (y₁ e₂.succ).succ g₂.succ.succ :=
      (sameCycle_mul_swap (ext0 x₁) hnx₂ g₂.succ.succ).mpr
        (Or.inl ((ext0_sameCycle_succ x₁ (y₁ e₂.succ) g₂.succ).mpr hx1_sc_g2_ye2.symm))
    rw [← oL_of_sameCycle h1, oL_mul_swap_left (ext0 x₁) hnx₂, ext0_oL_succ, ext0_oL_zero, hox1_ye2]
  have hnx2_g1g2 : ¬ x₂.SameCycle g₁.succ.succ g₂.succ.succ := fun h => by
    have hsc := (sameCycle_mul_swap_other (ext0 x₁) hnx2_ye2_g1 hnx2_0_g1).mp h
    exact hnx1_g1g2 ((ext0_sameCycle_succ x₁ g₁.succ g₂.succ).mp hsc)
  have hy3_p2 : (y₂ * swap p₁ p₂) p₂ = (y e₁).succ.succ := by
    simp only [y₂, y₁, p₁, p₂, Perm.mul_apply, swap_apply_right, ext0_succ]
  have hy3_p1 : (y₂ * swap p₁ p₂) p₁ = 0 := by
    simp only [y₂, p₁, p₂, Perm.mul_apply, swap_apply_left, ext0_zero]
  have hx2_g1_yp2 : x₂.SameCycle g₁.succ.succ ((y₂ * swap p₁ p₂) p₂) := by
    rw [hy3_p2]
    refine (sameCycle_mul_swap_other (ext0 x₁) hnx2_ye2_g1 hnx2_0_g1).mpr ?_
    refine (ext0_sameCycle_succ x₁ g₁.succ (y e₁).succ).mpr ?_
    have h1 : x₁.SameCycle (y e₁).succ g₁.succ :=
      (sameCycle_mul_swap (ext0 x) hnx₁ g₁.succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y e₁) g₁).mpr hxe₁.symm))
    exact h1.symm
  have hoy3_p2 : oL (y₂ * swap p₁ p₂) p₂ = w + 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hy2_p1, hy2_0]
  have hoz3_p1 : oL (swap p₁ p₂ * z₂) p₁ = v + 2 := by
    rw [oL_swap_mul_left z₂ hnz₂, hz2_p1_oL, hz2_p2_oL]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, g₁.succ.succ, g₂.succ.succ, p₂, p₁,
    hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq, hox2_g1, hox2_g2, hnx2_g1g2,
    hoy3_p2, hx2_g1_yp2, hoz3_p1, by rw [hy3_p1]; exact hx2_sc_g2_0⟩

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

/-- Generic `E2_WW` lift (`lift_opW` on `wa ∈ M₁` and `lift_opW` on `wb ∈ M₂`, glued at
    `(w₁, v₁) + (w₂, v₂)` and genus-raised via `raise_genus_merge_yz`), raising
    `(p₀, q₀) → (p₀ + 1, q₀ + 1)`, merging `(wa, wb) → wa + wb + 2` in `y`, adding `2` to `z`,
    and raising `h₁ + h₂ → h₁ + h₂ + 1`. -/
private lemma r2_lift_opWW {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa wb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ wb ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + wb + 2) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ 2 ::ₘ (c₁' + c₂') ∧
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
  have hfz₁'_eq : fullCycleType z₁' = 1 ::ₘ v₁ ::ₘ c₁' := by rw [hfz₁', hfz₁, multiset_add_singleton]
  have hy1'_u1 : oL y₁' u₁.succ = w₁ := (hy1'_other u₁ hny_eau).1.trans hyu₁
  have hny1'_0u1 : ¬ y₁'.SameCycle 0 u₁.succ := fun h => (hy1'_other u₁ hny_eau).2 (hy1'_sc0.trans h)
  have hz1'_u1 : oL z₁' u₁.succ = v₁ := (hz1'_succ u₁).1.trans hzu₁
  have hnz1'_u10 : ¬ z₁'.SameCycle u₁.succ 0 := ext0_not_sameCycle_zero z₁ u₁
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₂ ▸ Multiset.mem_cons_self q₀ _) with ⟨g₂, hg₂⟩
  rcases exists_other_elem_of_fullCycleType y₂ u₂ (by rw [hyu₂, hfy₂]) with ⟨ub, hny_ub, hub⟩
  rcases exists_face_dart_y_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ ub with ⟨eb, heb_y, heb_x⟩
  have hoeb_y : oL y₂ eb = wb := (oL_of_sameCycle heb_y).symm.trans hub
  have hoeb_x : oL x₂ (y₂ eb) = q₀ := (oL_of_sameCycle heb_x).symm.trans hg₂
  have hny_ebu : ¬ y₂.SameCycle eb u₂ := fun h => hny_ub (heb_y.trans h).symm
  rcases lift_opW hxyz₂ htr₂ eb with
    ⟨hxyz₂', htr₂', hfx₂', hfy₂', hfz₂', hy2'_0, hz2'_0, hy2'_sc0, hy2'_other, _, hz2'_succ⟩
  set x₂' := ext0 x₂ * swap (y₂ eb).succ (0 : Fin (d₂ + 1))
  set y₂' := ext0 y₂ * swap eb.succ (0 : Fin (d₂ + 1))
  set z₂' := ext0 z₂
  have hfx₂'_eq : fullCycleType x₂' = (q₀ + 1) ::ₘ Multiset.replicate (d₂ - q₀) 1 := by
    rw [hoeb_x, hfx₂] at hfx₂'
    exact add_right_cancel (by rw [hfx₂']; simp only [← Multiset.singleton_add]; abel)
  have hfy₂'_eq : fullCycleType y₂' = w₂ ::ₘ (wb + 1) ::ₘ b₂' := by
    rw [hoeb_y, hfy₂] at hfy₂'
    exact add_right_cancel (by rw [hfy₂']; simp only [← Multiset.singleton_add]; abel)
  have hfz₂'_eq : fullCycleType z₂' = 1 ::ₘ v₂ ::ₘ c₂' := by rw [hfz₂', hfz₂, multiset_add_singleton]
  have hy2'_u2 : oL y₂' u₂.succ = w₂ := (hy2'_other u₂ hny_ebu).1.trans hyu₂
  have hny2'_0u2 : ¬ y₂'.SameCycle 0 u₂.succ := fun h => (hy2'_other u₂ hny_ebu).2 (hy2'_sc0.trans h)
  have hz2'_u2 : oL z₂' u₂.succ = v₂ := (hz2'_succ u₂).1.trans hzu₂
  have hnz2'_u20 : ¬ z₂'.SameCycle u₂.succ 0 := ext0_not_sameCycle_zero z₂ u₂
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
  have hfy₃ : fullCycleType y₃ = (w₁ + w₂) ::ₘ (wa + 1) ::ₘ (wb + 1) ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁' y₂') (permSum_not_sameCycle_lr y₁' y₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hy1'_u1, hy2'_u2, permSum_fullCycleType, hfy₁'_eq, hfy₂'_eq] at hm
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃ : fullCycleType z₃ = (v₁ + v₂) ::ₘ 1 ::ₘ 1 ::ₘ (c₁' + c₂') := by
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
    hny2'_0u2 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h).symm
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h =>
    hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h =>
    hnz2'_u20 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h)
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]
    exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]
    exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = wb + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0, hoeb_y]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (w₁ + w₂) ::ₘ (wa + wb + 2) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, wb + 1} : Multiset ℕ) = {wa + 1} + {wb + 1} := rfl
    rw [hpair, show wa + 1 + (wb + 1) = wa + wb + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = (v₁ + v₂) ::ₘ 2 ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfz₄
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

/-- Glue a valid `avoid11` split with BOTH sides higher-genus (`1 ≤ h₁`, `1 ≤ h₂`),
    returning a `HasR2Cross` witness. -/
private lemma gc_glue_both_hg {d d₁ p q h₁ h₂ w v : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ} {w₁ w₂ v₁ v₂ : ℕ}
    (hh1 : 1 ≤ h₁) (hh2 : 1 ≤ h₂) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hd1 : p ≤ d₁) (hd2 : q ≤ d - d₁) (hd1_le : d₁ ≤ d)
    (hw1 : 1 ≤ w₁) (hw2 : 1 ≤ w₂) (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂)
    (hwv1 : 3 ≤ w₁ + v₁) (hwv2 : 3 ≤ w₂ + v₂)
    (hb1p : ∀ x ∈ b₁, 1 ≤ x) (hb2p : ∀ x ∈ b₂, 1 ≤ x)
    (hc1p : ∀ y ∈ c₁, 1 ≤ y) (hc2p : ∀ y ∈ c₂, 1 ≤ y)
    (hb1s : w₁ + b₁.sum = d₁) (hc1s : v₁ + c₁.sum = d₁)
    (hb2s : w₂ + b₂.sum = d - d₁) (hc2s : v₂ + c₂.sum = d - d₁)
    (hw : w₁ + w₂ = w) (hv : v₁ + v₂ = v)
    (hrh1 : (w₁ ::ₘ b₁).card + (v₁ ::ₘ c₁).card + 2 * h₁ = p + 1)
    (hrh2 : (w₂ ::ₘ b₂).card + (v₂ ::ₘ c₂).card + 2 * h₂ = q + 1) :
    HasR2Cross d p q (w ::ₘ (b₁ + b₂)) (v ::ₘ (c₁ + c₂)) w v := by
  have ht₁ := hasR1Edge_universal hh1 hp2 hd1 hw1 hv1 hwv1 hb1p hc1p hb1s hc1s hrh1
  have ht₂ := hasR1Edge_universal hh2 hq2 hd2 hw2 hv2 hwv2 hb2p hc2p hb2s hc2s hrh2
  have hcr := glue_2edge_r1_cross (by omega) hd1 (by omega) hd2 ht₁ ht₂
  rw [hw, hv] at hcr
  exact hasR2Cross_cast (by omega) rfl rfl hcr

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

/-- Exact period and orbit characterization of `oL p u` on `Fin d`. -/
private lemma oL_pow_spec {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    (p ^ oL p u) u = u ∧
    (∀ k : ℕ, (p ^ k) u = u → oL p u ∣ k) ∧
    (∀ i j : ℕ, i < oL p u → j < oL p u → (p ^ i) u = (p ^ j) u → i = j) ∧
    orbSet p u = (Finset.range (oL p u)).image (fun i => (p ^ i) u) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (p ^ n) u = u := by
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => (p ^ i.val) u)
      (by simp) with ⟨i, j, hij, heq⟩
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · refine ⟨j.val - i.val, by omega, (p ^ i.val).injective ?_⟩
      rw [← Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
      exact heq.symm
    · refine ⟨i.val - j.val, by omega, (p ^ j.val).injective ?_⟩
      rw [← Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
      exact heq
  let per := Nat.find hex
  have hper : 0 < per ∧ (p ^ per) u = u := Nat.find_spec hex
  have hmin : ∀ k < per, ¬ (0 < k ∧ (p ^ k) u = u) := fun k hk => Nat.find_min hex hk
  have hpow_mul : ∀ q : ℕ, (p ^ (per * q)) u = u := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_add, Perm.mul_apply, ih, hper.2]
  have hpow_mod : ∀ n : ℕ, (p ^ n) u = (p ^ (n % per)) u := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n per, pow_add, Perm.mul_apply, hpow_mul]
  have hinj : ∀ i j : ℕ, i < per → j < per → (p ^ i) u = (p ^ j) u → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (p ^ (j - i)) u = u := (p ^ i).injective (by
        rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]; exact heq.symm)
      exact hmin (j - i) (by omega) ⟨by omega, h1⟩
    · have h1 : (p ^ (i - j)) u = u := (p ^ j).injective (by
        rw [← Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]; exact heq)
      exact hmin (i - j) (by omega) ⟨by omega, h1⟩
  have hzpow : ∀ z : ℤ, ∃ i < per, (p ^ z) u = (p ^ i) u := by
    intro z; induction z using Int.induction_on with
    | zero => exact ⟨0, hper.1, rfl⟩
    | succ z ih =>
      rcases ih with ⟨i, hi, heq⟩
      rw [show (z : ℤ) + 1 = 1 + (z : ℤ) by omega, zpow_add, zpow_one, Perm.mul_apply, heq]
      by_cases hlt : i + 1 < per
      · exact ⟨i + 1, hlt, by rw [pow_succ', Perm.mul_apply]⟩
      · refine ⟨0, hper.1, ?_⟩
        have h1 : i + 1 = per := by omega
        rw [← Perm.mul_apply, ← pow_succ', h1, hper.2]; rfl
    | pred z ih =>
      rcases ih with ⟨i, hi, heq⟩
      rw [show -(z : ℤ) - 1 = (-1 : ℤ) + -(z : ℤ) by omega, zpow_add, zpow_neg_one, Perm.mul_apply, heq]
      cases i with
      | zero =>
        refine ⟨per - 1, by omega, p.injective ?_⟩
        rw [perm_apply_inv, ← Perm.mul_apply, ← pow_succ', show per - 1 + 1 = per by omega, hper.2]; rfl
      | succ i' =>
        refine ⟨i', by omega, p.injective ?_⟩
        rw [perm_apply_inv, ← Perm.mul_apply, ← pow_succ']
  have horb : orbSet p u = (Finset.range per).image (fun i => (p ^ i) u) := by
    refine Finset.ext fun v => ?_
    simp only [mem_orbSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨z, rfl⟩; rcases hzpow z with ⟨i, hi, heq⟩; exact ⟨i, hi, heq.symm⟩
    · rintro ⟨i, _, rfl⟩; exact ⟨(i : ℤ), by simp⟩
  have hcard : oL p u = per := by
    rw [oL, horb, Finset.card_image_of_injOn (fun a ha b hb hab =>
      hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab), Finset.card_range]
  rw [hcard]
  refine ⟨hper.2, fun k hk => ?_, hinj, horb⟩
  rw [hpow_mod] at hk
  by_contra hnd
  have hpos : 0 < k % per := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  exact hmin (k % per) (Nat.mod_lt k hper.1) ⟨hpos, hk⟩

/-- Pre-insertion mirror of `lift_opB`: inserts `0` BEFORE `u.succ` on `x` (`x' 0 = u.succ`),
    fixes `0` on `y`, and inserts `0` into `u`'s `z`-cycle (`z' = ext0 z * swap u.succ 0`). -/
private lemma lift_opB_prev {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x
    let y' := ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u} = fullCycleType x + {oL x u + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    x' 0 = u.succ ∧ y' 0 = 0 ∧ oL x' 0 = oL x u + 1 ∧ oL y' u.succ = oL y u := by
  intro t x' y' z'
  have hxyz' : x' * y' * z' = 1 := by
    have h0 : ext0 x * ext0 y * ext0 z = 1 := by
      rw [← ext0_mul, ← ext0_mul, hxyz, ext0_one]
    calc x' * y' * z' = t * (ext0 x * ext0 y * ext0 z) * t := by dsimp only [x', y', z']; group
      _ = t * 1 * t := by rw [h0]
      _ = 1 := by simp [t]
  have hns_x : ¬ (ext0 x).SameCycle u.succ 0 := ext0_not_sameCycle_zero x u
  have hns_z : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx' : fullCycleType x' + {oL x u} = fullCycleType x + {oL x u + 1} := by
    have hm := fullCycleType_swap_mul (ext0 x) hns_x
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at hm
    exact add_right_cancel (b := {1}) (by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢
      calc (fullCycleType x' + {oL x u}) + {1}
          = fullCycleType x' + ({oL x u} + {1}) := by abel
        _ = fullCycleType x + {1} + {oL x u + 1} := hm
        _ = (fullCycleType x + {oL x u + 1}) + {1} := by abel)
  have hfz' : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have hm := fullCycleType_mul_swap (ext0 z) hns_z
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at hm
    exact add_right_cancel (b := {1}) (by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢
      calc (fullCycleType z' + {oL z u}) + {1}
          = fullCycleType z' + ({oL z u} + {1}) := by abel
        _ = fullCycleType z + {1} + {oL z u + 1} := hm
        _ = (fullCycleType z + {oL z u + 1}) + {1} := by abel)
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_xy hxyz']
    rw [transitive_iff_xy hxyz] at htr
    set H := Subgroup.closure ({x', y'} : Set (Perm (Fin (m + 1))))
    have hxH : x' ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y' ∈ H := Subgroup.subset_closure (by simp)
    have h0u : x' 0 = u.succ := by simp [x', t, ext0_zero]
    have hstep_x : ∀ a : Fin m, ∃ g ∈ H, g a.succ = (x a).succ := by
      intro a
      by_cases hxa : x a = u
      · exact ⟨x' * x', H.mul_mem hxH hxH, by
          simp [Perm.mul_apply, x', t, ext0_succ, hxa, ext0_zero]⟩
      · exact ⟨x', hxH, by
          simp [x', Perm.mul_apply, ext0_succ, t,
            swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hxa) (Fin.succ_ne_zero _)]⟩
    have hreach : ∀ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g' ∈ H, g' a.succ = (g a).succ := by
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ a : Fin m, ∃ g' ∈ H, g' a.succ = (g a).succ)
        ?_ ?_ ?_ ?_ hg
      · intro s hs a; rcases hs with rfl | rfl
        · exact hstep_x a
        · exact ⟨y', hyH, by simp [y', ext0_succ]⟩
      · intro a; exact ⟨1, H.one_mem, rfl⟩
      · intro g1 g2 _ _ ih1 ih2 a
        rcases ih2 a with ⟨h2, hh2, eh2⟩
        rcases ih1 (g2 a) with ⟨h1, hh1, eh1⟩
        exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp [Perm.mul_apply, eh2, eh1]⟩
      · intro g1 _ ih a
        rcases ih (g1⁻¹ a) with ⟨h1, hh1, eh1⟩
        exact ⟨h1⁻¹, H.inv_mem hh1, by
          have : h1 (g1⁻¹ a).succ = a.succ := by simpa using eh1
          rw [← this, perm_inv_apply]⟩
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨1, H.one_mem, rfl⟩
      | succ j =>
        rcases htr u j with ⟨g, hg, hgu⟩
        rcases hreach g hg u with ⟨g', hg', hgu'⟩
        exact ⟨g' * x', H.mul_mem hg' hxH, by simp [Perm.mul_apply, h0u, hgu', hgu]⟩
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rcases htr i u with ⟨g, hg, hgi⟩
        rcases hreach g hg i with ⟨g', hg', hgi'⟩
        exact ⟨x'⁻¹ * g', H.mul_mem (H.inv_mem hxH) hg', by
          simp [Perm.mul_apply, hgi', hgi, ← h0u]⟩
      | succ j =>
        rcases htr i j with ⟨g, hg, hgi⟩
        rcases hreach g hg i with ⟨g', hg', hgi'⟩
        exact ⟨g', hg', hgi'.trans (congrArg Fin.succ hgi)⟩
  refine ⟨hxyz', htr', hfx', ext0_fullCycleType y, hfz', by simp [x', t, ext0_zero], ext0_zero y,
    ?_, ext0_oL_succ y u⟩
  rw [show x' = swap 0 u.succ * ext0 x by simp [x', t, swap_comm],
    oL_swap_mul_left (ext0 x) (fun h => hns_x h.symm), ext0_oL_zero, ext0_oL_succ]; omega

/-- Helper for `glue_2y_opB`: exact cycle type of `permSum X1 X2 * (swap a b * swap c d_)`. -/
private lemma glue_2y_opB_x_cycle {n1 n2 p q s1 s2 : ℕ}
    (X1 : Perm (Fin n1)) (X2 : Perm (Fin n2)) (e1' z1' : Fin n1) (e2' z2' : Fin n2)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hne1 : e1' ≠ z1') (hne2 : e2' ≠ z2')
    (hX1e : X1 e1' = z1') (hX2z : X2 z2' = e2')
    (hoL1 : oL X1 z1' = p) (hoL2 : oL X2 z2' = q)
    (hfx1 : fullCycleType X1 = p ::ₘ Multiset.replicate s1 1)
    (hfx2 : fullCycleType X2 = q ::ₘ Multiset.replicate s2 1) :
    let a : Fin (n1 + n2) := finSumFinEquiv (Sum.inl e1')
    let c : Fin (n1 + n2) := finSumFinEquiv (Sum.inl z1')
    let b : Fin (n1 + n2) := finSumFinEquiv (Sum.inr z2')
    let d_ : Fin (n1 + n2) := finSumFinEquiv (Sum.inr e2')
    fullCycleType (permSum X1 X2 * (swap a b * swap c d_)) =
      p ::ₘ q ::ₘ Multiset.replicate (s1 + s2) 1 := by
  intro a c b d_
  have hab : a ≠ b := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hac : a ≠ c := fun h => by have := finSumFinEquiv.injective h; simp [hne1] at this
  have had : a ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbd : b ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp [hne2.symm] at this
  have hcd : c ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  set σ : Perm (Fin (n1 + n2)) := swap a b * swap c d_
  set X0 := permSum X1 X2
  set Xm := X0 * swap a b
  set X := X0 * σ
  have hoL_X1_e : oL X1 e1' = p := by
    rw [← oL_of_sameCycle (show X1.SameCycle e1' z1' from ⟨1, by simpa using hX1e⟩).symm, hoL1]
  have hns_ab : ¬ X0.SameCycle a b := permSum_not_sameCycle_lr X1 X2 e1' z2'
  have hm1 := fullCycleType_mul_swap X0 hns_ab
  rw [permSum_fullCycleType, hfx1, hfx2,
    permSum_oL_inl X1 X2 e1', permSum_oL_inr X1 X2 z2', hoL_X1_e, hoL2] at hm1
  have hFXm : fullCycleType Xm = (p + q) ::ₘ Multiset.replicate (s1 + s2) 1 :=
    add_right_cancel (b := {p, q}) (by
      dsimp only [Xm]
      rw [hm1, Multiset.replicate_add]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
  have hσa : σ a = b := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hac had, swap_apply_left]
  have hσb : σ b = a := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hbc hbd, swap_apply_right]
  have hσc : σ c = d_ := by
    simp only [σ, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hσd : σ d_ = c := by
    simp only [σ, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hXa : X a = d_ := by simp only [X, X0, Perm.mul_apply, hσa, b, d_, permSum_inr, hX2z]
  have hXb : X b = c := by simp only [X, X0, Perm.mul_apply, hσb, a, c, permSum_inl, hX1e]
  have hXc : X c = finSumFinEquiv (Sum.inr (X2 e2')) := by
    simp only [X, X0, Perm.mul_apply, hσc, d_, permSum_inr]
  have hXd : X d_ = finSumFinEquiv (Sum.inl (X1 z1')) := by
    simp only [X, X0, Perm.mul_apply, hσd, c, permSum_inl]
  have hX_other : ∀ u : Fin (n1 + n2), u ≠ a → u ≠ b → u ≠ c → u ≠ d_ → X u = X0 u := by
    intro u hua hub huc hud
    simp [X, X0, σ, Perm.mul_apply, swap_apply_of_ne_of_ne huc hud, swap_apply_of_ne_of_ne hua hub]
  rcases oL_pow_spec X1 z1' with ⟨hX1_pow, _, hX1_inj, _⟩
  rw [hoL1] at hX1_pow hX1_inj
  rcases oL_pow_spec X2 z2' with ⟨hX2_pow, _, hX2_inj, _⟩
  rw [hoL2] at hX2_pow hX2_inj
  have he1_pow : e1' = (X1 ^ (p - 1)) z1' := by
    apply X1.injective
    rw [hX1e, ← Perm.mul_apply, ← pow_succ', show p - 1 + 1 = p by omega, hX1_pow]
  have hpow_d : ∀ j : ℕ, 1 ≤ j → j < p → (X ^ j) d_ = finSumFinEquiv (Sum.inl ((X1 ^ j) z1')) := by
    intro j; induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hlt
      cases j with
      | zero => simpa using hXd
      | succ j' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_a : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ a := fun h => by
          have h1 : (X1 ^ (j' + 1)) z1' = (X1 ^ (p - 1)) z1' := by
            have := finSumFinEquiv.injective h; simpa [he1_pow] using this
          have := hX1_inj (j' + 1) (p - 1) (by omega) (by omega) h1; omega
        have hne_b : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ b := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_c : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ c := fun h => by
          have h1 : (X1 ^ (j' + 1)) z1' = (X1 ^ 0) z1' := by
            have := finSumFinEquiv.injective h; simpa using this
          have := hX1_inj (j' + 1) 0 (by omega) (by omega) h1; omega
        have hne_d : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ d_ := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        rw [hX_other _ hne_a hne_b hne_c hne_d]
        simp only [X0, permSum_inl]; congr 2; rw [← Perm.mul_apply, ← pow_succ']
  have hXp_d : (X ^ p) d_ = d_ := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ', Perm.mul_apply]
    rw [hpow_d (p - 1) (by omega) (by omega), ← he1_pow]
    exact hXa
  have hoL_X_d : oL X d_ = p := by
    rcases oL_pow_spec X d_ with ⟨hpow_m, hdvd_m, _, _⟩
    have hle := Nat.le_of_dvd (by omega) (hdvd_m p hXp_d)
    have hpos := oL_pos X d_
    by_contra hne
    have hlt : oL X d_ < p := by omega
    rw [hpow_d _ hpos hlt] at hpow_m
    have := finSumFinEquiv.injective hpow_m; simp at this
  have hpow_c : ∀ j : ℕ, 1 ≤ j → j < q → (X ^ j) c = finSumFinEquiv (Sum.inr ((X2 ^ (j + 1)) z2')) := by
    intro j; induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hlt
      cases j with
      | zero =>
        simp only [Nat.zero_add, pow_one, hXc, show 1 + 1 = 2 by rfl, pow_two, Perm.mul_apply, hX2z]
      | succ j' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_a : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ a := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_b : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ b := fun h => by
          have h1 : (X2 ^ (j' + 2)) z2' = (X2 ^ 0) z2' := by
            have := finSumFinEquiv.injective h; simpa using this
          have := hX2_inj (j' + 2) 0 (by omega) (by omega) h1; omega
        have hne_c : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ c := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_d : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ d_ := fun h => by
          have h1 : (X2 ^ (j' + 2)) z2' = (X2 ^ 1) z2' := by
            have := finSumFinEquiv.injective h; simpa [hX2z] using this
          have := hX2_inj (j' + 2) 1 (by omega) (by omega) h1; omega
        rw [hX_other _ hne_a hne_b hne_c hne_d]
        simp only [X0, permSum_inr]; congr 2; rw [← Perm.mul_apply, ← pow_succ']
  have hXq_c : (X ^ q) c = c := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq1, pow_succ', Perm.mul_apply]
    rw [hpow_c (q - 1) (by omega) (by omega), show q - 1 + 1 = q by omega, hX2_pow]
    exact hXb
  have hoL_X_c : oL X c = q := by
    rcases oL_pow_spec X c with ⟨hpow_m, hdvd_m, _, _⟩
    have hle := Nat.le_of_dvd (by omega) (hdvd_m q hXq_c)
    have hpos := oL_pos X c
    by_contra hne
    have hlt : oL X c < q := by omega
    rw [hpow_c _ hpos hlt] at hpow_m
    have := finSumFinEquiv.injective hpow_m; simp at this
  have hns_cd_X : ¬ X.SameCycle c d_ := by
    intro hsc
    have hmem : d_ ∈ orbSet X c := mem_orbSet.mpr hsc
    rw [(oL_pow_spec X c).2.2.2, hoL_X_c, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    have hjlt : j < q := Finset.mem_range.mp hj
    cases j with
    | zero => exact hcd hjeq
    | succ j' =>
      rw [hpow_c (j' + 1) (by omega) hjlt] at hjeq
      have h1 : (X2 ^ (j' + 2)) z2' = e2' := by
        have := finSumFinEquiv.injective hjeq; simpa using this
      by_cases hlt2 : j' + 2 < q
      · have := hX2_inj (j' + 2) 1 hlt2 (by omega) (by simpa [hX2z] using h1); omega
      · have heq2 : j' + 2 = q := by omega
        rw [heq2, hX2_pow] at h1
        exact hne2 h1.symm
  have hm2 := fullCycleType_mul_swap X hns_cd_X
  have hmul : X * swap c d_ = Xm := by simp [X, Xm, σ, mul_assoc]
  rw [hmul, hFXm, hoL_X_c, hoL_X_d] at hm2
  exact add_right_cancel (b := {p + q}) (by
    have hcomm : q + p = p + q := by omega
    rw [hcomm] at hm2
    rw [← hm2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)

/-- Helper for `glue_2y_opB`: transitivity of the two-swap disjoint-`z` glued triple. -/
private lemma glue_2y_opB_trans {n1 n2 : ℕ}
    {X1 Y1 Z1 : Perm (Fin n1)} {X2 Y2 Z2 : Perm (Fin n2)}
    {e1' z1' : Fin n1} {e2' z2' : Fin n2}
    (hne1 : e1' ≠ z1') (hne2 : e2' ≠ z2')
    (hXYZ1 : X1 * Y1 * Z1 = 1) (htr1 : Transitive X1 Y1 Z1)
    (hXYZ2 : X2 * Y2 * Z2 = 1) (htr2 : Transitive X2 Y2 Z2)
    (hX1e : X1 e1' = z1') (hX2z : X2 z2' = e2') (hY2z : Y2 z2' = z2') :
    let a : Fin (n1 + n2) := finSumFinEquiv (Sum.inl e1')
    let c : Fin (n1 + n2) := finSumFinEquiv (Sum.inl z1')
    let b : Fin (n1 + n2) := finSumFinEquiv (Sum.inr z2')
    let d_ : Fin (n1 + n2) := finSumFinEquiv (Sum.inr e2')
    let σ := swap a b * swap c d_
    Transitive (permSum X1 X2 * σ) (σ * permSum Y1 Y2) (permSum Z1 Z2) := by
  intro a c b d_ σ
  set X := permSum X1 X2 * σ
  set Y := σ * permSum Y1 Y2
  set Z := permSum Z1 Z2
  have hac : a ≠ c := fun h => by have := finSumFinEquiv.injective h; simp [hne1] at this
  have had : a ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbd : b ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp [hne2.symm] at this
  have hcomm_sw : swap a b * swap c d_ = swap c d_ * swap a b :=
    Equiv.Perm.Disjoint.commute (by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]
      intro x
      by_cases h1 : x = a
      · subst h1; right; exact swap_apply_of_ne_of_ne hac had
      · by_cases h2 : x = b
        · subst h2; right; exact swap_apply_of_ne_of_ne hbc hbd
        · left; exact swap_apply_of_ne_of_ne h1 h2)
  have hσ_sq : σ * σ = 1 := by
    calc σ * σ = swap a b * (swap c d_ * swap a b) * swap c d_ := by simp [σ, mul_assoc]
      _ = swap a b * (swap a b * swap c d_) * swap c d_ := by rw [← hcomm_sw]
      _ = (swap a b * swap a b) * (swap c d_ * swap c d_) := by group
      _ = 1 := by simp
  have hXYZ : X * Y * Z = 1 := by
    calc X * Y * Z = permSum X1 X2 * (σ * σ) * permSum Y1 Y2 * permSum Z1 Z2 := by
          dsimp only [X, Y, Z]; group
      _ = permSum X1 X2 * permSum Y1 Y2 * permSum Z1 Z2 := by simp [hσ_sq]
      _ = permSum (X1 * Y1 * Z1) (X2 * Y2 * Z2) := by simp [permSum_mul]
      _ = 1 := by rw [hXYZ1, hXYZ2, permSum_one]
  rw [transitive_iff_xy hXYZ]
  rw [transitive_iff_xy hXYZ1] at htr1
  rw [transitive_iff_xy hXYZ2] at htr2
  set H := Subgroup.closure ({X, Y} : Set (Perm (Fin (n1 + n2))))
  have hXH : X ∈ H := Subgroup.subset_closure (by simp)
  have hYH : Y ∈ H := Subgroup.subset_closure (by simp)
  set S : Set (Fin (n1 + n2)) := {u | ∃ g ∈ H, g a = u}
  have haS : a ∈ S := ⟨1, H.one_mem, rfl⟩
  have hσa : σ a = b := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hac had, swap_apply_left]
  have hσb : σ b = a := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hbc hbd, swap_apply_right]
  have hσc : σ c = d_ := by
    simp only [σ, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hσd : σ d_ = c := by
    simp only [σ, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hdS : d_ ∈ S := ⟨X, hXH, by simp only [X, Perm.mul_apply, hσa, b, d_, permSum_inr, hX2z]⟩
  have hYb : Y b = a := by simp only [Y, Perm.mul_apply, b, permSum_inr, hY2z, hσb]
  have hbS : b ∈ S := ⟨Y⁻¹, H.inv_mem hYH, by rw [← hYb, perm_inv_apply]⟩
  have hcS : c ∈ S := by
    rcases hbS with ⟨g, hg, hga⟩
    exact ⟨X * g, H.mul_mem hXH hg, by
      simp only [Perm.mul_apply, hga, X, hσb, a, c, permSum_inl, hX1e]⟩
  have hS_H : ∀ g ∈ H, ∀ u ∈ S, g u ∈ S := fun g hg u ⟨g0, hg0, h0⟩ =>
    ⟨g * g0, H.mul_mem hg hg0, by simp [Perm.mul_apply, h0]⟩
  have hS_σ : ∀ u ∈ S, σ u ∈ S := fun u hu => by
    by_cases h1 : u = a
    · subst h1; simpa [hσa] using hbS
    · by_cases h2 : u = b
      · subst h2; simpa [hσb] using haS
      · by_cases h3 : u = c
        · subst h3; simpa [hσc] using hdS
        · by_cases h4 : u = d_
          · subst h4; simpa [hσd] using hcS
          · simpa [σ, Perm.mul_apply, swap_apply_of_ne_of_ne h3 h4,
              swap_apply_of_ne_of_ne h1 h2] using hu
  have hS_X0Y0 : ∀ g ∈ Subgroup.closure ({permSum X1 X2, permSum Y1 Y2} : Set (Perm (Fin (n1 + n2)))),
      (∀ u ∈ S, g u ∈ S) ∧ (∀ u ∈ S, g⁻¹ u ∈ S) := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => (∀ u ∈ S, g u ∈ S) ∧ (∀ u ∈ S, g⁻¹ u ∈ S)) ?_ ?_ ?_ ?_ hg
    · intro s hs; rcases hs with rfl | rfl
      · refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have : permSum X1 X2 u = X (σ u) := by
            have : X * σ = permSum X1 X2 := by simp [X, mul_assoc, hσ_sq]
            rw [← this]; rfl
          rw [this]; exact hS_H X hXH _ (hS_σ u hu)
        · have : (permSum X1 X2)⁻¹ u = σ (X⁻¹ u) := by
            have : σ * X⁻¹ = (permSum X1 X2)⁻¹ :=
              eq_inv_of_mul_eq_one_right (by
                calc permSum X1 X2 * (σ * X⁻¹) = (permSum X1 X2 * σ) * X⁻¹ := by group
                  _ = X * X⁻¹ := rfl
                  _ = 1 := by simp)
            rw [← this]; rfl
          rw [this]; exact hS_σ _ (hS_H X⁻¹ (H.inv_mem hXH) u hu)
      · refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have : permSum Y1 Y2 u = σ (Y u) := by
            have : σ * Y = permSum Y1 Y2 := by simp [Y, ← mul_assoc, hσ_sq]
            rw [← this]; rfl
          rw [this]; exact hS_σ _ (hS_H Y hYH u hu)
        · have : (permSum Y1 Y2)⁻¹ u = Y⁻¹ (σ u) := by
            have : Y⁻¹ * σ = (permSum Y1 Y2)⁻¹ :=
              eq_inv_of_mul_eq_one_right (by
                calc permSum Y1 Y2 * (Y⁻¹ * σ) = (σ * Y) * (Y⁻¹ * σ) := by simp [Y, ← mul_assoc, hσ_sq]
                  _ = σ * (Y * Y⁻¹) * σ := by group
                  _ = σ * σ := by simp
                  _ = 1 := hσ_sq)
            rw [← this]; rfl
          rw [this]; exact hS_H Y⁻¹ (H.inv_mem hYH) _ (hS_σ u hu)
    · exact ⟨fun _ hu => hu, fun _ hu => hu⟩
    · intro g1 g2 _ _ ih1 ih2
      exact ⟨fun u hu => ih1.1 _ (ih2.1 u hu),
        fun u hu => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 u hu)⟩
    · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
  have hl_in : ∀ g1 ∈ Subgroup.closure ({X1, Y1} : Set (Perm (Fin n1))),
      (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1 i)) ∈ S) ∧
      (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1⁻¹ i)) ∈ S) := by
    intro g1 hg1
    refine Subgroup.closure_induction
      (p := fun g1 _ =>
        (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1 i)) ∈ S) ∧
        (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1⁻¹ i)) ∈ S))
      ?_ ?_ ?_ ?_ hg1
    · intro s hs; rcases hs with hs | hs
      · rw [hs]
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).1 _ hi
          rwa [permSum_inl] at h
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).2 _ hi
          rwa [permSum_inv, permSum_inl] at h
      · rw [hs]
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).1 _ hi
          rwa [permSum_inl] at h
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).2 _ hi
          rwa [permSum_inv, permSum_inl] at h
    · exact ⟨fun _ hi => hi, fun _ hi => hi⟩
    · intro g1 g2 _ _ ih1 ih2
      exact ⟨fun i hi => ih1.1 _ (ih2.1 i hi),
        fun i hi => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 i hi)⟩
    · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
  have hr_in : ∀ g2 ∈ Subgroup.closure ({X2, Y2} : Set (Perm (Fin n2))),
      (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2 j)) ∈ S) ∧
      (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2⁻¹ j)) ∈ S) := by
    intro g2 hg2
    refine Subgroup.closure_induction
      (p := fun g2 _ =>
        (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2 j)) ∈ S) ∧
        (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2⁻¹ j)) ∈ S))
      ?_ ?_ ?_ ?_ hg2
    · intro s hs; rcases hs with hs | hs
      · rw [hs]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).1 _ hj
          rwa [permSum_inr] at h
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).2 _ hj
          rwa [permSum_inv, permSum_inr] at h
      · rw [hs]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).1 _ hj
          rwa [permSum_inr] at h
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).2 _ hj
          rwa [permSum_inv, permSum_inr] at h
    · exact ⟨fun _ hj => hj, fun _ hj => hj⟩
    · intro g1 g2 _ _ ih1 ih2
      exact ⟨fun j hj => ih1.1 _ (ih2.1 j hj),
        fun j hj => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 j hj)⟩
    · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
  have hall : ∀ u : Fin (n1 + n2), u ∈ S := fun u => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective u
    rcases s with i | j
    · rcases htr1 e1' i with ⟨g1, hg1, hgi⟩
      exact hgi ▸ (hl_in g1 hg1).1 e1' haS
    · rcases htr2 z2' j with ⟨g2, hg2, hgj⟩
      exact hgj ▸ (hr_in g2 hg2).1 z2' hbS
  intro u v
  rcases hall u with ⟨g1, hg1, h1⟩
  rcases hall v with ⟨g2, hg2, h2⟩
  exact ⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1), by simp [Perm.mul_apply, ← h1, h2]⟩

/-- In a transitive single-non-digon constellation (`fullCycleType x = f ::ₘ replicate (d - f) 1`,
    `1 ≤ f`), any `(w, v)` edge `(y.SameCycle u ·, z.SameCycle u ·)` contains a dart on the `f`-cycle
    of `x`. -/
private lemma exists_r1_face_edge {d f w v : ℕ} {x y z : Perm (Fin d)} (u : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hyu : oL y u = w) (hzu : oL z u = v) :
    ∃ e : Fin d, oL x e = f ∧ oL y e = w ∧ oL z e = v := by
  by_cases hf : f = 1
  · subst hf
    have hxu : oL x u = 1 := by
      have hmem := oL_mem_fullCycleType x u
      rw [hfx, Multiset.mem_cons, Multiset.mem_replicate] at hmem
      rcases hmem with h1 | ⟨_, h1⟩ <;> exact h1
    exact ⟨u, hxu, hyu, hzu⟩
  · by_contra hnone
    have hfix : ∀ e : Fin d, y.SameCycle u e → z.SameCycle u e → x e = e := by
      intro e hye hze
      have hne : oL x e ≠ f := fun hxe =>
        hnone ⟨e, hxe, (oL_of_sameCycle hye).symm.trans hyu, (oL_of_sameCycle hze).symm.trans hzu⟩
      have hmem := oL_mem_fullCycleType x e
      rw [hfx, Multiset.mem_cons, Multiset.mem_replicate] at hmem
      rcases hmem with h1 | ⟨_, h1⟩
      · exact absurd h1 hne
      · exact (oL_eq_one_iff x e).mp h1
    have hyz_of_fix : ∀ e : Fin d, x e = e → y (z e) = e := fun e hxe => by
      have h1 : x (y (z e)) = e := by
        have := congrArg (fun g : Perm (Fin d) => g e) hxyz
        simpa using this
      exact x.injective (h1.trans hxe.symm)
    have hzk : ∀ k : ℕ, y.SameCycle u ((z ^ k) u) := by
      intro k; induction k with
      | zero => exact Perm.SameCycle.refl y u
      | succ k ih =>
        have hze : z.SameCycle u ((z ^ k) u) := sameCycle_of_nat_pow rfl
        have hyze : y (z ((z ^ k) u)) = (z ^ k) u := hyz_of_fix _ (hfix _ ih hze)
        have hsc : y.SameCycle ((z ^ k) u) (z ((z ^ k) u)) :=
          (show y.SameCycle (z ((z ^ k) u)) ((z ^ k) u) from ⟨1, by simpa using hyze⟩).symm
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans hsc
    have hS_fix : ∀ e : Fin d, z.SameCycle u e → x e = e := by
      intro e hze
      have hmem : e ∈ orbSet z u := mem_orbSet.mpr hze
      rw [(oL_pow_spec z u).2.2.2, Finset.mem_image] at hmem
      rcases hmem with ⟨k, _, rfl⟩
      exact hfix _ (hzk k) hze
    set S : Set (Fin d) := {e | z.SameCycle u e}
    have huS : u ∈ S := Perm.SameCycle.refl z u
    have hS_z : ∀ e ∈ S, z e ∈ S := fun e he => he.trans ⟨1, by simp⟩
    have hS_zi : ∀ e ∈ S, z⁻¹ e ∈ S := fun e he => he.trans ⟨-1, by simp⟩
    have hS_y : ∀ e ∈ S, y e ∈ S := fun e he => by
      have h1 : y (z (z⁻¹ e)) = z⁻¹ e := hyz_of_fix _ (hS_fix _ (hS_zi e he))
      rw [perm_apply_inv] at h1
      rw [h1]; exact hS_zi e he
    have hS_yi : ∀ e ∈ S, y⁻¹ e ∈ S := fun e he => by
      have h1 : y (z e) = e := hyz_of_fix _ (hS_fix _ he)
      have h2 : y⁻¹ e = z e := y.injective (by rw [perm_apply_inv, h1])
      rw [h2]; exact hS_z e he
    have hS_yz : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        (∀ e ∈ S, g e ∈ S) ∧ (∀ e ∈ S, g⁻¹ e ∈ S) := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ => (∀ e ∈ S, g e ∈ S) ∧ (∀ e ∈ S, g⁻¹ e ∈ S)) ?_ ?_ ?_ ?_ hg
      · intro s hs; rcases hs with hs | hs
        · rw [hs]; exact ⟨hS_y, hS_yi⟩
        · rw [hs]; exact ⟨hS_z, hS_zi⟩
      · exact ⟨fun _ he => he, fun _ he => he⟩
      · intro g1 g2 _ _ ih1 ih2
        exact ⟨fun e he => ih1.1 _ (ih2.1 e he),
          fun e he => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 e he)⟩
      · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
    rw [transitive_iff_yz hxyz] at htr
    have hall : ∀ e : Fin d, x e = e := fun e => by
      rcases htr u e with ⟨g, hg, hgu⟩
      exact hS_fix e (hgu ▸ (hS_yz g hg).1 u huS)
    have hf_mem : f ∈ fullCycleType x := by rw [hfx]; exact Multiset.mem_cons_self _ _
    rcases exists_mem_oL_of_mem_fullCycleType hf_mem with ⟨g, hg⟩
    have hg1 : oL x g = 1 := (oL_eq_one_iff x g).mpr (hall g)
    omega

/-- Group reversal identity: if `a * b * c = 1` then `a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹) = 1`. -/
private lemma triple_rev {G : Type*} [Group G] {a b c : G} (h : a * b * c = 1) :
    a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹) = 1 := by
  have h1 : a⁻¹ * c⁻¹ * b⁻¹ = 1 := by
    have hbc : b * c = a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
    have h2 : b * c * a = 1 := by rw [hbc, inv_mul_cancel]
    have h3 : (b * c * a)⁻¹ = 1 := by rw [h2, inv_one]
    simpa [mul_inv_rev, mul_assoc] using h3
  calc a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹) = a⁻¹ * c⁻¹ * b⁻¹ := by group
    _ = 1 := h1

/-- 2-`y`-split disjoint-`z` gluing (`glue_2y_opB`): glues `M1` (`HasR1Edge` of degree `d1 - 1`)
    and `M2` (`HasR1Edge` of degree `d2 - 1`) by applying `lift_opB_prev` to both (reversing `M1`
    via `(x1'⁻¹, y1'⁻¹, y1' * z1'⁻¹ * y1'⁻¹)` so `X1(e1) = 0_1` while `X2(0_2) = e2`) and applying
    the two disjoint swaps `(e1, 0_2)` and `(0_1, e2)` on `(x, y)`, keeping `z = C1 + C2` disjoint! -/
private lemma glue_2y_opB {d₁ d₂ p q w w' v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hw2 : 2 ≤ w) (hw'2 : 2 ≤ w') (hv1 : 2 ≤ v₁) (hv2 : 2 ≤ v₂)
    (hp1 : p ≤ d₁) (hq1 : q ≤ d₂)
    (ht₁ : HasR1Edge (d₁ - 1) (p - 1) ((w - 1) ::ₘ b₁') ((v₁ - 1) ::ₘ c₁') (w - 1) (v₁ - 1))
    (ht₂ : HasR1Edge (d₂ - 1) (q - 1) ((w' - 1) ::ₘ b₂') ((v₂ - 1) ::ₘ c₂') (w' - 1) (v₂ - 1)) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 ∧
      fullCycleType y = w ::ₘ w' ::ₘ (b₁' + b₂') ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x1, y1, z1, u1, hxyz1, htr1, hfx1, hfy1, hfz1, hyu1, hzu1⟩
  rcases exists_r1_face_edge u1 hxyz1 htr1 (by omega) hfx1 hyu1 hzu1 with ⟨e1, hxe1, hye1, hze1⟩
  rcases ht₂ with ⟨x2, y2, z2, u2, hxyz2, htr2, hfx2, hfy2, hfz2, hyu2, hzu2⟩
  rcases exists_r1_face_edge u2 hxyz2 htr2 (by omega) hfx2 hyu2 hzu2 with ⟨e2, hxe2, hye2, hze2⟩
  rcases lift_opB_prev hxyz1 htr1 e1 with
    ⟨hxyz1a, htr1a, hfx1a, hfy1a, hfz1a, hx1a_0, hy1a_0, hoLx1a, hoLy1a⟩
  set x1a : Perm (Fin (d₁ - 1 + 1)) := swap e1.succ (0 : Fin (d₁ - 1 + 1)) * ext0 x1
  set y1a : Perm (Fin (d₁ - 1 + 1)) := ext0 y1
  set z1a : Perm (Fin (d₁ - 1 + 1)) := ext0 z1 * swap e1.succ (0 : Fin (d₁ - 1 + 1))
  set X1 := x1a⁻¹
  set Y1 := y1a⁻¹
  set Z1 := y1a * z1a⁻¹ * y1a⁻¹
  have hXYZ1 : X1 * Y1 * Z1 = 1 := triple_rev hxyz1a
  have hX1_e1 : X1 e1.succ = 0 := by
    dsimp only [X1]; rw [← hx1a_0]; exact perm_inv_apply x1a 0
  have hY1_0 : Y1 0 = 0 := by
    dsimp only [Y1]; exact y1a.injective (by rw [perm_apply_inv, hy1a_0])
  have htr_X1 : Transitive X1 Y1 Z1 := by
    rw [transitive_iff_xy hXYZ1]
    rw [transitive_iff_xy hxyz1a] at htr1a
    have hle : Subgroup.closure ({x1a, y1a} : Set (Perm (Fin (d₁ - 1 + 1)))) ≤
        Subgroup.closure ({X1, Y1} : Set (Perm (Fin (d₁ - 1 + 1)))) := by
      rw [Subgroup.closure_le]
      intro s hs; rcases hs with hs | hs
      · rw [hs]
        have : x1a = X1⁻¹ := by simp [X1]
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [hs]
        have : y1a = Y1⁻¹ := by simp [Y1]
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j; rcases htr1a i j with ⟨g, hg, hgi⟩; exact ⟨g, hle hg, hgi⟩
  rcases lift_opB_prev hxyz2 htr2 e2 with
    ⟨hXYZ2, htr2a, hfx2a, hfy2a, hfz2a, hX2_0, hY2_0, hoLX2, hoLY2⟩
  set X2 : Perm (Fin (d₂ - 1 + 1)) := swap e2.succ (0 : Fin (d₂ - 1 + 1)) * ext0 x2
  set Y2 : Perm (Fin (d₂ - 1 + 1)) := ext0 y2
  set Z2 : Perm (Fin (d₂ - 1 + 1)) := ext0 z2 * swap e2.succ (0 : Fin (d₂ - 1 + 1))
  let n1 := d₁ - 1 + 1
  let n2 := d₂ - 1 + 1
  set a : Fin (n1 + n2) := finSumFinEquiv (Sum.inl e1.succ)
  set c : Fin (n1 + n2) := finSumFinEquiv (Sum.inl 0)
  set b : Fin (n1 + n2) := finSumFinEquiv (Sum.inr 0)
  set d_ : Fin (n1 + n2) := finSumFinEquiv (Sum.inr e2.succ)
  set σ : Perm (Fin (n1 + n2)) := swap a b * swap c d_
  set X := permSum X1 X2 * σ
  set Y := σ * permSum Y1 Y2
  set Z := permSum Z1 Z2
  have hab : a ≠ b := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hac : a ≠ c := fun h => by have := finSumFinEquiv.injective h; simp [Fin.succ_ne_zero] at this
  have had : a ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbd : b ≠ d_ := fun h => by
    have := finSumFinEquiv.injective h
    simp only [Sum.inr.injEq] at this
    exact Fin.succ_ne_zero e2 this.symm
  have hcomm_sw : swap a b * swap c d_ = swap c d_ * swap a b :=
    Equiv.Perm.Disjoint.commute (by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]; intro x
      by_cases h1 : x = a
      · subst h1; right; exact swap_apply_of_ne_of_ne hac had
      · by_cases h2 : x = b
        · subst h2; right; exact swap_apply_of_ne_of_ne hbc hbd
        · left; exact swap_apply_of_ne_of_ne h1 h2)
  have hσ_sq : σ * σ = 1 := by
    calc σ * σ = swap a b * (swap c d_ * swap a b) * swap c d_ := by dsimp only [σ]; group
      _ = swap a b * (swap a b * swap c d_) * swap c d_ := by rw [← hcomm_sw]
      _ = (swap a b * swap a b) * (swap c d_ * swap c d_) := by group
      _ = 1 := by simp
  have hXYZ : X * Y * Z = 1 := by
    calc X * Y * Z = permSum X1 X2 * (σ * σ) * permSum Y1 Y2 * permSum Z1 Z2 := by
          dsimp only [X, Y, Z]; group
      _ = permSum X1 X2 * permSum Y1 Y2 * permSum Z1 Z2 := by rw [hσ_sq, mul_one]
      _ = permSum (X1 * Y1 * Z1) (X2 * Y2 * Z2) := by rw [← permSum_mul, ← permSum_mul]
      _ = 1 := by rw [hXYZ1, hXYZ2, permSum_one]
  have hfx1_exact : fullCycleType X1 = p ::ₘ Multiset.replicate (d₁ - p) 1 := by
    rw [show fullCycleType X1 = fullCycleType x1a from fullCycleType_inv x1a]
    rw [hfx1, hxe1, show p - 1 + 1 = p by clear * - hp2; omega,
      show d₁ - 1 - (p - 1) = d₁ - p by clear * - hp2 hp1; omega] at hfx1a
    exact add_right_cancel (b := {p - 1}) (by
      rw [hfx1a]; simp only [← Multiset.singleton_add]; abel)
  have hfy1_exact : fullCycleType Y1 = 1 ::ₘ (w - 1) ::ₘ b₁' := by
    rw [show fullCycleType Y1 = fullCycleType y1a from fullCycleType_inv y1a, hfy1a, hfy1]
    simp only [← Multiset.singleton_add]; abel
  have hfz1_exact : fullCycleType Z1 = v₁ ::ₘ c₁' := by
    rw [show fullCycleType Z1 = fullCycleType z1a⁻¹ from fullCycleType_conj z1a⁻¹ y1a,
      fullCycleType_inv]
    rw [hfz1, hze1, show v₁ - 1 + 1 = v₁ by clear * - hv1; omega] at hfz1a
    exact add_right_cancel (b := {v₁ - 1}) (by
      rw [hfz1a]; simp only [← Multiset.singleton_add]; abel)
  have hfx2_exact : fullCycleType X2 = q ::ₘ Multiset.replicate (d₂ - q) 1 := by
    rw [hfx2, hxe2, show q - 1 + 1 = q by clear * - hq2; omega,
      show d₂ - 1 - (q - 1) = d₂ - q by clear * - hq2 hq1; omega] at hfx2a
    exact add_right_cancel (b := {q - 1}) (by
      rw [hfx2a]; simp only [← Multiset.singleton_add]; abel)
  have hfy2_exact : fullCycleType Y2 = 1 ::ₘ (w' - 1) ::ₘ b₂' := by
    rw [hfy2a, hfy2]
    simp only [← Multiset.singleton_add]; abel
  have hfz2_exact : fullCycleType Z2 = v₂ ::ₘ c₂' := by
    rw [hfz2, hze2, show v₂ - 1 + 1 = v₂ by clear * - hv2; omega] at hfz2a
    exact add_right_cancel (b := {v₂ - 1}) (by
      rw [hfz2a]; simp only [← Multiset.singleton_add]; abel)
  have hFZ : fullCycleType Z = v₁ ::ₘ v₂ ::ₘ (c₁' + c₂') := by
    rw [show Z = permSum Z1 Z2 from rfl, permSum_fullCycleType, hfz1_exact, hfz2_exact]
    simp only [← Multiset.singleton_add]; abel
  have hFY : fullCycleType Y = w ::ₘ w' ::ₘ (b₁' + b₂') := by
    set Y0 := permSum Y1 Y2
    set Ym := swap c d_ * Y0
    have hoL_Y1_0 : oL Y1 0 = 1 := (oL_eq_one_iff Y1 0).mpr hY1_0
    have hoL_Y1_e : oL Y1 e1.succ = w - 1 := by
      rw [show oL Y1 e1.succ = oL y1a e1.succ from oL_inv y1a e1.succ, hoLy1a, hye1]
    have hoL_Y2_e : oL Y2 e2.succ = w' - 1 := by rw [hoLY2, hye2]
    have hm1 := fullCycleType_swap_mul Y0 (permSum_not_sameCycle_lr Y1 Y2 0 e2.succ)
    rw [permSum_fullCycleType, hfy1_exact, hfy2_exact,
      permSum_oL_inl Y1 Y2 0, permSum_oL_inr Y1 Y2 e2.succ, hoL_Y1_0, hoL_Y2_e,
      show 1 + (w' - 1) = w' by clear * - hw'2; omega] at hm1
    have hFYm : fullCycleType Ym = w' ::ₘ 1 ::ₘ (w - 1) ::ₘ (b₁' + b₂') :=
      add_right_cancel (b := {1, w' - 1}) (by
        dsimp only [Ym]; rw [hm1]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    have hYm_b : Ym b = b := by
      simp only [Ym, Y0, b, Perm.mul_apply, permSum_inr, hY2_0]
      exact swap_apply_of_ne_of_ne hbc hbd
    have hns_ab : ¬ Ym.SameCycle a b := fun hsc => by
      rcases hsc.symm with ⟨n, hn⟩
      have hYm_bi : Ym⁻¹ b = b := Ym.injective (by rw [perm_apply_inv, hYm_b])
      have hfix : ∀ t : ℤ, (Ym ^ t) b = b := fun t => by
        induction t using Int.induction_on with
        | zero => rfl
        | succ t ih => rw [zpow_add_one, Perm.mul_apply, hYm_b, ih]
        | pred t ih => rw [zpow_sub_one, Perm.mul_apply, hYm_bi, ih]
      exact hab ((hfix n).symm.trans hn).symm
    have hns_ac : ¬ Y0.SameCycle a c := fun hsc => by
      rcases hsc.symm with ⟨n, hn⟩
      have hY0c : Y0 c = c := by simp only [Y0, c, permSum_inl, hY1_0]
      have hY0ci : Y0⁻¹ c = c := Y0.injective (by rw [perm_apply_inv, hY0c])
      have hfix : ∀ t : ℤ, (Y0 ^ t) c = c := fun t => by
        induction t using Int.induction_on with
        | zero => rfl
        | succ t ih => rw [zpow_add_one, Perm.mul_apply, hY0c, ih]
        | pred t ih => rw [zpow_sub_one, Perm.mul_apply, hY0ci, ih]
      exact hac ((hfix n).symm.trans hn).symm
    have hoL_Ym_a : oL Ym a = w - 1 := by
      rw [show oL Ym a = oL Y0 a from oL_swap_mul_other Y0 (fun h => hns_ac h.symm)
          (fun h => permSum_not_sameCycle_lr Y1 Y2 e1.succ e2.succ h.symm),
        permSum_oL_inl Y1 Y2 e1.succ, hoL_Y1_e]
    have hm2 := fullCycleType_swap_mul Ym hns_ab
    rw [show swap a b * Ym = Y by dsimp only [Y, Ym, Y0, σ]; group,
      hFYm, hoL_Ym_a, (oL_eq_one_iff Ym b).mpr hYm_b, show w - 1 + 1 = w by clear * - hw2; omega] at hm2
    exact add_right_cancel (b := {w - 1, 1}) (by
      rw [hm2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
  have hoL_X1_0 : oL X1 0 = p := by
    rw [show oL X1 0 = oL x1a 0 from oL_inv x1a 0, hoLx1a, hxe1]; clear * - hp2; omega
  have hoL_X2_0 : oL X2 0 = q := by rw [hoLX2, hxe2]; clear * - hq2; omega
  have hFX : fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 :=
    glue_2y_opB_x_cycle X1 X2 e1.succ 0 e2.succ 0 hp2 hq2 (Fin.succ_ne_zero e1) (Fin.succ_ne_zero e2)
      hX1_e1 hX2_0 hoL_X1_0 hoL_X2_0 hfx1_exact hfx2_exact
  have hTR : Transitive X Y Z :=
    glue_2y_opB_trans (Fin.succ_ne_zero e1) (Fin.succ_ne_zero e2) hXYZ1 htr_X1 hXYZ2 htr2a
      hX1_e1 hX2_0 hY2_0
  exact realizable_cast (show n1 + n2 = d₁ + d₂ by clear * - hp2 hp1 hq2 hq1; omega)
    ⟨X, Y, Z, hFX, hFY, hFZ, hXYZ, hTR⟩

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

private lemma h2_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha3 : 3 ≤ a.card) (hra2 : (a.filter (2 ≤ ·)).card = 2)
    (h2a : 2 ∉ a) (h3a : 3 ∉ a) :
    ∃ p q s : ℕ, 4 ≤ q ∧ q ≤ p ∧ 1 ≤ s ∧ p + q + s = d ∧
      a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
  have hsplit : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ 2 ≤ x) :=
    (Multiset.filter_add_not (2 ≤ ·) a).symm
  rcases Multiset.card_eq_two.mp hra2 with ⟨u, v, huv⟩
  have hu_mem : u ∈ a.filter (2 ≤ ·) := by rw [huv]; simp
  have hv_mem : v ∈ a.filter (2 ≤ ·) := by rw [huv]; simp
  have hu4 : 4 ≤ u := by
    have hu_a := (Multiset.mem_filter.mp hu_mem).1
    have hu2 := (Multiset.mem_filter.mp hu_mem).2
    have hne2 : u ≠ 2 := fun h => h2a (h ▸ hu_a)
    have hne3 : u ≠ 3 := fun h => h3a (h ▸ hu_a)
    omega
  have hv4 : 4 ≤ v := by
    have hv_a := (Multiset.mem_filter.mp hv_mem).1
    have hv2 := (Multiset.mem_filter.mp hv_mem).2
    have hne2 : v ≠ 2 := fun h => h2a (h ▸ hv_a)
    have hne3 : v ≠ 3 := fun h => h3a (h ▸ hv_a)
    omega
  set s := (a.filter (fun x => ¬ 2 ≤ x)).card
  have hones : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate s 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun x hx => ?_⟩
    have hpos := ha.1 x (Multiset.mem_filter.mp hx).1
    have hlt := (Multiset.mem_filter.mp hx).2
    omega
  set p := max u v
  set q := min u v
  have huv_pq : ({u, v} : Multiset ℕ) = {p, q} := by
    by_cases hle : u ≤ v
    · simp only [p, q, max_eq_right hle, min_eq_left hle]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · have hle' : v ≤ u := by omega
      simp only [p, q, max_eq_left hle', min_eq_right hle']
  have ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
    rw [hsplit, huv, huv_pq, hones]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  have hs1 : 1 ≤ s := by have := congrArg Multiset.card ha_eq; simp at this; omega
  have hsum : p + q + s = d := by
    have := congrArg Multiset.sum ha_eq
    rw [ha.2.1, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  exact ⟨p, q, s, by omega, by omega, hs1, hsum, ha_eq⟩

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

/-- Extract max element `v ≥ 3` and sorted tail `Lc`; if `c` is not `const+1`, `Lc` has a
    strict interior element `2 ≤ y < v` and `maxGapOk (v - 2) Lc`. -/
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
      rcases h1v y hy with h | h <;> omega
  exact ⟨hmid, hgc⟩

/-- Arbitrary-genus (`1 ≤ h`) 2-edge gluing with a reserved leaf `1 ∈ b2 ∨ 1 ∈ c2` on side 2. -/
private lemma sh_glue_leaf2_h {d d1 f1 f2 s h w v w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hh1 : 1 ≤ h) (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf12s : f1 + f2 + s = d)
    (hd1_lo : f1 ≤ d1) (hd1_hi : d1 ≤ f1 + s)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hwv1 : 3 ≤ w1 + v1) (hwv2 : 3 ≤ w2 + v2)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hb2p : ∀ x ∈ b2, 1 ≤ x)
    (hc1p : ∀ y ∈ c1, 1 ≤ y) (hc2p : ∀ y ∈ c2, 1 ≤ y)
    (hb1s : w1 + b1.sum = d1) (hc1s : v1 + c1.sum = d1)
    (hb2s : w2 + b2.sum = d - d1) (hc2s : v2 + c2.sum = d - d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hcard1 : b1.card + c1.card + 2 * h + 1 = f1)
    (hcard2 : b2.card + c2.card = f2 - 1)
    (h1_2 : 1 ∈ b2 ∨ 1 ∈ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcr := gc_glue_leaf_side2 (d := d) (d₁ := d1) (p := f1) (q := f2) (h := h)
    (w := w) (v := v) (b₁ := b1) (b₂ := b2) (c₁ := c1) (c₂ := c2)
    (w₁ := w1) (w₂ := w2) (v₁ := v1) (v₂ := v2)
    hh1 hf1 hf2 hd1_lo (by omega) (by omega)
    hw1 hw2 hv1 hv2 hwv1 hwv2 hb1p hb2p hc1p hc2p
    hb1s hc1s hb2s hc2s hww hvv
    (by simp only [Multiset.card_cons]; omega)
    (by omega) h1_2
  rcases hasR2Cross_to_realizable hcr with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
  rw [hfx, show d - f1 - f2 = s by omega]

private lemma s1_fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private lemma s1_iterate_eq {d : ℕ} (p : Perm (Fin d)) (fp : Fin d → Fin d)
    (hfp : ∀ v : Fin d, p v = fp v) (n : ℕ) (v : Fin d) :
    (p^[n]) v = (fp^[n]) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfp]

private lemma s1_mkBaseOrbit {d : ℕ} (x : Perm (Fin d)) (fx : Fin d → Fin d)
    (hfx_val : ∀ v : Fin d, x v = fx v) (u : Fin d) (r : ℕ) (hr : 0 < r)
    (hcyc : (fx^[r]) u = u)
    (hmin : ∀ k : Fin r, 0 < k.val → (fx^[k.val]) u ≠ u) :
    oL x u = r ∧ orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
  have hcyc' : (x^[r]) u = u := by rw [s1_iterate_eq x fx hfx_val]; exact hcyc
  have hmin' : ∀ k : Fin r, 0 < k.val → (x^[k.val]) u ≠ u := fun k hk => by
    rw [s1_iterate_eq x fx hfx_val]; exact hmin k hk
  have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u) := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
      have h2 : (x^[a.val]) ((x^[b.val - a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨b.val - a.val, by omega⟩ (show 0 < b.val - a.val by omega)
        ((x.bijective.iterate a.val).1 h2)
    · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
      have h2 : (x^[b.val]) ((x^[a.val - b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨a.val - b.val, by omega⟩ (show 0 < a.val - b.val by omega)
        ((x.bijective.iterate b.val).1 h2)
  have horb : orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
    apply Finset.ext
    intro v
    simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
      refine ⟨⟨n % r, Nat.mod_lt n hr⟩, ?_⟩
      have hper : ∀ m : ℕ, (x ^ (r * m)) u = u := by
        have hrpow : (x ^ r) u = u := by rw [Equiv.Perm.coe_pow]; exact hcyc'
        intro m
        induction m with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hrpow, ih]
      have hdiv : n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
      conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
      rw [Equiv.Perm.coe_pow]
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  exact ⟨by rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], horb⟩

private lemma s1_mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (hfy_val : ∀ v : Fin d, y v = fy v)
    (hfz_val : ∀ v : Fin d, z v = fz v)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v) :
    x * y * z = 1 ∧ Transitive x y z := by
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    rw [Perm.mul_apply, Perm.mul_apply, Perm.one_apply, hfx_val, hfz_val, hfy_val]
    exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx
    rw [hx_inv, mul_assoc, inv_mul_cancel]
  refine ⟨hxyz, ?_⟩
  rw [transitive_iff_yz hxyz]
  let u₀ : Fin d := ⟨0, hd⟩
  intro i j
  have hgi : applyPath y z (paths i) u₀ = i := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]
    exact hpaths i
  have hgj : applyPath y z (paths j) u₀ = j := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]
    exact hpaths j
  refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
    Subgroup.mul_mem _ (applyPath_mem y z (paths j))
      (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
  rw [Perm.mul_apply]
  have hinv : (applyPath y z (paths i))⁻¹ i = u₀ :=
    ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
  rw [hinv, hgj]

/-- A transitive constellation with a `z`-2-cycle self-edge `(u, z u)` on the `q`-face. -/
private def s1_HasOneSelfEdge (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u : Fin d,
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    x * y * z = 1 ∧ Transitive x y z ∧
    z u ≠ u ∧ z (z u) = u ∧ x.SameCycle u (z u) ∧ oL x u = q

private lemma s1_HasOneSelfEdge.cast {d d' p q s : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (h : s1_HasOneSelfEdge d p q s b c) : s1_HasOneSelfEdge d' p q s b c := by
  subst hd; exact h

private lemma s1_HasOneSelfEdge.toRealizable {d p q s : ℕ} {b c : Multiset ℕ}
    (h : s1_HasOneSelfEdge d p q s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hx, hy, hz, hxyz, htr, _⟩
  exact ⟨x, y, z, hx, hy, hz, hxyz, htr⟩

/-- A transitive constellation with two disjoint `z`-2-cycle self-edges `(u₁, z u₁)` on the
    `p`-face and `(u₂, z u₂)` on the `q`-face. -/
private def s1_HasTwoSelfEdges (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    x * y * z = 1 ∧ Transitive x y z ∧
    z u₁ ≠ u₁ ∧ z (z u₁) = u₁ ∧ x.SameCycle u₁ (z u₁) ∧ oL x u₁ = p ∧
    z u₂ ≠ u₂ ∧ z (z u₂) = u₂ ∧ x.SameCycle u₂ (z u₂) ∧ oL x u₂ = q ∧
    ¬ x.SameCycle u₁ u₂

private lemma s1_HasTwoSelfEdges.swap_pq {d p q s : ℕ} {b c : Multiset ℕ}
    (h : s1_HasTwoSelfEdges d p q s b c) : s1_HasTwoSelfEdges d q p s b c := by
  rcases h with ⟨x, y, z, u₁, u₂, hx, hy, hz, hxyz, htr, h1, h2, h3, h4, h5, h6, h7, h8, hdisj⟩
  refine ⟨x, y, z, u₂, u₁, ?_, hy, hz, hxyz, htr, h5, h6, h7, h8, h1, h2, h3, h4, fun hs => hdisj hs.symm⟩
  rw [hx, Multiset.cons_swap]

private lemma s1_HasTwoSelfEdges.cast {d d' p q s : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (h : s1_HasTwoSelfEdges d p q s b c) : s1_HasTwoSelfEdges d' p q s b c := by
  subst hd; exact h

private lemma s1_HasTwoSelfEdges.toRealizable {d p q s : ℕ} {b c : Multiset ℕ}
    (h : s1_HasTwoSelfEdges d p q s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, hx, hy, hz, hxyz, htr, _⟩
  exact ⟨x, y, z, hx, hy, hz, hxyz, htr⟩

/-- 12-dart cubic handle gadget on `Fin 12` for `s1_splice_cubic_12`. -/
private def s1_spliceY12 : Perm (Fin 12) :=
  formPermProd [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]

private def s1_spliceZ12 : Perm (Fin 12) :=
  formPermProd [[0, 4], [1, 8], [2, 5], [3, 11], [6, 9], [7, 10]]

private def s1_spliceY12_fn : Fin 12 → Fin 12
  | 0 => 1 | 1 => 2 | 2 => 0
  | 3 => 4 | 4 => 5 | 5 => 3
  | 6 => 7 | 7 => 8 | 8 => 6
  | 9 => 10 | 10 => 11 | 11 => 9

private def s1_spliceZ12_fn : Fin 12 → Fin 12
  | 0 => 4 | 4 => 0
  | 1 => 8 | 8 => 1
  | 2 => 5 | 5 => 2
  | 3 => 11 | 11 => 3
  | 6 => 9 | 9 => 6
  | 7 => 10 | 10 => 7

private def s1_spliceYZ12_fn : Fin 12 → Fin 12
  | 0 => 5 | 5 => 0
  | 1 => 6 | 6 => 10 | 10 => 8 | 8 => 2 | 2 => 3 | 3 => 9 | 9 => 7 | 7 => 11 | 11 => 4 | 4 => 1

private lemma s1_spliceY12_val : ∀ v : Fin 12, s1_spliceY12 v = s1_spliceY12_fn v := fun v => by
  fin_cases v <;> decide

private lemma s1_spliceZ12_val : ∀ v : Fin 12, s1_spliceZ12 v = s1_spliceZ12_fn v := fun v => by
  fin_cases v <;> decide

private lemma s1_spliceYZ12_val :
    ∀ v : Fin 12, (s1_spliceY12 * s1_spliceZ12) v = s1_spliceYZ12_fn v := by
  intro v
  rw [Perm.mul_apply, s1_spliceZ12_val, s1_spliceY12_val]
  revert v
  decide

private lemma s1_spliceY12_fullCycleType : fullCycleType s1_spliceY12 = {3, 3, 3, 3} := by
  have h := s1_fullCycleType_of_formPermProd s1_spliceY12
    [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] rfl (by decide) (by decide) (by decide)
  exact h

private lemma s1_spliceZ12_fullCycleType : fullCycleType s1_spliceZ12 = {2, 2, 2, 2, 2, 2} := by
  have h := s1_fullCycleType_of_formPermProd s1_spliceZ12
    [[0, 4], [1, 8], [2, 5], [3, 11], [6, 9], [7, 10]] rfl (by decide) (by decide) (by decide)
  exact h

private lemma s1_spliceYZ12_eq :
    s1_spliceY12 * s1_spliceZ12 = formPermProd [[0, 5], [1, 6, 10, 8, 2, 3, 9, 7, 11, 4]] := by
  have hform : ∀ v : Fin 12,
      formPermProd [[(0 : Fin 12), 5], [1, 6, 10, 8, 2, 3, 9, 7, 11, 4]] v = s1_spliceYZ12_fn v :=
    fun v => by fin_cases v <;> decide
  apply Equiv.ext
  intro v
  rw [s1_spliceYZ12_val, hform]

private lemma s1_spliceYZ12_fullCycleType :
    fullCycleType (s1_spliceY12 * s1_spliceZ12) = {2, 10} := by
  have h := s1_fullCycleType_of_formPermProd (s1_spliceY12 * s1_spliceZ12)
    [[0, 5], [1, 6, 10, 8, 2, 3, 9, 7, 11, 4]] s1_spliceYZ12_eq
    (by decide) (by decide) (by decide)
  exact h

private lemma s1_spliceYZ12_oL_0 : oL (s1_spliceY12 * s1_spliceZ12) 0 = 2 :=
  (s1_mkBaseOrbit (s1_spliceY12 * s1_spliceZ12) s1_spliceYZ12_fn s1_spliceYZ12_val 0 2
    (by omega) (by decide) (by decide)).1

private lemma s1_spliceYZ12_oL_1 : oL (s1_spliceY12 * s1_spliceZ12) 1 = 10 :=
  (s1_mkBaseOrbit (s1_spliceY12 * s1_spliceZ12) s1_spliceYZ12_fn s1_spliceYZ12_val 1 10
    (by omega) (by decide) (by decide)).1

private lemma s1_spliceYZ12_not_sameCycle_01 :
    ¬ (s1_spliceY12 * s1_spliceZ12).SameCycle 0 1 := by
  intro h
  have := oL_of_sameCycle h
  rw [s1_spliceYZ12_oL_0, s1_spliceYZ12_oL_1] at this
  omega

private lemma s1_spliceYZ12_sameCycle_18 :
    (s1_spliceY12 * s1_spliceZ12).SameCycle 1 8 := by
  refine sameCycle_of_nat_pow (k := 3) ?_
  rw [Equiv.Perm.coe_pow, s1_iterate_eq _ s1_spliceYZ12_fn s1_spliceYZ12_val]
  decide

/-- Core 12-dart cubic handle splice onto a `z`-self-edge `(u₁, z u₁)` of the `p`-face.
    Produces fresh self-edge `(iR 1, iR 8)` on the `(p + 12)`-face and preserves all
    `x`-cycles disjoint from `u₁` together with their incident `z`-action. -/
private lemma s1_splice_cubic_12_core {d p q s : ℕ} {b c : Multiset ℕ}
    {x y z : Perm (Fin d)} {u₁ : Fin d}
    (hx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hy : fullCycleType y = b) (hz : fullCycleType z = c)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hzu1_ne : z u₁ ≠ u₁) (hzu1_inv : z (z u₁) = u₁)
    (hsc1 : x.SameCycle u₁ (z u₁)) (hoL1 : oL x u₁ = p) :
    ∃ x' y' z' : Perm (Fin (d + 12)),
      fullCycleType x' = (p + 12) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y' = 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ b ∧
      fullCycleType z' = 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      let r1 : Fin (d + 12) := finSumFinEquiv (Sum.inr 1)
      z' r1 ≠ r1 ∧ z' (z' r1) = r1 ∧ x'.SameCycle r1 (z' r1) ∧ oL x' r1 = p + 12 ∧
      (∀ a : Fin d, ¬ x.SameCycle u₁ a →
        (¬ x.SameCycle u₁ (z a) →
          z' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (z a))) ∧
        (∀ e : Fin d,
          x'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl e)) ↔
            x.SameCycle a e) ∧
        oL x' (finSumFinEquiv (Sum.inl a)) = oL x a ∧
        ¬ x'.SameCycle r1 (finSumFinEquiv (Sum.inl a))) := by
  set v₁ := z u₁
  let iL : Fin d → Fin (d + 12) := fun i => finSumFinEquiv (Sum.inl i)
  let iR : Fin 12 → Fin (d + 12) := fun j => finSumFinEquiv (Sum.inr j)
  have hiL_inj : Function.Injective iL := finSumFinEquiv.injective.comp Sum.inl_injective
  have hiR_inj : Function.Injective iR := finSumFinEquiv.injective.comp Sum.inr_injective
  have hiL_ne_iR : ∀ (a : Fin d) (j : Fin 12), iL a ≠ iR j := fun a j h =>
    Sum.inl_ne_inr (finSumFinEquiv.injective h)
  let τ : Perm (Fin (d + 12)) := swap (iL v₁) (iR 0)
  let y' : Perm (Fin (d + 12)) := permSum y s1_spliceY12
  let z0 : Perm (Fin (d + 12)) := permSum z s1_spliceZ12
  let z' : Perm (Fin (d + 12)) := τ * z0 * τ
  let w' : Perm (Fin (d + 12)) := y' * z'
  let x' : Perm (Fin (d + 12)) := w'⁻¹
  have hxyz' : x' * y' * z' = 1 := by
    show w'⁻¹ * y' * z' = 1
    rw [mul_assoc]
    exact inv_mul_cancel w'
  have hw_eq_xinv : y * z = x⁻¹ := by
    have h1 : x * (y * z) = 1 := by rwa [← mul_assoc]
    exact eq_inv_of_mul_eq_one_right h1
  have hτ_inv : τ⁻¹ = τ := swap_inv _ _
  have hy'_ct : fullCycleType y' = 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ b := by
    show fullCycleType (permSum y s1_spliceY12) = _
    rw [permSum_fullCycleType, hy, s1_spliceY12_fullCycleType]
    simp only [Multiset.insert_eq_cons, Multiset.add_cons, multiset_add_singleton]
  have hz'_ct : fullCycleType z' = 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ c := by
    have hc : fullCycleType z' = fullCycleType z0 := by
      show fullCycleType (τ * z0 * τ) = _
      conv_lhs => rw [← hτ_inv]
      exact fullCycleType_conj z0 τ
    rw [hc]
    show fullCycleType (permSum z s1_spliceZ12) = _
    rw [permSum_fullCycleType, hz, s1_spliceZ12_fullCycleType]
    simp only [Multiset.insert_eq_cons, Multiset.add_cons, multiset_add_singleton]
  have hy'_r : ∀ j : Fin 12, y' (iR j) = iR (s1_spliceY12_fn j) := fun j => by
    show permSum y s1_spliceY12 (finSumFinEquiv (Sum.inr j)) = _
    rw [permSum_inr, s1_spliceY12_val]
  have hy'_v1 : y' (iL v₁) = iL (y v₁) := permSum_inl y s1_spliceY12 v₁
  have hy'_r0 : y' (iR 0) = iR 1 := hy'_r 0
  let σ1 : Perm (Fin (d + 12)) := swap (iL (y v₁)) (iR 1)
  let w0 : Perm (Fin (d + 12)) := permSum (y * z) (s1_spliceY12 * s1_spliceZ12)
  have hw'_eq : w' = σ1 * (w0 * τ) := by
    have hconj : y' * τ = σ1 * y' := by
      apply Equiv.ext
      intro a
      simp only [Perm.mul_apply, τ, σ1]
      by_cases h1 : a = iL v₁
      · subst h1; simp [hy'_v1, hy'_r0]
      · by_cases h2 : a = iR 0
        · subst h2; simp [hy'_v1, hy'_r0]
        · rw [swap_apply_of_ne_of_ne h1 h2]
          have h1' : y' a ≠ iL (y v₁) := fun h => h1 (y'.injective (h.trans hy'_v1.symm))
          have h2' : y' a ≠ iR 1 := fun h => h2 (y'.injective (h.trans hy'_r0.symm))
          rw [swap_apply_of_ne_of_ne h1' h2']
    calc w' = y' * (τ * z0 * τ) := rfl
      _ = (y' * τ) * z0 * τ := by group
      _ = (σ1 * y') * z0 * τ := by rw [hconj]
      _ = σ1 * ((y' * z0) * τ) := by group
      _ = σ1 * (w0 * τ) := by
            rw [show y' * z0 = w0 from (permSum_mul y z s1_spliceY12 s1_spliceZ12).symm]
  let w1 : Perm (Fin (d + 12)) := w0 * τ
  have hnot0 : ¬ w0.SameCycle (iL v₁) (iR 0) := permSum_not_sameCycle_lr _ _ v₁ 0
  have hoL_w0_v1 : oL w0 (iL v₁) = p := by
    rw [permSum_oL_inl, hw_eq_xinv, oL_inv, ← oL_of_sameCycle hsc1, hoL1]
  have hoL_w0_r0 : oL w0 (iR 0) = 2 := by
    rw [permSum_oL_inr]; exact s1_spliceYZ12_oL_0
  have hw1_ct : fullCycleType w1 + {p, 2} = fullCycleType w0 + {p + 2} := by
    have h := fullCycleType_mul_swap w0 hnot0
    rwa [hoL_w0_v1, hoL_w0_r0] at h
  have hsc_w0_yv1 : w0.SameCycle (iL v₁) (iL (y v₁)) := by
    rw [permSum_sameCycle_inl]
    have h1 : (y * z).SameCycle u₁ v₁ := by
      rw [hw_eq_xinv, sameCycle_inv_iff]; exact hsc1
    have h2 : (y * z).SameCycle u₁ (y v₁) :=
      sameCycle_of_nat_pow (k := 1) (by simp [v₁])
    exact h1.symm.trans h2
  have hsc_w1_yv1 : w1.SameCycle (iL v₁) (iL (y v₁)) :=
    (sameCycle_mul_swap w0 hnot0 (iL (y v₁))).mpr (Or.inl hsc_w0_yv1)
  have hnot_w0_r1_v1 : ¬ w0.SameCycle (iL v₁) (iR 1) := permSum_not_sameCycle_lr _ _ v₁ 1
  have hnot_w0_r1_r0 : ¬ w0.SameCycle (iR 0) (iR 1) := by
    rw [permSum_sameCycle_inr]; exact s1_spliceYZ12_not_sameCycle_01
  have hnot1 : ¬ w1.SameCycle (iL (y v₁)) (iR 1) := by
    intro hsc
    have hsc' : w1.SameCycle (iL v₁) (iR 1) := hsc_w1_yv1.trans hsc
    rcases (sameCycle_mul_swap w0 hnot0 (iR 1)).mp hsc' with h | h
    · exact hnot_w0_r1_v1 h
    · exact hnot_w0_r1_r0 h
  have hoL_w1_yv1 : oL w1 (iL (y v₁)) = p + 2 := by
    rw [← oL_of_sameCycle hsc_w1_yv1, oL_mul_swap_left w0 hnot0, hoL_w0_v1, hoL_w0_r0]
  have hoL_w1_r1 : oL w1 (iR 1) = 10 := by
    rw [oL_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0, permSum_oL_inr]
    exact s1_spliceYZ12_oL_1
  have hw'_ct_step : fullCycleType w' + {p + 2, 10} = fullCycleType w1 + {p + 12} := by
    rw [hw'_eq]
    have h := fullCycleType_swap_mul w1 hnot1
    rwa [hoL_w1_yv1, hoL_w1_r1] at h
  have hw0_ct : fullCycleType w0 = (p ::ₘ q ::ₘ Multiset.replicate s 1) + {2, 10} := by
    show fullCycleType (permSum (y * z) (s1_spliceY12 * s1_spliceZ12)) = _
    rw [permSum_fullCycleType, hw_eq_xinv, fullCycleType_inv, hx, s1_spliceYZ12_fullCycleType]
  have hx'_ct : fullCycleType x' = (p + 12) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    show fullCycleType w'⁻¹ = _
    rw [fullCycleType_inv]
    have hsum1 : fullCycleType w' + {p + 2, 10} + {p, 2} =
        fullCycleType w0 + {p + 2} + {p + 12} := by
      calc fullCycleType w' + {p + 2, 10} + {p, 2}
          = fullCycleType w1 + {p + 12} + {p, 2} := by rw [hw'_ct_step]
        _ = (fullCycleType w1 + {p, 2}) + {p + 12} := by abel
        _ = fullCycleType w0 + {p + 2} + {p + 12} := by rw [hw1_ct]
    rw [hw0_ct] at hsum1
    have hcancel : fullCycleType w' + ({p + 2, 10, p, 2} : Multiset ℕ) =
        ((p + 12) ::ₘ q ::ₘ Multiset.replicate s 1) + ({p + 2, 10, p, 2} : Multiset ℕ) := by
      calc fullCycleType w' + ({p + 2, 10, p, 2} : Multiset ℕ)
          = fullCycleType w' + {p + 2, 10} + {p, 2} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
        _ = (p ::ₘ q ::ₘ Multiset.replicate s 1) + {2, 10} + {p + 2} + {p + 12} := hsum1
        _ = ((p + 12) ::ₘ q ::ₘ Multiset.replicate s 1) + ({p + 2, 10, p, 2} : Multiset ℕ) := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hz'_r_safe : ∀ j : Fin 12, j ≠ 0 → s1_spliceZ12_fn j ≠ 0 →
      z' (iR j) = iR (s1_spliceZ12_fn j) := by
    intro j hj hzj
    show τ (z0 (τ (iR j))) = iR (s1_spliceZ12_fn j)
    have h1 : τ (iR j) = iR j :=
      swap_apply_of_ne_of_ne (hiL_ne_iR v₁ j).symm (fun h => hj (hiR_inj h))
    rw [h1]
    have h2 : z0 (iR j) = iR (s1_spliceZ12_fn j) := by
      show permSum z s1_spliceZ12 (finSumFinEquiv (Sum.inr j)) = _
      rw [permSum_inr, s1_spliceZ12_val]
    rw [h2]
    exact swap_apply_of_ne_of_ne (hiL_ne_iR v₁ _).symm (fun h => hzj (hiR_inj h))
  have hz'_r1 : z' (iR 1) = iR 8 := hz'_r_safe 1 (by decide) (by decide)
  have hz'_r8 : z' (iR 8) = iR 1 := hz'_r_safe 8 (by decide) (by decide)
  have hsc_w1_18 : w1.SameCycle (iR 1) (iR 8) := by
    rw [sameCycle_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0, permSum_sameCycle_inr]
    exact s1_spliceYZ12_sameCycle_18
  have hsc_w'_yv1_r1 : w'.SameCycle (iL (y v₁)) (iR 1) := by
    rw [hw'_eq]
    exact (sameCycle_swap_mul w1 hnot1 (iR 1)).mpr (Or.inr (Perm.SameCycle.refl _ _))
  have hsc_w'_yv1_r8 : w'.SameCycle (iL (y v₁)) (iR 8) := by
    rw [hw'_eq]
    exact (sameCycle_swap_mul w1 hnot1 (iR 8)).mpr (Or.inr hsc_w1_18)
  have hoL_w'_yv1 : oL w' (iL (y v₁)) = p + 12 := by
    rw [hw'_eq, oL_swap_mul_left w1 hnot1, hoL_w1_yv1, hoL_w1_r1]
  have hsc_x'_r1 : x'.SameCycle (iR 1) (z' (iR 1)) := by
    rw [hz'_r1]
    show w'⁻¹.SameCycle _ _
    rw [sameCycle_inv_iff]
    exact hsc_w'_yv1_r1.symm.trans hsc_w'_yv1_r8
  have hoL_x'_r1 : oL x' (iR 1) = p + 12 := by
    show oL w'⁻¹ (iR 1) = p + 12
    rw [oL_inv, ← oL_of_sameCycle hsc_w'_yv1_r1, hoL_w'_yv1]
  have hne_u1_v1 : iL u₁ ≠ iL v₁ := fun h => hzu1_ne (hiL_inj h).symm
  have hz'_u1 : z' (iL u₁) = iR 0 := by
    show τ (z0 (τ (iL u₁))) = iR 0
    have hτ1 : τ (iL u₁) = iL u₁ := swap_apply_of_ne_of_ne hne_u1_v1 (hiL_ne_iR u₁ 0)
    rw [hτ1, show z0 (iL u₁) = iL v₁ from permSum_inl z s1_spliceZ12 u₁]
    exact swap_apply_left _ _
  have hz'_r4 : z' (iR 4) = iL v₁ := by
    show τ (z0 (τ (iR 4))) = iL v₁
    have h1 : τ (iR 4) = iR 4 :=
      swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 4).symm (fun h => absurd (hiR_inj h) (by decide))
    rw [h1]
    have h2 : z0 (iR 4) = iR 0 := by
      show permSum z s1_spliceZ12 (finSumFinEquiv (Sum.inr 4)) = _
      rw [permSum_inr, s1_spliceZ12_val]; rfl
    rw [h2]
    exact swap_apply_right _ _
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 12))))
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ {j : Fin 12},
        (∃ g ∈ G, g (iL u₁) = iR j) → ∃ g ∈ G, g (iL u₁) = iR (s1_spliceY12_fn j) := by
      intro j ⟨g, hg, hgj⟩
      exact ⟨y' * g, G.mul_mem hy'_mem hg, by simp [hgj, hy'_r]⟩
    have hstep_z : ∀ {j : Fin 12}, j ≠ 0 → s1_spliceZ12_fn j ≠ 0 →
        (∃ g ∈ G, g (iL u₁) = iR j) → ∃ g ∈ G, g (iL u₁) = iR (s1_spliceZ12_fn j) := by
      intro j hj hzj ⟨g, hg, hgj⟩
      exact ⟨z' * g, G.mul_mem hz'_mem hg, by simp [hgj, hz'_r_safe j hj hzj]⟩
    have hstep_r : ∀ j : Fin 12, ∃ g ∈ G, g (iL u₁) = iR j := by
      have hr0 : ∃ g ∈ G, g (iL u₁) = iR 0 := ⟨z', hz'_mem, hz'_u1⟩
      have hr1 : ∃ g ∈ G, g (iL u₁) = iR 1 := hstep_y hr0
      have hr2 : ∃ g ∈ G, g (iL u₁) = iR 2 := hstep_y hr1
      have hr5 : ∃ g ∈ G, g (iL u₁) = iR 5 := hstep_z (by decide) (by decide) hr2
      have hr3 : ∃ g ∈ G, g (iL u₁) = iR 3 := hstep_y hr5
      have hr4 : ∃ g ∈ G, g (iL u₁) = iR 4 := hstep_y hr3
      have hr8 : ∃ g ∈ G, g (iL u₁) = iR 8 := hstep_z (by decide) (by decide) hr1
      have hr6 : ∃ g ∈ G, g (iL u₁) = iR 6 := hstep_y hr8
      have hr7 : ∃ g ∈ G, g (iL u₁) = iR 7 := hstep_y hr6
      have hr11 : ∃ g ∈ G, g (iL u₁) = iR 11 := hstep_z (by decide) (by decide) hr3
      have hr9 : ∃ g ∈ G, g (iL u₁) = iR 9 := hstep_y hr11
      have hr10 : ∃ g ∈ G, g (iL u₁) = iR 10 := hstep_y hr9
      intro j
      fin_cases j
      · exact hr0
      · exact hr1
      · exact hr2
      · exact hr3
      · exact hr4
      · exact hr5
      · exact hr6
      · exact hr7
      · exact hr8
      · exact hr9
      · exact hr10
      · exact hr11
    have hu1_to_v1 : ∃ g ∈ G, g (iL u₁) = iL v₁ := by
      rcases hstep_r 4 with ⟨g4, hg4, h4⟩
      exact ⟨z' * g4, G.mul_mem hz'_mem hg4, by simp [h4, hz'_r4]⟩
    have hstep_l : ∀ a : Fin d, ∃ g ∈ G, g (iL u₁) = iL a := by
      have htr_yz := (transitive_iff_yz hxyz).mp htr
      intro a
      rcases htr_yz u₁ a with ⟨g0, hg0, hga⟩
      suffices hlift : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
          ∀ e : Fin d, ∃ h ∈ G, h (iL e) = iL (g e) by
        rcases hlift g0 hg0 u₁ with ⟨h, hh, hha⟩
        exact ⟨h, hh, by rw [hha, hga]⟩
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ => ∀ e : Fin d, ∃ h ∈ G, h (iL e) = iL (g e))
        ?_ ?_ ?_ ?_ hg
      · intro gen hgen e
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with hgen | hgen
        · rw [hgen]; exact ⟨y', hy'_mem, permSum_inl y s1_spliceY12 e⟩
        · rw [hgen]
          by_cases heu : e = u₁
          · subst heu; exact hu1_to_v1
          · by_cases hev : e = v₁
            · subst hev
              rcases hu1_to_v1 with ⟨g1, hg1, h1⟩
              refine ⟨g1⁻¹, G.inv_mem hg1, ?_⟩
              rw [← h1, perm_inv_apply]
              exact congrArg iL hzu1_inv.symm
            · refine ⟨z', hz'_mem, ?_⟩
              show τ (z0 (τ (iL e))) = iL (z e)
              have h1 : τ (iL e) = iL e :=
                swap_apply_of_ne_of_ne (fun h => hev (hiL_inj h)) (hiL_ne_iR e 0)
              rw [h1, show z0 (iL e) = iL (z e) from permSum_inl z s1_spliceZ12 e]
              have hze_ne : z e ≠ v₁ := fun h => heu (z.injective h)
              exact swap_apply_of_ne_of_ne (fun h => hze_ne (hiL_inj h)) (hiL_ne_iR (z e) 0)
      · intro e; exact ⟨1, G.one_mem, rfl⟩
      · intro g₁ g₂ _ _ ih₁ ih₂ e
        rcases ih₂ e with ⟨h₂, hh₂, h2⟩
        rcases ih₁ (g₂ e) with ⟨h₁, hh₁, h1⟩
        exact ⟨h₁ * h₂, G.mul_mem hh₁ hh₂, by simp [h2, h1]⟩
      · intro g₁ _ ih₁ e
        rcases ih₁ (g₁⁻¹ e) with ⟨h₁, hh₁, h1⟩
        refine ⟨h₁⁻¹, G.inv_mem hh₁, ?_⟩
        rw [perm_apply_inv] at h1
        rw [← h1, perm_inv_apply]
    have hall : ∀ a : Fin (d + 12), ∃ g ∈ G, g (iL u₁) = a := by
      intro a
      obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective a
      cases t with
      | inl i => exact hstep_l i
      | inr j => exact hstep_r j
    intro i j
    rcases hall i with ⟨gi, hgi, hi⟩
    rcases hall j with ⟨gj, hgj, hj⟩
    refine ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), ?_⟩
    simp [← hi, hj]
  have hpres : ∀ a : Fin d, ¬ x.SameCycle u₁ a →
      (¬ x.SameCycle u₁ (z a) → z' (iL a) = iL (z a)) ∧
      (∀ e : Fin d, x'.SameCycle (iL a) (iL e) ↔ x.SameCycle a e) ∧
      oL x' (iL a) = oL x a ∧
      ¬ x'.SameCycle (iR 1) (iL a) := by
    intro a hna
    have hnot_w0_a_v1 : ¬ w0.SameCycle (iL v₁) (iL a) := by
      rw [permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]
      exact fun h => hna (hsc1.trans h)
    have hnot_w0_a_r0 : ¬ w0.SameCycle (iR 0) (iL a) :=
      fun h => permSum_not_sameCycle_lr _ _ a 0 h.symm
    have hnot_w1_a_yv1 : ¬ w1.SameCycle (iL (y v₁)) (iL a) := by
      intro h
      have h' := hsc_w1_yv1.trans h
      rcases (sameCycle_mul_swap w0 hnot0 (iL a)).mp h' with hc | hc
      · exact hnot_w0_a_v1 hc
      · exact hnot_w0_a_r0 hc
    have hnot_w1_a_r1 : ¬ w1.SameCycle (iR 1) (iL a) := by
      intro h
      have heq := (sameCycle_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0 (y := iL a)).mp h
      exact permSum_not_sameCycle_lr _ _ a 1 heq.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnza
      have ha_ne_v1 : a ≠ v₁ := fun h => hna (h ▸ hsc1)
      have hza_ne_v1 : z a ≠ v₁ := fun h => hnza (h ▸ hsc1)
      show τ (z0 (τ (iL a))) = iL (z a)
      have h1 : τ (iL a) = iL a :=
        swap_apply_of_ne_of_ne (fun h => ha_ne_v1 (hiL_inj h)) (hiL_ne_iR a 0)
      rw [h1, show z0 (iL a) = iL (z a) from permSum_inl z s1_spliceZ12 a]
      exact swap_apply_of_ne_of_ne (fun h => hza_ne_v1 (hiL_inj h)) (hiL_ne_iR (z a) 0)
    · intro e
      show w'⁻¹.SameCycle (iL a) (iL e) ↔ x.SameCycle a e
      rw [sameCycle_inv_iff, hw'_eq,
        sameCycle_swap_mul_other w1 hnot_w1_a_yv1 hnot_w1_a_r1,
        sameCycle_mul_swap_other w0 hnot_w0_a_v1 hnot_w0_a_r0,
        permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]
    · show oL w'⁻¹ (iL a) = oL x a
      rw [oL_inv, hw'_eq,
        oL_swap_mul_other w1 hnot_w1_a_yv1 hnot_w1_a_r1,
        oL_mul_swap_other w0 hnot_w0_a_v1 hnot_w0_a_r0,
        permSum_oL_inl, hw_eq_xinv, oL_inv]
    · intro h
      have h' : w'.SameCycle (iL (y v₁)) (iL a) :=
        hsc_w'_yv1_r1.trans ((sameCycle_inv_iff w' _ _).mp h)
      rw [hw'_eq] at h'
      rcases (sameCycle_swap_mul w1 hnot1 (iL a)).mp h' with hc | hc
      · exact hnot_w1_a_yv1 hc
      · exact hnot_w1_a_r1 hc
  refine ⟨x', y', z', hx'_ct, hy'_ct, hz'_ct, hxyz', htr', ?_, ?_, hsc_x'_r1, hoL_x'_r1, hpres⟩
  · rw [hz'_r1]; exact fun h => absurd (hiR_inj h) (by decide)
  · rw [hz'_r1, hz'_r8]

/-- Splice the 12-dart cubic handle onto the `q`-face self-edge of `s1_HasOneSelfEdge`. -/
private lemma s1_splice_cubic_12 {d p q s : ℕ} {b c : Multiset ℕ}
    (h : s1_HasOneSelfEdge d p q s b c) :
    s1_HasOneSelfEdge (d + 12) p (q + 12) s
      (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases h with ⟨x, y, z, u, hx, hy, hz, hxyz, htr, hzu_ne, hzu_inv, hsc, hoL⟩
  have hx_swap : fullCycleType x = q ::ₘ p ::ₘ Multiset.replicate s 1 := by
    rw [hx, Multiset.cons_swap]
  rcases s1_splice_cubic_12_core hx_swap hy hz hxyz htr hzu_ne hzu_inv hsc hoL with
    ⟨x', y', z', hx', hy', hz', hxyz', htr', hr1_ne, hr1_inv, hr1_sc, hr1_oL, _⟩
  refine ⟨x', y', z', finSumFinEquiv (Sum.inr 1), ?_, hy', hz', hxyz', htr',
    hr1_ne, hr1_inv, hr1_sc, hr1_oL⟩
  rw [hx', Multiset.cons_swap]

/-- Splice the 12-dart cubic handle onto the `p`-face self-edge of `s1_HasTwoSelfEdges`,
    preserving the disjoint self-edge `u₂` on the `q`-face. -/
private lemma s1_splice_cubic_12_two {d p q s : ℕ} {b c : Multiset ℕ}
    (h : s1_HasTwoSelfEdges d p q s b c) :
    s1_HasTwoSelfEdges (d + 12) (p + 12) q s
      (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases h with ⟨x, y, z, u₁, u₂, hx, hy, hz, hxyz, htr,
    hzu1_ne, hzu1_inv, hsc1, hoL1, hzu2_ne, hzu2_inv, hsc2, hoL2, hdisj⟩
  rcases s1_splice_cubic_12_core hx hy hz hxyz htr hzu1_ne hzu1_inv hsc1 hoL1 with
    ⟨x', y', z', hx', hy', hz', hxyz', htr', hr1_ne, hr1_inv, hr1_sc, hr1_oL, hpres⟩
  have hiL_inj : Function.Injective (fun i : Fin d => finSumFinEquiv (Sum.inl i) : Fin d → Fin (d + 12)) :=
    finSumFinEquiv.injective.comp Sum.inl_injective
  have hn_zu2 : ¬ x.SameCycle u₁ (z u₂) := fun hc => hdisj (hc.trans hsc2.symm)
  rcases hpres u₂ hdisj with ⟨hz'_u2_fn, hsc'_u2, hoL'_u2, hdisj'⟩
  rcases hpres (z u₂) hn_zu2 with ⟨hz'_zu2_fn, _, _, _⟩
  have hz'_u2 : z' (finSumFinEquiv (Sum.inl u₂)) = finSumFinEquiv (Sum.inl (z u₂)) :=
    hz'_u2_fn hn_zu2
  have hz'_zu2 : z' (finSumFinEquiv (Sum.inl (z u₂))) = finSumFinEquiv (Sum.inl u₂) := by
    have h1 := hz'_zu2_fn (by rwa [hzu2_inv])
    rwa [hzu2_inv] at h1
  refine ⟨x', y', z', finSumFinEquiv (Sum.inr 1), finSumFinEquiv (Sum.inl u₂),
    hx', hy', hz', hxyz', htr', hr1_ne, hr1_inv, hr1_sc, hr1_oL, ?_, ?_, ?_, ?_, hdisj'⟩
  · rw [hz'_u2]; exact fun h => hzu2_ne (hiL_inj h)
  · rw [hz'_u2, hz'_zu2]
  · rw [hz'_u2]; exact (hsc'_u2 (z u₂)).mpr hsc2
  · rw [hoL'_u2, hoL2]

/-- Base `d = 11` map: `a = (5, 5, 1)`, `b = (5, 3, 3)`, `c = (3, 2^4)`,
    with self-edge `(2, 10)` on the `5`-face `[2, 3, 10, 6, 8]`. -/
private def s1_base11X : Perm (Fin 11) :=
  formPermProd [[1, 7, 9, 5, 4], [2, 3, 10, 6, 8]]

private def s1_base11Y : Perm (Fin 11) :=
  formPermProd [[0, 1, 2, 3, 4], [5, 6, 7], [8, 9, 10]]

private def s1_base11Z : Perm (Fin 11) :=
  formPermProd [[0, 4, 7], [1, 3], [2, 10], [5, 8], [6, 9]]

private def s1_base11X_fn : Fin 11 → Fin 11
  | 0 => 0
  | 1 => 7 | 7 => 9 | 9 => 5 | 5 => 4 | 4 => 1
  | 2 => 3 | 3 => 10 | 10 => 6 | 6 => 8 | 8 => 2

private def s1_base11Y_fn : Fin 11 → Fin 11
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 6 | 6 => 7 | 7 => 5
  | 8 => 9 | 9 => 10 | 10 => 8

private def s1_base11Z_fn : Fin 11 → Fin 11
  | 0 => 4 | 4 => 7 | 7 => 0
  | 1 => 3 | 3 => 1
  | 2 => 10 | 10 => 2
  | 5 => 8 | 8 => 5
  | 6 => 9 | 9 => 6

private def s1_base11Path : Fin 11 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [false, false]
  | 3 => [true, false]
  | 4 => [true]
  | 5 => [false, true, true]
  | 6 => [false, false, true, true]
  | 7 => [true, true]
  | 8 => [false, true, false, false]
  | 9 => [false, false, true, false, false]
  | 10 => [true, false, false]

private lemma s1_base11 :
    s1_HasOneSelfEdge 11 5 5 1 (5 ::ₘ Multiset.replicate 2 3) (3 ::ₘ Multiset.replicate 4 2) := by
  have hfx : ∀ v : Fin 11, s1_base11X v = s1_base11X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 11, s1_base11Y v = s1_base11Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 11, s1_base11Z v = s1_base11Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := s1_mkBaseTrans (by omega : 0 < 11)
    s1_base11X s1_base11Y s1_base11Z s1_base11Y_fn s1_base11Z_fn s1_base11X_fn s1_base11Path
    hfy hfz hfx (by decide) (by decide)
  have hx : fullCycleType s1_base11X = 5 ::ₘ 5 ::ₘ Multiset.replicate 1 1 :=
    s1_fullCycleType_of_formPermProd s1_base11X
      [[1, 7, 9, 5, 4], [2, 3, 10, 6, 8]] rfl (by decide) (by decide) (by decide)
  have hy : fullCycleType s1_base11Y = 5 ::ₘ Multiset.replicate 2 3 := by
    have h := s1_fullCycleType_of_formPermProd s1_base11Y
      [[0, 1, 2, 3, 4], [5, 6, 7], [8, 9, 10]] rfl (by decide) (by decide) (by decide)
    rw [h]; decide
  have hz : fullCycleType s1_base11Z = 3 ::ₘ Multiset.replicate 4 2 := by
    have h := s1_fullCycleType_of_formPermProd s1_base11Z
      [[0, 4, 7], [1, 3], [2, 10], [5, 8], [6, 9]] rfl (by decide) (by decide) (by decide)
    rw [h]; decide
  have hsc : s1_base11X.SameCycle 2 (s1_base11Z 2) := by
    refine sameCycle_of_nat_pow (k := 2) ?_
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, hfx, hfz]
    decide
  have hoL : oL s1_base11X 2 = 5 :=
    (s1_mkBaseOrbit s1_base11X s1_base11X_fn hfx 2 5 (by omega) (by decide) (by decide)).1
  exact ⟨s1_base11X, s1_base11Y, s1_base11Z, 2, hx, hy, hz, hxyz, htr,
    by rw [hfz]; decide, by rw [hfz, hfz]; decide, hsc, hoL⟩

private lemma s1_hasOneSelfEdge_base11_aux (k : ℕ) :
    s1_HasOneSelfEdge (11 + 12 * k) 5 (5 + 12 * k) 1
      (5 ::ₘ Multiset.replicate (2 + 4 * k) 3)
      (3 ::ₘ Multiset.replicate (4 + 6 * k) 2) := by
  induction k with
  | zero => simpa using s1_base11
  | succ k ih =>
    have h := (s1_splice_cubic_12 ih).cast
      (by omega : 11 + 12 * k + 12 = 11 + 12 * (k + 1))
    convert h using 1
    · omega
    · rw [show 2 + 4 * (k + 1) = (2 + 4 * k) + 1 + 1 + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ,
        Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    · rw [show 4 + 6 * (k + 1) = (4 + 6 * k) + 1 + 1 + 1 + 1 + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel

private lemma s1_base11_family (h : ℕ) (hh : 1 ≤ h) :
    ∃ x y z : Perm (Fin (12 * h - 1)),
      fullCycleType x = 5 ::ₘ (12 * h - 7) ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = 5 ::ₘ Multiset.replicate (4 * h - 2) 3 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate (6 * h - 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hr := realizable_cast (by omega : 11 + 12 * (h - 1) = 12 * h - 1)
    (s1_hasOneSelfEdge_base11_aux (h - 1)).toRealizable
  rw [show 5 + 12 * (h - 1) = 12 * h - 7 from by omega,
      show 2 + 4 * (h - 1) = 4 * h - 2 from by omega,
      show 4 + 6 * (h - 1) = 6 * h - 2 from by omega] at hr
  exact hr

/-- Base `d = 15` map: `a = (7, 7, 1)`, `b = (4, 2, 3^3)`, `c = (3, 2^6)`,
    with disjoint self-edges `(4, 10)` and `(2, 8)` on the two `7`-faces. -/
private def s1_base15X : Perm (Fin 15) :=
  formPermProd [[0, 11, 4, 1, 13, 5, 10], [2, 6, 14, 12, 3, 8, 9]]

private def s1_base15Y : Perm (Fin 15) :=
  formPermProd [[0, 1, 2, 3], [13, 14], [4, 5, 6], [7, 8, 9], [10, 11, 12]]

private def s1_base15Z : Perm (Fin 15) :=
  formPermProd [[0, 12, 13], [1, 6], [2, 8], [3, 11], [4, 10], [5, 14], [7, 9]]

private def s1_base15X_fn : Fin 15 → Fin 15
  | 0 => 11 | 11 => 4 | 4 => 1 | 1 => 13 | 13 => 5 | 5 => 10 | 10 => 0
  | 2 => 6 | 6 => 14 | 14 => 12 | 12 => 3 | 3 => 8 | 8 => 9 | 9 => 2
  | 7 => 7

private def s1_base15Y_fn : Fin 15 → Fin 15
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  | 4 => 5 | 5 => 6 | 6 => 4
  | 7 => 8 | 8 => 9 | 9 => 7
  | 10 => 11 | 11 => 12 | 12 => 10
  | 13 => 14 | 14 => 13

private def s1_base15Z_fn : Fin 15 → Fin 15
  | 0 => 12 | 12 => 13 | 13 => 0
  | 1 => 6 | 6 => 1
  | 2 => 8 | 8 => 2
  | 3 => 11 | 11 => 3
  | 4 => 10 | 10 => 4
  | 5 => 14 | 14 => 5
  | 7 => 9 | 9 => 7

private def s1_base15Path : Fin 15 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [false, false]
  | 3 => [false, false, false]
  | 4 => [false, true, false]
  | 5 => [false, false, true, false]
  | 6 => [true, false]
  | 7 => [false, false, true, false, false]
  | 8 => [true, false, false]
  | 9 => [false, true, false, false]
  | 10 => [false, true]
  | 11 => [false, false, true]
  | 12 => [true]
  | 13 => [true, true]
  | 14 => [false, true, true]

private lemma s1_base15 :
    s1_HasTwoSelfEdges 15 7 7 1
      (4 ::ₘ 2 ::ₘ Multiset.replicate 3 3)
      (3 ::ₘ Multiset.replicate 6 2) := by
  have hfx : ∀ v : Fin 15, s1_base15X v = s1_base15X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 15, s1_base15Y v = s1_base15Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 15, s1_base15Z v = s1_base15Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := s1_mkBaseTrans (by omega : 0 < 15)
    s1_base15X s1_base15Y s1_base15Z s1_base15Y_fn s1_base15Z_fn s1_base15X_fn s1_base15Path
    hfy hfz hfx (by decide) (by decide)
  have hx : fullCycleType s1_base15X = 7 ::ₘ 7 ::ₘ Multiset.replicate 1 1 :=
    s1_fullCycleType_of_formPermProd s1_base15X
      [[0, 11, 4, 1, 13, 5, 10], [2, 6, 14, 12, 3, 8, 9]] rfl (by decide) (by decide) (by decide)
  have hy : fullCycleType s1_base15Y = 4 ::ₘ 2 ::ₘ Multiset.replicate 3 3 := by
    have h := s1_fullCycleType_of_formPermProd s1_base15Y
      [[0, 1, 2, 3], [13, 14], [4, 5, 6], [7, 8, 9], [10, 11, 12]] rfl
      (by decide) (by decide) (by decide)
    rw [h]; decide
  have hz : fullCycleType s1_base15Z = 3 ::ₘ Multiset.replicate 6 2 := by
    have h := s1_fullCycleType_of_formPermProd s1_base15Z
      [[0, 12, 13], [1, 6], [2, 8], [3, 11], [4, 10], [5, 14], [7, 9]] rfl
      (by decide) (by decide) (by decide)
    rw [h]; decide
  have hsc1 : s1_base15X.SameCycle 4 (s1_base15Z 4) := by
    refine sameCycle_of_nat_pow (k := 4) ?_
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, hfx, hfz]
    decide
  have hsc2 : s1_base15X.SameCycle 2 (s1_base15Z 2) := by
    refine sameCycle_of_nat_pow (k := 5) ?_
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, hfx, hfz]
    decide
  have horb1 := s1_mkBaseOrbit s1_base15X s1_base15X_fn hfx 4 7 (by omega) (by decide) (by decide)
  have horb2 := s1_mkBaseOrbit s1_base15X s1_base15X_fn hfx 2 7 (by omega) (by decide) (by decide)
  have hdisj : ¬ s1_base15X.SameCycle 4 2 := by
    intro hsc
    have hmem : (2 : Fin 15) ∈ orbSet s1_base15X 4 := mem_orbSet.mpr hsc
    rw [horb1.2, Finset.mem_image] at hmem
    rcases hmem with ⟨k, _, hk⟩
    rw [s1_iterate_eq s1_base15X s1_base15X_fn hfx] at hk
    exact absurd hk (by revert k; decide)
  exact ⟨s1_base15X, s1_base15Y, s1_base15Z, 4, 2, hx, hy, hz, hxyz, htr,
    by rw [hfz]; decide, by rw [hfz, hfz]; decide, hsc1, horb1.1,
    by rw [hfz]; decide, by rw [hfz, hfz]; decide, hsc2, horb2.1, hdisj⟩

private lemma s1_hasTwoSelfEdges_base15_aux (u v : ℕ) :
    s1_HasTwoSelfEdges (12 * (u + v) + 15) (12 * u + 7) (12 * v + 7) 1
      (4 ::ₘ 2 ::ₘ Multiset.replicate (4 * (u + v) + 3) 3)
      (3 ::ₘ Multiset.replicate (6 * (u + v) + 6) 2) := by
  induction v with
  | zero =>
    induction u with
    | zero => simpa using s1_base15
    | succ u ih =>
      have h := (s1_splice_cubic_12_two ih).cast
        (by omega : 12 * (u + 0) + 15 + 12 = 12 * (u + 1 + 0) + 15)
      convert h using 1
      · omega
      · rw [show 4 * (u + 1 + 0) + 3 = (4 * (u + 0) + 3) + 1 + 1 + 1 + 1 from by omega,
          Multiset.replicate_succ, Multiset.replicate_succ,
          Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      · rw [show 6 * (u + 1 + 0) + 6 = (6 * (u + 0) + 6) + 1 + 1 + 1 + 1 + 1 + 1 from by omega,
          Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ,
          Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
  | succ v ih =>
    have h := ((s1_splice_cubic_12_two ih.swap_pq).swap_pq).cast
      (by omega : 12 * (u + v) + 15 + 12 = 12 * (u + (v + 1)) + 15)
    convert h using 1
    · omega
    · rw [show 4 * (u + (v + 1)) + 3 = (4 * (u + v) + 3) + 1 + 1 + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ,
        Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    · rw [show 6 * (u + (v + 1)) + 6 = (6 * (u + v) + 6) + 1 + 1 + 1 + 1 + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel

private lemma s1_base15_family (u v : ℕ) :
    ∃ x y z : Perm (Fin (12 * (u + v) + 15)),
      fullCycleType x = (12 * u + 7) ::ₘ (12 * v + 7) ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = 4 ::ₘ 2 ::ₘ Multiset.replicate (4 * (u + v) + 3) 3 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate (6 * (u + v) + 6) 2 ∧
      x * y * z = 1 ∧ Transitive x y z :=
  (s1_hasTwoSelfEdges_base15_aux u v).toRealizable

-- Section 3: s3_p4_small, s3_p56_small, s3_k1_parity, s3_k1_lo_tight

private lemma s3_odd_in_234 {b : Multiset ℕ} (hgcd : b.gcd = 1)
    (hge2 : ∀ x ∈ b, 2 ≤ x) (hle4 : ∀ x ∈ b, x ≤ 4) : 3 ∈ b := by
  by_contra h3
  have hdvd : (2 : ℕ) ∣ b.gcd := Multiset.dvd_gcd.mpr fun x hx => by
    have h1 := hge2 x hx
    have h2 := hle4 x hx
    have hne : x ≠ 3 := fun heq => h3 (heq ▸ hx)
    have : x = 2 ∨ x = 4 := by omega
    rcases this with rfl | rfl <;> decide
  rw [hgcd] at hdvd
  omega

private lemma s3_one_in_124 {b : Multiset ℕ} (hgcd : b.gcd = 1)
    (hpos : ∀ x ∈ b, 1 ≤ x) (hle4 : ∀ x ∈ b, x ≤ 4) (h3 : 3 ∉ b) : 1 ∈ b := by
  by_contra h1
  have hdvd : (2 : ℕ) ∣ b.gcd := Multiset.dvd_gcd.mpr fun x hx => by
    have ha := hpos x hx
    have hb := hle4 x hx
    have hne1 : x ≠ 1 := fun heq => h1 (heq ▸ hx)
    have hne3 : x ≠ 3 := fun heq => h3 (heq ▸ hx)
    have : x = 2 ∨ x = 4 := by omega
    rcases this with rfl | rfl <;> decide
  rw [hgcd] at hdvd
  omega

private lemma s3_one_in_12_with_4 {c : Multiset ℕ} {Lc : List ℕ}
    (hgcd : c.gcd = 1) (hc_eq : c = 4 ::ₘ (Lc : Multiset ℕ))
    (hpos : ∀ y ∈ Lc, 1 ≤ y) (hle2 : ∀ y ∈ Lc, y ≤ 2) : 1 ∈ Lc := by
  by_contra h1
  have hdvd : (2 : ℕ) ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
    rw [hc_eq, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · decide
    · rw [Multiset.mem_coe] at hy
      have ha := hpos y hy
      have hb := hle2 y hy
      have hne : y ≠ 1 := fun heq => h1 (heq ▸ hy)
      have : y = 2 := by omega
      subst this; decide
  rw [hgcd] at hdvd
  omega

private lemma s3_not_sp1_le3 {b c : Multiset ℕ}
    (hb : ∀ x ∈ b, 1 ≤ x ∧ x ≤ 3) (hc : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 3)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1))) :
    2 ≤ b.count 1 ∨ 2 ≤ c.count 1 := by
  by_contra h
  push Not at h
  apply hnot_sp1
  refine ⟨3, 3, le_rfl, le_rfl, ?_, ?_⟩
  · intro x hx
    have hxm : x ∈ b := Multiset.mem_of_mem_erase hx
    have hne1 : x ≠ 1 := by
      intro h1; subst h1
      have hpos : 0 < (b.erase 1).count 1 := Multiset.count_pos.mpr hx
      rw [Multiset.count_erase_self] at hpos; omega
    have := hb x hxm; omega
  · intro y hy
    have hym : y ∈ c := Multiset.mem_of_mem_erase hy
    have hne1 : y ≠ 1 := by
      intro h1; subst h1
      have hpos : 0 < (c.erase 1).count 1 := Multiset.count_pos.mpr hy
      rw [Multiset.count_erase_self] at hpos; omega
    have := hc y hym; omega

private lemma s3_ms_erase_props {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) :
    s = x ::ₘ s.erase x ∧ (s.erase x).card + 1 = s.card ∧ (s.erase x).sum + x = s.sum := by
  have heq : s = x ::ₘ s.erase x := (Multiset.cons_erase hx).symm
  refine ⟨heq, ?_, ?_⟩
  · have h := congrArg Multiset.card heq
    rw [Multiset.card_cons] at h; omega
  · have h := congrArg Multiset.sum heq
    rw [Multiset.sum_cons] at h; omega

private lemma s3_ms_le_of_counts_123 {M : Multiset ℕ} {a1 a2 a3 : ℕ}
    (h1 : a1 ≤ M.count 1) (h2 : a2 ≤ M.count 2) (h3 : a3 ≤ M.count 3) :
    Multiset.replicate a1 1 + Multiset.replicate a2 2 + Multiset.replicate a3 3 ≤ M := by
  rw [Multiset.le_iff_count]
  intro k
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases hk1 : 1 = k
  · subst hk1; simp [h1]
  · by_cases hk2 : 2 = k
    · subst hk2; simp [h2]
    · by_cases hk3 : 3 = k
      · subst hk3; simp [h3]
      · simp [hk1, hk2, hk3]

private lemma s3_sh_glue_leaf2_p {d h p q s w v d2 w2 v2 : ℕ}
    {a b c b2 c2 : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hb2_le : b2 ≤ (Lb : Multiset ℕ)) (hc2_le : c2 ≤ (Lc : Multiset ℕ))
    (hd2_lo : p ≤ d2) (hd2_hi : d2 ≤ p + s)
    (hcard2 : b2.card + c2.card = p - 1)
    (hw2_lo : 1 ≤ w2) (hw2_hi : w2 < w) (hv2_lo : 1 ≤ v2) (hv2_hi : v2 < v)
    (hwv1 : 3 ≤ (w - w2) + (v - v2)) (hwv2 : 3 ≤ w2 + v2)
    (hb2s : w2 + b2.sum = d2) (hc2s : v2 + c2.sum = d2)
    (h1_2 : 1 ∈ b2 ∨ 1 ∈ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b1 : Multiset ℕ := (Lb : Multiset ℕ) - b2
  set c1 : Multiset ℕ := (Lc : Multiset ℕ) - c2
  have hb_split : b1 + b2 = (Lb : Multiset ℕ) := tsub_add_cancel_of_le hb2_le
  have hc_split : c1 + c2 = (Lc : Multiset ℕ) := tsub_add_cancel_of_le hc2_le
  have hb_sum : w + (b1.sum + b2.sum) = d := by
    have := hb.2.1; rw [hb_eq, ← hb_split, Multiset.sum_cons, Multiset.sum_add] at this; exact this
  have hc_sum : v + (c1.sum + c2.sum) = d := by
    have := hc.2.1; rw [hc_eq, ← hc_split, Multiset.sum_cons, Multiset.sum_add] at this; exact this
  have hb_card : b.card = 1 + b1.card + b2.card := by
    rw [hb_eq, ← hb_split, Multiset.card_cons, Multiset.card_add]; omega
  have hc_card : c.card = 1 + c1.card + c2.card := by
    rw [hc_eq, ← hc_split, Multiset.card_cons, Multiset.card_add]; omega
  have hres := sh_glue_leaf2_h (d := d) (d1 := d - d2) (f1 := q) (f2 := p) (s := s) (h := h)
    (w := w) (v := v) (w1 := w - w2) (w2 := w2) (v1 := v - v2) (v2 := v2)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    (by omega) (by omega) hp3 (by omega) (by omega) (by omega)
    (by omega) hw2_lo (by omega) hv2_lo hwv1 hwv2
    (fun x hx => hLb_pos x (Multiset.mem_coe.mp (hb_split ▸ Multiset.mem_add.mpr (Or.inl hx))))
    (fun x hx => hLb_pos x (Multiset.mem_coe.mp (Multiset.mem_of_le hb2_le hx)))
    (fun y hy => hLc_pos y (Multiset.mem_coe.mp (hc_split ▸ Multiset.mem_add.mpr (Or.inl hy))))
    (fun y hy => hLc_pos y (Multiset.mem_coe.mp (Multiset.mem_of_le hc2_le hy)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hcard2 h1_2
  exact h2_real_cast rfl
    (by rw [ha_eq, Multiset.cons_swap])
    (by rw [hb_eq, hb_split])
    (by rw [hc_eq, hc_split]) hres

private lemma s3_r2_opWB_h0_hg {d h p q s W_out V_out d1 w1 w2 v1 v2 : ℕ}
    {a b c b1' b2' c1' c2' : Multiset ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = W_out ::ₘ 3 ::ₘ (b1' + b2'))
    (hc_eq : c = V_out ::ₘ 3 ::ₘ (c1' + c2'))
    (hd1 : d1 = p - 1)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hww : w1 + w2 = W_out) (hvv : v1 + v2 = V_out)
    (hwv1 : 3 ≤ w1 + v1) (hwv2 : 3 ≤ w2 + v2)
    (hb1s : w1 + 1 + b1'.sum = d1) (hc1s : v1 + c1'.sum = d1)
    (hcard1 : b1'.card + c1'.card + 2 = p - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b1' + b2', 1 ≤ x := fun x hx =>
    hb.1 x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  have hcpos : ∀ y ∈ c1' + c2', 1 ≤ y := fun y hy =>
    hc.1 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
  have hb_sum : W_out + 3 + (b1'.sum + b2'.sum) = d := by
    have := hb.2.1; rw [hb_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hc_sum : V_out + 3 + (c1'.sum + c2'.sum) = d := by
    have := hc.2.1; rw [hc_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hb_card : b.card = 2 + b1'.card + b2'.card := by
    rw [hb_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]; omega
  have hc_card : c.card = 2 + c1'.card + c2'.card := by
    rw [hc_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]; omega
  have ht1 : HasR1Edge d1 (p - 1) (w1 ::ₘ 1 ::ₘ b1') (v1 ::ₘ c1') w1 v1 := by
    have hraw := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1)
      (br := 1 ::ₘ b1') (cr := c1')
      (by rw [Multiset.card_cons]; omega) hw1 hv1 hwv1
      (fun x hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hbpos x (Multiset.mem_add.mpr (Or.inl hx)))
      (fun y hy => hcpos y (Multiset.mem_add.mpr (Or.inl hy)))
      (by rw [Multiset.sum_cons]; omega) hc1s
      (by rw [Multiset.card_cons]; omega) (Or.inl (Multiset.mem_cons_self 1 b1'))
    exact hasR1Edge_cast rfl (by rw [Multiset.card_cons]; omega) hraw
  have ht2 : HasR1Edge (d - d1 - 2) (q - 1) (w2 ::ₘ b2') (v2 ::ₘ 1 ::ₘ c2') w2 v2 :=
    hasR1Edge_universal (h := h - 1) (by omega) (by omega) (by omega) hw2 hv2 hwv2
      (fun x hx => hbpos x (Multiset.mem_add.mpr (Or.inr hx)))
      (fun y hy => by
        rw [Multiset.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact hcpos y (Multiset.mem_add.mpr (Or.inr hy)))
      (by omega) (by rw [Multiset.sum_cons]; omega)
      (by rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]; omega)
  have hres := r2_lift_opWB (p₀ := p - 1) (q₀ := q - 1) (by omega) (by omega) (by omega) (by omega)
    ht1 ht2
  exact h2_real_cast (by omega)
    (by rw [ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
          show d1 - (p - 1) + (d - d1 - 2 - (q - 1)) = s by omega])
    (by rw [hb_eq, hww])
    (by rw [hc_eq, hvv]) hres

private lemma s3_r2_opWW_h0_hg {d h p q s W_out W_mrg d1 w1 w2 v1 v2 : ℕ}
    {a b c b1' b2' c1' c2' : Multiset ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = W_out ::ₘ W_mrg ::ₘ (b1' + b2'))
    (hc_eq : c = 3 ::ₘ 2 ::ₘ (c1' + c2'))
    (hWm : 4 ≤ W_mrg) (hd1_lo : p - 1 ≤ d1) (hd1_hi : d1 ≤ p)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hww : w1 + w2 = W_out) (hvv : v1 + v2 = 3)
    (hwv1 : 3 ≤ w1 + v1) (hwv2 : 3 ≤ w2 + v2)
    (hb1s : w1 + 1 + b1'.sum = d1) (hc1s : v1 + c1'.sum = d1)
    (hcard1 : b1'.card + c1'.card + 2 = p - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b1' + b2', 1 ≤ x := fun x hx =>
    hb.1 x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  have hcpos : ∀ y ∈ c1' + c2', 1 ≤ y := fun y hy =>
    hc.1 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
  have hb_sum : W_out + W_mrg + (b1'.sum + b2'.sum) = d := by
    have := hb.2.1; rw [hb_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hc_sum : 3 + 2 + (c1'.sum + c2'.sum) = d := by
    have := hc.2.1; rw [hc_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hb_card : b.card = 2 + b1'.card + b2'.card := by
    rw [hb_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]; omega
  have hc_card : c.card = 2 + c1'.card + c2'.card := by
    rw [hc_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]; omega
  have ht1 : HasR1Edge d1 (p - 1) (w1 ::ₘ 1 ::ₘ b1') (v1 ::ₘ c1') w1 v1 := by
    have hraw := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1)
      (br := 1 ::ₘ b1') (cr := c1')
      (by rw [Multiset.card_cons]; omega) hw1 hv1 hwv1
      (fun x hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hbpos x (Multiset.mem_add.mpr (Or.inl hx)))
      (fun y hy => hcpos y (Multiset.mem_add.mpr (Or.inl hy)))
      (by rw [Multiset.sum_cons]; omega) hc1s
      (by rw [Multiset.card_cons]; omega) (Or.inl (Multiset.mem_cons_self 1 b1'))
    exact hasR1Edge_cast rfl (by rw [Multiset.card_cons]; omega) hraw
  have ht2 : HasR1Edge (d - d1 - 2) (q - 1) (w2 ::ₘ (W_mrg - 3) ::ₘ b2') (v2 ::ₘ c2') w2 v2 :=
    hasR1Edge_universal (h := h - 1) (by omega) (by omega) (by omega) hw2 hv2 hwv2
      (fun x hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hbpos x (Multiset.mem_add.mpr (Or.inr hx)))
      (fun y hy => hcpos y (Multiset.mem_add.mpr (Or.inr hy)))
      (by rw [Multiset.sum_cons]; omega) (by omega)
      (by rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]; omega)
  have hres := r2_lift_opWW (p₀ := p - 1) (q₀ := q - 1) (by omega) hd1_lo (by omega) (by omega)
    ht1 ht2
  exact h2_real_cast (by omega)
    (by rw [ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
          show d1 - (p - 1) + (d - d1 - 2 - (q - 1)) = s by omega])
    (by rw [hb_eq, hww, show 1 + (W_mrg - 3) + 2 = W_mrg by omega])
    (by rw [hc_eq, hvv]) hres

-- =========================================================================
-- Export 1: s3_p4_small
-- =========================================================================

private lemma s3_p4_small_no1_aux {d h q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : 4 + q + s = d)
    (ha_eq : a = 4 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 4 + q)
    (hw3 : 3 ≤ w) (hw4 : w ≤ 4) (hv3 : 3 ≤ v) (hv4 : v ≤ 4)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hnk1b : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (h1b : 1 ∉ b) (h1c : 1 ∉ c)
    (hnsp_c : ¬ (∀ y ∈ c, y = v ∨ y = v - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
    have h1 := hb.1 x hx
    have hne : x ≠ 1 := fun heq => h1b (heq ▸ hx)
    omega
  have hc_ge2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have h1 := hc.1 y hy
    have hne : y ≠ 1 := fun heq => h1c (heq ▸ hy)
    omega
  have hb_le4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by
    rw [hb_eq, Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hw4
    · exact le_trans (hLb_le x (Multiset.mem_coe.mp hx)) hw4
  have hc_le4 : ∀ y ∈ c, y ≤ 4 := fun y hy => by
    rw [hc_eq, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hv4
    · exact le_trans (hLc_le y (Multiset.mem_coe.mp hy)) hv4
  have hv_eq4 : v = 4 := by
    by_contra hne
    have hv3' : v = 3 := by omega
    apply hnsp_c
    intro y hy
    have hlo := hc_ge2 y hy
    have hhi : y ≤ 3 := by
      rw [hc_eq, Multiset.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := hLc_le y (Multiset.mem_coe.mp hy); omega
    omega
  subst hv_eq4
  have h2c : 2 ∈ Lc := by
    push Not at hnsp_c
    rcases hnsp_c with ⟨y, hy, hy4, hy3⟩
    have hy2 : y = 2 := by have := hc_ge2 y hy; have := hc_le4 y hy; omega
    subst hy2
    rw [hc_eq, Multiset.mem_cons] at hy
    rcases hy with h | h
    · omega
    · exact Multiset.mem_coe.mp h
  have h3c : 3 ∈ Lc := by
    have h3 : 3 ∈ c := s3_odd_in_234 hc.2.2.2 hc_ge2 hc_le4
    rw [hc_eq, Multiset.mem_cons] at h3
    rcases h3 with h | h
    · omega
    · exact Multiset.mem_coe.mp h
  have h3b : 3 ∈ Lb := by
    by_cases hw3' : w = 3
    · have : ¬ ∀ x ∈ Lb, x ≤ 2 := fun hall => hnk1b ⟨hw3', hall⟩
      push Not at this
      rcases this with ⟨x, hx, hx3⟩
      have hx_eq : x = 3 := by have := hLb_le x hx; omega
      exact hx_eq ▸ hx
    · have hw4' : w = 4 := by omega
      have h3 : 3 ∈ b := s3_odd_in_234 hb.2.2.2 hb_ge2 hb_le4
      rw [hb_eq, Multiset.mem_cons] at h3
      rcases h3 with h | h
      · omega
      · exact Multiset.mem_coe.mp h
  have h3b_ms : (3 : ℕ) ∈ (Lb : Multiset ℕ) := Multiset.mem_coe.mpr h3b
  have h3c_ms : (3 : ℕ) ∈ (Lc : Multiset ℕ) := Multiset.mem_coe.mpr h3c
  have h2c_er : (2 : ℕ) ∈ (Lc : Multiset ℕ).erase 3 :=
    (Multiset.mem_erase_of_ne (by decide)).mpr (Multiset.mem_coe.mpr h2c)
  set b_rest := (Lb : Multiset ℕ).erase 3
  set c_rest := ((Lc : Multiset ℕ).erase 3).erase 2
  have hb_dec : b = w ::ₘ 3 ::ₘ (0 + b_rest) := by
    rw [zero_add, hb_eq, Multiset.cons_erase h3b_ms]
  have hc_dec : c = 4 ::ₘ 3 ::ₘ ({2} + c_rest) := by
    rw [hc_eq, Multiset.singleton_add, Multiset.cons_erase h2c_er, Multiset.cons_erase h3c_ms]
  exact s3_r2_opWB_h0_hg (d1 := 3) (w1 := 2) (w2 := w - 2) (v1 := 1) (v2 := 3)
    hh2 le_rfl hq4 hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec
    rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp)

private lemma s3_p4_small_has1_aux {d h q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : 4 + q + s = d)
    (ha_eq : a = 4 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 4 + q)
    (hw3 : 3 ≤ w) (hw4 : w ≤ 4) (hv3 : 3 ≤ v) (hv4 : v ≤ 4)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnk1b : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (h1c : 1 ∈ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1Lc : (1 : ℕ) ∈ (Lc : Multiset ℕ) := by
    rw [hc_eq, Multiset.mem_cons] at h1c
    rcases h1c with h | h
    · omega
    · exact h
  have hb_23 : (2 : ℕ) ∈ (Lb : Multiset ℕ) ∨ (3 : ℕ) ∈ (Lb : Multiset ℕ) := by
    rcases hLb_mid with ⟨x, hx, hx2, hxw⟩
    have : x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl
    · exact Or.inl (Multiset.mem_coe.mpr hx)
    · exact Or.inr (Multiset.mem_coe.mpr hx)
  have hc_23 : (2 : ℕ) ∈ (Lc : Multiset ℕ).erase 1 ∨ (3 : ℕ) ∈ (Lc : Multiset ℕ).erase 1 := by
    rcases hLc_mid with ⟨y, hy, hy2, hyv⟩
    have : y = 2 ∨ y = 3 := by omega
    rcases this with rfl | rfl
    · exact Or.inl ((Multiset.mem_erase_of_ne (by decide)).mpr (Multiset.mem_coe.mpr hy))
    · exact Or.inr ((Multiset.mem_erase_of_ne (by decide)).mpr (Multiset.mem_coe.mpr hy))
  have hcase22 : (2 : ℕ) ∈ (Lb : Multiset ℕ) → (2 : ℕ) ∈ (Lc : Multiset ℕ).erase 1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := fun h2b h2c => by
    have hc2_le : ({1, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
      rw [← Multiset.cons_erase h1Lc]
      exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr h2c)
    exact s3_sh_glue_leaf2_p (d2 := 4) (w2 := 2) (v2 := 1)
      hh2 (by decide) hq4 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos (Multiset.singleton_le.mpr h2b) hc2_le
      le_rfl (by omega) (by simp) (by decide) (by omega) (by decide) (by omega)
      (by omega) (by decide) (by simp) (by simp) (Or.inr (by simp))
  have hcase33 : (3 : ℕ) ∈ (Lb : Multiset ℕ) → (3 : ℕ) ∈ (Lc : Multiset ℕ).erase 1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := fun h3b h3c => by
    have hc2_le : ({1, 3} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
      rw [← Multiset.cons_erase h1Lc]
      exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr h3c)
    exact s3_sh_glue_leaf2_p (d2 := 5) (w2 := 2) (v2 := 1)
      hh2 (by decide) hq4 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos (Multiset.singleton_le.mpr h3b) hc2_le
      (by decide) (by omega) (by simp) (by decide) (by omega) (by decide) (by omega)
      (by omega) (by decide) (by simp) (by simp) (Or.inr (by simp))
  rcases hb_23 with h2b | h3b <;> rcases hc_23 with h2c | h3c
  · exact hcase22 h2b h2c
  · by_cases hw3' : w = 3
    · have : ¬ ∀ x ∈ Lb, x ≤ 2 := fun hall => hnk1b ⟨hw3', hall⟩
      push Not at this
      rcases this with ⟨x, hx, hx3⟩
      have hx_eq : x = 3 := by have := hLb_le x hx; omega
      exact hcase33 (Multiset.mem_coe.mpr (hx_eq ▸ hx)) h3c
    · have hc2_le : ({1, 3} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
        rw [← Multiset.cons_erase h1Lc]
        exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr h3c)
      exact s3_sh_glue_leaf2_p (d2 := 5) (w2 := 3) (v2 := 1)
        hh2 (by decide) hq4 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos (Multiset.singleton_le.mpr h2b) hc2_le
        (by decide) (by omega) (by simp) (by decide) (by omega) (by decide) (by omega)
        (by omega) (by decide) (by simp) (by simp) (Or.inr (by simp))
  · by_cases hwv : w = 3 ∧ v = 3
    · rcases hLb_mid with ⟨x, hx, hx2, hxw⟩
      have hx2' : x = 2 := by omega
      exact hcase22 (Multiset.mem_coe.mpr (hx2' ▸ hx)) h2c
    · have hc2_le : ({1, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
        rw [← Multiset.cons_erase h1Lc]
        exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr h2c)
      exact s3_sh_glue_leaf2_p (d2 := 5) (w2 := 2) (v2 := 2)
        hh2 (by decide) hq4 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos (Multiset.singleton_le.mpr h3b) hc2_le
        (by decide) (by omega) (by simp) (by decide) (by omega) (by decide) (by omega)
        (by omega) (by decide) (by simp) (by simp) (Or.inr (by simp))
  · exact hcase33 h3b h3c

private lemma s3_p4_small {d h q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : 4 + q + s = d)
    (ha_eq : a = 4 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = 4 + q)
    (hw3 : 3 ≤ w) (hw4 : w ≤ 4) (hv3 : 3 ≤ v) (hv4 : v ≤ 4)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hnk1b : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (hnk1c : ¬ (v = 3 ∧ ∀ y ∈ Lc, y ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := And.intro hb3 (And.intro hc3 (And.intro hsb hsc))
  by_cases h1c : 1 ∈ c
  · exact s3_p4_small_has1_aux hh2 hq4 hs1 hpqs ha_eq hb hc hbc_card hw3 hw4 hv3 hv4
      hb_eq hc_eq hLb_pos hLc_pos hLb_mid hLc_mid hnk1b hLb_le h1c
  · by_cases h1b : 1 ∈ b
    · exact h2_swap_bc (s3_p4_small_has1_aux hh2 hq4 hs1 hpqs ha_eq hc hb (by omega)
        hv3 hv4 hw3 hw4 hc_eq hb_eq hLc_pos hLb_pos hLc_mid hLb_mid hnk1c hLc_le h1b)
    · have hnot_both : ¬ ((∀ x ∈ b, x = w ∨ x = w - 1) ∧ (∀ y ∈ c, y = v ∨ y = v - 1)) := by
        rintro ⟨h1, h2⟩
        apply hnot_sp1
        exact ⟨w, v, hw3, hv3,
          fun x hx => h1 x (Multiset.mem_of_mem_erase hx),
          fun y hy => h2 y (Multiset.mem_of_mem_erase hy)⟩
      by_cases hnsp_c : ¬ (∀ y ∈ c, y = v ∨ y = v - 1)
      · exact s3_p4_small_no1_aux hh2 hq4 hs1 hpqs ha_eq hb hc hbc_card hw3 hw4 hv3 hv4
          hb_eq hc_eq hLb_le hLc_le hnk1b h1b h1c hnsp_c
      · push Not at hnsp_c
        have hnsp_b : ¬ (∀ x ∈ b, x = w ∨ x = w - 1) := fun hb' => hnot_both ⟨hb', hnsp_c⟩
        exact h2_swap_bc (s3_p4_small_no1_aux hh2 hq4 hs1 hpqs ha_eq hc hb (by omega)
          hv3 hv4 hw3 hw4 hc_eq hb_eq hLc_le hLb_le hnk1c h1c h1b hnsp_b)

-- =========================================================================
-- Export 2: s3_p56_small
-- =========================================================================

private lemma s3_p56_small_33_aux {d h p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp56 : p = 5 ∨ p = 6) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 3 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < 3) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < 3)
    (hnk1c : ¬ (3 = 3 ∧ ∀ y ∈ Lc, y ≤ 2))
    (h2b1 : 2 ≤ b.count 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1Lb_cnt : 2 ≤ (Lb : Multiset ℕ).count 1 := by
    rw [hb_eq, Multiset.count_cons_of_ne (by decide)] at h2b1; exact h2b1
  have h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ) := by
    rcases hLb_mid with ⟨x, hx, hx2, hx3⟩
    have : x = 2 := by omega
    exact Multiset.mem_coe.mpr (this ▸ hx)
  have h2Lc : (2 : ℕ) ∈ (Lc : Multiset ℕ) := by
    rcases hLc_mid with ⟨y, hy, hy2, hy3⟩
    have : y = 2 := by omega
    exact Multiset.mem_coe.mpr (this ▸ hy)
  have h3Lc : (3 : ℕ) ∈ (Lc : Multiset ℕ) := by
    have : ¬ ∀ y ∈ Lc, y ≤ 2 := fun hall => hnk1c ⟨rfl, hall⟩
    push Not at this
    rcases this with ⟨y, hy, hy3⟩
    have hy_eq : y = 3 := by have := hLc_le y hy; omega
    exact Multiset.mem_coe.mpr (hy_eq ▸ hy)
  have hb112 : ({1, 1, 2} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
    have h2cnt : 1 ≤ (Lb : Multiset ℕ).count 2 := Multiset.count_pos.mpr h2Lb
    simpa [Multiset.replicate_succ] using
      s3_ms_le_of_counts_123 (M := (Lb : Multiset ℕ)) (a1 := 2) (a2 := 1) (a3 := 0)
        h1Lb_cnt h2cnt (Nat.zero_le _)
  have hc23 : ({2, 3} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
    have h2cnt : 1 ≤ (Lc : Multiset ℕ).count 2 := Multiset.count_pos.mpr h2Lc
    have h3cnt : 1 ≤ (Lc : Multiset ℕ).count 3 := Multiset.count_pos.mpr h3Lc
    simpa [Multiset.replicate_succ] using
      s3_ms_le_of_counts_123 (M := (Lc : Multiset ℕ)) (a1 := 0) (a2 := 1) (a3 := 1)
        (Nat.zero_le _) h2cnt h3cnt
  rcases hp56 with rfl | rfl
  · exact s3_sh_glue_leaf2_p (d2 := 5) (w2 := 1) (v2 := 2)
      hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos hb112 (Multiset.singleton_le.mpr h3Lc)
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (Or.inl (by simp))
  · exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 2) (v2 := 1)
      hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos hb112 hc23
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (Or.inl (by simp))

private lemma s3_p56_small {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hd11 : 11 ≤ d) (hp56 : p = 5 ∨ p = 6) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hnk1b : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (hnk1c : ¬ (v = 3 ∧ ∀ y ∈ Lc, y ≤ 2))
    (hcase : (w = 3 ∧ v = 3) ∨ (w = 3 ∧ v = 4 ∧ ∀ y ∈ Lc, y ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := And.intro hd11 (And.intro hb3 (And.intro hc3 (And.intro hsb hsc)))
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hLc_le2⟩
  · have hb13 : ∀ x ∈ b, 1 ≤ x ∧ x ≤ 3 := fun x hx => by
      rw [hb_eq, Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact ⟨hLb_pos x (Multiset.mem_coe.mp hx), hLb_le x (Multiset.mem_coe.mp hx)⟩
    have hc13 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 3 := fun y hy => by
      rw [hc_eq, Multiset.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact ⟨hLc_pos y (Multiset.mem_coe.mp hy), hLc_le y (Multiset.mem_coe.mp hy)⟩
    rcases s3_not_sp1_le3 hb13 hc13 hnot_sp1 with h2b1 | h2c1
    · exact s3_p56_small_33_aux hh2 hp56 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos hLc_le hLb_mid hLc_mid hnk1c h2b1
    · exact h2_swap_bc (s3_p56_small_33_aux hh2 hp56 hpq hs1 hpqs ha_eq hc hb (by omega)
        hc_eq hb_eq hLc_pos hLb_pos hLb_le hLc_mid hLb_mid hnk1b h2c1)
  · have h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ) := by
      rcases hLb_mid with ⟨x, hx, hx2, hx3⟩
      have : x = 2 := by omega
      exact Multiset.mem_coe.mpr (this ▸ hx)
    have h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ) := by
      have : ¬ ∀ x ∈ Lb, x ≤ 2 := fun hall => hnk1b ⟨rfl, hall⟩
      push Not at this
      rcases this with ⟨x, hx, hx3⟩
      have hx_eq : x = 3 := by have := hLb_le x hx; omega
      exact Multiset.mem_coe.mpr (hx_eq ▸ hx)
    have hb23 : ({2, 3} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
      have h2cnt : 1 ≤ (Lb : Multiset ℕ).count 2 := Multiset.count_pos.mpr h2Lb
      have h3cnt : 1 ≤ (Lb : Multiset ℕ).count 3 := Multiset.count_pos.mpr h3Lb
      simpa [Multiset.replicate_succ] using
        s3_ms_le_of_counts_123 (M := (Lb : Multiset ℕ)) (a1 := 0) (a2 := 1) (a3 := 1)
          (Nat.zero_le _) h2cnt h3cnt
    have h1Lc : (1 : ℕ) ∈ (Lc : Multiset ℕ) :=
      Multiset.mem_coe.mpr (s3_one_in_12_with_4 hc.2.2.2 hc_eq hLc_pos hLc_le2)
    have h2Lc : (2 : ℕ) ∈ (Lc : Multiset ℕ) := by
      rcases hLc_mid with ⟨y, hy, hy2, _⟩
      have : y = 2 := by have := hLc_le2 y hy; omega
      exact Multiset.mem_coe.mpr (this ▸ hy)
    have h2Lc_er : (2 : ℕ) ∈ (Lc : Multiset ℕ).erase 1 :=
      (Multiset.mem_erase_of_ne (by decide)).mpr h2Lc
    have hc12 : ({1, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
      rw [← Multiset.cons_erase h1Lc]
      exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr h2Lc_er)
    rcases hp56 with rfl | rfl
    · exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 1) (v2 := 3)
        hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos hb23 hc12
        (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp) (by simp) (Or.inr (by simp))
    · set c_rem := ((Lc : Multiset ℕ).erase 1).erase 2
      have hc_dec : (Lc : Multiset ℕ) = 1 ::ₘ 2 ::ₘ c_rem := by
        rw [Multiset.cons_erase h2Lc_er, Multiset.cons_erase h1Lc]
      have hrem_sum : c_rem.sum + 7 = d := by
        have := hc.2.1
        rw [hc_eq, hc_dec, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at this
        omega
      have hrem_ne : c_rem ≠ 0 := by
        intro h0; rw [h0, Multiset.sum_zero] at hrem_sum; omega
      rcases Multiset.exists_mem_of_ne_zero hrem_ne with ⟨z, hz⟩
      have hz_Lc : z ∈ Lc := Multiset.mem_coe.mp (hc_dec ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz))
      have hz12 : z = 1 ∨ z = 2 := by have := hLc_pos z hz_Lc; have := hLc_le2 z hz_Lc; omega
      rcases hz12 with rfl | rfl
      · have hc112 : ({1, 1, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
          rw [hc_dec, show ({1, 1, 2} : Multiset ℕ) = 1 ::ₘ 2 ::ₘ {1} by decide]
          exact Multiset.cons_le_cons 1 (Multiset.cons_le_cons 2 (Multiset.singleton_le.mpr hz))
        exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 1) (v2 := 2)
          hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
          hLb_pos hLc_pos hb23 hc112
          le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by simp) (by simp) (Or.inr (by simp))
      · have hc122 : ({1, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
          rw [hc_dec]
          exact Multiset.cons_le_cons 1 (Multiset.cons_le_cons 2 (Multiset.singleton_le.mpr hz))
        exact s3_sh_glue_leaf2_p (d2 := 7) (w2 := 2) (v2 := 2)
          hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
          hLb_pos hLc_pos hb23 hc122
          (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by simp) (by simp) (Or.inr (by simp))

-- =========================================================================
-- Export 3: s3_k1_parity
-- =========================================================================

private lemma s3_minSum_succ_eq {L : List ℕ} {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) = minSum L k + L[k] := by
  unfold minSum
  have heq : L.take (k + 1) = L.take k ++ [L[k]] := by
    apply List.ext_getElem
      (by simp only [List.length_take, List.length_append, List.length_singleton]; omega)
    intro i h1 h2
    rw [List.getElem_take]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
    · have hik' : i = k := by simp only [List.length_take] at h1; omega
      subst i
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), Nat.sub_self,
        List.getElem_singleton]
  rw [heq, List.sum_append, List.sum_singleton]

private lemma s3_maxSum_succ_eq {L : List ℕ} {k : ℕ} (hk : k < L.length) :
    maxSum L (k + 1) = L[L.length - 1 - k] + maxSum L k := by
  unfold maxSum
  have heq : L.drop (L.length - (k + 1)) = L[L.length - 1 - k] :: L.drop (L.length - k) := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    rw [List.getElem_drop]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      congr 1; omega
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
  rw [heq, List.sum_cons]

private lemma s3_minSum_succ_le_two_head_add_maxSum_pred {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < L.length) :
    minSum L (k + 1) ≤ L[0]'(by omega) + L[1]'(by omega) + maxSum L (k - 1) := by
  unfold minSum maxSum
  have heq : L.take (k + 1) = L[0]'(by omega) :: L[1]'(by omega) :: (L.drop 2).take (k - 1) := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    rw [List.getElem_take]
    match i with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega
  rw [heq, List.sum_cons, List.sum_cons]
  have hle : ((L.drop 2).take (k - 1)).sum ≤ (L.drop (L.length - (k - 1))).sum := by
    apply list_sum_le_of_getElem_le (by simp; omega)
    intro i hi
    simp only [List.getElem_take, List.getElem_drop]
    exact list_getElem_mono_of_pairwise hsort (by simp at hi; omega) (by simp at hi; omega)
  omega

private lemma s3_minSum_add_last_le_maxSum_add_head {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < L.length) :
    minSum L r + L[L.length - 1]'(by omega) ≤ maxSum L r + L[0]'(by omega) ∧
    (minSum L r + L[L.length - 1]'(by omega) = maxSum L r + L[0]'(by omega) →
      ∀ i (hi : i + 1 < r), L[1 + i]'(by omega) = L[L.length - r + i]'(by omega)) := by
  set A := (L.drop 1).take (r - 1)
  set B := (L.drop (L.length - r)).take (r - 1)
  have hAlen : A.length = r - 1 := by simp [A]; omega
  have hBlen : B.length = r - 1 := by simp [B]; omega
  have hAsum : L[0]'(by omega) + A.sum = minSum L r := by
    unfold minSum
    have heq : L.take r = L[0]'(by omega) :: A := by
      apply List.ext_getElem (by simp [hAlen]; omega)
      intro i h1 h2
      rw [List.getElem_take]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_succ, A, List.getElem_take, List.getElem_drop]
        congr 1; omega
    rw [heq, List.sum_cons]
  have hBsum : B.sum + L[L.length - 1]'(by omega) = maxSum L r := by
    unfold maxSum
    have heq : L.drop (L.length - r) = B ++ [L[L.length - 1]'(by omega)] := by
      apply List.ext_getElem (by simp [hBlen]; omega)
      intro i h1 h2
      rw [List.getElem_drop]
      by_cases hi : i < r - 1
      · rw [List.getElem_append_left (by omega)]
        simp only [B, List.getElem_take, List.getElem_drop]
      · have hi' : i = r - 1 := by simp at h1; omega
        subst hi'
        rw [List.getElem_append_right (by omega)]
        simp only [show r - 1 - B.length = 0 by omega, List.getElem_singleton]
        congr 1; omega
    rw [heq, List.sum_append, List.sum_singleton]
  have hAB : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(by omega) := by
    intro i hi
    simp only [A, B, List.getElem_take, List.getElem_drop]
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
  have hle : A.sum ≤ B.sum := list_sum_le_of_getElem_le (by omega) hAB
  refine ⟨by omega, fun heq i hi => ?_⟩
  have hsum_eq : A.sum = B.sum := by omega
  have heq_i := list_getElem_eq_of_sum_eq_le (by omega) hsum_eq hAB i (by omega)
  simpa only [A, B, List.getElem_take, List.getElem_drop] using heq_i

private lemma s3_k1_parity_opWB {d h p q w kc kb h1 : ℕ} {a b c s1 s2 : Multiset ℕ}
    {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x)
    (hLc_all2 : ∀ y ∈ Lc, y = 2) (hp_kc : p = 2 * kc + 1) (hkc_lt : kc < Lc.length)
    (hh1_lo : 1 ≤ h1) (hh1_hi : h1 ≤ h - 2) (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2)
    (hsplit : (Lb : Multiset ℕ) = s1 + s2) (hs1_card : s1.card = kb)
    {Wa : ℕ} (hWa_in : Wa ∈ s1) (hWa3 : 3 ≤ Wa)
    (hS_lo : p + 4 ≤ w + s1.sum) (hS_hi : s1.sum ≤ p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 2)
      (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
    simpa [Multiset.coe_card] using this
  have hc_sum_eq : 3 + 2 * Lc.length = d := by
    have := hc.2.1; rw [hc_eq, hLc_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  set b1' := s1.erase Wa
  have hs1_eq : s1 = Wa ::ₘ b1' := (Multiset.cons_erase hWa_in).symm
  have hb1'_card : b1'.card + 1 = kb := by
    have := congrArg Multiset.card hs1_eq; rw [Multiset.card_cons, hs1_card] at this; omega
  have hb1'_sum : Wa + b1'.sum = s1.sum := by
    have := congrArg Multiset.sum hs1_eq; rw [Multiset.sum_cons] at this; omega
  have hb_sum : w + s1.sum + s2.sum = d := by
    have := hb.2.1; rw [hb_eq, hsplit, Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hb_card : b.card = 1 + kb + s2.card := by
    rw [hb_eq, hsplit, Multiset.card_cons, Multiset.card_add, hs1_card]; omega
  have hc_card : c.card = 1 + Lc.length := by
    rw [hc_eq, Multiset.card_cons, Multiset.coe_card]; omega
  set w1 := p + 2 - s1.sum
  set w2 := w - w1
  set c1' : Multiset ℕ := Multiset.replicate kc 2
  set c2' : Multiset ℕ := Multiset.replicate (Lc.length - 1 - kc) 2
  have ht1 : HasR1Edge p (p - 1) (w1 ::ₘ (Wa - 2) ::ₘ b1') (1 ::ₘ c1') w1 1 :=
    hasR1Edge_universal (h := h1) hh1_lo (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hLb_pos x (Multiset.mem_coe.mp (hsplit ▸ Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_of_mem_erase hx)))))
      (fun y hy => by rw [Multiset.mem_replicate] at hy; omega)
      (by rw [Multiset.sum_cons]; omega)
      (by simp [c1']; omega)
      (by simp [c1']; omega)
  have ht2 : HasR1Edge (q - 1) (q - 1) (w2 ::ₘ s2) (1 ::ₘ 1 ::ₘ c2') w2 1 :=
    hasR1Edge_universal (h := h - 1 - h1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => hLb_pos x (Multiset.mem_coe.mp (hsplit ▸ Multiset.mem_add.mpr (Or.inr hx))))
      (fun y hy => by
        rw [Multiset.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · rw [Multiset.mem_replicate] at hy; omega)
      (by omega)
      (by simp [c2']; omega)
      (by simp [c2']; omega)
  have hres := r2_lift_opWB (p₀ := p - 1) (q₀ := q - 1) (by omega) (by omega) (by omega) (by omega)
    ht1 ht2
  have hc_eq' : c = (1 + 1) ::ₘ (1 + 2) ::ₘ (c1' + c2') := by
    rw [hc_eq, hLc_rep]
    have hsplit_rep : Multiset.replicate Lc.length 2 = 2 ::ₘ (c1' + c2') := by
      dsimp only [c1', c2']
      rw [← Multiset.replicate_add, ← Multiset.replicate_succ]
      congr 1; omega
    rw [hsplit_rep, Multiset.cons_swap]
  exact h2_real_cast (by omega)
    (by rw [ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
          show p - (p - 1) + (q - 1 - (q - 1)) = 1 by omega])
    (by rw [hb_eq, hsplit, hs1_eq, Multiset.cons_add, show w1 + w2 = w by omega,
          show Wa - 2 + 2 = Wa by omega])
    hc_eq'.symm hres

private lemma s3_k1_parity_b533 {d h p q h1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpq : p ≤ q) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 5 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_all3 : ∀ x ∈ Lb, x = 3) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    {kb kc : ℕ} (hkb_sum : 3 * kb = p - 2) (hp_kc : p = 2 * kc + 1)
    (hh1_lo : 1 ≤ h1) (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 3 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := 3)
      (fun x hx => hLb_all3 x (Multiset.mem_coe.mp hx))
    simpa [Multiset.coe_card] using this
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 2)
      (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
    simpa [Multiset.coe_card] using this
  have hb_sum : 5 + 3 * Lb.length = d := by
    have := hb.2.1; rw [hb_eq, hLb_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hc_sum : 3 + 2 * Lc.length = d := by
    have := hc.2.1; rw [hc_eq, hLc_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hb_card : b.card = Lb.length + 1 := by rw [hb_eq, Multiset.card_cons, Multiset.coe_card]
  have hc_card : c.card = Lc.length + 1 := by rw [hc_eq, Multiset.card_cons, Multiset.coe_card]
  set h2 := h - 1 - h1
  have hp_eq : p = 12 * h1 + 5 := by omega
  have hq_eq : q = 12 * h2 + 5 := by omega
  have hLb_len : Lb.length = 4 * h - 2 := by omega
  have hLc_len : Lc.length = 6 * h - 2 := by omega
  have ht1 : HasR1Edge (p - 1) (p - 1) (4 ::ₘ Multiset.replicate (4 * h1) 3)
      (2 ::ₘ Multiset.replicate (6 * h1 + 1) 2) 4 2 :=
    hasR1Edge_universal (h := h1 + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by rw [Multiset.mem_replicate] at hx; omega)
      (fun y hy => by rw [Multiset.mem_replicate] at hy; omega)
      (by simp; omega) (by simp; omega) (by simp; omega)
  have ht2 : HasR1Edge (q + 1 - 1) (q - 1) (2 ::ₘ Multiset.replicate (4 * h2 + 1) 3)
      (1 ::ₘ Multiset.replicate (6 * h2 + 2) 2) 2 1 :=
    hasR1Edge_universal (h := h2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by rw [Multiset.mem_replicate] at hx; omega)
      (fun y hy => by rw [Multiset.mem_replicate] at hy; omega)
      (by simp; omega) (by simp; omega) (by simp; omega)
  have hres := glue_2y_opB (d₁ := p) (d₂ := q + 1) (p := p) (q := q)
    (w := 5) (w' := 3) (v₁ := 3) (v₂ := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ht1 ht2
  exact h2_real_cast (by omega)
    (by rw [ha_eq, show p - p + (q + 1 - q) = 1 by omega])
    (by rw [hb_eq, hLb_rep, ← Multiset.replicate_add, ← Multiset.replicate_succ,
          show 4 * h1 + (4 * h2 + 1) + 1 = Lb.length by omega])
    (by rw [hc_eq, hLc_rep, ← Multiset.replicate_add, ← Multiset.replicate_succ,
          show 6 * h1 + 1 + (6 * h2 + 2) + 1 = Lc.length by omega])
    hres

private lemma s3_k1_parity_w_ge4 {p w kb : ℕ} {b : Multiset ℕ} {Lb : List ℕ}
    (hp5 : 5 ≤ p) (hw3 : 3 ≤ w) (hb_eq : b = w ::ₘ (Lb : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLb_len2 : 2 ≤ Lb.length) (hkb_lt : kb < Lb.length)
    (hnot_sp1_b : ∃ x ∈ b.erase 1, x ≠ w ∧ x ≠ w - 1)
    (hkb_min_ge : p ≤ maxSum Lb kb + (w - 1))
    (hkb_min_lt : ∀ k < kb, maxSum Lb k + (w - 1) < p)
    (hkb_max_gt : ∀ k ≤ Lb.length, kb < k → p + 1 < minSum Lb k + 1) :
    4 ≤ w := by
  by_contra hlt
  have hw3' : w = 3 := by omega
  subst hw3'
  rcases hnot_sp1_b with ⟨x, hx, hx3, hx2⟩
  have hx1 : x = 1 := by
    have hxm := Multiset.mem_of_mem_erase hx
    rw [hb_eq, Multiset.mem_cons] at hxm
    rcases hxm with rfl | hxm
    · omega
    · have := hLb_pos x (Multiset.mem_coe.mp hxm); have := hLb_le x (Multiset.mem_coe.mp hxm); omega
  subst hx1
  have h2b1 : 2 ≤ b.count 1 := by
    have hpos : 0 < (b.erase 1).count 1 := Multiset.count_pos.mpr hx
    rw [Multiset.count_erase_self] at hpos; omega
  have h2Lb1 : 2 ≤ Lb.count 1 := by
    rw [hb_eq, Multiset.count_cons_of_ne (by decide), Multiset.coe_count] at h2b1; exact h2b1
  have hLb01 : Lb[0]'(by omega) = 1 ∧ Lb[1]'(by omega) = 1 := by
    rcases sorted_split_ones hsb hLb_pos with ⟨R, hR, _, _⟩
    have h0 : Lb[0]'(by omega) = (List.replicate (Lb.count 1) 1 ++ R)[0]'(by rw [← hR]; omega) := by
      congr 1
    have h1 : Lb[1]'(by omega) = (List.replicate (Lb.count 1) 1 ++ R)[1]'(by rw [← hR]; omega) := by
      congr 1
    rw [List.getElem_append_left (by simp only [List.length_replicate]; omega), List.getElem_replicate] at h0
    rw [List.getElem_append_left (by simp only [List.length_replicate]; omega), List.getElem_replicate] at h1
    exact ⟨h0, h1⟩
  have hkb1 : 1 ≤ kb := by
    by_contra h0
    have h0' : kb = 0 := by omega
    have hm0 : maxSum Lb 0 = 0 := by unfold maxSum; simp
    rw [h0', hm0] at hkb_min_ge; omega
  have hprev := hkb_min_lt (kb - 1) (by omega)
  have hnext := hkb_max_gt (kb + 1) (by omega) (by omega)
  have htwo := s3_minSum_succ_le_two_head_add_maxSum_pred hsb hkb1 hkb_lt
  omega

private lemma s3_k1_parity_caseA {d h p q w kb kc h1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hp_kc : p = 2 * kc + 1) (hkc_lt : kc < Lc.length)
    (hkb_lt : kb < Lb.length) (hLb_len2 : 2 ≤ Lb.length)
    (hlast_ge3 : 3 ≤ Lb[Lb.length - 1]'(by omega))
    (hh1_lo : 1 ≤ h1) (hh1_hi : h1 ≤ h - 2) (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2)
    (hmin_lo : p + 1 ≤ minSum Lb kb + w) (hcaseA : minSum Lb kb ≤ p - 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Vb := Lb[Lb.length - 1]'(by omega)
  set Ld := Lb.take (Lb.length - 1)
  have hLd_len : Ld.length = Lb.length - 1 := by
    simp only [Ld, List.length_take]; omega
  have hLb_split_last : Lb = Ld ++ [Vb] := by
    apply List.ext_getElem (by simp only [List.length_append, hLd_len, List.length_singleton]; omega)
    intro i h1_i h2_i
    by_cases hi : i < Lb.length - 1
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · have hi' : i = Lb.length - 1 := by omega
      subst i
      rw [List.getElem_append_right (by omega)]
      simp only [hLd_len, Nat.sub_self, List.getElem_singleton, Vb]
  have htake_eq : Ld.take kb = Lb.take kb := by
    apply List.ext_getElem (by simp only [List.length_take, hLd_len]; omega)
    intro i hi1 hi2
    simp only [Ld, List.getElem_take]
  set c1' : Multiset ℕ := ((Ld.take kb : List ℕ) : Multiset ℕ)
  set c2' : Multiset ℕ := ((Ld.drop kb : List ℕ) : Multiset ℕ)
  have hc12_eq : c1' + c2' = (Ld : Multiset ℕ) := by
    dsimp only [c1', c2']; rw [Multiset.coe_add, List.take_append_drop]
  have hc1'_sum : c1'.sum = minSum Lb kb := by
    dsimp only [c1']; rw [Multiset.sum_coe, htake_eq]; rfl
  have hc1'_card : c1'.card = kb := by
    dsimp only [c1']; rw [Multiset.coe_card, List.length_take, hLd_len]; omega
  have hc2'_card : c2'.card = Lb.length - 1 - kb := by
    dsimp only [c2']; rw [Multiset.coe_card, List.length_drop, hLd_len]
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 2)
      (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
    simpa [Multiset.coe_card] using this
  have hc_sum_eq : 3 + 2 * Lc.length = d := by
    have := hc.2.1; rw [hc_eq, hLc_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hb_sum_eq : w + Vb + (c1'.sum + c2'.sum) = d := by
    have := hb.2.1
    rw [hb_eq, hLb_split_last, ← Multiset.coe_add, Multiset.coe_singleton, ← hc12_eq] at this
    rw [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton] at this
    omega
  have hb_card : b.card = 1 + Lb.length := by rw [hb_eq, Multiset.card_cons, Multiset.coe_card]; omega
  have hc_card : c.card = 1 + Lc.length := by rw [hc_eq, Multiset.card_cons, Multiset.coe_card]; omega
  set v1 := p - 1 - minSum Lb kb
  set v2 := w - v1
  have ht1 : HasR1Edge (p - 1) (p - 1) (1 ::ₘ 1 ::ₘ Multiset.replicate (kc - 1) 2) (v1 ::ₘ c1') 1 v1 :=
    hasR1Edge_universal (h := h1) hh1_lo (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · rw [Multiset.mem_replicate] at hx; omega)
      (fun y hy => hLb_pos y (List.mem_of_mem_take (List.mem_of_mem_take (Multiset.mem_coe.mp hy))))
      (by simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega)
      (by omega)
      (by simp only [Multiset.card_cons, Multiset.card_replicate, hc1'_card]; omega)
  have ht2 : HasR1Edge q (q - 1) (1 ::ₘ Multiset.replicate (Lc.length - kc) 2)
      (v2 ::ₘ (Vb - 2) ::ₘ c2') 1 v2 :=
    hasR1Edge_universal (h := h - 1 - h1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by rw [Multiset.mem_replicate] at hx; omega)
      (fun y hy => by
        rw [Multiset.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact hLb_pos y (List.mem_of_mem_take (List.mem_of_mem_drop (Multiset.mem_coe.mp hy))))
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
      (by rw [Multiset.sum_cons]; omega)
      (by simp only [Multiset.card_cons, Multiset.card_replicate, hc2'_card]; omega)
  have hres := r2_lift_opWB (p₀ := p - 1) (q₀ := q - 1) (by omega) (by omega) (by omega) (by omega)
    ht1 ht2
  have hres_sw := h2_swap_bc hres
  have hc_eq' : c = (1 + 1) ::ₘ (1 + 2) ::ₘ
      (Multiset.replicate (kc - 1) 2 + Multiset.replicate (Lc.length - kc) 2) := by
    rw [hc_eq, hLc_rep, ← Multiset.replicate_add]
    have : Multiset.replicate Lc.length 2 = 2 ::ₘ Multiset.replicate (kc - 1 + (Lc.length - kc)) 2 := by
      rw [← Multiset.replicate_succ]; congr 1; omega
    rw [this, Multiset.cons_swap]
  have hb_eq' : b = (v1 + v2) ::ₘ (Vb - 2 + 2) ::ₘ (c1' + c2') := by
    rw [hb_eq, hLb_split_last, ← Multiset.coe_add, Multiset.coe_singleton, ← hc12_eq]
    rw [show v1 + v2 = w by omega, show Vb - 2 + 2 = Vb by omega]
    rw [Multiset.add_comm (c1' + c2') {Vb}, Multiset.singleton_add]
  exact h2_real_cast (by omega)
    (by rw [ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
          show p - 1 - (p - 1) + (q - (q - 1)) = 1 by omega])
    hb_eq'.symm hc_eq'.symm hres_sw

private lemma s3_k1_parity_w5_gap2 {p kb : ℕ} {Lb : List ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_le : ∀ x ∈ Lb, x ≤ 5)
    (hLb_len2 : 2 ≤ Lb.length) (hkb1 : 1 ≤ kb) (hkb_lt : kb < Lb.length)
    (hLb0_ge2 : 2 ≤ Lb[0]'(by omega))
    (hsum2 : 6 ≤ Lb[0]'(by omega) + Lb[1]'(by omega))
    (hprev_b : maxSum Lb (kb - 1) + 4 < p)
    (hmin_eq : minSum Lb kb = p - 2) :
    maxGapOk 2 Lb := by
  intro i hi
  by_contra hgt
  have hlo_i : 2 ≤ Lb[i]'(by omega) :=
    le_trans hLb0_ge2 (list_getElem_mono_of_pairwise hsb (Nat.zero_le i) (by omega))
  have hhi_s : Lb[i + 1]'hi ≤ 5 := hLb_le _ (List.getElem_mem hi)
  have hi2 : Lb[i]'(by omega) = 2 := by omega
  have hs5 : Lb[i + 1]'hi = 5 := by omega
  have hi0 : i = 0 := by
    by_contra hne
    have h01 := list_getElem_mono_of_pairwise hsb (Nat.zero_le 1) (by omega)
    have h1i := list_getElem_mono_of_pairwise hsb (show 1 ≤ i by omega) (by omega)
    omega
  subst hi0
  have hs5' : Lb[1]'(by omega) = 5 := hs5
  have hall5 : ∀ j (hj : j < Lb.length), 1 ≤ j → Lb[j]'hj = 5 := fun j hj hj1 => by
    have hge := list_getElem_mono_of_pairwise hsb hj1 hj
    have hle := hLb_le _ (List.getElem_mem hj)
    omega
  have hmin_val : minSum Lb kb = 2 + 5 * (kb - 1) := by
    unfold minSum
    have heq : Lb.take kb = 2 :: (Lb.drop 1).take (kb - 1) := by
      apply List.ext_getElem
        (by simp only [List.length_take, List.length_cons, List.length_drop]; omega)
      intro j h1_j h2_j
      rw [List.getElem_take]
      cases j with
      | zero => exact hi2
      | succ m =>
        simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        congr 1; omega
    rw [heq, List.sum_cons]
    have h5_all : ∀ x ∈ (Lb.drop 1).take (kb - 1), x = 5 := fun x hx => by
      rcases List.getElem_of_mem hx with ⟨m, hm, hem⟩
      simp only [List.getElem_take, List.getElem_drop] at hem
      rw [← hem]
      exact hall5 (1 + m) (by simp only [List.length_take, List.length_drop] at hm; omega) (by omega)
    have hle := list_sum_le_length_mul (a := 5) (fun x hx => le_of_eq (h5_all x hx))
    have hge := list_length_mul_le_sum (a := 5) (fun x hx => ge_of_eq (h5_all x hx))
    simp only [List.length_take, List.length_drop] at hle hge; omega
  have hmax_val : maxSum Lb (kb - 1) = 5 * (kb - 1) := by
    unfold maxSum
    have h5_all : ∀ x ∈ Lb.drop (Lb.length - (kb - 1)), x = 5 := fun x hx => by
      rcases List.getElem_of_mem hx with ⟨m, hm, hem⟩
      simp only [List.getElem_drop] at hem
      rw [← hem]; exact hall5 _ (by simp only [List.length_drop] at hm; omega) (by omega)
    have hle := list_sum_le_length_mul (a := 5) (fun x hx => le_of_eq (h5_all x hx))
    have hge := list_length_mul_le_sum (a := 5) (fun x hx => ge_of_eq (h5_all x hx))
    simp only [List.length_drop] at hle hge; omega
  omega

private lemma s3_k1_parity_w5 {d h p q kb kc h1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpq : p ≤ q) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 5 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 5)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < 5) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hp_kc : p = 2 * kc + 1) (hkc_lt : kc < Lc.length)
    (hLb_len2 : 2 ≤ Lb.length) (hkb1 : 1 ≤ kb) (hkb_lt : kb < Lb.length)
    (hlast_ge3 : 3 ≤ Lb[Lb.length - 1]'(by omega))
    (hsum2 : 6 ≤ Lb[0]'(by omega) + Lb[1]'(by omega))
    (hprev_b : maxSum Lb (kb - 1) + 4 < p)
    (hh1_lo : 1 ≤ h1) (hh1_hi : h1 ≤ h - 2) (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2)
    (hmin_eq : minSum Lb kb = p - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hconst : minSum Lb kb = maxSum Lb kb
  · have hall := stt_all_eq_of_minSum_eq_maxSum hsb (by omega) hkb_lt hconst
    have h0_eq3 : Lb[0]'(by omega) = 3 := by
      have hlast_eq := hall Lb[Lb.length - 1] (List.getElem_mem (by omega))
      have hmin_eq_mul : minSum Lb kb = kb * Lb[0]'(by omega) := by
        have hle := list_sum_le_length_mul (L := Lb.take kb) (a := Lb[0]'(by omega))
          (fun x hx => le_of_eq (hall x (List.mem_of_mem_take hx)))
        have hge := list_length_mul_le_sum (L := Lb.take kb) (a := Lb[0]'(by omega))
          (fun x hx => ge_of_eq (hall x (List.mem_of_mem_take hx)))
        have hlen : (Lb.take kb).length = kb := by simp only [List.length_take]; omega
        rw [hlen] at hle hge; exact le_antisymm hle hge
      have hmax_pred_mul : maxSum Lb (kb - 1) = (kb - 1) * Lb[0]'(by omega) := by
        have hle := list_sum_le_length_mul (L := Lb.drop (Lb.length - (kb - 1))) (a := Lb[0]'(by omega))
          (fun x hx => le_of_eq (hall x (List.mem_of_mem_drop hx)))
        have hge := list_length_mul_le_sum (L := Lb.drop (Lb.length - (kb - 1))) (a := Lb[0]'(by omega))
          (fun x hx => ge_of_eq (hall x (List.mem_of_mem_drop hx)))
        have hlen : (Lb.drop (Lb.length - (kb - 1))).length = kb - 1 := by
          simp only [List.length_drop]; omega
        rw [hlen] at hle hge; exact le_antisymm hle hge
      have hlt5 : Lb[0]'(by omega) < 5 := by
        rcases hLb_mid with ⟨x, hx, _, hx5⟩; rw [hall x hx] at hx5; exact hx5
      have hne4 : Lb[0]'(by omega) ≠ 4 := by
        intro h4; rw [h4] at hmin_eq_mul hmax_pred_mul; omega
      omega
    have hall3 : ∀ x ∈ Lb, x = 3 := fun x hx => by rw [hall x hx, h0_eq3]
    have h3kb : 3 * kb = p - 2 := by
      have hle := list_sum_le_length_mul (L := Lb.take kb) (a := 3)
        (fun x hx => le_of_eq (hall3 x (List.mem_of_mem_take hx)))
      have hge := list_length_mul_le_sum (L := Lb.take kb) (a := 3)
        (fun x hx => ge_of_eq (hall3 x (List.mem_of_mem_take hx)))
      have hlen : (Lb.take kb).length = kb := by simp only [List.length_take]; omega
      change (Lb.take kb).sum = p - 2 at hmin_eq; omega
    exact s3_k1_parity_b533 hh2 hp5 hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hall3 hLc_all2 h3kb hp_kc hh1_lo hkb_kc_h1
  · have hlt_max : minSum Lb kb < maxSum Lb kb := by
      have := minSum_le_maxSum hsb (k := kb) (by omega); omega
    have hLb0_ge2 : 2 ≤ Lb[0]'(by omega) := by
      by_contra hlt2
      have h01 : Lb[0]'(by omega) = 1 := by
        have := hLb_pos Lb[0] (List.getElem_mem (by omega)); omega
      have h15 : Lb[1]'(by omega) = 5 := by
        have := hLb_le Lb[1] (List.getElem_mem (by omega)); omega
      rcases hLb_mid with ⟨x, hx, hx2, hx5⟩
      rcases List.getElem_of_mem hx with ⟨i, hi, hei⟩
      cases i with
      | zero => omega
      | succ j =>
        have := list_getElem_mono_of_pairwise hsb (show 1 ≤ j + 1 by omega) hi
        omega
    have hgap2 : maxGapOk 2 Lb :=
      s3_k1_parity_w5_gap2 hsb hLb_le hLb_len2 hkb1 hkb_lt hLb0_ge2 hsum2 hprev_b hmin_eq
    rcases discrete_ivt_sorted hsb hgap2 (k := kb) (by omega) (show p - 1 ≤ p by omega)
      (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
      ⟨s1, s2, hsplit, hs1_card, hs1_lo, hs1_hi⟩
    have hWa_ex : ∃ Wa ∈ s1, 3 ≤ Wa := by
      by_contra hno
      push Not at hno
      have hsum_le_aux : ∀ m : Multiset ℕ, (∀ x ∈ m, x < 3) → m.sum ≤ m.card * 2 := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t ih =>
          intro hm
          rw [Multiset.sum_cons, Multiset.card_cons]
          have ha := hm a (Multiset.mem_cons_self a t)
          have ht := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
          omega
      have hsum_le : s1.sum ≤ s1.card * 2 := hsum_le_aux s1 hno
      have hmin_ge2 : 2 * kb ≤ minSum Lb kb :=
        minSum_ge_two_mul (fun x hx => by
          rcases List.getElem_of_mem hx with ⟨j, hj, hej⟩
          rw [← hej]; exact le_trans hLb0_ge2 (list_getElem_mono_of_pairwise hsb (Nat.zero_le j) hj))
          (by omega)
      omega
    rcases hWa_ex with ⟨Wa, hWa_in, hWa3⟩
    exact s3_k1_parity_opWB hh2 hp5 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_all2 hp_kc hkc_lt hh1_lo hh1_hi hkb_kc_h1 hsplit hs1_card hWa_in hWa3
      (by omega) hs1_hi

private lemma s3_k1_parity_w4_last4 {d h p q kb kc h1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hp_kc : p = 2 * kc + 1) (hkc_lt : kc < Lc.length)
    (hkb2 : 2 ≤ kb) (hkb_lt : kb < Lb.length)
    (hLb0_eq2 : Lb[0]'(by omega) = 2) (hlast4 : Lb[Lb.length - 1]'(by omega) = 4)
    (hmin_ge : p - 2 ≤ minSum Lb kb)
    (hprev_b : maxSum Lb (kb - 1) + 3 < p)
    (hmin_kb_step : minSum Lb kb = minSum Lb (kb - 1) + Lb[kb - 1]'(by omega))
    (hh1_lo : 1 ≤ h1) (hh1_hi : h1 ≤ h - 2) (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgap_pred := s3_minSum_add_last_le_maxSum_add_head hsb (r := kb - 1) (by omega) (by omega)
  have hLb_kbm1_le4 : Lb[kb - 1]'(by omega) ≤ 4 := hLb_le _ (List.getElem_mem (by omega))
  have hmin_p2 : minSum Lb kb = p - 2 := by omega
  have hmax_p4 : maxSum Lb (kb - 1) = p - 4 := by omega
  have hLb_kbm1_4 : Lb[kb - 1]'(by omega) = 4 := by omega
  have hshift_eq : ∀ i (hi : i + 1 < kb - 1),
      Lb[1 + i]'(by omega) = Lb[Lb.length - (kb - 1) + i]'(by omega) :=
    hgap_pred.2 (by omega)
  have hLkb_eq4 : Lb[Lb.length - kb]'(by omega) = 4 := by
    by_contra hne4
    have hLkb_lt4 : Lb[Lb.length - kb]'(by omega) < 4 := by
      have := hLb_le Lb[Lb.length - kb] (List.getElem_mem (by omega)); omega
    set soff := Lb.length - kb
    have hsoff1 : 1 ≤ soff := by omega
    have hsoff_lt4 : Lb[soff]'(by omega) < 4 := hLkb_lt4
    have hsoff_lt : soff ≤ kb - 2 := by
      by_contra hge
      have := list_getElem_mono_of_pairwise hsb (show kb - 1 ≤ soff by omega) (by omega)
      omega
    let P : ℕ → Prop := fun j => if hj : j < Lb.length then Lb[j]'hj < 4 else False
    have hPa : P soff := by simp only [P, show soff < Lb.length by omega, ↓reduceDIte]; exact hLkb_lt4
    rcases exists_max_below (P := P) hsoff_lt hPa with ⟨j, hjs, hjb, hPj, hmaxj⟩
    have hLj_lt4 : Lb[j]'(by omega) < 4 := by
      simpa only [P, show j < Lb.length by omega, ↓reduceDIte] using hPj
    have hLj_eq : Lb[j]'(by omega) = Lb[j + soff]'(by omega) := by
      have h := hshift_eq (j - 1) (by omega)
      have h1_j : 1 + (j - 1) = j := by omega
      have h2_j : Lb.length - (kb - 1) + (j - 1) = j + soff := by omega
      simpa only [h1_j, h2_j] using h
    by_cases hjlt : j < kb - 2
    · have hnotP := hmaxj hjlt
      have hge4 : 4 ≤ Lb[j + 1]'(by omega) := by
        simp only [P, show j + 1 < Lb.length by omega, ↓reduceDIte] at hnotP; omega
      have hmono := list_getElem_mono_of_pairwise hsb (show j + 1 ≤ j + soff by omega) (by omega)
      omega
    · have hj_eq : j = kb - 2 := by omega
      have hmono := list_getElem_mono_of_pairwise hsb (show kb - 1 ≤ j + soff by omega) (by omega)
      omega
  have hmax_kb_eq_p : maxSum Lb kb = p := by
    have h := s3_maxSum_succ_eq (L := Lb) (k := kb - 1) (by omega)
    rw [show kb - 1 + 1 = kb by omega] at h
    have hidx : Lb[Lb.length - 1 - (kb - 1)]'(by omega) = Lb[Lb.length - kb]'(by omega) := by
      congr 1; omega
    rw [hidx] at h; omega
  set s1 : Multiset ℕ := ((Lb.drop (Lb.length - kb) : List ℕ) : Multiset ℕ)
  set s2 : Multiset ℕ := ((Lb.take (Lb.length - kb) : List ℕ) : Multiset ℕ)
  have hsplit : (Lb : Multiset ℕ) = s1 + s2 := by
    dsimp only [s1, s2]; rw [add_comm, Multiset.coe_add, List.take_append_drop]
  have h4in : (4 : ℕ) ∈ s1 := by
    dsimp only [s1]; rw [Multiset.mem_coe]
    have : (Lb.drop (Lb.length - kb))[kb - 1]'(by simp only [List.length_drop]; omega) =
        Lb[Lb.length - 1]'(by omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hlast4, ← this]; exact List.getElem_mem _
  exact s3_k1_parity_opWB hh2 hp5 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
    hLb_pos hLc_all2 hp_kc hkc_lt hh1_lo hh1_hi hkb_kc_h1 hsplit
    (by simp only [s1, Multiset.coe_card, List.length_drop]; omega) h4in (by decide)
    (by dsimp only [s1]; rw [Multiset.sum_coe]; change p + 4 ≤ 4 + maxSum Lb kb; omega)
    (by dsimp only [s1]; rw [Multiset.sum_coe]; change maxSum Lb kb ≤ p; omega)

private lemma s3_k1_parity_w4_last3 {d h p q kb kc h1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpq : p ≤ q) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hp_kc : p = 2 * kc + 1) (hkb2 : 2 ≤ kb) (hkb_lt : kb < Lb.length)
    (hLb0_eq2 : Lb[0]'(by omega) = 2) (hLb1_ge3 : 3 ≤ Lb[1]'(by omega))
    (hlast3 : Lb[Lb.length - 1]'(by omega) = 3)
    (hmin_ge : p - 2 ≤ minSum Lb kb) (hmin_hi : minSum Lb kb ≤ p - 1)
    (hprev_b : maxSum Lb (kb - 1) + 3 < p)
    (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_tail3 : ∀ i (hi : i < Lb.length), 1 ≤ i → Lb[i]'hi = 3 := fun i hi hi1 => by
    have hge := list_getElem_mono_of_pairwise hsb hi1 hi
    have hle := list_getElem_mono_of_pairwise hsb (show i ≤ Lb.length - 1 by omega) (by omega)
    omega
  have hLb_eq_rep : Lb = 2 :: List.replicate (Lb.length - 1) 3 := by
    apply List.ext_getElem (by simp only [List.length_cons, List.length_replicate]; omega)
    intro i h1_i h2_i
    cases i with
    | zero => exact hLb0_eq2
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_replicate]
      exact hLb_tail3 (j + 1) h1_i (by omega)
  have hmin_val : minSum Lb kb = 2 + 3 * (kb - 1) := by
    unfold minSum
    rw [hLb_eq_rep]
    have : (2 :: List.replicate (Lb.length - 1) 3).take kb =
        2 :: List.replicate (kb - 1) 3 := by
      cases kb with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.take_replicate,
          Nat.min_eq_left (show m ≤ Lb.length - 1 by omega), Nat.add_sub_cancel]
    rw [this, List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
  have hmax_pred_val : maxSum Lb (kb - 1) = 3 * (kb - 1) := by
    unfold maxSum
    have h3all : ∀ x ∈ Lb.drop (Lb.length - (kb - 1)), x = 3 := fun x hx => by
      rcases List.getElem_of_mem hx with ⟨j, hj, hej⟩
      rw [List.getElem_drop] at hej
      rw [← hej]; exact hLb_tail3 _ (by simp only [List.length_drop] at hj; omega) (by omega)
    have hle := list_sum_le_length_mul (a := 3) (fun x hx => le_of_eq (h3all x hx))
    have hge := list_length_mul_le_sum (a := 3) (fun x hx => ge_of_eq (h3all x hx))
    simp only [List.length_drop] at hle hge; omega
  have h3kb : 3 * kb = p - 1 := by omega
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 2)
      (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
    simpa [Multiset.coe_card] using this
  have hb_sum : 4 + 2 + 3 * (Lb.length - 1) = d := by
    have := hb.2.1
    rw [hb_eq, hLb_eq_rep] at this
    simp only [multiset_coe_cons_eq, Multiset.coe_replicate, Multiset.sum_cons,
      Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hc_sum : 3 + 2 * Lc.length = d := by
    have := hc.2.1; rw [hc_eq, hLc_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hb_card : b.card = Lb.length + 1 := by rw [hb_eq, Multiset.card_cons, Multiset.coe_card]
  have hc_card : c.card = Lc.length + 1 := by rw [hc_eq, Multiset.card_cons, Multiset.coe_card]
  set h2 := h - 1 - h1
  have hd_eq : 12 * (h1 + h2) + 15 = d := by omega
  have hp_eq : 12 * h1 + 7 = p := by omega
  have hq_eq : 12 * h2 + 7 = q := by omega
  have hLb_len : 4 * (h1 + h2) + 3 = Lb.length - 1 := by omega
  have hLc_len : 6 * (h1 + h2) + 6 = Lc.length := by omega
  exact h2_real_cast hd_eq
    (by rw [ha_eq, hp_eq, hq_eq])
    (by rw [hb_eq, hLb_eq_rep, multiset_coe_cons_eq, Multiset.coe_replicate, hLb_len])
    (by rw [hc_eq, hLc_rep, hLc_len])
    (s1_base15_family h1 h2)

private lemma s3_k1_parity_lc_all2 {p s kc : ℕ} {Lc : List ℕ}
    (hp5 : 5 ≤ p) (hs1 : 1 ≤ s) (hLc_len2 : 2 ≤ Lc.length)
    (hsc : Lc.Pairwise (· ≤ ·)) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hkc_le_len : kc ≤ Lc.length)
    (hkc_min_ge : p ≤ maxSum Lc kc + 2)
    (hkc_min_lt : ∀ k < kc, maxSum Lc k + 2 < p)
    (hkc_max_le : minSum Lc kc + 1 ≤ p)
    (hkc_max_gt : ∀ k ≤ Lc.length, kc < k → p + s < minSum Lc k + 1)
    (hp_le_sum : p + 1 ≤ Lc.sum) :
    kc < Lc.length ∧ 1 ≤ kc ∧ (∀ y ∈ Lc, y = 2) ∧ p = 2 * kc + 1 ∧ s = 1 := by
  have hkc_lt : kc < Lc.length := by
    by_contra hge
    have heq : kc = Lc.length := by omega
    have hms : minSum Lc kc = Lc.sum := by unfold minSum; rw [heq, List.take_length]
    omega
  have hkc1 : 1 ≤ kc := by
    by_contra h0
    have h0' : kc = 0 := by omega
    have hms : maxSum Lc 0 = 0 := by unfold maxSum; simp
    rw [h0', hms] at hkc_min_ge; omega
  have h1nLc : 1 ∉ Lc := by
    intro h1in
    have hLc0 : Lc[0]'(by omega) = 1 := by
      rcases List.getElem_of_mem h1in with ⟨i, hi, hei⟩
      have hle := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi
      have hge := hLc_pos Lc[0] (List.getElem_mem (by omega))
      omega
    have hprev := hkc_min_lt (kc - 1) (by omega)
    have hstep := maxSum_succ_le_add_max (L := Lc) (k := kc - 1) (w := 2) (by omega) hLc_le2
    rw [show kc - 1 + 1 = kc by omega] at hstep
    have hgc := minSum_succ_le_maxSum_add_one hsc hkc_lt hLc0
    have hnext := hkc_max_gt (kc + 1) (by omega) (by omega)
    omega
  have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
    have ha := hLc_pos y hy
    have hb' := hLc_le2 y hy
    have hne : y ≠ 1 := fun heq => h1nLc (heq ▸ hy)
    omega
  have hLc_min : ∀ k ≤ Lc.length, minSum Lc k = 2 * k := fun k hk => by
    have hle := list_sum_le_length_mul (L := Lc.take k) (a := 2)
      (fun y hy => le_of_eq (hLc_all2 y (List.mem_of_mem_take hy)))
    have hge := list_length_mul_le_sum (L := Lc.take k) (a := 2)
      (fun y hy => ge_of_eq (hLc_all2 y (List.mem_of_mem_take hy)))
    unfold minSum; simp only [List.length_take, Nat.min_eq_left hk] at hle hge; omega
  have hLc_max : ∀ k ≤ Lc.length, maxSum Lc k = 2 * k := fun k hk => by
    have hle := list_sum_le_length_mul (L := Lc.drop (Lc.length - k)) (a := 2)
      (fun y hy => le_of_eq (hLc_all2 y (List.mem_of_mem_drop hy)))
    have hge := list_length_mul_le_sum (L := Lc.drop (Lc.length - k)) (a := 2)
      (fun y hy => ge_of_eq (hLc_all2 y (List.mem_of_mem_drop hy)))
    unfold maxSum; simp only [List.length_drop, show Lc.length - (Lc.length - k) = k by omega] at hle hge
    omega
  have hp_kc : p = 2 * kc + 1 ∧ s = 1 := by
    have hprev := hkc_min_lt (kc - 1) (by omega)
    rw [hLc_max (kc - 1) (by omega)] at hprev
    have hnext := hkc_max_gt (kc + 1) (by omega) (by omega)
    rw [hLc_min (kc + 1) (by omega)] at hnext
    omega
  exact ⟨hkc_lt, hkc1, hLc_all2, hp_kc.1, hp_kc.2⟩

private lemma s3_k1_parity_w4 {d h p q kb kc h1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpq : p ≤ q) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < 4) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hnot_sp1_b : ∃ x ∈ b.erase 1, x ≠ 4 ∧ x ≠ 3)
    (hp_kc : p = 2 * kc + 1) (hkc_lt : kc < Lc.length)
    (hLb_len2 : 2 ≤ Lb.length) (hkb1 : 1 ≤ kb) (hkb_lt : kb < Lb.length)
    (hlast_ge3 : 3 ≤ Lb[Lb.length - 1]'(by omega))
    (hsum2 : 5 ≤ Lb[0]'(by omega) + Lb[1]'(by omega))
    (hmin_ge : p - 2 ≤ minSum Lb kb) (hmin_hi : minSum Lb kb ≤ p - 1)
    (hprev_b : maxSum Lb (kb - 1) + 3 < p)
    (hmin_kb_step : minSum Lb kb = minSum Lb (kb - 1) + Lb[kb - 1]'(by omega))
    (hh1_lo : 1 ≤ h1) (hh1_hi : h1 ≤ h - 2) (hkb_kc_h1 : kb + kc + 2 * h1 = p - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb0_le2 : Lb[0]'(by omega) ≤ 2 := by
    rcases hnot_sp1_b with ⟨x, hx, hxw, hxw1⟩
    have hxm := Multiset.mem_of_mem_erase hx
    rw [hb_eq, Multiset.mem_cons] at hxm
    rcases hxm with rfl | hxm
    · omega
    · rcases List.getElem_of_mem (Multiset.mem_coe.mp hxm) with ⟨i, hi, hei⟩
      have hle := list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
      have hxle := hLb_le x (Multiset.mem_coe.mp hxm)
      omega
  have hLb0_eq2 : Lb[0]'(by omega) = 2 := by
    by_contra hne
    have h01 : Lb[0]'(by omega) = 1 := by
      have := hLb_pos Lb[0] (List.getElem_mem (by omega)); omega
    have h14 : Lb[1]'(by omega) = 4 := by
      have := hLb_le Lb[1] (List.getElem_mem (by omega)); omega
    rcases hLb_mid with ⟨x, hx, hx2, hx4⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, hei⟩
    cases i with
    | zero => omega
    | succ j =>
      have := list_getElem_mono_of_pairwise hsb (show 1 ≤ j + 1 by omega) hi
      omega
  have hLb1_ge3 : 3 ≤ Lb[1]'(by omega) := by omega
  have hkb2 : 2 ≤ kb := by
    by_contra hlt2
    have hkb1' : kb = 1 := by omega
    have hm1 : minSum Lb 1 = Lb[0]'(by omega) := by
      have h := s3_minSum_succ_eq (L := Lb) (k := 0) (by omega)
      rw [Nat.zero_add] at h
      have hm0 : minSum Lb 0 = 0 := by unfold minSum; simp
      omega
    rw [hkb1', hm1] at hmin_ge; omega
  have hlast_le4 : Lb[Lb.length - 1]'(by omega) ≤ 4 := hLb_le _ (List.getElem_mem (by omega))
  by_cases hlast4 : Lb[Lb.length - 1]'(by omega) = 4
  · exact s3_k1_parity_w4_last4 hh2 hp5 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hsb hLb_pos hLb_le hLc_all2 hp_kc hkc_lt hkb2 hkb_lt hLb0_eq2 hlast4
      hmin_ge hprev_b hmin_kb_step hh1_lo hh1_hi hkb_kc_h1
  · exact s3_k1_parity_w4_last3 hh2 hp5 hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hsb hLc_all2 hp_kc hkb2 hkb_lt hLb0_eq2 hLb1_ge3 (by omega)
      hmin_ge hmin_hi hprev_b hkb_kc_h1

private lemma s3_k1_parity_core {d h p q w kb kc : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpq : p ≤ q) (hpqs : p + q + 1 = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw4 : 4 ≤ w)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hnot_sp1_b : ∃ x ∈ b.erase 1, x ≠ w ∧ x ≠ w - 1)
    (hp_kc : p = 2 * kc + 1) (hkc_lt : kc < Lc.length)
    (hLb_len2 : 2 ≤ Lb.length) (hkb_lt : kb < Lb.length)
    (hkb_min_lt : ∀ k < kb, maxSum Lb k + (w - 1) < p)
    (hkb_max_le : minSum Lb kb + 1 ≤ p)
    (hkb_max_gt : ∀ k ≤ Lb.length, kb < k → p + 1 < minSum Lb k + 1)
    (hT_hi : kb + kc ≤ p - 4) (hT_par : (p - 2 - (kb + kc)) % 2 = 0)
    (hh1_hi : (p - 2 - (kb + kc)) / 2 ≤ h - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hhead2_of_kb1 : 1 ≤ kb → w + 1 ≤ Lb[0]'(by omega) + Lb[1]'(by omega) := fun hkb1 => by
    have hprev := hkb_min_lt (kb - 1) (by omega)
    have hnext := hkb_max_gt (kb + 1) (by omega) (by omega)
    have htwo := s3_minSum_succ_le_two_head_add_maxSum_pred hsb hkb1 hkb_lt
    omega
  have hlast_ge3 : 3 ≤ Lb[Lb.length - 1]'(by omega) := by
    by_cases hkb0 : kb = 0
    · have hnext := hkb_max_gt 1 (by omega) (by omega)
      have hm1 : minSum Lb 1 = Lb[0]'(by omega) := by
        have h := s3_minSum_succ_eq (L := Lb) (k := 0) (by omega)
        rw [Nat.zero_add] at h
        have hm0 : minSum Lb 0 = 0 := by unfold minSum; simp
        omega
      have hmono := list_getElem_mono_of_pairwise hsb (Nat.zero_le (Lb.length - 1)) (by omega)
      omega
    · have hsum2 := hhead2_of_kb1 (by omega)
      have hm0 := list_getElem_mono_of_pairwise hsb (Nat.zero_le (Lb.length - 1)) (by omega)
      have hm1 := list_getElem_mono_of_pairwise hsb (show 1 ≤ Lb.length - 1 by omega) (by omega)
      omega
  set h1 := (p - 2 - (kb + kc)) / 2
  have hh1_lo : 1 ≤ h1 := by omega
  have hkb_kc_h1 : kb + kc + 2 * h1 = p - 2 := by omega
  have hmin_lo : p + 1 ≤ minSum Lb kb + w := by
    have hnext := hkb_max_gt (kb + 1) (by omega) (by omega)
    rw [s3_minSum_succ_eq hkb_lt] at hnext
    have hle := hLb_le Lb[kb] (List.getElem_mem hkb_lt)
    omega
  have hmin_hi : minSum Lb kb ≤ p - 1 := by omega
  by_cases hcaseA : minSum Lb kb ≤ p - 3
  · exact s3_k1_parity_caseA hh2 hp5 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_all2 hp_kc hkc_lt hkb_lt hLb_len2 hlast_ge3 hh1_lo hh1_hi hkb_kc_h1
      hmin_lo hcaseA
  have hmin_ge : p - 2 ≤ minSum Lb kb := by omega
  have hkb1 : 1 ≤ kb := by
    by_contra h0
    have h0' : kb = 0 := by omega
    have hm0 : minSum Lb 0 = 0 := by unfold minSum; simp
    rw [h0', hm0] at hmin_ge; omega
  have hprev_b := hkb_min_lt (kb - 1) (by omega)
  have hmin_pred_le : minSum Lb (kb - 1) ≤ maxSum Lb (kb - 1) :=
    minSum_le_maxSum hsb (by omega)
  have hmin_kb_step : minSum Lb kb = minSum Lb (kb - 1) + Lb[kb - 1]'(by omega) := by
    have := s3_minSum_succ_eq (L := Lb) (k := kb - 1) (by omega)
    rwa [show kb - 1 + 1 = kb by omega] at this
  by_cases hB1 : 6 ≤ w ∨ (w = 5 ∧ minSum Lb kb = p - 1)
  · have hWa3 : 3 ≤ Lb[kb - 1]'(by omega) := by omega
    have htake_split : (Lb : Multiset ℕ) = ((Lb.take kb : List ℕ) : Multiset ℕ) +
        ((Lb.drop kb : List ℕ) : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop]
    have hWa_in : Lb[kb - 1]'(by omega) ∈ ((Lb.take kb : List ℕ) : Multiset ℕ) := by
      rw [Multiset.mem_coe]
      have : (Lb.take kb)[kb - 1]'(by simp only [List.length_take]; omega) = Lb[kb - 1]'(by omega) :=
        List.getElem_take
      rw [← this]; exact List.getElem_mem _
    exact s3_k1_parity_opWB hh2 hp5 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_all2 hp_kc hkc_lt hh1_lo hh1_hi hkb_kc_h1 htake_split
      (by simp only [Multiset.coe_card, List.length_take]; omega) hWa_in hWa3
      (by rw [Multiset.sum_coe]; change p + 4 ≤ w + minSum Lb kb; omega)
      (by rw [Multiset.sum_coe]; change minSum Lb kb ≤ p; omega)
  have hw45 : (w = 5 ∧ minSum Lb kb = p - 2) ∨ w = 4 := by omega
  rcases hw45 with ⟨rfl, hmin_eq⟩ | rfl
  · exact s3_k1_parity_w5 hh2 hp5 hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hsb hLb_pos hLb_le hLb_mid hLc_all2 hp_kc hkc_lt hLb_len2 hkb1 hkb_lt hlast_ge3
      (hhead2_of_kb1 hkb1) hprev_b hh1_lo hh1_hi hkb_kc_h1 hmin_eq
  · exact s3_k1_parity_w4 hh2 hp5 hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hsb hLb_pos hLb_le hLb_mid hLc_all2 hnot_sp1_b hp_kc hkc_lt hLb_len2 hkb1 hkb_lt
      hlast_ge3 (hhead2_of_kb1 hkb1) hmin_ge hmin_hi hprev_b hmin_kb_step hh1_lo hh1_hi hkb_kc_h1

private lemma s3_k1_parity {d h p q s w : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < 3)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hlo_eq_hi : gcMinK Lb w p + gcMinK Lc 3 p = gcMaxK Lb w (p + s) + gcMaxK Lc 3 (p + s))
    (hT_lo : 1 ≤ gcMinK Lb w p + gcMinK Lc 3 p)
    (hT_hi : gcMinK Lb w p + gcMinK Lc 3 p ≤ p - 4)
    (hT_par : (p - 2 - (gcMinK Lb w p + gcMinK Lc 3 p)) % 2 = 0)
    (hh1_hi : (p - 2 - (gcMinK Lb w p + gcMinK Lc 3 p)) / 2 ≤ h - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp5 : 5 ≤ p := by omega
  have hLb_len2 : 2 ≤ Lb.length := by
    rw [hb_eq, Multiset.card_cons, Multiset.coe_card] at hb3; omega
  have hLc_len2 : 2 ≤ Lc.length := by
    rw [hc_eq, Multiset.card_cons, Multiset.coe_card] at hc3; omega
  have hLb_sum : Lb.sum + w = d := by
    have := hb.2.1; rw [hb_eq, Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hLc_sum : Lc.sum + 3 = d := by
    have := hc.2.1; rw [hc_eq, Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < 3 := Or.inr (let ⟨y, hy, _, hy3⟩ := hLc_mid; ⟨y, hy, hy3⟩)
  set kb := gcMinK Lb w p
  set kc := gcMinK Lc 3 p
  have hkb_le1 : kb ≤ gcMaxK Lb w p :=
    gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b
  have hkb_le2 : gcMaxK Lb w p ≤ gcMaxK Lb w (p + s) :=
    gcMaxK_mono (by omega) (by omega) (by omega) (by omega)
  have hkc_le1 : kc ≤ gcMaxK Lc 3 p :=
    gcMinK_le_gcMaxK hsc hLc_pos (fun y hy => le_trans (hLc_le2 y hy) (by omega))
      (by omega) (by omega) (by omega) hna_c
  have hkc_le2 : gcMaxK Lc 3 p ≤ gcMaxK Lc 3 (p + s) :=
    gcMaxK_mono (by omega) (by omega) (by omega) (by omega)
  have hkb_max_p : gcMaxK Lb w p = kb := by omega
  have hkb_max_ps : gcMaxK Lb w (p + s) = kb := by omega
  have hkc_max_p : gcMaxK Lc 3 p = kc := by omega
  have hkc_max_ps : gcMaxK Lc 3 (p + s) = kc := by omega
  have hkc_spec_min := gcMinK_spec (L := Lc) (w := 3) (t := p) (by omega)
  have hkc_spec_max_p := gcMaxK_spec (L := Lc) (w := 3) (t := p) (by omega) (by omega) (by omega)
  have hkc_spec_max_ps := gcMaxK_spec (L := Lc) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
  rw [hkc_max_p] at hkc_spec_max_p
  rw [hkc_max_ps] at hkc_spec_max_ps
  have hkb_spec_min := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  have hkb_spec_max_p := gcMaxK_spec (L := Lb) (w := w) (t := p) (by omega) (by omega) (by omega)
  have hkb_spec_max_ps := gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  rw [hkb_max_p] at hkb_spec_max_p
  rw [hkb_max_ps] at hkb_spec_max_ps
  rcases s3_k1_parity_lc_all2 hp5 hs1 hLc_len2 hsc hLc_pos hLc_le2
      hkc_spec_min.1 hkc_spec_min.2.1 hkc_spec_min.2.2 hkc_spec_max_p.2.1 hkc_spec_max_ps.2.2
      (by omega) with ⟨hkc_lt, _, hLc_all2, hp_kc, hs_eq1⟩
  subst hs_eq1
  have hkb_lt : kb < Lb.length := by
    by_contra hge
    have heq : kb = Lb.length := by omega
    have hms : minSum Lb kb = Lb.sum := by unfold minSum; rw [heq, List.take_length]
    have h1 := hkb_spec_max_p.2.1; rw [hms] at h1
    have h0 := hkb_spec_min.2.2 0 (by omega)
    have hm0 : maxSum Lb 0 = 0 := by unfold maxSum; simp
    rw [hm0] at h0; omega
  have hnot_sp1_b : ∃ x ∈ b.erase 1, x ≠ w ∧ x ≠ w - 1 := by
    by_contra hall
    push Not at hall
    apply hnot_sp1
    refine ⟨w, 3, hw3, le_rfl, ?_, ?_⟩
    · intro x hx
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr (hall x hx hxw)
    · intro y hy
      have hym := Multiset.mem_of_mem_erase hy
      rw [hc_eq, Multiset.mem_cons] at hym
      rcases hym with rfl | hym
      · exact Or.inl rfl
      · exact Or.inr (hLc_all2 y (Multiset.mem_coe.mp hym))
  have hw4 : 4 ≤ w :=
    s3_k1_parity_w_ge4 hp5 hw3 hb_eq hsb hLb_pos hLb_le hLb_len2 hkb_lt hnot_sp1_b
      hkb_spec_min.2.1 hkb_spec_min.2.2 hkb_spec_max_ps.2.2
  have _ := hT_lo
  exact s3_k1_parity_core hh2 hp5 hpq hpqs ha_eq hb hc hbc_card hw4 hb_eq hc_eq
    hsb hLb_pos hLb_le hLb_mid hLc_all2 hnot_sp1_b hp_kc hkc_lt hLb_len2 hkb_lt
    hkb_spec_min.2.2 hkb_spec_max_p.2.1 hkb_spec_max_ps.2.2 hT_hi hT_par hh1_hi

-- =========================================================================
-- Export 4: s3_k1_lo_tight
-- =========================================================================

private lemma s3_k1_lo_tight_w3_b1 {d h p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 3 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hp49 : 4 ≤ p ∧ p ≤ 9)
    (hLb_cnt1 : 2 ≤ (Lb : Multiset ℕ).count 1)
    (hLb_cnt2 : 1 ≤ (Lb : Multiset ℕ).count 2)
    (hLb_cnt3 : 8 ≤ (Lb : Multiset ℕ).count 3)
    (hLc_cnt2 : 6 ≤ (Lc : Multiset ℕ).count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgo : ∀ (b2 c2 : Multiset ℕ) (d2 w2 v2 : ℕ),
      b2 ≤ (Lb : Multiset ℕ) → c2 ≤ (Lc : Multiset ℕ) →
      p ≤ d2 → d2 ≤ p + s → b2.card + c2.card = p - 1 →
      1 ≤ w2 → w2 < 3 → 1 ≤ v2 → v2 < 3 →
      3 ≤ (3 - w2) + (3 - v2) → 3 ≤ w2 + v2 →
      w2 + b2.sum = d2 → v2 + c2.sum = d2 → 1 ∈ b2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z :=
    fun b2 c2 d2 w2 v2 hb2 hc2 hdlo hdhi hc2c hw2l hw2h hv2l hv2h hwv1 hwv2 hbs hcs h1 =>
      s3_sh_glue_leaf2_p (d2 := d2) (w2 := w2) (v2 := v2)
        hh2 (by omega) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos hb2 hc2 hdlo hdhi hc2c hw2l hw2h hv2l hv2h hwv1 hwv2 hbs hcs (Or.inl h1)
  have hp_cases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgo (Multiset.replicate 1 1 + Multiset.replicate 1 2 + Multiset.replicate 0 3)
      (Multiset.replicate 0 1 + Multiset.replicate 1 2 + Multiset.replicate 0 3) 4 1 2
      (s3_ms_le_of_counts_123 (by omega) hLb_cnt2 (Nat.zero_le _))
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 1 1 + Multiset.replicate 1 2 + Multiset.replicate 0 3)
      (Multiset.replicate 0 1 + Multiset.replicate 2 2 + Multiset.replicate 0 3) 5 2 1
      (s3_ms_le_of_counts_123 (by omega) hLb_cnt2 (Nat.zero_le _))
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 2 1 + Multiset.replicate 0 2 + Multiset.replicate 1 3)
      (Multiset.replicate 0 1 + Multiset.replicate 2 2 + Multiset.replicate 0 3) 6 1 2
      (s3_ms_le_of_counts_123 hLb_cnt1 (Nat.zero_le _) (by omega))
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 2 1 + Multiset.replicate 0 2 + Multiset.replicate 1 3)
      (Multiset.replicate 0 1 + Multiset.replicate 3 2 + Multiset.replicate 0 3) 7 2 1
      (s3_ms_le_of_counts_123 hLb_cnt1 (Nat.zero_le _) (by omega))
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 2 1 + Multiset.replicate 1 2 + Multiset.replicate 1 3)
      (Multiset.replicate 0 1 + Multiset.replicate 3 2 + Multiset.replicate 0 3) 8 1 2
      (s3_ms_le_of_counts_123 hLb_cnt1 hLb_cnt2 (by omega))
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 2 1 + Multiset.replicate 1 2 + Multiset.replicate 1 3)
      (Multiset.replicate 0 1 + Multiset.replicate 4 2 + Multiset.replicate 0 3) 9 2 1
      (s3_ms_le_of_counts_123 hLb_cnt1 hLb_cnt2 (by omega))
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)

private lemma s3_k1_lo_tight_w3_c1 {d h p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 3 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hp49 : 4 ≤ p ∧ p ≤ 9)
    (hLb_cnt2 : 1 ≤ (Lb : Multiset ℕ).count 2)
    (hLb_cnt3 : 8 ≤ (Lb : Multiset ℕ).count 3)
    (hLc_cnt1 : 2 ≤ (Lc : Multiset ℕ).count 1)
    (hLc_cnt2 : 6 ≤ (Lc : Multiset ℕ).count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgo : ∀ (b2 c2 : Multiset ℕ) (d2 w2 v2 : ℕ),
      b2 ≤ (Lb : Multiset ℕ) → c2 ≤ (Lc : Multiset ℕ) →
      p ≤ d2 → d2 ≤ p + s → b2.card + c2.card = p - 1 →
      1 ≤ w2 → w2 < 3 → 1 ≤ v2 → v2 < 3 →
      3 ≤ (3 - w2) + (3 - v2) → 3 ≤ w2 + v2 →
      w2 + b2.sum = d2 → v2 + c2.sum = d2 → 1 ∈ c2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z :=
    fun b2 c2 d2 w2 v2 hb2 hc2 hdlo hdhi hc2c hw2l hw2h hv2l hv2h hwv1 hwv2 hbs hcs h1 =>
      s3_sh_glue_leaf2_p (d2 := d2) (w2 := w2) (v2 := v2)
        hh2 (by omega) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos hb2 hc2 hdlo hdhi hc2c hw2l hw2h hv2l hv2h hwv1 hwv2 hbs hcs (Or.inr h1)
  have hp_cases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgo (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 1 3)
      (Multiset.replicate 2 1 + Multiset.replicate 0 2 + Multiset.replicate 0 3) 4 1 2
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (Nat.zero_le _) (by omega))
      (s3_ms_le_of_counts_123 hLc_cnt1 (Nat.zero_le _) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 0 1 + Multiset.replicate 0 2 + Multiset.replicate 1 3)
      (Multiset.replicate 2 1 + Multiset.replicate 1 2 + Multiset.replicate 0 3) 5 2 1
      (s3_ms_le_of_counts_123 (Nat.zero_le _) (Nat.zero_le _) (by omega))
      (s3_ms_le_of_counts_123 hLc_cnt1 (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 0 1 + Multiset.replicate 1 2 + Multiset.replicate 1 3)
      (Multiset.replicate 2 1 + Multiset.replicate 1 2 + Multiset.replicate 0 3) 6 1 2
      (s3_ms_le_of_counts_123 (Nat.zero_le _) hLb_cnt2 (by omega))
      (s3_ms_le_of_counts_123 hLc_cnt1 (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 0 1 + Multiset.replicate 1 2 + Multiset.replicate 1 3)
      (Multiset.replicate 2 1 + Multiset.replicate 2 2 + Multiset.replicate 0 3) 7 2 1
      (s3_ms_le_of_counts_123 (Nat.zero_le _) hLb_cnt2 (by omega))
      (s3_ms_le_of_counts_123 hLc_cnt1 (by omega) (Nat.zero_le _))
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 0 1 + Multiset.replicate 1 2 + Multiset.replicate 2 3)
      (Multiset.replicate 1 1 + Multiset.replicate 3 2 + Multiset.replicate 0 3) 9 1 2
      (s3_ms_le_of_counts_123 (Nat.zero_le _) hLb_cnt2 (by omega))
      (s3_ms_le_of_counts_123 (by omega) (by omega) (Nat.zero_le _))
      (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · exact hgo (Multiset.replicate 0 1 + Multiset.replicate 1 2 + Multiset.replicate 2 3)
      (Multiset.replicate 1 1 + Multiset.replicate 4 2 + Multiset.replicate 0 3) 10 2 1
      (s3_ms_le_of_counts_123 (Nat.zero_le _) hLb_cnt2 (by omega))
      (s3_ms_le_of_counts_123 (by omega) (by omega) (Nat.zero_le _))
      (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (by simp)

private lemma s3_k1_lo_tight_w3 {d h p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 3 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 3)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < 3)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hp49 : 4 ≤ p ∧ p ≤ 9)
    (hc2_ge : (Lc : Multiset ℕ).count 2 = b.card + 2 * h + s - 2)
    (hb_sum_id : b.sum = 2 * b.card + 4 * h + 2 * s + (Lc : Multiset ℕ).count 1 - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb13 : ∀ x ∈ b, 1 ≤ x ∧ x ≤ 3 := fun x hx => by
    rw [hb_eq, Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ⟨hLb_pos x (Multiset.mem_coe.mp hx), hLb_le x (Multiset.mem_coe.mp hx)⟩
  have hc13 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 3 := fun y hy => by
    rw [hc_eq, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · have := hLc_pos y (Multiset.mem_coe.mp hy); have := hLc_le2 y (Multiset.mem_coe.mp hy); omega
  have h123 := multiset_card_sum_123 (m := b) (fun x hx => (hb13 x hx).1) (fun x hx => (hb13 x hx).2)
  have hLb_cnt3 : 8 ≤ (Lb : Multiset ℕ).count 3 := by
    have h3 : b.count 3 = (Lb : Multiset ℕ).count 3 + 1 := by
      rw [hb_eq, Multiset.count_cons_self]
    omega
  have hLb_cnt2 : 1 ≤ (Lb : Multiset ℕ).count 2 := by
    rcases hLb_mid with ⟨x, hx, hx2, hx3⟩
    have : x = 2 := by omega
    exact Multiset.count_pos.mpr (Multiset.mem_coe.mpr (this ▸ hx))
  have hLc_cnt2 : 6 ≤ (Lc : Multiset ℕ).count 2 := by omega
  rcases s3_not_sp1_le3 hb13 hc13 hnot_sp1 with h2b1 | h2c1
  · have hLb_cnt1 : 2 ≤ (Lb : Multiset ℕ).count 1 := by
      rw [hb_eq, Multiset.count_cons_of_ne (by decide)] at h2b1; exact h2b1
    exact s3_k1_lo_tight_w3_b1 hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos hp49 hLb_cnt1 hLb_cnt2 hLb_cnt3 hLc_cnt2
  · have hLc_cnt1 : 2 ≤ (Lc : Multiset ℕ).count 1 := by
      rw [hc_eq, Multiset.count_cons_of_ne (by decide)] at h2c1; exact h2c1
    exact s3_k1_lo_tight_w3_c1 hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos hp49 hLb_cnt2 hLb_cnt3 hLc_cnt1 hLc_cnt2

private lemma s3_ms_card_sum_12345 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 1 ≤ x) (hle5 : ∀ x ∈ m, x ≤ 5) :
    m.card = m.count 1 + m.count 2 + m.count 3 + m.count 4 + m.count 5 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 + 4 * m.count 4 + 5 * m.count 5 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx1 := hpos x (Multiset.mem_cons_self x s)
    have hx5 := hle5 x (Multiset.mem_cons_self x s)
    have hih := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle5 y (Multiset.mem_cons_of_mem hy))
    have hcases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      (simp; omega)

private lemma s3_k1_lo_tight_p45_w5_pure {d h q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : 5 ≤ q) (hs1 : 1 ≤ s) (hpqs : 5 + q + s = d)
    (ha_eq : a = 5 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 5 + q)
    (hb_eq : b = 5 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_all3 : ∀ x ∈ (Lb : Multiset ℕ), x = 3)
    (hLc_all2 : ∀ y ∈ (Lc : Multiset ℕ), y = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 3 := by
    simpa [Multiset.coe_card] using multiset_eq_replicate_of_all_eq hLb_all3
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    simpa [Multiset.coe_card] using multiset_eq_replicate_of_all_eq hLc_all2
  have hb_sum : 5 + 3 * Lb.length = d := by
    have := hb.2.1; rw [hb_eq, hLb_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hc_sum : 3 + 2 * Lc.length = d := by
    have := hc.2.1; rw [hc_eq, hLc_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hb_card : b.card = Lb.length + 1 := by rw [hb_eq, Multiset.card_cons, Multiset.coe_card]
  have hc_card : c.card = Lc.length + 1 := by rw [hc_eq, Multiset.card_cons, Multiset.coe_card]
  have hLb_len : Lb.length = 4 * h + 2 * s - 4 := by omega
  have hLc_len : Lc.length = 6 * h + 3 * s - 5 := by omega
  by_cases hs2 : 2 ≤ s
  · have hgcd1 : (((4 - 1) ::ₘ ({3} : Multiset ℕ)) + {2, 2, 2}).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_two_odd (by simp) (u := 3) (by simp) ⟨1, rfl⟩
    have ht1 : HasR1Edge 7 5 (4 ::ₘ ({3} : Multiset ℕ)) (1 ::ₘ {2, 2, 2}) 4 1 := by
      have hraw := hasR1Edge_h0_of_gt (d := 7) (w := 4) (v := 1)
        (br := {3}) (cr := {2, 2, 2}) (by decide) (by decide) (by simp)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp) (by simp) (by rw [hgcd1]; simp)
      exact hasR1Edge_cast rfl (by simp) hraw
    have ht2 : HasR1Edge (d - 7) q (1 ::ₘ Multiset.replicate (Lb.length - 1) 3)
        (2 ::ₘ Multiset.replicate (Lc.length - 3) 2) 1 2 :=
      hasR1Edge_universal (h := h) (by omega) (by omega) (by omega)
        le_rfl (by decide) (by decide)
        (fun x hx => by rw [Multiset.mem_replicate] at hx; omega)
        (fun y hy => by rw [Multiset.mem_replicate] at hy; omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
    have hres := glue_2edge_r1 ht1 ht2
    exact h2_real_cast (by omega)
      (by rw [ha_eq, show 7 - 5 + (d - 7 - q) = s by omega])
      (by rw [hb_eq, hLb_rep, Multiset.singleton_add, ← Multiset.replicate_succ,
            show Lb.length - 1 + 1 = Lb.length by omega])
      (by rw [hc_eq, hLc_rep]
          have h23 : ({2, 2, 2} : Multiset ℕ) = Multiset.replicate 3 2 := rfl
          rw [h23, ← Multiset.replicate_add, show 3 + (Lc.length - 3) = Lc.length by omega])
      hres
  · have hs1' : s = 1 := by omega
    subst hs1'
    exact h2_real_cast (by omega)
      (by rw [ha_eq, show 12 * h - 7 = q by omega])
      (by rw [hb_eq, hLb_rep, show 4 * h - 2 = Lb.length by omega])
      (by rw [hc_eq, hLc_rep, show 6 * h - 2 = Lc.length by omega])
      (s1_base11_family h (by omega))

private lemma s3_k1_lo_tight_p45_w5 {d h p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp45 : p = 4 ∨ p = 5) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 5 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 5)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hc2_ge : 6 ≤ (Lc : Multiset ℕ).count 2)
    (hb_sum_id : b.sum = 2 * b.card + 4 * h + 2 * s + (Lc : Multiset ℕ).count 1 - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_cs := s3_ms_card_sum_12345 (m := b)
    (fun x hx => hb.1 x hx)
    (fun x hx => by
      rw [hb_eq, Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hLb_le x (Multiset.mem_coe.mp hx))
  have hLb_cnt345 : 6 ≤ (Lb : Multiset ℕ).count 3 + 2 * (Lb : Multiset ℕ).count 4 +
      3 * (Lb : Multiset ℕ).count 5 := by
    have hc3 : b.count 3 = (Lb : Multiset ℕ).count 3 := by
      rw [hb_eq, Multiset.count_cons_of_ne (by decide)]
    have hc4 : b.count 4 = (Lb : Multiset ℕ).count 4 := by
      rw [hb_eq, Multiset.count_cons_of_ne (by decide)]
    have hc5 : b.count 5 = (Lb : Multiset ℕ).count 5 + 1 := by
      rw [hb_eq, Multiset.count_cons_self]
    omega
  rcases multiset_sub_replicate (m := (Lc : Multiset ℕ)) (v := 2) (k := 3) (by omega) with ⟨c_r3, hc_r3⟩
  have hc_dec2 : c = 3 ::ₘ 2 ::ₘ ({2} + (2 ::ₘ c_r3)) := by
    rw [hc_eq, hc_r3, Multiset.singleton_add]
    have : Multiset.replicate 3 2 = 2 ::ₘ 2 ::ₘ 2 ::ₘ 0 := rfl
    rw [this]; simp [Multiset.cons_add]
  have hc_dec3 : c = 3 ::ₘ 2 ::ₘ ({2, 2} + c_r3) := by
    rw [hc_eq, hc_r3]
    have : Multiset.replicate 3 2 = 2 ::ₘ 2 ::ₘ 2 ::ₘ 0 := rfl
    rw [this]; simp [Multiset.cons_add]
  by_cases h45 : (4 : ℕ) ∈ (Lb : Multiset ℕ) ∨ (5 : ℕ) ∈ (Lb : Multiset ℕ)
  · have hWa : ∃ Wa, Wa ∈ (Lb : Multiset ℕ) ∧ (Wa = 4 ∨ Wa = 5) := by
      rcases h45 with h4 | h5
      · exact ⟨4, h4, Or.inl rfl⟩
      · exact ⟨5, h5, Or.inr rfl⟩
    rcases hWa with ⟨Wa, hWa_in, hWa45⟩
    have hb_dec : b = 5 ::ₘ Wa ::ₘ (0 + (Lb : Multiset ℕ).erase Wa) := by
      rw [zero_add, hb_eq, Multiset.cons_erase hWa_in]
    rcases hp45 with rfl | rfl
    · exact s3_r2_opWW_h0_hg (d1 := 3) (w1 := 2) (w2 := 3) (v1 := 1) (v2 := 2)
        hh2 le_rfl hpq hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec2
        (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
    · exact s3_r2_opWW_h0_hg (d1 := 5) (w1 := 4) (w2 := 1) (v1 := 1) (v2 := 2)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec3
        (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
  · push Not at h45
    have h4cnt0 : (Lb : Multiset ℕ).count 4 = 0 := Multiset.count_eq_zero.mpr h45.1
    have h5cnt0 : (Lb : Multiset ℕ).count 5 = 0 := Multiset.count_eq_zero.mpr h45.2
    have hLb_cnt3 : 6 ≤ (Lb : Multiset ℕ).count 3 := by omega
    have h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ) := Multiset.count_pos.mp (by omega)
    rcases hp45 with rfl | rfl
    · have hb_dec : b = 5 ::ₘ 3 ::ₘ (0 + (Lb : Multiset ℕ).erase 3) := by
        rw [zero_add, hb_eq, Multiset.cons_erase h3Lb]
      have hc_dec : c = 2 ::ₘ 3 ::ₘ ({2} + (2 ::ₘ c_r3)) := by
        rw [Multiset.cons_swap 2 3]; exact hc_dec2
      exact s3_r2_opWB_h0_hg (d1 := 3) (w1 := 2) (w2 := 3) (v1 := 1) (v2 := 1)
        hh2 le_rfl hpq hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec
        rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
        (by decide) (by decide) (by simp) (by simp) (by simp)
    · by_cases h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ)
      · have h2er : (2 : ℕ) ∈ (Lb : Multiset ℕ).erase 3 :=
          (Multiset.mem_erase_of_ne (by decide)).mpr h2Lb
        have hb_dec : b = 3 ::ₘ 5 ::ₘ ({2} + ((Lb : Multiset ℕ).erase 3).erase 2) := by
          rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h2er,
            Multiset.cons_swap 3 5, Multiset.cons_erase h3Lb]
        exact s3_r2_opWW_h0_hg (d1 := 4) (w1 := 1) (w2 := 2) (v1 := 2) (v2 := 1)
          hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
      · by_cases h1Lb : (1 : ℕ) ∈ (Lb : Multiset ℕ)
        · have hb13 : ({1, 3} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
            rw [← Multiset.cons_erase h1Lb]
            exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr
              ((Multiset.mem_erase_of_ne (by decide)).mpr h3Lb))
          have hc22 : ({2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
            simpa [Multiset.replicate_succ] using
              s3_ms_le_of_counts_123 (M := (Lc : Multiset ℕ)) (a1 := 0) (a2 := 2) (a3 := 0)
                (Nat.zero_le _) (by omega) (Nat.zero_le _)
          exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 2) (v2 := 2)
            hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
            hLb_pos hLc_pos hb13 hc22
            (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by simp) (by simp) (Or.inl (by simp))
        · by_cases h1Lc : (1 : ℕ) ∈ (Lc : Multiset ℕ)
          · have hc122 : ({1, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
              have h1cnt : 1 ≤ (Lc : Multiset ℕ).count 1 := Multiset.count_pos.mpr h1Lc
              rw [show ({1, 2, 2} : Multiset ℕ) =
                Multiset.replicate 1 1 + Multiset.replicate 2 2 + Multiset.replicate 0 3 by decide]
              exact s3_ms_le_of_counts_123 h1cnt (by omega) (Nat.zero_le _)
            exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 3) (v2 := 1)
              hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
              hLb_pos hLc_pos (Multiset.singleton_le.mpr h3Lb) hc122
              (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by simp) (by simp) (Or.inr (by simp))
          · have hLb_all3 : ∀ x ∈ (Lb : Multiset ℕ), x = 3 := fun x hx => by
              have hlo := hLb_pos x (Multiset.mem_coe.mp hx)
              have hhi := hLb_le x (Multiset.mem_coe.mp hx)
              have hne1 : x ≠ 1 := fun heq => h1Lb (heq ▸ hx)
              have hne2 : x ≠ 2 := fun heq => h2Lb (heq ▸ hx)
              have hne4 : x ≠ 4 := fun heq => h45.1 (heq ▸ hx)
              have hne5 : x ≠ 5 := fun heq => h45.2 (heq ▸ hx)
              omega
            have hLc_all2 : ∀ y ∈ (Lc : Multiset ℕ), y = 2 := fun y hy => by
              have hlo := hLc_pos y (Multiset.mem_coe.mp hy)
              have hhi := hLc_le2 y (Multiset.mem_coe.mp hy)
              have hne1 : y ≠ 1 := fun heq => h1Lc (heq ▸ hy)
              omega
            exact s3_k1_lo_tight_p45_w5_pure hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
              hLb_all3 hLc_all2

private lemma s3_k1_lo_tight_p4_w4 {d h q s : ℕ} {a b c c_r4 : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : 4 + q + s = d)
    (ha_eq : a = 4 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 4 + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < 4)
    (hc2_ge : 6 ≤ (Lc : Multiset ℕ).count 2)
    (hc_dec2 : c = 3 ::ₘ 2 ::ₘ ({2} + (2 ::ₘ 2 ::ₘ c_r4))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ)
  · have hb_dec : b = 4 ::ₘ 3 ::ₘ (0 + (Lb : Multiset ℕ).erase 3) := by
      rw [zero_add, hb_eq, Multiset.cons_erase h3Lb]
    have hc_dec : c = 2 ::ₘ 3 ::ₘ ({2} + (2 ::ₘ 2 ::ₘ c_r4)) := by
      rw [Multiset.cons_swap 2 3]; exact hc_dec2
    exact s3_r2_opWB_h0_hg (d1 := 3) (w1 := 2) (w2 := 2) (v1 := 1) (v2 := 1)
      hh2 le_rfl hpq hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec
      rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by simp) (by simp) (by simp)
  · have h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ) := by
      rcases hLb_mid with ⟨x, hx, hx2, hx4⟩
      have hxne3 : x ≠ 3 := fun heq => h3Lb (Multiset.mem_coe.mpr (heq ▸ hx))
      have : x = 2 := by omega
      exact Multiset.mem_coe.mpr (this ▸ hx)
    have h3nb : 3 ∉ b := by
      rw [hb_eq, Multiset.mem_cons]
      rintro (h | h)
      · omega
      · exact h3Lb h
    have h1b : 1 ∈ b := s3_one_in_124 hb.2.2.2 (fun x hx => hb.1 x hx)
      (fun x hx => by
        rw [hb_eq, Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hLb_le x (Multiset.mem_coe.mp hx)) h3nb
    have h1Lb : (1 : ℕ) ∈ (Lb : Multiset ℕ) := by
      rw [hb_eq, Multiset.mem_cons] at h1b
      rcases h1b with h | h
      · omega
      · exact h
    have hb12 : ({1, 2} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
      rw [← Multiset.cons_erase h1Lb]
      exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr
        ((Multiset.mem_erase_of_ne (by decide)).mpr h2Lb))
    have hc2_1 : ({2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) :=
      Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega))
    exact s3_sh_glue_leaf2_p (d2 := 4) (w2 := 1) (v2 := 2)
      hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos hb12 hc2_1
      le_rfl (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp) (by simp) (Or.inl (by simp))

private lemma s3_k1_lo_tight_p5_w4 {d h q s : ℕ} {a b c c_r4 : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : 5 ≤ q) (hs1 : 1 ≤ s) (hpqs : 5 + q + s = d)
    (ha_eq : a = 5 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 5 + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hc2_ge : 6 ≤ (Lc : Multiset ℕ).count 2)
    (hLb_cnt34 : 7 ≤ (Lb : Multiset ℕ).count 3 + 2 * (Lb : Multiset ℕ).count 4)
    (hc_dec2 : c = 3 ::ₘ 2 ::ₘ ({2} + (2 ::ₘ 2 ::ₘ c_r4))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hx34 : ∃ x ∈ (Lb : Multiset ℕ), x = 3 ∨ x = 4 := by
    by_cases h3 : 1 ≤ (Lb : Multiset ℕ).count 3
    · exact ⟨3, Multiset.count_pos.mp h3, Or.inl rfl⟩
    · exact ⟨4, Multiset.count_pos.mp (by omega), Or.inr rfl⟩
  by_cases h1Lb : (1 : ℕ) ∈ (Lb : Multiset ℕ)
  · rcases hx34 with ⟨x, hx, hx_eq⟩
    have hb1x : ({1, x} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
      rw [← Multiset.cons_erase h1Lb]
      exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr
        ((Multiset.mem_erase_of_ne (by omega)).mpr hx))
    have hc22 : ({2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
      simpa [Multiset.replicate_succ] using
        s3_ms_le_of_counts_123 (M := (Lc : Multiset ℕ)) (a1 := 0) (a2 := 2) (a3 := 0)
          (Nat.zero_le _) (by omega) (Nat.zero_le _)
    exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 5 - x) (v2 := 2)
      hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLc_pos hb1x hc22
      (by decide) (by omega) (by simp) (by omega) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by simp; omega) (by simp) (Or.inl (by simp))
  · by_cases h1Lc : (1 : ℕ) ∈ (Lc : Multiset ℕ)
    · rcases hx34 with ⟨x, hx, hx_eq⟩
      have hc122 : ({1, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
        have h1cnt : 1 ≤ (Lc : Multiset ℕ).count 1 := Multiset.count_pos.mpr h1Lc
        rw [show ({1, 2, 2} : Multiset ℕ) =
          Multiset.replicate 1 1 + Multiset.replicate 2 2 + Multiset.replicate 0 3 by decide]
        exact s3_ms_le_of_counts_123 h1cnt (by omega) (Nat.zero_le _)
      exact s3_sh_glue_leaf2_p (d2 := 6) (w2 := 6 - x) (v2 := 1)
        hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos (Multiset.singleton_le.mpr hx) hc122
        (by decide) (by omega) (by simp) (by omega) (by omega) (by decide) (by decide)
        (by omega) (by omega) (by simp; omega) (by simp) (Or.inr (by simp))
    · have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
        rw [hb_eq, Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := hLb_pos x (Multiset.mem_coe.mp hx)
          have hne : x ≠ 1 := fun heq => h1Lb (heq ▸ hx); omega
      have hb_le4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by
        rw [hb_eq, Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hLb_le x (Multiset.mem_coe.mp hx)
      have h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ) := by
        have h3b := s3_odd_in_234 hb.2.2.2 hb_ge2 hb_le4
        rw [hb_eq, Multiset.mem_cons] at h3b
        rcases h3b with h | h
        · omega
        · exact h
      have h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ) := by
        by_contra h2n
        apply hnot_sp1
        refine ⟨4, 3, by decide, by decide, ?_, ?_⟩
        · intro x hx
          have hxm := Multiset.mem_of_mem_erase hx
          have hlo := hb_ge2 x hxm; have hhi := hb_le4 x hxm
          have hne2 : x ≠ 2 := fun heq => by
            subst heq; rw [hb_eq, Multiset.mem_cons] at hxm
            rcases hxm with h | h
            · omega
            · exact h2n h
          omega
        · intro y hy
          have hym := Multiset.mem_of_mem_erase hy
          rw [hc_eq, Multiset.mem_cons] at hym
          rcases hym with rfl | hym
          · exact Or.inl rfl
          · have hlo := hLc_pos y (Multiset.mem_coe.mp hym)
            have hhi := hLc_le2 y (Multiset.mem_coe.mp hym)
            have hne1 : y ≠ 1 := fun heq => h1Lc (heq ▸ hym)
            omega
      have h2er : (2 : ℕ) ∈ (Lb : Multiset ℕ).erase 3 :=
        (Multiset.mem_erase_of_ne (by decide)).mpr h2Lb
      have hb_dec : b = 3 ::ₘ 4 ::ₘ ({2} + ((Lb : Multiset ℕ).erase 3).erase 2) := by
        rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h2er,
          Multiset.cons_swap 3 4, Multiset.cons_erase h3Lb]
      exact s3_r2_opWW_h0_hg (d1 := 4) (w1 := 1) (w2 := 2) (v1 := 2) (v2 := 1)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec2
        le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)

private lemma s3_k1_lo_tight_p6_w4 {d h q s : ℕ} {a b c c_r4 : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : 6 ≤ q) (hs1 : 1 ≤ s) (hpqs : 6 + q + s = d)
    (ha_eq : a = 6 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 6 + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hc2_ge : 6 ≤ (Lc : Multiset ℕ).count 2)
    (hLb_cnt34 : 7 ≤ (Lb : Multiset ℕ).count 3 + 2 * (Lb : Multiset ℕ).count 4)
    (hc_dec3 : c = 3 ::ₘ 2 ::ₘ ({2, 2} + (2 ::ₘ c_r4))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h4Lb : (4 : ℕ) ∈ (Lb : Multiset ℕ)
  · by_cases h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ)
    · have h3er : (3 : ℕ) ∈ (Lb : Multiset ℕ).erase 4 :=
        (Multiset.mem_erase_of_ne (by decide)).mpr h3Lb
      have hb_dec : b = 4 ::ₘ 4 ::ₘ ({3} + ((Lb : Multiset ℕ).erase 4).erase 3) := by
        rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h3er, Multiset.cons_erase h4Lb]
      exact s3_r2_opWW_h0_hg (d1 := 6) (w1 := 2) (w2 := 2) (v1 := 2) (v2 := 1)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec3
        le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
    · have h3nb : 3 ∉ b := by
        rw [hb_eq, Multiset.mem_cons]
        rintro (h | h)
        · omega
        · exact h3Lb h
      have h1b : 1 ∈ b := s3_one_in_124 hb.2.2.2 (fun x hx => hb.1 x hx)
        (fun x hx => by
          rw [hb_eq, Multiset.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hLb_le x (Multiset.mem_coe.mp hx)) h3nb
      have h1Lb : (1 : ℕ) ∈ (Lb : Multiset ℕ) := by
        rw [hb_eq, Multiset.mem_cons] at h1b
        rcases h1b with h | h
        · omega
        · exact h
      have h1er : (1 : ℕ) ∈ (Lb : Multiset ℕ).erase 4 :=
        (Multiset.mem_erase_of_ne (by decide)).mpr h1Lb
      have hb_dec : b = 4 ::ₘ 4 ::ₘ ({1} + ((Lb : Multiset ℕ).erase 4).erase 1) := by
        rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h1er, Multiset.cons_erase h4Lb]
      exact s3_r2_opWW_h0_hg (d1 := 5) (w1 := 3) (w2 := 1) (v1 := 1) (v2 := 2)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec3
        le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
  · have h4cnt0 : (Lb : Multiset ℕ).count 4 = 0 := Multiset.count_eq_zero.mpr h4Lb
    have hLb_cnt3 : 7 ≤ (Lb : Multiset ℕ).count 3 := by omega
    have h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ) := Multiset.count_pos.mp (by omega)
    by_cases h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ)
    · have h2er : (2 : ℕ) ∈ (Lb : Multiset ℕ).erase 3 :=
        (Multiset.mem_erase_of_ne (by decide)).mpr h2Lb
      have hb_dec : b = 4 ::ₘ 3 ::ₘ ({2} + ((Lb : Multiset ℕ).erase 3).erase 2) := by
        rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h2er, Multiset.cons_erase h3Lb]
      have hc_dec : c = 2 ::ₘ 3 ::ₘ ({2, 2} + (2 ::ₘ c_r4)) := by
        rw [Multiset.cons_swap 2 3]; exact hc_dec3
      exact s3_r2_opWB_h0_hg (d1 := 5) (w1 := 2) (w2 := 2) (v1 := 1) (v2 := 1)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec
        rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
        (by decide) (by decide) (by simp) (by simp) (by simp)
    · by_cases h1Lb : (1 : ℕ) ∈ (Lb : Multiset ℕ)
      · have hb13 : ({1, 3} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
          rw [← Multiset.cons_erase h1Lb]
          exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr
            ((Multiset.mem_erase_of_ne (by decide)).mpr h3Lb))
        have hc222 : ({2, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
          simpa [Multiset.replicate_succ] using
            s3_ms_le_of_counts_123 (M := (Lc : Multiset ℕ)) (a1 := 0) (a2 := 3) (a3 := 0)
              (Nat.zero_le _) (by omega) (Nat.zero_le _)
        exact s3_sh_glue_leaf2_p (d2 := 7) (w2 := 3) (v2 := 1)
          hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
          hLb_pos hLc_pos hb13 hc222
          (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by simp) (by simp) (Or.inl (by simp))
      · have h1Lc : (1 : ℕ) ∈ (Lc : Multiset ℕ) := by
          by_contra h1c
          apply hnot_sp1
          refine ⟨4, 3, by decide, by decide, ?_, ?_⟩
          · intro x hx
            have hxm := Multiset.mem_of_mem_erase hx
            rw [hb_eq, Multiset.mem_cons] at hxm
            rcases hxm with rfl | hxm
            · exact Or.inl rfl
            · have hlo := hLb_pos x (Multiset.mem_coe.mp hxm)
              have hhi := hLb_le x (Multiset.mem_coe.mp hxm)
              have hne1 : x ≠ 1 := fun heq => h1Lb (heq ▸ hxm)
              have hne2 : x ≠ 2 := fun heq => h2Lb (heq ▸ hxm)
              omega
          · intro y hy
            have hym := Multiset.mem_of_mem_erase hy
            rw [hc_eq, Multiset.mem_cons] at hym
            rcases hym with rfl | hym
            · exact Or.inl rfl
            · have hlo := hLc_pos y (Multiset.mem_coe.mp hym)
              have hhi := hLc_le2 y (Multiset.mem_coe.mp hym)
              have hne1 : y ≠ 1 := fun heq => h1c (heq ▸ hym)
              omega
        have hb33 : ({3, 3} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
          simpa [Multiset.replicate_succ] using
            s3_ms_le_of_counts_123 (M := (Lb : Multiset ℕ)) (a1 := 0) (a2 := 0) (a3 := 2)
              (Nat.zero_le _) (Nat.zero_le _) (by omega)
        have hc122 : ({1, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
          have h1cnt : 1 ≤ (Lc : Multiset ℕ).count 1 := Multiset.count_pos.mpr h1Lc
          rw [show ({1, 2, 2} : Multiset ℕ) =
            Multiset.replicate 1 1 + Multiset.replicate 2 2 + Multiset.replicate 0 3 by decide]
          exact s3_ms_le_of_counts_123 h1cnt (by omega) (Nat.zero_le _)
        exact s3_sh_glue_leaf2_p (d2 := 7) (w2 := 1) (v2 := 2)
          hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
          hLb_pos hLc_pos hb33 hc122
          (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by simp) (by simp) (Or.inr (by simp))

private lemma s3_k1_lo_tight_p7_w4_pure {d h q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : 7 ≤ q) (hs1 : 1 ≤ s) (hpqs : 7 + q + s = d)
    (ha_eq : a = 7 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 7 + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ))
    (hLb_er2_all3 : ∀ x ∈ (Lb : Multiset ℕ).erase 2, x = 3)
    (hLc_all2 : ∀ y ∈ (Lc : Multiset ℕ), y = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = 2 ::ₘ Multiset.replicate (Lb.length - 1) 3 := by
    have her := multiset_eq_replicate_of_all_eq hLb_er2_all3
    have hcard : ((Lb : Multiset ℕ).erase 2).card = Lb.length - 1 := by
      have := (s3_ms_erase_props h2Lb).2.1; rw [Multiset.coe_card] at this; omega
    rw [hcard] at her
    rw [← Multiset.cons_erase h2Lb, her]
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    simpa [Multiset.coe_card] using multiset_eq_replicate_of_all_eq hLc_all2
  have hb_sum : 4 + 2 + 3 * (Lb.length - 1) = d := by
    have := hb.2.1
    rw [hb_eq, hLb_rep, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
      smul_eq_mul] at this
    omega
  have hc_sum : 3 + 2 * Lc.length = d := by
    have := hc.2.1; rw [hc_eq, hLc_rep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  have hb_card : b.card = Lb.length + 1 := by rw [hb_eq, Multiset.card_cons, Multiset.coe_card]
  have hc_card : c.card = Lc.length + 1 := by rw [hc_eq, Multiset.card_cons, Multiset.coe_card]
  have hLb_len : Lb.length - 1 = 4 * h + 2 * s - 3 := by omega
  have hLc_len : Lc.length = 6 * h + 3 * s - 3 := by omega
  by_cases hs2 : 2 ≤ s
  · have hgcd1 : (((3 - 1) ::ₘ ({3, 3} : Multiset ℕ)) + {2, 2, 2, 2}).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_two_odd (by simp) (u := 3) (by simp) ⟨1, rfl⟩
    have ht1 : HasR1Edge 9 7 (3 ::ₘ ({3, 3} : Multiset ℕ)) (1 ::ₘ {2, 2, 2, 2}) 3 1 := by
      have hraw := hasR1Edge_h0_of_gt (d := 9) (w := 3) (v := 1)
        (br := {3, 3}) (cr := {2, 2, 2, 2}) (by decide) (by decide) (by simp)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp) (by simp) (by rw [hgcd1]; simp)
      exact hasR1Edge_cast rfl (by simp) hraw
    have ht2 : HasR1Edge (d - 9) q (1 ::ₘ 2 ::ₘ Multiset.replicate (Lb.length - 3) 3)
        (2 ::ₘ Multiset.replicate (Lc.length - 4) 2) 1 2 :=
      hasR1Edge_universal (h := h) (by omega) (by omega) (by omega)
        le_rfl (by decide) (by decide)
        (fun x hx => by
          rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx
          · decide
          · rw [Multiset.mem_replicate] at hx; omega)
        (fun y hy => by rw [Multiset.mem_replicate] at hy; omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
    have hres := glue_2edge_r1 ht1 ht2
    exact h2_real_cast (by omega)
      (by rw [ha_eq, show 9 - 7 + (d - 9 - q) = s by omega])
      (by rw [hb_eq, hLb_rep]
          have h33 : ({3, 3} : Multiset ℕ) = Multiset.replicate 2 3 := rfl
          rw [h33, Multiset.add_cons, ← Multiset.replicate_add,
            show 2 + (Lb.length - 3) = Lb.length - 1 by omega])
      (by rw [hc_eq, hLc_rep]
          have h24 : ({2, 2, 2, 2} : Multiset ℕ) = Multiset.replicate 4 2 := rfl
          rw [h24, ← Multiset.replicate_add, show 4 + (Lc.length - 4) = Lc.length by omega])
      hres
  · have hs1' : s = 1 := by omega
    subst hs1'
    exact h2_real_cast (by omega)
      (by rw [ha_eq, show 12 * 0 + 7 = 7 by omega, show 12 * (h - 1) + 7 = q by omega])
      (by rw [hb_eq, hLb_rep, show 4 * (0 + (h - 1)) + 3 = Lb.length - 1 by omega])
      (by rw [hc_eq, hLc_rep, show 6 * (0 + (h - 1)) + 6 = Lc.length by omega])
      (s1_base15_family 0 (h - 1))

private lemma s3_k1_lo_tight_p7_w4 {d h q s : ℕ} {a b c c_r4 : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : 7 ≤ q) (hs1 : 1 ≤ s) (hpqs : 7 + q + s = d)
    (ha_eq : a = 7 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = 7 + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hc2_ge : 6 ≤ (Lc : Multiset ℕ).count 2)
    (hLb_cnt34 : 7 ≤ (Lb : Multiset ℕ).count 3 + 2 * (Lb : Multiset ℕ).count 4)
    (hc_dec3 : c = 3 ::ₘ 2 ::ₘ ({2, 2} + (2 ::ₘ c_r4)))
    (hc_dec4 : c = 3 ::ₘ 2 ::ₘ ({2, 2, 2} + c_r4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h4Lb : (4 : ℕ) ∈ (Lb : Multiset ℕ)
  · by_cases h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ)
    · have h3er : (3 : ℕ) ∈ (Lb : Multiset ℕ).erase 4 :=
        (Multiset.mem_erase_of_ne (by decide)).mpr h3Lb
      have hb_dec : b = 4 ::ₘ 4 ::ₘ ({3} + ((Lb : Multiset ℕ).erase 4).erase 3) := by
        rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h3er, Multiset.cons_erase h4Lb]
      exact s3_r2_opWW_h0_hg (d1 := 7) (w1 := 3) (w2 := 1) (v1 := 1) (v2 := 2)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec4
        le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
    · have h3cnt0 : (Lb : Multiset ℕ).count 3 = 0 := Multiset.count_eq_zero.mpr h3Lb
      have h4cnt2 : 2 ≤ (Lb : Multiset ℕ).count 4 := by omega
      have h4er : (4 : ℕ) ∈ (Lb : Multiset ℕ).erase 4 := by
        rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
      have hb_dec : b = 4 ::ₘ 4 ::ₘ ({4} + ((Lb : Multiset ℕ).erase 4).erase 4) := by
        rw [hb_eq, Multiset.singleton_add, Multiset.cons_erase h4er, Multiset.cons_erase h4Lb]
      exact s3_r2_opWW_h0_hg (d1 := 7) (w1 := 2) (w2 := 2) (v1 := 1) (v2 := 2)
        hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec4
        le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
  · have h4cnt0 : (Lb : Multiset ℕ).count 4 = 0 := Multiset.count_eq_zero.mpr h4Lb
    have hLb_cnt3 : 7 ≤ (Lb : Multiset ℕ).count 3 := by omega
    have h3Lb : (3 : ℕ) ∈ (Lb : Multiset ℕ) := Multiset.count_pos.mp (by omega)
    by_cases h1Lb : (1 : ℕ) ∈ (Lb : Multiset ℕ)
    · have hb133 : ({1, 3, 3} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
        have h1cnt : 1 ≤ (Lb : Multiset ℕ).count 1 := Multiset.count_pos.mpr h1Lb
        rw [show ({1, 3, 3} : Multiset ℕ) =
          Multiset.replicate 1 1 + Multiset.replicate 0 2 + Multiset.replicate 2 3 by decide]
        exact s3_ms_le_of_counts_123 h1cnt (Nat.zero_le _) (by omega)
      have hc222 : ({2, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
        simpa [Multiset.replicate_succ] using
          s3_ms_le_of_counts_123 (M := (Lc : Multiset ℕ)) (a1 := 0) (a2 := 3) (a3 := 0)
            (Nat.zero_le _) (by omega) (Nat.zero_le _)
      exact s3_sh_glue_leaf2_p (d2 := 8) (w2 := 1) (v2 := 2)
        hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
        hLb_pos hLc_pos hb133 hc222
        (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp) (by simp) (Or.inl (by simp))
    · by_cases h1Lc : (1 : ℕ) ∈ (Lc : Multiset ℕ)
      · have hb33 : ({3, 3} : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
          simpa [Multiset.replicate_succ] using
            s3_ms_le_of_counts_123 (M := (Lb : Multiset ℕ)) (a1 := 0) (a2 := 0) (a3 := 2)
              (Nat.zero_le _) (Nat.zero_le _) (by omega)
        have hc1222 : ({1, 2, 2, 2} : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
          have h1cnt : 1 ≤ (Lc : Multiset ℕ).count 1 := Multiset.count_pos.mpr h1Lc
          rw [show ({1, 2, 2, 2} : Multiset ℕ) =
            Multiset.replicate 1 1 + Multiset.replicate 3 2 + Multiset.replicate 0 3 by decide]
          exact s3_ms_le_of_counts_123 h1cnt (by omega) (Nat.zero_le _)
        exact s3_sh_glue_leaf2_p (d2 := 8) (w2 := 2) (v2 := 1)
          hh2 (by decide) hpq hpqs ha_eq hb hc hbc_card hb_eq hc_eq
          hLb_pos hLc_pos hb33 hc1222
          (by decide) (by omega) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by simp) (by simp) (Or.inr (by simp))
      · have h2Lb : (2 : ℕ) ∈ (Lb : Multiset ℕ) := by
          by_contra h2n
          apply hnot_sp1
          refine ⟨4, 3, by decide, by decide, ?_, ?_⟩
          · intro x hx
            have hxm := Multiset.mem_of_mem_erase hx
            rw [hb_eq, Multiset.mem_cons] at hxm
            rcases hxm with rfl | hxm
            · exact Or.inl rfl
            · have hlo := hLb_pos x (Multiset.mem_coe.mp hxm)
              have hhi := hLb_le x (Multiset.mem_coe.mp hxm)
              have hne1 : x ≠ 1 := fun heq => h1Lb (heq ▸ hxm)
              have hne2 : x ≠ 2 := fun heq => h2n (heq ▸ hxm)
              omega
          · intro y hy
            have hym := Multiset.mem_of_mem_erase hy
            rw [hc_eq, Multiset.mem_cons] at hym
            rcases hym with rfl | hym
            · exact Or.inl rfl
            · have hlo := hLc_pos y (Multiset.mem_coe.mp hym)
              have hhi := hLc_le2 y (Multiset.mem_coe.mp hym)
              have hne1 : y ≠ 1 := fun heq => h1Lc (heq ▸ hym)
              omega
        by_cases h2cnt2 : 2 ≤ (Lb : Multiset ℕ).count 2
        · have h2er1 : (2 : ℕ) ∈ (Lb : Multiset ℕ).erase 3 :=
            (Multiset.mem_erase_of_ne (by decide)).mpr h2Lb
          have h2er2 : (2 : ℕ) ∈ ((Lb : Multiset ℕ).erase 3).erase 2 := by
            rw [← Multiset.count_pos, Multiset.count_erase_self,
              Multiset.count_erase_of_ne (by decide)]; omega
          have hb_dec : b = 3 ::ₘ 4 ::ₘ ({2, 2} + (((Lb : Multiset ℕ).erase 3).erase 2).erase 2) := by
            rw [hb_eq]
            have hstep : (Lb : Multiset ℕ) = 3 ::ₘ 2 ::ₘ 2 ::ₘ (((Lb : Multiset ℕ).erase 3).erase 2).erase 2 := by
              rw [Multiset.cons_erase h2er2, Multiset.cons_erase h2er1, Multiset.cons_erase h3Lb]
            rw [hstep, Multiset.cons_swap]
            simp [Multiset.cons_add]
          exact s3_r2_opWW_h0_hg (d1 := 6) (w1 := 1) (w2 := 2) (v1 := 2) (v2 := 1)
            hh2 (by decide) (by omega) hs1 hpqs ha_eq hb hc hbc_card hb_dec hc_dec3
            le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rfl rfl (by decide) (by decide) (by simp) (by simp) (by simp)
        · have h2cnt1 : (Lb : Multiset ℕ).count 2 = 1 := by
            have := Multiset.count_pos.mpr h2Lb; omega
          have hLb_er2_all3 : ∀ x ∈ (Lb : Multiset ℕ).erase 2, x = 3 := fun x hx => by
            have hxm := Multiset.mem_of_mem_erase hx
            have hlo := hLb_pos x (Multiset.mem_coe.mp hxm)
            have hhi := hLb_le x (Multiset.mem_coe.mp hxm)
            have hne1 : x ≠ 1 := fun heq => h1Lb (heq ▸ hxm)
            have hne4 : x ≠ 4 := fun heq => h4Lb (heq ▸ hxm)
            have hne2 : x ≠ 2 := fun heq => by
              subst heq
              have := Multiset.count_pos.mpr hx
              rw [Multiset.count_erase_self] at this; omega
            omega
          have hLc_all2 : ∀ y ∈ (Lc : Multiset ℕ), y = 2 := fun y hy => by
            have hlo := hLc_pos y (Multiset.mem_coe.mp hy)
            have hhi := hLc_le2 y (Multiset.mem_coe.mp hy)
            have hne1 : y ≠ 1 := fun heq => h1Lc (heq ▸ hy)
            omega
          exact s3_k1_lo_tight_p7_w4_pure hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
            h2Lb hLb_er2_all3 hLc_all2

private lemma s3_k1_lo_tight_w4 {d h p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp47 : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = 4 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 4)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < 4)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hc2_ge : 6 ≤ (Lc : Multiset ℕ).count 2)
    (hb_sum_id : b.sum = 2 * b.card + 4 * h + 2 * s + (Lc : Multiset ℕ).count 1 - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_cs := multiset_card_sum_1234_u (b := b)
    (fun x hx => hb.1 x hx)
    (fun x hx => by
      rw [hb_eq, Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hLb_le x (Multiset.mem_coe.mp hx))
  have hLb_cnt34 : 7 ≤ (Lb : Multiset ℕ).count 3 + 2 * (Lb : Multiset ℕ).count 4 := by
    have hc3 : b.count 3 = (Lb : Multiset ℕ).count 3 := by
      rw [hb_eq, Multiset.count_cons_of_ne (by decide)]
    have hc4 : b.count 4 = (Lb : Multiset ℕ).count 4 + 1 := by
      rw [hb_eq, Multiset.count_cons_self]
    omega
  rcases multiset_sub_replicate (m := (Lc : Multiset ℕ)) (v := 2) (k := 4) (by omega) with ⟨c_r4, hc_r4⟩
  have hc_dec2 : c = 3 ::ₘ 2 ::ₘ ({2} + (2 ::ₘ 2 ::ₘ c_r4)) := by
    rw [hc_eq, hc_r4, Multiset.singleton_add]
    have : Multiset.replicate 4 2 = 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0 := rfl
    rw [this]; simp [Multiset.cons_add]
  have hc_dec3 : c = 3 ::ₘ 2 ::ₘ ({2, 2} + (2 ::ₘ c_r4)) := by
    rw [hc_eq, hc_r4]
    have : Multiset.replicate 4 2 = 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0 := rfl
    rw [this]; simp [Multiset.cons_add]
  have hc_dec4 : c = 3 ::ₘ 2 ::ₘ ({2, 2, 2} + c_r4) := by
    rw [hc_eq, hc_r4]
    have : Multiset.replicate 4 2 = 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0 := rfl
    rw [this]; simp [Multiset.cons_add]
  rcases hp47 with rfl | rfl | rfl | rfl
  · exact s3_k1_lo_tight_p4_w4 hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLb_mid hc2_ge hc_dec2
  · exact s3_k1_lo_tight_p5_w4 hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLc_le2 hnot_sp1 hc2_ge hLb_cnt34 hc_dec2
  · exact s3_k1_lo_tight_p6_w4 hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLc_le2 hnot_sp1 hc2_ge hLb_cnt34 hc_dec3
  · exact s3_k1_lo_tight_p7_w4 hh2 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLc_le2 hnot_sp1 hc2_ge hLb_cnt34 hc_dec3 hc_dec4

private lemma s3_k1_lo_tight {d h p q s w : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le2 : ∀ y ∈ Lc, y ≤ 2)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < 3)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hpw : (p = 4 ∧ w ≤ 5) ∨ (p = 5 ∧ w ≤ 5) ∨ (p = 6 ∧ w ≤ 4) ∨ (p = 7 ∧ w ≤ 4) ∨
      (p = 8 ∧ w = 3) ∨ (p = 9 ∧ w = 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := And.intro hp4 (And.intro hw3 (And.intro hc3 (And.intro hsb (And.intro hsc hLc_mid))))
  have hLc_12 := multiset_card_sum_12 (m := (Lc : Multiset ℕ))
    (fun y hy => hLc_pos y (Multiset.mem_coe.mp hy))
    (fun y hy => hLc_le2 y (Multiset.mem_coe.mp hy))
  have hc_card : c.card = 1 + (Lc : Multiset ℕ).card := by rw [hc_eq, Multiset.card_cons]; omega
  have hc_sum : 3 + (Lc : Multiset ℕ).sum = d := by
    have := hc.2.1; rw [hc_eq, Multiset.sum_cons] at this; exact this
  have hc2_eq : (Lc : Multiset ℕ).count 2 = b.card + 2 * h + s - 2 := by omega
  have hb_sum_id : b.sum = 2 * b.card + 4 * h + 2 * s + (Lc : Multiset ℕ).count 1 - 1 := by
    have := hb.2.1; omega
  have hc2_ge6 : 6 ≤ (Lc : Multiset ℕ).count 2 := by omega
  have hw_cases : w = 3 ∨ w = 4 ∨ w = 5 := by
    rcases hpw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rcases hw_cases with rfl | rfl | rfl
  · have hp49 : 4 ≤ p ∧ p ≤ 9 := by
      rcases hpw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact s3_k1_lo_tight_w3 hh2 hpq hs1 hpqs ha_eq hb hc hb3 hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLc_le2 hLb_mid hnot_sp1 hp49 hc2_eq hb_sum_id
  · have hp47 : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
      rcases hpw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    exact s3_k1_lo_tight_w4 hh2 hp47 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLc_le2 hLb_mid hnot_sp1 hc2_ge6 hb_sum_id
  · have hp45 : p = 4 ∨ p = 5 := by
      rcases hpw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    exact s3_k1_lo_tight_p45_w5 hh2 hp45 hpq hs1 hpqs ha_eq hb hc hbc_card hb_eq hc_eq
      hLb_pos hLb_le hLc_pos hLc_le2 hc2_ge6 hb_sum_id

-- Section 2 + solution_main for aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2

private lemma s2_head_le_mem {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hne : L ≠ [])
    {x : ℕ} (hx : x ∈ L) : L[0]'(List.length_pos_of_ne_nil hne) ≤ x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact list_getElem_mono_of_pairwise hsort (Nat.zero_le i) hi

private lemma s2_mem_le_last {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hne : L ≠ [])
    {x : ℕ} (hx : x ∈ L) : x ≤ L.getLast hne := by
  rw [List.getLast_eq_getElem]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

private lemma s2_minSum_one {L : List ℕ} (hne : L ≠ []) :
    minSum L 1 = L[0]'(List.length_pos_of_ne_nil hne) := by
  rcases L with _ | ⟨a, l⟩
  · exact absurd rfl hne
  · simp [minSum]

private lemma s2_minSum_len (L : List ℕ) : minSum L L.length = L.sum := by
  simp [minSum]

private lemma s2_minSum_zero (L : List ℕ) : minSum L 0 = 0 := by
  simp [minSum]

private lemma s2_maxSum_len (L : List ℕ) : maxSum L L.length = L.sum := by
  simp [maxSum]

private lemma s2_pairwise_dropLast {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) :
    L.dropLast.Pairwise (· ≤ ·) := by
  by_cases hne : L = []
  · subst hne; simp
  · have h := hsort
    rw [← List.dropLast_append_getLast hne] at h
    exact (List.pairwise_append.mp h).1

private lemma s2_coe_dropLast_cons {L : List ℕ} (hne : L ≠ []) :
    (L : Multiset ℕ) = L.getLast hne ::ₘ (L.dropLast : Multiset ℕ) := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [← Multiset.coe_add, add_comm]
  simp

private lemma s2_sum_dropLast {L : List ℕ} (hne : L ≠ []) :
    L.dropLast.sum + L.getLast hne = L.sum := by
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  simp

private lemma s2_minSum_dropLast {L : List ℕ} (hne : L ≠ []) {k : ℕ} (hk : k ≤ L.dropLast.length) :
    minSum L.dropLast k = minSum L k := by
  unfold minSum
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [List.take_append_of_le_length hk]

private lemma s2_maxSum_eq_dropLast {L : List ℕ} (hne : L ≠ []) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    maxSum L k = maxSum L.dropLast (k - 1) + L.getLast hne := by
  unfold maxSum
  have hlen : L.dropLast.length = L.length - 1 := List.length_dropLast
  have hsub : L.length - k = L.dropLast.length - (k - 1) := by omega
  have hle : L.dropLast.length - (k - 1) ≤ L.dropLast.length := Nat.sub_le _ _
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.length_append, List.length_singleton,
    show L.dropLast.length + 1 - k = L.dropLast.length - (k - 1) by omega,
    List.drop_append_of_le_length hle, List.sum_append, List.sum_singleton]

private lemma s2_len_lt_sum_of_mid {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    (hmid : ∃ x ∈ L, 2 ≤ x) : L.length < L.sum := by
  obtain ⟨x, hx, hx2⟩ := hmid
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
  have h1 : l1.length ≤ l1.sum := list_sum_ge_len_of_pos (fun y hy => hpos y (by simp [hy]))
  have h2 : l2.length ≤ l2.sum := list_sum_ge_len_of_pos (fun y hy => hpos y (by simp [hy]))
  simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]
  omega

private lemma s2_swap_not_sp1 {b c : Multiset ℕ}
    (h : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1))) :
    ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ y ∈ c.erase 1, y = w0 ∨ y = w0 - 1) ∧ (∀ x ∈ b.erase 1, x = v0 ∨ x = v0 - 1)) :=
  fun ⟨w0, v0, hw0, hv0, hc, hb⟩ => h ⟨v0, w0, hv0, hw0, hb, hc⟩

private lemma s2_not_sp1_head_bound {b : Multiset ℕ} {Lb : List ℕ} {w : ℕ}
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hsb : Lb.Pairwise (· ≤ ·))
    (hne : Lb ≠ []) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hnot : ¬ (∀ x ∈ b.erase 1, x = w ∨ x = w - 1)) :
    Lb[0]'(List.length_pos_of_ne_nil hne) + 1 + 1 ≤ w := by
  push Not at hnot
  obtain ⟨x, hx_er, hxw, hxw1⟩ := hnot
  have hx_b : x ∈ b := Multiset.mem_of_mem_erase hx_er
  rw [hb_eq, Multiset.mem_cons] at hx_b
  have hx_Lb : x ∈ Lb := by
    rcases hx_b with rfl | hmem
    · exact absurd rfl hxw
    · exact Multiset.mem_coe.mp hmem
  have hx_le : x ≤ w := hLb_le x hx_Lb
  have h0_le : Lb[0]'(List.length_pos_of_ne_nil hne) ≤ x := s2_head_le_mem hsb hne hx_Lb
  omega

-- 1. Unconditional step bound for gc_master_avoid11

private lemma s2_hstep {d p q s w v : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hb_ne : Lb ≠ []) (hc_ne : Lc ≠ [])
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1))) :
    ∀ d1, p ≤ d1 → d1 < p + s →
      gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1 + 1 := by
  intro d1 hd1_lo hd1_hi
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  by_cases hsp_b : ∀ x ∈ b.erase 1, x = w ∨ x = w - 1
  · have hnot_c : ¬ (∀ y ∈ c.erase 1, y = v ∨ y = v - 1) :=
      fun hsp_c => hnot_sp1 ⟨w, v, hw3, hv3, hsp_b, hsp_c⟩
    have hhead_c : Lc[0]'(List.length_pos_of_ne_nil hc_ne) + 1 + 1 ≤ v :=
      s2_not_sp1_head_bound hc_eq hsc hc_ne hLc_le hnot_c
    have hc_sup : gcMinK Lc v (d1 + 1) ≤ gcMaxK Lc v d1 :=
      head_super_crossing hsc hc_ne (by omega) hLc_le hhead_c (by omega) (by omega)
    have hb_step : gcMinK Lb w (d1 + 1) ≤ gcMinK Lb w d1 + 1 :=
      gcMinK_step_le hLb_pos (by omega)
    have hb_le : gcMinK Lb w d1 ≤ gcMaxK Lb w d1 :=
      gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b
    omega
  · have hhead_b : Lb[0]'(List.length_pos_of_ne_nil hb_ne) + 1 + 1 ≤ w :=
      s2_not_sp1_head_bound hb_eq hsb hb_ne hLb_le hsp_b
    have hb_sup : gcMinK Lb w (d1 + 1) ≤ gcMaxK Lb w d1 :=
      head_super_crossing hsb hb_ne (by omega) hLb_le hhead_b (by omega) (by omega)
    have hc_step : gcMinK Lc v (d1 + 1) ≤ gcMinK Lc v d1 + 1 :=
      gcMinK_step_le hLc_pos (by omega)
    have hc_le : gcMinK Lc v d1 ≤ gcMaxK Lc v d1 :=
      gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c
    omega

-- 2. Unconditional w = 3, v = 3 mid-tightness exclusion

private lemma s2_hmid_ok {d h p q s w v target : ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hlen : Lb.length + Lc.length + 2 * h + 2 = p + q)
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v) :
    w = 3 → v = 3 → ∀ d1, p ≤ d1 → d1 < p + s →
      gcMaxK Lb w d1 + gcMaxK Lc v d1 = target →
      gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) = target →
      minSum Lb (gcMaxK Lb w d1) + 1 = d1 →
      minSum Lc (gcMaxK Lc v d1) + 1 = d1 →
      maxSum Lb (gcMinK Lb w (d1 + 1)) + (w - 1) = d1 + 1 →
      maxSum Lc (gcMinK Lc v (d1 + 1)) + (v - 1) = d1 + 1 → False := by
  intro hw hv d1 hd1_lo hd1_hi hmax_eq hmin_eq hrb hrc hlb hlc
  subst hw; subst hv
  set kb := gcMaxK Lb 3 d1
  set kc := gcMaxK Lc 3 d1
  set kb' := gcMinK Lb 3 (d1 + 1)
  set kc' := gcMinK Lc 3 (d1 + 1)
  have hkb_le : kb ≤ Lb.length := (gcMaxK_spec (by omega) (by omega) (by omega)).1
  have hkc_le : kc ≤ Lc.length := (gcMaxK_spec (by omega) (by omega) (by omega)).1
  have hkb'_le : kb' ≤ Lb.length := (gcMinK_spec (by omega)).1
  have hkc'_le : kc' ≤ Lc.length := (gcMinK_spec (by omega)).1
  have hkb'_le_kb : kb' ≤ kb := by
    by_contra hgt
    have h1 : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hsb hkb_le
    have h2 : maxSum Lb kb + 1 ≤ maxSum Lb (kb + 1) := maxSum_succ_ge_add_one hLb_pos (by omega)
    have h3 : maxSum Lb (kb + 1) ≤ maxSum Lb kb' := maxSum_mono Lb (by omega)
    omega
  have hkc'_le_kc : kc' ≤ kc := by
    by_contra hgt
    have h1 : minSum Lc kc ≤ maxSum Lc kc := minSum_le_maxSum hsc hkc_le
    have h2 : maxSum Lc kc + 1 ≤ maxSum Lc (kc + 1) := maxSum_succ_ge_add_one hLc_pos (by omega)
    have h3 : maxSum Lc (kc + 1) ≤ maxSum Lc kc' := maxSum_mono Lc (by omega)
    omega
  have hkb_eq : kb' = kb := by omega
  have hkc_eq : kc' = kc := by omega
  have heq_b : minSum Lb kb = maxSum Lb kb := by rw [hkb_eq] at hlb; omega
  have heq_c : minSum Lc kc = maxSum Lc kc := by rw [hkc_eq] at hlc; omega
  have hkb_pos : 0 < kb := by
    by_contra h0
    have hkb0 : kb = 0 := by omega
    rw [hkb0, s2_minSum_zero] at hrb
    omega
  have hkb_lt : kb < Lb.length := by
    by_contra hge
    have hkbl : kb = Lb.length := by omega
    rw [hkbl, s2_minSum_len] at hrb
    omega
  have hkc_pos : 0 < kc := by
    by_contra h0
    have hkc0 : kc = 0 := by omega
    rw [hkc0, s2_minSum_zero] at hrc
    omega
  have hkc_lt : kc < Lc.length := by
    by_contra hge
    have hkcl : kc = Lc.length := by omega
    rw [hkcl, s2_minSum_len] at hrc
    omega
  have hall_b : ∀ x ∈ Lb, x = Lb[0]'(by omega) :=
    stt_all_eq_of_minSum_eq_maxSum hsb hkb_pos hkb_lt heq_b
  have hall_c : ∀ y ∈ Lc, y = Lc[0]'(by omega) :=
    stt_all_eq_of_minSum_eq_maxSum hsc hkc_pos hkc_lt heq_c
  obtain ⟨xb, hxb_mem, hxb2, hxb3⟩ := hLb_mid
  obtain ⟨yc, hyc_mem, hyc2, hyc3⟩ := hLc_mid
  have hLb0 : Lb[0]'(by omega) = 2 := by have := hall_b xb hxb_mem; omega
  have hLc0 : Lc[0]'(by omega) = 2 := by have := hall_c yc hyc_mem; omega
  have hLb_sum_le : Lb.sum ≤ 2 * Lb.length :=
    stt_list_sum_le_mul (fun x hx => by have := hall_b x hx; omega)
  have hLc_sum_le : Lc.sum ≤ 2 * Lc.length :=
    stt_list_sum_le_mul (fun y hy => by have := hall_c y hy; omega)
  omega

-- 3. Wrapper running gc_master_avoid11 + gc_glue_both_hg + hasR2Cross_to_realizable

private lemma s2_run_gc {d h p q s w v h1 T : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hh1_lo : 1 ≤ h1) (hh1_hi : h1 ≤ h - 1)
    (hT_eq : T + 2 * h1 + 1 = p)
    (hlo : gcMinK Lb w p + gcMinK Lc v p ≤ T)
    (hhi : T ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s))
    (hleft_ok : gcMinK Lb w p + gcMinK Lc v p = T →
      p < maxSum Lb (gcMinK Lb w p) + (w - 1) ∨
      p < maxSum Lc (gcMinK Lc v p) + (v - 1) ∨
      gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ≤ T)
    (hright_ok : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) = T →
      minSum Lb (gcMaxK Lb w (p + s)) + 1 < p + s ∨
      minSum Lc (gcMaxK Lc v (p + s)) + 1 < p + s ∨
      T ≤ gcMaxK Lb w (p + s - 1) + gcMaxK Lc v (p + s - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hlen : Lb.length + Lc.length + 2 * h + 2 = p + q := by omega
  have hb_ne : Lb ≠ [] := by intro h0; rw [h0] at hb_card_eq; simp at hb_card_eq; omega
  have hc_ne : Lc ≠ [] := by intro h0; rw [h0] at hc_card_eq; simp at hc_card_eq; omega
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  have hstep := s2_hstep hp4 hq4 hpqs hw3 hv3 hb_eq hc_eq hb_sum hc_sum hb_ne hc_ne
    hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
  have hmid := s2_hmid_ok (target := T) hh2 hp4 hq4 hs1 hpqs hlen hb_sum hc_sum
    hsb hsc hLb_pos hLc_pos hLb_mid hLc_mid
  obtain ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2,
      hd1_lo, hd1_hi, hLb_sp, hLc_sp, hcard1, hb1s, hc1s, hww, hvv,
      hw1, hw2, hv1, hv2, hwv1, hwv2⟩ :=
    gc_master_avoid11 hsb hsc hLb_pos hLc_pos hLb_le hLc_le hna_b hna_c hgb hgc
      hw3 hv3 (by omega) hs1 (by omega) (by omega) hstep hlo hhi hleft_ok hright_ok hmid
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inl hx)))
  have hb2p : ∀ x ∈ b2, 1 ≤ x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr hx)))
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy =>
    hLc_pos y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy)))
  have hc2p : ∀ y ∈ c2, 1 ≤ y := fun y hy =>
    hLc_pos y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy)))
  have hb_sp_sum : b1.sum + b2.sum = Lb.sum := by
    have := congrArg Multiset.sum hLb_sp; simpa using this.symm
  have hc_sp_sum : c1.sum + c2.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa using this.symm
  have hb_sp_card : b1.card + b2.card = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simpa using this.symm
  have hc_sp_card : c1.card + c2.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa using this.symm
  have hcross := gc_glue_both_hg (d := d) (q := q) (h₁ := h1) (h₂ := h - h1)
    hh1_lo (by omega) (by omega) (by omega) hd1_lo (by omega) (by omega)
    hw1 hw2 hv1 hv2 hwv1 hwv2 hb1p hb2p hc1p hc2p hb1s hc1s (by omega) (by omega) hww hvv
    (by simp; omega) (by simp; omega)
  have hreal := hasR2Cross_to_realizable hcross
  exact h2_real_cast rfl
    (by rw [ha_eq, show d - p - q = s by omega])
    (by rw [hb_eq, hLb_sp])
    (by rw [hc_eq, hLc_sp])
    hreal

-- 4. Engine 3: hi = 0 with p even and 4 <= p <= 2*h - 2

private lemma s2_hi0 {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hp_even : p % 2 = 0) (hp_lt_2h : p < 2 * h)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hhi0 : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hb_ne : Lb ≠ [] := by intro h0; rw [h0] at hb_card_eq; simp at hb_card_eq; omega
  have hc_ne : Lc ≠ [] := by intro h0; rw [h0] at hc_card_eq; simp at hc_card_eq; omega
  have hmax_b0 : gcMaxK Lb w (p + s) = 0 := by omega
  have hmax_c0 : gcMaxK Lc v (p + s) = 0 := by omega
  have hb_ge_ps : ∀ x ∈ Lb, p + s ≤ x := by
    have hsp := (gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)).2.2
      1 (by omega) (by omega)
    rw [s2_minSum_one hb_ne] at hsp
    intro x hx
    have := s2_head_le_mem hsb hb_ne hx
    omega
  have hc_ge_ps : ∀ y ∈ Lc, p + s ≤ y := by
    have hsp := (gcMaxK_spec (L := Lc) (w := v) (t := p + s) (by omega) (by omega) (by omega)).2.2
      1 (by omega) (by omega)
    rw [s2_minSum_one hc_ne] at hsp
    intro y hy
    have := s2_head_le_mem hsc hc_ne hy
    omega
  have hw_ge : p + s + 1 ≤ w := by
    obtain ⟨x, hx, _, hxw⟩ := hLb_mid
    have := hb_ge_ps x hx; omega
  have hv_ge : p + s + 1 ≤ v := by
    obtain ⟨y, hy, _, hyv⟩ := hLc_mid
    have := hc_ge_ps y hy; omega
  have hwv_ge : 2 * (p + s) + 3 ≤ w + v := by
    by_contra hlt
    have hw_eq : w = p + s + 1 := by omega
    have hv_eq : v = p + s + 1 := by omega
    apply hnot_sp1
    refine ⟨w, v, hw3, hv3, ?_, ?_⟩
    · intro x hx
      have hxb := Multiset.mem_of_mem_erase hx
      rw [hb_eq, Multiset.mem_cons] at hxb
      rcases hxb with rfl | hmem
      · exact Or.inl rfl
      · have h1 := hb_ge_ps x (Multiset.mem_coe.mp hmem)
        have h2 := hLb_le x (Multiset.mem_coe.mp hmem)
        omega
    · intro y hy
      have hyc := Multiset.mem_of_mem_erase hy
      rw [hc_eq, Multiset.mem_cons] at hyc
      rcases hyc with rfl | hmem
      · exact Or.inl rfl
      · have h1 := hc_ge_ps y (Multiset.mem_coe.mp hmem)
        have h2 := hLc_le y (Multiset.mem_coe.mp hmem)
        omega
  set h1 := p / 2 - 1
  set h2 := h - p / 2
  have hh1 : 1 ≤ h1 := by omega
  have hh2_sub : 1 ≤ h2 := by omega
  have ht1 : HasR1Edge (p - 1) (p - 1) ((p - 1) ::ₘ 0) ((p - 1) ::ₘ 0) (p - 1) (p - 1) :=
    hasR1Edge_universal (h := h1) hh1 (by omega) le_rfl (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) (by simp) (by simp; omega)
  have ht2 : HasR1Edge (d - p - 1) (q - 1) ((w - p - 1) ::ₘ (Lb : Multiset ℕ))
      ((v - p - 1) ::ₘ (Lc : Multiset ℕ)) (w - p - 1) (v - p - 1) :=
    hasR1Edge_universal (h := h2) hh2_sub (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => hLb_pos x (Multiset.mem_coe.mp hx))
      (fun y hy => hLc_pos y (Multiset.mem_coe.mp hy))
      (by simp; omega) (by simp; omega) (by simp; omega)
  have hcross0 := glue_2edge_r1_cross (by omega) le_rfl (by omega) (by omega) ht1 ht2
  have hcross1 := cross_lift_handle_2 (by omega) hcross0
  have hreal := hasR2Cross_to_realizable hcross1
  exact h2_real_cast
    (by omega)
    (by rw [ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
          show (p - 1) + (d - p - 1) + 2 - p - q = s by omega])
    (by rw [hb_eq, zero_add, show (p - 1) + (w - p - 1) + 2 = w by omega])
    (by rw [hc_eq, zero_add, show (p - 1) + (v - p - 1) + 2 = v by omega])
    hreal

-- 5. Engine 4: Non-K1 PARITY_SKIP via r2_lift_opWB

private lemma s2_parity_k_lt_len {d p q s w : ℕ} {Lb : List ℕ}
    (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hLb_len : 2 ≤ Lb.length) (hw3 : 3 ≤ w) (hb_sum : w + Lb.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) :
    gcMinK Lb w p < Lb.length := by
  have hne : Lb ≠ [] := by intro h0; rw [h0] at hLb_len; simp at hLb_len
  have hsp := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  by_contra hge
  have hkeq : gcMinK Lb w p = Lb.length := by omega
  have hlt : maxSum Lb (Lb.length - 1) + (w - 1) < p := hsp.2.2 (Lb.length - 1) (by omega)
  have hcompl := minSum_add_maxSum_compl Lb (k := 1) (by omega)
  rw [s2_minSum_one hne] at hcompl
  have h0_ge : q + s ≤ Lb[0]'(List.length_pos_of_ne_nil hne) := by omega
  have hall_ge : ∀ x ∈ Lb, q + s ≤ x := fun x hx => le_trans h0_ge (s2_head_le_mem hsb hne hx)
  have hw_gt : q + s + 1 ≤ w := by
    obtain ⟨x, hx, _, hxw⟩ := hLb_mid
    have := hall_ge x hx; omega
  have hsum_ge : (q + s) * Lb.length ≤ Lb.sum := stt_list_sum_ge_mul hall_ge
  have h2_ge : 2 * (q + s) ≤ (q + s) * Lb.length := by
    calc 2 * (q + s) = (q + s) * 2 := by ring
      _ ≤ (q + s) * Lb.length := Nat.mul_le_mul_left _ hLb_len
  omega

private lemma s2_parity_last_ge3 {d p q s w : ℕ} {Lb : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hLb_len : 2 ≤ Lb.length) (hw3 : 3 ≤ w) (hb_sum : w + Lb.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·))
    (hkb_eq : gcMinK Lb w p = gcMaxK Lb w (p + s))
    (hkb_lt : gcMinK Lb w p < Lb.length)
    (hnk1 : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2)) :
    3 ≤ Lb.getLast (by intro h0; rw [h0] at hLb_len; simp at hLb_len) := by
  have hne : Lb ≠ [] := by intro h0; rw [h0] at hLb_len; simp at hLb_len
  by_contra hlt3
  have hall2 : ∀ x ∈ Lb, x ≤ 2 := fun x hx => le_trans (s2_mem_le_last hsb hne hx) (by omega)
  set kb := gcMinK Lb w p
  have hmax_sp := gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hmin_sp := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  by_cases hkb0 : kb = 0
  · have h1 := hmax_sp.2.2 1 (by omega) (by omega)
    rw [s2_minSum_one hne] at h1
    have h0 := hall2 Lb[0] (List.getElem_mem (List.length_pos_of_ne_nil hne))
    omega
  · have hprev := hmin_sp.2.2 (kb - 1) (by omega)
    have hstep := maxSum_succ_le_add_max (L := Lb) (k := kb - 1) (w := 2) (by omega) hall2
    rw [show kb - 1 + 1 = kb by omega] at hstep
    have hnext := hmax_sp.2.2 (kb + 1) (by omega) (by omega)
    have hgc := head_golden_crossing hsb (k := kb) hkb_lt
    have h0 := hall2 Lb[0] (List.getElem_mem (List.length_pos_of_ne_nil hne))
    have hw_eq : w = 3 := by omega
    exact hnk1 ⟨hw_eq, hall2⟩

private lemma s2_opWB_bounds_b {d p q s w : ℕ} {Lb : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hb_sum : w + Lb.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w)
    (hkb_eq : gcMinK Lb w p = gcMaxK Lb w (p + s))
    (hkb_lt : gcMinK Lb w p < Lb.length) (hkb1 : 1 ≤ gcMinK Lb w p)
    (hb_ne : Lb ≠ []) :
    p ≤ maxSum Lb (gcMinK Lb w p) + (w - 2) ∧
    minSum Lb.dropLast (gcMinK Lb w p - 1) + Lb.getLast hb_ne + 1 ≤ p + 1 ∧
    maxSum Lb (gcMinK Lb w p) = maxSum Lb.dropLast (gcMinK Lb w p - 1) + Lb.getLast hb_ne ∧
    minSum Lb.dropLast (gcMinK Lb w p - 1) + Lb.getLast hb_ne + 1 ≤
      maxSum Lb (gcMinK Lb w p) + (w - 2) := by
  set kb := gcMinK Lb w p
  have hWa_le : Lb.getLast hb_ne ≤ w := hLb_le (Lb.getLast hb_ne) (List.getLast_mem hb_ne)
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hkb_p1 : gcMinK Lb w (p + 1) = kb := by
    have h1 : kb ≤ gcMinK Lb w (p + 1) := gcMinK_mono (by omega) (by omega)
    have h2 : gcMinK Lb w (p + 1) ≤ gcMinK Lb w (p + s) := gcMinK_mono (by omega) (by omega)
    have h3 : gcMinK Lb w (p + s) ≤ gcMaxK Lb w (p + s) :=
      gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b
    omega
  have hU1_b_ge : p ≤ maxSum Lb kb + (w - 2) := by
    have hsp := (gcMinK_spec (L := Lb) (w := w) (t := p + 1) (by omega)).2.1
    rw [hkb_p1] at hsp; omega
  have hL1_b_le : minSum Lb.dropLast (kb - 1) + Lb.getLast hb_ne + 1 ≤ p + 1 := by
    have hprev := (gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)).2.2 (kb - 1) (by omega)
    have hlen : Lb.dropLast.length = Lb.length - 1 := List.length_dropLast
    have h1 : minSum Lb.dropLast (kb - 1) = minSum Lb (kb - 1) :=
      s2_minSum_dropLast hb_ne (by omega)
    have h2 : minSum Lb (kb - 1) ≤ maxSum Lb (kb - 1) := minSum_le_maxSum hsb (by omega)
    omega
  have hmax_b_split : maxSum Lb kb = maxSum Lb.dropLast (kb - 1) + Lb.getLast hb_ne :=
    s2_maxSum_eq_dropLast hb_ne hkb1 (by omega)
  have hL1_b_le_U1_b : minSum Lb.dropLast (kb - 1) + Lb.getLast hb_ne + 1 ≤
      maxSum Lb kb + (w - 2) := by
    have hlen : Lb.dropLast.length = Lb.length - 1 := List.length_dropLast
    have h1 : minSum Lb.dropLast (kb - 1) ≤ maxSum Lb.dropLast (kb - 1) :=
      minSum_le_maxSum (s2_pairwise_dropLast hsb) (by omega)
    omega
  exact ⟨hU1_b_ge, hL1_b_le, hmax_b_split, hL1_b_le_U1_b⟩

private lemma s2_opWB_bounds_c {d p q s v : ℕ} {Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hv3 : 3 ≤ v) (hc_sum : v + Lc.sum = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hkc_eq : gcMinK Lc v p = gcMaxK Lc v (p + s))
    (hkc_lt : gcMinK Lc v p < Lc.length) :
    minSum Lc (gcMinK Lc v p) + 2 ≤ p + 1 ∧
    minSum Lc.dropLast (gcMinK Lc v p) = minSum Lc (gcMinK Lc v p) ∧
    p + 1 ≤ maxSum Lc.dropLast (gcMinK Lc v p) + (v - 1) := by
  have hc_ne : Lc ≠ [] := by intro h0; rw [h0] at hkc_lt; simp at hkc_lt
  set kc := gcMinK Lc v p
  have hLc_len : Lc.dropLast.length = Lc.length - 1 := List.length_dropLast
  have hLc_sum_eq : Lc.dropLast.sum + Lc.getLast hc_ne = Lc.sum := s2_sum_dropLast hc_ne
  have hVb_le : Lc.getLast hc_ne ≤ v := hLc_le (Lc.getLast hc_ne) (List.getLast_mem hc_ne)
  have hsc_ : Lc.dropLast.Pairwise (· ≤ ·) := s2_pairwise_dropLast hsc
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  have hkc_p : gcMaxK Lc v p = kc := by
    have h1 : kc ≤ gcMaxK Lc v p :=
      gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c
    have h2 : gcMaxK Lc v p ≤ gcMaxK Lc v (p + s) :=
      gcMaxK_mono (by omega) (by omega) (by omega) (by omega)
    omega
  have hL1_c_le : minSum Lc kc + 2 ≤ p + 1 := by
    have hsp := (gcMaxK_spec (L := Lc) (w := v) (t := p) (by omega) (by omega) (by omega)).2.1
    rw [hkc_p] at hsp; omega
  have hmin_c_eq : minSum Lc.dropLast kc = minSum Lc kc := s2_minSum_dropLast hc_ne (by omega)
  have hU1_c_ge : p + 1 ≤ maxSum Lc.dropLast kc + (v - 1) := by
    have hmax_sp := gcMaxK_spec (L := Lc) (w := v) (t := p + s) (by omega) (by omega) (by omega)
    by_cases hkc_last : kc < Lc.dropLast.length
    · have hnext := hmax_sp.2.2 (kc + 1) (by omega) (by omega)
      have hmin_eq : minSum Lc.dropLast (kc + 1) = minSum Lc (kc + 1) :=
        s2_minSum_dropLast hc_ne (by omega)
      have hgc_c := head_golden_crossing hsc_ (k := kc) hkc_last
      have hLc_ne_ : Lc.dropLast ≠ [] := by intro h0; rw [h0] at hkc_last; simp at hkc_last
      have hLc0_le : Lc.dropLast[0]'(List.length_pos_of_ne_nil hLc_ne_) ≤ v - 1 := by
        obtain ⟨y, hy, _, hyv⟩ := hLc_mid
        have hhead_eq : Lc.dropLast[0]'(List.length_pos_of_ne_nil hLc_ne_) =
            Lc[0]'(List.length_pos_of_ne_nil hc_ne) := by
          have h1 : (Lc.dropLast ++ [Lc.getLast hc_ne])[0]'(by simp) =
              Lc.dropLast[0]'(List.length_pos_of_ne_nil hLc_ne_) :=
            List.getElem_append_left (List.length_pos_of_ne_nil hLc_ne_)
          simp only [List.dropLast_append_getLast hc_ne] at h1
          exact h1.symm
        rw [hhead_eq]
        have := s2_head_le_mem hsc hc_ne hy
        omega
      omega
    · have hkc_eq_len : kc = Lc.dropLast.length := by omega
      have hmax_sum : maxSum Lc.dropLast kc = Lc.dropLast.sum := by rw [hkc_eq_len, s2_maxSum_len]
      have hnext := hmax_sp.2.2 Lc.length le_rfl (by omega)
      rw [s2_minSum_len] at hnext
      by_cases hVb_lt : Lc.getLast hc_ne < q
      · omega
      · obtain ⟨y, hy, hy2, hyv⟩ := hLc_mid
        have hy_in : y ∈ Lc.dropLast := by
          have hmem : y ∈ Lc.dropLast ++ [Lc.getLast hc_ne] := by
            rw [List.dropLast_append_getLast hc_ne]; exact hy
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact h1
          · omega
        have hLc_sum_ge : 2 ≤ Lc.dropLast.sum := by
          obtain ⟨l1, l2, hl⟩ := List.append_of_mem hy_in
          rw [hl]; simp; omega
        omega
  exact ⟨hL1_c_le, hmin_c_eq, hU1_c_ge⟩

private lemma s2_opWB_glue {d h p q s w v d1 Wa Vb w1 w2 v1 v2 kb kc : ℕ}
    {a b c s1_b s2_b s1_c s2_c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hb_ne : Lb ≠ []) (hc_ne : Lc ≠ [])
    (hWa_eq : Wa = Lb.getLast hb_ne) (hVb_eq : Vb = Lc.getLast hc_ne)
    (hWa3 : 3 ≤ Wa) (hVb3 : 3 ≤ Vb)
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hLb_sp : (Lb.dropLast : Multiset ℕ) = s1_b + s2_b)
    (hLc_sp : (Lc.dropLast : Multiset ℕ) = s1_c + s2_c)
    (hs1b_card : s1_b.card = kb - 1) (hs1c_card : s1_c.card = kc)
    (hkb1 : 1 ≤ kb) (hT_hi : kb + kc ≤ p - 4) (hT_par : (p - 2 - (kb + kc)) % 2 = 0)
    (hh1_hi : (p - 2 - (kb + kc)) / 2 ≤ h - 2)
    (hw1_lo : 1 ≤ w1) (hw2_lo : 2 ≤ w2) (hww : w1 + w2 = w) (hws1 : w1 + Wa + s1_b.sum = d1)
    (hv1_lo : 2 ≤ v1) (hv2_lo : 1 ≤ v2) (hvv : v1 + v2 = v) (hvs1 : v1 + s1_c.sum = d1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hLb_pos_len : 1 ≤ Lb.length := List.length_pos_of_ne_nil hb_ne
  have hLc_pos_len : 1 ≤ Lc.length := List.length_pos_of_ne_nil hc_ne
  have hLb_len : Lb.dropLast.length = Lb.length - 1 := List.length_dropLast
  have hLc_len : Lc.dropLast.length = Lc.length - 1 := List.length_dropLast
  have hLb_sum_eq : Lb.dropLast.sum + Wa = Lb.sum := by rw [hWa_eq]; exact s2_sum_dropLast hb_ne
  have hLc_sum_eq : Lc.dropLast.sum + Vb = Lc.sum := by rw [hVb_eq]; exact s2_sum_dropLast hc_ne
  have hs1b_p : ∀ x ∈ s1_b, 1 ≤ x := fun x hx =>
    hLb_pos x (List.dropLast_subset _ (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inl hx))))
  have hs2b_p : ∀ x ∈ s2_b, 1 ≤ x := fun x hx =>
    hLb_pos x (List.dropLast_subset _ (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr hx))))
  have hs1c_p : ∀ y ∈ s1_c, 1 ≤ y := fun y hy =>
    hLc_pos y (List.dropLast_subset _ (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy))))
  have hs2c_p : ∀ y ∈ s2_c, 1 ≤ y := fun y hy =>
    hLc_pos y (List.dropLast_subset _ (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy))))
  have hLb_sp_sum : s1_b.sum + s2_b.sum = Lb.dropLast.sum := by
    have := congrArg Multiset.sum hLb_sp; simpa using this.symm
  have hLc_sp_sum : s1_c.sum + s2_c.sum = Lc.dropLast.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa using this.symm
  have hLb_sp_card : s1_b.card + s2_b.card = Lb.dropLast.length := by
    have := congrArg Multiset.card hLb_sp; simpa using this.symm
  have hLc_sp_card : s1_c.card + s2_c.card = Lc.dropLast.length := by
    have := congrArg Multiset.card hLc_sp; simpa using this.symm
  set h1 := (p - 2 - (kb + kc)) / 2
  set h2 := h - 1 - h1
  have ht1 : HasR1Edge (d1 - 1) (p - 1) ((w1 + 1) ::ₘ (Wa - 2) ::ₘ s1_b) ((v1 - 1) ::ₘ s1_c)
      (w1 + 1) (v1 - 1) :=
    hasR1Edge_universal (h := h1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hmem
        · omega
        · exact hs1b_p x hmem)
      hs1c_p
      (by simp; omega) (by omega) (by simp; omega)
  have ht2 : HasR1Edge (d - d1 - 1) (q - 1) ((w2 - 1) ::ₘ s2_b) ((v2 + 1) ::ₘ (Vb - 2) ::ₘ s2_c)
      (w2 - 1) (v2 + 1) :=
    hasR1Edge_universal (h := h2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      hs2b_p
      (fun y hy => by
        rw [Multiset.mem_cons] at hy
        rcases hy with rfl | hmem
        · omega
        · exact hs2c_p y hmem)
      (by omega) (by simp; omega) (by simp; omega)
  have hres := r2_lift_opWB (by omega) (by omega) (by omega) (by omega) ht1 ht2
  exact h2_real_cast
    (by omega)
    (by rw [ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
          show (d1 - 1 - (p - 1)) + (d - d1 - 1 - (q - 1)) = s by omega])
    (by rw [hb_eq, s2_coe_dropLast_cons hb_ne, ← hWa_eq, hLb_sp,
          show (w1 + 1) + (w2 - 1) = w by omega, show Wa - 2 + 2 = Wa by omega])
    (by rw [hc_eq, s2_coe_dropLast_cons hc_ne, ← hVb_eq, hLc_sp,
          show (v1 - 1) + (v2 + 1) = v by omega, show Vb - 2 + 2 = Vb by omega])
    hres

private lemma s2_opWB_dir {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hkb_eq : gcMinK Lb w p = gcMaxK Lb w (p + s))
    (hkc_eq : gcMinK Lc v p = gcMaxK Lc v (p + s))
    (hkb_lt : gcMinK Lb w p < Lb.length) (hkc_lt : gcMinK Lc v p < Lc.length)
    (hkb1 : 1 ≤ gcMinK Lb w p)
    (hWa3 : 3 ≤ Lb.getLast (by intro h0; rw [h0] at hkb_lt; simp at hkb_lt))
    (hVb3 : 3 ≤ Lc.getLast (by intro h0; rw [h0] at hkc_lt; simp at hkc_lt))
    (hT_hi : gcMinK Lb w p + gcMinK Lc v p ≤ p - 4)
    (hT_par : (p - 2 - (gcMinK Lb w p + gcMinK Lc v p)) % 2 = 0)
    (hh1_hi : (p - 2 - (gcMinK Lb w p + gcMinK Lc v p)) / 2 ≤ h - 2)
    (hcross : minSum Lc (gcMinK Lc v p) + 2 ≤ maxSum Lb (gcMinK Lb w p) + (w - 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_ne : Lb ≠ [] := by intro h0; rw [h0] at hkb_lt; simp at hkb_lt
  have hc_ne : Lc ≠ [] := by intro h0; rw [h0] at hkc_lt; simp at hkc_lt
  have hLb_len : Lb.dropLast.length = Lb.length - 1 := List.length_dropLast
  have hLc_len : Lc.dropLast.length = Lc.length - 1 := List.length_dropLast
  obtain ⟨hU1_b_ge, hL1_b_le, hmax_b_split, hL1_b_le_U1_b⟩ :=
    s2_opWB_bounds_b hp4 (by omega) hs1 hpqs hw3 hb_sum hsb hLb_pos hLb_le hLb_mid
      hkb_eq hkb_lt hkb1 hb_ne
  obtain ⟨hL1_c_le, hmin_c_eq, hU1_c_ge⟩ :=
    s2_opWB_bounds_c hp4 hpq hs1 hpqs hv3 hc_sum hsc hLc_pos hLc_le hLc_mid hkc_eq hkc_lt
  set d1 := max p (max (minSum Lb.dropLast (gcMinK Lb w p - 1) + Lb.getLast hb_ne + 1)
    (minSum Lc (gcMinK Lc v p) + 2))
  have hd1_lo : p ≤ d1 := le_max_left _ _
  have hd1_L1b : minSum Lb.dropLast (gcMinK Lb w p - 1) + Lb.getLast hb_ne + 1 ≤ d1 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hd1_L1c : minSum Lc (gcMinK Lc v p) + 2 ≤ d1 :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hd1_hi : d1 ≤ p + 1 := max_le (by omega) (max_le hL1_b_le hL1_c_le)
  have hd1_U1b : d1 ≤ maxSum Lb (gcMinK Lb w p) + (w - 2) :=
    max_le hU1_b_ge (max_le hL1_b_le_U1_b hcross)
  have hd1_U1c : d1 ≤ maxSum Lc.dropLast (gcMinK Lc v p) + (v - 1) := le_trans hd1_hi hU1_c_ge
  obtain ⟨s1_b, s2_b, hLb_sp, hs1b_card, hs1b_lo, hs1b_hi⟩ :=
    discrete_ivt_sorted (s2_pairwise_dropLast hsb) (maxGapOk_dropLast hgb)
      (k := gcMinK Lb w p - 1) (A := d1 - (w - 2) - Lb.getLast hb_ne) (B := d1 - 1 - Lb.getLast hb_ne)
      (by omega) (by omega) (by omega) (by omega)
      (by by_cases h : Lb.getLast hb_ne + (w - 2) ≤ d1
          · right; right; omega
          · left; omega)
  obtain ⟨s1_c, s2_c, hLc_sp, hs1c_card, hs1c_lo, hs1c_hi⟩ :=
    discrete_ivt_sorted (s2_pairwise_dropLast hsc) (maxGapOk_dropLast hgc)
      (k := gcMinK Lc v p) (A := d1 - (v - 1)) (B := d1 - 2)
      (by omega) (by omega) (by omega) (by omega)
      (by by_cases h : v - 1 ≤ d1
          · right; right; omega
          · left; omega)
  exact s2_opWB_glue
    (w1 := d1 - Lb.getLast hb_ne - s1_b.sum) (w2 := w - (d1 - Lb.getLast hb_ne - s1_b.sum))
    (v1 := d1 - s1_c.sum) (v2 := v - (d1 - s1_c.sum))
    hh2 hp4 hpq hs1 hpqs ha_eq hbc_card hb_eq hc_eq hb_sum hc_sum hb_ne hc_ne rfl rfl
    hWa3 hVb3 hLb_pos hLc_pos hd1_lo (by omega) hLb_sp hLc_sp hs1b_card hs1c_card
    hkb1 hT_hi hT_par hh1_hi (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

private lemma s2_parity_side_bounds {d p q s w : ℕ} {L : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hsum : w + L.sum = d)
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ w)
    (hmid : ∃ x ∈ L, 2 ≤ x ∧ x < w)
    (heq : gcMinK L w p = gcMaxK L w (p + s)) :
    p ≤ maxSum L (gcMinK L w p) + (w - 2) ∧ minSum L (gcMinK L w p) + 2 ≤ p + 1 := by
  have hna : L = [] ∨ ∃ x ∈ L, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hmid; ⟨x, hx, hxw⟩)
  have hk_p1 : gcMinK L w (p + 1) = gcMinK L w p := by
    have h1 := gcMinK_mono (L := L) (w := w) (t₁ := p) (t₂ := p + 1) (by omega) (by omega)
    have h2 := gcMinK_mono (L := L) (w := w) (t₁ := p + 1) (t₂ := p + s) (by omega) (by omega)
    have h3 := gcMinK_le_gcMaxK (t := p + s) hsort hpos hle (by omega) (by omega) (by omega) hna
    omega
  have hk_p : gcMaxK L w p = gcMinK L w p := by
    have h1 := gcMinK_le_gcMaxK (t := p) hsort hpos hle (by omega) (by omega) (by omega) hna
    have h2 := gcMaxK_mono (L := L) (w := w) (t₁ := p) (t₂ := p + s) (by omega) (by omega) (by omega) (by omega)
    omega
  have hU : p ≤ maxSum L (gcMinK L w p) + (w - 2) := by
    have hsp := (gcMinK_spec (L := L) (w := w) (t := p + 1) (by omega)).2.1
    rw [hk_p1] at hsp; omega
  have hL : minSum L (gcMinK L w p) + 2 ≤ p + 1 := by
    have hsp := (gcMaxK_spec (L := L) (w := w) (t := p) (by omega) (by omega) (by omega)).2.1
    rw [hk_p] at hsp; omega
  exact ⟨hU, hL⟩

private lemma s2_parity_sym_ok {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hkb_eq : gcMinK Lb w p = gcMaxK Lb w (p + s))
    (hkc_eq : gcMinK Lc v p = gcMaxK Lc v (p + s))
    (hkb_lt : gcMinK Lb w p < Lb.length)
    (hT_lo : 1 ≤ gcMinK Lb w p + gcMinK Lc v p)
    (hnk1b : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (hnot_dir : ¬ (1 ≤ gcMinK Lb w p ∧
      minSum Lc (gcMinK Lc v p) + 2 ≤ maxSum Lb (gcMinK Lb w p) + (w - 2))) :
    1 ≤ gcMinK Lc v p ∧
      minSum Lb (gcMinK Lb w p) + 2 ≤ maxSum Lc (gcMinK Lc v p) + (v - 2) := by
  obtain ⟨hU1_b_ge, hL2_b_le⟩ :=
    s2_parity_side_bounds hp4 hq4 hs1 hpqs hw3 hb_sum hsb hLb_pos hLb_le hLb_mid hkb_eq
  obtain ⟨hU2_c_ge, hL1_c_le⟩ :=
    s2_parity_side_bounds hp4 hq4 hs1 hpqs hv3 hc_sum hsc hLc_pos hLc_le hLc_mid hkc_eq
  by_cases hkb0 : gcMinK Lb w p = 0
  · refine ⟨by omega, ?_⟩
    rw [hkb0, s2_minSum_zero]; omega
  · have hkb1 : 1 ≤ gcMinK Lb w p := by omega
    have hlt1 : maxSum Lb (gcMinK Lb w p) + (w - 2) < minSum Lc (gcMinK Lc v p) + 2 := by
      by_contra hge; exact hnot_dir ⟨hkb1, not_lt.mp hge⟩
    have hkc1 : 1 ≤ gcMinK Lc v p := by
      by_contra h0
      have hkc0 : gcMinK Lc v p = 0 := by omega
      rw [hkc0, s2_minSum_zero] at hlt1; omega
    refine ⟨hkc1, ?_⟩
    by_contra hlt2
    have h1 : minSum Lb (gcMinK Lb w p) ≤ maxSum Lb (gcMinK Lb w p) :=
      minSum_le_maxSum hsb (by omega)
    have hw_eq : w = 3 := by omega
    have heq_b : minSum Lb (gcMinK Lb w p) = maxSum Lb (gcMinK Lb w p) := by omega
    have hall_b : ∀ x ∈ Lb, x = Lb[0]'(by omega) :=
      stt_all_eq_of_minSum_eq_maxSum hsb (by omega) hkb_lt heq_b
    obtain ⟨x, hx, hx2, hxw⟩ := hLb_mid
    have hLb0 : Lb[0]'(by omega) = 2 := by have := hall_b x hx; omega
    exact hnk1b ⟨hw_eq, fun y hy => by have := hall_b y hy; omega⟩

private lemma s2_parity_opWB {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hlo_eq_hi : gcMinK Lb w p + gcMinK Lc v p = gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s))
    (hT_lo : 1 ≤ gcMinK Lb w p + gcMinK Lc v p)
    (hT_hi : gcMinK Lb w p + gcMinK Lc v p ≤ p - 4)
    (hT_par : (p - 2 - (gcMinK Lb w p + gcMinK Lc v p)) % 2 = 0)
    (hh1_hi : (p - 2 - (gcMinK Lb w p + gcMinK Lc v p)) / 2 ≤ h - 2)
    (hnk1b : ¬ (w = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (hnk1c : ¬ (v = 3 ∧ ∀ y ∈ Lc, y ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  have hkb_le : gcMinK Lb w p ≤ gcMaxK Lb w (p + s) :=
    le_trans (gcMinK_mono (by omega) (by omega))
      (gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b)
  have hkc_le : gcMinK Lc v p ≤ gcMaxK Lc v (p + s) :=
    le_trans (gcMinK_mono (by omega) (by omega))
      (gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c)
  have hkb_eq : gcMinK Lb w p = gcMaxK Lb w (p + s) := by omega
  have hkc_eq : gcMinK Lc v p = gcMaxK Lc v (p + s) := by omega
  have hkb_lt : gcMinK Lb w p < Lb.length :=
    s2_parity_k_lt_len hpq hs1 hpqs (by omega) hw3 hb_sum hsb hLb_mid
  have hkc_lt : gcMinK Lc v p < Lc.length :=
    s2_parity_k_lt_len hpq hs1 hpqs (by omega) hv3 hc_sum hsc hLc_mid
  have hWa3 : 3 ≤ Lb.getLast (by intro h0; rw [h0] at hkb_lt; simp at hkb_lt) :=
    s2_parity_last_ge3 hp4 (by omega) hs1 hpqs (by omega) hw3 hb_sum hsb hkb_eq hkb_lt hnk1b
  have hVb3 : 3 ≤ Lc.getLast (by intro h0; rw [h0] at hkc_lt; simp at hkc_lt) :=
    s2_parity_last_ge3 hp4 (by omega) hs1 hpqs (by omega) hv3 hc_sum hsc hkc_eq hkc_lt hnk1c
  by_cases hdir : 1 ≤ gcMinK Lb w p ∧
      minSum Lc (gcMinK Lc v p) + 2 ≤ maxSum Lb (gcMinK Lb w p) + (w - 2)
  · exact s2_opWB_dir hh2 hp4 hpq hs1 hpqs ha_eq hbc_card hw3 hv3
      hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hgb hgc
      hkb_eq hkc_eq hkb_lt hkc_lt hdir.1 hWa3 hVb3 hT_hi hT_par hh1_hi hdir.2
  · have hdir_sym := s2_parity_sym_ok hp4 (by omega) hs1 hpqs hw3 hv3 hb_sum hc_sum
      hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hkb_eq hkc_eq hkb_lt
      hT_lo hnk1b hdir
    exact h2_swap_bc (s2_opWB_dir hh2 hp4 hpq hs1 hpqs ha_eq (by omega) hv3 hw3
      hc_eq hb_eq hc_sum hb_sum hsc hsb hLc_pos hLc_le hLb_pos hLb_le hLc_mid hLb_mid hgc hgb
      hkc_eq hkb_eq hkc_lt hkb_lt hdir_sym.1 hVb3 hWa3
      (by omega) (by rw [add_comm]; exact hT_par) (by rw [add_comm]; exact hh1_hi) hdir_sym.2)

-- 6. Unified trichotomy classification for lo / tight_lo / hi / tight_hi

private lemma s2_ge1_of_sum_ge {r w v : ℕ} {Lb Lc : List ℕ}
    (hr4 : 4 ≤ r) (hv3 : 3 ≤ v)
    (hsc : Lc.Pairwise (· ≤ ·)) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hr_c : r ≤ Lc.sum + (v - 1))
    (hsum : r - 2 ≤ gcMinK Lb w r + gcMinK Lc v r) :
    1 ≤ gcMinK Lb w r := by
  by_contra h0
  have hkb0 : gcMinK Lb w r = 0 := by omega
  have hkc_ge : r - 2 ≤ gcMinK Lc v r := by omega
  have hsp := gcMinK_spec (L := Lc) (w := v) (t := r) hr_c
  have hprev := hsp.2.2 (gcMinK Lc v r - 1) (by omega)
  have hgt : Lc.length < Lc.sum :=
    s2_len_lt_sum_of_mid hLc_pos (let ⟨y, hy, hy2, _⟩ := hLc_mid; ⟨y, hy, hy2⟩)
  have h1 := maxSum_ge_add_one hsc hLc_pos hgt (k := gcMinK Lc v r - 1) (by omega) (by omega)
  omega

private lemma s2_trichotomy_pair3 {r w v k1 k2 δ maxSum_b : ℕ} {Lc : List ℕ}
    (hr4 : 4 ≤ r) (hδ : δ ≤ 1) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hk_sum : r + δ ≤ k1 + k2 + 4)
    (h3k1 : 3 * k1 ≤ maxSum_b) (hmax_b : maxSum_b + w ≤ r + δ)
    (h2k2 : 2 * k2 ≤ maxSum Lc k2) (hmax_c : maxSum Lc k2 + v ≤ r + δ)
    (hB2_eq : 1 ≤ k2 → maxSum Lc k2 = 2 * k2 → ∀ y ∈ Lc, y ≤ 2) :
    (r = 4 ∧ δ = 0 ∧ w ≤ 4 ∧ v ≤ 4) ∨
    (r + δ = 6 ∧ ((w = 3 ∧ v = 3) ∨ (w = 3 ∧ v = 4 ∧ ∀ y ∈ Lc, y ≤ 2))) ∨
    (v = 3 ∧ (∀ y ∈ Lc, y ≤ 2) ∧
      ((r = 4 ∧ w ≤ 5) ∨ (r = 5 ∧ w ≤ 5) ∨ (r = 6 ∧ w ≤ 4) ∨ (r = 7 ∧ w ≤ 4) ∨
        (r = 8 ∧ w = 3) ∨ (r = 9 ∧ w = 3))) := by
  set Sc := maxSum Lc k2 - 2 * k2
  have hSc : maxSum Lc k2 = 2 * k2 + Sc := by omega
  have hI : r + v + δ + Sc ≤ 8 + 2 * k1 := by omega
  have hII : k1 + w + v + Sc ≤ 8 := by omega
  by_cases hr40 : r = 4 ∧ δ = 0
  · left; exact ⟨hr40.1, hr40.2, by omega, by omega⟩
  · have hrd5 : 5 ≤ r + δ := by omega
    by_cases hv4 : v = 4
    · have hk1_eq : k1 = 1 := by omega
      have hw_eq : w = 3 := by omega
      have hSc0 : Sc = 0 := by omega
      have hrd6 : r + δ = 6 := by omega
      have hk2_1 : 1 ≤ k2 := by omega
      have hle2 : ∀ y ∈ Lc, y ≤ 2 := hB2_eq hk2_1 (by omega)
      right; left; exact ⟨hrd6, Or.inr ⟨hw_eq, hv4, hle2⟩⟩
    · have hv3_eq : v = 3 := by omega
      by_cases hSc0 : Sc = 0
      · have hk2_1 : 1 ≤ k2 := by omega
        have hle2 : ∀ y ∈ Lc, y ≤ 2 := hB2_eq hk2_1 (by omega)
        right; right
        refine ⟨hv3_eq, hle2, ?_⟩
        omega
      · have hw3_eq : w = 3 := by omega
        have hk1_eq : k1 = 1 := by omega
        have hSc1 : Sc = 1 := by omega
        have hrd6 : r + δ = 6 := by omega
        right; left; exact ⟨hrd6, Or.inl ⟨hw3_eq, hv3_eq⟩⟩

private lemma s2_trichotomy_classify {d h r r' s w v k1 k2 δ : ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hr4 : 4 ≤ r) (hs1 : 1 ≤ s) (hδ : δ ≤ 1)
    (hd_eq : r + r' + s = d)
    (hlen : Lb.length + Lc.length + 2 * h + 2 = r + r')
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hk1 : k1 ≤ Lb.length) (hk2 : k2 ≤ Lc.length)
    (hk_sum : r + δ ≤ k1 + k2 + 4)
    (hmax_b : maxSum Lb k1 + w ≤ r + δ) (hmax_c : maxSum Lc k2 + v ≤ r + δ) :
    (r = 4 ∧ δ = 0 ∧ w ≤ 4 ∧ v ≤ 4) ∨
    (r + δ = 6 ∧ ((w = 3 ∧ v = 3) ∨ (w = 3 ∧ v = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨
      (w = 4 ∧ v = 3 ∧ ∀ x ∈ Lb, x ≤ 2))) ∨
    (v = 3 ∧ (∀ y ∈ Lc, y ≤ 2) ∧
      ((r = 4 ∧ w ≤ 5) ∨ (r = 5 ∧ w ≤ 5) ∨ (r = 6 ∧ w ≤ 4) ∨ (r = 7 ∧ w ≤ 4) ∨
        (r = 8 ∧ w = 3) ∨ (r = 9 ∧ w = 3))) ∨
    (w = 3 ∧ (∀ x ∈ Lb, x ≤ 2) ∧
      ((r = 4 ∧ v ≤ 5) ∨ (r = 5 ∧ v ≤ 5) ∨ (r = 6 ∧ v ≤ 4) ∨ (r = 7 ∧ v ≤ 4) ∨
        (r = 8 ∧ v = 3) ∨ (r = 9 ∧ v = 3))) := by
  rcases stt_maxSum_trichotomy hsb hLb_pos hk1 with hB1_b | ⟨hB2_b1, hB2_b2, hB2_b3⟩ | hB3_b
  · exfalso; omega
  · rcases stt_maxSum_trichotomy hsc hLc_pos hk2 with hB1_c | ⟨hB2_c1, hB2_c2, hB2_c3⟩ | hB3_c
    · exfalso; omega
    · exfalso; omega
    · rcases s2_trichotomy_pair3 hr4 hδ hv3 hw3 (by omega) hB3_c hmax_c hB2_b1 hmax_b hB2_b3 with
        ⟨hr4', hδ0, hv4, hw4⟩ | ⟨hrd6, hcase⟩ | ⟨hw3', hle2, hrv⟩
      · exact Or.inl ⟨hr4', hδ0, hw4, hv4⟩
      · right; left
        refine ⟨hrd6, ?_⟩
        rcases hcase with ⟨hv3', hw3'⟩ | ⟨hv3', hw4', hle2⟩
        · exact Or.inl ⟨hw3', hv3'⟩
        · exact Or.inr (Or.inr ⟨hw4', hv3', hle2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hw3', hle2, hrv⟩))
  · rcases stt_maxSum_trichotomy hsc hLc_pos hk2 with hB1_c | ⟨hB2_c1, hB2_c2, hB2_c3⟩ | hB3_c
    · exfalso; omega
    · rcases s2_trichotomy_pair3 hr4 hδ hw3 hv3 hk_sum hB3_b hmax_b hB2_c1 hmax_c hB2_c3 with
        ⟨hr4', hδ0, hw4, hv4⟩ | ⟨hrd6, hcase⟩ | ⟨hv3', hle2, hrw⟩
      · exact Or.inl ⟨hr4', hδ0, hw4, hv4⟩
      · right; left
        refine ⟨hrd6, ?_⟩
        rcases hcase with ⟨hw3', hv3'⟩ | ⟨hw3', hv4', hle2⟩
        · exact Or.inl ⟨hw3', hv3'⟩
        · exact Or.inr (Or.inl ⟨hw3', hv4', hle2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hv3', hle2, hrw⟩))
    · by_cases hr40 : r = 4 ∧ δ = 0
      · exact Or.inl ⟨hr40.1, hr40.2, by omega, by omega⟩
      · have hrd6 : r + δ = 6 := by omega
        have hw3' : w = 3 := by omega
        have hv3' : v = 3 := by omega
        exact Or.inr (Or.inl ⟨hrd6, Or.inl ⟨hw3', hv3'⟩⟩)

private lemma s2_dispatch_p4 {d h q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : 4 + q + s = d)
    (ha_eq : a = 4 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = 4 + q)
    (hw3 : 3 ≤ w) (hw4 : w ≤ 4) (hv3 : 3 ≤ v) (hv4 : v ≤ 4)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hk1c : v = 3 ∧ ∀ y ∈ Lc, y ≤ 2
  · obtain ⟨rfl, hle2⟩ := hk1c
    exact s3_k1_lo_tight hh2 le_rfl hq4 hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3
      hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hle2 hLb_mid hLc_mid hnot_sp1
      (Or.inl ⟨rfl, by omega⟩)
  · by_cases hk1b : w = 3 ∧ ∀ x ∈ Lb, x ≤ 2
    · obtain ⟨rfl, hle2⟩ := hk1b
      exact h2_swap_bc (s3_k1_lo_tight hh2 le_rfl hq4 hs1 hpqs ha_eq hc hb hc3 hb3 (by omega) hv3
        hc_eq hb_eq hsc hsb hLc_pos hLc_le hLb_pos hle2 hLc_mid hLb_mid (s2_swap_not_sp1 hnot_sp1)
        (Or.inl ⟨rfl, by omega⟩))
    · exact s3_p4_small hh2 hq4 hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hw4 hv3 hv4
        hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1 hk1b hk1c

private lemma s2_dispatch_p56 {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hd11 : 11 ≤ d) (hp56 : p = 5 ∨ p = 6) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hcase : (w = 3 ∧ v = 3) ∨ (w = 3 ∧ v = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨
      (w = 4 ∧ v = 3 ∧ ∀ x ∈ Lb, x ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw4 : w ≤ 4 := by rcases hcase with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  have hv4 : v ≤ 4 := by rcases hcase with ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
  by_cases hk1c : v = 3 ∧ ∀ y ∈ Lc, y ≤ 2
  · obtain ⟨rfl, hle2⟩ := hk1c
    exact s3_k1_lo_tight hh2 (by omega) hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3
      hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hle2 hLb_mid hLc_mid hnot_sp1
      (by rcases hp56 with rfl | rfl; · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  · by_cases hk1b : w = 3 ∧ ∀ x ∈ Lb, x ≤ 2
    · obtain ⟨rfl, hle2⟩ := hk1b
      exact h2_swap_bc (s3_k1_lo_tight hh2 (by omega) hpq hs1 hpqs ha_eq hc hb hc3 hb3 (by omega) hv3
        hc_eq hb_eq hsc hsb hLc_pos hLc_le hLb_pos hle2 hLc_mid hLb_mid (s2_swap_not_sp1 hnot_sp1)
        (by rcases hp56 with rfl | rfl; · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
    · rcases hcase with h1 | h2 | ⟨hw4', hv3', hle2⟩
      · exact s3_p56_small hh2 hd11 hp56 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card
          hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1 hk1b hk1c
          (Or.inl h1)
      · exact s3_p56_small hh2 hd11 hp56 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card
          hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1 hk1b hk1c
          (Or.inr h2)
      · exact h2_swap_bc (s3_p56_small hh2 hd11 hp56 hpq hs1 hpqs ha_eq hc hb hc3 hb3 (by omega)
          hc_eq hb_eq hsc hsb hLc_pos hLc_le hLb_pos hLb_le hLc_mid hLb_mid
          (s2_swap_not_sp1 hnot_sp1) hk1c hk1b (Or.inr ⟨hv3', hw4', hle2⟩))

private lemma s2_q56_impossible {d h p q s w v : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hq6 : q ≤ 6) (hbc_card : b.card + c.card + 2 * h = p + q)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hcase : (w = 3 ∧ v = 3) ∨ (w = 3 ∧ v = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨
      (w = 4 ∧ v = 3 ∧ ∀ x ∈ Lb, x ≤ 2)) : False := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hle2⟩ | ⟨rfl, rfl, hle2⟩
  · have h1 : Lb.sum ≤ 3 * Lb.length := stt_list_sum_le_mul hLb_le
    have h2 : Lc.sum ≤ 3 * Lc.length := stt_list_sum_le_mul hLc_le
    omega
  · have h1 : Lb.sum ≤ 3 * Lb.length := stt_list_sum_le_mul hLb_le
    have h2 : Lc.sum ≤ 2 * Lc.length := stt_list_sum_le_mul hle2
    omega
  · have h1 : Lb.sum ≤ 2 * Lb.length := stt_list_sum_le_mul hle2
    have h2 : Lc.sum ≤ 3 * Lc.length := stt_list_sum_le_mul hLc_le
    omega

private lemma s2_hpw_mono {p q w : ℕ} (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (h : (q = 4 ∧ w ≤ 5) ∨ (q = 5 ∧ w ≤ 5) ∨ (q = 6 ∧ w ≤ 4) ∨ (q = 7 ∧ w ≤ 4) ∨
      (q = 8 ∧ w = 3) ∨ (q = 9 ∧ w = 3)) :
    (p = 4 ∧ w ≤ 5) ∨ (p = 5 ∧ w ≤ 5) ∨ (p = 6 ∧ w ≤ 4) ∨ (p = 7 ∧ w ≤ 4) ∨
      (p = 8 ∧ w = 3) ∨ (p = 9 ∧ w = 3) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma s2_dispatch_trichotomy_p {d h p q s w v k1 k2 δ : ℕ} {a b c : Multiset ℕ}
    {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hd11 : 11 ≤ d) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hδ : δ ≤ 1)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hk1 : k1 ≤ Lb.length) (hk2 : k2 ≤ Lc.length)
    (hk_sum : p + δ ≤ k1 + k2 + 4)
    (hmax_b : maxSum Lb k1 + w ≤ p + δ) (hmax_c : maxSum Lc k2 + v ≤ p + δ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  rcases s2_trichotomy_classify hh2 hp4 hs1 hδ hpqs (by omega) hw3 hv3 hsb hsc
      hLb_pos hLc_pos hb_sum hc_sum hk1 hk2 hk_sum hmax_b hmax_c with
    ⟨rfl, _, hw4, hv4⟩ | ⟨hpd6, hcase⟩ | ⟨rfl, hle2, hpw⟩ | ⟨rfl, hle2, hpv⟩
  · exact s2_dispatch_p4 hh2 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hw4 hv3 hv4
      hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
  · exact s2_dispatch_p56 hh2 hd11 (by omega) hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card
      hw3 hv3 hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1 hcase
  · exact s3_k1_lo_tight hh2 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3
      hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hle2 hLb_mid hLc_mid hnot_sp1 hpw
  · exact h2_swap_bc (s3_k1_lo_tight hh2 hp4 hpq hs1 hpqs ha_eq hc hb hc3 hb3 (by omega) hv3
      hc_eq hb_eq hsc hsb hLc_pos hLc_le hLb_pos hle2 hLc_mid hLb_mid
      (s2_swap_not_sp1 hnot_sp1) hpv)

private lemma s2_dispatch_trichotomy_q {d h p q s w v k1 k2 δ : ℕ} {a b c : Multiset ℕ}
    {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s) (hδ : δ ≤ 1)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hk1 : k1 ≤ Lb.length) (hk2 : k2 ≤ Lc.length)
    (hk_sum : q + δ ≤ k1 + k2 + 4)
    (hmax_b : maxSum Lb k1 + w ≤ q + δ) (hmax_c : maxSum Lc k2 + v ≤ q + δ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  rcases s2_trichotomy_classify (r := q) (r' := p) hh2 (by omega) hs1 hδ (by omega) (by omega)
      hw3 hv3 hsb hsc hLb_pos hLc_pos hb_sum hc_sum hk1 hk2 hk_sum hmax_b hmax_c with
    ⟨hq4, _, hw4, hv4⟩ | ⟨hqd6, hcase⟩ | ⟨rfl, hle2, hqw⟩ | ⟨rfl, hle2, hqv⟩
  · have hp_eq : p = 4 := by omega
    subst hp_eq
    exact s2_dispatch_p4 hh2 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hw4 hv3 hv4
      hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
  · exact absurd (s2_q56_impossible hh2 hpq hs1 hpqs (by omega) hbc_card
      hb_eq hc_eq hb_sum hc_sum hLb_le hLc_le hcase) id
  · exact s3_k1_lo_tight hh2 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3
      hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hle2 hLb_mid hLc_mid hnot_sp1
      (s2_hpw_mono hp4 hpq hqw)
  · exact h2_swap_bc (s3_k1_lo_tight hh2 hp4 hpq hs1 hpqs ha_eq hc hb hc3 hb3 (by omega) hv3
      hc_eq hb_eq hsc hsb hLc_pos hLc_le hLb_pos hle2 hLc_mid hLb_mid
      (s2_swap_not_sp1 hnot_sp1) (s2_hpw_mono hp4 hpq hqv))

private lemma s2_classify_lo {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hd11 : 11 ≤ d) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hlo_gt : p - 2 ≤ gcMinK Lb w p + gcMinK Lc v p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkb1 : 1 ≤ gcMinK Lb w p :=
    s2_ge1_of_sum_ge hp4 hv3 hsc hLc_pos hLc_mid (by omega) hlo_gt
  have hkc1 : 1 ≤ gcMinK Lc v p :=
    s2_ge1_of_sum_ge hp4 hw3 hsb hLb_pos hLb_mid (by omega) (by omega)
  have hsp_b := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  have hsp_c := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  have hmb := hsp_b.2.2 (gcMinK Lb w p - 1) (by omega)
  have hmc := hsp_c.2.2 (gcMinK Lc v p - 1) (by omega)
  exact s2_dispatch_trichotomy_p (k1 := gcMinK Lb w p - 1) (k2 := gcMinK Lc v p - 1) (δ := 0)
    hh2 hd11 hp4 hpq hs1 (by omega) hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hv3
    hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
    (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma s2_classify_tight_lo {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hd11 : 11 ≤ d) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hlo_eq : gcMinK Lb w p + gcMinK Lc v p = p - 3)
    (htb : maxSum Lb (gcMinK Lb w p) + (w - 1) = p)
    (htc : maxSum Lc (gcMinK Lc v p) + (v - 1) = p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsp_b := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  have hsp_c := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  exact s2_dispatch_trichotomy_p (k1 := gcMinK Lb w p) (k2 := gcMinK Lc v p) (δ := 1)
    hh2 hd11 hp4 hpq hs1 le_rfl hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hv3
    hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
    hsp_b.1 hsp_c.1 (by omega) (by omega) (by omega)

private lemma s2_classify_hi {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (h2hp : 2 * h ≤ p)
    (hhi_lt : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) ≤ p - 2 * h) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hmax_b : gcMaxK Lb w (p + s) = Lb.length - gcMinK Lb w q := by
    unfold gcMaxK; rw [show Lb.sum + w - (p + s) = q by omega]
  have hmax_c : gcMaxK Lc v (p + s) = Lc.length - gcMinK Lc v q := by
    unfold gcMaxK; rw [show Lc.sum + v - (p + s) = q by omega]
  have hsp_b := gcMinK_spec (L := Lb) (w := w) (t := q) (by omega)
  have hsp_c := gcMinK_spec (L := Lc) (w := v) (t := q) (by omega)
  have hj_ge : q - 2 ≤ gcMinK Lb w q + gcMinK Lc v q := by rw [hmax_b, hmax_c] at hhi_lt; omega
  have hjb1 : 1 ≤ gcMinK Lb w q :=
    s2_ge1_of_sum_ge (by omega) hv3 hsc hLc_pos hLc_mid (by omega) hj_ge
  have hjc1 : 1 ≤ gcMinK Lc v q :=
    s2_ge1_of_sum_ge (by omega) hw3 hsb hLb_pos hLb_mid (by omega) (by omega)
  have hmb := hsp_b.2.2 (gcMinK Lb w q - 1) (by omega)
  have hmc := hsp_c.2.2 (gcMinK Lc v q - 1) (by omega)
  exact s2_dispatch_trichotomy_q (k1 := gcMinK Lb w q - 1) (k2 := gcMinK Lc v q - 1) (δ := 0)
    hh2 hp4 hpq hs1 (by omega) hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hv3
    hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
    (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma s2_classify_tight_hi {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (h2hp : 2 * h ≤ p)
    (hhi_eq : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) = p + 1 - 2 * h)
    (htb : minSum Lb (gcMaxK Lb w (p + s)) + 1 = p + s)
    (htc : minSum Lc (gcMaxK Lc v (p + s)) + 1 = p + s) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hmax_b : gcMaxK Lb w (p + s) = Lb.length - gcMinK Lb w q := by
    unfold gcMaxK; rw [show Lb.sum + w - (p + s) = q by omega]
  have hmax_c : gcMaxK Lc v (p + s) = Lc.length - gcMinK Lc v q := by
    unfold gcMaxK; rw [show Lc.sum + v - (p + s) = q by omega]
  have hsp_b := gcMinK_spec (L := Lb) (w := w) (t := q) (by omega)
  have hsp_c := gcMinK_spec (L := Lc) (w := v) (t := q) (by omega)
  rw [hmax_b] at htb
  rw [hmax_c] at htc
  have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - gcMinK Lb w q) (Nat.sub_le _ _)
  rw [show Lb.length - (Lb.length - gcMinK Lb w q) = gcMinK Lb w q by omega] at hcb
  have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - gcMinK Lc v q) (Nat.sub_le _ _)
  rw [show Lc.length - (Lc.length - gcMinK Lc v q) = gcMinK Lc v q by omega] at hcc
  rw [hmax_b, hmax_c] at hhi_eq
  exact s2_dispatch_trichotomy_q (k1 := gcMinK Lb w q) (k2 := gcMinK Lc v q) (δ := 1)
    hh2 hp4 hpq hs1 le_rfl hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hv3
    hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1
    hsp_b.1 hsp_c.1 (by omega) (by omega) (by omega)

-- 7. Interval Dichotomy + solution_main

private def s2_Tmin (h p : ℕ) : ℕ :=
  if 2 * h ≤ p then p + 1 - 2 * h else if p % 2 = 0 then 1 else 0

private lemma s2_Tmin_props {h p : ℕ} (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) :
    s2_Tmin h p ≤ p - 3 ∧ (p - 1 - s2_Tmin h p) % 2 = 0 := by
  unfold s2_Tmin; split_ifs <;> omega

private lemma s2_Tmin_h1_hi {h p T : ℕ} (hh2 : 2 ≤ h) (hp4 : 4 ≤ p)
    (hTm : s2_Tmin h p ≤ T) : (p - 1 - T) / 2 ≤ h - 1 := by
  unfold s2_Tmin at hTm; split_ifs at hTm <;> omega

private lemma s2_Tmin_par_skip_bounds {h p T : ℕ} (hh2 : 2 ≤ h) (hp4 : 4 ≤ p)
    (hTm : s2_Tmin h p ≤ T) (hTp : T ≤ p - 3) (hodd : (p - 1 - T) % 2 ≠ 0) :
    1 ≤ T ∧ T ≤ p - 4 ∧ (p - 2 - T) % 2 = 0 ∧ (p - 2 - T) / 2 ≤ h - 2 := by
  unfold s2_Tmin at hTm; split_ifs at hTm <;> omega

private lemma s2_left_fail_step {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnf : ¬ (p < maxSum Lb (gcMinK Lb w p) + (w - 1) ∨
      p < maxSum Lc (gcMinK Lc v p) + (v - 1) ∨
      gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ≤ gcMinK Lb w p + gcMinK Lc v p)) :
    maxSum Lb (gcMinK Lb w p) + (w - 1) = p ∧
    maxSum Lc (gcMinK Lc v p) + (v - 1) = p ∧
    gcMinK Lb w p + gcMinK Lc v p + 2 ≤ gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ∧
    gcMinK Lb w p + gcMinK Lc v p + 2 ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) := by
  push Not at hnf
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  have hsp_b := (gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)).2.1
  have hsp_c := (gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)).2.1
  have htb : maxSum Lb (gcMinK Lb w p) + (w - 1) = p := by omega
  have htc : maxSum Lc (gcMinK Lc v p) + (v - 1) = p := by omega
  have hb_up : gcMinK Lb w p + 1 ≤ gcMinK Lb w (p + 1) := by
    by_contra hle
    have h1 := maxSum_mono Lb (show gcMinK Lb w (p + 1) ≤ gcMinK Lb w p by omega)
    have h2 := (gcMinK_spec (L := Lb) (w := w) (t := p + 1) (by omega)).2.1
    omega
  have hc_up : gcMinK Lc v p + 1 ≤ gcMinK Lc v (p + 1) := by
    by_contra hle
    have h1 := maxSum_mono Lc (show gcMinK Lc v (p + 1) ≤ gcMinK Lc v p by omega)
    have h2 := (gcMinK_spec (L := Lc) (w := v) (t := p + 1) (by omega)).2.1
    omega
  have h1 := le_trans (gcMinK_mono (L := Lb) (w := w) (t₁ := p + 1) (t₂ := p + s) (by omega) (by omega))
    (gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b)
  have h2 := le_trans (gcMinK_mono (L := Lc) (w := v) (t₁ := p + 1) (t₂ := p + s) (by omega) (by omega))
    (gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c)
  exact ⟨htb, htc, by omega, by omega⟩

private lemma s2_right_fail_step {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnf : ¬ (minSum Lb (gcMaxK Lb w (p + s)) + 1 < p + s ∨
      minSum Lc (gcMaxK Lc v (p + s)) + 1 < p + s ∨
      gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) ≤
        gcMaxK Lb w (p + s - 1) + gcMaxK Lc v (p + s - 1))) :
    minSum Lb (gcMaxK Lb w (p + s)) + 1 = p + s ∧
    minSum Lc (gcMaxK Lc v (p + s)) + 1 = p + s ∧
    gcMaxK Lb w (p + s - 1) + gcMaxK Lc v (p + s - 1) + 2 ≤
      gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) ∧
    gcMinK Lb w p + gcMinK Lc v p + 2 ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) := by
  push Not at hnf
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  have hsp_b := (gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)).2.1
  have hsp_c := (gcMaxK_spec (L := Lc) (w := v) (t := p + s) (by omega) (by omega) (by omega)).2.1
  have htb : minSum Lb (gcMaxK Lb w (p + s)) + 1 = p + s := by omega
  have htc : minSum Lc (gcMaxK Lc v (p + s)) + 1 = p + s := by omega
  have hb_dn : gcMaxK Lb w (p + s - 1) + 1 ≤ gcMaxK Lb w (p + s) := by
    by_contra hge
    have h1 := minSum_mono Lb (show gcMaxK Lb w (p + s) ≤ gcMaxK Lb w (p + s - 1) by omega)
    have h2 := (gcMaxK_spec (L := Lb) (w := w) (t := p + s - 1) (by omega) (by omega) (by omega)).2.1
    omega
  have hc_dn : gcMaxK Lc v (p + s - 1) + 1 ≤ gcMaxK Lc v (p + s) := by
    by_contra hge
    have h1 := minSum_mono Lc (show gcMaxK Lc v (p + s) ≤ gcMaxK Lc v (p + s - 1) by omega)
    have h2 := (gcMaxK_spec (L := Lc) (w := v) (t := p + s - 1) (by omega) (by omega) (by omega)).2.1
    omega
  have h1 := le_trans
    (gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b)
    (gcMaxK_mono (L := Lb) (w := w) (t₁ := p) (t₂ := p + s - 1) (by omega) (by omega) (by omega) (by omega))
  have h2 := le_trans
    (gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c)
    (gcMaxK_mono (L := Lc) (w := v) (t₁ := p) (t₂ := p + s - 1) (by omega) (by omega) (by omega) (by omega))
  exact ⟨htb, htc, by omega, by omega⟩

private lemma s2_both_fail_absurd {d p q s w v : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hb_ne : Lb ≠ []) (hc_ne : Lc ≠ [])
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1)))
    (hl2 : gcMinK Lb w p + gcMinK Lc v p + 2 = gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s))
    (hup : gcMinK Lb w p + gcMinK Lc v p + 2 ≤ gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1))
    (hdn : gcMaxK Lb w (p + s - 1) + gcMaxK Lc v (p + s - 1) + 2 ≤
      gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s)) : False := by
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  by_cases hs1_eq : s = 1
  · have hst := s2_hstep hp4 hq4 hpqs hw3 hv3 hb_eq hc_eq hb_sum hc_sum hb_ne hc_ne
      hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnot_sp1 p le_rfl (by omega)
    rw [show p + s - 1 = p by omega] at hdn
    omega
  · have h1 := le_trans
      (gcMinK_mono (L := Lb) (w := w) (t₁ := p + 1) (t₂ := p + s - 1) (by omega) (by omega))
      (gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b)
    have h2 := le_trans
      (gcMinK_mono (L := Lc) (w := v) (t₁ := p + 1) (t₂ := p + s - 1) (by omega) (by omega))
      (gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c)
    omega

private lemma s2_exists_even_T {p lo hi Tm : ℕ}
    (hp4 : 4 ≤ p) (hlo_hi : lo ≤ hi) (hlo_p3 : lo ≤ p - 3) (hTm_hi : Tm ≤ hi)
    (hTm_p3 : Tm ≤ p - 3) (hTm_par : (p - 1 - Tm) % 2 = 0)
    (hnot_skip : ¬ (lo = hi ∧ (p - 1 - lo) % 2 ≠ 0)) :
    ∃ T, lo ≤ T ∧ T ≤ hi ∧ Tm ≤ T ∧ T ≤ p - 3 ∧ (p - 1 - T) % 2 = 0 := by
  rcases le_total lo Tm with hlo_Tm | hTm_lo
  · exact ⟨Tm, hlo_Tm, hTm_hi, le_rfl, hTm_p3, hTm_par⟩
  · by_cases hlo_par : (p - 1 - lo) % 2 = 0
    · exact ⟨lo, le_rfl, hlo_hi, hTm_lo, hlo_p3, hlo_par⟩
    · rcases le_total hi (p - 3) with hhi_p3 | hp3_hi
      · have hlt : lo < hi := by
          by_contra hge
          exact hnot_skip ⟨by omega, hlo_par⟩
        exact ⟨lo + 1, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨p - 3, hlo_p3, hp3_hi, hTm_p3, le_rfl, by omega⟩

private lemma s2_interval_dichotomy {d h p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hh2 : 2 ≤ h) (hd11 : 11 ≤ d) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbc_card : b.card + c.card + 2 * h = p + q)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_eq : b = w ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hb_sum : w + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_mid : ∃ x ∈ Lb, 2 ≤ x ∧ x < w) (hLc_mid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hnot_sp1 : ¬ (∃ w0 v0, 3 ≤ w0 ∧ 3 ≤ v0 ∧
      (∀ x ∈ b.erase 1, x = w0 ∨ x = w0 - 1) ∧ (∀ y ∈ c.erase 1, y = v0 ∨ y = v0 - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : b.card = Lb.length + 1 := by rw [hb_eq]; simp
  have hc_card_eq : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hb_ne : Lb ≠ [] := by intro h0; rw [h0] at hb_card_eq; simp at hb_card_eq; omega
  have hc_ne : Lc ≠ [] := by intro h0; rw [h0] at hc_card_eq; simp at hc_card_eq; omega
  have hna_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr (let ⟨x, hx, _, hxw⟩ := hLb_mid; ⟨x, hx, hxw⟩)
  have hna_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hyv⟩ := hLc_mid; ⟨y, hy, hyv⟩)
  set lo := gcMinK Lb w p + gcMinK Lc v p
  set hi := gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s)
  have hlo_le_hi : lo ≤ hi := by
    have h1 := le_trans (gcMinK_mono (L := Lb) (w := w) (t₁ := p) (t₂ := p + s) (by omega) (by omega))
      (gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega) hna_b)
    have h2 := le_trans (gcMinK_mono (L := Lc) (w := v) (t₁ := p) (t₂ := p + s) (by omega) (by omega))
      (gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega) hna_c)
    omega
  obtain ⟨hTmin_le, hTmin_par⟩ := s2_Tmin_props hh2 hp4
  have run_at : ∀ T, s2_Tmin h p ≤ T → T ≤ p - 3 → (p - 1 - T) % 2 = 0 → lo ≤ T → T ≤ hi →
      (lo = T → p < maxSum Lb (gcMinK Lb w p) + (w - 1) ∨
        p < maxSum Lc (gcMinK Lc v p) + (v - 1) ∨
        gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ≤ T) →
      (hi = T → minSum Lb (gcMaxK Lb w (p + s)) + 1 < p + s ∨
        minSum Lc (gcMaxK Lc v (p + s)) + 1 < p + s ∨
        T ≤ gcMaxK Lb w (p + s - 1) + gcMaxK Lc v (p + s - 1)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := fun T hTm hTp hpar hTl hTh hL hR =>
    s2_run_gc (h1 := (p - 1 - T) / 2) (T := T)
      hh2 hp4 (by omega) hs1 hpqs ha_eq hb3 hc3 hbc_card hw3 hv3
      hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hgb hgc
      hnot_sp1 (by omega) (s2_Tmin_h1_hi hh2 hp4 hTm) (by omega) hTl hTh hL hR
  by_cases hlo_big : p - 2 ≤ lo
  · exact s2_classify_lo hh2 hd11 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hv3
      hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid
      hnot_sp1 hlo_big
  · by_cases hhi_sm : hi < s2_Tmin h p
    · unfold s2_Tmin at hhi_sm
      by_cases h2hp : 2 * h ≤ p
      · rw [if_pos h2hp] at hhi_sm
        exact s2_classify_hi hh2 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3 hv3
          hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid
          hnot_sp1 h2hp (by omega)
      · rw [if_neg h2hp] at hhi_sm
        have hpe : p % 2 = 0 := by split_ifs at hhi_sm <;> omega
        rw [if_pos hpe] at hhi_sm
        exact s2_hi0 hh2 hp4 hpq hs1 hpqs hpe (by omega) ha_eq hb3 hc3 hbc_card hw3 hv3
          hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid
          hnot_sp1 (by omega)
    · have hTm_hi : s2_Tmin h p ≤ hi := not_lt.mp hhi_sm
      by_cases hpar_skip : lo = hi ∧ (p - 1 - lo) % 2 ≠ 0
      · obtain ⟨hlo_eq_hi, hodd⟩ := hpar_skip
        obtain ⟨hT_lo, hT_hi, hT_par, hh1_hi⟩ :=
          s2_Tmin_par_skip_bounds hh2 hp4 (hlo_eq_hi ▸ hTm_hi) (by omega) hodd
        by_cases hk1c : v = 3 ∧ ∀ y ∈ Lc, y ≤ 2
        · obtain ⟨rfl, hle2⟩ := hk1c
          exact s3_k1_parity hh2 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card hw3
            hb_eq hc_eq hsb hsc hLb_pos hLb_le hLc_pos hle2 hLb_mid hLc_mid hnot_sp1
            hlo_eq_hi hT_lo hT_hi hT_par hh1_hi
        · by_cases hk1b : w = 3 ∧ ∀ x ∈ Lb, x ≤ 2
          · obtain ⟨rfl, hle2⟩ := hk1b
            exact h2_swap_bc (s3_k1_parity hh2 hp4 hpq hs1 hpqs ha_eq hc hb hc3 hb3 (by omega) hv3
              hc_eq hb_eq hsc hsb hLc_pos hLc_le hLb_pos hle2 hLc_mid hLb_mid
              (s2_swap_not_sp1 hnot_sp1)
              (by rw [add_comm, add_comm (gcMaxK Lc v (p + s))]; exact hlo_eq_hi)
              (by omega) (by omega) (by rw [add_comm]; exact hT_par) (by rw [add_comm]; exact hh1_hi))
          · exact s2_parity_opWB hh2 hp4 hpq hs1 hpqs ha_eq hb3 hc3 hbc_card hw3 hv3
              hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid
              hgb hgc hlo_eq_hi hT_lo hT_hi hT_par hh1_hi hk1b hk1c
      · obtain ⟨T, hTl, hTh, hTm, hTp, hT_par⟩ :=
          s2_exists_even_T hp4 hlo_le_hi (by omega) hTm_hi hTmin_le hTmin_par hpar_skip
        by_cases hT_eq_lo : T = lo
        · subst hT_eq_lo
          by_cases hlo_eq_hi : lo = hi
          · exact run_at lo hTm hTp hT_par le_rfl hTh
              (fun _ => by
                by_contra hnf
                have := (s2_left_fail_step hp4 (by omega) hs1 hpqs hw3 hv3 hb_sum hc_sum
                  hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnf).2.2.2
                omega)
              (fun _ => by
                by_contra hnf
                rw [hlo_eq_hi] at hnf
                have := (s2_right_fail_step hp4 (by omega) hs1 hpqs hw3 hv3 hb_sum hc_sum
                  hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnf).2.2.2
                omega)
          · by_cases hLok : p < maxSum Lb (gcMinK Lb w p) + (w - 1) ∨
                p < maxSum Lc (gcMinK Lc v p) + (v - 1) ∨
                gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ≤ lo
            · exact run_at lo hTm hTp hT_par le_rfl hTh (fun _ => hLok) (fun h => absurd h.symm hlo_eq_hi)
            · obtain ⟨htb, htc, hup, hl2_hi⟩ := s2_left_fail_step hp4 (by omega) hs1 hpqs hw3 hv3
                hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hLok
              by_cases hl2_p3 : lo + 2 ≤ p - 3
              · exact run_at (lo + 2) (by omega) hl2_p3 (by omega) (by omega) hl2_hi
                  (fun h => by omega)
                  (fun heq => by
                    by_contra hnf
                    rw [← heq] at hnf
                    have hdn := (s2_right_fail_step hp4 (by omega) hs1 hpqs hw3 hv3 hb_sum hc_sum
                      hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnf).2.2.1
                    exact s2_both_fail_absurd hp4 (by omega) hs1 hpqs hw3 hv3 hb_eq hc_eq
                      hb_sum hc_sum hb_ne hc_ne hsb hsc hLb_pos hLb_le hLc_pos hLc_le
                      hLb_mid hLc_mid hnot_sp1 heq.symm hup hdn)
              · exact s2_classify_tight_lo hh2 hd11 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card
                  hw3 hv3 hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le
                  hLb_mid hLc_mid hnot_sp1 (by omega) htb htc
        · by_cases hT_eq_hi : T = hi
          · subst hT_eq_hi
            by_cases hRok : minSum Lb (gcMaxK Lb w (p + s)) + 1 < p + s ∨
                minSum Lc (gcMaxK Lc v (p + s)) + 1 < p + s ∨
                hi ≤ gcMaxK Lb w (p + s - 1) + gcMaxK Lc v (p + s - 1)
            · exact run_at hi hTm hTp hT_par hTl le_rfl (fun h => absurd h.symm hT_eq_lo) (fun _ => hRok)
            · obtain ⟨htb, htc, hdn, hl2_hi⟩ := s2_right_fail_step hp4 (by omega) hs1 hpqs hw3 hv3
                hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hRok
              by_cases hTm2 : s2_Tmin h p + 2 ≤ hi
              · exact run_at (hi - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun heq => by
                    by_contra hnf
                    rw [← heq] at hnf
                    have hup := (s2_left_fail_step hp4 (by omega) hs1 hpqs hw3 hv3 hb_sum hc_sum
                      hsb hsc hLb_pos hLb_le hLc_pos hLc_le hLb_mid hLc_mid hnf).2.2.1
                    exact s2_both_fail_absurd hp4 (by omega) hs1 hpqs hw3 hv3 hb_eq hc_eq
                      hb_sum hc_sum hb_ne hc_ne hsb hsc hLb_pos hLb_le hLc_pos hLc_le
                      hLb_mid hLc_mid hnot_sp1 (by omega) hup hdn)
                  (fun h => by omega)
              · have hhi_Tm : hi = s2_Tmin h p := by omega
                unfold s2_Tmin at hhi_Tm
                have h2hp : 2 * h ≤ p := by
                  by_contra hlt
                  rw [if_neg hlt] at hhi_Tm
                  split_ifs at hhi_Tm <;> omega
                rw [if_pos h2hp] at hhi_Tm
                exact s2_classify_tight_hi hh2 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card
                  hw3 hv3 hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le
                  hLb_mid hLc_mid hnot_sp1 h2hp hhi_Tm htb htc
          · exact run_at T hTm hTp hT_par hTl hTh
              (fun h => absurd h.symm hT_eq_lo)
              (fun h => absurd h.symm hT_eq_hi)

private lemma solution_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro d h hh2 hd11 _hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a _hrb2 _hrc2
    hb_ge1 hc_ge1 hnot_1m_b hnot_1m_c hnot_sp1 _hal _hbl _hcl _hlcm
  obtain ⟨q, p, s, hp4, hpq, hs1, hqps, ha_eq0⟩ := h2_decomp_a ha ha3 hra2 h2a h3a
  have hpqs : p + q + s = d := by omega
  have ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
    rw [ha_eq0, Multiset.cons_swap]
  have hbc_card : b.card + c.card + 2 * h = p + q := by
    have hac : a.card = s + 2 := by rw [ha_eq]; simp
    omega
  obtain ⟨Lb, w, hsb, hw3, hb_eq, hLb_pos, hLb_le, hLb_extra⟩ := sh_decomp_max hb hb3 hb_ge1
  obtain ⟨hLb_mid, hgb⟩ := hLb_extra hnot_1m_b
  obtain ⟨Lc, v, hsc, hv3, hc_eq, hLc_pos, hLc_le, hLc_extra⟩ := sh_decomp_max hc hc3 hc_ge1
  obtain ⟨hLc_mid, hgc⟩ := hLc_extra hnot_1m_c
  have hb_sum : w + Lb.sum = d := by
    have := congrArg Multiset.sum hb_eq
    rw [hb.2.1] at this; simpa using this.symm
  have hc_sum : v + Lc.sum = d := by
    have := congrArg Multiset.sum hc_eq
    rw [hc.2.1] at this; simpa using this.symm
  exact s2_interval_dichotomy hh2 hd11 hp4 hpq hs1 hpqs ha_eq hb hc hb3 hc3 hbc_card
    hw3 hv3 hb_eq hc_eq hb_sum hc_sum hsb hsc hLb_pos hLb_le hLc_pos hLc_le
    hLb_mid hLc_mid hgb hgc hnot_sp1

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2.solution_main
