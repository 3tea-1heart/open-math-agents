import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Direct proof of H3.R1.H3 (Stratum 3: odd >= 2 and c2 >= 2 or M2.gcd = 1, all subcases)
-- Credit: @pokemonlover1234
--
-- Combines v = w, v < w with c2 >= 2, and 5 <= w with c2 = 1 into a single direct proof,
-- eliminating H3.R1.H3.R1.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def root_H1 : Prop :=
  ∀ (d p q s w : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → w ∈ C → (∀ y ∈ C, y ≤ w) →
    4 ≤ w →
    2 ≤ (((B.erase w) + (C.erase w)).filter Odd).card →
    ((w = 4 ∧ (2 ∈ B ∨ 2 ∈ C)) ∨ (5 ≤ w ∧ 2 ≤ ((B.erase w) + (C.erase w)).count 2)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    4 ≤ v → v < w →
    2 ≤ ((B.erase w) + (C.erase v)).count 2 →
    2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H3 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    4 ≤ v → v ≤ w → 5 ≤ w →
    ((B.erase w) + (C.erase v)).count 2 = 1 →
    2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card →
    (((B.erase w) + (C.erase v)).erase 2).gcd = 1 →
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

private lemma multiset_sum_mod2_eq_odd_card (M : Multiset ℕ) :
    M.sum % 2 = (M.filter Odd).card % 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.filter_cons]
    by_cases ha : Odd a
    · simp only [ha, ite_true, Multiset.card_add, Multiset.card_singleton]
      rcases ha with ⟨k, rfl⟩; omega
    · simp only [ha, ite_false, zero_add]
      have hev : a % 2 = 0 := by
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ho
        · omega
        · exact absurd ho ha
      omega

private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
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

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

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

private lemma maxSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ maxSum L k := by
  have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha := hl a (by simp)
      have ht := ih (fun x hx => hl x (by simp [hx]))
      omega
  have hdrop := haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
  rw [List.length_drop, show L.length - (L.length - k) = k by omega] at hdrop
  exact hdrop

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

private lemma list_split_take_drop (L : List ℕ) (k : ℕ) (hk : k ≤ L.length) :
    ((L.take k : List ℕ) : Multiset ℕ) + ((L.drop k : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) ∧
    ((L.take k : List ℕ) : Multiset ℕ).card = k ∧
    ((L.take k : List ℕ) : Multiset ℕ).sum = minSum L k := by
  refine ⟨by rw [Multiset.coe_add, List.take_append_drop], ?_, ?_⟩
  · simp [List.length_take, Nat.min_eq_left hk]
  · simp [minSum]

private lemma gcd_bound_of_no_div_pair {d w v r1 r2 : ℕ} {br cr : Multiset ℕ}
    (_hne : w ≠ v)
    (hr1 : r1 ∈ br + cr) (hr2 : r2 ∈ br + cr)
    (hge2 : ∀ x ∈ br + cr, 2 ≤ x)
    (hbsum : w + br.sum = d) (hcsum : v + cr.sum = d)
    (hnodiv : ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ br + cr) :
    ((Int.natAbs ((w : ℤ) - (v : ℤ))) ::ₘ (br + cr)).gcd * (br.card + cr.card) ≤ d - min w v := by
  set g := ((Int.natAbs ((w : ℤ) - (v : ℤ))) ::ₘ (br + cr)).gcd
  by_cases hg1 : g ≤ 1
  · have hsum2 := multiset_sum_ge_mul_card (s := br + cr) (m := 2) hge2
    rw [Multiset.card_add, Multiset.sum_add] at hsum2
    have hle1 : g * (br.card + cr.card) ≤ br.card + cr.card := by nlinarith only [hg1]
    have hmin_le : 2 * min w v ≤ w + v := by omega
    clear * - hsum2 hle1 hbsum hcsum hmin_le; omega
  · have hg2 : 2 ≤ g := by omega
    have hgr1 : g ∣ r1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hr1)
    have hgr2 : g ∣ r2 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hr2)
    have hg_not_mem : g ∉ br + cr := hnodiv g hg2 hgr1 hgr2
    have hge_2g : ∀ x ∈ br + cr, 2 * g ≤ x := fun x hx => by
      have hgx : g ∣ x := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hx)
      have hx2 : 2 ≤ x := hge2 x hx
      rcases hgx with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by intro hk; subst hk; omega
      have hk1 : k ≠ 1 := by intro hk; subst hk; rw [mul_one] at hx; exact hg_not_mem hx
      have hk2 : 2 ≤ k := by omega
      nlinarith only [hk2, hg2]
    have hsum_2g := multiset_sum_ge_mul_card (s := br + cr) (m := 2 * g) hge_2g
    rw [Multiset.card_add, Multiset.sum_add] at hsum_2g
    have hmul_eq : (br.card + cr.card) * (2 * g) = 2 * (g * (br.card + cr.card)) := by ring
    have hmin_le : 2 * min w v ≤ w + v := by omega
    clear * - hsum_2g hmul_eq hbsum hcsum hmin_le; omega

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

/-- Helper: `HasMultiTree d br cr` exists unconditionally whenever `br + cr` has a `no_div_pair (r1, r2)`
    and `∀ x ∈ br + cr, 2 ≤ x`. -/

private lemma hasMultiTree_of_no_div_pair {d r1 r2 : ℕ} {br cr : Multiset ℕ}
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hr1 : r1 ∈ br + cr) (hr2 : r2 ∈ br + cr)
    (hge2 : ∀ x ∈ br + cr, 2 ≤ x)
    (hbsum : br.sum = d) (hcsum : cr.sum = d)
    (hnodiv : ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ br + cr) :
    HasMultiTree d br cr := by
  apply universal_multiTree (br.card + cr.card)
  · rfl
  · exact hbr_ne
  · exact hcr_ne
  · intro x hx; have := hge2 x (Multiset.mem_add.mpr (Or.inl hx)); omega
  · intro y hy; have := hge2 y (Multiset.mem_add.mpr (Or.inr hy)); omega
  · exact hbsum
  · exact hcsum
  · set g := (br + cr).gcd
    by_cases hg1 : g ≤ 1
    · have hsum2 := multiset_sum_ge_mul_card (s := br + cr) (m := 2) hge2
      rw [Multiset.card_add, Multiset.sum_add, hbsum, hcsum] at hsum2
      have hsub : br.card + cr.card - 1 ≤ br.card + cr.card := Nat.sub_le _ _
      have hle1 : g * (br.card + cr.card - 1) ≤ br.card + cr.card - 1 := by nlinarith only [hg1]
      omega
    · have hg2 : 2 ≤ g := by omega
      have hnot : g ∉ br + cr := hnodiv g hg2 (Multiset.gcd_dvd hr1) (Multiset.gcd_dvd hr2)
      have h2g : ∀ x ∈ br + cr, 2 * g ≤ x := fun x hx => by
        rcases Multiset.gcd_dvd hx with ⟨k, rfl⟩
        have hx2 := hge2 _ hx
        have hk0 : k ≠ 0 := by intro hk; subst hk; omega
        have hk1 : k ≠ 1 := by intro hk; subst hk; rw [mul_one] at hx; exact hnot hx
        have hk2 : 2 ≤ k := by omega
        nlinarith only [hk2, hg2]
      have hsum2g := multiset_sum_ge_mul_card (s := br + cr) (m := 2 * g) h2g
      rw [Multiset.card_add, Multiset.sum_add, hbsum, hcsum] at hsum2g
      have hmul : (br.card + cr.card) * (2 * g) = 2 * (g * (br.card + cr.card)) := by ring
      have hsub : g * (br.card + cr.card - 1) ≤ g * (br.card + cr.card) :=
        Nat.mul_le_mul_left g (Nat.sub_le _ _)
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

private lemma singleton_star_edgeAt {d v1 : ℕ} {cr : Multiset ℕ}
    (hv1 : 1 ≤ v1) (_hcr_ne : cr ≠ 0) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1 := by
  have hne : (v1 ::ₘ cr) ≠ 0 := Multiset.cons_ne_zero
  have hpos : ∀ y ∈ v1 ::ₘ cr, 0 < y := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · exact hcr_pos y hy'
  have hst := multiTree_symm (star_multiTree hne hpos)
  have hsum' : (v1 ::ₘ cr).sum = d := by rw [Multiset.sum_cons]; exact hsum
  have hmt : HasMultiTree d {d} (v1 ::ₘ cr) := by
    rw [← hsum']; exact hst
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  have hv_mem : v1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨u, hzu⟩
  have hyu : oL y u = d := oL_eq_of_fullCycleType_singleton hfy u
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma max_sum_eq_sub_min {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d) :
    d - min w1 v1 = max br.sum cr.sum := by
  omega

private lemma card_le_sub_min_of_ge2 {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d) :
    br.card + cr.card ≤ d - min w1 v1 := by
  have h1 : br.card * 2 ≤ br.sum := multiset_sum_ge_mul_card hbr2
  have h2 : cr.card * 2 ≤ cr.sum := multiset_sum_ge_mul_card hcr2
  clear * - h1 h2 hbsum hcsum; omega

private lemma hasMultiTreeEdgeAt_of_diff_one {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hdiff : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  have hne : w1 ≠ v1 := by clear * - hdiff; omega
  have hg1 : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd = 1 := by
    rw [hdiff]; exact multiset_gcd_eq_one_of_mem_one (Multiset.mem_cons_self _ _)
  have hcard := card_le_sub_min_of_ge2 hbr2 hcr2 hbsum hcsum
  refine hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne
    (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega)
    hbsum hcsum ?_
  rw [hg1, one_mul]; exact hcard

private lemma hasMultiTreeEdgeAt_of_no_div_pair {d w1 v1 r1 r2 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hr1 : r1 ∈ br + cr) (hr2 : r2 ∈ br + cr)
    (hnodiv : ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ br + cr) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  have hge2 : ∀ x ∈ br + cr, 2 ≤ x := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact hbr2 x h
    · exact hcr2 x h
  exact hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne
    (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega)
    hbsum hcsum (gcd_bound_of_no_div_pair hne hr1 hr2 hge2 hbsum hcsum hnodiv)

private lemma hasMultiTreeEdgeAt_of_coprime {d w1 v1 a b : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (ha : a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr))
    (hb : b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr))
    (hcop : Nat.Coprime a b) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  have hda : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ∣ a := Multiset.gcd_dvd ha
  have hdb : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ∣ b := Multiset.gcd_dvd hb
  have hg1 : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd = 1 :=
    Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hda hdb)
  refine hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne
    (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega)
    hbsum hcsum ?_
  rw [hg1, one_mul]
  exact card_le_sub_min_of_ge2 hbr2 hcr2 hbsum hcsum

private lemma hasMultiTreeEdgeAt_of_mem_r_ge {d w1 v1 r : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1) (hr_pos : 0 < r)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hr : r ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr))
    (hbound : r * (br.card + cr.card) ≤ max br.sum cr.sum) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  have hg_le : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ≤ r :=
    dvd_le_of_pos hr_pos (Multiset.gcd_dvd hr)
  refine hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne
    (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega)
    hbsum hcsum ?_
  rw [max_sum_eq_sub_min hbsum hcsum]
  exact le_trans (Nat.mul_le_mul_right _ hg_le) hbound

private lemma edgeAt_of_tie_two {d r1 r2 : ℕ} {br cr : Multiset ℕ}
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : 3 + br.sum = d) (hcsum : 3 + cr.sum = d)
    (h2 : 2 ∈ br + cr)
    (hr1 : r1 ∈ br + cr) (hr2 : r2 ∈ br + cr)
    (hnodiv : ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ br + cr) :
    HasMultiTreeEdgeAt d (3 ::ₘ br) (3 ::ₘ cr) 3 3 := by
  have hge2 : ∀ x ∈ br + cr, 2 ≤ x := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact hbr2 x h
    · exact hcr2 x h
  have hsum_eq : br.sum = cr.sum := by clear * - hbsum hcsum; omega
  have hd_pos : 1 ≤ br.sum := by
    rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨x, hx⟩
    have hx2 := hbr2 x hx
    have hxle := Multiset.le_sum_of_mem hx
    clear * - hx2 hxle; omega
  have hmt : HasMultiTree br.sum br cr :=
    hasMultiTree_of_no_div_pair hbr_ne hcr_ne hr1 hr2 hge2 rfl hsum_eq.symm hnodiv
  have hcast : br.sum + 2 + 1 = d := by clear * - hbsum; omega
  have ht2 : 1 ≤ (2 : ℕ) := by decide
  rcases Multiset.mem_add.mp h2 with h2b | h2c
  · exact edgeAt_cast hcast (multiTree_edge_tt_star_left ht2 hd_pos h2b hmt)
  · exact edgeAt_cast hcast (multiTree_edge_tt_star_right ht2 hd_pos h2c hmt)

private lemma glue_2edge_driver {d p q s wg vg w1 w2 v1 v2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d)
    (hB_eq : B = wg ::ₘ (B1 + B2)) (hC_eq : C = vg ::ₘ (C1 + C2))
    (hw_eq : w1 + w2 = wg) (hv_eq : v1 + v2 = vg)
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hB_sum : B.sum = d)
    (hbal1 : w1 + B1.sum = v1 + C1.sum)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hB2_ge2 : ∀ x ∈ B2, 2 ≤ x) (hC2_ge2 : ∀ y ∈ C2, 2 ≤ y)
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2)
    (ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1)
    (ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd12 : (w1 + B1.sum) + (w2 + B2.sum) = d := by
    have hBs : wg + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    clear * - hBs hw_eq; omega
  have hp_le : p ≤ w1 + B1.sum := by
    have h1 := multiset_sum_ge_mul_card hB1_ge2
    have h2 := multiset_sum_ge_mul_card hC1_ge2
    clear * - h1 h2 hcard1 hbal1 hw1 hv1; omega
  have hq_le : q ≤ w2 + B2.sum := by
    have h1 := multiset_sum_ge_mul_card hB2_ge2
    have h2 := multiset_sum_ge_mul_card hC2_ge2
    have hbal2 : w2 + B2.sum = v2 + C2.sum := by
      -- Extract from ht2: fullCycleType y = w2 :: B2, z = v2 :: C2!
      rcases ht2 with ⟨_, y2, z2, _, _, _, _, hy2, hz2, _, _⟩
      have hsy := fullCycleType_sum y2
      have hsz := fullCycleType_sum z2
      rw [hy2, Multiset.sum_cons] at hsy
      rw [hz2, Multiset.sum_cons] at hsz
      clear * - hsy hsz; omega
    clear * - h1 h2 hcard2 hbal2 hw2 hv2; omega
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast hd12 ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hcard1, hcard2]
    have hs_eq : (w1 + B1.sum - p) + (w2 + B2.sum - q) = s := by
      clear * - hd12 hd_eq hp_le hq_le; omega
    rw [Multiset.cons_add, Multiset.add_cons, ← Multiset.replicate_add, hs_eq]
  · rw [hfy, hw_eq, ← hB_eq]
  · rw [hfz, hv_eq, ← hC_eq]

private lemma ivt_2sided (Lb Lc : List ℕ)
    (hLb : Lb.Pairwise (· ≤ ·)) (hLc : Lc.Pairwise (· ≤ ·))
    {Gb Gc k jc : ℕ} (hGb : maxGapOk Gb Lb) (hGc : maxGapOk Gc Lc)
    (hk : k ≤ Lb.length) (hjc : jc ≤ Lc.length)
    {A B : ℤ} (hAB : A ≤ B)
    (hU : A ≤ (maxSum Lc jc : ℤ) - (minSum Lb k : ℤ))
    (hL : (minSum Lc jc : ℤ) - (maxSum Lb k : ℤ) ≤ B)
    (hGb_le : (Gb : ℤ) ≤ B - A + 1) (hGc_le : (Gc : ℤ) ≤ B - A + 1) :
    ∃ (B1 B2 C1 C2 : Multiset ℕ),
      B1 + B2 = (Lb : Multiset ℕ) ∧ C1 + C2 = (Lc : Multiset ℕ) ∧
      B1.card = k ∧ C1.card = jc ∧
      A ≤ (C1.sum : ℤ) - (B1.sum : ℤ) ∧ (C1.sum : ℤ) - (B1.sum : ℤ) ≤ B := by
  by_cases h1 : (minSum Lc jc : ℤ) - (minSum Lb k : ℤ) ≤ B
  · by_cases h1a : A ≤ (minSum Lc jc : ℤ) - (minSum Lb k : ℤ)
    · have hsb := list_split_take_drop Lb k hk
      have hsc := list_split_take_drop Lc jc hjc
      refine ⟨(Lb.take k : List ℕ), (Lb.drop k : List ℕ),
              (Lc.take jc : List ℕ), (Lc.drop jc : List ℕ),
              hsb.1, hsc.1, hsb.2.1, hsc.2.1, ?_, ?_⟩
      · rw [hsb.2.2, hsc.2.2]; exact h1a
      · rw [hsb.2.2, hsc.2.2]; exact h1
    · have hA_pos : 0 ≤ (minSum Lb k : ℤ) + A := by clear * - h1a; omega
      have hB_pos : 0 ≤ (minSum Lb k : ℤ) + B := by clear * - h1a hAB; omega
      set A' : ℕ := ((minSum Lb k : ℤ) + A).toNat
      set B' : ℕ := ((minSum Lb k : ℤ) + B).toNat
      have hA'_eq : (A' : ℤ) = (minSum Lb k : ℤ) + A := Int.toNat_of_nonneg hA_pos
      have hB'_eq : (B' : ℤ) = (minSum Lb k : ℤ) + B := Int.toNat_of_nonneg hB_pos
      have hAB' : A' ≤ B' := by clear * - hA'_eq hB'_eq hAB; omega
      have hmin' : minSum Lc jc ≤ B' := by clear * - hB'_eq h1; omega
      have hmax' : A' ≤ maxSum Lc jc := by clear * - hA'_eq hU; omega
      have hstep' : A' ≤ minSum Lc jc ∨ maxSum Lc jc ≤ B' ∨ Gc ≤ B' - A' + 1 := by
        right; right; clear * - hA'_eq hB'_eq hGc_le hAB; omega
      rcases discrete_ivt_sorted hLc hGc hjc hAB' hmin' hmax' hstep' with
        ⟨C1, C2, hCeq, hCcard, hCA, hCB⟩
      have hsb := list_split_take_drop Lb k hk
      refine ⟨(Lb.take k : List ℕ), (Lb.drop k : List ℕ), C1, C2,
              hsb.1, hCeq.symm, hsb.2.1, hCcard, ?_, ?_⟩
      · rw [hsb.2.2]; clear * - hA'_eq hCA; omega
      · rw [hsb.2.2]; clear * - hB'_eq hCB; omega
  · have hA_pos : 0 ≤ (minSum Lc jc : ℤ) - B := by clear * - h1; omega
    have hB_pos : 0 ≤ (minSum Lc jc : ℤ) - A := by clear * - h1 hAB; omega
    set A' : ℕ := ((minSum Lc jc : ℤ) - B).toNat
    set B' : ℕ := ((minSum Lc jc : ℤ) - A).toNat
    have hA'_eq : (A' : ℤ) = (minSum Lc jc : ℤ) - B := Int.toNat_of_nonneg hA_pos
    have hB'_eq : (B' : ℤ) = (minSum Lc jc : ℤ) - A := Int.toNat_of_nonneg hB_pos
    have hAB' : A' ≤ B' := by clear * - hA'_eq hB'_eq hAB; omega
    have hmin' : minSum Lb k ≤ B' := by clear * - hB'_eq h1 hAB; omega
    have hmax' : A' ≤ maxSum Lb k := by clear * - hA'_eq hL; omega
    have hstep' : A' ≤ minSum Lb k ∨ maxSum Lb k ≤ B' ∨ Gb ≤ B' - A' + 1 := by
      right; right; clear * - hA'_eq hB'_eq hGb_le hAB; omega
    rcases discrete_ivt_sorted hLb hGb hk hAB' hmin' hmax' hstep' with
      ⟨B1, B2, hBeq, hBcard, hBA, hBB⟩
    have hsc := list_split_take_drop Lc jc hjc
    refine ⟨B1, B2, (Lc.take jc : List ℕ), (Lc.drop jc : List ℕ),
            hBeq.symm, hsc.1, hBcard, hsc.2.1, ?_, ?_⟩
    · rw [hsc.2.2]; clear * - hB'_eq hBB; omega
    · rw [hsc.2.2]; clear * - hA'_eq hBA; omega

private lemma maxGapOk_of_bounds {L : List ℕ} {lo hi : ℕ}
    (hlo : ∀ x ∈ L, lo ≤ x) (hhi : ∀ x ∈ L, x ≤ hi) :
    maxGapOk (hi - lo) L := by
  intro i hi_lt
  have h1 : lo ≤ L[i]'(by omega) := hlo _ (List.getElem_mem _)
  have h2 : L[i + 1]'hi_lt ≤ hi := hhi _ (List.getElem_mem _)
  clear * - h1 h2; omega

private lemma c4_of_sum_eq {y0 y1 z0 z1 : ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum : y0 + y1 = z0 + z1) :
    ∃ (x y z : Perm (Fin (y0 + y1))) (uE uO : Fin 2 → Fin (y0 + y1)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate (y0 + y1 - 4) 1 ∧
      fullCycleType y = y0 ::ₘ {y1} ∧
      fullCycleType z = z0 ::ₘ {z1} ∧
      oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
      oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
      ¬ y.SameCycle (uE 0) (uE 1) ∧
      oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
      oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
      ¬ z.SameCycle (uE 0) (uE 1) ∧
      (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) := by
  by_cases hle : y0 ≤ z0
  · let eE : Fin 2 → ℕ := ![y0 - 1, z1 - 1]
    let eO : Fin 2 → ℕ := ![z0 - y0 + 1, 1]
    have heE : ∀ i : Fin 2, 1 ≤ eE i := by intro i; fin_cases i <;> dsimp [eE] <;> omega
    have heO : ∀ i : Fin 2, 1 ≤ eO i := by intro i; fin_cases i <;> dsimp [eO] <;> omega
    rcases cycle_2k_of_edges 2 le_rfl eE eO heE heO with
      ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    have hD : (∑ i : Fin 2, (eE i + eO i)) = y0 + y1 := by
      simp [Fin.sum_univ_two, eE, eO]; clear * - hy0 hy1 hz0 hz1 hsum hle; omega
    have hfy' : fullCycleType y = y0 ::ₘ {y1} := by
      rw [hfy]; simp [List.ofFn_succ, eE, eO]
      have h1 : y0 - 1 + 1 = y0 := by clear * - hy0; omega
      have h2 : z1 - 1 + (z0 - y0 + 1) = y1 := by clear * - hy0 hy1 hz0 hz1 hsum hle; omega
      rw [h1, h2]; rfl
    have hfz' : fullCycleType z = z0 ::ₘ {z1} := by
      rw [hfz]; simp [List.ofFn_succ, eE, eO]
      have h1 : y0 - 1 + (z0 - y0 + 1) = z0 := by clear * - hy0 hz0 hle; omega
      have h2 : z1 - 1 + 1 = z1 := by clear * - hz1; omega
      rw [h1, h2]; rfl
    have hyE0 : oL y (uE 0) = y0 := by have := (hy 0).1; dsimp [eE, eO] at this; clear * - this hy0; omega
    have hyO1 : oL y (uO 1) = y0 := by have := (hy 0).2.1; dsimp [eE, eO] at this; clear * - this hy0; omega
    have hysc0 : y.SameCycle (uE 0) (uO 1) := (hy 0).2.2
    have hyE1 : oL y (uE 1) = y1 := by have := (hy 1).1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hyO0 : oL y (uO 0) = y1 := by have := (hy 1).2.1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hysc1 : y.SameCycle (uE 1) (uO 0) := (hy 1).2.2
    have hzE0 : oL z (uE 0) = z0 := by have := (hz 0).1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hzO0 : oL z (uO 0) = z0 := by have := (hz 0).2.1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hzsc0 : z.SameCycle (uE 0) (uO 0) := (hz 0).2.2
    have hzE1 : oL z (uE 1) = z1 := by have := (hz 1).1; dsimp [eE, eO] at this; clear * - this hz1; omega
    have hzO1 : oL z (uO 1) = z1 := by have := (hz 1).2.1; dsimp [eE, eO] at this; clear * - this hz1; omega
    have hzsc1 : z.SameCycle (uE 1) (uO 1) := (hz 1).2.2
    have hfx' : fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 := by
      simpa using hfx
    have hyd01 : ¬ y.SameCycle (uE 0) (uE 1) := hyd 0 1 (by decide)
    have hzd01 : ¬ z.SameCycle (uE 0) (uE 1) := hzd 0 1 (by decide)
    have hxO01 : x.SameCycle (y (uO 0)) (y (uO 1)) := (hxsc 0 1).1
    have hxE01 : x.SameCycle (y (uE 0)) (y (uE 1)) := (hxsc 0 1).2
    have hpack :
        ∃ (x y z : Perm (Fin (∑ i : Fin 2, (eE i + eO i)))) (uE uO : Fin 2 → Fin (∑ i : Fin 2, (eE i + eO i))),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 ∧
          fullCycleType y = y0 ::ₘ {y1} ∧ fullCycleType z = z0 ::ₘ {z1} ∧
          oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
          oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
          ¬ y.SameCycle (uE 0) (uE 1) ∧
          oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
          oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
          ¬ z.SameCycle (uE 0) (uE 1) ∧
          (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
            ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
          x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) :=
      ⟨x, y, z, uE, uO, hxyz, htr, hfx', hfy', hfz',
        hyE0, hyO1, hysc0, hyE1, hyO0, hysc1, hyd01,
        hzE0, hzO0, hzsc0, hzE1, hzO1, hzsc1, hzd01, hx, hxO01, hxE01⟩
    rwa [hD] at hpack
  · let eE : Fin 2 → ℕ := ![z0 - 1, y1 - 1]
    let eO : Fin 2 → ℕ := ![1, y0 - z0 + 1]
    have heE : ∀ i : Fin 2, 1 ≤ eE i := by intro i; fin_cases i <;> dsimp [eE] <;> omega
    have heO : ∀ i : Fin 2, 1 ≤ eO i := by intro i; fin_cases i <;> dsimp [eO] <;> omega
    rcases cycle_2k_of_edges 2 le_rfl eE eO heE heO with
      ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    have hD : (∑ i : Fin 2, (eE i + eO i)) = y0 + y1 := by
      simp [Fin.sum_univ_two, eE, eO]; clear * - hy0 hy1 hz0 hz1 hsum hle; omega
    have hfy' : fullCycleType y = y0 ::ₘ {y1} := by
      rw [hfy]; simp [List.ofFn_succ, eE, eO]
      have h1 : z0 - 1 + (y0 - z0 + 1) = y0 := by clear * - hy0 hz0 hle; omega
      have h2 : y1 - 1 + 1 = y1 := by clear * - hy1; omega
      rw [h1, h2]; rfl
    have hfz' : fullCycleType z = z0 ::ₘ {z1} := by
      rw [hfz]; simp [List.ofFn_succ, eE, eO]
      have h1 : z0 - 1 + 1 = z0 := by clear * - hz0; omega
      have h2 : y1 - 1 + (y0 - z0 + 1) = z1 := by clear * - hy0 hy1 hz0 hz1 hsum hle; omega
      rw [h1, h2]; rfl
    have hyE0 : oL y (uE 0) = y0 := by have := (hy 0).1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hyO1 : oL y (uO 1) = y0 := by have := (hy 0).2.1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hysc0 : y.SameCycle (uE 0) (uO 1) := (hy 0).2.2
    have hyE1 : oL y (uE 1) = y1 := by have := (hy 1).1; dsimp [eE, eO] at this; clear * - this hy1; omega
    have hyO0 : oL y (uO 0) = y1 := by have := (hy 1).2.1; dsimp [eE, eO] at this; clear * - this hy1; omega
    have hysc1 : y.SameCycle (uE 1) (uO 0) := (hy 1).2.2
    have hzE0 : oL z (uE 0) = z0 := by have := (hz 0).1; dsimp [eE, eO] at this; clear * - this hz0; omega
    have hzO0 : oL z (uO 0) = z0 := by have := (hz 0).2.1; dsimp [eE, eO] at this; clear * - this hz0; omega
    have hzsc0 : z.SameCycle (uE 0) (uO 0) := (hz 0).2.2
    have hzE1 : oL z (uE 1) = z1 := by have := (hz 1).1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hzO1 : oL z (uO 1) = z1 := by have := (hz 1).2.1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hzsc1 : z.SameCycle (uE 1) (uO 1) := (hz 1).2.2
    have hfx' : fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 := by
      simpa using hfx
    have hyd01 : ¬ y.SameCycle (uE 0) (uE 1) := hyd 0 1 (by decide)
    have hzd01 : ¬ z.SameCycle (uE 0) (uE 1) := hzd 0 1 (by decide)
    have hxO01 : x.SameCycle (y (uO 0)) (y (uO 1)) := (hxsc 0 1).1
    have hxE01 : x.SameCycle (y (uE 0)) (y (uE 1)) := (hxsc 0 1).2
    have hpack :
        ∃ (x y z : Perm (Fin (∑ i : Fin 2, (eE i + eO i)))) (uE uO : Fin 2 → Fin (∑ i : Fin 2, (eE i + eO i))),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 ∧
          fullCycleType y = y0 ::ₘ {y1} ∧ fullCycleType z = z0 ::ₘ {z1} ∧
          oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
          oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
          ¬ y.SameCycle (uE 0) (uE 1) ∧
          oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
          oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
          ¬ z.SameCycle (uE 0) (uE 1) ∧
          (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
            ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
          x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) :=
      ⟨x, y, z, uE, uO, hxyz, htr, hfx', hfy', hfz',
        hyE0, hyO1, hysc0, hyE1, hyO0, hysc1, hyd01,
        hzE0, hzO0, hzsc0, hzE1, hzO1, hzsc1, hzd01, hx, hxO01, hxE01⟩
    rwa [hD] at hpack

private lemma glue_c4_two_y {d p q s y0 y1 z0 z1 w1 w2 d1 d2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum0 : y0 + y1 = z0 + z1)
    (hd_eq : p + q + s = d) (hd12 : y0 + y1 + d1 + d2 = d)
    (hB_eq : B = (y0 + w1) ::ₘ (y1 + w2) ::ₘ (B1 + B2))
    (hC_eq : C = z0 ::ₘ z1 ::ₘ (C1 + C2))
    (hcard1 : 2 + (B1.card + C1.card) = p) (hcard2 : 2 + (B2.card + C2.card) = q)
    (h1_le : B1.card + C1.card ≤ d1) (h2_le : B2.card + C2.card ≤ d2)
    (ht1 : HasMultiTree d1 (w1 ::ₘ B1) C1)
    (ht2 : HasMultiTree d2 (w2 ::ₘ B2) C2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases c4_of_sum_eq hy0 hy1 hz0 hz1 hsum0 with
    ⟨x0, y0p, z0p, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0,
     _, hyO1, hysc0, hyE1, _, _, hy_disj, _, _, _, _, _, _, _, hx0, _, _⟩
  rcases glue_multiTree_at_y_track x0 y0p z0p (uO 1) hxyz0 htr0 hfx0 hfy0 hfz0
    hyO1 (hx0 1).1 ht1 with
    ⟨x1, y1p, z1p, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, hy_other, _, hx_other, _, _, _, _⟩
  have hE1_y : oL y1p (finSumFinEquiv (Sum.inl (uE 1))) = y1 := by
    have hnot : ¬ y0p.SameCycle (uO 1) (uE 1) := fun hsc => hy_disj (hysc0.trans hsc)
    exact (hy_other (uE 1) hnot).trans hyE1
  have hE1_x : oL x1 (y1p (finSumFinEquiv (Sum.inl (uE 1)))) = 2 :=
    (hx_other (uE 1) (hx0 1).2.2).1.trans (hx0 1).2.1
  have hfx1' : fullCycleType x1 = p ::ₘ 2 ::ₘ Multiset.replicate ((y0 + y1 - 4) + (d1 - (B1.card + C1.card))) 1 := by
    rw [hfx1, hcard1, Multiset.cons_swap]
  have hfy1' : fullCycleType y1p = y1 ::ₘ (y0 + w1) ::ₘ B1 := by
    rw [hfy1, Multiset.singleton_add, Multiset.cons_swap]
  rcases glue_multiTree_at_y_track x1 y1p z1p (finSumFinEquiv (Sum.inl (uE 1)))
    hxyz1 htr1 hfx1' hfy1' hfz1 hE1_y hE1_x ht2 with
    ⟨x2, y2p, z2p, hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, _, _, _, _, _⟩
  refine realizable_cast hd12 ⟨x2, y2p, z2p, ?_, ?_, ?_, hxyz2, htr2⟩
  · rw [hfx2, hcard2]
    have hs_eq : (y0 + y1 - 4) + (d1 - (B1.card + C1.card)) + (d2 - (B2.card + C2.card)) = s := by
      clear * - hy0 hy1 hd_eq hd12 hcard1 hcard2 h1_le h2_le; omega
    rw [hs_eq]
  · rw [hfy2, hB_eq, Multiset.cons_add, Multiset.cons_swap]
  · rw [hfz2, hC_eq]; simp only [Multiset.cons_add, Multiset.singleton_add]

private lemma glue_c4_yz {d p q s y0 y1 z0 z1 w1 v2 d1 d2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum0 : y0 + y1 = z0 + z1)
    (hd_eq : p + q + s = d) (hd12 : y0 + y1 + d1 + d2 = d)
    (hB_eq : B = (y0 + w1) ::ₘ y1 ::ₘ (B1 + B2))
    (hC_eq : C = (z0 + v2) ::ₘ z1 ::ₘ (C1 + C2))
    (hcard1 : 2 + (B1.card + C1.card) = p) (hcard2 : 2 + (B2.card + C2.card) = q)
    (h1_le : B1.card + C1.card ≤ d1) (h2_le : B2.card + C2.card ≤ d2)
    (ht1 : HasMultiTree d1 (w1 ::ₘ B1) C1)
    (ht2 : HasMultiTree d2 B2 (v2 ::ₘ C2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases c4_of_sum_eq hy0 hy1 hz0 hz1 hsum0 with
    ⟨x0, y0p, z0p, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0,
     _, hyO1, _, _, _, _, _, hzE0, _, _, _, _, _, _, hx0, _, hxEsc⟩
  rcases glue_multiTree_at_y_track x0 y0p z0p (uO 1) hxyz0 htr0 hfx0 hfy0 hfz0
    hyO1 (hx0 1).1 ht1 with
    ⟨x1, y1p, z1p, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, _, hx_other, _, _, hz_eq, _⟩
  have hE0_z : oL z1p (finSumFinEquiv (Sum.inl (uE 0))) = z0 :=
    (hz_eq (uE 0)).trans hzE0
  have hE0_x : oL x1 (y1p (finSumFinEquiv (Sum.inl (uE 0)))) = 2 := by
    have hnot : ¬ x0.SameCycle (y0p (uO 1)) (y0p (uE 0)) := fun hsc =>
      (hx0 1).2.2 (hsc.trans hxEsc)
    exact (hx_other (uE 0) hnot).1.trans (hx0 0).2.1
  have hfx1' : fullCycleType x1 = p ::ₘ 2 ::ₘ Multiset.replicate ((y0 + y1 - 4) + (d1 - (B1.card + C1.card))) 1 := by
    rw [hfx1, hcard1, Multiset.cons_swap]
  have hfz1' : fullCycleType z1p = z0 ::ₘ (z1 ::ₘ C1) := by
    rw [hfz1]; simp only [Multiset.cons_add, Multiset.singleton_add]
  rcases glue_multiTree_at_z_track x1 y1p z1p (finSumFinEquiv (Sum.inl (uE 0)))
    hxyz1 htr1 hfx1' hfy1 hfz1' hE0_z hE0_x ht2 with
    ⟨x2, y2p, z2p, hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, _, _, _, _, _⟩
  refine realizable_cast hd12 ⟨x2, y2p, z2p, ?_, ?_, ?_, hxyz2, htr2⟩
  · rw [hfx2, hcard2]
    have hs_eq : (y0 + y1 - 4) + (d1 - (B1.card + C1.card)) + (d2 - (B2.card + C2.card)) = s := by
      clear * - hy0 hy1 hd_eq hd12 hcard1 hcard2 h1_le h2_le; omega
    rw [hs_eq]
  · rw [hfy2, hB_eq]; simp only [Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz2, hC_eq]; simp only [Multiset.cons_add]

private lemma coprime_two_of_odd {u : ℕ} (hu : Odd u) : Nat.Coprime 2 u := by
  rcases hu with ⟨k, rfl⟩
  rw [Nat.Coprime, show 2 * k + 1 = 1 + k * 2 by ring, Nat.gcd_add_mul_right_right]
  decide

private lemma coprime_to_no_div_pair {a b : ℕ} {S : Multiset ℕ} (hcop : Nat.Coprime a b) :
    ∀ g : ℕ, 2 ≤ g → g ∣ a → g ∣ b → g ∉ S := by
  intro g hg ha hb _
  have hd : g ∣ 1 := hcop ▸ Nat.dvd_gcd ha hb
  have hle : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hd
  clear * - hg hle; omega

private lemma edgeAt_of_safe_or_empty {d1 w1 v1 : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1)
    (hsafe :
      (w1 ≠ v1 ∧ ∃ r1 r2, r1 ∈ B1 + C1 ∧ r2 ∈ B1 + C1 ∧
        ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B1 + C1) ∨
      (w1 = 3 ∧ v1 = 3 ∧ 2 ∈ B1 + C1 ∧ ∃ r1 r2, r1 ∈ B1 + C1 ∧ r2 ∈ B1 + C1 ∧
        ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B1 + C1)) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  by_cases hB0 : B1 = 0
  · subst hB0
    have hC_ne : C1 ≠ 0 := by intro hC0; subst hC0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · by_cases hC0 : C1 = 0
    · subst hC0
      have hv_eq : v1 = d1 := by simpa using hCsum
      subst hv_eq
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
    · rcases hsafe with ⟨hne, r1, r2, hr1, hr2, hnd⟩ | ⟨rfl, rfl, h2, r1, r2, hr1, hr2, hnd⟩
      · exact hasMultiTreeEdgeAt_of_no_div_pair hw1 hv1 hne hB0 hC0 hB1_ge2 hC1_ge2
          hBsum hCsum hr1 hr2 hnd
      · exact edgeAt_of_tie_two hB0 hC0 hB1_ge2 hC1_ge2 hBsum hCsum h2 hr1 hr2 hnd

private lemma edgeAt_of_coprime_or_empty {d1 w1 v1 a b : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1)
    (ha : a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1))
    (hb : b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1))
    (hcop : Nat.Coprime a b) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  by_cases hB0 : B1 = 0
  · subst hB0
    have hC_ne : C1 ≠ 0 := by intro hC0; subst hC0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · by_cases hC0 : C1 = 0
    · subst hC0
      have hv_eq : v1 = d1 := by simpa using hCsum
      subst hv_eq
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
    · exact hasMultiTreeEdgeAt_of_coprime hw1 hv1 hne hB0 hC0 hB1_ge2 hC1_ge2
        hBsum hCsum ha hb hcop

private lemma edgeAt_of_diff_one_or_empty {d1 w1 v1 : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hdiff : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 1)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  by_cases hB0 : B1 = 0
  · subst hB0
    have hC_ne : C1 ≠ 0 := by intro hC0; subst hC0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · by_cases hC0 : C1 = 0
    · subst hC0
      have hv_eq : v1 = d1 := by simpa using hCsum
      subst hv_eq
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
    · exact hasMultiTreeEdgeAt_of_diff_one hw1 hv1 hdiff hB0 hC0 hB1_ge2 hC1_ge2 hBsum hCsum

private lemma edgeAt_of_mem_r_ge_or_empty {d1 w1 v1 r : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1) (hr_pos : 0 < r)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1)
    (hr : r ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1))
    (hbound : r * (B1.card + C1.card) ≤ max B1.sum C1.sum) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  by_cases hB0 : B1 = 0
  · subst hB0
    have hC_ne : C1 ≠ 0 := by intro hC0; subst hC0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · by_cases hC0 : C1 = 0
    · subst hC0
      have hv_eq : v1 = d1 := by simpa using hCsum
      subst hv_eq
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
    · exact hasMultiTreeEdgeAt_of_mem_r_ge hw1 hv1 hne hr_pos hB0 hC0 hB1_ge2 hC1_ge2
        hBsum hCsum hr hbound

private lemma choose_w1_v1_ne {wg vg : ℕ} {Δ : ℤ}
    (hwg : 2 ≤ wg) (hvg : 2 ≤ vg)
    (hlo : 2 - (vg : ℤ) ≤ Δ) (hhi : Δ ≤ (wg : ℤ) - 2)
    (hne0 : Δ ≠ 0) (hne_wv : Δ ≠ (wg : ℤ) - (vg : ℤ)) :
    ∃ w1 w2 v1 v2 : ℕ,
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      w1 + w2 = wg ∧ v1 + v2 = vg ∧
      (w1 : ℤ) - (v1 : ℤ) = Δ ∧ w1 ≠ v1 ∧ w2 ≠ v2 := by
  by_cases hpos : 0 ≤ Δ
  · refine ⟨1 + Δ.toNat, wg - (1 + Δ.toNat), 1, vg - 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨1, wg - 1, 1 + (-Δ).toNat, vg - (1 + (-Δ).toNat), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma m1_split_dispatch {d p q s wg vg : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwg : 4 ≤ wg) (hvg : 2 ≤ vg) (_hvw : vg ≤ wg)
    (hB_eq : B = wg ::ₘ (B1 + B2)) (hC_eq : C = vg ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hlo : 2 - (vg : ℤ) ≤ (C1.sum : ℤ) - (B1.sum : ℤ))
    (hhi : (C1.sum : ℤ) - (B1.sum : ℤ) ≤ (wg : ℤ) - 2)
    (hsafe1 : ∃ r1 r2, r1 ∈ B1 + C1 ∧ r2 ∈ B1 + C1 ∧
      ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B1 + C1)
    (hsafe2 : ∃ r1 r2, r1 ∈ B2 + C2 ∧ r2 ∈ B2 + C2 ∧
      ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B2 + C2)
    (htie1 : (C1.sum : ℤ) - (B1.sum : ℤ) ≠ 0 ∨ (4 ≤ vg ∧ vg < wg ∧ 2 ∈ B1 + C1))
    (htie2 : (C1.sum : ℤ) - (B1.sum : ℤ) ≠ (wg : ℤ) - (vg : ℤ) ∨ (4 ≤ vg ∧ vg < wg ∧ 2 ∈ B2 + C2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : wg + (B1.sum + B2.sum) = vg + (C1.sum + C2.sum) := by
    have h1 : wg + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : vg + (C1.sum + C2.sum) = d := by
      simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  by_cases h0 : (C1.sum : ℤ) - (B1.sum : ℤ) = 0
  · rcases htie1 with hne0 | ⟨hvg4, hlt, h2_1⟩
    · exact absurd h0 hne0
    · have hw1 : 1 ≤ (3 : ℕ) := by decide
      have hv1 : 1 ≤ (3 : ℕ) := by decide
      have hw2 : 1 ≤ wg - 3 := by clear * - hvg4 hlt; omega
      have hv2 : 1 ≤ vg - 3 := by clear * - hvg4; omega
      have hbal1 : 3 + B1.sum = 3 + C1.sum := by clear * - h0; omega
      have hbal2 : (wg - 3) + B2.sum = (vg - 3) + C2.sum := by clear * - hsum_rel h0 hvg4 hlt; omega
      have hne2 : wg - 3 ≠ vg - 3 := by clear * - hvg4 hlt; omega
      have ht1 := edgeAt_of_safe_or_empty hw1 hv1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
        (Or.inr ⟨rfl, rfl, h2_1, hsafe1⟩)
      have ht2 := edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
        (Or.inl ⟨hne2, hsafe2⟩)
      exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hvg4 hlt; omega)
        (by clear * - hvg4; omega) hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
        hw1 hv1 hw2 hv2 ht1 ht2
  · by_cases hwv : (C1.sum : ℤ) - (B1.sum : ℤ) = (wg : ℤ) - (vg : ℤ)
    · rcases htie2 with hne_wv | ⟨hvg4, hlt, h2_2⟩
      · exact absurd hwv hne_wv
      · have hw1 : 1 ≤ wg - 3 := by clear * - hvg4 hlt; omega
        have hv1 : 1 ≤ vg - 3 := by clear * - hvg4; omega
        have hw2 : 1 ≤ (3 : ℕ) := by decide
        have hv2 : 1 ≤ (3 : ℕ) := by decide
        have hbal1 : (wg - 3) + B1.sum = (vg - 3) + C1.sum := by clear * - hwv hvg4 hlt; omega
        have hbal2 : 3 + B2.sum = 3 + C2.sum := by clear * - hsum_rel hwv hvg4 hlt; omega
        have hne1 : wg - 3 ≠ vg - 3 := by clear * - hvg4 hlt; omega
        have ht1 := edgeAt_of_safe_or_empty hw1 hv1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
          (Or.inl ⟨hne1, hsafe1⟩)
        have ht2 := edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
          (Or.inr ⟨rfl, rfl, h2_2, hsafe2⟩)
        exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hvg4 hlt; omega)
          (by clear * - hvg4; omega) hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
          hw1 hv1 hw2 hv2 ht1 ht2
    · rcases choose_w1_v1_ne (by clear * - hwg; omega) hvg hlo hhi h0 hwv with
        ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
      have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
      have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
      have ht1 := edgeAt_of_safe_or_empty hw1 hv1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
        (Or.inl ⟨hne1, hsafe1⟩)
      have ht2 := edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
        (Or.inl ⟨hne2, hsafe2⟩)
      exact glue_2edge_driver hd_eq hB_eq hC_eq hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
        hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

private lemma two_mul_minSum_add_tail_le_sum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k m : ℕ} (hge : ∀ x ∈ L, m ≤ x) (h2k : 2 * k ≤ L.length) :
    2 * minSum L k + m * (L.length - 2 * k) ≤ L.sum := by
  have hk_le : k ≤ L.length := by clear * - h2k; omega
  have h1 : L.take k ++ (L.drop k).take (L.length - 2 * k) ++ L.drop (L.length - k) = L := by
    have hsplit1 : L.take k ++ L.drop k = L := List.take_append_drop k L
    have hsplit2 : (L.drop k).take (L.length - 2 * k) ++ (L.drop k).drop (L.length - 2 * k) = L.drop k :=
      List.take_append_drop _ _
    have hdrop2 : (L.drop k).drop (L.length - 2 * k) = L.drop (L.length - k) := by
      rw [List.drop_drop, show k + (L.length - 2 * k) = L.length - k by clear * - h2k; omega]
    rw [List.append_assoc, ← hdrop2, hsplit2, hsplit1]
  have hsum : minSum L k + ((L.drop k).take (L.length - 2 * k)).sum + maxSum L k = L.sum := by
    have h := congrArg List.sum h1
    simp only [List.sum_append] at h
    change (L.take k).sum + ((L.drop k).take (L.length - 2 * k)).sum + (L.drop (L.length - k)).sum = L.sum
    clear * - h; omega
  have hmid_len : ((L.drop k).take (L.length - 2 * k)).length = L.length - 2 * k := by
    rw [List.length_take, List.length_drop]; clear * - h2k; omega
  have hmid_ge : m * (L.length - 2 * k) ≤ ((L.drop k).take (L.length - 2 * k)).sum := by
    have := list_length_mul_le_sum (L := (L.drop k).take (L.length - 2 * k)) (a := m) (fun x hx =>
      hge x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    rw [hmid_len] at this; clear * - this; nlinarith
  have hmin_max : minSum L k ≤ maxSum L k := minSum_le_maxSum hsort hk_le
  clear * - hsum hmid_ge hmin_max; omega

private lemma multiset_extract_min {M : Multiset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h1 : 1 ≤ (M.filter P).card) :
    ∃ a R, P a ∧ M = a ::ₘ R ∧ ∀ x ∈ M, P x → a ≤ x := by
  have hne : M.filter P ≠ 0 := by intro h; rw [h] at h1; simp at h1
  rcases multiset_min_exists hne with ⟨a, ha_f, hmin⟩
  have ha_m : a ∈ M := (Multiset.mem_filter.mp ha_f).1
  have ha_p : P a := (Multiset.mem_filter.mp ha_f).2
  refine ⟨a, M.erase a, ha_p, (Multiset.cons_erase ha_m).symm, ?_⟩
  intro x hx hpx
  exact hmin x (Multiset.mem_filter.mpr ⟨hx, hpx⟩)

private lemma multiset_extract_two {M : Multiset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h2 : 2 ≤ (M.filter P).card) :
    ∃ a b R, P a ∧ P b ∧ a ≤ b ∧ M = a ::ₘ b ::ₘ R ∧ ∀ x ∈ M, P x → a ≤ x := by
  rcases multiset_extract_min (M := M) (P := P) (by omega) with ⟨a, R1, hpa, hM1, hmin⟩
  have h1 : 1 ≤ (R1.filter P).card := by
    have hf : M.filter P = a ::ₘ R1.filter P := by rw [hM1, Multiset.filter_cons_of_pos _ hpa]
    rw [hf, Multiset.card_cons] at h2; omega
  rcases multiset_extract_min (M := R1) (P := P) h1 with ⟨b, R2, hpb, hR1, _⟩
  refine ⟨a, b, R2, hpa, hpb, hmin b (by rw [hM1, hR1]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hpb,
    by rw [hM1, hR1], hmin⟩

private lemma multiset_sort_spec (M : Multiset ℕ) :
    let L := M.sort (· ≤ ·)
    L.Pairwise (· ≤ ·) ∧ (L : Multiset ℕ) = M ∧ L.length = M.card ∧ L.sum = M.sum ∧
    (∀ x, x ∈ L ↔ x ∈ M) := by
  refine ⟨Multiset.pairwise_sort M (· ≤ ·), Multiset.sort_eq M (· ≤ ·),
    Multiset.length_sort (· ≤ ·), ?_, fun x => Multiset.mem_sort (· ≤ ·)⟩
  rw [← Multiset.sum_coe, Multiset.sort_eq]

/-- Closed-form `C_4 + T1 + T2` (`glue_c4_yz`) for `B = (w, o2, 2, 2)`, `C = (v, o1) + Lc`
    where `Lc` is all even `≥ 4`, `4 ≤ v < w`, `o1 ≤ v`, `o2 ≤ w` odd, and `o1 + minSum Lc (p - 3) ≥ w + 1`.
    ZERO exceptions to infinity! -/

private lemma h3_b4_c4_yz {d p q s w v o1 o2 : ℕ} {B C : Multiset ℕ} {Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v)
    (ho1_odd : Odd o1) (ho1_ge3 : 3 ≤ o1) (ho1_le : o1 ≤ v)
    (ho2_le : o2 ≤ w)
    (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLc_ge4 : ∀ y ∈ Lc, 4 ≤ y) (hLc_even : ∀ y ∈ Lc, Even y)
    (hB_eq : B = w ::ₘ o2 ::ₘ 2 ::ₘ {2})
    (hC_eq : C = v ::ₘ o1 ::ₘ (Lc : Multiset ℕ))
    (hfail : w + 1 ≤ o1 + minSum Lc (p - 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_len : Lc.length = p + q - 6 := by
    have h1 : B.card = 4 := by rw [hB_eq]; simp
    have h2 : C.card = 2 + Lc.length := by rw [hC_eq]; simp; omega
    clear * - hBC_pq h1 h2 hp4 hpq; omega
  have hsum_eq : w + o2 + 4 = v + o1 + Lc.sum := by
    have h1 : B.sum = w + o2 + 4 := by rw [hB_eq]; simp; omega
    have h2 : C.sum = v + o1 + Lc.sum := by rw [hC_eq]; simp [Multiset.sum_coe]; omega
    clear * - hB_sum hC_sum h1 h2; omega
  have hp3_le : p - 3 ≤ Lc.length := by clear * - hLc_len hp4 hpq; omega
  have hp4_lt : p - 4 < Lc.length := by clear * - hLc_len hp4 hpq; omega
  have hq3_eq : Lc.length - (p - 3) = q - 3 := by clear * - hLc_len hp4 hpq; omega
  have hcompl := minSum_add_maxSum_compl Lc hp3_le
  rw [hq3_eq] at hcompl
  have hmin_le_max : minSum Lc (p - 3) ≤ maxSum Lc (q - 3) := by
    calc minSum Lc (p - 3) ≤ maxSum Lc (p - 3) := minSum_le_maxSum hLc_sort hp3_le
      _ ≤ maxSum Lc (q - 3) := maxSum_mono Lc (by clear * - hpq; omega)
  -- Key bound: o1 + minSum Lc (p - 3) ≤ w + 2!
  have hbound : o1 + minSum Lc (p - 3) ≤ w + 2 := by
    clear * - hsum_eq hcompl hmin_le_max ho1_le ho2_le; omega
  set z1 : ℕ := Lc[p - 4]'hp4_lt
  have hz1_ge4 : 4 ≤ z1 := hLc_ge4 z1 (List.getElem_mem hp4_lt)
  have htake_eq : Lc.take (p - 3) = Lc.take (p - 4) ++ [z1] := by
    have := List.take_succ_eq_append_getElem hp4_lt
    rwa [show p - 4 + 1 = p - 3 by clear * - hp4; omega] at this
  have hmin_split : minSum Lc (p - 3) = minSum Lc (p - 4) + z1 := by
    simp only [minSum, htake_eq, List.sum_append, List.sum_singleton]
  have hLc_ms : (Lc : Multiset ℕ) =
      z1 ::ₘ (((Lc.take (p - 4) : List ℕ) : Multiset ℕ) + ((Lc.drop (p - 3) : List ℕ) : Multiset ℕ)) := by
    have h1 : Lc.take (p - 4) ++ [z1] ++ Lc.drop (p - 3) = Lc := by
      rw [← htake_eq, List.take_append_drop]
    have h2 : ((Lc.take (p - 4) ++ [z1] ++ Lc.drop (p - 3) : List ℕ) : Multiset ℕ) = (Lc : Multiset ℕ) :=
      congrArg Multiset.ofList h1
    rw [← h2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, Multiset.coe_nil, ← Multiset.singleton_add]
    abel
  set C1 : Multiset ℕ := o1 ::ₘ ((Lc.take (p - 4) : List ℕ) : Multiset ℕ)
  set C2 : Multiset ℕ := ((Lc.drop (p - 3) : List ℕ) : Multiset ℕ)
  have hC1_sum : C1.sum = o1 + minSum Lc (p - 4) := by
    dsimp only [C1]; rw [Multiset.sum_cons, Multiset.sum_coe]; rfl
  have hC2_sum : C2.sum = maxSum Lc (q - 3) := by
    dsimp only [C2]; rw [Multiset.sum_coe]
    have : Lc.length - (q - 3) = p - 3 := by clear * - hLc_len hp4 hpq; omega
    simp only [maxSum, this]
  set w1 : ℕ := C1.sum - 2
  set v2 : ℕ := o2 - C2.sum
  set y0 : ℕ := w - w1
  set z0 : ℕ := v - v2
  have hw1_ge1 : 1 ≤ w1 := by clear * - hC1_sum ho1_ge3; omega
  have hv2_ge1 : 1 ≤ v2 := by clear * - hC2_sum hcompl hsum_eq hfail hv4; omega
  have hy0_ge2 : 2 ≤ y0 := by clear * - hC1_sum hmin_split hz1_ge4 hbound; omega
  have hz0_ge2 : 2 ≤ z0 := by clear * - hC2_sum hcompl hsum_eq hbound hv4; omega
  have hy0_w1 : y0 + w1 = w := by clear * - hC1_sum hmin_split hz1_ge4 hbound; omega
  have hz0_v2 : z0 + v2 = v := by clear * - hC2_sum hcompl hsum_eq hfail hbound hv4; omega
  have hsum0 : y0 + 2 = z0 + z1 := by
    clear * - hy0_w1 hz0_v2 hC1_sum hC2_sum hmin_split hcompl hsum_eq ho1_ge3 hfail hv4; omega
  have hw1_odd : Odd w1 := by
    have htk_even : Even (minSum Lc (p - 4)) := by
      have hsub : ∀ x ∈ Lc.take (p - 4), Even x := fun x hx => hLc_even x (List.mem_of_mem_take hx)
      change Even (Lc.take (p - 4)).sum
      generalize Lc.take (p - 4) = L at hsub ⊢
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons a tl ih =>
        simp only [List.sum_cons]
        exact (hsub a (List.mem_cons_self ..)).add (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)))
    rcases ho1_odd with ⟨a, ha⟩; rcases htk_even with ⟨b, hb⟩
    refine ⟨a + b - 1, ?_⟩
    clear * - hC1_sum ha hb ho1_ge3; omega
  have hC1_card : C1.card = p - 3 := by
    dsimp only [C1]; rw [Multiset.card_cons, Multiset.coe_card, List.length_take,
      Nat.min_eq_left (by clear * - hp4_lt; omega)]
    clear * - hp4; omega
  have hC2_card : C2.card = q - 3 := by
    dsimp only [C2]; rw [Multiset.coe_card, List.length_drop]
    clear * - hLc_len hp4 hpq; omega
  have hT1 : HasMultiTree C1.sum (w1 ::ₘ {2}) C1 := by
    have h1 : (w1 ::ₘ ({2} : Multiset ℕ)).sum = C1.sum := by
      simp only [Multiset.sum_cons, Multiset.sum_singleton]; clear * - hC1_sum ho1_ge3; omega
    have h2 : (w1 ::ₘ ({2} : Multiset ℕ)).card + C1.card - 1 ≤ C1.sum := by
      have htk_ge : (p - 4) * 4 ≤ minSum Lc (p - 4) := by
        have := list_length_mul_le_sum (L := Lc.take (p - 4)) (a := 4)
          (fun x hx => hLc_ge4 x (List.mem_of_mem_take hx))
        rw [List.length_take, Nat.min_eq_left (by clear * - hp4_lt; omega)] at this
        exact this
      simp only [Multiset.card_cons, Multiset.card_singleton, hC1_card]
      clear * - hC1_sum ho1_ge3 htk_ge hp4; omega
    have hgcd : ((w1 ::ₘ ({2} : Multiset ℕ)) + C1).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_two_odd
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 2))))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) hw1_odd
    exact universal_multiTree _ rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · clear * - hw1_ge1; omega
        · rw [Multiset.mem_singleton.mp hx']; decide)
      (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · clear * - ho1_ge3; omega
        · have hy4 := hLc_ge4 y (List.mem_of_mem_take (Multiset.mem_coe.mp hy')); clear * - hy4; omega)
      h1 rfl (by rw [hgcd, one_mul]; exact h2)
  have hT2 : HasMultiTree o2 {o2} (v2 ::ₘ C2) := by
    have hne : (v2 ::ₘ C2) ≠ 0 := Multiset.cons_ne_zero
    have hsum2 : (v2 ::ₘ C2).sum = o2 := by
      rw [Multiset.sum_cons]; clear * - hC2_sum hcompl hsum_eq hfail hv4; omega
    have hpos2 : ∀ y ∈ v2 ::ₘ C2, 0 < y := fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · clear * - hv2_ge1; omega
      · have hy4 := hLc_ge4 y (List.mem_of_mem_drop (Multiset.mem_coe.mp hy')); clear * - hy4; omega
    have h1 := multiTree_symm (star_multiTree hne hpos2)
    rwa [hsum2] at h1
  have hd12 : y0 + 2 + C1.sum + o2 = d := by
    have hB_s : B.sum = w + o2 + 4 := by
      rw [hB_eq]; simp only [Multiset.sum_cons, Multiset.sum_singleton]; clear * -; omega
    clear * - hB_sum hB_s hy0_w1 hC1_sum ho1_ge3; omega
  have hB_g : B = (y0 + w1) ::ₘ 2 ::ₘ ({2} + {o2}) := by
    rw [hB_eq, hy0_w1]; simp only [← Multiset.singleton_add]; abel
  have hC_g : C = (z0 + v2) ::ₘ z1 ::ₘ (C1 + C2) := by
    rw [hC_eq, hz0_v2, hLc_ms]; dsimp only [C1, C2]
    simp only [← Multiset.singleton_add]; abel
  have hc1 : 2 + (({2} : Multiset ℕ).card + C1.card) = p := by
    rw [Multiset.card_singleton, hC1_card]; clear * - hp4; omega
  have hc2 : 2 + (({o2} : Multiset ℕ).card + C2.card) = q := by
    rw [Multiset.card_singleton, hC2_card]; clear * - hp4 hpq; omega
  have h1_le : ({2} : Multiset ℕ).card + C1.card ≤ C1.sum := by
    have htk_ge : (p - 4) * 4 ≤ minSum Lc (p - 4) := by
      have := list_length_mul_le_sum (L := Lc.take (p - 4)) (a := 4)
        (fun x hx => hLc_ge4 x (List.mem_of_mem_take hx))
      rw [List.length_take, Nat.min_eq_left (by clear * - hp4_lt; omega)] at this
      exact this
    rw [Multiset.card_singleton, hC1_card]; clear * - hC1_sum ho1_ge3 htk_ge hp4; omega
  have h2_le : ({o2} : Multiset ℕ).card + C2.card ≤ o2 := by
    have hdp_ge : (q - 3) * 4 ≤ C2.sum := by
      have := list_length_mul_le_sum (L := Lc.drop (p - 3)) (a := 4)
        (fun x hx => hLc_ge4 x (List.mem_of_mem_drop hx))
      rw [List.length_drop, show Lc.length - (p - 3) = q - 3 by clear * - hLc_len hp4 hpq; omega] at this
      simpa [C2, Multiset.sum_coe] using this
    rw [Multiset.card_singleton, hC2_card]
    clear * - hdp_ge hC2_sum hcompl hsum_eq hfail hv4 hp4 hpq; omega
  exact glue_c4_yz hy0_ge2 (by decide) hz0_ge2 (by clear * - hz1_ge4; omega)
    hsum0 hd_eq hd12 hB_g hC_g hc1 hc2 h1_le h2_le hT1 hT2

/-- If a sorted list `L` has `1 ≤ k < L.length` and `L[0] < L[L.length - 1]`,
    then `minSum L k < maxSum L k`. -/

private lemma minSum_lt_maxSum_of_lt {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < L.length)
    (hstrict : L[0]'(by clear * - hk1 hk_lt; omega) < L[L.length - 1]'(by clear * - hk1 hk_lt; omega)) :
    minSum L k < maxSum L k := by
  have hk_le : k ≤ L.length := le_of_lt hk_lt
  have hle : minSum L k ≤ maxSum L k := minSum_le_maxSum hsort hk_le
  by_contra hnot; push Not at hnot
  have heq : minSum L k = maxSum L k := le_antisymm hle hnot
  set r : ℕ := L.length - k with hr_def
  have hr_pos : 1 ≤ r := by clear * - hk_lt hr_def; omega
  have hsum_take : minSum L k = ∑ i : Fin k, L[i.val]'(lt_trans i.isLt hk_lt) := by
    change (L.take k).sum = _
    rw [← Fin.sum_univ_getElem (l := L.take k)]
    have hlen : (L.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk_le]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by have hi := i.isLt; clear * - hi hlen; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a b _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by have hb := b.isLt; clear * - hb hlen; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
    simp [List.getElem_take]
  have hsum_drop : maxSum L k = ∑ i : Fin k, L[r + i.val]'(by have hi := i.isLt; clear * - hi hk_le hr_def; omega) := by
    change (L.drop r).sum = _
    rw [← Fin.sum_univ_getElem (l := L.drop r)]
    have hlen : (L.drop r).length = k := by rw [List.length_drop]; clear * - hk_le hr_def; omega
    refine Finset.sum_bij (fun i _ => ⟨i.val, by have hi := i.isLt; clear * - hi hlen; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a b _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by have hb := b.isLt; clear * - hb hlen; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
    simp [List.getElem_drop]
  have hterm_eq : ∀ i : Fin k,
      L[i.val]'(lt_trans i.isLt hk_lt) = L[r + i.val]'(by have hi := i.isLt; clear * - hi hk_le hr_def; omega) := by
    intro i
    by_contra hne
    have hlt_i : L[i.val]'(lt_trans i.isLt hk_lt) <
        L[r + i.val]'(by have hi := i.isLt; clear * - hi hk_le hr_def; omega) :=
      lt_of_le_of_ne (list_getElem_mono_of_pairwise hsort (by clear * - hr_pos; omega) _) hne
    have hsum_lt : ∑ j : Fin k, L[j.val]'(lt_trans j.isLt hk_lt) <
        ∑ j : Fin k, L[r + j.val]'(by have hj := j.isLt; clear * - hj hk_le hr_def; omega) :=
      Finset.sum_lt_sum (fun j _ => list_getElem_mono_of_pairwise hsort (by clear * - hr_pos; omega) _)
        ⟨i, Finset.mem_univ _, hlt_i⟩
    rw [← hsum_take, ← hsum_drop] at hsum_lt
    clear * - hsum_lt heq; omega
  have hall_eq : ∀ j (hj : j < L.length), L[j]'hj = L[0]'(by clear * - hk1 hk_lt; omega) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hjr : j ≤ r
      · have h0 := hterm_eq ⟨0, hk1⟩
        simp only [add_zero] at h0
        have h1 := list_getElem_mono_of_pairwise hsort (Nat.zero_le j) hj
        have h2 := list_getElem_mono_of_pairwise hsort hjr (by clear * - hk1 hk_lt hr_def; omega)
        clear * - h0 h1 h2; omega
      · push Not at hjr
        have hjm_lt : j - r < k := by clear * - hj hr_def hjr; omega
        have hstep := hterm_eq ⟨j - r, hjm_lt⟩
        have hidx : r + (j - r) = j := by clear * - hjr; omega
        simp only [hidx] at hstep
        rw [← hstep]
        exact ih (j - r) (by clear * - hjr hr_pos; omega) (by clear * - hjm_lt hk_lt; omega)
  have hlast := hall_eq (L.length - 1) (by clear * - hk1 hk_lt; omega)
  clear * - hlast hstrict; omega

private lemma veqw_diff1_driver {d p q s w : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw4 : 4 ≤ w)
    (hB_eq : B = w ::ₘ (B1 + B2)) (hC_eq : C = w ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hΔ : (C1.sum : ℤ) - (B1.sum : ℤ) = 1 ∨ (C1.sum : ℤ) - (B1.sum : ℤ) = -1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : B1.sum + B2.sum = C1.sum + C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by
      simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  rcases hΔ with h1 | hm1
  · have hbal1 : 2 + B1.sum = 1 + C1.sum := by clear * - h1; omega
    have hbal2 : (w - 2) + B2.sum = (w - 1) + C2.sum := by clear * - hsum_rel h1 hw4; omega
    have ht1 := edgeAt_of_diff_one_or_empty (by decide) (by decide) (by decide)
      hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
    have ht2 := edgeAt_of_diff_one_or_empty (by clear * - hw4; omega) (by clear * - hw4; omega)
      (by clear * - hw4; omega) hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
    exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hw4; omega) (by clear * - hw4; omega)
      hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hw4; omega) (by clear * - hw4; omega) ht1 ht2
  · have hbal1 : 1 + B1.sum = 2 + C1.sum := by clear * - hm1; omega
    have hbal2 : (w - 1) + B2.sum = (w - 2) + C2.sum := by clear * - hsum_rel hm1 hw4; omega
    have ht1 := edgeAt_of_diff_one_or_empty (by decide) (by decide) (by decide)
      hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
    have ht2 := edgeAt_of_diff_one_or_empty (by clear * - hw4; omega) (by clear * - hw4; omega)
      (by clear * - hw4; omega) hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
    exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hw4; omega) (by clear * - hw4; omega)
      hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hw4; omega) (by clear * - hw4; omega) ht1 ht2

private lemma veqw_diff2_driver {d p q s w o1 o2 : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw4 : 4 ≤ w)
    (hB_eq : B = w ::ₘ (B1 + B2)) (hC_eq : C = w ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (ho1_mem : o1 ∈ B1 + C1) (ho1_odd : Odd o1)
    (ho2_mem : o2 ∈ B2 + C2) (ho2_odd : Odd o2)
    (hΔ : (C1.sum : ℤ) - (B1.sum : ℤ) = 2 ∨ (C1.sum : ℤ) - (B1.sum : ℤ) = -2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : B1.sum + B2.sum = C1.sum + C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by
      simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  rcases hΔ with h2 | hm2
  · have hbal1 : 3 + B1.sum = 1 + C1.sum := by clear * - h2; omega
    have hbal2 : (w - 3) + B2.sum = (w - 1) + C2.sum := by clear * - hsum_rel h2 hw4; omega
    have ha1 : Int.natAbs (((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 2 := by decide
    have ha2 : Int.natAbs (((w - 3 : ℕ) : ℤ) - ((w - 1 : ℕ) : ℤ)) = 2 := by clear * - hw4; omega
    have ht1 := edgeAt_of_coprime_or_empty (by decide) (by decide) (by decide)
      hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
      (by rw [ha1]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem ho1_mem)
      (coprime_two_of_odd ho1_odd)
    have ht2 := edgeAt_of_coprime_or_empty (by clear * - hw4; omega) (by clear * - hw4; omega)
      (by clear * - hw4; omega) hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
      (by rw [ha2]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem ho2_mem)
      (coprime_two_of_odd ho2_odd)
    exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hw4; omega) (by clear * - hw4; omega)
      hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hw4; omega) (by clear * - hw4; omega) ht1 ht2
  · have hbal1 : 1 + B1.sum = 3 + C1.sum := by clear * - hm2; omega
    have hbal2 : (w - 1) + B2.sum = (w - 3) + C2.sum := by clear * - hsum_rel hm2 hw4; omega
    have ha1 : Int.natAbs (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 2 := by decide
    have ha2 : Int.natAbs (((w - 1 : ℕ) : ℤ) - ((w - 3 : ℕ) : ℤ)) = 2 := by clear * - hw4; omega
    have ht1 := edgeAt_of_coprime_or_empty (by decide) (by decide) (by decide)
      hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
      (by rw [ha1]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem ho1_mem)
      (coprime_two_of_odd ho1_odd)
    have ht2 := edgeAt_of_coprime_or_empty (by clear * - hw4; omega) (by clear * - hw4; omega)
      (by clear * - hw4; omega) hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
      (by rw [ha2]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem ho2_mem)
      (coprime_two_of_odd ho2_odd)
    exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hw4; omega) (by clear * - hw4; omega)
      hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hw4; omega) (by clear * - hw4; omega) ht1 ht2

/-- `C_4([3, 3], [4, 2])` helper with `w1 = w2 = 1`: realizes `(B, C)` from `B = 4 ::ₘ 4 ::ₘ (B1 + B2)`
    and `C = 4 ::ₘ 2 ::ₘ (C1 + C2)` whenever `1 + B1.sum = C1.sum`, `1 + B2.sum = C2.sum`. -/

private lemma glue_c4_33_42_ones {d p q s : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_g : B = (3 + 1) ::ₘ (3 + 1) ::ₘ (B1 + B2))
    (hC_g : C = 4 ::ₘ 2 ::ₘ (C1 + C2))
    (hc1 : 2 + (B1.card + C1.card) = p) (hc2 : 2 + (B2.card + C2.card) = q)
    (hbal1 : 1 + B1.sum = C1.sum) (hbal2 : 1 + B2.sum = C2.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx))))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
  have hC1_ne : C1 ≠ 0 := by
    intro h0; have := congrArg Multiset.sum h0; rw [Multiset.sum_zero] at this; clear * - hbal1 this; omega
  have hC2_ne : C2 ≠ 0 := by
    intro h0; have := congrArg Multiset.sum h0; rw [Multiset.sum_zero] at this; clear * - hbal2 this; omega
  have h1_le : B1.card + C1.card ≤ C1.sum := by
    have h1 := multiset_sum_ge_mul_card hB1_ge2; have h2 := multiset_sum_ge_mul_card hC1_ge2
    clear * - h1 h2 hbal1; omega
  have h2_le : B2.card + C2.card ≤ C2.sum := by
    have h1 := multiset_sum_ge_mul_card hB2_ge2; have h2 := multiset_sum_ge_mul_card hC2_ge2
    clear * - h1 h2 hbal2; omega
  have hT1 : HasMultiTree C1.sum (1 ::ₘ B1) C1 :=
    universal_multiTree _ rfl Multiset.cons_ne_zero hC1_ne
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · decide
        · have h2 := hB1_ge2 x hx'; clear * - h2; omega)
      (fun y hy => by have h2 := hC1_ge2 y hy; clear * - h2; omega)
      (by rw [Multiset.sum_cons]; exact hbal1) rfl
      (by
        rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))),
          one_mul, Multiset.card_cons]
        clear * - h1_le; omega)
  have hT2 : HasMultiTree C2.sum (1 ::ₘ B2) C2 :=
    universal_multiTree _ rfl Multiset.cons_ne_zero hC2_ne
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · decide
        · have h2 := hB2_ge2 x hx'; clear * - h2; omega)
      (fun y hy => by have h2 := hC2_ge2 y hy; clear * - h2; omega)
      (by rw [Multiset.sum_cons]; exact hbal2) rfl
      (by
        rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))),
          one_mul, Multiset.card_cons]
        clear * - h2_le; omega)
  have hd12 : 3 + 3 + C1.sum + C2.sum = d := by
    have h2 : C.sum = 6 + C1.sum + C2.sum := by
      have := congrArg Multiset.sum hC_g; simp only [Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this; omega
    clear * - hC_sum h2; omega
  exact glue_c4_two_y (by decide) (by decide) (by decide) (by decide) (by decide)
    hd_eq hd12 hB_g hC_g hc1 hc2 h1_le h2_le hT1 hT2

/-- Symmetric `Δ = -2` jump resolver for `w = v = 4`: given `X1` (bottom of `Lb`), `X2` (top of `Lb`),
    `Y1` (top of `Lc`), `Y2` (bottom of `Lc`) with `X1.sum = Y1.sum + 2`, closes via
    `veqw_diff2_driver` or `glue_c4_33_42_ones` (on `(B, C)` or swapped `(C, B)`). -/

private lemma h3_w4_v4_dm2_dispatch {d p q s : ℕ} {B C X1 X2 Y1 Y2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_eq : B = 4 ::ₘ (X1 + X2)) (hC_eq : C = 4 ::ₘ (Y1 + Y2))
    (h3B : 3 ∈ X1 + X2) (h3C : 3 ∈ Y1 + Y2)
    (hc1 : X1.card + Y1.card + 1 = p)
    (hΔ : (Y1.sum : ℤ) - (X1.sum : ℤ) = -2)
    (hX1_bot : 3 ∉ X1 → ∀ x ∈ X1, x = 2)
    (hX2_top : 3 ∉ X2 → ∀ x ∈ X2, x = 4)
    (hY1_top : 3 ∉ Y1 → ∀ y ∈ Y1, y = 4)
    (hY2_bot : 3 ∉ Y2 → ∀ y ∈ Y2, y = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc2 : X2.card + Y2.card + 1 = q := by
    have h1 : B.card = 1 + (X1.card + X2.card) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (Y1.card + Y2.card) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hc1; omega
  have hdiff2 : Y2.sum = X2.sum + 2 := by
    have h1 : B.sum = 4 + X1.sum + X2.sum := by
      rw [hB_eq, Multiset.sum_cons, Multiset.sum_add]; clear * -; omega
    have h2 : C.sum = 4 + Y1.sum + Y2.sum := by
      rw [hC_eq, Multiset.sum_cons, Multiset.sum_add]; clear * -; omega
    clear * - hB_sum hC_sum h1 h2 hΔ; omega
  by_cases h3_1 : 3 ∈ X1 + Y1
  · by_cases h3_2 : 3 ∈ X2 + Y2
    · exact veqw_diff2_driver hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 le_rfl
        hB_eq hC_eq hc1 hc2 h3_1 ⟨1, by decide⟩ h3_2 ⟨1, by decide⟩ (Or.inr hΔ)
    · -- 3 ∉ X2 + Y2 ⇒ X2 all 4s, Y2 all 2s, 3 ∈ X1, Y2.sum = X2.sum + 2!
      have hX2_all4 : ∀ x ∈ X2, x = 4 := hX2_top (fun h => h3_2 (Multiset.mem_add.mpr (Or.inl h)))
      have hY2_all2 : ∀ y ∈ Y2, y = 2 := hY2_bot (fun h => h3_2 (Multiset.mem_add.mpr (Or.inr h)))
      have h3_X1 : 3 ∈ X1 := (Multiset.mem_add.mp h3B).resolve_right (fun h => h3_2 (Multiset.mem_add.mpr (Or.inl h)))
      have hX2_sum : X2.sum = 4 * X2.card := by
        have := multiset_eq_replicate_of_all_eq hX2_all4
        conv_lhs => rw [this]
        simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hY2_sum : Y2.sum = 2 * Y2.card := by
        have := multiset_eq_replicate_of_all_eq hY2_all2
        conv_lhs => rw [this]
        simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hX2_ne : X2 ≠ 0 := by
        intro h0; rw [h0] at hdiff2 hc2
        simp only [Multiset.sum_zero, Multiset.card_zero, zero_add] at hdiff2 hc2
        clear * - hdiff2 hY2_sum hc2 hp4 hpq; omega
      have hY2_ne : Y2 ≠ 0 := by
        intro h0; rw [h0, Multiset.sum_zero] at hdiff2; clear * - hdiff2; omega
      obtain ⟨x4, hx4⟩ := Multiset.exists_mem_of_ne_zero hX2_ne
      obtain ⟨y2, hy2⟩ := Multiset.exists_mem_of_ne_zero hY2_ne
      have h4_X2 : 4 ∈ X2 := (hX2_all4 x4 hx4) ▸ hx4
      have h2_Y2 : 2 ∈ Y2 := (hY2_all2 y2 hy2) ▸ hy2
      set B1 := X1.erase 3; set B2 := 3 ::ₘ X2.erase 4; set C1 := Y1; set C2 := Y2.erase 2
      have hB_g : B = (3 + 1) ::ₘ (3 + 1) ::ₘ (B1 + B2) := by
        calc B = 4 ::ₘ ((3 ::ₘ X1.erase 3) + (4 ::ₘ X2.erase 4)) := by
              rw [hB_eq, Multiset.cons_erase h3_X1, Multiset.cons_erase h4_X2]
          _ = (3 + 1) ::ₘ (3 + 1) ::ₘ (B1 + B2) := by
              dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
      have hC_g : C = 4 ::ₘ 2 ::ₘ (C1 + C2) := by
        calc C = 4 ::ₘ (Y1 + (2 ::ₘ Y2.erase 2)) := by rw [hC_eq, Multiset.cons_erase h2_Y2]
          _ = 4 ::ₘ 2 ::ₘ (C1 + C2) := by
              dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
      have hbal1 : 1 + B1.sum = C1.sum := by
        have h3s : 3 + B1.sum = X1.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase h3_X1); simpa [B1, Multiset.sum_cons] using this
        clear * - h3s hΔ; omega
      have hbal2 : 1 + B2.sum = C2.sum := by
        have h4s : 4 + (X2.erase 4).sum = X2.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase h4_X2); simpa [Multiset.sum_cons] using this
        have h2s : 2 + (Y2.erase 2).sum = Y2.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase h2_Y2); simpa [Multiset.sum_cons] using this
        dsimp only [B2, C2]; rw [Multiset.sum_cons]; clear * - h4s h2s hdiff2; omega
      have hc1' : 2 + (B1.card + C1.card) = p := by
        have hce : B1.card + 1 = X1.card := by
          have := congrArg Multiset.card (Multiset.cons_erase h3_X1); simpa [B1, Multiset.card_cons] using this
        clear * - hc1 hce; omega
      have hc2' : 2 + (B2.card + C2.card) = q := by
        have hce1 : (X2.erase 4).card + 1 = X2.card := by
          have := congrArg Multiset.card (Multiset.cons_erase h4_X2); simpa [Multiset.card_cons] using this
        have hce2 : C2.card + 1 = Y2.card := by
          have := congrArg Multiset.card (Multiset.cons_erase h2_Y2); simpa [C2, Multiset.card_cons] using this
        have hB2c : B2.card = (X2.erase 4).card + 1 := by dsimp only [B2]; rw [Multiset.card_cons]
        clear * - hc2 hce1 hce2 hB2c; omega
      exact glue_c4_33_42_ones hd_eq hC_sum hB_ge2 hC_ge2 hB_g hC_g hc1' hc2' hbal1 hbal2
  · -- 3 ∉ X1 + Y1 ⇒ X1 all 2s, Y1 all 4s, 3 ∈ Y2, X1.sum = Y1.sum + 2 -> swap (B, C) + glue_c4_33_42_ones!
    have hX1_all2 : ∀ x ∈ X1, x = 2 := hX1_bot (fun h => h3_1 (Multiset.mem_add.mpr (Or.inl h)))
    have hY1_all4 : ∀ y ∈ Y1, y = 4 := hY1_top (fun h => h3_1 (Multiset.mem_add.mpr (Or.inr h)))
    have h3_Y2 : 3 ∈ Y2 := (Multiset.mem_add.mp h3C).resolve_left (fun h => h3_1 (Multiset.mem_add.mpr (Or.inr h)))
    have hX1_sum : X1.sum = 2 * X1.card := by
      have := multiset_eq_replicate_of_all_eq hX1_all2
      conv_lhs => rw [this]
      simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
    have hY1_sum : Y1.sum = 4 * Y1.card := by
      have := multiset_eq_replicate_of_all_eq hY1_all4
      conv_lhs => rw [this]
      simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
    have hY1_ne : Y1 ≠ 0 := by
      intro h0; rw [h0] at hΔ hc1
      simp only [Multiset.sum_zero, Multiset.card_zero, add_zero, Nat.cast_zero, zero_sub] at hΔ hc1
      clear * - hΔ hX1_sum hc1 hp4; omega
    have hX1_ne : X1 ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hΔ; clear * - hΔ; omega
    obtain ⟨y4, hy4⟩ := Multiset.exists_mem_of_ne_zero hY1_ne
    obtain ⟨x2, hx2⟩ := Multiset.exists_mem_of_ne_zero hX1_ne
    have h4_Y1 : 4 ∈ Y1 := (hY1_all4 y4 hy4) ▸ hy4
    have h2_X1 : 2 ∈ X1 := (hX1_all2 x2 hx2) ▸ hx2
    set B1 := 3 ::ₘ Y1.erase 4; set B2 := Y2.erase 3; set C1 := X1.erase 2; set C2 := X2
    have hC_g : C = (3 + 1) ::ₘ (3 + 1) ::ₘ (B1 + B2) := by
      calc C = 4 ::ₘ ((4 ::ₘ Y1.erase 4) + (3 ::ₘ Y2.erase 3)) := by
            rw [hC_eq, Multiset.cons_erase h4_Y1, Multiset.cons_erase h3_Y2]
        _ = (3 + 1) ::ₘ (3 + 1) ::ₘ (B1 + B2) := by
            dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
    have hB_g : B = 4 ::ₘ 2 ::ₘ (C1 + C2) := by
      calc B = 4 ::ₘ ((2 ::ₘ X1.erase 2) + X2) := by rw [hB_eq, Multiset.cons_erase h2_X1]
        _ = 4 ::ₘ 2 ::ₘ (C1 + C2) := by
            dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
    have hbal1 : 1 + B1.sum = C1.sum := by
      have h4s : 4 + (Y1.erase 4).sum = Y1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h4_Y1); simpa [Multiset.sum_cons] using this
      have h2s : 2 + (X1.erase 2).sum = X1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h2_X1); simpa [Multiset.sum_cons] using this
      dsimp only [B1, C1]; rw [Multiset.sum_cons]; clear * - h4s h2s hΔ; omega
    have hbal2 : 1 + B2.sum = C2.sum := by
      have h3s : 3 + B2.sum = Y2.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h3_Y2); simpa [B2, Multiset.sum_cons] using this
      clear * - h3s hdiff2; omega
    have hc1' : 2 + (B1.card + C1.card) = p := by
      have hce1 : (Y1.erase 4).card + 1 = Y1.card := by
        have := congrArg Multiset.card (Multiset.cons_erase h4_Y1); simpa [Multiset.card_cons] using this
      have hce2 : C1.card + 1 = X1.card := by
        have := congrArg Multiset.card (Multiset.cons_erase h2_X1); simpa [C1, Multiset.card_cons] using this
      have hB1c : B1.card = (Y1.erase 4).card + 1 := by dsimp only [B1]; rw [Multiset.card_cons]
      clear * - hc1 hce1 hce2 hB1c; omega
    have hc2' : 2 + (B2.card + C2.card) = q := by
      have hce : B2.card + 1 = Y2.card := by
        have := congrArg Multiset.card (Multiset.cons_erase h3_Y2); simpa [B2, Multiset.card_cons] using this
      clear * - hc2 hce; omega
    exact realizable_swap_bc (glue_c4_33_42_ones hd_eq hB_sum hC_ge2 hB_ge2 hC_g hB_g hc1' hc2' hbal1 hbal2)

private lemma h3_w4_v4_aux {d p q s : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (h4B : 4 ∈ B) (hB_le4 : ∀ x ∈ B, x ≤ 4)
    (h4C : 4 ∈ C) (hC_le4 : ∀ y ∈ C, y ≤ 4)
    (h2C : 2 ∈ C) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Bp := B.erase 4; set Cp := C.erase 4
  have hB_eq : B = 4 ::ₘ Bp := (Multiset.cons_erase h4B).symm
  have hC_eq : C = 4 ::ₘ Cp := (Multiset.cons_erase h4C).symm
  have h3_in_of_gcd : ∀ (M : Multiset ℕ), M.gcd = 1 → (∀ x ∈ M, 2 ≤ x) → (∀ x ∈ M, x ≤ 4) → 3 ∈ M := by
    intro M hgcd hge hle
    by_contra h3
    have hd2 : 2 ∣ M.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      have h1 := hge x hx; have h2 := hle x hx; have hne : x ≠ 3 := fun h => h3 (h ▸ hx)
      have h24 : x = 2 ∨ x = 4 := by clear * - h1 h2 hne; omega
      rcases h24 with rfl | rfl <;> decide)
    rw [hgcd] at hd2; have := Nat.le_of_dvd Nat.one_pos hd2; omega
  have h3B : 3 ∈ Bp := by
    have h3 := h3_in_of_gcd B hB_gcd hB_ge2 hB_le4
    rw [hB_eq] at h3; exact (Multiset.mem_cons.mp h3).resolve_left (by decide)
  have h3C : 3 ∈ Cp := by
    have h3 := h3_in_of_gcd C hC_gcd hC_ge2 hC_le4
    rw [hC_eq] at h3; exact (Multiset.mem_cons.mp h3).resolve_left (by decide)
  have h2Cp : 2 ∈ Cp := by
    rw [hC_eq] at h2C; exact (Multiset.mem_cons.mp h2C).resolve_left (by decide)
  have hLb_sp := multiset_sort_spec Bp; set Lb := Bp.sort (· ≤ ·)
  have hLc_sp := multiset_sort_spec Cp; set Lc := Cp.sort (· ≤ ·)
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem ((hLb_sp.2.2.2.2 x).mp hx))
  have hLb_le4 : ∀ x ∈ Lb, x ≤ 4 := fun x hx =>
    hB_le4 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem ((hLb_sp.2.2.2.2 x).mp hx))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem ((hLc_sp.2.2.2.2 y).mp hy))
  have hLc_le4 : ∀ y ∈ Lc, y ≤ 4 := fun y hy =>
    hC_le4 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem ((hLc_sp.2.2.2.2 y).mp hy))
  have h3_Lb : 3 ∈ Lb := (hLb_sp.2.2.2.2 3).mpr h3B
  have h3_Lc : 3 ∈ Lc := (hLc_sp.2.2.2.2 3).mpr h3C
  have h2_Lc : 2 ∈ Lc := (hLc_sp.2.2.2.2 2).mpr h2Cp
  have hgap1 : ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → (∀ x ∈ L, 2 ≤ x) → (∀ x ∈ L, x ≤ 4) →
      3 ∈ L → maxGapOk 1 L := by
    intro L hsort hge hle h3 i hi
    have hi0 : i < L.length := by clear * - hi; omega
    have h1 : 2 ≤ L[i]'hi0 := hge _ (List.getElem_mem hi0)
    have h2 : L[i + 1]'hi ≤ 4 := hle _ (List.getElem_mem hi)
    by_contra hbig; push Not at hbig
    have hLi : L[i]'hi0 = 2 := by clear * - h1 h2 hbig; omega
    have hLi1 : L[i + 1]'hi = 4 := by clear * - h1 h2 hbig; omega
    rcases List.getElem_of_mem h3 with ⟨j, hj, hLj⟩
    by_cases hji : j ≤ i
    · have := list_getElem_mono_of_pairwise hsort (i := j) (j := i) hji hi0
      clear * - this hLj hLi; omega
    · have := list_getElem_mono_of_pairwise hsort (i := i + 1) (j := j) (by clear * - hji; omega) hj
      clear * - this hLj hLi1; omega
  have hGb1 : maxGapOk 1 Lb := hgap1 Lb hLb_sp.1 hLb_ge2 hLb_le4 h3_Lb
  have hGc1 : maxGapOk 1 Lc := hgap1 Lc hLc_sp.1 hLc_ge2 hLc_le4 h3_Lc
  have hlen_tot : Lb.length + Lc.length = p + q - 2 := by
    have h1 : B.card = 1 + Lb.length := by rw [hB_eq, ← hLb_sp.2.1]; simp [Multiset.coe_card]; omega
    have h2 : C.card = 1 + Lc.length := by rw [hC_eq, ← hLc_sp.2.1]; simp [Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hp4 hpq; omega
  have hsum_eq : Lb.sum = Lc.sum := by
    have h1 : B.sum = 4 + Lb.sum := by rw [hB_eq, ← hLb_sp.2.1]; simp [Multiset.sum_coe]
    have h2 : C.sum = 4 + Lc.sum := by rw [hC_eq, ← hLc_sp.2.1]; simp [Multiset.sum_coe]
    clear * - hB_sum hC_sum h1 h2; omega
  have hU_lo : (-1 : ℤ) ≤ (maxSum Lc (p - 1 - ((p - 1) - Lc.length)) : ℤ) -
      (minSum Lb ((p - 1) - Lc.length) : ℤ) := by
    by_cases hkl : p - 1 ≤ Lc.length
    · have h0 : (p - 1) - Lc.length = 0 := by clear * - hkl; omega
      rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]; omega
    · push Not at hkl
      have hsub : p - 1 - ((p - 1) - Lc.length) = Lc.length := by clear * - hkl; omega
      rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
      have h2k : 2 * ((p - 1) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
      have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
      clear * - h2m hsum_eq; omega
  have hL_hi : (minSum Lc (p - 1 - min Lb.length (p - 1)) : ℤ) -
      (maxSum Lb (min Lb.length (p - 1)) : ℤ) ≤ 1 := by
    by_cases hkh : p - 1 ≤ Lb.length
    · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]; omega
    · push Not at hkh
      rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
      have h2k : 2 * (p - 1 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
      have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
      clear * - h2m hsum_eq; omega
  have hk_le : (p - 1) - Lc.length ≤ min Lb.length (p - 1) := by clear * - hlen_tot hp4 hpq; omega
  let P : ℕ → Prop := fun k => (-1 : ℤ) ≤ (maxSum Lc (p - 1 - k) : ℤ) - (minSum Lb k : ℤ)
  rcases exists_max_below (P := P) hk_le hU_lo with ⟨k0, hk0_lo, hk0_hi, hUk0, hmax_k0⟩
  set jc : ℕ := p - 1 - k0 with hjc_def
  have hk0_b : k0 ≤ Lb.length := le_trans hk0_hi (min_le_left _ _)
  have hk0_f : k0 ≤ p - 1 := le_trans hk0_hi (min_le_right _ _)
  have hjc_c : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hrun_ivt : ∀ (A : ℤ), (A = -1 ∨ A = 1) →
      A ≤ (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ) →
      (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ A →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro A hA hU' hL'
    rcases ivt_2sided Lb Lc hLb_sp.1 hLc_sp.1 hGb1 hGc1 hk0_b hjc_c le_rfl hU' hL'
        (by omega) (by omega) with ⟨B1, B2, C1, C2, hBeq, hCeq, hBc, hCc, hlo, hhi⟩
    have hB_eq' : B = 4 ::ₘ (B1 + B2) := by rw [hB_eq, ← hLb_sp.2.1, hBeq]
    have hC_eq' : C = 4 ::ₘ (C1 + C2) := by rw [hC_eq, ← hLc_sp.2.1, hCeq]
    have hcard1 : B1.card + C1.card + 1 = p := by clear * - hBc hCc hk0_f hjc_def hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by
        rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by
        rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔeq : (C1.sum : ℤ) - (B1.sum : ℤ) = A := by clear * - hlo hhi; omega
    exact veqw_diff1_driver hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 le_rfl
      hB_eq' hC_eq' hcard1 hcard2 (hΔeq ▸ hA.symm)
  by_cases hLm1 : (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ -1
  · exact hrun_ivt (-1) (Or.inl rfl) hUk0 hLm1
  · push Not at hLm1
    by_cases hL1 : (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ 1
    · by_cases hU1 : 1 ≤ (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ)
      · exact hrun_ivt 1 (Or.inr rfl) hU1 hL1
      · exfalso
        have hmin_b : minSum Lb k0 ≤ maxSum Lb k0 := minSum_le_maxSum hLb_sp.1 hk0_b
        have hmin_c : minSum Lc jc ≤ maxSum Lc jc := minSum_le_maxSum hLc_sp.1 hjc_c
        have hEq_c : minSum Lc jc = maxSum Lc jc := by clear * - hLm1 hU1 hmin_b hmin_c; omega
        have hEq_0 : minSum Lc jc = maxSum Lb k0 := by clear * - hLm1 hU1 hmin_b hmin_c; omega
        have hjc_pos : 1 ≤ jc := by
          by_contra h0; push Not at h0
          have hj0 : jc = 0 := by clear * - h0; omega
          have hm0 : minSum Lc 0 = 0 := by simp [minSum]
          have hmb : 2 * k0 ≤ maxSum Lb k0 := maxSum_ge_two_mul hLb_ge2 hk0_b
          rw [hj0, hm0] at hEq_0; clear * - hj0 hmb hEq_0 hjc_def hp4; omega
        have hjc_eq : jc = Lc.length := by
          by_contra hne
          have hjc_lt : jc < Lc.length := by clear * - hjc_c hne; omega
          have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_lt; omega
          have hLc0 : Lc[0]'hLc_pos = 2 := by
            rcases List.getElem_of_mem h2_Lc with ⟨i, hi, hLi⟩
            have hle := list_getElem_mono_of_pairwise hLc_sp.1 (i := 0) (j := i) (Nat.zero_le i) hi
            have hge := hLc_ge2 _ (List.getElem_mem hLc_pos)
            clear * - hle hge hLi; omega
          have hLc_last : 3 ≤ Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) := by
            rcases List.getElem_of_mem h3_Lc with ⟨i, hi, hLi⟩
            have hle := list_getElem_mono_of_pairwise hLc_sp.1 (i := i) (j := Lc.length - 1)
              (by clear * - hi; omega) (by clear * - hLc_pos; omega)
            clear * - hle hLi; omega
          have hlt := minSum_lt_maxSum_of_lt hLc_sp.1 hjc_pos hjc_lt (by clear * - hLc0 hLc_last; omega)
          clear * - hlt hEq_c; omega
        have hLb_all : maxSum Lb k0 = Lb.sum := by
          rw [← hEq_0, hjc_eq, show minSum Lc Lc.length = Lc.sum by simp [minSum], hsum_eq]
        have hk0_eq : k0 = Lb.length := by
          by_contra hne
          have h1 := minSum_add_maxSum_compl Lb (k := Lb.length - k0) (by clear * - hk0_b; omega)
          rw [show Lb.length - (Lb.length - k0) = k0 by clear * - hk0_b; omega, hLb_all] at h1
          have h2 : 2 * (Lb.length - k0) ≤ minSum Lb (Lb.length - k0) := by
            have := list_length_mul_le_sum (L := Lb.take (Lb.length - k0)) (a := 2)
              (fun x hx => hLb_ge2 x (List.mem_of_mem_take hx))
            rw [List.length_take, Nat.min_eq_left (by clear * - hk0_b; omega)] at this
            simpa [minSum, Nat.mul_comm] using this
          clear * - h1 h2 hne hk0_b; omega
        clear * - hlen_tot hjc_eq hk0_eq hjc_def hk0_f hp4 hpq; omega
    · push Not at hL1
      have hk0_lt : k0 < min Lb.length (p - 1) := by
        rcases eq_or_lt_of_le hk0_hi with rfl | hlt
        · exfalso; rw [hjc_def] at hL1; clear * - hL_hi hL1; omega
        · exact hlt
      have hk0_blt : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
      have hk0_flt : k0 < p - 1 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
      have hjc_pos : 1 ≤ jc := by clear * - hk0_flt hjc_def; omega
      have hUk1 : (maxSum Lc (jc - 1) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ -2 := by
        have h := hmax_k0 hk0_lt; dsimp [P] at h
        rw [show p - 1 - (k0 + 1) = jc - 1 by clear * - hk0_flt hjc_def; omega] at h
        clear * - h; omega
      have hLb_pos : 0 < Lb.length := by clear * - hk0_blt; omega
      have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_c; omega
      have hLb0_le3 : Lb[0]'hLb_pos ≤ 3 := by
        rcases List.getElem_of_mem h3_Lb with ⟨i, hi, hLi⟩
        have := list_getElem_mono_of_pairwise hLb_sp.1 (Nat.zero_le i) hi; clear * - this hLi; omega
      have hLc0_eq2 : Lc[0]'hLc_pos = 2 := by
        rcases List.getElem_of_mem h2_Lc with ⟨i, hi, hLi⟩
        have hle := list_getElem_mono_of_pairwise hLc_sp.1 (Nat.zero_le i) hi
        have hge := hLc_ge2 _ (List.getElem_mem hLc_pos); clear * - hle hge hLi; omega
      have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos :=
        head_golden_crossing hLb_sp.1 hk0_blt
      have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
        have h := head_golden_crossing hLc_sp.1 (k := jc - 1) (by clear * - hjc_pos hjc_c; omega)
        rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
      -- Helper for sorted bottom/top slice dichotomy (missing 3 ⇒ all 2s or all 4s):
      have hslice_bot : ∀ (L : List ℕ) (m : ℕ), L.Pairwise (· ≤ ·) → (∀ x ∈ L, 2 ≤ x) → (∀ x ∈ L, x ≤ 4) →
          3 ∈ L → m ≤ L.length → 3 ∉ ((L.take m : List ℕ) : Multiset ℕ) →
          ∀ x ∈ ((L.take m : List ℕ) : Multiset ℕ), x = 2 := by
        intro L m hsort hge _ h3 hm hnot x hx
        have hx_tk : x ∈ L.take m := Multiset.mem_coe.mp hx
        rcases List.getElem_of_mem hx_tk with ⟨i, hi, rfl⟩
        have hi' : i < m := by rw [List.length_take, Nat.min_eq_left hm] at hi; exact hi
        have h3_dp : 3 ∈ L.drop m := by
          have htd := List.take_append_drop m L
          rw [← htd, List.mem_append] at h3
          exact h3.resolve_left (fun h => hnot (Multiset.mem_coe.mpr h))
        rcases List.getElem_of_mem h3_dp with ⟨j, hj, hj3⟩
        have hle := list_getElem_mono_of_pairwise hsort (show i ≤ m + j by clear * - hi'; omega)
          (by rw [List.length_drop] at hj; clear * - hj hm; omega)
        rw [List.getElem_drop] at hj3
        have hge2 : 2 ≤ (L.take m)[i]'hi := hge _ (List.mem_of_mem_take (List.getElem_mem hi))
        have hne3 : (L.take m)[i]'hi ≠ 3 := fun heq => hnot (Multiset.mem_coe.mpr (heq ▸ List.getElem_mem hi))
        rw [List.getElem_take] at hge2 hne3 ⊢; clear * - hle hj3 hge2 hne3; omega
      have hslice_top : ∀ (L : List ℕ) (m : ℕ), L.Pairwise (· ≤ ·) → (∀ x ∈ L, 2 ≤ x) → (∀ x ∈ L, x ≤ 4) →
          3 ∈ L → m ≤ L.length → 3 ∉ ((L.drop m : List ℕ) : Multiset ℕ) →
          ∀ x ∈ ((L.drop m : List ℕ) : Multiset ℕ), x = 4 := by
        intro L m hsort _ hle h3 hm hnot x hx
        have hx_dp : x ∈ L.drop m := Multiset.mem_coe.mp hx
        rcases List.getElem_of_mem hx_dp with ⟨j, hj, rfl⟩
        have h3_tk : 3 ∈ L.take m := by
          have htd := List.take_append_drop m L
          rw [← htd, List.mem_append] at h3
          exact h3.resolve_right (fun h => hnot (Multiset.mem_coe.mpr h))
        rcases List.getElem_of_mem h3_tk with ⟨i, hi, hi3⟩
        have hi' : i < m := by rw [List.length_take, Nat.min_eq_left hm] at hi; exact hi
        have hge := list_getElem_mono_of_pairwise hsort (show i ≤ m + j by clear * - hi'; omega)
          (by rw [List.length_drop] at hj; clear * - hj hm; omega)
        rw [List.getElem_take] at hi3
        have hle4 : (L.drop m)[j]'hj ≤ 4 := hle _ (List.mem_of_mem_drop (List.getElem_mem hj))
        have hne3 : (L.drop m)[j]'hj ≠ 3 := fun heq => hnot (Multiset.mem_coe.mpr (heq ▸ List.getElem_mem hj))
        rw [List.getElem_drop] at hle4 hne3 ⊢; clear * - hge hi3 hle4 hne3; omega
      by_cases hU_eq : (maxSum Lc (jc - 1) : ℤ) - (minSum Lb (k0 + 1) : ℤ) = -2
      · have hLb_sp1 := list_split_take_drop Lb (k0 + 1) (by clear * - hk0_blt; omega)
        set rc := Lc.length - (jc - 1) with hrc_def
        have hLc_sp1 := list_split_take_drop Lc rc (by clear * - hjc_c; omega)
        set X1 : Multiset ℕ := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ)
        set X2 : Multiset ℕ := ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)
        set Y1 : Multiset ℕ := ((Lc.drop rc : List ℕ) : Multiset ℕ)
        set Y2 : Multiset ℕ := ((Lc.take rc : List ℕ) : Multiset ℕ)
        have hXeq : X1 + X2 = Bp := by rw [← hLb_sp.2.1]; exact hLb_sp1.1
        have hYeq : Y1 + Y2 = Cp := by rw [← hLc_sp.2.1, add_comm]; exact hLc_sp1.1
        have hc1 : X1.card + Y1.card + 1 = p := by
          dsimp only [X1, Y1]; rw [hLb_sp1.2.1, Multiset.coe_card, List.length_drop]
          clear * - hrc_def hjc_pos hjc_c hk0_flt hjc_def hp4; omega
        have hΔ : (Y1.sum : ℤ) - (X1.sum : ℤ) = -2 := by
          have h1 : X1.sum = minSum Lb (k0 + 1) := hLb_sp1.2.2
          have h2 : Y1.sum = maxSum Lc (jc - 1) := by dsimp only [Y1]; rw [Multiset.sum_coe]; rfl
          rw [h1, h2]; exact hU_eq
        exact h3_w4_v4_dm2_dispatch hd_eq hp4 hpq hB_sum hC_sum hBC_pq hB_ge2 hC_ge2
          (by rw [hB_eq, hXeq]) (by rw [hC_eq, hYeq]) (hXeq.symm ▸ h3B) (hYeq.symm ▸ h3C) hc1 hΔ
          (hslice_bot Lb (k0 + 1) hLb_sp.1 hLb_ge2 hLb_le4 h3_Lb (by clear * - hk0_blt; omega))
          (hslice_top Lb (k0 + 1) hLb_sp.1 hLb_ge2 hLb_le4 h3_Lb (by clear * - hk0_blt; omega))
          (hslice_top Lc rc hLc_sp.1 hLc_ge2 hLc_le4 h3_Lc (by clear * - hrc_def hjc_c; omega))
          (hslice_bot Lc rc hLc_sp.1 hLc_ge2 hLc_le4 h3_Lc (by clear * - hrc_def hjc_c; omega))
      · -- L(k0) = 2: symmetric to U(k0 + 1) = -2 with B and C swapped!
        have hL_eq : (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) = 2 := by
          clear * - hL1 hUk1 hgc_b hgc_c hLb0_le3 hLc0_eq2 hU_eq; omega
        have hLc_sp1 := list_split_take_drop Lc jc hjc_c
        set rb := Lb.length - k0 with hrb_def
        have hLb_sp1 := list_split_take_drop Lb rb (by clear * - hk0_b; omega)
        set X1 : Multiset ℕ := ((Lc.take jc : List ℕ) : Multiset ℕ)
        set X2 : Multiset ℕ := ((Lc.drop jc : List ℕ) : Multiset ℕ)
        set Y1 : Multiset ℕ := ((Lb.drop rb : List ℕ) : Multiset ℕ)
        set Y2 : Multiset ℕ := ((Lb.take rb : List ℕ) : Multiset ℕ)
        have hXeq : X1 + X2 = Cp := by rw [← hLc_sp.2.1]; exact hLc_sp1.1
        have hYeq : Y1 + Y2 = Bp := by rw [← hLb_sp.2.1, add_comm]; exact hLb_sp1.1
        have hc1 : X1.card + Y1.card + 1 = p := by
          dsimp only [X1, Y1]; rw [hLc_sp1.2.1, Multiset.coe_card, List.length_drop]
          clear * - hrb_def hk0_b hk0_flt hjc_def hp4; omega
        have hΔ : (Y1.sum : ℤ) - (X1.sum : ℤ) = -2 := by
          have h1 : X1.sum = minSum Lc jc := hLc_sp1.2.2
          have h2 : Y1.sum = maxSum Lb k0 := by dsimp only [Y1]; rw [Multiset.sum_coe]; rfl
          rw [h1, h2]; clear * - hL_eq; omega
        exact realizable_swap_bc (h3_w4_v4_dm2_dispatch hd_eq hp4 hpq hC_sum hB_sum
          (by rw [add_comm]; exact hBC_pq) hC_ge2 hB_ge2
          (by rw [hC_eq, hXeq]) (by rw [hB_eq, hYeq]) (hXeq.symm ▸ h3C) (hYeq.symm ▸ h3B) hc1 hΔ
          (hslice_bot Lc jc hLc_sp.1 hLc_ge2 hLc_le4 h3_Lc hjc_c)
          (hslice_top Lc jc hLc_sp.1 hLc_ge2 hLc_le4 h3_Lc hjc_c)
          (hslice_top Lb rb hLb_sp.1 hLb_ge2 hLb_le4 h3_Lb (by clear * - hrb_def hk0_b; omega))
          (hslice_bot Lb rb hLb_sp.1 hLb_ge2 hLb_le4 h3_Lb (by clear * - hrb_def hk0_b; omega)))

private lemma h3_w4_v4 {d p q s : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (h4B : 4 ∈ B) (hB_le4 : ∀ x ∈ B, x ≤ 4)
    (h4C : 4 ∈ C) (hC_le4 : ∀ y ∈ C, y ≤ 4)
    (h2_or : 2 ∈ B ∨ 2 ∈ C) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h2_or with h2B | h2C
  · exact realizable_swap_bc (h3_w4_v4_aux hd_eq hp4 hpq hC_sum hB_sum hC_gcd hB_gcd
      (by rw [add_comm]; exact hBC_pq) hC_ge2 hB_ge2 h4C hC_le4 h4B hB_le4 h2B)
  · exact h3_w4_v4_aux hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hBC_pq
      hB_ge2 hC_ge2 h4B hB_le4 h4C hC_le4 h2C

private lemma m1_drop2_veqw_b1 {d p q s w o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ w)
    (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = w ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (_hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_b1r : 2 ∈ b1r) (ho1_mem : o1 ∈ b1r.erase 2 + c1r) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    {k0 : ℕ} (hk0_lo : (p - 3) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 3))
    (hLk0 : (w : ℤ) - 1 ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ))
    (hUk1 : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (w : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_b; omega
  have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos :=
    head_golden_crossing hLb_sort hk0_b
  have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
    have h := head_golden_crossing hLc_sort (k := jc - 1) (by clear * - hjc_pos hjc_le; omega)
    rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
  have hLb0_le : Lb[0]'hLb_pos ≤ w := hLb_le _ (List.getElem_mem hLb_pos)
  have hLc0_le : Lc[0]'hLc_pos ≤ w := hLc_le _ (List.getElem_mem hLc_pos)
  rw [show p - 3 - (k0 + 1) = jc - 1 by clear * - hk0_f hjc_def; omega] at hUk1
  have hLb_sp := list_split_take_drop Lb (k0 + 1) (by clear * - hk0_b; omega)
  set r_c : ℕ := Lc.length - (jc - 1) with hr_c_def
  have hr_c_pos : 1 ≤ r_c := by clear * - hjc_pos hjc_le hr_c_def; omega
  have hr_c_le : r_c ≤ Lc.length := by clear * - hjc_le hr_c_def; omega
  have hLc_td : Lc.take r_c ++ Lc.drop r_c = Lc := List.take_append_drop r_c Lc
  have htake_ne : Lc.take r_c ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left hr_c_le] at this
    simp at this; clear * - hr_c_pos this; omega
  have htake_hd : (Lc.take r_c).head htake_ne = Lc[0]'hLc_pos := by
    rw [List.head_eq_getElem_zero, List.getElem_take]
  have hLc_split_ms :
      ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)) +
      (((Lc.take r_c).tail : List ℕ) : Multiset ℕ) = (Lc : Multiset ℕ) := by
    have hcons : Lc[0]'hLc_pos :: (Lc.take r_c).tail = Lc.take r_c := by
      rw [← htake_hd, List.cons_head_tail]
    have h1 : ((Lc.take r_c : List ℕ) : Multiset ℕ) + ((Lc.drop r_c : List ℕ) : Multiset ℕ) =
        (Lc : Multiset ℕ) := by rw [Multiset.coe_add, hLc_td]
    rw [← hcons, multiset_coe_cons_eq] at h1
    rw [← h1]; simp only [← Multiset.singleton_add]; abel
  set B1 : Multiset ℕ := b1r.erase 2 + ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ)
  set B2 : Multiset ℕ := 2 ::ₘ (b2r + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ))
  set C1 : Multiset ℕ := c1r + ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ))
  set C2 : Multiset ℕ := c2r + (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)
  have hB12 : B1 + B2 = b1r + b2r + (Lb : Multiset ℕ) := by
    have h2e : 2 ::ₘ b1r.erase 2 = b1r := Multiset.cons_erase h2_b1r
    calc B1 + B2
        = (2 ::ₘ b1r.erase 2) + b2r + (((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
            ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)) := by
          dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
      _ = b1r + b2r + (Lb : Multiset ℕ) := by rw [h2e, hLb_sp.1]
  have hC12 : C1 + C2 = c1r + c2r + (Lc : Multiset ℕ) := by
    dsimp only [C1, C2]; rw [← hLc_split_ms]; abel
  have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, hB12]
  have hC_eq' : C = w ::ₘ (C1 + C2) := by rw [hC_eq, hC12]
  have hb1r_pos : 1 ≤ b1r.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h2_b1r)
  have hB1_card : B1.card = b1r.card - 1 + (k0 + 1) := by
    dsimp only [B1]; rw [Multiset.card_add, Multiset.card_erase_of_mem h2_b1r, Nat.pred_eq_sub_one, hLb_sp.2.1]
  have hC1_card : C1.card = c1r.card + 1 + (jc - 1) := by
    dsimp only [C1]; rw [Multiset.card_add, Multiset.card_cons, Multiset.coe_card, List.length_drop]
    clear * - hr_c_def hr_c_le hjc_pos hjc_le; omega
  have hcard1 : B1.card + C1.card + 1 = p := by
    clear * - hB1_card hC1_card hc1r hb1r_pos hp4 hk0_f hjc_def hjc_pos; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have h1 : B.card = 1 + (B1.card + B2.card) := by
      rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (C1.card + C2.card) := by
      rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hcard1; omega
  have hB1_sum : B1.sum = b1r.sum - 2 + minSum Lb (k0 + 1) := by
    have h2e : 2 + (b1r.erase 2).sum = b1r.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase h2_b1r); simpa [Multiset.sum_cons] using this
    dsimp only [B1]; rw [Multiset.sum_add, hLb_sp.2.2]; clear * - h2e; omega
  have hC1_sum : C1.sum = c1r.sum + Lc[0]'hLc_pos + maxSum Lc (jc - 1) := by
    dsimp only [C1]; rw [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_coe]
    change c1r.sum + (Lc[0]'hLc_pos + maxSum Lc (jc - 1)) = _; omega
  have hb1r_sum_ge2 : 2 ≤ b1r.sum := Multiset.le_sum_of_mem h2_b1r
  set Δ' : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ)
  have hΔ'_lo : 1 ≤ Δ' := by
    dsimp only [Δ']; clear * - hB1_sum hC1_sum hb1r_sum_ge2 hLk0 hgc_b hgc_c hLb0_le; omega
  have hΔ'_hi : Δ' ≤ 3 := by
    dsimp only [Δ']; clear * - hB1_sum hC1_sum hb1r_sum_ge2 hUk1 hLc0_le; omega
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : B1.sum + B2.sum = C1.sum + C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by
      simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by
      simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hsub2 : b2r + c2r ≤ B2 + C2 := by
    dsimp only [B2, C2]
    calc b2r + c2r ≤ (b2r + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)) +
            (c2r + (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)) := add_le_add le_self_add le_self_add
      _ ≤ _ := add_le_add (Multiset.le_cons_self _ _) le_rfl
  have hsafe2 : ∃ r1 r2, r1 ∈ B2 + C2 ∧ r2 ∈ B2 + C2 ∧
      ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B2 + C2 :=
    ⟨2, o2, Multiset.mem_of_le hsub2 h2_p2, Multiset.mem_of_le hsub2 ho2_mem,
      coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
  have ho1_B1C1 : o1 ∈ B1 + C1 :=
    Multiset.mem_of_le (add_le_add le_self_add le_self_add) ho1_mem
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  rcases choose_w1_v1_ne (wg := w) (vg := w) (Δ := Δ')
      (by clear * - hw5; omega) (by clear * - hw5; omega)
      (by clear * - hw5 hΔ'_lo; omega) (by clear * - hw5 hΔ'_hi; omega)
      (by clear * - hΔ'_lo; omega) (by clear * - hΔ'_lo; omega) with
      ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
  have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
  have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
  have ht2 := edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm (Or.inl ⟨hne2, hsafe2⟩)
  have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    by_cases h1 : Δ' = 1
    · exact edgeAt_of_diff_one_or_empty hw1 hv1 (by clear * - hdiff h1; omega)
        hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
    · by_cases h2 : Δ' = 2
      · have habs2 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 2 := by clear * - hdiff h2; omega
        exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
          (by rw [habs2]; exact Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem ho1_B1C1) (coprime_two_of_odd ho1_odd)
      · have h3 : Δ' = 3 := by clear * - hΔ'_lo hΔ'_hi h1 h2; omega
        have habs3 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 3 := by clear * - hdiff h3; omega
        by_cases hall3 : ∀ x ∈ B1 + C1, 3 ∣ x
        · have hLc0_eq_w : Lc[0]'hLc_pos = w := by
            dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hb1r_sum_ge2 hUk1 hLc0_le; omega
          have hLb0_ge : w - 2 ≤ Lb[0]'hLb_pos := by
            dsimp only [Δ'] at h3
            clear * - h3 hB1_sum hC1_sum hb1r_sum_ge2 hLk0 hUk1 hgc_b hgc_c hLc0_eq_w; omega
          have hw_mem_C1 : w ∈ B1 + C1 := by
            rw [← hLc0_eq_w]
            exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
          have hw6 : 6 ≤ w := by rcases hall3 w hw_mem_C1 with ⟨m, hm⟩; clear * - hw5 hm; omega
          have hcard_er : (b1r.erase 2 + c1r).card = 1 := by
            rw [Multiset.card_add, Multiset.card_erase_of_mem h2_b1r, Nat.pred_eq_sub_one]
            clear * - hc1r hb1r_pos; omega
          have h1_eq : b1r.erase 2 + c1r = {o1} := by
            rcases Multiset.card_eq_one.mp hcard_er with ⟨u, hu⟩
            have : o1 = u := by have := ho1_mem; rw [hu, Multiset.mem_singleton] at this; exact this
            rwa [this]
          have hrest_ge6 : ∀ x ∈ ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
              ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)), 6 ≤ x := by
            intro x hx
            have h3x : 3 ∣ x := hall3 x (Multiset.mem_of_le (add_le_add le_add_self le_add_self) hx)
            rcases Multiset.mem_add.mp hx with hxb | hxc
            · rcases List.getElem_of_mem (List.mem_of_mem_take (Multiset.mem_coe.mp hxb)) with ⟨i, hi, rfl⟩
              have hge0 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
              rcases h3x with ⟨m, hm⟩; clear * - hLb0_ge hge0 hw6 hm; omega
            · rcases Multiset.mem_cons.mp hxc with rfl | hxc'
              · clear * - hLc0_eq_w hw6; omega
              · rcases List.getElem_of_mem (List.mem_of_mem_drop (Multiset.mem_coe.mp hxc')) with ⟨i, hi, rfl⟩
                have hge0 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
                clear * - hLc0_eq_w hge0 hw6; omega
          have ho1_ge3 : 3 ≤ o1 := by
            have h2o : 2 ≤ o1 := by
              rcases Multiset.mem_add.mp ho1_B1C1 with h | h
              · exact hB1_ge2 o1 h
              · exact hC1_ge2 o1 h
            rcases hall3 o1 ho1_B1C1 with ⟨m, hm⟩; clear * - h2o hm; omega
          have hsum_ge : 6 * (B1.card + C1.card) ≤ B1.sum + C1.sum + 3 := by
            set R := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
              ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ))
            have hBC1_eq : B1 + C1 = o1 ::ₘ R := by
              have hsplit : B1 + C1 = (b1r.erase 2 + c1r) + R := by dsimp only [B1, C1, R]; abel
              rw [hsplit, h1_eq, Multiset.singleton_add]
            have hR_sum : R.card * 6 ≤ R.sum := multiset_sum_ge_mul_card hrest_ge6
            have hcs : B1.card + C1.card = R.card + 1 := by
              have := congrArg Multiset.card hBC1_eq; simpa [Multiset.card_add, Multiset.card_cons] using this
            have hss : B1.sum + C1.sum = o1 + R.sum := by
              have := congrArg Multiset.sum hBC1_eq; simpa [Multiset.sum_add, Multiset.sum_cons] using this
            clear * - hR_sum hcs hss ho1_ge3; omega
          have hbound3 : 3 * (B1.card + C1.card) ≤ max B1.sum C1.sum := by
            have hC_eq_B3 : C1.sum = B1.sum + 3 := by dsimp only [Δ'] at h3; clear * - h3; omega
            clear * - hsum_ge hC_eq_B3; omega
          exact edgeAt_of_mem_r_ge_or_empty hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
            rfl hbal1.symm (by rw [habs3]; exact Multiset.mem_cons_self _ _) hbound3
        · push Not at hall3
          rcases hall3 with ⟨u, hu_mem, hu_ndvd⟩
          exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
            (by rw [habs3]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hu_mem)
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu_ndvd)
  exact glue_2edge_driver hd_eq hB_eq' hC_eq' hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
    hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

private lemma m1_drop2_veqw_c1 {d p q s w o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ w)
    (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = w ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (_hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_c1r : 2 ∈ c1r) (ho1_mem : o1 ∈ b1r + c1r.erase 2) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    {k0 : ℕ} (hk0_lo : (p - 3) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 3))
    (hLk0 : (w : ℤ) - 1 ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ))
    (hUk1 : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (w : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_b; omega
  have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos :=
    head_golden_crossing hLb_sort hk0_b
  have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
    have h := head_golden_crossing hLc_sort (k := jc - 1) (by clear * - hjc_pos hjc_le; omega)
    rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
  have hLb0_le : Lb[0]'hLb_pos ≤ w := hLb_le _ (List.getElem_mem hLb_pos)
  have hLc0_le : Lc[0]'hLc_pos ≤ w := hLc_le _ (List.getElem_mem hLc_pos)
  rw [show p - 3 - (k0 + 1) = jc - 1 by clear * - hk0_f hjc_def; omega] at hUk1
  have hLc_sp := list_split_take_drop Lc jc hjc_le
  set r_b : ℕ := Lb.length - k0 with hr_b_def
  have hr_b_pos : 1 ≤ r_b := by clear * - hk0_b hr_b_def; omega
  have hr_b_le : r_b ≤ Lb.length := by clear * - hk0_b hr_b_def; omega
  have hLb_td : Lb.take r_b ++ Lb.drop r_b = Lb := List.take_append_drop r_b Lb
  have htake_ne : Lb.take r_b ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left hr_b_le] at this
    simp at this; clear * - hr_b_pos this; omega
  have htake_hd : (Lb.take r_b).head htake_ne = Lb[0]'hLb_pos := by
    rw [List.head_eq_getElem_zero, List.getElem_take]
  have hLb_split_ms :
      ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
      (((Lb.take r_b).tail : List ℕ) : Multiset ℕ) = (Lb : Multiset ℕ) := by
    have hcons : Lb[0]'hLb_pos :: (Lb.take r_b).tail = Lb.take r_b := by
      rw [← htake_hd, List.cons_head_tail]
    have h1 : ((Lb.take r_b : List ℕ) : Multiset ℕ) + ((Lb.drop r_b : List ℕ) : Multiset ℕ) =
        (Lb : Multiset ℕ) := by rw [Multiset.coe_add, hLb_td]
    rw [← hcons, multiset_coe_cons_eq] at h1
    rw [← h1]; simp only [← Multiset.singleton_add]; abel
  set B1 : Multiset ℕ := b1r + ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ))
  set B2 : Multiset ℕ := b2r + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ)
  set C1 : Multiset ℕ := c1r.erase 2 + ((Lc.take jc : List ℕ) : Multiset ℕ)
  set C2 : Multiset ℕ := 2 ::ₘ (c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ))
  have hB12 : B1 + B2 = b1r + b2r + (Lb : Multiset ℕ) := by
    dsimp only [B1, B2]; rw [← hLb_split_ms]; abel
  have hC12 : C1 + C2 = c1r + c2r + (Lc : Multiset ℕ) := by
    have h2e : 2 ::ₘ c1r.erase 2 = c1r := Multiset.cons_erase h2_c1r
    calc C1 + C2
        = (2 ::ₘ c1r.erase 2) + c2r + (((Lc.take jc : List ℕ) : Multiset ℕ) +
            ((Lc.drop jc : List ℕ) : Multiset ℕ)) := by
          dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
      _ = c1r + c2r + (Lc : Multiset ℕ) := by rw [h2e, hLc_sp.1]
  have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, hB12]
  have hC_eq' : C = w ::ₘ (C1 + C2) := by rw [hC_eq, hC12]
  have hc1r_pos : 1 ≤ c1r.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h2_c1r)
  have hB1_card : B1.card = b1r.card + 1 + k0 := by
    dsimp only [B1]; rw [Multiset.card_add, Multiset.card_cons, Multiset.coe_card, List.length_drop]
    clear * - hr_b_def hr_b_le hk0_b; omega
  have hC1_card : C1.card = c1r.card - 1 + jc := by
    dsimp only [C1]; rw [Multiset.card_add, Multiset.card_erase_of_mem h2_c1r, Nat.pred_eq_sub_one, hLc_sp.2.1]
  have hcard1 : B1.card + C1.card + 1 = p := by
    clear * - hB1_card hC1_card hc1r hc1r_pos hp4 hk0_f hjc_def; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have h1 : B.card = 1 + (B1.card + B2.card) := by
      rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (C1.card + C2.card) := by
      rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hcard1; omega
  have hB1_sum : B1.sum = b1r.sum + Lb[0]'hLb_pos + maxSum Lb k0 := by
    dsimp only [B1]; rw [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_coe]
    change b1r.sum + (Lb[0]'hLb_pos + maxSum Lb k0) = _; omega
  have hC1_sum : C1.sum = c1r.sum - 2 + minSum Lc jc := by
    have h2e : 2 + (c1r.erase 2).sum = c1r.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase h2_c1r); simpa [Multiset.sum_cons] using this
    dsimp only [C1]; rw [Multiset.sum_add, hLc_sp.2.2]; clear * - h2e; omega
  have hc1r_sum_ge2 : 2 ≤ c1r.sum := Multiset.le_sum_of_mem h2_c1r
  set Δ' : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ)
  have hΔ'_lo : -3 ≤ Δ' := by
    dsimp only [Δ']; clear * - hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_le; omega
  have hΔ'_hi : Δ' ≤ -1 := by
    dsimp only [Δ']; clear * - hB1_sum hC1_sum hc1r_sum_ge2 hUk1 hgc_b hgc_c hLc0_le; omega
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : B1.sum + B2.sum = C1.sum + C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by
      simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by
      simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hsub2 : b2r + c2r ≤ B2 + C2 := by
    dsimp only [B2, C2]
    calc b2r + c2r ≤ (b2r + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ)) +
            (c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ)) := add_le_add le_self_add le_self_add
      _ ≤ _ := add_le_add le_rfl (Multiset.le_cons_self _ _)
  have hsafe2 : ∃ r1 r2, r1 ∈ B2 + C2 ∧ r2 ∈ B2 + C2 ∧
      ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B2 + C2 :=
    ⟨2, o2, Multiset.mem_of_le hsub2 h2_p2, Multiset.mem_of_le hsub2 ho2_mem,
      coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
  have ho1_B1C1 : o1 ∈ B1 + C1 :=
    Multiset.mem_of_le (add_le_add le_self_add le_self_add) ho1_mem
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  rcases choose_w1_v1_ne (wg := w) (vg := w) (Δ := Δ')
      (by clear * - hw5; omega) (by clear * - hw5; omega)
      (by clear * - hw5 hΔ'_lo; omega) (by clear * - hw5 hΔ'_hi; omega)
      (by clear * - hΔ'_hi; omega) (by clear * - hΔ'_hi; omega) with
      ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
  have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
  have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
  have ht2 := edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm (Or.inl ⟨hne2, hsafe2⟩)
  have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    by_cases h1 : Δ' = -1
    · exact edgeAt_of_diff_one_or_empty hw1 hv1 (by clear * - hdiff h1; omega)
        hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
    · by_cases h2 : Δ' = -2
      · have habs2 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 2 := by clear * - hdiff h2; omega
        exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
          (by rw [habs2]; exact Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem ho1_B1C1) (coprime_two_of_odd ho1_odd)
      · have h3 : Δ' = -3 := by clear * - hΔ'_lo hΔ'_hi h1 h2; omega
        have habs3 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 3 := by clear * - hdiff h3; omega
        by_cases hall3 : ∀ x ∈ B1 + C1, 3 ∣ x
        · have hLb0_eq_w : Lb[0]'hLb_pos = w := by
            dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_le; omega
          have hLc0_ge : w - 2 ≤ Lc[0]'hLc_pos := by
            dsimp only [Δ'] at h3
            clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hUk1 hgc_b hgc_c hLb0_eq_w; omega
          have hw_mem_B1 : w ∈ B1 + C1 := by
            rw [← hLb0_eq_w]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
          have hw6 : 6 ≤ w := by rcases hall3 w hw_mem_B1 with ⟨m, hm⟩; clear * - hw5 hm; omega
          have hcard_er : (b1r + c1r.erase 2).card = 1 := by
            rw [Multiset.card_add, Multiset.card_erase_of_mem h2_c1r, Nat.pred_eq_sub_one]
            clear * - hc1r hc1r_pos; omega
          have h1_eq : b1r + c1r.erase 2 = {o1} := by
            rcases Multiset.card_eq_one.mp hcard_er with ⟨u, hu⟩
            have : o1 = u := by have := ho1_mem; rw [hu, Multiset.mem_singleton] at this; exact this
            rwa [this]
          have hrest_ge6 : ∀ x ∈ ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
              ((Lc.take jc : List ℕ) : Multiset ℕ), 6 ≤ x := by
            intro x hx
            have h3x : 3 ∣ x := hall3 x (Multiset.mem_of_le (add_le_add le_add_self le_add_self) hx)
            rcases Multiset.mem_add.mp hx with hxb | hxc
            · rcases Multiset.mem_cons.mp hxb with rfl | hxb'
              · clear * - hLb0_eq_w hw6; omega
              · rcases List.getElem_of_mem (List.mem_of_mem_drop (Multiset.mem_coe.mp hxb')) with ⟨i, hi, rfl⟩
                have hge0 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
                clear * - hLb0_eq_w hge0 hw6; omega
            · rcases List.getElem_of_mem (List.mem_of_mem_take (Multiset.mem_coe.mp hxc)) with ⟨i, hi, rfl⟩
              have hge0 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
              rcases h3x with ⟨m, hm⟩; clear * - hLc0_ge hge0 hw6 hm; omega
          have ho1_ge3 : 3 ≤ o1 := by
            have h2o : 2 ≤ o1 := by
              rcases Multiset.mem_add.mp ho1_B1C1 with h | h
              · exact hB1_ge2 o1 h
              · exact hC1_ge2 o1 h
            rcases hall3 o1 ho1_B1C1 with ⟨m, hm⟩; clear * - h2o hm; omega
          have hsum_ge : 6 * (B1.card + C1.card) ≤ B1.sum + C1.sum + 3 := by
            set R := ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
              ((Lc.take jc : List ℕ) : Multiset ℕ)
            have hBC1_eq : B1 + C1 = o1 ::ₘ R := by
              have hsplit : B1 + C1 = (b1r + c1r.erase 2) + R := by dsimp only [B1, C1, R]; abel
              rw [hsplit, h1_eq, Multiset.singleton_add]
            have hR_sum : R.card * 6 ≤ R.sum := multiset_sum_ge_mul_card hrest_ge6
            have hcs : B1.card + C1.card = R.card + 1 := by
              have := congrArg Multiset.card hBC1_eq; simpa [Multiset.card_add, Multiset.card_cons] using this
            have hss : B1.sum + C1.sum = o1 + R.sum := by
              have := congrArg Multiset.sum hBC1_eq; simpa [Multiset.sum_add, Multiset.sum_cons] using this
            clear * - hR_sum hcs hss ho1_ge3; omega
          have hbound3 : 3 * (B1.card + C1.card) ≤ max B1.sum C1.sum := by
            have hB_eq_C3 : B1.sum = C1.sum + 3 := by dsimp only [Δ'] at h3; clear * - h3; omega
            clear * - hsum_ge hB_eq_C3; omega
          exact edgeAt_of_mem_r_ge_or_empty hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
            rfl hbal1.symm (by rw [habs3]; exact Multiset.mem_cons_self _ _) hbound3
        · push Not at hall3
          rcases hall3 with ⟨u, hu_mem, hu_ndvd⟩
          exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
            (by rw [habs3]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hu_mem)
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu_ndvd)
  exact glue_2edge_driver hd_eq hB_eq' hC_eq' hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
    hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

/-- Constant-tail resolver for `5 ≤ v = w` tie-0: `B = w ::ₘ 2^a`, `C = w ::ₘ c0^c` (`c0` odd `≥ 3`),
    with balanced split `2*k0 = c0*j0`, `k0 + j0 = p - 1`, `2*(a - k0) = c0*(c - j0)`. -/

private lemma veqw_tie0_const_c0 {d p q s w c0 k0 j0 a c : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw5 : 5 ≤ w) (hc0_odd : Odd c0) (hc0_ge3 : 3 ≤ c0) (hc0_le : c0 ≤ w)
    (hB_eq : B = w ::ₘ Multiset.replicate a 2)
    (hC_eq : C = w ::ₘ Multiset.replicate c c0)
    (hk0_le : k0 ≤ a) (hj0_le : j0 ≤ c)
    (hcard1 : k0 + j0 + 1 = p) (hcard2 : (a - k0) + (c - j0) + 1 = q)
    (hbal1 : 2 * k0 = c0 * j0) (hbal2 : 2 * (a - k0) = c0 * (c - j0)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc0_lt_w : c0 < w := by
    have hne : c0 ≠ w := by
      intro heq; subst heq
      have hdvd : c0 ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
        rw [hC_eq] at hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · exact dvd_refl _
        · rw [(Multiset.mem_replicate.mp hy').2])
      rw [hC_gcd] at hdvd; have := Nat.le_of_dvd Nat.one_pos hdvd; clear * - this hw5; omega
    clear * - hc0_le hne; omega
  -- Since c0 is odd and 2*k0 = c0*j0 with k0 + j0 ≥ 3: j0 ≥ 2 (even) and k0 ≥ 3! Same for c - j0, a - k0!
  have hj0_ge2 : 2 ≤ j0 := by
    rcases hc0_odd with ⟨m, rfl⟩
    have hne0 : j0 ≠ 0 := by intro h0; rw [h0] at hbal1 hcard1; simp at hbal1 hcard1; clear * - hbal1 hcard1 hp4; omega
    have hne1 : j0 ≠ 1 := by intro h1; rw [h1] at hbal1; simp at hbal1; clear * - hbal1; omega
    clear * - hne0 hne1; omega
  have hcj0_ge2 : 2 ≤ c - j0 := by
    rcases hc0_odd with ⟨m, rfl⟩
    have hne0 : c - j0 ≠ 0 := by intro h0; rw [h0] at hbal2 hcard2; simp at hbal2 hcard2; clear * - hbal2 hcard2 hp4 hpq; omega
    have hne1 : c - j0 ≠ 1 := by intro h1; rw [h1] at hbal2; simp at hbal2; clear * - hbal2; omega
    clear * - hne0 hne1; omega
  have hk0_ge3 : 3 ≤ k0 := by
    have h1 : 3 * 2 ≤ c0 * j0 := Nat.mul_le_mul hc0_ge3 hj0_ge2
    clear * - h1 hbal1; omega
  have hak0_ge3 : 3 ≤ a - k0 := by
    have h1 : 3 * 2 ≤ c0 * (c - j0) := Nat.mul_le_mul hc0_ge3 hcj0_ge2
    clear * - h1 hbal2; omega
  by_cases hc0_5 : 5 ≤ c0
  · -- Alt-glue at (w, c0) with Δ = w - c0, w1 = w - 3, v1 = c0 - 3, w2 = v2 = 3 (tie with 2 ∈ B2)!
    set B1 := Multiset.replicate k0 2; set B2 := Multiset.replicate (a - k0) 2
    set C1 := w ::ₘ Multiset.replicate (j0 - 1) c0; set C2 := Multiset.replicate (c - j0) c0
    have hB_g : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq]; dsimp only [B1, B2]; rw [← Multiset.replicate_add, Nat.add_sub_of_le hk0_le]
    have hC_g : C = c0 ::ₘ (C1 + C2) := by
      rw [hC_eq]; dsimp only [C1, C2]
      have hcr : Multiset.replicate c c0 = c0 ::ₘ (Multiset.replicate (j0 - 1) c0 + Multiset.replicate (c - j0) c0) := by
        rw [← Multiset.replicate_add, show (j0 - 1) + (c - j0) = c - 1 by clear * - hj0_ge2 hj0_le; omega]
        conv_lhs => rw [show c = (c - 1) + 1 by clear * - hj0_ge2 hj0_le; omega, Multiset.replicate_succ]
      rw [hcr]; simp only [← Multiset.singleton_add]; abel
    have hcard1' : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]; simp; clear * - hcard1 hj0_ge2; omega
    have hcard2' : B2.card + C2.card + 1 = q := by
      dsimp only [B2, C2]; simp; clear * - hcard2; omega
    have hΔ : (C1.sum : ℤ) - (B1.sum : ℤ) = (w : ℤ) - (c0 : ℤ) := by
      have h1 : B1.sum = 2 * k0 := by dsimp only [B1]; simp; ring
      have h2 : C1.sum = w + (j0 - 1) * c0 := by dsimp only [C1]; simp
      have h3 : (j0 - 1) * c0 + c0 = c0 * j0 := by
        rw [Nat.mul_comm c0 j0, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by clear * - hj0_ge2; omega)]
      clear * - h1 h2 h3 hbal1; omega
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk0_ge3; omega, rfl⟩))
    have hc0_1 : c0 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
      (Multiset.mem_replicate.mpr ⟨by clear * - hj0_ge2; omega, rfl⟩)))
    have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hak0_ge3; omega, rfl⟩))
    have hc0_2 : c0 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hcj0_ge2; omega, rfl⟩))
    exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (by clear * - hw5; omega) (by clear * - hc0_5; omega) (le_of_lt hc0_lt_w)
      hB_g hC_g hcard1' hcard2' (by clear * - hΔ hc0_5 hc0_lt_w; omega) (by clear * - hΔ hc0_5; omega)
      ⟨2, c0, h2_1, hc0_1, coprime_to_no_div_pair (coprime_two_of_odd hc0_odd)⟩
      ⟨2, c0, h2_2, hc0_2, coprime_to_no_div_pair (coprime_two_of_odd hc0_odd)⟩
      (Or.inl (by clear * - hΔ hc0_lt_w; omega)) (Or.inr ⟨by clear * - hc0_5; omega, hc0_lt_w, h2_2⟩)
  · -- c0 = 3! Since B = (w, 2^a) and B.gcd = 1, w is odd, so w = 5 or w ≥ 7!
    have hc0_eq3 : c0 = 3 := by rcases hc0_odd with ⟨m, rfl⟩; clear * - hc0_ge3 hc0_5; omega
    subst hc0_eq3
    have hw_odd : Odd w := by
      by_contra hnot
      have hw_ev : Even w := Nat.not_odd_iff_even.mp hnot
      have hd2 : 2 ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
        rw [hB_eq] at hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact even_iff_two_dvd.mp hw_ev
        · rw [(Multiset.mem_replicate.mp hx').2])
      rw [hB_gcd] at hd2; have := Nat.le_of_dvd Nat.one_pos hd2; clear * - this; omega
    by_cases hw7 : 7 ≤ w
    · -- Shift k0 -> k0 - 1: Δ = +5 ∈ [1, w - 2]!
      set B1 := Multiset.replicate (k0 - 1) 2; set B2 := Multiset.replicate (a - k0 + 1) 2
      set C1 := Multiset.replicate (j0 + 1) 3; set C2 := Multiset.replicate (c - j0 - 1) 3
      have hB_g : B = w ::ₘ (B1 + B2) := by
        rw [hB_eq]; dsimp only [B1, B2]; rw [← Multiset.replicate_add]
        congr 2; clear * - hk0_ge3 hk0_le; omega
      have hC_g : C = w ::ₘ (C1 + C2) := by
        rw [hC_eq]; dsimp only [C1, C2]; rw [← Multiset.replicate_add]
        congr 2; clear * - hj0_le hcj0_ge2; omega
      have hcard1' : B1.card + C1.card + 1 = p := by dsimp only [B1, C1]; simp; clear * - hcard1 hk0_ge3; omega
      have hcard2' : B2.card + C2.card + 1 = q := by dsimp only [B2, C2]; simp; clear * - hcard2 hcj0_ge2; omega
      have hΔ : (C1.sum : ℤ) - (B1.sum : ℤ) = 5 := by
        have h1 : B1.sum = 2 * (k0 - 1) := by dsimp only [B1]; simp; ring
        have h2 : C1.sum = 3 * (j0 + 1) := by dsimp only [C1]; simp; ring
        clear * - h1 h2 hbal1 hk0_ge3; omega
      have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk0_ge3; omega, rfl⟩))
      have h3_1 : 3 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩))
      have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩))
      have h3_2 : 3 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hcj0_ge2; omega, rfl⟩))
      exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
        (by clear * - hw7; omega) (by clear * - hw7; omega) le_rfl
        hB_g hC_g hcard1' hcard2' (by clear * - hΔ hw7; omega) (by clear * - hΔ hw7; omega)
        ⟨2, 3, h2_1, h3_1, coprime_to_no_div_pair (coprime_two_of_odd ⟨1, by decide⟩)⟩
        ⟨2, 3, h2_2, h3_2, coprime_to_no_div_pair (coprime_two_of_odd ⟨1, by decide⟩)⟩
        (Or.inl (by clear * - hΔ; omega)) (Or.inl (by clear * - hΔ; omega))
    · -- w = 5: C_4([2, 2], [2, 2]) on swapped (C, B) with w1 = w2 = 1!
      have hw_eq5 : w = 5 := by rcases hw_odd with ⟨m, rfl⟩; clear * - hw5 hw7; omega
      subst hw_eq5
      set B1 := 5 ::ₘ Multiset.replicate (j0 - 2) 3; set B2 := Multiset.replicate (c - j0) 3
      set C1 := Multiset.replicate k0 2; set C2 := 5 ::ₘ Multiset.replicate (a - k0 - 2) 2
      have hC_g : C = (2 + 1) ::ₘ (2 + 1) ::ₘ (B1 + B2) := by
        rw [hC_eq]; dsimp only [B1, B2]
        have hcr : Multiset.replicate c 3 = 3 ::ₘ 3 ::ₘ (Multiset.replicate (j0 - 2) 3 + Multiset.replicate (c - j0) 3) := by
          rw [← Multiset.replicate_add, show (j0 - 2) + (c - j0) = c - 2 by clear * - hj0_ge2 hj0_le; omega]
          conv_lhs => rw [show c = (c - 2) + 1 + 1 by clear * - hj0_ge2 hj0_le; omega,
            Multiset.replicate_succ, Multiset.replicate_succ]
        rw [hcr]; simp only [← Multiset.singleton_add]; abel
      have hB_g : B = 2 ::ₘ 2 ::ₘ (C1 + C2) := by
        rw [hB_eq]; dsimp only [C1, C2]
        have har : Multiset.replicate a 2 = 2 ::ₘ 2 ::ₘ (Multiset.replicate k0 2 + Multiset.replicate (a - k0 - 2) 2) := by
          rw [← Multiset.replicate_add, show k0 + (a - k0 - 2) = a - 2 by clear * - hak0_ge3 hk0_le; omega]
          conv_lhs => rw [show a = (a - 2) + 1 + 1 by clear * - hak0_ge3 hk0_le; omega,
            Multiset.replicate_succ, Multiset.replicate_succ]
        rw [har]; simp only [← Multiset.singleton_add]; abel
      have hbal1' : 1 + B1.sum = C1.sum := by
        have h1 : B1.sum = 5 + 3 * (j0 - 2) := by dsimp only [B1]; simp; ring
        have h2 : C1.sum = 2 * k0 := by dsimp only [C1]; simp; ring
        clear * - h1 h2 hbal1 hj0_ge2; omega
      have hbal2' : 1 + B2.sum = C2.sum := by
        have h1 : B2.sum = 3 * (c - j0) := by dsimp only [B2]; simp; ring
        have h2 : C2.sum = 5 + 2 * (a - k0 - 2) := by dsimp only [C2]; simp; ring
        clear * - h1 h2 hbal2 hak0_ge3; omega
      have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
        hC_ge2 x (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
      have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
        hC_ge2 x (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx))))
      have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
        hB_ge2 y (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
      have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
        hB_ge2 y (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
      have hC1_ne : C1 ≠ 0 := by intro h0; have := congrArg Multiset.sum h0; rw [Multiset.sum_zero] at this; clear * - hbal1' this; omega
      have hC2_ne : C2 ≠ 0 := by intro h0; have := congrArg Multiset.sum h0; rw [Multiset.sum_zero] at this; clear * - hbal2' this; omega
      have h1_le : B1.card + C1.card ≤ C1.sum := by
        have h1 := multiset_sum_ge_mul_card hB1_ge2; have h2 := multiset_sum_ge_mul_card hC1_ge2
        clear * - h1 h2 hbal1'; omega
      have h2_le : B2.card + C2.card ≤ C2.sum := by
        have h1 := multiset_sum_ge_mul_card hB2_ge2; have h2 := multiset_sum_ge_mul_card hC2_ge2
        clear * - h1 h2 hbal2'; omega
      have hT1 : HasMultiTree C1.sum (1 ::ₘ B1) C1 :=
        universal_multiTree _ rfl Multiset.cons_ne_zero hC1_ne
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · decide
            · have h2 := hB1_ge2 x hx'; clear * - h2; omega)
          (fun y hy => by have h2 := hC1_ge2 y hy; clear * - h2; omega)
          (by rw [Multiset.sum_cons]; exact hbal1') rfl
          (by
            rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))),
              one_mul, Multiset.card_cons]
            clear * - h1_le; omega)
      have hT2 : HasMultiTree C2.sum (1 ::ₘ B2) C2 :=
        universal_multiTree _ rfl Multiset.cons_ne_zero hC2_ne
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · decide
            · have h2 := hB2_ge2 x hx'; clear * - h2; omega)
          (fun y hy => by have h2 := hC2_ge2 y hy; clear * - h2; omega)
          (by rw [Multiset.sum_cons]; exact hbal2') rfl
          (by
            rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))),
              one_mul, Multiset.card_cons]
            clear * - h2_le; omega)
      have hc1' : 2 + (B1.card + C1.card) = p := by dsimp only [B1, C1]; simp; clear * - hcard1 hj0_ge2; omega
      have hc2' : 2 + (B2.card + C2.card) = q := by dsimp only [B2, C2]; simp; clear * - hcard2 hak0_ge3; omega
      have hd12 : 2 + 2 + C1.sum + C2.sum = d := by
        have h2 : B.sum = 4 + C1.sum + C2.sum := by
          have := congrArg Multiset.sum hB_g; simp only [Multiset.sum_cons, Multiset.sum_add] at this
          clear * - this; omega
        clear * - hB_sum h2; omega
      exact realizable_swap_bc (glue_c4_two_y (by decide) (by decide) (by decide) (by decide) (by decide)
        hd_eq hd12 hC_g hB_g hc1' hc2' h1_le h2_le hT1 hT2)

private lemma veqw_tie0_swap_B {d p q s w o1 o2 : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w)
    (hw5 : 5 ≤ w)
    (hB_eq : B = w ::ₘ (B1 + B2)) (hC_eq : C = w ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hbal1 : B1.sum = C1.sum)
    (h2_1 : 2 ∈ B1 + C1) (ho1_1 : o1 ∈ B1 + C1) (ho1_odd : Odd o1)
    (h2_2 : 2 ∈ B2 + C2) (ho2_2 : o2 ∈ B2 + C2) (ho2_odd : Odd o2)
    (hsw : (∃ x ∈ B1, ∃ y ∈ B2, x ≠ y ∧ x ≠ 2 ∧ y ≠ 2) ∨
           (2 ∈ B1 ∧ ∃ b0 ∈ B2, b0 ≠ 2) ∨ (2 ∈ B2 ∧ ∃ b0 ∈ B1, b0 ≠ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbal2 : B2.sum = C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2 hbal1; omega
  have hodd_ge2_of_bal : ∀ (X Y : Multiset ℕ) (u : ℕ), X.sum = Y.sum → u ∈ X + Y → Odd u →
      2 ≤ ((X + Y).filter Odd).card := by
    intro X Y u hxy hu hu_odd
    have hpar := multiset_sum_mod2_eq_odd_card (X + Y)
    have hsum_ev : (X + Y).sum % 2 = 0 := by rw [Multiset.sum_add, hxy]; omega
    have hge1 : 1 ≤ ((X + Y).filter Odd).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu, hu_odd⟩))
    clear * - hpar hsum_ev hge1; omega
  have hodd1_ge2 : 2 ≤ ((B1 + C1).filter Odd).card := hodd_ge2_of_bal B1 C1 o1 hbal1 ho1_1 ho1_odd
  have hodd2_ge2 : 2 ≤ ((B2 + C2).filter Odd).card := hodd_ge2_of_bal B2 C2 o2 hbal2 ho2_2 ho2_odd
  have hB1_le : ∀ x ∈ B1, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_le : ∀ x ∈ B2, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hodd_after_erase : ∀ (M : Multiset ℕ) (a : ℕ), 2 ≤ (M.filter Odd).card →
      ∃ u ∈ M.erase a, Odd u := by
    intro M a h2
    have h1 : 1 ≤ ((M.erase a).filter Odd).card := by
      have hle : M.filter Odd ≤ a ::ₘ (M.erase a).filter Odd := by
        by_cases ha : a ∈ M
        · conv_lhs => rw [← Multiset.cons_erase ha]
          by_cases hao : Odd a
          · rw [Multiset.filter_cons_of_pos _ hao]
          · rw [Multiset.filter_cons_of_neg _ hao]; exact Multiset.le_cons_self _ _
        · rw [Multiset.erase_of_notMem ha]; exact Multiset.le_cons_self _ _
      have hc := Multiset.card_le_card hle; rw [Multiset.card_cons] at hc; clear * - h2 hc; omega
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp h1)
    exact ⟨u, (Multiset.mem_filter.mp hu).1, (Multiset.mem_filter.mp hu).2⟩
  rcases hsw with ⟨x, hx, y, hy, hne, hx2, hy2⟩ | ⟨h2B1, b0, hb0B2, hb0_ne2⟩ | ⟨h2B2, b0, hb0B1, hb0_ne2⟩
  · set B1' := y ::ₘ B1.erase x; set B2' := x ::ₘ B2.erase y
    have hBeq' : B = w ::ₘ (B1' + B2') := by
      calc B = w ::ₘ ((x ::ₘ B1.erase x) + (y ::ₘ B2.erase y)) := by
            rw [hB_eq, Multiset.cons_erase hx, Multiset.cons_erase hy]
        _ = w ::ₘ (B1' + B2') := by dsimp only [B1', B2']; simp only [← Multiset.singleton_add]; abel
    have hc1' : B1'.card + C1.card + 1 = p := by
      have hp1 : 1 ≤ B1.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hx)
      dsimp only [B1']; rw [Multiset.card_cons, Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]
      clear * - hcard1 hp1; omega
    have hc2' : B2'.card + C2.card + 1 = q := by
      have hp2 : 1 ≤ B2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy)
      dsimp only [B2']; rw [Multiset.card_cons, Multiset.card_erase_of_mem hy, Nat.pred_eq_sub_one]
      clear * - hcard2 hp2; omega
    have hB1'_sum : B1'.sum + x = B1.sum + y := by
      have hxs : x + (B1.erase x).sum = B1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hx); simpa [Multiset.sum_cons] using this
      dsimp only [B1']; rw [Multiset.sum_cons]; clear * - hxs; omega
    have hΔ : (C1.sum : ℤ) - (B1'.sum : ℤ) = (x : ℤ) - (y : ℤ) := by clear * - hB1'_sum hbal1; omega
    have h2_1' : 2 ∈ B1' + C1 := by
      rcases Multiset.mem_add.mp h2_1 with h | h
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hx2.symm).mpr h)))
      · exact Multiset.mem_add.mpr (Or.inr h)
    have h2_2' : 2 ∈ B2' + C2 := by
      rcases Multiset.mem_add.mp h2_2 with h | h
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hy2.symm).mpr h)))
      · exact Multiset.mem_add.mpr (Or.inr h)
    rcases hodd_after_erase (B1 + C1) x hodd1_ge2 with ⟨u1, hu1_er, hu1_odd⟩
    rcases hodd_after_erase (B2 + C2) y hodd2_ge2 with ⟨u2, hu2_er, hu2_odd⟩
    have hu1_mem : u1 ∈ B1' + C1 := by
      have hle : (B1 + C1).erase x ≤ B1' + C1 := by
        rw [Multiset.erase_add_left_pos _ hx]; dsimp only [B1']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle hu1_er
    have hu2_mem : u2 ∈ B2' + C2 := by
      have hle : (B2 + C2).erase y ≤ B2' + C2 := by
        rw [Multiset.erase_add_left_pos _ hy]; dsimp only [B2']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle hu2_er
    have hx_b := hB1_ge2 x hx; have hx_t := hB1_le x hx
    have hy_b := hB2_ge2 y hy; have hy_t := hB2_le y hy
    exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (by clear * - hw5; omega) (by clear * - hw5; omega) le_rfl
      hBeq' hC_eq hc1' hc2' (by clear * - hΔ hx_b hy_t; omega) (by clear * - hΔ hx_t hy_b; omega)
      ⟨2, u1, h2_1', hu1_mem, coprime_to_no_div_pair (coprime_two_of_odd hu1_odd)⟩
      ⟨2, u2, h2_2', hu2_mem, coprime_to_no_div_pair (coprime_two_of_odd hu2_odd)⟩
      (Or.inl (by clear * - hΔ hne; omega)) (Or.inl (by clear * - hΔ hne; omega))
  · set B1' := b0 ::ₘ B1.erase 2; set B2' := 2 ::ₘ B2.erase b0
    have hBeq' : B = w ::ₘ (B1' + B2') := by
      calc B = w ::ₘ ((2 ::ₘ B1.erase 2) + (b0 ::ₘ B2.erase b0)) := by
            rw [hB_eq, Multiset.cons_erase h2B1, Multiset.cons_erase hb0B2]
        _ = w ::ₘ (B1' + B2') := by dsimp only [B1', B2']; simp only [← Multiset.singleton_add]; abel
    have hc1' : B1'.card + C1.card + 1 = p := by
      have hp1 : 1 ≤ B1.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h2B1)
      dsimp only [B1']; rw [Multiset.card_cons, Multiset.card_erase_of_mem h2B1, Nat.pred_eq_sub_one]
      clear * - hcard1 hp1; omega
    have hc2' : B2'.card + C2.card + 1 = q := by
      have hp2 : 1 ≤ B2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hb0B2)
      dsimp only [B2']; rw [Multiset.card_cons, Multiset.card_erase_of_mem hb0B2, Nat.pred_eq_sub_one]
      clear * - hcard2 hp2; omega
    have hB1'_sum : B1'.sum + 2 = B1.sum + b0 := by
      have h2s : 2 + (B1.erase 2).sum = B1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h2B1); simpa [Multiset.sum_cons] using this
      dsimp only [B1']; rw [Multiset.sum_cons]; clear * - h2s; omega
    have hb0_ge3 : 3 ≤ b0 := by have := hB2_ge2 b0 hb0B2; clear * - this hb0_ne2; omega
    have hb0_le : b0 ≤ w := hB2_le b0 hb0B2
    have hΔ : (C1.sum : ℤ) - (B1'.sum : ℤ) = 2 - (b0 : ℤ) := by clear * - hB1'_sum hbal1; omega
    rcases choose_w1_v1_ne (wg := w) (vg := w) (Δ := 2 - (b0 : ℤ))
        (by clear * - hw5; omega) (by clear * - hw5; omega)
        (by clear * - hb0_le; omega) (by clear * - hw5 hb0_ge3; omega)
        (by clear * - hb0_ge3; omega) (by clear * - hb0_ge3; omega) with
        ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
    have hbal1' : w1 + B1'.sum = v1 + C1.sum := by clear * - hdiff hΔ; omega
    have hbal2' : w2 + B2'.sum = v2 + C2.sum := by
      have h1 : w + (B1'.sum + B2'.sum) = d := by simpa [hBeq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
      have h2 : w + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
      clear * - h1 h2 hw_eq hv_eq hbal1'; omega
    have hB1'_ge2 : ∀ x ∈ B1', 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hBeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hB2'_ge2 : ∀ x ∈ B2', 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hBeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
    have ho1_B1'C1 : o1 ∈ B1' + C1 := by
      have ho1_ne2 : o1 ≠ 2 := by rcases ho1_odd with ⟨m, rfl⟩; omega
      have hle : (B1 + C1).erase 2 ≤ B1' + C1 := by
        rw [Multiset.erase_add_left_pos _ h2B1]; dsimp only [B1']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle ((Multiset.mem_erase_of_ne ho1_ne2).mpr ho1_1)
    have hgcd1 : (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) ::ₘ (B1' + C1)).gcd = 1 := by
      set g := (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) ::ₘ (B1' + C1)).gcd
      have hd1 : g ∣ (b0 - 2) := by
        have habs : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = b0 - 2 := by clear * - hdiff hb0_ge3; omega
        rw [← habs]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hd2 : g ∣ b0 :=
        Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hd3 : g ∣ o1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem ho1_B1'C1)
      have hd_two : g ∣ 2 := by
        have hsub : b0 - (b0 - 2) = 2 := by clear * - hb0_ge3; omega
        rw [← hsub]; exact Nat.dvd_sub hd2 hd1
      exact Nat.eq_one_of_dvd_one ((coprime_two_of_odd ho1_odd) ▸ Nat.dvd_gcd hd_two hd3)
    have ht1 : HasMultiTreeEdgeAt (w1 + B1'.sum) (w1 ::ₘ B1') (v1 ::ₘ C1) w1 v1 := by
      by_cases hB0 : B1' = 0
      · exact absurd (Multiset.mem_cons_self b0 _) (hB0 ▸ Multiset.notMem_zero b0)
      · by_cases hC0 : C1 = 0
        · subst hC0
          have hv_eq' : v1 = w1 + B1'.sum := by simpa using hbal1'.symm
          rw [hv_eq']
          exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
            (fun x hx => by have := hB1'_ge2 x hx; clear * - this; omega) rfl)
        · exact hasMultiTreeEdgeAt_of_ne hw1 hv1 hne1 hB0 hC0
            (fun x hx => by have := hB1'_ge2 x hx; clear * - this; omega)
            (fun y hy => by have := hC1_ge2 y hy; clear * - this; omega)
            rfl hbal1'.symm (by rw [hgcd1, one_mul]; exact card_le_sub_min_of_ge2 hB1'_ge2 hC1_ge2 rfl hbal1'.symm)
    rcases hodd_after_erase (B2 + C2) b0 hodd2_ge2 with ⟨u2, hu2_er, hu2_odd⟩
    have hu2_mem : u2 ∈ B2' + C2 := by
      have hle : (B2 + C2).erase b0 ≤ B2' + C2 := by
        rw [Multiset.erase_add_left_pos _ hb0B2]; dsimp only [B2']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle hu2_er
    have ht2 := edgeAt_of_coprime_or_empty hw2 hv2 hne2 hB2'_ge2 hC2_ge2 (by clear * - hp4 hpq hc2'; omega)
      rfl hbal2'.symm (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      (Multiset.mem_cons_of_mem hu2_mem) (coprime_two_of_odd hu2_odd)
    exact glue_2edge_driver hd_eq hBeq' hC_eq hw_eq hv_eq hc1' hc2' hB_sum hbal1'
      hB1'_ge2 hC1_ge2 hB2'_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2
  · set B1' := 2 ::ₘ B1.erase b0; set B2' := b0 ::ₘ B2.erase 2
    have hBeq' : B = w ::ₘ (B1' + B2') := by
      calc B = w ::ₘ ((b0 ::ₘ B1.erase b0) + (2 ::ₘ B2.erase 2)) := by
            rw [hB_eq, Multiset.cons_erase hb0B1, Multiset.cons_erase h2B2]
        _ = w ::ₘ (B1' + B2') := by dsimp only [B1', B2']; simp only [← Multiset.singleton_add]; abel
    have hc1' : B1'.card + C1.card + 1 = p := by
      have hp1 : 1 ≤ B1.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hb0B1)
      dsimp only [B1']; rw [Multiset.card_cons, Multiset.card_erase_of_mem hb0B1, Nat.pred_eq_sub_one]
      clear * - hcard1 hp1; omega
    have hc2' : B2'.card + C2.card + 1 = q := by
      have hp2 : 1 ≤ B2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h2B2)
      dsimp only [B2']; rw [Multiset.card_cons, Multiset.card_erase_of_mem h2B2, Nat.pred_eq_sub_one]
      clear * - hcard2 hp2; omega
    have hB1'_sum : B1'.sum + b0 = B1.sum + 2 := by
      have hbs : b0 + (B1.erase b0).sum = B1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hb0B1); simpa [Multiset.sum_cons] using this
      dsimp only [B1']; rw [Multiset.sum_cons]; clear * - hbs; omega
    have hb0_ge3 : 3 ≤ b0 := by have := hB1_ge2 b0 hb0B1; clear * - this hb0_ne2; omega
    have hb0_le : b0 ≤ w := hB1_le b0 hb0B1
    have hΔ : (C1.sum : ℤ) - (B1'.sum : ℤ) = (b0 : ℤ) - 2 := by clear * - hB1'_sum hbal1; omega
    rcases choose_w1_v1_ne (wg := w) (vg := w) (Δ := (b0 : ℤ) - 2)
        (by clear * - hw5; omega) (by clear * - hw5; omega)
        (by clear * - hw5 hb0_ge3; omega) (by clear * - hb0_le; omega)
        (by clear * - hb0_ge3; omega) (by clear * - hb0_ge3; omega) with
        ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
    have hbal1' : w1 + B1'.sum = v1 + C1.sum := by clear * - hdiff hΔ; omega
    have hbal2' : w2 + B2'.sum = v2 + C2.sum := by
      have h1 : w + (B1'.sum + B2'.sum) = d := by simpa [hBeq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
      have h2 : w + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
      clear * - h1 h2 hw_eq hv_eq hbal1'; omega
    have hB1'_ge2 : ∀ x ∈ B1', 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hBeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hB2'_ge2 : ∀ x ∈ B2', 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hBeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
    rcases hodd_after_erase (B1 + C1) b0 hodd1_ge2 with ⟨u1, hu1_er, hu1_odd⟩
    have hu1_mem : u1 ∈ B1' + C1 := by
      have hle : (B1 + C1).erase b0 ≤ B1' + C1 := by
        rw [Multiset.erase_add_left_pos _ hb0B1]; dsimp only [B1']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle hu1_er
    have ht1 := edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1'_ge2 hC1_ge2 (by clear * - hp4 hc1'; omega)
      rfl hbal1'.symm (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      (Multiset.mem_cons_of_mem hu1_mem) (coprime_two_of_odd hu1_odd)
    have ho2_B2'C2 : o2 ∈ B2' + C2 := by
      have ho2_ne2 : o2 ≠ 2 := by rcases ho2_odd with ⟨m, rfl⟩; omega
      have hle : (B2 + C2).erase 2 ≤ B2' + C2 := by
        rw [Multiset.erase_add_left_pos _ h2B2]; dsimp only [B2']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle ((Multiset.mem_erase_of_ne ho2_ne2).mpr ho2_2)
    have hgcd2 : (Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (B2' + C2)).gcd = 1 := by
      set g := (Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (B2' + C2)).gcd
      have hd1 : g ∣ (b0 - 2) := by
        have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = b0 - 2 := by clear * - hw_eq hv_eq hdiff hb0_ge3; omega
        rw [← habs]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hd2 : g ∣ b0 :=
        Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hd3 : g ∣ o2 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem ho2_B2'C2)
      have hd_two : g ∣ 2 := by
        have hsub : b0 - (b0 - 2) = 2 := by clear * - hb0_ge3; omega
        rw [← hsub]; exact Nat.dvd_sub hd2 hd1
      exact Nat.eq_one_of_dvd_one ((coprime_two_of_odd ho2_odd) ▸ Nat.dvd_gcd hd_two hd3)
    have ht2 : HasMultiTreeEdgeAt (w2 + B2'.sum) (w2 ::ₘ B2') (v2 ::ₘ C2) w2 v2 := by
      by_cases hB0 : B2' = 0
      · exact absurd (Multiset.mem_cons_self b0 _) (hB0 ▸ Multiset.notMem_zero b0)
      · by_cases hC0 : C2 = 0
        · subst hC0
          have hv_eq' : v2 = w2 + B2'.sum := by simpa using hbal2'.symm
          rw [hv_eq']
          exact edgeAt_symm (singleton_star_edgeAt hw2 hB0
            (fun x hx => by have := hB2'_ge2 x hx; clear * - this; omega) rfl)
        · exact hasMultiTreeEdgeAt_of_ne hw2 hv2 hne2 hB0 hC0
            (fun x hx => by have := hB2'_ge2 x hx; clear * - this; omega)
            (fun y hy => by have := hC2_ge2 y hy; clear * - this; omega)
            rfl hbal2'.symm (by rw [hgcd2, one_mul]; exact card_le_sub_min_of_ge2 hB2'_ge2 hC2_ge2 rfl hbal2'.symm)
    exact glue_2edge_driver hd_eq hBeq' hC_eq hw_eq hv_eq hc1' hc2' hB_sum hbal1'
      hB1'_ge2 hC1_ge2 hB2'_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

/-- Complete parity-based resolver for `5 ≤ v = w` tie-0 (`B1.sum = C1.sum`, `B2.sum = C2.sum`,
    `2 ∈ B1 + C1`, `o1 ∈ B1 + C1` odd, `2 ∈ B2 + C2`, `o2 ∈ B2 + C2` odd). ZERO exceptions! -/

private lemma veqw_tie0_resolver {d p q s w o1 o2 : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ w)
    (hw5 : 5 ≤ w)
    (hB_eq : B = w ::ₘ (B1 + B2)) (hC_eq : C = w ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hbal1 : B1.sum = C1.sum)
    (h2_1 : 2 ∈ B1 + C1) (ho1_1 : o1 ∈ B1 + C1) (ho1_odd : Odd o1)
    (h2_2 : 2 ∈ B2 + C2) (ho2_2 : o2 ∈ B2 + C2) (ho2_odd : Odd o2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbal2 : B2.sum = C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2 hbal1; omega
  have hB1_le : ∀ x ∈ B1, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hC1_le : ∀ y ∈ C1, y ≤ w := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  by_cases hB_sw : (∃ x ∈ B1, ∃ y ∈ B2, x ≠ y ∧ x ≠ 2 ∧ y ≠ 2) ∨
      (2 ∈ B1 ∧ ∃ b0 ∈ B2, b0 ≠ 2) ∨ (2 ∈ B2 ∧ ∃ b0 ∈ B1, b0 ≠ 2)
  · exact veqw_tie0_swap_B hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hB_le hw5
      hB_eq hC_eq hcard1 hcard2 hbal1 h2_1 ho1_1 ho1_odd h2_2 ho2_2 ho2_odd hB_sw
  · by_cases hC_sw : (∃ x ∈ C1, ∃ y ∈ C2, x ≠ y ∧ x ≠ 2 ∧ y ≠ 2) ∨
        (2 ∈ C1 ∧ ∃ c0 ∈ C2, c0 ≠ 2) ∨ (2 ∈ C2 ∧ ∃ c0 ∈ C1, c0 ≠ 2)
    · exact realizable_swap_bc (veqw_tie0_swap_B hd_eq hp4 hpq hC_sum hB_sum hC_ge2 hB_ge2 hC_le hw5
        hC_eq hB_eq (by clear * - hcard1; omega) (by clear * - hcard2; omega) hbal1.symm
        (add_comm B1 C1 ▸ h2_1) (add_comm B1 C1 ▸ ho1_1) ho1_odd
        (add_comm B2 C2 ▸ h2_2) (add_comm B2 C2 ▸ ho2_2) ho2_odd hC_sw)
    · -- Neither B nor C has any swap ⇒ both B1+B2 and C1+C2 are constant!
      push Not at hB_sw hC_sw
      have hne_all : B1 ≠ 0 ∧ B2 ≠ 0 ∧ C1 ≠ 0 ∧ C2 ≠ 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h0; rw [h0, Multiset.sum_zero] at hbal1
          have hC0 : C1 = 0 := by
            by_contra hne; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
            have h1 := hC1_ge2 y hy; have h2 := Multiset.le_sum_of_mem hy; clear * - hbal1 h1 h2; omega
          rw [h0, hC0] at hcard1; simp at hcard1; clear * - hcard1 hp4; omega
        · intro h0; rw [h0, Multiset.sum_zero] at hbal2
          have hC0 : C2 = 0 := by
            by_contra hne; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
            have h1 := hC2_ge2 y hy; have h2 := Multiset.le_sum_of_mem hy; clear * - hbal2 h1 h2; omega
          rw [h0, hC0] at hcard2; simp at hcard2; clear * - hcard2 hp4 hpq; omega
        · intro h0; rw [h0, Multiset.sum_zero] at hbal1
          have hB0 : B1 = 0 := by
            by_contra hne; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
            have h1 := hB1_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - hbal1 h1 h2; omega
          rw [h0, hB0] at hcard1; simp at hcard1; clear * - hcard1 hp4; omega
        · intro h0; rw [h0, Multiset.sum_zero] at hbal2
          have hB0 : B2 = 0 := by
            by_contra hne; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
            have h1 := hB2_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - hbal2 h1 h2; omega
          rw [h0, hB0] at hcard2; simp at hcard2; clear * - hcard2 hp4 hpq; omega
      have hconst_of_noswap : ∀ (X1 X2 : Multiset ℕ), X1 ≠ 0 → X2 ≠ 0 →
          (∀ x ∈ X1, ∀ y ∈ X2, x ≠ y → x ≠ 2 → y = 2) →
          (2 ∈ X1 → ∀ y ∈ X2, y = 2) →
          (2 ∈ X2 → ∀ x ∈ X1, x = 2) →
          ∃ m : ℕ, ∀ x ∈ X1 + X2, x = m := by
        intro X1 X2 h1ne h2ne hn1 hn2 hn3
        obtain ⟨x0, hx0⟩ := Multiset.exists_mem_of_ne_zero h1ne
        obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero h2ne
        have hxy : ∀ x ∈ X1, ∀ y ∈ X2, x = y := by
          intro x hx y hy
          by_contra hne
          by_cases hx2 : x = 2
          · exact hne (hx2.trans (hn2 (hx2 ▸ hx) y hy).symm)
          · have hy2 : y = 2 := hn1 x hx y hy hne hx2
            exact hx2 (hn3 (hy2 ▸ hy) x hx)
        refine ⟨x0, fun z hz => ?_⟩
        rcases Multiset.mem_add.mp hz with hz1 | hz2
        · exact (hxy z hz1 y0 hy0).trans (hxy x0 hx0 y0 hy0).symm
        · exact (hxy x0 hx0 z hz2).symm
      rcases hconst_of_noswap B1 B2 hne_all.1 hne_all.2.1 hB_sw.1 hB_sw.2.1 hB_sw.2.2 with ⟨b0, hb0_all⟩
      rcases hconst_of_noswap C1 C2 hne_all.2.2.1 hne_all.2.2.2 hC_sw.1 hC_sw.2.1 hC_sw.2.2 with ⟨c0, hc0_all⟩
      have hb0_or_c0_2 : b0 = 2 ∨ c0 = 2 := by
        rcases Multiset.mem_add.mp h2_1 with h | h
        · exact Or.inl (hb0_all 2 (Multiset.mem_add.mpr (Or.inl h))).symm
        · exact Or.inr (hc0_all 2 (Multiset.mem_add.mpr (Or.inl h))).symm
      have hB1_rep : B1 = Multiset.replicate B1.card b0 :=
        multiset_eq_replicate_of_all_eq (fun x hx => hb0_all x (Multiset.mem_add.mpr (Or.inl hx)))
      have hB2_rep : B2 = Multiset.replicate B2.card b0 :=
        multiset_eq_replicate_of_all_eq (fun x hx => hb0_all x (Multiset.mem_add.mpr (Or.inr hx)))
      have hC1_rep : C1 = Multiset.replicate C1.card c0 :=
        multiset_eq_replicate_of_all_eq (fun y hy => hc0_all y (Multiset.mem_add.mpr (Or.inl hy)))
      have hC2_rep : C2 = Multiset.replicate C2.card c0 :=
        multiset_eq_replicate_of_all_eq (fun y hy => hc0_all y (Multiset.mem_add.mpr (Or.inr hy)))
      rcases hb0_or_c0_2 with rfl | rfl
      · have hc0_eq_o1 : c0 = o1 := by
          rcases Multiset.mem_add.mp ho1_1 with h | h
          · have := hb0_all o1 (Multiset.mem_add.mpr (Or.inl h))
            rcases ho1_odd with ⟨m, rfl⟩; omega
          · exact (hc0_all o1 (Multiset.mem_add.mpr (Or.inl h))).symm
        have hc0_odd : Odd c0 := hc0_eq_o1 ▸ ho1_odd
        have hc0_ge3 : 3 ≤ c0 := by
          obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hne_all.2.2.1
          have h2 := hC1_ge2 y0 hy0; have heq := hc0_all y0 (Multiset.mem_add.mpr (Or.inl hy0))
          rcases hc0_odd with ⟨m, rfl⟩; clear * - h2 heq; omega
        have hc0_le : c0 ≤ w := by
          obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hne_all.2.2.1
          rw [← hc0_all y0 (Multiset.mem_add.mpr (Or.inl hy0))]; exact hC1_le y0 hy0
        have hB_rep : B = w ::ₘ Multiset.replicate (B1.card + B2.card) 2 := by
          rw [hB_eq, Multiset.replicate_add]; congr 1; exact congrArg₂ (· + ·) hB1_rep hB2_rep
        have hC_rep : C = w ::ₘ Multiset.replicate (C1.card + C2.card) c0 := by
          rw [hC_eq, Multiset.replicate_add]; congr 1; exact congrArg₂ (· + ·) hC1_rep hC2_rep
        have hbal1' : 2 * B1.card = c0 * C1.card := by
          have h1 : B1.sum = 2 * B1.card := by
            conv_lhs => rw [hB1_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          have h2 : C1.sum = c0 * C1.card := by
            conv_lhs => rw [hC1_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          clear * - h1 h2 hbal1; omega
        have hbal2' : 2 * (B1.card + B2.card - B1.card) = c0 * (C1.card + C2.card - C1.card) := by
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          have h1 : B2.sum = 2 * B2.card := by
            conv_lhs => rw [hB2_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          have h2 : C2.sum = c0 * C2.card := by
            conv_lhs => rw [hC2_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          clear * - h1 h2 hbal2; omega
        exact veqw_tie0_const_c0 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_ge2 hC_ge2
          hw5 hc0_odd hc0_ge3 hc0_le hB_rep hC_rep (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          hcard1 (by rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact hcard2) hbal1' hbal2'
      · have hb0_eq_o1 : b0 = o1 := by
          rcases Multiset.mem_add.mp ho1_1 with h | h
          · exact (hb0_all o1 (Multiset.mem_add.mpr (Or.inl h))).symm
          · have := hc0_all o1 (Multiset.mem_add.mpr (Or.inl h))
            rcases ho1_odd with ⟨m, rfl⟩; omega
        have hb0_odd : Odd b0 := hb0_eq_o1 ▸ ho1_odd
        have hb0_ge3 : 3 ≤ b0 := by
          obtain ⟨x0, hx0⟩ := Multiset.exists_mem_of_ne_zero hne_all.1
          have h2 := hB1_ge2 x0 hx0; have heq := hb0_all x0 (Multiset.mem_add.mpr (Or.inl hx0))
          rcases hb0_odd with ⟨m, rfl⟩; clear * - h2 heq; omega
        have hb0_le : b0 ≤ w := by
          obtain ⟨x0, hx0⟩ := Multiset.exists_mem_of_ne_zero hne_all.1
          rw [← hb0_all x0 (Multiset.mem_add.mpr (Or.inl hx0))]; exact hB1_le x0 hx0
        have hC_rep : C = w ::ₘ Multiset.replicate (C1.card + C2.card) 2 := by
          rw [hC_eq, Multiset.replicate_add]; congr 1; exact congrArg₂ (· + ·) hC1_rep hC2_rep
        have hB_rep : B = w ::ₘ Multiset.replicate (B1.card + B2.card) b0 := by
          rw [hB_eq, Multiset.replicate_add]; congr 1; exact congrArg₂ (· + ·) hB1_rep hB2_rep
        have hbal1' : 2 * C1.card = b0 * B1.card := by
          have h1 : B1.sum = b0 * B1.card := by
            conv_lhs => rw [hB1_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          have h2 : C1.sum = 2 * C1.card := by
            conv_lhs => rw [hC1_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          clear * - h1 h2 hbal1; omega
        have hbal2' : 2 * (C1.card + C2.card - C1.card) = b0 * (B1.card + B2.card - B1.card) := by
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          have h1 : B2.sum = b0 * B2.card := by
            conv_lhs => rw [hB2_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          have h2 : C2.sum = 2 * C2.card := by
            conv_lhs => rw [hC2_rep]
            simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
          clear * - h1 h2 hbal2; omega
        exact realizable_swap_bc (veqw_tie0_const_c0 hd_eq hp4 hpq hC_sum hB_sum hC_gcd hB_gcd hC_ge2 hB_ge2
          hw5 hb0_odd hb0_ge3 hb0_le hC_rep hB_rep (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          (by clear * - hcard1; omega)
          (by rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; clear * - hcard2; omega) hbal1' hbal2')

private lemma m1_veqw_window_b1 {d p q s w o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ w)
    (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = w ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_b1r : 2 ∈ b1r) (ho1_mem : o1 ∈ b1r.erase 2 + c1r) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    (hU_lo : 2 - (w : ℤ) ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ))
    (hL_hi : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
    have h1 : B.card = 1 + (b1r.card + b2r.card + Lb.length) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    have h2 : C.card = 1 + (c1r.card + c2r.card + Lc.length) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hc1r hc2r hp4 hpq; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_le : ∀ y ∈ Lc, y ≤ w := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds hLb_ge2 hLb_le
  have hGc : maxGapOk (w - 2) Lc := maxGapOk_of_bounds hLc_ge2 hLc_le
  set d1 : ℤ := (c1r.sum : ℤ) - (b1r.sum : ℤ)
  have hk_le : (p - 3) - Lc.length ≤ min Lb.length (p - 3) := by clear * - hlen_tot hp4 hpq; omega
  let P : ℕ → Prop := fun k => 2 - (w : ℤ) ≤ d1 + (maxSum Lc (p - 3 - k) : ℤ) - (minSum Lb k : ℤ)
  rcases exists_max_below (P := P) hk_le hU_lo with ⟨k0, hk0_lo, hk0_hi, hUk0, hmax_k0⟩
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hk0_b : k0 ≤ Lb.length := le_trans hk0_hi (min_le_left _ _)
  have hk0_f : k0 ≤ p - 3 := le_trans hk0_hi (min_le_right _ _)
  have hjc_c : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hrun : ∀ (A Bh : ℤ), A ≤ Bh → (w - 2 : ℤ) ≤ Bh - A + 1 → (Bh < 0 ∨ 0 < A) →
      2 - (w : ℤ) ≤ A → Bh ≤ (w : ℤ) - 2 →
      A ≤ d1 + (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ) →
      d1 + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ Bh →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro A Bh hAB hW hno0 hAlo hBhi hU' hL'
    rcases ivt_2sided Lb Lc hLb_sort hLc_sort hGb hGc hk0_b hjc_c (A := A - d1) (B := Bh - d1)
        (by clear * - hAB; omega) (by clear * - hU'; omega) (by clear * - hL'; omega)
        (by clear * - hW hw5; omega) (by clear * - hW hw5; omega) with
        ⟨B1f, B2f, C1f, C2f, hBf, hCf, hBc, hCc, hlo, hhi⟩
    set B1 := b1r + B1f; set B2 := b2r + B2f; set C1 := c1r + C1f; set C2 := c2r + C2f
    have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, ← hBf]; dsimp only [B1, B2]; abel
    have hC_eq' : C = w ::ₘ (C1 + C2) := by rw [hC_eq, ← hCf]; dsimp only [C1, C2]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]; rw [Multiset.card_add, Multiset.card_add]; clear * - hc1r hBc hCc hk0_f hjc_def hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) = d1 + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
      dsimp only [B1, C1, d1]; simp only [Multiset.sum_add, Nat.cast_add]; ring
    have hsub1 : b1r + c1r ≤ B1 + C1 := add_le_add le_self_add le_self_add
    have hsub2 : b2r + c2r ≤ B2 + C2 := add_le_add le_self_add le_self_add
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_of_le hsub1 (Multiset.mem_add.mpr (Or.inl h2_b1r))
    have ho1_1 : o1 ∈ B1 + C1 := Multiset.mem_of_le hsub1
      (Multiset.mem_of_le (add_le_add (Multiset.erase_le 2 b1r) le_rfl) ho1_mem)
    have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 h2_p2
    have ho2_2 : o2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 ho2_mem
    have hne0 : (C1.sum : ℤ) - (B1.sum : ℤ) ≠ 0 := by rw [hΔ_eq]; clear * - hlo hhi hno0; omega
    exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (by clear * - hw5; omega) (by clear * - hw5; omega) le_rfl hB_eq' hC_eq' hcard1 hcard2
      (by rw [hΔ_eq]; clear * - hlo hAlo; omega) (by rw [hΔ_eq]; clear * - hhi hBhi; omega)
      ⟨2, o1, h2_1, ho1_1, coprime_to_no_div_pair (coprime_two_of_odd ho1_odd)⟩
      ⟨2, o2, h2_2, ho2_2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
      (Or.inl hne0) (Or.inl (by clear * - hne0; omega))
  by_cases hLm1 : d1 + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ -1
  · exact hrun (2 - (w : ℤ)) (-1) (by clear * - hw5; omega) (by clear * - hw5; omega)
      (Or.inl (by decide)) le_rfl (by clear * - hw5; omega) hUk0 hLm1
  · push Not at hLm1
    by_cases hLw : d1 + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ (w : ℤ) - 2
    · by_cases hU1 : 1 ≤ d1 + (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ)
      · exact hrun 1 ((w : ℤ) - 2) (by clear * - hw5; omega) (by clear * - hw5; omega)
          (Or.inr (by decide)) (by clear * - hw5; omega) le_rfl hU1 hLw
      · -- L(k0) = U(k0) = 0: dispatch to veqw_tie0_resolver!
        have hLb_sp := list_split_take_drop Lb k0 hk0_b
        have hLc_sp := list_split_take_drop Lc jc hjc_c
        set B1 := b1r + ((Lb.take k0 : List ℕ) : Multiset ℕ)
        set B2 := b2r + ((Lb.drop k0 : List ℕ) : Multiset ℕ)
        set C1 := c1r + ((Lc.take jc : List ℕ) : Multiset ℕ)
        set C2 := c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ)
        have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, ← hLb_sp.1]; dsimp only [B1, B2]; abel
        have hC_eq' : C = w ::ₘ (C1 + C2) := by rw [hC_eq, ← hLc_sp.1]; dsimp only [C1, C2]; abel
        have hcard1 : B1.card + C1.card + 1 = p := by
          dsimp only [B1, C1]; rw [Multiset.card_add, Multiset.card_add, hLb_sp.2.1, hLc_sp.2.1]
          clear * - hc1r hk0_f hjc_def hp4; omega
        have hcard2 : B2.card + C2.card + 1 = q := by
          have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
          have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
          clear * - hBC_pq h1 h2 hcard1; omega
        have hbal1 : B1.sum = C1.sum := by
          have hmin_b : minSum Lb k0 ≤ maxSum Lb k0 := minSum_le_maxSum hLb_sort hk0_b
          have hmin_c : minSum Lc jc ≤ maxSum Lc jc := minSum_le_maxSum hLc_sort hjc_c
          have hBs : B1.sum = b1r.sum + minSum Lb k0 := by dsimp only [B1]; rw [Multiset.sum_add, hLb_sp.2.2]
          have hCs : C1.sum = c1r.sum + minSum Lc jc := by dsimp only [C1]; rw [Multiset.sum_add, hLc_sp.2.2]
          clear * - hLm1 hU1 hmin_b hmin_c hBs hCs; omega
        have hsub1 : b1r + c1r ≤ B1 + C1 := add_le_add le_self_add le_self_add
        have hsub2 : b2r + c2r ≤ B2 + C2 := add_le_add le_self_add le_self_add
        exact veqw_tie0_resolver hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_ge2 hC_ge2 hB_le hC_le
          hw5 hB_eq' hC_eq' hcard1 hcard2 hbal1
          (Multiset.mem_of_le hsub1 (Multiset.mem_add.mpr (Or.inl h2_b1r)))
          (Multiset.mem_of_le hsub1 (Multiset.mem_of_le (add_le_add (Multiset.erase_le 2 b1r) le_rfl) ho1_mem)) ho1_odd
          (Multiset.mem_of_le hsub2 h2_p2) (Multiset.mem_of_le hsub2 ho2_mem) ho2_odd
    · -- Jump at k0 -> m1_drop2_veqw_b1 (ZERO exceptions!)
      push Not at hLw
      have hk0_lt : k0 < min Lb.length (p - 3) := by
        rcases eq_or_lt_of_le hk0_hi with rfl | hlt
        · exfalso; rw [hjc_def] at hLw; clear * - hL_hi hLw; omega
        · exact hlt
      have hUk1 : d1 + (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (w : ℤ) := by
        have h := hmax_k0 hk0_lt; dsimp [P] at h; clear * - h; omega
      exact m1_drop2_veqw_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le hLc_le hw5
        hLb_sort hLc_sort hB_eq hC_eq hc1r hc2r hBC_pq h2_b1r ho1_mem ho1_odd h2_p2 ho2_mem ho2_odd
        hk0_lo hk0_lt (by rw [hjc_def] at hLw; clear * - hLw; omega) hUk1

private lemma m1_veqw_window_c1 {d p q s w o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ w)
    (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = w ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_c1r : 2 ∈ c1r) (ho1_mem : o1 ∈ b1r + c1r.erase 2) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    (hU_lo : 2 - (w : ℤ) ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ))
    (hL_hi : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
    have h1 : B.card = 1 + (b1r.card + b2r.card + Lb.length) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    have h2 : C.card = 1 + (c1r.card + c2r.card + Lc.length) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hc1r hc2r hp4 hpq; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_le : ∀ y ∈ Lc, y ≤ w := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds hLb_ge2 hLb_le
  have hGc : maxGapOk (w - 2) Lc := maxGapOk_of_bounds hLc_ge2 hLc_le
  set d1 : ℤ := (c1r.sum : ℤ) - (b1r.sum : ℤ)
  have hk_le : (p - 3) - Lc.length ≤ min Lb.length (p - 3) := by clear * - hlen_tot hp4 hpq; omega
  let P : ℕ → Prop := fun k => 2 - (w : ℤ) ≤ d1 + (maxSum Lc (p - 3 - k) : ℤ) - (minSum Lb k : ℤ)
  rcases exists_max_below (P := P) hk_le hU_lo with ⟨k0, hk0_lo, hk0_hi, hUk0, hmax_k0⟩
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hk0_b : k0 ≤ Lb.length := le_trans hk0_hi (min_le_left _ _)
  have hk0_f : k0 ≤ p - 3 := le_trans hk0_hi (min_le_right _ _)
  have hjc_c : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hrun : ∀ (A Bh : ℤ), A ≤ Bh → (w - 2 : ℤ) ≤ Bh - A + 1 → (Bh < 0 ∨ 0 < A) →
      2 - (w : ℤ) ≤ A → Bh ≤ (w : ℤ) - 2 →
      A ≤ d1 + (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ) →
      d1 + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ Bh →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro A Bh hAB hW hno0 hAlo hBhi hU' hL'
    rcases ivt_2sided Lb Lc hLb_sort hLc_sort hGb hGc hk0_b hjc_c (A := A - d1) (B := Bh - d1)
        (by clear * - hAB; omega) (by clear * - hU'; omega) (by clear * - hL'; omega)
        (by clear * - hW hw5; omega) (by clear * - hW hw5; omega) with
        ⟨B1f, B2f, C1f, C2f, hBf, hCf, hBc, hCc, hlo, hhi⟩
    set B1 := b1r + B1f; set B2 := b2r + B2f; set C1 := c1r + C1f; set C2 := c2r + C2f
    have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, ← hBf]; dsimp only [B1, B2]; abel
    have hC_eq' : C = w ::ₘ (C1 + C2) := by rw [hC_eq, ← hCf]; dsimp only [C1, C2]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]; rw [Multiset.card_add, Multiset.card_add]; clear * - hc1r hBc hCc hk0_f hjc_def hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) = d1 + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
      dsimp only [B1, C1, d1]; simp only [Multiset.sum_add, Nat.cast_add]; ring
    have hsub1 : b1r + c1r ≤ B1 + C1 := add_le_add le_self_add le_self_add
    have hsub2 : b2r + c2r ≤ B2 + C2 := add_le_add le_self_add le_self_add
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_of_le hsub1 (Multiset.mem_add.mpr (Or.inr h2_c1r))
    have ho1_1 : o1 ∈ B1 + C1 := Multiset.mem_of_le hsub1
      (Multiset.mem_of_le (add_le_add le_rfl (Multiset.erase_le 2 c1r)) ho1_mem)
    have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 h2_p2
    have ho2_2 : o2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 ho2_mem
    have hne0 : (C1.sum : ℤ) - (B1.sum : ℤ) ≠ 0 := by rw [hΔ_eq]; clear * - hlo hhi hno0; omega
    exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (by clear * - hw5; omega) (by clear * - hw5; omega) le_rfl hB_eq' hC_eq' hcard1 hcard2
      (by rw [hΔ_eq]; clear * - hlo hAlo; omega) (by rw [hΔ_eq]; clear * - hhi hBhi; omega)
      ⟨2, o1, h2_1, ho1_1, coprime_to_no_div_pair (coprime_two_of_odd ho1_odd)⟩
      ⟨2, o2, h2_2, ho2_2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
      (Or.inl hne0) (Or.inl (by clear * - hne0; omega))
  by_cases hLm1 : d1 + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ -1
  · exact hrun (2 - (w : ℤ)) (-1) (by clear * - hw5; omega) (by clear * - hw5; omega)
      (Or.inl (by decide)) le_rfl (by clear * - hw5; omega) hUk0 hLm1
  · push Not at hLm1
    by_cases hLw : d1 + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ (w : ℤ) - 2
    · by_cases hU1 : 1 ≤ d1 + (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ)
      · exact hrun 1 ((w : ℤ) - 2) (by clear * - hw5; omega) (by clear * - hw5; omega)
          (Or.inr (by decide)) (by clear * - hw5; omega) le_rfl hU1 hLw
      · have hLb_sp := list_split_take_drop Lb k0 hk0_b
        have hLc_sp := list_split_take_drop Lc jc hjc_c
        set B1 := b1r + ((Lb.take k0 : List ℕ) : Multiset ℕ)
        set B2 := b2r + ((Lb.drop k0 : List ℕ) : Multiset ℕ)
        set C1 := c1r + ((Lc.take jc : List ℕ) : Multiset ℕ)
        set C2 := c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ)
        have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, ← hLb_sp.1]; dsimp only [B1, B2]; abel
        have hC_eq' : C = w ::ₘ (C1 + C2) := by rw [hC_eq, ← hLc_sp.1]; dsimp only [C1, C2]; abel
        have hcard1 : B1.card + C1.card + 1 = p := by
          dsimp only [B1, C1]; rw [Multiset.card_add, Multiset.card_add, hLb_sp.2.1, hLc_sp.2.1]
          clear * - hc1r hk0_f hjc_def hp4; omega
        have hcard2 : B2.card + C2.card + 1 = q := by
          have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
          have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
          clear * - hBC_pq h1 h2 hcard1; omega
        have hbal1 : B1.sum = C1.sum := by
          have hmin_b : minSum Lb k0 ≤ maxSum Lb k0 := minSum_le_maxSum hLb_sort hk0_b
          have hmin_c : minSum Lc jc ≤ maxSum Lc jc := minSum_le_maxSum hLc_sort hjc_c
          have hBs : B1.sum = b1r.sum + minSum Lb k0 := by dsimp only [B1]; rw [Multiset.sum_add, hLb_sp.2.2]
          have hCs : C1.sum = c1r.sum + minSum Lc jc := by dsimp only [C1]; rw [Multiset.sum_add, hLc_sp.2.2]
          clear * - hLm1 hU1 hmin_b hmin_c hBs hCs; omega
        have hsub1 : b1r + c1r ≤ B1 + C1 := add_le_add le_self_add le_self_add
        have hsub2 : b2r + c2r ≤ B2 + C2 := add_le_add le_self_add le_self_add
        exact veqw_tie0_resolver hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_ge2 hC_ge2 hB_le hC_le
          hw5 hB_eq' hC_eq' hcard1 hcard2 hbal1
          (Multiset.mem_of_le hsub1 (Multiset.mem_add.mpr (Or.inr h2_c1r)))
          (Multiset.mem_of_le hsub1 (Multiset.mem_of_le (add_le_add le_rfl (Multiset.erase_le 2 c1r)) ho1_mem)) ho1_odd
          (Multiset.mem_of_le hsub2 h2_p2) (Multiset.mem_of_le hsub2 ho2_mem) ho2_odd
    · push Not at hLw
      have hk0_lt : k0 < min Lb.length (p - 3) := by
        rcases eq_or_lt_of_le hk0_hi with rfl | hlt
        · exfalso; rw [hjc_def] at hLw; clear * - hL_hi hLw; omega
        · exact hlt
      have hUk1 : d1 + (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (w : ℤ) := by
        have h := hmax_k0 hk0_lt; dsimp [P] at h; clear * - h; omega
      exact m1_drop2_veqw_c1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le hLc_le hw5
        hLb_sort hLc_sort hB_eq hC_eq hc1r hc2r hBC_pq h2_c1r ho1_mem ho1_odd h2_p2 ho2_mem ho2_odd
        hk0_lo hk0_lt (by rw [hjc_def] at hLw; clear * - hLw; omega) hUk1

private lemma h3_s3_veqw_c2ge2_aux {d p q s w : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwB : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w)
    (hwC : w ∈ C) (hC_le : ∀ y ∈ C, y ≤ w)
    (hw5 : 5 ≤ w)
    (hc2_ge2 : 2 ≤ ((B.erase w) + (C.erase w)).count 2)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase w)).filter Odd).card)
    (hbo_le_co : ((B.erase w).filter Odd).card ≤ ((C.erase w).filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Bp := B.erase w; set Cp := C.erase w
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hwB).symm
  have hC_eq : C = w ::ₘ Cp := (Multiset.cons_erase hwC).symm
  have hBp_ge2 : ∀ x ∈ Bp, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_ge2 : ∀ y ∈ Cp, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hBp_le : ∀ x ∈ Bp, x ≤ w := fun x hx => hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_le : ∀ y ∈ Cp, y ≤ w := fun y hy => hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hodd_split : (Bp.filter Odd).card + (Cp.filter Odd).card = ((Bp + Cp).filter Odd).card := by
    rw [Multiset.filter_add, Multiset.card_add]
  have hc2_split : Bp.count 2 + Cp.count 2 = (Bp + Cp).count 2 := (Multiset.count_add 2 Bp Cp).symm
  by_cases hco2 : 2 ≤ (Cp.filter Odd).card
  · -- Case 4.1: co ≥ 2
    rcases multiset_extract_two hco2 with ⟨o1, o2, Cp_no, ho1_odd, ho2_odd, ho1_le_o2, hCp_no, ho1_min⟩
    have ho1_ge3 : 3 ≤ o1 := by
      have h2 := hCp_ge2 o1 (by rw [hCp_no]; exact Multiset.mem_cons_self _ _)
      rcases ho1_odd with ⟨m, rfl⟩; clear * - h2; omega
    have ho2_ge3 : 3 ≤ o2 := by clear * - ho1_ge3 ho1_le_o2; omega
    have ho1_le_w : o1 ≤ w := hCp_le o1 (by rw [hCp_no]; exact Multiset.mem_cons_self _ _)
    have ho2_le_w : o2 ≤ w := hCp_le o2 (by rw [hCp_no]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    by_cases hb2 : 1 ≤ Bp.count 2
    · have h2_Bp : 2 ∈ Bp := Multiset.count_pos.mp (by clear * - hb2; omega)
      set Bp1 := Bp.erase 2
      have hBp1 : Bp = 2 ::ₘ Bp1 := (Multiset.cons_erase h2_Bp).symm
      by_cases hb2_2 : 1 ≤ Bp1.count 2
      · have h2_Bp1 : 2 ∈ Bp1 := Multiset.count_pos.mp (by clear * - hb2_2; omega)
        set B_rest := Bp1.erase 2
        have hLb_sp := multiset_sort_spec B_rest; set Lb := B_rest.sort (· ≤ ·)
        have hLc_sp := multiset_sort_spec Cp_no; set Lc := Cp_no.sort (· ≤ ·)
        have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + {2} + (Lb : Multiset ℕ)) := by
          rw [hB_eq, hBp1, ← Multiset.cons_erase h2_Bp1, hLb_sp.2.1]; simp only [← Multiset.singleton_add]; abel
        have hC_sp : C = w ::ₘ (({o1} : Multiset ℕ) + {o2} + (Lc : Multiset ℕ)) := by
          rw [hC_eq, hCp_no, hLc_sp.2.1]; simp only [← Multiset.singleton_add]; abel
        have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
          have h1 : B.card = 3 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
          have h2 : C.card = 3 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
          clear * - hBC_pq h1 h2 hp4 hpq; omega
        have hsum_rel : 4 + Lb.sum = o1 + o2 + Lc.sum := by
          have h1 : B.sum = w + 4 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
          have h2 : C.sum = w + o1 + o2 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
          clear * - hB_sum hC_sum h1 h2; omega
        have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
          hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
        have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
          hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
        have hU : 2 - (w : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
          simp only [Multiset.sum_singleton]
          by_cases hkl : p - 3 ≤ Lc.length
          · rw [show (p - 3) - Lc.length = 0 by clear * - hkl; omega]
            simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
            clear * - ho1_ge3 hw5; omega
          · push Not at hkl
            rw [show p - 3 - ((p - 3) - Lc.length) = Lc.length by clear * - hkl; omega,
              show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 (k := (p - 3) - Lc.length)
              (by clear * - hlen_tot hp4 hpq hkl; omega)
            clear * - h2m hsum_rel ho1_ge3 ho1_le_w ho2_le_w hw5; omega
        have hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
          simp only [Multiset.sum_singleton]
          by_cases hkh : p - 3 ≤ Lb.length
          · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
            clear * - ho1_le_w; omega
          · push Not at hkh
            rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 (k := (p - 3) - Lb.length)
              (by clear * - hlen_tot hp4 hpq hkh; omega)
            clear * - h2m hsum_rel ho1_le_w ho2_ge3 hw5; omega
        exact m1_veqw_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_ge2 hC_ge2 hB_le hC_le
          hw5 hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
          (Multiset.mem_singleton_self 2) (by simp) ho1_odd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 2)))
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self o2))) ho2_odd hU hL
      · have h2_Cp_no : 2 ∈ Cp_no := by
          have hb1 : Bp.count 2 = 1 := by rw [hBp1, Multiset.count_cons_self]; clear * - hb2_2; omega
          have hc : Cp.count 2 = Cp_no.count 2 := by
            rw [hCp_no, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega),
              Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
          exact Multiset.count_pos.mp (by clear * - hc2_ge2 hc2_split hb1 hc; omega)
        set C_rest := Cp_no.erase 2
        have hLb_sp := multiset_sort_spec Bp1; set Lb := Bp1.sort (· ≤ ·)
        have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
        have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + 0 + (Lb : Multiset ℕ)) := by
          rw [hB_eq, hBp1, hLb_sp.2.1]; simp only [Multiset.singleton_add, Multiset.add_zero]
        have hC_sp : C = w ::ₘ (({o1} : Multiset ℕ) + (2 ::ₘ {o2}) + (Lc : Multiset ℕ)) := by
          rw [hC_eq, hCp_no, ← Multiset.cons_erase h2_Cp_no, hLc_sp.2.1]; simp only [← Multiset.singleton_add]; abel
        have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
          have h1 : B.card = 2 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
          have h2 : C.card = 4 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
          clear * - hBC_pq h1 h2 hp4 hpq; omega
        have hsum_rel : Lb.sum = o1 + o2 + Lc.sum := by
          have h1 : B.sum = w + 2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
          have h2 : C.sum = w + o1 + o2 + 2 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
          clear * - hB_sum hC_sum h1 h2; omega
        have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
          hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
        have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
          hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
        have hU : 2 - (w : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
          simp only [Multiset.sum_singleton]
          by_cases hkl : p - 3 ≤ Lc.length
          · rw [show (p - 3) - Lc.length = 0 by clear * - hkl; omega]
            simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
            clear * - ho1_ge3 hw5; omega
          · push Not at hkl
            rw [show p - 3 - ((p - 3) - Lc.length) = Lc.length by clear * - hkl; omega,
              show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 (k := (p - 3) - Lc.length)
              (by clear * - hlen_tot hp4 hpq hkl; omega)
            clear * - h2m hsum_rel ho1_ge3 ho1_le_w ho2_le_w hw5; omega
        have hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
          simp only [Multiset.sum_singleton]
          by_cases hkh : p - 3 ≤ Lb.length
          · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
            clear * - ho1_le_w; omega
          · push Not at hkh
            rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 (k := (p - 3) - Lb.length)
              (by clear * - hlen_tot hp4 hpq hkh; omega)
            clear * - h2m hsum_rel ho1_le_w ho2_ge3 hw5; omega
        exact m1_veqw_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_ge2 hC_ge2 hB_le hC_le
          hw5 hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
          (Multiset.mem_singleton_self 2) (by simp) ho1_odd
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
    · -- b2 = 0 (c2 ≥ 2): b1r = 0, c1r = {2, o1}, b2r = 0, c2r = {2, o2}!
      have hBp_no2 : 2 ∉ Bp := fun h => hb2 (Multiset.count_pos.mpr h)
      have hBp_ge3 : ∀ x ∈ Bp, 3 ≤ x := fun x hx => by
        have h2 := hBp_ge2 x hx; have hne : x ≠ 2 := fun h => hBp_no2 (h ▸ hx); clear * - h2 hne; omega
      have hc2_no : 2 ≤ Cp_no.count 2 := by
        have hb0 : Bp.count 2 = 0 := by clear * - hb2; omega
        have hc : Cp.count 2 = Cp_no.count 2 := by
          rw [hCp_no, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega),
            Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
        clear * - hc2_ge2 hc2_split hb0 hc; omega
      rcases multiset_sub_replicate hc2_no with ⟨C_rest, hCp_rep⟩
      have hLb_sp := multiset_sort_spec Bp; set Lb := Bp.sort (· ≤ ·)
      have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
      have hB_sp : B = w ::ₘ ((0 : Multiset ℕ) + 0 + (Lb : Multiset ℕ)) := by
        rw [hB_eq, hLb_sp.2.1]; simp
      have hC_sp : C = w ::ₘ ((2 ::ₘ {o1}) + (2 ::ₘ {o2}) + (Lc : Multiset ℕ)) := by
        rw [hC_eq, hCp_no, hCp_rep, hLc_sp.2.1]
        have hrep2 : Multiset.replicate 2 2 = 2 ::ₘ {2} := by decide
        rw [hrep2]; simp only [← Multiset.singleton_add]; abel
      have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
        have h1 : B.card = 1 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        have h2 : C.card = 5 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
        clear * - hBC_pq h1 h2 hp4 hpq; omega
      have hsum_rel : Lb.sum = o1 + o2 + 4 + Lc.sum := by
        have h1 : B.sum = w + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]
        have h2 : C.sum = w + o1 + o2 + 4 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
        clear * - hB_sum hC_sum h1 h2; omega
      have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => hBp_ge3 x ((hLb_sp.2.2.2.2 x).mp hx)
      have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
        hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
      have hU : 2 - (w : ℤ) ≤ (((2 ::ₘ ({o1} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
          (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
        by_cases hkl : p - 3 ≤ Lc.length
        · rw [show (p - 3) - Lc.length = 0 by clear * - hkl; omega]
          simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
          clear * - ho1_ge3 hw5; omega
        · push Not at hkl
          rw [show p - 3 - ((p - 3) - Lc.length) = Lc.length by clear * - hkl; omega,
            show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
          have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 (fun x hx => by have := hLb_ge3 x hx; omega)
            (k := (p - 3) - Lc.length) (by clear * - hlen_tot hp4 hpq hkl; omega)
          clear * - h2m hsum_rel ho1_ge3 ho1_le_w ho2_le_w hw5; omega
      have hL : (((2 ::ₘ ({o1} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
          (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
        by_cases hkh : p - 3 ≤ Lb.length
        · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
          by_cases hm4 : 4 ≤ maxSum Lb (p - 3)
          · clear * - hm4 ho1_le_w; omega
          · by_cases ho1_lt : o1 < w
            · have h3 : (p - 3) * 3 ≤ maxSum Lb (p - 3) := by
                have := list_length_mul_le_sum (L := Lb.drop (Lb.length - (p - 3))) (a := 3)
                  (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
                rw [List.length_drop, show Lb.length - (Lb.length - (p - 3)) = p - 3 by clear * - hkh; omega] at this
                exact this
              clear * - h3 ho1_lt hp4; omega
            · -- o1 = w and maxSum Lb (p - 3) ≤ 3 forces Bp all 3s (so bo = Bp.card) and every odd in Cp = w:
              -- contradicts bo ≤ co since 3*bo = Bp.sum = Cp.sum ≥ w*co + 4 ≥ 5*co + 4!
              exfalso
              have ho1_w : o1 = w := by clear * - ho1_le_w ho1_lt; omega
              have h3 : (p - 3) * 3 ≤ maxSum Lb (p - 3) := by
                have := list_length_mul_le_sum (L := Lb.drop (Lb.length - (p - 3))) (a := 3)
                  (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
                rw [List.length_drop, show Lb.length - (Lb.length - (p - 3)) = p - 3 by clear * - hkh; omega] at this
                exact this
              have hp4_eq : p - 3 = 1 := by clear * - h3 hm4 hp4; omega
              have hLb_all3 : ∀ x ∈ Bp, x = 3 := by
                intro x hx
                have hxL : x ∈ Lb := (hLb_sp.2.2.2.2 x).mpr hx
                rcases List.getElem_of_mem hxL with ⟨i, hi, rfl⟩
                have hpos : 0 < Lb.length := by clear * - hi; omega
                have hlast_le := list_getElem_mono_of_pairwise hLb_sp.1 (show i ≤ Lb.length - 1 by clear * - hi; omega)
                  (by clear * - hpos; omega)
                have hmax1 : maxSum Lb 1 = Lb[Lb.length - 1]'(by clear * - hpos; omega) := by
                  change (Lb.drop (Lb.length - 1)).sum = _
                  have hd := List.drop_eq_getElem_cons (l := Lb) (i := Lb.length - 1) (by clear * - hpos; omega)
                  rw [hd, show Lb.length - 1 + 1 = Lb.length by clear * - hpos; omega, List.drop_length, List.sum_singleton]
                rw [hp4_eq, hmax1] at hm4
                have hge3 := hBp_ge3 _ hx
                clear * - hlast_le hm4 hge3; omega
              have hBp_bo : (Bp.filter Odd).card = Bp.card := by
                have : Bp.filter Odd = Bp := Multiset.filter_eq_self.mpr (fun x hx => by
                  rw [hLb_all3 x hx]; exact ⟨1, by decide⟩)
                rw [this]
              have hBp_sum3 : Bp.sum = 3 * Bp.card := by
                have := multiset_eq_replicate_of_all_eq hLb_all3
                conv_lhs => rw [this]
                simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
              have hCp_odd_ge : (Cp.filter Odd).card * w ≤ (Cp.filter Odd).sum :=
                multiset_sum_ge_mul_card (fun y hy => by
                  rw [← ho1_w]; exact ho1_min y (Multiset.mem_filter.mp hy).1 (Multiset.mem_filter.mp hy).2)
              have hCp_sum_ge : (Cp.filter Odd).sum + 4 ≤ Cp.sum := by
                have hsub : Cp.filter Odd + Multiset.replicate 2 2 ≤ Cp := by
                  have hdisj : Multiset.filter Odd Cp + Multiset.filter (fun y => ¬ Odd y) Cp = Cp :=
                    Multiset.filter_add_not Odd Cp
                  conv_rhs => rw [← hdisj]
                  apply add_le_add le_rfl
                  have h2ev : ¬ Odd 2 := by intro ⟨m, hm⟩; omega
                  have h2cnt : 2 ≤ (Multiset.filter (fun y => ¬ Odd y) Cp).count 2 := by
                    rw [Multiset.count_filter_of_pos (p := fun y => ¬ Odd y) h2ev]
                    have hc : Cp.count 2 = Cp_no.count 2 := by
                      rw [hCp_no, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega),
                        Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
                    clear * - hc2_no hc; omega
                  rcases multiset_sub_replicate h2cnt with ⟨R, hR⟩
                  rw [hR]; exact le_self_add
                rcases Multiset.le_iff_exists_add.mp hsub with ⟨R, hR⟩
                have hs := congrArg Multiset.sum hR
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
                clear * - hs; omega
              have hBp_Cp_sum : Bp.sum = Cp.sum := by
                have h1 : B.sum = w + Bp.sum := by rw [hB_eq, Multiset.sum_cons]
                have h2 : C.sum = w + Cp.sum := by rw [hC_eq, Multiset.sum_cons]
                clear * - hB_sum hC_sum h1 h2; omega
              have h5co : (Cp.filter Odd).card * 5 ≤ (Cp.filter Odd).card * w :=
                Nat.mul_le_mul_left _ hw5
              clear * - hBp_bo hBp_sum3 hCp_odd_ge hCp_sum_ge hBp_Cp_sum hbo_le_co h5co; omega
        · push Not at hkh
          rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
          have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 (k := (p - 3) - Lb.length)
            (by clear * - hlen_tot hp4 hpq hkh; omega)
          clear * - h2m hsum_rel ho1_le_w ho2_ge3 hw5; omega
      exact m1_veqw_window_c1 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_ge2 hC_ge2 hB_le hC_le
        hw5 hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
        (Multiset.mem_cons_self _ _) (by simp) ho1_odd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
  · -- Case 4.2: co = 1 and bo = 1 (since bo ≤ co and bo + co ≥ 2)!
    have hco1 : (Cp.filter Odd).card = 1 := by clear * - hco2 hbo_le_co hodd_ge2 hodd_split; omega
    have hbo1 : (Bp.filter Odd).card = 1 := by clear * - hco1 hbo_le_co hodd_ge2 hodd_split; omega
    -- Sub-helper assuming 1 ≤ Bp.count 2 (achieved via realizable_swap_bc if Bp.count 2 = 0)!
    have hco1_b2 : ∀ (X Y : Multiset ℕ), X.sum = d → Y.sum = d → X.gcd = 1 → Y.gcd = 1 →
        X.card + Y.card = p + q → (∀ x ∈ X, 2 ≤ x) → (∀ y ∈ Y, 2 ≤ y) →
        w ∈ X → (∀ x ∈ X, x ≤ w) → w ∈ Y → (∀ y ∈ Y, y ≤ w) →
        2 ≤ ((X.erase w) + (Y.erase w)).count 2 →
        ((X.erase w).filter Odd).card = 1 → ((Y.erase w).filter Odd).card = 1 →
        1 ≤ (X.erase w).count 2 →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
          fullCycleType y = X ∧ fullCycleType z = Y ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro X Y hXs hYs hXg hYg hXYpq hXg2 hYg2 hwX hXle hwY hYle hXYc2 hXo1 hYo1 hXb2
      set Xp := X.erase w; set Yp := Y.erase w
      have hX_eq : X = w ::ₘ Xp := (Multiset.cons_erase hwX).symm
      have hY_eq : Y = w ::ₘ Yp := (Multiset.cons_erase hwY).symm
      rcases multiset_extract_min (M := Yp) (P := Odd) (by clear * - hYo1; omega) with ⟨o1, Yp_ev, ho1_odd, hYp_o1, _⟩
      rcases multiset_extract_min (M := Xp) (P := Odd) (by clear * - hXo1; omega) with ⟨o2, Xp_ev, ho2_odd, hXp_o2, _⟩
      have hYp_ev_even : ∀ y ∈ Yp_ev, Even y := by
        intro y hy; by_contra hnot
        have hge2 : 2 ≤ (Yp.filter Odd).card := by
          rw [hYp_o1, Multiset.filter_cons_of_pos _ ho1_odd, Multiset.card_cons]
          have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem
            (Multiset.mem_filter.mpr ⟨hy, Nat.not_even_iff_odd.mp hnot⟩))
          clear * - this; omega
        clear * - hge2 hYo1; omega
      have ho1_ge3 : 3 ≤ o1 := by
        have h2 := hYg2 o1 (by rw [hY_eq, hYp_o1]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        rcases ho1_odd with ⟨m, rfl⟩; clear * - h2; omega
      have ho2_ge3 : 3 ≤ o2 := by
        have h2 := hXg2 o2 (by rw [hX_eq, hXp_o2]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        rcases ho2_odd with ⟨m, rfl⟩; clear * - h2; omega
      have ho1_le_w : o1 ≤ w := hYle o1 (by rw [hY_eq, hYp_o1]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have ho2_le_w : o2 ≤ w := hXle o2 (by rw [hX_eq, hXp_o2]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have h2_Xp_ev : 2 ∈ Xp_ev := by
        have hc : Xp.count 2 = Xp_ev.count 2 := by
          rw [hXp_o2, Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
        exact Multiset.count_pos.mp (by clear * - hXb2 hc; omega)
      set Xp_r1 := Xp_ev.erase 2
      have hXp_r1 : Xp_ev = 2 ::ₘ Xp_r1 := (Multiset.cons_erase h2_Xp_ev).symm
      by_cases hYc2 : 1 ≤ Yp.count 2
      · have h2_Yp_ev : 2 ∈ Yp_ev := by
          have hc : Yp.count 2 = Yp_ev.count 2 := by
            rw [hYp_o1, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega)]
          exact Multiset.count_pos.mp (by clear * - hYc2 hc; omega)
        set Y_rest := Yp_ev.erase 2
        have hLb_sp := multiset_sort_spec Xp_r1; set Lb := Xp_r1.sort (· ≤ ·)
        have hLc_sp := multiset_sort_spec Y_rest; set Lc := Y_rest.sort (· ≤ ·)
        have hX_sp : X = w ::ₘ (({2} : Multiset ℕ) + {o2} + (Lb : Multiset ℕ)) := by
          rw [hX_eq, hXp_o2, hXp_r1, hLb_sp.2.1]; simp only [← Multiset.singleton_add]; abel
        have hY_sp : Y = w ::ₘ (({o1} : Multiset ℕ) + {2} + (Lc : Multiset ℕ)) := by
          rw [hY_eq, hYp_o1, ← Multiset.cons_erase h2_Yp_ev, hLc_sp.2.1]; simp only [← Multiset.singleton_add]; abel
        have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
          have h1 : X.card = 3 + Lb.length := by rw [hX_sp]; simp [Multiset.coe_card]; omega
          have h2 : Y.card = 3 + Lc.length := by rw [hY_sp]; simp [Multiset.coe_card]; omega
          clear * - hXYpq h1 h2 hp4 hpq; omega
        have hsum_rel : o2 + Lb.sum = o1 + Lc.sum := by
          have h1 : X.sum = w + 2 + o2 + Lb.sum := by rw [hX_sp]; simp [Multiset.sum_coe]; omega
          have h2 : Y.sum = w + o1 + 2 + Lc.sum := by rw [hY_sp]; simp [Multiset.sum_coe]; omega
          clear * - hXs hYs h1 h2; omega
        have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
          hXg2 x (by rw [hX_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
        have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
          hYg2 y (by rw [hY_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
        have hU : 2 - (w : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
          simp only [Multiset.sum_singleton]
          by_cases hkl : p - 3 ≤ Lc.length
          · rw [show (p - 3) - Lc.length = 0 by clear * - hkl; omega]
            simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
            clear * - ho1_ge3 hw5; omega
          · push Not at hkl
            rw [show p - 3 - ((p - 3) - Lc.length) = Lc.length by clear * - hkl; omega,
              show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 (k := (p - 3) - Lc.length)
              (by clear * - hlen_tot hp4 hpq hkl; omega)
            clear * - h2m hsum_rel ho1_ge3 ho2_ge3 hw5; omega
        have hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
          simp only [Multiset.sum_singleton]
          by_cases hkh : p - 3 ≤ Lb.length
          · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
            clear * - ho1_le_w; omega
          · push Not at hkh
            rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 (k := (p - 3) - Lb.length)
              (by clear * - hlen_tot hp4 hpq hkh; omega)
            clear * - h2m hsum_rel ho1_le_w ho2_le_w hw5; omega
        exact m1_veqw_window_b1 hd_eq hp4 hpq hXs hYs hXg hYg hXg2 hYg2 hXle hYle
          hw5 hLb_sp.1 hLc_sp.1 hX_sp hY_sp (by simp) (by simp) hXYpq
          (Multiset.mem_singleton_self 2) (by simp) ho1_odd
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))) ho2_odd hU hL
      · -- Yp.count 2 = 0 (so Xp.count 2 ≥ 2, ∀ y ∈ Yp_ev, 4 ≤ y even)
        have hYc2_0 : Yp.count 2 = 0 := by clear * - hYc2; omega
        have h2_Xp_r1 : 2 ∈ Xp_r1 := by
          have hcs : Xp.count 2 + Yp.count 2 = (Xp + Yp).count 2 := (Multiset.count_add 2 Xp Yp).symm
          have hXb2_2 : 2 ≤ Xp.count 2 := by clear * - hXYc2 hcs hYc2_0; omega
          have hc : Xp.count 2 = Xp_r1.count 2 + 1 := by
            rw [hXp_o2, Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega), hXp_r1, Multiset.count_cons_self]
          exact Multiset.count_pos.mp (by clear * - hXb2_2 hc; omega)
        set X_rest := Xp_r1.erase 2
        have hLb_sp := multiset_sort_spec X_rest; set Lb := X_rest.sort (· ≤ ·)
        have hLc_sp := multiset_sort_spec Yp_ev; set Lc := Yp_ev.sort (· ≤ ·)
        have hX_sp : X = w ::ₘ (({2} : Multiset ℕ) + (2 ::ₘ {o2}) + (Lb : Multiset ℕ)) := by
          rw [hX_eq, hXp_o2, hXp_r1, ← Multiset.cons_erase h2_Xp_r1, hLb_sp.2.1]
          simp only [← Multiset.singleton_add]; abel
        have hY_sp : Y = w ::ₘ (({o1} : Multiset ℕ) + 0 + (Lc : Multiset ℕ)) := by
          rw [hY_eq, hYp_o1, hLc_sp.2.1]; simp only [Multiset.singleton_add, Multiset.add_zero]
        have hLc_even : ∀ y ∈ Lc, Even y := fun y hy => hYp_ev_even y ((hLc_sp.2.2.2.2 y).mp hy)
        have hLc_ge4 : ∀ y ∈ Lc, 4 ≤ y := fun y hy => by
          have hy_c : y ∈ Yp := by rw [hYp_o1]; exact Multiset.mem_cons_of_mem ((hLc_sp.2.2.2.2 y).mp hy)
          have h2 := hYg2 y (by rw [hY_eq]; exact Multiset.mem_cons_of_mem hy_c)
          have hne2 : y ≠ 2 := fun h => by
            have := Multiset.count_pos.mpr (h ▸ hy_c); clear * - this hYc2_0; omega
          rcases hLc_even y hy with ⟨t, rfl⟩; clear * - h2 hne2; omega
        have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
          have h1 : X.card = 4 + Lb.length := by rw [hX_sp]; simp [Multiset.coe_card]; omega
          have h2 : Y.card = 2 + Lc.length := by rw [hY_sp]; simp [Multiset.coe_card]; omega
          clear * - hXYpq h1 h2 hp4 hpq; omega
        have hsum_rel : 4 + o2 + Lb.sum = o1 + Lc.sum := by
          have h1 : X.sum = w + 4 + o2 + Lb.sum := by rw [hX_sp]; simp [Multiset.sum_coe]; omega
          have h2 : Y.sum = w + o1 + Lc.sum := by rw [hY_sp]; simp [Multiset.sum_coe]; omega
          clear * - hXs hYs h1 h2; omega
        have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
          hXg2 x (by rw [hX_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
        have hU : 2 - (w : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
          simp only [Multiset.sum_singleton]
          by_cases hkl : p - 3 ≤ Lc.length
          · rw [show (p - 3) - Lc.length = 0 by clear * - hkl; omega]
            simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
            clear * - ho1_ge3 hw5; omega
          · push Not at hkl
            rw [show p - 3 - ((p - 3) - Lc.length) = Lc.length by clear * - hkl; omega,
              show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
            have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 (k := (p - 3) - Lc.length)
              (by clear * - hlen_tot hp4 hpq hkl; omega)
            clear * - h2m hsum_rel ho1_ge3 ho2_ge3 hw5; omega
        by_cases hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2
        · exact m1_veqw_window_b1 hd_eq hp4 hpq hXs hYs hXg hYg hXg2 hYg2 hXle hYle
            hw5 hLb_sp.1 hLc_sp.1 hX_sp hY_sp (by simp) (by simp) hXYpq
            (Multiset.mem_singleton_self 2) (by simp) ho1_odd
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
        · push Not at hL; simp only [Multiset.sum_singleton] at hL
          have hLb_nil : Lb = [] := by
            by_contra hne
            have hLb_pos : 1 ≤ Lb.length := List.length_pos_iff.mpr hne
            by_cases hkh : p - 3 ≤ Lb.length
            · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]] at hL
              clear * - hL ho1_le_w; omega
            · push Not at hkh
              rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]] at hL
              have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge4 (k := (p - 3) - Lb.length)
                (by clear * - hlen_tot hp4 hpq hkh; omega)
              have htail : Lb.length ≤ Lc.length - 2 * (p - 3 - Lb.length) := by
                clear * - hlen_tot hp4 hpq hkh; omega
              have hLb_sum_ge : 2 * Lb.length ≤ Lb.sum := by
                have := list_length_mul_le_sum hLb_ge2; clear * - this; omega
              clear * - hL h2m htail hLb_sum_ge hsum_rel ho1_le_w ho2_le_w hLb_pos hw5; omega
          have hX4 : X = w ::ₘ o2 ::ₘ 2 ::ₘ {2} := by
            rw [hX_sp, hLb_nil]; simp only [Multiset.coe_nil, Multiset.add_zero, ← Multiset.singleton_add]; abel
          have hY4 : Y = w ::ₘ o1 ::ₘ (Lc : Multiset ℕ) := by
            rw [hY_sp]; simp only [Multiset.add_zero, Multiset.singleton_add]
          have hfail : w + 1 ≤ o1 + minSum Lc (p - 3) := by
            rw [hLb_nil] at hL
            simp only [List.length_nil, Nat.zero_min, Nat.sub_zero, maxSum, List.drop_nil,
              List.sum_nil, Nat.cast_zero, sub_zero] at hL
            clear * - hL; omega
          exact h3_b4_c4_yz hd_eq hp4 hpq hXs hYs hXYpq (by clear * - hw5; omega) ho1_odd ho1_ge3 ho1_le_w ho2_le_w
            hLc_sp.1 hLc_ge4 hLc_even hX4 hY4 hfail
    by_cases hb2 : 1 ≤ Bp.count 2
    · exact hco1_b2 B C hB_sum hC_sum hB_gcd hC_gcd hBC_pq hB_ge2 hC_ge2 hwB hB_le hwC hC_le hc2_ge2 hbo1 hco1 hb2
    · have hc2_1 : 1 ≤ Cp.count 2 := by clear * - hc2_ge2 hc2_split hb2; omega
      exact realizable_swap_bc (hco1_b2 C B hC_sum hB_sum hC_gcd hB_gcd (by rw [add_comm]; exact hBC_pq)
        hC_ge2 hB_ge2 hwC hC_le hwB hB_le (by rw [add_comm]; exact hc2_ge2) hco1 hbo1 hc2_1)

private lemma h3_s3_veqw_c2ge2 {d p q s w : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwB : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w)
    (hwC : w ∈ C) (hC_le : ∀ y ∈ C, y ≤ w)
    (hw5 : 5 ≤ w)
    (hc2_ge2 : 2 ≤ ((B.erase w) + (C.erase w)).count 2)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase w)).filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hle : ((B.erase w).filter Odd).card ≤ ((C.erase w).filter Odd).card
  · exact h3_s3_veqw_c2ge2_aux hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hBC_pq
      hB_ge2 hC_ge2 hwB hB_le hwC hC_le hw5 hc2_ge2 hodd_ge2 hle
  · exact realizable_swap_bc (h3_s3_veqw_c2ge2_aux hd_eq hp4 hpq hC_sum hB_sum hC_gcd hB_gcd
      (by rw [add_comm]; exact hBC_pq) hC_ge2 hB_ge2 hwC hC_le hwB hB_le hw5
      (by rw [add_comm]; exact hc2_ge2) (by rw [add_comm]; exact hodd_ge2) (by clear * - hle; omega))

private lemma proof_H1 :
    root_H1 := by
  intro d p q s w B C hp4 hpq hd_eq hB_sum hC_sum hB_gcd hC_gcd
    _hB4 _hC4 hBC_pq hB2 hC2 hwB hB_le hwC hC_le _hw4 hodd2 hcase
  rcases hcase with ⟨rfl, h2in⟩ | ⟨hw5, hc2_2⟩
  · exact h3_w4_v4 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hBC_pq hB2 hC2 hwB hB_le hwC hC_le h2in
  · exact h3_s3_veqw_c2ge2 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hBC_pq
      hB2 hC2 hwB hB_le hwC hC_le hw5 hc2_2 hodd2

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma exists_max_ivt_or_jump (Lb Lc : List ℕ)
    (hLb : Lb.Pairwise (· ≤ ·)) (hLc : Lc.Pairwise (· ≤ ·))
    {Gb Gc f_free : ℕ} (hGb : maxGapOk Gb Lb) (hGc : maxGapOk Gc Lc)
    {dres A B : ℤ} (hAB : A ≤ B)
    (hGb_le : (Gb : ℤ) ≤ B - A + 1) (hGc_le : (Gc : ℤ) ≤ B - A + 1)
    (hf_le : f_free ≤ Lb.length + Lc.length)
    (hU_lo : A ≤ dres + (maxSum Lc (f_free - (f_free - Lc.length)) : ℤ) -
      (minSum Lb (f_free - Lc.length) : ℤ))
    (hL_hi : dres + (minSum Lc (f_free - min Lb.length f_free) : ℤ) -
      (maxSum Lb (min Lb.length f_free) : ℤ) ≤ B) :
    (∃ (B1 B2 C1 C2 : Multiset ℕ),
      B1 + B2 = (Lb : Multiset ℕ) ∧ C1 + C2 = (Lc : Multiset ℕ) ∧
      B1.card + C1.card = f_free ∧
      A ≤ dres + (C1.sum : ℤ) - (B1.sum : ℤ) ∧
      dres + (C1.sum : ℤ) - (B1.sum : ℤ) ≤ B) ∨
    (∃ k0, f_free - Lc.length ≤ k0 ∧ k0 < min Lb.length f_free ∧
      B < dres + (minSum Lc (f_free - k0) : ℤ) - (maxSum Lb k0 : ℤ) ∧
      dres + (maxSum Lc (f_free - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) < A) := by
  have hk_le : f_free - Lc.length ≤ min Lb.length f_free := by clear * - hf_le; omega
  let P : ℕ → Prop := fun k => A ≤ dres + (maxSum Lc (f_free - k) : ℤ) - (minSum Lb k : ℤ)
  rcases exists_max_below (P := P) hk_le hU_lo with ⟨k0, hk0_lo, hk0_hi, hUk0, hmax_k0⟩
  by_cases hLk0 : dres + (minSum Lc (f_free - k0) : ℤ) - (maxSum Lb k0 : ℤ) ≤ B
  · left
    have hk0_b : k0 ≤ Lb.length := le_trans hk0_hi (min_le_left _ _)
    have hjc_c : f_free - k0 ≤ Lc.length := by clear * - hk0_lo; omega
    have hAB' : A - dres ≤ B - dres := by clear * - hAB; omega
    have hU' : A - dres ≤ (maxSum Lc (f_free - k0) : ℤ) - (minSum Lb k0 : ℤ) := by
      dsimp [P] at hUk0; clear * - hUk0; omega
    have hL' : (minSum Lc (f_free - k0) : ℤ) - (maxSum Lb k0 : ℤ) ≤ B - dres := by
      clear * - hLk0; omega
    have hGb' : (Gb : ℤ) ≤ (B - dres) - (A - dres) + 1 := by clear * - hGb_le; omega
    have hGc' : (Gc : ℤ) ≤ (B - dres) - (A - dres) + 1 := by clear * - hGc_le; omega
    rcases ivt_2sided Lb Lc hLb hLc hGb hGc hk0_b hjc_c hAB' hU' hL' hGb' hGc' with
      ⟨B1, B2, C1, C2, hBeq, hCeq, hBc, hCc, hlo, hhi⟩
    refine ⟨B1, B2, C1, C2, hBeq, hCeq, ?_, ?_, ?_⟩
    · have hk0_f : k0 ≤ f_free := le_trans hk0_hi (min_le_right _ _)
      clear * - hBc hCc hk0_f; omega
    · clear * - hlo; omega
    · clear * - hhi; omega
  · right
    have hk0_lt : k0 < min Lb.length f_free := by
      rcases eq_or_lt_of_le hk0_hi with rfl | hlt
      · exact absurd hL_hi hLk0
      · exact hlt
    have hUk1 : ¬ P (k0 + 1) := hmax_k0 hk0_lt
    dsimp [P] at hUk1
    exact ⟨k0, hk0_lo, hk0_lt, by clear * - hLk0; omega, by clear * - hUk1; omega⟩

private lemma m1_drop2_from_b1 {d p q s w v o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = v ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (_hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_b1r : 2 ∈ b1r) (ho1_mem : o1 ∈ b1r.erase 2 + c1r) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    {k0 : ℕ} (hk0_lo : (p - 3) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 3))
    (hLk0 : (w : ℤ) - 1 ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ))
    (hUk1 : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_b; omega
  have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos :=
    head_golden_crossing hLb_sort hk0_b
  have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
    have h := head_golden_crossing hLc_sort (k := jc - 1) (by clear * - hjc_pos hjc_le; omega)
    rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
  have hLb0_le : Lb[0]'hLb_pos ≤ w := hLb_le _ (List.getElem_mem hLb_pos)
  have hLc0_le : Lc[0]'hLc_pos ≤ v := hLc_le _ (List.getElem_mem hLc_pos)
  have hjc1_eq : p - 3 - (k0 + 1) = jc - 1 := by clear * - hk0_f hjc_def; omega
  rw [hjc1_eq] at hUk1
  have hLb_sp := list_split_take_drop Lb (k0 + 1) (by clear * - hk0_b; omega)
  set r_c : ℕ := Lc.length - (jc - 1) with hr_c_def
  have hr_c_pos : 1 ≤ r_c := by clear * - hjc_pos hjc_le hr_c_def; omega
  have hr_c_le : r_c ≤ Lc.length := by clear * - hjc_le hr_c_def; omega
  have hLc_td : Lc.take r_c ++ Lc.drop r_c = Lc := List.take_append_drop r_c Lc
  have htake_ne : Lc.take r_c ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left hr_c_le] at this
    simp at this; clear * - hr_c_pos this; omega
  have htake_hd : (Lc.take r_c).head htake_ne = Lc[0]'hLc_pos := by
    rw [List.head_eq_getElem_zero, List.getElem_take]
  have hLc_split_ms :
      ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)) +
      (((Lc.take r_c).tail : List ℕ) : Multiset ℕ) = (Lc : Multiset ℕ) := by
    have hcons : Lc[0]'hLc_pos :: (Lc.take r_c).tail = Lc.take r_c := by
      rw [← htake_hd, List.cons_head_tail]
    have h1 : ((Lc.take r_c : List ℕ) : Multiset ℕ) + ((Lc.drop r_c : List ℕ) : Multiset ℕ) =
        (Lc : Multiset ℕ) := by rw [Multiset.coe_add, hLc_td]
    rw [← hcons, multiset_coe_cons_eq] at h1
    rw [← h1]; simp only [Multiset.cons_add]; abel
  set B1 : Multiset ℕ := b1r.erase 2 + ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ)
  set B2 : Multiset ℕ := 2 ::ₘ (b2r + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ))
  set C1 : Multiset ℕ := c1r + ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ))
  set C2 : Multiset ℕ := c2r + (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)
  have hB12 : B1 + B2 = b1r + b2r + (Lb : Multiset ℕ) := by
    have h2e : 2 ::ₘ b1r.erase 2 = b1r := Multiset.cons_erase h2_b1r
    calc B1 + B2
        = (2 ::ₘ b1r.erase 2) + b2r + (((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
            ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)) := by
          dsimp only [B1, B2]; simp only [Multiset.cons_add, Multiset.add_cons]; abel
      _ = b1r + b2r + (Lb : Multiset ℕ) := by rw [h2e, hLb_sp.1]
  have hC12 : C1 + C2 = c1r + c2r + (Lc : Multiset ℕ) := by
    dsimp only [C1, C2]
    rw [← hLc_split_ms]; abel
  have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, hB12]
  have hC_eq' : C = v ::ₘ (C1 + C2) := by rw [hC_eq, hC12]
  have hB1_card : B1.card = b1r.card - 1 + (k0 + 1) := by
    dsimp only [B1]; rw [Multiset.card_add, Multiset.card_erase_of_mem h2_b1r, Nat.pred_eq_sub_one, hLb_sp.2.1]
  have hC1_card : C1.card = c1r.card + 1 + (jc - 1) := by
    dsimp only [C1]; rw [Multiset.card_add, Multiset.card_cons, Multiset.coe_card, List.length_drop]
    clear * - hr_c_def hr_c_le hjc_pos hjc_le; omega
  have hb1r_pos : 1 ≤ b1r.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h2_b1r)
  have hcard1 : B1.card + C1.card + 1 = p := by
    clear * - hB1_card hC1_card hc1r hb1r_pos hp4 hk0_f hjc_def hjc_pos; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have h1 : B.card = 1 + (B1.card + B2.card) := by
      rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (C1.card + C2.card) := by
      rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hcard1; omega
  have hB1_sum : B1.sum = b1r.sum - 2 + minSum Lb (k0 + 1) := by
    have h2e : 2 + (b1r.erase 2).sum = b1r.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase h2_b1r)
      simpa [Multiset.sum_cons] using this
    dsimp only [B1]; rw [Multiset.sum_add, hLb_sp.2.2]
    clear * - h2e; omega
  have hC1_sum : C1.sum = c1r.sum + Lc[0]'hLc_pos + maxSum Lc (jc - 1) := by
    dsimp only [C1]; rw [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_coe]
    change c1r.sum + (Lc[0]'hLc_pos + maxSum Lc (jc - 1)) = _
    omega
  have hb1r_sum_ge2 : 2 ≤ b1r.sum := Multiset.le_sum_of_mem h2_b1r
  set Δ' : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ)
  have hΔ'_lo : 1 ≤ Δ' := by
    dsimp only [Δ']
    clear * - hB1_sum hC1_sum hb1r_sum_ge2 hLk0 hgc_b hgc_c hLb0_le; omega
  have hΔ'_hi : Δ' ≤ 3 := by
    dsimp only [Δ']
    clear * - hB1_sum hC1_sum hb1r_sum_ge2 hUk1 hLc0_le; omega
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : w + (B1.sum + B2.sum) = v + (C1.sum + C2.sum) := by
    have h1 : w + (B1.sum + B2.sum) = d := by
      simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : v + (C1.sum + C2.sum) = d := by
      simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hsub2 : b2r + c2r ≤ B2 + C2 := by
    dsimp only [B2, C2]
    calc b2r + c2r ≤ (b2r + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)) +
            (c2r + (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)) :=
          add_le_add le_self_add le_self_add
      _ ≤ _ := add_le_add (Multiset.le_cons_self _ _) le_rfl
  have h2_B2C2 : 2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 h2_p2
  have ho2_B2C2 : o2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 ho2_mem
  have hsafe2 : ∃ r1 r2, r1 ∈ B2 + C2 ∧ r2 ∈ B2 + C2 ∧
      ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B2 + C2 :=
    ⟨2, o2, h2_B2C2, ho2_B2C2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
  have ho1_B1C1 : o1 ∈ B1 + C1 := by
    have hsub1 : b1r.erase 2 + c1r ≤ B1 + C1 :=
      add_le_add le_self_add le_self_add
    exact Multiset.mem_of_le hsub1 ho1_mem
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  -- Helper: given valid (w1, w2, v1, v2) with w1 - v1 = Δ', build T1 and glue!
  have hfinish : ∀ w1 w2 v1 v2 : ℕ,
      1 ≤ w1 → 1 ≤ w2 → 1 ≤ v1 → 1 ≤ v2 →
      w1 + w2 = w → v1 + v2 = v →
      (w1 : ℤ) - (v1 : ℤ) = Δ' →
      ((w2 ≠ v2) ∨ (w2 = 3 ∧ v2 = 3)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro w1 w2 v1 v2 hw1 hw2 hv1 hv2 hw_eq hv_eq hdiff h2ok
    have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
    have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
    have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2 := by
      rcases h2ok with hne2 | ⟨rfl, rfl⟩
      · exact edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
          (Or.inl ⟨hne2, hsafe2⟩)
      · exact edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
          (Or.inr ⟨rfl, rfl, h2_B2C2, hsafe2⟩)
    have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
      have habs : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = Δ'.toNat := by
        rw [hdiff]; clear * - hΔ'_lo; omega
      have hne1 : w1 ≠ v1 := by clear * - hdiff hΔ'_lo; omega
      by_cases h1 : Δ' = 1
      · exact edgeAt_of_diff_one_or_empty hw1 hv1 (by clear * - hdiff h1; omega)
          hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
      · by_cases h2 : Δ' = 2
        · have habs2 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 2 := by clear * - hdiff h2; omega
          exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
            (by rw [habs2]; exact Multiset.mem_cons_self _ _)
            (Multiset.mem_cons_of_mem ho1_B1C1) (coprime_two_of_odd ho1_odd)
        · have h3 : Δ' = 3 := by clear * - hΔ'_lo hΔ'_hi h1 h2; omega
          have habs3 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 3 := by clear * - hdiff h3; omega
          by_cases hall3 : ∀ x ∈ B1 + C1, 3 ∣ x
          · -- Every element of B1 + C1 is divisible by 3!
            -- Since Δ' = 3: Lc[0] = v, so 3 ∣ v, hence v ≥ 6 (since v ≥ 4)!
            -- And Lb[0] ≥ w - 2 ≥ 5, so every element of Lb in B1 is ≥ 6!
            -- Every element of C1 from Lc is v ≥ 6! Only o1 (at most 1 element) can be 3!
            have hLc0_eq_v : Lc[0]'hLc_pos = v := by
              dsimp only [Δ'] at h3
              clear * - h3 hB1_sum hC1_sum hb1r_sum_ge2 hUk1 hLc0_le; omega
            have hLb0_ge : w - 2 ≤ Lb[0]'hLb_pos := by
              dsimp only [Δ'] at h3
              clear * - h3 hB1_sum hC1_sum hb1r_sum_ge2 hLk0 hUk1 hgc_b hgc_c hLc0_eq_v; omega
            have hv_mem_C1 : v ∈ B1 + C1 := by
              rw [← hLc0_eq_v]
              exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
            have h3_dvd_v : 3 ∣ v := hall3 v hv_mem_C1
            have hv6 : 6 ≤ v := by
              rcases h3_dvd_v with ⟨m, hm⟩; clear * - hv4 hm; omega
            have hcard_er : (b1r.erase 2 + c1r).card = 1 := by
              rw [Multiset.card_add, Multiset.card_erase_of_mem h2_b1r, Nat.pred_eq_sub_one]
              clear * - hc1r hb1r_pos; omega
            have h1_eq : b1r.erase 2 + c1r = {o1} := by
              rcases Multiset.card_eq_one.mp hcard_er with ⟨u, hu⟩
              have : o1 = u := by
                have := ho1_mem; rw [hu, Multiset.mem_singleton] at this; exact this
              rwa [this]
            have hrest_ge6 : ∀ x ∈ ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
                ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)), 6 ≤ x := by
              intro x hx
              have h3x : 3 ∣ x := by
                apply hall3
                have hsub : ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
                    ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)) ≤ B1 + C1 :=
                  add_le_add le_add_self le_add_self
                exact Multiset.mem_of_le hsub hx
              rcases Multiset.mem_add.mp hx with hxb | hxc
              · have hxb' : x ∈ Lb := List.mem_of_mem_take (Multiset.mem_coe.mp hxb)
                rcases List.getElem_of_mem hxb' with ⟨i, hi, rfl⟩
                have hge0 : Lb[0]'hLb_pos ≤ Lb[i]'hi :=
                  list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
                rcases h3x with ⟨m, hm⟩
                clear * - hLb0_ge hge0 hv6 hvw hm; omega
              · rcases Multiset.mem_cons.mp hxc with rfl | hxc'
                · clear * - hLc0_eq_v hv6; omega
                · have hxc'' : x ∈ Lc := List.mem_of_mem_drop (Multiset.mem_coe.mp hxc')
                  rcases List.getElem_of_mem hxc'' with ⟨i, hi, rfl⟩
                  have hge0 : Lc[0]'hLc_pos ≤ Lc[i]'hi :=
                    list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
                  clear * - hLc0_eq_v hge0 hv6; omega
            have ho1_ge3 : 3 ≤ o1 := by
              have h3o := hall3 o1 ho1_B1C1
              have h2o : 2 ≤ o1 := by
                rcases Multiset.mem_add.mp ho1_B1C1 with h | h
                · exact hB1_ge2 o1 h
                · exact hC1_ge2 o1 h
              rcases h3o with ⟨m, hm⟩; clear * - h2o hm; omega
            have hsum_ge : 6 * (B1.card + C1.card) ≤ B1.sum + C1.sum + 3 := by
              set R := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) +
                ((Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ))
              have hBC1_eq : B1 + C1 = o1 ::ₘ R := by
                have hsplit : B1 + C1 = (b1r.erase 2 + c1r) + R := by
                  dsimp only [B1, C1, R]; abel
                rw [hsplit, h1_eq, Multiset.singleton_add]
              have hR_sum : R.card * 6 ≤ R.sum := multiset_sum_ge_mul_card hrest_ge6
              have hcs : B1.card + C1.card = R.card + 1 := by
                have := congrArg Multiset.card hBC1_eq
                simpa [Multiset.card_add, Multiset.card_cons] using this
              have hss : B1.sum + C1.sum = o1 + R.sum := by
                have := congrArg Multiset.sum hBC1_eq
                simpa [Multiset.sum_add, Multiset.sum_cons] using this
              clear * - hR_sum hcs hss ho1_ge3; omega
            have hbound3 : 3 * (B1.card + C1.card) ≤ max B1.sum C1.sum := by
              have hC_eq_B3 : C1.sum = B1.sum + 3 := by dsimp only [Δ'] at h3; clear * - h3; omega
              clear * - hsum_ge hC_eq_B3; omega
            exact edgeAt_of_mem_r_ge_or_empty hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
              rfl hbal1.symm (by rw [habs3]; exact Multiset.mem_cons_self _ _) hbound3
          · push Not at hall3
            rcases hall3 with ⟨u, hu_mem, hu_ndvd⟩
            have hcop3 : Nat.Coprime 3 u := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu_ndvd
            exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
              (by rw [habs3]; exact Multiset.mem_cons_self _ _)
              (Multiset.mem_cons_of_mem hu_mem) hcop3
    exact glue_2edge_driver hd_eq hB_eq' hC_eq' hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
      hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2
  -- Now choose (w1, w2, v1, v2) with w1 - v1 = Δ' ∈ [1, 3] ≤ w - 2!
  by_cases htie : Δ' = (w : ℤ) - (v : ℤ)
  · exact hfinish (w - 3) 3 (v - 3) 3 (by clear * - hv4 hvw; omega) (by decide)
      (by clear * - hv4; omega) (by decide) (by clear * - hv4 hvw; omega)
      (by clear * - hv4; omega) (by clear * - htie hv4 hvw; omega) (Or.inr ⟨rfl, rfl⟩)
  · rcases choose_w1_v1_ne (wg := w) (vg := v) (Δ := Δ') (by clear * - hv4 hvw; omega) (by clear * - hv4; omega)
      (by clear * - hv4 hΔ'_lo; omega) (by clear * - hv4 hvw hΔ'_hi; omega)
      (by clear * - hΔ'_lo; omega) htie with
      ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, _, hne2⟩
    exact hfinish w1 w2 v1 v2 hw1 hw2 hv1 hv2 hw_eq hv_eq hdiff (Or.inl hne2)

/-- Core Drop-2-from-C1 jump-killer for `4 ≤ v < w` (when `2 ∈ c1r`):
    at a jump `k0` with `w - 1 ≤ L(k0)` and `U(k0 + 1) ≤ 1 - v`, dropping `2 ∈ c1r` into `C2`
    and pulling `Lb[0]` into `B1` at index `k0` produces `Δ' = L(k0) - Lb[0] - 2 ∈ {-3, -2, -1}`,
    closing `H3` whenever `Δ' ∈ {-1, -2}` OR (`Δ' = -3 ∧ 5 ≤ v ∧ (6 ≤ v ∨ ¬ ∀ x ∈ B1'+C1', 3 ∣ x)`). -/

private lemma m1_drop2_from_c1 {d p q s w v o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = v ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (_hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_c1r : 2 ∈ c1r) (ho1_mem : o1 ∈ b1r + c1r.erase 2) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    {k0 : ℕ} (hk0_lo : (p - 3) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 3))
    (hLk0 : (w : ℤ) - 1 ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ))
    (hUk1 : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ))
    (hnot_v4_3 : (∀ h : 0 < Lb.length, Lb[0]'h = w →
      ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 →
      5 ≤ v ∧ (6 ≤ v ∨ ¬ 3 ∣ o1 ∨ ∃ y ∈ Lc.take (p - 3 - k0), ¬ 3 ∣ y))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_b; omega
  have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos :=
    head_golden_crossing hLb_sort hk0_b
  have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
    have h := head_golden_crossing hLc_sort (k := jc - 1) (by clear * - hjc_pos hjc_le; omega)
    rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
  have hLb0_le : Lb[0]'hLb_pos ≤ w := hLb_le _ (List.getElem_mem hLb_pos)
  have hLc0_le : Lc[0]'hLc_pos ≤ v := hLc_le _ (List.getElem_mem hLc_pos)
  have hjc1_eq : p - 3 - (k0 + 1) = jc - 1 := by clear * - hk0_f hjc_def; omega
  rw [hjc1_eq] at hUk1
  -- Split Lc at jc (take/drop), split Lb at r_b = Lb.length - k0 (take head + drop)
  have hLc_sp := list_split_take_drop Lc jc hjc_le
  set r_b : ℕ := Lb.length - k0 with hr_b_def
  have hr_b_pos : 1 ≤ r_b := by clear * - hk0_b hr_b_def; omega
  have hr_b_le : r_b ≤ Lb.length := by clear * - hk0_b hr_b_def; omega
  have hLb_td : Lb.take r_b ++ Lb.drop r_b = Lb := List.take_append_drop r_b Lb
  have htake_ne : Lb.take r_b ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left hr_b_le] at this
    simp at this; clear * - hr_b_pos this; omega
  have htake_hd : (Lb.take r_b).head htake_ne = Lb[0]'hLb_pos := by
    rw [List.head_eq_getElem_zero, List.getElem_take]
  have hLb_split_ms :
      ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
      (((Lb.take r_b).tail : List ℕ) : Multiset ℕ) = (Lb : Multiset ℕ) := by
    have hcons : Lb[0]'hLb_pos :: (Lb.take r_b).tail = Lb.take r_b := by
      rw [← htake_hd, List.cons_head_tail]
    have h1 : ((Lb.take r_b : List ℕ) : Multiset ℕ) + ((Lb.drop r_b : List ℕ) : Multiset ℕ) =
        (Lb : Multiset ℕ) := by rw [Multiset.coe_add, hLb_td]
    rw [← hcons, multiset_coe_cons_eq] at h1
    rw [← h1]; simp only [Multiset.cons_add]; abel
  set B1 : Multiset ℕ := b1r + ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ))
  set B2 : Multiset ℕ := b2r + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ)
  set C1 : Multiset ℕ := c1r.erase 2 + ((Lc.take jc : List ℕ) : Multiset ℕ)
  set C2 : Multiset ℕ := 2 ::ₘ (c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ))
  have hB12 : B1 + B2 = b1r + b2r + (Lb : Multiset ℕ) := by
    dsimp only [B1, B2]; rw [← hLb_split_ms]; abel
  have hC12 : C1 + C2 = c1r + c2r + (Lc : Multiset ℕ) := by
    have h2e : 2 ::ₘ c1r.erase 2 = c1r := Multiset.cons_erase h2_c1r
    calc C1 + C2
        = (2 ::ₘ c1r.erase 2) + c2r + (((Lc.take jc : List ℕ) : Multiset ℕ) +
            ((Lc.drop jc : List ℕ) : Multiset ℕ)) := by
          dsimp only [C1, C2]; simp only [Multiset.cons_add, Multiset.add_cons]; abel
      _ = c1r + c2r + (Lc : Multiset ℕ) := by rw [h2e, hLc_sp.1]
  have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, hB12]
  have hC_eq' : C = v ::ₘ (C1 + C2) := by rw [hC_eq, hC12]
  have hc1r_pos : 1 ≤ c1r.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h2_c1r)
  have hB1_card : B1.card = b1r.card + 1 + k0 := by
    dsimp only [B1]; rw [Multiset.card_add, Multiset.card_cons, Multiset.coe_card, List.length_drop]
    clear * - hr_b_def hr_b_le hk0_b; omega
  have hC1_card : C1.card = c1r.card - 1 + jc := by
    dsimp only [C1]; rw [Multiset.card_add, Multiset.card_erase_of_mem h2_c1r, Nat.pred_eq_sub_one, hLc_sp.2.1]
  have hcard1 : B1.card + C1.card + 1 = p := by
    clear * - hB1_card hC1_card hc1r hc1r_pos hp4 hk0_f hjc_def; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have h1 : B.card = 1 + (B1.card + B2.card) := by
      rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (C1.card + C2.card) := by
      rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hcard1; omega
  have hB1_sum : B1.sum = b1r.sum + Lb[0]'hLb_pos + maxSum Lb k0 := by
    dsimp only [B1]; rw [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_coe]
    change b1r.sum + (Lb[0]'hLb_pos + maxSum Lb k0) = _
    omega
  have hC1_sum : C1.sum = c1r.sum - 2 + minSum Lc jc := by
    have h2e : 2 + (c1r.erase 2).sum = c1r.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase h2_c1r)
      simpa [Multiset.sum_cons] using this
    dsimp only [C1]; rw [Multiset.sum_add, hLc_sp.2.2]
    clear * - h2e; omega
  have hc1r_sum_ge2 : 2 ≤ c1r.sum := Multiset.le_sum_of_mem h2_c1r
  set Δ' : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ)
  have hΔ'_lo : -3 ≤ Δ' := by
    dsimp only [Δ']
    clear * - hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_le; omega
  have hΔ'_hi : Δ' ≤ -1 := by
    dsimp only [Δ']
    clear * - hB1_sum hC1_sum hc1r_sum_ge2 hUk1 hgc_b hgc_c hLc0_le; omega
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : w + (B1.sum + B2.sum) = v + (C1.sum + C2.sum) := by
    have h1 : w + (B1.sum + B2.sum) = d := by
      simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : v + (C1.sum + C2.sum) = d := by
      simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hsub2 : b2r + c2r ≤ B2 + C2 := by
    dsimp only [B2, C2]
    calc b2r + c2r ≤ (b2r + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ)) +
            (c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ)) :=
          add_le_add le_self_add le_self_add
      _ ≤ _ := add_le_add le_rfl (Multiset.le_cons_self _ _)
  have h2_B2C2 : 2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 h2_p2
  have ho2_B2C2 : o2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 ho2_mem
  have hsafe2 : ∃ r1 r2, r1 ∈ B2 + C2 ∧ r2 ∈ B2 + C2 ∧
      ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ B2 + C2 :=
    ⟨2, o2, h2_B2C2, ho2_B2C2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
  have ho1_B1C1 : o1 ∈ B1 + C1 := by
    have hsub1 : b1r + c1r.erase 2 ≤ B1 + C1 :=
      add_le_add le_self_add le_self_add
    exact Multiset.mem_of_le hsub1 ho1_mem
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  have hlo_valid : 2 - (v : ℤ) ≤ Δ' := by
    by_cases h3 : Δ' = -3
    · have hLb0_eq_w : Lb[0]'hLb_pos = w := by
        dsimp only [Δ'] at h3
        clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_le; omega
      have hLk0_eq : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 := by
        dsimp only [Δ'] at h3
        clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_eq_w; omega
      have hv5 := (hnot_v4_3 hLb_pos hLb0_eq_w hLk0_eq).1
      clear * - hv5 h3; omega
    · clear * - hv4 hΔ'_lo h3; omega
  rcases choose_w1_v1_ne (wg := w) (vg := v) (Δ := Δ')
      (by clear * - hv4 hvw; omega) (by clear * - hv4; omega)
      hlo_valid (by clear * - hv4 hvw hΔ'_hi; omega)
      (by clear * - hΔ'_hi; omega) (by clear * - hv4 hvw hΔ'_hi; omega) with
      ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
  have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
  have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
  have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2 :=
    edgeAt_of_safe_or_empty hw2 hv2 hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm (Or.inl ⟨hne2, hsafe2⟩)
  have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    by_cases h1 : Δ' = -1
    · exact edgeAt_of_diff_one_or_empty hw1 hv1 (by clear * - hdiff h1; omega)
        hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
    · by_cases h2 : Δ' = -2
      · have habs2 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 2 := by clear * - hdiff h2; omega
        exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
          (by rw [habs2]; exact Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem ho1_B1C1) (coprime_two_of_odd ho1_odd)
      · have h3 : Δ' = -3 := by clear * - hΔ'_lo hΔ'_hi h1 h2; omega
        have habs3 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 3 := by clear * - hdiff h3; omega
        have hLb0_eq_w : Lb[0]'hLb_pos = w := by
          dsimp only [Δ'] at h3
          clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_le; omega
        have hLk0_eq : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 := by
          dsimp only [Δ'] at h3
          clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0 hLb0_eq_w; omega
        have hLc0_ge : v - 2 ≤ Lc[0]'hLc_pos := by
          dsimp only [Δ'] at h3
          clear * - h3 hB1_sum hC1_sum hc1r_sum_ge2 hLk0_eq hUk1 hgc_b hgc_c hLb0_eq_w; omega
        by_cases hall3 : ∀ x ∈ B1 + C1, 3 ∣ x
        · have hv6_or := (hnot_v4_3 hLb_pos hLb0_eq_w hLk0_eq).2
          have hv6 : 6 ≤ v := by
            rcases hv6_or with h6 | hno1 | ⟨y, hy_tk, hny⟩
            · exact h6
            · exact absurd (hall3 o1 ho1_B1C1) hno1
            · exfalso
              have hy_mem : y ∈ B1 + C1 :=
                Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy_tk))))
              exact hny (hall3 y hy_mem)
          have hcard_er : (b1r + c1r.erase 2).card = 1 := by
            rw [Multiset.card_add, Multiset.card_erase_of_mem h2_c1r, Nat.pred_eq_sub_one]
            clear * - hc1r hc1r_pos; omega
          have h1_eq : b1r + c1r.erase 2 = {o1} := by
            rcases Multiset.card_eq_one.mp hcard_er with ⟨u, hu⟩
            have : o1 = u := by
              have := ho1_mem; rw [hu, Multiset.mem_singleton] at this; exact this
            rwa [this]
          have hrest_ge6 : ∀ x ∈ ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
              ((Lc.take jc : List ℕ) : Multiset ℕ), 6 ≤ x := by
            intro x hx
            have h3x : 3 ∣ x := by
              apply hall3
              have hsub : ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
                  ((Lc.take jc : List ℕ) : Multiset ℕ) ≤ B1 + C1 :=
                add_le_add le_add_self le_add_self
              exact Multiset.mem_of_le hsub hx
            rcases Multiset.mem_add.mp hx with hxb | hxc
            · rcases Multiset.mem_cons.mp hxb with rfl | hxb'
              · clear * - hLb0_eq_w hv6 hvw; omega
              · have hxb'' : x ∈ Lb := List.mem_of_mem_drop (Multiset.mem_coe.mp hxb')
                rcases List.getElem_of_mem hxb'' with ⟨i, hi, rfl⟩
                have hge0 : Lb[0]'hLb_pos ≤ Lb[i]'hi :=
                  list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
                clear * - hLb0_eq_w hge0 hv6 hvw; omega
            · have hxc' : x ∈ Lc := List.mem_of_mem_take (Multiset.mem_coe.mp hxc)
              rcases List.getElem_of_mem hxc' with ⟨i, hi, rfl⟩
              have hge0 : Lc[0]'hLc_pos ≤ Lc[i]'hi :=
                list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
              rcases h3x with ⟨m, hm⟩
              clear * - hLc0_ge hge0 hv6 hm; omega
          have ho1_ge3 : 3 ≤ o1 := by
            have h3o := hall3 o1 ho1_B1C1
            have h2o : 2 ≤ o1 := by
              rcases Multiset.mem_add.mp ho1_B1C1 with h | h
              · exact hB1_ge2 o1 h
              · exact hC1_ge2 o1 h
            rcases h3o with ⟨m, hm⟩; clear * - h2o hm; omega
          have hsum_ge : 6 * (B1.card + C1.card) ≤ B1.sum + C1.sum + 3 := by
            set R := ((Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)) +
              ((Lc.take jc : List ℕ) : Multiset ℕ)
            have hBC1_eq : B1 + C1 = o1 ::ₘ R := by
              have hsplit : B1 + C1 = (b1r + c1r.erase 2) + R := by
                dsimp only [B1, C1, R]; abel
              rw [hsplit, h1_eq, Multiset.singleton_add]
            have hR_sum : R.card * 6 ≤ R.sum := multiset_sum_ge_mul_card hrest_ge6
            have hcs : B1.card + C1.card = R.card + 1 := by
              have := congrArg Multiset.card hBC1_eq
              simpa [Multiset.card_add, Multiset.card_cons] using this
            have hss : B1.sum + C1.sum = o1 + R.sum := by
              have := congrArg Multiset.sum hBC1_eq
              simpa [Multiset.sum_add, Multiset.sum_cons] using this
            clear * - hR_sum hcs hss ho1_ge3; omega
          have hbound3 : 3 * (B1.card + C1.card) ≤ max B1.sum C1.sum := by
            have hB_eq_C3 : B1.sum = C1.sum + 3 := by dsimp only [Δ'] at h3; clear * - h3; omega
            clear * - hsum_ge hB_eq_C3; omega
          exact edgeAt_of_mem_r_ge_or_empty hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
            rfl hbal1.symm (by rw [habs3]; exact Multiset.mem_cons_self _ _) hbound3
        · push Not at hall3
          rcases hall3 with ⟨u, hu_mem, hu_ndvd⟩
          have hcop3 : Nat.Coprime 3 u := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu_ndvd
          exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
            (by rw [habs3]; exact Multiset.mem_cons_self _ _)
            (Multiset.mem_cons_of_mem hu_mem) hcop3
  exact glue_2edge_driver hd_eq hB_eq' hC_eq' hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
    hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

private lemma multiset_extract_max {M : Multiset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h1 : 1 ≤ (M.filter P).card) :
    ∃ a R, P a ∧ M = a ::ₘ R ∧ ∀ x ∈ M, P x → x ≤ a := by
  have hne : M.filter P ≠ 0 := by intro h; rw [h] at h1; simp at h1
  rcases multiset_max_exists hne with ⟨a, ha_f, hmax⟩
  have ha_m : a ∈ M := (Multiset.mem_filter.mp ha_f).1
  have ha_p : P a := (Multiset.mem_filter.mp ha_f).2
  refine ⟨a, M.erase a, ha_p, (Multiset.cons_erase ha_m).symm, ?_⟩
  intro x hx hpx
  exact hmax x (Multiset.mem_filter.mpr ⟨hx, hpx⟩)

private lemma m1_full_window_b1 {d p q s w v o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = v ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_b1r : 2 ∈ b1r) (ho1_mem : o1 ∈ b1r.erase 2 + c1r) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    (hU_lo : 2 - (v : ℤ) ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ))
    (hL_hi : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
    have h1 : B.card = 1 + (b1r.card + b2r.card + Lb.length) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    have h2 : C.card = 1 + (c1r.card + c2r.card + Lc.length) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hc1r hc2r hp4 hpq; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds hLb_ge2 hLb_le
  have hGc : maxGapOk (v - 2) Lc := maxGapOk_of_bounds hLc_ge2 hLc_le
  rcases exists_max_ivt_or_jump Lb Lc hLb_sort hLc_sort hGb hGc
      (f_free := p - 3) (dres := (c1r.sum : ℤ) - (b1r.sum : ℤ)) (A := 2 - (v : ℤ)) (B := (w : ℤ) - 2)
      (by clear * - hv4 hvw; omega) (by clear * - hv4 hvw; omega) (by clear * - hv4 hvw; omega)
      (by clear * - hlen_tot hp4 hpq; omega)
      hU_lo hL_hi with
      ⟨B1f, B2f, C1f, C2f, hBf, hCf, hcardf, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
  · set B1 := b1r + B1f; set B2 := b2r + B2f; set C1 := c1r + C1f; set C2 := c2r + C2f
    have hB_eq' : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, ← hBf]; dsimp only [B1, B2]; abel
    have hC_eq' : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, ← hCf]; dsimp only [C1, C2]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]; rw [Multiset.card_add, Multiset.card_add]
      clear * - hc1r hcardf hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by
        rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by
        rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) =
        ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
      dsimp only [B1, C1]; simp only [Multiset.sum_add, Nat.cast_add]; ring
    have hsub1 : b1r + c1r ≤ B1 + C1 := add_le_add le_self_add le_self_add
    have hsub2 : b2r + c2r ≤ B2 + C2 := add_le_add le_self_add le_self_add
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_of_le hsub1 (Multiset.mem_add.mpr (Or.inl h2_b1r))
    have ho1_1 : o1 ∈ B1 + C1 := Multiset.mem_of_le hsub1
      (Multiset.mem_of_le (add_le_add (Multiset.erase_le 2 b1r) le_rfl) ho1_mem)
    have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 h2_p2
    have ho2_2 : o2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 ho2_mem
    exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (by clear * - hv4 hvw; omega) (by clear * - hv4; omega) (by clear * - hvw; omega)
      hB_eq' hC_eq' hcard1 hcard2 (hΔ_eq ▸ hlo) (hΔ_eq ▸ hhi)
      ⟨2, o1, h2_1, ho1_1, coprime_to_no_div_pair (coprime_two_of_odd ho1_odd)⟩
      ⟨2, o2, h2_2, ho2_2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
      (Or.inr ⟨hv4, hvw, h2_1⟩) (Or.inr ⟨hv4, hvw, h2_2⟩)
  · exact m1_drop2_from_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le hLc_le hv4 hvw
      hLb_sort hLc_sort hB_eq hC_eq hc1r hc2r hBC_pq h2_b1r ho1_mem ho1_odd h2_p2 ho2_mem ho2_odd
      hk0_lo hk0_lt (by clear * - hLk0; omega) (by clear * - hUk1; omega)

private lemma m1_full_window_c1 {d p q s w v o1 o2 : ℕ}
    {B C b1r c1r b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b1r + b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = v ::ₘ (c1r + c2r + (Lc : Multiset ℕ)))
    (hc1r : b1r.card + c1r.card = 2) (hc2r : b2r.card + c2r.card = 2)
    (hBC_pq : B.card + C.card = p + q)
    (h2_c1r : 2 ∈ c1r) (ho1_mem : o1 ∈ b1r + c1r.erase 2) (ho1_odd : Odd o1)
    (h2_p2 : 2 ∈ b2r + c2r) (ho2_mem : o2 ∈ b2r + c2r) (ho2_odd : Odd o2)
    (hU_lo : 2 - (v : ℤ) ≤ ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ))
    (hL_hi : ((c1r.sum : ℤ) - (b1r.sum : ℤ)) +
      (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2)
    (hnot_v4_3 : ∀ k0, (p - 3) - Lc.length ≤ k0 → k0 < min Lb.length (p - 3) →
      (h : 0 < Lb.length) → Lb[0]'h = w →
      ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 →
      ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (maxSum Lc (p - 3 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ) →
      5 ≤ v ∧ (6 ≤ v ∨ ¬ 3 ∣ o1 ∨ ∃ y ∈ Lc.take (p - 3 - k0), ¬ 3 ∣ y)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
    have h1 : B.card = 1 + (b1r.card + b2r.card + Lb.length) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    have h2 : C.card = 1 + (c1r.card + c2r.card + Lc.length) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_add, Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hc1r hc2r hp4 hpq; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds hLb_ge2 hLb_le
  have hGc : maxGapOk (v - 2) Lc := maxGapOk_of_bounds hLc_ge2 hLc_le
  rcases exists_max_ivt_or_jump Lb Lc hLb_sort hLc_sort hGb hGc
      (f_free := p - 3) (dres := (c1r.sum : ℤ) - (b1r.sum : ℤ)) (A := 2 - (v : ℤ)) (B := (w : ℤ) - 2)
      (by clear * - hv4 hvw; omega) (by clear * - hv4 hvw; omega) (by clear * - hv4 hvw; omega)
      (by clear * - hlen_tot hp4 hpq; omega)
      hU_lo hL_hi with
      ⟨B1f, B2f, C1f, C2f, hBf, hCf, hcardf, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
  · set B1 := b1r + B1f; set B2 := b2r + B2f; set C1 := c1r + C1f; set C2 := c2r + C2f
    have hB_eq' : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, ← hBf]; dsimp only [B1, B2]; abel
    have hC_eq' : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, ← hCf]; dsimp only [C1, C2]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]; rw [Multiset.card_add, Multiset.card_add]
      clear * - hc1r hcardf hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by
        rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by
        rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) =
        ((c1r.sum : ℤ) - (b1r.sum : ℤ)) + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
      dsimp only [B1, C1]; simp only [Multiset.sum_add, Nat.cast_add]; ring
    have hsub1 : b1r + c1r ≤ B1 + C1 := add_le_add le_self_add le_self_add
    have hsub2 : b2r + c2r ≤ B2 + C2 := add_le_add le_self_add le_self_add
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_of_le hsub1 (Multiset.mem_add.mpr (Or.inr h2_c1r))
    have ho1_1 : o1 ∈ B1 + C1 := Multiset.mem_of_le hsub1
      (Multiset.mem_of_le (add_le_add le_rfl (Multiset.erase_le 2 c1r)) ho1_mem)
    have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 h2_p2
    have ho2_2 : o2 ∈ B2 + C2 := Multiset.mem_of_le hsub2 ho2_mem
    exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (by clear * - hv4 hvw; omega) (by clear * - hv4; omega) (by clear * - hvw; omega)
      hB_eq' hC_eq' hcard1 hcard2 (hΔ_eq ▸ hlo) (hΔ_eq ▸ hhi)
      ⟨2, o1, h2_1, ho1_1, coprime_to_no_div_pair (coprime_two_of_odd ho1_odd)⟩
      ⟨2, o2, h2_2, ho2_2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
      (Or.inr ⟨hv4, hvw, h2_1⟩) (Or.inr ⟨hv4, hvw, h2_2⟩)
  · exact m1_drop2_from_c1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le hLc_le hv4 hvw
      hLb_sort hLc_sort hB_eq hC_eq hc1r hc2r hBC_pq h2_c1r ho1_mem ho1_odd h2_p2 ho2_mem ho2_odd
      hk0_lo hk0_lt (by clear * - hLk0; omega) (by clear * - hUk1; omega)
      (fun h h0 hEq => hnot_v4_3 k0 hk0_lo hk0_lt h h0 hEq (by clear * - hUk1; omega))

/-- Closed-form `C_4 + T1 + T2` (`glue_c4_yz`) for `B = (w, o2, 2, 2)`, `C = (v, o1) + Lc`
    where `Lc` is all even `≥ 4`, `4 ≤ v < w`, `o1 ≤ v`, `o2 ≤ w` odd, and `o1 + minSum Lc (p - 3) ≥ w + 1`.
    ZERO exceptions to infinity! -/

private lemma h3_v4_jump_corner {d p q s w o2 : ℕ} {B C : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw5 : 5 ≤ w) (_ho2_odd : Odd o2)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (_hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_even : ∀ y ∈ Lc, Even y) (hLc_le4 : ∀ y ∈ Lc, y ≤ 4)
    (hB_eq : B = w ::ₘ ({o2} + (Lb : Multiset ℕ)))
    (hC_eq : C = 4 ::ₘ ((2 ::ₘ {3}) + (2 ::ₘ (Lc : Multiset ℕ))))
    {k0 : ℕ} (hk0_lo : (p - 3) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 3))
    (hLb0_eq : Lb[0]'(by have := lt_of_lt_of_le hk0_lt (min_le_left _ _); omega) = w)
    (hLk0_eq : (5 : ℤ) + (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 3 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLb_all_w : ∀ x ∈ Lb, x = w := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hge : Lb[0]'(by omega) ≤ Lb[i]'hi := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
    have hle : Lb[i]'hi ≤ w := hLb_le _ (List.getElem_mem hi)
    clear * - hge hle hLb0_eq; omega
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length w := by
    have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := w) (fun x hx =>
      hLb_all_w x (Multiset.mem_coe.mp hx))
    simpa [Multiset.coe_card] using this
  have hmaxLb : maxSum Lb k0 = k0 * w := by
    have h1 : ∀ x ∈ Lb.drop (Lb.length - k0), x = w := fun x hx => hLb_all_w x (List.mem_of_mem_drop hx)
    have h2 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k0)) (a := w) (fun x hx => (h1 x hx).ge)
    have h3 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k0)) (a := w) (fun x hx => (h1 x hx).le)
    rw [List.length_drop, show Lb.length - (Lb.length - k0) = k0 by clear * - hk0_b; omega] at h2 h3
    change (Lb.drop (Lb.length - k0)).sum = k0 * w; clear * - h2 h3; omega
  have hminLc_eq : 6 + minSum Lc jc = (k0 + 1) * w := by
    rw [hmaxLb] at hLk0_eq
    have h1 : (5 : ℤ) + (minSum Lc jc : ℤ) - ((k0 * w : ℕ) : ℤ) = (w : ℤ) - 1 := hLk0_eq
    have h2 : (6 : ℤ) + (minSum Lc jc : ℤ) = ((k0 + 1 : ℕ) : ℤ) * (w : ℤ) := by
      push_cast at h1 ⊢; linarith only [h1]
    exact_mod_cast h2
  have hLc_sp := list_split_take_drop Lc jc hjc_le
  have hLb_split_rep : (Lb : Multiset ℕ) =
      Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0) w := by
    rw [hLb_rep, ← Multiset.replicate_add, show k0 + (Lb.length - k0) = Lb.length by clear * - hk0_b; omega]
  by_cases hcase : k0 = 0 ∨ Odd w
  · -- Swap 3 ↔ 2 at k0: B1 = w^{k0}, C1 = {2, 2} + Lc.take jc, Δ = w - 2!
    set B1 : Multiset ℕ := Multiset.replicate k0 w
    set B2 : Multiset ℕ := o2 ::ₘ Multiset.replicate (Lb.length - k0) w
    set C1 : Multiset ℕ := 2 ::ₘ 2 ::ₘ ((Lc.take jc : List ℕ) : Multiset ℕ)
    set C2 : Multiset ℕ := 3 ::ₘ ((Lc.drop jc : List ℕ) : Multiset ℕ)
    have hB_eq' : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, hLb_split_rep]; dsimp only [B1, B2]
      simp only [← Multiset.singleton_add]; abel
    have hC_eq' : C = 4 ::ₘ (C1 + C2) := by
      rw [hC_eq, ← hLc_sp.1]; dsimp only [C1, C2]
      simp only [← Multiset.singleton_add]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]
      rw [Multiset.card_replicate, Multiset.card_cons, Multiset.card_cons, hLc_sp.2.1]
      clear * - hjc_def hk0_f hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by
        rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by
        rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hB1_sum : B1.sum = k0 * w := by simp [B1]
    have hC1_sum : C1.sum = 4 + minSum Lc jc := by
      dsimp only [C1]; rw [Multiset.sum_cons, Multiset.sum_cons, hLc_sp.2.2]; omega
    have hbal1 : (w - 1) + B1.sum = 1 + C1.sum := by
      have hmul : (k0 + 1) * w = k0 * w + w := Nat.succ_mul k0 w
      clear * - hB1_sum hC1_sum hminLc_eq hmul hw5; omega
    have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
    have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
    have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
    have hbal2 : 1 + B2.sum = 3 + C2.sum := by
      have h1 : w + (B1.sum + B2.sum) = d := by
        simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
      have h2 : 4 + (C1.sum + C2.sum) = d := by
        simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
      clear * - h1 h2 hbal1 hw5; omega
    have ht1 : HasMultiTreeEdgeAt ((w - 1) + B1.sum) ((w - 1) ::ₘ B1) (1 ::ₘ C1) (w - 1) 1 := by
      by_cases hk0_0 : k0 = 0
      · subst hk0_0
        have hB1_0 : B1 = 0 := by simp [B1]
        rw [hB1_0, Multiset.sum_zero, add_zero]
        exact singleton_star_edgeAt (by decide) Multiset.cons_ne_zero
          (fun y hy => by have := hC1_ge2 y hy; clear * - this; omega) (by simpa [hB1_0] using hbal1.symm)
      · have hw_odd : Odd w := hcase.resolve_left hk0_0
        have hw_mem : w ∈ B1 := Multiset.mem_replicate.mpr ⟨hk0_0, rfl⟩
        exact edgeAt_of_coprime_or_empty (by clear * - hw5; omega) (by decide)
          (by clear * - hw5; omega) hB1_ge2 hC1_ge2 (by clear * - hp4 hcard1; omega) rfl hbal1.symm
          (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
          (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hw_mem)))
          (coprime_two_of_odd hw_odd)
    have ht2 : HasMultiTreeEdgeAt (1 + B2.sum) (1 ::ₘ B2) (3 ::ₘ C2) 1 3 := by
      have habs2 : Int.natAbs (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 2 := by decide
      exact edgeAt_of_coprime_or_empty (by decide) (by decide) (by decide)
        hB2_ge2 hC2_ge2 (by clear * - hp4 hpq hcard2; omega) rfl hbal2.symm
        (by rw [habs2]; exact Multiset.mem_cons_self _ _)
        (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
        (coprime_two_of_odd (by exact ⟨1, by decide⟩))
    exact glue_2edge_driver hd_eq hB_eq' hC_eq' (by clear * - hw5; omega) (by decide)
      hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by clear * - hw5; omega) (by decide) (by decide) (by decide) ht1 ht2
  · -- k0 ≥ 1 and Even w (so w ≥ 6, w - 3 ≥ 3 is ODD!): C_4([3, 3], [4, 2]) + T1 + T2!
    push Not at hcase
    rcases hcase with ⟨hk0_ne, hw_not_odd⟩
    have hw_even : Even w := Nat.not_odd_iff_even.mp hw_not_odd
    have hw6 : 6 ≤ w := by rcases hw_even with ⟨m, rfl⟩; clear * - hw5; omega
    have hw3_odd : Odd (w - 3) := by
      rcases hw_even with ⟨m, rfl⟩
      refine ⟨m - 2, ?_⟩; clear * - hw6; omega
    have hLb_ge2_len : 2 ≤ Lb.length := by clear * - hk0_ne hk0_b; omega
    have hLb_rep2 : (Lb : Multiset ℕ) =
        w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - 1 - k0) w) := by
      rw [hLb_rep]
      have h1 : Lb.length = (Lb.length - 1) + 1 := by clear * - hLb_ge2_len; omega
      have h2 : Lb.length - 1 = k0 + (Lb.length - 1 - k0) := by clear * - hk0_b; omega
      conv_lhs => rw [h1, Multiset.replicate_succ, h2, Multiset.replicate_add]
    set B1 : Multiset ℕ := Multiset.replicate k0 w
    set B2 : Multiset ℕ := o2 ::ₘ Multiset.replicate (Lb.length - 1 - k0) w
    set C1 : Multiset ℕ := 3 ::ₘ ((Lc.take jc : List ℕ) : Multiset ℕ)
    set C2 : Multiset ℕ := 2 ::ₘ ((Lc.drop jc : List ℕ) : Multiset ℕ)
    have hB_g : B = (3 + (w - 3)) ::ₘ (3 + (w - 3)) ::ₘ (B1 + B2) := by
      rw [hB_eq, hLb_rep2, show 3 + (w - 3) = w by clear * - hw6; omega]
      dsimp only [B1, B2]
      simp only [← Multiset.singleton_add]; abel
    have hC_g : C = 4 ::ₘ 2 ::ₘ (C1 + C2) := by
      rw [hC_eq, ← hLc_sp.1]; dsimp only [C1, C2]
      simp only [← Multiset.singleton_add]; abel
    have hC1_sum : C1.sum = 3 + minSum Lc jc := by
      dsimp only [C1]; rw [Multiset.sum_cons, hLc_sp.2.2]
    have hB1_sum : B1.sum = k0 * w := by simp [B1]
    have hbal1 : (w - 3) + B1.sum = C1.sum := by
      have hmul : (k0 + 1) * w = k0 * w + w := Nat.succ_mul k0 w
      clear * - hB1_sum hC1_sum hminLc_eq hmul hw6; omega
    have hbal2 : (w - 3) + B2.sum = C2.sum := by
      have h1 : B.sum = w + w + B1.sum + B2.sum := by
        have := congrArg Multiset.sum hB_g
        simp only [Multiset.sum_cons, Multiset.sum_add, show 3 + (w - 3) = w by clear * - hw6; omega] at this
        clear * - this; omega
      have h2 : C.sum = 4 + 2 + C1.sum + C2.sum := by
        have := congrArg Multiset.sum hC_g
        simp only [Multiset.sum_cons, Multiset.sum_add] at this
        clear * - this; omega
      clear * - hB_sum hC_sum h1 h2 hbal1 hw6; omega
    have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
    have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
    have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
    have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
      hB_ge2 x (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx))))
    -- In T1, Lc.take jc is nonempty (jc ≥ 1) and all elements ∈ {2, 4} (even and ≤ 4), so coprime to odd w - 3!
    have hLc_tk_ne : Lc.take jc ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, Nat.min_eq_left hjc_le] at this
      simp at this; clear * - hjc_pos this; omega
    obtain ⟨y0, hy0_mem⟩ := List.exists_mem_of_ne_nil _ hLc_tk_ne
    have hy0_even : Even y0 := hLc_even y0 (List.mem_of_mem_take hy0_mem)
    have hy0_le4 : y0 ≤ 4 := hLc_le4 y0 (List.mem_of_mem_take hy0_mem)
    have hy0_ge2 : 2 ≤ y0 := hC1_ge2 y0 (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy0_mem))
    have hcop_y0 : Nat.Coprime y0 (w - 3) := by
      have hy0_24 : y0 = 2 ∨ y0 = 4 := by
        rcases hy0_even with ⟨t, rfl⟩; clear * - hy0_ge2 hy0_le4; omega
      rcases hy0_24 with rfl | rfl
      · exact coprime_two_of_odd hw3_odd
      · have h2 := coprime_two_of_odd hw3_odd
        exact show Nat.Coprime (2 * 2) (w - 3) from h2.mul_left h2
    have hgcd1 : (((w - 3) ::ₘ B1) + C1).gcd = 1 := by
      have hd1 : (((w - 3) ::ₘ B1) + C1).gcd ∣ y0 :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy0_mem))))
      have hd2 : (((w - 3) ::ₘ B1) + C1).gcd ∣ (w - 3) :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      exact Nat.eq_one_of_dvd_one (hcop_y0 ▸ Nat.dvd_gcd hd1 hd2)
    have hgcd2 : (((w - 3) ::ₘ B2) + C2).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_two_odd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) hw3_odd
    have h1_le : B1.card + C1.card ≤ C1.sum := by
      have h1 := multiset_sum_ge_mul_card hB1_ge2
      have h2 := multiset_sum_ge_mul_card hC1_ge2
      clear * - h1 h2 hbal1 hw6; omega
    have h2_le : B2.card + C2.card ≤ C2.sum := by
      have h1 := multiset_sum_ge_mul_card hB2_ge2
      have h2 := multiset_sum_ge_mul_card hC2_ge2
      clear * - h1 h2 hbal2 hw6; omega
    have hT1 : HasMultiTree C1.sum ((w - 3) ::ₘ B1) C1 :=
      universal_multiTree _ rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - hw6; omega
          · have h2 := hB1_ge2 x hx'; clear * - h2; omega)
        (fun y hy => by have h2 := hC1_ge2 y hy; clear * - h2; omega)
        (by rw [Multiset.sum_cons]; exact hbal1) rfl
        (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - h1_le; omega)
    have hT2 : HasMultiTree C2.sum ((w - 3) ::ₘ B2) C2 :=
      universal_multiTree _ rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - hw6; omega
          · have h2 := hB2_ge2 x hx'; clear * - h2; omega)
        (fun y hy => by have h2 := hC2_ge2 y hy; clear * - h2; omega)
        (by rw [Multiset.sum_cons]; exact hbal2) rfl
        (by rw [hgcd2, one_mul, Multiset.card_cons]; clear * - h2_le; omega)
    have hc1 : 2 + (B1.card + C1.card) = p := by
      dsimp only [B1, C1]; rw [Multiset.card_replicate, Multiset.card_cons, hLc_sp.2.1]
      clear * - hjc_def hk0_f hp4; omega
    have hc2 : 2 + (B2.card + C2.card) = q := by
      have h1 : B.card = 2 + (B1.card + B2.card) := by
        rw [hB_g, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 2 + (C1.card + C2.card) := by
        rw [hC_g, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hc1; omega
    have hd12 : 3 + 3 + C1.sum + C2.sum = d := by
      have h2 : C.sum = 4 + 2 + C1.sum + C2.sum := by
        have := congrArg Multiset.sum hC_g
        simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
      clear * - hC_sum h2; omega
    exact glue_c4_two_y (by decide) (by decide) (by decide) (by decide) (by decide)
      hd_eq hd12 hB_g hC_g hc1 hc2 h1_le h2_le hT1 hT2

/-- Closed-form resolver for `co = 0` with `C = (v, 2^{c2})` (`5 ≤ v < w`, `v` odd, `bo ≥ 2`).
    Either `M1(w, v)` with `b1r = {o1}, c1r = {2}`, `b2r = {o2}, c2r = {2}` has valid endpoints
    (closing via `m1_full_window_c1` with vacuous `hnot_v4_3` since `Lc` is all `2`s!),
    OR `o1 ≥ v + 2*(p - 3) + 2 ⇒ w ≥ 2*p + 1` and `c2 ≥ 3*p`, closing via `V2(w, 2)` singleton star! -/

private lemma h3_co0_v2k {d p q s w v c2 : ℕ} {B C Bp : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y) (hB_le : ∀ x ∈ B, x ≤ w)
    (hv5 : 5 ≤ v) (hv_odd : Odd v) (hvw : v < w) (hc2_ge3 : 3 ≤ c2)
    (hB_eq : B = w ::ₘ Bp) (hC_eq : C = v ::ₘ Multiset.replicate c2 2)
    (hbo2 : 2 ≤ (Bp.filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases multiset_extract_two hbo2 with ⟨o1, o2, B_rest, ho1_odd, ho2_odd, ho1_le_o2, hBp_eq, _⟩
  have hLb_spec := multiset_sort_spec B_rest
  set Lb := B_rest.sort (· ≤ ·)
  set Lc : List ℕ := List.replicate (c2 - 2) 2
  have hLb_sort : Lb.Pairwise (· ≤ ·) := hLb_spec.1
  have hLc_sort : Lc.Pairwise (· ≤ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hB_split : B = w ::ₘ (({o1} : Multiset ℕ) + {o2} + (Lb : Multiset ℕ)) := by
    rw [hB_eq, hBp_eq, hLb_spec.2.1]; simp only [← Multiset.singleton_add]; abel
  have hC_split : C = v ::ₘ (({2} : Multiset ℕ) + {2} + (Lc : Multiset ℕ)) := by
    rw [hC_eq]
    have hrep : Multiset.replicate c2 2 = 2 ::ₘ 2 ::ₘ (Lc : Multiset ℕ) := by
      have hc2_eq : c2 = (c2 - 2) + 1 + 1 := by clear * - hc2_ge3; omega
      conv_lhs => rw [hc2_eq, Multiset.replicate_succ, Multiset.replicate_succ]
      rfl
    rw [hrep]; simp only [← Multiset.singleton_add]; abel
  have hlen_tot : Lb.length + (c2 - 2) = p + q - 6 := by
    have h1 : B.card = 3 + Lb.length := by rw [hB_split]; simp [Multiset.coe_card]; omega
    have h2 : C.card = 1 + c2 := by rw [hC_eq]; simp; omega
    clear * - hBC_pq h1 h2 hc2_ge3 hp4 hpq; omega
  have hsum_rel : w + o1 + o2 + Lb.sum = v + 2 * c2 := by
    have h1 : B.sum = w + o1 + o2 + Lb.sum := by
      rw [hB_split]; simp [Multiset.sum_coe]; omega
    have h2 : C.sum = v + 2 * c2 := by
      rw [hC_eq]; simp; ring
    clear * - hB_sum hC_sum h1 h2; omega
  have ho1_ge3 : 3 ≤ o1 := by
    have h2 := hB_ge2 o1 (by rw [hB_eq, hBp_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rcases ho1_odd with ⟨m, rfl⟩; clear * - h2; omega
  have ho2_le_w : o2 ≤ w :=
    hB_le o2 (by rw [hB_eq, hBp_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_len : Lc.length = c2 - 2 := List.length_replicate
  have hLc_min : ∀ k, k ≤ c2 - 2 → minSum Lc k = 2 * k := by
    intro k hk; simp [minSum, Lc, List.take_replicate, Nat.min_eq_left hk]; ring
  have hLc_max : ∀ k, k ≤ c2 - 2 → maxSum Lc k = 2 * k := by
    intro k hk; simp [maxSum, Lc, List.drop_replicate]; clear * - hk; omega
  -- Check U_lo ≥ 2 - v!
  by_cases hU : 2 - (v : ℤ) ≤ ((({2} : Multiset ℕ).sum : ℤ) - (({o1} : Multiset ℕ).sum : ℤ)) +
      (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ)
  · -- Prove L_hi ≤ w - 2 unconditionally!
    have hL : ((({2} : Multiset ℕ).sum : ℤ) - (({o1} : Multiset ℕ).sum : ℤ)) +
        (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
      simp only [Multiset.sum_singleton]
      by_cases hkb : p - 3 ≤ Lb.length
      · rw [Nat.min_eq_right hkb, Nat.sub_self, hLc_min 0 (Nat.zero_le _)]
        clear * - ho1_ge3 hv5 hvw; omega
      · push Not at hkb
        rw [Nat.min_eq_left (le_of_lt hkb)]
        have hrem_le : p - 3 - Lb.length ≤ c2 - 2 := by clear * - hlen_tot hp4 hpq; omega
        rw [hLc_min _ hrem_le]
        have hmax_all : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
        rw [hmax_all]
        have h2rem : 2 * (p - 3 - Lb.length) ≤ c2 - 2 := by clear * - hlen_tot hp4 hpq; omega
        clear * - h2rem hsum_rel ho1_ge3 ho1_le_o2 ho2_le_w hv5 hvw; omega
    exact m1_full_window_c1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le
      (fun y hy => by rw [List.mem_replicate.mp hy |>.2]; clear * - hv5; omega)
      (by clear * - hv5; omega) hvw hLb_sort hLc_sort hB_split hC_split (by simp) (by simp) hBC_pq
      (Multiset.mem_singleton_self 2) (by simp) ho1_odd
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))) ho2_odd
      hU hL (fun k0 hk0_lo hk0_lt _ _ _ _ => by
        refine ⟨hv5, Or.inr (Or.inr ⟨2, ?_, by decide⟩)⟩
        have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
        have htk_le : p - 3 - k0 ≤ c2 - 2 := by clear * - hk0_lo hk0_f hLc_len; omega
        simp [Lc, List.take_replicate, Nat.min_eq_left htk_le]
        clear * - hk0_f; omega)
  · -- Negation of hU forces k_lo = 0 and o1 ≥ v + 2*(p - 3) + 2 ⇒ w ≥ 2*p + 1 and c2 ≥ p + 1!
    push Not at hU
    simp only [Multiset.sum_singleton] at hU
    have hklo0 : p - 3 ≤ c2 - 2 := by
      by_contra hlt; push Not at hlt
      have hsub_eq : p - 3 - ((p - 3) - Lc.length) = c2 - 2 := by clear * - hlt hLc_len; omega
      rw [hsub_eq, hLc_max (c2 - 2) le_rfl, hLc_len] at hU
      have h2k : 2 * ((p - 3) - (c2 - 2)) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hlt; omega
      have h2m := two_mul_minSum_add_tail_le_sum hLb_sort hLb_ge2 h2k
      clear * - hU h2m hsum_rel ho1_le_o2 hv5 hvw hlt; omega
    have hsub0 : (p - 3) - Lc.length = 0 := by clear * - hklo0 hLc_len; omega
    rw [hsub0, Nat.sub_zero, hLc_max (p - 3) hklo0] at hU
    have hmin0 : minSum Lb 0 = 0 := by simp [minSum]
    rw [hmin0] at hU
    -- o1 > v + 2*(p - 3); since both o1 and v are odd, o1 ≥ v + 2*(p - 3) + 2!
    have ho1_ge : v + 2 * p - 4 ≤ o1 := by
      rcases ho1_odd with ⟨a, rfl⟩; rcases hv_odd with ⟨b, rfl⟩
      clear * - hU hp4; omega
    have hw_ge : 2 * p + 1 ≤ w := by clear * - ho1_ge ho1_le_o2 ho2_le_w hv5 hp4; omega
    have hc2_ge : p + 1 ≤ c2 := by
      clear * - hsum_rel ho1_ge ho1_le_o2 ho2_le_w hv5 hp4; omega
    -- V2(w, 2) singleton star: B1 = 0, C1 = 2^{p - 1}, B2 = Bp, C2 = v ::ₘ 2^{c2 - p}!
    set B1 : Multiset ℕ := 0
    set B2 : Multiset ℕ := Bp
    set C1 : Multiset ℕ := Multiset.replicate (p - 1) 2
    set C2 : Multiset ℕ := v ::ₘ Multiset.replicate (c2 - p) 2
    have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq]; simp [B1, B2]
    have hC_eq' : C = 2 ::ₘ (C1 + C2) := by
      rw [hC_eq]
      have hc2_sp : Multiset.replicate c2 2 = 2 ::ₘ (Multiset.replicate (p - 1) 2 + Multiset.replicate (c2 - p) 2) := by
        rw [← Multiset.replicate_add, show (p - 1) + (c2 - p) = c2 - 1 by clear * - hc2_ge hp4; omega]
        conv_lhs => rw [show c2 = (c2 - 1) + 1 by clear * - hc2_ge hp4; omega, Multiset.replicate_succ]
      rw [hc2_sp]; dsimp only [C1, C2]
      simp only [← Multiset.singleton_add]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1, C1]; simp; clear * - hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by
        rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by
        rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hC1_sum : C1.sum = 2 * (p - 1) := by dsimp only [C1]; simp; ring
    have hw1_ge : 2 ≤ 1 + 2 * (p - 1) := by clear * - hp4; omega
    have hw2_ge : 2 ≤ w - (1 + 2 * (p - 1)) := by clear * - hw_ge hp4; omega
    have hbal1 : (1 + 2 * (p - 1)) + B1.sum = 1 + C1.sum := by
      simp [B1, hC1_sum]
    have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
    have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => by
      rw [(Multiset.mem_replicate.mp hy).2]
    have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
    have hbal2 : (w - (1 + 2 * (p - 1))) + B2.sum = 1 + C2.sum := by
      have h1 : w + (B1.sum + B2.sum) = d := by
        simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
      have h2 : 2 + (C1.sum + C2.sum) = d := by
        simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
      clear * - h1 h2 hbal1 hw_ge hp4; omega
    have ht1 : HasMultiTreeEdgeAt ((1 + 2 * (p - 1)) + B1.sum) ((1 + 2 * (p - 1)) ::ₘ B1) (1 ::ₘ C1)
        (1 + 2 * (p - 1)) 1 := by
      have hC1_ne : C1 ≠ 0 := by
        intro h; have := congrArg Multiset.card h
        simp [C1] at this; clear * - this hp4; omega
      dsimp only [B1]; rw [Multiset.sum_zero, add_zero]
      exact singleton_star_edgeAt (by decide) hC1_ne (fun y hy => by have := hC1_ge2 y hy; omega)
        (by rw [hC1_sum])
    have ht2 : HasMultiTreeEdgeAt ((w - (1 + 2 * (p - 1))) + B2.sum)
        ((w - (1 + 2 * (p - 1))) ::ₘ B2) (1 ::ₘ C2) (w - (1 + 2 * (p - 1))) 1 := by
      have h2_C2 : 2 ∈ C2 := Multiset.mem_cons_of_mem
        (Multiset.mem_replicate.mpr ⟨by clear * - hc2_ge; omega, rfl⟩)
      have hv_C2 : v ∈ C2 := Multiset.mem_cons_self _ _
      exact edgeAt_of_coprime_or_empty (by clear * - hw2_ge; omega) (by decide)
        (by clear * - hw2_ge; omega) hB2_ge2 hC2_ge2 (by clear * - hp4 hpq hcard2; omega) rfl hbal2.symm
        (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h2_C2)))
        (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hv_C2)))
        (coprime_two_of_odd hv_odd)
    exact glue_2edge_driver hd_eq hB_eq' hC_eq' (by clear * - hw_ge hp4; omega) (by decide)
      hcard1 hcard2 hB_sum hbal1 (fun x hx => by simp [B1] at hx) hC1_ge2 hB2_ge2 hC2_ge2
      (by clear * - hw1_ge; omega) (by decide) (by clear * - hw2_ge; omega) (by decide) ht1 ht2

private lemma h3_s3_vltw_co2 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw_mem : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w)
    (hv_mem : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hc2_ge2 : 2 ≤ ((B.erase w) + (C.erase v)).count 2)
    (hco2 : 2 ≤ ((C.erase v).filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Bp := B.erase w; set Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hw_mem).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hv_mem).symm
  have hBp_ge2 : ∀ x ∈ Bp, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_ge2 : ∀ y ∈ Cp, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hBp_le : ∀ x ∈ Bp, x ≤ w := fun x hx => hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_le : ∀ y ∈ Cp, y ≤ v := fun y hy => hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hc2_split : Bp.count 2 + Cp.count 2 = (Bp + Cp).count 2 := (Multiset.count_add 2 Bp Cp).symm
  rcases multiset_extract_two hco2 with ⟨o1, o2, Cp_no, ho1_odd, ho2_odd, ho1_le_o2, hCp_no, _⟩
  have ho1_ge3 : 3 ≤ o1 := by
    have h2 := hCp_ge2 o1 (by rw [hCp_no]; exact Multiset.mem_cons_self _ _)
    rcases ho1_odd with ⟨m, rfl⟩; clear * - h2; omega
  have ho2_ge3 : 3 ≤ o2 := by clear * - ho1_ge3 ho1_le_o2; omega
  have ho1_le_v : o1 ≤ v := hCp_le o1 (by rw [hCp_no]; exact Multiset.mem_cons_self _ _)
  have ho2_le_v : o2 ≤ v := hCp_le o2 (by rw [hCp_no]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  by_cases hb2 : 1 ≤ Bp.count 2
  · -- Subcase 3.1a: 2 ∈ Bp -> b1r = {2}, c1r = {o1}
    have h2_Bp : 2 ∈ Bp := Multiset.count_pos.mp (by clear * - hb2; omega)
    set Bp1 := Bp.erase 2
    have hBp1 : Bp = 2 ::ₘ Bp1 := (Multiset.cons_erase h2_Bp).symm
    by_cases hb2_2 : 1 ≤ Bp1.count 2
    · -- Both 2s in Bp: b2r = {2}, c2r = {o2}
      have h2_Bp1 : 2 ∈ Bp1 := Multiset.count_pos.mp (by clear * - hb2_2; omega)
      set B_rest := Bp1.erase 2
      have hLb_sp := multiset_sort_spec B_rest; set Lb := B_rest.sort (· ≤ ·)
      have hLc_sp := multiset_sort_spec Cp_no; set Lc := Cp_no.sort (· ≤ ·)
      have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + {2} + (Lb : Multiset ℕ)) := by
        rw [hB_eq, hBp1, ← Multiset.cons_erase h2_Bp1, hLb_sp.2.1]
        simp only [← Multiset.singleton_add]; abel
      have hC_sp : C = v ::ₘ (({o1} : Multiset ℕ) + {o2} + (Lc : Multiset ℕ)) := by
        rw [hC_eq, hCp_no, hLc_sp.2.1]; simp only [← Multiset.singleton_add]; abel
      have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
        have h1 : B.card = 3 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        have h2 : C.card = 3 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
        clear * - hBC_pq h1 h2 hp4 hpq; omega
      have hsum_rel : w + 4 + Lb.sum = v + o1 + o2 + Lc.sum := by
        have h1 : B.sum = w + 4 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
        have h2 : C.sum = v + o1 + o2 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
        clear * - hB_sum hC_sum h1 h2; omega
      have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
        hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
      have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
        hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
      have hU : 2 - (v : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
        simp only [Multiset.sum_singleton]
        by_cases hkl : p - 3 ≤ Lc.length
        · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
          rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
          clear * - ho1_ge3 hv4; omega
        · push Not at hkl
          have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
          rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
          have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
          clear * - h2m hsum_rel ho1_ge3 ho1_le_v ho2_le_v hv4 hvw; omega
      have hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
        simp only [Multiset.sum_singleton]
        by_cases hkh : p - 3 ≤ Lb.length
        · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
          clear * - ho1_le_v hvw; omega
        · push Not at hkh
          rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
          have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
          clear * - h2m hsum_rel ho1_le_v ho2_ge3 hv4 hvw; omega
      exact m1_full_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
        (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
        (fun y hy => hC_le y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
        hv4 hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
        (Multiset.mem_singleton_self 2) (by simp) ho1_odd
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 2)))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self o2))) ho2_odd hU hL
    · -- One 2 in Bp and one 2 in Cp_no: b1r = {2}, c1r = {o1}, b2r = 0, c2r = {2, o2}
      have h2_Cp : 1 ≤ Cp.count 2 := by
        have hb1 : Bp.count 2 = 1 := by
          rw [hBp1, Multiset.count_cons_self]; clear * - hb2_2; omega
        clear * - hc2_ge2 hc2_split hb1; omega
      have h2_Cp_no : 2 ∈ Cp_no := by
        have hc : Cp.count 2 = Cp_no.count 2 := by
          rw [hCp_no, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega),
            Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
        exact Multiset.count_pos.mp (by clear * - h2_Cp hc; omega)
      set C_rest := Cp_no.erase 2
      have hLb_sp := multiset_sort_spec Bp1; set Lb := Bp1.sort (· ≤ ·)
      have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
      have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + 0 + (Lb : Multiset ℕ)) := by
        rw [hB_eq, hBp1, hLb_sp.2.1]; simp only [Multiset.singleton_add, Multiset.add_zero]
      have hC_sp : C = v ::ₘ (({o1} : Multiset ℕ) + (2 ::ₘ {o2}) + (Lc : Multiset ℕ)) := by
        rw [hC_eq, hCp_no, ← Multiset.cons_erase h2_Cp_no, hLc_sp.2.1]
        simp only [← Multiset.singleton_add]; abel
      have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
        have h1 : B.card = 2 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        have h2 : C.card = 4 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
        clear * - hBC_pq h1 h2 hp4 hpq; omega
      have hsum_rel : w + 2 + Lb.sum = v + o1 + o2 + 2 + Lc.sum := by
        have h1 : B.sum = w + 2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
        have h2 : C.sum = v + o1 + o2 + 2 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
        clear * - hB_sum hC_sum h1 h2; omega
      have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
        hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
      have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
        hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
      have hU : 2 - (v : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
        simp only [Multiset.sum_singleton]
        by_cases hkl : p - 3 ≤ Lc.length
        · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
          rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
          clear * - ho1_ge3 hv4; omega
        · push Not at hkl
          have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
          rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
          have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
          clear * - h2m hsum_rel ho1_ge3 ho1_le_v ho2_le_v hv4 hvw; omega
      have hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
        simp only [Multiset.sum_singleton]
        by_cases hkh : p - 3 ≤ Lb.length
        · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
          clear * - ho1_le_v hvw; omega
        · push Not at hkh
          rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
          have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
          clear * - h2m hsum_rel ho1_le_v ho2_ge3 hv4 hvw; omega
      exact m1_full_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
        (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
        (fun y hy => hC_le y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
        hv4 hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
        (Multiset.mem_singleton_self 2) (by simp) ho1_odd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
  · -- Subcase 3.1b: 2 ∉ Bp (so c2 ≥ 2 and ∀ x ∈ Bp, 3 ≤ x): b1r = 0, c1r = {2, o1}, b2r = 0, c2r = {2, o2}
    have hBp_no2 : 2 ∉ Bp := by
      intro h; exact hb2 (Multiset.count_pos.mpr h)
    have hBp_ge3 : ∀ x ∈ Bp, 3 ≤ x := fun x hx => by
      have h2 := hBp_ge2 x hx
      have hne : x ≠ 2 := fun h => hBp_no2 (h ▸ hx)
      clear * - h2 hne; omega
    have hc2_no : 2 ≤ Cp_no.count 2 := by
      have hb0 : Bp.count 2 = 0 := by clear * - hb2; omega
      have hc : Cp.count 2 = Cp_no.count 2 := by
        rw [hCp_no, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega),
          Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
      clear * - hc2_ge2 hc2_split hb0 hc; omega
    rcases multiset_sub_replicate hc2_no with ⟨C_rest, hCp_rep⟩
    have hLb_sp := multiset_sort_spec Bp; set Lb := Bp.sort (· ≤ ·)
    have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
    have hB_sp : B = w ::ₘ ((0 : Multiset ℕ) + 0 + (Lb : Multiset ℕ)) := by
      rw [hB_eq, hLb_sp.2.1]; simp
    have hC_sp : C = v ::ₘ ((2 ::ₘ {o1}) + (2 ::ₘ {o2}) + (Lc : Multiset ℕ)) := by
      rw [hC_eq, hCp_no, hCp_rep, hLc_sp.2.1]
      have hrep2 : Multiset.replicate 2 2 = 2 ::ₘ {2} := by decide
      rw [hrep2]; simp only [← Multiset.singleton_add]; abel
    have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
      have h1 : B.card = 1 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
      have h2 : C.card = 5 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
      clear * - hBC_pq h1 h2 hp4 hpq; omega
    have hsum_rel : w + Lb.sum = v + o1 + o2 + 4 + Lc.sum := by
      have h1 : B.sum = w + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]
      have h2 : C.sum = v + o1 + o2 + 4 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
      clear * - hB_sum hC_sum h1 h2; omega
    have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => hBp_ge3 x (hLb_sp.2.2.2.2 x |>.mp hx)
    have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
    have hU : 2 - (v : ℤ) ≤ (((2 ::ₘ ({o1} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
        (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
      simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
      by_cases hkl : p - 3 ≤ Lc.length
      · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
        rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
        clear * - ho1_ge3 hv4; omega
      · push Not at hkl
        have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
        rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
        have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
        have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 (fun x hx => by have := hLb_ge3 x hx; omega) h2k
        clear * - h2m hsum_rel ho1_ge3 ho1_le_v ho2_le_v hv4 hvw; omega
    have hL : (((2 ::ₘ ({o1} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
        (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
      simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
      by_cases hkh : p - 3 ≤ Lb.length
      · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
        have h3 : (p - 3) * 3 ≤ maxSum Lb (p - 3) := by
          have := list_length_mul_le_sum (L := Lb.drop (Lb.length - (p - 3))) (a := 3)
            (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
          rw [List.length_drop, show Lb.length - (Lb.length - (p - 3)) = p - 3 by clear * - hkh; omega] at this
          exact this
        clear * - h3 ho1_le_v hvw hp4; omega
      · push Not at hkh
        rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
        have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
        have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
        clear * - h2m hsum_rel ho1_le_v ho2_ge3 hv4 hvw; omega
    exact m1_full_window_c1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
      (fun x hx => hBp_le x (hLb_sp.2.2.2.2 x |>.mp hx))
      (fun y hy => hC_le y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
      hv4 hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
      (Multiset.mem_cons_self _ _) (by simp) ho1_odd
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
      (fun _ _ _ hpos hLb0 _ _ => by
        -- Lb = Bp sorted: Lb[0] = w contradicts B.gcd = 1!
        exfalso
        have hall_w : ∀ x ∈ B, w ∣ x := by
          intro x hx
          rw [hB_eq] at hx
          rcases Multiset.mem_cons.mp hx with rfl | hxp
          · exact dvd_refl _
          · have hxL : x ∈ Lb := (hLb_sp.2.2.2.2 x).mpr hxp
            rcases List.getElem_of_mem hxL with ⟨i, hi, rfl⟩
            have hge : Lb[0]'hpos ≤ Lb[i]'hi := list_getElem_mono_of_pairwise hLb_sp.1 (Nat.zero_le i) hi
            have hle : Lb[i]'hi ≤ w := hBp_le _ hxp
            rw [show Lb[i]'hi = w by clear * - hge hle hLb0; omega]
        have hdvd : w ∣ B.gcd := Multiset.dvd_gcd.mpr hall_w
        rw [hB_gcd] at hdvd
        have := Nat.le_of_dvd Nat.one_pos hdvd; clear * - this hv4 hvw; omega)

private lemma h3_s3_vltw_co1 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_card4 : 4 ≤ B.card) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw_mem : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w)
    (hv_mem : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hc2_ge2 : 2 ≤ ((B.erase w) + (C.erase v)).count 2)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card)
    (hco2 : ¬ 2 ≤ ((C.erase v).filter Odd).card)
    (hco1 : 1 ≤ ((C.erase v).filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Bp := B.erase w; set Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hw_mem).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hv_mem).symm
  have hBp_ge2 : ∀ x ∈ Bp, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_ge2 : ∀ y ∈ Cp, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hBp_le : ∀ x ∈ Bp, x ≤ w := fun x hx => hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_le : ∀ y ∈ Cp, y ≤ v := fun y hy => hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hodd_split : (Bp.filter Odd).card + (Cp.filter Odd).card = ((Bp + Cp).filter Odd).card := by
    rw [Multiset.filter_add, Multiset.card_add]
  have hc2_split : Bp.count 2 + Cp.count 2 = (Bp + Cp).count 2 := (Multiset.count_add 2 Bp Cp).symm
  have hbo1 : 1 ≤ (Bp.filter Odd).card := by clear * - hco2 hodd_ge2 hodd_split; omega
  rcases multiset_extract_min hco1 with ⟨o1, Cp_ev, ho1_odd, hCp_o1, _⟩
  have hCp_ev_even : ∀ y ∈ Cp_ev, Even y := by
    intro y hy
    by_contra hnot
    have hy_odd : Odd y := Nat.not_even_iff_odd.mp hnot
    have h2 : 2 ≤ (Cp.filter Odd).card := by
      rw [hCp_o1, Multiset.filter_cons_of_pos _ ho1_odd, Multiset.card_cons]
      have : 1 ≤ (Cp_ev.filter Odd).card := Multiset.card_pos.mpr
        (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hy, hy_odd⟩))
      clear * - this; omega
    exact hco2 h2
  rcases multiset_extract_min hbo1 with ⟨o2, Bp_no, ho2_odd, hBp_o2, _⟩
  have ho1_ge3 : 3 ≤ o1 := by
    have h2 := hCp_ge2 o1 (by rw [hCp_o1]; exact Multiset.mem_cons_self _ _)
    rcases ho1_odd with ⟨m, rfl⟩; clear * - h2; omega
  have ho2_ge3 : 3 ≤ o2 := by
    have h2 := hBp_ge2 o2 (by rw [hBp_o2]; exact Multiset.mem_cons_self _ _)
    rcases ho2_odd with ⟨m, rfl⟩; clear * - h2; omega
  have ho1_le_v : o1 ≤ v := hCp_le o1 (by rw [hCp_o1]; exact Multiset.mem_cons_self _ _)
  have ho2_le_w : o2 ≤ w := hBp_le o2 (by rw [hBp_o2]; exact Multiset.mem_cons_self _ _)
  by_cases hb2 : 1 ≤ Bp.count 2
  · have h2_Bp_no : 2 ∈ Bp_no := by
      have hc : Bp.count 2 = Bp_no.count 2 := by
        rw [hBp_o2, Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega)]
      exact Multiset.count_pos.mp (by clear * - hb2 hc; omega)
    set Bp_r1 := Bp_no.erase 2
    have hBp_r1 : Bp_no = 2 ::ₘ Bp_r1 := (Multiset.cons_erase h2_Bp_no).symm
    by_cases hc2_1 : 1 ≤ Cp.count 2
    · -- Subcase 3.2a: b2 ≥ 1 ∧ c2 ≥ 1 -> b1r = {2}, c1r = {o1}, b2r = {o2}, c2r = {2}
      have h2_Cp_ev : 2 ∈ Cp_ev := by
        have hc : Cp.count 2 = Cp_ev.count 2 := by
          rw [hCp_o1, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega)]
        exact Multiset.count_pos.mp (by clear * - hc2_1 hc; omega)
      set C_rest := Cp_ev.erase 2
      have hLb_sp := multiset_sort_spec Bp_r1; set Lb := Bp_r1.sort (· ≤ ·)
      have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
      have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + {o2} + (Lb : Multiset ℕ)) := by
        rw [hB_eq, hBp_o2, hBp_r1, hLb_sp.2.1]; simp only [← Multiset.singleton_add]; abel
      have hC_sp : C = v ::ₘ (({o1} : Multiset ℕ) + {2} + (Lc : Multiset ℕ)) := by
        rw [hC_eq, hCp_o1, ← Multiset.cons_erase h2_Cp_ev, hLc_sp.2.1]
        simp only [← Multiset.singleton_add]; abel
      have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
        have h1 : B.card = 3 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        have h2 : C.card = 3 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
        clear * - hBC_pq h1 h2 hp4 hpq; omega
      have hsum_rel : w + 2 + o2 + Lb.sum = v + o1 + 2 + Lc.sum := by
        have h1 : B.sum = w + 2 + o2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
        have h2 : C.sum = v + o1 + 2 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
        clear * - hB_sum hC_sum h1 h2; omega
      have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
        hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
      have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
        hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
      have hU : 2 - (v : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
        simp only [Multiset.sum_singleton]
        by_cases hkl : p - 3 ≤ Lc.length
        · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
          rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
          clear * - ho1_ge3 hv4; omega
        · push Not at hkl
          have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
          rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
          have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
          clear * - h2m hsum_rel ho1_ge3 ho2_ge3 hv4 hvw; omega
      have hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
        simp only [Multiset.sum_singleton]
        by_cases hkh : p - 3 ≤ Lb.length
        · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
          clear * - ho1_le_v hvw; omega
        · push Not at hkh
          rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
          have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
          clear * - h2m hsum_rel ho1_le_v ho2_le_w hv4 hvw; omega
      exact m1_full_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
        (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
        (fun y hy => hC_le y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
        hv4 hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
        (Multiset.mem_singleton_self 2) (by simp) ho1_odd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))) ho2_odd hU hL
    · -- Subcase 3.2c: c2 = 0 (so b2 ≥ 2, ∀ y ∈ Cp_ev, 4 ≤ y even)
      have hc2_0 : Cp.count 2 = 0 := by clear * - hc2_1; omega
      have h2_Bp_r1 : 2 ∈ Bp_r1 := by
        have hb2_ge : 2 ≤ Bp.count 2 := by clear * - hc2_ge2 hc2_split hc2_0; omega
        have hc : Bp.count 2 = Bp_r1.count 2 + 1 := by
          rw [hBp_o2, Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega), hBp_r1, Multiset.count_cons_self]
        exact Multiset.count_pos.mp (by clear * - hb2_ge hc; omega)
      set B_rest := Bp_r1.erase 2
      have hLb_sp := multiset_sort_spec B_rest; set Lb := B_rest.sort (· ≤ ·)
      have hLc_sp := multiset_sort_spec Cp_ev; set Lc := Cp_ev.sort (· ≤ ·)
      have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + (2 ::ₘ {o2}) + (Lb : Multiset ℕ)) := by
        rw [hB_eq, hBp_o2, hBp_r1, ← Multiset.cons_erase h2_Bp_r1, hLb_sp.2.1]
        simp only [← Multiset.singleton_add]; abel
      have hC_sp : C = v ::ₘ (({o1} : Multiset ℕ) + 0 + (Lc : Multiset ℕ)) := by
        rw [hC_eq, hCp_o1, hLc_sp.2.1]; simp only [Multiset.singleton_add, Multiset.add_zero]
      have hLc_even : ∀ y ∈ Lc, Even y := fun y hy => hCp_ev_even y ((hLc_sp.2.2.2.2 y).mp hy)
      have hLc_ge4 : ∀ y ∈ Lc, 4 ≤ y := fun y hy => by
        have hy_c : y ∈ Cp := by rw [hCp_o1]; exact Multiset.mem_cons_of_mem ((hLc_sp.2.2.2.2 y).mp hy)
        have h2 := hCp_ge2 y hy_c
        have hne2 : y ≠ 2 := fun h => by
          have := Multiset.count_pos.mpr (h ▸ hy_c); clear * - this hc2_0; omega
        rcases hLc_even y hy with ⟨t, rfl⟩; clear * - h2 hne2; omega
      have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
        have h1 : B.card = 4 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        have h2 : C.card = 2 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
        clear * - hBC_pq h1 h2 hp4 hpq; omega
      have hsum_rel : w + 4 + o2 + Lb.sum = v + o1 + Lc.sum := by
        have h1 : B.sum = w + 4 + o2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
        have h2 : C.sum = v + o1 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
        clear * - hB_sum hC_sum h1 h2; omega
      have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
        hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
      have hU : 2 - (v : ℤ) ≤ ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
        simp only [Multiset.sum_singleton]
        by_cases hkl : p - 3 ≤ Lc.length
        · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
          rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
          clear * - ho1_ge3 hv4; omega
        · push Not at hkl
          have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
          rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
          have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
          clear * - h2m hsum_rel ho1_ge3 ho2_ge3 hv4 hvw; omega
      by_cases hL : ((({o1} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
          (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2
      · exact m1_full_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
          (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
          (fun y hy => hC_le y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
          hv4 hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
          (Multiset.mem_singleton_self 2) (by simp) ho1_odd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
      · -- L_hi > w - 2 forces Lb = [] (B = (w, o2, 2, 2)) and o1 + minSum Lc (p - 3) ≥ w + 1 -> h3_b4_c4_yz!
        push Not at hL
        simp only [Multiset.sum_singleton] at hL
        have hLb_nil : Lb = [] := by
          by_contra hne
          have hLb_pos : 1 ≤ Lb.length := List.length_pos_iff.mpr hne
          by_cases hkh : p - 3 ≤ Lb.length
          · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]] at hL
            clear * - hL ho1_le_v hvw; omega
          · push Not at hkh
            rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]] at hL
            have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
            have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge4 h2k
            have htail_ge : Lb.length ≤ Lc.length - 2 * (p - 3 - Lb.length) := by
              clear * - hlen_tot hp4 hpq hkh; omega
            have hLb_sum_ge : 2 * Lb.length ≤ Lb.sum := by
              have := list_length_mul_le_sum hLb_ge2; clear * - this; omega
            clear * - hL h2m htail_ge hLb_sum_ge hsum_rel ho1_le_v ho2_le_w hLb_pos hv4 hvw; omega
        have hB4 : B = w ::ₘ o2 ::ₘ 2 ::ₘ {2} := by
          rw [hB_sp, hLb_nil]; simp only [Multiset.coe_nil, Multiset.add_zero, ← Multiset.singleton_add]; abel
        have hC4 : C = v ::ₘ o1 ::ₘ (Lc : Multiset ℕ) := by
          rw [hC_sp]; simp only [Multiset.add_zero, Multiset.singleton_add]
        have hfail : w + 1 ≤ o1 + minSum Lc (p - 3) := by
          rw [hLb_nil] at hL
          simp only [List.length_nil, Nat.zero_min, Nat.sub_zero, maxSum, List.drop_nil,
            List.sum_nil, Nat.cast_zero, sub_zero] at hL
          clear * - hL; omega
        exact h3_b4_c4_yz hd_eq hp4 hpq hB_sum hC_sum hBC_pq hv4 ho1_odd ho1_ge3 ho1_le_v ho2_le_w
          hLc_sp.1 hLc_ge4 hLc_even hB4 hC4 hfail
  · -- Subcase 3.2b: b2 = 0 (so c2 ≥ 2, ∀ x ∈ Bp, 3 ≤ x)
    have hBp_no2 : 2 ∉ Bp := fun h => hb2 (Multiset.count_pos.mpr h)
    have hBp_ge3 : ∀ x ∈ Bp, 3 ≤ x := fun x hx => by
      have h2 := hBp_ge2 x hx
      have hne : x ≠ 2 := fun h => hBp_no2 (h ▸ hx)
      clear * - h2 hne; omega
    have hc2_ev : 2 ≤ Cp_ev.count 2 := by
      have hb0 : Bp.count 2 = 0 := by clear * - hb2; omega
      have hc : Cp.count 2 = Cp_ev.count 2 := by
        rw [hCp_o1, Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega)]
      clear * - hc2_ge2 hc2_split hb0 hc; omega
    rcases multiset_sub_replicate hc2_ev with ⟨C_rest, hCp_rep⟩
    have hLb_sp := multiset_sort_spec Bp_no; set Lb := Bp_no.sort (· ≤ ·)
    have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
    have hB_sp : B = w ::ₘ ((0 : Multiset ℕ) + {o2} + (Lb : Multiset ℕ)) := by
      rw [hB_eq, hBp_o2, hLb_sp.2.1]; simp only [Multiset.zero_add, Multiset.singleton_add]
    have hC_sp : C = v ::ₘ ((2 ::ₘ {o1}) + {2} + (Lc : Multiset ℕ)) := by
      rw [hC_eq, hCp_o1, hCp_rep, hLc_sp.2.1]
      have hrep2 : Multiset.replicate 2 2 = 2 ::ₘ {2} := by decide
      rw [hrep2]; simp only [← Multiset.singleton_add]; abel
    have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
      have h1 : B.card = 2 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
      have h2 : C.card = 4 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
      clear * - hBC_pq h1 h2 hp4 hpq; omega
    have hsum_rel : w + o2 + Lb.sum = v + o1 + 4 + Lc.sum := by
      have h1 : B.sum = w + o2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
      have h2 : C.sum = v + o1 + 4 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
      clear * - hB_sum hC_sum h1 h2; omega
    have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx =>
      hBp_ge3 x (by rw [hBp_o2]; exact Multiset.mem_cons_of_mem ((hLb_sp.2.2.2.2 x).mp hx))
    have hLc_even : ∀ y ∈ Lc, Even y := fun y hy =>
      hCp_ev_even y (by rw [hCp_rep]; exact Multiset.mem_add.mpr (Or.inr ((hLc_sp.2.2.2.2 y).mp hy)))
    have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
      hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
    have hLb_len_ge2 : 2 ≤ Lb.length := by
      have h1 : B.card = 2 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
      clear * - hB_card4 h1; omega
    have hU : 2 - (v : ℤ) ≤ (((2 ::ₘ ({o1} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
        (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
      simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
      by_cases hkl : p - 3 ≤ Lc.length
      · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
        rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
        clear * - ho1_ge3 hv4; omega
      · push Not at hkl
        have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
        rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
        have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
        have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 (fun x hx => by have := hLb_ge3 x hx; omega) h2k
        clear * - h2m hsum_rel ho1_ge3 ho2_ge3 hv4 hvw; omega
    have hL : (((2 ::ₘ ({o1} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
        (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
      simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
      by_cases hkh : p - 3 ≤ Lb.length
      · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
        have h3 : (p - 3) * 3 ≤ maxSum Lb (p - 3) := by
          have := list_length_mul_le_sum (L := Lb.drop (Lb.length - (p - 3))) (a := 3)
            (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
          rw [List.length_drop, show Lb.length - (Lb.length - (p - 3)) = p - 3 by clear * - hkh; omega] at this
          exact this
        clear * - h3 ho1_le_v hvw hp4; omega
      · push Not at hkh
        rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
        have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
        have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
        have hLb_sum_ge6 : 6 ≤ Lb.sum := by
          have := list_length_mul_le_sum hLb_ge3; clear * - this hLb_len_ge2; omega
        clear * - h2m hLb_sum_ge6 hsum_rel ho1_le_v ho2_le_w hv4 hvw; omega
    -- Run exists_max_ivt_or_jump directly so on a v = 4 jump we dispatch to h3_v4_jump_corner!
    have hLb_le' : ∀ x ∈ Lb, x ≤ w := fun x hx =>
      hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
    have hLc_le' : ∀ y ∈ Lc, y ≤ v := fun y hy =>
      hC_le y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
    by_cases hv5 : 5 ≤ v
    · exact m1_full_window_c1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le' hLc_le'
        hv4 hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
        (Multiset.mem_cons_self _ _) (by simp) ho1_odd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))) ho2_odd hU hL
        (fun k0 hk0_lo hk0_lt _ _ _ _ => by
          refine ⟨hv5, ?_⟩
          by_cases hv6 : 6 ≤ v
          · exact Or.inl hv6
          · refine Or.inr (Or.inr ?_)
            have hk0_f : k0 < p - 3 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
            have htk_le : p - 3 - k0 ≤ Lc.length := by clear * - hk0_lo hk0_f; omega
            have htk_ne : Lc.take (p - 3 - k0) ≠ [] := by
              intro h; have := congrArg List.length h
              rw [List.length_take, Nat.min_eq_left htk_le] at this
              simp at this; clear * - hk0_f this; omega
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ htk_ne
            refine ⟨y, hy, ?_⟩
            have hy_ev := hLc_even y (List.mem_of_mem_take hy)
            have hy_ge2 := hLc_ge2 y (List.mem_of_mem_take hy)
            have hy_le := hLc_le' y (List.mem_of_mem_take hy)
            intro h3; rcases hy_ev with ⟨a, rfl⟩; rcases h3 with ⟨b, hb⟩
            clear * - hy_ge2 hy_le hv6 hb; omega)
    · -- v = 4 (so o1 = 3 since 3 ≤ o1 ≤ 4 and Odd o1!)
      have hv_eq4 : v = 4 := by clear * - hv4 hv5; omega
      have ho1_eq3 : o1 = 3 := by rcases ho1_odd with ⟨m, rfl⟩; clear * - ho1_ge3 ho1_le_v hv_eq4; omega
      subst hv_eq4; subst ho1_eq3
      have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds
        (fun x hx => by have h3 := hLb_ge3 x hx; clear * - h3; omega) hLb_le'
      have hGc : maxGapOk 2 Lc := maxGapOk_of_bounds hLc_ge2 hLc_le'
      rcases exists_max_ivt_or_jump Lb Lc hLb_sp.1 hLc_sp.1 hGb hGc
          (f_free := p - 3) (dres := ((2 ::ₘ ({3} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ))
          (A := 2 - (4 : ℤ)) (B := (w : ℤ) - 2)
          (by clear * - hvw; omega) (by clear * - hvw; omega) (by clear * - hvw; omega)
          (by clear * - hlen_tot hp4 hpq; omega)
          hU hL with
          ⟨B1f, B2f, C1f, C2f, hBf, hCf, hcardf, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
      · set B1 := (0 : Multiset ℕ) + B1f; set B2 := {o2} + B2f
        set C1 := (2 ::ₘ {3}) + C1f; set C2 := {2} + C2f
        have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_sp, ← hBf]; dsimp only [B1, B2]; abel
        have hC_eq' : C = 4 ::ₘ (C1 + C2) := by rw [hC_sp, ← hCf]; dsimp only [C1, C2]; abel
        have hcard1 : B1.card + C1.card + 1 = p := by
          dsimp only [B1, C1]
          simp only [Multiset.card_add, Multiset.card_zero, Multiset.card_cons, Multiset.card_singleton]
          clear * - hcardf hp4; omega
        have hcard2 : B2.card + C2.card + 1 = q := by
          have h1 : B.card = 1 + (B1.card + B2.card) := by
            rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
          have h2 : C.card = 1 + (C1.card + C2.card) := by
            rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
          clear * - hBC_pq h1 h2 hcard1; omega
        have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) =
            (((2 ::ₘ ({3} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
            (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
          dsimp only [B1, C1]; simp only [Multiset.sum_add, Nat.cast_add]; ring
        have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
        have h3_1 : 3 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 3)))))
        have h2_2 : 2 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 2))))
        have ho2_2 : o2 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))))
        exact m1_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
          (by clear * - hvw; omega) (by decide) (by clear * - hvw; omega)
          hB_eq' hC_eq' hcard1 hcard2 (hΔ_eq ▸ hlo) (hΔ_eq ▸ hhi)
          ⟨2, 3, h2_1, h3_1, coprime_to_no_div_pair (coprime_two_of_odd ⟨1, by decide⟩)⟩
          ⟨2, o2, h2_2, ho2_2, coprime_to_no_div_pair (coprime_two_of_odd ho2_odd)⟩
          (Or.inr ⟨le_rfl, hvw, h2_1⟩) (Or.inr ⟨le_rfl, hvw, h2_2⟩)
      · have hLb_pos : 0 < Lb.length := by have := lt_of_lt_of_le hk0_lt (min_le_left _ _); omega
        by_cases hcorner : Lb[0]'hLb_pos = w ∧
            (((2 ::ₘ ({3} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1
        · have hB_eq1 : B = w ::ₘ ({o2} + (Lb : Multiset ℕ)) := by rw [hB_sp]; simp
          have hC_eq1 : C = 4 ::ₘ ((2 ::ₘ {3}) + (2 ::ₘ (Lc : Multiset ℕ))) := by
            rw [hC_sp]; simp only [← Multiset.singleton_add]; abel
          have hLk0' : (5 : ℤ) + (minSum Lc (p - 3 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 := by
            simpa using hcorner.2
          exact h3_v4_jump_corner hd_eq hp4 hpq hB_sum hC_sum hBC_pq hB_ge2 hC_ge2
            (by clear * - hvw; omega) ho2_odd hLb_sp.1 hLc_sp.1 hLb_le' hLc_even hLc_le'
            hB_eq1 hC_eq1 hk0_lo hk0_lt hcorner.1 hLk0'
        · exact m1_drop2_from_c1 (o1 := 3) hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hLb_le' hLc_le'
            le_rfl hvw hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
            (Multiset.mem_cons_self _ _) (by simp) ⟨1, by decide⟩
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))) ho2_odd
            hk0_lo hk0_lt (by clear * - hLk0; omega) (by clear * - hUk1; omega)
            (fun _ h0 hEq => absurd ⟨h0, hEq⟩ hcorner)

private lemma h3_s3_vltw_co0 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB_card4 : 4 ≤ B.card) (hC_card4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw_mem : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w)
    (hv_mem : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hc2_ge2 : 2 ≤ ((B.erase w) + (C.erase v)).count 2)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card)
    (hco1 : ¬ 1 ≤ ((C.erase v).filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Bp := B.erase w; set Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hw_mem).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hv_mem).symm
  have hBp_card : 3 ≤ Bp.card := by
    have := congrArg Multiset.card hB_eq; rw [Multiset.card_cons] at this; clear * - hB_card4 this; omega
  have hCp_card : 3 ≤ Cp.card := by
    have := congrArg Multiset.card hC_eq; rw [Multiset.card_cons] at this; clear * - hC_card4 this; omega
  have hBp_ge2 : ∀ x ∈ Bp, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_ge2 : ∀ y ∈ Cp, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hBp_le : ∀ x ∈ Bp, x ≤ w := fun x hx => hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem hx)
  have hCp_le : ∀ y ∈ Cp, y ≤ v := fun y hy => hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem hy)
  have hodd_split : (Bp.filter Odd).card + (Cp.filter Odd).card = ((Bp + Cp).filter Odd).card := by
    rw [Multiset.filter_add, Multiset.card_add]
  have hc2_split : Bp.count 2 + Cp.count 2 = (Bp + Cp).count 2 := (Multiset.count_add 2 Bp Cp).symm
  have hCp_even : ∀ y ∈ Cp, Even y := by
    intro y hy
    by_contra hnot
    exact hco1 (Multiset.card_pos.mpr (multiset_ne_zero_of_mem
      (Multiset.mem_filter.mpr ⟨hy, Nat.not_even_iff_odd.mp hnot⟩)))
  have hv_odd : Odd v := by
    by_contra hnot
    have hv_ev : Even v := Nat.not_odd_iff_even.mp hnot
    have hdvd2 : 2 ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rw [hC_eq] at hy
      rcases Multiset.mem_cons.mp hy with rfl | hyp
      · exact even_iff_two_dvd.mp hv_ev
      · exact even_iff_two_dvd.mp (hCp_even y hyp))
    rw [hC_gcd] at hdvd2
    have := Nat.le_of_dvd Nat.one_pos hdvd2; omega
  have hv5 : 5 ≤ v := by rcases hv_odd with ⟨m, rfl⟩; clear * - hv4; omega
  have hbo2 : 2 ≤ (Bp.filter Odd).card := by
    have hco0 : (Cp.filter Odd).card = 0 := by clear * - hco1; omega
    clear * - hodd_ge2 hodd_split hco0; omega
  -- Split on whether Cp has any element ≥ 4!
  by_cases hc4 : 1 ≤ (Cp.filter (4 ≤ ·)).card
  · -- Subcase 3.3a: ∃ c_max ∈ Cp with 4 ≤ c_max < v < w! Alt-glue at (w, c_max)!
    rcases multiset_extract_max hc4 with ⟨cmax, Cp_rem, hcmax_ge4, hCp_cm, hcmax_max⟩
    have hcmax_even : Even cmax := hCp_even cmax (by rw [hCp_cm]; exact Multiset.mem_cons_self _ _)
    have hcmax_lt_v : cmax < v := by
      have hle := hCp_le cmax (by rw [hCp_cm]; exact Multiset.mem_cons_self _ _)
      have hne : cmax ≠ v := fun h => by
        rw [h] at hcmax_even; exact (Nat.not_odd_iff_even.mpr hcmax_even) hv_odd
      clear * - hle hne; omega
    have hcmax_lt_w : cmax < w := lt_trans hcmax_lt_v hvw
    have hCp_rem_le : ∀ y ∈ Cp_rem, y ≤ cmax := fun y hy => by
      by_cases h4 : 4 ≤ y
      · exact hcmax_max y (by rw [hCp_cm]; exact Multiset.mem_cons_of_mem hy) h4
      · clear * - h4 hcmax_ge4; omega
    have hCp_rem_even : ∀ y ∈ Cp_rem, Even y := fun y hy =>
      hCp_even y (by rw [hCp_cm]; exact Multiset.mem_cons_of_mem hy)
    have hc2_rem_eq : Cp_rem.count 2 = Cp.count 2 := by
      rw [hCp_cm, Multiset.count_cons_of_ne (by clear * - hcmax_ge4; omega)]
    -- Extract smallest odd o2 in Bp (so another odd o1 ≥ o2 remains in Bp_no!)
    rcases multiset_extract_two hbo2 with ⟨o2, o1, Bp_r2, ho2_odd, ho1_odd, ho2_le_o1, hBp_2, _⟩
    set Bp_no := o1 ::ₘ Bp_r2
    have hBp_o2 : Bp = o2 ::ₘ Bp_no := hBp_2
    have ho2_ge3 : 3 ≤ o2 := by
      have h2 := hBp_ge2 o2 (by rw [hBp_o2]; exact Multiset.mem_cons_self _ _)
      rcases ho2_odd with ⟨m, rfl⟩; clear * - h2; omega
    have ho1_ge3 : 3 ≤ o1 := by clear * - ho2_ge3 ho2_le_o1; omega
    by_cases hb2 : 1 ≤ Bp.count 2
    · -- b2 ≥ 1 -> put b1r = {2}, c1r = {v}!
      have h2_Bp_r2 : 2 ∈ Bp_r2 := by
        have hc : Bp.count 2 = Bp_r2.count 2 := by
          rw [hBp_2, Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega),
            Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega)]
        exact Multiset.count_pos.mp (by clear * - hb2 hc; omega)
      set Bp_r2' := Bp_r2.erase 2
      have hBp_r2' : Bp_r2 = 2 ::ₘ Bp_r2' := (Multiset.cons_erase h2_Bp_r2).symm
      by_cases hc2_1 : 1 ≤ Cp.count 2
      · -- b2 ≥ 1 ∧ c2 ≥ 1: b1r = {2}, c1r = {v}, b2r = {o2}, c2r = {2}
        have h2_Cp_rem : 2 ∈ Cp_rem := Multiset.count_pos.mp (by clear * - hc2_1 hc2_rem_eq; omega)
        set C_rest := Cp_rem.erase 2
        set B_rest := o1 ::ₘ Bp_r2'
        have hLb_sp := multiset_sort_spec B_rest; set Lb := B_rest.sort (· ≤ ·)
        have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
        have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + {o2} + (Lb : Multiset ℕ)) := by
          rw [hB_eq, hBp_2]; dsimp only [Bp_no]; rw [hBp_r2', hLb_sp.2.1]; dsimp only [B_rest]
          simp only [← Multiset.singleton_add]; abel
        have hC_sp : C = cmax ::ₘ (({v} : Multiset ℕ) + {2} + (Lc : Multiset ℕ)) := by
          rw [hC_eq, hCp_cm, ← Multiset.cons_erase h2_Cp_rem, hLc_sp.2.1]
          simp only [← Multiset.singleton_add]; abel
        have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
          have h1 : B.card = 3 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
          have h2 : C.card = 3 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
          clear * - hBC_pq h1 h2 hp4 hpq; omega
        have hsum_rel : w + 2 + o2 + Lb.sum = cmax + v + 2 + Lc.sum := by
          have h1 : B.sum = w + 2 + o2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
          have h2 : C.sum = cmax + v + 2 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
          clear * - hB_sum hC_sum h1 h2; omega
        have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
          hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
        have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
          hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
        have ho2_le_Lb : o2 ≤ Lb.sum := by
          have h1 : o1 ∈ B_rest := Multiset.mem_cons_self _ _
          have h2 : o1 ≤ B_rest.sum := Multiset.le_sum_of_mem h1
          rw [← hLb_sp.2.2.2.1] at h2; clear * - ho2_le_o1 h2; omega
        have hU : 2 - (cmax : ℤ) ≤ ((({v} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
          simp only [Multiset.sum_singleton]
          by_cases hkl : p - 3 ≤ Lc.length
          · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
            rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
            clear * - hv5 hcmax_ge4; omega
          · push Not at hkl
            have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
            rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
            have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
            have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
            clear * - h2m hsum_rel hv5 ho2_ge3 hcmax_ge4 hcmax_lt_w; omega
        have hL : ((({v} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
          simp only [Multiset.sum_singleton]
          by_cases hkh : p - 3 ≤ Lb.length
          · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
            clear * - hvw; omega
          · push Not at hkh
            rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
            have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
            have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
            clear * - h2m hsum_rel ho2_le_Lb hcmax_ge4 hvw; omega
        exact m1_full_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
          (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
          (fun y hy => hCp_rem_le y (Multiset.mem_of_mem_erase ((hLc_sp.2.2.2.2 y).mp hy)))
          hcmax_ge4 hcmax_lt_w hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
          (Multiset.mem_singleton_self 2) (by simp) hv_odd
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o2))) ho2_odd hU hL
      · -- c2 = 0, b2 ≥ 2: b1r = {2}, c1r = {v}, b2r = {2, o2}, c2r = 0
        have hc2_0 : Cp.count 2 = 0 := by clear * - hc2_1; omega
        have h2_Bp_r2' : 2 ∈ Bp_r2' := by
          have hb2_ge : 2 ≤ Bp.count 2 := by clear * - hc2_ge2 hc2_split hc2_0; omega
          have hc : Bp.count 2 = Bp_r2'.count 2 + 1 := by
            rw [hBp_2, Multiset.count_cons_of_ne (by clear * - ho2_ge3; omega),
              Multiset.count_cons_of_ne (by clear * - ho1_ge3; omega), hBp_r2', Multiset.count_cons_self]
          exact Multiset.count_pos.mp (by clear * - hb2_ge hc; omega)
        set B_rest := o1 ::ₘ Bp_r2'.erase 2
        have hLb_sp := multiset_sort_spec B_rest; set Lb := B_rest.sort (· ≤ ·)
        have hLc_sp := multiset_sort_spec Cp_rem; set Lc := Cp_rem.sort (· ≤ ·)
        have hB_sp : B = w ::ₘ (({2} : Multiset ℕ) + (2 ::ₘ {o2}) + (Lb : Multiset ℕ)) := by
          rw [hB_eq, hBp_2]; dsimp only [Bp_no]; rw [hBp_r2', ← Multiset.cons_erase h2_Bp_r2', hLb_sp.2.1]; dsimp only [B_rest]
          simp only [← Multiset.singleton_add]; abel
        have hC_sp : C = cmax ::ₘ (({v} : Multiset ℕ) + 0 + (Lc : Multiset ℕ)) := by
          rw [hC_eq, hCp_cm, hLc_sp.2.1]; simp only [Multiset.add_zero, ← Multiset.singleton_add]; abel
        have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
          have h1 : B.card = 4 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
          have h2 : C.card = 2 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
          clear * - hBC_pq h1 h2 hp4 hpq; omega
        have hsum_rel : w + 4 + o2 + Lb.sum = cmax + v + Lc.sum := by
          have h1 : B.sum = w + 4 + o2 + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
          have h2 : C.sum = cmax + v + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
          clear * - hB_sum hC_sum h1 h2; omega
        have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
          hB_ge2 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
        have hLc_ge4 : ∀ y ∈ Lc, 4 ≤ y := fun y hy => by
          have hy_c : y ∈ Cp := by rw [hCp_cm]; exact Multiset.mem_cons_of_mem ((hLc_sp.2.2.2.2 y).mp hy)
          have h2 := hCp_ge2 y hy_c
          have hne2 : y ≠ 2 := fun h => by
            have := Multiset.count_pos.mpr (h ▸ hy_c); clear * - this hc2_0; omega
          rcases hCp_even y hy_c with ⟨t, rfl⟩; clear * - h2 hne2; omega
        have hLb_pos : 1 ≤ Lb.length := by
          rw [hLb_sp.2.2.1]; dsimp only [B_rest]; simp
        have ho2_le_Lb : o2 ≤ Lb.sum := by
          have h1 : o1 ∈ B_rest := Multiset.mem_cons_self _ _
          have h2 : o1 ≤ B_rest.sum := Multiset.le_sum_of_mem h1
          rw [← hLb_sp.2.2.2.1] at h2; clear * - ho2_le_o1 h2; omega
        have hU : 2 - (cmax : ℤ) ≤ ((({v} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
          simp only [Multiset.sum_singleton]
          by_cases hkl : p - 3 ≤ Lc.length
          · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
            rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
            clear * - hv5 hcmax_ge4; omega
          · push Not at hkl
            have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
            rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
            have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
            have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 hLb_ge2 h2k
            clear * - h2m hsum_rel hv5 ho2_ge3 hcmax_ge4 hcmax_lt_w; omega
        have hL : ((({v} : Multiset ℕ).sum : ℤ) - (({2} : Multiset ℕ).sum : ℤ)) +
            (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
          simp only [Multiset.sum_singleton]
          by_cases hkh : p - 3 ≤ Lb.length
          · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
            clear * - hvw; omega
          · push Not at hkh
            rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
            have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
            have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge4 h2k
            have htail : Lb.length ≤ Lc.length - 2 * (p - 3 - Lb.length) := by
              clear * - hlen_tot hp4 hpq hkh; omega
            clear * - h2m htail hLb_pos hsum_rel ho2_le_Lb hcmax_ge4 hvw; omega
        exact m1_full_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
          (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
          (fun y hy => hCp_rem_le y ((hLc_sp.2.2.2.2 y).mp hy))
          hcmax_ge4 hcmax_lt_w hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
          (Multiset.mem_singleton_self 2) (by simp) hv_odd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self o2)))) ho2_odd hU hL
    · -- b2 = 0 (so c2 ≥ 2, ∀ x ∈ Bp, 3 ≤ x): pick b2r = {o_pick} where o_pick ∈ Bp is odd,
      -- chosen so that (Bp.erase o_pick) is NOT all w's AND o_pick ≤ (Bp.erase o_pick).sum!
      have hBp_no2 : 2 ∉ Bp := fun h => hb2 (Multiset.count_pos.mpr h)
      have hBp_ge3 : ∀ x ∈ Bp, 3 ≤ x := fun x hx => by
        have h2 := hBp_ge2 x hx; have hne : x ≠ 2 := fun h => hBp_no2 (h ▸ hx)
        clear * - h2 hne; omega
      have hc2_rem : 2 ≤ Cp_rem.count 2 := by
        have hb0 : Bp.count 2 = 0 := by clear * - hb2; omega
        clear * - hc2_ge2 hc2_split hc2_rem_eq hb0; omega
      rcases multiset_sub_replicate hc2_rem with ⟨C_rest, hCp_rep⟩
      -- Choose o_pick and B_rem: default o_pick = o2, B_rem = Bp_no;
      -- if every x ∈ Bp_no equals w, then o1 = w (so w is odd!) and o2 < w (by B.gcd = 1),
      -- so swap to o_pick = w (= o1), B_rem = o2 ::ₘ Bp_r2!
      have hex_pick : ∃ o_pick B_rem, Odd o_pick ∧ Bp = o_pick ::ₘ B_rem ∧
          o_pick ≤ B_rem.sum ∧ (∃ x ∈ B_rem, x < w) := by
        by_cases hall_w : ∀ x ∈ Bp_no, x = w
        · have ho1_w : o1 = w := hall_w o1 (Multiset.mem_cons_self _ _)
          have ho2_lt_w : o2 < w := by
            have hle := hBp_le o2 (by rw [hBp_o2]; exact Multiset.mem_cons_self _ _)
            have hne : o2 ≠ w := by
              intro heq
              have hdvd : w ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
                rw [hB_eq] at hx
                rcases Multiset.mem_cons.mp hx with rfl | hxp
                · exact dvd_refl _
                · rw [hBp_o2] at hxp
                  rcases Multiset.mem_cons.mp hxp with rfl | hxr
                  · rw [heq]
                  · rw [hall_w x hxr])
              rw [hB_gcd] at hdvd
              have := Nat.le_of_dvd Nat.one_pos hdvd; clear * - this hcmax_ge4 hcmax_lt_w; omega
            clear * - hle hne; omega
          have hBr2_ne : Bp_r2 ≠ 0 := by
            intro h0
            have h1 : Bp.card = 2 := by rw [hBp_2]; dsimp only [Bp_no]; rw [h0]; simp
            clear * - hBp_card h1; omega
          obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hBr2_ne
          have hz_w : z = w := hall_w z (Multiset.mem_cons_of_mem hz)
          refine ⟨o1, o2 ::ₘ Bp_r2, ho1_odd, by rw [hBp_2, Multiset.cons_swap], ?_,
            ⟨o2, Multiset.mem_cons_self _ _, ho2_lt_w⟩⟩
          have hge : w ≤ Bp_r2.sum := hz_w ▸ Multiset.le_sum_of_mem hz
          rw [Multiset.sum_cons, ho1_w]; clear * - hge; omega
        · push Not at hall_w
          rcases hall_w with ⟨x, hx, hne⟩
          have hlt : x < w := by
            have := hBp_le x (by rw [hBp_o2]; exact Multiset.mem_cons_of_mem hx)
            clear * - this hne; omega
          refine ⟨o2, Bp_no, ho2_odd, hBp_o2, ?_, ⟨x, hx, hlt⟩⟩
          have hge : o1 ≤ Bp_no.sum := Multiset.le_sum_of_mem (Multiset.mem_cons_self _ _)
          clear * - ho2_le_o1 hge; omega
      rcases hex_pick with ⟨o_pick, B_rem, hop_odd, hBp_pk, hop_le_sum, ⟨x_lt, hx_lt_mem, hx_lt_w⟩⟩
      have hLb_sp := multiset_sort_spec B_rem; set Lb := B_rem.sort (· ≤ ·)
      have hLc_sp := multiset_sort_spec C_rest; set Lc := C_rest.sort (· ≤ ·)
      have hB_sp : B = w ::ₘ ((0 : Multiset ℕ) + {o_pick} + (Lb : Multiset ℕ)) := by
        rw [hB_eq, hBp_pk, hLb_sp.2.1]; simp only [Multiset.zero_add, Multiset.singleton_add]
      have hC_sp : C = cmax ::ₘ ((2 ::ₘ {v}) + {2} + (Lc : Multiset ℕ)) := by
        rw [hC_eq, hCp_cm, hCp_rep, hLc_sp.2.1]
        have hrep2 : Multiset.replicate 2 2 = 2 ::ₘ {2} := by decide
        rw [hrep2]; simp only [← Multiset.singleton_add]; abel
      have hlen_tot : Lb.length + Lc.length = p + q - 6 := by
        have h1 : B.card = 2 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        have h2 : C.card = 4 + Lc.length := by rw [hC_sp]; simp [Multiset.coe_card]; omega
        clear * - hBC_pq h1 h2 hp4 hpq; omega
      have hsum_rel : w + o_pick + Lb.sum = cmax + v + 4 + Lc.sum := by
        have h1 : B.sum = w + o_pick + Lb.sum := by rw [hB_sp]; simp [Multiset.sum_coe]; omega
        have h2 : C.sum = cmax + v + 4 + Lc.sum := by rw [hC_sp]; simp [Multiset.sum_coe]; omega
        clear * - hB_sum hC_sum h1 h2; omega
      have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx =>
        hBp_ge3 x (by rw [hBp_pk]; exact Multiset.mem_cons_of_mem ((hLb_sp.2.2.2.2 x).mp hx))
      have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
        hC_ge2 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
      have hLb_len_ge2 : 2 ≤ Lb.length := by
        have h1 : B.card = 2 + Lb.length := by rw [hB_sp]; simp [Multiset.coe_card]; omega
        clear * - hB_card4 h1; omega
      have hop_le_Lb : o_pick ≤ Lb.sum := hLb_sp.2.2.2.1.symm ▸ hop_le_sum
      have hop_ge3 : 3 ≤ o_pick := by
        have h2 := hBp_ge2 o_pick (by rw [hBp_pk]; exact Multiset.mem_cons_self _ _)
        rcases hop_odd with ⟨m, rfl⟩; clear * - h2; omega
      have hU : 2 - (cmax : ℤ) ≤ (((2 ::ₘ ({v} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
          (maxSum Lc (p - 3 - ((p - 3) - Lc.length)) : ℤ) - (minSum Lb ((p - 3) - Lc.length) : ℤ) := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
        by_cases hkl : p - 3 ≤ Lc.length
        · have h0 : (p - 3) - Lc.length = 0 := by clear * - hkl; omega
          rw [h0]; simp only [minSum, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
          clear * - hv5 hcmax_ge4; omega
        · push Not at hkl
          have hsub : p - 3 - ((p - 3) - Lc.length) = Lc.length := by clear * - hkl; omega
          rw [hsub, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
          have h2k : 2 * ((p - 3) - Lc.length) ≤ Lb.length := by clear * - hlen_tot hp4 hpq hkl; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLb_sp.1 (fun x hx => by have := hLb_ge3 x hx; omega) h2k
          clear * - h2m hsum_rel hv5 hop_ge3 hcmax_ge4 hcmax_lt_w; omega
      have hL : (((2 ::ₘ ({v} : Multiset ℕ)).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) +
          (minSum Lc (p - 3 - min Lb.length (p - 3)) : ℤ) - (maxSum Lb (min Lb.length (p - 3)) : ℤ) ≤ (w : ℤ) - 2 := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, Nat.cast_zero, sub_zero]
        by_cases hkh : p - 3 ≤ Lb.length
        · rw [Nat.min_eq_right hkh, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
          have h3 : (p - 3) * 3 ≤ maxSum Lb (p - 3) := by
            have := list_length_mul_le_sum (L := Lb.drop (Lb.length - (p - 3))) (a := 3)
              (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
            rw [List.length_drop, show Lb.length - (Lb.length - (p - 3)) = p - 3 by clear * - hkh; omega] at this
            exact this
          clear * - h3 hvw hp4; omega
        · push Not at hkh
          rw [Nat.min_eq_left (le_of_lt hkh), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
          have h2k : 2 * (p - 3 - Lb.length) ≤ Lc.length := by clear * - hlen_tot hp4 hpq hkh; omega
          have h2m := two_mul_minSum_add_tail_le_sum hLc_sp.1 hLc_ge2 h2k
          have htail : Lb.length ≤ Lc.length - 2 * (p - 3 - Lb.length) := by
            clear * - hlen_tot hp4 hpq hkh; omega
          clear * - h2m htail hLb_len_ge2 hsum_rel hop_le_Lb hcmax_ge4 hvw; omega
      exact m1_full_window_c1 hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2
        (fun x hx => hB_le x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
        (fun y hy => hCp_rem_le y (by rw [hCp_rep]; exact Multiset.mem_add.mpr (Or.inr ((hLc_sp.2.2.2.2 y).mp hy))))
        hcmax_ge4 hcmax_lt_w hLb_sp.1 hLc_sp.1 hB_sp hC_sp (by simp) (by simp) hBC_pq
        (Multiset.mem_cons_self _ _) (by simp) hv_odd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o_pick))) hop_odd hU hL
        (fun _ _ _ hpos hLb0 _ _ => by
          -- Impossible: x_lt ∈ Lb with x_lt < w, contradicting Lb[0] = w!
          exfalso
          have hxL : x_lt ∈ Lb := (hLb_sp.2.2.2.2 x_lt).mpr hx_lt_mem
          rcases List.getElem_of_mem hxL with ⟨i, hi, rfl⟩
          have hge : Lb[0]'hpos ≤ Lb[i]'hi := list_getElem_mono_of_pairwise hLb_sp.1 (Nat.zero_le i) hi
          clear * - hge hLb0 hx_lt_w; omega)
  · -- Subcase 3.3b: Cp has NO element ≥ 4 ⇒ C = (v, 2^{c2})!
    have hCp_all2 : ∀ y ∈ Cp, y = 2 := by
      intro y hy
      have h2 := hCp_ge2 y hy
      have hlt4 : y < 4 := by
        by_contra hge4; push Not at hge4
        exact hc4 (Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hy, hge4⟩)))
      rcases hCp_even y hy with ⟨t, rfl⟩; clear * - h2 hlt4; omega
    have hCp_rep : Cp = Multiset.replicate Cp.card 2 := multiset_eq_replicate_of_all_eq hCp_all2
    have hC_2k : C = v ::ₘ Multiset.replicate Cp.card 2 := by
      conv_lhs => rw [hC_eq, hCp_rep]
    exact h3_co0_v2k hd_eq hp4 hpq hB_sum hC_sum hBC_pq hB_ge2 hC_ge2 hB_le
      hv5 hv_odd hvw hCp_card hB_eq hC_2k hbo2

/-- Main theorem of Section 3: closes ALL `H3` instances with `4 ≤ v < w`, `M.count 2 ≥ 2`,
and `(M.filter Odd).card ≥ 2`. ZERO exceptions to infinity! -/

private lemma h3_s3_vltw_c2ge2 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB_card4 : 4 ≤ B.card) (hC_card4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hw_mem : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w)
    (hv_mem : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hc2_ge2 : 2 ≤ ((B.erase w) + (C.erase v)).count 2)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hco2 : 2 ≤ ((C.erase v).filter Odd).card
  · exact h3_s3_vltw_co2 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hBC_pq hB_ge2 hC_ge2
      hw_mem hB_le hv_mem hC_le hv4 hvw hc2_ge2 hco2
  · by_cases hco1 : 1 ≤ ((C.erase v).filter Odd).card
    · exact h3_s3_vltw_co1 hd_eq hp4 hpq hB_sum hC_sum hB_card4 hBC_pq hB_ge2 hC_ge2
        hw_mem hB_le hv_mem hC_le hv4 hvw hc2_ge2 hodd_ge2 hco2 hco1
    · exact h3_s3_vltw_co0 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB_card4 hC_card4 hBC_pq
        hB_ge2 hC_ge2 hw_mem hB_le hv_mem hC_le hv4 hvw hc2_ge2 hodd_ge2 hco1

private lemma proof_H2 :
    root_H2 := by
  intro d p q s w v B C hp4 hpq hd_eq hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB2 hC2 hwB hB_le hvC hC_le hv4 hvw hc2_2 hodd2
  exact h3_s3_vltw_c2ge2 hd_eq hp4 hpq hB_sum hC_sum hB_gcd hC_gcd hB4 hC4 hBC_pq
    hB2 hC2 hwB hB_le hvC hC_le hv4 hvw hc2_2 hodd2

private lemma multiset_sum_ge_mul_card_comm {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  simpa [mul_comm] using multiset_sum_ge_mul_card h

private lemma multiset_sum_le_mul_card {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, x ≤ k) :
    m.sum ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]
    clear * - ha ht; omega

private def NoDivPairIn (M2_sub P : Multiset ℕ) : Prop :=
  ∃ r1 r2, r1 ∈ P ∧ r2 ∈ P ∧ ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ M2_sub

private lemma noDivPair_gcd_bound {d w1 v1 : ℕ} {br cr M2_sub P : Multiset ℕ}
    (hne : w1 ≠ v1)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hP_le : P ≤ br + cr) (hsub : br + cr ≤ M2_sub)
    (hsafe : NoDivPairIn M2_sub P) :
    ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd * (br.card + cr.card) ≤ d - min w1 v1 := by
  set g := ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd with hg_def
  by_cases hg1 : g ≤ 1
  · have h1 := card_le_sub_min_of_ge2 hbr2 hcr2 hbsum hcsum
    exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using h1)
  · have hg2 : 2 ≤ g := by clear * - hg1; omega
    have hdiff_pos : 1 ≤ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) := by clear * - hne; omega
    have hg_diff : g ≤ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) :=
      Nat.le_of_dvd hdiff_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
    have h2d : 2 * (d - min w1 v1) = Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) + (br + cr).sum := by
      rw [Multiset.sum_add]; clear * - hbsum hcsum; omega
    rcases hsafe with ⟨r1, r2, hr1, hr2, hnodiv⟩
    have hg_r1 : g ∣ r1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_of_le hP_le hr1))
    have hg_r2 : g ∣ r2 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_of_le hP_le hr2))
    have hg_not : g ∉ M2_sub := hnodiv g hg2 hg_r1 hg_r2
    have hge2g : ∀ z ∈ br + cr, 2 * g ≤ z := by
      intro z hz
      have hzd : g ∣ z := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hz)
      have hzne : z ≠ g := fun h => hg_not (Multiset.mem_of_le hsub (h ▸ hz))
      have hzpos : 0 < z := by
        rcases Multiset.mem_add.mp hz with h | h
        · have := hbr2 z h; clear * - this; omega
        · have := hcr2 z h; clear * - this; omega
      rcases hzd with ⟨k, rfl⟩
      have hk2 : 2 ≤ k := by
        by_contra hk; push Not at hk
        have : k = 0 ∨ k = 1 := by clear * - hk; omega
        rcases this with rfl | rfl
        · simp at hzpos
        · exact hzne (mul_one g)
      have := Nat.mul_le_mul_left g hk2; clear * - this; omega
    have hsum_ge := multiset_sum_ge_mul_card_comm hge2g
    rw [Multiset.card_add] at hsum_ge
    have hmul2 : 2 * (g * (br.card + cr.card)) = 2 * g * (br.card + cr.card) := by ring
    clear * - h2d hsum_ge hmul2 hg_diff; omega

private lemma edgeAt_of_noDivPair {d w1 v1 : ℕ} {br cr M2_sub P : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hP_le : P ≤ br + cr) (hsub : br + cr ≤ M2_sub)
    (hsafe : NoDivPairIn M2_sub P) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  by_cases hB0 : br = 0
  · subst hB0; simp only [Multiset.sum_zero, add_zero] at hbsum; subst hbsum
    have hcr_ne : cr ≠ 0 := by intro hc0; subst hc0; simp at hcsum; exact hne hcsum.symm
    exact singleton_star_edgeAt hv1 hcr_ne (fun y hy => by have := hcr2 y hy; clear * - this; omega) hcsum
  · by_cases hC0 : cr = 0
    · subst hC0; simp only [Multiset.sum_zero, add_zero] at hcsum; subst hcsum
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hbr2 x hx; clear * - this; omega) hbsum)
    · exact hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hB0 hC0
        (fun x hx => by have := hbr2 x hx; clear * - this; omega)
        (fun y hy => by have := hcr2 y hy; clear * - this; omega)
        hbsum hcsum (noDivPair_gcd_bound hne hbr2 hcr2 hbsum hcsum hP_le hsub hsafe)

private lemma hasMultiTree_of_noDivPair {d : ℕ} {br cr M2_sub P : Multiset ℕ}
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : br.sum = d) (hcsum : cr.sum = d)
    (hP_le : P ≤ br + cr) (hsub : br + cr ≤ M2_sub)
    (hsafe : NoDivPairIn M2_sub P) :
    HasMultiTree d br cr := by
  rcases hsafe with ⟨r1, r2, hr1, hr2, hnodiv⟩
  exact hasMultiTree_of_no_div_pair hbr_ne hcr_ne (Multiset.mem_of_le hP_le hr1)
    (Multiset.mem_of_le hP_le hr2)
    (fun x hx => by rcases Multiset.mem_add.mp hx with h | h; exact hbr2 x h; exact hcr2 x h)
    hbsum hcsum (fun g hg2 h1 h2 hm => hnodiv g hg2 h1 h2 (Multiset.mem_of_le hsub hm))

private lemma hasMultiTree_of_noDivPair_cons {d a : ℕ} {br cr M2_sub P : Multiset ℕ}
    (ha2 : 2 ≤ a) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : a + br.sum = d) (hcsum : cr.sum = d)
    (hP_le : P ≤ br + cr) (hsub : br + cr ≤ M2_sub) (hsafe : NoDivPairIn M2_sub P) :
    HasMultiTree d (a ::ₘ br) cr := by
  set g := ((a ::ₘ br) + cr).gcd with hg_def
  have hbound : g * ((a ::ₘ br).card + cr.card - 1) ≤ d := by
    by_cases hg1 : g ≤ 1
    · have h1 := multiset_sum_ge_mul_card hbr2; have h2 := multiset_sum_ge_mul_card hcr2
      rw [Multiset.card_cons]
      have hc : br.card + 1 + cr.card - 1 ≤ d := by clear * - h1 h2 hbsum hcsum ha2; omega
      exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using hc)
    · have hg2 : 2 ≤ g := by clear * - hg1; omega
      have h2d : 2 * d = a + (br + cr).sum := by rw [Multiset.sum_add]; clear * - hbsum hcsum; omega
      rcases hsafe with ⟨r1, r2, hr1, hr2, hnodiv⟩
      have hg_not : g ∉ M2_sub := hnodiv g hg2
        (Multiset.gcd_dvd (Multiset.mem_of_le (add_le_add (Multiset.le_cons_self _ _) le_rfl) (Multiset.mem_of_le hP_le hr1)))
        (Multiset.gcd_dvd (Multiset.mem_of_le (add_le_add (Multiset.le_cons_self _ _) le_rfl) (Multiset.mem_of_le hP_le hr2)))
      have hge2g : ∀ z ∈ br + cr, 2 * g ≤ z := fun z hz => by
        have hzd : g ∣ z := Multiset.gcd_dvd (Multiset.mem_of_le (add_le_add (Multiset.le_cons_self _ _) le_rfl) hz)
        have hzne : z ≠ g := fun h => hg_not (Multiset.mem_of_le hsub (h ▸ hz))
        have hzpos : 0 < z := by
          rcases Multiset.mem_add.mp hz with h | h
          · have := hbr2 z h; clear * - this; omega
          · have := hcr2 z h; clear * - this; omega
        rcases hzd with ⟨k, rfl⟩
        have hk2 : 2 ≤ k := by
          by_contra hk; push Not at hk
          have : k = 0 ∨ k = 1 := by clear * - hk; omega
          rcases this with rfl | rfl; simp at hzpos; exact hzne (mul_one g)
        have := Nat.mul_le_mul_left g hk2; clear * - this; omega
      have hsum_ge := multiset_sum_ge_mul_card_comm hge2g
      rw [Multiset.card_add] at hsum_ge
      rw [Multiset.card_cons, show br.card + 1 + cr.card - 1 = br.card + cr.card by omega]
      have hmul2 : 2 * (g * (br.card + cr.card)) = 2 * g * (br.card + cr.card) := by ring
      clear * - h2d hsum_ge hmul2; omega
  exact universal_multiTree ((a ::ₘ br).card + cr.card) rfl Multiset.cons_ne_zero hcr_ne
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - ha2; omega
      · have := hbr2 x hx'; clear * - this; omega)
    (fun y hy => by have := hcr2 y hy; clear * - this; omega)
    (by rw [Multiset.sum_cons]; exact hbsum) hcsum hbound

private lemma not_all_dvd_of_noDivPair {br cr M2_sub P : Multiset ℕ} {c0 : ℕ}
    (hc0_ge2 : 2 ≤ c0) (hcr_c2 : 2 ≤ cr.card)
    (hP_le : P ≤ br + cr) (hsub : br + cr ≤ M2_sub)
    (hsafe : NoDivPairIn M2_sub P) (hcr_const : ∀ y ∈ cr, y = c0) :
    ∃ x ∈ br, ¬ c0 ∣ x := by
  have hcr_ne : cr ≠ 0 := Multiset.card_pos.mp (by clear * - hcr_c2; omega)
  have hc0_mem : c0 ∈ cr := by
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hcr_ne
    exact (hcr_const y hy) ▸ hy
  by_contra hnot; push Not at hnot
  have hall : ∀ z ∈ br + cr, c0 ∣ z := fun z hz => by
    rcases Multiset.mem_add.mp hz with h | h
    · exact hnot z h
    · rw [hcr_const z h]
  rcases hsafe with ⟨r1, r2, hr1, hr2, hnodiv⟩
  exact hnodiv c0 hc0_ge2 (hall r1 (Multiset.mem_of_le hP_le hr1))
    (hall r2 (Multiset.mem_of_le hP_le hr2)) (Multiset.mem_of_le hsub (Multiset.mem_add.mpr (Or.inr hc0_mem)))

/-- Universal `w1 ≠ v1` marked-edge multi-tree whenever `2 ∈ br + cr` and every other element
    of `br + cr` is `≥ 3` (automatic in Section 5 since `M.count 2 = 1`, ZERO odd needed!). -/

private lemma edgeAt_of_unique_two {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (h2 : 2 ∈ br + cr) (her_ge3 : ∀ z ∈ (br + cr).erase 2, 3 ≤ z) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  by_cases hB0 : br = 0
  · subst hB0; simp only [Multiset.sum_zero, add_zero] at hbsum; subst hbsum
    have hcr_ne : cr ≠ 0 := by intro hc0; subst hc0; simp at hcsum; exact hne hcsum.symm
    exact singleton_star_edgeAt hv1 hcr_ne (fun y hy => by have := hcr2 y hy; clear * - this; omega) hcsum
  · by_cases hC0 : cr = 0
    · subst hC0; simp only [Multiset.sum_zero, add_zero] at hcsum; subst hcsum
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hbr2 x hx; clear * - this; omega) hbsum)
    · set g := (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) ::ₘ (br + cr)).gcd with hg_def
      have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) (Multiset.gcd_dvd (Multiset.mem_cons_of_mem h2))
      have hbound : g * (br.card + cr.card) ≤ d - min w1 v1 := by
        by_cases hg1 : g ≤ 1
        · exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using card_le_sub_min_of_ge2 hbr2 hcr2 hbsum hcsum)
        · have hg2 : g = 2 := by clear * - hg1 hg_le2; omega
          have h2d : 2 * (d - min w1 v1) = Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) + (br + cr).sum := by
            rw [Multiset.sum_add]; clear * - hbsum hcsum; omega
          have hd_diff : 2 ≤ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) := by
            have := Nat.le_of_dvd (by clear * - hne; omega)
              (show g ∣ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) from Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
            clear * - this hg2; omega
          have her_ge4 : ∀ z ∈ (br + cr).erase 2, 4 ≤ z := fun z hz => by
            have h3 := her_ge3 z hz
            have hd : 2 ∣ z := hg2 ▸ Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_of_mem_erase hz))
            rcases hd with ⟨m, rfl⟩; clear * - h3; omega
          have hsum_er := multiset_sum_ge_mul_card her_ge4
          have hss : 2 + ((br + cr).erase 2).sum = (br + cr).sum := by
            have := congrArg Multiset.sum (Multiset.cons_erase h2); simpa [Multiset.sum_cons] using this
          have hcs : ((br + cr).erase 2).card + 1 = br.card + cr.card := by
            have := congrArg Multiset.card (Multiset.cons_erase h2); simpa [Multiset.card_cons, Multiset.card_add] using this
          rw [hg2]; clear * - h2d hd_diff hsum_er hss hcs; omega
      exact hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hB0 hC0
        (fun x hx => by have := hbr2 x hx; clear * - this; omega)
        (fun y hy => by have := hcr2 y hy; clear * - this; omega) hbsum hcsum hbound

private lemma tie3_of_unique_two {d : ℕ} {br cr : Multiset ℕ}
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : 3 + br.sum = d) (hcsum : 3 + cr.sum = d)
    (h2 : 2 ∈ br + cr) (her_ge3 : ∀ z ∈ (br + cr).erase 2, 3 ≤ z) :
    HasMultiTreeEdgeAt d (3 ::ₘ br) (3 ::ₘ cr) 3 3 := by
  have hsum_eq : br.sum = cr.sum := by clear * - hbsum hcsum; omega
  have hd_pos : 1 ≤ br.sum := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hbr_ne
    have h1 := hbr2 x hx; have h2' := Multiset.le_sum_of_mem hx; clear * - h1 h2'; omega
  set g := (br + cr).gcd with hg_def
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) (Multiset.gcd_dvd h2)
  have hbound : g * (br.card + cr.card - 1) ≤ br.sum := by
    by_cases hg1 : g ≤ 1
    · have h1 := multiset_sum_ge_mul_card hbr2; have h2' := multiset_sum_ge_mul_card hcr2
      have hcard : br.card + cr.card - 1 ≤ br.sum := by clear * - h1 h2' hsum_eq; omega
      exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using hcard)
    · have hg2 : g = 2 := by clear * - hg1 hg_le2; omega
      have her_ge4 : ∀ z ∈ (br + cr).erase 2, 4 ≤ z := fun z hz => by
        have h3 := her_ge3 z hz
        have hd : 2 ∣ z := hg2 ▸ Multiset.gcd_dvd (Multiset.mem_of_mem_erase hz)
        rcases hd with ⟨m, rfl⟩; clear * - h3; omega
      have hsum_er := multiset_sum_ge_mul_card her_ge4
      have hss : 2 + ((br + cr).erase 2).sum = 2 * br.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h2)
        rw [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this hsum_eq; omega
      have hcs : ((br + cr).erase 2).card + 1 = br.card + cr.card := by
        have := congrArg Multiset.card (Multiset.cons_erase h2); simpa [Multiset.card_cons, Multiset.card_add] using this
      rw [hg2]; clear * - hsum_er hss hcs; omega
  have hmt : HasMultiTree br.sum br cr :=
    universal_multiTree (br.card + cr.card) rfl hbr_ne hcr_ne
      (fun x hx => by have := hbr2 x hx; clear * - this; omega)
      (fun y hy => by have := hcr2 y hy; clear * - this; omega) rfl hsum_eq.symm hbound
  have hcast : br.sum + 2 + 1 = d := by clear * - hbsum; omega
  rcases Multiset.mem_add.mp h2 with h2b | h2c
  · exact edgeAt_cast hcast (multiTree_edge_tt_star_left (by decide) hd_pos h2b hmt)
  · exact edgeAt_cast hcast (multiTree_edge_tt_star_right (by decide) hd_pos h2c hmt)

/-- Universal tie-`(t + 1, t + 1)` marked-edge multi-tree for `4 ≤ v`, `2 ≤ B2.card`,
    `B2.sum = C2.sum`, `∀ x ∈ B2, v - 1 ≤ x`, `∀ y ∈ C2, v - 1 ≤ y ∧ y ≤ v`,
    and `C2` not constant dividing all of `B2`. ZERO exceptions to infinity! -/

private lemma multiTree_edge_tt_of_all_ge_sub1 {v : ℕ} {B2 C2 : Multiset ℕ}
    (hv4 : 4 ≤ v) (hB2_c2 : 2 ≤ B2.card) (hC2_ne : C2 ≠ 0)
    (hB2_ge : ∀ x ∈ B2, v - 1 ≤ x)
    (hC2_ge : ∀ y ∈ C2, v - 1 ≤ y) (hC2_le : ∀ y ∈ C2, y ≤ v)
    (hsum : B2.sum = C2.sum)
    (hnot_const_dvd : ∀ c0, (∀ y ∈ C2, y = c0) → ∃ x ∈ B2, ¬ c0 ∣ x) :
    ∃ t, 1 ≤ t ∧ t ≤ v - 2 ∧
      HasMultiTreeEdgeAt (B2.sum + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) := by
  have hbuild_L : ∀ (b0 t : ℕ) (crL crR : Multiset ℕ),
      b0 ∈ B2 → 1 ≤ t → t ≤ v - 2 →
      C2 = crL + crR → crR ≠ 0 → b0 = t + crL.sum →
      ∃ t', 1 ≤ t' ∧ t' ≤ v - 2 ∧
        HasMultiTreeEdgeAt (B2.sum + t' + 1) ((t' + 1) ::ₘ B2) ((t' + 1) ::ₘ C2) (t' + 1) (t' + 1) := by
    intro b0 t crL crR hb0 ht1 ht_le hC2_eq hcrR_ne hbalL
    set brR := B2.erase b0
    have hB2_eq : B2 = b0 ::ₘ brR := (Multiset.cons_erase hb0).symm
    have hbrR_ne : brR ≠ 0 := by
      intro h0; rw [h0] at hB2_eq
      have := congrArg Multiset.card hB2_eq; simp at this; clear * - this hB2_c2; omega
    have hbalR : t + brR.sum = crR.sum := by
      have h1 : b0 + brR.sum = B2.sum := by rw [hB2_eq, Multiset.sum_cons]
      have h2 : crL.sum + crR.sum = C2.sum := by rw [hC2_eq, Multiset.sum_add]
      clear * - h1 h2 hsum hbalL; omega
    have hL : HasMultiTree b0 {b0} (t ::ₘ crL) := by
      have hne : t ::ₘ crL ≠ 0 := Multiset.cons_ne_zero
      have hpos : ∀ y ∈ t ::ₘ crL, 0 < y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · clear * - ht1; omega
        · have := hC2_ge y (by rw [hC2_eq]; exact Multiset.mem_add.mpr (Or.inl hy')); clear * - this hv4; omega
      have hs : (t ::ₘ crL).sum = b0 := by rw [Multiset.sum_cons]; exact hbalL.symm
      rw [← hs]; exact multiTree_symm (star_multiTree hne hpos)
    have hR : HasMultiTree crR.sum (t ::ₘ brR) crR := by
      set g := ((t ::ₘ brR) + crR).gcd
      have hg_le : g ≤ t := Nat.le_of_dvd (by clear * - ht1; omega)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hge2g : ∀ z ∈ brR + crR, 2 * g ≤ z := by
        intro z hz
        have hzd : g ∣ z := Multiset.gcd_dvd (by
          rcases Multiset.mem_add.mp hz with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
          · exact Multiset.mem_add.mpr (Or.inr h))
        have hz_ge : v - 1 ≤ z := by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hB2_ge z (Multiset.mem_of_mem_erase h)
          · exact hC2_ge z (by rw [hC2_eq]; exact Multiset.mem_add.mpr (Or.inr h))
        rcases hzd with ⟨k, rfl⟩
        have hk2 : 2 ≤ k := by
          by_contra hk; push Not at hk
          have : k = 0 ∨ k = 1 := by clear * - hk; omega
          rcases this with rfl | rfl
          · simp at hz_ge; clear * - hz_ge hv4; omega
          · rw [mul_one] at hz_ge; clear * - hz_ge hg_le ht_le hv4; omega
        have := Nat.mul_le_mul_left g hk2; clear * - this; omega
      have hsum_ge := multiset_sum_ge_mul_card_comm hge2g
      rw [Multiset.card_add, Multiset.sum_add] at hsum_ge
      have hbound : g * ((t ::ₘ brR).card + crR.card - 1) ≤ crR.sum := by
        rw [Multiset.card_cons, show brR.card + 1 + crR.card - 1 = brR.card + crR.card by clear * -; omega]
        have h2 : 2 * (g * (brR.card + crR.card)) = 2 * g * (brR.card + crR.card) := by ring
        clear * - hsum_ge h2 hbalR; omega
      exact universal_multiTree ((t ::ₘ brR).card + crR.card) rfl Multiset.cons_ne_zero hcrR_ne
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - ht1; omega
          · have := hB2_ge x (Multiset.mem_of_mem_erase hx'); clear * - this hv4; omega)
        (fun y hy => by
          have := hC2_ge y (by rw [hC2_eq]; exact Multiset.mem_add.mpr (Or.inr hy))
          clear * - this hv4; omega)
        (by rw [Multiset.sum_cons]; exact hbalR) rfl hbound
    have hsp := multiTree_edge_tt_of_split ht1 (by have := hB2_ge b0 hb0; clear * - this hv4; omega) hL hR
    have hd_eq : b0 + 1 + crR.sum = B2.sum + t + 1 := by
      have h1 : b0 + brR.sum = B2.sum := by rw [hB2_eq, Multiset.sum_cons]
      clear * - h1 hbalR; omega
    have hB_rw : ({b0} : Multiset ℕ) + brR = B2 := by rw [Multiset.singleton_add, ← hB2_eq]
    have hC_rw : crL + crR = C2 := hC2_eq.symm
    rw [hB_rw, hC_rw] at hsp
    exact ⟨t, ht1, ht_le, edgeAt_cast hd_eq hsp⟩
  have hbuild_R1 : ∀ (b0 : ℕ) (crL crR : Multiset ℕ),
      b0 ∈ B2 → C2 = crL + crR → crR ≠ 0 → 1 + b0 = crR.sum →
      ∃ t', 1 ≤ t' ∧ t' ≤ v - 2 ∧
        HasMultiTreeEdgeAt (B2.sum + t' + 1) ((t' + 1) ::ₘ B2) ((t' + 1) ::ₘ C2) (t' + 1) (t' + 1) := by
    intro b0 crL crR hb0 hC2_eq hcrR_ne hbalR
    set brL := B2.erase b0
    have hB2_eq : B2 = b0 ::ₘ brL := (Multiset.cons_erase hb0).symm
    have hbrL_ne : brL ≠ 0 := by
      intro h0; rw [h0] at hB2_eq
      have := congrArg Multiset.card hB2_eq; simp at this; clear * - this hB2_c2; omega
    have hbalL : brL.sum = 1 + crL.sum := by
      have h1 : b0 + brL.sum = B2.sum := by rw [hB2_eq, Multiset.sum_cons]
      have h2 : crL.sum + crR.sum = C2.sum := by rw [hC2_eq, Multiset.sum_add]
      clear * - h1 h2 hsum hbalR; omega
    have hL : HasMultiTree brL.sum brL (1 ::ₘ crL) := by
      have hgcd1 : (brL + (1 ::ₘ crL)).gcd = 1 :=
        Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
      have hbrL_ge2 : ∀ x ∈ brL, 2 ≤ x := fun x hx => by
        have := hB2_ge x (Multiset.mem_of_mem_erase hx); clear * - this hv4; omega
      have hcrL_ge2 : ∀ y ∈ crL, 2 ≤ y := fun y hy => by
        have := hC2_ge y (by rw [hC2_eq]; exact Multiset.mem_add.mpr (Or.inl hy)); clear * - this hv4; omega
      have h1 := multiset_sum_ge_mul_card hbrL_ge2
      have h2 := multiset_sum_ge_mul_card hcrL_ge2
      exact universal_multiTree (brL.card + (1 ::ₘ crL).card) rfl hbrL_ne Multiset.cons_ne_zero
        (fun x hx => by have := hbrL_ge2 x hx; clear * - this; omega)
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · decide
          · have := hcrL_ge2 y hy'; clear * - this; omega)
        rfl (by rw [Multiset.sum_cons]; exact hbalL.symm)
        (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - h1 h2 hbalL; omega)
    have hR : HasMultiTree crR.sum (1 ::ₘ {b0}) crR := by
      have hgcd1 : ((1 ::ₘ {b0}) + crR).gcd = 1 :=
        Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hcrR_ge2 : ∀ y ∈ crR, 2 ≤ y := fun y hy => by
        have := hC2_ge y (by rw [hC2_eq]; exact Multiset.mem_add.mpr (Or.inr hy)); clear * - this hv4; omega
      have h2 := multiset_sum_ge_mul_card hcrR_ge2
      have hb0_ge2 : 2 ≤ b0 := by have := hB2_ge b0 hb0; clear * - this hv4; omega
      exact universal_multiTree ((1 ::ₘ ({b0} : Multiset ℕ)).card + crR.card) rfl Multiset.cons_ne_zero hcrR_ne
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · decide
          · rw [Multiset.mem_singleton.mp hx']; clear * - hb0_ge2; omega)
        (fun y hy => by have := hcrR_ge2 y hy; clear * - this; omega)
        (by simp; exact hbalR) rfl
        (by rw [hgcd1, one_mul]; simp; clear * - h2 hb0_ge2 hbalR; omega)
    have hdL_pos : 1 ≤ brL.sum := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hbrL_ne
      have h1 := hB2_ge x (Multiset.mem_of_mem_erase hx); have h2 := Multiset.le_sum_of_mem hx
      clear * - h1 h2 hv4; omega
    have hsp := multiTree_edge_tt_of_split le_rfl hdL_pos hL hR
    have hd_eq : brL.sum + 1 + crR.sum = B2.sum + 1 + 1 := by
      have h1 : b0 + brL.sum = B2.sum := by rw [hB2_eq, Multiset.sum_cons]
      clear * - h1 hbalR; omega
    have hB_rw : brL + {b0} = B2 := by rw [add_comm, Multiset.singleton_add, ← hB2_eq]
    have hC_rw : crL + crR = C2 := hC2_eq.symm
    rw [hB_rw, hC_rw] at hsp
    exact ⟨1, le_rfl, by clear * - hv4; omega, edgeAt_cast hd_eq hsp⟩
  have htry_b0 : ∀ b0 ∈ B2, (∃ t, 1 ≤ t ∧ t ≤ v - 2 ∧
      HasMultiTreeEdgeAt (B2.sum + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1)) ∨
      (∃ c0, (∀ y ∈ C2, y = c0) ∧ c0 ∣ b0) := by
    intro b0 hb0
    have hLc_sp := multiset_sort_spec C2; set Lc := C2.sort (· ≤ ·)
    have hLc_ge : ∀ y ∈ Lc, v - 1 ≤ y := fun y hy => hC2_ge y ((hLc_sp.2.2.2.2 y).mp hy)
    have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy => hC2_le y ((hLc_sp.2.2.2.2 y).mp hy)
    have hb0_lt : b0 < Lc.sum := by
      have hbr_ne : B2.erase b0 ≠ 0 := by
        intro h0
        have := congrArg Multiset.card (Multiset.cons_erase hb0)
        rw [h0] at this; simp at this; clear * - this hB2_c2; omega
      obtain ⟨b1, hb1⟩ := Multiset.exists_mem_of_ne_zero hbr_ne
      have h1 := hB2_ge b1 (Multiset.mem_of_mem_erase hb1)
      have h2 := Multiset.le_sum_of_mem hb1
      have h3 : b0 + (B2.erase b0).sum = Lc.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hb0)
        rw [Multiset.sum_cons, hsum, ← hLc_sp.2.1, Multiset.sum_coe] at this; exact this
      clear * - h1 h2 h3 hv4; omega
    let P : ℕ → Prop := fun k => (Lc.take k).sum < b0
    have hP0 : P 0 := by
      have := hB2_ge b0 hb0; simp only [P, List.take_zero, List.sum_nil]; clear * - this hv4; omega
    rcases exists_max_below (P := P) (Nat.zero_le Lc.length) hP0 with ⟨k, _, hk_le, hPk, hmax⟩
    have hk_lt : k < Lc.length := by
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · dsimp [P] at hPk; rw [List.take_length] at hPk; clear * - hPk hb0_lt; omega
      · exact hlt
    have hnot : b0 ≤ (Lc.take (k + 1)).sum := by
      have := hmax hk_lt; dsimp [P] at this; clear * - this; omega
    have hstep : (Lc.take (k + 1)).sum = (Lc.take k).sum + Lc[k]'hk_lt := by
      rw [List.take_succ_eq_append_getElem hk_lt, List.sum_append, List.sum_singleton]
    have hLk_ge : v - 1 ≤ Lc[k]'hk_lt := hLc_ge _ (List.getElem_mem hk_lt)
    have hLk_le : Lc[k]'hk_lt ≤ v := hLc_le _ (List.getElem_mem hk_lt)
    set crL : Multiset ℕ := ((Lc.take k : List ℕ) : Multiset ℕ)
    set crR : Multiset ℕ := ((Lc.drop k : List ℕ) : Multiset ℕ)
    have hC2_sp : C2 = crL + crR := by
      rw [← hLc_sp.2.1]; exact (list_split_take_drop Lc k (le_of_lt hk_lt)).1.symm
    have hcrR_ne : crR ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0
      dsimp only [crR] at this; rw [Multiset.coe_card, List.length_drop, Multiset.card_zero] at this
      clear * - this hk_lt; omega
    have hcrL_s : crL.sum = (Lc.take k).sum := by dsimp only [crL]; rw [Multiset.sum_coe]
    set t := b0 - crL.sum with ht_def
    have ht1 : 1 ≤ t := by dsimp [P] at hPk; clear * - hPk hcrL_s ht_def; omega
    by_cases ht_le : t ≤ v - 2
    · exact Or.inl (hbuild_L b0 t crL crR hb0 ht1 ht_le hC2_sp hcrR_ne (by clear * - ht_def hPk hcrL_s; omega))
    · have ht_ge : v - 1 ≤ t := by clear * - ht_le; omega
      by_cases heq1 : (Lc.take (k + 1)).sum = b0 + 1
      · set crR1 : Multiset ℕ := ((Lc.take (k + 1) : List ℕ) : Multiset ℕ)
        set crL1 : Multiset ℕ := ((Lc.drop (k + 1) : List ℕ) : Multiset ℕ)
        have hC2_sp1 : C2 = crL1 + crR1 := by
          rw [← hLc_sp.2.1, add_comm]; exact (list_split_take_drop Lc (k + 1) hk_lt).1.symm
        have hcrR1_ne : crR1 ≠ 0 := by
          intro h0; have := congrArg Multiset.card h0
          dsimp only [crR1] at this; rw [Multiset.coe_card, List.length_take, Multiset.card_zero] at this
          clear * - this hk_lt; omega
        have hcrR1_s : crR1.sum = b0 + 1 := by dsimp only [crR1]; rw [Multiset.sum_coe]; exact heq1
        exact Or.inl (hbuild_R1 b0 crL1 crR1 hb0 hC2_sp1 hcrR1_ne (by clear * - hcrR1_s; omega))
      · have heq0 : (Lc.take (k + 1)).sum = b0 := by
          clear * - hstep hnot hPk hcrL_s ht_def ht_ge hLk_ge hLk_le heq1 hv4; omega
        set crA : Multiset ℕ := ((Lc.take (k + 1) : List ℕ) : Multiset ℕ)
        set crB : Multiset ℕ := ((Lc.drop (k + 1) : List ℕ) : Multiset ℕ)
        have hC2_sp1 : C2 = crA + crB := by
          rw [← hLc_sp.2.1]; exact (list_split_take_drop Lc (k + 1) hk_lt).1.symm
        have hcrA_s : crA.sum = b0 := by dsimp only [crA]; rw [Multiset.sum_coe]; exact heq0
        have hcrB_ne : crB ≠ 0 := by
          intro h0; rw [h0, add_zero] at hC2_sp1
          have : Lc.sum = b0 := by rw [← Multiset.sum_coe, hLc_sp.2.1, hC2_sp1, hcrA_s]
          clear * - this hb0_lt; omega
        by_cases hswap : (v - 1 ∈ crA ∧ v ∈ crB)
        · set crR1 := v ::ₘ crA.erase (v - 1)
          set crL1 := (v - 1) ::ₘ crB.erase v
          have hC2_sw : C2 = crL1 + crR1 := by
            calc C2 = ((v - 1) ::ₘ crA.erase (v - 1)) + (v ::ₘ crB.erase v) := by
                  rw [hC2_sp1, Multiset.cons_erase hswap.1, Multiset.cons_erase hswap.2]
              _ = crL1 + crR1 := by dsimp only [crL1, crR1]; simp only [← Multiset.singleton_add]; abel
          have hcrR1_s : 1 + b0 = crR1.sum := by
            have h1 : (v - 1) + (crA.erase (v - 1)).sum = crA.sum := by
              have := congrArg Multiset.sum (Multiset.cons_erase hswap.1); simpa [Multiset.sum_cons] using this
            dsimp only [crR1]; rw [Multiset.sum_cons]; clear * - h1 hcrA_s hv4; omega
          exact Or.inl (hbuild_R1 b0 crL1 crR1 hb0 hC2_sw Multiset.cons_ne_zero hcrR1_s)
        · right
          have hLc_const : ∀ y ∈ C2, y = Lc[0]'(by clear * - hk_lt; omega) := by
            intro y hy
            have hyL : y ∈ Lc := (hLc_sp.2.2.2.2 y).mpr hy
            rcases List.getElem_of_mem hyL with ⟨i, hi, rfl⟩
            have h0_le : Lc[0]'(by clear * - hk_lt; omega) ≤ Lc[i]'hi :=
              list_getElem_mono_of_pairwise hLc_sp.1 (Nat.zero_le i) hi
            have hi_le : Lc[i]'hi ≤ Lc[Lc.length - 1]'(by clear * - hk_lt; omega) :=
              list_getElem_mono_of_pairwise hLc_sp.1 (by clear * - hi; omega) (by clear * - hk_lt; omega)
            have h0_mem_A : Lc[0]'(by clear * - hk_lt; omega) ∈ crA := by
              dsimp only [crA]; rw [Multiset.mem_coe]
              have : (Lc.take (k + 1))[0]'(by rw [List.length_take, Nat.min_eq_left hk_lt]; omega) =
                  Lc[0]'(by clear * - hk_lt; omega) := List.getElem_take
              rw [← this]; exact List.getElem_mem _
            have hlast_mem_B : Lc[Lc.length - 1]'(by clear * - hk_lt; omega) ∈ crB := by
              have hk1_lt : k + 1 < Lc.length := by
                by_contra hge; push Not at hge
                have hlen0 : (Lc.drop (k + 1)).length = 0 := by rw [List.length_drop]; clear * - hge; omega
                have hdp0 : Lc.drop (k + 1) = [] := List.eq_nil_of_length_eq_zero hlen0
                exact hcrB_ne (by dsimp only [crB]; rw [hdp0]; rfl)
              dsimp only [crB]; rw [Multiset.mem_coe]
              have hidx : Lc.length - 1 - (k + 1) < (Lc.drop (k + 1)).length := by
                rw [List.length_drop]; clear * - hk1_lt; omega
              have hget : (Lc.drop (k + 1))[Lc.length - 1 - (k + 1)]'hidx =
                  Lc[Lc.length - 1]'(by clear * - hk_lt; omega) := by
                rw [List.getElem_drop]; congr 1; clear * - hk1_lt; omega
              rw [← hget]; exact List.getElem_mem _
            have h0_ge : v - 1 ≤ Lc[0]'(by clear * - hk_lt; omega) := hLc_ge _ (List.getElem_mem (by clear * - hk_lt; omega))
            have hlast_le : Lc[Lc.length - 1]'(by clear * - hk_lt; omega) ≤ v := hLc_le _ (List.getElem_mem (by clear * - hk_lt; omega))
            by_contra hne
            have h0_eq : Lc[0]'(by clear * - hk_lt; omega) = v - 1 := by clear * - h0_le hi_le h0_ge hlast_le hne hv4; omega
            have hlast_eq : Lc[Lc.length - 1]'(by clear * - hk_lt; omega) = v := by clear * - h0_le hi_le h0_ge hlast_le hne hv4; omega
            exact hswap ⟨h0_eq ▸ h0_mem_A, hlast_eq ▸ hlast_mem_B⟩
          refine ⟨Lc[0]'(by clear * - hk_lt; omega), hLc_const, ?_⟩
          have hcrA_rep : crA = Multiset.replicate crA.card (Lc[0]'(by clear * - hk_lt; omega)) :=
            multiset_eq_replicate_of_all_eq (fun y hy => hLc_const y (by rw [hC2_sp1]; exact Multiset.mem_add.mpr (Or.inl hy)))
          have hsA : crA.sum = crA.card * Lc[0]'(by clear * - hk_lt; omega) := by
            conv_lhs => rw [hcrA_rep]; simp [Multiset.sum_replicate, smul_eq_mul]
          rw [← hcrA_s, hsA]; exact dvd_mul_left _ _
  have hB2_ne : B2 ≠ 0 := Multiset.card_pos.mp (by clear * - hB2_c2; omega)
  obtain ⟨b0, hb0⟩ := Multiset.exists_mem_of_ne_zero hB2_ne
  rcases htry_b0 b0 hb0 with hres | ⟨c0, hC2_const, _⟩
  · exact hres
  · rcases hnot_const_dvd c0 hC2_const with ⟨b1, hb1, hndvd⟩
    rcases htry_b0 b1 hb1 with hres | ⟨c1, hC2_const1, hdvd1⟩
    · exact hres
    · exfalso
      obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hC2_ne
      have hc01 : c0 = c1 := (hC2_const y0 hy0).symm.trans (hC2_const1 y0 hy0)
      exact hndvd (hc01 ▸ hdvd1)

/-- Streamlined Section 5 helper for `4 ≤ v < w`, `Δ = w - v`, `B2 = {b0}` (`|B2| = 1`):
    finds `x1 ∈ B1` with `3 ≤ x1 < b0` and swaps `x1` with `b0`; `2` stays in `T1'`
    (handled by `edgeAt_of_unique_two` / `tie3_of_unique_two` with ZERO odd needed!). -/

private lemma m1_s5_tie_wv_b2_singleton {d p q s w v b0 : ℕ}
    {B C B1 C1 C2 M2_sub P2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hB_eq : B = w ::ₘ (B1 + {b0})) (hC_eq : C = v ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : 1 + C2.card + 1 = q)
    (hbal2 : b0 = C2.sum)
    (h2_1 : 2 ∈ B1 + C1) (hc2_le1 : (B1 + C1).count 2 ≤ 1)
    (hC2_ge : ∀ y ∈ C2, v - 1 ≤ y)
    (hP2_le : P2 ≤ ({b0} : Multiset ℕ) + C2) (_hsub2 : ({b0} : Multiset ℕ) + C2 ≤ M2_sub)
    (hsafe2 : NoDivPairIn M2_sub P2)
    (hM2_le : (B1 + C1).erase 2 + ({b0} + C2) ≤ M2_sub) (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_c2 : 2 ≤ B1.card := by
    have := congrArg Multiset.card hB_eq; simp at this; clear * - this hB_card; omega
  have hbal1 : C1.sum = B1.sum + (w - v) := by
    have h1 : B.sum = w + B1.sum + b0 := by
      have := congrArg Multiset.sum hB_eq; simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_singleton] at this
      clear * - this; omega
    have h2 : C.sum = v + C1.sum + C2.sum := by
      have := congrArg Multiset.sum hC_eq; simp only [Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this; omega
    clear * - hB_sum hC_sum h1 h2 hbal2 hvw; omega
  have hb0_le : b0 ≤ w := hB_le b0 (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  have hb0_ge : (q - 2) * (v - 1) ≤ b0 := by
    have h := multiset_sum_ge_mul_card hC2_ge
    rw [show C2.card = q - 2 by clear * - hcard2 hp4 hpq; omega] at h
    clear * - h hbal2; omega
  have hC1_le_sum : C1.sum ≤ C1.card * v :=
    multiset_sum_le_mul_card (fun y hy => hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hB1_c2_cnt : B1.count 2 ≤ 1 := by
    have := Multiset.count_add 2 B1 C1; clear * - this hc2_le1; omega
  have hno_b0_plus2 : ¬ b0 + 2 ≤ B1.sum := by
    intro hbig
    have hp2_ge : (p - 2) * (v - 1) ≤ b0 :=
      le_trans (Nat.mul_le_mul_right _ (by clear * - hp4 hpq; omega)) hb0_ge
    have hC1_c : C1.card ≤ p - 3 := by clear * - hcard1 hB1_c2 hp4; omega
    have hC1_up : C1.sum ≤ (p - 3) * v := le_trans hC1_le_sum (Nat.mul_le_mul_right v hC1_c)
    have hcomb : 2 * ((p - 2) * (v - 1)) + 2 ≤ (p - 2) * v := by
      have h1 : (p - 3) * v + v = (p - 2) * v := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show p - 3 + 1 = p - 2 by clear * - hp4; omega]
      clear * - hbal1 hbig hb0_le hp2_ge hC1_up h1 hv4 hvw; omega
    have hpos : (p - 2) * v < 2 * ((p - 2) * (v - 1)) + 2 := by
      have hmul : 2 * 2 ≤ (p - 2) * (v - 2) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4; omega)
      have h1 : (p - 2) * (v - 1) + (p - 2) = (p - 2) * v := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, show v - 1 + 1 = v by clear * - hv4; omega]
      have h2 : (p - 2) * (v - 2) + (p - 2) = (p - 2) * (v - 1) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, show v - 2 + 1 = v - 1 by clear * - hv4; omega]
      clear * - hmul h1 h2; omega
    clear * - hcomb hpos; omega
  have hex_x1 : ∃ x1 ∈ B1, 3 ≤ x1 ∧ x1 < b0 := by
    by_contra hall; push Not at hall
    have hne_er : B1.erase 2 ≠ 0 := by
      intro h0
      by_cases h2b : 2 ∈ B1
      · have := congrArg Multiset.card (Multiset.cons_erase h2b)
        rw [h0] at this; simp at this; clear * - this hB1_c2; omega
      · rw [Multiset.erase_of_notMem h2b] at h0; rw [h0] at hB1_c2; simp at hB1_c2
    obtain ⟨x0, hx0⟩ := Multiset.exists_mem_of_ne_zero hne_er
    have hx0_B1 : x0 ∈ B1 := Multiset.mem_of_mem_erase hx0
    have hx0_ne2 : x0 ≠ 2 := by
      intro heq; subst heq
      have := Multiset.count_pos.mpr hx0; rw [Multiset.count_erase_self] at this
      clear * - this hB1_c2_cnt; omega
    have hx0_ge3 : 3 ≤ x0 := by have := hB1_ge2 x0 hx0_B1; clear * - this hx0_ne2; omega
    have hx0_ge_b0 : b0 ≤ x0 := hall x0 hx0_B1 hx0_ge3
    have her_ne : B1.erase x0 ≠ 0 := by
      intro h0
      have := congrArg Multiset.card (Multiset.cons_erase hx0_B1)
      rw [h0] at this; simp at this; clear * - this hB1_c2; omega
    obtain ⟨x2, hx2⟩ := Multiset.exists_mem_of_ne_zero her_ne
    have hx2_ge2 : 2 ≤ x2 := hB1_ge2 x2 (Multiset.mem_of_mem_erase hx2)
    have hsum_ge : x0 + x2 ≤ B1.sum := by
      have h1 : x0 + (B1.erase x0).sum = B1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hx0_B1); simpa [Multiset.sum_cons] using this
      have h2 := Multiset.le_sum_of_mem hx2; clear * - h1 h2; omega
    exact hno_b0_plus2 (by clear * - hsum_ge hx0_ge_b0 hx2_ge2; omega)
  rcases hex_x1 with ⟨x1, hx1, hx1_3, hx1_lt⟩
  set B1' := b0 ::ₘ B1.erase x1; set B2' : Multiset ℕ := {x1}
  have hB_eq' : B = w ::ₘ (B1' + B2') := by
    calc B = w ::ₘ ((x1 ::ₘ B1.erase x1) + {b0}) := by rw [hB_eq, Multiset.cons_erase hx1]
      _ = w ::ₘ (B1' + B2') := by dsimp only [B1', B2']; simp only [← Multiset.singleton_add]; abel
  have hcard1' : B1'.card + C1.card + 1 = p := by
    have hce : (B1.erase x1).card + 1 = B1.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hx1); simpa [Multiset.card_cons] using this
    dsimp only [B1']; rw [Multiset.card_cons]; clear * - hcard1 hce; omega
  have hcard2' : B2'.card + C2.card + 1 = q := by dsimp only [B2']; simp; clear * - hcard2; omega
  have hB1'_sum : B1'.sum + x1 = B1.sum + b0 := by
    have hs : x1 + (B1.erase x1).sum = B1.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase hx1); simpa [Multiset.sum_cons] using this
    dsimp only [B1']; rw [Multiset.sum_cons]; clear * - hs; omega
  have hB2'_s : B2'.sum = x1 := by dsimp only [B2']; simp
  have hΔ' : (C1.sum : ℤ) - (B1'.sum : ℤ) = (w : ℤ) - (v : ℤ) - ((b0 : ℤ) - (x1 : ℤ)) := by
    clear * - hbal1 hB1'_sum hvw; omega
  have hB1'_ge2 : ∀ x ∈ B1', 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2'_ge2 : ∀ x ∈ B2', 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have h2_1' : 2 ∈ B1' + C1 := by
    rcases Multiset.mem_add.mp h2_1 with h2b | h2c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by clear * - hx1_3; omega)).mpr h2b)))
    · exact Multiset.mem_add.mpr (Or.inr h2c)
  have her1'_ge3 : ∀ z ∈ (B1' + C1).erase 2, 3 ≤ z := by
    intro z hz
    have hle : (B1' + C1).erase 2 ≤ M2_sub := by
      have h1 : (B1' + C1).erase 2 = b0 ::ₘ ((B1 + C1).erase 2).erase x1 := by
        have hne : b0 ≠ 2 := by clear * - hx1_3 hx1_lt; omega
        have heq1 : B1' + C1 = b0 ::ₘ ((B1 + C1).erase x1) := by
          rw [Multiset.erase_add_left_pos _ hx1]; dsimp only [B1']; simp only [← Multiset.singleton_add]; abel
        rw [heq1, Multiset.erase_cons_tail _ hne, Multiset.erase_comm]
      have h2 : b0 ::ₘ ((B1 + C1).erase 2).erase x1 ≤ (B1 + C1).erase 2 + ({b0} + C2) := by
        have ha : ((B1 + C1).erase 2).erase x1 ≤ (B1 + C1).erase 2 := Multiset.erase_le _ _
        have hb : ({b0} : Multiset ℕ) ≤ ({b0} : Multiset ℕ) + C2 := le_self_add
        calc b0 ::ₘ ((B1 + C1).erase 2).erase x1 = ((B1 + C1).erase 2).erase x1 + {b0} := by
              rw [← Multiset.singleton_add, add_comm]
          _ ≤ (B1 + C1).erase 2 + ({b0} + C2) := add_le_add ha hb
      exact le_trans (h1 ▸ h2) hM2_le
    exact hM2_ge3 z (Multiset.mem_of_le hle hz)
  have hT2'_edge : ∀ w2 v2, 1 ≤ w2 → 1 ≤ v2 → w2 ≠ v2 →
      w2 + B2'.sum = v2 + C2.sum →
      HasMultiTreeEdgeAt (w2 + B2'.sum) (w2 ::ₘ B2') (v2 ::ₘ C2) w2 v2 := by
    intro w2 v2 hw2 hv2 hne2 hbal2'
    have hC2_ne : C2 ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard2; clear * - hcard2 hp4 hpq; omega
    have hdiff2 : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = b0 - x1 := by
      rw [hB2'_s] at hbal2'; clear * - hbal2' hbal2 hx1_lt; omega
    set g := (Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (B2' + C2)).gcd with hg_def
    have hg_bound : g * (B2'.card + C2.card) ≤ (w2 + B2'.sum) - min w2 v2 := by
      by_cases hg1 : g ≤ 1
      · exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using card_le_sub_min_of_ge2 hB2'_ge2 hC2_ge2 rfl hbal2'.symm)
      · have hg2 : 2 ≤ g := by clear * - hg1; omega
        have hg_d : g ∣ b0 - x1 := by rw [← hdiff2]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hg_x1 : g ∣ x1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
        have hg_b0 : g ∣ b0 := by
          have hadd : (b0 - x1) + x1 = b0 := by clear * - hx1_lt; omega
          rw [← hadd]; exact Nat.dvd_add hg_d hg_x1
        have hg_all2 : ∀ z ∈ ({b0} : Multiset ℕ) + C2, g ∣ z := fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · rw [Multiset.mem_singleton.mp h]; exact hg_b0
          · exact Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        have h2d : 2 * ((w2 + B2'.sum) - min w2 v2) = (b0 - x1) + (B2' + C2).sum := by
          rw [← hdiff2, Multiset.sum_add]; clear * - hbal2'; omega
        have hg_le_d : g ≤ b0 - x1 := Nat.le_of_dvd (by clear * - hx1_lt; omega) hg_d
        have hB2'C2_le : B2' + C2 ≤ M2_sub := by
          have hx1_er : x1 ∈ (B1 + C1).erase 2 :=
            (Multiset.mem_erase_of_ne (by clear * - hx1_3; omega)).mpr (Multiset.mem_add.mpr (Or.inl hx1))
          exact le_trans (add_le_add (Multiset.singleton_le.mpr hx1_er) le_add_self) hM2_le
        rcases hsafe2 with ⟨r1, r2, hr1, hr2, hnodiv⟩
        have hg_not : g ∉ M2_sub :=
          hnodiv g hg2 (hg_all2 r1 (Multiset.mem_of_le hP2_le hr1)) (hg_all2 r2 (Multiset.mem_of_le hP2_le hr2))
        have hge2g : ∀ z ∈ B2' + C2, 2 * g ≤ z := fun z hz => by
          have hzd : g ∣ z := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hz)
          have hzne : z ≠ g := fun h => hg_not (Multiset.mem_of_le hB2'C2_le (h ▸ hz))
          have hzpos : 0 < z := by
            rcases Multiset.mem_add.mp hz with h | h
            · have := hB2'_ge2 z h; clear * - this; omega
            · have := hC2_ge2 z h; clear * - this; omega
          rcases hzd with ⟨k, rfl⟩
          have hk2 : 2 ≤ k := by
            by_contra hk; push Not at hk
            have : k = 0 ∨ k = 1 := by clear * - hk; omega
            rcases this with rfl | rfl; simp at hzpos; exact hzne (mul_one g)
          have := Nat.mul_le_mul_left g hk2; clear * - this; omega
        have hsum_ge := multiset_sum_ge_mul_card_comm hge2g
        rw [Multiset.card_add] at hsum_ge
        have hmul2 : 2 * (g * (B2'.card + C2.card)) = 2 * g * (B2'.card + C2.card) := by ring
        clear * - h2d hsum_ge hmul2 hg_le_d; omega
    exact hasMultiTreeEdgeAt_of_ne hw2 hv2 hne2 (Multiset.singleton_ne_zero _) hC2_ne
      (fun x hx => by have := hB2'_ge2 x hx; clear * - this; omega)
      (fun y hy => by have := hC2_ge2 y hy; clear * - this; omega) rfl hbal2'.symm hg_bound
  by_cases hΔ0 : (C1.sum : ℤ) - (B1'.sum : ℤ) = 0
  · have hbal1' : B1'.sum = C1.sum := by clear * - hΔ0; omega
    have hC1_ne : C1 ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hbal1'
      have h2 := Multiset.le_sum_of_mem (show b0 ∈ B1' from Multiset.mem_cons_self _ _)
      clear * - hbal1' h2 hx1_3 hx1_lt; omega
    have ht1 : HasMultiTreeEdgeAt (3 + B1'.sum) (3 ::ₘ B1') (3 ::ₘ C1) 3 3 :=
      tie3_of_unique_two Multiset.cons_ne_zero hC1_ne hB1'_ge2 hC1_ge2 rfl (by clear * - hbal1'; omega) h2_1' her1'_ge3
    have ht2 := hT2'_edge (w - 3) (v - 3) (by clear * - hv4 hvw; omega) (by clear * - hv4; omega)
      (by clear * - hv4 hvw; omega) (by clear * - hB1'_sum hB2'_s hbal1 hbal2 hbal1' hv4 hvw; omega)
    exact glue_2edge_driver hd_eq hB_eq' hC_eq (by clear * - hv4 hvw; omega) (by clear * - hv4; omega)
      hcard1' hcard2' hB_sum (by clear * - hbal1'; omega) hB1'_ge2 hC1_ge2 hB2'_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hv4 hvw; omega) (by clear * - hv4; omega) ht1 ht2
  · rcases choose_w1_v1_ne (wg := w) (vg := v) (Δ := (C1.sum : ℤ) - (B1'.sum : ℤ))
        (by clear * - hv4 hvw; omega) (by clear * - hv4; omega)
        (by clear * - hΔ' hb0_le hx1_3; omega) (by clear * - hΔ' hx1_lt hv4; omega)
        hΔ0 (by clear * - hΔ' hx1_lt; omega) with
        ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
    have hbal1' : w1 + B1'.sum = v1 + C1.sum := by clear * - hdiff; omega
    have hbal2' : w2 + B2'.sum = v2 + C2.sum := by
      have h1 : w + (B1'.sum + B2'.sum) = d := by simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
      have h2 : v + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
      clear * - h1 h2 hw_eq hv_eq hbal1'; omega
    have ht1 := edgeAt_of_unique_two hw1 hv1 hne1 hB1'_ge2 hC1_ge2 rfl hbal1'.symm h2_1' her1'_ge3
    have ht2 := hT2'_edge w2 v2 hw2 hv2 hne2 hbal2'
    exact glue_2edge_driver hd_eq hB_eq' hC_eq hw_eq hv_eq hcard1' hcard2' hB_sum hbal1'
      hB1'_ge2 hC1_ge2 hB2'_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

private lemma m1_s5_split_dispatch {d p q s w v : ℕ}
    {B C B1 B2 C1 C2 M2_sub P2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw5 : 5 ≤ w)
    (hB_eq : B = w ::ₘ (B1 + B2)) (hC_eq : C = v ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hΔ_lo : 2 - (v : ℤ) ≤ (C1.sum : ℤ) - (B1.sum : ℤ))
    (hΔ_hi : (C1.sum : ℤ) - (B1.sum : ℤ) ≤ (w : ℤ) - 2)
    (h2_1 : 2 ∈ B1 + C1) (hc2_le1 : (B1 + C1).count 2 ≤ 1)
    (hP2_le : P2 ≤ B2 + C2) (hsub2 : B2 + C2 ≤ M2_sub) (hsafe2 : NoDivPairIn M2_sub P2)
    (hM2_le : (B1 + C1).erase 2 + (B2 + C2) ≤ M2_sub) (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z)
    (hne0_if_eq : v = w → (C1.sum : ℤ) - (B1.sum : ℤ) ≠ 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have her1_ge3 : ∀ z ∈ (B1 + C1).erase 2, 3 ≤ z :=
    fun z hz => hM2_ge3 z (Multiset.mem_of_le (le_trans le_self_add hM2_le) hz)
  have hbal_tot : w + B1.sum + B2.sum = v + C1.sum + C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : v + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  by_cases hΔ0 : (C1.sum : ℤ) - (B1.sum : ℤ) = 0
  · have hvw_lt : v < w := by
      rcases eq_or_lt_of_le hvw with rfl | hlt
      · exact absurd hΔ0 (hne0_if_eq rfl)
      · exact hlt
    have hbal1 : B1.sum = C1.sum := by clear * - hΔ0; omega
    have hB1_ne : B1 ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hbal1
      have hC0 : C1 = 0 := by
        by_contra hne; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
        have h1 := hC1_ge2 y hy; have h2 := Multiset.le_sum_of_mem hy; clear * - hbal1 h1 h2; omega
      rw [h0, hC0] at hcard1; simp at hcard1; clear * - hcard1 hp4; omega
    have hC1_ne : C1 ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hbal1
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hB1_ne
      have h1 := hB1_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - hbal1 h1 h2; omega
    have ht1 := tie3_of_unique_two hB1_ne hC1_ne hB1_ge2 hC1_ge2 rfl (by clear * - hbal1; omega) h2_1 her1_ge3
    have ht2 := edgeAt_of_noDivPair (w1 := w - 3) (v1 := v - 3)
      (by clear * - hv4 hvw_lt; omega) (by clear * - hv4; omega) (by clear * - hv4 hvw_lt; omega)
      hB2_ge2 hC2_ge2 rfl (by clear * - hbal_tot hbal1 hv4 hvw_lt; omega) hP2_le hsub2 hsafe2
    exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hv4 hvw_lt; omega) (by clear * - hv4; omega)
      hcard1 hcard2 hB_sum (by clear * - hbal1; omega) hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hv4 hvw_lt; omega) (by clear * - hv4; omega) ht1 ht2
  · by_cases hΔwv : (C1.sum : ℤ) - (B1.sum : ℤ) = (w : ℤ) - (v : ℤ)
    · have hvw_lt : v < w := by
        rcases eq_or_lt_of_le hvw with rfl | hlt
        · exfalso; exact hΔ0 (by clear * - hΔwv; omega)
        · exact hlt
      have hbal2 : B2.sum = C2.sum := by clear * - hbal_tot hΔwv; omega
      have hB2_ne : B2 ≠ 0 := by
        intro h0; rw [h0, Multiset.sum_zero] at hbal2
        have hC0 : C2 = 0 := by
          by_contra hne; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
          have h1 := hC2_ge2 y hy; have h2 := Multiset.le_sum_of_mem hy; clear * - hbal2 h1 h2; omega
        rw [h0, hC0] at hcard2; simp at hcard2; clear * - hcard2 hp4 hpq; omega
      have hC2_ne : C2 ≠ 0 := by
        intro h0; rw [h0, Multiset.sum_zero] at hbal2
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hB2_ne
        have h1 := hB2_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - hbal2 h1 h2; omega
      by_cases hsmall : ∃ t ∈ B2 + C2, t ≤ v - 2
      · rcases hsmall with ⟨t, ht_mem, ht_le⟩
        have ht1 : 1 ≤ t := by
          rcases Multiset.mem_add.mp ht_mem with h | h
          · have := hB2_ge2 t h; clear * - this; omega
          · have := hC2_ge2 t h; clear * - this; omega
        have hmt2 : HasMultiTree B2.sum B2 C2 :=
          hasMultiTree_of_noDivPair hB2_ne hC2_ne hB2_ge2 hC2_ge2 rfl hbal2.symm hP2_le hsub2 hsafe2
        have hd2_pos : 1 ≤ B2.sum := by
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hB2_ne
          have h1 := hB2_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - h1 h2; omega
        have ht2 : HasMultiTreeEdgeAt (t + 1 + B2.sum) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) := by
          have hcast : B2.sum + t + 1 = t + 1 + B2.sum := by clear * -; omega
          rcases Multiset.mem_add.mp ht_mem with htb | htc
          · exact edgeAt_cast hcast (multiTree_edge_tt_star_left ht1 hd2_pos htb hmt2)
          · exact edgeAt_cast hcast (multiTree_edge_tt_star_right ht1 hd2_pos htc hmt2)
        have ht1' := edgeAt_of_unique_two (w1 := w - (t + 1)) (v1 := v - (t + 1))
          (by clear * - ht_le hvw_lt hv4; omega) (by clear * - ht_le hv4; omega) (by clear * - ht_le hvw_lt hv4; omega)
          hB1_ge2 hC1_ge2 rfl (by clear * - hΔwv ht_le hvw_lt hv4; omega) h2_1 her1_ge3
        exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - ht_le hvw_lt hv4; omega) (by clear * - ht_le hv4; omega)
          hcard1 hcard2 hB_sum (by clear * - hΔwv ht_le hvw_lt hv4; omega) hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
          (by clear * - ht_le hvw_lt hv4; omega) (by clear * - ht_le hv4; omega)
          (by clear * - ht1; omega) (by clear * - ht1; omega) ht1' ht2
      · push Not at hsmall
        have hB2_ge : ∀ x ∈ B2, v - 1 ≤ x := fun x hx => by
          have := hsmall x (Multiset.mem_add.mpr (Or.inl hx)); clear * - this hv4; omega
        have hC2_ge : ∀ y ∈ C2, v - 1 ≤ y := fun y hy => by
          have := hsmall y (Multiset.mem_add.mpr (Or.inr hy)); clear * - this hv4; omega
        have hC2_le : ∀ y ∈ C2, y ≤ v := fun y hy =>
          hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
        by_cases hB2_c2 : 2 ≤ B2.card
        · have hC2_c2 : 2 ≤ C2.card := by
            by_contra hlt; push Not at hlt
            have h1 : C2.card = 1 := by have := Multiset.card_pos.mpr hC2_ne; clear * - this hlt; omega
            have hC2_s : C2.sum ≤ v := by have := multiset_sum_le_mul_card hC2_le; rw [h1, one_mul] at this; exact this
            have hB2_s : 2 * (v - 1) ≤ B2.sum := le_trans (Nat.mul_le_mul_right _ hB2_c2) (multiset_sum_ge_mul_card hB2_ge)
            clear * - hC2_s hB2_s hbal2 hv4; omega
          have hnot_const : ∀ c0, (∀ y ∈ C2, y = c0) → ∃ x ∈ B2, ¬ c0 ∣ x := fun c0 hconst => by
            obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hC2_ne
            exact not_all_dvd_of_noDivPair (by rw [← hconst y0 hy0]; exact hC2_ge2 y0 hy0) hC2_c2 hP2_le hsub2 hsafe2 hconst
          rcases multiTree_edge_tt_of_all_ge_sub1 hv4 hB2_c2 hC2_ne hB2_ge hC2_ge hC2_le hbal2 hnot_const with
            ⟨t, ht1, ht_le, ht2_raw⟩
          have ht2 : HasMultiTreeEdgeAt (t + 1 + B2.sum) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) :=
            edgeAt_cast (by clear * -; omega) ht2_raw
          have ht1' := edgeAt_of_unique_two (w1 := w - (t + 1)) (v1 := v - (t + 1))
            (by clear * - ht_le hvw_lt hv4; omega) (by clear * - ht_le hv4; omega) (by clear * - ht_le hvw_lt hv4; omega)
            hB1_ge2 hC1_ge2 rfl (by clear * - hΔwv ht_le hvw_lt hv4; omega) h2_1 her1_ge3
          exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - ht_le hvw_lt hv4; omega) (by clear * - ht_le hv4; omega)
            hcard1 hcard2 hB_sum (by clear * - hΔwv ht_le hvw_lt hv4; omega) hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
            (by clear * - ht_le hvw_lt hv4; omega) (by clear * - ht_le hv4; omega)
            (by clear * - ht1; omega) (by clear * - ht1; omega) ht1' ht2
        · have hB2_c1 : B2.card = 1 := by have := Multiset.card_pos.mpr hB2_ne; clear * - this hB2_c2; omega
          rcases Multiset.card_eq_one.mp hB2_c1 with ⟨b0, rfl⟩
          exact m1_s5_tie_wv_b2_singleton hd_eq hp4 hpq hB_sum hC_sum hB_card hB_ge2 hC_ge2 hB_le hC_le
            hv4 hvw_lt hB_eq hC_eq hcard1 (by simpa using hcard2) (by simpa using hbal2)
            h2_1 hc2_le1 hC2_ge hP2_le hsub2 hsafe2 hM2_le hM2_ge3
    · rcases choose_w1_v1_ne (wg := w) (vg := v) (Δ := (C1.sum : ℤ) - (B1.sum : ℤ))
          (by clear * - hw5; omega) (by clear * - hv4; omega) hΔ_lo hΔ_hi hΔ0 hΔwv with
          ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
      have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
      have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hbal_tot hw_eq hv_eq hbal1; omega
      have ht1 := edgeAt_of_unique_two hw1 hv1 hne1 hB1_ge2 hC1_ge2 rfl hbal1.symm h2_1 her1_ge3
      have ht2 := edgeAt_of_noDivPair hw2 hv2 hne2 hB2_ge2 hC2_ge2 rfl hbal2.symm hP2_le hsub2 hsafe2
      exact glue_2edge_driver hd_eq hB_eq hC_eq hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
        hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

/-- Closed-form `C_4([3, 3], [4, 2])` + `C_4([4, 3], [4, 3])` handler for Section 5 1-res
    `v = 4, c1r = {2}, b1r = 0, Lb[0] = w, L(k0) = w - 1` jump corner. ZERO exceptions! -/

private lemma h3_s5_v4_drop_c1 {d p q s w k0 : ℕ}
    {B C b2r c2r M2_sub : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ 4)
    (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (_hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = 4 ::ₘ (2 ::ₘ (c2r + (Lc : Multiset ℕ))))
    (hM2_eq : M2_sub = (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ))
    (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z) (hsafe2 : NoDivPairIn M2_sub (b2r + c2r))
    (hk0_lo : (p - 2) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 2))
    (hLb0 : Lb[0]'(by have := lt_of_lt_of_le hk0_lt (min_le_left _ _); omega) = w)
    (hLk0 : (2 : ℤ) + (minSum Lc (p - 2 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 2 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_le : ∀ y ∈ Lc, y ≤ 4 := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
  have hLb_all_w : ∀ x ∈ Lb, x = w := fun x hx => by
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
    have h2 := hLb_le _ (List.getElem_mem hi); clear * - h1 h2 hLb0; omega
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length w := by
    have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := w) (fun x hx => hLb_all_w x (Multiset.mem_coe.mp hx))
    simpa [Multiset.coe_card] using this
  have hmaxLb : maxSum Lb k0 = k0 * w := by
    have h1 : ∀ x ∈ Lb.drop (Lb.length - k0), x = w := fun x hx => hLb_all_w x (List.mem_of_mem_drop hx)
    have h2 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k0)) (a := w) (fun x hx => (h1 x hx).ge)
    have h3 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k0)) (a := w) (fun x hx => (h1 x hx).le)
    rw [List.length_drop, show Lb.length - (Lb.length - k0) = k0 by clear * - hk0_b; omega] at h2 h3
    change (Lb.drop (Lb.length - k0)).sum = k0 * w; clear * - h2 h3; omega
  have hLc_sp := list_split_take_drop Lc jc hjc_le
  set C_tk : Multiset ℕ := ((Lc.take jc : List ℕ) : Multiset ℕ)
  set C_dp : Multiset ℕ := ((Lc.drop jc : List ℕ) : Multiset ℕ)
  have hC_tk_ne : C_tk ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; rw [hLc_sp.2.1, Multiset.card_zero] at this; clear * - this hjc_pos; omega
  have hLb_s3 : (Lb : Multiset ℕ) = w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0 - 1) w) := by
    rw [hLb_rep, ← Multiset.replicate_add]
    conv_lhs => rw [show Lb.length = (k0 + (Lb.length - k0 - 1)) + 1 by clear * - hk0_b; omega, Multiset.replicate_succ]
  set B1 : Multiset ℕ := Multiset.replicate k0 w
  set B2 : Multiset ℕ := b2r + Multiset.replicate (Lb.length - k0 - 1) w
  set C2 : Multiset ℕ := c2r + C_dp
  have hsub2 : B2 + C2 ≤ M2_sub := by
    rw [hM2_eq, hLb_s3, ← hLc_sp.1]
    dsimp only [B2, C2]
    have h1 : Multiset.replicate (Lb.length - k0 - 1) w ≤
        w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0 - 1) w) :=
      le_trans le_add_self (Multiset.le_cons_self _ _)
    calc b2r + Multiset.replicate (Lb.length - k0 - 1) w + (c2r + C_dp)
        = (b2r + c2r) + Multiset.replicate (Lb.length - k0 - 1) w + C_dp := by abel
      _ ≤ (b2r + c2r) + (w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0 - 1) w)) +
            (C_tk + C_dp) := add_le_add (add_le_add le_rfl h1) le_add_self
  have hminLc_eq : 3 + minSum Lc jc = (k0 + 1) * w := by
    rw [hmaxLb] at hLk0
    have h1 : (2 : ℤ) + (minSum Lc jc : ℤ) - ((k0 * w : ℕ) : ℤ) = (w : ℤ) - 1 := hLk0
    have h2 : (3 : ℤ) + (minSum Lc jc : ℤ) = ((k0 + 1 : ℕ) : ℤ) * (w : ℤ) := by push_cast at h1 ⊢; linarith only [h1]
    exact_mod_cast h2
  have hbal1 : (w - 3) + B1.sum = C_tk.sum := by
    have hB1s : B1.sum = k0 * w := by dsimp only [B1]; simp [Multiset.sum_replicate, smul_eq_mul]
    have h1 : (w - 3) + k0 * w + 3 = (k0 + 1) * w := by rw [Nat.succ_mul]; clear * - hw5; omega
    rw [hLc_sp.2.2]; clear * - hB1s h1 hminLc_eq; omega
  have hB_g33 : B = (3 + (w - 3)) ::ₘ (3 + (w - 3)) ::ₘ (B1 + B2) := by
    rw [show 3 + (w - 3) = w by clear * - hw5; omega, hB_eq, hLb_s3]
    dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
  have hC_g33 : C = 4 ::ₘ 2 ::ₘ (C_tk + C2) := by
    rw [hC_eq, ← hLc_sp.1]; dsimp only [C2]; simp only [← Multiset.singleton_add]; abel
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_g33]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_g33]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx))))
  have hCtk_ge2 : ∀ y ∈ C_tk, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_g33]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_g33]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
  have hbal2 : (w - 3) + B2.sum = C2.sum := by
    have h1 : B.sum = 2 * w + B1.sum + B2.sum := by
      have := congrArg Multiset.sum hB_g33; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this hw5; omega
    have h2 : C.sum = 6 + C_tk.sum + C2.sum := by
      have := congrArg Multiset.sum hC_g33; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
    clear * - hB_sum hC_sum h1 h2 hbal1 hw5; omega
  have hC2_ne : C2 ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hbal2; clear * - hbal2 hw5; omega
  have hT2 : HasMultiTree C2.sum ((w - 3) ::ₘ B2) C2 :=
    hasMultiTree_of_noDivPair_cons (by clear * - hw5; omega) hC2_ne hB2_ge2 hC2_ge2 hbal2 rfl
      (by dsimp only [B2, C2]; exact add_le_add le_self_add le_self_add) hsub2 hsafe2
  have htry_33 : HasMultiTree C_tk.sum ((w - 3) ::ₘ B1) C_tk →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro hT1
    have hc1 : 2 + (B1.card + C_tk.card) = p := by
      dsimp only [B1]; rw [Multiset.card_replicate, hLc_sp.2.1]; clear * - hk0_f hjc_def hp4; omega
    have hc2 : 2 + (B2.card + C2.card) = q := by
      have h1 : B.card = 2 + (B1.card + B2.card) := by
        have := congrArg Multiset.card hB_g33; simp only [Multiset.card_cons, Multiset.card_add] at this; clear * - this; omega
      have h2 : C.card = 2 + (C_tk.card + C2.card) := by
        have := congrArg Multiset.card hC_g33; simp only [Multiset.card_cons, Multiset.card_add] at this; clear * - this; omega
      clear * - hBC_pq h1 h2 hc1; omega
    have h1_le : B1.card + C_tk.card ≤ C_tk.sum := by
      have h1 := multiset_sum_ge_mul_card hB1_ge2; have h2 := multiset_sum_ge_mul_card hCtk_ge2
      clear * - h1 h2 hbal1 hw5; omega
    have h2_le : B2.card + C2.card ≤ C2.sum := by
      have h1 := multiset_sum_ge_mul_card hB2_ge2; have h2 := multiset_sum_ge_mul_card hC2_ge2
      clear * - h1 h2 hbal2 hw5; omega
    have hd12 : 3 + 3 + C_tk.sum + C2.sum = d := by
      have h2 : C.sum = 6 + C_tk.sum + C2.sum := by
        have := congrArg Multiset.sum hC_g33; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
      clear * - hC_sum h2; omega
    exact glue_c4_two_y (by decide) (by decide) (by decide) (by decide) (by decide)
      hd_eq hd12 hB_g33 hC_g33 hc1 hc2 h1_le h2_le hT1 hT2
  by_cases hk0_0 : k0 = 0
  · have hB1_0 : B1 = 0 := by dsimp only [B1]; rw [hk0_0]; rfl
    have hT1 : HasMultiTree C_tk.sum ((w - 3) ::ₘ B1) C_tk := by
      rw [hB1_0] at hbal1 ⊢; simp only [Multiset.sum_zero, add_zero] at hbal1
      have hs := multiTree_symm (star_multiTree hC_tk_ne (fun y hy => by have := hCtk_ge2 y hy; clear * - this; omega))
      simpa [hbal1] using hs
    exact htry_33 hT1
  · have hk0_pos : 1 ≤ k0 := by clear * - hk0_0; omega
    by_cases hgcd1 : (((w - 3) ::ₘ B1) + C_tk).gcd = 1
    · have h1 := multiset_sum_ge_mul_card hB1_ge2; have h2 := multiset_sum_ge_mul_card hCtk_ge2
      exact htry_33 (universal_multiTree (((w - 3) ::ₘ B1).card + C_tk.card) rfl Multiset.cons_ne_zero hC_tk_ne
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - hw5; omega
          · have := hB1_ge2 x hx'; clear * - this; omega)
        (fun y hy => by have := hCtk_ge2 y hy; clear * - this; omega)
        (by rw [Multiset.sum_cons]; exact hbal1) rfl
        (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - h1 h2 hbal1 hw5; omega))
    · -- g = gcd(w - 3, w, C_tk) ≥ 2 divides both w and w - 3 ⇒ g = 3, 3 ∣ w (w ≥ 6), C_tk all 3s!
      set g := (((w - 3) ::ₘ B1) + C_tk).gcd with hg_def
      have hg_w : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
        (Multiset.mem_replicate.mpr ⟨hk0_0, rfl⟩))))
      have hg_wm3 : g ∣ w - 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hg_3 : g ∣ 3 := by
        have hsub : w - (w - 3) = 3 := by clear * - hw5; omega
        rw [← hsub]; exact Nat.dvd_sub hg_w hg_wm3
      have hg_eq3 : g = 3 := by
        have hle := Nat.le_of_dvd (by decide) hg_3
        have hpos : 0 < g := Nat.pos_of_dvd_of_pos hg_3 (by decide)
        have hne2 : g ≠ 2 := fun h => by rw [h] at hg_3; revert hg_3; decide
        clear * - hle hpos hne2 hgcd1; omega
      have h3_w : 3 ∣ w := hg_eq3 ▸ hg_w
      have hw6 : 6 ≤ w := by rcases h3_w with ⟨m, rfl⟩; clear * - hw5; omega
      have htk_all3 : ∀ y ∈ C_tk, y = 3 := fun y hy => by
        have h3y : 3 ∣ y := hg_eq3 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
        have hy4 : y ≤ 4 := hLc_le y (List.mem_of_mem_take (Multiset.mem_coe.mp hy))
        have hy3 : 3 ≤ y := hM2_ge3 y (by
          rw [hM2_eq, ← hLc_sp.1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hy))))
        rcases h3y with ⟨m, hm⟩; clear * - hy3 hy4 hm; omega
      have h3_in_tk : 3 ∈ C_tk := by
        obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hC_tk_ne; exact (htk_all3 y0 hy0) ▸ hy0
      have hC_tk_sum : 3 + (C_tk.erase 3).sum = minSum Lc jc := by
        have := congrArg Multiset.sum (Multiset.cons_erase h3_in_tk); rw [Multiset.sum_cons, hLc_sp.2.2] at this; exact this
      have h3_in_tk2 : 3 ∈ C_tk.erase 3 := by
        by_contra hnot
        have her0 : C_tk.erase 3 = 0 := by
          by_contra hne; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
          exact hnot ((htk_all3 y (Multiset.mem_of_mem_erase hy)) ▸ hy)
        rw [her0, Multiset.sum_zero, add_zero] at hC_tk_sum
        have h1 : 2 * 6 ≤ (k0 + 1) * w := Nat.mul_le_mul (by clear * - hk0_pos; omega) hw6
        clear * - hC_tk_sum hminLc_eq h1; omega
      -- C_4([4, 3], [4, 3]) with B1 = w^{k0}, C1' = 2 ::ₘ C_tk.erase 3, B2, C2!
      set C1' : Multiset ℕ := 2 ::ₘ C_tk.erase 3
      have hB_g43 : B = (4 + (w - 4)) ::ₘ (3 + (w - 3)) ::ₘ (B1 + B2) := by
        rw [show 4 + (w - 4) = w by clear * - hw6; omega, show 3 + (w - 3) = w by clear * - hw6; omega]
        rw [hB_eq, hLb_s3]; dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
      have hC_g43 : C = 4 ::ₘ 3 ::ₘ (C1' + C2) := by
        calc C = 4 ::ₘ 2 ::ₘ (c2r + ((3 ::ₘ C_tk.erase 3) + C_dp)) := by rw [hC_eq, ← hLc_sp.1, Multiset.cons_erase h3_in_tk]
          _ = 4 ::ₘ 3 ::ₘ (C1' + C2) := by dsimp only [C1', C2]; simp only [← Multiset.singleton_add]; abel
      have hbal1' : (w - 4) + B1.sum = C1'.sum := by
        have hCtk_s : C_tk.sum = minSum Lc jc := hLc_sp.2.2
        dsimp only [C1']; rw [Multiset.sum_cons]; clear * - hbal1 hCtk_s hC_tk_sum hw6; omega
      have hc1' : 2 + (B1.card + C1'.card) = p := by
        have hce : (C_tk.erase 3).card + 1 = jc := by
          have := congrArg Multiset.card (Multiset.cons_erase h3_in_tk); rw [Multiset.card_cons, hLc_sp.2.1] at this; exact this
        dsimp only [B1, C1']; rw [Multiset.card_replicate, Multiset.card_cons]; clear * - hce hk0_f hjc_def hp4; omega
      have hc2' : 2 + (B2.card + C2.card) = q := by
        have h1 : B.card = 2 + (B1.card + B2.card) := by
          have := congrArg Multiset.card hB_g43; simp only [Multiset.card_cons, Multiset.card_add] at this; clear * - this; omega
        have h2 : C.card = 2 + (C1'.card + C2.card) := by
          have := congrArg Multiset.card hC_g43; simp only [Multiset.card_cons, Multiset.card_add] at this; clear * - this; omega
        clear * - hBC_pq h1 h2 hc1'; omega
      have hC1'_ge2 : ∀ y ∈ C1', 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_g43]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
      have hT1' : HasMultiTree C1'.sum ((w - 4) ::ₘ B1) C1' := by
        have hgcd1' : (((w - 4) ::ₘ B1) + C1').gcd = 1 := by
          set g' := (((w - 4) ::ₘ B1) + C1').gcd
          have hd2 : g' ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
          have hd3 : g' ∣ 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h3_in_tk2)))
          exact Nat.eq_one_of_dvd_one ((show Nat.gcd 2 3 = 1 by decide) ▸ Nat.dvd_gcd hd2 hd3)
        have h1 := multiset_sum_ge_mul_card hB1_ge2; have h2 := multiset_sum_ge_mul_card hC1'_ge2
        exact universal_multiTree (((w - 4) ::ₘ B1).card + C1'.card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · clear * - hw6; omega
            · have := hB1_ge2 x hx'; clear * - this; omega)
          (fun y hy => by have := hC1'_ge2 y hy; clear * - this; omega)
          (by rw [Multiset.sum_cons]; exact hbal1') rfl
          (by rw [hgcd1', one_mul, Multiset.card_cons]; clear * - h1 h2 hbal1' hw6; omega)
      have h1_le : B1.card + C1'.card ≤ C1'.sum := by
        have h1 := multiset_sum_ge_mul_card hB1_ge2; have h2 := multiset_sum_ge_mul_card hC1'_ge2
        clear * - h1 h2 hbal1' hw6; omega
      have h2_le : B2.card + C2.card ≤ C2.sum := by
        have h1 := multiset_sum_ge_mul_card hB2_ge2; have h2 := multiset_sum_ge_mul_card hC2_ge2
        clear * - h1 h2 hbal2 hw6; omega
      have hd12 : 4 + 3 + C1'.sum + C2.sum = d := by
        have h2 : C.sum = 7 + C1'.sum + C2.sum := by
          have := congrArg Multiset.sum hC_g43; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
        clear * - hC_sum h2; omega
      exact glue_c4_two_y (by decide) (by decide) (by decide) (by decide) (by decide)
        hd_eq hd12 hB_g43 hC_g43 hc1' hc2' h1_le h2_le hT1' hT2

private lemma m1_s5_drop2_b1 {d p q s w v : ℕ}
    {B C b2r c2r : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (2 ::ₘ (b2r + (Lb : Multiset ℕ))))
    (hC_eq : C = v ::ₘ (c2r + (Lc : Multiset ℕ)))
    (hBC_pq : B.card + C.card = p + q)
    (hM2_ge3 : ∀ z ∈ (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ), 3 ≤ z)
    {k0 : ℕ} (hk0_lo : (p - 2) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 2))
    (hLk0 : (w : ℤ) - 1 ≤ (-2 : ℤ) + (minSum Lc (p - 2 - k0) : ℤ) - (maxSum Lb k0 : ℤ))
    (hUk1 : (-2 : ℤ) + (maxSum Lc (p - 2 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 2 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_b; omega
  have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
  have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos := head_golden_crossing hLb_sort hk0_b
  have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
    have h := head_golden_crossing hLc_sort (k := jc - 1) (by clear * - hjc_pos hjc_le; omega)
    rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
  have hLb0_le : Lb[0]'hLb_pos ≤ w := hLb_le _ (List.getElem_mem hLb_pos)
  have hLc0_le : Lc[0]'hLc_pos ≤ v := hLc_le _ (List.getElem_mem hLc_pos)
  have hUk1' : (-2 : ℤ) + (maxSum Lc (jc - 1) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ) := by
    rwa [show p - 2 - (k0 + 1) = jc - 1 by clear * - hk0_f hjc_def; omega] at hUk1
  have hLb_sp := list_split_take_drop Lb (k0 + 1) (by clear * - hk0_b; omega)
  set r_c : ℕ := Lc.length - (jc - 1) with hrc_def
  have hrc_pos : 1 ≤ r_c := by clear * - hjc_pos hjc_le hrc_def; omega
  have hLc_sp := list_split_take_drop Lc r_c (by clear * - hjc_le hrc_def; omega)
  have htk_cons : Lc.take r_c = (Lc[0]'hLc_pos) :: (Lc.take r_c).tail := by
    cases h : Lc.take r_c with
    | nil =>
      have := congrArg List.length h; rw [List.length_take, List.length_nil, Nat.min_eq_left (by clear * - hjc_le hrc_def; omega)] at this
      clear * - this hrc_pos; omega
    | cons a l =>
      have ha : a = Lc[0]'hLc_pos := by
        have h0 : (Lc.take r_c)[0]'(by rw [h]; simp) = Lc[0]'hLc_pos := List.getElem_take
        rw [← h0]; simp [h]
      simp [ha]
  set B1 : Multiset ℕ := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ)
  set B2 : Multiset ℕ := 2 ::ₘ b2r + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)
  set C1 : Multiset ℕ := (Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)
  set C2 : Multiset ℕ := c2r + (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)
  have hB_eq' : B = w ::ₘ (B1 + B2) := by
    rw [hB_eq, ← hLb_sp.1]; dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
  have hC_eq' : C = v ::ₘ (C1 + C2) := by
    have hLc_split : (Lc : Multiset ℕ) = (Lc[0]'hLc_pos) ::ₘ (((Lc.take r_c).tail : List ℕ) : Multiset ℕ) +
        ((Lc.drop r_c : List ℕ) : Multiset ℕ) := by rw [← hLc_sp.1, htk_cons]; rfl
    rw [hC_eq, hLc_split]; dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
  have hcard1 : B1.card + C1.card + 1 = p := by
    dsimp only [B1, C1]
    rw [Multiset.card_cons, hLb_sp.2.1, Multiset.coe_card, List.length_drop]
    clear * - hrc_def hjc_pos hjc_le hk0_f hjc_def hp4; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hcard1; omega
  have hB1_sum : B1.sum = minSum Lb (k0 + 1) := hLb_sp.2.2
  have hC1_sum : C1.sum = Lc[0]'hLc_pos + maxSum Lc (jc - 1) := by
    dsimp only [C1]; rw [Multiset.sum_cons, Multiset.sum_coe]; rfl
  set Δ' : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ)
  have hΔ'_lo : 1 ≤ Δ' := by dsimp only [Δ']; clear * - hB1_sum hC1_sum hLk0 hgc_b hgc_c hLb0_le; omega
  have hΔ'_hi : Δ' ≤ 3 := by dsimp only [Δ']; clear * - hB1_sum hC1_sum hUk1' hLc0_le; omega
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : w + (B1.sum + B2.sum) = v + (C1.sum + C2.sum) := by
    have h1 : w + (B1.sum + B2.sum) = d := by simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : v + (C1.sum + C2.sum) = d := by simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have h2_B2C2 : 2 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
  have her_ge3 : ∀ z ∈ (B2 + C2).erase 2, 3 ≤ z := by
    intro z hz
    have hle : (B2 + C2).erase 2 ≤ (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := by
      have her_eq : (B2 + C2).erase 2 = (b2r + c2r) + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ) +
          (((Lc.take r_c).tail : List ℕ) : Multiset ℕ) := by
        have h1 : B2 + C2 = 2 ::ₘ ((b2r + c2r) + ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ) +
            (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)) := by
          dsimp only [B2, C2]; simp only [← Multiset.singleton_add]; abel
        rw [h1, Multiset.erase_cons_head]
      rw [her_eq]
      have hLb_sub : ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by rw [← hLb_sp.1]; exact le_add_self
      have hLc_sub : (((Lc.take r_c).tail : List ℕ) : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by
        rw [← hLc_sp.1, htk_cons]; exact le_trans (Multiset.le_cons_self _ _) le_self_add
      exact add_le_add (add_le_add le_rfl hLb_sub) hLc_sub
    exact hM2_ge3 z (Multiset.mem_of_le hle hz)
  have hB1C1_ge3 : ∀ z ∈ B1 + C1, 3 ≤ z := by
    intro z hz
    have hle : B1 + C1 ≤ (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := by
      have hLb_sub : B1 ≤ (Lb : Multiset ℕ) := by rw [← hLb_sp.1]; exact le_self_add
      have hLc_sub : C1 ≤ (Lc : Multiset ℕ) := by
        rw [← hLc_sp.1, htk_cons]; dsimp only [C1]
        have : (((Lc.take r_c).tail : List ℕ) : Multiset ℕ) + ((Lc.drop r_c : List ℕ) : Multiset ℕ) ≥
            ((Lc.drop r_c : List ℕ) : Multiset ℕ) := le_add_self
        calc (Lc[0]'hLc_pos) ::ₘ ((Lc.drop r_c : List ℕ) : Multiset ℕ)
            ≤ (Lc[0]'hLc_pos) ::ₘ ((((Lc.take r_c).tail : List ℕ) : Multiset ℕ) + ((Lc.drop r_c : List ℕ) : Multiset ℕ)) :=
              Multiset.cons_le_cons _ le_add_self
          _ = (((Lc[0]'hLc_pos) :: (Lc.take r_c).tail : List ℕ) : Multiset ℕ) + ((Lc.drop r_c : List ℕ) : Multiset ℕ) := by
              change (Lc[0]'hLc_pos) ::ₘ ((((Lc.take r_c).tail : List ℕ) : Multiset ℕ) + ((Lc.drop r_c : List ℕ) : Multiset ℕ)) =
                ((Lc[0]'hLc_pos) ::ₘ (((Lc.take r_c).tail : List ℕ) : Multiset ℕ)) + ((Lc.drop r_c : List ℕ) : Multiset ℕ)
              rw [Multiset.cons_add]
      calc B1 + C1 ≤ (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := add_le_add hLb_sub hLc_sub
        _ ≤ (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := by
            rw [add_assoc]; exact le_add_self
    exact hM2_ge3 z (Multiset.mem_of_le hle hz)
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hfinish : ∀ w1 w2 v1 v2 : ℕ,
      1 ≤ w1 → 1 ≤ w2 → 1 ≤ v1 → 1 ≤ v2 → w1 + w2 = w → v1 + v2 = v → (w1 : ℤ) - (v1 : ℤ) = Δ' →
      ((w2 ≠ v2) ∨ (w2 = 3 ∧ v2 = 3)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro w1 w2 v1 v2 hw1 hw2 hv1 hv2 hw_eq hv_eq hdiff h2ok
    have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
    have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
    have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2 := by
      rcases h2ok with hne2 | ⟨rfl, rfl⟩
      · exact edgeAt_of_unique_two hw2 hv2 hne2 hB2_ge2 hC2_ge2 rfl hbal2.symm h2_B2C2 her_ge3
      · have hB2_ne : B2 ≠ 0 := by dsimp only [B2]; rw [Multiset.cons_add]; exact Multiset.cons_ne_zero
        have hC2_ne : C2 ≠ 0 := by
          intro h0; rw [h0, Multiset.sum_zero] at hbal2
          have h1 := Multiset.le_sum_of_mem (show 2 ∈ B2 by dsimp only [B2]; rw [Multiset.cons_add]; exact Multiset.mem_cons_self _ _)
          clear * - hbal2 h1; omega
        exact tie3_of_unique_two hB2_ne hC2_ne hB2_ge2 hC2_ge2 rfl hbal2.symm h2_B2C2 her_ge3
    have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
      have hne1 : w1 ≠ v1 := by clear * - hdiff hΔ'_lo; omega
      by_cases h1 : Δ' = 1
      · exact edgeAt_of_diff_one_or_empty hw1 hv1 (by clear * - hdiff h1; omega) hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
      · by_cases h2 : Δ' = 2
        · have habs2 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 2 := by clear * - hdiff h2; omega
          by_cases hodd : ∃ u ∈ B1 + C1, Odd u
          · rcases hodd with ⟨u, hu_mem, hu_odd⟩
            exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
              (by rw [habs2]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hu_mem) (coprime_two_of_odd hu_odd)
          · push Not at hodd
            have hge4 : ∀ z ∈ B1 + C1, 4 ≤ z := fun z hz => by
              have h3 := hB1C1_ge3 z hz
              rcases Nat.not_odd_iff_even.mp (hodd z hz) with ⟨m, hm⟩; clear * - h3 hm; omega
            have hs := multiset_sum_ge_mul_card hge4
            rw [Multiset.card_add, Multiset.sum_add] at hs
            exact edgeAt_of_mem_r_ge_or_empty (r := 2) hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
              rfl hbal1.symm (by rw [habs2]; exact Multiset.mem_cons_self _ _) (by clear * - hs hdiff h2 hbal1; omega)
        · have h3 : Δ' = 3 := by clear * - hΔ'_lo hΔ'_hi h1 h2; omega
          have habs3 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 3 := by clear * - hdiff h3; omega
          by_cases hall3 : ∀ x ∈ B1 + C1, 3 ∣ x
          · have hLc0_eq_v : Lc[0]'hLc_pos = v := by dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hUk1' hLc0_le; omega
            have hLb0_ge : w - 2 ≤ Lb[0]'hLb_pos := by
              dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hLk0 hUk1' hgc_b hgc_c hLc0_eq_v; omega
            have hv_mem : v ∈ B1 + C1 := by rw [← hLc0_eq_v]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
            have hv6 : 6 ≤ v := by rcases hall3 v hv_mem with ⟨m, hm⟩; clear * - hv4 hm; omega
            have hge6 : ∀ z ∈ B1 + C1, 6 ≤ z := fun z hz => by
              have h3z := hall3 z hz
              rcases Multiset.mem_add.mp hz with hzb | hzc
              · rcases List.getElem_of_mem (List.mem_of_mem_take (Multiset.mem_coe.mp hzb)) with ⟨i, hi, rfl⟩
                have hge0 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
                rcases h3z with ⟨m, hm⟩; clear * - hLb0_ge hge0 hv6 hvw hm; omega
              · rcases Multiset.mem_cons.mp hzc with rfl | hzc'
                · clear * - hLc0_eq_v hv6; omega
                · rcases List.getElem_of_mem (List.mem_of_mem_drop (Multiset.mem_coe.mp hzc')) with ⟨i, hi, rfl⟩
                  have hge0 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
                  clear * - hge0 hLc0_eq_v hv6; omega
            have hs := multiset_sum_ge_mul_card hge6
            rw [Multiset.card_add, Multiset.sum_add] at hs
            exact edgeAt_of_mem_r_ge_or_empty (r := 3) hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
              rfl hbal1.symm (by rw [habs3]; exact Multiset.mem_cons_self _ _) (by clear * - hs hdiff h3 hbal1; omega)
          · push Not at hall3; rcases hall3 with ⟨x, hx_mem, h3nx⟩
            have hcop3 : Nat.gcd 3 x = 1 := by
              have hd := Nat.gcd_dvd_left 3 x; have hdx := Nat.gcd_dvd_right 3 x
              have hle : Nat.gcd 3 x ≤ 3 := Nat.le_of_dvd (by decide) hd
              have hpos : 0 < Nat.gcd 3 x := Nat.gcd_pos_of_pos_left x (by decide)
              have hne3 : Nat.gcd 3 x ≠ 3 := fun h => h3nx (h ▸ hdx)
              have hne2 : Nat.gcd 3 x ≠ 2 := fun h => by rw [h] at hd; revert hd; decide
              clear * - hle hpos hne3 hne2; omega
            exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
              (by rw [habs3]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hx_mem) hcop3
    exact glue_2edge_driver hd_eq hB_eq' hC_eq' hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
      hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2
  by_cases hΔwv : Δ' = (w : ℤ) - (v : ℤ)
  · exact hfinish (w - 3) 3 (v - 3) 3 (by clear * - hw5; omega) (by decide)
      (by clear * - hv4; omega) (by decide) (by clear * - hw5; omega) (by clear * - hv4; omega)
      (by clear * - hΔwv hv4 hvw; omega) (Or.inr ⟨rfl, rfl⟩)
  · rcases choose_w1_v1_ne (wg := w) (vg := v) (Δ := Δ') (by clear * - hw5; omega) (by clear * - hv4; omega)
        (by clear * - hΔ'_lo hv4; omega) (by clear * - hΔ'_hi hw5; omega)
        (by clear * - hΔ'_lo; omega) hΔwv with
        ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, _, hne2⟩
    exact hfinish w1 w2 v1 v2 hw1 hw2 hv1 hv2 hw_eq hv_eq hdiff (Or.inl hne2)

private lemma m1_s5_drop2_c1 {d p q s w v : ℕ}
    {B C b2r c2r M2_sub : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = v ::ₘ (2 ::ₘ (c2r + (Lc : Multiset ℕ))))
    (hBC_pq : B.card + C.card = p + q)
    (hM2_eq : M2_sub = (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ))
    (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z) (hsafe2 : NoDivPairIn M2_sub (b2r + c2r))
    {k0 : ℕ} (hk0_lo : (p - 2) - Lc.length ≤ k0) (hk0_lt : k0 < min Lb.length (p - 2))
    (hLk0 : (w : ℤ) - 1 ≤ (2 : ℤ) + (minSum Lc (p - 2 - k0) : ℤ) - (maxSum Lb k0 : ℤ))
    (hUk1 : (2 : ℤ) + (maxSum Lc (p - 2 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk0_b : k0 < Lb.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_f : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  set jc : ℕ := p - 2 - k0 with hjc_def
  have hjc_pos : 1 ≤ jc := by clear * - hk0_f hjc_def; omega
  have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_b; omega
  have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
  have hgc_b : minSum Lb (k0 + 1) ≤ maxSum Lb k0 + Lb[0]'hLb_pos := head_golden_crossing hLb_sort hk0_b
  have hgc_c : minSum Lc jc ≤ maxSum Lc (jc - 1) + Lc[0]'hLc_pos := by
    have h := head_golden_crossing hLc_sort (k := jc - 1) (by clear * - hjc_pos hjc_le; omega)
    rwa [show jc - 1 + 1 = jc by clear * - hjc_pos; omega] at h
  have hLb0_le : Lb[0]'hLb_pos ≤ w := hLb_le _ (List.getElem_mem hLb_pos)
  have hLc0_le : Lc[0]'hLc_pos ≤ v := hLc_le _ (List.getElem_mem hLc_pos)
  have hUk1' : (2 : ℤ) + (maxSum Lc (jc - 1) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ) := by
    rwa [show p - 2 - (k0 + 1) = jc - 1 by clear * - hk0_f hjc_def; omega] at hUk1
  set r_b : ℕ := Lb.length - k0 with hrb_def
  have hrb_pos : 1 ≤ r_b := by clear * - hk0_b hrb_def; omega
  have hLb_sp := list_split_take_drop Lb r_b (by clear * - hk0_b hrb_def; omega)
  have hLc_sp := list_split_take_drop Lc jc hjc_le
  have htk_cons : Lb.take r_b = (Lb[0]'hLb_pos) :: (Lb.take r_b).tail := by
    cases h : Lb.take r_b with
    | nil =>
      have := congrArg List.length h; rw [List.length_take, List.length_nil, Nat.min_eq_left (by clear * - hk0_b hrb_def; omega)] at this
      clear * - this hrb_pos; omega
    | cons a l =>
      have ha : a = Lb[0]'hLb_pos := by
        have h0 : (Lb.take r_b)[0]'(by rw [h]; simp) = Lb[0]'hLb_pos := List.getElem_take
        rw [← h0]; simp [h]
      simp [ha]
  set B1 : Multiset ℕ := (Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)
  set B2 : Multiset ℕ := b2r + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ)
  set C1 : Multiset ℕ := ((Lc.take jc : List ℕ) : Multiset ℕ)
  set C2 : Multiset ℕ := 2 ::ₘ c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ)
  have hB_eq' : B = w ::ₘ (B1 + B2) := by
    have hLb_split : (Lb : Multiset ℕ) = (Lb[0]'hLb_pos) ::ₘ (((Lb.take r_b).tail : List ℕ) : Multiset ℕ) +
        ((Lb.drop r_b : List ℕ) : Multiset ℕ) := by rw [← hLb_sp.1, htk_cons]; rfl
    rw [hB_eq, hLb_split]; dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
  have hC_eq' : C = v ::ₘ (C1 + C2) := by
    rw [hC_eq, ← hLc_sp.1]; dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
  have hcard1 : B1.card + C1.card + 1 = p := by
    dsimp only [B1, C1]; rw [Multiset.card_cons, hLc_sp.2.1, Multiset.coe_card, List.length_drop]
    clear * - hrb_def hk0_b hk0_f hjc_def hp4; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
    clear * - hBC_pq h1 h2 hcard1; omega
  have hB1_sum : B1.sum = Lb[0]'hLb_pos + maxSum Lb k0 := by
    dsimp only [B1]; rw [Multiset.sum_cons, Multiset.sum_coe]; rfl
  have hC1_sum : C1.sum = minSum Lc jc := hLc_sp.2.2
  set Δ' : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ)
  have hΔ'_lo : -3 ≤ Δ' := by dsimp only [Δ']; clear * - hB1_sum hC1_sum hLk0 hLb0_le hjc_def; omega
  have hΔ'_hi : Δ' ≤ -1 := by dsimp only [Δ']; clear * - hB1_sum hC1_sum hUk1' hgc_b hgc_c hLc0_le; omega
  by_cases hv4_c : v = 4 ∧ Δ' = -3
  · rcases hv4_c with ⟨rfl, h3⟩
    have hLb0_eq : Lb[0]'hLb_pos = w := by dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hLk0 hLb0_le hjc_def; omega
    have hLk0_eq : (2 : ℤ) + (minSum Lc (p - 2 - k0) : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 := by
      dsimp only [Δ'] at h3; rw [hjc_def] at hC1_sum; clear * - h3 hB1_sum hC1_sum hLk0 hLb0_eq; omega
    exact h3_s5_v4_drop_c1 hd_eq hp4 hB_sum hC_sum hBC_pq hB_ge2 hC_ge2 hB_le hC_le
      hw5 hLb_sort hLc_sort hB_eq hC_eq hM2_eq hM2_ge3 hsafe2 hk0_lo hk0_lt hLb0_eq hLk0_eq
  · by_cases hv5_c : v = 5 ∧ Δ' = -3 ∧ ∀ x ∈ B1 + C1, 3 ∣ x
    · rcases hv5_c with ⟨rfl, h3, hall3⟩
      have hLb0_eq : Lb[0]'hLb_pos = w := by dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hLk0 hLb0_le hjc_def; omega
      have hLk0_eq : (2 : ℤ) + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 := by
        dsimp only [Δ'] at h3; rw [hjc_def] at hLk0; clear * - h3 hB1_sum hC1_sum hLk0 hLb0_eq; omega
      have hw_mem : w ∈ B1 + C1 := by rw [← hLb0_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
      have hw6 : 6 ≤ w := by rcases hall3 w hw_mem with ⟨m, hm⟩; clear * - hw5 hm; omega
      have hLb_all_w : ∀ x ∈ Lb, x = w := fun x hx => by
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
        have h2 := hLb_le _ (List.getElem_mem hi); clear * - h1 h2 hLb0_eq; omega
      have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length w := by
        have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := w) (fun x hx => hLb_all_w x (Multiset.mem_coe.mp hx))
        simpa [Multiset.coe_card] using this
      have hmaxLb : maxSum Lb k0 = k0 * w := by
        have h1 : ∀ x ∈ Lb.drop (Lb.length - k0), x = w := fun x hx => hLb_all_w x (List.mem_of_mem_drop hx)
        have h2 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k0)) (a := w) (fun x hx => (h1 x hx).ge)
        have h3' := list_sum_le_length_mul (L := Lb.drop (Lb.length - k0)) (a := w) (fun x hx => (h1 x hx).le)
        rw [List.length_drop, show Lb.length - (Lb.length - k0) = k0 by clear * - hk0_b; omega] at h2 h3'
        change (Lb.drop (Lb.length - k0)).sum = k0 * w; clear * - h2 h3'; omega
      set C_tk : Multiset ℕ := ((Lc.take jc : List ℕ) : Multiset ℕ)
      set C_dp : Multiset ℕ := ((Lc.drop jc : List ℕ) : Multiset ℕ)
      have hC_tk_ne : C_tk ≠ 0 := by
        intro h0; have := congrArg Multiset.card h0; rw [hLc_sp.2.1, Multiset.card_zero] at this; clear * - this hjc_pos; omega
      have htk_all3 : ∀ y ∈ C_tk, y = 3 := fun y hy => by
        have hy3 : 3 ∣ y := hall3 y (Multiset.mem_add.mpr (Or.inr hy))
        have hy2 : 2 ≤ y := hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (List.mem_of_mem_take (Multiset.mem_coe.mp hy)))))))
        have hy5 : y ≤ 5 := hLc_le y (List.mem_of_mem_take (Multiset.mem_coe.mp hy))
        rcases hy3 with ⟨m, hm⟩; clear * - hy2 hy5 hm; omega
      have h3_in_tk : 3 ∈ C_tk := by
        obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hC_tk_ne; exact (htk_all3 y0 hy0) ▸ hy0
      set B1' : Multiset ℕ := Multiset.replicate k0 w
      set B2' : Multiset ℕ := b2r + Multiset.replicate (Lb.length - k0 - 1) w
      set C1' : Multiset ℕ := 2 ::ₘ C_tk.erase 3
      set C2' : Multiset ℕ := c2r + C_dp
      have hLb_s3 : (Lb : Multiset ℕ) = w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0 - 1) w) := by
        rw [hLb_rep, ← Multiset.replicate_add]
        conv_lhs => rw [show Lb.length = (k0 + (Lb.length - k0 - 1)) + 1 by clear * - hk0_b; omega, Multiset.replicate_succ]
      have hB_g : B = (4 + (w - 4)) ::ₘ (4 + (w - 4)) ::ₘ (B1' + B2') := by
        rw [show 4 + (w - 4) = w by clear * - hw6; omega, hB_eq, hLb_s3]
        dsimp only [B1', B2']; simp only [← Multiset.singleton_add]; abel
      have hC_g : C = 5 ::ₘ 3 ::ₘ (C1' + C2') := by
        calc C = 5 ::ₘ 2 ::ₘ (c2r + ((3 ::ₘ C_tk.erase 3) + C_dp)) := by rw [hC_eq, ← hLc_sp.1, Multiset.cons_erase h3_in_tk]
          _ = 5 ::ₘ 3 ::ₘ (C1' + C2') := by dsimp only [C1', C2']; simp only [← Multiset.singleton_add]; abel
      have hC_tk_sum : 3 + (C_tk.erase 3).sum = minSum Lc jc := by
        have := congrArg Multiset.sum (Multiset.cons_erase h3_in_tk); rw [Multiset.sum_cons, hLc_sp.2.2] at this; exact this
      have hbal1' : (w - 4) + B1'.sum = C1'.sum := by
        have hB1s : B1'.sum = k0 * w := by dsimp only [B1']; simp [Multiset.sum_replicate, smul_eq_mul]
        have h1 : (w - 4) + k0 * w + 4 = (k0 + 1) * w := by rw [Nat.succ_mul]; clear * - hw6; omega
        rw [hmaxLb] at hLk0_eq; dsimp only [C1']; rw [Multiset.sum_cons]; clear * - hB1s hC_tk_sum hLk0_eq h1 hw6; omega
      have hbal2' : (w - 4) + B2'.sum = C2'.sum := by
        have h1 : B.sum = 2 * w + B1'.sum + B2'.sum := by
          have := congrArg Multiset.sum hB_g; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this hw6; omega
        have h2 : C.sum = 8 + C1'.sum + C2'.sum := by
          have := congrArg Multiset.sum hC_g; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
        clear * - hB_sum hC_sum h1 h2 hbal1' hw6; omega
      have hc1' : 2 + (B1'.card + C1'.card) = p := by
        have hce : (C_tk.erase 3).card + 1 = jc := by
          have := congrArg Multiset.card (Multiset.cons_erase h3_in_tk); rw [Multiset.card_cons, hLc_sp.2.1] at this; exact this
        dsimp only [B1', C1']; rw [Multiset.card_replicate, Multiset.card_cons]; clear * - hce hk0_f hjc_def hp4; omega
      have hc2' : 2 + (B2'.card + C2'.card) = q := by
        have h1 : B.card = 2 + (B1'.card + B2'.card) := by
          have := congrArg Multiset.card hB_g; simp only [Multiset.card_cons, Multiset.card_add] at this; clear * - this; omega
        have h2 : C.card = 2 + (C1'.card + C2'.card) := by
          have := congrArg Multiset.card hC_g; simp only [Multiset.card_cons, Multiset.card_add] at this; clear * - this; omega
        clear * - hBC_pq h1 h2 hc1'; omega
      have hB1'_ge2 : ∀ x ∈ B1', 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
      have hB2'_ge2 : ∀ x ∈ B2', 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx))))
      have hC1'_ge2 : ∀ y ∈ C1', 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
      have hC2'_ge2 : ∀ y ∈ C2', 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_g]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
      have hC2'_ne : C2' ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hbal2'; clear * - hbal2' hw6; omega
      have hT1' : HasMultiTree C1'.sum ((w - 4) ::ₘ B1') C1' := by
        by_cases her0 : C_tk.erase 3 = 0
        · have hC1'_s : C1'.sum = 2 := by dsimp only [C1']; rw [her0]; simp
          have hB1'_0 : B1' = 0 := by
            by_contra hne; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
            have h1 := hB1'_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - hbal1' hC1'_s h1 h2 hw6; omega
          rw [hB1'_0] at hbal1' ⊢; simp only [Multiset.sum_zero, add_zero] at hbal1'
          have hs : HasMultiTree C1'.sum {C1'.sum} C1' :=
            multiTree_symm (star_multiTree Multiset.cons_ne_zero (fun y hy => by have := hC1'_ge2 y hy; clear * - this; omega))
          rw [hbal1']; exact hs
        · obtain ⟨y3, hy3⟩ := Multiset.exists_mem_of_ne_zero her0
          have h3_in : 3 ∈ C_tk.erase 3 := (htk_all3 y3 (Multiset.mem_of_mem_erase hy3)) ▸ hy3
          have hgcd1' : (((w - 4) ::ₘ B1') + C1').gcd = 1 := by
            set g' := (((w - 4) ::ₘ B1') + C1').gcd
            have hd2 : g' ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
            have hd3 : g' ∣ 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h3_in)))
            exact Nat.eq_one_of_dvd_one ((show Nat.gcd 2 3 = 1 by decide) ▸ Nat.dvd_gcd hd2 hd3)
          have h1 := multiset_sum_ge_mul_card hB1'_ge2; have h2 := multiset_sum_ge_mul_card hC1'_ge2
          exact universal_multiTree (((w - 4) ::ₘ B1').card + C1'.card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
            (fun x hx => by
              rcases Multiset.mem_cons.mp hx with rfl | hx'
              · clear * - hw6; omega
              · have := hB1'_ge2 x hx'; clear * - this; omega)
            (fun y hy => by have := hC1'_ge2 y hy; clear * - this; omega)
            (by rw [Multiset.sum_cons]; exact hbal1') rfl
            (by rw [hgcd1', one_mul, Multiset.card_cons]; clear * - h1 h2 hbal1' hw6; omega)
      have hsub2' : B2' + C2' ≤ M2_sub := by
        rw [hM2_eq, hLb_s3, ← hLc_sp.1]
        dsimp only [B2', C2']
        have h1 : Multiset.replicate (Lb.length - k0 - 1) w ≤
            w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0 - 1) w) :=
          le_trans le_add_self (Multiset.le_cons_self _ _)
        calc b2r + Multiset.replicate (Lb.length - k0 - 1) w + (c2r + C_dp)
            = (b2r + c2r) + Multiset.replicate (Lb.length - k0 - 1) w + C_dp := by abel
          _ ≤ (b2r + c2r) + (w ::ₘ (Multiset.replicate k0 w + Multiset.replicate (Lb.length - k0 - 1) w)) +
                (C_tk + C_dp) := add_le_add (add_le_add le_rfl h1) le_add_self
      have hT2' : HasMultiTree C2'.sum ((w - 4) ::ₘ B2') C2' :=
        hasMultiTree_of_noDivPair_cons (by clear * - hw6; omega) hC2'_ne hB2'_ge2 hC2'_ge2 hbal2' rfl
          (by dsimp only [B2', C2']; exact add_le_add le_self_add le_self_add) hsub2' hsafe2
      have h1_le : B1'.card + C1'.card ≤ C1'.sum := by
        have h1 := multiset_sum_ge_mul_card hB1'_ge2; have h2 := multiset_sum_ge_mul_card hC1'_ge2
        clear * - h1 h2 hbal1' hw6; omega
      have h2_le : B2'.card + C2'.card ≤ C2'.sum := by
        have h1 := multiset_sum_ge_mul_card hB2'_ge2; have h2 := multiset_sum_ge_mul_card hC2'_ge2
        clear * - h1 h2 hbal2' hw6; omega
      have hd12 : 4 + 4 + C1'.sum + C2'.sum = d := by
        have h2 : C.sum = 8 + C1'.sum + C2'.sum := by
          have := congrArg Multiset.sum hC_g; simp only [Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
        clear * - hC_sum h2; omega
      exact glue_c4_two_y (by decide) (by decide) (by decide) (by decide) (by decide)
        hd_eq hd12 hB_g hC_g hc1' hc2' h1_le h2_le hT1' hT2'
    · have hlo_valid : 2 - (v : ℤ) ≤ Δ' := by clear * - hv4 hΔ'_lo hv4_c; omega
      have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
      have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
      have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
      have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
      have hsum_rel : w + (B1.sum + B2.sum) = v + (C1.sum + C2.sum) := by
        have h1 : w + (B1.sum + B2.sum) = d := by simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
        have h2 : v + (C1.sum + C2.sum) = d := by simpa [hC_eq', Multiset.sum_cons, Multiset.sum_add] using hC_sum
        clear * - h1 h2; omega
      have h2_B2C2 : 2 ∈ B2 + C2 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have her_ge3 : ∀ z ∈ (B2 + C2).erase 2, 3 ≤ z := by
        intro z hz
        have hle : (B2 + C2).erase 2 ≤ M2_sub := by
          rw [hM2_eq]
          have her_eq : (B2 + C2).erase 2 = (b2r + c2r) + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ) +
              ((Lc.drop jc : List ℕ) : Multiset ℕ) := by
            have h1 : B2 + C2 = 2 ::ₘ ((b2r + c2r) + (((Lb.take r_b).tail : List ℕ) : Multiset ℕ) +
                ((Lc.drop jc : List ℕ) : Multiset ℕ)) := by
              dsimp only [B2, C2]; simp only [← Multiset.singleton_add]; abel
            rw [h1, Multiset.erase_cons_head]
          rw [her_eq]
          have hLb_sub : (((Lb.take r_b).tail : List ℕ) : Multiset ℕ) ≤ (Lb : Multiset ℕ) := by
            rw [← hLb_sp.1, htk_cons]; exact le_trans (Multiset.le_cons_self _ _) le_self_add
          have hLc_sub : ((Lc.drop jc : List ℕ) : Multiset ℕ) ≤ (Lc : Multiset ℕ) := by rw [← hLc_sp.1]; exact le_add_self
          exact add_le_add (add_le_add le_rfl hLb_sub) hLc_sub
        exact hM2_ge3 z (Multiset.mem_of_le hle hz)
      have hB1C1_ge3 : ∀ z ∈ B1 + C1, 3 ≤ z := by
        intro z hz
        have hle : B1 + C1 ≤ M2_sub := by
          rw [hM2_eq]
          have hLb_sub : B1 ≤ (Lb : Multiset ℕ) := by
            rw [← hLb_sp.1, htk_cons]; dsimp only [B1]
            calc (Lb[0]'hLb_pos) ::ₘ ((Lb.drop r_b : List ℕ) : Multiset ℕ)
                ≤ (Lb[0]'hLb_pos) ::ₘ ((((Lb.take r_b).tail : List ℕ) : Multiset ℕ) + ((Lb.drop r_b : List ℕ) : Multiset ℕ)) :=
                  Multiset.cons_le_cons _ le_add_self
              _ = (((Lb[0]'hLb_pos) :: (Lb.take r_b).tail : List ℕ) : Multiset ℕ) + ((Lb.drop r_b : List ℕ) : Multiset ℕ) := by
                  change (Lb[0]'hLb_pos) ::ₘ ((((Lb.take r_b).tail : List ℕ) : Multiset ℕ) + ((Lb.drop r_b : List ℕ) : Multiset ℕ)) =
                    ((Lb[0]'hLb_pos) ::ₘ (((Lb.take r_b).tail : List ℕ) : Multiset ℕ)) + ((Lb.drop r_b : List ℕ) : Multiset ℕ)
                  rw [Multiset.cons_add]
          have hLc_sub : C1 ≤ (Lc : Multiset ℕ) := by rw [← hLc_sp.1]; exact le_self_add
          calc B1 + C1 ≤ (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := add_le_add hLb_sub hLc_sub
            _ ≤ (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := by rw [add_assoc]; exact le_add_self
        exact hM2_ge3 z (Multiset.mem_of_le hle hz)
      have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
      rcases choose_w1_v1_ne (wg := w) (vg := v) (Δ := Δ')
          (by clear * - hw5; omega) (by clear * - hv4; omega) hlo_valid (by clear * - hw5 hΔ'_hi; omega)
          (by clear * - hΔ'_hi; omega) (by clear * - hvw hΔ'_hi; omega) with
          ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
      have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hdiff; omega
      have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hsum_rel hw_eq hv_eq hbal1; omega
      have ht2 := edgeAt_of_unique_two hw2 hv2 hne2 hB2_ge2 hC2_ge2 rfl hbal2.symm h2_B2C2 her_ge3
      have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
        by_cases h1 : Δ' = -1
        · exact edgeAt_of_diff_one_or_empty hw1 hv1 (by clear * - hdiff h1; omega) hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
        · by_cases h2 : Δ' = -2
          · have habs2 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 2 := by clear * - hdiff h2; omega
            by_cases hodd : ∃ u ∈ B1 + C1, Odd u
            · rcases hodd with ⟨u, hu_mem, hu_odd⟩
              exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
                (by rw [habs2]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hu_mem) (coprime_two_of_odd hu_odd)
            · push Not at hodd
              have hge4 : ∀ z ∈ B1 + C1, 4 ≤ z := fun z hz => by
                have h3 := hB1C1_ge3 z hz
                rcases Nat.not_odd_iff_even.mp (hodd z hz) with ⟨m, hm⟩; clear * - h3 hm; omega
              have hs := multiset_sum_ge_mul_card hge4
              rw [Multiset.card_add, Multiset.sum_add] at hs
              exact edgeAt_of_mem_r_ge_or_empty (r := 2) hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
                rfl hbal1.symm (by rw [habs2]; exact Multiset.mem_cons_self _ _) (by clear * - hs hdiff h2 hbal1; omega)
          · have h3 : Δ' = -3 := by clear * - hΔ'_lo hΔ'_hi h1 h2; omega
            have habs3 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 3 := by clear * - hdiff h3; omega
            have hLb0_eq : Lb[0]'hLb_pos = w := by dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hLk0 hLb0_le hjc_def; omega
            have hLk0_eq : (2 : ℤ) + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) = (w : ℤ) - 1 := by
              dsimp only [Δ'] at h3; rw [hjc_def] at hLk0; clear * - h3 hB1_sum hC1_sum hLk0 hLb0_eq; omega
            have hLc0_ge : v - 2 ≤ Lc[0]'hLc_pos := by
              dsimp only [Δ'] at h3; clear * - h3 hB1_sum hC1_sum hLk0_eq hUk1' hgc_b hgc_c hLb0_eq; omega
            by_cases hall3 : ∀ x ∈ B1 + C1, 3 ∣ x
            · have hv_ne4 : v ≠ 4 := fun h => hv4_c ⟨h, h3⟩
              have hv_ne5 : v ≠ 5 := fun h => hv5_c ⟨h, h3, hall3⟩
              have hv6 : 6 ≤ v := by clear * - hv4 hv_ne4 hv_ne5; omega
              have hge6 : ∀ z ∈ B1 + C1, 6 ≤ z := fun z hz => by
                have h3z := hall3 z hz
                rcases Multiset.mem_add.mp hz with hzb | hzc
                · rcases Multiset.mem_cons.mp hzb with rfl | hzb'
                  · clear * - hLb0_eq hv6 hvw; omega
                  · rcases List.getElem_of_mem (List.mem_of_mem_drop (Multiset.mem_coe.mp hzb')) with ⟨i, hi, rfl⟩
                    have hge0 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
                    clear * - hge0 hLb0_eq hv6 hvw; omega
                · rcases List.getElem_of_mem (List.mem_of_mem_take (Multiset.mem_coe.mp hzc)) with ⟨i, hi, rfl⟩
                  have hge0 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
                  rcases h3z with ⟨m, hm⟩; clear * - hLc0_ge hge0 hv6 hm; omega
              have hs := multiset_sum_ge_mul_card hge6
              rw [Multiset.card_add, Multiset.sum_add] at hs
              exact edgeAt_of_mem_r_ge_or_empty (r := 3) hw1 hv1 hne1 (by decide) hB1_ge2 hC1_ge2 hc1_pos
                rfl hbal1.symm (by rw [habs3]; exact Multiset.mem_cons_self _ _) (by clear * - hs hdiff h3 hbal1; omega)
            · push Not at hall3; rcases hall3 with ⟨x, hx_mem, h3nx⟩
              have hcop3 : Nat.gcd 3 x = 1 := by
                have hd := Nat.gcd_dvd_left 3 x; have hdx := Nat.gcd_dvd_right 3 x
                have hle : Nat.gcd 3 x ≤ 3 := Nat.le_of_dvd (by decide) hd
                have hpos : 0 < Nat.gcd 3 x := Nat.gcd_pos_of_pos_left x (by decide)
                have hne3 : Nat.gcd 3 x ≠ 3 := fun h => h3nx (h ▸ hdx)
                have hne2 : Nat.gcd 3 x ≠ 2 := fun h => by rw [h] at hd; revert hd; decide
                clear * - hle hpos hne3 hne2; omega
              exact edgeAt_of_coprime_or_empty hw1 hv1 hne1 hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
                (by rw [habs3]; exact Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hx_mem) hcop3
      exact glue_2edge_driver hd_eq hB_eq' hC_eq' hw_eq hv_eq hcard1 hcard2 hB_sum hbal1
        hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2

/-- Complete parity-based tie-0 resolver for Section 5 1-res (`5 ≤ v = w`, `B1.sum = C1.sum`,
    `2 ∈ B1`, `NoDivPairIn M2_sub P2` in `B2 + C2`, `2 ≤ (M.filter Odd).card`). ZERO exceptions! -/

private lemma veqw_tie0_s5_aux {d p q s w : ℕ} {B C B1 B2 C1 C2 M2_sub P2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ w)
    (hw5 : 5 ≤ w)
    (hB_eq : B = w ::ₘ (B1 + B2)) (hC_eq : C = w ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hbal1 : B1.sum = C1.sum) (h2_B1 : 2 ∈ B1)
    (hodd_all : 2 ≤ ((B1 + C1 + (B2 + C2)).filter Odd).card)
    (hP2_le : P2 ≤ B2 + C2) (hsub2 : B2 + C2 ≤ M2_sub) (hsafe2 : NoDivPairIn M2_sub P2)
    (hM2_le : (B1 + C1).erase 2 + (B2 + C2) ≤ M2_sub) (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbal2 : B2.sum = C2.sum := by
    have h1 : w + (B1.sum + B2.sum) = d := by simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : w + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2 hbal1; omega
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hB2_ne : B2 ≠ 0 := by
    intro h0; rw [h0, Multiset.sum_zero] at hbal2
    have hC0 : C2 = 0 := by
      by_contra hne; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := hC2_ge2 y hy; have h2 := Multiset.le_sum_of_mem hy; clear * - hbal2 h1 h2; omega
    rw [h0, hC0] at hcard2; simp at hcard2; clear * - hcard2 hp4 hpq; omega
  have hC2_ne : C2 ≠ 0 := by
    intro h0; rw [h0, Multiset.sum_zero] at hbal2
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hB2_ne
    have h1 := hB2_ge2 x hx; have h2 := Multiset.le_sum_of_mem hx; clear * - hbal2 h1 h2; omega
  have hodd_even_sum : ∀ (S : Multiset ℕ), Even S.sum → (∃ u ∈ S, Odd u) → 2 ≤ (S.filter Odd).card := by
    intro S ⟨k, hk⟩ ⟨u, hu, hu_odd⟩
    have hmod := multiset_sum_mod2_eq_odd_card S
    have hpos : 1 ≤ (S.filter Odd).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu, hu_odd⟩))
    clear * - hk hmod hpos; omega
  by_cases hodd2 : ∃ u ∈ B2 + C2, Odd u
  · -- Case 1: B2 + C2 has an odd element (hence ≥ 2 odd elements!) -> swap 2 ∈ B1 with ANY y ∈ B2!
    have hodd2_ge2 : 2 ≤ ((B2 + C2).filter Odd).card :=
      hodd_even_sum (B2 + C2) (by rw [Multiset.sum_add, hbal2]; exact ⟨C2.sum, by ring⟩) hodd2
    obtain ⟨y, hy_B2⟩ := Multiset.exists_mem_of_ne_zero hB2_ne
    have hy_ge3 : 3 ≤ y := hM2_ge3 y (Multiset.mem_of_le hsub2 (Multiset.mem_add.mpr (Or.inl hy_B2)))
    have hy_le : y ≤ w := hB_le y (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy_B2)))
    set B1' := y ::ₘ B1.erase 2; set B2' := 2 ::ₘ B2.erase y
    have hB_eq' : B = w ::ₘ (B1' + B2') := by
      calc B = w ::ₘ ((2 ::ₘ B1.erase 2) + (y ::ₘ B2.erase y)) := by rw [hB_eq, Multiset.cons_erase h2_B1, Multiset.cons_erase hy_B2]
        _ = w ::ₘ (B1' + B2') := by dsimp only [B1', B2']; simp only [← Multiset.singleton_add]; abel
    have hcard1' : B1'.card + C1.card + 1 = p := by
      have hce : (B1.erase 2).card + 1 = B1.card := by
        have := congrArg Multiset.card (Multiset.cons_erase h2_B1); simpa [Multiset.card_cons] using this
      dsimp only [B1']; rw [Multiset.card_cons]; clear * - hcard1 hce; omega
    have hcard2' : B2'.card + C2.card + 1 = q := by
      have hce : (B2.erase y).card + 1 = B2.card := by
        have := congrArg Multiset.card (Multiset.cons_erase hy_B2); simpa [Multiset.card_cons] using this
      dsimp only [B2']; rw [Multiset.card_cons]; clear * - hcard2 hce; omega
    have hB1'_sum : B1'.sum + 2 = B1.sum + y := by
      have h1 : 2 + (B1.erase 2).sum = B1.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h2_B1); simpa [Multiset.sum_cons] using this
      dsimp only [B1']; rw [Multiset.sum_cons]; clear * - h1; omega
    have hΔ : (C1.sum : ℤ) - (B1'.sum : ℤ) = -((y : ℤ) - 2) := by clear * - hB1'_sum hbal1; omega
    rcases choose_w1_v1_ne (wg := w) (vg := w) (Δ := -((y : ℤ) - 2))
        (by clear * - hw5; omega) (by clear * - hw5; omega)
        (by clear * - hy_le; omega) (by clear * - hw5 hy_ge3; omega)
        (by clear * - hy_ge3; omega) (by clear * - hy_ge3; omega) with
        ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
    have hbal1' : w1 + B1'.sum = v1 + C1.sum := by clear * - hdiff hΔ; omega
    have hbal2' : w2 + B2'.sum = v2 + C2.sum := by
      have h1 : w + (B1'.sum + B2'.sum) = d := by simpa [hB_eq', Multiset.sum_cons, Multiset.sum_add] using hB_sum
      have h2 : w + (C1.sum + C2.sum) = d := by simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
      clear * - h1 h2 hw_eq hv_eq hbal1'; omega
    have hB1'_ge2 : ∀ x ∈ B1', 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hB2'_ge2 : ∀ x ∈ B2', 2 ≤ x := fun x hx => hB_ge2 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
    -- T1': g ∣ y and g ∣ (y - 2) ⇒ g ≤ 2; if g = 2 then every element of B1' + C1 ≤ M2_sub is ≥ 3 and even, hence ≥ 4!
    have hB1'C1_ge3 : ∀ z ∈ B1' + C1, 3 ≤ z := fun z hz => by
      have hle : B1' + C1 ≤ M2_sub := by
        have h1 : B1' + C1 = ({y} : Multiset ℕ) + (B1 + C1).erase 2 := by
          rw [Multiset.erase_add_left_pos _ h2_B1]; dsimp only [B1']; simp only [← Multiset.singleton_add]; abel
        have h2 : ({y} : Multiset ℕ) ≤ B2 + C2 := Multiset.singleton_le.mpr (Multiset.mem_add.mpr (Or.inl hy_B2))
        rw [h1, add_comm]; exact le_trans (add_le_add le_rfl h2) hM2_le
      exact hM2_ge3 z (Multiset.mem_of_le hle hz)
    have ht1 : HasMultiTreeEdgeAt (w1 + B1'.sum) (w1 ::ₘ B1') (v1 ::ₘ C1) w1 v1 := by
      by_cases hC0 : C1 = 0
      · subst hC0; simp only [Multiset.sum_zero, add_zero] at hbal1'
        exact edgeAt_cast hbal1'.symm (edgeAt_symm (singleton_star_edgeAt hw1 Multiset.cons_ne_zero
          (fun x hx => by have := hB1'_ge2 x hx; clear * - this; omega) hbal1'))
      · set g := (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) ::ₘ (B1' + C1)).gcd with hg_def
        have hg_bound : g * (B1'.card + C1.card) ≤ (w1 + B1'.sum) - min w1 v1 := by
          have hd1 : g ∣ (y - 2) := by
            have habs : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = y - 2 := by clear * - hdiff hy_ge3; omega
            rw [← habs]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
          have hd2 : g ∣ y := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
          have hd_two : g ∣ 2 := by
            have hsub : y - (y - 2) = 2 := by clear * - hy_ge3; omega
            rw [← hsub]; exact Nat.dvd_sub hd2 hd1
          have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hd_two
          by_cases hg1 : g ≤ 1
          · exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using card_le_sub_min_of_ge2 hB1'_ge2 hC1_ge2 rfl hbal1'.symm)
          · have hg2 : g = 2 := by clear * - hg1 hg_le2; omega
            have hge4 : ∀ z ∈ B1' + C1, 4 ≤ z := fun z hz => by
              have h3 := hB1'C1_ge3 z hz
              have h2z : 2 ∣ z := hg2 ▸ Multiset.gcd_dvd (Multiset.mem_cons_of_mem hz)
              rcases h2z with ⟨m, rfl⟩; clear * - h3; omega
            have hsum_ge := multiset_sum_ge_mul_card hge4
            rw [Multiset.card_add] at hsum_ge
            have h2d : 2 * ((w1 + B1'.sum) - min w1 v1) = Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) + (B1' + C1).sum := by
              rw [Multiset.sum_add]; clear * - hbal1'; omega
            rw [hg2]; clear * - h2d hsum_ge; omega
        exact hasMultiTreeEdgeAt_of_ne hw1 hv1 hne1 Multiset.cons_ne_zero hC0
          (fun x hx => by have := hB1'_ge2 x hx; clear * - this; omega)
          (fun y hy => by have := hC1_ge2 y hy; clear * - this; omega) rfl hbal1'.symm hg_bound
    have hu2_ex : ∃ u2 ∈ (B2 + C2).erase y, Odd u2 := by
      have hpos : 0 < (((B2 + C2).erase y).filter Odd).card := by
        have hle : (((B2 + C2).filter Odd).erase y).card ≤ (((B2 + C2).erase y).filter Odd).card := by
          have : ((B2 + C2).filter Odd).erase y ≤ ((B2 + C2).erase y).filter Odd := by
            rw [Multiset.le_iff_count]; intro z
            by_cases hzy : z = y
            · subst hzy
              rw [Multiset.count_erase_self, Multiset.count_filter, Multiset.count_filter, Multiset.count_erase_self]
              split_ifs <;> omega
            · rw [Multiset.count_erase_of_ne hzy, Multiset.count_filter, Multiset.count_filter, Multiset.count_erase_of_ne hzy]
          exact Multiset.card_le_card this
        have h1 : ((B2 + C2).filter Odd).card - 1 ≤ (((B2 + C2).filter Odd).erase y).card := by
          by_cases hm : y ∈ (B2 + C2).filter Odd
          · rw [Multiset.card_erase_of_mem hm, Nat.pred_eq_sub_one]
          · rw [Multiset.erase_of_notMem hm]; omega
        clear * - hle h1 hodd2_ge2; omega
      obtain ⟨u2, hu2⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
      exact ⟨u2, (Multiset.mem_filter.mp hu2).1, (Multiset.mem_filter.mp hu2).2⟩
    rcases hu2_ex with ⟨u2, hu2_er, hu2_odd⟩
    have hu2_mem : u2 ∈ B2' + C2 := by
      have hle : (B2 + C2).erase y ≤ B2' + C2 := by
        rw [Multiset.erase_add_left_pos _ hy_B2]; dsimp only [B2']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
      exact Multiset.mem_of_le hle hu2_er
    have ht2 := edgeAt_of_coprime_or_empty hw2 hv2 hne2 hB2'_ge2 hC2_ge2 (by clear * - hp4 hpq hcard2'; omega)
      rfl hbal2'.symm (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      (Multiset.mem_cons_of_mem hu2_mem) (coprime_two_of_odd hu2_odd)
    exact glue_2edge_driver hd_eq hB_eq' hC_eq hw_eq hv_eq hcard1' hcard2' hB_sum hbal1'
      hB1'_ge2 hC1_ge2 hB2'_ge2 hC2_ge2 hw1 hv1 hw2 hv2 ht1 ht2
  · -- Case 2: B2 + C2 is ALL EVEN ⇒ B1 + C1 has an odd o1 (since M has ≥ 2 odds); swap o1 with e ∈ B2/C2!
    push Not at hodd2
    have h2_all_even : ∀ z ∈ B2 + C2, Even z := fun z hz => Nat.not_odd_iff_even.mp (hodd2 z hz)
    have ho1_ex : ∃ o1 ∈ B1 + C1, Odd o1 := by
      have h2f : (B2 + C2).filter Odd = 0 := Multiset.filter_eq_nil.mpr (fun z hz => hodd2 z hz)
      rw [Multiset.filter_add, h2f, add_zero] at hodd_all
      have h1_ne : (B1 + C1).filter Odd ≠ 0 := Multiset.card_pos.mp (by clear * - hodd_all; omega)
      obtain ⟨o1, ho1⟩ := Multiset.exists_mem_of_ne_zero h1_ne
      exact ⟨o1, (Multiset.mem_filter.mp ho1).1, (Multiset.mem_filter.mp ho1).2⟩
    rcases ho1_ex with ⟨o1, ho1_1, ho1_odd⟩
    rcases hsafe2 with ⟨r1, r2, hr1, hr2, hnd2⟩
    have hr1_2 : r1 ∈ B2 + C2 := Multiset.mem_of_le hP2_le hr1
    have hr2_2 : r2 ∈ B2 + C2 := Multiset.mem_of_le hP2_le hr2
    have hdo_swap : ∀ (X Y X1 X2 Y1 Y2 : Multiset ℕ) (e : ℕ),
        X.sum = d → Y.sum = d → (∀ x ∈ X, 2 ≤ x) → (∀ y ∈ Y, 2 ≤ y) →
        (∀ x ∈ X, x ≤ w) → X = w ::ₘ (X1 + X2) → Y = w ::ₘ (Y1 + Y2) →
        X1.card + Y1.card + 1 = p → X2.card + Y2.card + 1 = q → X1.sum = Y1.sum →
        2 ∈ X1 + Y1 → o1 ∈ X1 → e ∈ X2 → Even e →
        r1 ∈ X2 + Y2 → r2 ∈ X2 + Y2 →
        (X1 + Y1).erase 2 + (X2 + Y2) ≤ M2_sub →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
          fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
      intro X Y X1 X2 Y1 Y2 e hXs hYs hXg2 hYg2 hXle hXeq hYeq hXc1 hXc2 hXbal h2_1 ho1_X1 he_X2 he_ev hr1_X hr2_X hMle
      have ho1_ne_e : o1 ≠ e := fun h => Nat.not_even_iff_odd.mpr ho1_odd (h ▸ he_ev)
      have ho1_ge3 : 3 ≤ o1 := by
        have h2 := hXg2 o1 (by rw [hXeq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ho1_X1)))
        rcases ho1_odd with ⟨m, rfl⟩; clear * - h2; omega
      have he_ge3 : 3 ≤ e := hM2_ge3 e (Multiset.mem_of_le hMle (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl he_X2)))))
      have ho1_le : o1 ≤ w := hXle o1 (by rw [hXeq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ho1_X1)))
      have he_le : e ≤ w := hXle e (by rw [hXeq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr he_X2)))
      set X1' := e ::ₘ X1.erase o1; set X2' := o1 ::ₘ X2.erase e
      have hXeq' : X = w ::ₘ (X1' + X2') := by
        calc X = w ::ₘ ((o1 ::ₘ X1.erase o1) + (e ::ₘ X2.erase e)) := by rw [hXeq, Multiset.cons_erase ho1_X1, Multiset.cons_erase he_X2]
          _ = w ::ₘ (X1' + X2') := by dsimp only [X1', X2']; simp only [← Multiset.singleton_add]; abel
      have hXc1' : X1'.card + Y1.card + 1 = p := by
        have hce : (X1.erase o1).card + 1 = X1.card := by
          have := congrArg Multiset.card (Multiset.cons_erase ho1_X1); simpa [Multiset.card_cons] using this
        dsimp only [X1']; rw [Multiset.card_cons]; clear * - hXc1 hce; omega
      have hXc2' : X2'.card + Y2.card + 1 = q := by
        have hce : (X2.erase e).card + 1 = X2.card := by
          have := congrArg Multiset.card (Multiset.cons_erase he_X2); simpa [Multiset.card_cons] using this
        dsimp only [X2']; rw [Multiset.card_cons]; clear * - hXc2 hce; omega
      have hX1'_sum : X1'.sum + o1 = X1.sum + e := by
        have h1 : o1 + (X1.erase o1).sum = X1.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase ho1_X1); simpa [Multiset.sum_cons] using this
        dsimp only [X1']; rw [Multiset.sum_cons]; clear * - h1; omega
      have hΔ : (Y1.sum : ℤ) - (X1'.sum : ℤ) = (o1 : ℤ) - (e : ℤ) := by clear * - hX1'_sum hXbal; omega
      rcases choose_w1_v1_ne (wg := w) (vg := w) (Δ := (o1 : ℤ) - (e : ℤ))
          (by clear * - hw5; omega) (by clear * - hw5; omega)
          (by clear * - ho1_ge3 he_le; omega) (by clear * - ho1_le he_ge3; omega)
          (by clear * - ho1_ne_e; omega) (by clear * - ho1_ne_e; omega) with
          ⟨w1, w2, v1, v2, hw1, hw2, hv1, hv2, hw_eq, hv_eq, hdiff, hne1, hne2⟩
      have hbal1' : w1 + X1'.sum = v1 + Y1.sum := by clear * - hdiff hΔ; omega
      have hbal2' : w2 + X2'.sum = v2 + Y2.sum := by
        have h1 : w + (X1'.sum + X2'.sum) = d := by simpa [hXeq', Multiset.sum_cons, Multiset.sum_add] using hXs
        have h2 : w + (Y1.sum + Y2.sum) = d := by simpa [hYeq, Multiset.sum_cons, Multiset.sum_add] using hYs
        clear * - h1 h2 hw_eq hv_eq hbal1'; omega
      have hX1'_ge2 : ∀ x ∈ X1', 2 ≤ x := fun x hx => hXg2 x (by rw [hXeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
      have hX2'_ge2 : ∀ x ∈ X2', 2 ≤ x := fun x hx => hXg2 x (by rw [hXeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
      have hY1_ge2 : ∀ y ∈ Y1, 2 ≤ y := fun y hy => hYg2 y (by rw [hYeq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
      have hY2_ge2 : ∀ y ∈ Y2, 2 ≤ y := fun y hy => hYg2 y (by rw [hYeq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
      have h2_1' : 2 ∈ X1' + Y1 := by
        have hne2 : 2 ≠ o1 := by clear * - ho1_ge3; omega
        have hle : (X1 + Y1).erase o1 ≤ X1' + Y1 := by
          rw [Multiset.erase_add_left_pos _ ho1_X1]; dsimp only [X1']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
        exact Multiset.mem_of_le hle ((Multiset.mem_erase_of_ne hne2).mpr h2_1)
      have habs_odd : Odd (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) := by
        rcases ho1_odd with ⟨a, ha⟩; rcases he_ev with ⟨b, hb⟩
        by_cases hle : e ≤ o1
        · have h1 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = o1 - e := by clear * - hdiff hle; omega
          rw [h1]; exact ⟨a - b, by clear * - ha hb hle; omega⟩
        · have h1 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = e - o1 := by clear * - hdiff hle; omega
          rw [h1]; exact ⟨b - a - 1, by clear * - ha hb hle; omega⟩
      have ht1 := edgeAt_of_coprime_or_empty hw1 hv1 hne1 hX1'_ge2 hY1_ge2 (by clear * - hp4 hXc1'; omega)
        rfl hbal1'.symm (Multiset.mem_cons_of_mem h2_1') (Multiset.mem_cons_self _ _) (coprime_two_of_odd habs_odd)
      have ht2 : HasMultiTreeEdgeAt (w2 + X2'.sum) (w2 ::ₘ X2') (v2 ::ₘ Y2) w2 v2 := by
        by_cases hY0 : Y2 = 0
        · subst hY0; simp only [Multiset.sum_zero, add_zero] at hbal2'
          exact edgeAt_cast hbal2'.symm (edgeAt_symm (singleton_star_edgeAt hw2 Multiset.cons_ne_zero
            (fun x hx => by have := hX2'_ge2 x hx; clear * - this; omega) hbal2'))
        · set g := (Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (X2' + Y2)).gcd with hg_def
          have hg_bound : g * (X2'.card + Y2.card) ≤ (w2 + X2'.sum) - min w2 v2 := by
            by_cases hg1 : g ≤ 1
            · exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using card_le_sub_min_of_ge2 hX2'_ge2 hY2_ge2 rfl hbal2'.symm)
            · have hg2 : 2 ≤ g := by clear * - hg1; omega
              have hdiff2 : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = Int.natAbs ((o1 : ℤ) - (e : ℤ)) := by clear * - hw_eq hv_eq hdiff; omega
              have hg_d : g ∣ Int.natAbs ((o1 : ℤ) - (e : ℤ)) := by rw [← hdiff2]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
              have hg_o1 : g ∣ o1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
              have hg_e : g ∣ e := by
                by_cases hle : e ≤ o1
                · have h1 : Int.natAbs ((o1 : ℤ) - (e : ℤ)) = o1 - e := by clear * - hle; omega
                  rw [h1] at hg_d
                  have hsub : o1 - (o1 - e) = e := by clear * - hle; omega
                  rw [← hsub]; exact Nat.dvd_sub hg_o1 hg_d
                · have h1 : Int.natAbs ((o1 : ℤ) - (e : ℤ)) = e - o1 := by clear * - hle; omega
                  rw [h1] at hg_d
                  have hadd : (e - o1) + o1 = e := by clear * - hle; omega
                  rw [← hadd]; exact Nat.dvd_add hg_d hg_o1
              have hg_all : ∀ z ∈ X2 + Y2, g ∣ z := fun z hz => by
                by_cases hze : z = e
                · exact hze ▸ hg_e
                · have hz_er : z ∈ (X2 + Y2).erase e := (Multiset.mem_erase_of_ne hze).mpr hz
                  have hle : (X2 + Y2).erase e ≤ X2' + Y2 := by
                    rw [Multiset.erase_add_left_pos _ he_X2]; dsimp only [X2']; exact add_le_add (Multiset.le_cons_self _ _) le_rfl
                  exact Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_of_le hle hz_er))
              have hg_not : g ∉ M2_sub := hnd2 g hg2 (hg_all r1 hr1_X) (hg_all r2 hr2_X)
              have hX2'Y2_le : X2' + Y2 ≤ M2_sub := by
                have ho1_er : o1 ∈ (X1 + Y1).erase 2 :=
                  (Multiset.mem_erase_of_ne (by clear * - ho1_ge3; omega)).mpr (Multiset.mem_add.mpr (Or.inl ho1_X1))
                calc X2' + Y2 = ({o1} : Multiset ℕ) + (X2.erase e + Y2) := by
                      dsimp only [X2']; simp only [← Multiset.singleton_add]; abel
                  _ ≤ (X1 + Y1).erase 2 + (X2 + Y2) := add_le_add (Multiset.singleton_le.mpr ho1_er) (add_le_add (Multiset.erase_le e X2) le_rfl)
                  _ ≤ M2_sub := hMle
              have hge2g : ∀ z ∈ X2' + Y2, 2 * g ≤ z := fun z hz => by
                have hzd : g ∣ z := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hz)
                have hzne : z ≠ g := fun h => hg_not (Multiset.mem_of_le hX2'Y2_le (h ▸ hz))
                have hzpos : 0 < z := by
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hX2'_ge2 z h; clear * - this; omega
                  · have := hY2_ge2 z h; clear * - this; omega
                rcases hzd with ⟨k, rfl⟩
                have hk2 : 2 ≤ k := by
                  by_contra hk; push Not at hk
                  have : k = 0 ∨ k = 1 := by clear * - hk; omega
                  rcases this with rfl | rfl; simp at hzpos; exact hzne (mul_one g)
                have := Nat.mul_le_mul_left g hk2; clear * - this; omega
              have hsum_ge := multiset_sum_ge_mul_card_comm hge2g
              rw [Multiset.card_add] at hsum_ge
              have hmul2 : 2 * (g * (X2'.card + Y2.card)) = 2 * g * (X2'.card + Y2.card) := by ring
              have h2d : 2 * ((w2 + X2'.sum) - min w2 v2) = Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) + (X2' + Y2).sum := by
                rw [Multiset.sum_add]; clear * - hbal2'; omega
              have hg_diff : g ≤ Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) :=
                Nat.le_of_dvd (by clear * - hne2; omega) (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
              clear * - h2d hsum_ge hmul2 hg_diff; omega
          exact hasMultiTreeEdgeAt_of_ne hw2 hv2 hne2 Multiset.cons_ne_zero hY0
            (fun x hx => by have := hX2'_ge2 x hx; clear * - this; omega)
            (fun y hy => by have := hY2_ge2 y hy; clear * - this; omega) rfl hbal2'.symm hg_bound
      exact glue_2edge_driver hd_eq hXeq' hYeq hw_eq hv_eq hXc1' hXc2' hXs hbal1'
        hX1'_ge2 hY1_ge2 hX2'_ge2 hY2_ge2 hw1 hv1 hw2 hv2 ht1 ht2
    rcases Multiset.mem_add.mp ho1_1 with ho1_B1 | ho1_C1
    · obtain ⟨e, he_B2⟩ := Multiset.exists_mem_of_ne_zero hB2_ne
      exact hdo_swap B C B1 B2 C1 C2 e hB_sum hC_sum hB_ge2 hC_ge2 hB_le hB_eq hC_eq
        hcard1 hcard2 hbal1 (Multiset.mem_add.mpr (Or.inl h2_B1)) ho1_B1 he_B2
        (h2_all_even e (Multiset.mem_add.mpr (Or.inl he_B2))) hr1_2 hr2_2 hM2_le
    · obtain ⟨e, he_C2⟩ := Multiset.exists_mem_of_ne_zero hC2_ne
      exact realizable_swap_bc (hdo_swap C B C1 C2 B1 B2 e hC_sum hB_sum hC_ge2 hB_ge2 hC_le hC_eq hB_eq
        (by clear * - hcard1; omega) (by clear * - hcard2; omega) hbal1.symm
        (Multiset.mem_add.mpr (Or.inr h2_B1)) ho1_C1 he_C2
        (h2_all_even e (Multiset.mem_add.mpr (Or.inr he_C2)))
        (add_comm B2 C2 ▸ hr1_2) (add_comm B2 C2 ▸ hr2_2)
        (by rw [add_comm C1 B1, add_comm C2 B2]; exact hM2_le))

private lemma m1_s5_window_b1 {d p q s w v : ℕ}
    {B C b2r c2r M2_sub : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw5 : 5 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (2 ::ₘ (b2r + (Lb : Multiset ℕ))))
    (hC_eq : C = v ::ₘ (c2r + (Lc : Multiset ℕ)))
    (hc2r : b2r.card + c2r.card = 2) (hBC_pq : B.card + C.card = p + q)
    (hodd_all : 2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card)
    (hM2_eq : M2_sub = (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ))
    (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z) (hsafe2 : NoDivPairIn M2_sub (b2r + c2r))
    (hU_lo : 2 - (v : ℤ) ≤ (-2 : ℤ) +
      (maxSum Lc (p - 2 - ((p - 2) - Lc.length)) : ℤ) - (minSum Lb ((p - 2) - Lc.length) : ℤ))
    (hL_hi : (-2 : ℤ) +
      (minSum Lc (p - 2 - min Lb.length (p - 2)) : ℤ) - (maxSum Lb (min Lb.length (p - 2)) : ℤ) ≤ (w : ℤ) - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlen_tot : Lb.length + Lc.length = p + q - 5 := by
    have h1 : B.card = 2 + (b2r.card + Lb.length) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
    have h2 : C.card = 1 + (c2r.card + Lc.length) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hc2r hp4 hpq; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy))))
  have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds hLb_ge2 hLb_le
  have hGc : maxGapOk (v - 2) Lc := maxGapOk_of_bounds hLc_ge2 hLc_le
  have hM_er : B.erase w + C.erase v = 2 ::ₘ (b2r + (Lb : Multiset ℕ)) + (c2r + (Lc : Multiset ℕ)) := by
    rw [hB_eq, hC_eq, Multiset.erase_cons_head, Multiset.erase_cons_head]
  have h2eq_tot : B.erase w + C.erase v = 2 ::ₘ M2_sub := by
    rw [hM_er, hM2_eq]; simp only [← Multiset.singleton_add]; abel
  have hcnt2_tot : (B.erase w + C.erase v).count 2 = 1 := by
    rw [h2eq_tot, Multiset.count_cons_self]
    have h0 : M2_sub.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hM2_ge3 2 hm; omega)
    rw [h0]
  have hdispatch_split : ∀ (B1f B2f C1f C2f : Multiset ℕ),
      B1f + B2f = (Lb : Multiset ℕ) → C1f + C2f = (Lc : Multiset ℕ) →
      B1f.card + C1f.card = p - 2 →
      2 - (v : ℤ) ≤ (-2 : ℤ) + (C1f.sum : ℤ) - (B1f.sum : ℤ) →
      (-2 : ℤ) + (C1f.sum : ℤ) - (B1f.sum : ℤ) ≤ (w : ℤ) - 2 →
      (v = w → (-2 : ℤ) + (C1f.sum : ℤ) - (B1f.sum : ℤ) ≠ 0) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro B1f B2f C1f C2f hBf hCf hcardf hlo hhi hne0
    set B1 := 2 ::ₘ B1f; set B2 := b2r + B2f; set C1 := C1f; set C2 := c2r + C2f
    have hB_eq' : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, ← hBf]; dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
    have hC_eq' : C = v ::ₘ (C1 + C2) := by rw [hC_eq, ← hCf]; dsimp only [C1, C2]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [B1]; rw [Multiset.card_cons]; clear * - hcardf hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) = (-2 : ℤ) + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
      dsimp only [B1, C1]; rw [Multiset.sum_cons, Nat.cast_add]; ring
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
    have hsplit_all : B1 + C1 + (B2 + C2) = B.erase w + C.erase v := by
      rw [hM_er, ← hBf, ← hCf]; dsimp only [B1, B2, C1, C2]; simp only [← Multiset.singleton_add]; abel
    have hc2_le1 : (B1 + C1).count 2 ≤ 1 := by
      have := Multiset.count_add 2 (B1 + C1) (B2 + C2); rw [hsplit_all, hcnt2_tot] at this; clear * - this; omega
    have hM2_le : (B1 + C1).erase 2 + (B2 + C2) ≤ M2_sub := by
      have h1 : (B1 + C1).erase 2 + (B2 + C2) = M2_sub := by
        rw [← Multiset.erase_add_left_pos _ h2_1, hsplit_all, h2eq_tot, Multiset.erase_cons_head]
      exact le_of_eq h1
    exact m1_s5_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_card hB_ge2 hC_ge2 hB_le hC_le
      hv4 hvw hw5 hB_eq' hC_eq' hcard1 hcard2 (hΔ_eq ▸ hlo) (hΔ_eq ▸ hhi)
      h2_1 hc2_le1 (by dsimp only [B2, C2]; exact add_le_add le_self_add le_self_add)
      (le_trans le_add_self hM2_le) hsafe2 hM2_le hM2_ge3 (fun h => hΔ_eq.symm ▸ hne0 h)
  by_cases hvw_lt : v < w
  · rcases exists_max_ivt_or_jump Lb Lc hLb_sort hLc_sort hGb hGc
        (f_free := p - 2) (dres := (-2 : ℤ)) (A := 2 - (v : ℤ)) (B := (w : ℤ) - 2)
        (by clear * - hv4 hvw_lt; omega) (by clear * - hv4 hvw_lt; omega) (by clear * - hv4 hvw_lt; omega)
        (by clear * - hlen_tot hp4 hpq; omega) hU_lo hL_hi with
        ⟨B1f, B2f, C1f, C2f, hBf, hCf, hcardf, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
    · exact hdispatch_split B1f B2f C1f C2f hBf hCf hcardf hlo hhi (fun h => absurd h (ne_of_lt hvw_lt))
    · exact m1_s5_drop2_b1 hd_eq hp4 hB_sum hC_sum hB_ge2 hC_ge2 hLb_le hLc_le hv4 hvw hw5
        hLb_sort hLc_sort hB_eq hC_eq hBC_pq (hM2_eq ▸ hM2_ge3) hk0_lo hk0_lt
        (by clear * - hLk0; omega) (by clear * - hUk1; omega)
  · have hveqw : v = w := by clear * - hvw hvw_lt; omega
    subst hveqw
    have hk_le : (p - 2) - Lc.length ≤ min Lb.length (p - 2) := by clear * - hlen_tot hp4 hpq; omega
    let P : ℕ → Prop := fun k => 2 - (v : ℤ) ≤ (-2 : ℤ) + (maxSum Lc (p - 2 - k) : ℤ) - (minSum Lb k : ℤ)
    rcases exists_max_below (P := P) hk_le hU_lo with ⟨k0, hk0_lo, hk0_hi, hUk0, hmax_k0⟩
    set jc : ℕ := p - 2 - k0 with hjc_def
    have hk0_b : k0 ≤ Lb.length := le_trans hk0_hi (min_le_left _ _)
    have hk0_f : k0 ≤ p - 2 := le_trans hk0_hi (min_le_right _ _)
    have hjc_c : jc ≤ Lc.length := by clear * - hk0_lo hk0_f hjc_def; omega
    by_cases hLm1 : (-2 : ℤ) + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ -1
    · rcases ivt_2sided Lb Lc hLb_sort hLc_sort hGb hGc hk0_b hjc_c (A := 4 - (v : ℤ)) (B := (1 : ℤ))
          (by clear * - hw5; omega) (by dsimp [P] at hUk0; rw [← hjc_def] at hUk0; clear * - hUk0; omega)
          (by clear * - hLm1; omega) (by clear * - hw5; omega) (by clear * - hw5; omega) with
          ⟨B1f, B2f, C1f, C2f, hBf, hCf, hBc, hCc, hlo, hhi⟩
      exact hdispatch_split B1f B2f C1f C2f hBf hCf (by clear * - hBc hCc hk0_f hjc_def; omega)
        (by clear * - hlo; omega) (by clear * - hhi hw5; omega) (fun _ => by clear * - hhi; omega)
    · push Not at hLm1
      by_cases hLw : (-2 : ℤ) + (minSum Lc jc : ℤ) - (maxSum Lb k0 : ℤ) ≤ (v : ℤ) - 2
      · by_cases hU1 : 1 ≤ (-2 : ℤ) + (maxSum Lc jc : ℤ) - (minSum Lb k0 : ℤ)
        · rcases ivt_2sided Lb Lc hLb_sort hLc_sort hGb hGc hk0_b hjc_c (A := (3 : ℤ)) (B := (v : ℤ))
              (by clear * - hw5; omega) (by clear * - hU1; omega) (by clear * - hLw; omega)
              (by clear * - hw5; omega) (by clear * - hw5; omega) with
              ⟨B1f, B2f, C1f, C2f, hBf, hCf, hBc, hCc, hlo, hhi⟩
          exact hdispatch_split B1f B2f C1f C2f hBf hCf (by clear * - hBc hCc hk0_f hjc_def; omega)
            (by clear * - hlo hw5; omega) (by clear * - hhi; omega) (fun _ => by clear * - hlo; omega)
        · have hLb_sp := list_split_take_drop Lb k0 hk0_b
          have hLc_sp := list_split_take_drop Lc jc hjc_c
          set B1 := 2 ::ₘ ((Lb.take k0 : List ℕ) : Multiset ℕ)
          set B2 := b2r + ((Lb.drop k0 : List ℕ) : Multiset ℕ)
          set C1 : Multiset ℕ := ((Lc.take jc : List ℕ) : Multiset ℕ)
          set C2 := c2r + ((Lc.drop jc : List ℕ) : Multiset ℕ)
          have hB_eq' : B = v ::ₘ (B1 + B2) := by
            rw [hB_eq, ← hLb_sp.1]; dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
          have hC_eq' : C = v ::ₘ (C1 + C2) := by rw [hC_eq, ← hLc_sp.1]; dsimp only [C1, C2]; abel
          have hcard1 : B1.card + C1.card + 1 = p := by
            dsimp only [B1, C1]; rw [Multiset.card_cons, hLb_sp.2.1, hLc_sp.2.1]; clear * - hk0_f hjc_def hp4; omega
          have hcard2 : B2.card + C2.card + 1 = q := by
            have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
            have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
            clear * - hBC_pq h1 h2 hcard1; omega
          have hbal1 : B1.sum = C1.sum := by
            have hmin_b := minSum_le_maxSum hLb_sort hk0_b
            have hmin_c := minSum_le_maxSum hLc_sort hjc_c
            have hBs : B1.sum = 2 + minSum Lb k0 := by dsimp only [B1]; rw [Multiset.sum_cons, hLb_sp.2.2]
            have hCs : C1.sum = minSum Lc jc := hLc_sp.2.2
            clear * - hLm1 hU1 hmin_b hmin_c hBs hCs; omega
          have h2_B1 : 2 ∈ B1 := Multiset.mem_cons_self _ _
          have hsplit_all : B1 + C1 + (B2 + C2) = B.erase v + C.erase v := by
            rw [hM_er, ← hLb_sp.1, ← hLc_sp.1]; dsimp only [B1, B2, C1, C2]; simp only [← Multiset.singleton_add]; abel
          have hM2_le : (B1 + C1).erase 2 + (B2 + C2) ≤ M2_sub := by
            have h1 : (B1 + C1).erase 2 + (B2 + C2) = M2_sub := by
              rw [← Multiset.erase_add_left_pos _ (Multiset.mem_add.mpr (Or.inl h2_B1)), hsplit_all, h2eq_tot, Multiset.erase_cons_head]
            exact le_of_eq h1
          exact veqw_tie0_s5_aux hd_eq hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hB_le hC_le hw5
            hB_eq' hC_eq' hcard1 hcard2 hbal1 h2_B1 (hsplit_all.symm ▸ hodd_all)
            (by dsimp only [B2, C2]; exact add_le_add le_self_add le_self_add)
            (le_trans le_add_self hM2_le) hsafe2 hM2_le hM2_ge3
      · push Not at hLw
        have hk0_lt : k0 < min Lb.length (p - 2) := by
          rcases eq_or_lt_of_le hk0_hi with rfl | hlt
          · exfalso; rw [hjc_def] at hLw; clear * - hL_hi hLw; omega
          · exact hlt
        have hUk1 : (-2 : ℤ) + (maxSum Lc (p - 2 - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) ≤ 1 - (v : ℤ) := by
          have h := hmax_k0 hk0_lt; dsimp [P] at h; clear * - h; omega
        exact m1_s5_drop2_b1 hd_eq hp4 hB_sum hC_sum hB_ge2 hC_ge2 hLb_le hLc_le hv4 le_rfl hw5
          hLb_sort hLc_sort hB_eq hC_eq hBC_pq (hM2_eq ▸ hM2_ge3) hk0_lo hk0_lt
          (by rw [hjc_def] at hLw; clear * - hLw; omega) hUk1

private lemma m1_s5_window_c1 {d p q s w v : ℕ}
    {B C b2r c2r M2_sub : Multiset ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_le : ∀ x ∈ B, x ≤ w) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = w ::ₘ (b2r + (Lb : Multiset ℕ)))
    (hC_eq : C = v ::ₘ (2 ::ₘ (c2r + (Lc : Multiset ℕ))))
    (hc2r : b2r.card + c2r.card = 2) (hBC_pq : B.card + C.card = p + q)
    (hM2_eq : M2_sub = (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ))
    (hM2_ge3 : ∀ z ∈ M2_sub, 3 ≤ z) (hsafe2 : NoDivPairIn M2_sub (b2r + c2r))
    (hU_lo : 2 - (v : ℤ) ≤ (2 : ℤ) +
      (maxSum Lc (p - 2 - ((p - 2) - Lc.length)) : ℤ) - (minSum Lb ((p - 2) - Lc.length) : ℤ))
    (hL_hi : (2 : ℤ) +
      (minSum Lc (p - 2 - min Lb.length (p - 2)) : ℤ) - (maxSum Lb (min Lb.length (p - 2)) : ℤ) ≤ (w : ℤ) - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw5 : 5 ≤ w := by clear * - hv4 hvw; omega
  have hlen_tot : Lb.length + Lc.length = p + q - 5 := by
    have h1 : B.card = 1 + (b2r.card + Lb.length) := by
      rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
    have h2 : C.card = 2 + (c2r.card + Lc.length) := by
      rw [hC_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
    clear * - hBC_pq h1 h2 hc2r hp4 hpq; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))))
  have hGb : maxGapOk (w - 2) Lb := maxGapOk_of_bounds hLb_ge2 hLb_le
  have hGc : maxGapOk (v - 2) Lc := maxGapOk_of_bounds hLc_ge2 hLc_le
  have hM_er : B.erase w + C.erase v = (b2r + (Lb : Multiset ℕ)) + (2 ::ₘ (c2r + (Lc : Multiset ℕ))) := by
    rw [hB_eq, hC_eq, Multiset.erase_cons_head, Multiset.erase_cons_head]
  have h2eq_tot : B.erase w + C.erase v = 2 ::ₘ M2_sub := by
    rw [hM_er, hM2_eq]; simp only [← Multiset.singleton_add]; abel
  have hcnt2_tot : (B.erase w + C.erase v).count 2 = 1 := by
    rw [h2eq_tot, Multiset.count_cons_self]
    have h0 : M2_sub.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hM2_ge3 2 hm; omega)
    rw [h0]
  rcases exists_max_ivt_or_jump Lb Lc hLb_sort hLc_sort hGb hGc
      (f_free := p - 2) (dres := (2 : ℤ)) (A := 2 - (v : ℤ)) (B := (w : ℤ) - 2)
      (by clear * - hv4 hvw; omega) (by clear * - hv4 hvw; omega) (by clear * - hv4 hvw; omega)
      (by clear * - hlen_tot hp4 hpq; omega) hU_lo hL_hi with
      ⟨B1f, B2f, C1f, C2f, hBf, hCf, hcardf, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
  · set B1 := B1f; set B2 := b2r + B2f; set C1 := 2 ::ₘ C1f; set C2 := c2r + C2f
    have hB_eq' : B = w ::ₘ (B1 + B2) := by rw [hB_eq, ← hBf]; dsimp only [B1, B2]; abel
    have hC_eq' : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, ← hCf]; dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
    have hcard1 : B1.card + C1.card + 1 = p := by
      dsimp only [C1]; rw [Multiset.card_cons]; clear * - hcardf hp4; omega
    have hcard2 : B2.card + C2.card + 1 = q := by
      have h1 : B.card = 1 + (B1.card + B2.card) := by rw [hB_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      have h2 : C.card = 1 + (C1.card + C2.card) := by rw [hC_eq', Multiset.card_cons, Multiset.card_add]; clear * -; omega
      clear * - hBC_pq h1 h2 hcard1; omega
    have hΔ_eq : (C1.sum : ℤ) - (B1.sum : ℤ) = (2 : ℤ) + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
      dsimp only [B1, C1]; rw [Multiset.sum_cons, Nat.cast_add]; ring
    have h2_1 : 2 ∈ B1 + C1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
    have hsplit_all : B1 + C1 + (B2 + C2) = B.erase w + C.erase v := by
      rw [hM_er, ← hBf, ← hCf]; dsimp only [B1, B2, C1, C2]; simp only [← Multiset.singleton_add]; abel
    have hc2_le1 : (B1 + C1).count 2 ≤ 1 := by
      have := Multiset.count_add 2 (B1 + C1) (B2 + C2); rw [hsplit_all, hcnt2_tot] at this; clear * - this; omega
    have hM2_le : (B1 + C1).erase 2 + (B2 + C2) ≤ M2_sub := by
      have h1 : (B1 + C1).erase 2 + (B2 + C2) = M2_sub := by
        rw [← Multiset.erase_add_left_pos _ h2_1, hsplit_all, h2eq_tot, Multiset.erase_cons_head]
      exact le_of_eq h1
    exact m1_s5_split_dispatch hd_eq hp4 hpq hB_sum hC_sum hB_card hB_ge2 hC_ge2 hB_le hC_le
      hv4 (le_of_lt hvw) hw5 hB_eq' hC_eq' hcard1 hcard2 (hΔ_eq ▸ hlo) (hΔ_eq ▸ hhi)
      h2_1 hc2_le1 (by dsimp only [B2, C2]; exact add_le_add le_self_add le_self_add)
      (le_trans le_add_self hM2_le) hsafe2 hM2_le hM2_ge3 (fun h => absurd h (ne_of_lt hvw))
  · exact m1_s5_drop2_c1 hd_eq hp4 hB_sum hC_sum hB_ge2 hC_ge2 hB_le hC_le
      hv4 (le_of_lt hvw) hw5 hLb_sort hLc_sort hB_eq hC_eq hBC_pq hM2_eq hM2_ge3 hsafe2
      hk0_lo hk0_lt (by clear * - hLk0; omega) (by clear * - hUk1; omega)

-- ============================================================================
-- SECTION 5B: MASTER DISPATCH FOR STRATUM 3 (M.count 2 = 1, 4 ≤ v ≤ w, 5 ≤ w)
-- ============================================================================

/-- Minimum element + non-multiple witness inside any nonempty multiset `M2` with `M2.gcd = 1`
    and `∀ z ∈ M2, 3 ≤ z`. Gives a no-divisor pair `{r_min, x}` automatically! -/

private lemma exists_min_and_non_dvd {M2 : Multiset ℕ} (hM2_ne : M2 ≠ 0)
    (hM2_ge3 : ∀ z ∈ M2, 3 ≤ z) (hM2_gcd : M2.gcd = 1) :
    ∃ r_min ∈ M2, (∀ z ∈ M2, r_min ≤ z) ∧ ∃ x ∈ M2.erase r_min, ¬ r_min ∣ x := by
  have hsp := multiset_sort_spec M2; set L := M2.sort (· ≤ ·)
  have hL_pos : 0 < L.length := by
    rw [hsp.2.2.1]; exact Multiset.card_pos.mpr hM2_ne
  set r_min := L[0]'hL_pos
  have hr_mem : r_min ∈ M2 := (hsp.2.2.2.2 r_min).mp (List.getElem_mem hL_pos)
  have hr_le : ∀ z ∈ M2, r_min ≤ z := fun z hz => by
    rcases List.getElem_of_mem ((hsp.2.2.2.2 z).mpr hz) with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsp.1 (Nat.zero_le i) hi
  have hex : ∃ x ∈ M2, ¬ r_min ∣ x := by
    by_contra hall; push Not at hall
    have hd : r_min ∣ M2.gcd := Multiset.dvd_gcd.mpr hall
    rw [hM2_gcd] at hd
    have h1 := Nat.le_of_dvd Nat.one_pos hd; have h3 := hM2_ge3 r_min hr_mem
    clear * - h1 h3; omega
  rcases hex with ⟨x, hx_mem, hndvd⟩
  have hne : x ≠ r_min := fun h => hndvd (h ▸ dvd_refl r_min)
  exact ⟨r_min, hr_mem, hr_le, x, (Multiset.mem_erase_of_ne hne).mpr hx_mem, hndvd⟩

private lemma noDivPairIn_of_min_non_dvd {M2 P : Multiset ℕ} {r_min x : ℕ}
    (hr_pos : 0 < r_min) (hr_le : ∀ z ∈ M2, r_min ≤ z) (hndvd : ¬ r_min ∣ x)
    (hr_P : r_min ∈ P) (hx_P : x ∈ P) :
    NoDivPairIn M2 P := by
  refine ⟨r_min, x, hr_P, hx_P, fun g _ hg_r hg_x hg_mem => ?_⟩
  have h1 : g ≤ r_min := Nat.le_of_dvd hr_pos hg_r
  have h2 : r_min ≤ g := hr_le g hg_mem
  have heq : g = r_min := by clear * - h1 h2; omega
  exact hndvd (heq ▸ hg_x)

/-- Section 5B (`2 ∈ B.erase w`, `4 ≤ v ≤ w, 5 ≤ w`, `M.count 2 = 1, odd ≥ 2, M2.gcd = 1`):
    100% analytically proved window bounds `hU_lo` and `hL_hi` with ZERO exceptions! -/

private lemma h3_s3_vge4_c2eq1_b2 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card) (hC_card : 4 ≤ C.card)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwB : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w) (hvC : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw5 : 5 ≤ w)
    (h2_Bp : 2 ∈ B.erase w) (hc2_eq1 : ((B.erase w) + (C.erase v)).count 2 = 1)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card)
    (hM2_gcd : (((B.erase w) + (C.erase v)).erase 2).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Bp := B.erase w; set Cp := C.erase v; set Bp2 := Bp.erase 2; set M2 := Bp2 + Cp
  have hB_cons : B = w ::ₘ (2 ::ₘ Bp2) := by rw [Multiset.cons_erase h2_Bp, Multiset.cons_erase hwB]
  have hC_cons : C = v ::ₘ Cp := (Multiset.cons_erase hvC).symm
  have hM2_eq : ((B.erase w) + (C.erase v)).erase 2 = M2 := by
    rw [Multiset.erase_add_left_pos _ h2_Bp]
  have hM2_gcd' : M2.gcd = 1 := hM2_eq ▸ hM2_gcd
  have hM2_ge3 : ∀ z ∈ M2, 3 ≤ z := fun z hz => by
    have hz_in : z ∈ Bp + Cp := Multiset.mem_of_le (Multiset.erase_le 2 _) (hM2_eq.symm ▸ hz)
    have hz2 : 2 ≤ z := by
      rcases Multiset.mem_add.mp hz_in with h | h
      · exact hB_ge2 z (Multiset.mem_of_mem_erase h)
      · exact hC_ge2 z (Multiset.mem_of_mem_erase h)
    have hne2 : z ≠ 2 := by
      intro heq; subst heq
      have hpos := Multiset.count_pos.mpr (hM2_eq.symm ▸ hz)
      rw [Multiset.count_erase_self, hc2_eq1] at hpos; omega
    clear * - hz2 hne2; omega
  have hM2_ne : M2 ≠ 0 := by
    have hCp_c : 3 ≤ Cp.card := by
      have := congrArg Multiset.card hC_cons; simp at this; clear * - this hC_card; omega
    exact Multiset.card_pos.mp (by rw [Multiset.card_add]; clear * - hCp_c; omega)
  -- Universal dispatcher given (b2r, c2r, Lb_m, Lc_m) with analytic bounds:
  have hrun : ∀ (b2r c2r Lb_m Lc_m : Multiset ℕ),
      Bp2 = b2r + Lb_m → Cp = c2r + Lc_m → b2r.card + c2r.card = 2 →
      NoDivPairIn M2 (b2r + c2r) →
      (c2r.card ≤ 1 ∨ (∃ r, 3 ≤ r ∧ (∀ b ∈ Lb_m, 2 * r ≤ b) ∧ c2r.sum ≤ v + r)) →
      (b2r.card ≤ 1 ∨ (1 ≤ Lb_m.card ∧ b2r.sum ≤ w + Lb_m.sum) ∨
        (Lb_m.card = 0 ∧ ∃ x, 4 ≤ x ∧ b2r.sum ≤ 2 * x ∧ 2 * x ≤ v ∧ ∀ c ∈ Lc_m, 2 * x ≤ c)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro b2r c2r Lb_m Lc_m hBp2_eq hCp_eq hc2r hsafe hU_cond hL_cond
    have hLb_sp := multiset_sort_spec Lb_m; set Lb := Lb_m.sort (· ≤ ·)
    have hLc_sp := multiset_sort_spec Lc_m; set Lc := Lc_m.sort (· ≤ ·)
    have hB_eq : B = w ::ₘ (2 ::ₘ (b2r + (Lb : Multiset ℕ))) := by rw [hB_cons, hBp2_eq, hLb_sp.2.1]
    have hC_eq : C = v ::ₘ (c2r + (Lc : Multiset ℕ)) := by rw [hC_cons, hCp_eq, hLc_sp.2.1]
    have hM2_d : M2 = (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := by
      dsimp only [M2]; rw [hBp2_eq, hCp_eq, hLb_sp.2.1, hLc_sp.2.1]; abel
    have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx =>
      hM2_ge3 x (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
    have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy =>
      hM2_ge3 y (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))
    have hb2r_ge3 : ∀ x ∈ b2r, 3 ≤ x := fun x hx =>
      hM2_ge3 x (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx))))))
    have hc2r_ge3 : ∀ y ∈ c2r, 3 ≤ y := fun y hy =>
      hM2_ge3 y (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy))))))
    have hb2r_le : ∀ x ∈ b2r, x ≤ w := fun x hx =>
      hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
    have hc2r_le : ∀ y ∈ c2r, y ≤ v := fun y hy =>
      hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
    have hlen_tot : Lb.length + Lc.length = p + q - 5 := by
      have h1 : B.card = 2 + (b2r.card + Lb.length) := by
        rw [hB_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
      have h2 : C.card = 1 + (c2r.card + Lc.length) := by
        rw [hC_eq, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
      clear * - hBC_pq h1 h2 hc2r hp4 hpq; omega
    have hsum_bal : w + 2 + b2r.sum + Lb.sum = v + c2r.sum + Lc.sum := by
      have h1 : B.sum = w + 2 + b2r.sum + Lb.sum := by
        rw [hB_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe]; omega
      have h2 : C.sum = v + c2r.sum + Lc.sum := by
        rw [hC_eq, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe]; omega
      clear * - hB_sum hC_sum h1 h2; omega
    have hU_lo : 2 - (v : ℤ) ≤ (-2 : ℤ) +
        (maxSum Lc (p - 2 - ((p - 2) - Lc.length)) : ℤ) - (minSum Lb ((p - 2) - Lc.length) : ℤ) := by
      by_cases hLc_big : p - 2 ≤ Lc.length
      · have hk0 : (p - 2) - Lc.length = 0 := by clear * - hLc_big; omega
        rw [hk0, Nat.sub_zero, show minSum Lb 0 = 0 by simp [minSum]]
        have hms : (p - 2) * 3 ≤ maxSum Lc (p - 2) := by
          have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (p - 2))) (a := 3)
            (fun y hy => hLc_ge3 y (List.mem_of_mem_drop hy))
          rw [List.length_drop, show Lc.length - (Lc.length - (p - 2)) = p - 2 by clear * - hLc_big; omega] at h1
          exact h1
        clear * - hms hp4 hv4; omega
      · push Not at hLc_big
        set k_lo := (p - 2) - Lc.length
        have hjk : p - 2 - k_lo = Lc.length := by clear * - hLc_big; omega
        rw [hjk, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
        have hk_le : k_lo ≤ Lb.length := by clear * - hlen_tot hp4 hpq; omega
        have hrem_c : Lb.length - k_lo = q - 3 := by clear * - hlen_tot hLc_big hp4 hpq; omega
        have hsp_b : minSum Lb k_lo + maxSum Lb (Lb.length - k_lo) = Lb.sum := by
          have h1 := list_split_take_drop Lb k_lo hk_le
          have h2 : (Lb.take k_lo).sum + (Lb.drop k_lo).sum = Lb.sum := by rw [← List.sum_append, List.take_append_drop]
          have h3 : Lb.drop k_lo = Lb.drop (Lb.length - (Lb.length - k_lo)) := by congr 1; clear * - hk_le; omega
          change (Lb.take k_lo).sum + (Lb.drop (Lb.length - (Lb.length - k_lo))).sum = Lb.sum
          rw [← h3]; exact h2
        rcases hU_cond with hc2_le1 | ⟨r, hr3, hLb_2r, hc2_up⟩
        · have hms_b : 3 ≤ maxSum Lb (Lb.length - k_lo) := by
            rw [hrem_c]
            have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (q - 3))) (a := 3)
              (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
            rw [List.length_drop, show Lb.length - (Lb.length - (q - 3)) = q - 3 by clear * - hrem_c hk_le; omega] at h1
            change 3 ≤ (Lb.drop (Lb.length - (q - 3))).sum
            clear * - h1 hp4 hpq; omega
          have hb_lo : 3 ≤ b2r.sum := by
            have := multiset_sum_ge_mul_card hb2r_ge3; clear * - this hc2r hc2_le1; omega
          have hc_hi : c2r.sum ≤ v :=
            le_trans (multiset_sum_le_mul_card hc2r_le) (by simpa using Nat.mul_le_mul_right v hc2_le1)
          clear * - hsum_bal hsp_b hms_b hb_lo hc_hi hv4 hvw; omega
        · have hms_b : 2 * r ≤ maxSum Lb (Lb.length - k_lo) := by
            rw [hrem_c]
            have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (q - 3))) (a := 2 * r)
              (fun x hx => hLb_2r x ((hLb_sp.2.2.2.2 x).mp (List.mem_of_mem_drop hx)))
            rw [List.length_drop, show Lb.length - (Lb.length - (q - 3)) = q - 3 by clear * - hrem_c hk_le; omega] at h1
            have h2 : 1 * (2 * r) ≤ (q - 3) * (2 * r) := Nat.mul_le_mul_right _ (by clear * - hp4 hpq; omega)
            change 2 * r ≤ (Lb.drop (Lb.length - (q - 3))).sum
            clear * - h1 h2; omega
          clear * - hsum_bal hsp_b hms_b hc2_up hr3 hvw; omega
    have hL_hi : (-2 : ℤ) +
        (minSum Lc (p - 2 - min Lb.length (p - 2)) : ℤ) - (maxSum Lb (min Lb.length (p - 2)) : ℤ) ≤ (w : ℤ) - 2 := by
      by_cases hLb_big : p - 2 ≤ Lb.length
      · rw [Nat.min_eq_right hLb_big, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
        clear * - hw5; omega
      · push Not at hLb_big
        rw [Nat.min_eq_left (le_of_lt hLb_big), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
        set jc_hi := p - 2 - Lb.length
        have hjc_le : jc_hi ≤ Lc.length := by clear * - hlen_tot hp4 hpq; omega
        have hrem_c : Lc.length - jc_hi = q - 3 := by clear * - hlen_tot hLb_big hp4 hpq; omega
        have hsp_c : minSum Lc jc_hi + maxSum Lc (Lc.length - jc_hi) = Lc.sum := by
          have h2 : (Lc.take jc_hi).sum + (Lc.drop jc_hi).sum = Lc.sum := by rw [← List.sum_append, List.take_append_drop]
          have h3 : Lc.drop jc_hi = Lc.drop (Lc.length - (Lc.length - jc_hi)) := by congr 1; clear * - hjc_le; omega
          change (Lc.take jc_hi).sum + (Lc.drop (Lc.length - (Lc.length - jc_hi))).sum = Lc.sum
          rw [← h3]; exact h2
        rcases hL_cond with hb2_le1 | ⟨hLb_pos, hb2_up⟩ | ⟨hLb0, x, hx4, hb2_2x, h2x_v, hLc_2x⟩
        · have hLb_len_ge1 : 1 ≤ Lb.length := by
            have h1 : B.card = 2 + (b2r.card + Lb.length) := by
              rw [hB_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
            clear * - h1 hB_card hb2_le1; omega
          have hjc_le_rem : jc_hi ≤ Lc.length - jc_hi := by clear * - hrem_c hLb_len_ge1 hp4 hpq; omega
          have hmin_le_max : minSum Lc jc_hi ≤ maxSum Lc (Lc.length - jc_hi) :=
            le_trans (minSum_le_maxSum hLc_sp.1 hjc_le) (maxSum_mono Lc hjc_le_rem)
          have hb_hi : b2r.sum ≤ w :=
            le_trans (multiset_sum_le_mul_card hb2r_le) (by simpa using Nat.mul_le_mul_right w hb2_le1)
          have hc_lo : 3 ≤ c2r.sum := by
            have := multiset_sum_ge_mul_card hc2r_ge3; clear * - this hc2r hb2_le1; omega
          have hLb_s : 3 ≤ Lb.sum := by
            have := list_length_mul_le_sum hLb_ge3; clear * - this hLb_len_ge1; omega
          clear * - hsum_bal hsp_c hmin_le_max hb_hi hc_lo hLb_s hv4 hvw hw5; omega
        · have hLb_len_ge1 : 1 ≤ Lb.length := by rw [hLb_sp.2.2.1]; exact hLb_pos
          have hjc_le_rem : jc_hi ≤ Lc.length - jc_hi := by clear * - hrem_c hLb_len_ge1 hp4 hpq; omega
          have hmin_le_max : minSum Lc jc_hi ≤ maxSum Lc (Lc.length - jc_hi) :=
            le_trans (minSum_le_maxSum hLc_sp.1 hjc_le) (maxSum_mono Lc hjc_le_rem)
          have hLb_sum_eq : Lb.sum = Lb_m.sum := by rw [← Multiset.sum_coe, hLb_sp.2.1]
          clear * - hsum_bal hsp_c hmin_le_max hb2_up hLb_sum_eq hv4; omega
        · have hms_c : 2 * x ≤ maxSum Lc (Lc.length - jc_hi) := by
            rw [hrem_c]
            have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (q - 3))) (a := 2 * x)
              (fun y hy => hLc_2x y ((hLc_sp.2.2.2.2 y).mp (List.mem_of_mem_drop hy)))
            rw [List.length_drop, show Lc.length - (Lc.length - (q - 3)) = q - 3 by clear * - hrem_c hjc_le; omega] at h1
            have h2 : 1 * (2 * x) ≤ (q - 3) * (2 * x) := Nat.mul_le_mul_right _ (by clear * - hp4 hpq; omega)
            change 2 * x ≤ (Lc.drop (Lc.length - (q - 3))).sum
            clear * - h1 h2; omega
          clear * - hsum_bal hsp_c hms_c hb2_2x h2x_v hx4; omega
    exact m1_s5_window_b1 hd_eq hp4 hpq hB_sum hC_sum hB_card hB_ge2 hC_ge2 hB_le hC_le
      hv4 hvw hw5 hLb_sp.1 hLc_sp.1 hB_eq hC_eq hc2r hBC_pq hodd_ge2 hM2_d hM2_ge3 hsafe hU_lo hL_hi
  rcases exists_min_and_non_dvd hM2_ne hM2_ge3 hM2_gcd' with ⟨r_min, hr_M2, hr_le, x0, hx0_er, hndvd0⟩
  have hr_ge3 : 3 ≤ r_min := hM2_ge3 r_min hr_M2
  -- Case 1: r_min ∈ Cp and ∃ x ∈ Bp2, ¬ r_min ∣ x -> 1-1 split!
  by_cases hC1 : r_min ∈ Cp ∧ ∃ x ∈ Bp2, ¬ r_min ∣ x
  · rcases hC1 with ⟨hr_C, x, hx_B, hndvd⟩
    exact hrun {x} {r_min} (Bp2.erase x) (Cp.erase r_min)
      (by rw [Multiset.singleton_add, Multiset.cons_erase hx_B])
      (by rw [Multiset.singleton_add, Multiset.cons_erase hr_C]) (by simp)
      (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
      (Or.inl (by simp)) (Or.inl (by simp))
  · -- Case 2: r_min ∈ Bp2 and ∃ x ∈ Cp, ¬ r_min ∣ x -> 1-1 split!
    by_cases hC2 : r_min ∈ Bp2 ∧ ∃ x ∈ Cp, ¬ r_min ∣ x
    · rcases hC2 with ⟨hr_B, x, hx_C, hndvd⟩
      exact hrun {r_min} {x} (Bp2.erase r_min) (Cp.erase x)
        (by rw [Multiset.singleton_add, Multiset.cons_erase hr_B])
        (by rw [Multiset.singleton_add, Multiset.cons_erase hx_C]) (by simp)
        (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)))
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
        (Or.inl (by simp)) (Or.inl (by simp))
    · -- Case 3: either r_min ∈ Cp (all Bp2 divisible by r_min, r_min ∉ Bp2) OR r_min ∈ Bp2 (all Cp divisible by r_min, r_min ∉ Cp)!
      rcases Multiset.mem_add.mp hr_M2 with hr_B | hr_C
      · have hall_C : ∀ c ∈ Cp, r_min ∣ c := fun c hc => by
          by_contra hnd; exact hC2 ⟨hr_B, c, hc, hnd⟩
        have hr_not_C : r_min ∉ Cp := by
          intro hrC
          have hx0_M2 : x0 ∈ M2 := Multiset.mem_of_mem_erase hx0_er
          rcases Multiset.mem_add.mp hx0_M2 with hxB | hxC
          · exact hC1 ⟨hrC, x0, hxB, hndvd0⟩
          · exact hndvd0 (hall_C x0 hxC)
        have hx0_Bp2 : x0 ∈ Bp2.erase r_min := by
          have h1 : M2.erase r_min = Bp2.erase r_min + Cp := Multiset.erase_add_left_pos Cp hr_B
          rw [h1] at hx0_er
          rcases Multiset.mem_add.mp hx0_er with hxB | hxC
          · exact hxB
          · exact absurd (hall_C x0 hxC) hndvd0
        have hx0_gt : r_min < x0 := by
          have h1 := hr_le x0 (Multiset.mem_of_mem_erase hx0_er)
          have hne : x0 ≠ r_min := fun h => hndvd0 (h ▸ dvd_refl _)
          clear * - h1 hne; omega
        have hx0_ge4 : 4 ≤ x0 := by clear * - hr_ge3 hx0_gt; omega
        set Lb_m := (Bp2.erase r_min).erase x0
        have hBp2_eq : Bp2 = (r_min ::ₘ {x0}) + Lb_m := by
          dsimp only [Lb_m]; rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase hx0_Bp2, Multiset.cons_erase hr_B]
        by_cases hLb_pos : 1 ≤ Lb_m.card
        · have hx0_le : x0 ≤ w := hB_le x0 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx0_Bp2)))
          have hLb_ge_r : r_min ≤ Lb_m.sum := by
            have hne : Lb_m ≠ 0 := Multiset.card_pos.mp (by clear * - hLb_pos; omega)
            obtain ⟨b0, hb0⟩ := Multiset.exists_mem_of_ne_zero hne
            exact le_trans (hr_le b0 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb0)))))
              (Multiset.le_sum_of_mem hb0)
          exact hrun (r_min ::ₘ {x0}) 0 Lb_m Cp hBp2_eq (zero_add Cp).symm (by simp)
            (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd0
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))))
            (Or.inl (by simp)) (Or.inr (Or.inl ⟨hLb_pos, by simp; clear * - hx0_le hLb_ge_r; omega⟩))
        · have hLb0 : Lb_m = 0 := Multiset.card_eq_zero.mp (by clear * - hLb_pos; omega)
          have hBp2_only : Bp2 = r_min ::ₘ {x0} := by rw [hBp2_eq, hLb0, add_zero]
          by_cases hex_c : ∃ c ∈ Cp, ¬ x0 ∣ c
          · rcases hex_c with ⟨c, hc_Cp, hndvd_c⟩
            have hsafe_xc : NoDivPairIn M2 (({x0} : Multiset ℕ) + {c}) := by
              refine ⟨x0, c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)),
                Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)), fun g _ hgx hgc hgM => ?_⟩
              rcases Multiset.mem_add.mp hgM with hgB | hgC
              · rw [hBp2_only] at hgB
                rcases Multiset.mem_cons.mp hgB with rfl | hgB'
                · exact hndvd0 hgx
                · rw [Multiset.mem_singleton.mp hgB'] at hgc; exact hndvd_c hgc
              · exact hndvd0 (dvd_trans (hall_C g hgC) hgx)
            exact hrun {x0} {c} {r_min} (Cp.erase c)
              (by rw [hBp2_only]; simp only [← Multiset.singleton_add]; abel)
              (by rw [Multiset.singleton_add, Multiset.cons_erase hc_Cp]) (by simp)
              hsafe_xc (Or.inl (by simp)) (Or.inl (by simp))
          · push Not at hex_c
            have hCp_2x : ∀ c ∈ Cp, 2 * x0 ≤ c := fun c hc => by
              have hne : c ≠ x0 := fun h => hndvd0 (h ▸ hall_C c hc)
              have hc_pos : 0 < c := by have := hC_ge2 c (Multiset.mem_of_mem_erase hc); clear * - this; omega
              rcases hex_c c hc with ⟨k, rfl⟩
              have hk2 : 2 ≤ k := by
                by_contra hk; push Not at hk
                have : k = 0 ∨ k = 1 := by clear * - hk; omega
                rcases this with rfl | rfl; simp at hc_pos; exact hne (mul_one x0)
              have := Nat.mul_le_mul_left x0 hk2; clear * - this; omega
            have h2x_v : 2 * x0 ≤ v := by
              have hCp_ne : Cp ≠ 0 := Multiset.card_pos.mp (by
                have := congrArg Multiset.card hC_cons; simp at this; clear * - this hC_card; omega)
              obtain ⟨c0, hc0⟩ := Multiset.exists_mem_of_ne_zero hCp_ne
              exact le_trans (hCp_2x c0 hc0) (hC_le c0 (Multiset.mem_of_mem_erase hc0))
            exact hrun (r_min ::ₘ {x0}) 0 Lb_m Cp hBp2_eq (zero_add Cp).symm (by simp)
              (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd0
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))))
              (Or.inl (by simp))
              (Or.inr (Or.inr ⟨by rw [hLb0]; rfl, x0, hx0_ge4, by simp; clear * - hx0_gt; omega, h2x_v, hCp_2x⟩))
      · have hall_B : ∀ b ∈ Bp2, r_min ∣ b := fun b hb => by
          by_contra hnd; exact hC1 ⟨hr_C, b, hb, hnd⟩
        have hr_not_B : r_min ∉ Bp2 := by
          intro hrB
          have hx0_M2 : x0 ∈ M2 := Multiset.mem_of_mem_erase hx0_er
          rcases Multiset.mem_add.mp hx0_M2 with hxB | hxC
          · exact hndvd0 (hall_B x0 hxB)
          · exact hC2 ⟨hrB, x0, hxC, hndvd0⟩
        have hx0_Cp : x0 ∈ Cp.erase r_min := by
          have h1 : M2.erase r_min = Bp2 + Cp.erase r_min := Multiset.erase_add_right_pos Bp2 hr_C
          rw [h1] at hx0_er
          rcases Multiset.mem_add.mp hx0_er with hxB | hxC
          · exact absurd (hall_B x0 hxB) hndvd0
          · exact hxC
        have hBp2_2r : ∀ b ∈ Bp2, 2 * r_min ≤ b := fun b hb => by
          have hne : b ≠ r_min := fun h => hr_not_B (h ▸ hb)
          have hb_pos : 0 < b := by have := hM2_ge3 b (Multiset.mem_add.mpr (Or.inl hb)); clear * - this; omega
          rcases hall_B b hb with ⟨k, rfl⟩
          have hk2 : 2 ≤ k := by
            by_contra hk; push Not at hk
            have : k = 0 ∨ k = 1 := by clear * - hk; omega
            rcases this with rfl | rfl; simp at hb_pos; exact hne (mul_one r_min)
          have := Nat.mul_le_mul_left r_min hk2; clear * - this; omega
        have hx0_le_v : x0 ≤ v := hC_le x0 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx0_Cp))
        exact hrun 0 (r_min ::ₘ {x0}) Bp2 ((Cp.erase r_min).erase x0)
          (zero_add Bp2).symm
          (by rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase hx0_Cp, Multiset.cons_erase hr_C])
          (by simp)
          (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd0
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))))
          (Or.inr ⟨r_min, hr_ge3, hBp2_2r, by simp; clear * - hx0_le_v; omega⟩)
          (Or.inl (by simp))

/-- Section 5B (`2 ∈ C.erase v`, `4 ≤ v < w`, `M.count 2 = 1, M2.gcd = 1`):
    100% analytically proved window bounds `hU_lo` and `hL_hi` with ZERO exceptions! -/

private lemma h3_s3_vge4_c2eq1_c2 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card) (hC_card : 4 ≤ C.card)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwB : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w) (hvC : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v < w)
    (h2_Cp : 2 ∈ C.erase v) (hc2_eq1 : ((B.erase w) + (C.erase v)).count 2 = 1)
    (hM2_gcd : (((B.erase w) + (C.erase v)).erase 2).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw5 : 5 ≤ w := by clear * - hv4 hvw; omega
  set Bp := B.erase w; set Cp := C.erase v; set Cp2 := Cp.erase 2; set M2 := Bp + Cp2
  have hB_cons : B = w ::ₘ Bp := (Multiset.cons_erase hwB).symm
  have hC_cons : C = v ::ₘ (2 ::ₘ Cp2) := by rw [Multiset.cons_erase h2_Cp, Multiset.cons_erase hvC]
  have hM2_eq : ((B.erase w) + (C.erase v)).erase 2 = M2 := by
    rw [Multiset.erase_add_right_pos _ h2_Cp]
  have hM2_gcd' : M2.gcd = 1 := hM2_eq ▸ hM2_gcd
  have hM2_ge3 : ∀ z ∈ M2, 3 ≤ z := fun z hz => by
    have hz_in : z ∈ Bp + Cp := Multiset.mem_of_le (Multiset.erase_le 2 _) (hM2_eq.symm ▸ hz)
    have hz2 : 2 ≤ z := by
      rcases Multiset.mem_add.mp hz_in with h | h
      · exact hB_ge2 z (Multiset.mem_of_mem_erase h)
      · exact hC_ge2 z (Multiset.mem_of_mem_erase h)
    have hne2 : z ≠ 2 := by
      intro heq; subst heq
      have hpos := Multiset.count_pos.mpr (hM2_eq.symm ▸ hz)
      rw [Multiset.count_erase_self, hc2_eq1] at hpos; omega
    clear * - hz2 hne2; omega
  have hM2_ne : M2 ≠ 0 := by
    have hBp_c : 3 ≤ Bp.card := by
      have := congrArg Multiset.card hB_cons; simp at this; clear * - this hB_card; omega
    exact Multiset.card_pos.mp (by rw [Multiset.card_add]; clear * - hBp_c; omega)
  have hrun : ∀ (b2r c2r Lb_m Lc_m : Multiset ℕ),
      Bp = b2r + Lb_m → Cp2 = c2r + Lc_m → b2r.card + c2r.card = 2 →
      NoDivPairIn M2 (b2r + c2r) →
      (c2r.card ≤ 1 ∨ (∃ r, 3 ≤ r ∧ (∀ b ∈ Lb_m, 2 * r ≤ b) ∧ c2r.sum ≤ v + r)) →
      (b2r.card ≤ 1 ∨ (6 ≤ v ∧ b2r.sum ≤ w + Lb_m.sum)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro b2r c2r Lb_m Lc_m hBp_eq hCp2_eq hc2r hsafe hU_cond hL_cond
    have hLb_sp := multiset_sort_spec Lb_m; set Lb := Lb_m.sort (· ≤ ·)
    have hLc_sp := multiset_sort_spec Lc_m; set Lc := Lc_m.sort (· ≤ ·)
    have hB_eq : B = w ::ₘ (b2r + (Lb : Multiset ℕ)) := by rw [hB_cons, hBp_eq, hLb_sp.2.1]
    have hC_eq : C = v ::ₘ (2 ::ₘ (c2r + (Lc : Multiset ℕ))) := by rw [hC_cons, hCp2_eq, hLc_sp.2.1]
    have hM2_d : M2 = (b2r + c2r) + (Lb : Multiset ℕ) + (Lc : Multiset ℕ) := by
      dsimp only [M2]; rw [hBp_eq, hCp2_eq, hLb_sp.2.1, hLc_sp.2.1]; abel
    have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx =>
      hM2_ge3 x (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
    have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy =>
      hM2_ge3 y (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))
    have hb2r_ge3 : ∀ x ∈ b2r, 3 ≤ x := fun x hx =>
      hM2_ge3 x (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx))))))
    have hc2r_ge3 : ∀ y ∈ c2r, 3 ≤ y := fun y hy =>
      hM2_ge3 y (by rw [hM2_d]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy))))))
    have hb2r_le : ∀ x ∈ b2r, x ≤ w := fun x hx =>
      hB_le x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hc2r_le : ∀ y ∈ c2r, y ≤ v := fun y hy =>
      hC_le y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
    have hlen_tot : Lb.length + Lc.length = p + q - 5 := by
      have h1 : B.card = 1 + (b2r.card + Lb.length) := by
        rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
      have h2 : C.card = 2 + (c2r.card + Lc.length) := by
        rw [hC_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
      clear * - hBC_pq h1 h2 hc2r hp4 hpq; omega
    have hLb_len_ge1 : 1 ≤ Lb.length := by
      have h1 : B.card = 1 + (b2r.card + Lb.length) := by
        rw [hB_eq, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; omega
      clear * - h1 hB_card hc2r; omega
    have hsum_bal : w + b2r.sum + Lb.sum = v + 2 + c2r.sum + Lc.sum := by
      have h1 : B.sum = w + b2r.sum + Lb.sum := by
        rw [hB_eq, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe]; omega
      have h2 : C.sum = v + 2 + c2r.sum + Lc.sum := by
        rw [hC_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe]; omega
      clear * - hB_sum hC_sum h1 h2; omega
    have hU_lo : 2 - (v : ℤ) ≤ (2 : ℤ) +
        (maxSum Lc (p - 2 - ((p - 2) - Lc.length)) : ℤ) - (minSum Lb ((p - 2) - Lc.length) : ℤ) := by
      by_cases hLc_big : p - 2 ≤ Lc.length
      · have hk0 : (p - 2) - Lc.length = 0 := by clear * - hLc_big; omega
        rw [hk0, Nat.sub_zero, show minSum Lb 0 = 0 by simp [minSum]]; clear * - hv4; omega
      · push Not at hLc_big
        set k_lo := (p - 2) - Lc.length
        have hjk : p - 2 - k_lo = Lc.length := by clear * - hLc_big; omega
        rw [hjk, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
        have hk_le : k_lo ≤ Lb.length := by clear * - hlen_tot hp4 hpq; omega
        have hrem_c : Lb.length - k_lo = q - 3 := by clear * - hlen_tot hLc_big hp4 hpq; omega
        have hsp_b : minSum Lb k_lo + maxSum Lb (Lb.length - k_lo) = Lb.sum := by
          have h2 : (Lb.take k_lo).sum + (Lb.drop k_lo).sum = Lb.sum := by rw [← List.sum_append, List.take_append_drop]
          have h3 : Lb.drop k_lo = Lb.drop (Lb.length - (Lb.length - k_lo)) := by congr 1; clear * - hk_le; omega
          change (Lb.take k_lo).sum + (Lb.drop (Lb.length - (Lb.length - k_lo))).sum = Lb.sum
          rw [← h3]; exact h2
        rcases hU_cond with hc2_le1 | ⟨r, hr3, hLb_2r, hc2_up⟩
        · have hms_b : 3 ≤ maxSum Lb (Lb.length - k_lo) := by
            rw [hrem_c]
            have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (q - 3))) (a := 3)
              (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
            rw [List.length_drop, show Lb.length - (Lb.length - (q - 3)) = q - 3 by clear * - hrem_c hk_le; omega] at h1
            change 3 ≤ (Lb.drop (Lb.length - (q - 3))).sum
            clear * - h1 hp4 hpq; omega
          have hb_lo : 3 ≤ b2r.sum := by
            have := multiset_sum_ge_mul_card hb2r_ge3; clear * - this hc2r hc2_le1; omega
          have hc_hi : c2r.sum ≤ v :=
            le_trans (multiset_sum_le_mul_card hc2r_le) (by simpa using Nat.mul_le_mul_right v hc2_le1)
          clear * - hsum_bal hsp_b hms_b hb_lo hc_hi hv4 hvw; omega
        · have hms_b : 2 * r ≤ maxSum Lb (Lb.length - k_lo) := by
            rw [hrem_c]
            have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (q - 3))) (a := 2 * r)
              (fun x hx => hLb_2r x ((hLb_sp.2.2.2.2 x).mp (List.mem_of_mem_drop hx)))
            rw [List.length_drop, show Lb.length - (Lb.length - (q - 3)) = q - 3 by clear * - hrem_c hk_le; omega] at h1
            have h2 : 1 * (2 * r) ≤ (q - 3) * (2 * r) := Nat.mul_le_mul_right _ (by clear * - hp4 hpq; omega)
            change 2 * r ≤ (Lb.drop (Lb.length - (q - 3))).sum
            clear * - h1 h2; omega
          clear * - hsum_bal hsp_b hms_b hc2_up hr3 hvw; omega
    have hL_hi : (2 : ℤ) +
        (minSum Lc (p - 2 - min Lb.length (p - 2)) : ℤ) - (maxSum Lb (min Lb.length (p - 2)) : ℤ) ≤ (w : ℤ) - 2 := by
      by_cases hLb_big : p - 2 ≤ Lb.length
      · rw [Nat.min_eq_right hLb_big, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum]]
        have hms : (p - 2) * 3 ≤ maxSum Lb (p - 2) := by
          have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (p - 2))) (a := 3)
            (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
          rw [List.length_drop, show Lb.length - (Lb.length - (p - 2)) = p - 2 by clear * - hLb_big; omega] at h1
          exact h1
        clear * - hms hp4 hw5; omega
      · push Not at hLb_big
        rw [Nat.min_eq_left (le_of_lt hLb_big), show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
        set jc_hi := p - 2 - Lb.length
        have hjc_le : jc_hi ≤ Lc.length := by clear * - hlen_tot hp4 hpq; omega
        have hrem_c : Lc.length - jc_hi = q - 3 := by clear * - hlen_tot hLb_big hp4 hpq; omega
        have hsp_c : minSum Lc jc_hi + maxSum Lc (Lc.length - jc_hi) = Lc.sum := by
          have h2 : (Lc.take jc_hi).sum + (Lc.drop jc_hi).sum = Lc.sum := by rw [← List.sum_append, List.take_append_drop]
          have h3 : Lc.drop jc_hi = Lc.drop (Lc.length - (Lc.length - jc_hi)) := by congr 1; clear * - hjc_le; omega
          change (Lc.take jc_hi).sum + (Lc.drop (Lc.length - (Lc.length - jc_hi))).sum = Lc.sum
          rw [← h3]; exact h2
        have hjc_le_rem : jc_hi ≤ Lc.length - jc_hi := by clear * - hrem_c hLb_len_ge1 hp4 hpq; omega
        have hmin_le_max : minSum Lc jc_hi ≤ maxSum Lc (Lc.length - jc_hi) :=
          le_trans (minSum_le_maxSum hLc_sp.1 hjc_le) (maxSum_mono Lc hjc_le_rem)
        rcases hL_cond with hb2_le1 | ⟨hv6, hb2_up⟩
        · have hb_hi : b2r.sum ≤ w :=
            le_trans (multiset_sum_le_mul_card hb2r_le) (by simpa using Nat.mul_le_mul_right w hb2_le1)
          have hc_lo : 3 ≤ c2r.sum := by
            have := multiset_sum_ge_mul_card hc2r_ge3; clear * - this hc2r hb2_le1; omega
          have hLb_s : 3 ≤ Lb.sum := by
            have := list_length_mul_le_sum hLb_ge3; clear * - this hLb_len_ge1; omega
          clear * - hsum_bal hsp_c hmin_le_max hb_hi hc_lo hLb_s hv4 hvw hw5; omega
        · have hLb_sum_eq : Lb.sum = Lb_m.sum := by rw [← Multiset.sum_coe, hLb_sp.2.1]
          clear * - hsum_bal hsp_c hmin_le_max hb2_up hLb_sum_eq hv6; omega
    exact m1_s5_window_c1 hd_eq hp4 hpq hB_sum hC_sum hB_card hB_ge2 hC_ge2 hB_le hC_le
      hv4 hvw hLb_sp.1 hLc_sp.1 hB_eq hC_eq hc2r hBC_pq hM2_d hM2_ge3 hsafe hU_lo hL_hi
  rcases exists_min_and_non_dvd hM2_ne hM2_ge3 hM2_gcd' with ⟨r_min, hr_M2, hr_le, x0, hx0_er, hndvd0⟩
  have hr_ge3 : 3 ≤ r_min := hM2_ge3 r_min hr_M2
  by_cases hC1 : r_min ∈ Cp2 ∧ ∃ x ∈ Bp, ¬ r_min ∣ x
  · rcases hC1 with ⟨hr_C, x, hx_B, hndvd⟩
    exact hrun {x} {r_min} (Bp.erase x) (Cp2.erase r_min)
      (by rw [Multiset.singleton_add, Multiset.cons_erase hx_B])
      (by rw [Multiset.singleton_add, Multiset.cons_erase hr_C]) (by simp)
      (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
      (Or.inl (by simp)) (Or.inl (by simp))
  · by_cases hC2 : r_min ∈ Bp ∧ ∃ x ∈ Cp2, ¬ r_min ∣ x
    · rcases hC2 with ⟨hr_B, x, hx_C, hndvd⟩
      exact hrun {r_min} {x} (Bp.erase r_min) (Cp2.erase x)
        (by rw [Multiset.singleton_add, Multiset.cons_erase hr_B])
        (by rw [Multiset.singleton_add, Multiset.cons_erase hx_C]) (by simp)
        (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)))
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
        (Or.inl (by simp)) (Or.inl (by simp))
    · rcases Multiset.mem_add.mp hr_M2 with hr_B | hr_C
      · have hall_C : ∀ c ∈ Cp2, r_min ∣ c := fun c hc => by by_contra hnd; exact hC2 ⟨hr_B, c, hc, hnd⟩
        have hr_not_C : r_min ∉ Cp2 := by
          intro hrC
          rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase hx0_er) with hxB | hxC
          · exact hC1 ⟨hrC, x0, hxB, hndvd0⟩
          · exact hndvd0 (hall_C x0 hxC)
        have hx0_Bp : x0 ∈ Bp.erase r_min := by
          have h1 : M2.erase r_min = Bp.erase r_min + Cp2 := Multiset.erase_add_left_pos Cp2 hr_B
          rw [h1] at hx0_er
          rcases Multiset.mem_add.mp hx0_er with hxB | hxC
          · exact hxB
          · exact absurd (hall_C x0 hxC) hndvd0
        set Lb_m := (Bp.erase r_min).erase x0
        have hBp_eq : Bp = (r_min ::ₘ {x0}) + Lb_m := by
          dsimp only [Lb_m]; rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase hx0_Bp, Multiset.cons_erase hr_B]
        have hLb_pos : 1 ≤ Lb_m.card := by
          have h1 : B.card = 1 + (2 + Lb_m.card) := by
            rw [hB_cons, hBp_eq, Multiset.card_cons, Multiset.card_add, Multiset.card_cons, Multiset.card_singleton]; omega
          clear * - h1 hB_card; omega
        have hx0_le : x0 ≤ w := hB_le x0 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx0_Bp))
        have hLb_ge_r : r_min ≤ Lb_m.sum := by
          have hne : Lb_m ≠ 0 := Multiset.card_pos.mp (by clear * - hLb_pos; omega)
          obtain ⟨b0, hb0⟩ := Multiset.exists_mem_of_ne_zero hne
          exact le_trans (hr_le b0 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb0)))))
            (Multiset.le_sum_of_mem hb0)
        have hv6 : 6 ≤ v := by
          have hCp2_ne : Cp2 ≠ 0 := Multiset.card_pos.mp (by
            have := congrArg Multiset.card hC_cons; simp at this; clear * - this hC_card; omega)
          obtain ⟨c0, hc0⟩ := Multiset.exists_mem_of_ne_zero hCp2_ne
          have hne : c0 ≠ r_min := fun h => hr_not_C (h ▸ hc0)
          have hc0_pos : 0 < c0 := by have := hM2_ge3 c0 (Multiset.mem_add.mpr (Or.inr hc0)); clear * - this; omega
          rcases hall_C c0 hc0 with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            by_contra hklt; push Not at hklt
            have : k = 0 ∨ k = 1 := by clear * - hklt; omega
            rcases this with rfl | rfl; simp at hk; omega; rw [mul_one] at hk; exact hne hk
          have hc0_ge : 2 * r_min ≤ c0 := by rw [hk]; have := Nat.mul_le_mul_left r_min hk2; clear * - this; omega
          have hc0_le : c0 ≤ v := hC_le c0 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc0))
          clear * - hc0_ge hc0_le hr_ge3; omega
        exact hrun (r_min ::ₘ {x0}) 0 Lb_m Cp2 hBp_eq (zero_add Cp2).symm (by simp)
          (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd0
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))))
          (Or.inl (by simp)) (Or.inr ⟨hv6, by simp; clear * - hx0_le hLb_ge_r; omega⟩)
      · have hall_B : ∀ b ∈ Bp, r_min ∣ b := fun b hb => by by_contra hnd; exact hC1 ⟨hr_C, b, hb, hnd⟩
        have hr_not_B : r_min ∉ Bp := by
          intro hrB
          rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase hx0_er) with hxB | hxC
          · exact hndvd0 (hall_B x0 hxB)
          · exact hC2 ⟨hrB, x0, hxC, hndvd0⟩
        have hx0_Cp2 : x0 ∈ Cp2.erase r_min := by
          have h1 : M2.erase r_min = Bp + Cp2.erase r_min := Multiset.erase_add_right_pos Bp hr_C
          rw [h1] at hx0_er
          rcases Multiset.mem_add.mp hx0_er with hxB | hxC
          · exact absurd (hall_B x0 hxB) hndvd0
          · exact hxC
        have hBp_2r : ∀ b ∈ Bp, 2 * r_min ≤ b := fun b hb => by
          have hne : b ≠ r_min := fun h => hr_not_B (h ▸ hb)
          have hb_pos : 0 < b := by have := hM2_ge3 b (Multiset.mem_add.mpr (Or.inl hb)); clear * - this; omega
          rcases hall_B b hb with ⟨k, rfl⟩
          have hk2 : 2 ≤ k := by
            by_contra hk; push Not at hk
            have : k = 0 ∨ k = 1 := by clear * - hk; omega
            rcases this with rfl | rfl; simp at hb_pos; exact hne (mul_one r_min)
          have := Nat.mul_le_mul_left r_min hk2; clear * - this; omega
        have hx0_le_v : x0 ≤ v := hC_le x0 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx0_Cp2)))
        exact hrun 0 (r_min ::ₘ {x0}) Bp ((Cp2.erase r_min).erase x0)
          (zero_add Bp).symm
          (by rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase hx0_Cp2, Multiset.cons_erase hr_C])
          (by simp)
          (noDivPairIn_of_min_non_dvd (by clear * - hr_ge3; omega) hr_le hndvd0
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))))
          (Or.inr ⟨r_min, hr_ge3, hBp_2r, by simp; clear * - hx0_le_v; omega⟩)
          (Or.inl (by simp))

private lemma h3_s3_vge4_c2eq1 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_card : 4 ≤ B.card) (hC_card : 4 ≤ C.card)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwB : w ∈ B) (hB_le : ∀ x ∈ B, x ≤ w) (hvC : v ∈ C) (hC_le : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw5 : 5 ≤ w)
    (hc2_eq1 : ((B.erase w) + (C.erase v)).count 2 = 1)
    (hodd_ge2 : 2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card)
    (hM2_gcd : (((B.erase w) + (C.erase v)).erase 2).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h2_mem : 2 ∈ B.erase w + C.erase v := Multiset.count_pos.mp (by clear * - hc2_eq1; omega)
  rcases Multiset.mem_add.mp h2_mem with h2B | h2C
  · exact h3_s3_vge4_c2eq1_b2 hd_eq hp4 hpq hB_sum hC_sum hB_card hC_card hBC_pq
      hB_ge2 hC_ge2 hwB hB_le hvC hC_le hv4 hvw hw5 h2B hc2_eq1 hodd_ge2 hM2_gcd
  · rcases eq_or_lt_of_le hvw with rfl | hlt
    · exact realizable_swap_bc (h3_s3_vge4_c2eq1_b2 hd_eq hp4 hpq hC_sum hB_sum hC_card hB_card
        (by rw [add_comm]; exact hBC_pq) hC_ge2 hB_ge2 hvC hC_le hwB hB_le hv4 le_rfl hw5 h2C
        (by rw [add_comm]; exact hc2_eq1) (by rw [add_comm]; exact hodd_ge2) (by rw [add_comm]; exact hM2_gcd))
    · exact h3_s3_vge4_c2eq1_c2 hd_eq hp4 hpq hB_sum hC_sum hB_card hC_card hBC_pq
        hB_ge2 hC_ge2 hwB hB_le hvC hC_le hv4 hlt h2C hc2_eq1 hM2_gcd

private lemma proof_H3 :
    root_H3 := by
  intro d p q s w v B C hp4 hpq hd_eq hB_sum hC_sum
    hB4 hC4 hBC_pq hB2 hC2 hwB hB_le hvC hC_le hv4 hvw hw5 hc2_1 hodd2 hM2_gcd
  exact h3_s3_vge4_c2eq1 hd_eq hp4 hpq hB_sum hC_sum hB4 hC4 hBC_pq
    hB2 hC2 hwB hB_le hvC hC_le hv4 hvw hw5 hc2_1 hodd2 hM2_gcd

private lemma root_main :
    root_H1 → root_H2 → root_H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 d p q s w v B C hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvC hvmax hv4 hvw hodd2 hc2_or
  have h2_mem_or : 2 ∈ B ∨ 2 ∈ C := by
    have h2M : 2 ∈ B.erase w + C.erase v := by
      rcases hc2_or with h2 | ⟨h1', _⟩
      · exact Multiset.count_pos.mp (by omega)
      · exact Multiset.count_pos.mp (by omega)
    rcases Multiset.mem_add.mp h2M with h | h
    · exact Or.inl (Multiset.mem_of_mem_erase h)
    · exact Or.inr (Multiset.mem_of_mem_erase h)
  by_cases hw4 : w = 4
  · have hv_eq : v = 4 := by omega
    subst hw4; subst hv_eq
    exact h1 d p q s 4 B C hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
      hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvC hvmax le_rfl hodd2 (Or.inl ⟨rfl, h2_mem_or⟩)
  · have hw5 : 5 ≤ w := by omega
    rcases hc2_or with hc2_2 | ⟨hc2_1, hM2_gcd⟩
    · rcases eq_or_lt_of_le hvw with rfl | hlt
      · exact h1 d p q s v B C hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvC hvmax hv4 hodd2 (Or.inr ⟨hw5, hc2_2⟩)
      · exact h2 d p q s w v B C hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvC hvmax hv4 hlt hc2_2 hodd2
    · exact h3 d p q s w v B C hp4 hpq hpq_s hB_sum hC_sum
        hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvC hvmax hv4 hvw hw5 hc2_1 hodd2 hM2_gcd

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 :=
  root_main proof_H1 proof_H2 proof_H3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3.solution_impl
