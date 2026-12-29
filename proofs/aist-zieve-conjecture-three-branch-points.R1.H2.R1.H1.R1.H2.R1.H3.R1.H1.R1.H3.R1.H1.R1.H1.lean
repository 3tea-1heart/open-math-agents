import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Proof of H1.R1.H1 (w = 3 or m >= 2 with p = 3)
-- Credit: @pokemonlover1234
--
-- Closes all small-parameter boundary cases of H1:
-- (1) w = 3 (B, C subset {2, 3}): B = C via c2k_of_eq_list + universal_multiTree;
-- B != C forced to t = 1, c2 = 1, b2 = 4, closed via 1-shot glue_2edge_multiTree.
-- (2) m = gcd(B\{w} + C\{v}) >= 2 and p = 3: unpacks B = (r + m*b0) :: m*B0,
-- C = (r + m*c0) :: m*C0 with Coprime(r, m) and dispatches to part2A_p3 (no 1 in B0 + C0)
-- and part2B_p3 (1 in B0 or 1 in C0).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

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

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

/-- Decompose a multiset supported on `{2, 3}` into replicates. -/
private lemma multiset_eq_23 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m = Multiset.replicate (m.count 2) 2 + Multiset.replicate (m.count 3) 3 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h2 : x = 2
  · subst h2; simp
  · by_cases h3 : x = 3
    · subst h3; simp
    · simp only [Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
      rw [Multiset.count_eq_zero]
      intro hmem
      have := hge2 x hmem; have := hle3 x hmem; omega

/-- Helper: split `Multiset.replicate n x` into cardinality `k` and `n - k` when `k ≤ n`. -/
private lemma replicate_split_card (n k x : ℕ) (hk : k ≤ n) :
    Multiset.replicate n x = Multiset.replicate k x + Multiset.replicate (n - k) x := by
  rw [← Multiset.replicate_add, Nat.add_sub_of_le hk]

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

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

/-- Constant-list sum helper: if `∀ x ∈ L, x = c`, then `L.sum = L.length * c`. -/
private lemma list_sum_eq_mul_of_all_eq {L : List ℕ} {c : ℕ} (h : ∀ x ∈ L, x = c) :
    L.sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    omega

/-- `minSum` of a constant list `L` equals `k * c`. -/
private lemma minSum_of_all_eq {L : List ℕ} {c k : ℕ} (h : ∀ x ∈ L, x = c) (hk : k ≤ L.length) :
    minSum L k = k * c := by
  rw [minSum, list_sum_eq_mul_of_all_eq (fun x hx => h x (List.mem_of_mem_take hx)),
    List.length_take_of_le hk]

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

/-- One `lift_opA` step on a marked-edge multi-tree increases both marked degrees by `1`. -/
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

/-- Iterated `lift_opA` lifts `(w, v)` to `(w + t, v + t)` on `d + t` darts. -/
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
-- Section 1: General arithmetic, multiset, and gluing helpers
-- ============================================================================

private lemma multiset_map_mul_sum (M : Multiset ℕ) (m : ℕ) :
    (M.map (m * ·)).sum = m * M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

private lemma coprime_of_dvd_coprime {g a m : ℕ} (hg : g ∣ a) (hcop : Nat.Coprime a m) :
    Nat.Coprime g m :=
  hcop.coprime_dvd_left hg

private lemma coprime_mod_eq {a r m : ℕ} (hmod : a % m = r) (hcop : Nat.Coprime r m) :
    Nat.Coprime a m := by
  have h1 : a = m * (a / m) + r := by
    have := Nat.div_add_mod a m
    omega
  rw [h1, add_comm, Nat.coprime_add_mul_left_left]
  exact hcop

private lemma coprime_natAbs_sub_mod {w v r m : ℕ} (hm : 2 ≤ m) (hr : r < m)
    (hcop : Nat.Coprime r m) (hw : w % m = r) (hv : m ∣ v) :
    w ≠ v ∧ Nat.Coprime (Int.natAbs ((w : ℤ) - (v : ℤ))) m := by
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.coprime_zero_left] at hcop
    omega
  rcases hv with ⟨kv, rfl⟩
  have hqw : w = m * (w / m) + r := by
    have := Nat.div_add_mod w m
    omega
  have hne : w ≠ m * kv := by
    intro heq
    have hmod0 : w % m = 0 := by rw [heq, Nat.mul_mod_right]
    omega
  refine ⟨hne, ?_⟩
  by_cases hle : m * kv ≤ w
  · have habs : Int.natAbs ((w : ℤ) - ((m * kv : ℕ) : ℤ)) = w - m * kv := by omega
    rw [habs]
    have hsub_mod : (w - m * kv) % m = r := by
      have hk : kv ≤ w / m := by
        by_contra hgt
        have h1 : m * (w / m + 1) ≤ m * kv := Nat.mul_le_mul_left m (by omega)
        have h2 : m * (w / m + 1) = m * (w / m) + m := by ring
        omega
      have heq : w - m * kv = m * (w / m - kv) + r := by
        have h1 : m * (w / m - kv) + m * kv = m * (w / m) := by
          rw [← mul_add, Nat.sub_add_cancel hk]
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    exact coprime_mod_eq hsub_mod hcop
  · have habs : Int.natAbs ((w : ℤ) - ((m * kv : ℕ) : ℤ)) = m * kv - w := by omega
    rw [habs]
    have hk : w / m + 1 ≤ kv := by
      by_contra hlt
      have : kv ≤ w / m := by omega
      have : m * kv ≤ m * (w / m) := Nat.mul_le_mul_left m this
      omega
    have heq : m * kv - w = m * (kv - (w / m + 1)) + (m - r) := by
      have h1 : m * (kv - (w / m + 1)) + m * (w / m + 1) = m * kv := by
        rw [← mul_add, Nat.sub_add_cancel hk]
      have h2 : m * (w / m + 1) = m * (w / m) + m := by ring
      omega
    have hsub_mod : (m * kv - w) % m = m - r := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hcop_mr : Nat.Coprime (m - r) m := by
      have h1 : (m - r) + r = m := by omega
      have h2 : Nat.gcd (m - r) m = Nat.gcd r m := by
        have hg1 : Nat.gcd (m - r) m ∣ r := by
          have hd1 : Nat.gcd (m - r) m ∣ (m - r) := Nat.gcd_dvd_left _ _
          have hd2 : Nat.gcd (m - r) m ∣ m := Nat.gcd_dvd_right _ _
          have hsub : m - (m - r) = r := by omega
          have hd3 : Nat.gcd (m - r) m ∣ m - (m - r) := Nat.dvd_sub hd2 hd1
          rwa [hsub] at hd3
        have hg2 : Nat.gcd r m ∣ (m - r) := by
          exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        exact Nat.dvd_antisymm
          (Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd hg2 (Nat.gcd_dvd_right _ _))
      exact h2.trans hcop
    exact coprime_mod_eq hsub_mod hcop_mr

/-- Unconditional `HasMultiTree` when `wT ≡ vT ≡ r (mod m)` with `Nat.Coprime r m`, `2 ≤ m`. -/
private lemma hasMultiTree_of_coprime_m {dT m r wT vT : ℕ} {BT0 CT0 : Multiset ℕ}
    (hm : 2 ≤ m) (hcop : Nat.Coprime r m)
    (hw1 : 1 ≤ wT) (hwm : wT % m = r)
    (hv1 : 1 ≤ vT)
    (hB0 : ∀ x ∈ BT0, 1 ≤ x) (hC0 : ∀ y ∈ CT0, 1 ≤ y)
    (hBsum : wT + m * BT0.sum = dT) (hCsum : vT + m * CT0.sum = dT) :
    HasMultiTree dT (wT ::ₘ BT0.map (m * ·)) (vT ::ₘ CT0.map (m * ·)) := by
  let b := wT ::ₘ BT0.map (m * ·)
  let c := vT ::ₘ CT0.map (m * ·)
  have hb_sum : b.sum = dT := by
    simp [b, multiset_map_mul_sum, hBsum]
  have hc_sum : c.sum = dT := by
    simp [c, multiset_map_mul_sum, hCsum]
  have hb_pos : ∀ x ∈ b, 0 < x := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rcases Multiset.mem_map.mp hx' with ⟨u, hu, rfl⟩
      have hu1 := hB0 u hu
      nlinarith only [hm, hu1]
  have hc_pos : ∀ y ∈ c, 0 < y := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · rcases Multiset.mem_map.mp hy' with ⟨u, hu, rfl⟩
      have hu1 := hC0 u hu
      nlinarith only [hm, hu1]
  let g := (b + c).gcd
  have hg_wT : g ∣ wT := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
  have hg_vT : g ∣ vT := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
  have hg_cop : Nat.Coprime g m := coprime_of_dvd_coprime hg_wT (coprime_mod_eq hwm hcop)
  have hgw : g ≤ wT := dvd_le_of_pos (by clear * - hw1; omega) hg_wT
  have hgv : g ≤ vT := dvd_le_of_pos (by clear * - hv1; omega) hg_vT
  have hB_ge : ∀ x ∈ BT0.map (m * ·), 2 * g ≤ x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hgd : g ∣ m * u :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
    have hgu : g ∣ u := hg_cop.dvd_of_dvd_mul_left hgd
    have hgle : g ≤ u := dvd_le_of_pos (by have := hB0 u hu; clear * - this; omega) hgu
    nlinarith only [hm, hgle]
  have hC_ge : ∀ y ∈ CT0.map (m * ·), 2 * g ≤ y := by
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
    have hgd : g ∣ m * u :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
    have hgu : g ∣ u := hg_cop.dvd_of_dvd_mul_left hgd
    have hgle : g ≤ u := dvd_le_of_pos (by have := hC0 u hu; clear * - this; omega) hgu
    nlinarith only [hm, hgle]
  have hB_sum_ge : BT0.card * (2 * g) ≤ (BT0.map (m * ·)).sum := by
    have := multiset_sum_ge_mul_card hB_ge
    simpa using this
  have hC_sum_ge : CT0.card * (2 * g) ≤ (CT0.map (m * ·)).sum := by
    have := multiset_sum_ge_mul_card hC_ge
    simpa using this
  have hgcd_le : g * (b.card + c.card - 1) ≤ dT := by
    have hbc_card : b.card + c.card - 1 = BT0.card + CT0.card + 1 := by
      simp [b, c]; omega
    rw [hbc_card]
    have h2d : 2 * dT = wT + (BT0.map (m * ·)).sum + vT + (CT0.map (m * ·)).sum := by
      have h1 : (BT0.map (m * ·)).sum = m * BT0.sum := multiset_map_mul_sum BT0 m
      have h2 : (CT0.map (m * ·)).sum = m * CT0.sum := multiset_map_mul_sum CT0 m
      clear * - hBsum hCsum h1 h2; omega
    nlinarith only [h2d, hgw, hgv, hB_sum_ge, hC_sum_ge]
  exact universal_multiTree (b.card + c.card) rfl Multiset.cons_ne_zero
    Multiset.cons_ne_zero hb_pos hc_pos hb_sum hc_sum hgcd_le

/-- Unconditional `HasMultiTreeEdgeAt` on `T₂` when `Nat.Coprime |w2 - v2| m` and `w2 ≠ v2`. -/
private lemma hasMultiTreeEdgeAt_of_coprime_m {d2 m w2 v2 vT : ℕ} {BT2 CT2_rem : Multiset ℕ}
    (hm : 2 ≤ m)
    (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2) (hne : w2 ≠ v2)
    (hcop : Nat.Coprime (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) m)
    (hBT2_ne : BT2 ≠ 0) (hvT : 1 ≤ vT)
    (hB0 : ∀ x ∈ BT2, 1 ≤ x) (hC0 : ∀ y ∈ CT2_rem, 1 ≤ y)
    (hBsum : w2 + m * BT2.sum = d2) (hCsum : v2 + vT + m * CT2_rem.sum = d2) :
    HasMultiTreeEdgeAt d2 (w2 ::ₘ BT2.map (m * ·)) (v2 ::ₘ vT ::ₘ CT2_rem.map (m * ·)) w2 v2 := by
  let br := BT2.map (m * ·)
  let cr := vT ::ₘ CT2_rem.map (m * ·)
  have hbr_ne : br ≠ 0 := by
    intro h0
    apply hBT2_ne
    have := congrArg Multiset.card h0
    simp [br] at this
    exact this
  have hcr_ne : cr ≠ 0 := Multiset.cons_ne_zero
  have hbr_pos : ∀ x ∈ br, 0 < x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hu1 := hB0 u hu; nlinarith only [hm, hu1]
  have hcr_pos : ∀ y ∈ cr, 0 < y := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · clear * - hvT; omega
    · rcases Multiset.mem_map.mp hy' with ⟨u, hu, rfl⟩
      have hu1 := hC0 u hu; nlinarith only [hm, hu1]
  have hbsum' : w2 + br.sum = d2 := by simp [br, multiset_map_mul_sum, hBsum]
  have hcsum' : v2 + cr.sum = d2 := by
    simp only [cr, Multiset.sum_cons, multiset_map_mul_sum]
    clear * - hCsum; omega
  let Δ := Int.natAbs ((w2 : ℤ) - (v2 : ℤ))
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; clear * - hne; omega
  let g := (Δ ::ₘ (br + cr)).gcd
  have hg_Δ : g ∣ Δ := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
  have hg_vT : g ∣ vT :=
    Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
  have hg_cop : Nat.Coprime g m := coprime_of_dvd_coprime hg_Δ hcop
  have hgΔ_le : g ≤ Δ := dvd_le_of_pos hΔ_pos hg_Δ
  have hgvT_le : g ≤ vT := dvd_le_of_pos (by clear * - hvT; omega) hg_vT
  have hB_ge : ∀ x ∈ br, 2 * g ≤ x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hgd : g ∣ m * u :=
      Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hgu : g ∣ u := hg_cop.dvd_of_dvd_mul_left hgd
    have hgle : g ≤ u := dvd_le_of_pos (by have := hB0 u hu; clear * - this; omega) hgu
    nlinarith only [hm, hgle]
  have hC_ge : ∀ y ∈ CT2_rem.map (m * ·), 2 * g ≤ y := by
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
    have hgd : g ∣ m * u :=
      Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
    have hgu : g ∣ u := hg_cop.dvd_of_dvd_mul_left hgd
    have hgle : g ≤ u := dvd_le_of_pos (by have := hC0 u hu; clear * - this; omega) hgu
    nlinarith only [hm, hgle]
  have hB_sum_ge : BT2.card * (2 * g) ≤ br.sum := by
    have := multiset_sum_ge_mul_card hB_ge
    simpa [br] using this
  have hC_sum_ge : CT2_rem.card * (2 * g) ≤ (CT2_rem.map (m * ·)).sum := by
    have := multiset_sum_ge_mul_card hC_ge
    simpa using this
  have hgcd_le : g * (br.card + cr.card) ≤ d2 - min w2 v2 := by
    have hcard : br.card + cr.card = BT2.card + CT2_rem.card + 1 := by
      simp [br, cr]; omega
    rw [hcard]
    have h2 : 2 * (d2 - min w2 v2) = br.sum + (vT + (CT2_rem.map (m * ·)).sum) + Δ := by
      have h1 : cr.sum = vT + (CT2_rem.map (m * ·)).sum := by simp [cr]
      dsimp [Δ]
      clear * - hbsum' hcsum' h1; omega
    nlinarith only [h2, hgΔ_le, hgvT_le, hB_sum_ge, hC_sum_ge]
  exact hasMultiTreeEdgeAt_of_ne hw2 hv2 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum' hcsum' hgcd_le

/-- Unconditional singleton-star marked-edge multi-tree `HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1`. -/
private lemma singleton_star_edgeAt {d v1 : ℕ} {cr : Multiset ℕ}
    (hv1 : 1 ≤ v1) (hcr_pos : ∀ y ∈ cr, 0 < y) (hcsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1 := by
  have hd_pos : 0 < d := by clear * - hv1 hcsum; omega
  have hb_pos : ∀ x ∈ ({d} : Multiset ℕ), 0 < x := by
    intro x hx; simp at hx; omega
  have hc_pos : ∀ y ∈ v1 ::ₘ cr, 0 < y := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · exact hcr_pos y hy'
  let g := (({d} : Multiset ℕ) + (v1 ::ₘ cr)).gcd
  have hc_ge : ∀ y ∈ v1 ::ₘ cr, g ≤ y := fun y hy =>
    dvd_le_of_pos (hc_pos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_ge : (v1 ::ₘ cr).card * g ≤ (v1 ::ₘ cr).sum := multiset_sum_ge_mul_card hc_ge
  have hgcd_le : g * (({d} : Multiset ℕ).card + (v1 ::ₘ cr).card - 1) ≤ d := by
    have hcard : ({d} : Multiset ℕ).card + (v1 ::ₘ cr).card - 1 = (v1 ::ₘ cr).card := by simp
    have hsum : (v1 ::ₘ cr).sum = d := by simp [hcsum]
    rw [hcard, mul_comm]; omega
  have hmt : HasMultiTree d {d} (v1 ::ₘ cr) :=
    universal_multiTree (({d} : Multiset ℕ).card + (v1 ::ₘ cr).card) rfl
      (Multiset.singleton_ne_zero d) Multiset.cons_ne_zero
      hb_pos hc_pos (by simp) (by simp [hcsum]) hgcd_le
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  have hv1_mem : v1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv1_mem with ⟨u, hzu⟩
  have hyu : oL y u = d := oL_eq_of_fullCycleType_singleton hfy u
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

-- ============================================================================
-- Section 2: Part 1 (`w = 3`, hence `v = 3` and `B, C ⊆ {2, 3}`)
-- ============================================================================

private lemma part1_w3_eq_p_le_b2 {d p q s b2 b3 : ℕ} {B : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpqs : p + q + s = d)
    (hB_eq : B = Multiset.replicate b2 2 + Multiset.replicate b3 3)
    (hb3_pos : 1 ≤ b3) (hBsum : 2 * b2 + 3 * b3 = d)
    (h2card : 2 * (b2 + b3) = p + q) (hp_lt : p < b2 + b3) (hpb2 : p ≤ b2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = B ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let nB := b2 + b3 - p
  have hnB1 : 1 ≤ nB := by dsimp [nB]; clear * - hp_lt; omega
  have hq_eq : q = p + 2 * nB := by dsimp [nB]; clear * - h2card hp_lt; omega
  let L : List ℕ := List.replicate p 2
  have hL_len : L.length = p := by simp [L]
  have hL_sum : L.sum = 2 * p := by simp [L]; ring
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := by intro x hx; simp [L] at hx; clear * - hx; omega
  rcases c2k_of_eq_list L (by clear * - hp3 hL_len; omega) hL_ge2 with
    ⟨x₁, y₁, z₁, uE, _, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy_tr, _, hx_tr, _, _, _⟩
  let i0 : Fin L.length := ⟨0, by clear * - hp3 hL_len; omega⟩
  have hyu0 : oL y₁ (uE i0) = 2 := by
    have := (hy_tr i0).1; simp [L, i0] at this; exact this
  have hxyu0 : oL x₁ (y₁ (uE i0)) = p := by
    have := (hx_tr i0).2.1; rw [hL_len] at this; exact this
  have hfx₁' : fullCycleType x₁ = p ::ₘ p ::ₘ Multiset.replicate 0 1 := by
    rw [hfx₁, hL_len, hL_sum]; simp
  have hfy₁' : fullCycleType y₁ = 2 ::ₘ Multiset.replicate (p - 1) 2 := by
    rw [hfy₁]
    have h1 : (L : Multiset ℕ) = Multiset.replicate p 2 := by
      dsimp [L]; exact Multiset.coe_replicate p 2
    rw [h1, replicate_split_card p 1 2 (by clear * - hp3; omega)]; simp
  have hfz₁' : fullCycleType z₁ = Multiset.replicate p 2 := by
    rw [hfz₁]; dsimp [L]; exact Multiset.coe_replicate p 2
  let Bt : Multiset ℕ := Multiset.replicate (b3 - 1) 3 + Multiset.replicate (b2 - (p - 1)) 2
  let Ct : Multiset ℕ := Multiset.replicate b3 3 + Multiset.replicate (b2 - p) 2
  have hBt_card : Bt.card = nB := by
    simp [Bt, nB]; clear * - hb3_pos hpb2 hp_lt hp3; omega
  have hCt_card : Ct.card = nB := by
    simp [Ct, nB]; clear * - hpb2 hp_lt; omega
  have hT_bpos : ∀ x ∈ (1 ::ₘ Bt), 0 < x := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact Nat.one_pos
    · simp only [Bt, Multiset.mem_add, Multiset.mem_replicate] at hx'
      rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hT_cpos : ∀ y ∈ Ct, 0 < y := by
    intro y hy
    simp only [Ct, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hT_bsum : (1 ::ₘ Bt).sum = d - 2 * p := by
    simp [Bt]; clear * - hBsum hb3_pos hpb2 hp3; omega
  have hT_csum : Ct.sum = d - 2 * p := by
    simp [Ct]; clear * - hBsum hpb2; omega
  have hT_gcd : ((1 ::ₘ Bt) + Ct).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
  have hT_le : ((1 ::ₘ Bt) + Ct).gcd * ((1 ::ₘ Bt).card + Ct.card - 1) ≤ d - 2 * p := by
    rw [hT_gcd, one_mul]
    have h1 : (1 ::ₘ Bt).card + Ct.card - 1 = 2 * nB := by
      simp [hBt_card, hCt_card]; clear * - hnB1; omega
    rw [h1]; dsimp [nB]; clear * - hBsum hb3_pos hpb2 hp_lt; omega
  have hT : HasMultiTree (d - 2 * p) (1 ::ₘ Bt) Ct :=
    universal_multiTree ((1 ::ₘ Bt).card + Ct.card) rfl Multiset.cons_ne_zero
      (Multiset.card_pos.mp (by clear * - hCt_card hnB1; omega))
      hT_bpos hT_cpos hT_bsum hT_csum hT_le
  rcases glue_multiTree_at_y_track x₁ y₁ z₁ (uE i0) hxyz₁ htr₁ hfx₁' hfy₁' hfz₁'
    hyu0 hxyu0 hT with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
  have hd_eq : L.sum + (d - 2 * p) = d := by rw [hL_sum]; clear * - hBsum hpb2; omega
  apply realizable_cast hd_eq
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hBt_card, hCt_card]
    have hq' : p + (nB + nB) = q := by clear * - hq_eq; omega
    have hs' : 0 + (d - 2 * p - (nB + nB)) = s := by clear * - hpqs hq_eq; omega
    rw [hq', hs']
  · rw [hfy, hB_eq]
    have h2sp := replicate_split_card b2 (p - 1) 2 (by clear * - hpb2; omega)
    have h3sp := replicate_split_card b3 1 3 hb3_pos
    rw [h2sp, h3sp]
    simp only [Bt, Multiset.replicate_one, Multiset.singleton_add]
    rw [show (2 + 1 : ℕ) = 3 from rfl]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hB_eq]
    rw [replicate_split_card b2 p 2 hpb2]; simp only [Ct]; abel

private lemma part1_w3_eq_b2_lt_p {d p q s b2 b3 : ℕ} {B : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpqs : p + q + s = d)
    (hB_eq : B = Multiset.replicate b2 2 + Multiset.replicate b3 3)
    (hb2_pos : 1 ≤ b2) (hBsum : 2 * b2 + 3 * b3 = d)
    (h2card : 2 * (b2 + b3) = p + q) (hp_lt : p < b2 + b3) (hb2_lt : b2 < p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = B ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let nB := b2 + b3 - p
  have hnB1 : 1 ≤ nB := by dsimp [nB]; clear * - hp_lt; omega
  have hq_eq : q = p + 2 * nB := by dsimp [nB]; clear * - h2card hp_lt; omega
  let L : List ℕ := 2 :: (List.replicate (b2 - 1) 2 ++ List.replicate (p - b2) 3)
  have hL_len : L.length = p := by
    simp [L]; clear * - hb2_pos hb2_lt; omega
  have hL_sum : L.sum = d - 3 * nB := by
    simp [L]; dsimp [nB]; clear * - hBsum hb2_pos hb2_lt hp_lt; omega
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := by
    intro x hx; simp [L] at hx; rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  rcases c2k_of_eq_list L (by clear * - hp3 hL_len; omega) hL_ge2 with
    ⟨x₁, y₁, z₁, uE, _, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy_tr, _, hx_tr, _, _, _⟩
  let i0 : Fin L.length := ⟨0, by clear * - hp3 hL_len; omega⟩
  have hyu0 : oL y₁ (uE i0) = 2 := by
    have := (hy_tr i0).1; simp [L, i0] at this; exact this
  have hxyu0 : oL x₁ (y₁ (uE i0)) = p := by
    have := (hx_tr i0).2.1; rw [hL_len] at this; exact this
  have hfx₁' : fullCycleType x₁ = p ::ₘ p ::ₘ Multiset.replicate (L.sum - 2 * p) 1 := by
    rw [hfx₁, hL_len]
  have hfy₁' : fullCycleType y₁ =
      2 ::ₘ (Multiset.replicate (b2 - 1) 2 + Multiset.replicate (p - b2) 3) := by
    rw [hfy₁]; dsimp [L]
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have hfz₁' : fullCycleType z₁ =
      Multiset.replicate b2 2 + Multiset.replicate (p - b2) 3 := by
    rw [hfz₁]
    have h1 : (L : Multiset ℕ) = 2 ::ₘ (Multiset.replicate (b2 - 1) 2 + Multiset.replicate (p - b2) 3) := by
      dsimp [L]
      rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
    rw [h1, replicate_split_card b2 1 2 hb2_pos]
    simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
  let Bt : Multiset ℕ := 2 ::ₘ Multiset.replicate (nB - 1) 3
  let Ct : Multiset ℕ := Multiset.replicate nB 3
  have hBt_card : Bt.card = nB := by simp [Bt]; clear * - hnB1; omega
  have hCt_card : Ct.card = nB := by simp [Ct]
  have hT_bpos : ∀ x ∈ (1 ::ₘ Bt), 0 < x := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact Nat.one_pos
    · rcases Multiset.mem_cons.mp hx' with rfl | hx''
      · decide
      · simp only [Multiset.mem_replicate] at hx''; clear * - hx''; omega
  have hT_cpos : ∀ y ∈ Ct, 0 < y := by
    intro y hy; simp only [Ct, Multiset.mem_replicate] at hy; clear * - hy; omega
  have hT_bsum : (1 ::ₘ Bt).sum = 3 * nB := by simp [Bt]; clear * - hnB1; omega
  have hT_csum : Ct.sum = 3 * nB := by simp [Ct]; ring
  have hT_gcd : ((1 ::ₘ Bt) + Ct).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
  have hT_le : ((1 ::ₘ Bt) + Ct).gcd * ((1 ::ₘ Bt).card + Ct.card - 1) ≤ 3 * nB := by
    rw [hT_gcd, one_mul]
    have h1 : (1 ::ₘ Bt).card + Ct.card - 1 = 2 * nB := by
      simp [hBt_card, hCt_card]; clear * - hnB1; omega
    rw [h1]; clear * - hnB1; omega
  have hT : HasMultiTree (3 * nB) (1 ::ₘ Bt) Ct :=
    universal_multiTree ((1 ::ₘ Bt).card + Ct.card) rfl Multiset.cons_ne_zero
      (Multiset.card_pos.mp (by clear * - hCt_card hnB1; omega))
      hT_bpos hT_cpos hT_bsum hT_csum hT_le
  rcases glue_multiTree_at_y_track x₁ y₁ z₁ (uE i0) hxyz₁ htr₁ hfx₁' hfy₁' hfz₁'
    hyu0 hxyu0 hT with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
  have hd_eq : L.sum + 3 * nB = d := by
    rw [hL_sum]; dsimp [nB]; clear * - hBsum hb2_lt hp_lt; omega
  apply realizable_cast hd_eq
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hBt_card, hCt_card]
    have hq' : p + (nB + nB) = q := by clear * - hq_eq; omega
    have hs' : L.sum - 2 * p + (3 * nB - (nB + nB)) = s := by
      rw [hL_sum]; dsimp [nB] at hq_eq ⊢; clear * - hpqs hq_eq hBsum hb2_lt hp_lt; omega
    rw [hq', hs']
  · rw [hfy, hB_eq]
    have h2sp := replicate_split_card b2 1 2 hb2_pos
    have h3sp : Multiset.replicate b3 3 =
        Multiset.replicate (p - b2) 3 + Multiset.replicate nB 3 := by
      have h1 : (p - b2) + nB = b3 := by dsimp [nB]; clear * - hb2_lt hp_lt; omega
      rw [← Multiset.replicate_add, h1]
    have h3sp2 := replicate_split_card nB 1 3 hnB1
    rw [h2sp, h3sp, h3sp2]
    simp only [Bt, Multiset.replicate_one, ← Multiset.singleton_add]
    rw [show (2 + 1 : ℕ) = 3 from rfl]; abel
  · rw [hfz, hB_eq]
    have h3sp : Multiset.replicate b3 3 =
        Multiset.replicate (p - b2) 3 + Multiset.replicate nB 3 := by
      have h1 : (p - b2) + nB = b3 := by dsimp [nB]; clear * - hb2_lt hp_lt; omega
      rw [← Multiset.replicate_add, h1]
    rw [h3sp]; simp only [Ct]; abel

private lemma part1_w3_t1 {d p q s b3 : ℕ} {B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hb3_pos : 1 ≤ b3) (hd_val : d = 3 * b3 + 8) (hpq_eq : p + q = 2 * b3 + 7)
    (hB_eq : B = Multiset.replicate 4 2 + Multiset.replicate b3 3)
    (hC_eq : C = Multiset.replicate 1 2 + Multiset.replicate (b3 + 2) 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp_le : p ≤ b3 + 3 := by clear * - hpq hpq_eq; omega
  let k := p / 2
  let kc := p - 1 - k
  have hk1 : 1 ≤ k := by dsimp [k]; clear * - hp3; omega
  have hkc1 : 1 ≤ kc := by dsimp [k, kc]; clear * - hp3; omega
  have hkkc : k + kc = p - 1 := by dsimp [k, kc]; clear * - hp3; omega
  have hk_le_b : k ≤ b3 + 2 := by dsimp [k]; clear * - hp_le; omega
  have hkc_le_c : kc ≤ b3 + 1 := by dsimp [k, kc]; clear * - hp_le hb3_pos; omega
  let y3 := max (max 1 (k - 3)) (kc - 1)
  let x3 := y3 - 1
  have hy3_eq : y3 = x3 + 1 := by dsimp [x3, y3]; omega
  have hy3_le_b3 : y3 ≤ b3 := by dsimp [y3, k, kc]; clear * - hb3_pos hp3 hp_le; omega
  have hy3_le_kc : y3 ≤ kc := by dsimp [y3, k, kc]; clear * - hp3; omega
  have hx3_le_b3m1 : x3 ≤ b3 - 1 := by clear * - hy3_eq hy3_le_b3; omega
  have hx3_le_k : x3 ≤ k := by
    have : kc ≤ k := by dsimp [k, kc]; clear * - hp3; omega
    clear * - hy3_eq hy3_le_kc this; omega
  have hk_sub_x3 : k - x3 ≤ 4 := by
    have h1 : k - 3 ≤ y3 := by dsimp [y3]; omega
    clear * - h1 hy3_eq; omega
  have hkc_sub_y3 : kc - y3 ≤ 1 := by
    have h1 : kc - 1 ≤ y3 := by dsimp [y3]; omega
    clear * - h1; omega
  let B1 : Multiset ℕ := Multiset.replicate (k - x3) 2 + Multiset.replicate x3 3
  let B2 : Multiset ℕ := Multiset.replicate (4 - (k - x3)) 2 + Multiset.replicate (b3 - 1 - x3) 3
  let C1 : Multiset ℕ := Multiset.replicate (kc - y3) 2 + Multiset.replicate y3 3
  let C2 : Multiset ℕ := Multiset.replicate (1 - (kc - y3)) 2 + Multiset.replicate (b3 + 1 - y3) 3
  have hB_sp : B = 3 ::ₘ (B1 + B2) := by
    rw [hB_eq, replicate_split_card 4 (k - x3) 2 hk_sub_x3,
      replicate_split_card b3 1 3 hb3_pos, replicate_split_card (b3 - 1) x3 3 hx3_le_b3m1]
    simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = 3 ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card 1 (kc - y3) 2 hkc_sub_y3,
      replicate_split_card (b3 + 2) 1 3 (by clear * - hb3_pos; omega),
      show b3 + 2 - 1 = b3 + 1 from by clear * -; omega,
      replicate_split_card (b3 + 1) y3 3 (by clear * - hy3_le_b3; omega)]
    simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hB1_card : B1.card = k := by simp [B1]; clear * - hx3_le_k; omega
  have hC1_card : C1.card = kc := by simp [C1]; clear * - hy3_le_kc; omega
  have hB2_card : B2.card = b3 + 3 - k := by
    simp [B2]; clear * - hb3_pos hx3_le_b3m1 hx3_le_k hk_sub_x3; omega
  have hC2_card : C2.card = b3 + 2 - kc := by
    simp [C2]; clear * - hy3_le_b3 hy3_le_kc hkc_sub_y3; omega
  have hB1_sum : B1.sum = 2 * k + x3 := by simp [B1]; clear * - hx3_le_k; omega
  have hC1_sum : C1.sum = 2 * kc + y3 := by simp [C1]; clear * - hy3_le_kc; omega
  have hB2_sum : B2.sum = 3 * b3 + 5 - (2 * k + x3) := by
    simp [B2]; clear * - hb3_pos hx3_le_b3m1 hx3_le_k hk_sub_x3; omega
  have hC2_sum : C2.sum = 3 * b3 + 5 - (2 * kc + y3) := by
    simp [C2]; clear * - hy3_le_b3 hy3_le_kc hkc_sub_y3; omega
  have hB1_pos : ∀ x ∈ B1, 0 < x := by
    intro x hx; simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hB2_pos : ∀ x ∈ B2, 0 < x := by
    intro x hx; simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hC1_pos : ∀ y ∈ C1, 0 < y := by
    intro y hy; simp only [C1, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hC2_pos : ∀ y ∈ C2, 0 < y := by
    intro y hy; simp only [C2, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hB1_ne : B1 ≠ 0 := Multiset.card_pos.mp (by clear * - hB1_card hk1; omega)
  have hC1_ne : C1 ≠ 0 := Multiset.card_pos.mp (by clear * - hC1_card hkc1; omega)
  have hB2_ne : B2 ≠ 0 := Multiset.card_pos.mp (by clear * - hB2_card hk_le_b; omega)
  have hC2_ne : C2 ≠ 0 := Multiset.card_pos.mp (by clear * - hC2_card hkc_le_c; omega)
  have hf1 : k + kc + 1 = p := by clear * - hkkc hp3; omega
  have hf2 : (b3 + 3 - k) + (b3 + 2 - kc) + 1 = q := by
    clear * - hpq_eq hkkc hp3 hk_le_b hkc_le_c; omega
  have h2kx_le : 2 * k + x3 ≤ 3 * b3 + 5 := by clear * - hk_le_b hx3_le_b3m1 hb3_pos; omega
  by_cases hpar : k = kc
  · let d1 := 2 + B1.sum
    let d2 := 1 + B2.sum
    have hd12 : d1 + d2 = d := by
      dsimp [d1, d2]; rw [hB1_sum, hB2_sum, hd_val]; clear * - h2kx_le; omega
    have hT1 : HasMultiTreeEdgeAt d1 (2 ::ₘ B1) (1 ::ₘ C1) 2 1 := by
      apply hasMultiTreeEdgeAt_of_ne (by decide) (by decide) (by decide) hB1_ne hC1_ne hB1_pos hC1_pos rfl
      · rw [hB1_sum, hC1_sum]; clear * - hpar hy3_eq; omega
      · have h1 : Int.natAbs (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 1 := rfl
        rw [h1, multiset_gcd_eq_one_of_mem_one (Multiset.mem_cons_self _ _), one_mul]
        rw [hB1_card, hC1_card, hB1_sum]; clear * - hpar; omega
    have hT2 : HasMultiTreeEdgeAt d2 (1 ::ₘ B2) (2 ::ₘ C2) 1 2 := by
      apply hasMultiTreeEdgeAt_of_ne (by decide) (by decide) (by decide) hB2_ne hC2_ne hB2_pos hC2_pos rfl
      · rw [hB2_sum, hC2_sum]; clear * - hpar hy3_eq h2kx_le; omega
      · have h1 : Int.natAbs (((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 := rfl
        rw [h1, multiset_gcd_eq_one_of_mem_one (Multiset.mem_cons_self _ _), one_mul]
        rw [hB2_card, hC2_card, hB2_sum]; clear * - hpar hk_le_b hx3_le_b3m1 hb3_pos; omega
    rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    apply realizable_cast hd12
    refine ⟨x, y, z, ?_, by rw [hfy, hB_sp], by rw [hfz, hC_sp], hxyz, htr⟩
    rw [hfx, hB1_card, hC1_card, hB2_card, hC2_card, hf1, hf2]
    have hp_le_d1 : p ≤ d1 := by dsimp [d1]; rw [hB1_sum]; clear * - hkkc hpar hp3; omega
    have hq_le_d2 : q ≤ d2 := by
      dsimp [d2]; rw [hB2_sum]; clear * - hpq_eq hkkc hpar hk_le_b hx3_le_b3m1 hb3_pos hp3; omega
    have hs12 : (d1 - p) + (d2 - q) = s := by clear * - hd12 hpqs hp_le_d1 hq_le_d2; omega
    simp only [← Multiset.singleton_add]
    have hrep := Multiset.replicate_add (d1 - p) (d2 - q) (1 : ℕ)
    rw [hs12] at hrep; rw [hrep]; abel
  · have hpar2 : k = kc + 1 := by dsimp [k, kc] at hpar ⊢; clear * - hpar hp3; omega
    let d1 := 1 + B1.sum
    let d2 := 2 + B2.sum
    have hd12 : d1 + d2 = d := by
      dsimp [d1, d2]; rw [hB1_sum, hB2_sum, hd_val]; clear * - h2kx_le; omega
    have hT1 : HasMultiTreeEdgeAt d1 (1 ::ₘ B1) (2 ::ₘ C1) 1 2 := by
      apply hasMultiTreeEdgeAt_of_ne (by decide) (by decide) (by decide) hB1_ne hC1_ne hB1_pos hC1_pos rfl
      · rw [hB1_sum, hC1_sum]; clear * - hpar2 hy3_eq; omega
      · have h1 : Int.natAbs (((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 := rfl
        rw [h1, multiset_gcd_eq_one_of_mem_one (Multiset.mem_cons_self _ _), one_mul]
        rw [hB1_card, hC1_card, hB1_sum]; clear * - hpar2; omega
    have hT2 : HasMultiTreeEdgeAt d2 (2 ::ₘ B2) (1 ::ₘ C2) 2 1 := by
      apply hasMultiTreeEdgeAt_of_ne (by decide) (by decide) (by decide) hB2_ne hC2_ne hB2_pos hC2_pos rfl
      · rw [hB2_sum, hC2_sum]; clear * - hpar2 hy3_eq h2kx_le; omega
      · have h1 : Int.natAbs (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 1 := rfl
        rw [h1, multiset_gcd_eq_one_of_mem_one (Multiset.mem_cons_self _ _), one_mul]
        rw [hB2_card, hC2_card, hB2_sum]; clear * - hpar2 hk_le_b hx3_le_b3m1 hb3_pos; omega
    rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    apply realizable_cast hd12
    refine ⟨x, y, z, ?_, by rw [hfy, hB_sp], by rw [hfz, hC_sp], hxyz, htr⟩
    rw [hfx, hB1_card, hC1_card, hB2_card, hC2_card, hf1, hf2]
    have hp_le_d1 : p ≤ d1 := by dsimp [d1]; rw [hB1_sum]; clear * - hkkc hpar2 hp3; omega
    have hq_le_d2 : q ≤ d2 := by
      dsimp [d2]; rw [hB2_sum]; clear * - hpq_eq hkkc hpar2 hk_le_b hx3_le_b3m1 hb3_pos hp3; omega
    have hs12 : (d1 - p) + (d2 - q) = s := by clear * - hd12 hpqs hp_le_d1 hq_le_d2; omega
    simp only [← Multiset.singleton_add]
    have hrep := Multiset.replicate_add (d1 - p) (d2 - q) (1 : ℕ)
    rw [hs12] at hrep; rw [hrep]; abel

private lemma part1_w3_oriented {d p q s b2 b3 c2 c3 : ℕ} {B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB_eq : B = Multiset.replicate b2 2 + Multiset.replicate b3 3)
    (hC_eq : C = Multiset.replicate c2 2 + Multiset.replicate c3 3)
    (hb2_pos : 1 ≤ b2) (hb3_pos : 1 ≤ b3) (hc2_pos : 1 ≤ c2)
    (hBsum : 2 * b2 + 3 * b3 = d) (hCsum : 2 * c2 + 3 * c3 = d)
    (hcard : (b2 + b3) + (c2 + c3) = p + q)
    (hs_bound : b2 + b3 ≤ s + 2 ∨ c2 + c3 ≤ s + 2)
    (hle_b3 : b3 ≤ c3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h2dvd : 2 ∣ (c3 - b3) := by
    have : 3 * (c3 - b3) = 2 * (b2 - c2) := by clear * - hBsum hCsum hle_b3; omega
    omega
  rcases h2dvd with ⟨t, ht⟩
  have hc3_eq : c3 = b3 + 2 * t := by clear * - hle_b3 ht; omega
  have hb2_eq : b2 = c2 + 3 * t := by clear * - hBsum hCsum hc3_eq; omega
  by_cases ht0 : t = 0
  · have hb2c2 : b2 = c2 := by clear * - hb2_eq ht0; omega
    have hb3c3 : b3 = c3 := by clear * - hc3_eq ht0; omega
    have hBC : B = C := by rw [hB_eq, hC_eq, hb2c2, hb3c3]
    have h2card : 2 * (b2 + b3) = p + q := by clear * - hcard hb2c2 hb3c3; omega
    rw [← hBC]
    by_cases hpeq : p = q
    · let L : List ℕ := List.replicate b2 2 ++ List.replicate b3 3
      have hL_len : L.length = p := by simp [L]; clear * - h2card hpeq; omega
      have hL_sum : L.sum = d := by simp [L]; clear * - hBsum; omega
      have hL_ge2 : ∀ x ∈ L, 2 ≤ x := by
        intro x hx; simp [L] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      have hL_ms : (L : Multiset ℕ) = B := by
        rw [hB_eq]; dsimp [L]
        rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
      rcases c2k_of_eq_list L (by clear * - hp3 hL_len; omega) hL_ge2 with
        ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
      apply realizable_cast hL_sum
      refine ⟨x, y, z, ?_, by rw [hfy, hL_ms], by rw [hfz, hL_ms], hxyz, htr⟩
      rw [hfx, hL_len, hL_sum]
      have hs_eq : d - 2 * p = s := by clear * - hpqs hpeq; omega
      rw [hs_eq, ← hpeq]
    · have hp_lt : p < b2 + b3 := by clear * - hpq h2card hpeq; omega
      by_cases hpb2 : p ≤ b2
      · exact part1_w3_eq_p_le_b2 hp3 hpqs hB_eq hb3_pos hBsum h2card hp_lt hpb2
      · exact part1_w3_eq_b2_lt_p hp3 hpqs hB_eq hb2_pos hBsum h2card hp_lt (by clear * - hpb2; omega)
  · have ht1 : 1 ≤ t := by clear * - ht0; omega
    have hs_eq : s = b3 + t := by clear * - hpqs hBsum hcard hc3_eq hb2_eq; omega
    have hc2_t : c2 + t ≤ 2 := by
      rcases hs_bound with h1 | h2
      · clear * - h1 hs_eq hc3_eq hb2_eq ht1; omega
      · clear * - h2 hs_eq hc3_eq hb2_eq ht1; omega
    have hc2_eq : c2 = 1 := by clear * - hc2_pos ht1 hc2_t; omega
    have ht_eq : t = 1 := by clear * - hc2_pos ht1 hc2_t; omega
    have hb2_4 : b2 = 4 := by clear * - hb2_eq hc2_eq ht_eq; omega
    have hc3_2 : c3 = b3 + 2 := by clear * - hc3_eq ht_eq; omega
    exact part1_w3_t1 hp3 hpq hpqs hb3_pos (by clear * - hBsum hb2_4; omega)
      (by clear * - hcard hb2_4 hc2_eq hc3_2; omega) (by rwa [hb2_4] at hB_eq)
      (by rwa [hc2_eq, hc3_2] at hC_eq)

private lemma part1_w3 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB : Branch d B) (hC : Branch d C)
    (hcard : B.card + C.card = p + q)
    (hs_bound : B.card ≤ s + 2 ∨ C.card ≤ s + 2)
    (hB2 : ∀ x ∈ B, 2 ≤ x) (hC2 : ∀ y ∈ C, 2 ≤ y)
    (hBmax : ∀ x ∈ B, x ≤ w) (hCmax : ∀ y ∈ C, y ≤ v)
    (hv3 : 3 ≤ v) (hvw : v ≤ w) (hw3 : w = 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv_eq : v = 3 := by clear * - hv3 hvw hw3; omega
  have hB_le3 : ∀ x ∈ B, x ≤ 3 := fun x hx => by have := hBmax x hx; omega
  have hC_le3 : ∀ y ∈ C, y ≤ 3 := fun y hy => by have := hCmax y hy; omega
  have hB_eq := multiset_eq_23 hB2 hB_le3
  have hC_eq := multiset_eq_23 hC2 hC_le3
  set b2 := B.count 2
  set b3 := B.count 3
  set c2 := C.count 2
  set c3 := C.count 3
  have hB_card : B.card = b2 + b3 := by
    have := congrArg Multiset.card hB_eq; simpa using this
  have hC_card : C.card = c2 + c3 := by
    have := congrArg Multiset.card hC_eq; simpa using this
  have hB_sum : 2 * b2 + 3 * b3 = d := by
    have := congrArg Multiset.sum hB_eq; rw [hB.2.1] at this; simp at this; omega
  have hC_sum : 2 * c2 + 3 * c3 = d := by
    have := congrArg Multiset.sum hC_eq; rw [hC.2.1] at this; simp at this; omega
  have hb2_pos : 1 ≤ b2 := by
    by_contra h0
    have hb20 : b2 = 0 := by omega
    have h3dvd : 3 ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hB_eq, hb20] at hx; simp only [Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at hx
      rw [hx.2])
    rw [hB.2.2.2] at h3dvd; have := Nat.le_of_dvd Nat.one_pos h3dvd; omega
  have hb3_pos : 1 ≤ b3 := by
    by_contra h0
    have hb30 : b3 = 0 := by omega
    have h2dvd : 2 ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hB_eq, hb30] at hx; simp only [Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at hx
      rw [hx.2])
    rw [hB.2.2.2] at h2dvd; have := Nat.le_of_dvd Nat.one_pos h2dvd; omega
  have hc2_pos : 1 ≤ c2 := by
    by_contra h0
    have hc20 : c2 = 0 := by omega
    have h3dvd : 3 ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rw [hC_eq, hc20] at hy; simp only [Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at hy
      rw [hy.2])
    rw [hC.2.2.2] at h3dvd; have := Nat.le_of_dvd Nat.one_pos h3dvd; omega
  have hc3_pos : 1 ≤ c3 := by
    by_contra h0
    have hc30 : c3 = 0 := by omega
    have h2dvd : 2 ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rw [hC_eq, hc30] at hy; simp only [Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at hy
      rw [hy.2])
    rw [hC.2.2.2] at h2dvd; have := Nat.le_of_dvd Nat.one_pos h2dvd; omega
  rw [hB_card, hC_card] at hcard hs_bound
  by_cases hle : b3 ≤ c3
  · exact part1_w3_oriented hp3 hpq hpqs hB_eq hC_eq
      hb2_pos hb3_pos hc2_pos hB_sum hC_sum hcard hs_bound hle
  · apply realizable_swap_bc
    exact part1_w3_oriented hp3 hpq hpqs hC_eq hB_eq
      hc2_pos hc3_pos hb2_pos hC_sum hB_sum (by clear * - hcard; omega) hs_bound.symm (by clear * - hle; omega)

-- ============================================================================
-- Section 3: Part 2 (`4 ≤ w`, `2 ≤ m`) unpacking and 2-edge gluing driver
-- ============================================================================

/-- Generic 2-edge gluing driver on `(w, m * c_gl)` with `T₂` 100% unconditional! -/
private lemma part2_2edge_glue_driver {d p q s m r b0 c0 c_gl w1 v1 : ℕ}
    {B0 C0 B01 B02 C01 C02 : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (_hp3 : 3 ≤ p) (hpqs : p + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y)
    (_hb0_pos : 1 ≤ b0) (hc0_pos : 1 ≤ c0)
    (hBsum : (r + m * b0) + m * B0.sum = d)
    (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = p + q)
    (hB_split : B0 = B01 + B02)
    (hC_split : C0 = c_gl ::ₘ (C01 + C02))
    (hf1 : B01.card + C01.card + 1 = p)
    (hw1_pos : 1 ≤ w1) (hw1_lt : w1 < r + m * b0)
    (hv1_pos : 1 ≤ v1) (hv1_lt : v1 < m * c_gl)
    (hdiff_eq : (w1 : ℤ) - (v1 : ℤ) = (m : ℤ) * ((C01.sum : ℤ) - (B01.sum : ℤ)))
    (hT1 : HasMultiTreeEdgeAt (w1 + m * B01.sum) (w1 ::ₘ B01.map (m * ·))
      (v1 ::ₘ C01.map (m * ·)) w1 v1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let w := r + m * b0
  let v := r + m * c0
  let w2 := w - w1
  let v2 := m * c_gl - v1
  let d1 := w1 + m * B01.sum
  let d2 := w2 + m * B02.sum
  have hw2_pos : 1 ≤ w2 := by dsimp [w2, w]; omega
  have hv2_pos : 1 ≤ v2 := by dsimp [v2]; omega
  have hB01_pos : ∀ x ∈ B01, 1 ≤ x := fun x hx =>
    hB0_pos x (by rw [hB_split]; exact Multiset.mem_add.mpr (Or.inl hx))
  have hB02_pos : ∀ x ∈ B02, 1 ≤ x := fun x hx =>
    hB0_pos x (by rw [hB_split]; exact Multiset.mem_add.mpr (Or.inr hx))
  have hC01_pos : ∀ y ∈ C01, 1 ≤ y := fun y hy =>
    hC0_pos y (by rw [hC_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC02_pos : ∀ y ∈ C02, 1 ≤ y := fun y hy =>
    hC0_pos y (by rw [hC_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hd1_c : v1 + m * C01.sum = d1 := by
    dsimp [d1]
    have hz : ((v1 + m * C01.sum : ℕ) : ℤ) = ((w1 + m * B01.sum : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul]; linarith only [hdiff_eq]
    exact_mod_cast hz
  have hd12 : d1 + d2 = d := by
    have hBs : B0.sum = B01.sum + B02.sum := by rw [hB_split, Multiset.sum_add]
    dsimp [d1, d2, w2, w]
    have hmul : m * B01.sum + m * B02.sum = m * B0.sum := by rw [← mul_add, hBs]
    clear * - hw1_lt hBsum hmul; omega
  have hd2_c : v2 + v + m * C02.sum = d2 := by
    have hCs : C0.sum = c_gl + C01.sum + C02.sum := by
      rw [hC_split, Multiset.sum_cons, Multiset.sum_add]; ring
    have hmul : m * C0.sum = m * c_gl + m * C01.sum + m * C02.sum := by
      rw [hCs]; ring
    dsimp [v2, v]
    clear * - hd12 hd1_c hCsum hmul hv1_lt; omega
  have hT2 : HasMultiTreeEdgeAt d2 (w2 ::ₘ B02.map (m * ·))
      (v2 ::ₘ v ::ₘ C02.map (m * ·)) w2 v2 := by
    by_cases hB02_0 : B02 = 0
    · -- B02 = 0: singleton star!
      have hd2_eq : d2 = w2 := by dsimp [d2]; rw [hB02_0]; simp
      have hcr_pos : ∀ y ∈ v ::ₘ C02.map (m * ·), 0 < y := by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · dsimp [v]; nlinarith only [hm, hc0_pos]
        · rcases Multiset.mem_map.mp hy' with ⟨u, hu, rfl⟩
          have hu1 := hC02_pos u hu; nlinarith only [hm, hu1]
      have hcsum' : v2 + (v ::ₘ C02.map (m * ·)).sum = d2 := by
        simp [multiset_map_mul_sum]; clear * - hd2_c; omega
      have hst := singleton_star_edgeAt hv2_pos hcr_pos hcsum'
      simpa [hB02_0, hd2_eq] using hst
    · -- B02 != 0: unconditional hasMultiTreeEdgeAt_of_coprime_m!
      -- Show w2 - v2 ≡ r (mod m) so w2 ≠ v2 and Coprime |w2 - v2| m
      have hdiff2 : (w2 : ℤ) - (v2 : ℤ) =
          (r : ℤ) + (m : ℤ) * ((b0 : ℤ) - (c_gl : ℤ) - ((C01.sum : ℤ) - (B01.sum : ℤ))) := by
        have hw2_z : (w2 : ℤ) = (r : ℤ) + (m : ℤ) * (b0 : ℤ) - (w1 : ℤ) := by
          dsimp [w2, w]; omega
        have hv2_z : (v2 : ℤ) = (m : ℤ) * (c_gl : ℤ) - (v1 : ℤ) := by
          dsimp [v2]; omega
        linarith
      -- Rewrite as w2 + m*K1 - (v2 + m*K2) to apply coprime_natAbs_sub_mod cleanly
      let K : ℤ := (b0 : ℤ) - (c_gl : ℤ) - ((C01.sum : ℤ) - (B01.sum : ℤ))
      have hdiff2' : (w2 : ℤ) - (v2 : ℤ) = (r : ℤ) + (m : ℤ) * K := hdiff2
      have hne_cop : w2 ≠ v2 ∧ Nat.Coprime (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) m := by
        by_cases hK : 0 ≤ K
        · let Kn : ℕ := K.toNat
          have hK_eq : K = (Kn : ℤ) := (Int.toNat_of_nonneg hK).symm
          have habs_eq : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = r + m * Kn := by
            have : (w2 : ℤ) - (v2 : ℤ) = ((r + m * Kn : ℕ) : ℤ) := by
              rw [hdiff2', hK_eq]; push_cast; ring
            rw [this]; exact Int.natAbs_natCast _
          refine ⟨?_, ?_⟩
          · intro heq; rw [heq, sub_self] at habs_eq
            have : r + m * Kn = 0 := by simpa using habs_eq.symm
            have hr_pos : 1 ≤ r := by
              by_contra h0; have : r = 0 := by omega
              rw [this, Nat.coprime_zero_left] at hcop; omega
            omega
          · rw [habs_eq]; exact coprime_mod_eq
              (by rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]) hcop
        · let Kn : ℕ := Int.natAbs K
          have hK_eq : K = -(Kn : ℤ) := by dsimp [Kn]; omega
          have h1 := coprime_natAbs_sub_mod hm hr hcop
            (w := r) (v := m * Kn) (Nat.mod_eq_of_lt hr) (dvd_mul_right m Kn)
          have hdiff_eq' : (w2 : ℤ) - (v2 : ℤ) = (r : ℤ) - ((m * Kn : ℕ) : ℤ) := by
            rw [hdiff2', hK_eq]; push_cast; ring
          refine ⟨?_, ?_⟩
          · intro heq
            have : (r : ℤ) - ((m * Kn : ℕ) : ℤ) = 0 := by rw [← hdiff_eq', heq, sub_self]
            exact h1.1 (by omega)
          · rw [hdiff_eq']; exact h1.2
      exact hasMultiTreeEdgeAt_of_coprime_m hm hw2_pos hv2_pos hne_cop.1 hne_cop.2
        hB02_0 (by dsimp [v]; nlinarith only [hm, hc0_pos]) hB02_pos hC02_pos rfl hd2_c
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast hd12
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have hB0_c : B0.card = B01.card + B02.card := by rw [hB_split, Multiset.card_add]
    have hC0_c : C0.card = C01.card + C02.card + 1 := by
      rw [hC_split, Multiset.card_cons, Multiset.card_add]
    have hf1' : (B01.map (m * ·)).card + (C01.map (m * ·)).card + 1 = p := by
      simp [hf1]
    have hf2' : (B02.map (m * ·)).card + (v ::ₘ C02.map (m * ·)).card + 1 = q := by
      simp; clear * - hcard hB0_c hC0_c hf1; omega
    have hp_le_d1 : p ≤ d1 := by
      have h1 : B01.card ≤ B01.sum := by
        have := multiset_sum_ge_mul_card hB01_pos; simpa using this
      have h2 : C01.card ≤ C01.sum := by
        have := multiset_sum_ge_mul_card hC01_pos; simpa using this
      have h2d1 : 2 * d1 = w1 + v1 + m * B01.sum + m * C01.sum := by
        dsimp [d1] at hd1_c ⊢; clear * - hd1_c; omega
      nlinarith only [hm, h1, h2, h2d1, hw1_pos, hv1_pos, hf1]
    have hq_le_d2 : q ≤ d2 := by
      have h1 : B02.card ≤ B02.sum := by
        have := multiset_sum_ge_mul_card hB02_pos; simpa using this
      have h2 : C02.card ≤ C02.sum := by
        have := multiset_sum_ge_mul_card hC02_pos; simpa using this
      have hq_eq : q = B02.card + C02.card + 2 := by
        clear * - hcard hB0_c hC0_c hf1; omega
      have h2d2 : 2 * d2 = w2 + v2 + v + m * B02.sum + m * C02.sum := by
        dsimp [d2] at hd2_c ⊢; clear * - hd2_c; omega
      have hv_ge2 : 2 ≤ v := by dsimp [v]; nlinarith only [hm, hc0_pos]
      nlinarith only [hm, h1, h2, hq_eq, h2d2, hw2_pos, hv2_pos, hv_ge2]
    have hs_eq : (d1 - p) + (d2 - q) = s := by
      clear * - hd12 hpqs hp_le_d1 hq_le_d2; omega
    rw [hfx, hf1', hf2']
    simp only [← Multiset.singleton_add]
    have hrep := Multiset.replicate_add (d1 - p) (d2 - q) (1 : ℕ)
    rw [hs_eq] at hrep
    rw [hrep]; dsimp only [d1]; abel
  · rw [hfy, hB_split, Multiset.map_add]
    have hw_eq : w1 + w2 = r + m * b0 := by dsimp [w2, w]; clear * - hw1_lt; omega
    rw [hw_eq]
  · rw [hfz, hC_split, Multiset.map_cons, Multiset.map_add]
    have hv_eq : v1 + v2 = m * c_gl := by dsimp [v2]; clear * - hv1_lt; omega
    rw [hv_eq]
    simp only [← Multiset.singleton_add]; abel

/-- Convenience specialization of `part2_2edge_glue_driver` for `sB ≠ sC`, `k ≥ 1`, `kc ≥ 1`,
    with `g1 * (p - 1) ≤ max(sB, sC)` (picking `w1 = 1` or `v1 = 1` automatically!). -/
private lemma part2_2edge_ne_driver {d p q s m r b0 c0 c_gl : ℕ}
    {B0 C0 B01 B02 C01 C02 : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hp3 : 3 ≤ p) (hpqs : p + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y)
    (hb0_pos : 1 ≤ b0) (hc0_pos : 1 ≤ c0)
    (hBsum : (r + m * b0) + m * B0.sum = d)
    (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = p + q)
    (hB_split : B0 = B01 + B02)
    (hC_split : C0 = c_gl ::ₘ (C01 + C02))
    (hf1 : B01.card + C01.card + 1 = p)
    (hB01_ne : B01 ≠ 0) (hC01_ne : C01 ≠ 0)
    (hne : B01.sum ≠ C01.sum)
    (hlo : (C01.sum : ℤ) - (B01.sum : ℤ) ≤ (b0 : ℤ) - 1)
    (hhi : (B01.sum : ℤ) - (C01.sum : ℤ) ≤ (c_gl : ℤ) - 1)
    (hgcd : ((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))) ::ₘ (B01 + C01)).gcd *
      (B01.card + C01.card) ≤ max B01.sum C01.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hr_pos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hcop; omega
  have hB01_pos : ∀ x ∈ B01, 1 ≤ x := fun x hx =>
    hB0_pos x (by rw [hB_split]; exact Multiset.mem_add.mpr (Or.inl hx))
  have hC01_pos : ∀ y ∈ C01, 1 ≤ y := fun y hy =>
    hC0_pos y (by rw [hC_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hcgl_pos : 1 ≤ c_gl := hC0_pos c_gl (by rw [hC_split]; exact Multiset.mem_cons_self _ _)
  have hbr_ne : B01.map (m * ·) ≠ 0 := by
    intro h0; apply hB01_ne
    have := congrArg Multiset.card h0; simp at this; exact this
  have hcr_ne : C01.map (m * ·) ≠ 0 := by
    intro h0; apply hC01_ne
    have := congrArg Multiset.card h0; simp at this; exact this
  have hbr_pos : ∀ x ∈ B01.map (m * ·), 0 < x := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hu1 := hB01_pos u hu; nlinarith only [hm, hu1]
  have hcr_pos : ∀ y ∈ C01.map (m * ·), 0 < y := by
    intro y hy; rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
    have hu1 := hC01_pos u hu; nlinarith only [hm, hu1]
  -- Helper: scaling a multiset by m scales gcd by m
  have hgcd_scale : ∀ (Δ0 : ℕ),
      ((m * Δ0) ::ₘ (B01.map (m * ·) + C01.map (m * ·))).gcd =
      m * (Δ0 ::ₘ (B01 + C01)).gcd := by
    intro Δ0
    have h1 : (m * Δ0) ::ₘ (B01.map (m * ·) + C01.map (m * ·)) =
        (Δ0 ::ₘ (B01 + C01)).map (m * ·) := by simp [Multiset.map_add]
    rw [h1]
    set S := Δ0 ::ₘ (B01 + C01)
    apply Nat.dvd_antisymm
    · have hdvd_m : ∀ x ∈ S.map (m * ·), m ∣ x := by
        intro x hx; rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩; exact dvd_mul_right m u
      have hm_dvd_g : m ∣ (S.map (m * ·)).gcd := Multiset.dvd_gcd.mpr hdvd_m
      rcases hm_dvd_g with ⟨q0, hq0⟩
      rw [hq0]
      apply Nat.mul_dvd_mul_left m
      apply Multiset.dvd_gcd.mpr
      intro u hu
      have hmu : m * q0 ∣ m * u := hq0 ▸ Multiset.gcd_dvd (Multiset.mem_map_of_mem _ hu)
      exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hmu
    · apply Multiset.dvd_gcd.mpr
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact Nat.mul_dvd_mul_left m (Multiset.gcd_dvd hu)
  by_cases hlt : B01.sum < C01.sum
  · -- sB < sC: set v1 = 1, w1 = 1 + m * (sC - sB)
    let Δ0 := C01.sum - B01.sum
    let w1 := 1 + m * Δ0
    let v1 := 1
    have hΔ0_pos : 1 ≤ Δ0 := by dsimp [Δ0]; omega
    have hw1_lt : w1 < r + m * b0 := by
      have h1 : Δ0 + 1 ≤ b0 := by dsimp [Δ0]; clear * - hlo hb0_pos hlt; omega
      dsimp [w1]; nlinarith only [hm, hr_pos, h1]
    have hv1_lt : v1 < m * c_gl := by dsimp [v1]; nlinarith only [hm, hcgl_pos]
    have hdiff_eq : (w1 : ℤ) - (v1 : ℤ) = (m : ℤ) * ((C01.sum : ℤ) - (B01.sum : ℤ)) := by
      have hΔz : (Δ0 : ℤ) = (C01.sum : ℤ) - (B01.sum : ℤ) := by dsimp [Δ0]; clear * - hlt; omega
      have hw1z : (w1 : ℤ) = 1 + (m : ℤ) * (Δ0 : ℤ) := by
        change ((1 + m * Δ0 : ℕ) : ℤ) = _; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hv1z : (v1 : ℤ) = 1 := rfl
      rw [hw1z, hv1z, hΔz]; ring
    have hT1 : HasMultiTreeEdgeAt (w1 + m * B01.sum) (w1 ::ₘ B01.map (m * ·))
        (v1 ::ₘ C01.map (m * ·)) w1 v1 := by
      apply hasMultiTreeEdgeAt_of_ne (by dsimp [w1]; omega) (by dsimp [v1]; omega)
        (by dsimp [w1, v1]; nlinarith only [hm, hΔ0_pos]) hbr_ne hcr_ne hbr_pos hcr_pos
        (by simp [multiset_map_mul_sum])
      · simp only [multiset_map_mul_sum]; dsimp [w1, v1, Δ0]
        have : m * (C01.sum - B01.sum) + m * B01.sum = m * C01.sum := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        omega
      · have habs1 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = m * Δ0 := by
          dsimp [w1, v1, Δ0]; omega
        have habs2 : Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)) = Δ0 := by
          dsimp [Δ0]; omega
        rw [habs1, hgcd_scale Δ0, ← habs2]
        simp only [Multiset.card_map]
        have hmin : min w1 v1 = 1 := by dsimp [w1, v1]; omega
        rw [hmin]
        have hmax : max B01.sum C01.sum = C01.sum := max_eq_right (by omega)
        rw [hmax] at hgcd
        have hd1_sub : w1 + m * B01.sum - 1 = m * C01.sum := by
          dsimp [w1, Δ0]
          have : m * (C01.sum - B01.sum) + m * B01.sum = m * C01.sum := by
            rw [← mul_add, Nat.sub_add_cancel (by omega)]
          omega
        rw [hd1_sub, mul_assoc]
        exact Nat.mul_le_mul_left m hgcd
    exact part2_2edge_glue_driver hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
      hBsum hCsum hcard hB_split hC_split hf1 (by dsimp [w1]; omega) hw1_lt
      (by dsimp [v1]; omega) hv1_lt hdiff_eq hT1
  · -- sC < sB: set w1 = 1, v1 = 1 + m * (sB - sC)
    have hgt : C01.sum < B01.sum := by omega
    let Δ0 := B01.sum - C01.sum
    let w1 := 1
    let v1 := 1 + m * Δ0
    have hΔ0_pos : 1 ≤ Δ0 := by dsimp [Δ0]; omega
    have hw1_lt : w1 < r + m * b0 := by dsimp [w1]; nlinarith only [hm, hr_pos, hb0_pos]
    have hv1_lt : v1 < m * c_gl := by
      have h1 : Δ0 + 1 ≤ c_gl := by dsimp [Δ0]; clear * - hhi hcgl_pos hgt; omega
      dsimp [v1]; nlinarith only [hm, h1]
    have hdiff_eq : (w1 : ℤ) - (v1 : ℤ) = (m : ℤ) * ((C01.sum : ℤ) - (B01.sum : ℤ)) := by
      have hΔz : (Δ0 : ℤ) = (B01.sum : ℤ) - (C01.sum : ℤ) := by dsimp [Δ0]; clear * - hgt; omega
      have hw1z : (w1 : ℤ) = 1 := rfl
      have hv1z : (v1 : ℤ) = 1 + (m : ℤ) * (Δ0 : ℤ) := by
        change ((1 + m * Δ0 : ℕ) : ℤ) = _; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      rw [hw1z, hv1z, hΔz]; ring
    have hT1 : HasMultiTreeEdgeAt (w1 + m * B01.sum) (w1 ::ₘ B01.map (m * ·))
        (v1 ::ₘ C01.map (m * ·)) w1 v1 := by
      apply hasMultiTreeEdgeAt_of_ne (by dsimp [w1]; omega) (by dsimp [v1]; omega)
        (by dsimp [w1, v1]; nlinarith only [hm, hΔ0_pos]) hbr_ne hcr_ne hbr_pos hcr_pos
        (by simp [multiset_map_mul_sum])
      · simp only [multiset_map_mul_sum]; dsimp [w1, v1, Δ0]
        have : m * (B01.sum - C01.sum) + m * C01.sum = m * B01.sum := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        omega
      · have habs1 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = m * Δ0 := by
          dsimp [w1, v1, Δ0]; omega
        have habs2 : Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)) = Δ0 := by
          dsimp [Δ0]; omega
        rw [habs1, hgcd_scale Δ0, ← habs2]
        simp only [Multiset.card_map]
        have hmin : min w1 v1 = 1 := by dsimp [w1, v1]; omega
        rw [hmin]
        have hmax : max B01.sum C01.sum = B01.sum := max_eq_left (by omega)
        rw [hmax] at hgcd
        have hd1_sub : w1 + m * B01.sum - 1 = m * B01.sum := by dsimp [w1]; omega
        rw [hd1_sub, mul_assoc]
        exact Nat.mul_le_mul_left m hgcd
    exact part2_2edge_glue_driver hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
      hBsum hCsum hcard hB_split hC_split hf1 (by dsimp [w1]; omega) hw1_lt
      (by dsimp [v1]; omega) hv1_lt hdiff_eq hT1

/-- Singleton-star `T₁` (`k = 0`) driver: when `p - 1 ≤ C0.card - 1` and `minSum (C0.erase c_gl) (p - 1) ≤ b0 - 1`. -/
private lemma part2_2edge_star_k0 {d p q s m r b0 c0 c_gl : ℕ}
    {B0 C0 C01 C02 : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hp3 : 3 ≤ p) (hpqs : p + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y)
    (hb0_pos : 1 ≤ b0) (hc0_pos : 1 ≤ c0)
    (hBsum : (r + m * b0) + m * B0.sum = d)
    (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = p + q)
    (hC_split : C0 = c_gl ::ₘ (C01 + C02))
    (hC01_card : C01.card = p - 1)
    (hC01_le : C01.sum ≤ b0 - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hr_pos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hcop; omega
  have hcgl_pos : 1 ≤ c_gl := hC0_pos c_gl (by rw [hC_split]; exact Multiset.mem_cons_self _ _)
  let w1 := 1 + m * C01.sum
  let v1 := 1
  have hC01_lt : C01.sum + 1 ≤ b0 := by clear * - hC01_le hb0_pos; omega
  have hw1_lt : w1 < r + m * b0 := by dsimp [w1]; nlinarith only [hm, hr_pos, hC01_lt]
  have hv1_lt : v1 < m * c_gl := by dsimp [v1]; nlinarith only [hm, hcgl_pos]
  have hT1 : HasMultiTreeEdgeAt (w1 + m * (0 : Multiset ℕ).sum)
      (w1 ::ₘ (0 : Multiset ℕ).map (m * ·)) (v1 ::ₘ C01.map (m * ·)) w1 v1 := by
    have hcr_pos : ∀ y ∈ C01.map (m * ·), 0 < y := by
      intro y hy; rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
      have hu1 := hC0_pos u (by rw [hC_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hu)))
      nlinarith only [hm, hu1]
    have hst := singleton_star_edgeAt (d := w1) (v1 := 1) (cr := C01.map (m * ·))
      (by omega) hcr_pos (by simp [w1, multiset_map_mul_sum])
    simpa [v1] using hst
  exact part2_2edge_glue_driver hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
    hBsum hCsum hcard (by simp : B0 = 0 + B0) hC_split (by simp [hC01_card]; omega)
    (by dsimp [w1]; omega) hw1_lt (by dsimp [v1]; omega) hv1_lt
    (by dsimp [w1, v1]; simp) hT1

/-- Singleton-star `T₁` (`kc = 0`) driver: when `p - 1 ≤ B0.card` and `minSum B0 (p - 1) ≤ c_gl - 1`. -/
private lemma part2_2edge_star_kc0 {d p q s m r b0 c0 c_gl : ℕ}
    {B0 C0 B01 B02 C02 : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hp3 : 3 ≤ p) (hpqs : p + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y)
    (hb0_pos : 1 ≤ b0) (hc0_pos : 1 ≤ c0)
    (hBsum : (r + m * b0) + m * B0.sum = d)
    (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = p + q)
    (hB_split : B0 = B01 + B02)
    (hC_split : C0 = c_gl ::ₘ C02)
    (hB01_card : B01.card = p - 1)
    (hB01_le : B01.sum ≤ c_gl - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hr_pos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hcop; omega
  let w1 := 1
  let v1 := 1 + m * B01.sum
  have hw1_lt : w1 < r + m * b0 := by dsimp [w1]; nlinarith only [hm, hr_pos, hb0_pos]
  have hv1_lt : v1 < m * c_gl := by
    have hcgl_pos : 1 ≤ c_gl := hC0_pos c_gl (by rw [hC_split]; exact Multiset.mem_cons_self _ _)
    have hB01_lt : B01.sum + 1 ≤ c_gl := by clear * - hB01_le hcgl_pos; omega
    dsimp [v1]; nlinarith only [hm, hB01_lt]
  have hT1 : HasMultiTreeEdgeAt (w1 + m * B01.sum) (w1 ::ₘ B01.map (m * ·))
      (v1 ::ₘ (0 : Multiset ℕ).map (m * ·)) w1 v1 := by
    have hbr_pos : ∀ x ∈ B01.map (m * ·), 0 < x := by
      intro x hx; rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
      have hu1 := hB0_pos u (by rw [hB_split]; exact Multiset.mem_add.mpr (Or.inl hu))
      nlinarith only [hm, hu1]
    have hst := edgeAt_symm (singleton_star_edgeAt (d := v1) (v1 := 1) (cr := B01.map (m * ·))
      (by omega) hbr_pos (by simp [v1, multiset_map_mul_sum]))
    simpa [w1, v1] using hst
  exact part2_2edge_glue_driver hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
    hBsum hCsum hcard hB_split (by simpa using hC_split : C0 = c_gl ::ₘ (0 + C02))
    (by simp [hB01_card]; omega) (by dsimp [w1]; omega) hw1_lt
    (by dsimp [v1]; omega) hv1_lt (by dsimp [w1, v1]; simp) hT1

/-- Unpack the `m`-divisibility structure when `4 ≤ w` and `2 ≤ m = ((B.erase w) + (C.erase v)).gcd`. -/
private lemma unpack_m_structure {d w v : ℕ} {B C : Multiset ℕ}
    (hB : Branch d B) (hC : Branch d C)
    (hBcard : 4 ≤ B.card) (hCcard : 4 ≤ C.card)
    (hw_mem : w ∈ B) (hBmax : ∀ x ∈ B, x ≤ w)
    (hv_mem : v ∈ C) (hCmax : ∀ y ∈ C, y ≤ v)
    (hvw : v ≤ w)
    (hm2 : 2 ≤ ((B.erase w) + (C.erase v)).gcd) :
    let m := ((B.erase w) + (C.erase v)).gcd
    ∃ (B0 C0 : Multiset ℕ) (r b0 c0 : ℕ),
      2 ≤ m ∧ 1 ≤ r ∧ r < m ∧ Nat.Coprime r m ∧
      1 ≤ c0 ∧ c0 ≤ b0 ∧
      w = r + m * b0 ∧ v = r + m * c0 ∧
      B = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      C = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      3 ≤ B0.card ∧ 3 ≤ C0.card ∧
      (∀ x ∈ B0, 1 ≤ x ∧ x ≤ b0) ∧
      (∀ y ∈ C0, 1 ≤ y ∧ y ≤ c0) ∧
      (r + m * b0) + m * B0.sum = d ∧
      (r + m * c0) + m * C0.sum = d ∧
      (B0 + C0).gcd = 1 := by
  intro m
  have hm_pos : 0 < m := by clear * - hm2; omega
  let Bp := B.erase w
  let Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hw_mem).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hv_mem).symm
  have hBp_dvd : ∀ x ∈ Bp, m ∣ x := fun x hx =>
    Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
  have hCp_dvd : ∀ y ∈ Cp, m ∣ y := fun y hy =>
    Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
  let B0 := Bp.map (· / m)
  let C0 := Cp.map (· / m)
  have hB0_map : B0.map (m * ·) = Bp := (multiset_div_gcd hm_pos hBp_dvd).1
  have hC0_map : C0.map (m * ·) = Cp := (multiset_div_gcd hm_pos hCp_dvd).1
  have hB0_sum : m * B0.sum = Bp.sum := by
    rw [mul_comm]; exact (multiset_div_gcd hm_pos hBp_dvd).2
  have hC0_sum : m * C0.sum = Cp.sum := by
    rw [mul_comm]; exact (multiset_div_gcd hm_pos hCp_dvd).2
  let r := d % m
  have hr_lt : r < m := Nat.mod_lt d hm_pos
  have hw_sum : w + m * B0.sum = d := by
    have := congrArg Multiset.sum hB_eq; rw [hB.2.1, Multiset.sum_cons, ← hB0_sum] at this; exact this.symm
  have hv_sum : v + m * C0.sum = d := by
    have := congrArg Multiset.sum hC_eq; rw [hC.2.1, Multiset.sum_cons, ← hC0_sum] at this; exact this.symm
  have hw_mod : w % m = r := by
    dsimp [r]; rw [← hw_sum, Nat.add_mul_mod_self_left]
  have hv_mod : v % m = r := by
    dsimp [r]; rw [← hv_sum, Nat.add_mul_mod_self_left]
  let b0 := w / m
  let c0 := v / m
  have hw_eq : w = r + m * b0 := by
    have := Nat.div_add_mod w m; dsimp [b0]; rw [hw_mod] at this; clear * - this; omega
  have hv_eq : v = r + m * c0 := by
    have := Nat.div_add_mod v m; dsimp [c0]; rw [hv_mod] at this; clear * - this; omega
  have hcop : Nat.Coprime r m := by
    apply Nat.eq_one_of_dvd_one
    rw [← hB.2.2.2]
    apply Multiset.dvd_gcd.mpr
    intro x hx
    rw [hB_eq] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · rw [hw_eq]
      exact dvd_add (Nat.gcd_dvd_left r m) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right r m) b0)
    · exact dvd_trans (Nat.gcd_dvd_right r m) (hBp_dvd x hx')
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, Nat.coprime_zero_left] at hcop; clear * - hcop hm2; omega
  have hB0_card : 3 ≤ B0.card := by
    have : B.card = Bp.card + 1 := by rw [hB_eq, Multiset.card_cons]
    simp only [B0, Multiset.card_map]; clear * - hBcard this; omega
  have hC0_card : 3 ≤ C0.card := by
    have : C.card = Cp.card + 1 := by rw [hC_eq, Multiset.card_cons]
    simp only [C0, Multiset.card_map]; clear * - hCcard this; omega
  have hB0_bd : ∀ x ∈ B0, 1 ≤ x ∧ x ≤ b0 := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hu_B : u ∈ B := Multiset.mem_of_mem_erase hu
    have hu_pos : 0 < u := hB.1 u hu_B
    have hu_dvd : m ∣ u := hBp_dvd u hu
    have hu_le : u ≤ w := hBmax u hu_B
    rcases hu_dvd with ⟨k, rfl⟩
    have hk_eq : m * k / m = k := Nat.mul_div_cancel_left k hm_pos
    rw [hk_eq]
    refine ⟨?_, ?_⟩
    · by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hu_pos; omega
    · by_contra hgt
      have h1 : b0 + 1 ≤ k := by omega
      have h2 : m * (b0 + 1) ≤ m * k := Nat.mul_le_mul_left m h1
      nlinarith only [hw_eq, hr_lt, hu_le, h2]
  have hC0_bd : ∀ y ∈ C0, 1 ≤ y ∧ y ≤ c0 := by
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
    have hu_C : u ∈ C := Multiset.mem_of_mem_erase hu
    have hu_pos : 0 < u := hC.1 u hu_C
    have hu_dvd : m ∣ u := hCp_dvd u hu
    have hu_le : u ≤ v := hCmax u hu_C
    rcases hu_dvd with ⟨k, rfl⟩
    have hk_eq : m * k / m = k := Nat.mul_div_cancel_left k hm_pos
    rw [hk_eq]
    refine ⟨?_, ?_⟩
    · by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hu_pos; omega
    · by_contra hgt
      have h1 : c0 + 1 ≤ k := by omega
      have h2 : m * (c0 + 1) ≤ m * k := Nat.mul_le_mul_left m h1
      nlinarith only [hv_eq, hr_lt, hu_le, h2]
  have hc0_pos : 1 ≤ c0 := by
    have hC0_ne : C0 ≠ 0 := Multiset.card_pos.mp (by clear * - hC0_card; omega)
    rcases Multiset.exists_mem_of_ne_zero hC0_ne with ⟨y, hy⟩
    have ⟨h1, h2⟩ := hC0_bd y hy; clear * - h1 h2; omega
  have hc0_le_b0 : c0 ≤ b0 := by
    by_contra hgt
    have h1 : b0 + 1 ≤ c0 := by clear * - hgt; omega
    have h2 : m * (b0 + 1) ≤ m * c0 := Nat.mul_le_mul_left m h1
    nlinarith only [hw_eq, hv_eq, hvw, h2, hm_pos]
  have hgcd0 : (B0 + C0).gcd = 1 := by
    set g := (B0 + C0).gcd
    have hmg_dvd : m * g ∣ m := by
      apply Multiset.dvd_gcd.mpr
      intro x hx
      rcases Multiset.mem_add.mp hx with hxB | hxC
      · change x ∈ Bp at hxB; rw [← hB0_map] at hxB
        rcases Multiset.mem_map.mp hxB with ⟨u, hu, rfl⟩
        exact Nat.mul_dvd_mul_left m (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu)))
      · change x ∈ Cp at hxC; rw [← hC0_map] at hxC
        rcases Multiset.mem_map.mp hxC with ⟨u, hu, rfl⟩
        exact Nat.mul_dvd_mul_left m (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hu)))
    have hg_le : g ≤ 1 := by
      have hg_pos : 0 < g := by
        apply multiset_gcd_pos
        · exact Multiset.card_pos.mp (by simp only [Multiset.card_add]; clear * - hB0_card; omega)
        · intro x hx
          rcases Multiset.mem_add.mp hx with h1 | h2
          · have := (hB0_bd x h1).1; clear * - this; omega
          · have := (hC0_bd x h2).1; clear * - this; omega
      have hle := Nat.le_of_dvd hm_pos hmg_dvd
      nlinarith only [hm_pos, hg_pos, hle]
    have hg_pos : 0 < g := multiset_gcd_pos
      (Multiset.card_pos.mp (by simp only [Multiset.card_add]; clear * - hB0_card; omega))
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · have := (hB0_bd x h1).1; clear * - this; omega
        · have := (hC0_bd x h2).1; clear * - this; omega)
    clear * - hg_le hg_pos; omega
  exact ⟨B0, C0, r, b0, c0, hm2, hr_pos, hr_lt, hcop, hc0_pos, hc0_le_b0, hw_eq, hv_eq,
    by rw [hB_eq, hw_eq, hB0_map], by rw [hC_eq, hv_eq, hC0_map],
    hB0_card, hC0_card, hB0_bd, hC0_bd, by rwa [← hw_eq], by rwa [← hv_eq], hgcd0⟩

/-- Case 2A `p = 3` solver. -/
private lemma part2A_p3 {d q s m r b0 c0 : ℕ} {B0 C0 : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hpqs : 3 + q + s = d)
    (hB0_ge2 : ∀ x ∈ B0, 2 ≤ x) (hC0_ge2 : ∀ y ∈ C0, 2 ≤ y)
    (hB0_le : ∀ x ∈ B0, x ≤ b0) (hC0_le : ∀ y ∈ C0, y ≤ c0)
    (hcb : c0 ≤ b0) (hB0_card3 : 3 ≤ B0.card) (hC0_card3 : 3 ≤ C0.card)
    (hBsum : (r + m * b0) + m * B0.sum = d)
    (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = 3 + q)
    (hgcd0 : (B0 + C0).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB0_pos : ∀ x ∈ B0, 1 ≤ x := fun x hx => by have := hB0_ge2 x hx; clear * - this; omega
  have hC0_pos : ∀ y ∈ C0, 1 ≤ y := fun y hy => by have := hC0_ge2 y hy; clear * - this; omega
  have hC0_ne : C0 ≠ 0 := Multiset.card_pos.mp (by clear * - hC0_card3; omega)
  rcases multiset_max_exists hC0_ne with ⟨c_gl, hcgl_mem, hcgl_max⟩
  have hcgl_2 : 2 ≤ c_gl := hC0_ge2 c_gl hcgl_mem
  have hc0_2 : 2 ≤ c0 := by have h1 := hC0_ge2 c_gl hcgl_mem; have h2 := hC0_le c_gl hcgl_mem; clear * - h1 h2; omega
  have hb0_2 : 2 ≤ b0 := by clear * - hc0_2 hcb; omega
  let Crem := C0.erase c_gl
  have hCrem_card : 2 ≤ Crem.card := by
    have h1 := Multiset.card_erase_of_mem hcgl_mem
    rw [Nat.pred_eq_sub_one] at h1; dsimp [Crem]; clear * - h1 hC0_card3; omega
  -- Helper: any pair (x ∈ B0, y ∈ Crem) with x ≠ y and x ≤ y + c_gl - 1 closes immediately!
  have hpair_ok : ∀ x ∈ B0, ∀ y ∈ Crem, x ≠ y → x ≤ y + c_gl - 1 →
      ∃ x' y' z' : Perm (Fin d),
        fullCycleType x' = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y' = (r + m * b0) ::ₘ B0.map (m * ·) ∧
        fullCycleType z' = (r + m * c0) ::ₘ C0.map (m * ·) ∧
        x' * y' * z' = 1 ∧ Transitive x' y' z' := by
    intro x hx y hy hne hle
    have hB_sp : B0 = {x} + B0.erase x := by rw [Multiset.singleton_add, Multiset.cons_erase hx]
    have hC_sp : C0 = c_gl ::ₘ ({y} + Crem.erase y) := by
      rw [Multiset.singleton_add, Multiset.cons_erase hy, Multiset.cons_erase hcgl_mem]
    have hy_le : y ≤ b0 := le_trans (hC0_le y (Multiset.mem_of_mem_erase hy)) hcb
    have hx2 := hB0_ge2 x hx
    apply part2_2edge_ne_driver hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos
      (by clear * - hb0_2; omega) (by clear * - hc0_2; omega) hBsum hCsum hcard hB_sp hC_sp (by simp)
      (Multiset.singleton_ne_zero x) (Multiset.singleton_ne_zero y)
      (by simpa using hne)
      (by simp only [Multiset.sum_singleton]; clear * - hy_le hx2; omega)
      (by simp only [Multiset.sum_singleton]; clear * - hle hcgl_2; omega)
    · simp only [Multiset.sum_singleton, Multiset.card_singleton]
      set g := ((Int.natAbs ((x : ℤ) - (y : ℤ))) ::ₘ ({x} + {y})).gcd
      have hgx : g ∣ x := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self x))))
      have hgy : g ∣ y := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self y))))
      rcases hgx with ⟨kx, hkx⟩; rcases hgy with ⟨ky, hky⟩
      have hkx_pos : 0 < kx := by
        by_contra h0
        have hkx0 : kx = 0 := by clear * - h0; omega
        rw [hkx0, mul_zero] at hkx; clear * - hkx hx2; omega
      have hky_pos : 0 < ky := by
        have hy2 := hC0_ge2 y (Multiset.mem_of_mem_erase hy)
        by_contra h0
        have hky0 : ky = 0 := by clear * - h0; omega
        rw [hky0, mul_zero] at hky; clear * - hky hy2; omega
      have hne_k : kx ≠ ky := by intro heq; apply hne; rw [hkx, hky, heq]
      have hmax_k : 2 ≤ max kx ky := by clear * - hkx_pos hky_pos hne_k; omega
      have hmax_xy : g * max kx ky = max x y := by rw [hkx, hky, Nat.mul_max_mul_left]
      rw [← hmax_xy]; exact Nat.mul_le_mul_left g hmax_k
  -- Try Star k = 0 and Star kc = 0 on (w, m * c_gl)
  by_cases hst1 : minSum (Crem.sort (· ≤ ·)) 2 ≤ b0 - 1
  · rcases multiset_split_minSum Crem 2 hCrem_card with ⟨C01, C02, hCs, hC01c, hC01s, _, _⟩
    exact part2_2edge_star_k0 hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos
      (by clear * - hb0_2; omega) (by clear * - hc0_2; omega)
      hBsum hCsum hcard (by rw [← hCs]; exact (Multiset.cons_erase hcgl_mem).symm) hC01c (by rw [hC01s]; exact hst1)
  · by_cases hst2 : minSum (B0.sort (· ≤ ·)) 2 ≤ c_gl - 1
    · rcases multiset_split_minSum B0 2 (by clear * - hB0_card3; omega) with ⟨B01, B02, hBs, hB01c, hB01s, _, _⟩
      exact part2_2edge_star_kc0 hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos
        (by clear * - hb0_2; omega) (by clear * - hc0_2; omega)
        hBsum hCsum hcard hBs (Multiset.cons_erase hcgl_mem).symm hB01c (by rw [hB01s]; exact hst2)
    · have hB0_ne : B0 ≠ 0 := Multiset.card_pos.mp (by clear * - hB0_card3; omega)
      have hCrem_ne : Crem ≠ 0 := Multiset.card_pos.mp (by clear * - hCrem_card; omega)
      rcases multiset_min_exists hB0_ne with ⟨xmin, hxmin_mem, hxmin_le⟩
      rcases multiset_max_exists hCrem_ne with ⟨ymax, hymax_mem, hymax_le⟩
      by_cases hle_xy : xmin ≤ ymax + c_gl - 1
      · by_cases hne_xy : xmin ≠ ymax
        · exact hpair_ok xmin hxmin_mem ymax hymax_mem hne_xy hle_xy
        · push Not at hne_xy
          by_cases hex_x : ∃ x ∈ B0, x ≠ xmin ∧ x ≤ ymax + c_gl - 1
          · rcases hex_x with ⟨x, hx, hne, hle⟩; exact hpair_ok x hx ymax hymax_mem (hne_xy ▸ hne) hle
          · by_cases hex_y : ∃ y ∈ Crem, y ≠ xmin
            · rcases hex_y with ⟨y, hy, hne⟩
              have hy_lt : y < ymax := by
                have := hymax_le y hy; clear * - this hne hne_xy; omega
              have hymax_cgl : ymax ≤ c_gl := hcgl_max ymax (Multiset.mem_of_mem_erase hymax_mem)
              have hy2 : 2 ≤ y := hC0_ge2 y (Multiset.mem_of_mem_erase hy)
              exact hpair_ok xmin hxmin_mem y hy hne.symm (by clear * - hne_xy hy_lt hymax_cgl hcgl_2 hy2; omega)
            · -- Crem = [a^(b-1)] where a = xmin = ymax, and every x ∈ B0 is a or ≥ a + c_gl
              set a := xmin
              have hCrem_all : ∀ y ∈ Crem, y = a := fun y hy => by
                by_contra hne; exact hex_y ⟨y, hy, hne⟩
              have hB_dich : ∀ x ∈ B0, x = a ∨ a + c_gl ≤ x := fun x hx => by
                by_cases hxa : x = a
                · exact Or.inl hxa
                · right; by_contra hlt; exact hex_x ⟨x, hx, hxa, by clear * - hlt hne_xy hcgl_2; omega⟩
              have ha_le_cgl : a ≤ c_gl := by
                rw [hne_xy]; exact hcgl_max ymax (Multiset.mem_of_mem_erase hymax_mem)
              by_cases ha_lt_cgl : a < c_gl
              · rcases multiset_max_exists hB0_ne with ⟨b_gl, hbgl_mem, hbgl_max⟩
                have ha_er : a ∈ B0.erase b_gl := by
                  by_cases hba : b_gl = a
                  · have hB_all : ∀ x ∈ B0, x = a := fun x hx => by
                      have h1 := hxmin_le x hx; have h2 := hbgl_max x hx; clear * - h1 h2 hba; omega
                    have hcnt : B0.count a = B0.card := by
                      have hrep := multiset_eq_replicate_of_all_eq hB_all
                      conv_lhs => rw [hrep]
                      exact Multiset.count_replicate_self a B0.card
                    rw [hba]; exact Multiset.count_pos.mp (by rw [Multiset.count_erase_self, hcnt]; clear * - hB0_card3; omega)
                  · exact (Multiset.mem_erase_of_ne (Ne.symm hba)).mpr hxmin_mem
                by_cases hcgl_lt : c_gl - a < b_gl
                · -- Flipped side (v, m * b_gl) with B01 = {c_gl}, C01 = {a}
                  apply realizable_swap_bc
                  have hB_sp : C0 = {c_gl} + Crem := by rw [Multiset.singleton_add, Multiset.cons_erase hcgl_mem]
                  have hC_sp : B0 = b_gl ::ₘ ({a} + (B0.erase b_gl).erase a) := by
                    rw [Multiset.singleton_add, Multiset.cons_erase ha_er, Multiset.cons_erase hbgl_mem]
                  apply part2_2edge_ne_driver hm hr hcop (le_refl 3) hpqs hC0_pos hB0_pos
                    (by clear * - hc0_2; omega) (by clear * - hb0_2; omega) hCsum hBsum (by clear * - hcard; omega) hB_sp hC_sp (by simp)
                    (Multiset.singleton_ne_zero c_gl) (Multiset.singleton_ne_zero a)
                    (by simp; clear * - ha_lt_cgl; omega)
                    (by simp; clear * - ha_lt_cgl hc0_2; omega)
                    (by simp; clear * - hcgl_lt ha_lt_cgl; omega)
                  · simp only [Multiset.sum_singleton, Multiset.card_singleton]
                    set g := ((Int.natAbs ((c_gl : ℤ) - (a : ℤ))) ::ₘ ({c_gl} + {a})).gcd
                    have hgc : g ∣ c_gl := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
                    have hga : g ∣ a := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
                    rcases hgc with ⟨kc, hkc⟩; rcases hga with ⟨ka, hka⟩
                    have hka_pos : 0 < ka := by
                      have ha2 := hB0_ge2 a hxmin_mem
                      by_contra h0
                      have hka0 : ka = 0 := by clear * - h0; omega
                      rw [hka0, mul_zero] at hka; clear * - hka ha2; omega
                    have hlt_k : ka < kc := by nlinarith only [hkc, hka, ha_lt_cgl]
                    have hmax_xy : g * kc = max c_gl a := by rw [max_eq_left (le_of_lt ha_lt_cgl), hkc]
                    rw [← hmax_xy]; exact Nat.mul_le_mul_left g (by clear * - hka_pos hlt_k; omega)
                · -- b_gl ≤ c_gl - a => b_gl < c_gl => B0 = [a^A] and 2 * a ≤ c_gl!
                  have hbgl_a : b_gl = a := by
                    have ha2 := hB0_ge2 a hxmin_mem
                    rcases hB_dich b_gl hbgl_mem with h1 | h2
                    · exact h1
                    · clear * - hcgl_lt h2 ha2; omega
                  have hB_all : ∀ x ∈ B0, x = a := fun x hx => by
                    have h1 := hxmin_le x hx; have h2 := hbgl_max x hx; clear * - h1 h2 hbgl_a; omega
                  have hminB : minSum (B0.sort (· ≤ ·)) 2 = 2 * a := by
                    have := minSum_of_all_eq (L := B0.sort (· ≤ ·)) (c := a) (k := 2)
                      (fun x hx => hB_all x (by simpa using hx)) (by simp; clear * - hB0_card3; omega)
                    simpa using this
                  have hcgl_eq : c_gl = 2 * a := by clear * - hst2 hminB hcgl_lt hbgl_a; omega
                  have ha_dvd : a ∣ (B0 + C0).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
                    rcases Multiset.mem_add.mp hx with hB | hC
                    · rw [hB_all x hB]
                    · rw [← Multiset.cons_erase hcgl_mem] at hC
                      rcases Multiset.mem_cons.mp hC with rfl | hC'
                      · rw [hcgl_eq]; exact dvd_mul_left a 2
                      · rw [hCrem_all x hC'])
                  rw [hgcd0] at ha_dvd
                  have := Nat.le_of_dvd Nat.one_pos ha_dvd
                  have ha2 := hB0_ge2 a hxmin_mem; clear * - this ha2; omega
              · -- a = c_gl: C0 = [a^b], every x ∈ B0 is a or ≥ 2 * a
                have ha_eq : a = c_gl := by clear * - ha_le_cgl ha_lt_cgl; omega
                have hminC : minSum (Crem.sort (· ≤ ·)) 2 = 2 * a := by
                  have := minSum_of_all_eq (L := Crem.sort (· ≤ ·)) (c := a) (k := 2)
                    (fun y hy => hCrem_all y (by simpa using hy)) (by simp; exact hCrem_card)
                  simpa using this
                have hb0_le_2a : b0 ≤ 2 * a := by clear * - hst1 hminC; omega
                have ha_dvd : a ∣ (B0 + C0).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
                  rcases Multiset.mem_add.mp hx with hB | hC
                  · rcases hB_dich x hB with rfl | hge
                    · exact dvd_refl a
                    · have hle := hB0_le x hB
                      have hx2a : x = 2 * a := by clear * - hge hle hb0_le_2a ha_eq; omega
                      rw [hx2a]; exact dvd_mul_left a 2
                  · rw [← Multiset.cons_erase hcgl_mem] at hC
                    rcases Multiset.mem_cons.mp hC with rfl | hC'
                    · rw [ha_eq]
                    · rw [hCrem_all x hC'])
                rw [hgcd0] at ha_dvd
                have := Nat.le_of_dvd Nat.one_pos ha_dvd
                have ha2 := hB0_ge2 a hxmin_mem; clear * - this ha2; omega
      · -- xmin ≥ ymax + c_gl => minSum Crem 2 ≤ 2 * ymax ≤ xmin ≤ b0
        have hminC_le : minSum (Crem.sort (· ≤ ·)) 2 ≤ 2 * ymax := by
          have h1 := list_sum_le_length_mul (L := (Crem.sort (· ≤ ·)).take 2) (a := ymax)
            (fun y hy => hymax_le y (by have := List.mem_of_mem_take hy; simpa using this))
          have h2 : ((Crem.sort (· ≤ ·)).take 2).length = 2 :=
            List.length_take_of_le (by simp; exact hCrem_card)
          dsimp [minSum]; rw [h2] at h1; exact h1
        have hymax_cgl : ymax ≤ c_gl := hcgl_max ymax (Multiset.mem_of_mem_erase hymax_mem)
        have hxmin_b0 : xmin ≤ b0 := hB0_le xmin hxmin_mem
        have hb0_eq : b0 = 2 * c_gl := by clear * - hst1 hminC_le hle_xy hymax_cgl hxmin_b0; omega
        have hymax_eq : ymax = c_gl := by clear * - hst1 hminC_le hle_xy hymax_cgl hxmin_b0; omega
        have hxmin_eq : xmin = 2 * c_gl := by clear * - hst1 hminC_le hle_xy hymax_cgl hxmin_b0; omega
        have hCrem_all : ∀ y ∈ Crem, y = c_gl := by
          by_contra hno
          push Not at hno
          rcases hno with ⟨y0, hy0_mem, hy0_ne⟩
          have hy0_lt : y0 < c_gl := by
            have := hymax_le y0 hy0_mem; clear * - this hymax_eq hy0_ne; omega
          -- Since y0 ∈ Crem and Crem.card ≥ 2, minSum Crem 2 ≤ y0 + c_gl < 2 * c_gl = b0!
          have hy0_er_ne : Crem.erase y0 ≠ 0 := Multiset.card_pos.mp (by
            rw [Multiset.card_erase_of_mem hy0_mem, Nat.pred_eq_sub_one]; clear * - hCrem_card; omega)
          rcases Multiset.exists_mem_of_ne_zero hy0_er_ne with ⟨y1, hy1_mem⟩
          have hsub : {y0, y1} ≤ Crem := by
            rw [← Multiset.cons_erase hy0_mem]
            exact Multiset.cons_le_cons y0 (Multiset.singleton_le.mpr hy1_mem)
          have hms := minSum_le_submultiset_sum (k := 2) hsub (by simp) (by clear * - hCrem_card; omega)
          have hy1_le : y1 ≤ c_gl := hymax_eq ▸ hymax_le y1 (Multiset.mem_of_mem_erase hy1_mem)
          simp at hms; clear * - hms hy0_lt hy1_le hb0_eq hst1; omega
        have hcgl_dvd : c_gl ∣ (B0 + C0).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
          rcases Multiset.mem_add.mp hx with hB | hC
          · have h1 := hxmin_le x hB; have h2 := hB0_le x hB
            have : x = 2 * c_gl := by clear * - h1 h2 hxmin_eq hb0_eq; omega
            rw [this]; exact dvd_mul_left c_gl 2
          · rw [← Multiset.cons_erase hcgl_mem] at hC
            rcases Multiset.mem_cons.mp hC with rfl | hC'
            · exact dvd_refl _
            · rw [hCrem_all x hC'])
        rw [hgcd0] at hcgl_dvd
        have := Nat.le_of_dvd Nat.one_pos hcgl_dvd
        clear * - this hcgl_2; omega

/-- General two-sided `m`-star gluing of a prefix-feasible `(Y_base, Z_base)` onto
    an unconditional Coprime-`m` multi-tree on `F2` via white vertex `i = 0` (`w_c ≤ b0`). -/
private lemma part2B_c2k_both_glue_mt_y {d p q s m r b0 c0 w_c : ℕ}
    {B0 C0 B01 B0_rem C01 C0_rem : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hpqs : p + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y)
    (_hc0_pos : 1 ≤ c0)
    (hBsum : (r + m * b0) + m * B0.sum = d)
    (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = p + q)
    (Y_base Z_base : List ℕ) (hk2 : 2 ≤ Y_base.length)
    (hZ_len : Z_base.length = Y_base.length)
    (hY_pos : ∀ x ∈ Y_base, 1 ≤ x) (hZ_pos : ∀ y ∈ Z_base, 1 ≤ y)
    (hYZ_sum : Y_base.sum = Z_base.sum)
    (hpref : ∀ i : Fin Y_base.length,
      let Qprev : ℤ := ∑ j : Fin Y_base.length,
        if j.val < i.val then (Z_base[j.val]'(by omega) : ℤ) - (Y_base[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Z_base[i.val]'(by omega) : ℤ) - (Y_base[i.val] : ℤ))
      0 ≤ Qcur ∧ Qprev ≤ (Y_base[i.val] : ℤ) - 1)
    (rz1 rz2 ry1 ry2 : Fin Y_base.length → ℕ)
    (hf1_eq : Y_base.length + (∑ i : Fin Y_base.length, rz1 i) + (∑ i : Fin Y_base.length, ry1 i) = p)
    (hwc_eq : w_c = Y_base[0]'(by clear * - hk2; omega) +
      (ry1 ⟨0, by clear * - hk2; omega⟩ + ry2 ⟨0, by clear * - hk2; omega⟩))
    (hwc_le : w_c ≤ b0)
    (hB0_eq : B0 = B01 + B0_rem)
    (hC0_eq : C0 = C01 + C0_rem)
    (hB01_eq : w_c ::ₘ B01 =
      Multiset.ofList (List.ofFn fun i : Fin Y_base.length => Y_base[i.val] + (ry1 i + ry2 i)) +
      Multiset.replicate ((∑ i : Fin Y_base.length, rz1 i) + (∑ i : Fin Y_base.length, rz2 i)) 1)
    (hC01_eq : C01 =
      Multiset.ofList (List.ofFn fun i : Fin Y_base.length => Z_base[i.val]'(by omega) + (rz1 i + rz2 i)) +
      Multiset.replicate ((∑ i : Fin Y_base.length, ry1 i) + (∑ i : Fin Y_base.length, ry2 i)) 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hr_pos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hcop; clear * - hcop hm; omega
  let k := Y_base.length
  let Ym := Y_base.map (m * ·)
  let Zm := Z_base.map (m * ·)
  have hYm_len : Ym.length = k := by simp [Ym, k]
  have hZm_len : Zm.length = Ym.length := by simp [Zm, Ym, hZ_len]
  have hmap_sum : ∀ L : List ℕ, (L.map (m * ·)).sum = m * L.sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih => simp [ih, mul_add]
  have hYm_sum : Ym.sum = m * Y_base.sum := hmap_sum Y_base
  have hZm_sum : Zm.sum = m * Z_base.sum := hmap_sum Z_base
  have hYm_ge2 : ∀ x ∈ Ym, 2 ≤ x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have := hY_pos u hu; nlinarith only [hm, this]
  have hZm_ge2 : ∀ y ∈ Zm, 2 ≤ y := by
    intro y hy; rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
    have := hZ_pos u hu; nlinarith only [hm, this]
  have hpref_m : ∀ i : Fin Ym.length,
      let Qprev : ℤ := ∑ j : Fin Ym.length,
        if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Zm[i.val]'(by omega) : ℤ) - (Ym[i.val] : ℤ))
      0 ≤ (0 : ℤ) + Qcur ∧ (0 : ℤ) + Qprev ≤ (Ym[i.val] : ℤ) - 2 := by
    intro i
    let i0 : Fin k := ⟨i.val, by have := i.isLt; clear * - this hYm_len; omega⟩
    have hp0 := hpref i0
    dsimp only at hp0 ⊢
    have hq_eq : (∑ j : Fin Ym.length,
        if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0) =
        (m : ℤ) * (∑ j : Fin k,
          if j.val < i0.val then (Z_base[j.val]'(by omega) : ℤ) - (Y_base[j.val] : ℤ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun j _ => ?_)
      simp only [finCongr_apply, Fin.val_cast, i0]
      by_cases hj : j.val < i.val
      · rw [if_pos hj, if_pos hj]
        have hZj : Zm[j.val]'(by omega) = m * Z_base[j.val]'(by clear * - j hYm_len hZ_len; omega) := by
          simp [Zm]
        have hYj : Ym[j.val] = m * Y_base[j.val]'(by clear * - j hYm_len; omega) := by
          simp [Ym]
        rw [hZj, hYj]; simp only [Nat.cast_mul]; ring
      · rw [if_neg hj, if_neg hj, mul_zero]
    have hZi : Zm[i.val]'(by omega) = m * Z_base[i0.val]'(by clear * - i0 hZ_len; omega) := by simp [Zm, i0]
    have hYi : Ym[i.val] = m * Y_base[i0.val] := by simp [Ym, i0]
    rw [hq_eq, hZi, hYi, zero_add, zero_add]
    simp only [Nat.cast_mul]
    have hmz : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    constructor
    · nlinarith only [hmz, hp0.1]
    · nlinarith only [hmz, hp0.2]
  rcases cycle_2k_of_prefix Ym Zm (by rw [hYm_len]; exact hk2) hZm_len hYm_ge2 hZm_ge2
    (by rw [hYm_sum, hZm_sum, hYZ_sum]) 0 (le_refl 0) hpref_m with
    ⟨x₁, y₁, z₁, uE₁, uO₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy₁, hz₁, hx₁, hyd₁, hzd₁, hxsc₁⟩
  let Y_deg : Fin Ym.length → ℕ := fun i => Ym[i.val]
  let Z_deg : Fin Ym.length → ℕ := fun i => Zm[i.val]'(by omega)
  let ry1' : Fin Ym.length → ℕ := fun i => ry1 ⟨i.val, by have := i.isLt; clear * - this hYm_len; omega⟩
  let ry2' : Fin Ym.length → ℕ := fun i => ry2 ⟨i.val, by have := i.isLt; clear * - this hYm_len; omega⟩
  let rz1' : Fin Ym.length → ℕ := fun i => rz1 ⟨i.val, by have := i.isLt; clear * - this hYm_len; omega⟩
  let rz2' : Fin Ym.length → ℕ := fun i => rz2 ⟨i.val, by have := i.isLt; clear * - this hYm_len; omega⟩
  have hfy₁' : fullCycleType y₁ = Multiset.ofList (List.ofFn Y_deg) + 0 := by
    rw [add_zero, hfy₁]; congr 1; exact (List.ofFn_getElem (xs := Ym)).symm
  have hfz₁' : fullCycleType z₁ = Multiset.ofList (List.ofFn Z_deg) + 0 := by
    rw [add_zero, hfz₁]; congr 1
    apply List.ext_getElem (by simp [hZm_len])
    intro j h1 h2; simp [Z_deg]
  have hm1 : 1 ≤ m := by clear * - hm; omega
  rcases c2k_attach_m_stars_y (by rw [hYm_len]; exact hk2) hm1 x₁ y₁ z₁ uE₁ uO₁
    hxyz₁ htr₁ hfx₁ hfy₁' hfz₁' hy₁ hz₁ hx₁ hyd₁ hzd₁ hxsc₁ ry1' ry2' with
    ⟨x₂, y₂, z₂, uE₂, uO₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy₂, hz₂, hx₂, hyd₂, hzd₂, hxsc₂⟩
  have hfz₂' : fullCycleType z₂ = Multiset.ofList (List.ofFn Z_deg) +
      Multiset.replicate ((∑ i : Fin Ym.length, ry1' i) + (∑ i : Fin Ym.length, ry2' i)) m := by
    rw [hfz₂, add_zero]
  rcases c2k_attach_m_stars_z (by rw [hYm_len]; exact hk2) hm1 x₂ y₂ z₂ uE₂ uO₂
    hxyz₂ htr₂ hfx₂ hfy₂ hfz₂' hy₂ hz₂ hx₂ hyd₂ hzd₂ hxsc₂ rz1' rz2' with
    ⟨x₃, y₃, z₃, uE₃, _, hxyz₃, htr₃, hfx₃, hfy₃, hfz₃, hy₃, _, hx₃, _, _, _⟩
  let Ty1 := ∑ i : Fin k, ry1 i
  let Ty2 := ∑ i : Fin k, ry2 i
  let Tz1 := ∑ i : Fin k, rz1 i
  let Tz2 := ∑ i : Fin k, rz2 i
  have hTy1 : (∑ i : Fin Ym.length, ry1' i) = Ty1 :=
    Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
  have hTy2 : (∑ i : Fin Ym.length, ry2' i) = Ty2 :=
    Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
  have hTz1 : (∑ i : Fin Ym.length, rz1' i) = Tz1 :=
    Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
  have hTz2 : (∑ i : Fin Ym.length, rz2' i) = Tz2 :=
    Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
  let i0' : Fin Ym.length := ⟨0, by clear * - hk2 hYm_len; omega⟩
  have hy3_0 : oL y₃ (uE₃ i0') = m * w_c := by
    have h1 := (hy₃ i0').1
    dsimp only [Y_deg, ry1', ry2', i0', Ym] at h1
    rw [h1, hwc_eq]; simp only [List.getElem_map]; ring
  have hxy3_0 : oL x₃ (y₃ (uE₃ i0')) = k + Ty2 + Tz2 := by
    have h1 := (hx₃ i0').2.1
    exact h1.trans (by rw [hTy2, hTz2, hYm_len])
  have hfx₃' : fullCycleType x₃ = p ::ₘ (k + Ty2 + Tz2) ::ₘ
      Multiset.replicate (Ym.sum - 2 * k + (Ty1 + Ty2) * (m - 1) + (Tz1 + Tz2) * (m - 1)) 1 := by
    rw [hfx₃, hTy1, hTy2, hTz1, hTz2, hYm_len]
    have hp_eq : k + Ty1 + Tz1 = p := by dsimp [k, Ty1, Tz1]; clear * - hf1_eq; omega
    rw [hp_eq]
  have hfy₃' : fullCycleType y₃ = (m * w_c) ::ₘ B01.map (m * ·) := by
    rw [hfy₃, add_zero, hTz1, hTz2]
    have h1 : List.ofFn (fun i : Fin Ym.length => Y_deg i + (ry1' i + ry2' i) * m) =
        (List.ofFn fun i : Fin Y_base.length => Y_base[i.val] + (ry1 i + ry2 i)).map (m * ·) := by
      apply List.ext_getElem (by simp [hYm_len, k])
      intro j h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, Y_deg, ry1', ry2', Ym]; ring
    rw [h1, ← Multiset.map_coe, show Multiset.replicate (Tz1 + Tz2) m =
        (Multiset.replicate (Tz1 + Tz2) 1).map (m * ·) by simp,
      ← Multiset.map_add, ← hB01_eq, Multiset.map_cons]
  have hfz₃' : fullCycleType z₃ = C01.map (m * ·) := by
    rw [hfz₃, hTy1, hTy2]
    have h1 : List.ofFn (fun i : Fin Ym.length => Z_deg i + (rz1' i + rz2' i) * m) =
        (List.ofFn fun i : Fin Y_base.length => Z_base[i.val]'(by omega) + (rz1 i + rz2 i)).map (m * ·) := by
      apply List.ext_getElem (by simp [hYm_len, k])
      intro j h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, Z_deg, rz1', rz2', Zm]; ring
    rw [h1, ← Multiset.map_coe, show Multiset.replicate (Ty1 + Ty2) m =
        (Multiset.replicate (Ty1 + Ty2) 1).map (m * ·) by simp,
      ← Multiset.map_add, ← hC01_eq]
  -- Build unconditional Coprime-m MT on F2
  let wT := r + m * (b0 - w_c)
  let vT := r + m * c0
  let d2 := wT + m * B0_rem.sum
  have hwT_pos : 1 ≤ wT := by dsimp [wT]; clear * - hr_pos; omega
  have hwT_mod : wT % m = r := by
    dsimp [wT]; rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hvT_pos : 1 ≤ vT := by dsimp [vT]; clear * - hr_pos; omega
  have hBrem_pos : ∀ x ∈ B0_rem, 1 ≤ x := fun x hx =>
    hB0_pos x (by rw [hB0_eq]; exact Multiset.mem_add.mpr (Or.inr hx))
  have hCrem_pos : ∀ y ∈ C0_rem, 1 ≤ y := fun y hy =>
    hC0_pos y (by rw [hC0_eq]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hB01_sum : w_c + B01.sum = Y_base.sum + (Ty1 + Ty2) + (Tz1 + Tz2) := by
    have h1 := congrArg Multiset.sum hB01_eq
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate,
      smul_eq_mul, mul_one] at h1
    rw [h1, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : (∑ i : Fin k, Y_base[i.val]) = Y_base.sum := by
      rw [← List.sum_ofFn, List.ofFn_getElem]
    rw [h2]
  have hC01_sum : C01.sum = Z_base.sum + (Tz1 + Tz2) + (Ty1 + Ty2) := by
    have h1 := congrArg Multiset.sum hC01_eq
    simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1
    rw [h1, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : (∑ i : Fin k, Z_base[i.val]'(by omega)) = Z_base.sum := by
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp [hZ_len, k]); intro j h1 h2; simp
    rw [h2]
  have hd2_c : vT + m * C0_rem.sum = d2 := by
    have hBs : B0.sum = B01.sum + B0_rem.sum := by rw [hB0_eq, Multiset.sum_add]
    have hCs : C0.sum = C01.sum + C0_rem.sum := by rw [hC0_eq, Multiset.sum_add]
    have hmul_b : m * (b0 - w_c) + m * w_c = m * b0 := by
      rw [← mul_add, Nat.sub_add_cancel hwc_le]
    have hEq1 : w_c + B01.sum = C01.sum := by clear * - hB01_sum hC01_sum hYZ_sum; omega
    have hmul1 : m * w_c + m * B01.sum = m * C01.sum := by rw [← mul_add, hEq1]
    have hmul2 : m * B0.sum = m * B01.sum + m * B0_rem.sum := by rw [hBs, mul_add]
    have hmul3 : m * C0.sum = m * C01.sum + m * C0_rem.sum := by rw [hCs, mul_add]
    dsimp [d2, wT, vT]; clear * - hBsum hCsum hmul_b hmul1 hmul2 hmul3; omega
  have hT : HasMultiTree d2 (wT ::ₘ B0_rem.map (m * ·)) (vT ::ₘ C0_rem.map (m * ·)) :=
    hasMultiTree_of_coprime_m hm hcop hwT_pos hwT_mod hvT_pos hBrem_pos hCrem_pos rfl hd2_c
  rcases glue_multiTree_at_y_track x₃ y₃ z₃ (uE₃ i0') hxyz₃ htr₃ hfx₃' hfy₃' hfz₃'
    hy3_0 hxy3_0 hT with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
  have hd_eq : (Ym.sum + ((∑ i : Fin Ym.length, ry1' i) + (∑ i : Fin Ym.length, ry2' i)) * m +
      ((∑ i : Fin Ym.length, rz1' i) + (∑ i : Fin Ym.length, rz2' i)) * m) + d2 = d := by
    rw [hYm_sum, hTy1, hTy2, hTz1, hTz2, ← hd2_c]
    have hCs : C0.sum = C01.sum + C0_rem.sum := by rw [hC0_eq, Multiset.sum_add]
    have hmul3 : m * C0.sum = m * C01.sum + m * C0_rem.sum := by rw [hCs, mul_add]
    have hmul4 : m * C01.sum = m * Y_base.sum + (Ty1 + Ty2) * m + (Tz1 + Tz2) * m := by
      rw [hC01_sum, ← hYZ_sum]; ring
    dsimp [vT]; clear * - hCsum hmul3 hmul4; omega
  apply realizable_cast hd_eq
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have hB01_c : B01.card + 1 = k + Tz1 + Tz2 := by
      have h1 := congrArg Multiset.card hB01_eq
      simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card, List.length_ofFn,
        Multiset.card_replicate] at h1
      dsimp [k, Tz1, Tz2]; clear * - h1; omega
    have hC01_c : C01.card = k + Ty1 + Ty2 := by
      have h1 := congrArg Multiset.card hC01_eq
      simp only [Multiset.card_add, Multiset.coe_card, List.length_ofFn,
        Multiset.card_replicate] at h1
      dsimp [k, Ty1, Ty2]; clear * - h1; omega
    have hB0_c : B0.card = B01.card + B0_rem.card := by rw [hB0_eq, Multiset.card_add]
    have hC0_c : C0.card = C01.card + C0_rem.card := by rw [hC0_eq, Multiset.card_add]
    have hp_eq : k + Ty1 + Tz1 = p := by dsimp [k, Ty1, Tz1]; clear * - hf1_eq; omega
    have hq_eq : (k + Ty2 + Tz2) + ((B0_rem.map (m * ·)).card + (vT ::ₘ C0_rem.map (m * ·)).card) = q := by
      simp only [Multiset.card_cons, Multiset.card_map]
      clear * - hcard hB01_c hC01_c hB0_c hC0_c hp_eq; omega
    have hs_eq : (Ym.sum - 2 * k + (Ty1 + Ty2) * (m - 1) + (Tz1 + Tz2) * (m - 1)) +
        (d2 - ((B0_rem.map (m * ·)).card + (vT ::ₘ C0_rem.map (m * ·)).card)) = s := by
      have hxsum := fullCycleType_sum x
      rw [hfx, hq_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul,
        mul_one, hd_eq] at hxsum
      clear * - hxsum hpqs; omega
    rw [hfx, hq_eq, hs_eq]
  · rw [hfy, hB0_eq, Multiset.map_add]
    have hw_merge : m * w_c + wT = r + m * b0 := by
      dsimp [wT]
      have : m * w_c + m * (b0 - w_c) = m * b0 := by rw [← mul_add, Nat.add_sub_cancel' hwc_le]
      clear * - this; omega
    rw [hw_merge]
  · rw [hfz, hC0_eq, Multiset.map_add]
    simp only [vT, ← Multiset.singleton_add]; abel

/-- Split a nonnegative capacity list `R : List ℕ` into `r1 + r2 = R` with `∑ r1 = t` (`t ≤ R.sum`). -/
private lemma split_list_exact : ∀ (R : List ℕ) (t : ℕ), t ≤ R.sum →
    ∃ r1 r2 : List ℕ, ∃ (h1 : r1.length = R.length) (h2 : r2.length = R.length),
      (∀ i (hi : i < R.length), r1[i]'(h1.symm ▸ hi) + r2[i]'(h2.symm ▸ hi) = R[i]) ∧ r1.sum = t
  | [], t, ht => by
    have ht0 : t = 0 := by simp at ht; exact ht
    exact ⟨[], [], rfl, rfl, fun i hi => by simp at hi, by simp [ht0]⟩
  | a :: l, t, ht => by
    let a1 := min a t
    have ha1_le_a : a1 ≤ a := Nat.min_le_left a t
    have ha1_le_t : a1 ≤ t := Nat.min_le_right a t
    have hrem : t - a1 ≤ l.sum := by
      simp only [List.sum_cons] at ht
      rcases le_total a t with hle | hle
      · have : a1 = a := Nat.min_eq_left hle; clear * - ht this; omega
      · have : a1 = t := Nat.min_eq_right hle; clear * - ht this; omega
    rcases split_list_exact l (t - a1) hrem with ⟨r1, r2, h1, h2, hadd, hsum⟩
    refine ⟨a1 :: r1, (a - a1) :: r2, by simp [h1], by simp [h2], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp; clear * - ha1_le_a; omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact hadd j (Nat.lt_of_succ_lt_succ hi)
    · simp only [List.sum_cons, hsum]; exact Nat.add_sub_cancel' ha1_le_t

/-- A single zero-return prefix-feasible block of length 1 or 2 in `m`-units. -/
private structure P2BBlock where
  yb : List ℕ
  zb : List ℕ
  rz : List ℕ
  ry : List ℕ
  hlen_pos : 1 ≤ yb.length
  hlen_le2 : yb.length ≤ 2
  hz_len : zb.length = yb.length
  hrz_len : rz.length = yb.length
  hry_len : ry.length = yb.length
  hy_pos : ∀ x ∈ yb, 1 ≤ x
  hz_pos : ∀ y ∈ zb, 1 ≤ y
  hsum : yb.sum = zb.sum
  hpref : ∀ i : Fin yb.length,
    let Qp : ℤ := ∑ j : Fin yb.length,
      if j.val < i.val then (zb[j.val]'(by omega) : ℤ) - (yb[j.val] : ℤ) else 0
    0 ≤ Qp + ((zb[i.val]'(by omega) : ℤ) - (yb[i.val] : ℤ)) ∧ Qp ≤ (yb[i.val] : ℤ) - 1

private def P2BBlock.blkB (b : P2BBlock) : Multiset ℕ :=
  Multiset.ofList (List.zipWith (· + ·) b.yb b.ry) + Multiset.replicate b.rz.sum 1

private def P2BBlock.blkC (b : P2BBlock) : Multiset ℕ :=
  Multiset.ofList (List.zipWith (· + ·) b.zb b.rz) + Multiset.replicate b.ry.sum 1

private def P2BBlock.k (b : P2BBlock) : ℕ := b.yb.length

private def P2BBlock.l (b : P2BBlock) : ℕ := b.rz.sum + b.ry.sum

private def mkBlock1 (y0 z0 rz0 ry0 : ℕ) (hy : 1 ≤ y0) (heq : y0 = z0) : P2BBlock where
  yb := [y0]; zb := [z0]; rz := [rz0]; ry := [ry0]
  hlen_pos := by simp
  hlen_le2 := by simp
  hz_len := rfl; hrz_len := rfl; hry_len := rfl
  hy_pos := by intro x hx; simp at hx; subst hx; exact hy
  hz_pos := by intro y hy'; simp at hy'; subst hy'; omega
  hsum := by simp [heq]
  hpref := by
    intro i
    have hi : i.val = 0 := by have h := i.isLt; simp only [List.length_singleton] at h; clear * - h; omega
    have hq : (∑ j : Fin [y0].length, if j.val < i.val then
        (([z0] : List ℕ)[j.val]'j.isLt : ℤ) - (([y0] : List ℕ)[j.val] : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (by clear * - hi; omega)]
    dsimp only; rw [hq]; simp only [hi, List.getElem_cons_zero, zero_add]
    clear * - hy heq; omega

/-- Prefix-feasibility is preserved under concatenation of two zero-return `(Y, Z)` pairs. -/
private lemma prefix_append_zero_return {Y1 Z1 Y2 Z2 : List ℕ}
    (hZ1 : Z1.length = Y1.length) (hZ2 : Z2.length = Y2.length)
    (hS1 : Y1.sum = Z1.sum)
    (hP1 : ∀ i : Fin Y1.length,
      let Qp : ℤ := ∑ j : Fin Y1.length,
        if j.val < i.val then (Z1[j.val]'(by omega) : ℤ) - (Y1[j.val] : ℤ) else 0
      0 ≤ Qp + ((Z1[i.val]'(by omega) : ℤ) - (Y1[i.val] : ℤ)) ∧ Qp ≤ (Y1[i.val] : ℤ) - 1)
    (hP2 : ∀ i : Fin Y2.length,
      let Qp : ℤ := ∑ j : Fin Y2.length,
        if j.val < i.val then (Z2[j.val]'(by omega) : ℤ) - (Y2[j.val] : ℤ) else 0
      0 ≤ Qp + ((Z2[i.val]'(by omega) : ℤ) - (Y2[i.val] : ℤ)) ∧ Qp ≤ (Y2[i.val] : ℤ) - 1) :
    ∀ i : Fin (Y1 ++ Y2).length,
      let Qp : ℤ := ∑ j : Fin (Y1 ++ Y2).length,
        if j.val < i.val then ((Z1 ++ Z2)[j.val]'(by have := j.isLt; simp [hZ1, hZ2] at this ⊢; omega) : ℤ) -
          ((Y1 ++ Y2)[j.val] : ℤ) else 0
      0 ≤ Qp + (((Z1 ++ Z2)[i.val]'(by have := i.isLt; simp [hZ1, hZ2] at this ⊢; omega) : ℤ) - ((Y1 ++ Y2)[i.val] : ℤ)) ∧
        Qp ≤ ((Y1 ++ Y2)[i.val] : ℤ) - 1 := by
  intro i
  let f : Fin (Y1.length + Y2.length) → ℤ := fun j =>
    if j.val < i.val then
      ((Z1 ++ Z2)[j.val]'(by have := j.isLt; rw [List.length_append, hZ1, hZ2]; exact this) : ℤ) -
        ((Y1 ++ Y2)[j.val]'(by have := j.isLt; rw [List.length_append]; exact this) : ℤ)
    else 0
  have hsplit : (∑ j : Fin (Y1 ++ Y2).length,
      if j.val < i.val then ((Z1 ++ Z2)[j.val]'(by have := j.isLt; simp [hZ1, hZ2] at this ⊢; omega) : ℤ) -
        ((Y1 ++ Y2)[j.val] : ℤ) else 0) =
      (∑ j : Fin Y1.length, f (Fin.castAdd Y2.length j)) +
      (∑ j : Fin Y2.length, f (Fin.natAdd Y1.length j)) := by
    rw [← Fin.sum_univ_add]
    exact Finset.sum_equiv (finCongr (List.length_append)) (fun _ => by simp)
      (fun _ _ => by simp [f, finCongr_apply])
  dsimp only
  rw [hsplit]
  by_cases hi1 : i.val < Y1.length
  · have hsum2 : (∑ j : Fin Y2.length, f (Fin.natAdd Y1.length j)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      dsimp [f]; rw [if_neg (by simp; clear * - hi1; omega)]
    have hsum1 : (∑ j : Fin Y1.length, f (Fin.castAdd Y2.length j)) =
        ∑ j : Fin Y1.length, if j.val < i.val then (Z1[j.val]'(hZ1.symm ▸ j.isLt) : ℤ) - (Y1[j.val] : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      by_cases hj : j.val < i.val
      · rw [if_pos hj, if_pos hj, List.getElem_append_left (hZ1.symm ▸ j.isLt), List.getElem_append_left j.isLt]
      · rw [if_neg hj, if_neg hj]
    rw [hsum2, add_zero, hsum1, List.getElem_append_left (hZ1.symm ▸ hi1), List.getElem_append_left hi1]
    exact hP1 ⟨i.val, hi1⟩
  · have hi2 : i.val - Y1.length < Y2.length := by
      have hi_lt : i.val < Y1.length + Y2.length := by simpa only [List.length_append] using i.isLt
      clear * - hi_lt hi1; omega
    have hsum1 : (∑ j : Fin Y1.length, f (Fin.castAdd Y2.length j)) = 0 := by
      have h1 : (∑ j : Fin Y1.length, f (Fin.castAdd Y2.length j)) =
          (∑ j : Fin Y1.length, (Z1[j.val]'(hZ1.symm ▸ j.isLt) : ℤ)) - (∑ j : Fin Y1.length, (Y1[j.val] : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [f]
        rw [if_pos (by have := j.isLt; clear * - this hi1; omega),
          List.getElem_append_left (hZ1.symm ▸ j.isLt), List.getElem_append_left j.isLt]
      have hZ_s : (∑ j : Fin Y1.length, (Z1[j.val]'(hZ1.symm ▸ j.isLt) : ℤ)) = (Z1.sum : ℤ) := by
        have h : (∑ j : Fin Y1.length, Z1[j.val]'(hZ1.symm ▸ j.isLt)) = Z1.sum := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hZ1]); intro j h1 h2; simp
        rw [← Nat.cast_sum, h]
      have hY_s : (∑ j : Fin Y1.length, (Y1[j.val] : ℤ)) = (Y1.sum : ℤ) := by
        have h : (∑ j : Fin Y1.length, Y1[j.val]) = Y1.sum := by rw [← List.sum_ofFn, List.ofFn_getElem]
        rw [← Nat.cast_sum, h]
      rw [h1, hZ_s, hY_s, hS1, sub_self]
    have hsum2 : (∑ j : Fin Y2.length, f (Fin.natAdd Y1.length j)) =
        ∑ j : Fin Y2.length, if j.val < i.val - Y1.length then
          (Z2[j.val]'(hZ2.symm ▸ j.isLt) : ℤ) - (Y2[j.val] : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      by_cases hj : j.val < i.val - Y1.length
      · rw [if_pos (by clear * - hj hi1; omega), if_pos hj,
          List.getElem_append_right (by rw [hZ1]; omega), List.getElem_append_right (by omega)]
        simp only [hZ1, Nat.add_sub_cancel_left]
      · rw [if_neg (by clear * - hj hi1; omega), if_neg hj]
    rw [hsum1, zero_add, hsum2, List.getElem_append_right (by rw [hZ1]; omega),
      List.getElem_append_right (by omega)]
    have hP2i := hP2 ⟨i.val - Y1.length, hi2⟩
    dsimp only at hP2i ⊢
    simp only [hZ1]
    exact hP2i

private lemma blocks_flatten_z_len (L : List P2BBlock) :
    (L.flatMap (·.zb)).length = (L.flatMap (·.yb)).length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.flatMap_cons, List.length_append, b.hz_len, ih]

/-- Concatenate a list of `P2BBlock`s into flat `(Y, Z, RZ, RY)` lists preserving all invariants. -/
private lemma blocks_flatten (L : List P2BBlock) :
    let Y : List ℕ := L.flatMap (·.yb)
    let Z : List ℕ := L.flatMap (·.zb)
    let RZ : List ℕ := L.flatMap (·.rz)
    let RY : List ℕ := L.flatMap (·.ry)
    Z.length = Y.length ∧ RZ.length = Y.length ∧ RY.length = Y.length ∧
    Y.length = (L.map (·.k)).sum ∧ RZ.sum + RY.sum = (L.map (·.l)).sum ∧
    (∀ x ∈ Y, 1 ≤ x) ∧ (∀ y ∈ Z, 1 ≤ y) ∧ Y.sum = Z.sum ∧
    (∀ i : Fin Y.length,
      let Qp : ℤ := ∑ j : Fin Y.length,
        if j.val < i.val then (Z[j.val]'((blocks_flatten_z_len L).symm ▸ j.isLt) : ℤ) - (Y[j.val] : ℤ) else 0
      0 ≤ Qp + ((Z[i.val]'((blocks_flatten_z_len L).symm ▸ i.isLt) : ℤ) - (Y[i.val] : ℤ)) ∧ Qp ≤ (Y[i.val] : ℤ) - 1) ∧
    Multiset.ofList (List.zipWith (· + ·) Y RY) + Multiset.replicate RZ.sum 1 = (L.map (·.blkB)).sum ∧
    Multiset.ofList (List.zipWith (· + ·) Z RZ) + Multiset.replicate RY.sum 1 = (L.map (·.blkC)).sum := by
  induction L with
  | nil =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h, rfl,
      fun i => Fin.elim0 i, by simp, by simp⟩
  | cons b L ih =>
    rcases ih with ⟨hZl, hRZl, hRYl, hkl, hll, hYl, hZl_pos, hSl, hPl, hBl, hCl⟩
    dsimp only at hZl hRZl hRYl hkl hll hYl hZl_pos hSl hPl hBl hCl ⊢
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.sum_append]
    refine ⟨by rw [b.hz_len, hZl], by rw [b.hrz_len, hRZl], by rw [b.hry_len, hRYl],
      by rw [hkl]; rfl, by have hbl : b.l = b.rz.sum + b.ry.sum := rfl; clear * - hll hbl; omega, ?_, ?_,
      by rw [b.hsum, hSl], ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_append.mp hx with h1 | h2
      · exact b.hy_pos x h1
      · exact hYl x h2
    · intro y hy; rcases List.mem_append.mp hy with h1 | h2
      · exact b.hz_pos y h1
      · exact hZl_pos y h2
    · exact prefix_append_zero_return b.hz_len hZl b.hsum b.hpref hPl
    · have hzw : List.zipWith (· + ·) (b.yb ++ L.flatMap (·.yb)) (b.ry ++ L.flatMap (·.ry)) =
          List.zipWith (· + ·) b.yb b.ry ++
          List.zipWith (· + ·) (L.flatMap (·.yb)) (L.flatMap (·.ry)) :=
        List.zipWith_append (h := b.hry_len.symm)
      have hbb : b.blkB = Multiset.ofList (List.zipWith (· + ·) b.yb b.ry) + Multiset.replicate b.rz.sum 1 := rfl
      rw [hzw, ← Multiset.coe_add, Multiset.replicate_add, ← hBl, hbb]; abel
    · have hzw : List.zipWith (· + ·) (b.zb ++ L.flatMap (·.zb)) (b.rz ++ L.flatMap (·.rz)) =
          List.zipWith (· + ·) b.zb b.rz ++
          List.zipWith (· + ·) (L.flatMap (·.zb)) (L.flatMap (·.rz)) :=
        List.zipWith_append (h := by rw [b.hz_len, b.hrz_len])
      have hbc : b.blkC = Multiset.ofList (List.zipWith (· + ·) b.zb b.rz) + Multiset.replicate b.ry.sum 1 := rfl
      rw [hzw, ← Multiset.coe_add, Multiset.replicate_add, ← hCl, hbc]; abel

/-- Helper: compile a nonempty block list `st :: P` whose head `st` has length 1 (a `y`-stub)
    with `2 ≤ (st :: P).k ≤ p ≤ (st :: P).cap`, gluing onto a Coprime-`m` MT. -/
private lemma part2B_compile_y_stub_list {d p q s m r b0 c0 : ℕ}
    {B0 C0 B_rem C_rem : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hpqs : p + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y) (hc0_pos : 1 ≤ c0)
    (hBsum : (r + m * b0) + m * B0.sum = d) (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = p + q)
    (st : P2BBlock) (hst1 : st.yb.length = 1)
    (P : List P2BBlock) (hP_ne : 1 ≤ (P.map (·.k)).sum)
    (hk_le_p : st.k + (P.map (·.k)).sum ≤ p)
    (hp_le_cap : p ≤ st.k + (P.map (·.k)).sum + (st.l + (P.map (·.l)).sum))
    (hstub_le : st.yb[0]'(by omega) + st.ry[0]'(by rw [st.hry_len]; omega) ≤ b0)
    (hB0_eq : (st.yb[0]'(by omega) + st.ry[0]'(by rw [st.hry_len]; omega)) ::ₘ B0 =
      st.blkB + (P.map (·.blkB)).sum + B_rem)
    (hC0_eq : C0 = st.blkC + (P.map (·.blkC)).sum + C_rem) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let L := st :: P
  let Y : List ℕ := L.flatMap (·.yb)
  let Z : List ℕ := L.flatMap (·.zb)
  let RZ : List ℕ := L.flatMap (·.rz)
  let RY : List ℕ := L.flatMap (·.ry)
  rcases blocks_flatten L with ⟨hZl, hRZl, hRYl, hkl, hll, hYl, hZl_pos, hSl, hPl, hBl, hCl⟩
  change Z.length = Y.length at hZl
  change RZ.length = Y.length at hRZl
  change RY.length = Y.length at hRYl
  have hY_len : Y.length = st.k + (P.map (·.k)).sum := by simpa [Y, L] using hkl
  have hhk2 : 2 ≤ Y.length := by
    have hstk : st.k = 1 := hst1
    clear * - hY_len hstk hP_ne; omega
  have hL_sum : RZ.sum + RY.sum = st.l + (P.map (·.l)).sum := by simpa [RZ, RY, L] using hll
  let t := p - Y.length
  let tz := min RZ.sum t
  let ty := t - tz
  have htz_le : tz ≤ RZ.sum := Nat.min_le_left _ _
  have hty_le : ty ≤ RY.sum := by
    have h1 : tz = RZ.sum ∨ tz = t := by
      rcases le_total RZ.sum t with h | h
      · left; exact Nat.min_eq_left h
      · right; exact Nat.min_eq_right h
    dsimp [ty, t]; clear * - hp_le_cap hY_len hL_sum h1; omega
  rcases split_list_exact RZ tz htz_le with ⟨rz1L, rz2L, hrz1l, hrz2l, hrz_add, hrz1_s⟩
  rcases split_list_exact RY ty hty_le with ⟨ry1L, ry2L, hry1l, hry2l, hry_add, hry1_s⟩
  have hrz1_Y : rz1L.length = Y.length := hrz1l.trans hRZl
  have hrz2_Y : rz2L.length = Y.length := hrz2l.trans hRZl
  have hry1_Y : ry1L.length = Y.length := hry1l.trans hRYl
  have hry2_Y : ry2L.length = Y.length := hry2l.trans hRYl
  let rz1 : Fin Y.length → ℕ := fun i => rz1L[i.val]'(hrz1_Y.symm ▸ i.isLt)
  let rz2 : Fin Y.length → ℕ := fun i => rz2L[i.val]'(hrz2_Y.symm ▸ i.isLt)
  let ry1 : Fin Y.length → ℕ := fun i => ry1L[i.val]'(hry1_Y.symm ▸ i.isLt)
  let ry2 : Fin Y.length → ℕ := fun i => ry2L[i.val]'(hry2_Y.symm ▸ i.isLt)
  have hsum_fn : ∀ (l : List ℕ) (hl : l.length = Y.length),
      (∑ i : Fin Y.length, l[i.val]'(hl.symm ▸ i.isLt)) = l.sum := by
    intro l hl; rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hl]); intro j h1 h2; simp
  have hTz1 : (∑ i : Fin Y.length, rz1 i) = tz := by rw [hsum_fn rz1L hrz1_Y, hrz1_s]
  have hTy1 : (∑ i : Fin Y.length, ry1 i) = ty := by rw [hsum_fn ry1L hry1_Y, hry1_s]
  have hTz_tot : (∑ i : Fin Y.length, rz1 i) + (∑ i : Fin Y.length, rz2 i) = RZ.sum := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ i : Fin Y.length, (rz1 i + rz2 i)) = ∑ i : Fin Y.length, RZ[i.val]'(hRZl.symm ▸ i.isLt) :=
      Finset.sum_congr rfl fun i _ => hrz_add i.val (hRZl.symm ▸ i.isLt)
    rw [h1, hsum_fn RZ hRZl]
  have hTy_tot : (∑ i : Fin Y.length, ry1 i) + (∑ i : Fin Y.length, ry2 i) = RY.sum := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ i : Fin Y.length, (ry1 i + ry2 i)) = ∑ i : Fin Y.length, RY[i.val]'(hRYl.symm ▸ i.isLt) :=
      Finset.sum_congr rfl fun i _ => hry_add i.val (hRYl.symm ▸ i.isLt)
    rw [h1, hsum_fn RY hRYl]
  let w_c := st.yb[0]'(by omega) + st.ry[0]'(by rw [st.hry_len]; omega)
  have hwc_eq : w_c = Y[0]'(by clear * - hhk2; omega) +
      (ry1 ⟨0, by clear * - hhk2; omega⟩ + ry2 ⟨0, by clear * - hhk2; omega⟩) := by
    have hY0 : Y[0]'(by clear * - hhk2; omega) = st.yb[0]'(by omega) := by
      simp [Y, L, List.flatMap_cons, List.getElem_append_left (by omega : 0 < st.yb.length)]
    have hRY0 : RY[0]'(by rw [hRYl]; clear * - hhk2; omega) = st.ry[0]'(by rw [st.hry_len]; omega) := by
      simp [RY, L, List.flatMap_cons, List.getElem_append_left (by rw [st.hry_len]; omega : 0 < st.ry.length)]
    have hadd0 := hry_add 0 (by rw [hRYl]; clear * - hhk2; omega)
    dsimp [w_c, ry1, ry2]; rw [hY0, hadd0, hRY0]
  have hB1_eq_ms : Multiset.ofList (List.ofFn fun i : Fin Y.length => Y[i.val] + (ry1 i + ry2 i)) +
      Multiset.replicate ((∑ i : Fin Y.length, rz1 i) + (∑ i : Fin Y.length, rz2 i)) 1 =
      st.blkB + (P.map (·.blkB)).sum := by
    rw [hTz_tot]
    have h1 : List.ofFn (fun i : Fin Y.length => Y[i.val] + (ry1 i + ry2 i)) = List.zipWith (· + ·) Y RY := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_zipWith, hRYl, min_self])
      intro j h1 h2
      have hj : j < Y.length := by rw [List.length_ofFn] at h1; exact h1
      simp only [List.getElem_ofFn, List.getElem_zipWith]
      exact congrArg (Y[j]'hj + ·) (hry_add j (hRYl.symm ▸ hj))
    rw [h1]; simpa [Y, RY, RZ, L] using hBl
  have hC1_eq_ms : Multiset.ofList (List.ofFn fun i : Fin Y.length => Z[i.val]'(hZl.symm ▸ i.isLt) + (rz1 i + rz2 i)) +
      Multiset.replicate ((∑ i : Fin Y.length, ry1 i) + (∑ i : Fin Y.length, ry2 i)) 1 =
      st.blkC + (P.map (·.blkC)).sum := by
    rw [hTy_tot]
    have h1 : List.ofFn (fun i : Fin Y.length => Z[i.val]'(hZl.symm ▸ i.isLt) + (rz1 i + rz2 i)) =
        List.zipWith (· + ·) Z RZ := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_zipWith, hZl, hRZl, min_self])
      intro j h1 h2
      have hj : j < Y.length := by rw [List.length_ofFn] at h1; exact h1
      simp only [List.getElem_ofFn, List.getElem_zipWith]
      exact congrArg (Z[j]'(hZl.symm ▸ hj) + ·) (hrz_add j (hRZl.symm ▸ hj))
    rw [h1]; simpa [Z, RZ, RY, L] using hCl
  have hwc_mem : w_c ∈ st.blkB + (P.map (·.blkB)).sum := by
    have h0 : w_c ∈ st.blkB := by
      dsimp [P2BBlock.blkB, w_c]
      apply Multiset.mem_add.mpr; left; rw [Multiset.mem_coe]
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hst1
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (st.hry_len.trans hst1)
      simp [ha, hb]
    exact Multiset.mem_add.mpr (Or.inl h0)
  let B01 := (st.blkB + (P.map (·.blkB)).sum).erase w_c
  have hB01_cons : w_c ::ₘ B01 = st.blkB + (P.map (·.blkB)).sum := Multiset.cons_erase hwc_mem
  have hB0_split : B0 = B01 + B_rem := by
    have h1 : w_c ::ₘ B0 = w_c ::ₘ (B01 + B_rem) := by
      rw [hB0_eq, ← hB01_cons, Multiset.cons_add]
    exact Multiset.cons_inj_right w_c |>.mp h1
  exact part2B_c2k_both_glue_mt_y hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
    Y Z hhk2 hZl hYl hZl_pos hSl hPl rz1 rz2 ry1 ry2
    (by rw [hTz1, hTy1]; dsimp [ty, tz, t]; clear * - hk_le_p hY_len; omega)
    hwc_eq hstub_le hB0_split hC0_eq (hB01_cons.trans hB1_eq_ms.symm) hC1_eq_ms.symm

/-- Helper: Case 2B when `p = 3` and `1 ∈ B0 ∨ 1 ∈ C0`. -/
private lemma part2B_p3 {d q s m r b0 c0 : ℕ} {B0 C0 : Multiset ℕ}
    (hm : 2 ≤ m) (hr : r < m) (hcop : Nat.Coprime r m)
    (hpqs : 3 + q + s = d)
    (hB0_pos : ∀ x ∈ B0, 1 ≤ x) (hC0_pos : ∀ y ∈ C0, 1 ≤ y)
    (hB0_le : ∀ x ∈ B0, x ≤ b0) (hC0_le : ∀ y ∈ C0, y ≤ c0)
    (hb0_pos : 1 ≤ b0) (hc0_pos : 1 ≤ c0) (hcb : c0 ≤ b0)
    (hB0_card3 : 3 ≤ B0.card) (hC0_card3 : 3 ≤ C0.card)
    (hBsum : (r + m * b0) + m * B0.sum = d) (hCsum : (r + m * c0) + m * C0.sum = d)
    (hcard : B0.card + C0.card + 2 = 3 + q)
    (h1_BC : 1 ∈ B0 ∨ 1 ∈ C0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
      fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hC0_ne : C0 ≠ 0 := Multiset.card_pos.mp (by clear * - hC0_card3; omega)
  rcases multiset_max_exists hC0_ne with ⟨c_gl, hcgl_mem, hcgl_max⟩
  -- Helper: when 2 ∈ B0 and C0 has at least three 1s, build k = 2, L = 1 via Y=[1,1], Z=[1,1], ry=[0,1]
  have h2B_three1C : 2 ∈ B0 → 3 ≤ C0.count 1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = (r + m * b0) ::ₘ B0.map (m * ·) ∧
        fullCycleType z = (r + m * c0) ::ₘ C0.map (m * ·) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro h2B h3C
    let st := mkBlock1 1 1 0 0 (le_refl 1) rfl
    let b1 := mkBlock1 1 1 0 1 (le_refl 1) rfl
    have hrepC : Multiset.replicate 3 1 ≤ C0 := Multiset.le_iff_count.mpr fun a => by
      by_cases ha : a = 1
      · subst ha; simpa using h3C
      · rw [Multiset.count_replicate, if_neg (Ne.symm ha)]; exact Nat.zero_le _
    rcases Multiset.le_iff_exists_add.mp hrepC with ⟨C_rem, hC_eq⟩
    have hB_sp : (1 + 0) ::ₘ B0 = st.blkB + ([b1].map (·.blkB)).sum + B0.erase 2 := by
      have h1 : st.blkB = {1} := by simp [st, mkBlock1, P2BBlock.blkB]
      have h2 : b1.blkB = {2} := by simp [b1, mkBlock1, P2BBlock.blkB]
      rw [h1, List.map_singleton, List.sum_singleton, h2]
      conv_lhs => rw [← Multiset.cons_erase h2B]
      simp only [← Multiset.singleton_add]; abel
    have hC_sp : C0 = st.blkC + ([b1].map (·.blkC)).sum + C_rem := by
      have h1 : st.blkC = {1} := by simp [st, mkBlock1, P2BBlock.blkC]
      have h2 : b1.blkC = {1, 1} := by simp [b1, mkBlock1, P2BBlock.blkC, Multiset.insert_eq_cons, Multiset.singleton_add]
      rw [h1, List.map_singleton, List.sum_singleton, h2, hC_eq,
        show Multiset.replicate 3 1 = {1} + {1, 1} by decide]
    exact part2B_compile_y_stub_list hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
      st rfl [b1] (by simp [b1, mkBlock1, P2BBlock.k]) (by simp [st, b1, mkBlock1, P2BBlock.k])
      (by simp [st, b1, mkBlock1, P2BBlock.k, P2BBlock.l]) (by simp [st, mkBlock1]; exact hb0_pos) hB_sp hC_sp
  by_cases h1B : 1 ∈ B0
  · by_cases hexC2 : ∃ y ∈ C0.erase c_gl, 2 ≤ y
    · rcases hexC2 with ⟨y, hy_mem, hy2⟩
      have hy_le : y ≤ c0 := hC0_le y (Multiset.mem_of_mem_erase hy_mem)
      exact part2_2edge_ne_driver hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
        hBsum hCsum hcard (B01 := {1}) (B02 := B0.erase 1)
        (by rw [Multiset.singleton_add, Multiset.cons_erase h1B])
        (C01 := {y}) (C02 := (C0.erase c_gl).erase y)
        (by rw [Multiset.singleton_add, Multiset.cons_erase hy_mem, Multiset.cons_erase hcgl_mem])
        (by simp) (by simp) (by simp) (by simp; clear * - hy2; omega)
        (by simp; clear * - hy_le hcb; omega)
        (by simp; have := hC0_pos c_gl hcgl_mem; clear * - this hy2; omega)
        (by
          have hgcd1 : ((Int.natAbs ((({1} : Multiset ℕ).sum : ℤ) - (({y} : Multiset ℕ).sum : ℤ))) ::ₘ
              ({1} + {y})).gcd = 1 :=
            Nat.dvd_one.mp (Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 1)))))
          rw [hgcd1]; simp; clear * - hy2; omega)
    · push Not at hexC2
      have hCer_all1 : ∀ y ∈ C0.erase c_gl, y = 1 := fun y hy => by
        have h1 := hC0_pos y (Multiset.mem_of_mem_erase hy)
        have h2 := hexC2 y hy; clear * - h1 h2; omega
      have hCer_eq : C0.erase c_gl = Multiset.replicate (C0.card - 1) 1 := by
        have h1 := multiset_eq_replicate_of_all_eq hCer_all1
        rwa [Multiset.card_erase_of_mem hcgl_mem, Nat.pred_eq_sub_one] at h1
      by_cases hb0_3 : 3 ≤ b0
      · -- Star k=0 on Side 1 with two 1s from C0.erase c_gl
        have hC_sp : C0 = c_gl ::ₘ (Multiset.replicate 2 1 + Multiset.replicate (C0.card - 3) 1) := by
          rw [← Multiset.replicate_add, show 2 + (C0.card - 3) = C0.card - 1 by clear * - hC0_card3; omega,
            ← hCer_eq, Multiset.cons_erase hcgl_mem]
        exact part2_2edge_star_k0 hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
          hBsum hCsum hcard hC_sp (by simp) (by simp; clear * - hb0_3; omega)
      · have hb0_le2 : b0 ≤ 2 := by clear * - hb0_3; omega
        by_cases h2B : 2 ∈ B0
        · by_cases hcgl_2 : c_gl = 2
          · have h1C : 1 ∈ C0.erase c_gl := by
              rw [hCer_eq]; exact Multiset.mem_replicate.mpr ⟨by clear * - hC0_card3; omega, rfl⟩
            exact part2_2edge_ne_driver hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
              hBsum hCsum hcard (B01 := {2}) (B02 := B0.erase 2)
              (by rw [Multiset.singleton_add, Multiset.cons_erase h2B])
              (C01 := {1}) (C02 := (C0.erase c_gl).erase 1)
              (by rw [Multiset.singleton_add, Multiset.cons_erase h1C, Multiset.cons_erase hcgl_mem])
              (by simp) (by simp) (by simp) (by simp)
              (by simp; clear * - hb0_pos; omega)
              (by simp [hcgl_2])
              (by
                have hgcd1 : ((Int.natAbs ((({2} : Multiset ℕ).sum : ℤ) - (({1} : Multiset ℕ).sum : ℤ))) ::ₘ
                    ({2} + {1})).gcd = 1 :=
                  Nat.dvd_one.mp (Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
                rw [hgcd1]; simp)
          · have hcgl_1 : c_gl = 1 := by
              have h1 := hC0_pos c_gl hcgl_mem; have h2 := hC0_le c_gl hcgl_mem
              clear * - h1 h2 hcb hb0_le2 hcgl_2; omega
            have hC_all1 : C0 = Multiset.replicate C0.card 1 := by
              conv_lhs => rw [← Multiset.cons_erase hcgl_mem, hCer_eq, hcgl_1]
              rw [← Multiset.replicate_succ, Nat.sub_add_cancel (by clear * - hC0_card3; omega)]
            exact h2B_three1C h2B (by rw [hC_all1, Multiset.count_replicate_self]; exact hC0_card3)
        · -- Every x ∈ B0 is 1 (since x ≤ b0 ≤ 2 and 2 ∉ B0)
          have hB_all1 : B0 = Multiset.replicate B0.card 1 := by
            refine multiset_eq_replicate_of_all_eq fun x hx => ?_
            have h1 := hB0_pos x hx; have h2 := hB0_le x hx
            have hne : x ≠ 2 := fun h => h2B (h ▸ hx)
            clear * - h1 h2 hb0_le2 hne; omega
          by_cases hcgl_2 : c_gl = 2
          · -- C0 = 2 ::ₘ replicate (b-1) 1, B0 = replicate a 1; k = 2, L = 1 via Y=[1,1], Z=[1,1], rz=[0,1]
            let st := mkBlock1 1 1 0 0 (le_refl 1) rfl
            let b1 := mkBlock1 1 1 1 0 (le_refl 1) rfl
            have hB_sp : (1 + 0) ::ₘ B0 = st.blkB + ([b1].map (·.blkB)).sum + Multiset.replicate (B0.card - 2) 1 := by
              have h1 : st.blkB = {1} := by simp [st, mkBlock1, P2BBlock.blkB]
              have h2 : b1.blkB = {1, 1} := by simp [b1, mkBlock1, P2BBlock.blkB, Multiset.insert_eq_cons, Multiset.singleton_add]
              rw [h1, List.map_singleton, List.sum_singleton, h2]
              conv_lhs => rw [hB_all1]
              rw [show (1 + 0) ::ₘ Multiset.replicate B0.card 1 = Multiset.replicate (B0.card + 1) 1 by
                simp [Multiset.replicate_succ],
                show ({1} : Multiset ℕ) + {1, 1} = Multiset.replicate 3 1 by decide,
                ← Multiset.replicate_add]
              congr 1; clear * - hB0_card3; omega
            have hC_sp : C0 = st.blkC + ([b1].map (·.blkC)).sum + Multiset.replicate (C0.card - 2) 1 := by
              have h1 : st.blkC = {1} := by simp [st, mkBlock1, P2BBlock.blkC]
              have h2 : b1.blkC = {2} := by simp [b1, mkBlock1, P2BBlock.blkC]
              rw [h1, List.map_singleton, List.sum_singleton, h2]
              conv_lhs => rw [← Multiset.cons_erase hcgl_mem, hCer_eq, hcgl_2]
              have hrep : Multiset.replicate (C0.card - 1) 1 = {1} + Multiset.replicate (C0.card - 2) 1 := by
                rw [show ({1} : Multiset ℕ) = Multiset.replicate 1 1 by rfl, ← Multiset.replicate_add]
                congr 1; clear * - hC0_card3; omega
              rw [hrep]; simp only [← Multiset.singleton_add]; abel
            exact part2B_compile_y_stub_list hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
              st rfl [b1] (by simp [b1, mkBlock1, P2BBlock.k]) (by simp [st, b1, mkBlock1, P2BBlock.k])
              (by simp [st, b1, mkBlock1, P2BBlock.k, P2BBlock.l]) (by simp [st, mkBlock1]; exact hb0_pos) hB_sp hC_sp
          · -- C0 = replicate b 1, B0 = replicate a 1: k = 3, L = 0 via st=[1], [b1, b1]
            have hcgl_1 : c_gl = 1 := by
              have h1 := hC0_pos c_gl hcgl_mem; have h2 := hC0_le c_gl hcgl_mem
              clear * - h1 h2 hcb hb0_le2 hcgl_2; omega
            have hC_all1 : C0 = Multiset.replicate C0.card 1 := by
              conv_lhs => rw [← Multiset.cons_erase hcgl_mem, hCer_eq, hcgl_1]
              rw [← Multiset.replicate_succ, Nat.sub_add_cancel (by clear * - hC0_card3; omega)]
            let st := mkBlock1 1 1 0 0 (le_refl 1) rfl
            have hB_sp : (1 + 0) ::ₘ B0 = st.blkB + ([st, st].map (·.blkB)).sum + Multiset.replicate (B0.card - 2) 1 := by
              have h1 : st.blkB = {1} := by simp [st, mkBlock1, P2BBlock.blkB]
              rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, h1]
              conv_lhs => rw [hB_all1]
              rw [show (1 + 0) ::ₘ Multiset.replicate B0.card 1 = Multiset.replicate (B0.card + 1) 1 by
                simp [Multiset.replicate_succ],
                show ({1} : Multiset ℕ) + ({1} + {1}) = Multiset.replicate 3 1 by decide,
                ← Multiset.replicate_add]
              congr 1; clear * - hB0_card3; omega
            have hC_sp : C0 = st.blkC + ([st, st].map (·.blkC)).sum + Multiset.replicate (C0.card - 3) 1 := by
              have h1 : st.blkC = {1} := by simp [st, mkBlock1, P2BBlock.blkC]
              rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, h1]
              conv_lhs => rw [hC_all1]
              rw [show ({1} : Multiset ℕ) + ({1} + {1}) = Multiset.replicate 3 1 by decide,
                ← Multiset.replicate_add]
              congr 1; clear * - hC0_card3; omega
            exact part2B_compile_y_stub_list hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
              st rfl [st, st] (by simp [st, mkBlock1, P2BBlock.k]) (by simp [st, mkBlock1, P2BBlock.k])
              (by simp [st, mkBlock1, P2BBlock.k, P2BBlock.l]) (by simp [st, mkBlock1]; exact hb0_pos) hB_sp hC_sp
  · -- 1 ∉ B0 ∧ 1 ∈ C0 => ∀ x ∈ B0, 2 ≤ x
    have h1C : 1 ∈ C0 := h1_BC.resolve_left h1B
    have hB0_ge2 : ∀ x ∈ B0, 2 ≤ x := fun x hx => by
      have h1 := hB0_pos x hx; have hne : x ≠ 1 := fun h => h1B (h ▸ hx); clear * - h1 hne; omega
    by_cases hcgl_1 : c_gl = 1
    · have hC_all1 : C0 = Multiset.replicate C0.card 1 :=
        multiset_eq_replicate_of_all_eq fun y hy => by
          have h1 := hC0_pos y hy; have h2 := hcgl_max y hy; clear * - h1 h2 hcgl_1; omega
      by_cases hb0_3 : 3 ≤ b0
      · have hC_sp : C0 = c_gl ::ₘ (Multiset.replicate 2 1 + Multiset.replicate (C0.card - 3) 1) := by
          rw [← Multiset.replicate_add, hcgl_1,
            show 2 + (C0.card - 3) = C0.card - 1 by clear * - hC0_card3; omega,
            ← Multiset.replicate_succ, Nat.sub_add_cancel (by clear * - hC0_card3; omega)]
          exact hC_all1
        exact part2_2edge_star_k0 hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
          hBsum hCsum hcard hC_sp (by simp) (by simp; clear * - hb0_3; omega)
      · have hB0_ne : B0 ≠ 0 := Multiset.card_pos.mp (by clear * - hB0_card3; omega)
        rcases Multiset.exists_mem_of_ne_zero hB0_ne with ⟨x0, hx0⟩
        have hx0_eq2 : x0 = 2 := by
          have h1 := hB0_ge2 x0 hx0; have h2 := hB0_le x0 hx0; clear * - h1 h2 hb0_3; omega
        exact h2B_three1C (hx0_eq2 ▸ hx0) (by rw [hC_all1, Multiset.count_replicate_self]; exact hC0_card3)
    · have hcgl_ge2 : 2 ≤ c_gl := by have := hC0_pos c_gl hcgl_mem; clear * - this hcgl_1; omega
      have h1C_er : 1 ∈ C0.erase c_gl := (Multiset.mem_erase_of_ne (by clear * - hcgl_ge2; omega)).mpr h1C
      by_cases hexB_le : ∃ x ∈ B0, x ≤ c_gl
      · rcases hexB_le with ⟨x, hx_mem, hx_le⟩
        have hx2 := hB0_ge2 x hx_mem
        exact part2_2edge_ne_driver hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
          hBsum hCsum hcard (B01 := {x}) (B02 := B0.erase x)
          (by rw [Multiset.singleton_add, Multiset.cons_erase hx_mem])
          (C01 := {1}) (C02 := (C0.erase c_gl).erase 1)
          (by rw [Multiset.singleton_add, Multiset.cons_erase h1C_er, Multiset.cons_erase hcgl_mem])
          (by simp) (by simp) (by simp) (by simp; clear * - hx2; omega)
          (by simp; clear * - hb0_pos hx2; omega)
          (by simp; clear * - hx_le; omega)
          (by
            have hgcd1 : ((Int.natAbs ((({x} : Multiset ℕ).sum : ℤ) - (({1} : Multiset ℕ).sum : ℤ))) ::ₘ
                ({x} + {1})).gcd = 1 :=
              Nat.dvd_one.mp (Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
            rw [hgcd1]; simp; clear * - hx2; omega)
      · push Not at hexB_le
        have hB0_ne : B0 ≠ 0 := Multiset.card_pos.mp (by clear * - hB0_card3; omega)
        rcases Multiset.exists_mem_of_ne_zero hB0_ne with ⟨x0, hx0⟩
        have hb0_gt : c_gl + 1 ≤ b0 := by
          have h1 := hexB_le x0 hx0; have h2 := hB0_le x0 hx0; clear * - h1 h2; omega
        have hCer2_ne : (C0.erase c_gl).erase 1 ≠ 0 := Multiset.card_pos.mp (by
          rw [Multiset.card_erase_of_mem h1C_er, Multiset.card_erase_of_mem hcgl_mem,
            Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; clear * - hC0_card3; omega)
        rcases Multiset.exists_mem_of_ne_zero hCer2_ne with ⟨y2, hy2_mem⟩
        by_cases hy2_lt : 1 + y2 ≤ b0 - 1
        · have hC_sp : C0 = c_gl ::ₘ ({1, y2} + ((C0.erase c_gl).erase 1).erase y2) := by
            rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add,
              Multiset.cons_erase hy2_mem, Multiset.cons_erase h1C_er, Multiset.cons_erase hcgl_mem]
          exact part2_2edge_star_k0 hm hr hcop (le_refl 3) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
            hBsum hCsum hcard hC_sp (by simp) (by simp; exact hy2_lt)
        · -- y2 ≥ b0 - 1 ≥ c_gl => y2 = c_gl and b0 = c_gl + 1 => x0 = c_gl + 1!
          have hy2_le : y2 ≤ c_gl := hcgl_max y2 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy2_mem))
          have hy2_eq : y2 = c_gl := by clear * - hy2_lt hy2_le hb0_gt; omega
          have hb0_eq : b0 = c_gl + 1 := by clear * - hy2_lt hy2_le hb0_gt; omega
          have hx0_eq : x0 = c_gl + 1 := by
            have h1 := hexB_le x0 hx0; have h2 := hB0_le x0 hx0; clear * - h1 h2 hb0_eq; omega
          -- Use st = mkBlock1 c_gl c_gl 0 0, b1 = mkBlock1 c_gl c_gl 0 1 (Y_new=[c_gl, c_gl+1], Z_new=[c_gl, c_gl] + {1})!
          let st := mkBlock1 c_gl c_gl 0 0 (by clear * - hcgl_ge2; omega) rfl
          let b1 := mkBlock1 c_gl c_gl 0 1 (by clear * - hcgl_ge2; omega) rfl
          have hB_sp : (c_gl + 0) ::ₘ B0 = st.blkB + ([b1].map (·.blkB)).sum + B0.erase x0 := by
            have h1 : st.blkB = {c_gl} := by simp [st, mkBlock1, P2BBlock.blkB]
            have h2 : b1.blkB = {c_gl + 1} := by simp [b1, mkBlock1, P2BBlock.blkB]
            have hx0_cons : (c_gl + 1) ::ₘ B0.erase x0 = B0 := hx0_eq ▸ Multiset.cons_erase hx0
            rw [h1, List.map_singleton, List.sum_singleton, h2, add_zero]
            conv_lhs => rw [← hx0_cons]
            simp only [← Multiset.singleton_add]; abel
          have hC_sp : C0 = st.blkC + ([b1].map (·.blkC)).sum + ((C0.erase c_gl).erase 1).erase y2 := by
            have h1 : st.blkC = {c_gl} := by simp [st, mkBlock1, P2BBlock.blkC]
            have h2 : b1.blkC = {c_gl} + {1} := by simp [b1, mkBlock1, P2BBlock.blkC]
            have hy2_cons : c_gl ::ₘ ((C0.erase c_gl).erase 1).erase y2 = (C0.erase c_gl).erase 1 :=
              (congrArg (· ::ₘ ((C0.erase c_gl).erase 1).erase y2) hy2_eq.symm).trans (Multiset.cons_erase hy2_mem)
            rw [h1, List.map_singleton, List.sum_singleton, h2]
            conv_lhs => rw [← Multiset.cons_erase hcgl_mem, ← Multiset.cons_erase h1C_er, ← hy2_cons]
            simp only [← Multiset.singleton_add]; abel
          exact part2B_compile_y_stub_list hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
            st rfl [b1] (by simp [b1, mkBlock1, P2BBlock.k]) (by simp [st, b1, mkBlock1, P2BBlock.k])
            (by simp [st, b1, mkBlock1, P2BBlock.k, P2BBlock.l])
            (by simp [st, mkBlock1]; clear * - hb0_eq; omega) hB_sp hC_sp

private lemma h1r1_h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro d p q s w v B C _hd10 hp3 hpq _hs2 hpqs hB hC hB4 hC4 hcard _hB6 _hC6 _hs8 hsb
    hB2 hC2 hwB hBmax hvC hCmax hv3 hvw hw_or
  rcases hw_or with hw3 | ⟨hm2, hp3_eq⟩
  · exact part1_w3 hp3 hpq hpqs hB hC hcard hsb hB2 hC2 hBmax hCmax hv3 hvw hw3
  · subst hp3_eq
    rcases unpack_m_structure hB hC hB4 hC4 hwB hBmax hvC hCmax hvw hm2 with
      ⟨B0, C0, r, b0, c0, hm, _hr1, hr, hcop, hc0_1, hcb, _hw_eq, _hv_eq, hB_eq, hC_eq,
       hB0_3, hC0_3, hB0_b, hC0_b, hBsum, hCsum, hgcd0⟩
    have hcard0 : B0.card + C0.card + 2 = 3 + q := by
      have h1 := congrArg Multiset.card hB_eq; have h2 := congrArg Multiset.card hC_eq
      simp only [Multiset.card_cons, Multiset.card_map] at h1 h2
      clear * - hcard h1 h2; omega
    have hB0_pos : ∀ x ∈ B0, 1 ≤ x := fun x hx => (hB0_b x hx).1
    have hC0_pos : ∀ y ∈ C0, 1 ≤ y := fun y hy => (hC0_b y hy).1
    have hB0_le : ∀ x ∈ B0, x ≤ b0 := fun x hx => (hB0_b x hx).2
    have hC0_le : ∀ y ∈ C0, y ≤ c0 := fun y hy => (hC0_b y hy).2
    have hb0_pos : 1 ≤ b0 := le_trans hc0_1 hcb
    have hmain : ∃ x y z : Perm (Fin d),
        fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = (r + (B.erase w + C.erase v).gcd * b0) ::ₘ B0.map ((B.erase w + C.erase v).gcd * ·) ∧
        fullCycleType z = (r + (B.erase w + C.erase v).gcd * c0) ::ₘ C0.map ((B.erase w + C.erase v).gcd * ·) ∧
        x * y * z = 1 ∧ Transitive x y z := by
      by_cases h1_mem : 1 ∈ B0 ∨ 1 ∈ C0
      · exact part2B_p3 hm hr hcop hpqs hB0_pos hC0_pos hB0_le hC0_le hb0_pos hc0_1 hcb
          hB0_3 hC0_3 hBsum hCsum hcard0 h1_mem
      · have hB0_ge2 : ∀ x ∈ B0, 2 ≤ x := fun x hx => by
          have h1 := hB0_pos x hx; have hne : x ≠ 1 := fun h => h1_mem (Or.inl (h ▸ hx)); omega
        have hC0_ge2 : ∀ y ∈ C0, 2 ≤ y := fun y hy => by
          have h1 := hC0_pos y hy; have hne : y ≠ 1 := fun h => h1_mem (Or.inr (h ▸ hy)); omega
        exact part2A_p3 hm hr hcop hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb hB0_3 hC0_3
          hBsum hCsum hcard0 hgcd0
    rcases hmain with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, hx, hy.trans hB_eq.symm, hz.trans hC_eq.symm, hxyz, htr⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1.h1r1_h1_main
