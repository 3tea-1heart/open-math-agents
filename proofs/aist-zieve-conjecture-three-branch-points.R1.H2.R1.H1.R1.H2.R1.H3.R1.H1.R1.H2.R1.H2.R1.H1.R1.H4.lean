import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Leaf H4 of H2.R1.H1.R1 (Case A1b J2 6 <= w <= v: C = [v^c], Beven on {w, w - 2})
-- Credit: @pokemonlover1234
--
-- Proves H4 of H2.R1.H1.R1: Even d, 6 <= w <= v, w < u, C = [v^c] constant, Beven on {w, w - 2}
-- containing both w and w - 2. Uses odd_anchor_find_crossing, explicit 2-edge gluing, and
-- exact-tie / jump swaps (h2_A1b_J2_ncB_ge6).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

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

/-- Universal `g ≤ 2` bound when all elements of `B2, C2` are `≥ 4`, `res ≥ 2`, and at least one
    element of `B2 + C2` is `≥ 6` (or `res ≥ 4`). -/
private lemma gcd_le2_ge4_ineq {g res d2m1 : ℕ} {B2 C2 : Multiset ℕ}
    (hg2 : g ≤ 2) (hres2 : 2 ≤ res)
    (hB2_ge4 : ∀ x ∈ B2, 4 ≤ x) (hC2_ge4 : ∀ y ∈ C2, 4 ≤ y)
    (hsum1 : (B2.sum = d2m1 ∧ res + C2.sum = d2m1) ∨ (C2.sum = d2m1 ∧ res + B2.sum = d2m1))
    (hex6 : 4 ≤ res ∨ (∃ x ∈ B2, 6 ≤ x) ∨ (∃ y ∈ C2, 6 ≤ y)) :
    g * (B2.card + C2.card + 1) ≤ d2m1 := by
  have h2d : B2.sum + C2.sum + res = 2 * d2m1 := by rcases hsum1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hBs : B2.card * 4 ≤ B2.sum := multiset_sum_ge_mul_card hB2_ge4
  have hCs : C2.card * 4 ≤ C2.sum := multiset_sum_ge_mul_card hC2_ge4
  have hbound : 4 * (B2.card + C2.card + 1) ≤ 2 * d2m1 := by
    rcases hex6 with hr4 | ⟨x, hx, hx6⟩ | ⟨y, hy, hy6⟩
    · omega
    · have hBe : (B2.erase x).card * 4 ≤ (B2.erase x).sum :=
        multiset_sum_ge_mul_card (fun a ha => hB2_ge4 a (Multiset.mem_of_mem_erase ha))
      have hBc := Multiset.card_erase_add_one hx
      have hBsm := Multiset.sum_erase hx
      omega
    · have hCe : (C2.erase y).card * 4 ≤ (C2.erase y).sum :=
        multiset_sum_ge_mul_card (fun a ha => hC2_ge4 a (Multiset.mem_of_mem_erase ha))
      have hCc := Multiset.card_erase_add_one hy
      have hCsm := Multiset.sum_erase hy
      omega
  nlinarith only [hg2, hbound]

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

/-- Helper: build a list permutation of `M` ending in `[lo_val, hi_val]` whenever both lie in `M`
    (`lo_val ≠ hi_val`), so any suffix of length `≥ 2` contains both `lo_val` and `hi_val`. -/
private lemma exists_tail_pair_list {M : Multiset ℕ} {a b : ℕ} (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.length = M.card ∧
      ∃ (_ : 2 ≤ L.length), L[L.length - 2]'(by omega) = a ∧ L[L.length - 1]'(by omega) = b := by
  have hb' : b ∈ M.erase a := (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hb
  set R := (M.erase a).erase b
  set L0 := R.sort (· ≤ ·)
  set L := L0 ++ [a, b]
  have hL0_coe : (L0 : Multiset ℕ) = R := Multiset.sort_eq R (· ≤ ·)
  have hL_coe : (L : Multiset ℕ) = M := by
    dsimp only [L]
    rw [← Multiset.coe_add, hL0_coe, ← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.coe_nil]
    rw [add_comm, Multiset.cons_add, Multiset.cons_add, zero_add]
    have h1 := Multiset.cons_erase hb'
    have h2 := Multiset.cons_erase ha
    dsimp only [R]; rw [h1, h2]
  have hlen : L.length = M.card := by rw [← hL_coe, Multiset.coe_card]
  have hlen_eq : L.length = L0.length + 2 := by simp [L]
  refine ⟨L, hL_coe, hlen, by omega, ?_, ?_⟩
  · simp [L]
  · simp [L]

/-- Arithmetic helper: if `g ∣ w - 2` and `g ∣ w` (`2 ≤ w`), then `g ≤ 2`. -/
private lemma le_two_of_dvd_sub_two {g w : ℕ} (hw2 : 2 ≤ w) (h1 : g ∣ w - 2) (h2 : g ∣ w) : g ≤ 2 := by
  have h3 : g ∣ w - (w - 2) := Nat.dvd_sub h2 h1
  rw [show w - (w - 2) = 2 by omega] at h3; exact Nat.le_of_dvd (by decide) h3

/-- Helper for `h2_A1b_J2_ncB_ge6_jump`: branch where `w - 2 ∈ B1`. -/
private lemma h2_A1b_J2_ncB_ge6_jump_in {d p q s u w v c k : ℕ} {Beven : Multiset ℕ} {Blist : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hwu : w < u) (hv_ev : Even v) (hv4 : 4 ≤ v) (hw_le_v : w ≤ v)
    (ha2 : 2 ≤ Beven.card) (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d) (hBC : Beven.card + 2 + c = p + q)
    (hBl_coe : (Blist : Multiset ℕ) = Beven) (hBl_len : Blist.length = Beven.card)
    (hBl_m : Blist[Blist.length - 2]'(by omega) = w - 2) (hBl_w : Blist[Blist.length - 1]'(by omega) = w)
    (hk_lt_B : k < Blist.length) (hk_lt_p : k < p - 2) (hkc_le : p - 2 - k ≤ c - 1)
    (hu_eq : u = w + 1) (hxkw : Blist[k]'hk_lt_B = w)
    (hAvB' : w + 2 + ((Blist.take k : List ℕ) : Multiset ℕ).sum = (p - 2 - k) * v)
    (hm_in_B1 : (w - 2) ∈ ((Blist.take k : List ℕ) : Multiset ℕ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hv_ev
  set a := Beven.card; set Clist := List.replicate (c - 1) v; set kc := p - 2 - k
  have hkc_def : kc = p - 2 - k := rfl
  have hwm2_ev : Even (w - 2) := by rcases hw_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
  have hBe_ge4 : ∀ x ∈ Beven, 4 ≤ x := fun x hx => by rcases hBe_sub x hx with rfl | rfl <;> omega
  have hBe_ev : ∀ x ∈ Beven, Even x ∧ 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases hBe_sub x hx with rfl | rfl; exact ⟨hw_ev, by omega, le_rfl⟩; exact ⟨hwm2_ev, by omega, by omega⟩
  have hc_v : v + (c - 1) * v = c * v := by
    rw [show v + (c - 1) * v = (1 + (c - 1)) * v by ring, show 1 + (c - 1) = c by omega]
  have hCl_sum_ms : v + (Multiset.replicate (c - 1) v).sum = d := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; omega
  have hC_cons : Multiset.replicate c v = v ::ₘ Multiset.replicate (c - 1) v := by
    rw [← Multiset.replicate_succ, show c - 1 + 1 = c by omega]
  have hBsp : Beven = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rw [← hBl_coe, Multiset.coe_add, List.take_append_drop]
  have hCsp : Multiset.replicate (c - 1) v = ((Clist.take kc : List ℕ) : Multiset ℕ) + ((Clist.drop kc : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]; rfl
  have hC2_rep : ((Clist.drop kc : List ℕ) : Multiset ℕ) = Multiset.replicate (c - 1 - kc) v := by simp [Clist]; rfl
  have hC1_eq : ((Clist.take kc : List ℕ) : Multiset ℕ).sum = kc * v := by simp [Clist, Nat.min_eq_left hkc_le]
  have hC12 : kc * v + (c - 1 - kc) * v = (c - 1) * v := by rw [← Nat.add_mul, show kc + (c - 1 - kc) = c - 1 by omega]
  have hBdrop_one : k = Blist.length - 1 → ((Blist.drop k : List ℕ) : Multiset ℕ) = {w} := fun heq => by
    have h1 : Blist.drop k = [w] := by
      refine List.ext_getElem (by simp; omega) (fun i hi _ => ?_)
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [List.getElem_drop, heq, hBl_w]
    rw [h1]; rfl
  have hw_in_B2 : w ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    have hget : (Blist.drop k)[0]'(by simp [hBl_len, a]; omega) = w := by rw [List.getElem_drop]; simpa using hxkw
    exact Multiset.mem_coe.mpr (hget ▸ List.getElem_mem _)
  set B1' := w ::ₘ ((Blist.take k : List ℕ) : Multiset ℕ).erase (w - 2)
  set B2' := (w - 2) ::ₘ ((Blist.drop k : List ℕ) : Multiset ℕ).erase w
  have hBsp' : Beven = B1' + B2' := by
    rw [hBsp]; have h1 := Multiset.cons_erase hm_in_B1; have h2 := Multiset.cons_erase hw_in_B2
    calc ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ)
        = ((w - 2) ::ₘ ((Blist.take k : List ℕ) : Multiset ℕ).erase (w - 2)) + (w ::ₘ ((Blist.drop k : List ℕ) : Multiset ℕ).erase w) := by rw [h1, h2]
      _ = B1' + B2' := by simp only [B1', B2', ← Multiset.singleton_add]; abel
  have hB1'c : B1'.card = k := by
    have hce := Multiset.card_erase_add_one hm_in_B1
    simp only [B1', Multiset.card_cons]; rw [hce]
    simp only [Multiset.coe_card, List.length_take]; omega
  have hB1's : B1'.sum = ((Blist.take k : List ℕ) : Multiset ℕ).sum + 2 := by
    simp only [B1', Multiset.sum_cons]; have := Multiset.sum_erase hm_in_B1; omega
  have hB2's : B1'.sum + B2'.sum = Beven.sum := by have := congrArg Multiset.sum hBsp'; rw [Multiset.sum_add] at this; omega
  have hB2'c : B2'.card = a - k := by have := congrArg Multiset.card hBsp'; rw [Multiset.card_add, hB1'c] at this; omega
  have h4b1 : 4 * B1'.card ≤ B1'.sum := by
    have := multiset_sum_ge_mul_card (s := B1') (m := 4) (fun x hx => hBe_ge4 x (hBsp' ▸ Multiset.mem_add.mpr (Or.inl hx))); omega
  have h4b2 : 4 * B2'.card ≤ B2'.sum := by
    have := multiset_sum_ge_mul_card (s := B2') (m := 4) (fun x hx => hBe_ge4 x (hBsp' ▸ Multiset.mem_add.mpr (Or.inr hx))); omega
  have h4kc : 4 * kc ≤ kc * v := by nlinarith only [hv4]
  have h4c2 : 4 * (c - 1 - kc) ≤ (c - 1 - kc) * v := by nlinarith only [hv4]
  have hq1_eq : q - 1 = B2'.card + (c - 1 - kc) := by
    clear * - hBC hB2'c hk_lt_B hBl_len hk_lt_p hkc_le hkc_def hc4 hp3 hpq; omega
  have hC2_sum_pre : (v - 2) + (c - 1 - kc) * v = B2'.sum := by
    clear * - hB_sum hB2's hB1's hAvB' hu_eq hC12 hc_v hC_sum hv4 hkc_def; omega
  rw [hC_cons]
  refine glue_2edge_explicit_lt (s := s) (w := u) (v := v) (B1 := B1') (B2 := B2')
    hp3 (by omega) hd_eq (by omega) (by omega)
    (fun x hx => ⟨(hBe_ev x hx).2.1, le_trans (hBe_ev x hx).2.2 (le_of_lt hwu)⟩)
    (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; exact ⟨by omega, le_rfl⟩)
    hB_sum hCl_sum_ms (by simp only [Multiset.card_replicate]; clear * - hBC hc4; omega)
    hBsp' hCsp (by simp only [hB1'c, Multiset.coe_card, List.length_take, Clist, List.length_replicate, Nat.min_eq_left hkc_le]; clear * - hk_lt_p hkc_def; omega)
    Multiset.cons_ne_zero
    (by clear * - h4b1 hB1'c hB1's hAvB' hu_eq h4kc hk_lt_p hkc_def hw6 hp3; omega)
    (by clear * - hB_sum hB2's h4b2 h4c2 hC2_sum_pre hq1_eq hp3 hpq hv4; omega)
    (by rw [hC1_eq]; clear * - hAvB' hB1's hu_eq hkc_def; omega)
    (by rw [hC1_eq]; clear * - hAvB' hB1's hu_eq hv4 hkc_def; omega) ?_
  rw [hC2_rep]
  set res := v - (u + B1'.sum - ((Clist.take kc : List ℕ) : Multiset ℕ).sum) - 1
  set g := (B2' + (res ::ₘ Multiset.replicate (c - 1 - kc) v)).gcd
  have hres_eq : res = v - 2 := by
    dsimp only [res]; rw [hC1_eq]; clear * - hAvB' hB1's hu_eq hv4 hkc_def; omega
  have hd2_eq : d - (u + B1'.sum) - 1 = B2'.sum := by clear * - hB_sum hB2's; omega
  have hC2_sum_eq : res + (c - 1 - kc) * v = B2'.sum := by clear * - hres_eq hC2_sum_pre; omega
  rw [hd2_eq]
  by_cases hk_last : k = a - 1
  · exfalso
    have hB2'_eq : B2' = {w - 2} := by
      have h1 := hBdrop_one (by clear * - hk_last hBl_len; omega)
      simp [B2', h1]
    have hC2_0 : c - 1 - kc = 0 := by
      rw [hB2'_eq, Multiset.sum_singleton] at hC2_sum_eq
      by_contra hne
      have : v ≤ (c - 1 - kc) * v := Nat.le_mul_of_pos_left v (by clear * - hne; omega)
      clear * - hC2_sum_eq hres_eq this hw_le_v hv4 hw6; omega
    clear * - hq1_eq hC2_0 hB2'c hk_last ha2 hp3 hpq; omega
  · have hk_le3 : k ≤ Blist.length - 3 := by
      by_contra hgt
      have hk_eq2 : k = Blist.length - 2 := by clear * - hgt hk_lt_B hk_last hBl_len; omega
      have : Blist[k]'(by omega) = w - 2 := by rw [← hBl_m]; congr 1
      clear * - this hxkw hw6; omega
    have hw_in_B2' : w ∈ B2' := by
      have hcnt_w : 2 ≤ ((Blist.drop k : List ℕ) : Multiset ℕ).count w := by
        rw [Multiset.coe_count]
        have hlen_d : 2 ≤ (Blist.drop k).length := by simp; omega
        have h0 : (Blist.drop k)[0]'(by omega) = w := by rw [List.getElem_drop]; simpa using hxkw
        have hlast : (Blist.drop k)[(Blist.drop k).length - 1]'(by omega) = w := by
          rw [List.getElem_drop, ← hBl_w]; congr 1; simp; omega
        have hsp := List.cons_head_tail (l := Blist.drop k) (List.ne_nil_of_length_pos (by omega))
        have htl_mem : w ∈ (Blist.drop k).tail := by
          have htl_len : (Blist.drop k).tail.length = (Blist.drop k).length - 1 := List.length_tail
          have hget : (Blist.drop k).tail[(Blist.drop k).length - 2]'(by omega) = w := by
            rw [List.getElem_tail, ← hlast]; congr 1; omega
          exact hget ▸ List.getElem_mem _
        have hcnt_eq := congrArg (List.count w) hsp
        rw [show (Blist.drop k).head _ = w by rw [List.head_eq_getElem_zero]; exact h0, List.count_cons_self] at hcnt_eq
        have h1 : 1 ≤ (Blist.drop k).tail.count w := List.count_pos_iff.mpr htl_mem
        omega
      have h1 : 1 ≤ (((Blist.drop k : List ℕ) : Multiset ℕ).erase w).count w := by
        rw [Multiset.count_erase_self]; omega
      exact Multiset.mem_cons_of_mem (Multiset.count_pos.mp h1)
    have hg2 : g ≤ 2 := le_two_of_dvd_sub_two (by omega)
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hw_in_B2')))
    by_cases hC2_0 : c - 1 - kc = 0
    · have hq_eq : q - 1 = B2'.card := by clear * - hq1_eq hC2_0; omega
      rw [hq_eq]; nlinarith only [hg2, h4b2]
    · rw [← hd2_eq]
      refine le_trans (Nat.mul_le_mul_left _ (show q - 1 ≤ B2'.card + (Multiset.replicate (c - 1 - kc) v).card + 1 by
        simp only [Multiset.card_replicate]; clear * - hq1_eq; omega)) ?_
      exact gcd_le2_ge4_ineq (res := res) hg2 (by clear * - hres_eq hv4; omega)
        (fun x hx => hBe_ge4 x (hBsp' ▸ Multiset.mem_add.mpr (Or.inr hx)))
        (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; omega)
        (Or.inl ⟨by clear * - hB_sum hB2's hd2_eq; omega,
          by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hC2_sum_eq hd2_eq; omega⟩)
        (Or.inr (Or.inl ⟨w, hw_in_B2', hw6⟩))

/-- Helper for `h2_A1b_J2_ncB_ge6_jump`: branch where `w - 2 ∉ B1`. -/
private lemma h2_A1b_J2_ncB_ge6_jump_nin {d p q s u w v c k : ℕ} {Beven : Multiset ℕ} {Blist : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hwu : w < u) (hv4 : 4 ≤ v)
    (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2) (hwm2_mem : w - 2 ∈ Beven)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d) (hBC : Beven.card + 2 + c = p + q)
    (hBl_coe : (Blist : Multiset ℕ) = Beven) (hBl_len : Blist.length = Beven.card)
    (hk_lt_B : k < Blist.length) (hk_lt_p : k < p - 2) (hkc_pos : 1 ≤ p - 2 - k) (hkc_le : p - 2 - k ≤ c - 1)
    (hu_eq : u = w + 1) (hxkw : Blist[k]'hk_lt_B = w)
    (hAvB' : w + 2 + ((Blist.take k : List ℕ) : Multiset ℕ).sum = (p - 2 - k) * v)
    (hm_in_B1 : (w - 2) ∉ ((Blist.take k : List ℕ) : Multiset ℕ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a := Beven.card; set kc := p - 2 - k
  have hkc_def : kc = p - 2 - k := rfl
  have hwm2_ev : Even (w - 2) := by rcases hw_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
  have hBe_ge4 : ∀ x ∈ Beven, 4 ≤ x := fun x hx => by rcases hBe_sub x hx with rfl | rfl <;> omega
  have hBe_ev : ∀ x ∈ Beven, Even x ∧ 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases hBe_sub x hx with rfl | rfl; exact ⟨hw_ev, by omega, le_rfl⟩; exact ⟨hwm2_ev, by omega, by omega⟩
  have hc_v : v + (c - 1) * v = c * v := by
    rw [show v + (c - 1) * v = (1 + (c - 1)) * v by ring, show 1 + (c - 1) = c by omega]
  have hCl_sum_ms : v + (Multiset.replicate (c - 1) v).sum = d := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; omega
  have hC_cons : Multiset.replicate c v = v ::ₘ Multiset.replicate (c - 1) v := by
    rw [← Multiset.replicate_succ, show c - 1 + 1 = c by omega]
  have hBsp : Beven = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rw [← hBl_coe, Multiset.coe_add, List.take_append_drop]
  have hm_in_B2 : (w - 2) ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rcases Multiset.mem_add.mp (hBsp ▸ hwm2_mem) with h1 | h2; exact (hm_in_B1 h1).elim; exact h2
  have hw_in_B2' : w ∈ ((Blist.drop k : List ℕ) : Multiset ℕ).erase (w - 2) := by
    have hw_in_B2 : w ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) := by
      have hget : (Blist.drop k)[0]'(by simp [hBl_len, a]; omega) = w := by rw [List.getElem_drop]; simpa using hxkw
      exact Multiset.mem_coe.mpr (hget ▸ List.getElem_mem _)
    exact (Multiset.mem_erase_of_ne (by omega)).mpr hw_in_B2
  set B1' := (w - 2) ::ₘ ((Blist.take k : List ℕ) : Multiset ℕ)
  set B2' := ((Blist.drop k : List ℕ) : Multiset ℕ).erase (w - 2)
  set C1' := Multiset.replicate (kc - 1) v
  set C2' := Multiset.replicate (c - 1 - (kc - 1)) v
  have hBsp' : Beven = B1' + B2' := by
    rw [hBsp]; conv_lhs => rw [← Multiset.cons_erase hm_in_B2]
    simp only [B1', B2', ← Multiset.singleton_add]; abel
  have hCsp' : Multiset.replicate (c - 1) v = C1' + C2' := by
    dsimp [C1', C2']; rw [← Multiset.replicate_add, show kc - 1 + (c - 1 - (kc - 1)) = c - 1 by omega]
  have hB1'c : B1'.card = k + 1 := by
    simp only [B1', Multiset.card_cons, Multiset.coe_card, List.length_take]; omega
  have hB1's : B1'.sum = ((Blist.take k : List ℕ) : Multiset ℕ).sum + (w - 2) := by
    simp only [B1', Multiset.sum_cons]; omega
  have hB2's : B1'.sum + B2'.sum = Beven.sum := by have := congrArg Multiset.sum hBsp'; rw [Multiset.sum_add] at this; omega
  have hB2'c : B2'.card = a - 1 - k := by have := congrArg Multiset.card hBsp'; rw [Multiset.card_add, hB1'c] at this; omega
  have hC1's : C1'.sum = (kc - 1) * v := by simp [C1', smul_eq_mul]
  have hv_kc : v + (kc - 1) * v = kc * v := by
    rw [show v + (kc - 1) * v = (1 + (kc - 1)) * v by ring, show 1 + (kc - 1) = kc by omega]
  have hC2's : (kc - 1) * v + (c - 1 - (kc - 1)) * v = (c - 1) * v := by
    rw [← Nat.add_mul, show kc - 1 + (c - 1 - (kc - 1)) = c - 1 by omega]
  have h4b1 : 4 * B1'.card ≤ B1'.sum := by
    have := multiset_sum_ge_mul_card (s := B1') (m := 4) (fun x hx => hBe_ge4 x (hBsp' ▸ Multiset.mem_add.mpr (Or.inl hx))); omega
  have h4b2 : 4 * B2'.card ≤ B2'.sum := by
    have := multiset_sum_ge_mul_card (s := B2') (m := 4) (fun x hx => hBe_ge4 x (hBsp' ▸ Multiset.mem_add.mpr (Or.inr hx))); omega
  have h4kc : 4 * kc ≤ kc * v := by nlinarith only [hv4]
  have h4c2 : 4 * (c - 1 - (kc - 1)) ≤ (c - 1 - (kc - 1)) * v := by nlinarith only [hv4]
  have hq1_eq : q - 1 = B2'.card + (c - 1 - (kc - 1)) := by
    clear * - hBC hB2'c hk_lt_B hBl_len hk_lt_p hkc_pos hkc_le hkc_def hc4 hp3 hpq; omega
  rw [hC_cons]
  refine glue_2edge_explicit_gt (s := s) (w := u) (v := v) (B1 := B1') (B2 := B2') (C1 := C1') (C2 := C2')
    hp3 (by omega) hd_eq (by omega) (by omega)
    (fun x hx => ⟨(hBe_ev x hx).2.1, le_trans (hBe_ev x hx).2.2 (le_of_lt hwu)⟩)
    (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; exact ⟨by omega, le_rfl⟩)
    hB_sum hCl_sum_ms (by simp only [Multiset.card_replicate]; clear * - hBC hc4; omega)
    hBsp' hCsp' (by simp only [C1', Multiset.card_replicate, hB1'c]; clear * - hk_lt_p hkc_pos hkc_def; omega)
    (Multiset.card_pos.mp (by simp [C2']; omega))
    (by clear * - h4b1 hB1'c hB1's hAvB' hC1's hv_kc h4kc hk_lt_p hkc_pos hkc_def hw6 hp3; omega)
    (by clear * - hB_sum hB2's hB1's hAvB' hu_eq hC1's hv_kc hC2's hc_v hC_sum h4b2 h4c2 hq1_eq hw6 hv4 hp3 hpq hkc_def; omega)
    (by clear * - hB1's hAvB' hC1's hv_kc hw6 hv4 hkc_def; omega)
    (by clear * - hB1's hAvB' hu_eq hC1's hv_kc hw6 hv4 hkc_def; omega) ?_
  set res := u - ((v - 1) + C1'.sum - 1 - B1'.sum) - 1
  have hres_eq : res = w - 2 := by
    dsimp only [res]; clear * - hB1's hAvB' hu_eq hC1's hv_kc hw6 hv4 hkc_def; omega
  set g := ((res ::ₘ B2') + C2').gcd
  have hg2 : g ≤ 2 := le_two_of_dvd_sub_two (by omega)
    (hres_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hw_in_B2'))))
  refine le_trans (Nat.mul_le_mul_left _ (show q - 1 ≤ B2'.card + C2'.card + 1 by
    simp only [C2', Multiset.card_replicate]; clear * - hq1_eq; omega)) ?_
  exact gcd_le2_ge4_ineq (res := res) hg2 (by clear * - hres_eq hw6; omega)
    (fun x hx => hBe_ge4 x (hBsp' ▸ Multiset.mem_add.mpr (Or.inr hx)))
    (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; omega)
    (Or.inr ⟨by simp only [C2', Multiset.sum_replicate, smul_eq_mul]; clear * - hC1's hC2's hc_v hC_sum hv4; omega,
      by clear * - hres_eq hB_sum hB2's hB1's hAvB' hu_eq hC1's hv_kc hw6 hv4 hkc_def; omega⟩)
    (Or.inr (Or.inl ⟨w, hw_in_B2', hw6⟩))

/-- Helper for `h2_A1b_J2_ncB_ge6`: Case 4 jump (`u = w + 1`, `Blist[k] = w`). -/
private lemma h2_A1b_J2_ncB_ge6_jump {d p q s u w v c k : ℕ} {Beven : Multiset ℕ} {Blist : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hwu : w < u) (hv_ev : Even v) (hv4 : 4 ≤ v) (hw_le_v : w ≤ v)
    (ha2 : 2 ≤ Beven.card) (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2) (hwm2_mem : w - 2 ∈ Beven)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d) (hBC : Beven.card + 2 + c = p + q)
    (hBl_coe : (Blist : Multiset ℕ) = Beven) (hBl_len : Blist.length = Beven.card)
    (hBl_m : Blist[Blist.length - 2]'(by omega) = w - 2) (hBl_w : Blist[Blist.length - 1]'(by omega) = w)
    (hk_lo : max 0 (p - 2 - (c - 1)) ≤ k)
    (hjump : ∃ (hk_lt : k < min Blist.length (p - 2)) (_hkc_pos : 1 ≤ p - 2 - k),
      (Odd u ∧ Blist[k]'(lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)) = u - 1 ∧
        (List.replicate (c - 1) v)[p - 2 - k - 1]'(by simp; omega) = v ∧
        u + (Blist.take k).sum + v = (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum) ∨
      (Odd v ∧ Blist[k]'(lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)) = u ∧
        (List.replicate (c - 1) v)[p - 2 - k - 1]'(by simp; omega) = v - 1 ∧
        u + (Blist.take k).sum + (v - 1) = (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkc_le : p - 2 - k ≤ c - 1 := by omega
  rcases hjump with ⟨hk_lt, hkc_pos, ⟨_, hxk, _, hAvB⟩ | ⟨hv_odd, _, _, _⟩⟩
  · have hk_lt_B : k < Blist.length := lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
    have hk_lt_p : k < p - 2 := lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
    have hu_eq : u = w + 1 := by
      have : Blist[k]'hk_lt_B ≤ w := by
        rcases hBe_sub _ (hBl_coe ▸ Multiset.mem_coe.mpr (List.getElem_mem hk_lt_B)) with h | h <;> omega
      omega
    have hxkw : Blist[k]'hk_lt_B = w := by omega
    have hAvB' : w + 2 + ((Blist.take k : List ℕ) : Multiset ℕ).sum = (p - 2 - k) * v := by
      simp only [Multiset.sum_coe]
      have h1 : ((List.replicate (c - 1) v).take (p - 2 - k)).sum = (p - 2 - k) * v := by
        simp [Nat.min_eq_left hkc_le]
      omega
    by_cases hm_in_B1 : (w - 2) ∈ ((Blist.take k : List ℕ) : Multiset ℕ)
    · exact h2_A1b_J2_ncB_ge6_jump_in hp3 hpq hd_eq hw_ev hw6 hwu hv_ev hv4 hw_le_v ha2 hc4 hBe_sub
        hB_sum hC_sum hBC hBl_coe hBl_len hBl_m hBl_w hk_lt_B hk_lt_p hkc_le hu_eq hxkw hAvB' hm_in_B1
    · exact h2_A1b_J2_ncB_ge6_jump_nin hp3 hpq hd_eq hw_ev hw6 hwu hv4 hc4 hBe_sub hwm2_mem
        hB_sum hC_sum hBC hBl_coe hBl_len hk_lt_B hk_lt_p hkc_pos hkc_le hu_eq hxkw hAvB' hm_in_B1
  · rcases hv_ev with ⟨rv, hrv⟩; rcases hv_odd with ⟨rv', hrv'⟩; omega

/-- Helper for `h2_A1b_J2_ncB_ge6`: strict `<` crossing branch. -/
private lemma h2_A1b_J2_ncB_ge6_lt {d p q s u w v c k : ℕ} {Beven : Multiset ℕ} {Blist : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hwu : w < u) (hv_ev : Even v) (hv4 : 4 ≤ v) (hw_le_v : w ≤ v)
    (ha2 : 2 ≤ Beven.card) (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d) (hBC : Beven.card + 2 + c = p + q)
    (hBl_coe : (Blist : Multiset ℕ) = Beven) (hBl_len : Blist.length = Beven.card)
    (hBl_m : Blist[Blist.length - 2]'(by omega) = w - 2) (hBl_w : Blist[Blist.length - 1]'(by omega) = w)
    (hk_a : k ≤ Beven.card) (hk_p : k ≤ p - 2) (hkc_le : p - 2 - k ≤ c - 1)
    (hAB : u + (Blist.take k).sum < (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum)
    (hv1_lo : 1 + ((List.replicate (c - 1) v).take (p - 2 - k)).sum ≤ u + (Blist.take k).sum)
    (hv1_hi : u + (Blist.take k).sum ≤ (v - 2) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum)
    (hB2_ne : Blist.drop k ≠ [])
    (hd1_lo : p ≤ u + (Blist.take k).sum) (hd1_hi : u + (Blist.take k).sum + q + 1 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a := Beven.card; set Clist := List.replicate (c - 1) v; set kc := p - 2 - k
  have hkc_def : kc = p - 2 - k := rfl
  have hwm2_ev : Even (w - 2) := by rcases hw_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
  have hBe_ge4 : ∀ x ∈ Beven, 4 ≤ x := fun x hx => by rcases hBe_sub x hx with rfl | rfl <;> omega
  have hBe_ev : ∀ x ∈ Beven, Even x ∧ 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases hBe_sub x hx with rfl | rfl; exact ⟨hw_ev, by omega, le_rfl⟩; exact ⟨hwm2_ev, by omega, by omega⟩
  have h3 : v + (c - 1) * v = c * v := by
    rw [show v + (c - 1) * v = (1 + (c - 1)) * v by ring, show 1 + (c - 1) = c by omega]
  have hCl_sum_ms : v + (Multiset.replicate (c - 1) v).sum = d := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; omega
  have hC_cons : Multiset.replicate c v = v ::ₘ Multiset.replicate (c - 1) v := by
    rw [← Multiset.replicate_succ, show c - 1 + 1 = c by omega]
  have hBsp : Beven = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rw [← hBl_coe, Multiset.coe_add, List.take_append_drop]
  have hCsp : Multiset.replicate (c - 1) v = ((Clist.take kc : List ℕ) : Multiset ℕ) + ((Clist.drop kc : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]; rfl
  have hC2_rep : ((Clist.drop kc : List ℕ) : Multiset ℕ) = Multiset.replicate (c - 1 - kc) v := by simp [Clist]; rfl
  have hBdrop_pair : k ≤ Blist.length - 2 →
      (w - 2) ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) ∧ w ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) := fun hle => by
    have hm1 : (w - 2) ∈ Blist.drop k := by
      have hget : (Blist.drop k)[Blist.length - 2 - k]'(by simp; omega) = Blist[Blist.length - 2]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hBl_m, ← hget]; exact List.getElem_mem _
    have hw1 : w ∈ Blist.drop k := by
      have hget : (Blist.drop k)[Blist.length - 1 - k]'(by simp; omega) = Blist[Blist.length - 1]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hBl_w, ← hget]; exact List.getElem_mem _
    exact ⟨Multiset.mem_coe.mpr hm1, Multiset.mem_coe.mpr hw1⟩
  have hBdrop_one : k = Blist.length - 1 → ((Blist.drop k : List ℕ) : Multiset ℕ) = {w} := fun heq => by
    have h1 : Blist.drop k = [w] := by
      refine List.ext_getElem (by simp; omega) (fun i hi _ => ?_)
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [List.getElem_drop, heq, hBl_w]
    rw [h1]; rfl
  have hAB' : u + (Blist.take k).sum < (v - 1) + (Clist.take kc).sum := hAB
  have hv1_lo' : 1 + (Clist.take kc).sum ≤ u + (Blist.take k).sum := hv1_lo
  have hv1_hi' : u + (Blist.take k).sum ≤ (v - 2) + (Clist.take kc).sum := hv1_hi
  rw [hC_cons]
  refine glue_2edge_explicit_lt (s := s) (w := u) (v := v) hp3 (by omega) hd_eq (by omega) (by omega)
    (fun x hx => ⟨(hBe_ev x hx).2.1, le_trans (hBe_ev x hx).2.2 (le_of_lt hwu)⟩)
    (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; exact ⟨by omega, le_rfl⟩)
    hB_sum hCl_sum_ms (by simp only [Multiset.card_replicate]; clear * - hBC hc4; omega)
    hBsp hCsp (by simp only [Multiset.coe_card, List.length_take, hBl_len, a, Clist, List.length_replicate, Nat.min_eq_left hk_a, Nat.min_eq_left hkc_le]; clear * - hk_p hkc_def; omega)
    (by simpa using hB2_ne) hd1_lo hd1_hi hv1_lo hv1_hi ?_
  rw [hC2_rep]
  set B2 : Multiset ℕ := ↑(Blist.drop k)
  set res := v - (u + ((Blist.take k : List ℕ) : Multiset ℕ).sum - ((Clist.take kc : List ℕ) : Multiset ℕ).sum) - 1
  have hres_def : res = v - (u + (Blist.take k).sum - (Clist.take kc).sum) - 1 := rfl
  set g := (B2 + (res ::ₘ Multiset.replicate (c - 1 - kc) v)).gcd
  have hB2_ge4 : ∀ x ∈ B2, 4 ≤ x := fun x hx => hBe_ge4 x (hBsp ▸ Multiset.mem_add.mpr (Or.inr hx))
  have hB2_ev : ∀ x ∈ B2, Even x := fun x hx => (hBe_ev x (hBsp ▸ Multiset.mem_add.mpr (Or.inr hx))).1
  have hB12 := congrArg Multiset.sum hBsp; rw [Multiset.sum_add] at hB12
  have hC12 := congrArg Multiset.sum hCsp; simp only [Multiset.sum_add, hC2_rep, Multiset.sum_replicate, smul_eq_mul] at hC12
  have hB2_c : B2.card = a - k := by simp only [B2, Multiset.coe_card, List.length_drop, hBl_len, a]
  have hq1_eq : q - 1 = B2.card + (c - 1 - kc) := by
    clear * - hBC hB2_c hk_a hk_p hkc_le hkc_def hc4 hp3 hpq; omega
  clear hBsp hCsp hBl_coe hC2_rep hCl_sum_ms hC_cons
  by_cases hC2_0 : c - 1 - kc = 0
  · have hcard_eq : q - 1 = B2.card := by clear * - hq1_eq hC2_0; omega
    have hd2_eq : d - (u + ((Blist.take k : List ℕ) : Multiset ℕ).sum) - 1 = B2.sum := by clear * - hB_sum hB12; omega
    rw [hcard_eq, hd2_eq]
    by_cases hB2_1 : B2.card = 1
    · have hB2_w : B2 = {w} := hBdrop_one (by clear * - hB2_1 hB2_c hBl_len ha2 hk_a; omega)
      have hgw : g ≤ w := Nat.le_of_dvd (by clear * - hw6; omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (hB2_w ▸ Multiset.mem_singleton_self w))))
      rw [hB2_1, mul_one, hB2_w, Multiset.sum_singleton]; exact hgw
    · have hB2_c2 : 2 ≤ B2.card := by
        have : B2.card ≠ 0 := by intro h; exact hB2_ne (List.eq_nil_of_length_eq_zero (by simpa [B2] using h))
        clear * - this hB2_1; omega
      rcases hBdrop_pair (by clear * - hB2_c2 hB2_c hBl_len hk_a; omega) with ⟨hm_in, hw_in⟩
      have hg2 : g ≤ 2 := le_two_of_dvd_sub_two (by clear * - hw6; omega)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hm_in)))
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hw_in)))
      have h4b : B2.card * 4 ≤ B2.sum := multiset_sum_ge_mul_card hB2_ge4
      nlinarith only [hg2, h4b]
  · have hC2_c1 : 1 ≤ c - 1 - kc := by clear * - hC2_0; omega
    have hB12' : (Blist.take k).sum + B2.sum = Beven.sum := by simpa only [Multiset.sum_coe] using hB12.symm
    have hC12' : (Clist.take kc).sum + (c - 1 - kc) * v = (c - 1) * v := by simpa only [Multiset.sum_coe] using hC12.symm
    have hB2_c2 : 2 ≤ B2.card := by
      by_contra hlt2
      have hB2_c1 : B2.card = 1 := by
        have : (Blist.drop k).length ≠ 0 := fun h => hB2_ne (List.eq_nil_of_length_eq_zero h)
        simp [B2] at this hlt2 ⊢; omega
      have hB2_w : B2 = {w} := hBdrop_one (by clear * - hB2_c1 hB2_c hBl_len ha2 hk_a; omega)
      rw [hB2_w, Multiset.sum_singleton] at hB12'
      have h4 : v ≤ (c - 1 - kc) * v := Nat.le_mul_of_pos_left v hC2_c1
      clear * - hB12' hC12' h3 hB_sum hC_sum hAB' h4 hw_le_v hv4; omega
    rcases hBdrop_pair (by clear * - hB2_c2 hB2_c hBl_len hk_a; omega) with ⟨hm_in, hw_in⟩
    have hg2 : g ≤ 2 := le_two_of_dvd_sub_two (by clear * - hw6; omega)
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hm_in)))
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hw_in)))
    have hres_sum_eq : res + (c - 1 - kc) * v = B2.sum := by
      clear * - hres_def hB12' hC12' h3 hB_sum hC_sum hv1_lo' hv1_hi' hAB' hv4; omega
    have hres_ev : Even res := by
      have hB2e : Even B2.sum := by
        have : ∀ M : Multiset ℕ, (∀ x ∈ M, Even x) → Even M.sum := fun M => by
          induction M using Multiset.induction_on with
          | empty => intro _; exact Even.zero
          | cons a t ih => intro h; rw [Multiset.sum_cons]; exact (h a (Multiset.mem_cons_self _ _)).add (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
        exact this B2 hB2_ev
      have hC2e : Even ((c - 1 - kc) * v) := Even.mul_left hv_ev _
      rcases hB2e with ⟨a1, ha1⟩; rcases hC2e with ⟨a2, ha2'⟩
      exact ⟨a1 - a2, by clear * - ha1 ha2' hres_sum_eq; omega⟩
    have hres2 : 2 ≤ res := by
      rcases hres_ev with ⟨rr, hrr⟩; clear * - hrr hres_def hv1_lo' hv1_hi' hv4; omega
    refine le_trans (Nat.mul_le_mul_left _ (show q - 1 ≤ B2.card + (Multiset.replicate (c - 1 - kc) v).card + 1 by
      simp only [Multiset.card_replicate]; clear * - hq1_eq; omega)) ?_
    exact gcd_le2_ge4_ineq (res := res) hg2 hres2 hB2_ge4
      (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; omega)
      (Or.inl ⟨by clear * - hB_sum hB12; omega,
        by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hres_sum_eq hB_sum hB12; omega⟩)
      (Or.inr (Or.inl ⟨w, hw_in, hw6⟩))

/-- Helper for `h2_A1b_J2_ncB_ge6`: strict `>` crossing branch. -/
private lemma h2_A1b_J2_ncB_ge6_gt {d p q s u w v c k : ℕ} {Beven : Multiset ℕ} {Blist : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hwu : w < u) (hv_ev : Even v) (hv4 : 4 ≤ v) (hw_le_v : w ≤ v)
    (ha2 : 2 ≤ Beven.card) (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d) (hBC : Beven.card + 2 + c = p + q)
    (hBl_coe : (Blist : Multiset ℕ) = Beven) (hBl_len : Blist.length = Beven.card)
    (hBl_m : Blist[Blist.length - 2]'(by omega) = w - 2) (hBl_w : Blist[Blist.length - 1]'(by omega) = w)
    (hk_a : k ≤ Beven.card) (hk_p : k ≤ p - 2) (hkc_le : p - 2 - k ≤ c - 1)
    (hBA : (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum < u + (Blist.take k).sum)
    (hw1_lo : 2 + (Blist.take k).sum ≤ (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum)
    (hw1_hi : (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum ≤ (u - 1) + (Blist.take k).sum)
    (hC2_ne : (List.replicate (c - 1) v).drop (p - 2 - k) ≠ [])
    (hd1_lo : p ≤ (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum)
    (hd1_hi : (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum + q + 1 ≤ d)
    (hprov : k = max 0 (p - 2 - (List.replicate (c - 1) v).length) ∨
      u + (Blist.take (k - 1)).sum < 1 + ((List.replicate (c - 1) v).take (p - 2 - (k - 1))).sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a := Beven.card; set Clist := List.replicate (c - 1) v; set kc := p - 2 - k
  have hkc_def : kc = p - 2 - k := rfl
  have hwm2_ev : Even (w - 2) := by rcases hw_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
  have hBe_ge4 : ∀ x ∈ Beven, 4 ≤ x := fun x hx => by rcases hBe_sub x hx with rfl | rfl <;> omega
  have hBe_ev : ∀ x ∈ Beven, Even x ∧ 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases hBe_sub x hx with rfl | rfl; exact ⟨hw_ev, by omega, le_rfl⟩; exact ⟨hwm2_ev, by omega, by omega⟩
  have h3 : v + (c - 1) * v = c * v := by
    rw [show v + (c - 1) * v = (1 + (c - 1)) * v by ring, show 1 + (c - 1) = c by omega]
  have hCl_sum_ms : v + (Multiset.replicate (c - 1) v).sum = d := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; omega
  have hC_cons : Multiset.replicate c v = v ::ₘ Multiset.replicate (c - 1) v := by
    rw [← Multiset.replicate_succ, show c - 1 + 1 = c by omega]
  have hBsp : Beven = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rw [← hBl_coe, Multiset.coe_add, List.take_append_drop]
  have hCsp : Multiset.replicate (c - 1) v = ((Clist.take kc : List ℕ) : Multiset ℕ) + ((Clist.drop kc : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]; rfl
  have hC2_rep : ((Clist.drop kc : List ℕ) : Multiset ℕ) = Multiset.replicate (c - 1 - kc) v := by simp [Clist]; rfl
  have hBdrop_pair : k ≤ Blist.length - 2 →
      (w - 2) ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) ∧ w ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) := fun hle => by
    have hm1 : (w - 2) ∈ Blist.drop k := by
      have hget : (Blist.drop k)[Blist.length - 2 - k]'(by simp; omega) = Blist[Blist.length - 2]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hBl_m, ← hget]; exact List.getElem_mem _
    have hw1 : w ∈ Blist.drop k := by
      have hget : (Blist.drop k)[Blist.length - 1 - k]'(by simp; omega) = Blist[Blist.length - 1]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hBl_w, ← hget]; exact List.getElem_mem _
    exact ⟨Multiset.mem_coe.mpr hm1, Multiset.mem_coe.mpr hw1⟩
  have hBdrop_one : k = Blist.length - 1 → ((Blist.drop k : List ℕ) : Multiset ℕ) = {w} := fun heq => by
    have h1 : Blist.drop k = [w] := by
      refine List.ext_getElem (by simp; omega) (fun i hi _ => ?_)
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [List.getElem_drop, heq, hBl_w]
    rw [h1]; rfl
  have hC2_c1 : 1 ≤ c - 1 - kc := by
    have : (Clist.drop kc).length ≠ 0 := fun h => hC2_ne (List.eq_nil_of_length_eq_zero h)
    simp [Clist] at this; omega
  have hBA' : (v - 1) + (Clist.take kc).sum < u + (Blist.take k).sum := hBA
  have hw1_lo' : 2 + (Blist.take k).sum ≤ (v - 1) + (Clist.take kc).sum := hw1_lo
  have hw1_hi' : (v - 1) + (Clist.take kc).sum ≤ (u - 1) + (Blist.take k).sum := hw1_hi
  rw [hC_cons]
  refine glue_2edge_explicit_gt (s := s) (w := u) (v := v) hp3 (by omega) hd_eq (by omega) (by omega)
    (fun x hx => ⟨(hBe_ev x hx).2.1, le_trans (hBe_ev x hx).2.2 (le_of_lt hwu)⟩)
    (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; exact ⟨by omega, le_rfl⟩)
    hB_sum hCl_sum_ms (by simp only [Multiset.card_replicate]; clear * - hBC hc4; omega)
    hBsp hCsp (by simp only [Multiset.coe_card, List.length_take, hBl_len, a, Clist, List.length_replicate, Nat.min_eq_left hk_a, Nat.min_eq_left hkc_le]; clear * - hk_p hkc_def; omega)
    (by simpa using hC2_ne) hd1_lo hd1_hi hw1_lo hw1_hi ?_
  rw [hC2_rep]
  set B2 : Multiset ℕ := ↑(Blist.drop k)
  set res := u - ((v - 1) + ((Clist.take kc : List ℕ) : Multiset ℕ).sum - 1 - ((Blist.take k : List ℕ) : Multiset ℕ).sum) - 1
  have hres_def : res = u - ((v - 1) + (Clist.take kc).sum - 1 - (Blist.take k).sum) - 1 := rfl
  set g := ((res ::ₘ B2) + Multiset.replicate (c - 1 - kc) v).gcd
  have hB2_ge4 : ∀ x ∈ B2, 4 ≤ x := fun x hx => hBe_ge4 x (hBsp ▸ Multiset.mem_add.mpr (Or.inr hx))
  have hB2_ev : ∀ x ∈ B2, Even x := fun x hx => (hBe_ev x (hBsp ▸ Multiset.mem_add.mpr (Or.inr hx))).1
  have hB12 := congrArg Multiset.sum hBsp; rw [Multiset.sum_add] at hB12
  have hC12 := congrArg Multiset.sum hCsp; simp only [Multiset.sum_add, hC2_rep, Multiset.sum_replicate, smul_eq_mul] at hC12
  have hB12' : (Blist.take k).sum + B2.sum = Beven.sum := by simpa only [Multiset.sum_coe] using hB12.symm
  have hC12' : (Clist.take kc).sum + (c - 1 - kc) * v = (c - 1) * v := by simpa only [Multiset.sum_coe] using hC12.symm
  have hB2_c : B2.card = a - k := by simp only [B2, Multiset.coe_card, List.length_drop, hBl_len, a]
  have hq1_eq : q - 1 = B2.card + (c - 1 - kc) := by
    clear * - hBC hB2_c hk_a hk_p hkc_le hkc_def hc4 hp3 hpq; omega
  have hd2_eq : d - ((v - 1) + ((Clist.take kc : List ℕ) : Multiset ℕ).sum) - 1 = (c - 1 - kc) * v := by
    simp only [Multiset.sum_coe]; clear * - hC12' h3 hC_sum hv4; omega
  have hres_sum : res + B2.sum = (c - 1 - kc) * v := by
    clear * - hres_def hB12' hC12' h3 hB_sum hC_sum hw1_lo' hw1_hi' hBA' hv4 hwu; omega
  have hres_ev : Even res := by
    have hB2e : Even B2.sum := by
      have : ∀ M : Multiset ℕ, (∀ x ∈ M, Even x) → Even M.sum := fun M => by
        induction M using Multiset.induction_on with
        | empty => intro _; exact Even.zero
        | cons a t ih => intro h; rw [Multiset.sum_cons]; exact (h a (Multiset.mem_cons_self _ _)).add (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
      exact this B2 hB2_ev
    have hC2e : Even ((c - 1 - kc) * v) := Even.mul_left hv_ev _
    rcases hB2e with ⟨a1, ha1⟩; rcases hC2e with ⟨a2, ha2'⟩; exact ⟨a2 - a1, by clear * - ha1 ha2' hres_sum; omega⟩
  have hres2 : 2 ≤ res := by
    rcases hres_ev with ⟨rr, hrr⟩; clear * - hrr hres_def hw1_lo' hw1_hi' hBA' hv4 hwu; omega
  clear hBsp hCsp hC2_rep hCl_sum_ms hC_cons
  by_cases hB2_c2 : 2 ≤ B2.card
  · rcases hBdrop_pair (by clear * - hB2_c2 hB2_c hBl_len hk_a; omega) with ⟨hm_in, hw_in⟩
    have hg2 : g ≤ 2 := le_two_of_dvd_sub_two (by clear * - hw6; omega)
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hm_in))))
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hw_in))))
    refine le_trans (Nat.mul_le_mul_left _ (show q - 1 ≤ B2.card + (Multiset.replicate (c - 1 - kc) v).card + 1 by
      simp only [Multiset.card_replicate]; clear * - hq1_eq; omega)) ?_
    exact gcd_le2_ge4_ineq (res := res) hg2 hres2 hB2_ge4
      (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; omega)
      (Or.inr ⟨by simp only [Multiset.sum_replicate, smul_eq_mul]; exact hd2_eq.symm,
        by clear * - hd2_eq hres_sum; omega⟩)
      (Or.inr (Or.inl ⟨w, hw_in, hw6⟩))
  · have hka_ne : k ≠ a := by
      intro hka
      rcases hprov with hlo | hprev
      · simp [Clist] at hlo; clear * - hlo hka ha2 hC2_c1 hkc_def hk_p; omega
      · have h1 : (Blist.take (k - 1)).sum + w = Beven.sum := by
          have htk : Blist.take a = Blist.take (a - 1) ++ [Blist[a - 1]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (i := a - 1) (l := Blist) (by omega)
            rwa [show a - 1 + 1 = a by omega] at this
          have hsum := congrArg List.sum htk
          rw [List.take_of_length_le (by omega), ← Multiset.sum_coe, hBl_coe, List.sum_append, List.sum_singleton,
            show Blist[a - 1]'(by omega) = w by rw [← hBl_w]; congr 1; omega] at hsum
          rw [hka]; omega
        have h2 : (Clist.take (p - 2 - (k - 1))).sum = (kc + 1) * v := by
          simp [Clist, show p - 2 - (k - 1) = kc + 1 by clear * - hka ha2 hk_p hkc_def; omega,
            Nat.min_eq_left (by clear * - hC2_c1; omega : kc + 1 ≤ c - 1)]
        rw [show ((List.replicate (c - 1) v).take (p - 2 - (k - 1))).sum = (kc + 1) * v from h2] at hprev
        have hB2_0 : B2.card = 0 := by clear * - hB2_c hka; omega
        have h4 : (kc + 1) * v + (q - 2) * v = (c - 1) * v := by
          rw [← Nat.add_mul, show kc + 1 + (q - 2) = c - 1 by clear * - hq1_eq hB2_0 hC2_c1 hp3 hpq; omega]
        have h5 : v ≤ (q - 2) * v := Nat.le_mul_of_pos_left v (by clear * - hp3 hpq; omega)
        clear * - hprev h1 hB_sum hC_sum h3 h4 h5 hw_le_v hv4; omega
    have hk_am1 : k = a - 1 := by clear * - hB2_c2 hB2_c hk_a hka_ne; omega
    have hB2_c1 : B2.card = 1 := by clear * - hB2_c hk_am1 ha2; omega
    have hB2_w : B2 = {w} := hBdrop_one (by clear * - hk_am1 hBl_len; omega)
    have hC2_c2 : 2 ≤ c - 1 - kc := by clear * - hq1_eq hB2_c1 hp3 hpq hBC ha2 hc4; omega
    have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (hB2_w ▸ Multiset.mem_singleton_self w))))
    have hgv_le : g ≤ v := Nat.le_of_dvd (by clear * - hv4; omega) hgv
    have hgv_lt : g < v := by
      apply lt_of_le_of_ne hgv_le
      intro hgv_eq
      have hvw_eq : v = w := le_antisymm (Nat.le_of_dvd (by clear * - hw6; omega) (hgv_eq ▸ hgw)) hw_le_v
      have h1_prev : (Blist.take (k - 1)).sum + (w - 2) = (Blist.take k).sum := by
        have htk : Blist.take k = Blist.take (k - 1) ++ [Blist[k - 1]'(by omega)] := by
          have := List.take_succ_eq_append_getElem (i := k - 1) (l := Blist) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        have hsum := congrArg List.sum htk
        rw [List.sum_append, List.sum_singleton, show Blist[k - 1]'(by omega) = w - 2 by rw [← hBl_m]; congr 1; omega] at hsum
        omega
      have hcv2 : (c - 2) * v + 2 * v = c * v := by rw [← Nat.add_mul, show c - 2 + 2 = c by omega]
      have hA_km1 : u + (Blist.take (k - 1)).sum = (c - 2) * v + 1 := by
        rw [hB2_w, Multiset.sum_singleton] at hB12'
        clear * - h1_prev hB12' hB_sum hC_sum hcv2 hvw_eq hw6; omega
      rcases hprov with hlo | hprev
      · simp [Clist] at hlo; clear * - hlo hk_am1 ha2 hC2_c2 hkc_def hk_p; omega
      · have h2 : (Clist.take (p - 2 - (k - 1))).sum = (kc + 1) * v := by
          simp [Clist, show p - 2 - (k - 1) = kc + 1 by clear * - hk_am1 ha2 hk_p hkc_def; omega,
            Nat.min_eq_left (by clear * - hC2_c2; omega : kc + 1 ≤ c - 1)]
        rw [show ((List.replicate (c - 1) v).take (p - 2 - (k - 1))).sum = (kc + 1) * v from h2] at hprev
        have hlt_v : (c - 2) * v < (kc + 1) * v := by clear * - hA_km1 hprev; omega
        have hlt_c : c - 2 < kc + 1 := by nlinarith only [hlt_v, hv4]
        clear * - hlt_c hC2_c2 hc4; omega
    have hg2v : 2 * g ≤ v := by
      rcases hgv with ⟨r, hr⟩
      have hr2 : 2 ≤ r := by
        by_contra hlt; have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl <;> omega
      nlinarith only [hr, hr2]
    rw [hd2_eq, show q - 1 = (c - 1 - kc) + 1 by clear * - hq1_eq hB2_c1; omega]
    nlinarith only [hg2v, hC2_c2]

/-- Helper for `h2_A1b_J2_ncB_ge6`: exact-tie crossing branch. -/
private lemma h2_A1b_J2_ncB_ge6_tie {d p q s u w v c k : ℕ} {Beven : Multiset ℕ} {Blist : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hwu : w < u) (hv_ev : Even v) (hv4 : 4 ≤ v) (hw_le_v : w ≤ v)
    (ha2 : 2 ≤ Beven.card) (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d) (hBC : Beven.card + 2 + c = p + q)
    (hBl_coe : (Blist : Multiset ℕ) = Beven) (hBl_len : Blist.length = Beven.card)
    (hBl_m : Blist[Blist.length - 2]'(by omega) = w - 2) (hBl_w : Blist[Blist.length - 1]'(by omega) = w)
    (hk_a : k ≤ Beven.card) (hk_p : k ≤ p - 2) (hkc_le : p - 2 - k ≤ c - 1)
    (hAB : u + (Blist.take k).sum = (v - 1) + ((List.replicate (c - 1) v).take (p - 2 - k)).sum)
    (hB2_ne : Blist.drop k ≠ [])
    (hC2_ne : (List.replicate (c - 1) v).drop (p - 2 - k) ≠ []) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hv_ev
  set a := Beven.card; set Clist := List.replicate (c - 1) v; set kc := p - 2 - k
  have hkc_def : kc = p - 2 - k := rfl
  have hwm2_ev : Even (w - 2) := by rcases hw_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
  have hBe_ge4 : ∀ x ∈ Beven, 4 ≤ x := fun x hx => by rcases hBe_sub x hx with rfl | rfl <;> omega
  have hBe_ev : ∀ x ∈ Beven, Even x ∧ 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases hBe_sub x hx with rfl | rfl; exact ⟨hw_ev, by omega, le_rfl⟩; exact ⟨hwm2_ev, by omega, by omega⟩
  have h3 : v + (c - 1) * v = c * v := by
    rw [show v + (c - 1) * v = (1 + (c - 1)) * v by ring, show 1 + (c - 1) = c by omega]
  have hCl_sum_ms : v + (Multiset.replicate (c - 1) v).sum = d := by
    simp only [Multiset.sum_replicate, smul_eq_mul]; omega
  have hC_cons : Multiset.replicate c v = v ::ₘ Multiset.replicate (c - 1) v := by
    rw [← Multiset.replicate_succ, show c - 1 + 1 = c by omega]
  have hBsp : Beven = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rw [← hBl_coe, Multiset.coe_add, List.take_append_drop]
  have hCsp : Multiset.replicate (c - 1) v = ((Clist.take kc : List ℕ) : Multiset ℕ) + ((Clist.drop kc : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]; rfl
  have hC2_rep : ((Clist.drop kc : List ℕ) : Multiset ℕ) = Multiset.replicate (c - 1 - kc) v := by simp [Clist]; rfl
  have hBdrop_pair : k ≤ Blist.length - 2 →
      (w - 2) ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) ∧ w ∈ ((Blist.drop k : List ℕ) : Multiset ℕ) := fun hle => by
    have hm1 : (w - 2) ∈ Blist.drop k := by
      have hget : (Blist.drop k)[Blist.length - 2 - k]'(by simp; omega) = Blist[Blist.length - 2]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hBl_m, ← hget]; exact List.getElem_mem _
    have hw1 : w ∈ Blist.drop k := by
      have hget : (Blist.drop k)[Blist.length - 1 - k]'(by simp; omega) = Blist[Blist.length - 1]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hBl_w, ← hget]; exact List.getElem_mem _
    exact ⟨Multiset.mem_coe.mpr hm1, Multiset.mem_coe.mpr hw1⟩
  have hBdrop_one : k = Blist.length - 1 → ((Blist.drop k : List ℕ) : Multiset ℕ) = {w} := fun heq => by
    have h1 : Blist.drop k = [w] := by
      refine List.ext_getElem (by simp; omega) (fun i hi _ => ?_)
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [List.getElem_drop, heq, hBl_w]
    rw [h1]; rfl
  set B2 : Multiset ℕ := ↑(Blist.drop k)
  have hB12 := congrArg Multiset.sum hBsp; rw [Multiset.sum_add] at hB12
  have hC12 := congrArg Multiset.sum hCsp; simp only [Multiset.sum_add, hC2_rep, Multiset.sum_replicate, smul_eq_mul] at hC12
  have hB12' : (Blist.take k).sum + B2.sum = Beven.sum := by simpa only [Multiset.sum_coe] using hB12.symm
  have hC12' : (Clist.take kc).sum + (c - 1 - kc) * v = (c - 1) * v := by simpa only [Multiset.sum_coe] using hC12.symm
  have hC1_eq : (Clist.take kc).sum = kc * v := by simp [Clist, Nat.min_eq_left hkc_le]
  have hAB' : u + (Blist.take k).sum = (v - 1) + kc * v := by
    have h0 : u + (Blist.take k).sum = (v - 1) + (Clist.take kc).sum := hAB
    rw [hC1_eq] at h0; exact h0
  have hB2_eq_C2 : B2.sum = (c - 1 - kc) * v := by
    rw [hC1_eq] at hC12'; clear * - hB12' hC12' h3 hB_sum hC_sum hAB' hv4; omega
  have hB2_c : B2.card = a - k := by simp only [B2, Multiset.coe_card, List.length_drop, hBl_len, a]
  have hcard : B2.card + (c - 1 - kc) = q - 1 := by
    clear * - hBC hB2_c hk_a hk_p hkc_le hkc_def hc4 hp3 hpq; omega
  have hB2_c2 : 2 ≤ B2.card := by
    by_contra hlt2
    have hB2_c1 : B2.card = 1 := by
      have : (Blist.drop k).length ≠ 0 := fun h => hB2_ne (List.eq_nil_of_length_eq_zero h)
      simp [B2] at this hlt2 ⊢; omega
    have hB2_w : B2 = {w} := hBdrop_one (by clear * - hB2_c1 hB2_c hBl_len ha2 hk_a; omega)
    rw [hB2_w, Multiset.sum_singleton] at hB2_eq_C2
    have hC2_c2 : 2 ≤ c - 1 - kc := by clear * - hcard hB2_c1 hBC ha2 hc4 hpq; omega
    nlinarith only [hB2_eq_C2, hC2_c2, hw_le_v, hv4]
  rcases hBdrop_pair (by clear * - hB2_c2 hB2_c hBl_len hk_a; omega) with ⟨hm_in, hw_in⟩
  have h4b1 : 4 * k ≤ (Blist.take k).sum := by
    have := multiset_sum_ge_mul_card (s := ((Blist.take k : List ℕ) : Multiset ℕ)) (m := 4)
      (fun x hx => hBe_ge4 x (hBsp ▸ Multiset.mem_add.mpr (Or.inl hx)))
    simp only [Multiset.coe_card, List.length_take, hBl_len, a, Nat.min_eq_left hk_a, Multiset.sum_coe] at this; omega
  have h4kc : 4 * kc ≤ kc * v := by nlinarith only [hv4]
  have h4b : 4 * B2.card ≤ B2.sum := by
    have := multiset_sum_ge_mul_card (s := B2) (m := 4) (fun x hx => hBe_ge4 x (hBsp ▸ Multiset.mem_add.mpr (Or.inr hx))); omega
  have h4c : 4 * (c - 1 - kc) ≤ (c - 1 - kc) * v := by nlinarith only [hv4]
  rw [hC_cons]
  refine glue_2edge_explicit_star (s := s) (w := u) (v := v) (t := w - 2) hp3 (by omega) hd_eq (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun x hx => ⟨(hBe_ev x hx).2.1, le_trans (hBe_ev x hx).2.2 (le_of_lt hwu)⟩)
    (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; exact ⟨by omega, le_rfl⟩)
    hB_sum hCl_sum_ms (by simp only [Multiset.card_replicate]; clear * - hBC hc4; omega)
    hBsp hCsp (by simp only [Multiset.coe_card, List.length_take, hBl_len, a, Clist, List.length_replicate, Nat.min_eq_left hk_a, Nat.min_eq_left hkc_le]; clear * - hk_p hkc_def; omega)
    (by simpa [B2] using hB2_ne) (by simpa using hC2_ne)
    (by simpa using hAB) (Or.inl hm_in)
    (by simp only [Multiset.sum_coe]; clear * - h4b1 h4kc hAB' hwu hw_le_v hw6 hp3 hk_p hkc_def; omega)
    (by simp only [Multiset.sum_coe]; clear * - hB12' hB_sum h4b h4c hB2_eq_C2 hcard hwu hw6 hp3 hpq; omega)
    (by rw [hC2_rep]
        set g := (B2 + Multiset.replicate (c - 1 - kc) v).gcd
        have hg2 : g ≤ 2 := le_two_of_dvd_sub_two (by clear * - hw6; omega)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hm_in)))
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hw_in)))
        have hd_sub : d - (u + ((Blist.take k : List ℕ) : Multiset ℕ).sum - (w - 2)) - (w - 2 + 1) = B2.sum := by
          simp only [Multiset.sum_coe]; clear * - hB12' hB_sum hwu hw6; omega
        have hq2_le : q - 2 ≤ B2.card + (c - 1 - kc) := by clear * - hcard; omega
        rw [hd_sub]; nlinarith only [hg2, h4b, h4c, hB2_eq_C2, hq2_le])

/-- Helper for `h2_A1b_J2_ncB`: Subcase 3 (`6 ≤ w ≤ v`). -/
private lemma h2_A1b_J2_ncB_ge6 {d p q s u w v c : ℕ} {Beven : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hu_odd : Odd u) (hw_ev : Even w) (hw4 : 4 ≤ w) (hwu : w < u)
    (hv_ev : Even v) (hv4 : 4 ≤ v)
    (ha2 : 2 ≤ Beven.card) (hc4 : 4 ≤ c)
    (hBe_sub : ∀ x ∈ Beven, x = w ∨ x = w - 2) (hw_mem : w ∈ Beven) (hwm2_mem : w - 2 ∈ Beven)
    (hB_sum : 1 + u + Beven.sum = d) (hC_sum : c * v = d)
    (hBC : Beven.card + 2 + c = p + q) (hw_le_v : w ≤ v) (hw4_eq : w ≠ 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ u ::ₘ Beven ∧
      fullCycleType z = Multiset.replicate c v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a := Beven.card
  have hwm2_ev : Even (w - 2) := by rcases hw_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
  have hBe_ev : ∀ x ∈ Beven, Even x ∧ 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases hBe_sub x hx with rfl | rfl; exact ⟨hw_ev, by omega, le_rfl⟩; exact ⟨hwm2_ev, by omega, by omega⟩
  have hw6 : 6 ≤ w := by rcases hw_ev with ⟨rw_, hrw⟩; omega
  rcases exists_tail_pair_list hwm2_mem hw_mem (by omega) with ⟨Blist, hBl_coe, hBl_len, _, hBl_m, hBl_w⟩
  set Clist := List.replicate (c - 1) v
  have hCl_sum : v + Clist.sum = d := by
    simp only [Clist, List.sum_replicate, smul_eq_mul]
    have : v + (c - 1) * v = c * v := by rw [show v + (c - 1) * v = (1 + (c - 1)) * v by ring, show 1 + (c - 1) = c by omega]
    omega
  rcases odd_anchor_find_crossing (d := d) (f1 := p) (f2 := q) (w_anc := u) (v_anc := v) Blist Clist
    hp3 (by omega) (by omega) hv4 (Or.inl ⟨hu_odd, hv_ev⟩)
    (fun x hx => ⟨(hBe_ev x (hBl_coe ▸ Multiset.mem_coe.mpr hx)).1, (hBe_ev x (hBl_coe ▸ Multiset.mem_coe.mpr hx)).2.1,
      le_trans (hBe_ev x (hBl_coe ▸ Multiset.mem_coe.mpr hx)).2.2 (le_of_lt hwu)⟩)
    (fun y hy => by rw [(List.mem_replicate.mp hy).2]; exact ⟨hv_ev, by omega, le_rfl⟩)
    (by rw [← Multiset.sum_coe, hBl_coe]; exact hB_sum) hCl_sum (by simp [hBl_len, Clist]; omega) with
    ⟨k, hk_lo, hk_hi, hcase⟩
  have hk_a : k ≤ a := by simp [hBl_len] at hk_hi; omega
  have hk_p : k ≤ p - 2 := by simp at hk_hi; omega
  have hkc_le : p - 2 - k ≤ c - 1 := by simp [Clist] at hk_lo; omega
  rcases hcase with hlt | hgt | htie | hjump
  · rcases hlt with ⟨hAB, hv1_lo, hv1_hi, hB2_ne, hd1_lo, hd1_hi⟩
    exact h2_A1b_J2_ncB_ge6_lt hp3 hpq hd_eq hw_ev hw6 hwu hv_ev hv4 hw_le_v ha2 hc4 hBe_sub
      hB_sum hC_sum hBC hBl_coe hBl_len hBl_m hBl_w hk_a hk_p hkc_le hAB hv1_lo hv1_hi hB2_ne hd1_lo hd1_hi
  · rcases hgt with ⟨hBA, hw1_lo, hw1_hi, hC2_ne, hd1_lo, hd1_hi, hprov⟩
    exact h2_A1b_J2_ncB_ge6_gt hp3 hpq hd_eq hw_ev hw6 hwu hv_ev hv4 hw_le_v ha2 hc4 hBe_sub
      hB_sum hC_sum hBC hBl_coe hBl_len hBl_m hBl_w hk_a hk_p hkc_le hBA hw1_lo hw1_hi hC2_ne hd1_lo hd1_hi hprov
  · rcases htie with ⟨hAB, hB2_ne, hC2_ne⟩
    exact h2_A1b_J2_ncB_ge6_tie hp3 hpq hd_eq hw_ev hw6 hwu hv_ev hv4 hw_le_v ha2 hc4 hBe_sub
      hB_sum hC_sum hBC hBl_coe hBl_len hBl_m hBl_w hk_a hk_p hkc_le hAB hB2_ne hC2_ne
  · exact h2_A1b_J2_ncB_ge6_jump hp3 hpq hd_eq hw_ev hw6 hwu hv_ev hv4 hw_le_v ha2 hc4 hBe_sub hwm2_mem
      hB_sum hC_sum hBC hBl_coe hBl_len hBl_m hBl_w (by simpa [Clist] using hk_lo) hjump

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

open OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  fun _ _ _ _ _ _ _ _ _ => h2_A1b_J2_ncB_ge6
