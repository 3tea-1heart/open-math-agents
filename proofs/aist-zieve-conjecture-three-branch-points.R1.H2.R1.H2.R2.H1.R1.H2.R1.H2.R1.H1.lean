import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Proof of aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @pokemonlover1234
--
-- Proves the K1 leaf of H2.R1.H2.R1: one side has a fixed point (1 in b) and the
-- other has all parts <= 3 with a unique 3-cycle (or b <-> c).
-- Reduces directly to the genus-1 twos-ones interval (h2_twos_ones_interval) via
-- lift_opB after splitting the unique 3-cycle into (2, 1).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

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

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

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

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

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

private lemma arc_oL_conj {α : Type*} [Fintype α] [DecidableEq α] (p q : Perm α) (a : α) :
    oL (q * p * q⁻¹) (q a) = oL p a := by
  unfold oL
  have himg : orbSet (q * p * q⁻¹) (q a) = (orbSet p a).map q.toEmbedding := by
    ext y
    simp only [mem_orbSet, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨q⁻¹ y, ⟨m, ?_⟩, q.apply_symm_apply y⟩
      rw [conj_zpow] at hm
      have h1 := congrArg (fun x => q⁻¹ x) hm
      simpa [Perm.mul_apply] using h1
    · rintro ⟨z, ⟨m, hm⟩, rfl⟩
      exact ⟨m, by rw [conj_zpow]; simp [Perm.mul_apply, hm]⟩
  rw [himg, Finset.card_map]

private lemma arc_sameCycle_conj_iff {α : Type*} (p q : Perm α) (a b : α) :
    (q * p * q⁻¹).SameCycle (q a) (q b) ↔ p.SameCycle a b := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [conj_zpow] at hm
    have h1 := congrArg (fun x => q⁻¹ x) hm
    simpa [Perm.mul_apply] using h1
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [conj_zpow]; simp [Perm.mul_apply, hm]⟩

private lemma orbSet_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
  ext x
  simp only [mem_orbSet, Finset.mem_union]
  exact sameCycle_mul_swap p hab x

private lemma arc_not_sameCycle_of_fix {α : Type*} {p : Perm α} {a b : α}
    (ha : p a = a) (hne : a ≠ b) : ¬ p.SameCycle a b := by
  rintro ⟨m, hm⟩
  have hfix : ∀ n : ℤ, (p ^ n) a = a := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Perm.mul_apply, ha, ih]
    | pred n ih =>
      rw [zpow_sub_one, Perm.mul_apply]
      have hinv : p⁻¹ a = a := p.symm_apply_eq.mpr ha.symm
      rw [hinv, ih]
  exact hne ((hfix m).symm.trans hm)

private lemma arc_orbSet_two_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (hab : p a = b) (hba : p b = a) :
    orbSet p a = {a, b} := by
  ext v
  simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    have h2 : ∀ n : ℤ, (p ^ n) a = a ∨ (p ^ n) a = b := by
      intro n
      induction n using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hab
        · exact Or.inl hba
      | pred n ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr (p.symm_apply_eq.mpr hba.symm)
        · exact Or.inl (p.symm_apply_eq.mpr hab.symm)
    exact h2 m
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [hab]⟩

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

/-- Higher-genus `r = 2` constellation with optional `(p,p)`, `(q,q)`, and `(p,q)` `y`-corners. -/
private def HasR2Corners (d p q : ℕ) (b c : Multiset ℕ) (hpp hqq hpq : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g₁ g₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x g₁ = p ∧ oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
    (hpp = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₁ (y u)) ∧
    (hqq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₂ u ∧ x.SameCycle g₂ (y u)) ∧
    (hpq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₂ (y u))

private lemma hasR2Corners_to_realizable {d p q : ℕ} {b c : Multiset ℕ} {hpp hqq hpq : Bool}
    (h : HasR2Corners d p q b c hpp hqq hpq) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma hasR2Corners_cast {d d' p p' q q' : ℕ} {b b' c c' : Multiset ℕ}
    {hpp hqq hpq : Bool} (hd : d = d') (hp : p = p') (hq : q = q')
    (hb : b = b') (hc : c = c') (h : HasR2Corners d p q b c hpp hqq hpq) :
    HasR2Corners d' p' q' b' c' hpp hqq hpq := by
  subst hd; subst hp; subst hq; subst hb; subst hc; exact h

/-- Swap `p ↔ q` on `HasR2Corners` via `(x⁻¹, y⁻¹, y * z⁻¹ * y⁻¹)`, swapping `hpp ↔ hqq`
    and preserving `hpq`. -/
private lemma hasR2Corners_symm {d p q : ℕ} {b c : Multiset ℕ} {hpp hqq hpq : Bool}
    (h : HasR2Corners d p q b c hpp hqq hpq) :
    HasR2Corners d q p b c hqq hpp hpq := by
  rcases h with ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3⟩
  have hxyz' : x⁻¹ * y⁻¹ * (y * z⁻¹ * y⁻¹) = 1 := triple_rev hxyz
  have htr' : Transitive x⁻¹ y⁻¹ (y * z⁻¹ * y⁻¹) := by
    rw [transitive_iff_xy hxyz']
    rw [transitive_iff_xy hxyz] at htr
    have hle : Subgroup.closure ({x, y} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs; rcases hs with hs | hs
      · rw [hs, ← inv_inv x]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [hs, ← inv_inv y]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j; rcases htr i j with ⟨g, hg, hgi⟩; exact ⟨g, hle hg, hgi⟩
  have hfx' : fullCycleType x⁻¹ = q ::ₘ p ::ₘ Multiset.replicate (d - q - p) 1 := by
    rw [fullCycleType_inv, hfx, Multiset.cons_swap, show d - q - p = d - p - q by omega]
  have hfy' : fullCycleType y⁻¹ = b := by rw [fullCycleType_inv, hfy]
  have hfz' : fullCycleType (y * z⁻¹ * y⁻¹) = c := by rw [fullCycleType_conj, fullCycleType_inv, hfz]
  refine ⟨x⁻¹, y⁻¹, y * z⁻¹ * y⁻¹, g₂, g₁, hxyz', htr', hfx', hfy', hfz',
    by rw [oL_inv]; exact hg₂, by rw [oL_inv]; exact hg₁,
    fun hc => hns ((sameCycle_inv_iff x g₂ g₁).mp hc).symm, ?_, ?_, ?_⟩
  · intro hq'; rcases h2 hq' with ⟨u, hne, hu1, hu2⟩
    refine ⟨y u, fun heq => hne (by simpa [perm_inv_apply] using heq.symm),
      (sameCycle_inv_iff x g₂ (y u)).mpr hu2,
      by rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₂ u).mpr hu1⟩
  · intro hp'; rcases h1 hp' with ⟨u, hne, hu1, hu2⟩
    refine ⟨y u, fun heq => hne (by simpa [perm_inv_apply] using heq.symm),
      (sameCycle_inv_iff x g₁ (y u)).mpr hu2,
      by rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₁ u).mpr hu1⟩
  · intro hpq'; rcases h3 hpq' with ⟨u, hne, hu1, hu2⟩
    refine ⟨y u, fun heq => hne (by simpa [perm_inv_apply] using heq.symm),
      (sameCycle_inv_iff x g₂ (y u)).mpr hu2,
      by rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₁ u).mpr hu1⟩

/-- Merging two disjoint cycles of `p` via `p * swap s t` only coarsens orbits. -/
private lemma sameCycle_mul_swap_imp {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {s t i j : α} (hst : ¬ p.SameCycle s t) (hij : p.SameCycle i j) :
    (p * swap s t).SameCycle i j := by
  by_cases hs : p.SameCycle s i
  · exact ((sameCycle_mul_swap p hst i).mpr (Or.inl hs)).symm.trans
      ((sameCycle_mul_swap p hst j).mpr (Or.inl (hs.trans hij)))
  · by_cases ht : p.SameCycle t i
    · exact ((sameCycle_mul_swap p hst i).mpr (Or.inr ht)).symm.trans
        ((sameCycle_mul_swap p hst j).mpr (Or.inr (ht.trans hij)))
    · exact (sameCycle_mul_swap_other p hs ht).mpr hij

/-- Core `y`-disjoint `z`-disjoint block insertion (`insert_block_yz_core`). -/
private lemma insert_block_yz_core {d m : ℕ}
    {x y z : Perm (Fin d)} {x₀ y₀ z₀ : Perm (Fin m)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hxyz₀ : x₀ * y₀ * z₀ = 1) (htr₀ : Transitive x₀ y₀ z₀)
    (u : Fin d) (hu : y u ≠ u)
    (a₀ : Fin m) (ha₀ : y₀ a₀ ≠ a₀) (hnx₀ : ¬ x₀.SameCycle a₀ (y₀ a₀)) :
    let u' : Fin (d + m) := finSumFinEquiv (Sum.inl u)
    let v' : Fin (d + m) := finSumFinEquiv (Sum.inl (y u))
    let a : Fin (d + m) := finSumFinEquiv (Sum.inr a₀)
    let b : Fin (d + m) := finSumFinEquiv (Sum.inr (y₀ a₀))
    let x' := swap u' a * permSum x x₀ * swap v' b
    let y' := permSum y y₀
    let z' := swap u' a * permSum z z₀ * swap u' a
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = fullCycleType y + fullCycleType y₀ ∧
    fullCycleType z' = fullCycleType z + fullCycleType z₀ ∧
    (∀ w₁ w₂ : Fin d, x'.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔
      x.SameCycle w₁ w₂) ∧
    (∀ w : Fin d, oL x' (finSumFinEquiv (Sum.inl w)) =
      oL (permSum x x₀ * swap u' a * swap v' b) (finSumFinEquiv (Sum.inl w))) ∧
    fullCycleType x' = fullCycleType (permSum x x₀ * swap u' a * swap v' b) := by
  intro u' v' a b x' y' z'
  have huv' : u' ≠ v' := fun h => hu (by
    have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this.symm)
  have hab : a ≠ b := fun h => ha₀ (by
    have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this.symm)
  have hua : u' ≠ a := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hub : u' ≠ b := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hva : v' ≠ a := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hcomm : swap v' b * swap u' a = swap u' a * swap v' b :=
    Equiv.Perm.Disjoint.commute (by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]; intro w
      by_cases h1 : w = v'
      · subst h1; right; exact swap_apply_of_ne_of_ne huv'.symm hva
      · by_cases h2 : w = b
        · subst h2; right; exact swap_apply_of_ne_of_ne hub.symm hab.symm
        · left; exact swap_apply_of_ne_of_ne h1 h2)
  have hy_conj : swap v' b * y' = y' * swap u' a := by
    apply Equiv.ext; intro w
    obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective w
    cases w with
    | inl i =>
      simp only [Perm.mul_apply, y', permSum_inl]
      by_cases hi : i = u
      · subst hi
        change swap v' b v' = permSum y y₀ (swap u' a u')
        rw [swap_apply_left, swap_apply_left]; exact (permSum_inr y y₀ a₀).symm
      · have hne_u : finSumFinEquiv (Sum.inl i) ≠ u' := fun h => hi (by
          have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this)
        have hne_a : finSumFinEquiv (Sum.inl i) ≠ a := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_v : finSumFinEquiv (Sum.inl (y i)) ≠ v' := fun h => hi (y.injective (by
          have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this))
        have hne_b : finSumFinEquiv (Sum.inl (y i)) ≠ b := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        rw [swap_apply_of_ne_of_ne hne_v hne_b, swap_apply_of_ne_of_ne hne_u hne_a, permSum_inl]
    | inr j =>
      simp only [Perm.mul_apply, y', permSum_inr]
      by_cases hj : j = a₀
      · subst hj
        change swap v' b b = permSum y y₀ (swap u' a a)
        rw [swap_apply_right, swap_apply_right]; exact (permSum_inl y y₀ u).symm
      · have hne_a : finSumFinEquiv (Sum.inr j) ≠ a := fun h => hj (by
          have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this)
        have hne_u : finSumFinEquiv (Sum.inr j) ≠ u' := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_b : finSumFinEquiv (Sum.inr (y₀ j)) ≠ b := fun h => hj (y₀.injective (by
          have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this))
        have hne_v : finSumFinEquiv (Sum.inr (y₀ j)) ≠ v' := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        rw [swap_apply_of_ne_of_ne hne_v hne_b, swap_apply_of_ne_of_ne hne_u hne_a, permSum_inr]
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = swap u' a * permSum x x₀ * (swap v' b * y') * (swap u' a * permSum z z₀ * swap u' a) := by
          dsimp only [x', z']; group
      _ = swap u' a * permSum x x₀ * (y' * swap u' a) * (swap u' a * permSum z z₀ * swap u' a) := by
          rw [hy_conj]
      _ = swap u' a * permSum x x₀ * y' * (swap u' a * swap u' a) * permSum z z₀ * swap u' a := by
          group
      _ = swap u' a * (permSum x x₀ * permSum y y₀ * permSum z z₀) * swap u' a := by
          rw [swap_mul_self, mul_one]; dsimp only [y']; group
      _ = swap u' a * permSum (x * y * z) (x₀ * y₀ * z₀) * swap u' a := by
          rw [permSum_mul, permSum_mul]
      _ = 1 := by rw [hxyz, hxyz₀, permSum_one, mul_one, swap_mul_self]
  set X0 := permSum x x₀
  set X1 := X0 * swap u' a
  set X2 := X1 * swap v' b
  have hx'_conj : x' = swap u' a * X2 * (swap u' a)⁻¹ := by
    simp only [x', X2, X1, X0, swap_inv]
    calc swap u' a * permSum x x₀ * swap v' b
        = swap u' a * permSum x x₀ * swap v' b * (swap u' a * swap u' a) := by
          rw [swap_mul_self, mul_one]
      _ = swap u' a * permSum x x₀ * (swap v' b * swap u' a) * swap u' a := by group
      _ = swap u' a * (permSum x x₀ * swap u' a * swap v' b) * swap u' a := by
          rw [hcomm]; group
  have hns_ua : ¬ X0.SameCycle u' a := permSum_not_sameCycle_lr x x₀ u a₀
  have hnb_u : ¬ X0.SameCycle u' b := permSum_not_sameCycle_lr x x₀ u (y₀ a₀)
  have hnb_a : ¬ X0.SameCycle a b := fun h => hnx₀ ((permSum_sameCycle_inr x x₀ a₀ (y₀ a₀)).mp h)
  have hns_X1_vb : ¬ X1.SameCycle v' b := by
    intro hsc
    have hsc0 := (sameCycle_mul_swap_other X0 hnb_u hnb_a (y := v')).mp hsc.symm
    exact permSum_not_sameCycle_lr x x₀ (y u) (y₀ a₀) hsc0.symm
  have hsc_X2_ua : X2.SameCycle u' a :=
    sameCycle_mul_swap_imp X1 hns_X1_vb ((sameCycle_mul_swap X0 hns_ua a).mpr (Or.inr (Perm.SameCycle.refl _ a)))
  have hsc_X2_inl : ∀ w₁ w₂ : Fin d,
      X2.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔ x.SameCycle w₁ w₂ := by
    intro w₁ w₂
    have hX1_inl : ∀ i j : Fin d,
        X1.SameCycle (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) ↔ x.SameCycle i j := by
      intro i j
      by_cases hi : X0.SameCycle u' (finSumFinEquiv (Sum.inl i))
      · have hi1 : X1.SameCycle u' (finSumFinEquiv (Sum.inl i)) :=
          (sameCycle_mul_swap X0 hns_ua _).mpr (Or.inl hi)
        constructor
        · intro h
          rcases (sameCycle_mul_swap X0 hns_ua _).mp (hi1.trans h) with hj | hja
          · exact ((permSum_sameCycle_inl x x₀ u i).mp hi).symm.trans ((permSum_sameCycle_inl x x₀ u j).mp hj)
          · exact False.elim (permSum_not_sameCycle_lr x x₀ j a₀ hja.symm)
        · intro hij
          exact hi1.symm.trans ((sameCycle_mul_swap X0 hns_ua _).mpr (Or.inl (hi.trans ((permSum_sameCycle_inl x x₀ i j).mpr hij))))
      · have hna : ¬ X0.SameCycle a (finSumFinEquiv (Sum.inl i)) :=
          fun h => permSum_not_sameCycle_lr x x₀ i a₀ h.symm
        rw [sameCycle_mul_swap_other X0 hi hna, permSum_sameCycle_inl]
    by_cases hv : X1.SameCycle v' (finSumFinEquiv (Sum.inl w₁))
    · have hv2 : X2.SameCycle v' (finSumFinEquiv (Sum.inl w₁)) :=
        (sameCycle_mul_swap X1 hns_X1_vb _).mpr (Or.inl hv)
      constructor
      · intro h
        rcases (sameCycle_mul_swap X1 hns_X1_vb _).mp (hv2.trans h) with h2 | h2b
        · exact ((hX1_inl (y u) w₁).mp hv).symm.trans ((hX1_inl (y u) w₂).mp h2)
        · exact False.elim (permSum_not_sameCycle_lr x x₀ w₂ (y₀ a₀)
            ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h2b).symm)
      · intro h12
        exact hv2.symm.trans ((sameCycle_mul_swap X1 hns_X1_vb _).mpr (Or.inl (hv.trans ((hX1_inl w₁ w₂).mpr h12))))
    · have hnb : ¬ X1.SameCycle b (finSumFinEquiv (Sum.inl w₁)) := fun h =>
        permSum_not_sameCycle_lr x x₀ w₁ (y₀ a₀) ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h).symm
      rw [sameCycle_mul_swap_other X1 hv hnb, hX1_inl]
  have hconj_iff : ∀ p q : Fin (d + m), x'.SameCycle p q ↔ X2.SameCycle (swap u' a p) (swap u' a q) := by
    intro p q; rw [hx'_conj]
    simpa only [swap_apply_self] using arc_sameCycle_conj_iff X2 (swap u' a) (swap u' a p) (swap u' a q)
  have hrew_inl : ∀ w : Fin d,
      X2.SameCycle (swap u' a (finSumFinEquiv (Sum.inl w))) (finSumFinEquiv (Sum.inl w)) := by
    intro w
    by_cases hw : w = u
    · subst hw; change X2.SameCycle (swap u' a u') u'; rw [swap_apply_left]; exact hsc_X2_ua.symm
    · have h1 : finSumFinEquiv (Sum.inl w) ≠ u' := fun h => hw (by
        have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this)
      have h2 : finSumFinEquiv (Sum.inl w) ≠ a := fun h => by
        have := finSumFinEquiv.injective h; simp at this
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hrew_inr : ∀ w : Fin m,
      X2.SameCycle (swap u' a (finSumFinEquiv (Sum.inr w))) (finSumFinEquiv (Sum.inr w)) := by
    intro w
    by_cases hw : w = a₀
    · subst hw; change X2.SameCycle (swap u' a a) a; rw [swap_apply_right]; exact hsc_X2_ua
    · have h1 : finSumFinEquiv (Sum.inr w) ≠ u' := fun h => by
        have := finSumFinEquiv.injective h; simp at this
      have h2 : finSumFinEquiv (Sum.inr w) ≠ a := fun h => hw (by
        have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this)
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsc_inl : ∀ w₁ w₂ : Fin d,
      x'.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔ x.SameCycle w₁ w₂ := by
    intro w₁ w₂; rw [hconj_iff]
    constructor
    · intro h; exact (hsc_X2_inl w₁ w₂).mp ((hrew_inl w₁).symm.trans (h.trans (hrew_inl w₂)))
    · intro h; exact (hrew_inl w₁).trans (((hsc_X2_inl w₁ w₂).mpr h).trans (hrew_inl w₂).symm)
  have hoL_inl : ∀ w : Fin d,
      oL x' (finSumFinEquiv (Sum.inl w)) = oL X2 (finSumFinEquiv (Sum.inl w)) := by
    intro w
    have h1 := arc_oL_conj X2 (swap u' a) (swap u' a (finSumFinEquiv (Sum.inl w)))
    rw [swap_apply_self, ← hx'_conj] at h1
    rw [h1]; exact oL_of_sameCycle (hrew_inl w)
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_xy hxyz']
    set H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d + m))))
    have hxH : x' ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y' ∈ H := Subgroup.subset_closure (by simp)
    have hpow_x : ∀ (p q : Fin (d + m)), x'.SameCycle p q → ∃ g ∈ H, g p = q := by
      rintro p q ⟨k, rfl⟩; exact ⟨x' ^ k, H.zpow_mem hxH k, rfl⟩
    have hreach_inl : ∀ i : Fin d, ∃ g ∈ H, g u' = finSumFinEquiv (Sum.inl i) := by
      have hsub : ∀ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))),
          ∀ i : Fin d, ∃ h ∈ H, h (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (g i)) := by
        intro g hg
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
        · intro s hs i; rcases hs with hs | hs
          · rw [hs]; exact hpow_x _ _ ((hsc_inl i (x i)).mpr ⟨1, by simp⟩)
          · rw [hs]; exact ⟨y', hyH, permSum_inl y y₀ i⟩
        · intro i; exact ⟨1, H.one_mem, rfl⟩
        · intro g₁ g₂ _ _ ih1 ih2 i
          rcases ih2 i with ⟨h2, hh2, eh2⟩
          rcases ih1 (g₂ i) with ⟨h1, hh1, eh1⟩
          exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp only [Perm.mul_apply, eh2, eh1]⟩
        · intro g₁ _ ih i
          rcases ih (g₁⁻¹ i) with ⟨h1, hh1, eh1⟩
          exact ⟨h1⁻¹, H.inv_mem hh1, by
            have e : h1 (finSumFinEquiv (Sum.inl (g₁⁻¹ i))) = finSumFinEquiv (Sum.inl i) := by
              rw [eh1, perm_apply_inv]
            calc h1⁻¹ (finSumFinEquiv (Sum.inl i))
                = h1⁻¹ (h1 (finSumFinEquiv (Sum.inl (g₁⁻¹ i)))) := by rw [e]
              _ = finSumFinEquiv (Sum.inl (g₁⁻¹ i)) := perm_inv_apply h1 _⟩
      intro i
      rw [transitive_iff_xy hxyz] at htr
      rcases htr u i with ⟨g, hg, rfl⟩
      exact hsub g hg u
    have hreach_inr : ∀ j : Fin m, ∃ g ∈ H, g a = finSumFinEquiv (Sum.inr j) := by
      have hsc_inr_imp : ∀ j₁ j₂ : Fin m, x₀.SameCycle j₁ j₂ →
          x'.SameCycle (finSumFinEquiv (Sum.inr j₁)) (finSumFinEquiv (Sum.inr j₂)) := by
        intro j₁ j₂ hj
        rw [hconj_iff]
        have h0 := (permSum_sameCycle_inr x x₀ j₁ j₂).mpr hj
        have h2 := sameCycle_mul_swap_imp X1 hns_X1_vb (sameCycle_mul_swap_imp X0 hns_ua h0)
        exact (hrew_inr j₁).trans (h2.trans (hrew_inr j₂).symm)
      have hsub : ∀ g ∈ Subgroup.closure ({x₀, y₀} : Set (Perm (Fin m))),
          ∀ j : Fin m, ∃ h ∈ H, h (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (g j)) := by
        intro g hg
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
        · intro s hs j; rcases hs with hs | hs
          · rw [hs]; exact hpow_x _ _ (hsc_inr_imp j (x₀ j) ⟨1, by simp⟩)
          · rw [hs]; exact ⟨y', hyH, permSum_inr y y₀ j⟩
        · intro j; exact ⟨1, H.one_mem, rfl⟩
        · intro g₁ g₂ _ _ ih1 ih2 j
          rcases ih2 j with ⟨h2, hh2, eh2⟩
          rcases ih1 (g₂ j) with ⟨h1, hh1, eh1⟩
          exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp only [Perm.mul_apply, eh2, eh1]⟩
        · intro g₁ _ ih j
          rcases ih (g₁⁻¹ j) with ⟨h1, hh1, eh1⟩
          exact ⟨h1⁻¹, H.inv_mem hh1, by
            have e : h1 (finSumFinEquiv (Sum.inr (g₁⁻¹ j))) = finSumFinEquiv (Sum.inr j) := by
              rw [eh1, perm_apply_inv]
            calc h1⁻¹ (finSumFinEquiv (Sum.inr j))
                = h1⁻¹ (h1 (finSumFinEquiv (Sum.inr (g₁⁻¹ j)))) := by rw [e]
              _ = finSumFinEquiv (Sum.inr (g₁⁻¹ j)) := perm_inv_apply h1 _⟩
      intro j
      rw [transitive_iff_xy hxyz₀] at htr₀
      rcases htr₀ a₀ j with ⟨g, hg, rfl⟩
      exact hsub g hg a₀
    have hua_x' : ∃ g ∈ H, g u' = a :=
      hpow_x u' a ((hconj_iff u' a).mpr (by rw [swap_apply_left, swap_apply_right]; exact hsc_X2_ua.symm))
    have hfrom_u' : ∀ w : Fin (d + m), ∃ g ∈ H, g u' = w := by
      intro w; obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective w
      cases w with
      | inl i => exact hreach_inl i
      | inr j =>
        rcases hua_x' with ⟨g1, hg1, eg1⟩
        rcases hreach_inr j with ⟨g2, hg2, eg2⟩
        exact ⟨g2 * g1, H.mul_mem hg2 hg1, by simp only [Perm.mul_apply, eg1, eg2]⟩
    intro p q
    rcases hfrom_u' p with ⟨g1, hg1, eg1⟩
    rcases hfrom_u' q with ⟨g2, hg2, eg2⟩
    exact ⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1), by
      simp only [Perm.mul_apply]; rw [← eg1, perm_inv_apply, eg2]⟩
  exact ⟨hxyz', htr', permSum_fullCycleType y y₀,
    by rw [show z' = swap u' a * permSum z z₀ * (swap u' a)⁻¹ by simp [z'],
      fullCycleType_conj, permSum_fullCycleType],
    hsc_inl, hoL_inl, by rw [hx'_conj, fullCycleType_conj]⟩

/-- Block insertion on a `(p, q)` bridge (`hpq = true`): raises `(p, q) → (p + r₁, q + r₂)`,
    adds `b₀` to `y` and `c₀` to `z`, and preserves all corners `(hpp, hqq, true)`. -/
private lemma insert_block_yz_pq {d m p q r₁ r₂ : ℕ}
    {b c b₀ c₀ : Multiset ℕ} {hpp hqq : Bool}
    (hbase : HasR2Corners d p q b c hpp hqq true)
    (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
      fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀) = r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
    HasR2Corners (d + m) (p + r₁) (q + r₂) (b + b₀) (c + c₀) hpp hqq true := by
  rcases hbase with ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3⟩
  rcases h3 rfl with ⟨u, hu, hu1, hu2⟩
  rcases hblk with ⟨x₀, y₀, z₀, a₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, ha₀, hr₁, hr₂, hnx₀⟩
  have hpq : p + q ≤ d := by
    have h := fullCycleType_sum_eq x
    rw [hfx] at h; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
  have hr : r₁ + r₂ ≤ m := by
    have h := fullCycleType_sum_eq x₀
    rw [hfx₀] at h; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
  rcases insert_block_yz_core hxyz htr hxyz₀ htr₀ u hu a₀ ha₀ hnx₀ with
    ⟨hxyz', htr', hfy', hfz', hsc_inl, hoL_inl, hfx'_eq⟩
  set u' : Fin (d + m) := finSumFinEquiv (Sum.inl u)
  set v' : Fin (d + m) := finSumFinEquiv (Sum.inl (y u))
  set a : Fin (d + m) := finSumFinEquiv (Sum.inr a₀)
  set b' : Fin (d + m) := finSumFinEquiv (Sum.inr (y₀ a₀))
  set X0 := permSum x x₀
  set X1 := X0 * swap u' a
  set X2 := X1 * swap v' b'
  have hns_ua : ¬ X0.SameCycle u' a := permSum_not_sameCycle_lr x x₀ u a₀
  have hnv_u : ¬ X0.SameCycle u' v' := fun h => hns (hu1.trans (((permSum_sameCycle_inl x x₀ u (y u)).mp h).trans hu2.symm))
  have hnv_a : ¬ X0.SameCycle a v' := fun h => permSum_not_sameCycle_lr x x₀ (y u) a₀ h.symm
  have hnb_u : ¬ X0.SameCycle u' b' := permSum_not_sameCycle_lr x x₀ u (y₀ a₀)
  have hnb_a : ¬ X0.SameCycle a b' := fun h => hnx₀ ((permSum_sameCycle_inr x x₀ a₀ (y₀ a₀)).mp h)
  have hns_X1_vb : ¬ X1.SameCycle v' b' := fun h =>
    permSum_not_sameCycle_lr x x₀ (y u) (y₀ a₀) ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h.symm).symm
  have hou : oL x u = p := (oL_of_sameCycle hu1).symm.trans hg₁
  have hov : oL x (y u) = q := (oL_of_sameCycle hu2).symm.trans hg₂
  have hX1_v : oL X1 v' = q := by rw [oL_mul_swap_other X0 hnv_u hnv_a, permSum_oL_inl, hov]
  have hX1_b : oL X1 b' = r₂ := by rw [oL_mul_swap_other X0 hnb_u hnb_a, permSum_oL_inr, hr₂]
  have hX1_u : oL X1 u' = p + r₁ := by rw [oL_mul_swap_left X0 hns_ua, permSum_oL_inl, permSum_oL_inr, hou, hr₁]
  have hX1_nuv : ¬ X1.SameCycle v' u' := fun h =>
    hnv_u ((sameCycle_mul_swap_other X0 hnv_u hnv_a).mp h).symm
  have hX1_nbu : ¬ X1.SameCycle b' u' := fun h =>
    hnb_u ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h).symm
  have hfx1 := fullCycleType_mul_swap X0 hns_ua
  rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hou, hr₁, hfx, hfx₀] at hfx1
  have hfx2 := fullCycleType_mul_swap X1 hns_X1_vb
  rw [hX1_v, hX1_b] at hfx2
  have hfx' : fullCycleType (swap u' a * permSum x x₀ * swap v' b') =
      (p + r₁) ::ₘ (q + r₂) ::ₘ Multiset.replicate (d + m - (p + r₁) - (q + r₂)) 1 := by
    rw [hfx'_eq]
    have hrep : Multiset.replicate (d - p - q) 1 + Multiset.replicate (m - r₁ - r₂) 1 =
        Multiset.replicate (d + m - (p + r₁) - (q + r₂)) 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hpq hr; omega
    have hpair1 : ({p, r₁} : Multiset ℕ) = {p} + {r₁} := rfl
    have hpair2 : ({q, r₂} : Multiset ℕ) = {q} + {r₂} := rfl
    rw [hpair1] at hfx1; rw [hpair2] at hfx2
    have hsum : fullCycleType X2 + {p} + {r₁} + {q} + {r₂} =
        ((p + r₁) ::ₘ (q + r₂) ::ₘ Multiset.replicate (d + m - (p + r₁) - (q + r₂)) 1) +
        {p} + {r₁} + {q} + {r₂} := by
      calc fullCycleType X2 + {p} + {r₁} + {q} + {r₂}
          = (fullCycleType X2 + {q} + {r₂}) + ({p} + {r₁}) := by abel
        _ = (fullCycleType X1 + {q + r₂}) + ({p} + {r₁}) := by
            rw [show fullCycleType X2 + {q} + {r₂} = fullCycleType X2 + ({q} + {r₂}) by abel, hfx2]
        _ = (fullCycleType X1 + ({p} + {r₁})) + {q + r₂} := by abel
        _ = (p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 +
            (r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1) + {p + r₁}) + {q + r₂} := by rw [hfx1]
        _ = ((p + r₁) ::ₘ (q + r₂) ::ₘ (Multiset.replicate (d - p - q) 1 +
            Multiset.replicate (m - r₁ - r₂) 1)) + {p} + {r₁} + {q} + {r₂} := by
            simp only [← Multiset.singleton_add]; abel
        _ = _ := by rw [hrep]
    exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel hsum)))
  have hoL_g1 : oL (swap u' a * permSum x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₁)) = p + r₁ := by
    rw [oL_of_sameCycle ((hsc_inl g₁ u).mpr hu1), hoL_inl u]
    rw [oL_mul_swap_other X1 hX1_nuv hX1_nbu, hX1_u]
  have hoL_g2 : oL (swap u' a * permSum x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₂)) = q + r₂ := by
    rw [oL_of_sameCycle ((hsc_inl g₂ (y u)).mpr hu2), hoL_inl (y u)]
    rw [oL_mul_swap_left X1 hns_X1_vb, hX1_v, hX1_b]
  refine ⟨_, _, _, finSumFinEquiv (Sum.inl g₁), finSumFinEquiv (Sum.inl g₂),
    hxyz', htr', hfx', by rw [hfy', hfy, hfy₀], by rw [hfz', hfz, hfz₀],
    hoL_g1, hoL_g2, fun hc => hns ((hsc_inl g₁ g₂).mp hc), ?_, ?_, ?_⟩
  · intro hp'; rcases h1 hp' with ⟨w, hw, hw1, hw2⟩
    refine ⟨finSumFinEquiv (Sum.inl w), fun heq => hw (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₁ w).mpr hw1, by rw [permSum_inl]; exact (hsc_inl g₁ (y w)).mpr hw2⟩
  · intro hq'; rcases h2 hq' with ⟨w, hw, hw1, hw2⟩
    refine ⟨finSumFinEquiv (Sum.inl w), fun heq => hw (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₂ w).mpr hw1, by rw [permSum_inl]; exact (hsc_inl g₂ (y w)).mpr hw2⟩
  · intro _
    refine ⟨u', fun heq => hu (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₁ u).mpr hu1, by rw [permSum_inl]; exact (hsc_inl g₂ (y u)).mpr hu2⟩

/-- Block insertion on a `(p, p)` corner (`hpp = true`): raises `(p, q) → (p + r₁ + r₂, q)`,
    adds `b₀` to `y` and `c₀` to `z`, and preserves all corners `(true, hqq, hpq)`. -/
private lemma insert_block_yz_pp {d m p q r₁ r₂ : ℕ}
    {b c b₀ c₀ : Multiset ℕ} {hqq hpq : Bool}
    (hbase : HasR2Corners d p q b c true hqq hpq)
    (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
      fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀) = r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
    HasR2Corners (d + m) (p + r₁ + r₂) q (b + b₀) (c + c₀) true hqq hpq := by
  rcases hbase with ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3⟩
  rcases h1 rfl with ⟨u, hu, hu1, hu2⟩
  rcases hblk with ⟨x₀, y₀, z₀, a₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, ha₀, hr₁, hr₂, hnx₀⟩
  have hpq_le : p + q ≤ d := by
    have h := fullCycleType_sum_eq x
    rw [hfx] at h; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
  have hr : r₁ + r₂ ≤ m := by
    have h := fullCycleType_sum_eq x₀
    rw [hfx₀] at h; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
  rcases insert_block_yz_core hxyz htr hxyz₀ htr₀ u hu a₀ ha₀ hnx₀ with
    ⟨hxyz', htr', hfy', hfz', hsc_inl, hoL_inl, hfx'_eq⟩
  set u' : Fin (d + m) := finSumFinEquiv (Sum.inl u)
  set v' : Fin (d + m) := finSumFinEquiv (Sum.inl (y u))
  set a : Fin (d + m) := finSumFinEquiv (Sum.inr a₀)
  set b' : Fin (d + m) := finSumFinEquiv (Sum.inr (y₀ a₀))
  set X0 := permSum x x₀
  set X1 := X0 * swap u' a
  set X2 := X1 * swap v' b'
  have hns_ua : ¬ X0.SameCycle u' a := permSum_not_sameCycle_lr x x₀ u a₀
  have hnb_u : ¬ X0.SameCycle u' b' := permSum_not_sameCycle_lr x x₀ u (y₀ a₀)
  have hnb_a : ¬ X0.SameCycle a b' := fun h => hnx₀ ((permSum_sameCycle_inr x x₀ a₀ (y₀ a₀)).mp h)
  have hns_X1_vb : ¬ X1.SameCycle v' b' := fun h =>
    permSum_not_sameCycle_lr x x₀ (y u) (y₀ a₀) ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h.symm).symm
  have hou : oL x u = p := (oL_of_sameCycle hu1).symm.trans hg₁
  have hsc_uv : X0.SameCycle u' v' := (permSum_sameCycle_inl x x₀ u (y u)).mpr (hu1.symm.trans hu2)
  have hX1_uv : X1.SameCycle u' v' := (sameCycle_mul_swap X0 hns_ua v').mpr (Or.inl hsc_uv)
  have hX1_v : oL X1 v' = p + r₁ := by
    rw [← oL_of_sameCycle hX1_uv, oL_mul_swap_left X0 hns_ua, permSum_oL_inl, permSum_oL_inr, hou, hr₁]
  have hX1_b : oL X1 b' = r₂ := by rw [oL_mul_swap_other X0 hnb_u hnb_a, permSum_oL_inr, hr₂]
  have hng2_u : ¬ X0.SameCycle u' (finSumFinEquiv (Sum.inl g₂)) := fun h =>
    hns (hu1.trans ((permSum_sameCycle_inl x x₀ u g₂).mp h))
  have hng2_a : ¬ X0.SameCycle a (finSumFinEquiv (Sum.inl g₂)) := fun h =>
    permSum_not_sameCycle_lr x x₀ g₂ a₀ h.symm
  have hX1_ng2_v : ¬ X1.SameCycle v' (finSumFinEquiv (Sum.inl g₂)) := fun h =>
    hng2_u ((sameCycle_mul_swap_other X0 hng2_u hng2_a).mp (hX1_uv.trans h).symm).symm
  have hX1_ng2_b : ¬ X1.SameCycle b' (finSumFinEquiv (Sum.inl g₂)) := fun h =>
    permSum_not_sameCycle_lr x x₀ g₂ (y₀ a₀) ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h).symm
  have hfx1 := fullCycleType_mul_swap X0 hns_ua
  rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hou, hr₁, hfx, hfx₀] at hfx1
  have hfx2 := fullCycleType_mul_swap X1 hns_X1_vb
  rw [hX1_v, hX1_b] at hfx2
  have hfx' : fullCycleType (swap u' a * permSum x x₀ * swap v' b') =
      (p + r₁ + r₂) ::ₘ q ::ₘ Multiset.replicate (d + m - (p + r₁ + r₂) - q) 1 := by
    rw [hfx'_eq]
    have hrep : Multiset.replicate (d - p - q) 1 + Multiset.replicate (m - r₁ - r₂) 1 =
        Multiset.replicate (d + m - (p + r₁ + r₂) - q) 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hpq_le hr; omega
    have hpair1 : ({p, r₁} : Multiset ℕ) = {p} + {r₁} := rfl
    have hpair2 : ({p + r₁, r₂} : Multiset ℕ) = {p + r₁} + {r₂} := rfl
    rw [hpair1] at hfx1; rw [hpair2] at hfx2
    have hsum : fullCycleType X2 + {p + r₁} + {r₂} + {p} + {r₁} =
        ((p + r₁ + r₂) ::ₘ q ::ₘ Multiset.replicate (d + m - (p + r₁ + r₂) - q) 1) +
        {p + r₁} + {r₂} + {p} + {r₁} := by
      calc fullCycleType X2 + {p + r₁} + {r₂} + {p} + {r₁}
          = (fullCycleType X2 + ({p + r₁} + {r₂})) + ({p} + {r₁}) := by abel
        _ = (fullCycleType X1 + {p + r₁ + r₂}) + ({p} + {r₁}) := by rw [hfx2]
        _ = (fullCycleType X1 + ({p} + {r₁})) + {p + r₁ + r₂} := by abel
        _ = (p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 +
            (r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1) + {p + r₁}) + {p + r₁ + r₂} := by rw [hfx1]
        _ = ((p + r₁ + r₂) ::ₘ q ::ₘ (Multiset.replicate (d - p - q) 1 +
            Multiset.replicate (m - r₁ - r₂) 1)) + {p + r₁} + {r₂} + {p} + {r₁} := by
            simp only [← Multiset.singleton_add]; abel
        _ = _ := by rw [hrep]
    exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel hsum)))
  have hoL_g1 : oL (swap u' a * permSum x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₁)) = p + r₁ + r₂ := by
    rw [oL_of_sameCycle ((hsc_inl g₁ (y u)).mpr hu2), hoL_inl (y u)]
    rw [oL_mul_swap_left X1 hns_X1_vb, hX1_v, hX1_b]
  have hoL_g2 : oL (swap u' a * permSum x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₂)) = q := by
    rw [hoL_inl g₂, oL_mul_swap_other X1 hX1_ng2_v hX1_ng2_b,
      oL_mul_swap_other X0 hng2_u hng2_a, permSum_oL_inl, hg₂]
  refine ⟨_, _, _, finSumFinEquiv (Sum.inl g₁), finSumFinEquiv (Sum.inl g₂),
    hxyz', htr', hfx', by rw [hfy', hfy, hfy₀], by rw [hfz', hfz, hfz₀],
    hoL_g1, hoL_g2, fun hc => hns ((hsc_inl g₁ g₂).mp hc), ?_, ?_, ?_⟩
  · intro _
    refine ⟨u', fun heq => hu (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₁ u).mpr hu1, by rw [permSum_inl]; exact (hsc_inl g₁ (y u)).mpr hu2⟩
  · intro hq'; rcases h2 hq' with ⟨w, hw, hw1, hw2⟩
    refine ⟨finSumFinEquiv (Sum.inl w), fun heq => hw (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₂ w).mpr hw1, by rw [permSum_inl]; exact (hsc_inl g₂ (y w)).mpr hw2⟩
  · intro hpq'; rcases h3 hpq' with ⟨w, hw, hw1, hw2⟩
    refine ⟨finSumFinEquiv (Sum.inl w), fun heq => hw (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₁ w).mpr hw1, by rw [permSum_inl]; exact (hsc_inl g₂ (y w)).mpr hw2⟩

private lemma insert_block_yz_qq {d m p q r₁ r₂ : ℕ}
    {b c b₀ c₀ : Multiset ℕ} {hpp hpq : Bool}
    (hbase : HasR2Corners d p q b c hpp true hpq)
    (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
      fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀) = r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
    HasR2Corners (d + m) p (q + r₁ + r₂) (b + b₀) (c + c₀) hpp true hpq :=
  hasR2Corners_symm (insert_block_yz_pp (hasR2Corners_symm hbase) hblk)

/-- Fast orbit/cycle-type verifier for concrete `Perm (Fin d)` given an explicit cycle partition `cs`. -/
private lemma fullCycleType_of_cycles {d : ℕ} (p : Perm (Fin d)) (cs : List (List (Fin d)))
    (hstep : ∀ c ∈ cs, c ≠ [] ∧ ∀ i : Fin c.length,
      p (c.get i) = c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)
    (hnodup : cs.flatten.Nodup) (hlen : cs.flatten.length = d) :
    fullCycleType p = (cs.map List.length : Multiset ℕ) ∧
    (∀ c ∈ cs, ∀ a ∈ c, oL p a = c.length) ∧
    (∀ c ∈ cs, ∀ a b : Fin d, a ∈ c → b ∈ c → p.SameCycle a b) ∧
    (∀ c₁ c₂ : List (Fin d), c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
      ∀ a b : Fin d, a ∈ c₁ → b ∈ c₂ → ¬ p.SameCycle a b) := by
  have hmem_flat : ∀ a : Fin d, a ∈ cs.flatten := by
    intro a
    have hcard : cs.flatten.toFinset.card = d := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have huniv : cs.flatten.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ a)
  have hc_nodup : ∀ c ∈ cs, c.Nodup := fun c hc =>
    (List.nodup_flatten.mp hnodup).1 c hc
  have hpow : ∀ c ∈ cs, ∀ (i : Fin c.length) (k : ℕ),
      (p ^ k) (c.get i) = c.get ⟨(i.val + k) % c.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := by
    intro c hc i k
    have hpos : 0 < c.length := Nat.pos_of_ne_zero fun h0 => (hstep c hc).1 (List.eq_nil_of_length_eq_zero h0)
    induction k with
    | zero =>
      simp only [pow_zero, Perm.coe_one, id_eq, Nat.add_zero]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, (hstep c hc).2]
      congr 1; exact Fin.ext (by
        dsimp only
        rw [Nat.add_mod ((i.val + k) % c.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
  have hsc_in : ∀ c ∈ cs, ∀ a b : Fin d, a ∈ c → b ∈ c → p.SameCycle a b := by
    intro c hc a b ha hb
    rcases List.mem_iff_get.mp ha with ⟨ia, rfl⟩
    rcases List.mem_iff_get.mp hb with ⟨ib, rfl⟩
    refine ⟨((ib.val + c.length - ia.val) : ℕ), ?_⟩
    rw [zpow_natCast, hpow c hc ia]
    congr 1; apply Fin.ext; dsimp only
    have h1 : ia.val + (ib.val + c.length - ia.val) = ib.val + c.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
  have horb : ∀ c ∈ cs, ∀ a ∈ c, orbSet p a = c.toFinset := by
    intro c hc a ha
    have hpos : 0 < c.length := Nat.pos_of_ne_zero fun h0 => (hstep c hc).1 (List.eq_nil_of_length_eq_zero h0)
    refine Finset.ext fun b => ?_
    simp only [mem_orbSet, List.mem_toFinset]
    constructor
    · intro hsc
      rcases hsc.exists_nat_pow_eq with ⟨k, rfl⟩
      rcases List.mem_iff_get.mp ha with ⟨ia, rfl⟩
      rw [hpow c hc ia k]; exact List.get_mem _ _
    · intro hb; exact hsc_in c hc a b ha hb
  have hoL_c : ∀ c ∈ cs, ∀ a ∈ c, oL p a = c.length := by
    intro c hc a ha
    rw [oL, horb c hc a ha, List.toFinset_card_of_nodup (hc_nodup c hc)]
  have hdisj : ∀ c₁ c₂ : List (Fin d), c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
      ∀ a b : Fin d, a ∈ c₁ → b ∈ c₂ → ¬ p.SameCycle a b := by
    intro c₁ c₂ hc1 hc2 hne a b ha hb hsc
    have hb1 : b ∈ c₁ := List.mem_toFinset.mp (horb c₁ hc1 a ha ▸ mem_orbSet.mpr hsc)
    have hpw := (List.nodup_flatten.mp hnodup).2
    have hdisj12 : List.Disjoint c₁ c₂ := by
      rcases List.mem_iff_get.mp hc1 with ⟨i1, rfl⟩
      rcases List.mem_iff_get.mp hc2 with ⟨i2, rfl⟩
      have hi : i1 ≠ i2 := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · exact List.pairwise_iff_get.mp hpw i1 i2 hlt
      · exact (List.pairwise_iff_get.mp hpw i2 i1 hgt).symm
    exact hdisj12 hb1 hb
  have hfc : fullCycleType p = (cs.map List.length : Multiset ℕ) := by
    rw [arc_fullCycleType_eq_image]
    have hnd_cs : cs.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i1 i2 heq
      by_contra hne
      have hc1 : cs.get i1 ∈ cs := List.get_mem _ _
      rcases List.exists_mem_of_ne_nil _ (hstep _ hc1).1 with ⟨a, ha⟩
      have hpw := (List.nodup_flatten.mp hnodup).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (List.pairwise_iff_get.mp hpw i1 i2 hlt) ha (heq ▸ ha)
      · exact (List.pairwise_iff_get.mp hpw i2 i1 hgt) (heq ▸ ha) ha
    have hnd_fs : (cs.map List.toFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_cs]
      intro c1 hc1 c2 hc2 heq
      by_contra hne
      rcases List.exists_mem_of_ne_nil _ (hstep c1 hc1).1 with ⟨a, ha⟩
      have ha2 : a ∈ c2 := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr ha)
      exact hdisj c1 c2 hc1 hc2 hne a a ha ha2 (Perm.SameCycle.refl p a)
    have himg : Finset.univ.image (orbSet p) = (cs.map List.toFinset).toFinset := by
      refine Finset.ext fun S => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨a, rfl⟩
        rcases List.mem_flatten.mp (hmem_flat a) with ⟨c, hc, ha⟩
        exact ⟨c, hc, (horb c hc a ha).symm⟩
      · rintro ⟨c, hc, rfl⟩
        rcases List.exists_mem_of_ne_nil _ (hstep c hc).1 with ⟨a, ha⟩
        exact ⟨a, horb c hc a ha⟩
    rw [himg, List.toFinset_val, List.dedup_eq_self.mpr hnd_fs,
      Multiset.map_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact List.toFinset_card_of_nodup (hc_nodup c hc)
  exact ⟨hfc, hoL_c, hsc_in, hdisj⟩

/-- Involution `zf` used in `block_M2m` on `Fin (2 * m)`. -/
private def block_M2m_zf (m a : ℕ) (ha1 : 1 ≤ a) (ham : a ≤ m) (i : Fin (2 * m)) : Fin (2 * m) :=
  if _ : i.val < 2 * a - 2 then
    if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  else if _ : i.val = 2 * a - 2 then ⟨2 * m - 1, by omega⟩
  else if _ : i.val = 2 * m - 1 then ⟨2 * a - 2, by omega⟩
  else
    if i.val % 2 = 1 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

private lemma block_M2m_zf_inv {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (i : Fin (2 * m)) :
    block_M2m_zf m a ha1 ham (block_M2m_zf m a ha1 ham i) = i := by
  have hi := i.isLt
  apply Fin.ext
  by_cases h1 : i.val < 2 * a - 2
  · by_cases hp : i.val % 2 = 0
    · have hstep : block_M2m_zf m a ha1 ham i = ⟨i.val + 1, by omega⟩ := by
        simp only [block_M2m_zf, dif_pos h1, if_pos hp]
      rw [hstep]; simp only [block_M2m_zf, dif_pos (show i.val + 1 < 2 * a - 2 by omega),
        if_neg (show (i.val + 1) % 2 ≠ 0 by omega)]; omega
    · have hstep : block_M2m_zf m a ha1 ham i = ⟨i.val - 1, by omega⟩ := by
        simp only [block_M2m_zf, dif_pos h1, if_neg hp]
      rw [hstep]; simp only [block_M2m_zf, dif_pos (show i.val - 1 < 2 * a - 2 by omega),
        if_pos (show (i.val - 1) % 2 = 0 by omega)]; omega
  · by_cases h2 : i.val = 2 * a - 2
    · have hstep : block_M2m_zf m a ha1 ham i = ⟨2 * m - 1, by omega⟩ := by
        simp only [block_M2m_zf, dif_neg h1, dif_pos h2]
      rw [hstep]; dsimp only [block_M2m_zf]
      rw [dif_neg (show ¬ 2 * m - 1 < 2 * a - 2 by omega),
        dif_neg (show 2 * m - 1 ≠ 2 * a - 2 by omega), dif_pos rfl]
      dsimp only; omega
    · by_cases h3 : i.val = 2 * m - 1
      · have hstep : block_M2m_zf m a ha1 ham i = ⟨2 * a - 2, by omega⟩ := by
          simp only [block_M2m_zf, dif_neg h1, dif_neg h2, dif_pos h3]
        rw [hstep]; dsimp only [block_M2m_zf]
        rw [dif_neg (show ¬ 2 * a - 2 < 2 * a - 2 by omega), dif_pos rfl]
        dsimp only; omega
      · by_cases hp : i.val % 2 = 1
        · have hstep : block_M2m_zf m a ha1 ham i = ⟨i.val + 1, by omega⟩ := by
            simp only [block_M2m_zf, dif_neg h1, dif_neg h2, dif_neg h3, if_pos hp]
          rw [hstep]; simp only [block_M2m_zf, dif_neg (show ¬ i.val + 1 < 2 * a - 2 by omega),
            dif_neg (show i.val + 1 ≠ 2 * a - 2 by omega),
            dif_neg (show i.val + 1 ≠ 2 * m - 1 by omega),
            if_neg (show (i.val + 1) % 2 ≠ 1 by omega)]; omega
        · have hstep : block_M2m_zf m a ha1 ham i = ⟨i.val - 1, by omega⟩ := by
            simp only [block_M2m_zf, dif_neg h1, dif_neg h2, dif_neg h3, if_neg hp]
          rw [hstep]; simp only [block_M2m_zf, dif_neg (show ¬ i.val - 1 < 2 * a - 2 by omega),
            dif_neg (show i.val - 1 ≠ 2 * a - 2 by omega),
            dif_neg (show i.val - 1 ≠ 2 * m - 1 by omega),
            if_pos (show (i.val - 1) % 2 = 1 by omega)]; omega

private lemma block_M2m_x0_step {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (x₀ : Perm (Fin (2 * m)))
    (hx0 : ∀ i : Fin (2 * m), x₀ i = block_M2m_zf m a ha1 ham ⟨(i.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    let n := 2 * m
    let b := m + 1 - a
    let cA : List (Fin n) := (List.range a).map (fun k => ⟨2 * (a - 1 - k), by clear * - ha1 ham k; omega⟩)
    let cB : List (Fin n) := ⟨2 * a - 1, by clear * - ha1 ham; omega⟩ ::
      (List.range (b - 1)).map (fun k => ⟨n - 1 - 2 * k, by clear * - ha1 ham k; omega⟩)
    let cF1 : List (List (Fin n)) := (List.finRange (a - 1)).map (fun k => [⟨2 * k.val + 1, by have := k.isLt; clear * - ha1 ham this; omega⟩])
    let cF2 : List (List (Fin n)) := (List.finRange (b - 1)).map (fun k => [⟨2 * a + 2 * k.val, by have := k.isLt; clear * - ha1 ham this; omega⟩])
    let cs : List (List (Fin n)) := cA :: cB :: (cF1 ++ cF2)
    ∀ c ∈ cs, c ≠ [] ∧ ∀ i : Fin c.length,
      x₀ (c.get i) = c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := by
  intro n b cA cB cF1 cF2 cs c hc
  simp only [cs, cF1, cF2, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hc
  rcases hc with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨by simp [cA]; omega, fun i => ?_⟩
    apply Fin.ext
    have hlenA : cA.length = a := by simp [cA]
    rcases i with ⟨iv, hiv⟩
    have hi : iv < a := hlenA ▸ hiv
    simp only [List.get_eq_getElem]
    rw [hx0]
    by_cases hlast : iv + 1 = a
    · have hmod : (iv + 1) % cA.length = 0 := by rw [hlenA, hlast, Nat.mod_self]
      have harg : (⟨((cA[iv]'hiv).val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨2 * m - 1, by clear * - ha1 ham; omega⟩ := by
        apply Fin.ext; simp only [cA, List.getElem_map, List.getElem_range]
        rw [show 2 * (a - 1 - iv) = 0 by clear * - hi hlast; omega, zero_add,
          Nat.mod_eq_of_lt (by clear * - ha1 ham; omega)]
      rw [harg]; simp only [hmod, cA, List.getElem_map, List.getElem_range, block_M2m_zf]
      split_ifs <;> (dsimp only; omega)
    · have hmod : (iv + 1) % cA.length = iv + 1 := Nat.mod_eq_of_lt (by clear * - hlenA hi hlast; omega)
      have harg : (⟨((cA[iv]'hiv).val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨2 * (a - 1 - iv) - 1, by clear * - ha1 ham hi hlast; omega⟩ := by
        apply Fin.ext; simp only [cA, List.getElem_map, List.getElem_range]
        rw [show 2 * (a - 1 - iv) + 2 * m - 1 = (2 * (a - 1 - iv) - 1) + 2 * m by clear * - ha1 ham hi hlast; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - ha1 ham hi hlast; omega)]
      rw [harg]; simp only [hmod, cA, List.getElem_map, List.getElem_range, block_M2m_zf]
      split_ifs <;> (dsimp only; omega)
  · refine ⟨List.cons_ne_nil _ _, fun i => ?_⟩
    apply Fin.ext
    have hlenB : cB.length = b := by simp [cB]; clear * - ha1 ham; omega
    rcases i with ⟨iv, hiv⟩
    have hi : iv < b := hlenB ▸ hiv
    simp only [List.get_eq_getElem]
    cases iv with
    | zero =>
      rw [hx0]
      have harg : (⟨((cB[0]'hiv).val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨2 * a - 2, by clear * - ha1 ham; omega⟩ := by
        apply Fin.ext; simp only [cB, List.getElem_cons_zero]
        rw [show 2 * a - 1 + 2 * m - 1 = (2 * a - 2) + 2 * m by clear * - ha1 ham; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - ha1 ham; omega)]
      rw [harg]
      by_cases hb1 : b = 1
      · have hmod : (0 + 1) % cB.length = 0 := by rw [hlenB, hb1]
        simp only [hmod, cB, List.getElem_cons_zero, block_M2m_zf]
        split_ifs <;> (dsimp only; omega)
      · have hmod : (0 + 1) % cB.length = 1 := Nat.mod_eq_of_lt (by clear * - hlenB ha1 ham hb1; omega)
        simp only [hmod, cB, List.getElem_cons_succ, List.getElem_map, List.getElem_range, block_M2m_zf]
        split_ifs <;> (dsimp only; omega)
    | succ j =>
      rw [hx0]
      have harg : (⟨((cB[j + 1]'hiv).val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨2 * m - 2 - 2 * j, by clear * - ha1 ham hi; omega⟩ := by
        apply Fin.ext; simp only [cB, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        rw [show n - 1 - 2 * j + 2 * m - 1 = (2 * m - 2 - 2 * j) + 2 * m by clear * - ha1 ham hi; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - ha1 ham hi; omega)]
      rw [harg]
      by_cases hlast : j + 2 = b
      · have hmod : (j + 1 + 1) % cB.length = 0 := by rw [hlenB, hlast, Nat.mod_self]
        simp only [hmod, cB, List.getElem_cons_zero, block_M2m_zf]
        split_ifs <;> (dsimp only; omega)
      · have hmod : (j + 1 + 1) % cB.length = j + 2 := Nat.mod_eq_of_lt (by clear * - hlenB hi hlast; omega)
        simp only [hmod, cB, List.getElem_cons_succ, List.getElem_map, List.getElem_range, block_M2m_zf]
        split_ifs <;> (dsimp only; omega)
  · refine ⟨List.cons_ne_nil _ _, fun i => ?_⟩
    have hk := k.isLt
    have hi0 : i.val = 0 := by have h : i.val < 1 := i.isLt; omega
    apply Fin.ext; simp only [List.get_eq_getElem, hi0, List.length_singleton, Nat.mod_one, List.getElem_cons_zero]
    rw [hx0]
    have harg : (⟨(2 * k.val + 1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨2 * k.val, by clear * - ha1 ham hk; omega⟩ := by
      apply Fin.ext; dsimp only
      rw [show 2 * k.val + 1 + 2 * m - 1 = (2 * k.val) + 2 * m by clear * - ha1 ham hk; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - ha1 ham hk; omega)]
    rw [harg]; dsimp only [block_M2m_zf]; split_ifs <;> (dsimp only; try omega)
  · refine ⟨List.cons_ne_nil _ _, fun i => ?_⟩
    have hk := k.isLt
    have hi0 : i.val = 0 := by have h : i.val < 1 := i.isLt; omega
    apply Fin.ext; simp only [List.get_eq_getElem, hi0, List.length_singleton, Nat.mod_one, List.getElem_cons_zero]
    rw [hx0]
    have harg : (⟨(2 * a + 2 * k.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨2 * a + 2 * k.val - 1, by clear * - ha1 ham hk; omega⟩ := by
      apply Fin.ext; dsimp only
      rw [show 2 * a + 2 * k.val + 2 * m - 1 = (2 * a + 2 * k.val - 1) + 2 * m by clear * - ha1 ham hk; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - ha1 ham hk; omega)]
    rw [harg]; dsimp only [block_M2m_zf]; split_ifs <;> (dsimp only; try omega)

private lemma block_M2m_x0_spec {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (x₀ : Perm (Fin (2 * m)))
    (hx0 : ∀ i : Fin (2 * m), x₀ i = block_M2m_zf m a ha1 ham ⟨(i.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    fullCycleType x₀ = a ::ₘ (m + 1 - a) ::ₘ Multiset.replicate (m - 1) 1 ∧
    oL x₀ ⟨2 * a - 2, by omega⟩ = a ∧
    oL x₀ ⟨2 * a - 1, by omega⟩ = m + 1 - a ∧
    ¬ x₀.SameCycle ⟨2 * a - 2, by omega⟩ ⟨2 * a - 1, by omega⟩ := by
  let n := 2 * m
  let b := m + 1 - a
  let cA : List (Fin n) := (List.range a).map (fun k => ⟨2 * (a - 1 - k), by clear * - ha1 ham k; omega⟩)
  let cB : List (Fin n) := ⟨2 * a - 1, by clear * - ha1 ham; omega⟩ ::
    (List.range (b - 1)).map (fun k => ⟨n - 1 - 2 * k, by clear * - ha1 ham k; omega⟩)
  let cF1 : List (List (Fin n)) := (List.finRange (a - 1)).map (fun k => [⟨2 * k.val + 1, by have := k.isLt; clear * - ha1 ham this; omega⟩])
  let cF2 : List (List (Fin n)) := (List.finRange (b - 1)).map (fun k => [⟨2 * a + 2 * k.val, by have := k.isLt; clear * - ha1 ham this; omega⟩])
  let cs : List (List (Fin n)) := cA :: cB :: (cF1 ++ cF2)
  have hstep := block_M2m_x0_step ha1 ham x₀ hx0
  have hflat_len : cs.flatten.length = n := by
    have hA : cA.length = a := by simp [cA]
    have hB : cB.length = b := by simp [cB]; clear * - ha1 ham; omega
    have h1 : (cF1.map List.length).sum = a - 1 := by simp [cF1, List.map_map, Function.comp_def]
    have h2 : (cF2.map List.length).sum = b - 1 := by simp [cF2, List.map_map, Function.comp_def]
    simp only [cs, List.flatten_cons, List.flatten_append, List.length_append, List.length_flatten]
    clear * - ha1 ham hA hB h1 h2; omega
  have hflat_mem : ∀ v : Fin n, v ∈ cs.flatten := by
    intro v
    have hv := v.isLt
    simp only [cs, List.flatten_cons, List.flatten_append, List.mem_append, List.mem_flatten,
      cA, cB, cF1, cF2, List.mem_cons, List.mem_map, List.mem_range, List.mem_finRange, true_and]
    by_cases h1 : v.val < 2 * a - 1
    · by_cases hev : v.val % 2 = 0
      · left; exact ⟨a - 1 - v.val / 2, by clear * - ha1 ham h1 hev; omega, Fin.ext (by dsimp only; clear * - ha1 ham h1 hev; omega)⟩
      · right; right; left
        exact ⟨[v], ⟨⟨v.val / 2, by clear * - ha1 ham h1 hev; omega⟩,
          by congr 1; exact Fin.ext (by dsimp only; clear * - h1 hev; omega)⟩,
          List.mem_singleton_self v⟩
    · by_cases h2 : v.val = 2 * a - 1
      · right; left; left; exact Fin.ext h2
      · by_cases hod : v.val % 2 = 1
        · right; left; right
          exact ⟨(n - 1 - v.val) / 2, by clear * - ha1 ham h1 h2 hod hv; omega,
            Fin.ext (by dsimp only; clear * - ha1 ham h1 h2 hod hv; omega)⟩
        · right; right; right
          exact ⟨[v], ⟨⟨(v.val - 2 * a) / 2, by clear * - ha1 ham h1 h2 hod hv; omega⟩,
            by congr 1; exact Fin.ext (by dsimp only; clear * - ha1 ham h1 h2 hod hv; omega)⟩, List.mem_singleton_self v⟩
  have hnodup : cs.flatten.Nodup := by
    have huniv : cs.flatten.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hflat_mem v)
    have hcard_dedup : cs.flatten.dedup.length = cs.flatten.toFinset.card := by
      rw [← Multiset.coe_card, ← List.toFinset_val]; rfl
    have hlen_dedup : cs.flatten.dedup.length = cs.flatten.length := by
      rw [hcard_dedup, huniv, Finset.card_univ, Fintype.card_fin, hflat_len]
    exact List.dedup_eq_self.mp ((List.dedup_sublist cs.flatten).eq_of_length hlen_dedup)
  rcases fullCycleType_of_cycles x₀ cs hstep hnodup hflat_len with ⟨hfc, hoL_c, _, hdisj⟩
  have hfx₀ : fullCycleType x₀ = a ::ₘ b ::ₘ Multiset.replicate (m - 1) 1 := by
    rw [hfc]
    have hmap : cs.map List.length = a :: b :: List.replicate (m - 1) 1 := by
      have hA : cA.length = a := by simp [cA]
      have hB : cB.length = b := by simp [cB]; clear * - ha1 ham; omega
      have hf1 : cF1.map List.length = List.replicate (a - 1) 1 := by
        apply List.eq_replicate_iff.mpr; refine ⟨by simp [cF1], fun x hx => ?_⟩
        simp only [cF1, List.mem_map] at hx; rcases hx with ⟨_, ⟨_, _, rfl⟩, rfl⟩; rfl
      have hf2 : cF2.map List.length = List.replicate (b - 1) 1 := by
        apply List.eq_replicate_iff.mpr; refine ⟨by simp [cF2], fun x hx => ?_⟩
        simp only [cF2, List.mem_map] at hx; rcases hx with ⟨_, ⟨_, _, rfl⟩, rfl⟩; rfl
      simp only [cs, List.map_cons, List.map_append, hA, hB, hf1, hf2, ← List.replicate_add]
      rw [show a - 1 + (b - 1) = m - 1 by clear * - ha1 ham; omega]
    rw [hmap]; rfl
  let a₀ : Fin n := ⟨2 * a - 2, by clear * - ha1 ham; omega⟩
  let b₀ : Fin n := ⟨2 * a - 1, by clear * - ha1 ham; omega⟩
  have ha₀_mem : a₀ ∈ cA := by
    simp only [cA, List.mem_map, List.mem_range]; exact ⟨0, by clear * - ha1; omega, Fin.ext (by dsimp only [a₀]; clear * - ha1; omega)⟩
  have hb₀_mem : b₀ ∈ cB := List.mem_cons_self
  have hcAB_ne : cA ≠ cB := fun heq => by
    have hmem : b₀ ∈ cA := heq ▸ hb₀_mem
    simp only [cA, b₀, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨k, _, hk⟩; have := congrArg Fin.val hk; dsimp at this; clear * - this ha1; omega
  exact ⟨hfx₀,
    (hoL_c cA (by simp [cs]) a₀ ha₀_mem).trans (by simp [cA]),
    (hoL_c cB (by simp [cs]) b₀ hb₀_mem).trans (by simp [cB]; clear * - ha1 ham; omega),
    hdisj cA cB (by simp [cs]) (by simp [cs]) hcAB_ne a₀ b₀ ha₀_mem hb₀_mem⟩

/-- Genus-0 block `M_{2m}(a, b) = ((a, b, 1^(m-1)), (2m), (2^m))` for `1 ≤ a ≤ m`, `b = m + 1 - a`. -/
private lemma block_M2m {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) :
    ∃ (x₀ y₀ z₀ : Perm (Fin (2 * m))) (a₀ : Fin (2 * m)),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = a ::ₘ (m + 1 - a) ::ₘ Multiset.replicate (2 * m - a - (m + 1 - a)) 1 ∧
      fullCycleType y₀ = {2 * m} ∧ fullCycleType z₀ = Multiset.replicate m 2 ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = a ∧ oL x₀ (y₀ a₀) = m + 1 - a ∧ ¬ x₀.SameCycle a₀ (y₀ a₀) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let n := 2 * m
  let y₀ : Perm (Fin n) :=
    ⟨fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩,
     fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩,
     fun i => Fin.ext (by
       dsimp only
       by_cases hi : i.val + 1 < n
       · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + n - 1 = i.val + n by omega,
           Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
       · have h1 : i.val + 1 = n := by omega
         rw [h1, Nat.mod_self, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega),
     fun i => Fin.ext (by
       dsimp only
       by_cases hi : i.val = 0
       · rw [hi, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (show n - 1 < n by omega),
           show n - 1 + 1 = n by omega, Nat.mod_self]
       · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
           Nat.mod_eq_of_lt (show i.val - 1 < n by omega), show i.val - 1 + 1 = i.val by omega,
           Nat.mod_eq_of_lt i.isLt])⟩
  let z₀ : Perm (Fin n) := ⟨block_M2m_zf m a ha1 ham, block_M2m_zf m a ha1 ham,
    block_M2m_zf_inv ha1 ham, block_M2m_zf_inv ha1 ham⟩
  let x₀ : Perm (Fin n) := z₀ * y₀⁻¹
  have hxyz₀ : x₀ * y₀ * z₀ = 1 := by
    have hzsq : z₀ * z₀ = 1 := by apply Equiv.ext; intro i; exact block_M2m_zf_inv ha1 ham i
    calc x₀ * y₀ * z₀ = z₀ * (y₀⁻¹ * y₀) * z₀ := by dsimp only [x₀]; group
      _ = z₀ * z₀ := by simp
      _ = 1 := hzsq
  have hy_pow : ∀ k : ℕ, (y₀ ^ k) 0 = ⟨k % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k; induction k with
    | zero => exact Fin.ext (by simp)
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih]; exact Fin.ext (by simp [y₀, Nat.add_mod])
  have htr₀ : Transitive x₀ y₀ z₀ := by
    rw [transitive_iff_xy hxyz₀]
    intro i j
    have h0 : ∀ v : Fin n, ∃ k : ℕ, (y₀ ^ k) 0 = v := fun v =>
      ⟨v.val, by rw [hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
    rcases h0 i with ⟨k1, hk1⟩; rcases h0 j with ⟨k2, hk2⟩
    refine ⟨y₀ ^ (k2 : ℤ) * (y₀ ^ (k1 : ℤ))⁻¹,
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.inv_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)), ?_⟩
    simp only [Perm.mul_apply, zpow_natCast]; rw [← hk1, perm_inv_apply, hk2]
  have hfy₀ : fullCycleType y₀ = {n} := by
    have hy_orb : orbSet y₀ 0 = Finset.univ := by
      refine Finset.ext fun v => ?_
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact ⟨(v.val : ℤ), by rw [zpow_natCast, hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
    rw [arc_fullCycleType_eq_image]
    have himg : Finset.univ.image (orbSet y₀) = {Finset.univ} := by
      refine Finset.ext fun S => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        rw [← orbSet_eq_of_sameCycle (mem_orbSet.mp (hy_orb ▸ Finset.mem_univ w)), hy_orb]
      · rintro rfl; exact ⟨0, hy_orb⟩
    rw [himg]; simp [Fintype.card_fin]
  have hfz₀ : fullCycleType z₀ = Multiset.replicate m 2 := by
    have hz_ne : ∀ i : Fin n, z₀ i ≠ i := fun i heq => by
      have hi := i.isLt
      have hv := congrArg Fin.val heq; dsimp only [z₀, Equiv.coe_fn_mk, block_M2m_zf] at hv
      split_ifs at hv <;> (dsimp only at hv; omega)
    have hz_oL : ∀ i : Fin n, oL z₀ i = 2 := fun i => by
      have horb : orbSet z₀ i = {i, z₀ i} := arc_orbSet_two_cycle rfl (block_M2m_zf_inv ha1 ham i)
      rw [oL, horb, Finset.card_pair (hz_ne i).symm]
    ext k
    by_cases hk2 : k = 2
    · subst hk2
      have hmul := mul_count_fullCycleType z₀ 2
      have hflt : (Finset.univ.filter (fun u : Fin n => oL z₀ u = 2)).card = n := by
        rw [Finset.filter_true_of_mem (fun u _ => hz_oL u), Finset.card_univ, Fintype.card_fin]
      rw [hflt] at hmul; rw [Multiset.count_replicate_self]; omega
    · rw [Multiset.count_eq_zero.mpr (by
        intro hm'; rcases exists_mem_oL_of_mem_fullCycleType hm' with ⟨u, hu⟩
        exact hk2 (hu.symm.trans (hz_oL u))),
        Multiset.count_replicate, if_neg (Ne.symm hk2)]
  rcases block_M2m_x0_spec ha1 ham x₀ (fun _ => rfl) with ⟨hfx₀, hoL_a, hoL_b, hns⟩
  have hfx₀' : fullCycleType x₀ = a ::ₘ (m + 1 - a) ::ₘ Multiset.replicate (2 * m - a - (m + 1 - a)) 1 := by
    rw [show 2 * m - a - (m + 1 - a) = m - 1 by omega]; exact hfx₀
  let a₀ : Fin n := ⟨2 * a - 2, by omega⟩
  have hya₀ : y₀ a₀ = ⟨2 * a - 1, by omega⟩ := Fin.ext (by
    simp only [y₀, a₀, Equiv.coe_fn_mk]
    rw [show 2 * a - 2 + 1 = 2 * a - 1 by omega, Nat.mod_eq_of_lt (by omega)])
  exact ⟨x₀, y₀, z₀, a₀, hxyz₀, htr₀, hfx₀', hfy₀, hfz₀,
    fun heq => by have := congrArg Fin.val (hya₀.symm.trans heq); dsimp [a₀] at this; omega,
    hoL_a, by rw [hya₀]; exact hoL_b, by rw [hya₀]; exact hns⟩

/-- Tracked seed constellation with `n` pairwise-disjoint `y`-cycles touching `P` (and optionally `Q`)
    for uniform `lift_opWA` iteration across all 5 `s = 0` seed families. -/
private def HasR2Seed (n d p q : ℕ) (ws : Fin n → ℕ) (br c : Multiset ℕ)
    (hpp hqq hpq withQ : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g₁ g₂ : Fin d) (uP uQ : Fin n → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = (List.ofFn ws : Multiset ℕ) + br ∧
    fullCycleType z = c ∧
    oL x g₁ = p ∧ oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
    (hpp = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₁ (y u)) ∧
    (hqq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₂ u ∧ x.SameCycle g₂ (y u)) ∧
    (hpq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₂ (y u)) ∧
    (∀ i : Fin n, oL y (uP i) = ws i ∧ x.SameCycle g₁ (y (uP i))) ∧
    (∀ i j : Fin n, i ≠ j → ¬ y.SameCycle (uP i) (uP j)) ∧
    (withQ = true → ∀ i : Fin n, y.SameCycle (uP i) (uQ i) ∧ x.SameCycle g₂ (y (uQ i)))

private lemma r2_seed_to_corners {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq withQ : Bool} (h : HasR2Seed n d p q ws br c hpp hqq hpq withQ) :
    HasR2Corners d p q ((List.ofFn ws : Multiset ℕ) + br) c hpp hqq hpq := by
  rcases h with ⟨x, y, z, g₁, g₂, _, _, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3, _⟩
  exact ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3⟩

/-- Single `lift_opWA` step on tracked cycle `i₀` along `P`: raises `d += 2, p += 1, ws i₀ += 2, c ↦ 2 ::ₘ c`,
    preserving all corners `(hpp, hqq, hpq)` and all tracked `uP`/`uQ` darts. -/
private lemma r2_seed_opWA_P {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq withQ : Bool} (hpq_le : p + q ≤ d) (i₀ : Fin n)
    (h : HasR2Seed n d p q ws br c hpp hqq hpq withQ) :
    HasR2Seed n (d + 2) (p + 1) q (Function.update ws i₀ (ws i₀ + 2)) br (2 ::ₘ c)
      hpp hqq hpq withQ := by
  rcases h with ⟨x, y, z, g₁, g₂, uP, uQ, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns,
    h1, h2, h3, huP, hdisj, huQ⟩
  set u := uP i₀
  have hu_y : oL y u = ws i₀ := (huP i₀).1
  have hu_x : x.SameCycle g₁ (y u) := (huP i₀).2
  have hxu_oL : oL x (y u) = p := (oL_of_sameCycle hu_x).symm.trans hg₁
  have hW := lift_opW hxyz htr u
  set t1 := swap u.succ (0 : Fin (d + 1))
  set ty1 := swap (y u).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, hy1_other, hy1_same, hz1_all⟩
  have hA := lift_opA hxyz1 htr1 (0 : Fin (d + 1))
  set t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  set x2 := t2 * ext0 x1 * t2
  set y2 := t2 * ext0 y1
  set z2 := ext0 z1 * t2
  rcases hA with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_other, hy2_same, hz2_other, hz2_same⟩
  have hfx1_eq : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hxu_oL, hfx] at hfx1
    exact add_right_cancel (b := {p}) (by rw [hfx1]; simp only [← Multiset.singleton_add]; abel)
  have hfx2_eq : fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d + 2 - (p + 1) - q) 1 := by
    rw [hfx2, hfx1_eq, show d + 2 - (p + 1) - q = (d - p - q) + 1 by omega,
      Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; abel
  have hupd_ms : (List.ofFn (Function.update ws i₀ (ws i₀ + 2)) : Multiset ℕ) + {ws i₀} =
      (List.ofFn ws : Multiset ℕ) + {ws i₀ + 2} := by
    have hsum : ∀ (f : Fin n → ℕ), (List.ofFn f : Multiset ℕ) = Finset.univ.val.map f := fun f => by
      have h1 : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := by
        simp [Fin.univ_def]
      rw [h1, Multiset.map_coe]
      congr 1
      exact (List.ext_getElem (by simp) (fun i _ _ => by simp)).symm
    rw [hsum, hsum]
    have hsplit : Finset.univ.val = i₀ ::ₘ (Finset.univ.erase i₀).val := by
      have := Finset.insert_erase (Finset.mem_univ i₀)
      conv_lhs => rw [← this]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase i₀ Finset.univ)
    rw [hsplit, Multiset.map_cons, Multiset.map_cons, Function.update_self]
    have hrest : (Finset.univ.erase i₀).val.map (Function.update ws i₀ (ws i₀ + 2)) =
        (Finset.univ.erase i₀).val.map ws :=
      Multiset.map_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.mpr hj)) _ _
    rw [hrest]; simp only [← Multiset.singleton_add]; abel
  have hfy1_eq : fullCycleType y1 + {ws i₀} = (List.ofFn ws : Multiset ℕ) + br + {ws i₀ + 1} := by
    rw [hu_y, hfy] at hfy1; exact hfy1
  have hfy2_eq : fullCycleType y2 = (List.ofFn (Function.update ws i₀ (ws i₀ + 2)) : Multiset ℕ) + br := by
    rw [hy1_0, hu_y] at hfy2
    have h1 : fullCycleType y2 + {ws i₀ + 1} + {ws i₀} =
        ((List.ofFn (Function.update ws i₀ (ws i₀ + 2)) : Multiset ℕ) + br) + {ws i₀ + 1} + {ws i₀} := by
      calc fullCycleType y2 + {ws i₀ + 1} + {ws i₀}
          = (fullCycleType y1 + {ws i₀ + 1 + 1}) + {ws i₀} := by rw [hfy2]
        _ = (fullCycleType y1 + {ws i₀}) + {ws i₀ + 2} := by abel
        _ = ((List.ofFn ws : Multiset ℕ) + {ws i₀ + 2}) + br + {ws i₀ + 1} := by rw [hfy1_eq]; abel
        _ = _ := by rw [← hupd_ms]; abel
    exact add_right_cancel (add_right_cancel h1)
  have hfz2_eq : fullCycleType z2 = 2 ::ₘ c := by
    rw [hz1_0, hfz1, hfz] at hfz2
    exact add_right_cancel (b := {1}) (by rw [hfz2]; simp only [← Multiset.singleton_add]; abel)
  -- Track x2.SameCycle and y2 on Fin d:
  have hsc_x1 : ∀ a b : Fin d, x1.SameCycle a.succ b.succ ↔ x.SameCycle a b :=
    fun a b => sameCycle_mul_swap_zero_iff x (y u) a b
  have hsc_x1_0 : x1.SameCycle g₁.succ 0 := by
    have h1 : x1.SameCycle (y u).succ 0 :=
      (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y u)) 0).mpr (Or.inr (Perm.SameCycle.refl _ 0))
    exact ((hsc_x1 g₁ (y u)).mpr hu_x).trans h1
  have hx2_conj : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
  have ht2_ss : ∀ a : Fin d, t2 a.succ.succ = a.succ.succ := fun a =>
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero a)) (Fin.succ_ne_zero _)
  have hsc_x2_ss : ∀ a b : Fin d, x2.SameCycle a.succ.succ b.succ.succ ↔ x.SameCycle a b := by
    intro a b
    rw [hx2_conj, ← ht2_ss a, ← ht2_ss b, arc_sameCycle_conj_iff, ext0_sameCycle_succ, hsc_x1]
  have hsc_x2_g10 : x2.SameCycle g₁.succ.succ 0 := by
    rw [hx2_conj, ← ht2_ss g₁, show (0 : Fin (d + 2)) = t2 (0 : Fin (d + 1)).succ by simp [t2],
      arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hsc_x1_0
  have hoL_x2_g1 : oL x2 g₁.succ.succ = p + 1 := by
    rw [hx2_conj, ← ht2_ss g₁, arc_oL_conj, ext0_oL_succ]
    rw [oL_of_sameCycle ((hsc_x1 g₁ (y u)).mpr hu_x),
      oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)), ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hoL_x2_g2 : oL x2 g₂.succ.succ = q := by
    rw [hx2_conj, ← ht2_ss g₂, arc_oL_conj, ext0_oL_succ]
    have h1 : ¬ (ext0 x).SameCycle (y u).succ g₂.succ := fun hc =>
      hns (hu_x.trans ((ext0_sameCycle_succ x (y u) g₂).mp hc))
    have h2' : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) g₂.succ := fun hc =>
      ext0_not_sameCycle_zero x g₂ hc.symm
    rw [oL_mul_swap_other (ext0 x) h1 h2', ext0_oL_succ, hg₂]
  have hy2_ne_u : ∀ e : Fin d, e ≠ u → y2 e.succ.succ = (y e).succ.succ := by
    intro e he
    have ht1e : t1 e.succ = e.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne he) (Fin.succ_ne_zero _)
    have hy1e : y1 e.succ = (y e).succ := by simp only [y1, Perm.mul_apply, ht1e, ext0_succ]
    simp only [y2, Perm.mul_apply, ext0_succ, hy1e, ht2_ss]
  have hy2_u : y2 u.succ.succ = 0 := by
    have hy1u : y1 u.succ = 0 := by simp only [y1, Perm.mul_apply, t1, swap_apply_left, ext0_zero]
    simp only [y2, Perm.mul_apply, ext0_succ, hy1u, t2, swap_apply_left]
  -- Track y2.SameCycle and oL y2 for any e : Fin d:
  have hy2_sc_u : ∀ e : Fin d, y.SameCycle u e → oL y2 e.succ.succ = oL y e + 2 ∧ y2.SameCycle u.succ.succ e.succ.succ := by
    intro e he
    have h1 := hy1_same e he
    have hsc0 : y1.SameCycle 0 e.succ := hy1_sc0.symm.trans h1.2
    have h2 := hy2_same e.succ hsc0
    have h2u := hy2_same u.succ hy1_sc0.symm
    exact ⟨by rw [h2.1, h1.1], h2u.2.symm.trans h2.2⟩
  have hy2_sc_other : ∀ e : Fin d, ¬ y.SameCycle u e →
      oL y2 e.succ.succ = oL y e ∧ ¬ y2.SameCycle u.succ.succ e.succ.succ := by
    intro e hne
    have h1 := hy1_other e hne
    have hne0 : ¬ y1.SameCycle 0 e.succ := fun hc => h1.2 (hy1_sc0.trans hc)
    have h2 := hy2_other e.succ hne0
    have h2u := hy2_same u.succ hy1_sc0.symm
    exact ⟨h2.1.trans h1.1, fun hc => h2.2 (h2u.2.trans hc)⟩
  have hy2_sc_iff_other : ∀ e₁ e₂ : Fin d, ¬ y.SameCycle u e₁ →
      (y2.SameCycle e₁.succ.succ e₂.succ.succ ↔ y.SameCycle e₁ e₂) := by
    intro e₁ e₂ hne1
    have h1 : ¬ (ext0 y).SameCycle u.succ e₁.succ := fun hc => hne1 ((ext0_sameCycle_succ y u e₁).mp hc)
    have h2' : ¬ (ext0 y).SameCycle (0 : Fin (d + 1)) e₁.succ := fun hc => ext0_not_sameCycle_zero y e₁ hc.symm
    have hy1_e1 : ¬ y1.SameCycle 0 e₁.succ := fun hc => (hy1_other e₁ hne1).2 (hy1_sc0.trans hc)
    have hy2_e1 : ¬ (ext0 y1).SameCycle (0 : Fin (d + 1)).succ e₁.succ.succ := fun hc =>
      hy1_e1 ((ext0_sameCycle_succ y1 0 e₁.succ).mp hc)
    have hy2_e1z : ¬ (ext0 y1).SameCycle (0 : Fin (d + 2)) e₁.succ.succ := fun hc =>
      ext0_not_sameCycle_zero y1 e₁.succ hc.symm
    rw [show y2 = t2 * ext0 y1 from rfl, sameCycle_swap_mul_other (ext0 y1) hy2_e1 hy2_e1z,
      ext0_sameCycle_succ, show y1 = ext0 y * t1 from rfl, sameCycle_mul_swap_other (ext0 y) h1 h2',
      ext0_sameCycle_succ]
  refine ⟨x2, y2, z2, g₁.succ.succ, g₂.succ.succ, fun i => (uP i).succ.succ, fun i => (uQ i).succ.succ,
    hxyz2, htr2, hfx2_eq, hfy2_eq, hfz2_eq, hoL_x2_g1, hoL_x2_g2,
    fun hc => hns ((hsc_x2_ss g₁ g₂).mp hc), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp'; rcases h1 hp' with ⟨e, he_ne, he1, he2⟩
    by_cases heu : e = u
    · subst heu
      exact ⟨u.succ.succ, by rw [hy2_u]; exact (Fin.succ_ne_zero _).symm,
        (hsc_x2_ss g₁ u).mpr he1, by rw [hy2_u]; exact hsc_x2_g10⟩
    · exact ⟨e.succ.succ, by rw [hy2_ne_u e heu]; exact Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne he_ne),
        (hsc_x2_ss g₁ e).mpr he1, by rw [hy2_ne_u e heu]; exact (hsc_x2_ss g₁ (y e)).mpr he2⟩
  · intro hq'; rcases h2 hq' with ⟨e, he_ne, he1, he2⟩
    have heu : e ≠ u := fun h => hns (hu_x.trans (h ▸ he2.symm))
    exact ⟨e.succ.succ, by rw [hy2_ne_u e heu]; exact Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne he_ne),
      (hsc_x2_ss g₂ e).mpr he1, by rw [hy2_ne_u e heu]; exact (hsc_x2_ss g₂ (y e)).mpr he2⟩
  · intro hpq'; rcases h3 hpq' with ⟨e, he_ne, he1, he2⟩
    have heu : e ≠ u := fun h => hns (hu_x.trans (h ▸ he2.symm))
    exact ⟨e.succ.succ, by rw [hy2_ne_u e heu]; exact Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne he_ne),
      (hsc_x2_ss g₁ e).mpr he1, by rw [hy2_ne_u e heu]; exact (hsc_x2_ss g₂ (y e)).mpr he2⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self, hy2_u]
      exact ⟨(hy2_sc_u u (Perm.SameCycle.refl y u)).1.trans (by rw [hu_y]), hsc_x2_g10⟩
    · rw [Function.update_of_ne hi]
      have hne_sc : ¬ y.SameCycle u (uP i) := hdisj i₀ i (Ne.symm hi)
      have hne_u : uP i ≠ u := fun h => hne_sc (h ▸ Perm.SameCycle.refl y u)
      rw [hy2_ne_u (uP i) hne_u]
      exact ⟨(hy2_sc_other (uP i) hne_sc).1.trans (huP i).1, (hsc_x2_ss g₁ (y (uP i))).mpr (huP i).2⟩
  · intro i j hij
    by_cases hi : i = i₀
    · subst i; exact (hy2_sc_other (uP j) (hdisj i₀ j hij)).2
    · exact fun hc => hdisj i j hij ((hy2_sc_iff_other (uP i) (uP j) (hdisj i₀ i (Ne.symm hi))).mp hc)
  · intro hQ i
    have hQi := huQ hQ i
    have hne_u : uQ i ≠ u := fun h => hns (hu_x.trans (h ▸ hQi.2.symm))
    rw [hy2_ne_u (uQ i) hne_u]
    refine ⟨?_, (hsc_x2_ss g₂ (y (uQ i))).mpr hQi.2⟩
    by_cases hi : i = i₀
    · subst i; exact (hy2_sc_u (uQ i₀) hQi.1).2
    · exact (hy2_sc_iff_other (uP i) (uQ i) (hdisj i₀ i (Ne.symm hi))).mpr hQi.1

/-- Swap `P ↔ Q` on `HasR2Seed` when `withQ = true` (reversing via `triple_rev`). -/
private lemma r2_seed_symm {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq : Bool} (h : HasR2Seed n d p q ws br c hpp hqq hpq true) :
    HasR2Seed n d q p ws br c hqq hpp hpq true := by
  rcases h with ⟨x, y, z, g₁, g₂, uP, uQ, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns,
    h1, h2, h3, huP, hdisj, huQ⟩
  have hxyz' : x⁻¹ * y⁻¹ * (y * z⁻¹ * y⁻¹) = 1 := triple_rev hxyz
  have htr' : Transitive x⁻¹ y⁻¹ (y * z⁻¹ * y⁻¹) := by
    rw [transitive_iff_xy hxyz']; rw [transitive_iff_xy hxyz] at htr
    have hle : Subgroup.closure ({x, y} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]; intro s hs; rcases hs with hs | hs
      · rw [hs, ← inv_inv x]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [hs, ← inv_inv y]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j; rcases htr i j with ⟨g, hg, hgi⟩; exact ⟨g, hle hg, hgi⟩
  have hfx' : fullCycleType x⁻¹ = q ::ₘ p ::ₘ Multiset.replicate (d - q - p) 1 := by
    rw [fullCycleType_inv, hfx, Multiset.cons_swap, show d - q - p = d - p - q by omega]
  refine ⟨x⁻¹, y⁻¹, y * z⁻¹ * y⁻¹, g₂, g₁, fun i => y (y (uQ i)), fun i => y (y (uP i)),
    hxyz', htr', hfx', by rw [fullCycleType_inv, hfy], by rw [fullCycleType_conj, fullCycleType_inv, hfz],
    by rw [oL_inv]; exact hg₂, by rw [oL_inv]; exact hg₁,
    fun hc => hns ((sameCycle_inv_iff x g₂ g₁).mp hc).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq'; rcases h2 hq' with ⟨u, hne, hu1, hu2⟩
    exact ⟨y u, fun heq => hne (by simpa [perm_inv_apply] using heq.symm),
      (sameCycle_inv_iff x g₂ (y u)).mpr hu2, by rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₂ u).mpr hu1⟩
  · intro hp'; rcases h1 hp' with ⟨u, hne, hu1, hu2⟩
    exact ⟨y u, fun heq => hne (by simpa [perm_inv_apply] using heq.symm),
      (sameCycle_inv_iff x g₁ (y u)).mpr hu2, by rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₁ u).mpr hu1⟩
  · intro hpq'; rcases h3 hpq' with ⟨u, hne, hu1, hu2⟩
    exact ⟨y u, fun heq => hne (by simpa [perm_inv_apply] using heq.symm),
      (sameCycle_inv_iff x g₂ (y u)).mpr hu2, by rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₁ u).mpr hu1⟩
  · intro i
    have hQi := huQ rfl i
    have hsc : y.SameCycle (uP i) (y (y (uQ i))) := hQi.1.trans ⟨2, by simp [pow_two]⟩
    refine ⟨?_, ?_⟩
    · rw [oL_inv, ← oL_of_sameCycle hsc]; exact (huP i).1
    · rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₂ (y (uQ i))).mpr hQi.2
  · intro i j hij hc
    rw [sameCycle_inv_iff] at hc
    have hi : y.SameCycle (uP i) (y (y (uQ i))) := (huQ rfl i).1.trans ⟨2, by simp [pow_two]⟩
    have hj : y.SameCycle (uP j) (y (y (uQ j))) := (huQ rfl j).1.trans ⟨2, by simp [pow_two]⟩
    exact hdisj i j hij (hi.trans (hc.trans hj.symm))
  · intro _ i
    have hQi := huQ rfl i
    refine ⟨(sameCycle_inv_iff y _ _).mpr ?_, ?_⟩
    · exact (hQi.1.trans ⟨2, by simp [pow_two]⟩).symm.trans ⟨2, by simp [pow_two]⟩
    · rw [perm_inv_apply]; exact (sameCycle_inv_iff x g₁ (y (uP i))).mpr (huP i).2

/-- Iterate `r2_seed_opWA_P` `t` times on tracked cycle `i₀`. -/
private lemma r2_seed_opWA_P_iter (t : ℕ) :
    ∀ {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ} {hpp hqq hpq withQ : Bool},
    p + q ≤ d → ∀ (i₀ : Fin n),
    HasR2Seed n d p q ws br c hpp hqq hpq withQ →
    HasR2Seed n (d + 2 * t) (p + t) q (Function.update ws i₀ (ws i₀ + 2 * t)) br
      (Multiset.replicate t 2 + c) hpp hqq hpq withQ := by
  induction t with
  | zero =>
    intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
    have hu : Function.update ws i₀ (ws i₀ + 2 * 0) = ws := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    simpa [hu] using h
  | succ t ih =>
    intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
    have h1 := r2_seed_opWA_P (by omega) i₀ (ih hpq_le i₀ h)
    have hu : Function.update (Function.update ws i₀ (ws i₀ + 2 * t)) i₀
        (Function.update ws i₀ (ws i₀ + 2 * t) i₀ + 2) = Function.update ws i₀ (ws i₀ + 2 * (t + 1)) := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp; omega
      · simp [hj]
    have hc : 2 ::ₘ (Multiset.replicate t 2 + c) = Multiset.replicate (t + 1) 2 + c := by
      rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    rw [hu, hc] at h1
    have hd : d + 2 * t + 2 = d + 2 * (t + 1) := by omega
    have hp : p + t + 1 = p + (t + 1) := by omega
    rw [hd, hp] at h1; exact h1

/-- Iterate `lift_opWA` on tracked cycle `i₀` along `Q` (`withQ = true`). -/
private lemma r2_seed_opWA_Q_iter (t : ℕ) {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq : Bool} (hpq_le : p + q ≤ d) (i₀ : Fin n)
    (h : HasR2Seed n d p q ws br c hpp hqq hpq true) :
    HasR2Seed n (d + 2 * t) p (q + t) (Function.update ws i₀ (ws i₀ + 2 * t)) br
      (Multiset.replicate t 2 + c) hpp hqq hpq true :=
  r2_seed_symm (r2_seed_opWA_P_iter t (by omega) i₀ (r2_seed_symm h))

/-- Genus-0 block `M_{o₁, o₂} = ((r+1, 1^(r-1)), (o₁, o₂), (2^r))` for odd `o₁, o₂ ≥ 3`,
    `o₁ + o₂ = 2 * r` (`r₁ = r + 1, r₂ = 1`), built directly from `Fin 6` via `r2_seed_opWA_P_iter`. -/
private lemma block_Mo1o2 {o₁ o₂ r : ℕ} (ho1 : 3 ≤ o₁) (ho2 : 3 ≤ o₂)
    (hodd1 : o₁ % 2 = 1) (hsum : o₁ + o₂ = 2 * r) :
    ∃ (x₀ y₀ z₀ : Perm (Fin (2 * r))) (a₀ : Fin (2 * r)),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = (r + 1) ::ₘ 1 ::ₘ Multiset.replicate (2 * r - (r + 1) - 1) 1 ∧
      fullCycleType y₀ = {o₁, o₂} ∧ fullCycleType z₀ = Multiset.replicate r 2 ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r + 1 ∧ oL x₀ (y₀ a₀) = 1 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀) := by
  have hseed6 : HasR2Seed 2 6 4 1 ![3, 3] 0 (Multiset.replicate 3 2) false false true false := by
    let x : Perm (Fin 6) := ⟨![3, 1, 0, 4, 2, 5], ![2, 1, 4, 0, 3, 5], by decide, by decide⟩
    let y : Perm (Fin 6) := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
    let z : Perm (Fin 6) := ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩)
    have hcx := fullCycleType_of_cycles x ([[0, 3, 4, 2], [1], [5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 1], [2, 3], [4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    refine ⟨x, y, z, 0, 1, ![1, 3], ![1, 3], hxyz, htr,
      by rw [hcx.1]; decide, by rw [hcy.1]; decide, by rw [hcz.1]; decide,
      hcx.2.1 [0, 3, 4, 2] (by decide) 0 (by decide),
      hcx.2.1 [1] (by decide) 1 (by decide),
      hcx.2.2.2 [0, 3, 4, 2] [1] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
      fun _ => ⟨0, by decide, hcx.2.2.1 [0, 3, 4, 2] (by decide) 0 0 (by decide) (by decide),
        hcx.2.2.1 [1] (by decide) 1 (y 0) (by decide) (by decide)⟩, ?_, ?_, fun h => Bool.noConfusion h⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2] (by decide) 1 (by decide),
          hcx.2.2.1 [0, 3, 4, 2] (by decide) 0 (y 1) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [3, 4, 5] (by decide) 3 (by decide),
          hcx.2.2.1 [0, 3, 4, 2] (by decide) 0 (y 3) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) 1 3 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [0, 1, 2] (by decide) (by decide) (by decide) 3 1 (by decide) (by decide)
      · exact absurd rfl hij
  set k₁ := (o₁ - 3) / 2
  set k₂ := (o₂ - 3) / 2
  have hk1 : 3 + 2 * k₁ = o₁ := by dsimp only [k₁]; omega
  have hk2 : 3 + 2 * k₂ = o₂ := by dsimp only [k₂]; omega
  have h1 := r2_seed_opWA_P_iter k₁ (by omega) 0 hseed6
  have h2 := r2_seed_opWA_P_iter k₂ (by omega) 1 h1
  have hws : Function.update (Function.update ![3, 3] 0 (![3, 3] 0 + 2 * k₁)) 1
      (Function.update ![3, 3] 0 (![3, 3] 0 + 2 * k₁) 1 + 2 * k₂) = ![o₁, o₂] := by
    ext i; fin_cases i <;> simp [hk1, hk2]
  have hd : 6 + 2 * k₁ + 2 * k₂ = 2 * r := by omega
  have hp : 4 + k₁ + k₂ = r + 1 := by omega
  have hc_eq : Multiset.replicate k₂ 2 + (Multiset.replicate k₁ 2 + Multiset.replicate 3 2) =
      Multiset.replicate r 2 := by
    rw [← add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
  have hcast : ∀ {d' p' : ℕ} {ws' : Fin 2 → ℕ} {c' : Multiset ℕ},
      d' = 2 * r → p' = r + 1 → ws' = ![o₁, o₂] → c' = Multiset.replicate r 2 →
      HasR2Seed 2 d' p' 1 ws' 0 c' false false true false →
      HasR2Seed 2 (2 * r) (r + 1) 1 ![o₁, o₂] 0 (Multiset.replicate r 2) false false true false := by
    rintro _ _ _ _ rfl rfl rfl rfl h; exact h
  rcases hcast hd hp hws hc_eq h2 with
    ⟨x₀, y₀, z₀, g₁, g₂, _, _, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hg₁, hg₂, hns_g, _, _, hcpq, _⟩
  rcases hcpq rfl with ⟨a₀, hya₀, hsc1, hsc2⟩
  refine ⟨x₀, y₀, z₀, a₀, hxyz₀, htr₀, hfx₀, ?_, hfz₀, hya₀,
    (oL_of_sameCycle hsc1).symm.trans hg₁, (oL_of_sameCycle hsc2).symm.trans hg₂,
    fun hc => hns_g (hsc1.trans (hc.trans hsc2.symm))⟩
  rw [hfy₀, add_zero]; simp [List.ofFn_succ, multiset_coe_cons_eq]

private lemma s0_family_6 :
    HasR2Seed 1 6 4 2 ![6] 0 (Multiset.replicate 3 2) true false true true ∧
    HasR2Seed 1 6 3 3 ![6] 0 (Multiset.replicate 3 2) false false true true := by
  constructor
  ·
    let x : Perm (Fin 6) := ⟨![3, 2, 4, 0, 5, 1], ![3, 5, 1, 0, 2, 4], by decide, by decide⟩
    let y : Perm (Fin 6) := ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩
    let z : Perm (Fin 6) := ⟨![2, 4, 0, 5, 1, 3], ![2, 4, 0, 5, 1, 3], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[1, 2, 4, 5], [0, 3]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 2], [1, 4], [3, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 4 ::ₘ 2 ::ₘ Multiset.replicate (6 - 4 - 2) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![6] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 3 2 := by rw [hcz.1]; decide
    have hg1 : oL x 1 = 4 := hcx.2.1 [1, 2, 4, 5] (by decide) 1 (by decide)
    have hg2 : oL x 0 = 2 := hcx.2.1 [0, 3] (by decide) 0 (by decide)
    have hns : ¬ x.SameCycle 1 0 := hcx.2.2.2 [1, 2, 4, 5] [0, 3] (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
    refine ⟨x, y, z, 1, 0, ![0], ![2], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨1, by decide, hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 1 (by decide) (by decide), hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 (y 1) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨2, by decide, hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 2 (by decide) (by decide), hcx.2.2.1 [0, 3] (by decide) 0 (y 2) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3, 4, 5] (by decide) 0 (by decide), hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3, 4, 5] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [0, 3] (by decide) 0 (y 2) (by decide) (by decide)⟩
  ·
    let x : Perm (Fin 6) := ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩
    let y : Perm (Fin 6) := ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩
    let z : Perm (Fin 6) := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 2, 4], [1, 3, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 4], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (6 - 3 - 3) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![6] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 3 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 3 := hcx.2.1 [0, 2, 4] (by decide) 0 (by decide)
    have hg2 : oL x 1 = 3 := hcx.2.1 [1, 3, 5] (by decide) 1 (by decide)
    have hns : ¬ x.SameCycle 0 1 := hcx.2.2.2 [0, 2, 4] [1, 3, 5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
    refine ⟨x, y, z, 0, 1, ![1], ![0], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 2, 4] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [1, 3, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3, 4, 5] (by decide) 1 (by decide), hcx.2.2.1 [0, 2, 4] (by decide) 0 (y 1) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3, 4, 5] (by decide) 1 0 (by decide) (by decide), hcx.2.2.1 [1, 3, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩

private lemma s0_family_44 :
    HasR2Corners 8 6 2 {4, 4} (Multiset.replicate 4 2) true false true ∧
    HasR2Corners 8 4 4 {4, 4} (Multiset.replicate 4 2) true true true := by
  constructor
  ·
    let x : Perm (Fin 8) := ⟨![6, 4, 5, 7, 2, 0, 1, 3], ![5, 6, 4, 7, 1, 2, 0, 3], by decide, by decide⟩
    let y : Perm (Fin 8) := ⟨![1, 2, 3, 0, 5, 6, 7, 4], ![3, 0, 1, 2, 7, 4, 5, 6], by decide, by decide⟩
    let z : Perm (Fin 8) := ⟨![4, 5, 7, 6, 0, 1, 3, 2], ![4, 5, 7, 6, 0, 1, 3, 2], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 6, 1, 4, 2, 5], [3, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 5], [2, 7], [3, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 6 ::ₘ 2 ::ₘ Multiset.replicate (8 - 6 - 2) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = {4, 4} := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 4 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 6 := hcx.2.1 [0, 6, 1, 4, 2, 5] (by decide) 0 (by decide)
    have hg2 : oL x 3 = 2 := hcx.2.1 [3, 7] (by decide) 3 (by decide)
    have hns : ¬ x.SameCycle 0 3 := hcx.2.2.2 [0, 6, 1, 4, 2, 5] [3, 7] (by decide) (by decide) (by decide) 0 3 (by decide) (by decide)
    exact ⟨x, y, z, 0, 3, hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 6, 1, 4, 2, 5] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [0, 6, 1, 4, 2, 5] (by decide) 0 (y 0) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨2, by decide, hcx.2.2.1 [0, 6, 1, 4, 2, 5] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [3, 7] (by decide) 3 (y 2) (by decide) (by decide)⟩⟩
  ·
    let x : Perm (Fin 8) := ⟨![6, 2, 4, 0, 5, 1, 7, 3], ![3, 5, 1, 7, 2, 4, 0, 6], by decide, by decide⟩
    let y : Perm (Fin 8) := ⟨![1, 2, 3, 0, 5, 6, 7, 4], ![3, 0, 1, 2, 7, 4, 5, 6], by decide, by decide⟩
    let z : Perm (Fin 8) := ⟨![2, 4, 0, 6, 1, 7, 3, 5], ![2, 4, 0, 6, 1, 7, 3, 5], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[false, false, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[false, true, false, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[false, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 6, 7, 3], [1, 2, 4, 5]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 2], [1, 4], [3, 6], [5, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate (8 - 4 - 4) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = {4, 4} := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 4 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 4 := hcx.2.1 [0, 6, 7, 3] (by decide) 0 (by decide)
    have hg2 : oL x 1 = 4 := hcx.2.1 [1, 2, 4, 5] (by decide) 1 (by decide)
    have hns : ¬ x.SameCycle 0 1 := hcx.2.2.2 [0, 6, 7, 3] [1, 2, 4, 5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
    exact ⟨x, y, z, 0, 1, hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨3, by decide, hcx.2.2.1 [0, 6, 7, 3] (by decide) 0 3 (by decide) (by decide), hcx.2.2.1 [0, 6, 7, 3] (by decide) 0 (y 3) (by decide) (by decide)⟩, fun _ => ⟨1, by decide, hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 1 (by decide) (by decide), hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 (y 1) (by decide) (by decide)⟩, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 6, 7, 3] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [1, 2, 4, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩⟩

private lemma s0_family_53 :
    HasR2Seed 2 8 6 2 ![5, 3] 0 (Multiset.replicate 4 2) true false true true ∧
    HasR2Seed 2 8 5 3 ![5, 3] 0 (Multiset.replicate 4 2) true false true true := by
  constructor
  ·
    let x : Perm (Fin 8) := ⟨![6, 2, 5, 0, 7, 3, 1, 4], ![3, 6, 1, 5, 7, 2, 0, 4], by decide, by decide⟩
    let y : Perm (Fin 8) := ⟨![1, 2, 3, 4, 0, 6, 7, 5], ![4, 0, 1, 2, 3, 7, 5, 6], by decide, by decide⟩
    let z : Perm (Fin 8) := ⟨![2, 5, 0, 7, 6, 1, 4, 3], ![2, 5, 0, 7, 6, 1, 4, 3], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 6, 1, 2, 5, 3], [4, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3, 4], [5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 2], [1, 5], [3, 7], [4, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 6 ::ₘ 2 ::ₘ Multiset.replicate (8 - 6 - 2) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![5, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 4 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 6 := hcx.2.1 [0, 6, 1, 2, 5, 3] (by decide) 0 (by decide)
    have hg2 : oL x 4 = 2 := hcx.2.1 [4, 7] (by decide) 4 (by decide)
    have hns : ¬ x.SameCycle 0 4 := hcx.2.2.2 [0, 6, 1, 2, 5, 3] [4, 7] (by decide) (by decide) (by decide) 0 4 (by decide) (by decide)
    refine ⟨x, y, z, 0, 4, ![0, 5], ![3, 6], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 6, 1, 2, 5, 3] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [0, 6, 1, 2, 5, 3] (by decide) 0 (y 0) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨3, by decide, hcx.2.2.1 [0, 6, 1, 2, 5, 3] (by decide) 0 3 (by decide) (by decide), hcx.2.2.1 [4, 7] (by decide) 4 (y 3) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3, 4] (by decide) 0 (by decide), hcx.2.2.1 [0, 6, 1, 2, 5, 3] (by decide) 0 (y 0) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [5, 6, 7] (by decide) 5 (by decide), hcx.2.2.1 [0, 6, 1, 2, 5, 3] (by decide) 0 (y 5) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) 0 5 (by decide) (by decide)
      · exact hcy.2.2.2 [5, 6, 7] [0, 1, 2, 3, 4] (by decide) (by decide) (by decide) 5 0 (by decide) (by decide)
      · exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3, 4] (by decide) 0 3 (by decide) (by decide), hcx.2.2.1 [4, 7] (by decide) 4 (y 3) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [5, 6, 7] (by decide) 5 6 (by decide) (by decide), hcx.2.2.1 [4, 7] (by decide) 4 (y 6) (by decide) (by decide)⟩
  ·
    let x : Perm (Fin 8) := ⟨![7, 2, 5, 0, 6, 4, 1, 3], ![3, 6, 1, 7, 5, 2, 4, 0], by decide, by decide⟩
    let y : Perm (Fin 8) := ⟨![1, 2, 3, 4, 0, 6, 7, 5], ![4, 0, 1, 2, 3, 7, 5, 6], by decide, by decide⟩
    let z : Perm (Fin 8) := ⟨![2, 5, 0, 6, 7, 1, 3, 4], ![2, 5, 0, 6, 7, 1, 3, 4], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[1, 2, 5, 4, 6], [0, 7, 3]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3, 4], [5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 2], [1, 5], [3, 6], [4, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 5 ::ₘ 3 ::ₘ Multiset.replicate (8 - 5 - 3) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![5, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 4 2 := by rw [hcz.1]; decide
    have hg1 : oL x 1 = 5 := hcx.2.1 [1, 2, 5, 4, 6] (by decide) 1 (by decide)
    have hg2 : oL x 0 = 3 := hcx.2.1 [0, 7, 3] (by decide) 0 (by decide)
    have hns : ¬ x.SameCycle 1 0 := hcx.2.2.2 [1, 2, 5, 4, 6] [0, 7, 3] (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
    refine ⟨x, y, z, 1, 0, ![0, 5], ![2, 6], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨1, by decide, hcx.2.2.1 [1, 2, 5, 4, 6] (by decide) 1 1 (by decide) (by decide), hcx.2.2.1 [1, 2, 5, 4, 6] (by decide) 1 (y 1) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨2, by decide, hcx.2.2.1 [1, 2, 5, 4, 6] (by decide) 1 2 (by decide) (by decide), hcx.2.2.1 [0, 7, 3] (by decide) 0 (y 2) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3, 4] (by decide) 0 (by decide), hcx.2.2.1 [1, 2, 5, 4, 6] (by decide) 1 (y 0) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [5, 6, 7] (by decide) 5 (by decide), hcx.2.2.1 [1, 2, 5, 4, 6] (by decide) 1 (y 5) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) 0 5 (by decide) (by decide)
      · exact hcy.2.2.2 [5, 6, 7] [0, 1, 2, 3, 4] (by decide) (by decide) (by decide) 5 0 (by decide) (by decide)
      · exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3, 4] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [0, 7, 3] (by decide) 0 (y 2) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [5, 6, 7] (by decide) 5 6 (by decide) (by decide), hcx.2.2.1 [0, 7, 3] (by decide) 0 (y 6) (by decide) (by decide)⟩

private lemma s0_family_433 :
    HasR2Seed 1 10 8 2 ![4] {3, 3} (Multiset.replicate 5 2) true false true false ∧
    HasR2Seed 1 10 7 3 ![4] {3, 3} (Multiset.replicate 5 2) true false true true ∧
    HasR2Seed 1 10 6 4 ![4] {3, 3} (Multiset.replicate 5 2) true false true true ∧
    HasR2Seed 1 10 5 5 ![4] {3, 3} (Multiset.replicate 5 2) true true true true := by
  let y : Perm (Fin 10) := ⟨![1, 2, 3, 0, 5, 6, 4, 8, 9, 7], ![3, 0, 1, 2, 6, 4, 5, 9, 7, 8], by decide, by decide⟩
  have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6], [7, 8, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
  have hfy : fullCycleType y = (List.ofFn ![4] : Multiset ℕ) + {3, 3} := by rw [hcy.1]; decide
  have hy4 : ∀ u : Fin 10, u ∈ ([0, 1, 2, 3] : List (Fin 10)) → oL y u = 4 := hcy.2.1 [0, 1, 2, 3] (by decide)
  have hysc : ∀ u v : Fin 10, u ∈ ([0, 1, 2, 3] : List (Fin 10)) → v ∈ ([0, 1, 2, 3] : List (Fin 10)) → y.SameCycle u v :=
    hcy.2.2.1 [0, 1, 2, 3] (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let x : Perm (Fin 10) := ⟨![9, 4, 5, 7, 8, 0, 1, 3, 2, 6], ![5, 6, 8, 7, 1, 2, 9, 3, 4, 0], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![4, 5, 7, 9, 0, 1, 8, 2, 6, 3], ![4, 5, 7, 9, 0, 1, 8, 2, 6, 3], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 10 → List Bool := ![[], [true], [true, true], [false, true, false], [false, true],
      [true, false, true], [false, false], [true, false], [true, true, false], [false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 10) := [0, 9, 6, 1, 4, 8, 2, 5]; let cQ : List (Fin 10) := [3, 7]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 5], [2, 7], [3, 9], [6, 8]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 3 u := fun u hu => hcx.2.2.1 cQ (by decide) 3 u (by decide) hu
    refine ⟨x, y, z, 0, 3, ![0], ![0], hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 3 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 3 (by decide) (by decide),
      fun _ => ⟨0, by decide, hP 0 (by decide), hP (y 0) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨2, by decide, hP 2 (by decide), hQ (y 2) (by decide)⟩,
      fun i => by fin_cases i; exact ⟨hy4 0 (by decide), hP (y 0) (by decide)⟩,
      fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij, fun h => Bool.noConfusion h⟩
  · let x : Perm (Fin 10) := ⟨![8, 4, 7, 5, 9, 0, 2, 6, 1, 3], ![5, 8, 6, 9, 1, 3, 7, 2, 0, 4], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![4, 7, 5, 8, 0, 2, 9, 1, 3, 6], ![4, 7, 5, 8, 0, 2, 9, 1, 3, 6], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 10 → List Bool := ![[], [true], [true, true], [false, true, false], [false, true],
      [true, false, true], [false, true, true, false], [true, true, false], [false], [true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 10) := [0, 8, 1, 4, 9, 3, 5]; let cQ : List (Fin 10) := [2, 7, 6]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 7], [2, 5], [3, 8], [6, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 2 u := fun u hu => hcx.2.2.1 cQ (by decide) 2 u (by decide) hu
    refine ⟨x, y, z, 0, 2, ![0], ![1], hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 2 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 2 (by decide) (by decide),
      fun _ => ⟨0, by decide, hP 0 (by decide), hP (y 0) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨1, by decide, hP 1 (by decide), hQ (y 1) (by decide)⟩,
      fun i => by fin_cases i; exact ⟨hy4 0 (by decide), hP (y 0) (by decide)⟩,
      fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij,
      fun _ i => by fin_cases i; exact ⟨hysc 0 1 (by decide) (by decide), hQ (y 1) (by decide)⟩⟩
  · let x : Perm (Fin 10) := ⟨![8, 4, 5, 7, 9, 0, 1, 6, 2, 3], ![5, 6, 8, 9, 1, 2, 7, 3, 0, 4], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![4, 5, 7, 8, 0, 1, 9, 2, 3, 6], ![4, 5, 7, 8, 0, 1, 9, 2, 3, 6], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 10 → List Bool := ![[], [true], [false, false], [true, false, false], [false, true],
      [false, false, false], [true, false, false, false], [true, true, false], [false], [true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 10) := [1, 4, 9, 3, 7, 6]; let cQ : List (Fin 10) := [0, 8, 2, 5]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 5], [2, 7], [3, 8], [6, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cP (by decide) 1 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cQ (by decide) 0 u (by decide) hu
    refine ⟨x, y, z, 1, 0, ![0], ![1], hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 1 (by decide), hcx.2.1 cQ (by decide) 0 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 1 0 (by decide) (by decide),
      fun _ => ⟨6, by decide, hP 6 (by decide), hP (y 6) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨1, by decide, hP 1 (by decide), hQ (y 1) (by decide)⟩,
      fun i => by fin_cases i; exact ⟨hy4 0 (by decide), hP (y 0) (by decide)⟩,
      fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij,
      fun _ i => by fin_cases i; exact ⟨hysc 0 1 (by decide) (by decide), hQ (y 1) (by decide)⟩⟩
  · let x : Perm (Fin 10) := ⟨![7, 2, 4, 0, 9, 1, 8, 6, 3, 5], ![3, 5, 1, 8, 2, 9, 7, 0, 6, 4], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![2, 4, 0, 7, 1, 8, 9, 3, 5, 6], ![2, 4, 0, 7, 1, 8, 9, 3, 5, 6], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 10 → List Bool := ![[], [true], [false, true], [false, true, false], [true, false, false],
      [true, true, false, false], [false, false], [false], [true, false], [true, true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 10) := [0, 7, 6, 8, 3]; let cQ : List (Fin 10) := [1, 2, 4, 9, 5]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 2], [1, 4], [3, 7], [5, 8], [6, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
    refine ⟨x, y, z, 0, 1, ![2], ![0], hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 1 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
      fun _ => ⟨3, by decide, hP 3 (by decide), hP (y 3) (by decide)⟩,
      fun _ => ⟨1, by decide, hQ 1 (by decide), hQ (y 1) (by decide)⟩,
      fun _ => ⟨0, by decide, hP 0 (by decide), hQ (y 0) (by decide)⟩,
      fun i => by fin_cases i; exact ⟨hy4 2 (by decide), hP (y 2) (by decide)⟩,
      fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij,
      fun _ i => by fin_cases i; exact ⟨hysc 2 0 (by decide) (by decide), hQ (y 0) (by decide)⟩⟩

private lemma s0_family_3333 :
    HasR2Seed 4 12 10 2 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true false ∧
    HasR2Seed 4 12 9 3 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true false ∧
    HasR2Seed 4 12 8 4 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true true ∧
    HasR2Seed 4 12 6 6 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true true true true := by
  let y : Perm (Fin 12) := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10], by decide, by decide⟩
  let yc : Fin 4 → List (Fin 12) := ![[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]
  have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
  have hfy : fullCycleType y = (List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
  have hy3 : ∀ (i : Fin 4) (u : Fin 12), u ∈ yc i → oL y u = ![3, 3, 3, 3] i := fun i u hu => by
    have h := hcy.2.1 (yc i) (by fin_cases i <;> decide) u hu
    fin_cases i <;> exact h
  have hysc : ∀ (i : Fin 4) (u v : Fin 12), u ∈ yc i → v ∈ yc i → y.SameCycle u v := fun i u v hu hv =>
    hcy.2.2.1 (yc i) (by fin_cases i <;> decide) u v hu hv
  have hydisj : ∀ (i j : Fin 4), i ≠ j → ∀ (u v : Fin 12), u ∈ yc i → v ∈ yc j → ¬ y.SameCycle u v :=
    fun i j hij u v hu hv => hcy.2.2.2 (yc i) (yc j) (by fin_cases i <;> decide) (by fin_cases j <;> decide)
      (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) u v hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · let x : Perm (Fin 12) := ⟨![6, 3, 5, 1, 0, 9, 11, 2, 10, 8, 4, 7], ![4, 3, 7, 1, 10, 2, 0, 11, 9, 5, 8, 6], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 5, 6, 0, 9, 1, 2, 10, 11, 4, 7, 8], ![3, 5, 6, 0, 9, 1, 2, 10, 11, 4, 7, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [true, false, true], [false, true, true],
      [false], [true, false], [true, true, false], [true, false, false], [true, true, false, false], [false, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [0, 6, 11, 7, 2, 5, 9, 8, 10, 4]; let cQ : List (Fin 12) := [1, 3]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 5], [2, 6], [4, 9], [7, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![1, 3, 6, 9]
    refine ⟨x, y, z, 0, 1, uP, uP, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 1 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
      fun _ => ⟨2, by decide, hP 2 (by decide), hP (y 2) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨0, by decide, hP 0 (by decide), hQ (y 0) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun h => Bool.noConfusion h⟩
  · let x : Perm (Fin 12) := ⟨![9, 3, 6, 11, 0, 7, 10, 1, 4, 5, 2, 8], ![4, 7, 10, 1, 8, 9, 2, 5, 11, 0, 6, 3], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], ![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [true, false, true], [false, false],
      [false, true, true], [false, false, false], [true, false, false, false], [false], [true, false], [true, true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [0, 9, 5, 7, 1, 3, 11, 8, 4]; let cQ : List (Fin 12) := [2, 6, 10]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 6], [2, 9], [4, 7], [5, 11], [8, 10]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 2 u := fun u hu => hcx.2.2.1 cQ (by decide) 2 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![0, 3, 6, 10]
    refine ⟨x, y, z, 0, 2, uP, uP, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 2 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 2 (by decide) (by decide),
      fun _ => ⟨0, by decide, hP 0 (by decide), hP (y 0) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨1, by decide, hP 1 (by decide), hQ (y 1) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun h => Bool.noConfusion h⟩
  · let x : Perm (Fin 12) := ⟨![9, 3, 6, 10, 0, 7, 11, 1, 4, 8, 2, 5], ![4, 7, 10, 1, 8, 11, 2, 5, 9, 0, 3, 6], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 6, 9, 0, 7, 10, 1, 4, 11, 2, 5, 8], ![3, 6, 9, 0, 7, 10, 1, 4, 11, 2, 5, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [false, false, false], [true, false, false, false],
      [true, false, false], [true, true, false, false], [false, false], [false], [true, false], [true, true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [1, 3, 10, 2, 6, 11, 5, 7]; let cQ : List (Fin 12) := [0, 9, 8, 4]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 6], [2, 9], [4, 7], [5, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cP (by decide) 1 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cQ (by decide) 0 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![0, 4, 6, 9]; let uQ : Fin 4 → Fin 12 := ![2, 3, 7, 11]
    refine ⟨x, y, z, 1, 0, uP, uQ, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 1 (by decide), hcx.2.1 cQ (by decide) 0 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 1 0 (by decide) (by decide),
      fun _ => ⟨1, by decide, hP 1 (by decide), hP (y 1) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨2, by decide, hP 2 (by decide), hQ (y 2) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun _ i => ⟨hysc i (uP i) (uQ i) (by fin_cases i <;> decide) (by fin_cases i <;> decide),
        hQ (y (uQ i)) (by fin_cases i <;> decide)⟩⟩
  · let x : Perm (Fin 12) := ⟨![6, 3, 4, 9, 0, 1, 11, 2, 10, 8, 5, 7], ![4, 5, 7, 1, 2, 10, 0, 11, 9, 3, 8, 6], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8], ![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [true, false, true], [true, true, false, true],
      [false], [true, false], [true, true, false], [true, false, false], [true, true, false, false], [false, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [0, 6, 11, 7, 2, 4]; let cQ : List (Fin 12) := [1, 3, 9, 8, 10, 5]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 4], [2, 6], [5, 9], [7, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![1, 3, 6, 10]; let uQ : Fin 4 → Fin 12 := ![0, 4, 7, 9]
    refine ⟨x, y, z, 0, 1, uP, uQ, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 1 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
      fun _ => ⟨2, by decide, hP 2 (by decide), hP (y 2) (by decide)⟩,
      fun _ => ⟨5, by decide, hQ 5 (by decide), hQ (y 5) (by decide)⟩,
      fun _ => ⟨0, by decide, hP 0 (by decide), hQ (y 0) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun _ i => ⟨hysc i (uP i) (uQ i) (by fin_cases i <;> decide) (by fin_cases i <;> decide),
        hQ (y (uQ i)) (by fin_cases i <;> decide)⟩⟩

/-- Pair up an even-length list of naturals into consecutive pairs. -/
private def pairUpList : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: pairUpList rest
  | _ => []

private lemma pairUpList_spec (M : List ℕ) (hlen : M.length % 2 = 0) :
    (pairUpList M).flatMap (fun pr => [pr.1, pr.2]) = M ∧
    ((pairUpList M).map (fun pr => pr.1 + pr.2)).sum = M.sum ∧
    (∀ pr ∈ pairUpList M, pr.1 ∈ M ∧ pr.2 ∈ M) ∧
    ((∀ v ∈ M, v % 2 = 1) → ((pairUpList M).map (fun pr => (pr.1 + pr.2) / 2)).sum * 2 = M.sum) ∧
    (pairUpList M).length * 2 = M.length := by
  induction M using pairUpList.induct with
  | case1 a1 a2 rest ih =>
    have hrl : rest.length % 2 = 0 := by simp at hlen; omega
    rcases ih hrl with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by simp [pairUpList, h1], by simp [pairUpList, h2]; omega, ?_, ?_, by simp [pairUpList]; omega⟩
    · intro pr hpr; simp only [pairUpList, List.mem_cons] at hpr
      rcases hpr with rfl | hr
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_self)⟩
      · rcases h3 pr hr with ⟨m1, m2⟩
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)⟩
    · intro hodd
      have h1' := hodd a1 (List.mem_cons_self)
      have h2' := hodd a2 (List.mem_cons_of_mem _ (List.mem_cons_self))
      have hrest := h4 (fun v hv => hodd v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
      simp only [pairUpList, List.map_cons, List.sum_cons] at hrest ⊢; omega
  | case2 x hx =>
    rcases x with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [pairUpList]
    · simp at hlen
    · exact absurd rfl (hx a b rest)

private lemma h3_all_twos_halves_sum (es : List ℕ) (hes : ∀ x ∈ es, 2 ≤ x ∧ x % 2 = 0) :
    2 * (es.map (· / 2)).sum = es.sum := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    have hx := hes x (List.mem_cons_self)
    have hxs := ih (fun y hy => hes y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons] at hxs ⊢; omega

/-- Lift 1 tracked cycle of `HasR2Seed` along `P` (`tP` times) and `Q` (`tQ` times). -/
private lemma h3_all_twos_lift1PQ {d0 p0 q0 w0 k0 : ℕ} {br0 : Multiset ℕ} {hpp hqq : Bool}
    (tP tQ : ℕ) (hpq0 : p0 + q0 ≤ d0)
    (h0 : HasR2Seed 1 d0 p0 q0 ![w0] br0 (Multiset.replicate k0 2) hpp hqq true true) :
    HasR2Corners (d0 + 2 * (tP + tQ)) (p0 + tP) (q0 + tQ) ((w0 + 2 * (tP + tQ)) ::ₘ br0)
      (Multiset.replicate (k0 + tP + tQ) 2) hpp hqq true := by
  have h1 := r2_seed_opWA_P_iter tP hpq0 0 h0
  have h2 := r2_seed_opWA_Q_iter tQ (by omega) 0 h1
  have h3 := r2_seed_to_corners h2
  refine hasR2Corners_cast (by omega) rfl rfl ?_ ?_ h3
  · have hu : List.ofFn (Function.update (Function.update ![w0] 0 (![w0] 0 + 2 * tP)) 0
        (Function.update ![w0] 0 (![w0] 0 + 2 * tP) 0 + 2 * tQ)) = [w0 + 2 * (tP + tQ)] := by
      simp [List.ofFn_succ]; omega
    rw [hu]; simp
  · rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega

private lemma zpow_add_one_apply {α : Type*} (p : Perm α) (n : ℤ) (a : α) :
    (p ^ (n + 1)) a = p ((p ^ n) a) := by
  rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]

private lemma zpow_sub_one_apply {α : Type*} (p : Perm α) (n : ℤ) (a : α) :
    (p ^ (n - 1)) a = p⁻¹ ((p ^ n) a) := by
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma ofFn_update_add {n : ℕ} (ws : Fin n → ℕ) (i₀ : Fin n) (Δ : ℕ) :
    (List.ofFn (Function.update ws i₀ (ws i₀ + Δ)) : Multiset ℕ) + {ws i₀} =
      (List.ofFn ws : Multiset ℕ) + {ws i₀ + Δ} := by
  have hof : ∀ f : Fin n → ℕ, (List.ofFn f : Multiset ℕ) = Finset.univ.val.map f := fun f => by
    rw [List.ofFn_eq_map, ← Multiset.map_coe, Fin.univ_def]
  rw [hof, hof]
  have hu_er : Finset.univ.val = i₀ ::ₘ (Finset.univ.erase i₀).val := by
    have := Finset.insert_erase (Finset.mem_univ i₀)
    rw [← Finset.val_inj] at this
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _)] at this
    exact this.symm
  rw [hu_er, Multiset.map_cons, Multiset.map_cons, Function.update_self]
  have hmap_eq : (Finset.univ.erase i₀).val.map (Function.update ws i₀ (ws i₀ + Δ)) =
      (Finset.univ.erase i₀).val.map ws :=
    Multiset.map_congr rfl fun j hj => by
      have hne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_def.mpr hj)).1
      exact Function.update_of_ne hne _ _
  rw [hmap_eq]; simp only [← Multiset.singleton_add]; ac_rfl

/-- Single `lift_opW` on `HasR2Seed` at `uP i`: increases `d, p, ws i` by `+1`, adds `1` to `c`,
    keeping `s = d - p - q` unchanged and preserving all `HasR2Seed` invariants! -/
private lemma r2_seed_opW_P {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq withQ : Bool} (hpq_le : p + q ≤ d) (i₀ : Fin n)
    (h : HasR2Seed n d p q ws br c hpp hqq hpq withQ) :
    HasR2Seed n (d + 1) (p + 1) q (Function.update ws i₀ (ws i₀ + 1)) br (1 ::ₘ c) hpp hqq hpq withQ := by
  rcases h with ⟨x, y, z, g₁, g₂, uP, uQ, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns_g,
    hcpp, hcqq, hcpq, huP, hdisj, huQ⟩
  rcases lift_opW hxyz htr (uP i₀) with
    ⟨hxyz', htr', hfx', hfy', hfz', hoLy0, _, hscy0, hy_other, hy_same, _⟩
  set t := swap (uP i₀).succ (0 : Fin (d + 1))
  set ty := swap (y (uP i₀)).succ (0 : Fin (d + 1))
  set x' := ext0 x * ty
  set y' := ext0 y * t
  set z' := ext0 z
  have hsc_x_yu : x.SameCycle g₁ (y (uP i₀)) := (huP i₀).2
  have hox_yu : oL x (y (uP i₀)) = p := (oL_of_sameCycle hsc_x_yu).symm.trans hg₁
  have hfx'_eq : fullCycleType x' = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d + 1 - (p + 1) - q) 1 := by
    rw [hox_yu, hfx] at hfx'
    rw [show d + 1 - (p + 1) - q = d - p - q by omega]
    exact add_right_cancel (b := {p}) (by
      dsimp only [x', ty]; simp only [← Multiset.singleton_add] at hfx' ⊢; rw [hfx']; ac_rfl)
  have hfy'_eq : fullCycleType y' = (List.ofFn (Function.update ws i₀ (ws i₀ + 1)) : Multiset ℕ) + br := by
    have h1 := ofFn_update_add ws i₀ 1
    rw [(huP i₀).1, hfy] at hfy'
    exact add_right_cancel (b := {ws i₀}) (by
      dsimp only [y', t]; rw [hfy']
      rw [show (List.ofFn (Function.update ws i₀ (ws i₀ + 1)) : Multiset ℕ) + br + {ws i₀} =
        ((List.ofFn (Function.update ws i₀ (ws i₀ + 1)) : Multiset ℕ) + {ws i₀}) + br by ac_rfl, h1]
      ac_rfl)
  have hfz'_eq : fullCycleType z' = 1 ::ₘ c := by
    rw [hfz', hfz]; simp only [← Multiset.singleton_add]; ac_rfl
  -- Exact x'-cycle behavior of ext0 x * swap (y (uP i₀)).succ 0:
  have hns_x0 : ¬ (ext0 x).SameCycle (y (uP i₀)).succ (0 : Fin (d + 1)) :=
    ext0_not_sameCycle_zero x (y (uP i₀))
  have hx'_sc : ∀ e : Fin d, x'.SameCycle (y (uP i₀)).succ e.succ ↔ x.SameCycle (y (uP i₀)) e := by
    intro e; constructor
    · intro hsc
      have horb := orbSet_mul_swap_left (ext0 x) hns_x0
      have he_mem : e.succ ∈ orbSet x' (y (uP i₀)).succ := mem_orbSet.mpr hsc
      rw [show x' = ext0 x * swap (y (uP i₀)).succ 0 from rfl, horb, Finset.mem_union] at he_mem
      rcases he_mem with h1 | h2
      · exact (ext0_sameCycle_succ x _ _).mp (mem_orbSet.mp h1)
      · exfalso
        have h0 : (ext0 x).SameCycle 0 e.succ := mem_orbSet.mp h2
        exact (arc_not_sameCycle_of_fix (ext0_zero x) (Fin.succ_ne_zero e).symm) h0
    · intro hsc
      have horb := orbSet_mul_swap_left (ext0 x) hns_x0
      have h1 : e.succ ∈ orbSet (ext0 x) (y (uP i₀)).succ :=
        mem_orbSet.mpr ((ext0_sameCycle_succ x _ _).mpr hsc)
      exact mem_orbSet.mp (by rw [show x' = ext0 x * swap (y (uP i₀)).succ 0 from rfl, horb]; exact Finset.mem_union_left _ h1)
  have hx'_sc_0 : x'.SameCycle (y (uP i₀)).succ 0 := by
    have horb := orbSet_mul_swap_left (ext0 x) hns_x0
    exact mem_orbSet.mp (by
      rw [show x' = ext0 x * swap (y (uP i₀)).succ 0 from rfl, horb]
      exact Finset.mem_union_right _ (mem_orbSet.mpr (Perm.SameCycle.refl _ 0)))
  have hx'_sc_other : ∀ e₁ e₂ : Fin d, ¬ x.SameCycle (y (uP i₀)) e₁ →
      (x'.SameCycle e₁.succ e₂.succ ↔ x.SameCycle e₁ e₂) := by
    intro e₁ e₂ hne
    have hpow : ∀ m : ℤ, (x' ^ m) e₁.succ = ((x ^ m) e₁).succ := by
      intro m; induction m using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        rw [zpow_add_one_apply, ih, zpow_add_one_apply]
        have hne' : (x ^ (m : ℤ)) e₁ ≠ y (uP i₀) := fun h => hne (Perm.SameCycle.symm ⟨m, h⟩)
        dsimp only [x', ty]; rw [Perm.mul_apply,
          swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne') (Fin.succ_ne_zero _), ext0_succ]
      | pred m ih =>
        rw [zpow_sub_one_apply, ih, zpow_sub_one_apply]
        have hne' : x⁻¹ ((x ^ (-(m : ℤ))) e₁) ≠ y (uP i₀) := fun h =>
          hne (Perm.SameCycle.symm ⟨-(m : ℤ) - 1, by rw [zpow_sub_one_apply]; exact h⟩)
        apply x'.injective; rw [perm_apply_inv]
        dsimp only [x', ty]; rw [Perm.mul_apply,
          swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne') (Fin.succ_ne_zero _), ext0_succ, perm_apply_inv]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, Fin.succ_injective _ ((hpow m).symm.trans hm)⟩
    · rintro ⟨m, hm⟩; exact ⟨m, (hpow m).trans (congrArg Fin.succ hm)⟩
  have hx'_sc_g1 : ∀ e : Fin d, x'.SameCycle g₁.succ e.succ ↔ x.SameCycle g₁ e := fun e => by
    have h1 : x'.SameCycle (y (uP i₀)).succ g₁.succ := (hx'_sc g₁).mpr hsc_x_yu.symm
    constructor
    · intro h; exact hsc_x_yu.trans ((hx'_sc e).mp (h1.trans h))
    · intro h; exact h1.symm.trans ((hx'_sc e).mpr (hsc_x_yu.symm.trans h))
  have hx'_sc_g2 : ∀ e : Fin d, x'.SameCycle g₂.succ e.succ ↔ x.SameCycle g₂ e := fun e =>
    hx'_sc_other g₂ e (fun h => hns_g (hsc_x_yu.trans h))
  have hoL_g1 : oL x' g₁.succ = p + 1 := by
    have h1 : x'.SameCycle (y (uP i₀)).succ g₁.succ := (hx'_sc g₁).mpr hsc_x_yu.symm
    rw [← oL_of_sameCycle h1]
    have horb := orbSet_mul_swap_left (ext0 x) hns_x0
    rw [oL, show x' = ext0 x * swap (y (uP i₀)).succ 0 from rfl, horb, Finset.card_union_of_disjoint]
    · have h0 : orbSet (ext0 x) (0 : Fin (d + 1)) = {0} := orbSet_eq_singleton (ext0_zero x)
      rw [h0, Finset.card_singleton]; change oL (ext0 x) (y (uP i₀)).succ + 1 = p + 1
      rw [ext0_oL_succ, hox_yu]
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      exact hns_x0 ((mem_orbSet.mp hw1).trans (mem_orbSet.mp hw2).symm)
  have hoL_g2 : oL x' g₂.succ = q := by
    have hne : ¬ x.SameCycle (y (uP i₀)) g₂ := fun h => hns_g (hsc_x_yu.trans h)
    have horb : orbSet x' g₂.succ = (orbSet x g₂).image Fin.succ := by
      refine Finset.ext fun w => ?_
      simp only [mem_orbSet, Finset.mem_image]
      refine Fin.cases ?_ ?_ w
      · constructor
        · intro hsc
          have h1 := ((hx'_sc g₂).mp (hx'_sc_0.trans hsc.symm))
          exact absurd h1 hne
        · rintro ⟨e, _, heq⟩; exact absurd heq (Fin.succ_ne_zero e)
      · intro e; constructor
        · intro hsc; exact ⟨e, (hx'_sc_g2 e).mp hsc, rfl⟩
        · rintro ⟨e', he', heq⟩; rw [← Fin.succ_injective _ heq]; exact (hx'_sc_g2 e').mpr he'
    rw [oL, horb, Finset.card_image_of_injective _ (Fin.succ_injective _)]; exact hg₂
  have hns_g' : ¬ x'.SameCycle g₁.succ g₂.succ := fun h => hns_g ((hx'_sc_g1 g₂).mp h)
  have hy'_0 : y' 0 = (y (uP i₀)).succ := by
    dsimp only [y', t]; rw [Perm.mul_apply, swap_apply_right, ext0_succ]
  have hy'_ui0 : y' (uP i₀).succ = 0 := by
    dsimp only [y', t]; rw [Perm.mul_apply, swap_apply_left, ext0_zero]
  have hy'_ne : ∀ e : Fin d, e ≠ uP i₀ → y' e.succ = (y e).succ := fun e he => by
    dsimp only [y', t]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne he) (Fin.succ_ne_zero _), ext0_succ]
  -- Pick uP' i = if i = i₀ then 0 else (uP i).succ!
  let uP' : Fin n → Fin (d + 1) := fun i => if i = i₀ then 0 else (uP i).succ
  let uQ' : Fin n → Fin (d + 1) := fun i =>
    if uQ i = uP i₀ then (uP i₀).succ else (uQ i).succ
  refine ⟨x', y', z', g₁.succ, g₂.succ, uP', uQ', hxyz', htr', hfx'_eq, hfy'_eq, hfz'_eq,
    hoL_g1, hoL_g2, hns_g', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpp_t
    rcases hcpp hpp_t with ⟨u, hyu_ne, hsc1, hsc2⟩
    by_cases hu : u = uP i₀
    · subst hu
      refine ⟨0, ?_, (hx'_sc_g1 (y (uP i₀))).mpr hsc_x_yu |>.trans hx'_sc_0, ?_⟩
      · rw [hy'_0]; exact Fin.succ_ne_zero _
      · rw [hy'_0]; exact (hx'_sc_g1 _).mpr hsc_x_yu
    · exact ⟨u.succ, by rw [hy'_ne u hu]; exact Fin.succ_injective _ |>.ne hyu_ne,
        (hx'_sc_g1 u).mpr hsc1, by rw [hy'_ne u hu]; exact (hx'_sc_g1 _).mpr hsc2⟩
  · intro hqq_t
    rcases hcqq hqq_t with ⟨u, hyu_ne, hsc1, hsc2⟩
    have hu : u ≠ uP i₀ := fun h => by subst h; exact hns_g (hsc_x_yu.trans hsc2.symm)
    exact ⟨u.succ, by rw [hy'_ne u hu]; exact Fin.succ_injective _ |>.ne hyu_ne,
      (hx'_sc_g2 u).mpr hsc1, by rw [hy'_ne u hu]; exact (hx'_sc_g2 _).mpr hsc2⟩
  · intro hpq_t
    rcases hcpq hpq_t with ⟨u, hyu_ne, hsc1, hsc2⟩
    have hu : u ≠ uP i₀ := fun h => by subst h; exact hns_g (hsc_x_yu.trans hsc2.symm)
    exact ⟨u.succ, by rw [hy'_ne u hu]; exact Fin.succ_injective _ |>.ne hyu_ne,
      (hx'_sc_g1 u).mpr hsc1, by rw [hy'_ne u hu]; exact (hx'_sc_g2 _).mpr hsc2⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [uP', ↓reduceIte, Function.update_self]
      exact ⟨hoLy0.trans (congrArg (· + 1) (huP i).1), by rw [hy'_0]; exact (hx'_sc_g1 _).mpr hsc_x_yu⟩
    · simp only [uP', hi, ↓reduceIte, Function.update_of_ne hi]
      have hns_i := hdisj i₀ i (Ne.symm hi)
      have hne_i : uP i ≠ uP i₀ := fun h => hns_i (h ▸ Perm.SameCycle.refl y _)
      exact ⟨(hy_other (uP i) hns_i).1.trans (huP i).1,
        by rw [hy'_ne _ hne_i]; exact (hx'_sc_g1 _).mpr (huP i).2⟩
  · intro i j hij
    by_cases hi : i = i₀
    · subst hi; simp only [uP', ↓reduceIte, show j ≠ i from Ne.symm hij]
      exact fun h => (hy_other (uP j) (hdisj i j hij)).2 (hscy0.trans h)
    · by_cases hj : j = i₀
      · subst hj; simp only [uP', hi, ↓reduceIte]
        exact fun h => (hy_other (uP i) (hdisj j i (Ne.symm hij))).2 (hscy0.trans h.symm)
      · simp only [uP', hi, hj, ↓reduceIte]
        have hns_i := hdisj i₀ i (Ne.symm hi)
        have hns_j := hdisj i₀ j (Ne.symm hj)
        intro hsc
        -- Neither (uP i).succ nor (uP j).succ is in (uP i₀).succ's y'-cycle, so y' agrees with ext0 y!
        have hpow : ∀ m : ℤ, (y' ^ m) (uP i).succ = ((y ^ m) (uP i)).succ := by
          intro m; induction m using Int.induction_on with
          | zero => rfl
          | succ m ih =>
            rw [zpow_add_one_apply, ih, zpow_add_one_apply]
            have hne' : (y ^ (m : ℤ)) (uP i) ≠ uP i₀ := fun h => hns_i (Perm.SameCycle.symm ⟨m, h⟩)
            exact hy'_ne _ hne'
          | pred m ih =>
            rw [zpow_sub_one_apply, ih, zpow_sub_one_apply]
            have hne' : y⁻¹ ((y ^ (-(m : ℤ))) (uP i)) ≠ uP i₀ := fun h =>
              hns_i (Perm.SameCycle.symm ⟨-(m : ℤ) - 1, by rw [zpow_sub_one_apply]; exact h⟩)
            apply y'.injective; rw [perm_apply_inv, hy'_ne _ hne', perm_apply_inv]
        rcases hsc with ⟨m, hm⟩
        exact hdisj i j hij ⟨m, Fin.succ_injective _ ((hpow m).symm.trans hm)⟩
  · intro hwq i
    rcases huQ hwq i with ⟨hsc_q, hxq⟩
    have hne_q : uQ i ≠ uP i₀ := fun h => by
      rw [h] at hxq; exact hns_g (hsc_x_yu.trans hxq.symm)
    simp only [uQ', hne_q, ↓reduceIte]
    refine ⟨?_, by rw [hy'_ne _ hne_q]; exact (hx'_sc_g2 _).mpr hxq⟩
    by_cases hi : i = i₀
    · subst hi; simp only [uP', ↓reduceIte]
      exact hscy0.symm.trans (hy_same (uQ i) hsc_q).2
    · simp only [uP', hi, ↓reduceIte]
      have hns_i := hdisj i₀ i (Ne.symm hi)
      have hpow : ∀ m : ℤ, (y' ^ m) (uP i).succ = ((y ^ m) (uP i)).succ := by
        intro m; induction m using Int.induction_on with
        | zero => rfl
        | succ m ih =>
          rw [zpow_add_one_apply, ih, zpow_add_one_apply]
          exact hy'_ne _ (fun h => hns_i (Perm.SameCycle.symm ⟨m, h⟩))
        | pred m ih =>
          rw [zpow_sub_one_apply, ih, zpow_sub_one_apply]
          apply y'.injective; rw [perm_apply_inv,
            hy'_ne _ (fun h => hns_i (Perm.SameCycle.symm ⟨-(m : ℤ) - 1, by rw [zpow_sub_one_apply]; exact h⟩)),
            perm_apply_inv]
      rcases hsc_q with ⟨m, hm⟩
      exact ⟨m, (hpow m).trans (congrArg Fin.succ hm)⟩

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
private lemma r2_seed_opB_at_zfix {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq withQ : Bool} (hpq_le : p + q ≤ d)
    (x y z : Perm (Fin d)) (g₁ g₂ z0 : Fin d) (uP uQ : Fin n → Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1)
    (hfy : fullCycleType y = (List.ofFn ws : Multiset ℕ) + br)
    (hfz : fullCycleType z = 1 ::ₘ c)
    (hg₁ : oL x g₁ = p) (hg₂ : oL x g₂ = q) (hns : ¬ x.SameCycle g₁ g₂)
    (hcpp : hpp = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₁ (y u))
    (hcqq : hqq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₂ u ∧ x.SameCycle g₂ (y u))
    (hcpq : hpq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₂ (y u))
    (huP : ∀ i : Fin n, oL y (uP i) = ws i ∧ x.SameCycle g₁ (y (uP i)))
    (hdisj : ∀ i j : Fin n, i ≠ j → ¬ y.SameCycle (uP i) (uP j))
    (huQ : withQ = true → ∀ i : Fin n, y.SameCycle (uP i) (uQ i) ∧ x.SameCycle g₂ (y (uQ i)))
    (hz0_fix : z z0 = z0) (hz0_x : x.SameCycle g₁ z0) :
    HasR2Seed n (d + 1) (p + 1) q ws (1 ::ₘ br) (2 ::ₘ c) hpp hqq hpq withQ := by
  set t := swap z0.succ (0 : Fin (d + 1))
  set x' := t * ext0 x
  set y' := ext0 y
  set z' := ext0 z * t
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * (ext0 x * ext0 y * ext0 z) * t := by dsimp only [x', y', z']; group
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one, swap_mul_self]
  have hns_x0 : ¬ (ext0 x).SameCycle z0.succ (0 : Fin (d + 1)) := ext0_not_sameCycle_zero x z0
  have hns_z0 : ¬ (ext0 z).SameCycle z0.succ (0 : Fin (d + 1)) := ext0_not_sameCycle_zero z z0
  have hox_z0 : oL x z0 = p := (oL_of_sameCycle hz0_x).symm.trans hg₁
  have hfx' : fullCycleType x' = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d + 1 - (p + 1) - q) 1 := by
    have hm := fullCycleType_swap_mul (ext0 x) hns_x0
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero, hox_z0, hfx] at hm
    rw [show d + 1 - (p + 1) - q = d - p - q by omega]
    exact add_right_cancel (b := {p, 1}) (by
      dsimp only [x']; rw [hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
  have hfy' : fullCycleType y' = (List.ofFn ws : Multiset ℕ) + (1 ::ₘ br) := by
    dsimp only [y']; rw [ext0_fullCycleType, hfy]
    simp only [← Multiset.singleton_add]; ac_rfl
  have hfz' : fullCycleType z' = 2 ::ₘ c := by
    have hm := fullCycleType_mul_swap (ext0 z) hns_z0
    have hoz0 : oL z z0 = 1 := (oL_eq_one_iff z z0).mpr hz0_fix
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero, hoz0, hfz] at hm
    exact add_right_cancel (b := {1, 1}) (by
      dsimp only [z']; rw [hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
  have hinv : x'⁻¹ = ext0 x⁻¹ * t := by simp [x', t, mul_inv_rev, ext0_inv]
  have hx'_sc_succ : ∀ a b : Fin d, x'.SameCycle a.succ b.succ ↔ x.SameCycle a b := by
    intro a b
    rw [← Perm.sameCycle_inv, hinv, sameCycle_mul_swap_zero_iff x⁻¹ z0 a b, Perm.sameCycle_inv]
  have hx'_sc_0 : x'.SameCycle z0.succ (0 : Fin (d + 1)) := by
    rw [← Perm.sameCycle_inv, hinv]
    have hns_i : ¬ (ext0 x⁻¹).SameCycle z0.succ (0 : Fin (d + 1)) := ext0_not_sameCycle_zero x⁻¹ z0
    exact (sameCycle_mul_swap (ext0 x⁻¹) hns_i 0).mpr (Or.inr (Perm.SameCycle.refl _ 0))
  have hoL_g1 : oL x' g₁.succ = p + 1 := by
    rw [← oL_inv, hinv]
    have hsc1 : (ext0 x⁻¹ * t).SameCycle g₁.succ z0.succ :=
      (sameCycle_mul_swap_zero_iff x⁻¹ z0 g₁ z0).mpr ((sameCycle_inv_iff x g₁ z0).mpr hz0_x)
    rw [oL_of_sameCycle hsc1, oL_mul_swap_left (ext0 x⁻¹) (ext0_not_sameCycle_zero x⁻¹ z0),
      ext0_oL_succ, ext0_oL_zero, oL_inv, hox_z0]
  have hoL_g2 : oL x' g₂.succ = q := by
    rw [← oL_inv, hinv]
    have h1 : ¬ (ext0 x⁻¹).SameCycle z0.succ g₂.succ := fun hc =>
      hns (hz0_x.trans ((sameCycle_inv_iff x z0 g₂).mp ((ext0_sameCycle_succ x⁻¹ z0 g₂).mp hc)))
    have h2 : ¬ (ext0 x⁻¹).SameCycle (0 : Fin (d + 1)) g₂.succ := fun hc =>
      ext0_not_sameCycle_zero x⁻¹ g₂ hc.symm
    rw [oL_mul_swap_other (ext0 x⁻¹) h1 h2, ext0_oL_succ, oL_inv, hg₂]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_xy hxyz']; rw [transitive_iff_xy hxyz] at htr
    set H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d + 1))))
    have hx'H : x' ∈ H := Subgroup.subset_closure (by simp)
    have hy'H : y' ∈ H := Subgroup.subset_closure (by simp)
    have hreach_succ : ∀ a b : Fin d, ∃ g ∈ H, g a.succ = b.succ := by
      intro a b
      rcases htr a b with ⟨g0, hg0, rfl⟩
      refine Subgroup.closure_induction
        (p := fun g _ => ∀ e : Fin d, ∃ h ∈ H, h e.succ = (g e).succ) ?_ ?_ ?_ ?_ hg0 a
      · intro s hs e; rcases hs with hs | hs
        · rw [hs]
          rcases (hx'_sc_succ e (x e)).mpr ⟨1, by simp⟩ with ⟨m, hm⟩
          exact ⟨x' ^ m, H.zpow_mem hx'H m, hm⟩
        · rw [hs]
          exact ⟨y', hy'H, by simp [y', ext0_succ]⟩
      · intro e; exact ⟨1, H.one_mem, rfl⟩
      · intro g1 g2 _ _ ih1 ih2 e
        rcases ih2 e with ⟨h2, hh2, h2e⟩
        rcases ih1 (g2 e) with ⟨h1, hh1, h1e⟩
        exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp [Perm.mul_apply, h2e, h1e]⟩
      · intro g1 _ ih e
        rcases ih (g1⁻¹ e) with ⟨h1, hh1, h1e⟩
        rw [perm_apply_inv] at h1e
        exact ⟨h1⁻¹, H.inv_mem hh1, h1.injective (by rw [perm_apply_inv]; exact h1e.symm)⟩
    have hreach_all : ∀ w : Fin (d + 1), ∃ g ∈ H, g z0.succ = w := fun w =>
      Fin.cases (by rcases hx'_sc_0 with ⟨m, hm⟩; exact ⟨x' ^ m, H.zpow_mem hx'H m, hm⟩)
        (fun e => hreach_succ z0 e) w
    intro a b
    rcases hreach_all a with ⟨ga, hga, rfl⟩
    rcases hreach_all b with ⟨gb, hgb, rfl⟩
    exact ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), by simp [Perm.mul_apply]⟩
  refine ⟨x', y', z', g₁.succ, g₂.succ, fun i => (uP i).succ, fun i => (uQ i).succ,
    hxyz', htr', hfx', hfy', hfz', hoL_g1, hoL_g2, fun hc => hns ((hx'_sc_succ g₁ g₂).mp hc),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp'; rcases hcpp hp' with ⟨u, hne, h1, h2⟩
    exact ⟨u.succ, by simp only [y', ext0_succ]; exact Fin.succ_injective _ |>.ne hne,
      (hx'_sc_succ g₁ u).mpr h1, by simp only [y', ext0_succ]; exact (hx'_sc_succ g₁ (y u)).mpr h2⟩
  · intro hq'; rcases hcqq hq' with ⟨u, hne, h1, h2⟩
    exact ⟨u.succ, by simp only [y', ext0_succ]; exact Fin.succ_injective _ |>.ne hne,
      (hx'_sc_succ g₂ u).mpr h1, by simp only [y', ext0_succ]; exact (hx'_sc_succ g₂ (y u)).mpr h2⟩
  · intro hpq'; rcases hcpq hpq' with ⟨u, hne, h1, h2⟩
    exact ⟨u.succ, by simp only [y', ext0_succ]; exact Fin.succ_injective _ |>.ne hne,
      (hx'_sc_succ g₁ u).mpr h1, by simp only [y', ext0_succ]; exact (hx'_sc_succ g₂ (y u)).mpr h2⟩
  · intro i
    exact ⟨by simp only [y', ext0_oL_succ]; exact (huP i).1,
      by simp only [y', ext0_succ]; exact (hx'_sc_succ g₁ (y (uP i))).mpr (huP i).2⟩
  · intro i j hij
    exact fun hc => hdisj i j hij ((ext0_sameCycle_succ y (uP i) (uP j)).mp hc)
  · intro hwq i
    rcases huQ hwq i with ⟨h1, h2⟩
    exact ⟨(ext0_sameCycle_succ y (uP i) (uQ i)).mpr h1,
      by simp only [y', ext0_succ]; exact (hx'_sc_succ g₂ (y (uQ i))).mpr h2⟩

/-- Single `opWB` step on tracked cycle `i₀` along `P`: raises `d += 2, p += 2, ws i₀ += 1`,
    adds `{1}` to `br` and `{2}` to `c`, preserving `HasR2Seed`. -/
private lemma r2_seed_opWB_P {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq withQ : Bool} (hpq_le : p + q ≤ d) (i₀ : Fin n)
    (h : HasR2Seed n d p q ws br c hpp hqq hpq withQ) :
    HasR2Seed n (d + 2) (p + 2) q (Function.update ws i₀ (ws i₀ + 1)) (1 ::ₘ br) (2 ::ₘ c)
      hpp hqq hpq withQ := by
  rcases h with ⟨x, y, z, g₁, g₂, uP, uQ, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns_g,
    hcpp, hcqq, hcpq, huP, hdisj, huQ⟩
  set u := uP i₀
  have hsc_x_yu : x.SameCycle g₁ (y u) := (huP i₀).2
  have hox_yu : oL x (y u) = p := (oL_of_sameCycle hsc_x_yu).symm.trans hg₁
  have hW := lift_opW hxyz htr u
  set t1 := swap u.succ (0 : Fin (d + 1))
  set ty1 := swap (y u).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, hy1_other, hy1_same, _⟩
  have hfx1_eq : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d + 1 - (p + 1) - q) 1 := by
    rw [hox_yu, hfx] at hfx1
    rw [show d + 1 - (p + 1) - q = d - p - q by omega]
    exact add_right_cancel (b := {p}) (by rw [hfx1]; simp only [← Multiset.singleton_add]; ac_rfl)
  have hfy1_eq : fullCycleType y1 = (List.ofFn (Function.update ws i₀ (ws i₀ + 1)) : Multiset ℕ) + br := by
    have hupd := ofFn_update_add ws i₀ 1
    rw [(huP i₀).1, hfy] at hfy1
    exact add_right_cancel (b := {ws i₀}) (by
      rw [hfy1]
      calc (List.ofFn ws : Multiset ℕ) + br + {ws i₀ + 1}
          = ((List.ofFn ws : Multiset ℕ) + {ws i₀ + 1}) + br := by ac_rfl
        _ = ((List.ofFn (Function.update ws i₀ (ws i₀ + 1)) : Multiset ℕ) + {ws i₀}) + br := by rw [← hupd]
        _ = (List.ofFn (Function.update ws i₀ (ws i₀ + 1)) : Multiset ℕ) + br + {ws i₀} := by ac_rfl)
  have hfz1_eq : fullCycleType z1 = 1 ::ₘ c := by rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  have hsc_x1 : ∀ a b : Fin d, x1.SameCycle a.succ b.succ ↔ x.SameCycle a b :=
    fun a b => sameCycle_mul_swap_zero_iff x (y u) a b
  have hsc_x1_0 : x1.SameCycle g₁.succ 0 :=
    ((hsc_x1 g₁ (y u)).mpr hsc_x_yu).trans
      ((sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y u)) 0).mpr (Or.inr (Perm.SameCycle.refl _ 0)))
  have hoL_x1_g1 : oL x1 g₁.succ = p + 1 := by
    rw [oL_of_sameCycle ((hsc_x1 g₁ (y u)).mpr hsc_x_yu),
      oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)), ext0_oL_succ, ext0_oL_zero, hox_yu]
  have hoL_x1_g2 : oL x1 g₂.succ = q := by
    have h1 : ¬ (ext0 x).SameCycle (y u).succ g₂.succ := fun hc =>
      hns_g (hsc_x_yu.trans ((ext0_sameCycle_succ x (y u) g₂).mp hc))
    have h2 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) g₂.succ := fun hc =>
      ext0_not_sameCycle_zero x g₂ hc.symm
    rw [oL_mul_swap_other (ext0 x) h1 h2, ext0_oL_succ, hg₂]
  have hy1_0_val : y1 0 = (y u).succ := by simp [y1, t1, ext0_succ]
  have hy1_ne : ∀ e : Fin d, e ≠ u → y1 e.succ = (y e).succ := fun e he => by
    simp only [y1, Perm.mul_apply, t1,
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne he) (Fin.succ_ne_zero _), ext0_succ]
  let uP1 : Fin n → Fin (d + 1) := fun i => if i = i₀ then 0 else (uP i).succ
  let uQ1 : Fin n → Fin (d + 1) := fun i => (uQ i).succ
  have h1 := r2_seed_opB_at_zfix (d := d + 1) (p := p + 1) (q := q)
    (ws := Function.update ws i₀ (ws i₀ + 1)) (br := br) (c := c)
    (hpp := hpp) (hqq := hqq) (hpq := hpq) (withQ := withQ) (by omega)
    x1 y1 z1 g₁.succ g₂.succ 0 uP1 uQ1
    hxyz1 htr1 hfx1_eq hfy1_eq hfz1_eq hoL_x1_g1 hoL_x1_g2
    (fun hc => hns_g ((hsc_x1 g₁ g₂).mp hc))
    (by
      intro hp'; rcases hcpp hp' with ⟨e, he_ne, he1, he2⟩
      by_cases heu : e = u
      · subst heu
        exact ⟨0, by rw [hy1_0_val]; exact Fin.succ_ne_zero _, hsc_x1_0,
          by rw [hy1_0_val]; exact (hsc_x1 g₁ (y u)).mpr hsc_x_yu⟩
      · exact ⟨e.succ, by rw [hy1_ne e heu]; exact Fin.succ_injective _ |>.ne he_ne,
          (hsc_x1 g₁ e).mpr he1, by rw [hy1_ne e heu]; exact (hsc_x1 g₁ (y e)).mpr he2⟩)
    (by
      intro hq'; rcases hcqq hq' with ⟨e, he_ne, he1, he2⟩
      have heu : e ≠ u := fun h => hns_g (hsc_x_yu.trans (h ▸ he2.symm))
      exact ⟨e.succ, by rw [hy1_ne e heu]; exact Fin.succ_injective _ |>.ne he_ne,
        (hsc_x1 g₂ e).mpr he1, by rw [hy1_ne e heu]; exact (hsc_x1 g₂ (y e)).mpr he2⟩)
    (by
      intro hpq'; rcases hcpq hpq' with ⟨e, he_ne, he1, he2⟩
      have heu : e ≠ u := fun h => hns_g (hsc_x_yu.trans (h ▸ he2.symm))
      exact ⟨e.succ, by rw [hy1_ne e heu]; exact Fin.succ_injective _ |>.ne he_ne,
        (hsc_x1 g₁ e).mpr he1, by rw [hy1_ne e heu]; exact (hsc_x1 g₂ (y e)).mpr he2⟩)
    (by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp only [uP1, ↓reduceIte, Function.update_self]
        exact ⟨hy1_0.trans (congrArg (· + 1) (huP i).1),
          by rw [hy1_0_val]; exact (hsc_x1 g₁ (y u)).mpr hsc_x_yu⟩
      · simp only [uP1, hi, ↓reduceIte, Function.update_of_ne hi]
        have hns_i := hdisj i₀ i (Ne.symm hi)
        have hne_i : uP i ≠ u := fun h => hns_i (h ▸ Perm.SameCycle.refl y _)
        exact ⟨(hy1_other (uP i) hns_i).1.trans (huP i).1,
          by rw [hy1_ne _ hne_i]; exact (hsc_x1 g₁ (y (uP i))).mpr (huP i).2⟩)
    (by
      intro i j hij
      by_cases hi : i = i₀
      · subst hi; simp only [uP1, ↓reduceIte, show j ≠ i from Ne.symm hij]
        exact fun h => (hy1_other (uP j) (hdisj i j hij)).2 (hy1_sc0.trans h)
      · by_cases hj : j = i₀
        · subst hj; simp only [uP1, hi, ↓reduceIte]
          exact fun h => (hy1_other (uP i) (hdisj j i (Ne.symm hij))).2 (hy1_sc0.trans h.symm)
        · simp only [uP1, hi, hj, ↓reduceIte]
          exact fun hc => hdisj i j hij ((sameCycle_mul_swap_zero_iff y u (uP i) (uP j)).mp hc))
    (by
      intro hwq i
      rcases huQ hwq i with ⟨hsc_q, hxq⟩
      have hne_q : uQ i ≠ u := fun h => by rw [h] at hxq; exact hns_g (hsc_x_yu.trans hxq.symm)
      refine ⟨?_, by rw [hy1_ne _ hne_q]; exact (hsc_x1 g₂ (y (uQ i))).mpr hxq⟩
      by_cases hi : i = i₀
      · subst hi; simp only [uP1, uQ1, ↓reduceIte]
        exact hy1_sc0.symm.trans (hy1_same (uQ i) hsc_q).2
      · simp only [uP1, uQ1, hi, ↓reduceIte]
        exact (sameCycle_mul_swap_zero_iff y u (uP i) (uQ i)).mpr hsc_q)
    (by simp [z1, ext0_zero]) hsc_x1_0
  simpa only [show d + 1 + 1 = d + 2 by omega, show p + 1 + 1 = p + 2 by omega] using h1

/-- Iterate `r2_seed_opW_P` `t` times on tracked cycle `i₀`. -/
private lemma r2_seed_opW_P_iter (t : ℕ) :
    ∀ {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ} {hpp hqq hpq withQ : Bool},
    p + q ≤ d → ∀ (i₀ : Fin n),
    HasR2Seed n d p q ws br c hpp hqq hpq withQ →
    HasR2Seed n (d + t) (p + t) q (Function.update ws i₀ (ws i₀ + t)) br
      (Multiset.replicate t 1 + c) hpp hqq hpq withQ := by
  induction t with
  | zero =>
    intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
    have hu : Function.update ws i₀ (ws i₀ + 0) = ws := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    simpa [hu] using h
  | succ t ih =>
    intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
    have h1 := r2_seed_opW_P (by omega) i₀ (ih hpq_le i₀ h)
    have hu : Function.update (Function.update ws i₀ (ws i₀ + t)) i₀
        (Function.update ws i₀ (ws i₀ + t) i₀ + 1) = Function.update ws i₀ (ws i₀ + (t + 1)) := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp; omega
      · simp [hj]
    have hc : 1 ::ₘ (Multiset.replicate t 1 + c) = Multiset.replicate (t + 1) 1 + c := by
      rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; ac_rfl
    rw [hu, hc] at h1
    simpa only [show d + t + 1 = d + (t + 1) by omega, show p + t + 1 = p + (t + 1) by omega] using h1

private lemma r2_seed_opW_Q_iter (t : ℕ) {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq : Bool} (hpq_le : p + q ≤ d) (i₀ : Fin n)
    (h : HasR2Seed n d p q ws br c hpp hqq hpq true) :
    HasR2Seed n (d + t) p (q + t) (Function.update ws i₀ (ws i₀ + t)) br
      (Multiset.replicate t 1 + c) hpp hqq hpq true :=
  r2_seed_symm (r2_seed_opW_P_iter t (by omega) i₀ (r2_seed_symm h))

/-- Iterate `r2_seed_opWB_P` `t` times on tracked cycle `i₀`. -/
private lemma r2_seed_opWB_P_iter (t : ℕ) :
    ∀ {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ} {hpp hqq hpq withQ : Bool},
    p + q ≤ d → ∀ (i₀ : Fin n),
    HasR2Seed n d p q ws br c hpp hqq hpq withQ →
    HasR2Seed n (d + 2 * t) (p + 2 * t) q (Function.update ws i₀ (ws i₀ + t))
      (Multiset.replicate t 1 + br) (Multiset.replicate t 2 + c) hpp hqq hpq withQ := by
  induction t with
  | zero =>
    intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
    have hu : Function.update ws i₀ (ws i₀ + 0) = ws := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    simpa [hu] using h
  | succ t ih =>
    intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
    have h1 := r2_seed_opWB_P (by omega) i₀ (ih hpq_le i₀ h)
    have hu : Function.update (Function.update ws i₀ (ws i₀ + t)) i₀
        (Function.update ws i₀ (ws i₀ + t) i₀ + 1) = Function.update ws i₀ (ws i₀ + (t + 1)) := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp; omega
      · simp [hj]
    have hbr : 1 ::ₘ (Multiset.replicate t 1 + br) = Multiset.replicate (t + 1) 1 + br := by
      rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; ac_rfl
    have hc : 2 ::ₘ (Multiset.replicate t 2 + c) = Multiset.replicate (t + 1) 2 + c := by
      rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; ac_rfl
    rw [hu, hbr, hc] at h1
    simpa only [show d + 2 * t + 2 = d + 2 * (t + 1) by omega,
      show p + 2 * t + 2 = p + 2 * (t + 1) by omega] using h1

private lemma r2_seed_opWB_Q_iter (t : ℕ) {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq : Bool} (hpq_le : p + q ≤ d) (i₀ : Fin n)
    (h : HasR2Seed n d p q ws br c hpp hqq hpq true) :
    HasR2Seed n (d + 2 * t) p (q + 2 * t) (Function.update ws i₀ (ws i₀ + t))
      (Multiset.replicate t 1 + br) (Multiset.replicate t 2 + c) hpp hqq hpq true :=
  r2_seed_symm (r2_seed_opWB_P_iter t (by omega) i₀ (r2_seed_symm h))

/-- Generalized genus-0 block `block_M2m_mr` (`1 ≤ u`, `1 ≤ a ≤ u`, `mP, mQ, rP, rQ`):
    built by lifting `block_M2m u a` via `opW` (`mP, mQ`) and `opWB` (`rP, rQ`). -/
private lemma block_M2m_mr {u a mP mQ rP rQ : ℕ} (ha1 : 1 ≤ a) (hau : a ≤ u) :
    let d0 := 2 * u + (mP + mQ) + 2 * (rP + rQ)
    let r1 := a + mP + 2 * rP
    let r2 := (u + 1 - a) + mQ + 2 * rQ
    ∃ (x₀ y₀ z₀ : Perm (Fin d0)) (a₀ : Fin d0),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = r1 ::ₘ r2 ::ₘ Multiset.replicate (d0 - r1 - r2) 1 ∧
      fullCycleType y₀ = (2 * u + (mP + mQ) + (rP + rQ)) ::ₘ Multiset.replicate (rP + rQ) 1 ∧
      fullCycleType z₀ = Multiset.replicate (u + (rP + rQ)) 2 + Multiset.replicate (mP + mQ) 1 ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r1 ∧ oL x₀ (y₀ a₀) = r2 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀) := by
  intro d0 r1 r2
  rcases block_M2m ha1 hau with ⟨x0, y0, z0, a0, hxyz0, htr0, hfx0, hfy0, hfz0, hne0, hox_a0, hox_ya0, hns0⟩
  have hseed0 : HasR2Seed 1 (2 * u) a (u + 1 - a) ![2 * u] 0 (Multiset.replicate u 2) false false true true := by
    refine ⟨x0, y0, z0, a0, y0 a0, ![y0⁻¹ a0], ![a0], hxyz0, htr0, hfx0,
      by simpa [List.ofFn_succ] using hfy0, hfz0, hox_a0, hox_ya0, hns0,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
      fun _ => ⟨a0, hne0, Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      refine ⟨?_, by simp; exact Perm.SameCycle.refl _ _⟩
      have hmem := oL_mem_fullCycleType y0 (y0⁻¹ a0)
      rw [hfy0, Multiset.mem_singleton] at hmem; exact hmem
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro _ i; fin_cases i
      exact ⟨⟨1, by simp⟩, Perm.SameCycle.refl _ _⟩
  have s1 := r2_seed_opW_P_iter mP (by omega) 0 hseed0
  have s2 := r2_seed_opW_Q_iter mQ (by omega) 0 s1
  have s3 := r2_seed_opWB_P_iter rP (by omega) 0 s2
  have s4 := r2_seed_opWB_Q_iter rQ (by omega) 0 s3
  have hc4 := r2_seed_to_corners s4
  have hc4' : HasR2Corners d0 r1 r2
      ((2 * u + (mP + mQ) + (rP + rQ)) ::ₘ Multiset.replicate (rP + rQ) 1)
      (Multiset.replicate (u + (rP + rQ)) 2 + Multiset.replicate (mP + mQ) 1) false false true := by
    refine hasR2Corners_cast (by dsimp only [d0]; omega) rfl rfl ?_ ?_ hc4
    · simp only [List.ofFn_succ, List.ofFn_zero, Function.update_self, Matrix.cons_val_zero,
        multiset_coe_cons_eq, Multiset.coe_nil, add_zero, Multiset.replicate_add]
      have hw : 2 * u + mP + mQ + rP + rQ = 2 * u + (mP + mQ) + (rP + rQ) := by omega
      rw [hw]; simp only [← Multiset.singleton_add]; ac_rfl
    · rw [show u + (rP + rQ) = rQ + rP + u by omega, show mP + mQ = mQ + mP by omega,
        Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_add]
      ac_rfl
  rcases hc4' with ⟨x, y, z, g1, g2, hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, _, _, hpq⟩
  rcases hpq rfl with ⟨u0, hne, hsc1, hsc2⟩
  exact ⟨x, y, z, u0, hxyz, htr, hfx, hfy, hfz, hne,
    (oL_of_sameCycle hsc1).symm.trans hg1,
    (oL_of_sameCycle hsc2).symm.trans hg2,
    fun hc => hns (hsc1.trans (hc.trans hsc2.symm))⟩

private lemma ofFn_fin2 (f : Fin 2 → ℕ) : (List.ofFn f : Multiset ℕ) = {f 0, f 1} := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]
  rfl

private lemma fin2_val_0 (a b : ℕ) : (![a, b] : Fin 2 → ℕ) 0 = a := rfl

private lemma fin2_val_1 (a b : ℕ) : (![a, b] : Fin 2 → ℕ) 1 = b := rfl

private lemma update_fin2_0 (a b v : ℕ) :
    Function.update (![a, b] : Fin 2 → ℕ) 0 v = ![v, b] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin2_1 (a b v : ℕ) :
    Function.update (![a, b] : Fin 2 → ℕ) 1 v = ![a, v] := by
  ext i; fin_cases i <;> rfl

private lemma ofFn_fin4 (f : Fin 4 → ℕ) : (List.ofFn f : Multiset ℕ) = {f 0, f 1, f 2, f 3} := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]
  rfl

private lemma fin4_val_0 (a b c d : ℕ) : (![a, b, c, d] : Fin 4 → ℕ) 0 = a := rfl

private lemma fin4_val_1 (a b c d : ℕ) : (![a, b, c, d] : Fin 4 → ℕ) 1 = b := rfl

private lemma fin4_val_2 (a b c d : ℕ) : (![a, b, c, d] : Fin 4 → ℕ) 2 = c := rfl

private lemma fin4_val_3 (a b c d : ℕ) : (![a, b, c, d] : Fin 4 → ℕ) 3 = d := rfl

private lemma update_fin4_0 (a b c d v : ℕ) :
    Function.update (![a, b, c, d] : Fin 4 → ℕ) 0 v = ![v, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin4_1 (a b c d v : ℕ) :
    Function.update (![a, b, c, d] : Fin 4 → ℕ) 1 v = ![a, v, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin4_2 (a b c d v : ℕ) :
    Function.update (![a, b, c, d] : Fin 4 → ℕ) 2 v = ![a, b, v, d] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin4_3 (a b c d v : ℕ) :
    Function.update (![a, b, c, d] : Fin 4 → ℕ) 3 v = ![a, b, c, v] := by
  ext i; fin_cases i <;> rfl

private lemma list_sum_mod2_of_even (l : List ℕ) (hl : ∀ x ∈ l, x % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have h1 := hl a List.mem_cons_self
    have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp; omega

private lemma list_sum_mod2_of_odd (l : List ℕ) (hl : ∀ x ∈ l, x % 2 = 1) :
    l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have h1 := hl a List.mem_cons_self
    have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp; omega

private lemma list_two_mul_len_le_sum (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    2 * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have h1 := hl a List.mem_cons_self
    have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp; omega

private lemma pick_r2_of_any {u m0 r0 t : ℕ} (hu1 : 1 ≤ u) (hall : 2 ≤ u ∨ 1 ≤ m0)
    (ht1 : 1 ≤ t) (ht2 : t ≤ u + m0 + 2 * r0) :
    ∃ a mQ rQ : ℕ, 1 ≤ a ∧ a ≤ u ∧ mQ ≤ m0 ∧ rQ ≤ r0 ∧ (u + 1 - a) + mQ + 2 * rQ = t := by
  obtain ⟨rQ, hrQ, hlo, hhi⟩ : ∃ rQ ≤ r0, 2 * rQ ≤ t - 1 ∧ t - 1 - 2 * rQ ≤ (u - 1) + m0 := by
    by_cases h : (t - 1) / 2 ≤ r0
    · exact ⟨(t - 1) / 2, h, by omega, by rcases hall with h' | h' <;> omega⟩
    · exact ⟨r0, le_rfl, by omega, by omega⟩
  obtain ⟨mQ, hmQ, hlo2, hhi2⟩ : ∃ mQ ≤ m0, mQ ≤ t - 1 - 2 * rQ ∧ t - 1 - 2 * rQ - mQ ≤ u - 1 := by
    by_cases h : t - 1 - 2 * rQ ≤ m0
    · exact ⟨t - 1 - 2 * rQ, h, le_rfl, by omega⟩
    · exact ⟨m0, le_rfl, by omega, by omega⟩
  exact ⟨u - (t - 1 - 2 * rQ - mQ), mQ, rQ, by omega, by omega, hmQ, hrQ, by omega⟩

private lemma hit_tWA_m_r {tWA m r S : ℕ} (hpos : 1 ≤ tWA + m) (hS : S ≤ tWA + m + 2 * r) :
    ∃ tQ mQ rQ : ℕ, tQ ≤ tWA ∧ mQ ≤ m ∧ rQ ≤ r ∧ tQ + mQ + 2 * rQ = S := by
  obtain ⟨rQ, hrQ, hlo, hhi⟩ : ∃ rQ ≤ r, 2 * rQ ≤ S ∧ S - 2 * rQ ≤ tWA + m := by
    by_cases h : S / 2 ≤ r
    · exact ⟨S / 2, h, by omega, by omega⟩
    · exact ⟨r, le_rfl, by omega, by omega⟩
  obtain ⟨tQ, htQ, hlo2, hhi2⟩ : ∃ tQ ≤ tWA, tQ ≤ S - 2 * rQ ∧ S - 2 * rQ - tQ ≤ m := by
    by_cases h : S - 2 * rQ ≤ tWA
    · exact ⟨S - 2 * rQ, h, le_rfl, by omega⟩
    · exact ⟨tWA, le_rfl, by omega, by omega⟩
  exact ⟨tQ, S - 2 * rQ - tQ, rQ, htQ, hhi2, hrQ, by omega⟩

private lemma split_sum2 {t1 t2 tQ : ℕ} (h : tQ ≤ t1 + t2) :
    ∃ q1 q2 : ℕ, q1 ≤ t1 ∧ q2 ≤ t2 ∧ q1 + q2 = tQ := by
  by_cases h1 : tQ ≤ t1
  · exact ⟨tQ, 0, h1, Nat.zero_le _, by omega⟩
  · exact ⟨t1, tQ - t1, le_rfl, by omega, by omega⟩

private lemma split_sum4 {t1 t2 t3 t4 tQ : ℕ} (h : tQ ≤ t1 + t2 + t3 + t4) :
    ∃ q1 q2 q3 q4 : ℕ, q1 ≤ t1 ∧ q2 ≤ t2 ∧ q3 ≤ t3 ∧ q4 ≤ t4 ∧ q1 + q2 + q3 + q4 = tQ := by
  obtain ⟨q1, hq1, hle1, hrem1⟩ : ∃ q1 ≤ t1, q1 ≤ tQ ∧ tQ - q1 ≤ t2 + t3 + t4 := by
    by_cases h1 : tQ ≤ t1
    · exact ⟨tQ, h1, le_rfl, by omega⟩
    · exact ⟨t1, le_rfl, by omega, by omega⟩
  obtain ⟨q2, hq2, hle2, hrem2⟩ : ∃ q2 ≤ t2, q2 ≤ tQ - q1 ∧ tQ - q1 - q2 ≤ t3 + t4 := by
    by_cases h2 : tQ - q1 ≤ t2
    · exact ⟨tQ - q1, h2, le_rfl, by omega⟩
    · exact ⟨t2, le_rfl, by omega, by omega⟩
  obtain ⟨q3, hq3, hle3, hrem3⟩ : ∃ q3 ≤ t3, q3 ≤ tQ - q1 - q2 ∧ tQ - q1 - q2 - q3 ≤ t4 := by
    by_cases h3 : tQ - q1 - q2 ≤ t3
    · exact ⟨tQ - q1 - q2, h3, le_rfl, by omega⟩
    · exact ⟨t3, le_rfl, by omega, by omega⟩
  exact ⟨q1, q2, q3, tQ - q1 - q2 - q3, hq1, hq2, hq3, hrem3, by omega⟩

private lemma corners_peel_m2m_mr_pick {cur u m0 r0 q1 : ℕ} (hu1 : 1 ≤ u) (hcur : 6 ≤ cur)
    (hq1a : 3 ≤ q1) (hq1b : q1 + 3 ≤ cur + (u + 1 + m0 + 2 * r0)) :
    ∃ a mQ rQ : ℕ, 1 ≤ a ∧ a ≤ u ∧ mQ ≤ m0 ∧ rQ ≤ r0 ∧
      2 ≤ q1 - ((u + 1 - a) + mQ + 2 * rQ) ∧
      q1 - ((u + 1 - a) + mQ + 2 * rQ) ≤ cur - 2 ∧
      (u + 1 - a) + mQ + 2 * rQ ≤ q1 := by
  by_cases hall : 2 ≤ u ∨ 1 ≤ m0
  · obtain ⟨t, ht1, ht2, ht3, ht4⟩ :
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ u + m0 + 2 * r0 ∧ 2 ≤ q1 - t ∧ q1 - t ≤ cur - 2 := by
      by_cases h : q1 ≤ cur - 1
      · exact ⟨1, le_rfl, by omega, by omega, by omega⟩
      · exact ⟨q1 - (cur - 2), by omega, by omega, by omega, by omega⟩
    rcases pick_r2_of_any hu1 hall ht1 ht2 with ⟨a, mQ, rQ, ha1, hau, hmQ, hrQ, hr2⟩
    exact ⟨a, mQ, rQ, ha1, hau, hmQ, hrQ, by omega, by omega, by omega⟩
  · have hu_eq : u = 1 := by omega
    have hm_eq : m0 = 0 := by omega
    by_cases h : q1 ≤ cur - 1
    · exact ⟨1, 0, 0, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hodd : (q1 - (cur - 2)) % 2 = 1
      · exact ⟨1, 0, (q1 - (cur - 2) - 1) / 2, le_rfl, by omega, by omega, by omega,
          by omega, by omega, by omega⟩
      · exact ⟨1, 0, (q1 - (cur - 2)) / 2, le_rfl, by omega, by omega, by omega,
          by omega, by omega, by omega⟩

/-- Single step attaching `block_M2m_mr (u, m0, r0)` (`1 ≤ u`) onto any full-interval `[2, cur - 2]`
    `HasR2Corners` base (`6 ≤ cur`), preserving full interval coverage `[2, cur + D - 2]`. -/
private lemma corners_peel_m2m_mr_step {d cur u m0 r0 : ℕ} {b0 c0 : Multiset ℕ}
    (hu1 : 1 ≤ u) (hcur : 6 ≤ cur)
    (hbase : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur - 2 → hqq = true) ∧
        HasR2Corners d (cur - q0) q0 b0 c0 hpp hqq true) :
    let D := u + 1 + m0 + 2 * r0
    ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ cur + D - 2 →
      ∃ hpp hqq : Bool, (q1 ≤ 3 → hpp = true) ∧ (cur + D - 3 ≤ q1 → hqq = true) ∧
        HasR2Corners (d + (2 * u + m0 + 2 * r0)) (cur + D - q1) q1
          (b0 + ((2 * u + m0 + r0) ::ₘ Multiset.replicate r0 1))
          (c0 + (Multiset.replicate (u + r0) 2 + Multiset.replicate m0 1)) hpp hqq true := by
  intro D q1 hq1a hq1b
  by_cases hlo : q1 = 2
  · subst hlo
    rcases hbase 2 (by omega) (by omega) with ⟨hpp, hqq, hpp_t, _, hb⟩
    have hpt := hpp_t rfl; subst hpt
    have hblk := block_M2m_mr (u := u) (a := 1) (mP := m0) (mQ := 0) (rP := r0) (rQ := 0) le_rfl hu1
    have hins := insert_block_yz_pp hb hblk
    refine ⟨true, hqq, fun _ => rfl, fun h => by dsimp only [D] at h; omega,
      hasR2Corners_cast (by omega) (by dsimp only [D]; omega) rfl (by simp) (by simp) hins⟩
  · by_cases hhi : q1 = cur + D - 2
    · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp, hqq, _, hqq_t, hb⟩
      have hqt := hqq_t rfl; subst hqt
      have hblk := block_M2m_mr (u := u) (a := 1) (mP := m0) (mQ := 0) (rP := r0) (rQ := 0) le_rfl hu1
      have hins := insert_block_yz_qq hb hblk
      refine ⟨hpp, true, fun h => by omega, fun _ => rfl,
        hasR2Corners_cast (by omega) (by dsimp only [D] at hhi ⊢; omega)
          (by dsimp only [D] at hhi; omega) (by simp) (by simp) hins⟩
    · rcases corners_peel_m2m_mr_pick (m0 := m0) (r0 := r0) (q1 := q1) hu1 hcur (by omega)
          (by dsimp only [D] at hq1b hhi; omega) with
        ⟨a, mQ, rQ, ha1, hau, hmQ, hrQ, hq0a, hq0b, hr2_le⟩
      rcases hbase (q1 - ((u + 1 - a) + mQ + 2 * rQ)) hq0a hq0b with ⟨hpp, hqq, hp1, hp2, hb⟩
      have hblk := block_M2m_mr (u := u) (a := a) (mP := m0 - mQ) (mQ := mQ) (rP := r0 - rQ) (rQ := rQ) ha1 hau
      have hins := insert_block_yz_pq hb hblk
      have hm_eq : m0 - mQ + mQ = m0 := Nat.sub_add_cancel hmQ
      have hr_eq : r0 - rQ + rQ = r0 := Nat.sub_add_cancel hrQ
      refine ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by dsimp only [D] at h; omega),
        hasR2Corners_cast (by omega) (by dsimp only [D]; omega) (by omega)
          (by rw [hm_eq, hr_eq]) (by rw [hm_eq, hr_eq]) hins⟩

/-- General-`c0` version of `corners_peel_m2m_list` (works with arbitrary `c0`, including `1`s). -/
private lemma corners_peel_m2m_list_gen (es : List ℕ) (hes : ∀ x ∈ es, 2 ≤ x ∧ x % 2 = 0) :
    ∀ {d cur : ℕ} {b0 c0 : Multiset ℕ}, 6 ≤ cur →
    (∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur - 2 → hqq = true) ∧
        (es = [] → q0 ≤ 3 → hpp = true) ∧ (es = [] → cur - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d (cur - q0) q0 b0 c0 hpp hqq true) →
    ∀ q : ℕ, 2 ≤ q → q ≤ cur + (es.map (· / 2)).sum + es.length - 2 →
      ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧
        (cur + (es.map (· / 2)).sum + es.length - 3 ≤ q → hqq = true) ∧
        HasR2Corners (d + es.sum) (cur + (es.map (· / 2)).sum + es.length - q) q
          (b0 + (es : Multiset ℕ)) (c0 + Multiset.replicate (es.map (· / 2)).sum 2) hpp hqq true := by
  induction es with
  | nil =>
    intro d cur b0 c0 _ hbase q hq1 hq2
    rcases hbase q hq1 (by simpa using hq2) with ⟨hpp, hqq, _, _, hp3, hq3, hres⟩
    exact ⟨hpp, hqq, hp3 rfl, fun h => hq3 rfl (by simpa using h), by simpa using hres⟩
  | cons x rest ih =>
    intro d cur b0 c0 hcur hbase q hq1 hq2
    have hx := hes x List.mem_cons_self
    have hrest : ∀ y ∈ rest, 2 ≤ y ∧ y % 2 = 0 := fun y hy => hes y (List.mem_cons_of_mem _ hy)
    set u := x / 2
    have hbase2 : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur - 2 →
        ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur - 2 → hqq = true) ∧
          HasR2Corners d (cur - q0) q0 b0 c0 hpp hqq true := fun q0 h1 h2 => by
      rcases hbase q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, _, _, hres⟩
      exact ⟨hpp, hqq, hp1, hp2, hres⟩
    have hstep : ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ cur + (u + 1) - 2 →
        ∃ hpp hqq : Bool, (q1 = 2 → hpp = true) ∧ (q1 = cur + (u + 1) - 2 → hqq = true) ∧
          (rest = [] → q1 ≤ 3 → hpp = true) ∧ (rest = [] → cur + (u + 1) - 3 ≤ q1 → hqq = true) ∧
          HasR2Corners (d + x) (cur + (u + 1) - q1) q1
            (b0 + {x}) (c0 + Multiset.replicate u 2) hpp hqq true := by
      intro q1 hq1a hq1b
      rcases corners_peel_m2m_mr_step (u := u) (m0 := 0) (r0 := 0) (by omega) hcur hbase2 q1
        hq1a (by omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
      refine ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega),
        fun _ h => hp1 h, fun _ h => hp2 (by omega),
        hasR2Corners_cast (by omega) (by omega) rfl ?_ ?_ hres⟩
      · simp only [add_zero, Multiset.replicate_zero, show 2 * u = x by omega]; rfl
      · simp
    have hrec := ih hrest (d := d + x) (cur := cur + (u + 1)) (b0 := b0 + {x})
      (c0 := c0 + Multiset.replicate u 2) (by omega) hstep q hq1
      (by simp only [List.map_cons, List.sum_cons, List.length_cons] at hq2 ⊢; omega)
    rcases hrec with ⟨hpp, hqq, hp1, hp2, hres⟩
    refine ⟨hpp, hqq, hp1,
      by simp only [List.map_cons, List.sum_cons, List.length_cons] at hp2 ⊢; exact fun h => hp2 (by omega),
      hasR2Corners_cast (by simp [List.sum_cons]; omega)
        (by simp [List.map_cons, List.sum_cons, List.length_cons]; omega) rfl ?_ ?_ hres⟩
    · simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; ac_rfl
    · dsimp only [u]; simp only [List.map_cons, List.sum_cons, Multiset.replicate_add]; ac_rfl

/-- General-`c0` version of `corners_peel_odd_list`. -/
private lemma corners_peel_odd_list_gen (ps : List (ℕ × ℕ)) :
    ∀ {d cur : ℕ} {b0 c0 : Multiset ℕ}, 10 ≤ cur →
    (∀ pr ∈ ps, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧ pr.1 + pr.2 + 8 ≤ 2 * cur) →
    (∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (cur - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d (cur - q0) q0 b0 c0 hpp hqq true) →
    ∀ q : ℕ, 2 ≤ q → q ≤ cur + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 →
      ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧
        (cur + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 3 ≤ q → hqq = true) ∧
        HasR2Corners (d + (ps.map (fun pr => pr.1 + pr.2)).sum)
          (cur + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - q) q
          (b0 + (ps.flatMap (fun pr => [pr.1, pr.2]) : Multiset ℕ))
          (c0 + Multiset.replicate (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum 2) hpp hqq true := by
  induction ps with
  | nil =>
    intro d cur b0 c0 _ _ hbase q hq1 hq2
    simpa using hbase q hq1 (by simpa using hq2)
  | cons pr rest ih =>
    intro d cur b0 c0 hcur hps hbase q hq1 hq2
    rcases hps pr List.mem_cons_self with ⟨ho1, ho2, hod1, hod2, hbound⟩
    set r := (pr.1 + pr.2) / 2
    have hr_sum : pr.1 + pr.2 = 2 * r := by omega
    have hstep : ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ cur + (r + 2) - 2 →
        ∃ hpp hqq : Bool, (q1 ≤ 3 → hpp = true) ∧ (cur + (r + 2) - 3 ≤ q1 → hqq = true) ∧
          HasR2Corners (d + 2 * r) (cur + (r + 2) - q1) q1
            (b0 + {pr.1, pr.2}) (c0 + Multiset.replicate r 2) hpp hqq true := by
      intro q1 hq1a hq1b
      by_cases hlo : q1 = 2
      · subst hlo
        rcases hbase 2 (by omega) (by omega) with ⟨hpp, hqq, hpp_t, _, hb⟩
        have hpt := hpp_t (by omega); subst hpt
        exact ⟨true, hqq, fun _ => rfl, fun h => by omega,
          hasR2Corners_cast rfl (by omega) rfl rfl rfl
            (insert_block_yz_pp hb (block_Mo1o2 ho1 ho2 hod1 hr_sum))⟩
      · by_cases hhi : q1 = cur + (r + 2) - 2
        · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp, hqq, _, hqq_t, hb⟩
          have hqt := hqq_t (by omega); subst hqt
          exact ⟨hpp, true, fun h => by omega, fun _ => rfl,
            hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
              (insert_block_yz_qq hb (block_Mo1o2 ho1 ho2 hod1 hr_sum))⟩
        · by_cases hleft : q1 ≤ cur - 1
          · rcases hbase (q1 - 1) (by omega) (by omega) with ⟨hpp, hqq, hp1, _, hb⟩
            exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => by omega,
              hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                (insert_block_yz_pq hb (block_Mo1o2 ho1 ho2 hod1 hr_sum))⟩
          · rcases hbase (cur + (r + 2) - q1 - 1) (by omega) (by omega) with ⟨hpp, hqq, hp1, _, hb⟩
            exact ⟨hqq, hpp, fun h => by omega, fun h => hp1 (by omega),
              hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                (hasR2Corners_symm (insert_block_yz_pq hb (block_Mo1o2 ho1 ho2 hod1 hr_sum)))⟩
    have hrest_ps : ∀ x ∈ rest, 3 ≤ x.1 ∧ 3 ≤ x.2 ∧ x.1 % 2 = 1 ∧ x.2 % 2 = 1 ∧
        x.1 + x.2 + 8 ≤ 2 * (cur + (r + 2)) := fun x hx => by
      rcases hps x (List.mem_cons_of_mem _ hx) with ⟨a1, a2, a3, a4, a5⟩
      exact ⟨a1, a2, a3, a4, by omega⟩
    have hrec := ih (d := d + 2 * r) (cur := cur + (r + 2)) (b0 := b0 + {pr.1, pr.2})
      (c0 := c0 + Multiset.replicate r 2) (by omega) hrest_ps hstep q hq1
      (by simp only [List.map_cons, List.sum_cons, List.length_cons] at hq2 ⊢; omega)
    rcases hrec with ⟨hpp, hqq, hp1, hp2, hres⟩
    refine ⟨hpp, hqq, hp1,
      by simp only [List.map_cons, List.sum_cons, List.length_cons] at hp2 ⊢; exact fun h => hp2 (by omega),
      hasR2Corners_cast (by simp [List.map_cons, List.sum_cons]; omega)
        (by simp [List.map_cons, List.sum_cons, List.length_cons]; omega) rfl ?_ ?_ hres⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, multiset_coe_cons_eq,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · dsimp only [r]; simp only [List.map_cons, List.sum_cons, Multiset.replicate_add]; ac_rfl

/-- Lift `s0_family_6` by `tWA` (`opWA`), `m` (`opW`), and `r` (`opWB`) to full interval `[2, cur - 2]`. -/
private lemma h2_seed6_lift {p0 q_ : ℕ} {hpp hqq : Bool} (tWA m r tQ mQ rQ : ℕ)
    (hpq0 : p0 + q_ = 6) (htQ : tQ ≤ tWA) (hmQ : mQ ≤ m) (hrQ : rQ ≤ r)
    (h0 : HasR2Seed 1 6 p0 q_ ![6] 0 (Multiset.replicate 3 2) hpp hqq true true) :
    HasR2Corners (6 + 2 * tWA + m + 2 * r)
      (p0 + (tWA - tQ) + (m - mQ) + 2 * (r - rQ)) (q_ + tQ + mQ + 2 * rQ)
      ((6 + 2 * tWA + m + r) ::ₘ Multiset.replicate r 1)
      (Multiset.replicate (3 + tWA + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  have s1 := r2_seed_opWA_Q_iter tQ (by omega) 0 (r2_seed_opWA_P_iter (tWA - tQ) (by omega) 0 h0)
  have s2 := r2_seed_opW_Q_iter mQ (by omega) 0 (r2_seed_opW_P_iter (m - mQ) (by omega) 0 s1)
  have s3 := r2_seed_opWB_Q_iter rQ (by omega) 0 (r2_seed_opWB_P_iter (r - rQ) (by omega) 0 s2)
  refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ (r2_seed_to_corners s3)
  · simp only [List.ofFn_succ, List.ofFn_zero, Function.update_self, Matrix.cons_val_zero,
      multiset_coe_cons_eq, Multiset.coe_nil, add_zero]
    have hw : 6 + 2 * (tWA - tQ) + 2 * tQ + (m - mQ) + mQ + (r - rQ) + rQ = 6 + 2 * tWA + m + r := by omega
    have hr_eq : rQ + (r - rQ) = r := by omega
    rw [hw, ← Multiset.replicate_add, hr_eq]; simp only [← Multiset.singleton_add]; ac_rfl
  · have hk_eq : rQ + (r - rQ) + (tQ + (tWA - tQ) + 3) = 3 + tWA + r := by omega
    have hm_eq : mQ + (m - mQ) = m := by omega
    conv_rhs => rw [← hk_eq, ← hm_eq]
    simp only [Multiset.replicate_add]; ac_rfl

private lemma h2_seed6_mr_interval (tWA m r : ℕ) :
    let d0 := 6 + 2 * tWA + m + 2 * r
    let cur0 := 6 + tWA + m + 2 * r
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur0 - 2 → hqq = true) ∧
        (1 ≤ tWA + m → q0 ≤ 3 → hpp = true) ∧ (1 ≤ tWA + m → cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0
          ((6 + 2 * tWA + m + r) ::ₘ Multiset.replicate r 1)
          (Multiset.replicate (3 + tWA + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  intro d0 cur0 q0 hq0a hq0b
  rcases s0_family_6 with ⟨h42, h33⟩
  by_cases hsum : 1 ≤ tWA + m
  · by_cases hleft : q0 ≤ cur0 - 4
    · rcases hit_tWA_m_r (r := r) hsum (S := q0 - 2) (by dsimp only [cur0] at hleft ⊢; omega) with
        ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
      exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0] at h hleft; omega,
        fun _ _ => rfl, fun _ h => by dsimp only [cur0] at h hleft; omega,
        hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by omega) rfl rfl
          (h2_seed6_lift tWA m r tQ mQ rQ rfl ht hm hr h42)⟩
    · rcases hit_tWA_m_r (r := r) hsum (S := cur0 - 2 - q0) (by dsimp only [cur0] at hleft ⊢; omega) with
        ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
      exact ⟨false, true, fun h => by dsimp only [cur0] at h hleft; omega, fun _ => rfl,
        fun _ h => by dsimp only [cur0] at h hleft; omega, fun _ _ => rfl,
        hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by dsimp only [cur0] at hS; omega) rfl rfl
          (hasR2Corners_symm (h2_seed6_lift tWA m r tQ mQ rQ rfl ht hm hr h42))⟩
  · have ht0 : tWA = 0 := by omega
    have hm0 : m = 0 := by omega
    by_cases hev : q0 % 2 = 0
    · by_cases htop : q0 = cur0 - 2
      · exact ⟨false, true, fun h => by dsimp only [cur0] at h htop; omega, fun _ => rfl,
          fun h _ => by omega, fun _ _ => rfl,
          hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by dsimp only [cur0] at htop; omega) rfl rfl
            (hasR2Corners_symm (h2_seed6_lift tWA m r 0 0 0 rfl (by omega) (by omega) (by omega) h42))⟩
      · exact ⟨true, false, fun _ => rfl, fun h => absurd h htop,
          fun _ _ => rfl, fun h _ => by omega,
          hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by dsimp only [cur0] at htop ⊢; omega) rfl rfl
            (h2_seed6_lift tWA m r 0 0 ((q0 - 2) / 2) rfl (by omega) (by omega)
              (by dsimp only [cur0] at htop; omega) h42)⟩
    · exact ⟨false, false, fun h => by omega, fun h => by dsimp only [cur0] at h; omega,
        fun h _ => by omega, fun h _ => by omega,
        hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by dsimp only [cur0] at hq0b ⊢; omega) rfl rfl
          (h2_seed6_lift tWA m r 0 0 ((q0 - 3) / 2) rfl (by omega) (by omega)
            (by dsimp only [cur0] at hq0b; omega) h33)⟩

/-- Lift `s0_family_44` + `block_M2m_mr (u := 2)` to full interval `[2, cur - 2]`. -/
private lemma h2_seed44_mr_interval (m r : ℕ) :
    let d0 := 12 + m + 2 * r
    let cur0 := 11 + m + 2 * r
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0
          ({4, 4} + ((4 + m + r) ::ₘ Multiset.replicate r 1))
          (Multiset.replicate (6 + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  intro d0 cur0 q0 hq0a hq0b
  rcases s0_family_44 with ⟨h62, h44⟩
  set D := 3 + m + 2 * r
  have hrep : ∀ k1 k2 : ℕ, Multiset.replicate 4 2 + (Multiset.replicate (2 + k1) 2 + Multiset.replicate k2 1) =
      Multiset.replicate (6 + k1) 2 + Multiset.replicate k2 1 := fun k1 k2 => by
    rw [← add_assoc, ← Multiset.replicate_add]; congr 2; omega
  by_cases hlo : q0 = 2
  · subst hlo
    have hblk := block_M2m_mr (u := 2) (a := 1) (mP := m) (mQ := 0) (rP := r) (rQ := 0) le_rfl (by omega)
    exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0] at h; omega,
      hasR2Corners_cast (by dsimp only [d0]; omega) (by dsimp only [cur0]; omega) rfl
        (by simp) (by simpa using hrep r m) (insert_block_yz_pp h62 hblk)⟩
  · by_cases hhi : q0 = cur0 - 2
    · have hblk := block_M2m_mr (u := 2) (a := 1) (mP := m) (mQ := 0) (rP := r) (rQ := 0) le_rfl (by omega)
      exact ⟨false, true, fun h => by omega, fun _ => rfl,
        hasR2Corners_cast (by dsimp only [d0]; omega) (by dsimp only [cur0] at hhi ⊢; omega)
          (by dsimp only [cur0] at hhi; omega)
          (by simp) (by simpa using hrep r m) (insert_block_yz_qq (hasR2Corners_symm h62) hblk)⟩
    · by_cases h1 : q0 ≤ D + 1
      · rcases pick_r2_of_any (u := 2) (m0 := m) (r0 := r) (t := q0 - 2) (by omega) (Or.inl le_rfl)
            (by omega) (by dsimp only [D] at h1; omega) with ⟨a, mQ, rQ, ha1, ha2, hmQ, hrQ, hr2⟩
        have hblk := block_M2m_mr (u := 2) (a := a) (mP := m - mQ) (mQ := mQ) (rP := r - rQ) (rQ := rQ) ha1 ha2
        exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0, D] at h h1; omega,
          hasR2Corners_cast (by dsimp only [d0]; omega) (by dsimp only [cur0, D]; omega) (by omega)
            (by rw [Nat.sub_add_cancel hmQ, Nat.sub_add_cancel hrQ])
            (by rw [Nat.sub_add_cancel hmQ, Nat.sub_add_cancel hrQ]; exact hrep r m)
            (insert_block_yz_pq h62 hblk)⟩
      · by_cases h2 : q0 ≤ D + 3
        · rcases pick_r2_of_any (u := 2) (m0 := m) (r0 := r) (t := q0 - 4) (by omega) (Or.inl le_rfl)
              (by dsimp only [D] at h1; omega) (by dsimp only [D] at h2; omega) with
            ⟨a, mQ, rQ, ha1, ha2, hmQ, hrQ, hr2⟩
          have hblk := block_M2m_mr (u := 2) (a := a) (mP := m - mQ) (mQ := mQ) (rP := r - rQ) (rQ := rQ) ha1 ha2
          exact ⟨true, true, fun _ => rfl, fun _ => rfl,
            hasR2Corners_cast (by dsimp only [d0]; omega) (by dsimp only [cur0, D]; omega) (by omega)
              (by rw [Nat.sub_add_cancel hmQ, Nat.sub_add_cancel hrQ])
              (by rw [Nat.sub_add_cancel hmQ, Nat.sub_add_cancel hrQ]; exact hrep r m)
              (insert_block_yz_pq h44 hblk)⟩
        · rcases pick_r2_of_any (u := 2) (m0 := m) (r0 := r) (t := q0 - 6) (by omega) (Or.inl le_rfl)
              (by dsimp only [D] at h2; omega) (by dsimp only [cur0, D] at hq0b hhi; omega) with
            ⟨a, mQ, rQ, ha1, ha2, hmQ, hrQ, hr2⟩
          have hblk := block_M2m_mr (u := 2) (a := a) (mP := m - mQ) (mQ := mQ) (rP := r - rQ) (rQ := rQ) ha1 ha2
          exact ⟨false, true, fun h => by dsimp only [D] at h2; omega, fun _ => rfl,
            hasR2Corners_cast (by dsimp only [d0]; omega) (by dsimp only [cur0, D]; omega) (by omega)
              (by rw [Nat.sub_add_cancel hmQ, Nat.sub_add_cancel hrQ])
              (by rw [Nat.sub_add_cancel hmQ, Nat.sub_add_cancel hrQ]; exact hrep r m)
              (insert_block_yz_pq (hasR2Corners_symm h62) hblk)⟩

private lemma h2_seed53_lift {p0 q_ : ℕ} {hpp hqq : Bool} (t1 t2 m r tQ mQ rQ : ℕ)
    (hpq0 : p0 + q_ = 8) (htQ : tQ ≤ t1 + t2) (hmQ : mQ ≤ m) (hrQ : rQ ≤ r)
    (h0 : HasR2Seed 2 8 p0 q_ ![5, 3] 0 (Multiset.replicate 4 2) hpp hqq true true) :
    HasR2Corners (8 + 2 * (t1 + t2) + m + 2 * r)
      (p0 + (t1 + t2 - tQ) + (m - mQ) + 2 * (r - rQ)) (q_ + tQ + mQ + 2 * rQ)
      ({5 + 2 * t1, 3 + 2 * t2 + m + r} + Multiset.replicate r 1)
      (Multiset.replicate (4 + t1 + t2 + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  rcases split_sum2 htQ with ⟨tq1, tq2, htq1, htq2, htsum⟩
  have s1 := r2_seed_opWA_Q_iter tq1 (by omega) 0 (r2_seed_opWA_P_iter (t1 - tq1) (by omega) 0 h0)
  have s2 := r2_seed_opWA_Q_iter tq2 (by omega) 1 (r2_seed_opWA_P_iter (t2 - tq2) (by omega) 1 s1)
  have s3 := r2_seed_opW_Q_iter mQ (by omega) 1 (r2_seed_opW_P_iter (m - mQ) (by omega) 1 s2)
  have s4 := r2_seed_opWB_Q_iter rQ (by omega) 1 (r2_seed_opWB_P_iter (r - rQ) (by omega) 1 s3)
  refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ (r2_seed_to_corners s4)
  · simp only [fin2_val_0, fin2_val_1, update_fin2_0, update_fin2_1, ofFn_fin2, add_zero]
    have h0v : 5 + 2 * (t1 - tq1) + 2 * tq1 = 5 + 2 * t1 := by omega
    have h1v : 3 + 2 * (t2 - tq2) + 2 * tq2 + (m - mQ) + mQ + (r - rQ) + rQ = 3 + 2 * t2 + m + r := by omega
    have hrep : Multiset.replicate rQ 1 + Multiset.replicate (r - rQ) 1 = Multiset.replicate r 1 := by
      rw [← Multiset.replicate_add]; congr 1; omega
    rw [h0v, h1v, hrep]
  · have hk_eq : rQ + (r - rQ) + (tq2 + (t2 - tq2) + (tq1 + (t1 - tq1) + 4)) = 4 + t1 + t2 + r := by omega
    have hm_eq : mQ + (m - mQ) = m := by omega
    conv_rhs => rw [← hk_eq, ← hm_eq]
    simp only [Multiset.replicate_add]; ac_rfl

private lemma h2_seed53_mr_pos (t1 t2 m r : ℕ) (hsum : 1 ≤ t1 + t2 + m) :
    let d0 := 8 + 2 * (t1 + t2) + m + 2 * r
    let cur0 := 8 + (t1 + t2) + m + 2 * r
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0
          ({5 + 2 * t1, 3 + 2 * t2 + m + r} + Multiset.replicate r 1)
          (Multiset.replicate (4 + t1 + t2 + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  intro d0 cur0 q0 hq0a hq0b
  rcases s0_family_53 with ⟨h62, h53⟩
  by_cases h1 : q0 = 2
  · subst h1
    exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0] at h; omega,
      hasR2Corners_cast rfl (by dsimp only [cur0]; omega) rfl rfl rfl
        (h2_seed53_lift t1 t2 m r 0 0 0 rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h62)⟩
  · by_cases h2 : q0 ≤ 3 + (t1 + t2) + m + 2 * r
    · rcases hit_tWA_m_r (r := r) hsum (S := q0 - 3) (by omega) with ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
      exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0] at h; omega,
        hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by omega) rfl rfl
          (h2_seed53_lift t1 t2 m r tQ mQ rQ rfl ht hm hr h53)⟩
    · by_cases h3 : q0 = cur0 - 2
      · exact ⟨false, true, fun h => by dsimp only [cur0] at h h3; omega, fun _ => rfl,
          hasR2Corners_cast rfl (by dsimp only [cur0] at h3 ⊢; omega) (by dsimp only [cur0] at h3; omega) rfl rfl
            (hasR2Corners_symm
              (h2_seed53_lift t1 t2 m r 0 0 0 rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h62))⟩
      · rcases hit_tWA_m_r (r := r) hsum (S := cur0 - 3 - q0) (by dsimp only [cur0] at h2 h3 ⊢; omega) with
          ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
        exact ⟨false, true, fun h => by omega, fun _ => rfl,
          hasR2Corners_cast rfl (by dsimp only [cur0] at hS ⊢; omega) (by dsimp only [cur0] at hS; omega) rfl rfl
            (hasR2Corners_symm (h2_seed53_lift t1 t2 m r tQ mQ rQ rfl ht hm hr h53))⟩

private lemma h2_seed53_mr_zero (r : ℕ) (hr1 : 1 ≤ r) :
    let d0 := 8 + 2 * (0 + 0) + 0 + 2 * r
    let cur0 := 8 + (0 + 0) + 0 + 2 * r
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0
          ({5 + 2 * 0, 3 + 2 * 0 + 0 + r} + Multiset.replicate r 1)
          (Multiset.replicate (4 + 0 + 0 + r) 2 + Multiset.replicate 0 1) hpp hqq true := by
  intro d0 cur0 q0 hq0a hq0b
  rcases s0_family_53 with ⟨h62, h53⟩
  by_cases hev : q0 % 2 = 0
  · by_cases htop : q0 = cur0 - 2
    · exact ⟨false, true, fun h => by dsimp only [cur0] at h htop; omega, fun _ => rfl,
        hasR2Corners_cast rfl (by dsimp only [cur0] at htop ⊢; omega) (by dsimp only [cur0] at htop; omega) rfl rfl
          (hasR2Corners_symm (h2_seed53_lift 0 0 0 r 0 0 0 rfl le_rfl le_rfl (Nat.zero_le _) h62))⟩
    · by_cases hlow : q0 ≤ 2 + 2 * r
      · exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0] at h htop; omega,
          hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by omega) rfl rfl
            (h2_seed53_lift 0 0 0 r 0 0 ((q0 - 2) / 2) rfl le_rfl le_rfl (by omega) h62)⟩
      · exact ⟨false, true, fun h => by omega, fun _ => rfl,
          hasR2Corners_cast rfl (by dsimp only [cur0] at hlow hq0b ⊢; omega)
            (by dsimp only [cur0] at hlow hq0b ⊢; omega) rfl rfl
            (hasR2Corners_symm (h2_seed53_lift 0 0 0 r 0 0 ((cur0 - 2 - q0) / 2) rfl le_rfl le_rfl
              (by dsimp only [cur0] at hlow hq0b ⊢; omega) h62))⟩
  · by_cases hlow : q0 ≤ 3 + 2 * r
    · exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0] at h; omega,
        hasR2Corners_cast rfl (by dsimp only [cur0]; omega) (by omega) rfl rfl
          (h2_seed53_lift 0 0 0 r 0 0 ((q0 - 3) / 2) rfl le_rfl le_rfl (by omega) h53)⟩
    · exact ⟨false, true, fun h => by omega, fun _ => rfl,
        hasR2Corners_cast rfl (by dsimp only [cur0] at hlow hq0b ⊢; omega)
          (by dsimp only [cur0] at hlow hq0b ⊢; omega) rfl rfl
          (hasR2Corners_symm (h2_seed53_lift 0 0 0 r 0 0 ((cur0 - 3 - q0) / 2) rfl le_rfl le_rfl
            (by dsimp only [cur0] at hlow hq0b ⊢; omega) h53))⟩

/-- Lift `s0_family_53` by `t1, t2` (`opWA`) and `m, r` on slot 1 (`t1 + t2 + m + r ≥ 1`) to full `[2, cur - 2]`. -/
private lemma h2_seed53_mr_interval (t1 t2 m r : ℕ) (hpos : 1 ≤ t1 + t2 + m + r) :
    let d0 := 8 + 2 * (t1 + t2) + m + 2 * r
    let cur0 := 8 + (t1 + t2) + m + 2 * r
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0
          ({5 + 2 * t1, 3 + 2 * t2 + m + r} + Multiset.replicate r 1)
          (Multiset.replicate (4 + t1 + t2 + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  by_cases hsum : 1 ≤ t1 + t2 + m
  · exact h2_seed53_mr_pos t1 t2 m r hsum
  · have ht1 : t1 = 0 := by omega
    have ht2 : t2 = 0 := by omega
    have hm0 : m = 0 := by omega
    subst ht1 ht2 hm0
    exact h2_seed53_mr_zero r (by omega)

private lemma h2_seed3333_lift4P {p0 q_ : ℕ} {hpp hqq withQ : Bool} (t1 t2 t3 t4 m r : ℕ)
    (hpq0 : p0 + q_ = 12)
    (h0 : HasR2Seed 4 12 p0 q_ ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) hpp hqq true withQ) :
    HasR2Corners (12 + 2 * (t1 + t2 + t3 + t4) + m + 2 * r)
      (p0 + (t1 + t2 + t3 + t4) + m + 2 * r) q_
      ({3 + 2 * t1, 3 + 2 * t2, 3 + 2 * t3, 3 + 2 * t4 + m + r} + Multiset.replicate r 1)
      (Multiset.replicate (6 + (t1 + t2 + t3 + t4) + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  have s1 := r2_seed_opWA_P_iter t1 (by omega) 0 h0
  have s2 := r2_seed_opWA_P_iter t2 (by omega) 1 s1
  have s3 := r2_seed_opWA_P_iter t3 (by omega) 2 s2
  have s4 := r2_seed_opWA_P_iter t4 (by omega) 3 s3
  have s5 := r2_seed_opW_P_iter m (by omega) 3 s4
  have s6 := r2_seed_opWB_P_iter r (by omega) 3 s5
  refine hasR2Corners_cast (by omega) (by omega) rfl ?_ ?_ (r2_seed_to_corners s6)
  · simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
      update_fin4_0, update_fin4_1, update_fin4_2, update_fin4_3, ofFn_fin4, add_zero]
  · have hk_eq : r + (t4 + (t3 + (t2 + (t1 + 6)))) = 6 + (t1 + t2 + t3 + t4) + r := by omega
    conv_rhs => rw [← hk_eq]
    simp only [Multiset.replicate_add]; ac_rfl

private lemma h2_seed3333_lift4PQ {p0 q_ : ℕ} {hpp hqq : Bool} (t1 t2 t3 t4 m r tQ mQ rQ : ℕ)
    (hpq0 : p0 + q_ = 12) (htQ : tQ ≤ t1 + t2 + t3 + t4) (hmQ : mQ ≤ m) (hrQ : rQ ≤ r)
    (h0 : HasR2Seed 4 12 p0 q_ ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) hpp hqq true true) :
    HasR2Corners (12 + 2 * (t1 + t2 + t3 + t4) + m + 2 * r)
      (p0 + (t1 + t2 + t3 + t4 - tQ) + (m - mQ) + 2 * (r - rQ)) (q_ + tQ + mQ + 2 * rQ)
      ({3 + 2 * t1, 3 + 2 * t2, 3 + 2 * t3, 3 + 2 * t4 + m + r} + Multiset.replicate r 1)
      (Multiset.replicate (6 + (t1 + t2 + t3 + t4) + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  rcases split_sum4 htQ with ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hqsum⟩
  have s1 := r2_seed_opWA_Q_iter q1 (by omega) 0 (r2_seed_opWA_P_iter (t1 - q1) (by omega) 0 h0)
  have s2 := r2_seed_opWA_Q_iter q2 (by omega) 1 (r2_seed_opWA_P_iter (t2 - q2) (by omega) 1 s1)
  have s3 := r2_seed_opWA_Q_iter q3 (by omega) 2 (r2_seed_opWA_P_iter (t3 - q3) (by omega) 2 s2)
  have s4 := r2_seed_opWA_Q_iter q4 (by omega) 3 (r2_seed_opWA_P_iter (t4 - q4) (by omega) 3 s3)
  have s5 := r2_seed_opW_Q_iter mQ (by omega) 3 (r2_seed_opW_P_iter (m - mQ) (by omega) 3 s4)
  have s6 := r2_seed_opWB_Q_iter rQ (by omega) 3 (r2_seed_opWB_P_iter (r - rQ) (by omega) 3 s5)
  refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ (r2_seed_to_corners s6)
  · simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
      update_fin4_0, update_fin4_1, update_fin4_2, update_fin4_3, ofFn_fin4, add_zero]
    have e0 : 3 + 2 * (t1 - q1) + 2 * q1 = 3 + 2 * t1 := by omega
    have e1 : 3 + 2 * (t2 - q2) + 2 * q2 = 3 + 2 * t2 := by omega
    have e2 : 3 + 2 * (t3 - q3) + 2 * q3 = 3 + 2 * t3 := by omega
    have e3 : 3 + 2 * (t4 - q4) + 2 * q4 + (m - mQ) + mQ + (r - rQ) + rQ = 3 + 2 * t4 + m + r := by omega
    have hrep : Multiset.replicate rQ 1 + Multiset.replicate (r - rQ) 1 = Multiset.replicate r 1 := by
      rw [← Multiset.replicate_add]; congr 1; omega
    rw [e0, e1, e2, e3, hrep]
  · have hk_eq : rQ + (r - rQ) + (q4 + (t4 - q4) + (q3 + (t3 - q3) + (q2 + (t2 - q2) + (q1 + (t1 - q1) + 6)))) =
        6 + (t1 + t2 + t3 + t4) + r := by omega
    have hm_eq : mQ + (m - mQ) = m := by omega
    conv_rhs => rw [← hk_eq, ← hm_eq]
    simp only [Multiset.replicate_add]; ac_rfl

/-- Lift `s0_family_3333` by `t1, t2, t3, t4` (`t1+t2+t3+t4 ≥ 1`) and `m, r` on slot 3 to full `[2, cur - 2]`. -/
private lemma h2_seed3333_mr_interval (t1 t2 t3 t4 m r : ℕ) (ht_pos : 1 ≤ t1 + t2 + t3 + t4) :
    let tWA := t1 + t2 + t3 + t4
    let d0 := 12 + 2 * tWA + m + 2 * r
    let cur0 := 12 + tWA + m + 2 * r
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0
          ({3 + 2 * t1, 3 + 2 * t2, 3 + 2 * t3, 3 + 2 * t4 + m + r} + Multiset.replicate r 1)
          (Multiset.replicate (6 + tWA + r) 2 + Multiset.replicate m 1) hpp hqq true := by
  intro tWA d0 cur0 q0 hq0a hq0b
  rcases s0_family_3333 with ⟨h102, h93, h84, h66⟩
  have hsum : 1 ≤ tWA + m := by dsimp only [tWA]; omega
  by_cases h1 : q0 = 2
  · subst h1
    exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0, tWA] at h; omega,
      hasR2Corners_cast rfl (by dsimp only [cur0, tWA]; omega) rfl rfl rfl
        (h2_seed3333_lift4P t1 t2 t3 t4 m r rfl h102)⟩
  · by_cases h2 : q0 = 3
    · subst h2
      exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0, tWA] at h; omega,
        hasR2Corners_cast rfl (by dsimp only [cur0, tWA]; omega) rfl rfl rfl
          (h2_seed3333_lift4P t1 t2 t3 t4 m r rfl h93)⟩
    · by_cases h3 : q0 = cur0 - 2
      · exact ⟨false, true, fun h => by dsimp only [cur0, tWA] at h h3; omega, fun _ => rfl,
          hasR2Corners_cast rfl (by dsimp only [cur0, tWA] at h3 ⊢; omega)
            (by dsimp only [cur0, tWA] at h3; omega) rfl rfl
            (hasR2Corners_symm (h2_seed3333_lift4P t1 t2 t3 t4 m r rfl h102))⟩
      · by_cases h4 : q0 = cur0 - 3
        · exact ⟨false, true, fun h => by dsimp only [cur0, tWA] at h h4; omega, fun _ => rfl,
            hasR2Corners_cast rfl (by dsimp only [cur0, tWA] at h4 ⊢; omega)
              (by dsimp only [cur0, tWA] at h4; omega) rfl rfl
              (hasR2Corners_symm (h2_seed3333_lift4P t1 t2 t3 t4 m r rfl h93))⟩
        · by_cases h5 : q0 ≤ 4 + tWA + m + 2 * r
          · rcases hit_tWA_m_r (r := r) hsum (S := q0 - 4) (by omega) with ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
            exact ⟨true, false, fun _ => rfl, fun h => by dsimp only [cur0, tWA] at h h3 h4; omega,
              hasR2Corners_cast rfl (by dsimp only [cur0, tWA]; omega) (by omega) rfl rfl
                (h2_seed3333_lift4PQ t1 t2 t3 t4 m r tQ mQ rQ rfl ht hm hr h84)⟩
          · by_cases h6 : q0 ≤ 6 + tWA + m + 2 * r
            · rcases hit_tWA_m_r (r := r) hsum (S := q0 - 6) (by omega) with ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
              exact ⟨true, true, fun _ => rfl, fun _ => rfl,
                hasR2Corners_cast rfl (by dsimp only [cur0, tWA]; omega) (by omega) rfl rfl
                  (h2_seed3333_lift4PQ t1 t2 t3 t4 m r tQ mQ rQ rfl ht hm hr h66)⟩
            · rcases hit_tWA_m_r (r := r) hsum (S := cur0 - 4 - q0)
                  (by dsimp only [cur0, tWA] at h4 h5 h6 ⊢; omega) with ⟨tQ, mQ, rQ, ht, hm, hr, hS⟩
              exact ⟨false, true, fun h => by omega, fun _ => rfl,
                hasR2Corners_cast rfl (by dsimp only [cur0, tWA] at hS ⊢; omega)
                  (by dsimp only [cur0, tWA] at hS; omega) rfl rfl
                  (hasR2Corners_symm (h2_seed3333_lift4PQ t1 t2 t3 t4 m r tQ mQ rQ rfl ht hm hr h84))⟩

/-- Helper: partition a list of elements `≥ 2` into sorted descending `odds`, `evens4`, and `twos`. -/
private lemma h2_partition_ge2 (L : List ℕ) (hL : ∀ x ∈ L, 2 ≤ x) :
    ∃ (odds evens4 twos : List ℕ),
      (L : Multiset ℕ) = (odds : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ) ∧
      odds.Pairwise (· ≥ ·) ∧ (∀ x ∈ odds, 3 ≤ x ∧ x % 2 = 1) ∧
      evens4.Pairwise (· ≥ ·) ∧ (∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0) ∧
      (∀ x ∈ twos, x = 2) := by
  let b : Multiset ℕ := (L : Multiset ℕ)
  let Ls := b.sort (· ≥ ·)
  have hLs_coe : (Ls : Multiset ℕ) = b := b.sort_eq (· ≥ ·)
  have hLs_ge2 : ∀ x ∈ Ls, 2 ≤ x := fun x hx =>
    hL x (Multiset.mem_coe.mp (by change x ∈ b; rw [← hLs_coe]; exact Multiset.mem_coe.mpr hx))
  let odds := Ls.filter (fun x => x % 2 = 1)
  let evens4 := Ls.filter (fun x => x % 2 = 0 ∧ 4 ≤ x)
  let twos := Ls.filter (fun x => x = 2)
  refine ⟨odds, evens4, twos, ?_,
    (Multiset.pairwise_sort b (· ≥ ·)).filter _, ?_,
    (Multiset.pairwise_sort b (· ≥ ·)).filter _, ?_, ?_⟩
  · change b = (odds : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ)
    rw [← hLs_coe]
    have hsplit : ∀ (M : List ℕ), (∀ x ∈ M, 2 ≤ x) →
        (M : Multiset ℕ) = (M.filter (fun x => x % 2 = 1) : Multiset ℕ) +
          (M.filter (fun x => x % 2 = 0 ∧ 4 ≤ x) : Multiset ℕ) +
          (M.filter (fun x => x = 2) : Multiset ℕ) := by
      intro M; induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        have hx2 := hM x List.mem_cons_self
        have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        simp only [List.filter_cons, multiset_coe_cons_eq]
        by_cases h1 : x % 2 = 1
        · have h2 : ¬ (x % 2 = 0 ∧ 4 ≤ x) := by omega
          have h3 : x ≠ 2 := by omega
          simp only [decide_eq_true_eq, if_pos h1, if_neg h2, if_neg h3,
            multiset_coe_cons_eq, ← Multiset.singleton_add]
          rw [hxs]; abel
        · by_cases h4 : 4 ≤ x
          · have h2 : x % 2 = 0 ∧ 4 ≤ x := ⟨by omega, h4⟩
            have h3 : x ≠ 2 := by omega
            simp only [decide_eq_true_eq, if_neg h1, if_pos h2, if_neg h3,
              multiset_coe_cons_eq, ← Multiset.singleton_add]
            rw [hxs]; abel
          · have hx_eq : x = 2 := by omega
            have h2 : ¬ (x % 2 = 0 ∧ 4 ≤ x) := by omega
            simp only [decide_eq_true_eq, if_neg h1, if_neg h2, if_pos hx_eq,
              multiset_coe_cons_eq, ← Multiset.singleton_add]
            rw [hxs]; abel
    exact hsplit Ls hLs_ge2
  · intro x hx
    rcases List.mem_filter.mp hx with ⟨hm, hp⟩
    have := hLs_ge2 x hm; simp at hp; omega
  · intro x hx
    rcases List.mem_filter.mp hx with ⟨_, hp⟩
    simp at hp; omega
  · intro x hx
    rcases List.mem_filter.mp hx with ⟨_, hp⟩
    simpa using hp

private lemma h2_all_twos_full_finish_ev {d cur k d0 cur0 k0 q : ℕ} {B2 : List ℕ} {b0 : Multiset ℕ}
    (es : List ℕ) (hes : ∀ x ∈ es, 2 ≤ x ∧ x % 2 = 0)
    (hcur0 : 6 ≤ cur0) (hd0 : d0 + es.sum = d)
    (hcur_eq : cur0 + (es.map (· / 2)).sum + es.length = cur)
    (hk0 : k0 + (es.map (· / 2)).sum = k)
    (hb0 : b0 + (es : Multiset ℕ) = (B2 : Multiset ℕ))
    (hbase : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur0 - 2 → hqq = true) ∧
        (es = [] → q0 ≤ 3 → hpp = true) ∧ (es = [] → cur0 - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0 b0 (Multiset.replicate k0 2) hpp hqq true)
    (hqa : 2 ≤ q) (hqb : q ≤ cur - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (cur - 3 ≤ q → hqq = true) ∧
      HasR2Corners d (cur - q) q (B2 : Multiset ℕ) (Multiset.replicate k 2) hpp hqq true := by
  rcases corners_peel_m2m_list_gen es hes hcur0 hbase q hqa (by omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
  exact ⟨hpp, hqq, hp1, fun h => hp2 (by omega),
    hasR2Corners_cast hd0 (by omega) rfl hb0 (by rw [← Multiset.replicate_add, hk0]) hres⟩

private lemma h2_all_twos_full_0odds {B2 evens4 twos : List ℕ} {s q : ℕ}
    (hpart : (B2 : Multiset ℕ) = (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hlen : B2.length = evens4.length + twos.length)
    (hsum : B2.sum = evens4.sum + twos.sum) (htw_sum : twos.sum = 2 * twos.length)
    (hev_sort : evens4.Pairwise (· ≥ ·)) (hev_s : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0)
    (htw_s : ∀ x ∈ twos, x = 2) (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners B2.sum (B2.sum - s - q) q (B2 : Multiset ℕ)
        (Multiset.replicate (B2.length + s + 2) 2) hpp hqq true := by
  have hes_all : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have := hev_s x h1; omega
    · have := htw_s x h2; omega
  match evens4 with
  | [] => simp at hsum hlen; omega
  | e0 :: erest =>
    have he0 := hev_s e0 List.mem_cons_self
    have herest : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
      hes_all x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
    have h2s := h3_all_twos_halves_sum (erest ++ twos) herest
    simp only [List.sum_cons, List.length_cons] at hsum hlen
    by_cases he0_6 : 6 ≤ e0
    · obtain ⟨tWA, htWA⟩ : ∃ tWA, 6 + 2 * tWA = e0 := ⟨(e0 - 6) / 2, by omega⟩
      refine h2_all_twos_full_finish_ev (d0 := 6 + 2 * tWA) (cur0 := 6 + tWA) (k0 := 3 + tWA) (b0 := {e0})
        (erest ++ twos) herest (by omega) (by simp; omega)
        (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
        (by rw [hpart]; simp only [multiset_coe_cons_eq, ← Multiset.coe_add, ← Multiset.singleton_add]; ac_rfl)
        ?_ hqa hqb
      intro q0 hq0a hq0b
      rcases h2_seed6_mr_interval tWA 0 0 q0 hq0a (by omega) with ⟨hpp, hqq, hp1, hp2, hp3, hq3, hres⟩
      have hnil_twa : erest ++ twos = [] → 1 ≤ tWA + 0 := fun hn => by
        rcases List.append_eq_nil_iff.mp hn with ⟨h1, h2⟩
        subst h1 h2; simp at hsum hlen; omega
      exact ⟨hpp, hqq, hp1, fun h => hp2 (by omega),
        fun hn h => hp3 (hnil_twa hn) h, fun hn h => hq3 (hnil_twa hn) (by omega),
        hasR2Corners_cast (by omega) (by omega) rfl (by simp; omega) (by simp) hres⟩
    · have he0_4 : e0 = 4 := by omega
      have hall4 : ∀ x ∈ erest, x = 4 := fun x hx => by
        have := (List.pairwise_cons.mp hev_sort).1 x hx
        have := (hev_s x (List.mem_cons_of_mem _ hx)).1; omega
      match erest with
      | [] => simp at hsum hlen; omega
      | [e1] => have := hall4 e1 List.mem_cons_self; simp at hsum hlen; omega
      | e1 :: e2 :: erest2 =>
        have he1 : e1 = 4 := hall4 e1 List.mem_cons_self
        have he2 : e2 = 4 := hall4 e2 (List.mem_cons_of_mem _ List.mem_cons_self)
        have herest2 : ∀ x ∈ erest2 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
          herest x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        have h2s2 := h3_all_twos_halves_sum (erest2 ++ twos) herest2
        simp only [List.sum_cons, List.length_cons] at hsum hlen
        refine h2_all_twos_full_finish_ev (d0 := 12) (cur0 := 11) (k0 := 6) (b0 := {4, 4, 4})
          (erest2 ++ twos) herest2 (by omega) (by simp; omega)
          (by simp at h2s2 ⊢; omega) (by simp at h2s2 ⊢; omega)
          (by rw [hpart, he0_4, he1, he2]; simp only [multiset_coe_cons_eq, ← Multiset.coe_add,
            Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) ?_ hqa hqb
        intro q0 hq0a hq0b
        rcases h2_seed44_mr_interval 0 0 q0 hq0a (by omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
        exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega),
          fun _ h => hp1 h, fun _ h => hp2 (by omega),
          hasR2Corners_cast (by omega) (by omega) rfl
            (by simp [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) (by simp) hres⟩

private lemma h2_all_twos_base_53_ev {e0 m : ℕ} (hm2 : 2 ≤ m) (he0 : 2 * m = e0) :
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ 8 + (m + 1) - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (8 + (m + 1) - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners (8 + 2 * m) (8 + (m + 1) - q0) q0 {5, 3, e0}
          (Multiset.replicate (4 + m) 2) hpp hqq true := by
  intro q0 hq0a hq0b
  rcases s0_family_53 with ⟨h62s, h53s⟩
  have h62 := r2_seed_to_corners h62s; have h53 := r2_seed_to_corners h53s
  have hb_eq : ((List.ofFn ![5, 3] : Multiset ℕ) + 0) + {2 * m} = {5, 3, e0} := by
    rw [he0, ofFn_fin2]
    simp only [fin2_val_0, fin2_val_1, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hc_eq : Multiset.replicate 4 2 + Multiset.replicate m 2 = Multiset.replicate (4 + m) 2 := by
    rw [← Multiset.replicate_add]
  by_cases h1 : q0 = 2
  · subst h1; exact ⟨true, false, fun _ => rfl, by omega,
      hasR2Corners_cast rfl (by omega) rfl hb_eq hc_eq (insert_block_yz_pp h62 (block_M2m le_rfl (by omega)))⟩
  · by_cases h2 : q0 ≤ 2 + m
    · exact ⟨true, false, fun _ => rfl, by omega,
        hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
          (insert_block_yz_pq h62 (block_M2m (a := m + 1 - (q0 - 2)) (by omega) (by omega)))⟩
    · by_cases h3 : q0 = 7 + m
      · exact ⟨false, true, by omega, fun _ => rfl,
          hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
            (hasR2Corners_symm (insert_block_yz_pp h62 (block_M2m le_rfl (by omega))))⟩
      · by_cases h4 : q0 = 6 + m
        · exact ⟨false, true, by omega, fun _ => rfl,
            hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
              (hasR2Corners_symm (insert_block_yz_pq h62 (block_M2m (a := m) (by omega) le_rfl)))⟩
        · by_cases h5 : q0 ≤ 3 + m
          · exact ⟨true, false, fun _ => rfl, by omega,
              hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                (insert_block_yz_pq h53 (block_M2m (a := m + 1 - (q0 - 3)) (by omega) (by omega)))⟩
          · exact ⟨false, true, by omega, fun _ => rfl,
              hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                (hasR2Corners_symm (insert_block_yz_pq h53 (block_M2m (a := q0 - 5) (by omega) (by omega))))⟩

private lemma h2_all_twos_base_33_ev {e0 tWA : ℕ} (he0 : 4 + 2 * tWA = e0) :
    ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ 10 + tWA - 2 →
      ∃ hpp hqq : Bool, (q0 ≤ 3 → hpp = true) ∧ (10 + tWA - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners (10 + 2 * tWA) (10 + tWA - q0) q0 {e0, 3, 3}
          (Multiset.replicate (5 + tWA) 2) hpp hqq true := by
  intro q0 hq0a hq0b
  rcases s0_family_433 with ⟨h82, h73, h64, h55⟩
  have hb_eq : ∀ {d' p' q' : ℕ} {hpp hqq : Bool} (tP tQ : ℕ), tP + tQ = tWA →
      HasR2Corners d' p' q' ((4 + 2 * (tP + tQ)) ::ₘ {3, 3}) (Multiset.replicate (5 + tP + tQ) 2) hpp hqq true →
      HasR2Corners d' p' q' {e0, 3, 3} (Multiset.replicate (5 + tWA) 2) hpp hqq true :=
    fun tP tQ ht hc => hasR2Corners_cast rfl rfl rfl (by rw [ht, he0]; rfl) (by congr 1; omega) hc
  by_cases h1 : q0 = 2
  · subst h1
    have hc := r2_seed_to_corners (r2_seed_opWA_P_iter tWA (by omega) 0 h82)
    exact ⟨true, false, fun _ => rfl, by omega,
      hasR2Corners_cast rfl (by omega) rfl
        (by simp [List.ofFn_succ, multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add, he0])
        (by rw [← Multiset.replicate_add]; congr 1; omega) hc⟩
  · by_cases h2 : q0 = 8 + tWA
    · have hc := hasR2Corners_symm (r2_seed_to_corners (r2_seed_opWA_P_iter tWA (by omega) 0 h82))
      exact ⟨false, true, by omega, fun _ => rfl,
        hasR2Corners_cast rfl (by omega) (by omega)
          (by simp [List.ofFn_succ, multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add, he0])
          (by rw [← Multiset.replicate_add]; congr 1; omega) hc⟩
    · by_cases h3 : q0 ≤ 3 + tWA
      · exact ⟨true, false, fun _ => rfl, by omega,
          hb_eq (tWA - (q0 - 3)) (q0 - 3) (by omega)
            (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
              (h3_all_twos_lift1PQ (tWA - (q0 - 3)) (q0 - 3) (by omega) h73))⟩
      · by_cases h4 : q0 ≤ 4 + tWA
        · exact ⟨true, false, fun _ => rfl, by omega,
            hb_eq (tWA - (q0 - 4)) (q0 - 4) (by omega)
              (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
                (h3_all_twos_lift1PQ (tWA - (q0 - 4)) (q0 - 4) (by omega) h64))⟩
        · by_cases h5 : q0 ≤ 5 + tWA
          · exact ⟨true, true, fun _ => rfl, fun _ => rfl,
              hb_eq (tWA - (q0 - 5)) (q0 - 5) (by omega)
                (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
                  (h3_all_twos_lift1PQ (tWA - (q0 - 5)) (q0 - 5) (by omega) h55))⟩
          · by_cases h6 : q0 ≤ 6 + tWA
            · exact ⟨false, true, by omega, fun _ => rfl,
                hb_eq tWA 0 (by omega)
                  (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
                    (hasR2Corners_symm (h3_all_twos_lift1PQ tWA 0 (by omega) h64)))⟩
            · exact ⟨false, true, by omega, fun _ => rfl,
                hb_eq tWA 0 (by omega)
                  (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
                    (hasR2Corners_symm (h3_all_twos_lift1PQ tWA 0 (by omega) h73)))⟩

private lemma h2_all_twos_full_2odds {B2 evens4 twos : List ℕ} {o1 o2 s q : ℕ}
    (hpart : (B2 : Multiset ℕ) = ({o1, o2} : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hlen : B2.length = 2 + evens4.length + twos.length)
    (hsum : B2.sum = o1 + o2 + evens4.sum + twos.sum) (htw_sum : twos.sum = 2 * twos.length)
    (ho1 : 3 ≤ o1 ∧ o1 % 2 = 1) (ho2 : 3 ≤ o2 ∧ o2 % 2 = 1) (hge12 : o1 ≥ o2)
    (hev_s : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0) (htw_s : ∀ x ∈ twos, x = 2)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners B2.sum (B2.sum - s - q) q (B2 : Multiset ℕ)
        (Multiset.replicate (B2.length + s + 2) 2) hpp hqq true := by
  have hes_all : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have := hev_s x h1; omega
    · have := htw_s x h2; omega
  have h2s := h3_all_twos_halves_sum (evens4 ++ twos) hes_all
  by_cases ho1_5 : 5 ≤ o1
  · obtain ⟨t1, ht1⟩ : ∃ t1, 5 + 2 * t1 = o1 := ⟨(o1 - 5) / 2, by omega⟩
    obtain ⟨t2, ht2⟩ : ∃ t2, 3 + 2 * t2 = o2 := ⟨(o2 - 3) / 2, by omega⟩
    by_cases ht_pos : 1 ≤ t1 + t2
    · refine h2_all_twos_full_finish_ev (d0 := 8 + 2 * (t1 + t2)) (cur0 := 8 + (t1 + t2))
        (k0 := 4 + t1 + t2) (b0 := {o1, o2}) (evens4 ++ twos) hes_all (by omega)
        (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
        (by rw [hpart]; simp only [← Multiset.coe_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        ?_ hqa hqb
      intro q0 hq0a hq0b
      rcases h2_seed53_mr_interval t1 t2 0 0 (by omega) q0 hq0a (by omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
      exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega),
        fun _ h => hp1 h, fun _ h => hp2 (by omega),
        hasR2Corners_cast (by omega) (by omega) rfl (by simp [ht1, ht2]) (by simp) hres⟩
    · have ho1_eq : o1 = 5 := by omega
      have ho2_eq : o2 = 3 := by omega
      match evens4 with
      | [] => simp at hsum hlen; omega
      | e0 :: erest =>
        have he0 := hev_s e0 List.mem_cons_self
        obtain ⟨m, hm2, hm_eq⟩ : ∃ m, 2 ≤ m ∧ 2 * m = e0 := ⟨e0 / 2, by omega, by omega⟩
        have herest : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
          hes_all x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        have h2s2 := h3_all_twos_halves_sum (erest ++ twos) herest
        simp only [List.sum_cons, List.length_cons] at hsum hlen
        exact h2_all_twos_full_finish_ev (d0 := 8 + 2 * m) (cur0 := 8 + (m + 1)) (k0 := 4 + m)
          (b0 := {5, 3, e0}) (erest ++ twos) herest (by omega) (by simp; omega)
          (by simp at h2s2 ⊢; omega) (by simp at h2s2 ⊢; omega)
          (by rw [hpart, ho1_eq, ho2_eq]; simp only [multiset_coe_cons_eq, ← Multiset.coe_add,
            Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (fun q0 h1 h2 => by
            rcases h2_all_twos_base_53_ev hm2 hm_eq q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
            exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2, hres⟩) hqa hqb
  · have ho1_3 : o1 = 3 := by omega
    have ho2_3 : o2 = 3 := by omega
    match evens4 with
    | [] => simp at hsum hlen; omega
    | e0 :: erest =>
      have he0 := hev_s e0 List.mem_cons_self
      obtain ⟨tWA, htWA⟩ : ∃ tWA, 4 + 2 * tWA = e0 := ⟨(e0 - 4) / 2, by omega⟩
      have herest : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
        hes_all x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      have h2s2 := h3_all_twos_halves_sum (erest ++ twos) herest
      simp only [List.sum_cons, List.length_cons] at hsum hlen
      exact h2_all_twos_full_finish_ev (d0 := 10 + 2 * tWA) (cur0 := 10 + tWA) (k0 := 5 + tWA)
        (b0 := {e0, 3, 3}) (erest ++ twos) herest (by omega) (by simp; omega)
        (by simp at h2s2 ⊢; omega) (by simp at h2s2 ⊢; omega)
        (by rw [hpart, ho1_3, ho2_3]; simp only [multiset_coe_cons_eq, ← Multiset.coe_add,
          Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (fun q0 h1 h2 => by
          rcases h2_all_twos_base_33_ev htWA q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
          exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2, hres⟩) hqa hqb

private lemma h2_all_twos_base_4_ev {e0 m : ℕ} (hm2 : 2 ≤ m) (he0 : 2 * m = e0) :
    ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ 12 + (m + 1) - 2 →
      ∃ hpp hqq : Bool, (q1 ≤ 3 → hpp = true) ∧ (12 + (m + 1) - 3 ≤ q1 → hqq = true) ∧
        HasR2Corners (12 + 2 * m) (12 + (m + 1) - q1) q1 {3, 3, 3, 3, e0}
          (Multiset.replicate (6 + m) 2) hpp hqq true := by
  intro q1 hq1a hq1b
  rcases s0_family_3333 with ⟨h102s, h93s, h84s, h66s⟩
  have h102 := r2_seed_to_corners h102s; have h93 := r2_seed_to_corners h93s
  have h84 := r2_seed_to_corners h84s; have h66 := r2_seed_to_corners h66s
  have hb_eq : ((List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0) + {2 * m} = {3, 3, 3, 3, e0} := by
    rw [he0, ofFn_fin4]
    simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3, add_zero,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hc_eq : Multiset.replicate 6 2 + Multiset.replicate m 2 = Multiset.replicate (6 + m) 2 := by
    rw [← Multiset.replicate_add]
  by_cases h1 : q1 = 2
  · subst h1; exact ⟨true, false, fun _ => rfl, by omega,
      hasR2Corners_cast rfl (by omega) rfl hb_eq hc_eq (insert_block_yz_pp h102 (block_M2m le_rfl (by omega)))⟩
  · by_cases h2 : q1 = 11 + m
    · exact ⟨false, true, by omega, fun _ => rfl,
        hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
          (hasR2Corners_symm (insert_block_yz_pp h102 (block_M2m le_rfl (by omega))))⟩
    · by_cases h3 : q1 ≤ 2 + m
      · exact ⟨true, false, fun _ => rfl, by omega,
          hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
            (insert_block_yz_pq h102 (block_M2m (a := m + 1 - (q1 - 2)) (by omega) (by omega)))⟩
      · by_cases h4 : q1 ≤ 3 + m
        · exact ⟨true, false, fun _ => rfl, by omega,
            hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
              (insert_block_yz_pq h93 (block_M2m (a := m + 1 - (q1 - 3)) (by omega) (by omega)))⟩
        · by_cases h5 : q1 ≤ 4 + m
          · exact ⟨true, false, fun _ => rfl, by omega,
              hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                (insert_block_yz_pq h84 (block_M2m (a := m + 1 - (q1 - 4)) (by omega) (by omega)))⟩
          · by_cases h6 : q1 ≤ 6 + m
            · exact ⟨true, true, fun _ => rfl, fun _ => rfl,
                hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                  (insert_block_yz_pq h66 (block_M2m (a := m + 1 - (q1 - 6)) (by omega) (by omega)))⟩
            · by_cases h7 : q1 ≤ 8 + m
              · exact ⟨false, true, by omega, fun _ => rfl,
                  hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                    (hasR2Corners_symm (insert_block_yz_pq h84 (block_M2m (a := q1 - 8) (by omega) (by omega))))⟩
              · by_cases h8 : q1 ≤ 9 + m
                · exact ⟨false, true, by omega, fun _ => rfl,
                    hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                      (hasR2Corners_symm (insert_block_yz_pq h93 (block_M2m (a := q1 - 9) (by omega) (by omega))))⟩
                · exact ⟨false, true, by omega, fun _ => rfl,
                    hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                      (hasR2Corners_symm (insert_block_yz_pq h102 (block_M2m (a := q1 - 10) (by omega) (by omega))))⟩

private lemma h2_all_twos_base_333333 :
    ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ 17 - 2 →
      ∃ hpp hqq : Bool, (q1 ≤ 3 → hpp = true) ∧ (17 - 3 ≤ q1 → hqq = true) ∧
        HasR2Corners 18 (17 - q1) q1 {3, 3, 3, 3, 3, 3} (Multiset.replicate 9 2) hpp hqq true := by
  intro q1 hq1a hq1b
  rcases s0_family_3333 with ⟨h102s, h93s, h84s, h66s⟩
  have h102 := r2_seed_to_corners h102s; have h93 := r2_seed_to_corners h93s
  have h84 := r2_seed_to_corners h84s; have h66 := r2_seed_to_corners h66s
  have hb33 := block_Mo1o2 (o₁ := 3) (o₂ := 3) (r := 3) le_rfl le_rfl rfl rfl
  have hb_eq : ((List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0) + {3, 3} = {3, 3, 3, 3, 3, 3} := by
    rw [ofFn_fin4]
    simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3, add_zero,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hc_eq : Multiset.replicate 6 2 + Multiset.replicate 3 2 = Multiset.replicate 9 2 := by
    rw [← Multiset.replicate_add]
  interval_cases q1
  · exact ⟨true, false, fun _ => rfl, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pp h102 hb33)⟩
  · exact ⟨true, false, fun _ => rfl, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pq h102 hb33)⟩
  · exact ⟨true, false, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pq h93 hb33)⟩
  · exact ⟨true, false, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pq h84 hb33)⟩
  · exact ⟨true, false, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pq (hasR2Corners_symm h102) hb33))⟩
  · exact ⟨true, true, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pq h66 hb33)⟩
  · exact ⟨true, false, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pq (hasR2Corners_symm h84) hb33))⟩
  · exact ⟨false, true, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pq (hasR2Corners_symm h84) hb33)⟩
  · exact ⟨true, true, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pq h66 hb33))⟩
  · exact ⟨false, true, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (insert_block_yz_pq (hasR2Corners_symm h102) hb33)⟩
  · exact ⟨false, true, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pq h84 hb33))⟩
  · exact ⟨false, true, by decide, by decide, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pq h93 hb33))⟩
  · exact ⟨false, true, by decide, fun _ => rfl, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pq h102 hb33))⟩
  · exact ⟨false, true, by decide, fun _ => rfl, hasR2Corners_cast rfl rfl rfl hb_eq hc_eq (hasR2Corners_symm (insert_block_yz_pp h102 hb33))⟩

private lemma h2_all_twos_full_4odds_pos {B2 orest evens4 twos : List ℕ} {o1 o2 o3 o4 t1 t2 t3 t4 s q : ℕ}
    (hpart : (B2 : Multiset ℕ) =
      ({o1, o2, o3, o4} : Multiset ℕ) + (orest : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hlen : B2.length = 4 + orest.length + evens4.length + twos.length)
    (hsum : B2.sum = o1 + o2 + o3 + o4 + orest.sum + evens4.sum + twos.sum)
    (ht1 : 3 + 2 * t1 = o1) (ht2 : 3 + 2 * t2 = o2) (ht3 : 3 + 2 * t3 = o3) (ht4 : 3 + 2 * t4 = o4)
    (ht_pos : 1 ≤ t1 + t2 + t3 + t4)
    (_hge12 : o1 ≥ o2) (hge23 : o2 ≥ o3) (hge34 : o3 ≥ o4)
    (horest_le : ∀ x ∈ orest, 3 ≤ x ∧ x % 2 = 1 ∧ x ≤ o4) (horest_even : orest.length % 2 = 0)
    (hes_all : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners B2.sum (B2.sum - s - q) q (B2 : Multiset ℕ)
        (Multiset.replicate (B2.length + s + 2) 2) hpp hqq true := by
  let tWA := t1 + t2 + t3 + t4
  have h2s := h3_all_twos_halves_sum (evens4 ++ twos) hes_all
  let ps := pairUpList orest
  rcases pairUpList_spec orest horest_even with ⟨hp_fl, hp_sum, hp_mem, hp_h, hp_len⟩
  have hps_len : ps.length * 2 = orest.length := hp_len
  have hps_odd : (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum * 2 = orest.sum :=
    hp_h (fun v hv => (horest_le v hv).2.1)
  have hps_ok : ∀ pr ∈ ps, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧
      pr.1 + pr.2 + 8 ≤ 2 * (12 + tWA) := fun pr hpr => by
    rcases hp_mem pr hpr with ⟨h1, h2⟩
    have s1 := horest_le pr.1 h1; have s2 := horest_le pr.2 h2; dsimp only [tWA]; omega
  have hbase4 : ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ 12 + tWA - 2 →
      ∃ hpp hqq : Bool, (q1 ≤ 3 → hpp = true) ∧ (12 + tWA - 3 ≤ q1 → hqq = true) ∧
        HasR2Corners (12 + 2 * tWA) (12 + tWA - q1) q1 {o1, o2, o3, o4}
          (Multiset.replicate (6 + tWA) 2) hpp hqq true := by
    intro q1 hq1a hq1b
    rcases h2_seed3333_mr_interval t1 t2 t3 t4 0 0 ht_pos q1 hq1a (by dsimp only [tWA] at hq1b; omega) with
      ⟨hpp, hqq, hp1, hp2, hres⟩
    exact ⟨hpp, hqq, hp1, fun h => hp2 (by dsimp only [tWA] at h; omega),
      hasR2Corners_cast (by dsimp only [tWA]; omega) (by dsimp only [tWA]; omega) rfl
        (by simp [ht1, ht2, ht3, ht4]) (by dsimp only [tWA]; simp) hres⟩
  have hmid : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (12 + tWA) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧
        (q0 = (12 + tWA) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 → hqq = true) ∧
        (evens4 ++ twos = [] → q0 ≤ 3 → hpp = true) ∧
        (evens4 ++ twos = [] → (12 + tWA) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 3 ≤ q0 → hqq = true) ∧
        HasR2Corners (12 + 2 * tWA + orest.sum)
          ((12 + tWA) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - q0) q0
          ({o1, o2, o3, o4} + (orest : Multiset ℕ))
          (Multiset.replicate (6 + tWA + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum) 2) hpp hqq true := by
    intro q0 hq0a hq0b
    rcases corners_peel_odd_list_gen ps (by omega) hps_ok hbase4 q0 hq0a hq0b with ⟨hpp, hqq, hp1, hp2, hres⟩
    exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2,
      hasR2Corners_cast (by rw [hp_sum]) rfl rfl (by rw [hp_fl]) (by rw [← Multiset.replicate_add]) hres⟩
  refine h2_all_twos_full_finish_ev (evens4 ++ twos) hes_all (by omega)
    (by dsimp only [tWA]; simp; omega) (by dsimp only [tWA]; simp at h2s ⊢; omega)
    (by dsimp only [tWA]; simp at h2s ⊢; omega)
    (by rw [hpart]; simp only [← Multiset.coe_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    hmid hqa hqb

private lemma h2_all_twos_full_4odds_all3 {B2 orest evens4 twos : List ℕ} {s q : ℕ}
    (hpart : (B2 : Multiset ℕ) =
      ({3, 3, 3, 3} : Multiset ℕ) + (orest : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hlen : B2.length = 4 + orest.length + evens4.length + twos.length)
    (hsum : B2.sum = 12 + orest.sum + evens4.sum + twos.sum) (htw_sum : twos.sum = 2 * twos.length)
    (hall3 : ∀ x ∈ orest, x = 3) (horest_even : orest.length % 2 = 0)
    (hev_s : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0) (htw_s : ∀ x ∈ twos, x = 2)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners B2.sum (B2.sum - s - q) q (B2 : Multiset ℕ)
        (Multiset.replicate (B2.length + s + 2) 2) hpp hqq true := by
  have hes_all : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have := hev_s x h1; omega
    · have := htw_s x h2; omega
  match evens4 with
  | e0 :: erest =>
    have he0 := hev_s e0 List.mem_cons_self
    obtain ⟨m, hm2, hm_eq⟩ : ∃ m, 2 ≤ m ∧ 2 * m = e0 := ⟨e0 / 2, by omega, by omega⟩
    have herest : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
      hes_all x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
    have h2s2 := h3_all_twos_halves_sum (erest ++ twos) herest
    simp only [List.sum_cons, List.length_cons] at hsum hlen
    let ps := pairUpList orest
    rcases pairUpList_spec orest horest_even with ⟨hp_fl, hp_sum, hp_mem, hp_h, hp_len⟩
    have hps_len : ps.length * 2 = orest.length := hp_len
    have hps_odd : (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum * 2 = orest.sum :=
      hp_h (fun v hv => by rw [hall3 v hv])
    have hps_ok : ∀ pr ∈ ps, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧
        pr.1 + pr.2 + 8 ≤ 2 * (12 + (m + 1)) := fun pr hpr => by
      rcases hp_mem pr hpr with ⟨h1, h2⟩
      have s1 := hall3 pr.1 h1; have s2 := hall3 pr.2 h2; omega
    have hmid : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (12 + (m + 1)) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 →
        ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧
          (q0 = (12 + (m + 1)) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 → hqq = true) ∧
          (erest ++ twos = [] → q0 ≤ 3 → hpp = true) ∧
          (erest ++ twos = [] → (12 + (m + 1)) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 3 ≤ q0 → hqq = true) ∧
          HasR2Corners (12 + 2 * m + orest.sum)
            ((12 + (m + 1)) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - q0) q0
            ({3, 3, 3, 3, e0} + (orest : Multiset ℕ))
            (Multiset.replicate (6 + m + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum) 2) hpp hqq true := by
      intro q0 hq0a hq0b
      rcases corners_peel_odd_list_gen ps (by omega) hps_ok (h2_all_twos_base_4_ev hm2 hm_eq) q0 hq0a hq0b with
        ⟨hpp, hqq, hp1, hp2, hres⟩
      exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2,
        hasR2Corners_cast (by rw [hp_sum]) rfl rfl (by rw [hp_fl]) (by rw [← Multiset.replicate_add]) hres⟩
    exact h2_all_twos_full_finish_ev (erest ++ twos) herest (by omega) (by simp; omega)
      (by simp at h2s2 ⊢; omega) (by simp at h2s2 ⊢; omega)
      (by rw [hpart]; simp only [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.insert_eq_cons,
        ← Multiset.singleton_add]; ac_rfl) hmid hqa hqb
  | [] =>
    match orest with
    | [] => simp at hsum hlen; omega
    | [_] => simp at horest_even
    | o5 :: o6 :: orest2 =>
      have ho5 : o5 = 3 := hall3 o5 List.mem_cons_self
      have ho6 : o6 = 3 := hall3 o6 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hor2_even : orest2.length % 2 = 0 := by simp at horest_even; omega
      let ps := pairUpList orest2
      rcases pairUpList_spec orest2 hor2_even with ⟨hp_fl, hp_sum, hp_mem, hp_h, hp_len⟩
      have hps_len : ps.length * 2 = orest2.length := hp_len
      have hps_odd : (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum * 2 = orest2.sum :=
        hp_h (fun v hv => by rw [hall3 v (by simp [hv])])
      have hps_ok : ∀ pr ∈ ps, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧
          pr.1 + pr.2 + 8 ≤ 2 * 17 := fun pr hpr => by
        rcases hp_mem pr hpr with ⟨h1, h2⟩
        have s1 := hall3 pr.1 (by simp [h1]); have s2 := hall3 pr.2 (by simp [h2]); omega
      have hmid : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ 17 + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 →
          ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧
            (q0 = 17 + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 2 → hqq = true) ∧
            (twos = [] → q0 ≤ 3 → hpp = true) ∧
            (twos = [] → 17 + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - 3 ≤ q0 → hqq = true) ∧
            HasR2Corners (18 + orest2.sum)
              (17 + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length - q0) q0
              ({3, 3, 3, 3, 3, 3} + (orest2 : Multiset ℕ))
              (Multiset.replicate (9 + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum) 2) hpp hqq true := by
        intro q0 hq0a hq0b
        rcases corners_peel_odd_list_gen ps (by omega) hps_ok h2_all_twos_base_333333 q0 hq0a hq0b with
          ⟨hpp, hqq, hp1, hp2, hres⟩
        exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2,
          hasR2Corners_cast (by rw [hp_sum]) rfl rfl (by rw [hp_fl]) (by rw [← Multiset.replicate_add]) hres⟩
      have htw_spec2 : ∀ x ∈ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by have := htw_s x hx; omega
      have h2tw := h3_all_twos_halves_sum twos htw_spec2
      simp only [List.sum_cons, List.length_cons, List.sum_nil, List.length_nil, add_zero] at hsum hlen
      exact h2_all_twos_full_finish_ev twos htw_spec2 (by omega) (by omega)
        (by omega) (by omega)
        (by rw [hpart, ho5, ho6]
            simp only [multiset_coe_cons_eq, Multiset.coe_nil, add_zero, Multiset.insert_eq_cons,
              ← Multiset.singleton_add]; ac_rfl) hmid hqa hqb

/-- Full-interval `[2, cur - 2]` solver for `m = 0, r = 0` (`B2` all `≥ 2`, even excess `≥ 6`). -/
private lemma h2_all_twos_full_interval (B2 : List ℕ) (hB2 : ∀ x ∈ B2, 2 ≤ x) {s : ℕ}
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + 2 * s + 4) :
    let d := B2.sum
    let k := B2.length + s + 2
    let cur := B2.sum - s
    ∀ q : ℕ, 2 ≤ q → q ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (cur - 3 ≤ q → hqq = true) ∧
        HasR2Corners d (cur - q) q (B2 : Multiset ℕ) (Multiset.replicate k 2) hpp hqq true := by
  intro d k cur q hqa hqb
  rcases h2_partition_ge2 B2 hB2 with ⟨odds, evens4, twos, hpart, hod_sort, hod_s, hev_sort, hev_s, htw_s⟩
  have hlen : B2.length = odds.length + evens4.length + twos.length := by
    have := congrArg Multiset.card hpart; simp at this; omega
  have hsum : B2.sum = odds.sum + evens4.sum + twos.sum := by
    have := congrArg Multiset.sum hpart; simp at this; omega
  have htw_sum : twos.sum = 2 * twos.length := by
    have hrep : twos = List.replicate twos.length 2 := List.eq_replicate_iff.mpr ⟨rfl, htw_s⟩
    conv_lhs => rw [hrep]; rw [List.sum_replicate, smul_eq_mul, mul_comm]
  have hev_even : evens4.sum % 2 = 0 := list_sum_mod2_of_even evens4 (fun x hx => (hev_s x hx).2)
  have hod_par : odds.sum % 2 = odds.length % 2 := list_sum_mod2_of_odd odds (fun x hx => (hod_s x hx).2)
  have hod_even_len : odds.length % 2 = 0 := by omega
  match odds with
  | [] =>
    simp only [List.sum_nil, List.length_nil, zero_add] at hsum hlen
    exact h2_all_twos_full_0odds (by simpa using hpart) hlen hsum htw_sum hev_sort hev_s htw_s hs1 hex hqa hqb
  | [_] => simp at hod_even_len
  | [o1, o2] =>
    have ho1 := hod_s o1 List.mem_cons_self
    have ho2 := hod_s o2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hge12 : o1 ≥ o2 := (List.pairwise_cons.mp hod_sort).1 o2 List.mem_cons_self
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, add_zero] at hsum hlen
    exact h2_all_twos_full_2odds
      (by rw [hpart]; simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]; rfl)
      (by omega) (by omega) htw_sum ho1 ho2 hge12 hev_s htw_s hs1 hex hqa hqb
  | [_, _, _] => simp at hod_even_len
  | o1 :: o2 :: o3 :: o4 :: orest =>
    have ho1 := hod_s o1 List.mem_cons_self
    have ho2 := hod_s o2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have ho3 := hod_s o3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have ho4 := hod_s o4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hge12 : o1 ≥ o2 := (List.pairwise_cons.mp hod_sort).1 o2 List.mem_cons_self
    have hge23 : o2 ≥ o3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hod_sort).2).1 o3 List.mem_cons_self
    have hge34 : o3 ≥ o4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hod_sort).2).2).1 o4 List.mem_cons_self
    have horest_le : ∀ x ∈ orest, 3 ≤ x ∧ x % 2 = 1 ∧ x ≤ o4 := fun x hx =>
      ⟨(hod_s x (by simp [hx])).1, (hod_s x (by simp [hx])).2,
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hod_sort).2).2).2).1 x hx⟩
    have horest_even : orest.length % 2 = 0 := by simp at hod_even_len; omega
    have hes_all : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · have := hev_s x h1; omega
      · have := htw_s x h2; omega
    simp only [List.sum_cons, List.length_cons] at hsum hlen
    have hpart4 : (B2 : Multiset ℕ) =
        ({o1, o2, o3, o4} : Multiset ℕ) + (orest : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ) := by
      rw [hpart]; simp only [multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    obtain ⟨t1, ht1⟩ : ∃ t1, 3 + 2 * t1 = o1 := ⟨(o1 - 3) / 2, by omega⟩
    obtain ⟨t2, ht2⟩ : ∃ t2, 3 + 2 * t2 = o2 := ⟨(o2 - 3) / 2, by omega⟩
    obtain ⟨t3, ht3⟩ : ∃ t3, 3 + 2 * t3 = o3 := ⟨(o3 - 3) / 2, by omega⟩
    obtain ⟨t4, ht4⟩ : ∃ t4, 3 + 2 * t4 = o4 := ⟨(o4 - 3) / 2, by omega⟩
    by_cases ht_pos : 1 ≤ t1 + t2 + t3 + t4
    · exact h2_all_twos_full_4odds_pos hpart4 (by omega) (by omega) ht1 ht2 ht3 ht4 ht_pos
        hge12 hge23 hge34 horest_le horest_even hes_all hs1 hex hqa hqb
    · have ho1_3 : o1 = 3 := by omega
      have ho2_3 : o2 = 3 := by omega
      have ho3_3 : o3 = 3 := by omega
      have ho4_3 : o4 = 3 := by omega
      have hall3 : ∀ x ∈ orest, x = 3 := fun x hx => by have := horest_le x hx; omega
      rw [ho1_3, ho2_3, ho3_3, ho4_3] at hpart4
      exact h2_all_twos_full_4odds_all3 hpart4 (by omega) (by omega) htw_sum hall3 horest_even
        hev_s htw_s hs1 hex hqa hqb

private lemma h2_twos_ones_case_even_big {B2 B2r : List ℕ} {b_max b_red m r s q : ℕ}
    (hperm : List.Perm (b_max :: B2r) B2)
    (hlen_r : B2r.length + 1 = B2.length) (hsum_r : b_max + B2r.sum = B2.sum)
    (hB2r : ∀ x ∈ B2r, 2 ≤ x) (hbred_eq : b_red + m + r = b_max)
    (hbred3 : 3 ≤ b_red) (hpar : b_red % 2 = 0)
    (hsum_red : B2r.sum - 2 * B2r.length + (b_red - 2) = 2 * s + 4)
    (h2r : 2 * B2r.length ≤ B2r.sum) (hrest_big : 6 ≤ B2r.sum - 2 * B2r.length)
    (_hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + m + r + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum + r - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum + r - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners (B2.sum + r) (B2.sum + r - s - q) q
        ((B2 : Multiset ℕ) + Multiset.replicate r 1)
        (Multiset.replicate (B2.length + r + s + 2) 2 + Multiset.replicate m 1) hpp hqq true := by
  have hB2r_len : 1 ≤ B2r.length := by
    cases h : B2r with
    | nil => rw [h] at hrest_big; simp at hrest_big
    | cons _ _ => simp
  obtain ⟨u, hu2, hu_eq⟩ : ∃ u, 2 ≤ u ∧ 2 * u = b_red := ⟨b_red / 2, by omega, by omega⟩
  obtain ⟨sr, hsr1, hsr_eq⟩ : ∃ sr, 1 ≤ sr ∧ B2r.sum = 2 * B2r.length + 2 * sr + 4 :=
    ⟨(B2r.sum - 2 * B2r.length - 4) / 2, by omega, by omega⟩
  have hbase_r : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ B2r.sum - sr - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = B2r.sum - sr - 2 → hqq = true) ∧
        HasR2Corners B2r.sum (B2r.sum - sr - q0) q0 (B2r : Multiset ℕ) (Multiset.replicate (B2r.length + sr + 2) 2) hpp hqq true :=
    fun q0 h1 h2 => by
      rcases h2_all_twos_full_interval B2r hB2r hsr1 hsr_eq q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
      exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), hres⟩
  rcases corners_peel_m2m_mr_step (u := u) (m0 := m) (r0 := r) (by omega) (by omega) hbase_r q hqa
    (by omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
  refine ⟨hpp, hqq, hp1, fun h => hp2 (by omega),
    hasR2Corners_cast (by omega) (by omega) rfl ?_ ?_ hres⟩
  · have hb_ms : (B2r : Multiset ℕ) + {b_max} = (B2 : Multiset ℕ) := by
      have := Multiset.coe_eq_coe.mpr hperm
      simpa [multiset_coe_cons_eq, ← Multiset.singleton_add, add_comm] using this
    rw [show 2 * u + m + r = b_max by omega, ← hb_ms]; simp only [← Multiset.singleton_add]; ac_rfl
  · rw [← add_assoc, ← Multiset.replicate_add]; congr 2; omega

private lemma h2_twos_ones_even_small_od_nil {B2r od_r ev_r tw_r : List ℕ} {m r : ℕ}
    (hpart_r : (B2r : Multiset ℕ) = (od_r : Multiset ℕ) + (ev_r : Multiset ℕ) + (tw_r : Multiset ℕ))
    (hlen_rp : B2r.length = od_r.length + ev_r.length + tw_r.length)
    (hsum_rp : B2r.sum = od_r.sum + ev_r.sum + tw_r.sum) (htw_rsum : tw_r.sum = 2 * tw_r.length)
    (hod_rs : ∀ x ∈ od_r, 3 ≤ x ∧ x % 2 = 1) (hev_rs : ∀ x ∈ ev_r, 4 ≤ x ∧ x % 2 = 0)
    (hB2r_big : ∀ x ∈ B2r, 3 ≤ x → m + r + 3 ≤ x) (hmr_pos : 1 ≤ m + r)
    (hrest_ev : (B2r.sum - 2 * B2r.length) % 2 = 0) (h2r : 2 * B2r.length ≤ B2r.sum)
    (hrest_sm : ¬ 6 ≤ B2r.sum - 2 * B2r.length) : od_r = [] := by
  have hev_mod := list_sum_mod2_of_even ev_r (fun x hx => (hev_rs x hx).2)
  have hod_mod := list_sum_mod2_of_odd od_r (fun x hx => (hod_rs x hx).2)
  have hev_ge2 := list_two_mul_len_le_sum ev_r (fun x hx => by have := (hev_rs x hx).1; omega)
  match od_r with
  | [] => rfl
  | [_] => simp at hsum_rp hlen_rp hod_mod; omega
  | a1 :: a2 :: rest_o =>
    exfalso
    have ha1_mem : a1 ∈ B2r := Multiset.mem_coe.mp (by rw [hpart_r]; simp)
    have ha2_mem : a2 ∈ B2r := Multiset.mem_coe.mp (by rw [hpart_r]; simp)
    have ha1_5 : 5 ≤ a1 := by
      have s1 := hod_rs a1 List.mem_cons_self
      have s2 := hB2r_big a1 ha1_mem s1.1; omega
    have ha2_5 : 5 ≤ a2 := by
      have s1 := hod_rs a2 (List.mem_cons_of_mem _ List.mem_cons_self)
      have s2 := hB2r_big a2 ha2_mem s1.1; omega
    have hr_ge := list_two_mul_len_le_sum rest_o (fun x hx => by have := (hod_rs x (by simp [hx])).1; omega)
    simp only [List.sum_cons, List.length_cons] at hsum_rp hlen_rp; omega

private lemma h2_twos_ones_case_even_small {B2 B2r : List ℕ} {b_max b_red m r s q : ℕ}
    (hperm : List.Perm (b_max :: B2r) B2)
    (hlen_r : B2r.length + 1 = B2.length) (hsum_r : b_max + B2r.sum = B2.sum)
    (hB2r : ∀ x ∈ B2r, 2 ≤ x) (hB2r_big : ∀ x ∈ B2r, 3 ≤ x → m + r + 3 ≤ x)
    (hmr_pos : 1 ≤ m + r) (hbred_eq : b_red + m + r = b_max)
    (hbred3 : 3 ≤ b_red) (hpar : b_red % 2 = 0)
    (hsum_red : B2r.sum - 2 * B2r.length + (b_red - 2) = 2 * s + 4)
    (h2r : 2 * B2r.length ≤ B2r.sum) (hrest_sm : ¬ 6 ≤ B2r.sum - 2 * B2r.length)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + m + r + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum + r - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum + r - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners (B2.sum + r) (B2.sum + r - s - q) q
        ((B2 : Multiset ℕ) + Multiset.replicate r 1)
        (Multiset.replicate (B2.length + r + s + 2) 2 + Multiset.replicate m 1) hpp hqq true := by
  have hb_ms : (B2r : Multiset ℕ) + {b_max} = (B2 : Multiset ℕ) := by
    have := Multiset.coe_eq_coe.mpr hperm
    simpa [multiset_coe_cons_eq, ← Multiset.singleton_add, add_comm] using this
  rcases h2_partition_ge2 B2r hB2r with ⟨od_r, ev_r, tw_r, hpart_r, _, hod_rs, _, hev_rs, htw_rs⟩
  have hlen_rp : B2r.length = od_r.length + ev_r.length + tw_r.length := by
    have := congrArg Multiset.card hpart_r; simp at this; omega
  have hsum_rp : B2r.sum = od_r.sum + ev_r.sum + tw_r.sum := by
    have := congrArg Multiset.sum hpart_r; simp at this; omega
  have htw_rsum : tw_r.sum = 2 * tw_r.length := by
    have hrep : tw_r = List.replicate tw_r.length 2 := List.eq_replicate_iff.mpr ⟨rfl, htw_rs⟩
    conv_lhs => rw [hrep]; rw [List.sum_replicate, smul_eq_mul, mul_comm]
  have hod_r_nil : od_r = [] :=
    h2_twos_ones_even_small_od_nil hpart_r hlen_rp hsum_rp htw_rsum hod_rs hev_rs hB2r_big hmr_pos
      (by omega) h2r hrest_sm
  have hB2r_ev : ∀ x ∈ B2r, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    have hm : x ∈ (B2r : Multiset ℕ) := Multiset.mem_coe.mpr hx
    rw [hpart_r, hod_r_nil, Multiset.coe_nil, zero_add] at hm
    rcases Multiset.mem_add.mp hm with h1 | h2
    · have := hev_rs x (Multiset.mem_coe.mp h1); omega
    · have := htw_rs x (Multiset.mem_coe.mp h2); omega
  have h2sr := h3_all_twos_halves_sum B2r hB2r_ev
  by_cases hbred6 : 6 ≤ b_red
  · obtain ⟨tWA, htWA⟩ : ∃ tWA, 6 + 2 * tWA = b_red := ⟨(b_red - 6) / 2, by omega⟩
    have hnil_twa : B2r = [] → 1 ≤ tWA + m := fun hn => by
      subst hn; simp at hsum_red; omega
    have hbase_s6 : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (6 + tWA + m + 2 * r) - 2 →
        ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = (6 + tWA + m + 2 * r) - 2 → hqq = true) ∧
          (B2r = [] → q0 ≤ 3 → hpp = true) ∧ (B2r = [] → (6 + tWA + m + 2 * r) - 3 ≤ q0 → hqq = true) ∧
          HasR2Corners (6 + 2 * tWA + m + 2 * r) ((6 + tWA + m + 2 * r) - q0) q0
            ((6 + 2 * tWA + m + r) ::ₘ Multiset.replicate r 1)
            (Multiset.replicate (3 + tWA + r) 2 + Multiset.replicate m 1) hpp hqq true := fun q0 h1 h2 => by
      rcases h2_seed6_mr_interval tWA m r q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hp3, hq3, hres⟩
      exact ⟨hpp, hqq, hp1, hp2, fun hn => hp3 (hnil_twa hn), fun hn => hq3 (hnil_twa hn), hres⟩
    rcases corners_peel_m2m_list_gen B2r hB2r_ev (d := 6 + 2 * tWA + m + 2 * r)
      (cur := 6 + tWA + m + 2 * r) (by omega) hbase_s6 q hqa
      (by omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
    refine ⟨hpp, hqq, hp1, fun h => hp2 (by omega),
      hasR2Corners_cast (by omega) (by omega) rfl ?_ ?_ hres⟩
    · rw [show 6 + 2 * tWA + m + r = b_max by omega, ← hb_ms]; simp only [← Multiset.singleton_add]; ac_rfl
    · have hk_eq : 3 + tWA + r + (B2r.map (· / 2)).sum = B2.length + r + s + 2 := by omega
      conv_rhs => rw [← hk_eq]
      simp only [Multiset.replicate_add]; ac_rfl
  · have hbred4 : b_red = 4 := by omega
    have htw_ev : ∀ x ∈ tw_r, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by have := htw_rs x hx; omega
    have h2tw := h3_all_twos_halves_sum tw_r htw_ev
    subst hod_r_nil
    simp only [List.sum_nil, List.length_nil, zero_add] at hsum_rp hlen_rp
    match ev_r with
    | [] => simp at hsum_rp hlen_rp; omega
    | [e1] =>
      have he1_6 : e1 = 6 := by simp at hsum_rp hlen_rp; omega
      have hbase6 : ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ 6 - 2 →
          ∃ hpp hqq : Bool, (q1 = 2 → hpp = true) ∧ (q1 = 6 - 2 → hqq = true) ∧
            HasR2Corners 6 (6 - q1) q1 {6} (Multiset.replicate 3 2) hpp hqq true := by
        intro q1 hq1a hq1b
        rcases h2_seed6_mr_interval 0 0 0 q1 hq1a (by omega) with ⟨hpp, hqq, hp1, hp2, _, _, hres⟩
        exact ⟨hpp, hqq, hp1, fun h => hp2 (by omega),
          hasR2Corners_cast (by omega) (by omega) rfl (by simp) (by simp) hres⟩
      have hmid := corners_peel_m2m_mr_step (u := 2) (m0 := m) (r0 := r) (by omega) (by omega) hbase6
      rcases corners_peel_m2m_list_gen tw_r htw_ev (cur := 6 + (2 + 1 + m + 2 * r)) (by omega) (fun q0 h1 h2 => by
          rcases hmid q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
          exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2, hres⟩) q hqa
        (by simp at hsum_rp hlen_rp; omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
      refine ⟨hpp, hqq, hp1, fun h => hp2 (by simp at hsum_rp hlen_rp; omega),
        hasR2Corners_cast (by simp at hsum_rp; omega)
          (by simp at hsum_rp hlen_rp; omega) rfl ?_ ?_ hres⟩
      · rw [← hb_ms, hpart_r, he1_6, show 2 * 2 + m + r = b_max by omega]
        simp only [Multiset.coe_nil, zero_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; ac_rfl
      · have hk_eq : 3 + (2 + r) + (tw_r.map (· / 2)).sum = B2.length + r + s + 2 := by
          simp at hsum_rp hlen_rp; omega
        conv_rhs => rw [← hk_eq]
        simp only [Multiset.replicate_add]; ac_rfl
    | [e1, e2] =>
      have he1_4 : e1 = 4 := by
        have h1 := (hev_rs e1 List.mem_cons_self).1
        have h2 := (hev_rs e2 (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp at hsum_rp hlen_rp; omega
      have he2_4 : e2 = 4 := by
        have h1 := (hev_rs e1 List.mem_cons_self).1
        have h2 := (hev_rs e2 (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp at hsum_rp hlen_rp; omega
      rcases corners_peel_m2m_list_gen tw_r htw_ev (cur := 11 + m + 2 * r) (by omega) (fun q0 h1 h2 => by
          rcases h2_seed44_mr_interval m r q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
          exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2, hres⟩) q hqa
        (by simp at hsum_rp hlen_rp; omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
      refine ⟨hpp, hqq, hp1, fun h => hp2 (by simp at hsum_rp hlen_rp; omega),
        hasR2Corners_cast (by simp at hsum_rp; omega)
          (by simp at hsum_rp hlen_rp; omega) rfl ?_ ?_ hres⟩
      · rw [← hb_ms, hpart_r, he1_4, he2_4, show 4 + m + r = b_max by omega]
        simp only [Multiset.coe_nil, zero_add, multiset_coe_cons_eq, Multiset.insert_eq_cons,
          ← Multiset.singleton_add]; ac_rfl
      · have hk_eq : (6 + r) + (tw_r.map (· / 2)).sum = B2.length + r + s + 2 := by
          simp at hsum_rp hlen_rp; omega
        conv_rhs => rw [← hk_eq]
        simp only [Multiset.replicate_add]; ac_rfl
    | e1 :: e2 :: e3 :: erest =>
      exfalso
      have h1 := (hev_rs e1 List.mem_cons_self).1
      have h2 := (hev_rs e2 (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have h3 := (hev_rs e3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
      have hr_ge := list_two_mul_len_le_sum erest (fun x hx => by have := (hev_rs x (by simp [hx])).1; omega)
      simp only [List.sum_cons, List.length_cons] at hsum_rp hlen_rp; omega

private lemma h2_twos_ones_case_odd_1 {B2 B2r ev_r tw_r : List ℕ} {b_max b_red o2 m r s q : ℕ}
    (hperm : List.Perm (b_max :: B2r) B2)
    (hlen_r : B2r.length + 1 = B2.length) (hsum_r : b_max + B2r.sum = B2.sum)
    (hpart_r : (B2r : Multiset ℕ) = ([o2] : Multiset ℕ) + (ev_r : Multiset ℕ) + (tw_r : Multiset ℕ))
    (hlen_rp : B2r.length = 1 + ev_r.length + tw_r.length)
    (hsum_rp : B2r.sum = o2 + ev_r.sum + tw_r.sum)
    (ho2 : 5 ≤ o2 ∧ o2 % 2 = 1) (hbred_eq : b_red + m + r = b_max)
    (hbred3 : 3 ≤ b_red) (hpar : b_red % 2 ≠ 0) (hmr_pos : 1 ≤ m + r)
    (hes_r : ∀ x ∈ ev_r ++ tw_r, 2 ≤ x ∧ x % 2 = 0)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + m + r + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum + r - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum + r - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners (B2.sum + r) (B2.sum + r - s - q) q
        ((B2 : Multiset ℕ) + Multiset.replicate r 1)
        (Multiset.replicate (B2.length + r + s + 2) 2 + Multiset.replicate m 1) hpp hqq true := by
  have h2sr := h3_all_twos_halves_sum (ev_r ++ tw_r) hes_r
  obtain ⟨t1, ht1⟩ : ∃ t1, 5 + 2 * t1 = o2 := ⟨(o2 - 5) / 2, by omega⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, 3 + 2 * t2 = b_red := ⟨(b_red - 3) / 2, by omega⟩
  rcases corners_peel_m2m_list_gen (ev_r ++ tw_r) hes_r (cur := 8 + (t1 + t2) + m + 2 * r) (by omega)
    (fun q0 h1 h2 => by
      rcases h2_seed53_mr_interval t1 t2 m r (by omega) q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
      exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2, hres⟩) q hqa
    (by simp at h2sr ⊢; omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
  refine ⟨hpp, hqq, hp1, fun h => hp2 (by simp at h2sr ⊢; omega),
    hasR2Corners_cast (by simp; omega) (by simp at h2sr ⊢; omega) rfl ?_ ?_ hres⟩
  · have hb_ms : (B2r : Multiset ℕ) + {b_max} = (B2 : Multiset ℕ) := by
      have := Multiset.coe_eq_coe.mpr hperm
      simpa [multiset_coe_cons_eq, ← Multiset.singleton_add, add_comm] using this
    rw [← hb_ms, hpart_r, ht1, show 3 + 2 * t2 + m + r = b_max by omega]
    simp only [multiset_coe_cons_eq, Multiset.coe_nil, ← Multiset.coe_add, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]; ac_rfl
  · have hk_eq : (4 + t1 + t2 + r) + ((ev_r ++ tw_r).map (· / 2)).sum = B2.length + r + s + 2 := by
      simp at h2sr ⊢; omega
    conv_rhs => rw [← hk_eq]
    simp only [Multiset.replicate_add]; ac_rfl

private lemma h2_twos_ones_case_odd_3 {B2 B2r orest ev_r tw_r : List ℕ}
    {b_max b_red o2 o3 o4 m r s q : ℕ}
    (hperm : List.Perm (b_max :: B2r) B2)
    (hlen_r : B2r.length + 1 = B2.length) (hsum_r : b_max + B2r.sum = B2.sum)
    (hpart_r : (B2r : Multiset ℕ) =
      ((o2 :: o3 :: o4 :: orest : List ℕ) : Multiset ℕ) + (ev_r : Multiset ℕ) + (tw_r : Multiset ℕ))
    (hlen_rp : B2r.length = 3 + orest.length + ev_r.length + tw_r.length)
    (hsum_rp : B2r.sum = o2 + o3 + o4 + orest.sum + ev_r.sum + tw_r.sum)
    (ho2 : 5 ≤ o2 ∧ o2 % 2 = 1) (ho3 : 5 ≤ o3 ∧ o3 % 2 = 1) (ho4 : 5 ≤ o4 ∧ o4 % 2 = 1)
    (_hge23 : o2 ≥ o3) (hge34 : o3 ≥ o4)
    (horest_le : ∀ x ∈ orest, 5 ≤ x ∧ x % 2 = 1 ∧ x ≤ o4) (horest_even : orest.length % 2 = 0)
    (hbred_eq : b_red + m + r = b_max) (hbred3 : 3 ≤ b_red) (hpar : b_red % 2 ≠ 0)
    (hes_r : ∀ x ∈ ev_r ++ tw_r, 2 ≤ x ∧ x % 2 = 0)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + m + r + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum + r - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum + r - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners (B2.sum + r) (B2.sum + r - s - q) q
        ((B2 : Multiset ℕ) + Multiset.replicate r 1)
        (Multiset.replicate (B2.length + r + s + 2) 2 + Multiset.replicate m 1) hpp hqq true := by
  have h2sr := h3_all_twos_halves_sum (ev_r ++ tw_r) hes_r
  obtain ⟨t1, ht1⟩ : ∃ t1, 3 + 2 * t1 = o2 := ⟨(o2 - 3) / 2, by omega⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, 3 + 2 * t2 = o3 := ⟨(o3 - 3) / 2, by omega⟩
  obtain ⟨t3, ht3⟩ : ∃ t3, 3 + 2 * t3 = o4 := ⟨(o4 - 3) / 2, by omega⟩
  obtain ⟨t4, ht4⟩ : ∃ t4, 3 + 2 * t4 = b_red := ⟨(b_red - 3) / 2, by omega⟩
  let ps := pairUpList orest
  rcases pairUpList_spec orest horest_even with ⟨hp_fl, hp_sum, hp_mem, hp_h, hp_len⟩
  have hps_len : ps.length * 2 = orest.length := hp_len
  have hps_odd : (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum * 2 = orest.sum :=
    hp_h (fun v hv => (horest_le v hv).2.1)
  have hps_ok : ∀ pr ∈ ps, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧
      pr.1 + pr.2 + 8 ≤ 2 * (12 + (t1 + t2 + t3 + t4) + m + 2 * r) := fun pr hpr => by
    rcases hp_mem pr hpr with ⟨h1, h2⟩
    have s1 := horest_le pr.1 h1; have s2 := horest_le pr.2 h2; omega
  have hmid := corners_peel_odd_list_gen ps (by omega) hps_ok
    (h2_seed3333_mr_interval t1 t2 t3 t4 m r (by omega))
  rcases corners_peel_m2m_list_gen (ev_r ++ tw_r) hes_r
      (cur := (12 + (t1 + t2 + t3 + t4) + m + 2 * r) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length)
      (by omega) (fun q0 h1 h2 => by
      rcases hmid q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
      exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), fun _ => hp1, fun _ => hp2, hres⟩) q hqa
    (by simp at h2sr ⊢; omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
  refine ⟨hpp, hqq, hp1, fun h => hp2 (by simp at h2sr ⊢; omega),
    hasR2Corners_cast (by rw [hp_sum]; simp; omega)
      (by simp at h2sr ⊢; omega) rfl ?_ ?_ hres⟩
  · have hb_ms : (B2r : Multiset ℕ) + {b_max} = (B2 : Multiset ℕ) := by
      have := Multiset.coe_eq_coe.mpr hperm
      simpa [multiset_coe_cons_eq, ← Multiset.singleton_add, add_comm] using this
    rw [← hb_ms, hpart_r, hp_fl, ht1, ht2, ht3, show 3 + 2 * t4 + m + r = b_max by omega]
    simp only [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]; ac_rfl
  · have hk_eq : (6 + (t1 + t2 + t3 + t4) + r) + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum +
        ((ev_r ++ tw_r).map (· / 2)).sum = B2.length + r + s + 2 := by
      simp at h2sr ⊢; omega
    conv_rhs => rw [← hk_eq]
    simp only [Multiset.replicate_add]; ac_rfl

private lemma h2_twos_ones_case_odd {B2 B2r : List ℕ} {b_max b_red m r s q : ℕ}
    (hperm : List.Perm (b_max :: B2r) B2)
    (hlen_r : B2r.length + 1 = B2.length) (hsum_r : b_max + B2r.sum = B2.sum)
    (hB2r : ∀ x ∈ B2r, 2 ≤ x) (hB2r_big : ∀ x ∈ B2r, 3 ≤ x → m + r + 3 ≤ x)
    (hmr_pos : 1 ≤ m + r) (hbred_eq : b_red + m + r = b_max)
    (hbred3 : 3 ≤ b_red) (hpar : b_red % 2 ≠ 0)
    (hsum_red : B2r.sum - 2 * B2r.length + (b_red - 2) = 2 * s + 4)
    (_h2r : 2 * B2r.length ≤ B2r.sum)
    (hs1 : 1 ≤ s) (hex : B2.sum = 2 * B2.length + m + r + 2 * s + 4)
    (hqa : 2 ≤ q) (hqb : q ≤ B2.sum + r - s - 2) :
    ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (B2.sum + r - s - 3 ≤ q → hqq = true) ∧
      HasR2Corners (B2.sum + r) (B2.sum + r - s - q) q
        ((B2 : Multiset ℕ) + Multiset.replicate r 1)
        (Multiset.replicate (B2.length + r + s + 2) 2 + Multiset.replicate m 1) hpp hqq true := by
  rcases h2_partition_ge2 B2r hB2r with ⟨od_r, ev_r, tw_r, hpart_r, hod_rsort, hod_rs, _, hev_rs, htw_rs⟩
  have hlen_rp : B2r.length = od_r.length + ev_r.length + tw_r.length := by
    have := congrArg Multiset.card hpart_r; simp at this; omega
  have hsum_rp : B2r.sum = od_r.sum + ev_r.sum + tw_r.sum := by
    have := congrArg Multiset.sum hpart_r; simp at this; omega
  have htw_rsum : tw_r.sum = 2 * tw_r.length := by
    have hrep : tw_r = List.replicate tw_r.length 2 := List.eq_replicate_iff.mpr ⟨rfl, htw_rs⟩
    conv_lhs => rw [hrep]; rw [List.sum_replicate, smul_eq_mul, mul_comm]
  have hev_mod := list_sum_mod2_of_even ev_r (fun x hx => (hev_rs x hx).2)
  have hod_mod := list_sum_mod2_of_odd od_r (fun x hx => (hod_rs x hx).2)
  have hod_odd_len : od_r.length % 2 = 1 := by omega
  have hod_ge5 : ∀ x ∈ od_r, 5 ≤ x ∧ x % 2 = 1 := fun x hx => by
    have s1 := hod_rs x hx
    have hm : x ∈ B2r := Multiset.mem_coe.mp (by rw [hpart_r]; simp [hx])
    have s2 := hB2r_big x hm s1.1; omega
  have hes_r : ∀ x ∈ ev_r ++ tw_r, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have := hev_rs x h1; omega
    · have := htw_rs x h2; omega
  match od_r with
  | [] => simp at hod_odd_len
  | [o2] =>
    have ho2 := hod_ge5 o2 List.mem_cons_self
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, add_zero] at hsum_rp hlen_rp
    exact h2_twos_ones_case_odd_1 hperm hlen_r hsum_r hpart_r (by omega) (by omega)
      ho2 hbred_eq hbred3 hpar hmr_pos hes_r hs1 hex hqa hqb
  | [_, _] => simp at hod_odd_len
  | o2 :: o3 :: o4 :: orest =>
    have ho2 := hod_ge5 o2 List.mem_cons_self
    have ho3 := hod_ge5 o3 (List.mem_cons_of_mem _ List.mem_cons_self)
    have ho4 := hod_ge5 o4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hge23 : o2 ≥ o3 := (List.pairwise_cons.mp hod_rsort).1 o3 List.mem_cons_self
    have hge34 : o3 ≥ o4 := (List.pairwise_cons.mp (List.pairwise_cons.mp hod_rsort).2).1 o4 List.mem_cons_self
    have horest_le : ∀ x ∈ orest, 5 ≤ x ∧ x % 2 = 1 ∧ x ≤ o4 := fun x hx =>
      ⟨(hod_ge5 x (by simp [hx])).1, (hod_ge5 x (by simp [hx])).2,
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hod_rsort).2).2).1 x hx⟩
    have horest_even : orest.length % 2 = 0 := by simp at hod_odd_len; omega
    simp only [List.sum_cons, List.length_cons] at hsum_rp hlen_rp
    exact h2_twos_ones_case_odd_3 hperm hlen_r hsum_r hpart_r (by omega) (by omega)
      ho2 ho3 ho4 hge23 hge34 horest_le horest_even hbred_eq hbred3 hpar hes_r hs1 hex hqa hqb

/-- Unified full-interval `[2, cur - 2]` solver for ALL genus-1 `TWOS_ONES` triples
    (`B = B2 + 1^r`, `C = 2^k + 1^m`, `1 ≤ s`, `B2.sum = 2 * B2.length + m + r + 2 * s + 4`). -/
private lemma h2_twos_ones_interval :
    ∀ (n : ℕ) (B2 : List ℕ) (m r s : ℕ), B2.length ≤ n →
    (∀ x ∈ B2, 2 ≤ x) → 1 ≤ s →
    B2.sum = 2 * B2.length + m + r + 2 * s + 4 →
    let d := B2.sum + r
    let k := B2.length + r + s + 2
    let cur := B2.sum + r - s
    ∀ q : ℕ, 2 ≤ q → q ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q ≤ 3 → hpp = true) ∧ (cur - 3 ≤ q → hqq = true) ∧
        HasR2Corners d (cur - q) q
          ((B2 : Multiset ℕ) + Multiset.replicate r 1)
          (Multiset.replicate k 2 + Multiset.replicate m 1) hpp hqq true := by
  intro n
  induction n with
  | zero =>
    intro B2 m r s hlen _ _ hex
    have : B2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp at hex
  | succ n ih =>
    intro B2 m r s hlen hB2 hs1 hex d k cur q hqa hqb
    by_cases hmr0 : m + r = 0
    · have hm0 : m = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hm0 hr0
      simpa [d, k, cur] using h2_all_twos_full_interval B2 hB2 hs1 (by omega) q hqa (by dsimp only [cur] at hqb; omega)
    · by_cases hpeel : ∃ b ∈ B2, 3 ≤ b ∧ b ≤ m + r + 2
      · rcases hpeel with ⟨b, hb_mem, hb3, hble⟩
        set B2' := B2.erase b
        obtain ⟨m0, r0, hm0, hr0, hmr0_eq⟩ : ∃ m0 r0 : ℕ, m0 ≤ m ∧ r0 ≤ r ∧ m0 + r0 = b - 2 := by
          by_cases h : b - 2 ≤ m
          · exact ⟨b - 2, 0, h, Nat.zero_le _, by omega⟩
          · exact ⟨m, b - 2 - m, le_rfl, by omega, by omega⟩
        have hperm : List.Perm (b :: B2') B2 := (List.perm_cons_erase hb_mem).symm
        have hlen' : B2'.length + 1 = B2.length := by
          have := hperm.length_eq; simp at this; omega
        have hsum' : b + B2'.sum = B2.sum := by
          have := hperm.sum_eq; simp at this; omega
        have hB2' : ∀ x ∈ B2', 2 ≤ x := fun x hx => hB2 x (List.mem_of_mem_erase hx)
        have hex' : B2'.sum = 2 * B2'.length + (m - m0) + (r - r0) + 2 * s + 4 := by omega
        have hB2'_len : 1 ≤ B2'.length := by
          cases h : B2' with
          | nil => rw [h] at hex'; simp at hex'
          | cons _ _ => simp
        have hih : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ B2'.sum + (r - r0) - s - 2 →
            ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = B2'.sum + (r - r0) - s - 2 → hqq = true) ∧
              HasR2Corners (B2'.sum + (r - r0)) (B2'.sum + (r - r0) - s - q0) q0
                ((B2' : Multiset ℕ) + Multiset.replicate (r - r0) 1)
                (Multiset.replicate (B2'.length + (r - r0) + s + 2) 2 + Multiset.replicate (m - m0) 1) hpp hqq true :=
          fun q0 h1 h2 => by
            rcases ih B2' (m - m0) (r - r0) s (by omega) hB2' hs1 hex' q0 h1 h2 with ⟨hpp, hqq, hp1, hp2, hres⟩
            exact ⟨hpp, hqq, fun h => hp1 (by omega), fun h => hp2 (by omega), hres⟩
        have hcur' : 6 ≤ B2'.sum + (r - r0) - s := by omega
        rcases corners_peel_m2m_mr_step (u := 1) (m0 := m0) (r0 := r0) le_rfl hcur' hih q hqa
          (by dsimp only [cur] at hqb ⊢; omega) with ⟨hpp, hqq, hp1, hp2, hres⟩
        refine ⟨hpp, hqq, hp1, fun h => hp2 (by dsimp only [cur] at h ⊢; omega),
          hasR2Corners_cast (by dsimp only [d]; omega)
            (by dsimp only [cur]; omega) rfl ?_ ?_ hres⟩
        · have hb_ms : (B2' : Multiset ℕ) + {b} = (B2 : Multiset ℕ) := by
            have := Multiset.coe_eq_coe.mpr hperm
            simpa [multiset_coe_cons_eq, ← Multiset.singleton_add, add_comm] using this
          have hrep : Multiset.replicate (r - r0) 1 + Multiset.replicate r0 1 = Multiset.replicate r 1 := by
            rw [← Multiset.replicate_add]; congr 1; omega
          have hb_eq : 2 * 1 + m0 + r0 = b := by omega
          rw [hb_eq, ← hb_ms, ← hrep]; simp only [← Multiset.singleton_add]; ac_rfl
        · have hk_eq : (B2'.length + (r - r0) + s + 2) + (1 + r0) = k := by dsimp only [k]; omega
          have hm_eq : (m - m0) + m0 = m := by omega
          conv_rhs => rw [← hk_eq, ← hm_eq]
          simp only [Multiset.replicate_add]; ac_rfl
      · push Not at hpeel
        have hbig : ∀ x ∈ B2, 3 ≤ x → m + r + 3 ≤ x := fun x hx h3 => by have := hpeel x hx h3; omega
        have hex3 : ∃ x ∈ B2, 3 ≤ x := by
          by_contra hall2; push Not at hall2
          have hsum2 : B2.sum = 2 * B2.length := by
            have hrep : B2 = List.replicate B2.length 2 :=
              List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by have := hB2 x hx; have := hall2 x hx; omega⟩
            conv_lhs => rw [hrep]; rw [List.sum_replicate, smul_eq_mul, mul_comm]
          omega
        have hB2_ms_ne : (B2 : Multiset ℕ) ≠ 0 := by
          rcases hex3 with ⟨x, hx, _⟩
          exact multiset_ne_zero_of_mem (Multiset.mem_coe.mpr hx)
        rcases multiset_max_exists hB2_ms_ne with ⟨b_max, hbmax_m, hbmax_all⟩
        have hbmax_mem : b_max ∈ B2 ∧ ∀ x ∈ B2, x ≤ b_max :=
          ⟨Multiset.mem_coe.mp hbmax_m, fun x hx => hbmax_all x (Multiset.mem_coe.mpr hx)⟩
        have hbmax_ge : m + r + 3 ≤ b_max := by
          rcases hex3 with ⟨x, hx, hx3⟩
          exact hbig b_max hbmax_mem.1 (le_trans hx3 (hbmax_mem.2 x hx))
        set B2r := B2.erase b_max
        have hperm : List.Perm (b_max :: B2r) B2 := (List.perm_cons_erase hbmax_mem.1).symm
        have hlen_r : B2r.length + 1 = B2.length := by have := hperm.length_eq; simp at this; omega
        have hsum_r : b_max + B2r.sum = B2.sum := by have := hperm.sum_eq; simp at this; omega
        have hB2r : ∀ x ∈ B2r, 2 ≤ x := fun x hx => hB2 x (List.mem_of_mem_erase hx)
        have hB2r_big : ∀ x ∈ B2r, 3 ≤ x → m + r + 3 ≤ x := fun x hx h3 => hbig x (List.mem_of_mem_erase hx) h3
        obtain ⟨b_red, hbred_eq⟩ : ∃ b_red, b_red + m + r = b_max := ⟨b_max - (m + r), by omega⟩
        have hbred3 : 3 ≤ b_red := by omega
        have h2r : 2 * B2r.length ≤ B2r.sum := list_two_mul_len_le_sum B2r hB2r
        have hsum_red : B2r.sum - 2 * B2r.length + (b_red - 2) = 2 * s + 4 := by omega
        by_cases hpar : b_red % 2 = 0
        · by_cases hrest_big : 6 ≤ B2r.sum - 2 * B2r.length
          · exact h2_twos_ones_case_even_big hperm hlen_r hsum_r hB2r hbred_eq hbred3 hpar
              hsum_red h2r hrest_big hs1 hex hqa hqb
          · exact h2_twos_ones_case_even_small hperm hlen_r hsum_r hB2r hB2r_big (by omega)
              hbred_eq hbred3 hpar hsum_red h2r hrest_big hs1 hex hqa hqb
        · exact h2_twos_ones_case_odd hperm hlen_r hsum_r hB2r hB2r_big (by omega)
            hbred_eq hbred3 hpar hsum_red h2r hs1 hex hqa hqb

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

-- Section 1: Global Fast-Kills (K1, K2, K3)
-- =========================================================================

/-- `K1`: `1 ∈ b`, `c` has max `3` with a unique `3` (`c = {3, 2^r, 1^{c1}}`).
    Drop `1` from `b` and reduce `3 → 2` in `c`, invoke `h2_twos_ones_interval`,
    find a dart `e` with `y' e` on the `p - 1` face and `oL z' e = 2` by transitivity,
    and apply `lift_opB` at `e`. -/
private lemma s12_k1 {d p q s : ℕ} {a b c : Multiset ℕ}
    (hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card = p + q - 2)
    (h1b : 1 ∈ b) (hc_le3 : ∀ y ∈ c, y ≤ 3) (hc_c3 : c.count 3 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b' := b.erase 1
  have hb_eq : b = 1 ::ₘ b' := (Multiset.cons_erase h1b).symm
  set B2_ms := b'.filter (2 ≤ ·)
  set r := (b'.filter (fun x => ¬ 2 ≤ x)).card
  have hb'_split : b' = B2_ms + Multiset.replicate r 1 := by
    have hs := (Multiset.filter_add_not (2 ≤ ·) b').symm
    have h1s : b'.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate r 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun x hx => ?_⟩
      have hp := hb.1 x (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hx).1)
      have hlt := (Multiset.mem_filter.mp hx).2
      omega
    rw [← h1s]; exact hs
  set B2 := B2_ms.toList
  have hB2_coe : (B2 : Multiset ℕ) = B2_ms := Multiset.coe_toList B2_ms
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (hB2_coe ▸ Multiset.mem_coe.mpr hx)).2
  have hc_cs := multiset_card_sum_123 (fun y hy => hc.1 y hy) hc_le3
  have hc_decomp := multiset_eq_123 (fun y hy => hc.1 y hy) hc_le3
  set m := c.count 1
  set c2 := c.count 2
  have hc_eq : c = 3 ::ₘ (Multiset.replicate c2 2 + Multiset.replicate m 1) := by
    rw [hc_decomp, hc_c3, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl
  have hb_sum : B2.sum + r + 1 = d := by
    have h1 := congrArg Multiset.sum hb_eq
    have h2 := congrArg Multiset.sum hb'_split
    rw [hb.2.1, Multiset.sum_cons, h2, Multiset.sum_add, ← hB2_coe, Multiset.sum_coe,
      Multiset.sum_replicate, smul_eq_mul, mul_one] at h1
    omega
  have hb_card : B2.length + r + 1 = b.card := by
    have h1 := congrArg Multiset.card hb_eq
    have h2 := congrArg Multiset.card hb'_split
    rw [Multiset.card_cons, h2, Multiset.card_add, ← hB2_coe, Multiset.coe_card,
      Multiset.card_replicate] at h1
    omega
  have hc_sum_eq : m + 2 * c2 + 3 = d := by rw [hc.2.1] at hc_cs; omega
  have hc_card_eq : m + c2 + 1 = c.card := by omega
  have hex : B2.sum = 2 * B2.length + m + r + 2 * s + 4 := by omega
  have hcur_eq : B2.sum + r - s = p + q - 1 := by omega
  have hq_lo : 2 ≤ q := by omega
  have hq_hi : q ≤ B2.sum + r - s - 2 := by omega
  rcases h2_twos_ones_interval B2.length B2 m r s le_rfl hB2_ge2 hs1 hex q hq_lo hq_hi with
    ⟨hpp, hqq, _, _, hcor⟩
  rcases hasR2Corners_to_realizable hcor with ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  let d' := B2.sum + r
  have hd'_eq : d' + 1 = d := by omega
  have hp'_eq : B2.sum + r - s - q = p - 1 := by omega
  have hk'_eq : B2.length + r + s + 2 = c2 + 1 := by omega
  have hfx'_simp : fullCycleType x' = (p - 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    rw [hfx', hp'_eq, show B2.sum + r - (p - 1) - q = s by omega]
  have hfy'_simp : fullCycleType y' = b' := by
    rw [hfy', hB2_coe, ← hb'_split]
  have hfz'_simp : fullCycleType z' = Multiset.replicate (c2 + 1) 2 + Multiset.replicate m 1 := by
    rw [hfz', hk'_eq]
  have hp'_mem : p - 1 ∈ fullCycleType x' := by rw [hfx'_simp]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hp'_mem with ⟨g, hg⟩
  have hex_e : ∃ e : Fin d', x'.SameCycle g (y' e) ∧ oL z' e = 2 := by
    by_contra hno; push Not at hno
    have hfix : ∀ u : Fin d', x'.SameCycle g u → z' (y'⁻¹ u) = y'⁻¹ u := fun u hu => by
      have hyu : y' (y'⁻¹ u) = u := perm_apply_inv y' u
      have hne2 : oL z' (y'⁻¹ u) ≠ 2 := hno (y'⁻¹ u) (hyu.symm ▸ hu)
      have hmem : oL z' (y'⁻¹ u) ∈ fullCycleType z' := oL_mem_fullCycleType z' (y'⁻¹ u)
      rw [hfz'_simp] at hmem
      rcases Multiset.mem_add.mp hmem with h2 | h1
      · exact False.elim (hne2 (Multiset.mem_replicate.mp h2).2)
      · exact (oL_eq_one_iff z' (y'⁻¹ u)).mp (Multiset.mem_replicate.mp h1).2
    have hclosed_x : ∀ u : Fin d', x'.SameCycle g u → x'.SameCycle g (x' u) := fun u hu =>
      hu.trans ⟨1, by simp⟩
    have hclosed_y : ∀ u : Fin d', x'.SameCycle g u → x'.SameCycle g (y' u) := fun u hu => by
      have hsc_inv : x'.SameCycle g (x'⁻¹ u) := hu.trans ⟨-1, by simp⟩
      have hxy2 : x' (x'⁻¹ u) = y'⁻¹ (x'⁻¹ u) := by
        have hz2 := hfix (x'⁻¹ u) hsc_inv
        have h1 : x' (y' (z' (y'⁻¹ (x'⁻¹ u)))) = y'⁻¹ (x'⁻¹ u) := by
          have := congrFun (congrArg DFunLike.coe hxyz') (y'⁻¹ (x'⁻¹ u))
          simpa [Perm.mul_apply] using this
        rw [hz2, perm_apply_inv] at h1
        exact h1
      rw [perm_apply_inv] at hxy2
      have hyu_eq : y' u = x'⁻¹ u := by
        have := congrArg y' hxy2
        rwa [perm_apply_inv] at this
      rw [hyu_eq]; exact hsc_inv
    have hall : ∀ u : Fin d', x'.SameCycle g u := fun u => by
      rcases (transitive_iff_xy hxyz').mp htr' g u with ⟨w, hw, rfl⟩
      refine Subgroup.closure_induction
        (p := fun w _ => ∀ v : Fin d', x'.SameCycle g v → x'.SameCycle g (w v))
        ?_ ?_ ?_ ?_ hw g (Perm.SameCycle.refl x' g)
      · intro gen hgen v hv
        rcases hgen with hgx | hgy
        · rw [hgx]; exact hclosed_x v hv
        · rw [hgy]; exact hclosed_y v hv
      · intro v hv; exact hv
      · intro w1 w2 _ _ ih1 ih2 v hv; exact ih1 (w2 v) (ih2 v hv)
      · intro w1 _ ih v hv
        have hord : 0 < orderOf w1 := orderOf_pos w1
        have hpow : ∀ n : ℕ, ∀ t : Fin d', x'.SameCycle g t → x'.SameCycle g ((w1 ^ n) t) := by
          intro n; induction n with
          | zero => intro t ht; simpa using ht
          | succ n ihn => intro t ht; simpa [pow_succ', Perm.mul_apply] using ih _ (ihn t ht)
        have hw1_inv : w1⁻¹ = w1 ^ (orderOf w1 - 1) := by
          apply mul_left_cancel (a := w1)
          rw [mul_inv_cancel, ← pow_succ', show orderOf w1 - 1 + 1 = orderOf w1 by omega, pow_orderOf_eq_one]
        rw [hw1_inv]; exact hpow (orderOf w1 - 1) v hv
    have horb_eq : orbSet x' g = Finset.univ := by
      ext u; simp [mem_orbSet, hall u]
    have hcard_eq : oL x' g = d' := by unfold oL; rw [horb_eq]; simp; rfl
    omega
  rcases hex_e with ⟨e, he_x, he_z⟩
  have hL := lift_opB hxyz' htr' e
  rcases hL with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _⟩
  have hox_ye : oL x' (y' e) = p - 1 := (oL_of_sameCycle he_x).symm.trans hg
  have hfx1_eq : fullCycleType (ext0 x' * swap (y' e).succ 0) = a := by
    rw [hox_ye, hfx'_simp, show p - 1 + 1 = p by omega] at hfx1
    rw [ha_eq]
    exact add_right_cancel (b := {p - 1}) (by
      rw [hfx1]; simp only [← Multiset.singleton_add]; ac_rfl)
  have hfy1_eq : fullCycleType (ext0 y') = b := by
    rw [hfy1, hfy'_simp, hb_eq, ← Multiset.singleton_add, add_comm]
  have hfz1_eq : fullCycleType (swap e.succ 0 * ext0 z') = c := by
    rw [he_z, hfz'_simp] at hfz1
    rw [hc_eq]
    have hrep : Multiset.replicate (c2 + 1) 2 = 2 ::ₘ Multiset.replicate c2 2 := Multiset.replicate_succ _ _
    rw [hrep] at hfz1
    exact add_right_cancel (b := {2}) (by
      rw [hfz1]; simp only [← Multiset.singleton_add]; ac_rfl)
  exact h2_real_cast hd'_eq hfx1_eq hfy1_eq hfz1_eq ⟨_, _, _, rfl, rfl, rfl, hxyz1, htr1⟩

/-- `K2`: `q = 3`, `b = {3^k, 1^m}` (`k ≥ 2, m ≥ 1`), and not `K1`. -/

private theorem solution_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro d hd9 a b c ha hb hc ha3 _hb3 _hc3 hrh hra2 h2a _hrb2 _hrc2 _h1bc _hr3b _hr3c hk1 _hal _hbl _hcl _hlcm
  rcases h2_r1_decomp_a ha ha3 hra2 h2a with ⟨p, q, s, hq3, hqp, hs1, hpqs, ha_eq⟩
  have hbc_card : b.card + c.card = p + q - 2 := by
    have hac : a.card = s + 2 := by rw [ha_eq]; simp
    omega
  rcases hk1 with ⟨h1b, hc_le3, hc_c3⟩ | ⟨h1c, hb_le3, hb_c3⟩
  · exact s12_k1 hd9 hq3 hqp hs1 hpqs ha_eq hb hc hbc_card h1b hc_le3 hc_c3
  · exact h2_swap_bc (s12_k1 hd9 hq3 hqp hs1 hpqs ha_eq hc hb (by omega) h1c hb_le3 hb_c3)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1.solution_main
