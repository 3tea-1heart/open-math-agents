import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

-- Proof of H3.R1.H2.R1.H2.R1.H2 (constant-b common-divisor M|all branch)
-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2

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

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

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

/-- Lower bound `2 * k ≤ maxSum L k` when every element of `L` is `≥ 2`. -/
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

/-- Iterate `lift_opA` `t` times at a tracked `(w, v)` dart `u`, raising `d, w, v` by `+t`
    and adding `t` fixed points to `x`. -/
private lemma lift_opA_iter (t : ℕ) :
    ∀ {d w v : ℕ} {a b c : Multiset ℕ} {x y z : Perm (Fin d)} (u : Fin d),
    x * y * z = 1 → Transitive x y z →
    fullCycleType x = a → fullCycleType y = w ::ₘ b → fullCycleType z = v ::ₘ c →
    oL y u = w → oL z u = v →
    ∃ x' y' z' : Perm (Fin (d + t)),
      fullCycleType x' = a + Multiset.replicate t 1 ∧
      fullCycleType y' = (w + t) ::ₘ b ∧
      fullCycleType z' = (v + t) ::ₘ c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  induction t with
  | zero =>
    intro d w v a b c x y z _ hxyz htr hfx hfy hfz _ _
    exact ⟨x, y, z, by simpa using hfx, hfy, hfz, hxyz, htr⟩
  | succ t ih =>
    intro d w v a b c x y z u hxyz htr hfx hfy hfz hyu hzu
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sm, _, hz_sm⟩
    have hfx1' : fullCycleType (swap u.succ 0 * ext0 x * swap u.succ 0) = a + {1} := by rw [hfx1, hfx]
    have hfy1' : fullCycleType (swap u.succ 0 * ext0 y) = (w + 1) ::ₘ b := by
      rw [hyu, hfy] at hfy1
      exact add_right_cancel (b := {w}) (by rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
    have hfz1' : fullCycleType (ext0 z * swap u.succ 0) = (v + 1) ::ₘ c := by
      rw [hzu, hfz] at hfz1
      exact add_right_cancel (b := {v}) (by rw [hfz1]; simp only [← Multiset.singleton_add]; abel)
    rcases ih u.succ hxyz1 htr1 hfx1' hfy1' hfz1'
      ((hy_sm u (Perm.SameCycle.refl y u)).1.trans (by rw [hyu]))
      ((hz_sm u (Perm.SameCycle.refl z u)).1.trans (by rw [hzu])) with
      ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
    have hd : d + 1 + t = d + (t + 1) := by omega
    exact realizable_cast hd ⟨x', y', z',
      by rw [hfx', add_assoc, Multiset.replicate_add, Multiset.replicate_one]; abel,
      by rw [hfy', show w + 1 + t = w + (t + 1) by omega],
      by rw [hfz', show v + 1 + t = v + (t + 1) by omega], hxyz', htr'⟩

/-- `r2_lift_opWB_opA`: `r2_lift_opWB` followed by `t` iterations of `lift_opA` at the handle dart `p_a`,
    raising `(wa + 2, vb + 2) → (wa + 2 + t, vb + 2 + t)` and adding `t` fixed points to `x`. -/
private lemma r2_lift_opWB_opA (t : ℕ) {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa vb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ b₂') (v₂ ::ₘ vb ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2 + t)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀) + t) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + 2 + t) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (vb + 2 + t) ::ₘ (c₁' + c₂') ∧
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
  rcases exists_other_elem_of_fullCycleType z₂ u₂ (by rw [hzu₂, hfz₂]) with ⟨vb_d, hnz_vb, hvb⟩
  rcases exists_face_dart_z_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ vb_d with ⟨eb, heb_z, heb_x⟩
  have hoeb_z : oL z₂ eb = vb := (oL_of_sameCycle heb_z).symm.trans hvb
  have hoeb_x : oL x₂ (y₂ eb) = q₀ := (oL_of_sameCycle heb_x).symm.trans hg₂
  have hnz_ebu : ¬ z₂.SameCycle eb u₂ := fun h => hnz_vb (heb_z.trans h).symm
  rcases lift_opB hxyz₂ htr₂ eb with
    ⟨hxyz₂', htr₂', hfx₂', hfy₂', hfz₂', hy2'_0, hz2'_0, hz2'_sc0, hz2'_other, _, hy2'_succ⟩
  set x₂' := ext0 x₂ * swap (y₂ eb).succ (0 : Fin (d₂ + 1))
  set y₂' := ext0 y₂
  set z₂' := swap eb.succ (0 : Fin (d₂ + 1)) * ext0 z₂
  have hfx₂'_eq : fullCycleType x₂' = (q₀ + 1) ::ₘ Multiset.replicate (d₂ - q₀) 1 := by
    rw [hoeb_x, hfx₂] at hfx₂'
    exact add_right_cancel (by rw [hfx₂']; simp only [← Multiset.singleton_add]; abel)
  have hfy₂'_eq : fullCycleType y₂' = 1 ::ₘ w₂ ::ₘ b₂' := by rw [hfy₂', hfy₂, multiset_add_singleton]
  have hfz₂'_eq : fullCycleType z₂' = v₂ ::ₘ (vb + 1) ::ₘ c₂' := by
    rw [hoeb_z, hfz₂] at hfz₂'
    exact add_right_cancel (by rw [hfz₂']; simp only [← Multiset.singleton_add]; abel)
  have hy2'_u2 : oL y₂' u₂.succ = w₂ := (hy2'_succ u₂).1.trans hyu₂
  have hny2'_u20 : ¬ y₂'.SameCycle u₂.succ 0 := ext0_not_sameCycle_zero y₂ u₂
  have hz2'_u2 : oL z₂' u₂.succ = v₂ := (hz2'_other u₂ hnz_ebu).1.trans hzu₂
  have hnz2'_0u2 : ¬ z₂'.SameCycle 0 u₂.succ := fun h => (hz2'_other u₂ hnz_ebu).2 (hz2'_sc0.trans h)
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
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h => hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h => hny2'_u20 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h)
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h => hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h => hnz2'_0u2 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h).symm
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]; exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]; exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = vb + 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0, hoeb_z]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (wa + 2) ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, 1} : Multiset ℕ) = {wa + 1} + {1} := rfl
    rw [hpair, show wa + 1 + 1 = wa + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = (vb + 2) ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, vb + 1} : Multiset ℕ) = {1} + {vb + 1} := rfl
    rw [hpair, show 1 + (vb + 1) = vb + 2 by omega] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  have hoy4_a : oL (y₃ * swap p_a p_b) p_a = wa + 2 := by
    rw [oL_mul_swap_left y₃ hny₃, hoy3_a, hoy3_b]
  have hoz4_a : oL (swap p_a p_b * z₃) p_a = vb + 2 := by
    rw [oL_swap_mul_left z₃ hnz₃, hoz3_a, hoz3_b]; omega
  rcases lift_opA_iter t p_a hxyz₄ htr₄ hfx₃ hfy₄_eq hfz₄_eq hoy4_a hoz4_a with
    ⟨xf, yf, zf, hfx_f, hfy_f, hfz_f, hxyz_f, htr_f⟩
  refine realizable_cast (by omega) ⟨xf, yf, zf, ?_, ?_, ?_, hxyz_f, htr_f⟩
  · rw [hfx_f, Multiset.replicate_add ((d₁ - p₀) + (d₂ - q₀)) t]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy_f, Multiset.cons_swap]
  · rw [hfz_f, Multiset.cons_swap]

/-- `r2_lift_opWW_opA`: `r2_lift_opWW` followed by `t` iterations of `lift_opA` at the handle dart `p_a`,
    raising `(wa + wb + 2, 2) → (wa + wb + 2 + t, 2 + t)` and adding `t` fixed points to `x`. -/
private lemma r2_lift_opWW_opA (t : ℕ) {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa wb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ wb ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2 + t)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀) + t) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + wb + 2 + t) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (2 + t) ::ₘ (c₁' + c₂') ∧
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
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h => hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h => hny2'_0u2 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h).symm
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h => hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h => hnz2'_u20 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h)
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]; exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]; exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = wb + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0, hoeb_y]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (wa + wb + 2) ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, wb + 1} : Multiset ℕ) = {wa + 1} + {wb + 1} := rfl
    rw [hpair, show wa + 1 + (wb + 1) = wa + wb + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = 2 ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  have hoy4_a : oL (y₃ * swap p_a p_b) p_a = wa + wb + 2 := by
    rw [oL_mul_swap_left y₃ hny₃, hoy3_a, hoy3_b]; omega
  have hoz4_a : oL (swap p_a p_b * z₃) p_a = 2 := by
    rw [oL_swap_mul_left z₃ hnz₃, hoz3_a, hoz3_b]
  rcases lift_opA_iter t p_a hxyz₄ htr₄ hfx₃ hfy₄_eq hfz₄_eq hoy4_a hoz4_a with
    ⟨xf, yf, zf, hfx_f, hfy_f, hfz_f, hxyz_f, htr_f⟩
  refine realizable_cast (by omega) ⟨xf, yf, zf, ?_, ?_, ?_, hxyz_f, htr_f⟩
  · rw [hfx_f, Multiset.replicate_add ((d₁ - p₀) + (d₂ - q₀)) t]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy_f, Multiset.cons_swap]
  · rw [hfz_f, Multiset.cons_swap]

-- =========================================================================
-- Section 0: Core Helpers, Universal GCD Lemmas, Star & 1-Cycle Free Kills
-- =========================================================================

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

/-- Universal `opWB` `M`-divisibility lemma: when every element of `b2` and `c2` is a multiple of
    `M ≥ 2` and `ex % M = 1`, BOTH `w2 ≠ v2` AND `gcd * card ≤ max` hold automatically! -/
private lemma h2_hasR1Edge_h0_of_mod_M {d2 w2 v2 ex M : ℕ} {b2 c2 : Multiset ℕ}
    (hw1 : 1 ≤ w2) (hv1 : 1 ≤ v2) (hM2 : 2 ≤ M) (hex2 : 2 ≤ ex) (hexM : ex % M = 1)
    (hb2 : ∀ x ∈ b2, 2 ≤ x) (hc2 : ∀ y ∈ c2, 2 ≤ y)
    (hbM : ∀ x ∈ b2, M ∣ x) (hcM : ∀ y ∈ c2, M ∣ y)
    (hbs : w2 + b2.sum = d2) (hcs : v2 + (ex ::ₘ c2).sum = d2) :
    HasR1Edge d2 (b2.card + (ex ::ₘ c2).card + 1) (w2 ::ₘ b2) (v2 ::ₘ ex ::ₘ c2) w2 v2 := by
  have hMb : M ∣ b2.sum := Multiset.dvd_sum hbM
  have hMc : M ∣ c2.sum := Multiset.dvd_sum hcM
  have hwv : w2 ≠ v2 := by
    intro heq; subst heq
    rw [Multiset.sum_cons] at hcs
    rcases hMb with ⟨kb, hkb⟩; rcases hMc with ⟨kc, hkc⟩
    have h1 : ex + M * kc = M * kb := by omega
    have h2 : M ∣ ex := ⟨kb - kc, by
      have : kc ≤ kb := by nlinarith only [h1, hM2, hex2]
      have : M * (kb - kc) + M * kc = M * kb := by rw [← Nat.mul_add]; congr 1; omega
      omega⟩
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  set g := (b2 + (ex ::ₘ c2)).gcd
  have hg_dvd_ex : g ∣ ex := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex c2)))
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_ex (by omega)
  have hcop : Nat.Coprime g M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd g M ∣ ex := dvd_trans (Nat.gcd_dvd_left g M) hg_dvd_ex
    have hd2 : Nat.gcd g M ∣ M := Nat.gcd_dvd_right g M
    rcases hd1 with ⟨a, ha⟩; rcases hd2 with ⟨b, hb⟩
    have hdiv := Nat.div_add_mod ex M
    rw [hexM] at hdiv
    have hgcd_pos : 1 ≤ Nat.gcd g M := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right g M) (by omega)
    have hmul_M : M * (ex / M) = Nat.gcd g M * (b * (ex / M)) := by
      have h1 : M * (ex / M) = (Nat.gcd g M * b) * (ex / M) := congrArg (· * (ex / M)) hb
      rw [h1, mul_assoc]
    have h1 : Nat.gcd g M ∣ 1 := by
      refine ⟨a - b * (ex / M), ?_⟩
      have hle : b * (ex / M) ≤ a := by nlinarith only [ha, hmul_M, hdiv, hgcd_pos]
      have hmul : Nat.gcd g M * (a - b * (ex / M)) + Nat.gcd g M * (b * (ex / M)) = Nat.gcd g M * a := by
        rw [← Nat.mul_add]; congr 1; omega
      have hmul2 : Nat.gcd g M * (b * (ex / M)) = M * (ex / M) := by rw [← mul_assoc, ← hb]
      omega
    exact Nat.dvd_one.mp h1
  have h2g_b : ∀ x ∈ b2, 2 * g ≤ x := fun x hx => by
    have h1 : g ∣ x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have h2 : M ∣ x := hbM x hx
    have h3 : g * M ∣ x := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    have h4 : g * M ≤ x := Nat.le_of_dvd (by have := hb2 x hx; omega) h3
    have h5 : g * 2 ≤ g * M := Nat.mul_le_mul_left g hM2
    omega
  have h2g_c : ∀ y ∈ c2, 2 * g ≤ y := fun y hy => by
    have h1 : g ∣ y := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
    have h2 : M ∣ y := hcM y hy
    have h3 : g * M ∣ y := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    have h4 : g * M ≤ y := Nat.le_of_dvd (by have := hc2 y hy; omega) h3
    have h5 : g * 2 ≤ g * M := Nat.mul_le_mul_left g hM2
    omega
  have hsb : 2 * g * b2.card ≤ b2.sum := h2_ms_ge_sum h2g_b
  have hsc : 2 * g * c2.card ≤ c2.sum := h2_ms_ge_sum h2g_c
  have hg_le_ex : g ≤ ex := Nat.le_of_dvd (by omega) hg_dvd_ex
  have hgb_sum : g ∣ b2.sum := Multiset.dvd_sum (fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
  have hgc_sum : g ∣ (ex ::ₘ c2).sum := Multiset.dvd_sum (fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
  rcases hgb_sum with ⟨A, hA⟩; rcases hgc_sum with ⟨B, hB⟩
  have hAB : 2 * (b2.card + c2.card) + 1 ≤ A + B := by
    have htot : g * (2 * (b2.card + c2.card) + 1) ≤ g * (A + B) := by
      rw [Multiset.sum_cons] at hB
      have h1 : g * (2 * (b2.card + c2.card) + 1) = 2 * g * b2.card + 2 * g * c2.card + g := by ring
      have h2 : g * (A + B) = b2.sum + (ex + c2.sum) := by rw [Nat.mul_add, ← hA, ← hB]
      omega
    exact Nat.le_of_mul_le_mul_left htot hg_pos
  have hmax_le : b2.card + c2.card + 1 ≤ max A B := by omega
  have hgcd : g * (b2.card + (ex ::ₘ c2).card) ≤ max b2.sum (ex ::ₘ c2).sum := by
    rw [Multiset.card_cons, hA, hB]
    have h1 : g * (b2.card + (c2.card + 1)) ≤ g * max A B :=
      Nat.mul_le_mul_left g (by omega)
    have h2 : g * max A B = max (g * A) (g * B) := by
      by_cases h : A ≤ B
      · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left g h)]
      · rw [max_eq_left (by omega : B ≤ A), max_eq_left (Nat.mul_le_mul_left g (by omega : B ≤ A))]
    omega
  exact hasR1Edge_h0_of_h3_ne hw1 hv1 hwv hb2
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · exact hex2
      · exact hc2 y hy')
    hbs hcs hgcd

private lemma h2_opWB_glue {d f1 f2 s x0 y0 w v w1 w2 v1 v2 d2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (_hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hx0 : 3 ≤ x0) (hxy : x0 ≤ y0) (ht_s : x0 - 3 ≤ s)
    (hd2_lo : f2 - 1 ≤ d2) (hd2_hi : d2 ≤ f2 - 1 + (s - (x0 - 3)))
    (hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (_hv2 : 1 ≤ v2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hwv1 : 3 ≤ w1 + v1)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hc1p : ∀ y ∈ c1, 1 ≤ y)
    (hb1s : w1 + 1 + b1.sum = d + 1 - x0 - d2)
    (hc1s : v1 + c1.sum = d + 1 - x0 - d2)
    (hcard1 : b1.card + c1.card = f1 - 3)
    (ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ b2) (v2 ::ₘ (y0 - x0 + 1) ::ₘ c2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ x0 ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set t := x0 - 3
  set ex := y0 - x0 + 1
  set d1 := d + 1 - x0 - d2
  have ht1 : HasR1Edge d1 (f1 - 1) (w1 ::ₘ 1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 := by
    have h1 := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1)
      (br := 1 ::ₘ b1) (cr := c1)
      (by simp only [Multiset.card_cons]; omega)
      hw1 hv1 hwv1
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hb1p x hx')
      hc1p
      (by simp only [Multiset.sum_cons]; omega)
      hc1s
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b1))
    rwa [show (1 ::ₘ b1).card + c1.card + 1 = f1 - 1 by simp only [Multiset.card_cons]; omega] at h1
  have hgl := r2_lift_opWB_opA t (by omega : 1 ≤ f1 - 1) (by omega) (by omega : 1 ≤ f2 - 1) (by omega) ht1 ht2
  refine h2_real_cast (by omega) ?_ ?_ ?_ hgl
  · rw [show f1 - 1 + 1 = f1 by omega, show f2 - 1 + 1 = f2 by omega,
      show d1 - (f1 - 1) + (d2 - (f2 - 1)) + t = s by omega]
  · rw [hww, show 1 + 2 + t = x0 by omega]
  · rw [hvv, show ex + 2 + t = y0 by omega]

private lemma h2_opWW_glue {d f1 f2 s x0 y0 w v w1 w2 v1 v2 d2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (_hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hx0 : 2 ≤ x0) (hxy : x0 + 2 ≤ y0) (ht_s : x0 - 2 ≤ s)
    (hd2_lo : f2 - 1 ≤ d2) (hd2_hi : d2 ≤ f2 - 1 + (s - (x0 - 2)))
    (hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (_hv2 : 1 ≤ v2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hwv1 : 3 ≤ w1 + v1)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hc1p : ∀ y ∈ c1, 1 ≤ y)
    (hb1s : w1 + 1 + b1.sum = d - x0 - d2)
    (hc1s : v1 + c1.sum = d - x0 - d2)
    (hcard1 : b1.card + c1.card = f1 - 3)
    (ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ (y0 - x0 - 1) ::ₘ b2) (v2 ::ₘ c2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ y0 ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ x0 ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set t := x0 - 2
  set ex := y0 - x0 - 1
  set d1 := d - x0 - d2
  have ht1 : HasR1Edge d1 (f1 - 1) (w1 ::ₘ 1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 := by
    have h1 := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1)
      (br := 1 ::ₘ b1) (cr := c1)
      (by simp only [Multiset.card_cons]; omega)
      hw1 hv1 hwv1
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hb1p x hx')
      hc1p
      (by simp only [Multiset.sum_cons]; omega)
      hc1s
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b1))
    rwa [show (1 ::ₘ b1).card + c1.card + 1 = f1 - 1 by simp only [Multiset.card_cons]; omega] at h1
  have hgl := r2_lift_opWW_opA t (by omega : 1 ≤ f1 - 1) (by omega) (by omega : 1 ≤ f2 - 1) (by omega) ht1 ht2
  refine h2_real_cast (by omega) ?_ ?_ ?_ hgl
  · rw [show f1 - 1 + 1 = f1 by omega, show f2 - 1 + 1 = f2 by omega,
      show d1 - (f1 - 1) + (d2 - (f2 - 1)) + t = s by omega]
  · rw [hww, show 1 + ex + 2 + t = y0 by omega]
  · rw [hvv, show 2 + t = x0 by omega]

/-- Helper for `h2_const_vs_list_at_k`: try a single `d2` in `[lo, hi]` with gap `G = v - 2`
    (for `need_ne = false`, avoiding `(1, 1)` on both sides). -/
private lemma h2_const_try_d2_no_ne {Lc : List ℕ} {a w v sb sc k kc d2 : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkc : kc ≤ Lc.length)
    (hw2_lo : sb + k * a + 1 ≤ d2) (hw2_hi : d2 ≤ sb + k * a + w - 1)
    (hv2_lo : sc + minSum Lc kc + 1 ≤ d2) (hv2_hi : d2 ≤ sc + maxSum Lc kc + v - 1)
    (hnot11_2 : d2 - sb - k * a = 1 → sc + minSum Lc kc + 2 ≤ d2)
    (hcan :
      let w2 := d2 - sb - k * a
      let w1 := w - w2
      let Ac := max (minSum Lc kc) (d2 - sc - (if w1 = 1 then v - 2 else v - 1))
      let Bc := min (maxSum Lc kc) (d2 - sc - (if w2 = 1 then 2 else 1))
      Ac ≤ Bc ∧ (Ac ≤ minSum Lc kc ∨ maxSum Lc kc ≤ Bc ∨ v - 2 ≤ Bc - Ac + 1)) :
    ∃ (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set w2 := d2 - sb - k * a
  set w1 := w - w2
  set Ac := max (minSum Lc kc) (d2 - sc - (if w1 = 1 then v - 2 else v - 1))
  set Bc := min (maxSum Lc kc) (d2 - sc - (if w2 = 1 then 2 else 1))
  have hAc_def : Ac = max (minSum Lc kc) (d2 - sc - (if w1 = 1 then v - 2 else v - 1)) := rfl
  have hBc_def : Bc = min (maxSum Lc kc) (d2 - sc - (if w2 = 1 then 2 else 1)) := rfl
  have hmn_le_Bc : minSum Lc kc ≤ Bc := le_trans (hAc_def ▸ le_max_left _ _) hcan.1
  have hAc_le_mx : Ac ≤ maxSum Lc kc := le_trans hcan.1 (hBc_def ▸ min_le_left _ _)
  rcases discrete_ivt_sorted hsc hgc hkc hcan.1 hmn_le_Bc hAc_le_mx hcan.2 with
    ⟨c2, c1, hsp, hcd, hlo, hhi⟩
  have hlo1 : minSum Lc kc ≤ c2.sum := le_trans (hAc_def ▸ le_max_left _ _) hlo
  have hlo2 : d2 - sc - (if w1 = 1 then v - 2 else v - 1) ≤ c2.sum :=
    le_trans (hAc_def ▸ le_max_right _ _) hlo
  have hhi1 : c2.sum ≤ maxSum Lc kc := le_trans hhi (hBc_def ▸ min_le_left _ _)
  have hhi2 : c2.sum ≤ d2 - sc - (if w2 = 1 then 2 else 1) :=
    le_trans hhi (hBc_def ▸ min_le_right _ _)
  have hw1_def : w1 = w - w2 := rfl
  have hw2_def : w2 = d2 - sb - k * a := rfl
  refine ⟨c1, c2, w1, w2, v - (d2 - sc - c2.sum), d2 - sc - c2.sum,
    by rw [hsp, add_comm], hcd,
    by clear * - hw2_lo hw2_def; omega,
    by clear * - hlo1 hhi2 hv2_lo hv3; split_ifs at hhi2 <;> omega,
    by clear * - hw2_lo hw2_hi hw3 hw1_def hw2_def; omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw3 hv3; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hw2_lo hw2_hi hw3 hw1_def hw2_def; omega,
    by clear * - hw2_lo hw2_def; omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw3 hv3; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw3 hv3; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw2_lo hw2_hi hw3 hv3 hw1_def hw2_def; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw2_lo hw2_hi hw3 hv3 hw1_def hw2_def hnot11_2; split_ifs at hlo2 hhi2 <;> omega⟩

/-- Clean `need_ne = false` solver at fixed `k, kc` whenever `lo < hi` (or `lo = hi` not `(1, 1)`).
    Works unconditionally whenever `lo ≤ hi` and NOT (`lo = hi` with `(1, 1)` on side 1 or 2)! -/
private lemma h2_const_at_k_no_ne {Lc : List ℕ} {a w v sb sc k kc d2_lo d2_hi : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v) (hkc : kc ≤ Lc.length)
    (hlo_le_hi : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) ≤
      min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc kc + v - 1)))
    (hnot_pt11 :
      max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) =
        min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc kc + v - 1)) →
      let d2 := max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1))
      ¬ (d2 = sb + k * a + 1 ∧ d2 = sc + minSum Lc kc + 1) ∧
      ¬ (d2 = sb + k * a + w - 1 ∧ d2 = sc + maxSum Lc kc + v - 1)) :
    ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  obtain ⟨lo, hlo_def⟩ : ∃ x, x = max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi_def⟩ : ∃ x, x = min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc kc + v - 1)) := ⟨_, rfl⟩
  rw [← hlo_def, ← hhi_def] at hlo_le_hi hnot_pt11
  have hlo_b : d2_lo ≤ lo ∧ sb + k * a + 1 ≤ lo ∧ sc + minSum Lc kc + 1 ≤ lo := by
    rw [hlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hhi_b : hi ≤ d2_hi ∧ hi ≤ sb + k * a + w - 1 ∧ hi ≤ sc + maxSum Lc kc + v - 1 := by
    rw [hhi_def]; exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have htry_d : ∀ d2, lo ≤ d2 → d2 ≤ hi →
      ¬ (d2 = sb + k * a + 1 ∧ d2 = sc + minSum Lc kc + 1) →
      ¬ (d2 = sb + k * a + w - 1 ∧ d2 = sc + maxSum Lc kc + v - 1) →
      ∃ (d2' : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
        d2_lo ≤ d2' ∧ d2' ≤ d2_hi ∧
        (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
        w2 + sb + k * a = d2' ∧ v2 + sc + c2.sum = d2' ∧
        w1 + w2 = w ∧ v1 + v2 = v ∧
        1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
        3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := fun d2 hd1 hd2 hn1 hn2 => by
    have hrun := h2_const_try_d2_no_ne (a := a) (w := w) (v := v) (sb := sb) (sc := sc) (k := k)
      (kc := kc) (d2 := d2) hsc hgc hw3 hv3 hkc
      (by clear * - hd1 hlo_b; omega) (by clear * - hd2 hhi_b; omega)
      (by clear * - hd1 hlo_b; omega) (by clear * - hd2 hhi_b; omega)
      (by intro hw21; clear * - hw21 hd1 hlo_b hn1; omega)
      (by
        dsimp only
        refine ⟨?_, ?_⟩
        · have hmnc_le := minSum_le_maxSum hsc hkc
          clear * - hd1 hd2 hlo_b hhi_b hn1 hn2 hmnc_le hw3 hv3; split_ifs <;> omega
        · by_cases h1 : max (minSum Lc kc) (d2 - sc - (if w - (d2 - sb - k * a) = 1 then v - 2 else v - 1)) ≤ minSum Lc kc
          · left; exact h1
          · by_cases h2 : maxSum Lc kc ≤ min (maxSum Lc kc) (d2 - sc - (if d2 - sb - k * a = 1 then 2 else 1))
            · right; left; exact h2
            · right; right; clear * - h1 h2 hd1 hd2 hlo_b hhi_b hw3 hv3; split_ifs at h1 h2 ⊢ <;> omega)
    rcases hrun with ⟨c1, c2, w1, w2, v1, v2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨d2, c1, c2, w1, w2, v1, v2, by clear * - hd1 hlo_b; omega, by clear * - hd2 hhi_b; omega,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  by_cases heq : lo = hi
  · rcases hnot_pt11 heq with ⟨hn1, hn2⟩
    exact htry_d lo le_rfl hlo_le_hi hn1 hn2
  · by_cases hlo_bad : lo = sb + k * a + 1 ∧ lo = sc + minSum Lc kc + 1
    · by_cases hhi_bad : lo + 1 = sb + k * a + w - 1 ∧ lo + 1 = sc + maxSum Lc kc + v - 1
      · exfalso
        have hmnc_le := minSum_le_maxSum hsc hkc
        clear * - hlo_bad hhi_bad hmnc_le hw3 hv3 hwv7; omega
      · exact htry_d (lo + 1) (by clear * - heq hlo_le_hi; omega) (by clear * - heq hlo_le_hi; omega)
          (by clear * - hlo_bad; omega) hhi_bad
    · exact htry_d lo le_rfl hlo_le_hi hlo_bad (by
        intro h2
        clear * - heq hlo_le_hi hhi_b h2; omega)

/-- Master `const_vs_list` crossing lemma: given `ok_u(klo)` and `ok_l(khi)` on `[klo, khi]`,
    finds the maximal `k ∈ [klo, khi]` with `ok_u(k)` and proves EITHER `lo ≤ hi` at `k`,
    OR `k < khi` with exact crossing-gap inequalities (forcing `(v - Lc[0]) + (w - a) ≤ 2`
    whenever `d2_lo ≤ sb + k * a + w - 1` and `sb + (k + 1) * a + 1 ≤ d2_hi` and `sc + minSum Lc kc + 1 ≤ d2_hi`). -/
private lemma h2_const_find_k {Lc : List ℕ} {a w v sb sc target klo khi d2_lo d2_hi : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hklo_hi : klo ≤ khi) (_hkhi_T : khi ≤ target) (hklo_L : target - klo ≤ Lc.length)
    (_hd_le : d2_lo ≤ d2_hi)
    (hok_u_lo : max d2_lo (sb + klo * a + 1) ≤ min d2_hi (sc + maxSum Lc (target - klo) + v - 1))
    (hok_l_hi : max d2_lo (sc + minSum Lc (target - khi) + 1) ≤ min d2_hi (sb + khi * a + w - 1)) :
    ∃ k, klo ≤ k ∧ k ≤ khi ∧
      max d2_lo (sb + k * a + 1) ≤ min d2_hi (sc + maxSum Lc (target - k) + v - 1) ∧
      (max d2_lo (max (sb + k * a + 1) (sc + minSum Lc (target - k) + 1)) ≤
        min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc (target - k) + v - 1)) ∨
       (k < khi ∧
        min d2_hi (sc + maxSum Lc (target - (k + 1)) + v - 1) < max d2_lo (sb + (k + 1) * a + 1) ∧
        min d2_hi (sb + k * a + w - 1) < max d2_lo (sc + minSum Lc (target - k) + 1))) := by
  let P : ℕ → Prop := fun k =>
    max d2_lo (sb + k * a + 1) ≤ min d2_hi (sc + maxSum Lc (target - k) + v - 1)
  rcases exists_max_below (P := P) hklo_hi hok_u_lo with ⟨k, hkl, hkh, hPk, hmax⟩
  refine ⟨k, hkl, hkh, hPk, ?_⟩
  by_cases hov : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc (target - k) + 1)) ≤
      min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc (target - k) + v - 1))
  · exact Or.inl hov
  · right
    have hmn_le : minSum Lc (target - k) ≤ maxSum Lc (target - k) :=
      minSum_le_maxSum hsc (by clear * - hkl hklo_L; omega)
    have hPk1 : d2_lo ≤ d2_hi ∧ d2_lo ≤ sc + maxSum Lc (target - k) + v - 1 ∧
        sb + k * a + 1 ≤ d2_hi ∧ sb + k * a + 1 ≤ sc + maxSum Lc (target - k) + v - 1 := by
      dsimp only [P] at hPk
      exact ⟨le_trans (le_max_left _ _) (le_trans hPk (min_le_left _ _)),
        le_trans (le_max_left _ _) (le_trans hPk (min_le_right _ _)),
        le_trans (le_max_right _ _) (le_trans hPk (min_le_left _ _)),
        le_trans (le_max_right _ _) (le_trans hPk (min_le_right _ _))⟩
    have hfail_l : min d2_hi (sb + k * a + w - 1) < max d2_lo (sc + minSum Lc (target - k) + 1) := by
      by_contra hge
      have hle' := not_lt.mp hge
      have ha1 : d2_lo ≤ sb + k * a + w - 1 := le_trans (le_max_left _ _) (le_trans hle' (min_le_right _ _))
      have ha2 : sc + minSum Lc (target - k) + 1 ≤ d2_hi := le_trans (le_max_right _ _) (le_trans hle' (min_le_left _ _))
      have ha3 : sc + minSum Lc (target - k) + 1 ≤ sb + k * a + w - 1 :=
        le_trans (le_max_right _ _) (le_trans hle' (min_le_right _ _))
      have hle_sb : sb + k * a + 1 ≤ sb + k * a + w - 1 := by clear * - hw2; omega
      have hle_sc : sc + minSum Lc (target - k) + 1 ≤ sc + maxSum Lc (target - k) + v - 1 := by
        clear * - hmn_le hv2; omega
      have hcov : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc (target - k) + 1)) ≤
          min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc (target - k) + v - 1)) :=
        max_le (le_min hPk1.1 (le_min ha1 hPk1.2.1))
          (max_le (le_min hPk1.2.2.1 (le_min hle_sb hPk1.2.2.2))
            (le_min ha2 (le_min ha3 hle_sc)))
      exact hov hcov
    have hk_lt : k < khi := by
      by_contra hge
      have hkeq : k = khi := by clear * - hge hkh; omega
      rw [hkeq] at hfail_l
      exact absurd hok_l_hi (not_le_of_gt hfail_l)
    have hfail_u := lt_of_not_ge (hmax hk_lt)
    exact ⟨hk_lt, hfail_u, hfail_l⟩

/-- Crossing-gap lower bound: for any sorted `Lc` with `1 ≤ kc ≤ Lc.length`,
    `minSum Lc kc + (v - Lc[0]) ≤ maxSum Lc (kc - 1) + v` (i.e., `minSum Lc kc ≤ maxSum Lc (kc - 1) + Lc[0]`). -/
private lemma h2_minSum_le_maxSum_pred_add_head {Lc : List ℕ} (hsc : Lc.Pairwise (· ≤ ·))
    {kc : ℕ} (hkc1 : 1 ≤ kc) (hkc_le : kc ≤ Lc.length) :
    minSum Lc kc ≤ maxSum Lc (kc - 1) + Lc[0]'(by omega) := by
  have h := head_golden_crossing hsc (k := kc - 1) (by omega)
  rwa [show kc - 1 + 1 = kc by omega] at h

-- =========================================================================
-- Section 0c: Universal +1 Coprimality Bridges & Const-Overlap Dispatcher
-- =========================================================================

/-- Extract the maximum element `v` and sorted remaining list `L` from a multiset of card `≥ 2`. -/
private lemma h2_sorted_max_decomp {m : Multiset ℕ} (hcard : 2 ≤ m.card) (_hc2 : ∀ y ∈ m, 2 ≤ y) :
    ∃ (v : ℕ) (L : List ℕ), L.Pairwise (· ≤ ·) ∧ m = v ::ₘ (L : Multiset ℕ) ∧
      L ≠ [] ∧ ∀ z ∈ L, z ≤ v := by
  set Lall := m.sort (· ≤ ·)
  have hsAll : Lall.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
  have hAll_eq : (Lall : Multiset ℕ) = m := Multiset.sort_eq m (· ≤ ·)
  have hAll_len : Lall.length = m.card := by
    have := congrArg Multiset.card hAll_eq; simpa using this
  have hAll_ne : Lall ≠ [] := List.ne_nil_of_length_pos (by omega)
  set v := Lall[Lall.length - 1]'(by omega)
  set L := Lall.dropLast
  have hsplit : Lall = L ++ [v] := by
    have h1 := List.dropLast_append_getLast hAll_ne
    have h2 : Lall.getLast hAll_ne = v := List.getLast_eq_getElem hAll_ne
    rw [h2] at h1; exact h1.symm
  have hsL : L.Pairwise (· ≤ ·) := (List.pairwise_append.mp (hsplit ▸ hsAll)).1
  have hL_len : L.length = Lall.length - 1 := by
    have := congrArg List.length hsplit; simp at this; omega
  refine ⟨v, L, hsL, ?_, List.ne_nil_of_length_pos (by omega), fun z hz => ?_⟩
  · rw [← hAll_eq, hsplit, ← Multiset.coe_add, add_comm]; simp
  · rcases List.getElem_of_mem (by rw [hsplit]; exact List.mem_append_left [v] hz : z ∈ Lall) with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsAll (by omega : i ≤ Lall.length - 1) (by omega)

/-- Erase one occurrence of `x ∈ L` from a sorted list `L`, preserving sortedness. -/
private lemma h2_sorted_erase {L : List ℕ} {x : ℕ} (hs : L.Pairwise (· ≤ ·)) (hx : x ∈ L) :
    ∃ L' : List ℕ, L'.Pairwise (· ≤ ·) ∧ (L : Multiset ℕ) = x ::ₘ (L' : Multiset ℕ) ∧
      L'.length = L.length - 1 ∧ L'.sum + x = L.sum ∧ ∀ z ∈ L', z ∈ L := by
  have hpe : L.Perm (x :: L.erase x) := List.perm_cons_erase hx
  have hcoe : (L : Multiset ℕ) = x ::ₘ (L.erase x : Multiset ℕ) :=
    Multiset.coe_eq_coe.mpr hpe
  have hlen := congrArg Multiset.card hcoe
  have hsum := congrArg Multiset.sum hcoe
  simp only [Multiset.coe_card, Multiset.card_cons, Multiset.sum_coe, Multiset.sum_cons] at hlen hsum
  exact ⟨L.erase x, hs.sublist List.erase_sublist, hcoe, by omega, by omega, fun z hz => List.mem_of_mem_erase hz⟩

/-- For every Piece A2 triple (`b = m^r`, `3 ≤ m`, `3 ≤ r`, `2 ≤ r3(c)`), `m - 2 ≤ s` (hence `m - 3 ≤ s`). -/
private lemma h2_a2_m_sub_two_le_s {d p q s m r : ℕ} {c : Multiset ℕ}
    (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d)
    (hc2 : ∀ y ∈ c, 2 ≤ y) (hcs : c.sum = d) (hc_r3 : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hcard : r + c.card = p + q - 2) :
    m - 2 ≤ s := by
  have hc_sum_ge : 2 * c.card + 2 ≤ c.sum := by
    have hsplit : c = c.filter (3 ≤ ·) + c.filter (fun y => ¬ (3 ≤ y)) := (Multiset.filter_add_not _ c).symm
    have h1 := congrArg Multiset.card hsplit
    have h2 := congrArg Multiset.sum hsplit
    simp only [Multiset.card_add, Multiset.sum_add] at h1 h2
    have hge3 : 3 * (c.filter (3 ≤ ·)).card ≤ (c.filter (3 ≤ ·)).sum :=
      h2_ms_ge_sum (fun y hy => (Multiset.mem_filter.mp hy).2)
    have hge2 : 2 * (c.filter (fun y => ¬ (3 ≤ y))).card ≤ (c.filter (fun y => ¬ (3 ≤ y))).sum :=
      h2_ms_ge_sum (fun y hy => hc2 y (Multiset.mem_filter.mp hy).1)
    omega
  have hrm_ge : r * (m - 2) + 2 * r = r * m := by
    have : (m - 2) + 2 = m := by omega
    calc r * (m - 2) + 2 * r = r * ((m - 2) + 2) := by ring
      _ = r * m := by rw [this]
  have h3m : 3 * (m - 2) ≤ r * (m - 2) := Nat.mul_le_mul_right (m - 2) hr3
  omega

/-- Coprime-to-`M` GCD killer for `A2-1` (`M ∣ all`):
    when `M ≥ 2`, `M ∣ u` for all `u ∈ b2 + c2`, and `ex % M = 1`, we automatically get:
    1. `b2.sum ≠ ex + c2.sum` (hence `w2 ≠ v2`), and
    2. `g * (b2.card + (ex ::ₘ c2).card) ≤ max b2.sum (ex ::ₘ c2).sum`, giving `HasR1Edge`! -/
private lemma h2_a2_mdiv_hasR1Edge {d2 w2 v2 ex M : ℕ} {b2 c2 : Multiset ℕ}
    (hw1 : 1 ≤ w2) (hv1 : 1 ≤ v2) (hM2 : 2 ≤ M)
    (hb2_pos : ∀ x ∈ b2, 2 ≤ x) (hc2_pos : ∀ y ∈ c2, 2 ≤ y)
    (hb2_M : ∀ x ∈ b2, M ∣ x) (hc2_M : ∀ y ∈ c2, M ∣ y)
    (hex_mod : ex % M = 1)
    (hbs : w2 + b2.sum = d2) (hcs : v2 + (ex + c2.sum) = d2)
    (hcard3 : 1 ≤ b2.card + c2.card) :
    HasR1Edge d2 (b2.card + (ex ::ₘ c2).card + 1) (w2 ::ₘ b2) (v2 ::ₘ ex ::ₘ c2) w2 v2 := by
  have hex_pos : 1 ≤ ex := by
    by_contra hlt; have : ex = 0 := by omega
    rw [this, Nat.zero_mod] at hex_mod; omega
  have hMb : M ∣ b2.sum := Multiset.dvd_sum hb2_M
  have hMc : M ∣ c2.sum := Multiset.dvd_sum hc2_M
  have hne_s : b2.sum ≠ ex + c2.sum := by
    intro heq
    have h1 : b2.sum % M = 0 := Nat.mod_eq_zero_of_dvd hMb
    have h2 : c2.sum % M = 0 := Nat.mod_eq_zero_of_dvd hMc
    have h3 : (ex + c2.sum) % M = 1 := by
      rw [Nat.add_mod, hex_mod, h2, add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [heq] at h1; omega
  have hwv : w2 ≠ v2 := by omega
  by_cases hex1 : ex = 1
  · subst hex1
    have h2b : 2 * b2.card ≤ b2.sum := h2_ms_ge_sum hb2_pos
    have h2c : 2 * c2.card ≤ c2.sum := h2_ms_ge_sum hc2_pos
    exact h2_hasR1Edge_h0_of_one (by simp only [Multiset.card_cons]; omega) hw1 hv1 (by omega)
      (fun x hx => by have := hb2_pos x hx; omega)
      (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy'; exact Nat.zero_lt_one; have := hc2_pos y hy'; omega)
      hbs (by simpa [Multiset.sum_cons] using hcs)
      (by simp only [Multiset.card_cons]; omega)
      (Or.inr (Multiset.mem_cons_self 1 c2))
  · exact h2_hasR1Edge_h0_of_mod_M hw1 hv1 hM2 (by omega) hex_mod hb2_pos hc2_pos hb2_M hc2_M
      hbs (by simpa [Multiset.sum_cons] using hcs)

/-- Symmetric version with `ex` on the `b2` side. -/
private lemma h2_a2_mdiv_hasR1Edge_b {d2 w2 v2 ex M : ℕ} {b2 c2 : Multiset ℕ}
    (hw1 : 1 ≤ w2) (hv1 : 1 ≤ v2) (hM2 : 2 ≤ M)
    (hb2_pos : ∀ x ∈ b2, 2 ≤ x) (hc2_pos : ∀ y ∈ c2, 2 ≤ y)
    (hb2_M : ∀ x ∈ b2, M ∣ x) (hc2_M : ∀ y ∈ c2, M ∣ y)
    (hex_mod : ex % M = 1)
    (hbs : w2 + (ex + b2.sum) = d2) (hcs : v2 + c2.sum = d2)
    (hcard3 : 1 ≤ b2.card + c2.card) :
    HasR1Edge d2 ((ex ::ₘ b2).card + c2.card + 1) (w2 ::ₘ ex ::ₘ b2) (v2 ::ₘ c2) w2 v2 := by
  have hr := hasR1Edge_symm (h2_a2_mdiv_hasR1Edge hv1 hw1 hM2 hc2_pos hb2_pos hc2_M hb2_M hex_mod hcs hbs (by omega))
  rwa [show c2.card + (ex ::ₘ b2).card + 1 = (ex ::ₘ b2).card + c2.card + 1 by omega] at hr

/-- Solves an explicit overlapping `(k, f2)` for `A2-1` (`M ∣ all`) via `h2_const_at_k_no_ne` + `h2_a2_mdiv_hasR1Edge`. -/
private lemma h2_a2_mdiv_solve_at_k {d f1 f2 s M m r v' y0 ex sb sc t k : ℕ} {L : List ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hM2 : 2 ≤ M) (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hv3 : 3 ≤ v') (hMm : M ∣ m)
    (hsL : L.Pairwise (· ≤ ·))
    (hL_b : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v') (hL_M : ∀ z ∈ L, M ∣ z)
    (ht_s : t ≤ s) (hex_pos : 1 ≤ ex) (hex_mod : ex % M = 1)
    (hmode : (sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
             (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
             (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d))
    (hcard : (r - 2) + L.length = f1 + f2 - 6)
    (hk_le : k ≤ r - 2) (hk_T : k ≤ f2 - 3) (hkc_le : f2 - 3 - k ≤ L.length)
    (hov : max (max (f2 - 1) (max (sb + 1) (sc + 1))) (max (sb + k * m + 1) (sc + minSum L (f2 - 3 - k) + 1)) ≤
      min (f2 - 1 + (s - t)) (min (sb + k * m + m - 1) (sc + maxSum L (f2 - 3 - k) + v' - 1))) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v' ::ₘ y0 ::ₘ (L : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set Dlo := max (f2 - 1) (max (sb + 1) (sc + 1))
  set Dhi := f2 - 1 + (s - t)
  set kc := f2 - 3 - k
  have hkkc : k + kc = f2 - 3 := by omega
  have hgL : maxGapOk (v' - 2) L := fun i hi => by
    have := (hL_b (L[i]'(by omega)) (List.getElem_mem (by omega))).1
    have := (hL_b (L[i + 1]'hi) (List.getElem_mem hi)).2; omega
  have hnot11 : max Dlo (max (sb + k * m + 1) (sc + minSum L kc + 1)) =
      min Dhi (min (sb + k * m + m - 1) (sc + maxSum L kc + v' - 1)) →
      let d2 := max Dlo (max (sb + k * m + 1) (sc + minSum L kc + 1))
      ¬ (d2 = sb + k * m + m - 1 ∧ d2 = sc + maxSum L kc + v' - 1) := by
    intro heq d2 ⟨h1, h2⟩
    have hDlo_eq : d2 = Dlo := by
      have : d2 = Dlo ∨ d2 = sb + k * m + 1 ∨ d2 = sc + minSum L kc + 1 := by dsimp only [d2]; omega
      rcases this with h | h | h; exact h; omega; have := minSum_le_maxSum hsL hkc_le; omega
    have hDlo_or : Dlo = f2 - 1 ∨ Dlo = sb + 1 ∨ Dlo = sc + 1 := by dsimp only [Dlo]; omega
    rcases hDlo_or with h | h | h
    · have h2k : 2 * k ≤ k * m := by nlinarith only [hm3]
      have h2kc : 2 * kc ≤ maxSum L kc := maxSum_ge_two_mul (fun z hz => (hL_b z hz).1) hkc_le
      have hsbsc : 1 ≤ sb + sc := by rcases hmode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega
      omega
    · omega
    · omega
  have hne_mod_mn : sb + k * m ≠ sc + minSum L kc := by
    have hM_km : M ∣ k * m := dvd_mul_of_dvd_right hMm k
    have hM_mn : M ∣ minSum L kc := by
      simp only [minSum]
      have h1 : ∀ z ∈ L.take kc, M ∣ z := fun z hz => hL_M z (List.mem_of_mem_take hz)
      have := Multiset.dvd_sum (s := (L.take kc : Multiset ℕ)) (fun z hz => h1 z (Multiset.mem_coe.mp hz))
      simpa using this
    intro heq
    have h1 := Nat.mod_eq_zero_of_dvd hM_km
    have h2 := Nat.mod_eq_zero_of_dvd hM_mn
    rcases hmode with ⟨hsb, hsc, _⟩ | ⟨hsb, hsc, _⟩ | ⟨hsb, hsc, _⟩
    · have hl : (0 + k * m) % M = 0 := by simpa using h1
      have hr : (ex + minSum L kc) % M = 1 := by
        rw [Nat.add_mod, hex_mod, h2, add_zero, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
      rw [hsb, hsc] at heq; rw [heq] at hl; clear * - hl hr; omega
    · have hl : (ex + k * m) % M = 1 := by
        rw [Nat.add_mod, hex_mod, h1, add_zero, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
      have hr : (0 + minSum L kc) % M = 0 := by simpa using h2
      rw [hsb, hsc] at heq; rw [heq] at hl; clear * - hl hr; omega
    · have hl : (ex + k * m) % M = 1 := by
        rw [Nat.add_mod, hex_mod, h1, add_zero, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
      have hr : (0 + minSum L kc) % M = 0 := by simpa using h2
      rw [hsb, hsc] at heq; rw [heq] at hl; clear * - hl hr; omega
  have hne_mod_mx : sb + k * m ≠ sc + maxSum L kc := by
    have hM_km : M ∣ k * m := dvd_mul_of_dvd_right hMm k
    have hM_mx : M ∣ maxSum L kc := by
      simp only [maxSum]
      have h1 : ∀ z ∈ L.drop (L.length - kc), M ∣ z := fun z hz => hL_M z (List.mem_of_mem_drop hz)
      have := Multiset.dvd_sum (s := (L.drop (L.length - kc) : Multiset ℕ)) (fun z hz => h1 z (Multiset.mem_coe.mp hz))
      simpa using this
    intro heq
    have h1 := Nat.mod_eq_zero_of_dvd hM_km
    have h2 := Nat.mod_eq_zero_of_dvd hM_mx
    rcases hmode with ⟨hsb, hsc, _⟩ | ⟨hsb, hsc, _⟩ | ⟨hsb, hsc, _⟩
    · have hl : (0 + k * m) % M = 0 := by simpa using h1
      have hr : (ex + maxSum L kc) % M = 1 := by
        rw [Nat.add_mod, hex_mod, h2, add_zero, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
      rw [hsb, hsc] at heq; rw [heq] at hl; clear * - hl hr; omega
    · have hl : (ex + k * m) % M = 1 := by
        rw [Nat.add_mod, hex_mod, h1, add_zero, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
      have hr : (0 + maxSum L kc) % M = 0 := by simpa using h2
      rw [hsb, hsc] at heq; rw [heq] at hl; clear * - hl hr; omega
    · have hl : (ex + k * m) % M = 1 := by
        rw [Nat.add_mod, hex_mod, h1, add_zero, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
      have hr : (0 + maxSum L kc) % M = 0 := by simpa using h2
      rw [hsb, hsc] at heq; rw [heq] at hl; clear * - hl hr; omega
  have hsplit_ex : ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      Dlo ≤ d2 ∧ d2 ≤ Dhi ∧ (L : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * m = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = m ∧ v1 + v2 = v' ∧ 1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
    by_cases hmv7 : 7 ≤ m + v'
    · exact h2_const_at_k_no_ne hsL hgL hm3 hv3 hmv7 hkc_le hov (fun heq =>
        ⟨by intro ⟨h1, h2⟩; exact hne_mod_mn (by clear * - h1 h2; omega), hnot11 heq⟩)
    · have hm_eq3 : m = 3 := by clear * - hm3 hv3 hmv7; omega
      have hv_eq3 : v' = 3 := by clear * - hm3 hv3 hmv7; omega
      obtain ⟨lo, hlo_def⟩ : ∃ x, x = max Dlo (max (sb + k * m + 1) (sc + minSum L kc + 1)) := ⟨_, rfl⟩
      obtain ⟨hi, hhi_def⟩ : ∃ x, x = min Dhi (min (sb + k * m + m - 1) (sc + maxSum L kc + v' - 1)) := ⟨_, rfl⟩
      have hlo_le_hi : lo ≤ hi := by rw [hlo_def, hhi_def]; exact hov
      have hlo_b : Dlo ≤ lo ∧ sb + k * m + 1 ≤ lo ∧ sc + minSum L kc + 1 ≤ lo := by
        rw [hlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
          le_trans (le_max_right _ _) (le_max_right _ _)⟩
      have hhi_b : hi ≤ Dhi ∧ hi ≤ sb + k * m + m - 1 ∧ hi ≤ sc + maxSum L kc + v' - 1 := by
        rw [hhi_def]; exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
          le_trans (min_le_right _ _) (min_le_right _ _)⟩
      have hmnc_le := minSum_le_maxSum hsL hkc_le
      rcases h2_const_try_d2_no_ne (a := m) (w := m) (v := v') (sb := sb) (sc := sc) (k := k)
          (kc := kc) (d2 := lo) hsL hgL hm3 hv3 hkc_le
          hlo_b.2.1 (le_trans hlo_le_hi hhi_b.2.1) hlo_b.2.2 (le_trans hlo_le_hi hhi_b.2.2)
          (by intro hw21; clear * - hw21 hlo_b hne_mod_mn; omega)
          (by
            dsimp only
            have hnot_top : ¬ (lo = sb + k * m + m - 1 ∧ lo = sc + maxSum L kc + v' - 1) := by
              intro ⟨h1, h2⟩; exact hne_mod_mx (by clear * - h1 h2 hm_eq3 hv_eq3; omega)
            refine ⟨?_, ?_⟩
            · clear * - hlo_b hhi_b hlo_le_hi hmnc_le hne_mod_mn hnot_top hm_eq3 hv_eq3; split_ifs <;> omega
            · right; right; clear * - hlo_b hhi_b hlo_le_hi hmnc_le hne_mod_mn hnot_top hm_eq3 hv_eq3; split_ifs <;> omega) with
        ⟨c1, c2, w1, w2, v1, v2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      exact ⟨lo, c1, c2, w1, w2, v1, v2, hlo_b.1, le_trans hlo_le_hi hhi_b.1,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rcases hsplit_ex with
    ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, _⟩
  set b1 := Multiset.replicate (r - 2 - k) m
  set b2 := Multiset.replicate k m
  have hspb : Multiset.replicate (r - 2) m = b1 + b2 := by
    dsimp only [b1, b2]; rw [← Multiset.replicate_add]; congr 1; exact (Nat.sub_add_cancel hk_le).symm
  have hb_tot : m ::ₘ m ::ₘ (b1 + b2) = Multiset.replicate r m := by
    rw [← hspb, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; clear * - hr3; omega
  have hb2_s : b2.sum = k * m := by simp [b2, Multiset.sum_replicate, smul_eq_mul]
  have hb1_s : b1.sum = (r - 2 - k) * m := by simp [b1, Multiset.sum_replicate, smul_eq_mul]
  have hrb_mul : (r - 2 - k) * m + k * m = (r - 2) * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
  have hc_s_eq : c1.sum + c2.sum = L.sum := by
    have := congrArg Multiset.sum hsp; simp only [Multiset.sum_coe, Multiset.sum_add] at this; clear * - this; omega
  have hc_c_eq : c1.card + c2.card = L.length := by
    have := congrArg Multiset.card hsp; simp only [Multiset.coe_card, Multiset.card_add] at this; clear * - this; omega
  have hb1_p : ∀ x ∈ b1, 1 ≤ x := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hm3; omega
  have hc1_p : ∀ z ∈ c1, 1 ≤ z := fun z hz => by
    have := (hL_b z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inl hz)))).1; clear * - this; omega
  have hb2_2 : ∀ x ∈ b2, 2 ≤ x := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hm3; omega
  have hc2_2 : ∀ z ∈ c2, 2 ≤ z := fun z hz => (hL_b z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inr hz)))).1
  have hb2_M : ∀ x ∈ b2, M ∣ x := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact hMm
  have hc2_M : ∀ z ∈ c2, M ∣ z := fun z hz => hL_M z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inr hz)))
  have hcard1 : b1.card + c1.card = f1 - 3 := by
    simp only [b1, Multiset.card_replicate]; clear * - hcard hc_c_eq hcd hkkc hk_le hf1 hf2; omega
  have hd2_lo' : f2 - 1 ≤ d2 := le_trans (le_max_left _ _) hd1
  rcases hmode with ⟨hsb0, hsc_ex, hmy, hex_eq, ht_eq, hrm_d, hLyv⟩ |
    ⟨hsb_ex, hsc0, hy3, hym, hex_eq, ht_eq, hrm_d, hLyv⟩ |
    ⟨hsb_ex, hsc0, hy2, hm4, hex_eq, ht_eq, hrm_d, hLyv⟩
  · have ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ b2) (v2 ::ₘ (y0 - m + 1) ::ₘ c2) w2 v2 := by
      have hr := h2_a2_mdiv_hasR1Edge (d2 := d2) hw2 hv2 hM2 hb2_2 hc2_2 hb2_M hc2_M hex_mod
        (by clear * - hwb hb2_s hsb0; omega) (by clear * - hvc hsc_ex; omega)
        (by simp only [b2, Multiset.card_replicate]; clear * - hcd hkkc hf2; omega)
      rw [← hex_eq]
      exact hasR1Edge_cast rfl (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hcd hkkc hf2; omega) hr
    have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := m) (y0 := y0)
      (w := m) (v := v') (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
      (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
      hf1 hf2 hs1 hpqs hm3 hmy (by clear * - ht_s ht_eq; omega) hd2_lo' (by clear * - hd2 ht_eq; dsimp only [Dhi] at hd2; omega)
      hw1 hw2 hv1 hv2 hww hvv hwv1 hb1_p hc1_p
      (by clear * - hrm_d hrb_mul hb1_s hwb hww hsb0; omega)
      (by clear * - hLyv hc_s_eq hvc hvv hsc_ex hex_eq hmy hm3; omega) hcard1 ht2
    exact h2_real_cast rfl rfl hb_tot (by rw [hsp]) hgl
  · have ht2 : HasR1Edge d2 (f2 - 1) (v2 ::ₘ c2) (w2 ::ₘ (m - y0 + 1) ::ₘ b2) v2 w2 := by
      have hr := h2_a2_mdiv_hasR1Edge (d2 := d2) hv2 hw2 hM2 hc2_2 hb2_2 hc2_M hb2_M hex_mod
        (by clear * - hvc hsc0; omega) (by clear * - hwb hb2_s hsb_ex; omega)
        (by simp only [b2, Multiset.card_replicate]; clear * - hcd hkkc hf2; omega)
      rw [← hex_eq]
      exact hasR1Edge_cast rfl (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hcd hkkc hf2; omega) hr
    have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := y0) (y0 := m)
      (w := v') (v := m) (w1 := v1) (w2 := v2) (v1 := w1) (v2 := w2) (d2 := d2)
      (b1 := c1) (b2 := c2) (c1 := b1) (c2 := b2)
      hf1 hf2 hs1 hpqs hy3 hym (by clear * - ht_s ht_eq; omega) hd2_lo' (by clear * - hd2 ht_eq; dsimp only [Dhi] at hd2; omega)
      hv1 hv2 hw1 hw2 hvv hww (by clear * - hwv1; omega) hc1_p hb1_p
      (by clear * - hLyv hc_s_eq hvc hvv hsc0; omega)
      (by clear * - hrm_d hrb_mul hb1_s hwb hww hsb_ex hex_eq hym hy3; omega)
      (by clear * - hcard1; omega) ht2
    exact h2_swap_bc (h2_real_cast rfl rfl (by rw [hsp]) hb_tot hgl)
  · subst hy2
    have ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ (m - 2 - 1) ::ₘ b2) (v2 ::ₘ c2) w2 v2 := by
      have hr := h2_a2_mdiv_hasR1Edge_b (d2 := d2) hw2 hv2 hM2 hb2_2 hc2_2 hb2_M hc2_M hex_mod
        (by clear * - hwb hb2_s hsb_ex; omega) (by clear * - hvc hsc0; omega)
        (by simp only [b2, Multiset.card_replicate]; clear * - hcd hkkc hf2; omega)
      rw [show m - 2 - 1 = ex by clear * - hex_eq; omega]
      exact hasR1Edge_cast rfl (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hcd hkkc hf2; omega) hr
    have hgl := h2_opWW_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := 2) (y0 := m)
      (w := m) (v := v') (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
      (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
      hf1 hf2 hs1 hpqs le_rfl hm4 (by clear * - ht_s ht_eq; omega) hd2_lo' (by clear * - hd2 ht_eq; dsimp only [Dhi] at hd2; omega)
      hw1 hw2 hv1 hv2 hww hvv hwv1 hb1_p hc1_p
      (by clear * - hrm_d hrb_mul hb1_s hwb hww hsb_ex hex_eq hm4; omega)
      (by clear * - hLyv hc_s_eq hvc hvv hsc0; omega) hcard1 ht2
    exact h2_real_cast rfl rfl hb_tot (by rw [hsp]) hgl

/-- Unified `A2-1` (`M ∣ all`) `opWB`/`opWW` engine at `(f1, f2)`:
    takes an overlap at some `k ∈ [klo, khi]` (for `opWB(m, y0)`, `opWB(y0, m)`, or `opWW(2, m)`)
    and immediately closes it via `h2_a2_mdiv_solve_at_k`!
    Returns EITHER a full realization OR exact crossing-gap inequalities at `k`. -/
private lemma h2_a2_mdiv_op_find {d f1 f2 s M m r v' y0 ex sb sc t : ℕ} {L : List ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hM2 : 2 ≤ M) (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hv3 : 3 ≤ v') (hMm : M ∣ m)
    (hsL : L.Pairwise (· ≤ ·))
    (hL_b : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v') (hL_M : ∀ z ∈ L, M ∣ z)
    (ht_s : t ≤ s) (hex_pos : 1 ≤ ex) (hex_mod : ex % M = 1)
    (hmode : (sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
             (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
             (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d))
    (hcard : (r - 2) + L.length = f1 + f2 - 6)
    (hDlo_le : max (f2 - 1) (max (sb + 1) (sc + 1)) ≤ f2 - 1 + (s - t))
    (hok_u_lo : max (max (f2 - 1) (max (sb + 1) (sc + 1))) (sb + max 0 (f2 - 3 - L.length) * m + 1) ≤
      min (f2 - 1 + (s - t)) (sc + maxSum L (f2 - 3 - max 0 (f2 - 3 - L.length)) + v' - 1))
    (hok_l_hi : max (max (f2 - 1) (max (sb + 1) (sc + 1))) (sc + minSum L (f2 - 3 - min (r - 2) (f2 - 3)) + 1) ≤
      min (f2 - 1 + (s - t)) (sb + min (r - 2) (f2 - 3) * m + m - 1)) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v' ::ₘ y0 ::ₘ (L : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (∃ k, max 0 (f2 - 3 - L.length) ≤ k ∧ k < min (r - 2) (f2 - 3) ∧
      min (f2 - 1 + (s - t)) (sc + maxSum L (f2 - 3 - (k + 1)) + v' - 1) <
        max (max (f2 - 1) (max (sb + 1) (sc + 1))) (sb + (k + 1) * m + 1) ∧
      min (f2 - 1 + (s - t)) (sb + k * m + m - 1) <
        max (max (f2 - 1) (max (sb + 1) (sc + 1))) (sc + minSum L (f2 - 3 - k) + 1)) := by
  have hklo_hi : max 0 (f2 - 3 - L.length) ≤ min (r - 2) (f2 - 3) := by
    clear * - hcard hf1 hf2 hr3; omega
  rcases h2_const_find_k (a := m) (w := m) (v := v') (sb := sb) (sc := sc) (target := f2 - 3)
      (klo := max 0 (f2 - 3 - L.length)) (khi := min (r - 2) (f2 - 3))
      (d2_lo := max (f2 - 1) (max (sb + 1) (sc + 1))) (d2_hi := f2 - 1 + (s - t))
      hsL (by clear * - hm3; omega) (by clear * - hv3; omega) hklo_hi (min_le_right _ _)
      (by clear * -; omega) hDlo_le hok_u_lo hok_l_hi with ⟨k, hkl, hkh, _, hov | ⟨hk_lt, hfu, hfl⟩⟩
  · exact Or.inl (h2_a2_mdiv_solve_at_k hf1 hf2 hs1 hpqs hM2 hm3 hr3 hv3 hMm hsL hL_b hL_M
      ht_s hex_pos hex_mod hmode hcard (le_trans hkh (min_le_left _ _)) (le_trans hkh (min_le_right _ _))
      (by clear * - hkl; omega) hov)
  · exact Or.inr ⟨k, hkl, hk_lt, hfu, hfl⟩

/-- Lower endpoint bound `hok_u_lo` for `h2_a2_mdiv_run_at_p`. -/
private lemma h2_a2_mdiv_run_u_lo {d p q s m r v' y0 ex sb sc t : ℕ} {L : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (_hm_s : m - 2 ≤ s)
    (hrm2 : (r - 2) * m + 2 * m = d)
    (hv'3 : 3 ≤ v') (hsL : L.Pairwise (· ≤ ·)) (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v')
    (hcardL : (r - 2) + L.length = q + p - 6) (hLsum : L.sum + y0 + v' = d)
    (hDlo_le : max (p - 1) (max (sb + 1) (sc + 1)) ≤ p - 1 + (s - t))
    (hmd :
      (sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d)) :
    max (max (p - 1) (max (sb + 1) (sc + 1))) (sb + max 0 (p - 3 - L.length) * m + 1) ≤
      min (p - 1 + (s - t)) (sc + maxSum L (p - 3 - max 0 (p - 3 - L.length)) + v' - 1) := by
  set klo := max 0 (p - 3 - L.length)
  have h1 : sb + klo * m + 1 ≤ p - 1 + (s - t) := by
    by_cases hk0 : klo = 0
    · rw [hk0, zero_mul, add_zero]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDlo_le
    · have hk_eq : klo = p - 3 - L.length := by clear * - hk0; dsimp only [klo] at hk0 ⊢; omega
      have hLp : L.length < p - 3 := by clear * - hk0; dsimp only [klo] at hk0; omega
      have hq3m : (q - 2) * m ≤ (r - 2 - klo) * m + m := by
        have : q - 2 = (r - 2 - klo) + 1 := by clear * - hk_eq hLp hcardL hq4 hqp hr3; omega
        rw [this, Nat.add_mul, one_mul]
      have hmul : (r - 2 - klo) * m + klo * m = (r - 2) * m := by
        rw [← Nat.add_mul]; congr 1; clear * - hk_eq hLp hcardL hq4 hqp hr3; omega
      have hq_ge : q + 2 ≤ (q - 2) * m := by
        have : (q - 2) * 3 ≤ (q - 2) * m := Nat.mul_le_mul_left (q - 2) hm3
        clear * - this hq4; omega
      rcases hmd with ⟨rfl, rfl, _, _, rfl, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, hm4, rfl, rfl, _, _⟩
      · clear * - hq3m hmul hq_ge hrm2 hpqs _hm_s hm3 hq4 hqp hs1; omega
      · clear * - hq3m hmul hq_ge hrm2 hpqs _hm_s hm3 hy3 hym hq4 hqp hs1; omega
      · clear * - hq3m hmul hq_ge hrm2 hpqs _hm_s hm4 hq4 hqp hs1; omega
  have h2 : p - 1 ≤ sc + maxSum L (p - 3 - klo) + v' - 1 := by
    by_cases hk0 : klo = 0
    · have hkp : p - 3 - klo = p - 3 := by clear * - hk0; omega
      rw [hkp]
      have h2p : 2 * (p - 3) ≤ maxSum L (p - 3) :=
        maxSum_ge_two_mul (fun z hz => (hLb z hz).1) (by clear * - hk0; dsimp only [klo] at hk0; omega)
      clear * - h2p hv'3 hq4 hqp; omega
    · have hfull : p - 3 - klo = L.length := by clear * - hk0; dsimp only [klo] at hk0 ⊢; omega
      rw [hfull, show maxSum L L.length = L.sum by simp [maxSum]]
      have h2L : L.length * 2 ≤ L.sum := list_length_mul_le_sum (fun z hz => (hLb z hz).1)
      have hrm_ge : (r - 2) * 3 ≤ (r - 2) * m := Nat.mul_le_mul_left (r - 2) hm3
      rcases hmd with ⟨rfl, rfl, hmy, rfl, _, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, _, _, _⟩
      · clear * - h2L hrm_ge hrm2 hLsum hcardL hpqs hq4 hqp hs1 hm3 hr3 hv'3 hmy; omega
      · clear * - h2L hrm_ge hrm2 hLsum hcardL hpqs hq4 hqp hs1 hm3 hr3 hv'3 hy3 hym; omega
      · clear * - h2L hrm_ge hrm2 hLsum hcardL hpqs hq4 hqp hs1 hm3 hr3 hv'3 hm4; omega
  have h3 : sb + klo * m + 1 ≤ sc + maxSum L (p - 3 - klo) + v' - 1 := by
    by_cases hk0 : klo = 0
    · rw [hk0, zero_mul, add_zero, Nat.sub_zero]
      have hhalf : L.length ≤ 2 * (p - 3) := by clear * - hcardL hq4 hqp hr3; omega
      have hmx2 : L.sum ≤ 2 * maxSum L (p - 3) := by
        have hc1 := minSum_add_maxSum_compl L (k := L.length - (p - 3)) (by clear * -; omega)
        rw [show L.length - (L.length - (p - 3)) = p - 3 by clear * - hk0; dsimp only [klo] at hk0; omega] at hc1
        have hmn_mono : minSum L (L.length - (p - 3)) ≤ minSum L (p - 3) := by
          simp only [minSum]
          have hpre : L.take (L.length - (p - 3)) <+: L.take (p - 3) := by
            conv_lhs => rw [show L.length - (p - 3) = min (L.length - (p - 3)) (p - 3) by clear * - hhalf; omega, ← List.take_take]
            exact List.take_prefix _ _
          rcases hpre with ⟨rest, hrest⟩
          rw [← hrest, List.sum_append]; omega
        have hmn_le := minSum_le_maxSum hsL (k := p - 3) (by clear * - hk0; dsimp only [klo] at hk0; omega)
        clear * - hc1 hmn_mono hmn_le; omega
      have h3m : 3 * m ≤ d := by nlinarith only [hr3, hrm]
      rcases hmd with ⟨rfl, rfl, _, _, _, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, _, _, _⟩
      · clear * - hv'3; omega
      · clear * - hmx2 h3m hLsum hm3 hv'3 hy3 hym; omega
      · clear * - hmx2 h3m hLsum hm4 hv'3; omega
    · have hfull : p - 3 - klo = L.length := by clear * - hk0; dsimp only [klo] at hk0 ⊢; omega
      rw [hfull, show maxSum L L.length = L.sum by simp [maxSum]]
      have hmul : (r - 2 - klo) * m + klo * m = (r - 2) * m := by
        rw [← Nat.add_mul]; congr 1; clear * - hk0 hcardL hq4 hqp hr3; dsimp only [klo] at hk0; omega
      have h1m : m ≤ (r - 2 - klo) * m := by
        have : 1 ≤ r - 2 - klo := by clear * - hk0 hcardL hq4 hqp hr3; dsimp only [klo] at hk0; omega
        nlinarith only [this, hm3]
      rcases hmd with ⟨rfl, rfl, hmy, rfl, _, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, _, _, _⟩
      · clear * - hmul h1m hrm2 hLsum hm3 hv'3 hmy; omega
      · clear * - hmul h1m hrm2 hLsum hm3 hv'3 hy3 hym; omega
      · clear * - hmul h1m hrm2 hLsum hm4 hv'3; omega
  exact max_le (le_min hDlo_le (max_le h2 (max_le (by clear * - h3; omega) (by clear * - hv'3; omega)))) (le_min h1 h3)

/-- Upper endpoint bound `hok_l_hi` for `h2_a2_mdiv_run_at_p`. -/
private lemma h2_a2_mdiv_run_l_hi {d p q s m r v' y0 ex sb sc t : ℕ} {L : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (_hr3 : 3 ≤ r) (hrm2 : (r - 2) * m + 2 * m = d)
    (hv'3 : 3 ≤ v') (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v')
    (hcardL : (r - 2) + L.length = q + p - 6) (hLsum : L.sum + y0 + v' = d)
    (hDlo_le : max (p - 1) (max (sb + 1) (sc + 1)) ≤ p - 1 + (s - t))
    (hmd :
      (sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d))
    (hy_pm : y0 + 3 ≤ (p - 1) * m) :
    max (max (p - 1) (max (sb + 1) (sc + 1))) (sc + minSum L (p - 3 - min (r - 2) (p - 3)) + 1) ≤
      min (p - 1 + (s - t)) (sb + min (r - 2) (p - 3) * m + m - 1) := by
  set khi := min (r - 2) (p - 3)
  have h1 : sc + minSum L (p - 3 - khi) + 1 ≤ p - 1 + (s - t) := by
    by_cases hkr : khi = p - 3
    · rw [hkr, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, add_zero]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDlo_le
    · have hk_eq : khi = r - 2 := by clear * - hkr; dsimp only [khi] at hkr ⊢; omega
      have hcmpl := minSum_add_maxSum_compl L (k := p - 3 - khi) (by clear * - hk_eq hcardL hq4 hqp; omega)
      have h2c1 : 2 * (q - 3) ≤ maxSum L (L.length - (p - 3 - khi)) := by
        have hlen_eq : L.length - (p - 3 - khi) = q - 3 := by clear * - hk_eq hcardL hq4 hqp _hr3; omega
        rw [hlen_eq]; exact maxSum_ge_two_mul (fun z hz => (hLb z hz).1) (by clear * - hlen_eq hq4; omega)
      rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, _, _⟩
      · clear * - hcmpl h2c1 hLsum hpqs hq4 hqp hs1 hm3 hv'3 hmy; omega
      · clear * - hcmpl h2c1 hLsum hpqs hq4 hqp hs1 hm3 hv'3 hy3 hym; omega
      · clear * - hcmpl h2c1 hLsum hpqs hq4 hqp hs1 hm4 hv'3; omega
  have h2 : p - 1 ≤ sb + khi * m + m - 1 := by
    by_cases hkr : khi = p - 3
    · rw [hkr]; have : 3 * (p - 3) ≤ (p - 3) * m := by nlinarith only [hm3]
      clear * - this hm3 hq4 hqp; omega
    · have hk_eq : khi = r - 2 := by clear * - hkr; dsimp only [khi] at hkr ⊢; omega
      rw [hk_eq]
      have h2L : L.length * 2 ≤ L.sum := list_length_mul_le_sum (fun z hz => (hLb z hz).1)
      have h1m : (r - 2) * 3 ≤ (r - 2) * m := Nat.mul_le_mul_left (r - 2) hm3
      rcases hmd with ⟨rfl, rfl, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, rfl, _, _, _⟩ <;>
        (clear * - h2L h1m hrm2 hLsum hcardL hpqs hq4 hqp hs1 hm3 _hr3 hv'3; omega)
  have h3 : sc + minSum L (p - 3 - khi) + 1 ≤ sb + khi * m + m - 1 := by
    by_cases hkr : khi = p - 3
    · rw [hkr, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, add_zero]
      have hmul : (p - 3) * m + m = (p - 2) * m := by
        calc (p - 3) * m + m = ((p - 3) + 1) * m := by ring
          _ = (p - 2) * m := by congr 1; clear * - hq4 hqp; omega
      have hmul2 : (p - 2) * m + m = (p - 1) * m := by
        calc (p - 2) * m + m = ((p - 2) + 1) * m := by ring
          _ = (p - 1) * m := by congr 1; clear * - hq4 hqp; omega
      rcases hmd with ⟨rfl, rfl, hmy, rfl, _, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, _, _, _⟩
      · clear * - hmul hmul2 hy_pm hm3 hmy; omega
      · clear * - hmul hmul2 hy_pm hm3 hy3 hym; omega
      · clear * - hmul hmul2 hy_pm hm4; omega
    · have hk_eq : khi = r - 2 := by clear * - hkr; dsimp only [khi] at hkr ⊢; omega
      rw [hk_eq]
      have hcmpl := minSum_add_maxSum_compl L (k := p - 3 - (r - 2)) (by clear * - hk_eq hcardL hq4 hqp; omega)
      have h2c1 : 2 * (q - 3) ≤ maxSum L (L.length - (p - 3 - (r - 2))) := by
        have hlen_eq : L.length - (p - 3 - (r - 2)) = q - 3 := by clear * - hk_eq hcardL hq4 hqp _hr3; omega
        rw [hlen_eq]; exact maxSum_ge_two_mul (fun z hz => (hLb z hz).1) (by clear * - hlen_eq hq4; omega)
      rcases hmd with ⟨rfl, rfl, hmy, rfl, _, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, _, _, _⟩
      · clear * - hcmpl h2c1 hrm2 hLsum hq4 hm3 hv'3 hmy; omega
      · clear * - hcmpl h2c1 hrm2 hLsum hq4 hm3 hv'3 hy3 hym; omega
      · clear * - hcmpl h2c1 hrm2 hLsum hq4 hm4 hv'3; omega
  exact max_le (le_min hDlo_le (max_le h2 (max_le (by clear * - hm3; omega) (by clear * - h3; omega)))) (le_min h1 h3)

/-- Checks `h2_a2_mdiv_op_find` bounds at `f2 = p` for any valid `A2-1` operator. -/
private lemma h2_a2_mdiv_run_at_p {d p q s m r M : ℕ} {c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hm_s : m - 2 ≤ s)
    (hrm2 : (r - 2) * m + 2 * m = d) (hcard : r + c.card = p + q - 2)
    (hM2 : 2 ≤ M) (hMm : M ∣ m)
    (v' y0 ex sb sc t : ℕ) (L : List ℕ)
    (hv'3 : 3 ≤ v') (hsL : L.Pairwise (· ≤ ·))
    (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v') (hLM : ∀ z ∈ L, M ∣ z)
    (hcL : c = v' ::ₘ y0 ::ₘ (L : Multiset ℕ))
    (hts : t ≤ s) (hex1 : 1 ≤ ex) (hexm : ex % M = 1)
    (hmd :
      (sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d))
    (hy_pm : y0 + 3 ≤ (p - 1) * m) (hy_dq : y0 ≤ d - q) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (∃ k, max 0 (p - 3 - L.length) ≤ k ∧ k < min (r - 2) (p - 3) ∧
      min (p - 1 + (s - t)) (sc + maxSum L (p - 3 - (k + 1)) + v' - 1) <
        max (max (p - 1) (max (sb + 1) (sc + 1))) (sb + (k + 1) * m + 1) ∧
      min (p - 1 + (s - t)) (sb + k * m + m - 1) <
        max (max (p - 1) (max (sb + 1) (sc + 1))) (sc + minSum L (p - 3 - k) + 1)) := by
  have hcardL : (r - 2) + L.length = q + p - 6 := by
    have := congrArg Multiset.card hcL; simp only [Multiset.card_cons, Multiset.coe_card] at this
    clear * - this hcard hr3 hq4 hqp; omega
  have hLsum : L.sum + y0 + v' = d := by
    rcases hmd with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, hy2, _, _, _, _, h⟩
    · exact h
    · exact h
    · rw [hy2]; exact h
  have hDlo_le : max (p - 1) (max (sb + 1) (sc + 1)) ≤ p - 1 + (s - t) := by
    have h3m : 3 * m ≤ d := by nlinarith only [hr3, hrm]
    rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, _, _⟩
    · clear * - hy_dq hpqs hm_s hm3 hmy hq4 hqp hs1; omega
    · clear * - h3m hpqs hm_s hm3 hy3 hym hq4 hqp hs1; omega
    · clear * - h3m hpqs hm_s hm4 hq4 hqp hs1; omega
  have hok_u_lo := h2_a2_mdiv_run_u_lo hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hv'3 hsL hLb hcardL hLsum hDlo_le hmd
  have hok_l_hi := h2_a2_mdiv_run_l_hi hq4 hqp hs1 hpqs hm3 hr3 hrm2 hv'3 hLb hcardL hLsum hDlo_le hmd hy_pm
  rcases h2_a2_mdiv_op_find hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) hM2 hm3 hr3 hv'3 hMm hsL hLb hLM hts hex1 hexm hmd
      hcardL hDlo_le hok_u_lo hok_l_hi with hsol | hcg
  · left
    rcases hsol with ⟨X, Y, Z, hX, hY, hZ, hXYZ, htr⟩
    exact ⟨X, Y, Z, by rw [hX, Multiset.cons_swap], hY, by rw [hZ, ← hcL], hXYZ, htr⟩
  · exact Or.inr hcg

/-- Unclips an `A2-1` crossing gap at `f2 = p`, proving `v' - 2 ≤ L[0]` and strict `hfu`/`hfl`. -/
private lemma h2_a2_mdiv_cg_extract {d p q s m r : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (_hm_s : m - 2 ≤ s)
    (v' y0 ex sb sc t : ℕ) (L : List ℕ) (k : ℕ)
    (hv'3 : 3 ≤ v') (hmv7 : 7 ≤ m + v') (hsL : L.Pairwise (· ≤ ·)) (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v')
    (hmd :
      (sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
      (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d))
    (hcardL : (r - 2) + L.length = p + q - 6)
    (hy_dq : y0 ≤ d - q)
    (hkl : max 0 (p - 3 - L.length) ≤ k) (hklt : k < min (r - 2) (p - 3))
    (hfu : min (p - 1 + (s - t)) (sc + maxSum L (p - 3 - (k + 1)) + v' - 1) <
      max (max (p - 1) (max (sb + 1) (sc + 1))) (sb + (k + 1) * m + 1))
    (hfl : min (p - 1 + (s - t)) (sb + k * m + m - 1) <
      max (max (p - 1) (max (sb + 1) (sc + 1))) (sc + minSum L (p - 3 - k) + 1)) :
    sc + maxSum L (p - 3 - (k + 1)) + v' - 1 < sb + (k + 1) * m + 1 ∧
    sb + k * m + m - 1 < sc + minSum L (p - 3 - k) + 1 ∧
    v' - 2 ≤ L[0]'(by clear * - hkl hklt; omega) := by
  have hDlo_le : max (p - 1) (max (sb + 1) (sc + 1)) ≤ p - 1 + (s - t) := by
    have h3m : 3 * m ≤ d := by nlinarith only [hr3, hrm]
    rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, _, _⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, _, _⟩
    · clear * - hy_dq hpqs hm3 hmy hq4 hqp hs1; omega
    · clear * - h3m hpqs hm3 hy3 hym hq4 hqp hs1; omega
    · clear * - h3m hpqs hm4 hq4 hqp hs1; omega
  set kc := p - 3 - k
  have hkc1 : 1 ≤ kc := by clear * - hklt; dsimp only [kc]; omega
  have hkc_le : kc ≤ L.length := by clear * - hkl; dsimp only [kc]; omega
  have hk_le : k + 1 ≤ r - 2 := by clear * - hklt; omega
  have h1m : (k + 1) * m = k * m + m := by ring
  have hkc_pred : p - 3 - (k + 1) = kc - 1 := by clear * - hklt; dsimp only [kc]; omega
  rw [hkc_pred] at hfu
  have h1 : p - 1 ≤ sb + (k + 1) * m + 1 ∧ p - 1 ≤ sc + minSum L kc + 1 := by
    have h2kc : 2 * kc ≤ minSum L kc := minSum_ge_two_mul (fun z hz => (hLb z hz).1) hkc_le
    constructor
    · by_contra hlt
      have h3k : 3 * (k + 1) ≤ (k + 1) * m := by nlinarith only [hm3]
      have h2mxc : 2 * (kc - 1) ≤ maxSum L (kc - 1) := maxSum_ge_two_mul (fun z hz => (hLb z hz).1) (by clear * - hkc_le; omega)
      clear * - hlt h3k h2mxc hfu hDlo_le hv'3 hm3 hklt hq4 hqp; dsimp only [kc] at hlt h2mxc hfu; omega
    · by_contra hlt
      have h3k : 3 * k ≤ k * m := by nlinarith only [hm3]
      clear * - hlt h3k h2kc hfl hDlo_le h1m hm3 hklt hq4 hqp; dsimp only [kc] at hlt h2kc hfl; omega
  have hDhi_not_clip : sb + (k + 1) * m + 1 ≤ p - 1 + (s - t) ∧ sc + minSum L kc + 1 ≤ p - 1 + (s - t) := by
    have h2b1 : 3 * (r - 2 - (k + 1)) ≤ (r - 2 - (k + 1)) * m := by nlinarith only [hm3]
    have h2c1 : 2 * (L.length - kc) ≤ maxSum L (L.length - kc) := maxSum_ge_two_mul (fun z hz => (hLb z hz).1) (by clear * - hkc_le; omega)
    have hcmpl := minSum_add_maxSum_compl L hkc_le
    have hmul_b : (r - 2 - (k + 1)) * m + (k + 1) * m = (r - 2) * m := by rw [← Nat.add_mul]; congr 1; clear * - hk_le; omega
    have h1q : (r - 2 - (k + 1)) + (L.length - kc) = q - 4 := by clear * - hcardL hkc_le hk_le hklt hq4 hqp hr3; dsimp only [kc]; omega
    constructor
    · by_contra hgt
      have hsum_le : ((r - 2 - (k + 1)) * m + m) + (maxSum L (L.length - kc) + v') ≤ 2 * q - 2 := by
        by_cases hc : p - 1 + (s - t) < sc + minSum L kc + 1
        · rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, hrm2, hLs⟩
          · clear * - hgt hc hcmpl hmul_b hrm2 hLs hpqs hm3 hmy hq4 hqp hs1; omega
          · clear * - hgt hc hcmpl hmul_b hrm2 hLs hpqs hm3 hy3 hym hq4 hqp hs1; omega
          · clear * - hgt hc hcmpl hmul_b hrm2 hLs hpqs hm4 hq4 hqp hs1; omega
        · have hfl' : sb + k * m + m - 1 < sc + minSum L kc + 1 := by
            clear * - hc hfl h1 hDlo_le hm3; omega
          rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, hrm2, hLs⟩
          · clear * - hfl' hgt hcmpl hmul_b hrm2 hLs hpqs h1m hm3 hmy hq4 hqp hs1; omega
          · clear * - hfl' hgt hcmpl hmul_b hrm2 hLs hpqs h1m hm3 hy3 hym hq4 hqp hs1; omega
          · clear * - hfl' hgt hcmpl hmul_b hrm2 hLs hpqs h1m hm4 hq4 hqp hs1; omega
      clear * - hsum_le h2b1 h2c1 h1q hmv7 hq4; omega
    · by_contra hgt
      have hsum_le : ((r - 2 - (k + 1)) * m + m) + (maxSum L (L.length - kc) + v') ≤ 2 * q - 2 := by
        by_cases hb : p - 1 + (s - t) < sb + (k + 1) * m + 1
        · rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, hrm2, hLs⟩
          · clear * - hgt hb hcmpl hmul_b hrm2 hLs hpqs hm3 hmy hq4 hqp hs1; omega
          · clear * - hgt hb hcmpl hmul_b hrm2 hLs hpqs hm3 hy3 hym hq4 hqp hs1; omega
          · clear * - hgt hb hcmpl hmul_b hrm2 hLs hpqs hm4 hq4 hqp hs1; omega
        · have hfu' : sc + maxSum L (kc - 1) + v' - 1 < sb + (k + 1) * m + 1 := by
            clear * - hb hfu h1 hDlo_le hv'3 hm3; omega
          have hgc := h2_minSum_le_maxSum_pred_add_head hsL hkc1 hkc_le
          have hhd : L[0]'(by clear * - hkc1 hkc_le; omega) ≤ v' := (hLb _ (List.getElem_mem _)).2
          rcases hmd with ⟨rfl, rfl, hmy, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, hy3, hym, rfl, rfl, hrm2, hLs⟩ | ⟨rfl, rfl, rfl, hm4, rfl, rfl, hrm2, hLs⟩
          · clear * - hfu' hgt hgc hhd hcmpl hmul_b hrm2 hLs hpqs h1m hm3 hmy hv'3 hq4 hqp hs1; omega
          · clear * - hfu' hgt hgc hhd hcmpl hmul_b hrm2 hLs hpqs h1m hm3 hy3 hym hv'3 hq4 hqp hs1; omega
          · clear * - hfu' hgt hgc hhd hcmpl hmul_b hrm2 hLs hpqs h1m hm4 hv'3 hq4 hqp hs1; omega
      clear * - hsum_le h2b1 h2c1 h1q hmv7 hq4; omega
  have hfu' : sc + maxSum L (kc - 1) + v' - 1 < sb + (k + 1) * m + 1 := by
    clear * - hfu h1 hDhi_not_clip hv'3 hm3; omega
  have hfl' : sb + k * m + m - 1 < sc + minSum L kc + 1 := by
    clear * - hfl h1 hDhi_not_clip hm3; omega
  have hgc := h2_minSum_le_maxSum_pred_add_head hsL hkc1 hkc_le
  rw [hkc_pred]
  exact ⟨hfu', hfl', by clear * - hfu' hfl' hgc h1m; omega⟩

/-- Shape 1 (`v = c0 + 4, v2 = c0 + 2`) closure for `h2_a2_mdiv`. -/
private lemma h2_a2_mdiv_shape1 {d p q s m r v v2 c0 sb1 sc1 t1 ex1 k1 sb2 sc2 t2 ex2 k2 kc1 kq kcq : ℕ}
    {c : Multiset ℕ} {Lc0 L1 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hm4 : 4 ≤ m) (_hr3 : 3 ≤ r) (_hm_s : m - 2 ≤ s)
    (hm_even : 2 ∣ m) (hc0_even : 2 ∣ c0) (_hc0_ge2 : 2 ≤ c0) (hv3 : 3 ≤ v) (_hv2_3 : 3 ≤ v2)
    (_hsc0 : Lc0.Pairwise (· ≤ ·)) (_hL1_s : L1.Pairwise (· ≤ ·))
    (hL2_s : L2.Pairwise (· ≤ ·)) (_hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2)
    (hL1_le_v2 : ∀ z ∈ L1, z ≤ v2)
    (hL1_eq : (Lc0 : Multiset ℕ) = c0 ::ₘ (L1 : Multiset ℕ))
    (hL2_eq : (Lc0 : Multiset ℕ) = v2 ::ₘ (L2 : Multiset ℕ))
    (_hL1_ne : L1 ≠ []) (hL2_ne : L2 ≠ [])
    (hL1_sum : L1.sum + c0 + v = d) (hL2_sum : L2.sum + v + v2 = d)
    (hcard1 : (r - 2) + L1.length = p + q - 6) (hcard2 : (r - 2) + L2.length = p + q - 6)
    (hL1_ge_all : ∀ z ∈ L1, v - 2 ≤ z)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hmd2 :
      (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d))
    (_hk1_lo : max 0 (p - 3 - L1.length) ≤ k1) (hk1_lt : k1 < min (r - 2) (p - 3))
    (hfu1 : sc1 + maxSum L1 (p - 3 - (k1 + 1)) + v - 1 < sb1 + (k1 + 1) * m + 1)
    (hfl1 : sb1 + k1 * m + m - 1 < sc1 + minSum L1 (p - 3 - k1) + 1)
    (hk2_lo : max 0 (p - 3 - L2.length) ≤ k2) (hk2_lt : k2 < min (r - 2) (p - 3))
    (hfu2 : sc2 + maxSum L2 (p - 3 - (k2 + 1)) + v2 - 1 < sb2 + (k2 + 1) * m + 1)
    (hfl2 : sb2 + k2 * m + m - 1 < sc2 + minSum L2 (p - 3 - k2) + 1)
    (hkc1_def : kc1 = p - 3 - k1) (hkc1_1 : 1 ≤ kc1) (hkc1_le : kc1 ≤ L1.length)
    (h1m : (k1 + 1) * m = k1 * m + m)
    (hkq_def : kq = r - 2 - (k1 + 1)) (hkcq_def : kcq = L1.length - kc1 + 1) (hkq_kcq : kq + kcq = q - 3)
    (hv_eq : v = c0 + 4) (hv2_eq : v2 = c0 + 2)
    (hsolve_op1_q : ∀ (k' : ℕ), k' ≤ r - 2 → k' ≤ q - 3 → q - 3 - k' ≤ L1.length →
      max (max (q - 1) (max (sb1 + 1) (sc1 + 1))) (max (sb1 + k' * m + 1) (sc1 + minSum L1 (q - 3 - k') + 1)) ≤
        min (q - 1 + (s - t1)) (min (sb1 + k' * m + m - 1) (sc1 + maxSum L1 (q - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hL1_all : ∀ z ∈ L1, z = c0 + 2 := fun z hz => by
    have h1 := hL1_ge_all z hz
    have h2 := hL1_le_v2 z hz
    omega
  have hL1_rep : L1 = List.replicate L1.length (c0 + 2) := List.eq_replicate_iff.mpr ⟨rfl, hL1_all⟩
  have hmn1 : ∀ j, j ≤ L1.length → minSum L1 j = j * (c0 + 2) := fun j hj => by
    rw [hL1_rep]; simp [minSum, List.take_replicate, min_eq_left hj, List.sum_replicate, smul_eq_mul]
  have hmx1 : ∀ j, j ≤ L1.length → maxSum L1 j = j * (c0 + 2) := fun j hj => by
    rw [hL1_rep]; simp [maxSum, List.drop_replicate, show L1.length - (L1.length - j) = j by omega, List.sum_replicate, smul_eq_mul]
  have hL1_s_eq : L1.sum = L1.length * (c0 + 2) := by conv_lhs => rw [hL1_rep]; simp [List.sum_replicate, smul_eq_mul]
  have hkc1_mul : (kc1 - 1) * (c0 + 2) + (c0 + 2) = kc1 * (c0 + 2) := by
    calc (kc1 - 1) * (c0 + 2) + (c0 + 2) = ((kc1 - 1) + 1) * (c0 + 2) := by ring
      _ = kc1 * (c0 + 2) := by congr 1; clear * - hkc1_1; omega
  have heq1 : sb1 + (k1 + 1) * m = sc1 + kc1 * (c0 + 2) + 1 := by
    rw [← hkc1_def, hmn1 kc1 hkc1_le] at hfl1
    rw [show p - 3 - (k1 + 1) = kc1 - 1 by clear * - hkc1_def hk1_lt; omega, hmx1 (kc1 - 1) (by clear * - hkc1_le; omega)] at hfu1
    clear * - hfl1 hfu1 hkc1_mul h1m hv_eq hm3; omega
  have hmul_b : (k1 + 1) * m + (kq + 1) * m = (r - 2) * m + m := by
    calc (k1 + 1) * m + (kq + 1) * m = ((k1 + 1) + (kq + 1)) * m := by ring
      _ = ((r - 2) + 1) * m := by congr 1; clear * - hkq_def hk1_lt; omega
      _ = (r - 2) * m + m := by ring
  have hmul_c : kc1 * (c0 + 2) + kcq * (c0 + 2) = L1.length * (c0 + 2) + (c0 + 2) := by
    calc kc1 * (c0 + 2) + kcq * (c0 + 2) = (kc1 + kcq) * (c0 + 2) := by ring
      _ = (L1.length + 1) * (c0 + 2) := by congr 1; clear * - hkcq_def hkc1_le; omega
      _ = L1.length * (c0 + 2) + (c0 + 2) := by ring
  have hmul_kq : (kq + 1) * m = kq * m + m := by ring
  have hkcq1 : 1 ≤ kcq := by clear * - hkcq_def hkc1_le; omega
  have hmul_kcq : kcq * (c0 + 2) = (kcq - 1) * (c0 + 2) + (c0 + 2) := by
    calc kcq * (c0 + 2) = ((kcq - 1) + 1) * (c0 + 2) := by congr 1; clear * - hkcq1; omega
      _ = (kcq - 1) * (c0 + 2) + (c0 + 2) := by ring
  rcases hmd1 with ⟨hsb1, hsc1, hmc0, hex1, ht1, hrm2, _⟩ | ⟨hsb1, hsc1, hc0_3, hc0_m, hex1, ht1, hrm2, _⟩ | ⟨hsb1, hsc1, hc0_2, _, hex1, ht1, hrm2, _⟩
  · -- m ≤ c0: (kq + 1, kcq - 1) overlaps at f2 = q in Operator 1!
    have heq_q : (kq + 1) * m = kcq * (c0 + 2) := by
      clear * - heq1 hmul_b hmul_c hL1_s_eq hL1_sum hrm2 hsb1 hsc1 hex1 hv_eq hmc0 hm4; omega
    have hq_lo_b : (kq + 1) * m + 1 ≤ q - 1 + (s - t1) := by
      have hp_le : p - 1 ≤ (k1 + 1) * m := by
        have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
        have h4c : 4 * kc1 ≤ kc1 * (c0 + 2) := by nlinarith only [hm4, hmc0]
        clear * - h4k h4c heq1 hsb1 hsc1 hex1 hmc0 hkc1_def hk1_lt hq4 hqp; omega
      clear * - hp_le hmul_b hrm2 hpqs ht1 hm4 hq4 hqp hs1; omega
    have hq_lo_c : sc1 + (kcq - 1) * (c0 + 2) + 1 ≤ q - 1 + (s - t1) := by
      clear * - hq_lo_b heq_q hmul_kcq hsc1 hex1 hmc0 hm4; omega
    have hq_hi : q - 1 ≤ (kq + 1) * m + m - 1 ∧ q - 1 ≤ sc1 + (kcq - 1) * (c0 + 2) + v - 1 := by
      have h4k : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
      have h6c : 6 * kcq ≤ kcq * (c0 + 2) := by nlinarith only [hm4, hmc0]
      clear * - h4k h6c heq_q hmul_kcq hsc1 hex1 hmc0 hkq_kcq hv_eq hm4 hq4; omega
    have hq_sc : sc1 + 1 ≤ q - 1 + (s - t1) := by clear * - hq_lo_c; omega
    exact hsolve_op1_q (kq + 1) (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq hkcq1; omega)
      (by clear * - hkq_kcq hkcq_def hkc1_1 hkc1_le; omega) (by
      rw [show q - 3 - (kq + 1) = kcq - 1 by clear * - hkq_kcq hkcq1; omega,
          hmn1 (kcq - 1) (by clear * - hkcq_def hkc1_1 hkc1_le; omega),
          hmx1 (kcq - 1) (by clear * - hkcq_def hkc1_1 hkc1_le; omega)]
      clear * - hq_lo_b hq_lo_c hq_hi hq_sc heq_q hmul_kcq hsb1 hsc1 hex1 ht1 hmc0 hv_eq hm4 hq4 hs1; omega)
  · -- 4 ≤ c0 ≤ m: (kq, kcq) overlaps at f2 = q in Operator 1!
    have heq_q : (kq + 1) * m = kcq * (c0 + 2) + 2 := by
      clear * - heq1 hmul_b hmul_c hL1_s_eq hL1_sum hrm2 hsb1 hsc1 hex1 hv_eq hc0_3 hc0_m hm4; omega
    have h4c0 : 4 ≤ c0 := by rcases hc0_even with ⟨a, ha⟩; clear * - ha hc0_3; omega
    have hq_lo_b : sb1 + kq * m + 1 ≤ q - 1 + (s - t1) := by
      have hp_le : p ≤ m + (k1 + 1) * m := by
        have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
        have h6c : 6 * kc1 ≤ kc1 * (c0 + 2) := by nlinarith only [h4c0]
        clear * - h4k h6c heq1 hsb1 hsc1 hex1 hc0_m h4c0 hkc1_def hk1_lt hq4 hqp; omega
      clear * - hp_le hmul_b hmul_kq hrm2 hpqs hsb1 hex1 ht1 hc0_m h4c0 hm4 hq4 hqp hs1; omega
    have hq_lo_c : kcq * (c0 + 2) + 1 ≤ q - 1 + (s - t1) := by
      have hp_le : p ≤ (k1 + 1) * m + 3 := by
        have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
        have h6c : 6 * kc1 ≤ kc1 * (c0 + 2) := by nlinarith only [h4c0]
        have hm1 : m ≤ (k1 + 1) * m := by nlinarith only [hm4]
        clear * - h4k h6c hm1 heq1 hsb1 hsc1 hex1 hc0_m h4c0 hkc1_def hk1_lt hq4 hqp; omega
      clear * - hp_le heq_q hmul_b hrm2 hpqs ht1 hc0_m h4c0 hm4 hq4 hqp hs1; omega
    have hq_hi : q - 1 ≤ sb1 + kq * m + m - 1 ∧ q - 1 ≤ kcq * (c0 + 2) + v - 1 := by
      have h4k : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
      have h6c : 6 * kcq ≤ kcq * (c0 + 2) := by nlinarith only [h4c0]
      clear * - h4k h6c heq_q hmul_kq hsb1 hex1 hc0_m h4c0 hkq_kcq hv_eq hm4 hq4; omega
    exact hsolve_op1_q kq (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq; omega)
      (by clear * - hkq_kcq hkcq_def hkc1_1 hkc1_le; omega) (by
      rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega,
          hmn1 kcq (by clear * - hkcq_def hkc1_1 hkc1_le; omega),
          hmx1 kcq (by clear * - hkcq_def hkc1_1 hkc1_le; omega)]
      clear * - hq_lo_b hq_lo_c hq_hi heq_q hmul_kq hsb1 hsc1 hex1 ht1 hc0_m h4c0 hv_eq hm4 hq4 hs1; omega)
  · -- c0 = 2, v = 6, v2 = 4, L1 = [4^n]: if m ≥ 6, (kq, kcq) overlaps at q in opWW(2, m); if m = 4, mod 4 contradiction in Op2!
    have hc4 : c0 + 2 = 4 := by clear * - hc0_2; omega
    rw [hc4] at heq1 hmul_c hL1_s_eq hmn1 hmx1
    by_cases hm6 : 6 ≤ m
    · have heq_q : (kq + 1) * m = kcq * 4 := by
        clear * - heq1 hmul_b hmul_c hL1_s_eq hL1_sum hrm2 hsb1 hsc1 hex1 hc0_2 hv_eq hm6; omega
      have hq_lo_b : sb1 + kq * m + 1 ≤ q - 1 + (s - t1) := by
        have hp_le : p ≤ m + (k1 + 1) * m + 1 := by
          have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm6]
          have hm1 : m ≤ (k1 + 1) * m := by nlinarith only [hm6]
          clear * - h6k hm1 heq1 hsb1 hsc1 hex1 hc0_2 hkc1_def hk1_lt hq4 hqp hm6; omega
        clear * - hp_le hmul_b hmul_kq hrm2 hpqs hsb1 hex1 ht1 hc0_2 hm6 hq4 hqp hs1; omega
      have hq_lo_c : kcq * 4 + 1 ≤ q - 1 + (s - t1) := by
        have hp_le : p + 2 ≤ m + (k1 + 1) * m := by
          have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm6]
          clear * - h6k heq1 hsb1 hsc1 hex1 hc0_2 hkc1_def hk1_lt hq4 hqp hm6; omega
        clear * - hp_le heq_q hmul_b hrm2 hpqs ht1 hc0_2 hm6 hq4 hqp hs1; omega
      have hq_hi : q - 1 ≤ sb1 + kq * m + m - 1 ∧ q - 1 ≤ kcq * 4 + 5 := by
        have h6k : 6 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm6]
        clear * - h6k heq_q hmul_kq hsb1 hex1 hkq_kcq hm6 hq4; omega
      exact hsolve_op1_q kq (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq; omega)
        (by clear * - hkq_kcq hkcq_def hkc1_1 hkc1_le; omega) (by
        rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega,
            hmn1 kcq (by clear * - hkcq_def hkc1_1 hkc1_le; omega),
            hmx1 kcq (by clear * - hkcq_def hkc1_1 hkc1_le; omega)]
        clear * - hq_lo_b hq_lo_c hq_hi heq_q hmul_kq hsb1 hsc1 hex1 ht1 hc0_2 hv_eq hm6 hq4 hs1; omega)
    · exfalso
      have hm_eq4 : m = 4 := by rcases hm_even with ⟨qm, hqm⟩; clear * - hqm hm4 hm6; omega
      have hL2_form : L2 = 2 :: List.replicate (L2.length - 1) 4 := by
        have h1 : (L2 : Multiset ℕ) = 2 ::ₘ Multiset.replicate (L2.length - 1) 4 := by
          have htot : (v2 ::ₘ (L2 : Multiset ℕ)) = c0 ::ₘ (L1 : Multiset ℕ) := by rw [← hL2_eq, ← hL1_eq]
          rw [hv2_eq, hc0_2, hL1_rep, hc4] at htot
          have hlen : L1.length = L2.length := by clear * - hcard1 hcard2; omega
          have hL2_pos : 1 ≤ L2.length := List.length_pos_of_ne_nil hL2_ne
          rw [hlen, show L2.length = (L2.length - 1) + 1 by clear * - hL2_pos; omega] at htot
          simp only [Multiset.coe_replicate, Multiset.replicate_succ] at htot
          rw [Multiset.cons_swap 2 4] at htot
          exact (Multiset.cons_inj_right 4).mp htot
        apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hL2_s
        · simp only [List.pairwise_cons]
          exact ⟨fun z hz => by rw [(List.mem_replicate.mp hz).2]; decide, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
        · rw [← Multiset.coe_eq_coe, h1, ← Multiset.coe_replicate]; rfl
      set kc2 := p - 3 - k2
      have hkc2_1 : 1 ≤ kc2 := by clear * - hk2_lt; dsimp only [kc2]; omega
      have hkc2_le : kc2 ≤ L2.length := by clear * - hk2_lo; dsimp only [kc2]; omega
      have hmn2 : minSum L2 kc2 = 2 + (kc2 - 1) * 4 := by
        rw [hL2_form]
        cases hkc2_eq : kc2 with
        | zero => clear * - hkc2_1 hkc2_eq; omega
        | succ j =>
          rw [hkc2_eq] at hkc2_le
          simp [minSum, List.take_replicate, min_eq_left (by clear * - hkc2_le; omega : j ≤ L2.length - 1), List.sum_replicate, smul_eq_mul]
      have hmx2 : maxSum L2 (kc2 - 1) = (kc2 - 1) * 4 := by
        have hdp : L2.drop (L2.length - (kc2 - 1)) = List.replicate (kc2 - 1) 4 := by
          have h1 : L2.length - (kc2 - 1) = (L2.length - kc2) + 1 := by clear * - hkc2_1 hkc2_le; omega
          rw [h1]; conv_lhs => arg 2; rw [hL2_form]
          simp only [List.drop_succ_cons, List.drop_replicate]
          rw [show L2.length - 1 - (L2.length - kc2) = kc2 - 1 by clear * - hkc2_1 hkc2_le; omega]
        simp only [maxSum, hdp, List.sum_replicate, smul_eq_mul]
      rcases hmd2 with ⟨hsb2, hsc2, _, hex2, _, _, _⟩ | ⟨_, _, _, hvm, _, _, _, _⟩
      · rw [show p - 3 - (k2 + 1) = kc2 - 1 by clear * - hk2_lt; dsimp only [kc2]; omega] at hfu2
        rw [hm_eq4] at hfl2 hfu2
        have h1 : (k2 + 1) * 4 = k2 * 4 + 4 := by ring
        dsimp only [kc2] at hmn2 hmx2 hfl2 hfu2
        clear * - hfl2 hfu2 hmn2 hmx2 hsb2 hsc2 hex2 hm_eq4 hv_eq hv2_eq hc0_2 h1; omega
      · clear * - hvm hm_eq4 hv_eq hc0_2; omega

/-- Case 2c (`c0 + 4 ≤ m`) of `h2_a2_mdiv_shape2`. -/
private lemma h2_a2_mdiv_shape2c {d p q s m r v v2 c0 sb1 sc1 t1 ex1 k1 sb2 sc2 t2 ex2 kc1 kq kcq a b : ℕ}
    {c : Multiset ℕ} {L1 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (_hm3 : 3 ≤ m) (hm4 : 4 ≤ m) (_hr3 : 3 ≤ r) (_hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hm_even : 2 ∣ m) (hc0_even : 2 ∣ c0) (hc0_ge2 : 2 ≤ c0) (_hv3 : 3 ≤ v) (_hv2_3 : 3 ≤ v2)
    (hL1_s : L1.Pairwise (· ≤ ·)) (hL1_b : ∀ z ∈ L1, 2 ≤ z ∧ z ≤ v)
    (hL2_s : L2.Pairwise (· ≤ ·)) (hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2)
    (hL1_ne : L1 ≠ []) (_hL2_ne : L2 ≠ [])
    (hL1_sum : L1.sum + c0 + v = d) (hL2_sum : L2.sum + v + v2 = d)
    (_hcard1 : (r - 2) + L1.length = p + q - 6) (_hcard2 : (r - 2) + L2.length = p + q - 6)
    (hL1_ge_all : ∀ z ∈ L1, v - 2 ≤ z)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hmd2 :
      (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d))
    (_hk1_lo : max 0 (p - 3 - L1.length) ≤ k1) (hk1_lt : k1 < min (r - 2) (p - 3))
    (hfu1 : sc1 + maxSum L1 (kc1 - 1) + v - 1 < sb1 + (k1 + 1) * m + 1)
    (hfl1 : sb1 + k1 * m + m - 1 < sc1 + minSum L1 kc1 + 1)
    (hkc1_def : kc1 = p - 3 - k1) (hkc1_1 : 1 ≤ kc1) (hkc1_le : kc1 ≤ L1.length)
    (h1m : (k1 + 1) * m = k1 * m + m)
    (hkq_def : kq = r - 2 - (k1 + 1)) (hkcq_def : kcq = L1.length - kc1 + 1) (hkq_kcq : kq + kcq = q - 3)
    (hv_eq : v = c0 + 2) (hv2_eq : v2 = c0 + 2)
    (ha1 : 1 ≤ a) (hb2' : 2 ≤ b)
    (hL1_rep : L1 = List.replicate (a - 1) c0 ++ List.replicate (b - 1) (c0 + 2))
    (hL1_len_eq : L1.length = (a - 1) + (b - 1)) (hL2_len_eq : L2.length = a + (b - 2))
    (hgc1 : minSum L1 kc1 ≤ maxSum L1 (kc1 - 1) + L1[0]'(List.length_pos_of_ne_nil hL1_ne))
    (hmn1_val : minSum L1 kc1 = kc1 * c0 + 2 * (kc1 - (a - 1)))
    (hmx1_val : maxSum L1 (kc1 - 1) = (kc1 - 1) * c0 + 2 * min (kc1 - 1) (b - 1))
    (hmn2_val : minSum L2 kc1 = kc1 * c0 + 2 * (kc1 - a))
    (hmx2_val : maxSum L2 (kc1 - 1) = (kc1 - 1) * c0 + 2 * min (kc1 - 1) (b - 2))
    (hkc_mul : kc1 * c0 = (kc1 - 1) * c0 + c0)
    (hgap_ge : maxSum L1 (kc1 - 1) + c0 ≤ minSum L1 kc1)
    (_hmn_L2_drop : minSum L2 kc1 = minSum L1 kc1 - 2 ∨ maxSum L2 (kc1 - 1) = maxSum L1 (kc1 - 1))
    (heq_lo : sb1 + (k1 + 1) * m - 1 ≤ sc1 + minSum L1 kc1)
    (heq_hi : sc1 + maxSum L1 (kc1 - 1) + c0 + 1 ≤ sb1 + (k1 + 1) * m)
    (_hL12_sum : L1.sum = L2.sum + 2)
    (hmul_b : (k1 + 1) * m + (kq + 1) * m = (r - 2) * m + m)
    (hmul_kq : (kq + 1) * m = kq * m + m)
    (hcmpl1_mx : minSum L1 kc1 + maxSum L1 (L1.length - kc1) = L1.sum)
    (_hcmpl1_mn : minSum L1 (kc1 - 1) + maxSum L1 (L1.length - (kc1 - 1)) = L1.sum)
    (hcmpl2_mx : minSum L2 kc1 + maxSum L2 (L2.length - kc1) = L2.sum)
    (hm_eq_v : ¬ m = c0 + 2) (hmc0 : ¬ m ≤ c0)
    (hsolve_op1_q : ∀ (k' : ℕ), k' ≤ r - 2 → k' ≤ q - 3 → q - 3 - k' ≤ L1.length →
      max (max (q - 1) (max (sb1 + 1) (sc1 + 1))) (max (sb1 + k' * m + 1) (sc1 + minSum L1 (q - 3 - k') + 1)) ≤
        min (q - 1 + (s - t1)) (min (sb1 + k' * m + m - 1) (sc1 + maxSum L1 (q - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z)
    (hsolve_op2 : ∀ (f1 f2 k' : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ r - 2 → k' ≤ f2 - 3 → f2 - 3 - k' ≤ L2.length →
      max (max (f2 - 1) (max (sb2 + 1) (sc2 + 1))) (max (sb2 + k' * m + 1) (sc2 + minSum L2 (f2 - 3 - k') + 1)) ≤
        min (f2 - 1 + (s - t2)) (min (sb2 + k' * m + m - 1) (sc2 + maxSum L2 (f2 - 3 - k') + v2 - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hm_ge : c0 + 4 ≤ m := by rcases hc0_even with ⟨q0, hq0⟩; rcases hm_even with ⟨qm, hqm⟩; clear * - hq0 hqm hm_eq_v hmc0; omega
  have hkc1_ge_a : a ≤ kc1 := by
    by_contra hlt
    have h1 : minSum L1 kc1 = kc1 * c0 := by clear * - hlt hmn1_val; omega
    by_cases hkc_1 : kc1 = 1
    · rw [hkc_1, one_mul] at h1; rw [hkc_1] at heq_lo
      have hm1 : m ≤ (k1 + 1) * m := by nlinarith only [hm_ge]
      rcases hmd1 with ⟨_, _, hmc, _, _, _, _⟩ | ⟨rfl, rfl, _, _, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, _, rfl, _, _, _⟩
      · clear * - hmc hm_ge; omega
      · clear * - heq_lo h1 hm1 hm_ge; omega
      · clear * - heq_lo h1 hm1 hm_ge; omega
    · have : 1 ≤ min (kc1 - 1) (b - 1) := by clear * - hkc_1 hkc1_1 hb2'; omega
      clear * - this h1 hmx1_val hkc_mul hgap_ge; omega
  have hL12_len : L2.length = L1.length := by clear * - hL1_len_eq hL2_len_eq ha1 hb2'; omega
  have hL1_hd_le : L1[0]'(List.length_pos_of_ne_nil hL1_ne) ≤ c0 + 2 := hv_eq ▸ (hL1_b _ (List.getElem_mem _)).2
  by_cases hc0_2 : c0 = 2
  · -- c0 = 2, m ≥ 6: if a ≥ 2, Op2 at (p, k1); if a = 1, either 4*kc1 = (k1+1)*m + m - 4 (Op2 at (p, k1)) or 4*kcq = (kq+1)*m (Op1 at (q, kq))!
    have h12 : sb1 = m - 3 ∧ sc1 = 0 ∧ t1 = 0 ∧ sb2 = m - 3 ∧ sc2 = 0 ∧ t2 = 1 := by
      rcases hmd1 with ⟨_, _, hmc, _, _, _, _⟩ | ⟨_, _, h3, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, rfl, rfl, _, _⟩
      · clear * - hmc hm_ge; omega
      · clear * - h3 hc0_2; omega
      · rcases hmd2 with ⟨_, _, hmv, _, _, _, _⟩ | ⟨rfl, rfl, _, _, rfl, rfl, _, _⟩
        · clear * - hmv hm_ge hv_eq; omega
        · exact ⟨rfl, rfl, rfl, by clear * - hv_eq hc0_2 hm_ge; omega, rfl, by clear * - hv_eq hc0_2; omega⟩
    by_cases ha2 : 2 ≤ a
    · have hL1_hd_2 : L1[0]'(List.length_pos_of_ne_nil hL1_ne) = 2 :=
        Option.some.inj (by
          rw [← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hL1_ne), hL1_rep]
          cases h : a - 1 with | zero => clear * - h ha2; omega | succ n => simp [List.replicate_succ, hc0_2])
      rw [hL1_hd_2] at hgc1
      have hmn2_drop : minSum L2 kc1 = minSum L1 kc1 - 2 := by clear * - hmn1_val hmn2_val hkc1_ge_a ha2; omega
      have hDhi_b : sb2 + k1 * m + 1 ≤ p - 1 + (s - t2) := by
        have h6b : 6 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm_ge, hc0_2]
        have h2c : 2 * (L1.length - kc1) ≤ maxSum L1 (L1.length - kc1) := maxSum_ge_two_mul (fun z hz => (hL1_b z hz).1) (by clear * - hkc1_le; omega)
        clear * - h6b h2c h12 h1m hmul_b hrm2 hpqs hcmpl1_mx hL1_sum heq_lo hkq_kcq hkcq_def hkc1_le hc0_2 hv_eq hm_ge hq4 hqp hs1; omega
      have hDhi_c : minSum L2 kc1 + 1 ≤ p - 1 + (s - t2) := by
        have h6b : 6 * kq ≤ kq * m := by nlinarith only [hm_ge, hc0_2]
        have h2c : 2 * (L2.length - kc1) ≤ maxSum L2 (L2.length - kc1) := maxSum_ge_two_mul (fun z hz => (hL2_b z hz).1) (by clear * - hL12_len hkc1_le; omega)
        clear * - h6b h2c h12 h1m hmul_b hmul_kq hrm2 hpqs hcmpl2_mx hL2_sum hmn2_drop hgc1 heq_hi hkq_kcq hkcq_def hkc1_le hL12_len hc0_2 hv_eq hv2_eq hm_ge hq4 hqp hs1; omega
      have hDlo_p : p - 1 ≤ sb2 + k1 * m + m - 1 ∧ p - 1 ≤ maxSum L2 kc1 + 3 := by
        have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm_ge, hc0_2]
        have h2c : 2 * kc1 ≤ minSum L2 kc1 := minSum_ge_two_mul (fun z hz => (hL2_b z hz).1) (by clear * - hL12_len hkc1_le; omega)
        have hle := minSum_le_maxSum hL2_s (k := kc1) (by clear * - hL12_len hkc1_le; omega)
        clear * - h6k h2c hle h12 h1m hmn2_drop hgc1 heq_lo heq_hi hkc1_def hk1_lt hm_ge hc0_2 hq4 hqp; omega
      have hmn_le : minSum L2 kc1 ≤ maxSum L2 kc1 := minSum_le_maxSum hL2_s (by clear * - hL12_len hkc1_le; omega)
      exact hsolve_op2 q p k1 hq4 (by clear * - hq4 hqp; omega) (by clear * - hpqs; omega) (Or.inr ⟨rfl, rfl⟩)
        (by clear * - hk1_lt; omega) (by clear * - hk1_lt; omega) (by clear * - hL12_len hkc1_def hkc1_le; omega) (by
        rw [show p - 3 - k1 = kc1 by clear * - hkc1_def; omega]
        clear * - hDhi_b hDhi_c hDlo_p hmn_le hmn2_drop hgc1 h12 h1m heq_lo heq_hi hc0_2 hv2_eq hm_ge hq4 hqp hs1; omega)
    · -- a = 1 ⇒ L1 = [4^{b - 1}], L1.sum = 4 * (b - 1) = d - 6!
      have ha_eq1 : a = 1 := by clear * - ha1 ha2; omega
      have hL1_all4 : L1 = List.replicate L1.length 4 := by
        rw [hL1_rep, ha_eq1]; simp [hc0_2]
      have hkcq_le : kcq ≤ L1.length := by clear * - hkcq_def hkc1_1 hkc1_le; omega
      have hmn_q : minSum L1 kcq = kcq * 4 := by
        rw [hL1_all4]; simp [minSum, List.take_replicate, min_eq_left hkcq_le, List.sum_replicate, smul_eq_mul]
      have hmx_q : maxSum L1 kcq = kcq * 4 := by
        rw [hL1_all4]; simp [maxSum, List.drop_replicate, show L1.length - (L1.length - kcq) = kcq by clear * - hkcq_le; omega, List.sum_replicate, smul_eq_mul]
      have hmn1_4 : minSum L1 kc1 = kc1 * 4 := by
        rw [hL1_all4]; simp [minSum, List.take_replicate, min_eq_left hkc1_le, List.sum_replicate, smul_eq_mul]
      have hmx1_4 : maxSum L1 (kc1 - 1) = (kc1 - 1) * 4 := by
        rw [hL1_all4]; simp [maxSum, List.drop_replicate, show L1.length - (L1.length - (kc1 - 1)) = kc1 - 1 by clear * - hkc1_le; omega, List.sum_replicate, smul_eq_mul]
      have hL1_s4 : L1.sum = L1.length * 4 := by conv_lhs => rw [hL1_all4]; simp [List.sum_replicate, smul_eq_mul]
      have hmul_c4 : kc1 * 4 + kcq * 4 = L1.length * 4 + 4 := by
        calc kc1 * 4 + kcq * 4 = (kc1 + kcq) * 4 := by ring
          _ = (L1.length + 1) * 4 := by congr 1; clear * - hkcq_def hkc1_le; omega
          _ = L1.length * 4 + 4 := by ring
      have h4_step : (kc1 - 1) * 4 + 4 = kc1 * 4 := by
        calc (kc1 - 1) * 4 + 4 = ((kc1 - 1) + 1) * 4 := by ring
          _ = kc1 * 4 := by congr 1; clear * - hkc1_1; omega
      have hkc1_bounds : m + (k1 + 1) * m - 4 ≤ kc1 * 4 ∧ kc1 * 4 ≤ m + (k1 + 1) * m - 2 := by
        clear * - h12 hmn1_4 hmx1_4 h4_step heq_lo heq_hi hc0_2 hm_ge; omega
      by_cases hcaseA : kc1 * 4 = m + (k1 + 1) * m - 4
      · -- Op2 at (p, k1, kc1): minSum L2 kc1 = 4 * kc1 - 2 = m + (k1 + 1)*m - 6!
        have hmn2_eq : minSum L2 kc1 = kc1 * 4 - 2 := by
          clear * - hmn2_val hmn1_val hmn1_4 ha_eq1 hkc1_1 hc0_2; omega
        have hmn2_le_mx : minSum L2 kc1 ≤ maxSum L2 kc1 := minSum_le_maxSum hL2_s (by clear * - hL12_len hkc1_le; omega)
        have hkcq_eq : kcq * 4 = (kq + 1) * m + 2 := by
          clear * - hcaseA hL1_s4 hL1_sum hmul_c4 hmul_b hrm2 hv_eq hc0_2 hm_ge; omega
        have hDhi_b : sb2 + k1 * m + 1 ≤ p - 1 + (s - t2) := by
          have h6k : 6 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm_ge, hc0_2]
          clear * - h6k hkcq_eq h12 h1m hmul_b hrm2 hpqs hkq_kcq hm_ge hc0_2 hq4 hqp hs1; omega
        have hDhi_c : minSum L2 kc1 + 1 ≤ p - 1 + (s - t2) := by
          have h6k : 6 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm_ge, hc0_2]
          clear * - h6k hkcq_eq hcaseA hmn2_eq h12 hmul_b hrm2 hpqs hkq_kcq hm_ge hc0_2 hq4 hqp hs1; omega
        have hDlo_p : p - 1 ≤ sb2 + k1 * m + m - 1 ∧ p - 1 ≤ maxSum L2 kc1 + 3 := by
          have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm_ge, hc0_2]
          clear * - h6k hcaseA hmn2_eq hmn2_le_mx h12 h1m hkc1_def hk1_lt hm_ge hc0_2 hq4 hqp; omega
        exact hsolve_op2 q p k1 hq4 (by clear * - hq4 hqp; omega) (by clear * - hpqs; omega) (Or.inr ⟨rfl, rfl⟩)
          (by clear * - hk1_lt; omega) (by clear * - hk1_lt; omega) (by clear * - hL12_len hkc1_def hkc1_le; omega) (by
          rw [show p - 3 - k1 = kc1 by clear * - hkc1_def; omega]
          clear * - hDhi_b hDhi_c hDlo_p hmn2_eq hmn2_le_mx hcaseA h12 h1m hv2_eq hc0_2 hm_ge hq4 hqp hs1; omega)
      · -- Op1 at (q, kq, kcq): m even ⇒ 4 * kc1 = m + (k1 + 1)*m - 2 ⇒ 4 * kcq = (kq + 1)*m!
        have hkc1_eq : kc1 * 4 = m + (k1 + 1) * m - 2 := by
          rcases hm_even with ⟨qm, hqm⟩
          have hm_mul : (k1 + 1) * m = 2 * ((k1 + 1) * qm) := by rw [hqm]; ring
          clear * - hkc1_bounds hcaseA hqm hm_mul hm_ge hc0_2; omega
        have hkcq_eq : kcq * 4 = (kq + 1) * m := by
          clear * - hkc1_eq hL1_s4 hL1_sum hmul_c4 hmul_b hrm2 hv_eq hc0_2 hm_ge; omega
        have hDhi_b : sb1 + kq * m + 1 ≤ q - 1 + s := by
          have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm_ge, hc0_2]
          clear * - h6k hkc1_eq h12 hmul_b hmul_kq hrm2 hpqs hkc1_def hk1_lt hm_ge hc0_2 hq4 hqp hs1; omega
        have hDhi_c : kcq * 4 + 1 ≤ q - 1 + s := by
          have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm_ge, hc0_2]
          clear * - h6k hkc1_eq hkcq_eq h12 hmul_b hrm2 hpqs hkc1_def hk1_lt hm_ge hc0_2 hq4 hqp hs1; omega
        have hDlo_q : q - 1 ≤ sb1 + kq * m + m - 1 ∧ q - 1 ≤ kcq * 4 + 3 := by
          have h6k : 6 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm_ge, hc0_2]
          clear * - h6k h12 hmul_kq hkcq_eq hkq_kcq hm_ge hc0_2 hq4; omega
        exact hsolve_op1_q kq (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq; omega)
          (by clear * - hkq_kcq hkcq_le; omega) (by
          rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega, hmn_q, hmx_q]
          clear * - hDhi_b hDhi_c hDlo_q hkcq_eq h12 hmul_kq hv_eq hc0_2 hm_ge hq4 hs1; omega)
  · -- 4 ≤ c0, c0 + 4 ≤ m: (kq, kcq) overlaps at f2 = q in Operator 1!
    have h4c0 : 4 ≤ c0 := by rcases hc0_even with ⟨q0, hq0⟩; clear * - hq0 hc0_ge2 hc0_2; omega
    have h1s : sb1 = m - c0 + 1 ∧ sc1 = 0 ∧ t1 = c0 - 3 := by
      rcases hmd1 with ⟨_, _, hmc, _, _, _, _⟩ | ⟨rfl, rfl, _, _, rfl, rfl, _, _⟩ | ⟨_, _, h2, _, _, _, _, _⟩
      · clear * - hmc hm_ge; omega
      · exact ⟨rfl, rfl, rfl⟩
      · clear * - h2 h4c0; omega
    have hkcq_le : kcq ≤ L1.length := by clear * - hkcq_def hkc1_1 hkc1_le; omega
    have hkcq1 : 1 ≤ kcq := by clear * - hkcq_def hkc1_le; omega
    have hmn_q_ge : (kq + 1) * m - 2 ≤ minSum L1 kcq := by
      have hcmpl' : minSum L1 kcq + maxSum L1 (kc1 - 1) = L1.sum := by
        have := minSum_add_maxSum_compl L1 hkcq_le
        rwa [show L1.length - kcq = kc1 - 1 by clear * - hkcq_def hkc1_1 hkc1_le; omega] at this
      clear * - hcmpl' heq_hi h1s hmul_b hrm2 hL1_sum hv_eq hm_ge h4c0; omega
    have hmn_q_le : minSum L1 kcq ≤ (kq + 1) * m := by
      have hgc_q := h2_minSum_le_maxSum_pred_add_head hL1_s hkcq1 hkcq_le
      rw [show L1.length - kc1 = kcq - 1 by clear * - hkcq_def hkc1_1 hkc1_le; omega] at hcmpl1_mx
      clear * - hgc_q hL1_hd_le hcmpl1_mx heq_lo h1s hmul_b hrm2 hL1_sum hv_eq hm_ge h4c0; omega
    have hmn_q_le_mx : minSum L1 kcq ≤ maxSum L1 kcq := minSum_le_maxSum hL1_s hkcq_le
    have hDhi_b : sb1 + kq * m + 1 ≤ q - 1 + (s - t1) := by
      have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
      have h4c : 4 * kc1 ≤ minSum L1 kc1 := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq h4c0; omega
        have h := list_length_mul_le_sum (L := L1.take kc1) (a := 4) (fun z hz => h4 z (List.mem_of_mem_take hz))
        simp only [minSum, List.length_take] at h ⊢; rw [min_eq_left hkc1_le] at h; clear * - h; omega
      have hm1 : m ≤ (k1 + 1) * m := by nlinarith only [hm4]
      clear * - h4k h4c hm1 h1s hgc1 hL1_hd_le heq_hi hmul_b hmul_kq hrm2 hpqs hkc1_def hk1_lt hm_ge h4c0 hq4 hqp hs1; omega
    have hDhi_c : minSum L1 kcq + 1 ≤ q - 1 + (s - t1) := by
      have h8k : 8 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm_ge, h4c0]
      have h4c : 4 * (kc1 - 1) ≤ maxSum L1 (kc1 - 1) := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq h4c0; omega
        have h := list_length_mul_le_sum (L := L1.drop (L1.length - (kc1 - 1))) (a := 4) (fun z hz => h4 z (List.mem_of_mem_drop hz))
        simp only [maxSum, List.length_drop] at h ⊢; rw [show L1.length - (L1.length - (kc1 - 1)) = kc1 - 1 by clear * - hkc1_le; omega] at h; clear * - h; omega
      clear * - h8k h4c h1s hmn_q_le heq_hi hmul_b hrm2 hpqs hkc1_def hk1_lt hm_ge h4c0 hq4 hqp hs1; omega
    have hDlo_q : q - 1 ≤ sb1 + kq * m + m - 1 ∧ q - 1 ≤ maxSum L1 kcq + v - 1 := by
      have h8k : 8 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm_ge, h4c0]
      have h4c : 4 * kcq ≤ minSum L1 kcq := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq h4c0; omega
        have h := list_length_mul_le_sum (L := L1.take kcq) (a := 4) (fun z hz => h4 z (List.mem_of_mem_take hz))
        simp only [minSum, List.length_take] at h ⊢; rw [min_eq_left hkcq_le] at h; clear * - h; omega
      clear * - h8k h4c hmn_q_ge hmn_q_le hmn_q_le_mx h1s hmul_kq hkq_kcq hv_eq hm_ge h4c0 hq4; omega
    exact hsolve_op1_q kq (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq; omega)
      (by clear * - hkq_kcq hkcq_le; omega) (by
      rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega]
      clear * - hDhi_b hDhi_c hDlo_q hmn_q_ge hmn_q_le hmn_q_le_mx h1s hmul_kq hv_eq hm_ge h4c0 hq4 hs1; omega)

/-- Case 2a (`m = c0 + 2`) of `h2_a2_mdiv_shape2`. -/
private lemma h2_a2_mdiv_shape2a {d p q s m r M v v2 c0 sb1 sc1 t1 ex1 k1 kc1 kq kcq a b : ℕ}
    {c : Multiset ℕ} {L1 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hM2 : 2 ≤ M) (hMm : M ∣ m) (hc0_even : 2 ∣ c0) (hv2_3 : 3 ≤ v2)
    (hL1_b : ∀ z ∈ L1, 2 ≤ z ∧ z ≤ v) (hL2_s : L2.Pairwise (· ≤ ·))
    (hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2) (hL2_M : ∀ z ∈ L2, M ∣ z)
    (hc_eq2 : c = v2 ::ₘ v ::ₘ (L2 : Multiset ℕ))
    (hL1_ne : L1 ≠ []) (hL1_sum : L1.sum + c0 + v = d) (hL2_sum : L2.sum + v + v2 = d)
    (hcard2 : (r - 2) + L2.length = p + q - 6)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hk1_lt : k1 < min (r - 2) (p - 3))
    (hkc1_def : kc1 = p - 3 - k1) (hkc1_1 : 1 ≤ kc1) (hkc1_le : kc1 ≤ L1.length)
    (_h1m : (k1 + 1) * m = k1 * m + m)
    (hkq_def : kq = r - 2 - (k1 + 1)) (hkcq_def : kcq = L1.length - kc1 + 1) (hkq_kcq : kq + kcq = q - 3)
    (hv_eq : v = c0 + 2) (hv2_eq : v2 = c0 + 2)
    (ha1 : 1 ≤ a) (hb2' : 2 ≤ b)
    (hL1_rep : L1 = List.replicate (a - 1) c0 ++ List.replicate (b - 1) (c0 + 2))
    (hL1_len_eq : L1.length = (a - 1) + (b - 1)) (hL2_len_eq : L2.length = a + (b - 2))
    (hgc1 : minSum L1 kc1 ≤ maxSum L1 (kc1 - 1) + L1[0]'(List.length_pos_of_ne_nil hL1_ne))
    (hL1_hd_le : L1[0]'(List.length_pos_of_ne_nil hL1_ne) ≤ c0 + 2)
    (hmn1_val : minSum L1 kc1 = kc1 * c0 + 2 * (kc1 - (a - 1)))
    (hmx1_val : maxSum L1 (kc1 - 1) = (kc1 - 1) * c0 + 2 * min (kc1 - 1) (b - 1))
    (hmn2_val : minSum L2 kc1 = kc1 * c0 + 2 * (kc1 - a))
    (hmx2_val : maxSum L2 (kc1 - 1) = (kc1 - 1) * c0 + 2 * min (kc1 - 1) (b - 2))
    (hmn_L2_drop : minSum L2 kc1 = minSum L1 kc1 - 2 ∨ maxSum L2 (kc1 - 1) = maxSum L1 (kc1 - 1))
    (heq_lo : sb1 + (k1 + 1) * m - 1 ≤ sc1 + minSum L1 kc1)
    (heq_hi : sc1 + maxSum L1 (kc1 - 1) + c0 + 1 ≤ sb1 + (k1 + 1) * m)
    (hmul_b : (k1 + 1) * m + (kq + 1) * m = (r - 2) * m + m)
    (hmul_kq : (kq + 1) * m = kq * m + m)
    (hcmpl1_mx : minSum L1 kc1 + maxSum L1 (L1.length - kc1) = L1.sum)
    (hcmpl2_mx : minSum L2 kc1 + maxSum L2 (L2.length - kc1) = L2.sum)
    (hm_eq_v : m = c0 + 2) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hL12_len : L2.length = L1.length := by clear * - hL1_len_eq hL2_len_eq ha1 hb2'; omega
  have hsolve_mm : ∀ (f1 f2 k' : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ r - 2 → k' ≤ f2 - 3 → f2 - 3 - k' ≤ L2.length →
      max (f2 - 1) (max (k' * m + 1) (1 + minSum L2 (f2 - 3 - k') + 1)) ≤
        min (f2 - 1 + (s - (m - 3))) (min (k' * m + m - 1) (1 + maxSum L2 (f2 - 3 - k') + m - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := fun f1 f2 k' hf1 hf2 hfsum hord h1 h2 h3 hov => by
    have h1m_mod : 1 % M = 1 := Nat.mod_eq_of_lt (by clear * - hM2; omega)
    have hov' : max (max (f2 - 1) (max (0 + 1) (1 + 1))) (max (0 + k' * m + 1) (1 + minSum L2 (f2 - 3 - k') + 1)) ≤
        min (f2 - 1 + (s - (m - 3))) (min (0 + k' * m + m - 1) (1 + maxSum L2 (f2 - 3 - k') + v2 - 1)) := by
      rw [hv2_eq, ← hm_eq_v]; clear * - hov hf2 hm4 hm_s; omega
    rcases h2_a2_mdiv_solve_at_k (f1 := f1) (f2 := f2) (sb := 0) (sc := 1) (ex := 1) (t := m - 3)
      hf1 hf2 hs1 hfsum hM2 hm3 hr3 hv2_3 hMm hL2_s hL2_b hL2_M (by clear * - hm_s; omega) le_rfl h1m_mod
      (Or.inl ⟨rfl, rfl, (by clear * - hm_eq_v hv_eq; omega : m ≤ v), (by clear * - hm_eq_v hv_eq; omega : 1 = v - m + 1), rfl, hrm2, hL2_sum⟩)
      (by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard2 hq4 hqp <;> omega) h1 h2 h3 hov' with ⟨X, Y, Z, hX, hY, hZ, hXYZ, htr⟩
    refine ⟨X, Y, Z, ?_, hY, by rw [hZ, ← hc_eq2], hXYZ, htr⟩
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hX
    · rw [hX, Multiset.cons_swap]
  have hsb1_val : (c0 = 2 ∧ sb1 = 1 ∧ sc1 = 0) ∨ (4 ≤ c0 ∧ sb1 = 3 ∧ sc1 = 0) := by
    rcases hmd1 with ⟨_, _, hmc0, _, _, _, _⟩ | ⟨rfl, rfl, hc0_3, _, rfl, _, _, _⟩ | ⟨rfl, rfl, hc0_2, _, rfl, _, _, _⟩
    · clear * - hmc0 hm_eq_v; omega
    · right; rcases hc0_even with ⟨q0, hq0⟩; exact ⟨by clear * - hq0 hc0_3; omega, by clear * - hm_eq_v; omega, rfl⟩
    · left; exact ⟨hc0_2, by clear * - hm_eq_v hc0_2; omega, rfl⟩
  have hDhi_k1 : (k1 + 1) * m + 1 ≤ p - 1 + (s - (m - 3)) := by
    have h4b1 : 4 * kq ≤ kq * m := by nlinarith only [hm4]
    have h2c1 : 2 * (L1.length - kc1) ≤ maxSum L1 (L1.length - kc1) := maxSum_ge_two_mul (fun z hz => (hL1_b z hz).1) (by clear * - hkc1_le; omega)
    clear * - h4b1 h2c1 hsb1_val heq_lo hmul_b hmul_kq hrm2 hpqs hcmpl1_mx hL1_sum hkq_kcq hkcq_def hkc1_le hm_eq_v hv_eq hm_s hm4 hq4 hqp hs1; omega
  have hDlo_k1 : p - 1 ≤ (k1 + 1) * m + 1 := by
    have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * kc1 ≤ minSum L1 kc1 := minSum_ge_two_mul (fun z hz => (hL1_b z hz).1) hkc1_le
    rcases hsb1_val with ⟨hc02, hsb1, hsc1⟩ | ⟨hc04, hsb1, hsc1⟩
    · clear * - h4k h2c hc02 hsb1 hsc1 hgc1 hL1_hd_le heq_hi hkc1_def hk1_lt hm_eq_v hm4 hq4 hqp; omega
    · have h6k : 6 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hc04, hm_eq_v]
      clear * - h6k h2c hc04 hsb1 hsc1 hgc1 hL1_hd_le heq_hi hkc1_def hk1_lt hm_eq_v hq4 hqp; omega
  by_cases hhit_p : (k1 + 1) * m + 1 ≤ 1 + maxSum L2 (kc1 - 1) + m - 1
  · have hmn2_le_mx2 := minSum_le_maxSum hL2_s (k := kc1 - 1) (by clear * - hL12_len hkc1_le; omega)
    have hp_lo_c : 1 + minSum L2 (kc1 - 1) + 1 ≤ (k1 + 1) * m + m - 1 := by
      clear * - hmn2_le_mx2 hmx1_val hmx2_val heq_hi hsb1_val hm_eq_v hm4; omega
    have hp_hi_c : 1 + minSum L2 (kc1 - 1) + 1 ≤ p - 1 + (s - (m - 3)) := by
      clear * - hmn2_le_mx2 hDhi_k1 hmx1_val hmx2_val heq_hi hsb1_val hm_eq_v hm4; omega
    exact hsolve_mm q p (k1 + 1) hq4 (by clear * - hq4 hqp; omega) (by clear * - hpqs; omega) (Or.inr ⟨rfl, rfl⟩)
      (by clear * - hk1_lt; omega) (by clear * - hk1_lt; omega) (by clear * - hL12_len hkc1_def hkc1_le hk1_lt; omega) (by
      rw [show p - 3 - (k1 + 1) = kc1 - 1 by clear * - hkc1_def hk1_lt; omega]
      clear * - hhit_p hmn2_le_mx2 hp_lo_c hp_hi_c hDhi_k1 hDlo_k1 hm_s hm4 hq4 hqp hs1; omega)
  · have hc0_2 : c0 = 2 ∧ m = 4 ∧ sb1 = 1 ∧ sc1 = 0 := by
      rcases hsb1_val with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨h1, by clear * - hm_eq_v h1; omega, h2, h3⟩
      · by_cases hmx_eq : maxSum L2 (kc1 - 1) = maxSum L1 (kc1 - 1)
        · clear * - hhit_p hmx_eq h1 h2 h3 heq_lo hgc1 hL1_hd_le hm_eq_v; omega
        · have hkc1_ge_b : b ≤ kc1 := by by_contra hlt; exact hmx_eq (by clear * - hlt hmx1_val hmx2_val; omega)
          have ha2 : 2 ≤ a := by clear * - hkc1_ge_b hkc1_le hL1_len_eq ha1 hb2'; omega
          have hL1_hd_c0 : L1[0]'(List.length_pos_of_ne_nil hL1_ne) = c0 :=
            Option.some.inj (by
              rw [← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hL1_ne), hL1_rep]
              cases h : a - 1 with | zero => clear * - h ha2; omega | succ n => simp [List.replicate_succ])
          rw [hL1_hd_c0] at hgc1
          clear * - hhit_p h1 h2 h3 heq_lo hgc1 hmx1_val hmx2_val hm_eq_v; omega
    rcases hc0_2 with ⟨hc0_eq2, hm_eq4, hsb1_1, hsc1_0⟩
    rw [hm_eq4] at hrm2 hmul_b hhit_p heq_lo heq_hi
    rw [hsb1_1, hsc1_0] at heq_lo
    rw [hsb1_1, hsc1_0, hc0_eq2] at heq_hi
    have hmn_mx2 : minSum L2 kc1 = 4 * k1 + 2 ∧ maxSum L2 (kc1 - 1) = 4 * k1 := by
      rw [hc0_eq2] at hmn1_val hmn2_val hmx1_val hmx2_val hL1_hd_le
      by_cases ha1' : a = 1
      · rw [ha1'] at hmn1_val hmn2_val hL1_len_eq
        clear * - hhit_p heq_lo hmn1_val hmn2_val hmx2_val hL1_len_eq hkc1_1 hkc1_le hb2'; omega
      · have ha2 : 2 ≤ a := by clear * - ha1 ha1'; omega
        have hL1_hd_2 : L1[0]'(List.length_pos_of_ne_nil hL1_ne) = 2 :=
          Option.some.inj (by
            rw [← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hL1_ne), hL1_rep, hc0_eq2]
            cases h : a - 1 with | zero => clear * - h ha2; omega | succ n => simp [List.replicate_succ])
        rw [hL1_hd_2] at hgc1
        clear * - hhit_p hmn_L2_drop heq_lo hgc1 hmx1_val hmx2_val; omega
    rcases hmn_mx2 with ⟨hmn2_eq, hmx2_eq⟩
    have hL2_s4 : L2.sum = (r - 2) * 4 := by clear * - hL2_sum hrm2 hc0_eq2 hv_eq hv2_eq; omega
    have hmx_q : maxSum L2 (L2.length - kc1) = (kq + 1) * 4 - 2 := by
      clear * - hcmpl2_mx hmn2_eq hL2_s4 hmul_b; omega
    have hmn_q_le : minSum L2 (L2.length - kc1) ≤ maxSum L2 (L2.length - kc1) := minSum_le_maxSum hL2_s (by clear * - hL12_len hkc1_le; omega)
    have hq_Dhi_b : (kq + 1) * 4 + 1 ≤ q - 1 + (s - 1) := by
      have hp_le : p - 1 ≤ 4 * k1 + 3 := by
        have h2c : 2 * kc1 ≤ minSum L2 kc1 := minSum_ge_two_mul (fun z hz => (hL2_b z hz).1) (by clear * - hL12_len hkc1_le; omega)
        clear * - h2c hmn2_eq hkc1_def hk1_lt hq4 hqp; omega
      clear * - hp_le hmul_b hrm2 hpqs hm_eq4 hq4 hqp hs1 hm_s; omega
    have hq_Dlo : q - 1 ≤ (kq + 1) * 4 + 3 ∧ q - 1 ≤ 1 + maxSum L2 (L2.length - kc1) + 3 := by
      have h2c : 2 * (L2.length - kc1) ≤ maxSum L2 (L2.length - kc1) := maxSum_ge_two_mul (fun z hz => (hL2_b z hz).1) (by clear * - hL12_len hkc1_le; omega)
      clear * - h2c hmx_q hkq_kcq hkcq_def hL12_len hkc1_le hq4; omega
    exact hsolve_mm p q (kq + 1) (by clear * - hq4 hqp; omega) hq4 hpqs (Or.inl ⟨rfl, rfl⟩)
      (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq hkcq_def hkc1_le; omega) (by clear * - hkq_kcq hkcq_def hL12_len hkc1_le; omega) (by
      rw [show q - 3 - (kq + 1) = L2.length - kc1 by clear * - hkq_kcq hkcq_def hL12_len hkc1_le; omega, hm_eq4]
      clear * - hq_Dhi_b hq_Dlo hmx_q hmn_q_le hm_eq4 hm_s hq4 hs1; omega)

/-- Case 2b (`m ≤ c0`) of `h2_a2_mdiv_shape2` (handles both `m = c0` and `m < c0`). -/
private lemma h2_a2_mdiv_shape2b {d p q s m r v v2 c0 sb1 sc1 t1 ex1 k1 sb2 sc2 t2 ex2 kc1 kq kcq a b : ℕ}
    {c : Multiset ℕ} {L1 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (_hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hL1_s : L1.Pairwise (· ≤ ·)) (_hL1_b : ∀ z ∈ L1, 2 ≤ z ∧ z ≤ v)
    (hL2_s : L2.Pairwise (· ≤ ·))
    (hL1_ne : L1 ≠ []) (hL1_sum : L1.sum + c0 + v = d)
    (hL1_ge_all : ∀ z ∈ L1, v - 2 ≤ z)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hmd2 :
      (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d))
    (hk1_lt : k1 < min (r - 2) (p - 3))
    (hkc1_def : kc1 = p - 3 - k1) (_hkc1_1 : 1 ≤ kc1) (hkc1_le : kc1 ≤ L1.length)
    (hkq_def : kq = r - 2 - (k1 + 1)) (hkcq_def : kcq = L1.length - kc1 + 1) (hkq_kcq : kq + kcq = q - 3)
    (hv_eq : v = c0 + 2) (hv2_eq : v2 = c0 + 2)
    (ha1 : 1 ≤ a) (hb2' : 2 ≤ b)
    (hL1_rep : L1 = List.replicate (a - 1) c0 ++ List.replicate (b - 1) (c0 + 2))
    (hL1_len_eq : L1.length = (a - 1) + (b - 1)) (hL2_len_eq : L2.length = a + (b - 2))
    (hgc1 : minSum L1 kc1 ≤ maxSum L1 (kc1 - 1) + L1[0]'(List.length_pos_of_ne_nil hL1_ne))
    (hL1_hd_le : L1[0]'(List.length_pos_of_ne_nil hL1_ne) ≤ c0 + 2)
    (hmx1_val : maxSum L1 (kc1 - 1) = (kc1 - 1) * c0 + 2 * min (kc1 - 1) (b - 1))
    (hmx2_val : maxSum L2 (kc1 - 1) = (kc1 - 1) * c0 + 2 * min (kc1 - 1) (b - 2))
    (heq_lo : sb1 + (k1 + 1) * m - 1 ≤ sc1 + minSum L1 kc1)
    (heq_hi : sc1 + maxSum L1 (kc1 - 1) + c0 + 1 ≤ sb1 + (k1 + 1) * m)
    (hmul_b : (k1 + 1) * m + (kq + 1) * m = (r - 2) * m + m)
    (hmul_kq : (kq + 1) * m = kq * m + m)
    (hcmpl1_mx : minSum L1 kc1 + maxSum L1 (L1.length - kc1) = L1.sum)
    (hmc0 : m ≤ c0)
    (hsolve_op1_q : ∀ (k' : ℕ), k' ≤ r - 2 → k' ≤ q - 3 → q - 3 - k' ≤ L1.length →
      max (max (q - 1) (max (sb1 + 1) (sc1 + 1))) (max (sb1 + k' * m + 1) (sc1 + minSum L1 (q - 3 - k') + 1)) ≤
        min (q - 1 + (s - t1)) (min (sb1 + k' * m + m - 1) (sc1 + maxSum L1 (q - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z)
    (hsolve_op2 : ∀ (f1 f2 k' : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ r - 2 → k' ≤ f2 - 3 → f2 - 3 - k' ≤ L2.length →
      max (max (f2 - 1) (max (sb2 + 1) (sc2 + 1))) (max (sb2 + k' * m + 1) (sc2 + minSum L2 (f2 - 3 - k') + 1)) ≤
        min (f2 - 1 + (s - t2)) (min (sb2 + k' * m + m - 1) (sc2 + maxSum L2 (f2 - 3 - k') + v2 - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hL12_len : L2.length = L1.length := by clear * - hL1_len_eq hL2_len_eq ha1 hb2'; omega
  have h2s : sb2 = 0 ∧ sc2 = c0 - m + 3 ∧ t2 = m - 3 := by
    rcases hmd2 with ⟨rfl, rfl, _, rfl, rfl, _, _⟩ | ⟨_, _, _, hvm, _, _, _, _⟩
    · exact ⟨rfl, by clear * - hv_eq hmc0; omega, rfl⟩
    · clear * - hvm hv_eq hmc0; omega
  have h1s : (sb1 = 0 ∧ sc1 = c0 - m + 1 ∧ t1 = m - 3) ∨ (m = c0 ∧ sb1 = 1 ∧ sc1 = 0 ∧ t1 = m - 3) := by
    rcases hmd1 with ⟨rfl, rfl, _, rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, hc0m, rfl, rfl, _, _⟩ | ⟨_, _, hc0_2, _, _, _, _, _⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨by clear * - hc0m hmc0; omega, by clear * - hc0m hmc0; omega, rfl, by clear * - hc0m hmc0; omega⟩
    · clear * - hc0_2 hmc0 hm4; omega
  by_cases hhit_op2 : (k1 + 1) * m + 1 ≤ sc2 + maxSum L2 (kc1 - 1) + v2 - 1
  · have hDhi_b : (k1 + 1) * m + 1 ≤ p - 1 + (s - t2) := by
      have h4b : 4 * kq ≤ kq * m := by nlinarith only [hm4]
      have h4c : 4 * (L1.length - kc1) ≤ maxSum L1 (L1.length - kc1) := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq hmc0 hm4; omega
        have h := list_length_mul_le_sum (L := L1.drop (L1.length - (L1.length - kc1))) (a := 4) (fun z hz => h4 z (List.mem_of_mem_drop hz))
        simp only [maxSum, List.length_drop] at h ⊢; rw [show L1.length - (L1.length - (L1.length - kc1)) = L1.length - kc1 by clear * - hkc1_le; omega] at h; clear * - h; omega
      rcases h1s with ⟨hsb, hsc, _⟩ | ⟨hmeq, hsb, hsc, _⟩ <;>
        (clear * - h4b h4c h2s hsb hsc heq_lo hmul_b hmul_kq hrm2 hpqs hcmpl1_mx hL1_sum hkq_kcq hkcq_def hkc1_le hv_eq hmc0 hm4 hq4 hqp hs1; omega)
    have hmn_le : minSum L2 (kc1 - 1) ≤ maxSum L2 (kc1 - 1) := minSum_le_maxSum hL2_s (by clear * - hL12_len hkc1_le; omega)
    have hDhi_c : sc2 + minSum L2 (kc1 - 1) + 1 ≤ p - 1 + (s - t2) := by
      rcases h1s with ⟨hsb, hsc, _⟩ | ⟨hmeq, hsb, hsc, _⟩
      · clear * - hmn_le hmx1_val hmx2_val hDhi_b h2s hsb hsc heq_hi hmc0 hm4; omega
      · clear * - hmn_le hmx1_val hmx2_val hDhi_b h2s hmeq hsb hsc heq_hi hmc0 hm4; omega
    have hDlo_b : p - 1 ≤ (k1 + 1) * m + 1 := by
      have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
      have h4c : 4 * kc1 ≤ minSum L1 kc1 := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq hmc0 hm4; omega
        have h := list_length_mul_le_sum (L := L1.take kc1) (a := 4) (fun z hz => h4 z (List.mem_of_mem_take hz))
        simp only [minSum, List.length_take] at h ⊢; rw [min_eq_left hkc1_le] at h; clear * - h; omega
      rcases h1s with ⟨hsb, hsc, _⟩ | ⟨hmeq, hsb, hsc, _⟩
      · clear * - h4k h4c hsb hsc hgc1 hL1_hd_le heq_hi hkc1_def hk1_lt hmc0 hm4 hq4 hqp; omega
      · clear * - h4k h4c hmeq hsb hsc hgc1 hL1_hd_le heq_hi hkc1_def hk1_lt hmc0 hm4 hq4 hqp; omega
    exact hsolve_op2 q p (k1 + 1) hq4 (by clear * - hq4 hqp; omega) (by clear * - hpqs; omega) (Or.inr ⟨rfl, rfl⟩)
      (by clear * - hk1_lt; omega) (by clear * - hk1_lt; omega) (by clear * - hL12_len hkc1_def hkc1_le hk1_lt; omega) (by
      rw [show p - 3 - (k1 + 1) = kc1 - 1 by clear * - hkc1_def hk1_lt; omega]
      rcases h1s with ⟨hsb, hsc, _⟩ | ⟨hmeq, hsb, hsc, _⟩
      · clear * - hhit_op2 hDhi_b hDhi_c hDlo_b hmn_le hmx1_val hmx2_val h2s hsb hsc heq_hi hmc0 hv2_eq hm4 hq4 hqp hs1; omega
      · clear * - hhit_op2 hDhi_b hDhi_c hDlo_b hmn_le hmx1_val hmx2_val h2s hmeq hsb hsc heq_hi hmc0 hv2_eq hm4 hq4 hqp hs1; omega)
  · have hmn1_exact : sb1 = 0 ∧ sc1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (k1 + 1) * m = (c0 - m + 2) + minSum L1 kc1 := by
      by_cases hmx_same : maxSum L2 (kc1 - 1) = maxSum L1 (kc1 - 1)
      · rcases h1s with ⟨hsb, hsc, ht1⟩ | ⟨hmeq, hsb, hsc, ht1⟩
        · exact ⟨hsb, hsc, ht1, by clear * - hhit_op2 hmx_same h2s hsb hsc heq_lo hgc1 hL1_hd_le hmc0 hv2_eq hm4; omega⟩
        · exfalso; clear * - hhit_op2 hmx_same h2s hmeq hsb hsc heq_lo hgc1 hL1_hd_le hmc0 hv2_eq hm4; omega
      · have hkc1_ge_b : b ≤ kc1 := by by_contra hlt; exact hmx_same (by clear * - hlt hmx1_val hmx2_val; omega)
        have ha2 : 2 ≤ a := by clear * - hkc1_ge_b hkc1_le hL1_len_eq ha1 hb2'; omega
        have hL1_hd_c0 : L1[0]'(List.length_pos_of_ne_nil hL1_ne) = c0 :=
          Option.some.inj (by
            rw [← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hL1_ne), hL1_rep]
            cases h : a - 1 with | zero => clear * - h ha2; omega | succ n => simp [List.replicate_succ])
        rw [hL1_hd_c0] at hgc1
        rcases h1s with ⟨hsb, hsc, ht1⟩ | ⟨hmeq, hsb, hsc, ht1⟩
        · exact ⟨hsb, hsc, ht1, by clear * - hgc1 heq_lo heq_hi hsb hsc hmc0 hm4; omega⟩
        · exfalso; clear * - hhit_op2 h2s hmeq hsb hsc heq_lo hgc1 hmx1_val hmx2_val hmc0 hv2_eq hm4; omega
    rcases hmn1_exact with ⟨hsb, hsc, ht1, hmn1_eq⟩
    have hmx_q_exact : maxSum L1 (L1.length - kc1) + c0 = (kq + 1) * m := by
      clear * - hmn1_eq hcmpl1_mx hmul_b hrm2 hL1_sum hv_eq hmc0 hm4; omega
    have hmn_q_le : minSum L1 (L1.length - kc1) ≤ maxSum L1 (L1.length - kc1) := minSum_le_maxSum hL1_s (by clear * - hkc1_le; omega)
    have hDhi_b : (kq + 1) * m + 1 ≤ q - 1 + (s - t1) := by
      have h4k : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
      have h4c : 4 * kc1 ≤ minSum L1 kc1 := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq hmc0 hm4; omega
        have h := list_length_mul_le_sum (L := L1.take kc1) (a := 4) (fun z hz => h4 z (List.mem_of_mem_take hz))
        simp only [minSum, List.length_take] at h ⊢; rw [min_eq_left hkc1_le] at h; clear * - h; omega
      clear * - h4k h4c hmn1_eq ht1 hmul_b hrm2 hpqs hkc1_def hk1_lt hm4 hmc0 hq4 hqp hs1; omega
    have hDlo_q : q - 1 ≤ (kq + 1) * m + m - 1 ∧ q - 1 ≤ sc1 + maxSum L1 (L1.length - kc1) + v - 1 := by
      have h4k : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
      have h4c : 4 * (L1.length - kc1) ≤ maxSum L1 (L1.length - kc1) := by
        have h4 : ∀ z ∈ L1, 4 ≤ z := fun z hz => by have := hL1_ge_all z hz; clear * - this hv_eq hmc0 hm4; omega
        have h := list_length_mul_le_sum (L := L1.drop (L1.length - (L1.length - kc1))) (a := 4) (fun z hz => h4 z (List.mem_of_mem_drop hz))
        simp only [maxSum, List.length_drop] at h ⊢; rw [show L1.length - (L1.length - (L1.length - kc1)) = L1.length - kc1 by clear * - hkc1_le; omega] at h; clear * - h; omega
      clear * - h4k h4c hsb hsc hmx_q_exact hkq_kcq hkcq_def hkc1_le hv_eq hmc0 hm4 hq4; omega
    exact hsolve_op1_q (kq + 1) (by clear * - hkq_def hk1_lt; omega) (by clear * - hkq_kcq hkcq_def hkc1_le; omega)
      (by clear * - hkq_kcq hkcq_def hkc1_le; omega) (by
      rw [show q - 3 - (kq + 1) = L1.length - kc1 by clear * - hkq_kcq hkcq_def hkc1_le; omega]
      clear * - hDhi_b hDlo_q hmx_q_exact hmn_q_le hsb hsc ht1 hv_eq hmc0 hm4 hq4 hs1; omega)

/-- Shape 2 (`v = c0 + 2, v2 = c0 + 2`) closure for `h2_a2_mdiv`. -/
private lemma h2_a2_mdiv_shape2 {d p q s m r M v v2 c0 sb1 sc1 t1 ex1 k1 sb2 sc2 t2 ex2 kc1 kq kcq : ℕ}
    {c : Multiset ℕ} {L1 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hM2 : 2 ≤ M) (hMm : M ∣ m) (hM_eq2 : M = 2)
    (hm_even : 2 ∣ m) (hc0_even : 2 ∣ c0) (hc0_ge2 : 2 ≤ c0) (hv3 : 3 ≤ v) (hv2_3 : 3 ≤ v2)
    (hL1_s : L1.Pairwise (· ≤ ·))
    (hL1_b : ∀ z ∈ L1, 2 ≤ z ∧ z ≤ v) (hL1_M : ∀ z ∈ L1, M ∣ z)
    (hL2_s : L2.Pairwise (· ≤ ·)) (hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2) (hL2_M : ∀ z ∈ L2, M ∣ z)
    (hc0_le_L2 : ∀ z ∈ L2, c0 ≤ z)
    (hc_eq1 : c = v ::ₘ c0 ::ₘ (L1 : Multiset ℕ)) (hc_eq2 : c = v2 ::ₘ v ::ₘ (L2 : Multiset ℕ))
    (hL1_ne : L1 ≠ []) (hL2_ne : L2 ≠ [])
    (hL1_sum : L1.sum + c0 + v = d) (hL2_sum : L2.sum + v + v2 = d)
    (hcard1 : (r - 2) + L1.length = p + q - 6) (hcard2 : (r - 2) + L2.length = p + q - 6)
    (hL1_ge_all : ∀ z ∈ L1, v - 2 ≤ z) (hex1_mod : ex1 % M = 1)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hmd2 :
      (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d))
    (hk1_lo : max 0 (p - 3 - L1.length) ≤ k1) (hk1_lt : k1 < min (r - 2) (p - 3))
    (hfu1 : sc1 + maxSum L1 (p - 3 - (k1 + 1)) + v - 1 < sb1 + (k1 + 1) * m + 1)
    (hfl1 : sb1 + k1 * m + m - 1 < sc1 + minSum L1 (p - 3 - k1) + 1)
    (hkc1_def : kc1 = p - 3 - k1) (hkc1_1 : 1 ≤ kc1) (hkc1_le : kc1 ≤ L1.length)
    (h1m : (k1 + 1) * m = k1 * m + m)
    (hkq_def : kq = r - 2 - (k1 + 1)) (hkcq_def : kcq = L1.length - kc1 + 1) (hkq_kcq : kq + kcq = q - 3)
    (hv_eq : v = c0 + 2) (hv2_eq : v2 = c0 + 2)
    (hsolve_op1_q : ∀ (k' : ℕ), k' ≤ r - 2 → k' ≤ q - 3 → q - 3 - k' ≤ L1.length →
      max (max (q - 1) (max (sb1 + 1) (sc1 + 1))) (max (sb1 + k' * m + 1) (sc1 + minSum L1 (q - 3 - k') + 1)) ≤
        min (q - 1 + (s - t1)) (min (sb1 + k' * m + m - 1) (sc1 + maxSum L1 (q - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z)
    (hsolve_op2 : ∀ (f1 f2 k' : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ r - 2 → k' ≤ f2 - 3 → f2 - 3 - k' ≤ L2.length →
      max (max (f2 - 1) (max (sb2 + 1) (sc2 + 1))) (max (sb2 + k' * m + 1) (sc2 + minSum L2 (f2 - 3 - k') + 1)) ≤
        min (f2 - 1 + (s - t2)) (min (sb2 + k' * m + m - 1) (sc2 + maxSum L2 (f2 - 3 - k') + v2 - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hL1_mem_2 : ∀ z ∈ L1, z = c0 ∨ z = c0 + 2 := fun z hz => by
    have h1 := hL1_ge_all z hz; have h2 := (hL1_b z hz).2
    rcases (hM_eq2 ▸ hL1_M z hz) with ⟨qz, hqz⟩; rcases hc0_even with ⟨q0, hq0⟩; clear * - h1 h2 hqz hq0 hv_eq; omega
  have hL2_mem_2 : ∀ z ∈ L2, z = c0 ∨ z = c0 + 2 := fun z hz => by
    have h1 := hc0_le_L2 z hz; have h2 := (hL2_b z hz).2
    rcases (hM_eq2 ▸ hL2_M z hz) with ⟨qz, hqz⟩; rcases hc0_even with ⟨q0, hq0⟩; clear * - h1 h2 hqz hq0 hv2_eq; omega
  set a := c.count c0
  set b := c.count (c0 + 2)
  have ha1 : 1 ≤ a := Multiset.count_pos.mpr (hc_eq1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self c0 _))
  have hb2' : 2 ≤ b := by
    have h1 := congrArg (Multiset.count (c0 + 2)) hc_eq2
    rw [hv_eq, hv2_eq] at h1; simp only [Multiset.count_cons_self] at h1; clear * - h1; omega
  have hL1_rep : L1 = List.replicate (a - 1) c0 ++ List.replicate (b - 1) (c0 + 2) := by
    have hms : (L1 : Multiset ℕ) = Multiset.replicate (a - 1) c0 + Multiset.replicate (b - 1) (c0 + 2) := by
      clear * - hc_eq1 hv_eq ha1 hb2' hL1_mem_2
      ext x
      have hcnt := congrArg (Multiset.count x) hc_eq1
      rw [hv_eq] at hcnt
      by_cases hx0 : x = c0
      · rw [hx0] at hcnt ⊢; dsimp only [a]
        simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega : c0 ≠ c0 + 2)] at hcnt
        simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
      · by_cases hx2 : x = c0 + 2
        · rw [hx2] at hcnt ⊢; dsimp only [b]
          simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega : c0 + 2 ≠ c0)] at hcnt
          simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
        · have hzero : (L1 : Multiset ℕ).count x = 0 :=
            Multiset.count_eq_zero.mpr (fun hm => by rcases hL1_mem_2 x (Multiset.mem_coe.mp hm) with rfl | rfl <;> contradiction)
          simp only [Multiset.count_add, Multiset.count_replicate, hzero]; split_ifs <;> omega
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hL1_s
    · rw [List.pairwise_append]
      exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl),
        fun x hx z hz => by rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hz).2]; clear * -; omega⟩
    · rw [← Multiset.coe_eq_coe, hms, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have hL2_rep : L2 = List.replicate a c0 ++ List.replicate (b - 2) (c0 + 2) := by
    have hms : (L2 : Multiset ℕ) = Multiset.replicate a c0 + Multiset.replicate (b - 2) (c0 + 2) := by
      clear * - hc_eq2 hv_eq hv2_eq ha1 hb2' hL2_mem_2
      ext x
      have hcnt := congrArg (Multiset.count x) hc_eq2
      rw [hv_eq, hv2_eq] at hcnt
      by_cases hx0 : x = c0
      · rw [hx0] at hcnt ⊢; dsimp only [a]
        simp only [Multiset.count_cons_of_ne (by omega : c0 ≠ c0 + 2)] at hcnt
        simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
      · by_cases hx2 : x = c0 + 2
        · rw [hx2] at hcnt ⊢; dsimp only [b]
          simp only [Multiset.count_cons_self] at hcnt
          simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
        · have hzero : (L2 : Multiset ℕ).count x = 0 :=
            Multiset.count_eq_zero.mpr (fun hm => by rcases hL2_mem_2 x (Multiset.mem_coe.mp hm) with rfl | rfl <;> contradiction)
          simp only [Multiset.count_add, Multiset.count_replicate, hzero]; split_ifs <;> omega
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hL2_s
    · rw [List.pairwise_append]
      exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl),
        fun x hx z hz => by rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hz).2]; clear * -; omega⟩
    · rw [← Multiset.coe_eq_coe, hms, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have hmn_rep : ∀ (n0 n1 j : ℕ), j ≤ n0 + n1 →
      minSum (List.replicate n0 c0 ++ List.replicate n1 (c0 + 2)) j = j * c0 + 2 * (j - n0) := fun n0 n1 j hj => by
    simp only [minSum, List.take_append, List.length_replicate, List.take_replicate,
      List.sum_append, List.sum_replicate, smul_eq_mul]
    rw [min_eq_left (by clear * - hj; omega : j - n0 ≤ n1)]
    have h1 : min j n0 + (j - n0) = j := by clear * -; omega
    have h2 : (j - n0) * (c0 + 2) = (j - n0) * c0 + 2 * (j - n0) := by ring
    have h3 : min j n0 * c0 + (j - n0) * c0 = j * c0 := by rw [← Nat.add_mul, h1]
    clear * - h2 h3; omega
  have hmx_rep : ∀ (n0 n1 j : ℕ), j ≤ n0 + n1 →
      maxSum (List.replicate n0 c0 ++ List.replicate n1 (c0 + 2)) j = j * c0 + 2 * min j n1 := fun n0 n1 j hj => by
    have hlen : (List.replicate n0 c0 ++ List.replicate n1 (c0 + 2)).length = n0 + n1 := by simp
    simp only [maxSum, hlen, List.drop_append, List.length_replicate, List.drop_replicate,
      List.sum_append, List.sum_replicate, smul_eq_mul]
    have h1 : n0 - (n0 + n1 - j) = j - n1 := by clear * - hj; omega
    have h2 : n1 - (n0 + n1 - j - n0) = min j n1 := by clear * - hj; omega
    rw [h1, h2]
    have h3 : (j - n1) + min j n1 = j := by clear * -; omega
    have h4 : min j n1 * (c0 + 2) = min j n1 * c0 + 2 * min j n1 := by ring
    have h5 : (j - n1) * c0 + min j n1 * c0 = j * c0 := by rw [← Nat.add_mul, h3]
    clear * - h4 h5; omega
  have hL1_len_eq : L1.length = (a - 1) + (b - 1) := by
    have h := congrArg List.length hL1_rep; simp at h; clear * - h; omega
  have hL2_len_eq : L2.length = a + (b - 2) := by
    have h := congrArg List.length hL2_rep; simp at h; clear * - h; omega
  have hmn_L1_even : 2 ∣ minSum L1 kc1 := by
    rw [hL1_rep, hmn_rep (a - 1) (b - 1) kc1 (by clear * - hL1_len_eq hkc1_le; omega)]
    rcases hc0_even with ⟨q0, hq0⟩; exact ⟨kc1 * q0 + (kc1 - (a - 1)), by rw [hq0]; ring⟩
  have hmx_L1_even : 2 ∣ maxSum L1 (kc1 - 1) := by
    rw [hL1_rep, hmx_rep (a - 1) (b - 1) (kc1 - 1) (by clear * - hL1_len_eq hkc1_le; omega)]
    rcases hc0_even with ⟨q0, hq0⟩; exact ⟨(kc1 - 1) * q0 + min (kc1 - 1) (b - 1), by rw [hq0]; ring⟩
  have hsb_sc_odd : (sb1 + sc1) % 2 = 1 := by
    rcases hmd1 with ⟨rfl, rfl, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _, _⟩ <;>
      (rw [hM_eq2] at hex1_mod; clear * - hex1_mod; omega)
  have hgc1 := h2_minSum_le_maxSum_pred_add_head hL1_s hkc1_1 hkc1_le
  have hL1_hd_le : L1[0]'(List.length_pos_of_ne_nil hL1_ne) ≤ c0 + 2 := hv_eq ▸ (hL1_b _ (List.getElem_mem _)).2
  have hmn1_val := hmn_rep (a - 1) (b - 1) kc1 (by clear * - hL1_len_eq hkc1_le; omega)
  have hmx1_val := hmx_rep (a - 1) (b - 1) (kc1 - 1) (by clear * - hL1_len_eq hkc1_le; omega)
  have hmn2_val := hmn_rep a (b - 2) kc1 (by clear * - hL1_len_eq hL2_len_eq ha1 hb2' hkc1_le; omega)
  have hmx2_val := hmx_rep a (b - 2) (kc1 - 1) (by clear * - hL1_len_eq hL2_len_eq ha1 hb2' hkc1_le; omega)
  rw [← hL1_rep] at hmn1_val hmx1_val
  rw [← hL2_rep] at hmn2_val hmx2_val
  have hkc_mul : kc1 * c0 = (kc1 - 1) * c0 + c0 := by
    calc kc1 * c0 = ((kc1 - 1) + 1) * c0 := by congr 1; clear * - hkc1_1; omega
      _ = (kc1 - 1) * c0 + c0 := by ring
  rw [show p - 3 - (k1 + 1) = kc1 - 1 by clear * - hkc1_def hk1_lt; omega] at hfu1
  rw [← hkc1_def] at hfl1
  have hgap_ge : maxSum L1 (kc1 - 1) + c0 ≤ minSum L1 kc1 := by
    rcases hmn_L1_even with ⟨e1, he1⟩; rcases hmx_L1_even with ⟨e2, he2⟩
    rcases hm_even with ⟨qm, hqm⟩; rcases hc0_even with ⟨q0, hq0⟩
    clear * - hfu1 hfl1 h1m hv_eq he1 he2 hqm hq0 hsb_sc_odd hc0_ge2; omega
  have hmn_L2_drop : minSum L2 kc1 = minSum L1 kc1 - 2 ∨ maxSum L2 (kc1 - 1) = maxSum L1 (kc1 - 1) := by
    by_contra hboth; push Not at hboth
    clear * - hboth hmn1_val hmx1_val hmn2_val hmx2_val hgap_ge hkc_mul hL1_len_eq hL2_len_eq hkc1_1 hkc1_le ha1 hb2'; omega
  have heq_lo : sb1 + (k1 + 1) * m - 1 ≤ sc1 + minSum L1 kc1 := by
    rcases hmn_L1_even with ⟨e1, he1⟩; rcases hm_even with ⟨qm, hqm⟩
    clear * - hfl1 h1m he1 hqm hsb_sc_odd hm4; omega
  have heq_hi : sc1 + maxSum L1 (kc1 - 1) + c0 + 1 ≤ sb1 + (k1 + 1) * m := by
    rcases hmx_L1_even with ⟨e2, he2⟩; rcases hm_even with ⟨qm, hqm⟩; rcases hc0_even with ⟨q0, hq0⟩
    clear * - hfu1 hv_eq he2 hqm hq0 hsb_sc_odd hc0_ge2; omega
  have hL12_sum : L1.sum = L2.sum + 2 := by clear * - hL1_sum hL2_sum hv2_eq; omega
  have hmul_b : (k1 + 1) * m + (kq + 1) * m = (r - 2) * m + m := by
    calc (k1 + 1) * m + (kq + 1) * m = ((k1 + 1) + (kq + 1)) * m := by ring
      _ = ((r - 2) + 1) * m := by congr 1; clear * - hkq_def hk1_lt; omega
      _ = (r - 2) * m + m := by ring
  have hmul_kq : (kq + 1) * m = kq * m + m := by ring
  have hcmpl1_mx := minSum_add_maxSum_compl L1 (k := kc1) hkc1_le
  have hcmpl1_mn := minSum_add_maxSum_compl L1 (k := kc1 - 1) (by clear * - hkc1_le; omega)
  have hcmpl2_mx := minSum_add_maxSum_compl L2 (k := kc1) (by clear * - hL1_len_eq hL2_len_eq ha1 hb2' hkc1_le; omega)
  by_cases hm_eq_v : m = c0 + 2
  · exact h2_a2_mdiv_shape2a hq4 hqp hs1 hpqs hm3 hm4 hr3 hm_s hrm2 hM2 hMm hc0_even hv2_3
      hL1_b hL2_s hL2_b hL2_M hc_eq2 hL1_ne hL1_sum hL2_sum hcard2 hmd1 hk1_lt hkc1_def hkc1_1 hkc1_le
      h1m hkq_def hkcq_def hkq_kcq hv_eq hv2_eq ha1 hb2' hL1_rep hL1_len_eq hL2_len_eq hgc1 hL1_hd_le
      hmn1_val hmx1_val hmn2_val hmx2_val hmn_L2_drop heq_lo heq_hi hmul_b hmul_kq hcmpl1_mx hcmpl2_mx hm_eq_v
  · by_cases hmc0 : m ≤ c0
    · exact h2_a2_mdiv_shape2b hq4 hqp hs1 hpqs hm4 hm_s hrm2 hL1_s hL1_b hL2_s hL1_ne hL1_sum
        hL1_ge_all hmd1 hmd2 hk1_lt hkc1_def hkc1_1 hkc1_le hkq_def hkcq_def hkq_kcq hv_eq hv2_eq
        ha1 hb2' hL1_rep hL1_len_eq hL2_len_eq hgc1 hL1_hd_le hmx1_val hmx2_val heq_lo heq_hi
        hmul_b hmul_kq hcmpl1_mx hmc0 hsolve_op1_q hsolve_op2
    · exact h2_a2_mdiv_shape2c hq4 hqp hs1 hpqs hm3 hm4 hr3 hm_s hrm2 hm_even hc0_even hc0_ge2 hv3 hv2_3
        hL1_s hL1_b hL2_s hL2_b hL1_ne hL2_ne hL1_sum hL2_sum hcard1 hcard2 hL1_ge_all hmd1 hmd2
        hk1_lo hk1_lt hfu1 hfl1 hkc1_def hkc1_1 hkc1_le h1m hkq_def hkcq_def hkq_kcq hv_eq hv2_eq
        ha1 hb2' hL1_rep hL1_len_eq hL2_len_eq hgc1 hmn1_val hmx1_val hmn2_val hmx2_val hkc_mul
        hgap_ge hmn_L2_drop heq_lo heq_hi hL12_sum hmul_b hmul_kq hcmpl1_mx hcmpl1_mn hcmpl2_mx
        hm_eq_v hmc0 hsolve_op1_q hsolve_op2

/-- `y0 = 2` branch of `h2_a2_mdiv_run_op`. -/
private lemma h2_a2_mdiv_run_op_y2 {d p q s m r M : ℕ} {c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hm_s : m - 2 ≤ s)
    (hrm2 : (r - 2) * m + 2 * m = d) (hcard : r + c.card = p + q - 2)
    (hM2 : 2 ≤ M) (hMm : M ∣ m)
    (v' y0 : ℕ) (L : List ℕ)
    (hv'3 : 3 ≤ v') (hmv7 : 7 ≤ m + v') (hMy0 : M ∣ y0)
    (hsL : L.Pairwise (· ≤ ·)) (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v') (hLM : ∀ z ∈ L, M ∣ z)
    (hcL : c = v' ::ₘ y0 ::ₘ (L : Multiset ℕ)) (hLne : L ≠ [])
    (hLsum : L.sum + y0 + v' = d) (hcardL : (r - 2) + L.length = p + q - 6)
    (hy_pm : y0 + 3 ≤ (p - 1) * m) (hy_dq : y0 ≤ d - q) (hy2 : y0 = 2) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (∃ (sb sc t ex k : ℕ),
      t ≤ s ∧ 1 ≤ ex ∧ ex % M = 1 ∧
      ((sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
       (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
       (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d)) ∧
      max 0 (p - 3 - L.length) ≤ k ∧ k < min (r - 2) (p - 3) ∧
      sc + maxSum L (p - 3 - (k + 1)) + v' - 1 < sb + (k + 1) * m + 1 ∧
      sb + k * m + m - 1 < sc + minSum L (p - 3 - k) + 1 ∧
      v' - 2 ≤ L[0]'(List.length_pos_of_ne_nil hLne)) := by
  have hM_eq2 : M = 2 := by
    have h := hMy0; rw [hy2] at h; have := Nat.le_of_dvd (by decide) h; clear * - this hM2; omega
  have hm4 : 4 ≤ m := by rcases hMm with ⟨qm, hqm⟩; rw [hM_eq2] at hqm; clear * - hqm hm3; omega
  have hexm : (m - 3) % M = 1 := by
    rw [hM_eq2]; rcases hMm with ⟨qm, hqm⟩; rw [hM_eq2] at hqm
    have : m - 3 = 2 * (qm - 2) + 1 := by clear * - hqm hm4; omega
    rw [this, Nat.mul_add_mod]
  have hmd3 : m - 3 = m - 3 ∧ 0 = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ m - 3 = m - 3 ∧ 0 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d :=
    ⟨rfl, rfl, hy2, hm4, rfl, rfl, hrm2, hy2 ▸ hLsum⟩
  rcases h2_a2_mdiv_run_at_p (c := c) hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
      v' y0 (m - 3) (m - 3) 0 0 L hv'3 hsL hLb hLM hcL
      (Nat.zero_le _) (by clear * - hm4; omega) hexm (Or.inr (Or.inr hmd3)) hy_pm hy_dq with hsol | ⟨k, hkl, hklt, hfu, hfl⟩
  · exact Or.inl hsol
  · rcases h2_a2_mdiv_cg_extract hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s
        v' y0 (m - 3) (m - 3) 0 0 L k hv'3 hmv7 hsL hLb (Or.inr (Or.inr hmd3)) hcardL hy_dq hkl hklt hfu hfl with ⟨hu', hl', hge⟩
    exact Or.inr ⟨m - 3, 0, 0, m - 3, k, Nat.zero_le _, by clear * - hm4; omega, hexm, Or.inr (Or.inr hmd3), hkl, hklt, hu', hl', hge⟩

/-- `3 ≤ y0` branch of `h2_a2_mdiv_run_op`. -/
private lemma h2_a2_mdiv_run_op_y3 {d p q s m r M : ℕ} {c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hm_s : m - 2 ≤ s)
    (hrm2 : (r - 2) * m + 2 * m = d) (hcard : r + c.card = p + q - 2)
    (hM2 : 2 ≤ M) (hMm : M ∣ m)
    (v' y0 : ℕ) (L : List ℕ)
    (hv'3 : 3 ≤ v') (hmv7 : 7 ≤ m + v') (hy3 : 3 ≤ y0) (hMy0 : M ∣ y0)
    (hsL : L.Pairwise (· ≤ ·)) (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v') (hLM : ∀ z ∈ L, M ∣ z)
    (hcL : c = v' ::ₘ y0 ::ₘ (L : Multiset ℕ)) (hLne : L ≠ [])
    (hLsum : L.sum + y0 + v' = d) (hcardL : (r - 2) + L.length = p + q - 6)
    (hy_pm : y0 + 3 ≤ (p - 1) * m) (hy_dq : y0 ≤ d - q) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (∃ (sb sc t ex k : ℕ),
      t ≤ s ∧ 1 ≤ ex ∧ ex % M = 1 ∧
      ((sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
       (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
       (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d)) ∧
      max 0 (p - 3 - L.length) ≤ k ∧ k < min (r - 2) (p - 3) ∧
      sc + maxSum L (p - 3 - (k + 1)) + v' - 1 < sb + (k + 1) * m + 1 ∧
      sb + k * m + m - 1 < sc + minSum L (p - 3 - k) + 1 ∧
      v' - 2 ≤ L[0]'(List.length_pos_of_ne_nil hLne)) := by
  by_cases hcmp : y0 ≤ m
  · have hexm : (m - y0 + 1) % M = 1 := by
      have hd : M ∣ m - y0 := Nat.dvd_sub hMm hMy0
      rcases hd with ⟨q1, hq1⟩; rw [hq1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
    have hmd2 : m - y0 + 1 = m - y0 + 1 ∧ 0 = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ m - y0 + 1 = m - y0 + 1 ∧ y0 - 3 = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d :=
      ⟨rfl, rfl, hy3, hcmp, rfl, rfl, hrm2, hLsum⟩
    rcases h2_a2_mdiv_run_at_p (c := c) hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
        v' y0 (m - y0 + 1) (m - y0 + 1) 0 (y0 - 3) L hv'3 hsL hLb hLM hcL
        (by clear * - hcmp hm_s; omega) (by clear * -; omega) hexm (Or.inr (Or.inl hmd2)) hy_pm hy_dq with hsol | ⟨k, hkl, hklt, hfu, hfl⟩
    · exact Or.inl hsol
    · rcases h2_a2_mdiv_cg_extract hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s
          v' y0 (m - y0 + 1) (m - y0 + 1) 0 (y0 - 3) L k hv'3 hmv7 hsL hLb (Or.inr (Or.inl hmd2)) hcardL hy_dq hkl hklt hfu hfl with ⟨hu', hl', hge⟩
      exact Or.inr ⟨m - y0 + 1, 0, y0 - 3, m - y0 + 1, k, by clear * - hcmp hm_s; omega, by clear * -; omega, hexm, Or.inr (Or.inl hmd2), hkl, hklt, hu', hl', hge⟩
  · have hexm : (y0 - m + 1) % M = 1 := by
      have hd : M ∣ y0 - m := Nat.dvd_sub hMy0 hMm
      rcases hd with ⟨q1, hq1⟩; rw [hq1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hM2; omega)]
    have hmd1 : 0 = 0 ∧ y0 - m + 1 = y0 - m + 1 ∧ m ≤ y0 ∧ y0 - m + 1 = y0 - m + 1 ∧ m - 3 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d :=
      ⟨rfl, rfl, by clear * - hcmp; omega, rfl, rfl, hrm2, hLsum⟩
    rcases h2_a2_mdiv_run_at_p (c := c) hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
        v' y0 (y0 - m + 1) 0 (y0 - m + 1) (m - 3) L hv'3 hsL hLb hLM hcL
        (by clear * - hm_s; omega) (by clear * -; omega) hexm (Or.inl hmd1) hy_pm hy_dq with hsol | ⟨k, hkl, hklt, hfu, hfl⟩
    · exact Or.inl hsol
    · rcases h2_a2_mdiv_cg_extract hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s
          v' y0 (y0 - m + 1) 0 (y0 - m + 1) (m - 3) L k hv'3 hmv7 hsL hLb (Or.inl hmd1) hcardL hy_dq hkl hklt hfu hfl with ⟨hu', hl', hge⟩
      exact Or.inr ⟨0, y0 - m + 1, m - 3, y0 - m + 1, k, by clear * - hm_s; omega, by clear * -; omega, hexm, Or.inl hmd1, hkl, hklt, hu', hl', hge⟩

/-- Runs one `A2-1` operator (`y0`, `v'`, `L`) at `f2 = p` and extracts crossing-gap parameters if it doesn't solve. -/
private lemma h2_a2_mdiv_run_op {d p q s m r M : ℕ} {c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hm_s : m - 2 ≤ s)
    (hrm2 : (r - 2) * m + 2 * m = d) (hcard : r + c.card = p + q - 2)
    (hM2 : 2 ≤ M) (hMm : M ∣ m)
    (v' y0 : ℕ) (L : List ℕ)
    (hv'3 : 3 ≤ v') (hmv7 : 7 ≤ m + v') (hy0_2 : 2 ≤ y0) (hMy0 : M ∣ y0)
    (hsL : L.Pairwise (· ≤ ·)) (hLb : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v') (hLM : ∀ z ∈ L, M ∣ z)
    (hcL : c = v' ::ₘ y0 ::ₘ (L : Multiset ℕ)) (hLne : L ≠ [])
    (hLsum : L.sum + y0 + v' = d) (hcardL : (r - 2) + L.length = p + q - 6)
    (hy_pm : y0 + 3 ≤ (p - 1) * m) (hy_dq : y0 ≤ d - q) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (∃ (sb sc t ex k : ℕ),
      t ≤ s ∧ 1 ≤ ex ∧ ex % M = 1 ∧
      ((sb = 0 ∧ sc = ex ∧ m ≤ y0 ∧ ex = y0 - m + 1 ∧ t = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
       (sb = ex ∧ sc = 0 ∧ 3 ≤ y0 ∧ y0 ≤ m ∧ ex = m - y0 + 1 ∧ t = y0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + y0 + v' = d) ∨
       (sb = ex ∧ sc = 0 ∧ y0 = 2 ∧ 4 ≤ m ∧ ex = m - 3 ∧ t = 0 ∧ (r - 2) * m + 2 * m = d ∧ L.sum + 2 + v' = d)) ∧
      max 0 (p - 3 - L.length) ≤ k ∧ k < min (r - 2) (p - 3) ∧
      sc + maxSum L (p - 3 - (k + 1)) + v' - 1 < sb + (k + 1) * m + 1 ∧
      sb + k * m + m - 1 < sc + minSum L (p - 3 - k) + 1 ∧
      v' - 2 ≤ L[0]'(List.length_pos_of_ne_nil hLne)) := by
  by_cases hy2 : y0 = 2
  · exact h2_a2_mdiv_run_op_y2 hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
      v' y0 L hv'3 hmv7 hMy0 hsL hLb hLM hcL hLne hLsum hcardL hy_pm hy_dq hy2
  · exact h2_a2_mdiv_run_op_y3 hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
      v' y0 L hv'3 hmv7 (by clear * - hy0_2 hy2; omega) hMy0 hsL hLb hLM hcL hLne hLsum hcardL hy_pm hy_dq

/-- Extracts `L2[0] = c0` and `v + 3 ≤ (p - 1) * m ∧ v ≤ d - q` for Operator 2 of `h2_a2_mdiv`. -/
private lemma h2_a2_mdiv_op2_setup {d p q s m r v c0 v2 : ℕ} {c : Multiset ℕ} {Lc0 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hrm : r * m = d) (hc3 : 3 ≤ c.card) (hcard : r + c.card = p + q - 2)
    (hsc0 : Lc0.Pairwise (· ≤ ·)) (hLc0_ne : Lc0 ≠ []) (hLc0_len2 : 2 ≤ Lc0.length)
    (hL2_s : L2.Pairwise (· ≤ ·)) (hL2_eq : (Lc0 : Multiset ℕ) = v2 ::ₘ (L2 : Multiset ℕ))
    (hL2_ne : L2 ≠ []) (hL2_sub : ∀ z ∈ L2, z ∈ Lc0)
    (hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2) (hL2_sum : L2.sum + v + v2 = d)
    (hv2_ge : v - 2 ≤ v2)
    (hc0_def : c0 = Lc0[0]'(List.length_pos_of_ne_nil hLc0_ne))
    (hv2_def : v2 = Lc0[Lc0.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc0_ne) one_pos)) :
    L2[0]'(List.length_pos_of_ne_nil hL2_ne) = c0 ∧ v + 3 ≤ (p - 1) * m ∧ v ≤ d - q := by
  have hc0_mem : c0 ∈ Lc0 := hc0_def ▸ List.getElem_mem _
  have hL2_hd : L2[0]'(List.length_pos_of_ne_nil hL2_ne) = c0 := by
    have hc0_in_L2 : c0 ∈ L2 := by
      have hc0_ne_v2 : c0 ≠ v2 ∨ 2 ≤ (Lc0 : Multiset ℕ).count c0 := by
        by_cases h : c0 = v2
        · right
          have h1 : ∀ z ∈ Lc0, z = c0 := fun z hz => by
            rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
            have hle1 := list_getElem_mono_of_pairwise hsc0 (Nat.zero_le i) hi
            have hle2 := list_getElem_mono_of_pairwise hsc0 (by clear * - hi; omega : i ≤ Lc0.length - 1) (by clear * - hi; omega)
            clear * - hle1 hle2 hc0_def hv2_def h; omega
          have hrep : (Lc0 : Multiset ℕ) = Multiset.replicate Lc0.length c0 :=
            Multiset.eq_replicate.mpr ⟨by simp, fun z hz => h1 z (Multiset.mem_coe.mp hz)⟩
          rw [hrep, Multiset.count_replicate_self]; exact hLc0_len2
        · exact Or.inl h
      rcases hc0_ne_v2 with hne | hcnt
      · have hm : c0 ∈ v2 ::ₘ (L2 : Multiset ℕ) := hL2_eq ▸ Multiset.mem_coe.mpr hc0_mem
        rcases Multiset.mem_cons.mp hm with h | h; exact absurd h hne; exact Multiset.mem_coe.mp h
      · have h1 := congrArg (Multiset.count c0) hL2_eq
        simp only [Multiset.count_cons] at h1
        have : 1 ≤ (L2 : Multiset ℕ).count c0 := by clear * - h1 hcnt; split_ifs at h1 <;> omega
        exact Multiset.mem_coe.mp (Multiset.count_pos.mp this)
    rcases List.getElem_of_mem hc0_in_L2 with ⟨i, hi, hi_eq⟩
    have h1 := list_getElem_mono_of_pairwise hL2_s (Nat.zero_le i) hi
    have h2 : c0 ≤ L2[0]'(List.length_pos_of_ne_nil hL2_ne) := by
      rcases List.getElem_of_mem (hL2_sub _ (List.getElem_mem (List.length_pos_of_ne_nil hL2_ne))) with ⟨j, hj, hj_eq⟩
      have hle := list_getElem_mono_of_pairwise hsc0 (Nat.zero_le j) hj
      clear * - hle hc0_def hj_eq; omega
    clear * - h1 h2 hi_eq; omega
  have hv_pm_dq : v + 3 ≤ (p - 1) * m ∧ v ≤ d - q := by
    have hL2_ge2 : 2 ≤ L2.sum := by
      have h1 := list_length_mul_le_sum (L := L2) (a := 2) (fun z hz => (hL2_b z hz).1)
      have h2 : 1 ≤ L2.length := List.length_pos_of_ne_nil hL2_ne
      clear * - h1 h2; omega
    have h2v : 2 * v ≤ d := by clear * - hL2_ge2 hv2_ge hL2_sum; omega
    have h2q : 2 * q ≤ d - 1 := by clear * - hpqs hqp hs1; omega
    have h2p : r + 3 ≤ 2 * (p - 1) := by clear * - hcard hc3 hq4 hqp; omega
    have hpm2 : d + 3 * m ≤ 2 * ((p - 1) * m) := by
      have h0 := Nat.mul_le_mul_right m h2p
      have h1 : (r + 3) * m = d + 3 * m := by rw [Nat.add_mul, hrm]
      have h2 : 2 * (p - 1) * m = 2 * ((p - 1) * m) := by ring
      clear * - h0 h1 h2; omega
    clear * - h2v h2q hpm2 hm3; omega
  exact ⟨hL2_hd, hv_pm_dq.1, hv_pm_dq.2⟩

/-- Shape 3 of `h2_a2_mdiv`: `v = c0 + 2` and `v2 = c0` (so `L1 = [c0, ..., c0]`).
    Solved directly via Operator 1 at `f2 = q` (`k' = kq + 1` if `m ≤ c0`, `k' = kq` if `c0 ≤ m`). -/
private lemma h2_a2_mdiv_shape3 {d p q s m r v v2 c0 sb1 sc1 t1 ex1 k1 kc1 kq kcq : ℕ}
    {c : Multiset ℕ} {L1 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (_hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hc0_even : 2 ∣ c0) (hv2_3 : 3 ≤ v2)
    (hL1_sum : L1.sum + c0 + v = d)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hk1_lt : k1 < min (r - 2) (p - 3))
    (hfu1 : sc1 + maxSum L1 (p - 3 - (k1 + 1)) + v - 1 < sb1 + (k1 + 1) * m + 1)
    (hfl1 : sb1 + k1 * m + m - 1 < sc1 + minSum L1 (p - 3 - k1) + 1)
    (hkc1_def : kc1 = p - 3 - k1) (hkc1_1 : 1 ≤ kc1) (hkc1_le : kc1 ≤ L1.length)
    (hkq_def : kq = r - 2 - (k1 + 1)) (hkcq_def : kcq = L1.length - kc1 + 1) (hkq_kcq : kq + kcq = q - 3)
    (hv_eq : v = c0 + 2) (hv2_eq : v2 = c0)
    (hL1_le_v2 : ∀ z ∈ L1, z ≤ v2) (hc0_le_L1 : ∀ z ∈ L1, c0 ≤ z)
    (hsolve_op1_q : ∀ (k' : ℕ), k' ≤ r - 2 → k' ≤ q - 3 → q - 3 - k' ≤ L1.length →
      max (max (q - 1) (max (sb1 + 1) (sc1 + 1))) (max (sb1 + k' * m + 1) (sc1 + minSum L1 (q - 3 - k') + 1)) ≤
        min (q - 1 + (s - t1)) (min (sb1 + k' * m + m - 1) (sc1 + maxSum L1 (q - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hc0_4 : 4 ≤ c0 := by rcases hc0_even with ⟨a, ha⟩; clear * - ha hv2_3 hv2_eq; omega
  have hL1_rep : L1 = List.replicate L1.length c0 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun z hz => by
      have h1 := hL1_le_v2 z hz; have h2 := hc0_le_L1 z hz; clear * - h1 h2 hv2_eq; omega⟩
  have hmn_all : ∀ j ≤ L1.length, minSum L1 j = j * c0 := fun j hj => by
    conv_lhs => rw [hL1_rep]
    simp [minSum, List.take_replicate, min_eq_left hj, List.sum_replicate, smul_eq_mul]
  have hmx_all : ∀ j ≤ L1.length, maxSum L1 j = j * c0 := fun j hj => by
    conv_lhs => rw [hL1_rep]
    simp only [maxSum, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
    rw [show L1.length - (L1.length - j) = j by clear * - hj; omega]
  have hL1_s : L1.sum = L1.length * c0 := by
    conv_lhs => rw [hL1_rep]; simp [List.sum_replicate, smul_eq_mul]
  have hmn_p := hmn_all kc1 hkc1_le
  have hmx_p := hmx_all (kc1 - 1) (by clear * - hkc1_le; omega)
  rw [← hkc1_def, hmn_p] at hfl1
  rw [show p - 3 - (k1 + 1) = kc1 - 1 by clear * - hkc1_def hk1_lt; omega, hmx_p, hv_eq] at hfu1
  have h1m : (k1 + 1) * m = k1 * m + m := by ring
  have hkc1_mul : (kc1 - 1) * c0 + c0 = kc1 * c0 := by
    have h1 : (kc1 - 1) + 1 = kc1 := by clear * - hkc1_1; omega
    calc (kc1 - 1) * c0 + c0 = ((kc1 - 1) + 1) * c0 := by ring
      _ = kc1 * c0 := by rw [h1]
  have heq : sb1 + (k1 + 1) * m = sc1 + kc1 * c0 + 1 := by clear * - hfl1 hfu1 h1m hkc1_mul; omega
  have hmul_b : (k1 + 1) * m + (kq + 1) * m = (r - 2) * m + m := by
    have h1 : (k1 + 1) + (kq + 1) = (r - 2) + 1 := by clear * - hkq_def hk1_lt; omega
    calc (k1 + 1) * m + (kq + 1) * m = ((k1 + 1) + (kq + 1)) * m := by ring
      _ = ((r - 2) + 1) * m := by rw [h1]
      _ = (r - 2) * m + m := by ring
  have hmul_c : kc1 * c0 + (kcq - 1) * c0 = L1.length * c0 := by
    rw [← Nat.add_mul]; congr 1; clear * - hkcq_def hkc1_le; omega
  rw [hv_eq] at hL1_sum
  have h4k1 : 4 * (k1 + 1) ≤ (k1 + 1) * m := by nlinarith only [hm4]
  have h4kc1 : 4 * kc1 ≤ kc1 * c0 := by nlinarith only [hc0_4]
  rcases hmd1 with ⟨hsb, hsc, hmc0, hex, ht, _, _⟩ | ⟨hsb, hsc, _, hc0m, hex, ht, _, _⟩ | ⟨_, _, hc02, _, _, _, _, _⟩
  · have h4kq : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
    have h4kcq : 4 * (kcq - 1) ≤ (kcq - 1) * c0 := by nlinarith only [hc0_4]
    have hmn_q := hmn_all (kcq - 1) (by clear * - hkcq_def hkc1_le; omega)
    have hmx_q := hmx_all (kcq - 1) (by clear * - hkcq_def hkc1_le; omega)
    rw [hsb, hsc, hex] at heq
    have hBC : (kq + 1) * m = (c0 - m + 1) + (kcq - 1) * c0 + m - 1 := by
      clear * - heq hmul_b hmul_c hL1_s hL1_sum hrm2 hmc0 hm4; omega
    have hq_le_B : q - 1 ≤ (kq + 1) * m + 1 := by
      clear * - hBC h4kq h4kcq hkq_kcq hkcq_def hkc1_le hmc0 hm4 hc0_4 hq4; omega
    have hB_le_s : (kq + 1) * m + 1 ≤ q - 1 + (s - (m - 3)) := by
      clear * - heq hmul_b hrm2 hpqs hmc0 hm4 h4k1 h4kc1 hkc1_def hk1_lt hq4 hqp; omega
    exact hsolve_op1_q (kq + 1) (by clear * - hkq_def hk1_lt; omega)
      (by clear * - hkq_kcq hkcq_def hkc1_le; omega) (by clear * - hkq_kcq hkcq_def hkc1_le; omega) (by
      rw [show q - 3 - (kq + 1) = kcq - 1 by clear * - hkq_kcq hkcq_def hkc1_le; omega, hmn_q, hmx_q, hv_eq, hsb, hsc, hex, ht]
      clear * - hBC hq_le_B hB_le_s hmc0 hm4 hc0_4; omega)
  · have hkq_step : (kq + 1) * m = kq * m + m := by ring
    have hkcq_step : kcq * c0 = (kcq - 1) * c0 + c0 := by
      have h1 : (kcq - 1) + 1 = kcq := by clear * - hkcq_def hkc1_le; omega
      calc kcq * c0 = ((kcq - 1) + 1) * c0 := by rw [h1]
        _ = (kcq - 1) * c0 + c0 := by ring
    have h4kq : 4 * kq ≤ kq * m := by nlinarith only [hm4]
    have h4kcq : 4 * kcq ≤ kcq * c0 := by nlinarith only [hc0_4]
    have hmn_q := hmn_all kcq (by clear * - hkcq_def hkc1_1 hkc1_le; omega)
    have hmx_q := hmx_all kcq (by clear * - hkcq_def hkc1_1 hkc1_le; omega)
    rw [hsb, hsc, hex] at heq
    have hBC : (m - c0 + 1) + kq * m + c0 = kcq * c0 + 3 := by
      clear * - heq hmul_b hmul_c hkq_step hkcq_step hL1_s hL1_sum hrm2 hc0m hm4 hc0_4; omega
    have hq_le_C : q - 1 ≤ kcq * c0 + 1 := by
      clear * - hBC h4kq h4kcq hkq_kcq hc0m hm4 hc0_4 hq4; omega
    have hC_le_s : kcq * c0 + 1 ≤ q - 1 + (s - (c0 - 3)) := by
      clear * - heq hmul_c hkcq_step hL1_s hL1_sum hpqs hc0m hm4 hc0_4 h4k1 h4kc1 hkc1_def hk1_lt hq4 hqp; omega
    exact hsolve_op1_q kq (by clear * - hkq_def hk1_lt; omega)
      (by clear * - hkq_kcq; omega) (by clear * - hkq_kcq hkcq_def hkc1_1 hkc1_le; omega) (by
      rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega, hmn_q, hmx_q, hv_eq, hsb, hsc, hex, ht]
      clear * - hBC hq_le_C hC_le_s hc0m hm4 hc0_4; omega)
  · clear * - hc02 hc0_4; omega

/-- Dispatches `h2_a2_mdiv` after both Operator 1 and Operator 2 hit crossing gaps. -/
private lemma h2_a2_mdiv_dispatch {d p q s m r M v c0 v2 sb1 sc1 t1 ex1 k1 sb2 sc2 t2 ex2 k2 : ℕ}
    {c : Multiset ℕ} {Lc0 L1 L2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hM2 : 2 ≤ M) (hMm : M ∣ m) (hMv : M ∣ v)
    (hsc0 : Lc0.Pairwise (· ≤ ·)) (hLc0_le : ∀ z ∈ Lc0, z ≤ v) (hLc0_M : ∀ z ∈ Lc0, M ∣ z)
    (hc0_mem : c0 ∈ Lc0) (hc0_lt_v : c0 < v) (hc0_ge2 : 2 ≤ c0) (hv3 : 3 ≤ v)
    (hv2_mem : v2 ∈ Lc0) (hv2_ge : v - 2 ≤ v2) (hv2_3 : 3 ≤ v2)
    (hL1_s : L1.Pairwise (· ≤ ·)) (hL1_eq : (Lc0 : Multiset ℕ) = c0 ::ₘ (L1 : Multiset ℕ))
    (hL1_sub : ∀ z ∈ L1, z ∈ Lc0) (hL1_ne : L1 ≠ []) (hL1_b : ∀ z ∈ L1, 2 ≤ z ∧ z ≤ v)
    (hL1_M : ∀ z ∈ L1, M ∣ z) (hc_eq1 : c = v ::ₘ c0 ::ₘ (L1 : Multiset ℕ))
    (hL1_sum : L1.sum + c0 + v = d) (hcard1 : (r - 2) + L1.length = p + q - 6)
    (hL1_ge_all : ∀ z ∈ L1, v - 2 ≤ z)
    (hL2_s : L2.Pairwise (· ≤ ·)) (hL2_eq : (Lc0 : Multiset ℕ) = v2 ::ₘ (L2 : Multiset ℕ))
    (hL2_sub : ∀ z ∈ L2, z ∈ Lc0) (hL2_ne : L2 ≠ []) (hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2)
    (hL2_M : ∀ z ∈ L2, M ∣ z) (hc_eq2 : c = v2 ::ₘ v ::ₘ (L2 : Multiset ℕ))
    (hL2_sum : L2.sum + v + v2 = d) (hcard2 : (r - 2) + L2.length = p + q - 6)
    (ht1_s : t1 ≤ s) (hex1_pos : 1 ≤ ex1) (hex1_mod : ex1 % M = 1)
    (hmd1 :
      (sb1 = 0 ∧ sc1 = ex1 ∧ m ≤ c0 ∧ ex1 = c0 - m + 1 ∧ t1 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ 3 ≤ c0 ∧ c0 ≤ m ∧ ex1 = m - c0 + 1 ∧ t1 = c0 - 3 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + c0 + v = d) ∨
      (sb1 = ex1 ∧ sc1 = 0 ∧ c0 = 2 ∧ 4 ≤ m ∧ ex1 = m - 3 ∧ t1 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L1.sum + 2 + v = d))
    (hk1_lo : p - 3 - L1.length ≤ k1) (hk1_lt : k1 < min (r - 2) (p - 3))
    (hfu1 : sc1 + maxSum L1 (p - 3 - (k1 + 1)) + v - 1 < sb1 + (k1 + 1) * m + 1)
    (hfl1 : sb1 + k1 * m + m - 1 < sc1 + minSum L1 (p - 3 - k1) + 1)
    (ht2_s : t2 ≤ s) (hex2_pos : 1 ≤ ex2) (hex2_mod : ex2 % M = 1)
    (hmd2_raw :
      (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ v = 2 ∧ 4 ≤ m ∧ ex2 = m - 3 ∧ t2 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + 2 + v2 = d))
    (hk2_lo : p - 3 - L2.length ≤ k2) (hk2_lt : k2 < min (r - 2) (p - 3))
    (hfu2 : sc2 + maxSum L2 (p - 3 - (k2 + 1)) + v2 - 1 < sb2 + (k2 + 1) * m + 1)
    (hfl2 : sb2 + k2 * m + m - 1 < sc2 + minSum L2 (p - 3 - k2) + 1)
    (hv2_le_c0 : v2 - 2 ≤ c0)
    (hc0_le_Lc0 : ∀ z ∈ Lc0, c0 ≤ z) (hLc0_le_v2 : ∀ z ∈ Lc0, z ≤ v2) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hmd2 :
      (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
      (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) := by
    rcases hmd2_raw with h | h | ⟨_, _, hv2', _, _, _, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · clear * - hv2' hv3; omega
  have hv2_le_v : v2 ≤ v := hLc0_le v2 hv2_mem
  have hM_eq2 : M = 2 := by
    by_contra hne
    have hM3 : 3 ≤ M := by clear * - hM2 hne; omega
    have hv2_eq : v2 = v := by
      have hd := Nat.dvd_sub hMv (hLc0_M v2 hv2_mem)
      by_contra hne2; have := Nat.le_of_dvd (by clear * - hv2_le_v hne2; omega) hd; clear * - this hM3 hv2_ge; omega
    have hd2 := Nat.dvd_sub hMv (hLc0_M c0 hc0_mem)
    have := Nat.le_of_dvd (by clear * - hc0_lt_v; omega) hd2; clear * - this hM3 hv2_eq hv2_le_c0; omega
  have hm_even : 2 ∣ m := hM_eq2 ▸ hMm
  have hc0_even : 2 ∣ c0 := hM_eq2 ▸ hLc0_M c0 hc0_mem
  have hv_even : 2 ∣ v := hM_eq2 ▸ hMv
  have hv2_even : 2 ∣ v2 := hM_eq2 ▸ hLc0_M v2 hv2_mem
  have hm4 : 4 ≤ m := by rcases hm_even with ⟨qm, hqm⟩; clear * - hqm hm3; omega
  have hv_cases : (v = c0 + 4 ∧ v2 = c0 + 2) ∨ (v = c0 + 2 ∧ v2 = c0 + 2) ∨ (v = c0 + 2 ∧ v2 = c0) := by
    rcases hc0_even with ⟨a, ha⟩; rcases hv_even with ⟨b, hb⟩; rcases hv2_even with ⟨e, he⟩
    clear * - ha hb he hc0_lt_v hv2_le_v hv2_ge hv2_le_c0; omega
  set kc1 := p - 3 - k1
  have hkc1_1 : 1 ≤ kc1 := by clear * - hk1_lt; dsimp only [kc1]; omega
  have hkc1_le : kc1 ≤ L1.length := by clear * - hk1_lo; dsimp only [kc1]; omega
  have h1m : (k1 + 1) * m = k1 * m + m := by ring
  set kq := r - 2 - (k1 + 1)
  set kcq := L1.length - kc1 + 1
  have hkq_kcq : kq + kcq = q - 3 := by
    clear * - hcard1 hk1_lt hkc1_le hq4 hqp; dsimp only [kq, kcq, kc1] at hkc1_le ⊢; omega
  have hsolve_op1_q : ∀ (k' : ℕ), k' ≤ r - 2 → k' ≤ q - 3 → q - 3 - k' ≤ L1.length →
      max (max (q - 1) (max (sb1 + 1) (sc1 + 1))) (max (sb1 + k' * m + 1) (sc1 + minSum L1 (q - 3 - k') + 1)) ≤
        min (q - 1 + (s - t1)) (min (sb1 + k' * m + m - 1) (sc1 + maxSum L1 (q - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := fun k' h1 h2 h3 hov => by
    rcases h2_a2_mdiv_solve_at_k (f1 := p) (f2 := q) (by clear * - hq4 hqp; omega) hq4 hs1 hpqs hM2 hm3 hr3 hv3 hMm
      hL1_s hL1_b hL1_M ht1_s hex1_pos hex1_mod hmd1 (by clear * - hcard1 hq4 hqp; omega) h1 h2 h3 hov with ⟨X, Y, Z, hX, hY, hZ, hXYZ, htr⟩
    exact ⟨X, Y, Z, hX, hY, by rw [hZ, ← hc_eq1], hXYZ, htr⟩
  have hsolve_op2 : ∀ (f1 f2 k' : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ r - 2 → k' ≤ f2 - 3 → f2 - 3 - k' ≤ L2.length →
      max (max (f2 - 1) (max (sb2 + 1) (sc2 + 1))) (max (sb2 + k' * m + 1) (sc2 + minSum L2 (f2 - 3 - k') + 1)) ≤
        min (f2 - 1 + (s - t2)) (min (sb2 + k' * m + m - 1) (sc2 + maxSum L2 (f2 - 3 - k') + v2 - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := fun f1 f2 k' hf1 hf2 hfsum hord h1 h2 h3 hov => by
    have hmd2' : (sb2 = 0 ∧ sc2 = ex2 ∧ m ≤ v ∧ ex2 = v - m + 1 ∧ t2 = m - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
        (sb2 = ex2 ∧ sc2 = 0 ∧ 3 ≤ v ∧ v ≤ m ∧ ex2 = m - v + 1 ∧ t2 = v - 3 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + v + v2 = d) ∨
        (sb2 = ex2 ∧ sc2 = 0 ∧ v = 2 ∧ 4 ≤ m ∧ ex2 = m - 3 ∧ t2 = 0 ∧ (r - 2) * m + 2 * m = d ∧ L2.sum + 2 + v2 = d) := by
      rcases hmd2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    rcases h2_a2_mdiv_solve_at_k (f1 := f1) (f2 := f2) hf1 hf2 hs1 hfsum hM2 hm3 hr3 hv2_3 hMm
      hL2_s hL2_b hL2_M ht2_s hex2_pos hex2_mod hmd2' (by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard2 hq4 hqp <;> omega) h1 h2 h3 hov with ⟨X, Y, Z, hX, hY, hZ, hXYZ, htr⟩
    refine ⟨X, Y, Z, ?_, hY, by rw [hZ, ← hc_eq2], hXYZ, htr⟩
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hX
    · rw [hX, Multiset.cons_swap]
  rcases hv_cases with ⟨hv_eq, hv2_eq⟩ | ⟨hv_eq, hv2_eq⟩ | ⟨hv_eq, hv2_eq⟩
  · exact h2_a2_mdiv_shape1 hq4 hqp hs1 hpqs hm3 hm4 hr3 hm_s hm_even hc0_even hc0_ge2 hv3 hv2_3
      hsc0 hL1_s hL2_s hL2_b (fun z hz => hLc0_le_v2 z (hL1_sub z hz)) hL1_eq hL2_eq hL1_ne hL2_ne hL1_sum hL2_sum hcard1 hcard2
      hL1_ge_all hmd1 hmd2 hk1_lo hk1_lt hfu1 hfl1 hk2_lo hk2_lt hfu2 hfl2 rfl hkc1_1 hkc1_le h1m rfl rfl hkq_kcq hv_eq hv2_eq hsolve_op1_q
  · exact h2_a2_mdiv_shape2 hq4 hqp hs1 hpqs hm3 hm4 hr3 hm_s hrm2 hM2 hMm hM_eq2 hm_even hc0_even hc0_ge2 hv3 hv2_3
      hL1_s hL1_b hL1_M hL2_s hL2_b hL2_M (fun z hz => hc0_le_Lc0 z (hL2_sub z hz)) hc_eq1 hc_eq2 hL1_ne hL2_ne hL1_sum hL2_sum hcard1 hcard2
      hL1_ge_all hex1_mod hmd1 hmd2 hk1_lo hk1_lt hfu1 hfl1 rfl hkc1_1 hkc1_le h1m rfl rfl hkq_kcq hv_eq hv2_eq hsolve_op1_q hsolve_op2
  · exact h2_a2_mdiv_shape3 hq4 hqp hs1 hpqs hm4 hm_s hrm2 hc0_even hv2_3 hL1_sum hmd1 hk1_lt hfu1 hfl1
      rfl hkc1_1 hkc1_le rfl rfl hkq_kcq hv_eq hv2_eq (fun z hz => hLc0_le_v2 z (hL1_sub z hz)) (fun z hz => hc0_le_Lc0 z (hL1_sub z hz)) hsolve_op1_q

/-- Complete proof of `A2-1` (`M ∣ all` of `b + c`, where `b = m^r`, `c` non-constant, `2 ≤ r3(c)`).
    Uses only TWO operators (`y0 = c[0]` via `opWW(2, m)` / `opWB(min m c[0], max m c[0])`,
    and `y0 = c[-1]` via `opWB(min m v, max m v)`)! -/
private lemma h2_a2_mdiv {d p q s m r M : ℕ} {c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d)
    (hc2 : ∀ y ∈ c, 2 ≤ y) (hcs : c.sum = d) (hc3 : 3 ≤ c.card)
    (hc_r3 : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hc_nc : ∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂)
    (hcard : r + c.card = p + q - 2)
    (hM2 : 2 ≤ M) (hMm : M ∣ m) (hMc : ∀ y ∈ c, M ∣ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate r m ∧
      fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hm_s : m - 2 ≤ s := h2_a2_m_sub_two_le_s hs1 hpqs hm3 hr3 hrm hc2 hcs hc_r3 hcard
  have hrm2 : (r - 2) * m + 2 * m = d := by
    have : (r - 2) + 2 = r := by omega
    calc (r - 2) * m + 2 * m = ((r - 2) + 2) * m := by ring
      _ = r * m := by rw [this]
      _ = d := hrm
  -- Sort c ascending as c0 :: L1 ++ [v] (c0 < v, L1 ≠ []).
  rcases h2_sorted_max_decomp (m := c) (by omega) hc2 with ⟨v, Lc0, hsc0, hc_eq, hLc0_ne, hLc0_le⟩
  have hLc0_len2 : 2 ≤ Lc0.length := by
    have := congrArg Multiset.card hc_eq; simp only [Multiset.card_cons, Multiset.coe_card] at this; omega
  have hLc0_M : ∀ z ∈ Lc0, M ∣ z := fun z hz => hMc z (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hz))
  have hMv : M ∣ v := hMc v (hc_eq ▸ Multiset.mem_cons_self v _)
  set c0 := Lc0[0]'(List.length_pos_of_ne_nil hLc0_ne)
  have hc0_mem : c0 ∈ Lc0 := List.getElem_mem _
  have hc0_lt_v : c0 < v := by
    rcases hc_nc with ⟨u, hu, t, ht, hut⟩
    have htv : t ≤ v := by
      rw [hc_eq] at ht; rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
      exact hLc0_le t (Multiset.mem_coe.mp ht')
    rw [hc_eq] at hu; rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
    rcases List.getElem_of_mem (Multiset.mem_coe.mp hu') with ⟨i, hi, rfl⟩
    have := list_getElem_mono_of_pairwise hsc0 (Nat.zero_le i) hi; omega
  have hc0_ge2 : 2 ≤ c0 := hc2 c0 (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hc0_mem))
  have hv3 : 3 ≤ v := by omega
  rcases h2_sorted_erase hsc0 hc0_mem with ⟨L1, hL1_s, hL1_eq, hL1_len, _, hL1_sub⟩
  have hL1_ne : L1 ≠ [] := by intro h; rw [h, List.length_nil] at hL1_len; omega
  have hL1_b : ∀ z ∈ L1, 2 ≤ z ∧ z ≤ v := fun z hz =>
    ⟨hc2 z (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (hL1_sub z hz))), hLc0_le z (hL1_sub z hz)⟩
  have hL1_M : ∀ z ∈ L1, M ∣ z := fun z hz => hLc0_M z (hL1_sub z hz)
  have hc_eq1 : c = v ::ₘ c0 ::ₘ (L1 : Multiset ℕ) := by rw [hc_eq, hL1_eq]
  have hL1_sum : L1.sum + c0 + v = d := by
    have := congrArg Multiset.sum hc_eq1; simp only [Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hcard1 : (r - 2) + L1.length = p + q - 6 := by
    have := congrArg Multiset.card hc_eq1; simp only [Multiset.card_cons, Multiset.coe_card] at this; omega
  have h3c0_le : 3 * c0 ≤ d := by
    have hL1_ge : ∀ z ∈ L1, c0 ≤ z := fun z hz => by
      rcases List.getElem_of_mem (hL1_sub z hz) with ⟨i, hi, rfl⟩
      exact list_getElem_mono_of_pairwise hsc0 (Nat.zero_le i) hi
    have hsum1 : L1.length * c0 ≤ L1.sum := list_length_mul_le_sum hL1_ge
    have h1 : 1 * c0 ≤ L1.length * c0 := Nat.mul_le_mul_right c0 (by omega)
    omega
  have hmv7_1 : 7 ≤ m + v := by
    by_cases hm4' : 4 ≤ m
    · clear * - hm4' hv3; omega
    · have hm_eq3 : m = 3 := by clear * - hm3 hm4'; omega
      have hM_eq3 : M = 3 := by
        have hle := Nat.le_of_dvd (by decide) (hm_eq3 ▸ hMm)
        have hne2 : M ≠ 2 := fun h2 => by rw [h2, hm_eq3] at hMm; exact absurd hMm (by decide)
        clear * - hle hM2 hne2; omega
      have hc0_3 : 3 ≤ c0 := Nat.le_of_dvd (by clear * - hc0_ge2; omega) (hM_eq3 ▸ hLc0_M c0 hc0_mem)
      have hv_6 : 6 ≤ v := by rcases (hM_eq3 ▸ hMv) with ⟨qv, hqv⟩; clear * - hqv hc0_3 hc0_lt_v; omega
      clear * - hm_eq3 hv_6; omega
  have hy0_pm : c0 + 3 ≤ (p - 1) * m := by
    have h2p : r + 3 ≤ 2 * (p - 1) := by clear * - hcard hc3 hq4 hqp; omega
    have h1 : (r + 3) * m ≤ 2 * (p - 1) * m := Nat.mul_le_mul_right m h2p
    have h2 : 2 * (p - 1) * m = 2 * ((p - 1) * m) := by ring
    have h3 : (r + 3) * m = d + 3 * m := by rw [Nat.add_mul, hrm]
    clear * - h1 h2 h3 h3c0_le hm3; omega
  have hy0_dq : c0 ≤ d - q := by
    have : 2 * q ≤ d - 1 := by clear * - hpqs hqp hs1; omega
    clear * - this h3c0_le; omega
  have hop1_cg := h2_a2_mdiv_run_op hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
    v c0 L1 hv3 hmv7_1 hc0_ge2 (hLc0_M c0 hc0_mem) hL1_s hL1_b hL1_M hc_eq1 hL1_ne hL1_sum hcard1 hy0_pm hy0_dq
  rcases hop1_cg with hsol | ⟨sb1, sc1, t1, ex1, k1, ht1_s, hex1_pos, hex1_mod, hmd1, hk1_lo, hk1_lt, hfu1, hfl1, hL1_ge⟩
  · exact hsol
  -- Operator 1 hit crossing gap ⇒ v - 2 ≤ L1[0] ≤ L1[-1] ≤ v!
  -- Now set up Operator 2 (y0 = v, v2 = Lc0[-1], L2 = Lc0.erase v2)!
  set v2 := Lc0[Lc0.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc0_ne) one_pos)
  have hv2_mem : v2 ∈ Lc0 := List.getElem_mem _
  rcases h2_sorted_erase hsc0 hv2_mem with ⟨L2, hL2_s, hL2_eq, hL2_len, _, hL2_sub⟩
  have hL2_ne : L2 ≠ [] := by intro h; rw [h, List.length_nil] at hL2_len; omega
  have hL2_b : ∀ z ∈ L2, 2 ≤ z ∧ z ≤ v2 := fun z hz => by
    refine ⟨hc2 z (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (hL2_sub z hz))), ?_⟩
    rcases List.getElem_of_mem (hL2_sub z hz) with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsc0 (by omega : i ≤ Lc0.length - 1) (by omega)
  have hL2_M : ∀ z ∈ L2, M ∣ z := fun z hz => hLc0_M z (hL2_sub z hz)
  have hc_eq2 : c = v2 ::ₘ v ::ₘ (L2 : Multiset ℕ) := by rw [hc_eq, hL2_eq, Multiset.cons_swap]
  have hL2_sum : L2.sum + v + v2 = d := by
    have := congrArg Multiset.sum hc_eq2; simp only [Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hcard2 : (r - 2) + L2.length = p + q - 6 := by
    have := congrArg Multiset.card hc_eq2; simp only [Multiset.card_cons, Multiset.coe_card] at this; omega
  have hL1_ge_all : ∀ z ∈ L1, v - 2 ≤ z := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    exact le_trans hL1_ge (list_getElem_mono_of_pairwise hL1_s (Nat.zero_le i) hi)
  have hv2_ge : v - 2 ≤ v2 := by
    have h1 : L1[0]'(List.length_pos_of_ne_nil hL1_ne) ∈ Lc0 := hL1_sub _ (List.getElem_mem _)
    rcases List.getElem_of_mem h1 with ⟨i, hi, heq⟩
    have := list_getElem_mono_of_pairwise hsc0 (by omega : i ≤ Lc0.length - 1) (by omega)
    omega
  have hv2_3 : 3 ≤ v2 := by
    by_contra hlt; have hv2_2 : v2 = 2 := by have := hc2 v2 (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hv2_mem)); omega
    have hfilt : (Lc0 : Multiset ℕ).filter (3 ≤ ·) = 0 := by
      rw [Multiset.filter_eq_nil]; intro z hz
      rcases List.getElem_of_mem (Multiset.mem_coe.mp hz) with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hsc0 (by omega : i ≤ Lc0.length - 1) (by omega); omega
    rw [hc_eq, Multiset.filter_cons, if_pos hv3, hfilt] at hc_r3; simp at hc_r3
  rcases h2_a2_mdiv_op2_setup hq4 hqp hs1 hpqs hm3 hrm hc3 hcard
      hsc0 hLc0_ne hLc0_len2 hL2_s hL2_eq hL2_ne hL2_sub hL2_b hL2_sum hv2_ge rfl rfl with
    ⟨hL2_hd, hv_pm_dq1, hv_pm_dq2⟩
  have hv_pm_dq : v + 3 ≤ (p - 1) * m ∧ v ≤ d - q := ⟨hv_pm_dq1, hv_pm_dq2⟩
  have hmv7_2 : 7 ≤ m + v2 := by
    by_cases hm4' : 4 ≤ m
    · clear * - hm4' hv2_3; omega
    · have hm_eq3 : m = 3 := by clear * - hm3 hm4'; omega
      have hM_eq3 : M = 3 := by
        have hle := Nat.le_of_dvd (by decide) (hm_eq3 ▸ hMm)
        have hne2 : M ≠ 2 := fun h2 => by rw [h2, hm_eq3] at hMm; exact absurd hMm (by decide)
        clear * - hle hM2 hne2; omega
      have hc0_3 : 3 ≤ c0 := Nat.le_of_dvd (by clear * - hc0_ge2; omega) (hM_eq3 ▸ hLc0_M c0 hc0_mem)
      have hv_6 : 6 ≤ v := by rcases (hM_eq3 ▸ hMv) with ⟨qv, hqv⟩; clear * - hqv hc0_3 hc0_lt_v; omega
      have hv2_6 : 6 ≤ v2 := by rcases (hM_eq3 ▸ hLc0_M v2 hv2_mem) with ⟨qv2, hqv2⟩; clear * - hqv2 hv_6 hv2_ge; omega
      clear * - hm_eq3 hv2_6; omega
  have hop2_cg := h2_a2_mdiv_run_op hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcard hM2 hMm
    v2 v L2 hv2_3 hmv7_2 (by clear * - hv3; omega) hMv hL2_s hL2_b hL2_M hc_eq2 hL2_ne hL2_sum hcard2 hv_pm_dq.1 hv_pm_dq.2
  rcases hop2_cg with hsol | ⟨sb2, sc2, t2, ex2, k2, ht2_s, hex2_pos, hex2_mod, hmd2_raw, hk2_lo, hk2_lt, hfu2, hfl2, hv2_le_hd⟩
  · exact hsol
  have hv2_le_c0 : v2 - 2 ≤ c0 := by rw [hL2_hd] at hv2_le_hd; exact hv2_le_hd
  have hc0_le_Lc0 : ∀ z ∈ Lc0, c0 ≤ z := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsc0 (Nat.zero_le i) hi
  have hLc0_le_v2 : ∀ z ∈ Lc0, z ≤ v2 := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsc0 (by clear * - hi; omega : i ≤ Lc0.length - 1) (by clear * - hi; omega)
  exact h2_a2_mdiv_dispatch hq4 hqp hs1 hpqs hm3 hr3 hm_s hrm2 hM2 hMm hMv
    hsc0 hLc0_le hLc0_M hc0_mem hc0_lt_v hc0_ge2 hv3 hv2_mem hv2_ge hv2_3
    hL1_s hL1_eq hL1_sub hL1_ne hL1_b hL1_M hc_eq1 hL1_sum hcard1 hL1_ge_all
    hL2_s hL2_eq hL2_sub hL2_ne hL2_b hL2_M hc_eq2 hL2_sum hcard2
    ht1_s hex1_pos hex1_mod hmd1 hk1_lo hk1_lt hfu1 hfl1
    ht2_s hex2_pos hex2_mod hmd2_raw hk2_lo hk2_lt hfu2 hfl2
    hv2_le_c0 hc0_le_Lc0 hLc0_le_v2


-- -------------------------------------------------------------------------
-- Section 3b: A2-3 (|C| = 3, ¬ (M | all), any spread ≥ 1)
-- -------------------------------------------------------------------------

private lemma h2_r1_h2_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro d _hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb_r3 hc_r3 _hne ⟨m, hm_all⟩ hc_nc ⟨M, hM2, hMb, hMc⟩
  rcases h2_decomp_a ha ha3 hra2 h2a h3a with ⟨p, q, s, hq4, hqp, hs1, hpqs, ha_eq⟩
  have hb_rep : b = Multiset.replicate b.card m := Multiset.eq_replicate.mpr ⟨rfl, hm_all⟩
  have hm3 : 3 ≤ m := by
    have hne_f : b.filter (3 ≤ ·) ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hb_r3; omega
    rcases Multiset.exists_mem_of_ne_zero hne_f with ⟨u, hu⟩
    have h1 := Multiset.mem_filter.mp hu; rw [← hm_all u h1.1]; exact h1.2
  have hrm : b.card * m = d := by
    have := congrArg Multiset.sum hb_rep; rw [hb.2.1] at this; simpa [Multiset.sum_replicate, smul_eq_mul] using this.symm
  have ha_card : a.card = s + 2 := by
    have := congrArg Multiset.card ha_eq; simp only [Multiset.card_cons, Multiset.card_replicate] at this; omega
  have hc2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hpos := hc.1 y hy; have hne1 : y ≠ 1 := fun h => h1c (h ▸ hy); omega
  have hm_mem : m ∈ b := by
    rw [hb_rep]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  exact h2_real_cast rfl ha_eq.symm hb_rep.symm rfl
    (h2_a2_mdiv hq4 hqp hs1 hpqs hm3 hb3 hrm hc2 hc.2.1 hc3 hc_r3 hc_nc (by omega) hM2 (hMb m hm_mem) hMc)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2.h2_r1_h2_main
