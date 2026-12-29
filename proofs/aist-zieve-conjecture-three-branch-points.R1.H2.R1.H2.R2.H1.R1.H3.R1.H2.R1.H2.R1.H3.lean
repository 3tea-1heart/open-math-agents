import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

-- Proof of H3.R1.H2.R1.H2.R1.H3 (constant-b |c|>=4 coprime cf2 branch)
-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3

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

/-- `glue_2edge_r1_opA`: glues two `HasR1Edge` constellations and applies `lift_opA_iter t`
    at the merged `(w₁ + w₂, v₁ + v₂)` vertex (`s ↦ s₁ + s₂ + t`, `w ↦ w₁ + w₂ + t`, `v ↦ v₁ + v₂ + t`). -/
private lemma glue_2edge_r1_opA (t : ℕ) {d₁ d₂ p q w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasR1Edge d₁ p (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + t)),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q) + t) 1 ∧
      fullCycleType y = (w₁ + w₂ + t) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂ + t) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  set i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  set i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  set x0 := permSum x₁ x₂
  set y0 := permSum y₁ y₂ * swap i₁ i₂
  set z0 := swap i₁ i₂ * permSum z₁ z₂
  have hxyz0 : x0 * y0 * z0 = 1 := by
    calc x0 * y0 * z0 = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by
          dsimp only [x0, y0, z0]; group
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by simp [← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr0 : Transitive x0 y0 z0 := glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx0 : fullCycleType x0 = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 := by
    rw [show x0 = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; ac_rfl
  have hns_y := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hns_z := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy0 : fullCycleType y0 = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hns_y
    rw [permSum_fullCycleType, hfy₁, hfy₂, permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂] at hm
    exact add_right_cancel (b := {w₁, w₂}) (by
      dsimp only [y0]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢; rw [hm]; ac_rfl)
  have hfz0 : fullCycleType z0 = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁ z₂) hns_z
    rw [permSum_fullCycleType, hfz₁, hfz₂, permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂] at hm
    exact add_right_cancel (b := {v₁, v₂}) (by
      dsimp only [z0]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢; rw [hm]; ac_rfl)
  have hy0_u : oL y0 i₁ = w₁ + w₂ := by
    have horb := orbSet_mul_swap_left (permSum y₁ y₂) hns_y
    rw [oL, horb, Finset.card_union_of_disjoint]
    · exact congrArg₂ (· + ·) ((permSum_oL_inl y₁ y₂ u₁).trans hyu₁) ((permSum_oL_inr y₁ y₂ u₂).trans hyu₂)
    · rw [Finset.disjoint_left]; intro e he1 he2
      exact hns_y ((mem_orbSet.mp he1).trans (mem_orbSet.mp he2).symm)
  have hz0_u : oL z0 i₁ = v₁ + v₂ := by
    have hz0_inv : z0⁻¹ = permSum z₁⁻¹ z₂⁻¹ * swap i₁ i₂ := by
      simp [z0, mul_inv_rev, permSum_inv]
    rw [← oL_inv, hz0_inv]
    have hns_zi : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ := permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ u₁ u₂
    have horb := orbSet_mul_swap_left (permSum z₁⁻¹ z₂⁻¹) hns_zi
    rw [oL, horb, Finset.card_union_of_disjoint]
    · have h1 : oL (permSum z₁⁻¹ z₂⁻¹) i₁ = v₁ := by rw [permSum_oL_inl, oL_inv, hzu₁]
      have h2 : oL (permSum z₁⁻¹ z₂⁻¹) i₂ = v₂ := by rw [permSum_oL_inr, oL_inv, hzu₂]
      exact congrArg₂ (· + ·) h1 h2
    · rw [Finset.disjoint_left]; intro e he1 he2
      exact hns_zi ((mem_orbSet.mp he1).trans (mem_orbSet.mp he2).symm)
  rcases lift_opA_iter t i₁ hxyz0 htr0 hfx0 hfy0 hfz0 hy0_u hz0_u with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  refine ⟨x', y', z', ?_, hfy', hfz', hxyz', htr'⟩
  rw [hfx', Multiset.replicate_add ((d₁ - p) + (d₂ - q)) t 1]
  simp only [← Multiset.singleton_add]; ac_rfl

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

private lemma h2_hasR1Edge_h0_star_c {d w v : ℕ} {cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hcr2 : ∀ y ∈ cr, 2 ≤ y) (hcr_ne : cr ≠ 0)
    (hwd : w = d) (hcs : v + cr.sum = d) :
    HasR1Edge d (cr.card + 1) (w ::ₘ 0) (v ::ₘ cr) w v := by
  have hcr_sum_ge : 2 * cr.card ≤ cr.sum := h2_ms_ge_sum hcr2
  have hcr_card_pos : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
  have hwv : w ≠ v := by omega
  have hgcd : ((0 : Multiset ℕ) + cr).gcd * ((0 : Multiset ℕ).card + cr.card) ≤
      max (0 : Multiset ℕ).sum cr.sum := by
    simp only [zero_add, Multiset.card_zero, Multiset.sum_zero, Nat.zero_le, max_eq_right]
    have hle : ∀ y ∈ cr, cr.gcd ≤ y := fun y hy =>
      Nat.le_of_dvd (by have := hcr2 y hy; omega) (Multiset.gcd_dvd hy)
    exact h2_ms_ge_sum hle
  simpa using hasR1Edge_h0_of_h3_ne hw1 hv1 hwv (by simp) hcr2 (by simpa using hwd) hcs hgcd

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

/-- Corollary: if `M ∈ br + cr` and some `y ∈ br + cr` satisfies `¬ (M ∣ y)`, then `2 * gcd ≤ M`. -/
private lemma h2_two_mul_gcd_le_of_nondiv {M y : ℕ} {S : Multiset ℕ}
    (hM2 : 2 ≤ M) (hM_in : M ∈ S) (hy_in : y ∈ S) (hndvd : ¬ M ∣ y) :
    2 * S.gcd ≤ M := by
  have hg_dvd_M : S.gcd ∣ M := Multiset.gcd_dvd hM_in
  have hg_dvd_y : S.gcd ∣ y := Multiset.gcd_dvd hy_in
  rcases hg_dvd_M with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
  have hq1 : q ≠ 1 := by intro h; rw [h, mul_one] at hq; exact hndvd (hq ▸ hg_dvd_y)
  have hq2 : 2 ≤ q := by omega
  have : S.gcd * 2 ≤ S.gcd * q := Nat.mul_le_mul_left _ hq2
  omega

private lemma h2_direct_glue {d f1 f2 s w v w1 w2 v1 v2 d2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (_hf2 : 4 ≤ f2) (_hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hd2_lo : f2 ≤ d2) (hd2_hi : d2 ≤ f2 + s)
    (hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (_hv2 : 1 ≤ v2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hwv1 : 3 ≤ w1 + v1)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hc1p : ∀ y ∈ c1, 1 ≤ y)
    (hb1s : w1 + b1.sum = d - d2) (hc1s : v1 + c1.sum = d - d2)
    (hcard1 : (w1 ::ₘ b1).card + (v1 ::ₘ c1).card + 2 = f1 + 1)
    (ht2 : HasR1Edge d2 f2 (w2 ::ₘ b2) (v2 ::ₘ c2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht1 : HasR1Edge (d - d2) f1 (w1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 :=
    hasR1Edge_universal (h := 1) (by omega) (by omega) (by omega)
      hw1 hv1 hwv1 hb1p hc1p hb1s hc1s hcard1
  have hgl := glue_2edge_r1_opA 0 ht1 ht2
  refine h2_real_cast (by omega) ?_ ?_ ?_ hgl
  · simp only [add_zero]; rw [show d - d2 - f1 + (d2 - f2) = s by omega]
  · simp only [add_zero, hww]
  · simp only [add_zero, hvv]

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

/-- Direct subset extraction for `minSum` and `maxSum` (zero gap condition needed). -/
private lemma h2_minSum_split (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s2.card = k ∧ s2.sum = minSum L k := by
  refine ⟨((L.drop k : List ℕ) : Multiset ℕ), ((L.take k : List ℕ) : Multiset ℕ), ?_, ?_, ?_⟩
  · rw [add_comm, Multiset.coe_add, List.take_append_drop]
  · simp [List.length_take]; omega
  · simp [minSum]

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

/-- Universal `need_ne = true` solver at fixed `k, kc` when `mnc < mxc` OR `sb + k * a ≠ sc + mnc`!
    Returns EITHER a valid solution with `w2 ≠ v2`, OR an explicit boundary obstruction! -/
private lemma h2_const_at_k_ne_of_fixed {Lc : List ℕ} {a w v sb sc k kc d2_lo d2_hi : ℕ}
    (_hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkc : kc ≤ Lc.length)
    (hne_s : sb + k * a ≠ sc + minSum Lc kc)
    (hlo_le_hi : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) ≤
      min d2_hi (min (sb + k * a + w - 1) (sc + minSum Lc kc + v - 1)))
    (hnot_pt11 :
      max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) =
        min d2_hi (min (sb + k * a + w - 1) (sc + minSum Lc kc + v - 1)) →
      let d2 := max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1))
      ¬ (d2 = sb + k * a + w - 1 ∧ d2 = sc + minSum Lc kc + v - 1)) :
    ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 ∧ w2 ≠ v2 := by
  obtain ⟨lo, hlo_def⟩ : ∃ x, x = max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi_def⟩ : ∃ x, x = min d2_hi (min (sb + k * a + w - 1) (sc + minSum Lc kc + v - 1)) := ⟨_, rfl⟩
  rw [← hlo_def, ← hhi_def] at hlo_le_hi hnot_pt11
  have hlo_b : d2_lo ≤ lo ∧ sb + k * a + 1 ≤ lo ∧ sc + minSum Lc kc + 1 ≤ lo := by
    rw [hlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hhi_b : hi ≤ d2_hi ∧ hi ≤ sb + k * a + w - 1 ∧ hi ≤ sc + minSum Lc kc + v - 1 := by
    rw [hhi_def]; exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  rcases h2_minSum_split Lc hkc with ⟨c1, c2, hsp, hcd, hs⟩
  have hlo_ok : ¬ (lo = sb + k * a + w - 1 ∧ lo = sc + minSum Lc kc + v - 1) := by
    by_cases heq : lo = hi
    · exact hnot_pt11 heq
    · intro h2; clear * - heq hlo_le_hi hhi_b h2; omega
  refine ⟨lo, c1, c2, w - (lo - sb - k * a), lo - sb - k * a,
    v - (lo - sc - minSum Lc kc), lo - sc - minSum Lc kc,
    by clear * - hlo_b; omega, by clear * - hlo_le_hi hhi_b; omega, hsp, hcd,
    by clear * - hlo_b; omega, by clear * - hlo_b hs; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hw3; omega, by clear * - hlo_b hlo_le_hi hhi_b hv3; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hw3; omega, by clear * - hlo_b; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hv3; omega, by clear * - hlo_b; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hlo_ok hw3 hv3; omega,
    by clear * - hlo_b hne_s; omega, by clear * - hlo_b hne_s; omega⟩

/-- Key `w2 = 1` / `mnc` / `mxc` `need_ne = true` solver at fixed `k, kc` when `lo ≤ hi`:
    if `lo = sb + k * a + 1` (so `w2 = 1`!), then `forb = d2 - sc - 1 > Bc`, so `discrete_ivt_sorted`
    with `maxGapOk (v - 2) Lc` succeeds AUTOMATICALLY (zero `w2 = v2` conflict!) provided
    `d2 = sb + k * a + 1 > sc + minSum Lc kc + 1`! -/
private lemma h2_const_at_k_ne_w2_one {Lc : List ℕ} {a w v sb sc k kc d2_lo d2_hi : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkc : kc ≤ Lc.length)
    (hd2_lo : d2_lo ≤ sb + k * a + 1) (hd2_hi : sb + k * a + 1 ≤ d2_hi)
    (hmn_lt : sc + minSum Lc kc + 2 ≤ sb + k * a + 1)
    (hmx_ge : sb + k * a + 1 ≤ sc + maxSum Lc kc + v - 1) :
    ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 ∧ w2 ≠ v2 := by
  set d2 := sb + k * a + 1
  have hrun := h2_const_try_d2_no_ne (a := a) (w := w) (v := v) (sb := sb) (sc := sc) (k := k)
    (kc := kc) (d2 := d2) hsc hgc hw3 hv3 hkc
    (by omega) (by omega) (by omega) (by omega)
    (fun _ => by clear * - hmn_lt d2; omega)
    (by
      dsimp only
      have hw2_1 : d2 - sb - k * a = 1 := by omega
      have hw1_ge2 : w - 1 ≠ 1 := by omega
      simp only [hw2_1, hw1_ge2, ↓reduceIte]
      have hAc_le : max (minSum Lc kc) (d2 - sc - (v - 1)) ≤ min (maxSum Lc kc) (d2 - sc - 2) := by
        have := minSum_le_maxSum hsc hkc; omega
      refine ⟨hAc_le, ?_⟩
      by_cases h1 : max (minSum Lc kc) (d2 - sc - (v - 1)) ≤ minSum Lc kc
      · left; exact h1
      · by_cases h2 : maxSum Lc kc ≤ min (maxSum Lc kc) (d2 - sc - 2)
        · right; left; exact h2
        · right; right; omega)
  rcases hrun with ⟨c1, c2, w1, w2, v1, v2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨d2, c1, c2, w1, w2, v1, v2, hd2_lo, hd2_hi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    by clear * - h3 h12 d2; omega⟩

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

/-- Universal `+1 opWB(x, z)` bridge for equal-sum `b2.sum = c2.sum` (`3 ≤ x < z`, `x ∈ b2`, `z ∈ c2`):
    produces `ex + (c2.erase z).sum = (b2.erase x).sum + 1`, hence `gcd = 1` unconditionally! -/
private lemma h2_eq_bridge_opWB {d f1 f2 s w v x z : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hx3 : 3 ≤ x) (hxz : x < z) (ht_s : x - 3 ≤ s)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hx_in : x ∈ b2) (hz_in : z ∈ c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := b2.erase x
  set c2' := c2.erase z
  set ex := z - x + 1
  have hb2_eq : b2 = x ::ₘ b2' := (Multiset.cons_erase hx_in).symm
  have hc2_eq : c2 = z ::ₘ c2' := (Multiset.cons_erase hz_in).symm
  have hb2'_c : b2'.card + 1 = b2.card := by
    have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
  have hc2'_c : c2'.card + 1 = c2.card := by
    have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
  have hb2'_s : b2'.sum + x = b2.sum := by
    have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
  have hc2'_s : c2'.sum + z = c2.sum := by
    have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
  have hb2'_2 : ∀ u ∈ b2', 2 ≤ u := fun u hu => hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
  have hc2'_2 : ∀ u ∈ c2', 2 ≤ u := fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu)
  have h2b2' : 2 * b2'.card ≤ b2'.sum := h2_ms_ge_sum hb2'_2
  have h2c2' : 2 * c2'.card ≤ c2'.sum := h2_ms_ge_sum hc2'_2
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  have hdiff : b2'.sum + 1 = (ex ::ₘ c2').sum := by
    rw [Multiset.sum_cons]; dsimp only [ex]; clear * - hb2'_s hc2'_s heq_sum hxz; omega
  set d2 := b2'.sum + 2
  have hd2_lo : f2 - 1 ≤ d2 := by
    have : b2'.sum + 1 = ex + c2'.sum := by simpa [Multiset.sum_cons] using hdiff
    dsimp only [d2, ex] at this ⊢
    clear * - this h2b2' h2c2' hb2'_c hc2'_c hcard2 hxz hf2; omega
  have hd2_hi : d2 ≤ f2 - 1 + (s - (x - 3)) := by
    dsimp only [d2]
    clear * - hb2'_s hb_sum hc_sum heq_sum h2b1 h2c1 hcard1 hw3 hv3 hpqs ht_s hx3 hf1 hf2; omega
  have ht2 : HasR1Edge d2 (f2 - 1) (2 ::ₘ b2') (1 ::ₘ ex ::ₘ c2') 2 1 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 2) (v2 := 1)
      (b2 := b2') (c2 := ex ::ₘ c2') (by omega) le_rfl hb2'_2
      (fun u hu => by
        rcases Multiset.mem_cons.mp hu with rfl | hu'
        · dsimp only [ex]; clear * - hxz; omega
        · exact hc2'_2 u hu')
      (by dsimp only [d2]; omega) (by dsimp only [d2]; clear * - hdiff; omega) (Or.inl hdiff)
    rwa [show b2'.card + (ex ::ₘ c2').card + 1 = f2 - 1 by
      simp only [Multiset.card_cons]; clear * - hb2'_c hc2'_c hcard2 hf2; omega] at hr
  have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := x) (y0 := z)
    (w := w) (v := v) (w1 := w - 2) (w2 := 2) (v1 := v - 1) (v2 := 1) (d2 := d2)
    (b1 := b1) (b2 := b2') (c1 := c1) (c2 := c2')
    hf1 hf2 hs1 hpqs hx3 (by omega) ht_s hd2_lo hd2_hi
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
    (by dsimp only [d2]; clear * - hb_sum hb2'_s hw3 hx3; omega)
    (by dsimp only [d2]; clear * - hc_sum hb2'_s heq_sum hv3 hx3; omega)
    hcard1 ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · rw [hb2_eq]; simp only [Multiset.add_cons]
  · rw [hc2_eq]; simp only [Multiset.add_cons]

/-- Symmetric `+1 opWB(z, x)` bridge (`3 ≤ z < x`, `x ∈ b2`, `z ∈ c2`). -/
private lemma h2_eq_bridge_opWB_swap {d f1 f2 s w v x z : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hz3 : 3 ≤ z) (hzx : z < x) (ht_s : z - 3 ≤ s)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hx_in : x ∈ b2) (hz_in : z ∈ c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z :=
  h2_swap_bc (h2_eq_bridge_opWB hf1 hf2 hs1 hpqs hv3 hw3 hz3 hzx ht_s
    hc1_2 hc2_2 hb1_2 hb2_2 hz_in hx_in (by omega) (by omega) heq_sum.symm hc_sum hb_sum)

/-- Universal `+1 opWW(z, x)` bridge for equal-sum `b2.sum = c2.sum` (`2 ≤ z`, `z + 3 ≤ x`,
    `x ∈ b2`, `z ∈ c2`): `ex = x - z - 1 ≥ 2`, `sC_ww = sB_ww + 1`, hence `gcd = 1`! -/
private lemma h2_eq_bridge_opWW {d f1 f2 s w v x z : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hz2 : 2 ≤ z) (hzx : z + 3 ≤ x) (ht_s : z - 2 ≤ s)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hx_in : x ∈ b2) (hz_in : z ∈ c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := b2.erase x
  set c2' := c2.erase z
  set ex := x - z - 1
  have hb2_eq : b2 = x ::ₘ b2' := (Multiset.cons_erase hx_in).symm
  have hc2_eq : c2 = z ::ₘ c2' := (Multiset.cons_erase hz_in).symm
  have hb2'_c : b2'.card + 1 = b2.card := by
    have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
  have hc2'_c : c2'.card + 1 = c2.card := by
    have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
  have hb2'_s : b2'.sum + x = b2.sum := by
    have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
  have hc2'_s : c2'.sum + z = c2.sum := by
    have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
  have hb2'_2 : ∀ u ∈ b2', 2 ≤ u := fun u hu => hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
  have hc2'_2 : ∀ u ∈ c2', 2 ≤ u := fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu)
  have h2b2' : 2 * b2'.card ≤ b2'.sum := h2_ms_ge_sum hb2'_2
  have h2c2' : 2 * c2'.card ≤ c2'.sum := h2_ms_ge_sum hc2'_2
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  have hdiff : (ex ::ₘ b2').sum + 1 = c2'.sum := by
    rw [Multiset.sum_cons]; dsimp only [ex]; clear * - hb2'_s hc2'_s heq_sum hzx; omega
  set d2 := c2'.sum + 1
  have hd2_lo : f2 - 1 ≤ d2 := by
    have : ex + b2'.sum + 1 = c2'.sum := by simpa [Multiset.sum_cons] using hdiff
    dsimp only [d2, ex] at this ⊢
    clear * - this h2b2' h2c2' hb2'_c hc2'_c hcard2 hzx hf2; omega
  have hd2_hi : d2 ≤ f2 - 1 + (s - (z - 2)) := by
    dsimp only [d2]
    clear * - hc2'_s hb_sum hc_sum heq_sum h2b1 h2c1 hcard1 hw3 hv3 hpqs ht_s hz2 hf1 hf2; omega
  have ht2 : HasR1Edge d2 (f2 - 1) (2 ::ₘ ex ::ₘ b2') (1 ::ₘ c2') 2 1 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 2) (v2 := 1)
      (b2 := ex ::ₘ b2') (c2 := c2') (by omega) le_rfl
      (fun u hu => by
        rcases Multiset.mem_cons.mp hu with rfl | hu'
        · dsimp only [ex]; clear * - hzx; omega
        · exact hb2'_2 u hu')
      hc2'_2 (by dsimp only [d2]; clear * - hdiff; omega) (by dsimp only [d2]; omega) (Or.inl hdiff)
    rwa [show (ex ::ₘ b2').card + c2'.card + 1 = f2 - 1 by
      simp only [Multiset.card_cons]; clear * - hb2'_c hc2'_c hcard2 hf2; omega] at hr
  have hgl := h2_opWW_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := z) (y0 := x)
    (w := w) (v := v) (w1 := w - 2) (w2 := 2) (v1 := v - 1) (v2 := 1) (d2 := d2)
    (b1 := b1) (b2 := b2') (c1 := c1) (c2 := c2')
    hf1 hf2 hs1 hpqs hz2 (by omega) ht_s hd2_lo hd2_hi
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
    (by dsimp only [d2]; clear * - hb_sum hc2'_s heq_sum hw3 hz2; omega)
    (by dsimp only [d2]; clear * - hc_sum hc2'_s hv3 hz2; omega)
    hcard1 ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · rw [hb2_eq]; simp only [Multiset.add_cons]
  · rw [hc2_eq]; simp only [Multiset.add_cons]

/-- Shared overlap solver for `const a^rb` (vertex `w`, `a ≤ w`) vs sorted `L` (vertex `v`)
    with forced `{M, y}` (`bf, cf`, `M ∈ bf + cf`, `y ∈ bf + cf`, `¬ M ∣ y`):
    returns EITHER a complete realization OR exact `FIXED_EQ` (`sb + k * a = sc + minSum L kc`). -/
private lemma h2_const_overlap_my {d f1 f2 s M y a w v rb k kc : ℕ}
    {L : List ℕ} {bf cf : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hsL : L.Pairwise (· ≤ ·))
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_cf_card : bf.card + cf.card = 2)
    (ha_M : M ≤ a) (_ha_w : a ≤ w) (hL_M : ∀ z ∈ L, M ≤ z) (hL_v : ∀ z ∈ L, z ≤ v)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_sum : bf.sum + rb * a + w = d) (hc_sum : cf.sum + L.sum + v = d)
    (hcard : rb + L.length = f1 + f2 - 6)
    (hk_le : k ≤ rb) (hkc_le : kc ≤ L.length) (hkkc : k + kc = f2 - 3)
    (hov : max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + k * a + 1) (cf.sum + minSum L kc + 1)) ≤
      min (f2 + s) (min (bf.sum + k * a + w - 1) (cf.sum + maxSum L kc + v - 1))) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + Multiset.replicate rb a) ∧
      fullCycleType Z = v ::ₘ (cf + (L : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (bf.sum + k * a = cf.sum + minSum L kc) := by
  obtain ⟨sb, hsb_def⟩ : ∃ x, x = bf.sum := ⟨_, rfl⟩
  obtain ⟨sc, hsc_def⟩ : ∃ x, x = cf.sum := ⟨_, rfl⟩
  obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max f2 (max (sb + 1) (sc + 1)) := ⟨_, rfl⟩
  rw [← hsb_def, ← hsc_def, ← hDlo_def] at hov
  have hDlo_b : f2 ≤ Dlo ∧ sb + 1 ≤ Dlo ∧ sc + 1 ≤ Dlo ∧ (Dlo = f2 ∨ Dlo = sb + 1 ∨ Dlo = sc + 1) := by
    rw [hDlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), by omega⟩
  have hsb_sc5 : 5 ≤ sb + sc := by
    have hM_er : bf + cf = M ::ₘ (bf + cf).erase M := (Multiset.cons_erase hM_in).symm
    have hy_in_er : y ∈ (bf + cf).erase M := (Multiset.mem_erase_of_ne (by omega)).mpr hy_in
    have hy_er : (bf + cf).erase M = y ::ₘ ((bf + cf).erase M).erase y := (Multiset.cons_erase hy_in_er).symm
    have h1 : M + y ≤ (bf + cf).sum := by
      rw [hM_er, hy_er, Multiset.sum_cons, Multiset.sum_cons]; omega
    rw [Multiset.sum_add] at h1; clear * - h1 hsb_def hsc_def hM2 hMy; omega
  have hL_ge2 : ∀ z ∈ L, 2 ≤ z := fun z hz => le_trans hM2 (hL_M z hz)
  have hgL : maxGapOk (v - 2) L := fun i hi => by
    have := hL_ge2 (L[i]'(by omega)) (List.getElem_mem (by omega))
    have := hL_v (L[i + 1]'hi) (List.getElem_mem hi); omega
  have hfinish : ∀ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      Dlo ≤ d2 → d2 ≤ f2 + s → (L : Multiset ℕ) = c1 + c2 → c2.card = kc →
      w2 + sb + k * a = d2 → v2 + sc + c2.sum = d2 →
      w1 + w2 = w → v1 + v2 = v →
      1 ≤ w1 → 1 ≤ w2 → 1 ≤ v1 → 1 ≤ v2 →
      3 ≤ w1 + v1 → w2 ≠ v2 →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (bf + Multiset.replicate rb a) ∧
        fullCycleType Z = v ::ₘ (cf + (L : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z :=
    fun d2 c1 c2 w1 w2 v1 v2 hd1 hd2 hsp hcd hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne => by
      set b1' := Multiset.replicate (rb - k) a
      set b2' := Multiset.replicate k a
      have hspb : Multiset.replicate rb a = b1' + b2' := by
        dsimp only [b1', b2']; rw [← Multiset.replicate_add]; congr 1; clear * - hk_le; omega
      have hb2_s : b2'.sum = k * a := by simp [b2', Multiset.sum_replicate, smul_eq_mul]
      have hb1_s : b1'.sum = (rb - k) * a := by simp [b1', Multiset.sum_replicate, smul_eq_mul]
      have hrb_mul : (rb - k) * a + k * a = rb * a := by rw [← Nat.add_mul]; congr 1; clear * - hk_le; omega
      have hc_s_eq : c1.sum + c2.sum = L.sum := by
        have := congrArg Multiset.sum hsp; simp only [Multiset.sum_coe, Multiset.sum_add] at this; clear * - this; omega
      have hc_c_eq : c1.card + c2.card = L.length := by
        have := congrArg Multiset.card hsp; simp only [Multiset.coe_card, Multiset.card_add] at this; clear * - this; omega
      have h2g : 2 * ((bf + b2') + (cf + c2)).gcd ≤ M := by
        apply h2_two_mul_gcd_le_of_nondiv hM2 _ _ hndvd
        · rcases Multiset.mem_add.mp hM_in with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
        · rcases Multiset.mem_add.mp hy_in with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
      have ht2 : HasR1Edge d2 f2 (w2 ::ₘ (bf + b2')) (v2 ::ₘ (cf + c2)) w2 v2 := by
        have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2) (w := w2) (v := v2) (M := M)
          (br := bf + b2') (cr := cf + c2) hw2 hv2 hne hM2
          (fun x hx => by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact hbf_M x h1
            · rw [(Multiset.mem_replicate.mp h2).2]; exact ha_M)
          (fun z hz => by
            rcases Multiset.mem_add.mp hz with h1 | h2
            · exact hcf_M z h1
            · exact hL_M z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inr h2))))
          (by simp only [Multiset.sum_add, hb2_s, ← hsb_def]; clear * - hwb; omega)
          (by simp only [Multiset.sum_add, ← hsc_def]; clear * - hvc; omega) h2g
        rwa [show (bf + b2').card + (cf + c2).card + 1 = f2 by
          simp only [Multiset.card_add, b2', Multiset.card_replicate]; clear * - hbf_cf_card hcd hkkc hf2; omega] at hr
      have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := w) (v := v)
        (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
        (b1 := b1') (b2 := bf + b2') (c1 := c1) (c2 := cf + c2)
        hf1 hf2 hs1 hpqs (le_trans hDlo_b.1 hd1) hd2 hw1 hw2 hv1 hv2 hww hvv hwv1
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hM2 ha_M; omega)
        (fun z hz => by have := hL_M z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inl hz))); clear * - this hM2; omega)
        (by rw [hb1_s]; clear * - hwb hsb_def hb_sum hrb_mul hww; omega)
        (by clear * - hvc hsc_def hc_sum hc_s_eq hvv; omega)
        (by simp only [Multiset.card_cons, b1', Multiset.card_replicate]; clear * - hc_c_eq hcd hcard hk_le hkkc hf1 hf2; omega) ht2
      refine h2_real_cast rfl rfl ?_ ?_ hgl
      · rw [hspb]; congr 1; ac_rfl
      · rw [hsp]; congr 1; ac_rfl
  have hov_b : Dlo ≤ f2 + s ∧ Dlo ≤ sb + k * a + w - 1 ∧ Dlo ≤ sc + maxSum L kc + v - 1 ∧
      sb + k * a + 1 ≤ f2 + s ∧ sb + k * a + 1 ≤ sc + maxSum L kc + v - 1 ∧
      sc + minSum L kc + 1 ≤ f2 + s ∧ sc + minSum L kc + 1 ≤ sb + k * a + w - 1 := by
    refine ⟨le_trans (le_max_left _ _) (le_trans hov (min_le_left _ _)),
      le_trans (le_max_left _ _) (le_trans hov (le_trans (min_le_right _ _) (min_le_left _ _))),
      le_trans (le_max_left _ _) (le_trans hov (le_trans (min_le_right _ _) (min_le_right _ _))),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hov (min_le_left _ _)),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hov (le_trans (min_le_right _ _) (min_le_right _ _))),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov (min_le_left _ _)),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
  have h2ka : 2 * k ≤ k * a := by
    have : 2 ≤ a := le_trans hM2 ha_M
    nlinarith only [this]
  have h2mnc : 2 * kc ≤ minSum L kc := minSum_ge_two_mul hL_ge2 hkc_le
  by_cases hlt_mn : sc + minSum L kc + v - 1 < sb + k * a + 1
  · have hDlo_le_sb : Dlo ≤ sb + k * a + 1 := by
      rcases hDlo_b.2.2.2 with h | h | h <;> (clear * - h hlt_mn h2ka h2mnc hsb_sc5 hkkc hv3; omega)
    rcases h2_const_at_k_ne_w2_one hsL hgL hw3 hv3 hkc_le hDlo_le_sb hov_b.2.2.2.1
        (by clear * - hlt_mn hv3; omega) hov_b.2.2.2.2.1 with
      ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, _, hne⟩
    exact Or.inl (hfinish d2 c1 c2 w1 w2 v1 v2 hd1 hd2 hsp hcd hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne)
  · by_cases hne_s : sb + k * a ≠ sc + minSum L kc
    · have hov_mn : max Dlo (max (sb + k * a + 1) (sc + minSum L kc + 1)) ≤
          min (f2 + s) (min (sb + k * a + w - 1) (sc + minSum L kc + v - 1)) := by
        have hDlo_le_mn : Dlo ≤ sc + minSum L kc + v - 1 := by
          rcases hDlo_b.2.2.2 with h | h | h
          · by_contra hgt
            have hka : sb + k * a + 1 ≤ sc + minSum L kc + v - 1 := by clear * - hlt_mn; omega
            clear * - h hgt hka h2ka h2mnc hsb_sc5 hkkc hw3 hv3 hwv7; omega
          · clear * - h hlt_mn hov_b hw3 hv3; omega
          · clear * - h hv3; omega
        exact max_le (le_min hov_b.1 (le_min hov_b.2.1 hDlo_le_mn))
          (max_le (le_min hov_b.2.2.2.1 (le_min (by clear * - hw3; omega) (by clear * - hlt_mn; omega)))
            (le_min hov_b.2.2.2.2.2.1 (le_min hov_b.2.2.2.2.2.2 (by clear * - hv3; omega))))
      have hnot11 : max Dlo (max (sb + k * a + 1) (sc + minSum L kc + 1)) =
            min (f2 + s) (min (sb + k * a + w - 1) (sc + minSum L kc + v - 1)) →
          let d2 := max Dlo (max (sb + k * a + 1) (sc + minSum L kc + 1))
          ¬ (d2 = sb + k * a + w - 1 ∧ d2 = sc + minSum L kc + v - 1) := by
        intro heq d2 ⟨h1, h2⟩
        have hDlo_eq : d2 = Dlo := by
          have : d2 = Dlo ∨ d2 = sb + k * a + 1 ∨ d2 = sc + minSum L kc + 1 := by dsimp only [d2]; omega
          rcases this with h | h | h
          · exact h
          · clear * - h h1 hw3; omega
          · clear * - h h2 hv3; omega
        rcases hDlo_b.2.2.2 with h | h | h
        · clear * - hDlo_eq h h1 h2 h2ka h2mnc hsb_sc5 hkkc hw3 hv3 hwv7; omega
        · clear * - hDlo_eq h h1 hw3; omega
        · clear * - hDlo_eq h h2 hv3; omega
      rcases h2_const_at_k_ne_of_fixed hsL hw3 hv3 hkc_le hne_s hov_mn hnot11 with
        ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, _, hne⟩
      exact Or.inl (hfinish d2 c1 c2 w1 w2 v1 v2 hd1 hd2 hsp hcd hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne)
    · right; rw [← hsb_def, ← hsc_def]; omega

-- =========================================================================
-- Section 1: Shifted Golden Crossing, Adjacent-Subset w2 != v2 Step, Piece C1
-- =========================================================================

/-- Concrete `Fin 8` corner base `((4, 3, 1), (4, 4), (3, 3, 2))` with all 3 corners `(pp, qq, pq)`. -/
private lemma h2_a2_fin8_base :
    HasR2Corners 8 4 3 {4, 4} {3, 3, 2} true true true := by
  let x : Perm (Fin 8) := ⟨![6, 2, 5, 0, 3, 1, 4, 7], ![3, 5, 1, 4, 6, 2, 0, 7], by decide, by decide⟩
  let y : Perm (Fin 8) := ⟨![1, 2, 3, 0, 5, 6, 7, 4], ![3, 0, 1, 2, 7, 4, 5, 6], by decide, by decide⟩
  let z : Perm (Fin 8) := ⟨![2, 4, 0, 7, 5, 1, 3, 6], ![2, 5, 0, 6, 1, 4, 7, 3], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  let paths : Fin 8 → List Bool := ![
    [], [true], [false, true], [false, false, false],
    [false, false], [true, false, false], [false], [true, false]]
  have hreach : ∀ v : Fin 8, evalPathFun x y (paths v) 0 = v := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨paths v, by
    rw [evalPath_eq_evalPathFun x y x y (fun _ => rfl) (fun _ => rfl)]; exact hreach v⟩)
  have hx := fullCycleType_of_cycles x [[0, 6, 4, 3], [1, 2, 5], [7]] (by decide) (by decide) (by decide)
  have hy := fullCycleType_of_cycles y [[0, 1, 2, 3], [4, 5, 6, 7]] (by decide) (by decide) (by decide)
  have hz := fullCycleType_of_cycles z [[0, 2], [1, 4, 5], [3, 7, 6]] (by decide) (by decide) (by decide)
  refine ⟨x, y, z, 0, 1, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx.1]; simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    change 4 ::ₘ 3 ::ₘ {1} = _; simp
  · rw [hy.1]; simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    change 4 ::ₘ {4} = _; rfl
  · rw [hz.1]; simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    change 2 ::ₘ 3 ::ₘ {3} = _; simp only [← Multiset.singleton_add, Multiset.insert_eq_cons]; ac_rfl
  · exact hx.2.1 [0, 6, 4, 3] (by simp) 0 (by simp)
  · exact hx.2.1 [1, 2, 5] (by simp) 1 (by simp)
  · exact hx.2.2.2 [0, 6, 4, 3] [1, 2, 5] (by simp) (by simp) (by decide) 0 1 (by simp) (by simp)
  · intro _; exact ⟨3, by decide, hx.2.2.1 [0, 6, 4, 3] (by simp) 0 3 (by simp) (by simp),
      hx.2.2.1 [0, 6, 4, 3] (by simp) 0 (y 3) (by simp) (by decide)⟩
  · intro _; exact ⟨1, by decide, hx.2.2.1 [1, 2, 5] (by simp) 1 1 (by simp) (by simp),
      hx.2.2.1 [1, 2, 5] (by simp) 1 (y 1) (by simp) (by decide)⟩
  · intro _; exact ⟨0, by decide, hx.2.2.1 [0, 6, 4, 3] (by simp) 0 0 (by simp) (by simp),
      hx.2.2.1 [1, 2, 5] (by simp) 1 (y 0) (by simp) (by decide)⟩

/-- Complete `FIN8` family: `m = 4, b = 4^r, c = (3, 3, 2^{2r - 3})` for all `r ≥ 2`, `p + q = 3r + 1`,
    `p ≥ 4`, `q ≥ 3` via `r - 2` insertions of `block_M2m (m := 2)` on `h2_a2_fin8_base`. -/
private lemma h2_a2_fin8_corners (k : ℕ) :
    ∀ p q : ℕ, 4 ≤ p → 3 ≤ q → p + q = 7 + 3 * k →
    HasR2Corners (8 + 4 * k) p q (Multiset.replicate (2 + k) 4)
      (3 ::ₘ 3 ::ₘ Multiset.replicate (1 + 2 * k) 2) true true true := by
  induction k with
  | zero =>
    intro p q hp hq hpq
    have hp4 : p = 4 := by omega
    have hq3 : q = 3 := by omega
    subst hp4 hq3
    exact hasR2Corners_cast rfl rfl rfl (by simp [Multiset.replicate_succ])
      (by simp [Multiset.replicate_succ]) h2_a2_fin8_base
  | succ k ih =>
    intro p q hp hq hpq
    by_cases h1 : 7 ≤ p
    · have hbase := ih (p - 3) q (by omega) hq (by omega)
      have hins := insert_block_yz_pp hbase (block_M2m (m := 2) (a := 2) (by omega) (by omega))
      refine hasR2Corners_cast (by omega) (by omega) rfl ?_ ?_ hins
      · rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Multiset.replicate_succ, add_comm]
        simp [Multiset.singleton_add]
      · simp only [Multiset.cons_add, ← Multiset.replicate_add]
        rw [show 1 + 2 * k + 2 = 1 + 2 * (k + 1) by omega]
    · by_cases h2 : 6 ≤ p
      · have hbase := ih (p - 2) (q - 1) (by omega) (by omega) (by omega)
        have hins := insert_block_yz_pq hbase (block_M2m (m := 2) (a := 2) (by omega) (by omega))
        refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ hins
        · rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Multiset.replicate_succ, add_comm]
          simp [Multiset.singleton_add]
        · simp only [Multiset.cons_add, ← Multiset.replicate_add]
          rw [show 1 + 2 * k + 2 = 1 + 2 * (k + 1) by omega]
      · by_cases h3 : 5 ≤ p
        · have hbase := ih (p - 1) (q - 2) (by omega) (by omega) (by omega)
          have hins := insert_block_yz_pq hbase (block_M2m (m := 2) (a := 1) (by omega) (by omega))
          refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ hins
          · rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Multiset.replicate_succ, add_comm]
            simp [Multiset.singleton_add]
          · simp only [Multiset.cons_add, ← Multiset.replicate_add]
            rw [show 1 + 2 * k + 2 = 1 + 2 * (k + 1) by omega]
        · have hbase := ih p (q - 3) hp (by omega) (by omega)
          have hins := insert_block_yz_qq hbase (block_M2m (m := 2) (a := 2) (by omega) (by omega))
          refine hasR2Corners_cast (by omega) rfl (by omega) ?_ ?_ hins
          · rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Multiset.replicate_succ, add_comm]
            simp [Multiset.singleton_add]
          · simp only [Multiset.cons_add, ← Multiset.replicate_add]
            rw [show 1 + 2 * k + 2 = 1 + 2 * (k + 1) by omega]

/-- Sorting the multiset of an already-sorted `List ℕ` returns the original list. -/
private lemma h2_sorted_sort_eq {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) :
    (L : Multiset ℕ).sort (· ≤ ·) = L :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq (L : Multiset ℕ) (· ≤ ·))).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Multiset.pairwise_sort (L : Multiset ℕ) (· ≤ ·)) hs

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

/-- Any `k`-element submultiset of `M` (including `k = 0`) has sum at least `minSum (M.sort (· ≤ ·)) k`. -/
private lemma h2_minSum_le_submultiset_sum0 {M S : Multiset ℕ} {k : ℕ}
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
    h2_minSum_le_submultiset_sum0 (Multiset.sub_le_self M S) hR_card
  have hcomp := minSum_add_maxSum_compl L (k := M.card - k) (by omega)
  rw [hlen, show M.card - (M.card - k) = k by omega] at hcomp
  have hLs : L.sum = M.sum := by rw [← Multiset.sum_coe, hcoe]
  have hMs : S.sum + (M - S).sum = M.sum := by
    have := congrArg Multiset.sum hMR; rwa [Multiset.sum_add] at this
  omega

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

/-- 1-leaf `opWB(m, m)` (`ex = 1`) solver at an explicit overlapping `(k, f2)`. -/
private lemma h2_a2_1leaf_opWB_mm_k {d f1 f2 s m r v' k : ℕ} {L : List ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hv3 : 3 ≤ v') (hm_s : m - 3 ≤ s)
    (hsL : L.Pairwise (· ≤ ·)) (hL_b : ∀ z ∈ L, 2 ≤ z ∧ z ≤ v')
    (hrm2 : (r - 2) * m + 2 * m = d) (hL_sum : L.sum + m + v' = d)
    (hcard : (r - 2) + L.length = f1 + f2 - 6)
    (hk_le : k ≤ r - 2) (hk_T : k ≤ f2 - 3) (hkc_le : f2 - 3 - k ≤ L.length)
    (hov : max (f2 - 1) (max (k * m + 1) (1 + minSum L (f2 - 3 - k) + 1)) ≤
      min (f2 - 1 + (s - (m - 3))) (min (k * m + m - 1) (1 + maxSum L (f2 - 3 - k) + v' - 1)))
    (hnot11_2 : max (f2 - 1) (max (k * m + 1) (1 + minSum L (f2 - 3 - k) + 1)) =
      min (f2 - 1 + (s - (m - 3))) (min (k * m + m - 1) (1 + maxSum L (f2 - 3 - k) + v' - 1)) →
      let d2 := max (f2 - 1) (max (k * m + 1) (1 + minSum L (f2 - 3 - k) + 1))
      ¬ (d2 = k * m + 1 ∧ d2 = 1 + minSum L (f2 - 3 - k) + 1))
    (hnot_33 : ¬ (m = 3 ∧ v' = 3 ∧ k * m = 1 + minSum L (f2 - 3 - k) ∧ minSum L (f2 - 3 - k) = maxSum L (f2 - 3 - k))) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v' ::ₘ m ::ₘ (L : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set kc := f2 - 3 - k
  set Dlo := f2 - 1
  set Dhi := f2 - 1 + (s - (m - 3))
  have hkkc : k + kc = f2 - 3 := by clear * - hk_T; omega
  have hgL : maxGapOk (v' - 2) L := fun i hi => by
    have h1 := (hL_b (L[i]'(by omega)) (List.getElem_mem (by omega))).1
    have h2 := (hL_b (L[i + 1]'hi) (List.getElem_mem hi)).2
    clear * - h1 h2; omega
  obtain ⟨lo, hlo_def⟩ : ∃ x, x = max Dlo (max (k * m + 1) (1 + minSum L kc + 1)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi_def⟩ : ∃ x, x = min Dhi (min (k * m + m - 1) (1 + maxSum L kc + v' - 1)) := ⟨_, rfl⟩
  have hlo_le_hi : lo ≤ hi := by rw [hlo_def, hhi_def]; exact hov
  have hlo_b : Dlo ≤ lo ∧ k * m + 1 ≤ lo ∧ 1 + minSum L kc + 1 ≤ lo := by
    rw [hlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hhi_b : hi ≤ Dhi ∧ hi ≤ k * m + m - 1 ∧ hi ≤ 1 + maxSum L kc + v' - 1 := by
    rw [hhi_def]; exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hnot11_2' : lo = hi → ¬ (lo = k * m + 1 ∧ lo = 1 + minSum L kc + 1) := by
    intro heq
    have h := hnot11_2 (by rw [← hlo_def, ← hhi_def]; exact heq)
    dsimp only at h
    rw [← hlo_def] at h
    exact h
  have hnot11_1' : lo = hi → ¬ (lo = k * m + m - 1 ∧ lo = 1 + maxSum L kc + v' - 1) := by
    intro heq ⟨h1, h2⟩
    have hDlo_eq : lo = Dlo := by
      have hor : lo = Dlo ∨ lo = k * m + 1 ∨ lo = 1 + minSum L kc + 1 := by
        rw [hlo_def]; clear * -; omega
      rcases hor with h | h | h
      · exact h
      · clear * - h h1 hm3; omega
      · have hmn_mx := minSum_le_maxSum hsL hkc_le
        clear * - h h2 hv3 hmn_mx; omega
    have h2k : 2 * k ≤ k * m := by nlinarith only [hm3]
    have h2kc : 2 * kc ≤ maxSum L kc := maxSum_ge_two_mul (fun z hz => (hL_b z hz).1) hkc_le
    clear * - hDlo_eq h1 h2 h2k h2kc hkkc hf2 hm3 hv3; dsimp only [Dlo] at hDlo_eq; omega
  have hd2_ex : ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      Dlo ≤ d2 ∧ d2 ≤ Dhi ∧ (L : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + k * m = d2 ∧ v2 + 1 + c2.sum = d2 ∧
      w1 + w2 = m ∧ v1 + v2 = v' ∧ 1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
    by_cases hmv7 : 7 ≤ m + v'
    · rcases h2_const_at_k_no_ne (a := m) (w := m) (v := v') (sb := 0) (sc := 1) (k := k) (kc := kc)
          (d2_lo := Dlo) (d2_hi := Dhi) hsL hgL hm3 hv3 hmv7 hkc_le
          (by simpa [zero_add] using hov)
          (by intro heq; simp only [zero_add] at heq ⊢
              rw [← hlo_def, ← hhi_def] at heq
              rw [← hlo_def]
              exact ⟨hnot11_2' heq, hnot11_1' heq⟩) with
        ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
      exact ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, by simpa using hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
    · have hm_eq3 : m = 3 := by clear * - hm3 hv3 hmv7; omega
      have hv_eq3 : v' = 3 := by clear * - hm3 hv3 hmv7; omega
      have hmnc_le := minSum_le_maxSum hsL hkc_le
      have htry : ∀ d2, lo ≤ d2 → d2 ≤ hi →
          ¬ (d2 = k * m + 1 ∧ d2 = 1 + minSum L kc + 1) →
          ¬ (d2 = k * m + m - 1 ∧ d2 = 1 + maxSum L kc + v' - 1) →
          ∃ (d2' : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
            Dlo ≤ d2' ∧ d2' ≤ Dhi ∧ (L : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
            w2 + k * m = d2' ∧ v2 + 1 + c2.sum = d2' ∧
            w1 + w2 = m ∧ v1 + v2 = v' ∧ 1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
            3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := fun d2 hd1 hd2 hn1 hn2 => by
        rcases h2_const_try_d2_no_ne (a := m) (w := m) (v := v') (sb := 0) (sc := 1) (k := k) (kc := kc) (d2 := d2)
            hsL hgL hm3 hv3 hkc_le
            (by clear * - hd1 hlo_b; omega) (by clear * - hd2 hhi_b; omega)
            (by clear * - hd1 hlo_b; omega) (by clear * - hd2 hhi_b; omega)
            (by intro hw21; clear * - hw21 hd1 hlo_b hn1; omega)
            (by
              dsimp only
              refine ⟨?_, ?_⟩
              · clear * - hd1 hd2 hlo_b hhi_b hn1 hn2 hmnc_le hm_eq3 hv_eq3; split_ifs <;> omega
              · right; right; clear * - hd1 hd2 hlo_b hhi_b hn1 hn2 hmnc_le hm_eq3 hv_eq3; split_ifs <;> omega) with
          ⟨c1, c2, w1, w2, v1, v2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
        exact ⟨d2, c1, c2, w1, w2, v1, v2, le_trans hlo_b.1 hd1, le_trans hd2 hhi_b.1,
          hsp, hcd, by simpa using hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
      by_cases heq : lo = hi
      · exact htry lo le_rfl hlo_le_hi (hnot11_2' heq) (hnot11_1' heq)
      · by_cases hlo_bad : lo = k * m + 1 ∧ lo = 1 + minSum L kc + 1
        · exact htry (lo + 1) (by clear * -; omega) (by clear * - heq hlo_le_hi; omega)
            (by clear * - hlo_bad; omega)
            (by intro htop; exact hnot_33 ⟨hm_eq3, hv_eq3, by clear * - hlo_bad; omega,
                  by clear * - hlo_bad htop hm_eq3 hv_eq3; omega⟩)
        · exact htry lo le_rfl hlo_le_hi hlo_bad (by intro htop; clear * - heq hlo_le_hi hhi_b htop; omega)
  rcases hd2_ex with ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
  set b1 := Multiset.replicate (r - 2 - k) m
  set b2 := Multiset.replicate k m
  have hspb : Multiset.replicate (r - 2) m = b1 + b2 := by
    dsimp only [b1, b2]; rw [← Multiset.replicate_add]; congr 1; clear * - hk_le; omega
  have hb_tot : m ::ₘ m ::ₘ (b1 + b2) = Multiset.replicate r m := by
    rw [← hspb, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; clear * - hr3; omega
  have hb2_s : b2.sum = k * m := by simp [b2, Multiset.sum_replicate, smul_eq_mul]
  have hb1_s : b1.sum = (r - 2 - k) * m := by simp [b1, Multiset.sum_replicate, smul_eq_mul]
  have hrb_mul : (r - 2 - k) * m + k * m = (r - 2) * m := by rw [← Nat.add_mul]; congr 1; clear * - hk_le; omega
  have hc_s_eq : c1.sum + c2.sum = L.sum := by
    have := congrArg Multiset.sum hsp; simp only [Multiset.sum_coe, Multiset.sum_add] at this; clear * - this; omega
  have hc_c_eq : c1.card + c2.card = L.length := by
    have := congrArg Multiset.card hsp; simp only [Multiset.coe_card, Multiset.card_add] at this; clear * - this; omega
  have ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ b2) (v2 ::ₘ (m - m + 1) ::ₘ c2) w2 v2 := by
    have hr := h2_hasR1Edge_h0_of_one (d := d2) (w := w2) (v := v2) (br := b2) (cr := 1 ::ₘ c2)
      (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hcd hkkc hf2; omega) hw2 hv2 hwv2
      (fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; clear * - hm3; omega)
      (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; exact Nat.zero_lt_one; have := (hL_b u (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inr hu')))).1; clear * - this; omega)
      (by clear * - hb2_s hwb; omega) (by simp only [Multiset.sum_cons]; clear * - hvc; omega)
      (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hcd hkkc hd1 hf2; dsimp only [Dlo] at hd1; omega)
      (Or.inr (Multiset.mem_cons_self 1 c2))
    rw [show m - m + 1 = 1 by omega]
    exact hasR1Edge_cast rfl (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hcd hkkc hf2; omega) hr
  have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := m) (y0 := m)
    (w := m) (v := v') (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    hf1 hf2 hs1 hpqs hm3 le_rfl hm_s hd1 hd2 hw1 hw2 hv1 hv2 hww hvv hwv1
    (fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; clear * - hm3; omega)
    (fun u hu => by have := (hL_b u (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inl hu)))).1; clear * - this; omega)
    (by clear * - hrm2 hrb_mul hb1_s hwb hww; omega)
    (by clear * - hL_sum hc_s_eq hvc hvv; omega)
    (by simp only [b1, Multiset.card_replicate]; clear * - hcard hc_c_eq hcd hkkc hk_le hf1 hf2; omega) ht2
  exact h2_real_cast rfl rfl hb_tot (by rw [hsp]) hgl

/-- Inverse `+1` bridge for Piece A2: whenever `opWB(wp, vp)` hits `b2.sum = (vp - wp + 1) + c2.sum`,
    putting `wp` back into `b2` and `vp` back into `c2` gives `c2_dir.sum + 1 = b2_dir.sum`, hence `gcd = 1`. -/
private lemma h2_a2_opwb_eq_to_dir {d f1 f2 s wp vp w v : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (h3_side : (∀ u ∈ b1, 3 ≤ u) ∨ (∀ u ∈ c1, 3 ≤ u))
    (hcard2 : b2.card + c2.card = f2 - 3) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq : b2.sum = (vp - wp + 1) + c2.sum)
    (hb_sum : b1.sum + b2.sum + wp + w = d) (hc_sum : c1.sum + c2.sum + vp + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ wp ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ vp ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := wp ::ₘ b2
  set c2' := vp ::ₘ c2
  have hb2'_s : b2'.sum = wp + b2.sum := Multiset.sum_cons wp b2
  have hc2'_s : c2'.sum = vp + c2.sum := Multiset.sum_cons vp c2
  have hdiff : c2'.sum + 1 = b2'.sum := by clear * - hb2'_s hc2'_s heq hwp_lt_vp; omega
  have h2b2' : 2 * b2'.card ≤ b2'.sum := h2_ms_ge_sum (fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb2_2 u hu')
  have h2c2' : 2 * c2'.card ≤ c2'.sum := h2_ms_ge_sum (fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc2_2 u hu')
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  set d2 := b2'.sum + 1
  have hd2_lo : f2 ≤ d2 := by
    have hc' : b2'.card + c2'.card = f2 - 1 := by simp [b2', c2']; omega
    clear * - h2b2' h2c2' hc' hdiff d2; omega
  have hd2_hi : d2 ≤ f2 + s := by
    by_cases hwv8 : 8 ≤ w + v
    · dsimp only [d2]; clear * - hb_sum hc_sum hb2'_s hc2'_s hdiff h2b1 h2c1 hcard1 hwv8 hpqs; omega
    · have hw3 : w = 3 := by clear * - hwv8 hwp3 hwp_w hvp_v hwp_lt_vp; omega
      have hv4 : v = 4 := by clear * - hwv8 hwp3 hwp_w hvp_v hwp_lt_vp; omega
      have hbc_eq : b1.sum = c1.sum := by
        clear * - hb_sum hc_sum hb2'_s hc2'_s hdiff hw3 hv4; omega
      have hne_all2 : ¬ (b1.sum = 2 * b1.card ∧ c1.sum = 2 * c1.card) := by
        intro ⟨h1, h2⟩
        rcases h3_side with hb3 | hc3
        · have h3b : 3 * b1.card ≤ b1.sum := h2_ms_ge_sum hb3
          clear * - h1 h2 hbc_eq h3b hcard1 hf1; omega
        · have h3c : 3 * c1.card ≤ c1.sum := h2_ms_ge_sum hc3
          clear * - h1 h2 hbc_eq h3c hcard1 hf1; omega
      dsimp only [d2]; clear * - hb_sum hc_sum hb2'_s hc2'_s hdiff h2b1 h2c1 hcard1 hw3 hv4 hbc_eq hne_all2 hpqs; omega
  have ht2 : HasR1Edge d2 f2 (1 ::ₘ b2') (2 ::ₘ c2') 1 2 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 1) (v2 := 2) (b2 := b2') (c2 := c2')
      le_rfl (by decide)
      (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb2_2 u hu')
      (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc2_2 u hu')
      (by dsimp only [d2]; omega) (by dsimp only [d2]; omega) (Or.inr hdiff)
    rwa [show b2'.card + c2'.card + 1 = f2 by simp [b2', c2']; omega] at hr
  have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := w) (v := v)
    (w1 := w - 1) (w2 := 1) (v1 := v - 2) (v2 := 2) (d2 := d2)
    (b1 := b1) (b2 := b2') (c1 := c1) (c2 := c2')
    hf1 hf2 hs1 hpqs hd2_lo hd2_hi (by omega) le_rfl (by omega) (by decide)
    (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
    (by dsimp only [d2]; clear * - hb_sum hb2'_s hwp_w hwp3; omega)
    (by dsimp only [d2]; clear * - hc_sum hc2'_s hdiff hvp_v hwp_lt_vp hwp3; omega)
    (by simp; omega) ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · dsimp only [b2']; simp only [Multiset.add_cons]
  · dsimp only [c2']; simp only [Multiset.add_cons]

/-- `m ≤ vp` branch of `h2_a2_opwb_finish_split`. -/
private lemma h2_a2_opwb_finish_le {d f1 f2 s m r vp v k : ℕ} {Lc2 : List ℕ} {c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v) (hm_ne_vp : m ≠ vp)
    (ht_s : min m vp - 3 ≤ s)
    (hLc2_b : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (hrm2 : (r - 2) * m + 2 * m = d) (hLc2_sum : Lc2.sum + vp + v = d)
    (hcard : (r - 2) + Lc2.length = f1 + f2 - 6)
    (hspc : (Lc2 : Multiset ℕ) = c1 + c2)
    (hk_le : k ≤ r - 2) (hkkc : k + c2.card = f2 - 3)
    (hov : let x0 := min m vp; let big := max m vp; let ex := big - x0 + 1
      let sB := (if m ≤ vp then 0 else ex) + k * m
      let sC := (if m ≤ vp then ex else 0) + c2.sum
      max (max (f2 - 1) (ex + 1)) (max (sB + 1) (sC + 1)) ≤
        min (f2 - 1 + (s - (x0 - 3))) (min (sB + m - 1) (sC + v - 1)))
    (hgcd : let x0 := min m vp; let big := max m vp; let ex := big - x0 + 1
      let b2' := if m ≤ vp then Multiset.replicate k m else ex ::ₘ Multiset.replicate k m
      let c2' := if m ≤ vp then ex ::ₘ c2 else c2
      b2'.sum ≠ c2'.sum →
      b2' = 0 ∨ c2' = 0 ∨ (b2' + c2').gcd * (b2'.card + c2'.card) ≤ max b2'.sum c2'.sum)
    (hmvp : m ≤ vp) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ vp ::ₘ (Lc2 : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set x0 := min m vp
  set big := max m vp
  set ex := big - x0 + 1
  have hex2 : 2 ≤ ex := by dsimp only [ex, x0, big]; clear * - hm_ne_vp; omega
  set b1 := Multiset.replicate (r - 2 - k) m
  set b2 := Multiset.replicate k m
  have hspb : Multiset.replicate (r - 2) m = b1 + b2 := by
    dsimp only [b1, b2]; rw [← Multiset.replicate_add]; congr 1; exact (Nat.sub_add_cancel hk_le).symm
  have hb_tot : m ::ₘ m ::ₘ (b1 + b2) = Multiset.replicate r m := by
    rw [← hspb, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; clear * - hr3; omega
  have hb2_s : b2.sum = k * m := by simp [b2, Multiset.sum_replicate, smul_eq_mul]
  have hb1_s : b1.sum = (r - 2 - k) * m := by simp [b1, Multiset.sum_replicate, smul_eq_mul]
  have hrb_mul : (r - 2 - k) * m + k * m = (r - 2) * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
  have hc_s_eq : c1.sum + c2.sum = Lc2.sum := by
    have := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at this; clear * - this; omega
  have hc_c_eq : c1.card + c2.card = Lc2.length := by
    have := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at this; clear * - this; omega
  have hb1_3 : ∀ u ∈ b1, 3 ≤ u := fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; exact hm3
  have hb1_2 : ∀ u ∈ b1, 2 ≤ u := fun u hu => le_trans (by decide) (hb1_3 u hu)
  have hb2_2 : ∀ u ∈ b2, 2 ≤ u := fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; clear * - hm3; omega
  have hc1_2 : ∀ u ∈ c1, 2 ≤ u := fun u hu => (hLc2_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
  have hc2_2 : ∀ u ∈ c2, 2 ≤ u := fun u hu => (hLc2_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu)))).1
  have hmlt : m < vp := by clear * - hmvp hm_ne_vp; omega
  have hx0_e : x0 = m := min_eq_left hmvp
  have hbig_e : big = vp := max_eq_right hmvp
  dsimp only at hov hgcd
  simp only [hmvp, ↓reduceIte, zero_add, hx0_e, hbig_e] at hov hgcd
  by_cases heq : b2.sum = (vp - m + 1) + c2.sum
  · -- Inverse +1 bridge to direct glue!
    have hsol := h2_a2_opwb_eq_to_dir (d := d) (f1 := f1) (f2 := f2) (s := s) (wp := m) (vp := vp) (w := m) (v := v)
      (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
      hf1 hf2 hs1 hpqs hm3 le_rfl hvp_v hmlt hb1_2 hb2_2 hc1_2 hc2_2 (Or.inl hb1_3)
      (by simp only [b2, Multiset.card_replicate]; exact hkkc)
      (by simp only [b1, Multiset.card_replicate]; clear * - hcard hc_c_eq hkkc hk_le hf1 hf2; omega)
      heq (by clear * - hrm2 hrb_mul hb1_s hb2_s; omega) (by clear * - hLc2_sum hc_s_eq; omega)
    exact h2_real_cast rfl rfl hb_tot (by rw [hspc]) hsol
  · obtain ⟨lo, hlo_def⟩ : ∃ x, x = max (max (f2 - 1) (vp - m + 1 + 1)) (max (k * m + 1) (vp - m + 1 + c2.sum + 1)) := ⟨_, rfl⟩
    obtain ⟨hi, hhi_def⟩ : ∃ x, x = min (f2 - 1 + (s - (m - 3))) (min (k * m + m - 1) (vp - m + 1 + c2.sum + v - 1)) := ⟨_, rfl⟩
    have hlo_le_hi : lo ≤ hi := by rw [hlo_def, hhi_def]; exact hov
    have hlo_b : f2 - 1 ≤ lo ∧ vp - m + 2 ≤ lo ∧ k * m + 1 ≤ lo ∧ vp - m + 1 + c2.sum + 1 ≤ lo := by
      rw [hlo_def]
      exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
        le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
    have hhi_b : hi ≤ f2 - 1 + (s - (m - 3)) ∧ hi ≤ k * m + m - 1 ∧ hi ≤ vp - m + 1 + c2.sum + v - 1 := by
      rw [hhi_def]
      exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have hd2_ex : ∃ d2, lo ≤ d2 ∧ d2 ≤ hi ∧ 3 ≤ (m - (d2 - k * m)) + (v - (d2 - (vp - m + 1 + c2.sum))) := by
      by_cases hlt : lo < hi
      · refine ⟨lo, le_rfl, le_of_lt hlt, ?_⟩
        clear * - hlt hlo_b hhi_b hm3 hvp3 hvp_v; omega
      · refine ⟨lo, le_rfl, hlo_le_hi, ?_⟩
        by_contra hbad
        have h1 : lo = k * m + m - 1 := by clear * - hbad hlo_b hhi_b hlo_le_hi hm3 hvp3 hvp_v; omega
        have h2 : lo = vp - m + 1 + c2.sum + v - 1 := by clear * - hbad hlo_b hhi_b hlo_le_hi hm3 hvp3 hvp_v; omega
        have hlo_or : lo = f2 - 1 ∨ lo = vp - m + 2 ∨ lo = k * m + 1 ∨ lo = vp - m + 1 + c2.sum + 1 := by
          rw [hlo_def]; clear * -; omega
        rcases hlo_or with h | h | h | h
        · have h2k : 2 * k ≤ k * m := by nlinarith only [hm3]
          have h2c : 2 * c2.card ≤ c2.sum := h2_ms_ge_sum hc2_2
          clear * - h h1 h2 h2k h2c hkkc hf2 hm3 hvp3 hvp_v hmlt; omega
        · clear * - h h2 hvp3 hvp_v; omega
        · clear * - h h1 hm3; omega
        · clear * - h h2 hvp3 hvp_v; omega
    rcases hd2_ex with ⟨d2, hd1, hd2, hwv1⟩
    set w2 := d2 - k * m
    set v2 := d2 - (vp - m + 1 + c2.sum)
    have hw2_1 : 1 ≤ w2 := by clear * - hd1 hlo_b; dsimp only [w2]; omega
    have hv2_1 : 1 ≤ v2 := by clear * - hd1 hlo_b; dsimp only [v2]; omega
    have hwv_ne : w2 ≠ v2 := by clear * - heq hb2_s hd1 hlo_b; dsimp only [w2, v2]; omega
    have ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ b2) (v2 ::ₘ (vp - m + 1) ::ₘ c2) w2 v2 := by
      rcases hgcd (by simpa [Multiset.sum_cons] using heq) with hb0 | hc0 | hgl_gcd
      · have hr := h2_hasR1Edge_h0_star_c (d := d2) (cr := (vp - m + 1) ::ₘ c2) hw2_1 hv2_1
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; clear * - hmlt; omega; exact hc2_2 u hu')
          Multiset.cons_ne_zero
          (by rw [hb0, Multiset.sum_zero] at hb2_s; dsimp only [w2]; clear * - hb2_s; omega)
          (by simp only [Multiset.sum_cons]; dsimp only [v2]; clear * - hv2_1 hd1 hlo_b; omega)
        rw [hb0]
        exact hasR1Edge_cast rfl (by
          have := congrArg Multiset.card hb0; simp only [b2, Multiset.card_replicate, Multiset.card_zero] at this
          simp only [Multiset.card_cons]; clear * - this hkkc hf2; omega) hr
      · exact absurd hc0 Multiset.cons_ne_zero
      · have hr := hasR1Edge_h0_of_h3_ne (d := d2) (w := w2) (v := v2)
          (br := b2) (cr := (vp - m + 1) ::ₘ c2) hw2_1 hv2_1 hwv_ne hb2_2
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; clear * - hmlt; omega; exact hc2_2 u hu')
          (by rw [hb2_s]; clear * - hw2_1 hd1 hlo_b; dsimp only [w2]; omega)
          (by simp only [Multiset.sum_cons]; clear * - hv2_1 hd1 hlo_b; dsimp only [v2]; omega) hgl_gcd
        exact hasR1Edge_cast rfl (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hkkc hf2; omega) hr
    have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := m) (y0 := vp)
      (w := m) (v := v) (w1 := m - w2) (w2 := w2) (v1 := v - v2) (v2 := v2) (d2 := d2)
      (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
      hf1 hf2 hs1 hpqs hm3 hmvp (by rwa [← hx0_e])
      (le_trans hlo_b.1 hd1) (le_trans hd2 hhi_b.1)
      (by clear * - hd2 hhi_b hm3; dsimp only [w2]; omega) hw2_1
      (by clear * - hd2 hhi_b hvp3 hvp_v; dsimp only [v2]; omega) hv2_1
      (by clear * - hd1 hd2 hlo_b hhi_b hm3; dsimp only [w2]; omega)
      (by clear * - hd1 hd2 hlo_b hhi_b hvp3 hvp_v; dsimp only [v2]; omega) hwv1
      (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
      (by clear * - hrm2 hrb_mul hb1_s hd1 hd2 hlo_b hhi_b hm3; dsimp only [w2]; omega)
      (by clear * - hLc2_sum hc_s_eq hd1 hd2 hlo_b hhi_b hvp3 hvp_v hmvp; dsimp only [v2]; omega)
      (by simp only [b1, Multiset.card_replicate]; clear * - hcard hc_c_eq hkkc hk_le hf1 hf2; omega) ht2
    exact h2_real_cast rfl rfl hb_tot (by rw [hspc]) hgl

/-- `vp < m` branch of `h2_a2_opwb_finish_split`. -/
private lemma h2_a2_opwb_finish_lt {d f1 f2 s m r vp v k : ℕ} {Lc2 : List ℕ} {c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v) (hm_ne_vp : m ≠ vp)
    (ht_s : min m vp - 3 ≤ s)
    (hLc2_b : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (hrm2 : (r - 2) * m + 2 * m = d) (hLc2_sum : Lc2.sum + vp + v = d)
    (hcard : (r - 2) + Lc2.length = f1 + f2 - 6)
    (hspc : (Lc2 : Multiset ℕ) = c1 + c2)
    (hk_le : k ≤ r - 2) (hkkc : k + c2.card = f2 - 3)
    (hov : let x0 := min m vp; let big := max m vp; let ex := big - x0 + 1
      let sB := (if m ≤ vp then 0 else ex) + k * m
      let sC := (if m ≤ vp then ex else 0) + c2.sum
      max (max (f2 - 1) (ex + 1)) (max (sB + 1) (sC + 1)) ≤
        min (f2 - 1 + (s - (x0 - 3))) (min (sB + m - 1) (sC + v - 1)))
    (hgcd : let x0 := min m vp; let big := max m vp; let ex := big - x0 + 1
      let b2' := if m ≤ vp then Multiset.replicate k m else ex ::ₘ Multiset.replicate k m
      let c2' := if m ≤ vp then ex ::ₘ c2 else c2
      b2'.sum ≠ c2'.sum →
      b2' = 0 ∨ c2' = 0 ∨ (b2' + c2').gcd * (b2'.card + c2'.card) ≤ max b2'.sum c2'.sum)
    (hmvp : ¬ m ≤ vp) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ vp ::ₘ (Lc2 : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set x0 := min m vp
  set big := max m vp
  set ex := big - x0 + 1
  have hex2 : 2 ≤ ex := by dsimp only [ex, x0, big]; clear * - hm_ne_vp; omega
  set b1 := Multiset.replicate (r - 2 - k) m
  set b2 := Multiset.replicate k m
  have hspb : Multiset.replicate (r - 2) m = b1 + b2 := by
    dsimp only [b1, b2]; rw [← Multiset.replicate_add]; congr 1; exact (Nat.sub_add_cancel hk_le).symm
  have hb_tot : m ::ₘ m ::ₘ (b1 + b2) = Multiset.replicate r m := by
    rw [← hspb, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; clear * - hr3; omega
  have hb2_s : b2.sum = k * m := by simp [b2, Multiset.sum_replicate, smul_eq_mul]
  have hb1_s : b1.sum = (r - 2 - k) * m := by simp [b1, Multiset.sum_replicate, smul_eq_mul]
  have hrb_mul : (r - 2 - k) * m + k * m = (r - 2) * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
  have hc_s_eq : c1.sum + c2.sum = Lc2.sum := by
    have := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at this; clear * - this; omega
  have hc_c_eq : c1.card + c2.card = Lc2.length := by
    have := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at this; clear * - this; omega
  have hb1_3 : ∀ u ∈ b1, 3 ≤ u := fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; exact hm3
  have hb1_2 : ∀ u ∈ b1, 2 ≤ u := fun u hu => le_trans (by decide) (hb1_3 u hu)
  have hb2_2 : ∀ u ∈ b2, 2 ≤ u := fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; clear * - hm3; omega
  have hc1_2 : ∀ u ∈ c1, 2 ≤ u := fun u hu => (hLc2_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
  have hc2_2 : ∀ u ∈ c2, 2 ≤ u := fun u hu => (hLc2_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu)))).1
  have hvplt : vp < m := by clear * - hmvp; omega
  have hx0_e : x0 = vp := min_eq_right (le_of_lt hvplt)
  have hbig_e : big = m := max_eq_left (le_of_lt hvplt)
  dsimp only at hov hgcd
  simp only [hmvp, ↓reduceIte, zero_add, hx0_e, hbig_e] at hov hgcd
  by_cases heq : (m - vp + 1) + b2.sum = c2.sum
  · have hsol := h2_a2_opwb_eq_to_dir (d := d) (f1 := f1) (f2 := f2) (s := s) (wp := vp) (vp := m) (w := v) (v := m)
      (b1 := c1) (b2 := c2) (c1 := b1) (c2 := b2)
      hf1 hf2 hs1 hpqs hvp3 hvp_v le_rfl hvplt hc1_2 hc2_2 hb1_2 hb2_2 (Or.inr hb1_3)
      (by simp only [b2, Multiset.card_replicate]; clear * - hkkc; omega)
      (by simp only [b1, Multiset.card_replicate]; clear * - hcard hc_c_eq hkkc hk_le hf1 hf2; omega)
      heq.symm (by clear * - hLc2_sum hc_s_eq; omega) (by clear * - hrm2 hrb_mul hb1_s hb2_s; omega)
    exact h2_swap_bc (h2_real_cast rfl rfl (by rw [hspc]) hb_tot hsol)
  · obtain ⟨lo, hlo_def⟩ : ∃ x, x = max (max (f2 - 1) (m - vp + 1 + 1)) (max (m - vp + 1 + k * m + 1) (c2.sum + 1)) := ⟨_, rfl⟩
    obtain ⟨hi, hhi_def⟩ : ∃ x, x = min (f2 - 1 + (s - (vp - 3))) (min (m - vp + 1 + k * m + m - 1) (c2.sum + v - 1)) := ⟨_, rfl⟩
    have hlo_le_hi : lo ≤ hi := by rw [hlo_def, hhi_def]; exact hov
    have hlo_b : f2 - 1 ≤ lo ∧ m - vp + 2 ≤ lo ∧ m - vp + 1 + k * m + 1 ≤ lo ∧ c2.sum + 1 ≤ lo := by
      rw [hlo_def]
      exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
        le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
    have hhi_b : hi ≤ f2 - 1 + (s - (vp - 3)) ∧ hi ≤ m - vp + 1 + k * m + m - 1 ∧ hi ≤ c2.sum + v - 1 := by
      rw [hhi_def]
      exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have hd2_ex : ∃ d2, lo ≤ d2 ∧ d2 ≤ hi ∧ 3 ≤ (m - (d2 - (m - vp + 1 + k * m))) + (v - (d2 - c2.sum)) := by
      by_cases hlt : lo < hi
      · refine ⟨lo, le_rfl, le_of_lt hlt, ?_⟩
        clear * - hlt hlo_b hhi_b hm3 hvp3 hvp_v; omega
      · refine ⟨lo, le_rfl, hlo_le_hi, ?_⟩
        by_contra hbad
        have h1 : lo = m - vp + 1 + k * m + m - 1 := by clear * - hbad hlo_b hhi_b hlo_le_hi hm3 hvp3 hvp_v; omega
        have h2 : lo = c2.sum + v - 1 := by clear * - hbad hlo_b hhi_b hlo_le_hi hm3 hvp3 hvp_v; omega
        have hlo_or : lo = f2 - 1 ∨ lo = m - vp + 2 ∨ lo = m - vp + 1 + k * m + 1 ∨ lo = c2.sum + 1 := by
          rw [hlo_def]; clear * -; omega
        rcases hlo_or with h | h | h | h
        · have h2k : 2 * k ≤ k * m := by nlinarith only [hm3]
          have h2c : 2 * c2.card ≤ c2.sum := h2_ms_ge_sum hc2_2
          clear * - h h1 h2 h2k h2c hkkc hf2 hm3 hvp3 hvp_v hvplt; omega
        · clear * - h h1 hm3; omega
        · clear * - h h1 hm3; omega
        · clear * - h h2 hvp3 hvp_v; omega
    rcases hd2_ex with ⟨d2, hd1, hd2, hwv1⟩
    set w2 := d2 - (m - vp + 1 + k * m)
    set v2 := d2 - c2.sum
    have hw2_1 : 1 ≤ w2 := by clear * - hd1 hlo_b; dsimp only [w2]; omega
    have hv2_1 : 1 ≤ v2 := by clear * - hd1 hlo_b; dsimp only [v2]; omega
    have hwv_ne : w2 ≠ v2 := by clear * - heq hb2_s hd1 hlo_b; dsimp only [w2, v2]; omega
    have ht2 : HasR1Edge d2 (f2 - 1) (v2 ::ₘ c2) (w2 ::ₘ (m - vp + 1) ::ₘ b2) v2 w2 := by
      rcases hgcd (by simpa [Multiset.sum_cons] using heq) with hb0 | hc0 | hgl_gcd
      · exact absurd hb0 Multiset.cons_ne_zero
      · have hr := h2_hasR1Edge_h0_star_c (d := d2) (cr := (m - vp + 1) ::ₘ b2) hv2_1 hw2_1
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; clear * - hvplt; omega; exact hb2_2 u hu')
          Multiset.cons_ne_zero
          (by dsimp only [v2]; rw [hc0, Multiset.sum_zero, Nat.sub_zero])
          (by simp only [Multiset.sum_cons, hb2_s]; dsimp only [w2]; clear * - hw2_1 hd1 hlo_b; omega)
        rw [hc0]
        exact hasR1Edge_cast rfl (by
          have := congrArg Multiset.card hc0; simp only [Multiset.card_zero] at this
          simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - this hkkc hf2; omega) hr
      · have hr := hasR1Edge_h0_of_h3_ne (d := d2) (w := v2) (v := w2)
          (br := c2) (cr := (m - vp + 1) ::ₘ b2) hv2_1 hw2_1 (Ne.symm hwv_ne) hc2_2
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; clear * - hvplt; omega; exact hb2_2 u hu')
          (by clear * - hv2_1 hd1 hlo_b; dsimp only [v2]; omega)
          (by simp only [Multiset.sum_cons, hb2_s]; clear * - hw2_1 hd1 hlo_b; dsimp only [w2]; omega)
          (by rw [add_comm c2 _, add_comm c2.card _, max_comm c2.sum _]; exact hgl_gcd)
        exact hasR1Edge_cast rfl (by simp only [b2, Multiset.card_replicate, Multiset.card_cons]; clear * - hkkc hf2; omega) hr
    have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := vp) (y0 := m)
      (w := v) (v := m) (w1 := v - v2) (w2 := v2) (v1 := m - w2) (v2 := w2) (d2 := d2)
      (b1 := c1) (b2 := c2) (c1 := b1) (c2 := b2)
      hf1 hf2 hs1 hpqs hvp3 (le_of_lt hvplt) (by rwa [← hx0_e])
      (le_trans hlo_b.1 hd1) (le_trans hd2 hhi_b.1)
      (by clear * - hd2 hhi_b hvp3 hvp_v; dsimp only [v2]; omega) hv2_1
      (by clear * - hd2 hhi_b hm3; dsimp only [w2]; omega) hw2_1
      (by clear * - hd1 hd2 hlo_b hhi_b hvp3 hvp_v; dsimp only [v2]; omega)
      (by clear * - hd1 hd2 hlo_b hhi_b hm3; dsimp only [w2]; omega) (by clear * - hwv1; omega)
      (fun u hu => by have := hc1_2 u hu; omega) (fun u hu => by have := hb1_2 u hu; omega)
      (by clear * - hLc2_sum hc_s_eq hd1 hd2 hlo_b hhi_b hvp3 hvp_v; dsimp only [v2]; omega)
      (by clear * - hrm2 hrb_mul hb1_s hd1 hd2 hlo_b hhi_b hm3 hvplt; dsimp only [w2]; omega)
      (by simp only [b1, Multiset.card_replicate]; clear * - hcard hc_c_eq hkkc hk_le hf1 hf2; omega) ht2
    exact h2_swap_bc (h2_real_cast rfl rfl (by rw [hspc]) hb_tot hgl)

/-- Solves `opWB(min(m, vp), max(m, vp))` at an explicit `(k, f2)` with an explicit `c2` split of `Lc2`
    when `sB ≠ sC` and GCD holds (`g * (b2.card + c2.card) ≤ max sB sC`), OR when `sB = sC` via `h2_a2_opwb_eq_to_dir`! -/
private lemma h2_a2_opwb_finish_split {d f1 f2 s m r vp v k : ℕ} {Lc2 : List ℕ} {c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v) (hm_ne_vp : m ≠ vp)
    (ht_s : min m vp - 3 ≤ s)
    (hLc2_b : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (hrm2 : (r - 2) * m + 2 * m = d) (hLc2_sum : Lc2.sum + vp + v = d)
    (hcard : (r - 2) + Lc2.length = f1 + f2 - 6)
    (hspc : (Lc2 : Multiset ℕ) = c1 + c2)
    (hk_le : k ≤ r - 2) (hkkc : k + c2.card = f2 - 3)
    (hov : let x0 := min m vp; let big := max m vp; let ex := big - x0 + 1
      let sB := (if m ≤ vp then 0 else ex) + k * m
      let sC := (if m ≤ vp then ex else 0) + c2.sum
      max (max (f2 - 1) (ex + 1)) (max (sB + 1) (sC + 1)) ≤
        min (f2 - 1 + (s - (x0 - 3))) (min (sB + m - 1) (sC + v - 1)))
    (hgcd : let x0 := min m vp; let big := max m vp; let ex := big - x0 + 1
      let b2' := if m ≤ vp then Multiset.replicate k m else ex ::ₘ Multiset.replicate k m
      let c2' := if m ≤ vp then ex ::ₘ c2 else c2
      b2'.sum ≠ c2'.sum →
      b2' = 0 ∨ c2' = 0 ∨ (b2' + c2').gcd * (b2'.card + c2'.card) ≤ max b2'.sum c2'.sum) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ vp ::ₘ (Lc2 : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  by_cases hmvp : m ≤ vp
  · exact h2_a2_opwb_finish_le hf1 hf2 hs1 hpqs hm3 hr3 hvp3 hvp_v hm_ne_vp ht_s hLc2_b hrm2 hLc2_sum hcard hspc hk_le hkkc hov hgcd hmvp
  · exact h2_a2_opwb_finish_lt hf1 hf2 hs1 hpqs hm3 hr3 hvp3 hvp_v hm_ne_vp ht_s hLc2_b hrm2 hLc2_sum hcard hspc hk_le hkkc hov hgcd hmvp

/-- `m = 3, 3 ∈ c1` sub-branch of `h2_a2_card4_eq_m3_in`. -/
private lemma h2_a2_card4_eq_m3_in_c1 {d f1 f2 s m r v k : ℕ}
    {Lc : List ℕ} {bf cf c1 c2 b1 b2 c2_tot : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hb_tot : m ::ₘ (bf + Multiset.replicate (r - 2) m) = Multiset.replicate r m)
    (hb2_def : b2 = bf + Multiset.replicate k m) (hc2_tot_def : c2_tot = cf + c2)
    (hspb : bf + Multiset.replicate (r - 2) m = b1 + b2)
    (hspc_tot : cf + (Lc : Multiset ℕ) = c1 + c2_tot)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2_tot, 2 ≤ u)
    (hc2_sum : c2_tot.sum = cf.sum + c2.sum) (heq_tot : b2.sum = c2_tot.sum)
    (hb1_sum : b1.sum + b2.sum + m = d) (hc1_sum : c1.sum + c2_tot.sum + v = d)
    (hcard2_tot : b2.card + c2_tot.card = f2 - 1) (hcard1_tot : b1.card + c1.card = f1 - 3)
    (hm_eq3 : m = 3) (hbf3 : bf = {3}) (hcf2 : cf = {2})
    (hv4 : 4 ≤ v) (hk1 : 1 ≤ k) (hb1_s3 : b1.sum = 3 * b1.card) (h3_in_c1 : 3 ∈ c1) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set c1_new : Multiset ℕ := 2 ::ₘ c1.erase 3
  set c2_new : Multiset ℕ := 3 ::ₘ c2
  have hc_split : cf + (Lc : Multiset ℕ) = c1_new + c2_new := by
    rw [hspc_tot, hc2_tot_def, hcf2]; dsimp only [c1_new, c2_new]
    calc c1 + (2 ::ₘ c2) = (3 ::ₘ c1.erase 3) + (2 ::ₘ c2) := by rw [Multiset.cons_erase h3_in_c1]
      _ = 2 ::ₘ 3 ::ₘ (c1.erase 3 + c2) := by simp only [Multiset.cons_add, Multiset.add_cons]
      _ = 2 ::ₘ c1.erase 3 + (3 ::ₘ c2) := by simp only [Multiset.cons_add, Multiset.add_cons]; rw [Multiset.cons_swap]
  have hc2_new_s : c2_new.sum = b2.sum + 1 := by
    simp only [c2_new, Multiset.sum_cons]
    rw [hcf2, Multiset.sum_singleton] at hc2_sum; clear * - hc2_sum heq_tot; omega
  have hc1_new_s : c1_new.sum + 1 = c1.sum := by
    have h := congrArg Multiset.sum (Multiset.cons_erase h3_in_c1)
    simp only [c1_new, Multiset.sum_cons] at h ⊢; clear * - h; omega
  have hc1_new_c : c1_new.card = c1.card := by
    have h := congrArg Multiset.card (Multiset.cons_erase h3_in_c1)
    simp only [c1_new, Multiset.card_cons] at h ⊢; clear * - h; omega
  have hc1_s2 : 2 * c1.card + 1 ≤ c1.sum := by
    have h1 := congrArg Multiset.sum (Multiset.cons_erase h3_in_c1)
    have h2 := congrArg Multiset.card (Multiset.cons_erase h3_in_c1)
    have h3 := h2_ms_ge_sum (m := c1.erase 3) (k := 2) (fun z hz => hc1_2 z ((Multiset.cons_erase h3_in_c1) ▸ Multiset.mem_cons_of_mem hz))
    simp only [Multiset.sum_cons, Multiset.card_cons] at h1 h2; clear * - h1 h2 h3; omega
  have hc1_c1 : 1 ≤ c1.card := by
    have h := congrArg Multiset.card (Multiset.cons_erase h3_in_c1); simp only [Multiset.card_cons] at h; clear * - h; omega
  have hb1_ge2 : 2 ≤ b1.card := by clear * - hb1_s3 hc1_s2 hc1_c1 hb1_sum hc1_sum heq_tot hm_eq3 hv4; omega
  set d2 := b2.sum + 2
  have hd2_lo : f2 ≤ d2 := by
    have h2c : 2 * c2_tot.card ≤ c2_tot.sum := h2_ms_ge_sum hc2_2
    have h3b : 3 * b2.card = b2.sum := by
      simp [hb2_def, hbf3, hm_eq3, Multiset.sum_replicate, smul_eq_mul, mul_comm]; omega
    have hb2_c : 2 ≤ b2.card := by simp [hb2_def, hbf3]; clear * - hk1; omega
    dsimp only [d2]; clear * - h2c h3b hb2_c hcard2_tot heq_tot; omega
  have hd2_hi : d2 ≤ f2 + s := by
    dsimp only [d2]; clear * - hb1_s3 hc1_s2 hb1_ge2 hb1_sum hc1_sum heq_tot hm_eq3 hv4 hcard1_tot hpqs; omega
  have ht2 : HasR1Edge d2 f2 (2 ::ₘ b2) (1 ::ₘ c2_new) 2 1 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 2) (v2 := 1)
      (b2 := b2) (c2 := c2_new) (by decide) le_rfl hb2_2
      (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; decide; exact hc2_2 u (hc2_tot_def ▸ Multiset.mem_add.mpr (Or.inr hu')))
      (by dsimp only [d2]; clear * -; omega) (by dsimp only [d2]; clear * - hc2_new_s; omega) (Or.inl hc2_new_s.symm)
    exact hasR1Edge_cast rfl (by
      simp only [c2_new, Multiset.card_cons]
      simp only [hc2_tot_def, hcf2, Multiset.card_add, Multiset.card_singleton] at hcard2_tot; clear * - hcard2_tot hf2; omega) hr
  have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := 3) (v := v)
    (w1 := 1) (w2 := 2) (v1 := v - 1) (v2 := 1) (d2 := d2)
    (b1 := b1) (b2 := b2) (c1 := c1_new) (c2 := c2_new)
    hf1 hf2 hs1 hpqs hd2_lo hd2_hi le_rfl (by decide) (by clear * - hv4; omega) le_rfl rfl (by clear * - hv4; omega) (by clear * - hv4; omega)
    (fun u hu => by have := hb1_2 u hu; clear * - this; omega)
    (fun u hu => by
      rcases Multiset.mem_cons.mp hu with rfl | hu'; decide
      have := hc1_2 u ((Multiset.cons_erase h3_in_c1) ▸ Multiset.mem_cons_of_mem hu'); clear * - this; omega)
    (by dsimp only [d2]; clear * - hb1_sum hm_eq3; omega)
    (by dsimp only [d2]; clear * - hc1_new_s hc1_sum heq_tot hv4; omega)
    (by simp only [Multiset.card_cons]; clear * - hc1_new_c hcard1_tot hf1; omega) ht2
  exact h2_real_cast rfl rfl (by rw [← hm_eq3, ← hspb, hb_tot]) (by rw [hc_split]) hgl

/-- `m = 3, 3 ∈ c2` sub-branch of `h2_a2_card4_eq_m3_in`. -/
private lemma h2_a2_card4_eq_m3_in_c2 {d f1 f2 s m r M v k kc : ℕ}
    {Lc : List ℕ} {cf c1 c2 b1 b2 c2_tot : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hr3 : 3 ≤ r) (hv3 : 3 ≤ v) (hsL : Lc.Pairwise (· ≤ ·)) (hM2 : 2 ≤ M)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ v)
    (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : (r - 2) + Lc.length = f1 + f2 - 6)
    (hkc_le : kc ≤ Lc.length) (hkkc : k + kc = f2 - 3)
    (hspc : (Lc : Multiset ℕ) = c1 + c2) (hc2c : c2.card = kc) (hc2s : c2.sum = minSum Lc kc)
    (hb1_def : b1 = Multiset.replicate ((r - 2) - k) m)
    (hc2_tot_def : c2_tot = cf + c2)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u)
    (hb1_sum : b1.sum + b2.sum + m = d) (hc1_sum : c1.sum + c2_tot.sum + v = d)
    (heq_tot : b2.sum = c2_tot.sum) (hcard1_tot : b1.card + c1.card = f1 - 3)
    (hc2_2_or_m : ∀ z ∈ c2_tot, z = 2 ∨ z = m)
    (hm_eq3 : m = 3) (hcf2 : cf = {2}) (hrm2 : (r - 2) * 3 + 2 * 3 = d)
    (hv4 : 4 ≤ v) (h3_in_Lc : 3 ∈ Lc) (h3k_eq : 3 * (k + 1) = 2 + minSum Lc kc)
    (hkc2 : 2 ≤ kc) (hb1_s3 : b1.sum = 3 * b1.card) (h3_in_c1 : 3 ∉ c1) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have h3_in_c2 : 3 ∈ c2 := by
    rcases Multiset.mem_add.mp (hspc ▸ Multiset.mem_coe.mpr h3_in_Lc) with h | h
    · exact absurd h h3_in_c1
    · exact h
  rcases h2_sorted_erase hsL h3_in_Lc with ⟨L3, hL3_s, hL3_eq, hL3_len, hL3_sum, hL3_sub⟩
  set Lmm : List ℕ := 2 :: L3
  have hLmm_s : Lmm.Pairwise (· ≤ ·) := by
    simp only [Lmm, List.pairwise_cons]
    exact ⟨fun z hz => le_trans hM2 (hLc_b z (hL3_sub z hz)).1, hL3_s⟩
  have hLmm_b : ∀ z ∈ Lmm, 2 ≤ z ∧ z ≤ v := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz'; exact ⟨le_rfl, by clear * - hv3; omega⟩
    exact ⟨le_trans hM2 (hLc_b z (hL3_sub z hz')).1, (hLc_b z (hL3_sub z hz')).2⟩
  have hc_eq_mm : v ::ₘ (cf + (Lc : Multiset ℕ)) = v ::ₘ 3 ::ₘ (Lmm : Multiset ℕ) := by
    rw [hcf2, hL3_eq, Multiset.singleton_add]; congr 1; exact Multiset.cons_swap 2 3 _
  have hLmm_sum : Lmm.sum + 3 + v = d := by
    have h := congrArg Multiset.sum hc_eq_mm; simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe] at h
    clear * - h hc_sum; omega
  have hLmm_len : Lmm.length = Lc.length := by simp [Lmm]; clear * - hL3_len hkc2 hkc_le; omega
  have hL3_eq_c : c1 + c2.erase 3 = (L3 : Multiset ℕ) := by
    have h3 : 3 ::ₘ (c1 + c2.erase 3) = 3 ::ₘ (L3 : Multiset ℕ) := by
      calc 3 ::ₘ (c1 + c2.erase 3) = c1 + (3 ::ₘ c2.erase 3) := (Multiset.add_cons 3 c1 _).symm
        _ = c1 + c2 := by rw [Multiset.cons_erase h3_in_c2]
        _ = (Lc : Multiset ℕ) := hspc.symm
        _ = 3 ::ₘ (L3 : Multiset ℕ) := hL3_eq
    exact (Multiset.cons_inj_right 3).mp h3
  have hmn_mm_le : 1 + minSum Lmm (kc - 1) ≤ 3 * (k + 1) - 1 := by
    have h1 : minSum Lmm (kc - 1) = 2 + minSum L3 (kc - 2) := by
      cases kc with | zero => clear * - hkc2; omega | succ j =>
        cases j with | zero => clear * - hkc2; omega | succ j' => simp [Lmm, minSum]
    have hmn3 := h2_minSum_le_submultiset_sum0 (k := kc - 1) (hL3_eq_c ▸ Multiset.le_add_left _ _) (by
      have h := congrArg Multiset.card (Multiset.cons_erase h3_in_c2); simp only [Multiset.card_cons] at h; clear * - h hc2c; omega)
    rw [h2_sorted_sort_eq hL3_s] at hmn3
    have hstep : minSum L3 (kc - 2) + 2 ≤ minSum L3 (kc - 1) := by
      rcases h2_minSum_split L3 (k := kc - 1) (by clear * - hL3_len hkc2 hkc_le; omega) with ⟨q1, q2, hspq, hq2c, hq2s⟩
      have hne : q2 ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hq2c; clear * - hq2c hkc2; omega
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, hu⟩
      have hu2 : 2 ≤ u := le_trans hM2 (hLc_b u (hL3_sub u (Multiset.mem_coe.mp (hspq ▸ Multiset.mem_add.mpr (Or.inr hu))))).1
      have hle2 : q2.erase u ≤ (L3 : Multiset ℕ) := le_trans (Multiset.erase_le u q2) (by rw [hspq]; exact Multiset.le_add_left _ _)
      have hmn2 := h2_minSum_le_submultiset_sum0 (k := kc - 2) hle2 (by
        have h := congrArg Multiset.card (Multiset.cons_erase hu); simp only [Multiset.card_cons] at h; clear * - h hq2c; omega)
      rw [h2_sorted_sort_eq hL3_s] at hmn2
      have h := congrArg Multiset.sum (Multiset.cons_erase hu); simp only [Multiset.sum_cons] at h; clear * - h hmn2 hq2s hu2; omega
    have h := congrArg Multiset.sum (Multiset.cons_erase h3_in_c2); simp only [Multiset.sum_cons] at h
    clear * - h h1 hmn3 hstep hc2s h3k_eq; omega
  have hmx_mm_ok : 3 * (k + 1) + 1 ≤ 1 + maxSum Lmm (kc - 1) + v - 1 ∧
      3 * (k + 1) + 1 ≤ f2 - 1 + s ∧ k + 1 ≤ r - 2 := by
    by_cases hc1_0 : c1 = 0
    · have hb1_ge1 : 1 ≤ b1.card := by rw [hc1_0, Multiset.card_zero, add_zero] at hcard1_tot; clear * - hcard1_tot hf1; omega
      have hv6 : 6 ≤ v := by rw [hc1_0, Multiset.sum_zero, zero_add] at hc1_sum; clear * - hb1_s3 hb1_ge1 hb1_sum hc1_sum heq_tot hm_eq3; omega
      have hsub_Lmm : c2.erase 3 ≤ (Lmm : Multiset ℕ) := le_trans (hL3_eq_c ▸ Multiset.le_add_left _ _) (Multiset.le_cons_self _ 2)
      have hmx := submultiset_sum_le_maxSum (k := kc - 1) hsub_Lmm (by
        have h := congrArg Multiset.card (Multiset.cons_erase h3_in_c2); simp only [Multiset.card_cons] at h; clear * - h hc2c; omega)
      rw [h2_sorted_sort_eq hLmm_s] at hmx
      have h3s := congrArg Multiset.sum (Multiset.cons_erase h3_in_c2); simp only [Multiset.sum_cons] at h3s
      have hk1_le : k + 1 ≤ r - 2 := by simp only [hb1_def, Multiset.card_replicate] at hb1_ge1; clear * - hb1_ge1; omega
      have hb2_s_eq : b2.sum = 3 * (k + 1) := by
        have h1 : c2_tot.sum = 2 + c2.sum := by rw [hc2_tot_def, hcf2, Multiset.sum_add, Multiset.sum_singleton]
        clear * - heq_tot h1 hc2s h3k_eq; omega
      refine ⟨by clear * - hmx h3s hc2s h3k_eq hv6; omega,
        by rw [hc1_0, Multiset.card_zero, add_zero] at hcard1_tot; clear * - hb1_s3 hb1_ge1 hb1_sum hb2_s_eq hm_eq3 hcard1_tot hpqs hf1 hf2; omega,
        hk1_le⟩
    · have hc1_ge4 : ∀ u ∈ c1, 4 ≤ u := fun u hu => by
        have hu2 := hc1_2 u hu
        have hu_ne3 : u ≠ 3 := fun h => h3_in_c1 (h ▸ hu)
        by_contra hlt; have hu_eq2 : u = 2 := by clear * - hlt hu2 hu_ne3; omega
        set c2_low := 2 ::ₘ c2.erase 3
        have hle_low : c2_low ≤ (Lc : Multiset ℕ) := by
          rw [hspc, (Multiset.cons_erase (s := c1) (hu_eq2 ▸ hu)).symm, (Multiset.cons_erase h3_in_c2).symm]
          dsimp only [c2_low]; simp only [Multiset.cons_add, Multiset.add_cons]; rw [Multiset.cons_swap]
          exact Multiset.cons_le_cons 2 (le_trans (Multiset.le_add_left _ _) (Multiset.le_cons_self _ 3))
        have hmn_low := h2_minSum_le_submultiset_sum0 (k := kc) hle_low (by
          have h := congrArg Multiset.card (Multiset.cons_erase h3_in_c2)
          simp only [c2_low, Multiset.card_cons] at h ⊢; clear * - h hc2c; omega)
        rw [h2_sorted_sort_eq hsL] at hmn_low
        have h := congrArg Multiset.sum (Multiset.cons_erase h3_in_c2)
        simp only [c2_low, Multiset.sum_cons] at hmn_low; simp only [Multiset.sum_cons] at h
        clear * - h hmn_low hc2s; omega
      have h2_in_c2e : 2 ∈ c2.erase 3 := by
        by_contra h2_not
        have hall3 : ∀ u ∈ c2, u = 3 := fun u hu => by
          by_cases h : u = 3; exact h
          have hm' : u ∈ c2.erase 3 := (Multiset.mem_erase_of_ne h).mpr hu
          rcases hm_eq3 ▸ hc2_2_or_m u (hc2_tot_def ▸ Multiset.mem_add.mpr (Or.inr hu)) with rfl | rfl
          · exact absurd hm' h2_not
          · rfl
        have hrep : c2 = Multiset.replicate kc 3 := Multiset.eq_replicate.mpr ⟨hc2c, hall3⟩
        have hsum3 : c2.sum = 3 * kc := by rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm]
        clear * - hsum3 hc2s h3k_eq; omega
      rcases Multiset.exists_mem_of_ne_zero hc1_0 with ⟨u1, hu1⟩
      have hu1_4 : 4 ≤ u1 := hc1_ge4 u1 hu1
      have hc1_s4 : 4 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_ge4
      have hc1_c1 : 1 ≤ c1.card := by
        have h := congrArg Multiset.card (Multiset.cons_erase hu1); simp only [Multiset.card_cons] at h; clear * - h; omega
      have hb1_ge2 : 2 ≤ b1.card := by clear * - hb1_s3 hc1_s4 hc1_c1 hb1_sum hc1_sum heq_tot hm_eq3 hv4; omega
      set c2_hi : Multiset ℕ := u1 ::ₘ (c2.erase 3).erase 2
      have hle_hi : c2_hi ≤ (Lmm : Multiset ℕ) := by
        have h1 : c2_hi ≤ (L3 : Multiset ℕ) := by
          rw [← hL3_eq_c, (Multiset.cons_erase hu1).symm, Multiset.cons_add]
          exact Multiset.cons_le_cons u1 (le_trans (Multiset.erase_le 2 _) (Multiset.le_add_left _ _))
        exact le_trans h1 (Multiset.le_cons_self _ 2)
      have hmx := submultiset_sum_le_maxSum (k := kc - 1) hle_hi (by
        have h1 := congrArg Multiset.card (Multiset.cons_erase h3_in_c2)
        have h2 := congrArg Multiset.card (Multiset.cons_erase h2_in_c2e)
        simp only [c2_hi, Multiset.card_cons] at h1 h2 ⊢; clear * - h1 h2 hc2c hkc2; omega)
      rw [h2_sorted_sort_eq hLmm_s] at hmx
      have h1 := congrArg Multiset.sum (Multiset.cons_erase h3_in_c2)
      have h2 := congrArg Multiset.sum (Multiset.cons_erase h2_in_c2e)
      simp only [c2_hi, Multiset.sum_cons] at hmx; simp only [Multiset.sum_cons] at h1 h2
      have hk1_le : k + 1 ≤ r - 2 := by simp only [hb1_def, Multiset.card_replicate] at hb1_ge2; clear * - hb1_ge2; omega
      have hb2_s_eq : b2.sum = 3 * (k + 1) := by
        have h3 : c2_tot.sum = 2 + c2.sum := by rw [hc2_tot_def, hcf2, Multiset.sum_add, Multiset.sum_singleton]
        clear * - heq_tot h3 hc2s h3k_eq; omega
      refine ⟨by clear * - hmx h1 h2 hu1_4 hc2s h3k_eq hv4; omega,
        by clear * - hb1_s3 hc1_s4 hb1_ge2 hb1_sum hc1_sum hb2_s_eq heq_tot hm_eq3 hv4 hcard1_tot hpqs hf1 hf2; omega,
        hk1_le⟩
  have hDlo_ok : f2 - 1 ≤ 3 * (k + 1) + 2 ∧ f2 - 1 ≤ 1 + maxSum Lmm (kc - 1) + v - 1 := by
    have h2kc : 2 * kc ≤ minSum Lc kc := minSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) hkc_le
    clear * - h2kc h3k_eq hkkc hmx_mm_ok hf2; omega
  have hsol := h2_a2_1leaf_opWB_mm_k (d := d) (f1 := f1) (f2 := f2) (s := s) (m := 3) (r := r) (v' := v) (k := k + 1)
    (L := Lmm) hf1 hf2 hs1 hpqs le_rfl hr3 hv3 (Nat.zero_le _) hLmm_s hLmm_b hrm2 hLmm_sum
    (by clear * - hcard hLmm_len; omega) hmx_mm_ok.2.2 (by clear * - hkkc hkc2; omega) (by clear * - hLmm_len hkc_le hkkc hkc2; omega)
    (by rw [show f2 - 3 - (k + 1) = kc - 1 by clear * - hkkc hkc2; omega, Nat.sub_self, Nat.sub_zero]
        clear * - hmn_mm_le hmx_mm_ok hDlo_ok hf2 hs1 hv4; omega)
    (by intro heq' d2 ⟨h1, h2⟩; rw [show f2 - 3 - (k + 1) = kc - 1 by clear * - hkkc hkc2; omega] at h2; clear * - hmn_mm_le heq' h1 h2; omega)
    (by rw [show f2 - 3 - (k + 1) = kc - 1 by clear * - hkkc hkc2; omega]; intro ⟨_, hv3', _, _⟩; clear * - hv3' hv4; omega)
  exact h2_real_cast rfl rfl (by rw [hm_eq3]) (by rw [hc_eq_mm]) hsol

/-- `m = 3, 3 ∈ Lc` branch of `h2_a2_card4_eq_solve`. -/
private lemma h2_a2_card4_eq_m3_in {d f1 f2 s m r M v rb k kc : ℕ}
    {Lc : List ℕ} {bf cf c1 c2 b1 b2 c2_tot : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hr3 : 3 ≤ r) (hv3 : 3 ≤ v) (hsL : Lc.Pairwise (· ≤ ·)) (hM2 : 2 ≤ M)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ v)
    (hb_tot : m ::ₘ (bf + Multiset.replicate rb m) = Multiset.replicate r m)
    (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : rb + Lc.length = f1 + f2 - 6)
    (hkc_le : kc ≤ Lc.length) (hkkc : k + kc = f2 - 3)
    (heq : bf.sum + k * m = cf.sum + minSum Lc kc)
    (hspc : (Lc : Multiset ℕ) = c1 + c2) (hc2c : c2.card = kc) (hc2s : c2.sum = minSum Lc kc)
    (hb1_def : b1 = Multiset.replicate (rb - k) m)
    (hb2_def : b2 = bf + Multiset.replicate k m)
    (hc2_tot_def : c2_tot = cf + c2)
    (hspb : bf + Multiset.replicate rb m = b1 + b2)
    (hspc_tot : cf + (Lc : Multiset ℕ) = c1 + c2_tot)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2_tot, 2 ≤ u)
    (hc2_sum : c2_tot.sum = cf.sum + c2.sum) (heq_tot : b2.sum = c2_tot.sum)
    (hb1_sum : b1.sum + b2.sum + m = d) (hc1_sum : c1.sum + c2_tot.sum + v = d)
    (hcard2_tot : b2.card + c2_tot.card = f2 - 1) (hcard1_tot : b1.card + c1.card = f1 - 3)
    (hc2_2_or_m : ∀ z ∈ c2_tot, z = 2 ∨ z = m)
    (hm_eq3 : m = 3) (hbf3 : bf = {3}) (hcf2 : cf = {2}) (hrb2 : rb = r - 2)
    (hrm2 : (r - 2) * 3 + 2 * 3 = d) (hv4 : 4 ≤ v) (h3_in_Lc : 3 ∈ Lc) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have h3k_eq : 3 * (k + 1) = 2 + minSum Lc kc := by
    rw [hbf3, hcf2, Multiset.sum_singleton, Multiset.sum_singleton, hm_eq3] at heq; clear * - heq; omega
  have hkc2 : 2 ≤ kc := by
    by_contra hlt
    have hkc1' : kc = 1 := by
      by_cases h0 : kc = 0
      · rw [h0] at h3k_eq; simp [minSum] at h3k_eq; omega
      · clear * - hlt h0; omega
    rw [hkc1'] at hc2c; rcases Multiset.card_eq_one.mp hc2c with ⟨u, hu⟩
    have hu_m : u ∈ c2_tot := hc2_tot_def ▸ Multiset.mem_add.mpr (Or.inr (hu ▸ Multiset.mem_singleton_self u))
    have hu23 : u = 2 ∨ u = 3 := hm_eq3 ▸ hc2_2_or_m u hu_m
    rw [hu, Multiset.sum_singleton] at hc2s; clear * - hc2s h3k_eq hu23; omega
  have hk1 : 1 ≤ k := by
    have h := minSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) hkc_le
    clear * - h hkc2 h3k_eq; omega
  have hb1_s3 : b1.sum = 3 * b1.card := by simp [hb1_def, Multiset.sum_replicate, smul_eq_mul, hm_eq3, mul_comm]
  by_cases h3_in_c1 : 3 ∈ c1
  · exact h2_a2_card4_eq_m3_in_c1 hf1 hf2 hs1 hpqs (hrb2 ▸ hb_tot) hb2_def hc2_tot_def (hrb2 ▸ hspb) hspc_tot
      hb1_2 hb2_2 hc1_2 hc2_2 hc2_sum heq_tot hb1_sum hc1_sum hcard2_tot hcard1_tot hm_eq3 hbf3 hcf2 hv4 hk1 hb1_s3 h3_in_c1
  · exact h2_a2_card4_eq_m3_in_c2 hf1 hf2 hs1 hpqs hr3 hv3 hsL hM2 hLc_b hc_sum (hrb2 ▸ hcard) hkc_le hkkc
      hspc hc2c hc2s (hrb2 ▸ hb1_def) hc2_tot_def hc1_2 hb1_sum hc1_sum heq_tot hcard1_tot hc2_2_or_m
      hm_eq3 hcf2 hrm2 hv4 h3_in_Lc h3k_eq hkc2 hb1_s3 h3_in_c1

/-- `m = 3, 3 ∉ Lc` branch of `h2_a2_card4_eq_solve`. -/
private lemma h2_a2_card4_eq_m3_notin {d f1 f2 s m r M y v rb k kc : ℕ}
    {Lc : List ℕ} {bf cf c1 c2 b1 b2 c2_tot : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hv3 : 3 ≤ v) (_hm_s : m - 2 ≤ s)
    (hsL : Lc.Pairwise (· ≤ ·)) (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ v)
    (hb_tot : m ::ₘ (bf + Multiset.replicate rb m) = Multiset.replicate r m)
    (hb_sum : bf.sum + rb * m + m = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hc_r3 : 2 ≤ ((v ::ₘ (cf + (Lc : Multiset ℕ))).filter (3 ≤ ·)).card)
    (hcard : rb + Lc.length = f1 + f2 - 6)
    (hk_le : k ≤ rb) (hkc_le : kc ≤ Lc.length) (hkkc : k + kc = f2 - 3)
    (heq : bf.sum + k * m = cf.sum + minSum Lc kc)
    (hspc : (Lc : Multiset ℕ) = c1 + c2) (hc2c : c2.card = kc) (hc2s : c2.sum = minSum Lc kc)
    (hb1_def : b1 = Multiset.replicate (rb - k) m)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u)
    (hb2_sum : b2.sum = bf.sum + k * m) (heq_tot : b2.sum = c2_tot.sum)
    (hb1_sum : b1.sum + b2.sum + m = d) (hc1_sum : c1.sum + c2_tot.sum + v = d)
    (hcard1_tot : b1.card + c1.card = f1 - 3)
    (hc2_2_or_m : ∀ z ∈ c2_tot, z = 2 ∨ z = m)
    (hc2_tot_def : c2_tot = cf + c2)
    (hm_eq3 : m = 3) (hbf3 : bf = {3}) (hcf2 : cf = {2}) (hrb2 : rb = r - 2)
    (hkc1 : 1 ≤ kc) (hrm2 : (r - 2) * 3 + 2 * 3 = d) (h3_in_Lc : 3 ∉ Lc) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hLc_ne : Lc ≠ [] := by intro h; rw [h, List.length_nil] at hkc_le; omega
  set vp := Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos)
  have hvp_mem : vp ∈ Lc := List.getElem_mem _
  have hvp4 : 4 ≤ vp := by
    by_contra hlt
    have hvp_le3 : vp ≤ 3 := by omega
    have hLc_2 : ∀ z ∈ Lc, z = 2 := fun z hz => by
      have h1 := le_trans hM2 (hLc_b z hz).1
      have h2 : z ≤ vp := by
        rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
        exact list_getElem_mono_of_pairwise hsL (by omega : i ≤ Lc.length - 1) (by omega)
      have h3 : z ≠ 3 := fun h => h3_in_Lc (h ▸ hz)
      omega
    have hfilt : (cf + (Lc : Multiset ℕ)).filter (3 ≤ ·) = 0 := by
      rw [Multiset.filter_eq_nil]; intro z hz
      rcases Multiset.mem_add.mp hz with h1 | h2
      · rw [hcf2] at h1; simp at h1; omega
      · rw [hLc_2 z (Multiset.mem_coe.mp h2)]; decide
    rw [Multiset.filter_cons, if_pos hv3, hfilt] at hc_r3; simp at hc_r3
  have hvp_v : vp ≤ v := (hLc_b vp hvp_mem).2
  have hc2_all2 : ∀ u ∈ c2, u = 2 := fun u hu => by
    rcases hm_eq3 ▸ hc2_2_or_m u (hc2_tot_def ▸ Multiset.mem_add.mpr (Or.inr hu)) with rfl | rfl; rfl
    exact absurd (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu))) h3_in_Lc
  have hc2_s2 : c2.sum = 2 * kc := by
    have hrep : c2 = Multiset.replicate kc 2 := Multiset.eq_replicate.mpr ⟨hc2c, hc2_all2⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have h3k_2kc : 3 * (k + 1) = 2 * (kc + 1) := by
    rw [hbf3, hcf2, Multiset.sum_singleton, Multiset.sum_singleton, hm_eq3] at heq; omega
  have hkc2 : 2 ≤ kc := by omega
  have hk1 : 1 ≤ k := by omega
  have hk1_le : k + 1 ≤ r - 2 := by
    by_contra hgt; have hk_eq : k = r - 2 := by clear * - hgt hk_le hrb2; omega
    have hb1_0 : b1.sum = 0 := by simp [hb1_def, hrb2, hk_eq]
    clear * - hb1_0 hb1_sum hc1_sum heq_tot hm_eq3 hvp4 hvp_v; omega
  have hvp_in_c1 : vp ∈ c1 := by
    have hm' : vp ∈ c1 + c2 := hspc ▸ Multiset.mem_coe.mpr hvp_mem
    rcases Multiset.mem_add.mp hm' with h1 | h2; exact h1; have := hc2_all2 vp h2; clear * - this hvp4; omega
  have hkc_lt_L : kc < Lc.length := by
    have := congrArg Multiset.card (Multiset.cons_erase hvp_in_c1)
    have h1 := congrArg Multiset.card hspc; simp at this h1; clear * - this h1 hc2c; omega
  have hDhi_b : 3 * (k + 1) + 1 ≤ f2 - 1 + s := by
    have hb1_s3 : b1.sum = 3 * b1.card := by simp [hb1_def, Multiset.sum_replicate, smul_eq_mul, hm_eq3, mul_comm]
    have hc1_s4 : 2 * c1.card + 2 ≤ c1.sum := by
      have h1 := congrArg Multiset.sum (Multiset.cons_erase hvp_in_c1)
      have h2 := congrArg Multiset.card (Multiset.cons_erase hvp_in_c1)
      have h3 := h2_ms_ge_sum (m := c1.erase vp) (k := 2) (fun z hz => hc1_2 z ((Multiset.cons_erase hvp_in_c1) ▸ Multiset.mem_cons_of_mem hz))
      simp at h1 h2; clear * - h1 h2 h3 hvp4; omega
    have hb1_ge1 : 1 ≤ b1.card := by simp only [hb1_def, Multiset.card_replicate]; clear * - hk1_le hrb2; omega
    rw [hbf3, Multiset.sum_singleton, hm_eq3] at hb2_sum
    clear * - hb1_s3 hc1_s4 hb1_ge1 hb1_sum hc1_sum heq_tot hb2_sum hm_eq3 hcard1_tot hpqs hvp4 hvp_v; omega
  by_cases hvp5 : 5 ≤ vp
  · -- Step (k + 1, kc - 1) in FORCED_{2, 3}: vp ≥ 5 guarantees b1.card ≥ 3 and 3 + (k+1)*3 + 1 ≤ f2 + s!
    have hmn_step : minSum Lc (kc - 1) = 2 * (kc - 1) := by
      have h1 : ∀ u ∈ Lc.take (kc - 1), u ∈ Lc.take kc := fun u hu => by
        rw [show kc = (kc - 1) + 1 by clear * - hkc2; omega, List.take_add]
        exact List.mem_append_left _ hu
      have hall2 : ∀ u ∈ Lc.take (kc - 1), u = 2 := fun u hu => by
        have hm' : u ∈ Lc.take kc := h1 u hu
        have hsum_eq : (Lc.take kc).sum = 2 * kc := by simpa [minSum] using hc2s.symm.trans hc2_s2
        by_contra hne; have hu3 : 3 ≤ u := by have := le_trans hM2 (hLc_b u (List.mem_of_mem_take hm')).1; clear * - this hne; omega
        rcases List.append_of_mem hm' with ⟨l1, l2, heql⟩
        have hl12 : l1.length + l2.length + 1 = kc := by
          have := congrArg List.length heql; simp only [List.length_take, List.length_append, List.length_cons] at this
          clear * - this hkc_le; omega
        have hs1' := list_length_mul_le_sum (L := l1) (a := 2) (fun z hz => le_trans hM2 (hLc_b z (List.mem_of_mem_take (by rw [heql]; simp [hz]))).1)
        have hs2' := list_length_mul_le_sum (L := l2) (a := 2) (fun z hz => le_trans hM2 (hLc_b z (List.mem_of_mem_take (by rw [heql]; simp [hz]))).1)
        have hsum' := congrArg List.sum heql; simp only [List.sum_append, List.sum_cons] at hsum'
        clear * - hsum_eq hsum' hs1' hs2' hl12 hu3; omega
      have hrep : Lc.take (kc - 1) = List.replicate (kc - 1) 2 := List.eq_replicate_iff.mpr ⟨by simp; clear * - hkc_le; omega, hall2⟩
      simp [minSum, hrep, List.sum_replicate, smul_eq_mul, mul_comm]
    have hmx_step : 2 * (kc - 2) + vp ≤ maxSum Lc (kc - 1) := by
      have hlast : vp ∈ Lc.drop (Lc.length - (kc - 1)) := by
        have hlen : Lc.length - (kc - 1) ≤ Lc.length - 1 := by clear * - hkc2 hkc_le; omega
        have h1 : (Lc.drop (Lc.length - (kc - 1)))[Lc.length - 1 - (Lc.length - (kc - 1))]'(by simp; clear * - hkc2 hkc_le; omega) = vp := by
          simp [vp]; congr 1; clear * - hkc2 hkc_le; omega
        rw [← h1]; exact List.getElem_mem _
      rcases List.append_of_mem hlast with ⟨l1, l2, heql⟩
      have hl12 : l1.length + l2.length + 1 = kc - 1 := by
        have := congrArg List.length heql; simp only [List.length_drop, List.length_append, List.length_cons] at this
        clear * - this hkc2 hkc_le; omega
      have hs1' := list_length_mul_le_sum (L := l1) (a := 2) (fun z hz => le_trans hM2 (hLc_b z (List.mem_of_mem_drop (by rw [heql]; simp [hz]))).1)
      have hs2' := list_length_mul_le_sum (L := l2) (a := 2) (fun z hz => le_trans hM2 (hLc_b z (List.mem_of_mem_drop (by rw [heql]; simp [hz]))).1)
      have hsum' := congrArg List.sum heql; simp only [maxSum, hsum', List.sum_append, List.sum_cons] at *
      clear * - hsum' hs1' hs2' hl12 hkc2; omega
    have hDhi_step : 3 + (k + 1) * 3 + 1 ≤ f2 + s := by
      have hb1_s3 : b1.sum = 3 * b1.card := by simp [hb1_def, Multiset.sum_replicate, smul_eq_mul, hm_eq3, mul_comm]
      have hc1_s4 : 2 * c1.card + (vp - 2) ≤ c1.sum := by
        have h1 := congrArg Multiset.sum (Multiset.cons_erase hvp_in_c1)
        have h2 := congrArg Multiset.card (Multiset.cons_erase hvp_in_c1)
        have h3 := h2_ms_ge_sum (m := c1.erase vp) (k := 2) (fun z hz => hc1_2 z ((Multiset.cons_erase hvp_in_c1) ▸ Multiset.mem_cons_of_mem hz))
        simp at h1 h2; clear * - h1 h2 h3 hvp5; omega
      have hb1_ge3 : 3 ≤ b1.card := by
        have hc1_ge1 : 1 ≤ c1.card := by
          have := congrArg Multiset.card (Multiset.cons_erase hvp_in_c1); simp at this; clear * - this; omega
        clear * - hb1_s3 hc1_s4 hc1_ge1 hb1_sum hc1_sum heq_tot hm_eq3 hvp5 hvp_v; omega
      rw [hbf3, Multiset.sum_singleton, hm_eq3] at hb2_sum
      clear * - hb1_s3 hc1_s4 hb1_ge3 hb1_sum hc1_sum heq_tot hb2_sum hm_eq3 hcard1_tot hpqs hvp5 hvp_v; omega
    have hov_step : max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + (k + 1) * m + 1) (cf.sum + minSum Lc (kc - 1) + 1)) ≤
        min (f2 + s) (min (bf.sum + (k + 1) * m + m - 1) (cf.sum + maxSum Lc (kc - 1) + v - 1)) := by
      rw [hbf3, hcf2, Multiset.sum_singleton, Multiset.sum_singleton, hm_eq3, hmn_step]
      clear * - hDhi_step hmx_step h3k_2kc hkkc hf2 hkc2 hk1 hvp5 hvp_v hs1; omega
    rcases h2_const_overlap_my hf1 hf2 hs1 hpqs hsL hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_cf_card
        (hm_eq3 ▸ hbf_M 3 (hbf3 ▸ Multiset.mem_singleton_self 3)) le_rfl (fun z hz => (hLc_b z hz).1) (fun z hz => (hLc_b z hz).2) hm3 hv3 (by clear * - hvp5 hvp_v hm_eq3; omega)
        hb_sum hc_sum hcard (by clear * - hk1_le hrb2; omega) (by clear * - hkc2 hkc_le; omega) (by clear * - hkkc hkc2; omega) hov_step with hsol | heq'
    · exact h2_real_cast rfl rfl hb_tot rfl hsol
    · exfalso; rw [hbf3, hcf2, Multiset.sum_singleton, Multiset.sum_singleton, hm_eq3, hmn_step] at heq'; clear * - heq' h3k_2kc hkc2; omega
  · -- vp = 4, 4 ≤ v: opWB(3, 4) at (k + 1, kc - 1) with c2' = [2^{kc - 1}] (ex = 2, sB2 = 3*(k+1), sC2 = 2*kc = sB2 - 2)!
    have hvp_eq4 : vp = 4 := by clear * - hvp4 hvp5; omega
    have hv_ge4 : 4 ≤ v := by clear * - hvp_eq4 hvp_v; omega
    rcases h2_sorted_erase hsL hvp_mem with ⟨L4, hL4_s, hL4_eq, hL4_len, hL4_sum, hL4_sub⟩
    set Lc2 : List ℕ := 2 :: L4
    have hLc2_b : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'; exact ⟨le_rfl, by clear * - hv_ge4; omega⟩
      exact ⟨le_trans hM2 (hLc_b z (hL4_sub z hz')).1, (hLc_b z (hL4_sub z hz')).2⟩
    have hc_eq4 : v ::ₘ (cf + (Lc : Multiset ℕ)) = v ::ₘ 4 ::ₘ (Lc2 : Multiset ℕ) := by
      rw [hcf2, hL4_eq, hvp_eq4, Multiset.singleton_add]; congr 1; exact Multiset.cons_swap 2 4 _
    have hLc2_sum : Lc2.sum + 4 + v = d := by
      have := congrArg Multiset.sum hc_eq4; simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe] at this
      clear * - this hc_sum; omega
    have hc2_in_L4 : c2 ≤ (L4 : Multiset ℕ) := by
      have hle : c2 ≤ 4 ::ₘ (L4 : Multiset ℕ) := by rw [← hvp_eq4, ← hL4_eq, hspc]; exact Multiset.le_add_left _ _
      rw [Multiset.le_iff_count]; intro u
      have hu := Multiset.le_iff_count.mp hle u; by_cases h : u = 4
      · subst h; rw [Multiset.count_eq_zero.mpr (fun hm => by have := hc2_all2 4 hm; omega)]; exact Nat.zero_le _
      · rw [Multiset.count_cons_of_ne h] at hu; exact hu
    have h2_c2 : 2 ∈ c2 := by
      rcases Multiset.exists_mem_of_ne_zero (s := c2) (by intro h; rw [h, Multiset.card_zero] at hc2c; clear * - hc2c hkc2; omega) with ⟨u, hu⟩
      exact (hc2_all2 u hu) ▸ hu
    have hsub_c2' : c2.erase 2 ≤ (Lc2 : Multiset ℕ) :=
      le_trans (Multiset.erase_le 2 c2) (le_trans hc2_in_L4 (Multiset.le_cons_self _ 2))
    rcases Multiset.le_iff_exists_add.mp hsub_c2' with ⟨c1', hspc'⟩
    have hc2'_c : (c2.erase 2).card = kc - 1 := by
      have := congrArg Multiset.card (Multiset.cons_erase h2_c2); simp at this; clear * - this hc2c; omega
    have hc2'_s : (c2.erase 2).sum = 2 * (kc - 1) := by
      have := congrArg Multiset.sum (Multiset.cons_erase h2_c2); simp at this; clear * - this hc2_s2; omega
    have hsol := h2_a2_opwb_finish_split (d := d) (f1 := f1) (f2 := f2) (s := s)
      (m := 3) (r := r) (vp := 4) (v := v) (k := k + 1) (Lc2 := Lc2) (c1 := c1') (c2 := c2.erase 2)
      hf1 hf2 hs1 hpqs le_rfl hr3 (by decide) hv_ge4 (by decide) (Nat.zero_le _) hLc2_b hrm2 hLc2_sum
      (by simp only [Lc2, List.length_cons]; clear * - hcard hrb2 hL4_len hkc_lt_L hkc2; omega)
      (by rw [hspc', add_comm]) hk1_le (by clear * - hc2'_c hkkc hkc2; omega)
      (by dsimp only; simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte, zero_add,
            min_eq_left (by decide : (3 : ℕ) ≤ 4), max_eq_right (by decide : (3 : ℕ) ≤ 4)]
          clear * - hDhi_b hc2'_s h3k_2kc hkkc hf2 hkc2 hk1 hv_ge4 hs1; omega)
      (by
        dsimp only; simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte, min_eq_left (by decide : (3 : ℕ) ≤ 4),
          max_eq_right (by decide : (3 : ℕ) ≤ 4)]
        intro _; right; right
        set S := Multiset.replicate (k + 1) 3 + (2 ::ₘ c2.erase 2)
        have h3 : 3 ∈ S := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
        have h2 : 2 ∈ S := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 2 _))
        have hg1 : S.gcd = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right (Multiset.gcd_dvd h2)).mp (Multiset.gcd_dvd h3))
        rw [hg1, one_mul]; simp only [Multiset.card_replicate, Multiset.card_cons, Multiset.sum_replicate, Multiset.sum_cons, smul_eq_mul]
        clear * - hc2'_c hc2'_s h3k_2kc hkc2 hk1; omega)
    exact h2_real_cast rfl rfl (by rw [hm_eq3]) (by rw [hc_eq4]) hsol

/-- Resolves `FIXED_EQ` (`bf.sum + k * m = cf.sum + minSum Lc kc`) in `h2_a2_card4`. -/
private lemma h2_a2_card4_eq_solve {d f1 f2 s m r M y v rb k kc : ℕ}
    {Lc : List ℕ} {bf cf : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hv3 : 3 ≤ v) (hm_s : m - 2 ≤ s)
    (hsL : Lc.Pairwise (· ≤ ·))
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hcases : (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m) ∨
              (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m) ∨
              (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m))
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ v)
    (hb_tot : m ::ₘ (bf + Multiset.replicate rb m) = Multiset.replicate r m)
    (hrm : r * m = d) (hb_sum : bf.sum + rb * m + m = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hc_r3 : 2 ≤ ((v ::ₘ (cf + (Lc : Multiset ℕ))).filter (3 ≤ ·)).card)
    (hc4 : 4 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hwv7 : 7 ≤ m + v)
    (hcard : rb + Lc.length = f1 + f2 - 6)
    (hk_le : k ≤ rb) (hkc_le : kc ≤ Lc.length) (hkkc : k + kc = f2 - 3)
    (heq : bf.sum + k * m = cf.sum + minSum Lc kc) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  rcases h2_minSum_split Lc hkc_le with ⟨c1, c2, hspc, hc2c, hc2s⟩
  set b1 := Multiset.replicate (rb - k) m
  set b2 := bf + Multiset.replicate k m
  set c2_tot := cf + c2
  have hspb : bf + Multiset.replicate rb m = b1 + b2 := by
    dsimp only [b1, b2]
    have : Multiset.replicate rb m = Multiset.replicate (rb - k) m + Multiset.replicate k m := by
      rw [← Multiset.replicate_add]; congr 1; omega
    rw [this]; ac_rfl
  have hspc_tot : cf + (Lc : Multiset ℕ) = c1 + c2_tot := by
    rw [hspc]; dsimp only [c2_tot]; ac_rfl
  have hbf_allm : ∀ x ∈ bf, x = m := fun x hx => by
    rcases hcases with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ <;> simp at hx; exact hx; exact hx
  have hb2_allm : ∀ x ∈ b2, x = m := fun x hx => by
    rcases Multiset.mem_add.mp hx with h1 | h2
    · exact hbf_allm x h1
    · exact (Multiset.mem_replicate.mp h2).2
  have hb1_2 : ∀ u ∈ b1, 2 ≤ u := fun u hu => by rw [(Multiset.mem_replicate.mp hu).2]; omega
  have hb2_2 : ∀ u ∈ b2, 2 ≤ u := fun u hu => by rw [hb2_allm u hu]; omega
  have hc1_2 : ∀ u ∈ c1, 2 ≤ u := fun u hu => le_trans hM2 (hLc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
  have hc2_2 : ∀ u ∈ c2_tot, 2 ≤ u := fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2
    · exact le_trans hM2 (hcf_M u h1)
    · exact le_trans hM2 (hLc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr h2)))).1
  have hb2_sum : b2.sum = bf.sum + k * m := by simp [b2, Multiset.sum_replicate, smul_eq_mul]
  have hc2_sum : c2_tot.sum = cf.sum + c2.sum := by simp [c2_tot]
  have heq_tot : b2.sum = c2_tot.sum := by omega
  have hb1_sum : b1.sum + b2.sum + m = d := by
    have h1 := congrArg Multiset.sum hspb; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h1; omega
  have hc1_sum : c1.sum + c2_tot.sum + v = d := by
    have h1 := congrArg Multiset.sum hspc_tot; simp only [Multiset.sum_add, Multiset.sum_coe] at h1; omega
  have hcard2_tot : b2.card + c2_tot.card = f2 - 1 := by simp [b2, c2_tot]; omega
  have hcard1_tot : b1.card + c1.card = f1 - 3 := by
    have h1 := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at h1
    simp [b1]; omega
  have hm_in_b2 : m ∈ b2 := by
    have hb2_ne : b2 ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hb2_sum
      have hcf_pos : 2 ≤ cf.sum := by
        rcases hcases with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _, _⟩ | ⟨_, rfl, _, _, _⟩ <;> simp <;> omega
      omega
    rcases Multiset.exists_mem_of_ne_zero hb2_ne with ⟨u, hu⟩
    exact (hb2_allm u hu) ▸ hu
  -- Step 1: Try universal +1 bridges on any z ∈ c2_tot with z ≠ m!
  by_cases hz_gt : ∃ z ∈ c2_tot, m < z
  · rcases hz_gt with ⟨z, hz_in, hmz⟩
    have hsol := h2_eq_bridge_opWB hf1 hf2 hs1 hpqs hm3 hv3 hm3 hmz (by clear * - hm_s; omega)
      hb1_2 hb2_2 hc1_2 hc2_2 hm_in_b2 hz_in hcard2_tot hcard1_tot heq_tot hb1_sum hc1_sum
    exact h2_real_cast rfl rfl (by rw [← hspb, hb_tot]) (by rw [← hspc_tot]) hsol
  · by_cases hz_mid : ∃ z ∈ c2_tot, 3 ≤ z ∧ z < m
    · rcases hz_mid with ⟨z, hz_in, hz3, hzm⟩
      have hsol := h2_eq_bridge_opWB_swap hf1 hf2 hs1 hpqs hm3 hv3 hz3 hzm (by clear * - hm_s hzm; omega)
        hb1_2 hb2_2 hc1_2 hc2_2 hm_in_b2 hz_in hcard2_tot hcard1_tot heq_tot hb1_sum hc1_sum
      exact h2_real_cast rfl rfl (by rw [← hspb, hb_tot]) (by rw [← hspc_tot]) hsol
    · -- Every z ∈ c2_tot is either 2 or m, and 2 ∈ c2_tot!
      push Not at hz_gt hz_mid
      have hc2_2_or_m : ∀ z ∈ c2_tot, z = 2 ∨ z = m := fun z hz => by
        have h1 := hc2_2 z hz; have h2 := hz_gt z hz; have h3 := hz_mid z hz; omega
      have h2_in_c2 : 2 ∈ c2_tot := by
        rcases hcases with ⟨rfl, rfl, _, hMm⟩ | ⟨rfl, rfl, _, hMm, _⟩ | ⟨rfl, rfl, _, hMm, _⟩
        · have hy_in' : y ∈ c2_tot := Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self y))
          rcases hc2_2_or_m y hy_in' with h | h <;> omega
        · have hM_in' : M ∈ c2_tot := Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self M))
          rcases hc2_2_or_m M hM_in' with h | h; exact h ▸ hM_in'; omega
        · have hM_in' : M ∈ c2_tot := Multiset.mem_add.mpr (Or.inl (by simp))
          rcases hc2_2_or_m M hM_in' with h | h; exact h ▸ hM_in'; omega
      by_cases hm5 : 5 ≤ m
      · have hsol := h2_eq_bridge_opWW hf1 hf2 hs1 hpqs hm3 hv3 le_rfl (by omega) (Nat.zero_le _)
          hb1_2 hb2_2 hc1_2 hc2_2 hm_in_b2 h2_in_c2 hcard2_tot hcard1_tot heq_tot hb1_sum hc1_sum
        exact h2_real_cast rfl rfl (by rw [← hspb, hb_tot]) (by rw [← hspc_tot]) hsol
      · -- m ∈ {3, 4}: m = 4 is impossible (bf = 0, cf = {2, y} has odd y ≥ 3 ∈ c2_tot)!
        have hm_eq3 : m = 3 := by
          by_contra hne; have hm4 : m = 4 := by omega
          rcases hcases with ⟨_, _, _, hMm⟩ | ⟨_, hcf_eq, _, hMm, hy⟩ | ⟨_, hcf_eq, _, hMm, _⟩
          · have h2M : M ≤ 2 := by have := hc2_2 2 h2_in_c2; rcases Multiset.mem_add.mp h2_in_c2 with h1 | h2; exact hcf_M 2 h1; exact (hLc_b 2 (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr h2)))).1
            omega
          · have hM_in' : M ∈ c2_tot := Multiset.mem_add.mpr (Or.inl (hcf_eq ▸ Multiset.mem_singleton_self M))
            rcases hc2_2_or_m M hM_in' with hM_2 | hM_4
            · subst hM_2; exact hndvd (by rw [hy, hm4]; decide)
            · omega
          · have hy_in' : y ∈ c2_tot := Multiset.mem_add.mpr (Or.inl (by rw [hcf_eq]; simp))
            rcases hc2_2_or_m y hy_in' with hy2 | hy4
            · omega
            · have hM2' : M = 2 := by
                have hM_in' : M ∈ c2_tot := Multiset.mem_add.mpr (Or.inl (by rw [hcf_eq]; simp))
                rcases hc2_2_or_m M hM_in' with h | h <;> omega
              exact hndvd (by rw [hM2', hy4, hm4]; decide)
        -- Now m = 3, M = 2, y = 3, bf = {3}, cf = {2}, rb = r - 2!
        have hcase3 : bf = {3} ∧ cf = {2} ∧ rb = r - 2 ∧ M = 2 ∧ y = 3 := by
          rcases hcases with ⟨rfl, rfl, rfl, hMm⟩ | ⟨rfl, rfl, rfl, hMm, rfl⟩ | ⟨_, _, _, hMm, hMd⟩
          · have h2M : M ≤ 2 := by rcases Multiset.mem_add.mp h2_in_c2 with h1 | h2; exact hcf_M 2 h1; exact (hLc_b 2 (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr h2)))).1
            omega
          · exact ⟨by rw [hm_eq3], by rw [show M = 2 by omega], rfl, by omega, hm_eq3⟩
          · have : M = 2 := by omega
            rw [this, hm_eq3] at hMd; exact absurd hMd (by decide)
        rcases hcase3 with ⟨hbf3, hcf2, hrb2, hM_eq2, hy_eq3⟩
        have hkc1 : 1 ≤ kc := by
          by_contra h0; have hkc0 : kc = 0 := by omega
          rw [hkc0] at heq; simp [minSum, hbf3, hcf2] at heq; omega
        have hrm2 : (r - 2) * 3 + 2 * 3 = d := by
          have : (r - 2) + 2 = r := by omega
          calc (r - 2) * 3 + 2 * 3 = ((r - 2) + 2) * 3 := by ring
            _ = r * 3 := by rw [this]
            _ = d := hm_eq3 ▸ hrm
        -- Split: 3 ∈ Lc vs 3 ∉ Lc!
        have hv4 : 4 ≤ v := by omega
        by_cases h3_in_Lc : 3 ∈ Lc
        · exact h2_a2_card4_eq_m3_in hf1 hf2 hs1 hpqs hr3 hv3 hsL hM2 hLc_b hb_tot hc_sum hcard
            hkc_le hkkc heq hspc hc2c hc2s rfl rfl rfl hspb hspc_tot hb1_2 hb2_2 hc1_2 hc2_2
            hc2_sum heq_tot hb1_sum hc1_sum hcard2_tot hcard1_tot hc2_2_or_m hm_eq3 hbf3 hcf2 hrb2 hrm2 hv4 h3_in_Lc
        · exact h2_a2_card4_eq_m3_notin hf1 hf2 hs1 hpqs hm3 hr3 hv3 hm_s hsL hM2 hMy hndvd
            hM_in hy_in hbf_M hcf_M hbf_cf_card hLc_b hb_tot hb_sum hc_sum hc_r3 hcard
            hk_le hkc_le hkkc heq hspc hc2c hc2s rfl hc1_2 hb2_sum heq_tot hb1_sum hc1_sum
            hcard1_tot hc2_2_or_m rfl hm_eq3 hbf3 hcf2 hrb2 hkc1 hrm2 h3_in_Lc

/-- GCD bound for `kp ≠ 0` in `h2_a2_card4_cg_cf2_lt`. -/
private lemma h2_a2_card4_cg_cf2_lt_gcd {m M y vp v kp kcp : ℕ} {Lc Lc2 : List ℕ} {c1 c2 : Multiset ℕ}
    (hm4 : 4 ≤ m) (hvp_v : vp ≤ v) (hM2 : 2 ≤ M) (hMm_lt : M < m) (hMm : M ∣ m) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc2_eq : vp ::ₘ (Lc2 : Multiset ℕ) = M ::ₘ y ::ₘ (Lc : Multiset ℕ))
    (hLc_ge : ∀ z ∈ Lc, v - 2 ≤ z) (h2Mm : 2 * M ≤ m) (hkcp1 : 1 ≤ kcp)
    (hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v) (hmlt : m < vp)
    (hspc : (Lc2 : Multiset ℕ) = c1 + c2) (hc2c : c2.card = kcp) (hkp0 : kp ≠ 0)
    (hne : (Multiset.replicate kp m).sum ≠ ((vp - m + 1) ::ₘ c2).sum) :
    (Multiset.replicate kp m + ((vp - m + 1) ::ₘ c2)).gcd *
        ((Multiset.replicate kp m).card + ((vp - m + 1) ::ₘ c2).card) ≤
      max (Multiset.replicate kp m).sum ((vp - m + 1) ::ₘ c2).sum := by
  set b2' := Multiset.replicate kp m
  set c2' := (vp - m + 1) ::ₘ c2
  set g := (b2' + c2').gcd
  have hg_m : g ∣ m := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hkp0, rfl⟩)))
  have hg_ex : g ∣ (vp - m + 1) := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_m (by clear * - hm4; omega)
  have hgm_lt : g < m := by
    by_contra hge
    have hgm_eq : g = m := by have := Nat.le_of_dvd (by clear * - hm4; omega) hg_m; clear * - this hge; omega
    have hc2_ne : c2 ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hc2c; clear * - hc2c hkcp1; omega
    rcases Multiset.exists_mem_of_ne_zero hc2_ne with ⟨z0, hz0⟩
    have hmz0 : m ∣ z0 := hgm_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz0)))
    have hz0_in_Lc2 : z0 ∈ Lc2 := Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hz0))
    have hz0_ne_M : z0 ≠ M := fun h => by subst h; have := Nat.le_of_dvd (by clear * - hM2; omega) hmz0; clear * - this hMm_lt; omega
    have hz0_ne_y : z0 ≠ y := fun h => by subst h; exact hndvd (dvd_trans hMm hmz0)
    have hz0_in_Lc : z0 ∈ Lc := by
      have hm' : z0 ∈ M ::ₘ y ::ₘ (Lc : Multiset ℕ) := hLc2_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hz0_in_Lc2)
      rcases Multiset.mem_cons.mp hm' with h | h; exact absurd h hz0_ne_M
      rcases Multiset.mem_cons.mp h with h | h; exact absurd h hz0_ne_y
      exact Multiset.mem_coe.mp h
    have hz0_ge : v - 2 ≤ z0 := hLc_ge z0 hz0_in_Lc
    have hz0_le : z0 ≤ vp := (hLc_b z0 hz0_in_Lc).2
    have hm_vp1 : m ∣ (vp + 1) := by
      have : vp - m + 1 + m = vp + 1 := by clear * - hmlt; omega
      rw [← this]; exact dvd_add (hgm_eq ▸ hg_ex) (dvd_refl m)
    have hdiff : m ∣ (vp + 1 - z0) := Nat.dvd_sub hm_vp1 hmz0
    have := Nat.le_of_dvd (by clear * - hz0_le; omega) hdiff; clear * - this hz0_ge hz0_le hvp_v hm4; omega
  have h2gm : 2 * g ≤ m := by
    rcases hg_m with ⟨qm, hqm⟩
    have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hgm_lt, hg_pos]
    nlinarith only [hqm, hqm2]
  have hg_lt_w2 : g < v - 2 := by clear * - h2gm hmlt hvp_v hm4; omega
  have hgb_ge : 2 * g * b2'.card ≤ b2'.sum := by
    simp only [b2', Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul]; nlinarith only [h2gm]
  have hg_ex_le : g ≤ vp - m + 1 := Nat.le_of_dvd (by clear * - hmlt; omega) hg_ex
  have hgc_ge : 2 * g * c2.card ≤ c2.sum + g := by
    by_cases hall2g : ∀ z ∈ c2, 2 * g ≤ z
    · have := h2_ms_ge_sum hall2g; clear * - this; omega
    · push Not at hall2g; rcases hall2g with ⟨u0, hu0, hu0_lt⟩
      have hu0_eq_g : u0 = g := by
        rcases Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hu0))) with ⟨q0, hq0⟩
        have hq0_1 : q0 = 1 := by nlinarith only [hq0, hu0_lt, hg_pos, (hLc2_2 u0 (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu0)))).1]
        nlinarith only [hq0, hq0_1]
      have hu0_not_Lc : u0 ∉ Lc := fun h => by have := hLc_ge u0 h; clear * - this hu0_eq_g hg_lt_w2; omega
      have hu0_My : u0 = M ∨ u0 = y := by
        have hm' : u0 ∈ M ::ₘ y ::ₘ (Lc : Multiset ℕ) :=
          hLc2_eq ▸ Multiset.mem_cons_of_mem (hspc ▸ Multiset.mem_add.mpr (Or.inr hu0))
        rcases Multiset.mem_cons.mp hm' with h | h; exact Or.inl h
        rcases Multiset.mem_cons.mp h with h | h; exact Or.inr h
        exact absurd (Multiset.mem_coe.mp h) hu0_not_Lc
      have hcnt_u0 : (Lc2 : Multiset ℕ).count u0 ≤ 1 := by
        have hle_cnt : (Lc2 : Multiset ℕ).count u0 ≤ (M ::ₘ y ::ₘ (Lc : Multiset ℕ)).count u0 := by
          rw [← hLc2_eq]; exact Multiset.le_iff_count.mp (Multiset.le_cons_self _ vp) u0
        have hL0 : (Lc : Multiset ℕ).count u0 = 0 := Multiset.count_eq_zero.mpr (fun h => hu0_not_Lc (Multiset.mem_coe.mp h))
        rcases hu0_My with hM | hy
        · rw [hM] at hL0 hle_cnt; rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by clear * - hMy; omega : M ≠ y), hL0] at hle_cnt; rw [hM]; clear * - hle_cnt; omega
        · rw [hy] at hL0 hle_cnt; rw [Multiset.count_cons_of_ne (by clear * - hMy; omega : y ≠ M), Multiset.count_cons_self, hL0] at hle_cnt; rw [hy]; clear * - hle_cnt; omega
      have her_ge : ∀ z ∈ c2.erase u0, 2 * g ≤ z := fun z hz => by
        have hz_in : z ∈ c2 := (Multiset.cons_erase hu0) ▸ Multiset.mem_cons_of_mem hz
        rcases Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz_in))) with ⟨qz, hqz⟩
        have hz_gt_g : g < z := by
          have hgz : g ≤ z := Nat.le_of_dvd (by have := (hLc2_2 z (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hz_in)))).1; clear * - this; omega) ⟨qz, hqz⟩
          by_contra hle
          have hzu0 : z = u0 := by clear * - hgz hle hu0_eq_g; omega
          have h1 : u0 ::ₘ u0 ::ₘ (c2.erase u0).erase u0 = c2 := by
            rw [Multiset.cons_erase (hzu0 ▸ hz), Multiset.cons_erase hu0]
          have h2 := Multiset.le_iff_count.mp (hspc ▸ Multiset.le_add_left c2 c1) u0
          have h3 := congrArg (Multiset.count u0) h1; simp at h3; clear * - h2 h3 hcnt_u0; omega
        have hqz2 : 2 ≤ qz := by nlinarith only [hqz, hz_gt_g, hg_pos]
        nlinarith only [hqz, hqz2]
      have h1 := h2_ms_ge_sum her_ge
      have h2 := congrArg Multiset.card (Multiset.cons_erase hu0)
      have h3 := congrArg Multiset.sum (Multiset.cons_erase hu0)
      simp only [Multiset.card_cons, Multiset.sum_cons] at h2 h3
      have hmul_c : 2 * g * c2.card = 2 * g * (c2.erase u0).card + 2 * g := by rw [← h2]; ring
      clear * - h1 h3 hmul_c hu0_eq_g; omega
  rcases Multiset.dvd_sum (a := g) (s := b2') (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu))) with ⟨A, hA⟩
  rcases Multiset.dvd_sum (a := g) (s := c2') (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hu))) with ⟨B, hB⟩
  have hne_AB : A ≠ B := by intro h; subst h; exact hne (hA.trans hB.symm)
  have h2le : 2 * (b2'.card + c2'.card) ≤ A + B + 2 := by
    apply Nat.le_of_mul_le_mul_left _ hg_pos
    have h1 : g * (2 * (b2'.card + c2'.card)) = 2 * g * b2'.card + 2 * g * c2.card + 2 * g := by simp [c2']; ring
    have h2 : g * (A + B + 2) = g * A + g * B + 2 * g := by ring
    rw [h1, h2, ← hA, ← hB]; simp only [c2', Multiset.sum_cons]; clear * - hgb_ge hgc_ge hg_ex_le; omega
  rw [hA, hB]
  rcases le_total A B with hAB | hBA
  · rw [max_eq_right (Nat.mul_le_mul_left g hAB)]; exact Nat.mul_le_mul_left g (by clear * - h2le hne_AB hAB; omega)
  · rw [max_eq_left (Nat.mul_le_mul_left g hBA)]; exact Nat.mul_le_mul_left g (by clear * - h2le hne_AB hBA; omega)

/-- `m < vp` branch of `h2_a2_card4_cg_cf2`. -/
private lemma h2_a2_card4_cg_cf2_lt {d p q s m r M y vp v kp kcp kq kcq : ℕ}
    {Lc Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v) (hm_s : m - 2 ≤ s)
    (hM2 : 2 ≤ M) (hMm_lt : M < m) (hMm : M ∣ m) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hsL2 : Lc2.Pairwise (· ≤ ·))
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc2_eq : vp ::ₘ (Lc2 : Multiset ℕ) = M ::ₘ y ::ₘ (Lc : Multiset ℕ))
    (hc_sum : M + y + Lc.sum + v = d)
    (hcard : (r - 1) + Lc.length = p + q - 6)
    (hkp_lt : kp < min (r - 1) (p - 3))
    (hfu : M + y + maxSum Lc (kcp - 1) + v - 1 < (kp + 1) * m + 1)
    (hfl : kp * m + m - 1 < M + y + minSum Lc kcp + 1)
    (hLc_ge : ∀ z ∈ Lc, v - 2 ≤ z)
    (h2Mm : 2 * M ≤ m) (hkcp_def : kcp = p - 3 - kp) (hkcp1 : 1 ≤ kcp) (hkcp_le : kcp ≤ Lc.length)
    (h1m : (kp + 1) * m = kp * m + m) (hrm2 : (r - 2) * m + 2 * m = d)
    (hLc2_len : Lc2.length = Lc.length + 1) (hLc2_sum : Lc2.sum + vp + v = d)
    (hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (_hkq_def : kq = (r - 1) - (kp + 1)) (hkcq_def : kcq = Lc.length - kcp + 1)
    (hkq_kcq : kq + kcq = q - 3) (htot_m : (kp + 1) * m + (kq + 1) * m = d)
    (hcmpl_mx : minSum Lc kcp + maxSum Lc (Lc.length - kcp) = Lc.sum)
    (hLc2_min_le : minSum Lc2 kcp ≤ M + minSum Lc (kcp - 1))
    (hLc2_max_ge : minSum Lc kcp + y ≤ maxSum Lc2 kcp + vp)
    (hmn_le_mx_pred : minSum Lc (kcp - 1) ≤ maxSum Lc (kcp - 1))
    (hmlt : m < vp) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hDhi_kp : kp * m + 2 ≤ p - 1 + (s - (m - 3)) := by
    have h4q : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcp_le hkcq_def; omega)
    have hq_sum : maxSum Lc (kcq - 1) + v - 1 ≤ (kq + 1) * m := by
      rw [show Lc.length - kcp = kcq - 1 by clear * - hkcp_le hkcq_def; omega] at hcmpl_mx
      clear * - hcmpl_mx htot_m hc_sum hfl h1m; omega
    clear * - h4q h2c hq_sum htot_m hpqs hkq_kcq hkcq_def hq4 hm4 hm_s h1m hmlt hvp_v; omega
  have hDlo_b : p - 1 ≤ kp * m + m - 3 := by
    have h4k : 4 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcp - 1) ≤ maxSum Lc (kcp - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcp_le; omega)
    clear * - h4k h2c hfu h1m hM2 hMy hm4 hmlt hvp_v hkp_lt hkcp_def; omega
  have hDlo_c : p ≤ (vp - m + 1) + maxSum Lc2 kcp + v - 1 := by
    have h2c : 2 * kcp ≤ maxSum Lc2 kcp := maxSum_ge_two_mul (fun z hz => (hLc2_2 z hz).1) (by clear * - hkcp_le hLc2_len; omega)
    have h4k : 4 * kp ≤ kp * m := by nlinarith only [hm4]
    clear * - h2c h4k hLc2_max_ge hfl h1m h2Mm hM2 hmlt hvp_v hkp_lt hkcp_def; omega
  have hhgL2 : maxGapOk (v - 2) Lc2 := fun i hi => by
    have h1 := (hLc2_2 (Lc2[i]'(by clear * - hi; omega)) (List.getElem_mem (by clear * - hi; omega))).1
    have h2 := (hLc2_2 (Lc2[i + 1]'hi) (List.getElem_mem hi)).2; clear * - h1 h2; omega
  have hmn_mx2 : minSum Lc2 kcp ≤ maxSum Lc2 kcp := minSum_le_maxSum hsL2 (by clear * - hkcp_le hLc2_len; omega)
  have hlo_lt_hi : max (max (p - 1) (vp - m + 2)) (max (kp * m + 1) ((vp - m + 1) + minSum Lc2 kcp + 1)) <
      min (p - 1 + (s - (m - 3))) (min (kp * m + m - 1) ((vp - m + 1) + maxSum Lc2 kcp + v - 1)) := by
    clear * - hDhi_kp hDlo_b hDlo_c hLc2_min_le hLc2_max_ge hmn_le_mx_pred hmn_mx2 hfu hfl h1m h2Mm hM2 hMy hm4 hm_s hmlt hvp_v
    omega
  rcases h2_const_at_k_no_ne (Lc := Lc2) (a := m) (w := m) (v := v) (sb := 0) (sc := vp - m + 1)
      (k := kp) (kc := kcp) (d2_lo := max (p - 1) (vp - m + 2)) (d2_hi := p - 1 + (s - (m - 3)))
      hsL2 hhgL2 (by clear * - hm4; omega) (by clear * - hvp3 hvp_v; omega) (by clear * - hm4 hvp3 hvp_v; omega) (by clear * - hkcp_le hLc2_len; omega)
      (by simpa [zero_add] using le_of_lt hlo_lt_hi)
      (by intro h; simp only [zero_add] at h; clear * - h hlo_lt_hi; omega) with
    ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hspc, hc2c, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, _, _⟩
  have hsol := h2_a2_opwb_finish_split (d := d) (f1 := q) (f2 := p) (s := s)
    (m := m) (r := r) (vp := vp) (v := v) (k := kp) (Lc2 := Lc2) (c1 := c1) (c2 := c2)
    hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) (by clear * - hm4; omega) hr3 hvp3 hvp_v
    (by clear * - hmlt; omega) (by rw [min_eq_left (le_of_lt hmlt)]; clear * - hm_s hm4; omega) hLc2_2 hrm2 hLc2_sum
    (by clear * - hcard hLc2_len hr3; omega) hspc (by clear * - hkp_lt; omega) (by clear * - hc2c hkcp_def hkp_lt; omega)
    (by
      simp only [le_of_lt hmlt, ↓reduceIte, zero_add, min_eq_left (le_of_lt hmlt), max_eq_right (le_of_lt hmlt)]
      clear * - hd1 hd2 hwb hvc hww hvv hw1 hw2 hv1 hv2 hmlt hm4 hvp3 hvp_v; omega)
    (by
      simp only [le_of_lt hmlt, ↓reduceIte, min_eq_left (le_of_lt hmlt), max_eq_right (le_of_lt hmlt)]
      intro hne
      by_cases hkp0 : kp = 0
      · left; simp [hkp0]
      · exact Or.inr (Or.inr (h2_a2_card4_cg_cf2_lt_gcd hm4 hvp_v hM2 hMm_lt hMm hMy hndvd hLc_b hLc2_eq hLc_ge h2Mm hkcp1 hLc2_2 hmlt hspc hc2c hkp0 hne)))
  exact h2_real_cast rfl (Multiset.cons_swap q p _) rfl (by rw [hLc2_eq]) hsol

/-- `¬ hq_ov` (`m = 4, M = 2, y = vp = v = 3, Lc = [3^n]`) sub-branch of `h2_a2_card4_cg_cf2_gt`. -/
private lemma h2_a2_card4_cg_cf2_gt_noov {d p q s m r M y vp v kp kcp kq kcq : ℕ}
    {Lc Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v)
    (hM2 : 2 ≤ M) (hMy : M < y) (hy_le_vp : y ≤ vp)
    (hsL : Lc.Pairwise (· ≤ ·)) (hsL2 : Lc2.Pairwise (· ≤ ·))
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc2_eq : vp ::ₘ (Lc2 : Multiset ℕ) = M ::ₘ y ::ₘ (Lc : Multiset ℕ))
    (hrm : r * m = d) (hc_sum : M + y + Lc.sum + v = d)
    (hcard : (r - 1) + Lc.length = p + q - 6)
    (hnot_fin8 : ¬ (m = 4 ∧ v = 3 ∧ ∀ z ∈ Lc, z = 2))
    (hkp_lt : kp < min (r - 1) (p - 3))
    (hfl : kp * m + m - 1 < M + y + minSum Lc kcp + 1)
    (h2Mm : 2 * M ≤ m) (_hLc_ne : Lc ≠ [])
    (hkcp_def : kcp = p - 3 - kp) (hkcp1 : 1 ≤ kcp) (hkcp_le : kcp ≤ Lc.length)
    (hrm2 : (r - 2) * m + 2 * m = d)
    (hLc2_len : Lc2.length = Lc.length + 1) (hLc2_sum : Lc2.sum + vp + v = d)
    (hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (hkcq_def : kcq = Lc.length - kcp + 1) (hkq_kcq : kq + kcq = q - 3)
    (htot_m : (kp + 1) * m + (kq + 1) * m = d)
    (hvplt : vp < m)
    (hq_lo_sum : maxSum Lc (kcq - 1) + v - 1 ≤ (kq + 1) * m)
    (hmn_le_mx_q : minSum Lc (kcq - 1) ≤ maxSum Lc (kcq - 1))
    (hq_ov : ¬ (M + y + minSum Lc (kcq - 1) + 1 ≤ (kq + 1) * m + m - 1)) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hm_eq4 : m = 4 := by clear * - hq_ov hq_lo_sum hmn_le_mx_q h2Mm hM2 hMy hy_le_vp hvplt hvp_v hm4 hvp3; omega
  have hM_eq2 : M = 2 := by clear * - hm_eq4 h2Mm hM2; omega
  have hy_eq3 : y = 3 := by clear * - hm_eq4 hM_eq2 hMy hy_le_vp hvplt; omega
  have hvp_eq3 : vp = 3 := by clear * - hm_eq4 hy_eq3 hy_le_vp hvplt; omega
  have hv_eq3 : v = 3 := by clear * - hq_ov hq_lo_sum hmn_le_mx_q hm_eq4 hM_eq2 hy_eq3 hvp_eq3 hvp_v; omega
  have hkcq_pos : 1 ≤ kcq - 1 := by
    by_contra h0; have h1 : kcq - 1 = 0 := by clear * - h0; omega
    rw [h1, hm_eq4] at hq_ov; simp [minSum] at hq_ov; clear * - hq_ov hM_eq2 hy_eq3; omega
  have hmn_eq_mx : minSum Lc (kcq - 1) = maxSum Lc (kcq - 1) := by
    clear * - hq_ov hq_lo_sum hmn_le_mx_q hm_eq4 hM_eq2 hy_eq3 hv_eq3; omega
  have hLc_all3 : ∀ z ∈ Lc, z = 3 := by
    have hLc_23 : ∀ z ∈ Lc, z = 2 ∨ z = 3 := fun z hz => by have := hLc_b z hz; clear * - this hM_eq2 hvp_eq3; omega
    set a := Lc.count 2
    set b := Lc.count 3
    have hLc_ab : Lc = List.replicate a 2 ++ List.replicate b 3 := by
      have hms : (Lc : Multiset ℕ) = Multiset.replicate a 2 + Multiset.replicate b 3 := by
        clear * - hLc_23
        ext u
        by_cases h2 : u = 2
        · rw [h2]; dsimp only [a]; simp only [Multiset.coe_count, Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
        · by_cases h3 : u = 3
          · rw [h3]; dsimp only [b]; simp only [Multiset.coe_count, Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
          · have h0 : (Lc : Multiset ℕ).count u = 0 :=
              Multiset.count_eq_zero.mpr (fun hm => by rcases hLc_23 u (Multiset.mem_coe.mp hm) with rfl | rfl <;> contradiction)
            simp only [h0, Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsL
      · rw [List.pairwise_append]
        exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl),
          fun x hx z hz => by rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hz).2]; decide⟩
      · rw [← Multiset.coe_eq_coe, hms, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
    have hlen_ab : Lc.length = a + b := by have h := congrArg List.length hLc_ab; simp at h; exact h
    set j := kcq - 1
    have hjlt : j < a + b := by clear * - hkcq_def hkcp1 hkcp_le hlen_ab; dsimp only [j]; omega
    have hmn_j : minSum Lc j = 2 * j + (j - a) := by
      rw [hLc_ab]; simp only [minSum, List.take_append, List.length_replicate, List.take_replicate,
        List.sum_append, List.sum_replicate, smul_eq_mul]
      rw [min_eq_left (by clear * - hjlt; omega : j - a ≤ b)]; clear * -; omega
    have hmx_j : maxSum Lc j = 2 * j + min j b := by
      rw [hLc_ab]; simp only [maxSum, List.length_append, List.length_replicate, List.drop_append,
        List.drop_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
      have h1 : a - (a + b - j) = j - b := by clear * - hjlt; omega
      have h2 : b - (a + b - j - a) = min j b := by clear * - hjlt; omega
      rw [h1, h2]; clear * -; omega
    have hab0 : a = 0 ∨ b = 0 := by clear * - hmn_eq_mx hmn_j hmx_j hkcq_pos hjlt; dsimp only [j] at *; omega
    rcases hab0 with ha0 | hb0
    · intro z hz; rw [hLc_ab, ha0] at hz; simp at hz; exact hz.2
    · exfalso; exact hnot_fin8 ⟨hm_eq4, hv_eq3, fun z hz => by rw [hLc_ab, hb0] at hz; simp at hz; exact hz.2⟩
  have hLc_rep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
  have hLc2_rep : Lc2 = 2 :: List.replicate Lc.length 3 := by
    have hms : (Lc2 : Multiset ℕ) = 2 ::ₘ Multiset.replicate Lc.length 3 := by
      have hcoe : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 3 := by
        conv_lhs => rw [hLc_rep]
        exact Multiset.coe_replicate _ _
      have h1 : vp ::ₘ (Lc2 : Multiset ℕ) = 3 ::ₘ (2 ::ₘ Multiset.replicate Lc.length 3) := by
        rw [hLc2_eq, hM_eq2, hy_eq3, Multiset.cons_swap, hcoe]
      rw [hvp_eq3] at h1
      exact (Multiset.cons_inj_right 3).mp h1
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsL2
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => by rw [(List.mem_replicate.mp hz).2]; decide, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
    · rw [← Multiset.coe_eq_coe, hms, ← Multiset.coe_replicate]; rfl
  have hmn_L : minSum Lc kcp = 3 * kcp := by
    conv_lhs => rw [hLc_rep]
    simp [minSum, List.take_replicate, min_eq_left hkcp_le, List.sum_replicate, smul_eq_mul, mul_comm]
  have hLc_s : Lc.sum = 3 * Lc.length := by
    conv_lhs => rw [hLc_rep]
    simp [List.sum_replicate, smul_eq_mul, mul_comm]
  have hmx_q : maxSum Lc (kcq - 1) = 3 * (kcq - 1) := by
    conv_lhs => rw [hLc_rep]
    simp only [maxSum, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
    rw [show Lc.length - (Lc.length - (kcq - 1)) = kcq - 1 by clear * - hkcq_def hkcp_le; omega, mul_comm]
  rw [hm_eq4, hM_eq2, hy_eq3, hmn_L] at hfl
  rw [hm_eq4, hM_eq2, hy_eq3, hmn_eq_mx, hmx_q] at hq_ov
  rw [hm_eq4] at htot_m
  rw [hM_eq2, hy_eq3, hv_eq3, hLc_s] at hc_sum
  have h4kp_eq : 4 * kp = 3 * kcp + 2 := by
    clear * - hfl hq_ov htot_m hc_sum hkcq_def hkcp_le; omega
  have hkp2 : 2 ≤ kp := by clear * - h4kp_eq hkcp1; omega
  set c1' : Multiset ℕ := Multiset.replicate (Lc.length - kcp) 3
  set c2' : Multiset ℕ := 2 ::ₘ Multiset.replicate kcp 3
  have hspc' : (Lc2 : Multiset ℕ) = c1' + c2' := by
    rw [hLc2_rep]; dsimp only [c1', c2']
    have h1 : Multiset.replicate Lc.length 3 = Multiset.replicate (Lc.length - kcp) 3 + Multiset.replicate kcp 3 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hkcp_le; omega
    rw [Multiset.add_cons, ← h1, ← Multiset.coe_replicate]; rfl
  have hc2'_c : c2'.card = kcp + 1 := by simp [c2']
  have hc2'_s : c2'.sum = 2 + 3 * kcp := by simp [c2', Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hDhi_opwb : 4 * kp + 1 ≤ p - 1 + s := by
    have hd_4 : 4 * r = d := by rw [← hm_eq4, mul_comm]; exact hrm
    clear * - h4kp_eq htot_m hc_sum hd_4 hcard hkcq_def hkcp_le hkq_kcq hpqs hq4 hqp; omega
  have hsol := h2_a2_opwb_finish_split (d := d) (f1 := q) (f2 := p) (s := s)
    (m := 4) (r := r) (vp := 3) (v := 3) (k := kp - 1) (Lc2 := Lc2) (c1 := c1') (c2 := c2')
    hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) (by decide) hr3 (by decide) le_rfl (by decide) (Nat.zero_le _)
    (hv_eq3 ▸ hLc2_2) (hm_eq4 ▸ hrm2) (by rw [hvp_eq3, hv_eq3] at hLc2_sum; exact hLc2_sum)
    (by clear * - hcard hLc2_len hr3; omega) hspc' (by clear * - hkp_lt hkp2; omega) (by clear * - hc2'_c hkcp_def hkp_lt hkp2; omega)
    (by simp only [show ¬ (4 : ℕ) ≤ 3 by decide, ↓reduceIte, zero_add,
          min_eq_right (by decide : (3 : ℕ) ≤ 4), max_eq_left (by decide : (3 : ℕ) ≤ 4)]
        clear * - hc2'_s h4kp_eq hkp2 hDhi_opwb hkcp_def hkp_lt hq4 hqp hs1; omega)
    (by
      simp only [show ¬ (4 : ℕ) ≤ 3 by decide, ↓reduceIte,
        min_eq_right (by decide : (3 : ℕ) ≤ 4), max_eq_left (by decide : (3 : ℕ) ≤ 4)]
      intro _; right; right
      set S := (2 ::ₘ Multiset.replicate (kp - 1) 4) + c2'
      have h2_in : 2 ∈ S := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 _))
      have h3_in : 3 ∈ S := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - hkcp1; omega, rfl⟩)))
      have hg1 : S.gcd = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right (Multiset.gcd_dvd h2_in)).mp (Multiset.gcd_dvd h3_in))
      rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, hc2'_c, hc2'_s]
      clear * - h4kp_eq hkp2 hkcp1; omega)
  exact h2_real_cast rfl (Multiset.cons_swap q p _) (by rw [hm_eq4]) (by rw [hv_eq3, ← hLc2_eq, hvp_eq3]) hsol

/-- `vp < m` branch of `h2_a2_card4_cg_cf2`. -/
private lemma h2_a2_card4_cg_cf2_gt {d p q s m r M y vp v kp kcp kq kcq : ℕ}
    {Lc Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v)
    (hM2 : 2 ≤ M) (hMy : M < y) (hy_le_vp : y ≤ vp)
    (hsL : Lc.Pairwise (· ≤ ·)) (hsL2 : Lc2.Pairwise (· ≤ ·))
    (hLc_len1 : 1 ≤ Lc.length)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc2_eq : vp ::ₘ (Lc2 : Multiset ℕ) = M ::ₘ y ::ₘ (Lc : Multiset ℕ))
    (hrm : r * m = d) (hc_sum : M + y + Lc.sum + v = d)
    (hcard : (r - 1) + Lc.length = p + q - 6)
    (hnot_fin8 : ¬ (m = 4 ∧ v = 3 ∧ ∀ z ∈ Lc, z = 2))
    (hkp_lt : kp < min (r - 1) (p - 3))
    (hfu : M + y + maxSum Lc (kcp - 1) + v - 1 < (kp + 1) * m + 1)
    (hfl : kp * m + m - 1 < M + y + minSum Lc kcp + 1)
    (h2Mm : 2 * M ≤ m) (hLc_ne : Lc ≠ [])
    (hkcp_def : kcp = p - 3 - kp) (hkcp1 : 1 ≤ kcp) (hkcp_le : kcp ≤ Lc.length)
    (h1m : (kp + 1) * m = kp * m + m) (hrm2 : (r - 2) * m + 2 * m = d)
    (hLc2_len : Lc2.length = Lc.length + 1) (hLc2_sum : Lc2.sum + vp + v = d)
    (hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (hkq_def : kq = (r - 1) - (kp + 1)) (hkcq_def : kcq = Lc.length - kcp + 1)
    (hkq_kcq : kq + kcq = q - 3) (htot_m : (kp + 1) * m + (kq + 1) * m = d)
    (hcmpl_mx : minSum Lc kcp + maxSum Lc (Lc.length - kcp) = Lc.sum)
    (hmlt : ¬ m < vp) (hm_eq_vp : ¬ m = vp)
    (hsolve_q : ∀ kq', kq' ≤ r - 1 → kq' ≤ q - 3 → q - 3 - kq' ≤ Lc.length →
      max (max q (M + y + 1)) (max (kq' * m + 1) (M + y + minSum Lc (q - 3 - kq') + 1)) ≤
        min (q + s) (min (kq' * m + m - 1) (M + y + maxSum Lc (q - 3 - kq') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hvplt : vp < m := by clear * - hmlt hm_eq_vp; omega
  have hkq_le : kq + 1 ≤ r - 1 := by clear * - hkq_def hkp_lt; omega
  have hkcq1 : 1 ≤ kcq := by clear * - hkcq_def hkcp_le; omega
  have hq_lo_sum : maxSum Lc (kcq - 1) + v - 1 ≤ (kq + 1) * m := by
    rw [show Lc.length - kcp = kcq - 1 by clear * - hkcq_def hkcp_le; omega] at hcmpl_mx
    clear * - hcmpl_mx htot_m hc_sum hfl h1m; omega
  have hq_hi_sum : (kq + 1) * m ≤ minSum Lc kcq + 1 := by
    have hcmpl_q := minSum_add_maxSum_compl Lc (k := kcq) (by clear * - hkcq_def hkcp1 hkcp_le; omega)
    rw [show Lc.length - kcq = kcp - 1 by clear * - hkcq_def hkcp1 hkcp_le; omega] at hcmpl_q
    clear * - hcmpl_q htot_m hc_sum hfu; omega
  have hmn_kcq_le : minSum Lc kcq ≤ maxSum Lc (kcq - 1) + vp := by
    have h1 := h2_minSum_le_maxSum_pred_add_head hsL hkcq1 (by clear * - hkcq_def hkcp1 hkcp_le; omega)
    have h2 := (hLc_b (Lc[0]'(List.length_pos_of_ne_nil hLc_ne)) (List.getElem_mem _)).2
    clear * - h1 h2; omega
  have hmn_le_mx_q : minSum Lc (kcq - 1) ≤ maxSum Lc (kcq - 1) := minSum_le_maxSum hsL (by clear * - hkcq_def hkcp_le; omega)
  have hq_Dhi_b : (kq + 1) * m + 1 ≤ q + s := by
    have h4k : 4 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcp - 1) ≤ maxSum Lc (kcp - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcp_le; omega)
    clear * - h4k h2c hfu htot_m hpqs hkcp_def hkcp1 hkp_lt hM2 hMy hvp3 hvp_v hm4 hq4 hqp hs1; omega
  have hq_Dlo_b : q ≤ (kq + 1) * m + m - 1 := by
    have h4q : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcq_def hkcp_le; omega)
    clear * - h4q h2c hq_lo_sum hkq_kcq hkcq1 hvp3 hvp_v hm4 hq4; omega
  have hq_Dlo_c : q ≤ M + y + maxSum Lc (kcq - 1) + v - 1 := by
    have h4q : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcq_def hkcp_le; omega)
    clear * - h4q h2c hq_hi_sum hmn_kcq_le hkq_kcq hkcq1 hM2 hMy hvplt hvp3 hvp_v hm4 hq4; omega
  by_cases hq_ov : M + y + minSum Lc (kcq - 1) + 1 ≤ (kq + 1) * m + m - 1
  · have hq_Dhi_c : M + y + minSum Lc (kcq - 1) + 1 ≤ q + s := by
      have hcmpl_c : minSum Lc (kcq - 1) + maxSum Lc kcp = Lc.sum := by
        have h := minSum_add_maxSum_compl Lc (k := kcq - 1) (by clear * - hkcq_def hkcp_le; omega)
        rwa [show Lc.length - (kcq - 1) = kcp by clear * - hkcq_def hkcp_le; omega] at h
      have h2c : 2 * kcp ≤ maxSum Lc kcp :=
        maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) hkcp_le
      have hmn_le_mx_p : minSum Lc kcp ≤ maxSum Lc kcp := minSum_le_maxSum hsL hkcp_le
      have h4k : 4 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm4]
      by_cases hkp2 : 2 ≤ kp
      · clear * - h4k h2c hcmpl_c hmn_le_mx_p hfl h1m hc_sum hpqs hkp2 hkcp_def hkcp1 hkp_lt hq4 hqp hs1 h2Mm hM2 hMy hy_le_vp hvplt hm4 hvp3 hvp_v; omega
      · by_cases hkp0 : kp = 0
        · clear * - hkp0 h2c hcmpl_c hmn_le_mx_p hfl hc_sum hpqs hkcp_def hkcp1 hkp_lt hq4 hqp hs1 h2Mm hM2 hMy hy_le_vp hvplt hm4 hvp3 hvp_v; omega
        · have hkp1 : kp = 1 := by clear * - hkp2 hkp0; omega
          by_cases hkcp2 : 2 ≤ kcp
          · clear * - hkp1 hkcp2 h2c hcmpl_c hmn_le_mx_p hfl hc_sum hpqs hkcp_def hkp_lt hq4 hqp hs1 h2Mm hM2 hMy hy_le_vp hvplt hm4 hvp3 hvp_v; omega
          · have hkcp_eq1 : kcp = 1 := by clear * - hkcp1 hkcp2; omega
            by_cases hmx3 : 3 ≤ maxSum Lc 1
            · rw [hkcp_eq1] at hcmpl_c
              clear * - hmx3 hkp1 hkcp_eq1 hcmpl_c hc_sum hpqs hkcp_def hkp_lt hq4 hqp hs1 hvp3 hvp_v; omega
            · have hmx2 : maxSum Lc 1 = 2 := by
                have := maxSum_ge_two_mul (L := Lc) (k := 1) (fun z hz => le_trans hM2 (hLc_b z hz).1) hLc_len1
                clear * - this hmx3; omega
              by_cases hv4 : 4 ≤ v
              · rw [hkcp_eq1] at hcmpl_c
                clear * - hv4 hmx2 hkp1 hkcp_eq1 hcmpl_c hc_sum hpqs hkcp_def hkp_lt hq4 hqp hs1; omega
              · exfalso
                have hv3 : v = 3 := by clear * - hv4 hvp3 hvp_v; omega
                have hmn2 : minSum Lc 1 = 2 := by
                  have h1 := minSum_le_maxSum hsL (k := 1) hLc_len1
                  have h2 := minSum_ge_two_mul (L := Lc) (k := 1) (fun z hz => le_trans hM2 (hLc_b z hz).1) hLc_len1
                  clear * - h1 h2 hmx2; omega
                have hall2 : ∀ z ∈ Lc, z = 2 := fun z hz => by
                  rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
                  have h1 := list_getElem_mono_of_pairwise hsL (by clear * - hi; omega : i ≤ Lc.length - 1) (by clear * - hi; omega)
                  have h2 : Lc[Lc.length - 1]'(by clear * - hi; omega) = maxSum Lc 1 := by
                    have hd : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by clear * - hi; omega)] := by
                      rw [List.drop_eq_getElem_cons (by clear * - hi; omega)]
                      simp [show Lc.length - 1 + 1 = Lc.length by clear * - hi; omega]
                    simp [maxSum, hd]
                  have h3 := le_trans hM2 (hLc_b _ (List.getElem_mem hi)).1; clear * - h1 h2 h3 hmx2; omega
                have hm_eq4 : m = 4 := by
                  rw [hkp1, hkcp_eq1, hmn2] at hfl
                  clear * - hfl h2Mm hM2 hMy hy_le_vp hvplt hvp_v hv3 hm4; omega
                exact hnot_fin8 ⟨hm_eq4, hv3, hall2⟩
    exact hsolve_q (kq + 1) hkq_le (by clear * - hkq_kcq hkcq1; omega) (by clear * - hkq_kcq hkcq_def hkcp_le; omega) (by
      rw [show q - 3 - (kq + 1) = kcq - 1 by clear * - hkq_kcq hkcq1; omega]
      clear * - hq_ov hq_Dhi_b hq_Dhi_c hq_Dlo_b hq_Dlo_c hq_hi_sum hmn_kcq_le hmn_le_mx_q hM2 hMy hvplt hvp3 hvp_v hm4 hq4 hs1; omega)
  · exact h2_a2_card4_cg_cf2_gt_noov hq4 hqp hs1 hpqs hm4 hr3 hvp3 hvp_v hM2 hMy hy_le_vp
      hsL hsL2 hLc_b hLc2_eq hrm hc_sum hcard hnot_fin8 hkp_lt hfl h2Mm hLc_ne
      hkcp_def hkcp1 hkcp_le hrm2 hLc2_len hLc2_sum hLc2_2 hkcq_def hkq_kcq htot_m
      hvplt hq_lo_sum hmn_le_mx_q hq_ov

/-- `m = vp` branch of `h2_a2_card4_cg_cf2`. -/
private lemma h2_a2_card4_cg_cf2_eq {d p q s m r M y vp v kp kcp kq kcq : ℕ}
    {Lc Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v) (hm_s : m - 2 ≤ s)
    (hM2 : 2 ≤ M) (hMy : M < y)
    (hsL2 : Lc2.Pairwise (· ≤ ·))
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc2_eq : vp ::ₘ (Lc2 : Multiset ℕ) = M ::ₘ y ::ₘ (Lc : Multiset ℕ))
    (hc_sum : M + y + Lc.sum + v = d) (hcard : (r - 1) + Lc.length = p + q - 6)
    (hkp_lt : kp < min (r - 1) (p - 3))
    (hfu : M + y + maxSum Lc (kcp - 1) + v - 1 < (kp + 1) * m + 1)
    (hfl : kp * m + m - 1 < M + y + minSum Lc kcp + 1)
    (h2Mm : 2 * M ≤ m) (hkcp_def : kcp = p - 3 - kp) (hkcp_le : kcp ≤ Lc.length)
    (h1m : (kp + 1) * m = kp * m + m) (hrm2 : (r - 2) * m + 2 * m = d)
    (hLc2_len : Lc2.length = Lc.length + 1) (hLc2_sum : Lc2.sum + vp + v = d)
    (hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v)
    (hkcq_def : kcq = Lc.length - kcp + 1) (hkq_kcq : kq + kcq = q - 3)
    (htot_m : (kp + 1) * m + (kq + 1) * m = d)
    (hcmpl_mx : minSum Lc kcp + maxSum Lc (Lc.length - kcp) = Lc.sum)
    (hLc2_min_le : minSum Lc2 kcp ≤ M + minSum Lc (kcp - 1))
    (hLc2_max_ge : minSum Lc kcp + y ≤ maxSum Lc2 kcp + vp)
    (hmn_le_mx_pred : minSum Lc (kcp - 1) ≤ maxSum Lc (kcp - 1))
    (hm_eq_vp : m = vp) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hDhi_kp : kp * m + 2 ≤ p - 1 + (s - (m - 3)) := by
    have h4q : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcp_le hkcq_def; omega)
    have hq_sum : maxSum Lc (kcq - 1) + v - 1 ≤ (kq + 1) * m := by
      rw [show Lc.length - kcp = kcq - 1 by clear * - hkcp_le hkcq_def; omega] at hcmpl_mx
      clear * - hcmpl_mx htot_m hc_sum hfl h1m; omega
    clear * - h4q h2c hq_sum htot_m hpqs hkq_kcq hkcq_def hq4 hm4 hm_s h1m hm_eq_vp hvp_v; omega
  have hDlo_b : p - 1 ≤ kp * m + m - 3 := by
    have h4k : 4 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm4]
    have h2c : 2 * (kcp - 1) ≤ maxSum Lc (kcp - 1) :=
      maxSum_ge_two_mul (fun z hz => le_trans hM2 (hLc_b z hz).1) (by clear * - hkcp_le; omega)
    clear * - h4k h2c hfu h1m hM2 hMy hm4 hm_eq_vp hvp_v hkp_lt hkcp_def; omega
  have hDlo_c : p - 1 ≤ 1 + maxSum Lc2 kcp + v - 1 := by
    have h2c : 2 * kcp ≤ maxSum Lc2 kcp := maxSum_ge_two_mul (fun z hz => (hLc2_2 z hz).1) (by clear * - hkcp_le hLc2_len; omega)
    have h4k : 4 * kp ≤ kp * m := by nlinarith only [hm4]
    clear * - h2c h4k hLc2_max_ge hfl h1m h2Mm hM2 hm_eq_vp hvp_v hkp_lt hkcp_def; omega
  have hmn_mx2 : minSum Lc2 kcp ≤ maxSum Lc2 kcp := minSum_le_maxSum hsL2 (by clear * - hkcp_le hLc2_len; omega)
  have hsol := h2_a2_1leaf_opWB_mm_k (d := d) (f1 := q) (f2 := p) (s := s) (m := m) (r := r) (v' := v) (k := kp)
    (L := Lc2) hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) (by clear * - hm4; omega) hr3
    (by clear * - hvp3 hvp_v; omega) (by clear * - hm_s; omega) hsL2 hLc2_2 hrm2
    (by rw [hm_eq_vp]; exact hLc2_sum) (by clear * - hcard hLc2_len hr3; omega)
    (by clear * - hkp_lt; omega) (by clear * - hkp_lt; omega) (by clear * - hkcp_le hLc2_len hkcp_def; omega)
    (by rw [show p - 3 - kp = kcp by exact hkcp_def.symm]
        clear * - hDhi_kp hDlo_b hDlo_c hLc2_min_le hLc2_max_ge hmn_le_mx_pred hmn_mx2 hfu hfl h1m h2Mm hM2 hMy hm4 hm_s hm_eq_vp hvp_v hq4 hqp hs1; omega)
    (by intro heq' d2 ⟨h1, h2⟩; rw [show p - 3 - kp = kcp by exact hkcp_def.symm] at h2
        clear * - h1 h2 hLc2_min_le hmn_le_mx_pred hfu h1m hM2 hMy hm_eq_vp hvp_v; omega)
    (by intro ⟨hm3', _, _, _⟩; clear * - hm3' hm4; omega)
  exact h2_real_cast rfl (Multiset.cons_swap q p _) rfl (by rw [hm_eq_vp, hLc2_eq]) hsol

/-- Crossing-gap closure for `h2_a2_card4` when `bf = 0, cf = {M, y}` (`M < m`, `M ∣ m`).
    Closes `m < vp` via `opWB(m, vp)` at `(kp, kcp)`, `m = vp` via `opWB(m, m)` at `(kp, kcp)`,
    and `vp < m` via `(kq + 1, kcq - 1)` at `f2 = q` (or `opWB(3, 4)` at `(kp - 1, kcp + 1)`
    for the unique `m = 4, c = [2, 3^{4t + 2}]` boundary). -/
private lemma h2_a2_card4_cg_cf2 {d p q s m r M y vp v kp : ℕ}
    {Lc Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm4 : 4 ≤ m) (hr3 : 3 ≤ r) (hvp3 : 3 ≤ vp) (hvp_v : vp ≤ v) (hm_s : m - 2 ≤ s)
    (hM2 : 2 ≤ M) (hMm_lt : M < m) (hMm : M ∣ m) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hy_le_vp : y ≤ vp)
    (hsL : Lc.Pairwise (· ≤ ·)) (hsL2 : Lc2.Pairwise (· ≤ ·))
    (hLc_len1 : 1 ≤ Lc.length)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc2_b : ∀ z ∈ Lc2, M ≤ z ∧ z ≤ vp)
    (hLc2_eq : vp ::ₘ (Lc2 : Multiset ℕ) = M ::ₘ y ::ₘ (Lc : Multiset ℕ))
    (hrm : r * m = d) (hc_sum : M + y + Lc.sum + v = d)
    (hcard : (r - 1) + Lc.length = p + q - 6)
    (hnot_fin8 : ¬ (m = 4 ∧ v = 3 ∧ ∀ z ∈ Lc, z = 2))
    (hkp_lo : max 0 (p - 3 - Lc.length) ≤ kp) (hkp_lt : kp < min (r - 1) (p - 3))
    (hfu : M + y + maxSum Lc (p - 3 - (kp + 1)) + v - 1 < (kp + 1) * m + 1)
    (hfl : kp * m + m - 1 < M + y + minSum Lc (p - 3 - kp) + 1)
    (hLc_ge : ∀ z ∈ Lc, v - 2 ≤ z)
    (hsolve_q : ∀ kq', kq' ≤ r - 1 → kq' ≤ q - 3 → q - 3 - kq' ≤ Lc.length →
      max (max q (M + y + 1)) (max (kq' * m + 1) (M + y + minSum Lc (q - 3 - kq') + 1)) ≤
        min (q + s) (min (kq' * m + m - 1) (M + y + maxSum Lc (q - 3 - kq') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = v ::ₘ M ::ₘ y ::ₘ (Lc : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have h2Mm : 2 * M ≤ m := by
    rcases hMm with ⟨qm, hqm⟩
    have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
    nlinarith only [hqm, hqm2]
  have hLc_ne : Lc ≠ [] := List.ne_nil_of_length_pos (by omega)
  set kcp := p - 3 - kp
  have hkcp1 : 1 ≤ kcp := by clear * - hkp_lt; omega
  have hkcp_le : kcp ≤ Lc.length := by clear * - hkp_lo; omega
  rw [show p - 3 - (kp + 1) = kcp - 1 by clear * - hkcp1; dsimp only [kcp]; omega] at hfu
  have h1m : (kp + 1) * m = kp * m + m := by ring
  have hrm2 : (r - 2) * m + 2 * m = d := by
    have : (r - 2) + 2 = r := by omega
    calc (r - 2) * m + 2 * m = ((r - 2) + 2) * m := by ring
      _ = r * m := by rw [this]
      _ = d := hrm
  have hLc2_len : Lc2.length = Lc.length + 1 := by
    have := congrArg Multiset.card hLc2_eq; simp at this; omega
  have hLc2_sum : Lc2.sum + vp + v = d := by
    have := congrArg Multiset.sum hLc2_eq; simp at this; omega
  have hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ v := fun z hz =>
    ⟨le_trans hM2 (hLc2_b z hz).1, le_trans (hLc2_b z hz).2 hvp_v⟩
  set kq := (r - 1) - (kp + 1)
  set kcq := Lc.length - kcp + 1
  have hkq_kcq : kq + kcq = q - 3 := by omega
  have htot_m : (kp + 1) * m + (kq + 1) * m = d := by
    have : (kp + 1) + (kq + 1) = r := by omega
    rw [← Nat.add_mul, this, hrm]
  have hcmpl_mn := minSum_add_maxSum_compl Lc (k := kcp - 1) (by omega)
  have hcmpl_mx := minSum_add_maxSum_compl Lc (k := kcp) hkcp_le
  -- Transfer bounds between Lc and Lc2 = (M :: y :: Lc).erase vp:
  have hvp_in : vp ∈ M ::ₘ y ::ₘ (Lc : Multiset ℕ) := hLc2_eq ▸ Multiset.mem_cons_self vp _
  have hLc2_min_le : minSum Lc2 kcp ≤ M + minSum Lc (kcp - 1) := by
    rcases h2_minSum_split Lc (k := kcp - 1) (by omega) with ⟨r1, r2, hspr, hr2c, hr2s⟩
    have hr1_ne : r1 ≠ 0 := by
      intro h0; have := congrArg Multiset.card hspr; rw [h0, zero_add, hr2c] at this; simp at this; omega
    by_cases hyv : y = vp
    · have hsame : (Lc2 : Multiset ℕ) = M ::ₘ (Lc : Multiset ℕ) := by
        have h1 : vp ::ₘ (Lc2 : Multiset ℕ) = vp ::ₘ (M ::ₘ (Lc : Multiset ℕ)) := by
          rw [hLc2_eq, hyv, Multiset.cons_swap]
        exact (Multiset.cons_inj_right vp).mp h1
      have hle : M ::ₘ r2 ≤ (Lc2 : Multiset ℕ) := by
        rw [hsame]; exact Multiset.cons_le_cons M (hspr ▸ Multiset.le_add_left _ _)
      have hmn := h2_minSum_le_submultiset_sum0 (k := kcp) hle (by simp only [Multiset.card_cons]; clear * - hr2c hkcp1; omega)
      rw [h2_sorted_sort_eq hsL2] at hmn; simp only [Multiset.sum_cons] at hmn; clear * - hmn hr2s; omega
    · have hvp_Lc : vp ∈ (Lc : Multiset ℕ) := by
        rcases Multiset.mem_cons.mp hvp_in with h1 | h2
        · clear * - h1 hMy hy_le_vp; omega
        · rcases Multiset.mem_cons.mp h2 with h3 | h4
          · exact absurd h3.symm hyv
          · exact h4
      rw [hspr] at hvp_Lc
      rcases Multiset.mem_add.mp hvp_Lc with hvp_r1 | hvp_r2
      · have hle : M ::ₘ r2 ≤ (Lc2 : Multiset ℕ) := by
          have h1 : vp ::ₘ (M ::ₘ r2) ≤ vp ::ₘ (Lc2 : Multiset ℕ) := by
            rw [hLc2_eq, Multiset.cons_swap]
            refine Multiset.cons_le_cons M (le_trans ?_ (Multiset.le_cons_self _ y))
            rw [hspr, (Multiset.cons_erase hvp_r1).symm, Multiset.cons_add]
            exact Multiset.cons_le_cons vp (Multiset.le_add_left _ _)
          exact (Multiset.cons_le_cons_iff vp).mp h1
        have hmn := h2_minSum_le_submultiset_sum0 (k := kcp) hle (by simp only [Multiset.card_cons]; clear * - hr2c hkcp1; omega)
        rw [h2_sorted_sort_eq hsL2] at hmn; simp only [Multiset.sum_cons] at hmn; clear * - hmn hr2s; omega
      · rcases Multiset.exists_mem_of_ne_zero hr1_ne with ⟨u, hu⟩
        have hu_le : u ≤ vp := (hLc_b u (Multiset.mem_coe.mp (hspr ▸ Multiset.mem_add.mpr (Or.inl hu)))).2
        have hle : M ::ₘ u ::ₘ r2.erase vp ≤ (Lc2 : Multiset ℕ) := by
          have h1 : vp ::ₘ (M ::ₘ u ::ₘ r2.erase vp) ≤ vp ::ₘ (Lc2 : Multiset ℕ) := by
            rw [hLc2_eq, Multiset.cons_swap]
            refine Multiset.cons_le_cons M (le_trans ?_ (Multiset.le_cons_self _ y))
            rw [Multiset.cons_swap, Multiset.cons_erase hvp_r2, hspr, (Multiset.cons_erase hu).symm, Multiset.cons_add]
            exact Multiset.cons_le_cons u (Multiset.le_add_left _ _)
          exact (Multiset.cons_le_cons_iff vp).mp h1
        have hmn := h2_minSum_le_submultiset_sum0 (k := kcp) hle (by
          have := congrArg Multiset.card (Multiset.cons_erase hvp_r2)
          simp only [Multiset.card_cons] at this ⊢; clear * - this hr2c hkcp1; omega)
        rw [h2_sorted_sort_eq hsL2] at hmn
        have := congrArg Multiset.sum (Multiset.cons_erase hvp_r2)
        simp only [Multiset.sum_cons] at this hmn; clear * - this hmn hr2s hu_le; omega
  have hLc2_max_ge : minSum Lc kcp + y ≤ maxSum Lc2 kcp + vp := by
    rcases h2_minSum_split Lc (k := kcp) hkcp_le with ⟨r1, r2, hspr, hr2c, hr2s⟩
    by_cases hyv : y = vp
    · have hsame : (Lc2 : Multiset ℕ) = M ::ₘ (Lc : Multiset ℕ) := by
        have h1 : vp ::ₘ (Lc2 : Multiset ℕ) = vp ::ₘ (M ::ₘ (Lc : Multiset ℕ)) := by
          rw [hLc2_eq, hyv, Multiset.cons_swap]
        exact (Multiset.cons_inj_right vp).mp h1
      have hle : r2 ≤ (Lc2 : Multiset ℕ) := by
        rw [hsame]; exact le_trans (hspr ▸ Multiset.le_add_left _ _) (Multiset.le_cons_self _ M)
      have hmx := submultiset_sum_le_maxSum hle hr2c
      rw [h2_sorted_sort_eq hsL2] at hmx; clear * - hmx hr2s hyv; omega
    · have hvp_Lc : vp ∈ (Lc : Multiset ℕ) := by
        rcases Multiset.mem_cons.mp hvp_in with h1 | h2
        · clear * - h1 hMy hy_le_vp; omega
        · rcases Multiset.mem_cons.mp h2 with h3 | h4
          · exact absurd h3.symm hyv
          · exact h4
      rw [hspr] at hvp_Lc
      rcases Multiset.mem_add.mp hvp_Lc with hvp_r1 | hvp_r2
      · have hle : r2 ≤ (Lc2 : Multiset ℕ) := by
          have h1 : vp ::ₘ r2 ≤ vp ::ₘ (Lc2 : Multiset ℕ) := by
            rw [hLc2_eq]
            refine le_trans (le_trans ?_ (Multiset.le_cons_self _ y)) (Multiset.le_cons_self _ M)
            rw [hspr, (Multiset.cons_erase hvp_r1).symm, Multiset.cons_add]
            exact Multiset.cons_le_cons vp (Multiset.le_add_left _ _)
          exact (Multiset.cons_le_cons_iff vp).mp h1
        have hmx := submultiset_sum_le_maxSum hle hr2c
        rw [h2_sorted_sort_eq hsL2] at hmx; clear * - hmx hr2s hy_le_vp; omega
      · have hle : y ::ₘ r2.erase vp ≤ (Lc2 : Multiset ℕ) := by
          have h1 : vp ::ₘ (y ::ₘ r2.erase vp) ≤ vp ::ₘ (Lc2 : Multiset ℕ) := by
            rw [hLc2_eq, Multiset.cons_swap, Multiset.cons_erase hvp_r2]
            exact le_trans (Multiset.cons_le_cons y (hspr ▸ Multiset.le_add_left _ _)) (Multiset.le_cons_self _ M)
          exact (Multiset.cons_le_cons_iff vp).mp h1
        have hmx := submultiset_sum_le_maxSum (k := kcp) hle (by
          have := congrArg Multiset.card (Multiset.cons_erase hvp_r2)
          simp only [Multiset.card_cons] at this ⊢; clear * - this hr2c; omega)
        rw [h2_sorted_sort_eq hsL2] at hmx
        have := congrArg Multiset.sum (Multiset.cons_erase hvp_r2)
        simp only [Multiset.sum_cons] at this hmx; clear * - this hmx hr2s; omega
  have hmn_le_mx_pred : minSum Lc (kcp - 1) ≤ maxSum Lc (kcp - 1) := minSum_le_maxSum hsL (by clear * - hkcp_le; omega)
  -- Dispatch on m < vp vs m = vp vs vp < m:
  by_cases hmlt : m < vp
  · exact h2_a2_card4_cg_cf2_lt hq4 hqp hs1 hpqs hm4 hr3 hvp3 hvp_v hm_s hM2 hMm_lt hMm hMy hndvd
      hsL2 hLc_b hLc2_eq hc_sum hcard hkp_lt hfu hfl hLc_ge h2Mm rfl hkcp1 hkcp_le h1m hrm2
      hLc2_len hLc2_sum hLc2_2 rfl rfl hkq_kcq htot_m hcmpl_mx hLc2_min_le hLc2_max_ge hmn_le_mx_pred hmlt
  · by_cases hm_eq_vp : m = vp
    · exact h2_a2_card4_cg_cf2_eq hq4 hqp hs1 hpqs hm4 hr3 hvp3 hvp_v hm_s hM2 hMy
        hsL2 hLc_b hLc2_eq hc_sum hcard hkp_lt hfu hfl h2Mm rfl hkcp_le h1m hrm2
        hLc2_len hLc2_sum hLc2_2 rfl hkq_kcq htot_m hcmpl_mx hLc2_min_le hLc2_max_ge hmn_le_mx_pred hm_eq_vp
    · exact h2_a2_card4_cg_cf2_gt hq4 hqp hs1 hpqs hm4 hr3 hvp3 hvp_v hM2 hMy hy_le_vp
        hsL hsL2 hLc_len1 hLc_b hLc2_eq hrm hc_sum hcard hnot_fin8 hkp_lt hfu hfl
        h2Mm hLc_ne rfl hkcp1 hkcp_le h1m hrm2 hLc2_len hLc2_sum hLc2_2 rfl rfl
        hkq_kcq htot_m hcmpl_mx hmlt hm_eq_vp hsolve_q

/-- Extracts the `{M, y, bf, cf, rb, Lc}` decomposition for `h2_a2_card4`. -/
private lemma h2_a2_card4_decomp {d m r c_min v vp M : ℕ} {c : Multiset ℕ} {rest : List ℕ}
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hcs : c.sum = d) (hc4 : 4 ≤ c.card)
    (hnot_mdiv : ∀ M, 2 ≤ M → M ∣ m → ¬ ∀ z ∈ c, M ∣ z)
    (hsRest : rest.Pairwise (· ≤ ·)) (hRest_len : rest.length = c.card - 1) (hRest_ne : rest ≠ [])
    (hc_v_rest : c = v ::ₘ (rest : Multiset ℕ))
    (_hcmin_2 : 2 ≤ c_min) (hcmin_lt_v : c_min < v)
    (hRest_b : ∀ z ∈ rest, c_min ≤ z ∧ z ≤ vp)
    (hRest_hd : rest[0]'(by omega) = c_min)
    (hM_def : M = min m c_min) (hM2 : 2 ≤ M) (hM_le_c : ∀ z ∈ c, M ≤ z) :
    ∃ (y rb : ℕ) (bf cf : Multiset ℕ) (Lc : List ℕ),
      M < y ∧ ¬ M ∣ y ∧
      M ∈ bf + cf ∧ y ∈ bf + cf ∧
      (∀ x ∈ bf, M ≤ x) ∧ (∀ z ∈ cf, M ≤ z) ∧
      bf.card + cf.card = 2 ∧
      ((bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m ∧ y ≤ vp ∧ (y < v ∨ ∃ u ∈ Lc, u < v)) ∨
       (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m ∧ M ≤ vp ∧ M < v) ∨
       (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m ∧ y ≤ vp)) ∧
      Lc.Pairwise (· ≤ ·) ∧
      (∀ z ∈ Lc, M ≤ z ∧ z ≤ vp) ∧
      cf + (Lc : Multiset ℕ) = (rest : Multiset ℕ) ∧
      m ::ₘ (bf + Multiset.replicate rb m) = Multiset.replicate r m := by
  by_cases hm_le : m ≤ c_min
  · have hM_eq : M = m := by rw [hM_def]; exact min_eq_left hm_le
    have hex_y : ∃ y ∈ rest, ¬ m ∣ y := by
      by_contra hall; push Not at hall
      have hm_rest : m ∣ rest.sum := by
        have : m ∣ (rest : Multiset ℕ).sum := Multiset.dvd_sum (fun z hz => hall z (Multiset.mem_coe.mp hz))
        simpa using this
      have hm_d : m ∣ d := ⟨r, by rw [mul_comm, hrm]⟩
      have hsum_v : rest.sum + v = d := by
        have := congrArg Multiset.sum hc_v_rest; simp at this; omega
      have hm_v : m ∣ v := (Nat.dvd_add_right hm_rest).mp (hsum_v ▸ hm_d)
      exact hnot_mdiv m (by omega) (dvd_refl m) (fun z hz => by
        rw [hc_v_rest] at hz; rcases Multiset.mem_cons.mp hz with rfl | hz'
        · exact hm_v
        · exact hall z (Multiset.mem_coe.mp hz'))
    rcases hex_y with ⟨y, hy_in, hny⟩
    rcases h2_sorted_erase hsRest hy_in with ⟨Lc, hsL, hL_eq, hL_len, _, hL_sub⟩
    have hMy : M < y := by
      have h1 := hM_le_c y (by rw [hc_v_rest]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy_in))
      by_contra hle; have heq : y = m := by omega
      exact hny (heq ▸ dvd_refl m)
    have hnot_c : y < v ∨ ∃ u ∈ Lc, u < v := by
      have hcmin_in : c_min ∈ y ::ₘ (Lc : Multiset ℕ) :=
        hL_eq ▸ Multiset.mem_coe.mpr (hRest_hd ▸ List.getElem_mem (by omega))
      rcases Multiset.mem_cons.mp hcmin_in with h1 | h2
      · left; omega
      · right; exact ⟨c_min, Multiset.mem_coe.mp h2, hcmin_lt_v⟩
    refine ⟨y, r - 2, {m}, {y}, Lc, hMy, hM_eq ▸ hny,
      Multiset.mem_add.mpr (Or.inl (hM_eq ▸ Multiset.mem_singleton_self m)),
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self y)),
      fun x hx => by simp at hx; omega, fun z hz => by simp at hz; omega,
      by simp, Or.inl ⟨rfl, rfl, rfl, hM_eq, (hRest_b y hy_in).2, hnot_c⟩,
      hsL, fun z hz => ⟨le_trans (hM_def ▸ min_le_right m c_min) (hRest_b z (hL_sub z hz)).1, (hRest_b z (hL_sub z hz)).2⟩,
      by rw [Multiset.singleton_add, hL_eq],
      by rw [Multiset.singleton_add, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; omega⟩
  · have hM_eq : M = c_min := by rw [hM_def]; exact min_eq_right (by omega)
    have hMm_lt : M < m := by omega
    have hrest_cons : rest = M :: rest.tail := by
      cases h : rest with
      | nil => exact absurd h hRest_ne
      | cons a l =>
        have : a = M := by
          have := hRest_hd; simp only [h, List.getElem_cons_zero] at this; omega
        simp [this]
    set rest1 := rest.tail
    have hsR1 : rest1.Pairwise (· ≤ ·) := by
      have h := hsRest; rw [hrest_cons] at h; exact (List.pairwise_cons.mp h).2
    have hR1_len : rest1.length = rest.length - 1 := by simp [rest1]
    have hR1_sub : ∀ z ∈ rest1, z ∈ rest := fun z hz => by rw [hrest_cons]; exact List.mem_cons_of_mem _ hz
    by_cases hMm : M ∣ m
    · have hex_y : ∃ y ∈ rest1, ¬ M ∣ y := by
        by_contra hall; push Not at hall
        have hM_r1 : M ∣ rest1.sum := by
          have : M ∣ (rest1 : Multiset ℕ).sum := Multiset.dvd_sum (fun z hz => hall z (Multiset.mem_coe.mp hz))
          simpa using this
        have hM_d : M ∣ d := dvd_trans hMm ⟨r, by rw [mul_comm, hrm]⟩
        have hsum_v : (M + rest1.sum) + v = d := by
          have h1 := congrArg Multiset.sum hc_v_rest
          have h2 := congrArg List.sum hrest_cons
          simp at h1 h2; omega
        have hM_v : M ∣ v := (Nat.dvd_add_right (dvd_add (dvd_refl M) hM_r1)).mp (hsum_v ▸ hM_d)
        exact hnot_mdiv M hM2 hMm (fun z hz => by
          rw [hc_v_rest] at hz; rcases Multiset.mem_cons.mp hz with rfl | hz'
          · exact hM_v
          · have hz'' : z ∈ M :: rest1 := hrest_cons ▸ Multiset.mem_coe.mp hz'
            rcases List.mem_cons.mp hz'' with hzM | hz'''
            · rw [hzM]
            · exact hall z hz''')
      rcases hex_y with ⟨y, hy_in, hny⟩
      rcases h2_sorted_erase hsR1 hy_in with ⟨Lc, hsL, hL_eq, hL_len, _, hL_sub⟩
      have hMy : M < y := by
        have h1 := (hRest_b y (hR1_sub y hy_in)).1
        by_contra hle; have heq : y = M := by clear * - h1 hle hM_eq; omega
        exact hny (heq ▸ dvd_refl M)
      refine ⟨y, r - 1, 0, {M, y}, Lc, hMy, hny,
        Multiset.mem_add.mpr (Or.inr (by simp)), Multiset.mem_add.mpr (Or.inr (by simp)),
        fun x hx => by simp at hx, fun z hz => by simp at hz; rcases hz with rfl | rfl; exact le_rfl; exact le_of_lt hMy,
        by simp, Or.inr (Or.inr ⟨rfl, rfl, rfl, hMm_lt, hMm, (hRest_b y (hR1_sub y hy_in)).2⟩),
        hsL, fun z hz => ⟨hM_eq.symm ▸ (hRest_b z (hR1_sub z (hL_sub z hz))).1, (hRest_b z (hR1_sub z (hL_sub z hz))).2⟩,
        by rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, ← hL_eq]
           conv_rhs => rw [hrest_cons]
           rfl,
        by rw [zero_add, ← Multiset.replicate_succ]; congr 1; clear * - hr3; omega⟩
    · refine ⟨m, r - 2, {m}, {M}, rest1, hMm_lt, hMm,
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self M)),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self m)),
        fun x hx => by simp at hx; rw [hx]; exact le_of_lt hMm_lt, fun z hz => by simp at hz; rw [hz],
        by simp, Or.inr (Or.inl ⟨rfl, rfl, rfl, hMm_lt, rfl,
          (hRest_b M (by rw [hrest_cons]; exact List.mem_cons_self)).2, hM_eq.symm ▸ hcmin_lt_v⟩),
        hsR1, fun z hz => ⟨hM_eq.symm ▸ (hRest_b z (hR1_sub z hz)).1, (hRest_b z (hR1_sub z hz)).2⟩,
        by rw [Multiset.singleton_add]; (conv_rhs => rw [hrest_cons]); rfl,
        by rw [Multiset.singleton_add, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; clear * - hr3; omega⟩

/-- `hq_ov1` sub-branch of `h2_a2_card4_dhi_clip`. -/
private lemma h2_a2_card4_dhi_clip_ov1 {d p q s m r v vp M y rb kp kcp kq kcq : ℕ}
    {c bf cf : Multiset ℕ} {Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hrm : r * m = d) (hv3 : 3 ≤ v) (hvp_v : vp ≤ v)
    (hnot_fin8 : ¬ (m = 4 ∧ c = 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * r - 3) 2))
    (hM2 : 2 ≤ M) (hMy : M < y)
    (hcases_full :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m ∧ y ≤ vp ∧ (y < v ∨ ∃ u ∈ Lc, u < v)) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m ∧ M ≤ vp ∧ M < v) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m ∧ y ≤ vp))
    (hcases :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m))
    (hsL : Lc.Pairwise (· ≤ ·)) (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hc_eq : c = v ::ₘ (cf + (Lc : Multiset ℕ))) (hc_sum : cf.sum + Lc.sum + v = d)
    (hLc_len1 : 1 ≤ Lc.length) (hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z)
    (hbf_sum_le : bf.sum ≤ m) (hkp_lt : kp < min rb (p - 3))
    (hkcp_def : kcp = p - 3 - kp) (hkq_def : kq = rb - (kp + 1)) (hkcq_def : kcq = Lc.length - kcp + 1)
    (hkcp1 : 1 ≤ kcp) (hkcp_le : kcp ≤ Lc.length) (hkq_kcq : kq + kcq = q - 3)
    (h1m : (kp + 1) * m = kp * m + m) (htot_m : (bf.sum + (kp + 1) * m) + (kq + 1) * m = d)
    (hcmpl_mx : minSum Lc kcp + maxSum Lc (Lc.length - kcp) = Lc.sum)
    (hraw_l : bf.sum + kp * m + m - 1 < cf.sum + minSum Lc kcp + 1)
    (_hclip : (kq + 1) * m ≤ q) (hkq2_m : q + 1 ≤ (kq + 2) * m)
    (hq_lo_c1 : q ≤ cf.sum + maxSum Lc (kcq - 1) + v - 1)
    (hp_lt_kp : p + 1 ≤ (kp + 1) * m)
    (hq_ov1 : bf.sum + (kq + 1) * m + 1 ≤ cf.sum + maxSum Lc (kcq - 1) + v - 1 ∧
        cf.sum + minSum Lc (kcq - 1) + 1 ≤ bf.sum + (kq + 1) * m + m - 1)
    (hsolve_at : ∀ f1 f2 k', 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ rb → k' ≤ f2 - 3 → f2 - 3 - k' ≤ Lc.length →
      max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + k' * m + 1) (cf.sum + minSum Lc (f2 - 3 - k') + 1)) ≤
        min (f2 + s) (min (bf.sum + k' * m + m - 1) (cf.sum + maxSum Lc (f2 - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hkq2_step : (kq + 2) * m = (kq + 1) * m + m := by ring
  have hmn_le_mx_q1 : minSum Lc (kcq - 1) ≤ maxSum Lc (kcq - 1) := minSum_le_maxSum hsL (by clear * - hkcq_def hkcp_le; omega)
  have hq_Dhi_b : bf.sum + (kq + 1) * m + 1 ≤ q + s := by
    clear * - htot_m hpqs hp_lt_kp hbf_sum_le hm3; omega
  have hq_Dhi_c : cf.sum + minSum Lc (kcq - 1) + 1 ≤ q + s := by
    have hcmpl_c : minSum Lc (kcq - 1) + maxSum Lc kcp = Lc.sum := by
      have h := minSum_add_maxSum_compl Lc (k := kcq - 1) (by clear * - hkcq_def hkcp_le; omega)
      rwa [show Lc.length - (kcq - 1) = kcp by clear * - hkcq_def hkcp_le; omega] at h
    have h2c : 2 * kcp ≤ maxSum Lc kcp := maxSum_ge_two_mul hLc_ge2 hkcp_le
    have hmn_le_mx_p : minSum Lc kcp ≤ maxSum Lc kcp := minSum_le_maxSum hsL hkcp_le
    by_cases hbf_ge : cf.sum ≤ bf.sum
    · rw [show Lc.length - kcp = kcq - 1 by clear * - hkcq_def hkcp_le; omega] at hcmpl_mx
      clear * - hbf_ge hq_Dhi_b htot_m hcmpl_mx hmn_le_mx_q1 hc_sum hraw_l h1m hv3 hm3; omega
    · rcases hcases with ⟨rfl, rfl, rfl, hMm⟩ | ⟨rfl, rfl, _, hMm_lt, _⟩ | ⟨rfl, rfl, rfl, hMm_lt, hMm⟩
      · have hLc_ge_m : kcp * m ≤ maxSum Lc kcp := by
          have h := list_length_mul_le_sum (L := Lc.drop (Lc.length - kcp)) (a := m)
            (fun z hz => hMm ▸ (hLc_b z (List.mem_of_mem_drop hz)).1)
          rw [List.length_drop, show Lc.length - (Lc.length - kcp) = kcp by clear * - hkcp_le; omega] at h; exact h
        have h3k : 3 * kcp ≤ kcp * m := by nlinarith only [hm3]
        have hy_v : y ≤ v := by
          rcases hcases_full with ⟨_, _, _, _, h1', _⟩ | ⟨_, hcf', _, _, _, _, _⟩ | ⟨hbf', _, _, _, _, _⟩
          · exact le_trans h1' hvp_v
          · exfalso; have hye := Multiset.singleton_inj.mp hcf'; clear * - hye hMy; omega
          · exfalso; exact (Multiset.singleton_ne_zero m) hbf'
        simp only [Multiset.sum_singleton] at hraw_l hcmpl_c hc_sum ⊢
        clear * - hLc_ge_m h3k hy_v hraw_l h1m hcmpl_c hmn_le_mx_p hc_sum hpqs hp_lt_kp hm3; omega
      · simp only [Multiset.sum_singleton] at hbf_ge; clear * - hbf_ge hMm_lt; omega
      · have h2Mm : 2 * M ≤ m := by
          rcases hMm with ⟨qm, hqm⟩
          have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
          nlinarith only [hqm, hqm2]
        have hy_v : y ≤ v := by
          rcases hcases_full with ⟨h0, _, _, _, _, _⟩ | ⟨h0, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, h1'⟩
          · exfalso; exact (Multiset.singleton_ne_zero m) h0.symm
          · exfalso; exact (Multiset.singleton_ne_zero m) h0.symm
          · exact le_trans h1' hvp_v
        have h4k : 4 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [h2Mm, hM2]
        simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hraw_l hc_sum ⊢
        by_cases hkp2 : 2 ≤ kp
        · clear * - h4k h2c hcmpl_c hmn_le_mx_p hraw_l h1m hc_sum hpqs hkp2 hkcp_def hkcp1 hkp_lt hq4 hqp hs1 hM2 hMy h2Mm hy_v hm3; omega
        · by_cases hkp0 : kp = 0
          · clear * - hkp0 h2c hcmpl_c hmn_le_mx_p hraw_l hc_sum hpqs hkcp_def hkcp1 hkp_lt hq4 hqp hs1 hM2 hMy h2Mm hy_v hm3; omega
          · have hkp1 : kp = 1 := by clear * - hkp2 hkp0; omega
            by_cases hkcp2 : 2 ≤ kcp
            · clear * - hkp1 hkcp2 h2c hcmpl_c hmn_le_mx_p hraw_l hc_sum hpqs hkcp_def hkp_lt hq4 hqp hs1 hM2 hMy h2Mm hy_v hm3; omega
            · have hkcp_eq1 : kcp = 1 := by clear * - hkcp1 hkcp2; omega
              by_cases hmx3 : 3 ≤ maxSum Lc 1
              · rw [hkcp_eq1] at hcmpl_c
                clear * - hmx3 hkp1 hkcp_eq1 hcmpl_c hc_sum hpqs hkcp_def hkp_lt hq4 hqp hs1 hv3; omega
              · have hmx2 : maxSum Lc 1 = 2 := by
                  have := maxSum_ge_two_mul hLc_ge2 hLc_len1; clear * - this hmx3; omega
                by_cases hv4 : 4 ≤ v
                · rw [hkcp_eq1] at hcmpl_c
                  clear * - hv4 hmx2 hkp1 hkcp_eq1 hcmpl_c hc_sum hpqs hkcp_def hkp_lt hq4 hqp hs1; omega
                · exfalso
                  have hv3' : v = 3 := by clear * - hv4 hv3; omega
                  have hall2 : ∀ z ∈ Lc, z = 2 := fun z hz => by
                    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
                    have h1 := list_getElem_mono_of_pairwise hsL (by clear * - hi; omega : i ≤ Lc.length - 1) (by clear * - hi; omega)
                    have h2 : Lc[Lc.length - 1]'(by clear * - hi; omega) = maxSum Lc 1 := by
                      have hd : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by clear * - hi; omega)] := by
                        rw [List.drop_eq_getElem_cons (by clear * - hi; omega)]
                        simp [show Lc.length - 1 + 1 = Lc.length by clear * - hi; omega]
                      simp [maxSum, hd]
                    have h3 := hLc_ge2 _ (List.getElem_mem hi); clear * - h1 h2 h3 hmx2; omega
                  have hm4' : m = 4 := by
                    have hmn2 : minSum Lc 1 = 2 := by
                      have h1 := minSum_le_maxSum hsL hLc_len1
                      have h2 := minSum_ge_two_mul hLc_ge2 hLc_len1; clear * - h1 h2 hmx2; omega
                    rw [hkp1, hkcp_eq1, hmn2] at hraw_l; clear * - hraw_l h2Mm hM2 hMy hy_v hv3' hm3; omega
                  apply hnot_fin8; refine ⟨hm4', ?_⟩
                  have hM2' : M = 2 := by clear * - h2Mm hM2 hm4'; omega
                  have hy3' : y = 3 := by clear * - hM2' hMy hy_v hv3'; omega
                  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 :=
                    Multiset.eq_replicate.mpr ⟨by simp, fun z hz => hall2 z (Multiset.mem_coe.mp hz)⟩
                  have hlen_eq : Lc.length + 1 = 2 * r - 3 := by
                    have h := congrArg Multiset.sum hLc_rep
                    simp only [Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul] at h
                    rw [hm4'] at hrm
                    clear * - h hc_sum hrm hM2' hy3' hv3'; omega
                  rw [hc_eq, hv3', hM2', hy3', hLc_rep, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
                  rw [← hlen_eq, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl
  exact hsolve_at p q (kq + 1) (by clear * - hq4 hqp; omega) hq4 hpqs (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hkq_def hkp_lt; omega) (by clear * - hkq_kcq hkcq_def hkcp_le; omega)
    (by clear * - hkq_kcq hkcq_def hkcp_le; omega) (by
    rw [show q - 3 - (kq + 1) = kcq - 1 by clear * - hkq_kcq hkcq_def hkcp_le; omega]
    clear * - hq_ov1 hq_Dhi_b hq_Dhi_c hq_lo_c1 hkq2_m hkq2_step hmn_le_mx_q1 hbf_sum_le hm3 hv3 hq4 hs1; omega)

/-- `hq_low` (`m = 4, M = 2, y = vp = v = 5, q = 4`) sub-branch of `h2_a2_card4_dhi_clip`. -/
private lemma h2_a2_card4_dhi_clip_low {d p q s m r c_min v vp M y rb kp kcp kq kcq : ℕ}
    {c bf cf : Multiset ℕ} {rest Lc2 Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hrm2 : (r - 2) * m + 2 * m = d)
    (hcs : c.sum = d) (hc4 : 4 ≤ c.card)
    (hc_v_rest : c = v ::ₘ (rest : Multiset ℕ)) (hcmin_2 : 2 ≤ c_min)
    (hRest_split : rest = Lc2 ++ [vp]) (hL2_len : Lc2.length = c.card - 2)
    (hRest_vp : (rest : Multiset ℕ) = vp ::ₘ (Lc2 : Multiset ℕ))
    (hRest_b : ∀ z ∈ rest, c_min ≤ z ∧ z ≤ vp) (hvp_v : vp ≤ v)
    (hcard : r + c.card = p + q - 2)
    (hM2 : 2 ≤ M) (_hMy : M < y)
    (hcases_full :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m ∧ y ≤ vp ∧ (y < v ∨ ∃ u ∈ Lc, u < v)) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m ∧ M ≤ vp ∧ M < v) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m ∧ y ≤ vp))
    (hsL : Lc.Pairwise (· ≤ ·))
    (hc_sum : cf.sum + Lc.sum + v = d) (hcard_L : rb + Lc.length = p + q - 6)
    (hLc_len1 : 1 ≤ Lc.length) (hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z)
    (hkq_def : kq = rb - (kp + 1)) (hkcq_def : kcq = Lc.length - kcp + 1)
    (hkcp1 : 1 ≤ kcp) (hkcp_le : kcp ≤ Lc.length) (hkq_kcq : kq + kcq = q - 3)
    (h1m : (kp + 1) * m = kp * m + m) (htot_m : (bf.sum + (kp + 1) * m) + (kq + 1) * m = d)
    (hcmpl_mx : minSum Lc kcp + maxSum Lc (Lc.length - kcp) = Lc.sum)
    (hraw_l : bf.sum + kp * m + m - 1 < cf.sum + minSum Lc kcp + 1)
    (hraw_u : ¬ (cf.sum + maxSum Lc (kcp - 1) + v - 1 < bf.sum + (kp + 1) * m + 1))
    (hclip : (kq + 1) * m ≤ q) (h2kq_le : 2 * kq ≤ kcq)
    (hq_low : bf.sum + (kq + 1) * m + m - 1 < cf.sum + minSum Lc (kcq - 1) + 1) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hmn_le_mx_q1 : minSum Lc (kcq - 1) ≤ maxSum Lc (kcq - 1) := minSum_le_maxSum hsL (by clear * - hkcq_def hkcp_le; omega)
  have hmn_sum_le : minSum Lc kcp + minSum Lc (kcq - 1) ≤ Lc.sum := by
    rw [show Lc.length - kcp = kcq - 1 by clear * - hkcq_def hkcp_le; omega] at hcmpl_mx
    clear * - hcmpl_mx hmn_le_mx_q1; omega
  rcases hcases_full with ⟨rfl, rfl, rfl, _, hy_vp, _⟩ | ⟨rfl, rfl, rfl, _, _, _, hM_v⟩ | ⟨rfl, rfl, rfl, hMm_lt, hMm, hy_vp⟩
  · exfalso
    have hy_v : y ≤ v := le_trans hy_vp hvp_v
    simp only [Multiset.sum_singleton] at hraw_l hq_low hc_sum htot_m
    clear * - hraw_l hq_low hc_sum htot_m hmn_sum_le h1m hy_v hm3; omega
  · exfalso
    simp only [Multiset.sum_singleton] at hraw_l hq_low hc_sum htot_m
    clear * - hraw_l hq_low hc_sum htot_m hmn_sum_le h1m hM_v hm3; omega
  · have h2Mm : 2 * M ≤ m := by
      rcases hMm with ⟨qm, hqm⟩
      have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
      nlinarith only [hqm, hqm2]
    have hy_v : y ≤ v := le_trans hy_vp hvp_v
    simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hraw_l hq_low hraw_u hc_sum htot_m
    have hm_eq4 : m = 4 := by clear * - hraw_l hq_low hmn_sum_le hc_sum htot_m h1m h2Mm hM2 hy_v; omega
    have hM_eq2 : M = 2 := by clear * - hm_eq4 h2Mm hM2; omega
    have hy_eq_v : y = v := by clear * - hraw_l hq_low hmn_sum_le hc_sum htot_m h1m hm_eq4 hM_eq2 hy_v; omega
    have hvp_eq_v : vp = v := by clear * - hy_eq_v hy_vp hvp_v; omega
    have hmn_eq_tot : minSum Lc kcp + minSum Lc (kcq - 1) = Lc.sum := by
      clear * - hraw_l hq_low hmn_sum_le hc_sum htot_m h1m hm_eq4 hM_eq2 hy_eq_v; omega
    have hmn_kcp_eq_mx : minSum Lc kcp = maxSum Lc kcp := by
      have h1 := minSum_add_maxSum_compl Lc (k := kcq - 1) (by clear * - hkcq_def hkcp_le; omega)
      rw [show Lc.length - (kcq - 1) = kcp by clear * - hkcq_def hkcp_le; omega] at h1
      clear * - h1 hmn_eq_tot; omega
    have hmx_step : maxSum Lc (kcp - 1) + 2 ≤ maxSum Lc kcp := by
      have hdp : Lc.drop (Lc.length - kcp) = (Lc.drop (Lc.length - kcp)).take 1 ++ Lc.drop (Lc.length - (kcp - 1)) := by
        have h1 := List.take_append_drop 1 (Lc.drop (Lc.length - kcp))
        rw [List.drop_drop, show Lc.length - kcp + 1 = Lc.length - (kcp - 1) by clear * - hkcp1 hkcp_le; omega] at h1
        exact h1.symm
      have htk_ge2 : 2 ≤ ((Lc.drop (Lc.length - kcp)).take 1).sum := by
        have hlen1 : ((Lc.drop (Lc.length - kcp)).take 1).length = 1 := by
          rw [List.length_take, List.length_drop]; clear * - hkcp1 hkcp_le; omega
        have h := list_length_mul_le_sum (L := (Lc.drop (Lc.length - kcp)).take 1) (a := 2)
          (fun z hz => hLc_ge2 z (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
        rw [hlen1] at h; clear * - h; omega
      dsimp only [maxSum]; rw [hdp, List.sum_append]; clear * - htk_ge2; omega
    rw [hm_eq4] at hclip hq_low hraw_l hraw_u htot_m h1m hrm
    have hv5 : 5 ≤ v := by
      clear * - hraw_l hq_low hraw_u hmn_eq_tot hc_sum htot_m hmn_kcp_eq_mx hmx_step h1m hM_eq2 hy_eq_v; omega
    have h2c_q : 2 * (kcq - 1) ≤ minSum Lc (kcq - 1) := minSum_ge_two_mul hLc_ge2 (by clear * - hkcq_def hkcp_le; omega)
    have hkq0 : kq = 0 := by
      clear * - hclip hq_low h2c_q hmn_eq_tot hc_sum htot_m hraw_l h1m hkq_kcq h2kq_le hM_eq2 hy_eq_v hv5 hq4; omega
    have hkcq1 : kcq = 1 := by
      clear * - hclip hkq0 h2c_q hmn_eq_tot hc_sum htot_m hraw_l h1m hkq_kcq hkcq_def hkcp_le hM_eq2 hy_eq_v hv5 hq4; omega
    have hq_eq4 : q = 4 := by clear * - hkq0 hkcq1 hkq_kcq; omega
    have hv_eq5 : v = 5 := by
      rw [hkq0] at hq_low htot_m
      rw [hkcq1] at hq_low hmn_eq_tot
      have hmn0 : minSum Lc (1 - 1) = 0 := by simp [minSum]
      rw [hmn0] at hq_low hmn_eq_tot
      clear * - hraw_l hq_low hmn_eq_tot hc_sum htot_m h1m hv5 hM_eq2 hy_eq_v; omega
    have hLc2_sum : Lc2.sum + 5 + 5 = d := by
      have h1 := congrArg Multiset.sum hc_v_rest
      have h2 := congrArg Multiset.sum hRest_vp
      simp only [Multiset.sum_cons, Multiset.sum_coe] at h1 h2
      clear * - h1 h2 hcs hv_eq5 hvp_eq_v; omega
    have h2Lc : 2 * Lc.length ≤ Lc.sum := by
      have h := list_length_mul_le_sum (L := Lc) (a := 2) hLc_ge2; clear * - h; omega
    have hs3 : 3 ≤ s := by
      clear * - h2Lc hc_sum hrm hcard_L hpqs hq_eq4 hM_eq2 hy_eq_v hv_eq5 hLc_len1 hr3; omega
    have hsol := h2_a2_opwb_finish_split (d := d) (f1 := p) (f2 := 4) (s := s)
      (m := 4) (r := r) (vp := 5) (v := 5) (k := 1) (Lc2 := Lc2) (c1 := (Lc2 : Multiset ℕ)) (c2 := 0)
      (by clear * - hq4 hqp; omega) le_rfl hs1 (hq_eq4 ▸ hpqs) (by decide) hr3 (by decide) le_rfl (by decide) (by clear * - hs3; omega)
      (fun z hz => ⟨le_trans hcmin_2 (hRest_b z (by rw [hRest_split]; exact List.mem_append_left _ hz)).1,
        le_trans (hRest_b z (by rw [hRest_split]; exact List.mem_append_left _ hz)).2 (by clear * - hvp_eq_v hv_eq5; omega)⟩)
      (hm_eq4 ▸ hrm2) hLc2_sum (by clear * - hcard hL2_len hc4 hq_eq4 hr3; omega) (by simp) (by clear * - hr3; omega) (by simp)
      (by simp only [show (4 : ℕ) ≤ 5 by decide, ↓reduceIte, zero_add, Multiset.sum_zero, add_zero,
            min_eq_left (by decide : (4 : ℕ) ≤ 5), max_eq_right (by decide : (4 : ℕ) ≤ 5)]
          clear * - hs3; omega)
      (by
        simp only [show (4 : ℕ) ≤ 5 by decide, ↓reduceIte, min_eq_left (by decide : (4 : ℕ) ≤ 5),
          max_eq_right (by decide : (4 : ℕ) ≤ 5)]
        intro _; right; right
        set S : Multiset ℕ := Multiset.replicate 1 4 + (2 ::ₘ 0)
        have hS_eq : S = {4, 2} := by
          simp only [S, Multiset.replicate_one, Multiset.insert_eq_cons, Multiset.add_cons, add_zero]
          exact Multiset.cons_swap 2 4 0
        have hg2 : S.gcd ≤ 2 := Nat.le_of_dvd (by decide) (Multiset.gcd_dvd (by simp [hS_eq]))
        simp only [Multiset.card_replicate, Multiset.card_cons, Multiset.card_zero,
          Multiset.sum_replicate, smul_eq_mul, Multiset.sum_cons, Multiset.sum_zero]
        clear * - hg2; omega)
    exact h2_real_cast rfl (by rw [hq_eq4]) (by rw [hm_eq4]) (by rw [hc_v_rest, hRest_vp, hvp_eq_v, hv_eq5]) hsol

/-- Closes the `Dhi`-clipped crossing-gap branch of `h2_a2_card4`. -/
private lemma h2_a2_card4_dhi_clip {d p q s m r c_min v vp M y rb kp kcp kq kcq Dlo Dhi : ℕ}
    {c bf cf : Multiset ℕ} {rest Lc2 Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hm_s : m - 2 ≤ s) (hrm2 : (r - 2) * m + 2 * m = d)
    (hcs : c.sum = d) (hc4 : 4 ≤ c.card)
    (hc_v_rest : c = v ::ₘ (rest : Multiset ℕ)) (hcmin_2 : 2 ≤ c_min) (hv3 : 3 ≤ v)
    (hRest_split : rest = Lc2 ++ [vp]) (hL2_len : Lc2.length = c.card - 2)
    (hRest_vp : (rest : Multiset ℕ) = vp ::ₘ (Lc2 : Multiset ℕ))
    (hRest_b : ∀ z ∈ rest, c_min ≤ z ∧ z ≤ vp) (hvp_v : vp ≤ v)
    (hcard : r + c.card = p + q - 2)
    (hnot_fin8 : ¬ (m = 4 ∧ c = 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * r - 3) 2))
    (hM2 : 2 ≤ M) (hMy : M < y)
    (hcases_full :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m ∧ y ≤ vp ∧ (y < v ∨ ∃ u ∈ Lc, u < v)) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m ∧ M ≤ vp ∧ M < v) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m ∧ y ≤ vp))
    (hcases :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m))
    (hsL : Lc.Pairwise (· ≤ ·)) (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hc_eq : c = v ::ₘ (cf + (Lc : Multiset ℕ)))
    (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard_L : rb + Lc.length = p + q - 6) (hLc_len1 : 1 ≤ Lc.length) (hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z)
    (hbf_sum_le : bf.sum ≤ m) (hcf_sum_b : 2 ≤ cf.sum ∧ cf.sum + 1 ≤ Dhi)
    (hDlo_def : Dlo = max p (max (bf.sum + 1) (cf.sum + 1))) (hDhi_def : Dhi = p + s)
    (hDlo_le_Dhi : Dlo ≤ Dhi)
    (hkp_lt : kp < min rb (p - 3))
    (hPk : max Dlo (bf.sum + kp * m + 1) ≤ min Dhi (cf.sum + maxSum Lc (p - 3 - kp) + v - 1))
    (hfail_u : min Dhi (cf.sum + maxSum Lc (p - 3 - (kp + 1)) + v - 1) < max Dlo (bf.sum + (kp + 1) * m + 1))
    (hkcp_def : kcp = p - 3 - kp) (hkq_def : kq = rb - (kp + 1)) (hkcq_def : kcq = Lc.length - kcp + 1)
    (hkcp1 : 1 ≤ kcp) (hkcp_le : kcp ≤ Lc.length) (hkq_kcq : kq + kcq = q - 3)
    (h1m : (kp + 1) * m = kp * m + m)
    (htot_m : (bf.sum + (kp + 1) * m) + (kq + 1) * m = d)
    (hcmpl_mx : minSum Lc kcp + maxSum Lc (Lc.length - kcp) = Lc.sum)
    (hraw_l : bf.sum + kp * m + m - 1 < cf.sum + minSum Lc kcp + 1)
    (hraw_u : ¬ (cf.sum + maxSum Lc (kcp - 1) + v - 1 < bf.sum + (kp + 1) * m + 1))
    (hsolve_at : ∀ f1 f2 k', 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ rb → k' ≤ f2 - 3 → f2 - 3 - k' ≤ Lc.length →
      max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + k' * m + 1) (cf.sum + minSum Lc (f2 - 3 - k') + 1)) ≤
        min (f2 + s) (min (bf.sum + k' * m + m - 1) (cf.sum + maxSum Lc (f2 - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hp_le_u : p ≤ cf.sum + maxSum Lc (kcp - 1) + v - 1 := by
    have h3k : 3 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm3]
    have h2c : 2 * (kcp - 1) ≤ maxSum Lc (kcp - 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcp_le; omega)
    clear * - h3k h2c hraw_u hcf_sum_b hv3 hkcp_def hkcp1 hkp_lt; omega
  have hclip : (kq + 1) * m ≤ q := by
    rw [show p - 3 - (kp + 1) = kcp - 1 by clear * - hkcp_def hkp_lt; omega] at hfail_u
    rw [hDlo_def, hDhi_def] at hfail_u hDlo_le_Dhi
    clear * - hfail_u hDlo_le_Dhi hraw_u hp_le_u htot_m hpqs hv3; omega
  have hkq2_m : q + 1 ≤ (kq + 2) * m := by
    rw [hDlo_def, hDhi_def] at hPk
    have h1 : bf.sum + kp * m + 1 ≤ p + s := le_trans (le_max_right _ _) (le_trans hPk (min_le_left _ _))
    have h2 : (kq + 2) * m = (kq + 1) * m + m := by ring
    clear * - h1 h2 h1m htot_m hpqs; omega
  have hkq2_step : (kq + 2) * m = (kq + 1) * m + m := by ring
  have h2kq_le : 2 * kq ≤ kcq := by
    have h3q : 3 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm3]
    clear * - h3q hclip hkq_kcq; omega
  have hmin_kcq_le : minSum Lc kcq + 2 ≤ (kq + 1) * m := by
    have hcmpl_q := minSum_add_maxSum_compl Lc (k := kcq) (by clear * - hkcq_def hkcp1 hkcp_le; omega)
    rw [show Lc.length - kcq = kcp - 1 by clear * - hkcq_def hkcp1 hkcp_le; omega] at hcmpl_q
    clear * - hcmpl_q hraw_u htot_m hc_sum; omega
  have hkq_mul : (kq + 1) * m = kq * m + m := by ring
  have hmn_le_mx_q : minSum Lc kcq ≤ maxSum Lc kcq := minSum_le_maxSum hsL (by clear * - hkcq_def hkcp1 hkcp_le; omega)
  have hq_lo_c1 : q ≤ cf.sum + maxSum Lc (kcq - 1) + v - 1 := by
    have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcq_def hkcp_le; omega)
    clear * - h2c h2kq_le hkq_kcq hcf_sum_b hv3 hq4; omega
  have hq_lo_c0 : q + 1 ≤ cf.sum + maxSum Lc kcq + v - 1 := by
    have h2c : 2 * kcq ≤ maxSum Lc kcq := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcq_def hkcp1 hkcp_le; omega)
    clear * - h2c h2kq_le hkq_kcq hcf_sum_b hv3 hq4; omega
  by_cases hkp_small : (kp + 1) * m ≤ p
  · have hcf_lt_bf : cf.sum < m ∧ bf.sum = m := by
      rcases hcases with ⟨rfl, rfl, rfl, hMm⟩ | ⟨rfl, rfl, rfl, hMm_lt, _⟩ | ⟨rfl, _, _, _, _⟩
      · exfalso
        have hLc_ge_m : Lc.length * m ≤ Lc.sum := list_length_mul_le_sum (fun z hz => hMm ▸ (hLc_b z hz).1)
        have hr_ge : Lc.length + 3 ≤ r := by
          have h1 : (Lc.length + 2) * m + 2 ≤ d := by
            have hy_gt : m + 1 ≤ y := by clear * - hMm hMy; omega
            have hv_gt : m + 1 ≤ v := by
              rcases hcases_full with ⟨_, _, _, _, h1', _⟩ | ⟨_, _, _, h1', _, _, _⟩ | ⟨h0, _, _, _, _, _⟩
              · clear * - hy_gt h1' hvp_v; omega
              · clear * - hMm h1'; omega
              · exfalso; exact (Multiset.singleton_ne_zero m) h0
            simp only [Multiset.sum_singleton] at hc_sum
            have hmul : (Lc.length + 2) * m = Lc.length * m + 2 * m := by ring
            clear * - hLc_ge_m hy_gt hv_gt hc_sum hmul; omega
          nlinarith only [h1, hrm]
        have h3kp : 3 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm3]
        have hLc_len2 : 2 ≤ Lc.length := by
          have h := congrArg Multiset.card hc_eq; simp at h; clear * - h hc4; omega
        clear * - hr_ge h3kp hkp_small hLc_len2 hcard_L hkq_def hkp_lt hkq_kcq h2kq_le hq4 hqp hr3; omega
      · simp; exact hMm_lt
      · exfalso
        rw [show p - 3 - (kp + 1) = kcp - 1 by clear * - hkcp_def hkp_lt; omega] at hfail_u
        rw [hDlo_def, hDhi_def] at hfail_u hDlo_le_Dhi
        simp only [Multiset.sum_zero, zero_add] at hfail_u hraw_u hp_le_u
        clear * - hfail_u hraw_u hp_le_u hDlo_le_Dhi hkp_small hcf_sum_b hv3 hs1; omega
    have hq_Dhi_b : bf.sum + kq * m + 1 ≤ q + s := by
      clear * - hclip hkq_mul hcf_lt_bf hs1; omega
    have hq_Dhi_c : cf.sum + minSum Lc kcq + 1 ≤ q + s := by
      clear * - hcf_lt_bf hmin_kcq_le hclip hm_s hm3; omega
    exact hsolve_at p q kq (by clear * - hq4 hqp; omega) hq4 hpqs (Or.inl ⟨rfl, rfl⟩)
      (by clear * - hkq_def hkp_lt; omega) (by clear * - hkq_kcq; omega) (by clear * - hkq_kcq hkcq_def hkcp1 hkcp_le; omega) (by
      rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega]
      clear * - hq_Dhi_b hq_Dhi_c hq_lo_c0 hcf_lt_bf hmin_kcq_le hmn_le_mx_q hclip hkq2_m hkq2_step hkq_mul hcf_sum_b hv3 hm3 hq4 hs1; omega)
  · have hp_lt_kp : p + 1 ≤ (kp + 1) * m := by clear * - hkp_small; omega
    by_cases hq_ov1 : bf.sum + (kq + 1) * m + 1 ≤ cf.sum + maxSum Lc (kcq - 1) + v - 1 ∧
        cf.sum + minSum Lc (kcq - 1) + 1 ≤ bf.sum + (kq + 1) * m + m - 1
    · exact h2_a2_card4_dhi_clip_ov1 hq4 hqp hs1 hpqs hm3 hrm hv3 hvp_v hnot_fin8 hM2 hMy
        hcases_full hcases hsL hLc_b hc_eq hc_sum hLc_len1 hLc_ge2 hbf_sum_le hkp_lt
        hkcp_def hkq_def hkcq_def hkcp1 hkcp_le hkq_kcq h1m htot_m hcmpl_mx hraw_l
        hclip hkq2_m hq_lo_c1 hp_lt_kp hq_ov1 hsolve_at
    · by_cases hq_hi : cf.sum + maxSum Lc (kcq - 1) + v - 1 < bf.sum + (kq + 1) * m + 1
      · have hbf_eq_m : bf.sum = m := by
          rcases hcases with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, rfl, _, hMm_lt, hMm⟩
          · simp
          · simp
          · exfalso
            have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcq_def hkcp_le; omega)
            have h2m : 2 * M ≤ m := by
              rcases hMm with ⟨qm, hqm⟩
              have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
              nlinarith only [hqm, hqm2]
            have h4q : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [h2m, hM2]
            simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hq_hi
            clear * - h2c h4q hq_hi hclip hkq_kcq hM2 hMy hv3 hq4; omega
        have hq_ov0 : cf.sum + minSum Lc kcq + 1 ≤ bf.sum + kq * m + m - 1 := by
          by_contra hlt
          rcases hcases with ⟨rfl, rfl, _, hMm⟩ | ⟨rfl, rfl, _, hMm_lt, _⟩ | ⟨rfl, _, _, _, _⟩
          · have hmx_ge : (kcq - 1) * m ≤ maxSum Lc (kcq - 1) := by
              have h := list_length_mul_le_sum (L := Lc.drop (Lc.length - (kcq - 1))) (a := m)
                (fun z hz => hMm ▸ (hLc_b z (List.mem_of_mem_drop hz)).1)
              rw [List.length_drop, show Lc.length - (Lc.length - (kcq - 1)) = kcq - 1 by clear * - hkcq_def hkcp_le; omega] at h; exact h
            simp only [Multiset.sum_singleton] at hq_hi hlt
            have h1 : (kcq + 1) * m + 2 ≤ (kq + 2) * m + 1 := by
              have hkc1 : 1 ≤ kcq := by clear * - hkcq_def hkcp_le; omega
              have ha : (kcq + 1) * m = (kcq - 1) * m + 2 * m := by
                calc (kcq + 1) * m = ((kcq - 1) + 2) * m := by congr 1; clear * - hkc1; omega
                  _ = (kcq - 1) * m + 2 * m := by ring
              have hb : (kq + 2) * m = m + (kq + 1) * m := by ring
              have hy_gt : m + 1 ≤ y := by clear * - hMm hMy; omega
              have hv_gt : m + 1 ≤ v := by
                rcases hcases_full with ⟨_, _, _, _, h1', _⟩ | ⟨_, _, _, h1', _, _, _⟩ | ⟨h0, _, _, _, _, _⟩
                · clear * - hy_gt h1' hvp_v; omega
                · clear * - hMm h1'; omega
                · exfalso; exact (Multiset.singleton_ne_zero m) h0
              clear * - hmx_ge hq_hi ha hb hy_gt hv_gt; omega
            have hkcq_le_kq : kcq ≤ kq := by nlinarith only [h1, hm3]
            have h3q : 3 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm3]
            clear * - hkcq_le_kq h3q hclip hkq_kcq hq4; omega
          · simp only [Multiset.sum_singleton] at hlt
            clear * - hlt hmin_kcq_le hkq_mul hMm_lt hm3; omega
          · simp at hbf_eq_m; clear * - hbf_eq_m hm3; omega
        have hq_Dhi_b : bf.sum + kq * m + 1 ≤ q + s := by
          clear * - hclip hkq_mul hbf_eq_m hs1; omega
        have hq_Dhi_c : cf.sum + minSum Lc kcq + 1 ≤ q + s := by
          clear * - hq_ov0 htot_m hkq_mul hpqs hp_lt_kp hm3; omega
        exact hsolve_at p q kq (by clear * - hq4 hqp; omega) hq4 hpqs (Or.inl ⟨rfl, rfl⟩)
          (by clear * - hkq_def hkp_lt; omega) (by clear * - hkq_kcq; omega) (by clear * - hkq_kcq hkcq_def hkcp1 hkcp_le; omega) (by
          rw [show q - 3 - kq = kcq by clear * - hkq_kcq; omega]
          clear * - hq_ov0 hq_Dhi_b hq_Dhi_c hq_lo_c0 hbf_eq_m hmn_le_mx_q hclip hkq2_m hkq2_step hkq_mul hcf_sum_b hv3 hm3 hq4 hs1; omega)
      · have hq_low : bf.sum + (kq + 1) * m + m - 1 < cf.sum + minSum Lc (kcq - 1) + 1 := by
          clear * - hq_ov1 hq_hi; omega
        exact h2_a2_card4_dhi_clip_low hq4 hqp hs1 hpqs hm3 hr3 hrm hrm2 hcs hc4 hc_v_rest hcmin_2
          hRest_split hL2_len hRest_vp hRest_b hvp_v hcard hM2 hMy hcases_full hsL hc_sum
          hcard_L hLc_len1 hLc_ge2 hkq_def hkcq_def hkcp1 hkcp_le hkq_kcq h1m htot_m hcmpl_mx
          hraw_l hraw_u hclip h2kq_le hq_low

/-- Runs `h2_const_find_k` at `f2 = p` for `h2_a2_card4` and extracts either an overlap or a crossing gap with raw `hraw_l`. -/
private lemma h2_a2_card4_find_cg {d p q s m r v vp M y rb : ℕ}
    {c bf cf : Multiset ℕ} {Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d) (hc4 : 4 ≤ c.card) (hv3 : 3 ≤ v) (hvp_v : vp ≤ v)
    (hc_r3 : 2 ≤ (c.filter (3 ≤ ·)).card) (hM2 : 2 ≤ M) (hMy : M < y)
    (hcases_full :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m ∧ y ≤ vp ∧ (y < v ∨ ∃ u ∈ Lc, u < v)) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m ∧ M ≤ vp ∧ M < v) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m ∧ y ≤ vp))
    (hcases :
      (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m))
    (hsL : Lc.Pairwise (· ≤ ·)) (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hc_eq : c = v ::ₘ (cf + (Lc : Multiset ℕ)))
    (hb_sum : bf.sum + rb * m + m = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard_L : rb + Lc.length = p + q - 6) (hLc_len1 : 1 ≤ Lc.length) (hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z) :
    bf.sum ≤ m ∧ (2 ≤ cf.sum ∧ cf.sum + 1 ≤ p + s) ∧
    max p (max (bf.sum + 1) (cf.sum + 1)) ≤ p + s ∧
    (∃ kp, max 0 (p - 3 - Lc.length) ≤ kp ∧ kp ≤ min rb (p - 3) ∧
      max (max p (max (bf.sum + 1) (cf.sum + 1))) (bf.sum + kp * m + 1) ≤
        min (p + s) (cf.sum + maxSum Lc (p - 3 - kp) + v - 1) ∧
      ((max (max p (max (bf.sum + 1) (cf.sum + 1)))
          (max (bf.sum + kp * m + 1) (cf.sum + minSum Lc (p - 3 - kp) + 1)) ≤
        min (p + s) (min (bf.sum + kp * m + m - 1) (cf.sum + maxSum Lc (p - 3 - kp) + v - 1))) ∨
       (kp < min rb (p - 3) ∧
        min (p + s) (cf.sum + maxSum Lc (p - 3 - (kp + 1)) + v - 1) <
          max (max p (max (bf.sum + 1) (cf.sum + 1))) (bf.sum + (kp + 1) * m + 1) ∧
        bf.sum + kp * m + m - 1 < cf.sum + minSum Lc (p - 3 - kp) + 1))) := by
  set klo := max 0 (p - 3 - Lc.length)
  set khi := min rb (p - 3)
  set Dlo := max p (max (bf.sum + 1) (cf.sum + 1))
  set Dhi := p + s
  have hbf_sum_le : bf.sum ≤ m := by
    rcases hcases with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ <;> simp
  have hcf_sum_b : 2 ≤ cf.sum ∧ cf.sum + 1 ≤ Dhi := by
    have h1 : 2 ≤ cf.sum := by
      rcases hcases with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _, _⟩ | ⟨_, rfl, _, _, _⟩ <;> simp <;> clear * - hM2 hMy <;> omega
    have h2 : cf.sum + 1 ≤ p + s := by
      have hLc_s2 : 2 ≤ Lc.sum := by
        have h := list_length_mul_le_sum (L := Lc) (a := 2) hLc_ge2; clear * - h hLc_len1; omega
      have h3m : 3 * m ≤ d := by rw [← hrm]; exact Nat.mul_le_mul_right m hr3
      rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, hMm_lt, _⟩ | ⟨rfl, rfl, rfl, hMm_lt, hMm⟩
      · have hy_v : y ≤ v := by
          rcases hcases_full with ⟨_, _, _, _, h1', _⟩ | ⟨_, hcf', _, _, _, _, _⟩ | ⟨h0, _, _, _, _, _⟩
          · exact le_trans h1' hvp_v
          · exfalso; have hye := Multiset.singleton_inj.mp hcf'; clear * - hye hMy; omega
          · exfalso; exact (Multiset.singleton_ne_zero m) h0
        simp only [Multiset.sum_singleton] at hc_sum ⊢; clear * - hy_v hc_sum hLc_s2 hpqs hqp hq4 hs1; omega
      · simp only [Multiset.sum_singleton] at hc_sum ⊢; clear * - hMm_lt h3m hpqs hqp hq4 hs1; omega
      · have h2Mm : 2 * M ≤ m := by
          rcases hMm with ⟨qm, hqm⟩
          have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
          nlinarith only [hqm, hqm2]
        have hy_v : y ≤ v := by
          rcases hcases_full with ⟨h0, _, _, _, _, _⟩ | ⟨h0, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, h1'⟩
          · exfalso; exact (Multiset.singleton_ne_zero m) h0.symm
          · exfalso; exact (Multiset.singleton_ne_zero m) h0.symm
          · exact le_trans h1' hvp_v
        have h4r : 4 * r ≤ d := by rw [← hrm]; nlinarith only [h2Mm, hM2]
        have h2Lc : 2 * Lc.length ≤ Lc.sum := by have h := list_length_mul_le_sum (L := Lc) (a := 2) hLc_ge2; clear * - h; omega
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hc_sum ⊢
        clear * - h2Mm hy_v h4r h3m h2Lc hcard_L hc_sum hpqs hqp hq4 hr3 hs1 hM2 hMy; omega
    exact ⟨h1, h2⟩
  have hDlo_le_Dhi : Dlo ≤ Dhi := by
    dsimp only [Dlo, Dhi]
    have h3m : 3 * m ≤ d := by rw [← hrm]; exact Nat.mul_le_mul_right m hr3
    clear * - hbf_sum_le hcf_sum_b h3m hpqs hqp hs1; omega
  have hok_u_lo : max Dlo (bf.sum + klo * m + 1) ≤ min Dhi (cf.sum + maxSum Lc (p - 3 - klo) + v - 1) := by
    by_cases hklo0 : p - 3 ≤ Lc.length
    · have hklo_eq : klo = 0 := by dsimp only [klo]; clear * - hklo0; omega
      rw [hklo_eq, zero_mul, add_zero, Nat.sub_zero]
      have h2m : 2 * (p - 3) ≤ maxSum Lc (p - 3) := maxSum_ge_two_mul hLc_ge2 hklo0
      have hhalf : Lc.sum ≤ 2 * maxSum Lc (p - 3) := by
        have hcomp := minSum_add_maxSum_compl Lc (k := Lc.length - (p - 3)) (by clear * - hklo0; omega)
        rw [show Lc.length - (Lc.length - (p - 3)) = p - 3 by clear * - hklo0; omega] at hcomp
        have hle_len : Lc.length - (p - 3) ≤ p - 3 := by
          have hr_ge : rb ≥ 1 := by rcases hcases with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ <;> clear * - hr3 <;> omega
          clear * - hr_ge hcard_L hqp hq4; omega
        have hmn_le : minSum Lc (Lc.length - (p - 3)) ≤ maxSum Lc (p - 3) := by
          have h1 : minSum Lc (Lc.length - (p - 3)) ≤ minSum Lc (p - 3) := by
            have htk : Lc.take (p - 3) = Lc.take (Lc.length - (p - 3)) ++ (Lc.drop (Lc.length - (p - 3))).take (p - 3 - (Lc.length - (p - 3))) := by
              conv_lhs => rw [show p - 3 = (Lc.length - (p - 3)) + (p - 3 - (Lc.length - (p - 3))) by clear * - hle_len; omega]
              rw [List.take_add]
            simp only [minSum, htk, List.sum_append]; clear * -; omega
          exact le_trans h1 (minSum_le_maxSum hsL hklo0)
        clear * - hcomp hmn_le; omega
      have hbf_ok : bf.sum + 1 ≤ cf.sum + maxSum Lc (p - 3) + v - 1 := by
        have h3m : 3 * m ≤ d := by rw [← hrm]; exact Nat.mul_le_mul_right m hr3
        rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, _, _, _, _⟩
        · simp at hc_sum ⊢; clear * - h3m hc_sum hhalf hM2 hMy hm3 hv3; omega
        · simp at hc_sum ⊢; clear * - h3m hc_sum hhalf hM2 hm3 hv3; omega
        · simp; clear * - hcf_sum_b hv3; omega
      dsimp only [Dlo, Dhi]; clear * - hDlo_le_Dhi h2m hbf_ok hcf_sum_b hq4 hqp hv3; omega
    · have hklo_eq : klo = p - 3 - Lc.length := by dsimp only [klo]; clear * - hklo0; omega
      have hkc_eq : p - 3 - klo = Lc.length := by clear * - hklo_eq hklo0; omega
      rw [hkc_eq, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
      have hq_mul : (q - 2) * m + (bf.sum + klo * m) = d := by
        have h1 : klo + (q - 3) = rb := by clear * - hklo_eq hklo0 hcard_L hq4 hqp; omega
        have h2 : (q - 2) * m = (q - 3) * m + m := by
          calc (q - 2) * m = ((q - 3) + 1) * m := by congr 1; clear * - hq4; omega
            _ = (q - 3) * m + m := by ring
        have h3 : (q - 3) * m + klo * m = rb * m := by rw [← Nat.add_mul]; congr 1; clear * - h1; omega
        clear * - h2 h3 hb_sum; omega
      have h3q : 3 * (q - 2) ≤ (q - 2) * m := by nlinarith only [hm3]
      dsimp only [Dlo, Dhi]; clear * - hDlo_le_Dhi hq_mul h3q hc_sum hpqs hq4 hqp hs1; omega
  have hok_l_hi : max Dlo (cf.sum + minSum Lc (p - 3 - khi) + 1) ≤ min Dhi (bf.sum + khi * m + m - 1) := by
    by_cases hkhi_rb : rb ≤ p - 3
    · have hkhi_eq : khi = rb := by dsimp only [khi]; clear * - hkhi_rb; omega
      rw [hkhi_eq]
      have hcmpl := minSum_add_maxSum_compl Lc (k := p - 3 - rb) (by clear * - hkhi_rb hcard_L hq4 hqp; omega)
      have h2q : 2 * (q - 3) ≤ maxSum Lc (q - 3) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkhi_rb hcard_L hq4 hqp; omega)
      rw [show Lc.length - (p - 3 - rb) = q - 3 by clear * - hkhi_rb hcard_L hq4 hqp; omega] at hcmpl
      dsimp only [Dlo, Dhi]; clear * - hDlo_le_Dhi hcmpl h2q hb_sum hc_sum hpqs hq4 hqp hs1 hm3 hv3; omega
    · have hkhi_eq : khi = p - 3 := by dsimp only [khi]; clear * - hkhi_rb; omega
      rw [hkhi_eq, Nat.sub_self, show minSum Lc 0 = 0 by simp [minSum], add_zero]
      have h3p : 3 * (p - 2) ≤ (p - 2) * m := by nlinarith only [hm3]
      have hp2_mul : (p - 2) * m = (p - 3) * m + m := by
        calc (p - 2) * m = ((p - 3) + 1) * m := by congr 1; clear * - hq4 hqp; omega
          _ = (p - 3) * m + m := by ring
      have h2p_d : d + 2 * m ≤ 2 * ((p - 2) * m) := by
        have h1 : r + 2 ≤ 2 * (p - 2) := by
          have hc_c := congrArg Multiset.card hc_eq
          simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card] at hc_c
          rcases hcases with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _, _⟩ | ⟨_, rfl, rfl, _, _⟩ <;>
            (simp only [Multiset.card_singleton, Multiset.insert_eq_cons, Multiset.card_cons] at hc_c;
             clear * - hc_c hc4 hcard_L hqp hq4 hr3; omega)
        have h2 : (r + 2) * m ≤ 2 * (p - 2) * m := Nat.mul_le_mul_right m h1
        rw [Nat.add_mul, hrm] at h2; nlinarith only [h2]
      have hcf_ok : cf.sum + 1 ≤ bf.sum + (p - 3) * m + m - 1 := by
        have hLc_s2 : 2 ≤ Lc.sum := by
          have h := list_length_mul_le_sum (L := Lc) (a := 2) hLc_ge2; clear * - h hLc_len1; omega
        rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, hMm_lt, _⟩ | ⟨rfl, rfl, _, hMm_lt, hMm⟩
        · have hy_v : y ≤ v := by
            rcases hcases_full with ⟨_, _, _, _, h1', _⟩ | ⟨_, hcf', _, _, _, _, _⟩ | ⟨h0, _, _, _, _, _⟩
            · exact le_trans h1' hvp_v
            · exfalso; have hye := Multiset.singleton_inj.mp hcf'; clear * - hye hMy; omega
            · exfalso; exact (Multiset.singleton_ne_zero m) h0
          simp at hc_sum ⊢; clear * - hy_v hc_sum hLc_s2 h2p_d hp2_mul hm3; omega
        · simp; clear * - hMm_lt hm3; omega
        · have h2Mm : 2 * M ≤ m := by
            rcases hMm with ⟨qm, hqm⟩
            have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
            nlinarith only [hqm, hqm2]
          have hy_v : y ≤ v := by
            rcases hcases_full with ⟨h0, _, _, _, _, _⟩ | ⟨h0, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, h1'⟩
            · exfalso; exact (Multiset.singleton_ne_zero m) h0.symm
            · exfalso; exact (Multiset.singleton_ne_zero m) h0.symm
            · exact le_trans h1' hvp_v
          simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hc_sum ⊢
          clear * - h2Mm hy_v hc_sum hLc_s2 h2p_d hp2_mul hm3 hM2 hMy; omega
      dsimp only [Dlo, Dhi]; clear * - hDlo_le_Dhi h3p hp2_mul hcf_ok hbf_sum_le hq4 hqp hm3; omega
  rcases h2_const_find_k (Lc := Lc) (a := m) (w := m) (v := v) (sb := bf.sum) (sc := cf.sum)
      (target := p - 3) (klo := klo) (khi := khi) (d2_lo := Dlo) (d2_hi := Dhi)
      hsL (by clear * - hm3; omega) (by clear * - hv3; omega)
      (by dsimp only [klo, khi]; clear * - hcard_L hq4 hqp; omega) (by dsimp only [khi]; exact min_le_right _ _)
      (by dsimp only [klo]; clear * -; omega) hDlo_le_Dhi hok_u_lo hok_l_hi with
    ⟨kp, hkp_lo, hkp_hi, hPk, hov | ⟨hkp_lt, hfail_u, hfail_l⟩⟩
  · exact ⟨hbf_sum_le, hcf_sum_b, hDlo_le_Dhi, kp, hkp_lo, hkp_hi, hPk, Or.inl hov⟩
  · set kcp := p - 3 - kp
    set kq := rb - (kp + 1)
    set kcq := Lc.length - kcp + 1
    have hkcp1 : 1 ≤ kcp := by dsimp only [khi] at hkp_lt; clear * - hkp_lt; dsimp only [kcp]; omega
    have hkcp_le : kcp ≤ Lc.length := by dsimp only [klo] at hkp_lo; clear * - hkp_lo; dsimp only [kcp]; omega
    have hkq_kcq : kq + kcq = q - 3 := by clear * - hcard_L hkp_lt hkcp_le hq4 hqp; dsimp only [kq, kcq, kcp, khi] at *; omega
    have h1m : (kp + 1) * m = kp * m + m := by ring
    have htot_m : (bf.sum + (kp + 1) * m) + (kq + 1) * m = d := by
      have h1 : (kp + 1) + (kq + 1) = rb + 1 := by dsimp only [khi] at hkp_lt; clear * - hkp_lt; dsimp only [kq]; omega
      have h2 : (kp + 1) * m + (kq + 1) * m = rb * m + m := by rw [← Nat.add_mul, h1, Nat.add_mul, one_mul]
      clear * - h2 hb_sum; omega
    have hcmpl_mx := minSum_add_maxSum_compl Lc (k := kcp) hkcp_le
    have hraw_l : bf.sum + kp * m + m - 1 < cf.sum + minSum Lc kcp + 1 := by
      by_contra hge
      have hnot_Dhi : ¬ (Dhi < cf.sum + minSum Lc kcp + 1 ∧ Dhi < bf.sum + kp * m + m - 1) := by
        intro ⟨h1, h2⟩
        have hq_m : (kq + 1) * m + 2 ≤ q := by dsimp only [Dhi] at h2; clear * - h2 h1m htot_m hpqs; omega
        have hq_c : maxSum Lc (kcq - 1) + v ≤ q := by
          rw [show Lc.length - kcp = kcq - 1 by clear * - hkcp_le; dsimp only [kcq]; omega] at hcmpl_mx
          dsimp only [Dhi] at h1; clear * - h1 hcmpl_mx hc_sum hpqs; omega
        have h2c : 2 * (kcq - 1) ≤ maxSum Lc (kcq - 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcp_le; dsimp only [kcq]; omega)
        by_cases hm4 : 4 ≤ m
        · have h4q : 4 * (kq + 1) ≤ (kq + 1) * m := by nlinarith only [hm4]
          clear * - h4q h2c hq_m hq_c hkq_kcq hv3 hq4; dsimp only [kcq] at *; omega
        · have hm_eq3 : m = 3 := by clear * - hm3 hm4; omega
          have hkq0 : kq = 0 := by rw [hm_eq3] at hq_m; clear * - hq_m hq_c h2c hkq_kcq hv3 hq4; dsimp only [kcq] at *; omega
          have hkcq2 : kcq = 2 := by rw [hm_eq3] at hq_m; rw [hkq0] at hq_m hkq_kcq; clear * - hq_m hq_c h2c hkq_kcq hv3 hq4; dsimp only [kcq] at *; omega
          have hmx_ge3 : 3 ≤ maxSum Lc 1 := by
            have h3_in_Lc : ∃ u ∈ Lc, 3 ≤ u := by
              rcases hcases with ⟨_, rfl, _, hMm⟩ | ⟨_, rfl, _, hMm_lt, _⟩ | ⟨_, _, _, hMm_lt, hMm⟩
              · exact ⟨Lc[0]'(by clear * - hLc_len1; omega), List.getElem_mem _, by have := (hLc_b (Lc[0]'(by clear * - hLc_len1; omega)) (List.getElem_mem _)).1; clear * - this hMm hm3; omega⟩
              · by_contra hall; push Not at hall
                have hfilt : (c.filter (3 ≤ ·)).card ≤ 1 := by
                  rw [hc_eq, Multiset.filter_cons, if_pos hv3, Multiset.card_add, Multiset.card_singleton]
                  have h0 : ((({M} : Multiset ℕ) + (Lc : Multiset ℕ)).filter (3 ≤ ·)) = 0 :=
                    Multiset.filter_eq_nil.mpr (fun z hz => by
                      rcases Multiset.mem_add.mp hz with h | h
                      · simp at h; clear * - h hMm_lt hm_eq3; omega
                      · have := hall z (Multiset.mem_coe.mp h); clear * - this; omega)
                  rw [h0]; simp
                clear * - hfilt hc_r3; omega
              · have h2m : 2 * M ≤ m := by
                  rcases hMm with ⟨qm, hqm⟩
                  have hqm2 : 2 ≤ qm := by nlinarith only [hqm, hMm_lt, hM2]
                  nlinarith only [hqm, hqm2]
                clear * - h2m hM2 hm_eq3; omega
            rcases h3_in_Lc with ⟨u, hu, hu3⟩
            have hle_mx := submultiset_sum_le_maxSum (M := (Lc : Multiset ℕ)) (S := {u}) (k := 1)
              (Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hu)) (by simp)
            rw [h2_sorted_sort_eq hsL] at hle_mx; simp at hle_mx; clear * - hle_mx hu3; omega
          rw [show kcq - 1 = 1 by clear * - hkcq2; omega] at hq_c
          rw [hm_eq3, hkq0] at hq_m; clear * - hq_m hq_c hmx_ge3 hkq0 hkcq2 hkq_kcq hv3; omega
      have hnot_Dlo : ¬ (bf.sum + kp * m + m - 1 < Dlo) := by
        intro hlt_p
        have hlt_p' : bf.sum + kp * m + m - 1 < p := by dsimp only [Dlo] at hlt_p; clear * - hlt_p hge hcf_sum_b hbf_sum_le hm3; omega
        have h2c : 2 * (kcp - 1) ≤ maxSum Lc (kcp - 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcp_le; omega)
        have h3k : 3 * (kp + 1) ≤ (kp + 1) * m := by nlinarith only [hm3]
        have hkcp_sum : kp + kcp = p - 3 := by clear * - hkp_lt; dsimp only [kcp, khi] at *; omega
        by_cases hru : cf.sum + maxSum Lc (kcp - 1) + v - 1 < bf.sum + (kp + 1) * m + 1
        · rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;>
            (simp only [Multiset.sum_singleton, Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons] at hlt_p' hru;
             clear * - h2c h3k hlt_p' hru h1m hkcp1 hkcp_sum hM2 hMy hm3 hv3 hq4 hqp; omega)
        · have hp_le_u : p ≤ cf.sum + maxSum Lc (kcp - 1) + v - 1 := by
            clear * - h3k h2c hru hcf_sum_b hv3 hkcp1 hkcp_sum hq4 hqp; omega
          have h1 : p + s < bf.sum + (kp + 1) * m + 1 := by
            rw [show p - 3 - (kp + 1) = kcp - 1 by clear * - hkcp1; dsimp only [kcp]; omega] at hfail_u
            dsimp only [Dlo, Dhi] at hfail_u hDlo_le_Dhi; clear * - hfail_u hru hp_le_u hDlo_le_Dhi hv3; omega
          clear * - h1 hlt_p' h1m hs1; omega
      dsimp only [Dlo, Dhi] at hfail_l hDlo_le_Dhi; clear * - hge hnot_Dhi hnot_Dlo hfail_l hDlo_le_Dhi; omega
    exact ⟨hbf_sum_le, hcf_sum_b, hDlo_le_Dhi, kp, hkp_lo, hkp_hi, hPk, Or.inr ⟨hkp_lt, hfail_u, hraw_l⟩⟩

/-- Piece A2-4 + A2-2 unified: `|c| ≥ 4`, `c` non-constant, `¬(M ∣ all)`, `¬ FIN8`, `¬ FIN12`, `¬(m = 3 ∧ v = 3)`. -/
private lemma h2_a2_card4_cf2_only {d p q s m r : ℕ} {c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r * m = d)
    (hc2 : ∀ y ∈ c, 2 ≤ y) (hcs : c.sum = d) (hc4 : 4 ≤ c.card)
    (hc_r3 : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hc_nc : ∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂)
    (hcard : r + c.card = p + q - 2)
    (hnot_mdiv : ∀ M, 2 ≤ M → M ∣ m → ¬ ∀ z ∈ c, M ∣ z)
    (hnot_fin8 : ¬ (m = 4 ∧ c = 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * r - 3) 2))
    (hnot_m3_v3 : ¬ (m = 3 ∧ ∀ z ∈ c, z ≤ 3))
    (hcf2_cond : ∃ u ∈ c, (∀ z ∈ c, u ≤ z) ∧ u < m ∧ u ∣ m) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = Multiset.replicate r m ∧
      fullCycleType Z = c ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hm_s : m - 2 ≤ s := h2_a2_m_sub_two_le_s hs1 hpqs hm3 hr3 hrm hc2 hcs hc_r3 hcard
  have hrm2 : (r - 2) * m + 2 * m = d := by
    have : (r - 2) + 2 = r := by omega
    calc (r - 2) * m + 2 * m = ((r - 2) + 2) * m := by ring
      _ = r * m := by rw [this]
      _ = d := hrm
  -- Sort c ascending as rest ++ [v], and rest as Lc2 ++ [vp].
  set Lall := c.sort (· ≤ ·)
  have hsAll : Lall.Pairwise (· ≤ ·) := Multiset.pairwise_sort c (· ≤ ·)
  have hAll_eq : (Lall : Multiset ℕ) = c := Multiset.sort_eq c (· ≤ ·)
  have hAll_len : Lall.length = c.card := by
    have := congrArg Multiset.card hAll_eq; simpa using this
  have hAll_ne : Lall ≠ [] := List.ne_nil_of_length_pos (by omega)
  set c_min := Lall[0]'(by omega)
  set v := Lall[Lall.length - 1]'(by omega)
  set rest := Lall.dropLast
  have hAll_split : Lall = rest ++ [v] := by
    have h1 := List.dropLast_append_getLast hAll_ne
    have h2 : Lall.getLast hAll_ne = v := List.getLast_eq_getElem hAll_ne
    rw [h2] at h1; exact h1.symm
  have hsRest : rest.Pairwise (· ≤ ·) := by
    have h := hsAll; rw [hAll_split, List.pairwise_append] at h; exact h.1
  have hRest_len : rest.length = c.card - 1 := by
    have := congrArg List.length hAll_split; simp at this; omega
  have hRest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_v_rest : c = v ::ₘ (rest : Multiset ℕ) := by
    rw [← hAll_eq, hAll_split, ← Multiset.coe_add, add_comm]; simp
  have hAll_b : ∀ z ∈ Lall, c_min ≤ z ∧ z ≤ v := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    exact ⟨list_getElem_mono_of_pairwise hsAll (Nat.zero_le i) hi,
      list_getElem_mono_of_pairwise hsAll (by omega : i ≤ Lall.length - 1) (by omega)⟩
  have hc_b : ∀ z ∈ c, c_min ≤ z ∧ z ≤ v := fun z hz => hAll_b z (Multiset.mem_coe.mp (hAll_eq ▸ hz))
  have hcmin_2 : 2 ≤ c_min := hc2 c_min (hAll_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
  have hcmin_lt_v : c_min < v := by
    rcases hc_nc with ⟨y₁, hy₁, y₂, hy₂, hlt⟩
    have h1 := hc_b y₁ hy₁; have h2 := hc_b y₂ hy₂; omega
  have hv3 : 3 ≤ v := by omega
  set vp := rest[rest.length - 1]'(by omega)
  set Lc2 := rest.dropLast
  have hRest_split : rest = Lc2 ++ [vp] := by
    have h1 := List.dropLast_append_getLast hRest_ne
    have h2 : rest.getLast hRest_ne = vp := List.getLast_eq_getElem hRest_ne
    rw [h2] at h1; exact h1.symm
  have hsL2 : Lc2.Pairwise (· ≤ ·) := by
    have h := hsRest; rw [hRest_split, List.pairwise_append] at h; exact h.1
  have hL2_len : Lc2.length = c.card - 2 := by
    have := congrArg List.length hRest_split; simp at this; omega
  have hRest_vp : (rest : Multiset ℕ) = vp ::ₘ (Lc2 : Multiset ℕ) := by
    rw [hRest_split, ← Multiset.coe_add, add_comm]; simp
  have hRest_b : ∀ z ∈ rest, c_min ≤ z ∧ z ≤ vp := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    have h1 := (hAll_b _ (by rw [hAll_split]; exact List.mem_append_left _ (List.getElem_mem hi))).1
    have h2 := list_getElem_mono_of_pairwise hsRest (by omega : i ≤ rest.length - 1) (by omega)
    exact ⟨h1, h2⟩
  have hvp_v : vp ≤ v := (hc_b vp (by rw [hc_v_rest]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.getElem_mem _)))).2
  have hvp3 : 3 ≤ vp := by
    by_contra hlt
    have hfilt : (c.filter (3 ≤ ·)).card ≤ 1 := by
      have h0 : ((rest : Multiset ℕ).filter (3 ≤ ·)) = 0 :=
        Multiset.filter_eq_nil.mpr (fun z hz => by have := (hRest_b z (Multiset.mem_coe.mp hz)).2; omega)
      rw [hc_v_rest, Multiset.filter_cons, if_pos hv3, h0]; simp
    omega
  have hRest_hd : rest[0]'(by omega) = c_min := by
    have h1 : Lall[0]'(by omega) = (rest ++ [v])[0]'(by rw [← hAll_split]; omega) := by simp only [hAll_split]
    rw [List.getElem_append_left (by omega)] at h1; exact h1.symm
  -- Build the unified {M, y, bf, cf, rb, Lc} decomposition.
  set M := min m c_min
  have hM2 : 2 ≤ M := by omega
  have hM_le_m : M ≤ m := min_le_left m c_min
  have hM_le_c : ∀ z ∈ c, M ≤ z := fun z hz => le_trans (min_le_right m c_min) (hc_b z hz).1
  have hdecomp := h2_a2_card4_decomp (M := M) hm3 hr3 hrm hcs hc4 hnot_mdiv
    hsRest hRest_len hRest_ne hc_v_rest hcmin_2 hcmin_lt_v hRest_b hRest_hd rfl hM2 hM_le_c
  rcases hdecomp with ⟨y, rb, bf, cf, Lc, hMy, hndvd, hM_in, hy_in, hbf_M, hcf_M, hbf_cf_card,
    hcases_full, hsL, hLc_b, hcf_Lc_eq, hb_tot⟩
  have hcases : (bf = {m} ∧ cf = {y} ∧ rb = r - 2 ∧ M = m) ∨
      (bf = {m} ∧ cf = {M} ∧ rb = r - 2 ∧ M < m ∧ y = m) ∨
      (bf = 0 ∧ cf = {M, y} ∧ rb = r - 1 ∧ M < m ∧ M ∣ m) := by
    rcases hcases_full with ⟨h1, h2, h3, h4, _, _⟩ | ⟨h1, h2, h3, h4, h5, _, _⟩ | ⟨h1, h2, h3, h4, h5, _⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩)
  have hc_eq : c = v ::ₘ (cf + (Lc : Multiset ℕ)) := by rw [hc_v_rest, hcf_Lc_eq]
  have hb_sum : bf.sum + rb * m + m = d := by
    have := congrArg Multiset.sum hb_tot
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
  have hc_sum : cf.sum + Lc.sum + v = d := by
    have := congrArg Multiset.sum hc_eq
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe] at this; omega
  have hcard_L : rb + Lc.length = p + q - 6 := by
    have h1 := congrArg Multiset.card hb_tot
    have h2 := congrArg Multiset.card hc_eq
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.coe_card] at h1 h2
    clear * - h1 h2 hcard hbf_cf_card hr3 hq4 hqp; omega
  have hLc_len1 : 1 ≤ Lc.length := by
    have h2 := congrArg Multiset.card hc_eq
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card] at h2
    rcases hcases with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _, _⟩ | ⟨_, rfl, _, _, _⟩ <;> simp at h2 <;> omega
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hLc_b z hz).1
  have hLc_le_v : ∀ z ∈ Lc, z ≤ v := fun z hz => le_trans (hLc_b z hz).2 hvp_v
  -- Unified overlap + FIXED_EQ solver at (f1, f2, k').
  have hsolve_at : ∀ f1 f2 k', 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      (f1 = p ∧ f2 = q ∨ f1 = q ∧ f2 = p) →
      k' ≤ rb → k' ≤ f2 - 3 → f2 - 3 - k' ≤ Lc.length →
      max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + k' * m + 1) (cf.sum + minSum Lc (f2 - 3 - k') + 1)) ≤
        min (f2 + s) (min (bf.sum + k' * m + m - 1) (cf.sum + maxSum Lc (f2 - 3 - k') + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z := fun f1 f2 k' hf1 hf2 hfsum hord hk1 hk2 hkc hov => by
    have hfix : (∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = Multiset.replicate r m ∧
        fullCycleType Z = c ∧ X * Y * Z = 1 ∧ Transitive X Y Z) := by
      have hwv7 : 7 ≤ m + v := by
        by_contra hlt
        exact hnot_m3_v3 ⟨by clear * - hlt hm3 hv3; omega, fun z hz => by have := (hc_b z hz).2; clear * - this hlt hm3 hv3; omega⟩
      have hcard_f : rb + Lc.length = f1 + f2 - 6 := by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard_L hq4 hqp <;> omega
      rcases h2_const_overlap_my (d := d) (f1 := f1) (f2 := f2) (s := s) (M := M) (y := y)
          (a := m) (w := m) (v := v) (rb := rb) (k := k') (kc := f2 - 3 - k') (L := Lc) (bf := bf) (cf := cf)
          hf1 hf2 hs1 hfsum hsL hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_cf_card hM_le_m le_rfl
          (fun z hz => (hLc_b z hz).1) hLc_le_v hm3 hv3 hwv7 hb_sum hc_sum hcard_f hk1 hkc (by clear * - hk2; omega) hov with
        hsol | heq
      · exact h2_real_cast rfl rfl hb_tot hc_eq.symm hsol
      · have hsol := h2_a2_card4_eq_solve (d := d) (f1 := f1) (f2 := f2) (s := s) (m := m) (r := r)
          (M := M) (y := y) (v := v) (rb := rb) (k := k') (kc := f2 - 3 - k') (Lc := Lc) (bf := bf) (cf := cf)
          hf1 hf2 hs1 hfsum hm3 hr3 hv3 hm_s hsL hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_cf_card hcases
          (fun z hz => ⟨(hLc_b z hz).1, hLc_le_v z hz⟩) hb_tot hrm hb_sum hc_sum (hc_eq ▸ hc_r3) (hc_eq ▸ hc4)
          hwv7 hcard_f hk1 hkc (by clear * - hk2; omega) heq
        exact h2_real_cast rfl rfl rfl hc_eq.symm hsol
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfix
    · exact h2_real_cast rfl (Multiset.cons_swap f1 f2 _) rfl rfl hfix
  have ⟨hbf_sum_le, hcf_sum_b, hDlo_le_Dhi, kp, hkp_lo, hkp_hi, hPk, hstep⟩ :=
    h2_a2_card4_find_cg hq4 hqp hs1 hpqs hm3 hr3 hrm hc4 hv3 hvp_v hc_r3 hM2 hMy
      hcases_full hcases hsL hLc_b hc_eq hb_sum hc_sum hcard_L hLc_len1 hLc_ge2
  rcases hstep with hov | ⟨hkp_lt, hfail_u, hraw_l⟩
  · exact hsolve_at q p kp hq4 (by clear * - hq4 hqp; omega) (by clear * - hpqs; omega) (Or.inr ⟨rfl, rfl⟩)
      (le_trans hkp_hi (min_le_left _ _)) (le_trans hkp_hi (min_le_right _ _))
      (by clear * - hkp_lo; omega) hov
  · set kcp := p - 3 - kp
    set kq := rb - (kp + 1)
    set kcq := Lc.length - kcp + 1
    have hkcp1 : 1 ≤ kcp := by clear * - hkp_lt; dsimp only [kcp]; omega
    have hkcp_le : kcp ≤ Lc.length := by clear * - hkp_lo; dsimp only [kcp]; omega
    have hkq_kcq : kq + kcq = q - 3 := by clear * - hcard_L hkp_lt hkcp_le hq4 hqp; dsimp only [kq, kcq, kcp]; omega
    have h1m : (kp + 1) * m = kp * m + m := by ring
    have htot_m : (bf.sum + (kp + 1) * m) + (kq + 1) * m = d := by
      have h1 : (kp + 1) + (kq + 1) = rb + 1 := by clear * - hkp_lt; dsimp only [kq]; omega
      have h2 : (kp + 1) * m + (kq + 1) * m = rb * m + m := by rw [← Nat.add_mul, h1, Nat.add_mul, one_mul]
      clear * - h2 hb_sum; omega
    have hcmpl_mx := minSum_add_maxSum_compl Lc (k := kcp) hkcp_le
    -- Branch on whether raw hfu holds or Dhi clipped hfail_u!
    by_cases hraw_u : cf.sum + maxSum Lc (kcp - 1) + v - 1 < bf.sum + (kp + 1) * m + 1
    · -- Unclipped crossing gap: deduce v - 2 ≤ z for all z ∈ Lc and dispatch cf1 / cf2!
      have hLc_ge : ∀ z ∈ Lc, v - 2 ≤ z := fun z hz => by
        have hgc := h2_minSum_le_maxSum_pred_add_head hsL hkcp1 hkcp_le
        rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
        have h1 := list_getElem_mono_of_pairwise hsL (Nat.zero_le i) hi
        omega
      rcases hcases_full with ⟨hbf, hcf, hrb, hMm, hy_vp, hnot_c⟩ | ⟨hbf, hcf, hrb, hMm_lt, hym, hM_vp, hM_v⟩ | ⟨hbf, hcf, hrb, hMm_lt, hMm, hy_vp⟩
      · exfalso
        rcases hcf2_cond with ⟨u, hu_mem, hu_min, hu_lt, _⟩
        have huc : u = c_min := le_antisymm (hu_min c_min (hAll_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem _))) (hc_b u hu_mem).1
        have : M = c_min := min_eq_right (by omega)
        omega
      · exfalso
        rcases hcf2_cond with ⟨u, hu_mem, hu_min, hu_lt, hu_dvd⟩
        have huc : u = c_min := le_antisymm (hu_min c_min (hAll_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem _))) (hc_b u hu_mem).1
        have hM_eq : M = u := by rw [huc]; exact min_eq_right (by omega)
        exact hndvd (by rw [hM_eq, hym]; exact hu_dvd)
      · subst hbf hcf hrb
        have hm4 : 4 ≤ m := by
          rcases hMm with ⟨qm, hqm⟩
          have hqm2 : 2 ≤ qm := by
            rcases qm with _ | _ | qm' <;> clear * - hqm hMm_lt hM2 <;> omega
          exact le_trans (by clear * - hM2; omega : 4 ≤ M * 2) (hqm ▸ Nat.mul_le_mul_left M hqm2)
        have hnot_fin8_Lc : ¬ (m = 4 ∧ v = 3 ∧ ∀ z ∈ Lc, z = 2) := by
          intro ⟨hm4', hv3', hall2⟩
          apply hnot_fin8; refine ⟨hm4', ?_⟩
          have hM2' : M = 2 := by
            rcases hMm with ⟨qm, hqm⟩; rw [hm4'] at hqm
            rcases qm with _ | _ | qm'
            · simp at hqm
            · simp only [zero_add, mul_one] at hqm; clear * - hqm hMm_lt hm4'; omega
            · have h2M : M * 2 ≤ 4 := hqm ▸ Nat.mul_le_mul_left M (by omega : 2 ≤ qm' + 2)
              clear * - h2M hM2; omega
          have hy3' : y = 3 := by clear * - hM2' hMy hy_vp hvp_v hv3'; omega
          have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 :=
            Multiset.eq_replicate.mpr ⟨by simp, fun z hz => hall2 z (Multiset.mem_coe.mp hz)⟩
          have hlen_eq : Lc.length + 1 = 2 * r - 3 := by
            have h := congrArg Multiset.sum hLc_rep
            simp only [Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul] at h
            simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hc_sum
            rw [hm4'] at hrm; clear * - h hc_sum hrm hM2' hy3' hv3'; omega
          rw [hc_eq, hv3', hM2', hy3', hLc_rep, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
          rw [← hlen_eq, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; ac_rfl
        have hsol := h2_a2_card4_cg_cf2 (d := d) (p := p) (q := q) (s := s) (m := m) (r := r)
          (M := M) (y := y) (vp := vp) (v := v) (kp := kp) (Lc := Lc) (Lc2 := Lc2)
          hq4 hqp hs1 hpqs hm4 hr3 hvp3 hvp_v hm_s hM2 hMm_lt hMm hMy hndvd hy_vp
          hsL hsL2 hLc_len1 hLc_b
          (fun z hz => ⟨le_trans (min_le_right m c_min) (hRest_b z (by rw [hRest_split]; exact List.mem_append_left _ hz)).1,
            (hRest_b z (by rw [hRest_split]; exact List.mem_append_left _ hz)).2⟩)
          (by rw [← hRest_vp, ← hcf_Lc_eq, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add])
          hrm (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hc_sum; omega)
          hcard_L hnot_fin8_Lc
          hkp_lo hkp_lt
          (by simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hraw_u; exact hraw_u)
          (by simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hraw_l; exact hraw_l)
          hLc_ge
          (fun kq' h1 h2 h3 hov => by
            have h := hsolve_at p q kq' (by clear * - hq4 hqp; omega) hq4 hpqs (Or.inl ⟨rfl, rfl⟩) h1 h2 h3 (by
              simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
              rw [show max q (max 1 (M + y + 1)) = max q (M + y + 1) by clear * - hM2 hMy; omega]; exact hov)
            exact h2_real_cast rfl rfl rfl (by rw [hc_eq, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]) h)
        exact h2_real_cast rfl rfl rfl (by rw [hc_eq, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]) hsol
    · exact h2_a2_card4_dhi_clip hq4 hqp hs1 hpqs hm3 hr3 hrm hm_s hrm2 hcs hc4 hc_v_rest hcmin_2 hv3
        hRest_split hL2_len hRest_vp hRest_b hvp_v hcard hnot_fin8 hM2 hMy
        hcases_full hcases hsL hLc_b hc_eq hc_sum hcard_L hLc_len1 hLc_ge2
        hbf_sum_le hcf_sum_b rfl rfl hDlo_le_Dhi hkp_lt hPk hfail_u
        rfl rfl rfl hkcp1 hkcp_le hkq_kcq h1m htot_m hcmpl_mx hraw_l hraw_u hsolve_at

private lemma h2_r1_h3_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro d _hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb_r3 hc_r3 _hne ⟨m, hm_all⟩ hc4 hc_nc hnot_mdiv hnot_m3 hcf2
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
  have hm_mem : m ∈ b := by rw [hb_rep]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  apply h2_real_cast rfl ha_eq.symm hb_rep.symm rfl
  by_cases hfin8 : m = 4 ∧ c = 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * b.card - 3) 2
  · rcases hfin8 with ⟨rfl, rfl⟩
    have hcard_c : (3 ::ₘ 3 ::ₘ Multiset.replicate (2 * b.card - 3) 2).card = 2 * b.card - 1 := by simp; omega
    have hrc := hasR2Corners_to_realizable (h2_a2_fin8_corners (b.card - 2) p q (by omega) (by omega) (by omega))
    exact h2_real_cast (by clear * - hb3 hrm; omega)
      (by rw [show 8 + 4 * (b.card - 2) - p - q = s by clear * - hb3 hrm hpqs; omega])
      (by rw [show 2 + (b.card - 2) = b.card by clear * - hb3; omega])
      (by rw [show 1 + 2 * (b.card - 2) = 2 * b.card - 3 by clear * - hb3; omega]) hrc
  · exact h2_a2_card4_cf2_only hq4 hqp hs1 hpqs hm3 hb3 hrm hc2 hc.2.1 hc4 hc_r3 hc_nc (by omega)
      (fun M hM hMm => hnot_mdiv M hM (fun x hx => (hm_all x hx) ▸ hMm))
      hfin8
      (fun ⟨hm3', hall3⟩ => hnot_m3 ⟨hm3' ▸ hm_mem, hall3⟩)
      (by rcases hcf2 with ⟨u, hu, hmin, hxb⟩; exact ⟨u, hu, hmin, (hxb m hm_mem).1, (hxb m hm_mem).2⟩)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3.h2_r1_h3_main
