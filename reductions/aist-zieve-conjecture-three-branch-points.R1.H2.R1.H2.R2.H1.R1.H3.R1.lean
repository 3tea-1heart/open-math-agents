import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1 of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3
-- Credit: @pokemonlover1234
--
-- Discharges three infinite special families of the genus-1 fixed-point-free branch H3
-- (h = 1, 9 <= d, r(a) = 2, 2 notin a, 1 notin b, 1 notin c) in-place and splits the
-- remaining general triples losslessly into two terminal leaves by q = 3 vs q >= 4:
-- 1. ALL_2 (b or c consists entirely of 2-cycles): solved unconditionally by h3_all_twos
-- via the 5 s = 0 seeds (s0_family_{6,44,53,433,3333}), opWA lifts, and block_M2m/Mo1o2.
-- 2. EQ_BC (b = c with at least two cycles of length >= 3): solved unconditionally by
-- h3_eq_bc via eq_bc_fin6_lifted and block_Mm peeling.
-- 3. BOTH_C2K (both b and c have a single cycle >= 3 plus 2-cycles): solved for all parities
-- by arc_solve_both_c2k (odd) and arc_pq/ppq opA/opWA/vsplit_2 lifting from Fin 5/6/7/8
-- bases (even).
-- 4. Remaining general triples (1 <= r3(b), 1 <= r3(c), b != c, max(r3(b), r3(c)) >= 2)
-- are split into H1 (3 in a, i.e. q = 3) and H2 (3 notin a, i.e. q >= 4).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1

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

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

private def HasR2PQ (d p q c0 k w0 : ℕ) (br : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (p0 q0 r0 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = w0 ::ₘ br ∧
    fullCycleType z = c0 ::ₘ Multiset.replicate k 2 ∧
    oL x p0 = p ∧ oL x q0 = q ∧ ¬ x.SameCycle p0 q0 ∧
    y p0 = q0 ∧ oL y p0 = w0 ∧
    y.SameCycle p0 r0 ∧ r0 ≠ p0 ∧ r0 ≠ q0 ∧ oL z r0 = c0

private def HasR2PPQ (d p q c0 k w0 : ℕ) (br : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (p0 p1 q0 r0 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = w0 ::ₘ br ∧
    fullCycleType z = c0 ::ₘ Multiset.replicate k 2 ∧
    oL x p0 = p ∧ x.SameCycle p0 p1 ∧ oL x q0 = q ∧ ¬ x.SameCycle p0 q0 ∧
    y p0 = p1 ∧ y p1 = q0 ∧ p0 ≠ p1 ∧ oL y p0 = w0 ∧
    y.SameCycle p0 r0 ∧ r0 ≠ p0 ∧ r0 ≠ p1 ∧ r0 ≠ q0 ∧ oL z r0 = c0

private lemma hasR2PQ_to_realizable {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (h : HasR2PQ d p q c0 k w0 br) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
      fullCycleType y = w0 ::ₘ br ∧
      fullCycleType z = c0 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma hasR2PPQ_to_pq {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (h : HasR2PPQ d p q c0 k w0 br) : HasR2PQ d p q c0 k w0 br := by
  rcases h with ⟨x, y, z, p0, p1, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hsc01, hxq0, hns, hyp0, hyp1, _, hy0, hyr, _, hr1, hrq, hzr⟩
  have hxp1 : oL x p1 = p := by rw [← hxp0]; exact (oL_of_sameCycle hsc01).symm
  have hns1 : ¬ x.SameCycle p1 q0 := fun h => hns (hsc01.trans h)
  have hsc_y01 : y.SameCycle p0 p1 := ⟨1, by simp [hyp0]⟩
  have hy1 : oL y p1 = w0 := by rw [← hy0]; exact (oL_of_sameCycle hsc_y01).symm
  exact ⟨x, y, z, p1, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp1, hxq0, hns1, hyp1, hy1, hsc_y01.symm.trans hyr, hr1, hrq, hzr⟩

private lemma hasR2PQ_cast {d d' p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hd : d = d') (h : HasR2PQ d p q c0 k w0 br) : HasR2PQ d' p q c0 k w0 br := by
  subst hd; exact h

private lemma hasR2PPQ_cast {d d' p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hd : d = d') (h : HasR2PPQ d p q c0 k w0 br) : HasR2PPQ d' p q c0 k w0 br := by
  subst hd; exact h

/-- Single `lift_opA` at `r0` on `HasR2PQ`: increases `d, c0, w0` by `+1`. -/
private lemma arc_pq_opA {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PQ d p q c0 k w0 br) :
    HasR2PQ (d + 1) p q (c0 + 1) k (w0 + 1) br := by
  rcases h with ⟨x, y, z, p0, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hxq0, hns, hyp0, hy0, hyr, hrp, hrq, hzr⟩
  have hA := lift_opA hxyz htr r0
  set t := swap r0.succ (0 : Fin (d + 1))
  set x' := t * ext0 x * t
  set y' := t * ext0 y
  set z' := ext0 z * t
  rcases hA with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
  have hfx1 : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate (d + 1 - p - q) 1 := by
    rw [hfx', hfx]
    have hs : d + 1 - p - q = (d - p - q) + 1 := by omega
    rw [hs, Multiset.replicate_add]
    simp only [Multiset.replicate_one, Multiset.cons_add]
  have hy_r0 : oL y r0 = w0 := by rw [← hy0]; exact (oL_of_sameCycle hyr).symm
  have hfy1 : fullCycleType y' = (w0 + 1) ::ₘ br := by
    rw [hy_r0, hfy] at hfy'
    exact add_right_cancel (b := {w0}) (by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel)
  have hfz1 : fullCycleType z' = (c0 + 1) ::ₘ Multiset.replicate k 2 := by
    rw [hzr, hfz] at hfz'
    exact add_right_cancel (b := {c0}) (by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  have ht_p0 : t p0.succ = p0.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hrp.symm) (Fin.succ_ne_zero _)
  have ht_q0 : t q0.succ = q0.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hrq.symm) (Fin.succ_ne_zero _)
  have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
  have hxp' : oL x' p0.succ = p := by
    rw [hconj, ← ht_p0, arc_oL_conj, ext0_oL_succ, hxp0]
  have hxq' : oL x' q0.succ = q := by
    rw [hconj, ← ht_q0, arc_oL_conj, ext0_oL_succ, hxq0]
  have hns' : ¬ x'.SameCycle p0.succ q0.succ := by
    rw [hconj, ← ht_p0, ← ht_q0, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hns
  have hyp' : y' p0.succ = q0.succ := by
    simp only [y', Perm.mul_apply, ext0_succ, hyp0, ht_q0]
  have hy_p0_sc : y.SameCycle r0 p0 := hyr.symm
  have hy0' : oL y' p0.succ = w0 + 1 := by
    rw [(hy_sc p0 hy_p0_sc).1, hy0]
  have hyr' : y'.SameCycle p0.succ r0.succ := (hy_sc p0 hy_p0_sc).2.symm
  have hzr' : oL z' r0.succ = c0 + 1 := by
    rw [(hz_sc r0 (Perm.SameCycle.refl z r0)).1, hzr]
  exact ⟨x', y', z', p0.succ, q0.succ, r0.succ, hxyz', htr', hfx1, hfy1, hfz1,
    hxp', hxq', hns', hyp', hy0', hyr',
    Fin.succ_injective _ |>.ne hrp, Fin.succ_injective _ |>.ne hrq, hzr'⟩

/-- Single `lift_opA` at `r0` on `HasR2PPQ`: increases `d, c0, w0` by `+1`. -/
private lemma arc_ppq_opA {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PPQ d p q c0 k w0 br) :
    HasR2PPQ (d + 1) p q (c0 + 1) k (w0 + 1) br := by
  rcases h with ⟨x, y, z, p0, p1, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hsc01, hxq0, hns, hyp0, hyp1, hne01, hy0, hyr, hrp0, hrp1, hrq, hzr⟩
  have hA := lift_opA hxyz htr r0
  set t := swap r0.succ (0 : Fin (d + 1))
  set x' := t * ext0 x * t
  set y' := t * ext0 y
  set z' := ext0 z * t
  rcases hA with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
  have hfx1 : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate (d + 1 - p - q) 1 := by
    rw [hfx', hfx]
    have hs : d + 1 - p - q = (d - p - q) + 1 := by omega
    rw [hs, Multiset.replicate_add]
    simp only [Multiset.replicate_one, Multiset.cons_add]
  have hy_r0 : oL y r0 = w0 := by rw [← hy0]; exact (oL_of_sameCycle hyr).symm
  have hfy1 : fullCycleType y' = (w0 + 1) ::ₘ br := by
    rw [hy_r0, hfy] at hfy'
    exact add_right_cancel (b := {w0}) (by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel)
  have hfz1 : fullCycleType z' = (c0 + 1) ::ₘ Multiset.replicate k 2 := by
    rw [hzr, hfz] at hfz'
    exact add_right_cancel (b := {c0}) (by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  have ht_p0 : t p0.succ = p0.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hrp0.symm) (Fin.succ_ne_zero _)
  have ht_p1 : t p1.succ = p1.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hrp1.symm) (Fin.succ_ne_zero _)
  have ht_q0 : t q0.succ = q0.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hrq.symm) (Fin.succ_ne_zero _)
  have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
  have hxp' : oL x' p0.succ = p := by
    rw [hconj, ← ht_p0, arc_oL_conj, ext0_oL_succ, hxp0]
  have hxq' : oL x' q0.succ = q := by
    rw [hconj, ← ht_q0, arc_oL_conj, ext0_oL_succ, hxq0]
  have hsc01' : x'.SameCycle p0.succ p1.succ := by
    rw [hconj, ← ht_p0, ← ht_p1, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hsc01
  have hns' : ¬ x'.SameCycle p0.succ q0.succ := by
    rw [hconj, ← ht_p0, ← ht_q0, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hns
  have hyp0' : y' p0.succ = p1.succ := by
    simp only [y', Perm.mul_apply, ext0_succ, hyp0, ht_p1]
  have hyp1' : y' p1.succ = q0.succ := by
    simp only [y', Perm.mul_apply, ext0_succ, hyp1, ht_q0]
  have hy0' : oL y' p0.succ = w0 + 1 := by
    rw [(hy_sc p0 hyr.symm).1, hy0]
  have hyr' : y'.SameCycle p0.succ r0.succ := (hy_sc p0 hyr.symm).2.symm
  have hzr' : oL z' r0.succ = c0 + 1 := by
    rw [(hz_sc r0 (Perm.SameCycle.refl z r0)).1, hzr]
  exact ⟨x', y', z', p0.succ, p1.succ, q0.succ, r0.succ, hxyz', htr', hfx1, hfy1, hfz1,
    hxp', hsc01', hxq', hns', hyp0', hyp1', Fin.succ_injective _ |>.ne hne01,
    hy0', hyr', Fin.succ_injective _ |>.ne hrp0, Fin.succ_injective _ |>.ne hrp1,
    Fin.succ_injective _ |>.ne hrq, hzr'⟩

/-- Iterate `lift_opA` `t` times on `HasR2PQ`: `(d, c0, w0) += (t, t, t)`. -/
private lemma arc_pq_opA_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PQ d p q c0 k w0 br →
    HasR2PQ (d + t) p q (c0 + t) k (w0 + t) br := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := ih hpq h
    have h2 := arc_pq_opA (by omega) h1
    simpa [Nat.add_assoc] using h2

/-- Iterate `lift_opA` `t` times on `HasR2PPQ`: `(d, c0, w0) += (t, t, t)`. -/
private lemma arc_ppq_opA_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PPQ d p q c0 k w0 br →
    HasR2PPQ (d + t) p q (c0 + t) k (w0 + t) br := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := ih hpq h
    have h2 := arc_ppq_opA (by omega) h1
    simpa [Nat.add_assoc] using h2

/-- `arc_pq_opWA_P`: `lift_opW` at `y⁻¹ p0` followed by `lift_opA` at `0`:
    `(d, p, k, w0) += (2, 1, 1, 2)` (and `s = d - p - q` increases by `+1`). -/
private lemma arc_pq_opWA_P {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PQ d p q c0 k w0 br) :
    HasR2PQ (d + 2) (p + 1) q c0 (k + 1) (w0 + 2) br := by
  rcases h with ⟨x, y, z, p0, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hxq0, hns, hyp0, hy0, hyr, hrp, hrq, hzr⟩
  set u := y⁻¹ p0
  have hyu : y u = p0 := by simp [u]
  have hW := lift_opW hxyz htr u
  set t1 := swap u.succ (0 : Fin (d + 1))
  set ty1 := swap (y u).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, _, hy1_sc, hz1_all⟩
  have hns_x1 : ¬ (ext0 x).SameCycle p0.succ 0 := ext0_not_sameCycle_zero x p0
  have hty1 : ty1 = swap p0.succ 0 := by simp [ty1, hyu]
  have hxp1 : oL x1 p0.succ = p + 1 := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
    rw [oL_mul_swap_left (ext0 x) hns_x1, ext0_oL_succ, ext0_oL_zero, hxp0]
  have hxq1 : oL x1 q0.succ = q := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
    have hns_pq : ¬ (ext0 x).SameCycle p0.succ q0.succ := fun h => hns ((ext0_sameCycle_succ x p0 q0).mp h)
    have hns_0q : ¬ (ext0 x).SameCycle 0 q0.succ := fun h => ext0_not_sameCycle_zero x q0 h.symm
    rw [oL_mul_swap_other (ext0 x) hns_pq hns_0q, ext0_oL_succ, hxq0]
  have hns1 : ¬ x1.SameCycle p0.succ q0.succ := by
    intro hsc
    have hmem : q0.succ ∈ orbSet x1 p0.succ := mem_orbSet.mpr hsc
    have hsub : orbSet x1 p0.succ = orbSet (ext0 x) p0.succ ∪ orbSet (ext0 x) 0 := by
      rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
      exact orbSet_mul_swap_left (ext0 x) hns_x1
    rw [hsub, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns ((ext0_sameCycle_succ x p0 q0).mp (mem_orbSet.mp h1))
    · exact ext0_not_sameCycle_zero x q0 (mem_orbSet.mp h2).symm
  have hne_up : u ≠ p0 := by
    intro heq
    have : p0 = q0 := by rw [← hyu, heq, hyp0]
    exact hns (this ▸ Perm.SameCycle.refl x p0)
  have hyp1 : y1 p0.succ = q0.succ := by
    have htp : t1 p0.succ = p0.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hne_up.symm) (Fin.succ_ne_zero _)
    simp only [y1, Perm.mul_apply, htp, ext0_succ, hyp0]
  have hy_u_sc : y.SameCycle u p0 := ⟨1, by simp [hyu]⟩
  have hy1_p0 : oL y1 p0.succ = w0 + 1 := by
    rw [(hy1_sc p0 hy_u_sc).1, hy0]
  have hy1_sc_0p : y1.SameCycle 0 p0.succ := hy1_sc0.symm.trans (hy1_sc p0 hy_u_sc).2
  have hy1_sc_0r : y1.SameCycle 0 r0.succ :=
    hy1_sc0.symm.trans (hy1_sc r0 (hy_u_sc.trans hyr)).2
  have hfx1_eq : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hyu, hxp0, hfx] at hfx1
    exact add_right_cancel (b := {p}) (by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel)
  have hy_u_oL : oL y u = w0 := by rw [← hy0]; exact oL_of_sameCycle hy_u_sc
  have hfy1_eq : fullCycleType y1 = (w0 + 1) ::ₘ br := by
    rw [hy_u_oL, hfy] at hfy1
    exact add_right_cancel (b := {w0}) (by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
  have hfz1_eq : fullCycleType z1 = 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  -- Step 2: lift_opA at 0 on (x1, y1, z1)
  have hA := lift_opA hxyz1 htr1 (0 : Fin (d + 1))
  set t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  set x2 := t2 * ext0 x1 * t2
  set y2 := t2 * ext0 y1
  set z2 := ext0 z1 * t2
  rcases hA with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, hy2_sc, hz2_nsc, _⟩
  have hfx2_eq : fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d + 2 - (p + 1) - q) 1 := by
    rw [hfx2, hfx1_eq]
    have hs : d + 2 - (p + 1) - q = (d - p - q) + 1 := by omega
    rw [hs, Multiset.replicate_add]
    simp only [Multiset.replicate_one, Multiset.cons_add]
  have hfy2_eq : fullCycleType y2 = (w0 + 2) ::ₘ br := by
    rw [hy1_0, hy_u_oL, hfy1_eq] at hfy2
    exact add_right_cancel (b := {w0 + 1}) (by
      rw [hfy2]; simp only [← Multiset.singleton_add]; abel)
  have hfz2_eq : fullCycleType z2 = c0 ::ₘ Multiset.replicate (k + 1) 2 := by
    rw [hz1_0, hfz1_eq] at hfz2
    have h12 : fullCycleType z2 = 2 ::ₘ c0 ::ₘ Multiset.replicate k 2 :=
      add_right_cancel (b := {1}) (by
        rw [hfz2]; simp only [← Multiset.singleton_add]; abel)
    rw [h12, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]
    abel
  have ht2_p0 : t2 p0.succ.succ = p0.succ.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0)) (Fin.succ_ne_zero _)
  have ht2_q0 : t2 q0.succ.succ = q0.succ.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero q0)) (Fin.succ_ne_zero _)
  have hconj2 : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
  have hxp2 : oL x2 p0.succ.succ = p + 1 := by
    rw [hconj2, ← ht2_p0, arc_oL_conj, ext0_oL_succ, hxp1]
  have hxq2 : oL x2 q0.succ.succ = q := by
    rw [hconj2, ← ht2_q0, arc_oL_conj, ext0_oL_succ, hxq1]
  have hns2 : ¬ x2.SameCycle p0.succ.succ q0.succ.succ := by
    rw [hconj2, ← ht2_p0, ← ht2_q0, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hns1
  have hyp2 : y2 p0.succ.succ = q0.succ.succ := by
    simp only [y2, Perm.mul_apply, ext0_succ, hyp1, ht2_q0]
  have hy2_p0 : oL y2 p0.succ.succ = w0 + 2 := by
    rw [(hy2_sc p0.succ hy1_sc_0p).1, hy1_p0]
  have hy2_pr : y2.SameCycle p0.succ.succ r0.succ.succ :=
    (hy2_sc p0.succ hy1_sc_0p).2.symm.trans (hy2_sc r0.succ hy1_sc_0r).2
  have hns_z0r : ¬ z1.SameCycle 0 r0.succ := fun h => ext0_not_sameCycle_zero z r0 h.symm
  have hzr2 : oL z2 r0.succ.succ = c0 := by
    rw [(hz2_nsc r0.succ hns_z0r).1, (hz1_all r0).1, hzr]
  exact ⟨x2, y2, z2, p0.succ.succ, q0.succ.succ, r0.succ.succ, hxyz2, htr2,
    hfx2_eq, hfy2_eq, hfz2_eq, hxp2, hxq2, hns2, hyp2, hy2_p0, hy2_pr,
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrp),
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrq), hzr2⟩

/-- `arc_pq_opWA_Q`: `lift_opW` at `p0` followed by `lift_opA` at `0`:
    `(d, q, k, w0) += (2, 1, 1, 2)` (keeps `p0''` on `P`, sets `q0'' = 0` on `Q`!). -/
private lemma arc_pq_opWA_Q {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PQ d p q c0 k w0 br) :
    HasR2PQ (d + 2) p (q + 1) c0 (k + 1) (w0 + 2) br := by
  rcases h with ⟨x, y, z, p0, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hxq0, hns, hyp0, hy0, hyr, hrp, hrq, hzr⟩
  have hW := lift_opW hxyz htr p0
  set t1 := swap p0.succ (0 : Fin (d + 1))
  set ty1 := swap (y p0).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, _, hy1_sc, hz1_all⟩
  have hty1 : ty1 = swap q0.succ 0 := by simp [ty1, hyp0]
  have hns_q0z : ¬ (ext0 x).SameCycle q0.succ 0 := ext0_not_sameCycle_zero x q0
  have hns_p0z : ¬ (ext0 x).SameCycle p0.succ 0 := ext0_not_sameCycle_zero x p0
  have hxp1 : oL x1 p0.succ = p := by
    rw [show x1 = ext0 x * swap q0.succ 0 by simp [x1, hty1]]
    rw [oL_mul_swap_other (ext0 x)
      (fun h => hns ((ext0_sameCycle_succ x q0 p0).mp h).symm)
      (fun h => hns_p0z h.symm),
      ext0_oL_succ, hxp0]
  have hx0_1 : oL x1 0 = q + 1 := by
    rw [show x1 = ext0 x * swap q0.succ 0 by simp [x1, hty1], swap_comm]
    rw [oL_mul_swap_left (ext0 x) (fun h => hns_q0z h.symm), ext0_oL_zero, ext0_oL_succ, hxq0]
    omega
  have hns1 : ¬ x1.SameCycle p0.succ 0 := by
    intro hsc
    have hmem : p0.succ ∈ orbSet x1 0 := mem_orbSet.mpr hsc.symm
    have hsub : orbSet x1 0 = orbSet (ext0 x) 0 ∪ orbSet (ext0 x) q0.succ := by
      rw [show x1 = ext0 x * swap q0.succ 0 by simp [x1, hty1], swap_comm]
      exact orbSet_mul_swap_left (ext0 x) (fun h => hns_q0z h.symm)
    rw [hsub, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns_p0z (mem_orbSet.mp h1).symm
    · exact hns ((ext0_sameCycle_succ x q0 p0).mp (mem_orbSet.mp h2)).symm
  have hyp1 : y1 p0.succ = 0 := by
    simp only [y1, Perm.mul_apply, t1, swap_apply_left, ext0_zero]
  have hy1_p0 : oL y1 p0.succ = w0 + 1 := by
    rw [(hy1_sc p0 (Perm.SameCycle.refl y p0)).1, hy0]
  have hy1_sc_0p : y1.SameCycle 0 p0.succ := hy1_sc0.symm
  have hy1_sc_0r : y1.SameCycle 0 r0.succ := hy1_sc0.symm.trans (hy1_sc r0 hyr).2
  have hfx1_eq : fullCycleType x1 = p ::ₘ (q + 1) ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hyp0, hxq0, hfx] at hfx1
    exact add_right_cancel (b := {q}) (by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel)
  have hfy1_eq : fullCycleType y1 = (w0 + 1) ::ₘ br := by
    rw [hy0, hfy] at hfy1
    exact add_right_cancel (b := {w0}) (by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
  have hfz1_eq : fullCycleType z1 = 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  -- Step 2: lift_opA at 0 on (x1, y1, z1)
  have hA := lift_opA hxyz1 htr1 (0 : Fin (d + 1))
  set t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  set x2 := t2 * ext0 x1 * t2
  set y2 := t2 * ext0 y1
  set z2 := ext0 z1 * t2
  rcases hA with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, hy2_sc, hz2_nsc, _⟩
  have hfx2_eq : fullCycleType x2 = p ::ₘ (q + 1) ::ₘ Multiset.replicate (d + 2 - p - (q + 1)) 1 := by
    rw [hfx2, hfx1_eq]
    have hs : d + 2 - p - (q + 1) = (d - p - q) + 1 := by omega
    rw [hs, Multiset.replicate_add]
    simp only [Multiset.replicate_one, Multiset.cons_add]
  have hfy2_eq : fullCycleType y2 = (w0 + 2) ::ₘ br := by
    rw [hy1_0, hy0, hfy1_eq] at hfy2
    exact add_right_cancel (b := {w0 + 1}) (by
      rw [hfy2]; simp only [← Multiset.singleton_add]; abel)
  have hfz2_eq : fullCycleType z2 = c0 ::ₘ Multiset.replicate (k + 1) 2 := by
    rw [hz1_0, hfz1_eq] at hfz2
    have h12 : fullCycleType z2 = 2 ::ₘ c0 ::ₘ Multiset.replicate k 2 :=
      add_right_cancel (b := {1}) (by
        rw [hfz2]; simp only [← Multiset.singleton_add]; abel)
    rw [h12, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]
    abel
  have ht2_p0 : t2 p0.succ.succ = p0.succ.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0)) (Fin.succ_ne_zero _)
  have ht2_0 : t2 (0 : Fin (d + 1)).succ = 0 := swap_apply_left _ _
  have hconj2 : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
  have hxp2 : oL x2 p0.succ.succ = p := by
    rw [hconj2, ← ht2_p0, arc_oL_conj, ext0_oL_succ, hxp1]
  have hxq2 : oL x2 0 = q + 1 := by
    rw [hconj2, ← ht2_0, arc_oL_conj, ext0_oL_succ, hx0_1]
  have hns2 : ¬ x2.SameCycle p0.succ.succ 0 := by
    rw [hconj2, ← ht2_p0, ← ht2_0, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hns1
  have hyp2 : y2 p0.succ.succ = 0 := by
    simp only [y2, Perm.mul_apply, ext0_succ, hyp1, ht2_0]
  have hy2_p0 : oL y2 p0.succ.succ = w0 + 2 := by
    rw [(hy2_sc p0.succ hy1_sc_0p).1, hy1_p0]
  have hy2_pr : y2.SameCycle p0.succ.succ r0.succ.succ :=
    (hy2_sc p0.succ hy1_sc_0p).2.symm.trans (hy2_sc r0.succ hy1_sc_0r).2
  have hns_z0r : ¬ z1.SameCycle 0 r0.succ := fun h => ext0_not_sameCycle_zero z r0 h.symm
  have hzr2 : oL z2 r0.succ.succ = c0 := by
    rw [(hz2_nsc r0.succ hns_z0r).1, (hz1_all r0).1, hzr]
  exact ⟨x2, y2, z2, p0.succ.succ, 0, r0.succ.succ, hxyz2, htr2,
    hfx2_eq, hfy2_eq, hfz2_eq, hxp2, hxq2, hns2, hyp2, hy2_p0, hy2_pr,
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrp),
    Fin.succ_ne_zero _, hzr2⟩

/-- `arc_ppq_opWA_P`: `lift_opW` at `y⁻¹ p0` followed by `lift_opA` at `0` on `HasR2PPQ`. -/
private lemma arc_ppq_opWA_P {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PPQ d p q c0 k w0 br) :
    HasR2PPQ (d + 2) (p + 1) q c0 (k + 1) (w0 + 2) br := by
  rcases h with ⟨x, y, z, p0, p1, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hsc01, hxq0, hns, hyp0, hyp1, hne01, hy0, hyr, hrp0, hrp1, hrq, hzr⟩
  set u := y⁻¹ p0
  have hyu : y u = p0 := by simp [u]
  have hW := lift_opW hxyz htr u
  set t1 := swap u.succ (0 : Fin (d + 1))
  set ty1 := swap (y u).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, _, hy1_sc, hz1_all⟩
  have hty1 : ty1 = swap p0.succ 0 := by simp [ty1, hyu]
  have hns_x1 : ¬ (ext0 x).SameCycle p0.succ 0 := ext0_not_sameCycle_zero x p0
  have hxp1 : oL x1 p0.succ = p + 1 := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
    rw [oL_mul_swap_left (ext0 x) hns_x1, ext0_oL_succ, ext0_oL_zero, hxp0]
  have hsc01_1 : x1.SameCycle p0.succ p1.succ := by
    have hmem : p1.succ ∈ orbSet x1 p0.succ := by
      rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1],
        orbSet_mul_swap_left (ext0 x) hns_x1, Finset.mem_union]
      exact Or.inl (mem_orbSet.mpr ((ext0_sameCycle_succ x p0 p1).mpr hsc01))
    exact mem_orbSet.mp hmem
  have hxq1 : oL x1 q0.succ = q := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
    have hns_pq : ¬ (ext0 x).SameCycle p0.succ q0.succ := fun h => hns ((ext0_sameCycle_succ x p0 q0).mp h)
    have hns_0q : ¬ (ext0 x).SameCycle 0 q0.succ := fun h => ext0_not_sameCycle_zero x q0 h.symm
    rw [oL_mul_swap_other (ext0 x) hns_pq hns_0q, ext0_oL_succ, hxq0]
  have hns1 : ¬ x1.SameCycle p0.succ q0.succ := by
    intro hsc
    have hmem : q0.succ ∈ orbSet x1 p0.succ := mem_orbSet.mpr hsc
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1],
      orbSet_mul_swap_left (ext0 x) hns_x1, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns ((ext0_sameCycle_succ x p0 q0).mp (mem_orbSet.mp h1))
    · exact ext0_not_sameCycle_zero x q0 (mem_orbSet.mp h2).symm
  have hne_up0 : u ≠ p0 := fun heq => hne01 (by rw [← hyu, heq, hyp0])
  have hne_up1 : u ≠ p1 := fun heq => hns (by
    have : p0 = q0 := by rw [← hyu, heq, hyp1]
    exact this ▸ Perm.SameCycle.refl x p0)
  have hyp0_1 : y1 p0.succ = p1.succ := by
    have htp : t1 p0.succ = p0.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hne_up0.symm) (Fin.succ_ne_zero _)
    simp only [y1, Perm.mul_apply, htp, ext0_succ, hyp0]
  have hyp1_1 : y1 p1.succ = q0.succ := by
    have htp : t1 p1.succ = p1.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hne_up1.symm) (Fin.succ_ne_zero _)
    simp only [y1, Perm.mul_apply, htp, ext0_succ, hyp1]
  have hy_u_sc : y.SameCycle u p0 := ⟨1, by simp [hyu]⟩
  have hy1_p0 : oL y1 p0.succ = w0 + 1 := by rw [(hy1_sc p0 hy_u_sc).1, hy0]
  have hy1_sc_0p : y1.SameCycle 0 p0.succ := hy1_sc0.symm.trans (hy1_sc p0 hy_u_sc).2
  have hy1_sc_0r : y1.SameCycle 0 r0.succ := hy1_sc0.symm.trans (hy1_sc r0 (hy_u_sc.trans hyr)).2
  have hfx1_eq : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hyu, hxp0, hfx] at hfx1
    exact add_right_cancel (b := {p}) (by rw [hfx1]; simp only [← Multiset.singleton_add]; abel)
  have hy_u_oL : oL y u = w0 := by rw [← hy0]; exact oL_of_sameCycle hy_u_sc
  have hfy1_eq : fullCycleType y1 = (w0 + 1) ::ₘ br := by
    rw [hy_u_oL, hfy] at hfy1
    exact add_right_cancel (b := {w0}) (by rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
  have hfz1_eq : fullCycleType z1 = 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  -- Step 2: lift_opA at 0
  have hA := lift_opA hxyz1 htr1 (0 : Fin (d + 1))
  set t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  set x2 := t2 * ext0 x1 * t2
  set y2 := t2 * ext0 y1
  set z2 := ext0 z1 * t2
  rcases hA with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, hy2_sc, hz2_nsc, _⟩
  have hfx2_eq : fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d + 2 - (p + 1) - q) 1 := by
    rw [hfx2, hfx1_eq]
    have hs : d + 2 - (p + 1) - q = (d - p - q) + 1 := by omega
    rw [hs, Multiset.replicate_add]
    simp only [Multiset.replicate_one, Multiset.cons_add]
  have hfy2_eq : fullCycleType y2 = (w0 + 2) ::ₘ br := by
    rw [hy1_0, hy_u_oL, hfy1_eq] at hfy2
    exact add_right_cancel (b := {w0 + 1}) (by rw [hfy2]; simp only [← Multiset.singleton_add]; abel)
  have hfz2_eq : fullCycleType z2 = c0 ::ₘ Multiset.replicate (k + 1) 2 := by
    rw [hz1_0, hfz1_eq] at hfz2
    have h12 : fullCycleType z2 = 2 ::ₘ c0 ::ₘ Multiset.replicate k 2 :=
      add_right_cancel (b := {1}) (by rw [hfz2]; simp only [← Multiset.singleton_add]; abel)
    rw [h12, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; abel
  have ht2_p0 : t2 p0.succ.succ = p0.succ.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0)) (Fin.succ_ne_zero _)
  have ht2_p1 : t2 p1.succ.succ = p1.succ.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p1)) (Fin.succ_ne_zero _)
  have ht2_q0 : t2 q0.succ.succ = q0.succ.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero q0)) (Fin.succ_ne_zero _)
  have hconj2 : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
  have hxp2 : oL x2 p0.succ.succ = p + 1 := by
    rw [hconj2, ← ht2_p0, arc_oL_conj, ext0_oL_succ, hxp1]
  have hsc01_2 : x2.SameCycle p0.succ.succ p1.succ.succ := by
    rw [hconj2, ← ht2_p0, ← ht2_p1, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hsc01_1
  have hxq2 : oL x2 q0.succ.succ = q := by
    rw [hconj2, ← ht2_q0, arc_oL_conj, ext0_oL_succ, hxq1]
  have hns2 : ¬ x2.SameCycle p0.succ.succ q0.succ.succ := by
    rw [hconj2, ← ht2_p0, ← ht2_q0, arc_sameCycle_conj_iff, ext0_sameCycle_succ]
    exact hns1
  have hyp0_2 : y2 p0.succ.succ = p1.succ.succ := by
    simp only [y2, Perm.mul_apply, ext0_succ, hyp0_1, ht2_p1]
  have hyp1_2 : y2 p1.succ.succ = q0.succ.succ := by
    simp only [y2, Perm.mul_apply, ext0_succ, hyp1_1, ht2_q0]
  have hy2_p0 : oL y2 p0.succ.succ = w0 + 2 := by
    rw [(hy2_sc p0.succ hy1_sc_0p).1, hy1_p0]
  have hy2_pr : y2.SameCycle p0.succ.succ r0.succ.succ :=
    (hy2_sc p0.succ hy1_sc_0p).2.symm.trans (hy2_sc r0.succ hy1_sc_0r).2
  have hns_z0r : ¬ z1.SameCycle 0 r0.succ := fun h => ext0_not_sameCycle_zero z r0 h.symm
  have hzr2 : oL z2 r0.succ.succ = c0 := by
    rw [(hz2_nsc r0.succ hns_z0r).1, (hz1_all r0).1, hzr]
  exact ⟨x2, y2, z2, p0.succ.succ, p1.succ.succ, q0.succ.succ, r0.succ.succ, hxyz2, htr2,
    hfx2_eq, hfy2_eq, hfz2_eq, hxp2, hsc01_2, hxq2, hns2, hyp0_2, hyp1_2,
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hne01),
    hy2_p0, hy2_pr,
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrp0),
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrp1),
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrq), hzr2⟩

/-- Iterate `arc_pq_opWA_P` `t` times. -/
private lemma arc_pq_opWA_P_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PQ d p q c0 k w0 br →
    HasR2PQ (d + 2 * t) (p + t) q c0 (k + t) (w0 + 2 * t) br := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := arc_pq_opWA_P (by omega) (ih hpq h)
    rw [show w0 + 2 * t + 2 = w0 + 2 * (t + 1) by omega] at h1
    exact hasR2PQ_cast (by omega) h1

/-- Iterate `arc_pq_opWA_Q` `t` times. -/
private lemma arc_pq_opWA_Q_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PQ d p q c0 k w0 br →
    HasR2PQ (d + 2 * t) p (q + t) c0 (k + t) (w0 + 2 * t) br := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := arc_pq_opWA_Q (by omega) (ih hpq h)
    rw [show w0 + 2 * t + 2 = w0 + 2 * (t + 1) by omega] at h1
    exact hasR2PQ_cast (by omega) h1

/-- Iterate `arc_ppq_opWA_P` `t` times. -/
private lemma arc_ppq_opWA_P_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PPQ d p q c0 k w0 br →
    HasR2PPQ (d + 2 * t) (p + t) q c0 (k + t) (w0 + 2 * t) br := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := arc_ppq_opWA_P (by omega) (ih hpq h)
    rw [show w0 + 2 * t + 2 = w0 + 2 * (t + 1) by omega] at h1
    exact hasR2PPQ_cast (by omega) h1

/-- Helper: if `x * y * z = 1`, `Transitive x y z`, `y' = y * swap a b`, and `a, b` lie in
    the same `⟨x, y'⟩`-orbit, then `Transitive x y' (swap a b * z)`. -/
private lemma transitive_of_swap_yz_same_orb {m : ℕ} {x y z : Perm (Fin m)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) {a b : Fin m}
    (hab : ∃ g ∈ Subgroup.closure ({x, y * swap a b} : Set (Perm (Fin m))), g a = b) :
    Transitive x (y * swap a b) (swap a b * z) := by
  have hxyz' : x * (y * swap a b) * (swap a b * z) = 1 := by
    calc x * (y * swap a b) * (swap a b * z)
        = x * y * (swap a b * swap a b) * z := by group
      _ = x * y * z := by simp
      _ = 1 := hxyz
  rw [transitive_iff_xy hxyz']
  set H := Subgroup.closure ({x, y * swap a b} : Set (Perm (Fin m)))
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hy'H : y * swap a b ∈ H := Subgroup.subset_closure (by simp)
  have hrel : ∀ u v : Fin m, (∃ g ∈ H, g u = v) →
      (∃ g ∈ H, g v = u) := fun u v ⟨g, hg, hgu⟩ =>
    ⟨g⁻¹, H.inv_mem hg, by rw [← hgu, perm_inv_apply]⟩
  have hstep_y : ∀ u : Fin m, ∃ g ∈ H, g u = y u := by
    intro u
    by_cases hua : u = a
    · rw [hua]
      rcases hab with ⟨g, hg, hga⟩
      exact ⟨(y * swap a b) * g, H.mul_mem hy'H hg, by
        simp only [Perm.mul_apply, hga, swap_apply_right]⟩
    · by_cases hub : u = b
      · rw [hub]
        rcases hrel a b hab with ⟨g, hg, hgb⟩
        exact ⟨(y * swap a b) * g, H.mul_mem hy'H hg, by
          simp only [Perm.mul_apply, hgb, swap_apply_left]⟩
      · exact ⟨y * swap a b, hy'H, by
          simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hua hub]⟩
  have hreach : ∀ (g : Perm (Fin m)), g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin m))) →
      ∀ u : Fin m, ∃ g' ∈ H, g' u = g u := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => ∀ u, ∃ g' ∈ H, g' u = g u)
      ?_ ?_ ?_ ?_ hg
    · intro s hs u
      rcases hs with hs | hs
      · rw [hs]; exact ⟨x, hxH, rfl⟩
      · rw [hs]; exact hstep_y u
    · intro u; exact ⟨1, H.one_mem, rfl⟩
    · intro g1 g2 _ _ ih1 ih2 u
      rcases ih2 u with ⟨h2, hh2, eh2⟩
      rcases ih1 (g2 u) with ⟨h1, hh1, eh1⟩
      exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp only [Perm.mul_apply, eh2, eh1]⟩
    · intro g1 _ ih u
      rcases ih (g1⁻¹ u) with ⟨h1, hh1, eh1⟩
      exact ⟨h1⁻¹, H.inv_mem hh1, by
        have h1u : h1 (g1⁻¹ u) = u := eh1.trans (perm_apply_inv g1 u)
        calc h1⁻¹ u = h1⁻¹ (h1 (g1⁻¹ u)) := by rw [h1u]
          _ = g1⁻¹ u := perm_inv_apply h1 (g1⁻¹ u)⟩
  rw [transitive_iff_xy hxyz] at htr
  intro i j
  rcases htr i j with ⟨g, hg, hgi⟩
  rcases hreach g hg i with ⟨g', hg', hgi'⟩
  exact ⟨g', hg', hgi'.trans hgi⟩

/-- `arc_vsplit_2_PQ`: `lift_opW` at `y⁻¹ p0`, then `lift_opW` at `p0.succ`, then `swap 0₁.succ 0₂`
    on `(y, z)`: `(d, p, q, k) += (2, 1, 1, 1)`, `br ↦ 2 ::ₘ br`, preserving `HasR2PQ`. -/
private lemma arc_vsplit_2_PQ {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PQ d p q c0 k w0 br) :
    HasR2PQ (d + 2) (p + 1) (q + 1) c0 (k + 1) w0 (2 ::ₘ br) := by
  rcases h with ⟨x, y, z, p0, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hxq0, hns, hyp0, hy0, hyr, hrp, hrq, hzr⟩
  set u := y⁻¹ p0
  have hyu : y u = p0 := by simp [u]
  have hW1 := lift_opW hxyz htr u
  set t1 := swap u.succ (0 : Fin (d + 1))
  set ty1 := swap (y u).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW1 with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, _, hy1_sc, hz1_all⟩
  have hty1 : ty1 = swap p0.succ 0 := by simp [ty1, hyu]
  have hns_p0z : ¬ (ext0 x).SameCycle p0.succ 0 := ext0_not_sameCycle_zero x p0
  have hns_q0z : ¬ (ext0 x).SameCycle q0.succ 0 := ext0_not_sameCycle_zero x q0
  have hx1_0 : oL x1 0 = p + 1 := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1], swap_comm]
    rw [oL_mul_swap_left (ext0 x) (fun h => hns_p0z h.symm), ext0_oL_zero, ext0_oL_succ, hxp0]; omega
  have hxq1 : oL x1 q0.succ = q := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
    rw [oL_mul_swap_other (ext0 x)
      (fun h => hns ((ext0_sameCycle_succ x p0 q0).mp h))
      (fun h => hns_q0z h.symm),
      ext0_oL_succ, hxq0]
  have hns1 : ¬ x1.SameCycle 0 q0.succ := by
    intro hsc
    have hmem : q0.succ ∈ orbSet x1 0 := mem_orbSet.mpr hsc
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1], swap_comm,
      orbSet_mul_swap_left (ext0 x) (fun h => hns_p0z h.symm), Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns_q0z (mem_orbSet.mp h1).symm
    · exact hns ((ext0_sameCycle_succ x p0 q0).mp (mem_orbSet.mp h2))
  have hne_up : u ≠ p0 := fun heq => hns (by
    have : p0 = q0 := by rw [← hyu, heq, hyp0]
    exact this ▸ Perm.SameCycle.refl x p0)
  have hy1_p0 : y1 p0.succ = q0.succ := by
    have htp : t1 p0.succ = p0.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hne_up.symm) (Fin.succ_ne_zero _)
    simp only [y1, Perm.mul_apply, htp, ext0_succ, hyp0]
  have hy1_z : y1 0 = p0.succ := by
    simp only [y1, Perm.mul_apply, t1, swap_apply_right, ext0_succ, hyu]
  have hy_u_sc : y.SameCycle u p0 := ⟨1, by simp [hyu]⟩
  have hy_u_oL : oL y u = w0 := by rw [← hy0]; exact oL_of_sameCycle hy_u_sc
  have hfx1_eq : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hyu, hxp0, hfx] at hfx1
    exact add_right_cancel (b := {p}) (by rw [hfx1]; simp only [← Multiset.singleton_add]; abel)
  have hfy1_eq : fullCycleType y1 = (w0 + 1) ::ₘ br := by
    rw [hy_u_oL, hfy] at hfy1
    exact add_right_cancel (b := {w0}) (by rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
  have hfz1_eq : fullCycleType z1 = 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  -- Step 2: lift_opW at p0.succ
  have hW2 := lift_opW hxyz1 htr1 p0.succ
  set t2 := swap p0.succ.succ (0 : Fin (d + 2))
  set ty2 := swap (y1 p0.succ).succ (0 : Fin (d + 2))
  set x2 := ext0 x1 * ty2
  set y2 := ext0 y1 * t2
  set z2 := ext0 z1
  rcases hW2 with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, hz2_0, hy2_sc0, _, hy2_sc, hz2_all⟩
  have hty2 : ty2 = swap q0.succ.succ 0 := by simp [ty2, hy1_p0]
  have hns2_0z : ¬ (ext0 x1).SameCycle (0 : Fin (d + 1)).succ 0 := ext0_not_sameCycle_zero x1 0
  have hns2_qz : ¬ (ext0 x1).SameCycle q0.succ.succ 0 := ext0_not_sameCycle_zero x1 q0.succ
  have hx2_01 : oL x2 (0 : Fin (d + 1)).succ = p + 1 := by
    rw [show x2 = ext0 x1 * swap q0.succ.succ 0 by simp [x2, hty2]]
    rw [oL_mul_swap_other (ext0 x1)
      (fun h => hns1 ((ext0_sameCycle_succ x1 q0.succ 0).mp h).symm)
      (fun h => hns2_0z h.symm),
      ext0_oL_succ, hx1_0]
  have hx2_q0 : oL x2 q0.succ.succ = q + 1 := by
    rw [show x2 = ext0 x1 * swap q0.succ.succ 0 by simp [x2, hty2]]
    rw [oL_mul_swap_left (ext0 x1) hns2_qz, ext0_oL_succ, ext0_oL_zero, hxq1]
  have hns2 : ¬ x2.SameCycle (0 : Fin (d + 1)).succ q0.succ.succ := by
    intro hsc
    have hmem : (0 : Fin (d + 1)).succ ∈ orbSet x2 q0.succ.succ := mem_orbSet.mpr hsc.symm
    rw [show x2 = ext0 x1 * swap q0.succ.succ 0 by simp [x2, hty2],
      orbSet_mul_swap_left (ext0 x1) hns2_qz, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns1 ((ext0_sameCycle_succ x1 q0.succ 0).mp (mem_orbSet.mp h1)).symm
    · exact hns2_0z (mem_orbSet.mp h2).symm
  have hfx2_eq : fullCycleType x2 = (p + 1) ::ₘ (q + 1) ::ₘ Multiset.replicate (d + 2 - (p + 1) - (q + 1)) 1 := by
    rw [hy1_p0, hxq1, hfx1_eq] at hfx2
    have h1 : fullCycleType x2 = (p + 1) ::ₘ (q + 1) ::ₘ Multiset.replicate (d - p - q) 1 :=
      add_right_cancel (b := {q}) (by rw [hfx2]; simp only [← Multiset.singleton_add]; abel)
    have hs : d + 2 - (p + 1) - (q + 1) = d - p - q := by omega
    rw [hs]; exact h1
  have hy1_p0_oL : oL y1 p0.succ = w0 + 1 := by rw [(hy1_sc p0 hy_u_sc).1, hy0]
  have hfy2_eq : fullCycleType y2 = (w0 + 2) ::ₘ br := by
    rw [hy1_p0_oL, hfy1_eq] at hfy2
    exact add_right_cancel (b := {w0 + 1}) (by rw [hfy2]; simp only [← Multiset.singleton_add]; abel)
  have hfz2_eq : fullCycleType z2 = 1 ::ₘ 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz2, hfz1_eq, add_comm, Multiset.singleton_add]
  -- Step 3: swap 0₁.succ and 0₂ on (y2, z2)
  set a : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set b : Fin (d + 2) := 0
  set y3 := y2 * swap a b
  set z3 := swap a b * z2
  have hxyz3 : x2 * y3 * z3 = 1 := by
    calc x2 * y3 * z3 = x2 * y2 * (swap a b * swap a b) * z2 := by dsimp only [y3, z3]; group
      _ = x2 * y2 * z2 := by simp
      _ = 1 := hxyz2
  have hy2_a : y2 a = p0.succ.succ := by
    have hta : t2 a = a := swap_apply_of_ne_of_ne
      (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0).symm) (Fin.succ_ne_zero _)
    calc y2 a = ext0 y1 (t2 a) := rfl
      _ = ext0 y1 (0 : Fin (d + 1)).succ := by rw [hta]
      _ = (y1 0).succ := ext0_succ y1 0
      _ = p0.succ.succ := by rw [hy1_z]
  have hy2_b : y2 b = q0.succ.succ := by
    simp only [y2, Perm.mul_apply, b, t2, swap_apply_right, ext0_succ, hy1_p0]
  have hy2_p0 : y2 p0.succ.succ = b := by
    simp only [y2, Perm.mul_apply, t2, swap_apply_left, ext0_zero, b]
  have hy3_a : y3 a = q0.succ.succ := by
    simp only [y3, Perm.mul_apply, swap_apply_left, hy2_b]
  have hy3_b : y3 b = p0.succ.succ := by
    simp only [y3, Perm.mul_apply, swap_apply_right, hy2_a]
  have hy3_p0 : y3 p0.succ.succ = b := by
    have hne_pa : p0.succ.succ ≠ a := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0)
    have hne_pb : p0.succ.succ ≠ b := Fin.succ_ne_zero _
    simp only [y3, Perm.mul_apply, swap_apply_of_ne_of_ne hne_pa hne_pb, hy2_p0]
  -- 2-cycle (b, p0.succ.succ) of y3!
  have hy3_orb_b : orbSet y3 b = {b, p0.succ.succ} := arc_orbSet_two_cycle hy3_b hy3_p0
  have hoL_y3_b : oL y3 b = 2 := by
    simp only [oL, hy3_orb_b]
    exact Finset.card_pair (Fin.succ_ne_zero _).symm
  have hns_y3 : ¬ y3.SameCycle a b := by
    intro hsc
    have hmem : a ∈ orbSet y3 b := mem_orbSet.mpr hsc.symm
    rw [hy3_orb_b, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Fin.succ_ne_zero _ h1
    · exact Fin.succ_ne_zero p0 (Fin.succ_injective _ h2).symm
  have hy2_eq_y3 : y2 = y3 * swap a b := by simp [y3]
  have hoL_y3_a : oL y3 a = w0 := by
    have h2 : oL y2 a = oL y3 a + oL y3 b := by
      rw [hy2_eq_y3]; exact oL_mul_swap_left y3 hns_y3
    have hy2_a_oL : oL y2 a = w0 + 2 := by
      have hsc_p0a : y1.SameCycle p0.succ 0 := (hy1_sc p0 hy_u_sc).2.symm.trans hy1_sc0
      rw [(hy2_sc 0 hsc_p0a).1, hy1_0, hy_u_oL]
    omega
  have hfy3_eq : fullCycleType y3 = w0 ::ₘ 2 ::ₘ br := by
    have hm := fullCycleType_mul_swap y3 hns_y3
    rw [← hy2_eq_y3, hfy2_eq, hoL_y3_a, hoL_y3_b] at hm
    exact add_right_cancel (b := {w0 + 2}) (by
      rw [← hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
  -- z3: merges 1-cycles a and b into a 2-cycle!
  have hz2_a : z2 a = a := by simp only [z2, a, ext0_succ, z1, ext0_zero]
  have hz2_b : z2 b = b := ext0_zero z1
  have hoL_z2_a : oL z2 a = 1 := (hz2_all 0).1.trans hz1_0
  have hoL_z2_b : oL z2 b = 1 := hz2_0
  have hns_z2 : ¬ z2.SameCycle a b := arc_not_sameCycle_of_fix hz2_a (Fin.succ_ne_zero _)
  have hfz3_eq : fullCycleType z3 = c0 ::ₘ Multiset.replicate (k + 1) 2 := by
    have hm := fullCycleType_swap_mul z2 hns_z2
    rw [hoL_z2_a, hoL_z2_b, hfz2_eq, show (1 : ℕ) + 1 = 2 from rfl] at hm
    have h1 : fullCycleType z3 = 2 ::ₘ c0 ::ₘ Multiset.replicate k 2 :=
      add_right_cancel (b := {1, 1}) (by
        rw [hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    rw [h1, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; abel
  -- Transitivity: x2 b = q0.succ.succ? Check: x2 q0.succ.succ = (ext0 x1) 0 = 0 = b!
  have hx2_qb : x2 q0.succ.succ = b := by
    simp only [x2, hty2, Perm.mul_apply, swap_apply_left, ext0_zero, b]
  have htr3 : Transitive x2 y3 z3 := by
    refine transitive_of_swap_yz_same_orb hxyz2 htr2 ?_
    set H := Subgroup.closure ({x2, y3} : Set (Perm (Fin (d + 2))))
    have hxH : x2 ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y3 ∈ H := Subgroup.subset_closure (by simp)
    exact ⟨x2 * y3, H.mul_mem hxH hyH, by simp [Perm.mul_apply, hy3_a, hx2_qb]⟩
  -- r0.succ.succ stays on w0-cycle of y3 and c0-cycle of z3!
  have hy3_ar : y3.SameCycle a r0.succ.succ := by
    have hmem : r0.succ.succ ∈ orbSet y2 a := by
      have hsc_p0r : y1.SameCycle p0.succ r0.succ :=
        (hy1_sc p0 hy_u_sc).2.symm.trans (hy1_sc r0 (hy_u_sc.trans hyr)).2
      have hsc_p0a : y1.SameCycle p0.succ 0 := (hy1_sc p0 hy_u_sc).2.symm.trans hy1_sc0
      exact mem_orbSet.mpr ((hy2_sc 0 hsc_p0a).2.symm.trans (hy2_sc r0.succ hsc_p0r).2)
    rw [hy2_eq_y3, orbSet_mul_swap_left y3 hns_y3, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact mem_orbSet.mp h1
    · rw [hy3_orb_b, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact False.elim (Fin.succ_ne_zero _ h2)
      · exact False.elim (hrp (Fin.succ_injective _ (Fin.succ_injective _ h2)))
  have hzr3 : oL z3 r0.succ.succ = c0 := by
    have hns_ra : ¬ z2.SameCycle a r0.succ.succ :=
      arc_not_sameCycle_of_fix hz2_a (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero r0).symm)
    have hns_rb : ¬ z2.SameCycle b r0.succ.succ :=
      arc_not_sameCycle_of_fix hz2_b (Fin.succ_ne_zero _).symm
    rw [oL_swap_mul_other z2 hns_ra hns_rb, (hz2_all r0.succ).1, (hz1_all r0).1, hzr]
  exact ⟨x2, y3, z3, a, q0.succ.succ, r0.succ.succ, hxyz3, htr3,
    hfx2_eq, hfy3_eq, hfz3_eq, hx2_01, hx2_q0, hns2, hy3_a, hoL_y3_a, hy3_ar,
    Fin.succ_injective _ |>.ne (Fin.succ_ne_zero r0),
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrq), hzr3⟩

/-- `arc_vsplit_2_PP`: `lift_opW` at `y⁻¹ p0`, then `lift_opW` at `p0.succ`, then `swap 0₁.succ 0₂`
    on `(y, z)` for `HasR2PPQ`: `(d, p, k) += (2, 2, 1)`, `br ↦ 2 ::ₘ br`, preserving `HasR2PPQ`! -/
private lemma arc_vsplit_2_PP {d p q c0 k w0 : ℕ} {br : Multiset ℕ}
    (hpq : p + q ≤ d) (h : HasR2PPQ d p q c0 k w0 br) :
    HasR2PPQ (d + 2) (p + 2) q c0 (k + 1) w0 (2 ::ₘ br) := by
  rcases h with ⟨x, y, z, p0, p1, q0, r0, hxyz, htr, hfx, hfy, hfz,
    hxp0, hsc01, hxq0, hns, hyp0, hyp1, hne01, hy0, hyr, hrp0, hrp1, hrq, hzr⟩
  set u := y⁻¹ p0
  have hyu : y u = p0 := by simp [u]
  have hW1 := lift_opW hxyz htr u
  set t1 := swap u.succ (0 : Fin (d + 1))
  set ty1 := swap (y u).succ (0 : Fin (d + 1))
  set x1 := ext0 x * ty1
  set y1 := ext0 y * t1
  set z1 := ext0 z
  rcases hW1 with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_sc0, _, hy1_sc, hz1_all⟩
  have hty1 : ty1 = swap p0.succ 0 := by simp [ty1, hyu]
  have hns_p0z : ¬ (ext0 x).SameCycle p0.succ 0 := ext0_not_sameCycle_zero x p0
  have hns_q0z : ¬ (ext0 x).SameCycle q0.succ 0 := ext0_not_sameCycle_zero x q0
  have hx1_0 : oL x1 0 = p + 1 := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1], swap_comm]
    rw [oL_mul_swap_left (ext0 x) (fun h => hns_p0z h.symm), ext0_oL_zero, ext0_oL_succ, hxp0]; omega
  have hsc1_0p1 : x1.SameCycle 0 p1.succ := by
    have hmem : p1.succ ∈ orbSet x1 0 := by
      rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1], swap_comm,
        orbSet_mul_swap_left (ext0 x) (fun h => hns_p0z h.symm), Finset.mem_union]
      exact Or.inr (mem_orbSet.mpr ((ext0_sameCycle_succ x p0 p1).mpr hsc01))
    exact mem_orbSet.mp hmem
  have hx1_p1 : oL x1 p1.succ = p + 1 := by rw [← hx1_0]; exact (oL_of_sameCycle hsc1_0p1).symm
  have hxq1 : oL x1 q0.succ = q := by
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1]]
    rw [oL_mul_swap_other (ext0 x)
      (fun h => hns ((ext0_sameCycle_succ x p0 q0).mp h))
      (fun h => hns_q0z h.symm),
      ext0_oL_succ, hxq0]
  have hns1 : ¬ x1.SameCycle 0 q0.succ := by
    intro hsc
    have hmem : q0.succ ∈ orbSet x1 0 := mem_orbSet.mpr hsc
    rw [show x1 = ext0 x * swap p0.succ 0 by simp [x1, hty1], swap_comm,
      orbSet_mul_swap_left (ext0 x) (fun h => hns_p0z h.symm), Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns_q0z (mem_orbSet.mp h1).symm
    · exact hns ((ext0_sameCycle_succ x p0 q0).mp (mem_orbSet.mp h2))
  have hne_up0 : u ≠ p0 := fun heq => hne01 (by rw [← hyu, heq, hyp0])
  have hne_up1 : u ≠ p1 := fun heq => hns (by
    have : p0 = q0 := by rw [← hyu, heq, hyp1]
    exact this ▸ Perm.SameCycle.refl x p0)
  have hy1_p0 : y1 p0.succ = p1.succ := by
    have htp : t1 p0.succ = p0.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hne_up0.symm) (Fin.succ_ne_zero _)
    simp only [y1, Perm.mul_apply, htp, ext0_succ, hyp0]
  have hy1_p1 : y1 p1.succ = q0.succ := by
    have htp : t1 p1.succ = p1.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hne_up1.symm) (Fin.succ_ne_zero _)
    simp only [y1, Perm.mul_apply, htp, ext0_succ, hyp1]
  have hy1_z : y1 0 = p0.succ := by
    simp only [y1, Perm.mul_apply, t1, swap_apply_right, ext0_succ, hyu]
  have hy_u_sc : y.SameCycle u p0 := ⟨1, by simp [hyu]⟩
  have hy_u_oL : oL y u = w0 := by rw [← hy0]; exact oL_of_sameCycle hy_u_sc
  have hfx1_eq : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 := by
    rw [hyu, hxp0, hfx] at hfx1
    exact add_right_cancel (b := {p}) (by rw [hfx1]; simp only [← Multiset.singleton_add]; abel)
  have hfy1_eq : fullCycleType y1 = (w0 + 1) ::ₘ br := by
    rw [hy_u_oL, hfy] at hfy1
    exact add_right_cancel (b := {w0}) (by rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
  have hfz1_eq : fullCycleType z1 = 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  -- Step 2: lift_opW at p0.succ (since y1 p0.succ = p1.succ is on P!)
  have hW2 := lift_opW hxyz1 htr1 p0.succ
  set t2 := swap p0.succ.succ (0 : Fin (d + 2))
  set ty2 := swap (y1 p0.succ).succ (0 : Fin (d + 2))
  set x2 := ext0 x1 * ty2
  set y2 := ext0 y1 * t2
  set z2 := ext0 z1
  rcases hW2 with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, hz2_0, hy2_sc0, _, hy2_sc, hz2_all⟩
  have hty2 : ty2 = swap p1.succ.succ 0 := by simp [ty2, hy1_p0]
  have hns2_p1z : ¬ (ext0 x1).SameCycle p1.succ.succ 0 := ext0_not_sameCycle_zero x1 p1.succ
  have hns2_qz : ¬ (ext0 x1).SameCycle q0.succ.succ 0 := ext0_not_sameCycle_zero x1 q0.succ
  set a : Fin (d + 2) := (0 : Fin (d + 1)).succ
  have hx2_p1 : oL x2 p1.succ.succ = p + 2 := by
    rw [show x2 = ext0 x1 * swap p1.succ.succ 0 by simp [x2, hty2]]
    rw [oL_mul_swap_left (ext0 x1) hns2_p1z, ext0_oL_succ, ext0_oL_zero, hx1_p1]
  have hsc2_ap1 : x2.SameCycle a p1.succ.succ := by
    have hmem : a ∈ orbSet x2 p1.succ.succ := by
      rw [show x2 = ext0 x1 * swap p1.succ.succ 0 by simp [x2, hty2],
        orbSet_mul_swap_left (ext0 x1) hns2_p1z, Finset.mem_union]
      exact Or.inl (mem_orbSet.mpr ((ext0_sameCycle_succ x1 p1.succ 0).mpr hsc1_0p1.symm))
    exact (mem_orbSet.mp hmem).symm
  have hx2_a : oL x2 a = p + 2 := by rw [← hx2_p1]; exact oL_of_sameCycle hsc2_ap1
  have hx2_q0 : oL x2 q0.succ.succ = q := by
    rw [show x2 = ext0 x1 * swap p1.succ.succ 0 by simp [x2, hty2]]
    rw [oL_mul_swap_other (ext0 x1)
      (fun h => hns1 (hsc1_0p1.trans ((ext0_sameCycle_succ x1 p1.succ q0.succ).mp h)))
      (fun h => hns2_qz h.symm), ext0_oL_succ, hxq1]
  have hns2 : ¬ x2.SameCycle a q0.succ.succ := by
    intro hsc
    have hmem : q0.succ.succ ∈ orbSet x2 p1.succ.succ := mem_orbSet.mpr (hsc2_ap1.symm.trans hsc)
    rw [show x2 = ext0 x1 * swap p1.succ.succ 0 by simp [x2, hty2],
      orbSet_mul_swap_left (ext0 x1) hns2_p1z, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hns1 (hsc1_0p1.trans ((ext0_sameCycle_succ x1 p1.succ q0.succ).mp (mem_orbSet.mp h1)))
    · exact hns2_qz (mem_orbSet.mp h2).symm
  have hfx2_eq : fullCycleType x2 = (p + 2) ::ₘ q ::ₘ Multiset.replicate (d + 2 - (p + 2) - q) 1 := by
    rw [hy1_p0, hx1_p1, hfx1_eq] at hfx2
    have h1 : fullCycleType x2 = (p + 2) ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 :=
      add_right_cancel (b := {p + 1}) (by rw [hfx2]; simp only [← Multiset.singleton_add]; abel)
    have hs : d + 2 - (p + 2) - q = d - p - q := by omega
    rw [hs]; exact h1
  have hy1_p0_oL : oL y1 p0.succ = w0 + 1 := by rw [(hy1_sc p0 hy_u_sc).1, hy0]
  have hfy2_eq : fullCycleType y2 = (w0 + 2) ::ₘ br := by
    rw [hy1_p0_oL, hfy1_eq] at hfy2
    exact add_right_cancel (b := {w0 + 1}) (by rw [hfy2]; simp only [← Multiset.singleton_add]; abel)
  have hfz2_eq : fullCycleType z2 = 1 ::ₘ 1 ::ₘ c0 ::ₘ Multiset.replicate k 2 := by
    rw [hfz2, hfz1_eq, add_comm, Multiset.singleton_add]
  -- Step 3: swap a b on (y2, z2)
  set b : Fin (d + 2) := 0
  set y3 := y2 * swap a b
  set z3 := swap a b * z2
  have hxyz3 : x2 * y3 * z3 = 1 := by
    calc x2 * y3 * z3 = x2 * y2 * (swap a b * swap a b) * z2 := by dsimp only [y3, z3]; group
      _ = x2 * y2 * z2 := by simp
      _ = 1 := hxyz2
  have hy2_a : y2 a = p0.succ.succ := by
    have hta : t2 a = a := swap_apply_of_ne_of_ne
      (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0).symm) (Fin.succ_ne_zero _)
    calc y2 a = ext0 y1 (t2 a) := rfl
      _ = ext0 y1 (0 : Fin (d + 1)).succ := by rw [hta]
      _ = (y1 0).succ := ext0_succ y1 0
      _ = p0.succ.succ := by rw [hy1_z]
  have hy2_b : y2 b = p1.succ.succ := by
    simp only [y2, Perm.mul_apply, b, t2, swap_apply_right, ext0_succ, hy1_p0]
  have hy2_p0 : y2 p0.succ.succ = b := by
    simp only [y2, Perm.mul_apply, t2, swap_apply_left, ext0_zero, b]
  have hy2_p1 : y2 p1.succ.succ = q0.succ.succ := by
    have htp : t2 p1.succ.succ = p1.succ.succ := swap_apply_of_ne_of_ne
      (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hne01.symm)) (Fin.succ_ne_zero _)
    simp only [y2, Perm.mul_apply, htp, ext0_succ, hy1_p1]
  have hy3_a : y3 a = p1.succ.succ := by simp only [y3, Perm.mul_apply, swap_apply_left, hy2_b]
  have hy3_p1 : y3 p1.succ.succ = q0.succ.succ := by
    have h1 : p1.succ.succ ≠ a := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p1)
    have h2 : p1.succ.succ ≠ b := Fin.succ_ne_zero _
    simp only [y3, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, hy2_p1]
  have hy3_b : y3 b = p0.succ.succ := by simp only [y3, Perm.mul_apply, swap_apply_right, hy2_a]
  have hy3_p0 : y3 p0.succ.succ = b := by
    have h1 : p0.succ.succ ≠ a := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p0)
    have h2 : p0.succ.succ ≠ b := Fin.succ_ne_zero _
    simp only [y3, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, hy2_p0]
  have hy3_orb_b : orbSet y3 b = {b, p0.succ.succ} := arc_orbSet_two_cycle hy3_b hy3_p0
  have hoL_y3_b : oL y3 b = 2 := by
    simp only [oL, hy3_orb_b]; exact Finset.card_pair (Fin.succ_ne_zero _).symm
  have hns_y3 : ¬ y3.SameCycle a b := by
    intro hsc
    have hmem : a ∈ orbSet y3 b := mem_orbSet.mpr hsc.symm
    rw [hy3_orb_b, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Fin.succ_ne_zero _ h1
    · exact Fin.succ_ne_zero p0 (Fin.succ_injective _ h2).symm
  have hy2_eq_y3 : y2 = y3 * swap a b := by simp [y3]
  have hoL_y3_a : oL y3 a = w0 := by
    have h2 : oL y2 a = oL y3 a + oL y3 b := by rw [hy2_eq_y3]; exact oL_mul_swap_left y3 hns_y3
    have hy2_a_oL : oL y2 a = w0 + 2 := by
      have hsc_p0a : y1.SameCycle p0.succ 0 := (hy1_sc p0 hy_u_sc).2.symm.trans hy1_sc0
      rw [(hy2_sc 0 hsc_p0a).1, hy1_0, hy_u_oL]
    omega
  have hfy3_eq : fullCycleType y3 = w0 ::ₘ 2 ::ₘ br := by
    have hm := fullCycleType_mul_swap y3 hns_y3
    rw [← hy2_eq_y3, hfy2_eq, hoL_y3_a, hoL_y3_b] at hm
    exact add_right_cancel (b := {w0 + 2}) (by
      rw [← hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
  have hz2_a : z2 a = a := by simp only [z2, a, ext0_succ, z1, ext0_zero]
  have hz2_b : z2 b = b := ext0_zero z1
  have hoL_z2_a : oL z2 a = 1 := (hz2_all 0).1.trans hz1_0
  have hoL_z2_b : oL z2 b = 1 := hz2_0
  have hns_z2 : ¬ z2.SameCycle a b := arc_not_sameCycle_of_fix hz2_a (Fin.succ_ne_zero _)
  have hfz3_eq : fullCycleType z3 = c0 ::ₘ Multiset.replicate (k + 1) 2 := by
    have hm := fullCycleType_swap_mul z2 hns_z2
    rw [hoL_z2_a, hoL_z2_b, hfz2_eq, show (1 : ℕ) + 1 = 2 from rfl] at hm
    have h1 : fullCycleType z3 = 2 ::ₘ c0 ::ₘ Multiset.replicate k 2 :=
      add_right_cancel (b := {1, 1}) (by
        rw [hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    rw [h1, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; abel
  have hx2_p1b : x2 p1.succ.succ = b := by
    simp only [x2, hty2, Perm.mul_apply, swap_apply_left, ext0_zero, b]
  have htr3 : Transitive x2 y3 z3 := by
    refine transitive_of_swap_yz_same_orb hxyz2 htr2 ?_
    set H := Subgroup.closure ({x2, y3} : Set (Perm (Fin (d + 2))))
    have hxH : x2 ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y3 ∈ H := Subgroup.subset_closure (by simp)
    exact ⟨x2 * y3, H.mul_mem hxH hyH, by simp [Perm.mul_apply, hy3_a, hx2_p1b]⟩
  have hy3_ar : y3.SameCycle a r0.succ.succ := by
    have hmem : r0.succ.succ ∈ orbSet y2 a := by
      have hsc_p0r : y1.SameCycle p0.succ r0.succ :=
        (hy1_sc p0 hy_u_sc).2.symm.trans (hy1_sc r0 (hy_u_sc.trans hyr)).2
      have hsc_p0a : y1.SameCycle p0.succ 0 := (hy1_sc p0 hy_u_sc).2.symm.trans hy1_sc0
      exact mem_orbSet.mpr ((hy2_sc 0 hsc_p0a).2.symm.trans (hy2_sc r0.succ hsc_p0r).2)
    rw [hy2_eq_y3, orbSet_mul_swap_left y3 hns_y3, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact mem_orbSet.mp h1
    · rw [hy3_orb_b, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact False.elim (Fin.succ_ne_zero _ h2)
      · exact False.elim (hrp0 (Fin.succ_injective _ (Fin.succ_injective _ h2)))
  have hzr3 : oL z3 r0.succ.succ = c0 := by
    have hns_ra : ¬ z2.SameCycle a r0.succ.succ :=
      arc_not_sameCycle_of_fix hz2_a (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero r0).symm)
    have hns_rb : ¬ z2.SameCycle b r0.succ.succ :=
      arc_not_sameCycle_of_fix hz2_b (Fin.succ_ne_zero _).symm
    rw [oL_swap_mul_other z2 hns_ra hns_rb, (hz2_all r0.succ).1, (hz1_all r0).1, hzr]
  exact ⟨x2, y3, z3, a, p1.succ.succ, q0.succ.succ, r0.succ.succ, hxyz3, htr3,
    hfx2_eq, hfy3_eq, hfz3_eq, hx2_a, hsc2_ap1, hx2_q0, hns2, hy3_a, hy3_p1,
    (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero p1)).symm, hoL_y3_a, hy3_ar,
    Fin.succ_injective _ |>.ne (Fin.succ_ne_zero r0),
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrp1),
    Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hrq), hzr3⟩

/-- Iterate `arc_vsplit_2_PQ` `t` times. -/
private lemma arc_vsplit_2_PQ_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PQ d p q c0 k w0 br →
    HasR2PQ (d + 2 * t) (p + t) (q + t) c0 (k + t) w0 (Multiset.replicate t 2 + br) := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := arc_vsplit_2_PQ (by omega) (ih hpq h)
    have hr : 2 ::ₘ (Multiset.replicate t 2 + br) = Multiset.replicate (t + 1) 2 + br := by
      rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    rw [hr] at h1
    exact hasR2PQ_cast (by omega) h1

/-- Iterate `arc_vsplit_2_PP` `t` times. -/
private lemma arc_vsplit_2_PP_iter (t : ℕ) :
    ∀ {d p q c0 k w0 : ℕ} {br : Multiset ℕ},
    p + q ≤ d → HasR2PPQ d p q c0 k w0 br →
    HasR2PPQ (d + 2 * t) (p + 2 * t) q c0 (k + t) w0 (Multiset.replicate t 2 + br) := by
  induction t with
  | zero => intro d p q c0 k w0 br _ h; simpa using h
  | succ t ih =>
    intro d p q c0 k w0 br hpq h
    have h1 := arc_vsplit_2_PP (by omega) (ih hpq h)
    have hr : 2 ::ₘ (Multiset.replicate t 2 + br) = Multiset.replicate (t + 1) 2 + br := by
      rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    rw [hr, show p + 2 * t + 2 = p + 2 * (t + 1) by omega] at h1
    exact hasR2PPQ_cast (by omega) h1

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

/-- Concrete `Fin 5` base `({2, 2, 1}, {5}, {5})` with `HasR2PQ`. -/
private lemma arc_base_fin5_pq : HasR2PQ 5 2 2 5 0 5 0 := by
  let x : Perm (Fin 5) :=
    ⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩
  let y : Perm (Fin 5) :=
    ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
  let z : Perm (Fin 5) :=
    ⟨![4, 2, 3, 0, 1], ![3, 4, 1, 2, 0], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
    fin_cases v
    · exact ⟨[], by decide⟩
    · exact ⟨[true], by decide⟩
    · exact ⟨[true, true], by decide⟩
    · exact ⟨[true, true, true], by decide⟩
    · exact ⟨[true, true, true, true], by decide⟩)
  have hx2 : x ^ 2 = 1 := by decide
  have hy5 : y ^ 5 = 1 := by decide
  have hz5 : z ^ 5 = 1 := by decide
  have hfx : fullCycleType x = {2, 2, 1} := arc_fullCycleType_of_pow_one x (by omega) hx2 _ (by decide)
  have hfy : fullCycleType y = {5} := arc_fullCycleType_of_pow_one y (by omega) hy5 _ (by decide)
  have hfz : fullCycleType z = {5} := arc_fullCycleType_of_pow_one z (by omega) hz5 _ (by decide)
  have hns : ¬ x.SameCycle 1 2 := by
    intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
    have : x ^ k = x ^ (k % 2) := by
      conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, hx2, one_pow, one_mul]
    rw [this] at hk
    have hno : ∀ j : Fin 2, (x ^ (j : ℕ)) 1 ≠ 2 := by decide
    exact hno ⟨k % 2, Nat.mod_lt _ (by omega)⟩ hk
  refine ⟨x, y, z, 1, 2, 0, hxyz, htr, ?_, ?_, ?_,
    arc_oL_of_pow_one x (by omega) hx2 1 2 (by decide),
    arc_oL_of_pow_one x (by omega) hx2 2 2 (by decide), hns, by decide,
    oL_eq_of_fullCycleType_singleton hfy 1, ⟨4, by decide⟩, by decide, by decide,
    oL_eq_of_fullCycleType_singleton hfz 0⟩
  · simpa using hfx
  · simpa using hfy
  · simpa using hfz

/-- Concrete `Fin 7` base `({4, 2, 1}, {5, 2}, {5, 2})` with `HasR2PPQ`. -/
private lemma arc_base_fin7_c5_ppq : HasR2PPQ 7 4 2 5 1 5 {2} := by
  let x : Perm (Fin 7) :=
    ⟨![0, 2, 4, 5, 6, 3, 1], ![0, 6, 1, 5, 2, 3, 4], by decide, by decide⟩
  let y : Perm (Fin 7) :=
    ⟨![1, 2, 3, 4, 0, 6, 5], ![4, 0, 1, 2, 3, 6, 5], by decide, by decide⟩
  let z : Perm (Fin 7) :=
    ⟨![4, 5, 0, 6, 1, 2, 3], ![2, 4, 5, 6, 0, 1, 3], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
    fin_cases v
    · exact ⟨[], by decide⟩
    · exact ⟨[true], by decide⟩
    · exact ⟨[true, true], by decide⟩
    · exact ⟨[true, true, true], by decide⟩
    · exact ⟨[true, true, true, true], by decide⟩
    · exact ⟨[false, true, true, true], by decide⟩
    · exact ⟨[true, false, true, true, true], by decide⟩)
  have hx4 : x ^ 4 = 1 := by decide
  have hy10 : y ^ 10 = 1 := by decide
  have hz10 : z ^ 10 = 1 := by decide
  have hfx : fullCycleType x = {4, 2, 1} := arc_fullCycleType_of_pow_one x (by omega) hx4 _ (by decide)
  have hfy : fullCycleType y = {5, 2} := arc_fullCycleType_of_pow_one y (by omega) hy10 _ (by decide)
  have hfz : fullCycleType z = {5, 2} := arc_fullCycleType_of_pow_one z (by omega) hz10 _ (by decide)
  have hns : ¬ x.SameCycle 1 3 := by
    intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
    have : x ^ k = x ^ (k % 4) := by
      conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hx4, one_pow, one_mul]
    rw [this] at hk
    have hno : ∀ j : Fin 4, (x ^ (j : ℕ)) 1 ≠ 3 := by decide
    exact hno ⟨k % 4, Nat.mod_lt _ (by omega)⟩ hk
  refine ⟨x, y, z, 1, 2, 3, 0, hxyz, htr, ?_, ?_, ?_,
    arc_oL_of_pow_one x (by omega) hx4 1 4 (by decide), ⟨1, by decide⟩,
    arc_oL_of_pow_one x (by omega) hx4 3 2 (by decide), hns,
    by decide, by decide, by decide,
    arc_oL_of_pow_one y (by omega) hy10 1 5 (by decide), ⟨4, by decide⟩,
    by decide, by decide, by decide,
    arc_oL_of_pow_one z (by omega) hz10 0 5 (by decide)⟩
  · simpa using hfx
  · simpa using hfy
  · simpa using hfz

/-- Concrete `Fin 7` base `({3, 3, 1}, {7}, {3, 2, 2})` with `HasR2PQ`. -/
private lemma arc_base_fin7_c3_pq : HasR2PQ 7 3 3 3 2 7 0 := by
  let x : Perm (Fin 7) :=
    ⟨![0, 3, 4, 5, 6, 1, 2], ![0, 5, 6, 1, 2, 3, 4], by decide, by decide⟩
  let y : Perm (Fin 7) :=
    ⟨![1, 2, 3, 4, 5, 6, 0], ![6, 0, 1, 2, 3, 4, 5], by decide, by decide⟩
  let z : Perm (Fin 7) :=
    ⟨![6, 4, 5, 0, 1, 2, 3], ![3, 4, 5, 6, 1, 2, 0], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
    fin_cases v
    · exact ⟨[], by decide⟩
    · exact ⟨[true], by decide⟩
    · exact ⟨[true, true], by decide⟩
    · exact ⟨[true, true, true], by decide⟩
    · exact ⟨[true, true, true, true], by decide⟩
    · exact ⟨[true, true, true, true, true], by decide⟩
    · exact ⟨[true, true, true, true, true, true], by decide⟩)
  have hx3 : x ^ 3 = 1 := by decide
  have hy7 : y ^ 7 = 1 := by decide
  have hz6 : z ^ 6 = 1 := by decide
  have hfx : fullCycleType x = {3, 3, 1} := arc_fullCycleType_of_pow_one x (by omega) hx3 _ (by decide)
  have hfy : fullCycleType y = {7} := arc_fullCycleType_of_pow_one y (by omega) hy7 _ (by decide)
  have hfz : fullCycleType z = {3, 2, 2} := arc_fullCycleType_of_pow_one z (by omega) hz6 _ (by decide)
  have hns : ¬ x.SameCycle 1 2 := by
    intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
    have : x ^ k = x ^ (k % 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hx3, one_pow, one_mul]
    rw [this] at hk
    have hno : ∀ j : Fin 3, (x ^ (j : ℕ)) 1 ≠ 2 := by decide
    exact hno ⟨k % 3, Nat.mod_lt _ (by omega)⟩ hk
  refine ⟨x, y, z, 1, 2, 0, hxyz, htr, ?_, ?_, ?_,
    arc_oL_of_pow_one x (by omega) hx3 1 3 (by decide),
    arc_oL_of_pow_one x (by omega) hx3 2 3 (by decide), hns,
    by decide, arc_oL_of_pow_one y (by omega) hy7 1 7 (by decide), ⟨6, by decide⟩,
    by decide, by decide, arc_oL_of_pow_one z (by omega) hz6 0 3 (by decide)⟩
  · simpa using hfx
  · simpa using hfy
  · simpa using hfz

/-- Concrete `Fin 7` base `({4, 2, 1}, {7}, {3, 2, 2})` with `HasR2PPQ`. -/
private lemma arc_base_fin7_c3_ppq : HasR2PPQ 7 4 2 3 2 7 0 := by
  let x : Perm (Fin 7) :=
    ⟨![0, 2, 4, 6, 5, 1, 3], ![0, 5, 1, 6, 2, 4, 3], by decide, by decide⟩
  let y : Perm (Fin 7) :=
    ⟨![1, 2, 3, 4, 5, 6, 0], ![6, 0, 1, 2, 3, 4, 5], by decide, by decide⟩
  let z : Perm (Fin 7) :=
    ⟨![6, 4, 0, 5, 1, 3, 2], ![2, 4, 6, 5, 1, 3, 0], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
    fin_cases v
    · exact ⟨[], by decide⟩
    · exact ⟨[true], by decide⟩
    · exact ⟨[true, true], by decide⟩
    · exact ⟨[true, true, true], by decide⟩
    · exact ⟨[true, true, true, true], by decide⟩
    · exact ⟨[true, true, true, true, true], by decide⟩
    · exact ⟨[true, true, true, true, true, true], by decide⟩)
  have hx4 : x ^ 4 = 1 := by decide
  have hy7 : y ^ 7 = 1 := by decide
  have hz6 : z ^ 6 = 1 := by decide
  have hfx : fullCycleType x = {4, 2, 1} := arc_fullCycleType_of_pow_one x (by omega) hx4 _ (by decide)
  have hfy : fullCycleType y = {7} := arc_fullCycleType_of_pow_one y (by omega) hy7 _ (by decide)
  have hfz : fullCycleType z = {3, 2, 2} := arc_fullCycleType_of_pow_one z (by omega) hz6 _ (by decide)
  have hns : ¬ x.SameCycle 1 3 := by
    intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
    have : x ^ k = x ^ (k % 4) := by
      conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hx4, one_pow, one_mul]
    rw [this] at hk
    have hno : ∀ j : Fin 4, (x ^ (j : ℕ)) 1 ≠ 3 := by decide
    exact hno ⟨k % 4, Nat.mod_lt _ (by omega)⟩ hk
  refine ⟨x, y, z, 1, 2, 3, 0, hxyz, htr, ?_, ?_, ?_,
    arc_oL_of_pow_one x (by omega) hx4 1 4 (by decide), ⟨1, by decide⟩,
    arc_oL_of_pow_one x (by omega) hx4 3 2 (by decide), hns,
    by decide, by decide, by decide,
    arc_oL_of_pow_one y (by omega) hy7 1 7 (by decide), ⟨6, by decide⟩,
    by decide, by decide, by decide,
    arc_oL_of_pow_one z (by omega) hz6 0 3 (by decide)⟩
  · simpa using hfx
  · simpa using hfy
  · simpa using hfz

/-- Helper for `arc_solve_both_c2k` when `5 ≤ c0`. -/
private lemma arc_solve_both_c2k_ge5 {d p q s b0 c0 j k : ℕ}
    (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hc5 : 5 ≤ c0) (hcb : c0 ≤ b0) (hc_odd : c0 % 2 = 1) (hb_odd : b0 % 2 = 1)
    (hj2 : 2 ≤ j) (hbd : b0 + 2 * j = d) (hcd : c0 + 2 * k = d)
    (hrh : (j + 1) + (k + 1) = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b0 ::ₘ Multiset.replicate j 2 ∧
      fullCycleType z = c0 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hs_eq : d - p - q = s := by omega
  set tA := c0 - 5
  set tWA := (b0 - c0) / 2
  by_cases hdiff : p - q ≤ tWA
  · set tQ := (tWA + q - p) / 2
    set tP := tWA - tQ
    have h1 := arc_pq_opA_iter tA (by omega) arc_base_fin5_pq
    have h2 := arc_pq_opWA_P_iter tP (by omega) h1
    have h3 := arc_pq_opWA_Q_iter tQ (by omega) h2
    have h4 := arc_vsplit_2_PQ_iter j (by omega) h3
    have h5 : HasR2PQ d p q c0 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 5 + tA + 2 * tP + 2 * tQ + 2 * j = d := by omega
      have hp_eq : 2 + tP + j = p := by omega
      have hq_eq : 2 + tQ + j = q := by omega
      have hc_eq : 5 + tA = c0 := by omega
      have hk_eq : 0 + tP + tQ + j = k := by omega
      have hw_eq : 5 + tA + 2 * tP + 2 * tQ = b0 := by omega
      have h4' := hasR2PQ_cast hd_eq h4
      rw [hw_eq, hp_eq, hq_eq, hc_eq, hk_eq, add_zero] at h4'
      exact h4'
    simpa [hs_eq] using hasR2PQ_to_realizable h5
  · set tPP := (p - q - tWA - 2) / 2
    set tPQ := q - 2
    have h1 := arc_ppq_opA_iter tA (by omega) arc_base_fin7_c5_ppq
    have h2 := arc_ppq_opWA_P_iter tWA (by omega) h1
    have h3 := arc_vsplit_2_PP_iter tPP (by omega) h2
    have h4 := arc_vsplit_2_PQ_iter tPQ (by omega) (hasR2PPQ_to_pq h3)
    have h5 : HasR2PQ d p q c0 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 7 + tA + 2 * tWA + 2 * tPP + 2 * tPQ = d := by omega
      have hp_eq : 4 + tWA + 2 * tPP + tPQ = p := by omega
      have hq_eq : 2 + tPQ = q := by omega
      have hc_eq : 5 + tA = c0 := by omega
      have hk_eq : 1 + tWA + tPP + tPQ = k := by omega
      have hw_eq : 5 + tA + 2 * tWA = b0 := by omega
      have hbr_eq : Multiset.replicate tPQ 2 + (Multiset.replicate tPP 2 + {2}) =
          Multiset.replicate j 2 := by
        have hj_eq : tPQ + tPP + 1 = j := by omega
        rw [← hj_eq, Multiset.replicate_add, Multiset.replicate_add]
        simp only [Multiset.replicate_one]; abel
      have h4' := hasR2PQ_cast hd_eq h4
      rw [hw_eq, hp_eq, hq_eq, hc_eq, hk_eq, hbr_eq] at h4'
      exact h4'
    simpa [hs_eq] using hasR2PQ_to_realizable h5

/-- Helper for `arc_solve_both_c2k` when `c0 = 3`. -/
private lemma arc_solve_both_c2k_c3 {d p q s b0 j k : ℕ}
    (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hb_odd : b0 % 2 = 1) (hj2 : 2 ≤ j) (hbd : b0 + 2 * j = d) (hcd : 3 + 2 * k = d)
    (hrh : (j + 1) + (k + 1) = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b0 ::ₘ Multiset.replicate j 2 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hs_eq : d - p - q = s := by omega
  set tWA := s - 1
  by_cases hdiff : p - q ≤ tWA
  · set tQ := (tWA + q - p) / 2
    set tP := tWA - tQ
    have h1 := arc_pq_opWA_P_iter tP (by omega) arc_base_fin7_c3_pq
    have h2 := arc_pq_opWA_Q_iter tQ (by omega) h1
    have h3 := arc_vsplit_2_PQ_iter j (by omega) h2
    have h4 : HasR2PQ d p q 3 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 7 + 2 * tP + 2 * tQ + 2 * j = d := by omega
      have hp_eq : 3 + tP + j = p := by omega
      have hq_eq : 3 + tQ + j = q := by omega
      have hk_eq : 2 + tP + tQ + j = k := by omega
      have hw_eq : 7 + 2 * tP + 2 * tQ = b0 := by omega
      have h3' := hasR2PQ_cast hd_eq h3
      rw [hw_eq, hp_eq, hq_eq, hk_eq, add_zero] at h3'
      exact h3'
    simpa [hs_eq] using hasR2PQ_to_realizable h4
  · set tPP := (p - q - tWA - 2) / 2
    set tPQ := q - 2
    have h1 := arc_ppq_opWA_P_iter tWA (by omega) arc_base_fin7_c3_ppq
    have h2 := arc_vsplit_2_PP_iter tPP (by omega) h1
    have h3 := arc_vsplit_2_PQ_iter tPQ (by omega) (hasR2PPQ_to_pq h2)
    have h4 : HasR2PQ d p q 3 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 7 + 2 * tWA + 2 * tPP + 2 * tPQ = d := by omega
      have hp_eq : 4 + tWA + 2 * tPP + tPQ = p := by omega
      have hq_eq : 2 + tPQ = q := by omega
      have hk_eq : 2 + tWA + tPP + tPQ = k := by omega
      have hw_eq : 7 + 2 * tWA = b0 := by omega
      have hbr_eq : Multiset.replicate tPQ 2 + (Multiset.replicate tPP 2 + 0) =
          Multiset.replicate j 2 := by
        have hj_eq : tPQ + tPP = j := by omega
        rw [add_zero, ← Multiset.replicate_add, hj_eq]
      have h3' := hasR2PQ_cast hd_eq h3
      rw [hw_eq, hp_eq, hq_eq, hk_eq, hbr_eq] at h3'
      exact h3'
    simpa [hs_eq] using hasR2PQ_to_realizable h4

/-- Complete analytical solver for genus-1 `H3` when BOTH `b = (b0, 2^j)` and `c = (c0, 2^k)`
    (`c0 ≤ b0`, `3 ≤ c0`, `Odd c0`, `Odd b0`, `2 ≤ j`, `3 ≤ q ≤ p`, `1 ≤ s`). -/
private lemma arc_solve_both_c2k {d p q s b0 c0 j k : ℕ}
    (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hc3 : 3 ≤ c0) (hcb : c0 ≤ b0) (hc_odd : c0 % 2 = 1) (hb_odd : b0 % 2 = 1)
    (hj2 : 2 ≤ j) (hbd : b0 + 2 * j = d) (hcd : c0 + 2 * k = d)
    (hrh : (j + 1) + (k + 1) = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b0 ::ₘ Multiset.replicate j 2 ∧
      fullCycleType z = c0 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hc5 : 5 ≤ c0
  · exact arc_solve_both_c2k_ge5 hq3 hqp hs1 hpqs hc5 hcb hc_odd hb_odd hj2 hbd hcd hrh
  · have hc3_eq : c0 = 3 := by omega
    subst hc3_eq
    exact arc_solve_both_c2k_c3 hq3 hqp hs1 hpqs hb_odd hj2 hbd hcd hrh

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

/-- Genus-0 block `M_m = ((1^m), (m), (m))` for `m ≥ 2` (`r₁ = 1, r₂ = 1`). -/
private lemma block_Mm {m : ℕ} (hm : 2 ≤ m) :
    ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = 1 ::ₘ 1 ::ₘ Multiset.replicate (m - 1 - 1) 1 ∧
      fullCycleType y₀ = {m} ∧ fullCycleType z₀ = {m} ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = 1 ∧ oL x₀ (y₀ a₀) = 1 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀) := by
  have : NeZero m := ⟨by omega⟩
  let y₀ : Perm (Fin m) :=
    ⟨fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
     fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩,
     fun i => Fin.ext (by
       dsimp only
       by_cases hi : i.val + 1 < m
       · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + m - 1 = i.val + m by omega,
           Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
       · have h1 : i.val + 1 = m := by omega
         rw [h1, Nat.mod_self, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega),
     fun i => Fin.ext (by
       dsimp only
       by_cases hi : i.val = 0
       · rw [hi, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (show m - 1 < m by omega),
           show m - 1 + 1 = m by omega, Nat.mod_self]
       · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
           Nat.mod_eq_of_lt (show i.val - 1 < m by omega), show i.val - 1 + 1 = i.val by omega,
           Nat.mod_eq_of_lt i.isLt])⟩
  have hy_pow : ∀ k : ℕ, (y₀ ^ k) 0 = ⟨k % m, Nat.mod_lt _ (by omega)⟩ := by
    intro k; induction k with
    | zero => exact Fin.ext (by simp)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      exact Fin.ext (by simp [y₀, Nat.add_mod])
  have hy_tr : Transitive (1 : Perm (Fin m)) y₀ y₀⁻¹ := by
    rw [transitive_iff_xy (by simp)]
    intro i j
    have h0 : ∀ v : Fin m, ∃ k : ℕ, (y₀ ^ k) 0 = v := fun v =>
      ⟨v.val, by rw [hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
    rcases h0 i with ⟨k1, hk1⟩
    rcases h0 j with ⟨k2, hk2⟩
    refine ⟨y₀ ^ (k2 : ℤ) * (y₀ ^ (k1 : ℤ))⁻¹,
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.inv_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)), ?_⟩
    simp only [Perm.mul_apply, zpow_natCast]
    rw [← hk1, perm_inv_apply, hk2]
  have hy_orb : orbSet y₀ 0 = Finset.univ := by
    refine Finset.ext fun v => ?_
    simp only [mem_orbSet, Finset.mem_univ, iff_true]
    exact ⟨(v.val : ℤ), by rw [zpow_natCast, hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
  have hy_oL : oL y₀ 0 = m := by rw [oL, hy_orb, Finset.card_univ, Fintype.card_fin]
  have hfy : fullCycleType y₀ = {m} := by
    rw [arc_fullCycleType_eq_image]
    have himg : Finset.univ.image (orbSet y₀) = {Finset.univ} := by
      refine Finset.ext fun S => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        have hsc : y₀.SameCycle 0 a := mem_orbSet.mp (hy_orb ▸ Finset.mem_univ a)
        rw [← orbSet_eq_of_sameCycle hsc, hy_orb]
      · rintro rfl; exact ⟨0, hy_orb⟩
    rw [himg]; simp [Fintype.card_fin]
  have hfx : fullCycleType (1 : Perm (Fin m)) = 1 ::ₘ 1 ::ₘ Multiset.replicate (m - 1 - 1) 1 := by
    rw [arc_fullCycleType_eq_image]
    have himg : Finset.univ.image (orbSet (1 : Perm (Fin m))) =
        Finset.univ.image (fun a : Fin m => ({a} : Finset (Fin m))) := by
      congr 1; funext a; exact orbSet_eq_singleton rfl
    rw [himg, Finset.image_val_of_injOn (fun a _ b _ h => Finset.singleton_injective h)]
    have hmap : Multiset.map Finset.card (Multiset.map (fun a : Fin m => ({a} : Finset (Fin m))) Finset.univ.val) =
        Multiset.replicate m 1 := by
      rw [Multiset.map_map]
      simp only [Function.comp_apply, Finset.card_singleton, Multiset.map_const']
      change Multiset.replicate (Finset.univ : Finset (Fin m)).card 1 = Multiset.replicate m 1
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hmap, show Multiset.replicate m 1 = Multiset.replicate (1 + (1 + (m - 1 - 1))) 1 by congr 1; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, Multiset.singleton_add]
  have hy0_ne : y₀ 0 ≠ 0 := by
    intro h; have := congrArg Fin.val h
    simp only [y₀, Equiv.coe_fn_mk, Fin.val_zero, zero_add] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  exact ⟨1, y₀, y₀⁻¹, 0, by simp, hy_tr, hfx, hfy, by rw [fullCycleType_inv, hfy],
    hy0_ne, (oL_eq_one_iff _ _).mpr rfl, (oL_eq_one_iff _ _).mpr rfl,
    arc_not_sameCycle_of_fix rfl hy0_ne.symm⟩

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

/-- Genus-0 block `M_{o₁, o₂} = ((r+1, 1^(r-1)), (o₁, o₂), (2^r))` for odd `o₁, o₂ ≥ 3`,
    `o₁ + o₂ = 2 * r` (`r₁ = r + 1, r₂ = 1`). -/
private lemma block_Mo1o2 {o₁ o₂ r : ℕ} (ho1 : 3 ≤ o₁) (ho2 : 3 ≤ o₂)
    (hodd1 : o₁ % 2 = 1) (hsum : o₁ + o₂ = 2 * r) :
    ∃ (x₀ y₀ z₀ : Perm (Fin (2 * r))) (a₀ : Fin (2 * r)),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = (r + 1) ::ₘ 1 ::ₘ Multiset.replicate (2 * r - (r + 1) - 1) 1 ∧
      fullCycleType y₀ = {o₁, o₂} ∧ fullCycleType z₀ = Multiset.replicate r 2 ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r + 1 ∧ oL x₀ (y₀ a₀) = 1 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀) := by
  have hr3 : 3 ≤ r := by omega
  have hgcd : (({o₂} : Multiset ℕ) + Multiset.replicate (r - 1) 2).gcd = 1 := by
    apply Nat.eq_one_of_dvd_one
    have h1 : (({o₂} : Multiset ℕ) + Multiset.replicate (r - 1) 2).gcd ∣ o₂ :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self o₂)))
    have h2 : (({o₂} : Multiset ℕ) + Multiset.replicate (r - 1) 2).gcd ∣ 2 :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    have hodd2 : o₂ % 2 = 1 := by omega
    have hcop : Nat.Coprime o₂ 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd2)
    have hd := Nat.dvd_gcd h1 h2; rwa [hcop.gcd_eq_one] at hd
  have hR1 := hasR1Edge_h0_of_h3_ne (d := 2 * r) (w := o₁) (v := 2)
    (br := {o₂}) (cr := Multiset.replicate (r - 1) 2)
    (by omega) (by omega) (by omega)
    (fun x hx => by simp only [Multiset.mem_singleton] at hx; omega)
    (fun y hy => by rcases Multiset.mem_replicate.mp hy with ⟨_, rfl⟩; omega)
    (by simp; omega)
    (by simp [Multiset.sum_replicate]; omega)
    (by rw [hgcd]; simp [Multiset.sum_replicate]; omega)
  rcases hR1 with ⟨x₀, y₀, z₀, _, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, _, _⟩
  have hcard_eq : ({o₂} : Multiset ℕ).card + (Multiset.replicate (r - 1) 2).card + 1 = r + 1 := by
    simp; omega
  rw [hcard_eq] at hfx₀
  have hfx₀' : fullCycleType x₀ = (r + 1) ::ₘ 1 ::ₘ Multiset.replicate (2 * r - (r + 1) - 1) 1 := by
    rw [hfx₀, show Multiset.replicate (2 * r - (r + 1)) 1 = Multiset.replicate (1 + (2 * r - (r + 1) - 1)) 1 by congr 1; omega,
      Multiset.replicate_add, Multiset.replicate_one, Multiset.singleton_add]
  have hfz₀' : fullCycleType z₀ = Multiset.replicate r 2 := by
    rw [hfz₀, show Multiset.replicate r 2 = Multiset.replicate (1 + (r - 1)) 2 by congr 1; omega,
      Multiset.replicate_add, Multiset.replicate_one, Multiset.singleton_add]
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₀ ▸ Multiset.mem_cons_self (r + 1) _) with ⟨g, hg⟩
  -- Pick a₀ on orbSet x₀ g whose y₀-image leaves orbSet x₀ g (must exist by Transitive x₀ y₀ z₀)
  have hex : ∃ a₀ : Fin (2 * r), x₀.SameCycle g a₀ ∧ ¬ x₀.SameCycle g (y₀ a₀) := by
    by_contra hno
    push Not at hno
    -- Then orbSet x₀ g is invariant under both x₀ and y₀, contradicting Transitive x₀ y₀ z₀!
    have hinv_y : ∀ w : Fin (2 * r), x₀.SameCycle g w → x₀.SameCycle g (y₀ w) := hno
    have hinv_yinv : ∀ w : Fin (2 * r), x₀.SameCycle g w → x₀.SameCycle g (y₀⁻¹ w) := by
      intro w hw
      have hcard_eq' : (orbSet x₀ g).card = ((orbSet x₀ g).image y₀).card :=
        (Finset.card_image_of_injective _ y₀.injective).symm
      have hsub : (orbSet x₀ g).image y₀ ⊆ orbSet x₀ g := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        exact mem_orbSet.mpr (hinv_y u (mem_orbSet.mp hu))
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq')
      have hmem : w ∈ (orbSet x₀ g).image y₀ := heq.symm ▸ mem_orbSet.mpr hw
      rcases Finset.mem_image.mp hmem with ⟨u, hu, huy⟩
      have : y₀⁻¹ w = u := by rw [← huy, perm_inv_apply]
      rw [this]; exact mem_orbSet.mp hu
    have hfix_sub : ∀ h ∈ Subgroup.closure ({x₀, y₀} : Set (Perm (Fin (2 * r)))),
        ∀ w : Fin (2 * r), x₀.SameCycle g w → x₀.SameCycle g (h w) := by
      intro h hh
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
      · intro s hs w hw; rcases hs with hs | hs
        · rw [hs]; exact hw.trans ⟨1, by simp⟩
        · rw [hs]; exact hinv_y w hw
      · intro w hw; exact hw
      · intro g1 g2 _ _ ih1 ih2 w hw; exact ih1 (g2 w) (ih2 w hw)
      · intro g1 _ ih w hw
        have hsub : (orbSet x₀ g).image g1 ⊆ orbSet x₀ g := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          exact mem_orbSet.mpr (ih u (mem_orbSet.mp hu))
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ g1.injective])
        rcases Finset.mem_image.mp (heq.symm ▸ mem_orbSet.mpr hw) with ⟨u, hu, rfl⟩
        rw [perm_inv_apply]; exact mem_orbSet.mp hu
    -- Since r + 1 < 2 * r, there is a vertex outside orbSet x₀ g!
    have hlt : (orbSet x₀ g).card < Fintype.card (Fin (2 * r)) := by
      rw [← oL, hg, Fintype.card_fin]; omega
    have hne_univ : orbSet x₀ g ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
    have hex_v : ∃ v : Fin (2 * r), v ∉ orbSet x₀ g := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex_v with ⟨v, hv⟩
    rw [transitive_iff_xy hxyz₀] at htr₀
    rcases htr₀ g v with ⟨h, hh, rfl⟩
    exact hv (mem_orbSet.mpr (hfix_sub h hh g (Perm.SameCycle.refl x₀ g)))
  rcases hex with ⟨a₀, ha1, ha2⟩
  have hoL_a0 : oL x₀ a₀ = r + 1 := (oL_of_sameCycle ha1).symm.trans hg
  have hoL_ya0 : oL x₀ (y₀ a₀) = 1 := by
    have hmem := oL_mem_fullCycleType x₀ (y₀ a₀)
    rw [hfx₀, Multiset.mem_cons, Multiset.mem_replicate] at hmem
    rcases hmem with heq | ⟨_, heq⟩
    · -- Only one (r+1)-cycle exists! Count of (r+1) is 1, so any vertex with oL = r+1 is in orbSet x₀ g!
      exfalso
      have hcnt : (fullCycleType x₀).count (r + 1) = 1 := by
        rw [hfx₀, Multiset.count_cons_self, Multiset.count_replicate, if_neg (by omega)]
      have hmul := mul_count_fullCycleType x₀ (r + 1)
      rw [hcnt, mul_one] at hmul
      have hsub : orbSet x₀ g ⊆ Finset.univ.filter (fun u => oL x₀ u = r + 1) := by
        intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (oL_of_sameCycle (mem_orbSet.mp hu)).symm.trans hg
      have heq_f := Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [← hmul, ← oL, hg]))
      have : y₀ a₀ ∈ orbSet x₀ g := heq_f ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      exact ha2 (mem_orbSet.mp this)
    · exact heq
  exact ⟨x₀, y₀, z₀, a₀, hxyz₀, htr₀, hfx₀', by simpa using hfy₀, hfz₀',
    fun heq => ha2 (heq.symm ▸ ha1), hoL_a0, hoL_ya0, fun hc => ha2 (ha1.trans hc)⟩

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
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    let x : Perm (Fin 10) := ⟨![9, 4, 5, 7, 8, 0, 1, 3, 2, 6], ![5, 6, 8, 7, 1, 2, 9, 3, 4, 0], by decide, by decide⟩
    let y : Perm (Fin 10) := ⟨![1, 2, 3, 0, 5, 6, 4, 8, 9, 7], ![3, 0, 1, 2, 6, 4, 5, 9, 7, 8], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![4, 5, 7, 9, 0, 1, 8, 2, 6, 3], ![4, 5, 7, 9, 0, 1, 8, 2, 6, 3], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 9, 6, 1, 4, 8, 2, 5], [3, 7]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6], [7, 8, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 5], [2, 7], [3, 9], [6, 8]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 8 ::ₘ 2 ::ₘ Multiset.replicate (10 - 8 - 2) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![4] : Multiset ℕ) + {3, 3} := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 5 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 8 := hcx.2.1 [0, 9, 6, 1, 4, 8, 2, 5] (by decide) 0 (by decide)
    have hg2 : oL x 3 = 2 := hcx.2.1 [3, 7] (by decide) 3 (by decide)
    have hns : ¬ x.SameCycle 0 3 := hcx.2.2.2 [0, 9, 6, 1, 4, 8, 2, 5] [3, 7] (by decide) (by decide) (by decide) 0 3 (by decide) (by decide)
    refine ⟨x, y, z, 0, 3, ![0], ![0], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 9, 6, 1, 4, 8, 2, 5] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [0, 9, 6, 1, 4, 8, 2, 5] (by decide) 0 (y 0) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨2, by decide, hcx.2.2.1 [0, 9, 6, 1, 4, 8, 2, 5] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [3, 7] (by decide) 3 (y 2) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3] (by decide) 0 (by decide), hcx.2.2.1 [0, 9, 6, 1, 4, 8, 2, 5] (by decide) 0 (y 0) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro h; exact Bool.noConfusion h
  ·
    let x : Perm (Fin 10) := ⟨![8, 4, 7, 5, 9, 0, 2, 6, 1, 3], ![5, 8, 6, 9, 1, 3, 7, 2, 0, 4], by decide, by decide⟩
    let y : Perm (Fin 10) := ⟨![1, 2, 3, 0, 5, 6, 4, 8, 9, 7], ![3, 0, 1, 2, 6, 4, 5, 9, 7, 8], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![4, 7, 5, 8, 0, 2, 9, 1, 3, 6], ![4, 7, 5, 8, 0, 2, 9, 1, 3, 6], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[false, true, true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 8, 1, 4, 9, 3, 5], [2, 7, 6]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6], [7, 8, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 7], [2, 5], [3, 8], [6, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 7 ::ₘ 3 ::ₘ Multiset.replicate (10 - 7 - 3) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![4] : Multiset ℕ) + {3, 3} := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 5 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 7 := hcx.2.1 [0, 8, 1, 4, 9, 3, 5] (by decide) 0 (by decide)
    have hg2 : oL x 2 = 3 := hcx.2.1 [2, 7, 6] (by decide) 2 (by decide)
    have hns : ¬ x.SameCycle 0 2 := hcx.2.2.2 [0, 8, 1, 4, 9, 3, 5] [2, 7, 6] (by decide) (by decide) (by decide) 0 2 (by decide) (by decide)
    refine ⟨x, y, z, 0, 2, ![0], ![1], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 8, 1, 4, 9, 3, 5] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [0, 8, 1, 4, 9, 3, 5] (by decide) 0 (y 0) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨1, by decide, hcx.2.2.1 [0, 8, 1, 4, 9, 3, 5] (by decide) 0 1 (by decide) (by decide), hcx.2.2.1 [2, 7, 6] (by decide) 2 (y 1) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3] (by decide) 0 (by decide), hcx.2.2.1 [0, 8, 1, 4, 9, 3, 5] (by decide) 0 (y 0) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3] (by decide) 0 1 (by decide) (by decide), hcx.2.2.1 [2, 7, 6] (by decide) 2 (y 1) (by decide) (by decide)⟩
  ·
    let x : Perm (Fin 10) := ⟨![8, 4, 5, 7, 9, 0, 1, 6, 2, 3], ![5, 6, 8, 9, 1, 2, 7, 3, 0, 4], by decide, by decide⟩
    let y : Perm (Fin 10) := ⟨![1, 2, 3, 0, 5, 6, 4, 8, 9, 7], ![3, 0, 1, 2, 6, 4, 5, 9, 7, 8], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![4, 5, 7, 8, 0, 1, 9, 2, 3, 6], ![4, 5, 7, 8, 0, 1, 9, 2, 3, 6], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[false, false, false], by decide⟩
      · exact ⟨[true, false, false, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[1, 4, 9, 3, 7, 6], [0, 8, 2, 5]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6], [7, 8, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 4], [1, 5], [2, 7], [3, 8], [6, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 6 ::ₘ 4 ::ₘ Multiset.replicate (10 - 6 - 4) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![4] : Multiset ℕ) + {3, 3} := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 5 2 := by rw [hcz.1]; decide
    have hg1 : oL x 1 = 6 := hcx.2.1 [1, 4, 9, 3, 7, 6] (by decide) 1 (by decide)
    have hg2 : oL x 0 = 4 := hcx.2.1 [0, 8, 2, 5] (by decide) 0 (by decide)
    have hns : ¬ x.SameCycle 1 0 := hcx.2.2.2 [1, 4, 9, 3, 7, 6] [0, 8, 2, 5] (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
    refine ⟨x, y, z, 1, 0, ![0], ![1], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨6, by decide, hcx.2.2.1 [1, 4, 9, 3, 7, 6] (by decide) 1 6 (by decide) (by decide), hcx.2.2.1 [1, 4, 9, 3, 7, 6] (by decide) 1 (y 6) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨1, by decide, hcx.2.2.1 [1, 4, 9, 3, 7, 6] (by decide) 1 1 (by decide) (by decide), hcx.2.2.1 [0, 8, 2, 5] (by decide) 0 (y 1) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3] (by decide) 0 (by decide), hcx.2.2.1 [1, 4, 9, 3, 7, 6] (by decide) 1 (y 0) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3] (by decide) 0 1 (by decide) (by decide), hcx.2.2.1 [0, 8, 2, 5] (by decide) 0 (y 1) (by decide) (by decide)⟩
  ·
    let x : Perm (Fin 10) := ⟨![7, 2, 4, 0, 9, 1, 8, 6, 3, 5], ![3, 5, 1, 8, 2, 9, 7, 0, 6, 4], by decide, by decide⟩
    let y : Perm (Fin 10) := ⟨![1, 2, 3, 0, 5, 6, 4, 8, 9, 7], ![3, 0, 1, 2, 6, 4, 5, 9, 7, 8], by decide, by decide⟩
    let z : Perm (Fin 10) := ⟨![2, 4, 0, 7, 1, 8, 9, 3, 5, 6], ![2, 4, 0, 7, 1, 8, 9, 3, 5, 6], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[true, true, false, false], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 7, 6, 8, 3], [1, 2, 4, 9, 5]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2, 3], [4, 5, 6], [7, 8, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 2], [1, 4], [3, 7], [5, 8], [6, 9]] : List (List (Fin 10))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 5 ::ₘ 5 ::ₘ Multiset.replicate (10 - 5 - 5) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![4] : Multiset ℕ) + {3, 3} := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 5 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 5 := hcx.2.1 [0, 7, 6, 8, 3] (by decide) 0 (by decide)
    have hg2 : oL x 1 = 5 := hcx.2.1 [1, 2, 4, 9, 5] (by decide) 1 (by decide)
    have hns : ¬ x.SameCycle 0 1 := hcx.2.2.2 [0, 7, 6, 8, 3] [1, 2, 4, 9, 5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
    refine ⟨x, y, z, 0, 1, ![2], ![0], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨3, by decide, hcx.2.2.1 [0, 7, 6, 8, 3] (by decide) 0 3 (by decide) (by decide), hcx.2.2.1 [0, 7, 6, 8, 3] (by decide) 0 (y 3) (by decide) (by decide)⟩, fun _ => ⟨1, by decide, hcx.2.2.1 [1, 2, 4, 9, 5] (by decide) 1 1 (by decide) (by decide), hcx.2.2.1 [1, 2, 4, 9, 5] (by decide) 1 (y 1) (by decide) (by decide)⟩, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 7, 6, 8, 3] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [1, 2, 4, 9, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2, 3] (by decide) 2 (by decide), hcx.2.2.1 [0, 7, 6, 8, 3] (by decide) 0 (y 2) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2, 3] (by decide) 2 0 (by decide) (by decide), hcx.2.2.1 [1, 2, 4, 9, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩

private lemma s0_family_3333 :
    HasR2Seed 4 12 10 2 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true false ∧
    HasR2Seed 4 12 9 3 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true false ∧
    HasR2Seed 4 12 8 4 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true true ∧
    HasR2Seed 4 12 6 6 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true true true true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    let x : Perm (Fin 12) := ⟨![6, 3, 5, 1, 0, 9, 11, 2, 10, 8, 4, 7], ![4, 3, 7, 1, 10, 2, 0, 11, 9, 5, 8, 6], by decide, by decide⟩
    let y : Perm (Fin 12) := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 5, 6, 0, 9, 1, 2, 10, 11, 4, 7, 8], ![3, 5, 6, 0, 9, 1, 2, 10, 11, 4, 7, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[false, true, true], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[true, true, false, false], by decide⟩
      · exact ⟨[false, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 6, 11, 7, 2, 5, 9, 8, 10, 4], [1, 3]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 5], [2, 6], [4, 9], [7, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 10 ::ₘ 2 ::ₘ Multiset.replicate (12 - 10 - 2) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 6 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 10 := hcx.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 (by decide)
    have hg2 : oL x 1 = 2 := hcx.2.1 [1, 3] (by decide) 1 (by decide)
    have hns : ¬ x.SameCycle 0 1 := hcx.2.2.2 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] [1, 3] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
    refine ⟨x, y, z, 0, 1, ![1, 3, 6, 9], ![1, 3, 6, 9], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨2, by decide, hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 (y 2) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [1, 3] (by decide) 1 (y 0) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2] (by decide) 1 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 (y 1) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [3, 4, 5] (by decide) 3 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 (y 3) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [6, 7, 8] (by decide) 6 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 (y 6) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [9, 10, 11] (by decide) 9 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 5, 9, 8, 10, 4] (by decide) 0 (y 9) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) 1 3 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [6, 7, 8] (by decide) (by decide) (by decide) 1 6 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [9, 10, 11] (by decide) (by decide) (by decide) 1 9 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [0, 1, 2] (by decide) (by decide) (by decide) 3 1 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [3, 4, 5] [6, 7, 8] (by decide) (by decide) (by decide) 3 6 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [9, 10, 11] (by decide) (by decide) (by decide) 3 9 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [0, 1, 2] (by decide) (by decide) (by decide) 6 1 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [3, 4, 5] (by decide) (by decide) (by decide) 6 3 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [6, 7, 8] [9, 10, 11] (by decide) (by decide) (by decide) 6 9 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [0, 1, 2] (by decide) (by decide) (by decide) 9 1 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [3, 4, 5] (by decide) (by decide) (by decide) 9 3 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [6, 7, 8] (by decide) (by decide) (by decide) 9 6 (by decide) (by decide)
      · exact absurd rfl hij
    · intro h; exact Bool.noConfusion h
  ·
    let x : Perm (Fin 12) := ⟨![9, 3, 6, 11, 0, 7, 10, 1, 4, 5, 2, 8], ![4, 7, 10, 1, 8, 9, 2, 5, 11, 0, 6, 3], by decide, by decide⟩
    let y : Perm (Fin 12) := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], ![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[false, true, true], by decide⟩
      · exact ⟨[false, false, false], by decide⟩
      · exact ⟨[true, false, false, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 9, 5, 7, 1, 3, 11, 8, 4], [2, 6, 10]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 6], [2, 9], [4, 7], [5, 11], [8, 10]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 9 ::ₘ 3 ::ₘ Multiset.replicate (12 - 9 - 3) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 6 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 9 := hcx.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 (by decide)
    have hg2 : oL x 2 = 3 := hcx.2.1 [2, 6, 10] (by decide) 2 (by decide)
    have hns : ¬ x.SameCycle 0 2 := hcx.2.2.2 [0, 9, 5, 7, 1, 3, 11, 8, 4] [2, 6, 10] (by decide) (by decide) (by decide) 0 2 (by decide) (by decide)
    refine ⟨x, y, z, 0, 2, ![0, 3, 6, 10], ![0, 3, 6, 10], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 (y 0) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨1, by decide, hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 1 (by decide) (by decide), hcx.2.2.1 [2, 6, 10] (by decide) 2 (y 1) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2] (by decide) 0 (by decide), hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 (y 0) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [3, 4, 5] (by decide) 3 (by decide), hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 (y 3) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [6, 7, 8] (by decide) 6 (by decide), hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 (y 6) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [9, 10, 11] (by decide) 10 (by decide), hcx.2.2.1 [0, 9, 5, 7, 1, 3, 11, 8, 4] (by decide) 0 (y 10) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) 0 3 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [6, 7, 8] (by decide) (by decide) (by decide) 0 6 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [9, 10, 11] (by decide) (by decide) (by decide) 0 10 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [0, 1, 2] (by decide) (by decide) (by decide) 3 0 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [3, 4, 5] [6, 7, 8] (by decide) (by decide) (by decide) 3 6 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [9, 10, 11] (by decide) (by decide) (by decide) 3 10 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [0, 1, 2] (by decide) (by decide) (by decide) 6 0 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [3, 4, 5] (by decide) (by decide) (by decide) 6 3 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [6, 7, 8] [9, 10, 11] (by decide) (by decide) (by decide) 6 10 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [0, 1, 2] (by decide) (by decide) (by decide) 10 0 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [3, 4, 5] (by decide) (by decide) (by decide) 10 3 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [6, 7, 8] (by decide) (by decide) (by decide) 10 6 (by decide) (by decide)
      · exact absurd rfl hij
    · intro h; exact Bool.noConfusion h
  ·
    let x : Perm (Fin 12) := ⟨![9, 3, 6, 10, 0, 7, 11, 1, 4, 8, 2, 5], ![4, 7, 10, 1, 8, 11, 2, 5, 9, 0, 3, 6], by decide, by decide⟩
    let y : Perm (Fin 12) := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 6, 9, 0, 7, 10, 1, 4, 11, 2, 5, 8], ![3, 6, 9, 0, 7, 10, 1, 4, 11, 2, 5, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[false, false, false], by decide⟩
      · exact ⟨[true, false, false, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[true, true, false, false], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[1, 3, 10, 2, 6, 11, 5, 7], [0, 9, 8, 4]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 6], [2, 9], [4, 7], [5, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 8 ::ₘ 4 ::ₘ Multiset.replicate (12 - 8 - 4) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 6 2 := by rw [hcz.1]; decide
    have hg1 : oL x 1 = 8 := hcx.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 (by decide)
    have hg2 : oL x 0 = 4 := hcx.2.1 [0, 9, 8, 4] (by decide) 0 (by decide)
    have hns : ¬ x.SameCycle 1 0 := hcx.2.2.2 [1, 3, 10, 2, 6, 11, 5, 7] [0, 9, 8, 4] (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
    refine ⟨x, y, z, 1, 0, ![0, 4, 6, 9], ![2, 3, 7, 11], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨1, by decide, hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 1 (by decide) (by decide), hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 (y 1) (by decide) (by decide)⟩, fun h => Bool.noConfusion h, fun _ => ⟨2, by decide, hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 2 (by decide) (by decide), hcx.2.2.1 [0, 9, 8, 4] (by decide) 0 (y 2) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2] (by decide) 0 (by decide), hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 (y 0) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [3, 4, 5] (by decide) 4 (by decide), hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 (y 4) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [6, 7, 8] (by decide) 6 (by decide), hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 (y 6) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [9, 10, 11] (by decide) 9 (by decide), hcx.2.2.1 [1, 3, 10, 2, 6, 11, 5, 7] (by decide) 1 (y 9) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) 0 4 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [6, 7, 8] (by decide) (by decide) (by decide) 0 6 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [9, 10, 11] (by decide) (by decide) (by decide) 0 9 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [0, 1, 2] (by decide) (by decide) (by decide) 4 0 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [3, 4, 5] [6, 7, 8] (by decide) (by decide) (by decide) 4 6 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [9, 10, 11] (by decide) (by decide) (by decide) 4 9 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [0, 1, 2] (by decide) (by decide) (by decide) 6 0 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [3, 4, 5] (by decide) (by decide) (by decide) 6 4 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [6, 7, 8] [9, 10, 11] (by decide) (by decide) (by decide) 6 9 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [0, 1, 2] (by decide) (by decide) (by decide) 9 0 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [3, 4, 5] (by decide) (by decide) (by decide) 9 4 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [6, 7, 8] (by decide) (by decide) (by decide) 9 6 (by decide) (by decide)
      · exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [0, 9, 8, 4] (by decide) 0 (y 2) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [3, 4, 5] (by decide) 4 3 (by decide) (by decide), hcx.2.2.1 [0, 9, 8, 4] (by decide) 0 (y 3) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [6, 7, 8] (by decide) 6 7 (by decide) (by decide), hcx.2.2.1 [0, 9, 8, 4] (by decide) 0 (y 7) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [9, 10, 11] (by decide) 9 11 (by decide) (by decide), hcx.2.2.1 [0, 9, 8, 4] (by decide) 0 (y 11) (by decide) (by decide)⟩
  ·
    let x : Perm (Fin 12) := ⟨![6, 3, 4, 9, 0, 1, 11, 2, 10, 8, 5, 7], ![4, 5, 7, 1, 2, 10, 0, 11, 9, 3, 8, 6], by decide, by decide⟩
    let y : Perm (Fin 12) := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8], ![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[true, true], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false, true], by decide⟩
      · exact ⟨[true, true, false, true], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[true, true, false], by decide⟩
      · exact ⟨[true, false, false], by decide⟩
      · exact ⟨[true, true, false, false], by decide⟩
      · exact ⟨[false, false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 6, 11, 7, 2, 4], [1, 3, 9, 8, 10, 5]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 4], [2, 6], [5, 9], [7, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hfx : fullCycleType x = 6 ::ₘ 6 ::ₘ Multiset.replicate (12 - 6 - 6) 1 := by
      rw [hcx.1]; decide
    have hfy : fullCycleType y = (List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
    have hfz : fullCycleType z = Multiset.replicate 6 2 := by rw [hcz.1]; decide
    have hg1 : oL x 0 = 6 := hcx.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 (by decide)
    have hg2 : oL x 1 = 6 := hcx.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (by decide)
    have hns : ¬ x.SameCycle 0 1 := hcx.2.2.2 [0, 6, 11, 7, 2, 4] [1, 3, 9, 8, 10, 5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
    refine ⟨x, y, z, 0, 1, ![1, 3, 6, 10], ![0, 4, 7, 9], hxyz, htr, hfx, hfy, hfz, hg1, hg2, hns, fun _ => ⟨2, by decide, hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 2 (by decide) (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 (y 2) (by decide) (by decide)⟩, fun _ => ⟨5, by decide, hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 5 (by decide) (by decide), hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (y 5) (by decide) (by decide)⟩, fun _ => ⟨0, by decide, hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 0 (by decide) (by decide), hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hcy.2.1 [0, 1, 2] (by decide) 1 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 (y 1) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [3, 4, 5] (by decide) 3 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 (y 3) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [6, 7, 8] (by decide) 6 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 (y 6) (by decide) (by decide)⟩
      · exact ⟨hcy.2.1 [9, 10, 11] (by decide) 10 (by decide), hcx.2.2.1 [0, 6, 11, 7, 2, 4] (by decide) 0 (y 10) (by decide) (by decide)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcy.2.2.2 [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) 1 3 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [6, 7, 8] (by decide) (by decide) (by decide) 1 6 (by decide) (by decide)
      · exact hcy.2.2.2 [0, 1, 2] [9, 10, 11] (by decide) (by decide) (by decide) 1 10 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [0, 1, 2] (by decide) (by decide) (by decide) 3 1 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [3, 4, 5] [6, 7, 8] (by decide) (by decide) (by decide) 3 6 (by decide) (by decide)
      · exact hcy.2.2.2 [3, 4, 5] [9, 10, 11] (by decide) (by decide) (by decide) 3 10 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [0, 1, 2] (by decide) (by decide) (by decide) 6 1 (by decide) (by decide)
      · exact hcy.2.2.2 [6, 7, 8] [3, 4, 5] (by decide) (by decide) (by decide) 6 3 (by decide) (by decide)
      · exact absurd rfl hij
      · exact hcy.2.2.2 [6, 7, 8] [9, 10, 11] (by decide) (by decide) (by decide) 6 10 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [0, 1, 2] (by decide) (by decide) (by decide) 10 1 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [3, 4, 5] (by decide) (by decide) (by decide) 10 3 (by decide) (by decide)
      · exact hcy.2.2.2 [9, 10, 11] [6, 7, 8] (by decide) (by decide) (by decide) 10 6 (by decide) (by decide)
      · exact absurd rfl hij
    · intro _ i; fin_cases i
      · exact ⟨hcy.2.2.1 [0, 1, 2] (by decide) 1 0 (by decide) (by decide), hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (y 0) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [3, 4, 5] (by decide) 3 4 (by decide) (by decide), hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (y 4) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [6, 7, 8] (by decide) 6 7 (by decide) (by decide), hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (y 7) (by decide) (by decide)⟩
      · exact ⟨hcy.2.2.1 [9, 10, 11] (by decide) 10 9 (by decide) (by decide), hcx.2.2.1 [1, 3, 9, 8, 10, 5] (by decide) 1 (y 9) (by decide) (by decide)⟩

/-- Peeling a list of even cycles `2 * m` (`m ≥ 1`) via `block_M2m` preserves full interval coverage `[2, cur - 2]`. -/
private lemma corners_peel_m2m_list (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) :
    ∀ {d cur k : ℕ} {b0 : Multiset ℕ},
    6 ≤ cur → cur ≤ d →
    (∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur - 2 → hqq = true) ∧
        HasR2Corners d (cur - q0) q0 b0 (Multiset.replicate k 2) hpp hqq true) →
    ∀ q : ℕ, 2 ≤ q → q ≤ cur + (ms.map (· + 1)).sum - 2 →
      ∃ hpp hqq : Bool, (q = 2 → hpp = true) ∧ (q = cur + (ms.map (· + 1)).sum - 2 → hqq = true) ∧
        HasR2Corners (d + 2 * ms.sum) (cur + (ms.map (· + 1)).sum - q) q
          (b0 + (ms.map (2 * ·) : Multiset ℕ)) (Multiset.replicate (k + ms.sum) 2) hpp hqq true := by
  induction ms with
  | nil =>
    intro d cur k b0 _ _ hbase q hq1 hq2
    simpa using hbase q hq1 hq2
  | cons m rest ih =>
    intro d cur k b0 hcur hcd hbase q hq1 hq2
    have hm1 : 1 ≤ m := hms m (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hms x (List.mem_cons_of_mem _ hx)
    have hstep : ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ cur + (m + 1) - 2 →
        ∃ hpp hqq : Bool, (q1 = 2 → hpp = true) ∧ (q1 = cur + (m + 1) - 2 → hqq = true) ∧
          HasR2Corners (d + 2 * m) (cur + (m + 1) - q1) q1
            (b0 + {2 * m}) (Multiset.replicate (k + m) 2) hpp hqq true := by
      intro q1 hq1a hq1b
      by_cases hlo : q1 = 2
      · subst hlo
        rcases hbase 2 (by omega) (by omega) with ⟨hpp, hqq, hpp_t, _, hb⟩
        have hpt := hpp_t rfl; subst hpt
        have hins := insert_block_yz_pp hb (block_M2m (m := m) (a := 1) le_rfl hm1)
        refine ⟨true, hqq, fun _ => rfl, fun h => by omega,
          hasR2Corners_cast rfl (by omega) rfl rfl (by rw [Multiset.replicate_add]) hins⟩
      · by_cases hhi : q1 = cur + (m + 1) - 2
        · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp, hqq, _, hqq_t, hb⟩
          have hqt := hqq_t rfl; subst hqt
          have hins := insert_block_yz_qq hb (block_M2m (m := m) (a := 1) le_rfl hm1)
          refine ⟨hpp, true, fun h => by omega, fun _ => rfl,
            hasR2Corners_cast rfl (by omega) (by omega) rfl (by rw [Multiset.replicate_add]) hins⟩
        · -- Interior: pick b_step ∈ [1, m] with q0 = q1 - b_step ∈ [2, cur - 2]
          set b_step := if q1 ≤ cur - 1 then 1 else q1 - (cur - 2)
          have hb1 : 1 ≤ b_step := by dsimp only [b_step]; split_ifs <;> omega
          have hbm : b_step ≤ m := by dsimp only [b_step]; split_ifs <;> omega
          have hbq1 : b_step + 2 ≤ q1 := by dsimp only [b_step]; split_ifs <;> omega
          set a_step := m + 1 - b_step
          have ha1 : 1 ≤ a_step := by omega
          have ham : a_step ≤ m := by omega
          set q0 := q1 - b_step
          have hq0_le : q0 ≤ cur - 2 := by dsimp only [q0, b_step]; split_ifs <;> omega
          rcases hbase q0 (by omega) hq0_le with ⟨hpp, hqq, _, _, hb⟩
          have hins := insert_block_yz_pq hb (block_M2m ha1 ham)
          refine ⟨hpp, hqq, fun h => absurd h hlo, fun h => absurd h hhi,
            hasR2Corners_cast rfl (by omega) (by omega) rfl (by rw [Multiset.replicate_add]) hins⟩
    have hrec := ih hrest (d := d + 2 * m) (cur := cur + (m + 1)) (k := k + m) (b0 := b0 + {2 * m})
      (by omega) (by omega) hstep q hq1 (by simp at hq2 ⊢; omega)
    rcases hrec with ⟨hpp, hqq, hp1, hp2, hres⟩
    refine ⟨hpp, hqq, hp1, by simp at hp2 ⊢; exact fun h => hp2 (by omega),
      hasR2Corners_cast (by simp; omega) (by simp; omega) rfl ?_ (by simp; congr 1; omega) hres⟩
    simp only [List.map_cons, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel

/-- Peeling a list of odd pairs `(o₁, o₂)` via `block_Mo1o2` preserves full interval coverage `[2, cur - 2]`
    whenever every pair has `o₁ + o₂ + 4 ≤ 2 * cur - 8`. -/
private lemma corners_peel_odd_list (ps : List (ℕ × ℕ)) :
    ∀ {d cur k : ℕ} {b0 : Multiset ℕ},
    10 ≤ cur → cur ≤ d →
    (∀ pr ∈ ps, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧ pr.1 + pr.2 + 8 ≤ 2 * cur) →
    (∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur - 2 → hqq = true) ∧
        HasR2Corners d (cur - q0) q0 b0 (Multiset.replicate k 2) hpp hqq true) →
    ∀ q : ℕ, 2 ≤ q → q ≤ cur + (ps.map (fun pr => (pr.1 + pr.2) / 2 + 2)).sum - 2 →
      ∃ hpp hqq : Bool, (q = 2 → hpp = true) ∧
        (q = cur + (ps.map (fun pr => (pr.1 + pr.2) / 2 + 2)).sum - 2 → hqq = true) ∧
        HasR2Corners (d + (ps.map (fun pr => pr.1 + pr.2)).sum)
          (cur + (ps.map (fun pr => (pr.1 + pr.2) / 2 + 2)).sum - q) q
          (b0 + (ps.flatMap (fun pr => [pr.1, pr.2]) : Multiset ℕ))
          (Multiset.replicate (k + (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum) 2) hpp hqq true := by
  induction ps with
  | nil =>
    intro d cur k b0 _ _ _ hbase q hq1 hq2
    simpa using hbase q hq1 hq2
  | cons pr rest ih =>
    intro d cur k b0 hcur hcd hps hbase q hq1 hq2
    rcases hps pr (List.mem_cons_self) with ⟨ho1, ho2, hod1, hod2, hbound⟩
    set r := (pr.1 + pr.2) / 2
    have hr_sum : pr.1 + pr.2 = 2 * r := by omega
    have hr3 : 3 ≤ r := by omega
    have hstep : ∀ q1 : ℕ, 2 ≤ q1 → q1 ≤ cur + (r + 2) - 2 →
        ∃ hpp hqq : Bool, (q1 = 2 → hpp = true) ∧ (q1 = cur + (r + 2) - 2 → hqq = true) ∧
          HasR2Corners (d + 2 * r) (cur + (r + 2) - q1) q1
            (b0 + {pr.1, pr.2}) (Multiset.replicate (k + r) 2) hpp hqq true := by
      intro q1 hq1a hq1b
      by_cases hlo : q1 = 2
      · subst hlo
        rcases hbase 2 (by omega) (by omega) with ⟨hpp, hqq, hpp_t, _, hb⟩
        have hpt := hpp_t rfl; subst hpt
        have hins := insert_block_yz_pp hb (block_Mo1o2 ho1 ho2 hod1 hr_sum)
        refine ⟨true, hqq, fun _ => rfl, fun h => by omega,
          hasR2Corners_cast rfl (by omega) rfl rfl (by rw [Multiset.replicate_add]) hins⟩
      · by_cases hhi : q1 = cur + (r + 2) - 2
        · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp, hqq, _, hqq_t, hb⟩
          have hqt := hqq_t rfl; subst hqt
          have hins := insert_block_yz_qq hb (block_Mo1o2 ho1 ho2 hod1 hr_sum)
          refine ⟨hpp, true, fun h => by omega, fun _ => rfl,
            hasR2Corners_cast rfl (by omega) (by omega) rfl (by rw [Multiset.replicate_add]) hins⟩
        · by_cases hleft : q1 ≤ cur - 1
          · rcases hbase (q1 - 1) (by omega) (by omega) with ⟨hpp, hqq, _, _, hb⟩
            have hins := insert_block_yz_pq hb (block_Mo1o2 ho1 ho2 hod1 hr_sum)
            refine ⟨hpp, hqq, fun h => absurd h hlo, fun h => absurd h hhi,
              hasR2Corners_cast rfl (by omega) (by omega) rfl (by rw [Multiset.replicate_add]) hins⟩
          · -- q1 ≥ cur ≥ r + 3 (since 2r + 8 ≤ 2*cur => r + 4 ≤ cur!): use swapped pq (+1, +r+1)!
            have hq0_ge : 2 ≤ cur + (r + 2) - q1 - 1 := by omega
            have hq0_le : cur + (r + 2) - q1 - 1 ≤ cur - 2 := by omega
            rcases hbase (cur + (r + 2) - q1 - 1) hq0_ge hq0_le with ⟨hpp, hqq, _, _, hb⟩
            have hins := hasR2Corners_symm (insert_block_yz_pq hb (block_Mo1o2 ho1 ho2 hod1 hr_sum))
            refine ⟨hqq, hpp, fun h => absurd h hlo, fun h => absurd h hhi,
              hasR2Corners_cast rfl (by omega) (by omega) rfl (by rw [Multiset.replicate_add]) hins⟩
    have hrest_ps : ∀ x ∈ rest, 3 ≤ x.1 ∧ 3 ≤ x.2 ∧ x.1 % 2 = 1 ∧ x.2 % 2 = 1 ∧ x.1 + x.2 + 8 ≤ 2 * (cur + (r + 2)) := by
      intro x hx; rcases hps x (List.mem_cons_of_mem _ hx) with ⟨a1, a2, a3, a4, a5⟩
      exact ⟨a1, a2, a3, a4, by omega⟩
    have hrec := ih (d := d + 2 * r) (cur := cur + (r + 2)) (k := k + r) (b0 := b0 + {pr.1, pr.2})
      (by omega) (by omega) hrest_ps hstep q hq1 (by simp only [List.map_cons, List.sum_cons] at hq2 ⊢; omega)
    rcases hrec with ⟨hpp, hqq, hp1, hp2, hres⟩
    refine ⟨hpp, hqq, hp1, by simp only [List.map_cons, List.sum_cons] at hp2 ⊢; exact fun h => hp2 (by omega),
      hasR2Corners_cast (by simp [List.map_cons, List.sum_cons]; omega)
        (by simp [List.map_cons, List.sum_cons]; omega) rfl ?_
        (by simp [List.map_cons, List.sum_cons]; congr 1; omega) hres⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel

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

/-- Finish `h3_all_twos` from a full-interval `[2, cur0 - 2]` seed and remaining even list `es`. -/
private lemma h3_all_twos_finish {d p q k d0 cur0 k0 : ℕ} {b b0 : Multiset ℕ} (es : List ℕ)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hes : ∀ x ∈ es, 2 ≤ x ∧ x % 2 = 0)
    (hcur0 : 6 ≤ cur0) (hcd0 : cur0 ≤ d0)
    (hd0 : d0 + es.sum = d)
    (hcur_eq : cur0 + (es.map (· / 2)).sum + es.length = p + q)
    (hk0 : k0 + (es.map (· / 2)).sum = k)
    (hb0 : b0 + (es : Multiset ℕ) = b)
    (hbase : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ cur0 - 2 →
      ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = cur0 - 2 → hqq = true) ∧
        HasR2Corners d0 (cur0 - q0) q0 b0 (Multiset.replicate k0 2) hpp hqq true) :
    HasR2Corners d p q b (Multiset.replicate k 2) false false true := by
  let ms := es.map (· / 2)
  have hm1 : ∀ m ∈ ms, 1 ≤ m := fun m hm => by
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩; have := hes x hx; omega
  have h2s : 2 * ms.sum = es.sum := by
    have haux : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x ∧ x % 2 = 0) → 2 * (l.map (· / 2)).sum = l.sum := fun l => by
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, List.sum_cons] at hxs ⊢; omega
    exact haux es hes
  have hmap : (ms.map (2 * ·) : Multiset ℕ) = (es : Multiset ℕ) := by
    congr 1
    have haux : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x ∧ x % 2 = 0) → (l.map (· / 2)).map (2 * ·) = l := fun l => by
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, List.cons.injEq] at hxs ⊢; exact ⟨by omega, hxs⟩
    exact haux es hes
  have hmsum : (ms.map (· + 1)).sum = ms.sum + es.length := by
    have haux : ∀ l : List ℕ, ((l.map (· / 2)).map (· + 1)).sum = (l.map (· / 2)).sum + l.length := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    exact haux es
  have hms_eq : ms.sum = (es.map (· / 2)).sum := rfl
  rcases corners_peel_m2m_list ms hm1 hcur0 hcd0 hbase q (by omega) (by rw [hmsum, hms_eq]; omega) with
    ⟨hpp, hqq, _, _, hres⟩
  have hcast : HasR2Corners d p q b (Multiset.replicate k 2) hpp hqq true :=
    hasR2Corners_cast (by omega) (by rw [hmsum, hms_eq]; omega) rfl (by rw [hmap]; exact hb0)
      (by congr 1) hres
  rcases hcast with ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, _, _, h3⟩
  exact ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, h3⟩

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

/-- Helper for `h3_all_twos`: 0 odd parts (`b` all even, `evens4` nonempty). -/
private lemma h3_all_twos_0odds {d p q k : ℕ} {b : Multiset ℕ} {evens4 twos : List ℕ}
    (hd : d = 2 * k) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hs : p + q < d)
    (hbsum : b.sum = d) (hrh : b.card + k = p + q - 2)
    (hpart : b = (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hev_sort : evens4.Pairwise (· ≥ ·))
    (hev_spec : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0)
    (htwos_spec : ∀ x ∈ twos, x = 2) :
    HasR2Corners d p q b (Multiset.replicate k 2) false false true := by
  have hcard_sum : evens4.length + twos.length = b.card := by
    have := congrArg Multiset.card hpart; simp at this; omega
  have hsum_eq : evens4.sum + twos.sum = 2 * k := by
    have := congrArg Multiset.sum hpart; simp at this; omega
  have htwos_sum : twos.sum = 2 * twos.length := by
    have hrep : twos = List.replicate twos.length 2 :=
      List.eq_replicate_iff.mpr ⟨rfl, htwos_spec⟩
    conv_lhs => rw [hrep]
    rw [List.sum_replicate, smul_eq_mul, mul_comm]
  match evens4 with
  | [] =>
    simp at hsum_eq hcard_sum; omega
  | e0 :: erest =>
    have he0_spec := hev_spec e0 List.mem_cons_self
    have herest_spec : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · have := hev_spec x (List.mem_cons_of_mem _ h1); omega
      · have := htwos_spec x h2; omega
    by_cases he0_6 : 6 ≤ e0
    · set tWA := (e0 - 6) / 2
      have he0_eq : 6 + 2 * tWA = e0 := by omega
      have hseed : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (6 + tWA) - 2 →
          ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 6 + tWA - 2 → hqq = true) ∧
            HasR2Corners (6 + 2 * tWA) (6 + tWA - q0) q0 {e0} (Multiset.replicate (3 + tWA) 2) hpp hqq true := by
        intro q0 hq0a hq0b
        rcases s0_family_6 with ⟨h42, h33⟩
        by_cases h1 : q0 ≤ 2 + tWA
        · have hc := h3_all_twos_lift1PQ (tWA - (q0 - 2)) (q0 - 2) (by omega) h42
          exact ⟨true, false, fun _ => rfl, fun h => by omega,
            hasR2Corners_cast (by omega) (by omega) (by omega) (by rw [← he0_eq]; congr 1; omega)
              (by congr 1; omega) hc⟩
        · by_cases h4 : 4 ≤ q0
          · have hc := hasR2Corners_symm (h3_all_twos_lift1PQ (q0 - 4) (tWA - (q0 - 4)) (by omega) h42)
            exact ⟨false, true, fun h => by omega, fun _ => rfl,
              hasR2Corners_cast (by omega) (by omega) (by omega) (by rw [← he0_eq]; congr 1; omega)
                (by congr 1; omega) hc⟩
          · have ht0 : tWA = 0 := by omega
            have hq3' : q0 = 3 := by omega
            have hc := h3_all_twos_lift1PQ 0 0 (by omega) h33
            exact ⟨false, false, fun h => by omega, fun h => by omega,
              hasR2Corners_cast (by omega) (by omega) (by omega) (by rw [← he0_eq]; congr 1; omega)
                (by congr 1; omega) hc⟩
      have h2s := h3_all_twos_halves_sum (erest ++ twos) herest_spec
      simp only [List.sum_cons, List.length_cons] at hsum_eq hcard_sum
      exact h3_all_twos_finish (erest ++ twos) hp3 hq3 herest_spec (by omega) (by omega)
        (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
        (by rw [hpart]; simp only [multiset_coe_cons_eq, ← Multiset.coe_add, ← Multiset.singleton_add]; abel) hseed
    · have he0_4 : e0 = 4 := by omega
      have hall4 : ∀ x ∈ erest, x = 4 := fun x hx => by
        have hle : e0 ≥ x := (List.pairwise_cons.mp hev_sort).1 x hx
        have hge := (hev_spec x (List.mem_cons_of_mem _ hx)).1; omega
      match erest with
      | [] => simp at hsum_eq hcard_sum; omega
      | [e1] =>
        have he1 : e1 = 4 := hall4 e1 List.mem_cons_self
        simp at hsum_eq hcard_sum; omega
      | e1 :: e2 :: erest2 =>
        have he1 : e1 = 4 := hall4 e1 List.mem_cons_self
        have he2 : e2 = 4 := hall4 e2 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hseed444 : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ 11 - 2 →
            ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 11 - 2 → hqq = true) ∧
              HasR2Corners 12 (11 - q0) q0 {4, 4, 4} (Multiset.replicate 6 2) hpp hqq true := by
          intro q0 hq0a hq0b
          rcases s0_family_44 with ⟨h62, h44⟩
          have hm4 := block_M2m (m := 2) (a := 1) le_rfl (by omega)
          have hm4_2 := block_M2m (m := 2) (a := 2) (by omega) le_rfl
          have h44_ins : {4, 4} + ({4} : Multiset ℕ) = {4, 4, 4} := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          have hrep6 : Multiset.replicate 4 2 + Multiset.replicate 2 2 = Multiset.replicate 6 2 := by
            rw [← Multiset.replicate_add]
          interval_cases q0
          · exact ⟨true, false, fun _ => rfl, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (insert_block_yz_pp h62 hm4)⟩
          · exact ⟨true, false, by decide, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (insert_block_yz_pq h62 hm4_2)⟩
          · exact ⟨true, false, by decide, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (insert_block_yz_pq h62 hm4)⟩
          · exact ⟨true, true, by decide, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (insert_block_yz_pq h44 hm4_2)⟩
          · exact ⟨true, true, by decide, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (insert_block_yz_pq h44 hm4)⟩
          · exact ⟨true, true, by decide, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (insert_block_yz_qq h44 hm4)⟩
          · exact ⟨false, true, by decide, by decide,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (hasR2Corners_symm (insert_block_yz_pq h62 hm4_2))⟩
          · exact ⟨false, true, by decide, fun _ => rfl,
              hasR2Corners_cast rfl rfl rfl h44_ins hrep6 (hasR2Corners_symm (insert_block_yz_pp h62 hm4))⟩
        have hes2_spec : ∀ x ∈ erest2 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
          herest_spec x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        have h2s := h3_all_twos_halves_sum (erest2 ++ twos) hes2_spec
        simp only [List.sum_cons, List.length_cons] at hsum_eq hcard_sum
        exact h3_all_twos_finish (erest2 ++ twos) hp3 hq3 hes2_spec (by omega) (by omega)
          (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
          (by rw [hpart, he0_4, he1, he2]
              simp only [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
          hseed444

/-- Helper for `h3_all_twos`: exactly 2 odd parts `o1 ≥ o2 ≥ 3`. -/
private lemma h3_all_twos_2odds {d p q k o1 o2 : ℕ} {b : Multiset ℕ} {evens4 twos : List ℕ}
    (hd : d = 2 * k) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hs : p + q < d)
    (hbsum : b.sum = d) (hrh : b.card + k = p + q - 2)
    (ho1 : 3 ≤ o1 ∧ o1 % 2 = 1) (ho2 : 3 ≤ o2 ∧ o2 % 2 = 1) (hge12 : o2 ≤ o1)
    (hpart : b = {o1, o2} + (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hev_spec : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0)
    (htwos_spec : ∀ x ∈ twos, x = 2) :
    HasR2Corners d p q b (Multiset.replicate k 2) false false true := by
  have hcard_sum : 2 + evens4.length + twos.length = b.card := by
    have := congrArg Multiset.card hpart; simp at this; omega
  have hsum_eq : o1 + o2 + evens4.sum + twos.sum = 2 * k := by
    have := congrArg Multiset.sum hpart; simp at this; omega
  have htwos_sum : twos.sum = 2 * twos.length := by
    have hrep : twos = List.replicate twos.length 2 := List.eq_replicate_iff.mpr ⟨rfl, htwos_spec⟩
    conv_lhs => rw [hrep]
    rw [List.sum_replicate, smul_eq_mul, mul_comm]
  have hes_spec : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have := hev_spec x h1; omega
    · have := htwos_spec x h2; omega
  by_cases ho1_5 : 5 ≤ o1
  · set t1 := (o1 - 5) / 2; set t2 := (o2 - 3) / 2
    have lift2PQ : ∀ {p0 q0 : ℕ} {hpp hqq : Bool} (tQ : ℕ),
        p0 + q0 = 8 → tQ ≤ t1 + t2 →
        HasR2Seed 2 8 p0 q0 ![5, 3] 0 (Multiset.replicate 4 2) hpp hqq true true →
        HasR2Corners (8 + 2 * (t1 + t2)) (p0 + (t1 + t2 - tQ)) (q0 + tQ) {o1, o2}
          (Multiset.replicate (4 + t1 + t2) 2) hpp hqq true := by
      intro p0 q0 hpp hqq tQ hpq0 htQ h0
      obtain ⟨tq1, tq2, hq1, hq2, hqs⟩ : ∃ tq1 tq2, tq1 ≤ t1 ∧ tq2 ≤ t2 ∧ tq1 + tq2 = tQ :=
        if h : tQ ≤ t1 then ⟨tQ, 0, h, Nat.zero_le _, by omega⟩
        else ⟨t1, tQ - t1, le_rfl, by omega, by omega⟩
      have s1 := r2_seed_opWA_Q_iter tq1 (by omega) 0 (r2_seed_opWA_P_iter (t1 - tq1) (by omega) 0 h0)
      have s2 := r2_seed_opWA_Q_iter tq2 (by omega) 1 (r2_seed_opWA_P_iter (t2 - tq2) (by omega) 1 s1)
      have sc := r2_seed_to_corners s2
      refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ sc
      · rw [add_zero, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
        simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]
        refine congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho1 ho1_5 hq1; omega)
          (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho2 hq2; omega) rfl)
      · simp only [← Multiset.replicate_add]; congr 1; omega
    by_cases ht_pos : 1 ≤ t1 + t2
    · have hseed : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ 8 + (t1 + t2) - 2 →
          ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 8 + (t1 + t2) - 2 → hqq = true) ∧
            HasR2Corners (8 + 2 * (t1 + t2)) (8 + (t1 + t2) - q0) q0 {o1, o2}
              (Multiset.replicate (4 + t1 + t2) 2) hpp hqq true := by
        intro q0 hq0a hq0b
        rcases s0_family_53 with ⟨h62, h53⟩
        by_cases h1 : q0 = 2
        · subst h1; exact ⟨true, false, fun _ => rfl, by omega,
            hasR2Corners_cast rfl (by omega) (by omega) rfl rfl (lift2PQ 0 rfl (Nat.zero_le _) h62)⟩
        · by_cases h2 : q0 ≤ 3 + t1 + t2
          · exact ⟨true, false, by omega, by omega,
              hasR2Corners_cast rfl (by omega) (by omega) rfl rfl (lift2PQ (q0 - 3) rfl (by omega) h53)⟩
          · by_cases h3 : q0 = 6 + t1 + t2
            · exact ⟨false, true, by omega, fun _ => rfl,
                hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                  (hasR2Corners_symm (lift2PQ 0 rfl (Nat.zero_le _) h62))⟩
            · exact ⟨false, true, by omega, by omega,
                hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                  (hasR2Corners_symm (lift2PQ (5 + t1 + t2 - q0) rfl (by omega) h53))⟩
      have h2s := h3_all_twos_halves_sum (evens4 ++ twos) hes_spec
      exact h3_all_twos_finish (evens4 ++ twos) hp3 hq3 hes_spec (by omega) (by omega)
        (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
        (by rw [hpart]; simp only [← Multiset.coe_add]; abel) hseed
    · have ho1_eq5 : o1 = 5 := by omega
      have ho2_eq3 : o2 = 3 := by omega
      match evens4 with
      | [] => simp at hsum_eq hcard_sum; omega
      | e0 :: erest =>
        have he0_s := hev_spec e0 List.mem_cons_self
        set m := e0 / 2
        have hm2 : 2 ≤ m := by omega
        have he0_2m : 2 * m = e0 := by omega
        have hseed53e : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (8 + (m + 1)) - 2 →
            ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 8 + (m + 1) - 2 → hqq = true) ∧
              HasR2Corners (8 + 2 * m) (8 + (m + 1) - q0) q0 {5, 3, e0}
                (Multiset.replicate (4 + m) 2) hpp hqq true := by
          intro q0 hq0a hq0b
          rcases s0_family_53 with ⟨h62s, h53s⟩
          have h62 := r2_seed_to_corners h62s
          have h53 := r2_seed_to_corners h53s
          have hb_eq : ((List.ofFn ![5, 3] : Multiset ℕ) + 0) + {2 * m} = {5, 3, e0} := by
            rw [he0_2m]; simp [List.ofFn_succ, multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          have hc_eq : Multiset.replicate 4 2 + Multiset.replicate m 2 = Multiset.replicate (4 + m) 2 := by
            rw [← Multiset.replicate_add]
          by_cases h1 : q0 = 2
          · subst h1; exact ⟨true, false, fun _ => rfl, by omega,
              hasR2Corners_cast rfl (by omega) rfl hb_eq hc_eq
                (insert_block_yz_pp h62 (block_M2m (m := m) le_rfl (by omega)))⟩
          · by_cases h2 : q0 ≤ 2 + m
            · exact ⟨true, false, by omega, by omega,
                hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                  (insert_block_yz_pq h62 (block_M2m (m := m) (a := m + 1 - (q0 - 2)) (by omega) (by omega)))⟩
            · by_cases h3 : q0 = 7 + m
              · exact ⟨false, true, by omega, fun _ => rfl,
                  hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                    (hasR2Corners_symm (insert_block_yz_pp h62 (block_M2m (m := m) le_rfl (by omega))))⟩
              · by_cases h4 : q0 = 6 + m
                · exact ⟨false, true, by omega, by omega,
                    hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                      (hasR2Corners_symm (insert_block_yz_pq h62 (block_M2m (m := m) (a := m) (by omega) le_rfl)))⟩
                · by_cases h5 : q0 ≤ 3 + m
                  · exact ⟨true, false, by omega, by omega,
                      hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                        (insert_block_yz_pq h53 (block_M2m (m := m) (a := m + 1 - (q0 - 3)) (by omega) (by omega)))⟩
                  · exact ⟨false, true, by omega, by omega,
                      hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                        (hasR2Corners_symm (insert_block_yz_pq h53 (block_M2m (m := m) (a := q0 - 5) (by omega) (by omega))))⟩
        have hes2_spec : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
          hes_spec x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        have h2s := h3_all_twos_halves_sum (erest ++ twos) hes2_spec
        simp only [List.sum_cons, List.length_cons] at hsum_eq hcard_sum
        exact h3_all_twos_finish (erest ++ twos) hp3 hq3 hes2_spec (by omega) (by omega)
          (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
          (by rw [hpart, ho1_eq5, ho2_eq3]
              simp only [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
          hseed53e
  · have ho1_3 : o1 = 3 := by omega
    have ho2_3 : o2 = 3 := by omega
    match evens4 with
    | [] => simp at hsum_eq hcard_sum; omega
    | e0 :: erest =>
      have he0_s := hev_spec e0 List.mem_cons_self
      set tWA := (e0 - 4) / 2
      have he0_eq : 4 + 2 * tWA = e0 := by omega
      have hseed433 : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (10 + tWA) - 2 →
          ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 10 + tWA - 2 → hqq = true) ∧
            HasR2Corners (10 + 2 * tWA) (10 + tWA - q0) q0 {e0, 3, 3}
              (Multiset.replicate (5 + tWA) 2) hpp hqq true := by
        intro q0 hq0a hq0b
        rcases s0_family_433 with ⟨h82, h73, h64, h55⟩
        have hb_eq : ∀ {d' p' q' : ℕ} {hpp hqq : Bool} (tP tQ : ℕ), tP + tQ = tWA →
            HasR2Corners d' p' q' ((4 + 2 * (tP + tQ)) ::ₘ {3, 3}) (Multiset.replicate (5 + tP + tQ) 2) hpp hqq true →
            HasR2Corners d' p' q' {e0, 3, 3} (Multiset.replicate (5 + tWA) 2) hpp hqq true := by
          intro d' p' q' hpp hqq tP tQ ht hc
          exact hasR2Corners_cast rfl rfl rfl (by rw [ht, he0_eq]; rfl) (by congr 1; omega) hc
        by_cases h1 : q0 = 2
        · subst h1
          have hc := r2_seed_to_corners (r2_seed_opWA_P_iter tWA (by omega) 0 h82)
          refine ⟨true, false, fun _ => rfl, by omega,
            hasR2Corners_cast rfl (by omega) rfl ?_ (by rw [← Multiset.replicate_add]; congr 1; omega) hc⟩
          have hu : List.ofFn (Function.update ![4] 0 (![4] 0 + 2 * tWA)) = [e0] := by simp [List.ofFn_succ]; omega
          rw [hu]; simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
        · by_cases h2 : q0 = 8 + tWA
          · have hc := hasR2Corners_symm (r2_seed_to_corners (r2_seed_opWA_P_iter tWA (by omega) 0 h82))
            refine ⟨false, true, by omega, fun _ => rfl,
              hasR2Corners_cast rfl (by omega) (by omega) ?_ (by rw [← Multiset.replicate_add]; congr 1; omega) hc⟩
            have hu : List.ofFn (Function.update ![4] 0 (![4] 0 + 2 * tWA)) = [e0] := by simp [List.ofFn_succ]; omega
            rw [hu]; simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
          · by_cases h3 : q0 ≤ 3 + tWA
            · exact ⟨true, false, by omega, by omega,
                hb_eq (tWA - (q0 - 3)) (q0 - 3) (by omega)
                  (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl (h3_all_twos_lift1PQ (tWA - (q0 - 3)) (q0 - 3) (by omega) h73))⟩
            · by_cases h4 : q0 ≤ 4 + tWA
              · exact ⟨true, false, by omega, by omega,
                  hb_eq (tWA - (q0 - 4)) (q0 - 4) (by omega)
                    (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl (h3_all_twos_lift1PQ (tWA - (q0 - 4)) (q0 - 4) (by omega) h64))⟩
              · by_cases h5 : q0 ≤ 5 + tWA
                · exact ⟨true, true, by omega, by omega,
                    hb_eq (tWA - (q0 - 5)) (q0 - 5) (by omega)
                      (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl (h3_all_twos_lift1PQ (tWA - (q0 - 5)) (q0 - 5) (by omega) h55))⟩
                · by_cases h6 : q0 ≤ 6 + tWA
                  · exact ⟨false, true, by omega, by omega,
                      hb_eq tWA 0 (by omega)
                        (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
                          (hasR2Corners_symm (h3_all_twos_lift1PQ tWA 0 (by omega) h64)))⟩
                  · exact ⟨false, true, by omega, by omega,
                      hb_eq tWA 0 (by omega)
                        (hasR2Corners_cast (by omega) (by omega) (by omega) rfl rfl
                          (hasR2Corners_symm (h3_all_twos_lift1PQ tWA 0 (by omega) h73)))⟩
      have hes2_spec : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
        hes_spec x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      have h2s := h3_all_twos_halves_sum (erest ++ twos) hes2_spec
      simp only [List.sum_cons, List.length_cons] at hsum_eq hcard_sum
      exact h3_all_twos_finish (erest ++ twos) hp3 hq3 hes2_spec (by omega) (by omega)
        (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
        (by rw [hpart, ho1_3, ho2_3]
            simp only [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
        hseed433

/-- Helper for `h3_all_twos`: lifting 4 tracked cycles of `(3, 3, 3, 3)`. -/
private lemma h3_all_twos_lift4P {p0 q0 o1 o2 o3 o4 : ℕ} {hpp hqq withQ : Bool}
    (hpq0 : p0 + q0 = 12)
    (ho1 : 3 ≤ o1 ∧ o1 % 2 = 1) (ho2 : 3 ≤ o2 ∧ o2 % 2 = 1)
    (ho3 : 3 ≤ o3 ∧ o3 % 2 = 1) (ho4 : 3 ≤ o4 ∧ o4 % 2 = 1)
    (h0 : HasR2Seed 4 12 p0 q0 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) hpp hqq true withQ) :
    let tWA := (o1 - 3) / 2 + (o2 - 3) / 2 + (o3 - 3) / 2 + (o4 - 3) / 2
    HasR2Corners (12 + 2 * tWA) (p0 + tWA) q0 {o1, o2, o3, o4}
      (Multiset.replicate (6 + tWA) 2) hpp hqq true := by
  set t1 := (o1 - 3) / 2; set t2 := (o2 - 3) / 2; set t3 := (o3 - 3) / 2; set t4 := (o4 - 3) / 2
  have s1 := r2_seed_opWA_P_iter t1 (by omega) 0 h0
  have s2 := r2_seed_opWA_P_iter t2 (by omega) 1 s1
  have s3 := r2_seed_opWA_P_iter t3 (by omega) 2 s2
  have s4 := r2_seed_opWA_P_iter t4 (by omega) 3 s3
  have sc := r2_seed_to_corners s4
  refine hasR2Corners_cast (by omega) (by omega) rfl ?_ ?_ sc
  · rw [add_zero, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]
    refine congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho1; omega)
      (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho2; omega)
        (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho3; omega)
          (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho4; omega) rfl)))
  · simp only [← Multiset.replicate_add]; congr 1; omega

private lemma h3_all_twos_lift4PQ {p0 q0 o1 o2 o3 o4 : ℕ} {hpp hqq : Bool} (tQ : ℕ)
    (hpq0 : p0 + q0 = 12)
    (ho1 : 3 ≤ o1 ∧ o1 % 2 = 1) (ho2 : 3 ≤ o2 ∧ o2 % 2 = 1)
    (ho3 : 3 ≤ o3 ∧ o3 % 2 = 1) (ho4 : 3 ≤ o4 ∧ o4 % 2 = 1)
    (htQ : tQ ≤ (o1 - 3) / 2 + (o2 - 3) / 2 + (o3 - 3) / 2 + (o4 - 3) / 2)
    (h0 : HasR2Seed 4 12 p0 q0 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) hpp hqq true true) :
    let tWA := (o1 - 3) / 2 + (o2 - 3) / 2 + (o3 - 3) / 2 + (o4 - 3) / 2
    HasR2Corners (12 + 2 * tWA) (p0 + (tWA - tQ)) (q0 + tQ) {o1, o2, o3, o4}
      (Multiset.replicate (6 + tWA) 2) hpp hqq true := by
  set t1 := (o1 - 3) / 2; set t2 := (o2 - 3) / 2; set t3 := (o3 - 3) / 2; set t4 := (o4 - 3) / 2
  have hsplit2 : ∀ (a b n : ℕ), n ≤ a + b → ∃ x y, x ≤ a ∧ y ≤ b ∧ x + y = n := fun a b n hn =>
    if h : n ≤ a then ⟨n, 0, h, Nat.zero_le _, by omega⟩ else ⟨a, n - a, le_rfl, by omega, by omega⟩
  rcases hsplit2 (t1 + t2) (t3 + t4) tQ (by omega) with ⟨q12, q34, h12, h34, hq1234⟩
  rcases hsplit2 t1 t2 q12 h12 with ⟨q1, q2, hq1, hq2, hq12⟩
  rcases hsplit2 t3 t4 q34 h34 with ⟨q3, q4, hq3, hq4, hq34⟩
  have s1 := r2_seed_opWA_Q_iter q1 (by omega) 0 (r2_seed_opWA_P_iter (t1 - q1) (by omega) 0 h0)
  have s2 := r2_seed_opWA_Q_iter q2 (by omega) 1 (r2_seed_opWA_P_iter (t2 - q2) (by omega) 1 s1)
  have s3 := r2_seed_opWA_Q_iter q3 (by omega) 2 (r2_seed_opWA_P_iter (t3 - q3) (by omega) 2 s2)
  have s4 := r2_seed_opWA_Q_iter q4 (by omega) 3 (r2_seed_opWA_P_iter (t4 - q4) (by omega) 3 s3)
  have sc := r2_seed_to_corners s4
  refine hasR2Corners_cast (by clear * - hq1 hq2 hq3 hq4 hq12 hq34 hq1234; omega)
    (by clear * - hq1 hq2 hq3 hq4 hq12 hq34 hq1234; omega)
    (by clear * - hq12 hq34 hq1234; omega) ?_ ?_ sc
  · rw [add_zero, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]
    refine congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho1 hq1; omega)
      (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho2 hq2; omega)
        (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho3 hq3; omega)
          (congrArg₂ Multiset.cons (by simp [Function.update]; clear * - ho4 hq4; omega) rfl)))
  · simp only [← Multiset.replicate_add]; congr 1; clear * - hq1 hq2 hq3 hq4; omega

/-- Helper for `h3_all_twos`: `≥ 4` odd parts (`o1 ≥ o2 ≥ o3 ≥ o4 ≥ orest`). -/
private lemma h3_all_twos_4odds {d p q k o1 o2 o3 o4 : ℕ} {b : Multiset ℕ} {orest evens4 twos : List ℕ}
    (hd : d = 2 * k) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hs : p + q < d)
    (hbsum : b.sum = d) (hrh : b.card + k = p + q - 2)
    (ho1 : 3 ≤ o1 ∧ o1 % 2 = 1) (ho2 : 3 ≤ o2 ∧ o2 % 2 = 1)
    (ho3 : 3 ≤ o3 ∧ o3 % 2 = 1) (ho4 : 3 ≤ o4 ∧ o4 % 2 = 1)
    (hsort4 : o1 ≥ o2 ∧ o2 ≥ o3 ∧ o3 ≥ o4 ∧ ∀ x ∈ orest, 3 ≤ x ∧ x % 2 = 1 ∧ x ≤ o4)
    (horest_even : orest.length % 2 = 0)
    (hpart : b = {o1, o2, o3, o4} + (orest : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ))
    (hev_spec : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0)
    (htwos_spec : ∀ x ∈ twos, x = 2) :
    HasR2Corners d p q b (Multiset.replicate k 2) false false true := by
  have hcard_sum : 4 + orest.length + evens4.length + twos.length = b.card := by
    have := congrArg Multiset.card hpart; simp at this; omega
  have hsum_eq : o1 + o2 + o3 + o4 + orest.sum + evens4.sum + twos.sum = 2 * k := by
    have := congrArg Multiset.sum hpart; simp at this; omega
  have htwos_sum : twos.sum = 2 * twos.length := by
    have hrep : twos = List.replicate twos.length 2 := List.eq_replicate_iff.mpr ⟨rfl, htwos_spec⟩
    conv_lhs => rw [hrep]
    rw [List.sum_replicate, smul_eq_mul, mul_comm]
  have hsum_ge_2len : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      have hx := hl x List.mem_cons_self
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.sum_cons] at hxs ⊢; omega
  have hes_spec : ∀ x ∈ evens4 ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have := hev_spec x h1; omega
    · have := htwos_spec x h2; omega
  have hmap_add : ∀ (ps : List (ℕ × ℕ)), (ps.map (fun pr => (pr.1 + pr.2) / 2 + 2)).sum =
      (ps.map (fun pr => (pr.1 + pr.2) / 2)).sum + 2 * ps.length := fun ps => by
    induction ps with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  set tWA := (o1 - 3) / 2 + (o2 - 3) / 2 + (o3 - 3) / 2 + (o4 - 3) / 2
  by_cases ht_pos : 1 ≤ tWA
  · have hseed : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (12 + tWA) - 2 →
        ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 12 + tWA - 2 → hqq = true) ∧
          HasR2Corners (12 + 2 * tWA) (12 + tWA - q0) q0 {o1, o2, o3, o4}
            (Multiset.replicate (6 + tWA) 2) hpp hqq true := by
      intro q0 hq0a hq0b
      rcases s0_family_3333 with ⟨h102, h93, h84, h66⟩
      by_cases h1 : q0 = 2
      · subst h1; exact ⟨true, false, fun _ => rfl, by omega,
          hasR2Corners_cast rfl (by omega) rfl rfl rfl (h3_all_twos_lift4P rfl ho1 ho2 ho3 ho4 h102)⟩
      · by_cases h2 : q0 = 3
        · subst h2; exact ⟨true, false, by omega, by omega,
            hasR2Corners_cast rfl (by omega) rfl rfl rfl (h3_all_twos_lift4P rfl ho1 ho2 ho3 ho4 h93)⟩
        · by_cases h3 : q0 ≤ 4 + tWA
          · exact ⟨true, false, by omega, by omega,
              hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                (h3_all_twos_lift4PQ (q0 - 4) rfl ho1 ho2 ho3 ho4 (by omega) h84)⟩
          · by_cases h4 : q0 ≤ 6 + tWA
            · exact ⟨true, true, by omega, by omega,
                hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                  (h3_all_twos_lift4PQ (q0 - 6) rfl ho1 ho2 ho3 ho4 (by omega) h66)⟩
            · by_cases h5 : q0 ≤ 8 + tWA
              · exact ⟨false, true, by omega, by omega,
                  hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                    (hasR2Corners_symm (h3_all_twos_lift4PQ (8 + tWA - q0) rfl ho1 ho2 ho3 ho4 (by omega) h84))⟩
              · by_cases h6 : q0 = 9 + tWA
                · exact ⟨false, true, by omega, by omega,
                    hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                      (hasR2Corners_symm (h3_all_twos_lift4P rfl ho1 ho2 ho3 ho4 h93))⟩
                · exact ⟨false, true, by omega, fun _ => rfl,
                    hasR2Corners_cast rfl (by omega) (by omega) rfl rfl
                      (hasR2Corners_symm (h3_all_twos_lift4P rfl ho1 ho2 ho3 ho4 h102))⟩
    rcases pairUpList_spec orest horest_even with ⟨hp_flat, hp_sum, hp_mem, hp_half, hp_len⟩
    have hps_ok : ∀ pr ∈ pairUpList orest, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧
        pr.1 + pr.2 + 8 ≤ 2 * (12 + tWA) := by
      intro pr hpr; rcases hp_mem pr hpr with ⟨m1, m2⟩
      rcases hsort4.2.2.2 pr.1 m1 with ⟨a1, a2, a3⟩
      rcases hsort4.2.2.2 pr.2 m2 with ⟨b1, b2, b3⟩
      exact ⟨a1, b1, a2, b2, by clear * - ho1 ho2 ho3 ho4 hsort4 a1 b1 a3 b3; omega⟩
    have hhalf_val := hp_half (fun v hv => (hsort4.2.2.2 v hv).2.1)
    have hafter_odd := corners_peel_odd_list (pairUpList orest) (d := 12 + 2 * tWA) (cur := 12 + tWA)
      (k := 6 + tWA) (b0 := {o1, o2, o3, o4}) (by omega) (by omega) hps_ok hseed
    have h2s := h3_all_twos_halves_sum (evens4 ++ twos) hes_spec
    have hma := hmap_add (pairUpList orest)
    have hge_or := hsum_ge_2len orest (fun x hx => by have := (hsort4.2.2.2 x hx).1; omega)
    exact h3_all_twos_finish (evens4 ++ twos) hp3 hq3 hes_spec (by omega)
      (by rw [hma, hp_sum]; clear * - hhalf_val hp_len hge_or; omega)
      (by rw [hp_sum]; simp; clear * - ho1 ho2 ho3 ho4 hd hsum_eq; omega)
      (by rw [hma]; simp at h2s ⊢; clear * - ho1 ho2 ho3 ho4 hhalf_val hp_len h2s hsum_eq hcard_sum hrh; omega)
      (by simp at h2s ⊢; clear * - ho1 ho2 ho3 ho4 hhalf_val h2s hsum_eq; omega)
      (by rw [hp_flat, hpart]; simp only [← Multiset.coe_add]; abel) hafter_odd
  · have ho3s : o1 = 3 ∧ o2 = 3 ∧ o3 = 3 ∧ o4 = 3 := by clear * - ho1 ho2 ho3 ho4 ht_pos; omega
    have horest3 : ∀ x ∈ orest, x = 3 := fun x hx => by have := hsort4.2.2.2 x hx; omega
    rcases s0_family_3333 with ⟨h102s, h93s, h84s, h66s⟩
    have h102 : HasR2Corners 12 10 2 {3, 3, 3, 3} (Multiset.replicate 6 2) true false true := by
      simpa [List.ofFn_succ, multiset_coe_cons_eq] using r2_seed_to_corners h102s
    have h93 : HasR2Corners 12 9 3 {3, 3, 3, 3} (Multiset.replicate 6 2) true false true := by
      simpa [List.ofFn_succ, multiset_coe_cons_eq] using r2_seed_to_corners h93s
    have h84 : HasR2Corners 12 8 4 {3, 3, 3, 3} (Multiset.replicate 6 2) true false true := by
      simpa [List.ofFn_succ, multiset_coe_cons_eq] using r2_seed_to_corners h84s
    have h66 : HasR2Corners 12 6 6 {3, 3, 3, 3} (Multiset.replicate 6 2) true true true := by
      simpa [List.ofFn_succ, multiset_coe_cons_eq] using r2_seed_to_corners h66s
    match orest with
    | [] =>
      match evens4 with
      | [] => simp at hsum_eq hcard_sum; omega
      | e0 :: erest =>
        have he0_s := hev_spec e0 List.mem_cons_self
        set m := e0 / 2
        have hm2 : 2 ≤ m := by omega
        have he0_2m : 2 * m = e0 := by omega
        have hseed34e : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ (12 + (m + 1)) - 2 →
            ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 12 + (m + 1) - 2 → hqq = true) ∧
              HasR2Corners (12 + 2 * m) (12 + (m + 1) - q0) q0 ({3, 3, 3, 3} + {e0})
                (Multiset.replicate (6 + m) 2) hpp hqq true := by
          intro q0 hq0a hq0b
          have hb_eq : ({3, 3, 3, 3} : Multiset ℕ) + {2 * m} = {3, 3, 3, 3} + {e0} := by rw [he0_2m]
          have hc_eq : Multiset.replicate 6 2 + Multiset.replicate m 2 = Multiset.replicate (6 + m) 2 := by
            rw [← Multiset.replicate_add]
          by_cases h1 : q0 = 2
          · subst h1; exact ⟨true, false, fun _ => rfl, by omega,
              hasR2Corners_cast rfl (by omega) rfl hb_eq hc_eq
                (insert_block_yz_pp h102 (block_M2m (m := m) le_rfl (by omega)))⟩
          · by_cases h2 : q0 ≤ 2 + m
            · exact ⟨true, false, by omega, by omega,
                hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                  (insert_block_yz_pq h102 (block_M2m (m := m) (a := m + 1 - (q0 - 2)) (by omega) (by omega)))⟩
            · by_cases h3 : q0 ≤ 4 + m
              · exact ⟨true, false, by omega, by omega,
                  hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                    (insert_block_yz_pq h84 (block_M2m (m := m) (a := m + 1 - (q0 - 4)) (by omega) (by omega)))⟩
              · by_cases h4 : q0 ≤ 6 + m
                · exact ⟨true, true, by omega, by omega,
                    hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                      (insert_block_yz_pq h66 (block_M2m (m := m) (a := m + 1 - (q0 - 6)) (by omega) (by omega)))⟩
                · by_cases h5 : q0 ≤ 8 + m
                  · exact ⟨false, true, by omega, by omega,
                      hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                        (hasR2Corners_symm (insert_block_yz_pq h84 (block_M2m (m := m) (a := q0 - 8) (by omega) (by omega))))⟩
                  · by_cases h6 : q0 ≤ 10 + m
                    · exact ⟨false, true, by omega, by omega,
                        hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                          (hasR2Corners_symm (insert_block_yz_pq h102 (block_M2m (m := m) (a := q0 - 10) (by omega) (by omega))))⟩
                    · exact ⟨false, true, by omega, fun _ => rfl,
                        hasR2Corners_cast rfl (by omega) (by omega) hb_eq hc_eq
                          (hasR2Corners_symm (insert_block_yz_pp h102 (block_M2m (m := m) le_rfl (by omega))))⟩
        have hes2_spec : ∀ x ∈ erest ++ twos, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
          hes_spec x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        have h2s := h3_all_twos_halves_sum (erest ++ twos) hes2_spec
        simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum_eq hcard_sum
        exact h3_all_twos_finish (erest ++ twos) hp3 hq3 hes2_spec (by omega) (by omega)
          (by simp; omega) (by simp at h2s ⊢; omega) (by simp at h2s ⊢; omega)
          (by rw [hpart, ho3s.1, ho3s.2.1, ho3s.2.2.1, ho3s.2.2.2]
              simp only [multiset_coe_cons_eq, Multiset.coe_nil, add_zero, ← Multiset.coe_add, ← Multiset.singleton_add]; abel)
          hseed34e
    | [o5] => exfalso; simp at horest_even
    | o5 :: o6 :: orest2 =>
      have ho5 : o5 = 3 := horest3 o5 List.mem_cons_self
      have ho6 : o6 = 3 := horest3 o6 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hseed36 : ∀ q0 : ℕ, 2 ≤ q0 → q0 ≤ 17 - 2 →
          ∃ hpp hqq : Bool, (q0 = 2 → hpp = true) ∧ (q0 = 17 - 2 → hqq = true) ∧
            HasR2Corners 18 (17 - q0) q0 ({3, 3, 3, 3} + {3, 3}) (Multiset.replicate 9 2) hpp hqq true := by
        intro q0 hq0a hq0b
        have hm33 := block_Mo1o2 (o₁ := 3) (o₂ := 3) (r := 3) le_rfl le_rfl rfl rfl
        have hc9 : Multiset.replicate 6 2 + Multiset.replicate 3 2 = Multiset.replicate 9 2 := by
          rw [← Multiset.replicate_add]
        interval_cases q0
        · exact ⟨true, false, fun _ => rfl, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pp h102 hm33)⟩
        · exact ⟨true, false, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pq h102 hm33)⟩
        · exact ⟨true, false, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pq h93 hm33)⟩
        · exact ⟨true, false, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pq h84 hm33)⟩
        · exact ⟨true, false, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pq (hasR2Corners_symm h102) hm33))⟩
        · exact ⟨true, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pq h66 hm33)⟩
        · exact ⟨true, false, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pq (hasR2Corners_symm h84) hm33))⟩
        · exact ⟨false, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pq (hasR2Corners_symm h84) hm33)⟩
        · exact ⟨true, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pq h66 hm33))⟩
        · exact ⟨false, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (insert_block_yz_pq (hasR2Corners_symm h102) hm33)⟩
        · exact ⟨false, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pq h84 hm33))⟩
        · exact ⟨false, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pq h93 hm33))⟩
        · exact ⟨false, true, by decide, by decide,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pq h102 hm33))⟩
        · exact ⟨false, true, by decide, fun _ => rfl,
            hasR2Corners_cast rfl rfl rfl rfl hc9 (hasR2Corners_symm (insert_block_yz_pp h102 hm33))⟩
      have hor2_even : orest2.length % 2 = 0 := by simp at horest_even; omega
      rcases pairUpList_spec orest2 hor2_even with ⟨hp_flat, hp_sum, hp_mem, hp_half, hp_len⟩
      have hps_ok : ∀ pr ∈ pairUpList orest2, 3 ≤ pr.1 ∧ 3 ≤ pr.2 ∧ pr.1 % 2 = 1 ∧ pr.2 % 2 = 1 ∧
          pr.1 + pr.2 + 8 ≤ 2 * 17 := by
        intro pr hpr; rcases hp_mem pr hpr with ⟨m1, m2⟩
        have e1 := horest3 pr.1 (by simp [m1])
        have e2 := horest3 pr.2 (by simp [m2]); omega
      have hhalf_val := hp_half (fun v hv => by have := horest3 v (by simp [hv]); omega)
      have hafter_odd := corners_peel_odd_list (pairUpList orest2) (d := 18) (cur := 17) (k := 9)
        (b0 := ({3, 3, 3, 3} : Multiset ℕ) + {3, 3}) (by omega) (by omega) hps_ok hseed36
      have h2s := h3_all_twos_halves_sum (evens4 ++ twos) hes_spec
      have hma := hmap_add (pairUpList orest2)
      have hge_or2 := hsum_ge_2len orest2 (fun x hx => by have := horest3 x (by simp [hx]); omega)
      simp only [List.sum_cons, List.length_cons] at hsum_eq hcard_sum
      exact h3_all_twos_finish (evens4 ++ twos) hp3 hq3 hes_spec (by omega)
        (by rw [hma, hp_sum]; clear * - hhalf_val hp_len hge_or2; omega)
        (by rw [hp_sum]; simp; clear * - ho3s ho5 ho6 hd hsum_eq; omega)
        (by rw [hma]; simp at h2s ⊢; clear * - ho3s ho5 ho6 hhalf_val hp_len h2s hsum_eq hcard_sum hrh; omega)
        (by simp at h2s ⊢; clear * - ho3s ho5 ho6 hhalf_val h2s hsum_eq; omega)
        (by rw [hp_flat, hpart, ho3s.1, ho3s.2.1, ho3s.2.2.1, ho3s.2.2.2, ho5, ho6]
            simp only [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
        hafter_odd

/-- Complete analytical solver for `H3` `C = (2^k)` (`d = 2 * k`, `p + q < d`, `3 ≤ p`, `3 ≤ q`,
    `b.card + k = p + q - 2`, all parts of `b` `≥ 2`, `b.sum = 2 * k`). -/
private lemma h3_all_twos {d p q k : ℕ} {b : Multiset ℕ}
    (hd : d = 2 * k) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hs : p + q < d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hbsum : b.sum = d) (hrh : b.card + k = p + q - 2) :
    HasR2Corners d p q b (Multiset.replicate k 2) false false true := by
  let L := b.sort (· ≥ ·)
  have hL_coe : (L : Multiset ℕ) = b := b.sort_eq (· ≥ ·)
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx => hb2 x (hL_coe ▸ Multiset.mem_coe.mpr hx)
  let odds := L.filter (fun x => x % 2 = 1)
  let evens4 := L.filter (fun x => x % 2 = 0 ∧ 4 ≤ x)
  let twos := L.filter (fun x => x = 2)
  have hpart : b = (odds : Multiset ℕ) + (evens4 : Multiset ℕ) + (twos : Multiset ℕ) := by
    rw [← hL_coe]
    have hsplit : ∀ (M : List ℕ), (∀ x ∈ M, 2 ≤ x) →
        (M : Multiset ℕ) = (M.filter (fun x => x % 2 = 1) : Multiset ℕ) +
          (M.filter (fun x => x % 2 = 0 ∧ 4 ≤ x) : Multiset ℕ) +
          (M.filter (fun x => x = 2) : Multiset ℕ) := by
      intro M; induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        have hx2 := hM x (List.mem_cons_self)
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
    exact hsplit L hL_ge2
  have hodds_sort : odds.Pairwise (· ≥ ·) := (Multiset.pairwise_sort b (· ≥ ·)).filter _
  have hevens_sort : evens4.Pairwise (· ≥ ·) := (Multiset.pairwise_sort b (· ≥ ·)).filter _
  have hodds_spec : ∀ x ∈ odds, 3 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rcases List.mem_filter.mp hx with ⟨hm, hp⟩; have := hL_ge2 x hm; simp at hp; omega
  have hevens_spec : ∀ x ∈ evens4, 4 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rcases List.mem_filter.mp hx with ⟨_, hp⟩; simp at hp; omega
  have htwos_spec : ∀ x ∈ twos, x = 2 := fun x hx => by
    rcases List.mem_filter.mp hx with ⟨_, hp⟩; simpa using hp
  have hodds_even_len : odds.length % 2 = 0 := by
    have hsum_all : odds.sum + evens4.sum + twos.sum = 2 * k := by
      have := congrArg Multiset.sum hpart; simp only [Multiset.sum_add, Multiset.sum_coe] at this; omega
    have hev_mod : ∀ M : List ℕ, (∀ x ∈ M, x % 2 = 0) → M.sum % 2 = 0 := fun M => by
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM; simp only [List.sum_cons]
        have := hM x (List.mem_cons_self)
        have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)); omega
    have hodd_mod : ∀ M : List ℕ, (∀ x ∈ M, x % 2 = 1) → M.sum % 2 = M.length % 2 := fun M => by
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM; simp only [List.sum_cons, List.length_cons]
        have := hM x (List.mem_cons_self)
        have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)); omega
    have h1 := hev_mod evens4 (fun x hx => (hevens_spec x hx).2)
    have h2 := hev_mod twos (fun x hx => by have := htwos_spec x hx; omega)
    have h3 := hodd_mod odds (fun x hx => (hodds_spec x hx).2); omega
  match odds with
  | [] =>
    exact h3_all_twos_0odds hd hp3 hq3 hs hbsum hrh (by rw [hpart]; simp) hevens_sort hevens_spec htwos_spec
  | [o1] => exfalso; simp at hodds_even_len
  | [o1, o2] =>
    have hge12 : o2 ≤ o1 := (List.pairwise_cons.mp hodds_sort).1 o2 List.mem_cons_self
    exact h3_all_twos_2odds hd hp3 hq3 hs hbsum hrh
      (hodds_spec o1 List.mem_cons_self)
      (hodds_spec o2 (by simp)) hge12
      (by rw [hpart]; simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.insert_eq_cons]; rfl) hevens_spec htwos_spec
  | [o1, o2, o3] => exfalso; simp at hodds_even_len
  | o1 :: o2 :: o3 :: o4 :: orest =>
    have hsort4 : o1 ≥ o2 ∧ o2 ≥ o3 ∧ o3 ≥ o4 ∧ ∀ x ∈ orest, 3 ≤ x ∧ x % 2 = 1 ∧ x ≤ o4 := by
      rcases List.pairwise_cons.mp hodds_sort with ⟨h1, hs2⟩
      rcases List.pairwise_cons.mp hs2 with ⟨h2, hs3⟩
      rcases List.pairwise_cons.mp hs3 with ⟨h3, hs4⟩
      rcases List.pairwise_cons.mp hs4 with ⟨h4, _⟩
      exact ⟨h1 o2 (by simp), h2 o3 (by simp), h3 o4 (by simp), fun x hx =>
        let s := hodds_spec x (by simp [hx]); ⟨s.1, s.2, h4 x hx⟩⟩
    exact h3_all_twos_4odds hd hp3 hq3 hs hbsum hrh
      (hodds_spec o1 List.mem_cons_self)
      (hodds_spec o2 (by simp))
      (hodds_spec o3 (by simp))
      (hodds_spec o4 (by simp)) hsort4
      (by simp at hodds_even_len; omega)
      (by rw [hpart]; simp only [multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
      hevens_spec htwos_spec

/-- Concrete `Fin 6` `((3, 3), (3, 3), (3, 3))` base with two disjoint lifted `(3, 3)` darts
    disjoint from all three corners `(g₁, g₂, e_pp, e_qq, e_pq)`. -/
private lemma eq_bc_fin6_lifted (t₁ t₂ : ℕ) :
    HasR2Corners (6 + t₁ + t₂) 3 3 {3 + t₁, 3 + t₂} {3 + t₁, 3 + t₂} true true true := by
  -- Track (x, y, z, g1, g2, u1, u2, epp, eqq, epq) where {g1, g2, epp, eqq, epq} ∩ {u1, u2} = ∅!
  have hbase : ∃ (x y z : Perm (Fin 6)) (g₁ g₂ u₁ u₂ epp eqq epq : Fin 6),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (6 - 3 - 3) 1 ∧
      fullCycleType y = {3, 3} ∧ fullCycleType z = {3, 3} ∧
      oL x g₁ = 3 ∧ oL x g₂ = 3 ∧ ¬ x.SameCycle g₁ g₂ ∧
      (y epp ≠ epp ∧ x.SameCycle g₁ epp ∧ x.SameCycle g₁ (y epp)) ∧
      (y eqq ≠ eqq ∧ x.SameCycle g₂ eqq ∧ x.SameCycle g₂ (y eqq)) ∧
      (y epq ≠ epq ∧ x.SameCycle g₁ epq ∧ x.SameCycle g₂ (y epq)) ∧
      oL y u₁ = 3 ∧ oL z u₁ = 3 ∧ oL y u₂ = 3 ∧ oL z u₂ = 3 ∧
      ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
      u₁ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin 6)) ∧
      u₂ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin 6)) := by
    let x : Perm (Fin 6) := ⟨![5, 3, 0, 4, 1, 2], ![2, 4, 5, 1, 3, 0], by decide, by decide⟩
    let y : Perm (Fin 6) := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
    let z : Perm (Fin 6) := ⟨![1, 3, 4, 0, 5, 2], ![3, 0, 5, 1, 2, 4], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
      fin_cases v
      · exact ⟨[], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, false], by decide⟩
      · exact ⟨[true, false], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[false], by decide⟩
    )
    have hcx := fullCycleType_of_cycles x ([[0, 5, 2], [1, 3, 4]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 1, 3], [2, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    -- g1=2, g2=3, u1=1, u2=5, epp=2, eqq=3, epq=0: {g1,g2,epp,eqq,epq} = {0,2,3}, disjoint from {1,5}!
    refine ⟨x, y, z, 2, 3, 1, 5, 2, 3, 0, hxyz, htr, by rw [hcx.1]; decide, by rw [hcy.1]; decide, by rw [hcz.1]; decide,
      hcx.2.1 [0, 5, 2] (by decide) 2 (by decide),
      hcx.2.1 [1, 3, 4] (by decide) 3 (by decide),
      hcx.2.2.2 [0, 5, 2] [1, 3, 4] (by decide) (by decide) (by decide) 2 3 (by decide) (by decide),
      ⟨by decide, hcx.2.2.1 [0, 5, 2] (by decide) 2 2 (by decide) (by decide),
        hcx.2.2.1 [0, 5, 2] (by decide) 2 (y 2) (by decide) (by decide)⟩,
      ⟨by decide, hcx.2.2.1 [1, 3, 4] (by decide) 3 3 (by decide) (by decide),
        hcx.2.2.1 [1, 3, 4] (by decide) 3 (y 3) (by decide) (by decide)⟩,
      ⟨by decide, hcx.2.2.1 [0, 5, 2] (by decide) 2 0 (by decide) (by decide),
        hcx.2.2.1 [1, 3, 4] (by decide) 3 (y 0) (by decide) (by decide)⟩,
      hcy.2.1 [0, 1, 2] (by decide) 1 (by decide), hcz.2.1 [0, 1, 3] (by decide) 1 (by decide),
      hcy.2.1 [3, 4, 5] (by decide) 5 (by decide), hcz.2.1 [2, 4, 5] (by decide) 5 (by decide),
      hcy.2.2.2 [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) 1 5 (by decide) (by decide),
      hcz.2.2.2 [0, 1, 3] [2, 4, 5] (by decide) (by decide) (by decide) 1 5 (by decide) (by decide),
      by decide, by decide⟩
  -- Helper: single lift_opA step on u1 preserving u2 and all 5 disjoint witnesses
  have step_u1 : ∀ {d w₁ w₂ : ℕ}, 6 ≤ d →
      (∃ (x y z : Perm (Fin d)) (g₁ g₂ u₁ u₂ epp eqq epq : Fin d),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (d - 3 - 3) 1 ∧
        fullCycleType y = {w₁, w₂} ∧ fullCycleType z = {w₁, w₂} ∧
        oL x g₁ = 3 ∧ oL x g₂ = 3 ∧ ¬ x.SameCycle g₁ g₂ ∧
        (y epp ≠ epp ∧ x.SameCycle g₁ epp ∧ x.SameCycle g₁ (y epp)) ∧
        (y eqq ≠ eqq ∧ x.SameCycle g₂ eqq ∧ x.SameCycle g₂ (y eqq)) ∧
        (y epq ≠ epq ∧ x.SameCycle g₁ epq ∧ x.SameCycle g₂ (y epq)) ∧
        oL y u₁ = w₁ ∧ oL z u₁ = w₁ ∧ oL y u₂ = w₂ ∧ oL z u₂ = w₂ ∧
        ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
        u₁ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin d)) ∧
        u₂ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin d))) →
      (∃ (x y z : Perm (Fin (d + 1))) (g₁ g₂ u₁ u₂ epp eqq epq : Fin (d + 1)),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (d + 1 - 3 - 3) 1 ∧
        fullCycleType y = {w₁ + 1, w₂} ∧ fullCycleType z = {w₁ + 1, w₂} ∧
        oL x g₁ = 3 ∧ oL x g₂ = 3 ∧ ¬ x.SameCycle g₁ g₂ ∧
        (y epp ≠ epp ∧ x.SameCycle g₁ epp ∧ x.SameCycle g₁ (y epp)) ∧
        (y eqq ≠ eqq ∧ x.SameCycle g₂ eqq ∧ x.SameCycle g₂ (y eqq)) ∧
        (y epq ≠ epq ∧ x.SameCycle g₁ epq ∧ x.SameCycle g₂ (y epq)) ∧
        oL y u₁ = w₁ + 1 ∧ oL z u₁ = w₁ + 1 ∧ oL y u₂ = w₂ ∧ oL z u₂ = w₂ ∧
        ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
        u₁ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (d + 1))) ∧
        u₂ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (d + 1)))) := by
    rintro d w₁ w₂ hd ⟨x, y, z, g₁, g₂, u₁, u₂, epp, eqq, epq, hxyz, htr, hfx, hfy, hfz,
      hg₁, hg₂, hns, hpp, hqq, hpq, hyu1, hzu1, hyu2, hzu2, hny12, hnz12, hnot1, hnot2⟩
    have hA := lift_opA hxyz htr u₁
    set t := swap u₁.succ (0 : Fin (d + 1))
    set x' := t * ext0 x * t
    set y' := t * ext0 y
    set z' := ext0 z * t
    rcases hA with ⟨hxyz', htr', hfx', hfy', hfz', hy_oth, hy_sm, hz_oth, hz_sm⟩
    have hfx1 : fullCycleType x' = 3 ::ₘ 3 ::ₘ Multiset.replicate (d + 1 - 3 - 3) 1 := by
      rw [hfx', hfx, show d + 1 - 3 - 3 = (d - 3 - 3) + 1 by omega,
        Multiset.replicate_add, Multiset.replicate_one]
      simp only [← Multiset.singleton_add]; abel
    have hfy1 : fullCycleType y' = {w₁ + 1, w₂} := by
      rw [hyu1, hfy] at hfy'
      exact add_right_cancel (b := {w₁}) (by rw [hfy']; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    have hfz1 : fullCycleType z' = {w₁ + 1, w₂} := by
      rw [hzu1, hfz] at hfz'
      exact add_right_cancel (b := {w₁}) (by rw [hfz']; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
    have ht_of_ne : ∀ w : Fin d, w ≠ u₁ → t w.succ = w.succ := fun w hw =>
      swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hw) (Fin.succ_ne_zero _)
    have hne_g1 : g₁ ≠ u₁ := fun h => hnot1 (by simp [h])
    have hne_g2 : g₂ ≠ u₁ := fun h => hnot1 (by simp [h])
    have hne_pp : epp ≠ u₁ := fun h => hnot1 (by simp [h])
    have hne_qq : eqq ≠ u₁ := fun h => hnot1 (by simp [h])
    have hne_pq : epq ≠ u₁ := fun h => hnot1 (by simp [h])
    have hsc_y' : ∀ (g e : Fin d), g ≠ u₁ → e ≠ u₁ → x.SameCycle g (y e) → x'.SameCycle g.succ (y' e.succ) := by
      intro g e hg he hsc
      simp only [y', Perm.mul_apply, ext0_succ]
      rw [hconj, ← ht_of_ne g hg, arc_sameCycle_conj_iff, ext0_sameCycle_succ]; exact hsc
    have hne_y' : ∀ e : Fin d, e ≠ u₁ → y e ≠ e → y' e.succ ≠ e.succ := by
      intro e he hye heq
      simp only [y', Perm.mul_apply, ext0_succ] at heq
      have h1 := congrArg t heq
      rw [show t (t (y e).succ) = (y e).succ by simp [t], ht_of_ne e he] at h1
      exact hye (Fin.succ_injective _ h1)
    refine ⟨x', y', z', g₁.succ, g₂.succ, u₁.succ, u₂.succ, epp.succ, eqq.succ, epq.succ,
      hxyz', htr', hfx1, hfy1, hfz1,
      by rw [hconj, ← ht_of_ne g₁ hne_g1, arc_oL_conj, ext0_oL_succ, hg₁],
      by rw [hconj, ← ht_of_ne g₂ hne_g2, arc_oL_conj, ext0_oL_succ, hg₂],
      by rw [hconj, ← ht_of_ne g₁ hne_g1, ← ht_of_ne g₂ hne_g2, arc_sameCycle_conj_iff, ext0_sameCycle_succ]; exact hns,
      ⟨hne_y' epp hne_pp hpp.1,
        by rw [hconj, ← ht_of_ne g₁ hne_g1, ← ht_of_ne epp hne_pp, arc_sameCycle_conj_iff, ext0_sameCycle_succ]; exact hpp.2.1,
        hsc_y' g₁ epp hne_g1 hne_pp hpp.2.2⟩,
      ⟨hne_y' eqq hne_qq hqq.1,
        by rw [hconj, ← ht_of_ne g₂ hne_g2, ← ht_of_ne eqq hne_qq, arc_sameCycle_conj_iff, ext0_sameCycle_succ]; exact hqq.2.1,
        hsc_y' g₂ eqq hne_g2 hne_qq hqq.2.2⟩,
      ⟨hne_y' epq hne_pq hpq.1,
        by rw [hconj, ← ht_of_ne g₁ hne_g1, ← ht_of_ne epq hne_pq, arc_sameCycle_conj_iff, ext0_sameCycle_succ]; exact hpq.2.1,
        hsc_y' g₂ epq hne_g2 hne_pq hpq.2.2⟩,
      (hy_sm u₁ (Perm.SameCycle.refl y u₁)).1.trans (by rw [hyu1]),
      (hz_sm u₁ (Perm.SameCycle.refl z u₁)).1.trans (by rw [hzu1]),
      (hy_oth u₂ hny12).1.trans hyu2, (hz_oth u₂ hnz12).1.trans hzu2,
      (hy_oth u₂ hny12).2, (hz_oth u₂ hnz12).2,
      by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
         exact hnot1 (by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hm with h | h | h | h | h <;>
           simp [Fin.succ_injective _ h]),
      by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
         exact hnot2 (by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hm with h | h | h | h | h <;>
           simp [Fin.succ_injective _ h])⟩
  -- Iterate t1 times on u1, swap u1 ↔ u2, iterate t2 times on u2!
  have h1 : ∃ (x y z : Perm (Fin (6 + t₁))) (g₁ g₂ u₁ u₂ epp eqq epq : Fin (6 + t₁)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (6 + t₁ - 3 - 3) 1 ∧
      fullCycleType y = {3 + t₁, 3} ∧ fullCycleType z = {3 + t₁, 3} ∧
      oL x g₁ = 3 ∧ oL x g₂ = 3 ∧ ¬ x.SameCycle g₁ g₂ ∧
      (y epp ≠ epp ∧ x.SameCycle g₁ epp ∧ x.SameCycle g₁ (y epp)) ∧
      (y eqq ≠ eqq ∧ x.SameCycle g₂ eqq ∧ x.SameCycle g₂ (y eqq)) ∧
      (y epq ≠ epq ∧ x.SameCycle g₁ epq ∧ x.SameCycle g₂ (y epq)) ∧
      oL y u₁ = 3 + t₁ ∧ oL z u₁ = 3 + t₁ ∧ oL y u₂ = 3 ∧ oL z u₂ = 3 ∧
      ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
      u₁ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (6 + t₁))) ∧
      u₂ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (6 + t₁))) := by
    induction t₁ with
    | zero => exact hbase
    | succ k ih => exact step_u1 (d := 6 + k) (by omega) ih
  have h1_swap : ∃ (x y z : Perm (Fin (6 + t₁))) (g₁ g₂ u₁ u₂ epp eqq epq : Fin (6 + t₁)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (6 + t₁ - 3 - 3) 1 ∧
      fullCycleType y = {3, 3 + t₁} ∧ fullCycleType z = {3, 3 + t₁} ∧
      oL x g₁ = 3 ∧ oL x g₂ = 3 ∧ ¬ x.SameCycle g₁ g₂ ∧
      (y epp ≠ epp ∧ x.SameCycle g₁ epp ∧ x.SameCycle g₁ (y epp)) ∧
      (y eqq ≠ eqq ∧ x.SameCycle g₂ eqq ∧ x.SameCycle g₂ (y eqq)) ∧
      (y epq ≠ epq ∧ x.SameCycle g₁ epq ∧ x.SameCycle g₂ (y epq)) ∧
      oL y u₁ = 3 ∧ oL z u₁ = 3 ∧ oL y u₂ = 3 + t₁ ∧ oL z u₂ = 3 + t₁ ∧
      ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
      u₁ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (6 + t₁))) ∧
      u₂ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (6 + t₁))) := by
    rcases h1 with ⟨x, y, z, g₁, g₂, u₁, u₂, epp, eqq, epq, r1, r2, r3, r4, r5, r6, r7, r8,
      r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩
    refine ⟨x, y, z, g₁, g₂, u₂, u₁, epp, eqq, epq, r1, r2, r3,
      by rw [r4, Multiset.pair_comm], by rw [r5, Multiset.pair_comm], r6, r7, r8,
      r9, r10, r11, r14, r15, r12, r13, fun h => r16 h.symm, fun h => r17 h.symm, r19, r18⟩
  have h2 : ∃ (x y z : Perm (Fin (6 + t₁ + t₂))) (g₁ g₂ u₁ u₂ epp eqq epq : Fin (6 + t₁ + t₂)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 3 ::ₘ 3 ::ₘ Multiset.replicate (6 + t₁ + t₂ - 3 - 3) 1 ∧
      fullCycleType y = {3 + t₂, 3 + t₁} ∧ fullCycleType z = {3 + t₂, 3 + t₁} ∧
      oL x g₁ = 3 ∧ oL x g₂ = 3 ∧ ¬ x.SameCycle g₁ g₂ ∧
      (y epp ≠ epp ∧ x.SameCycle g₁ epp ∧ x.SameCycle g₁ (y epp)) ∧
      (y eqq ≠ eqq ∧ x.SameCycle g₂ eqq ∧ x.SameCycle g₂ (y eqq)) ∧
      (y epq ≠ epq ∧ x.SameCycle g₁ epq ∧ x.SameCycle g₂ (y epq)) ∧
      oL y u₁ = 3 + t₂ ∧ oL z u₁ = 3 + t₂ ∧ oL y u₂ = 3 + t₁ ∧ oL z u₂ = 3 + t₁ ∧
      ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
      u₁ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (6 + t₁ + t₂))) ∧
      u₂ ∉ ({g₁, g₂, epp, eqq, epq} : Finset (Fin (6 + t₁ + t₂))) := by
    induction t₂ with
    | zero => exact h1_swap
    | succ k ih => exact step_u1 (d := 6 + t₁ + k) (by omega) ih
  rcases h2 with ⟨x, y, z, g₁, g₂, _, _, epp, eqq, epq, hxyz, htr, hfx, hfy, hfz,
    hg₁, hg₂, hns, hpp, hqq, hpq, _⟩
  exact ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, by rw [hfy, Multiset.pair_comm], by rw [hfz, Multiset.pair_comm],
    hg₁, hg₂, hns, fun _ => ⟨epp, hpp⟩, fun _ => ⟨eqq, hqq⟩, fun _ => ⟨epq, hpq⟩⟩

/-- Complete analytical solver for `H3` `B = C` (`p ≥ q ≥ 3`, `b.card + b.card = p + q - 2`,
    at least two elements of `b` `≥ 3`, all elements `≥ 2`). -/
private lemma h3_eq_bc {d p q : ℕ} {b : Multiset ℕ}
    (hq3 : 3 ≤ q) (hpq : q ≤ p) (_hs : p + q < d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hbsum : b.sum = d) (hrh : b.card + b.card = p + q - 2)
    (h2ge3 : 2 ≤ (b.filter (3 ≤ ·)).card) :
    HasR2Corners d p q b b true true true := by
  let L := b.sort (· ≥ ·)
  have hL_coe : (L : Multiset ℕ) = b := b.sort_eq (· ≥ ·)
  have hL_sort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort b (· ≥ ·)
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx => hb2 x (hL_coe ▸ Multiset.mem_coe.mpr hx)
  -- Since at least 2 elements are ≥ 3 and L is sorted descending, L = b1 :: b2 :: rest with b1 ≥ b2 ≥ 3!
  match L with
  | [] => exfalso; rw [← hL_coe] at h2ge3; simp at h2ge3
  | [x] =>
    exfalso
    rw [← hL_coe, multiset_coe_cons_eq, Multiset.coe_nil, Multiset.filter_cons, Multiset.filter_zero] at h2ge3
    split_ifs at h2ge3 <;> simp at h2ge3
  | b1 :: b2 :: rest =>
    have hb1_3 : 3 ≤ b1 ∧ 3 ≤ b2 := by
      have hge12 : b1 ≥ b2 := (List.pairwise_cons.mp hL_sort).1 b2 List.mem_cons_self
      have hge2r : ∀ x ∈ rest, b2 ≥ x := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1
      by_contra hlt
      push Not at hlt
      have hb2_lt : b2 < 3 := by omega
      have hflt : (b.filter (3 ≤ ·)).card ≤ 1 := by
        rw [← hL_coe, Multiset.filter_coe, Multiset.coe_card]
        have hrf : rest.filter (fun x => decide (3 ≤ x)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro x hx; have := hge2r x hx; simp; omega
        simp [List.filter_cons, hrf]; split_ifs <;> (try simp; try omega)
      omega
    have hrest_ge2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hL_ge2 x (by simp [hx])
    have hrest_len : rest.length = (p - q) / 2 + (q - 3) := by
      have hc := congrArg Multiset.card hL_coe; simp at hc; omega
    have hpq_even : (p - q) % 2 = 0 := by omega
    have hsum_r : b1 + b2 + rest.sum = d := by
      have hs' := congrArg Multiset.sum hL_coe; simp at hs'; omega
    -- Insert `t_pp = (p - q) / 2` elements of `rest` on (p, p) (+2, 0), and `t_pq = q - 3` on (p, q) (+1, +1)!
    have insert_list : ∀ (ms : List ℕ) (t_pp : ℕ), t_pp ≤ ms.length → (∀ x ∈ ms, 2 ≤ x) →
        ∀ {d0 p0 q0 : ℕ} {b0 : Multiset ℕ}, p0 + q0 ≤ d0 →
        HasR2Corners d0 p0 q0 b0 b0 true true true →
        HasR2Corners (d0 + ms.sum) (p0 + 2 * t_pp + (ms.length - t_pp)) (q0 + (ms.length - t_pp))
          (b0 + (ms : Multiset ℕ)) (b0 + (ms : Multiset ℕ)) true true true := by
      intro ms
      induction ms with
      | nil =>
        intro t_pp ht _ d0 p0 q0 b0 _ hb0
        have ht0 : t_pp = 0 := by simp at ht; omega
        subst ht0; simpa using hb0
      | cons m xs ih =>
        intro t_pp ht hms d0 p0 q0 b0 hpq0 hb0
        have hm2 := hms m (List.mem_cons_self)
        have hxs := fun x hx => hms x (List.mem_cons_of_mem _ hx)
        by_cases ht0 : t_pp = 0
        · subst ht0
          have hins := insert_block_yz_pq hb0 (block_Mm hm2)
          have hrec := ih 0 (Nat.zero_le _) hxs (by omega) hins
          refine hasR2Corners_cast (by simp; omega) (by simp; omega) (by simp; omega) ?_ ?_ hrec <;>
            (simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel)
        · have hins := insert_block_yz_pp hb0 (block_Mm hm2)
          have hrec := ih (t_pp - 1) (by simp at ht; omega) hxs (by omega) hins
          refine hasR2Corners_cast (by simp; omega) (by simp; omega) (by simp; omega) ?_ ?_ hrec <;>
            (simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel)
    have h0 := eq_bc_fin6_lifted (b1 - 3) (b2 - 3)
    have hres := insert_list rest ((p - q) / 2) (by omega) hrest_ge2 (by omega) h0
    refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ hres <;>
      (rw [← hL_coe, show 3 + (b1 - 3) = b1 by omega, show 3 + (b2 - 3) = b2 by omega];
       simp only [multiset_coe_cons_eq, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)

/-- Decompose a degree-`d` branch `a` with `r(a) = 2`, `2 ∉ a`, `3 ≤ a.card` as `{p, q, 1^s}`. -/
private lemma h3_r1_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha3 : 3 ≤ a.card)
    (hra2 : (a.filter (2 ≤ ·)).card = 2) (h2a : 2 ∉ a) :
    ∃ p q s : ℕ, 3 ≤ q ∧ q ≤ p ∧ 1 ≤ s ∧ p + q + s = d ∧
      a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
  have ha_pos : ∀ x ∈ a, 1 ≤ x := fun x hx => ha.1 x hx
  have hsplit : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ 2 ≤ x) :=
    (Multiset.filter_add_not (2 ≤ ·) a).symm
  have hcard2 : (a.filter (2 ≤ ·)).card = 2 := hra2
  rcases Multiset.card_eq_two.mp hcard2 with ⟨u, v, huv⟩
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

/-- Concrete `Fin 6` base `({3, 2, 1}, {6}, {4, 2})` with `HasR2PQ`. -/
private lemma arc_base_fin6_c4_pq : HasR2PQ 6 3 2 4 1 6 0 := by
  let x : Perm (Fin 6) :=
    ⟨![2, 3, 0, 5, 4, 1], ![2, 5, 0, 1, 4, 3], by decide, by decide⟩
  let y : Perm (Fin 6) :=
    ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩
  let z : Perm (Fin 6) :=
    ⟨![1, 4, 5, 0, 3, 2], ![3, 0, 5, 4, 1, 2], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
    fin_cases v
    · exact ⟨[], by decide⟩
    · exact ⟨[true], by decide⟩
    · exact ⟨[false], by decide⟩
    · exact ⟨[true, false], by decide⟩
    · exact ⟨[true, true, false], by decide⟩
    · exact ⟨[false, true, false], by decide⟩)
  have hx6 : x ^ 6 = 1 := by decide
  have hy6 : y ^ 6 = 1 := by decide
  have hz4 : z ^ 4 = 1 := by decide
  have hfx : fullCycleType x = {3, 2, 1} := arc_fullCycleType_of_pow_one x (by omega) hx6 _ (by decide)
  have hfy : fullCycleType y = {6} := arc_fullCycleType_of_pow_one y (by omega) hy6 _ (by decide)
  have hfz : fullCycleType z = {4, 2} := arc_fullCycleType_of_pow_one z (by omega) hz4 _ (by decide)
  have hns : ¬ x.SameCycle 1 2 := by
    intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
    have : x ^ k = x ^ (k % 6) := by
      conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, hx6, one_pow, one_mul]
    rw [this] at hk
    have hno : ∀ j : Fin 6, (x ^ (j : ℕ)) 1 ≠ 2 := by decide
    exact hno ⟨k % 6, Nat.mod_lt _ (by omega)⟩ hk
  refine ⟨x, y, z, 1, 2, 4, hxyz, htr, ?_, ?_, ?_,
    arc_oL_of_pow_one x (by omega) hx6 1 3 (by decide),
    arc_oL_of_pow_one x (by omega) hx6 2 2 (by decide), hns,
    by decide, arc_oL_of_pow_one y (by omega) hy6 1 6 (by decide), ⟨3, by decide⟩,
    by decide, by decide, arc_oL_of_pow_one z (by omega) hz4 4 4 (by decide)⟩
  · simpa using hfx
  · simpa using hfy
  · simpa using hfz

/-- Concrete `Fin 8` base `({5, 2, 1}, {6, 2}, {4, 2, 2})` with `HasR2PPQ`. -/
private lemma arc_base_fin8_c4_ppq : HasR2PPQ 8 5 2 4 2 6 {2} := by
  let x : Perm (Fin 8) :=
    ⟨![7, 3, 2, 0, 1, 6, 5, 4], ![3, 4, 2, 1, 7, 6, 5, 0], by decide, by decide⟩
  let y : Perm (Fin 8) :=
    ⟨![1, 2, 3, 4, 5, 0, 7, 6], ![5, 0, 1, 2, 3, 4, 7, 6], by decide, by decide⟩
  let z : Perm (Fin 8) :=
    ⟨![2, 3, 1, 0, 6, 7, 4, 5], ![3, 2, 0, 1, 6, 7, 4, 5], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => by
    fin_cases v
    · exact ⟨[], by decide⟩
    · exact ⟨[true], by decide⟩
    · exact ⟨[true, true], by decide⟩
    · exact ⟨[false, true], by decide⟩
    · exact ⟨[false, false], by decide⟩
    · exact ⟨[true, false, false], by decide⟩
    · exact ⟨[true, false], by decide⟩
    · exact ⟨[false], by decide⟩)
  have hx10 : x ^ 10 = 1 := by decide
  have hy6 : y ^ 6 = 1 := by decide
  have hz4 : z ^ 4 = 1 := by decide
  have hfx : fullCycleType x = {5, 2, 1} := arc_fullCycleType_of_pow_one x (by omega) hx10 _ (by decide)
  have hfy : fullCycleType y = {6, 2} := arc_fullCycleType_of_pow_one y (by omega) hy6 _ (by decide)
  have hfz : fullCycleType z = {4, 2, 2} := arc_fullCycleType_of_pow_one z (by omega) hz4 _ (by decide)
  have hns : ¬ x.SameCycle 3 5 := by
    intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
    have : x ^ k = x ^ (k % 10) := by
      conv_lhs => rw [← Nat.div_add_mod k 10, pow_add, pow_mul, hx10, one_pow, one_mul]
    rw [this] at hk
    have hno : ∀ j : Fin 10, (x ^ (j : ℕ)) 3 ≠ 5 := by decide
    exact hno ⟨k % 10, Nat.mod_lt _ (by omega)⟩ hk
  refine ⟨x, y, z, 3, 4, 5, 0, hxyz, htr, ?_, ?_, ?_,
    arc_oL_of_pow_one x (by omega) hx10 3 5 (by decide), ⟨3, by decide⟩,
    arc_oL_of_pow_one x (by omega) hx10 5 2 (by decide), hns,
    by decide, by decide, by decide,
    arc_oL_of_pow_one y (by omega) hy6 3 6 (by decide), ⟨3, by decide⟩,
    by decide, by decide, by decide,
    arc_oL_of_pow_one z (by omega) hz4 0 4 (by decide)⟩
  · simpa using hfx
  · simpa using hfy
  · simpa using hfz

/-- Parity-agnostic `BOTH_C2K` solver when `5 ≤ c0` (`b0 % 2 = c0 % 2` holds from `b0 + 2j = c0 + 2k`). -/
private lemma arc_solve_both_c2k_ge5_any {d p q s b0 c0 j k : ℕ}
    (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hc5 : 5 ≤ c0) (hcb : c0 ≤ b0) (hj2 : 2 ≤ j)
    (hbd : b0 + 2 * j = d) (hcd : c0 + 2 * k = d)
    (hrh : (j + 1) + (k + 1) = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b0 ::ₘ Multiset.replicate j 2 ∧
      fullCycleType z = c0 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hs_eq : d - p - q = s := by omega
  set tA := c0 - 5
  set tWA := (b0 - c0) / 2
  by_cases hdiff : p - q ≤ tWA
  · set tQ := (tWA + q - p) / 2
    set tP := tWA - tQ
    have h1 := arc_pq_opA_iter tA (by omega) arc_base_fin5_pq
    have h2 := arc_pq_opWA_P_iter tP (by omega) h1
    have h3 := arc_pq_opWA_Q_iter tQ (by omega) h2
    have h4 := arc_vsplit_2_PQ_iter j (by omega) h3
    have h5 : HasR2PQ d p q c0 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 5 + tA + 2 * tP + 2 * tQ + 2 * j = d := by omega
      have hp_eq : 2 + tP + j = p := by omega
      have hq_eq : 2 + tQ + j = q := by omega
      have hc_eq : 5 + tA = c0 := by omega
      have hk_eq : 0 + tP + tQ + j = k := by omega
      have hw_eq : 5 + tA + 2 * tP + 2 * tQ = b0 := by omega
      have h4' := hasR2PQ_cast hd_eq h4
      rw [hw_eq, hp_eq, hq_eq, hc_eq, hk_eq, add_zero] at h4'
      exact h4'
    simpa [hs_eq] using hasR2PQ_to_realizable h5
  · set tPP := (p - q - tWA - 2) / 2
    set tPQ := q - 2
    have h1 := arc_ppq_opA_iter tA (by omega) arc_base_fin7_c5_ppq
    have h2 := arc_ppq_opWA_P_iter tWA (by omega) h1
    have h3 := arc_vsplit_2_PP_iter tPP (by omega) h2
    have h4 := arc_vsplit_2_PQ_iter tPQ (by omega) (hasR2PPQ_to_pq h3)
    have h5 : HasR2PQ d p q c0 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 7 + tA + 2 * tWA + 2 * tPP + 2 * tPQ = d := by omega
      have hp_eq : 4 + tWA + 2 * tPP + tPQ = p := by omega
      have hq_eq : 2 + tPQ = q := by omega
      have hc_eq : 5 + tA = c0 := by omega
      have hk_eq : 1 + tWA + tPP + tPQ = k := by omega
      have hw_eq : 5 + tA + 2 * tWA = b0 := by omega
      have hbr_eq : Multiset.replicate tPQ 2 + (Multiset.replicate tPP 2 + {2}) =
          Multiset.replicate j 2 := by
        have hj_eq : tPQ + tPP + 1 = j := by omega
        rw [← hj_eq, Multiset.replicate_add, Multiset.replicate_add]
        simp only [Multiset.replicate_one]; ac_rfl
      have h4' := hasR2PQ_cast hd_eq h4
      rw [hw_eq, hp_eq, hq_eq, hc_eq, hk_eq, hbr_eq] at h4'
      exact h4'
    simpa [hs_eq] using hasR2PQ_to_realizable h5

/-- `BOTH_C2K` solver for `c0 = 4` (even `b0 ≥ 6`). -/
private lemma arc_solve_both_c2k_c4 {d p q s b0 j k : ℕ}
    (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hb6 : 6 ≤ b0) (hj2 : 2 ≤ j)
    (hbd : b0 + 2 * j = d) (hcd : 4 + 2 * k = d)
    (hrh : (j + 1) + (k + 1) = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b0 ::ₘ Multiset.replicate j 2 ∧
      fullCycleType z = 4 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hs_eq : d - p - q = s := by omega
  set tWA := (b0 - 6) / 2
  by_cases hdiff : p - q ≤ 1 + tWA
  · set tQ := (tWA + 1 + q - p) / 2
    set tP := tWA - tQ
    have h1 := arc_pq_opWA_P_iter tP (by omega) arc_base_fin6_c4_pq
    have h2 := arc_pq_opWA_Q_iter tQ (by omega) h1
    have h3 := arc_vsplit_2_PQ_iter j (by omega) h2
    have h4 : HasR2PQ d p q 4 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 6 + 2 * tP + 2 * tQ + 2 * j = d := by omega
      have hp_eq : 3 + tP + j = p := by omega
      have hq_eq : 2 + tQ + j = q := by omega
      have hk_eq : 1 + tP + tQ + j = k := by omega
      have hw_eq : 6 + 2 * tP + 2 * tQ = b0 := by omega
      have h3' := hasR2PQ_cast hd_eq h3
      rw [hw_eq, hp_eq, hq_eq, hk_eq, add_zero] at h3'
      exact h3'
    simpa [hs_eq] using hasR2PQ_to_realizable h4
  · set tPP := (p - q - tWA - 3) / 2
    set tPQ := q - 2
    have h1 := arc_ppq_opWA_P_iter tWA (by omega) arc_base_fin8_c4_ppq
    have h2 := arc_vsplit_2_PP_iter tPP (by omega) h1
    have h3 := arc_vsplit_2_PQ_iter tPQ (by omega) (hasR2PPQ_to_pq h2)
    have h4 : HasR2PQ d p q 4 k b0 (Multiset.replicate j 2) := by
      have hd_eq : 8 + 2 * tWA + 2 * tPP + 2 * tPQ = d := by omega
      have hp_eq : 5 + tWA + 2 * tPP + tPQ = p := by omega
      have hq_eq : 2 + tPQ = q := by omega
      have hk_eq : 2 + tWA + tPP + tPQ = k := by omega
      have hw_eq : 6 + 2 * tWA = b0 := by omega
      have hbr_eq : Multiset.replicate tPQ 2 + (Multiset.replicate tPP 2 + {2}) =
          Multiset.replicate j 2 := by
        have hj_eq : tPQ + tPP + 1 = j := by omega
        rw [← hj_eq, Multiset.replicate_add, Multiset.replicate_add]
        simp only [Multiset.replicate_one]; ac_rfl
      have h3' := hasR2PQ_cast hd_eq h3
      rw [hw_eq, hp_eq, hq_eq, hk_eq, hbr_eq] at h3'
      exact h3'
    simpa [hs_eq] using hasR2PQ_to_realizable h4

/-- Unpack a fixed-point-free branch `m` with `(m.filter (3 ≤ ·)).card = 1` as `w ::ₘ replicate k 2`. -/
private lemma h3_r1_c2k_decomp {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x)
    (h1 : (m.filter (3 ≤ ·)).card = 1) :
    ∃ w : ℕ, 3 ≤ w ∧ m = w ::ₘ Multiset.replicate (m.card - 1) 2 := by
  rcases Multiset.card_eq_one.mp h1 with ⟨w, hw⟩
  have hw_mem : w ∈ m.filter (3 ≤ ·) := by rw [hw]; exact Multiset.mem_singleton_self w
  have hw3 : 3 ≤ w := (Multiset.mem_filter.mp hw_mem).2
  have hsplit : m = m.filter (3 ≤ ·) + m.filter (fun x => ¬ 3 ≤ x) :=
    (Multiset.filter_add_not (3 ≤ ·) m).symm
  have htwos : m.filter (fun x => ¬ 3 ≤ x) = Multiset.replicate (m.card - 1) 2 := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun x hx => ?_⟩
    · have hc := congrArg Multiset.card hsplit
      rw [Multiset.card_add, hw, Multiset.card_singleton] at hc; omega
    · have h2 := hm2 x (Multiset.mem_filter.mp hx).1
      have hlt := (Multiset.mem_filter.mp hx).2; omega
  refine ⟨w, hw3, ?_⟩
  nth_rw 1 [hsplit]
  rw [hw, htwos, Multiset.singleton_add]

/-- General `H3` leaf with `q = 3` (`3 ∈ a`), after discharging `ALL_2`, `b = c`, and `BOTH_C2K`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∈ a →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c → (2 ≤ (b.filter (3 ≤ ·)).card ∨ 2 ≤ (c.filter (3 ≤ ·)).card) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- General `H3` leaf with `q ≥ 4` (`3 ∉ a`), after discharging `ALL_2`, `b = c`, and `BOTH_C2K`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∉ a →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c → (2 ≤ (b.filter (3 ≤ ·)).card ∨ 2 ≤ (c.filter (3 ≤ ·)).card) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c hal hbl hcl hlcm
  have hb2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
    have hpos := hb.1 x hx
    have hne1 : x ≠ 1 := fun h => h1b (h ▸ hx)
    omega
  have hc2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hpos := hc.1 y hy
    have hne1 : y ≠ 1 := fun h => h1c (h ▸ hy)
    omega
  rcases h3_r1_decomp_a ha ha3 hra2 h2a with ⟨p, q, s, hq3, hqp, hs1, hpqs, ha_eq⟩
  have hp3 : 3 ≤ p := by omega
  have hbc_card : b.card + c.card = p + q - 2 := by
    have hac : a.card = s + 2 := by rw [ha_eq]; simp
    omega
  have hs_sub : d - p - q = s := by omega
  -- 1. ALL_2 on c: (c.filter (3 <= .)).card = 0
  by_cases hc_all2 : (c.filter (3 ≤ ·)).card = 0
  · have hc_rep : c = Multiset.replicate c.card 2 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun y hy => ?_⟩
      have hge2 := hc2 y hy
      have hnot3 : ¬ 3 ≤ y := fun h3 => by
        have hmem : y ∈ c.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hy, h3⟩
        have h0 : c.filter (3 ≤ ·) = 0 := Multiset.card_eq_zero.mp hc_all2
        simp [h0] at hmem
      omega
    have hd_2k : d = 2 * c.card := by
      have hs := congrArg Multiset.sum hc_rep
      rw [hc.2.1, Multiset.sum_replicate, smul_eq_mul] at hs; omega
    have hcor := h3_all_twos hd_2k hp3 hq3 (by omega) hb2 hb.2.1 hbc_card
    have hres := hasR2Corners_to_realizable hcor
    rw [hs_sub, ← ha_eq, ← hc_rep] at hres
    exact hres
  · -- 2. ALL_2 on b: (b.filter (3 <= .)).card = 0
    by_cases hb_all2 : (b.filter (3 ≤ ·)).card = 0
    · have hb_rep : b = Multiset.replicate b.card 2 := by
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun x hx => ?_⟩
        have hge2 := hb2 x hx
        have hnot3 : ¬ 3 ≤ x := fun h3 => by
          have hmem : x ∈ b.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, h3⟩
          have h0 : b.filter (3 ≤ ·) = 0 := Multiset.card_eq_zero.mp hb_all2
          simp [h0] at hmem
        omega
      have hd_2k : d = 2 * b.card := by
        have hs := congrArg Multiset.sum hb_rep
        rw [hb.2.1, Multiset.sum_replicate, smul_eq_mul] at hs; omega
      have hcor := h3_all_twos hd_2k hp3 hq3 (by omega) hc2 hc.2.1 (by omega)
      have hres := realizable_swap_bc (hasR2Corners_to_realizable hcor)
      rw [hs_sub, ← ha_eq, ← hb_rep] at hres
      exact hres
    · have hb_ge1 : 1 ≤ (b.filter (3 ≤ ·)).card := by omega
      have hc_ge1 : 1 ≤ (c.filter (3 ≤ ·)).card := by omega
      -- 3. BOTH_C2K: both b and c have a single element >= 3
      by_cases hboth_c2k : (b.filter (3 ≤ ·)).card = 1 ∧ (c.filter (3 ≤ ·)).card = 1
      · rcases h3_r1_c2k_decomp hb2 hboth_c2k.1 with ⟨b0, hb0_3, hb_eq⟩
        rcases h3_r1_c2k_decomp hc2 hboth_c2k.2 with ⟨c0, hc0_3, hc_eq⟩
        set j := b.card - 1
        set k := c.card - 1
        have hj2 : 2 ≤ j := by omega
        have hk2 : 2 ≤ k := by omega
        have hbd : b0 + 2 * j = d := by
          have hs := congrArg Multiset.sum hb_eq
          rw [hb.2.1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hs; omega
        have hcd : c0 + 2 * k = d := by
          have hs := congrArg Multiset.sum hc_eq
          rw [hc.2.1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hs; omega
        have hrh_jk : (j + 1) + (k + 1) = p + q - 2 := by omega
        have solve_ord : ∀ (B0 C0 J K : ℕ), 3 ≤ C0 → C0 ≤ B0 → 2 ≤ J →
            B0 + 2 * J = d → C0 + 2 * K = d → (J + 1) + (K + 1) = p + q - 2 →
            ∃ x y z : Perm (Fin d),
              fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
              fullCycleType y = B0 ::ₘ Multiset.replicate J 2 ∧
              fullCycleType z = C0 ::ₘ Multiset.replicate K 2 ∧
              x * y * z = 1 ∧ Transitive x y z := by
          intro B0 C0 J K hC3 hCB hJ2 hBd hCd hJK
          by_cases hC5 : 5 ≤ C0
          · exact arc_solve_both_c2k_ge5_any hq3 hqp hs1 hpqs hC5 hCB hJ2 hBd hCd hJK
          · by_cases hC3_eq : C0 = 3
            · subst hC3_eq
              exact arc_solve_both_c2k hq3 hqp hs1 hpqs le_rfl hCB rfl (by omega) hJ2 hBd hCd hJK
            · have hC4_eq : C0 = 4 := by omega
              subst hC4_eq
              exact arc_solve_both_c2k_c4 hq3 hqp hs1 hpqs (by omega) hJ2 hBd hCd hJK
        by_cases hcb : c0 ≤ b0
        · have hres := solve_ord b0 c0 j k hc0_3 hcb hj2 hbd hcd hrh_jk
          rw [← ha_eq, ← hb_eq, ← hc_eq] at hres
          exact hres
        · have hres := realizable_swap_bc (solve_ord c0 b0 k j hb0_3 (by omega) hk2 hcd hbd (by omega))
          rw [← ha_eq, ← hb_eq, ← hc_eq] at hres
          exact hres
      · have h2_or : 2 ≤ (b.filter (3 ≤ ·)).card ∨ 2 ≤ (c.filter (3 ≤ ·)).card := by omega
        -- 4. EQ_BC: b = c (now guaranteed 2 <= (b.filter (3 <= .)).card!)
        by_cases hbc_eq : b = c
        · subst hbc_eq
          have h2ge3 : 2 ≤ (b.filter (3 ≤ ·)).card := by rcases h2_or with h | h <;> exact h
          have hcor := h3_eq_bc (d := d) hq3 hqp (by omega) hb2 hb.2.1 hbc_card h2ge3
          have hres := hasR2Corners_to_realizable hcor
          rw [hs_sub, ← ha_eq] at hres
          exact hres
        · -- 5. Dispatch to H1 (3 in a) vs H2 (3 notin a)
          by_cases h3a : 3 ∈ a
          · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb_ge1 hc_ge1 hbc_eq h2_or hal hbl hcl hlcm
          · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb_ge1 hc_ge1 hbc_eq h2_or hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1
