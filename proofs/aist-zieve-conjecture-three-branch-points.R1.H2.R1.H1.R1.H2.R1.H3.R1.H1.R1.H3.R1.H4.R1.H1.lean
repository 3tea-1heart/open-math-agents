import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

-- Direct proof of H4.R1.H1 (both-tail-constant and rigid 2-value R2/R2_one_const combined)
-- Credit: @pokemonlover1234
--
-- Combines solve_both_const, solve_R2, and solve_R2_one_const directly into a single proof of H4.R1.H1.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def root_H1 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    (((∃ b0, ∀ x ∈ B.erase w, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) ∨
      ((∀ x ∈ B, x = w - 1 ∨ x = w) ∧ (∀ y ∈ C, y = v - 1 ∨ y = v) ∧
        w ∈ B.erase w ∧ v ∈ C.erase v)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    (∀ x ∈ B, x = w - 1 ∨ x = w) → (∀ y ∈ C, y = v - 1 ∨ y = v) →
    ((w ∈ B.erase w ∧ v ∉ C.erase v) ∨ (w ∉ B.erase w ∧ v ∈ C.erase v)) →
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

private lemma replicate_split_card (n k x : ℕ) (hk : k ≤ n) :
    Multiset.replicate n x = Multiset.replicate k x + Multiset.replicate (n - k) x := by
  rw [← Multiset.replicate_add, Nat.add_sub_of_le hk]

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

/-- Case 2 helper for `multiTree_edge_tt_of_const_left`: single-element remainder split
    when `y ∈ C2` satisfies `y % b0 ≠ 0` and `b0 - y % b0 ≤ t_max`. -/

private lemma multiTree_edge_tt_const_case2 {b0 A r1 r2 t_max y : ℕ} {C2 : Multiset ℕ}
    (hb0_2 : 2 ≤ b0) (hA2 : 2 ≤ A)
    (hC2_card : 2 ≤ C2.card) (hC2_bd : ∀ z ∈ C2, 2 ≤ z)
    (hsum : C2.sum = A * b0)
    (hr1 : r1 ∈ Multiset.replicate A b0 + C2) (hr2 : r2 ∈ Multiset.replicate A b0 + C2)
    (hnodiv : ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ Multiset.replicate A b0 + C2)
    (hgt_all : ∀ c ∈ C2, t_max < c)
    (hy_mem : y ∈ C2) (hy_mod : y % b0 ≠ 0) (ht_le : b0 - y % b0 ≤ t_max) :
    HasMultiTreeEdgeAt (A * b0 + (b0 - y % b0) + 1)
      (((b0 - y % b0) + 1) ::ₘ Multiset.replicate A b0)
      (((b0 - y % b0) + 1) ::ₘ C2) ((b0 - y % b0) + 1) ((b0 - y % b0) + 1) := by
  set r := y % b0
  set t := b0 - r
  have hr_lt : r < b0 := Nat.mod_lt y (by omega)
  have ht1 : 1 ≤ t := by omega
  have hyt_dvd : b0 ∣ (y + t) := by
    have h1 : y = b0 * (y / b0) + r := (Nat.div_add_mod y b0).symm
    refine ⟨y / b0 + 1, ?_⟩
    conv_lhs => rw [h1]
    rw [mul_add, mul_one]; dsimp [t]; omega
  set x := (y + t) / b0
  have hxb0 : x * b0 = y + t := Nat.div_mul_cancel hyt_dvd
  have hx1 : 1 ≤ x := by
    have hle : b0 ≤ y + t := by have := Nat.mod_le y b0; omega
    exact Nat.div_pos hle (by omega)
  have hCrem_ne : C2.erase y ≠ 0 := Multiset.card_pos.mp (by
    have := Multiset.card_erase_add_one hy_mem; omega)
  have hCrem_sum : (C2.erase y).sum + y = A * b0 := by
    have := Multiset.sum_erase hy_mem; omega
  have hCrem_gt : t < (C2.erase y).sum := by
    rcases Multiset.exists_mem_of_ne_zero hCrem_ne with ⟨y', hy'⟩
    have hy'_gt : t_max < y' := hgt_all y' (Multiset.mem_of_mem_erase hy')
    have hy'_le : y' ≤ (C2.erase y).sum := Multiset.le_sum_of_mem hy'
    omega
  have hx_lt_A : x < A := by
    have : x * b0 < A * b0 := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hL : HasMultiTree (x * b0) (Multiset.replicate x b0) (t ::ₘ {y}) := by
    apply universal_multiTree (x + 2)
    · simp
    · exact Multiset.card_pos.mp (by simp; omega)
    · exact Multiset.cons_ne_zero
    · intro a ha; rw [Multiset.mem_replicate] at ha; omega
    · intro a ha; rcases Multiset.mem_cons.mp ha with rfl | ha'
      · omega
      · rw [Multiset.mem_singleton.mp ha']; have := hC2_bd y hy_mem; omega
    · simp [Multiset.sum_replicate, smul_eq_mul]
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega
    · set gL := (Multiset.replicate x b0 + (t ::ₘ {y})).gcd
      have hgb0 : gL ∣ b0 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
      have hgy : gL ∣ y := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))))
      have hne_b0 : gL ≠ b0 := fun h => by
        rw [h] at hgy; exact hy_mod (Nat.mod_eq_zero_of_dvd hgy)
      have h2gL : 2 * gL ≤ b0 := by
        rcases hgb0 with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h; subst h; omega
        have hq1 : q ≠ 1 := by intro h; subst h; rw [mul_one] at hq; exact hne_b0 hq.symm
        have hq2 : 2 ≤ q := by omega
        nlinarith only [hq, hq2]
      have hcard_L : (Multiset.replicate x b0).card + (t ::ₘ {y}).card - 1 = x + 1 := by simp
      rw [hcard_L]; nlinarith only [h2gL, hx1]
  have hR : HasMultiTree ((A - x) * b0 + t) (t ::ₘ Multiset.replicate (A - x) b0) (C2.erase y) := by
    apply universal_multiTree ((A - x) + 1 + (C2.erase y).card)
    · simp only [Multiset.card_cons, Multiset.card_replicate]
    · exact Multiset.cons_ne_zero
    · exact hCrem_ne
    · intro a ha; rcases Multiset.mem_cons.mp ha with rfl | ha'
      · omega
      · rw [Multiset.mem_replicate] at ha'; omega
    · intro a ha; have := hC2_bd a (Multiset.mem_of_mem_erase ha); omega
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
    · have h1 : x * b0 + (A - x) * b0 = A * b0 := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
      omega
    · set gR := ((t ::ₘ Multiset.replicate (A - x) b0) + C2.erase y).gcd
      have hcard_R : (t ::ₘ Multiset.replicate (A - x) b0).card + (C2.erase y).card - 1 =
          (A - x) + (C2.erase y).card := by simp only [Multiset.card_cons, Multiset.card_replicate]; omega
      rw [hcard_R]
      by_cases hg1 : gR ≤ 1
      · have h2c := multiset_sum_ge_mul_card (s := C2.erase y) (m := 2)
          (fun a ha => hC2_bd a (Multiset.mem_of_mem_erase ha))
        have hsum_R : (C2.erase y).sum = (A - x) * b0 + t := by
          have h1 : x * b0 + (A - x) * b0 = A * b0 := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
          omega
        nlinarith only [hg1, h2c, hsum_R, hb0_2, ht1]
      · have hg2 : 2 ≤ gR := by omega
        have hgb0 : gR ∣ b0 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
        have hgt : gR ∣ t := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hgy : gR ∣ y := by
          have hd1 : gR ∣ (x * b0) := dvd_mul_of_dvd_right hgb0 x
          rw [hxb0] at hd1; exact (Nat.dvd_add_left hgt).mp hd1
        have hgdvd_all : ∀ a ∈ Multiset.replicate A b0 + C2, gR ∣ a := fun a ha => by
          rcases Multiset.mem_add.mp ha with hb | hc
          · rw [Multiset.mem_replicate] at hb; rw [hb.2]; exact hgb0
          · by_cases hay : a = y
            · rw [hay]; exact hgy
            · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne hay).mpr hc)))
        have hnot_mem : gR ∉ Multiset.replicate A b0 + C2 :=
          hnodiv gR hg2 (hgdvd_all r1 hr1) (hgdvd_all r2 hr2)
        have h2g_b0 : 2 * gR ≤ b0 := by
          rcases hgb0 with ⟨q, hq⟩
          have hq0 : q ≠ 0 := by intro h; subst h; omega
          have hq1 : q ≠ 1 := by
            intro h; subst h; rw [mul_one] at hq
            exact hnot_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, hq.symm⟩)))
          have hq2 : 2 ≤ q := by omega
          nlinarith only [hq, hq2]
        have h2g_cr : ∀ a ∈ C2.erase y, 2 * gR ≤ a := fun a ha => by
          have hga := hgdvd_all a (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase ha)))
          rcases hga with ⟨q, hq⟩
          have ha2 := hC2_bd a (Multiset.mem_of_mem_erase ha)
          have hq0 : q ≠ 0 := by intro h; subst h; omega
          have hq1 : q ≠ 1 := by
            intro h; subst h; rw [mul_one] at hq
            exact hnot_mem (Multiset.mem_add.mpr (Or.inr (hq ▸ Multiset.mem_of_mem_erase ha)))
          have hq2 : 2 ≤ q := by omega
          nlinarith only [hq, hq2]
        have hsum_cr := multiset_sum_ge_mul_card h2g_cr
        have hsum_R : (C2.erase y).sum = (A - x) * b0 + t := by
          have h1 : x * b0 + (A - x) * b0 = A * b0 := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
          omega
        have hmul_b : (A - x) * (2 * gR) ≤ (A - x) * b0 := Nat.mul_le_mul_left _ h2g_b0
        nlinarith only [hsum_cr, hsum_R, hmul_b, ht1]
  have hsp := multiTree_edge_tt_of_split ht1 (by nlinarith only [hx1, hb0_2]) hL hR
  have hdim : x * b0 + 1 + ((A - x) * b0 + t) = A * b0 + t + 1 := by
    have h1 : x * b0 + (A - x) * b0 = A * b0 := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
    omega
  have hsp' := edgeAt_cast hdim hsp
  have hrep_B : Multiset.replicate x b0 + Multiset.replicate (A - x) b0 = Multiset.replicate A b0 := by
    rw [← Multiset.replicate_add, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
  have hce_C : {y} + C2.erase y = C2 := by rw [Multiset.singleton_add, Multiset.cons_erase hy_mem]
  rw [hrep_B, hce_C] at hsp'
  exact hsp'

/-- Case 3 helper for `multiTree_edge_tt_of_const_left`: two-element `mod b0 = 1` split
    producing `t = b0 - 2` when `b0 ≥ 3` and every `y ∈ C2` satisfies `y % b0 ∈ {0, 1}`. -/

private lemma multiTree_edge_tt_const_case3 {b0 A t_max y0 : ℕ} {C2 : Multiset ℕ}
    (hb0_ge3 : 3 ≤ b0) (ht_le_tmax : b0 - 2 ≤ t_max)
    (hC2_bd : ∀ z ∈ C2, 2 ≤ z) (hsum : C2.sum = A * b0)
    (hgt_all : ∀ c ∈ C2, t_max < c)
    (hall_mod1 : ∀ y ∈ C2, y % b0 = 0 ∨ y % b0 = 1)
    (hy0_mem : y0 ∈ C2) (hy0_mod1 : y0 % b0 = 1) :
    HasMultiTreeEdgeAt (A * b0 + (b0 - 2) + 1)
      (((b0 - 2) + 1) ::ₘ Multiset.replicate A b0)
      (((b0 - 2) + 1) ::ₘ C2) ((b0 - 2) + 1) ((b0 - 2) + 1) := by
  set ones := C2.filter (fun y => y % b0 = 1)
  have hones_card : 3 ≤ ones.card := by
    have hsum_mod : C2.sum % b0 = ones.card % b0 := by
      have : ∀ s : Multiset ℕ, (∀ y ∈ s, y % b0 = 0 ∨ y % b0 = 1) →
          s.sum % b0 = (s.filter (fun y => y % b0 = 1)).card % b0 := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hall
          have ha := hall a (Multiset.mem_cons_self _ _)
          have hs := ih (fun y hy => hall y (Multiset.mem_cons_of_mem hy))
          rcases ha with ha0 | ha1
          · rw [Multiset.sum_cons, Nat.add_mod, ha0, zero_add, Nat.mod_mod, hs,
              Multiset.filter_cons_of_neg s (by omega)]
          · rw [Multiset.sum_cons, Nat.add_mod, ha1, hs,
              Multiset.filter_cons_of_pos (p := fun y => y % b0 = 1) s ha1, Multiset.card_cons]
            conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt (by clear * - hb0_ge3; omega : 1 < b0), add_comm]
      exact this C2 hall_mod1
    rw [hsum, Nat.mul_mod_left] at hsum_mod
    have hdvd : b0 ∣ ones.card := Nat.dvd_of_mod_eq_zero hsum_mod.symm
    have hpos : 0 < ones.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem
      (Multiset.mem_filter.mpr ⟨hy0_mem, hy0_mod1⟩))
    exact le_trans hb0_ge3 (Nat.le_of_dvd hpos hdvd)
  have hones_ne1 : ones ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hones_ne1 with ⟨y1, hy1_o⟩
  have hy1_mem : y1 ∈ C2 := (Multiset.mem_filter.mp hy1_o).1
  have hy1_m : y1 % b0 = 1 := (Multiset.mem_filter.mp hy1_o).2
  have hones_ne2 : ones.erase y1 ≠ 0 := Multiset.card_pos.mp (by
    have := Multiset.card_erase_add_one hy1_o; omega)
  rcases Multiset.exists_mem_of_ne_zero hones_ne2 with ⟨y2, hy2_o1⟩
  have hy2_o : y2 ∈ ones := Multiset.mem_of_mem_erase hy2_o1
  have hy2_m : y2 % b0 = 1 := (Multiset.mem_filter.mp hy2_o).2
  have hones_ne3 : (ones.erase y1).erase y2 ≠ 0 := Multiset.card_pos.mp (by
    have h1 := Multiset.card_erase_add_one hy1_o
    have h2 := Multiset.card_erase_add_one hy2_o1; omega)
  rcases Multiset.exists_mem_of_ne_zero hones_ne3 with ⟨y3, hy3_o2⟩
  have hy3_m : y3 % b0 = 1 := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy3_o2))).2
  have hle_C2 : y1 ::ₘ y2 ::ₘ {y3} ≤ C2 := by
    have h1 : y1 ::ₘ y2 ::ₘ {y3} ≤ ones := by
      have h3 : {y3} ≤ (ones.erase y1).erase y2 := Multiset.singleton_le.mpr hy3_o2
      have h2 := Multiset.cons_le_cons y2 h3
      rw [Multiset.cons_erase hy2_o1] at h2
      have h1' := Multiset.cons_le_cons y1 h2
      rwa [Multiset.cons_erase hy1_o] at h1'
    exact le_trans h1 (Multiset.filter_le _ _)
  rcases Multiset.le_iff_exists_add.mp hle_C2 with ⟨C2_rest, hC2_sp⟩
  set C2_rem := y3 ::ₘ C2_rest
  have hC2_eq : y1 ::ₘ y2 ::ₘ C2_rem = C2 := by
    rw [hC2_sp]; simp only [C2_rem, ← Multiset.singleton_add]; abel
  set t := b0 - 2
  have ht1 : 1 ≤ t := by omega
  have hyt_dvd : b0 ∣ (y1 + y2 + t) := by
    have h1 : y1 = b0 * (y1 / b0) + 1 := by rw [← hy1_m]; exact (Nat.div_add_mod y1 b0).symm
    have h2 : y2 = b0 * (y2 / b0) + 1 := by rw [← hy2_m]; exact (Nat.div_add_mod y2 b0).symm
    refine ⟨y1 / b0 + y2 / b0 + 1, ?_⟩
    conv_lhs => rw [h1, h2]
    rw [mul_add, mul_add, mul_one]; dsimp [t]; omega
  set x := (y1 + y2 + t) / b0
  have hxb0 : x * b0 = y1 + y2 + t := Nat.div_mul_cancel hyt_dvd
  have hx1 : 1 ≤ x := Nat.div_pos (by have := hC2_bd y1 hy1_mem; omega) (by omega)
  have hCrem_sum : C2_rem.sum + y1 + y2 = A * b0 := by
    have := congrArg Multiset.sum hC2_eq; simp only [Multiset.sum_cons] at this; omega
  have hy3_gt : t < C2_rem.sum := by
    have hy3_in : y3 ∈ C2 := hC2_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have h1 := hgt_all y3 hy3_in
    have h2 : y3 ≤ C2_rem.sum := Multiset.le_sum_of_mem (Multiset.mem_cons_self _ _)
    omega
  have hx_lt_A : x < A := Nat.lt_of_mul_lt_mul_right (by omega : x * b0 < A * b0)
  have hL : HasMultiTree (x * b0) (Multiset.replicate x b0) (t ::ₘ y1 ::ₘ {y2}) := by
    apply universal_multiTree (x + 3)
    · simp
    · exact Multiset.card_pos.mp (by simp; omega)
    · exact Multiset.cons_ne_zero
    · intro a ha; rw [Multiset.mem_replicate] at ha; omega
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha1
      · omega
      · rcases Multiset.mem_cons.mp ha1 with ha_eq | ha2
        · rw [ha_eq]; have := hC2_bd y1 hy1_mem; omega
        · rw [Multiset.mem_singleton.mp ha2]
          have := hC2_bd y2 (hC2_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)); omega
    · simp [Multiset.sum_replicate, smul_eq_mul]
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega
    · set gL := (Multiset.replicate x b0 + (t ::ₘ y1 ::ₘ {y2})).gcd
      have hgb0 : gL ∣ b0 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
      have hgy1 : gL ∣ y1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
      have hgL1 : gL = 1 := by
        have h1 : gL ∣ (y1 % b0) := (Nat.dvd_mod_iff hgb0).mpr hgy1
        rw [hy1_m] at h1; exact Nat.eq_one_of_dvd_one h1
      have hcard_L : (Multiset.replicate x b0).card + (t ::ₘ y1 ::ₘ {y2}).card - 1 = x + 2 := by simp
      rw [hgL1, one_mul, hcard_L]
      nlinarith only [hb0_ge3, hx1]
  have hR : HasMultiTree ((A - x) * b0 + t) (t ::ₘ Multiset.replicate (A - x) b0) C2_rem := by
    apply universal_multiTree ((A - x) + 1 + C2_rem.card)
    · simp only [Multiset.card_cons, Multiset.card_replicate]
    · exact Multiset.cons_ne_zero
    · exact Multiset.cons_ne_zero
    · intro a ha; rcases Multiset.mem_cons.mp ha with rfl | ha'
      · omega
      · rw [Multiset.mem_replicate] at ha'; omega
    · intro a ha; have := hC2_bd a (hC2_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha)); omega
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
    · have h1 : x * b0 + (A - x) * b0 = A * b0 := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
      omega
    · set gR := ((t ::ₘ Multiset.replicate (A - x) b0) + C2_rem).gcd
      have hgb0 : gR ∣ b0 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      have hgy3 : gR ∣ y3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      have hgR1 : gR = 1 := by
        have h1 : gR ∣ (y3 % b0) := (Nat.dvd_mod_iff hgb0).mpr hgy3
        rw [hy3_m] at h1; exact Nat.eq_one_of_dvd_one h1
      have hcard_R : (t ::ₘ Multiset.replicate (A - x) b0).card + C2_rem.card - 1 = (A - x) + C2_rem.card := by
        simp only [Multiset.card_cons, Multiset.card_replicate]; omega
      rw [hgR1, one_mul, hcard_R]
      have h2c := multiset_sum_ge_mul_card (s := C2_rem) (m := 2)
        (fun a ha => hC2_bd a (hC2_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha)))
      have hsum_R : C2_rem.sum = (A - x) * b0 + t := by
        have h1 : x * b0 + (A - x) * b0 = A * b0 := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
        omega
      nlinarith only [h2c, hsum_R, hb0_ge3, ht1]
  have hsp := multiTree_edge_tt_of_split ht1 (by nlinarith only [hx1, hb0_ge3]) hL hR
  have hdim : x * b0 + 1 + ((A - x) * b0 + t) = A * b0 + t + 1 := by
    have h1 : x * b0 + (A - x) * b0 = A * b0 := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
    omega
  have hsp' := edgeAt_cast hdim hsp
  have hrep_B : Multiset.replicate x b0 + Multiset.replicate (A - x) b0 = Multiset.replicate A b0 := by
    rw [← Multiset.replicate_add, Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
  have hC_eq' : (y1 ::ₘ {y2}) + C2_rem = C2 := by
    rw [← hC2_eq]; simp only [← Multiset.singleton_add]; abel
  rw [hrep_B, hC_eq'] at hsp'
  exact hsp'

/-- Universal `(t + 1, t + 1)` marked-edge theorem for constant left `B2 = [b0^A]` (with `w ≤ v`, `w + v ≥ 7`):
    unconditionally produces `t ∈ [1, t_max]` (`t_max = w - 3` if `w = v`, `w - 2` if `w < v`) and
    `HasMultiTreeEdgeAt (A * b0 + t + 1) ((t + 1) ::ₘ replicate A b0) ((t + 1) ::ₘ C2) (t + 1) (t + 1)`! -/

private lemma multiTree_edge_tt_of_const_left {w v b0 A r1 r2 : ℕ} {C2 : Multiset ℕ}
    (hw3 : 3 ≤ w) (hwv : w ≤ v) (hwv7 : 7 ≤ w + v)
    (hb0_2 : 2 ≤ b0) (hb0_w : b0 ≤ w) (hA2 : 2 ≤ A)
    (hC2_card : 2 ≤ C2.card) (hC2_bd : ∀ y ∈ C2, 2 ≤ y ∧ y ≤ v)
    (hsum : C2.sum = A * b0)
    (hr1 : r1 ∈ Multiset.replicate A b0 + C2) (hr2 : r2 ∈ Multiset.replicate A b0 + C2)
    (hnodiv : ∀ g : ℕ, 2 ≤ g → g ∣ r1 → g ∣ r2 → g ∉ Multiset.replicate A b0 + C2) :
    ∃ t, 1 ≤ t ∧ t ≤ w - 2 ∧ 2 * t + 5 ≤ w + v ∧
      HasMultiTreeEdgeAt (A * b0 + t + 1) ((t + 1) ::ₘ Multiset.replicate A b0) ((t + 1) ::ₘ C2) (t + 1) (t + 1) := by
  set t_max := if w = v then w - 3 else w - 2
  have htmax_bd : t_max ≤ w - 2 ∧ 2 * t_max + 5 ≤ w + v := by
    by_cases heq : w = v
    · simp only [t_max, heq, ↓reduceIte]; omega
    · simp only [t_max, heq, ↓reduceIte]; omega
  have hB2_ne : Multiset.replicate A b0 ≠ 0 := Multiset.card_pos.mp (by simp; omega)
  have hC2_ne : C2 ≠ 0 := Multiset.card_pos.mp (by omega)
  have hge2_all : ∀ x ∈ Multiset.replicate A b0 + C2, 2 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with hb | hc
    · rw [Multiset.mem_replicate] at hb; omega
    · exact (hC2_bd x hc).1
  by_cases hcase1 : ∃ c ∈ C2, c ≤ t_max
  · rcases hcase1 with ⟨c, hc_mem, hc_le⟩
    have hc2 : 2 ≤ c := (hC2_bd c hc_mem).1
    have hmt : HasMultiTree (A * b0) (Multiset.replicate A b0) C2 :=
      hasMultiTree_of_no_div_pair hB2_ne hC2_ne hr1 hr2 hge2_all
        (by simp [Multiset.sum_replicate, smul_eq_mul]) hsum hnodiv
    exact ⟨c, by omega, by omega, by omega,
      multiTree_edge_tt_star_right (by omega) (by nlinarith only [hA2, hb0_2]) hc_mem hmt⟩
  push Not at hcase1
  have hex_ndvd : ∃ y0 ∈ C2, ¬ (b0 ∣ y0) := by
    by_contra hall
    push Not at hall
    have hb0_dvd : ∀ x ∈ Multiset.replicate A b0 + C2, b0 ∣ x := fun x hx => by
      rcases Multiset.mem_add.mp hx with hb | hc
      · rw [Multiset.mem_replicate] at hb; rw [hb.2]
      · exact hall x hc
    exact hnodiv b0 hb0_2 (hb0_dvd r1 hr1) (hb0_dvd r2 hr2)
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  by_cases hcase2 : ∃ y ∈ C2, y % b0 ≠ 0 ∧ b0 - y % b0 ≤ t_max
  · rcases hcase2 with ⟨y, hy_mem, hy_mod, ht_le⟩
    have hr_lt : y % b0 < b0 := Nat.mod_lt y (by omega)
    exact ⟨b0 - y % b0, by omega, by omega, by omega,
      multiTree_edge_tt_const_case2 hb0_2 hA2 hC2_card (fun z hz => (hC2_bd z hz).1)
        hsum hr1 hr2 hnodiv hcase1 hy_mem hy_mod ht_le⟩
  push Not at hcase2
  have hall_mod1 : ∀ y ∈ C2, y % b0 = 0 ∨ y % b0 = 1 := by
    intro y hy
    by_cases h0 : y % b0 = 0
    · exact Or.inl h0
    · right
      have hgt : t_max < b0 - y % b0 := hcase2 y hy h0
      by_cases hwv_eq : w = v
      · simp only [t_max, hwv_eq, ↓reduceIte] at hgt
        by_cases hb0_eq : b0 = w
        · have hy_lt : y < b0 := by
            have hle := (hC2_bd y hy).2; have hne : y ≠ b0 := fun h => h0 (by rw [h, Nat.mod_self])
            omega
          have hmod_eq : y % b0 = y := Nat.mod_eq_of_lt hy_lt
          have hy2 : y = 2 := by have := (hC2_bd y hy).1; omega
          have hb0_4 : b0 = 4 := by
            have h1 := hcase1 y hy; simp only [t_max, hwv_eq, ↓reduceIte] at h1; omega
          exfalso
          have h2dvd_all : ∀ z ∈ Multiset.replicate A b0 + C2, 2 ∣ z := fun z hz => by
            rcases Multiset.mem_add.mp hz with hb | hc
            · rw [Multiset.mem_replicate] at hb; rw [hb.2, hb0_4]; decide
            · have hz2 := (hC2_bd z hc).1; have hzw := (hC2_bd z hc).2
              by_cases hz3 : z = 3
              · exfalso
                have h3 := hcase2 z hc (by rw [hz3, hb0_4]; decide)
                simp only [t_max, hwv_eq, ↓reduceIte, hz3, hb0_4] at h3; omega
              · have : z = 2 ∨ z = 4 := by omega
                rcases this with rfl | rfl <;> decide
          exact hnodiv 2 le_rfl (h2dvd_all r1 hr1) (h2dvd_all r2 hr2)
            (Multiset.mem_add.mpr (Or.inr (hy2 ▸ hy)))
        · omega
      · simp only [t_max, hwv_eq, ↓reduceIte] at hgt; omega
  rcases hex_ndvd with ⟨y0, hy0_mem, hy0_ndvd⟩
  have hy0_mod1 : y0 % b0 = 1 := by
    rcases hall_mod1 y0 hy0_mem with h0 | h1
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hy0_ndvd
    · exact h1
  have hb0_ge3 : 3 ≤ b0 := by
    by_contra hlt
    have hb0_2eq : b0 = 2 := by omega
    have hgt := hcase2 y0 hy0_mem (by omega)
    rw [hy0_mod1, hb0_2eq] at hgt
    by_cases hwv_eq : w = v
    · simp only [t_max, hwv_eq, ↓reduceIte] at hgt; omega
    · simp only [t_max, hwv_eq, ↓reduceIte] at hgt; omega
  have ht_le_tmax : b0 - 2 ≤ t_max := by
    by_cases hwv_eq : w = v
    · simp only [t_max, hwv_eq, ↓reduceIte]
      have hb0_ne : b0 ≠ w := fun h => by
        have hle := (hC2_bd y0 hy0_mem).2
        have hlt : y0 < b0 := by
          have hne : y0 ≠ b0 := fun he => by rw [he, Nat.mod_self] at hy0_mod1; omega
          omega
        rw [Nat.mod_eq_of_lt hlt] at hy0_mod1
        have := (hC2_bd y0 hy0_mem).1; omega
      omega
    · simp only [t_max, hwv_eq, ↓reduceIte]; omega
  exact ⟨b0 - 2, by omega, by omega, by omega,
    multiTree_edge_tt_const_case3 hb0_ge3 ht_le_tmax (fun z hz => (hC2_bd z hz).1)
      hsum hcase1 hall_mod1 hy0_mem hy0_mod1⟩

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

private lemma hasMultiTreeEdgeAt_of_diff_lt_min {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hlt : ∀ x ∈ br + cr, Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) < x) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  apply hasMultiTreeEdgeAt_of_gcd_not_mem hw1 hv1 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum
  intro hmem
  have hdiff_pos : 0 < Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) := by
    clear * - hne; omega
  have hle : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ≤
      Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) :=
    dvd_le_of_pos hdiff_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
  have hgt := hlt _ hmem
  clear * - hle hgt; omega

private lemma hasMultiTreeEdgeAt_of_pair {d w1 v1 r1 r2 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hr1 : r1 ∈ br + cr) (hr2 : r2 ∈ br + cr)
    (hnodiv : ∀ g ∈ br + cr, ¬ (g ∣ r1 ∧ g ∣ r2)) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  apply hasMultiTreeEdgeAt_of_gcd_not_mem hw1 hv1 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum
  intro hmem
  exact hnodiv _ hmem
    ⟨Multiset.gcd_dvd (Multiset.mem_cons_of_mem hr1),
     Multiset.gcd_dvd (Multiset.mem_cons_of_mem hr2)⟩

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

private lemma hasMultiTree_of_star_or_pair {d w1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : cr.sum = d)
    (hok : br = 0 ∨ (∀ x ∈ br + cr, w1 < x) ∨
      ∃ r1 r2, r1 ∈ (w1 ::ₘ br) + cr ∧ r2 ∈ (w1 ::ₘ br) + cr ∧
        ∀ g ∈ (w1 ::ₘ br) + cr, ¬ (g ∣ r1 ∧ g ∣ r2)) :
    HasMultiTree d (w1 ::ₘ br) cr := by
  rcases hok with rfl | hlt | ⟨r1, r2, hr1, hr2, hnd⟩
  · simp only [Multiset.sum_zero, add_zero] at hbsum
    subst hbsum
    exact multiTree_symm (multiTree_cast hcsum (by simpa [hcsum] using star_multiTree hcr_ne hcr_pos))
  · exact hasMultiTree_of_extra_lt_min hw1 hcr_ne hlt hbsum hcsum
  · apply hasMultiTree_of_gcd_not_mem Multiset.cons_ne_zero hcr_ne
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h
        · clear * - hw1; omega
        · exact hbr_pos x h)
      hcr_pos (by rw [Multiset.sum_cons]; exact hbsum) hcsum
    intro hmem
    exact hnd _ hmem ⟨Multiset.gcd_dvd hr1, Multiset.gcd_dvd hr2⟩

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

private def ValidDelta (gw gv : ℕ) (Δ : ℤ) : Prop :=
  -((gv : ℤ) - 2) ≤ Δ ∧ Δ ≤ (gw : ℤ) - 2 ∧ Δ ≠ 0 ∧ Δ ≠ (gw : ℤ) - (gv : ℤ)

/-- Helper: given a valid `Δ` split at `(gw, gv)` with both `T1` and `T2` having `HasMultiTreeEdgeAt`
    conditions via no-div pairs (or `gcd ∉ br + cr`), assemble `Realizable2 d p q s B C`. -/

private lemma solve_2edge_of_validDelta {d p q s gw gv : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hgv4 : 4 ≤ gv) (hgvw : gv ≤ gw)
    (hB_eq : B = gw ::ₘ (B1 + B2)) (hC_eq : C = gv ::ₘ (C1 + C2))
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p))
    (hB1_ne : B1 ≠ 0) (hC1_ne : C1 ≠ 0) (hB2_ne : B2 ≠ 0) (hC2_ne : C2 ≠ 0)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hDelta : ValidDelta gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)))
    (hgn1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1)
    (hgn2 : ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2) :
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
  -- Choose (w1, v1) with 1 <= w1 < gw, 1 <= v1 < gv, w1 - v1 = C1.sum - B1.sum
  let w1 : ℕ := if B1.sum < C1.sum then 1 + (C1.sum - B1.sum) else 1
  let v1 : ℕ := if B1.sum < C1.sum then 1 else 1 + (B1.sum - C1.sum)
  let w2 : ℕ := gw - w1
  let v2 : ℕ := gv - v1
  have hw1_ge : 1 ≤ w1 := by dsimp [w1]; split_ifs <;> omega
  have hv1_ge : 1 ≤ v1 := by dsimp [v1]; split_ifs <;> omega
  have hw1_lt : w1 < gw := by dsimp [w1]; split_ifs with hlt <;> (clear * - hDhi hgv4 hgvw hlt; omega)
  have hv1_lt : v1 < gv := by dsimp [v1]; split_ifs with hlt <;> (clear * - hDlo hgv4 hgvw hlt; omega)
  have hw2_ge : 1 ≤ w2 := by clear * - hw1_lt; omega
  have hv2_ge : 1 ≤ v2 := by clear * - hv1_lt; omega
  have hgw_eq : w1 + w2 = gw := by clear * - hw1_lt; dsimp [w2]; omega
  have hgv_eq : v1 + v2 = gv := by clear * - hv1_lt; dsimp [v2]; omega
  have hbal1 : w1 + B1.sum = v1 + C1.sum := by dsimp [w1, v1]; split_ifs <;> omega
  have hbal2 : w2 + B2.sum = v2 + C2.sum := by
    clear * - hbal1 hBs hCs hgw_eq hgv_eq; omega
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
  have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 :=
    hasMultiTreeEdgeAt_of_gcd_not_mem hw1_ge hv1_ge hne1 hB1_ne hC1_ne hB1_pos hC1_pos rfl
      hbal1.symm (by rwa [habs1])
  have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2 :=
    hasMultiTreeEdgeAt_of_gcd_not_mem hw2_ge hv2_ge hne2 hB2_ne hC2_ne hB2_pos hC2_pos rfl
      hbal2.symm (by rwa [habs2])
  exact solve_2edge_of_edgeAt (by rw [hgw_eq]; exact hB_eq) (by rw [hgv_eq]; exact hC_eq)
    (by clear * - hBs hgw_eq; omega) hpq_s hcards
    (face_le_d_of_ge2 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
    (face_le_d_of_ge2 hw2_ge hv2_ge hB2_2 hC2_2 rfl hbal2.symm) ht1 ht2

/-- 2-edge gluing driver when `T2` is a `w2 = v2 = t + 1` tie (`1 ≤ t ≤ gv - 2`, `gv < gw`)
    and `T1` has `C1.sum = B1.sum + (gw - gv)` (either singleton star `B1 = 0` or `gcd ∉ B1 + C1`). -/

private lemma solve_2edge_of_tie_t {d p q s gw gv t : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hgv_lt : gv < gw) (ht1 : 1 ≤ t) (ht_le : t + 2 ≤ gv)
    (hB_eq : B = gw ::ₘ (B1 + B2)) (hC_eq : C = gv ::ₘ (C1 + C2))
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p))
    (hC1_ne : C1 ≠ 0)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hC1_sum : C1.sum = B1.sum + (gw - gv))
    (hT1_ok : B1 = 0 ∨ ((gw - gv) ::ₘ (B1 + C1)).gcd ∉ B1 + C1)
    (ht2 : HasMultiTreeEdgeAt (B2.sum + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1)) :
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
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by have := hC1_2 y hy; clear * - this; omega
  have hBs : gw + B1.sum + B2.sum = d := by
    have := congrArg Multiset.sum hB_eq
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at this
    clear * - this; omega
  have hCs : gv + C1.sum + C2.sum = d := by
    have := congrArg Multiset.sum hC_eq
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at this
    clear * - this; omega
  have hB2C2_eq : B2.sum = C2.sum := by clear * - hBs hCs hC1_sum hgv_lt; omega
  set w1 := gw - (t + 1)
  set v1 := gv - (t + 1)
  have hw1_ge : 1 ≤ w1 := by clear * - hgv_lt ht_le; omega
  have hv1_ge : 1 ≤ v1 := by clear * - ht_le; omega
  have hne1 : w1 ≠ v1 := by clear * - hgv_lt ht_le; omega
  have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hC1_sum hgv_lt ht_le; omega
  have habs1 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = gw - gv := by clear * - hgv_lt ht_le; omega
  have hT1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    rcases hT1_ok with rfl | hgn1
    · simp only [Multiset.sum_zero, add_zero] at hbal1 ⊢
      exact singleton_star_edgeAt hv1_ge hC1_pos hbal1.symm
    · by_cases hB1_0 : B1 = 0
      · subst hB1_0; simp only [Multiset.sum_zero, add_zero] at hbal1 ⊢
        exact singleton_star_edgeAt hv1_ge hC1_pos hbal1.symm
      · exact hasMultiTreeEdgeAt_of_gcd_not_mem hw1_ge hv1_ge hne1 hB1_0 hC1_ne hB1_pos hC1_pos
          rfl hbal1.symm (by rwa [habs1])
  have hgw_eq : w1 + (t + 1) = gw := by clear * - hgv_lt ht_le; omega
  have hgv_eq : v1 + (t + 1) = gv := by clear * - ht_le; omega
  have hd2_sum : (t + 1) + B2.sum = B2.sum + t + 1 := by omega
  have hd2_csum : (t + 1) + C2.sum = B2.sum + t + 1 := by clear * - hB2C2_eq; omega
  exact solve_2edge_of_edgeAt (by rw [hgw_eq]; exact hB_eq) (by rw [hgv_eq]; exact hC_eq)
    (by clear * - hBs hgw_eq; omega) hpq_s hcards
    (face_le_d_of_ge2 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
    (face_le_d_of_ge2 (by omega) (by omega) hB2_2 hC2_2 hd2_sum hd2_csum) hT1 ht2

private lemma coprime_mul_eq_bounds {k r b0 c0 : ℕ}
    (hg : Nat.gcd b0 c0 = 1) (hb0 : 0 < b0)
    (hk1 : 1 ≤ k) (heq : k * b0 = r * c0) : c0 ≤ k ∧ b0 ≤ r := by
  have hcop : Nat.Coprime c0 b0 := by rw [Nat.Coprime, Nat.gcd_comm]; exact hg
  have hd1 : c0 ∣ k := hcop.dvd_of_dvd_mul_right ⟨r, by rw [heq, mul_comm]⟩
  have hcop2 : Nat.Coprime b0 c0 := hg
  have hd2 : b0 ∣ r := hcop2.dvd_of_dvd_mul_right ⟨k, by rw [← heq, mul_comm]⟩
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by clear * - h0; omega
    subst hr0; simp at heq
    rcases heq with hk0 | hb0_0
    · clear * - hk1 hk0; omega
    · clear * - hb0 hb0_0; omega
  exact ⟨dvd_le_of_pos (by clear * - hk1; omega) hd1, dvd_le_of_pos (by clear * - hr1; omega) hd2⟩

private lemma both_const_wv_eq_zero_next {d p q s w a0 e0 mA mE ka ra ka2 ra2 : ℕ}
    {BA CE : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hBA_eq : BA = w ::ₘ Multiset.replicate mA a0) (hCE_eq : CE = w ::ₘ Multiset.replicate mE e0)
    (hBA_s : BA.sum = d)
    (he0_3 : 3 ≤ e0) (hea : e0 < a0) (hcop' : Nat.gcd a0 e0 = 1)
    (hkr1 : ka + ra = p - 1) (hkr2 : ka2 + ra2 = q - 1)
    (hka_m : ka + ka2 = mA) (hra_m : ra + ra2 = mE)
    (hka3 : 3 ≤ ka) (hra3 : 3 ≤ ra) (hka2_3 : 3 ≤ ka2) (hra2_3 : 3 ≤ ra2)
    (hmul1 : ka * a0 = ra * e0) (hmul2 : ka2 * a0 = ra2 * e0) (hw_next : w = a0 + 1) :
    Realizable2 d p q s BA CE := by
  set B1 := w ::ₘ Multiset.replicate (ka - 1) a0
  set B2 := Multiset.replicate ka2 a0
  set C1 := Multiset.replicate ra e0
  set C2 := w ::ₘ Multiset.replicate (ra2 - 1) e0
  have hBA_alt : BA = a0 ::ₘ (B1 + B2) := by
    rw [hBA_eq, ← hka_m, replicate_split_card (ka + ka2) ka a0 (by clear * -; omega),
      show ka + ka2 - ka = ka2 by clear * -; omega]
    have hsp : Multiset.replicate ka a0 = a0 ::ₘ Multiset.replicate (ka - 1) a0 := by
      rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
      congr 1; clear * - hka3; omega
    rw [hsp]; simp only [B1, B2, ← Multiset.singleton_add]; abel
  have hCE_alt : CE = e0 ::ₘ (C1 + C2) := by
    rw [hCE_eq, ← hra_m, replicate_split_card (ra + ra2) ra e0 (by clear * -; omega),
      show ra + ra2 - ra = ra2 by clear * -; omega]
    have hsp : Multiset.replicate ra2 e0 = e0 ::ₘ Multiset.replicate (ra2 - 1) e0 := by
      rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
      congr 1; clear * - hra2_3; omega
    rw [hsp]; simp only [C1, C2, ← Multiset.singleton_add]; abel
  have hB1s : B1.sum = ka * a0 + 1 := by
    simp only [B1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have : a0 + (ka - 1) * a0 = ka * a0 := by
      have h1 : 1 + (ka - 1) = ka := by clear * - hka3; omega
      calc a0 + (ka - 1) * a0 = (1 + (ka - 1)) * a0 := by ring
        _ = ka * a0 := by rw [h1]
    clear * - this hw_next; omega
  have hC1s : C1.sum = ka * a0 := by simp [C1, hmul1]
  have hB2s : B2.sum = ka2 * a0 := by simp [B2]
  have hC2s : C2.sum = ka2 * a0 + (w - e0) := by
    simp only [C2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have : e0 + (ra2 - 1) * e0 = ra2 * e0 := by
      have h1 : 1 + (ra2 - 1) = ra2 := by clear * - hra2_3; omega
      calc e0 + (ra2 - 1) * e0 = (1 + (ra2 - 1)) * e0 := by ring
        _ = ra2 * e0 := by rw [h1]
    clear * - this hmul2 hea hw_next; omega
  have hB1_2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => by
    simp only [B1, Multiset.mem_cons, Multiset.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> (clear * - he0_3 hea hw_next; omega)
  have hC1_2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => by
    simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; clear * - he0_3; omega
  have hB2_2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => by
    simp only [B2, Multiset.mem_replicate] at hx; rw [hx.2]; clear * - he0_3 hea; omega
  have hC2_2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => by
    simp only [C2, Multiset.mem_cons, Multiset.mem_replicate] at hy
    rcases hy with rfl | ⟨_, rfl⟩ <;> (clear * - he0_3 hea hw_next; omega)
  have hbal1 : 2 + C1.sum = 1 + B1.sum := by clear * - hB1s hC1s; omega
  have hbal2 : (e0 - 2) + C2.sum = (a0 - 1) + B2.sum := by
    clear * - hB2s hC2s he0_3 hea hw_next; omega
  have ht1 : HasMultiTreeEdgeAt (1 + B1.sum) (1 ::ₘ B1) (2 ::ₘ C1) 1 2 := by
    apply hasMultiTreeEdgeAt_of_diff_lt_min le_rfl (by decide) (by decide)
      Multiset.cons_ne_zero
      (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hra3; omega)
      (fun x hx => by have := hB1_2 x hx; clear * - this; omega)
      (fun y hy => by have := hC1_2 y hy; clear * - this; omega)
      rfl hbal1
    intro x hx
    rw [show Int.natAbs (((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 from rfl]
    rcases Multiset.mem_add.mp hx with h | h
    · have := hB1_2 x h; clear * - this; omega
    · have := hC1_2 x h; clear * - this; omega
  have ht2 : HasMultiTreeEdgeAt ((a0 - 1) + B2.sum) ((a0 - 1) ::ₘ B2) ((e0 - 2) ::ₘ C2)
      (a0 - 1) (e0 - 2) := by
    apply hasMultiTreeEdgeAt_of_pair (by clear * - he0_3 hea; omega) (by clear * - he0_3; omega)
      (by clear * - hea he0_3; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp only [B2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hka2_3; omega)
      Multiset.cons_ne_zero
      (fun x hx => by have := hB2_2 x hx; clear * - this; omega)
      (fun y hy => by have := hC2_2 y hy; clear * - this; omega)
      rfl hbal2
      (r1 := a0) (r2 := e0)
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hka2_3; omega, rfl⟩)))
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
        (Multiset.mem_replicate.mpr ⟨by clear * - hra2_3; omega, rfl⟩))))
    intro g hg ⟨hga, hge⟩
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop' ▸ Nat.dvd_gcd hga hge)
    rcases Multiset.mem_add.mp hg with h | h
    · have := hB2_2 g h; clear * - hg1 this; omega
    · have := hC2_2 g h; clear * - hg1 this; omega
  have hBA_tot : a0 + B1.sum + B2.sum = d := by
    have := congrArg Multiset.sum hBA_alt
    rw [hBA_s, Multiset.sum_cons, Multiset.sum_add] at this; clear * - this; omega
  exact solve_2edge_of_edgeAt (d1 := 1 + B1.sum) (d2 := (a0 - 1) + B2.sum)
    (w1 := 1) (w2 := a0 - 1) (v1 := 2) (v2 := e0 - 2)
    (by rw [show 1 + (a0 - 1) = a0 by clear * - hea he0_3; omega]; exact hBA_alt)
    (by rw [show 2 + (e0 - 2) = e0 by clear * - he0_3; omega]; exact hCE_alt)
    (by clear * - hBA_tot he0_3 hea; omega) hpq_s
    (Or.inl ⟨by simp [B1, C1]; clear * - hkr1 hka3 hp4; omega,
      by simp [B2, C2]; clear * - hkr2 hra2_3; omega⟩)
    (face_le_d_of_ge2 le_rfl (by decide) hB1_2 hC1_2 rfl hbal1)
    (face_le_d_of_ge2 (by clear * - he0_3 hea; omega) (by clear * - he0_3; omega)
      hB2_2 hC2_2 rfl hbal2)
    ht1 ht2

private lemma both_const_wv_eq_zero {d p q s w a0 e0 mA mE ka ra ka2 ra2 : ℕ} {BA CE : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hBA_eq : BA = w ::ₘ Multiset.replicate mA a0) (hCE_eq : CE = w ::ₘ Multiset.replicate mE e0)
    (hBA_s : BA.sum = d)
    (he0_3 : 3 ≤ e0) (hea : e0 < a0) (haw : a0 < w) (hcop' : Nat.gcd a0 e0 = 1)
    (hkr1 : ka + ra = p - 1) (hkr2 : ka2 + ra2 = q - 1)
    (hka_m : ka + ka2 = mA) (hra_m : ra + ra2 = mE)
    (hka3 : 3 ≤ ka) (hra3 : 3 ≤ ra) (hka2_3 : 3 ≤ ka2) (hra2_3 : 3 ≤ ra2)
    (hmul1 : ka * a0 = ra * e0) (hmul2 : ka2 * a0 = ra2 * e0) :
    Realizable2 d p q s BA CE := by
  by_cases hw_next : w = a0 + 1
  · exact both_const_wv_eq_zero_next hp4 hpq_s hBA_eq hCE_eq hBA_s he0_3 hea hcop'
      hkr1 hkr2 hka_m hra_m hka3 hra3 hka2_3 hra2_3 hmul1 hmul2 hw_next
  · have hw_ge : a0 + 2 ≤ w := by clear * - haw hw_next; omega
    set B1 := Multiset.replicate (ka - 1) a0
    set B2 := Multiset.replicate ka2 a0
    set C1 := Multiset.replicate ra e0
    set C2 := Multiset.replicate (ra2 - 1) e0
    have hBA_c4 : BA = ((w - a0) + a0) ::ₘ a0 ::ₘ (B1 + B2) := by
      rw [show w - a0 + a0 = w by clear * - hw_ge; omega, hBA_eq, ← hka_m,
        replicate_split_card (ka + ka2) ka a0 (by clear * -; omega),
        show ka + ka2 - ka = ka2 by clear * -; omega]
      have hsp : Multiset.replicate ka a0 = a0 ::ₘ B1 := by
        simp only [B1, ← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hka3; omega
      rw [hsp]; simp only [B2, ← Multiset.singleton_add]; abel
    have hCE_c4 : CE = e0 ::ₘ ((w - e0) + e0) ::ₘ (C1 + C2) := by
      rw [show w - e0 + e0 = w by clear * - hw_ge hea; omega, hCE_eq, ← hra_m,
        replicate_split_card (ra + ra2) ra e0 (by clear * -; omega),
        show ra + ra2 - ra = ra2 by clear * -; omega]
      have hsp : Multiset.replicate ra2 e0 = e0 ::ₘ C2 := by
        simp only [C2, ← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hra2_3; omega
      rw [hsp]; simp only [C1, ← Multiset.singleton_add]; abel
    have hB1s : a0 + B1.sum = ka * a0 := by
      simp only [B1, Multiset.sum_replicate, smul_eq_mul]
      have h1 : 1 + (ka - 1) = ka := by clear * - hka3; omega
      calc a0 + (ka - 1) * a0 = (1 + (ka - 1)) * a0 := by ring
        _ = ka * a0 := by rw [h1]
    have hC1s : C1.sum = ka * a0 := by simp [C1, hmul1]
    have hB2s : B2.sum = ka2 * a0 := by simp [B2]
    have hC2s : e0 + C2.sum = ka2 * a0 := by
      simp only [C2, Multiset.sum_replicate, smul_eq_mul]
      have h1 : 1 + (ra2 - 1) = ra2 := by clear * - hra2_3; omega
      calc e0 + (ra2 - 1) * e0 = (1 + (ra2 - 1)) * e0 := by ring
        _ = ra2 * e0 := by rw [h1]
        _ = ka2 * a0 := hmul2.symm
    have hB1_3 : ∀ x ∈ B1, 3 ≤ x := fun x hx => by
      simp only [B1, Multiset.mem_replicate] at hx; rw [hx.2]; clear * - he0_3 hea; omega
    have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => by
      simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; exact he0_3
    have hB2_3 : ∀ x ∈ B2, 3 ≤ x := fun x hx => by
      simp only [B2, Multiset.mem_replicate] at hx; rw [hx.2]; clear * - he0_3 hea; omega
    have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy => by
      simp only [C2, Multiset.mem_replicate] at hy; rw [hy.2]; exact he0_3
    have ht1 : HasMultiTree (ka * a0) (a0 ::ₘ B1) C1 := by
      apply hasMultiTree_of_star_or_pair (by clear * - he0_3 hea; omega)
        (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hra3; omega)
        (fun x hx => by have := hB1_3 x hx; clear * - this; omega)
        (fun y hy => by have := hC1_3 y hy; clear * - this; omega) hB1s hC1s
      right; right
      refine ⟨a0, e0,
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hra3; omega, rfl⟩)), ?_⟩
      intro g hg ⟨hga, hge⟩
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop' ▸ Nat.dvd_gcd hga hge)
      rcases Multiset.mem_add.mp hg with h | h
      · rcases Multiset.mem_cons.mp h with rfl | hr
        · clear * - hg1 he0_3 hea; omega
        · have := hB1_3 g hr; clear * - hg1 this; omega
      · have := hC1_3 g h; clear * - hg1 this; omega
    have ht2 : HasMultiTree (ka2 * a0) B2 (e0 ::ₘ C2) := by
      apply multiTree_symm
      apply hasMultiTree_of_star_or_pair (by clear * - he0_3; omega)
        (by intro h0; have := congrArg Multiset.card h0; simp only [B2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hka2_3; omega)
        (fun y hy => by have := hC2_3 y hy; clear * - this; omega)
        (fun x hx => by have := hB2_3 x hx; clear * - this; omega) hC2s hB2s
      right; right
      refine ⟨a0, e0,
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hka2_3; omega, rfl⟩)),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)), ?_⟩
      intro g hg ⟨hga, hge⟩
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop' ▸ Nat.dvd_gcd hga hge)
      rcases Multiset.mem_add.mp hg with h | h
      · rcases Multiset.mem_cons.mp h with rfl | hr
        · clear * - hg1 he0_3; omega
        · have := hC2_3 g hr; clear * - hg1 this; omega
      · have := hB2_3 g h; clear * - hg1 this; omega
    have hd_eq : (w - a0) + a0 + ka * a0 + ka2 * a0 = d := by
      have hBA_s' : w + mA * a0 = d := by
        have := congrArg Multiset.sum hBA_eq
        rw [hBA_s, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
        exact this.symm
      have hadd : ka * a0 + ka2 * a0 = mA * a0 := by rw [← Nat.add_mul, hka_m]
      clear * - hBA_s' hadd hw_ge; omega
    have hd1_ge : B1.card + C1.card ≤ ka * a0 := by
      have h1 := multiset_sum_ge_mul_card_comm hB1_3
      have h2 := multiset_sum_ge_mul_card_comm hC1_3
      clear * - h1 h2 hB1s hC1s; omega
    have hd2_ge : B2.card + C2.card ≤ ka2 * a0 := by
      have h1 := multiset_sum_ge_mul_card_comm hB2_3
      have h2 := multiset_sum_ge_mul_card_comm hC2_3
      clear * - h1 h2 hB2s hC2s; omega
    exact glue_c4_yz (by clear * - hw_ge; omega) (by clear * - he0_3 hea; omega)
      (by clear * - he0_3; omega) (by clear * - hw_ge hea; omega) (by clear * - hw_ge hea; omega)
      hBA_c4 hCE_c4 hd_eq hpq_s
      (by simp [B1, C1]; clear * - hkr1 hka3 hp4; omega)
      (by simp [B2, C2]; clear * - hkr2 hra2_3; omega)
      hd1_ge hd2_ge ht1 ht2

/-- Helper for `solve_both_const`: `C_4 (YY)` closure when `b0 = w - 1`, `c0 = v - 1`, `v < w`,
    and `(r - 1) * c0 = (w - v) + k * b0` (covers both `J(1,1)` jump and left-endpoint `k = 0`). -/

private lemma both_const_c4_yy_close {d p q s w v mB mC k r : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hmBC : mB + mC = p + q - 2)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hcop : Nat.gcd (w - 1) (v - 1) = 1)
    (hB_eq : B = w ::ₘ Multiset.replicate mB (w - 1))
    (hC_eq : C = v ::ₘ Multiset.replicate mC (v - 1))
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hkr : k + r = p - 1) (hr2 : 2 ≤ r) (hk_mB2 : k ≤ mB - 2) (hr_mC : r ≤ mC - 1)
    (hC1_eq : (r - 1) * (v - 1) = (w - v) + k * (w - 1)) :
    Realizable2 d p q s B C := by
  set b0 := w - 1
  set c0 := v - 1
  have hb0_3 : 3 ≤ b0 := by clear * - hv4 hv_lt; omega
  have hc0_3 : 3 ≤ c0 := by clear * - hv4; omega
  set B1 := Multiset.replicate k b0
  set B2 := Multiset.replicate (mB - 1 - k) b0
  set C1 := Multiset.replicate (r - 1) c0
  set C2 := Multiset.replicate (mC - r) c0
  have hBs : w + mB * b0 = d := by
    have := congrArg Multiset.sum hB_eq
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hCs : v + mC * c0 = d := by
    have := congrArg Multiset.sum hC_eq
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hB_c4 : B = (v + (w - v)) ::ₘ ((v - 1) + (w - v)) ::ₘ (B1 + B2) := by
    rw [show v + (w - v) = w by clear * - hv_lt; omega,
      show v - 1 + (w - v) = b0 by clear * - hv_lt hv4; omega, hB_eq]
    have hsp1 : Multiset.replicate mB b0 = b0 ::ₘ Multiset.replicate (mB - 1) b0 := by
      rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
      congr 1; clear * - hmB3; omega
    rw [hsp1, replicate_split_card (mB - 1) k b0 (by clear * - hk_mB2 hmB3; omega)]
  have hC_c4 : C = v ::ₘ c0 ::ₘ (C1 + C2) := by
    rw [hC_eq]
    have hsp1 : Multiset.replicate mC c0 = c0 ::ₘ Multiset.replicate (mC - 1) c0 := by
      rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
      congr 1; clear * - hmC3; omega
    rw [hsp1, replicate_split_card (mC - 1) (r - 1) c0 (by clear * - hr_mC hr2; omega),
      show mC - 1 - (r - 1) = mC - r by clear * - hr_mC hr2; omega]
  have hC1s : C1.sum = (w - v) + B1.sum := by
    simp only [B1, C1, Multiset.sum_replicate, smul_eq_mul]; exact hC1_eq
  have hC2s : C2.sum = (w - v) + B2.sum := by
    simp only [B2, C2, Multiset.sum_replicate, smul_eq_mul]
    have h1 : k * b0 + (mB - 1 - k) * b0 + b0 = mB * b0 := by
      have : k + (mB - 1 - k) + 1 = mB := by clear * - hk_mB2 hmB3; omega
      calc k * b0 + (mB - 1 - k) * b0 + b0 = (k + (mB - 1 - k) + 1) * b0 := by ring
        _ = mB * b0 := by rw [this]
    have h2 : (r - 1) * c0 + (mC - r) * c0 + c0 = mC * c0 := by
      have : (r - 1) + (mC - r) + 1 = mC := by clear * - hr_mC hr2 hmC3; omega
      calc (r - 1) * c0 + (mC - r) * c0 + c0 = ((r - 1) + (mC - r) + 1) * c0 := by ring
        _ = mC * c0 := by rw [this]
    have hwv_bc : w - v + c0 = b0 := by clear * - hv_lt hv4; omega
    have hwv_wv : w - v + v = w := by clear * - hv_lt; omega
    clear * - h1 h2 hBs hCs hC1_eq hwv_bc hwv_wv; omega
  have hmk_mt : ∀ (ka ra : ℕ), 1 ≤ ra → (ra * c0 = (w - v) + ka * b0) →
      HasMultiTree (Multiset.replicate ra c0).sum
        ((w - v) ::ₘ Multiset.replicate ka b0) (Multiset.replicate ra c0) := by
    intro ka ra hra1 hsum_eq
    have hsum' : (w - v) + (Multiset.replicate ka b0).sum = (Multiset.replicate ra c0).sum := by
      simp only [Multiset.sum_replicate, smul_eq_mul]; exact hsum_eq.symm
    by_cases hka0 : ka = 0
    · subst hka0
      exact hasMultiTree_of_star_or_pair (by clear * - hv_lt; omega)
        (by intro h0; have := congrArg Multiset.card h0; simp only [Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hra1; omega)
        (fun _ h => by simp at h)
        (fun y hy => by rw [Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hc0_3; omega) hsum' rfl (Or.inl rfl)
    · by_cases hwv1 : w - v = 1
      · rw [hwv1]
        exact hasMultiTree_of_extra_lt_min le_rfl
          (by intro h0; have := congrArg Multiset.card h0; simp only [Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hra1; omega)
          (fun x hx => by
            rcases Multiset.mem_add.mp hx with h | h
            · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hb0_3; omega
            · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hc0_3; omega)
          (by rw [← hwv1]; exact hsum') rfl
      · apply hasMultiTree_of_star_or_pair (by clear * - hv_lt; omega)
          (by intro h0; have := congrArg Multiset.card h0; simp only [Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hra1; omega)
          (fun x hx => by rw [Multiset.mem_replicate] at hx; rw [hx.2]; clear * - hb0_3; omega)
          (fun y hy => by rw [Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hc0_3; omega) hsum' rfl
        right; right
        refine ⟨b0, c0,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨hka0, rfl⟩))),
          Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hra1; omega, rfl⟩)), ?_⟩
        intro g hg ⟨hgb, hgc⟩
        have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop ▸ Nat.dvd_gcd hgb hgc)
        rcases Multiset.mem_add.mp hg with h | h
        · rcases Multiset.mem_cons.mp h with rfl | hr
          · clear * - hg1 hwv1 hv_lt; omega
          · rw [Multiset.mem_replicate] at hr; rw [hr.2] at hg1; clear * - hg1 hb0_3; omega
        · rw [Multiset.mem_replicate] at h; rw [h.2] at hg1; clear * - hg1 hc0_3; omega
  have ht1 : HasMultiTree C1.sum ((w - v) ::ₘ B1) C1 := hmk_mt k (r - 1) (by clear * - hr2; omega) hC1_eq
  have ht2 : HasMultiTree C2.sum ((w - v) ::ₘ B2) C2 :=
    hmk_mt (mB - 1 - k) (mC - r) (by clear * - hr_mC hmC3; omega)
      (by simpa [B2, C2, Multiset.sum_replicate, smul_eq_mul] using hC2s)
  have hd_eq : v + (v - 1) + C1.sum + C2.sum = d := by
    have := congrArg Multiset.sum hC_c4
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
    clear * - this; omega
  have hd1_ge : B1.card + C1.card ≤ C1.sum := by
    have h1 := multiset_sum_ge_mul_card_comm (m := B1) (k := 3) (fun x hx => by
      simp only [B1, Multiset.mem_replicate] at hx; rw [hx.2]; exact hb0_3)
    have h2 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun y hy => by
      simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; exact hc0_3)
    clear * - h1 h2 hC1s; omega
  have hd2_ge : B2.card + C2.card ≤ C2.sum := by
    have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun x hx => by
      simp only [B2, Multiset.mem_replicate] at hx; rw [hx.2]; exact hb0_3)
    have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun y hy => by
      simp only [C2, Multiset.mem_replicate] at hy; rw [hy.2]; exact hc0_3)
    clear * - h1 h2 hC2s; omega
  exact glue_c4_yy (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
    (by clear * - hc0_3; omega) (by clear * - hv4; omega) hB_c4 hC_c4 hd_eq hpq_s
    (by simp [B1, C1]; clear * - hkr hr2 hp4; omega)
    (by simp [B2, C2]; clear * - hkr hk_mB2 hr_mC hmBC hmB3 hmC3 hp4; omega)
    hd1_ge hd2_ge ht1 ht2

private lemma solve_both_const {d p q s w v b0 c0 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hB3 : ∀ x ∈ B, 3 ≤ x) (hC3 : ∀ y ∈ C, 3 ≤ y)
    (hwB : w ∈ B) (hwmax : ∀ x ∈ B, x ≤ w) (hvC : v ∈ C) (hvmax : ∀ y ∈ C, y ≤ v)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hm1 : ((B.erase w) + (C.erase v)).gcd = 1)
    (hBp_c : ∀ x ∈ B.erase w, x = b0) (hCp_c : ∀ y ∈ C.erase v, y = c0) :
    Realizable2 d p q s B C := by
  set Bp := B.erase w
  set Cp := C.erase v
  set mB := Bp.card
  set mC := Cp.card
  have hmB3 : 3 ≤ mB := by
    have h1 : mB + 1 = B.card := Multiset.card_erase_add_one hwB
    clear * - h1 hB4; omega
  have hmC3 : 3 ≤ mC := by
    have h1 : mC + 1 = C.card := Multiset.card_erase_add_one hvC
    clear * - h1 hC4; omega
  have hmBC : mB + mC = p + q - 2 := by
    have h1 : mB + 1 = B.card := Multiset.card_erase_add_one hwB
    have h2 : mC + 1 = C.card := Multiset.card_erase_add_one hvC
    clear * - h1 h2 hBC_pq; omega
  have hBp_rep : Bp = Multiset.replicate mB b0 := multiset_eq_replicate_of_all_eq hBp_c
  have hCp_rep : Cp = Multiset.replicate mC c0 := multiset_eq_replicate_of_all_eq hCp_c
  have hB_eq : B = w ::ₘ Multiset.replicate mB b0 := by rw [← hBp_rep, Multiset.cons_erase hwB]
  have hC_eq : C = v ::ₘ Multiset.replicate mC c0 := by rw [← hCp_rep, Multiset.cons_erase hvC]
  have hb0_mem : b0 ∈ Bp := by rw [hBp_rep, Multiset.mem_replicate]; exact ⟨by clear * - hmB3; omega, rfl⟩
  have hc0_mem : c0 ∈ Cp := by rw [hCp_rep, Multiset.mem_replicate]; exact ⟨by clear * - hmC3; omega, rfl⟩
  have hb0_3 : 3 ≤ b0 := hB3 b0 (Multiset.mem_of_mem_erase hb0_mem)
  have hc0_3 : 3 ≤ c0 := hC3 c0 (Multiset.mem_of_mem_erase hc0_mem)
  have hb0_lt : b0 < w := by
    have hle := hwmax b0 (Multiset.mem_of_mem_erase hb0_mem)
    by_contra hge
    have heq : b0 = w := by clear * - hle hge; omega
    have hwdvd : w ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hB_eq] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hr
      · exact dvd_refl _
      · rw [Multiset.mem_replicate] at hr; rw [hr.2, heq])
    rw [hB_gcd] at hwdvd
    have := Nat.le_of_dvd Nat.one_pos hwdvd
    clear * - this hv4 hvw; omega
  have hc0_lt : c0 < v := by
    have hle := hvmax c0 (Multiset.mem_of_mem_erase hc0_mem)
    by_contra hge
    have heq : c0 = v := by clear * - hle hge; omega
    have hvdvd : v ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rw [hC_eq] at hy
      rcases Multiset.mem_cons.mp hy with rfl | hr
      · exact dvd_refl _
      · rw [Multiset.mem_replicate] at hr; rw [hr.2, heq])
    rw [hC_gcd] at hvdvd
    have := Nat.le_of_dvd Nat.one_pos hvdvd
    clear * - this hv4; omega
  have hcop : Nat.gcd b0 c0 = 1 := by
    have hdvd : Nat.gcd b0 c0 ∣ (Bp + Cp).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rcases Multiset.mem_add.mp hx with hb | hc
      · rw [hBp_c x hb]; exact Nat.gcd_dvd_left b0 c0
      · rw [hCp_c x hc]; exact Nat.gcd_dvd_right b0 c0)
    rw [hm1] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  have hB2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by have := hB3 x hx; clear * - this; omega
  have hC2 : ∀ y ∈ C, 2 ≤ y := fun y hy => by have := hC3 y hy; clear * - this; omega
  have hBs : w + mB * b0 = d := by
    have := congrArg Multiset.sum hB_eq
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hCs : v + mC * c0 = d := by
    have := congrArg Multiset.sum hC_eq
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hnd_bc : ∀ (S : Multiset ℕ), (∀ x ∈ S, 2 ≤ x) → b0 ∈ S → c0 ∈ S →
      ∀ (a : ℕ), (a ::ₘ S).gcd ∉ S := by
    intro S hS2 hbS hcS a hmem
    set g := (a ::ₘ S).gcd
    have hgb : g ∣ b0 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hbS)
    have hgc : g ∣ c0 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hcS)
    have hg_le : g ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop ▸ Nat.dvd_gcd hgb hgc)
    have := hS2 g hmem; clear * - hg_le this; omega
  have htie_m1 : ∀ (k r : ℕ), (k + r = p - 1 ∨ k + r = q - 1) → k ≤ mB - 1 → r ≤ mC - 1 →
      (r : ℤ) * c0 - (k : ℤ) * b0 = (w : ℤ) - (v : ℤ) → v < w →
      Realizable2 d p q s B C := by
    intro k r hkr_or hk_le hr_le hdiff hv_lt
    set k2 := mB - k
    set r2 := mC - r
    have hk2_1 : 1 ≤ k2 := by clear * - hk_le hmB3; omega
    have hsum2 : k2 * b0 = r2 * c0 := by
      have h1 : w + k * b0 + k2 * b0 = d := by
        have : (k + k2) * b0 = mB * b0 := by congr 1; clear * - hk_le hmB3; omega
        nlinarith only [hBs, this]
      have h2 : v + r * c0 + r2 * c0 = d := by
        have : (r + r2) * c0 = mC * c0 := by congr 1; clear * - hr_le hmC3; omega
        nlinarith only [hCs, this]
      clear * - h1 h2 hdiff hv_lt; omega
    have hbd2 := coprime_mul_eq_bounds hcop (by clear * - hb0_3; omega) hk2_1 hsum2
    have htt_sym := multiTree_edge_tt_of_const_left (w := v) (v := w) (b0 := c0) (A := r2)
      (r1 := c0) (r2 := b0) (C2 := Multiset.replicate k2 b0)
      (by clear * - hv4; omega) hvw (by clear * - hv4 hvw; omega)
      (by clear * - hc0_3; omega) (by clear * - hc0_lt; omega) (by clear * - hbd2 hb0_3; omega)
      (by rw [Multiset.card_replicate]; clear * - hbd2 hc0_3; omega)
      (fun x hx => by rw [Multiset.mem_replicate] at hx; rw [hx.2]; exact ⟨by clear * - hb0_3; omega, by clear * - hb0_lt; omega⟩)
      (by rw [Multiset.sum_replicate, smul_eq_mul]; exact hsum2)
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hbd2 hb0_3; omega, rfl⟩)))
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hbd2 hc0_3; omega, rfl⟩)))
      (fun g hg2 hgc hgb _ => by
        have := Nat.le_of_dvd Nat.one_pos (hcop ▸ Nat.dvd_gcd hgb hgc); clear * - hg2 this; omega)
    rcases htt_sym with ⟨t, ht1, ht_le, _, htt⟩
    have htt' : HasMultiTreeEdgeAt ((Multiset.replicate k2 b0).sum + t + 1)
        ((t + 1) ::ₘ Multiset.replicate k2 b0) ((t + 1) ::ₘ Multiset.replicate r2 c0) (t + 1) (t + 1) := by
      have hcast : r2 * c0 + t + 1 = (Multiset.replicate k2 b0).sum + t + 1 := by
        rw [Multiset.sum_replicate, smul_eq_mul, hsum2]
      exact edgeAt_cast hcast (edgeAt_symm htt)
    have hC1_ne : Multiset.replicate r c0 ≠ 0 := by
      intro h0; have h0c := congrArg Multiset.card h0
      rw [Multiset.card_replicate, Multiset.card_zero] at h0c
      subst h0c; simp at hdiff
      have hkb_nn : (0 : ℤ) ≤ (k : ℤ) * (b0 : ℤ) := by positivity
      clear * - hdiff hv_lt hkb_nn; omega
    refine solve_2edge_of_tie_t hv_lt ht1 (by clear * - ht_le hv4; omega)
      (by rw [hB_eq, replicate_split_card mB k b0 (by clear * - hk_le hmB3; omega)])
      (by rw [hC_eq, replicate_split_card mC r c0 (by clear * - hr_le hmC3; omega)])
      hB_sum hC_sum hpq_s ?_ hC1_ne hB2 hC2
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hdiff hv_lt; omega) ?_ htt'
    · rcases hkr_or with hkr | hkr
      · exact Or.inl ⟨by simp [Multiset.card_replicate]; clear * - hkr hp4; omega,
          by simp [Multiset.card_replicate]; clear * - hkr hmBC hk_le hr_le hmB3 hmC3 hp4; omega⟩
      · exact Or.inr ⟨by simp [Multiset.card_replicate]; clear * - hkr hp4 hpq; omega,
          by simp [Multiset.card_replicate]; clear * - hkr hmBC hk_le hr_le hmB3 hmC3 hp4 hpq; omega⟩
    · by_cases hk0 : k = 0
      · left; subst hk0; rfl
      · right
        apply hnd_bc
        · intro x hx
          rcases Multiset.mem_add.mp hx with h | h
          · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hb0_3; omega
          · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hc0_3; omega
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by
            intro hr0; subst hr0; simp at hC1_ne, rfl⟩))
  -- Step 1: check k = 0 singleton star if (p - 1) <= mC - 1 and (p - 1) * c0 <= w - 2
  by_cases hstar : p - 1 ≤ mC - 1 ∧ (p - 1) * c0 ≤ w - 2
  · by_cases hstar_tie : (p - 1) * c0 = w - v
    · have hv_lt : v < w := by
        have h33 : 3 * 3 ≤ (p - 1) * c0 := Nat.mul_le_mul (by clear * - hp4; omega) hc0_3
        clear * - hstar_tie h33; omega
      exact htie_m1 0 (p - 1) (Or.inl (by clear * -; omega)) (by clear * -; omega) hstar.1
        (by clear * - hstar_tie hv_lt; omega) hv_lt
    · set C1 := Multiset.replicate (p - 1) c0
      set C2 := Multiset.replicate (mC - (p - 1)) c0
      have hC1s : C1.sum = (p - 1) * c0 := by simp [C1]
      have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy => by
        simp only [C2, Multiset.mem_replicate] at hy; rw [hy.2]; exact hc0_3
      have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => by
        simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; exact hc0_3
      set w1 := 1 + (p - 1) * c0
      set w2 := w - w1
      set v2 := v - 1
      have hw1_lt : w1 < w := by clear * - hstar hv4 hvw; omega
      have hne2 : w2 ≠ v2 := by clear * - hstar_tie hw1_lt hv4 hvw; omega
      have hBps : Bp.sum = mB * b0 := by rw [hBp_rep]; simp
      have hbal2 : w2 + Bp.sum = v2 + C2.sum := by
        have hC2s : C2.sum = (mC - (p - 1)) * c0 := by simp [C2]
        have hmC_sp : (p - 1) * c0 + (mC - (p - 1)) * c0 = mC * c0 := by
          rw [← Nat.add_mul]; congr 1; clear * - hstar hmC3; omega
        clear * - hBs hCs hBps hC2s hmC_sp hw1_lt hv4; omega
      have ht1 : HasMultiTreeEdgeAt w1 {w1} (1 ::ₘ C1) w1 1 :=
        singleton_star_edgeAt le_rfl (fun y hy => by have := hC1_3 y hy; clear * - this; omega)
          (by rw [hC1s])
      have ht2 : HasMultiTreeEdgeAt (w2 + Bp.sum) (w2 ::ₘ Bp) (v2 ::ₘ C2) w2 v2 := by
        exact hasMultiTreeEdgeAt_of_gcd_not_mem (by clear * - hw1_lt; omega) (by clear * - hv4; omega) hne2
          (by rw [hBp_rep]; intro h0; have := congrArg Multiset.card h0; simp only [Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hmB3; omega)
          (by intro h0; have := congrArg Multiset.card h0; simp only [C2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hstar hmC3; omega)
          (fun x hx => by rw [hBp_c x hx]; clear * - hb0_3; omega)
          (fun y hy => by have := hC2_3 y hy; clear * - this; omega)
          rfl hbal2.symm
          (hnd_bc (Bp + C2)
            (fun x hx => by
              rcases Multiset.mem_add.mp hx with h | h
              · rw [hBp_c x h]; clear * - hb0_3; omega
              · have := hC2_3 x h; clear * - this; omega)
            (Multiset.mem_add.mpr (Or.inl hb0_mem))
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hstar hmC3; omega, rfl⟩))) _)
      exact solve_2edge_of_edgeAt (d1 := w1) (d2 := w2 + Bp.sum) (B1 := 0) (B2 := Bp) (C1 := C1) (C2 := C2)
        (by rw [show w1 + w2 = w by clear * - hw1_lt; omega, zero_add]; exact (Multiset.cons_erase hwB).symm)
        (by rw [show 1 + v2 = v by clear * - hv4; omega, hC_eq, replicate_split_card mC (p - 1) c0 (by clear * - hstar hmC3; omega)])
        (by clear * - hBs hBps hw1_lt; omega) hpq_s
        (Or.inl ⟨by simp [C1]; clear * - hp4; omega,
          by rw [show C2.card = mC - (p - 1) from Multiset.card_replicate _ _]
             change mB + (mC - (p - 1)) + 1 = q; clear * - hmBC hstar hmC3 hp4; omega⟩)
        (face_le_d_of_ge2 (d1 := w1) (w1 := w1) (v1 := 1) (B1 := 0) (C1 := C1)
          (Nat.le_add_right 1 _) le_rfl (fun _ h => by simp at h)
          (fun y hy => by have := hC1_3 y hy; clear * - this; omega)
          (by rw [Multiset.sum_zero, add_zero]) (by rw [hC1s]))
        (face_le_d_of_ge2 (by clear * - hw1_lt; omega) (by clear * - hv4; omega)
          (fun x hx => by rw [hBp_c x hx]; clear * - hb0_3; omega)
          (fun y hy => by have := hC2_3 y hy; clear * - this; omega) rfl hbal2.symm)
        ht1 ht2
  -- Step 2: 1D Helly on k ∈ [k_lo, k_hi] at M1
  set k_lo := max 1 (p - mC)
  set k_hi := min (mB - 1) (p - 2)
  have hlo_le_hi : k_lo ≤ k_hi := by clear * - hp4 hpq hmB3 hmC3 hmBC; omega
  have hP_hi : ((p - 1 - k_hi : ℕ) : ℤ) * c0 - (k_hi : ℤ) * b0 ≤ (w : ℤ) - 2 := by
    by_cases hkh : p - 2 ≤ mB - 1
    · have hk_eq : k_hi = p - 2 := min_eq_right hkh
      have hr_eq : p - 1 - k_hi = 1 := by clear * - hk_eq hp4; omega
      rw [hr_eq, hk_eq]
      have h23 : 2 * 3 ≤ (p - 2) * b0 := Nat.mul_le_mul (by clear * - hp4; omega) hb0_3
      clear * - h23 hc0_lt hvw; omega
    · have hk_eq : k_hi = mB - 1 := min_eq_left (by clear * - hkh; omega)
      have hmB_le : mB ≤ p - 2 := by clear * - hkh; omega
      have h3b0 : 3 * b0 < mC * c0 + v := by
        have h1 : 3 * b0 ≤ mB * b0 := Nat.mul_le_mul_right b0 hmB3
        clear * - h1 hBs hCs hv4 hvw; omega
      have hmC_le : mC ≤ 2 * q - 5 := by clear * - hmBC hpq hmB3; omega
      have h2q : mC * c0 ≤ (2 * q - 5) * c0 := Nat.mul_le_mul_right c0 hmC_le
      have hq_c0 : (2 * q - 5) * c0 + v < 3 * ((q - 2) * c0 + v - 2) := by
        have h1 : (q - 1) * 3 ≤ (q - 1) * c0 := Nat.mul_le_mul_left _ hc0_3
        have h2 : (2 * q - 5) * c0 + (q - 1) * c0 = 3 * ((q - 2) * c0) := by
          rw [← Nat.add_mul, ← mul_assoc]; congr 1; clear * - hp4 hpq; omega
        clear * - h1 h2 hp4 hpq hv4; omega
      have hb0_bd : b0 < (q - 2) * c0 + v - 2 := by clear * - h3b0 h2q hq_c0; omega
      have hr2_eq : mC - (p - 1 - k_hi) = q - 2 := by clear * - hk_eq hmBC hmB_le hmB3 hp4 hpq; omega
      have hmul_b : (k_hi + 1) * b0 = mB * b0 := by congr 1; clear * - hk_eq hmB3; omega
      have hmul_c : ((p - 1 - k_hi) + (q - 2)) * c0 = mC * c0 := by
        congr 1; clear * - hr2_eq hmBC hmB_le hmB3 hk_eq hp4 hpq; omega
      have htot : ((p - 1 - k_hi : ℕ) : ℤ) * c0 - (k_hi : ℤ) * b0 =
          ((w : ℤ) - (v : ℤ)) + (b0 : ℤ) - ((q - 2 : ℕ) : ℤ) * c0 := by
        have h1 : (k_hi : ℤ) * b0 + (b0 : ℤ) = (mB : ℤ) * b0 := by
          exact_mod_cast (by simpa [Nat.add_mul, one_mul] using hmul_b)
        have h2 : ((p - 1 - k_hi : ℕ) : ℤ) * c0 + ((q - 2 : ℕ) : ℤ) * c0 = (mC : ℤ) * c0 := by
          exact_mod_cast (by simpa [Nat.add_mul] using hmul_c)
        clear * - h1 h2 hBs hCs; omega
      clear * - htot hb0_bd; omega
  by_cases hQ_lo : -((v : ℤ) - 2) ≤ ((p - 1 - k_lo : ℕ) : ℤ) * c0 - (k_lo : ℤ) * b0
  · by_cases hnojump : ∀ k, k_lo ≤ k → k < k_hi →
        ¬ (((p - 1 - k : ℕ) : ℤ) * c0 - (k : ℤ) * b0 ≤ (w : ℤ) - 2) →
        -((v : ℤ) - 2) ≤ ((p - 1 - (k + 1) : ℕ) : ℤ) * c0 - ((k + 1 : ℕ) : ℤ) * b0
    · rcases helly_1d_2x2 hlo_le_hi
        (fun k => ((p - 1 - k : ℕ) : ℤ) * c0 - (k : ℤ) * b0 ≤ (w : ℤ) - 2)
        (fun k => -((v : ℤ) - 2) ≤ ((p - 1 - k : ℕ) : ℤ) * c0 - (k : ℤ) * b0)
        hP_hi hQ_lo hnojump with ⟨k, hk_lo, hk_hi, hPk, hQk⟩
      set r := p - 1 - k
      have hk1 : 1 ≤ k := by clear * - hk_lo; omega
      have hk_mB : k ≤ mB - 1 := by clear * - hk_hi; omega
      have hr1 : 1 ≤ r := by clear * - hk_hi hp4; omega
      have hr_mC : r ≤ mC - 1 := by clear * - hk_lo hp4 hmC3; omega
      have hkr : k + r = p - 1 := by clear * - hk_hi hp4; omega
      by_cases hvd : ValidDelta w v ((r : ℤ) * c0 - (k : ℤ) * b0)
      · set B1 := Multiset.replicate k b0
        set B2 := Multiset.replicate (mB - k) b0
        set C1 := Multiset.replicate r c0
        set C2 := Multiset.replicate (mC - r) c0
        refine solve_2edge_of_validDelta hv4 hvw
          (by rw [hB_eq, replicate_split_card mB k b0 (by clear * - hk_mB hmB3; omega)])
          (by rw [hC_eq, replicate_split_card mC r c0 (by clear * - hr_mC hmC3; omega)])
          hB_sum hC_sum hpq_s
          (Or.inl ⟨by simp [B1, C1]; clear * - hkr hp4; omega,
            by simp [B2, C2]; clear * - hkr hmBC hk_mB hr_mC hmB3 hmC3 hp4; omega⟩)
          (by intro h0; have := congrArg Multiset.card h0; simp only [B1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk1; omega)
          (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hr1; omega)
          (by intro h0; have := congrArg Multiset.card h0; simp only [B2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk_mB hmB3; omega)
          (by intro h0; have := congrArg Multiset.card h0; simp only [C2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hr_mC hmC3; omega)
          hB2 hC2 (by simp only [B1, C1, Multiset.sum_replicate, smul_eq_mul]; exact hvd)
          (hnd_bc (B1 + C1)
            (fun x hx => by
              rcases Multiset.mem_add.mp hx with h | h
              · simp only [B1, Multiset.mem_replicate] at h; rw [h.2]; clear * - hb0_3; omega
              · simp only [C1, Multiset.mem_replicate] at h; rw [h.2]; clear * - hc0_3; omega)
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk1; omega, rfl⟩)))
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1; omega, rfl⟩))) _)
          (hnd_bc (B2 + C2)
            (fun x hx => by
              rcases Multiset.mem_add.mp hx with h | h
              · simp only [B2, Multiset.mem_replicate] at h; rw [h.2]; clear * - hb0_3; omega
              · simp only [C2, Multiset.mem_replicate] at h; rw [h.2]; clear * - hc0_3; omega)
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk_mB hmB3; omega, rfl⟩)))
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr_mC hmC3; omega, rfl⟩))) _)
      have htie_or_zero : ((r : ℤ) * c0 - (k : ℤ) * b0 = 0) ∨
          (v < w ∧ (r : ℤ) * c0 - (k : ℤ) * b0 = (w : ℤ) - (v : ℤ)) := by
        unfold ValidDelta at hvd; clear * - hvd hPk hQk hv4 hvw; omega
      rcases htie_or_zero with hzero | ⟨hv_lt, hdiff⟩
      · have hkr_eq : k * b0 = r * c0 := by clear * - hzero; omega
        have hbd1 := coprime_mul_eq_bounds hcop (by clear * - hb0_3; omega) hk1 hkr_eq
        by_cases hv_lt : v < w
        · set k2 := mB - k
          set r2 := mC - r
          have hdiff2 : (r2 : ℤ) * c0 - (k2 : ℤ) * b0 = (w : ℤ) - (v : ℤ) := by
            have h1 : k * b0 + k2 * b0 = mB * b0 := by rw [← Nat.add_mul]; congr 1; clear * - hk_mB hmB3; omega
            have h2 : r * c0 + r2 * c0 = mC * c0 := by rw [← Nat.add_mul]; congr 1; clear * - hr_mC hmC3; omega
            clear * - h1 h2 hBs hCs hkr_eq; omega
          exact htie_m1 k2 r2 (Or.inr (by clear * - hkr hmBC hk_mB hr_mC hmB3 hmC3 hp4; omega))
            (by clear * - hk1 hk_mB hmB3; omega) (by clear * - hr1 hr_mC hmC3; omega) hdiff2 hv_lt
        · have hwv_eq : w = v := by clear * - hvw hv_lt; omega
          subst hwv_eq
          set k2 := mB - k
          set r2 := mC - r
          have hkr2_eq : k2 * b0 = r2 * c0 := by
            have h1 : k * b0 + k2 * b0 = mB * b0 := by rw [← Nat.add_mul]; congr 1; clear * - hk_mB hmB3; omega
            have h2 : r * c0 + r2 * c0 = mC * c0 := by rw [← Nat.add_mul]; congr 1; clear * - hr_mC hmC3; omega
            clear * - h1 h2 hBs hCs hkr_eq; omega
          have hbd2 := coprime_mul_eq_bounds hcop (by clear * - hb0_3; omega)
            (by clear * - hk_mB hmB3; omega) hkr2_eq
          have hne_bc : b0 ≠ c0 := by
            intro heq; subst heq; rw [Nat.gcd_self] at hcop; clear * - hcop hb0_3; omega
          by_cases hgt : c0 < b0
          · exact both_const_wv_eq_zero hp4 hpq_s hB_eq hC_eq hB_sum hc0_3 hgt hb0_lt hcop
              hkr (by clear * - hkr hmBC hk_mB hr_mC hmB3 hmC3 hp4; omega)
              (by clear * - hk_mB hmB3; omega) (by clear * - hr_mC hmC3; omega)
              (by clear * - hbd1 hc0_3; omega) (by clear * - hbd1 hb0_3; omega)
              (by clear * - hbd2 hc0_3; omega) (by clear * - hbd2 hb0_3; omega)
              hkr_eq hkr2_eq
          · exact realizable2_swap_bc (both_const_wv_eq_zero hp4 hpq_s hC_eq hB_eq hC_sum hb0_3
              (by clear * - hgt hne_bc; omega) hc0_lt (by rw [Nat.gcd_comm]; exact hcop)
              (by clear * - hkr; omega) (by clear * - hkr hmBC hk_mB hr_mC hmB3 hmC3 hp4; omega)
              (by clear * - hr_mC hmC3; omega) (by clear * - hk_mB hmB3; omega)
              (by clear * - hbd1 hb0_3; omega) (by clear * - hbd1 hc0_3; omega)
              (by clear * - hbd2 hb0_3; omega) (by clear * - hbd2 hc0_3; omega)
              hkr_eq.symm hkr2_eq.symm)
      · exact htie_m1 k r (Or.inl hkr) hk_mB hr_mC hdiff hv_lt
    · push Not at hnojump
      rcases hnojump with ⟨k, hk_lo, hk_lt, hPk_gt, hQk1_lt⟩
      have hr2 : 2 ≤ p - 1 - k := by clear * - hk_lt hp4; omega
      have hstep : ((p - 1 - k : ℕ) : ℤ) * c0 - (k : ℤ) * b0 -
          (((p - 1 - (k + 1) : ℕ) : ℤ) * c0 - ((k + 1 : ℕ) : ℤ) * b0) = (b0 : ℤ) + (c0 : ℤ) := by
        have hsub : p - 1 - k = (p - 1 - (k + 1)) + 1 := by clear * - hk_lt hp4; omega
        rw [hsub]; push_cast; ring
      have hb0_eq : b0 = w - 1 := by clear * - hPk_gt hQk1_lt hstep hb0_lt hc0_lt; omega
      have hc0_eq : c0 = v - 1 := by clear * - hPk_gt hQk1_lt hstep hb0_lt hc0_lt; omega
      have hDk_eq : ((p - 1 - k : ℕ) : ℤ) * c0 - (k : ℤ) * b0 = (w : ℤ) - 1 := by
        clear * - hPk_gt hQk1_lt hstep hb0_eq hc0_eq hv4 hvw; omega
      have hv_lt : v < w := by
        by_contra hge
        have heq : w = v := by clear * - hvw hge; omega
        have hbc_eq : b0 = c0 := by clear * - hb0_eq hc0_eq heq; omega
        rw [hbc_eq, Nat.gcd_self] at hcop; clear * - hcop hc0_3; omega
      have hC1_eq : ((p - 1 - k) - 1) * (v - 1) = (w - v) + k * (w - 1) := by
        have h1 : ((p - 1 - k) - 1) * c0 + c0 = (p - 1 - k) * c0 := by
          have : ((p - 1 - k) - 1) + 1 = p - 1 - k := by clear * - hr2; omega
          calc ((p - 1 - k) - 1) * c0 + c0 = (((p - 1 - k) - 1) + 1) * c0 := by ring
            _ = (p - 1 - k) * c0 := by rw [this]
        rw [hc0_eq] at h1
        rw [hb0_eq, hc0_eq] at hDk_eq
        clear * - h1 hDk_eq hv_lt hv4; omega
      exact both_const_c4_yy_close (k := k) (r := p - 1 - k) hp4 hpq_s hmB3 hmC3 hmBC hv4 hv_lt
        (by rwa [← hb0_eq, ← hc0_eq]) (by rwa [← hb0_eq]) (by rwa [← hc0_eq])
        hB_sum hC_sum (by clear * - hk_lt hp4; omega) hr2
        (by clear * - hk_lt; omega) (by clear * - hk_lo hp4 hmC3; omega) hC1_eq
  · -- Left endpoint fails: Δ(k_lo) ≤ -(v - 1) forces k_lo = 1, p - 1 ≤ mC - 1, b0 = w - 1, c0 = v - 1
    have hkc_wall_contra : p - 1 - k_lo = mC - 1 → False := by
      intro hr_eq
      have hk2_eq : mB - k_lo = q - 2 := by clear * - hr_eq hmBC hp4 hmC3; omega
      have h1 : (k_lo + (q - 2)) * b0 = mB * b0 := by congr 1; clear * - hk2_eq hlo_le_hi hmB3; omega
      have h2 : (mC - 1) * c0 + c0 = mC * c0 := by
        have : (mC - 1) + 1 = mC := by clear * - hmC3; omega
        calc (mC - 1) * c0 + c0 = ((mC - 1) + 1) * c0 := by ring
          _ = mC * c0 := by rw [this]
      have h3 : 2 * 3 ≤ (q - 2) * b0 := Nat.mul_le_mul (by clear * - hp4 hpq; omega) hb0_3
      have htot : ((p - 1 - k_lo : ℕ) : ℤ) * c0 - (k_lo : ℤ) * b0 =
          ((w : ℤ) - (v : ℤ)) + ((q - 2 : ℕ) : ℤ) * b0 - (c0 : ℤ) := by
        rw [hr_eq]
        have h1' : (k_lo : ℤ) * b0 + ((q - 2 : ℕ) : ℤ) * b0 = (mB : ℤ) * b0 := by
          exact_mod_cast (by simpa [Nat.add_mul] using h1)
        have h2' : ((mC - 1 : ℕ) : ℤ) * c0 + (c0 : ℤ) = (mC : ℤ) * c0 := by exact_mod_cast h2
        clear * - h1' h2' hBs hCs; omega
      clear * - hQ_lo htot h3 hc0_lt hvw hv4; omega
    have hklo_1 : k_lo = 1 := by
      by_contra hne
      exact hkc_wall_contra (by clear * - hne hmC3; omega)
    have hp_mC : p - 1 ≤ mC - 1 := by
      by_contra hgt
      exact hkc_wall_contra (by clear * - hklo_1 hgt hmC3; omega)
    have hpc_le : (p - 2) * c0 + (v - 1) ≤ b0 := by
      have hr_eq : p - 1 - k_lo = p - 2 := by clear * - hklo_1 hp4; omega
      rw [hr_eq, hklo_1] at hQ_lo; clear * - hQ_lo hv4; omega
    have hpm1_split : (p - 1) * c0 = (p - 2) * c0 + c0 := by
      have : p - 1 = (p - 2) + 1 := by clear * - hp4; omega
      rw [this, Nat.add_mul, one_mul]
    have hpm1_ge : w - 1 ≤ (p - 1) * c0 := by
      by_contra hlt; exact hstar ⟨hp_mC, by clear * - hlt hv4 hvw; omega⟩
    have hb0_eq : b0 = w - 1 := by clear * - hpm1_split hpc_le hc0_lt hpm1_ge hb0_lt; omega
    have hc0_eq : c0 = v - 1 := by clear * - hpm1_split hpc_le hpm1_ge hb0_eq hc0_lt hv4 hvw; omega
    have hpm2_eq : (p - 2) * (v - 1) = (w - v) + 0 * (w - 1) := by
      rw [hc0_eq] at hpm1_split hpm1_ge
      rw [hb0_eq, hc0_eq] at hpc_le
      clear * - hpm1_split hpc_le hpm1_ge hv4 hvw; omega
    have hv_lt : v < w := by
      have h23 : 2 * 3 ≤ (p - 2) * c0 := Nat.mul_le_mul (by clear * - hp4; omega) hc0_3
      rw [hc0_eq] at h23; clear * - h23 hpm2_eq; omega
    exact both_const_c4_yy_close (k := 0) (r := p - 1) hp4 hpq_s hmB3 hmC3 hmBC hv4 hv_lt
      (by rwa [← hb0_eq, ← hc0_eq]) (by rwa [← hb0_eq]) (by rwa [← hc0_eq])
      hB_sum hC_sum (by clear * -; omega) (by clear * - hp4; omega)
      (by clear * - hmB3; omega) hp_mC hpm2_eq

private lemma exists_split_const_fun {n c T1 : ℕ} (hc1 : 1 ≤ c) (hT1 : T1 ≤ n * c) :
    ∃ r1 r2 : Fin n → ℕ, (∀ i, r1 i + r2 i = c) ∧ (∑ i : Fin n, r1 i) = T1 := by
  set a := T1 / c
  set b := T1 % c
  have hdiv : a * c + b = T1 := by
    have := Nat.div_add_mod T1 c; rw [mul_comm] at this; exact this
  have hb_lt : b < c := Nat.mod_lt T1 (by clear * - hc1; omega)
  let r1 : Fin n → ℕ := fun i => if i.val < a then c else if i.val = a then b else 0
  let r2 : Fin n → ℕ := fun i => c - r1 i
  refine ⟨r1, r2, fun i => ?_, ?_⟩
  · dsimp only [r1, r2]
    split_ifs <;> (clear * - hb_lt; omega)
  · by_cases ha_eq : a = n
    · have hb0 : b = 0 := by
        rw [ha_eq] at hdiv; clear * - hdiv hT1; omega
      have hsum : (∑ i : Fin n, r1 i) = ∑ _ : Fin n, c := by
        apply Finset.sum_congr rfl; intro i _
        have hi : i.val < a := ha_eq ▸ i.isLt
        simp [r1, hi]
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [ha_eq, hb0, add_zero] at hdiv; exact hdiv
    · have ha_lt : a < n := by
        have ha_le : a ≤ n := by
          by_contra hgt
          have h1 : (n + 1) * c ≤ a * c := Nat.mul_le_mul_right c (by clear * - hgt; omega)
          nlinarith only [h1, hdiv, hT1, hc1]
        clear * - ha_le ha_eq; omega
      have hpart : (∑ i : Fin n, r1 i) =
          (∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < a), c) +
          (∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val = a), b) := by
        have h1 : ∀ i : Fin n, r1 i = (if i.val < a then c else 0) + (if i.val = a then b else 0) := by
          intro i; dsimp only [r1]; split_ifs with h1 h2
          · exfalso; clear * - h1 h2; omega
          · simp
          · simp
          · simp
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hcard1 : (Finset.univ.filter (fun j : Fin n => j.val < a)).card = a := by
        let f : Fin a ↪ Fin n :=
          ⟨fun j => ⟨j.val, lt_trans j.isLt ha_lt⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have heq : Finset.univ.filter (fun j : Fin n => j.val < a) = Finset.univ.map f := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · rintro ⟨x, rfl⟩; exact x.isLt
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcard2 : (Finset.univ.filter (fun j : Fin n => j.val = a)).card = 1 := by
        have heq : Finset.univ.filter (fun j : Fin n => j.val = a) = {⟨a, ha_lt⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [heq, Finset.card_singleton]
      rw [hpart, Finset.sum_const, hcard1, Finset.sum_const, hcard2, smul_eq_mul, smul_eq_mul, one_mul]
      exact hdiv

private lemma r2_eq_c2k {d p q s : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_eq : p = q) (hpq_s : p + q + s = d)
    (hBC : B = C) (hB_sum : B.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB3 : ∀ x ∈ B, 3 ≤ x) :
    Realizable2 d p q s B C := by
  let L : List ℕ := B.toList
  have hLB : (L : Multiset ℕ) = B := Multiset.coe_toList B
  have hLlen : L.length = p := by
    have hc : L.length = B.card := Multiset.length_toList B
    rw [hBC] at hc hBC_pq; clear * - hc hBC_pq hpq_eq; omega
  have hLsum : L.sum = d := by
    have hs : L.sum = B.sum := by rw [← Multiset.sum_coe, hLB]
    rw [hs, hB_sum]
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    have : x ∈ B := by rw [← hLB]; exact Multiset.mem_coe.mpr hx
    have := hB3 x this; clear * - this; omega
  rcases c2k_of_eq_list L (by clear * - hLlen hp4; omega) hL2 with
    ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _, _, _⟩
  apply realizable2_cast hLsum
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hLlen, hLsum]
    have hs : d - 2 * p = s := by clear * - hpq_eq hpq_s; omega
    rw [hs, ← hpq_eq]
  · rw [hfy, hLB]
  · rw [hfz, hLB, hBC]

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

/-- Helper for `R2` multi-trees: `HasMultiTree (w1 + B1.sum) (w1 ::ₘ B1) C1` when
    `B1 = replicate a0 (w - 1) + replicate a1 w`, `C1 = replicate c0 (v - 1) + replicate c1 v`,
    under a simple explicit certificate (star, `w1 ≤ 2`, mixed `B1`, mixed `C1`, or non-dividing pair). -/

private lemma r2_mt_helper {w v w1 a0 a1 c0 c1 : ℕ}
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw1 : 1 ≤ w1) (hc_pos : 1 ≤ c0 + c1)
    (hsum : w1 + (a0 * (w - 1) + a1 * w) = c0 * (v - 1) + c1 * v)
    (hok : a0 + a1 = 0 ∨ w1 ≤ 2 ∨ (1 ≤ a0 ∧ 1 ≤ a1) ∨ (1 ≤ c0 ∧ 1 ≤ c1) ∨
      (a0 = 0 ∧ c1 = 0 ∧ ¬ (v - 1 ∣ w ∧ v - 1 ∣ w1)) ∨
      (a1 = 0 ∧ c0 = 0 ∧ ¬ (v ∣ (w - 1) ∧ v ∣ w1)) ∨
      (a0 = 0 ∧ c0 = 0 ∧ ¬ (v ∣ w ∧ v ∣ w1)) ∨
      (a1 = 0 ∧ c1 = 0 ∧ ¬ (v - 1 ∣ (w - 1) ∧ v - 1 ∣ w1))) :
    HasMultiTree (w1 + (Multiset.replicate a0 (w - 1) + Multiset.replicate a1 w).sum)
      (w1 ::ₘ (Multiset.replicate a0 (w - 1) + Multiset.replicate a1 w))
      (Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v) := by
  set B1 := Multiset.replicate a0 (w - 1) + Multiset.replicate a1 w
  set C1 := Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v
  have hB1s : B1.sum = a0 * (w - 1) + a1 * w := by simp [B1]
  have hC1s : C1.sum = c0 * (v - 1) + c1 * v := by simp [C1]
  have hC1_ne : C1 ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hc_pos; omega
  have hB1_3 : ∀ x ∈ B1, 3 ≤ x := fun x hx => by
    simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hvw; omega)
  have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => by
    simp only [C1, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hB1_pos : ∀ x ∈ B1, 0 < x := fun x hx => by have := hB1_3 x hx; clear * - this; omega
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by have := hC1_3 y hy; clear * - this; omega
  have hcsum : C1.sum = w1 + B1.sum := by rw [hC1s, hB1s, hsum]
  rcases hok with hstar | hw1_2 | ⟨ha0, ha1⟩ | ⟨hc0, hc1⟩ | hrest
  · have ha0 : a0 = 0 := by clear * - hstar; omega
    have ha1 : a1 = 0 := by clear * - hstar; omega
    exact hasMultiTree_of_star_or_pair hw1 hC1_ne hB1_pos hC1_pos rfl hcsum (Or.inl (by simp [B1, ha0, ha1]))
  · exact hasMultiTree_of_extra_lt_min hw1 hC1_ne (fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · have := hB1_3 x h; clear * - this hw1_2; omega
      · have := hC1_3 x h; clear * - this hw1_2; omega) rfl hcsum
  · apply hasMultiTree_of_extra_gcd_not_mem hw1 hC1_ne hB1_pos hC1_pos rfl hcsum
    intro hmem
    set g := ((w1 ::ₘ B1) + C1).gcd
    have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha0; omega, rfl⟩))))))
    have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - ha1; omega, rfl⟩))))))
    have hsub : g ∣ w - (w - 1) := Nat.dvd_sub h2 h1
    rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at hsub
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
    rcases Multiset.mem_add.mp hmem with h | h
    · have := hB1_3 g h; clear * - hg1 this; omega
    · have := hC1_3 g h; clear * - hg1 this; omega
  · apply hasMultiTree_of_extra_gcd_not_mem hw1 hC1_ne hB1_pos hC1_pos rfl hcsum
    intro hmem
    set g := ((w1 ::ₘ B1) + C1).gcd
    have h1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hc0; omega, rfl⟩)))))
    have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hc1; omega, rfl⟩)))))
    have hsub : g ∣ v - (v - 1) := Nat.dvd_sub h2 h1
    rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
    rcases Multiset.mem_add.mp hmem with h | h
    · have := hB1_3 g h; clear * - hg1 this; omega
    · have := hC1_3 g h; clear * - hg1 this; omega
  · by_cases hB0 : a0 + a1 = 0
    · have ha0 : a0 = 0 := by clear * - hB0; omega
      have ha1 : a1 = 0 := by clear * - hB0; omega
      exact hasMultiTree_of_star_or_pair hw1 hC1_ne hB1_pos hC1_pos rfl hcsum (Or.inl (by simp [B1, ha0, ha1]))
    apply hasMultiTree_of_extra_gcd_not_mem hw1 hC1_ne hB1_pos hC1_pos rfl hcsum
    intro hmem
    set g := ((w1 ::ₘ B1) + C1).gcd
    have hgw1 : g ∣ w1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have hg_allB : ∀ x ∈ B1, g ∣ x := fun x hx =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
    have hg_allC : ∀ y ∈ C1, g ∣ y := fun y hy =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
    rcases hrest with ⟨rfl, rfl, hnd⟩ | ⟨rfl, rfl, hnd⟩ | ⟨rfl, rfl, hnd⟩ | ⟨rfl, rfl, hnd⟩
    · have ha1 : 1 ≤ a1 := by clear * - hB0; omega
      have hc0' : 1 ≤ c0 := by clear * - hc_pos; omega
      have hgw : g ∣ w := hg_allB w (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - ha1; omega, rfl⟩)))
      have hgv : g ∣ v - 1 := hg_allC (v - 1) (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hc0'; omega, rfl⟩)))
      have hg_le : g ≤ v - 1 := dvd_le_of_pos (by clear * - hv4; omega) hgv
      rcases Multiset.mem_add.mp hmem with h | h
      · simp only [B1, Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at h
        clear * - h hg_le hv4 hvw; omega
      · simp only [C1, Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at h
        exact hnd ⟨h.2 ▸ hgw, h.2 ▸ hgw1⟩
    · have ha0 : 1 ≤ a0 := by clear * - hB0; omega
      have hc1' : 1 ≤ c1 := by clear * - hc_pos; omega
      have hgw : g ∣ w - 1 := hg_allB (w - 1) (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha0; omega, rfl⟩)))
      have hgv : g ∣ v := hg_allC v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hc1'; omega, rfl⟩)))
      have hg_le : g ≤ v := dvd_le_of_pos (by clear * - hv4; omega) hgv
      rcases Multiset.mem_add.mp hmem with h | h
      · simp only [B1, Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at h
        have hge : g = w - 1 := h.2
        by_cases hwv : w = v
        · have hg1 : g ∣ v - (v - 1) := Nat.dvd_sub hgv (hwv ▸ hgw)
          rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hg1
          have := Nat.le_of_dvd Nat.one_pos hg1; clear * - this hge hv4 hvw; omega
        · have heq : v = g := by clear * - hge hg_le hv4 hvw hwv; omega
          exact hnd ⟨heq ▸ hgw, heq ▸ hgw1⟩
      · simp only [C1, Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at h
        exact hnd ⟨h.2 ▸ hgw, h.2 ▸ hgw1⟩
    · have ha1 : 1 ≤ a1 := by clear * - hB0; omega
      have hc1' : 1 ≤ c1 := by clear * - hc_pos; omega
      have hgw : g ∣ w := hg_allB w (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - ha1; omega, rfl⟩)))
      have hgv : g ∣ v := hg_allC v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hc1'; omega, rfl⟩)))
      have hg_le : g ≤ v := dvd_le_of_pos (by clear * - hv4; omega) hgv
      rcases Multiset.mem_add.mp hmem with h | h
      · simp only [B1, Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at h
        have heq : v = g := by clear * - h hg_le hv4 hvw; omega
        exact hnd ⟨heq ▸ hgw, heq ▸ hgw1⟩
      · simp only [C1, Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at h
        exact hnd ⟨h.2 ▸ hgw, h.2 ▸ hgw1⟩
    · have ha0 : 1 ≤ a0 := by clear * - hB0; omega
      have hc0' : 1 ≤ c0 := by clear * - hc_pos; omega
      have hgw : g ∣ w - 1 := hg_allB (w - 1) (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha0; omega, rfl⟩)))
      have hgv : g ∣ v - 1 := hg_allC (v - 1) (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hc0'; omega, rfl⟩)))
      have hg_le : g ≤ v - 1 := dvd_le_of_pos (by clear * - hv4; omega) hgv
      rcases Multiset.mem_add.mp hmem with h | h
      · simp only [B1, Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at h
        have heq : v - 1 = g := by clear * - h hg_le hv4 hvw; omega
        exact hnd ⟨heq ▸ hgw, heq ▸ hgw1⟩
      · simp only [C1, Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at h
        exact hnd ⟨h.2 ▸ hgw, h.2 ▸ hgw1⟩

private lemma solve_r2_a_t1 {d p q s w b1 c1 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB4 : 4 ≤ B.card) (hBC_pq : B.card + C.card = p + q)
    (hw4 : 4 ≤ w)
    (hB_eq : B = (w - 1) ::ₘ Multiset.replicate b1 w)
    (hC_eq : C = (w - 1) ::ₘ Multiset.replicate c1 w) :
    Realizable2 d p q s B C := by
  have hB3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
    rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | h
    · clear * - hw4; omega
    · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hw4; omega
  have hC3 : ∀ y ∈ C, 3 ≤ y := fun y hy => by
    rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | h
    · clear * - hw4; omega
    · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hw4; omega
  have hB2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by have := hB3 x hx; clear * - this; omega
  have hC2 : ∀ y ∈ C, 2 ≤ y := fun y hy => by have := hC3 y hy; clear * - this; omega
  have hBs : (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hCs : (w - 1) + c1 * w = d := by
    have := congrArg Multiset.sum hC_eq; rw [hC_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hbc_eq : b1 = c1 := by
    have hmul : b1 * w = c1 * w := by clear * - hBs hCs; omega
    exact Nat.eq_of_mul_eq_mul_right (by clear * - hw4; omega) hmul
  subst hbc_eq
  have hBC_eq : B = C := by rw [hB_eq, hC_eq]
  have hb1_3 : 3 ≤ b1 := by
    have := congrArg Multiset.card hB_eq; simp at this; clear * - this hB4; omega
  have h2b : 2 * (b1 + 1) = p + q := by
    have h1 := congrArg Multiset.card hB_eq; simp at h1
    rw [← hBC_eq] at hBC_pq; clear * - h1 hBC_pq; omega
  by_cases hpq_eq : p = q
  · exact r2_eq_c2k hp4 hpq_eq hpq_s hBC_eq hB_sum hBC_pq hB3
  have hp_lt : p < q := by clear * - hpq hpq_eq; omega
  by_cases hodd : p % 2 = 1
  · -- p = 2*k + 1 (k >= 2, k <= b1 - 2): M1 with B1 = [w^k], C1 = [w-1, w^{k-1}], Δ = -1!
    set k := (p - 1) / 2
    have hk2 : 2 ≤ k := by clear * - hp4 hodd; omega
    have h2k : 2 * k = p - 1 := by clear * - hp4 hodd; omega
    have hk_le : k ≤ b1 - 2 := by clear * - h2b h2k hp_lt; omega
    set B1 := Multiset.replicate k w
    set B2 := (w - 1) ::ₘ Multiset.replicate (b1 - 1 - k) w
    set C1 := (w - 1) ::ₘ Multiset.replicate (k - 1) w
    set C2 := Multiset.replicate (b1 - k) w
    have hB_sp : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ Multiset.replicate (b1 - 1) w := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hb1_3; omega
      rw [h1, replicate_split_card (b1 - 1) k w (by clear * - hk_le hb1_3; omega)]
      simp only [B1, B2, ← Multiset.singleton_add]; abel
    have hC_sp : C = w ::ₘ (C1 + C2) := by
      rw [hC_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ Multiset.replicate (b1 - 1) w := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hb1_3; omega
      rw [h1, replicate_split_card (b1 - 1) (k - 1) w (by clear * - hk2 hk_le hb1_3; omega),
        show b1 - 1 - (k - 1) = b1 - k by clear * - hk2 hk_le hb1_3; omega]
      simp only [C1, C2, ← Multiset.singleton_add]; abel
    have hB1s : B1.sum = k * w := by simp [B1]
    have hC1s : C1.sum = k * w - 1 := by
      simp only [C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : 1 * w + (k - 1) * w = k * w := by rw [← Nat.add_mul]; congr 1; clear * - hk2; omega
      clear * - h1 hw4; omega
    have hD : ((C1.sum : ℤ) - (B1.sum : ℤ)) = -1 := by
      have hkw1 : 1 ≤ k * w := by nlinarith only [hk2, hw4]
      clear * - hB1s hC1s hkw1; omega
    have hgn1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
      rw [hD]; intro hmem
      have hle : ((1 : ℕ) ::ₘ (B1 + C1)).gcd ≤ 1 := dvd_le_of_pos Nat.one_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
      have h3 : 3 ≤ ((1 : ℕ) ::ₘ (B1 + C1)).gcd := by
        rcases Multiset.mem_add.mp hmem with h | h
        · exact hB3 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        · exact hC3 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      clear * - hle h3; omega
    have hgn2 : ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
      rw [hD, show Int.natAbs (((w : ℤ) - (w : ℤ)) - -1) = 1 by omega]; intro hmem
      have hle : ((1 : ℕ) ::ₘ (B2 + C2)).gcd ≤ 1 := dvd_le_of_pos Nat.one_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
      have h3 : 3 ≤ ((1 : ℕ) ::ₘ (B2 + C2)).gcd := by
        rcases Multiset.mem_add.mp hmem with h | h
        · exact hB3 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        · exact hC3 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      clear * - hle h3; omega
    exact solve_2edge_of_validDelta hw4 le_rfl hB_sp hC_sp hB_sum hC_sum hpq_s
      (Or.inl ⟨by simp [B1, C1]; clear * - hk2 h2k hp4; omega,
        by simp [B2, C2]; clear * - hk2 hk_le h2k h2b hb1_3 hp4; omega⟩)
      (by intro h0; have := congrArg Multiset.card h0; simp only [B1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk2; omega)
      Multiset.cons_ne_zero Multiset.cons_ne_zero
      (by intro h0; have := congrArg Multiset.card h0; simp only [C2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk_le hb1_3; omega)
      hB2 hC2 (by rw [hD]; unfold ValidDelta; clear * - hw4; omega) hgn1 hgn2
  · -- p = 2*k + 2 (k >= 1, k <= b1 - 2): C_4 (YZ) with y1 = w-1, y2 = w, z1 = w, z2 = w-1, w1 = 1, v2 = 1!
    set k := (p - 2) / 2
    have hk1 : 1 ≤ k := by clear * - hp4 hodd; omega
    have h2k : 2 * k = p - 2 := by clear * - hp4 hodd; omega
    have hk_le : k ≤ b1 - 2 := by clear * - h2b h2k hp_lt; omega
    set B1 := (w - 1) ::ₘ Multiset.replicate (k - 1) w
    set B2 := Multiset.replicate (b1 - 1 - k) w
    set C1 := Multiset.replicate k w
    set C2 := (w - 1) ::ₘ Multiset.replicate (b1 - 2 - k) w
    have hB_c4 : B = ((w - 1) + 1) ::ₘ w ::ₘ (B1 + B2) := by
      rw [show w - 1 + 1 = w by clear * - hw4; omega, hB_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ w ::ₘ Multiset.replicate (b1 - 2) w := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1; clear * - hb1_3; omega
      rw [h1, replicate_split_card (b1 - 2) (k - 1) w (by clear * - hk1 hk_le hb1_3; omega),
        show b1 - 2 - (k - 1) = b1 - 1 - k by clear * - hk1 hk_le hb1_3; omega]
      simp only [B1, B2, ← Multiset.singleton_add]; abel
    have hC_c4 : C = w ::ₘ ((w - 1) + 1) ::ₘ (C1 + C2) := by
      rw [show w - 1 + 1 = w by clear * - hw4; omega, hC_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ w ::ₘ Multiset.replicate (b1 - 2) w := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1; clear * - hb1_3; omega
      rw [h1, replicate_split_card (b1 - 2) k w (by clear * - hk_le hb1_3; omega)]
      simp only [C1, C2, ← Multiset.singleton_add]; abel
    have hB1s : 1 + B1.sum = k * w := by
      simp only [B1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : 1 * w + (k - 1) * w = k * w := by rw [← Nat.add_mul]; congr 1; clear * - hk1; omega
      clear * - h1 hw4; omega
    have hC1s : C1.sum = k * w := by simp [C1]
    have hB2s : B2.sum = (b1 - 1 - k) * w := by simp [B2]
    have hC2s : 1 + C2.sum = (b1 - 1 - k) * w := by
      simp only [C2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : 1 * w + (b1 - 2 - k) * w = (b1 - 1 - k) * w := by
        rw [← Nat.add_mul]; congr 1; clear * - hk_le hb1_3; omega
      clear * - h1 hw4; omega
    have ht1 : HasMultiTree (k * w) (1 ::ₘ B1) C1 :=
      hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk1; omega)
        (fun x hx => by
          rcases Multiset.mem_add.mp hx with h | h
          · have := hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))); clear * - this; omega
          · have := hC3 x (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))); clear * - this; omega)
        hB1s hC1s
    have ht2 : HasMultiTree ((b1 - 1 - k) * w) B2 (1 ::ₘ C2) :=
      multiTree_symm (hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have := congrArg Multiset.card h0; simp only [B2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk_le hb1_3; omega)
        (fun x hx => by
          rcases Multiset.mem_add.mp hx with h | h
          · have := hC3 x (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))); clear * - this; omega
          · have := hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))); clear * - this; omega)
        hC2s hB2s)
    have hd_eq : (w - 1) + w + k * w + (b1 - 1 - k) * w = d := by
      have h1 : (1 + k + (b1 - 1 - k)) * w = b1 * w := by congr 1; clear * - hk_le hb1_3; omega
      nlinarith only [h1, hBs, hw4]
    have hd1_ge : B1.card + C1.card ≤ k * w := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B1) (k := 3) (fun x hx =>
        hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun y hy =>
        hC3 y (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))))
      clear * - h1 h2 hB1s hC1s; omega
    have hd2_ge : B2.card + C2.card ≤ (b1 - 1 - k) * w := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun x hx =>
        hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun y hy =>
        hC3 y (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))))
      clear * - h1 h2 hB2s hC2s; omega
    exact glue_c4_yz (by clear * - hw4; omega) (by clear * - hw4; omega) (by clear * - hw4; omega)
      (by clear * - hw4; omega) (by clear * - hw4; omega) hB_c4 hC_c4 hd_eq hpq_s
      (by simp [B1, C1]; clear * - hk1 h2k hp4; omega)
      (by simp [B2, C2]; clear * - hk1 hk_le h2k h2b hb1_3 hp4; omega)
      hd1_ge hd2_ge ht1 ht2

private lemma solve_r2_a_tge2 {d p q s w v t b1 c1 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB4 : 4 ≤ B.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (ht2 : 2 ≤ t) (hw_eq : w = t * v)
    (hB_eq : B = (w - 1) ::ₘ Multiset.replicate b1 w)
    (hC_eq : C = (v - 1) ::ₘ Multiset.replicate c1 v) :
    Realizable2 d p q s B C := by
  set nB := b1 + 1
  set nC := c1 + 1
  have hnB4 : 4 ≤ nB := by
    have := congrArg Multiset.card hB_eq; simp at this; clear * - this hB4; omega
  have hBs : nB * w - 1 = d := by
    have h1 := congrArg Multiset.sum hB_eq
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at h1
    have h2 : w + b1 * w = nB * w := by dsimp [nB]; ring
    have hw1 : 1 ≤ w := by nlinarith only [hv4, ht2, hw_eq]
    clear * - h1 h2 hw1; omega
  have hCs : nC * v - 1 = d := by
    have h1 := congrArg Multiset.sum hC_eq
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at h1
    have h2 : v + c1 * v = nC * v := by dsimp [nC]; ring
    clear * - h1 h2 hv4; omega
  have hw_ge8 : 8 ≤ w := by nlinarith only [hv4, ht2, hw_eq]
  have hw_ge_2v : 2 * v ≤ w := by nlinarith only [hv4, ht2, hw_eq]
  have hnC_eq : nC = t * nB := by
    have h1 : nC * v = (t * nB) * v := by
      have hnbw : nB * w = (t * nB) * v := by rw [hw_eq]; ring
      have hd1 : 2 ≤ nB * w := by nlinarith only [hnB4, hv4, ht2, hw_eq]
      have hd2 : 2 ≤ nC * v := by clear * - hBs hCs hd1; omega
      clear * - hBs hCs hnbw hd1 hd2; omega
    exact Nat.eq_of_mul_eq_mul_right (by clear * - hv4; omega) h1
  have hBC_sum : nB + nC = p + q := by
    have h1 := congrArg Multiset.card hB_eq; simp at h1
    have h2 := congrArg Multiset.card hC_eq; simp at h2
    clear * - h1 h2 hBC_pq; omega
  have hB3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
    rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | h
    · clear * - hw_ge8; omega
    · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hw_ge8; omega
  have hC3 : ∀ y ∈ C, 3 ≤ y := fun y hy => by
    rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | h
    · clear * - hv4; omega
    · rw [Multiset.mem_replicate] at h; rw [h.2]; clear * - hv4; omega
  have hB2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by have := hB3 x hx; clear * - this; omega
  have hC2 : ∀ y ∈ C, 2 ≤ y := fun y hy => by have := hC3 y hy; clear * - this; omega
  -- Branch 1: nB <= p -> c2k_leaf_free_stars_y on L = [v - 1, v^{nB - 1}] with (t - 1) v-stars per vertex!
  by_cases hle_p : nB ≤ p
  · let L : List ℕ := (v - 1) :: List.replicate (nB - 1) v
    have hLlen : L.length = nB := by simp [L]; clear * - hnB4; omega
    have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
      simp only [L, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
    have hT_tot : p - nB ≤ nB * (t - 1) := by
      have : nB * (t - 1) + nB = nC := by
        rw [hnC_eq]; have : (t - 1) + 1 = t := by clear * - ht2; omega
        calc nB * (t - 1) + nB = ((t - 1) + 1) * nB := by ring
          _ = t * nB := by rw [this]
      clear * - this hBC_sum hpq hle_p; omega
    rcases exists_split_const_fun (n := L.length) (c := t - 1) (T1 := p - nB)
        (by clear * - ht2; omega) (by rw [hLlen]; exact hT_tot) with ⟨r1, r2, hrr, hsum1⟩
    have hT12 : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = nB * (t - 1) := by
      rw [← Finset.sum_add_distrib]
      have hcongr : (∑ i : Fin L.length, (r1 i + r2 i)) = ∑ _ : Fin L.length, (t - 1) :=
        Finset.sum_congr rfl (fun i _ => hrr i)
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hLlen]
    have hsum2 : (∑ i : Fin L.length, r2 i) = q - nB := by
      have : nB * (t - 1) + nB = nC := by
        rw [hnC_eq]; have : (t - 1) + 1 = t := by clear * - ht2; omega
        calc nB * (t - 1) + nB = ((t - 1) + 1) * nB := by ring
          _ = t * nB := by rw [this]
      clear * - hT12 hsum1 this hBC_sum hle_p hpq; omega
    rcases c2k_leaf_free_stars_y L (by rw [hLlen]; clear * - hnB4; omega) hL2
        (m := v) (by clear * - hv4; omega) r1 r2 with
      ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _, _, _⟩
    have hLsum : L.sum = nB * v - 1 := by
      simp only [L, List.sum_cons, List.sum_replicate, smul_eq_mul]
      have h1 : v + (nB - 1) * v = nB * v := by
        have : 1 + (nB - 1) = nB := by clear * - hnB4; omega
        calc v + (nB - 1) * v = (1 + (nB - 1)) * v := by ring
          _ = nB * v := by rw [this]
      clear * - h1 hv4; omega
    have hD_eq : L.sum + ((∑ i, r1 i) + (∑ i, r2 i)) * v = d := by
      rw [hLsum, hT12]
      have h1 : nB * v + nB * (t - 1) * v = nB * w := by
        rw [hw_eq]; have : 1 + (t - 1) = t := by clear * - ht2; omega
        calc nB * v + nB * (t - 1) * v = nB * ((1 + (t - 1)) * v) := by ring
          _ = nB * (t * v) := by rw [this]
      have hnv1 : 1 ≤ nB * v := by nlinarith only [hnB4, hv4]
      clear * - h1 hBs hnv1; omega
    apply realizable2_cast hD_eq
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, hsum1, hsum2, hLlen]
      have hp_eq : nB + (p - nB) = p := by clear * - hle_p; omega
      have hq_eq : nB + (q - nB) = q := by clear * - hle_p hpq; omega
      have hs_eq : L.sum - 2 * nB + ((p - nB) + (q - nB)) * (v - 1) = s := by
        have h1 : ((p - nB) + (q - nB)) * (v - 1) + ((p - nB) + (q - nB)) =
            ((p - nB) + (q - nB)) * v := by
          have : (v - 1) + 1 = v := by clear * - hv4; omega
          calc ((p - nB) + (q - nB)) * (v - 1) + ((p - nB) + (q - nB)) =
              ((p - nB) + (q - nB)) * ((v - 1) + 1) := by ring
            _ = ((p - nB) + (q - nB)) * v := by rw [this]
        have h2 : 2 * nB ≤ L.sum := by
          have : nB * 3 ≤ nB * v := Nat.mul_le_mul_left nB (by clear * - hv4; omega)
          clear * - this hLsum hnB4; omega
        rw [hsum1, hsum2] at hD_eq
        clear * - h1 h2 hD_eq hpq_s hle_p hpq; omega
      rw [hp_eq, hq_eq, hs_eq]
    · rw [hfy, hB_eq]
      have hof : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * v) =
          (w - 1) :: List.replicate b1 w := by
        apply List.ext_getElem
        · simp [hLlen, nB]
        · intro i h1 h2
          simp only [List.getElem_ofFn, hrr]
          have hv_add : v + (t - 1) * v = w := by
            rw [hw_eq]; have : 1 + (t - 1) = t := by clear * - ht2; omega
            calc v + (t - 1) * v = (1 + (t - 1)) * v := by ring
              _ = t * v := by rw [this]
          cases i with
          | zero =>
            simp only [L, List.getElem_cons_zero]
            clear * - hv_add hv4; omega
          | succ j =>
            simp only [L, List.getElem_cons_succ, List.getElem_replicate]
            exact hv_add
      rw [hof]; rfl
    · rw [hfz, hC_eq, hT12]
      have hLcoe : (L : Multiset ℕ) = (v - 1) ::ₘ Multiset.replicate (nB - 1) v := rfl
      rw [hLcoe, Multiset.cons_add, ← Multiset.replicate_add]
      congr 2
      have : nB * (t - 1) + nB = nC := by
        rw [hnC_eq]; have : (t - 1) + 1 = t := by clear * - ht2; omega
        calc nB * (t - 1) + nB = ((t - 1) + 1) * nB := by ring
          _ = t * nB := by rw [this]
      clear * - this hnB4; omega
  -- Branch 2: p < nB
  have hp_lt_nB : p < nB := by clear * - hle_p; omega
  have hp_lt_c1 : p - 1 ≤ c1 - 1 := by
    have : 2 * nB ≤ nC := by rw [hnC_eq]; exact Nat.mul_le_mul_right nB ht2
    clear * - this hp_lt_nB hnB4; omega
  -- Subcase 2a: p <= t -> M1 k = 0 singleton star!
  by_cases hpt : p ≤ t
  · set C1 := (v - 1) ::ₘ Multiset.replicate (p - 2) v
    set C2 := Multiset.replicate (c1 - (p - 2) - 1) v
    set Bp := (w - 1) ::ₘ Multiset.replicate (b1 - 1) w
    have hC1s : C1.sum = (p - 1) * v - 1 := by
      simp only [C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : v + (p - 2) * v = (p - 1) * v := by
        have : 1 + (p - 2) = p - 1 := by clear * - hp4; omega
        calc v + (p - 2) * v = (1 + (p - 2)) * v := by ring
          _ = (p - 1) * v := by rw [this]
      clear * - h1 hv4; omega
    have hC1_le : C1.sum ≤ w - v - 1 := by
      have h1 : (p - 1) * v ≤ (t - 1) * v := Nat.mul_le_mul_right v (by clear * - hpt; omega)
      have h2 : (t - 1) * v + v = w := by
        rw [hw_eq]; have : (t - 1) + 1 = t := by clear * - ht2; omega
        calc (t - 1) * v + v = ((t - 1) + 1) * v := by ring
          _ = t * v := by rw [this]
      have hpv1 : 3 * 4 ≤ (p - 1) * v := Nat.mul_le_mul (by clear * - hp4; omega) hv4
      clear * - hC1s h1 h2 hv4 hpv1; omega
    set w1 := 1 + C1.sum
    set w2 := w - w1
    set v2 := v - 1
    have hw1_lt : w1 < w := by dsimp only [w1]; clear * - hC1_le hv4 hw_ge8; omega
    have hne2 : w2 ≠ v2 := by dsimp only [w2, v2, w1]; clear * - hC1_le hv4 hw_ge_2v; omega
    have hB_sp : B = (w1 + w2) ::ₘ (0 + Bp) := by
      rw [show w1 + w2 = w by clear * - hw1_lt; omega, zero_add, hB_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ Multiset.replicate (b1 - 1) w := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hnB4; omega
      rw [h1]; simp only [Bp, ← Multiset.singleton_add]; abel
    have hC_sp : C = (1 + v2) ::ₘ (C1 + C2) := by
      rw [show 1 + v2 = v by clear * - hv4; omega, hC_eq]
      have h1 : Multiset.replicate c1 v = v ::ₘ Multiset.replicate (c1 - 1) v := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hp_lt_c1 hp4; omega
      rw [h1, replicate_split_card (c1 - 1) (p - 2) v (by clear * - hp_lt_c1 hp4; omega),
        show c1 - 1 - (p - 2) = c1 - (p - 2) - 1 by clear * - hp_lt_c1 hp4; omega]
      simp only [C1, C2, ← Multiset.singleton_add]; abel
    have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy =>
      hC3 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
    have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy =>
      hC3 y (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
    have hBp_3 : ∀ x ∈ Bp, 3 ≤ x := fun x hx =>
      hB3 x (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (by simpa using hx))
    have hbal2 : w2 + Bp.sum = v2 + C2.sum := by
      have h1 := congrArg Multiset.sum hB_sp; rw [hB_sum] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_sp; rw [hC_sum] at h2; simp at h2
      clear * - h1 h2; omega
    have ht1 : HasMultiTreeEdgeAt w1 {w1} (1 ::ₘ C1) w1 1 :=
      singleton_star_edgeAt le_rfl (fun y hy => by have := hC1_3 y hy; clear * - this; omega) rfl
    have ht2 : HasMultiTreeEdgeAt (w2 + Bp.sum) (w2 ::ₘ Bp) (v2 ::ₘ C2) w2 v2 := by
      apply hasMultiTreeEdgeAt_of_pair (by clear * - hw1_lt; omega) (by clear * - hv4; omega) hne2
        Multiset.cons_ne_zero
        (by intro h0; have := congrArg Multiset.card h0; simp only [C2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hp_lt_c1 hp4; omega)
        (fun x hx => by have := hBp_3 x hx; clear * - this; omega)
        (fun y hy => by have := hC2_3 y hy; clear * - this; omega)
        rfl hbal2.symm (r1 := w - 1) (r2 := w)
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - hnB4; omega, rfl⟩))))
      intro g hg ⟨h1, h2⟩
      have hsub : g ∣ w - (w - 1) := Nat.dvd_sub h2 h1
      rw [show w - (w - 1) = 1 by clear * - hw_ge8; omega] at hsub
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
      rcases Multiset.mem_add.mp hg with h | h
      · have := hBp_3 g h; clear * - hg1 this; omega
      · have := hC2_3 g h; clear * - hg1 this; omega
    exact solve_2edge_of_edgeAt (d1 := w1) (d2 := w2 + Bp.sum) hB_sp hC_sp
      (by have h1 := congrArg Multiset.sum hB_sp; rw [hB_sum] at h1; simp at h1; clear * - h1; omega) hpq_s
      (Or.inl ⟨by simp [C1]; clear * - hp4; omega,
        by simp [Bp, C2]; clear * - hBC_sum hp_lt_c1 hnB4 hp4; omega⟩)
      (face_le_d_of_ge2 (d1 := w1) (w1 := w1) (v1 := 1) (B1 := 0) (C1 := C1)
        (Nat.le_add_right 1 _) le_rfl (fun _ h => by simp at h)
        (fun y hy => by have := hC1_3 y hy; clear * - this; omega)
        (by rw [Multiset.sum_zero, add_zero]) rfl)
      (face_le_d_of_ge2 (by clear * - hw1_lt; omega) (by clear * - hv4; omega)
        (fun x hx => by have := hBp_3 x hx; clear * - this; omega)
        (fun y hy => by have := hC2_3 y hy; clear * - this; omega) rfl hbal2.symm) ht1 ht2
  -- Subcase 2b: p = t + 1 -> glue_c4_yy with y1=y2=z1=z2=v, w1=w2=w-v, B1=0, C1=[v^{t-1}]!
  by_cases hpt1 : p = t + 1
  · set B2 := (w - 1) ::ₘ Multiset.replicate (b1 - 2) w
    set C1 := Multiset.replicate (t - 1) v
    set C2 := (v - 1) ::ₘ Multiset.replicate (c1 - t - 1) v
    have ht3 : 3 ≤ t := by clear * - hp4 hpt1; omega
    have hct : t + 2 ≤ c1 := by
      have : 2 * nB ≤ nC := by rw [hnC_eq]; exact Nat.mul_le_mul_right nB ht2
      clear * - this hp_lt_nB hpt1 hnB4; omega
    have hwv_eq : (t - 1) * v = w - v := by
      rw [hw_eq]; have : (t - 1) + 1 = t := by clear * - ht2; omega
      have h1 : (t - 1) * v + v = t * v := by
        calc (t - 1) * v + v = ((t - 1) + 1) * v := by ring
          _ = t * v := by rw [this]
      clear * - h1; omega
    have hB_c4 : B = (v + (w - v)) ::ₘ (v + (w - v)) ::ₘ (0 + B2) := by
      rw [show v + (w - v) = w by clear * - hw_ge_2v; omega, zero_add, hB_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ w ::ₘ Multiset.replicate (b1 - 2) w := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1; clear * - hnB4; omega
      rw [h1]; simp only [B2, ← Multiset.singleton_add]; abel
    have hC_c4 : C = v ::ₘ v ::ₘ (C1 + C2) := by
      rw [hC_eq]
      have h1 : Multiset.replicate c1 v = v ::ₘ v ::ₘ Multiset.replicate (c1 - 2) v := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1; clear * - hct ht3; omega
      rw [h1, replicate_split_card (c1 - 2) (t - 1) v (by clear * - hct ht3; omega),
        show c1 - 2 - (t - 1) = c1 - t - 1 by clear * - hct ht3; omega]
      simp only [C1, C2, ← Multiset.singleton_add]; abel
    have hC1s : C1.sum = w - v := by simp [C1, hwv_eq]
    have hC2s : (w - v) + B2.sum = C2.sum := by
      have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h1 h2 hC1s hv4 hw_ge8; omega
    have ht1 : HasMultiTree (w - v) ((w - v) ::ₘ 0) C1 :=
      hasMultiTree_of_star_or_pair (by clear * - hw_ge_2v hv4; omega)
        (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this ht3; omega)
        (fun _ h => by simp at h)
        (fun y hy => by simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hv4; omega)
        (by simp) hC1s (Or.inl rfl)
    have ht2 : HasMultiTree C2.sum ((w - v) ::ₘ B2) C2 := by
      have hB2_eq : B2 = Multiset.replicate 1 (w - 1) + Multiset.replicate (b1 - 2) w := by
        simp [B2]
      have hC2_eq : C2 = Multiset.replicate 1 (v - 1) + Multiset.replicate (c1 - t - 1) v := by
        simp [C2]
      rw [← hC2s, hB2_eq, hC2_eq]
      exact r2_mt_helper hv4 (by clear * - hw_ge_2v; omega)
        (by clear * - hw_ge_2v hv4; omega) (by clear * -; omega)
        (by simpa [hB2_eq, hC2_eq] using hC2s)
        (Or.inr (Or.inr (Or.inl ⟨le_rfl, by clear * - hnB4; omega⟩)))
    have hd_eq : v + v + (w - v) + C2.sum = d := by
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h2 hC1s; omega
    have hd1_ge : (0 : Multiset ℕ).card + C1.card ≤ w - v := by
      rw [Multiset.card_zero, zero_add]
      have h1 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun y hy => by
        simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hv4; omega)
      clear * - h1 hC1s; omega
    have hd2_ge : B2.card + C2.card ≤ C2.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun x hx =>
        hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (by simpa using hx))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun y hy =>
        hC3 y (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))))
      clear * - h1 h2 hC2s; omega
    exact glue_c4_yy (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hv4; omega) rfl hB_c4 hC_c4 hd_eq hpq_s
      (by simp [C1]; clear * - hpt1 ht3; omega)
      (by simp [B2, C2]; clear * - hBC_sum hct hpt1 hnB4 ht3; omega)
      hd1_ge hd2_ge ht1 ht2
  -- Subcase 2c: t + 2 <= p < nB: divide p - 1 = k * (t + 1) + j!
  have hp_ge_t2 : t + 2 ≤ p := by clear * - hpt hpt1; omega
  set k := (p - 1) / (t + 1)
  set j := (p - 1) % (t + 1)
  have hdiv : k * (t + 1) + j = p - 1 := by
    have := Nat.div_add_mod (p - 1) (t + 1); rw [mul_comm] at this; exact this
  have hj_le : j ≤ t := by
    have := Nat.mod_lt (p - 1) (by clear * -; omega : 0 < t + 1); clear * - this; omega
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hk0, zero_mul, zero_add] at hdiv; clear * - hdiv hj_le hp_ge_t2; omega
  have hk_le_b1 : k + 2 ≤ b1 := by
    have h3k : k * 3 ≤ k * (t + 1) := Nat.mul_le_mul_left k (by clear * - ht2; omega)
    have hnB_def : nB = b1 + 1 := rfl
    clear * - h3k hdiv hp_lt_nB hk1 hnB_def; omega
  set r := k * t + j
  have hkr : k + r = p - 1 := by
    have : k + (k * t + j) = k * (t + 1) + j := by ring
    dsimp only [r]; clear * - this hdiv; omega
  have hr2 : 2 ≤ r := by
    have : 1 * 2 ≤ k * t := Nat.mul_le_mul hk1 ht2; clear * - this; omega
  have hr_le_c1 : r + 2 ≤ c1 := by
    have : 2 * nB ≤ nC := by rw [hnC_eq]; exact Nat.mul_le_mul_right nB ht2
    have hnC_def : nC = c1 + 1 := rfl
    clear * - this hkr hp_lt_nB hk1 hnC_def; omega
  by_cases hj_t : j = t
  · -- j = t: glue_c4_yy with y1 = v + 1, y2 = v - 1, z1 = v, z2 = v, w1 = w - v - 1, w2 = w - v + 1!
    set B1 := Multiset.replicate k w
    set B2 := (w - 1) ::ₘ Multiset.replicate (b1 - 2 - k) w
    set C1 := (v - 1) ::ₘ Multiset.replicate (r - 2) v
    set C2 := Multiset.replicate (c1 - 1 - (r - 1)) v
    have hr3 : 3 ≤ r := by
      have : 1 * 2 ≤ k * t := Nat.mul_le_mul hk1 ht2; clear * - this hj_t ht2; omega
    have hwv_ge3 : 3 ≤ w - v - 1 := by clear * - hw_ge_2v hv4; omega
    have hB_c4 : B = ((v + 1) + (w - v - 1)) ::ₘ ((v - 1) + (w - v + 1)) ::ₘ (B1 + B2) := by
      rw [show (v + 1) + (w - v - 1) = w by clear * - hw_ge_2v hv4; omega,
        show (v - 1) + (w - v + 1) = w by clear * - hw_ge_2v hv4; omega, hB_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ w ::ₘ Multiset.replicate (b1 - 2) w := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1; clear * - hnB4; omega
      rw [h1, replicate_split_card (b1 - 2) k w (by clear * - hk_le_b1; omega)]
      simp only [B1, B2, ← Multiset.singleton_add]; abel
    have hC_c4 : C = v ::ₘ v ::ₘ (C1 + C2) := by
      rw [hC_eq]
      have h1 : Multiset.replicate c1 v = v ::ₘ v ::ₘ Multiset.replicate (c1 - 2) v := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1; clear * - hr_le_c1 hr3; omega
      rw [h1, replicate_split_card (c1 - 2) (r - 2) v (by clear * - hr_le_c1 hr3; omega),
        show c1 - 2 - (r - 2) = c1 - 1 - (r - 1) by clear * - hr_le_c1 hr3; omega]
      simp only [C1, C2, ← Multiset.singleton_add]; abel
    have hC1s : (w - v - 1) + B1.sum = C1.sum := by
      simp only [B1, C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : v + (r - 2) * v = (r - 1) * v := by
        have : 1 + (r - 2) = r - 1 := by clear * - hr3; omega
        calc v + (r - 2) * v = (1 + (r - 2)) * v := by ring
          _ = (r - 1) * v := by rw [this]
      have h2 : (r - 1) * v = (k * t + (t - 1)) * v := by
        congr 1; dsimp [r]; clear * - hj_t ht2; omega
      have h3 : (k * t + (t - 1)) * v = k * w + (w - v) := by
        rw [hw_eq]
        have : (t - 1) * v + v = t * v := by
          have h : (t - 1) + 1 = t := by clear * - ht2; omega
          calc (t - 1) * v + v = ((t - 1) + 1) * v := by ring
            _ = t * v := by rw [h]
        have h4 : (k * t + (t - 1)) * v = k * (t * v) + (t - 1) * v := by ring
        clear * - this h4; omega
      clear * - h1 h2 h3 hv4 hwv_ge3; omega
    have hC2s : (w - v + 1) + B2.sum = C2.sum := by
      have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h1 h2 hC1s hv4 hwv_ge3; omega
    have ht1 : HasMultiTree C1.sum ((w - v - 1) ::ₘ B1) C1 := by
      have hB1_eq : B1 = Multiset.replicate 0 (w - 1) + Multiset.replicate k w := by simp [B1]
      have hC1_eq : C1 = Multiset.replicate 1 (v - 1) + Multiset.replicate (r - 2) v := by simp [C1]
      rw [← hC1s, hB1_eq, hC1_eq]
      exact r2_mt_helper hv4 (by nlinarith only [hv4, hw_eq, ht2])
        (by clear * - hwv_ge3; omega) (by clear * -; omega)
        (by simpa [hB1_eq, hC1_eq] using hC1s)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, by clear * - hr3; omega⟩))))
    have ht2 : HasMultiTree C2.sum ((w - v + 1) ::ₘ B2) C2 := by
      have hB2_eq : B2 = Multiset.replicate 1 (w - 1) + Multiset.replicate (b1 - 2 - k) w := by simp [B2]
      have hC2_eq : C2 = Multiset.replicate 0 (v - 1) + Multiset.replicate (c1 - 1 - (r - 1)) v := by simp [C2]
      have hk_b2 : 1 ≤ b1 - 2 - k := by
        have h3k : k * 3 ≤ k * (t + 1) := Nat.mul_le_mul_left k (by clear * - ht2; omega)
        have hnB_def : nB = b1 + 1 := rfl
        clear * - h3k hdiv hj_t ht2 hp_lt_nB hk1 hnB_def; omega
      rw [← hC2s, hB2_eq, hC2_eq]
      exact r2_mt_helper hv4 (by nlinarith only [hv4, hw_eq, ht2])
        (by clear * - hwv_ge3; omega) (by clear * - hr_le_c1 hr3; omega)
        (by simpa [hB2_eq, hC2_eq] using hC2s)
        (Or.inr (Or.inr (Or.inl ⟨le_rfl, hk_b2⟩)))
    have hd_eq : (v + 1) + (v - 1) + C1.sum + C2.sum = d := by
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h2 hv4; omega
    have hd1_ge : B1.card + C1.card ≤ C1.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B1) (k := 3) (fun x hx =>
        hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun y hy =>
        hC3 y (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))))
      clear * - h1 h2 hC1s; omega
    have hd2_ge : B2.card + C2.card ≤ C2.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun x hx =>
        hB3 x (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun y hy =>
        hC3 y (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))))
      clear * - h1 h2 hC2s; omega
    exact glue_c4_yy (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hv4; omega) (by clear * - hv4; omega) hB_c4 hC_c4 hd_eq hpq_s
      (by simp [B1, C1]; clear * - hkr hr3 hp4; omega)
      (by simp [B2, C2]; clear * - hBC_sum hkr hk_le_b1 hr_le_c1 hr3 hp4; omega)
      hd1_ge hd2_ge ht1 ht2
  · -- 0 <= j <= t - 1: M1 with B1 = [w^k], C1 = [v - 1, v^{r - 1}], Δ = j * v - 1!
    have hj_lt : j ≤ t - 1 := by clear * - hj_le hj_t; omega
    set B1 := Multiset.replicate k w
    set B2 := (w - 1) ::ₘ Multiset.replicate (b1 - 1 - k) w
    set C1 := (v - 1) ::ₘ Multiset.replicate (r - 1) v
    set C2 := Multiset.replicate (c1 - r) v
    have hB_sp : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq]
      have h1 : Multiset.replicate b1 w = w ::ₘ Multiset.replicate (b1 - 1) w := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hnB4; omega
      rw [h1, replicate_split_card (b1 - 1) k w (by clear * - hk_le_b1; omega)]
      simp only [B1, B2, ← Multiset.singleton_add]; abel
    have hC_sp : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq]
      have h1 : Multiset.replicate c1 v = v ::ₘ Multiset.replicate (c1 - 1) v := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; clear * - hr_le_c1 hr2; omega
      rw [h1, replicate_split_card (c1 - 1) (r - 1) v (by clear * - hr_le_c1 hr2; omega),
        show c1 - 1 - (r - 1) = c1 - r by clear * - hr_le_c1 hr2; omega]
      simp only [C1, C2, ← Multiset.singleton_add]; abel
    have hD : (C1.sum : ℤ) - (B1.sum : ℤ) = (j : ℤ) * (v : ℤ) - 1 := by
      have hB1s : B1.sum = k * t * v := by simp [B1, hw_eq, mul_assoc]
      have hC1s : C1.sum = r * v - 1 := by
        simp only [C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have h1 : v + (r - 1) * v = r * v := by
          have : 1 + (r - 1) = r := by clear * - hr2; omega
          calc v + (r - 1) * v = (1 + (r - 1)) * v := by ring
            _ = r * v := by rw [this]
        clear * - h1 hv4; omega
      have hrv : r * v = k * t * v + j * v := by dsimp [r]; ring
      have hrv1 : 1 ≤ r * v := by nlinarith only [hr2, hv4]
      clear * - hB1s hC1s hrv hrv1; omega
    have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      rw [hD]; unfold ValidDelta
      have hjv_le : j * v ≤ (t - 1) * v := Nat.mul_le_mul_right v hj_lt
      have htv : (t - 1) * v + v = w := by
        rw [hw_eq]; have : (t - 1) + 1 = t := by clear * - ht2; omega
        calc (t - 1) * v + v = ((t - 1) + 1) * v := by ring
          _ = t * v := by rw [this]
      have hne0 : (j : ℤ) * (v : ℤ) - 1 ≠ 0 := by
        by_cases hj0 : j = 0
        · rw [hj0]; norm_num
        · have : 1 * 4 ≤ j * v := Nat.mul_le_mul (by clear * - hj0; omega) hv4
          clear * - this; omega
      refine ⟨?_, ?_, hne0, ?_⟩ <;> (clear * - hjv_le htv hv4; omega)
    have hgn1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
      intro hmem
      set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
      have h1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
      have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
        (Multiset.mem_replicate.mpr ⟨by clear * - hr2; omega, rfl⟩)))))
      have hsub : g ∣ v - (v - 1) := Nat.dvd_sub h2 h1
      rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB3 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h))); clear * - hg1 this; omega
      · have := hC3 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h))); clear * - hg1 this; omega
    have hgn2 : ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
      intro hmem
      set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
      have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
        (Multiset.mem_replicate.mpr ⟨by clear * - hk_le_b1; omega, rfl⟩)))))
      have hsub : g ∣ w - (w - 1) := Nat.dvd_sub h2 h1
      rw [show w - (w - 1) = 1 by clear * - hw_ge8; omega] at hsub
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB3 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h))); clear * - hg1 this; omega
      · have := hC3 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h))); clear * - hg1 this; omega
    exact solve_2edge_of_validDelta hv4 (by nlinarith only [hv4, hw_eq, ht2]) hB_sp hC_sp
      hB_sum hC_sum hpq_s
      (Or.inl ⟨by simp [B1, C1]; clear * - hkr hr2 hp4; omega,
        by simp [B2, C2]; clear * - hBC_sum hkr hk_le_b1 hr_le_c1 hp4; omega⟩)
      (by intro h0; have := congrArg Multiset.card h0; simp only [B1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hk1; omega)
      Multiset.cons_ne_zero Multiset.cons_ne_zero
      (by intro h0; have := congrArg Multiset.card h0; simp only [C2, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hr_le_c1; omega)
      hB2 hC2 hvd hgn1 hgn2

/-- Helper for `R2-B`: closes the `k = 0, (p - 1) * (v - 1) = w - v` tie via `glue_c4_yy`
    using `y1' = 2*v - 2`, `y2' = 2`, `z1 = v`, `z2 = v`, `w1 = w - 2*v + 1`, `w2 = w - 2`. -/

private lemma r2_b_c4_k0_tie {d p q s w v b0 b1 c0 c1 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc1 : 2 ≤ c1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hp_c0 : p ≤ c0) (hwtie : (p - 1) * (v - 1) = w - v) :
    Realizable2 d p q s B C := by
  have hw_ge : 2 * v + 1 ≤ w := by
    have h1 : 3 * (v - 1) ≤ (p - 1) * (v - 1) := Nat.mul_le_mul_right (v - 1) (by clear * - hp4; omega)
    clear * - h1 hwtie hv4; omega
  set w1 := w - 2 * v + 1
  set w2 := w - 2
  set B2 := Multiset.replicate (b0 - 1) (w - 1) + Multiset.replicate (b1 - 1) w
  set C1 := Multiset.replicate (p - 2) (v - 1)
  set C2 := Multiset.replicate (c0 - (p - 2)) (v - 1) + Multiset.replicate (c1 - 2) v
  have hB_c4 : B = ((2 * v - 2) + w1) ::ₘ (2 + w2) ::ₘ (0 + B2) := by
    rw [show 2 * v - 2 + w1 = w - 1 by dsimp [w1]; clear * - hw_ge hv4; omega,
      show 2 + w2 = w by dsimp [w2]; clear * - hw_ge hv4; omega, zero_add, hB_eq,
      replicate_split_card b0 1 (w - 1) hb0, replicate_split_card b1 1 w (by clear * - hb1; omega)]
    simp only [B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_c4 : C = v ::ₘ v ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c0 (p - 2) (v - 1) (by clear * - hp_c0 hp4; omega),
      replicate_split_card c1 2 v hc1]
    simp only [C1, C2, show Multiset.replicate 2 v = v ::ₘ {v} from rfl, ← Multiset.singleton_add]; abel
  have hC1s : C1.sum = w1 := by
    simp only [C1, Multiset.sum_replicate, smul_eq_mul]
    have h1 : (p - 2) * (v - 1) + (v - 1) = (p - 1) * (v - 1) := by
      have : (p - 2) + 1 = p - 1 := by clear * - hp4; omega
      calc (p - 2) * (v - 1) + (v - 1) = ((p - 2) + 1) * (v - 1) := by ring
        _ = (p - 1) * (v - 1) := by rw [this]
    dsimp [w1]; clear * - h1 hwtie hv4 hw_ge; omega
  have hC2s : w2 + B2.sum = C2.sum := by
    have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
    have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
    clear * - h1 h2 hC1s hv4 hw_ge; omega
  have hB2_3 : ∀ x ∈ B2, 3 ≤ x := fun x hx => by
    simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hw_ge; omega)
  have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => by
    simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hv4; omega
  have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy => by
    simp only [C2, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have ht1 : HasMultiTree w1 (w1 ::ₘ 0) C1 :=
    hasMultiTree_of_star_or_pair (by dsimp [w1]; clear * - hw_ge hv4; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hp4; omega)
      (fun _ h => by simp at h) (fun y hy => by have := hC1_3 y hy; clear * - this; omega)
      (by simp) hC1s (Or.inl rfl)
  have ht2 : HasMultiTree C2.sum (w2 ::ₘ B2) C2 := by
    apply hasMultiTree_of_extra_gcd_not_mem (by dsimp [w2]; clear * - hw_ge hv4; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp only [C2, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hp_c0 hp4; omega)
      (fun x hx => by have := hB2_3 x hx; clear * - this; omega)
      (fun y hy => by have := hC2_3 y hy; clear * - this; omega) hC2s rfl
    intro hmem
    set g := ((w2 ::ₘ B2) + C2).gcd
    have h1 : g ∣ w - 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hb1; omega, rfl⟩))))))
    have hsub : g ∣ w - (w - 2) := Nat.dvd_sub h2 h1
    rw [show w - (w - 2) = 2 by clear * - hw_ge hv4; omega] at hsub
    have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) hsub
    rcases Multiset.mem_add.mp hmem with h | h
    · have := hB2_3 g h; clear * - hg2 this; omega
    · have := hC2_3 g h; clear * - hg2 this; omega
  have hd_eq : (2 * v - 2) + 2 + w1 + C2.sum = d := by
    have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
    clear * - h2 hC1s hv4; omega
  have hd1_ge : (0 : Multiset ℕ).card + C1.card ≤ w1 := by
    rw [Multiset.card_zero, zero_add]
    have h1 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) hC1_3
    clear * - h1 hC1s; omega
  have hd2_ge : B2.card + C2.card ≤ C2.sum := by
    have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) hB2_3
    have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) hC2_3
    clear * - h1 h2 hC2s; omega
  have hcard_sum : b0 + b1 + c0 + c1 = p + q := by
    have h1 := congrArg Multiset.card hB_eq; simp at h1
    have h2 := congrArg Multiset.card hC_eq; simp at h2
    clear * - h1 h2 hBC_pq; omega
  exact glue_c4_yy (by clear * - hv4; omega) le_rfl (by clear * - hv4; omega) (by clear * - hv4; omega)
    (by clear * - hv4; omega) hB_c4 hC_c4 hd_eq hpq_s
    (by simp [C1]; clear * - hp4; omega)
    (by simp [B2, C2]; clear * - hcard_sum hb0 hb1 hc1 hp_c0 hp4; omega)
    hd1_ge hd2_ge ht1 ht2

/-- Helper for `R2-B` jump (`v < w`): `glue_c4_yy` at `(w - v, w - v)` removing either
    `(w, w - 1; v, v - 1)` (`mode01 = true`) or `(w, w; v, v)` (`mode01 = false`). -/

private lemma r2_c4_yy_at {d p q s w v b0 b1 c0 c1 kb kc x y : ℕ} {B C : Multiset ℕ}
    (mode01 : Bool)
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hkbkc : kb + kc = p - 2) (hkc1 : 1 ≤ kc)
    (hdb0 : (if mode01 then 1 else 0) ≤ b0) (hdb1 : (if mode01 then 1 else 2) ≤ b1)
    (hdc0 : (if mode01 then 1 else 0) ≤ c0) (hdc1 : (if mode01 then 1 else 2) ≤ c1)
    (hx_le : x ≤ kb) (hy_le : y ≤ kc)
    (hbx0 : kb - x ≤ b0 - (if mode01 then 1 else 0))
    (hbx1 : x ≤ b1 - (if mode01 then 1 else 2))
    (hcy0 : kc - y ≤ c0 - (if mode01 then 1 else 0))
    (hcy1 : y ≤ c1 - (if mode01 then 1 else 2))
    (hc2_pos : 1 ≤ (c0 - (if mode01 then 1 else 0) - (kc - y)) + (c1 - (if mode01 then 1 else 2) - y))
    (hbal1 : (w - v) + ((kb - x) * (w - 1) + x * w) = (kc - y) * (v - 1) + y * v)
    (hok1 : (kb - x) + x = 0 ∨ w - v ≤ 2 ∨ (1 ≤ kb - x ∧ 1 ≤ x) ∨ (1 ≤ kc - y ∧ 1 ≤ y) ∨
      (kb - x = 0 ∧ y = 0 ∧ ¬ (v - 1 ∣ w ∧ v - 1 ∣ (w - v))) ∨
      (x = 0 ∧ kc - y = 0 ∧ ¬ (v ∣ (w - 1) ∧ v ∣ (w - v))) ∨
      (kb - x = 0 ∧ kc - y = 0 ∧ ¬ (v ∣ w ∧ v ∣ (w - v))) ∨
      (x = 0 ∧ y = 0 ∧ ¬ (v - 1 ∣ (w - 1) ∧ v - 1 ∣ (w - v))))
    (hok2 : (b0 - (if mode01 then 1 else 0) - (kb - x)) + (b1 - (if mode01 then 1 else 2) - x) = 0 ∨
      w - v ≤ 2 ∨
      (1 ≤ b0 - (if mode01 then 1 else 0) - (kb - x) ∧ 1 ≤ b1 - (if mode01 then 1 else 2) - x) ∨
      (1 ≤ c0 - (if mode01 then 1 else 0) - (kc - y) ∧ 1 ≤ c1 - (if mode01 then 1 else 2) - y) ∨
      (b0 - (if mode01 then 1 else 0) - (kb - x) = 0 ∧ c1 - (if mode01 then 1 else 2) - y = 0 ∧
        ¬ (v - 1 ∣ w ∧ v - 1 ∣ (w - v))) ∨
      (b1 - (if mode01 then 1 else 2) - x = 0 ∧ c0 - (if mode01 then 1 else 0) - (kc - y) = 0 ∧
        ¬ (v ∣ (w - 1) ∧ v ∣ (w - v))) ∨
      (b0 - (if mode01 then 1 else 0) - (kb - x) = 0 ∧ c0 - (if mode01 then 1 else 0) - (kc - y) = 0 ∧
        ¬ (v ∣ w ∧ v ∣ (w - v))) ∨
      (b1 - (if mode01 then 1 else 2) - x = 0 ∧ c1 - (if mode01 then 1 else 2) - y = 0 ∧
        ¬ (v - 1 ∣ (w - 1) ∧ v - 1 ∣ (w - v)))) :
    Realizable2 d p q s B C := by
  set d0 := if mode01 then 1 else 0
  set d1 := if mode01 then 1 else 2
  set y2 := if mode01 then v - 1 else v
  set B1 := Multiset.replicate (kb - x) (w - 1) + Multiset.replicate x w
  set B2 := Multiset.replicate (b0 - d0 - (kb - x)) (w - 1) + Multiset.replicate (b1 - d1 - x) w
  set C1 := Multiset.replicate (kc - y) (v - 1) + Multiset.replicate y v
  set C2 := Multiset.replicate (c0 - d0 - (kc - y)) (v - 1) + Multiset.replicate (c1 - d1 - y) v
  have hB_c4 : B = (v + (w - v)) ::ₘ (y2 + (w - v)) ::ₘ (B1 + B2) := by
    cases mode01 <;>
      simp only [d0, d1, y2, B1, B2, Bool.false_eq_true, ↓reduceIte] at hdb0 hdb1 hbx0 hbx1 ⊢
    · rw [show v + (w - v) = w by clear * - hv_lt; omega, hB_eq,
        replicate_split_card b1 2 w hdb1, replicate_split_card b0 (kb - x) (w - 1) (by simpa using hbx0),
        replicate_split_card (b1 - 2) x w hbx1, show Multiset.replicate 2 w = w ::ₘ {w} from rfl]
      simp only [Nat.sub_zero, ← Multiset.singleton_add]; abel
    · rw [show v + (w - v) = w by clear * - hv_lt; omega,
        show v - 1 + (w - v) = w - 1 by clear * - hv_lt hv4; omega, hB_eq,
        replicate_split_card b0 1 (w - 1) hdb0, replicate_split_card b1 1 w hdb1,
        replicate_split_card (b0 - 1) (kb - x) (w - 1) hbx0,
        replicate_split_card (b1 - 1) x w hbx1, Multiset.replicate_one, Multiset.replicate_one]
      simp only [← Multiset.singleton_add]; abel
  have hC_c4 : C = v ::ₘ y2 ::ₘ (C1 + C2) := by
    cases mode01 <;>
      simp only [d0, d1, y2, C1, C2, Bool.false_eq_true, ↓reduceIte] at hdc0 hdc1 hcy0 hcy1 ⊢
    · rw [hC_eq, replicate_split_card c1 2 v hdc1,
        replicate_split_card c0 (kc - y) (v - 1) (by simpa using hcy0),
        replicate_split_card (c1 - 2) y v hcy1, show Multiset.replicate 2 v = v ::ₘ {v} from rfl]
      simp only [Nat.sub_zero, ← Multiset.singleton_add]; abel
    · rw [hC_eq, replicate_split_card c0 1 (v - 1) hdc0, replicate_split_card c1 1 v hdc1,
        replicate_split_card (c0 - 1) (kc - y) (v - 1) hcy0,
        replicate_split_card (c1 - 1) y v hcy1, Multiset.replicate_one, Multiset.replicate_one]
      simp only [← Multiset.singleton_add]; abel
  have hC1s : (w - v) + B1.sum = C1.sum := by simpa [B1, C1] using hbal1
  have hC2s : (w - v) + B2.sum = C2.sum := by
    have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
    have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
    clear * - h1 h2 hC1s; omega
  have ht1 : HasMultiTree ((w - v) + B1.sum) ((w - v) ::ₘ B1) C1 :=
    r2_mt_helper hv4 (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
      (by clear * - hy_le hkc1; omega) hbal1 hok1
  have ht2 : HasMultiTree ((w - v) + B2.sum) ((w - v) ::ₘ B2) C2 :=
    r2_mt_helper hv4 (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
      hc2_pos (by simpa [B2, C2] using hC2s) hok2
  have hd_eq : v + y2 + ((w - v) + B1.sum) + ((w - v) + B2.sum) = d := by
    have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
    clear * - h2 hC1s hC2s; omega
  have hB3 : ∀ a ∈ B, 3 ≤ a := fun a ha => by
    rw [hB_eq] at ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
  have hC3 : ∀ a ∈ C, 3 ≤ a := fun a ha => by
    rw [hC_eq] at ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hd1_ge : B1.card + C1.card ≤ (w - v) + B1.sum := by
    have h1 := multiset_sum_ge_mul_card_comm (m := B1) (k := 3) (fun a ha =>
      hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ha)))))
    have h2 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun a ha =>
      hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ha)))))
    clear * - h1 h2 hC1s; omega
  have hd2_ge : B2.card + C2.card ≤ (w - v) + B2.sum := by
    have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun a ha =>
      hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr ha)))))
    have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun a ha =>
      hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr ha)))))
    clear * - h1 h2 hC2s; omega
  have hcard_sum : b0 + b1 + c0 + c1 = p + q := by
    have h1 := congrArg Multiset.card hB_eq; simp at h1
    have h2 := congrArg Multiset.card hC_eq; simp at h2
    clear * - h1 h2 hBC_pq; omega
  have hy2_2 : 2 ≤ y2 := by cases mode01 <;> dsimp [y2] <;> (clear * - hv4; omega)
  exact glue_c4_yy (by clear * - hv4; omega) hy2_2 (by clear * - hv4; omega) hy2_2 rfl
    hB_c4 hC_c4 hd_eq hpq_s
    (by simp [B1, C1]; clear * - hx_le hy_le hkbkc hp4; omega)
    (by simp [B2, C2]
        have hd01 : d0 + d1 = 2 := by cases mode01 <;> rfl
        clear * - hcard_sum hd01 hdb0 hdb1 hdc0 hdc1 hbx0 hbx1 hcy0 hcy1 hx_le hy_le hkbkc hp4; omega)
    hd1_ge hd2_ge ht1 ht2

private lemma r2_b_c4_jump_eq {d p q s v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = Multiset.replicate b0 (v - 1) + Multiset.replicate b1 v)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hnot_c14 : (2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0))
    (hk_lt : k < min (p - 1) ((b0 - p2b0 + (b1 - 1 - p2b1)) - (if p2b0 + p2b1 = 0 then 1 else 0)))
    (hr_le : p - 1 - k ≤ min (p - 1) ((c0 - p2c0 + (c1 - 1 - p2c1)) - (if p2c0 + p2c1 = 0 then 1 else 0)))
    (hr2 : 2 ≤ p - 1 - k)
    (hbal0 : ((p - 1 - k - 1) * (v - 1) + (p - 1 - k - min (p - 1 - k) (c0 - p2c0))) =
      k * (v - 1) + min k (b1 - 1 - p2b1)) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set kb := k
  set kc := r - 1
  set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0
  set lc1 := c1 - 1 - p2c1
  set x0 := min k lb1
  set y0 := r - min r lc0
  set rb0 := b0 - 1; set rb1 := b1 - 1; set rc0 := c0 - 1; set rc1 := c1 - 1
  have hlc0 : 1 ≤ lc0 := by dsimp only [lc0]; rcases hnot_c14 with h | h <;> (clear * - h hc0; omega)
  have hkc1 : 1 ≤ kc := by clear * - hr2; omega
  have hkbkc : kb + kc = p - 2 := by dsimp only [kb, kc, r]; clear * - hk_lt hr2 hp4; omega
  have hx0_le : x0 ≤ kb := Nat.min_le_left _ _
  have hy0_le : y0 ≤ kc := by dsimp only [y0, kc]; clear * - hlc0 hr2; omega
  have hkb1 : 1 ≤ kb := by
    by_contra h0; have hk0 : kb = 0 := by clear * - h0; omega
    have h23 : 2 * 3 ≤ kc * (v - 1) := Nat.mul_le_mul (by clear * - hkbkc hk0 hp4; omega) (by clear * - hv4; omega)
    have h0' : kc * (v - 1) + y0 = kb * (v - 1) + x0 := hbal0
    have hx00 : x0 = 0 := by clear * - hx0_le hk0; omega
    rw [hk0, hx00] at h0'; clear * - h23 h0'; omega
  have hkb_rb : kb ≤ rb0 + rb1 - 1 := by
    dsimp only [kb, rb0, rb1]
    rcases hnot_c14 with h | h
    · have hp0 : p2b0 + p2b1 = 0 := by clear * - h; omega
      rw [hp0] at hk_lt; simp only [↓reduceIte] at hk_lt; clear * - h hk_lt hb0 hb1; omega
    · have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
      rw [if_neg hp0] at hk_lt; clear * - h hk_lt hb0 hb1; omega
  have hy0_lc1 : y0 ≤ lc1 := by
    dsimp only [y0, lc0, lc1, r]
    rcases hnot_c14 with h | h
    · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_neg hp0] at hr_le; clear * - h hr_le hc0 hc1; omega
    · have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
      rw [hp0] at hr_le; simp only [↓reduceIte] at hr_le; clear * - h hr_le hc0 hc1; omega
  have hxy_ex : (∃ x y, x ≤ kb ∧ kb - x ≤ rb0 ∧ x ≤ rb1 ∧ y ≤ kc ∧ kc - y ≤ rc0 ∧ y ≤ rc1 ∧
      1 + (kb * (v - 1) + x) = kc * (v - 1) + y) ∨
      (b1 = 2 ∧ c0 = 1 ∧ kb ≤ rb0 ∧ 1 ≤ kb ∧ kc ≤ rc1 - 1 ∧
        1 + kc * v = (kb - 1) * (v - 1) + v) := by
    have h0 : kb * (v - 1) + x0 = kc * (v - 1) + y0 := hbal0.symm
    by_cases hdec : kb - min kb rb0 < x0
    · left
      refine ⟨x0 - 1, y0, by clear * - hx0_le; omega, by clear * - hdec; omega, ?_, hy0_le, ?_, ?_,
        by clear * - h0 hdec; omega⟩
      · dsimp only [x0, rb1, lb1]; rcases hnot_c14 with h | h <;> (clear * - h hb1; omega)
      · dsimp only [y0, rc0, lc0, kc]; rcases hnot_c14 with h | h <;> (clear * - h hr2 hc0; omega)
      · dsimp only [rc1]; rcases hnot_c14 with h | h <;> (clear * - h hy0_lc1 hc1; omega)
    · rcases hnot_c14 with h | h
      · left
        have hp0 : p2b0 + p2b1 = 0 := by clear * - h; omega
        rw [hp0] at hk_lt; simp only [↓reduceIte] at hk_lt
        have hb01 : b0 = 1 := by dsimp only [kb, x0, rb0, lb1] at hdec ⊢; clear * - h hdec hkb1 hk_lt hb0 hb1; omega
        have hc0_ge5 : 5 ≤ c0 := by
          have hBs : b0 * (v - 1) + b1 * v = d := by
            have := congrArg Multiset.sum hB_eq; rw [hB_sum] at this; simpa using this.symm
          have hCs : c0 * (v - 1) + c1 * v = d := by
            have := congrArg Multiset.sum hC_eq; rw [hC_sum] at this; simpa using this.symm
          have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
          have h1 : (b0 + b1) * v = d + b0 := by nlinarith only [hBs, hv1]
          have h2 : (c0 + c1) * v = d + c0 := by nlinarith only [hCs, hv1]
          have hle : b0 + b1 ≤ c0 + c1 := by nlinarith only [h1, h2, hb01, h, hv4]
          have ha : (b0 + b1) + ((c0 + c1) - (b0 + b1)) = c0 + c1 := by clear * - hle; omega
          have h3 : ((c0 + c1) - (b0 + b1)) * v + b0 = c0 := by nlinarith only [h1, h2, ha]
          have hpos : 1 ≤ (c0 + c1) - (b0 + b1) := by
            by_contra h0'; have hz : (c0 + c1) - (b0 + b1) = 0 := by clear * - h0'; omega
            rw [hz, zero_mul] at h3; clear * - h3 hb01 h; omega
          have hmul : 1 * v ≤ ((c0 + c1) - (b0 + b1)) * v := Nat.mul_le_mul_right v hpos
          clear * - h3 hmul hb01 hv4; omega
        refine ⟨x0, y0 + 1, hx0_le, by dsimp only [kb, x0, rb0, lb1]; clear * - hb01 h hkb_rb; omega,
          by dsimp only [x0, rb1, lb1]; clear * - h hb1; omega,
          by dsimp only [y0, kc, lc0]; clear * - h hc0_ge5 hr2; omega,
          by dsimp only [y0, kc, lc0, rc0]; clear * - h hc0_ge5 hr2; omega,
          by dsimp only [rc1, lc1] at hy0_lc1 ⊢; clear * - h hy0_lc1 hc1; omega,
          by clear * - h0; omega⟩
      · right
        have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hk_lt
        have hb1_2 : b1 = 2 := by
          dsimp only [kb, x0, rb0, lb1] at hdec ⊢; clear * - h hdec hkb1 hk_lt hb0 hb1; omega
        have hx00 : x0 = 0 := by dsimp only [x0, lb1]; clear * - h hb1_2; omega
        have hy0kc : y0 = kc := by dsimp only [y0, kc, lc0]; clear * - h hr2; omega
        have hkb_le : kb ≤ rb0 := by dsimp only [kb, rb0]; clear * - h hk_lt hb0 hb1_2; omega
        have hkc_le : kc ≤ rc1 - 1 := by
          have hp0c : p2c0 + p2c1 = 0 := by clear * - h; omega
          rw [hp0c] at hr_le; simp only [↓reduceIte] at hr_le
          dsimp only [kc, rc1, r] at hr_le ⊢; clear * - h hr_le hr2 hc1; omega
        have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
        have hkc_v : kc * (v - 1) + kc = kc * v := by nlinarith only [hv1]
        have hkb_v : (kb - 1) * (v - 1) + v = kb * (v - 1) + 1 := by
          have ha : (kb - 1) + 1 = kb := by clear * - hkb1; omega
          nlinarith only [ha, hv1]
        rw [hx00, hy0kc] at h0
        exact ⟨hb1_2, h.1, hkb_le, hkb1, hkc_le, by clear * - h0 hkc_v hkb_v; omega⟩
  have hB3 : ∀ a ∈ B, 3 ≤ a := fun a ha => by
    rw [hB_eq] at ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hC3 : ∀ a ∈ C, 3 ≤ a := fun a ha => by
    rw [hC_eq] at ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hcard_sum : b0 + b1 + c0 + c1 = p + q := by
    have h1 := congrArg Multiset.card hB_eq; simp at h1
    have h2 := congrArg Multiset.card hC_eq; simp at h2
    clear * - h1 h2 hBC_pq; omega
  rcases hxy_ex with ⟨x, y, hx1, hx2, hx3, hy1, hy2, hy3, hxy_raw⟩ | ⟨hb1_2, hc0_1, hkb_le, hkb1', hkc_le, hsw_bal⟩
  · have hxy_bal : 1 + ((kb - x) * (v - 1) + x * v) = (kc - y) * (v - 1) + y * v := by
      have h1 : (kb - x) * (v - 1) + x * v = kb * (v - 1) + x := by
        have : (kb - x) + x = kb := by clear * - hx1; omega
        have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
        nlinarith only [this, hv1]
      have h2 : (kc - y) * (v - 1) + y * v = kc * (v - 1) + y := by
        have : (kc - y) + y = kc := by clear * - hy1; omega
        have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
        nlinarith only [this, hv1]
      clear * - hxy_raw h1 h2; omega
    set B1 := Multiset.replicate (kb - x) (v - 1) + Multiset.replicate x v
    set B2 := Multiset.replicate (rb0 - (kb - x)) (v - 1) + Multiset.replicate (rb1 - x) v
    set C1 := Multiset.replicate (kc - y) (v - 1) + Multiset.replicate y v
    set C2 := Multiset.replicate (rc0 - (kc - y)) (v - 1) + Multiset.replicate (rc1 - y) v
    have hB_c4 : B = ((v - 1) + 1) ::ₘ (v - 1) ::ₘ (B1 + B2) := by
      rw [show v - 1 + 1 = v by clear * - hv4; omega, hB_eq,
        replicate_split_card b0 1 (v - 1) hb0, replicate_split_card b1 1 v (by clear * - hb1; omega),
        replicate_split_card rb0 (kb - x) (v - 1) hx2,
        replicate_split_card rb1 x v hx3]
      simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hC_c4 : C = (v - 1) ::ₘ ((v - 1) + 1) ::ₘ (C1 + C2) := by
      rw [show v - 1 + 1 = v by clear * - hv4; omega, hC_eq,
        replicate_split_card c0 1 (v - 1) hc0, replicate_split_card c1 1 v (by clear * - hc1; omega),
        replicate_split_card rc0 (kc - y) (v - 1) hy2,
        replicate_split_card rc1 y v hy3]
      simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hB1s : 1 + B1.sum = C1.sum := by simpa [B1, C1] using hxy_bal
    have hC2s : 1 + C2.sum = B2.sum := by
      have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h1 h2 hB1s; omega
    have ht1 : HasMultiTree C1.sum (1 ::ₘ B1) C1 :=
      hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have := congrArg Multiset.card h0; simp only [C1, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this; clear * - this hy1 hkc1; omega)
        (fun a ha => by
          rcases Multiset.mem_add.mp ha with h | h
          · have := hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))); clear * - this; omega
          · have := hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))); clear * - this; omega)
        hB1s rfl
    have ht2 : HasMultiTree B2.sum B2 (1 ::ₘ C2) :=
      multiTree_symm (hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have := congrArg Multiset.card h0
            simp only [B2, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
            have hrb_pos : 1 ≤ rb0 + rb1 := by dsimp only [rb0, rb1]; clear * - hb0 hb1; omega
            clear * - this hkb_rb hrb_pos hx1 hx2 hx3; omega)
        (fun a ha => by
          rcases Multiset.mem_add.mp ha with h | h
          · have := hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))); clear * - this; omega
          · have := hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))); clear * - this; omega)
        hC2s rfl)
    have hd_eq : (v - 1) + (v - 1) + C1.sum + B2.sum = d := by
      have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
      clear * - h1 hB1s hv4; omega
    have hd1_ge : B1.card + C1.card ≤ C1.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B1) (k := 3) (fun a ha =>
        hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ha)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun a ha =>
        hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ha)))))
      clear * - h1 h2 hB1s; omega
    have hd2_ge : B2.card + C2.card ≤ B2.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun a ha =>
        hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr ha)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun a ha =>
        hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr ha)))))
      clear * - h1 h2 hC2s; omega
    exact glue_c4_yz (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hv4; omega) rfl hB_c4 hC_c4 hd_eq hpq_s
      (by simp [B1, C1]; clear * - hx1 hy1 hkbkc hp4; omega)
      (by simp [B2, C2, rb0, rb1, rc0, rc1]; clear * - hcard_sum hx1 hx2 hx3 hy1 hy2 hy3 hkbkc hb0 hb1 hc0 hc1 hp4; omega)
      hd1_ge hd2_ge ht1 ht2
  · -- Swapped C4 (YZ) on (C, B): 1 + C1.sum = B1.sum and 1 + B2.sum = C2.sum!
    set C1 := Multiset.replicate kc v
    set C2 := Multiset.replicate (rc1 - kc) v
    set B1 := Multiset.replicate (kb - 1) (v - 1) + Multiset.replicate 1 v
    set B2 := Multiset.replicate (rb0 - (kb - 1)) (v - 1)
    have hC_c4 : C = ((v - 1) + 1) ::ₘ (v - 1) ::ₘ (C1 + C2) := by
      rw [show v - 1 + 1 = v by clear * - hv4; omega, hC_eq, hc0_1, Multiset.replicate_one,
        replicate_split_card c1 1 v (by clear * - hc1; omega),
        replicate_split_card rc1 kc v (by clear * - hkc_le; omega)]
      simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hB_c4 : B = (v - 1) ::ₘ ((v - 1) + 1) ::ₘ (B1 + B2) := by
      rw [show v - 1 + 1 = v by clear * - hv4; omega, hB_eq, hb1_2,
        replicate_split_card b0 1 (v - 1) hb0,
        replicate_split_card 2 1 v (by decide),
        replicate_split_card rb0 (kb - 1) (v - 1) (by clear * - hkb_le hkb1'; omega)]
      simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hC1s : 1 + C1.sum = B1.sum := by simpa [B1, C1] using hsw_bal
    have hB2s : 1 + B2.sum = C2.sum := by
      have h1 := congrArg Multiset.sum hB_c4; rw [hB_sum] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h1 h2 hC1s; omega
    have ht1 : HasMultiTree B1.sum (1 ::ₘ C1) B1 :=
      hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have := congrArg Multiset.card h0; simp [B1] at this)
        (fun a ha => by
          rcases Multiset.mem_add.mp ha with h | h
          · have := hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))); clear * - this; omega
          · have := hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))); clear * - this; omega)
        hC1s rfl
    have ht2 : HasMultiTree C2.sum C2 (1 ::ₘ B2) :=
      multiTree_symm (hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have h0' := congrArg Multiset.card h0; simp only [C2, Multiset.card_replicate, Multiset.card_zero] at h0'
            have hrc1 : 1 ≤ rc1 := by dsimp only [rc1]; clear * - hc1; omega
            clear * - h0' hrc1 hkc_le; omega)
        (fun a ha => by
          rcases Multiset.mem_add.mp ha with h | h
          · have := hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))); clear * - this; omega
          · have := hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))); clear * - this; omega)
        hB2s rfl)
    have hd_eq : (v - 1) + (v - 1) + B1.sum + C2.sum = d := by
      have h2 := congrArg Multiset.sum hC_c4; rw [hC_sum] at h2; simp at h2
      clear * - h2 hC1s hv4; omega
    have hd1_ge : C1.card + B1.card ≤ B1.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := C1) (k := 3) (fun a ha =>
        hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ha)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := B1) (k := 3) (fun a ha =>
        hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl ha)))))
      clear * - h1 h2 hC1s; omega
    have hd2_ge : C2.card + B2.card ≤ C2.sum := by
      have h1 := multiset_sum_ge_mul_card_comm (m := C2) (k := 3) (fun a ha =>
        hC3 a (by rw [hC_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr ha)))))
      have h2 := multiset_sum_ge_mul_card_comm (m := B2) (k := 3) (fun a ha =>
        hB3 a (by rw [hB_c4]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr ha)))))
      clear * - h1 h2 hB2s; omega
    exact realizable2_swap_bc (glue_c4_yz (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hv4; omega) (by clear * - hv4; omega) rfl hC_c4 hB_c4 hd_eq hpq_s
      (by simp [B1, C1]; clear * - hkb1' hkbkc hp4; omega)
      (by simp [B2, C2, rb0, rc1]; clear * - hcard_sum hb1_2 hc0_1 hkb_le hkb1' hkc_le hkbkc hb0 hc1 hp4; omega)
      hd1_ge hd2_ge ht1 ht2)

private lemma r2_b_c4_jump_lt {d p q s w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w)
    (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hnot_a : ¬ (b0 = 1 ∧ c0 = 1 ∧ v ∣ w))
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1))
    (hk_lt : k < min (p - 1) ((b0 - p2b0 + (b1 - 1 - p2b1)) - (if p2b0 + p2b1 = 0 then 1 else 0)))
    (hr_le : p - 1 - k ≤ min (p - 1) ((c0 - p2c0 + (c1 - 1 - p2c1)) - (if p2c0 + p2c1 = 0 then 1 else 0)))
    (hr2 : 2 ≤ p - 1 - k)
    (hbal0 : (((p - 1 - k - 1) * (v - 1) + (p - 1 - k - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
      ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) = (w : ℤ) - (v : ℤ)) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set kb := k
  set kc := r - 1
  set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0
  set lc1 := c1 - 1 - p2c1
  set x0 := min k lb1
  set y0 := r - min r lc0
  have hlc0 : 1 ≤ lc0 := by dsimp only [lc0]; rcases hcase with h | h | h | h <;> (clear * - h hc0; omega)
  have hkc1 : 1 ≤ kc := by clear * - hr2; omega
  have hkbkc : kb + kc = p - 2 := by dsimp only [kb, kc, r]; clear * - hk_lt hr2 hp4; omega
  have hx0_le : x0 ≤ kb := Nat.min_le_left _ _
  have hy0_le : y0 ≤ kc := by dsimp only [y0, kc]; clear * - hlc0 hr2; omega
  have hy0_lc1 : y0 ≤ lc1 := by
    dsimp only [y0, lc0, lc1, r]
    rcases hcase with h | h | h | h
    · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_neg hp0] at hr_le; clear * - h hr_le hc0 hc1; omega
    · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_neg hp0] at hr_le; clear * - h hr_le hc0 hc1; omega
    · have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
      rw [hp0] at hr_le; simp only [↓reduceIte] at hr_le; clear * - h hr_le hc0 hc1; omega
    · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_neg hp0] at hr_le; clear * - h hr_le hc0 hc1; omega
  have hbal0' : ((kc * (v - 1) + y0 : ℕ) : ℤ) - ((kb * (w - 1) + x0 : ℕ) : ℤ) = (w : ℤ) - (v : ℤ) := hbal0
  have hbal_xy : ∀ x y, x ≤ kb → y ≤ kc →
      ((kc * (v - 1) + y : ℕ) : ℤ) - ((kb * (w - 1) + x : ℕ) : ℤ) = (w : ℤ) - (v : ℤ) →
      (w - v) + ((kb - x) * (w - 1) + x * w) = (kc - y) * (v - 1) + y * v := by
    intro x y hx hy heq
    have h1 : (kb - x) * (w - 1) + x * w = kb * (w - 1) + x := by
      have ha : (kb - x) + x = kb := by clear * - hx; omega
      have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
      nlinarith only [ha, hw1]
    have h2 : (kc - y) * (v - 1) + y * v = kc * (v - 1) + y := by
      have ha : (kc - y) + y = kc := by clear * - hy; omega
      have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
      nlinarith only [ha, hv1]
    have h3 : (kc * (v - 1) + y : ℕ) + v = (kb * (w - 1) + x : ℕ) + w := by
      clear * - heq; omega
    clear * - h1 h2 h3 hv_lt; omega
  have hnd_w_v1 : ¬ (v - 1 ∣ w ∧ v - 1 ∣ (w - v)) := fun ⟨h1, h2⟩ => by
    have h3 : v - 1 ∣ w - (w - v) := Nat.dvd_sub h1 h2
    rw [show w - (w - v) = v by clear * - hv_lt; omega] at h3
    have h4 : v - 1 ∣ v - (v - 1) := Nat.dvd_sub h3 (dvd_refl _)
    rw [show v - (v - 1) = 1 by clear * - hv4; omega] at h4
    have := Nat.le_of_dvd Nat.one_pos h4; clear * - this hv4; omega
  have hnd_w1_v : ¬ (v ∣ (w - 1) ∧ v ∣ (w - v)) := fun ⟨h1, h2⟩ => by
    have h3 : v ∣ (w - 1) - (w - v) := Nat.dvd_sub h1 h2
    rw [show (w - 1) - (w - v) = v - 1 by clear * - hv_lt hv4; omega] at h3
    have := dvd_le_of_pos (by clear * - hv4; omega) h3; clear * - this hv4; omega
  have hnot_11 : ¬ (kb = 1 ∧ kc = 1) := by
    rintro ⟨hkb1, hkc1'⟩
    have hx_le1 : x0 ≤ 1 := by clear * - hx0_le hkb1; omega
    have hy_le1 : y0 ≤ 1 := by clear * - hy0_le hkc1'; omega
    have h3 : (kc * (v - 1) + y0 : ℕ) + v = (kb * (w - 1) + x0 : ℕ) + w := by
      clear * - hbal0; omega
    rw [hkb1, hkc1', one_mul, one_mul] at h3; clear * - h3 hx_le1 hy_le1 hv_lt hv4; omega
  rcases hcase with h1 | h2 | h3 | h4
  · have hwv1 : w - v ≤ 2 := by clear * - h1; omega
    have hkx : kb - x0 ≤ b0 - 1 := by
      have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h1; omega
      rw [if_neg hp0] at hk_lt; dsimp only [kb, x0, lb1]; clear * - h1 hk_lt hb0 hb1; omega
    exact r2_c4_yy_at true hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hB_eq hC_eq hkbkc hkc1
      (by simpa using hb0) (by simp; clear * - hb1; omega) (by simpa using hc0) (by simp; clear * - hc1; omega)
      hx0_le hy0_le (by simpa using hkx)
      (by simp; dsimp only [x0, lb1]; clear * - h1 hb1; omega)
      (by simp; dsimp only [kc, y0, lc0]; clear * - h1 hlc0 hr2 hc0; omega)
      (by simp; clear * - h1 hy0_lc1 hc1; omega)
      (by simp; dsimp only [kc, y0, lc0, r] at hr_le ⊢
          have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h1; omega
          rw [if_neg hp0] at hr_le; clear * - h1 hr_le hr2 hc0 hc1; omega)
      (hbal_xy x0 y0 hx0_le hy0_le hbal0) (Or.inr (Or.inl hwv1)) (Or.inr (Or.inl hwv1))
  · by_cases hbad : 1 ≤ kb ∧ x0 = kb ∧ y0 = kc ∧ v ∣ w
    · have hbal_sh : (w - v) + ((kb - (x0 - 1)) * (w - 1) + (x0 - 1) * w) =
          (kc - (y0 - 1)) * (v - 1) + (y0 - 1) * v :=
        hbal_xy (x0 - 1) (y0 - 1) (by clear * - hbad; omega) (by clear * - hbad hkc1; omega)
          (by clear * - hbal0' hbad hkc1; omega)
      exact r2_c4_yy_at false hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hB_eq hC_eq hkbkc hkc1
        (by simp) (by simpa using hb1) (by simp) (by simpa using hc1)
        (by clear * - hbad; omega) (by clear * - hbad hkc1; omega)
        (by simp; clear * - hbad hb0; omega)
        (by simp; dsimp only [x0, lb1] at hbad ⊢; clear * - h2 hbad hb1; omega)
        (by simp; clear * - hbad hkc1 hc0; omega)
        (by simp; clear * - h2 hy0_lc1 hbad hkc1 hc1; omega)
        (by simp; clear * - h2 hbad hkc1 hc0 hc1 hy0_lc1; omega) hbal_sh
        (by by_cases hkb2 : 2 ≤ kb
            · exact Or.inr (Or.inr (Or.inl ⟨by clear * - hbad; omega, by clear * - hbad hkb2; omega⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - hbad hkc1; omega,
                by clear * - hbad hkc1 hkb2 hnot_11; omega⟩))))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp; clear * - h2 hbad hkc1; omega,
          by simp; clear * - h2 hy0_lc1 hbad hkc1; omega⟩))))
    · have hlb1_1 : 1 ≤ lb1 := by dsimp only [lb1]; clear * - h2 hb1; omega
      have hrc1_y : 1 ≤ c1 - 1 - y0 := by clear * - h2 hy0_lc1 hc1; omega
      have hrc0_y : 1 ≤ c0 - 1 - (kc - y0) := by dsimp only [kc, y0, lc0]; clear * - h2 hlc0 hr2 hc0; omega
      have hkx : kb - x0 ≤ b0 - 1 := by
        have hp0 : p2b0 + p2b1 = 0 := by clear * - h2; omega
        rw [hp0] at hk_lt; simp only [↓reduceIte] at hk_lt
        dsimp only [kb, x0, lb1]; clear * - h2 hk_lt hb0 hb1; omega
      exact r2_c4_yy_at true hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hB_eq hC_eq hkbkc hkc1
        (by simpa using hb0) (by simp; clear * - hb1; omega) (by simpa using hc0) (by simp; clear * - hc1; omega)
        hx0_le hy0_le (by simpa using hkx)
        (by simp; dsimp only [x0, lb1]; clear * - h2 hb1; omega)
        (by simp; clear * - hrc0_y; omega) (by simp; clear * - hrc1_y; omega)
        (by simp; clear * - hrc1_y; omega) (hbal_xy x0 y0 hx0_le hy0_le hbal0)
        (by by_cases hkb0 : kb = 0
            · exact Or.inl (by clear * - hkb0 hx0_le; omega)
            · have hx0_1 : 1 ≤ x0 := by clear * - hkb0 hlb1_1; omega
              by_cases hbx : 1 ≤ kb - x0
              · exact Or.inr (Or.inr (Or.inl ⟨hbx, hx0_1⟩))
              · have hx_eq : x0 = kb := by clear * - hbx hx0_le; omega
                by_cases hcy : 1 ≤ kc - y0 ∧ 1 ≤ y0
                · exact Or.inr (Or.inr (Or.inr (Or.inl hcy)))
                · by_cases hy0_0 : y0 = 0
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - hx_eq; omega, hy0_0, hnd_w_v1⟩))))
                  · have hy_eq : y0 = kc := by clear * - hcy hy0_0 hy0_le; omega
                    have hnd_vw : ¬ (v ∣ w) := fun hd => hbad ⟨by clear * - hkb0; omega, hx_eq, hy_eq, hd⟩
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨by clear * - hx_eq; omega, by clear * - hy_eq; omega, fun h => hnd_vw h.1⟩)))))))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hrc0_y, by simpa using hrc1_y⟩))))
  · have hy0_eq : y0 = kc := by dsimp only [y0, lc0, kc]; clear * - h3 hr2; omega
    have hkc_c1 : kc ≤ c1 - 2 := by
      have hp0 : p2c0 + p2c1 = 0 := by clear * - h3; omega
      rw [hp0] at hr_le; simp only [↓reduceIte] at hr_le
      dsimp only [kc, r]; clear * - h3 hr_le hr2 hc1; omega
    by_cases hbad : 1 ≤ kb ∧ x0 = kb ∧ v ∣ w
    · have hbal_sh : (w - v) + ((kb - (x0 - 1)) * (w - 1) + (x0 - 1) * w) =
          (kc - (y0 - 1)) * (v - 1) + (y0 - 1) * v :=
        hbal_xy (x0 - 1) (y0 - 1) (by clear * - hbad; omega) (by clear * - hy0_eq hkc1; omega)
          (by clear * - hbal0' hbad hy0_eq hkc1; omega)
      exact r2_c4_yy_at false hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hB_eq hC_eq hkbkc hkc1
        (by simp) (by simpa using hb1) (by simp) (by simpa using hc1)
        (by clear * - hbad; omega) (by clear * - hy0_eq hkc1; omega)
        (by simp; clear * - hbad hb0; omega)
        (by simp; dsimp only [x0, lb1] at hbad ⊢; clear * - h3 hbad hb1; omega)
        (by simp; clear * - hy0_eq hkc1 hc0; omega)
        (by simp; clear * - hkc_c1 hy0_eq; omega)
        (by simp; clear * - hkc_c1 hy0_eq h3 hc0; omega) hbal_sh
        (by by_cases hkb2 : 2 ≤ kb
            · exact Or.inr (Or.inr (Or.inl ⟨by clear * - hbad; omega, by clear * - hbad hkb2; omega⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - hy0_eq hkc1; omega,
                by clear * - hy0_eq hkc1 hkb2 hbad hnot_11; omega⟩))))
        (Or.inr (Or.inr (Or.inl ⟨by simp; clear * - h3 hbad; omega,
          by simp; dsimp only [x0, lb1] at hbad ⊢; clear * - h3 hbad hb1; omega⟩)))
    · have hrb0_x : 1 ≤ b0 - 1 - (kb - x0) := by
        have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h3; omega
        rw [if_neg hp0] at hk_lt; dsimp only [kb, x0, lb1]; clear * - h3 hk_lt hb0 hb1; omega
      have hrb1_x : 1 ≤ b1 - 1 - x0 := by dsimp only [x0, lb1]; clear * - h3 hb1; omega
      exact r2_c4_yy_at true hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hB_eq hC_eq hkbkc hkc1
        (by simpa using hb0) (by simp; clear * - hb1; omega) (by simpa using hc0) (by simp; clear * - hc1; omega)
        hx0_le hy0_le (by simp; clear * - hrb0_x; omega) (by simp; clear * - hrb1_x; omega)
        (by simp; clear * - hy0_eq; omega) (by simp; clear * - hkc_c1 hy0_eq; omega)
        (by simp; clear * - hkc_c1 hy0_eq hc1; omega) (hbal_xy x0 y0 hx0_le hy0_le hbal0)
        (by by_cases hkb0 : kb = 0
            · exact Or.inl (by clear * - hkb0 hx0_le; omega)
            · by_cases hbx : 1 ≤ kb - x0 ∧ 1 ≤ x0
              · exact Or.inr (Or.inr (Or.inl hbx))
              · by_cases hx0_0 : x0 = 0
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hx0_0, by clear * - hy0_eq; omega, hnd_w1_v⟩)))))
                · have hx_eq : x0 = kb := by clear * - hbx hx0_0 hx0_le; omega
                  have hnd_vw : ¬ (v ∣ w) := fun hd => hbad ⟨by clear * - hkb0; omega, hx_eq, hd⟩
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨by clear * - hx_eq; omega, by clear * - hy0_eq; omega, fun h => hnd_vw h.1⟩)))))))
        (Or.inr (Or.inr (Or.inl ⟨by simpa using hrb0_x, by simpa using hrb1_x⟩)))
  · have hnd_vw : ¬ (v ∣ w) := fun hd => hnot_a ⟨h4.2.1, h4.1, hd⟩
    have hcert : ∀ a0 a1 c0' c1', a0 ≤ 1 → c0' ≤ 1 →
        (w - v) + (a0 * (w - 1) + a1 * w) = c0' * (v - 1) + c1' * v →
        a0 + a1 = 0 ∨ w - v ≤ 2 ∨ (1 ≤ a0 ∧ 1 ≤ a1) ∨ (1 ≤ c0' ∧ 1 ≤ c1') ∨
        (a0 = 0 ∧ c1' = 0 ∧ ¬ (v - 1 ∣ w ∧ v - 1 ∣ (w - v))) ∨
        (a1 = 0 ∧ c0' = 0 ∧ ¬ (v ∣ (w - 1) ∧ v ∣ (w - v))) ∨
        (a0 = 0 ∧ c0' = 0 ∧ ¬ (v ∣ w ∧ v ∣ (w - v))) ∨
        (a1 = 0 ∧ c1' = 0 ∧ ¬ (v - 1 ∣ (w - 1) ∧ v - 1 ∣ (w - v))) := by
      intro a0 a1 c0' c1' ha0 hc0' hsum
      by_cases h0 : a0 + a1 = 0; · exact Or.inl h0
      by_cases hmB : 1 ≤ a0 ∧ 1 ≤ a1; · exact Or.inr (Or.inr (Or.inl hmB))
      by_cases hmC : 1 ≤ c0' ∧ 1 ≤ c1'; · exact Or.inr (Or.inr (Or.inr (Or.inl hmC)))
      by_cases ha0_0 : a0 = 0
      · by_cases hc0_0 : c0' = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0_0, hc0_0, fun h => hnd_vw h.1⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0_0, by clear * - hmC hc0_0; omega, hnd_w_v1⟩))))
      · have ha1_0 : a1 = 0 := by clear * - hmB ha0_0; omega
        by_cases hc0_0 : c0' = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1_0, hc0_0, hnd_w1_v⟩)))))
        · exfalso
          have ha0_1 : a0 = 1 := by clear * - ha0 ha0_0; omega
          have hc0_1 : c0' = 1 := by clear * - hc0' hc0_0; omega
          have hc1_0 : c1' = 0 := by clear * - hmC hc0_0; omega
          rw [ha0_1, ha1_0, hc0_1, hc1_0] at hsum; clear * - hsum hv_lt hv4; omega
    have hbal1 := hbal_xy x0 y0 hx0_le hy0_le hbal0
    have hBs : b0 * (w - 1) + b1 * w = d := by
      have := congrArg Multiset.sum hB_eq; rw [hB_sum] at this; simpa using this.symm
    have hCs : c0 * (v - 1) + c1 * v = d := by
      have := congrArg Multiset.sum hC_eq; rw [hC_sum] at this; simpa using this.symm
    have hkx : kb - x0 ≤ 1 := by
      have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h4; omega
      rw [if_neg hp0] at hk_lt; dsimp only [kb, x0, lb1]; clear * - h4 hk_lt hb0 hb1; omega
    have hcy : kc - y0 ≤ 1 := by dsimp only [kc, y0, lc0]; clear * - h4 hr2; omega
    have hbal2 : (w - v) + ((b0 - 0 - (kb - x0)) * (w - 1) + (b1 - 2 - x0) * w) =
        (c0 - 0 - (kc - y0)) * (v - 1) + (c1 - 2 - y0) * v := by
      rw [Nat.sub_zero, Nat.sub_zero]
      have hb_sp : (kb - x0) + (b0 - (kb - x0)) = b0 := by clear * - h4 hkx; omega
      have hb1_sp : x0 + (b1 - 2 - x0) + 2 = b1 := by dsimp only [x0, lb1]; clear * - h4 hb1; omega
      have hc_sp : (kc - y0) + (c0 - (kc - y0)) = c0 := by clear * - h4 hcy; omega
      have hc1_sp : y0 + (c1 - 2 - y0) + 2 = c1 := by clear * - h4 hy0_lc1 hc1; omega
      have hwv : (w - v) + v = w := by clear * - hv_lt; omega
      nlinarith only [hBs, hCs, hbal1, hb_sp, hb1_sp, hc_sp, hc1_sp, hwv]
    exact r2_c4_yy_at false hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hB_eq hC_eq hkbkc hkc1
      (by simp) (by simpa using hb1) (by simp) (by simpa using hc1) hx0_le hy0_le
      (by simp; clear * - h4 hkx; omega) (by simp; dsimp only [x0, lb1]; clear * - h4 hb1; omega)
      (by simp; clear * - h4 hcy; omega) (by simp; clear * - h4 hy0_lc1 hc1; omega)
      (by simp; have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h4; omega
          rw [if_neg hp0] at hr_le; dsimp only [kc, y0, lc0, r] at hr_le ⊢; clear * - h4 hr_le hr2 hc0 hc1; omega)
      hbal1 (hcert _ _ _ _ hkx hcy hbal1)
      (by simpa using hcert _ _ _ _ (by clear * - h4; omega) (by clear * - h4; omega) hbal2)

private lemma r2_b_c4_jump {d p q s w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w)
    (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hnot_a : ¬ (b0 = 1 ∧ c0 = 1 ∧ v ∣ w))
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1))
    (hk_lt : k < min (p - 1) ((b0 - p2b0 + (b1 - 1 - p2b1)) - (if p2b0 + p2b1 = 0 then 1 else 0)))
    (hr_le : p - 1 - k ≤ min (p - 1) ((c0 - p2c0 + (c1 - 1 - p2c1)) - (if p2c0 + p2c1 = 0 then 1 else 0)))
    (hLk : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
      ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) = (w : ℤ) - 1) :
    Realizable2 d p q s B C := by
  have hlc0 : 1 ≤ c0 - p2c0 := by rcases hcase with h | h | h | h <;> (clear * - h hc0; omega)
  have hr2 : 2 ≤ p - 1 - k := by
    by_contra hlt
    have hr1 : p - 1 - k = 1 := by clear * - hlt hk_lt hp4; omega
    have h0 : (p - 1 - k) - min (p - 1 - k) (c0 - p2c0) = 0 := by clear * - hr1 hlc0; omega
    rw [h0, hr1] at hLk
    by_cases hvw_eq : w = v
    · have hk2 : 2 ≤ k := by clear * - hr1 hp4; omega
      have : 2 * 3 ≤ k * (w - 1) := Nat.mul_le_mul hk2 (by clear * - hv4 hvw; omega)
      clear * - hLk this hvw_eq hv4; omega
    · clear * - hLk hvw hvw_eq hv4; omega
  have hbal0 : (((p - 1 - k - 1) * (v - 1) + (p - 1 - k - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
      ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) = (w : ℤ) - (v : ℤ) := by
    have h1 : (p - 1 - k - 1) * (v - 1) + (v - 1) = (p - 1 - k) * (v - 1) := by
      have : (p - 1 - k - 1) + 1 = p - 1 - k := by clear * - hr2; omega
      calc (p - 1 - k - 1) * (v - 1) + (v - 1) = ((p - 1 - k - 1) + 1) * (v - 1) := by ring
        _ = (p - 1 - k) * (v - 1) := by rw [this]
    clear * - hLk h1 hv4 hvw; omega
  by_cases hwv : w = v
  · subst w
    have hnot_c14 : (2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
        (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) := by
      rcases hcase with h | h | h | h
      · clear * - h; omega
      · exact Or.inl h.2
      · exact Or.inr h
      · exfalso; exact hnot_a ⟨h.2.1, h.1, dvd_refl _⟩
    exact r2_b_c4_jump_eq hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hb0 hb1 hc0 hc1 hB_eq hC_eq
      hnot_c14 hk_lt hr_le hr2 (by clear * - hbal0; omega)
  · exact r2_b_c4_jump_lt hp4 hpq_s hB_sum hC_sum hBC_pq hv4 (by clear * - hvw hwv; omega)
      hb0 hb1 hc0 hc1 hnot_a hB_eq hC_eq hcase hk_lt hr_le hr2 hbal0

/-- Helper for `R2-B`: turns an explicit `(x, y)` achieving `ValidDelta w v Δ` into either
    `Realizable2` or a constant-`B1`/constant-`C1` divisibility obstruction. -/

private lemma r2_b_vd_eval {d p q s w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k x y : ℕ} {Δ : ℤ}
    {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hp2_le : p2b0 ≤ b0 ∧ p2b1 ≤ b1 - 1 ∧ p2c0 ≤ c0 ∧ p2c1 ≤ c1 - 1)
    (hb1_ge2 : 2 ≤ b1) (hc1_ge2 : 2 ≤ c1)
    (hB2_c : 1 ≤ b0 + (b1 - 1) - k) (hC2_c : 1 ≤ c0 + (c1 - 1) - (p - 1 - k))
    (hk_p : k ≤ p - 1)
    (hp2_good : ∀ (a : ℕ) (S : Multiset ℕ), (∀ z ∈ S, v - 1 ≤ z) →
      (a ::ₘ ((Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
        Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v) + S)).gcd ∉
      (Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
        Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v) + S)
    (hx1 : k - min k (b0 - p2b0) ≤ x) (hx2 : x ≤ min k (b1 - 1 - p2b1))
    (hy1 : (p - 1 - k) - min (p - 1 - k) (c0 - p2c0) ≤ y)
    (hy2 : y ≤ min (p - 1 - k) (c1 - 1 - p2c1))
    (hD : (((p - 1 - k) * (v - 1) + y : ℕ) : ℤ) - ((k * (w - 1) + x : ℕ) : ℤ) = Δ)
    (hvd : ValidDelta w v Δ) :
    (1 ≤ k ∧ 1 ≤ p - 1 - k ∧
      ((x = 0 ∧ y = 0 ∧ v - 1 ∣ (w - 1) ∧ v - 1 ∣ Int.natAbs Δ) ∨
       (x = 0 ∧ y = p - 1 - k ∧ v ∣ (w - 1) ∧ v ∣ Int.natAbs Δ) ∨
       (x = k ∧ y = 0 ∧ v - 1 ∣ w ∧ v - 1 ∣ Int.natAbs Δ) ∨
       (x = k ∧ y = p - 1 - k ∧ v ∣ w ∧ v ∣ Int.natAbs Δ))) ∨
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set lb0 := b0 - p2b0; set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0; set lc1 := c1 - 1 - p2c1
  have hx_le_k : x ≤ k := le_trans hx2 (Nat.min_le_left _ _)
  have hy_le_r : y ≤ r := le_trans hy2 (Nat.min_le_left _ _)
  have hB3 : ∀ z ∈ B, 3 ≤ z := fun z hz => by
    rw [hB_eq] at hz; simp only [Multiset.mem_add, Multiset.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hvw; omega)
  have hC3 : ∀ z ∈ C, 3 ≤ z := fun z hz => by
    rw [hC_eq] at hz; simp only [Multiset.mem_add, Multiset.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hB2 : ∀ z ∈ B, 2 ≤ z := fun z hz => by have := hB3 z hz; clear * - this; omega
  have hC2 : ∀ z ∈ C, 2 ≤ z := fun z hz => by have := hC3 z hz; clear * - this; omega
  have hcard_sum : b0 + b1 + c0 + c1 = p + q := by
    have h1 := congrArg Multiset.card hB_eq; simp at h1
    have h2 := congrArg Multiset.card hC_eq; simp at h2
    clear * - h1 h2 hBC_pq; omega
  set B1 := Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w
  set B2 := Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 1 - x) w
  set C1 := Multiset.replicate (r - y) (v - 1) + Multiset.replicate y v
  set C2 := Multiset.replicate (c0 - (r - y)) (v - 1) + Multiset.replicate (c1 - 1 - y) v
  have hB_sp : B = w ::ₘ (B1 + B2) := by
    rw [hB_eq, replicate_split_card b1 1 w (by clear * - hb1_ge2; omega),
      replicate_split_card b0 (k - x) (w - 1) (by clear * - hx1 hp2_le; omega),
      replicate_split_card (b1 - 1) x w (by clear * - hx2 hp2_le; omega)]
    simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = v ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c1 1 v (by clear * - hc1_ge2; omega),
      replicate_split_card c0 (r - y) (v - 1) (by clear * - hy1 hp2_le; omega),
      replicate_split_card (c1 - 1) y v (by clear * - hy2 hp2_le; omega)]
    simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hB1s : B1.sum = k * (w - 1) + x := by
    simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (k - x) + x = k := by clear * - hx_le_k; omega
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    nlinarith only [ha, hw1]
  have hC1s : C1.sum = r * (v - 1) + y := by
    simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (r - y) + y = r := by clear * - hy_le_r; omega
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    nlinarith only [ha, hv1]
  have hgn2 : ∀ (a : ℕ), (a ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
    intro a
    set P2 := Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
      Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v
    set S := Multiset.replicate (lb0 - (k - x)) (w - 1) + Multiset.replicate (lb1 - x) w +
      Multiset.replicate (lc0 - (r - y)) (v - 1) + Multiset.replicate (lc1 - y) v
    have hBC2_eq : B2 + C2 = P2 + S := by
      dsimp only [B2, C2, P2, S]
      have h1 : b0 - (k - x) = p2b0 + (lb0 - (k - x)) := by dsimp only [lb0]; clear * - hx1 hp2_le; omega
      have h2 : b1 - 1 - x = p2b1 + (lb1 - x) := by dsimp only [lb1]; clear * - hx2 hp2_le; omega
      have h3 : c0 - (r - y) = p2c0 + (lc0 - (r - y)) := by dsimp only [lc0]; clear * - hy1 hp2_le; omega
      have h4 : c1 - 1 - y = p2c1 + (lc1 - y) := by dsimp only [lc1]; clear * - hy2 hp2_le; omega
      rw [h1, h2, h3, h4, Multiset.replicate_add, Multiset.replicate_add,
        Multiset.replicate_add, Multiset.replicate_add]; abel
    rw [hBC2_eq]
    exact hp2_good a S (fun z hz => by
      simp only [S, Multiset.mem_add, Multiset.mem_replicate] at hz
      rcases hz with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> (clear * - hv4 hvw; omega))
  have hB2_ne : B2 ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp [B2] at this; clear * - this hx_le_k hB2_c hx1 hx2 hp2_le; omega
  have hC2_ne : C2 ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp [C2] at this; clear * - this hy_le_r hC2_c hy1 hy2 hp2_le; omega
  have hB2_2 : ∀ z ∈ B2, 2 ≤ z := fun z hz => hB2 z (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz)))
  have hC2_2 : ∀ z ∈ C2, 2 ≤ z := fun z hz => hC2 z (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz)))
  have hcards : B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q := by
    refine ⟨by simp [B1, C1]; clear * - hx_le_k hy_le_r hk_p hp4; omega,
      by simp [B2, C2]; clear * - hcard_sum hx_le_k hy_le_r hk_p hp4 hx1 hx2 hy1 hy2 hp2_le hb1_ge2 hc1_ge2; omega⟩
  by_cases hk0 : k = 0
  · right
    have hx0 : x = 0 := by clear * - hk0 hx_le_k; omega
    have hB1_0 : B1 = 0 := by simp [B1, hk0, hx0]
    have hC1_s_le : C1.sum ≤ w - 2 := by
      rw [hC1s]; unfold ValidDelta at hvd; rw [← hD, hk0, hx0] at hvd; clear * - hvd; omega
    have hC1_ne_wv : C1.sum ≠ w - v := by
      rw [hC1s]; unfold ValidDelta at hvd; rw [← hD, hk0, hx0] at hvd; clear * - hvd hvw; omega
    set w1 := 1 + C1.sum; set w2 := w - w1; set v2 := v - 1
    have hw1_lt : w1 < w := by dsimp only [w1]; clear * - hC1_s_le hv4 hvw; omega
    have hbal2 : w2 + B2.sum = v2 + C2.sum := by
      have h1 := congrArg Multiset.sum hB_sp; rw [hB_sum, hB1_0] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_sp; rw [hC_sum] at h2; simp at h2
      dsimp only [w1, w2, v2]; clear * - h1 h2 hw1_lt hv4; omega
    have ht1 : HasMultiTreeEdgeAt w1 {w1} (1 ::ₘ C1) w1 1 :=
      singleton_star_edgeAt le_rfl (fun z hz => by
        have := hC3 z (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz))); clear * - this; omega) rfl
    have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2 :=
      hasMultiTreeEdgeAt_of_gcd_not_mem (by clear * - hw1_lt; omega) (by clear * - hv4; omega)
        (by dsimp only [w1, w2, v2]; clear * - hC1_ne_wv hw1_lt hv4 hvw; omega) hB2_ne hC2_ne
        (fun z hz => by have := hB2_2 z hz; clear * - this; omega)
        (fun z hz => by have := hC2_2 z hz; clear * - this; omega) rfl hbal2.symm (hgn2 _)
    exact solve_2edge_of_edgeAt (d1 := w1) (d2 := w2 + B2.sum)
      (by rw [show w1 + w2 = w by clear * - hw1_lt; omega, ← hB1_0]; exact hB_sp)
      (by rw [show 1 + v2 = v by clear * - hv4; omega]; exact hC_sp)
      (by have h1 := congrArg Multiset.sum hB_sp; rw [hB_sum, hB1_0] at h1; simp at h1; dsimp only [w1, w2]; clear * - h1 hw1_lt; omega)
      hpq_s (Or.inl (by rw [← hB1_0]; exact hcards))
      (face_le_d_of_ge2 (d1 := w1) (w1 := w1) (v1 := 1) (B1 := 0) (C1 := C1)
        (Nat.le_add_right 1 _) le_rfl (fun _ h => by simp at h)
        (fun z hz => hC2 z (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz))))
        (by rw [Multiset.sum_zero, add_zero]) rfl)
      (face_le_d_of_ge2 (by clear * - hw1_lt; omega) (by clear * - hv4; omega) hB2_2 hC2_2 rfl hbal2.symm)
      ht1 ht2
  by_cases hr0 : r = 0
  · right
    have hy0 : y = 0 := by clear * - hr0 hy_le_r; omega
    have hC1_0 : C1 = 0 := by simp [C1, hr0, hy0]
    have hB1_s_le : B1.sum ≤ v - 2 := by
      rw [hB1s]; unfold ValidDelta at hvd; rw [← hD, hr0, hy0] at hvd; clear * - hvd; omega
    set v1 := 1 + B1.sum; set w2' := w - 1; set v2 := v - v1
    have hv1_lt : v1 < v := by dsimp only [v1]; clear * - hB1_s_le hv4; omega
    have hbal2 : w2' + B2.sum = v2 + C2.sum := by
      have h1 := congrArg Multiset.sum hB_sp; rw [hB_sum] at h1; simp at h1
      have h2 := congrArg Multiset.sum hC_sp; rw [hC_sum, hC1_0] at h2; simp at h2
      dsimp only [v1, w2', v2]; clear * - h1 h2 hv1_lt hv4 hvw; omega
    have ht1 : HasMultiTreeEdgeAt v1 (1 ::ₘ B1) {v1} 1 v1 :=
      edgeAt_symm (singleton_star_edgeAt le_rfl (fun z hz => by
        have := hB3 z (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz))); clear * - this; omega) rfl)
    have hB1_ge1 : 1 ≤ B1.sum := by
      rw [hB1s]; dsimp only [w2']
      have h1 : 1 * 3 ≤ k * (w - 1) := Nat.mul_le_mul (by clear * - hk0; omega) (by clear * - hv4 hvw; omega)
      clear * - h1; omega
    have ht2 : HasMultiTreeEdgeAt (w2' + B2.sum) (w2' ::ₘ B2) (v2 ::ₘ C2) w2' v2 :=
      hasMultiTreeEdgeAt_of_gcd_not_mem (by clear * - hv4 hvw; omega) (by clear * - hv1_lt; omega)
        (by dsimp only [v1, w2', v2] at hv1_lt ⊢; clear * - hB1_ge1 hv1_lt hv4 hvw; omega) hB2_ne hC2_ne
        (fun z hz => by have := hB2_2 z hz; clear * - this; omega)
        (fun z hz => by have := hC2_2 z hz; clear * - this; omega) rfl hbal2.symm (hgn2 _)
    exact solve_2edge_of_edgeAt (d1 := v1) (d2 := w2' + B2.sum)
      (by rw [show 1 + w2' = w by clear * - hv4 hvw; omega]; exact hB_sp)
      (by rw [show v1 + v2 = v by clear * - hv1_lt; omega, ← hC1_0]; exact hC_sp)
      (by have h2 := congrArg Multiset.sum hC_sp; rw [hC_sum, hC1_0] at h2; simp at h2; clear * - h2 hbal2 hv1_lt; omega)
      hpq_s (Or.inl (by rw [← hC1_0]; exact hcards))
      (face_le_d_of_ge2 (d1 := v1) (w1 := 1) (v1 := v1) (B1 := B1) (C1 := 0) le_rfl (Nat.le_add_right 1 _)
        (fun z hz => hB2 z (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz))))
        (fun _ h => by simp at h) rfl (by rw [Multiset.sum_zero, add_zero]))
      (face_le_d_of_ge2 (by clear * - hv4 hvw; omega) (by clear * - hv1_lt; omega) hB2_2 hC2_2 rfl hbal2.symm)
      ht1 ht2
  by_cases hgn : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1
  · right
    exact solve_2edge_of_validDelta hv4 hvw hB_sp hC_sp hB_sum hC_sum hpq_s (Or.inl hcards)
      (by intro h0; have := congrArg Multiset.card h0; simp [B1] at this; clear * - this hx_le_k hk0; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hy_le_r hr0; omega)
      hB2_ne hC2_ne hB2 hC2 (by rw [hB1s, hC1s, hD]; exact hvd) hgn (hgn2 _)
  push Not at hgn
  left; refine ⟨by clear * - hk0; omega, by clear * - hr0; omega, ?_⟩
  set g := ((Int.natAbs Δ) ::ₘ (B1 + C1)).gcd
  have hg_mem : g ∈ B1 + C1 := by
    have hD' : (C1.sum : ℤ) - (B1.sum : ℤ) = Δ := by rw [hB1s, hC1s]; exact hD
    dsimp only [g]; rwa [← hD']
  have hg_d : g ∣ Int.natAbs Δ := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
  have hg_ge : v - 1 ≤ g := by
    simp only [B1, C1, Multiset.mem_add, Multiset.mem_replicate] at hg_mem
    rcases hg_mem with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> (rw [h]; try (clear * - hv4 hvw; omega))
  have hnot_mixB : ¬ (1 ≤ k - x ∧ 1 ≤ x) := fun ⟨h1, h2⟩ => by
    have hd1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))))))
    have hd2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h2; omega, rfl⟩))))))
    have hsub := Nat.dvd_sub hd2 hd1
    rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at hsub
    have := Nat.le_of_dvd Nat.one_pos hsub; clear * - this hg_ge hv4; omega
  have hnot_mixC : ¬ (1 ≤ r - y ∧ 1 ≤ y) := fun ⟨h1, h2⟩ => by
    have hd1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))))))
    have hd2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h2; omega, rfl⟩))))))
    have hsub := Nat.dvd_sub hd2 hd1
    rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
    have := Nat.le_of_dvd Nat.one_pos hsub; clear * - this hg_ge hv4; omega
  have hx_end : x = 0 ∨ x = k := by clear * - hnot_mixB hx_le_k; omega
  have hy_end : y = 0 ∨ y = r := by clear * - hnot_mixC hy_le_r; omega
  have hg_of_v : g ∣ v → g = v := fun hv_d => by
    have hle := dvd_le_of_pos (by clear * - hv4; omega) hv_d
    by_contra hne
    have h1 : g = v - 1 := by clear * - hg_ge hle hne; omega
    rw [h1] at hv_d; have hsub := Nat.dvd_sub hv_d (dvd_refl _)
    rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
    have := Nat.le_of_dvd Nat.one_pos hsub; clear * - this hv4; omega
  rcases hx_end with rfl | rfl <;> rcases hy_end with rfl | rfl
  · have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk0; omega, rfl⟩))))))
    have h2 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hr0; omega, rfl⟩))))))
    have hge_eq : g = v - 1 := by have := dvd_le_of_pos (by clear * - hv4; omega) h2; clear * - this hg_ge; omega
    exact Or.inl ⟨rfl, rfl, hge_eq ▸ h1, hge_eq ▸ hg_d⟩
  · have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk0; omega, rfl⟩))))))
    have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr0; omega, rfl⟩))))))
    exact Or.inr (Or.inl ⟨rfl, rfl, hg_of_v h2 ▸ h1, hg_of_v h2 ▸ hg_d⟩)
  · have h1 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hk0; omega, rfl⟩))))))
    have h2 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hr0; omega, rfl⟩))))))
    have hge_eq : g = v - 1 := by have := dvd_le_of_pos (by clear * - hv4; omega) h2; clear * - this hg_ge; omega
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hge_eq ▸ h1, hge_eq ▸ hg_d⟩))
  · have h1 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hk0; omega, rfl⟩))))))
    have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr0; omega, rfl⟩))))))
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hg_of_v h2 ▸ h1, hg_of_v h2 ▸ hg_d⟩))

private lemma r2_b_vd_step_contra {w v p k x y x2 y2 : ℕ} {Δ Δ2 : ℤ}
    (hp4 : 4 ≤ p) (hv4 : 4 ≤ v) (hvw : v ≤ w) (hk1 : 1 ≤ k) (_hk_p : k ≤ p - 1)
    (hD : (((p - 1 - k) * (v - 1) + y : ℕ) : ℤ) - ((k * (w - 1) + x : ℕ) : ℤ) = Δ)
    (hD2 : (((p - 1 - k) * (v - 1) + y2 : ℕ) : ℤ) - ((k * (w - 1) + x2 : ℕ) : ℤ) = Δ2)
    (hvd : ValidDelta w v Δ) (hvd2 : ValidDelta w v Δ2)
    (hgap1 : 1 ≤ Int.natAbs (Δ2 - Δ)) (hgap2 : Int.natAbs (Δ2 - Δ) ≤ 2)
    (hbad : (x = 0 ∧ y = 0 ∧ v - 1 ∣ (w - 1) ∧ v - 1 ∣ Int.natAbs Δ) ∨
      (x = 0 ∧ y = p - 1 - k ∧ v ∣ (w - 1) ∧ v ∣ Int.natAbs Δ) ∨
      (x = k ∧ y = 0 ∧ v - 1 ∣ w ∧ v - 1 ∣ Int.natAbs Δ) ∨
      (x = k ∧ y = p - 1 - k ∧ v ∣ w ∧ v ∣ Int.natAbs Δ))
    (hbad2 : (x2 = 0 ∧ y2 = 0 ∧ v - 1 ∣ (w - 1) ∧ v - 1 ∣ Int.natAbs Δ2) ∨
      (x2 = 0 ∧ y2 = p - 1 - k ∧ v ∣ (w - 1) ∧ v ∣ Int.natAbs Δ2) ∨
      (x2 = k ∧ y2 = 0 ∧ v - 1 ∣ w ∧ v - 1 ∣ Int.natAbs Δ2) ∨
      (x2 = k ∧ y2 = p - 1 - k ∧ v ∣ w ∧ v ∣ Int.natAbs Δ2)) : False := by
  set r := p - 1 - k
  have hstep_xy : (x2 : ℤ) - (x : ℤ) = (y2 : ℤ) - (y : ℤ) - (Δ2 - Δ) := by clear * - hD hD2; omega
  have hpos_of : ∀ {δ : ℤ}, ValidDelta w v δ →
      (v - 1 ∣ Int.natAbs δ ∨ v ∣ Int.natAbs δ) → (v : ℤ) - 1 ≤ δ := by
    intro δ hvd' hdiv
    have hp : 0 < Int.natAbs δ := by unfold ValidDelta at hvd'; clear * - hvd'; omega
    have hge : v - 1 ≤ Int.natAbs δ := by
      rcases hdiv with h | h
      · exact dvd_le_of_pos hp h
      · have := dvd_le_of_pos hp h; clear * - this; omega
    unfold ValidDelta at hvd'; clear * - hge hvd' hv4; omega
  have hD_pos : (v : ℤ) - 1 ≤ Δ := hpos_of hvd (by
    rcases hbad with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h)
  have hD2_pos : (v : ℤ) - 1 ≤ Δ2 := hpos_of hvd2 (by
    rcases hbad2 with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h)
  have hcop : Nat.Coprime v (v - 1) := by
    rw [Nat.Coprime]
    have h1 := Nat.dvd_sub (Nat.gcd_dvd_left v (v - 1)) (Nat.gcd_dvd_right v (v - 1))
    rw [show v - (v - 1) = 1 by clear * - hv4; omega] at h1
    exact Nat.eq_one_of_dvd_one h1
  have hsame : ∀ (m : ℕ), 3 ≤ m → m ∣ Int.natAbs Δ → m ∣ Int.natAbs Δ2 → False := by
    intro m hm ha hb
    have hdiff : Int.natAbs ((Int.natAbs Δ2 : ℤ) - (Int.natAbs Δ : ℤ)) = Int.natAbs (Δ2 - Δ) := by
      clear * - hD_pos hD2_pos hv4; omega
    by_cases hab : Int.natAbs Δ ≤ Int.natAbs Δ2
    · have hle := dvd_le_of_pos (by clear * - hab hdiff hgap1; omega) (Nat.dvd_sub hb ha)
      clear * - hm hle hab hdiff hgap2; omega
    · have hle := dvd_le_of_pos (by clear * - hab hdiff hgap1; omega) (Nat.dvd_sub ha hb)
      clear * - hm hle hab hdiff hgap2; omega
  have hsmall_r : ∀ (bw : ℕ), w - 1 ≤ bw → v - 1 ∣ bw → v ∣ bw → r ≤ 2 →
      ((r * v : ℕ) : ℤ) - ((k * bw : ℕ) : ℤ) ≥ (v : ℤ) - 1 → False := by
    intro bw hbw h1 h2 hr2 hge
    have hge_bw : v * (v - 1) ≤ bw := dvd_le_of_pos (by clear * - hbw hv4 hvw; omega) (hcop.mul_dvd_of_dvd_of_dvd h2 h1)
    have h3v : 3 * v ≤ v * (v - 1) := by
      have : v * 3 ≤ v * (v - 1) := Nat.mul_le_mul_left v (by clear * - hv4; omega); linarith only [this]
    have h2v : r * v ≤ 2 * v := Nat.mul_le_mul_right v hr2
    have hkbw : bw ≤ k * bw := Nat.le_mul_of_pos_left _ (by clear * - hk1; omega)
    clear * - hge hge_bw h3v h2v hkbw hv4; omega
  have hdiag : ∀ {δ : ℤ}, (v : ℤ) - 1 ≤ δ → v - 1 ∣ w - 1 → v ∣ w →
      ((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ) = δ → r ≤ k + 2 → False := by
    intro δ hdp h1 h2 hdeq hrk
    have hv_lt : v < w := by unfold ValidDelta at hvd; clear * - hvd hD_pos hv4; omega
    have hv_sub : v ∣ w - v := Nat.dvd_sub h2 (dvd_refl _)
    have hv1_sub : v - 1 ∣ w - v := by
      have := Nat.dvd_sub h1 (dvd_refl (v - 1))
      rwa [show (w - 1) - (v - 1) = w - v by clear * - hv_lt hv4; omega] at this
    have h3 : v * (v - 1) ≤ w - v := dvd_le_of_pos (by clear * - hv_lt; omega) (hcop.mul_dvd_of_dvd_of_dvd hv_sub hv1_sub)
    have hw_ge4v : 3 * (v - 1) + v ≤ w - 1 := by
      have : 3 * v ≤ v * (v - 1) := by
        have := Nat.mul_le_mul_left v (show 3 ≤ v - 1 by clear * - hv4; omega); linarith only [this]
      clear * - this h3 hv4 hv_lt; omega
    have hkr_big : k * (3 * (v - 1) + v) ≤ k * (w - 1) := Nat.mul_le_mul_left k hw_ge4v
    have hrv_le : r * (v - 1) ≤ (k + 2) * (v - 1) := Nat.mul_le_mul_right _ hrk
    have h2k : 2 * (k * (v - 1)) + k * v ≤ k * (3 * (v - 1) + v) := by
      have : k * (3 * (v - 1) + v) = 3 * (k * (v - 1)) + k * v := by ring
      clear * - this; omega
    have hkv : 2 * (v - 1) ≤ k * (v - 1) + k * v := by
      have h1 : v - 1 ≤ k * (v - 1) := Nat.le_mul_of_pos_left _ hk1
      have h2 : v ≤ k * v := Nat.le_mul_of_pos_left _ hk1
      clear * - h1 h2 hv4; omega
    have hxp : (k + 2) * (v - 1) = k * (v - 1) + 2 * (v - 1) := by ring
    clear * - hdeq hdp hkr_big hrv_le h2k hkv hxp hv4; omega
  have hrv_eq : r * (v - 1) + r = r * v := by
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    nlinarith only [hv1]
  have hkw_eq : k * (w - 1) + k = k * w := by
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    nlinarith only [hw1]
  rcases hbad with ⟨hx0, hy0, hdvB, hdvD⟩ | ⟨hx0, hyr, hdvB, hdvD⟩ |
    ⟨hxk, hy0, hdvB, hdvD⟩ | ⟨hxk, hyr, hdvB, hdvD⟩ <;>
  rcases hbad2 with ⟨hx20, hy20, hdvB2, hdvD2⟩ | ⟨hx20, hy2r, hdvB2, hdvD2⟩ |
    ⟨hx2k, hy20, hdvB2, hdvD2⟩ | ⟨hx2k, hy2r, hdvB2, hdvD2⟩
  · exact hsame (v - 1) (by clear * - hv4; omega) hdvD hdvD2
  · exact hsmall_r (w - 1) le_rfl hdvB hdvB2 (by clear * - hstep_xy hx0 hy0 hx20 hy2r hgap2; omega)
      (by rw [hx20, hy2r] at hD2; clear * - hD2 hD2_pos hrv_eq; omega)
  · exact hsame (v - 1) (by clear * - hv4; omega) hdvD hdvD2
  · exact hdiag hD_pos hdvB hdvB2 (by rw [hx0, hy0] at hD; simpa using hD)
      (by clear * - hstep_xy hx0 hy0 hx2k hy2r hgap2; omega)
  · exact hsmall_r (w - 1) le_rfl hdvB2 hdvB (by clear * - hstep_xy hx0 hyr hx20 hy20 hgap2; omega)
      (by rw [hx0, hyr] at hD; clear * - hD hD_pos hrv_eq; omega)
  · exact hsame v (by clear * - hv4; omega) hdvD hdvD2
  · clear * - hp4 _hk_p hstep_xy hx0 hyr hx2k hy20 hgap2; omega
  · exact hsame v (by clear * - hv4; omega) hdvD hdvD2
  · exact hsame (v - 1) (by clear * - hv4; omega) hdvD hdvD2
  · clear * - hp4 _hk_p hstep_xy hxk hy0 hx20 hy2r hgap2; omega
  · exact hsame (v - 1) (by clear * - hv4; omega) hdvD hdvD2
  · exact hsmall_r w (by clear * - hv4 hvw; omega) hdvB hdvB2
      (by clear * - hstep_xy hxk hy0 hx2k hy2r hgap2; omega)
      (by rw [hx2k, hy2r] at hD2; clear * - hD2 hD2_pos hrv_eq hkw_eq; omega)
  · exact hdiag hD2_pos hdvB2 hdvB (by rw [hx20, hy20] at hD2; simpa using hD2)
      (by clear * - hstep_xy hxk hyr hx20 hy20 hgap2; omega)
  · exact hsame v (by clear * - hv4; omega) hdvD hdvD2
  · exact hsmall_r w (by clear * - hv4 hvw; omega) hdvB2 hdvB
      (by clear * - hstep_xy hxk hyr hx2k hy20 hgap2; omega)
      (by rw [hxk, hyr] at hD; clear * - hD hD_pos hrv_eq hkw_eq; omega)
  · exact hsame v (by clear * - hv4; omega) hdvD hdvD2

/-- Helper for `R2-B`: closes any `M1` split at `(k, r = p - 1 - k)` when `[L(k), U(k)]`
    contains a `ValidDelta w v Δ`. -/

private lemma r2_b_valid_delta_close {d p q s w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ}
    {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hp2_le : p2b0 ≤ b0 ∧ p2b1 ≤ b1 - 1 ∧ p2c0 ≤ c0 ∧ p2c1 ≤ c1 - 1)
    (hb1_ge2 : 2 ≤ b1) (hc1_ge2 : 2 ≤ c1)
    (hlb0_1 : 1 ≤ b0 - p2b0) (hlc0_1 : 1 ≤ c0 - p2c0)
    (hl1_1 : 1 ≤ (b1 - 1 - p2b1) + (c1 - 1 - p2c1))
    (hB2_c : 1 ≤ b0 + (b1 - 1) - k) (hC2_c : 1 ≤ c0 + (c1 - 1) - (p - 1 - k))
    (hk_le : k ≤ (b0 - p2b0) + (b1 - 1 - p2b1))
    (hr_le : p - 1 - k ≤ (c0 - p2c0) + (c1 - 1 - p2c1))
    (hk_p : k ≤ p - 1)
    (hp2_good : ∀ (a : ℕ) (S : Multiset ℕ), (∀ x ∈ S, v - 1 ≤ x) →
      (a ::ₘ ((Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
        Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v) + S)).gcd ∉
      (Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
        Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v) + S)
    (hhas_vd : ∃ Δ : ℤ,
      (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
        ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) ≤ Δ ∧
      Δ ≤ (((p - 1 - k) * (v - 1) + min (p - 1 - k) (c1 - 1 - p2c1) : ℕ) : ℤ) -
        ((k * (w - 1) + (k - min k (b0 - p2b0)) : ℕ) : ℤ) ∧
      ValidDelta w v Δ) :
    Realizable2 d p q s B C := by
  set lb0 := b0 - p2b0; set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0; set lc1 := c1 - 1 - p2c1
  set r := p - 1 - k
  set xb_lo := k - min k lb0; set xb_hi := min k lb1
  set yc_lo := r - min r lc0; set yc_hi := min r lc1
  set L_val : ℤ := ((r * (v - 1) + yc_lo : ℕ) : ℤ) - ((k * (w - 1) + xb_hi : ℕ) : ℤ)
  set U_val : ℤ := ((r * (v - 1) + yc_hi : ℕ) : ℤ) - ((k * (w - 1) + xb_lo : ℕ) : ℤ)
  have htry_delta : ∀ (Δ : ℤ), L_val ≤ Δ → Δ ≤ U_val →
      ∃ x y, xb_lo ≤ x ∧ x ≤ xb_hi ∧ yc_lo ≤ y ∧ y ≤ yc_hi ∧
        ((r * (v - 1) + y : ℕ) : ℤ) - ((k * (w - 1) + x : ℕ) : ℤ) = Δ := by
    intro Δ hlo hhi
    set dZ : ℤ := Δ - ((r : ℤ) * (v - 1 : ℕ) - (k : ℤ) * (w - 1 : ℕ))
    have h1 : (yc_lo : ℤ) - (xb_hi : ℤ) ≤ dZ := by dsimp [L_val, dZ] at hlo ⊢; clear * - hlo; omega
    have h2 : dZ ≤ (yc_hi : ℤ) - (xb_lo : ℤ) := by dsimp [U_val, dZ] at hhi ⊢; clear * - hhi; omega
    have hxb_le : xb_lo ≤ xb_hi := by dsimp [xb_lo, xb_hi]; clear * - hk_le; omega
    have hyc_le : yc_lo ≤ yc_hi := by dsimp [yc_lo, yc_hi]; clear * - hr_le; omega
    let xZ : ℤ := max (xb_lo : ℤ) ((yc_lo : ℤ) - dZ)
    have hxZ_lo : (xb_lo : ℤ) ≤ xZ := le_max_left _ _
    have hxZ_hi : xZ ≤ (xb_hi : ℤ) := max_le (by clear * - hxb_le; omega) (by clear * - h1; omega)
    have hyZ_lo : (yc_lo : ℤ) ≤ xZ + dZ := by dsimp [xZ]; omega
    have hyZ_hi : xZ + dZ ≤ (yc_hi : ℤ) := by dsimp [xZ]; clear * - h2 hyc_le; omega
    refine ⟨xZ.toNat, (xZ + dZ).toNat, ?_, ?_, ?_, ?_, ?_⟩ <;> (clear * - hxZ_lo hxZ_hi hyZ_lo hyZ_hi; omega)
  rcases hhas_vd with ⟨Δ, hL_le, hU_ge, hvd⟩
  rcases htry_delta Δ hL_le hU_ge with ⟨x, y, hx1, hx2, hy1, hy2, hD⟩
  rcases r2_b_vd_eval hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hB_eq hC_eq hp2_le hb1_ge2 hc1_ge2
    hB2_c hC2_c hk_p hp2_good hx1 hx2 hy1 hy2 hD hvd with ⟨hk1, hr1, hbad⟩ | hok
  · have hD_pos : (v : ℤ) - 1 ≤ Δ := by
      have hpos : 0 < Int.natAbs Δ := by unfold ValidDelta at hvd; clear * - hvd; omega
      have hge : v - 1 ≤ Int.natAbs Δ := by
        rcases hbad with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact dvd_le_of_pos hpos hd
        · have := dvd_le_of_pos hpos hd; clear * - this; omega
        · exact dvd_le_of_pos hpos hd
        · have := dvd_le_of_pos hpos hd; clear * - this; omega
      unfold ValidDelta at hvd; clear * - hge hvd hv4; omega
    have hLU_lt : L_val < U_val := by
      have h1 : xb_lo < xb_hi ∨ yc_lo < yc_hi := by
        dsimp only [xb_lo, xb_hi, yc_lo, yc_hi] at hx1 hx2 hy1 hy2 ⊢
        rcases hbad with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
        · by_cases hlb1 : 1 ≤ lb1
          · left; clear * - hx1 hk1 hlb1; omega
          · right; clear * - hy1 hr1 hl1_1 hlb1; omega
        · right; clear * - hy2 hlc0_1 hr1; omega
        · left; clear * - hx2 hlb0_1 hk1; omega
        · left; clear * - hx2 hlb0_1 hk1; omega
      have hxb_le : xb_lo ≤ xb_hi := by dsimp [xb_lo, xb_hi]; clear * - hk_le; omega
      have hyc_le : yc_lo ≤ yc_hi := by dsimp [yc_lo, yc_hi]; clear * - hr_le; omega
      rcases h1 with h | h <;> (dsimp [L_val, U_val]; clear * - h hxb_le hyc_le; omega)
    have htry_nb : ∀ (Δ2 : ℤ), L_val ≤ Δ2 → Δ2 ≤ U_val → ValidDelta w v Δ2 →
        1 ≤ Int.natAbs (Δ2 - Δ) → Int.natAbs (Δ2 - Δ) ≤ 2 → Realizable2 d p q s B C := by
      intro Δ2 hL2 hU2 hvd2 hg1 hg2
      rcases htry_delta Δ2 hL2 hU2 with ⟨x2, y2, hx21, hx22, hy21, hy22, hD2⟩
      rcases r2_b_vd_eval hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hB_eq hC_eq hp2_le hb1_ge2 hc1_ge2
        hB2_c hC2_c hk_p hp2_good hx21 hx22 hy21 hy22 hD2 hvd2 with ⟨_, _, hbad2⟩ | hok2
      · exact False.elim (r2_b_vd_step_contra hp4 hv4 hvw hk1 hk_p hD hD2 hvd hvd2 hg1 hg2 hbad hbad2)
      · exact hok2
    by_cases hp1 : Δ + 1 ≤ U_val ∧ ValidDelta w v (Δ + 1)
    · exact htry_nb (Δ + 1) (by clear * - hL_le; omega) hp1.1 hp1.2 (by omega) (by omega)
    by_cases hm1 : L_val ≤ Δ - 1 ∧ ValidDelta w v (Δ - 1)
    · exact htry_nb (Δ - 1) hm1.1 (by clear * - hU_ge; omega) hm1.2 (by omega) (by omega)
    by_cases hp2 : Δ + 2 ≤ U_val ∧ ValidDelta w v (Δ + 2)
    · exact htry_nb (Δ + 2) (by clear * - hL_le; omega) hp2.1 hp2.2 (by omega) (by omega)
    by_cases hm2 : L_val ≤ Δ - 2 ∧ ValidDelta w v (Δ - 2)
    · exact htry_nb (Δ - 2) hm2.1 (by clear * - hU_ge; omega) hm2.2 (by omega) (by omega)
    exfalso
    have hcases : Δ = (w : ℤ) - 2 ∨ (Δ = (w : ℤ) - (v : ℤ) - 1 ∧ L_val = Δ) ∨
        (Δ = (w : ℤ) - (v : ℤ) + 1 ∧ U_val = Δ) := by
      unfold ValidDelta at hvd hp1 hm1 hp2 hm2
      clear * - hvd hD_pos hL_le hU_ge hLU_lt hp1 hm1 hp2 hm2 hv4 hvw; omega
    rcases hcases with hDw2 | ⟨hDwv1, hL_eq⟩ | ⟨hDwv2, hU_eq⟩
    · have hnat : Int.natAbs Δ = w - 2 := by clear * - hDw2 hv4 hvw; omega
      rcases hbad with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · rw [hnat] at h2; have h3 := Nat.dvd_sub h1 h2
        rw [show (w - 1) - (w - 2) = 1 by clear * - hv4 hvw; omega] at h3
        have := Nat.le_of_dvd Nat.one_pos h3; clear * - this hv4; omega
      · rw [hnat] at h2; have h3 := Nat.dvd_sub h1 h2
        rw [show (w - 1) - (w - 2) = 1 by clear * - hv4 hvw; omega] at h3
        have := Nat.le_of_dvd Nat.one_pos h3; clear * - this hv4; omega
      · rw [hnat] at h2; have h3 := Nat.dvd_sub h1 h2
        rw [show w - (w - 2) = 2 by clear * - hv4 hvw; omega] at h3
        have := Nat.le_of_dvd (by decide) h3; clear * - this hv4; omega
      · rw [hnat] at h2; have h3 := Nat.dvd_sub h1 h2
        rw [show w - (w - 2) = 2 by clear * - hv4 hvw; omega] at h3
        have := Nat.le_of_dvd (by decide) h3; clear * - this hv4; omega
    · have hnat : Int.natAbs Δ = w - v - 1 := by clear * - hDwv1 hD_pos hv4 hvw; omega
      have hvw_big : v + 4 ≤ w := by clear * - hDwv1 hD_pos hv4; omega
      rcases hbad with ⟨_, _, h1, h2⟩ | ⟨_, hyr, _, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · rw [hnat] at h2
        have h3 : v - 1 ∣ (w - 1) - (w - v - 1) := Nat.dvd_sub h1 h2
        rw [show (w - 1) - (w - v - 1) = v by clear * - hvw_big hv4; omega] at h3
        have h4 := Nat.dvd_sub h3 (dvd_refl _)
        rw [show v - (v - 1) = 1 by clear * - hv4; omega] at h4
        have := Nat.le_of_dvd Nat.one_pos h4; clear * - this hv4; omega
      · have hy_eq : y = yc_lo := by dsimp [L_val] at hL_eq; clear * - hD hL_eq hx2 hy1; omega
        dsimp only [yc_lo] at hy_eq; clear * - hyr hy_eq hlc0_1 hr1; omega
      · rw [hnat] at h2
        have h3 : v - 1 ∣ w - (w - v - 1) := Nat.dvd_sub h1 h2
        rw [show w - (w - v - 1) = v + 1 by clear * - hvw_big hv4; omega] at h3
        have h4 := Nat.dvd_sub h3 (dvd_refl _)
        rw [show v + 1 - (v - 1) = 2 by clear * - hv4; omega] at h4
        have := Nat.le_of_dvd (by decide) h4; clear * - this hv4; omega
      · rw [hnat] at h2
        have h3 : v ∣ w - (w - v - 1) := Nat.dvd_sub h1 h2
        rw [show w - (w - v - 1) = v + 1 by clear * - hvw_big hv4; omega] at h3
        have h4 := Nat.dvd_sub h3 (dvd_refl _)
        rw [show v + 1 - v = 1 by clear * - hv4; omega] at h4
        have := Nat.le_of_dvd Nat.one_pos h4; clear * - this hv4; omega
    · have hnat : Int.natAbs Δ = w - v + 1 := by clear * - hDwv2 hD_pos hv4 hvw; omega
      have hvw_big : v + 2 ≤ w := by clear * - hDwv2 hD_pos hv4; omega
      rcases hbad with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨hxk, _, _, _⟩ | ⟨hxk, _, _, _⟩
      · rw [hnat] at h2
        have h3 : v - 1 ∣ (w - 1) - (w - v + 1) := Nat.dvd_sub h1 h2
        rw [show (w - 1) - (w - v + 1) = v - 2 by clear * - hvw_big hv4; omega] at h3
        have := dvd_le_of_pos (by clear * - hv4; omega) h3; clear * - this hv4; omega
      · rw [hnat] at h2
        have h3 : v ∣ (w - 1) - (w - v + 1) := Nat.dvd_sub h1 h2
        rw [show (w - 1) - (w - v + 1) = v - 2 by clear * - hvw_big hv4; omega] at h3
        have := dvd_le_of_pos (by clear * - hv4; omega) h3; clear * - this hv4; omega
      · have hx_eq : x = xb_lo := by dsimp [U_val] at hU_eq; clear * - hD hU_eq hx1 hy2; omega
        dsimp only [xb_lo] at hx_eq; clear * - hxk hx_eq hlb0_1 hk1; omega
      · have hx_eq : x = xb_lo := by dsimp [U_val] at hU_eq; clear * - hD hU_eq hx1 hy2; omega
        dsimp only [xb_lo] at hx_eq; clear * - hxk hx_eq hlb0_1 hk1; omega
  · exact hok

private lemma r2_b_P_hi_12 {d p q w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB4 : 4 ≤ b0 + b1) (hcard_sum : b0 + b1 + c0 + c1 = p + q)
    (hBs : b0 * (w - 1) + b1 * w = d) (hCs : c0 * (v - 1) + c1 * v = d)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (_hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1)) :
    let lb0 := b0 - p2b0
    let lb1 := b1 - 1 - p2b1
    let lc0 := c0 - p2c0
    let k_hi := min (p - 1) ((lb0 + lb1) - (if p2b0 + p2b1 = 0 then 1 else 0))
    (((p - 1 - k_hi) * (v - 1) + ((p - 1 - k_hi) - min (p - 1 - k_hi) lc0) : ℕ) : ℤ) -
      ((k_hi * (w - 1) + min k_hi lb1 : ℕ) : ℤ) ≤ (w : ℤ) - 2 := by
  intro lb0 lb1 lc0 k_hi
  by_cases hkh : k_hi = p - 1
  · rw [hkh, Nat.sub_self, zero_mul, Nat.zero_sub, add_zero]; clear * - hv4 hvw; omega
  · set r_h := p - 1 - k_hi
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    have h2q : b0 + b1 + c0 + c1 ≤ 2 * q := by clear * - hcard_sum hpq; omega
    have hd_lb : 4 * w ≤ d + 2 := by
      have h1 : (b0 + b1) * (w - 1) + b1 = d := by nlinarith only [hBs, hw1]
      have h2 : 4 * (w - 1) ≤ (b0 + b1) * (w - 1) := Nat.mul_le_mul_right _ hB4
      clear * - h1 h2 hb1 hv4 hvw; omega
    rcases hcase with h | h
    · have hkh_eq : k_hi = b0 + b1 - 2 := by
        have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        dsimp only [k_hi, lb0, lb1] at hkh ⊢; rw [if_neg hp0] at hkh ⊢; clear * - h hkh hb1; omega
      have hB1_eq : k_hi * (w - 1) + min k_hi lb1 + 2 * w = d := by
        have h1 : min k_hi lb1 = b1 - 2 := by dsimp only [lb1]; clear * - h hkh_eq hb1; omega
        have h2 : (b0 + b1 - 2) + 2 = b0 + b1 := by clear * - hB4; omega
        have h3 : (b1 - 2) + 2 = b1 := by clear * - hb1; omega
        rw [h1, hkh_eq]; nlinarith only [hBs, hw1, h2, h3]
      have hC2_bd : (q - 2) * (v - 1) + v + (r_h * (v - 1) + (r_h - min r_h lc0)) ≤ d := by
        have hr2_eq : (q - 2) + r_h + 1 = c0 + c1 := by
          dsimp only [r_h]; clear * - h hkh_eq hcard_sum hp4 hpq hB4; omega
        have h1 : (r_h - min r_h lc0) + 1 ≤ c1 := by
          have : r_h ≤ c0 + c1 - 2 := by dsimp only [r_h]; clear * - h hkh_eq hcard_sum hp4 hpq hB4; omega
          dsimp only [lc0]; clear * - h this hc1; omega
        nlinarith only [hCs, hr2_eq, h1, hv1]
      have h23 : 2 * 3 ≤ (q - 2) * (v - 1) :=
        Nat.mul_le_mul (by clear * - hp4 hpq; omega) (by clear * - hv4; omega)
      clear * - h hB1_eq hC2_bd h23 hv4; omega
    · have hkh_eq : k_hi = b0 + b1 - 2 := by
        have hp0 : p2b0 + p2b1 = 0 := by clear * - h; omega
        dsimp only [k_hi, lb0, lb1] at hkh ⊢; rw [hp0] at hkh ⊢; simp only [↓reduceIte] at hkh ⊢
        clear * - h hkh hb0 hb1; omega
      have hB1_eq : k_hi * (w - 1) + min k_hi lb1 + w + (w - 1) = d := by
        have h1 : min k_hi lb1 = b1 - 1 := by dsimp only [lb1]; clear * - h hkh_eq hb0 hb1; omega
        have h2 : (b0 + b1 - 2) + 2 = b0 + b1 := by clear * - hB4; omega
        have h3 : (b1 - 1) + 1 = b1 := by clear * - hb1; omega
        rw [h1, hkh_eq]; nlinarith only [hBs, hw1, h2, h3]
      have hr2_eq : (q - 2) + r_h + 1 = c0 + c1 := by
        dsimp only [r_h]; clear * - h hkh_eq hcard_sum hp4 hpq hB4; omega
      have hC2_sum : (q - 2) * (v - 1) + ((c1 - 1) - (r_h - min r_h lc0)) + v +
          (r_h * (v - 1) + (r_h - min r_h lc0)) = d := by
        have h1 : ((c1 - 1) - (r_h - min r_h lc0)) + (r_h - min r_h lc0) + 1 = c1 := by
          have : r_h ≤ c0 + c1 - 2 := by dsimp only [r_h]; clear * - h hkh_eq hcard_sum hp4 hpq hB4; omega
          dsimp only [lc0]; clear * - h this hc1; omega
        nlinarith only [hCs, hr2_eq, h1, hv1]
      have hC2_big : w + 1 ≤ (q - 2) * (v - 1) + ((c1 - 1) - (r_h - min r_h lc0)) + v := by
        by_cases hrc : r_h ≤ lc0
        · have h0 : r_h - min r_h lc0 = 0 := by clear * - hrc; omega
          rw [h0, Nat.sub_zero]
          have hq2 : (q - 2) + 2 = q := by clear * - hp4 hpq; omega
          have hmul : (c0 + c1) * (v - 1) ≤ (2 * (q - 2)) * (v - 1) :=
            Nat.mul_le_mul_right _ (by clear * - h2q hB4 hq2; omega)
          have hc1' : (c1 - 1) + 1 = c1 := by clear * - hc1; omega
          have h1 : d + 2 * v ≤ 2 * ((q - 2) * (v - 1) + (c1 - 1) + v) + 2 := by
            nlinarith only [hCs, hmul, hv1, hc1']
          clear * - h1 hd_lb hv4; omega
        · have h2 : (c1 - 1) - (r_h - min r_h lc0) = q - 3 := by
            have hmin : min r_h lc0 = lc0 := min_eq_right (by clear * - hrc; omega)
            rw [hmin]; dsimp only [lc0] at hrc ⊢; clear * - h hr2_eq hrc hc1; omega
          rw [h2]
          have hq_2 : (q - 3) + 1 = q - 2 := by clear * - hp4 hpq; omega
          have hq_1 : (q - 2) + 1 = q - 1 := by clear * - hp4 hpq; omega
          have h3 : (q - 2) * (v - 1) + (q - 3) + v + 1 = (q - 1) * v := by
            nlinarith only [hv1, hq_2, hq_1]
          have h4 : (c0 + c1) * v + 2 * v ≤ 2 * ((q - 1) * v) := by
            have : c0 + c1 + 2 ≤ 2 * (q - 1) := by clear * - h2q hB4 hp4 hpq; omega
            have hmul := Nat.mul_le_mul_right v this
            have hexp : (c0 + c1 + 2) * v = (c0 + c1) * v + 2 * v := by ring
            have hassoc : 2 * (q - 1) * v = 2 * ((q - 1) * v) := by ring
            clear * - hmul hexp hassoc; omega
          have h5 : d ≤ (c0 + c1) * v := by nlinarith only [hCs, hv1]
          clear * - h3 h4 h5 hd_lb hv4; omega
      clear * - hB1_eq hC2_sum hC2_big hv4 hvw; omega

private lemma r2_b_P_hi_34 {d p q w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB4 : 4 ≤ b0 + b1) (hcard_sum : b0 + b1 + c0 + c1 = p + q)
    (hBs : b0 * (w - 1) + b1 * w = d) (hCs : c0 * (v - 1) + c1 * v = d)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (_hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (_hc1 : 2 ≤ c1)
    (hcase : (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1)) :
    let lb0 := b0 - p2b0
    let lb1 := b1 - 1 - p2b1
    let lc0 := c0 - p2c0
    let k_hi := min (p - 1) ((lb0 + lb1) - (if p2b0 + p2b1 = 0 then 1 else 0))
    (((p - 1 - k_hi) * (v - 1) + ((p - 1 - k_hi) - min (p - 1 - k_hi) lc0) : ℕ) : ℤ) -
      ((k_hi * (w - 1) + min k_hi lb1 : ℕ) : ℤ) ≤ (w : ℤ) - 2 := by
  intro lb0 lb1 lc0 k_hi
  by_cases hkh : k_hi = p - 1
  · rw [hkh, Nat.sub_self, zero_mul, Nat.zero_sub, add_zero]; clear * - hv4 hvw; omega
  · set r_h := p - 1 - k_hi
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    have h2q : b0 + b1 + c0 + c1 ≤ 2 * q := by clear * - hcard_sum hpq; omega
    have hd_lb : 4 * w ≤ d + 2 := by
      have h1 : (b0 + b1) * (w - 1) + b1 = d := by nlinarith only [hBs, hw1]
      have h2 : 4 * (w - 1) ≤ (b0 + b1) * (w - 1) := Nat.mul_le_mul_right _ hB4
      clear * - h1 h2 hb1 hv4 hvw; omega
    rcases hcase with h | h
    · have hkh_eq : k_hi = b0 + b1 - 3 := by
        have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        dsimp only [k_hi, lb0, lb1] at hkh ⊢; rw [if_neg hp0] at hkh ⊢; clear * - h hkh hb1; omega
      have hB1_eq : k_hi * (w - 1) + min k_hi lb1 + 2 * w + (w - 1) = d := by
        have h1 : min k_hi lb1 = b1 - 2 := by dsimp only [lb1]; clear * - h hkh_eq hb1; omega
        have h2 : (b0 + b1 - 3) + 3 = b0 + b1 := by clear * - hB4; omega
        have h3 : (b1 - 2) + 2 = b1 := by clear * - hb1; omega
        rw [h1, hkh_eq]; nlinarith only [hBs, hw1, h2, h3]
      have hr2_eq : (q - 3) + r_h + 1 = c0 + c1 := by
        dsimp only [r_h]; clear * - h hkh_eq hcard_sum hp4 hpq hB4; omega
      have hC1_eq : r_h * (v - 1) + (r_h - min r_h lc0) + v + (q - 3) * v = d := by
        have hr1 : 1 ≤ r_h := by dsimp only [r_h]; clear * - hkh hp4; omega
        have hmin : min r_h lc0 = 1 := by dsimp only [lc0]; clear * - h hr1; omega
        have hrm : (r_h - 1) + 1 = r_h := by clear * - hr1; omega
        rw [hmin]; nlinarith only [hCs, hr2_eq, hv1, h, hrm]
      have hnc_d : (c0 + c1) * v = d + 1 := by nlinarith only [hCs, hv1, h]
      have h2q_v : 2 * w + 1 ≤ (q - 2) * v := by
        by_cases hnB5 : 5 ≤ b0 + b1
        · have hd5 : 5 * w ≤ d + 3 := by
            have h1 : (b0 + b1) * (w - 1) + b1 = d := by nlinarith only [hBs, hw1]
            have h2 : 5 * (w - 1) ≤ (b0 + b1) * (w - 1) := Nat.mul_le_mul_right _ hnB5
            clear * - h1 h2 hb1 hv4 hvw; omega
          have h1 : (c0 + c1) * v + v ≤ 2 * ((q - 2) * v) := by
            have : c0 + c1 + 1 ≤ 2 * (q - 2) := by clear * - h2q hnB5 hp4 hpq; omega
            have hm := Nat.mul_le_mul_right v this
            have hexp : (c0 + c1 + 1) * v = (c0 + c1) * v + v := by ring
            have hassoc : 2 * (q - 2) * v = 2 * ((q - 2) * v) := by ring
            clear * - hm hexp hassoc; omega
          clear * - h1 hnc_d hd5 hv4 hvw; omega
        · have hnB4 : b0 + b1 = 4 := by clear * - hB4 hnB5; omega
          have hne_even : c0 + c1 ≠ 2 * (q - 2) := by
            intro heq
            have hd4 : d + 2 = 4 * w := by
              have hb2 : b0 = 2 ∧ b1 = 2 := by clear * - h hb1 hnB4; omega
              rw [hb2.1, hb2.2] at hBs; clear * - hBs hv4 hvw; omega
            rw [heq] at hnc_d
            have hmod : (2 * (q - 2) * v) % 2 = 0 := by
              rw [mul_assoc]; exact Nat.mul_mod_right _ _
            clear * - hnc_d hd4 hmod hv4 hvw; omega
          have h1 : (c0 + c1) * v + v ≤ 2 * ((q - 2) * v) := by
            have : c0 + c1 + 1 ≤ 2 * (q - 2) := by clear * - h2q hnB4 hne_even hp4 hpq; omega
            have hm := Nat.mul_le_mul_right v this
            have hexp : (c0 + c1 + 1) * v = (c0 + c1) * v + v := by ring
            have hassoc : 2 * (q - 2) * v = 2 * ((q - 2) * v) := by ring
            clear * - hm hexp hassoc; omega
          clear * - h1 hnc_d hd_lb hv4 hvw; omega
      have hq2_v : (q - 3) * v + v = (q - 2) * v := by
        have hq : (q - 3) + 1 = q - 2 := by clear * - hp4 hpq; omega
        nlinarith only [hq]
      clear * - hB1_eq hC1_eq h2q_v hq2_v hv4 hvw; omega
    · have hkh_eq : k_hi = b0 + b1 - 2 := by
        have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        dsimp only [k_hi, lb0, lb1] at hkh ⊢; rw [if_neg hp0] at hkh ⊢; clear * - h hkh hb1; omega
      have hB1_eq : k_hi * (w - 1) + min k_hi lb1 + 2 * w = d := by
        have h1 : min k_hi lb1 = b1 - 2 := by dsimp only [lb1]; clear * - h hkh_eq hb1; omega
        have h2 : (b0 + b1 - 2) + 2 = b0 + b1 := by clear * - hB4; omega
        have h3 : (b1 - 2) + 2 = b1 := by clear * - hb1; omega
        rw [h1, hkh_eq]; nlinarith only [hBs, hw1, h2, h3]
      have hr2_eq : (q - 2) + r_h + 1 = c0 + c1 := by
        dsimp only [r_h]; clear * - h hkh_eq hcard_sum hp4 hpq hB4; omega
      have hC1_eq : r_h * (v - 1) + (r_h - min r_h lc0) + v + (q - 2) * v = d := by
        have hr1 : 1 ≤ r_h := by dsimp only [r_h]; clear * - hkh hp4; omega
        have hmin : min r_h lc0 = 1 := by dsimp only [lc0]; clear * - h hr1; omega
        have hrm : (r_h - 1) + 1 = r_h := by clear * - hr1; omega
        rw [hmin]; nlinarith only [hCs, hr2_eq, hv1, h, hrm]
      have hq1_v : (q - 2) * v + v = (q - 1) * v := by
        have hq : (q - 2) + 1 = q - 1 := by clear * - hp4 hpq; omega
        nlinarith only [hq]
      have hnc_d : (c0 + c1) * v = d + 1 := by nlinarith only [hCs, hv1, h]
      have h1 : (c0 + c1) * v + 2 * v ≤ 2 * ((q - 1) * v) := by
        have : c0 + c1 + 2 ≤ 2 * (q - 1) := by clear * - h2q hB4 hp4 hpq; omega
        have hm := Nat.mul_le_mul_right v this
        have hexp : (c0 + c1 + 2) * v = (c0 + c1) * v + 2 * v := by ring
        have hassoc : 2 * (q - 1) * v = 2 * ((q - 1) * v) := by ring
        clear * - hm hexp hassoc; omega
      have h2 : w + 2 ≤ (q - 1) * v := by clear * - h1 hnc_d hd_lb hv4 hvw; omega
      clear * - hB1_eq hC1_eq hq1_v h2 hv4 hvw; omega

private lemma r2_b_Q_lo {d p q w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB4 : 4 ≤ b0 + b1) (hC4 : 4 ≤ c0 + c1) (hcard_sum : b0 + b1 + c0 + c1 = p + q)
    (hBs : b0 * (w - 1) + b1 * w = d) (hCs : c0 * (v - 1) + c1 * v = d)
    (hv4 : 4 ≤ v) (hvw : v ≤ w)
    (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hbc_eq : ¬ (w = v ∧ b0 = c0 ∧ b1 = c1 ∧ p = q))
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1)) :
    let lb0 := b0 - p2b0
    let lc0 := c0 - p2c0
    let lc1 := c1 - 1 - p2c1
    let r_hi := min (p - 1) ((lc0 + lc1) - (if p2c0 + p2c1 = 0 then 1 else 0))
    let k_lo := p - 1 - r_hi;
    -((v : ℤ) - 2) ≤
      (((p - 1 - k_lo) * (v - 1) + min (p - 1 - k_lo) lc1 : ℕ) : ℤ) -
      ((k_lo * (w - 1) + (k_lo - min k_lo lb0) : ℕ) : ℤ) := by
  intro lb0 lc0 lc1 r_hi k_lo
  by_cases hkl : k_lo = 0
  · rw [hkl]; clear * - hv4; omega
  · set r_l := p - 1 - k_lo
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    have hrl_eq : r_l = (lc0 + lc1) - (if p2c0 + p2c1 = 0 then 1 else 0) := by
      dsimp only [r_l, k_lo, r_hi] at hkl ⊢; clear * - hkl; omega
    have hC2_sum : d + (if p2c0 + p2c1 = 2 then 1 else 0) ≤
        r_l * (v - 1) + min r_l lc1 + (if p2c0 + p2c1 = 2 then 3 * v else 2 * v) := by
      rcases hcase with h | h | h | h
      · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hrl_eq
        have h1 : r_l = c0 + c1 - 2 := by dsimp only [lc0, lc1] at hrl_eq; clear * - h hrl_eq hc0 hc1; omega
        have h2 : min r_l lc1 = c1 - 1 := by dsimp only [lc1]; clear * - h h1 hc0 hc1; omega
        have h3 : (c0 + c1 - 2) + 2 = c0 + c1 := by clear * - hC4; omega
        have h4 : (c1 - 1) + 1 = c1 := by clear * - hc1; omega
        have hif : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
        simp only [hif, ↓reduceIte]; rw [h2, h1]; nlinarith only [hCs, hv1, h3, h4]
      · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hrl_eq
        have h1 : r_l = c0 + c1 - 3 := by dsimp only [lc0, lc1] at hrl_eq; clear * - h hrl_eq hc0 hc1; omega
        have h2 : min r_l lc1 = c1 - 2 := by dsimp only [lc1]; clear * - h h1 hc0 hc1; omega
        have h3 : (c0 + c1 - 3) + 3 = c0 + c1 := by clear * - hC4; omega
        have h4 : (c1 - 2) + 2 = c1 := by clear * - hc1; omega
        have hif : p2c0 + p2c1 = 2 := by clear * - h; omega
        simp only [hif, ↓reduceIte]; rw [h2, h1]; nlinarith only [hCs, hv1, h3, h4]
      · have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
        rw [hp0] at hrl_eq; simp only [↓reduceIte] at hrl_eq
        have h1 : r_l = c0 + c1 - 2 := by dsimp only [lc0, lc1] at hrl_eq; clear * - h hrl_eq hc0 hc1; omega
        have h2 : min r_l lc1 = c1 - 1 := by dsimp only [lc1]; clear * - h h1 hc0 hc1; omega
        have h3 : (c0 + c1 - 2) + 2 = c0 + c1 := by clear * - hC4; omega
        have h4 : (c1 - 1) + 1 = c1 := by clear * - hc1; omega
        have hif : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
        simp only [hif, ↓reduceIte]; rw [h2, h1]; nlinarith only [hCs, hv1, h3, h4]
      · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hrl_eq
        have h1 : r_l = c0 + c1 - 2 := by dsimp only [lc0, lc1] at hrl_eq; clear * - h hrl_eq hc0 hc1; omega
        have h2 : min r_l lc1 = c1 - 2 := by dsimp only [lc1]; clear * - h h1 hc0 hc1; omega
        have h3 : (c0 + c1 - 2) + 2 = c0 + c1 := by clear * - hC4; omega
        have h4 : (c1 - 2) + 2 = c1 := by clear * - hc1; omega
        have hif : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
        simp only [hif, ↓reduceIte]; rw [h2, h1]; nlinarith only [hCs, hv1, h3, h4]
    have hB2_lb : (q - (if p2c0 + p2c1 = 2 then 3 else 2)) * (w - 1) + w +
        (k_lo * (w - 1) + (k_lo - min k_lo lb0)) ≤ d := by
      have hk2_eq : (q - (if p2c0 + p2c1 = 2 then 3 else 2)) + k_lo + 1 = b0 + b1 := by
        dsimp only [r_l, lc0, lc1] at hrl_eq
        rcases hcase with h | h | h | h
        · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
          have hp2 : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
          rw [if_neg hp0] at hrl_eq; rw [if_neg hp2]; clear * - h hrl_eq hcard_sum hp4 hpq hC4 hc0 hc1; omega
        · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
          have hp2 : p2c0 + p2c1 = 2 := by clear * - h; omega
          rw [if_neg hp0] at hrl_eq; rw [if_pos hp2]; clear * - h hrl_eq hcard_sum hp4 hpq hC4 hc0 hc1; omega
        · have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
          have hp2 : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
          rw [hp0] at hrl_eq; simp only [↓reduceIte] at hrl_eq; rw [if_neg hp2]
          clear * - h hrl_eq hcard_sum hp4 hpq hC4 hc0 hc1; omega
        · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
          have hp2 : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
          rw [if_neg hp0] at hrl_eq; rw [if_neg hp2]; clear * - h hrl_eq hcard_sum hp4 hpq hC4 hc0 hc1; omega
      have h1 : (k_lo - min k_lo lb0) + 1 ≤ b1 := by
        have hk_le : k_lo ≤ b0 + b1 - 2 := by
          rcases hcase with h | h | h | h
          · have hp2 : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
            rw [if_neg hp2] at hk2_eq; clear * - hk2_eq hp4 hpq; omega
          · have hp2 : p2c0 + p2c1 = 2 := by clear * - h; omega
            rw [if_pos hp2] at hk2_eq; clear * - hk2_eq hp4 hpq; omega
          · have hp2 : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
            rw [if_neg hp2] at hk2_eq; clear * - hk2_eq hp4 hpq; omega
          · have hp2 : p2c0 + p2c1 ≠ 2 := by clear * - h; omega
            rw [if_neg hp2] at hk2_eq; clear * - hk2_eq hp4 hpq; omega
        dsimp only [lb0]
        rcases hcase with h | h | h | h <;> (clear * - h hk_le hb0 hb1; omega)
      nlinarith only [hBs, hk2_eq, h1, hw1]
    by_cases hpc2 : p2c0 + p2c1 = 2
    · simp only [hpc2, ↓reduceIte] at hC2_sum hB2_lb
      by_cases hq5 : 5 ≤ q
      · have h2w : 2 * (w - 1) ≤ (q - 3) * (w - 1) :=
          Nat.mul_le_mul_right _ (by clear * - hq5; omega)
        clear * - h2w hC2_sum hB2_lb hv4 hvw; omega
      · exfalso
        have hq4 : q = 4 := by clear * - hp4 hpq hq5; omega
        have hp4' : p = 4 := by clear * - hp4 hpq hq4; omega
        have hnB4 : b0 + b1 = 4 := by clear * - hB4 hC4 hcard_sum hp4' hq4; omega
        have hnC4 : c0 + c1 = 4 := by clear * - hB4 hC4 hcard_sum hp4' hq4; omega
        have hwv : w = v := by
          by_contra hne
          have h1 : 4 * (w - 1) + 2 ≤ d := by nlinarith only [hBs, hw1, hnB4, hb1]
          have h2 : d + 1 ≤ 4 * v := by nlinarith only [hCs, hv1, hnC4, hc0]
          clear * - h1 h2 hvw hne hv4; omega
        have hb_eq : b0 = c0 := by rw [hwv] at hBs; nlinarith only [hBs, hCs, hnB4, hnC4, hv1]
        exact hbc_eq ⟨hwv, hb_eq, by clear * - hnB4 hnC4 hb_eq; omega, by clear * - hp4' hq4; omega⟩
    · simp only [hpc2, ↓reduceIte] at hC2_sum hB2_lb
      have h2w : 2 * (w - 1) ≤ (q - 2) * (w - 1) :=
        Nat.mul_le_mul_right _ (by clear * - hp4 hpq; omega)
      clear * - h2w hC2_sum hB2_lb hv4 hvw; omega

private lemma r2_b_not_LU_eq {d p q w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB4 : 4 ≤ b0 + b1) (hC4 : 4 ≤ c0 + c1) (hcard_sum : b0 + b1 + c0 + c1 = p + q)
    (hBs : b0 * (w - 1) + b1 * w = d) (hCs : c0 * (v - 1) + c1 * v = d)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (_hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1))
    (hk1 : 1 ≤ k) (hr1 : 1 ≤ p - 1 - k)
    (hk_hi : k ≤ (b0 - p2b0) + (b1 - 1 - p2b1) - (if p2b0 + p2b1 = 0 then 1 else 0))
    (hr_hi : p - 1 - k ≤ (c0 - p2c0) + (c1 - 1 - p2c1) - (if p2c0 + p2c1 = 0 then 1 else 0))
    (hLU_eq : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
        ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) =
      (((p - 1 - k) * (v - 1) + min (p - 1 - k) (c1 - 1 - p2c1) : ℕ) : ℤ) -
        ((k * (w - 1) + (k - min k (b0 - p2b0)) : ℕ) : ℤ))
    (hU_le : (((p - 1 - k) * (v - 1) + min (p - 1 - k) (c1 - 1 - p2c1) : ℕ) : ℤ) -
        ((k * (w - 1) + (k - min k (b0 - p2b0)) : ℕ) : ℤ) ≤ (w : ℤ) - (v : ℤ)) :
    False := by
  set lb0 := b0 - p2b0; set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0; set lc1 := c1 - 1 - p2c1
  set r := p - 1 - k
  have hk_le : k ≤ lb0 + lb1 := by clear * - hk_hi; omega
  have hr_le : r ≤ lc0 + lc1 := by clear * - hr_hi; omega
  have hlb0_1 : 1 ≤ lb0 := by dsimp only [lb0]; rcases hcase with h | h | h | h <;> (clear * - h hb0; omega)
  have hlc0_1 : 1 ≤ lc0 := by dsimp only [lc0]; rcases hcase with h | h | h | h <;> (clear * - h; omega)
  have hxb_eq : k - min k lb0 = min k lb1 := by clear * - hLU_eq hk_le hr_le; omega
  have hyc_eq : r - min r lc0 = min r lc1 := by clear * - hLU_eq hk_le hr_le; omega
  have hlb1_0_or : lb1 = 0 ∨ k = lb0 + lb1 := by clear * - hxb_eq hlb0_1 hk1 hk_le; omega
  have hlc1_0_or : lc1 = 0 ∨ r = lc0 + lc1 := by clear * - hyc_eq hlc0_1 hr1 hr_le; omega
  have hnot_both_full : ¬ (k = lb0 + lb1 ∧ r = lc0 + lc1) := by
    rintro ⟨h1, h2⟩
    have htot : lb0 + lb1 + lc0 + lc1 = p + q - 4 := by
      dsimp only [lb0, lb1, lc0, lc1]
      rcases hcase with h | h | h | h <;> (clear * - h hcard_sum hb0 hb1 hc1; omega)
    clear * - h1 h2 htot hr1 hp4 hpq; omega
  rcases hcase with h | h | h | h
  · have hlc1_1 : 1 ≤ lc1 := by dsimp only [lc1]; clear * - h hc1; omega
    have hr_full : r = lc0 + lc1 := by
      rcases hlc1_0_or with h0 | hf
      · clear * - h0 hlc1_1; omega
      · exact hf
    have hlb1_0 : lb1 = 0 := by
      rcases hlb1_0_or with h0 | hf
      · exact h0
      · exact absurd ⟨hf, hr_full⟩ hnot_both_full
    have hb1_2 : b1 = 2 := by dsimp only [lb1] at hlb1_0; clear * - h hlb1_0 hb1; omega
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    have h1 : r * (v - 1) + lc1 + v + (v - 1) = d := by
      have ha : r + 2 = c0 + c1 := by dsimp only [lc0, lc1] at hr_full; clear * - hr_full h hc1; omega
      have hb : lc1 + 1 = c1 := by dsimp only [lc1]; clear * - h hc1; omega
      nlinarith only [hCs, ha, hb, hv1]
    have h2 : k * (w - 1) + 2 * w + (w - 1) ≤ d := by
      have hbk : k + 1 ≤ b0 := by
        have hkr : k + r = p - 1 := by clear * - hr1; omega
        dsimp only [lc0, lc1] at hr_full
        clear * - hkr hr_full h hcard_sum hb1_2 hp4 hpq hc1; omega
      have hmul : (k + 1) * (w - 1) ≤ b0 * (w - 1) := Nat.mul_le_mul_right _ hbk
      nlinarith only [hBs, hmul, hb1_2, hw1]
    have h3 : min r lc1 = lc1 := by clear * - hr_full; omega
    have h4 : k - min k lb0 = 0 := by clear * - hk_le hlb1_0; omega
    rw [h3, h4, add_zero] at hU_le
    clear * - h1 h2 hU_le h hv4; omega
  · have hlb1_1 : 1 ≤ lb1 := by dsimp only [lb1]; clear * - h hb1; omega
    have hk_not_full : k < lb0 + lb1 := by
      have hp0 : p2b0 + p2b1 = 0 := by clear * - h; omega
      rw [hp0] at hk_hi; simp only [↓reduceIte] at hk_hi
      dsimp only [lb0, lb1] at hk_hi ⊢; clear * - h hk_hi hb0 hb1; omega
    rcases hlb1_0_or with h0 | hf
    · clear * - h0 hlb1_1; omega
    · clear * - hf hk_not_full; omega
  · have hlc1_1 : 1 ≤ lc1 := by dsimp only [lc1]; clear * - h hc1; omega
    have hr_not_full : r < lc0 + lc1 := by
      have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
      rw [hp0] at hr_hi; simp only [↓reduceIte] at hr_hi
      dsimp only [lc0, lc1] at hr_hi ⊢; clear * - h hr_hi hc1; omega
    rcases hlc1_0_or with h0 | hf
    · clear * - h0 hlc1_1; omega
    · clear * - hf hr_not_full; omega
  · have hlb1_1 : 1 ≤ lb1 := by dsimp only [lb1]; clear * - h hB4; omega
    have hlc1_1 : 1 ≤ lc1 := by dsimp only [lc1]; clear * - h hC4; omega
    rcases hlb1_0_or with h0 | hfb
    · clear * - h0 hlb1_1; omega
    · rcases hlc1_0_or with h0 | hfc
      · clear * - h0 hlc1_1; omega
      · exact hnot_both_full ⟨hfb, hfc⟩

private lemma r2_b_tie_wv1_case1 {d p q w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB4 : 4 ≤ b0 + b1) (hC4 : 4 ≤ c0 + c1) (hcard_sum : b0 + b1 + c0 + c1 = p + q)
    (hBs : b0 * (w - 1) + b1 * w = d) (hCs : c0 * (v - 1) + c1 * v = d)
    (hv4 : 4 ≤ v) (hwv1 : w = v + 1) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (_hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1))
    (hk_p : k ≤ p - 1)
    (hk_hi : k ≤ (b0 - p2b0) + (b1 - 1 - p2b1) - (if p2b0 + p2b1 = 0 then 1 else 0))
    (hr_hi : p - 1 - k ≤ (c0 - p2c0) + (c1 - 1 - p2c1) - (if p2c0 + p2c1 = 0 then 1 else 0))
    (hL0 : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
      ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) = 0)
    (hU1 : (((p - 1 - k) * (v - 1) + min (p - 1 - k) (c1 - 1 - p2c1) : ℕ) : ℤ) -
      ((k * (w - 1) + (k - min k (b0 - p2b0)) : ℕ) : ℤ) = 1) :
    (2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∧
    2 ≤ p - 1 - k ∧ min (p - 1 - k) (c1 - 1 - p2c1) = c1 - 1 := by
  set lb0 := b0 - p2b0; set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0; set lc1 := c1 - 1 - p2c1
  set r := p - 1 - k
  have hvw : v ≤ w := by clear * - hwv1; omega
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hk_le : k ≤ lb0 + lb1 := by clear * - hk_hi; omega
  have hr_le : r ≤ lc0 + lc1 := by clear * - hr_hi; omega
  have hlb0_1 : 1 ≤ lb0 := by dsimp only [lb0]; rcases hcase with h | h | h | h <;> (clear * - h hb0; omega)
  have hlc0_1 : 1 ≤ lc0 := by dsimp only [lc0]; rcases hcase with h | h | h | h <;> (clear * - h; omega)
  have hL0' : r * (v - 1) + (r - min r lc0) = k * (w - 1) + min k lb1 :=
    Int.ofNat_inj.mp (sub_eq_zero.mp hL0)
  have hU1' : r * (v - 1) + min r lc1 = k * (w - 1) + (k - min k lb0) + 1 :=
    Int.ofNat_inj.mp (by
      rw [show ((k * (w - 1) + (k - min k lb0) + 1 : ℕ) : ℤ) =
          1 + ((k * (w - 1) + (k - min k lb0) : ℕ) : ℤ) by push_cast; ring]
      exact sub_eq_iff_eq_add.mp hU1)
  have hkb1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
    have hr_p : r = p - 1 := by dsimp only [r]; clear * - hk0; omega
    rw [hk0, hr_p, zero_mul, Nat.zero_min, add_zero] at hL0'
    have : 3 * 3 ≤ (p - 1) * (v - 1) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4; omega)
    clear * - hL0' this; omega
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by clear * - h0; omega
    rw [hr0, zero_mul, Nat.zero_min, add_zero] at hU1'
    clear * - hU1'; omega
  have hdiff : (min k lb1 - (k - min k lb0)) + (min r lc1 - (r - min r lc0)) = 1 := by
    clear * - hL0' hU1' hk_le hr_le; omega
  have hc1_case : 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0 := by
    rcases hcase with h | h | h | h
    · exact h.2
    · exact absurd hwv1 h.1
    · exfalso
      have hr_lt : r < lc0 + lc1 := by
        have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
        rw [hp0] at hr_hi; simp only [↓reduceIte] at hr_hi
        dsimp only [lc0, lc1] at hr_hi ⊢; clear * - h hr_hi hc1; omega
      have hyc_1 : min r lc1 - (r - min r lc0) = 1 := by
        dsimp only [lc0, lc1] at hr_lt ⊢; clear * - h hr1 hr_lt; omega
      have hxb_0 : min k lb1 = k - min k lb0 := by clear * - hdiff hyc_1 hk_le; omega
      have hlb1_0 : lb1 = 0 ∨ k = lb0 + lb1 := by clear * - hxb_0 hlb0_1 hkb1 hk_le; omega
      have hlb1_0' : lb1 = 0 := by
        rcases hlb1_0 with h0 | hfull
        · exact h0
        · have hC1_s : r * (v - 1) + min r lc1 = r * v := by
            have hmin : min r lc1 = r := by dsimp only [lc0, lc1] at hr_lt ⊢; clear * - h hr_lt; omega
            rw [hmin]; nlinarith only [hv1]
          have hB1_s : k * (w - 1) + (k - min k lb0) + 2 * w + (w - 1) = d := by
            have h1 : k - min k lb0 = lb1 := by clear * - hfull; omega
            have h2 : lb0 + lb1 + 3 = b0 + b1 := by dsimp only [lb0, lb1]; clear * - h hb0 hb1; omega
            have h3 : lb1 + 2 = b1 := by dsimp only [lb1]; clear * - h hb1; omega
            rw [h1, hfull]; nlinarith only [hBs, h2, h3, hw1]
          have hC2_s : (c0 + c1 - 1 - r) * v + v + r * v = d + 1 := by
            have ha : (c0 + c1 - 1 - r) + 1 + r = c0 + c1 := by
              dsimp only [lc0, lc1] at hr_lt; clear * - h hr_lt hc1; omega
            nlinarith only [hCs, h, hv1, ha]
          have h2v : (c0 + c1 - 1 - r) * v = 2 * v + 2 := by
            clear * - hU1' hC1_s hB1_s hC2_s hwv1 hv4; omega
          have hmod : (c0 + c1 - 1 - r) * v % v = 0 := Nat.mul_mod_left _ _
          have hmod2 : (2 * v + 2) % v = 2 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          rw [h2v] at hmod; clear * - hmod hmod2; omega
      have hU_mul : r * v = k * v + 1 := by
        have hminC : min r lc1 = r := by dsimp only [lc0, lc1] at hr_lt ⊢; clear * - h hr_lt; omega
        have hminB : k - min k lb0 = 0 := by clear * - hk_le hlb1_0'; omega
        have hrv : r * (v - 1) + r = r * v := by nlinarith only [hv1]
        have hkw : k * (w - 1) = k * v := by rw [hwv1]; simp
        rw [hminC, hminB, add_zero, hrv, hkw] at hU1'; exact hU1'
      have hmod1 : (r * v) % v = 0 := Nat.mul_mod_left _ _
      have hmod2 : (k * v + 1) % v = 1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
      rw [hU_mul] at hmod1; clear * - hmod1 hmod2; omega
    · exfalso
      have hlb1_1 : 1 ≤ lb1 := by dsimp only [lb1]; clear * - h hB4; omega
      have hlc1_1 : 1 ≤ lc1 := by dsimp only [lc1]; clear * - h hC4; omega
      have hxb_ge : 1 ≤ min k lb1 - (k - min k lb0) ∨ k = lb0 + lb1 := by
        dsimp only [lb0, lb1] at hk_le ⊢; clear * - h hlb1_1 hkb1 hk_le; omega
      have hyc_ge : 1 ≤ min r lc1 - (r - min r lc0) ∨ r = lc0 + lc1 := by
        dsimp only [lc0, lc1] at hr_le ⊢; clear * - h hlc1_1 hr1 hr_le; omega
      rcases hxb_ge with hxb | hbf <;> rcases hyc_ge with hyc | hcf
      · clear * - hdiff hxb hyc; omega
      · have hC1_s : r * (v - 1) + min r lc1 + 2 * v = d := by
          have hmin : min r lc1 = lc1 := by clear * - hcf; omega
          have h3 : r + 2 = c0 + c1 := by dsimp only [lc0, lc1] at hcf; clear * - h hcf hc1; omega
          have h4 : lc1 + 2 = c1 := by dsimp only [lc1]; clear * - h hc1; omega
          rw [hmin]; nlinarith only [hCs, h3, h4, hv1]
        have hB2_lb : 2 * v + w + (k * (w - 1) + (k - min k lb0)) ≤ d := by
          have hbk : (q - 2) + k + 1 = b0 + b1 := by
            dsimp only [lc0, lc1] at hcf; clear * - hcf h hcard_sum hk_p hp4 hpq hc1 hb1; omega
          have h1 : (k - min k lb0) + 1 ≤ b1 := by dsimp only [lb0, lb1] at hk_le ⊢; clear * - hk_le h hb1; omega
          have h2 : (q - 2) * v + w + (k * (w - 1) + (k - min k lb0)) ≤ d := by
            have hwv' : w - 1 = v := by clear * - hwv1; omega
            rw [← hwv']; nlinarith only [hBs, hbk, h1, hw1]
          have h3 : 2 * v ≤ (q - 2) * v := Nat.mul_le_mul_right v (by clear * - hp4 hpq; omega)
          clear * - h2 h3; omega
        clear * - hU1' hC1_s hB2_lb hwv1 hv4; omega
      · have hB1_s : k * (w - 1) + min k lb1 + 2 * w = d := by
          have hmin : min k lb1 = lb1 := by clear * - hbf; omega
          have h2 : k + 2 = b0 + b1 := by dsimp only [lb0, lb1] at hbf; clear * - h hbf hb0 hb1; omega
          have h3 : lb1 + 2 = b1 := by dsimp only [lb1]; clear * - h hb1; omega
          rw [hmin]; nlinarith only [hBs, h2, h3, hw1]
        have hC2_lb : 2 * v + v + (r * (v - 1) + (r - min r lc0)) ≤ d := by
          have hcr : (q - 2) + r + 1 = c0 + c1 := by
            dsimp only [lb0, lb1] at hbf; clear * - hbf h hcard_sum hk_p hp4 hpq hc1 hb1; omega
          have hmin : min r lc0 = 1 := by dsimp only [lc0]; clear * - h hr1; omega
          have hrm : (r - 1) + 1 = r := by clear * - hr1; omega
          have h2 : (q - 2) * v + v + (r * (v - 1) + (r - min r lc0)) ≤ d := by
            rw [hmin]; nlinarith only [hCs, hcr, hv1, h, hrm]
          have h3 : 2 * v ≤ (q - 2) * v := Nat.mul_le_mul_right v (by clear * - hp4 hpq; omega)
          clear * - h2 h3; omega
        clear * - hL0' hB1_s hC2_lb hwv1 hv4; omega
      · have htot : lb0 + lb1 + lc0 + lc1 = p + q - 4 := by
          dsimp only [lb0, lb1, lc0, lc1]; clear * - h hcard_sum hb0 hb1 hc1; omega
        clear * - hbf hcf htot hk_p hp4 hpq; omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1' : r = 1 := by clear * - hlt hr1; omega
    have hk2 : 2 ≤ k := by dsimp only [r] at hr1'; clear * - hr1' hk_p hp4; omega
    have h1 : r * (v - 1) + min r lc1 ≤ v := by rw [hr1']; clear * - hv4; omega
    have h2 : 2 * v ≤ k * (w - 1) := by
      rw [show w - 1 = v by clear * - hwv1; omega]; exact Nat.mul_le_mul_right v hk2
    clear * - hU1' h1 h2 hv4; omega
  have hy_all_v : min r lc1 = c1 - 1 := by
    have hlc1_eq : lc1 = c1 - 1 := by dsimp only [lc1]; clear * - hc1_case; omega
    rw [hlc1_eq]
    by_contra hlt
    have hrc : r < c1 - 1 := by clear * - hlt; omega
    have h1 : min r lc1 = r := by rw [hlc1_eq]; exact min_eq_left (by clear * - hrc; omega)
    have hyc_ge2 : 2 ≤ min r lc1 - (r - min r lc0) ∨ lc0 = 1 := by
      clear * - h1 hr2 hlc0_1; omega
    rcases hyc_ge2 with hge2 | hlc01
    · clear * - hdiff hge2 hk_le; omega
    · have hxb_0 : min k lb1 = k - min k lb0 := by clear * - hdiff h1 hlc01 hr2 hk_le; omega
      have hlb_or : lb1 = 0 ∨ k = lb0 + lb1 := by clear * - hxb_0 hlb0_1 hkb1 hk_le; omega
      rcases hlb_or with hlb10 | hbf
      · have hU_mul : r * v = k * v + 1 := by
          have hminB : k - min k lb0 = 0 := by clear * - hk_le hlb10; omega
          have hrv : r * (v - 1) + r = r * v := by nlinarith only [hv1]
          have hkw : k * (w - 1) = k * v := by rw [hwv1]; simp
          rw [h1, hminB, add_zero, hrv, hkw] at hU1'; exact hU1'
        have hmod1 : (r * v) % v = 0 := Nat.mul_mod_left _ _
        have hmod2 : (k * v + 1) % v = 1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
        rw [hU_mul] at hmod1; clear * - hmod1 hmod2; omega
      · have hB1_s : k * (w - 1) + min k lb1 + 2 * w = d := by
          have hmin : min k lb1 = lb1 := by clear * - hbf; omega
          have h2 : k + 2 = b0 + b1 := by dsimp only [lb0, lb1] at hbf; clear * - hbf hc1_case hb0 hb1; omega
          have h3 : lb1 + 2 = b1 := by dsimp only [lb1]; clear * - hc1_case hb1; omega
          rw [hmin]; nlinarith only [hBs, h2, h3, hw1]
        have hC2_lb : 2 * v + v + (r * (v - 1) + (r - min r lc0)) ≤ d + 1 := by
          have hcr : (q - 2) + r + 1 = c0 + c1 := by
            dsimp only [lb0, lb1] at hbf; clear * - hbf hc1_case hcard_sum hk_p hp4 hpq hc1 hb1; omega
          have hmin : min r lc0 = 1 := by clear * - hlc01 hr2; omega
          have hrm : (r - 1) + 1 = r := by clear * - hr2; omega
          have hc02 : c0 = 2 := by dsimp only [lc0] at hlc01; clear * - hlc01 hc1_case; omega
          have h2 : (q - 2) * v + v + (r * (v - 1) + (r - min r lc0)) ≤ d + 1 := by
            rw [hmin]; nlinarith only [hCs, hcr, hv1, hc02, hrm]
          have h3 : 2 * v ≤ (q - 2) * v := Nat.mul_le_mul_right v (by clear * - hp4 hpq; omega)
          clear * - h2 h3; omega
        clear * - hL0' hB1_s hC2_lb hwv1 hv4; omega
  exact ⟨hc1_case, hr2, hy_all_v⟩

/-- Helper 3b for `R2-B`: closes the tie case `w = v + 1, L(k) = 0, U(k) = 1`
    via `solve_2edge_of_tie_t` and `multiTree_edge_tt_of_const_left`. -/

private lemma r2_b_tie_wv1 {d p q s w v b0 b1 c0 c1 p2b0 p2b1 p2c0 p2c1 k : ℕ}
    {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB4 : 4 ≤ b0 + b1) (hC4 : 4 ≤ c0 + c1) (hcard_sum : b0 + b1 + c0 + c1 = p + q)
    (hBs : b0 * (w - 1) + b1 * w = d) (hCs : c0 * (v - 1) + c1 * v = d)
    (hv4 : 4 ≤ v) (hwv1 : w = v + 1) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (_hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1))
    (hk_p : k ≤ p - 1)
    (hk_hi : k ≤ (b0 - p2b0) + (b1 - 1 - p2b1) - (if p2b0 + p2b1 = 0 then 1 else 0))
    (hr_hi : p - 1 - k ≤ (c0 - p2c0) + (c1 - 1 - p2c1) - (if p2c0 + p2c1 = 0 then 1 else 0))
    (hL0 : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - p2c0)) : ℕ) : ℤ) -
      ((k * (w - 1) + min k (b1 - 1 - p2b1) : ℕ) : ℤ) = 0)
    (hU1 : (((p - 1 - k) * (v - 1) + min (p - 1 - k) (c1 - 1 - p2c1) : ℕ) : ℤ) -
      ((k * (w - 1) + (k - min k (b0 - p2b0)) : ℕ) : ℤ) = 1) :
    Realizable2 d p q s B C := by
  obtain ⟨hc1_case, hr2, hy_all_v⟩ := r2_b_tie_wv1_case1 hp4 hpq hB4 hC4 hcard_sum hBs hCs
    hv4 hwv1 hb0 hb1 _hc0 hc1 hcase hk_p hk_hi hr_hi hL0 hU1
  set lb0 := b0 - p2b0; set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0; set lc1 := c1 - 1 - p2c1
  set r := p - 1 - k
  have hvw : v ≤ w := by clear * - hwv1; omega
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hk_le : k ≤ lb0 + lb1 := by clear * - hk_hi; omega
  have hr_le : r ≤ lc0 + lc1 := by clear * - hr_hi; omega
  have hB3 : ∀ z ∈ B, 3 ≤ z := fun z hz => by
    rw [hB_eq] at hz; simp only [Multiset.mem_add, Multiset.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hvw; omega)
  have hC3 : ∀ z ∈ C, 3 ≤ z := fun z hz => by
    rw [hC_eq] at hz; simp only [Multiset.mem_add, Multiset.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  set x := k - min k lb0
  set y := c1 - 1
  have hx_le : x ≤ k := Nat.sub_le _ _
  have hy_le : y ≤ r := by rw [← hy_all_v]; exact Nat.min_le_left _ _
  set B1 := Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w
  set B2 := Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 1 - x) w
  set C1 := Multiset.replicate (r - y) (v - 1) + Multiset.replicate y v
  set A := c0 - (r - y)
  set C2 := Multiset.replicate A (v - 1)
  have hB_sp : B = w ::ₘ (B1 + B2) := by
    rw [hB_eq, replicate_split_card b1 1 w (by clear * - hb1; omega),
      replicate_split_card b0 (k - x) (w - 1) (by dsimp only [x, lb0]; clear * - hc1_case; omega),
      replicate_split_card (b1 - 1) x w (by dsimp only [x, lb0, lb1] at hk_le ⊢; clear * - hc1_case hk_le; omega)]
    simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = v ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c1 1 v (by clear * - hc1; omega),
      replicate_split_card c0 (r - y) (v - 1) (by dsimp only [y, lc0, lc1] at hr_le ⊢; clear * - hy_le hr_le hc1_case; omega)]
    simp only [C1, C2, A, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hB1s : B1.sum = k * (w - 1) + x := by
    simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (k - x) + x = k := by clear * - hx_le; omega
    nlinarith only [ha, hw1]
  have hC1s : C1.sum = r * (v - 1) + y := by
    simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (r - y) + y = r := by clear * - hy_le; omega
    nlinarith only [ha, hv1]
  have hC1_eq : C1.sum = B1.sum + (w - v) := by
    rw [hy_all_v] at hU1; rw [hB1s, hC1s]; clear * - hU1 hwv1; omega
  have hB2C2_eq : B2.sum = A * (v - 1) := by
    have h1 := congrArg Multiset.sum hB_sp; rw [hB_sum] at h1; simp at h1
    have h2 := congrArg Multiset.sum hC_sp; rw [hC_sum] at h2; simp [C2] at h2
    clear * - h1 h2 hC1_eq hwv1; omega
  have hB2_w : w ∈ B2 := by
    have hx_lt : x ≤ lb1 := by dsimp only [x]; clear * - hk_le; omega
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp only [lb1] at hx_lt; clear * - hx_lt hc1_case hb1; omega, rfl⟩))
  have hB2_card : 2 ≤ B2.card := by
    by_contra hlt
    have hpos : 0 < B2.card := Multiset.card_pos.mpr (fun h0 => by simp [h0] at hB2_w)
    have h1 : B2.card = 1 := by clear * - hlt hpos; omega
    have hB2_eq_w : B2 = {w} := by
      rcases Multiset.card_eq_one.mp h1 with ⟨a, ha⟩
      rw [ha, Multiset.mem_singleton] at hB2_w; rwa [hB2_w]
    have hsum_w : A * (v - 1) = w := by rw [← hB2C2_eq, hB2_eq_w]; simp
    have hA2 : 2 ≤ A := by
      by_contra hA1
      have : A ≤ 1 := by clear * - hA1; omega
      have : A * (v - 1) ≤ 1 * (v - 1) := Nat.mul_le_mul_right _ this
      clear * - this hsum_w hwv1; omega
    have : 2 * (v - 1) ≤ A * (v - 1) := Nat.mul_le_mul_right _ hA2
    clear * - this hsum_w hwv1 hv4; omega
  have hA2 : 2 ≤ A := by
    have h1 : 2 * v ≤ B2.sum := by
      have := multiset_sum_ge_mul_card_comm (m := B2) (k := v) (fun z hz => by
        simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hz
        rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hwv1; omega))
      have h2 : 2 * v ≤ v * B2.card := by nlinarith only [hB2_card, hv4]
      clear * - this h2; omega
    rw [hB2C2_eq] at h1
    by_contra hlt
    have hA1 : A ≤ 1 := by clear * - hlt; omega
    have hmul : A * (v - 1) ≤ 1 * (v - 1) := Nat.mul_le_mul_right _ hA1
    clear * - h1 hmul hv4; omega
  have htt_sym := multiTree_edge_tt_of_const_left (w := v) (v := w) (b0 := v - 1) (A := A)
    (r1 := v - 1) (r2 := w) (C2 := B2)
    (by clear * - hv4; omega) hvw (by clear * - hv4 hvw; omega)
    (by clear * - hv4; omega) (by clear * - hv4; omega) hA2 hB2_card
    (fun z hz => by
      simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hz
      rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by clear * - hv4 hwv1; omega, by clear * - hwv1; omega⟩)
    hB2C2_eq
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hA2; omega, rfl⟩)))
    (Multiset.mem_add.mpr (Or.inr hB2_w))
    (fun g _ hgv1 hgw hg_mem => by
      have hsub := Nat.dvd_sub hgw hgv1
      rw [show w - (v - 1) = 2 by clear * - hwv1 hv4; omega] at hsub
      have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hsub
      have hg3 : 3 ≤ g := by
        rcases Multiset.mem_add.mp hg_mem with hc | hb
        · rw [Multiset.mem_replicate] at hc; rw [hc.2]; clear * - hv4; omega
        · exact hB3 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hb)))
      clear * - hg3 hg_le; omega)
  rcases htt_sym with ⟨t, ht1, ht_le, _, htt⟩
  have htt' : HasMultiTreeEdgeAt (B2.sum + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) :=
    edgeAt_cast (by rw [hB2C2_eq]) (edgeAt_symm htt)
  exact solve_2edge_of_tie_t (by clear * - hwv1; omega) ht1 (by clear * - ht_le hv4; omega)
    hB_sp hC_sp hB_sum hC_sum hpq_s
    (Or.inl ⟨by simp [B1, C1]; clear * - hx_le hy_le hk_p hp4; omega,
      by simp [B2, C2, A]; dsimp only [x, y, lb0, lb1, lc0, lc1] at hk_le hr_le ⊢
         clear * - hcard_sum hx_le hy_le hk_p hp4 hc1_case hr_le hk_le hb1 hc1; omega⟩)
    (by intro h0; have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hy_le hr2; omega)
    (fun z hz => by have := hB3 z hz; clear * - this; omega)
    (fun z hz => by have := hC3 z hz; clear * - this; omega)
    hC1_eq
    (Or.inr (by
      rw [show w - v = 1 by clear * - hwv1; omega]
      intro hmem
      have hle : ((1 : ℕ) ::ₘ (B1 + C1)).gcd ≤ 1 :=
        dvd_le_of_pos Nat.one_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
      have h3 : 3 ≤ ((1 : ℕ) ::ₘ (B1 + C1)).gcd := by
        rcases Multiset.mem_add.mp hmem with h | h
        · exact hB3 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        · exact hC3 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      clear * - hle h3; omega)) htt'

private lemma solve_r2_b {d p q s w v b0 b1 c0 c1 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w)
    (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hnot_a : ¬ (b0 = 1 ∧ c0 = 1 ∧ v ∣ w))
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v) :
    Realizable2 d p q s B C := by
  have hB3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
    rw [hB_eq] at hx; simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hvw; omega)
  have hnB : b0 + b1 = B.card := by have := congrArg Multiset.card hB_eq; simp at this; exact this.symm
  have hnC : c0 + c1 = C.card := by have := congrArg Multiset.card hC_eq; simp at this; exact this.symm
  have hB4' : 4 ≤ b0 + b1 := by clear * - hnB hB4; omega
  have hC4' : 4 ≤ c0 + c1 := by clear * - hnC hC4; omega
  have hcard_sum : b0 + b1 + c0 + c1 = p + q := by clear * - hnB hnC hBC_pq; omega
  have hBs : b0 * (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; rw [hB_sum] at this; simpa using this.symm
  have hCs : c0 * (v - 1) + c1 * v = d := by
    have := congrArg Multiset.sum hC_eq; rw [hC_sum] at this; simpa using this.symm
  by_cases hbc_eq : w = v ∧ b0 = c0 ∧ b1 = c1 ∧ p = q
  · rcases hbc_eq with ⟨rfl, rfl, rfl, hpq_eq⟩
    exact r2_eq_c2k hp4 hpq_eq hpq_s (by rw [hB_eq, hC_eq]) hB_sum hBC_pq hB3
  let p2b0 : ℕ := if 2 ≤ c0 then 0 else if 2 ≤ b0 then 1 else 0
  let p2b1 : ℕ := if 2 ≤ c0 then (if w = v + 1 then 1 else 0) else 1
  let p2c0 : ℕ := if 2 ≤ c0 then 1 else 0
  let p2c1 : ℕ := if 2 ≤ c0 then (if w = v + 1 then 0 else 1) else (if 2 ≤ b0 then 0 else 1)
  have hcase : (w = v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 1 ∧ p2c1 = 0) ∨
      (w ≠ v + 1 ∧ 2 ≤ c0 ∧ p2b0 = 0 ∧ p2b1 = 0 ∧ p2c0 = 1 ∧ p2c1 = 1) ∨
      (c0 = 1 ∧ 2 ≤ b0 ∧ p2b0 = 1 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 0) ∨
      (c0 = 1 ∧ b0 = 1 ∧ p2b0 = 0 ∧ p2b1 = 1 ∧ p2c0 = 0 ∧ p2c1 = 1) := by
    dsimp only [p2b0, p2b1, p2c0, p2c1]
    by_cases hc02 : 2 ≤ c0
    · by_cases hwv1 : w = v + 1
      · exact Or.inl ⟨hwv1, hc02, by simp [hc02, hwv1]⟩
      · exact Or.inr (Or.inl ⟨hwv1, hc02, by simp [hc02, hwv1]⟩)
    · have hc01 : c0 = 1 := by clear * - hc0 hc02; omega
      by_cases hb02 : 2 ≤ b0
      · exact Or.inr (Or.inr (Or.inl ⟨hc01, hb02, by simp [hc02, hb02]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hc01, by clear * - hb0 hb02; omega, by simp [hc02, hb02]⟩))
  set lb0 := b0 - p2b0; set lb1 := b1 - 1 - p2b1
  set lc0 := c0 - p2c0; set lc1 := c1 - 1 - p2c1
  have hp2_le : p2b0 ≤ b0 ∧ p2b1 ≤ b1 - 1 ∧ p2c0 ≤ c0 ∧ p2c1 ≤ c1 - 1 := by
    rcases hcase with h | h | h | h <;> (clear * - h hb0 hb1 hc0 hc1; omega)
  have hlb0_1 : 1 ≤ lb0 := by dsimp only [lb0]; rcases hcase with h | h | h | h <;> (clear * - h hb0; omega)
  have hlc0_1 : 1 ≤ lc0 := by dsimp only [lc0]; rcases hcase with h | h | h | h <;> (clear * - h; omega)
  have hl1_1 : 1 ≤ lb1 + lc1 := by
    dsimp only [lb1, lc1]
    rcases hcase with h | h | h | h
    · clear * - h hc1; omega
    · clear * - h hb1; omega
    · clear * - h hc1; omega
    · clear * - h hB4'; omega
  have hp2_good : ∀ (a : ℕ) (S : Multiset ℕ), (∀ x ∈ S, v - 1 ≤ x) →
      (a ::ₘ ((Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
        Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v) + S)).gcd ∉
      (Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
        Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v) + S := by
    intro a S hS hmem
    set P2 := Multiset.replicate p2b0 (w - 1) + Multiset.replicate p2b1 w +
      Multiset.replicate p2c0 (v - 1) + Multiset.replicate p2c1 v
    set g := (a ::ₘ (P2 + S)).gcd
    have hg_ge : v - 1 ≤ g := by
      rcases Multiset.mem_add.mp hmem with hp | hs
      · simp only [P2, Multiset.mem_add, Multiset.mem_replicate] at hp
        rcases hp with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> (rw [h]; try (clear * - hv4 hvw; omega))
      · exact hS g hs
    rcases hcase with h | h | h | h
    · have h1 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))))))
      have h2 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))))
      have hsub := Nat.dvd_sub h1 h2
      rw [show w - (v - 1) = 2 by clear * - h hv4; omega] at hsub
      have := Nat.le_of_dvd (by decide) hsub; clear * - this hg_ge hv4; omega
    · have h1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))))
      have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))
      have hsub := Nat.dvd_sub h2 h1
      rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
      have := Nat.le_of_dvd Nat.one_pos hsub; clear * - this hg_ge hv4; omega
    · have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))))))
      have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))))))
      have hsub := Nat.dvd_sub h2 h1
      rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at hsub
      have := Nat.le_of_dvd Nat.one_pos hsub; clear * - this hg_ge hv4; omega
    · have h1 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))))))
      have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h; omega, rfl⟩))))))
      have hg_le : g ≤ v := dvd_le_of_pos (by clear * - hv4; omega) h2
      by_cases hgv : g = v
      · exact hnot_a ⟨h.2.1, h.1, hgv ▸ h1⟩
      · have hgv1 : g = v - 1 := by clear * - hg_ge hg_le hgv; omega
        rw [hgv1] at h2
        have hsub := Nat.dvd_sub h2 (dvd_refl _)
        rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
        have := Nat.le_of_dvd Nat.one_pos hsub; clear * - this hv4; omega
  set k_hi := min (p - 1) ((lb0 + lb1) - (if p2b0 + p2b1 = 0 then 1 else 0))
  set r_hi := min (p - 1) ((lc0 + lc1) - (if p2c0 + p2c1 = 0 then 1 else 0))
  set k_lo := p - 1 - r_hi
  have hlo_le_hi : k_lo ≤ k_hi := by
    dsimp only [k_lo, k_hi, r_hi, lb0, lb1, lc0, lc1]
    rcases hcase with h | h | h | h
    · have hb : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
      have hc : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_neg hb, if_neg hc]; clear * - h hcard_sum hp4 hpq hB4' hC4' hb0 hb1 hc0 hc1; omega
    · have hb : p2b0 + p2b1 = 0 := by clear * - h; omega
      have hc : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_pos hb, if_neg hc]; clear * - h hcard_sum hp4 hpq hB4' hC4' hb0 hb1 hc0 hc1; omega
    · have hb : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
      have hc : p2c0 + p2c1 = 0 := by clear * - h; omega
      rw [if_neg hb, if_pos hc]; clear * - h hcard_sum hp4 hpq hB4' hC4' hb0 hb1 hc0 hc1; omega
    · have hb : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
      have hc : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
      rw [if_neg hb, if_neg hc]; clear * - h hcard_sum hp4 hpq hB4' hC4' hb0 hb1 hc0 hc1; omega
  let L : ℕ → ℤ := fun k =>
    (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) lc0) : ℕ) : ℤ) -
    ((k * (w - 1) + min k lb1 : ℕ) : ℤ)
  let U : ℕ → ℤ := fun k =>
    (((p - 1 - k) * (v - 1) + min (p - 1 - k) lc1 : ℕ) : ℤ) -
    ((k * (w - 1) + (k - min k lb0) : ℕ) : ℤ)
  have hP_hi : L k_hi ≤ (w : ℤ) - 2 := by
    rcases hcase with h | h | h | h
    · exact r2_b_P_hi_12 hp4 hpq hB4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc0 hc1 (Or.inl h)
    · exact r2_b_P_hi_12 hp4 hpq hB4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc0 hc1 (Or.inr h)
    · exact r2_b_P_hi_34 hp4 hpq hB4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc1 (Or.inl h)
    · exact r2_b_P_hi_34 hp4 hpq hB4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc1 (Or.inr h)
  have hQ_lo : -((v : ℤ) - 2) ≤ U k_lo :=
    r2_b_Q_lo hp4 hpq hB4' hC4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc0 hc1 hbc_eq hcase
  by_cases hnojump : ∀ k, k_lo ≤ k → k < k_hi → ¬ (L k ≤ (w : ℤ) - 2) → -((v : ℤ) - 2) ≤ U (k + 1)
  · rcases helly_1d_2x2 hlo_le_hi (fun k => L k ≤ (w : ℤ) - 2) (fun k => -((v : ℤ) - 2) ≤ U k)
      hP_hi hQ_lo hnojump with ⟨k, hk_lo, hk_hi, hLk, hUk⟩
    set r := p - 1 - k
    have hk_p : k ≤ p - 1 := by dsimp only [k_hi] at hk_hi; clear * - hk_hi; omega
    have hk_hi' : k ≤ lb0 + lb1 - (if p2b0 + p2b1 = 0 then 1 else 0) := by
      dsimp only [k_hi] at hk_hi; clear * - hk_hi; omega
    have hr_hi' : r ≤ lc0 + lc1 - (if p2c0 + p2c1 = 0 then 1 else 0) := by
      dsimp only [r, k_lo, r_hi] at hk_lo ⊢; clear * - hk_lo; omega
    have hk_le : k ≤ lb0 + lb1 := by clear * - hk_hi'; omega
    have hr_le : r ≤ lc0 + lc1 := by clear * - hr_hi'; omega
    have hB2_c : 1 ≤ b0 + (b1 - 1) - k := by
      dsimp only [lb0, lb1] at hk_hi'
      rcases hcase with h | h | h | h
      · have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hk_hi'; clear * - h hk_hi' hb0 hb1; omega
      · have hp0 : p2b0 + p2b1 = 0 := by clear * - h; omega
        rw [if_pos hp0] at hk_hi'; clear * - h hk_hi' hb0 hb1; omega
      · have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hk_hi'; clear * - h hk_hi' hb0 hb1; omega
      · have hp0 : p2b0 + p2b1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hk_hi'; clear * - h hk_hi' hb0 hb1; omega
    have hC2_c : 1 ≤ c0 + (c1 - 1) - r := by
      dsimp only [lc0, lc1] at hr_hi'
      rcases hcase with h | h | h | h
      · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hr_hi'; clear * - h hr_hi' hc0 hc1; omega
      · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hr_hi'; clear * - h hr_hi' hc0 hc1; omega
      · have hp0 : p2c0 + p2c1 = 0 := by clear * - h; omega
        rw [if_pos hp0] at hr_hi'; clear * - h hr_hi' hc0 hc1; omega
      · have hp0 : p2c0 + p2c1 ≠ 0 := by clear * - h; omega
        rw [if_neg hp0] at hr_hi'; clear * - h hr_hi' hc0 hc1; omega
    by_cases hvd : ∃ Δ : ℤ, L k ≤ Δ ∧ Δ ≤ U k ∧ ValidDelta w v Δ
    · exact r2_b_valid_delta_close hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hB_eq hC_eq
        hp2_le hb1 hc1 hlb0_1 hlc0_1 hl1_1 hB2_c hC2_c hk_le hr_le hk_p hp2_good hvd
    have hLU_le : L k ≤ U k := by dsimp [L, U]; clear * - hk_le hr_le; omega
    have hnot_eq0 : ¬ (L k = 0 ∧ U k = 0) := by
      rintro ⟨hL0, hU0⟩
      by_cases hk0 : k = 0
      · dsimp [L] at hL0; rw [hk0] at hL0; simp at hL0
        have : 3 * 3 ≤ (p - 1) * (v - 1) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4; omega)
        clear * - hL0 this; omega
      by_cases hr0 : r = 0
      · dsimp [U] at hU0
        have hkp : k = p - 1 := by dsimp only [r] at hr0; clear * - hr0 hk_p; omega
        rw [hkp, Nat.sub_self] at hU0; simp at hU0
        have : 3 * 3 ≤ (p - 1) * (w - 1) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4 hvw; omega)
        clear * - hU0 this; omega
      exact r2_b_not_LU_eq hp4 hpq hB4' hC4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc0 hc1 hcase
        (by clear * - hk0; omega) (by dsimp only [r] at hr0; clear * - hr0; omega) hk_hi' hr_hi'
        (by dsimp only [L, U, lb0, lb1, lc0, lc1] at hL0 hU0; exact hL0.trans hU0.symm)
        (by dsimp only [U, lb0, lb1, lc0, lc1] at hU0; rw [hU0]; clear * - hvw; omega)
    have htie_cases : (L k = (w : ℤ) - (v : ℤ) ∧ U k = (w : ℤ) - (v : ℤ) ∧ v < w) ∨
        (w = v + 1 ∧ L k = 0 ∧ U k = 1) := by
      have h0_in : ∀ Δ : ℤ, L k ≤ Δ → Δ ≤ U k → -((v : ℤ) - 2) ≤ Δ → Δ ≤ (w : ℤ) - 2 →
          Δ = 0 ∨ Δ = (w : ℤ) - (v : ℤ) := by
        intro Δ h1 h2 h3 h4
        by_contra hne; push Not at hne
        exact hvd ⟨Δ, h1, h2, h3, h4, hne.1, hne.2⟩
      have hA := h0_in (max (L k) (-((v : ℤ) - 2))) (le_max_left _ _)
        (max_le hLU_le hUk) (le_max_right _ _) (max_le hLk (by clear * - hv4 hvw; omega))
      have hB := h0_in (min (U k) ((w : ℤ) - 2)) (le_min hLU_le hLk)
        (min_le_left _ _) (le_min hUk (by clear * - hv4 hvw; omega)) (min_le_right _ _)
      have h1_in : L k ≤ 1 → 1 ≤ U k → w = v + 1 := fun h1 h2 => by
        rcases h0_in 1 h1 h2 (by clear * - hv4; omega) (by clear * - hv4 hvw; omega) with h | h <;>
          (clear * - h; omega)
      by_cases h1 : L k ≤ 1 ∧ 1 ≤ U k
      · have hwv1 := h1_in h1.1 h1.2
        clear * - hA hB hLk hUk hLU_le hnot_eq0 hwv1 hv4; omega
      · clear * - hA hB hLk hUk hLU_le hnot_eq0 h1 hv4 hvw; omega
    rcases htie_cases with ⟨hLwv, hUwv, hv_lt⟩ | ⟨hwv1, hL0, hU1⟩
    · have hk0 : k = 0 := by
        by_contra hne
        have hr1 : 1 ≤ p - 1 - k := by
          by_contra h0
          have hkp : k = p - 1 := by clear * - h0 hk_p; omega
          dsimp [U] at hUwv; rw [hkp, Nat.sub_self] at hUwv
          simp only [Nat.cast_zero, zero_mul, Nat.zero_min, add_zero, zero_sub] at hUwv
          have hge : (0 : ℤ) ≤ ↑(p - 1) * ↑(w - 1) + ↑(p - 1 - min (p - 1) lb0) := by positivity
          have hvltZ : (v : ℤ) < (w : ℤ) := Int.ofNat_lt.mpr hv_lt
          linarith only [hUwv, hge, hvltZ]
        exact r2_b_not_LU_eq hp4 hpq hB4' hC4' hcard_sum hBs hCs hv4 hvw hb0 hb1 hc0 hc1 hcase
          (by clear * - hne; omega) hr1 hk_hi' hr_hi'
          (by dsimp only [L, U, lb0, lb1, lc0, lc1] at hLwv hUwv; exact hLwv.trans hUwv.symm)
          (by dsimp only [U, lb0, lb1, lc0, lc1] at hUwv; rw [hUwv])
      have hr_eq : r = p - 1 := by dsimp only [r]; clear * - hk0; omega
      have hlc1_0 : lc1 = 0 := by
        have hyc_eq : r - min r lc0 = min r lc1 := by
          dsimp only [L, U] at hLwv hUwv; rw [hk0] at hLwv hUwv; simp only [Nat.sub_zero, zero_mul] at hLwv hUwv
          dsimp only [r]; rw [hk0, Nat.sub_zero]; clear * - hLwv hUwv; omega
        have hr_not_full : r < lc0 + lc1 := by
          by_contra hge
          have hrf : r = lc0 + lc1 := by clear * - hge hr_le; omega
          have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
          have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
          have hB_ge : 3 * (w - 1) + w ≤ d := by
            have h1 : (b0 + b1 - 1) * (w - 1) + w ≤ d := by
              have hb : (b0 + b1 - 1) + 1 = b0 + b1 := by clear * - hB4'; omega
              nlinarith only [hBs, hw1, hb, hb1]
            have h2 : 3 * (w - 1) ≤ (b0 + b1 - 1) * (w - 1) :=
              Nat.mul_le_mul_right _ (by clear * - hB4'; omega)
            clear * - h1 h2; omega
          have hC_s : d ≤ r * (v - 1) + min r lc1 + 3 * v := by
            have hmin : min r lc1 = lc1 := by clear * - hrf; omega
            rw [hmin]
            rcases hcase with h | h | h | h
            · have h1 : r + 2 = c0 + c1 := by dsimp only [lc0, lc1] at hrf; clear * - hrf h hc0 hc1; omega
              have h2 : lc1 + 1 = c1 := by dsimp only [lc1]; clear * - h hc1; omega
              nlinarith only [hCs, h1, h2, hv1]
            · have h1 : r + 3 = c0 + c1 := by dsimp only [lc0, lc1] at hrf; clear * - hrf h hc0 hc1; omega
              have h2 : lc1 + 2 = c1 := by dsimp only [lc1]; clear * - h hc1; omega
              nlinarith only [hCs, h1, h2, hv1]
            · have h1 : r + 1 = c0 + c1 := by dsimp only [lc0, lc1] at hrf; clear * - hrf h hc0 hc1; omega
              have h2 : lc1 + 1 = c1 := by dsimp only [lc1]; clear * - h hc1; omega
              nlinarith only [hCs, h1, h2, hv1]
            · have h1 : r + 2 = c0 + c1 := by dsimp only [lc0, lc1] at hrf; clear * - hrf h hc0 hc1; omega
              have h2 : lc1 + 2 = c1 := by dsimp only [lc1]; clear * - h hc1; omega
              nlinarith only [hCs, h1, h2, hv1]
          dsimp only [U] at hUwv; rw [hk0] at hUwv; simp only [Nat.sub_zero, zero_mul] at hUwv
          rw [hr_eq] at hC_s; clear * - hUwv hB_ge hC_s hv4 hv_lt; omega
        clear * - hyc_eq hlc0_1 hr_eq hp4 hr_not_full; omega
      have hwtie : (p - 1) * (v - 1) = w - v := by
        dsimp [U] at hUwv; rw [hk0, hlc1_0] at hUwv; simp at hUwv
        clear * - hUwv hv_lt; omega
      have hp_c0 : p ≤ c0 := by
        dsimp only [lc0, lc1] at hr_le hlc1_0
        rcases hcase with h | h | h | h
        · clear * - h hlc1_0 hc1; omega
        · clear * - h hr_le hlc1_0 hr_eq; omega
        · clear * - h hlc1_0 hc1; omega
        · clear * - h hC4' hlc1_0; omega
      exact r2_b_c4_k0_tie hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hb0 hb1 hc1 hB_eq hC_eq hp_c0 hwtie
    · exact r2_b_tie_wv1 hp4 hpq hpq_s hB_sum hC_sum hB4' hC4' hcard_sum hBs hCs
        hv4 hwv1 hb0 hb1 hc0 hc1 hB_eq hC_eq hcase hk_p hk_hi' hr_hi' hL0 hU1
  · push Not at hnojump
    rcases hnojump with ⟨k, hk_lo, hk_lt, hLk_gt, hUk1_lt⟩
    have hstep : L k - U (k + 1) ≤ (w : ℤ) - 1 + ((v : ℤ) - 1) := by
      dsimp only [L, U]
      set r := p - 1 - k
      have hk_lt_p : k < p - 1 := by dsimp only [k_hi] at hk_lt; clear * - hk_lt; omega
      have hr_eq : p - 1 - (k + 1) = r - 1 := by clear * - hk_lt_p; omega
      have hr1 : 1 ≤ r := by clear * - hk_lt_p; omega
      have h1 : (k + 1) - min (k + 1) lb0 ≤ min k lb1 := by
        have : k + 1 ≤ lb0 + lb1 := by dsimp only [k_hi] at hk_lt; clear * - hk_lt; omega
        clear * - this hlb0_1; omega
      have h2 : r - min r lc0 ≤ min (r - 1) lc1 := by
        have : r ≤ lc0 + lc1 := by dsimp only [r, k_lo, r_hi] at hk_lo ⊢; clear * - hk_lo; omega
        clear * - this hlc0_1 hr1; omega
      have h3 : (r - 1) * (v - 1) + (v - 1) = r * (v - 1) := by
        have : (r - 1) + 1 = r := by clear * - hr1; omega
        calc (r - 1) * (v - 1) + (v - 1) = ((r - 1) + 1) * (v - 1) := by ring
          _ = r * (v - 1) := by rw [this]
      have h4 : (k + 1) * (w - 1) = k * (w - 1) + (w - 1) := by ring
      rw [hr_eq]; clear * - h1 h2 h3 h4 hv4 hvw; omega
    have hLk_eq : L k = (w : ℤ) - 1 := by clear * - hLk_gt hUk1_lt hstep; omega
    exact r2_b_c4_jump hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hc0 hc1 hnot_a
      hB_eq hC_eq hcase hk_lt (by
        change p - 1 - k ≤ r_hi
        have hle : r_hi ≤ p - 1 := Nat.min_le_left _ _
        dsimp only [k_lo] at hk_lo
        generalize r_hi = R at hk_lo hle ⊢
        clear * - hk_lo hle; omega) hLk_eq

/-- Module 2: Complete closed-form proof for rigid 2-value interval `R2`
    (`B ⊆ {w - 1, w}`, `C ⊆ {v - 1, v}`, neither `Bp` nor `Cp` constant, i.e., `b1 ≥ 2, c1 ≥ 2`). -/

private lemma solve_R2 {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w)
    (hB_r2 : ∀ x ∈ B, x = w - 1 ∨ x = w) (hC_r2 : ∀ y ∈ C, y = v - 1 ∨ y = v)
    (hw_Bp : w ∈ B.erase w) (hv_Cp : v ∈ C.erase v) :
    Realizable2 d p q s B C := by
  set b0 := B.count (w - 1)
  set b1 := B.count w
  set c0 := C.count (v - 1)
  set c1 := C.count v
  have hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : x = w - 1
    · subst x; have hne : w ≠ w - 1 := by clear * - hv4 hvw; omega
      simp [b0, hne]
    · by_cases h2 : x = w
      · subst x; have hne : w - 1 ≠ w := by clear * - hv4 hvw; omega
        simp [b1, hne]
      · have hx : x ∉ B := fun hm => by rcases hB_r2 x hm with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hx, Ne.symm h1, Ne.symm h2]
  have hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v := by
    ext y
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : y = v - 1
    · subst y; have hne : v ≠ v - 1 := by clear * - hv4; omega
      simp [c0, hne]
    · by_cases h2 : y = v
      · subst y; have hne : v - 1 ≠ v := by clear * - hv4; omega
        simp [c1, hne]
      · have hy : y ∉ C := fun hm => by rcases hC_r2 y hm with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hy, Ne.symm h1, Ne.symm h2]
  have hb0 : 1 ≤ b0 := by
    by_contra h0; have hb00 : b0 = 0 := by clear * - h0; omega
    have hwdvd : w ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hB_eq, hb00] at hx; simp only [Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at hx
      rw [hx.2])
    rw [hB_gcd] at hwdvd; have := Nat.le_of_dvd Nat.one_pos hwdvd; clear * - this hv4 hvw; omega
  have hc0 : 1 ≤ c0 := by
    by_contra h0; have hc00 : c0 = 0 := by clear * - h0; omega
    have hvdvd : v ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rw [hC_eq, hc00] at hy; simp only [Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at hy
      rw [hy.2])
    rw [hC_gcd] at hvdvd; have := Nat.le_of_dvd Nat.one_pos hvdvd; clear * - this hv4; omega
  have hb1 : 2 ≤ b1 := by
    have h1 : 1 ≤ (B.erase w).count w := Multiset.count_pos.mpr hw_Bp
    have h2 : (B.erase w).count w = b1 - 1 := Multiset.count_erase_self w B
    clear * - h1 h2; omega
  have hc1 : 2 ≤ c1 := by
    have h1 : 1 ≤ (C.erase v).count v := Multiset.count_pos.mpr hv_Cp
    have h2 : (C.erase v).count v = c1 - 1 := Multiset.count_erase_self v C
    clear * - h1 h2; omega
  by_cases ha : b0 = 1 ∧ c0 = 1 ∧ v ∣ w
  · rcases ha with ⟨hb01, hc01, ⟨t, ht⟩⟩
    rw [hb01, Multiset.replicate_one, Multiset.singleton_add] at hB_eq
    rw [hc01, Multiset.replicate_one, Multiset.singleton_add] at hC_eq
    have ht1 : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by clear * - h0; omega
      rw [ht0, mul_zero] at ht; clear * - ht hv4 hvw; omega
    by_cases ht_eq1 : t = 1
    · have hwv : w = v := by rw [ht, ht_eq1, mul_one]
      rw [hwv] at hB_eq
      exact solve_r2_a_t1 hp4 hpq hpq_s hB_sum hC_sum hB4 hBC_pq hv4 hB_eq hC_eq
    · exact solve_r2_a_tge2 hp4 hpq hpq_s hB_sum hC_sum hB4 hBC_pq hv4
        (show 2 ≤ t by clear * - ht1 ht_eq1; omega) (show w = t * v by rw [ht, mul_comm]) hB_eq hC_eq
  · exact solve_r2_b hp4 hpq hpq_s hB_sum hC_sum hB4 hC4 hBC_pq hv4 hvw
      hb0 hb1 hc0 hc1 ha hB_eq hC_eq

private lemma proof_H1 :
    root_H1 := by
  intro d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hcase
  change Realizable2 d p q s B C
  rcases hcase with ⟨⟨b0, hb0⟩, ⟨c0, hc0⟩⟩ | ⟨hB_r2, hC_r2, hw_in, hv_in⟩
  · exact solve_both_const hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd hB4 hC4 hBC_pq
      hB3 hC3 hwB hwmax hvC hvmax hv4 hvw hm1 hb0 hc0
  · exact solve_R2 hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd hB4 hC4 hBC_pq
      hv4 hvw hB_r2 hC_r2 hw_in hv_in

private lemma solve_2edge_of_validDelta_gen {d p q s gw gv : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hgv4 : 4 ≤ gv) (hgvw : gv ≤ gw)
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
  have hw1_lt : w1 < gw := by dsimp [w1]; split_ifs with hlt <;> (clear * - hDhi hgv4 hgvw hlt; omega)
  have hv1_lt : v1 < gv := by dsimp [v1]; split_ifs with hlt <;> (clear * - hDlo hgv4 hgvw hlt; omega)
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

/-- SB-2 evaluator: given `x` with `k - min k (b0 - 1) ≤ x ≤ min k (b1 - 2)`,
    valid `Δ = (p - 1 - k)*(v - 1) - (k*(w - 1) + x)`, and no `v - 1` obstruction in `T1`,
    closes `Realizable2 d p q s B C`. -/

private lemma sb2_eval_ok {d p q s w v b0 b1 c0 k x : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hk_p : k ≤ p - 1) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hx_lo : k - min k (b0 - 1) ≤ x) (hx_hi : x ≤ min k (b1 - 2))
    (hvd : ValidDelta w v ((((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + x : ℕ) : ℤ)))
    (hno_obs : (k = 0 ∨ p - 1 - k = 0) ∨ (1 ≤ x ∧ x < k) ∨
      (x = 0 ∧ ¬ (v - 1 ∣ w - 1)) ∨ (x = k ∧ ¬ (v - 1 ∣ w))) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hvw; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hkx_le : k - x ≤ b0 - 1 := by clear * - hx_lo; omega
  have hx_le_b1 : x ≤ b1 - 2 := by clear * - hx_hi; omega
  have hx_le_k : x ≤ k := by clear * - hx_hi; omega
  set B1 := Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w
  set B2 := Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 1 - x) w
  set C1 := Multiset.replicate r (v - 1)
  set C2 := Multiset.replicate (c0 - r) (v - 1)
  have hB_sp : B = w ::ₘ (B1 + B2) := by
    rw [hB_eq, replicate_split_card b0 (k - x) (w - 1) (by clear * - hkx_le hb0; omega),
      replicate_split_card b1 1 w (by clear * - hb1; omega),
      replicate_split_card (b1 - 1) x w (by clear * - hx_le_b1 hb1; omega)]
    simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = v ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c0 r (v - 1) (by clear * - hr_c0; omega)]
  have hB1_s : B1.sum = k * (w - 1) + x := by
    simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (k - x) + x = k := by clear * - hx_le_k; omega
    have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
    nlinarith only [ha, hw1]
  have hC1_s : C1.sum = r * (v - 1) := by simp [C1]
  have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
      ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉
        B2 + C2 := by
    right; right; intro hmem
    set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
    have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hkx_le hb0; omega, rfl⟩))))))
    have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hx_le_b1 hb1; omega, rfl⟩))))))
    have hsub : g ∣ w - (w - 1) := Nat.dvd_sub h2 h1
    rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at hsub
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
    rcases Multiset.mem_add.mp hmem with h | h
    · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      clear * - hg1 this; omega
    · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      clear * - hg1 this; omega
  have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
      ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
    rcases hno_obs with (hk0 | hr0) | ⟨hx1, hxk⟩ | ⟨hx0, hnd⟩ | ⟨hxk, hnd⟩
    · left; have : x = 0 := by clear * - hx_le_k hk0; omega
      simp [B1, hk0, this]
    · right; left; simp [C1, r, hr0]
    · right; right; intro hmem
      set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
      have h1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hxk; omega, rfl⟩))))))
      have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hx1; omega, rfl⟩))))))
      have hsub : g ∣ w - (w - 1) := Nat.dvd_sub h2 h1
      rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at hsub
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
      · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
    · by_cases hk0 : k = 0
      · left; simp [B1, hk0, hx0]
      · by_cases hr0 : r = 0
        · right; left; simp [C1, hr0]
        · right; right; intro hmem
          set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_replicate.mpr ⟨hr0, rfl⟩))))
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hk0 hx0; omega, rfl⟩))))))
          have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
          have hg_ge : v - 1 ≤ g := by
            rcases Multiset.mem_add.mp hmem with h | h
            · simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at h
              rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [hEq]; clear * - hv4 hvw; omega)
            · simp only [C1, Multiset.mem_replicate] at h; rw [h.2]
          have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw1; exact hnd hgw1
    · by_cases hk0 : k = 0
      · left; simp [B1, hk0, hxk]
      · by_cases hr0 : r = 0
        · right; left; simp [C1, hr0]
        · right; right; intro hmem
          set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_replicate.mpr ⟨hr0, rfl⟩))))
          have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hk0 hxk; omega, rfl⟩))))))
          have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
          have hg_ge : v - 1 ≤ g := by
            rcases Multiset.mem_add.mp hmem with h | h
            · simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at h
              rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [hEq]; clear * - hv4 hvw; omega)
            · simp only [C1, Multiset.mem_replicate] at h; rw [h.2]
          have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw; exact hnd hgw
  have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
    left
    have hB_c : B.card = b0 + b1 := by rw [hB_eq]; simp
    have hC_c : C.card = c0 + 1 := by rw [hC_eq]; simp
    exact ⟨by simp only [B1, C1, Multiset.card_add, Multiset.card_replicate]; dsimp [r]; clear * - hk_p hx_le_k hp4; omega,
      by simp only [B2, C2, Multiset.card_add, Multiset.card_replicate]
         dsimp [r]; clear * - hBC_pq hB_c hC_c hk_p hr_c0 hkx_le hx_le_b1 hx_le_k hb0 hb1 hp4; omega⟩
  exact solve_2edge_of_validDelta_gen hv4 hvw hB_sp hC_sp hB_sum hC_sum hpq_s hcards
    hB_ge2 hC_ge2 (by rw [hB1_s, hC1_s]; exact hvd) hT1_ok hT2_ok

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

/-- SB-2 ValidDelta closure: ANY `Δ ∈ [L(k), U(k)]` with `ValidDelta w v Δ` succeeds
    (using neighbor shift `x = 0 → 1` or `x = k → k - 1` when `v - 1` divides `w - 1` or `w`). -/

private lemma sb2_vd_close {d p q s w v b0 b1 c0 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hk_p : k ≤ p - 1) (_hk_le : k ≤ (b0 - 1) + (b1 - 2)) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hΔ : ∃ Δ : ℤ,
      (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k (b1 - 2) : ℕ) : ℤ) ≤ Δ ∧
      Δ ≤ (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + (k - min k (b0 - 1)) : ℕ) : ℤ) ∧
      ValidDelta w v Δ) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  have hBs : b0 * (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  rcases hΔ with ⟨Δ, hL, hU, hvd⟩
  rcases hvd with ⟨hvd_lo, hvd_hi, hvd_ne0, hvd_nediff⟩
  set x := Int.toNat ((((r * (v - 1) : ℕ) : ℤ) - Δ) - ((k * (w - 1) : ℕ) : ℤ))
  have hx_lo : k - min k (b0 - 1) ≤ x := by dsimp [x]; clear * - hU; omega
  have hx_hi : x ≤ min k (b1 - 2) := by dsimp [x]; clear * - hL; omega
  have hΔ_eq : (((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + x : ℕ) : ℤ)) = Δ := by
    dsimp [x]; clear * - hL hU; omega
  have hvd_x : ValidDelta w v ((((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + x : ℕ) : ℤ))) := by
    rw [hΔ_eq]; exact ⟨hvd_lo, hvd_hi, hvd_ne0, hvd_nediff⟩
  by_cases hkr0 : k = 0 ∨ r = 0
  · exact sb2_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
      hk_p hr_c0 hx_lo hx_hi hvd_x (Or.inl hkr0)
  · push Not at hkr0; rcases hkr0 with ⟨hk0, hr0⟩
    by_cases hx0 : x = 0
    · by_cases hdvd : v - 1 ∣ w - 1
      · have hb1_3 : 3 ≤ b1 := by
          by_contra hlt
          have hb12 : b1 = 2 := by clear * - hlt hb1; omega
          have h1 : d % (v - 1) = 2 := by
            have hd_eq : d = (b0 + 2) * (w - 1) + 2 := by nlinarith only [hBs, hb12, hw1]
            rcases hdvd with ⟨t, ht⟩
            rw [hd_eq, ht, show (b0 + 2) * ((v - 1) * t) = ((b0 + 2) * t) * (v - 1) by ring,
              Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          have h2 : d % (v - 1) = 1 := by
            have hd_eq : d = (c0 + 1) * (v - 1) + 1 := by nlinarith only [hCs, hv1]
            rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          clear * - h1 h2; omega
        have hΔ_dvd : ((v - 1 : ℕ) : ℤ) ∣ Δ := by
          rcases hdvd with ⟨t, ht⟩
          rw [← hΔ_eq, hx0, add_zero, ht]
          refine ⟨(r : ℤ) - (k : ℤ) * (t : ℤ), ?_⟩
          push_cast; ring
        have hΔ_ge : ((v - 1 : ℕ) : ℤ) ≤ Δ := by
          rcases hΔ_dvd with ⟨m, hm⟩
          have hpos : 0 < m := by
            by_contra hle; push Not at hle
            have hm0 : m ≤ -1 := by
              by_contra h0; have : m = 0 := by clear * - hle h0; omega
              rw [this, mul_zero] at hm; exact hvd_ne0 hm
            have : Δ ≤ -((v - 1 : ℕ) : ℤ) := by nlinarith only [hm, hm0, hv4]
            clear * - this hvd_lo hv4; omega
          nlinarith only [hm, hpos, hv4]
        have hnot_wv : Δ - 1 ≠ (w : ℤ) - (v : ℤ) := by
          intro heq
          rcases hdvd with ⟨t, ht⟩
          have hwv_dvd : ((v - 1 : ℕ) : ℤ) ∣ (w : ℤ) - (v : ℤ) := by
            refine ⟨(t : ℤ) - 1, ?_⟩
            have : (w : ℤ) - (v : ℤ) = ((w - 1 : ℕ) : ℤ) - ((v - 1 : ℕ) : ℤ) := by
              clear * - hv4 hvw; omega
            rw [this, ht]; push_cast; ring
          have h1dvd : ((v - 1 : ℕ) : ℤ) ∣ 1 := by
            have := dvd_sub hΔ_dvd (heq ▸ hwv_dvd)
            rwa [show Δ - (Δ - 1) = 1 by ring] at this
          have := Int.le_of_dvd (by decide) h1dvd; clear * - this hv4; omega
        have hvd1 : ValidDelta w v ((((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + 1 : ℕ) : ℤ))) := by
          have heq1 : (((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + 1 : ℕ) : ℤ)) = Δ - 1 := by
            rw [← hΔ_eq, hx0]; push_cast; ring
          rw [heq1]
          exact ⟨by clear * - hΔ_ge hv4; omega, by clear * - hvd_hi; omega,
            by clear * - hΔ_ge hv4; omega, hnot_wv⟩
        refine sb2_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
          hk_p hr_c0 (by clear * - hx_lo hx0; omega) (by clear * - hk0 hb1_3; omega) hvd1 ?_
        by_cases hk1 : k = 1
        · right; right; right; refine ⟨hk1.symm, fun hdw => ?_⟩
          have h1 := Nat.dvd_sub hdw hdvd
          rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at h1
          have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hv4; omega
        · right; left; clear * - hk0 hk1; omega
      · exact sb2_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
          hk_p hr_c0 hx_lo hx_hi hvd_x (Or.inr (Or.inr (Or.inl ⟨hx0, hdvd⟩)))
    · by_cases hxk : x = k
      · by_cases hdvd : v - 1 ∣ w
        · have hb0_2 : 2 ≤ b0 := by
            by_contra hlt
            have hb01 : b0 = 1 := by clear * - hlt hb0; omega
            have h1 : d % (v - 1) = v - 2 := by
              have hd_eq : d + 1 = (b1 + 1) * w := by nlinarith only [hBs, hb01, hw1]
              rcases hdvd with ⟨t, ht⟩
              have ht1 : 1 ≤ t := by
                by_contra h0; have : t = 0 := by clear * - h0; omega
                rw [this, mul_zero] at ht; clear * - ht hv4 hvw; omega
              have hmul : 1 ≤ (b1 + 1) * t := Nat.mul_pos (Nat.succ_pos _) (by clear * - ht1; omega)
              have hd_eq2 : d = ((b1 + 1) * t - 1) * (v - 1) + (v - 2) := by
                have ha : ((b1 + 1) * t - 1) + 1 = (b1 + 1) * t := by clear * - hmul; omega
                have hb : (v - 2) + 1 = v - 1 := by clear * - hv4; omega
                have hc : (b1 + 1) * w = ((b1 + 1) * t) * (v - 1) := by rw [ht]; ring
                nlinarith only [hd_eq, ha, hb, hc]
              rw [hd_eq2, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt (by clear * - hv4; omega)]
            have h2 : d % (v - 1) = 1 := by
              have hd_eq : d = (c0 + 1) * (v - 1) + 1 := by nlinarith only [hCs, hv1]
              rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt (by clear * - hv4; omega)]
            clear * - h1 h2 hv4; omega
          have hΔ_dvd : ((v - 1 : ℕ) : ℤ) ∣ Δ := by
            rcases hdvd with ⟨t, ht⟩
            rw [← hΔ_eq, hxk]
            have hkw : k * (w - 1) + k = k * w := by nlinarith only [hw1]
            rw [hkw, ht]
            refine ⟨(r : ℤ) - (k : ℤ) * (t : ℤ), ?_⟩
            push_cast; ring
          have hΔ_ge : ((v - 1 : ℕ) : ℤ) ≤ Δ := by
            rcases hΔ_dvd with ⟨m, hm⟩
            have hpos : 0 < m := by
              by_contra hle; push Not at hle
              have hm0 : m ≤ -1 := by
                by_contra h0; have : m = 0 := by clear * - hle h0; omega
                rw [this, mul_zero] at hm; exact hvd_ne0 hm
              have : Δ ≤ -((v - 1 : ℕ) : ℤ) := by nlinarith only [hm, hm0, hv4]
              clear * - this hvd_lo hv4; omega
            nlinarith only [hm, hpos, hv4]
          have hΔ_le : Δ + 1 ≤ (w : ℤ) - 2 := by
            rcases hdvd with ⟨t, ht⟩
            rcases hΔ_dvd with ⟨m, hm⟩
            have hm_lt : m < (t : ℤ) := by
              by_contra hge; push Not at hge
              have : (w : ℤ) ≤ Δ := by
                rw [hm, ht]; push_cast; nlinarith only [hge, hv4]
              clear * - this hvd_hi; omega
            have hm_le : m ≤ (t : ℤ) - 1 := by clear * - hm_lt; omega
            have : Δ ≤ (w : ℤ) - ((v - 1 : ℕ) : ℤ) := by
              rw [hm, ht]; push_cast; nlinarith only [hm_le, hv4]
            clear * - this hv4; omega
          have hnot_wv : Δ + 1 ≠ (w : ℤ) - (v : ℤ) := by
            intro heq
            rcases hdvd with ⟨t, ht⟩
            have h1dvd : ((v - 1 : ℕ) : ℤ) ∣ 2 := by
              have hwd : ((v - 1 : ℕ) : ℤ) ∣ (w : ℤ) := ⟨(t : ℤ), by rw [ht]; push_cast; ring⟩
              have hsub : ((v - 1 : ℕ) : ℤ) ∣ ((w : ℤ) - (v : ℤ) + 1) := by
                have : (w : ℤ) - (v : ℤ) + 1 = (w : ℤ) - ((v - 1 : ℕ) : ℤ) := by
                  clear * - hv4; omega
                rw [this]; exact dvd_sub hwd (dvd_refl _)
              have h2 := dvd_sub hsub hΔ_dvd
              have : (w : ℤ) - (v : ℤ) + 1 - Δ = 2 := by clear * - heq; omega
              rwa [this] at h2
            have := Int.le_of_dvd (by decide) h1dvd; clear * - this hv4; omega
          have hvd1 : ValidDelta w v ((((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + (k - 1) : ℕ) : ℤ))) := by
            have heq1 : (((r * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + (k - 1) : ℕ) : ℤ)) = Δ + 1 := by
              rw [← hΔ_eq, hxk]; clear * - hk0; omega
            rw [heq1]
            exact ⟨by clear * - hΔ_ge hv4; omega, hΔ_le, by clear * - hΔ_ge hv4; omega, hnot_wv⟩
          refine sb2_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
            hk_p hr_c0 (by clear * - hb0_2 hk0; omega) (by clear * - hx_hi hxk hk0; omega) hvd1 ?_
          by_cases hk1 : k = 1
          · right; right; left; refine ⟨by clear * - hk1; omega, fun hdw1 => ?_⟩
            have h1 := Nat.dvd_sub hdvd hdw1
            rw [show w - (w - 1) = 1 by clear * - hv4 hvw; omega] at h1
            have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hv4; omega
          · right; left; clear * - hk0 hk1; omega
        · exact sb2_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
            hk_p hr_c0 hx_lo hx_hi hvd_x (Or.inr (Or.inr (Or.inr ⟨hxk, hdvd⟩)))
      · exact sb2_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
          hk_p hr_c0 hx_lo hx_hi hvd_x (Or.inr (Or.inl ⟨by clear * - hx0; omega, by clear * - hxk hx_hi; omega⟩))

/-- SB-2 endpoint failure (`L(k_hi) > w - 2`): forces `b0 = 1, b1 = 3, p = q, v < w, (q - 3)*(v - 1) = 2*w - v`,
    closed directly via `glue_c4_yy` with `y1' = v - 1, y2' = v, z1 = v, z2 = v - 1`. -/

private lemma sb2_bad_phi {d p q s w v b0 b1 c0 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB4 : 4 ≤ B.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (_hc0 : 3 ≤ c0)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hbad : (w : ℤ) - 2 <
      ((((p - 1 - min (p - 1) ((b0 - 1) + (b1 - 2))) * (v - 1) : ℕ) : ℤ) -
        (((min (p - 1) ((b0 - 1) + (b1 - 2))) * (w - 1) +
          min (min (p - 1) ((b0 - 1) + (b1 - 2))) (b1 - 2) : ℕ) : ℤ))) :
    Realizable2 d p q s B C := by
  have hB_c : b0 + b1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + 1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + b1 + c0 + 1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hBs : b0 * (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  set k_hi := min (p - 1) ((b0 - 1) + (b1 - 2))
  have hkh_lt : k_hi < p - 1 := by
    by_contra hge
    have hkeq : k_hi = p - 1 := by clear * - hge; omega
    rw [hkeq, Nat.sub_self, zero_mul] at hbad; clear * - hbad hv4 hvw; omega
  have hkh_eq : k_hi = b0 + b1 - 3 := by clear * - hkh_lt hb0 hb1; omega
  have hkh1 : 1 ≤ k_hi := by clear * - hkh_eq hB4 hB_c; omega
  set r_h := p - 1 - k_hi
  have hc0_eq : c0 = r_h + (q - 3) := by dsimp [r_h]; clear * - hcard_sum hkh_eq hkh_lt hB4 hB_c hp4 hpq; omega
  have hB1_eq : k_hi * (w - 1) + min k_hi (b1 - 2) + 3 * w = d + 1 := by
    have hmin : min k_hi (b1 - 2) = b1 - 2 := by clear * - hkh_eq hb0 hb1; omega
    have ha : k_hi + 3 = b0 + b1 := by clear * - hkh_eq hB4 hB_c; omega
    have hb : (b1 - 2) + 2 = b1 := by clear * - hb1; omega
    rw [hmin]; nlinarith only [hBs, hw1, ha, hb]
  have hC1_eq : r_h * (v - 1) + (q - 3) * (v - 1) + v = d := by
    nlinarith only [hCs, hc0_eq]
  have hq3_bd : (q - 3) * (v - 1) + v ≤ 2 * w := by
    clear * - hbad hB1_eq hC1_eq; omega
  have hc0_le : c0 + k_hi ≤ 2 * (q - 3) + 2 := by
    dsimp [r_h] at hc0_eq; clear * - hc0_eq hpq hkh_lt hp4; omega
  have hd_ub : d + (k_hi - 1) * (v - 1) + 1 ≤ 4 * w := by
    have h1 : (c0 + k_hi) * (v - 1) ≤ (2 * (q - 3) + 2) * (v - 1) := Nat.mul_le_mul_right _ hc0_le
    have hk1' : (k_hi - 1) + 1 = k_hi := by clear * - hkh1; omega
    nlinarith only [hCs, h1, hq3_bd, hv1, hk1']
  have hd_lb : (k_hi + 3) * w = d + b0 := by
    have ha : k_hi + 3 = b0 + b1 := by clear * - hkh_eq hB4 hB_c; omega
    nlinarith only [hBs, hw1, ha]
  have hkh_eq1 : k_hi = 1 := by
    by_contra hne
    have hkh2 : 2 ≤ k_hi := by clear * - hkh1 hne; omega
    have hb0_le : b0 ≤ k_hi + 1 := by clear * - hkh_eq hb1; omega
    have hmul : (k_hi - 1) * (w + v - 2) ≤ 1 := by
      have ha : (k_hi - 1) + 1 = k_hi := by clear * - hkh1; omega
      have hb : (w + v - 2) + 2 = w + v := by clear * - hv4 hvw; omega
      nlinarith only [hd_ub, hd_lb, hb0_le, ha, hb, hv1]
    have hbig : 1 * 6 ≤ (k_hi - 1) * (w + v - 2) :=
      Nat.mul_le_mul (by clear * - hkh2; omega) (by clear * - hv4 hvw; omega)
    clear * - hmul hbig; omega
  have hb0_1 : b0 = 1 := by
    by_contra hne
    have hb0_2 : b0 = 2 := by clear * - hkh_eq hkh_eq1 hb0 hb1 hne; omega
    have hb1_2 : b1 = 2 := by clear * - hkh_eq hkh_eq1 hb0_2; omega
    have hd_eq : d + 2 = 4 * w := by rw [hkh_eq1, hb0_2] at hd_lb; clear * - hd_lb; omega
    have hrh_ge : 2 * w - 2 ≤ r_h * (v - 1) := by
      have hmin0 : min k_hi (b1 - 2) = 0 := by rw [hkh_eq1, hb1_2]; decide
      have hb_rw : (w : ℤ) - 2 < ((r_h * (v - 1) : ℕ) : ℤ) - ((k_hi * (w - 1) + min k_hi (b1 - 2) : ℕ) : ℤ) := hbad
      rw [hmin0, hkh_eq1, one_mul, add_zero] at hb_rw
      clear * - hb_rw hv4 hvw; omega
    have hc0_ge : 2 * r_h - 1 ≤ c0 := by
      dsimp [r_h] at hc0_eq ⊢; clear * - hc0_eq hpq hkh_eq1 hp4; omega
    by_cases hc0_big : 2 * r_h ≤ c0
    · have hmul : 2 * (r_h * (v - 1)) ≤ c0 * (v - 1) := by
        have := Nat.mul_le_mul_right (v - 1) hc0_big
        rwa [mul_assoc] at this
      clear * - hCs hd_eq hrh_ge hmul hv4 hvw; omega
    · have hc0_eq2 : c0 + 1 = 2 * r_h := by clear * - hc0_ge hc0_big; omega
      have hd_odd : d = 2 * (r_h * (v - 1)) + 1 := by
        have : (2 * r_h) * (v - 1) = 2 * (r_h * (v - 1)) := by ring
        nlinarith only [hCs, hc0_eq2, hv1, this]
      clear * - hd_eq hd_odd; omega
  have hb1_3 : b1 = 3 := by clear * - hkh_eq hkh_eq1 hb0_1; omega
  have hp_eq_q : p = q := by
    have hd4 : d + 1 = 4 * w := by rw [hkh_eq1, hb0_1] at hd_lb; clear * - hd_lb; omega
    by_contra hne
    have hr_le : r_h ≤ q - 3 := by dsimp [r_h]; clear * - hkh_eq1 hpq hne hp4; omega
    have hc0_le2 : c0 ≤ 2 * (q - 3) := by clear * - hc0_eq hr_le; omega
    have hmul : c0 * (v - 1) ≤ 2 * ((q - 3) * (v - 1)) := by
      have := Nat.mul_le_mul_right (v - 1) hc0_le2
      rwa [mul_assoc] at this
    clear * - hCs hd4 hq3_bd hmul hv4; omega
  have hsum_half : (p - 3) * (v - 1) + v = 2 * w := by
    have hd4 : d + 1 = 4 * w := by rw [hkh_eq1, hb0_1] at hd_lb; clear * - hd_lb; omega
    have hc0_p : c0 = 2 * (p - 3) + 1 := by
      dsimp [r_h] at hc0_eq; clear * - hc0_eq hkh_eq1 hp_eq_q hp4; omega
    nlinarith only [hCs, hd4, hc0_p, hv1]
  have hv_lt : v < w := by
    by_contra hge
    have hwv : w = v := by clear * - hge hvw; omega
    rw [hwv] at hsum_half
    have h1 : (p - 4) * (v - 1) = 1 := by
      have ha : (p - 4) + 1 = p - 3 := by clear * - hp4; omega
      nlinarith only [hsum_half, hv1, ha]
    have h2 : v - 1 ∣ 1 := ⟨p - 4, by rw [mul_comm]; exact h1.symm⟩
    have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hv4; omega
  set B1 : Multiset ℕ := {w - 1}
  set B2 : Multiset ℕ := {w}
  set C1 : Multiset ℕ := Multiset.replicate (p - 3) (v - 1)
  set C2 : Multiset ℕ := Multiset.replicate (q - 3) (v - 1)
  have hB_c4 : B = ((v - 1) + (w - v + 1)) ::ₘ (v + (w - v)) ::ₘ (B1 + B2) := by
    rw [show (v - 1) + (w - v + 1) = w by clear * - hv4 hv_lt; omega,
      show v + (w - v) = w by clear * - hv_lt; omega, hB_eq, hb0_1, hb1_3]
    simp only [B1, B2, Multiset.replicate_one,
      show Multiset.replicate 3 w = w ::ₘ w ::ₘ {w} from rfl, ← Multiset.singleton_add]; abel
  have hC_c4 : C = v ::ₘ (v - 1) ::ₘ (C1 + C2) := by
    rw [hC_eq]; simp only [C1, C2, ← Multiset.replicate_add]
    have hc0_sp : c0 = 1 + ((p - 3) + (q - 3)) := by
      dsimp [r_h] at hc0_eq; clear * - hc0_eq hkh_eq1 hp_eq_q hp4; omega
    rw [hc0_sp, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]
  have hC1s : (w - v + 1) + B1.sum = C1.sum := by
    simp only [B1, C1, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul]
    clear * - hsum_half hv4 hv_lt; omega
  have hC2s : (w - v) + B2.sum = C2.sum := by
    simp only [B2, C2, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul]
    rw [← hp_eq_q]; clear * - hsum_half hv4 hv_lt; omega
  have ht1 : HasMultiTree ((w - v + 1) + B1.sum) ((w - v + 1) ::ₘ B1) C1 := by
    apply hasMultiTree_cons_of_gcd_not_mem (by clear * - hv_lt; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hp4; omega)
      (fun x hx => by simp only [B1, Multiset.mem_singleton] at hx; rw [hx]; clear * - hv4 hv_lt; omega)
      (fun y hy => by simp only [C1, Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hv4; omega)
      rfl hC1s.symm
    intro hmem
    set g := ((w - v + 1) ::ₘ (B1 + C1)).gcd
    have h1 : g ∣ w - v + 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
    have h2 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
    have h3 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_replicate.mpr ⟨by clear * - hp4; omega, rfl⟩))))
    have hw_dvd : g ∣ w := by
      have := Nat.dvd_add h1 h3
      rwa [show (w - v + 1) + (v - 1) = w by clear * - hv4 hv_lt; omega] at this
    have h1_dvd : g ∣ 1 := by
      have := Nat.dvd_sub hw_dvd h2
      rwa [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at this
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1_dvd
    rcases Multiset.mem_add.mp hmem with h | h
    · simp only [B1, Multiset.mem_singleton] at h; clear * - hg1 h hv4 hv_lt; omega
    · simp only [C1, Multiset.mem_replicate] at h; clear * - hg1 h hv4; omega
  have ht2 : HasMultiTree ((w - v) + B2.sum) ((w - v) ::ₘ B2) C2 := by
    apply hasMultiTree_cons_of_gcd_not_mem (by clear * - hv_lt; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp [C2] at this; clear * - this hp4 hpq; omega)
      (fun x hx => by simp only [B2, Multiset.mem_singleton] at hx; rw [hx]; clear * - hv4 hv_lt; omega)
      (fun y hy => by simp only [C2, Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hv4; omega)
      rfl hC2s.symm
    intro hmem
    set g := ((w - v) ::ₘ (B2 + C2)).gcd
    have h1 : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
    have h2 : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
    have h3 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_replicate.mpr ⟨by clear * - hp4 hpq; omega, rfl⟩))))
    have hv_dvd : g ∣ v := by
      have := Nat.dvd_sub h2 h1
      rwa [show w - (w - v) = v by clear * - hv_lt; omega] at this
    have h1_dvd : g ∣ 1 := by
      have := Nat.dvd_sub hv_dvd h3
      rwa [show v - (v - 1) = 1 by clear * - hv4; omega] at this
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1_dvd
    rcases Multiset.mem_add.mp hmem with h | h
    · simp only [B2, Multiset.mem_singleton] at h; clear * - hg1 h hv4 hv_lt; omega
    · simp only [C2, Multiset.mem_replicate] at h; clear * - hg1 h hv4; omega
  have hd_eq : (v - 1) + v + ((w - v + 1) + B1.sum) + ((w - v) + B2.sum) = d := by
    have := congrArg Multiset.sum hB_c4
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
    clear * - this hv4 hv_lt; omega
  exact glue_c4_yy (by clear * - hv4; omega) (by clear * - hv4; omega)
    (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
    hB_c4 hC_c4 hd_eq hpq_s
    (by simp [B1, C1]; clear * - hp4; omega) (by simp [B2, C2]; clear * - hp4 hpq; omega)
    (by rw [hC1s]; simp only [B1, C1, Multiset.card_singleton, Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul]
        have h1 : (p - 3) * 3 ≤ (p - 3) * (v - 1) := Nat.mul_le_mul_left _ (by clear * - hv4; omega)
        clear * - h1 hp4; omega)
    (by rw [hC2s]; simp only [B2, C2, Multiset.card_singleton, Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul]
        have h1 : (q - 3) * 3 ≤ (q - 3) * (v - 1) := Nat.mul_le_mul_left _ (by clear * - hv4; omega)
        clear * - h1 hp4 hpq; omega)
    ht1 ht2

private lemma sb2_jump_eq {d p q s v b0 b1 c0 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (v - 1) + Multiset.replicate b1 v)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hk_p : k < p - 1) (hk_le : k ≤ (b0 - 1) + (b1 - 2)) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hLk : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (v - 1) + min k (b1 - 2) : ℕ) : ℤ) = (v : ℤ) - 1 ∨
      (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (v - 1) + min k (b1 - 2) : ℕ) : ℤ) = (v : ℤ)) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set kc := r - 1
  set x0 := min k (b1 - 2)
  have hBs : b0 * (v - 1) + b1 * v = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by dsimp [r]; clear * - hlt hk_p; omega
    have hk2 : 2 ≤ k := by dsimp [r] at hr1; clear * - hr1 hk_p hp4; omega
    rw [hr1, one_mul] at hLk
    have : 2 * (v - 1) ≤ k * (v - 1) := Nat.mul_le_mul_right _ hk2
    clear * - hLk this hv4; omega
  have hkc1 : 1 ≤ kc := by clear * - hr2; omega
  have hB_c : b0 + b1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + 1 = C.card := by rw [hC_eq]; simp
  have hb1_3 : 3 ≤ b1 := by
    by_contra hlt
    have hb12 : b1 = 2 := by clear * - hlt hb1; omega
    have h1 : (b0 + 2) * (v - 1) + 2 = (c0 + 1) * (v - 1) + 1 := by nlinarith only [hBs, hCs, hb12, hv1]
    have h2 : v - 1 ∣ 1 := by
      refine ⟨c0 + 1 - (b0 + 2), ?_⟩
      have hge : b0 + 2 ≤ c0 + 1 := by nlinarith only [h1, hv4]
      have hsub : (c0 + 1 - (b0 + 2)) + (b0 + 2) = c0 + 1 := by clear * - hge; omega
      nlinarith only [h1, hsub]
    have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hv4; omega
  have hclose : ∀ x : ℕ, x ≤ k → k - x ≤ b0 → x ≤ b1 - 2 →
      1 + (k * (v - 1) + x) = kc * (v - 1) → Realizable2 d p q s B C := by
    intro x hxk hkx_b0 hx_b1 hbal1
    set B1 := Multiset.replicate (k - x) (v - 1) + Multiset.replicate x v
    set B2 := Multiset.replicate (b0 - (k - x)) (v - 1) + Multiset.replicate (b1 - 2 - x) v
    set C1 := Multiset.replicate kc (v - 1)
    set C2 := v ::ₘ Multiset.replicate (c0 - 2 - kc) (v - 1)
    have hB_c4 : B = ((v - 1) + 1) ::ₘ ((v - 1) + 1) ::ₘ (B1 + B2) := by
      rw [show (v - 1) + 1 = v by clear * - hv4; omega, hB_eq,
        replicate_split_card b0 (k - x) (v - 1) hkx_b0,
        replicate_split_card b1 2 v hb1,
        replicate_split_card (b1 - 2) x v hx_b1]
      simp only [B1, B2, show Multiset.replicate 2 v = v ::ₘ {v} from rfl, ← Multiset.singleton_add]; abel
    have hC_c4 : C = (v - 1) ::ₘ (v - 1) ::ₘ (C1 + C2) := by
      rw [hC_eq, replicate_split_card c0 2 (v - 1) (by clear * - hr_c0 hr2; omega),
        replicate_split_card (c0 - 2) kc (v - 1) (by dsimp [kc]; clear * - hr_c0 hr2; omega)]
      simp only [C1, C2, show Multiset.replicate 2 (v - 1) = (v - 1) ::ₘ {v - 1} from rfl,
        ← Multiset.singleton_add]; abel
    have hB1s : B1.sum = k * (v - 1) + x := by
      simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha : (k - x) + x = k := by clear * - hxk; omega
      nlinarith only [ha, hv1]
    have hC1s : C1.sum = kc * (v - 1) := by simp [C1]
    have hd_eq : (v - 1) + (v - 1) + (1 + B1.sum) + (1 + B2.sum) = d := by
      have := congrArg Multiset.sum hB_c4
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this hv4; omega
    have hB2s : 1 + B2.sum = C2.sum := by
      have := congrArg Multiset.sum hC_c4
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this hd_eq hbal1 hB1s hC1s; omega
    have hB1_3 : ∀ u ∈ B1, 3 ≤ u := fun u hu => by
      simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
    have hC1_3 : ∀ u ∈ C1, 3 ≤ u := fun u hu => by
      simp only [C1, Multiset.mem_replicate] at hu; rw [hu.2]; clear * - hv4; omega
    have hB2_3 : ∀ u ∈ B2, 3 ≤ u := fun u hu => by
      simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
    have hC2_3 : ∀ u ∈ C2, 3 ≤ u := fun u hu => by
      simp only [C2, Multiset.mem_cons, Multiset.mem_replicate] at hu
      rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
    have ht1 : HasMultiTree (1 + B1.sum) (1 ::ₘ B1) C1 :=
      hasMultiTree_of_extra_lt_min le_rfl
        (by intro h0; have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hkc1; omega)
        (fun u hu => by rcases Multiset.mem_add.mp hu with h | h
                        · have := hB1_3 u h; clear * - this; omega
                        · have := hC1_3 u h; clear * - this; omega)
        rfl (by clear * - hbal1 hB1s hC1s; omega)
    have ht2 : HasMultiTree (1 + B2.sum) (1 ::ₘ B2) C2 :=
      hasMultiTree_of_extra_lt_min le_rfl Multiset.cons_ne_zero
        (fun u hu => by rcases Multiset.mem_add.mp hu with h | h
                        · have := hB2_3 u h; clear * - this; omega
                        · have := hC2_3 u h; clear * - this; omega)
        rfl hB2s.symm
    exact glue_c4_yy (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hv4; omega) (by clear * - hv4; omega) rfl hB_c4 hC_c4 hd_eq hpq_s
      (by simp only [B1, C1, Multiset.card_add, Multiset.card_replicate]
          dsimp [kc, r]; clear * - hxk hk_p hr2 hp4; omega)
      (by simp only [B2, C2, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
          dsimp [kc, r]; clear * - hBC_pq hB_c hC_c hxk hkx_b0 hx_b1 hr_c0 hr2 hb1 hk_p hp4; omega)
      (by have hb3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hB1_3 u hu; clear * - this; omega)
          have hc3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hC1_3 u hu; clear * - this; omega)
          clear * - hb3 hc3 hbal1 hB1s hC1s; omega)
      (by have hb3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hB2_3 u hu; clear * - this; omega)
          have hc3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hC2_3 u hu; clear * - this; omega)
          clear * - hb3 hc3 hB2s; omega)
      ht1 ht2
  have hrc : kc * (v - 1) + (v - 1) = r * (v - 1) := by
    have ha : kc + 1 = r := by dsimp [kc]; clear * - hr2; omega
    nlinarith only [ha]
  rcases hLk with h1 | h2
  · have hx0_pos : 1 ≤ x0 := by
      by_contra h0
      have hx00 : x0 = 0 := by clear * - h0; omega
      have hk0 : k = 0 := by dsimp [x0] at hx00; clear * - hx00 hb1_3; omega
      rw [hk0, hx00, zero_mul, add_zero] at h1
      have hrv_eq : r * (v - 1) = v - 1 := by clear * - h1 hv4; omega
      have h2v : 2 * (v - 1) ≤ r * (v - 1) := Nat.mul_le_mul_right _ hr2
      clear * - hrv_eq h2v hv4; omega
    exact hclose (x0 - 1) (by dsimp [x0]; clear * - hx0_pos; omega)
      (by dsimp [x0]; clear * - hk_le hx0_pos hb0; omega)
      (by dsimp [x0]; clear * - hx0_pos; omega)
      (by clear * - h1 hrc hx0_pos hv4; omega)
  · exact hclose x0 (by dsimp [x0]; omega) (by dsimp [x0]; clear * - hk_le hb0; omega)
      (by dsimp [x0]; omega) (by clear * - h2 hrc hv4; omega)

/-- SB-2 jump helper (`v < w`): `L(k) ∈ {w - 1, w}` closed via `glue_c4_yy`
    (`z1, z2 ∈ {v, v - 1}` merged into two copies of `w`). -/

private lemma sb2_jump_lt {d p q s w v b0 b1 c0 k : ℕ} {B C : Multiset ℕ}
    (_hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hk_p : k < p - 1) (hk_le : k ≤ (b0 - 1) + (b1 - 2)) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hLk : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k (b1 - 2) : ℕ) : ℤ) = (w : ℤ) - 1 ∨
      (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k (b1 - 2) : ℕ) : ℤ) = (w : ℤ))
    (hLw_strict : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k (b1 - 2) : ℕ) : ℤ) = (w : ℤ) →
      min k (b1 - 2) < b1 - 2) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set kc := r - 1
  set x0 := min k (b1 - 2)
  have hBs : b0 * (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by dsimp [r]; clear * - hlt hk_p; omega
    rw [hr1, one_mul] at hLk; clear * - hLk hv4 hv_lt; omega
  have hkc1 : 1 ≤ kc := by clear * - hr2; omega
  have hB_c : b0 + b1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + 1 = C.card := by rw [hC_eq]; simp
  have hrc : kc * (v - 1) + (v - 1) = r * (v - 1) := by
    have ha : kc + 1 = r := by dsimp [kc]; clear * - hr2; omega
    nlinarith only [ha]
  have hclose : ∀ (y1 y2 w1 w2 x : ℕ), 2 ≤ y1 → 2 ≤ y2 → y1 + y2 = 2 * v - 1 →
      1 ≤ w1 → 1 ≤ w2 → y1 + w1 = w → y2 + w2 = w →
      x ≤ k → k - x ≤ b0 → x ≤ b1 - 2 →
      w1 + (k * (w - 1) + x) = kc * (v - 1) →
      (k = 0 ∨ (w1 ::ₘ (Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w +
        Multiset.replicate kc (v - 1))).gcd ∉
        Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w + Multiset.replicate kc (v - 1)) →
      (b0 - (k - x) = 0 ∧ b1 - 2 - x = 0 ∨
        (w2 ::ₘ (Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 2 - x) w +
          Multiset.replicate (c0 - 1 - kc) (v - 1))).gcd ∉
          Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 2 - x) w +
            Multiset.replicate (c0 - 1 - kc) (v - 1)) →
      Realizable2 d p q s B C := by
    intro y1 y2 w1 w2 x hy1 hy2 hy_s hw1_1 hw2_1 hy1w hy2w hxk hkx_b0 hx_b1 hbal1 hT1 hT2
    set B1 := Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w
    set B2 := Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 2 - x) w
    set C1 := Multiset.replicate kc (v - 1)
    set C2 := Multiset.replicate (c0 - 1 - kc) (v - 1)
    have hB_c4 : B = (y1 + w1) ::ₘ (y2 + w2) ::ₘ (B1 + B2) := by
      rw [hy1w, hy2w, hB_eq, replicate_split_card b0 (k - x) (w - 1) hkx_b0,
        replicate_split_card b1 2 w hb1, replicate_split_card (b1 - 2) x w hx_b1]
      simp only [B1, B2, show Multiset.replicate 2 w = w ::ₘ {w} from rfl, ← Multiset.singleton_add]; abel
    have hC_c4 : C = v ::ₘ (v - 1) ::ₘ (C1 + C2) := by
      rw [hC_eq, replicate_split_card c0 1 (v - 1) (by clear * - hr_c0 hr2; omega),
        replicate_split_card (c0 - 1) kc (v - 1) (by dsimp [kc]; clear * - hr_c0 hr2; omega)]
      simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]
    have hB1s : B1.sum = k * (w - 1) + x := by
      simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha : (k - x) + x = k := by clear * - hxk; omega
      nlinarith only [ha, hw1]
    have hC1s : C1.sum = kc * (v - 1) := by simp [C1]
    have hd_eq : y1 + y2 + (w1 + B1.sum) + (w2 + B2.sum) = d := by
      have := congrArg Multiset.sum hB_c4
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this; omega
    have hB2s : w2 + B2.sum = C2.sum := by
      have := congrArg Multiset.sum hC_c4
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this hd_eq hy_s hbal1 hB1s hC1s hv4; omega
    have hB1_3 : ∀ u ∈ B1, 3 ≤ u := fun u hu => by
      simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
    have hC1_3 : ∀ u ∈ C1, 3 ≤ u := fun u hu => by
      simp only [C1, Multiset.mem_replicate] at hu; rw [hu.2]; clear * - hv4; omega
    have hB2_3 : ∀ u ∈ B2, 3 ≤ u := fun u hu => by
      simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
    have hC2_3 : ∀ u ∈ C2, 3 ≤ u := fun u hu => by
      simp only [C2, Multiset.mem_replicate] at hu; rw [hu.2]; clear * - hv4; omega
    have hC1_ne : C1 ≠ 0 := fun h0 => by
      have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hkc1; omega
    have hC2_ne : C2 ≠ 0 := fun h0 => by
      have := congrArg Multiset.card h0; simp [C2] at this; dsimp [kc] at this; clear * - this hr_c0 hr2; omega
    have ht1 : HasMultiTree (w1 + B1.sum) (w1 ::ₘ B1) C1 := by
      rcases hT1 with hk0 | hgn1
      · have hx0' : x = 0 := by clear * - hk0 hxk; omega
        have hB10 : B1 = 0 := by simp [B1, hk0, hx0']
        rw [hB10, Multiset.sum_zero] at hB1s
        rw [hB10, Multiset.sum_zero, add_zero]
        exact hasMultiTree_of_star_or_pair hw1_1 hC1_ne (by simp)
          (fun u hu => by have := hC1_3 u hu; clear * - this; omega) rfl
          (by clear * - hbal1 hB1s hC1s; omega) (Or.inl rfl)
      · exact hasMultiTree_cons_of_gcd_not_mem hw1_1 hC1_ne
          (fun u hu => by have := hB1_3 u hu; clear * - this; omega)
          (fun u hu => by have := hC1_3 u hu; clear * - this; omega)
          rfl (by clear * - hbal1 hB1s hC1s; omega) hgn1
    have ht2 : HasMultiTree (w2 + B2.sum) (w2 ::ₘ B2) C2 := by
      rcases hT2 with ⟨ha, hb⟩ | hgn2
      · have hB20 : B2 = 0 := by simp [B2, ha, hb]
        rw [hB20] at hB2s ⊢
        exact hasMultiTree_of_star_or_pair hw2_1 hC2_ne (by simp)
          (fun u hu => by have := hC2_3 u hu; clear * - this; omega) rfl hB2s.symm (Or.inl rfl)
      · exact hasMultiTree_cons_of_gcd_not_mem hw2_1 hC2_ne
          (fun u hu => by have := hB2_3 u hu; clear * - this; omega)
          (fun u hu => by have := hC2_3 u hu; clear * - this; omega)
          rfl hB2s.symm hgn2
    exact glue_c4_yy hy1 hy2 (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hy_s hv4; omega) hB_c4 hC_c4 hd_eq hpq_s
      (by simp only [B1, C1, Multiset.card_add, Multiset.card_replicate]
          dsimp [kc, r]; clear * - hxk hk_p hr2; omega)
      (by simp only [B2, C2, Multiset.card_add, Multiset.card_replicate]
          dsimp [kc, r]; clear * - hBC_pq hB_c hC_c hxk hkx_b0 hx_b1 hr_c0 hr2 hb1 hk_p; omega)
      (by have hb3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hB1_3 u hu; clear * - this; omega)
          have hc3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hC1_3 u hu; clear * - this; omega)
          clear * - hb3 hc3 hbal1 hB1s hC1s hw1_1; omega)
      (by have hb3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hB2_3 u hu; clear * - this; omega)
          have hc3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hC2_3 u hu; clear * - this; omega)
          clear * - hb3 hc3 hB2s hw2_1; omega)
      ht1 ht2
  rcases hLk with h1 | h2
  · refine hclose v (v - 1) (w - v) (w - v + 1) x0
      (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
      (by clear * - hv_lt; omega) (by clear * - hv4 hv_lt; omega)
      (by dsimp [x0]; omega) (by dsimp [x0]; clear * - hk_le hb0; omega) (by dsimp [x0]; omega)
      (by clear * - h1 hrc hv4 hv_lt; omega) ?_ ?_
    · by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right; intro hmem
        set g := ((w - v) ::ₘ (Multiset.replicate (k - x0) (w - 1) + Multiset.replicate x0 w +
          Multiset.replicate kc (v - 1))).gcd
        have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by clear * - hkc1; omega, rfl⟩))))
        have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
        have hg_ge : v - 1 ≤ g := by
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
          rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hv4 hv_lt; omega)
        have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
        rw [hg_eq] at hgwv
        have hdw1 : v - 1 ∣ w - 1 := by
          have := Nat.dvd_add hgwv (dvd_refl (v - 1))
          rwa [show (w - v) + (v - 1) = w - 1 by clear * - hv4 hv_lt; omega] at this
        by_cases hx00 : x0 = 0
        · have hb12 : b1 = 2 := by dsimp [x0] at hx00; clear * - hx00 hk0 hb1; omega
          have h1m : d % (v - 1) = 2 := by
            have hd_eq : d = (b0 + 2) * (w - 1) + 2 := by nlinarith only [hBs, hb12, hw1]
            rcases hdw1 with ⟨t, ht⟩
            rw [hd_eq, ht, show (b0 + 2) * ((v - 1) * t) = ((b0 + 2) * t) * (v - 1) by ring,
              Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          have h2m : d % (v - 1) = 1 := by
            have hd_eq : d = (c0 + 1) * (v - 1) + 1 := by nlinarith only [hCs, hv1]
            rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          clear * - h1m h2m; omega
        · have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hx00, rfl⟩))))))
          rw [hg_eq] at hgw
          have h1d := Nat.dvd_sub hgw hdw1
          rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
          have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hv4; omega
    · right; intro hmem
      set g := ((w - v + 1) ::ₘ (Multiset.replicate (b0 - (k - x0)) (w - 1) +
        Multiset.replicate (b1 - 2 - x0) w + Multiset.replicate (c0 - 1 - kc) (v - 1))).gcd
      have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by dsimp [kc]; clear * - hr_c0 hr2; omega, rfl⟩))))
      have hgw2 : g ∣ w - v + 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr
          ⟨by dsimp [x0]; clear * - hk_le hb0; omega, rfl⟩))))))
      have hgw : g ∣ w := by
        have := Nat.dvd_add hgw2 hgv1
        rwa [show (w - v + 1) + (v - 1) = w by clear * - hv4 hv_lt; omega] at this
      have h1d := Nat.dvd_sub hgw hgw1
      rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
      simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hg1 hv4 hv_lt; omega)
  · by_cases hdvd : v - 1 ∣ w
    · have hk_pos : 1 ≤ k ∧ x0 = k ∨ k = 0 ∨ x0 < k := by dsimp [x0]; omega
      by_cases hbad1 : 1 ≤ k ∧ x0 = k
      · have hwv2 : v + 2 ≤ w := by
          rcases hdvd with ⟨t, ht⟩
          have ht2 : 2 ≤ t := by
            by_contra hlt; have ht1 : t ≤ 1 := by clear * - hlt; omega
            have hle : (v - 1) * t ≤ (v - 1) * 1 := Nat.mul_le_mul_left _ ht1
            clear * - ht hle hv4 hv_lt; omega
          have hge : (v - 1) * 2 ≤ (v - 1) * t := Nat.mul_le_mul_left _ ht2
          clear * - ht hge hv4; omega
        refine hclose (v - 2) (v + 1) (w - v + 2) (w - v - 1) (k - 1)
          (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
          (by clear * - hv_lt; omega) (by clear * - hwv2; omega)
          (by clear * - hv4 hv_lt; omega) (by clear * - hwv2; omega)
          (by clear * - hbad1; omega) (by clear * - hbad1 hb0; omega)
          (by dsimp [x0] at hbad1; clear * - hbad1; omega)
          (by rw [hbad1.2] at h2; clear * - h2 hrc hbad1 hv4 hv_lt; omega) ?_ ?_
        · right; intro hmem
          set g := ((w - v + 2) ::ₘ (Multiset.replicate (k - (k - 1)) (w - 1) +
            Multiset.replicate (k - 1) w + Multiset.replicate kc (v - 1))).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_replicate.mpr ⟨by clear * - hkc1; omega, rfl⟩))))
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hbad1; omega, rfl⟩))))))
          have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
          have hg_ge : v - 1 ≤ g := by
            simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
            rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hv4 hv_lt; omega)
          have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw1
          have h1d := Nat.dvd_sub hdvd hgw1
          rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
          have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hv4; omega
        · right; intro hmem
          set g := ((w - v - 1) ::ₘ (Multiset.replicate (b0 - (k - (k - 1))) (w - 1) +
            Multiset.replicate (b1 - 2 - (k - 1)) w + Multiset.replicate (c0 - 1 - kc) (v - 1))).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_replicate.mpr ⟨by dsimp [kc]; clear * - hr_c0 hr2; omega, rfl⟩))))
          have hgw2 : g ∣ w - v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
          have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr
              ⟨by dsimp [x0] at hbad1; clear * - hbad1; omega, rfl⟩))))))
          have h2d : g ∣ 2 := by
            have hsum := Nat.dvd_add hgw2 hgv1
            rw [show (w - v - 1) + (v - 1) = w - 2 by clear * - hwv2 hv4; omega] at hsum
            have := Nat.dvd_sub hgw hsum
            rwa [show w - (w - 2) = 2 by clear * - hwv2 hv4; omega] at this
          have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) h2d
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
          rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hg2 hv4 hv_lt; omega)
      · refine hclose (v - 1) v (w - v + 1) (w - v) x0
          (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
          (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
          (by clear * - hv4 hv_lt; omega) (by clear * - hv_lt; omega)
          (by dsimp [x0]; omega) (by dsimp [x0]; clear * - hk_le hb0; omega) (by dsimp [x0]; omega)
          (by clear * - h2 hrc hv4 hv_lt; omega) ?_ ?_
        · by_cases hk0 : k = 0
          · exact Or.inl hk0
          · right; intro hmem
            set g := ((w - v + 1) ::ₘ (Multiset.replicate (k - x0) (w - 1) + Multiset.replicate x0 w +
              Multiset.replicate kc (v - 1))).gcd
            have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
              (Multiset.mem_replicate.mpr ⟨by clear * - hkc1; omega, rfl⟩))))
            have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr
                ⟨by dsimp [x0] at hbad1 ⊢; clear * - hk0 hbad1; omega, rfl⟩))))))
            have hgw1' : g ∣ w - v + 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
            have hgw : g ∣ w := by
              have := Nat.dvd_add hgw1' hgv1
              rwa [show (w - v + 1) + (v - 1) = w by clear * - hv4 hv_lt; omega] at this
            have h1d := Nat.dvd_sub hgw hgw1
            rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
            have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
            simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
            rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hg1 hv4 hv_lt; omega)
        · right; intro hmem
          set g := ((w - v) ::ₘ (Multiset.replicate (b0 - (k - x0)) (w - 1) +
            Multiset.replicate (b1 - 2 - x0) w + Multiset.replicate (c0 - 1 - kc) (v - 1))).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_replicate.mpr ⟨by dsimp [kc]; clear * - hr_c0 hr2; omega, rfl⟩))))
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr
              ⟨by dsimp [x0]; clear * - hk_le hb0; omega, rfl⟩))))))
          have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
          have hg_ge : v - 1 ≤ g := by
            simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
            rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hv4 hv_lt; omega)
          have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw1
          have h1d := Nat.dvd_sub hdvd hgw1
          rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
          have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hv4; omega
    · refine hclose (v - 1) v (w - v + 1) (w - v) x0
        (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
        (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
        (by clear * - hv4 hv_lt; omega) (by clear * - hv_lt; omega)
        (by dsimp [x0]; omega) (by dsimp [x0]; clear * - hk_le hb0; omega) (by dsimp [x0]; omega)
        (by clear * - h2 hrc hv4 hv_lt; omega) ?_ ?_
      · by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; intro hmem
          set g := ((w - v + 1) ::ₘ (Multiset.replicate (k - x0) (w - 1) + Multiset.replicate x0 w +
            Multiset.replicate kc (v - 1))).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_replicate.mpr ⟨by clear * - hkc1; omega, rfl⟩))))
          have hgw1' : g ∣ w - v + 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
          have hgw : g ∣ w := by
            have := Nat.dvd_add hgw1' hgv1
            rwa [show (w - v + 1) + (v - 1) = w by clear * - hv4 hv_lt; omega] at this
          have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
          have hg_ge : v - 1 ≤ g := by
            simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
            rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hv4 hv_lt; omega)
          have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw; exact hdvd hgw
      · right; intro hmem
        set g := ((w - v) ::ₘ (Multiset.replicate (b0 - (k - x0)) (w - 1) +
          Multiset.replicate (b1 - 2 - x0) w + Multiset.replicate (c0 - 1 - kc) (v - 1))).gcd
        have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by dsimp [kc]; clear * - hr_c0 hr2; omega, rfl⟩))))
        have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr
            ⟨by dsimp [x0]; clear * - hk_le hb0; omega, rfl⟩))))))
        have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
        have hg_ge : v - 1 ≤ g := by
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
          rcases hmem with (⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩ <;> (clear * - hEq hv4 hv_lt; omega)
        have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
        rw [hg_eq] at hgwv hgw1
        have hxw : x0 < b1 - 2 := hLw_strict h2
        have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hxw; omega, rfl⟩))))))
        rw [hg_eq] at hgw; exact hdvd hgw

/-- SB-2 tie helper (`w = v, L(k) = U(k) = 0`): forces `b0 = 1, x = k, k*v = r*(v - 1)`,
    closed via `solve_2edge_of_tie_t` gluing at `(v, v - 1)` with `t = 1` (`w2 = v2 = 2`). -/

private lemma sb2_tie0_eq {d p q s v b0 b1 c0 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (v - 1) + Multiset.replicate b1 v)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (_hk_p : k ≤ p - 1) (hk_le : k ≤ (b0 - 1) + (b1 - 2)) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hL0 : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (v - 1) + min k (b1 - 2) : ℕ) : ℤ) = 0)
    (hU0 : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (v - 1) + (k - min k (b0 - 1)) : ℕ) : ℤ) = 0) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  have hBs : b0 * (v - 1) + b1 * v = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hL0' : r * (v - 1) = k * (v - 1) + min k (b1 - 2) := Int.ofNat_inj.mp (sub_eq_zero.mp hL0)
  have hU0' : r * (v - 1) = k * (v - 1) + (k - min k (b0 - 1)) := Int.ofNat_inj.mp (sub_eq_zero.mp hU0)
  have hxeq : min k (b1 - 2) = k - min k (b0 - 1) := by clear * - hL0' hU0'; omega
  have hb1_3 : 3 ≤ b1 := by
    by_contra hlt
    have hb12 : b1 = 2 := by clear * - hlt hb1; omega
    have h1 : (b0 + 2) * (v - 1) + 2 = (c0 + 1) * (v - 1) + 1 := by nlinarith only [hBs, hCs, hb12, hv1]
    have h2 : v - 1 ∣ 1 := by
      refine ⟨c0 + 1 - (b0 + 2), ?_⟩
      have hge : b0 + 2 ≤ c0 + 1 := by nlinarith only [h1, hv4]
      have hsub : (c0 + 1 - (b0 + 2)) + (b0 + 2) = c0 + 1 := by clear * - hge; omega
      nlinarith only [h1, hsub]
    have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hv4; omega
  have hk1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
    have hr_p : r = p - 1 := by dsimp [r]; clear * - hk0; omega
    rw [hk0, hr_p, zero_mul, Nat.zero_min, add_zero] at hL0'
    have : 3 * 3 ≤ (p - 1) * (v - 1) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4; omega)
    clear * - hL0' this; omega
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by clear * - h0; omega
    rw [hr0, zero_mul] at hL0'
    have : 1 * 3 ≤ k * (v - 1) := Nat.mul_le_mul hk1 (by clear * - hv4; omega)
    clear * - hL0' this; omega
  have hb0_1 : b0 = 1 := by
    by_contra hne
    have hlb0 : 1 ≤ b0 - 1 := by clear * - hb0 hne; omega
    have hfull : k = (b0 - 1) + (b1 - 2) := by clear * - hxeq hlb0 hk1 hk_le hb1_3; omega
    have hB1s : k * (v - 1) + min k (b1 - 2) + 3 * v = d + 1 := by
      have hmin : min k (b1 - 2) = b1 - 2 := by clear * - hfull; omega
      have ha : k + 3 = b0 + b1 := by clear * - hfull hb0 hb1; omega
      have hb : (b1 - 2) + 2 = b1 := by clear * - hb1; omega
      rw [hmin]; nlinarith only [hBs, ha, hb, hv1]
    have hC1s : r * (v - 1) + (c0 - 1 - r) * (v - 1) + 2 * v = d + 1 := by
      have ha : r + (c0 - 1 - r) + 1 = c0 := by dsimp [r] at hr1 ⊢; clear * - hr_c0 hr1; omega
      nlinarith only [hCs, ha, hv1]
    have hmul : (c0 - 1 - r) * (v - 1) = v := by clear * - hL0' hB1s hC1s; omega
    have h1d : v - 1 ∣ 1 := by
      have hvd : v - 1 ∣ v := ⟨c0 - 1 - r, by rw [mul_comm]; exact hmul.symm⟩
      have := Nat.dvd_sub hvd (dvd_refl (v - 1))
      rwa [show v - (v - 1) = 1 by clear * - hv4; omega] at this
    have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hv4; omega
  have hk_b1 : k ≤ b1 - 2 := by clear * - hk_le hb0_1; omega
  have hkv : r * (v - 1) = k * v := by
    rw [min_eq_left hk_b1] at hL0'; nlinarith only [hL0', hv1]
  have hr_ge : 2 ≤ r := by
    by_contra hlt; have hr1 : r ≤ 1 := by clear * - hlt; omega
    have h1 : r * (v - 1) ≤ v - 1 := by nlinarith only [hr1]
    have h2 : v ≤ k * v := by nlinarith only [hk1]
    clear * - hkv h1 h2 hv4; omega
  set B1 := Multiset.replicate k v
  set B2 := (v - 1) ::ₘ Multiset.replicate (b1 - 1 - k) v
  set C1 := v ::ₘ Multiset.replicate (r - 1) (v - 1)
  set C2 := Multiset.replicate (c0 - r) (v - 1)
  have hB_sp : B = v ::ₘ (B1 + B2) := by
    rw [hB_eq, hb0_1, Multiset.replicate_one, replicate_split_card b1 1 v (by clear * - hb1; omega),
      replicate_split_card (b1 - 1) k v (by clear * - hk_b1 hb1; omega)]
    simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = (v - 1) ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c0 1 (v - 1) (by clear * - hr_c0 hr_ge; omega),
      replicate_split_card (c0 - 1) (r - 1) (v - 1) (by clear * - hr_c0 hr_ge; omega)]
    have hc0_eq : c0 - 1 - (r - 1) = c0 - r := by clear * - hr_c0 hr_ge; omega
    rw [hc0_eq]; simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hC1s : C1.sum = B1.sum + (v - (v - 1)) := by
    simp only [B1, C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have ha : (r - 1) + 1 = r := by clear * - hr_ge; omega
    have : v + (r - 1) * (v - 1) = r * (v - 1) + 1 := by nlinarith only [ha, hv1]
    clear * - this hkv hv4; omega
  have hB2s : B2.sum = (c0 - r) * (v - 1) := by
    have hb := congrArg Multiset.sum hB_sp
    have hc := congrArg Multiset.sum hC_sp
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
    have hc2s : C2.sum = (c0 - r) * (v - 1) := by simp [C2]
    clear * - hb hc hC1s hc2s hv4; omega
  have hB_c : B.card = b0 + b1 := by rw [hB_eq]; simp
  have hC_c : C.card = c0 + 1 := by rw [hC_eq]; simp
  have hB2_card : 2 ≤ B2.card := by simp [B2]; clear * - hk_b1 hb1; omega
  have hA2 : 2 ≤ c0 - r := by
    have hB2_ge : (v - 1) + v ≤ B2.sum := by
      simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have : 1 * v ≤ (b1 - 1 - k) * v := Nat.mul_le_mul_right v (by clear * - hk_b1 hb1; omega)
      clear * - this; omega
    by_contra hlt; have hle : c0 - r ≤ 1 := by clear * - hlt; omega
    have h1 : (c0 - r) * (v - 1) ≤ 1 * (v - 1) := Nat.mul_le_mul_right _ hle
    clear * - hB2s hB2_ge h1 hv4; omega
  have htt_sym := multiTree_edge_tt_of_const_left (w := v - 1) (v := v) (b0 := v - 1) (A := c0 - r)
    (r1 := v - 1) (r2 := v) (C2 := B2)
    (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
    (by clear * - hv4; omega) le_rfl hA2 hB2_card
    (fun u hu => by
      simp only [B2, Multiset.mem_cons, Multiset.mem_replicate] at hu
      rcases hu with rfl | ⟨_, rfl⟩ <;> exact ⟨by clear * - hv4; omega, by clear * - hv4; omega⟩)
    hB2s
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hA2; omega, rfl⟩)))
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - hk_b1 hb1; omega, rfl⟩))))
    (fun g hg2 hgv1 hgv _ => by
      have h1d := Nat.dvd_sub hgv hgv1
      rw [show v - (v - 1) = 1 by clear * - hv4; omega] at h1d
      have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hg2; omega)
  rcases htt_sym with ⟨t, ht1, ht_le, _, htt⟩
  have ht2 : HasMultiTreeEdgeAt (B2.sum + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) :=
    edgeAt_cast (by rw [hB2s]) (edgeAt_symm htt)
  have hT1_ok : B1 = 0 ∨ ((v - (v - 1)) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
    right; intro hmem
    have h1 : ((v - (v - 1)) ::ₘ (B1 + C1)).gcd ∣ 1 := by
      rw [show v - (v - 1) = 1 by clear * - hv4; omega]
      exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B1 + C1))
    have hg1 : ((v - (v - 1)) ::ₘ (B1 + C1)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
    rcases Multiset.mem_add.mp hmem with h | h
    · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      clear * - hg1 this; omega
    · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      clear * - hg1 this; omega
  exact solve_2edge_of_tie_t (gw := v) (gv := v - 1) (t := t)
    (by clear * - hv4; omega) ht1 (by clear * - ht_le hv4; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
    (Or.inl ⟨by simp [B1, C1]; dsimp [r]; clear * - hr_ge hp4; omega,
      by simp [B2, C2]; dsimp [r]; clear * - hBC_pq hB_c hC_c hb0_1 hk_b1 hr_c0 hb1 hr_ge hp4; omega⟩)
    Multiset.cons_ne_zero hB_ge2 hC_ge2 hC1s hT1_ok ht2

/-- SB-2 tie helper (`v < w, L(k) = 0`): closed by 1-element swap into `Δ = ±1`
    (or `multiTree_edge_tt_of_const_left` when `w = v + 1` and `x = k`). -/

private lemma sb2_tie0_lt {d p q s w v b0 b1 c0 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hk_p : k ≤ p - 1) (hk_le : k ≤ (b0 - 1) + (b1 - 2)) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hL0 : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k (b1 - 2) : ℕ) : ℤ) = 0) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set x := min k (b1 - 2)
  have hB_c : b0 + b1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + 1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + b1 + c0 + 1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hL0' : r * (v - 1) = k * (w - 1) + x := Int.ofNat_inj.mp (sub_eq_zero.mp hL0)
  have hk1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
    have hr_p : r = p - 1 := by dsimp [r]; clear * - hk0; omega
    have hx0 : x = 0 := by dsimp [x]; clear * - hk0; omega
    rw [hk0, hr_p, hx0, zero_mul, add_zero] at hL0'
    have : 3 * 3 ≤ (p - 1) * (v - 1) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4; omega)
    clear * - hL0' this; omega
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by clear * - h0; omega
    rw [hr0, zero_mul] at hL0'
    have : 1 * 3 ≤ k * (w - 1) := Nat.mul_le_mul hk1 (by clear * - hv4 hv_lt; omega)
    clear * - hL0' this; omega
  have hkx_le : k - x ≤ b0 - 1 := by dsimp [x]; clear * - hk_le; omega
  have hx_le_b1 : x ≤ b1 - 2 := by dsimp [x]; clear * -; omega
  by_cases hxk : x < k
  · -- Swap one (w - 1) in B1 with one w in B2 -> Δ = -1!
    set B1 := Multiset.replicate (k - (x + 1)) (w - 1) + Multiset.replicate (x + 1) w
    set B2 := Multiset.replicate (b0 - (k - (x + 1))) (w - 1) + Multiset.replicate (b1 - 1 - (x + 1)) w
    set C1 := Multiset.replicate r (v - 1)
    set C2 := Multiset.replicate (c0 - r) (v - 1)
    have hB_sp : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, replicate_split_card b0 (k - (x + 1)) (w - 1) (by clear * - hkx_le hb0; omega),
        replicate_split_card b1 1 w (by clear * - hb1; omega),
        replicate_split_card (b1 - 1) (x + 1) w (by clear * - hx_le_b1 hb1; omega)]
      simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hC_sp : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, replicate_split_card c0 r (v - 1) (by clear * - hr_c0; omega)]
    have hB1s : B1.sum = k * (w - 1) + x + 1 := by
      simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha : (k - (x + 1)) + (x + 1) = k := by clear * - hxk; omega
      nlinarith only [ha, hw1]
    have hC1s : C1.sum = r * (v - 1) := by simp [C1]
    have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      rw [hB1s, hC1s, hL0']; refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hv4 hv_lt; omega)
    have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
        ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
      right; right; intro hmem
      have h1d : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∣ 1 := by
        rw [show Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) = 1 by rw [hB1s, hC1s, hL0']; omega]
        exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B1 + C1))
      have hg1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
      · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
    have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
        ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
      right; right; intro hmem
      set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
      have hd_eq : Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) = w - v + 1 := by
        rw [hB1s, hC1s, hL0']; clear * - hv_lt; omega
      have hgd : g ∣ w - v + 1 := by
        rw [← hd_eq]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hkx_le hb0; omega, rfl⟩))))))
      have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by dsimp [r] at hr1 ⊢; clear * - hr_c0 hr1; omega, rfl⟩))))
      have hgw : g ∣ w := by
        have := Nat.dvd_add hgd hgv1
        rwa [show (w - v + 1) + (v - 1) = w by clear * - hv4 hv_lt; omega] at this
      have h1d := Nat.dvd_sub hgw hgw1
      rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        clear * - hg1 this; omega
      · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        clear * - hg1 this; omega
    exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
      (Or.inl ⟨by simp [B1, C1]; dsimp [r]; clear * - hk_p hxk hp4; omega,
        by simp [B2, C2]; dsimp [r]; clear * - hcard_sum hk_p hxk hkx_le hx_le_b1 hr_c0 hb0 hb1 hp4; omega⟩)
      hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
  · have hxk_eq : x = k := by dsimp [x] at hxk ⊢; clear * - hxk; omega
    by_cases hwv2 : v + 2 ≤ w
    · -- Swap one w in B1 with one (w - 1) in B2 -> Δ = +1!
      set B1 := (w - 1) ::ₘ Multiset.replicate (k - 1) w
      set B2 := Multiset.replicate (b0 - 1) (w - 1) + Multiset.replicate (b1 - k) w
      set C1 := Multiset.replicate r (v - 1)
      set C2 := Multiset.replicate (c0 - r) (v - 1)
      have hB_sp : B = w ::ₘ (B1 + B2) := by
        rw [hB_eq, replicate_split_card b0 1 (w - 1) hb0,
          replicate_split_card b1 1 w (by clear * - hb1; omega),
          replicate_split_card (b1 - 1) (k - 1) w (by clear * - hx_le_b1 hxk_eq hb1; omega)]
        have hb1_eq : b1 - 1 - (k - 1) = b1 - k := by clear * - hx_le_b1 hxk_eq hb1 hk1; omega
        rw [hb1_eq]; simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
      have hC_sp : C = v ::ₘ (C1 + C2) := by
        rw [hC_eq, replicate_split_card c0 r (v - 1) (by clear * - hr_c0; omega)]
      have hB1s : B1.sum + 1 = k * (w - 1) + k := by
        simp only [B1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have ha : (k - 1) + 1 = k := by clear * - hk1; omega
        nlinarith only [ha, hw1]
      have hC1s : C1.sum = r * (v - 1) := by simp [C1]
      have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
        rw [hxk_eq] at hL0'; rw [hC1s]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hB1s hL0' hv4 hwv2; omega)
      have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
          ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
        right; right; intro hmem
        have h1d : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∣ 1 := by
          rw [hxk_eq] at hL0'
          rw [show Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) = 1 by rw [hC1s]; clear * - hB1s hL0'; omega]
          exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B1 + C1))
        have hg1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        rcases Multiset.mem_add.mp hmem with h | h
        · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
        · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
      have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
          ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
        right; right; intro hmem
        set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
        have hd_eq : Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) = w - v - 1 := by
          rw [hxk_eq] at hL0'; rw [hC1s]; clear * - hB1s hL0' hwv2; omega
        have hgd : g ∣ w - v - 1 := by
          rw [← hd_eq]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hx_le_b1 hxk_eq hb1; omega, rfl⟩))))))
        have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by dsimp [r] at hr1 ⊢; clear * - hr_c0 hr1; omega, rfl⟩))))
        have hgv2 : g ∣ v + 1 := by
          have := Nat.dvd_sub hgw hgd
          rwa [show w - (w - v - 1) = v + 1 by clear * - hwv2; omega] at this
        have h2d : g ∣ 2 := by
          have := Nat.dvd_sub hgv2 hgv1
          rwa [show (v + 1) - (v - 1) = 2 by clear * - hv4; omega] at this
        have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) h2d
        rcases Multiset.mem_add.mp hmem with h | h
        · have : 3 ≤ g := by
            simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at h
            rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [hEq]; clear * - hv4 hv_lt; omega)
          clear * - hg2 this; omega
        · have : 3 ≤ g := by simp only [C2, Multiset.mem_replicate] at h; rw [h.2]; clear * - hv4; omega
          clear * - hg2 this; omega
      exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
        (Or.inl ⟨by simp [B1, C1]; dsimp [r]; clear * - hk_p hk1 hp4; omega,
          by simp [B2, C2]; dsimp [r]; clear * - hcard_sum hk_p hk1 hx_le_b1 hxk_eq hr_c0 hb0 hb1 hp4; omega⟩)
        hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
    · -- w = v + 1 and x = k: B1 = (v + 1)^k, C1 = (v - 1)^r -> multiTree_edge_tt_of_const_left on C1!
      have hwv1 : w = v + 1 := by clear * - hv_lt hwv2; omega
      rw [hxk_eq] at hL0'
      have hkw_eq : r * (v - 1) = k * w := by nlinarith only [hL0', hw1]
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1' : k = 1 := by clear * - hlt hk1; omega
        rw [hk1', one_mul, hwv1] at hkw_eq
        have hr2 : 2 ≤ r := by
          by_contra hlt2; have : r = 1 := by clear * - hlt2 hr1; omega
          rw [this, one_mul] at hkw_eq; clear * - hkw_eq hv4; omega
        have : 2 * (v - 1) ≤ r * (v - 1) := Nat.mul_le_mul_right _ hr2
        clear * - this hkw_eq hv4; omega
      have hr2 : 2 ≤ r := by
        by_contra hlt; have : r = 1 := by clear * - hlt hr1; omega
        rw [this, one_mul] at hkw_eq
        have : 2 * w ≤ k * w := Nat.mul_le_mul_right _ hk2
        clear * - this hkw_eq hv4 hv_lt; omega
      set B1 := Multiset.replicate k w
      set B2 := Multiset.replicate b0 (w - 1) + Multiset.replicate (b1 - 1 - k) w
      set C1 := Multiset.replicate r (v - 1)
      set C2 := Multiset.replicate (c0 - r) (v - 1)
      have hB_sp : B = w ::ₘ (B2 + B1) := by
        rw [hB_eq, replicate_split_card b1 1 w (by clear * - hb1; omega),
          replicate_split_card (b1 - 1) k w (by clear * - hx_le_b1 hxk_eq hb1; omega)]
        simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
      have hC_sp : C = v ::ₘ (C2 + C1) := by
        rw [hC_eq, replicate_split_card c0 r (v - 1) (by clear * - hr_c0; omega)]
        simp only [C1, C2]; abel
      have hB1s : B1.sum = r * (v - 1) := by simp [B1, hkw_eq]
      have hC2s : C2.sum = B2.sum + (w - v) := by
        have hb := congrArg Multiset.sum hB_sp
        have hc := congrArg Multiset.sum hC_sp
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
        have hc1s : C1.sum = r * (v - 1) := by simp [C1]
        clear * - hb hc hB1s hc1s hv_lt; omega
      have htt_sym := multiTree_edge_tt_of_const_left (w := v) (v := w) (b0 := v - 1) (A := r)
        (r1 := v - 1) (r2 := w) (C2 := B1)
        (by clear * - hv4; omega) (by clear * - hv_lt; omega) (by clear * - hv4 hv_lt; omega)
        (by clear * - hv4; omega) (by clear * - hv4; omega) hr2 (by simp [B1]; exact hk2)
        (fun u hu => by simp only [B1, Multiset.mem_replicate] at hu; rw [hu.2]; exact ⟨by clear * - hv4 hv_lt; omega, le_rfl⟩)
        hB1s
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hr2; omega, rfl⟩)))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hk2; omega, rfl⟩)))
        (fun g _ hgv1 hgw hg_mem => by
          have h2d : g ∣ 2 := by
            have := Nat.dvd_sub hgw hgv1
            rwa [show w - (v - 1) = 2 by clear * - hwv1 hv4; omega] at this
          have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) h2d
          rcases Multiset.mem_add.mp hg_mem with h | h
          · simp only [Multiset.mem_replicate] at h; clear * - h hg2 hv4; omega
          · simp only [B1, Multiset.mem_replicate] at h; clear * - h hg2 hv4 hv_lt; omega)
      rcases htt_sym with ⟨t, ht1, ht_le, _, htt⟩
      have ht1' : HasMultiTreeEdgeAt (B1.sum + t + 1) ((t + 1) ::ₘ B1) ((t + 1) ::ₘ C1) (t + 1) (t + 1) :=
        edgeAt_cast (by rw [hB1s]) (edgeAt_symm htt)
      have hT2_ok : B2 = 0 ∨ ((w - v) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
        right; intro hmem
        have h1d : ((w - v) ::ₘ (B2 + C2)).gcd ∣ 1 := by
          rw [show w - v = 1 by clear * - hwv1; omega]
          exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B2 + C2))
        have hg1 : ((w - v) ::ₘ (B2 + C2)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        rcases Multiset.mem_add.mp hmem with h | h
        · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
        · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
      exact solve_2edge_of_tie_t (gw := w) (gv := v) (t := t) hv_lt ht1 (by clear * - ht_le hv4; omega)
        hB_sp hC_sp hB_sum hC_sum hpq_s
        (Or.inr ⟨by simp [B2, C2]; dsimp [r]; clear * - hcard_sum hk_p hx_le_b1 hxk_eq hr_c0 hb0 hb1 hp4; omega,
          by simp [B1, C1]; dsimp [r]; clear * - hk_p hp4; omega⟩)
        (by intro h0; have := congrArg Multiset.card h0; simp [C2] at this; dsimp [r] at this hr1; clear * - this hr_c0 hr1; omega)
        hB_ge2 hC_ge2 hC2s hT2_ok ht1'

private lemma sb2_tie_wv {d p q s w v b0 b1 c0 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1))
    (hk_p : k ≤ p - 1) (hk_le : k ≤ (b0 - 1) + (b1 - 2)) (hr_c0 : p - 1 - k ≤ c0 - 1)
    (hLwv : (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k (b1 - 2) : ℕ) : ℤ) = (w : ℤ) - (v : ℤ)) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set x := min k (b1 - 2)
  have hB_c : b0 + b1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + 1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + b1 + c0 + 1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hBs : b0 * (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hC1s_nat : r * (v - 1) = (k * (w - 1) + x) + (w - v) := by
    have h2 : r * (v - 1) + v = (k * (w - 1) + x) + w := Int.ofNat_inj.mp (by
      dsimp [r, x] at hLwv ⊢; push_cast; clear * - hLwv; omega)
    clear * - h2 hv_lt; omega
  have hkx_le : k - x ≤ b0 - 1 := by dsimp [x]; clear * - hk_le; omega
  have hx_le_b1 : x ≤ b1 - 2 := by dsimp [x]; clear * -; omega
  set B1 := Multiset.replicate (k - x) (w - 1) + Multiset.replicate x w
  set B2 := Multiset.replicate (b0 - (k - x)) (w - 1) + Multiset.replicate (b1 - 1 - x) w
  set C1 := Multiset.replicate r (v - 1)
  set C2 := Multiset.replicate (c0 - r) (v - 1)
  have hB_sp : B = w ::ₘ (B1 + B2) := by
    rw [hB_eq, replicate_split_card b0 (k - x) (w - 1) (by clear * - hkx_le hb0; omega),
      replicate_split_card b1 1 w (by clear * - hb1; omega),
      replicate_split_card (b1 - 1) x w (by clear * - hx_le_b1 hb1; omega)]
    simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = v ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c0 r (v - 1) (by clear * - hr_c0; omega)]
  have hC1s : C1.sum = B1.sum + (w - v) := by
    simp only [B1, C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (k - x) + x = k := by dsimp [x]; clear * -; omega
    nlinarith only [ha, hw1, hC1s_nat]
  have hB2s : B2.sum = (c0 - r) * (v - 1) := by
    have hb := congrArg Multiset.sum hB_sp
    have hc := congrArg Multiset.sum hC_sp
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
    have hc2s : C2.sum = (c0 - r) * (v - 1) := by simp [C2]
    clear * - hb hc hC1s hc2s hv_lt; omega
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by clear * - h0; omega
    rw [hr0, zero_mul] at hC1s_nat; clear * - hC1s_nat hv_lt; omega
  have hB2_card : 2 ≤ B2.card := by simp [B2]; clear * - hkx_le hx_le_b1 hb0 hb1; omega
  have hA2 : 2 ≤ c0 - r := by
    have hB2_ge : (w - 1) + w ≤ B2.sum := by
      simp only [B2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have h1 : 1 * (w - 1) ≤ (b0 - (k - x)) * (w - 1) := Nat.mul_le_mul_right _ (by clear * - hkx_le hb0; omega)
      have h2 : 1 * w ≤ (b1 - 1 - x) * w := Nat.mul_le_mul_right _ (by clear * - hx_le_b1 hb1; omega)
      clear * - h1 h2; omega
    by_contra hlt; have hle : c0 - r ≤ 1 := by clear * - hlt; omega
    have h1 : (c0 - r) * (v - 1) ≤ 1 * (v - 1) := Nat.mul_le_mul_right _ hle
    clear * - hB2s hB2_ge h1 hv4 hv_lt; omega
  have htt_sym := multiTree_edge_tt_of_const_left (w := v) (v := w) (b0 := v - 1) (A := c0 - r)
    (r1 := w - 1) (r2 := w) (C2 := B2)
    (by clear * - hv4; omega) (by clear * - hv_lt; omega) (by clear * - hv4 hv_lt; omega)
    (by clear * - hv4; omega) (by clear * - hv4; omega) hA2 hB2_card
    (fun u hu => by
      simp only [B2, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by clear * - hv4 hv_lt; omega, by clear * - hv4 hv_lt; omega⟩)
    hB2s
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hkx_le hb0; omega, rfl⟩)))))
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hx_le_b1 hb1; omega, rfl⟩)))))
    (fun g hg2 hgw1 hgw _ => by
      have h1d := Nat.dvd_sub hgw hgw1
      rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
      have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hg2; omega)
  rcases htt_sym with ⟨t, ht1, ht_le, _, htt⟩
  have ht2 : HasMultiTreeEdgeAt (B2.sum + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) :=
    edgeAt_cast (by rw [hB2s]) (edgeAt_symm htt)
  have hT1_ok : B1 = 0 ∨ ((w - v) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
    by_cases hk0 : k = 0
    · left; have hx0 : x = 0 := by dsimp [x]; clear * - hk0; omega
      simp [B1, hk0, hx0]
    · right; intro hmem
      set g := ((w - v) ::ₘ (B1 + C1)).gcd
      have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by clear * - hr1; omega, rfl⟩))))
      have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
      have hg_ge : v - 1 ≤ g := by
        rcases Multiset.mem_add.mp hmem with h | h
        · simp only [B1, Multiset.mem_add, Multiset.mem_replicate] at h
          rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [hEq]; clear * - hv4 hv_lt; omega)
        · simp only [C1, Multiset.mem_replicate] at h; rw [h.2]
      have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
      rw [hg_eq] at hgwv
      have hdw1 : v - 1 ∣ w - 1 := by
        have := Nat.dvd_add hgwv (dvd_refl (v - 1))
        rwa [show (w - v) + (v - 1) = w - 1 by clear * - hv4 hv_lt; omega] at this
      by_cases hx0 : x = 0
      · have hb12 : b1 = 2 := by dsimp [x] at hx0; clear * - hx0 hk0 hb1; omega
        have h1m : d % (v - 1) = 2 := by
          have hd_eq : d = (b0 + 2) * (w - 1) + 2 := by nlinarith only [hBs, hb12, hw1]
          rcases hdw1 with ⟨t0, ht0⟩
          rw [hd_eq, ht0, show (b0 + 2) * ((v - 1) * t0) = ((b0 + 2) * t0) * (v - 1) by ring,
            Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
        have h2m : d % (v - 1) = 1 := by
          have hd_eq : d = (c0 + 1) * (v - 1) + 1 := by nlinarith only [hCs, hv1]
          rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by clear * - hv4; omega)]
        clear * - h1m h2m; omega
      · have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hx0, rfl⟩))))))
        rw [hg_eq] at hgw
        have h1d := Nat.dvd_sub hgw hdw1
        rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
        have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hv4; omega
  exact solve_2edge_of_tie_t (gw := w) (gv := v) (t := t) hv_lt ht1 (by clear * - ht_le hv4; omega)
    hB_sp hC_sp hB_sum hC_sum hpq_s
    (Or.inl ⟨by simp [B1, C1]; dsimp [r, x]; clear * - hk_p hp4; omega,
      by simp [B2, C2]; dsimp [r, x]; clear * - hcard_sum hk_p hkx_le hx_le_b1 hr_c0 hb0 hb1 hp4; omega⟩)
    (by intro h0; have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hr1; omega)
    hB_ge2 hC_ge2 hC1s hT1_ok ht2

/-- Module 2.5a (`SB-2`): `B = (w - 1)^{b0} + w^{b1}` (`b0 ≥ 1, b1 ≥ 2`), `C = v ::ₘ (v - 1)^{c0}` (`c0 ≥ 3`),
    `4 ≤ v ≤ w`. -/

private lemma solve_sb2 {d p q s w v b0 b1 c0 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB4 : 4 ≤ B.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hb0 : 1 ≤ b0) (hb1 : 2 ≤ b1) (hc0 : 3 ≤ c0)
    (hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w)
    (hC_eq : C = v ::ₘ Multiset.replicate c0 (v - 1)) :
    Realizable2 d p q s B C := by
  have hB_c : b0 + b1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + 1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + b1 + c0 + 1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hBs : b0 * (w - 1) + b1 * w = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : v + c0 * (v - 1) = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hvw; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  set lb0 := b0 - 1; set lb1 := b1 - 2
  set k_hi := min (p - 1) (lb0 + lb1)
  set r_hi := min (p - 1) (c0 - 1)
  set k_lo := p - 1 - r_hi
  have hlo_le_hi : k_lo ≤ k_hi := by
    dsimp [k_lo, k_hi, r_hi, lb0, lb1]
    clear * - hcard_sum hp4 hpq hB4 hB_c hb0 hb1 hc0; omega
  let L : ℕ → ℤ := fun k => (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + min k lb1 : ℕ) : ℤ)
  let U : ℕ → ℤ := fun k => (((p - 1 - k) * (v - 1) : ℕ) : ℤ) - ((k * (w - 1) + (k - min k lb0) : ℕ) : ℤ)
  by_cases hP_hi : L k_hi ≤ (w : ℤ) - 2
  · have hQ_lo : -((v : ℤ) - 2) ≤ U k_lo := by
      by_cases hkl0 : k_lo = 0
      · dsimp only [U]; rw [hkl0]; clear * - hv4; omega
      · have hr_eq : r_hi = c0 - 1 := by dsimp [k_lo, r_hi] at hkl0 ⊢; clear * - hkl0; omega
        have hkl_eq : k_lo = p - c0 := by dsimp [k_lo]; rw [hr_eq]; clear * - hkl0 hp4 hc0; omega
        have hC1s : (c0 - 1) * (v - 1) + 2 * v = d + 1 := by
          have ha : (c0 - 1) + 1 = c0 := by clear * - hc0; omega
          nlinarith only [hCs, ha, hv1]
        have hB2_bd : k_lo * (w - 1) + (k_lo - min k_lo lb0) + (q - 2) * (w - 1) + w + 1 ≤ d := by
          have ha : k_lo + (q - 2) + 1 = b0 + b1 := by clear * - hkl_eq hcard_sum hp4 hpq hkl0; omega
          have hb : (k_lo - min k_lo lb0) + 2 ≤ b1 := by
            have hkl_le : k_lo ≤ lb0 + lb1 := by
              have hkh_le : k_hi ≤ lb0 + lb1 := Nat.min_le_right _ _
              clear * - hlo_le_hi hkh_le; omega
            dsimp [lb0, lb1] at hkl_le ⊢; clear * - hkl_le hb0 hb1; omega
          nlinarith only [hBs, ha, hb, hw1]
        have h2w : 2 * (v - 1) ≤ (q - 2) * (w - 1) :=
          Nat.mul_le_mul (by clear * - hp4 hpq; omega) (by clear * - hv4 hvw; omega)
        dsimp only [U]
        rw [show p - 1 - k_lo = c0 - 1 by dsimp [k_lo]; clear * - hr_eq; omega]
        clear * - hC1s hB2_bd h2w hv4 hvw; omega
    by_cases hnojump : ∀ k, k_lo ≤ k → k < k_hi → ¬ (L k ≤ (w : ℤ) - 2) → -((v : ℤ) - 2) ≤ U (k + 1)
    · rcases helly_1d_2x2 hlo_le_hi (fun k => L k ≤ (w : ℤ) - 2) (fun k => -((v : ℤ) - 2) ≤ U k)
          hP_hi hQ_lo hnojump with ⟨k, hk_lo, hk_hi, hLk, hUk⟩
      set r := p - 1 - k
      have hk_p : k ≤ p - 1 := by dsimp [k_hi] at hk_hi; clear * - hk_hi; omega
      have hk_le : k ≤ lb0 + lb1 := by dsimp [k_hi] at hk_hi; clear * - hk_hi; omega
      have hr_c0 : r ≤ c0 - 1 := by
        dsimp [r, k_lo, r_hi] at hk_lo ⊢
        have : min (p - 1) (c0 - 1) ≤ c0 - 1 := Nat.min_le_right _ _
        clear * - hk_lo this; omega
      by_cases hvd : ∃ Δ : ℤ, L k ≤ Δ ∧ Δ ≤ U k ∧ ValidDelta w v Δ
      · exact sb2_vd_close hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hvw hb0 hb1 hB_eq hC_eq
          hk_p hk_le hr_c0 hvd
      · have hLU_le : L k ≤ U k := by dsimp [L, U]; clear * - hk_le; omega
        have htie_cases : (L k = 0 ∧ U k = 0) ∨ (L k = (w : ℤ) - (v : ℤ) ∧ U k = (w : ℤ) - (v : ℤ) ∧ v < w) ∨
            (w = v + 1 ∧ L k = 0 ∧ U k = 1) := by
          have hno : ∀ Δ : ℤ, L k ≤ Δ → Δ ≤ U k → ¬ ValidDelta w v Δ := fun Δ h1 h2 h3 => hvd ⟨Δ, h1, h2, h3⟩
          have hA : ¬ (L k ≤ -1 ∧ -1 ≤ U k) := fun ⟨h1, h2⟩ => hno (-1) h1 h2
            ⟨by clear * - hv4; omega, by clear * - hv4 hvw; omega, by decide, by clear * - hvw; omega⟩
          have hB : ¬ (L k ≤ 2 ∧ 2 ≤ U k ∧ 2 ≠ (w : ℤ) - (v : ℤ)) := fun ⟨h1, h2, hne⟩ => hno 2 h1 h2
            ⟨by clear * - hv4; omega, by clear * - hv4 hvw; omega, by decide, hne⟩
          have hC : ¬ (L k ≤ 1 ∧ 1 ≤ U k ∧ 1 ≠ (w : ℤ) - (v : ℤ)) := fun ⟨h1, h2, hne⟩ => hno 1 h1 h2
            ⟨by clear * - hv4; omega, by clear * - hv4 hvw; omega, by decide, hne⟩
          have hD : ¬ (L k ≤ (w : ℤ) - (v : ℤ) - 1 ∧ (w : ℤ) - (v : ℤ) - 1 ≤ U k ∧ 2 ≤ w - v) :=
            fun ⟨h1, h2, h2le⟩ => hno ((w : ℤ) - (v : ℤ) - 1) h1 h2
              ⟨by clear * - h2le hv4; omega, by clear * - hv4 hvw; omega,
               by clear * - h2le; omega, by clear * -; omega⟩
          have hE : ¬ (L k ≤ (w : ℤ) - (v : ℤ) + 1 ∧ (w : ℤ) - (v : ℤ) + 1 ≤ U k ∧ (w : ℤ) - (v : ℤ) + 1 ≤ (w : ℤ) - 2) :=
            fun ⟨h1, h2, hle⟩ => hno ((w : ℤ) - (v : ℤ) + 1) h1 h2
              ⟨by clear * - hv4 hvw; omega, hle, by clear * - hvw; omega, by clear * -; omega⟩
          have hF : ¬ (U k ≤ -1) := fun hle => hno (U k) hLU_le le_rfl
            ⟨hUk, by clear * - hle hv4 hvw; omega, by clear * - hle; omega, by clear * - hle hvw; omega⟩
          have hG : ¬ (1 ≤ L k ∧ L k ≠ (w : ℤ) - (v : ℤ)) := fun ⟨hge, hne⟩ => hno (L k) le_rfl hLU_le
            ⟨by clear * - hge hv4; omega, hLk, by clear * - hge; omega, hne⟩
          clear * - hLk hUk hLU_le hA hB hC hD hE hF hG hv4 hvw; omega
        rcases htie_cases with ⟨hL0, hU0⟩ | ⟨hLwv, _, hv_lt⟩ | ⟨hwv1, hL0, _⟩
        · by_cases hwv : w = v
          · subst w
            exact sb2_tie0_eq hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hb0 hb1 hB_eq hC_eq hk_p hk_le hr_c0 hL0 hU0
          · exact sb2_tie0_lt hp4 hpq_s hB_sum hC_sum hBC_pq hv4 (by clear * - hvw hwv; omega)
              hb0 hb1 hB_eq hC_eq hk_p hk_le hr_c0 hL0
        · exact sb2_tie_wv hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hb0 hb1 hB_eq hC_eq hk_p hk_le hr_c0 hLwv
        · exact sb2_tie0_lt hp4 hpq_s hB_sum hC_sum hBC_pq hv4 (by clear * - hwv1; omega)
            hb0 hb1 hB_eq hC_eq hk_p hk_le hr_c0 hL0
    · push Not at hnojump
      rcases hnojump with ⟨k, hk_lo, hk_lt, hLk_gt, hUk1_lt⟩
      have hk_p : k < p - 1 := by dsimp [k_hi] at hk_lt; clear * - hk_lt; omega
      have hk1_le : k + 1 ≤ lb0 + lb1 := by dsimp [k_hi] at hk_lt; clear * - hk_lt; omega
      have hr_c0 : p - 1 - k ≤ c0 - 1 := by
        dsimp [k_lo, r_hi] at hk_lo
        have : min (p - 1) (c0 - 1) ≤ c0 - 1 := Nat.min_le_right _ _
        clear * - hk_lo this; omega
      have hstep_gen : ∀ (d_extra : ℕ), (k + 1) - min (k + 1) lb0 ≤ min k lb1 + d_extra →
          L k - U (k + 1) ≤ (w : ℤ) - 1 + ((v : ℤ) - 1) + (d_extra : ℤ) := by
        intro d_extra hd
        dsimp only [L, U]
        set r := p - 1 - k
        have hr_eq : p - 1 - (k + 1) = r - 1 := by dsimp [r]; clear * - hk_p; omega
        have h3 : (r - 1) * (v - 1) + (v - 1) = r * (v - 1) := by
          have : (r - 1) + 1 = r := by dsimp [r]; clear * - hk_p; omega
          nlinarith only [this]
        have h4 : (k + 1) * (w - 1) = k * (w - 1) + (w - 1) := by ring
        rw [hr_eq]; clear * - hd h3 h4 hv4 hvw; omega
      have hstep1 : L k - U (k + 1) ≤ (w : ℤ) + ((v : ℤ) - 1) := by
        have := hstep_gen 1 (by clear * - hk1_le; omega)
        clear * - this; omega
      have hLk_or : L k = (w : ℤ) - 1 ∨ L k = (w : ℤ) := by
        clear * - hLk_gt hUk1_lt hstep1; omega
      have hLw_strict : L k = (w : ℤ) → min k lb1 < lb1 := by
        intro hLw
        by_contra hge
        have h0 : (k + 1) - min (k + 1) lb0 ≤ min k lb1 + 0 := by clear * - hk1_le hge; omega
        have hs0 := hstep_gen 0 h0
        clear * - hLw hUk1_lt hs0; omega
      by_cases hwv : w = v
      · subst w
        exact sb2_jump_eq hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hb0 hb1 hB_eq hC_eq
          hk_p (by clear * - hk1_le; omega) hr_c0 hLk_or
      · exact sb2_jump_lt hp4 hpq_s hB_sum hC_sum hBC_pq hv4 (by clear * - hvw hwv; omega) hb0 hb1 hB_eq hC_eq
          hk_p (by clear * - hk1_le; omega) hr_c0 hLk_or hLw_strict
  · push Not at hP_hi
    exact sb2_bad_phi hp4 hpq hpq_s hB_sum hC_sum hB4 hBC_pq hv4 hvw hb0 hb1 hc0 hB_eq hC_eq hP_hi

/-- SB-1 evaluator: given `y` with `r - min r (c0 - 1) ≤ y ≤ min r (c1 - 2)` (`v < w`),
    valid `Δ = (r*(v - 1) + y) - k*(w - 1)`, and no obstruction in `T1`, closes `Realizable2`. -/

private lemma sb1_eval_ok {d p q s w v b0 c0 c1 k y : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = w ::ₘ Multiset.replicate b0 (w - 1))
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hk_p : k ≤ p - 1) (hk_b0 : k ≤ b0 - 1)
    (hy_lo : (p - 1 - k) - min (p - 1 - k) (c0 - 1) ≤ y)
    (hy_hi : y ≤ min (p - 1 - k) (c1 - 2))
    (hvd : ValidDelta w v ((((p - 1 - k) * (v - 1) + y : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)))
    (hno_obs : (k = 0 ∨ p - 1 - k = 0) ∨ (1 ≤ y ∧ y < p - 1 - k) ∨
      (y = 0 ∧ ¬ (v - 1 ∣ w - 1)) ∨ (y = p - 1 - k ∧ ¬ (v ∣ w - 1))) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hry_le : r - y ≤ c0 - 1 := by dsimp [r] at hy_lo ⊢; clear * - hy_lo; omega
  have hy_le_c1 : y ≤ c1 - 2 := by dsimp [r] at hy_hi; clear * - hy_hi; omega
  have hy_le_r : y ≤ r := by dsimp [r] at hy_hi ⊢; clear * - hy_hi; omega
  set B1 := Multiset.replicate k (w - 1)
  set B2 := Multiset.replicate (b0 - k) (w - 1)
  set C1 := Multiset.replicate (r - y) (v - 1) + Multiset.replicate y v
  set C2 := Multiset.replicate (c0 - (r - y)) (v - 1) + Multiset.replicate (c1 - 1 - y) v
  have hB_sp : B = w ::ₘ (B1 + B2) := by
    rw [hB_eq, replicate_split_card b0 k (w - 1) (by clear * - hk_b0; omega)]
  have hC_sp : C = v ::ₘ (C1 + C2) := by
    rw [hC_eq, replicate_split_card c0 (r - y) (v - 1) (by clear * - hry_le hc0; omega),
      replicate_split_card c1 1 v (by clear * - hc1; omega),
      replicate_split_card (c1 - 1) y v (by clear * - hy_le_c1 hc1; omega)]
    simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hB1_s : B1.sum = k * (w - 1) := by simp [B1]
  have hC1_s : C1.sum = r * (v - 1) + y := by
    simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have ha : (r - y) + y = r := by clear * - hy_le_r; omega
    have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
    nlinarith only [ha, hv1]
  have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
      ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉
        B2 + C2 := by
    right; right; intro hmem
    set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
    have h1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hry_le hc0; omega, rfl⟩))))))
    have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hy_le_c1 hc1; omega, rfl⟩))))))
    have hsub := Nat.dvd_sub h2 h1
    rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
    have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
    rcases Multiset.mem_add.mp hmem with h | h
    · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      clear * - hg1 this; omega
    · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      clear * - hg1 this; omega
  have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
      ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
    rcases hno_obs with (hk0 | hr0) | ⟨hy1, hyr⟩ | ⟨hy0, hnd⟩ | ⟨hyr, hnd⟩
    · left; simp [B1, hk0]
    · right; left; have : y = 0 := by clear * - hy_le_r hr0; dsimp [r] at hy_le_r; omega
      simp [C1, r, hr0, this]
    · right; right; intro hmem
      set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
      have h1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by dsimp [r]; clear * - hyr; omega, rfl⟩))))))
      have h2 : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hy1; omega, rfl⟩))))))
      have hsub := Nat.dvd_sub h2 h1
      rw [show v - (v - 1) = 1 by clear * - hv4; omega] at hsub
      have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
      · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
    · by_cases hk0 : k = 0
      · left; simp [B1, hk0]
      · by_cases hr0 : r = 0
        · right; left; simp [C1, hr0, hy0]
        · right; right; intro hmem
          set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
          have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hr0 hy0; omega, rfl⟩))))))
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
          have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
          have hg_ge : v - 1 ≤ g := by
            rcases Multiset.mem_add.mp hmem with h | h
            · simp only [B1, Multiset.mem_replicate] at h; rw [h.2]; clear * - hv4 hv_lt; omega
            · simp only [C1, Multiset.mem_add, Multiset.mem_replicate] at h
              rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (clear * - hEq hv4; omega)
          have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw1; exact hnd hgw1
    · by_cases hk0 : k = 0
      · left; simp [B1, hk0]
      · by_cases hr0 : r = 0
        · right; left; simp [C1, hr0, hyr]
        · right; right; intro hmem
          set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
          have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr0 hyr; dsimp [r] at hr0; omega, rfl⟩))))))
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
          have hg_le : g ≤ v := Nat.le_of_dvd (by clear * - hv4; omega) hgv
          have hg_ge : v ≤ g := by
            rcases Multiset.mem_add.mp hmem with h | h
            · simp only [B1, Multiset.mem_replicate] at h; rw [h.2]; clear * - hv4 hv_lt; omega
            · simp only [C1, Multiset.mem_add, Multiset.mem_replicate] at h
              rcases h with ⟨h0, _⟩ | ⟨_, hEq⟩
              · exfalso; dsimp [r] at h0; clear * - h0 hyr; omega
              · rw [hEq]
          have hg_eq : g = v := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw1; exact hnd hgw1
  have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
    left
    have hB_c : B.card = b0 + 1 := by rw [hB_eq]; simp
    have hC_c : C.card = c0 + c1 := by rw [hC_eq]; simp
    exact ⟨by simp only [B1, C1, Multiset.card_add, Multiset.card_replicate]; dsimp [r]; clear * - hk_p hy_le_r hp4; omega,
      by simp only [B2, C2, Multiset.card_add, Multiset.card_replicate]
         dsimp [r] at hry_le hy_le_r ⊢; clear * - hBC_pq hB_c hC_c hk_p hk_b0 hry_le hy_le_c1 hy_le_r hc0 hc1 hp4; omega⟩
  exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
    hcards hB_ge2 hC_ge2 (by rw [hB1_s, hC1_s]; exact hvd) hT1_ok hT2_ok

private lemma sb1_vd_close {d p q s w v b0 c0 c1 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = w ::ₘ Multiset.replicate b0 (w - 1))
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hk_p : k ≤ p - 1) (hk_b0 : k ≤ b0 - 1) (_hr_le : p - 1 - k ≤ (c0 - 1) + (c1 - 2))
    (hΔ : ∃ Δ : ℤ,
      (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - 1)) : ℕ) : ℤ) -
        ((k * (w - 1) : ℕ) : ℤ) ≤ Δ ∧
      Δ ≤ (((p - 1 - k) * (v - 1) + min (p - 1 - k) (c1 - 2) : ℕ) : ℤ) -
        ((k * (w - 1) : ℕ) : ℤ) ∧
      ValidDelta w v Δ) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  have hBs : w + b0 * (w - 1) = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : c0 * (v - 1) + c1 * v = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  rcases hΔ with ⟨Δ, hL, hU, hvd⟩
  rcases hvd with ⟨hvd_lo, hvd_hi, hvd_ne0, hvd_nediff⟩
  set y := Int.toNat (Δ + ((k * (w - 1) : ℕ) : ℤ) - ((r * (v - 1) : ℕ) : ℤ))
  have hy_lo : r - min r (c0 - 1) ≤ y := by dsimp [y]; clear * - hL; omega
  have hy_hi : y ≤ min r (c1 - 2) := by dsimp [y]; clear * - hU; omega
  have hΔ_eq : (((r * (v - 1) + y : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)) = Δ := by
    dsimp [y]; clear * - hL hU; omega
  have hvd_y : ValidDelta w v ((((r * (v - 1) + y : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ))) := by
    rw [hΔ_eq]; exact ⟨hvd_lo, hvd_hi, hvd_ne0, hvd_nediff⟩
  by_cases hkr0 : k = 0 ∨ r = 0
  · exact sb1_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
      hk_p hk_b0 hy_lo hy_hi hvd_y (Or.inl hkr0)
  · push Not at hkr0; rcases hkr0 with ⟨hk0, hr0⟩
    by_cases hy0 : y = 0
    · by_cases hdvd : v - 1 ∣ w - 1
      · have hc1_3 : 3 ≤ c1 := by
          by_contra hlt; have hc12 : c1 = 2 := by clear * - hlt hc1; omega
          have h1 : d % (v - 1) = 1 := by
            have hd_eq : d = (b0 + 1) * (w - 1) + 1 := by nlinarith only [hBs, hw1]
            rcases hdvd with ⟨t, ht⟩
            rw [hd_eq, ht, show (b0 + 1) * ((v - 1) * t) = ((b0 + 1) * t) * (v - 1) by ring,
              Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          have h2 : d % (v - 1) = 2 := by
            have hd_eq : d = (c0 + 2) * (v - 1) + 2 := by nlinarith only [hCs, hc12, hv1]
            rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
          clear * - h1 h2; omega
        have hΔ_dvd : ((v - 1 : ℕ) : ℤ) ∣ Δ := by
          rcases hdvd with ⟨t, ht⟩
          rw [← hΔ_eq, hy0, add_zero, ht]
          refine ⟨(r : ℤ) - (k : ℤ) * (t : ℤ), ?_⟩; push_cast; ring
        have hΔ_ge : ((v - 1 : ℕ) : ℤ) ≤ Δ := by
          rcases hΔ_dvd with ⟨m, hm⟩
          have hpos : 0 < m := by
            by_contra hle; push Not at hle
            have hm0 : m ≤ -1 := by
              by_contra h0; have : m = 0 := by clear * - hle h0; omega
              rw [this, mul_zero] at hm; exact hvd_ne0 hm
            have : Δ ≤ -((v - 1 : ℕ) : ℤ) := by nlinarith only [hm, hm0, hv4]
            clear * - this hvd_lo hv4; omega
          nlinarith only [hm, hpos, hv4]
        have hΔ_le : Δ + 1 ≤ (w : ℤ) - 2 := by
          rcases hdvd with ⟨t, ht⟩
          rcases hΔ_dvd with ⟨m, hm⟩
          have hm_lt : m < (t : ℤ) := by
            by_contra hge; push Not at hge
            have : ((w - 1 : ℕ) : ℤ) ≤ Δ := by rw [hm, ht]; push_cast; nlinarith only [hge, hv4]
            clear * - this hvd_hi hv4 hv_lt; omega
          have hm_le : m ≤ (t : ℤ) - 1 := by clear * - hm_lt; omega
          have : Δ ≤ ((w - 1 : ℕ) : ℤ) - ((v - 1 : ℕ) : ℤ) := by
            rw [hm, ht]; push_cast; nlinarith only [hm_le, hv4]
          clear * - this hv4 hv_lt; omega
        have hnot_wv : Δ + 1 ≠ (w : ℤ) - (v : ℤ) := by
          intro heq
          rcases hdvd with ⟨t, ht⟩
          have hwv_dvd : ((v - 1 : ℕ) : ℤ) ∣ (w : ℤ) - (v : ℤ) := by
            refine ⟨(t : ℤ) - 1, ?_⟩
            have : (w : ℤ) - (v : ℤ) = ((w - 1 : ℕ) : ℤ) - ((v - 1 : ℕ) : ℤ) := by
              clear * - hv4 hv_lt; omega
            rw [this, ht]; push_cast; ring
          have h1d : ((v - 1 : ℕ) : ℤ) ∣ 1 := by
            have := dvd_sub (heq ▸ hwv_dvd) hΔ_dvd
            rwa [show Δ + 1 - Δ = 1 by ring] at this
          have := Int.le_of_dvd (by decide) h1d; clear * - this hv4; omega
        have hvd1 : ValidDelta w v ((((r * (v - 1) + 1 : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ))) := by
          have heq1 : (((r * (v - 1) + 1 : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)) = Δ + 1 := by
            rw [← hΔ_eq, hy0]; push_cast; ring
          rw [heq1]
          exact ⟨by clear * - hΔ_ge hv4; omega, hΔ_le, by clear * - hΔ_ge hv4; omega, hnot_wv⟩
        refine sb1_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
          hk_p hk_b0 (by clear * - hy_lo hy0; omega) (by clear * - hr0 hc1_3; omega) hvd1 ?_
        by_cases hr1 : r = 1
        · right; right; right; refine ⟨hr1.symm, fun _ => ?_⟩
          have h1 : r * (v - 1) ≤ w - 1 := by rw [hr1, one_mul]; clear * - hv4 hv_lt; omega
          have h2 : w - 1 ≤ k * (w - 1) := by
            have : 1 * (w - 1) ≤ k * (w - 1) := Nat.mul_le_mul_right _ (by clear * - hk0; omega)
            simpa using this
          rw [← hΔ_eq, hy0, add_zero] at hΔ_ge; clear * - h1 h2 hΔ_ge hv4; omega
        · right; left; clear * - hr0 hr1; omega
      · exact sb1_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
          hk_p hk_b0 hy_lo hy_hi hvd_y (Or.inr (Or.inr (Or.inl ⟨hy0, hdvd⟩)))
    · by_cases hyr : y = r
      · by_cases hdvd : v ∣ w - 1
        · have hc0_2 : 2 ≤ c0 := by
            by_contra hlt; have hc01 : c0 = 1 := by clear * - hlt hc0; omega
            have h1 : d % v = 1 := by
              have hd_eq : d = (b0 + 1) * (w - 1) + 1 := by nlinarith only [hBs, hw1]
              rcases hdvd with ⟨t, ht⟩
              rw [hd_eq, ht, show (b0 + 1) * (v * t) = ((b0 + 1) * t) * v by ring,
                Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
            have h2 : d % v = v - 1 := by
              have hd_eq : d = c1 * v + (v - 1) := by nlinarith only [hCs, hc01]
              rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
            clear * - h1 h2 hv4; omega
          have hΔ_dvd : (v : ℤ) ∣ Δ := by
            rcases hdvd with ⟨t, ht⟩
            rw [← hΔ_eq, hyr, show r * (v - 1) + r = r * v by nlinarith only [hv1], ht]
            refine ⟨(r : ℤ) - (k : ℤ) * (t : ℤ), ?_⟩; push_cast; ring
          have hΔ_ge : (v : ℤ) ≤ Δ := by
            rcases hΔ_dvd with ⟨m, hm⟩
            have hpos : 0 < m := by
              by_contra hle; push Not at hle
              have hm0 : m ≤ -1 := by
                by_contra h0; have : m = 0 := by clear * - hle h0; omega
                rw [this, mul_zero] at hm; exact hvd_ne0 hm
              have : Δ ≤ -(v : ℤ) := by nlinarith only [hm, hm0, hv4]
              clear * - this hvd_lo hv4; omega
            nlinarith only [hm, hpos, hv4]
          have hnot_wv : Δ - 1 ≠ (w : ℤ) - (v : ℤ) := by
            intro heq
            rcases hdvd with ⟨t, ht⟩
            have h2d : (v : ℤ) ∣ 2 := by
              have hw1d : (v : ℤ) ∣ (w : ℤ) - (v : ℤ) - 1 := by
                refine ⟨(t : ℤ) - 1, ?_⟩
                have : (w : ℤ) - (v : ℤ) - 1 = ((w - 1 : ℕ) : ℤ) - (v : ℤ) := by clear * - hv4 hv_lt; omega
                rw [this, ht]; push_cast; ring
              have hsub := dvd_sub hΔ_dvd hw1d
              have : Δ - ((w : ℤ) - (v : ℤ) - 1) = 2 := by clear * - heq; omega
              rwa [this] at hsub
            have := Int.le_of_dvd (by decide) h2d; clear * - this hv4; omega
          have hvd1 : ValidDelta w v ((((r * (v - 1) + (r - 1) : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ))) := by
            have heq1 : (((r * (v - 1) + (r - 1) : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)) = Δ - 1 := by
              rw [← hΔ_eq, hyr]; clear * - hr0; omega
            rw [heq1]
            exact ⟨by clear * - hΔ_ge hv4; omega, by clear * - hvd_hi; omega, by clear * - hΔ_ge hv4; omega, hnot_wv⟩
          refine sb1_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
            hk_p hk_b0 (by clear * - hc0_2 hr0; omega) (by clear * - hy_hi hyr hr0; omega) hvd1 ?_
          by_cases hr1 : r = 1
          · exfalso
            have h1 : r * (v - 1) + r = v := by rw [hr1]; clear * - hv4; omega
            have h2 : v ≤ k * (w - 1) := by
              have : 1 * (w - 1) ≤ k * (w - 1) := Nat.mul_le_mul_right _ (by clear * - hk0; omega)
              clear * - this hv4 hv_lt; omega
            rw [← hΔ_eq, hyr, h1] at hΔ_ge; clear * - h2 hΔ_ge hv4; omega
          · right; left; clear * - hr0 hr1; omega
        · exact sb1_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
            hk_p hk_b0 hy_lo hy_hi hvd_y (Or.inr (Or.inr (Or.inr ⟨hyr, hdvd⟩)))
      · exact sb1_eval_ok hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
          hk_p hk_b0 hy_lo hy_hi hvd_y (Or.inr (Or.inl ⟨by clear * - hy0; omega, by clear * - hyr hy_hi; dsimp [r] at hy_hi; omega⟩))

private lemma sb1_jump_close {d p q s w v b0 c0 c1 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = w ::ₘ Multiset.replicate b0 (w - 1))
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hk_p : k < p - 1) (hk_b0 : k + 1 ≤ b0 - 1) (hr_le : p - 1 - k ≤ (c0 - 1) + (c1 - 2))
    (hLk : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - 1)) : ℕ) : ℤ) -
        ((k * (w - 1) : ℕ) : ℤ) = (w : ℤ) - 1 ∨
      (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - 1)) : ℕ) : ℤ) -
        ((k * (w - 1) : ℕ) : ℤ) = (w : ℤ))
    (hLw_c0 : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - 1)) : ℕ) : ℤ) -
        ((k * (w - 1) : ℕ) : ℤ) = (w : ℤ) → c0 = 1) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set kc := r - 1
  set y0 := r - min r (c0 - 1)
  have hBs : w + b0 * (w - 1) = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : c0 * (v - 1) + c1 * v = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by dsimp [r]; clear * - hlt hk_p; omega
    have hy_le1 : y0 ≤ 1 := by dsimp [y0]; clear * - hr1; omega
    rw [hr1, one_mul] at hLk
    by_cases hk0 : k = 0
    · dsimp [r] at hr1; clear * - hk0 hr1 hp4; omega
    · have : w - 1 ≤ k * (w - 1) := by
        have := Nat.mul_le_mul_right (w - 1) (show 1 ≤ k by clear * - hk0; omega)
        simpa using this
      clear * - hLk hy_le1 this hv4 hv_lt; omega
  have hkc1 : 1 ≤ kc := by clear * - hr2; omega
  have hB_c : b0 + 1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + c1 = C.card := by rw [hC_eq]; simp
  have hrc : kc * (v - 1) + (v - 1) = r * (v - 1) := by
    have ha : kc + 1 = r := by dsimp [kc]; clear * - hr2; omega
    nlinarith only [ha]
  have hclose : ∀ (y1 y2 w1 w2 y : ℕ), 2 ≤ y1 → 2 ≤ y2 → y1 + y2 = 2 * v - 1 →
      1 ≤ w1 → 1 ≤ w2 → y1 + w1 = w → y2 + w2 = w - 1 →
      y ≤ kc → kc - y ≤ c0 - 1 → y ≤ c1 - 1 →
      w1 + k * (w - 1) = kc * (v - 1) + y →
      (k = 0 ∨ (w1 ::ₘ (Multiset.replicate k (w - 1) +
        (Multiset.replicate (kc - y) (v - 1) + Multiset.replicate y v))).gcd ∉
        Multiset.replicate k (w - 1) + (Multiset.replicate (kc - y) (v - 1) + Multiset.replicate y v)) →
      (w2 ::ₘ (Multiset.replicate (b0 - 1 - k) (w - 1) +
        (Multiset.replicate (c0 - 1 - (kc - y)) (v - 1) + Multiset.replicate (c1 - 1 - y) v))).gcd ∉
        Multiset.replicate (b0 - 1 - k) (w - 1) +
          (Multiset.replicate (c0 - 1 - (kc - y)) (v - 1) + Multiset.replicate (c1 - 1 - y) v) →
      Realizable2 d p q s B C := by
    intro y1 y2 w1 w2 y hy1 hy2 hy_s hw1_1 hw2_1 hy1w hy2w hy_kc hky_c0 hy_c1 hbal1 hT1 hT2
    set B1 := Multiset.replicate k (w - 1)
    set B2 := Multiset.replicate (b0 - 1 - k) (w - 1)
    set C1 := Multiset.replicate (kc - y) (v - 1) + Multiset.replicate y v
    set C2 := Multiset.replicate (c0 - 1 - (kc - y)) (v - 1) + Multiset.replicate (c1 - 1 - y) v
    have hB_c4 : B = (y1 + w1) ::ₘ (y2 + w2) ::ₘ (B1 + B2) := by
      rw [hy1w, hy2w, hB_eq, replicate_split_card b0 1 (w - 1) (by clear * - hk_b0; omega),
        replicate_split_card (b0 - 1) k (w - 1) (by clear * - hk_b0; omega)]
      simp only [B1, B2, Multiset.replicate_one, ← Multiset.singleton_add]
    have hC_c4 : C = v ::ₘ (v - 1) ::ₘ (C1 + C2) := by
      rw [hC_eq, replicate_split_card c0 1 (v - 1) hc0,
        replicate_split_card (c0 - 1) (kc - y) (v - 1) hky_c0,
        replicate_split_card c1 1 v (by clear * - hc1; omega),
        replicate_split_card (c1 - 1) y v hy_c1]
      simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hB1s : B1.sum = k * (w - 1) := by simp [B1]
    have hC1s : C1.sum = kc * (v - 1) + y := by
      simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha : (kc - y) + y = kc := by clear * - hy_kc; omega
      nlinarith only [ha, hv1]
    have hd_eq : y1 + y2 + (w1 + B1.sum) + (w2 + B2.sum) = d := by
      have := congrArg Multiset.sum hB_c4
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this; omega
    have hB2s : w2 + B2.sum = C2.sum := by
      have := congrArg Multiset.sum hC_c4
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at this
      clear * - this hd_eq hy_s hbal1 hB1s hC1s hv4; omega
    have hB1_3 : ∀ u ∈ B1, 3 ≤ u := fun u hu => by
      simp only [B1, Multiset.mem_replicate] at hu; rw [hu.2]; clear * - hv4 hv_lt; omega
    have hB2_3 : ∀ u ∈ B2, 3 ≤ u := fun u hu => by
      simp only [B2, Multiset.mem_replicate] at hu; rw [hu.2]; clear * - hv4 hv_lt; omega
    have hC1_3 : ∀ u ∈ C1, 3 ≤ u := fun u hu => by
      simp only [C1, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
    have hC2_3 : ∀ u ∈ C2, 3 ≤ u := fun u hu => by
      simp only [C2, Multiset.mem_add, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
    have hC1_ne : C1 ≠ 0 := fun h0 => by
      have := congrArg Multiset.card h0; simp [C1] at this; clear * - this hy_kc hkc1; omega
    have hC2_ne : C2 ≠ 0 := fun h0 => by
      have := congrArg Multiset.card h0; simp only [C2, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
      dsimp [kc, r] at this hy_kc hky_c0 hr2
      clear * - this hr_le hy_kc hky_c0 hy_c1 hc0 hc1 hr2; omega
    have ht1 : HasMultiTree (w1 + B1.sum) (w1 ::ₘ B1) C1 := by
      rcases hT1 with hk0 | hgn1
      · have hB10 : B1 = 0 := by simp [B1, hk0]
        rw [hB10, Multiset.sum_zero] at hB1s
        rw [hB10, Multiset.sum_zero, add_zero]
        exact hasMultiTree_of_star_or_pair hw1_1 hC1_ne (by simp)
          (fun u hu => by have := hC1_3 u hu; clear * - this; omega) rfl
          (by clear * - hbal1 hB1s hC1s; omega) (Or.inl rfl)
      · exact hasMultiTree_cons_of_gcd_not_mem hw1_1 hC1_ne
          (fun u hu => by have := hB1_3 u hu; clear * - this; omega)
          (fun u hu => by have := hC1_3 u hu; clear * - this; omega)
          rfl (by clear * - hbal1 hB1s hC1s; omega) hgn1
    have ht2 : HasMultiTree (w2 + B2.sum) (w2 ::ₘ B2) C2 :=
      hasMultiTree_cons_of_gcd_not_mem hw2_1 hC2_ne
        (fun u hu => by have := hB2_3 u hu; clear * - this; omega)
        (fun u hu => by have := hC2_3 u hu; clear * - this; omega)
        rfl hB2s.symm hT2
    exact glue_c4_yy hy1 hy2 (by clear * - hv4; omega) (by clear * - hv4; omega)
      (by clear * - hy_s hv4; omega) hB_c4 hC_c4 hd_eq hpq_s
      (by simp only [B1, C1, Multiset.card_add, Multiset.card_replicate]
          dsimp [kc, r]; clear * - hy_kc hk_p hr2 hp4; omega)
      (by simp only [B2, C2, Multiset.card_add, Multiset.card_replicate]
          dsimp [kc, r]; clear * - hBC_pq hB_c hC_c hy_kc hky_c0 hy_c1 hk_b0 hc0 hc1 hr2 hk_p hp4; omega)
      (by have hb3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hB1_3 u hu; clear * - this; omega)
          have hc3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hC1_3 u hu; clear * - this; omega)
          clear * - hb3 hc3 hbal1 hB1s hC1s hw1_1; omega)
      (by have hb3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hB2_3 u hu; clear * - this; omega)
          have hc3 := multiset_sum_ge_mul_card_comm (fun u hu => by have := hC2_3 u hu; clear * - this; omega)
          clear * - hb3 hc3 hB2s hw2_1; omega)
      ht1 ht2
  by_cases hc01 : c0 = 1
  · have hnd_v : ¬ (v ∣ w - 1) := fun ⟨t, ht⟩ => by
      have h1 : d % v = 1 := by
        have hd_eq : d = (b0 + 1) * (w - 1) + 1 := by nlinarith only [hBs, hw1]
        rw [hd_eq, ht, show (b0 + 1) * (v * t) = ((b0 + 1) * t) * v by ring,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
      have h2 : d % v = v - 1 := by
        have hd_eq : d = c1 * v + (v - 1) := by nlinarith only [hCs, hc01]
        rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
      clear * - h1 h2 hv4; omega
    have hwv2 : v + 2 ≤ w := by
      by_contra hlt; have hwv1 : w = v + 1 := by clear * - hlt hv_lt; omega
      exact hnd_v ⟨1, by clear * - hwv1; omega⟩
    have hy0_r : y0 = r := by dsimp [y0]; rw [hc01]; simp
    rcases hLk with h1 | h2
    · refine hclose (v + 1) (v - 2) (w - v - 1) (w - v + 1) kc
        (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
        (by clear * - hwv2; omega) (by clear * - hv_lt; omega)
        (by clear * - hwv2; omega) (by clear * - hv4 hv_lt; omega)
        le_rfl (by simp) (by dsimp [kc]; clear * - hr_le hc01 hr2; omega)
        (by rw [hy0_r] at h1; clear * - h1 hrc hv4 hwv2 hr2; omega) ?_ ?_
      · by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; intro hmem
          set g := ((w - v - 1) ::ₘ (Multiset.replicate k (w - 1) +
            (Multiset.replicate (kc - kc) (v - 1) + Multiset.replicate kc v))).gcd
          have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hkc1; omega, rfl⟩))))))
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
          have hg_le : g ≤ v := Nat.le_of_dvd (by clear * - hv4; omega) hgv
          have hg_ge : v ≤ g := by
            simp only [Nat.sub_self, Multiset.replicate_zero, zero_add, Multiset.mem_add, Multiset.mem_replicate] at hmem
            rcases hmem with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (clear * - hEq hv4 hv_lt; omega)
          have hg_eq : g = v := by clear * - hg_le hg_ge; omega
          rw [hg_eq] at hgw1; exact hnd_v hgw1
      · intro hmem
        set g := ((w - v + 1) ::ₘ (Multiset.replicate (b0 - 1 - k) (w - 1) +
          (Multiset.replicate (c0 - 1 - (kc - kc)) (v - 1) + Multiset.replicate (c1 - 1 - kc) v))).gcd
        have hgw2 : g ∣ w - v + 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨by clear * - hk_b0; omega, rfl⟩))))
        have hd_v2 : g ∣ v - 2 := by
          have := Nat.dvd_sub hgw1 hgw2
          rwa [show (w - 1) - (w - v + 1) = v - 2 by clear * - hwv2 hv4; omega] at this
        have hg_le : g ≤ v - 2 := Nat.le_of_dvd (by clear * - hv4; omega) hd_v2
        simp only [Nat.sub_self, hc01, Multiset.replicate_zero, zero_add, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (clear * - hEq hg_le hv4 hv_lt; omega)
    · refine hclose v (v - 1) (w - v) (w - v) kc
        (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
        (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
        (by clear * - hv_lt; omega) (by clear * - hv4 hv_lt; omega)
        le_rfl (by simp) (by dsimp [kc]; clear * - hr_le hc01 hr2; omega)
        (by rw [hy0_r] at h2; clear * - h2 hrc hv4 hv_lt hr2; omega) ?_ ?_
      · by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; intro hmem
          set g := ((w - v) ::ₘ (Multiset.replicate k (w - 1) +
            (Multiset.replicate (kc - kc) (v - 1) + Multiset.replicate kc v))).gcd
          have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hkc1; omega, rfl⟩))))))
          have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
          have hgw : g ∣ w := by
            have := Nat.dvd_add hgwv hgv
            rwa [show (w - v) + v = w by clear * - hv_lt; omega] at this
          have h1d := Nat.dvd_sub hgw hgw1
          rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
          have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
          simp only [Nat.sub_self, Multiset.replicate_zero, zero_add, Multiset.mem_add, Multiset.mem_replicate] at hmem
          rcases hmem with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (clear * - hEq hg1 hv4 hv_lt; omega)
      · intro hmem
        set g := ((w - v) ::ₘ (Multiset.replicate (b0 - 1 - k) (w - 1) +
          (Multiset.replicate (c0 - 1 - (kc - kc)) (v - 1) + Multiset.replicate (c1 - 1 - kc) v))).gcd
        have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp [kc]; clear * - hr_le hc01 hr2 hc1; omega, rfl⟩))))))
        have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨by clear * - hk_b0; omega, rfl⟩))))
        have hgw : g ∣ w := by
          have := Nat.dvd_add hgwv hgv
          rwa [show (w - v) + v = w by clear * - hv_lt; omega] at this
        have h1d := Nat.dvd_sub hgw hgw1
        rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
        have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        simp only [Nat.sub_self, hc01, Multiset.replicate_zero, zero_add, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (clear * - hEq hg1 hv4 hv_lt; omega)
  · have hc0_2 : 2 ≤ c0 := by clear * - hc0 hc01; omega
    have h1 : (((r * (v - 1) + y0 : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)) = (w : ℤ) - 1 := by
      rcases hLk with h | h
      · exact h
      · exact absurd (hLw_c0 h) hc01
    have hy0_le_kc : y0 ≤ kc := by dsimp [y0, kc]; clear * - hc0_2 hr2; omega
    have hky0 : kc - y0 ≤ c0 - 1 := by dsimp [y0, kc]; clear * - hc0_2 hr2; omega
    have hy0_c1 : y0 ≤ c1 - 2 := by dsimp [y0]; clear * - hr_le; omega
    by_cases hbad : y0 = 0 ∧ v - 1 ∣ w - 1
    · have hwv2 : v + 2 ≤ w := by
        rcases hbad.2 with ⟨t, ht⟩
        have ht2 : 2 ≤ t := by
          by_contra hlt; have ht1 : t ≤ 1 := by clear * - hlt; omega
          have hle : (v - 1) * t ≤ (v - 1) * 1 := Nat.mul_le_mul_left _ ht1
          clear * - ht hle hv4 hv_lt; omega
        have hge : (v - 1) * 2 ≤ (v - 1) * t := Nat.mul_le_mul_left _ ht2
        clear * - ht hge hv4; omega
      refine hclose (v - 1) v (w - v + 1) (w - v - 1) 1
        (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
        (by clear * - hv_lt; omega) (by clear * - hwv2; omega)
        (by clear * - hv4 hv_lt; omega) (by clear * - hwv2; omega)
        hkc1 (by dsimp [kc]; dsimp [y0] at hbad; clear * - hbad hc0_2 hr2; omega)
        (by clear * - hc1; omega)
        (by rw [hbad.1, add_zero] at h1; clear * - h1 hrc hv4 hv_lt; omega) ?_ ?_
      · by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; intro hmem
          set g := ((w - v + 1) ::ₘ (Multiset.replicate k (w - 1) +
            (Multiset.replicate (kc - 1) (v - 1) + Multiset.replicate 1 v))).gcd
          have hgw1' : g ∣ w - v + 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
          have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))))))
          have h2d : g ∣ 2 := by
            have hsum := Nat.dvd_add hgw1' hgv
            rw [show (w - v + 1) + v = w + 1 by clear * - hv_lt; omega] at hsum
            have := Nat.dvd_sub hsum hgw1
            rwa [show (w + 1) - (w - 1) = 2 by clear * - hv4 hv_lt; omega] at this
          have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) h2d
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
          rcases hmem with ⟨_, hEq⟩ | (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> (clear * - hEq hg2 hv4 hv_lt; omega)
      · intro hmem
        set g := ((w - v - 1) ::ₘ (Multiset.replicate (b0 - 1 - k) (w - 1) +
          (Multiset.replicate (c0 - 1 - (kc - 1)) (v - 1) + Multiset.replicate (c1 - 1 - 1) v))).gcd
        have hgw2 : g ∣ w - v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨by clear * - hk_b0; omega, rfl⟩))))
        have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr
            ⟨by dsimp [kc]; dsimp [y0] at hbad; clear * - hbad hr2 hc0_2; omega, rfl⟩))))))
        have hgv : g ∣ v := by
          have := Nat.dvd_sub hgw1 hgw2
          rwa [show (w - 1) - (w - v - 1) = v by clear * - hwv2 hv4; omega] at this
        have h1d := Nat.dvd_sub hgv hgv1
        rw [show v - (v - 1) = 1 by clear * - hv4; omega] at h1d
        have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with ⟨_, hEq⟩ | (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> (clear * - hEq hg1 hv4 hv_lt; omega)
    · refine hclose v (v - 1) (w - v) (w - v) y0
        (by clear * - hv4; omega) (by clear * - hv4; omega) (by clear * - hv4; omega)
        (by clear * - hv_lt; omega) (by clear * - hv_lt; omega)
        (by clear * - hv_lt; omega) (by clear * - hv4 hv_lt; omega)
        hy0_le_kc hky0 (by clear * - hy0_c1 hc1; omega)
        (by clear * - h1 hrc hv4 hv_lt; omega) ?_ ?_
      · by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; intro hmem
          set g := ((w - v) ::ₘ (Multiset.replicate k (w - 1) +
            (Multiset.replicate (kc - y0) (v - 1) + Multiset.replicate y0 v))).gcd
          have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
          have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
          by_cases hy00 : y0 = 0
          · have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hkc1 hy00; omega, rfl⟩))))))
            have hg_le : g ≤ v - 1 := Nat.le_of_dvd (by clear * - hv4; omega) hgv1
            have hg_ge : v - 1 ≤ g := by
              simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
              rcases hmem with ⟨_, hEq⟩ | (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> (clear * - hEq hv4 hv_lt; omega)
            have hg_eq : g = v - 1 := by clear * - hg_le hg_ge; omega
            rw [hg_eq] at hgw1; exact hbad ⟨hy00, hgw1⟩
          · have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
              (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hy00, rfl⟩))))))
            have hgw : g ∣ w := by
              have := Nat.dvd_add hgwv hgv
              rwa [show (w - v) + v = w by clear * - hv_lt; omega] at this
            have h1d := Nat.dvd_sub hgw hgw1
            rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
            have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
            simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
            rcases hmem with ⟨_, hEq⟩ | (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> (clear * - hEq hg1 hv4 hv_lt; omega)
      · intro hmem
        set g := ((w - v) ::ₘ (Multiset.replicate (b0 - 1 - k) (w - 1) +
          (Multiset.replicate (c0 - 1 - (kc - y0)) (v - 1) + Multiset.replicate (c1 - 1 - y0) v))).gcd
        have hgwv : g ∣ w - v := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨by clear * - hk_b0; omega, rfl⟩))))
        have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hy0_c1 hc1; omega, rfl⟩))))))
        have hgw : g ∣ w := by
          have := Nat.dvd_add hgwv hgv
          rwa [show (w - v) + v = w by clear * - hv_lt; omega] at this
        have h1d := Nat.dvd_sub hgw hgw1
        rw [show w - (w - 1) = 1 by clear * - hv4 hv_lt; omega] at h1d
        have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with ⟨_, hEq⟩ | (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> (clear * - hEq hg1 hv4 hv_lt; omega)

/-- SB-1 tie helper (`L(k) = 0`): closed by 1-element swap into `Δ = ±1`
    (or `multiTree_edge_tt_of_const_left` on `C1` when `w = v + 1, y = 0`). -/

private lemma sb1_tie0 {d p q s w v b0 c0 c1 k : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = w ::ₘ Multiset.replicate b0 (w - 1))
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (hk_p : k ≤ p - 1) (hk_b0 : k ≤ b0 - 1) (hr_le : p - 1 - k ≤ (c0 - 1) + (c1 - 2))
    (hL0 : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - 1)) : ℕ) : ℤ) -
      ((k * (w - 1) : ℕ) : ℤ) = 0) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set y := r - min r (c0 - 1)
  have hB_c : b0 + 1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + c1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + 1 + c0 + c1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hL0' : r * (v - 1) + y = k * (w - 1) := Int.ofNat_inj.mp (sub_eq_zero.mp hL0)
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by clear * - h0; omega
    have hkp : k = p - 1 := by dsimp [r] at hr0; clear * - hr0 hk_p; omega
    have hy0 : y = 0 := by dsimp [y]; clear * - hr0; omega
    rw [hr0, hkp, hy0, zero_mul, add_zero] at hL0'
    have : 3 * 3 ≤ (p - 1) * (w - 1) := Nat.mul_le_mul (by clear * - hp4; omega) (by clear * - hv4 hv_lt; omega)
    clear * - hL0' this; omega
  have hk1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
    rw [hk0, zero_mul] at hL0'
    have : 1 * 3 ≤ r * (v - 1) := Nat.mul_le_mul hr1 (by clear * - hv4; omega)
    clear * - hL0' this; omega
  have hry_le : r - y ≤ c0 - 1 := by dsimp [y]; clear * -; omega
  have hy_le_c1 : y ≤ c1 - 2 := by dsimp [y]; clear * - hr_le; omega
  have hy_le_r : y ≤ r := by dsimp [y]; clear * -; omega
  by_cases hy1 : 1 ≤ y
  · -- Swap one v in C1 with one (v - 1) in C2 -> Δ = -1 (ValidDelta for all v < w)!
    set B1 := Multiset.replicate k (w - 1)
    set B2 := Multiset.replicate (b0 - k) (w - 1)
    set C1 := Multiset.replicate (r - (y - 1)) (v - 1) + Multiset.replicate (y - 1) v
    set C2 := Multiset.replicate (c0 - (r - (y - 1))) (v - 1) + Multiset.replicate (c1 - 1 - (y - 1)) v
    have hB_sp : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, replicate_split_card b0 k (w - 1) (by clear * - hk_b0; omega)]
    have hC_sp : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, replicate_split_card c0 (r - (y - 1)) (v - 1) (by clear * - hry_le hc0 hy1 hy_le_r; omega),
        replicate_split_card c1 1 v (by clear * - hc1; omega),
        replicate_split_card (c1 - 1) (y - 1) v (by clear * - hy_le_c1 hc1; omega)]
      simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hB1s : B1.sum = k * (w - 1) := by simp [B1]
    have hC1s : C1.sum + 1 = r * (v - 1) + y := by
      simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha : (r - (y - 1)) + (y - 1) = r := by clear * - hy_le_r; omega
      have hb : (y - 1) + 1 = y := by clear * - hy1; omega
      nlinarith only [ha, hb, hv1]
    have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      rw [hB1s]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hC1s hL0' hv4 hv_lt; omega)
    have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
        ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
      right; right; intro hmem
      have h1d : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∣ 1 := by
        rw [show Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) = 1 by rw [hB1s]; clear * - hC1s hL0'; omega]
        exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B1 + C1))
      have hg1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
      · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
        clear * - hg1 this; omega
    have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
        ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
      right; right; intro hmem
      set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
      have hd_eq : Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) = w - v + 1 := by
        rw [hB1s]; clear * - hC1s hL0' hv_lt; omega
      have hgd : g ∣ w - v + 1 := by
        rw [← hd_eq]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_replicate.mpr ⟨by clear * - hk_b0 hk1; omega, rfl⟩))))
      have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hy_le_c1 hc1; omega, rfl⟩))))))
      have h2d : g ∣ 2 := by
        have hsum := Nat.dvd_add hgd hgv
        rw [show (w - v + 1) + v = w + 1 by clear * - hv_lt; omega] at hsum
        have := Nat.dvd_sub hsum hgw1
        rwa [show (w + 1) - (w - 1) = 2 by clear * - hv4 hv_lt; omega] at this
      have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) h2d
      rcases Multiset.mem_add.mp hmem with h | h
      · have : 3 ≤ g := by simp only [B2, Multiset.mem_replicate] at h; rw [h.2]; clear * - hv4 hv_lt; omega
        clear * - hg2 this; omega
      · have : 3 ≤ g := by
          simp only [C2, Multiset.mem_add, Multiset.mem_replicate] at h
          rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [hEq]; clear * - hv4; omega)
        clear * - hg2 this; omega
    exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
      (Or.inl ⟨by simp [B1, C1]; dsimp [r]; clear * - hk_p hy_le_r hp4; omega,
        by simp [B2, C2]; dsimp [r] at hry_le hy_le_r ⊢
           clear * - hcard_sum hk_p hk_b0 hry_le hy_le_c1 hy_le_r hy1 hc0 hc1 hp4; omega⟩)
      hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
  · have hy0 : y = 0 := by clear * - hy1; omega
    by_cases hwv2 : v + 2 ≤ w
    · -- Swap one (v - 1) in C1 with one v in C2 -> Δ = +1 (ValidDelta since w >= v + 2)!
      set B1 := Multiset.replicate k (w - 1)
      set B2 := Multiset.replicate (b0 - k) (w - 1)
      set C1 := v ::ₘ Multiset.replicate (r - 1) (v - 1)
      set C2 := Multiset.replicate (c0 - (r - 1)) (v - 1) + Multiset.replicate (c1 - 2) v
      have hB_sp : B = w ::ₘ (B1 + B2) := by
        rw [hB_eq, replicate_split_card b0 k (w - 1) (by clear * - hk_b0; omega)]
      have hC_sp : C = v ::ₘ (C1 + C2) := by
        rw [hC_eq, replicate_split_card c0 (r - 1) (v - 1) (by clear * - hry_le hy0 hc0; omega),
          replicate_split_card c1 2 v hc1]
        simp only [C1, C2, show Multiset.replicate 2 v = v ::ₘ {v} from rfl, ← Multiset.singleton_add]; abel
      have hB1s : B1.sum = k * (w - 1) := by simp [B1]
      have hC1s : C1.sum = r * (v - 1) + 1 := by
        simp only [C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have ha : (r - 1) + 1 = r := by clear * - hr1; omega
        nlinarith only [ha, hv1]
      have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
        rw [hy0, add_zero] at hL0'; rw [hB1s, hC1s, hL0']
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hv4 hwv2; omega)
      have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
          ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
        right; right; intro hmem
        have h1d : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∣ 1 := by
          rw [hy0, add_zero] at hL0'
          rw [show Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) = 1 by rw [hB1s, hC1s, hL0']; omega]
          exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B1 + C1))
        have hg1 : ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        rcases Multiset.mem_add.mp hmem with h | h
        · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
        · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
      have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
          ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
        right; right; intro hmem
        set g := ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd
        have hd_eq : Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) = w - v - 1 := by
          rw [hy0, add_zero] at hL0'; rw [hB1s, hC1s, hL0']; clear * - hwv2; omega
        have hgd : g ∣ w - v - 1 := by
          rw [← hd_eq]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨by clear * - hk_b0 hk1; omega, rfl⟩))))
        have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hry_le hy0 hc0; omega, rfl⟩))))))
        have h1d : g ∣ 1 := by
          have hsum := Nat.dvd_add hgd hgv1
          rw [show (w - v - 1) + (v - 1) = w - 2 by clear * - hwv2 hv4; omega] at hsum
          have := Nat.dvd_sub hgw1 hsum
          rwa [show (w - 1) - (w - 2) = 1 by clear * - hwv2 hv4; omega] at this
        have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        rcases Multiset.mem_add.mp hmem with h | h
        · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
          clear * - hg1 this; omega
        · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
          clear * - hg1 this; omega
      exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
        (Or.inl ⟨by simp [B1, C1]; dsimp [r]; clear * - hk_p hr1 hp4; omega,
          by simp [B2, C2]; dsimp [r] at hry_le ⊢
             clear * - hcard_sum hk_p hk_b0 hry_le hy0 hr1 hc0 hc1 hp4; omega⟩)
        hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
    · -- w = v + 1, y = 0: C1 = (v - 1)^r, B1 = v^k -> multiTree_edge_tt_of_const_left on C1!
      have hwv1 : w = v + 1 := by clear * - hv_lt hwv2; omega
      rw [hy0, add_zero, show w - 1 = v by clear * - hwv1; omega] at hL0'
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1' : k = 1 := by clear * - hlt hk1; omega
        rw [hk1', one_mul] at hL0'
        have hr2 : 2 ≤ r := by
          by_contra hlt2; have : r = 1 := by clear * - hlt2 hr1; omega
          rw [this, one_mul] at hL0'; clear * - hL0' hv4; omega
        have : 2 * (v - 1) ≤ r * (v - 1) := Nat.mul_le_mul_right _ hr2
        clear * - this hL0' hv4; omega
      have hr2 : 2 ≤ r := by
        by_contra hlt; have : r = 1 := by clear * - hlt hr1; omega
        rw [this, one_mul] at hL0'
        have : 2 * v ≤ k * v := Nat.mul_le_mul_right _ hk2
        clear * - this hL0' hv4; omega
      set B1 := Multiset.replicate k (w - 1)
      set B2 := Multiset.replicate (b0 - k) (w - 1)
      set C1 := Multiset.replicate r (v - 1)
      set C2 := Multiset.replicate (c0 - r) (v - 1) + Multiset.replicate (c1 - 1) v
      have hB_sp : B = w ::ₘ (B2 + B1) := by
        rw [hB_eq, replicate_split_card b0 k (w - 1) (by clear * - hk_b0; omega)]; simp only [B1, B2]; abel
      have hC_sp : C = v ::ₘ (C2 + C1) := by
        rw [hC_eq, replicate_split_card c0 r (v - 1) (by clear * - hry_le hy0 hc0; omega),
          replicate_split_card c1 1 v (by clear * - hc1; omega)]
        simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
      have hB1s : B1.sum = r * (v - 1) := by
        simp only [B1, Multiset.sum_replicate, smul_eq_mul, show w - 1 = v by clear * - hwv1; omega]
        exact hL0'.symm
      have hC2s : C2.sum = B2.sum + (w - v) := by
        have hb := congrArg Multiset.sum hB_sp
        have hc := congrArg Multiset.sum hC_sp
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
        have hc1s : C1.sum = r * (v - 1) := by simp [C1]
        clear * - hb hc hB1s hc1s hv_lt; omega
      have htt_sym := multiTree_edge_tt_of_const_left (w := v) (v := w) (b0 := v - 1) (A := r)
        (r1 := v - 1) (r2 := w - 1) (C2 := B1)
        (by clear * - hv4; omega) (by clear * - hv_lt; omega) (by clear * - hv4 hv_lt; omega)
        (by clear * - hv4; omega) (by clear * - hv4; omega) hr2 (by simp [B1]; exact hk2)
        (fun u hu => by simp only [B1, Multiset.mem_replicate] at hu; rw [hu.2]; exact ⟨by clear * - hv4 hv_lt; omega, by clear * - hv4 hv_lt; omega⟩)
        hB1s
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hr2; omega, rfl⟩)))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hk2; omega, rfl⟩)))
        (fun g hg2 hgv1 hgw1 _ => by
          have h1d := Nat.dvd_sub hgw1 hgv1
          rw [show (w - 1) - (v - 1) = 1 by clear * - hwv1 hv4; omega] at h1d
          have := Nat.le_of_dvd Nat.one_pos h1d; clear * - this hg2; omega)
      rcases htt_sym with ⟨t, ht1, ht_le, _, htt⟩
      have ht1' : HasMultiTreeEdgeAt (B1.sum + t + 1) ((t + 1) ::ₘ B1) ((t + 1) ::ₘ C1) (t + 1) (t + 1) :=
        edgeAt_cast (by rw [hB1s]) (edgeAt_symm htt)
      have hT2_ok : B2 = 0 ∨ ((w - v) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
        right; intro hmem
        have h1d : ((w - v) ::ₘ (B2 + C2)).gcd ∣ 1 := by
          rw [show w - v = 1 by clear * - hwv1; omega]
          exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B2 + C2))
        have hg1 : ((w - v) ::ₘ (B2 + C2)).gcd ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        rcases Multiset.mem_add.mp hmem with h | h
        · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
        · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
      exact solve_2edge_of_tie_t (gw := w) (gv := v) (t := t) hv_lt ht1 (by clear * - ht_le hv4; omega)
        hB_sp hC_sp hB_sum hC_sum hpq_s
        (Or.inr ⟨by simp [B2, C2]; dsimp [r] at hry_le ⊢; clear * - hcard_sum hk_p hk_b0 hry_le hy0 hc0 hc1 hp4; omega,
          by simp [B1, C1]; dsimp [r]; clear * - hk_p hp4; omega⟩)
        (by intro h0; have := congrArg Multiset.card h0; simp [C2] at this; clear * - this hry_le hy0 hc0; omega)
        hB_ge2 hC_ge2 hC2s hT2_ok ht1'

private lemma sb1_tie_wv {d p q s w v b0 c0 c1 k : ℕ} {B C : Multiset ℕ}
    (_hp4 : 4 ≤ p) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = w ::ₘ Multiset.replicate b0 (w - 1))
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v)
    (_hk_p : k ≤ p - 1) (hk_b0 : k ≤ b0 - 1) (hr_le : p - 1 - k ≤ (c0 - 1) + (c1 - 2))
    (hLwv : (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) (c0 - 1)) : ℕ) : ℤ) -
      ((k * (w - 1) : ℕ) : ℤ) = (w : ℤ) - (v : ℤ)) :
    Realizable2 d p q s B C := by
  set r := p - 1 - k
  set y := r - min r (c0 - 1)
  have hB_c : b0 + 1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + c1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + 1 + c0 + c1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hBs : w + b0 * (w - 1) = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : c0 * (v - 1) + c1 * v = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hB_ge2 : ∀ u ∈ B, 2 ≤ u := fun u hu => by
    rw [hB_eq] at hu; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu
    rcases hu with rfl | ⟨_, rfl⟩ <;> (clear * - hv4 hv_lt; omega)
  have hC_ge2 : ∀ u ∈ C, 2 ≤ u := fun u hu => by
    rw [hC_eq] at hu; simp only [Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (clear * - hv4; omega)
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  have hC1s_nat : r * (v - 1) + y = k * (w - 1) + (w - v) := by
    have h2 : (r * (v - 1) + y) + v = k * (w - 1) + w := Int.ofNat_inj.mp (by
      dsimp [r, y] at hLwv ⊢; clear * - hLwv; omega)
    clear * - h2 hv_lt; omega
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by clear * - h0; omega
    have hy0 : y = 0 := by dsimp [y]; clear * - hr0; omega
    rw [hr0, hy0, zero_mul, add_zero] at hC1s_nat; clear * - hC1s_nat hv_lt; omega
  have hry_le : r - y ≤ c0 - 1 := by dsimp [y]; clear * -; omega
  have hy_le_c1 : y ≤ c1 - 2 := by dsimp [y]; clear * - hr_le; omega
  have hy_le_r : y ≤ r := by dsimp [y]; clear * -; omega
  by_cases hyr : y < r
  · -- Swap one (v - 1) in C1 with one v in C2 -> Δ = w - v + 1 (ValidDelta for all v < w)!
    set B1 := Multiset.replicate k (w - 1)
    set B2 := Multiset.replicate (b0 - k) (w - 1)
    set C1 := Multiset.replicate (r - (y + 1)) (v - 1) + Multiset.replicate (y + 1) v
    set C2 := Multiset.replicate (c0 - (r - (y + 1))) (v - 1) + Multiset.replicate (c1 - 1 - (y + 1)) v
    have hB_sp : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, replicate_split_card b0 k (w - 1) (by clear * - hk_b0; omega)]
    have hC_sp : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, replicate_split_card c0 (r - (y + 1)) (v - 1) (by clear * - hry_le hc0; omega),
        replicate_split_card c1 1 v (by clear * - hc1; omega),
        replicate_split_card (c1 - 1) (y + 1) v (by clear * - hy_le_c1 hc1; omega)]
      simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hB1s : B1.sum = k * (w - 1) := by simp [B1]
    have hC1s : C1.sum = r * (v - 1) + y + 1 := by
      simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha : (r - (y + 1)) + (y + 1) = r := by clear * - hyr; omega
      nlinarith only [ha, hv1]
    have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      rw [hB1s, hC1s, hC1s_nat]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hv4 hv_lt; omega)
    have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
        ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
      by_cases hk0 : k = 0
      · left; simp [B1, hk0]
      · right; right; intro hmem
        set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
        have hd_eq : Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) = w - v + 1 := by
          rw [hB1s, hC1s, hC1s_nat]; clear * - hv_lt; omega
        have hgd : g ∣ w - v + 1 := by
          rw [← hd_eq]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
        have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))))
        have h2d : g ∣ 2 := by
          have hsum := Nat.dvd_add hgd hgv
          rw [show (w - v + 1) + v = w + 1 by clear * - hv_lt; omega] at hsum
          have := Nat.dvd_sub hsum hgw1
          rwa [show (w + 1) - (w - 1) = 2 by clear * - hv4 hv_lt; omega] at this
        have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) h2d
        rcases Multiset.mem_add.mp hmem with h | h
        · have : 3 ≤ g := by simp only [B1, Multiset.mem_replicate] at h; rw [h.2]; clear * - hv4 hv_lt; omega
          clear * - hg2 this; omega
        · have : 3 ≤ g := by
            simp only [C1, Multiset.mem_add, Multiset.mem_replicate] at h
            rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [hEq]; clear * - hv4; omega)
          clear * - hg2 this; omega
    have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
        ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
      right; right; intro hmem
      have h1d : ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∣ 1 := by
        rw [show Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) = 1 by
          rw [hB1s, hC1s, hC1s_nat]; clear * - hv_lt; omega]
        exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B2 + C2))
      have hg1 : ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ≤ 1 :=
        Nat.le_of_dvd Nat.one_pos h1d
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        clear * - hg1 this; omega
      · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        clear * - hg1 this; omega
    exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
      (Or.inl ⟨by simp [B1, C1]; dsimp [r] at hr1 ⊢; clear * - hyr hr1; omega,
        by simp [B2, C2]; dsimp [r] at hry_le hr1 ⊢
           clear * - hcard_sum hk_b0 hry_le hy_le_c1 hyr hr1 hc0 hc1; omega⟩)
      hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
  · have hyr_eq : y = r := by clear * - hyr hy_le_r; omega
    have hc01 : c0 = 1 := by dsimp [y] at hyr_eq; clear * - hyr_eq hr1 hc0; omega
    have hwv2 : v + 2 ≤ w := by
      by_contra hlt; have hwv1 : w = v + 1 := by clear * - hlt hv_lt; omega
      have h1 : d % v = 1 := by
        have hd_eq : d = (b0 + 1) * v + 1 := by nlinarith only [hBs, hwv1, hw1]
        rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
      have h2 : d % v = v - 1 := by
        have hd_eq : d = c1 * v + (v - 1) := by nlinarith only [hCs, hc01]
        rw [hd_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
      clear * - h1 h2 hv4; omega
    -- Swap one v in C1 with the (v - 1) in C2 -> Δ = w - v - 1 (ValidDelta since w >= v + 2)!
    set B1 := Multiset.replicate k (w - 1)
    set B2 := Multiset.replicate (b0 - k) (w - 1)
    set C1 := (v - 1) ::ₘ Multiset.replicate (r - 1) v
    set C2 := Multiset.replicate (c1 - r) v
    have hB_sp : B = w ::ₘ (B1 + B2) := by
      rw [hB_eq, replicate_split_card b0 k (w - 1) (by clear * - hk_b0; omega)]
    have hC_sp : C = v ::ₘ (C1 + C2) := by
      rw [hC_eq, hc01, Multiset.replicate_one, replicate_split_card c1 1 v (by clear * - hc1; omega),
        replicate_split_card (c1 - 1) (r - 1) v (by clear * - hy_le_c1 hyr_eq hc1; omega)]
      have hc1_eq : c1 - 1 - (r - 1) = c1 - r := by clear * - hy_le_c1 hyr_eq hc1 hr1; omega
      rw [hc1_eq]; simp only [C1, C2, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hB1s : B1.sum = k * (w - 1) := by simp [B1]
    have hC1s : C1.sum + 1 = r * (v - 1) + r := by
      simp only [C1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have ha : (r - 1) + 1 = r := by clear * - hr1; omega
      nlinarith only [ha, hv1]
    have hvd : ValidDelta w v ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      rw [hyr_eq] at hC1s_nat; rw [hB1s]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hC1s hC1s_nat hv4 hwv2; omega)
    have hT1_ok : B1 = 0 ∨ C1 = 0 ∨
        ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1 := by
      by_cases hk0 : k = 0
      · left; simp [B1, hk0]
      · right; right; intro hmem
        set g := ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd
        have hd_eq : Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) = w - v - 1 := by
          rw [hyr_eq] at hC1s_nat; rw [hB1s]; clear * - hC1s hC1s_nat hwv2; omega
        have hgd : g ∣ w - v - 1 := by
          rw [← hd_eq]; exact Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hgw1 : g ∣ w - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_replicate.mpr ⟨hk0, rfl⟩))))
        have hgv1 : g ∣ v - 1 := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_cons_self _ _))))
        have h1d : g ∣ 1 := by
          have hsum := Nat.dvd_add hgd hgv1
          rw [show (w - v - 1) + (v - 1) = w - 2 by clear * - hwv2 hv4; omega] at hsum
          have := Nat.dvd_sub hgw1 hsum
          rwa [show (w - 1) - (w - 2) = 1 by clear * - hwv2 hv4; omega] at this
        have hg1 : g ≤ 1 := Nat.le_of_dvd Nat.one_pos h1d
        rcases Multiset.mem_add.mp hmem with h | h
        · have := hB_ge2 g (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
        · have := hC_ge2 g (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
          clear * - hg1 this; omega
    have hT2_ok : B2 = 0 ∨ C2 = 0 ∨
        ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉ B2 + C2 := by
      right; right; intro hmem
      have h1d : ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∣ 1 := by
        rw [hyr_eq] at hC1s_nat
        rw [show Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) = 1 by
          rw [hB1s]; clear * - hC1s hC1s_nat hwv2; omega]
        exact Multiset.gcd_dvd (Multiset.mem_cons_self 1 (B2 + C2))
      have hg1 : ((Int.natAbs (((w : ℤ) - (v : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ≤ 1 :=
        Nat.le_of_dvd Nat.one_pos h1d
      rcases Multiset.mem_add.mp hmem with h | h
      · have := hB_ge2 _ (by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        clear * - hg1 this; omega
      · have := hC_ge2 _ (by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
        clear * - hg1 this; omega
    exact solve_2edge_of_validDelta_gen hv4 (by clear * - hv_lt; omega) hB_sp hC_sp hB_sum hC_sum hpq_s
      (Or.inl ⟨by simp [B1, C1]; dsimp [r] at hr1 ⊢; clear * - hr1; omega,
        by simp [B2, C2]; dsimp [r] at hy_le_c1 hyr_eq hr1 ⊢
           clear * - hcard_sum hk_b0 hy_le_c1 hyr_eq hr1 hc01 hc1; omega⟩)
      hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

/-- Module 2.5b (`SB-1`): `B = w ::ₘ (w - 1)^{b0}` (`b0 ≥ 3`), `C = (v - 1)^{c0} + v^{c1}` (`c0 ≥ 1, c1 ≥ 2`),
    `4 ≤ v < w`. -/

private lemma solve_sb1 {d p q s w v b0 c0 c1 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hC4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hv_lt : v < w) (hb0 : 3 ≤ b0) (hc0 : 1 ≤ c0) (hc1 : 2 ≤ c1)
    (hB_eq : B = w ::ₘ Multiset.replicate b0 (w - 1))
    (hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v) :
    Realizable2 d p q s B C := by
  have hB_c : b0 + 1 = B.card := by rw [hB_eq]; simp
  have hC_c : c0 + c1 = C.card := by rw [hC_eq]; simp
  have hcard_sum : b0 + 1 + c0 + c1 = p + q := by clear * - hBC_pq hB_c hC_c; omega
  have hBs : w + b0 * (w - 1) = d := by
    have := congrArg Multiset.sum hB_eq; simpa [hB_sum] using this.symm
  have hCs : c0 * (v - 1) + c1 * v = d := by
    have := congrArg Multiset.sum hC_eq; simpa [hC_sum] using this.symm
  have hw1 : (w - 1) + 1 = w := by clear * - hv4 hv_lt; omega
  have hv1 : (v - 1) + 1 = v := by clear * - hv4; omega
  set lc0 := c0 - 1; set lc1 := c1 - 2
  set k_hi := min (p - 1) (b0 - 1)
  set r_hi := min (p - 1) (lc0 + lc1)
  set k_lo := p - 1 - r_hi
  have hC4' : 4 ≤ c0 + c1 := by rw [hC_c]; exact hC4
  have hlo_le_hi : k_lo ≤ k_hi := by
    dsimp [k_lo, k_hi, r_hi, lc0, lc1]
    clear * - hcard_sum hp4 hpq hC4' hb0 hc0 hc1; omega
  let L : ℕ → ℤ := fun k =>
    (((p - 1 - k) * (v - 1) + ((p - 1 - k) - min (p - 1 - k) lc0) : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)
  let U : ℕ → ℤ := fun k =>
    (((p - 1 - k) * (v - 1) + min (p - 1 - k) lc1 : ℕ) : ℤ) - ((k * (w - 1) : ℕ) : ℤ)
  have hP_hi : L k_hi ≤ (w : ℤ) - 2 := by
    by_cases hkh : k_hi = p - 1
    · dsimp only [L]; rw [hkh, Nat.sub_self, zero_mul, Nat.zero_sub, add_zero]; clear * - hv4 hv_lt; omega
    · have hkh_eq : k_hi = b0 - 1 := by dsimp [k_hi] at hkh ⊢; clear * - hkh; omega
      set r_h := p - 1 - k_hi
      have hB1_eq : k_hi * (w - 1) + 2 * w = d + 1 := by
        have ha : k_hi + 1 = b0 := by clear * - hkh_eq hb0; omega
        nlinarith only [hBs, ha, hw1]
      have hd_lb : 4 * w ≤ d + 3 := by
        have h3 : 3 * (w - 1) ≤ b0 * (w - 1) := Nat.mul_le_mul_right _ hb0
        nlinarith only [hBs, h3, hw1]
      have hr2_eq : (q - 2) + r_h + 1 = c0 + c1 := by
        dsimp [r_h]; clear * - hkh_eq hcard_sum hp4 hpq hb0; omega
      have h2q : c0 + c1 ≤ 2 * q - 4 := by
        dsimp [r_h] at hr2_eq; clear * - hr2_eq hkh_eq hp4 hpq hb0; omega
      have hC2_sum : (q - 2) * (v - 1) + ((c1 - 1) - (r_h - min r_h lc0)) + v +
          (r_h * (v - 1) + (r_h - min r_h lc0)) = d := by
        have h1 : ((c1 - 1) - (r_h - min r_h lc0)) + (r_h - min r_h lc0) + 1 = c1 := by
          have : r_h ≤ c0 + c1 - 2 := by dsimp [r_h]; clear * - hr2_eq hp4 hpq; omega
          dsimp [lc0]; clear * - this hc0 hc1; omega
        nlinarith only [hCs, hr2_eq, h1, hv1]
      have hC2_big : w + 2 ≤ (q - 2) * (v - 1) + ((c1 - 1) - (r_h - min r_h lc0)) + v := by
        by_cases hrc : r_h ≤ lc0
        · have h0 : r_h - min r_h lc0 = 0 := by clear * - hrc; omega
          rw [h0, Nat.sub_zero]
          have hmul : (c0 + c1) * (v - 1) ≤ (2 * (q - 2)) * (v - 1) :=
            Nat.mul_le_mul_right _ (by clear * - h2q hp4 hpq; omega)
          have hc1' : (c1 - 1) + 1 = c1 := by clear * - hc1; omega
          have h1 : d + 2 * v ≤ 2 * ((q - 2) * (v - 1) + (c1 - 1) + v) + 2 := by
            nlinarith only [hCs, hmul, hv1, hc1']
          clear * - h1 hd_lb hv4 hv_lt; omega
        · have h2 : (c1 - 1) - (r_h - min r_h lc0) = q - 3 := by
            have hmin : min r_h lc0 = lc0 := min_eq_right (by clear * - hrc; omega)
            rw [hmin]; dsimp [lc0] at hrc ⊢; clear * - hr2_eq hrc hc0 hc1; omega
          rw [h2]
          have hq_2 : (q - 3) + 1 = q - 2 := by clear * - hp4 hpq; omega
          have hq_1 : (q - 2) + 1 = q - 1 := by clear * - hp4 hpq; omega
          have h3 : (q - 2) * (v - 1) + (q - 3) + v + 1 = (q - 1) * v := by nlinarith only [hv1, hq_2, hq_1]
          have h4 : (c0 + c1) * v + 2 * v ≤ 2 * ((q - 1) * v) := by
            have ha : (c0 + c1) + 2 ≤ 2 * (q - 1) := by clear * - h2q hp4 hpq; omega
            have hb := Nat.mul_le_mul_right v ha
            nlinarith only [hb]
          have h5 : d + 1 ≤ (c0 + c1) * v := by nlinarith only [hCs, hv1, hc0]
          clear * - h3 h4 h5 hd_lb hv4 hv_lt; omega
      dsimp only [L]; dsimp only [r_h] at hC2_sum hC2_big; clear * - hB1_eq hC2_sum hC2_big hv4 hv_lt; omega
  have hQ_lo : -((v : ℤ) - 2) ≤ U k_lo := by
    by_cases hkl0 : k_lo = 0
    · dsimp only [U]; rw [hkl0, zero_mul]; clear * - hv4; omega
    · have hr_eq : r_hi = lc0 + lc1 := by dsimp [k_lo, r_hi] at hkl0 ⊢; clear * - hkl0; omega
      have hC1s : r_hi * (v - 1) + min r_hi lc1 + 3 * v = d + 1 := by
        have hmin : min r_hi lc1 = lc1 := by clear * - hr_eq; omega
        have ha : r_hi + 3 = c0 + c1 := by dsimp [lc0, lc1] at hr_eq; clear * - hr_eq hc0 hc1; omega
        have hb : lc1 + 2 = c1 := by dsimp [lc1]; clear * - hc1; omega
        rw [hmin]; nlinarith only [hCs, ha, hb, hv1]
      have hB1s : k_lo * (w - 1) + (q - 3) * (w - 1) + w = d := by
        have ha : k_lo + (q - 3) = b0 := by
          dsimp [k_lo]; rw [hr_eq]; dsimp [lc0, lc1]
          clear * - hcard_sum hp4 hpq hc0 hc1 hkl0; omega
        nlinarith only [hBs, ha]
      have hq3 : w - 1 ≤ (q - 3) * (w - 1) := by
        have := Nat.mul_le_mul_right (w - 1) (show 1 ≤ q - 3 by clear * - hp4 hpq; omega)
        simpa using this
      dsimp only [U]
      rw [show p - 1 - k_lo = r_hi by dsimp [k_lo]; clear * - hr_eq hkl0; omega]
      clear * - hC1s hB1s hq3 hv4 hv_lt; omega
  by_cases hnojump : ∀ k, k_lo ≤ k → k < k_hi → ¬ (L k ≤ (w : ℤ) - 2) → -((v : ℤ) - 2) ≤ U (k + 1)
  · rcases helly_1d_2x2 hlo_le_hi (fun k => L k ≤ (w : ℤ) - 2) (fun k => -((v : ℤ) - 2) ≤ U k)
        hP_hi hQ_lo hnojump with ⟨k, hk_lo, hk_hi, hLk, hUk⟩
    set r := p - 1 - k
    have hk_p : k ≤ p - 1 := by dsimp [k_hi] at hk_hi; clear * - hk_hi; omega
    have hk_b0 : k ≤ b0 - 1 := by dsimp [k_hi] at hk_hi; clear * - hk_hi; omega
    have hr_le : r ≤ lc0 + lc1 := by
      dsimp [r, k_lo, r_hi] at hk_lo ⊢
      have : min (p - 1) (lc0 + lc1) ≤ lc0 + lc1 := Nat.min_le_right _ _
      clear * - hk_lo this; omega
    by_cases hvd : ∃ Δ : ℤ, L k ≤ Δ ∧ Δ ≤ U k ∧ ValidDelta w v Δ
    · exact sb1_vd_close hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
        hk_p hk_b0 hr_le hvd
    · have hLU_le : L k ≤ U k := by dsimp [L, U]; clear * - hr_le; omega
      have htie_cases : (L k = 0 ∧ U k = 0) ∨ (L k = (w : ℤ) - (v : ℤ) ∧ U k = (w : ℤ) - (v : ℤ)) ∨
          (w = v + 1 ∧ L k = 0 ∧ U k = 1) := by
        have hno : ∀ Δ : ℤ, L k ≤ Δ → Δ ≤ U k → ¬ ValidDelta w v Δ := fun Δ h1 h2 h3 => hvd ⟨Δ, h1, h2, h3⟩
        have hA : ¬ (L k ≤ -1 ∧ -1 ≤ U k) := fun ⟨h1, h2⟩ => hno (-1) h1 h2
          ⟨by clear * - hv4; omega, by clear * - hv4 hv_lt; omega, by decide, by clear * - hv_lt; omega⟩
        have hB : ¬ (L k ≤ 2 ∧ 2 ≤ U k ∧ 2 ≠ (w : ℤ) - (v : ℤ)) := fun ⟨h1, h2, hne⟩ => hno 2 h1 h2
          ⟨by clear * - hv4; omega, by clear * - hv4 hv_lt; omega, by decide, hne⟩
        have hC : ¬ (L k ≤ 1 ∧ 1 ≤ U k ∧ 1 ≠ (w : ℤ) - (v : ℤ)) := fun ⟨h1, h2, hne⟩ => hno 1 h1 h2
          ⟨by clear * - hv4; omega, by clear * - hv4 hv_lt; omega, by decide, hne⟩
        have hD : ¬ (L k ≤ (w : ℤ) - (v : ℤ) - 1 ∧ (w : ℤ) - (v : ℤ) - 1 ≤ U k ∧ 2 ≤ w - v) :=
          fun ⟨h1, h2, h2le⟩ => hno ((w : ℤ) - (v : ℤ) - 1) h1 h2
            ⟨by clear * - h2le hv4; omega, by clear * - hv4 hv_lt; omega, by clear * - h2le; omega, by clear * -; omega⟩
        have hE : ¬ (L k ≤ (w : ℤ) - (v : ℤ) + 1 ∧ (w : ℤ) - (v : ℤ) + 1 ≤ U k ∧ (w : ℤ) - (v : ℤ) + 1 ≤ (w : ℤ) - 2) :=
          fun ⟨h1, h2, hle⟩ => hno ((w : ℤ) - (v : ℤ) + 1) h1 h2
            ⟨by clear * - hv4 hv_lt; omega, hle, by clear * - hv_lt; omega, by clear * -; omega⟩
        have hF : ¬ (U k ≤ -1) := fun hle => hno (U k) hLU_le le_rfl
          ⟨hUk, by clear * - hle hv4 hv_lt; omega, by clear * - hle; omega, by clear * - hle hv_lt; omega⟩
        have hG : ¬ (1 ≤ L k ∧ L k ≠ (w : ℤ) - (v : ℤ)) := fun ⟨hge, hne⟩ => hno (L k) le_rfl hLU_le
          ⟨by clear * - hge hv4; omega, hLk, by clear * - hge; omega, hne⟩
        clear * - hLk hUk hLU_le hA hB hC hD hE hF hG hv4 hv_lt; omega
      rcases htie_cases with ⟨hL0, _⟩ | ⟨hLwv, _⟩ | ⟨_, hL0, _⟩
      · exact sb1_tie0 hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq hk_p hk_b0 hr_le hL0
      · exact sb1_tie_wv hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq hk_p hk_b0 hr_le hLwv
      · exact sb1_tie0 hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq hk_p hk_b0 hr_le hL0
  · push Not at hnojump
    rcases hnojump with ⟨k, hk_lo, hk_lt, hLk_gt, hUk1_lt⟩
    have hk_p : k < p - 1 := by dsimp [k_hi] at hk_lt; clear * - hk_lt; omega
    have hk1_b0 : k + 1 ≤ b0 - 1 := by dsimp [k_hi] at hk_lt; clear * - hk_lt; omega
    have hr_le : p - 1 - k ≤ lc0 + lc1 := by
      dsimp [k_lo, r_hi] at hk_lo
      have : min (p - 1) (lc0 + lc1) ≤ lc0 + lc1 := Nat.min_le_right _ _
      clear * - hk_lo this; omega
    have hstep_gen : ∀ (d_extra : ℕ), (p - 1 - k) - min (p - 1 - k) lc0 ≤ min (p - 1 - k - 1) lc1 + d_extra →
        L k - U (k + 1) ≤ (w : ℤ) - 1 + ((v : ℤ) - 1) + (d_extra : ℤ) := by
      intro d_extra hd
      dsimp only [L, U]
      set r := p - 1 - k
      have hr_eq : p - 1 - (k + 1) = r - 1 := by dsimp [r]; clear * - hk_p; omega
      have h3 : (r - 1) * (v - 1) + (v - 1) = r * (v - 1) := by
        have : (r - 1) + 1 = r := by dsimp [r]; clear * - hk_p; omega
        nlinarith only [this]
      have h4 : (k + 1) * (w - 1) = k * (w - 1) + (w - 1) := by ring
      rw [hr_eq]; clear * - hd h3 h4 hv4 hv_lt; omega
    have hstep1 : L k - U (k + 1) ≤ (w : ℤ) + ((v : ℤ) - 1) := by
      have := hstep_gen 1 (by clear * - hr_le hk_p; omega)
      clear * - this; omega
    have hLk_or : L k = (w : ℤ) - 1 ∨ L k = (w : ℤ) := by clear * - hLk_gt hUk1_lt hstep1; omega
    have hLw_c0 : L k = (w : ℤ) → c0 = 1 := by
      intro hLw
      by_contra hne
      have hlc0 : 1 ≤ lc0 := by dsimp [lc0]; clear * - hc0 hne; omega
      have h0 : (p - 1 - k) - min (p - 1 - k) lc0 ≤ min (p - 1 - k - 1) lc1 + 0 := by
        clear * - hr_le hlc0 hk_p; omega
      have hs0 := hstep_gen 0 h0
      clear * - hLw hUk1_lt hs0; omega
    exact sb1_jump_close hp4 hpq_s hB_sum hC_sum hBC_pq hv4 hv_lt hc0 hc1 hB_eq hC_eq
      hk_p hk1_b0 hr_le hLk_or hLw_c0

private lemma solve_R2_one_const {d p q s w v : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card) (hBC_pq : B.card + C.card = p + q)
    (hv4 : 4 ≤ v) (hvw : v ≤ w) (hw_mem : w ∈ B) (hv_mem : v ∈ C)
    (hB_r2 : ∀ x ∈ B, x = w - 1 ∨ x = w) (hC_r2 : ∀ y ∈ C, y = v - 1 ∨ y = v)
    (hxor : (w ∈ B.erase w ∧ v ∉ C.erase v) ∨ (w ∉ B.erase w ∧ v ∈ C.erase v)) :
    Realizable2 d p q s B C := by
  set b0 := B.count (w - 1); set b1 := B.count w
  set c0 := C.count (v - 1); set c1 := C.count v
  have hB_eq : B = Multiset.replicate b0 (w - 1) + Multiset.replicate b1 w := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : x = w - 1
    · subst x; have hne : w ≠ w - 1 := by clear * - hv4 hvw; omega
      simp [b0, hne]
    · by_cases h2 : x = w
      · subst x; have hne : w - 1 ≠ w := by clear * - hv4 hvw; omega
        simp [b1, hne]
      · have hx : x ∉ B := fun hm => by rcases hB_r2 x hm with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hx, Ne.symm h1, Ne.symm h2]
  have hC_eq : C = Multiset.replicate c0 (v - 1) + Multiset.replicate c1 v := by
    ext y; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : y = v - 1
    · subst y; have hne : v ≠ v - 1 := by clear * - hv4; omega
      simp [c0, hne]
    · by_cases h2 : y = v
      · subst y; have hne : v - 1 ≠ v := by clear * - hv4; omega
        simp [c1, hne]
      · have hy : y ∉ C := fun hm => by rcases hC_r2 y hm with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hy, Ne.symm h1, Ne.symm h2]
  have hb0 : 1 ≤ b0 := by
    by_contra h0; have hb00 : b0 = 0 := by clear * - h0; omega
    have hwdvd : w ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hB_eq, hb00] at hx; simp only [Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at hx; rw [hx.2])
    rw [hB_gcd] at hwdvd; have := Nat.le_of_dvd Nat.one_pos hwdvd; clear * - this hv4 hvw; omega
  have hc0 : 1 ≤ c0 := by
    by_contra h0; have hc00 : c0 = 0 := by clear * - h0; omega
    have hvdvd : v ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rw [hC_eq, hc00] at hy; simp only [Multiset.replicate_zero, zero_add, Multiset.mem_replicate] at hy; rw [hy.2])
    rw [hC_gcd] at hvdvd; have := Nat.le_of_dvd Nat.one_pos hvdvd; clear * - this hv4; omega
  have hb1_1 : 1 ≤ b1 := Multiset.count_pos.mpr hw_mem
  have hc1_1 : 1 ≤ c1 := Multiset.count_pos.mpr hv_mem
  rcases hxor with ⟨hw_Bp, hv_not⟩ | ⟨hw_not, hv_Cp⟩
  · have hb1 : 2 ≤ b1 := by
      have h1 : 1 ≤ (B.erase w).count w := Multiset.count_pos.mpr hw_Bp
      have h2 : (B.erase w).count w = b1 - 1 := Multiset.count_erase_self w B
      clear * - h1 h2; omega
    have hc1 : c1 = 1 := by
      have h0 : (C.erase v).count v = 0 := Multiset.count_eq_zero.mpr hv_not
      have h2 : (C.erase v).count v = c1 - 1 := Multiset.count_erase_self v C
      clear * - h0 h2 hc1_1; omega
    have hC_eq' : C = v ::ₘ Multiset.replicate c0 (v - 1) := by
      rw [hC_eq, hc1, Multiset.replicate_one, add_comm, Multiset.singleton_add]
    have hc0_3 : 3 ≤ c0 := by
      have := congrArg Multiset.card hC_eq'; simp at this; clear * - this hC4; omega
    exact solve_sb2 hp4 hpq hpq_s hB_sum hC_sum hB4 hBC_pq hv4 hvw hb0 hb1 hc0_3 hB_eq hC_eq'
  · have hc1 : 2 ≤ c1 := by
      have h1 : 1 ≤ (C.erase v).count v := Multiset.count_pos.mpr hv_Cp
      have h2 : (C.erase v).count v = c1 - 1 := Multiset.count_erase_self v C
      clear * - h1 h2; omega
    have hb1 : b1 = 1 := by
      have h0 : (B.erase w).count w = 0 := Multiset.count_eq_zero.mpr hw_not
      have h2 : (B.erase w).count w = b1 - 1 := Multiset.count_erase_self w B
      clear * - h0 h2 hb1_1; omega
    have hB_eq' : B = w ::ₘ Multiset.replicate b0 (w - 1) := by
      rw [hB_eq, hb1, Multiset.replicate_one, add_comm, Multiset.singleton_add]
    have hb0_3 : 3 ≤ b0 := by
      have := congrArg Multiset.card hB_eq'; simp at this; clear * - this hB4; omega
    by_cases hwv : w = v
    · subst w
      exact realizable2_swap_bc (solve_sb2 hp4 hpq hpq_s hC_sum hB_sum hC4
        (by clear * - hBC_pq; omega) hv4 le_rfl hc0 hc1 hb0_3 hC_eq hB_eq')
    · exact solve_sb1 hp4 hpq hpq_s hB_sum hC_sum hC4 hBC_pq hv4 (by clear * - hvw hwv; omega)
        hb0_3 hc0 hc1 hB_eq' hC_eq

private lemma proof_H2 :
    root_H2 := by
  intro d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hB_r2 hC_r2 hxor
  change Realizable2 d p q s B C
  exact solve_R2_one_const hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd hB4 hC4 hBC_pq
    hv4 hvw hwB hvC hB_r2 hC_r2 hxor

private lemma root_main :
    root_H1 → root_H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hcase
  rcases hcase with hconst | hngap2
  · exact h1 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
      hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inl hconst)
  · push Not at hngap2
    have hB_r2 : ∀ x ∈ B, x = w - 1 ∨ x = w := fun x hx => by
      by_cases hxw : x = w
      · exact Or.inr hxw
      · have hx_er : x ∈ B.erase w := (Multiset.mem_erase_of_ne hxw).mpr hx
        have h1' := hngap2.1 x hx_er; have h2' := hwmax x hx
        left; clear * - h1' h2' hxw hv4 hvw; omega
    have hC_r2 : ∀ y ∈ C, y = v - 1 ∨ y = v := fun y hy => by
      by_cases hyv : y = v
      · exact Or.inr hyv
      · have hy_er : y ∈ C.erase v := (Multiset.mem_erase_of_ne hyv).mpr hy
        have h1' := hngap2.2 y hy_er; have h2' := hvmax y hy
        left; clear * - h1' h2' hyv hv4; omega
    by_cases hw_in : w ∈ B.erase w
    · by_cases hv_in : v ∈ C.erase v
      · exact h1 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inr ⟨hB_r2, hC_r2, hw_in, hv_in⟩)
      · exact h2 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hB_r2 hC_r2 (Or.inl ⟨hw_in, hv_in⟩)
    · by_cases hv_in : v ∈ C.erase v
      · exact h2 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hB_r2 hC_r2 (Or.inr ⟨hw_in, hv_in⟩)
      · exact h1 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inl
            ⟨⟨w - 1, fun x hx => (hB_r2 x (Multiset.mem_of_mem_erase hx)).resolve_right (fun h => hw_in (h ▸ hx))⟩,
             ⟨v - 1, fun y hy => (hC_r2 y (Multiset.mem_of_mem_erase hy)).resolve_right (fun h => hv_in (h ▸ hy))⟩⟩)

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 :=
  root_main proof_H1 proof_H2

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1.solution_impl
