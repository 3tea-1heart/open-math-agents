import OMAStatements.S_oeis_a122537

-- Credit: @jgsuresh
-- The initial certificate and elementary sequence lemmas below are adapted from
-- @Ethant35's reduction R2 (PR #370727), @manolosake's finite H1 proof (PR #124262)
-- and the authors of R1.H2.R1. The quotient-density criterion is separate.

/-!
For a fixed slope m, consider the rows i whose greedy term equals i*m.
H1 counts plateau starts, H2 counts at most the first three extra rows
on each plateau. The estimates range over slope levels 10,…,M, with the
row indices unrestricted. They need no bound for the size of a jump.
-/

namespace OMA.R_oeis_a122537_R3
open OMA.S_oeis_a122537

def H1 : Prop := ∀ M : ℕ, 10 ≤ M → ∃ s : Finset ℕ, M - 9 ≤ 2 * s.card ∧
  ∀ i ∈ s, 10 ≤ i ∧ a i / i ≤ M ∧ (i = 10 ∨ a (i - 1) / (i - 1) < a i / i)

def H2 : Prop := ∀ M : ℕ, 10 ≤ M → ∃ s : Finset ℕ, M - 9 < 2 * s.card ∧
  ∀ i ∈ s, 10 < i ∧ a i / i ≤ M ∧ a (i - 1) / (i - 1) = a i / i ∧
    (i < 14 ∨ a (i - 4) / (i - 4) < a i / i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a122537.R1.H2.R1.lean#L33-L53 (via LTS Wiki)
theorem nextSpec (index : ℕ) (pos : 0 < index) (past : List ℕ) (dom : ∀ val ∈ past, val ≤ past.headD 0) :
    past.headD 0 < OMA.S_oeis_a122537.next index past ∧ index ∣ OMA.S_oeis_a122537.next index past ∧
    (∀ left ∈ past, ∀ right ∈ past, OMA.S_oeis_a122537.next index past ≠ left + right) ∧
    OMA.S_oeis_a122537.next index past ≤ index * (2 * past.headD 0 / index + 1) := by
  let head := past.headD 0
  let cap := index * (2 * head / index + 1)
  have beyond : 2 * head < cap := by
    have rem := Nat.mod_lt (2 * head) pos
    have split := Nat.mod_add_div (2 * head) index
    dsimp [cap]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let candidates := {val : ℕ | head < val ∧ index ∣ val ∧ ∀ left ∈ past, ∀ right ∈ past, val ≠ left + right}
  have feasible : cap ∈ candidates := by
    refine ⟨by omega, dvd_mul_right _ _, ?_⟩
    intro left hl right hr
    have hleft : left ≤ head := dom left hl
    have hright : right ≤ head := dom right hr
    omega
  have selected : sInf candidates ∈ candidates := Nat.sInf_mem ⟨cap, feasible⟩
  exact ⟨selected.1, selected.2.1, selected.2.2, Nat.sInf_le feasible⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a122537.R1.H2.R1.lean#L55-L63 (via LTS Wiki)
theorem headDominates (length : ℕ) : ∀ val ∈ terms length, val ≤ (terms length).headD 0 := by
  induction length with
  | zero => simp [terms]
  | succ length ih =>
    obtain ⟨increases, _, _, _⟩ := nextSpec (length + 2) (by omega) (terms length) ih
    intro val mem
    rcases List.mem_cons.mp mem with eqn | old
    · exact eqn.le
    · exact (ih val old).trans increases.le

-- Adapted from the finite certificate by @manolosake. The predicate is inlined.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/oeis-a122537.R1.H1.lean#L14-L25 (via LTS Wiki)
private theorem terms_step {k v : ℕ} {l : List ℕ}
    (hl : terms k = l)
    (hv : l.headD 0 < v ∧ k + 2 ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x + y)
    (hmin : ∀ i : Fin v, ¬ (l.headD 0 < i.val ∧ k + 2 ∣ i.val ∧
      ∀ x ∈ l, ∀ y ∈ l, i.val ≠ x + y)) : terms (k + 1) = v :: l := by
  rw [terms, hl]
  congr 1
  let candidates := {m : ℕ | l.headD 0 < m ∧ k + 2 ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y}
  change sInf candidates = v
  have mem : v ∈ candidates := hv
  apply le_antisymm (Nat.sInf_le mem)
  by_contra! h
  exact hmin ⟨_, h⟩ (Nat.sInf_mem ⟨v, mem⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/oeis-a122537.R1.H1.lean#L27-L51 (via LTS Wiki)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem initial : a 10 = 100 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
    (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) := by
  have terms0 : terms 0 = [1] := rfl
  have terms1 : terms 1 = [4, 1] := terms_step terms0 (by decide) (by decide)
  have terms2 : terms 2 = [6, 4, 1] := terms_step terms1 (by decide) (by decide)
  have terms3 : terms 3 = [16, 6, 4, 1] := terms_step terms2 (by decide) (by decide)
  have terms4 : terms 4 = [25, 16, 6, 4, 1] := terms_step terms3 (by decide) (by decide)
  have terms5 : terms 5 = [30, 25, 16, 6, 4, 1] := terms_step terms4 (by decide) (by decide)
  have terms6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := terms_step terms5 (by decide) (by decide)
  have terms7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms6 (by decide) (by decide)
  have terms8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms7 (by decide) (by decide)
  have terms9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms8 (by decide) (by decide)
  constructor
  · simp [a, terms9]
  intro n hn h10
  interval_cases n <;> simp only [a, Nat.reduceSub, terms0, terms1, terms2, terms3,
    terms4, terms5, terms6, terms7, terms8, terms9, List.headD_cons] <;> decide

private theorem step_eq (t : ℕ) (ht : 1 ≤ t) :
    a (t + 1) = OMA.S_oeis_a122537.next (t + 1) (terms (t - 1)) := by
  cases t with
  | zero => omega
  | succ k => rfl

private theorem quotient (t : ℕ) (ht : 1 ≤ t) :
    0 < a t ∧ t * (a t / t) = a t := by
  by_cases h : t = 1
  · subst t
    simp [a, terms]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have spec := nextSpec (u + 1) (by omega) (terms (u - 1)) (headDominates _)
  rw [← step_eq u (by omega)] at spec
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) spec.1, Nat.mul_div_cancel' spec.2.1⟩

/-- Once a quotient reaches a level at most its row index, it can never
fall below that level. This uses only strict growth and divisibility. -/
theorem persistence (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hn : m ≤ a n / n) :
    ∀ i : ℕ, n ≤ i → m ≤ a i / i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hn
  | succ t hnt ih =>
    have ht : 1 ≤ t := by omega
    have inc := (nextSpec (t+1) (by omega) (terms (t-1)) (headDominates _)).1
    rw [← step_eq t ht] at inc
    change a t < a (t+1) at inc
    have low := Nat.mul_le_mul_left t ih
    rw [(quotient t ht).2] at low
    by_contra! bad
    have ub := Nat.mul_le_mul_left (t+1)
      (show a (t+1) / (t+1) ≤ m - 1 by omega)
    rw [(quotient (t+1) (by omega)).2] at ub
    have h := Nat.mul_add t (m-1) 1
    rw [Nat.mul_one, show m - 1 + 1 = m by omega] at h
    rw [Nat.add_mul, one_mul] at ub
    omega

/-- A plateau start and a strict continuation cannot occupy the same row.
The two lower densities force at least N−9 different rows inside [10,N). -/
theorem strictlyBelow (distinct : H1) (repeats : H2) (n : ℕ) (hn : 10 < n) :
    a n / n < n := by
  by_contra! hc
  obtain ⟨s, hs, hsRows⟩ := distinct (n-1) (by omega)
  obtain ⟨t, ht, htRows⟩ := repeats (n-1) (by omega)
  have hstop : ∀ i, n ≤ i → n ≤ a i / i := persistence n n (by omega) le_rfl hc
  have hsSub : s ⊆ Finset.Ico 10 n := by
    intro i hi
    obtain ⟨hlo,hhi,_⟩ := hsRows i hi
    exact Finset.mem_Ico.mpr ⟨hlo, lt_of_not_ge (fun h => by have := hstop i h; omega)⟩
  have htSub : t ⊆ Finset.Ico 10 n := by
    intro i hi
    obtain ⟨hlo,hhi,_⟩ := htRows i hi
    exact Finset.mem_Ico.mpr ⟨by omega, lt_of_not_ge (fun h => by have := hstop i h; omega)⟩
  have hdis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hti
    obtain ⟨_,_,hstart⟩ := hsRows i hi
    obtain ⟨hlo,_,heq,_⟩ := htRows i hti
    omega
  have hcard := Finset.card_le_card (Finset.union_subset hsSub htSub)
  rw [Finset.card_union_of_disjoint hdis, Nat.card_Ico] at hcard
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122537.main := by
  intro hd hr n hn
  by_cases small : n ≤ 10
  · exact initial.2 n hn small
  have hq := strictlyBelow hd hr n (by omega)
  have hp := (quotient n hn).1
  have hl : a n < n ^ 2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hq hn
    rwa [(quotient n hn).2, ← sq] at hmul
  have hnd : ¬ n ^ 2 ∣ a n := fun h => (not_le.mpr hl) (Nat.le_of_dvd hp h)
  have hout : n ∉ ({1, 2, 4, 5, 10} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact iff_of_false hnd hout

end OMA.R_oeis_a122537_R3
