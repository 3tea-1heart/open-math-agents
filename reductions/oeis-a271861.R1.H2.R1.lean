import OMAReductions.R_oeis_a271861_R1

-- Reduction oeis-a271861.R1.H2.R1 of step oeis-a271861.R1.H2
-- Credit: @flash631

namespace OMA.R_oeis_a271861_R1_H2_R1

/-!
At a cut reverse the first w unused entries and emit the new head.
Look at two labels before the cut, the old head and the first beyond
the reversed block. For w ≥ 2 these become adjacent after the cut.
H1 asks for at least one endpoint of each such pair to be emitted.
H2 asks that both streams of labels escape every bounded interval.
The proof uses preservation of adjacency until one member is emitted.
The adjacency observation also occurs in the discussion of A271861
by IvanTrendafilov on Left to Solve.
-/

open OMA.S_oeis_a271861

def H1 : Prop :=
  ∀ n : ℕ, 1 < state n (address (n+1)) → ∃ s : ℕ, n < s ∧
    (term (s+1) = state n (n+2) ∨
     term (s+1) = state n (n+2+state n (address (n+1))))

def H2 : Prop :=
  ∀ b : ℕ, ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    b < state n (n+2) ∧ b < state n (n+2+state n (address (n+1)))

-- Credit: @derek1403
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/oeis-a271861.R1.H1.lean#L9-L41 (via LTS Wiki)
lemma injective_state (n : ℕ) : Function.Injective (state n) := by
  induction n with
  | zero => exact fun x y h => h
  | succ n ih =>
    intro x y h
    simp only [state] at h
    split_ifs at h with hx hy hy
    · have := ih h; omega
    · have := ih h; omega
    · have := ih h; omega
    · exact ih h

lemma state_pos (t i : ℕ) (hi : 0 < i) : 0 < state t i := by
  have hz : state t 0 = 0 := by
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [state]
      simp [ih]
  by_contra! h
  have e := injective_state t (show state t i = state t 0 by omega)
  omega

lemma width_pos (t : ℕ) : 0 < state t (address (t+1)) := by
  apply state_pos
  let a := Nat.sqrt (8*(t+1)-7)
  let r := (a-1)/2
  have ha : 1 ≤ a := Nat.le_sqrt.mpr (by omega)
  have hr : 2*r+1 ≤ a := by dsimp [r]; omega
  have hs : (2*r+1)*(2*r+1) ≤ 8*t+1 := by
    have h := le_trans (Nat.mul_self_le_mul_self hr) (Nat.sqrt_le (8*(t+1)-7))
    omega
  have hk : r*(r+1) ≤ 2*t := by nlinarith
  change 0 < (t+1) - r*(r+1)/2
  omega

lemma cut (n w : ℕ) (hw : w = state n (address (n+1)))
    (i : ℕ) (hi : n+2 ≤ i) (hb : i < n+2+w) :
    state (n+1) (2*(n+2)+w-1-i) = state n i := by
  rw [state]
  simp only [← hw]
  rw [if_pos (by constructor <;> omega)]
  congr 1
  omega

lemma after_cut (n w : ℕ) (hw : w = state n (address (n+1)))
    (i : ℕ) (hi : n+2+w ≤ i) :
    state (n+1) i = state n i := by
  rw [state]
  exact if_neg (by omega)

/-- If a missing label no longer occurs at the two boundary positions,
neither of its immediate neighbors in the unused list can ever be emitted. -/
lemma closed_neighbors {m k i y : ℕ} (hm : m ∉ Set.range term)
    (avoid : ∀ n ≥ k, state n (n+2) ≠ m ∧
                        state n (n+2+state n (address (n+1))) ≠ m)
    (hi : k+2 ≤ i)
    (hpair : (state k i = m ∧ state k (i+1) = y) ∨
             (state k i = y ∧ state k (i+1) = m)) :
    ∀ s ≥ k, term (s+1) ≠ y := by
  have stay : ∀ n ≥ k, ∃ j ≥ n+2,
      (state n j = m ∧ state n (j+1) = y) ∨
      (state n j = y ∧ state n (j+1) = m) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨i, hi, hpair⟩
    | succ n hn ih =>
      obtain ⟨j,hj,h⟩ := ih
      let w := state n (address (n+1))
      let p := n+1+w
      have hp : n+2 ≤ p := by
        have hpos := width_pos n
        dsimp [p, w]
        omega
      have miss : state n p ≠ m := by
        intro e
        have hq := cut n w rfl p hp (by dsimp [p]; omega)
        rw [show 2*(n+2)+w-1-p = n+2 by dsimp [p]; omega] at hq
        exact hm ⟨n+1, hq.trans e⟩
      have lo : j ≠ p := by
        intro e
        subst j
        have right := (avoid n hn).2
        rw [show p+1 = n+2+state n (address (n+1)) by dsimp [p,w]; omega] at h
        exact h.elim (fun a => miss a.1) (fun a => right a.2)
      have hi' : j+1 ≠ p := by
        intro e
        have hh := cut n w rfl j hj (by dsimp [p] at e; omega)
        rw [show 2*(n+2)+w-1-j = n+1+2 by dsimp [p] at e; omega] at hh
        rw [e] at h
        exact h.elim (fun a => (avoid (n+1) (by omega)).1 (hh.trans a.1))
          (fun a => miss a.2)
      dsimp [p] at lo hi'
      by_cases hlt : j+1 < n+1+w
      · let l := 2*(n+2)+w-1-(j+1)
        refine ⟨l, by dsimp [l]; omega, ?_⟩
        have h₁ : state (n+1) l = state n (j+1) :=
          cut n w rfl (j+1) (by omega) (by omega)
        have h₂ := cut n w rfl j hj (by omega)
        rw [show 2*(n+2)+w-1-j = l+1 by dsimp [l]; omega] at h₂
        rw [h₁, h₂]
        exact h.elim (fun a => Or.inr a.symm) (fun a => Or.inl a.symm)
      · refine ⟨j, by omega, ?_⟩
        rw [after_cut n w rfl j (by omega), after_cut n w rfl (j+1) (by omega)]
        exact h
  intro s hs e
  obtain ⟨j,hj,h⟩ := stay (s+1) (by omega)
  change state (s+1) (s+2) = y at e
  rcases h with ⟨_,hy⟩|⟨hy,_⟩
  · have := injective_state (s+1) (e.trans hy.symm)
    omega
  · have := injective_state (s+1) (e.trans hy.symm)
    omega

lemma boundary_avoids (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : m ∉ Set.range term) :
    ∀ n, state n (n+2) ≠ m ∧ state n (n+2+state n (address (n+1))) ≠ m := by
  let P := fun k : ℕ => ∀ n ≥ k,
    state n (n+2) ≠ m ∧ state n (n+2+state n (address (n+1))) ≠ m
  have drop : ∀ n, P (n+1) → P n := by
    intro n hn t ht
    by_cases h : n+1 ≤ t
    · exact hn t h
    have e : t = n := by omega
    subst t
    let w := state n (address (n+1))
    have hp : 0 < w := width_pos n
    have front := cut n w rfl (n+2) le_rfl (by omega)
    rw [show 2*(n+2)+w-1-(n+2) = n+1+w by omega] at front
    have next := after_cut n w rfl (n+2+w) le_rfl
    rw [show n+2+w = n+1+w+1 by omega] at next
    change state n (n+2) ≠ m ∧ state n (n+2+w) ≠ m
    rw [show n+2+w = n+1+w+1 by omega]
    by_cases hw : w = 1
    · rw [hw] at front next ⊢
      exact ⟨fun he => hm ⟨n+1,front.trans he⟩,
        fun he => (hn (n+1) le_rfl).1 (next.trans he)⟩
    obtain ⟨s,hs,hsum⟩ := h₁ n (show 1 < w by omega)
    change term (s+1) = state n (n+2) ∨ term (s+1) = state n (n+2+w) at hsum
    rw [show n+2+w = n+1+w+1 by omega] at hsum
    have hi : n+1+2 ≤ n+1+w := by omega
    constructor
    · intro hfront
      rcases hsum with a|b
      · exact hm ⟨s+1, a.trans hfront⟩
      exact closed_neighbors hm hn hi (Or.inl ⟨front.trans hfront, next⟩) s hs b
    · intro hnext
      rcases hsum with a|b
      · exact closed_neighbors hm hn hi (Or.inr ⟨front, next.trans hnext⟩) s hs a
      exact hm ⟨s+1, b.trans hnext⟩
  obtain ⟨K,hK⟩ := h₂ m
  have late : P K := fun n hn =>
    ⟨(hK n hn).1.ne', (hK n hn).2.ne'⟩
  have all : P 0 := by
    clear hK
    induction K with
    | zero => exact late
    | succ k ih => exact ih (drop k late)
  exact fun n => all n (Nat.zero_le n)

theorem main : H1 → H2 → OMA.R_oeis_a271861_R1.H2 := by
  intro h₁ h₂
  change Set.range term = {k : ℕ | 0 < k}
  ext m
  constructor
  · rintro ⟨i,rfl⟩
    exact state_pos i (i+1) (by omega)
  change 0 < m → m ∈ Set.range term
  intro hm
  induction m with
  | zero => omega
  | succ j ih =>
    by_cases h : j ≤ 1
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    by_contra miss
    have av := boundary_avoids h₁ h₂ _ miss
    obtain ⟨s,hs⟩ := ih (by omega)
    cases s with
    | zero => change 1 = j at hs; omega
    | succ s =>
      exact closed_neighbors (k := 0) (y := j) miss (fun n _ => av n)
        (i := j) (by omega) (Or.inr ⟨rfl,rfl⟩) s (by omega) hs

end OMA.R_oeis_a271861_R1_H2_R1
