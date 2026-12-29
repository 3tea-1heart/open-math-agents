import OMAReductions.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a081169

-- Every m in (300, 600] enters the three loops within 100 steps; the loop set is invariant,
-- so a periodic point m equals its own (p*100)-th iterate, which lies in the loop set.

theorem OMA.a081169_closed : ∀ x ∈ loopEntries, tmap x ∈ loopEntries := by decide

theorem OMA.a081169_stay (k : ℕ) : ∀ x ∈ loopEntries, tmap^[k] x ∈ loopEntries := by
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    exact ih _ (OMA.a081169_closed x hx)

theorem OMA.a081169_reach : ∀ m < 601, 300 < m → tmap^[100] m ∈ loopEntries := by
  decide +kernel

theorem OMA.a081169_leaf : ∀ m p : ℕ, 300 < m → m ≤ 600 → 1 ≤ m → 0 < p →
    (tmap^[p]) m = m → m ∈ loopEntries := by
  intro m p h1 h2 _ hp hper
  have hP : Function.IsPeriodicPt tmap p m := hper
  have hQ : Function.IsPeriodicPt tmap (p * 100) m := hP.mul_const 100
  have hle : 100 ≤ p * 100 := by nlinarith
  have e : tmap^[p * 100] m = tmap^[p * 100 - 100] (tmap^[100] m) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [← hQ.eq, e]
  exact OMA.a081169_stay _ _ (OMA.a081169_reach m (by omega) h1)

theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1.H1 := OMA.a081169_leaf
