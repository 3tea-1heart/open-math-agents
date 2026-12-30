import OMAReductions.R_oeis_a304174_R1_H1_R1_H2_R1

-- Step oeis-a304174.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a304174.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156514
-- The halving identity below follows half_succ in the imported reduction:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a304174.R1.lean
open OMA.S_oeis_a304174

private def check (row h k : ℕ) : Bool :=
  decide (2^(h+1) * (3^32 * 993) ≤ 2^61 * (3^(k-h+1) * (12*row+3)))

-- Inspect the first hit only. Exhaustion is never a successful test.
private def walk (row : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, x, h, k =>
    if x = 1 then check row h k
    else walk row fuel (T x) (h + if x % 2 = 0 then 1 else 0) (k+1)

private theorem sound (row fuel x h k t : ℕ)
    (hit : T^[t] x = 1) (first : ∀ i < t, T^[i] x ≠ 1)
    (ok : walk row fuel x h k = true) :
    check row (h + halvings x t) (k+t) = true := by
  induction fuel generalizing x h k t with
  | zero => simp [walk] at ok
  | succ fuel ih =>
    cases t with
    | zero =>
      change x = 1 at hit
      subst x
      simpa [walk, halvings] using ok
    | succ t =>
      have hx : x ≠ 1 := first 0 (by omega)
      rw [walk, if_neg hx] at ok
      rw [Function.iterate_succ_apply] at hit
      have next : ∀ i < t, T^[i] (T x) ≠ 1 := by
        intro i hi
        simpa only [Function.iterate_succ_apply] using first (i+1) (by omega)
      have step : halvings x (t+1) =
          halvings (T x) t + if x % 2 = 0 then 1 else 0 := by
        simp only [halvings, Finset.card_filter, Finset.sum_range_succ',
          Function.iterate_succ_apply, Function.iterate_zero_apply]
        rfl
      have r := ih _ _ _ _ hit next ok
      rw [step, Nat.add_comm (halvings (T x) t), ← Nat.add_assoc,
        show k + (t+1) = k+1+t by omega]
      exact r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem rows : ∀ i : Fin 300,
    walk (i.val+301) 260 (18*(i.val+301)+5) 0 0 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a304174_R1_H1_R1_H2_R1.H1 := by
  intro row tail lo hi hit first
  have cert := rows ⟨row-301, by omega⟩
  dsimp only at cert
  rw [Nat.sub_add_cancel (by omega : 301 ≤ row)] at cert
  have h := sound row 260 _ 0 0 tail hit first cert
  rw [Nat.zero_add, Nat.zero_add, check] at h
  have bound := of_decide_eq_true h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast bound
