import OMAReductions.R_mo_363120_R1_H2_R1
import Mathlib

/- Step H2 of mo-363120.R1.H2.R1: a start two above the diagonal, first move up or right.
The second player keeps completing steps of the diagonal two above the main one (`nerun`). On the top row he
moves into the top right corner; from then on he always moves right into the last column, and the only reply
left to the first player is the diagonal move, until the bottom of the board (`descent`). -/

namespace OMA.P_mo_363120_R1_H2_R1_H2
open OMA.S_mo_363120

/-- Token `p` in the column before the last, second player to move. -/
theorem descent (k : ℕ) (p : Square k) (V : Finset (Square k)) (h1 : p.1.val + 1 = 2 * k)
    (hV : ∀ v ∈ V, v.1.val + 2 ≤ 2 * k ∨ p.2.val + v.1.val < v.2.val + 2 * k)
    (hd : ∀ d : Square k, d.1.val = 2 * k → d.2.val = p.2.val + 1 → d ∈ V) : Winning k p V := by
  refine Winning.step (q := (Fin.last _, p.2)) (.inr (.inr ⟨h1.symm, rfl⟩))
    (fun h => by simpa using hV _ h) fun r hr hrf => ?_
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · simp at a b
    refine descent k r _ a ?_ fun e x y => by simp [Prod.ext_iff, Fin.ext_iff, x, y, b]
    simp only [Finset.forall_mem_insert]
    exact ⟨by omega, by simp; omega, fun v hv => by have := hV v hv; omega⟩
  · exact absurd (Finset.mem_insert_of_mem (hd r (by simp [a]) b)) hrf
  · have := r.1.isLt
    simp at a
    omega
termination_by p.2.val
decreasing_by exact b.le

/-- Token `p` one step up or right of the square `d` of the upper diagonal, second player to move. -/
theorem nerun (k : ℕ) (d p : Square k) (V : Finset (Square k)) (h2 : d.2.val = d.1.val + 2)
    (hdV : d ∈ V) (hs : Step d p)
    (hV : ∀ v ∈ V, v.1.val < v.2.val ∧ v.1.val + v.2.val ≤ p.1.val + p.2.val) : Winning k p V := by
  have := hV d hdV
  have := p.2.isLt
  simp only [Step, Fin.ext_iff] at hs
  by_cases h : d.2.val = 2 * k
  · exact descent k p V (by omega) (fun v hv => by have := hV v hv; omega) fun e _ _ => by
      have := e.2.isLt; omega
  refine Winning.step (q := (⟨d.1 + 1, by omega⟩, ⟨d.2 + 1, by omega⟩))
    (by simp [Step, Fin.ext_iff]; omega) (fun h => by have := hV _ h; simp at this; omega)
    fun r hr hrf => ?_
  rcases hr with ⟨a, b⟩ | hr
  · exact absurd (by simp [Prod.ext (Fin.ext (Nat.succ.inj a)) (Fin.ext (Nat.succ.inj b)), hdV]) hrf
  refine nerun k _ r _ (by simp; omega)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (.inr hr) ?_
  simp only [Fin.ext_iff] at hr
  simp only [Finset.forall_mem_insert]
  exact ⟨by omega, by simp; omega, fun v hv => by have := hV v hv; omega⟩
termination_by 2 * k - d.1.val

end OMA.P_mo_363120_R1_H2_R1_H2

open OMA.S_mo_363120 OMA.P_mo_363120_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_363120_R1_H2_R1.H2 := by
  intro k start first h2above hfirst
  refine nerun k start first {start, first} h2above (by simp) (.inr hfirst) ?_
  simp [Fin.ext_iff] at hfirst ⊢
  omega
