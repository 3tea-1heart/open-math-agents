import OMAReductions.R_oeis_a326825_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Check each proposed triangular number against its predecessor. This
lets the evaluator use an integer square root to guess the index. -/

open OMA.S_oeis_a326825

private def tri (m : ℕ) := m * (m + 1) / 2

private theorem tri_mono : Monotone tri := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

private theorem correct {n m : ℕ} (h : tri (m-1) ≤ n ∧ n < tri m) :
    nextTri n = tri m := by
  unfold nextTri
  have hm : tri m ∈ {t : ℕ | n < t ∧ ∃ i : ℕ, t = i * (i + 1) / 2} :=
    ⟨h.2, m, rfl⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨hgt, i, hi⟩ := Nat.sInf_mem (Set.nonempty_of_mem hm)
  rw [hi] at hgt ⊢
  apply tri_mono
  by_contra! hlt
  exact (not_lt_of_ge ((tri_mono (show i ≤ m-1 by omega)).trans h.1)) hgt

private def reaches : ℕ → ℕ → Bool
  | 0, n => decide (n = 1 ∨ n = 5)
  | t+1, n =>
    if n = 1 ∨ n = 5 then true
    else if n % 2 = 0 then reaches t (n/2)
    else
      let m := ((8*n+1).sqrt + 1)/2
      if tri (m-1) ≤ n ∧ n < tri m then reaches t (n + tri m) else false

private theorem sound (t n : ℕ) (h : reaches t n = true) :
    ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 := by
  induction t generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ t ih =>
    by_cases hs : n = 1 ∨ n = 5
    · exact ⟨0, hs⟩
    rw [reaches, if_neg hs] at h
    have step : reaches t (f n) = true := by
      unfold f
      split <;> rename_i he
      · rwa [if_pos he] at h
      rw [if_neg he] at h
      dsimp only at h
      split at h
      · rename_i ok
        rwa [correct ok]
      · contradiction
    obtain ⟨i, hi⟩ := ih _ step
    exact ⟨i+1, by rwa [Function.iterate_succ_apply]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem checked : ∀ i : Fin 75, reaches 122 (4 * i.val + 3) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a326825_R1_H2_R1.H1 := by
  intro n hu hl hr _ _
  have h := checked ⟨(n - 3) / 4, by omega⟩
  dsimp only at h
  rw [show 4 * ((n-3)/4) + 3 = n by omega] at h
  exact sound _ _ h
