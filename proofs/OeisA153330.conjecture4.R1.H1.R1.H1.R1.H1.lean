import OMAReductions.R_OeisA153330_conjecture4_R1_H1_R1_H1_R1

-- Credit: @benfavre
-- Credit: @ErwinTxp
-- Source: OEIS A153330, signs and relative sizes of the parity-count
-- differences. Reuses my first-hit evaluator from PR #389279, with a
-- separate check for all three signs and no bound on the odd-step gap.

open OeisA153330

namespace AdjacentSlopes

-- Count steps and even arguments before the first hit. A time above the
-- initial fuel signals exhaustion, so it cannot certify a trajectory.
private def walk : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | f+1, n =>
    if n = 1 then (0, 0) else
      let v := walk f (collatzStep n)
      (v.1 + 1, v.2 + if n % 2 = 0 then 1 else 0)

private def success (a b : ℕ × ℕ) : Prop :=
  let x := ((a.1-a.2 : ℕ) : ℤ) - ((b.1-b.2 : ℕ) : ℤ)
  let y := (a.2 : ℤ) - b.2
  a.1 ≤ 128 ∧ b.1 ≤ 128 ∧
    (x = 0 → y = 0) ∧
    (0 < x → 0 < y ∧ 3*x ≤ 2*y ∧ y ≤ 2*x) ∧
    (x < 0 → y < 0 ∧ 2*y ≤ 3*x ∧ 2*x ≤ y)

private instance (a b : ℕ × ℕ) : Decidable (success a b) := by
  unfold success
  infer_instance

private def row (n : ℕ) : Bool :=
  decide (success (walk 128 n) (walk 128 (n+1)))

set_option maxHeartbeats 2400000 in
private theorem table : (List.range' 3 298).all row = true := by
  decide +kernel

private def evens (n k : ℕ) :=
  ((Finset.range k).filter fun i => collatzStep^[i] n % 2 = 0).card

private theorem count_succ (n k : ℕ) :
    evens n (k+1) = evens (collatzStep n) k + if n % 2 = 0 then 1 else 0 := by
  simp only [evens, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
    Function.iterate_zero_apply]
  rfl

private theorem correct (f n : ℕ) (hf : (walk f n).1 ≤ f) :
    IsLeast {k : ℕ | collatzStep^[k] n = 1} (walk f n).1 ∧
    (walk f n).2 = evens n (walk f n).1 := by
  induction f generalizing n with
  | zero => simp [walk] at hf
  | succ f ih =>
    by_cases hn : n = 1
    · subst n
      simp only [walk, if_true]
      exact ⟨⟨rfl, fun _ _ => Nat.zero_le _⟩, by simp [evens]⟩
    simp only [walk, if_neg hn, Nat.add_le_add_iff_right] at hf ⊢
    obtain ⟨⟨hit,least⟩,count⟩ := ih (collatzStep n) hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, Function.iterate_succ_apply]
      exact hit
    · intro j hj
      cases j with
      | zero => exact (hn hj).elim
      | succ j =>
        rw [Set.mem_ofPred_eq, Function.iterate_succ_apply] at hj
        exact Nat.succ_le_succ (least hj)
    · rw [count_succ, count]

private theorem matchesCounts {n s e : ℕ} (hn : 0 < n)
    (h : collatzSteps n = some s) (he : e = evens n s)
    (hf : (walk 128 n).1 ≤ 128) : walk 128 n = (s,e) := by
  obtain ⟨least,count⟩ := correct _ _ hf
  have hex : ∃ k : ℕ, collatzStep^[k] n = 1 := ⟨_,least.1⟩
  rw [collatzSteps, if_neg hn.ne', if_pos hex, least.csInf_eq] at h
  have hs := Option.some.inj h
  exact Prod.ext hs (by rw [count,hs,he])

end AdjacentSlopes

theorem OMA.solution : OMA.R_OeisA153330_conjecture4_R1_H1_R1_H1_R1.H1 := by
  intro n s1 s2 ev1 od1 ev2 od2 hb hn hs1 hs2 he1 ho1 he2 ho2
  have hm : n ∈ List.range' 3 298 := List.mem_range'_1.mpr ⟨hn, by omega⟩
  have hrow := List.all_eq_true.mp AdjacentSlopes.table n hm
  unfold AdjacentSlopes.row at hrow
  have hc := of_decide_eq_true hrow
  have h1 := AdjacentSlopes.matchesCounts (by omega : 0 < n) hs1 he1 hc.1
  have h2 := AdjacentSlopes.matchesCounts (by omega : 0 < n+1) hs2 he2 hc.2.1
  rw [h1,h2] at hc
  subst od1
  subst od2
  exact hc.2.2
