import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1.H1.R1
-- Credit: @Williamwzy18
-- H1 := forall m n, m <= 300 -> 82 <= n -> n + 5 <= m -> (n + 3) % 4 = 1 -> (n + 3) % 3 != 0 ->
--   (m + 3) % 4 = 2 -> (m + 3) % 3 = 0 ->
--   3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) != 4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))
-- Method: bracketing between consecutive values of tripleProduct m = 3 * fiveProduct m, verified by kernel computation.
-- The congruence hypotheses are not needed.

private def fiveProduct (n : Nat) : Nat :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private def tripleProduct (n : Nat) : Nat :=
  3 * fiveProduct n

private theorem tripleProduct_mono : Monotone tripleProduct := by
  intro a b hab
  unfold tripleProduct fiveProduct
  gcongr

private def lowerIndex (target : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if tripleProduct mid < target then lowerIndex target fuel mid hi
    else lowerIndex target fuel lo mid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBrackets :
    forall n : Fin 296, 82 <= n.val ->
      let target := 4 * fiveProduct n.val
      let k := lowerIndex target 10 0 1024
      tripleProduct k < target /\ target < tripleProduct (k + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro m n hm hn hsep _ _ _ _
  have hbound : n < 296 := by omega
  let k := lowerIndex (4 * fiveProduct n) 10 0 1024
  have hbracket : tripleProduct k < 4 * fiveProduct n /\ 4 * fiveProduct n < tripleProduct (k + 1) :=
    checkedBrackets ⟨n, hbound⟩ hn
  change tripleProduct m ≠ 4 * fiveProduct n
  by_cases h : m ≤ k
  · exact ne_of_lt (lt_of_le_of_lt (tripleProduct_mono h) hbracket.1)
  · have h' : k + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hbracket.2 (tripleProduct_mono h'))
