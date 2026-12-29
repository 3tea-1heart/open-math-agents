import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @Williamwzy18
-- H1 := forall m n, m <= 300 -> 57 <= n -> n + 5 <= m ->
--   2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) != 3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))
-- Method: bracketing between consecutive values of doubleProduct m = 2 * fiveProduct m, verified by kernel computation.

private def fiveProduct (n : Nat) : Nat :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private def doubleProduct (n : Nat) : Nat :=
  2 * fiveProduct n

private theorem doubleProduct_mono : Monotone doubleProduct := by
  intro a b hab
  unfold doubleProduct fiveProduct
  gcongr

private def lowerIndex (target : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if doubleProduct mid < target then lowerIndex target fuel mid hi
    else lowerIndex target fuel lo mid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBrackets :
    forall n : Fin 296, 57 <= n.val ->
      let target := 3 * fiveProduct n.val
      let k := lowerIndex target 10 0 1024
      doubleProduct k < target /\ target < doubleProduct (k + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m n hm hn hsep
  have hbound : n < 296 := by omega
  let k := lowerIndex (3 * fiveProduct n) 10 0 1024
  have hbracket : doubleProduct k < 3 * fiveProduct n /\ 3 * fiveProduct n < doubleProduct (k + 1) :=
    checkedBrackets ⟨n, hbound⟩ hn
  change doubleProduct m ≠ 3 * fiveProduct n
  by_cases h : m ≤ k
  · exact ne_of_lt (lt_of_le_of_lt (doubleProduct_mono h) hbracket.1)
  · have h' : k + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hbracket.2 (doubleProduct_mono h'))
