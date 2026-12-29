import OMAReductions.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Reduction oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1 of step oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2
-- Credit: @thread3d
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean
--
-- Split prefix length n = 30 (7542307 <= r <= 11727041) into four equal quarters.

namespace OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 30
  let m := D[30]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 7542307 ≤ r → r ≤ 8588489 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H2 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 30
  let m := D[30]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 8588490 ≤ r → r ≤ 9634673 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H3 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 30
  let m := D[30]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 9634674 ≤ r → r ≤ 10680857 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H4 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 30
  let m := D[30]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 10680858 ≤ r → r ≤ 11727041 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 r hlo hhi
  have hlo' : 7542307 ≤ r := by
    have hval : ([1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616].take 30).getLastD 0 = 56886394882249 := rfl
    rw [hval] at hlo
    by_contra hlt
    have hsq : r * r ≤ 7542306 * 7542306 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hhi' : r ≤ 11727041 := by
    have hval : [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616][30]?.getD 0 = 137523514069764 := rfl
    rw [hval] at hhi
    by_contra hgt
    have hsq : 11727042 * 11727042 ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases c1 : r ≤ 8588489
  · exact h1 r hlo' c1 hlo hhi
  · by_cases c2 : r ≤ 9634673
    · exact h2 r (by omega) c2 hlo hhi
    · by_cases c3 : r ≤ 10680857
      · exact h3 r (by omega) c3 hlo hhi
      · exact h4 r (by omega) hhi' hlo hhi

end OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
