import OMAReductions.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

-- Reduction OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1 of OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
-- Credit: @thread3d
--
-- Further split a slow certificate interval into four smaller decimal-table chunks.

namespace OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 26
  let m := D[26]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 611606 ≤ r → r ≤ 639105 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H2 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 26
  let m := D[26]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 639106 ≤ r → r ≤ 666605 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H3 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 26
  let m := D[26]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 666606 ≤ r → r ≤ 694105 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H4 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 26
  let m := D[26]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 694106 ≤ r → r ≤ 721605 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 r hge hle hrlo hrm
  by_cases h1le : r ≤ 639105
  · exact h1 r hge h1le hrlo hrm
  by_cases h2le : r ≤ 666605
  · exact h2 r (by omega) h2le hrlo hrm
  by_cases h3le : r ≤ 694105
  · exact h3 r (by omega) h3le hrlo hrm
  · exact h4 r (by omega) hle hrlo hrm

end OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
