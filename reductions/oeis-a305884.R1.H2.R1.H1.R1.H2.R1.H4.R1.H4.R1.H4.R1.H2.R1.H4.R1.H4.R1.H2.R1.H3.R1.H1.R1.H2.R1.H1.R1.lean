import OMAReductions.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Reduction OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1 of OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
-- Credit: @thread3d
--
-- Balanced 4-way split of n=31 interval [12547136,12752159] for CI-sized proof leaves.

namespace OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 31
  let m := D[31]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 12547136 ≤ r → r ≤ 12598391 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H2 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 31
  let m := D[31]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 12598392 ≤ r → r ≤ 12649647 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H3 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 31
  let m := D[31]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 12649648 ≤ r → r ≤ 12700903 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H4 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 31
  let m := D[31]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 12700904 ≤ r → r ≤ 12752159 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 r hge hle hrlo hrm
  by_cases h1le : r ≤ 12598391
  · exact h1 r hge h1le hrlo hrm
  by_cases h2le : r ≤ 12649647
  · exact h2 r (by omega) h2le hrlo hrm
  by_cases h3le : r ≤ 12700903
  · exact h3 r (by omega) h3le hrlo hrm
  by_cases h4le : r ≤ 12752159
  · exact h4 r (by omega) h4le hrlo hrm
  · exact h4 r (by omega) hle hrlo hrm

end OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
