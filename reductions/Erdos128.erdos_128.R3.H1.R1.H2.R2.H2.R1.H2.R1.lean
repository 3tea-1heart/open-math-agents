import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1

/-!
# Mixed, one-sided Wagner stability for sparse halves

Delete r arbitrary vertices and then at most k ordinary edges so the remainder
maps to the Wagner graph on eight sites, with unlimited missing model edges.
The proof below gives a sparse floor-half whenever 2000nr + 12000k ≤ n².
It does not assume regularity, equal fibres or a bound on local editing.

On eight thick fibres an exact finite tangent certificate guarantees a
fractional half of cost at most 239n²/12000. A thin fibre instead produces a
five-colouring after at most n²/1000 edge deletions. The parent already
excludes the latter case; in the general graph theorem the merged proof
#384090 supplies this pentagon edit implication. See Ivan Reznikov,
"Sparse Halves of Graphs Homomorphic to the Clebsch Graph", section 8, for
qualitative stability in the broader Clebsch setting. No priority claim.

The two remaining cases concern the strictly larger mixed edit band and its
complement. The unrestricted Erdős conjecture is not solved.
-/
-- Reduction of Erdos128.erdos_128.R3.H1.R1.H2.R2.H2.R1.H2
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tan (x p t:ℚ)(hx:0<x)(hc:239/12000≤x*p) :
    0≤t^2*p+(239/12000)*x-2*(239/12000)*t:=by
  by_contra hn
  have neg:=mul_neg_of_neg_of_pos (lt_of_not_ge hn) hx
  have e:=mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hc)
  have f:=mul_nonneg (show (0:ℚ)≤239/12000 by norm_num) (sq_nonneg (x-t))
  nlinarith only [neg,e,f]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber0 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 4) (1/2-(w 2+w 3+w 4)) (53/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
    have t2 := tan (w 2) (1/2-(w 2+w 3+w 4)) (53/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
    have t3 := tan (w 5) (1/2-(w 3+w 4+w 5)) (53/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
    have t4 := tan (w 3) (1/2-(w 3+w 4+w 5)) (53/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
    linarith only [tot, h2, t1, t2, t3, t4]
  exact @chamber0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber1 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (53/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
    have t2 := tan (w 5) (1/2-(w 3+w 4+w 5)) (53/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
    have t3 := tan (w 3) (1/2-(w 3+w 4+w 5)) (53/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
    have t4 := tan (w 6) (1/2-(w 4+w 5+w 6)) (53/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
    linarith only [tot, h3, t1, t2, t3, t4]
  exact @chamber1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber2 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber2 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (84/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
    have t2 := tan (w 0) (1/2-(w 6+w 7+w 0)) (83/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
    have t3 := tan (w 0) (1/2-(w 6+w 7+w 0)) (84/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
    have t4 := tan (w 5) (1/2-(w 3+w 4+w 5)) (83/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
    have t5 := tan (w 3) (1/2-(w 3+w 4+w 5)) (83/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
    linarith only [tot, mn 4, t1, t2, t3, t4, t5]
  exact @chamber2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber3 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber3 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (53/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
    have t2 := tan (w 5) (1/2-(w 3+w 4+w 5)) (53/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
    have t3 := tan (w 3) (1/2-(w 3+w 4+w 5)) (53/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
    have t4 := tan (w 6) (1/2-(w 4+w 5+w 6)) (53/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
    linarith only [tot, h3, t1, t2, t3, t4]
  exact @chamber3

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber4 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber4 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 3) (1/2-(w 1+w 2+w 3)) (83/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 1+w 2+w 3)) from (bad 0 h0).2)
    have t2 := tan (w 1) (1/2-(w 1+w 2+w 3)) (83/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
    have t3 := tan (w 6) (1/2-(w 6+w 7+w 0)) (83/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
    have t4 := tan (w 6) (1/2-(w 6+w 7+w 0)) (84/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
    have t5 := tan (w 6) (1/2-(w 4+w 5+w 6)) (84/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
    linarith only [tot, mn 2, t1, t2, t3, t4, t5]
  exact @chamber4

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber5 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber5 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (83/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
    have t2 := tan (w 1) (1/2-(w 1+w 2+w 3)) (83/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
    have t3 := tan (w 1) (1/2-(w 1+w 2+w 3)) (84/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
    have t4 := tan (w 1) (1/2-(w 7+w 0+w 1)) (84/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
    have t5 := tan (w 6) (1/2-(w 4+w 5+w 6)) (83/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
    linarith only [tot, mn 5, t1, t2, t3, t4, t5]
  exact @chamber5

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber6 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber6 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 3) (1/2-(w 1+w 2+w 3)) (84/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 1+w 2+w 3)) from (bad 0 h0).2)
    have t2 := tan (w 0) (1/2-(w 6+w 7+w 0)) (83/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
    have t3 := tan (w 6) (1/2-(w 6+w 7+w 0)) (83/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
    have t4 := tan (w 3) (1/2-(w 3+w 4+w 5)) (83/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
    have t5 := tan (w 3) (1/2-(w 3+w 4+w 5)) (84/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
    linarith only [tot, mn 7, t1, t2, t3, t4, t5]
  exact @chamber6

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber7 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)), False :=by
  intro waTriple four
  have chamber7 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h3:1/2≤(w 3+w 4+w 5+w 6)) : False :=by
    have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (53/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
    have t2 := tan (w 7) (1/2-(w 5+w 6+w 7)) (53/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 5+w 6+w 7)) from (bad 4 h4).2)
    have t3 := tan (w 5) (1/2-(w 5+w 6+w 7)) (53/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
    have t4 := tan (w 6) (1/2-(w 6+w 7+w 0)) (53/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
    have t5 := tan (w 6) (1/2-(w 4+w 5+w 6)) (53/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
    linarith only [tot, h5, t1, t2, t3, t4, t5]
  exact @chamber7

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber8 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber8 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (53/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
    have t2 := tan (w 3) (1/2-(w 1+w 2+w 3)) (53/420)
      (by linarith only [mn 3]) (show 239/12000≤w 3*(1/2-(w 1+w 2+w 3)) from (bad 0 h0).2)
    have t3 := tan (w 1) (1/2-(w 1+w 2+w 3)) (53/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
    have t4 := tan (w 2) (1/2-(w 2+w 3+w 4)) (53/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
    have t5 := tan (w 2) (1/2-(w 0+w 1+w 2)) (53/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
    linarith only [tot, h1, t1, t2, t3, t4, t5]
  exact @chamber8

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber9 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber9 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 7) (1/2-(w 5+w 6+w 7)) (84/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 5+w 6+w 7)) from (bad 4 h4).2)
    have t2 := tan (w 4) (1/2-(w 2+w 3+w 4)) (83/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
    have t3 := tan (w 2) (1/2-(w 2+w 3+w 4)) (83/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
    have t4 := tan (w 7) (1/2-(w 7+w 0+w 1)) (83/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
    have t5 := tan (w 7) (1/2-(w 7+w 0+w 1)) (84/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
    linarith only [tot, mn 3, t1, t2, t3, t4, t5]
  exact @chamber9

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber10 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber10 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (83/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
    have t2 := tan (w 5) (1/2-(w 5+w 6+w 7)) (83/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
    have t3 := tan (w 5) (1/2-(w 5+w 6+w 7)) (84/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
    have t4 := tan (w 5) (1/2-(w 3+w 4+w 5)) (84/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
    have t5 := tan (w 2) (1/2-(w 0+w 1+w 2)) (83/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
    linarith only [tot, mn 1, t1, t2, t3, t4, t5]
  exact @chamber10

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber11 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber11 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h2:1/2≤(w 2+w 3+w 4+w 5))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 7) (1/2-(w 5+w 6+w 7)) (83/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 5+w 6+w 7)) from (bad 4 h4).2)
    have t2 := tan (w 5) (1/2-(w 5+w 6+w 7)) (83/420)
      (by linarith only [mn 5]) (show 239/12000≤w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
    have t3 := tan (w 2) (1/2-(w 2+w 3+w 4)) (83/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
    have t4 := tan (w 2) (1/2-(w 2+w 3+w 4)) (84/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
    have t5 := tan (w 2) (1/2-(w 0+w 1+w 2)) (84/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
    linarith only [tot, mn 6, t1, t2, t3, t4, t5]
  exact @chamber11

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber12 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber12 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (53/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
    have t2 := tan (w 1) (1/2-(w 7+w 0+w 1)) (53/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
    have t3 := tan (w 7) (1/2-(w 7+w 0+w 1)) (53/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
    have t4 := tan (w 2) (1/2-(w 0+w 1+w 2)) (53/420)
      (by linarith only [mn 2]) (show 239/12000≤w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
    linarith only [tot, h7, t1, t2, t3, t4]
  exact @chamber12

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber13 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber13 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h1:1/2≤(w 1+w 2+w 3+w 4))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (84/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
    have t2 := tan (w 4) (1/2-(w 2+w 3+w 4)) (83/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
    have t3 := tan (w 4) (1/2-(w 2+w 3+w 4)) (84/420)
      (by linarith only [mn 4]) (show 239/12000≤w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
    have t4 := tan (w 1) (1/2-(w 7+w 0+w 1)) (83/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
    have t5 := tan (w 7) (1/2-(w 7+w 0+w 1)) (83/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
    linarith only [tot, mn 0, t1, t2, t3, t4, t5]
  exact @chamber13

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber14 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber14 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h0:1/2≤(w 0+w 1+w 2+w 3))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (53/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
    have t2 := tan (w 0) (1/2-(w 6+w 7+w 0)) (53/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
    have t3 := tan (w 6) (1/2-(w 6+w 7+w 0)) (53/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
    have t4 := tan (w 1) (1/2-(w 7+w 0+w 1)) (53/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
    have t5 := tan (w 7) (1/2-(w 7+w 0+w 1)) (53/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
    linarith only [tot, h7, t1, t2, t3, t4, t5]
  exact @chamber14

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chamber15 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)), False :=by
  intro waTriple four
  have chamber15 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤w i)(bad:∀i:Fin 8, 1/2≤four w i → 239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)))(h4:1/2≤(w 4+w 5+w 6+w 7))(h5:1/2≤(w 5+w 6+w 7+w 0))(h6:1/2≤(w 6+w 7+w 0+w 1))(h7:1/2≤(w 7+w 0+w 1+w 2)) : False :=by
    have t1 := tan (w 0) (1/2-(w 6+w 7+w 0)) (53/420)
      (by linarith only [mn 0]) (show 239/12000≤w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
    have t2 := tan (w 6) (1/2-(w 6+w 7+w 0)) (53/420)
      (by linarith only [mn 6]) (show 239/12000≤w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
    have t3 := tan (w 1) (1/2-(w 7+w 0+w 1)) (53/420)
      (by linarith only [mn 1]) (show 239/12000≤w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
    have t4 := tan (w 7) (1/2-(w 7+w 0+w 1)) (53/420)
      (by linarith only [mn 7]) (show 239/12000≤w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
    linarith only [tot, h6, t1, t2, t3, t4]
  exact @chamber15

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cheap :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  ∀(w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i), ∃i:Fin 8,1/2≤four w i ∧ (w i*(1/2-waTriple w i)<239/12000 ∨ w (i+3)*(1/2-waTriple w (i+1))<239/12000) :=by
  intro waTriple four
  have cheap (w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i) : ∃i:Fin 8,1/2≤four w i ∧ (w i*(1/2-waTriple w i)<239/12000 ∨ w (i+3)*(1/2-waTriple w (i+1))<239/12000) :=by
    by_contra no
    have bad : ∀i:Fin 8,1/2≤four w i→239/12000≤w i*(1/2-waTriple w i) ∧ 239/12000≤w (i+3)*(1/2-waTriple w (i+1)):=by
      intro i hi
      constructor
      · exact le_of_not_gt (fun z=>no ⟨i,hi,Or.inl z⟩)
      · exact le_of_not_gt (fun z=>no ⟨i,hi,Or.inr z⟩)
    have tot : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1 :=by simpa [Fin.sum_univ_succ, ← add_assoc] using sumw
    have b0 : 1/2≤(w 0+w 1+w 2+w 3) ∨ 1/2≤(w 4+w 5+w 6+w 7):=by
      by_cases h:1/2≤(w 0+w 1+w 2+w 3)
      · exact Or.inl h
      · exact Or.inr (by linarith only [tot,h])
    have b1 : 1/2≤(w 1+w 2+w 3+w 4) ∨ 1/2≤(w 5+w 6+w 7+w 0):=by
      by_cases h:1/2≤(w 1+w 2+w 3+w 4)
      · exact Or.inl h
      · exact Or.inr (by linarith only [tot,h])
    have b2 : 1/2≤(w 2+w 3+w 4+w 5) ∨ 1/2≤(w 6+w 7+w 0+w 1):=by
      by_cases h:1/2≤(w 2+w 3+w 4+w 5)
      · exact Or.inl h
      · exact Or.inr (by linarith only [tot,h])
    have b3 : 1/2≤(w 3+w 4+w 5+w 6) ∨ 1/2≤(w 7+w 0+w 1+w 2):=by
      by_cases h:1/2≤(w 3+w 4+w 5+w 6)
      · exact Or.inl h
      · exact Or.inr (by linarith only [tot,h])
    rcases b0 with h0|h4 <;> rcases b1 with h1|h5 <;> rcases b2 with h2|h6 <;> rcases b3 with h3|h7
    · exact chamber0 w tot mn bad h0 h1 h2 h3
    · exact chamber8 w tot mn bad h0 h1 h2 h7
    · exact chamber4 w tot mn bad h0 h1 h6 h3
    · exact chamber12 w tot mn bad h0 h1 h6 h7
    · exact chamber2 w tot mn bad h0 h5 h2 h3
    · exact chamber10 w tot mn bad h0 h5 h2 h7
    · exact chamber6 w tot mn bad h0 h5 h6 h3
    · exact chamber14 w tot mn bad h0 h5 h6 h7
    · exact chamber1 w tot mn bad h4 h1 h2 h3
    · exact chamber9 w tot mn bad h4 h1 h2 h7
    · exact chamber5 w tot mn bad h4 h1 h6 h3
    · exact chamber13 w tot mn bad h4 h1 h6 h7
    · exact chamber3 w tot mn bad h4 h5 h2 h3
    · exact chamber11 w tot mn bad h4 h5 h2 h7
    · exact chamber7 w tot mn bad h4 h5 h6 h3
    · exact chamber15 w tot mn bad h4 h5 h6 h7
  exact @cheap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual0_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 0≤1/2)(high:1/2≤four w 0)(cost:w 0*(1/2-waTriple w 0)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual0_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 0≤1/2)(high:1/2≤four w 0)(cost:w 0*(1/2-waTriple w 0)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, w 1, w 2, (1/2-waTriple w 0), 0, 0, 0, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 0≤w 3:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 0*(1/2-waTriple w 0)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(w 0)*((1/2-waTriple w 0))+(w 0)*(0)+(w 0)*(0)+0+0)+(0+0+0+0+(w 1)*(0)+(w 1)*(0)+(w 1)*(0)+0)+(0+0+0+0+0+(w 2)*(0)+(w 2)*(0)+(w 2)*(0))+(((1/2-waTriple w 0))*(w 0)+0+0+0+0+0+((1/2-waTriple w 0))*(0)+((1/2-waTriple w 0))*(0))+((0)*(w 0)+(0)*(w 1)+0+0+0+0+0+(0)*(0))+((0)*(w 0)+(0)*(w 1)+(0)*(w 2)+0+0+0+0+0)+(0+(0)*(w 1)+(0)*(w 2)+(0)*((1/2-waTriple w 0))+0+0+0+0)+(0+0+(0)*(w 2)+(0)*((1/2-waTriple w 0))+(0)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual0_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual0_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 1≤1/2)(high:1/2≤four w 0)(cost:w 3*(1/2-waTriple w 1)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual0_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 1≤1/2)(high:1/2≤four w 0)(cost:w 3*(1/2-waTriple w 1)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![(1/2-waTriple w 1), w 1, w 2, w 3, 0, 0, 0, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 1≤w 0:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 3*(1/2-waTriple w 1)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+((1/2-waTriple w 1))*(w 3)+((1/2-waTriple w 1))*(0)+((1/2-waTriple w 1))*(0)+0+0)+(0+0+0+0+(w 1)*(0)+(w 1)*(0)+(w 1)*(0)+0)+(0+0+0+0+0+(w 2)*(0)+(w 2)*(0)+(w 2)*(0))+((w 3)*((1/2-waTriple w 1))+0+0+0+0+0+(w 3)*(0)+(w 3)*(0))+((0)*((1/2-waTriple w 1))+(0)*(w 1)+0+0+0+0+0+(0)*(0))+((0)*((1/2-waTriple w 1))+(0)*(w 1)+(0)*(w 2)+0+0+0+0+0)+(0+(0)*(w 1)+(0)*(w 2)+(0)*(w 3)+0+0+0+0)+(0+0+(0)*(w 2)+(0)*(w 3)+(0)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual0_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual1_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 1≤1/2)(high:1/2≤four w 1)(cost:w 1*(1/2-waTriple w 1)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual1_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 1≤1/2)(high:1/2≤four w 1)(cost:w 1*(1/2-waTriple w 1)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, w 1, w 2, w 3, (1/2-waTriple w 1), 0, 0, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 1≤w 4:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 1*(1/2-waTriple w 1)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(w 3)+(0)*((1/2-waTriple w 1))+(0)*(0)+0+0)+(0+0+0+0+(w 1)*((1/2-waTriple w 1))+(w 1)*(0)+(w 1)*(0)+0)+(0+0+0+0+0+(w 2)*(0)+(w 2)*(0)+(w 2)*(0))+((w 3)*(0)+0+0+0+0+0+(w 3)*(0)+(w 3)*(0))+(((1/2-waTriple w 1))*(0)+((1/2-waTriple w 1))*(w 1)+0+0+0+0+0+((1/2-waTriple w 1))*(0))+((0)*(0)+(0)*(w 1)+(0)*(w 2)+0+0+0+0+0)+(0+(0)*(w 1)+(0)*(w 2)+(0)*(w 3)+0+0+0+0)+(0+0+(0)*(w 2)+(0)*(w 3)+(0)*((1/2-waTriple w 1))+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual1_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual1_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 2≤1/2)(high:1/2≤four w 1)(cost:w 4*(1/2-waTriple w 2)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual1_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 2≤1/2)(high:1/2≤four w 1)(cost:w 4*(1/2-waTriple w 2)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, (1/2-waTriple w 2), w 2, w 3, w 4, 0, 0, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 2≤w 1:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 4*(1/2-waTriple w 2)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(w 3)+(0)*(w 4)+(0)*(0)+0+0)+(0+0+0+0+((1/2-waTriple w 2))*(w 4)+((1/2-waTriple w 2))*(0)+((1/2-waTriple w 2))*(0)+0)+(0+0+0+0+0+(w 2)*(0)+(w 2)*(0)+(w 2)*(0))+((w 3)*(0)+0+0+0+0+0+(w 3)*(0)+(w 3)*(0))+((w 4)*(0)+(w 4)*((1/2-waTriple w 2))+0+0+0+0+0+(w 4)*(0))+((0)*(0)+(0)*((1/2-waTriple w 2))+(0)*(w 2)+0+0+0+0+0)+(0+(0)*((1/2-waTriple w 2))+(0)*(w 2)+(0)*(w 3)+0+0+0+0)+(0+0+(0)*(w 2)+(0)*(w 3)+(0)*(w 4)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual1_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual2_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 2≤1/2)(high:1/2≤four w 2)(cost:w 2*(1/2-waTriple w 2)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual2_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 2≤1/2)(high:1/2≤four w 2)(cost:w 2*(1/2-waTriple w 2)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, w 2, w 3, w 4, (1/2-waTriple w 2), 0, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 2≤w 5:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 2*(1/2-waTriple w 2)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(w 3)+(0)*(w 4)+(0)*((1/2-waTriple w 2))+0+0)+(0+0+0+0+(0)*(w 4)+(0)*((1/2-waTriple w 2))+(0)*(0)+0)+(0+0+0+0+0+(w 2)*((1/2-waTriple w 2))+(w 2)*(0)+(w 2)*(0))+((w 3)*(0)+0+0+0+0+0+(w 3)*(0)+(w 3)*(0))+((w 4)*(0)+(w 4)*(0)+0+0+0+0+0+(w 4)*(0))+(((1/2-waTriple w 2))*(0)+((1/2-waTriple w 2))*(0)+((1/2-waTriple w 2))*(w 2)+0+0+0+0+0)+(0+(0)*(0)+(0)*(w 2)+(0)*(w 3)+0+0+0+0)+(0+0+(0)*(w 2)+(0)*(w 3)+(0)*(w 4)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual2_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual2_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 3≤1/2)(high:1/2≤four w 2)(cost:w 5*(1/2-waTriple w 3)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual2_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 3≤1/2)(high:1/2≤four w 2)(cost:w 5*(1/2-waTriple w 3)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, (1/2-waTriple w 3), w 3, w 4, w 5, 0, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 3≤w 2:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 5*(1/2-waTriple w 3)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(w 3)+(0)*(w 4)+(0)*(w 5)+0+0)+(0+0+0+0+(0)*(w 4)+(0)*(w 5)+(0)*(0)+0)+(0+0+0+0+0+((1/2-waTriple w 3))*(w 5)+((1/2-waTriple w 3))*(0)+((1/2-waTriple w 3))*(0))+((w 3)*(0)+0+0+0+0+0+(w 3)*(0)+(w 3)*(0))+((w 4)*(0)+(w 4)*(0)+0+0+0+0+0+(w 4)*(0))+((w 5)*(0)+(w 5)*(0)+(w 5)*((1/2-waTriple w 3))+0+0+0+0+0)+(0+(0)*(0)+(0)*((1/2-waTriple w 3))+(0)*(w 3)+0+0+0+0)+(0+0+(0)*((1/2-waTriple w 3))+(0)*(w 3)+(0)*(w 4)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual2_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual3_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 3≤1/2)(high:1/2≤four w 3)(cost:w 3*(1/2-waTriple w 3)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual3_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 3≤1/2)(high:1/2≤four w 3)(cost:w 3*(1/2-waTriple w 3)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, w 3, w 4, w 5, (1/2-waTriple w 3), 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 3≤w 6:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 3*(1/2-waTriple w 3)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(w 3)+(0)*(w 4)+(0)*(w 5)+0+0)+(0+0+0+0+(0)*(w 4)+(0)*(w 5)+(0)*((1/2-waTriple w 3))+0)+(0+0+0+0+0+(0)*(w 5)+(0)*((1/2-waTriple w 3))+(0)*(0))+((w 3)*(0)+0+0+0+0+0+(w 3)*((1/2-waTriple w 3))+(w 3)*(0))+((w 4)*(0)+(w 4)*(0)+0+0+0+0+0+(w 4)*(0))+((w 5)*(0)+(w 5)*(0)+(w 5)*(0)+0+0+0+0+0)+(0+((1/2-waTriple w 3))*(0)+((1/2-waTriple w 3))*(0)+((1/2-waTriple w 3))*(w 3)+0+0+0+0)+(0+0+(0)*(0)+(0)*(w 3)+(0)*(w 4)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual3_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual3_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 4≤1/2)(high:1/2≤four w 3)(cost:w 6*(1/2-waTriple w 4)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual3_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 4≤1/2)(high:1/2≤four w 3)(cost:w 6*(1/2-waTriple w 4)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, (1/2-waTriple w 4), w 4, w 5, w 6, 0]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 4≤w 3:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 6*(1/2-waTriple w 4)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*((1/2-waTriple w 4))+(0)*(w 4)+(0)*(w 5)+0+0)+(0+0+0+0+(0)*(w 4)+(0)*(w 5)+(0)*(w 6)+0)+(0+0+0+0+0+(0)*(w 5)+(0)*(w 6)+(0)*(0))+(((1/2-waTriple w 4))*(0)+0+0+0+0+0+((1/2-waTriple w 4))*(w 6)+((1/2-waTriple w 4))*(0))+((w 4)*(0)+(w 4)*(0)+0+0+0+0+0+(w 4)*(0))+((w 5)*(0)+(w 5)*(0)+(w 5)*(0)+0+0+0+0+0)+(0+(w 6)*(0)+(w 6)*(0)+(w 6)*((1/2-waTriple w 4))+0+0+0+0)+(0+0+(0)*(0)+(0)*((1/2-waTriple w 4))+(0)*(w 4)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual3_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual4_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 4≤1/2)(high:1/2≤four w 4)(cost:w 4*(1/2-waTriple w 4)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual4_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 4≤1/2)(high:1/2≤four w 4)(cost:w 4*(1/2-waTriple w 4)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, 0, w 4, w 5, w 6, (1/2-waTriple w 4)]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 4≤w 7:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 4*(1/2-waTriple w 4)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(0)+(0)*(w 4)+(0)*(w 5)+0+0)+(0+0+0+0+(0)*(w 4)+(0)*(w 5)+(0)*(w 6)+0)+(0+0+0+0+0+(0)*(w 5)+(0)*(w 6)+(0)*((1/2-waTriple w 4)))+((0)*(0)+0+0+0+0+0+(0)*(w 6)+(0)*((1/2-waTriple w 4)))+((w 4)*(0)+(w 4)*(0)+0+0+0+0+0+(w 4)*((1/2-waTriple w 4)))+((w 5)*(0)+(w 5)*(0)+(w 5)*(0)+0+0+0+0+0)+(0+(w 6)*(0)+(w 6)*(0)+(w 6)*(0)+0+0+0+0)+(0+0+((1/2-waTriple w 4))*(0)+((1/2-waTriple w 4))*(0)+((1/2-waTriple w 4))*(w 4)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual4_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual4_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 5≤1/2)(high:1/2≤four w 4)(cost:w 7*(1/2-waTriple w 5)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual4_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 5≤1/2)(high:1/2≤four w 4)(cost:w 7*(1/2-waTriple w 5)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, 0, (1/2-waTriple w 5), w 5, w 6, w 7]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 5≤w 4:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 7*(1/2-waTriple w 5)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(0)*(0)+(0)*((1/2-waTriple w 5))+(0)*(w 5)+0+0)+(0+0+0+0+(0)*((1/2-waTriple w 5))+(0)*(w 5)+(0)*(w 6)+0)+(0+0+0+0+0+(0)*(w 5)+(0)*(w 6)+(0)*(w 7))+((0)*(0)+0+0+0+0+0+(0)*(w 6)+(0)*(w 7))+(((1/2-waTriple w 5))*(0)+((1/2-waTriple w 5))*(0)+0+0+0+0+0+((1/2-waTriple w 5))*(w 7))+((w 5)*(0)+(w 5)*(0)+(w 5)*(0)+0+0+0+0+0)+(0+(w 6)*(0)+(w 6)*(0)+(w 6)*(0)+0+0+0+0)+(0+0+(w 7)*(0)+(w 7)*(0)+(w 7)*((1/2-waTriple w 5))+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual4_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual5_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 5≤1/2)(high:1/2≤four w 5)(cost:w 5*(1/2-waTriple w 5)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual5_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 5≤1/2)(high:1/2≤four w 5)(cost:w 5*(1/2-waTriple w 5)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![(1/2-waTriple w 5), 0, 0, 0, 0, w 5, w 6, w 7]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 5≤w 0:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 5*(1/2-waTriple w 5)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+((1/2-waTriple w 5))*(0)+((1/2-waTriple w 5))*(0)+((1/2-waTriple w 5))*(w 5)+0+0)+(0+0+0+0+(0)*(0)+(0)*(w 5)+(0)*(w 6)+0)+(0+0+0+0+0+(0)*(w 5)+(0)*(w 6)+(0)*(w 7))+((0)*((1/2-waTriple w 5))+0+0+0+0+0+(0)*(w 6)+(0)*(w 7))+((0)*((1/2-waTriple w 5))+(0)*(0)+0+0+0+0+0+(0)*(w 7))+((w 5)*((1/2-waTriple w 5))+(w 5)*(0)+(w 5)*(0)+0+0+0+0+0)+(0+(w 6)*(0)+(w 6)*(0)+(w 6)*(0)+0+0+0+0)+(0+0+(w 7)*(0)+(w 7)*(0)+(w 7)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual5_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual5_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 6≤1/2)(high:1/2≤four w 5)(cost:w 0*(1/2-waTriple w 6)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual5_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 6≤1/2)(high:1/2≤four w 5)(cost:w 0*(1/2-waTriple w 6)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, 0, 0, 0, 0, (1/2-waTriple w 6), w 6, w 7]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 6≤w 5:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 0*(1/2-waTriple w 6)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(w 0)*(0)+(w 0)*(0)+(w 0)*((1/2-waTriple w 6))+0+0)+(0+0+0+0+(0)*(0)+(0)*((1/2-waTriple w 6))+(0)*(w 6)+0)+(0+0+0+0+0+(0)*((1/2-waTriple w 6))+(0)*(w 6)+(0)*(w 7))+((0)*(w 0)+0+0+0+0+0+(0)*(w 6)+(0)*(w 7))+((0)*(w 0)+(0)*(0)+0+0+0+0+0+(0)*(w 7))+(((1/2-waTriple w 6))*(w 0)+((1/2-waTriple w 6))*(0)+((1/2-waTriple w 6))*(0)+0+0+0+0+0)+(0+(w 6)*(0)+(w 6)*(0)+(w 6)*(0)+0+0+0+0)+(0+0+(w 7)*(0)+(w 7)*(0)+(w 7)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual5_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual6_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 6≤1/2)(high:1/2≤four w 6)(cost:w 6*(1/2-waTriple w 6)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual6_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 6≤1/2)(high:1/2≤four w 6)(cost:w 6*(1/2-waTriple w 6)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, (1/2-waTriple w 6), 0, 0, 0, 0, w 6, w 7]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 6≤w 1:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 6*(1/2-waTriple w 6)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(w 0)*(0)+(w 0)*(0)+(w 0)*(0)+0+0)+(0+0+0+0+((1/2-waTriple w 6))*(0)+((1/2-waTriple w 6))*(0)+((1/2-waTriple w 6))*(w 6)+0)+(0+0+0+0+0+(0)*(0)+(0)*(w 6)+(0)*(w 7))+((0)*(w 0)+0+0+0+0+0+(0)*(w 6)+(0)*(w 7))+((0)*(w 0)+(0)*((1/2-waTriple w 6))+0+0+0+0+0+(0)*(w 7))+((0)*(w 0)+(0)*((1/2-waTriple w 6))+(0)*(0)+0+0+0+0+0)+(0+(w 6)*((1/2-waTriple w 6))+(w 6)*(0)+(w 6)*(0)+0+0+0+0)+(0+0+(w 7)*(0)+(w 7)*(0)+(w 7)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual6_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual6_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 7≤1/2)(high:1/2≤four w 6)(cost:w 1*(1/2-waTriple w 7)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual6_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 7≤1/2)(high:1/2≤four w 6)(cost:w 1*(1/2-waTriple w 7)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, w 1, 0, 0, 0, 0, (1/2-waTriple w 7), w 7]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 7≤w 6:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 1*(1/2-waTriple w 7)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(w 0)*(0)+(w 0)*(0)+(w 0)*(0)+0+0)+(0+0+0+0+(w 1)*(0)+(w 1)*(0)+(w 1)*((1/2-waTriple w 7))+0)+(0+0+0+0+0+(0)*(0)+(0)*((1/2-waTriple w 7))+(0)*(w 7))+((0)*(w 0)+0+0+0+0+0+(0)*((1/2-waTriple w 7))+(0)*(w 7))+((0)*(w 0)+(0)*(w 1)+0+0+0+0+0+(0)*(w 7))+((0)*(w 0)+(0)*(w 1)+(0)*(0)+0+0+0+0+0)+(0+((1/2-waTriple w 7))*(w 1)+((1/2-waTriple w 7))*(0)+((1/2-waTriple w 7))*(0)+0+0+0+0)+(0+0+(w 7)*(0)+(w 7)*(0)+(w 7)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual6_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual7_0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 7≤1/2)(high:1/2≤four w 7)(cost:w 7*(1/2-waTriple w 7)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual7_0 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 7≤1/2)(high:1/2≤four w 7)(cost:w 7*(1/2-waTriple w 7)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, w 1, (1/2-waTriple w 7), 0, 0, 0, 0, w 7]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 7≤w 2:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 7*(1/2-waTriple w 7)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(w 0)*(0)+(w 0)*(0)+(w 0)*(0)+0+0)+(0+0+0+0+(w 1)*(0)+(w 1)*(0)+(w 1)*(0)+0)+(0+0+0+0+0+((1/2-waTriple w 7))*(0)+((1/2-waTriple w 7))*(0)+((1/2-waTriple w 7))*(w 7))+((0)*(w 0)+0+0+0+0+0+(0)*(0)+(0)*(w 7))+((0)*(w 0)+(0)*(w 1)+0+0+0+0+0+(0)*(w 7))+((0)*(w 0)+(0)*(w 1)+(0)*((1/2-waTriple w 7))+0+0+0+0+0)+(0+(0)*(w 1)+(0)*((1/2-waTriple w 7))+(0)*(0)+0+0+0+0)+(0+0+(w 7)*((1/2-waTriple w 7))+(w 7)*(0)+(w 7)*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual7_0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem actual7_1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 0≤1/2)(high:1/2≤four w 7)(cost:w 2*(1/2-waTriple w 0)<239/12000), plan w :=by
  intro waTriple four adj price plan
  have actual7_1 (w:Fin 8→ℚ)(nn:∀j,0≤w j)(low:waTriple w 0≤1/2)(high:1/2≤four w 7)(cost:w 2*(1/2-waTriple w 0)<239/12000) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, w 1, w 2, 0, 0, 0, 0, (1/2-waTriple w 0)]
    have r0:=sub_nonneg.mpr low
    have r1:1/2-waTriple w 0≤w 7:=by
      dsimp[waTriple,four]at *;linarith only[high]
    refine ⟨q,?_,?_,?_⟩
    · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simp [q,waTriple,Fin.sum_univ_succ]; ring
    · have eq:price q=2*(w 2*(1/2-waTriple w 0)):=by
        have en (f:Fin 8→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by simp [Fin.sum_univ_succ]; ring
        simp only [price,en]
        change (0+0+0+(w 0)*(0)+(w 0)*(0)+(w 0)*(0)+0+0)+(0+0+0+0+(w 1)*(0)+(w 1)*(0)+(w 1)*(0)+0)+(0+0+0+0+0+(w 2)*(0)+(w 2)*(0)+(w 2)*((1/2-waTriple w 0)))+((0)*(w 0)+0+0+0+0+0+(0)*(0)+(0)*((1/2-waTriple w 0)))+((0)*(w 0)+(0)*(w 1)+0+0+0+0+0+(0)*((1/2-waTriple w 0)))+((0)*(w 0)+(0)*(w 1)+(0)*(w 2)+0+0+0+0+0)+(0+(0)*(w 1)+(0)*(w 2)+(0)*(0)+0+0+0+0)+(0+0+((1/2-waTriple w 0))*(w 2)+((1/2-waTriple w 0))*(0)+((1/2-waTriple w 0))*(0)+0+0+0)=_
        ring
      rw[eq];linarith only [cost]
  exact @actual7_1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem physical :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i)(hi:∀i,waTriple w i≤1/2), plan w :=by
  intro waTriple adj price plan
  have physical (w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i)(hi:∀i,waTriple w i≤1/2) : plan w :=by
    obtain ⟨b,hb,hc⟩:=cheap w sumw mn
    have nn(i:Fin 8):0≤w i:=by linarith only [mn i]
    fin_cases b <;> rcases hc with h|h
    · exact actual0_0 w nn (hi 0) hb h
    · exact actual0_1 w nn (hi 1) hb h
    · exact actual1_0 w nn (hi 1) hb h
    · exact actual1_1 w nn (hi 2) hb h
    · exact actual2_0 w nn (hi 2) hb h
    · exact actual2_1 w nn (hi 3) hb h
    · exact actual3_0 w nn (hi 3) hb h
    · exact actual3_1 w nn (hi 4) hb h
    · exact actual4_0 w nn (hi 4) hb h
    · exact actual4_1 w nn (hi 5) hb h
    · exact actual5_0 w nn (hi 5) hb h
    · exact actual5_1 w nn (hi 6) hb h
    · exact actual6_0 w nn (hi 6) hb h
    · exact actual6_1 w nn (hi 7) hb h
    · exact actual7_0 w nn (hi 7) hb h
    · exact actual7_1 w nn (hi 0) hb h
  exact @physical

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem zeroPlan :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w x:Fin 8→ℚ)(nn:∀j,0≤x j ∧ x j≤w j)(mass:(1:ℚ)/2≤∑i,x i)(free:price x=0), plan w :=by
  intro adj price plan
  have zeroPlan (w x:Fin 8→ℚ)(nn:∀j,0≤x j ∧ x j≤w j)(mass:(1:ℚ)/2≤∑i,x i)(free:price x=0) : plan w :=by
    let d:ℚ:=(1/2)/(∑i,x i)
    have ex:0<∑i,x i:=by linarith
    have d0:0≤d:=div_nonneg (by norm_num) ex.le
    have d1:d≤1:=(div_le_one ex).mpr mass
    refine ⟨fun i=>d*x i,fun i=>⟨mul_nonneg d0 (nn i).1,(mul_le_of_le_one_left (nn i).1 d1).trans (nn i).2⟩,?_,?_⟩
    · rw[← mul_sum];dsimp[d];field_simp
    · have eq:price (fun i=>d*x i)=d^2*price x:=by
        simp only[price,mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
        cases h:adj i j <;>simp[h] <;>ring
      rw[eq,free];norm_num
  exact @zeroPlan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large0 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 0), plan w :=by
  intro waTriple adj price plan
  have large0 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 0) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, w 1, w 2, 0, 0, 0, 0, 0]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large1 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 1), plan w :=by
  intro waTriple adj price plan
  have large1 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 1) : plan w :=by
    let q:Fin 8→ℚ:=![0, w 1, w 2, w 3, 0, 0, 0, 0]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large2 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 2), plan w :=by
  intro waTriple adj price plan
  have large2 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 2) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, w 2, w 3, w 4, 0, 0, 0]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large3 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 3), plan w :=by
  intro waTriple adj price plan
  have large3 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 3) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, w 3, w 4, w 5, 0, 0]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large3

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large4 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 4), plan w :=by
  intro waTriple adj price plan
  have large4 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 4) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, 0, w 4, w 5, w 6, 0]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large4

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large5 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 5), plan w :=by
  intro waTriple adj price plan
  have large5 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 5) : plan w :=by
    let q:Fin 8→ℚ:=![0, 0, 0, 0, 0, w 5, w 6, w 7]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large5

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large6 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 6), plan w :=by
  intro waTriple adj price plan
  have large6 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 6) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, 0, 0, 0, 0, 0, w 6, w 7]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large6

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem large7 :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 7), plan w :=by
  intro waTriple adj price plan
  have large7 (w:Fin 8→ℚ)(nn:∀i,0≤w i)(h:1/2≤waTriple w 7) : plan w :=by
    let q:Fin 8→ℚ:=![w 0, w 1, 0, 0, 0, 0, 0, w 7]
    apply zeroPlan w q
    · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
    · simpa [q,waTriple,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
    · norm_num [q,price,adj,Fin.sum_univ_succ]
  exact @large7

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustPhysical :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  let plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤q j ∧ q j≤w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000);
  ∀(w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i), plan w :=by
  intro waTriple adj price plan
  have robustPhysical (w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i) : plan w :=by
    by_cases hi:∀i,waTriple w i≤1/2
    · exact physical w sumw mn hi
    push_neg at hi
    obtain ⟨i,h⟩:=hi
    have nn(i:Fin 8):0≤w i:=by linarith only [mn i]
    fin_cases i
    · exact large0 w nn h.le
    · exact large1 w nn h.le
    · exact large2 w nn h.le
    · exact large3 w nn h.le
    · exact large4 w nn h.le
    · exact large5 w nn h.le
    · exact large6 w nn h.le
    · exact large7 w nn h.le
  exact @robustPhysical

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaledAll :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0;
  ∀(m:Fin 8→ℚ)(N:ℚ)(hN:0<N)(hm:∑i,m i=N)(mn:∀i,(439/100000)*N≤ m i), ∃z:Fin 8→ℚ,(∀i,0≤z i ∧ z i≤1) ∧ (∑i,m i*z i)=N/2 ∧
    (∑i,∑j,if adj i j then (m i*z i)*(m j*z j) else 0)≤2*(239/12000)*N^2 :=by
  intro adj price
  have scaledAll (m:Fin 8→ℚ)(N:ℚ)(hN:0<N)(hm:∑i,m i=N)(mn:∀i,(439/100000)*N≤ m i) : ∃z:Fin 8→ℚ,(∀i,0≤z i ∧ z i≤1) ∧ (∑i,m i*z i)=N/2 ∧
      (∑i,∑j,if adj i j then (m i*z i)*(m j*z j) else 0)≤2*(239/12000)*N^2 :=by
    let w(i:Fin 8):ℚ:=m i/N
    have sw:∑i,w i=1:=by simp only[w,←sum_div,hm,div_self (ne_of_gt hN)]
    have lw(i:Fin 8):439/100000≤w i:=(le_div_iff₀ hN).mpr (mn i)
    obtain ⟨q,bq,eq,leq⟩:=robustPhysical w sw lw
    let z(i:Fin 8):ℚ:=q i/w i
    have hpos(i:Fin 8):0<w i:=by linarith only[lw i]
    have cancel(i:Fin 8):m i*z i=N*q i:=by
      have ww:w i*N=m i:=by dsimp[w];field_simp
      calc _ = (w i*N)*(q i/w i):=by rw[ww]
           _ = _ :=by field_simp [ne_of_gt (hpos i)]
    refine ⟨z,fun i=>⟨div_nonneg (bq i).1 (hpos i).le,(div_le_one (hpos i)).mpr (bq i).2⟩,?_,?_⟩
    · simp only[cancel,← mul_sum,eq];ring
    · have ee:(∑i,∑j,if adj i j then (m i*z i)*(m j*z j) else 0)=N^2*price q:=by
        simp only[price,mul_sum]
        apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
        cases h:adj i j <;> simp [cancel,h] <;> ring
      rw[ee];calc
        N^2*price q≤N^2*(2*(239/12000)):=mul_le_mul_of_nonneg_left leq (sq_nonneg _)
        _= _:=by ring
  exact @scaledAll

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gather :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(v:I→ℚ), (∑x:V,v (c x))=∑i:I,fibres c i*v i :=by
  intro fibres
  have gather {V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(v:I→ℚ) : (∑x:V,v (c x))=∑i:I,fibres c i*v i :=by
    classical
    calc _ = ∑x:V,∑i:I,if c x=i then v i else 0:=by simp
         _ = _ :=by
           rw[sum_comm];apply sum_congr rfl;intro i _
           simp[fibres,← sum_filter]
  exact @gather

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gather₂ :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(F:I→I→ℚ), (∑x:V,∑y:V,F (c x) (c y))=∑i:I,∑j:I,fibres c i*fibres c j*F i j :=by
  intro fibres
  have gather : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(v:I→ℚ), (∑x:V,v (c x))=∑i:I,fibres c i*v i := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.gather
  have gather₂ {V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(F:I→I→ℚ) : (∑x:V,∑y:V,F (c x) (c y))=∑i:I,∑j:I,fibres c i*fibres c j*F i j :=by
    classical
    calc _ = ∑x:V,∑j:I,fibres c j*F (c x) j:=by
             apply sum_congr rfl;intro x _;exact gather c (F (c x))
         _ = ∑i:I,fibres c i*(∑j:I,fibres c j*F i j):=gather c (fun i=>∑j:I,fibres c j*F i j)
         _ = _ :=by simp [mul_sum,mul_assoc]
  exact @gather₂

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fibresTotal :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I), (∑i:I,fibres c i)=(Fintype.card V:ℚ) :=by
  intro fibres
  have gather : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(v:I→ℚ), (∑x:V,v (c x))=∑i:I,fibres c i*v i := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.gather
  have fibresTotal {V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I) : (∑i:I,fibres c i)=(Fintype.card V:ℚ) :=by
    simpa using (gather c (fun _=>1)).symm
  exact @fibresTotal

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem accounting :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false;
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let val {I:Type} (z:I→ℚ)(x:Option I):ℚ:=match x with | some i=>z i | none=>1/2;
  ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](G:SimpleGraph V)[DecidableRel G.Adj](c:V→Option I)(A:I→I→Bool)(z:I→ℚ)(box:∀i,0≤z i ∧ z i≤1), (∑u:V,∑v:V,if G.Adj u v then val z (c u)*val z (c v) else 0)≤
    (∑i:I,∑j:I,if A i j then (fibres c (some i)*z i)*(fibres c (some j)*z j) else 0)+
      (∑u:V,∑v:V,if G.Adj u v ∧ inside (c u) ∧ inside (c v) ∧ !valid A (c u) (c v) then (1:ℚ) else 0)+
      (∑u:V,∑v:V,if G.Adj u v ∧ (!inside (c u) || !inside (c v)) then (1/2:ℚ) else 0) :=by
  intro fibres valid inside val
  have gather₂ : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(F:I→I→ℚ), (∑x:V,∑y:V,F (c x) (c y))=∑i:I,∑j:I,fibres c i*fibres c j*F i j := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.gather₂
  have accounting {V I:Type}[Fintype V][Fintype I][DecidableEq I](G:SimpleGraph V)[DecidableRel G.Adj](c:V→Option I)(A:I→I→Bool)(z:I→ℚ)(box:∀i,0≤z i ∧ z i≤1) : (∑u:V,∑v:V,if G.Adj u v then val z (c u)*val z (c v) else 0)≤
      (∑i:I,∑j:I,if A i j then (fibres c (some i)*z i)*(fibres c (some j)*z j) else 0)+
        (∑u:V,∑v:V,if G.Adj u v ∧ inside (c u) ∧ inside (c v) ∧ !valid A (c u) (c v) then (1:ℚ) else 0)+
        (∑u:V,∑v:V,if G.Adj u v ∧ (!inside (c u) || !inside (c v)) then (1/2:ℚ) else 0) :=by
    classical
    let F (i j:Option I):ℚ:=if valid A i j then val z i*val z j else 0
    let X(u v:V):ℚ:=if G.Adj u v ∧ inside (c u) ∧ inside (c v) ∧ !valid A (c u) (c v) then 1 else 0
    let O(u v:V):ℚ:=if G.Adj u v ∧ (!inside (c u) || !inside (c v)) then 1/2 else 0
    have point (u v:V) :
        (if G.Adj u v then val z (c u)*val z (c v) else 0)≤F (c u) (c v)+X u v+O u v:=by
      rcases hu:c u with _|i <;> rcases hv:c v with _|j
      · by_cases e:G.Adj u v <;> norm_num[F,X,O,hu,hv,valid,inside,val,e]
      · have h:=box j
        by_cases e:G.Adj u v <;> simp [F,X,O,hu,hv,valid,inside,val,e] <;> linarith
      · have h:=box i
        by_cases e:G.Adj u v <;> simp [F,X,O,hu,hv,valid,inside,val,e] <;> linarith
      · have hi:=box i;have hj:=box j
        have prod0:=mul_nonneg hi.1 hj.1
        have prod1:=mul_le_mul hi.2 hj.2 hj.1 (by norm_num: (0:ℚ)≤1)
        cases w:A i j <;> by_cases e:G.Adj u v <;>
          simp [F,X,O,hu,hv,valid,inside,val,e,w] <;> linarith
    have split:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>point u v))
    simp only [sum_add_distrib]at split
    have base:(∑u:V,∑v:V,F (c u) (c v))=
        ∑i:I,∑j:I,if A i j then (fibres c (some i)*z i)*(fibres c (some j)*z j) else 0:=by
      rw[gather₂ c F];simp [Fintype.sum_option,F,valid,val]
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
      cases h:A i j <;> simp[h] <;>ring
    rw[base]at split;exact split
  exact @accounting

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentPair :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  ∀i:Fin 8,∀x y:Fin 8,
    (x=i+3 ∨ x=i+5) → (y=i+3 ∨ y=i+5) → adj x y=false :=by
  intro adj
  have independentPair  : ∀i:Fin 8,∀x y:Fin 8,
      (x=i+3 ∨ x=i+5) → (y=i+3 ∨ y=i+5) → adj x y=false :=by
    simp only [adj];decide +kernel
  exact @independentPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem errorTable :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false;
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let cyc (a b:Fin 5):Bool:=(a+1==b || b+1==a);
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3);
  let recolor (i:Fin 8)(s:Bool)(x:Fin 8):Fin 5:=
   if s then (![2,0,3,3,1,4,4,2]:Fin 8→Fin 5) (x-i)
   else (![0,0,3,3,1,4,4,2]:Fin 8→Fin 5) (x-i);
  let paint(i:Fin 8)(s:Bool)(v:Fin 5)(x:Option (Fin 8)):Fin 5:=match x with | none=>v | some a=>recolor i s a;
  let two (i j:Fin 8)(x y:Option (Fin 8)):Bool:=
   x==some i && y==some j || x==some j && y==some i;
  ∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
 (∑v:Fin 5,if cyc (paint i s v x) (paint i s v y) then 0 else (1:ℕ)) ≤
  5*(if inside x && inside y && !valid adj x y then 1 else 0)+
  5*(if two i (partner i s) x y then 1 else 0)+
  3*((if !inside x then 1 else 0)+(if !inside y then 1 else 0)) :=by
  intro adj valid inside cyc partner recolor paint two
  have errorTable  : ∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
   (∑v:Fin 5,if cyc (paint i s v x) (paint i s v y) then 0 else (1:ℕ)) ≤
    5*(if inside x && inside y && !valid adj x y then 1 else 0)+
    5*(if two i (partner i s) x y then 1 else 0)+
    3*((if !inside x then 1 else 0)+(if !inside y then 1 else 0)) :=by
    simp only [adj,valid,inside,cyc,partner,recolor,paint,two];decide +kernel
  exact @errorTable

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sumDelta :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let delta {V I:Type} [DecidableEq I](f:V→I)(i:I)(v:V):ℚ:=if f v=i then 1 else 0;
  ∀{V I:Type}[Fintype V][DecidableEq I](f:V→I)(i:I), (∑v:V,delta f i v)=fibres f i :=by
  intro fibres delta
  have sumDelta {V I:Type}[Fintype V][DecidableEq I](f:V→I)(i:I) : (∑v:V,delta f i v)=fibres f i :=by
    simp[delta,fibres]
  exact @sumDelta

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sumBox {V:Type}[Fintype V](a b:V→ℚ):(∑u:V,∑v:V,a u*b v)=(∑u:V,a u)*(∑v:V,b v):=by
  rw[sum_mul];apply sum_congr rfl;intro u _;exact (mul_sum ..).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoTable :
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3);
  let two (i j:Fin 8)(x y:Option (Fin 8)):Bool:=
   x==some i && y==some j || x==some j && y==some i;
  ∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
 (if two i (partner i s) x y then 1 else 0)=
 ((if x=some i then 1 else 0)*(if y=some (partner i s) then 1 else 0)+
  (if y=some i then 1 else 0)*(if x=some (partner i s) then 1 else 0):ℕ) :=by
  intro partner two
  have twoTable  : ∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
   (if two i (partner i s) x y then 1 else 0)=
   ((if x=some i then 1 else 0)*(if y=some (partner i s) then 1 else 0)+
    (if y=some i then 1 else 0)*(if x=some (partner i s) then 1 else 0):ℕ) :=by
    simp only [partner,two];decide +kernel
  exact @twoTable

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairCount :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3);
  let two (i j:Fin 8)(x y:Option (Fin 8)):Bool:=
   x==some i && y==some j || x==some j && y==some i;
  let delta {V I:Type} [DecidableEq I](f:V→I)(i:I)(v:V):ℚ:=if f v=i then 1 else 0;
  ∀{V:Type}[Fintype V](f:V→Option (Fin 8))(i:Fin 8)(s:Bool), (∑u:V,∑v:V,if two i (partner i s) (f u) (f v) then (1:ℚ) else 0)=
    2*fibres f (some i)*fibres f (some (partner i s)) :=by
  intro fibres partner two delta
  have sumDelta : ∀{V I:Type}[Fintype V][DecidableEq I](f:V→I)(i:I), (∑v:V,delta f i v)=fibres f i := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.sumDelta
  have sumBox : ∀{V:Type}[Fintype V](a b:V→ℚ), (∑u:V,∑v:V,a u*b v)=(∑u:V,a u)*(∑v:V,b v) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.sumBox
  have twoTable : ∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
 (if two i (partner i s) x y then 1 else 0)=
 ((if x=some i then 1 else 0)*(if y=some (partner i s) then 1 else 0)+
  (if y=some i then 1 else 0)*(if x=some (partner i s) then 1 else 0):ℕ) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.twoTable
  have pairCount {V:Type}[Fintype V](f:V→Option (Fin 8))(i:Fin 8)(s:Bool) : (∑u:V,∑v:V,if two i (partner i s) (f u) (f v) then (1:ℚ) else 0)=
      2*fibres f (some i)*fibres f (some (partner i s)) :=by
    let a:=delta f (some i);let b:=delta f (some (partner i s))
    have pt(u v:V):(if two i (partner i s) (f u) (f v) then (1:ℚ) else 0)=a u*b v+b u*a v:=by
      have h:=twoTable i s (f u) (f v)
      simp only [a,b,delta,mul_comm (ite (f u=some (partner i s)) (1:ℚ) 0)]
      exact_mod_cast h
    simp only [pt,sum_add_distrib,sumBox,a,b,sumDelta];ring
  exact @pairCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chooseColor :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false;
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let cyc (a b:Fin 5):Bool:=(a+1==b || b+1==a);
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3);
  let recolor (i:Fin 8)(s:Bool)(x:Fin 8):Fin 5:=
   if s then (![2,0,3,3,1,4,4,2]:Fin 8→Fin 5) (x-i)
   else (![0,0,3,3,1,4,4,2]:Fin 8→Fin 5) (x-i);
  let paint(i:Fin 8)(s:Bool)(v:Fin 5)(x:Option (Fin 8)):Fin 5:=match x with | none=>v | some a=>recolor i s a;
  let two (i j:Fin 8)(x y:Option (Fin 8)):Bool:=
   x==some i && y==some j || x==some j && y==some i;
  let waErr {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0;
  let badFive {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Fin 5):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ !cyc (f u) (f v) then 1 else 0;
  let incident {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0;
  ∀{V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(i:Fin 8)(s:Bool), ∃C:V→Fin 5,badFive G C≤waErr G f+2*fibres f (some i)*fibres f (some (partner i s))+(6/5)*incident G f :=by
  intro adj fibres valid inside cyc partner recolor paint two waErr badFive incident
  have errorTable : ∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
 (∑v:Fin 5,if cyc (paint i s v x) (paint i s v y) then 0 else (1:ℕ)) ≤
  5*(if inside x && inside y && !valid adj x y then 1 else 0)+
  5*(if two i (partner i s) x y then 1 else 0)+
  3*((if !inside x then 1 else 0)+(if !inside y then 1 else 0)) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.errorTable
  have pairCount : ∀{V:Type}[Fintype V](f:V→Option (Fin 8))(i:Fin 8)(s:Bool), (∑u:V,∑v:V,if two i (partner i s) (f u) (f v) then (1:ℚ) else 0)=
    2*fibres f (some i)*fibres f (some (partner i s)) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.pairCount
  have chooseColor {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(i:Fin 8)(s:Bool) : ∃C:V→Fin 5,badFive G C≤waErr G f+2*fibres f (some i)*fibres f (some (partner i s))+(6/5)*incident G f :=by
    classical
    let tr (t:Fin 5)(u v:V):ℚ:=if G.Adj u v ∧ !cyc (paint i s t (f u)) (paint i s t (f v)) then 1 else 0
    let defect(u v:V):ℚ:=if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0
    let cell(u v:V):ℚ:=if two i (partner i s) (f u) (f v) then 1 else 0
    let outside(u v:V):ℚ:=if f u=none ∧ G.Adj u v then 1 else 0
    have point(u v:V):(∑t:Fin 5,tr t u v)≤5*defect u v+5*cell u v+3*(outside u v+outside v u):=by
      by_cases h:G.Adj u v
      · have hq:(∑t:Fin 5,if cyc (paint i s t (f u)) (paint i s t (f v)) then (0:ℚ) else 1)≤
           5*(if inside (f u) && inside (f v) && !valid adj (f u) (f v) then 1 else 0)+
           5*(if two i (partner i s) (f u) (f v) then 1 else 0)+
           3*((if !inside (f u) then 1 else 0)+(if !inside (f v) then 1 else 0)):=by
          exact_mod_cast errorTable i s (f u) (f v)
        have noneQ(x:V):(!inside (f x))=true ↔ f x=none:=by cases f x <;>simp[inside]
        have link(t:Fin 5):tr t u v=(if cyc (paint i s t (f u)) (paint i s t (f v)) then (0:ℚ) else 1):=by
          unfold tr;cases e:cyc (paint i s t (f u)) (paint i s t (f v)) <;>simp[h,e]
        simp only [link]
        convert hq using 1
        simp only [defect,cell,outside,h,h.symm,true_and,and_true,Bool.and_eq_true,Bool.not_eq_true',and_assoc]
        cases a:f u <;>cases b:f v <;>simp[inside]
      · have noth:=fun e:G.Adj v u=>h e.symm
        simp[tr,defect,outside,h,noth,cell];split_ifs <;>norm_num
    have bound:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>point u v))
    simp only[sum_add_distrib,←mul_sum]at bound
    change _≤5*waErr G f+5*(∑u:V,∑v:V,cell u v)+3*(incident G f+(∑u:V,∑v:V,outside v u)) at bound
    have cval:(∑u:V,∑v:V,cell u v)=2*fibres f (some i)*fibres f (some (partner i s)):=pairCount f i s
    have swap:(∑u:V,∑v:V,outside v u)=incident G f:=Finset.sum_comm
    rw[cval,swap]at bound
    have xyz:(∑t:Fin 5,∑u:V,∑v:V,tr t u v)=∑u:V,∑v:V,∑t:Fin 5,tr t u v:=by
      rw[sum_comm];apply sum_congr rfl;intro u _;exact sum_comm
    rw[←xyz]at bound
    by_contra fail
    push Not at fail
    let L:=waErr G f+2*fibres f (some i)*fibres f (some (partner i s))+(6/5)*incident G f
    have all(t:Fin 5): L<∑u:V,∑v:V,tr t u v:=fail (fun u=>paint i s t (f u))
    have lt0 := (sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun t _=>all t))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,L]at lt0
    linarith only [bound,lt0]
  exact @chooseColor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedBound :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let waSparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2;
  let waMark {V:Type} [DecidableEq V](S:Finset V)(v:V):ℚ:=if v∈S then 1 else 0;
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(S:Finset V)(K:ℚ)(cost:((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤K)(cheap:50*K≤(Fintype.card V:ℚ)^2), 15*(Fintype.card V:ℚ)*S.card≤6*(Fintype.card V:ℚ)^2+100*K :=by
  intro waTriple four waSparse waMark
  have cheap : ∀(w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i), ∃i:Fin 8,1/2≤four w i ∧ (w i*(1/2-waTriple w i)<239/12000 ∨ w (i+3)*(1/2-waTriple w (i+1))<239/12000) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.cheap
  have seedBound {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(S:Finset V)(K:ℚ)(cost:((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤K)(cheap:50*K≤(Fintype.card V:ℚ)^2) : 15*(Fintype.card V:ℚ)*S.card≤6*(Fintype.card V:ℚ)^2+100*K :=by
    classical
    let n:ℚ:=Fintype.card V;let b:ℚ:=S.card
    change 15*n*b≤6*n^2+100*K
    have n0:0≤n:=by dsimp[n];positivity
    have k0:0≤K:=le_trans (by positivity) cost
    by_cases lo:2*Fintype.card V≤5*S.card
    · have lb:2*n≤5*b:=by dsimp[n,b];exact_mod_cast lo
      by_cases sm:S.card≤Fintype.card V/2
      · have h: ¬ (((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50) :=
          fun z=>no (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri S lo sm z)
        have hh := lt_of_not_ge h
        change n^2/50<((G.induce (S:Set V)).edgeSet.ncard:ℚ)+b*(n/2-b)/2 at hh
        nlinarith only[hh,cost,sq_nonneg (5*b-2*n)]
      · have n2:(Fintype.card V:ℚ)/2≤S.card:=by
          have e:(Fintype.card V:ℚ)≤2*(S.card:ℚ):=by exact_mod_cast (show Fintype.card V≤2*S.card by omega)
          linarith
        have mass:(∑v:V,waMark S v)=(S.card:ℚ):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_mark S
        have e:(∑u:V,∑v:V,if G.Adj u v then waMark S u*waMark S v else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=
          OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G S
        obtain ⟨T,sz,pay⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (waMark S) ((Fintype.card V:ℚ)^2/50)
          (by positivity) (fun v=>by by_cases hv:v∈S <;>simp[waMark,hv]) (by rw[mass];exact n2) (by linarith only[e,cost,cheap])
        exfalso;apply no;refine ⟨T,sz,?_⟩
        exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only[pay])
    · have lo':5*b≤2*n:=by dsimp[n,b];exact_mod_cast (le_of_not_ge lo)
      nlinarith only [k0,mul_nonneg n0 (sub_nonneg.mpr lo')]
  exact @seedBound

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem degBound :
  let waSparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2;
  let waMark {V:Type} [DecidableEq V](S:Finset V)(v:V):ℚ:=if v∈S then 1 else 0;
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(u:V), 5*(G.neighborFinset u).card≤2*Fintype.card V :=by
  intro waSparse waMark
  have seedBound : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(S:Finset V)(K:ℚ)(cost:((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤K)(cheap:50*K≤(Fintype.card V:ℚ)^2), 15*(Fintype.card V:ℚ)*S.card≤6*(Fintype.card V:ℚ)^2+100*K := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.seedBound
  have degBound {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(u:V) : 5*(G.neighborFinset u).card≤2*Fintype.card V :=by
    classical
    let S:=G.neighborFinset u
    have ind:∀x∈S,∀y∈S,¬G.Adj x y:=by
      intro x hx y hy xy
      exact tri {u,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset u x).mp hx,(G.mem_neighborFinset u y).mp hy,xy⟩)
    have e:(∑x:V,∑y:V,if G.Adj x y then waMark S x*waMark S y else 0)=0:=
      OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges G S S ind
    have eq:(∑x:V,∑y:V,if G.Adj x y then waMark S x*waMark S y else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=
      OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G S
    have sb:=seedBound G tri no S 0 (by linarith only[e,eq]) (by simpa using sq_nonneg (Fintype.card V:ℚ))
    have npos:0<(Fintype.card V:ℚ):=by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨u⟩)
    have bound:5*(S.card:ℚ)≤2*(Fintype.card V:ℚ):=by
      by_contra hn
      have :=mul_pos npos (sub_pos.mpr (lt_of_not_ge hn))
      nlinarith only[this,sb]
    exact_mod_cast bound
  exact @degBound

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem protectedGraph :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false;
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let val {I:Type} (z:I→ℚ)(x:Option I):ℚ:=match x with | some i=>z i | none=>1/2;
  let waErr {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0;
  let waSparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
      ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2;
  let touch {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ (!inside (f u) || !inside (f v)) then 1 else 0;
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(N:ℚ)(hN:0<N)(hm:∑i:Fin 8,fibres f (some i)=N)(mn:∀i,(439/100000)*N≤fibres f (some i))(room:2*(239/12000)*N^2+waErr G f+touch G f/2≤(Fintype.card V:ℚ)^2/25), waSparse G :=by
  intro adj fibres valid inside val waErr waSparse touch
  have scaledAll : ∀(m:Fin 8→ℚ)(N:ℚ)(hN:0<N)(hm:∑i,m i=N)(mn:∀i,(439/100000)*N≤ m i), ∃z:Fin 8→ℚ,(∀i,0≤z i ∧ z i≤1) ∧ (∑i,m i*z i)=N/2 ∧
    (∑i,∑j,if adj i j then (m i*z i)*(m j*z j) else 0)≤2*(239/12000)*N^2 := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.scaledAll
  have gather : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I)(v:I→ℚ), (∑x:V,v (c x))=∑i:I,fibres c i*v i := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.gather
  have fibresTotal : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I), (∑i:I,fibres c i)=(Fintype.card V:ℚ) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.fibresTotal
  have accounting : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](G:SimpleGraph V)[DecidableRel G.Adj](c:V→Option I)(A:I→I→Bool)(z:I→ℚ)(box:∀i,0≤z i ∧ z i≤1), (∑u:V,∑v:V,if G.Adj u v then val z (c u)*val z (c v) else 0)≤
    (∑i:I,∑j:I,if A i j then (fibres c (some i)*z i)*(fibres c (some j)*z j) else 0)+
      (∑u:V,∑v:V,if G.Adj u v ∧ inside (c u) ∧ inside (c v) ∧ !valid A (c u) (c v) then (1:ℚ) else 0)+
      (∑u:V,∑v:V,if G.Adj u v ∧ (!inside (c u) || !inside (c v)) then (1/2:ℚ) else 0) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.accounting
  have protectedGraph {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(N:ℚ)(hN:0<N)(hm:∑i:Fin 8,fibres f (some i)=N)(mn:∀i,(439/100000)*N≤fibres f (some i))(room:2*(239/12000)*N^2+waErr G f+touch G f/2≤(Fintype.card V:ℚ)^2/25) : waSparse G :=by
    classical
    obtain ⟨z,box,mass,model⟩:=scaledAll (fun i=>fibres f (some i)) N hN hm mn
    let p(v:V):ℚ:=val z (f v)
    have pb(v:V):0≤p v ∧ p v≤1:=by
      rcases h:f v with _|i
      · norm_num [p,val,h]
      · simpa only[p,h,val]using box i
    have count:=fibresTotal f
    simp only [Fintype.sum_option,hm] at count
    have pm:(∑v:V,p v)=(Fintype.card V:ℚ)/2:=by
      change (∑v:V,val z (f v))=_
      rw[gather f (val z),Fintype.sum_option]
      simp only [val,mass];linarith only [count]
    have acct:=accounting G f adj z box
    have te:(∑u:V,∑v:V,if G.Adj u v ∧ (!inside (f u) || !inside (f v)) then (1/2:ℚ) else 0)=touch G f/2:=by
      simp only [touch];rw[Finset.sum_div];apply sum_congr rfl;intro u _;rw[Finset.sum_div]
      apply sum_congr rfl;intro v _;split_ifs <;>norm_num
    rw[te]at acct
    have real:(∑u:V,∑v:V,if G.Adj u v then p u*p v else 0)≤2*((Fintype.card V:ℚ)^2/50):=by
      change (∑u:V,∑v:V,if G.Adj u v then p u*p v else 0)≤
        (∑i,∑j,if adj i j then (fibres f (some i)*z i)*(fibres f (some j)*z j) else 0)+waErr G f+touch G f/2 at acct
      linarith only [acct,model,room]
    obtain ⟨T,sz,le⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G p ((Fintype.card V:ℚ)^2/50)
         (by positivity) pb pm.ge real
    refine ⟨T,sz,?_⟩
    exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only [le])
  exact @protectedGraph

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partnerNe:∀i:Fin 8,i+3≠i+5:=by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem thinPartner :
  let waTriple (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2);
  let four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=waTriple w i+w (i+3);
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false;
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3);
  let waErr {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0;
  let delta {V I:Type} [DecidableEq I](f:V→I)(i:I)(v:V):ℚ:=if f v=i then 1 else 0;
  let waSparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
      ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2;
  let waMark {V:Type} [DecidableEq V](S:Finset V)(v:V):ℚ:=if v∈S then 1 else 0;
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(f:V→Option (Fin 8))(i:Fin 8)(cheap:25*waErr G f≤(Fintype.card V:ℚ)^2), ∃s:Bool,30*(Fintype.card V:ℚ)*fibres f (some (partner i s))≤6*(Fintype.card V:ℚ)^2+50*waErr G f :=by
  intro waTriple four adj fibres valid inside partner waErr delta waSparse waMark
  have cheap : ∀(w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤w i), ∃i:Fin 8,1/2≤four w i ∧ (w i*(1/2-waTriple w i)<239/12000 ∨ w (i+3)*(1/2-waTriple w (i+1))<239/12000) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.cheap
  have independentPair : ∀i:Fin 8,∀x y:Fin 8,
    (x=i+3 ∨ x=i+5) → (y=i+3 ∨ y=i+5) → adj x y=false := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.independentPair
  have sumDelta : ∀{V I:Type}[Fintype V][DecidableEq I](f:V→I)(i:I), (∑v:V,delta f i v)=fibres f i := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.sumDelta
  have seedBound : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(S:Finset V)(K:ℚ)(cost:((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤K)(cheap:50*K≤(Fintype.card V:ℚ)^2), 15*(Fintype.card V:ℚ)*S.card≤6*(Fintype.card V:ℚ)^2+100*K := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.seedBound
  have partnerNe : ∀i:Fin 8,i+3≠i+5 := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.partnerNe
  have thinPartner {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(f:V→Option (Fin 8))(i:Fin 8)(cheap:25*waErr G f≤(Fintype.card V:ℚ)^2) : ∃s:Bool,30*(Fintype.card V:ℚ)*fibres f (some (partner i s))≤6*(Fintype.card V:ℚ)^2+50*waErr G f :=by
    classical
    let S:Finset V:=univ.filter (fun v=>f v=some (i+3) ∨ f v=some (i+5))
    have distinct:some (i+3)≠some (i+5):=fun h=>partnerNe i (Option.some.inj h)
    have fmass(u:V):waMark S u=delta f (some (i+3)) u+delta f (some (i+5)) u:=by
      by_cases h3:f u=some (i+3)
      · have h5:f u≠some (i+5):=fun h=>distinct (h3.symm.trans h)
        simp[S,waMark,delta,h3,h5,distinct]
      · by_cases h5:f u=some (i+5) <;>simp[S,waMark,delta,h3,h5]
    have mass:(S.card:ℚ)=fibres f (some (i+3))+fibres f (some (i+5)):=by
      rw[←OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_mark S];change (∑v:V,waMark S v)=_;simp only[fmass,sum_add_distrib,sumDelta]
    have point(u v:V):(if G.Adj u v then waMark S u*waMark S v else 0)≤
        (if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then (1:ℚ) else 0):=by
      by_cases h:G.Adj u v
      · by_cases hu:u∈S
        · by_cases hv:v∈S
          · obtain hu'|hu': f u=some (i+3) ∨ f u=some (i+5):= (mem_filter.mp hu).2
            all_goals obtain hv'|hv': f v=some (i+3) ∨ f v=some (i+5):= (mem_filter.mp hv).2
            all_goals simp only[waMark,hu,hv,if_true,h,hu',hv',inside,valid,true_and]
            all_goals rw[independentPair i _ _ (by tauto) (by tauto)];norm_num
          · simp[waMark,h,hu,hv];split_ifs <;>norm_num
        · simp[waMark,h,hu];split_ifs <;>norm_num
      · simp[h]
    have cnt:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>point u v))
    change (∑u:V,∑v:V,if G.Adj u v then waMark S u*waMark S v else 0)≤waErr G f at cnt
    have cp:(∑u:V,∑v:V,if G.Adj u v then waMark S u*waMark S v else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G S
    rw[cp]at cnt
    have bound:=seedBound G tri no S (waErr G f/2) (by linarith only[cnt]) (by linarith only[cheap])
    rw[mass]at bound
    by_cases le:fibres f (some (i+3))≤fibres f (some (i+5))
    · refine ⟨false,?_⟩;change 30*(Fintype.card V:ℚ)*fibres f (some (i+3))≤_
      nlinarith only[bound,mul_nonneg (show 0≤(Fintype.card V:ℚ) by positivity) (sub_nonneg.mpr le)]
    · refine ⟨true,?_⟩;change 30*(Fintype.card V:ℚ)*fibres f (some (i+5))≤_
      nlinarith only[bound,mul_nonneg (show 0≤(Fintype.card V:ℚ) by positivity) (sub_nonneg.mpr (le_of_not_ge le))]
  exact @thinPartner

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem degreeCountRat {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj](u:V):
  (∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.neighborFinset u).card:=by
  simp [SimpleGraph.neighborFinset_eq_filter]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem outsideIncidence :
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let touch {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ (!inside (f u) || !inside (f v)) then 1 else 0;
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(degree:∀u:V, 5*(G.neighborFinset u).card≤2*Fintype.card V), let T:ℚ:=∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0
 T≤(2/5)*(Fintype.card V:ℚ)*fibres f none ∧ touch G f≤2*T :=by
  intro fibres inside touch
  have degreeCountRat : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u:V), (∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.neighborFinset u).card := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.degreeCountRat
  have outsideIncidence {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(degree:∀u:V, 5*(G.neighborFinset u).card≤2*Fintype.card V) : let T:ℚ:=∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0
   T≤(2/5)*(Fintype.card V:ℚ)*fibres f none ∧ touch G f≤2*T :=by
    classical
    let o(u v:V):ℚ:=if f u=none ∧ G.Adj u v then 1 else 0
    change (∑u:V,∑v:V,o u v) ≤ _ ∧ touch G f≤2*(∑u:V,∑v:V,o u v)
    constructor
    · have row(u:V): (∑v:V,o u v)≤(if f u=none then (2/5)*(Fintype.card V:ℚ) else 0):=by
        by_cases h:f u=none
        · simp only[o,h,true_and,if_true,degreeCountRat]
          have b:5*((G.neighborFinset u).card:ℚ)≤2*(Fintype.card V:ℚ):=by exact_mod_cast degree u
          linarith only [b]
        · simp[o,h]
      have gain:=sum_le_sum (s:=univ) (fun u _=>row u)
      simpa [fibres,←sum_filter,mul_comm] using gain
    · have row(u v:V):(if G.Adj u v ∧ (!inside (f u)|| !inside (f v)) then (1:ℚ) else 0)≤o u v+o v u:=by
        by_cases h:G.Adj u v
        · cases q:f u <;>cases t:f v <;>simp[o,h,h.symm,q,t,inside] <;>norm_num
        · have rev:¬G.Adj v u:=fun e=>h e.symm
          simp[o,h,rev]
      have both:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>row u v))
      simp only [sum_add_distrib]at both
      have swap:(∑u:V,∑v:V,o v u)=∑u:V,∑v:V,o u v:=sum_comm
      rw[swap]at both
      change touch G f≤_ at both
      linarith only [both]
  exact @outsideIncidence

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem badEdges :
  let cyc (a b:Fin 5):Bool:=(a+1==b || b+1==a);
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→Fin 5)(small:500*(∑u:V,∑v:V,if G.Adj u v ∧ !cyc (C u) (C v) then (1:ℚ) else 0)≤(Fintype.card V:ℚ)^2), ∃F:Finset (Sym2 V), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2 :=by
  intro cyc
  have degreeCountRat : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u:V), (∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.neighborFinset u).card := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.degreeCountRat
  have badEdges {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→Fin 5)(small:500*(∑u:V,∑v:V,if G.Adj u v ∧ !cyc (C u) (C v) then (1:ℚ) else 0)≤(Fintype.card V:ℚ)^2) : ∃F:Finset (Sym2 V), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2 :=by
    classical
    let B:SimpleGraph V:=⟨fun u v=>G.Adj u v ∧ !cyc (C u) (C v),
         ⟨fun u v h=>⟨h.1.symm, by simpa [cyc,Bool.or_comm] using h.2⟩⟩,
         ⟨fun _ h=>h.1.ne rfl⟩⟩
    letI:DecidableRel B.Adj:=fun u v=>inferInstanceAs (Decidable (G.Adj u v ∧ !cyc (C u) (C v)))
    have count:(∑u:V,∑v:V,if B.Adj u v then (1:ℚ) else 0)=2*(B.edgeFinset.card:ℚ):=by
      simp only [degreeCountRat,SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast B.sum_degrees_eq_twice_card_edges
    change 500*(∑u:V,∑v:V,if B.Adj u v then (1:ℚ) else 0)≤_ at small
    rw[count]at small
    refine ⟨B.edgeFinset,?_,?_⟩
    · intro u v e
      by_cases h:C u+1=C v ∨ C v+1=C u
      · exact Or.inr h
      · left;apply SimpleGraph.mem_edgeFinset.mpr
        exact ⟨e,by simpa[cyc] using h⟩
    · exact_mod_cast (show 1000*(B.edgeFinset.card:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only[small])
  exact @badEdges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem thickRoom(n r E:ℚ)(n0:0<n)(r0:0≤r)(e0:0≤E)
    (budget:2000*n*r+6000*E≤n^2) :
    2*(239/12000)*(n-r)^2+E+(2/5)*n*r≤n^2/25:=by
  have sm:r≤n/2000:=by
    by_contra hn
    have :=mul_pos n0 (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only[this,budget,e0]
  have z:=mul_nonneg r0 (sub_nonneg.mpr sm)
  nlinarith only[z,budget,mul_nonneg n0.le r0]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem thinRoom(n r E u v:ℚ)(n0:0<n)(r0:0≤r)(e0:0≤E)(v0:0≤v)
    (budget:2000*n*r+6000*E≤n^2)(tiny:u≤(439/100000)*(n-r))
    (other:30*n*v≤6*n^2+50*E) :
    E+2*u*v+(12/25)*n*r≤n^2/500:=by
  have ub:u≤(439/100000)*n:=by linarith only[tiny,r0]
  have prod:=mul_nonneg (sub_nonneg.mpr ub) v0
  nlinarith only [budget,e0,other,prod]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixedEdit :
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ);
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false;
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false;
  let cyc (a b:Fin 5):Bool:=(a+1==b || b+1==a);
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3);
  let waErr {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0;
  let badFive {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Fin 5):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ !cyc (f u) (f v) then 1 else 0;
  let incident {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0;
  let waSparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
      ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2;
  let touch {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ (!inside (f u) || !inside (f v)) then 1 else 0;
  ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(noFive:¬∃(C:V→Fin 5)(F:Finset (Sym2 V)), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2)(f:V→Option (Fin 8))(room:2000*(Fintype.card V:ℚ)*fibres f none+6000*waErr G f≤(Fintype.card V:ℚ)^2), waSparse G :=by
  intro adj fibres valid inside cyc partner waErr badFive incident waSparse touch
  have fibresTotal : ∀{V I:Type}[Fintype V][Fintype I][DecidableEq I](c:V→I), (∑i:I,fibres c i)=(Fintype.card V:ℚ) := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.fibresTotal
  have chooseColor : ∀{V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(i:Fin 8)(s:Bool), ∃C:V→Fin 5,badFive G C≤waErr G f+2*fibres f (some i)*fibres f (some (partner i s))+(6/5)*incident G f := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.chooseColor
  have degBound : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(u:V), 5*(G.neighborFinset u).card≤2*Fintype.card V := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.degBound
  have protectedGraph : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(N:ℚ)(hN:0<N)(hm:∑i:Fin 8,fibres f (some i)=N)(mn:∀i,(439/100000)*N≤fibres f (some i))(room:2*(239/12000)*N^2+waErr G f+touch G f/2≤(Fintype.card V:ℚ)^2/25), waSparse G := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.protectedGraph
  have thinPartner : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(no:¬waSparse G)(f:V→Option (Fin 8))(i:Fin 8)(cheap:25*waErr G f≤(Fintype.card V:ℚ)^2), ∃s:Bool,30*(Fintype.card V:ℚ)*fibres f (some (partner i s))≤6*(Fintype.card V:ℚ)^2+50*waErr G f := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.thinPartner
  have outsideIncidence : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Option (Fin 8))(degree:∀u:V, 5*(G.neighborFinset u).card≤2*Fintype.card V), let T:ℚ:=∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0
 T≤(2/5)*(Fintype.card V:ℚ)*fibres f none ∧ touch G f≤2*T := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.outsideIncidence
  have badEdges : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→Fin 5)(small:500*(∑u:V,∑v:V,if G.Adj u v ∧ !cyc (C u) (C v) then (1:ℚ) else 0)≤(Fintype.card V:ℚ)^2), ∃F:Finset (Sym2 V), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2 := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.badEdges
  have thickRoom : ∀(n r E:ℚ)(n0:0<n)(r0:0≤r)(e0:0≤E)(budget:2000*n*r+6000*E≤n^2), 2*(239/12000)*(n-r)^2+E+(2/5)*n*r≤n^2/25 := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.thickRoom
  have thinRoom : ∀(n r E u v:ℚ)(n0:0<n)(r0:0≤r)(e0:0≤E)(v0:0≤v)(budget:2000*n*r+6000*E≤n^2)(tiny:u≤(439/100000)*(n-r))(other:30*n*v≤6*n^2+50*E), E+2*u*v+(12/25)*n*r≤n^2/500 := @_root_.OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.thinRoom
  have mixedEdit {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(noFive:¬∃(C:V→Fin 5)(F:Finset (Sym2 V)), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2)(f:V→Option (Fin 8))(room:2000*(Fintype.card V:ℚ)*fibres f none+6000*waErr G f≤(Fintype.card V:ℚ)^2) : waSparse G :=by
    classical
    by_contra no
    let n:ℚ:=Fintype.card V;let r:=fibres f none;let E:=waErr G f
    change 2000*n*r+6000*E≤n^2 at room
    have n0:0<n:=by
      by_contra nn
      have q:Fintype.card V=0:=by
        have m:(Fintype.card V:ℚ)≤0:=le_of_not_gt nn
        exact_mod_cast (show (Fintype.card V:ℚ)=0 by linarith only [m,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)])
      letI : IsEmpty V:=Fintype.card_eq_zero_iff.mp q
      have e:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G (∅:Finset V)
      have c:((G.induce ((∅:Finset V):Set V)).edgeSet.ncard:ℚ)=0:=by
        simp only [Finset.univ_eq_empty,Finset.sum_empty] at e;linarith
      have cc:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by exact_mod_cast c
      apply no;refine ⟨∅,by simp[q],by rw[cc];simp⟩
    have r0:0≤r:=by dsimp[r,fibres];positivity
    have e0:0≤E:=by
      dsimp[E,waErr];apply sum_nonneg;intro _ _;apply sum_nonneg;intro _ _;split_ifs <;>norm_num
    have Nr:0<n-r:=by
      by_contra h
      have a:n≤r:=by linarith only [le_of_not_gt h]
      nlinarith only [room,mul_nonneg n0.le (sub_nonneg.mpr a),sq_pos_of_pos n0,e0]
    have total:=fibresTotal f
    rw[Fintype.sum_option]at total
    have hN:(∑i:Fin 8,fibres f (some i))=n-r:=by change r+_=n at total;linarith
    obtain ⟨inc,tt⟩:=outsideIncidence G f (degBound G tri no)
    change incident G f≤(2/5)*n*r at inc
    change touch G f≤2*incident G f at tt
    by_cases plenty:∀i:Fin 8,(439/100000)*(n-r)≤fibres f (some i)
    · have ok:=thickRoom n r E n0 r0 e0 room
      have payable:2*(239/12000)*(n-r)^2+E+touch G f/2≤n^2/25:=by linarith only [ok,inc,tt]
      exact no (protectedGraph G f (n-r) Nr hN plenty payable)
    · push Not at plenty
      obtain ⟨i,hi⟩:=plenty
      have ch:25*waErr G f≤n^2:=by
        change 25*E≤_;nlinarith only [room,e0,mul_nonneg n0.le r0]
      obtain ⟨s,hs⟩:=thinPartner G tri no f i ch
      obtain ⟨C,cost⟩:=chooseColor G f i s
      let u:=fibres f (some i);let v:=fibres f (some (partner i s))
      change badFive G C≤E+2*u*v+(6/5)*incident G f at cost
      change 30*n*v≤6*n^2+50*E at hs
      have v0:0≤v:=by exact Nat.cast_nonneg _
      have bound:=thinRoom n r E u v n0 r0 e0 v0 room hi.le hs
      have charged:500*badFive G C≤n^2:=by linarith only [inc,cost,bound]
      obtain ⟨F,clean,size⟩:=badEdges G C charged
      exact noFive ⟨C,F,clean,size⟩
  exact @mixedEdit


/-- Unresolved annulus between the two explicit mixed budgets. -/
def H1 : Prop := ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],G.CliqueFree 3 →
let wAdj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
 let wIn (x:Option (Fin 8)):Bool:=match x with | some _=>true | none=>false;
 let wGood (x y:Option (Fin 8)):Bool:=match x,y with | some i,some j=>wAdj i j | _,_=>false;
 let score (f:V→Option (Fin 8)):ℚ:=2000*(Fintype.card V:ℚ)*((Finset.univ.filter (fun v=>f v=none)).card:ℚ)+
   6000*∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then 1 else 0;
 ∀ f:V→Option (Fin 8),(Fintype.card V:ℚ)^2<score f → score f≤2*(Fintype.card V:ℚ)^2 → ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

/-- Irreducible graphs outside the larger Wagner mixed-edit ball. -/
def H2 : Prop := ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],G.CliqueFree 3 →
let wAdj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
 let wIn (x:Option (Fin 8)):Bool:=match x with | some _=>true | none=>false;
 let wGood (x y:Option (Fin 8)):Bool:=match x,y with | some i,some j=>wAdj i j | _,_=>false;
 let score (f:V→Option (Fin 8)):ℚ:=2000*(Fintype.card V:ℚ)*((Finset.univ.filter (fun v=>f v=none)).card:ℚ)+
   6000*∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then 1 else 0;
 (∀f:V→Option (Fin 8),2*(Fintype.card V:ℚ)^2<score f) → 4∣Fintype.card V → G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  classical
  intro middle far V _ G tri _ noFive hd hc _ _ low dense indep expand pair perm
  let wAdj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5
  let wIn (x:Option (Fin 8)):Bool:=match x with | some _=>true | none=>false
  let wGood (x y:Option (Fin 8)):Bool:=match x,y with | some i,some j=>wAdj i j | _,_=>false
  let score (f:V→Option (Fin 8)):ℚ:=2000*(Fintype.card V:ℚ)*((Finset.univ.filter (fun v=>f v=none)).card:ℚ)+
    6000*∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then 1 else 0
  let adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5
  let fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→I)(i:I):ℚ:=
    ((univ.filter (fun v=>c v=i)).card:ℚ)
  let valid {I:Type} (A:I→I→Bool)(x y:Option I):Bool:=match x,y with | some i,some j => A i j | _,_ => false
  let inside {I:Type}(x:Option I):Bool:=match x with | some _=>true | none=>false
  let cyc (a b:Fin 5):Bool:=(a+1==b || b+1==a)
  let partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3)
  let waErr {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→Option (Fin 8)):ℚ:=
      ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0
  have fee(f:V→Option (Fin 8)):waErr G f=
    (∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then (1:ℚ) else 0):=by
    dsimp only [waErr]
    apply Finset.sum_congr rfl;intro u _
    apply Finset.sum_congr rfl;intro v _
    by_cases edge:G.Adj u v
    · cases hu:f u <;> cases hv:f v <;> simp [hu,hv,edge,inside,valid,adj,wIn,wGood,wAdj]
    · simp [edge]
  have mag(f:V→Option (Fin 8)):fibres f none=((Finset.univ.filter (fun v=>f v=none)).card:ℚ):=by
    dsimp only [fibres]
  by_cases close:∃f,score f≤(Fintype.card V:ℚ)^2
  · obtain ⟨f,body⟩:=close
    have bound:2000*(Fintype.card V:ℚ)*fibres f none+6000*waErr G f≤(Fintype.card V:ℚ)^2:=by
      rw[fee,mag]
      exact body
    obtain ⟨T,sz,le⟩:=mixedEdit G tri noFive f bound
    exact ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,le⟩
  by_cases wide:∃f,score f≤2*(Fintype.card V:ℚ)^2
  · obtain ⟨f,body⟩:=wide
    have above:(Fintype.card V:ℚ)^2<score f:=lt_of_not_ge (fun h=>close ⟨f,h⟩)
    exact middle V G tri f above body
  · have beyond:∀f,2*(Fintype.card V:ℚ)^2<score f:=fun f=>lt_of_not_ge (fun h=>wide ⟨f,h⟩)
    exact far V G tri beyond hd hc low dense indep expand pair perm
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1
