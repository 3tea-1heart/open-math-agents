import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional mixed edge and vertex edit stability around any Wagner graph blow-up

If r vertices and then k further edges can be deleted from a finite triangle-free graph on n vertices to give *any* Wagner-homomorphic remainder, 500 n r + 2000 k ≤ n² guarantees a floor-half spanning at most n²/50 edges. This has no regularity, balanced-fibre, completeness or local-error assumption. It covers the whole annulus H1 of the parent (with room to spare).

The four heavy and four light cyclic blocks supply 32 physical fractional half policies. Nine exact integer conic certificates in two rotation classes close the residual chambers; poor opposite pairs instead admit a five-cycle labelling. The 1/1000 pentagon fallback and its proof are inlined from the merged #384090 on the same branch (Damian Reda; upstream source file blob 51790ba5e58f77f5546a8129e0013f63c9684826). Rounding, counts and sparse-seed inequalities use the merged ancestors. Cf. Razborov's independent-set case and Reznikov, *Sparse Halves of Graphs Homomorphic to the Clebsch Graph*, §8. This does not resolve unrestricted Erdős #128. -/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1

section

/-! A cyclic four-block pricing certificate for perturbed Wagner graphs. -/
namespace ErdosWagner28
open Finset
def tri (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2)
def four (w:Fin 8→ℚ)(i:Fin 8):ℚ:=tri w i+w (i+3)
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem tan (x p t:ℚ)(hx:0<x)(hc:239/12000≤ x*p) :
    0≤ t^2*p+(239/12000)*x-2*(239/12000)*t:=by
  by_contra hn
  have neg:=mul_neg_of_neg_of_pos (lt_of_not_ge hn) hx
  have e:=mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hc)
  have f:=mul_nonneg (show (0:ℚ)≤239/12000 by norm_num) (sq_nonneg (x-t))
  nlinarith only [neg,e,f]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber0 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 4) (1/2-(w 2+w 3+w 4)) (53/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
  have t2 := tan (w 2) (1/2-(w 2+w 3+w 4)) (53/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
  have t3 := tan (w 5) (1/2-(w 3+w 4+w 5)) (53/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
  have t4 := tan (w 3) (1/2-(w 3+w 4+w 5)) (53/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
  linarith only [tot, h2, t1, t2, t3, t4]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber1 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (53/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
  have t2 := tan (w 5) (1/2-(w 3+w 4+w 5)) (53/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
  have t3 := tan (w 3) (1/2-(w 3+w 4+w 5)) (53/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
  have t4 := tan (w 6) (1/2-(w 4+w 5+w 6)) (53/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
  linarith only [tot, h3, t1, t2, t3, t4]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber2 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (84/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
  have t2 := tan (w 0) (1/2-(w 6+w 7+w 0)) (83/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
  have t3 := tan (w 0) (1/2-(w 6+w 7+w 0)) (84/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
  have t4 := tan (w 5) (1/2-(w 3+w 4+w 5)) (83/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
  have t5 := tan (w 3) (1/2-(w 3+w 4+w 5)) (83/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
  linarith only [tot, mn 4, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber3 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (53/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
  have t2 := tan (w 5) (1/2-(w 3+w 4+w 5)) (53/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
  have t3 := tan (w 3) (1/2-(w 3+w 4+w 5)) (53/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
  have t4 := tan (w 6) (1/2-(w 4+w 5+w 6)) (53/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
  linarith only [tot, h3, t1, t2, t3, t4]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber4 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 3) (1/2-(w 1+w 2+w 3)) (83/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 1+w 2+w 3)) from (bad 0 h0).2)
  have t2 := tan (w 1) (1/2-(w 1+w 2+w 3)) (83/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
  have t3 := tan (w 6) (1/2-(w 6+w 7+w 0)) (83/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
  have t4 := tan (w 6) (1/2-(w 6+w 7+w 0)) (84/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
  have t5 := tan (w 6) (1/2-(w 4+w 5+w 6)) (84/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
  linarith only [tot, mn 2, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber5 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (83/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
  have t2 := tan (w 1) (1/2-(w 1+w 2+w 3)) (83/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
  have t3 := tan (w 1) (1/2-(w 1+w 2+w 3)) (84/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
  have t4 := tan (w 1) (1/2-(w 7+w 0+w 1)) (84/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
  have t5 := tan (w 6) (1/2-(w 4+w 5+w 6)) (83/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
  linarith only [tot, mn 5, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber6 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 3) (1/2-(w 1+w 2+w 3)) (84/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 1+w 2+w 3)) from (bad 0 h0).2)
  have t2 := tan (w 0) (1/2-(w 6+w 7+w 0)) (83/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
  have t3 := tan (w 6) (1/2-(w 6+w 7+w 0)) (83/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
  have t4 := tan (w 3) (1/2-(w 3+w 4+w 5)) (83/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
  have t5 := tan (w 3) (1/2-(w 3+w 4+w 5)) (84/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 3+w 4+w 5)) from (bad 3 h3).1)
  linarith only [tot, mn 7, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber7 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h3:1/2≤(w 3+w 4+w 5+w 6)) : False:=by
  have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (53/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
  have t2 := tan (w 7) (1/2-(w 5+w 6+w 7)) (53/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 5+w 6+w 7)) from (bad 4 h4).2)
  have t3 := tan (w 5) (1/2-(w 5+w 6+w 7)) (53/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
  have t4 := tan (w 6) (1/2-(w 6+w 7+w 0)) (53/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
  have t5 := tan (w 6) (1/2-(w 4+w 5+w 6)) (53/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 4+w 5+w 6)) from (bad 3 h3).2)
  linarith only [tot, h5, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber8 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (53/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
  have t2 := tan (w 3) (1/2-(w 1+w 2+w 3)) (53/420)
    (by linarith only [mn 3]) (show 239/12000≤ w 3*(1/2-(w 1+w 2+w 3)) from (bad 0 h0).2)
  have t3 := tan (w 1) (1/2-(w 1+w 2+w 3)) (53/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 1+w 2+w 3)) from (bad 1 h1).1)
  have t4 := tan (w 2) (1/2-(w 2+w 3+w 4)) (53/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
  have t5 := tan (w 2) (1/2-(w 0+w 1+w 2)) (53/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
  linarith only [tot, h1, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber9 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 7) (1/2-(w 5+w 6+w 7)) (84/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 5+w 6+w 7)) from (bad 4 h4).2)
  have t2 := tan (w 4) (1/2-(w 2+w 3+w 4)) (83/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
  have t3 := tan (w 2) (1/2-(w 2+w 3+w 4)) (83/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
  have t4 := tan (w 7) (1/2-(w 7+w 0+w 1)) (83/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
  have t5 := tan (w 7) (1/2-(w 7+w 0+w 1)) (84/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
  linarith only [tot, mn 3, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber10 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (83/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
  have t2 := tan (w 5) (1/2-(w 5+w 6+w 7)) (83/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
  have t3 := tan (w 5) (1/2-(w 5+w 6+w 7)) (84/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
  have t4 := tan (w 5) (1/2-(w 3+w 4+w 5)) (84/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 3+w 4+w 5)) from (bad 2 h2).2)
  have t5 := tan (w 2) (1/2-(w 0+w 1+w 2)) (83/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
  linarith only [tot, mn 1, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber11 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h2:1/2≤(w 2+w 3+w 4+w 5)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 7) (1/2-(w 5+w 6+w 7)) (83/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 5+w 6+w 7)) from (bad 4 h4).2)
  have t2 := tan (w 5) (1/2-(w 5+w 6+w 7)) (83/420)
    (by linarith only [mn 5]) (show 239/12000≤ w 5*(1/2-(w 5+w 6+w 7)) from (bad 5 h5).1)
  have t3 := tan (w 2) (1/2-(w 2+w 3+w 4)) (83/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
  have t4 := tan (w 2) (1/2-(w 2+w 3+w 4)) (84/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 2+w 3+w 4)) from (bad 2 h2).1)
  have t5 := tan (w 2) (1/2-(w 0+w 1+w 2)) (84/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
  linarith only [tot, mn 6, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber12 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (53/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
  have t2 := tan (w 1) (1/2-(w 7+w 0+w 1)) (53/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
  have t3 := tan (w 7) (1/2-(w 7+w 0+w 1)) (53/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
  have t4 := tan (w 2) (1/2-(w 0+w 1+w 2)) (53/420)
    (by linarith only [mn 2]) (show 239/12000≤ w 2*(1/2-(w 0+w 1+w 2)) from (bad 7 h7).2)
  linarith only [tot, h7, t1, t2, t3, t4]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber13 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h1:1/2≤(w 1+w 2+w 3+w 4)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 4) (1/2-(w 4+w 5+w 6)) (84/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 4+w 5+w 6)) from (bad 4 h4).1)
  have t2 := tan (w 4) (1/2-(w 2+w 3+w 4)) (83/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
  have t3 := tan (w 4) (1/2-(w 2+w 3+w 4)) (84/420)
    (by linarith only [mn 4]) (show 239/12000≤ w 4*(1/2-(w 2+w 3+w 4)) from (bad 1 h1).2)
  have t4 := tan (w 1) (1/2-(w 7+w 0+w 1)) (83/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
  have t5 := tan (w 7) (1/2-(w 7+w 0+w 1)) (83/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
  linarith only [tot, mn 0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber14 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h0:1/2≤(w 0+w 1+w 2+w 3)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 0) (1/2-(w 0+w 1+w 2)) (53/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 0+w 1+w 2)) from (bad 0 h0).1)
  have t2 := tan (w 0) (1/2-(w 6+w 7+w 0)) (53/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
  have t3 := tan (w 6) (1/2-(w 6+w 7+w 0)) (53/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
  have t4 := tan (w 1) (1/2-(w 7+w 0+w 1)) (53/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
  have t5 := tan (w 7) (1/2-(w 7+w 0+w 1)) (53/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
  linarith only [tot, h7, t1, t2, t3, t4, t5]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chamber15 (w:Fin 8→ℚ)(tot:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7=1)(mn:∀i,439/100000≤ w i) (bad:∀i:Fin 8, 1/2≤ four w i → 239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)))
    (h4:1/2≤(w 4+w 5+w 6+w 7)) (h5:1/2≤(w 5+w 6+w 7+w 0)) (h6:1/2≤(w 6+w 7+w 0+w 1)) (h7:1/2≤(w 7+w 0+w 1+w 2)) : False:=by
  have t1 := tan (w 0) (1/2-(w 6+w 7+w 0)) (53/420)
    (by linarith only [mn 0]) (show 239/12000≤ w 0*(1/2-(w 6+w 7+w 0)) from (bad 5 h5).2)
  have t2 := tan (w 6) (1/2-(w 6+w 7+w 0)) (53/420)
    (by linarith only [mn 6]) (show 239/12000≤ w 6*(1/2-(w 6+w 7+w 0)) from (bad 6 h6).1)
  have t3 := tan (w 1) (1/2-(w 7+w 0+w 1)) (53/420)
    (by linarith only [mn 1]) (show 239/12000≤ w 1*(1/2-(w 7+w 0+w 1)) from (bad 6 h6).2)
  have t4 := tan (w 7) (1/2-(w 7+w 0+w 1)) (53/420)
    (by linarith only [mn 7]) (show 239/12000≤ w 7*(1/2-(w 7+w 0+w 1)) from (bad 7 h7).1)
  linarith only [tot, h6, t1, t2, t3, t4]

/- A genuinely physical trial as soon as every three-block weighs at most one half. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem cheap (w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤ w i) :
    ∃i:Fin 8,1/2≤ four w i ∧ (w i*(1/2-tri w i)<239/12000 ∨ w (i+3)*(1/2-tri w (i+1))<239/12000):=by
  by_contra no
  have bad : ∀i:Fin 8,1/2≤ four w i→239/12000≤ w i*(1/2-tri w i) ∧ 239/12000≤ w (i+3)*(1/2-tri w (i+1)):=by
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

end ErdosWagner28

end

section
/-! Honest normalized fibre weights supporting the two cyclic interval trials. -/
namespace ErdosWagner28
open Finset
def adj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5
def price (q:Fin 8→ℚ):ℚ:=∑i,∑j,if adj i j then q i*q j else 0
def plan (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤ q j ∧ q j≤ w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(239/12000)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual0_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 0≤1/2)(high:1/2≤ four w 0)(cost:w 0*(1/2-tri w 0)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, (1/2-tri w 0), 0, 0, 0, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 0≤ w 3:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 0*(1/2-tri w 0)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual0_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 1≤1/2)(high:1/2≤ four w 0)(cost:w 3*(1/2-tri w 1)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![(1/2-tri w 1), w 1, w 2, w 3, 0, 0, 0, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 1≤ w 0:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 3*(1/2-tri w 1)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual1_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 1≤1/2)(high:1/2≤ four w 1)(cost:w 1*(1/2-tri w 1)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, w 1, w 2, w 3, (1/2-tri w 1), 0, 0, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 1≤ w 4:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 1*(1/2-tri w 1)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual1_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 2≤1/2)(high:1/2≤ four w 1)(cost:w 4*(1/2-tri w 2)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, (1/2-tri w 2), w 2, w 3, w 4, 0, 0, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 2≤ w 1:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 4*(1/2-tri w 2)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual2_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 2≤1/2)(high:1/2≤ four w 2)(cost:w 2*(1/2-tri w 2)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, w 2, w 3, w 4, (1/2-tri w 2), 0, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 2≤ w 5:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 2*(1/2-tri w 2)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual2_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 3≤1/2)(high:1/2≤ four w 2)(cost:w 5*(1/2-tri w 3)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, (1/2-tri w 3), w 3, w 4, w 5, 0, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 3≤ w 2:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 5*(1/2-tri w 3)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual3_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 3≤1/2)(high:1/2≤ four w 3)(cost:w 3*(1/2-tri w 3)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, w 3, w 4, w 5, (1/2-tri w 3), 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 3≤ w 6:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 3*(1/2-tri w 3)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual3_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 4≤1/2)(high:1/2≤ four w 3)(cost:w 6*(1/2-tri w 4)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, (1/2-tri w 4), w 4, w 5, w 6, 0]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 4≤ w 3:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 6*(1/2-tri w 4)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual4_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 4≤1/2)(high:1/2≤ four w 4)(cost:w 4*(1/2-tri w 4)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, 0, w 4, w 5, w 6, (1/2-tri w 4)]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 4≤ w 7:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 4*(1/2-tri w 4)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual4_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 5≤1/2)(high:1/2≤ four w 4)(cost:w 7*(1/2-tri w 5)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, 0, (1/2-tri w 5), w 5, w 6, w 7]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 5≤ w 4:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 7*(1/2-tri w 5)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual5_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 5≤1/2)(high:1/2≤ four w 5)(cost:w 5*(1/2-tri w 5)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![(1/2-tri w 5), 0, 0, 0, 0, w 5, w 6, w 7]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 5≤ w 0:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 5*(1/2-tri w 5)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual5_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 6≤1/2)(high:1/2≤ four w 5)(cost:w 0*(1/2-tri w 6)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![w 0, 0, 0, 0, 0, (1/2-tri w 6), w 6, w 7]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 6≤ w 5:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 0*(1/2-tri w 6)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual6_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 6≤1/2)(high:1/2≤ four w 6)(cost:w 6*(1/2-tri w 6)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![w 0, (1/2-tri w 6), 0, 0, 0, 0, w 6, w 7]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 6≤ w 1:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 6*(1/2-tri w 6)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual6_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 7≤1/2)(high:1/2≤ four w 6)(cost:w 1*(1/2-tri w 7)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, 0, 0, 0, 0, (1/2-tri w 7), w 7]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 7≤ w 6:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 1*(1/2-tri w 7)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual7_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 7≤1/2)(high:1/2≤ four w 7)(cost:w 7*(1/2-tri w 7)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, (1/2-tri w 7), 0, 0, 0, 0, w 7]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 7≤ w 2:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 7*(1/2-tri w 7)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem actual7_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(low:tri w 0≤1/2)(high:1/2≤ four w 7)(cost:w 2*(1/2-tri w 0)<239/12000):plan w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, 0, 0, 0, 0, (1/2-tri w 0)]
  have r0:=sub_nonneg.mpr low
  have r1:1/2-tri w 0≤ w 7:=by
    dsimp[tri,four]at *;linarith only[high]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨r0,r1⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,tri,Fin.sum_univ_succ]; ring
  · have eq:price q=2*(w 2*(1/2-tri w 0)):=by
      norm_num [price,q,tri,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only [cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem physical (w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤ w i)(hi:∀i,tri w i≤1/2):plan w:=by
  obtain ⟨b,hb,hc⟩:=cheap w sumw mn
  have nn(i:Fin 8):0≤ w i:=by linarith only [mn i]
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

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem zeroPlan (w x:Fin 8→ℚ)(nn:∀j,0≤ x j ∧ x j≤ w j)
  (mass:(1:ℚ)/2≤∑i,x i)(free:price x=0):plan w:=by
  let d:ℚ:=(1/2)/(∑i,x i)
  have ex:0<∑i,x i:=by linarith
  have d0:0≤ d:=div_nonneg (by norm_num) ex.le
  have d1:d≤1:=(div_le_one ex).mpr mass
  refine ⟨fun i=>d*x i,fun i=>⟨mul_nonneg d0 (nn i).1,(mul_le_of_le_one_left (nn i).1 d1).trans (nn i).2⟩,?_,?_⟩
  · rw[← mul_sum];dsimp[d];field_simp
  · have eq:price (fun i=>d*x i)=d^2*price x:=by
      simp only[price,mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
      cases h:adj i j <;>simp[h] <;>ring
    rw[eq,free];norm_num

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large0 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 0):plan w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, 0, 0, 0, 0, 0]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large1 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 1):plan w:=by
  let q:Fin 8→ℚ:=![0, w 1, w 2, w 3, 0, 0, 0, 0]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large2 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 2):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, w 2, w 3, w 4, 0, 0, 0]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large3 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 3):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, w 3, w 4, w 5, 0, 0]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large4 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 4):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, 0, w 4, w 5, w 6, 0]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large5 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 5):plan w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, 0, 0, w 5, w 6, w 7]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large6 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 6):plan w:=by
  let q:Fin 8→ℚ:=![w 0, 0, 0, 0, 0, 0, w 6, w 7]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem large7 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(h:1/2≤ tri w 7):plan w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, 0, 0, 0, 0, 0, w 7]
  apply zeroPlan w q
  · intro i;fin_cases i <;> first | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simpa [q,tri,Fin.sum_univ_succ,add_comm,add_assoc,add_left_comm] using h
  · norm_num [q,price,adj,Fin.sum_univ_succ]

/- Strict improvement over the Erdős target for the entire compact region, no independence or degree assumption. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem robustPhysical (w:Fin 8→ℚ)(sumw:∑i,w i=1)(mn:∀i,439/100000≤ w i):plan w:=by
  by_cases hi:∀i,tri w i≤1/2
  · exact physical w sumw mn hi
  push_neg at hi
  obtain ⟨i,h⟩:=hi
  have nn(i:Fin 8):0≤ w i:=by linarith only [mn i]
  fin_cases i
  · exact large0 w nn h.le
  · exact large1 w nn h.le
  · exact large2 w nn h.le
  · exact large3 w nn h.le
  · exact large4 w nn h.le
  · exact large5 w nn h.le
  · exact large6 w nn h.le
  · exact large7 w nn h.le

end ErdosWagner28

end

section

namespace ErdosWagner28
open Finset
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem scaledAll (m:Fin 8→ℚ)(N:ℚ)(hN:0<N)(hm:∑i,m i=N)
    (mn:∀i,(439/100000)*N≤ m i) :
    ∃z:Fin 8→ℚ,(∀i,0≤ z i ∧ z i≤1) ∧ (∑i,m i*z i)=N/2 ∧
    (∑i,∑j,if adj i j then (m i*z i)*(m j*z j) else 0)≤2*(239/12000)*N^2:=by
  let w(i:Fin 8):ℚ:=m i/N
  have sw:∑i,w i=1:=by simp only[w,←sum_div,hm,div_self (ne_of_gt hN)]
  have lw(i:Fin 8):439/100000≤ w i:=(le_div_iff₀ hN).mpr (mn i)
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
      N^2*price q≤ N^2*(2*(239/12000)):=mul_le_mul_of_nonneg_left leq (sq_nonneg _)
      _= _:=by ring

end ErdosWagner28

end

section
/-! Labelwise accounting for an arbitrary host with off-list edges and unrestricted outsiders. -/
namespace ErdosWagner28
open Finset SimpleGraph
def fibres {V I:Type} [Fintype V] [DecidableEq I] (c:V→ I)(i:I):ℚ:=
  ((univ.filter (fun v=>c v=i)).card:ℚ)
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem gather {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (c:V→ I)(v:I→ℚ):
    (∑x:V,v (c x))=∑i:I,fibres c i*v i:=by
  classical
  calc _ = ∑x:V,∑i:I,if c x=i then v i else 0:=by simp
       _ = _ :=by
         rw[sum_comm];apply sum_congr rfl;intro i _
         simp[fibres,← sum_filter]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem gather₂ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (c:V→ I)(F:I→ I→ℚ):
    (∑x:V,∑y:V,F (c x) (c y))=∑i:I,∑j:I,fibres c i*fibres c j*F i j:=by
  classical
  calc _ = ∑x:V,∑j:I,fibres c j*F (c x) j:=by
           apply sum_congr rfl;intro x _;exact gather c (F (c x))
       _ = ∑i:I,fibres c i*(∑j:I,fibres c j*F i j):=gather c (fun i=>∑j:I,fibres c j*F i j)
       _ = _ :=by simp [mul_sum,mul_assoc]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem fibresTotal {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (c:V→ I):
    (∑i:I,fibres c i)=(Fintype.card V:ℚ):=by
  simpa using (gather c (fun _=>1)).symm
def valid {I:Type} (A:I→ I→ Bool):Option I→ Option I→ Bool
| some i,some j => A i j
| _,_ => false
def inside {I:Type}:Option I→ Bool
| some _=>true
| none=>false
def val {I:Type} (z:I→ℚ):Option I→ℚ
| some i=>z i
| none=>1/2
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem accounting {V I:Type} [Fintype V] [Fintype I] [DecidableEq I]
    (G:SimpleGraph V) [DecidableRel G.Adj] (c:V→ Option I)(A:I→ I→ Bool)(z:I→ℚ)
    (box:∀i,0≤ z i ∧ z i≤1) :
    (∑u:V,∑v:V,if G.Adj u v then val z (c u)*val z (c v) else 0)≤
    (∑i:I,∑j:I,if A i j then (fibres c (some i)*z i)*(fibres c (some j)*z j) else 0)+
      (∑u:V,∑v:V,if G.Adj u v ∧ inside (c u) ∧ inside (c v) ∧ !valid A (c u) (c v) then (1:ℚ) else 0)+
      (∑u:V,∑v:V,if G.Adj u v ∧ (!inside (c u) || !inside (c v)) then (1/2:ℚ) else 0):=by
  classical
  let F (i j:Option I):ℚ:=if valid A i j then val z i*val z j else 0
  let X(u v:V):ℚ:=if G.Adj u v ∧ inside (c u) ∧ inside (c v) ∧ !valid A (c u) (c v) then 1 else 0
  let O(u v:V):ℚ:=if G.Adj u v ∧ (!inside (c u) || !inside (c v)) then 1/2 else 0
  have point (u v:V) :
      (if G.Adj u v then val z (c u)*val z (c v) else 0)≤ F (c u) (c v)+X u v+O u v:=by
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

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
abbrev goodHalf {V:Type}[Fintype V] (G:SimpleGraph V):Prop:=
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
def smark {V:Type}[DecidableEq V](S:Finset V)(v:V):ℚ:=if v∈S then 1 else 0
/- The round, adjacency and seed statements below are already checked in the merged R6 and global-2000 ancestors. -/
structure Kit where
 round : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](x:V→ℚ)(L:ℚ),0≤ L →
    (∀v,0≤ x v ∧ x v≤1) → (Fintype.card V:ℚ)/2≤∑v,x v →
    (∑u:V,∑v:V,if G.Adj u v then x u*x v else 0)≤2*L →
    ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ L
 mark : ∀{V:Type}[Fintype V][DecidableEq V](S:Finset V),(∑v:V,smark S v)=(S.card:ℚ)
 count : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V),
    (∑u:V,∑v:V,if G.Adj u v then smark S u*smark S v else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)
 zero : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V),
    (∀x∈S,∀y∈T,¬G.Adj x y) → (∑u:V,∑v:V,if G.Adj u v then smark S u*smark T v else 0)=0
 seed : ∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],G.CliqueFree 3 →
    ∀S:Finset V,2*Fintype.card V≤5*S.card → S.card≤ Fintype.card V/2 →
    ((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50 → goodHalf G
end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
def err {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ Option (Fin 8)):ℚ:=
    ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0
def touch {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ Option (Fin 8)):ℚ:=
    ∑u:V,∑v:V,if G.Adj u v ∧ (!inside (f u) || !inside (f v)) then 1 else 0
def half {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
    ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem protectedGraph (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (f:V→ Option (Fin 8))(N:ℚ)(hN:0<N)(hm:∑i:Fin 8,fibres f (some i)=N)
   (mn:∀i,(439/100000)*N≤ fibres f (some i))
   (room:2*(239/12000)*N^2+err G f+touch G f/2≤(Fintype.card V:ℚ)^2/25) : half G:=by
  classical
  obtain ⟨z,box,mass,model⟩:=scaledAll (fun i=>fibres f (some i)) N hN hm mn
  let p(v:V):ℚ:=val z (f v)
  have pb(v:V):0≤ p v ∧ p v≤1:=by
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
    unfold touch;rw[Finset.sum_div];apply sum_congr rfl;intro u _;rw[Finset.sum_div]
    apply sum_congr rfl;intro v _;split_ifs <;>norm_num
  rw[te]at acct
  have real:(∑u:V,∑v:V,if G.Adj u v then p u*p v else 0)≤2*((Fintype.card V:ℚ)^2/50):=by
    change (∑u:V,∑v:V,if G.Adj u v then p u*p v else 0)≤
      (∑i,∑j,if adj i j then (fibres f (some i)*z i)*(fibres f (some j)*z j) else 0)+err G f+touch G f/2 at acct
    linarith only [acct,model,room]
  obtain ⟨T,sz,le⟩:=kit.round G p ((Fintype.card V:ℚ)^2/50)
       (by positivity) pb pm.ge real
  refine ⟨T,sz,?_⟩
  exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only [le])

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset
def cyc (a b:Fin 5):Bool:=(a+1==b || b+1==a)
def partner (i:Fin 8)(s:Bool):Fin 8:=i+(if s then 5 else 3)
def recolor (i:Fin 8)(s:Bool)(x:Fin 8):Fin 5:=
 if s then (![2,0,3,3,1,4,4,2]:Fin 8→ Fin 5) (x-i)
 else (![0,0,3,3,1,4,4,2]:Fin 8→ Fin 5) (x-i)
def paint (i:Fin 8)(s:Bool)(v:Fin 5):Option (Fin 8)→ Fin 5
 | none=>v
 | some a=>recolor i s a
def two (i j:Fin 8)(x y:Option (Fin 8)):Bool:=
 x==some i && y==some j || x==some j && y==some i
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem distinctPartner :∀i:Fin 8,∀s:Bool,partner i s≠i:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem independentPair :∀i:Fin 8,∀x y:Fin 8,
    (x=i+3 ∨ x=i+5) → (y=i+3 ∨ y=i+5) → adj x y=false:=by decide +kernel
/- Uniformly choosing a SINGLE outside colour suffices: outside-edges pay once at each end. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem errorTable :∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
 (∑v:Fin 5,if cyc (paint i s v x) (paint i s v y) then 0 else (1:ℕ)) ≤
  5*(if inside x && inside y && !valid adj x y then 1 else 0)+
  5*(if two i (partner i s) x y then 1 else 0)+
  3*((if !inside x then 1 else 0)+(if !inside y then 1 else 0)):=by decide +kernel

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem degreeCountRat {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj](u:V):
  (∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.neighborFinset u).card:=by
  simp [SimpleGraph.neighborFinset_eq_filter]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem outsideIncidence {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj](f:V→ Option (Fin 8))
 (degree:∀u:V, 5*(G.neighborFinset u).card≤2*Fintype.card V) :
 let T:ℚ:=∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0
 T≤(2/5)*(Fintype.card V:ℚ)*fibres f none ∧ touch G f≤2*T:=by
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
  · have row(u v:V):(if G.Adj u v ∧ (!inside (f u)|| !inside (f v)) then (1:ℚ) else 0)≤ o u v+o v u:=by
      by_cases h:G.Adj u v
      · cases q:f u <;>cases t:f v <;>simp[o,h,h.symm,q,t,inside] <;>norm_num
      · have rev:¬G.Adj v u:=fun e=>h e.symm
        simp[o,h,rev]
    have both:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>row u v))
    simp only [sum_add_distrib]at both
    have swap:(∑u:V,∑v:V,o v u)=∑u:V,∑v:V,o u v:=sum_comm
    rw[swap]at both
    change touch G f≤ _ at both
    linarith only [both]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem badEdges {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj](C:V→ Fin 5)
    (small:500*(∑u:V,∑v:V,if G.Adj u v ∧ !cyc (C u) (C v) then (1:ℚ) else 0)≤(Fintype.card V:ℚ)^2):
    ∃F:Finset (Sym2 V), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2:=by
  classical
  let B:SimpleGraph V:=⟨fun u v=>G.Adj u v ∧ !cyc (C u) (C v),
       ⟨fun u v h=>⟨h.1.symm, by simpa [cyc,Bool.or_comm] using h.2⟩⟩,
       ⟨fun _ h=>h.1.ne rfl⟩⟩
  letI:DecidableRel B.Adj:=fun u v=>inferInstanceAs (Decidable (G.Adj u v ∧ !cyc (C u) (C v)))
  have count:(∑u:V,∑v:V,if B.Adj u v then (1:ℚ) else 0)=2*(B.edgeFinset.card:ℚ):=by
    simp only [degreeCountRat,SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast B.sum_degrees_eq_twice_card_edges
  change 500*(∑u:V,∑v:V,if B.Adj u v then (1:ℚ) else 0)≤ _ at small
  rw[count]at small
  refine ⟨B.edgeFinset,?_,?_⟩
  · intro u v e
    by_cases h:C u+1=C v ∨ C v+1=C u
    · exact Or.inr h
    · left;apply SimpleGraph.mem_edgeFinset.mpr
      exact ⟨e,by simpa[cyc] using h⟩
  · exact_mod_cast (show 1000*(B.edgeFinset.card:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only[small])


end ErdosWagner28
end

section
namespace ErdosWagner28
open Finset SimpleGraph
abbrev sparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
def markS {V:Type} [DecidableEq V](S:Finset V)(v:V):ℚ:=if v∈S then 1 else 0
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem seedBound (kit:Kit) {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(no:¬sparse G)(S:Finset V)(K:ℚ)
   (cost:((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ K)(cheap:50*K≤(Fintype.card V:ℚ)^2):
      15*(Fintype.card V:ℚ)*S.card≤6*(Fintype.card V:ℚ)^2+100*K:=by
  classical
  let n:ℚ:=Fintype.card V;let b:ℚ:=S.card
  change 15*n*b≤6*n^2+100*K
  have n0:0≤ n:=by dsimp[n];positivity
  have k0:0≤ K:=le_trans (by positivity) cost
  by_cases lo:2*Fintype.card V≤5*S.card
  · have lb:2*n≤5*b:=by dsimp[n,b];exact_mod_cast lo
    by_cases sm:S.card≤ Fintype.card V/2
    · have h: ¬ (((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50) :=
        fun z=>no (kit.seed G tri S lo sm z)
      have hh := lt_of_not_ge h
      change n^2/50<((G.induce (S:Set V)).edgeSet.ncard:ℚ)+b*(n/2-b)/2 at hh
      nlinarith only[hh,cost,sq_nonneg (5*b-2*n)]
    · have n2:(Fintype.card V:ℚ)/2≤ S.card:=by
        have e:(Fintype.card V:ℚ)≤2*(S.card:ℚ):=by exact_mod_cast (show Fintype.card V≤2*S.card by omega)
        linarith
      have mass:(∑v:V,markS S v)=(S.card:ℚ):=kit.mark S
      have e:(∑u:V,∑v:V,if G.Adj u v then markS S u*markS S v else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=
        kit.count G S
      obtain ⟨T,sz,pay⟩:=kit.round G (markS S) ((Fintype.card V:ℚ)^2/50)
        (by positivity) (fun v=>by by_cases hv:v∈S <;>simp[markS,hv]) (by rw[mass];exact n2) (by linarith only[e,cost,cheap])
      exfalso;apply no;refine ⟨T,sz,?_⟩
      exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only[pay])
  · have lo':5*b≤2*n:=by dsimp[n,b];exact_mod_cast (le_of_not_ge lo)
    nlinarith only [k0,mul_nonneg n0 (sub_nonneg.mpr lo')]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem degBound (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(no:¬sparse G)(u:V):5*(G.neighborFinset u).card≤2*Fintype.card V:=by
  classical
  let S:=G.neighborFinset u
  have ind:∀x∈S,∀y∈S,¬G.Adj x y:=by
    intro x hx y hy xy
    exact tri {u,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset u x).mp hx,(G.mem_neighborFinset u y).mp hy,xy⟩)
  have e:(∑x:V,∑y:V,if G.Adj x y then markS S x*markS S y else 0)=0:=
    kit.zero G S S ind
  have eq:(∑x:V,∑y:V,if G.Adj x y then markS S x*markS S y else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=
    kit.count G S
  have sb:=seedBound kit G tri no S 0 (by linarith only[e,eq]) (by simpa using sq_nonneg (Fintype.card V:ℚ))
  have npos:0<(Fintype.card V:ℚ):=by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨u⟩)
  have bound:5*(S.card:ℚ)≤2*(Fintype.card V:ℚ):=by
    by_contra hn
    have :=mul_pos npos (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only[this,sb]
  exact_mod_cast bound


end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
def errIn {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ Option (Fin 8)):ℚ:=
    ∑u:V,∑v:V,if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then 1 else 0
def badFive {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ Fin 5):ℚ:=
    ∑u:V,∑v:V,if G.Adj u v ∧ !cyc (f u) (f v) then 1 else 0
def incident {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ Option (Fin 8)):ℚ:=
    ∑u:V,∑v:V,if f u=none ∧ G.Adj u v then 1 else 0
def delta {V I:Type} [DecidableEq I](f:V→ I)(i:I)(v:V):ℚ:=if f v=i then 1 else 0
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem sumDelta {V I:Type} [Fintype V] [DecidableEq I](f:V→ I)(i:I):(∑v:V,delta f i v)=fibres f i:=by
  simp[delta,fibres]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem sumBox {V:Type}[Fintype V](a b:V→ℚ):(∑u:V,∑v:V,a u*b v)=(∑u:V,a u)*(∑v:V,b v):=by
  rw[sum_mul];apply sum_congr rfl;intro u _;exact (mul_sum ..).symm
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem twoTable :∀i:Fin 8,∀s:Bool,∀x y:Option (Fin 8),
 (if two i (partner i s) x y then 1 else 0)=
 ((if x=some i then 1 else 0)*(if y=some (partner i s) then 1 else 0)+
  (if y=some i then 1 else 0)*(if x=some (partner i s) then 1 else 0):ℕ):=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem pairCount {V:Type} [Fintype V] (f:V→ Option (Fin 8))(i:Fin 8)(s:Bool) :
    (∑u:V,∑v:V,if two i (partner i s) (f u) (f v) then (1:ℚ) else 0)=
    2*fibres f (some i)*fibres f (some (partner i s)):=by
  let a:=delta f (some i);let b:=delta f (some (partner i s))
  have pt(u v:V):(if two i (partner i s) (f u) (f v) then (1:ℚ) else 0)=a u*b v+b u*a v:=by
    have h:=twoTable i s (f u) (f v)
    simp only [a,b,delta,mul_comm (ite (f u=some (partner i s)) (1:ℚ) 0)]
    exact_mod_cast h
  simp only [pt,sum_add_distrib,sumBox,a,b,sumDelta];ring
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chooseColor {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ Option (Fin 8))(i:Fin 8)(s:Bool) :
    ∃C:V→ Fin 5,badFive G C≤ errIn G f+2*fibres f (some i)*fibres f (some (partner i s))+(6/5)*incident G f:=by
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
  change _≤5*errIn G f+5*(∑u:V,∑v:V,cell u v)+3*(incident G f+(∑u:V,∑v:V,outside v u)) at bound
  have cval:(∑u:V,∑v:V,cell u v)=2*fibres f (some i)*fibres f (some (partner i s)):=pairCount f i s
  have swap:(∑u:V,∑v:V,outside v u)=incident G f:=Finset.sum_comm
  rw[cval,swap]at bound
  have xyz:(∑t:Fin 5,∑u:V,∑v:V,tr t u v)=∑u:V,∑v:V,∑t:Fin 5,tr t u v:=by
    rw[sum_comm];apply sum_congr rfl;intro u _;exact sum_comm
  rw[←xyz]at bound
  by_contra fail
  push Not at fail
  let L:=errIn G f+2*fibres f (some i)*fibres f (some (partner i s))+(6/5)*incident G f
  have all(t:Fin 5): L<∑u:V,∑v:V,tr t u v:=fail (fun u=>paint i s t (f u))
  have lt0 := (sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun t _=>all t))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,L]at lt0
  linarith only [bound,lt0]

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem partnerNe:∀i:Fin 8,i+3≠i+5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem thinPartner (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(no:¬sparse G)(f:V→ Option (Fin 8))(i:Fin 8)
   (cheap:25*errIn G f≤(Fintype.card V:ℚ)^2) :
   ∃s:Bool,30*(Fintype.card V:ℚ)*fibres f (some (partner i s))≤6*(Fintype.card V:ℚ)^2+50*errIn G f:=by
  classical
  let S:Finset V:=univ.filter (fun v=>f v=some (i+3) ∨ f v=some (i+5))
  have distinct:some (i+3)≠some (i+5):=fun h=>partnerNe i (Option.some.inj h)
  have fmass(u:V):markS S u=delta f (some (i+3)) u+delta f (some (i+5)) u:=by
    by_cases h3:f u=some (i+3)
    · have h5:f u≠some (i+5):=fun h=>distinct (h3.symm.trans h)
      simp[S,markS,delta,h3,h5,distinct]
    · by_cases h5:f u=some (i+5) <;>simp[S,markS,delta,h3,h5]
  have mass:(S.card:ℚ)=fibres f (some (i+3))+fibres f (some (i+5)):=by
    rw[←kit.mark S];change (∑v:V,markS S v)=_;simp only[fmass,sum_add_distrib,sumDelta]
  have point(u v:V):(if G.Adj u v then markS S u*markS S v else 0)≤
      (if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then (1:ℚ) else 0):=by
    by_cases h:G.Adj u v
    · by_cases hu:u∈S
      · by_cases hv:v∈S
        · obtain hu'|hu': f u=some (i+3) ∨ f u=some (i+5):= (mem_filter.mp hu).2
          all_goals obtain hv'|hv': f v=some (i+3) ∨ f v=some (i+5):= (mem_filter.mp hv).2
          all_goals simp only[markS,hu,hv,if_true,h,hu',hv',inside,valid,true_and]
          all_goals rw[independentPair i _ _ (by tauto) (by tauto)];norm_num
        · simp[markS,h,hu,hv];split_ifs <;>norm_num
      · simp[markS,h,hu];split_ifs <;>norm_num
    · simp[h]
  have cnt:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>point u v))
  change (∑u:V,∑v:V,if G.Adj u v then smark S u*smark S v else 0)≤ errIn G f at cnt
  rw[kit.count]at cnt
  have bound:=seedBound kit G tri no S (errIn G f/2) (by linarith only[cnt]) (by linarith only[cheap])
  rw[mass]at bound
  by_cases le:fibres f (some (i+3))≤ fibres f (some (i+5))
  · refine ⟨false,?_⟩;change 30*(Fintype.card V:ℚ)*fibres f (some (i+3))≤ _
    nlinarith only[bound,mul_nonneg (show 0≤(Fintype.card V:ℚ) by positivity) (sub_nonneg.mpr le)]
  · refine ⟨true,?_⟩;change 30*(Fintype.card V:ℚ)*fibres f (some (i+5))≤ _
    nlinarith only[bound,mul_nonneg (show 0≤(Fintype.card V:ℚ) by positivity) (sub_nonneg.mpr (le_of_not_ge le))]

end ErdosWagner28
end

section
namespace ErdosWagner28
/- The factor 6000 multiplies ordered wrong-edge count (12000 per simple edge). -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem thickRoom(n r E:ℚ)(n0:0<n)(r0:0≤ r)(e0:0≤ E)
    (budget:2000*n*r+6000*E≤ n^2) :
    2*(239/12000)*(n-r)^2+E+(2/5)*n*r≤ n^2/25:=by
  have sm:r≤ n/2000:=by
    by_contra hn
    have :=mul_pos n0 (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only[this,budget,e0]
  have z:=mul_nonneg r0 (sub_nonneg.mpr sm)
  nlinarith only[z,budget,mul_nonneg n0.le r0]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem thinRoom(n r E u v:ℚ)(n0:0<n)(r0:0≤ r)(e0:0≤ E)(v0:0≤ v)
    (budget:2000*n*r+6000*E≤ n^2)(tiny:u≤(439/100000)*(n-r))
    (other:30*n*v≤6*n^2+50*E) :
    E+2*u*v+(12/25)*n*r≤ n^2/500:=by
  have ub:u≤(439/100000)*n:=by linarith only[tiny,r0]
  have prod:=mul_nonneg (sub_nonneg.mpr ub) v0
  nlinarith only [budget,e0,other,prod]


end ErdosWagner28

end

section
namespace WagnerEightLabels28
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_0:(0:Fin 8)+0=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_1:(0:Fin 8)+1=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_2:(0:Fin 8)+2=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_3:(0:Fin 8)+3=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_4:(0:Fin 8)+4=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_5:(0:Fin 8)+5=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_6:(0:Fin 8)+6=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a0_7:(0:Fin 8)+7=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_0:(1:Fin 8)+0=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_1:(1:Fin 8)+1=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_2:(1:Fin 8)+2=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_3:(1:Fin 8)+3=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_4:(1:Fin 8)+4=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_5:(1:Fin 8)+5=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_6:(1:Fin 8)+6=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a1_7:(1:Fin 8)+7=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_0:(2:Fin 8)+0=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_1:(2:Fin 8)+1=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_2:(2:Fin 8)+2=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_3:(2:Fin 8)+3=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_4:(2:Fin 8)+4=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_5:(2:Fin 8)+5=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_6:(2:Fin 8)+6=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a2_7:(2:Fin 8)+7=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_0:(3:Fin 8)+0=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_1:(3:Fin 8)+1=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_2:(3:Fin 8)+2=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_3:(3:Fin 8)+3=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_4:(3:Fin 8)+4=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_5:(3:Fin 8)+5=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_6:(3:Fin 8)+6=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a3_7:(3:Fin 8)+7=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_0:(4:Fin 8)+0=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_1:(4:Fin 8)+1=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_2:(4:Fin 8)+2=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_3:(4:Fin 8)+3=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_4:(4:Fin 8)+4=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_5:(4:Fin 8)+5=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_6:(4:Fin 8)+6=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a4_7:(4:Fin 8)+7=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_0:(5:Fin 8)+0=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_1:(5:Fin 8)+1=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_2:(5:Fin 8)+2=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_3:(5:Fin 8)+3=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_4:(5:Fin 8)+4=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_5:(5:Fin 8)+5=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_6:(5:Fin 8)+6=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a5_7:(5:Fin 8)+7=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_0:(6:Fin 8)+0=6:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_1:(6:Fin 8)+1=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_2:(6:Fin 8)+2=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_3:(6:Fin 8)+3=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_4:(6:Fin 8)+4=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_5:(6:Fin 8)+5=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_6:(6:Fin 8)+6=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a6_7:(6:Fin 8)+7=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_0:(7:Fin 8)+0=7:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_1:(7:Fin 8)+1=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_2:(7:Fin 8)+2=1:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_3:(7:Fin 8)+3=2:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_4:(7:Fin 8)+4=3:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_5:(7:Fin 8)+5=4:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_6:(7:Fin 8)+6=5:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem a7_7:(7:Fin 8)+7=6:=by decide +kernel
end WagnerEightLabels28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem mixedEdit (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(noFive:¬∃(C:V→ Fin 5)(F:Finset (Sym2 V)), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2)
   (f:V→ Option (Fin 8))(room:2000*(Fintype.card V:ℚ)*fibres f none+6000*err G f≤(Fintype.card V:ℚ)^2):half G:=by
  classical
  by_contra no
  let n:ℚ:=Fintype.card V;let r:=fibres f none;let E:=err G f
  change 2000*n*r+6000*E≤ n^2 at room
  have n0:0<n:=by
    by_contra nn
    have q:Fintype.card V=0:=by
      have m:(Fintype.card V:ℚ)≤0:=le_of_not_gt nn
      exact_mod_cast (show (Fintype.card V:ℚ)=0 by linarith only [m,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)])
    letI : IsEmpty V:=Fintype.card_eq_zero_iff.mp q
    have e:=kit.count G (∅:Finset V)
    have c:((G.induce ((∅:Finset V):Set V)).edgeSet.ncard:ℚ)=0:=by
      simp only [Finset.univ_eq_empty,Finset.sum_empty] at e;linarith
    have cc:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by exact_mod_cast c
    apply no;refine ⟨∅,by simp[q],by rw[cc];simp⟩
  have r0:0≤ r:=by dsimp[r,fibres];positivity
  have e0:0≤ E:=by
    dsimp[E,err];apply sum_nonneg;intro _ _;apply sum_nonneg;intro _ _;split_ifs <;>norm_num
  have Nr:0<n-r:=by
    by_contra h
    have a:n≤ r:=by linarith only [le_of_not_gt h]
    nlinarith only [room,mul_nonneg n0.le (sub_nonneg.mpr a),sq_pos_of_pos n0,e0]
  have total:=fibresTotal f
  rw[Fintype.sum_option]at total
  have hN:(∑i:Fin 8,fibres f (some i))=n-r:=by change r+_=n at total;linarith
  obtain ⟨inc,tt⟩:=outsideIncidence G f (degBound kit G tri no)
  change incident G f≤(2/5)*n*r at inc
  change touch G f≤2*incident G f at tt
  by_cases plenty:∀i:Fin 8,(439/100000)*(n-r)≤ fibres f (some i)
  · have ok:=thickRoom n r E n0 r0 e0 room
    have payable:2*(239/12000)*(n-r)^2+E+touch G f/2≤ n^2/25:=by linarith only [ok,inc,tt]
    exact no (protectedGraph kit G f (n-r) Nr hN plenty payable)
  · push Not at plenty
    obtain ⟨i,hi⟩:=plenty
    have ch:25*errIn G f≤ n^2:=by
      change 25*E≤ _;nlinarith only [room,e0,mul_nonneg n0.le r0]
    obtain ⟨s,hs⟩:=thinPartner kit G tri no f i ch
    obtain ⟨C,cost⟩:=chooseColor G f i s
    let u:=fibres f (some i);let v:=fibres f (some (partner i s))
    change badFive G C≤ E+2*u*v+(6/5)*incident G f at cost
    change 30*n*v≤6*n^2+50*E at hs
    have v0:0≤ v:=by dsimp[v,fibres];positivity
    have bound:=thinRoom n r E u v n0 r0 e0 v0 room hi.le hs
    have charged:500*badFive G C≤ n^2:=by linarith only [inc,cost,bound]
    obtain ⟨F,clean,size⟩:=badEdges G C charged
    exact noFive ⟨C,F,clean,size⟩

end ErdosWagner28
end

section
namespace ErdosWagner28
open Finset SimpleGraph WagnerEightLabels28
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem eightSum (w:Fin 8→ℚ):(∑i,w i)=w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7:=by simp [Fin.sum_univ_succ,←add_assoc]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem maskSeed (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(no:¬sparse G)(f:V→ Option (Fin 8))(I:Fin 8→ Bool)
   (inde:∀i j,I i=true→ I j=true→ adj i j=false)
   (cheap:25*errIn G f≤(Fintype.card V:ℚ)^2):
   15*(Fintype.card V:ℚ)*(∑i:Fin 8,if I i then fibres f (some i)else 0)
     ≤6*(Fintype.card V:ℚ)^2+50*errIn G f:=by
  classical
  let B:Option (Fin 8)→ Bool:=fun z=>match z with | some i=>I i | none=>false
  let S:Finset V:=univ.filter (fun v=>B (f v)=true)
  let m:Option (Fin 8)→ℚ:=fun z=>if B z then 1 else 0
  have sm(u:V):smark S u=m (f u):=by simp[smark,S,m]
  have mass:(S.card:ℚ)=∑i:Fin 8,if I i then fibres f (some i)else 0:=by
    rw[←kit.mark S];simp only[sm];rw[gather f m,Fintype.sum_option]
    simp only[m,B,Bool.false_eq_true,if_false,mul_zero,zero_add]
    apply sum_congr rfl;intro i _;by_cases h:I i=true <;> simp[h]
  have point(u v:V):(if G.Adj u v then smark S u*smark S v else 0)≤
      (if G.Adj u v ∧ inside (f u) ∧ inside (f v) ∧ !valid adj (f u) (f v) then (1:ℚ) else 0):=by
    by_cases h:G.Adj u v
    · cases hu:f u with
      | none=>simp[sm,m,hu,B,h,inside]
      | some i=>
        cases hv:f v with
        | none=>simp[sm,m,hv,B,h,inside]
        | some j=>
          cases ei:I i <;>cases ej:I j
          all_goals first | simp[sm,hu,hv,m,B,ei,ej,h,inside,valid,inde i j ei ej] | (simp[sm,hu,hv,m,B,ei,ej,h,inside,valid];split_ifs <;>norm_num)
    · simp[h]
  have cnt:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>point u v))
  change (∑u:V,∑v:V,if G.Adj u v then smark S u*smark S v else 0)≤ errIn G f at cnt
  rw[kit.count]at cnt
  have bound:=seedBound kit G tri no S (errIn G f/2) (by linarith only[cnt]) (by linarith only[cheap])
  rw[mass]at bound;linarith only[bound]
def tripMask(i j:Fin 8):Bool:=j==i || j==i+1 || j==i+2
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem tripleSeed (kit:Kit){V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (trf:G.CliqueFree 3)(no:¬sparse G)(f:V→ Option (Fin 8))(cheap:25*errIn G f≤(Fintype.card V:ℚ)^2)(i:Fin 8):
 15*(Fintype.card V:ℚ)*tri (fun j=>fibres f (some j)) i≤6*(Fintype.card V:ℚ)^2+50*errIn G f:=by
 have ind :∀i j k:Fin 8,tripMask i j=true→ tripMask i k=true→ adj j k=false:=by decide +kernel
 have w:=maskSeed kit G trf no f (tripMask i) (ind i) cheap
 have eq:(∑j,if tripMask i j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) i:=by
   fin_cases i
   · change (∑j:Fin 8,if tripMask (0:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (0:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 0 0=true by decide), (show tripMask 0 1=true by decide), (show tripMask 0 2=true by decide), (show tripMask 0 3=false by decide), (show tripMask 0 4=false by decide), (show tripMask 0 5=false by decide), (show tripMask 0 6=false by decide), (show tripMask 0 7=false by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (1:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (1:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 1 0=false by decide), (show tripMask 1 1=true by decide), (show tripMask 1 2=true by decide), (show tripMask 1 3=true by decide), (show tripMask 1 4=false by decide), (show tripMask 1 5=false by decide), (show tripMask 1 6=false by decide), (show tripMask 1 7=false by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (2:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (2:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 2 0=false by decide), (show tripMask 2 1=false by decide), (show tripMask 2 2=true by decide), (show tripMask 2 3=true by decide), (show tripMask 2 4=true by decide), (show tripMask 2 5=false by decide), (show tripMask 2 6=false by decide), (show tripMask 2 7=false by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (3:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (3:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 3 0=false by decide), (show tripMask 3 1=false by decide), (show tripMask 3 2=false by decide), (show tripMask 3 3=true by decide), (show tripMask 3 4=true by decide), (show tripMask 3 5=true by decide), (show tripMask 3 6=false by decide), (show tripMask 3 7=false by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (4:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (4:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 4 0=false by decide), (show tripMask 4 1=false by decide), (show tripMask 4 2=false by decide), (show tripMask 4 3=false by decide), (show tripMask 4 4=true by decide), (show tripMask 4 5=true by decide), (show tripMask 4 6=true by decide), (show tripMask 4 7=false by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (5:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (5:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 5 0=false by decide), (show tripMask 5 1=false by decide), (show tripMask 5 2=false by decide), (show tripMask 5 3=false by decide), (show tripMask 5 4=false by decide), (show tripMask 5 5=true by decide), (show tripMask 5 6=true by decide), (show tripMask 5 7=true by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (6:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (6:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 6 0=true by decide), (show tripMask 6 1=false by decide), (show tripMask 6 2=false by decide), (show tripMask 6 3=false by decide), (show tripMask 6 4=false by decide), (show tripMask 6 5=false by decide), (show tripMask 6 6=true by decide), (show tripMask 6 7=true by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
   · change (∑j:Fin 8,if tripMask (7:Fin 8) j then fibres f (some j)else 0)=tri (fun k=>fibres f (some k)) (7:Fin 8)
     rw[eightSum]
     simp only [(show tripMask 7 0=true by decide), (show tripMask 7 1=true by decide), (show tripMask 7 2=false by decide), (show tripMask 7 3=false by decide), (show tripMask 7 4=false by decide), (show tripMask 7 5=false by decide), (show tripMask 7 6=false by decide), (show tripMask 7 7=true by decide),Bool.false_eq_true,if_false,if_true,tri,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] <;> ring
 rwa[eq]at w

end ErdosWagner28

end

section
/-! An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace WagnerMoment28
open Finset
variable {n:ℕ}
abbrev Vec (n:ℕ):=Fin n→ℤ
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
def lval (a:Vec n)(w:Fin n→ℚ):ℚ:=∑i,(a i:ℚ)*w i
def qval (A:Mat n)(w:Fin n→ℚ):ℚ:=∑i,∑j,(A i j:ℚ)*w i*w j
def out (a b:Vec n):Mat n:=fun i j=>a i*b j
def sym (a b:Vec n):Mat n:=fun i j=>a i*b j+a j*b i
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem valAdd (A B:Mat n)(w:Fin n→ℚ):
 qval (fun i j=>A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℚ):
 qval (fun i j=>a*A i j) w=(a:ℚ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem valOut (a b:Vec n)(w:Fin n→ℚ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem valSym (a b:Vec n)(w:Fin n→ℚ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=>out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem valMono (A B:Mat n)(w:Fin n→ℚ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)

def series (xs:List (ℕ×Mat n)):Mat n:=fun i j=>(xs.map (fun z=>(z.1:ℤ)*z.2 i j)).sum
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem seriesPos(w:Fin n→ℚ)(xs:List (ℕ×Mat n))(h:∀z∈xs,0≤ qval z.2 w):0≤ qval (series xs) w:=by
 induction xs with
 | nil =>simp[series,qval]
 | cons x xs ih =>
   have add:series (x::xs)=fun i j=>(x.1:ℤ)*x.2 i j+series xs i j:=by rfl
   rw[add,valAdd,valScale]
   exact add_nonneg (mul_nonneg (by positivity) (h x (by simp))) (ih (fun z hz=>h z (by simp[hz])))
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem ruleOut(w:Fin n→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)(xs:List (ℕ×Mat n))
 (h:∀z∈xs,0≤ qval z.2 w)(cert:∀i j,series xs i j≤ -1):False:=by
 have pos:=seriesPos w xs h
 have lo:=valMono (series xs) (fun _ _=> -1) w cert nn
 have minus:qval (fun _ _=> -1) w= -(∑i,w i)^2:=by
   unfold qval
   simp only[Int.cast_neg,Int.cast_one,neg_mul,sum_neg_distrib,←mul_sum,←sum_mul]
   ring
 rw[minus,sw] at lo
 linarith
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem atomPositive(a b:Vec n)(w:Fin n→ℚ)(ha:0≤ lval a w)(hb:0≤ lval b w):0≤ qval (sym a b) w:=by rw[valSym];positivity
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squarePositive(a:Vec n)(w:Fin n→ℚ):0≤ qval (sym a a) w:=by rw[valSym];nlinarith only[sq_nonneg (lval a w)]
end WagnerMoment28


end

section
namespace ErdosWagnerRich28
open WagnerMoment28 Finset
def f0 : Vec 8 := ![1, 0, 0, 0, 0, 0, 0, 0]
def f1 : Vec 8 := ![-1, -1, 1, 1, 1, 1, -1, -1]
def f2 : Vec 8 := ![0, 0, 0, 0, 0, 0, 1, 0]
def f3 : Vec 8 := ![-1, 1, 1, 1, 1, -1, -1, -1]
def f4 : Vec 8 := ![-179, -179, -179, 121, 121, 121, 121, 121]
def f5 : Vec 8 := ![121, 121, -179, -179, -179, 121, 121, 121]
def f6 : Vec 8 := ![121, -179, -179, -179, 121, 121, 121, 121]
def f7 : Vec 8 := ![121, 121, 121, -179, -179, -179, 121, 121]
def f8 : Vec 8 := ![-179, -179, 121, 121, 121, 121, 121, -179]
def f9 : Vec 8 := ![121, 121, 121, 121, -179, -179, -179, 121]
def f10 : Vec 8 := ![121, 121, 121, 121, 121, -179, -179, -179]
def f11 : Vec 8 := ![-179, 121, 121, 121, 121, 121, -179, -179]
def f12 : Vec 8 := ![1, -1, -1, -1, -1, 1, 1, 1]
def f13 : Vec 8 := ![-3, -3, -3, -3, 197, -3, -3, -3]
def f14 : Vec 8 := ![-1, -1, -1, -1, -1, -1, -1, 199]
def f15 : Vec 8 := ![-1, -1, -1, 1, 1, 1, 1, -1]
def f16 : Vec 8 := ![-17, 183, -17, -17, -17, -17, -17, -17]
def f17 : Vec 8 := ![3, 3, 3, 3, -197, 3, 3, 3]
def f18 : Vec 8 := ![-1, -1, -1, -1, 99, -1, -1, -1]
def f19 : Vec 8 := ![0, 1, 0, 0, 0, 0, 0, 0]
def f20 : Vec 8 := ![17, -183, 17, 17, 17, 17, 17, 17]
def f21 : Vec 8 := ![1, 1, 1, 1, -1, -1, -1, -1]
def f22 : Vec 8 := ![14, -19, -2, 10, 6, -8, -8, -20]
def f23 : Vec 8 := ![14, 7, -16, 12, -2, -1, -20, 7]
def f24 : Vec 8 := ![20, -13, -11, -1, 9, 4, -11, -14]
def f25 : Vec 8 := ![-16, -11, 20, 0, 8, -8, 15, -10]
def f26 : Vec 8 := ![20, 4, -16, 19, -3, -13, -18, 1]
def f27 : Vec 8 := ![4, -19, 10, -11, 12, 1, 8, -20]
def f28 : Vec 8 := ![4, -17, 1, 3, 15, 3, -4, -20]
def f29 : Vec 8 := ![-17, -17, -17, -17, -17, -17, 83, -17]
def f30 : Vec 8 := ![17, 17, 17, 17, 17, 17, -83, 17]
def f31 : Vec 8 := ![-20, 13, 10, -3, 3, -2, 13, 13]
def f32 : Vec 8 := ![-3, 2, -17, 20, -20, 1, -10, 14]
def f33 : Vec 8 := ![13, -12, 7, 0, 20, -10, -1, -20]
def f34 : Vec 8 := ![0, 0, 0, 0, 1, 0, 0, 0]
def f35 : Vec 8 := ![1, 1, 1, 1, -99, 1, 1, 1]
def f36 : Vec 8 := ![-1, 19, -1, -1, -1, -1, -1, -1]
def f37 : Vec 8 := ![1, -19, 1, 1, 1, 1, 1, 1]
def f38 : Vec 8 := ![1, 1, 1, 1, 1, 1, 1, -199]
def f39 : Vec 8 := ![0, 0, 0, 0, 0, 1, 0, 0]
def f40 : Vec 8 := ![0, 0, 0, 0, 0, 0, 0, 1]
def p0 : Mat 8 := ![![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, -539, -39, -39, -39, -39], ![-39, -39, -39, -539, -39, -39, -39, -39], ![461, -539, -539, -1039, 461, 461, 461, 461], ![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39]]
def p1 : Mat 8 := ![![-39, -39, -39, -39, 461, 461, -39, -39], ![-39, -39, -39, -39, 461, 461, -39, -39], ![-39, -39, -39, -39, 461, 461, -39, -39], ![-39, -39, -39, -39, 461, 461, -39, -39], ![461, 461, 461, 461, -1039, -1039, -539, 461], ![461, 461, 461, 461, -1039, -1039, -539, -539], ![-39, -39, -39, -39, -539, -539, -39, -39], ![-39, -39, -39, -39, 461, -539, -39, -39]]
def p2 : Mat 8 := ![![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, -539, 461], ![-39, -39, -39, -39, -39, -39, -539, -539], ![461, 461, 461, 461, -539, -539, -1039, -1039], ![461, 461, 461, 461, 461, -539, -1039, -1039]]
def p3 : Mat 8 := ![![-39, 461, -39, -39, -39, -39, -39, -39], ![461, -1039, -539, -539, 461, 461, 461, 461], ![-39, -539, -39, -39, -39, -39, -39, -39], ![-39, -539, -39, -39, -39, -39, -39, -39], ![-39, 461, -39, -39, -39, -39, -39, -39], ![-39, 461, -39, -39, -39, -39, -39, -39], ![-39, 461, -39, -39, -39, -39, -39, -39], ![-39, 461, -39, -39, -39, -39, -39, -39]]
def p4 : Mat 8 := ![![-39, -39, -39, -39, 461, -39, -39, -39], ![-39, -39, -39, -39, 461, -39, -39, -39], ![-39, -39, -39, -39, -539, -39, -39, -39], ![-39, -39, -39, -39, -539, -39, -39, -39], ![461, 461, -539, -539, -1039, 461, 461, 461], ![-39, -39, -39, -39, 461, -39, -39, -39], ![-39, -39, -39, -39, 461, -39, -39, -39], ![-39, -39, -39, -39, 461, -39, -39, -39]]
def p5 : Mat 8 := ![![-39, -39, 461, -39, -39, -39, -39, -39], ![-39, -39, 461, -39, -39, -39, -39, -39], ![461, 461, -1039, -539, -539, 461, 461, 461], ![-39, -39, -539, -39, -39, -39, -39, -39], ![-39, -39, -539, -39, -39, -39, -39, -39], ![-39, -39, 461, -39, -39, -39, -39, -39], ![-39, -39, 461, -39, -39, -39, -39, -39], ![-39, -39, 461, -39, -39, -39, -39, -39]]
def p6 : Mat 8 := ![![-39, -39, -39, -39, -39, 461, -39, -39], ![-39, -39, -39, -39, -39, 461, -39, -39], ![-39, -39, -39, -39, -39, 461, -39, -39], ![-39, -39, -39, -39, -39, -539, -39, -39], ![-39, -39, -39, -39, -39, -539, -39, -39], ![461, 461, 461, -539, -539, -1039, 461, 461], ![-39, -39, -39, -39, -39, 461, -39, -39], ![-39, -39, -39, -39, -39, 461, -39, -39]]
def p7 : Mat 8 := ![![-1039, -1039, 461, 461, 461, 461, -539, -539], ![-1039, -1039, 461, 461, 461, 461, 461, -539], ![461, 461, -39, -39, -39, -39, -39, -39], ![461, 461, -39, -39, -39, -39, -39, -39], ![461, 461, -39, -39, -39, -39, -39, -39], ![461, 461, -39, -39, -39, -39, -39, -39], ![-539, 461, -39, -39, -39, -39, -39, -39], ![-539, -539, -39, -39, -39, -39, -39, -39]]
def p8 : Mat 8 := ![![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39], ![461, 461, 461, -1039, -539, -539, 461, 461], ![-39, -39, -39, -539, -39, -39, -39, -39], ![-39, -39, -39, -539, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39], ![-39, -39, -39, 461, -39, -39, -39, -39]]
def p9 : Mat 8 := ![![-1039, -539, -539, 461, 461, 461, 461, -1039], ![-539, -39, -39, -39, -39, -39, -39, -539], ![-539, -39, -39, -39, -39, -39, -39, 461], ![461, -39, -39, -39, -39, -39, -39, 461], ![461, -39, -39, -39, -39, -39, -39, 461], ![461, -39, -39, -39, -39, -39, -39, 461], ![461, -39, -39, -39, -39, -39, -39, 461], ![-1039, -539, 461, 461, 461, 461, 461, -1039]]
def p10 : Mat 8 := ![![-39, -539, -539, -39, -39, -39, -39, -39], ![-539, -1039, -1039, 461, 461, 461, 461, -539], ![-539, -1039, -1039, 461, 461, 461, 461, 461], ![-39, 461, 461, -39, -39, -39, -39, -39], ![-39, 461, 461, -39, -39, -39, -39, -39], ![-39, 461, 461, -39, -39, -39, -39, -39], ![-39, 461, 461, -39, -39, -39, -39, -39], ![-39, -539, 461, -39, -39, -39, -39, -39]]
def p11 : Mat 8 := ![![-39, 461, 461, -39, -39, -39, -39, -39], ![461, -1039, -1039, -539, 461, 461, 461, 461], ![461, -1039, -1039, -539, -539, 461, 461, 461], ![-39, -539, -539, -39, -39, -39, -39, -39], ![-39, 461, -539, -39, -39, -39, -39, -39], ![-39, 461, 461, -39, -39, -39, -39, -39], ![-39, 461, 461, -39, -39, -39, -39, -39], ![-39, 461, 461, -39, -39, -39, -39, -39]]
def p12 : Mat 8 := ![![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, 999], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, 999, -1, -1, -1]]
def p13 : Mat 8 := ![![-39, -39, -39, 461, 461, -39, -39, -39], ![-39, -39, -39, -539, 461, -39, -39, -39], ![-39, -39, -39, -539, -539, -39, -39, -39], ![461, -539, -539, -1039, -1039, 461, 461, 461], ![461, 461, -539, -1039, -1039, 461, 461, 461], ![-39, -39, -39, 461, 461, -39, -39, -39], ![-39, -39, -39, 461, 461, -39, -39, -39], ![-39, -39, -39, 461, 461, -39, -39, -39]]
def p14 : Mat 8 := ![![-39, -39, -39, -39, -39, -39, -539, -539], ![-39, -39, -39, -39, -39, -39, 461, -539], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-39, -39, -39, -39, -39, -39, 461, 461], ![-539, 461, 461, 461, 461, 461, -1039, -1039], ![-539, -539, 461, 461, 461, 461, -1039, -1039]]
def p15 : Mat 8 := ![![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, 999, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, 999, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, -1, -1, -1]]
def p16 : Mat 8 := ![![-1039, -539, -539, 461, 461, 461, 461, 461], ![-539, -39, -39, -39, -39, -39, -39, -39], ![-539, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39]]
def p17 : Mat 8 := ![![-1039, 461, 461, 461, 461, 461, -539, -539], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![461, -39, -39, -39, -39, -39, -39, -39], ![-539, -39, -39, -39, -39, -39, -39, -39], ![-539, -39, -39, -39, -39, -39, -39, -39]]
end ErdosWagnerRich28

end

section
namespace ErdosWagnerRich28
open WagnerMoment28 Finset
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m0cell0 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf0:0≤ lval f0 w)(hf1:0≤ lval f1 w)(hf2:0≤ lval f2 w)(hf3:0≤ lval f3 w)(hf4:0≤ lval f4 w)(hf5:0≤ lval f5 w)(hf6:0≤ lval f6 w)(hf7:0≤ lval f7 w)(hf8:0≤ lval f8 w)(hf9:0≤ lval f9 w)(hf10:0≤ lval f10 w)(hf11:0≤ lval f11 w)(hp0:0≤ qval p0 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp3:0≤ qval p3 w)(hp4:0≤ qval p4 w)(hp5:0≤ qval p5 w)(hp6:0≤ qval p6 w)(hp7:0≤ qval p7 w)(hp8:0≤ qval p8 w)(hp9:0≤ qval p9 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(688319340, sym f0 f1), (688319340, sym f2 f3), (19240, sym f4 f4), (41264, sym f4 f5), (25968, sym f6 f6), (21344, sym f6 f7), (27808, sym f6 f8), (2018398, sym f6 f1), (29912, sym f5 f5), (49152, sym f5 f9), (25968, sym f7 f7), (41264, sym f7 f10), (25968, sym f9 f9), (19240, sym f10 f10), (2294398, sym f10 f1), (15296, sym f11 f11), (19240, sym f8 f8), (2294398, sym f8 f3), (960480, p0), (3713756, p1), (3463196, p2), (3713756, p3), (4423676, p4), (3713756, p5), (3713756, p6), (709920, p7), (960480, p8), (4068716, p9), (3108238, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f0 f1 w hf0 hf1
   · exact atomPositive f2 f3 w hf2 hf3
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f5 w hf4 hf5
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f7 w hf6 hf7
   · exact atomPositive f6 f8 w hf6 hf8
   · exact atomPositive f6 f1 w hf6 hf1
   · exact atomPositive f5 f5 w hf5 hf5
   · exact atomPositive f5 f9 w hf5 hf9
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f7 f10 w hf7 hf10
   · exact atomPositive f9 f9 w hf9 hf9
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f10 f1 w hf10 hf1
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f8 f8 w hf8 hf8
   · exact atomPositive f8 f3 w hf8 hf3
   · exact hp0
   · exact hp1
   · exact hp2
   · exact hp3
   · exact hp4
   · exact hp5
   · exact hp6
   · exact hp7
   · exact hp8
   · exact hp9
   · exact hp10
 · decide +kernel

end ErdosWagnerRich28

end

section
namespace ErdosWagnerRich28
open WagnerMoment28 Finset
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell0 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf4:0≤ lval f4 w)(hf6:0≤ lval f6 w)(hf7:0≤ lval f7 w)(hf12:0≤ lval f12 w)(hf11:0≤ lval f11 w)(hf13:0≤ lval f13 w)(hf5:0≤ lval f5 w)(hf14:0≤ lval f14 w)(hf10:0≤ lval f10 w)(hf1:0≤ lval f1 w)(hf9:0≤ lval f9 w)(hf8:0≤ lval f8 w)(hf15:0≤ lval f15 w)(hf16:0≤ lval f16 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp11:0≤ qval p11 w)(hp6:0≤ qval p6 w)(hp7:0≤ qval p7 w)(hp9:0≤ qval p9 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(5269121, sym f4 f4), (5784311, sym f4 f6), (205416, sym f4 f7), (517213896, sym f4 f12), (9497726, sym f6 f6), (10134730, sym f6 f11), (1075061, sym f6 f13), (16603333, sym f5 f14), (2707642, sym f5 f13), (9597285, sym f7 f7), (9862609, sym f7 f10), (8754865, sym f7 f11), (15878619, sym f7 f1), (8676466, sym f7 f13), (5534444, sym f9 f9), (716707, sym f10 f10), (8676466, sym f10 f13), (9497726, sym f11 f11), (317572, sym f11 f14), (8118945, sym f11 f13), (15878619, sym f8 f1), (15998726, sym f8 f13), (1056582639, sym f12 f13), (2381792812, sym f1 f15), (20296549, sym f14 f16), (1417399000, p1), (538724518, p2), (797465026, p11), (921086046, p6), (9527172, p7), (498099984, p9), (1319489096, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f6 w hf4 hf6
   · exact atomPositive f4 f7 w hf4 hf7
   · exact atomPositive f4 f12 w hf4 hf12
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f11 w hf6 hf11
   · exact atomPositive f6 f13 w hf6 hf13
   · exact atomPositive f5 f14 w hf5 hf14
   · exact atomPositive f5 f13 w hf5 hf13
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f7 f10 w hf7 hf10
   · exact atomPositive f7 f11 w hf7 hf11
   · exact atomPositive f7 f1 w hf7 hf1
   · exact atomPositive f7 f13 w hf7 hf13
   · exact atomPositive f9 f9 w hf9 hf9
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f10 f13 w hf10 hf13
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f14 w hf11 hf14
   · exact atomPositive f11 f13 w hf11 hf13
   · exact atomPositive f8 f1 w hf8 hf1
   · exact atomPositive f8 f13 w hf8 hf13
   · exact atomPositive f12 f13 w hf12 hf13
   · exact atomPositive f1 f15 w hf1 hf15
   · exact atomPositive f14 f16 w hf14 hf16
   · exact hp1
   · exact hp2
   · exact hp11
   · exact hp6
   · exact hp7
   · exact hp9
   · exact hp10
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell1 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf4:0≤ lval f4 w)(hf6:0≤ lval f6 w)(hf17:0≤ lval f17 w)(hf11:0≤ lval f11 w)(hf7:0≤ lval f7 w)(hf1:0≤ lval f1 w)(hf18:0≤ lval f18 w)(hf9:0≤ lval f9 w)(hf10:0≤ lval f10 w)(hf14:0≤ lval f14 w)(hf8:0≤ lval f8 w)(hf15:0≤ lval f15 w)(hf16:0≤ lval f16 w)(hp12:0≤ qval p12 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp11:0≤ qval p11 w)(hp13:0≤ qval p13 w)(hp6:0≤ qval p6 w)(hp14:0≤ qval p14 w)(hp7:0≤ qval p7 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(311493, sym f4 f4), (639401, sym f4 f6), (656504, sym f4 f17), (345469, sym f6 f6), (88783, sym f6 f11), (311493, sym f7 f7), (550618, sym f7 f11), (1428144, sym f7 f1), (605196, sym f7 f18), (134409, sym f9 f17), (107167, sym f10 f10), (134409, sym f10 f17), (327909, sym f11 f11), (28563, sym f11 f14), (1428144, sym f8 f1), (1418374, sym f8 f18), (214221630, sym f1 f15), (58214059, sym f1 f18), (1395809, sym f14 f16), (7274890, sym f14 f17), (264775158, p12), (39156818, p1), (37679410, p2), (52613546, p11), (1580484, p13), (6513064, p6), (620522, p14), (856886, p7), (56068716, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f6 w hf4 hf6
   · exact atomPositive f4 f17 w hf4 hf17
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f11 w hf6 hf11
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f7 f11 w hf7 hf11
   · exact atomPositive f7 f1 w hf7 hf1
   · exact atomPositive f7 f18 w hf7 hf18
   · exact atomPositive f9 f17 w hf9 hf17
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f10 f17 w hf10 hf17
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f14 w hf11 hf14
   · exact atomPositive f8 f1 w hf8 hf1
   · exact atomPositive f8 f18 w hf8 hf18
   · exact atomPositive f1 f15 w hf1 hf15
   · exact atomPositive f1 f18 w hf1 hf18
   · exact atomPositive f14 f16 w hf14 hf16
   · exact atomPositive f14 f17 w hf14 hf17
   · exact hp12
   · exact hp1
   · exact hp2
   · exact hp11
   · exact hp13
   · exact hp6
   · exact hp14
   · exact hp7
   · exact hp10
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell2 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf19:0≤ lval f19 w)(hf11:0≤ lval f11 w)(hf14:0≤ lval f14 w)(hf20:0≤ lval f20 w)(hf4:0≤ lval f4 w)(hf6:0≤ lval f6 w)(hf5:0≤ lval f5 w)(hf7:0≤ lval f7 w)(hf15:0≤ lval f15 w)(hf13:0≤ lval f13 w)(hf9:0≤ lval f9 w)(hf10:0≤ lval f10 w)(hf21:0≤ lval f21 w)(hp15:0≤ qval p15 w)(hp16:0≤ qval p16 w)(hp2:0≤ qval p2 w)(hp17:0≤ qval p17 w)(hp11:0≤ qval p11 w)(hp13:0≤ qval p13 w)(hp14:0≤ qval p14 w):False:=by
 let xs:List (ℕ×Mat 8):=[(1936742762, sym f19 f11), (40641694308, sym f19 f14), (81751798060, sym f19 f20), (323880625, sym f4 f4), (439972356, sym f4 f6), (412077517, sym f4 f5), (643834370, sym f4 f7), (717779222, sym f4 f11), (31020170136, sym f4 f15), (715132908, sym f4 f20), (2535187880, sym f6 f15), (57991357, sym f5 f14), (227463598, sym f7 f11), (1687678900, sym f7 f13), (16175430, sym f9 f11), (931182383, sym f10 f11), (575987717, sym f11 f11), (201958624, sym f11 f13), (23384289233, sym f21 f13), (32075400028, sym f15 f14), (158113147160, sym f15 f13), (2030187554, sym f20 f13), (15262053090, p15), (4174823272, p16), (82039635448, p2), (10480818258, p17), (77009266676, p11), (6712103338, p13), (40349961918, p14), (8942868542, sym f22 f22), (785893091, sym f23 f23), (27413041468, sym f24 f24), (2410467356, sym f25 f25), (2203917365, sym f26 f26), (4065212976, sym f27 f27), (20443243224, sym f28 f28)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f19 f11 w hf19 hf11
   · exact atomPositive f19 f14 w hf19 hf14
   · exact atomPositive f19 f20 w hf19 hf20
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f6 w hf4 hf6
   · exact atomPositive f4 f5 w hf4 hf5
   · exact atomPositive f4 f7 w hf4 hf7
   · exact atomPositive f4 f11 w hf4 hf11
   · exact atomPositive f4 f15 w hf4 hf15
   · exact atomPositive f4 f20 w hf4 hf20
   · exact atomPositive f6 f15 w hf6 hf15
   · exact atomPositive f5 f14 w hf5 hf14
   · exact atomPositive f7 f11 w hf7 hf11
   · exact atomPositive f7 f13 w hf7 hf13
   · exact atomPositive f9 f11 w hf9 hf11
   · exact atomPositive f10 f11 w hf10 hf11
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f13 w hf11 hf13
   · exact atomPositive f21 f13 w hf21 hf13
   · exact atomPositive f15 f14 w hf15 hf14
   · exact atomPositive f15 f13 w hf15 hf13
   · exact atomPositive f20 f13 w hf20 hf13
   · exact hp15
   · exact hp16
   · exact hp2
   · exact hp17
   · exact hp11
   · exact hp13
   · exact hp14
   · exact squarePositive f22 w
   · exact squarePositive f23 w
   · exact squarePositive f24 w
   · exact squarePositive f25 w
   · exact squarePositive f26 w
   · exact squarePositive f27 w
   · exact squarePositive f28 w
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell3 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf19:0≤ lval f19 w)(hf4:0≤ lval f4 w)(hf7:0≤ lval f7 w)(hf17:0≤ lval f17 w)(hf5:0≤ lval f5 w)(hf9:0≤ lval f9 w)(hf29:0≤ lval f29 w)(hf6:0≤ lval f6 w)(hf11:0≤ lval f11 w)(hf10:0≤ lval f10 w)(hf18:0≤ lval f18 w)(hf20:0≤ lval f20 w)(hp15:0≤ qval p15 w)(hp12:0≤ qval p12 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp17:0≤ qval p17 w)(hp11:0≤ qval p11 w)(hp13:0≤ qval p13 w)(hp14:0≤ qval p14 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(85297226, sym f19 f4), (306297698, sym f19 f7), (829093464, sym f19 f17), (295150, sym f4 f4), (900095, sym f4 f5), (264141, sym f4 f7), (326158, sym f4 f9), (12044006, sym f4 f17), (978475, sym f4 f29), (847853, sym f6 f6), (147064, sym f6 f11), (163427, sym f5 f7), (295150, sym f7 f7), (12533243, sym f7 f17), (569066, sym f10 f10), (563111, sym f11 f11), (4645923, sym f11 f18), (90608071, sym f18 f29), (5329887, sym f20 f29), (26441010, p15), (751994608, p12), (76306738, p1), (77779368, p2), (25589168, p17), (88161782, p11), (51215902, p13), (77243470, p14), (29354262, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f19 f4 w hf19 hf4
   · exact atomPositive f19 f7 w hf19 hf7
   · exact atomPositive f19 f17 w hf19 hf17
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f5 w hf4 hf5
   · exact atomPositive f4 f7 w hf4 hf7
   · exact atomPositive f4 f9 w hf4 hf9
   · exact atomPositive f4 f17 w hf4 hf17
   · exact atomPositive f4 f29 w hf4 hf29
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f11 w hf6 hf11
   · exact atomPositive f5 f7 w hf5 hf7
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f7 f17 w hf7 hf17
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f18 w hf11 hf18
   · exact atomPositive f18 f29 w hf18 hf29
   · exact atomPositive f20 f29 w hf20 hf29
   · exact hp15
   · exact hp12
   · exact hp1
   · exact hp2
   · exact hp17
   · exact hp11
   · exact hp13
   · exact hp14
   · exact hp10
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell4 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf19:0≤ lval f19 w)(hf20:0≤ lval f20 w)(hf17:0≤ lval f17 w)(hf30:0≤ lval f30 w)(hf4:0≤ lval f4 w)(hf6:0≤ lval f6 w)(hf5:0≤ lval f5 w)(hf7:0≤ lval f7 w)(hf15:0≤ lval f15 w)(hf10:0≤ lval f10 w)(hf18:0≤ lval f18 w)(hf11:0≤ lval f11 w)(hp15:0≤ qval p15 w)(hp2:0≤ qval p2 w)(hp11:0≤ qval p11 w)(hp13:0≤ qval p13 w)(hp14:0≤ qval p14 w)(hp7:0≤ qval p7 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(7970638024, sym f19 f20), (713873638500, sym f19 f17), (1242960802854, sym f19 f30), (472818475, sym f4 f4), (1432189169, sym f4 f6), (573963963, sym f4 f5), (946755548, sym f4 f7), (115365467308, sym f4 f15), (1434383316, sym f4 f17), (424662199, sym f6 f6), (893061756, sym f5 f7), (79791053, sym f5 f20), (1443379950, sym f5 f17), (489810111, sym f7 f10), (3352137177, sym f7 f18), (1497844, sym f10 f10), (1843403830, sym f10 f11), (28137919, sym f10 f30), (619368032, sym f11 f11), (957280224, sym f11 f20), (921903651, sym f11 f17), (56275838, sym f11 f30), (689379011963, sym f15 f18), (130841322679, sym f15 f30), (11524024874, sym f18 f20), (4387026020, sym f18 f17), (295104051430, p15), (205406807646, p2), (172392634124, p11), (49246175692, p13), (85731060424, p14), (16908562530, p7), (69772298574, p10), (100324624754, sym f31 f31), (17586199285, sym f32 f32), (44428292930, sym f33 f33)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f19 f20 w hf19 hf20
   · exact atomPositive f19 f17 w hf19 hf17
   · exact atomPositive f19 f30 w hf19 hf30
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f6 w hf4 hf6
   · exact atomPositive f4 f5 w hf4 hf5
   · exact atomPositive f4 f7 w hf4 hf7
   · exact atomPositive f4 f15 w hf4 hf15
   · exact atomPositive f4 f17 w hf4 hf17
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f5 f7 w hf5 hf7
   · exact atomPositive f5 f20 w hf5 hf20
   · exact atomPositive f5 f17 w hf5 hf17
   · exact atomPositive f7 f10 w hf7 hf10
   · exact atomPositive f7 f18 w hf7 hf18
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f10 f11 w hf10 hf11
   · exact atomPositive f10 f30 w hf10 hf30
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f20 w hf11 hf20
   · exact atomPositive f11 f17 w hf11 hf17
   · exact atomPositive f11 f30 w hf11 hf30
   · exact atomPositive f15 f18 w hf15 hf18
   · exact atomPositive f15 f30 w hf15 hf30
   · exact atomPositive f18 f20 w hf18 hf20
   · exact atomPositive f18 f17 w hf18 hf17
   · exact hp15
   · exact hp2
   · exact hp11
   · exact hp13
   · exact hp14
   · exact hp7
   · exact hp10
   · exact squarePositive f31 w
   · exact squarePositive f32 w
   · exact squarePositive f33 w
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell5 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf34:0≤ lval f34 w)(hf7:0≤ lval f7 w)(hf4:0≤ lval f4 w)(hf6:0≤ lval f6 w)(hf10:0≤ lval f10 w)(hf11:0≤ lval f11 w)(hf9:0≤ lval f9 w)(hf35:0≤ lval f35 w)(hf36:0≤ lval f36 w)(hf8:0≤ lval f8 w)(hf1:0≤ lval f1 w)(hf14:0≤ lval f14 w)(hp15:0≤ qval p15 w)(hp12:0≤ qval p12 w)(hp0:0≤ qval p0 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp11:0≤ qval p11 w)(hp13:0≤ qval p13 w)(hp14:0≤ qval p14 w)(hp8:0≤ qval p8 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(300281642, sym f34 f7), (585144, sym f4 f4), (109130, sym f4 f6), (863651, sym f4 f10), (394304, sym f6 f6), (465624, sym f6 f11), (278507, sym f7 f7), (207395, sym f9 f10), (622186, sym f9 f35), (18302169, sym f9 f36), (535523, sym f10 f10), (207395, sym f10 f8), (151912411, sym f10 f1), (744130, sym f11 f11), (35432, sym f11 f35), (28975397, sym f14 f35), (2455422, sym f14 f36), (2455422, sym f35 f36), (5973798, p15), (551020680, p12), (30131608, p0), (24021356, p1), (23131462, p2), (60552998, p11), (48197060, p13), (92037340, p14), (50131196, p8), (27597360, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f34 f7 w hf34 hf7
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f6 w hf4 hf6
   · exact atomPositive f4 f10 w hf4 hf10
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f11 w hf6 hf11
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f9 f10 w hf9 hf10
   · exact atomPositive f9 f35 w hf9 hf35
   · exact atomPositive f9 f36 w hf9 hf36
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f10 f8 w hf10 hf8
   · exact atomPositive f10 f1 w hf10 hf1
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f35 w hf11 hf35
   · exact atomPositive f14 f35 w hf14 hf35
   · exact atomPositive f14 f36 w hf14 hf36
   · exact atomPositive f35 f36 w hf35 hf36
   · exact hp15
   · exact hp12
   · exact hp0
   · exact hp1
   · exact hp2
   · exact hp11
   · exact hp13
   · exact hp14
   · exact hp8
   · exact hp10
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell6 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf19:0≤ lval f19 w)(hf35:0≤ lval f35 w)(hf34:0≤ lval f34 w)(hf7:0≤ lval f7 w)(hf37:0≤ lval f37 w)(hf4:0≤ lval f4 w)(hf6:0≤ lval f6 w)(hf5:0≤ lval f5 w)(hf11:0≤ lval f11 w)(hf10:0≤ lval f10 w)(hf15:0≤ lval f15 w)(hf14:0≤ lval f14 w)(hp15:0≤ qval p15 w)(hp12:0≤ qval p12 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp11:0≤ qval p11 w)(hp13:0≤ qval p13 w)(hp14:0≤ qval p14 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(6775653924, sym f19 f35), (105633802, sym f34 f7), (7620724346, sym f34 f37), (352113, sym f4 f4), (352113, sym f4 f6), (352113, sym f4 f7), (226358, sym f6 f6), (10563380, sym f6 f37), (1358149, sym f5 f35), (352113, sym f7 f7), (352113, sym f7 f11), (10563380, sym f7 f37), (226358, sym f10 f10), (352113, sym f10 f11), (1358149, sym f10 f35), (10563380, sym f10 f37), (352113, sym f11 f11), (10563380, sym f11 f37), (1584507042, sym f15 f37), (15845070, sym f14 f35), (861670020, p15), (244466800, p12), (20372234, p1), (52062374, p2), (52062374, p11), (20372234, p13), (31690140, p14), (31690140, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f19 f35 w hf19 hf35
   · exact atomPositive f34 f7 w hf34 hf7
   · exact atomPositive f34 f37 w hf34 hf37
   · exact atomPositive f4 f4 w hf4 hf4
   · exact atomPositive f4 f6 w hf4 hf6
   · exact atomPositive f4 f7 w hf4 hf7
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f37 w hf6 hf37
   · exact atomPositive f5 f35 w hf5 hf35
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f7 f11 w hf7 hf11
   · exact atomPositive f7 f37 w hf7 hf37
   · exact atomPositive f10 f10 w hf10 hf10
   · exact atomPositive f10 f11 w hf10 hf11
   · exact atomPositive f10 f35 w hf10 hf35
   · exact atomPositive f10 f37 w hf10 hf37
   · exact atomPositive f11 f11 w hf11 hf11
   · exact atomPositive f11 f37 w hf11 hf37
   · exact atomPositive f15 f37 w hf15 hf37
   · exact atomPositive f14 f35 w hf14 hf35
   · exact hp15
   · exact hp12
   · exact hp1
   · exact hp2
   · exact hp11
   · exact hp13
   · exact hp14
   · exact hp10
 · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem m2cell7 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)
 (hf0:0≤ lval f0 w)(hf38:0≤ lval f38 w)(hf34:0≤ lval f34 w)(hf11:0≤ lval f11 w)(hf39:0≤ lval f39 w)(hf4:0≤ lval f4 w)(hf2:0≤ lval f2 w)(hf40:0≤ lval f40 w)(hf7:0≤ lval f7 w)(hf6:0≤ lval f6 w)(hf12:0≤ lval f12 w)(hf5:0≤ lval f5 w)(hf9:0≤ lval f9 w)(hf10:0≤ lval f10 w)(hf21:0≤ lval f21 w)(hf1:0≤ lval f1 w)(hp12:0≤ qval p12 w)(hp16:0≤ qval p16 w)(hp1:0≤ qval p1 w)(hp2:0≤ qval p2 w)(hp11:0≤ qval p11 w)(hp6:0≤ qval p6 w)(hp9:0≤ qval p9 w)(hp10:0≤ qval p10 w):False:=by
 let xs:List (ℕ×Mat 8):=[(11737116, sym f0 f38), (202364, sym f34 f11), (1296915048, sym f34 f38), (13326086, sym f39 f4), (13528450, sym f39 f11), (8426524, sym f2 f4), (8426524, sym f40 f4), (55370, sym f4 f7), (7163, sym f6 f6), (13651, sym f6 f11), (6663043, sym f6 f12), (44420, sym f5 f9), (90622, sym f7 f7), (97785, sym f7 f10), (44420, sym f7 f11), (9169, sym f9 f9), (6212281, sym f9 f21), (6663043, sym f10 f1), (22999, sym f10 f38), (6488, sym f11 f11), (255655640, p12), (2347424, p16), (5197238, p1), (3907902, p2), (3997826, p11), (8800634, p6), (825202, p9), (3172624, p10)]
 apply ruleOut w nn sw xs
 · intro z hz
   simp only[xs,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact atomPositive f0 f38 w hf0 hf38
   · exact atomPositive f34 f11 w hf34 hf11
   · exact atomPositive f34 f38 w hf34 hf38
   · exact atomPositive f39 f4 w hf39 hf4
   · exact atomPositive f39 f11 w hf39 hf11
   · exact atomPositive f2 f4 w hf2 hf4
   · exact atomPositive f40 f4 w hf40 hf4
   · exact atomPositive f4 f7 w hf4 hf7
   · exact atomPositive f6 f6 w hf6 hf6
   · exact atomPositive f6 f11 w hf6 hf11
   · exact atomPositive f6 f12 w hf6 hf12
   · exact atomPositive f5 f9 w hf5 hf9
   · exact atomPositive f7 f7 w hf7 hf7
   · exact atomPositive f7 f10 w hf7 hf10
   · exact atomPositive f7 f11 w hf7 hf11
   · exact atomPositive f9 f9 w hf9 hf9
   · exact atomPositive f9 f21 w hf9 hf21
   · exact atomPositive f10 f1 w hf10 hf1
   · exact atomPositive f10 f38 w hf10 hf38
   · exact atomPositive f11 f11 w hf11 hf11
   · exact hp12
   · exact hp16
   · exact hp1
   · exact hp2
   · exact hp11
   · exact hp6
   · exact hp9
   · exact hp10
 · decide +kernel

end ErdosWagnerRich28

end

section
namespace ErdosWagnerRich28
open WagnerMoment28 Finset
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem sum8 (w:Fin 8→ℚ):(∑i,w i)=(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7):=by simp [Fin.sum_univ_succ,←add_assoc]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p15pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(1/2000:ℚ)≤(w 1*w 4)):0≤ qval p15 w:=by
 have eq:qval p15 w=2000*((w 1*w 4)-(1/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-1:ℚ)*w 0*w 0)+((-1:ℚ)*w 0*w 1)+((-1:ℚ)*w 0*w 2)+((-1:ℚ)*w 0*w 3)+((-1:ℚ)*w 0*w 4)+((-1:ℚ)*w 0*w 5)+((-1:ℚ)*w 0*w 6)+((-1:ℚ)*w 0*w 7))+(((-1:ℚ)*w 1*w 0)+((-1:ℚ)*w 1*w 1)+((-1:ℚ)*w 1*w 2)+((-1:ℚ)*w 1*w 3)+((999:ℚ)*w 1*w 4)+((-1:ℚ)*w 1*w 5)+((-1:ℚ)*w 1*w 6)+((-1:ℚ)*w 1*w 7))+(((-1:ℚ)*w 2*w 0)+((-1:ℚ)*w 2*w 1)+((-1:ℚ)*w 2*w 2)+((-1:ℚ)*w 2*w 3)+((-1:ℚ)*w 2*w 4)+((-1:ℚ)*w 2*w 5)+((-1:ℚ)*w 2*w 6)+((-1:ℚ)*w 2*w 7))+(((-1:ℚ)*w 3*w 0)+((-1:ℚ)*w 3*w 1)+((-1:ℚ)*w 3*w 2)+((-1:ℚ)*w 3*w 3)+((-1:ℚ)*w 3*w 4)+((-1:ℚ)*w 3*w 5)+((-1:ℚ)*w 3*w 6)+((-1:ℚ)*w 3*w 7))+(((-1:ℚ)*w 4*w 0)+((999:ℚ)*w 4*w 1)+((-1:ℚ)*w 4*w 2)+((-1:ℚ)*w 4*w 3)+((-1:ℚ)*w 4*w 4)+((-1:ℚ)*w 4*w 5)+((-1:ℚ)*w 4*w 6)+((-1:ℚ)*w 4*w 7))+(((-1:ℚ)*w 5*w 0)+((-1:ℚ)*w 5*w 1)+((-1:ℚ)*w 5*w 2)+((-1:ℚ)*w 5*w 3)+((-1:ℚ)*w 5*w 4)+((-1:ℚ)*w 5*w 5)+((-1:ℚ)*w 5*w 6)+((-1:ℚ)*w 5*w 7))+(((-1:ℚ)*w 6*w 0)+((-1:ℚ)*w 6*w 1)+((-1:ℚ)*w 6*w 2)+((-1:ℚ)*w 6*w 3)+((-1:ℚ)*w 6*w 4)+((-1:ℚ)*w 6*w 5)+((-1:ℚ)*w 6*w 6)+((-1:ℚ)*w 6*w 7))+(((-1:ℚ)*w 7*w 0)+((-1:ℚ)*w 7*w 1)+((-1:ℚ)*w 7*w 2)+((-1:ℚ)*w 7*w 3)+((-1:ℚ)*w 7*w 4)+((-1:ℚ)*w 7*w 5)+((-1:ℚ)*w 7*w 6)+((-1:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p12pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(1/2000:ℚ)≤(w 4*w 7)):0≤ qval p12 w:=by
 have eq:qval p12 w=2000*((w 4*w 7)-(1/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-1:ℚ)*w 0*w 0)+((-1:ℚ)*w 0*w 1)+((-1:ℚ)*w 0*w 2)+((-1:ℚ)*w 0*w 3)+((-1:ℚ)*w 0*w 4)+((-1:ℚ)*w 0*w 5)+((-1:ℚ)*w 0*w 6)+((-1:ℚ)*w 0*w 7))+(((-1:ℚ)*w 1*w 0)+((-1:ℚ)*w 1*w 1)+((-1:ℚ)*w 1*w 2)+((-1:ℚ)*w 1*w 3)+((-1:ℚ)*w 1*w 4)+((-1:ℚ)*w 1*w 5)+((-1:ℚ)*w 1*w 6)+((-1:ℚ)*w 1*w 7))+(((-1:ℚ)*w 2*w 0)+((-1:ℚ)*w 2*w 1)+((-1:ℚ)*w 2*w 2)+((-1:ℚ)*w 2*w 3)+((-1:ℚ)*w 2*w 4)+((-1:ℚ)*w 2*w 5)+((-1:ℚ)*w 2*w 6)+((-1:ℚ)*w 2*w 7))+(((-1:ℚ)*w 3*w 0)+((-1:ℚ)*w 3*w 1)+((-1:ℚ)*w 3*w 2)+((-1:ℚ)*w 3*w 3)+((-1:ℚ)*w 3*w 4)+((-1:ℚ)*w 3*w 5)+((-1:ℚ)*w 3*w 6)+((-1:ℚ)*w 3*w 7))+(((-1:ℚ)*w 4*w 0)+((-1:ℚ)*w 4*w 1)+((-1:ℚ)*w 4*w 2)+((-1:ℚ)*w 4*w 3)+((-1:ℚ)*w 4*w 4)+((-1:ℚ)*w 4*w 5)+((-1:ℚ)*w 4*w 6)+((999:ℚ)*w 4*w 7))+(((-1:ℚ)*w 5*w 0)+((-1:ℚ)*w 5*w 1)+((-1:ℚ)*w 5*w 2)+((-1:ℚ)*w 5*w 3)+((-1:ℚ)*w 5*w 4)+((-1:ℚ)*w 5*w 5)+((-1:ℚ)*w 5*w 6)+((-1:ℚ)*w 5*w 7))+(((-1:ℚ)*w 6*w 0)+((-1:ℚ)*w 6*w 1)+((-1:ℚ)*w 6*w 2)+((-1:ℚ)*w 6*w 3)+((-1:ℚ)*w 6*w 4)+((-1:ℚ)*w 6*w 5)+((-1:ℚ)*w 6*w 6)+((-1:ℚ)*w 6*w 7))+(((-1:ℚ)*w 7*w 0)+((-1:ℚ)*w 7*w 1)+((-1:ℚ)*w 7*w 2)+((-1:ℚ)*w 7*w 3)+((999:ℚ)*w 7*w 4)+((-1:ℚ)*w 7*w 5)+((-1:ℚ)*w 7*w 6)+((-1:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p16pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 0*(1/2-(w 0+w 1+w 2)))):0≤ qval p16 w:=by
 have eq:qval p16 w=2000*((w 0*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 0+w 1+w 2)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-1039:ℚ)*w 0*w 0)+((-539:ℚ)*w 0*w 1)+((-539:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((461:ℚ)*w 0*w 5)+((461:ℚ)*w 0*w 6)+((461:ℚ)*w 0*w 7))+(((-539:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-539:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((461:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((461:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((461:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p0pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 3*(1/2-(w 1+w 2+w 3)))):0≤ qval p0 w:=by
 have eq:qval p0 w=2000*((w 3*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 1+w 2+w 3)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-539:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-539:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((-539:ℚ)*w 3*w 1)+((-539:ℚ)*w 3*w 2)+((-1039:ℚ)*w 3*w 3)+((461:ℚ)*w 3*w 4)+((461:ℚ)*w 3*w 5)+((461:ℚ)*w 3*w 6)+((461:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((461:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((461:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((461:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((461:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p1pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 4*w 7+(1/2-(w 4+w 5+w 6+w 7))*(w 4+w 5))):0≤ qval p1 w:=by
 have eq:qval p1 w=2000*((w 4*w 7+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 4+w 5+w 6+w 7))*(w 4+w 5))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((461:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((461:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((461:ℚ)*w 2*w 4)+((461:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((461:ℚ)*w 3*w 4)+((461:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((461:ℚ)*w 4*w 2)+((461:ℚ)*w 4*w 3)+((-1039:ℚ)*w 4*w 4)+((-1039:ℚ)*w 4*w 5)+((-539:ℚ)*w 4*w 6)+((461:ℚ)*w 4*w 7))+(((461:ℚ)*w 5*w 0)+((461:ℚ)*w 5*w 1)+((461:ℚ)*w 5*w 2)+((461:ℚ)*w 5*w 3)+((-1039:ℚ)*w 5*w 4)+((-1039:ℚ)*w 5*w 5)+((-539:ℚ)*w 5*w 6)+((-539:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-539:ℚ)*w 6*w 4)+((-539:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((461:ℚ)*w 7*w 4)+((-539:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p2pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 4*w 7+(1/2-(w 4+w 5+w 6+w 7))*(w 7+w 6))):0≤ qval p2 w:=by
 have eq:qval p2 w=2000*((w 4*w 7+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 4+w 5+w 6+w 7))*(w 7+w 6))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((461:ℚ)*w 0*w 6)+((461:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((461:ℚ)*w 1*w 6)+((461:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((461:ℚ)*w 2*w 6)+((461:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((461:ℚ)*w 3*w 6)+((461:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-539:ℚ)*w 4*w 6)+((461:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-539:ℚ)*w 5*w 6)+((-539:ℚ)*w 5*w 7))+(((461:ℚ)*w 6*w 0)+((461:ℚ)*w 6*w 1)+((461:ℚ)*w 6*w 2)+((461:ℚ)*w 6*w 3)+((-539:ℚ)*w 6*w 4)+((-539:ℚ)*w 6*w 5)+((-1039:ℚ)*w 6*w 6)+((-1039:ℚ)*w 6*w 7))+(((461:ℚ)*w 7*w 0)+((461:ℚ)*w 7*w 1)+((461:ℚ)*w 7*w 2)+((461:ℚ)*w 7*w 3)+((461:ℚ)*w 7*w 4)+((-539:ℚ)*w 7*w 5)+((-1039:ℚ)*w 7*w 6)+((-1039:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p3pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 1*(1/2-(w 1+w 2+w 3)))):0≤ qval p3 w:=by
 have eq:qval p3 w=2000*((w 1*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 1+w 2+w 3)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((461:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((461:ℚ)*w 1*w 0)+((-1039:ℚ)*w 1*w 1)+((-539:ℚ)*w 1*w 2)+((-539:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((461:ℚ)*w 1*w 5)+((461:ℚ)*w 1*w 6)+((461:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-539:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-539:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((461:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((461:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((461:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p4pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 4*(1/2-(w 2+w 3+w 4)))):0≤ qval p4 w:=by
 have eq:qval p4 w=2000*((w 4*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 2+w 3+w 4)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-539:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-539:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((-539:ℚ)*w 4*w 2)+((-539:ℚ)*w 4*w 3)+((-1039:ℚ)*w 4*w 4)+((461:ℚ)*w 4*w 5)+((461:ℚ)*w 4*w 6)+((461:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((461:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((461:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((461:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p5pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 2*(1/2-(w 2+w 3+w 4)))):0≤ qval p5 w:=by
 have eq:qval p5 w=2000*((w 2*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 2+w 3+w 4)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((461:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((461:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((461:ℚ)*w 2*w 0)+((461:ℚ)*w 2*w 1)+((-1039:ℚ)*w 2*w 2)+((-539:ℚ)*w 2*w 3)+((-539:ℚ)*w 2*w 4)+((461:ℚ)*w 2*w 5)+((461:ℚ)*w 2*w 6)+((461:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-539:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-539:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((461:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((461:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((461:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p6pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 5*(1/2-(w 3+w 4+w 5)))):0≤ qval p6 w:=by
 have eq:qval p6 w=2000*((w 5*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 3+w 4+w 5)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((461:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((461:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((461:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-539:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-539:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((461:ℚ)*w 5*w 0)+((461:ℚ)*w 5*w 1)+((461:ℚ)*w 5*w 2)+((-539:ℚ)*w 5*w 3)+((-539:ℚ)*w 5*w 4)+((-1039:ℚ)*w 5*w 5)+((461:ℚ)*w 5*w 6)+((461:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((461:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((461:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p14pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 6*w 1+(1/2-(w 6+w 7+w 0+w 1))*(w 6+w 7))):0≤ qval p14 w:=by
 have eq:qval p14 w=2000*((w 6*w 1+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 6+w 7+w 0+w 1))*(w 6+w 7))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-539:ℚ)*w 0*w 6)+((-539:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((461:ℚ)*w 1*w 6)+((-539:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((461:ℚ)*w 2*w 6)+((461:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((461:ℚ)*w 3*w 6)+((461:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((461:ℚ)*w 4*w 6)+((461:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((461:ℚ)*w 5*w 6)+((461:ℚ)*w 5*w 7))+(((-539:ℚ)*w 6*w 0)+((461:ℚ)*w 6*w 1)+((461:ℚ)*w 6*w 2)+((461:ℚ)*w 6*w 3)+((461:ℚ)*w 6*w 4)+((461:ℚ)*w 6*w 5)+((-1039:ℚ)*w 6*w 6)+((-1039:ℚ)*w 6*w 7))+(((-539:ℚ)*w 7*w 0)+((-539:ℚ)*w 7*w 1)+((461:ℚ)*w 7*w 2)+((461:ℚ)*w 7*w 3)+((461:ℚ)*w 7*w 4)+((461:ℚ)*w 7*w 5)+((-1039:ℚ)*w 7*w 6)+((-1039:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p7pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 6*w 1+(1/2-(w 6+w 7+w 0+w 1))*(w 1+w 0))):0≤ qval p7 w:=by
 have eq:qval p7 w=2000*((w 6*w 1+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 6+w 7+w 0+w 1))*(w 1+w 0))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-1039:ℚ)*w 0*w 0)+((-1039:ℚ)*w 0*w 1)+((461:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((461:ℚ)*w 0*w 5)+((-539:ℚ)*w 0*w 6)+((-539:ℚ)*w 0*w 7))+(((-1039:ℚ)*w 1*w 0)+((-1039:ℚ)*w 1*w 1)+((461:ℚ)*w 1*w 2)+((461:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((461:ℚ)*w 1*w 5)+((461:ℚ)*w 1*w 6)+((-539:ℚ)*w 1*w 7))+(((461:ℚ)*w 2*w 0)+((461:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((461:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((461:ℚ)*w 5*w 0)+((461:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-539:ℚ)*w 6*w 0)+((461:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-539:ℚ)*w 7*w 0)+((-539:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p8pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 3*(1/2-(w 3+w 4+w 5)))):0≤ qval p8 w:=by
 have eq:qval p8 w=2000*((w 3*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 3+w 4+w 5)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((461:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((461:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((461:ℚ)*w 3*w 1)+((461:ℚ)*w 3*w 2)+((-1039:ℚ)*w 3*w 3)+((-539:ℚ)*w 3*w 4)+((-539:ℚ)*w 3*w 5)+((461:ℚ)*w 3*w 6)+((461:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-539:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-539:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((461:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((461:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p9pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 7*w 2+(1/2-(w 7+w 0+w 1+w 2))*(w 7+w 0))):0≤ qval p9 w:=by
 have eq:qval p9 w=2000*((w 7*w 2+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 7+w 0+w 1+w 2))*(w 7+w 0))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-1039:ℚ)*w 0*w 0)+((-539:ℚ)*w 0*w 1)+((-539:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((461:ℚ)*w 0*w 5)+((461:ℚ)*w 0*w 6)+((-1039:ℚ)*w 0*w 7))+(((-539:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-539:ℚ)*w 1*w 7))+(((-539:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((461:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((461:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((461:ℚ)*w 4*w 7))+(((461:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((461:ℚ)*w 5*w 7))+(((461:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((461:ℚ)*w 6*w 7))+(((-1039:ℚ)*w 7*w 0)+((-539:ℚ)*w 7*w 1)+((461:ℚ)*w 7*w 2)+((461:ℚ)*w 7*w 3)+((461:ℚ)*w 7*w 4)+((461:ℚ)*w 7*w 5)+((461:ℚ)*w 7*w 6)+((-1039:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p10pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 7*w 2+(1/2-(w 7+w 0+w 1+w 2))*(w 2+w 1))):0≤ qval p10 w:=by
 have eq:qval p10 w=2000*((w 7*w 2+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 7+w 0+w 1+w 2))*(w 2+w 1))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-539:ℚ)*w 0*w 1)+((-539:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-539:ℚ)*w 1*w 0)+((-1039:ℚ)*w 1*w 1)+((-1039:ℚ)*w 1*w 2)+((461:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((461:ℚ)*w 1*w 5)+((461:ℚ)*w 1*w 6)+((-539:ℚ)*w 1*w 7))+(((-539:ℚ)*w 2*w 0)+((-1039:ℚ)*w 2*w 1)+((-1039:ℚ)*w 2*w 2)+((461:ℚ)*w 2*w 3)+((461:ℚ)*w 2*w 4)+((461:ℚ)*w 2*w 5)+((461:ℚ)*w 2*w 6)+((461:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((461:ℚ)*w 3*w 1)+((461:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((461:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((461:ℚ)*w 5*w 1)+((461:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((461:ℚ)*w 6*w 1)+((461:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-539:ℚ)*w 7*w 1)+((461:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p17pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 0*(1/2-(w 6+w 7+w 0)))):0≤ qval p17 w:=by
 have eq:qval p17 w=2000*((w 0*((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 6+w 7+w 0)))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-1039:ℚ)*w 0*w 0)+((461:ℚ)*w 0*w 1)+((461:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((461:ℚ)*w 0*w 5)+((-539:ℚ)*w 0*w 6)+((-539:ℚ)*w 0*w 7))+(((461:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-39:ℚ)*w 1*w 3)+((-39:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((461:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-39:ℚ)*w 2*w 3)+((-39:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((-39:ℚ)*w 3*w 1)+((-39:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((-39:ℚ)*w 4*w 1)+((-39:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((461:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-539:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-539:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p11pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 1*w 4+(1/2-(w 1+w 2+w 3+w 4))*(w 1+w 2))):0≤ qval p11 w:=by
 have eq:qval p11 w=2000*((w 1*w 4+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 1+w 2+w 3+w 4))*(w 1+w 2))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((461:ℚ)*w 0*w 1)+((461:ℚ)*w 0*w 2)+((-39:ℚ)*w 0*w 3)+((-39:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((461:ℚ)*w 1*w 0)+((-1039:ℚ)*w 1*w 1)+((-1039:ℚ)*w 1*w 2)+((-539:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((461:ℚ)*w 1*w 5)+((461:ℚ)*w 1*w 6)+((461:ℚ)*w 1*w 7))+(((461:ℚ)*w 2*w 0)+((-1039:ℚ)*w 2*w 1)+((-1039:ℚ)*w 2*w 2)+((-539:ℚ)*w 2*w 3)+((-539:ℚ)*w 2*w 4)+((461:ℚ)*w 2*w 5)+((461:ℚ)*w 2*w 6)+((461:ℚ)*w 2*w 7))+(((-39:ℚ)*w 3*w 0)+((-539:ℚ)*w 3*w 1)+((-539:ℚ)*w 3*w 2)+((-39:ℚ)*w 3*w 3)+((-39:ℚ)*w 3*w 4)+((-39:ℚ)*w 3*w 5)+((-39:ℚ)*w 3*w 6)+((-39:ℚ)*w 3*w 7))+(((-39:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((-539:ℚ)*w 4*w 2)+((-39:ℚ)*w 4*w 3)+((-39:ℚ)*w 4*w 4)+((-39:ℚ)*w 4*w 5)+((-39:ℚ)*w 4*w 6)+((-39:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((461:ℚ)*w 5*w 1)+((461:ℚ)*w 5*w 2)+((-39:ℚ)*w 5*w 3)+((-39:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((461:ℚ)*w 6*w 1)+((461:ℚ)*w 6*w 2)+((-39:ℚ)*w 6*w 3)+((-39:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((461:ℚ)*w 7*w 1)+((461:ℚ)*w 7*w 2)+((-39:ℚ)*w 7*w 3)+((-39:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem p13pos (w:Fin 8→ℚ)(tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1)(h:(39/2000:ℚ)≤(w 1*w 4+(1/2-(w 1+w 2+w 3+w 4))*(w 4+w 3))):0≤ qval p13 w:=by
 have eq:qval p13 w=2000*((w 1*w 4+((w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)/2-(w 1+w 2+w 3+w 4))*(w 4+w 3))-(39/2000:ℚ)*(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)^2):=by
   simp only [qval,sum8]
   change ((((-39:ℚ)*w 0*w 0)+((-39:ℚ)*w 0*w 1)+((-39:ℚ)*w 0*w 2)+((461:ℚ)*w 0*w 3)+((461:ℚ)*w 0*w 4)+((-39:ℚ)*w 0*w 5)+((-39:ℚ)*w 0*w 6)+((-39:ℚ)*w 0*w 7))+(((-39:ℚ)*w 1*w 0)+((-39:ℚ)*w 1*w 1)+((-39:ℚ)*w 1*w 2)+((-539:ℚ)*w 1*w 3)+((461:ℚ)*w 1*w 4)+((-39:ℚ)*w 1*w 5)+((-39:ℚ)*w 1*w 6)+((-39:ℚ)*w 1*w 7))+(((-39:ℚ)*w 2*w 0)+((-39:ℚ)*w 2*w 1)+((-39:ℚ)*w 2*w 2)+((-539:ℚ)*w 2*w 3)+((-539:ℚ)*w 2*w 4)+((-39:ℚ)*w 2*w 5)+((-39:ℚ)*w 2*w 6)+((-39:ℚ)*w 2*w 7))+(((461:ℚ)*w 3*w 0)+((-539:ℚ)*w 3*w 1)+((-539:ℚ)*w 3*w 2)+((-1039:ℚ)*w 3*w 3)+((-1039:ℚ)*w 3*w 4)+((461:ℚ)*w 3*w 5)+((461:ℚ)*w 3*w 6)+((461:ℚ)*w 3*w 7))+(((461:ℚ)*w 4*w 0)+((461:ℚ)*w 4*w 1)+((-539:ℚ)*w 4*w 2)+((-1039:ℚ)*w 4*w 3)+((-1039:ℚ)*w 4*w 4)+((461:ℚ)*w 4*w 5)+((461:ℚ)*w 4*w 6)+((461:ℚ)*w 4*w 7))+(((-39:ℚ)*w 5*w 0)+((-39:ℚ)*w 5*w 1)+((-39:ℚ)*w 5*w 2)+((461:ℚ)*w 5*w 3)+((461:ℚ)*w 5*w 4)+((-39:ℚ)*w 5*w 5)+((-39:ℚ)*w 5*w 6)+((-39:ℚ)*w 5*w 7))+(((-39:ℚ)*w 6*w 0)+((-39:ℚ)*w 6*w 1)+((-39:ℚ)*w 6*w 2)+((461:ℚ)*w 6*w 3)+((461:ℚ)*w 6*w 4)+((-39:ℚ)*w 6*w 5)+((-39:ℚ)*w 6*w 6)+((-39:ℚ)*w 6*w 7))+(((-39:ℚ)*w 7*w 0)+((-39:ℚ)*w 7*w 1)+((-39:ℚ)*w 7*w 2)+((461:ℚ)*w 7*w 3)+((461:ℚ)*w 7*w 4)+((-39:ℚ)*w 7*w 5)+((-39:ℚ)*w 7*w 6)+((-39:ℚ)*w 7*w 7))) = _
   ring
 rw[eq,tot]
 nlinarith only[h]

end ErdosWagnerRich28

end

section
namespace ErdosWagnerRich28
open WagnerMoment28 Finset WagnerEightLabels28
def tr (w:Fin 8→ℚ)(i:Fin 8):ℚ:=w i+w (i+1)+w (i+2)
def bl4 (w:Fin 8→ℚ)(i:Fin 8):ℚ:=tr w i+w (i+3)
def HBad (w:Fin 8→ℚ):Prop:=∀i:Fin 8,1/2≤ bl4 w i→(39/2000≤ w i*(1/2-tr w i)) ∧ (39/2000≤ w (i+3)*(1/2-tr w (i+1)))
def LBad (w:Fin 8→ℚ):Prop:=∀i:Fin 8,bl4 w i≤1/2→(39/2000≤ w i*w (i+3)+(1/2-bl4 w i)*(w i+w (i+1))) ∧ (39/2000≤ w i*w (i+3)+(1/2-bl4 w i)*(w (i+3)+w (i+2)))
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem c0 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)(alpha:∀i,tr w i≤121/300)(pair:∀i:Fin 8,1/2000≤ w i*w (i+3))(bh:HBad w)(bl:LBad w) (h0:1/2≤ bl4 w 0) (h1:1/2≤ bl4 w 1) (h2:1/2≤ bl4 w 2) (h3:1/2≤ bl4 w 3):False:=by
 have tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1:=by rwa[←sum8]
 have l4:bl4 w 4≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h0]
 have l5:bl4 w 5≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h1]
 have l6:bl4 w 6≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h2]
 have l7:bl4 w 7≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h3]
 have hp15:0≤ qval p15 w:=p15pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (pair 1))
 have hp12:0≤ qval p12 w:=p12pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (pair 4))
 have hp16:0≤ qval p16 w:=p16pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 0 h0).1)
 have hp0:0≤ qval p0 w:=p0pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 0 h0).2)
 have hp1:0≤ qval p1 w:=p1pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 4 l4).1)
 have hp2:0≤ qval p2 w:=p2pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 4 l4).2)
 have hp3:0≤ qval p3 w:=p3pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 1 h1).1)
 have hp4:0≤ qval p4 w:=p4pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 1 h1).2)
 have hp5:0≤ qval p5 w:=p5pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 2 h2).1)
 have hp6:0≤ qval p6 w:=p6pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 2 h2).2)
 have hp14:0≤ qval p14 w:=p14pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 6 l6).1)
 have hp7:0≤ qval p7 w:=p7pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 6 l6).2)
 have hp8:0≤ qval p8 w:=p8pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 3 h3).1)
 have hp9:0≤ qval p9 w:=p9pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 7 l7).1)
 have hp10:0≤ qval p10 w:=p10pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 7 l7).2)
 have hf0:0≤ lval f0 w:=by
   have pos:= nn 0
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((1:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf19:0≤ lval f19 w:=by
   have pos:= nn 1
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((1:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf34:0≤ lval f34 w:=by
   have pos:= nn 4
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((1:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf39:0≤ lval f39 w:=by
   have pos:= nn 5
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((1:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf2:0≤ lval f2 w:=by
   have pos:= nn 6
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((1:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf40:0≤ lval f40 w:=by
   have pos:= nn 7
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf4:0≤ lval f4 w:=by
   have pos:= alpha 0
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-179:ℚ)*w 0)+((-179:ℚ)*w 1)+((-179:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf6:0≤ lval f6 w:=by
   have pos:= alpha 1
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((-179:ℚ)*w 1)+((-179:ℚ)*w 2)+((-179:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf5:0≤ lval f5 w:=by
   have pos:= alpha 2
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((-179:ℚ)*w 2)+((-179:ℚ)*w 3)+((-179:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf7:0≤ lval f7 w:=by
   have pos:= alpha 3
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((-179:ℚ)*w 3)+((-179:ℚ)*w 4)+((-179:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf9:0≤ lval f9 w:=by
   have pos:= alpha 4
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((-179:ℚ)*w 4)+((-179:ℚ)*w 5)+((-179:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf10:0≤ lval f10 w:=by
   have pos:= alpha 5
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((-179:ℚ)*w 5)+((-179:ℚ)*w 6)+((-179:ℚ)*w 7))
   linarith only[tot,pos]
 have hf11:0≤ lval f11 w:=by
   have pos:= alpha 6
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-179:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((-179:ℚ)*w 6)+((-179:ℚ)*w 7))
   linarith only[tot,pos]
 have hf8:0≤ lval f8 w:=by
   have pos:= alpha 7
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-179:ℚ)*w 0)+((-179:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((-179:ℚ)*w 7))
   linarith only[tot,pos]
 have hf21:0≤ lval f21 w:=by
   have pos:= h0
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((1:ℚ)*w 0)+((1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((-1:ℚ)*w 4)+((-1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf3:0≤ lval f3 w:=by
   have pos:= h1
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-1:ℚ)*w 0)+((1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((-1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf1:0≤ lval f1 w:=by
   have pos:= h2
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-1:ℚ)*w 0)+((-1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf15:0≤ lval f15 w:=by
   have pos:= h3
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-1:ℚ)*w 0)+((-1:ℚ)*w 1)+((-1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((1:ℚ)*w 5)+((1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 exact m0cell0 w nn sw hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem c2 (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)(alpha:∀i,tr w i≤121/300)(pair:∀i:Fin 8,1/2000≤ w i*w (i+3))(bh:HBad w)(bl:LBad w) (h0:1/2≤ bl4 w 0) (h5:1/2≤ bl4 w 5) (h2:1/2≤ bl4 w 2) (h3:1/2≤ bl4 w 3):False:=by
 have tot:(w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7)=1:=by rwa[←sum8]
 have l4:bl4 w 4≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h0]
 have l1:bl4 w 1≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h5]
 have l6:bl4 w 6≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h2]
 have l7:bl4 w 7≤1/2:=by simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at *;linarith only[tot,h3]
 have hp15:0≤ qval p15 w:=p15pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (pair 1))
 have hp12:0≤ qval p12 w:=p12pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (pair 4))
 have hp16:0≤ qval p16 w:=p16pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 0 h0).1)
 have hp0:0≤ qval p0 w:=p0pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 0 h0).2)
 have hp1:0≤ qval p1 w:=p1pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 4 l4).1)
 have hp2:0≤ qval p2 w:=p2pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 4 l4).2)
 have hp17:0≤ qval p17 w:=p17pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 5 h5).2)
 have hp11:0≤ qval p11 w:=p11pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 1 l1).1)
 have hp13:0≤ qval p13 w:=p13pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 1 l1).2)
 have hp5:0≤ qval p5 w:=p5pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 2 h2).1)
 have hp6:0≤ qval p6 w:=p6pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 2 h2).2)
 have hp14:0≤ qval p14 w:=p14pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 6 l6).1)
 have hp7:0≤ qval p7 w:=p7pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 6 l6).2)
 have hp8:0≤ qval p8 w:=p8pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bh 3 h3).1)
 have hp9:0≤ qval p9 w:=p9pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 7 l7).1)
 have hp10:0≤ qval p10 w:=p10pos w tot (by simpa only [tr,bl4,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] using (bl 7 l7).2)
 have hf0:0≤ lval f0 w:=by
   have pos:= nn 0
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((1:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf19:0≤ lval f19 w:=by
   have pos:= nn 1
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((1:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf34:0≤ lval f34 w:=by
   have pos:= nn 4
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((1:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf39:0≤ lval f39 w:=by
   have pos:= nn 5
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((1:ℚ)*w 5)+((0:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf2:0≤ lval f2 w:=by
   have pos:= nn 6
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((1:ℚ)*w 6)+((0:ℚ)*w 7))
   linarith only[tot,pos]
 have hf40:0≤ lval f40 w:=by
   have pos:= nn 7
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((0:ℚ)*w 0)+((0:ℚ)*w 1)+((0:ℚ)*w 2)+((0:ℚ)*w 3)+((0:ℚ)*w 4)+((0:ℚ)*w 5)+((0:ℚ)*w 6)+((1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf4:0≤ lval f4 w:=by
   have pos:= alpha 0
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-179:ℚ)*w 0)+((-179:ℚ)*w 1)+((-179:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf6:0≤ lval f6 w:=by
   have pos:= alpha 1
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((-179:ℚ)*w 1)+((-179:ℚ)*w 2)+((-179:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf5:0≤ lval f5 w:=by
   have pos:= alpha 2
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((-179:ℚ)*w 2)+((-179:ℚ)*w 3)+((-179:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf7:0≤ lval f7 w:=by
   have pos:= alpha 3
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((-179:ℚ)*w 3)+((-179:ℚ)*w 4)+((-179:ℚ)*w 5)+((121:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf9:0≤ lval f9 w:=by
   have pos:= alpha 4
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((-179:ℚ)*w 4)+((-179:ℚ)*w 5)+((-179:ℚ)*w 6)+((121:ℚ)*w 7))
   linarith only[tot,pos]
 have hf10:0≤ lval f10 w:=by
   have pos:= alpha 5
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((121:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((-179:ℚ)*w 5)+((-179:ℚ)*w 6)+((-179:ℚ)*w 7))
   linarith only[tot,pos]
 have hf11:0≤ lval f11 w:=by
   have pos:= alpha 6
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-179:ℚ)*w 0)+((121:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((-179:ℚ)*w 6)+((-179:ℚ)*w 7))
   linarith only[tot,pos]
 have hf8:0≤ lval f8 w:=by
   have pos:= alpha 7
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-179:ℚ)*w 0)+((-179:ℚ)*w 1)+((121:ℚ)*w 2)+((121:ℚ)*w 3)+((121:ℚ)*w 4)+((121:ℚ)*w 5)+((121:ℚ)*w 6)+((-179:ℚ)*w 7))
   linarith only[tot,pos]
 have hf21:0≤ lval f21 w:=by
   have pos:= h0
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((1:ℚ)*w 0)+((1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((-1:ℚ)*w 4)+((-1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf12:0≤ lval f12 w:=by
   have pos:= h5
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((1:ℚ)*w 0)+((-1:ℚ)*w 1)+((-1:ℚ)*w 2)+((-1:ℚ)*w 3)+((-1:ℚ)*w 4)+((1:ℚ)*w 5)+((1:ℚ)*w 6)+((1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf1:0≤ lval f1 w:=by
   have pos:= h2
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-1:ℚ)*w 0)+((-1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 have hf15:0≤ lval f15 w:=by
   have pos:= h3
   try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
   simp only [lval,sum8]
   change 0≤(((-1:ℚ)*w 0)+((-1:ℚ)*w 1)+((-1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((1:ℚ)*w 5)+((1:ℚ)*w 6)+((-1:ℚ)*w 7))
   linarith only[tot,pos]
 by_cases piece0:(1/200:ℚ)≤ w 7
 · have hf14:0≤ lval f14 w:=by
     have pos:= piece0
     try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
     simp only [lval,sum8]
     change 0≤(((-1:ℚ)*w 0)+((-1:ℚ)*w 1)+((-1:ℚ)*w 2)+((-1:ℚ)*w 3)+((-1:ℚ)*w 4)+((-1:ℚ)*w 5)+((-1:ℚ)*w 6)+((199:ℚ)*w 7))
     linarith only[tot,pos]
   by_cases piece1:(1/100:ℚ)≤ w 4
   · have hf18:0≤ lval f18 w:=by
       have pos:= piece1
       try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
       simp only [lval,sum8]
       change 0≤(((-1:ℚ)*w 0)+((-1:ℚ)*w 1)+((-1:ℚ)*w 2)+((-1:ℚ)*w 3)+((99:ℚ)*w 4)+((-1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
       linarith only[tot,pos]
     by_cases piece2:(17/200:ℚ)≤ w 1
     · have hf16:0≤ lval f16 w:=by
         have pos:= piece2
         try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
         simp only [lval,sum8]
         change 0≤(((-17:ℚ)*w 0)+((183:ℚ)*w 1)+((-17:ℚ)*w 2)+((-17:ℚ)*w 3)+((-17:ℚ)*w 4)+((-17:ℚ)*w 5)+((-17:ℚ)*w 6)+((-17:ℚ)*w 7))
         linarith only[tot,pos]
       by_cases piece3:(3/200:ℚ)≤ w 4
       · have hf13:0≤ lval f13 w:=by
           have pos:= piece3
           try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
           simp only [lval,sum8]
           change 0≤(((-3:ℚ)*w 0)+((-3:ℚ)*w 1)+((-3:ℚ)*w 2)+((-3:ℚ)*w 3)+((197:ℚ)*w 4)+((-3:ℚ)*w 5)+((-3:ℚ)*w 6)+((-3:ℚ)*w 7))
           linarith only[tot,pos]
         exact m2cell0 w nn sw hf4 hf6 hf7 hf12 hf11 hf13 hf5 hf14 hf10 hf1 hf9 hf8 hf15 hf16 hp1 hp2 hp11 hp6 hp7 hp9 hp10
       · have hf17:0≤ lval f17 w:=by
           have pos:= (le_of_not_ge piece3)
           try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
           simp only [lval,sum8]
           change 0≤(((3:ℚ)*w 0)+((3:ℚ)*w 1)+((3:ℚ)*w 2)+((3:ℚ)*w 3)+((-197:ℚ)*w 4)+((3:ℚ)*w 5)+((3:ℚ)*w 6)+((3:ℚ)*w 7))
           linarith only[tot,pos]
         exact m2cell1 w nn sw hf4 hf6 hf17 hf11 hf7 hf1 hf18 hf9 hf10 hf14 hf8 hf15 hf16 hp12 hp1 hp2 hp11 hp13 hp6 hp14 hp7 hp10
     · have hf20:0≤ lval f20 w:=by
         have pos:= (le_of_not_ge piece2)
         try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
         simp only [lval,sum8]
         change 0≤(((17:ℚ)*w 0)+((-183:ℚ)*w 1)+((17:ℚ)*w 2)+((17:ℚ)*w 3)+((17:ℚ)*w 4)+((17:ℚ)*w 5)+((17:ℚ)*w 6)+((17:ℚ)*w 7))
         linarith only[tot,pos]
       by_cases piece3:(3/200:ℚ)≤ w 4
       · have hf13:0≤ lval f13 w:=by
           have pos:= piece3
           try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
           simp only [lval,sum8]
           change 0≤(((-3:ℚ)*w 0)+((-3:ℚ)*w 1)+((-3:ℚ)*w 2)+((-3:ℚ)*w 3)+((197:ℚ)*w 4)+((-3:ℚ)*w 5)+((-3:ℚ)*w 6)+((-3:ℚ)*w 7))
           linarith only[tot,pos]
         exact m2cell2 w nn sw hf19 hf11 hf14 hf20 hf4 hf6 hf5 hf7 hf15 hf13 hf9 hf10 hf21 hp15 hp16 hp2 hp17 hp11 hp13 hp14
       · have hf17:0≤ lval f17 w:=by
           have pos:= (le_of_not_ge piece3)
           try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
           simp only [lval,sum8]
           change 0≤(((3:ℚ)*w 0)+((3:ℚ)*w 1)+((3:ℚ)*w 2)+((3:ℚ)*w 3)+((-197:ℚ)*w 4)+((3:ℚ)*w 5)+((3:ℚ)*w 6)+((3:ℚ)*w 7))
           linarith only[tot,pos]
         by_cases piece4:(17/100:ℚ)≤ w 6
         · have hf29:0≤ lval f29 w:=by
             have pos:= piece4
             try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
             simp only [lval,sum8]
             change 0≤(((-17:ℚ)*w 0)+((-17:ℚ)*w 1)+((-17:ℚ)*w 2)+((-17:ℚ)*w 3)+((-17:ℚ)*w 4)+((-17:ℚ)*w 5)+((83:ℚ)*w 6)+((-17:ℚ)*w 7))
             linarith only[tot,pos]
           exact m2cell3 w nn sw hf19 hf4 hf7 hf17 hf5 hf9 hf29 hf6 hf11 hf10 hf18 hf20 hp15 hp12 hp1 hp2 hp17 hp11 hp13 hp14 hp10
         · have hf30:0≤ lval f30 w:=by
             have pos:= (le_of_not_ge piece4)
             try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
             simp only [lval,sum8]
             change 0≤(((17:ℚ)*w 0)+((17:ℚ)*w 1)+((17:ℚ)*w 2)+((17:ℚ)*w 3)+((17:ℚ)*w 4)+((17:ℚ)*w 5)+((-83:ℚ)*w 6)+((17:ℚ)*w 7))
             linarith only[tot,pos]
           exact m2cell4 w nn sw hf19 hf20 hf17 hf30 hf4 hf6 hf5 hf7 hf15 hf10 hf18 hf11 hp15 hp2 hp11 hp13 hp14 hp7 hp10
   · have hf35:0≤ lval f35 w:=by
       have pos:= (le_of_not_ge piece1)
       try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
       simp only [lval,sum8]
       change 0≤(((1:ℚ)*w 0)+((1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((-99:ℚ)*w 4)+((1:ℚ)*w 5)+((1:ℚ)*w 6)+((1:ℚ)*w 7))
       linarith only[tot,pos]
     by_cases piece2:(1/20:ℚ)≤ w 1
     · have hf36:0≤ lval f36 w:=by
         have pos:= piece2
         try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
         simp only [lval,sum8]
         change 0≤(((-1:ℚ)*w 0)+((19:ℚ)*w 1)+((-1:ℚ)*w 2)+((-1:ℚ)*w 3)+((-1:ℚ)*w 4)+((-1:ℚ)*w 5)+((-1:ℚ)*w 6)+((-1:ℚ)*w 7))
         linarith only[tot,pos]
       exact m2cell5 w nn sw hf34 hf7 hf4 hf6 hf10 hf11 hf9 hf35 hf36 hf8 hf1 hf14 hp15 hp12 hp0 hp1 hp2 hp11 hp13 hp14 hp8 hp10
     · have hf37:0≤ lval f37 w:=by
         have pos:= (le_of_not_ge piece2)
         try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
         simp only [lval,sum8]
         change 0≤(((1:ℚ)*w 0)+((-19:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((1:ℚ)*w 5)+((1:ℚ)*w 6)+((1:ℚ)*w 7))
         linarith only[tot,pos]
       exact m2cell6 w nn sw hf19 hf35 hf34 hf7 hf37 hf4 hf6 hf5 hf11 hf10 hf15 hf14 hp15 hp12 hp1 hp2 hp11 hp13 hp14 hp10
 · have hf38:0≤ lval f38 w:=by
     have pos:= (le_of_not_ge piece0)
     try simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at pos
     simp only [lval,sum8]
     change 0≤(((1:ℚ)*w 0)+((1:ℚ)*w 1)+((1:ℚ)*w 2)+((1:ℚ)*w 3)+((1:ℚ)*w 4)+((1:ℚ)*w 5)+((1:ℚ)*w 6)+((-199:ℚ)*w 7))
     linarith only[tot,pos]
   exact m2cell7 w nn sw hf0 hf38 hf34 hf11 hf39 hf4 hf2 hf40 hf7 hf6 hf12 hf5 hf9 hf10 hf21 hf1 hp12 hp16 hp1 hp2 hp11 hp6 hp9 hp10

end ErdosWagnerRich28

end

section
namespace ErdosWagnerRich28
open Finset WagnerEightLabels28 ErdosWagner28
def rot (d:Fin 8)(w:Fin 8→ℚ):Fin 8→ℚ:= fun i=>w (i+d)
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem sumrot (d:Fin 8)(w:Fin 8→ℚ):∑i,rot d w i=∑i,w i:=Equiv.sum_comp (Equiv.addRight d) w
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem rotr (d i:Fin 8)(w:Fin 8→ℚ):tr (rot d w) i=tr w (i+d):=by simp [tr,rot,add_comm,add_left_comm,add_assoc]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem robl (d i:Fin 8)(w:Fin 8→ℚ):bl4 (rot d w) i=bl4 w (i+d):=by simp [bl4,tr,rot,add_comm,add_left_comm,add_assoc]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem opposite (w:Fin 8→ℚ)(sw:∑i,w i=1)(i:Fin 8):bl4 w i+bl4 w (i+4)=1:=by
 rw [sum8] at sw
 fin_cases i
 · change bl4 w 0+bl4 w ((0:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 1+bl4 w ((1:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 2+bl4 w ((2:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 3+bl4 w ((3:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 4+bl4 w ((4:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 5+bl4 w ((5:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 6+bl4 w ((6:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]
 · change bl4 w 7+bl4 w ((7:Fin 8)+4)=1
   simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7];linarith only[sw]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem impossible (w:Fin 8→ℚ)(nn:∀i,0≤ w i)(sw:∑i,w i=1)(alpha:∀i,tr w i≤121/300)
 (pair:∀i:Fin 8,1/2000≤ w i*w (i+3))(bh:HBad w)(bl:LBad w):False:=by
 have rotated (d:Fin 8): (∀i,0≤ rot d w i) ∧ (∑i,rot d w i=1) ∧ (∀i,tr (rot d w) i≤121/300) ∧
     (∀i:Fin 8,1/2000≤ rot d w i*rot d w (i+3)) ∧ HBad (rot d w) ∧ LBad (rot d w):=by
   refine ⟨fun i=>nn _,(sumrot d w).trans sw,fun i=>by rw[rotr];exact alpha _,?_,?_,?_⟩
   · intro i;simpa only [rot,add_right_comm] using pair (i+d)
   · intro i hi;rw[robl] at hi
     simpa only [rot,rotr,add_right_comm] using bh (i+d) hi
   · intro i hi;rw[robl] at hi
     simpa only [rot,robl,add_right_comm] using bl (i+d) hi
 by_cases h0:1/2≤ bl4 w 0
 · by_cases h1:1/2≤ bl4 w 1
   · by_cases h2:1/2≤ bl4 w 2
     · by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 0
         apply c0 (rot 0 w) n t a p h l
         · simpa only [robl,a0_0] using h0
         · simpa only [robl,a1_0] using h1
         · simpa only [robl,a2_0] using h2
         · simpa only [robl,a3_0] using h3
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 7
         apply c0 (rot 7 w) n t a p h l
         · simpa only [robl,a0_7] using h7
         · simpa only [robl,a1_7] using h0
         · simpa only [robl,a2_7] using h1
         · simpa only [robl,a3_7] using h2
     · have h6:1/2≤ bl4 w 6:=by
         have k:=opposite w sw 2;rw[a2_4] at k;linarith only[k,lt_of_not_ge h2]
       by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 6
         apply c2 (rot 6 w) n t a p h l
         · simpa only [robl,a0_6] using h6
         · simpa only [robl,a5_6] using h3
         · simpa only [robl,a2_6] using h0
         · simpa only [robl,a3_6] using h1
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 6
         apply c0 (rot 6 w) n t a p h l
         · simpa only [robl,a0_6] using h6
         · simpa only [robl,a1_6] using h7
         · simpa only [robl,a2_6] using h0
         · simpa only [robl,a3_6] using h1
   · have h5:1/2≤ bl4 w 5:=by
       have k:=opposite w sw 1;rw[a1_4] at k;linarith only[k,lt_of_not_ge h1]
     by_cases h2:1/2≤ bl4 w 2
     · by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 0
         apply c2 (rot 0 w) n t a p h l
         · simpa only [robl,a0_0] using h0
         · simpa only [robl,a5_0] using h5
         · simpa only [robl,a2_0] using h2
         · simpa only [robl,a3_0] using h3
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 5
         apply c2 (rot 5 w) n t a p h l
         · simpa only [robl,a0_5] using h5
         · simpa only [robl,a5_5] using h2
         · simpa only [robl,a2_5] using h7
         · simpa only [robl,a3_5] using h0
     · have h6:1/2≤ bl4 w 6:=by
         have k:=opposite w sw 2;rw[a2_4] at k;linarith only[k,lt_of_not_ge h2]
       by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 3
         apply c2 (rot 3 w) n t a p h l
         · simpa only [robl,a0_3] using h3
         · simpa only [robl,a5_3] using h0
         · simpa only [robl,a2_3] using h5
         · simpa only [robl,a3_3] using h6
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 5
         apply c0 (rot 5 w) n t a p h l
         · simpa only [robl,a0_5] using h5
         · simpa only [robl,a1_5] using h6
         · simpa only [robl,a2_5] using h7
         · simpa only [robl,a3_5] using h0
 · have h4:1/2≤ bl4 w 4:=by
     have k:=opposite w sw 0;rw[a0_4] at k;linarith only[k,lt_of_not_ge h0]
   by_cases h1:1/2≤ bl4 w 1
   · by_cases h2:1/2≤ bl4 w 2
     · by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 1
         apply c0 (rot 1 w) n t a p h l
         · simpa only [robl,a0_1] using h1
         · simpa only [robl,a1_1] using h2
         · simpa only [robl,a2_1] using h3
         · simpa only [robl,a3_1] using h4
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 7
         apply c2 (rot 7 w) n t a p h l
         · simpa only [robl,a0_7] using h7
         · simpa only [robl,a5_7] using h4
         · simpa only [robl,a2_7] using h1
         · simpa only [robl,a3_7] using h2
     · have h6:1/2≤ bl4 w 6:=by
         have k:=opposite w sw 2;rw[a2_4] at k;linarith only[k,lt_of_not_ge h2]
       by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 1
         apply c2 (rot 1 w) n t a p h l
         · simpa only [robl,a0_1] using h1
         · simpa only [robl,a5_1] using h6
         · simpa only [robl,a2_1] using h3
         · simpa only [robl,a3_1] using h4
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 4
         apply c2 (rot 4 w) n t a p h l
         · simpa only [robl,a0_4] using h4
         · simpa only [robl,a5_4] using h1
         · simpa only [robl,a2_4] using h6
         · simpa only [robl,a3_4] using h7
   · have h5:1/2≤ bl4 w 5:=by
       have k:=opposite w sw 1;rw[a1_4] at k;linarith only[k,lt_of_not_ge h1]
     by_cases h2:1/2≤ bl4 w 2
     · by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 2
         apply c0 (rot 2 w) n t a p h l
         · simpa only [robl,a0_2] using h2
         · simpa only [robl,a1_2] using h3
         · simpa only [robl,a2_2] using h4
         · simpa only [robl,a3_2] using h5
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 2
         apply c2 (rot 2 w) n t a p h l
         · simpa only [robl,a0_2] using h2
         · simpa only [robl,a5_2] using h7
         · simpa only [robl,a2_2] using h4
         · simpa only [robl,a3_2] using h5
     · have h6:1/2≤ bl4 w 6:=by
         have k:=opposite w sw 2;rw[a2_4] at k;linarith only[k,lt_of_not_ge h2]
       by_cases h3:1/2≤ bl4 w 3
       · obtain ⟨n,t,a,p,h,l⟩:=rotated 3
         apply c0 (rot 3 w) n t a p h l
         · simpa only [robl,a0_3] using h3
         · simpa only [robl,a1_3] using h4
         · simpa only [robl,a2_3] using h5
         · simpa only [robl,a3_3] using h6
       · have h7:1/2≤ bl4 w 7:=by
           have k:=opposite w sw 3;rw[a3_4] at k;linarith only[k,lt_of_not_ge h3]
         obtain ⟨n,t,a,p,h,l⟩:=rotated 4
         apply c0 (rot 4 w) n t a p h l
         · simpa only [robl,a0_4] using h4
         · simpa only [robl,a1_4] using h5
         · simpa only [robl,a2_4] using h6
         · simpa only [robl,a3_4] using h7

end ErdosWagnerRich28

end

section
namespace ErdosWagnerRich28
open Finset WagnerEightLabels28 ErdosWagner28
def plan39 (w:Fin 8→ℚ):Prop:=∃q:Fin 8→ℚ,(∀j,0≤ q j ∧ q j≤ w j) ∧ (∑j,q j)=1/2 ∧ price q≤2*(39/2000)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price0_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 0)(cost:w 0*(1/2-tr w 0)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, (1/2-tr w 0), 0, 0, 0, 0]
  have low:0≤(1/2-tr w 0):=by have u:=alpha 0;linarith only[u]
  have cap:(1/2-tr w 0)≤ w 3:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 0*(1/2-tr w 0)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price0_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 0)(cost:w 3*(1/2-tr w 1)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![(1/2-tr w 1), w 1, w 2, w 3, 0, 0, 0, 0]
  have low:0≤(1/2-tr w 1):=by have u:=alpha 1;linarith only[u]
  have cap:(1/2-tr w 1)≤ w 0:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 3*(1/2-tr w 1)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price0_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 0≤1/2)(cost:w 0*w 3+(1/2-bl4 w 0)*(w 0+w 1)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, w 3, (1/2-bl4 w 0), 0, 0, 0]
  have low:0≤(1/2-bl4 w 0):=by linarith only[hi]
  have cap:(1/2-bl4 w 0)≤ w 4:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 5
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 0*w 3+(1/2-bl4 w 0)*(w 0+w 1)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price0_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 0≤1/2)(cost:w 0*w 3+(1/2-bl4 w 0)*(w 3+w 2)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, w 3, 0, 0, 0, (1/2-bl4 w 0)]
  have low:0≤(1/2-bl4 w 0):=by linarith only[hi]
  have cap:(1/2-bl4 w 0)≤ w 7:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 4
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 0*w 3+(1/2-bl4 w 0)*(w 3+w 2)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price1_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 1)(cost:w 1*(1/2-tr w 1)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, w 1, w 2, w 3, (1/2-tr w 1), 0, 0, 0]
  have low:0≤(1/2-tr w 1):=by have u:=alpha 1;linarith only[u]
  have cap:(1/2-tr w 1)≤ w 4:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 1*(1/2-tr w 1)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price1_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 1)(cost:w 4*(1/2-tr w 2)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, (1/2-tr w 2), w 2, w 3, w 4, 0, 0, 0]
  have low:0≤(1/2-tr w 2):=by have u:=alpha 2;linarith only[u]
  have cap:(1/2-tr w 2)≤ w 1:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 4*(1/2-tr w 2)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price1_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 1≤1/2)(cost:w 1*w 4+(1/2-bl4 w 1)*(w 1+w 2)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, w 1, w 2, w 3, w 4, (1/2-bl4 w 1), 0, 0]
  have low:0≤(1/2-bl4 w 1):=by linarith only[hi]
  have cap:(1/2-bl4 w 1)≤ w 5:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 6
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 1*w 4+(1/2-bl4 w 1)*(w 1+w 2)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price1_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 1≤1/2)(cost:w 1*w 4+(1/2-bl4 w 1)*(w 4+w 3)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![(1/2-bl4 w 1), w 1, w 2, w 3, w 4, 0, 0, 0]
  have low:0≤(1/2-bl4 w 1):=by linarith only[hi]
  have cap:(1/2-bl4 w 1)≤ w 0:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 5
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 1*w 4+(1/2-bl4 w 1)*(w 4+w 3)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price2_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 2)(cost:w 2*(1/2-tr w 2)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, w 2, w 3, w 4, (1/2-tr w 2), 0, 0]
  have low:0≤(1/2-tr w 2):=by have u:=alpha 2;linarith only[u]
  have cap:(1/2-tr w 2)≤ w 5:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 2*(1/2-tr w 2)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price2_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 2)(cost:w 5*(1/2-tr w 3)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, (1/2-tr w 3), w 3, w 4, w 5, 0, 0]
  have low:0≤(1/2-tr w 3):=by have u:=alpha 3;linarith only[u]
  have cap:(1/2-tr w 3)≤ w 2:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 5*(1/2-tr w 3)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price2_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 2≤1/2)(cost:w 2*w 5+(1/2-bl4 w 2)*(w 2+w 3)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, w 2, w 3, w 4, w 5, (1/2-bl4 w 2), 0]
  have low:0≤(1/2-bl4 w 2):=by linarith only[hi]
  have cap:(1/2-bl4 w 2)≤ w 6:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 7
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 2*w 5+(1/2-bl4 w 2)*(w 2+w 3)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price2_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 2≤1/2)(cost:w 2*w 5+(1/2-bl4 w 2)*(w 5+w 4)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, (1/2-bl4 w 2), w 2, w 3, w 4, w 5, 0, 0]
  have low:0≤(1/2-bl4 w 2):=by linarith only[hi]
  have cap:(1/2-bl4 w 2)≤ w 1:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 6
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 2*w 5+(1/2-bl4 w 2)*(w 5+w 4)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price3_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 3)(cost:w 3*(1/2-tr w 3)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, w 3, w 4, w 5, (1/2-tr w 3), 0]
  have low:0≤(1/2-tr w 3):=by have u:=alpha 3;linarith only[u]
  have cap:(1/2-tr w 3)≤ w 6:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 3*(1/2-tr w 3)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price3_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 3)(cost:w 6*(1/2-tr w 4)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, (1/2-tr w 4), w 4, w 5, w 6, 0]
  have low:0≤(1/2-tr w 4):=by have u:=alpha 4;linarith only[u]
  have cap:(1/2-tr w 4)≤ w 3:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 6*(1/2-tr w 4)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price3_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 3≤1/2)(cost:w 3*w 6+(1/2-bl4 w 3)*(w 3+w 4)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, w 3, w 4, w 5, w 6, (1/2-bl4 w 3)]
  have low:0≤(1/2-bl4 w 3):=by linarith only[hi]
  have cap:(1/2-bl4 w 3)≤ w 7:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 0
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 3*w 6+(1/2-bl4 w 3)*(w 3+w 4)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price3_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 3≤1/2)(cost:w 3*w 6+(1/2-bl4 w 3)*(w 6+w 5)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, (1/2-bl4 w 3), w 3, w 4, w 5, w 6, 0]
  have low:0≤(1/2-bl4 w 3):=by linarith only[hi]
  have cap:(1/2-bl4 w 3)≤ w 2:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 7
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 3*w 6+(1/2-bl4 w 3)*(w 6+w 5)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price4_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 4)(cost:w 4*(1/2-tr w 4)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, 0, w 4, w 5, w 6, (1/2-tr w 4)]
  have low:0≤(1/2-tr w 4):=by have u:=alpha 4;linarith only[u]
  have cap:(1/2-tr w 4)≤ w 7:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 4*(1/2-tr w 4)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price4_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 4)(cost:w 7*(1/2-tr w 5)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, 0, (1/2-tr w 5), w 5, w 6, w 7]
  have low:0≤(1/2-tr w 5):=by have u:=alpha 5;linarith only[u]
  have cap:(1/2-tr w 5)≤ w 4:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 7*(1/2-tr w 5)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price4_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 4≤1/2)(cost:w 4*w 7+(1/2-bl4 w 4)*(w 4+w 5)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![(1/2-bl4 w 4), 0, 0, 0, w 4, w 5, w 6, w 7]
  have low:0≤(1/2-bl4 w 4):=by linarith only[hi]
  have cap:(1/2-bl4 w 4)≤ w 0:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 1
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 4*w 7+(1/2-bl4 w 4)*(w 4+w 5)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price4_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 4≤1/2)(cost:w 4*w 7+(1/2-bl4 w 4)*(w 7+w 6)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![0, 0, 0, (1/2-bl4 w 4), w 4, w 5, w 6, w 7]
  have low:0≤(1/2-bl4 w 4):=by linarith only[hi]
  have cap:(1/2-bl4 w 4)≤ w 3:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 0
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 4*w 7+(1/2-bl4 w 4)*(w 7+w 6)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price5_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 5)(cost:w 5*(1/2-tr w 5)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![(1/2-tr w 5), 0, 0, 0, 0, w 5, w 6, w 7]
  have low:0≤(1/2-tr w 5):=by have u:=alpha 5;linarith only[u]
  have cap:(1/2-tr w 5)≤ w 0:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 5*(1/2-tr w 5)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price5_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 5)(cost:w 0*(1/2-tr w 6)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, 0, 0, 0, 0, (1/2-tr w 6), w 6, w 7]
  have low:0≤(1/2-tr w 6):=by have u:=alpha 6;linarith only[u]
  have cap:(1/2-tr w 6)≤ w 5:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 0*(1/2-tr w 6)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price5_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 5≤1/2)(cost:w 5*w 0+(1/2-bl4 w 5)*(w 5+w 6)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, (1/2-bl4 w 5), 0, 0, 0, w 5, w 6, w 7]
  have low:0≤(1/2-bl4 w 5):=by linarith only[hi]
  have cap:(1/2-bl4 w 5)≤ w 1:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 2
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 5*w 0+(1/2-bl4 w 5)*(w 5+w 6)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price5_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 5≤1/2)(cost:w 5*w 0+(1/2-bl4 w 5)*(w 0+w 7)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, 0, 0, 0, (1/2-bl4 w 5), w 5, w 6, w 7]
  have low:0≤(1/2-bl4 w 5):=by linarith only[hi]
  have cap:(1/2-bl4 w 5)≤ w 4:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 1
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 5*w 0+(1/2-bl4 w 5)*(w 0+w 7)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price6_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 6)(cost:w 6*(1/2-tr w 6)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, (1/2-tr w 6), 0, 0, 0, 0, w 6, w 7]
  have low:0≤(1/2-tr w 6):=by have u:=alpha 6;linarith only[u]
  have cap:(1/2-tr w 6)≤ w 1:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 6*(1/2-tr w 6)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price6_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 6)(cost:w 1*(1/2-tr w 7)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, 0, 0, 0, 0, (1/2-tr w 7), w 7]
  have low:0≤(1/2-tr w 7):=by have u:=alpha 7;linarith only[u]
  have cap:(1/2-tr w 7)≤ w 6:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 1*(1/2-tr w 7)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price6_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 6≤1/2)(cost:w 6*w 1+(1/2-bl4 w 6)*(w 6+w 7)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, (1/2-bl4 w 6), 0, 0, 0, w 6, w 7]
  have low:0≤(1/2-bl4 w 6):=by linarith only[hi]
  have cap:(1/2-bl4 w 6)≤ w 2:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 3
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 6*w 1+(1/2-bl4 w 6)*(w 6+w 7)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price6_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 6≤1/2)(cost:w 6*w 1+(1/2-bl4 w 6)*(w 1+w 0)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, 0, 0, 0, (1/2-bl4 w 6), w 6, w 7]
  have low:0≤(1/2-bl4 w 6):=by linarith only[hi]
  have cap:(1/2-bl4 w 6)≤ w 5:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 2
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 6*w 1+(1/2-bl4 w 6)*(w 1+w 0)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price7_0 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 7)(cost:w 7*(1/2-tr w 7)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, (1/2-tr w 7), 0, 0, 0, 0, w 7]
  have low:0≤(1/2-tr w 7):=by have u:=alpha 7;linarith only[u]
  have cap:(1/2-tr w 7)≤ w 2:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 7*(1/2-tr w 7)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price7_1 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:1/2≤ bl4 w 7)(cost:w 2*(1/2-tr w 0)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, 0, 0, 0, 0, (1/2-tr w 0)]
  have low:0≤(1/2-tr w 0):=by have u:=alpha 0;linarith only[u]
  have cap:(1/2-tr w 0)≤ w 7:=by
    have tot:=sw
    rw[sum8] at tot
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi ⊢
    linarith only[hi]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 2*(1/2-tr w 0)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price7_2 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 7≤1/2)(cost:w 7*w 2+(1/2-bl4 w 7)*(w 7+w 0)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, (1/2-bl4 w 7), 0, 0, 0, w 7]
  have low:0≤(1/2-bl4 w 7):=by linarith only[hi]
  have cap:(1/2-bl4 w 7)≤ w 3:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 4
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 7*w 2+(1/2-bl4 w 7)*(w 7+w 0)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem price7_3 (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)
 (hi:bl4 w 7≤1/2)(cost:w 7*w 2+(1/2-bl4 w 7)*(w 2+w 1)<39/2000):plan39 w:=by
  let q:Fin 8→ℚ:=![w 0, w 1, w 2, 0, 0, 0, (1/2-bl4 w 7), w 7]
  have low:0≤(1/2-bl4 w 7):=by linarith only[hi]
  have cap:(1/2-bl4 w 7)≤ w 6:=by
    have tot:=sw
    rw[sum8] at tot
    have c:=alpha 3
    simp only [bl4,tr,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7] at hi c ⊢
    linarith only[tot,c]
  refine ⟨q,?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ⟨low,cap⟩ | exact ⟨nn _,le_rfl⟩ | exact ⟨le_rfl,nn _⟩
  · simp [q,bl4,tr,Fin.sum_univ_succ];ring
  · have eq:price q=2*(w 7*w 2+(1/2-bl4 w 7)*(w 2+w 1)):=by
      norm_num [price,q,bl4,tr,adj,Fin.sum_univ_succ] <;> ring
    rw[eq];linarith only[cost]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem badIfNo (w:Fin 8→ℚ)(nn:∀j,0≤ w j)(sw:∑j,w j=1)(alpha:∀j,tr w j≤121/300)(no:¬plan39 w):HBad w∧LBad w:=by
 constructor
 · intro i hi;fin_cases i
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price0_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price0_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price1_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price1_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price2_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price2_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price3_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price3_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price4_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price4_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price5_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price5_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price6_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price6_1 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price7_0 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price7_1 w nn sw alpha hi h
 · intro i hi;fin_cases i
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price0_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price0_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price1_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price1_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price2_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price2_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price3_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price3_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price4_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price4_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price5_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price5_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price6_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price6_3 w nn sw alpha hi h
   · constructor
     · apply le_of_not_gt;intro h;apply no;exact price7_2 w nn sw alpha hi h
     · apply le_of_not_gt;intro h;apply no;exact price7_3 w nn sw alpha hi h

end ErdosWagnerRich28

end

section

namespace ErdosWagner28
open Finset
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem richScaled (m:Fin 8→ℚ)(N:ℚ)(hN:0<N)(hm:∑i,m i=N)
    (nn:∀i,0≤ m i)(ha:∀i,tri m i≤121/300*N)(hp:∀i:Fin 8,N^2/2000≤ m i*m (i+3)) :
    ∃z:Fin 8→ℚ,(∀i,0≤ z i ∧ z i≤1) ∧ (∑i,m i*z i)=N/2 ∧
    (∑i,∑j,if adj i j then (m i*z i)*(m j*z j) else 0)≤2*(39/2000)*N^2:=by
  let w(i:Fin 8):ℚ:=m i/N
  have sw:∑i,w i=1:=by simp only[w,←sum_div,hm,div_self (ne_of_gt hN)]
  have wn(i:Fin 8):0≤ w i:=div_nonneg (nn i) hN.le
  have wa(i:Fin 8):ErdosWagnerRich28.tr w i≤121/300:=by
    simp only [ErdosWagnerRich28.tr,w,← add_div]
    exact (div_le_iff₀ hN).mpr (ha i)
  have wp(i:Fin 8):1/2000≤ w i*w (i+3):=by
    simp only [w,div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos hN hN)).mpr
    nlinarith only [hp i]
  have yes:ErdosWagnerRich28.plan39 w:=by
    by_contra no
    obtain ⟨hb,hl⟩:=ErdosWagnerRich28.badIfNo w wn sw wa no
    exact ErdosWagnerRich28.impossible w wn sw wa wp hb hl
  obtain ⟨q,bq,eq,leq⟩:=yes
  let z(i:Fin 8):ℚ:=q i/w i
  have hpos(i:Fin 8):0<w i:=by
    by_contra no
    have e:w i=0:=le_antisymm (le_of_not_gt no) (wn i)
    have p:=wp i
    rw[e,zero_mul] at p
    norm_num at p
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
      N^2*price q≤ N^2*(2*(39/2000)):=mul_le_mul_of_nonneg_left leq (sq_nonneg _)
      _= _:=by ring

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem richCover (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (f:V→ Option (Fin 8))(N:ℚ)(hN:0<N)(hm:∑i:Fin 8,fibres f (some i)=N)
   (ha:∀i,tri (fun j=>fibres f (some j)) i≤121/300*N)
   (hp:∀i:Fin 8,N^2/2000≤ fibres f (some i)*fibres f (some (i+3)))
   (room:2*(39/2000)*N^2+err G f+touch G f/2≤(Fintype.card V:ℚ)^2/25) : half G:=by
  classical
  obtain ⟨z,box,mass,model⟩:=richScaled (fun i=>fibres f (some i)) N hN hm (fun i=>by dsimp[fibres];positivity) ha hp
  let p(v:V):ℚ:=val z (f v)
  have pb(v:V):0≤ p v ∧ p v≤1:=by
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
    unfold touch;rw[Finset.sum_div];apply sum_congr rfl;intro u _;rw[Finset.sum_div]
    apply sum_congr rfl;intro v _;split_ifs <;>norm_num
  rw[te]at acct
  have real:(∑u:V,∑v:V,if G.Adj u v then p u*p v else 0)≤2*((Fintype.card V:ℚ)^2/50):=by
    change (∑u:V,∑v:V,if G.Adj u v then p u*p v else 0)≤
      (∑i,∑j,if adj i j then (fibres f (some i)*z i)*(fibres f (some j)*z j) else 0)+err G f+touch G f/2 at acct
    linarith only [acct,model,room]
  obtain ⟨T,sz,le⟩:=kit.round G p ((Fintype.card V:ℚ)^2/50)
       (by positivity) pb pm.ge real
  refine ⟨T,sz,?_⟩
  exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only [le])

end ErdosWagner28

end

section
namespace ErdosWagner28
open Finset SimpleGraph
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem richEdit (kit:Kit) {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(noFive:¬∃(C:V→ Fin 5)(F:Finset (Sym2 V)), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2)
   (f:V→ Option (Fin 8))(room:500*(Fintype.card V:ℚ)*fibres f none+1000*err G f≤(Fintype.card V:ℚ)^2):half G:=by
  classical
  by_contra no
  let n:ℚ:=Fintype.card V;let r:=fibres f none;let E:=err G f
  change 500*n*r+1000*E≤ n^2 at room
  have n0:0<n:=by
    by_contra nn
    have q:Fintype.card V=0:=by
      have m:(Fintype.card V:ℚ)≤0:=le_of_not_gt nn
      exact_mod_cast (show (Fintype.card V:ℚ)=0 by linarith only [m,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)])
    letI : IsEmpty V:=Fintype.card_eq_zero_iff.mp q
    have e:=kit.count G (∅:Finset V)
    have c:((G.induce ((∅:Finset V):Set V)).edgeSet.ncard:ℚ)=0:=by
      simp only [Finset.univ_eq_empty,Finset.sum_empty] at e;linarith
    have cc:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by exact_mod_cast c
    apply no;refine ⟨∅,by simp[q],by rw[cc];simp⟩
  have r0:0≤ r:=by dsimp[r,fibres];positivity
  have e0:0≤ E:=by
    dsimp[E,err];apply sum_nonneg;intro _ _;apply sum_nonneg;intro _ _;split_ifs <;>norm_num
  have Nr:0<n-r:=by
    by_contra h
    have a:n≤ r:=by linarith only [le_of_not_gt h]
    nlinarith only [room,mul_nonneg n0.le (sub_nonneg.mpr a),sq_pos_of_pos n0,e0]
  have total:=fibresTotal f
  rw[Fintype.sum_option]at total
  have hN:(∑i:Fin 8,fibres f (some i))=n-r:=by change r+_=n at total;linarith
  obtain ⟨inc,tt⟩:=outsideIncidence G f (degBound kit G tri no)
  change incident G f≤(2/5)*n*r at inc
  change touch G f≤2*incident G f at tt
  have sN:(n-r)^2≤ n^2:=by
    nlinarith only [mul_nonneg r0 (show 0≤2*n-r by linarith only [Nr,n0])]
  have sub:25*errIn G f≤ n^2:=by
    change 25*E≤ _;nlinarith only [room,e0,mul_nonneg n0.le r0]
  have ha(i:Fin 8):ErdosWagner28.tri (fun j=>fibres f (some j)) i≤121/300*(n-r):=by
    have hh:=tripleSeed kit G tri no f sub i
    change 15*n*ErdosWagner28.tri (fun j=>fibres f (some j)) i≤6*n^2+50*E at hh
    by_contra noA
    nlinarith only [hh,room,mul_pos n0 (sub_pos.mpr (lt_of_not_ge noA)),mul_nonneg n0.le r0]
  have hp(i:Fin 8):(n-r)^2/2000≤ fibres f (some i)*fibres f (some (i+3)):=by
    by_contra noP
    obtain ⟨C,cost⟩:=chooseColor G f i false
    change badFive G C≤ E+2*(fibres f (some i))*(fibres f (some (i+3)))+(6/5)*incident G f at cost
    have charged:500*badFive G C≤ n^2:=by
      nlinarith only [room,inc,cost,lt_of_not_ge noP,sN,mul_nonneg n0.le r0]
    obtain ⟨F,clean,size⟩:=badEdges G C charged
    exact noFive ⟨C,F,clean,size⟩
  have payable:2*(39/2000)*(n-r)^2+E+touch G f/2≤ n^2/25:=by
    nlinarith only [sN,inc,tt,room,mul_nonneg n0.le r0]
  exact no (richCover kit G f (n-r) Nr hN ha hp payable)

end ErdosWagner28

end

section
/-!
# An unrestricted-site 1/1000 edge-deletion neighbourhood of the pentagon

If deleting at most n²/1000 actual edges of a finite triangle-free graph makes it
homomorphic to C5, then a set of floor(n/2) vertices spans at most n²/50 actual
edges. Arbitrarily unequal or empty fibres, missing legal edges, and concentrated
anomalies are permitted. This closes the whole 1/2000-to-1/1000 residual on the
parent. No other hypothesis of that residual is needed. It is not a solution of
the unrestricted sparse half conjecture.

Starting from the parent's ten fractional halves, retain rather than discard the
product of the two residual forbidden degrees along each missing edge. In the
independent neighbourhood of a maximum-forbidden-degree vertex, the total
forbidden degree is at most half the global ordered anomalous edge count. Apply
the sharp five-site covering inequality to the residual weights of this independent
neighbourhood to lower-bound the discarded product. An explicit two-moment
inequality now pays the mean cost; the inherited finite rounding is lossless.

Credit: the pentagon and seed ancestors @Need17Bread and @damred; @ashnewmanjones
for induced-edge counts and @bigdegenenergy (#260573) for finite rounding.
Related vertex-deletion profile work: @JinhyeokYun #309054; qualitative
stability: Norin and Yepremyan (arXiv:1311.5818). No priority claim.
-/
open Finset SimpleGraph
open scoped Classical
namespace ErdosGlobalPentagon1000
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem witnessUpper :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) :=by
  intro pentCycle defect missing witness
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have witnessUpper {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(d:ℕ)
   (degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d):
   (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w):=by
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have row0(u:V):0≤ row u:=sum_nonneg (fun _ _=> by dsimp[missing];split <;>norm_num)
   have drow(u:V):(∑v:V,defect G C u v)≤(d:ℚ):=by rw[defectRow];exact_mod_cast degree u
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have a: (∑u:V,∑v:V,defect G C u v*row u)≤(d:ℚ)*(∑u:V,row u):=by
     rw[mul_sum];apply sum_le_sum;intro u _;rw[←sum_mul]
     exact mul_le_mul_of_nonneg_right (drow u) (row0 u)
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>witnessPoint G tri C u v w)))
   simp_rw[rows]at top
   simp only[←mul_sum,sum_add_distrib]at top
   rw[sym]at top
   change _≤2*(d:ℚ)*(∑u:V,row u)
   linarith only[top,a]
  exact @witnessUpper

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic0 :
  ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9 :=by
  have slackQuartic0(t:ℝ)(lo:7/10≤ t):
   0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9:=by
   let s:ℝ:=119/100
   have a:0≤(10/9)*(t^2+2*s*t+3*s^2)-(79/21+10/9):=by dsimp only[s];nlinarith only[sq_nonneg t,lo]
   have h:=mul_nonneg (sq_nonneg (t-s)) a;dsimp only[s]at h
   nlinarith only[h,lo]
  exact @slackQuartic0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic1 :
  ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9 :=by
  have slackQuartic1(t:ℝ)(lo:7/10≤ t):
   0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9:=by
   let s:ℝ:=7/5
   have a:0≤(10/9)*(t^2+2*s*t+3*s^2)-((79/21)*(3/2)+10/9):=by dsimp only[s];nlinarith only[sq_nonneg t,lo]
   have h:=mul_nonneg (sq_nonneg (t-s)) a;dsimp only[s]at h
   nlinarith only[h,lo]
  exact @slackQuartic1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic :
  ∀ (t r:ℝ) (_lo:(7/10:ℝ)≤ t) (_r0:0≤ r) (_r1:r≤1), 0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9 :=by
  have slackQuartic0 : ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic0
  have slackQuartic1 : ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic1
  have slackQuartic(t r:ℝ)(lo:(7/10:ℝ)≤ t)(r0:0≤ r)(r1:r≤1):
   0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9:=by
   have a:=mul_nonneg (sub_nonneg.mpr r1) (slackQuartic0 t lo)
   have b:=mul_nonneg r0 (slackQuartic1 t lo)
   nlinarith only[a,b]
  exact @slackQuartic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackUnit :
  ∀ (t r X M U:ℝ) (_t0:0≤ t) (_r0:0≤ r) (_r1:r≤1) (_u0:0≤ U) (_high:M≤(79/21)*(1+r/2)) (_cheap:X≤2*t*M) (_full:t*X+U≤ t^2*M+1/2) (_slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U), X≤(83/20)*(1+r) :=by
  have slackQuartic : ∀ (t r:ℝ) (_lo:(7/10:ℝ)≤ t) (_r0:0≤ r) (_r1:r≤1), 0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic
  have slackUnit(t r X M U:ℝ)(t0:0≤ t)(r0:0≤ r)(r1:r≤1)(u0:0≤ U)
   (high:M≤(79/21)*(1+r/2))(cheap:X≤2*t*M)(full:t*X+U≤ t^2*M+1/2)
   (slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U):
   X≤(83/20)*(1+r):=by
   let H:ℝ:=(79/21)*(1+r/2)
   have h0:0≤ H:=by dsimp[H];linarith only[r0]
   have m1:=mul_le_mul_of_nonneg_left high t0
   have m2:=mul_le_mul_of_nonneg_left high (sq_nonneg t)
   by_cases small:t≤1/2
   · have b:=mul_le_mul_of_nonneg_right small h0
     dsimp only[H]at b
     nlinarith only[cheap,m1,b,r0]
   have tp:0<t:=by linarith only[lt_of_not_ge small]
   apply le_of_mul_le_mul_left (a:=t) _ tp
   by_cases low:t^2≤1/2
   · have t75:t≤3/4:=by
       by_contra! h
       nlinarith only[low,mul_pos (sub_pos.mpr h) (show 0<t+3/4 by linarith only[tp])]
     have a:=mul_le_mul_of_nonneg_right t75 h0
     have b:=mul_le_mul_of_nonneg_left a t0
     have c: (3/4)*H+1≤(83/20)*(1+r):=by dsimp only[H];linarith only[r0]
     have d:=mul_le_mul_of_nonneg_left c t0
     dsimp only[H]at b d
     nlinarith only[full,u0,m2,b,d,lt_of_not_ge small]
   have t7:(7/10:ℝ)≤ t:=by
     by_contra! h
     nlinarith only[lt_of_not_ge low,mul_pos (sub_pos.mpr h) (show 0<7/10+t by linarith only[tp])]
   have q:=slackQuartic t r t7 r0 r1
   have y:=slack (le_of_lt (lt_of_not_ge low))
   nlinarith only[full,m2,q,y]
  exact @slackUnit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem neighbourBudget :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (v:V) (b:V→ℚ) (_cost:∀u,b u=∑w:V,defect G C u w), (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2 :=by
  intro pentCycle defect optDef
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have neighbourBudget {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(v:V)(b:V→ℚ)(cost:∀u,b u=∑w:V,defect G C u w):
   (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2:=by
   let markN(u:V):ℚ:=if G.Adj v u then 1 else 0
   have entry(u w:V):markN u*defect G C u w+markN w*defect G C u w≤ defect G C u w:=by
     by_cases e:G.Adj u w
     · have nt:¬(G.Adj v u ∧ G.Adj v w):=fun h=>tri {v,u,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h.1,h.2,e⟩)
       have d0:0≤ defect G C u w:=by dsimp[defect];split <;>norm_num
       by_cases x:G.Adj v u <;>by_cases y:G.Adj v w <;>first|exact False.elim (nt ⟨x,y⟩)|simp[markN,x,y,d0]
     · simp[defect,e]
   have sy:(∑u:V,∑w:V,markN w*defect G C u w)=∑u:V,∑w:V,markN u*defect G C u w:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[defectSym G C w u]
   have fee:(∑u:V,∑w:V,markN u*defect G C u w)=∑u:V,if G.Adj v u then b u else 0:=by
     apply sum_congr rfl;intro u _;rw[←mul_sum,←cost];by_cases e:G.Adj v u <;>simp[markN,e]
   have s:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>entry u w))
   simp only[sum_add_distrib]at s;rw[sy,fee]at s;dsimp only[optDef];linarith only[s]
  exact @neighbourBudget

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackOutside :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (a:V→ℚ) (_ac:∀u,a u=if G.Adj v u then d-b u else 0) (i:Fin 5), d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i :=by
  intro pentCycle defect pm optDef siteWeight
  have betterRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.betterRow
  have cyclicRowCost : ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclicRowCost
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have neighbourBudget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (v:V) (b:V→ℚ) (_cost:∀u,b u=∑w:V,defect G C u w), (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2 := @ErdosGlobalPentagon1000.neighbourBudget
  have slackOutside {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(opt:∀K:V→ Fin 5,optDef G C≤ optDef G K)(v:V)(d:ℚ)(d0:0≤ d)
   (b:V→ℚ)(b0:∀u,0≤ b u)(cost:∀u,b u=∑w:V,defect G C u w)(peak:b v=d)
   (a:V→ℚ)(ac:∀u,a u=if G.Adj v u then d-b u else 0)(i:Fin 5):
   d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i:=by
   let f(j:Fin 5):ℚ:=if pentCycle (i+1) j=false then 1 else 0
   have optrow:=betterRow G C opt v (i+1)
   rw[←cost,peak]at optrow
   have bd:=neighbourBudget G tri C v b cost
   have point(u:V): d*(if G.Adj v u ∧ pentCycle (i+1) (C u)=false then (1:ℚ) else 0)-
            (if G.Adj v u then b u else 0)≤ a u*f (C u):=by
     rw[ac];dsimp only[f];by_cases e:G.Adj v u <;>by_cases c:pentCycle (i+1) (C u)=false <;>simp[e,c,b0 u]
   have z:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>point u)
   simp only[sum_sub_distrib,←mul_sum]at z
   rw[siteWeightFub C a f]at z
   change _≤∑j:Fin 5,siteWeight C a j*(if pentCycle (i+1) j=false then 1 else 0)at z
   rw[cyclicRowCost]at z
   nlinarith only[z,bd,mul_le_mul_of_nonneg_left optrow d0]
  exact @slackOutside

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem weightedSiteCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (a:V→ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
      ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0 :=by
  intro pentCycle siteWeight
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have weightedSiteCost {V:Type}[Fintype V](C:V→ Fin 5)(a:V→ℚ):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
      ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0:=by
   let g(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   let q:=siteWeight C a
   have ed(i j:Fin 5):(if pentCycle i j then q i*q j else 0)=q i*(q j*g i j):=by cases e:pentCycle i j <;>simp[g,e]
   have ed'(u v:V):(if pentCycle (C u) (C v) then a u*a v else 0)=a u*(a v*g (C u) (C v)):=by cases e:pentCycle (C u) (C v) <;>simp[g,e]
   change (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j else 0)=_
   simp_rw[ed,ed',←mul_sum]
   have inside(u:V):(∑v:V,a v*g (C u) (C v))=∑j:Fin 5,q j*g (C u) j:=siteWeightFub C a _
   simp_rw[inside];exact (siteWeightFub C a (fun i=>∑j:Fin 5,q j*g i j)).symm
  exact @weightedSiteCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackLower :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cap:∀u,b u≤ d) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (_th:optDef G C/2≤ d^2), 10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))) :=by
  intro pentCycle defect missing pm optDef siteWeight
  have sharpFiveCover : ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpFiveCover
  have slackOutside : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (a:V→ℚ) (_ac:∀u,a u=if G.Adj v u then d-b u else 0) (i:Fin 5), d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i := @ErdosGlobalPentagon1000.slackOutside
  have weightedSiteCost : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (a:V→ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
        ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0 := @ErdosGlobalPentagon1000.weightedSiteCost
  have slackLower {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(opt:∀K:V→ Fin 5,optDef G C≤ optDef G K)(v:V)(d:ℚ)(d0:0≤ d)
   (b:V→ℚ)(b0:∀u,0≤ b u)(cap:∀u,b u≤ d)(cost:∀u,b u=∑w:V,defect G C u w)(peak:b v=d)
   (th:optDef G C/2≤ d^2):
   10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))):=by
   let a(u:V):ℚ:=if G.Adj v u then d-b u else 0
   let q:=siteWeight C a
   have a0(u:V):0≤ a u:=by
     dsimp only[a]
     split
     · exact sub_nonneg.mpr (cap u)
     · exact le_rfl
   have q0(j:Fin 5):0≤ q j:=by
     change 0≤∑u:V,if C u=j then a u else 0
     apply sum_nonneg;intro u _;split
     · exact a0 u
     · exact le_rfl
   obtain ⟨i,_,best⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (pm q) univ_nonempty
   have cv:=sharpFiveCover q q0 i (fun j=>best j (mem_univ _))
   have lb:=slackOutside G tri C opt v d d0 b b0 cost peak a (fun _=>rfl) i
   change d^2-optDef G C/2≤(∑j:Fin 5,q j)-pm q i at lb
   have sq:=sq_le_sq' (by linarith only[lb,th]) lb
   have pt(u w:V):(if pentCycle (C u) (C w) then a u*a w else 0)≤ missing G C u w*((d-b u)*(d-b w)):=by
     have fee:0≤ missing G C u w*((d-b u)*(d-b w)):=by
       apply mul_nonneg _ (mul_nonneg (sub_nonneg.mpr (cap u)) (sub_nonneg.mpr (cap w)))
       dsimp only[missing];split <;>norm_num
     by_cases e:G.Adj v u
     · by_cases f:G.Adj v w
       · have no:¬G.Adj u w:=fun z=>tri {v,u,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,z⟩)
         by_cases cy:pentCycle (C u) (C w)=true <;>simp[a,e,f,no,cy,missing]
       · simpa[a,f]using fee
     · simpa[a,e]using fee
   have sumPt:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>pt u w))
   rw[←weightedSiteCost C a]at sumPt
   change (∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0)≤ _ at sumPt
   linarith only[cv,sq,sumPt]
  exact @slackLower

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackAccount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (m d:ℚ) (_d0:0≤ d) (_m0:0≤ m) (_each:∀j,m≤ wsum C j), d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
     (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
   d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2 :=by
  intro pentCycle defect diagonalDefect missing witness wsum
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingSym
  have missingMoment : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingMoment
  have slackAccount {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(m d:ℚ)(d0:0≤ d)(m0:0≤ m)(each:∀j,m≤ wsum C j):
   d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
     (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
   d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2:=by
   let b(u:V):ℚ:=∑v:V,defect G C u v
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have b0(u:V):0≤ b u:=sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
   have mi(u w:V):0≤ missing G C u w:=by dsimp[missing];split <;>norm_num
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have lhs(u v:V):m*(defect G C u v+diagonalDefect G C u v)≤
         defect G C u v*row u+defect G C u v*row v:=by
     rw[←rows];apply le_trans (witnessLower G C m m0 each u v);apply sum_le_sum;intro w _;exact witnessPoint G tri C u v w
   have tally:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>lhs u v))
   simp only[←mul_sum,sum_add_distrib]at tally;rw[sym]at tally
   let B:ℚ:=∑u:V,∑w:V,b u*missing G C u w
   have beq:(∑u:V,∑v:V,defect G C u v*row u)=B:=by
     apply sum_congr rfl;intro u _;rw[←sum_mul,←mul_sum]
   rw[beq]at tally
   have switch:(∑u:V,∑w:V,b w*missing G C u w)=B:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have endpoint(u w:V):d*(b u*missing G C u w)+d*(b w*missing G C u w)+missing G C u w*((d-b u)*(d-b w))≤
       d^2*missing G C u w+missing G C u w*(b u*b w):=by apply le_of_eq;ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>endpoint u w))
   simp only[sum_add_distrib,←mul_sum]at top;rw[switch]at top
   have bnd:=missingMoment G C b b0
   have sc:=mul_le_mul_of_nonneg_left tally d0
   have group:(∑u:V,b u*(∑w:V,missing G C u w))=B:=by dsimp only[B];simp only[mul_sum]
   rw[group]at top
   change d*B+d*B+(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w)))≤ _ at top
   change _≤(∑u:V,∑v:V,defect G C u v)^2/2 at bnd
   change d*m*_+(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w)))≤ _
   linarith only[top,sc,bnd]
  exact @slackAccount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackSplitReal :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (n D Z M d U:ℝ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M :=by
  intro ptr pm ratio
  have slackUnit : ∀ (t r X M U:ℝ) (_t0:0≤ t) (_r0:0≤ r) (_r1:r≤1) (_u0:0≤ U) (_high:M≤(79/21)*(1+r/2)) (_cheap:X≤2*t*M) (_full:t*X+U≤ t^2*M+1/2) (_slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U), X≤(83/20)*(1+r) := @ErdosGlobalPentagon1000.slackUnit
  have slackSplitReal(n D Z M d U:ℝ)(nn:0<n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)(m0:0≤ M)(u0:0≤ U)
   (small:500*D≤ n^2)(cheap:(93*n/500)*(D+Z)≤2*d*M)
   (price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2)
   (sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U):
   79*(D+Z/2)≤21*M:=by
   by_cases zero:D=0
   · subst D;linarith only[dz,zd,m0]
   have dp:0<D:=lt_of_le_of_ne (dz.trans zd) (Ne.symm zero)
   let p:=Real.sqrt D
   have pp:0<p:=Real.sqrt_pos.mpr dp
   have ps:p^2=D:=Real.sq_sqrt dp.le
   by_contra! h
   rw[←ps]at small cheap price sl h zd
   let m:ℝ:=93*n/500
   change m*(p^2+Z)≤2*d*M at cheap
   change d*m*(p^2+Z)+U≤ d^2*M+(p^2)^2/2 at price
   have r0:0≤ Z/p^2:=by positivity
   have r1:Z/p^2≤1:=(div_le_one (sq_pos_of_pos pp)).mpr zd
   have high:M/p^2≤(79/21)*(1+(Z/p^2)/2):=by field_simp[pp.ne'];nlinarith only[h]
   have cb:(m/p)*(1+Z/p^2)≤2*(d/p)*(M/p^2):=by field_simp[pp.ne'];nlinarith only[cheap]
   have pb:(d/p)*((m/p)*(1+Z/p^2))+U/p^4≤(d/p)^2*(M/p^2)+1/2:=by field_simp[pp.ne'];nlinarith only[price]
   have sb:(1/2:ℝ)≤(d/p)^2→(10/9)*((d/p)^2-1/2)^2≤ U/p^4:=by
     intro hu
     have base:p^2/2≤ d^2:=by
       rw[div_pow]at hu
       have ux:=(le_div_iff₀ (sq_pos_of_pos pp)).mp hu;linarith only[ux]
     have sh:=sl base
     field_simp[pp.ne'];nlinarith only[sh]
   have b:=slackUnit (d/p) (Z/p^2) ((m/p)*(1+Z/p^2)) (M/p^2) (U/p^4)
            (div_nonneg dd pp.le) r0 r1 (div_nonneg u0 (by positivity)) high cb pb sb
   have ratio:m/p≤83/20:=le_of_mul_le_mul_right b (show 0<1+Z/p^2 by linarith only[r0])
   have bound:=(div_le_iff₀ pp).mp ratio
   have mpos:0≤ m:=by dsimp[m];positivity
   have qb:=sq_le_sq' (show -((83/20)*p)≤ m by linarith only[pp,mpos]) bound
   dsimp only[m]at qb;nlinarith only[qb,small,sq_pos_of_pos pp]
  exact @slackSplitReal

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackSplitRat :
  ∀ (n D Z M d U:ℚ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M :=by
  have slackSplitReal : ∀ (n D Z M d U:ℝ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M := @ErdosGlobalPentagon1000.slackSplitReal
  have slackSplitRat(n D Z M d U:ℚ)(nn:0<n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)(m0:0≤ M)(u0:0≤ U)
   (small:500*D≤ n^2)(cheap:(93*n/500)*(D+Z)≤2*d*M)
   (price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2)
   (sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U):
   79*(D+Z/2)≤21*M:=by
   apply (Rat.cast_le (K:=ℝ)).mp
   push_cast
   refine slackSplitReal (n:ℝ) D Z M d U (by exact_mod_cast nn) (by exact_mod_cast dz) (by exact_mod_cast zd) (by exact_mod_cast dd) (by exact_mod_cast m0) (by exact_mod_cast u0) (by exact_mod_cast small) (by exact_mod_cast cheap) (by exact_mod_cast price) ?_
   intro h
   have h' : D/2≤ d^2 := by exact_mod_cast h
   exact_mod_cast sl h'
  exact @slackSplitRat

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem size1000 :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairGap
  have size1000(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4066*n)(j:Fin 5):
   1868*n≤10000*q j ∧ 10000*q j≤2198*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem ratio1000 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (t:Fin 5×Bool), (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partGap
  have size1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n := @ErdosGlobalPentagon1000.size1000
  have ratio1000(q:Fin 5→ℚ)(n:ℚ)(pos:0<n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4066*n)(t:Fin 5×Bool):
   (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size1000 q n total maxPair (ptr t);have hq:0<q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1,pos]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t),pos]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackHigh :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
   trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25) :=by
  intro ptr pick aw trialGram
  have slackHigh:∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
   trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25):=by decide +kernel
  exact @slackHigh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackLow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j :=by
  intro pentCycle ptr pick aw trialGram
  have slackLow:∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j:=by decide +kernel
  exact @slackLow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem slackPrices :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
   (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) :=by
  intro pentCycle ptr pick aw trialGram
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.gram48
  have slackHigh : ∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
     trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackHigh
  have slackLow : ∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j := @ErdosGlobalPentagon1000.slackLow
  have slackPrices(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0<q j)
   (lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)(fill:∀t,934*n/10000≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
   (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25):=by
   have rp(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have low:trialGram (fun _=>21/50) i j≤ trialGram r i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (lo t) i) (adaptMono t _ _ (lo t) j) (adaptNonneg t _ (by norm_num) j) (adaptNonneg t _ (rp t) i)
   have high:trialGram r i j≤ trialGram (fun _=>29/50) i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j) (adaptNonneg t _ (rp t) j) (adaptNonneg t _ (by norm_num) i)
   refine ⟨fun cy=>(slackLow i j cy).trans low,high.trans (slackHigh i j).1,?_,high.trans (slackHigh i j).2⟩
   let N:ℚ:=(55/4)*(934*n/10000)
   have eq:4*N/55=934*n/10000:=by dsimp[N];ring
   have h:=gram48 q N r pos rp (fun t=>(hi t).trans (by norm_num)) (fun t=>by rw[eq];exact fill t) i j
   rw[eq]at h;exact h.1
  exact @slackPrices

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem roundSlackTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap
  have roundSlackTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→ V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a(t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have W(t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt(u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A(t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;>simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G
        (fun v=>a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (le_trans (hi t) (by norm_num)) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundSlackTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem heavierSlackNumbers :
  ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:1000*e≤ n^2) (_heavy:4066*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 :=by
  have heavierSlackNumbers(n m e:ℚ)(nn:0≤ n)(fee:1000*e≤ n^2)(heavy:4066*n≤10000*m):
   e+m*(n/2-m)/2≤ n^2/50:=by
   have z1:0≤ m-4066*n/10000:=by linarith only[heavy]
   have z2:0≤ m+4066*n/10000-n/2:=by linarith only[heavy,nn]
   nlinarith only[fee,mul_nonneg z1 z2,sq_nonneg n]
  exact @heavierSlackNumbers

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem heavierSlack :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:500*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect pm wsum pairSites optDef
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairSitesMass
  have pairOptEdges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairOptEdges
  have heavierSlackNumbers : ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:1000*e≤ n^2) (_heavy:4066*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 := @ErdosGlobalPentagon1000.heavierSlackNumbers
  have heavierSlack {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(cap:500*optDef G C≤(Fintype.card V:ℚ)^2)
   (i:Fin 5)(heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:4066*(Fintype.card V:ℚ)≤10000*S.card:=by rw[pairSitesMass];exact heavy
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairOptEdges G C i T ts
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[cap,e,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply heavierSlackNumbers _ _ _ (by positivity) _ h
   linarith only[cap,pairOptEdges G C i S (Subset.rfl)]
  exact @heavierSlack

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem paySlack :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum trialGram
  have slackPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
     (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackPrices
  have roundSlackTrials : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
         50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.roundSlackTrials
  have paySlack {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ℚ)(lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)
   (each:∀j,0<wsum C j)(fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (P:Fin 5→ Fin 5→ℚ)(legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j)
   (budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   apply roundSlackTrials G C r lo hi reach (fun u v=>P (C u) (C v)*missing G C u v)
      (fun u v=>158*defect G C u v+79*diagonalDefect G C u v)
   · intro u v
     have gr:=slackPrices (wsum C) (Fintype.card V) r each lo hi fill (C u) (C v)
     by_cases e:G.Adj u v
     · have mi:missing G C u v=0:=by simp[missing,e]
       rw[if_pos e,mi,mul_zero,add_zero]
       by_cases c:pentCycle (C u) (C v)=true
       · have d:defect G C u v=0:=by simp[defect,c]
         rw[d,if_pos c];have h:0≤ diagonalDefect G C u v:=by dsimp[diagonalDefect];split <;>norm_num
         linarith only[h]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using c
         have d:defect G C u v=1:=if_pos ⟨e,cc⟩
         rw[d,if_neg c];have h:=gr.2.2.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨e,sm⟩;rw[di];rw[if_pos sm]at h;linarith only[h]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at h;linarith only[h]
     · by_cases c:pentCycle (C u) (C v)=true
       · simpa[e,c,missing,defect,diagonalDefect]using legal (C u) (C v) c
       · simp[e,c,missing,defect,diagonalDefect]
   · simpa only[sum_add_distrib,←mul_sum]using budget
  exact @paySlack

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem fullPentagon1000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:500*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing witness ptr pick aw pm wsum ratio optDef trialGram
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclLoop
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have witnessUpper : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
          2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) := @ErdosGlobalPentagon1000.witnessUpper
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have pickLabel : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pickLabel
  have nearRowSharp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nearRowSharp
  have slackLower : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cap:∀u,b u≤ d) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (_th:optDef G C/2≤ d^2), 10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))) := @ErdosGlobalPentagon1000.slackLower
  have slackAccount : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (m d:ℚ) (_d0:0≤ d) (_m0:0≤ m) (_each:∀j,m≤ wsum C j), d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
       (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
     d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2 := @ErdosGlobalPentagon1000.slackAccount
  have slackSplitRat : ∀ (n D Z M d U:ℚ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M := @ErdosGlobalPentagon1000.slackSplitRat
  have size1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n := @ErdosGlobalPentagon1000.size1000
  have ratio1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (t:Fin 5×Bool), (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @ErdosGlobalPentagon1000.ratio1000
  have slackPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
     (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackPrices
  have heavierSlack : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:500*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.heavierSlack
  have paySlack : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
        ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.paySlack
  have fullPentagon1000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(K:V→ Fin 5)
   (edits:500*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   have pos:0<n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap0:500*optDef G K≤ n^2:=by dsimp only[optDef,n];simp_rw[defectRow];exact_mod_cast edits
   obtain ⟨C,c0,opt⟩:=pickLabel G K
   have cap:500*optDef G C≤ n^2:=by linarith only[c0,cap0]
   let q:Fin 5→ℚ:=wsum C
   by_cases big:∃i:Fin 5,4066*n≤10000*pm q i
   · obtain ⟨i,h⟩:=big;exact heavierSlack G tri C cap i h
   have small(i:Fin 5):10000*pm q i≤4066*n:=le_of_lt (lt_of_not_ge (fun e=>big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   let r:=ratio q n
   have z:=ratio1000 q n pos all small
   have each(j:Fin 5):0<q j:=by linarith only[(size1000 q n all small j).1,pos]
   have fill(t:Fin 5×Bool):934*n/10000≤ r t*q (ptr t):=by dsimp only[r];rw[(z t).2.2];linarith only[small t.1]
   have prices:=slackPrices q n r each (fun t=>(z t).1) (fun t=>(z t).2.1) fill
   let D:ℚ:=optDef G C
   let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑v:V,missing G C u v
   let b(u:V):ℕ:=((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card
   have : Nonempty V:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
   obtain ⟨v,_,degree⟩:=Finset.exists_max_image (univ:Finset V) b univ_nonempty
   let d:=b v
   have hsq:=nearRowSharp G tri C opt v
   rw[defectRow]at hsq;change 10*(d:ℚ)^2≤9*M at hsq
   have z0:0≤ Z:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[diagonalDefect];split <;>norm_num
   have zd:Z≤ D:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro w _
     by_cases e:G.Adj u w
     · by_cases sm:C u=C w
       · have cc:pentCycle (C u) (C w)=false:=by rw[sm,cyclLoop]
         simp[diagonalDefect,defect,e,sm,cyclLoop]
       · simp[diagonalDefect,sm];dsimp[defect];split <;>norm_num
     · simp[diagonalDefect,defect,e]
   have kg(j:Fin 5):93*n/500≤ wsum C j:=by linarith only[(size1000 q n all small j).1,pos]
   let br(u:V):ℚ:=∑w:V,defect G C u w
   let U:ℚ:=∑u:V,∑w:V,missing G C u w*(((d:ℚ)-br u)*((d:ℚ)-br w))
   have b0(u:V):0≤ br u:=sum_nonneg fun w _=>by dsimp only[defect];split <;>norm_num
   have bc(u:V):br u≤(d:ℚ):=by dsimp only[br];rw[defectRow];exact_mod_cast degree u (mem_univ _)
   have bv:br v=(d:ℚ):=by dsimp only[br];rw[defectRow]
   have miss(u w:V):0≤ missing G C u w:=by dsimp only[missing];split <;>norm_num
   have m0:0≤ M:=sum_nonneg fun u _=>sum_nonneg fun w _=>miss u w
   have un:0≤ U:=sum_nonneg fun u _=>sum_nonneg fun w _=>mul_nonneg (miss u w) (mul_nonneg (sub_nonneg.mpr (bc u)) (sub_nonneg.mpr (bc w)))
   have lower:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V))
      (fun w _=>witnessLower G C (93*n/500) (by positivity) kg u w))
   have cheap:=le_trans lower (witnessUpper G tri C d (fun u=>degree u (mem_univ _)))
   simp only[←mul_sum,sum_add_distrib]at cheap
   change (93*n/500)*(D+Z)≤2*(d:ℚ)*M at cheap
   have fee:=slackAccount G tri C (93*n/500) d (Nat.cast_nonneg _) (by positivity) kg
   change (d:ℚ)*(93*n/500)*(D+Z)+U≤(d:ℚ)^2*M+D^2/2 at fee
   have tail:D/2≤(d:ℚ)^2→10*((d:ℚ)^2-D/2)^2≤9*U:=fun z=>slackLower G tri C opt v d (Nat.cast_nonneg _) br b0 bc (fun _=>rfl) bv z
   have direct:=slackSplitRat n D Z M d U pos z0 zd (Nat.cast_nonneg _) m0 un cap cheap fee tail
   apply paySlack G C r (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2) (fun _ _=>42)
   · intro i j c;linarith only[(prices i j).1 c]
   · simp only[←mul_sum];change 158*D+79*Z≤42*M;linarith only[direct]
  exact @fullPentagon1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem globalEditSet1000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) (_small:1000*F.card≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle
  have countGlobalEdits : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.countGlobalEdits
  have fullPentagon1000 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:500*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.fullPentagon1000
  have globalEditSet1000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→ Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u)
   (small:1000*F.card≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   apply fullPentagon1000 G tri C
   have h:=countGlobalEdits G C F cover;omega
  exact @globalEditSet1000

end ErdosGlobalPentagon1000
end

section
namespace ErdosWagner28
open Finset SimpleGraph
/- Removing r vertices and k additional edges to reach any Wagner-homomorphic remainder suffices if 500nr+2000k≤ n². The sum in err counts both directions. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem richUnconditional {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V) [DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(f:V→ Option (Fin 8))(room:500*(Fintype.card V:ℚ)*fibres f none+1000*err G f≤(Fintype.card V:ℚ)^2):half G:=by
  classical
  let kit:Kit:=⟨@OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to,
      @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_mark,
      @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount,
      @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges,
      @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed⟩
  by_cases near:∃(C:V→ Fin 5)(F:Finset (Sym2 V)), (∀u v,G.Adj u v→ s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2
  · obtain ⟨C,F,co,sm⟩:=near
    exact ErdosGlobalPentagon1000.globalEditSet1000 G tri C F co sm
  · exact richEdit kit G tri near f room

end ErdosWagner28

end
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1
open Finset SimpleGraph
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.H1 :=by
  classical
  unfold OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.H1
  intro V inst eq G dec tri
  intro wAdj wIn wGood score f _positive lim
  let r:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.fibres f none
  let E:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.err G f
  let n:ℚ:=Fintype.card V
  have fee:E=(∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then (1:ℚ) else 0):=by
    dsimp only [E,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.err]
    apply Finset.sum_congr rfl;intro u _
    apply Finset.sum_congr rfl;intro v _
    by_cases edge:G.Adj u v
    · cases hu:f u <;> cases hv:f v <;> simp [hu,hv,edge,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.inside,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.valid,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.adj,wIn,wGood,wAdj]
    · simp [edge]
  have mag:r=((Finset.univ.filter (fun v=>f v=none)).card:ℚ):=by
    dsimp only [r,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.fibres]
  have c:2000*n*r+6000*E≤2*n^2:=by rw[fee,mag];exact lim
  have er:0≤ E:=by
    dsimp[E,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.err];apply Finset.sum_nonneg;intro _ _
    apply Finset.sum_nonneg;intro _ _;split_ifs <;>norm_num
  have rr:0≤ r:=by dsimp[r,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.fibres];positivity
  have nn:0≤ n:=by dsimp[n];positivity
  have b:500*n*r+1000*E≤ n^2:=by nlinarith only[c,er,mul_nonneg nn rr]
  obtain ⟨T,sz,le⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H1.ErdosWagner28.richUnconditional G tri f b
  exact ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,le⟩
