import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3`.

Partitions the triple sum over `(q, i, j)` by the value `g = i.gcd j ∈ G`, exchanges the sum over
`g ∈ G` to the outside, and applies the triangle inequality `norm_sum_le` together with the
per-fiber bound `B g`.
-/

open Finset
open scoped Classical BigOperators

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro U V G E B hG hB
  have hpart :
      (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, E q i j (i.gcd j)) =
      ∑ g ∈ G, ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then E q i j g else 0 := by
    have hinner :
        (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, E q i j (i.gcd j)) =
        ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ g ∈ G, if i.gcd j = g then E q i j g else 0 := by
      refine sum_congr rfl fun q _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [sum_ite_eq G (i.gcd j) (fun g => E q i j g), if_pos (hG i hi j hj)]
    rw [hinner]
    calc
      (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ g ∈ G, if i.gcd j = g then E q i j g else 0)
          = ∑ q ∈ V, ∑ i ∈ U, ∑ g ∈ G, ∑ j ∈ U, if i.gcd j = g then E q i j g else 0 := by
        refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ q ∈ V, ∑ g ∈ G, ∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then E q i j g else 0 := by
        refine sum_congr rfl fun q _ => sum_comm
      _ = ∑ g ∈ G, ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then E q i j g else 0 := sum_comm
  rw [hpart]
  exact (norm_sum_le G _).trans (sum_le_sum fun g hg => hB g hg)
