import OMAReductions.R_oeis_a392283_R1_H2_R1
import Mathlib

open OMA.S_oeis_a392283

-- Credit: @mattdax
-- Source: https://oeis.org/A392283 and https://oeis.org/A039777.
-- Statement by @gblacher2; finite reduction by @walterreade.
-- The exact finite interval is checked in Lean's kernel. The only nonvacuous
-- candidate is 285; its totient is 144 and 284 = 2^2 * 71.
private theorem finite_candidates : ∀ i : Fin 310,
    9 < i.val → 3 ≤ i.val.primeFactors.card → i.val % 2 = 1 →
    2 * i.val.totient ≤ i.val + 3 → i.val.totient ∣ i.val + 3 →
    i.val = 285 := by decide +kernel

private theorem candidate285 : satisfiesA039777 285 := by
  unfold satisfiesA039777
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a392283_R1_H2_R1.H1 := by
  intro m hm hbound hcard hodd hphi hdvd
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
  have he := finite_candidates ⟨m, by omega⟩ hm hcard hmod hphi hdvd
  change m = 285 at he
  rw [he]
  exact candidate285
