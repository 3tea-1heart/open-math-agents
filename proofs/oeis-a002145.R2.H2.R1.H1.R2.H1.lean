import OMAReductions.R_oeis_a002145_R2_H2_R1_H1_R2
import Mathlib

-- Credit: @TheBeems
-- Source: https://oeis.org/A002145
private def witnesses : List ℕ := [5, 61, 13, 5, 73, 13, 17, 109, 5, 29, 13, 17, 5, 109, 13, 5, 37, 5, 17, 13, 17, 5, 61, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 5, 17, 13, 17, 29, 61, 5, 41, 13, 17, 53, 97, 5, 5, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 13, 5, 61, 5, 17, 13, 17, 29, 97, 5, 5, 13, 13, 17, 109, 5, 5, 13, 13, 17, 73, 29, 29, 37, 37, 41, 73, 53, 5, 61, 5, 5, 13, 13, 5, 109, 13, 17, 37, 37, 5, 109, 13, 17, 61, 5, 29, 13, 5, 5, 13, 5, 17, 13, 5, 29, 13, 17, 5, 37, 13, 5, 37, 5, 17, 13, 17, 29, 61, 5, 5, 13, 13, 5, 97, 5, 17, 13, 5, 29, 13, 17, 41, 37, 5, 53, 13, 17, 113, 61, 29, 5, 37, 13, 5, 73, 5, 17, 13, 5, 5, 13, 13, 5, 37, 5, 17, 13, 5, 29, 13, 17, 41, 37, 29, 5, 37, 13, 5, 61, 5, 5, 13, 13, 17, 73, 5, 29, 13, 17, 41, 97, 29, 53, 37, 41, 5, 73, 13, 5, 61, 5, 17, 13, 17, 29, 109]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem certificate : ∀ i : Fin 224,
    let e := 4*i.val+514
    let r := witnesses.getD i.val 0
    r < e+1 ∧ r.Prime ∧ r%4=1 ∧ (e-r).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002145_R2_H2_R1_H1_R2.H1 := by
  intro e hlo hhi hmod
  have h : (e-514)/4 < 224 := by omega
  let i : Fin 224 := ⟨(e-514)/4,h⟩
  have he : 4*i.val+514 = e := by dsimp [i]; omega
  obtain ⟨hr,hp,hm,hq⟩ := certificate i
  rw [he] at hr hq
  exact ⟨_, Finset.mem_range.mpr hr, hp, hm, hq⟩

