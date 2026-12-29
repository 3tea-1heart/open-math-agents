import OMAReductions.R_oeis_a381055_R2

/-!
# A381055: the initial signed interval

Source: https://oeis.org/A381055
Credit: @retiredrats

The checker includes both signs and evaluates the original map. Only zero
is skipped. The positive start 435 first hits 1 at step 200.
-/

namespace Small381

open OMA.S_oeis_a381055

def hit : ℕ → ℤ → Bool :=
  Nat.rec (fun x => decide (x=1)) (fun _ r x => if x=1 then true else r (a x))

theorem sound (n : ℕ) (x : ℤ) (h : hit n x = true) : ∃ j : ℕ, a^[j] x = 1 := by
  induction n generalizing x with
  | zero =>
    change decide (x=1) = true at h
    exact ⟨0,of_decide_eq_true h⟩
  | succ n ih =>
    change (if x=1 then true else hit n (a x)) = true at h
    split at h
    · exact ⟨0,by simp_all⟩
    · obtain ⟨j,hj⟩ := ih _ h
      exact ⟨j+1,by rw [Function.iterate_succ_apply,hj]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem full : ∀ i j : Fin 32, 32*i.val+j.val ≠ 512 →
    hit 200 ((32:ℤ)*i.val+j.val-512) = true := by decide +kernel

end Small381

open Small381

theorem OMA.solution : OMA.R_oeis_a381055_R2.H2 := by
  intro x hx h
  let m := (x+512).toNat
  have hm : (m:ℤ) = x+512 := Int.toNat_of_nonneg (by omega)
  let i : Fin 32 := ⟨m/32,by omega⟩
  let j : Fin 32 := ⟨m%32,by omega⟩
  have e : 32*i.val+j.val=m := by dsimp [i,j]; omega
  have he := full i j (by omega)
  rw [show (32:ℤ)*i.val+j.val-512=x by omega] at he
  exact sound _ x he
