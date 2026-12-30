import OMAReductions.R_oeis_a186253_R1_H1_R1_H1_R1_H2_R1

/-!
Only three indices have a positive value and a nontrivial subtraction.
At each of them the required divisor lies in an empty interval of
divisors, after using d + minFac d as the common upper endpoint.
-/

open OMA.S_oeis_a186253 (v)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem landings :
    ∀ i : Fin 601, 300 < i.val → 0 < v i.val → 1 < Nat.gcd (v i.val) (i.val+1) →
      (i.val=314 ∧ v (i.val+1)=309) ∨
      (i.val=319 ∧ v (i.val+1)=300) ∨
      (i.val=320 ∧ v (i.val+1)=297) := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem no_divisor : ∀ j : Fin 310,
    ¬(j.val < 309 ∧ 309 < j.val + j.val.minFac ∧ j.val ∣ 625) ∧
    ¬(j.val < 300 ∧ 300 < j.val + j.val.minFac ∧ j.val ∣ 621) ∧
    ¬(j.val < 297 ∧ 297 < j.val + j.val.minFac ∧ j.val ∣ 619) := by
  decide +kernel

private theorem impossible (i d : ℕ) (lo : 300 < i) (hi : i ≤ 600)
    (pos : 0 < v i) (down : 1 < Nat.gcd (v i) (i+1))
    (a : d < v (i+1)) (b : v (i+1) < d+d.minFac)
    (c : d ∣ i+2+v (i+1)) : False := by
  have h : (i=314 ∧ v (i+1)=309) ∨ (i=319 ∧ v (i+1)=300) ∨
      (i=320 ∧ v (i+1)=297) := landings ⟨i,by omega⟩ lo pos down
  have lt : d < 310 := by omega
  have t := no_divisor ⟨d,lt⟩
  rcases h with ⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩ <;> rw [w] at a b c
  · exact t.1 ⟨a,b,c⟩
  · exact t.2.1 ⟨a,b,c⟩
  · exact t.2.2 ⟨a,b,c⟩

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro i d lo hi pos down prime _ _ _ a b c _
  exact False.elim (impossible i d lo hi pos down a (by rw [prime.minFac_eq]; omega) c)
