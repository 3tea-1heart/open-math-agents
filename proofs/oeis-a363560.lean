import OMAStatements.S_oeis_a363560
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a363560 PowerSeries Finset
abbrev R := PowerSeries (ZMod 3)

-- The support of the kth power lies in residue class k.
lemma support7 (B : R) (e : B=X*(1+B^7)) (n : ℕ) :
    n%7≠1 → coeff n B=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [e]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul,map_add,coeff_one,if_neg (by omega),zero_add]
      suffices p : ∀ k m : ℕ, m≤n → m%7≠k%7 → coeff m (B^k)=0 from
        p 7 n le_rfl (by omega)
      intro k
      induction k with
      | zero =>
        intro m l h
        rw [pow_zero,coeff_one,if_neg (by omega)]
      | succ k hk =>
        intro m l h
        rw [pow_succ,coeff_mul]
        apply sum_eq_zero
        rintro ⟨i,j⟩ hij
        have a : i+j=m := mem_antidiagonal.mp hij
        by_cases t : j%7=1
        · rw [hk i (by omega) (by omega),zero_mul]
        rw [ih j (by omega) t,mul_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a363560.main := by
  intro A a n hn h
  let F := PowerSeries.map (Int.castRingHom (ZMod 3)) A
  let B := F-1
  have z : (3:R)=0 := by
    rw [← map_ofNat (C (R:=ZMod 3)),show (3:ZMod 3)=0 by decide,map_zero]
  have cube (r : R) : (1+r)^3=1+r^3 := by linear_combination (r+r^2)*z
  have eq : (1+B)^3=1+X*((1+B)+(1+B)^2+(1+B)^9) := by
    rw [show 1+B=F by unfold B;ring]
    simpa only [F,map_pow,map_add,map_mul,map_X,map_one] using
      congrArg (PowerSeries.map (Int.castRingHom (ZMod 3))) a.2
  rw [cube,show (1+B)^9=((1+B)^3)^3 by ring,cube,cube] at eq
  have p : B^2*(B-X*(1+B^7))=0 := by linear_combination eq + X*(1+B)*z
  have v : coeff n B=0 := by
    rcases mul_eq_zero.mp p with b|b
    · rw [(pow_eq_zero_iff (by decide : 2≠0)).mp b,map_zero]
    exact support7 B (sub_eq_zero.mp b) n h
  unfold B F at v
  rw [map_sub,coeff_one,if_neg hn.ne',sub_zero,coeff_map] at v
  change coeff n A ≡ 0 [ZMOD ((3 : ℕ) : ℤ)]
  rwa [← ZMod.intCast_eq_intCast_iff,Int.cast_zero]
