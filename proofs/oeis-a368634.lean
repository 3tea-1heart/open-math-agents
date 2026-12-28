import OMAStatements.S_oeis_a368634
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries OMA.S_oeis_a368634
abbrev S := PowerSeries (ZMod 2)

-- In characteristic two A² = A - X characterizes the desired support
-- in positive degrees, by halving an even degree at each step.
theorem support {A : S} (h : A^2 = A-X) (n : ℕ) (p : 0<n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n=2^k := by
  have sq : expand 2 (by decide) A = A^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=A))
  have t : A=expand 2 (by decide) A + X := (sub_eq_iff_eq_add.mp (sq.trans h).symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) t
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases l : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg l,add_zero] at e
    by_cases d : 2 ∣ n
    · rw [if_pos d] at e
      rw [e]
      have t₁ := ih (n/2) (by omega) (by omega)
      refine t₁.trans ?_
      constructor
      · rintro ⟨k,w⟩; exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,w⟩
        · simp [l] at w
        rw [pow_succ] at w; exact ⟨k,by omega⟩
    · rw [if_neg d] at e
      rw [e]
      constructor
      · intro z; contradiction
      rintro ⟨_|k,w⟩
      · simp [l] at w
      rw [pow_succ] at w
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a368634.main := by
  intro A h n
  -- The change of sign is twice the odd part, hence after squaring
  -- the correction vanishes modulo four.
  let P := mk fun i => if Odd i then coeff i A else 0
  have e : negArg A = A-2*P := by
    ext i
    rw [two_mul,map_sub,map_add]
    rcases Nat.even_or_odd i with t|t
    · simp [negArg,P,t.neg_one_pow,Nat.not_odd_iff_even.mpr t]
    · simp [negArg,P,t.neg_one_pow,t]
  have a : A = 1+X*(A^2+2*(A*P-P^2)) := by
    apply mul_left_cancel₀ (by intro u; have t := congrArg constantCoeff u; rw [map_ofNat,map_zero] at t; norm_num at t : (2 : PowerSeries ℤ)≠0)
    unfold IsA368634 at h
    rw [h,e]
    ring
  let φ := map (Int.castRingHom (ZMod 2))
  have b := congrArg φ a
  have z : (2 : S)=0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
  simp only [map_add,map_mul,map_one,show φ X=X by rw [show φ=map (Int.castRingHom (ZMod 2)) by rfl,map_X],map_pow,map_ofNat,z,zero_mul,add_zero] at b
  have sq : (X*φ A)^2=X*φ A-X := by
    rw [mul_pow]
    calc
      _ = X*(1+X*(φ A)^2)-X := by ring
      _ = _ := by rw [← b]
  have q := support sq (n+1) (by omega)
  rw [coeff_succ_X_mul,coeff_map] at q
  change ((coeff n A:ℤ) : ZMod 2)=1 ↔ _ at q
  rw [← Int.odd_iff,← ZMod.intCast_eq_one_iff_odd,q]
  exact exists_congr fun k => by have := Nat.two_pow_pos k; omega
