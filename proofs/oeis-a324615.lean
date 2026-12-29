import OMAStatements.S_oeis_a324615
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

namespace OMA.P_oeis_a324615

open OMA.S_oeis_a324615

private lemma zmod2_ps_two : (2 : (ZMod 2)⟦X⟧) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (C (R := ZMod 2)), h, map_zero]

private lemma coeff_sq_zmod2 (f : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have h : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, coeff_expand]
  simp only [even_iff_two_dvd]

private lemma prod_one_add_kX_mod2 (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, ((1 : (ZMod 2)⟦X⟧) + (k : (ZMod 2)⟦X⟧) * X)) =
      ((1 : (ZMod 2)⟦X⟧) + X) ^ ((m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    by_cases hodd : (m + 1) % 2 = 1
    · have hk : ((m + 1 : ℕ) : (ZMod 2)⟦X⟧) = 1 := by
        rw [← map_natCast (C (R := ZMod 2)), ← ZMod.natCast_mod, hodd]; simp
      rw [hk, one_mul, show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega, pow_succ']
    · have hev : (m + 1) % 2 = 0 := by omega
      have hk : ((m + 1 : ℕ) : (ZMod 2)⟦X⟧) = 0 := by
        rw [← map_natCast (C (R := ZMod 2)), ← ZMod.natCast_mod, hev]; simp
      rw [hk, zero_mul, add_zero, one_mul, show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]

/-- A truncation beyond the degree under consideration gives the same
    coefficient, even after multiplication by a fixed power series. -/
private lemma shift (T : ℕ → (ZMod 2)⟦X⟧) (Q f : (ZMod 2)⟦X⟧) (d : ℕ)
    (low : ∀ m n : ℕ, n < m → coeff n (T m) = 0)
    (sum : ∀ n, ∑ m ∈ Finset.range (n+1), coeff n (T m) = coeff n f)
    (step : ∀ m, T (m+d) = Q * T m) :
    f = ∑ m ∈ Finset.range d, T m + Q*f := by
  have pre (n b : ℕ) (h : n < b) :
      coeff n (∑ m ∈ Finset.range b, T m) = coeff n f := by
    rw [map_sum,← sum]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr h) ?_
    intro m _ hm
    simp only [Finset.mem_range] at hm
    exact low m n (by omega)
  ext n
  conv_lhs => rw [← pre n (d+(n+1)) (by omega),Finset.sum_range_add]
  simp only [show ∀ m, T (d+m) = Q * T m from fun m => by rw [add_comm,step],
    ← Finset.mul_sum,map_add,coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [pre]
  simp at hp
  omega

private lemma odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro h
    rw [Int.odd_iff]
    by_contra hne
    have h0 : z % 2 = 0 := by omega
    have hdiv : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero h0
    rcases hdiv with ⟨k, rfl⟩
    push_cast at h
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul] at h
    exact absurd h (by decide)

theorem solution : type_of% @OMA.S_oeis_a324615.main := by
  intro A hA0 hSum
  let φ : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ := map (Int.castRingHom (ZMod 2))
  let B : ℤ⟦X⟧ := Ring.inverse A
  have hA_unit : IsUnit A := isUnit_iff_constantCoeff.mpr (by rw [hA0]; exact isUnit_one)
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A hA_unit
  let a2 : (ZMod 2)⟦X⟧ := φ A
  let b2 : (ZMod 2)⟦X⟧ := φ B
  have ha2b2 : a2 * b2 = 1 := by
    dsimp only [a2, b2]; rw [← map_mul, hAB, map_one]
  have ha2_0 : constantCoeff a2 = 1 := by
    dsimp only [a2, φ]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff, hA0, map_one]
  -- Reduce the sum identity mod 2:
  -- For every n, ∑_{m=0}^n coeff n (X^m * b2^(m+1) * (1+X)^((m+1)/2)) = coeff n 1
  let T : ℕ → (ZMod 2)⟦X⟧ := fun m =>
    X ^ m * b2 ^ (m + 1) * (1 + X) ^ ((m + 1) / 2)
  have hT_lt : ∀ m n : ℕ, n < m → coeff n (T m) = 0 := by
    intro m n hlt
    dsimp only [T]
    rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have hsum_mod2 : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), coeff n (T m) =
      coeff n (1 : (ZMod 2)⟦X⟧) := by
    intro n
    have h := congrArg (Int.castRingHom (ZMod 2)) (hSum n)
    rw [map_sum] at h
    simp only [apply_ite (Int.castRingHom _),map_one,map_zero] at h
    rw [coeff_one,← h]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [T,b2,φ,B]
    rw [← coeff_map]
    simp only [map_mul,map_pow,map_X,map_prod,map_add,map_one,map_natCast,prod_one_add_kX_mod2]
  let Q : (ZMod 2)⟦X⟧ := X ^ 2 * (1 + X) * b2 ^ 2
  have hT_step : ∀ m : ℕ, T (m + 2) = Q * T m := by
    intro m
    dsimp only [T, Q]
    rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega]
    ring
  have hmain_eq : (1 : (ZMod 2)⟦X⟧) + Q = T 0 + T 1 := by
    have e := shift T Q 1 2 hT_lt hsum_mod2 hT_step
    rw [Finset.sum_range_succ,Finset.sum_range_one,mul_one] at e
    linear_combination e + Q * zmod2_ps_two
  have ha2_quad : a2 ^ 2 + a2 = X + X ^ 3 := by
    have hmul := congrArg (a2 ^ 2 * ·) hmain_eq
    dsimp only [Q, T] at hmul
    simp only [pow_zero, one_mul, pow_one, Nat.zero_add, Nat.div_self (by decide : 0 < 2)] at hmul
    linear_combination hmul + (a2-(X^2-X)*(1+X)*(a2*b2+1))*ha2b2 +
      (a2-X^3)*zmod2_ps_two
  intro n
  rw [odd_iff_zmod2_eq_one]
  have cv : ((coeff n A : ℤ) : ZMod 2) = coeff n a2 := by simp [a2,φ]
  rw [cv]
  clear cv
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n=0
    · simp [h0,ha2_0]
    have v := congrArg (coeff n) ha2_quad
    rw [map_add,coeff_sq_zmod2,map_add,coeff_X,coeff_X_pow] at v
    by_cases e : Even n
    · have := Nat.even_iff.mp e
      rw [if_pos e,if_neg (by omega),if_neg (by omega),zero_add] at v
      have z : ∀ x y : ZMod 2, x+y=0 → y=x := by decide
      rw [z _ _ v]
      refine (ih (n/2) (by omega)).trans ?_
      have step (r : ℕ) (hr : r%2=1) : (∃ k : ℕ, n/2=r*2^k) ↔ ∃ k : ℕ, n=r*2^k := by
        constructor
        · rintro ⟨k,hk⟩
          exact ⟨k+1,by rw [pow_succ,← mul_assoc]; omega⟩
        · rintro ⟨_|k,hk⟩
          · simp at hk; omega
          · rw [pow_succ,← mul_assoc] at hk
            exact ⟨k,by omega⟩
      have h1 := step 1 rfl
      simp only [one_mul] at h1
      simp only [h1,step 3 rfl,show n/2 ≠ 0 by omega,h0,false_or]
    · rw [if_neg e,zero_add] at v
      rw [Nat.even_iff] at e
      have hodd (r : ℕ) : (∃ k : ℕ, n=r*2^k) ↔ n=r := by
        constructor
        · rintro ⟨_|k,hk⟩
          · simpa using hk
          · rw [pow_succ,← mul_assoc] at hk; omega
        · exact fun h => ⟨0,by simpa⟩
      have h1 := hodd 1
      simp only [one_mul] at h1
      rw [v,h1,hodd 3]
      split_ifs <;> simp_all

end OMA.P_oeis_a324615

theorem OMA.solution : type_of% @OMA.S_oeis_a324615.main := OMA.P_oeis_a324615.solution
