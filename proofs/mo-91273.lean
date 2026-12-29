import OMAStatements.S_mo_91273

open scoped BigOperators
open OMA.S_mo_91273

namespace OMA.P_mo_91273

private lemma addChar_norm (n : ℕ) (a x : ZMod n) : ‖addChar n a x‖ = 1 := by
  unfold addChar
  have harg : (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (n : ℂ)) =
      (((2 * Real.pi * ((a.val * x.val : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma addChar_eq_pow (n : ℕ) [NeZero n] (a x : ZMod n) :
    addChar n a x =
      (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))) ^ x.val := by
  unfold addChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma addChar_conj (n : ℕ) [NeZero n] (a x : ZMod n) :
    starRingEnd ℂ (addChar n a x) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (n : ℂ))) := by
  unfold addChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma addChar_mul_conj_eq (n : ℕ) [NeZero n] (a x y : ZMod n) :
    addChar n a x * starRingEnd ℂ (addChar n a y) = addChar n (x - y) a := by
  rw [addChar_conj]
  unfold addChar
  rw [← Complex.exp_add]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcong : ((x - y).val : ℤ) ≡ (x.val : ℤ) - (y.val : ℤ) [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  rcases hcong.symm.dvd with ⟨k, hk⟩
  have hkZ : (x.val : ℤ) - (y.val : ℤ) = ((x - y).val : ℤ) - (n : ℤ) * k := by linarith
  have hkC : ((a.val : ℂ) * (x.val : ℂ)) - ((a.val : ℂ) * (y.val : ℂ)) =
      (((x - y).val : ℂ) * (a.val : ℂ)) + ((-(k * (a.val : ℤ)) : ℤ) : ℂ) * (n : ℂ) := by
    have hmul : (a.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) =
        (a.val : ℤ) * (((x - y).val : ℤ) - (n : ℤ) * k) := congrArg _ hkZ
    have hC : (((a.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) : ℤ) : ℂ) =
        (((a.val : ℤ) * (((x - y).val : ℤ) - (n : ℤ) * k) : ℤ) : ℂ) := by exact_mod_cast hmul
    push_cast at hC ⊢
    linear_combination hC
  have hdiff :
      (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (n : ℂ) +
        -(2 * Real.pi * Complex.I * ((a.val * y.val : ℕ) : ℂ) / (n : ℂ))) =
      2 * Real.pi * Complex.I * (((x - y).val * a.val : ℕ) : ℂ) / (n : ℂ) +
        ((-(k * (a.val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast at hkC ⊢
    have hnum :
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * (x.val : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * (y.val : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (((x - y).val : ℂ) * (a.val : ℂ)) +
        (-(k : ℂ) * (a.val : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hkC
    calc (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * (x.val : ℂ)) / (n : ℂ) +
          -(2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * (y.val : ℂ)) / (n : ℂ)))
        = (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * (x.val : ℂ)) -
            2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * (y.val : ℂ))) / (n : ℂ) := by ring
      _ = (2 * (Real.pi : ℂ) * Complex.I * (((x - y).val : ℂ) * (a.val : ℂ)) +
            (-(k : ℂ) * (a.val : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ)) / (n : ℂ) := by
          rw [hnum]
      _ = 2 * (Real.pi : ℂ) * Complex.I * (((x - y).val : ℂ) * (a.val : ℂ)) / (n : ℂ) +
            -((k : ℂ) * (a.val : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [add_div, mul_div_cancel_right₀ _ hn]
          ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma addChar_sum (n : ℕ) [NeZero n] (a : ZMod n) :
    ∑ x : ZMod n, addChar n a x = if a = 0 then (n : ℂ) else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases ha : a = 0
  · subst ha
    simp [addChar, ZMod.val_zero]
  · rw [if_neg ha]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))
    have hζn : ζ ^ n = 1 := by
      change (Complex.exp _) ^ n = 1
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) =
          ((a.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hnC]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hζne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
        have := congrArg (· * (n : ℂ)) hk
        rwa [div_mul_cancel₀ _ hnC] at this
      have hkn : ((a.val : ℕ) : ℂ) = (k : ℂ) * (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := hk1
          _ = 2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ)) := by ring
      have hknZ : (a.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hkn
      have hlt : a.val < n := ZMod.val_lt a
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      have hk_ge : 1 ≤ k := by nlinarith
      have hk_le : k ≤ 0 := by nlinarith
      omega
    have hsum : ∑ x : ZMod n, addChar n a x = ∑ i ∈ Finset.range n, ζ ^ i := by
      have hbij : ∑ x : ZMod n, addChar n a x = ∑ x : ZMod n, ζ ^ x.val :=
        Finset.sum_congr rfl (fun x _ => addChar_eq_pow n a x)
      rw [hbij]
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
        (fun x y _ _ h => ZMod.val_injective n h)
        (fun i hi => ⟨(i : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
        (fun _ _ => rfl)
    rw [hsum]
    have hgeom : (ζ - 1) * ∑ i ∈ Finset.range n, ζ ^ i = ζ ^ n - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ n
    rw [hζn, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne1)

end OMA.P_mo_91273

theorem OMA.solution : type_of% @OMA.S_mo_91273.main := by
  intro n _
  refine ⟨OMA.P_mo_91273.addChar_norm n, ?_, OMA.P_mo_91273.addChar_sum n, ?_⟩
  · intro S a
    calc ‖∑ x ∈ S, addChar n a x‖
        ≤ ∑ x ∈ S, ‖addChar n a x‖ := norm_sum_le S _
      _ = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun x _ => OMA.P_mo_91273.addChar_norm n a x)
      _ = (S.card : ℝ) := by simp
  · intro f
    have hC : ((∑ a : ZMod n, ‖∑ x : ZMod n, f x * addChar n a x‖ ^ 2 : ℝ) : ℂ) =
        (((n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ a : ZMod n,
          ((‖∑ x : ZMod n, f x * addChar n a x‖ : ℂ) ^ 2) =
          ∑ x : ZMod n, ∑ y : ZMod n,
            f x * starRingEnd ℂ (f y) * (addChar n a x * starRingEnd ℂ (addChar n a y)) := by
        intro a
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [map_mul]
        ring
      push_cast
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ x : ZMod n, ∑ a : ZMod n, ∑ y : ZMod n,
              f x * starRingEnd ℂ (f y) * (addChar n a x * starRingEnd ℂ (addChar n a y))
          = ∑ x : ZMod n, ∑ y : ZMod n, ∑ a : ZMod n,
              f x * starRingEnd ℂ (f y) * addChar n (x - y) a := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun a _ => ?_))
            rw [OMA.P_mo_91273.addChar_mul_conj_eq]
        _ = ∑ x : ZMod n, ∑ y : ZMod n,
              f x * starRingEnd ℂ (f y) * (if x - y = 0 then (n : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            rw [← Finset.mul_sum, OMA.P_mo_91273.addChar_sum]
        _ = ∑ x : ZMod n, f x * starRingEnd ℂ (f x) * (n : ℂ) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have : ∀ y : ZMod n,
                (if x - y = 0 then (n : ℂ) else 0) = if y = x then (n : ℂ) else 0 := by
              intro y
              by_cases h : y = x
              · subst h; simp
              · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
                simp [h, hne]
            simp [this]
        _ = (n : ℂ) * ∑ x : ZMod n, ((‖f x‖ : ℂ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Complex.mul_conj']
            ring
    exact_mod_cast hC
