import OMAReductions.R_oeis_a263429_R1_H1_R2

namespace OMA.P_oeis_a263429_R1_H1_R2_H1

open Finset

private theorem row_identity (p : ℕ) (hp : Nat.Prime p) (lo : 5 ≤ p) :
    2 + p ^ 2 * (∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2) =
      2 * Nat.choose (2 * p - 1) (p - 1) := by
  have middle : p ^ 2 * (∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2) =
      ∑ i ∈ Finset.range (p - 1), (p.choose (i + 1)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := Finset.mem_range.mp hi
    have dv : p ∣ p.choose (i + 1) := hp.dvd_choose_self (by omega) (by omega)
    rw [← mul_pow, Nat.mul_div_cancel' dv]
  have inner := Finset.sum_range_succ' (fun i => (p.choose i) ^ 2) (p - 1)
  rw [show p - 1 + 1 = p by omega, Nat.choose_zero_right, one_pow] at inner
  have row := Nat.sum_range_choose_sq p
  rw [Finset.sum_range_succ, Nat.choose_self, one_pow, inner] at row
  have symm : (2 * p - 1).choose (p - 1) = (2 * p - 1).choose p := by
    have h := Nat.choose_symm (show p ≤ 2 * p - 1 by omega)
    rw [show 2 * p - 1 - p = p - 1 by omega] at h
    exact h
  have pascal := Nat.choose_succ_succ (2 * p - 1) (p - 1)
  simp only [Nat.succ_eq_add_one] at pascal
  rw [show 2 * p - 1 + 1 = 2 * p by omega, show p - 1 + 1 = p by omega] at pascal
  rw [middle]
  omega

private theorem two_mul_prod_one_add {α R : Type*} [CommRing R] [DecidableEq α]
    (s : Finset α) (c : R) (hc : c ^ 3 = 0) (f : α → R) :
    2 * ∏ k ∈ s, (1 + c * f k) =
      2 + 2 * c * (∑ k ∈ s, f k) +
        c ^ 2 * ((∑ k ∈ s, f k) ^ 2 - ∑ k ∈ s, (f k) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul : 2 * ((1 + c * f a) * ∏ k ∈ s, (1 + c * f k)) =
        (1 + c * f a) * (2 * ∏ k ∈ s, (1 + c * f k)) := by ring
    rw [hmul, ih]
    have hkill : c ^ 3 * (f a * ((∑ k ∈ s, f k) ^ 2 - ∑ k ∈ s, f k ^ 2)) = 0 := by
      rw [hc, zero_mul]
    linear_combination hkill

private theorem desc_choose_prod (p : ℕ) (hp : 2 ≤ p) :
    (∏ k ∈ Finset.Ico 1 p, k) * Nat.choose (2 * p - 1) (p - 1) =
      ∏ k ∈ Finset.Ico 1 p, (p + k) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * p - 1) (p - 1)
  have hfac : ∏ k ∈ Finset.Ico 1 p, k = (p - 1).factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Ico] at ha hb
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
  have hdesc : (2 * p - 1).descFactorial (p - 1) = ∏ k ∈ Finset.Ico 1 p, (p + k) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ => p - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_range] at ha hb
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨p - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      omega
  rw [hfac, ← h1, hdesc]

private theorem sum_pow_zmod_eq_zero (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (e : ℕ) (he : e = 2 ∨ e = 4) :
    ∑ x : ZMod p, x ^ e = 0 := by
  have hp := (Fact.out : p.Prime)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hshift : ∑ x : ZMod p, ((2 : ZMod p) * x) ^ e = ∑ x : ZMod p, x ^ e :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2ne) _ _ (fun _ => rfl)
  have hmul : (2 : ZMod p) ^ e * ∑ x : ZMod p, x ^ e = ∑ x : ZMod p, x ^ e := by
    rw [Finset.mul_sum]
    simpa only [mul_pow] using hshift
  have hzero : ((2 : ZMod p) ^ e - 1) * ∑ x : ZMod p, x ^ e = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  have hne : (2 : ZMod p) ^ e - 1 ≠ 0 := by
    rcases he with rfl | rfl
    · have : ((2 : ZMod p) ^ 2 - 1) = ((3 : ℕ) : ZMod p) := by norm_num
      rw [this]
      intro h
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have := Nat.le_of_dvd (by decide) hd
      omega
    · have : ((2 : ZMod p) ^ 4 - 1) = ((15 : ℕ) : ZMod p) := by norm_num
      rw [this]
      intro h
      have hd : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp h
      have := Nat.le_of_dvd (by decide) hd
      have h15 : p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
      rcases h15 with rfl | rfl | rfl <;> exact absurd hd (by decide)
  exact (mul_eq_zero.mp hzero).resolve_left hne

private theorem sum_inv_pow_Ico_eq_zero (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (e : ℕ) (he : e = 2 ∨ e = 4) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ e = 0 := by
  have hepos : 0 < e := by rcases he with rfl | rfl <;> decide
  have hsum1 : ∑ x : ZMod p, (x⁻¹) ^ e = ∑ x : ZMod p, x ^ e :=
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun _ => rfl)
  have hsum2 : ∑ x : ZMod p, (x⁻¹) ^ e = ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ e := by
    refine Finset.sum_bij (fun (x : ZMod p) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro a _ b _ hab
      exact ZMod.val_injective p hab
    · intro k hk
      exact ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    · intro x _
      rw [ZMod.natCast_zmod_val]
  have hrange : ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ e =
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ e := by
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [Nat.ne_of_gt hepos]
  rw [← hrange, ← hsum2, hsum1]
  exact sum_pow_zmod_eq_zero p hp7 e he

private theorem mul_p4_eq_zero_of_cast_eq_zero (p : ℕ) (hp : 0 < p) (x : ZMod (p ^ 5))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 5)) ^ 4 * x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne'⟩
  have hval : (x.val : ZMod p) = 0 := by
    have := hx
    rw [← ZMod.natCast_zmod_val x, map_natCast] at this
    exact this
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  obtain ⟨q, hq⟩ := hdvd
  rw [← ZMod.natCast_zmod_val x, hq]
  push_cast
  have hpow : (p : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) * (q : ZMod (p ^ 5))) =
      ((p ^ 5 : ℕ) : ZMod (p ^ 5)) * (q : ZMod (p ^ 5)) := by
    push_cast
    ring
  rw [hpow, ZMod.natCast_self, zero_mul]

private theorem mul_p2_eq_of_cast_eq (p : ℕ) (hp : 0 < p) (a b : ZMod (p ^ 5))
    (hab : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3)) a =
           ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3)) b) :
    (p : ZMod (p ^ 5)) ^ 2 * a = (p : ZMod (p ^ 5)) ^ 2 * b := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne'⟩
  set d := a - b
  have hd0 : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3)) d = 0 := by
    show ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3)) (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hval : (d.val : ZMod (p ^ 3)) = 0 := by
    have := hd0
    rw [← ZMod.natCast_zmod_val d, map_natCast] at this
    exact this
  have hdvd : p ^ 3 ∣ d.val := (ZMod.natCast_eq_zero_iff d.val (p ^ 3)).mp hval
  obtain ⟨q, hq⟩ := hdvd
  have hpd : (p : ZMod (p ^ 5)) ^ 2 * d = 0 := by
    rw [← ZMod.natCast_zmod_val d, hq]
    push_cast
    have hpow : (p : ZMod (p ^ 5)) ^ 2 * ((p : ZMod (p ^ 5)) ^ 3 * (q : ZMod (p ^ 5))) =
        ((p ^ 5 : ℕ) : ZMod (p ^ 5)) * (q : ZMod (p ^ 5)) := by
      push_cast
      ring
    rw [hpow, ZMod.natCast_self, zero_mul]
  have : (p : ZMod (p ^ 5)) ^ 2 * a - (p : ZMod (p ^ 5)) ^ 2 * b = 0 := by
    simpa [d, mul_sub] using hpd
  exact sub_eq_zero.mp this

private theorem ico_split_half (p : ℕ) (hp : p % 2 = 1) :
    let m := (p - 1) / 2
    Disjoint (Finset.Ico 1 (m + 1)) ((Finset.Ico 1 (m + 1)).image (fun k => p - k)) ∧
    Finset.Ico 1 (m + 1) ∪ (Finset.Ico 1 (m + 1)).image (fun k => p - k) = Finset.Ico 1 p := by
  intro m
  have hm : 2 * m + 1 = p := by omega
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ico, Finset.mem_image] at hx hx'
    obtain ⟨k, hk, rfl⟩ := hx'
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    · intro ⟨h1, h2⟩
      by_cases hx : x < m + 1
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨p - x, ⟨by omega, by omega⟩, by omega⟩

theorem main_aux : OMA.R_oeis_a263429_R1_H1_R2.H1 := by
  intro p hp hp7 _
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  set m := (p - 1) / 2 with hm_def
  have hm2 : 2 * m + 1 = p := by omega
  have hcop : ∀ k : ℕ, 1 ≤ k → k < p → Nat.Coprime k (p ^ 5) := by
    intro k hk1 hk2
    have hndvd : ¬ p ∣ k := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right 5
  let inv5 (k : ℕ) : ZMod (p ^ 5) :=
    if h : Nat.Coprime k (p ^ 5) then ((ZMod.unitOfCoprime k h)⁻¹ : (ZMod (p ^ 5))ˣ) else 0
  have hinv_mul : ∀ k : ℕ, 1 ≤ k → k < p → (k : ZMod (p ^ 5)) * inv5 k = 1 := by
    intro k hk1 hk2
    have hc := hcop k hk1 hk2
    simp only [inv5, dif_pos hc]
    rw [← ZMod.coe_unitOfCoprime k hc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv_mul' : ∀ k : ℕ, 1 ≤ k → k < p → inv5 k * (k : ZMod (p ^ 5)) = 1 := by
    intro k hk1 hk2
    rw [mul_comm]
    exact hinv_mul k hk1 hk2
  -- Product formula for choose (2p-1) (p-1) in ZMod (p^5)
  have hchoose_prod :
      ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5)) =
        ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ 5)) * inv5 k) := by
    have hnat := desc_choose_prod p (by omega)
    have hcast : ((∏ k ∈ Finset.Ico 1 p, k : ℕ) : ZMod (p ^ 5)) *
        ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5)) =
        ((∏ k ∈ Finset.Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 5)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) hnat
      simpa only [Nat.cast_mul] using this
    have hprod_inv : (∏ k ∈ Finset.Ico 1 p, inv5 k) *
        (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 5))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one ?_
      intro k hk
      simp only [Finset.mem_Ico] at hk
      exact hinv_mul' k hk.1 hk.2
    have hprod_rhs : (∏ k ∈ Finset.Ico 1 p, inv5 k) *
        (∏ k ∈ Finset.Ico 1 p, ((p : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) =
        ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ 5)) * inv5 k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [mul_add, hinv_mul' k hk.1 hk.2]
      ring
    push_cast at hcast
    calc ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5))
        = ((∏ k ∈ Finset.Ico 1 p, inv5 k) * (∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 5)))) *
            ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5)) := by
          rw [hprod_inv, one_mul]
      _ = (∏ k ∈ Finset.Ico 1 p, inv5 k) *
            ((∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 5))) *
              ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5))) := by ring
      _ = (∏ k ∈ Finset.Ico 1 p, inv5 k) *
            (∏ k ∈ Finset.Ico 1 p, ((p : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) := by
          rw [hcast]
      _ = ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ 5)) * inv5 k) := hprod_rhs
  -- Pair k with p - k
  let t (k : ℕ) : ZMod (p ^ 5) := inv5 k * inv5 (p - k)
  have hsum_inv : ∀ k ∈ Finset.Ico 1 (m + 1),
      inv5 k + inv5 (p - k) = (p : ZMod (p ^ 5)) * t k := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk1 : 1 ≤ k ∧ k < p := ⟨hk.1, by omega⟩
    have hpk : 1 ≤ p - k ∧ p - k < p := ⟨by omega, by omega⟩
    have hadd : ((k : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5))) = (p : ZMod (p ^ 5)) := by
      have : k + (p - k) = p := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) this
      simpa only [Nat.cast_add] using h
    calc inv5 k + inv5 (p - k)
        = inv5 k * (((p - k : ℕ) : ZMod (p ^ 5)) * inv5 (p - k)) +
          ((k : ZMod (p ^ 5)) * inv5 k) * inv5 (p - k) := by
          rw [hinv_mul (p - k) hpk.1 hpk.2, hinv_mul k hk1.1 hk1.2, mul_one, one_mul]
      _ = ((k : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5))) * (inv5 k * inv5 (p - k)) := by ring
      _ = (p : ZMod (p ^ 5)) * t k := by rw [hadd]
  have hpair_prod :
      ∏ k ∈ Finset.Ico 1 p, (1 + (p : ZMod (p ^ 5)) * inv5 k) =
        ∏ k ∈ Finset.Ico 1 (m + 1), (1 + (2 * (p : ZMod (p ^ 5)) ^ 2) * t k) := by
    obtain ⟨hdisj, hunion⟩ := ico_split_half p hp_odd
    have hinj : Set.InjOn (fun k => p - k) (Finset.Ico 1 (m + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun a ha b hb => hinj ha hb),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro k hk
    have hs := hsum_inv k hk
    calc (1 + (p : ZMod (p ^ 5)) * inv5 k) * (1 + (p : ZMod (p ^ 5)) * inv5 (p - k))
        = 1 + (p : ZMod (p ^ 5)) * (inv5 k + inv5 (p - k)) +
            (p : ZMod (p ^ 5)) ^ 2 * (inv5 k * inv5 (p - k)) := by ring
      _ = 1 + (p : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * t k) + (p : ZMod (p ^ 5)) ^ 2 * t k := by
          rw [hs]
      _ = 1 + (2 * (p : ZMod (p ^ 5)) ^ 2) * t k := by ring
  -- Expand 2 * choose (2p-1) (p-1) in ZMod (p^5)
  have hc3 : (2 * (p : ZMod (p ^ 5)) ^ 2) ^ 3 = 0 := by
    have hpow : (2 * (p : ZMod (p ^ 5)) ^ 2) ^ 3 =
        ((p ^ 5 : ℕ) : ZMod (p ^ 5)) * (8 * (p : ZMod (p ^ 5))) := by
      push_cast
      ring
    rw [hpow, ZMod.natCast_self, zero_mul]
  set T1 : ZMod (p ^ 5) := ∑ k ∈ Finset.Ico 1 (m + 1), t k
  set T2 : ZMod (p ^ 5) := ∑ k ∈ Finset.Ico 1 (m + 1), (t k) ^ 2
  have hexpand :
      2 * ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5)) =
        2 + 4 * (p : ZMod (p ^ 5)) ^ 2 * T1 +
          4 * (p : ZMod (p ^ 5)) ^ 4 * (T1 ^ 2 - T2) := by
    rw [hchoose_prod, hpair_prod, two_mul_prod_one_add _ _ hc3]
    ring
  -- Exact identity 2 * T1 = p^2 * T2 - sum (inv5 k)^2
  have hT1_rel :
      2 * T1 = (p : ZMod (p ^ 5)) ^ 2 * T2 - ∑ k ∈ Finset.Ico 1 p, (inv5 k) ^ 2 := by
    obtain ⟨hdisj, hunion⟩ := ico_split_half p hp_odd
    have hinj : Set.InjOn (fun k => p - k) (Finset.Ico 1 (m + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    have hsum_sq : ∑ k ∈ Finset.Ico 1 p, (inv5 k) ^ 2 =
        ∑ k ∈ Finset.Ico 1 (m + 1), ((inv5 k) ^ 2 + (inv5 (p - k)) ^ 2) := by
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb => hinj ha hb),
        ← Finset.sum_add_distrib]
    rw [hsum_sq]
    have hterm : ∀ k ∈ Finset.Ico 1 (m + 1),
        2 * t k = (p : ZMod (p ^ 5)) ^ 2 * (t k) ^ 2 - ((inv5 k) ^ 2 + (inv5 (p - k)) ^ 2) := by
      intro k hk
      have hs := hsum_inv k hk
      have hsq : (inv5 k + inv5 (p - k)) ^ 2 = ((p : ZMod (p ^ 5)) * t k) ^ 2 :=
        congrArg (fun z => z ^ 2) hs
      have htk : inv5 k * inv5 (p - k) = t k := rfl
      linear_combination hsq - 2 * htk
    calc 2 * T1 = ∑ k ∈ Finset.Ico 1 (m + 1), 2 * t k := by rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Ico 1 (m + 1),
            ((p : ZMod (p ^ 5)) ^ 2 * (t k) ^ 2 - ((inv5 k) ^ 2 + (inv5 (p - k)) ^ 2)) :=
          Finset.sum_congr rfl hterm
      _ = (p : ZMod (p ^ 5)) ^ 2 * T2 -
            ∑ k ∈ Finset.Ico 1 (m + 1), ((inv5 k) ^ 2 + (inv5 (p - k)) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Show cast to ZMod p of T1 and T2 are both 0
  let π1 : ZMod (p ^ 5) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  have hpi_inv : ∀ k : ℕ, 1 ≤ k → k < p → π1 (inv5 k) = (k : ZMod p)⁻¹ := by
    intro k hk1 hk2
    have hmul : (k : ZMod p) * π1 (inv5 k) = 1 := by
      have := congrArg π1 (hinv_mul k hk1 hk2)
      simpa only [map_mul, map_natCast, map_one] using this
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff k p).mp h
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    calc π1 (inv5 k) = (k : ZMod p)⁻¹ * ((k : ZMod p) * π1 (inv5 k)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
      _ = (k : ZMod p)⁻¹ := by rw [hmul, mul_one]
  have hpi_t : ∀ k ∈ Finset.Ico 1 (m + 1), π1 (t k) = -(((k : ZMod p)⁻¹) ^ 2) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hpk_cast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      have h1 : ((k : ZMod p) + ((p - k : ℕ) : ZMod p)) = 0 := by
        have : k + (p - k) = p := by omega
        have hcast : ((k + (p - k) : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast this
        rw [ZMod.natCast_self] at hcast
        simpa only [Nat.cast_add] using hcast
      exact eq_neg_of_add_eq_zero_right h1
    rw [show t k = inv5 k * inv5 (p - k) from rfl, map_mul,
      hpi_inv k hk.1 (by omega), hpi_inv (p - k) (by omega) (by omega), hpk_cast, inv_neg]
    ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hpi_T1 : π1 T1 = 0 := by
    obtain ⟨hdisj, hunion⟩ := ico_split_half p hp_odd
    have hinj : Set.InjOn (fun k => p - k) (Finset.Ico 1 (m + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    have h2T1 : (2 : ZMod p) * π1 T1 = -∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb => hinj ha hb),
        ← Finset.sum_add_distrib, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hpk_cast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        have : k + (p - k) = p := by omega
        have hcast : ((k + (p - k) : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast this
        rw [ZMod.natCast_self] at hcast
        exact eq_neg_of_add_eq_zero_right (by simpa only [Nat.cast_add] using hcast)
      rw [hpi_t k (Finset.mem_Ico.mpr hk), hpk_cast, inv_neg]
      ring
    rw [sum_inv_pow_Ico_eq_zero p hp7 2 (Or.inl rfl), neg_zero] at h2T1
    exact (mul_eq_zero.mp h2T1).resolve_left h2ne
  have hpi_T2 : π1 T2 = 0 := by
    obtain ⟨hdisj, hunion⟩ := ico_split_half p hp_odd
    have hinj : Set.InjOn (fun k => p - k) (Finset.Ico 1 (m + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    have h2T2 : (2 : ZMod p) * π1 T2 = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 := by
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb => hinj ha hb),
        ← Finset.sum_add_distrib, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hpk_cast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        have : k + (p - k) = p := by omega
        have hcast : ((k + (p - k) : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast this
        rw [ZMod.natCast_self] at hcast
        exact eq_neg_of_add_eq_zero_right (by simpa only [Nat.cast_add] using hcast)
      rw [map_pow, hpi_t k (Finset.mem_Ico.mpr hk), hpk_cast, inv_neg]
      ring
    rw [sum_inv_pow_Ico_eq_zero p hp7 4 (Or.inr rfl)] at h2T2
    exact (mul_eq_zero.mp h2T2).resolve_left h2ne
  have hp4_T1 : (p : ZMod (p ^ 5)) ^ 4 * T1 = 0 :=
    mul_p4_eq_zero_of_cast_eq_zero p hp.pos T1 hpi_T1
  have hp4_T2 : (p : ZMod (p ^ 5)) ^ 4 * T2 = 0 :=
    mul_p4_eq_zero_of_cast_eq_zero p hp.pos T2 hpi_T2
  -- Combine with row_identity
  have hmain5 :
      (p : ZMod (p ^ 5)) ^ 2 *
        (((∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2 : ℕ) : ZMod (p ^ 5)) +
          2 * ∑ k ∈ Finset.Ico 1 p, (inv5 k) ^ 2) = 0 := by
    have hrow : (2 : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) ^ 2 *
        ((∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2 : ℕ) : ZMod (p ^ 5)) =
        2 * ((Nat.choose (2 * p - 1) (p - 1) : ℕ) : ZMod (p ^ 5)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) (row_identity p hp (by omega))
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    linear_combination hrow + hexpand + 2 * (p : ZMod (p ^ 5)) ^ 2 * hT1_rel +
      4 * T1 * hp4_T1 - 2 * hp4_T2
  -- Relate (inv5 (i+1))^2 to (i+1)^(p^2*(p-1)-2) modulo p^3
  let π3 : ZMod (p ^ 5) →+* ZMod (p ^ 3) :=
    ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
  have hsum_cast3 :
      π3 (∑ k ∈ Finset.Ico 1 p, (inv5 k) ^ 2) =
        π3 (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod (p ^ 5)) ^ (p ^ 2 * (p - 1) - 2)) := by
    have htot : (p ^ 3).totient = p ^ 2 * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by decide : 0 < 3)]
    have hge2 : 2 ≤ p ^ 2 * (p - 1) := by
      have h1 : 1 ≤ p - 1 := by omega
      have h2 : 49 ≤ p ^ 2 := by nlinarith
      nlinarith
    have hreindex : ∑ k ∈ Finset.Ico 1 p, (inv5 k) ^ 2 =
        ∑ i ∈ Finset.range (p - 1), (inv5 (i + 1)) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Ico] at ha hb
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        rw [Nat.sub_add_cancel hk.1]
    rw [hreindex, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    have hcop3 : Nat.Coprime (i + 1) (p ^ 3) := by
      have hndvd : ¬ p ∣ (i + 1) := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
      exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right 3
    have heuler : ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1)) = 1 := by
      rw [← htot, ← ZMod.coe_unitOfCoprime (i + 1) hcop3, ← Units.val_pow_eq_pow_val,
        ZMod.pow_totient, Units.val_one]
    have hmul3 : ((i + 1 : ℕ) : ZMod (p ^ 3)) * π3 (inv5 (i + 1)) = 1 := by
      have := congrArg π3 (hinv_mul (i + 1) (by omega) (by omega))
      simpa only [map_mul, map_natCast, map_one] using this
    rw [map_pow, map_pow, map_natCast]
    have hpow_split : ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 *
        ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1) - 2) = 1 := by
      rw [← pow_add, show 2 + (p ^ 2 * (p - 1) - 2) = p ^ 2 * (p - 1) by omega]
      exact heuler
    have hsq_inv : ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 * (π3 (inv5 (i + 1))) ^ 2 = 1 := by
      rw [← mul_pow, hmul3, one_pow]
    calc (π3 (inv5 (i + 1))) ^ 2
        = (π3 (inv5 (i + 1))) ^ 2 *
            (((i + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 *
              ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1) - 2)) := by
          rw [hpow_split, mul_one]
      _ = (((i + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 * (π3 (inv5 (i + 1))) ^ 2) *
            ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1) - 2) := by ring
      _ = ((i + 1 : ℕ) : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1) - 2) := by
          rw [hsq_inv, one_mul]
  have hp2_sum_eq :
      (p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ Finset.Ico 1 p, (inv5 k) ^ 2) =
        (p : ZMod (p ^ 5)) ^ 2 *
          (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod (p ^ 5)) ^ (p ^ 2 * (p - 1) - 2)) :=
    mul_p2_eq_of_cast_eq p hp.pos _ _ hsum_cast3
  set N : ℕ :=
    (∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2) +
      2 * ∑ i ∈ Finset.range (p - 1), (i + 1) ^ (p ^ 2 * (p - 1) - 2)
  have hN0 : ((p ^ 2 * N : ℕ) : ZMod (p ^ 5)) = 0 := by
    have hcast : ((p ^ 2 * N : ℕ) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 2 *
          (((∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2 : ℕ) : ZMod (p ^ 5)) +
            2 * ∑ i ∈ Finset.range (p - 1),
              ((i + 1 : ℕ) : ZMod (p ^ 5)) ^ (p ^ 2 * (p - 1) - 2)) := by
      simp only [N]
      push_cast
      rfl
    rw [hcast]
    linear_combination hmain5 - 2 * hp2_sum_eq
  have hdvd5 : p ^ 5 ∣ p ^ 2 * N := (ZMod.natCast_eq_zero_iff (p ^ 2 * N) (p ^ 5)).mp hN0
  rw [show p ^ 5 = p ^ 2 * p ^ 3 by ring] at hdvd5
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < p ^ 2) hdvd5

end OMA.P_oeis_a263429_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a263429_R1_H1_R2.H1 :=
  OMA.P_oeis_a263429_R1_H1_R2_H1.main_aux
