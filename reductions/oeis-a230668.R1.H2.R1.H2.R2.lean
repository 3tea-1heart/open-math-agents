import OMAReductions.R_oeis_a230668_R1_H2_R1

-- Reduction oeis-a230668.R1.H2.R1.H2.R2 of step oeis-a230668.R1.H2.R1.H2
-- Credit: @winsid96

/-!
A single congruence for five shifts. Interpolate a quartic P at 0, −2, −4,
−6, −8 with values 2^15, 2^13, 2^11, 2^9, 2^7. At modulus m+2i the test
2^(m+14) ≡ P(m) cancels to the usual base-two test. This works for primes too.

For odd m the only noncoprime pairs can be the two pairs six apart. Group
these first. Their least common multiples and the middle term are pairwise
coprime. Their product is the full product of the five terms divided by
one in H1 and by three in H2. The factor of three in H2 is essential.

The companion lemma fixed_tests limits a local approach to H1 and H2.
For every fixed M > 0 there are arbitrarily large m in each case passing
the indicated congruence modulo gcd(M, product). These classes can be
taken to be 479 and 139 modulo 40500. Thus any finite collection of fixed
divisors to test, used only when they divide the product, is insufficient.

The exclusions by 9 and 25 also occur in oeis-a230668.R1.H2.R2. Here they
are rederived with natural number congruences.
-/

namespace OMA.R_oeis_a230668_R1_H2_R1_H2_R2

open Nat

def H1 : Prop := ∀ m : ℕ, 17 ≤ m → m%20 = 19 → m%100 ≠ 19 →
  (m%9 = 2 ∨ m%9 = 8) →
  ¬ 2^(m+14) ≡ (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4)
    [MOD (m * (m+2) * (m+4) * (m+6) * (m+8))]

def H2 : Prop := ∀ m : ℕ, 17 ≤ m → m%20 = 19 → m%100 ≠ 19 →
  (m%9 = 4 ∨ m%9 = 6) →
  ¬ 3 * 2^(m+14) ≡ 3 * (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4)
    [MOD (m * (m+2) * (m+4) * (m+6) * (m+8))]

section

lemma interpolate (m i : ℕ) (hi : i < 5) :
    (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4) ≡ 2^(15-2*i) [MOD m+2*i] := by
  have h (x r k q : ℕ) (he : x = r + k*q) : x ≡ r [MOD k] := by
    rw [he]
    unfold Nat.ModEq
    simp [Nat.add_mod]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact h _ _ _ (20496 + 5220*m + 612*m^2 + 27*m^3) (by norm_num; ring)
  · exact h _ _ _ (12288 + 4104*m + 558*m^2 + 27*m^3) (by norm_num; ring)
  · exact h _ _ _ (7680 + 3204*m + 504*m^2 + 27*m^3) (by norm_num; ring)
  · exact h _ _ _ (5376 + 2520*m + 450*m^2 + 27*m^3) (by norm_num; ring)
  · exact h _ _ _ (4080 + 2052*m + 396*m^2 + 27*m^3) (by norm_num; ring)

lemma shift_test (m i : ℕ) (hm : 1 < m) (ho : Odd m) (hi : i < 5) :
    2^(m+2*i-1) ≡ 1 [MOD m+2*i] ↔
    2^(m+14) ≡ (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4) [MOD m+2*i] := by
  have hc : (m+2*i).Coprime (2^(15-2*i)) := by
    apply Nat.Coprime.pow_right
    apply Nat.coprime_two_right.mpr
    obtain ⟨k, hk⟩ := ho
    exact ⟨k+i, by omega⟩
  have he : 2^(m+14) = 2^(m+2*i-1) * 2^(15-2*i) := by
    rw [← pow_add, show m+2*i-1+(15-2*i) = m+14 by omega]
  have hp := interpolate m i hi
  rw [he]
  constructor
  · intro h
    exact (h.mul_right _).trans (by rw [one_mul]; exact hp.symm)
  · intro h
    apply Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
    rw [one_mul]
    exact h.trans hp

end

section

lemma pair_lcm (a b m n : ℕ) :
    a ≡ b [MOD Nat.lcm m n] ↔ a ≡ b [MOD m] ∧ a ≡ b [MOD n] := by
  constructor
  · intro h
    exact ⟨h.of_dvd (Nat.dvd_lcm_left _ _), h.of_dvd (Nat.dvd_lcm_right _ _)⟩
  · rintro ⟨hx, hy⟩
    rcases le_total a b with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hx) ((Nat.modEq_iff_dvd' h).mp hy))
    · exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hx.symm) ((Nat.modEq_iff_dvd' h).mp hy.symm))).symm

lemma offset_coprime (a b : ℕ) (ho : Odd a)
    (hd : b = a+2 ∨ b = a+4 ∨ b = a+8) : a.Coprime b := by
  have h := Nat.coprime_two_right.mpr ho
  rcases hd with rfl | rfl | rfl
  · exact Nat.coprime_self_add_right.mpr h
  · exact Nat.coprime_self_add_right.mpr (h.pow_right 2)
  · exact Nat.coprime_self_add_right.mpr (h.pow_right 3)

lemma loss_factor (m : ℕ) (ho : Odd m) :
    m.gcd (m+6) * (m+2).gcd (m+8) = if m % 3 = 2 then 1 else 3 := by
  have h (a : ℕ) : a.gcd (a+6) = (a%6).gcd 6 := by
    rw [Nat.add_comm a 6, Nat.gcd_add_self_right, Nat.gcd_comm a 6, Nat.gcd_rec 6 a]
  rw [h, show m+8 = m+2+6 by omega, h]
  obtain ⟨k, hk⟩ := ho
  rcases (show m%6 = 1 ∨ m%6 = 3 ∨ m%6 = 5 by omega) with e | e | e
  · rw [e, show (m+2)%6 = 3 by omega, if_neg (by omega)]
    decide
  · rw [e, show (m+2)%6 = 5 by omega, if_neg (by omega)]
    decide
  · rw [e, show (m+2)%6 = 1 by omega, if_pos (by omega)]
    decide

end

section

lemma join_five (m a b : ℕ) (ho : Odd m) :
    (∀ i : ℕ, i < 5 → a ≡ b [MOD m+2*i]) ↔
    (if m%3 = 2 then 1 else 3) * a ≡ (if m%3 = 2 then 1 else 3) * b
      [MOD (m * (m+2) * (m+4) * (m+6) * (m+8))] := by
  let A := Nat.lcm m (m+6)
  let B := Nat.lcm (m+2) (m+8)
  have hA : A ∣ m * (m+6) := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hB : B ∣ (m+2) * (m+8) := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have odd' (i : ℕ) : Odd (m+2*i) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k+i, by omega⟩
  have ab : A.Coprime B := by
    apply Nat.Coprime.of_dvd_left hA
    apply Nat.Coprime.of_dvd_right hB
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨offset_coprime _ _ ho (by omega), offset_coprime _ _ ho (by omega)⟩,
      ⟨(offset_coprime _ _ (odd' 1) (by omega)).symm,
        offset_coprime _ _ (odd' 3) (by omega)⟩⟩
  have abc : (A * B).Coprime (m+4) := by
    apply Nat.Coprime.of_dvd_left (Nat.mul_dvd_mul hA hB)
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨offset_coprime _ _ ho (by omega), (offset_coprime _ _ (odd' 2) (by omega)).symm⟩,
      ⟨offset_coprime _ _ (odd' 1) (by omega), (offset_coprime _ _ (odd' 2) (by omega)).symm⟩⟩
  let c := if m%3 = 2 then 1 else 3
  have hprod : (m * (m+2) * (m+4) * (m+6) * (m+8)) = c * (A * B * (m+4)) := by
    unfold c A B
    rw [← loss_factor m ho]
    conv_lhs =>
      rw [show (m * (m+2) * (m+4) * (m+6) * (m+8)) = (m * (m+6)) * ((m+2) * (m+8)) * (m+4) by ring]
      rw [← Nat.gcd_mul_lcm m (m+6), ← Nat.gcd_mul_lcm (m+2) (m+8)]
    ring
  have ne : c ≠ 0 := by unfold c; split <;> decide
  rw [hprod, Nat.ModEq.mul_left_cancel_iff' ne, ← Nat.modEq_and_modEq_iff_modEq_mul abc,
    ← Nat.modEq_and_modEq_iff_modEq_mul ab]
  unfold A B
  rw [pair_lcm, pair_lcm]
  constructor
  · intro h
    exact ⟨⟨⟨h 0 (by decide), h 3 (by decide)⟩, h 1 (by decide), h 4 (by decide)⟩,
      h 2 (by decide)⟩
  · rintro ⟨⟨⟨h0, h3⟩, h1, h4⟩, h2⟩ i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

end

section

lemma exponent_residue {d e : ℕ} (he : 2^e ≡ 1 [MOD d]) (a : ℕ) :
    2^a ≡ 2^(a%e) [MOD d] := by
  calc
    2^a = (2^e)^(a/e) * 2^(a%e) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 1^(a/e) * 2^(a%e) [MOD d] := (he.pow _).mul_right _
    _ = _ := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/oeis-a230668.R1.H2.R2.lean#L36-L49 (via LTS Wiki)
lemma exclusions (m : ℕ) (hr : m%20 = 19)
    (h : ∀ i : ℕ, i < 5 → 2^(m+2*i-1) ≡ 1 [MOD m+2*i]) :
    m%100 ≠ 19 ∧ (m%9 = 2 ∨ m%9 = 4 ∨ m%9 = 6 ∨ m%9 = 8) := by
  constructor
  · intro hx
    have hh := (h 3 (by decide)).of_dvd (show 25 ∣ m+2*3 by omega)
    have hh' := (exponent_residue (by decide : 2^20 ≡ 1 [MOD 25]) _).symm.trans hh
    rw [show (m+2*3-1)%20 = 4 by omega] at hh'
    exact (by decide : ¬ 2^4 ≡ 1 [MOD 25]) hh'
  · have miss (i : ℕ) (hi : i < 5) : ¬ 9 ∣ m+2*i := by
      intro hx
      have hh := (h i hi).of_dvd hx
      have hh' := (exponent_residue (by decide : 2^6 ≡ 1 [MOD 9]) _).symm.trans hh
      rw [show (m+2*i-1)%6 = 2 by omega] at hh'
      exact (by decide : ¬ 2^2 ≡ 1 [MOD 9]) hh'
    have ban (i : ℕ) (hi : i < 5) : (m%9+2*i)%9 ≠ 0 := by
      rw [Nat.mod_add_mod]
      exact fun he => miss i hi (Nat.dvd_of_mod_eq_zero he)
    have h0 : m%9 ≠ 0 := by intro e; have u := ban 0 (by decide); rw [e] at u; exact u rfl
    have h1 : m%9 ≠ 7 := by intro e; have u := ban 1 (by decide); rw [e] at u; exact u rfl
    have h2 : m%9 ≠ 5 := by intro e; have u := ban 2 (by decide); rw [e] at u; exact u rfl
    have h3 : m%9 ≠ 3 := by intro e; have u := ban 3 (by decide); rw [e] at u; exact u rfl
    have h4 : m%9 ≠ 1 := by intro e; have u := ban 4 (by decide); rw [e] at u; exact u rfl
    omega

end

section

lemma fixed_gcd (f : ℕ → ℕ) (hf : ∀ {m a b : ℕ}, a ≡ b [MOD m] → f a ≡ f b [MOD m])
    (h2 : f 2 ∣ 900^4) (r D : ℕ) (hd : D ∣ 45)
    (hr : Nat.gcd 40500 (f r) ∣ D) (M L : ℕ) (hm : 0 < M) :
    ∃ m, L < m ∧ m ≡ r [MOD 40500] ∧ Nat.gcd M (f m) ∣ D := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    let d := Nat.gcd M 900
    by_cases h : d = 1
    · have hc : M.Coprime 900 := h
      have hcp := hc.pow_right 4
      have he := Nat.Coprime.of_dvd_right (by decide : 40500 ∣ 900^4) hcp
      obtain ⟨x, hM, hx⟩ := Nat.chineseRemainder he 2 r
      let m := x + (L+1) * M * 40500
      have lt : L < m := by
        have a : L+1 ≤ (L+1)*M := Nat.le_mul_of_pos_right _ hm
        unfold m
        omega
      have eM : m ≡ x [MOD M] := by
        unfold m Nat.ModEq
        rw [Nat.add_mod, Nat.mul_mod _ 40500, Nat.mul_mod_left, zero_mul]
        simp
      have ex : m ≡ x [MOD 40500] := by
        unfold m Nat.ModEq
        simp [Nat.add_mod]
      refine ⟨m, lt, ex.trans hx, ?_⟩
      let g := Nat.gcd M (f m)
      have hg : g ∣ M := Nat.gcd_dvd_left _ _
      have hg' : f m ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hv : g ∣ f 2 :=
        Nat.modEq_zero_iff_dvd.mp (((hf (eM.trans hM)).of_dvd hg).symm.trans hg')
      have hu : g ∣ Nat.gcd M (900^4) := Nat.dvd_gcd hg (hv.trans h2)
      rw [hcp.gcd_eq_one] at hu
      exact hu.trans (one_dvd _)
    · have hpos : 0 < d := Nat.gcd_pos_of_pos_left _ hm
      have hdM : d ∣ M := Nat.gcd_dvd_left _ _
      obtain ⟨k, eq⟩ := hdM
      have hk : 0 < k := Nat.pos_of_mul_pos_left (eq ▸ hm : 0 < d*k)
      have hlt : k < M := by
        rw [eq]
        have ht := Nat.mul_le_mul_right k (by omega : 2 ≤ d)
        omega
      obtain ⟨m, hl, hem, hdk⟩ := ih k hlt hk
      refine ⟨m, hl, hem, ?_⟩
      let g := Nat.gcd M (f m)
      have hgd : g ∣ d * Nat.gcd k (f m) := by
        rw [← Nat.gcd_mul_left]
        exact Nat.dvd_gcd (eq ▸ Nat.gcd_dvd_left M (f m) : g ∣ d*k)
          ((Nat.gcd_dvd_right M (f m)).trans (dvd_mul_left _ _))
      have hg : g ∣ 40500 := hgd.trans
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right M 900) (hdk.trans hd))
      have hv : f m ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact (Nat.dvd_gcd hg (Nat.modEq_zero_iff_dvd.mp
        (((hf hem).of_dvd hg).symm.trans hv))).trans hr

end

section

lemma fixed_tests (r c : ℕ) (hr : (r = 479 ∧ c = 1) ∨ (r = 139 ∧ c = 3))
    (M L : ℕ) (hm : 0 < M) :
    ∃ m : ℕ, L < m ∧ m%40500 = r ∧
      Nat.gcd M (m * (m+2) * (m+4) * (m+6) * (m+8)) ∣ 15*c ∧
      c * 2^(m+14) ≡ c * (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4)
        [MOD Nat.gcd M (m * (m+2) * (m+4) * (m+6) * (m+8))] := by
  let Q := fun m : ℕ => (m * (m+2) * (m+4) * (m+6) * (m+8))
  let P := fun m : ℕ => (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4)
  have hQ {d a b : ℕ} (e : a ≡ b [MOD d]) : Q a ≡ Q b [MOD d] :=
    (((e.mul (e.add_right 2)).mul (e.add_right 4)).mul (e.add_right 6)).mul (e.add_right 8)
  have hP {d a b : ℕ} (e : a ≡ b [MOD d]) : P a ≡ P b [MOD d] :=
    ((((e.mul_left 20496).add_left 32768).add ((e.pow 2).mul_left 5220)).add
      ((e.pow 3).mul_left 612)).add ((e.pow 4).mul_left 27)
  have ha : 15*c ∣ 45 := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hb : Nat.gcd 40500 (Q r) ∣ 15*c := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨m, hl, he, hd⟩ := fixed_gcd Q hQ (by decide) r (15*c) ha hb M L hm
  have hr' : r < 40500 := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  refine ⟨m, hl, ?_, hd, ?_⟩
  · exact Eq.trans he (Nat.mod_eq_of_lt hr')
  have hp : 2^12 ≡ 1 [MOD 15*c] := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hres : (m+14)%12 = (r+14)%12 :=
    (he.of_dvd (by decide : 12 ∣ 40500)).add_right 14
  have base : c * 2^((r+14)%12) ≡ c * P r [MOD 15*c] := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  apply Nat.ModEq.of_dvd hd
  change c * 2^(m+14) ≡ c * P m [MOD 15*c]
  have ht := exponent_residue hp (m+14)
  rw [hres] at ht
  exact ((ht.mul_left c).trans base).trans
    ((hP (he.of_dvd (ha.trans (by decide : 45 ∣ 40500)))).symm.mul_left c)

end

lemma fermat_iff (m : ℕ) (hm : 1 < m) (ho : Odd m) :
    OMA.S_oeis_a230668.Good m ↔ 2^(m-1) ≡ 1 [MOD m] := by
  have e : 1 % m = 1 := Nat.mod_eq_of_lt hm
  constructor
  · rintro (hp | ⟨_, h⟩)
    · exact Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr ho)
    · rwa [Nat.ModEq, e]
  · intro h
    exact Or.inr ⟨hm, by rwa [Nat.ModEq, e] at h⟩

lemma quartic_iff (m : ℕ) (hm : 1 < m) (ho : Odd m) :
    (∀ i : ℕ, i < 5 → OMA.S_oeis_a230668.Good (m+2*i)) ↔
    (if m%3 = 2 then 1 else 3) * 2^(m+14) ≡
    (if m%3 = 2 then 1 else 3) * (32768 + 20496*m + 5220*m^2 + 612*m^3 + 27*m^4)
      [MOD (m * (m+2) * (m+4) * (m+6) * (m+8))] := by
  rw [← join_five m _ _ ho]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hodd : Odd (m+2*i) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k+i, by omega⟩
  exact (fermat_iff _ (by omega) hodd).trans (shift_test m i hm ho hi)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H2_R1.H2 := by
  intro h1 h2 m hm hr _ h
  have ho : Odd m := ⟨m/2, by omega⟩
  have e := (quartic_iff m (by omega) ho).mp h
  obtain ⟨h100, h9⟩ := exclusions m hr (by
    intro i hi
    have hodd : Odd (m+2*i) := ⟨m/2+i, by omega⟩
    exact (fermat_iff _ (by omega) hodd).mp (h i hi))
  have hc : m%9%3 = m%3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 9)
  by_cases ht : m%3 = 2
  · rw [if_pos ht, one_mul, one_mul] at e
    refine h1 m hm hr h100 ?_ e
    rcases h9 with h9 | h9 | h9 | h9 <;> rw [h9] at hc <;> omega
  · rw [if_neg ht] at e
    refine h2 m hm hr h100 ?_ e
    rcases h9 with h9 | h9 | h9 | h9 <;> rw [h9] at hc <;> omega

end OMA.R_oeis_a230668_R1_H2_R1_H2_R2
