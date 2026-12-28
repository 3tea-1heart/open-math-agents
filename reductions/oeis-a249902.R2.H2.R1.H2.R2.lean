import OMAReductions.R_oeis_a249902_R2_H2_R1
import Mathlib

-- Reduction oeis-a249902.R2.H2.R1.H2.R2 of step oeis-a249902.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a249902_R2_H2_R1_H2_R2

variable {k p x : ℕ}

private lemma pow_two_half (hp : p.Prime) (h2 : p ≠ 2) :
    (2 : ZMod p)^(p/2) = (ZMod.χ₈ (p : ZMod 8) : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two h2] at h
  norm_num at h
  exact h.symm

private lemma char3 (a : ℕ) :
    legendreSym 3 a = legendreSym 3 (↑(a%3) : ℤ) := by
  simpa using legendreSym.mod 3 a

private lemma pow_three_half (hp : p.Prime) (h : p%12 = 5 ∨ p%12 = 7) :
    (3 : ZMod p)^(p/2) = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr := legendreSym.quadratic_reciprocity' (by decide : 3 ≠ 2) (by omega : p ≠ 2)
  rw [char3 p, show 3/2 = (1:ℕ) by decide, one_mul] at hr
  have hc : legendreSym p 3 = -1 := by
    rcases h with h|h
    · have he : Even (p/2) := Nat.even_iff.mpr (by omega)
      rw [he.neg_one_pow, show p%3 = 2 by omega] at hr
      have h2 : legendreSym 3 2 = -1 := by decide
      norm_num [h2] at hr
      exact hr
    · have he : Odd (p/2) := Nat.odd_iff.mpr (by omega)
      rw [he.neg_one_pow, show p%3 = 1 by omega] at hr
      norm_num at hr
      exact hr
  have h3 := legendreSym.eq_pow p 3
  rw [hc] at h3
  norm_num at h3
  exact h3.symm

private lemma pow_two_pos (hp : p.Prime) (h : p%8 = 1) :
    (2 : ZMod p)^(p/2) = 1 := by
  rw [pow_two_half hp (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (show ¬p%2 = 0 by omega),if_pos (Or.inl h)]
  norm_num

private lemma pow_two_neg (hp : p.Prime) (h : p%8 = 3 ∨ p%8 = 5) :
    (2 : ZMod p)^(p/2) = -1 := by
  rw [pow_two_half hp (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (show ¬p%2 = 0 by omega),if_neg (show ¬(p%8 = 1 ∨ p%8 = 7) by omega)]
  norm_num

private lemma char5 [Fact (Nat.Prime 5)] (a : ℕ) :
    legendreSym 5 a = legendreSym 5 (↑(a%5) : ℤ) := by
  simpa using legendreSym.mod 5 a

private lemma half_five [Fact (Nat.Prime 5)] (hp : p.Prime) (h2 : p ≠ 2) :
    (5 : ZMod p)^(p/2) = (legendreSym 5 (↑(p%5) : ℤ) : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr := legendreSym.quadratic_reciprocity' (by decide : 5 ≠ 2) h2
  rw [char5 p, (show Even (5/2*(p/2)) from ⟨p/2,by omega⟩).neg_one_pow,one_mul] at hr
  have h := legendreSym.eq_pow p 5
  norm_num at hr
  rw [hr] at h
  norm_num at h
  exact h.symm

private lemma five_pos (hp : p.Prime) (h : 3 ≤ p) (hs : p%5 = 1 ∨ p%5 = 4) :
    (5 : ZMod p)^(p/2) = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [half_five hp (by omega)]
  have he : legendreSym 5 (↑(p%5) : ℤ) = 1 := by
    rcases hs with hs|hs <;> rw [hs] <;> decide
  rw [he,Int.cast_one]

private lemma five_neg (hp : p.Prime) (h : 3 ≤ p) (hs : p%5 = 2 ∨ p%5 = 3) :
    (5 : ZMod p)^(p/2) = -1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [half_five hp (by omega)]
  have he : legendreSym 5 (↑(p%5) : ℤ) = -1 := by
    rcases hs with hs|hs <;> rw [hs] <;> decide
  rw [he,Int.cast_neg,Int.cast_one]

private lemma lower_eq (hx : 3 ≤ x) :
    (2:ZMod (2*x-1)) * (x:ℕ) = 1 := by
  have h0 := ZMod.natCast_self (2*x-1)
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h0
  exact sub_eq_zero.mp h0

private lemma upper_eq (x : ℕ) : (2:ZMod (2*x+1)) * (x:ℕ) + 1 = 0 := by
  have he := ZMod.natCast_self (2*x+1)
  push_cast at he
  exact he

private lemma five_pair_pos (hx : 3 ≤ x) (hx5 : x%5 = 1)
    (ha : (2*x-1).Prime) (hb : (2*x+1).Prime) :
    5^x ≡ 6*x+2 [MOD (2*x-1)*(2*x+1)] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes ha hb).mpr (by omega))).mp
  constructor
  · have h := five_pos ha (by omega) (by omega)
    rw [show (2*x-1)/2 = x-1 by omega] at h
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    have he : (5:ZMod (2*x-1))^x = 5 := by
      calc
        _ = (5:ZMod (2*x-1))^(x-1)*5 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ x)]
        _ = 5 := by rw [h,one_mul]
    rw [he]
    linear_combination -3 * lower_eq hx
  · have h := five_neg hb (by omega) (by omega)
    rw [show (2*x+1)/2 = x by omega] at h
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [h]
    linear_combination -3 * upper_eq x

private lemma five_pair_neg (hx : 3 ≤ x) (hx5 : x%5 = 4)
    (ha : (2*x-1).Prime) (hb : (2*x+1).Prime) :
    (2*x-1)*(2*x+1) ∣ 5^x+(6*x+2) := by
  apply ((Nat.coprime_primes ha hb).mpr (by omega)).mul_dvd_of_dvd_of_dvd
  · have h := five_neg ha (by omega) (by omega)
    rw [show (2*x-1)/2 = x-1 by omega] at h
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    have he : (5:ZMod (2*x-1))^x = -5 := by
      calc
        _ = (5:ZMod (2*x-1))^(x-1)*5 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ x)]
        _ = -5 := by rw [h];ring
    rw [he]
    linear_combination 3 * lower_eq hx
  · have h := five_pos hb (by omega) (by omega)
    rw [show (2*x+1)/2 = x by omega] at h
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h]
    linear_combination 3 * upper_eq x

private lemma three_pair (hx : 3 ≤ x) (h3 : 3 ∣ x) (h4 : x%4 = 1)
    (ha : (2*x-1).Prime) (hb : (2*x+1).Prime) :
    (2*x-1)*(2*x+1) ∣ 3^x+2*x+2 := by
  apply ((Nat.coprime_primes ha hb).mpr (by omega)).mul_dvd_of_dvd_of_dvd
  · have h := pow_three_half ha (by omega)
    rw [show (2*x-1)/2 = x-1 by omega] at h
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    have hv : (3:ZMod (2*x-1))^x = -3 := by
      calc
        _ = (3:ZMod (2*x-1))^(x-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ x)]
        _ = -3 := by rw [h]; ring
    rw [hv, lower_eq hx]
    ring
  · have h := pow_three_half hb (by omega)
    rw [show (2*x+1)/2 = x by omega] at h
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h]
    linear_combination upper_eq x

private lemma period {a m d : ℕ} (h : a^d ≡ 1 [MOD m]) (b : ℕ) :
    a^b ≡ a^(b%d) [MOD m] := by
  calc
    a^b = (a^d)^(b/d) * a^(b%d) := by rw [←pow_mul,←pow_add,Nat.div_add_mod]
    _ ≡ 1^(b/d) * a^(b%d) [MOD m] := (h.pow _).mul_right _
    _ = _ := by rw [one_pow,one_mul]

private lemma mod16 :
    3^k % 16 = 3^(k%4) % 16 :=
  period (by decide : 3^4 ≡ 1 [MOD 16]) k

private lemma repunit_even (hk : k%4 = 0) (hR : ((3^(k+1)-1)/2).Prime) :
    2^(((3^(k+1)-1)/2)/2) ≡ 1 [MOD (3^(k+1)-1)/2] := by
  have hm := mod16 (k:=k)
  rw [hk,pow_zero] at hm
  have he : (3^(k+1)-1)/2 % 8 = 1 := by rw [pow_succ];omega
  rw [←ZMod.natCast_eq_natCast_iff]
  push_cast
  exact pow_two_pos hR he

private lemma repunit_odd (hk : k%4 = 2) (hR : ((3^(k+1)-1)/2).Prime) :
    ((3^(k+1)-1)/2) ∣ 2^(((3^(k+1)-1)/2)/2)+1 := by
  have hm := mod16 (k:=k)
  rw [hk] at hm
  norm_num at hm
  have he : (3^(k+1)-1)/2 % 8 = 5 := by rw [pow_succ];omega
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow_two_neg hR (Or.inr he),neg_add_cancel]

private lemma prime_small {m : ℕ} (hp : p.Prime) (hm : 0 < m) (hl : m < p) :
    p.Coprime m :=
  hp.coprime_iff_not_dvd.mpr (fun h => hl.not_ge (Nat.le_of_dvd hm h))

private lemma small_product {d r : ℕ} (hx : 3 ≤ x) (hr : x ≤ r)
    (ha : (2*x-1).Prime) (hb : (2*x+1).Prime) (hc : r.Prime)
    (hd : 1 < d) (hdx : d < x) (hdv : d ∣ (2*x-1)*(2*x+1)*r) : False := by
  have h := ((prime_small ha (show 0 < d by omega) (by omega)).mul_left
    (prime_small hb (by omega) (by omega))).mul_left (prime_small hc (by omega) (by omega))
  have he := h.symm
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left hdv] at he
  omega

private lemma sieve {T B C : ℕ} (hper : 3^T ≡ 1 [MOD B]) (ht : C ∣ T)
    (hb : 0 < B) (hs : B < 2*3^k-1) (hc : 0 < C) (hcs : C < k+1)
    (hp : (k+1).Prime) (ha : (2*3^k-1).Prime) (hz : (2*3^k+1).Prime) :
    ((2*3^(k%T)-1)*(2*3^(k%T)+1)).Coprime B ∧ (k%T+1).Coprime C := by
  have ht' := ((Nat.mod_modEq k T).of_dvd ht).add_right 1
  have hm := (period hper k).mul_left 2
  have hsub := Nat.ModEq.sub_right (show 1 ≤ 2*3^k from Nat.succ_le_of_lt (by positivity))
    (show 1 ≤ 2*3^(k%T) from Nat.succ_le_of_lt (by positivity)) hm
  have hpair := hsub.mul (hm.add_right 1)
  rw [Nat.coprime_iff_gcd_eq_one, ← hpair.gcd_eq,
    Nat.coprime_iff_gcd_eq_one, ht'.gcd_eq]
  exact ⟨(prime_small ha hb hs).mul_left (prime_small hz hb (by omega)), prime_small hp hc hcs⟩

private lemma sieve_finite {n B C : ℕ} (F : ℕ → Prop)
    (hk : 5000 < k) (h30 : k%30 = 12)
    (hp : (k+1).Prime) (ha : (2*3^k-1).Prime) (hz : (2*3^k+1).Prime)
    (hn : 0 < n) (hb : 0 < B ∧ B < 1000000) (hc : 0 < C ∧ C < 5000)
    (hper : 3^(30*n) ≡ 1 [MOD B]) (ht : C ∣ 30*n)
    (h : ∀ i : Fin n, let r := 30*i.val+12
         ((2*3^r-1)*(2*3^r+1)).Coprime B ∧ (r+1).Coprime C → F r) :
    F (k%(30*n)) := by
  have hbig : 1000000 < 2*3^k-1 := by
    have hpow : 3^13 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  have ha' := sieve hper ht hb.1 (by omega) hc.1 (by omega) hp ha hz
  have hi := Nat.mod_lt k (show 0 < 30*n by positivity)
  have hr : k%(30*n)%30 = 12 := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), h30]
  have h0 := h ⟨k%(30*n)/30,by omega⟩
  dsimp only at h0
  rw [show 30*(k%(30*n)/30)+12=k%(30*n) by omega] at h0
  exact h0 ha'

set_option maxHeartbeats 1500000 in
private lemma initial_filter (hk : 5000 < k) (h30 : k%30 = 12)
    (hres : k%210 ∈ ([12, 42, 72, 102, 192] : List ℕ))
    (hp : (k+1).Prime) (ha : (2*3^k-1).Prime) (hz : (2*3^k+1).Prime) :
    (k%4 = 0 ∧ k%5040 ∈ ([12, 72, 192, 252, 312, 612, 672, 732, 852, 912,
        1032, 1092, 1152, 1272, 1452, 1512, 1572, 1752, 1872, 1932,
        1992, 2112, 2292, 2352, 2412, 2532, 2592, 2712, 2772, 2832,
        3132, 3192, 3252, 3372, 3432, 3552, 3612, 3672, 3792, 3972,
        4032, 4092, 4272, 4392, 4452, 4512, 4632, 4812, 4872, 4932] : List ℕ)) ∨
    (k%4 = 2 ∧ k%5040 ∈ ([102, 222, 462, 702, 822, 942, 1302, 1542, 1662, 1782,
        1902, 2142, 2382, 2502, 2622, 2742, 2982, 3222, 3342, 3462,
        3822, 4062, 4182, 4302, 4422, 4662, 4902, 5022] : List ℕ)) := by
  have h := sieve_finite (n:=168) (B:=243967) (C:=7)
    (fun r => r%210 ∈ ([12, 42, 72, 102, 192] : List ℕ) →
    (r%4 = 0 ∧ r ∈ ([12, 72, 192, 252, 312, 612, 672, 732, 852, 912,
        1032, 1092, 1152, 1272, 1452, 1512, 1572, 1752, 1872, 1932,
        1992, 2112, 2292, 2352, 2412, 2532, 2592, 2712, 2772, 2832,
        3132, 3192, 3252, 3372, 3432, 3552, 3612, 3672, 3792, 3972,
        4032, 4092, 4272, 4392, 4452, 4512, 4632, 4812, 4872, 4932] : List ℕ)) ∨
    (r%4 = 2 ∧ r ∈ ([102, 222, 462, 702, 822, 942, 1302, 1542, 1662, 1782,
        1902, 2142, 2382, 2502, 2622, 2742, 2982, 3222, 3342, 3462,
        3822, 4062, 4182, 4302, 4422, 4662, 4902, 5022] : List ℕ))) hk h30 hp ha hz
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  rw [Nat.mod_mod_of_dvd _ (by decide : 210 ∣ 30*168),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 30*168)] at h
  exact h hres

set_option maxHeartbeats 1500000 in
private lemma other_filters (hk : 5000 < k) (h30 : k%30 = 12)
    (hp : (k+1).Prime) (ha : (2*3^k-1).Prime) (hz : (2*3^k+1).Prime) :
    k%11 ∉ ([4, 10] : List ℕ) ∧
    k%13 ∉ ([11, 12] : List ℕ) ∧
    k%23 ∉ ([6, 22] : List ℕ) ∧
    k%29 ∉ ([11, 28] : List ℕ) ∧
    k%31 ∉ ([1, 30] : List ℕ) ∧
    k%37 ∉ ([5, 36] : List ℕ) ∧
    k%41 ∉ ([37, 40] : List ℕ) ∧
    k%43 ∉ ([33, 42] : List ℕ) ∧
    k%47 ∉ ([29, 46] : List ℕ) ∧
    k%59 ∉ ([22, 58] : List ℕ) ∧
    k%61 ∉ ([35, 60] : List ℕ) ∧
    k%73 ∉ ([14, 22, 72] : List ℕ) ∧
    k%83 ∉ ([19, 72, 82] : List ℕ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := sieve_finite (n:=22) (B:=23) (C:=11)
      (fun r => r%11 ∉ ([4, 10] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 30*22)] at h
  · have h := sieve_finite (n:=26) (B:=131) (C:=13)
      (fun r => r%13 ∉ ([11, 12] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 30*26)] at h
  · have h := sieve_finite (n:=46) (B:=47) (C:=23)
      (fun r => r%23 ∉ ([6, 22] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 23 ∣ 30*46)] at h
  · have h := sieve_finite (n:=58) (B:=59) (C:=29)
      (fun r => r%29 ∉ ([11, 28] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 29 ∣ 30*58)] at h
  · have h := sieve_finite (n:=62) (B:=311) (C:=31)
      (fun r => r%31 ∉ ([1, 30] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 31 ∣ 30*62)] at h
  · have h := sieve_finite (n:=74) (B:=223) (C:=37)
      (fun r => r%37 ∉ ([5, 36] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 37 ∣ 30*74)] at h
  · have h := sieve_finite (n:=82) (B:=83) (C:=41)
      (fun r => r%41 ∉ ([37, 40] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 41 ∣ 30*82)] at h
  · have h := sieve_finite (n:=86) (B:=431) (C:=43)
      (fun r => r%43 ∉ ([33, 42] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 43 ∣ 30*86)] at h
  · have h := sieve_finite (n:=94) (B:=283) (C:=47)
      (fun r => r%47 ∉ ([29, 46] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 47 ∣ 30*94)] at h
  · have h := sieve_finite (n:=118) (B:=2833) (C:=59)
      (fun r => r%59 ∉ ([22, 58] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 59 ∣ 30*118)] at h
  · have h := sieve_finite (n:=122) (B:=1831) (C:=61)
      (fun r => r%61 ∉ ([35, 60] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 61 ∣ 30*122)] at h
  · have h := sieve_finite (n:=146) (B:=769567) (C:=73)
      (fun r => r%73 ∉ ([14, 22, 72] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 73 ∣ 30*146)] at h
  · have h := sieve_finite (n:=166) (B:=83333) (C:=83)
      (fun r => r%83 ∉ ([19, 72, 82] : List ℕ)) hk h30 hp ha hz
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 83 ∣ 30*166)] at h

def H1 : Prop := ∀ k : ℕ, 5000 < k →
    k%5040 ∈ ([12, 72, 192, 252, 312, 612, 672, 732, 852, 912,
        1032, 1092, 1152, 1272, 1452, 1512, 1572, 1752, 1872, 1932,
        1992, 2112, 2292, 2352, 2412, 2532, 2592, 2712, 2772, 2832,
        3132, 3192, 3252, 3372, 3432, 3552, 3612, 3672, 3792, 3972,
        4032, 4092, 4272, 4392, 4452, 4512, 4632, 4812, 4872, 4932] : List ℕ) →
    (k%11 ∉ ([4, 10] : List ℕ) ∧
    k%13 ∉ ([11, 12] : List ℕ) ∧
    k%23 ∉ ([6, 22] : List ℕ) ∧
    k%29 ∉ ([11, 28] : List ℕ) ∧
    k%31 ∉ ([1, 30] : List ℕ) ∧
    k%37 ∉ ([5, 36] : List ℕ) ∧
    k%41 ∉ ([37, 40] : List ℕ) ∧
    k%43 ∉ ([33, 42] : List ℕ) ∧
    k%47 ∉ ([29, 46] : List ℕ) ∧
    k%59 ∉ ([22, 58] : List ℕ) ∧
    k%61 ∉ ([35, 60] : List ℕ) ∧
    k%73 ∉ ([14, 22, 72] : List ℕ) ∧
    k%83 ∉ ([19, 72, 82] : List ℕ)) →
    (k+1).Prime →
    let x := 3^k
    let D := (2*x-1)*(2*x+1)
    let R := (3^(k+1)-1)/2
    D ∣ 3^x+2*x+2 →
    5^x ≡ 6*x+2 [MOD D] →
    2^(R/2) ≡ 1 [MOD R] →
    ∃ d : ℕ, 1 < d ∧ d < x ∧ d ∣ D*R

def H2 : Prop := ∀ k : ℕ, 5000 < k →
    k%5040 ∈ ([102, 222, 462, 702, 822, 942, 1302, 1542, 1662, 1782,
        1902, 2142, 2382, 2502, 2622, 2742, 2982, 3222, 3342, 3462,
        3822, 4062, 4182, 4302, 4422, 4662, 4902, 5022] : List ℕ) →
    (k%11 ∉ ([4, 10] : List ℕ) ∧
    k%13 ∉ ([11, 12] : List ℕ) ∧
    k%23 ∉ ([6, 22] : List ℕ) ∧
    k%29 ∉ ([11, 28] : List ℕ) ∧
    k%31 ∉ ([1, 30] : List ℕ) ∧
    k%37 ∉ ([5, 36] : List ℕ) ∧
    k%41 ∉ ([37, 40] : List ℕ) ∧
    k%43 ∉ ([33, 42] : List ℕ) ∧
    k%47 ∉ ([29, 46] : List ℕ) ∧
    k%59 ∉ ([22, 58] : List ℕ) ∧
    k%61 ∉ ([35, 60] : List ℕ) ∧
    k%73 ∉ ([14, 22, 72] : List ℕ) ∧
    k%83 ∉ ([19, 72, 82] : List ℕ)) →
    (k+1).Prime →
    let x := 3^k
    let D := (2*x-1)*(2*x+1)
    let R := (3^(k+1)-1)/2
    D ∣ 3^x+2*x+2 →
    D ∣ 5^x+(6*x+2) →
    R ∣ 2^(R/2)+1 →
    ∃ d : ℕ, 1 < d ∧ d < x ∧ d ∣ D*R

theorem main : H1 → H2 → OMA.R_oeis_a249902_R2_H2_R1.H2 := by
  intro h₁ h₂ k hk hres hp ha hb hr
  have h30 : k%30 = 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
    omega
  have hx : 3 ≤ 3^k := by
    simpa using Nat.pow_le_pow_right (n:=3) (by decide) (show 1 ≤ k by omega)
  have hxr : 3^k ≤ (3^(k+1)-1)/2 := by rw [pow_succ]; omega
  have h3 : 3 ∣ 3^k := dvd_pow_self _ (by omega)
  have h4 : 3^k%4 = 1 := by
    have hm : 3^k%4 = 3^(k%2)%4 := period (by decide : 3^2 ≡ 1 [MOD 4]) k
    rw [hm, show k%2 = 0 by omega]
    decide
  have h5 : 3^k%5 = 3^(k%4)%5 := period (by decide : 3^4 ≡ 1 [MOD 5]) k
  have pair3 := three_pair hx h3 h4 ha hb
  have rest := other_filters hk h30 hp ha hb
  rcases initial_filter hk h30 hres hp ha hb with ⟨hs,hsieve⟩|⟨hs,hsieve⟩
  · have hpos : 3^k%5 = 1 := by rw [h5,hs]; decide
    obtain ⟨d,hd,hdx,hdv⟩ := h₁ k hk hsieve rest hp pair3
      (five_pair_pos hx hpos ha hb) (repunit_even hs hr)
    exact small_product hx hxr ha hb hr hd hdx hdv
  · have hneg : 3^k%5 = 4 := by rw [h5,hs]; decide
    obtain ⟨d,hd,hdx,hdv⟩ := h₂ k hk hsieve rest hp pair3
      (five_pair_neg hx hneg ha hb) (repunit_odd hs hr)
    exact small_product hx hxr ha hb hr hd hdx hdv

end OMA.R_oeis_a249902_R2_H2_R1_H2_R2
