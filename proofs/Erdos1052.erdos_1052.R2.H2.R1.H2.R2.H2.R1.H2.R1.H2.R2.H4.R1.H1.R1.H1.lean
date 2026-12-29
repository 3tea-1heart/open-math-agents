import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1_H1_R1

-- Source: https://www.erdosproblems.com/1052
-- Credit: @PythonProgrammer77
-- The extraction of a forced prime generalizes the argument in #390366.
open Finset

private theorem forced {S : Finset ℕ} {a z e p : ℕ} (hr : ∀ r ∈ S, Nat.Prime r)
    (hp : p.Prime) (h2 : ¬ p ∣ 2) (hz : ¬ p ∣ z)
    (h : p ∣ 2^(a+1) * z^e * (∏ r ∈ S, r)) : p ∈ S := by
  have hd := (hp.dvd_mul.mp h).resolve_left (fun h0 =>
    (hp.dvd_mul.mp h0).elim (fun h' => h2 (hp.dvd_of_dvd_pow h'))
      (fun h' => hz (hp.dvd_of_dvd_pow h')))
  obtain ⟨r, hrS, hpr⟩ :=
    ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun t : ℕ => t)).mp hd
  have e' := ((Nat.dvd_prime (hr r hrS)).mp hpr).resolve_left hp.ne_one
  exact e'.symm ▸ hrS

private def fits (a z e b : ℕ) (S : Finset ℕ) : Prop :=
  (2^a+1) * b * (∏ r ∈ S, (r+1)) ∣ 2^(a+1) * z^e * (∏ r ∈ S, r)

-- Cancel p on both sides. Its successor now contributes to the known divisor.
private theorem strip {S : Finset ℕ} {a z e b p : ℕ} (h : fits a z e b S)
    (hp : p.Prime) (hd : p ∣ b) (hm : p ∈ S) :
    fits a z e (b / p * (p+1)) (S.erase p) := by
  unfold fits
  apply Nat.dvd_of_mul_dvd_mul_left hp.pos
  have h₁ := Finset.mul_prod_erase S (fun r : ℕ => r + 1) hm
  have h₂ := Finset.mul_prod_erase S (fun r : ℕ => r) hm
  calc
    _ = (2^a+1) * (p * (b / p)) * ((p+1) * ∏ r ∈ S.erase p, (r+1)) := by ring
    _ = (2^a+1) * b * (∏ r ∈ S, (r+1)) := by rw [Nat.mul_div_cancel' hd, h₁]
    _ ∣ 2^(a+1) * z^e * (∏ r ∈ S, r) := h
    _ = _ := by rw [← h₂]; ring

private theorem residuePrime (n : ℕ) (h : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    have hx : x % 3 = 2 ∨ y % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hn
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    rcases hx with hx | hy
    · obtain ⟨q, hp, hd, hq⟩ := ihx hx
      exact ⟨q, hp, dvd_mul_of_dvd_left hd _, hq⟩
    · obtain ⟨q, hp, hd, hq⟩ := ihy hy
      exact ⟨q, hp, dvd_mul_of_dvd_right hd _, hq⟩

-- A second factor of 3 comes either from 2^a+1 or from some q+1.
private theorem factorThree {a z e b : ℕ} {S : Finset ℕ}
    (hz : z.Prime) (hz4 : z % 4 = 3) (ha : 5 ≤ a)
    (hr : ∀ r ∈ S, Nat.Prime r) (h : fits a z e b S) :
    3 ∣ (2^a+1) * (∏ r ∈ S, (r+1)) := by
  by_cases ho : Odd a
  · have hd := ho.nat_add_dvd_pow_add_pow 2 1
    rw [one_pow] at hd
    exact dvd_mul_of_dvd_left hd _
  rw [Nat.odd_iff] at ho
  have ev : 2 * (a/2) = a := by omega
  have hm := ((show 2^2 ≡ 1 [MOD 3] by decide).pow (a/2)).add_right 1
  rw [← pow_mul, ev, one_pow] at hm
  obtain ⟨q, hp, hd, hq⟩ := residuePrime (2^a+1) hm
  have h2 : ¬ q ∣ 2 := by
    intro he
    have hh : q ∣ 2^a := dvd_trans he (dvd_pow_self 2 (by omega : a ≠ 0))
    exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hh).mpr hd))
  have hqz : ¬ q ∣ z := by
    intro he
    have qz := ((Nat.dvd_prime hz).mp he).resolve_left hp.ne_one
    rw [qz, ← ev, mul_comm 2 (a/2), pow_mul] at hd
    let _ : Fact z.Prime := ⟨hz⟩
    have hn := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one
      (eq_neg_iff_add_eq_zero.mpr hn) hz4
  have hs : q ∈ S := forced hr hp h2 hqz
    (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd b) _) h)
  exact dvd_mul_of_dvd_right
    (dvd_trans (by omega : 3 ∣ q+1) (dvd_prod_of_mem (fun r => r+1) hs)) _

private theorem impossible {a z e b : ℕ} {S : Finset ℕ}
    (hz : z.Prime) (hl : 5 ≤ z) (ha : 5 ≤ a) (hr : ∀ r ∈ S, Nat.Prime r)
    (h : fits a z e b S) (hb : 3 ∣ b) (hz4 : z % 4 = 3) : False := by
  have h9 : 3*3 ∣ 2^(a+1) * z^e * (∏ r ∈ S, r) := by
    refine dvd_trans ?_ h
    rw [mul_right_comm (2^a+1)]
    exact mul_dvd_mul (factorThree hz hz4 ha hr h) hb
  have h3 : ¬ 3 ∣ z := fun h' => by
    have := (Nat.dvd_prime hz).mp h'
    omega
  have hm : 3 ∈ S := forced hr Nat.prime_three (by decide) h3
    (dvd_trans (dvd_mul_right 3 3) h9)
  rw [← Finset.mul_prod_erase S (fun r : ℕ => r) hm, mul_left_comm] at h9
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h9
  have hr' : ∀ r ∈ S.erase 3, Nat.Prime r := fun r h' => hr r (mem_of_mem_erase h')
  exact Finset.notMem_erase _ _ (forced hr' Nat.prime_three (by decide) h3 hd)

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun m => decide (2 ≤ m → ¬ m ∣ p))

private theorem smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hd⟩ := h
  exact Nat.prime_def_le_sqrt.mpr ⟨hp, fun m hm hle =>
    hd m (List.mem_range.mpr (Nat.lt_succ_of_le hle)) hm⟩

-- A nonempty route names the next forced prime. Stop on a repeated prime
-- or when the residual divisor contains 3 and z is 3 modulo 4.
private def valid (z b : ℕ) (seen : List ℕ) : List ℕ → Bool
  | [] => decide (3 ∣ b ∧ z % 4 = 3)
  | p :: ps =>
      decide (¬ p ∣ 2 ∧ ¬ p ∣ z ∧ p ∣ b) && smallPrime p &&
      (decide (p ∈ seen) || valid z (b / p * (p+1)) (p :: seen) ps)

private theorem valid_sound {a z e b : ℕ} {S : Finset ℕ} {seen trace : List ℕ}
    (hz : z.Prime) (hl : 5 ≤ z) (ha : 5 ≤ a) (hr : ∀ r ∈ S, Nat.Prime r)
    (h : fits a z e b S) (hs : ∀ r ∈ seen, r ∉ S)
    (ok : valid z b seen trace = true) : False := by
  induction trace generalizing S b seen with
  | nil =>
    simp only [valid, decide_eq_true_eq] at ok
    exact impossible hz hl ha hr h ok.1 ok.2
  | cons p ps ih =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨h2, hqz, hd⟩, test⟩, rest⟩ := ok
    have hp := smallPrime_sound test
    have hm : p ∈ S := forced hr hp h2 hqz
      (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd (2^a+1)) _) h)
    rcases rest with mem | next'
    · exact hs p mem hm
    refine ih (fun r hr' => hr r (mem_of_mem_erase hr')) (strip h hp hd hm) ?_ next'
    intro r mem hr'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Finset.notMem_erase _ _ hr'
    · exact hs r mem (mem_of_mem_erase hr')

private def route : ℕ → List ℕ
  | 7 => [5]
  | 13 => [5, 3, 17, 3]
  | 17 => [5, 3, 29, 3]
  | 19 => [181, 7, 13, 7]
  | 23 => [5]
  | 29 => [421, 211, 53, 3, 3]
  | 31 => [13, 7, 37, 19, 5]
  | 37 => [5, 3, 137, 3]
  | 41 => [29, 3, 5, 3]
  | 43 => [5]
  | 47 => [5]
  | 53 => [5, 3, 281, 3]
  | 59 => [1741, 13, 7, 67, 17]
  | 61 => [1861, 7, 7]
  | 67 => [5]
  | 71 => [2521, 13, 7, 97, 7]
  | 73 => [5, 3, 13, 7, 41, 3]
  | 79 => [3121, 7, 223, 7]
  | 83 => [5]
  | 89 => [17, 3, 3]
  | 97 => [5, 3, 941, 3]
  | 101 => [5101, 2551, 11, 3, 29, 3]
  | 103 => [5]
  | 107 => [5]
  | 109 => [13, 7, 457, 229, 5, 3, 23, 3]
  | 113 => [5, 3, 1277, 3]
  | 127 => [5]
  | 131 => [8581, 7, 613, 307, 7]
  | 137 => [5, 3, 1877, 3]
  | 139 => [9661, 4831, 151, 19, 5]
  | 149 => [17, 3, 3]
  | 151 => [13, 7, 877, 439, 5]
  | 157 => [5, 3, 5]
  | 163 => [5]
  | 167 => [5]
  | 173 => [5, 3, 41, 3]
  | 179 => [37, 19, 5]
  | 191 => [17]
  | 193 => [5, 3, 5]
  | 197 => [5, 3, 3881, 3]
  | 199 => [19801, 9901, 4951, 619, 5]
  | 211 => [113]
  | 223 => [5]
  | 227 => [5]
  | 229 => [13, 7, 2017, 1009, 5, 3, 101, 3]
  | 233 => [5, 3, 61, 31, 89, 3]
  | 239 => [13, 7, 13]
  | 241 => [113, 3, 19, 5, 3]
  | 251 => [17]
  | 257 => [5, 3, 5]
  | 263 => [5]
  | 269 => [97, 7, 7]
  | 271 => [36721, 7, 43, 11]
  | 277 => [5, 3, 7673, 3]
  | 281 => [13, 7, 3037, 7]
  | 283 => [5]
  | 293 => [5, 3, 5]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked : ∀ z ∈ List.range 301, 5 ≤ z → z.Prime →
    z ≠ 5 → z ≠ 11 → z ≠ 181 → valid z (z^2+1) [] (route z) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1_H1_R1.H1 := by
  intro z e a hu S hz hl _ _ he ha hS _ eq
  by_cases h5 : z = 5
  · exact Or.inl h5
  by_cases h11 : z = 11
  · exact Or.inr (Or.inl h11)
  by_cases h181 : z = 181
  · exact Or.inr (Or.inr h181)
  have odd : Odd (e/2) := Nat.odd_iff.mpr (by omega)
  have hd := odd.nat_add_dvd_pow_add_pow (z^2) 1
  rw [one_pow, ← pow_mul, show 2 * (e/2) = e by omega] at hd
  have h : fits a z e (z^2+1) S := by
    unfold fits
    rw [← eq]
    exact mul_dvd_mul (Nat.mul_dvd_mul_left _ hd) (dvd_refl _)
  have ok := checked z (List.mem_range.mpr (by omega)) hl hz h5 h11 h181
  exact (valid_sound hz hl ha (fun p hp => (hS p hp).1) h (by simp) ok).elim
