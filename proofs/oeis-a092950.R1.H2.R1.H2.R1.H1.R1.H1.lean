import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: OEIS A092950, including the two closed forms.
-- Source: https://github.com/PythonProgrammer77/open-math-agents/blob/0b6159d4a40389623026c50213068e79fe9ecbff/proofs/oeis-a081237.R2.H1.R1.H1.lean
-- Reuse the geometric comb argument. The shifted odd-prime indexing
-- builds on @damred's coverage through 2^20 in the parent reduction.

namespace NextPrimeInterval
open OMA.S_oeis_a092950

/-- Bit i represents the odd number 2097153 + 2i.
For odd d the translation by (2097153+d)/2 aligns multiples of d.
Taking the translation modulo d avoids sieving a long unused prefix. -/
def offset (d : ℕ) := ((2097153+d)/2)%d

/-- One bit every d places, starting at zero. -/
def comb (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)

def marks (d : ℕ) : ℕ :=
  if 2 ≤ d ∧ d%2 = 1 ∧ (d ≤ 5 ∨ (d%2 ≠ 0 ∧ d%3 ≠ 0 ∧ d%5 ≠ 0))
  then comb d (1220000/d+2) >>> offset d else 0

def strikes : ℕ → ℕ
  | 0 => 0
  | d+1 => strikes d ||| marks (d+1)

def candidates := strikes 2130 ^^^ ((1 <<< 1220000)-1)

def covered : ℕ → ℕ
  | 0 => 0
  | k+1 => covered k ||| (candidates >>> (2*k*(k+1)))

def wanted : ℕ := (((1 <<< 1048576)-1) <<< 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem certificate : covered 293 &&& wanted = wanted := by
  decide +kernel

lemma comb_succ (d k : ℕ) (hd : 0 < d) :
    comb d (k+1) = 2^d * comb d k + 1 := by
  have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  unfold comb
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul, pow_succ]
  apply Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt h)
  rw [add_mul, one_mul, mul_assoc, Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one _ _)]
  have hh := Nat.mul_sub_left_distrib ((2:ℕ)^d) (((2:ℕ)^d)^k) 1
  rw [mul_one, Nat.mul_comm ((2:ℕ)^d) (((2:ℕ)^d)^k)] at hh
  have hle : (2:ℕ)^d ≤ (2^d)^k * 2^d :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma comb_spec (d k j : ℕ) (hd : 0 < d) :
    (comb d k).testBit j = true ↔ ∃ m, m < k ∧ j = d*m := by
  induction k generalizing j with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ d k hd, Nat.testBit_two_pow_mul_add _
      (one_lt_pow₀ (by decide : (1:ℕ) < 2) hd.ne')]
    split_ifs with h
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨0, Nat.succ_pos _, (Nat.mul_zero _).symm⟩
      · rintro ⟨m, _, rfl⟩
        by_cases hm : m = 0
        · simp [hm]
        exact False.elim (h.not_ge (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hm)))
    rw [ih]
    constructor
    · rintro ⟨m, hm, he⟩
      exact ⟨m+1, by omega, by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨m, hm, he⟩
      cases m with
      | zero => simp at he; omega
      | succ m =>
        rw [Nat.mul_succ] at he
        exact ⟨m, by omega, by omega⟩

lemma offset_dvd {d i : ℕ} (hd : Nat.Prime d) (hm : d ∣ 2097153 + 2*i) :
    d ∣ offset d + i := by
  have h2 : ¬ d ∣ 2 := by
    intro h
    have h' := Nat.le_of_dvd (by decide : 0 < 2) h
    have h'' := hd.two_le
    have he : d = 2 := by omega
    rw [he] at hm
    omega
  have ho : d%2 = 1 := hd.eq_two_or_odd.resolve_left (fun h => h2 (h ▸ dvd_refl _))
  let a := (2097153+d)/2
  have h : d ∣ 2*(a+i) := by
    rw [show 2*(a+i) = (2097153+2*i)+d by dsimp only [a]; omega]
    exact dvd_add hm (dvd_refl d)
  have hh : d ∣ a+i := (hd.dvd_mul.mp h).resolve_left h2
  have he : a+i - d*(a/d) = offset d + i := by
    have hmod : offset d + d*(a/d) = a := Nat.mod_add_div a d
    omega
  rw [← he]
  exact Nat.dvd_sub hh (dvd_mul_right d _)

lemma strike {d i : ℕ} (hi : i < 1220000) (hd : Nat.Prime d)
    (hm : d ∣ 2097153 + 2*i) (N : ℕ) (hn : d ≤ N) :
    (strikes N).testBit i = true := by
  have h2 := hd.two_le
  have hs : d ≤ 5 ∨ (d%2 ≠ 0 ∧ d%3 ≠ 0 ∧ d%5 ≠ 0) := by
    by_cases h5 : d ≤ 5
    · exact .inl h5
    have hh : ∀ i, 1 < i → i ≤ 5 → d%i ≠ 0 := by
      intro i hi hi' hf
      rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero hf) with h|h <;> omega
    exact .inr ⟨hh 2 (by decide) (by decide), hh 3 (by decide) (by decide),
      hh 5 (by decide) (by decide)⟩
  have ho : d%2 = 1 := by
    rcases hd.eq_two_or_odd with he|he
    · rw [he] at hm
      omega
    exact he
  have hbit : (marks d).testBit i = true := by
    rw [marks, if_pos (And.intro h2 (And.intro ho hs)), Nat.testBit_shiftRight, comb_spec _ _ _ hd.pos]
    obtain ⟨m,he⟩ := offset_dvd hd hm
    refine ⟨m, ?_, he⟩
    have hmod : offset d < d := Nat.mod_lt _ hd.pos
    have hlt := Nat.lt_mul_div_succ 1220000 hd.pos
    by_contra! h
    have hl := Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at hl hlt
    omega
  induction N with
  | zero => omega
  | succ N ih =>
    rw [strikes, Nat.testBit_or, Bool.or_eq_true]
    rcases hn.eq_or_lt with he|he
    · rw [he] at hbit
      exact .inr hbit
    exact .inl (ih (by omega))

lemma remove_strikes (v w i : ℕ) (hi : i < w)
    (h : (v ^^^ ((1 <<< w)-1)).testBit i = true) (hv : v.testBit i = true) :
    False := by
  rw [Nat.testBit_xor, hv, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi] at h
  contradiction

lemma prime_bit {i : ℕ} (hi : i < 1220000) (h : candidates.testBit i = true) :
    Nat.Prime (2097153 + 2*i) := by
  by_contra hp
  let d := (2097153 + 2*i).minFac
  have hd : Nat.Prime d := Nat.minFac_prime (by omega)
  have hsq : d^2 ≤ 2097153 + 2*i := Nat.minFac_sq_le_self (by omega) hp
  have hb : d ≤ 2130 := by
    by_contra! hc
    nlinarith
  have hit := strike hi hd (Nat.minFac_dvd _) 2130 hb
  exact remove_strikes _ _ _ hi h hit

lemma extract (k i : ℕ) (h : (covered k).testBit i = true) :
    ∃ t, t < k ∧ candidates.testBit (2*t*(t+1) + i) = true := by
  induction k with
  | zero => simp [covered] at h
  | succ k ih =>
    rw [covered, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h|h
    · obtain ⟨t,ht,he⟩ := ih h
      exact ⟨t,by omega,he⟩
    exact ⟨k,by omega,h⟩

lemma extract_mask (x w i : ℕ) (hc : x &&& w = w) (hw : w.testBit i = true) :
    x.testBit i = true := by
  have h : (x &&& w).testBit i = true := by rw [hc, hw]
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

lemma window (w i : ℕ) (hl : 0 < i) (hu : i ≤ w) :
    (((1 <<< w)-1 : ℕ) <<< 1).testBit i = true := by
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

lemma odd_index (n t : ℕ) : seqVal n (4*t+1) = 2*n+(2*t+1)^2 := by
  unfold seqVal
  dsimp only
  rw [if_neg (show (4*t+1)%2 ≠ 0 by omega), show (4*t+1)/2=2*t by omega]
  ring

/-- For the entire next dyadic interval, regardless of parity, one of the
first 293 odd square offsets succeeds. -/
theorem next_interval (n : ℕ) (hlo : 1048576 < n) (hhi : n ≤ 2097152) :
    ∃ t : ℕ, t ≤ 292 ∧ Nat.Prime (2*n+(2*t+1)^2) := by
  let i := n-1048576
  have hi : 0 < i := by dsimp only [i]; omega
  have hu : i ≤ 1048576 := by dsimp only [i]; omega
  have h := extract_mask _ _ i certificate (window _ _ hi hu)
  obtain ⟨t,ht,hp⟩ := extract _ _ h
  have hb : 2*t*(t+1)+i < 1220000 := by nlinarith only [ht, hu]
  have hh := prime_bit hb hp
  have hn : n = i + 1048576 := by dsimp only [i]; omega
  refine ⟨t,by omega,?_⟩
  rw [hn, show 2*(i+1048576)+(2*t+1)^2 = 2097153+2*(2*t*(t+1)+i) by ring]
  exact hh

end NextPrimeInterval

theorem OMA.solution : OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi _
  obtain ⟨t,ht,hp⟩ := NextPrimeInterval.next_interval n hlo (by omega)
  refine ⟨4*t+1, by omega, ?_⟩
  rw [NextPrimeInterval.odd_index]
  exact hp
