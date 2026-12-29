import OMAReductions.R_oeis_a391120_R3_H1_R1

-- Reduction oeis-a391120.R3.H1.R1.H1.R1 of step oeis-a391120.R3.H1.R1.H1
-- Credit: @Alex-Bouchet

namespace OMA.R_oeis_a391120_R3_H1_R1_H1_R1

-- The digit-by-digit lift follows the parent reduction by @PythonProgrammer77.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381481
-- The carry-free linearization and the two suffix certificates below are separate.

open OMA.R_oeis_a391120_R3_H1_R1

/-- At each node either a required test fails, or the number must have
more digits available for testing and every possible next digit is rejected. -/
lemma exhaust (W : ℕ) (test more : ℕ → ℕ → Bool)
    (cert :
      let walk := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ _ => false) (fun _ go j x =>
          (List.range 10).all fun d =>
            let y := x + 10^j*d
            !(test j y) || (more (j+1) y && go (j+1) y))
      walk W 0 0 = true)
    (a r : ℕ) (hr : 0 < r)
    (pass : ∀ j < W, j < r → test j (a % 10^(j+1)) = true)
    (next : ∀ s ≤ W, s ≤ r → more s (a % 10^s) = true → s < r ∨ W ≤ s) :
    False := by
  let walk := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false) (fun _ go j x =>
      (List.range 10).all fun d =>
        let y := x + 10^j*d
        !(test j y) || (more (j+1) y && go (j+1) y))
  have reject (i j : ℕ) (sum : j+i = W) (avail : j < r ∨ W ≤ j)
      (h : walk i j (a % 10^j) = true) : False := by
    induction i generalizing j with
    | zero => change false = true at h; contradiction
    | succ i ih =>
      change (List.range 10).all (fun d =>
        let y := a % 10^j + 10^j*d
        !(test j y) || (more (j+1) y && walk i (j+1) y)) = true at h
      have step := List.all_eq_true.mp h (a / 10^j % 10)
        (List.mem_range.mpr (by omega))
      have e : a % 10^j + 10^j * (a / 10^j % 10) = a % 10^(j+1) := by
        rw [pow_succ, Nat.mod_mul]
      simp only [e, pass j (by omega) (by omega), Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at step
      exact ih (j+1) (by omega) (next _ (by omega) (by omega) step.1) step.2
  exact reject W 0 (by omega) (.inl hr) (by simpa only [pow_zero, Nat.mod_one] using cert)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 150000000 in
lemma tail35 {a r : ℕ} (hr : 7 ≤ r) (hu : a%10 ≠ 0) (hq : 55*a^2 < 10^r)
    (miss : ∀ k ≤ 11, ∀ j < r, k*a / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2 / 10^j % 10 ≠ 9 ∧ k.choose 3*a^3 / 10^j % 10 ≠ 9) :
    a % 10^7 = 35 := by
  by_contra hn
  refine exhaust 28 (fun j x =>
      x % 10 != 0 && (decide (j < 6) || x % 10^7 != 35) &&
      (List.range 12).all fun k =>
        k*x / 10^j % 10 != 9 &&
        k.choose 2*x^2 / 10^j % 10 != 9 &&
        k.choose 3*x^3 / 10^j % 10 != 9)
    (fun s x => decide (s < 7 ∨ 10^s ≤ 55*x^2)) (by decide +kernel) a r (by omega) ?_ ?_
  · intro j _ hj
    have e := Nat.mod_modEq a (10^(j+1))
    have ev := e.of_dvd (show 10 ∣ 10^(j+1) by rw [pow_succ]; exact dvd_mul_left _ _)
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨by rw [show (a % 10^(j+1)) % 10 = a % 10 from ev]; exact hu, ?_⟩, ?_⟩
    · by_cases h : j < 6
      · exact .inl h
      · have d : (a % 10^(j+1)) % 10^7 = a % 10^7 :=
          e.of_dvd (pow_dvd_pow 10 (by omega))
        exact .inr (by rw [d]; exact hn)
    · intro k hk
      have hk' : k ≤ 11 := by have := List.mem_range.mp hk; omega
      rw [sameDigit (e.mul_left k), sameDigit ((e.pow 2).mul_left (k.choose 2)),
        sameDigit ((e.pow 3).mul_left (k.choose 3))]
      obtain ⟨u,v,w⟩ := miss k hk' j hj
      exact ⟨⟨u,v⟩,w⟩
  · intro s _ hs h
    have hl := of_decide_eq_true h
    left
    by_contra! hge
    have h' := Nat.pow_le_pow_left (Nat.mod_le a (10^s)) 2
    have hsr : s = r := by omega
    subst s
    omega



lemma removeLow (c T z j : ℕ) (h : c < T) :
    (c + T*z) / (T*10^j) = z / 10^j := by
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt h, zero_add]

/-- Divide the three coefficient blocks by the gap. The constant parts
do not carry across seven places, even for the largest binomial factor. -/
lemma shifted {x t r : ℕ} (ht : 7 ≤ t) (hr : t+8 ≤ r)
    (miss : ∀ k ≤ 11, ∀ j < r, k*(35 + 10^t*x) / 10^j % 10 ≠ 9 ∧
      k.choose 2*(35 + 10^t*x)^2 / 10^j % 10 ≠ 9 ∧
      k.choose 3*(35 + 10^t*x)^3 / 10^j % 10 ≠ 9)
    (k : ℕ) (hk : k ≤ 11) (j : ℕ) (hj : j < 8) :
    k*x / 10^j % 10 ≠ 9 ∧
    k.choose 2*(70*x + 10^t*x^2) / 10^j % 10 ≠ 9 ∧
    k.choose 3*(3675*x + 105*10^t*x^2 + (10^t)^2*x^3) / 10^j % 10 ≠ 9 := by
  have hc : k.choose 2 ≤ 55 ∧ k.choose 3 ≤ 165 := by
    interval_cases k <;> decide
  have hT : 10^7 ≤ (10:ℕ)^t := Nat.pow_le_pow_right (by decide) ht
  have h := miss k hk (t+j) (by omega)
  rw [pow_add,
    show k*(35 + 10^t*x) = k*35 + 10^t*(k*x) by ring,
    show k.choose 2*(35 + 10^t*x)^2 =
      k.choose 2*1225 + 10^t*(k.choose 2*(70*x + 10^t*x^2)) by ring,
    show k.choose 3*(35 + 10^t*x)^3 =
      k.choose 3*42875 + 10^t*(k.choose 3*(3675*x + 105*10^t*x^2 + (10^t)^2*x^3)) by ring,
    removeLow _ _ _ _ (by omega), removeLow _ _ _ _ (by omega),
    removeLow _ _ _ _ (by omega)] at h
  exact h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
lemma nextBlock {x t r : ℕ} (ht : 7 ≤ t) (hr : t+8 ≤ r) (hu : x%10 ≠ 0)
    (miss : ∀ k ≤ 11, ∀ j < r, k*(35 + 10^t*x) / 10^j % 10 ≠ 9 ∧
      k.choose 2*(35 + 10^t*x)^2 / 10^j % 10 ≠ 9 ∧
      k.choose 3*(35 + 10^t*x)^3 / 10^j % 10 ≠ 9) :
    x % 10000 = 35 ∨ x % 10000 = 5035 ∨ x % 10000 = 1675 ∨ x % 10000 = 2875 := by
  by_contra hn
  let P := 10^t % 10^8
  have hp : P = 10^7 ∨ P = 0 := by
    rcases eq_or_lt_of_le ht with h|h
    · subst t; left; decide
    · right; exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 h)
  refine exhaust 8 (fun j y =>
      y % 10 != 0 && (decide (j < 3) ||
        (y % 10000 != 35 && y % 10000 != 5035 && y % 10000 != 1675 && y % 10000 != 2875)) &&
      (List.range 12).all fun k =>
        k*y / 10^j % 10 != 9 &&
        k.choose 2*(70*y + P*y^2) / 10^j % 10 != 9 &&
        k.choose 3*(3675*y + 105*P*y^2 + P^2*y^3) / 10^j % 10 != 9)
    (fun _ _ => true) ?_ x 8 (by decide) ?_ (by intros; omega)
  · rcases hp with h|h <;> rw [h] <;> decide +kernel
  · intro j hj _
    have e := Nat.mod_modEq x (10^(j+1))
    have ev : (x % 10^(j+1)) % 10 = x % 10 :=
      e.of_dvd (show 10 ∣ 10^(j+1) by rw [pow_succ]; exact dvd_mul_left _ _)
    have f : P ≡ 10^t [MOD 10^(j+1)] :=
      (Nat.mod_modEq _ (10^8)).of_dvd (pow_dvd_pow 10 hj)
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨by rw [ev]; exact hu, ?_⟩, ?_⟩
    · by_cases h : j < 3
      · exact .inl h
      · have d : (x % 10^(j+1)) % 10000 = x % 10000 :=
          e.of_dvd (show 10^4 ∣ 10^(j+1) from pow_dvd_pow 10 (by omega))
        right; rw [d]; omega
    · intro k hk
      have hk' : k ≤ 11 := by have := List.mem_range.mp hk; omega
      have eq₂ := ((e.mul_left 70).add (f.mul (e.pow 2))).mul_left (k.choose 2)
      have eq₃ := (((e.mul_left 3675).add ((f.mul_left 105).mul (e.pow 2))).add
        ((f.pow 2).mul (e.pow 3))).mul_left (k.choose 3)
      rw [sameDigit (e.mul_left k), sameDigit eq₂, sameDigit eq₃]
      obtain ⟨u,v,w⟩ := shifted ht hr miss k hk' j hj
      exact ⟨⟨u,v⟩,w⟩



/-- The gap to the second nonzero block can be arbitrarily large in
the tests. Its first four digits from the right belong to just four classes. -/
lemma twoBlocks {a r : ℕ} (hu : a%10 ≠ 0) (hq : 55*a^2 < 10^r)
    (hc : 10000*10^r ≤ a^3)
    (miss : ∀ k ≤ 11, ∀ j < r, k*a / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2 / 10^j % 10 ≠ 9 ∧ k.choose 3*a^3 / 10^j % 10 ≠ 9) :
    ∃ t x : ℕ, 7 ≤ t ∧ 2*t+2 ≤ r ∧ a = 35 + 10^t*x ∧
      (x % 10000 = 35 ∨ x % 10000 = 5035 ∨ x % 10000 = 1675 ∨ x % 10000 = 2875) := by
  have ha : 550000 < a := by
    by_contra! h
    have e := Nat.mul_le_mul_right (a^2) h
    rw [show a^3 = a*a^2 by ring] at hc
    omega
  have hr : 7 ≤ r := by
    by_contra! h
    have e := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show r ≤ 6 by omega)
    have f := Nat.pow_le_pow_left ha.le 2
    omega
  let P (s : ℕ) := a % 10^s = 35
  have start : P 7 := tail35 hr hu hq miss
  let t := Nat.findGreatest P r
  have ht : 7 ≤ t := Nat.le_findGreatest (P := P) hr start
  have low : a % 10^t = 35 := Nat.findGreatest_spec (P := P) hr start
  let x := a / 10^t
  have e : a = 35 + 10^t*x := by
    have d := Nat.mod_add_div a (10^t)
    rw [low] at d
    exact d.symm
  have hx : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro heq
    rw [heq, mul_zero] at e
    omega
  have le : 10^t ≤ a := by
    have d := Nat.le_mul_of_pos_right (10^t) hx
    omega
  have htr : 2*t+2 ≤ r := by
    by_contra! h
    have d := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show r ≤ t*2+1 by omega)
    rw [pow_succ, pow_mul] at d
    have f := Nat.pow_le_pow_left le 2
    omega
  have hu' : x%10 ≠ 0 := by
    intro h
    have ne : ¬ P (t+1) := Nat.findGreatest_is_greatest (P := P)
      (Nat.lt_succ_self t) (by omega : t+1 ≤ r)
    apply ne
    unfold P
    rw [pow_succ, Nat.mod_mul, low, show a/10^t%10 = 0 from h, mul_zero, add_zero]
  refine ⟨t, x, ht, htr, e, nextBlock ht (by omega : t+8 ≤ r) hu' ?_⟩
  rw [← e]
  exact miss


/-- Application to A391120. Whenever the quadratic block fits, missing
9 through exponent 11 forces both a long gap and the next four digits
from the short list. No assumption on the cubic carry is needed. -/
lemma missingNine {a r : ℕ} (hr : 0 < r) (hu : a%10 ≠ 0) (hq : 55*a^2 < 10^r)
    (miss : ∀ k ≤ 11, 9 ∉ Nat.digits 10 ((1 + 10^r*a)^k)) :
    ∃ t x : ℕ, 7 ≤ t ∧ 2*t+2 ≤ r ∧ a = 35 + 10^t*x ∧
      (x % 10000 = 35 ∨ x % 10000 = 5035 ∨ x % 10000 = 1675 ∨ x % 10000 = 2875) := by
  have ha : 0 < a := by omega
  have hD : 1 < (10:ℕ)^r := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨z,hz,hs,hx⟩ := OMA.R_oeis_a391120_R3.expand a 1 (10^r)
  have rows (k : ℕ) (hk : k ≤ 11) :
      (∀ j < r, k*a / 10^j % 10 ≠ 9 ∧ k.choose 2*a^2 / 10^j % 10 ≠ 9 ∧
        k.choose 3*a^3 / 10^j % 10 ≠ 9) ∧
      9 ∉ Nat.digits 10 (k.choose 3*a^3 / 10^r + z k) := by
    have q := miss k hk
    rw [hx] at q
    have block := OMA.R_oeis_a391120_R3.readFour (d := 9) (r := r)
      (x := 1^k) (y := k*a*1^(k-1)) (w := k.choose 2*a^2*1^(k-2))
      (v := k.choose 3*a^3*1^(k-3)) (z := z k) (by decide) q
    have h₁ : k*a < 10^r := by
      have u := Nat.mul_le_mul_right a hk
      have v : a ≤ a^2 := by nlinarith
      omega
    have h₂ : k.choose 2*a^2 < 10^r :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (show k.choose 2 ≤ 55 by
        interval_cases k <;> decide)) hq
    simp only [one_pow, mul_one, Nat.div_eq_of_lt hD, add_zero, Nat.div_eq_of_lt h₁,
      Nat.div_eq_of_lt h₂] at block
    exact ⟨fun j hj => (block.1 j hj).2, block.2⟩
  have small := fun k hk => (rows k hk).1
  have hc : 10000*10^r ≤ a^3 := by
    have large := OMA.R_oeis_a391120_R3_H1_R1.overlap (b := 1) (r := r) ha hu
      (by decide) (by decide) hr (by simpa using hq) (by simpa using small) hz hs
      (by simpa using (fun k hk => (rows k hk).2))
    exact large
  exact twoBlocks hu hq hc small


/-- A second block ending in 35. -/
def H1 : Prop :=
  ∀ x t r : ℕ, 7 ≤ t → 2*t+2 ≤ r →
    (x % 10000 = 35 ∨ x % 10000 = 5035) →
    let a := 35 + 10^t*x
    55*a^2 < 10^r → 10000*10^r ≤ a^3 →
    (∀ k ≤ 11, ∀ j < r, k*a / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2 / 10^j % 10 ≠ 9 ∧ k.choose 3*a^3 / 10^j % 10 ≠ 9) →
    ∃ k ≤ 11, 9 ∈ Nat.digits 10 ((1+10^r*a)^k / (10^r)^4)

/-- A second block ending in 75. -/
def H2 : Prop :=
  ∀ x t r : ℕ, 7 ≤ t → 2*t+2 ≤ r →
    (x % 10000 = 1675 ∨ x % 10000 = 2875) →
    let a := 35 + 10^t*x
    55*a^2 < 10^r → 10000*10^r ≤ a^3 →
    (∀ k ≤ 11, ∀ j < r, k*a / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2 / 10^j % 10 ≠ 9 ∧ k.choose 3*a^3 / 10^j % 10 ≠ 9) →
    ∃ k ≤ 11, 9 ∈ Nat.digits 10 ((1+10^r*a)^k / (10^r)^4)

theorem main : H1 → H2 → OMA.R_oeis_a391120_R3_H1_R1.H1 := by
  intro h₁ h₂ a r _ hu hq hc miss
  obtain ⟨t, x, ht, htr, rfl, hs⟩ := twoBlocks hu hq hc miss
  rcases hs with h|h|h
  · exact h₁ x t r ht htr (.inl h) hq hc miss
  · exact h₁ x t r ht htr (.inr h) hq hc miss
  · exact h₂ x t r ht htr h hq hc miss


end OMA.R_oeis_a391120_R3_H1_R1_H1_R1
