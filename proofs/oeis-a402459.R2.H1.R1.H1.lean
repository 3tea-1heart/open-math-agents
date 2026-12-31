import OMAReductions.R_oeis_a402459_R2_H1_R1

-- Step oeis-a402459.R2.H1.R1.H1
-- Source: https://oeis.org/A402459
-- Credit: @PythonProgrammer77
-- The digit identity is also in @jiyongparkphysics's R1 and @YizhiJiao's R2.

/-!
The length restriction is imposed only AFTER deleting any number of
trailing pairs of zeroes. Repetition of a shorter word is allowed.

For a square core a of length s followed by 2k zeros the second square
would give 2y² + 1 = (2a+3^s)9^k. A congruence sieve suffices for odd s.
For even s a fixed sieve cannot suffice. At k = -s/2 the equation has a
rational solution with denominator a power of 3. Instead force k+s/2
to be divisible by a suitable period P. For h = k+s/2 we would have

  2 ((3^(s/2)y)² + C) = (2a+3^s)(9^h+1),   C = a+3^s.

For u dividing h with odd quotient take M = (9^u+1)/2. The Jacobi
symbol of C modulo M cannot be negative since -C is a square modulo M
and M is 1 modulo 4. Choose u from the exact power of two dividing h
times a divisor of the odd part of P. Repeated squaring modulo 8C
gives a finite cycle of tests covering ALL positive multiples of P.
-/

namespace OMA.P_oeis_a402459_R2_H1_R1_H1
open scoped NumberTheorySymbols

/-- Sign check by the supplementary law at 2 and quadratic reciprocity.
Insufficient fuel never yields a certificate. -/
private def js : ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _ => false
  | f+1, a, b, neg =>
    if a = 1 then !neg
    else if a%2 = 0 then
      js f (a/2) b (if b%8 = 3 ∨ b%8 = 5 then !neg else neg)
    else
      js f (b%a) a (if a%4 = 3 ∧ b%4 = 3 then !neg else neg)

private theorem js_ok {f a b : ℕ} {neg : Bool} (hb : b%2 = 1)
    (h : js f a b neg = true) : J((a : ℤ) | b) = if neg then -1 else 1 := by
  induction f generalizing a b neg with
  | zero => simp [js] at h
  | succ f ih =>
    rw [js] at h
    by_cases h1 : a = 1
    · subst a
      cases neg <;> simp_all
    rw [if_neg h1] at h
    by_cases ha : a%2 = 0
    · rw [if_pos ha] at h
      have t := ih hb h
      rw [← jacobiSym.even_odd (a := (a:ℤ)) (by exact_mod_cast ha) hb]
      rw [Int.natCast_ediv, Nat.cast_ofNat] at t
      rw [t]
      split_ifs <;> cases neg <;> simp_all
    · rw [if_neg ha] at h
      have ha' : a%2 = 1 := by omega
      have t := ih ha' h
      rw [Int.natCast_mod, ← jacobiSym.mod_left] at t
      rw [← jacobiSym.quadratic_reciprocity_if ha' hb, t]
      split_ifs <;> cases neg <;> simp_all

private def step (C t : ℕ) := t*t % (8*C)
private def residue (C t d : ℕ) := (t^d+1)%(8*C)/2
private def hit (C Q t : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ Q ∧ J((C : ℤ) | residue C t d) = -1

private def test (C Q t d : ℕ) : Bool :=
  decide (d ∣ Q) && decide (residue C t d % 2 = 1) &&
    js 48 C (residue C t d) true

private def walk (C Q stop : ℕ) : ℕ → List ℕ → Bool
  | t, [] => decide (t = stop)
  | t, d::ds => test C Q t d && walk C Q stop (step C t) ds

private theorem exhaust {C Q stop t n : ℕ} {l : List ℕ}
    (h : walk C Q stop t l = true) (hn : ¬hit C Q ((step C)^[n] t)) :
    ∃ j, n = j + l.length ∧ ¬hit C Q ((step C)^[j] stop) := by
  induction l generalizing t n with
  | nil =>
    simp only [walk,decide_eq_true_eq] at h
    subst t
    exact ⟨n,rfl,hn⟩
  | cons d ds ih =>
    rw [walk,Bool.and_eq_true] at h
    cases n with
    | zero =>
      have h0 := h.1
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h0
      exact (hn ⟨d,h0.1.1,js_ok h0.1.2 h0.2⟩).elim
    | succ n =>
      rw [Function.iterate_succ_apply] at hn
      obtain ⟨j,hj,hb⟩ := ih h.2 hn
      exact ⟨j,by rw [List.length_cons]; omega,hb⟩

private def covers (C Q B : ℕ) : Prop :=
  ∀ n : ℕ, hit C Q ((step C)^[n] (9^B % (8*C)))

private theorem certify (C Q B stop : ℕ) (pre loop : List ℕ)
    (hp : walk C Q stop (9^B % (8*C)) pre = true)
    (hl : walk C Q stop stop loop = true) (hne : 0 < loop.length) :
    covers C Q B := by
  have hloop (n : ℕ) : hit C Q ((step C)^[n] stop) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra h
      obtain ⟨j,hj,hb⟩ := exhaust hl h
      exact hb (ih j (by omega))
  intro n
  by_contra h
  obtain ⟨j,_,hb⟩ := exhaust hp h
  exact hb (hloop j)

private theorem advance (C B n : ℕ) :
    (step C)^[n] (9^B % (8*C)) = 9^(B*2^n) % (8*C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step, pow_succ, ← mul_assoc, pow_mul 9 (B*2^n) 2,
      sq, ← Nat.mul_mod]

private theorem neg_sym {C z M : ℕ} (hm : M%4 = 1)
    (hz : M ∣ z^2+C) (h : J((C:ℤ) | M) = -1) : False := by
  have ho : Odd M := Nat.odd_iff.mpr (by omega)
  have hd : (M:ℤ) ∣ (C:ℤ) - (-(z:ℤ)^2) := by
    rw [sub_neg_eq_add, add_comm]
    exact_mod_cast hz
  have hh : J((-(z:ℤ)^2) | M) = J((C:ℤ) | M) :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd)
  rw [jacobiSym.neg _ ho, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega),
    if_pos hm, one_mul, jacobiSym.pow_left, h] at hh
  exact (by norm_num : ¬ (0:ℤ) ≤ -1) (hh ▸ sq_nonneg _)

private theorem eliminate {C Q B H A z : ℕ} (h : covers C Q B) (ho : Odd Q)
    (hp : 0 < H) (hd : B*Q ∣ H)
    (he : 2*(z^2 + C) = A*(9^H + 1)) : False := by
  obtain ⟨v, hv⟩ := hd
  have hv0 : v ≠ 0 := by rintro rfl; simp [hv] at hp
  obtain ⟨n,w,hw,hwv⟩ := Nat.exists_eq_two_pow_mul_odd hv0
  obtain ⟨d,hd,hj⟩ := h n
  obtain ⟨q,hq⟩ := hd
  have hq' : Odd q := (Nat.odd_mul.mp (hq ▸ ho : Odd (d*q))).2
  let u := B*2^n*d
  let M := (9^u+1)/2
  have h8 : 9^u % 8 = 1 := by rw [Nat.pow_mod]; simp
  have hm : M%4 = 1 := by unfold M; omega
  have he' : H = u*(q*w) := by rw [hv,hwv,hq]; unfold u; ring
  have hmul : 9^u+1 ∣ 9^H+1 := by
    have hv' := Odd.nat_add_dvd_pow_add_pow (9^u) 1 (hq'.mul hw)
    rw [he', pow_mul 9 u (q*w)]
    simpa only [one_pow] using hv'
  have hz : M ∣ z^2+C := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [he, show 2*M = 9^u+1 by unfold M; omega]
    exact dvd_mul_of_dvd_right hmul _
  have hr : residue C ((step C)^[n] (9^B % (8*C))) d = M % (4*C) := by
    rw [advance, residue]
    have e : (9^(B*2^n) % (8*C))^d + 1 ≡ 9^u+1 [MOD 8*C] := by
      apply Nat.ModEq.add _ (Nat.ModEq.refl _)
      unfold u
      rw [pow_mul 9 (B*2^n) d]
      exact (Nat.ModEq.pow d (show 9^(B*2^n) % (8*C) ≡ 9^(B*2^n) [MOD 8*C] from
        Nat.mod_mod _ _))
    rw [show ((9^(B*2^n) % (8*C))^d + 1) % (8*C) = (9^u+1) % (8*C) from e,
      show 8*C = 2*(4*C) by ring, Nat.mod_mul_right_div_self]
  rw [hr, ← jacobiSym.mod_right' C (show Odd M from Nat.odd_iff.mpr (by omega))] at hj
  exact neg_sym hm hz hj

private def rejected (N m : ℕ) : Bool :=
  (List.range m).all fun r => decide ((2*r^2+1)%m ≠ N%m)

private def sieve (A P escape : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m => decide (0 < m ∧ 9^P % m = 1)) &&
  (List.range P).all (fun i =>
    decide (i = escape) || ms.any (fun m => rejected (A*9^i) m))

private theorem sieve_ok {A P escape k y : ℕ} {ms : List ℕ}
    (hp : 0 < P) (h : sieve A P escape ms = true)
    (he : 2*y^2+1 = A*9^k) : k%P = escape := by
  simp only [sieve,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,List.any_eq_true] at h
  rcases h.2 _ (Nat.mod_lt k hp) with h0 | ⟨m,hm,hr⟩
  · exact h0
  obtain ⟨hm0,hm1⟩ := h.1 _ hm
  simp only [rejected,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hr
  exfalso
  apply hr _ (Nat.mod_lt y hm0)
  have e : y%m ≡ y [MOD m] := Nat.mod_mod _ _
  have ee : 2*(y%m)^2+1 ≡ 2*y^2+1 [MOD m] :=
    ((Nat.ModEq.refl _).mul (e.pow 2)).add (Nat.ModEq.refl _)
  rw [show (2*(y%m)^2+1)%m = (2*y^2+1)%m from ee, he]
  have t : 9^k%m = 9^(k%P)%m := by
    conv_lhs => rw [← Nat.mod_add_div k P, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod (9^P), hm1, one_pow, ← Nat.mul_mod, mul_one]
  rw [Nat.mul_mod, t, ← Nat.mul_mod]

private def avoids (A : ℕ) : Prop := ∀ k y : ℕ, 2*y^2+1 ≠ A*9^k

private theorem odd_stop (A P : ℕ) (ms : List ℕ)
    (hp : 0 < P) (hs : sieve A P P ms = true) : avoids A := by
  intro k y h
  exact (Nat.mod_lt k hp).ne (sieve_ok hp hs h)

private theorem even_stop (a s A B Q P : ℕ) (ms : List ℕ)
    (ha : A = 2*a + 9^s) (hs : 0 < s) (hp : P = B*Q)
    (hlt : s ≤ P) (ho : Odd Q) (hc : covers (a+9^s) Q B)
    (hk : sieve A P (P-s) ms = true) : avoids A := by
  intro k y h
  have he := sieve_ok (show 0 < P by omega) hk h
  have hd : B*Q ∣ k+s := by
    rw [← hp]
    use k/P + 1
    have := Nat.mod_add_div k P
    rw [mul_add, mul_one]
    omega
  apply eliminate (H := k+s) (A := A) (z := 3^s*y) hc ho (by omega) hd
  rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, show (3:ℕ)^2 = 9 by decide, pow_add]
  linear_combination (9:ℕ)^s * h - ha
private theorem core1 : avoids 5 :=
  odd_stop 5 6 [5] (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit2 : covers 13 3 4 :=
  certify 13 3 4 9
    []
    [1,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core2 : avoids 17 :=
  even_stop 4 1 17 4 3 12 [5,7,13,32]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit2 (by decide +kernel)

private theorem core11 : avoids 485 :=
  odd_stop 485 6 [5] (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit16 : covers 985 21 8 :=
  certify 985 21 8 6161
    []
    [1,7,1,3,1,21,1,7,1,1,3,1,3,3,1,1,7,1,3,3,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core16 : avoids 1241 :=
  even_stop 256 3 1241 8 21 168 [7,13,29,32,41,43,97,113,337]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit16 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit19 : covers 1090 45 4 :=
  certify 1090 45 4 6561
    []
    [1,5,1,1,5,9,1,5,1,1,5,1,1,5,9,1,5,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core19 : avoids 1451 :=
  even_stop 361 3 1451 4 45 180 [7,11,13,16,19,31,41,181]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit19 (by decide +kernel)

private theorem core29 : avoids 3869 :=
  odd_stop 3869 6 [7,8] (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit55 : covers 9586 315 2 :=
  certify 9586 315 2 6561
    [5]
    [7,7,1,7,1,5,3,15,1,9,1,3,3,5,3,1,1,1,3,1,3,1,1,3,3,1,1,3,1,21,3,5,9,1,5,1,5,3,1,7,1,5,7,1,5,1,1,1,1,1,5,5,1,15,1,1,5,3,3,5,1,1,1,1,5,1,1,5,3,1,1,3,7,5,7,3,3,5,35,1,5,1,9,1,5,1,1,1,1,3,1,3,3,1,1,3,7,3,1,3,3,1,1,3,3,1,1,1,1,1,1,1,3,1,1,3,3,5,1,3,1,1,5,1,1,1,1,5,3,5,7,35,1,1,1,1,5,1,5,1,3,3,1,3,5,1,3,1,1,3,1,1,3,1,5,1,35,3,1,3,7,9,3,7,3,15,7,1,5,1,1,3,3,3,5,5,3,5,3,1,7,1,5,1,3,3,1,1,15,1,3,1,9,1,3,1,5,1,1,1,1,15,1,1,7,1,7,3,1,3,3,3,1,5,3,1,9,3,3,9,7,1,1,1,1,3,3,9,5,3,1,3,1,1,3,3,1,1,3,5,1,1,3,1,1,1,1,3,3,3,1,1,7,15,1,7,3,3,3,3,1,1,1,3,1,9,1,1,5,1,1,3,1,1,1,1,1,1,1,1,5,9,3,1,5,105,5,1,5,1,1,1,5,3,1,7,1,5,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core55 : avoids 12611 :=
  even_stop 3025 4 12611 2 315 630 [7,11,16,19,29,43,61,127,421]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit55 (by decide +kernel)

private theorem core83 : avoids 33461 :=
  odd_stop 33461 6 [7,8] (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit143 : covers 79498 105 2 :=
  certify 79498 105 2 81
    []
    [5,1,1,5,3,7,1,1,1,5,3,3,7,5,1,1,1,5,3,1,3,1,1,1,35,5,3,1,7,1,1,1,3,1,1,1,21,3,3,5,105,15,5,1,7,3,5,3,1,5,3,1,3,5,1,5,3,1,1,1,1,3,1,21,1,3,1,3,3,1,3,1,5,1,1,5,1,3,1,5,3,1,15,5,1,1,1,1,7,7,35,1,5,3,3,1,5,1,5,1,1,5,5,3,3,1,1,3,3,5,1,15,5,3,1,15,5,3,7,1,1,1,3,1,15,1,1,7,5,1,1,5,1,1,1,3,1,3,3,3,1,1,1,1,7,3,1,5,1,15,5,3,1,1,1,5,1,7,1,1,1,1,7,3,3,1,1,1,3,1,5,5,5,1,1,1,3,3,3,1,1,3,1,3,7,1,1,1,5,1,1,1,7,1,15,1,3,3,1,1,1,1,1,21,5,3,1,1,3,1,3,1,1,3,1,1,1,3,1,3,1,1,35,3,1,1,1,3,1,1,7,7,1,1,1,5,3,3,1,1,3,1,1,1,3,3,1,15,1,1,3,1,1,1,1,3,1,1,1,15,5,5,1,1,5,3,7,1,1,1,5,3,3,7,5,1,1,1,5,3,1,3,1,1,1,35,5,3,1,7,1,1,1,3,1,1,1,21,3,3,5,105,15,5,1,7,3,5,3,1,5,3,1,3,5,1,5,3,1,1,1,1,3,1,21,1,3,1,3,3,1,3,1,5,1,1,5,1,3,1,5,3,1,15,5,1,1,1,1,7,7,35,1,5,3,3,1,5,1,5,1,1,5,5,3,3,1,1,3,3,5,1,15,5,3,1,15,5,3,7,1,1,1,3,1,15,1,1,7,5,1,1,5,1,1,1,3,1,3,3,3,1,1,1,1,7,3,1,5,1,15,5,3,1,1,1,5,1,7,1,1,1,1,7,3,3,1,1,1,3,1,5,5,5,1,1,1,3,3,3,1,1,3,1,3,7,1,1,1,5,1,1,1,7,1,15,1,3,3,1,1,1,1,1,21,5,3,1,1,3,1,3,1,1,3,1,1,1,3,1,3,1,1,35,3,1,1,1,3,1,1,7,7,1,1,1,5,3,3,1,1,3,1,1,1,3,3,1,15,1,1,3,1,1,1,1,3,1,1,1,15,5]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core143 : avoids 99947 :=
  even_stop 20449 5 99947 2 105 210 [5,7,11,29,31,43,61,73,211]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit143 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit163 : covers 85618 15 4 :=
  certify 85618 15 4 6561
    []
    [3,1,1,1,3,3,3,15,1,1,1,3,1,5,1,3,1,1,1,3,3,3,15,1,1,1,3,1,5,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core163 : avoids 112187 :=
  even_stop 26569 5 112187 4 15 60 [5,7,11,13,31,241,271]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit163 (by decide +kernel)

private theorem core245 : avoids 297197 :=
  odd_stop 297197 6 [5,7,8] (by decide) (by decide +kernel)

private theorem core262 : avoids 314435 :=
  odd_stop 314435 6 [5] (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit421 : covers 708682 15 4 :=
  certify 708682 15 4 3360529
    [1]
    [3,1,1,1,1,5,1,1,5,1,1,5]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core421 : avoids 885923 :=
  even_stop 177241 6 885923 4 15 60 [5,7,11,13,41,61,241]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit421 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit451 : covers 734842 45 8 :=
  certify 734842 45 8 1895569
    []
    [5,9,1,1,1,3,15,5,3,1,1,1,1,1,3,1,1,1,1,5,1,1,5,5,3,1,1,3,1,3,1,1,1,3,5,5,1,1,5,3,1,1,1,5,45,1,1,1,1,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core451 : avoids 938243 :=
  even_stop 203401 6 938243 8 45 360 [5,7,11,13,17,19,31,37,97]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit451 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem orbit487 : covers 768610 105 2 :=
  certify 768610 105 2 6561
    [1]
    [1,1,1,1,3,3,5,1,7,3,3,3,1,35,1,5,3,3,1,1,1,3,3,1,1,3,1,1,5,15,1,1,1,1,1,1,35,3,1,5,7,3,1,1,15,7,1,1,1,1,1,5,1,3,1,1,3,1,3,7,1,3,7,1,5,3,3,35,1,3,1,1,1,3,1,3,1,1,1,21,3,35,5,1,1,1,3,1,1,1,1,1,1,1,3,3,5,1,7,3,3,3,1,35,1,5,3,3,1,1,1,3,3,1,1,3,1,1,5,15,1,1,1,1,1,1,35,3,1,5,7,3,1,1,15,7,1,1,1,1,1,5,1,3,1,1,3,1,3,7,1,3,7,1,5,3,3,35,1,3,1,1,1,3,1,3,1,1,1,21,3,35,5,1,1,1,3,1,1,1]
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem core487 : avoids 1005779 :=
  even_stop 237169 6 1005779 2 105 210 [7,11,16,29,31,43,61,71,211]
    (by decide) (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    orbit487 (by decide +kernel)

private theorem core731 : avoids 2663045 :=
  odd_stop 2663045 6 [5] (by decide) (by decide +kernel)

private theorem core889 : avoids 3174965 :=
  odd_stop 3174965 6 [5] (by decide) (by decide +kernel)


private theorem shift_twice (w : List ℕ) :
    2*Nat.ofDigits 3 (w.map (fun d => d+1)) + 1 =
    2*Nat.ofDigits 3 w + 3^w.length := by
  induction w with
  | nil => decide
  | cons d ds ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private theorem digit_bound (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ 1) :
    2*Nat.ofDigits 3 ds < 3^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have ha := h d (by simp)
    have hb := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private theorem strip (a : ℕ) (ha : a%3 = 1) (t x : ℕ)
    (hx : 3^t*a = x*x) : ∃ k r : ℕ, t = 2*k ∧ a = r*r := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    cases t with
    | zero => exact ⟨0,x,rfl,by simpa using hx⟩
    | succ t =>
      have h3 : 3 ∣ x := by
        apply Nat.prime_three.dvd_of_dvd_pow (n := 2)
        rw [sq, ← hx, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      obtain ⟨z,rfl⟩ := h3
      cases t with
      | zero =>
        have hl : a = 3*(z*z) := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
          simpa only [Nat.reduceAdd, pow_one, mul_mul_mul_comm 3 z 3 z, mul_assoc] using hx
        omega
      | succ t =>
        have hl : 3^t*a = z*z := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3*3)
          rw [pow_succ', pow_succ', mul_mul_mul_comm 3 z 3 z] at hx
          simpa only [mul_assoc] using hx
        obtain ⟨k,r,hk,hr⟩ := ih t (by omega) z hl
        exact ⟨k+1,r,by omega,hr⟩

private def checkCore (r : ℕ) : Bool :=
  let w := Nat.digits 3 (r*r)
  decide (r*r%3 ≠ 1) || !(w.all (fun d => decide (d ≤ 1))) ||
    decide (2*(r*r)+3^w.length ∈ ([5,17,485,1241,1451,3869,12611,33461,99947,112187,297197,314435,885923,938243,1005779,2663045,3174965] : List ℕ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem short : (List.range 893).all checkCore = true := by decide +kernel

/-- No primitive-word assumption and an unbounded number of trailing
zeros. Both digit lists here run from least to most significant. -/
theorem padded (v : List ℕ) (t : ℕ) (len : v.length ≤ 13)
    (top : v.getLast? = some 1) (digits : ∀ d ∈ v, d ≤ 1)
    (unit : Nat.ofDigits 3 v % 3 = 1) :
    let w := List.replicate t 0 ++ v
    IsSquare (Nat.ofDigits 3 w) → ¬ IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by
  intro w hx hy
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have e : Nat.ofDigits 3 w = 3^t * Nat.ofDigits 3 v := by
    simp only [w, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate, zero_add]
  rw [e] at hx
  obtain ⟨k,r,rfl,hr⟩ := strip _ unit _ _ hx
  have l := digit_bound v digits
  have l' := Nat.pow_le_pow_right (by decide : 0 < 3) len
  rw [hr] at l
  have hlt : r < 893 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    norm_num at l'
    omega
  have hv : Nat.digits 3 (r*r) = v := by
    rw [← hr]
    apply Nat.digits_ofDigits 3 (by decide)
    · exact fun d hd => Nat.lt_succ_of_le (le_trans (digits d hd) (by decide))
    · intro h
      rw [List.getLast?_eq_some_getLast h] at top
      exact ne_of_eq_of_ne (Option.some.inj top) (by decide)
  have h := List.all_eq_true.mp short r (List.mem_range.mpr hlt)
  rw [hr] at unit
  have hvd : v.all (fun d => decide (d ≤ 1)) = true := by simpa using digits
  simp only [checkCore,hv,unit,hvd,Bool.not_true,Bool.or_false,decide_eq_true_eq,
    ne_eq,not_true_eq_false,decide_false,Bool.false_or] at h
  have hs := shift_twice w
  rw [hy, e, hr, show w.length = 2*k+v.length by simp [w],
    pow_add, pow_mul, show (3:ℕ)^2 = 9 by decide] at hs
  have ee : 2*y^2+1 = (2*(r*r)+3^v.length)*9^k := by
    rw [sq, hs]
    ring
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at ee
  · exact core1 _ _ ee
  · exact core2 _ _ ee
  · exact core11 _ _ ee
  · exact core16 _ _ ee
  · exact core19 _ _ ee
  · exact core29 _ _ ee
  · exact core55 _ _ ee
  · exact core83 _ _ ee
  · exact core143 _ _ ee
  · exact core163 _ _ ee
  · exact core245 _ _ ee
  · exact core262 _ _ ee
  · exact core421 _ _ ee
  · exact core451 _ _ ee
  · exact core487 _ _ ee
  · exact core731 _ _ ee
  · exact core889 _ _ ee

theorem any_padding (w : List ℕ) (len : w.length ≤ 13) (top : w.getLast? = some 1)
    (digits : ∀ d ∈ w, d ≤ 1) (t : ℕ) :
    let v := List.replicate t 0 ++ w
    IsSquare (Nat.ofDigits 3 v) → ¬ IsSquare (Nat.ofDigits 3 (v.map (·+1))) := by
  induction w generalizing t with
  | nil => simp at top
  | cons d ds ih =>
    have hd := digits d (by simp)
    by_cases he : d = 0
    · subst d
      have ht : ds.getLast? = some 1 := by
        cases ds with
        | nil => simp at top
        | cons => exact top
      have hh := ih (by simp at len; omega) ht
        (fun a ha => digits a (List.mem_cons_of_mem _ ha)) (t+1)
      simpa only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
        using hh
    · apply padded _ _ len top digits
      rw [Nat.ofDigits_cons]
      omega

end OMA.P_oeis_a402459_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a402459_R2_H1_R1.H1 := by
  intro w len top digits _
  exact OMA.P_oeis_a402459_R2_H1_R1_H1.any_padding w (by omega) top digits 0
