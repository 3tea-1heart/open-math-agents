import OMAReductions.R_oeis_a369615_R1

-- Credit: @kumagi
/-!
Adjacent divisibility tests for the plus branch of https://oeis.org/A369615.

The prime-power issue was isolated by @theopavlove in the desk notes
and in https://github.com/lefttosolve2/open-math-agents/pull/290008.
We settle it here independently of primality of the smaller neighbour.
The two tests use Proth's criterion and quadratic reciprocity. In each
case the same base works at both exponents.
-/

namespace OMA.R_oeis_a369615_R1_H2_R2
open Finset

private lemma exclude_square (a q : ℕ) (ha : 5 ≤ a)
    (eq : q^2 = 3*2^a+1) : False := by
  obtain ⟨r,rfl⟩ : Odd q := by
    have e : Odd (q^2) := by
      rw [eq]
      exact (Even.mul_left (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)) 3).add_one
    exact e.of_dvd_nat (dvd_pow_self q (by decide))
  let d := 2^(a-2)
  have hd : 8 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a-2 by omega)
  rw [show 2^a = d*4 by
    change 2^a = 2^(a-2) * 2^2
    rw [← pow_add, Nat.sub_add_cancel (by omega)]] at eq
  have prod : r*(r+1) = 3*d := by nlinarith
  have hp : d ∣ r*(r+1) := by rw [prod]; exact dvd_mul_left _ _
  have bound : d ≤ r+1 := by
    rcases Nat.even_or_odd r with he|ho
    · have dv := ((Nat.coprime_two_left.mpr he.add_one).pow_left (a-2)).dvd_of_dvd_mul_right hp
      have hr : 0 < r := by nlinarith
      exact (Nat.le_of_dvd hr dv).trans (Nat.le_succ _)
    · exact Nat.le_of_dvd (by omega)
        (((Nat.coprime_two_left.mpr ho).pow_left (a-2)).dvd_of_dvd_mul_left hp)
  nlinarith

/-- No assumption on the other member of the pair is needed. -/
lemma collapse (a : ℕ) (ha : 5 ≤ a) (h : IsPrimePow (3*2^a+1)) :
    (3*2^a+1).Prime := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp h
  have oddp : Odd p := by
    have e : Odd (p^k) := by
      rw [eq]
      exact (Even.mul_left (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)) 3).add_one
    exact e.of_dvd_nat (dvd_pow_self p hk.ne')
  rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ok
  · exact (exclude_square a (p^r) ha (by rw [sq, ← pow_add, eq])).elim
  by_cases one : k = 1
  · rwa [← eq, one, pow_one]
  let s := ∑ i ∈ range k, p^i
  have parity (n : ℕ) : (∑ i ∈ range n, p^i) % 2 = n % 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (oddp.pow : Odd (p^n))]
      omega
  have os : Odd s := Nat.odd_iff.mpr ((parity k).trans (Nat.odd_iff.mp ok))
  have low := hp.two_le
  have d : s ∣ 3*2^a := by
    have e := geom_sum_mul_add (p-1) k
    rw [Nat.sub_add_cancel (by omega), eq] at e
    exact ⟨p-1,(Nat.add_right_cancel e).symm⟩
  have small := Nat.le_of_dvd (by decide : 0 < 3)
    (((Nat.coprime_two_right.mpr os).pow_right a).dvd_of_dvd_mul_right d)
  have lower : (∑ i ∈ range 2, p^i) ≤ s := sum_le_sum_of_subset (range_mono (by omega))
  simp [sum_range_succ] at lower
  have := Nat.odd_iff.mp oddp
  omega

/-- Proth's sufficient test, specialized to multiplier 3. A prime
divisor must support the full power of two as a multiplicative order. -/
lemma certificate (n b : ℕ) (hn : 2 ≤ n)
    (hit : 3*2^(n+1)+1 ∣ b^(3*2^n)+1) : (3*2^(n+1)+1).Prime := by
  let N := 3*2^(n+1)+1
  let p := N.minFac
  have big : 8 ≤ 2^(n+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n+1 by omega)
  have hp : p.Prime := Nat.minFac_prime (by unfold N; omega)
  have dp : p ∣ N := Nat.minFac_dvd _
  have op : Odd p := Odd.of_dvd_nat
    ((Even.mul_left (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)) 3).add_one :
      Odd (3*2^(n+1)+1)) dp
  have gt : 2 < p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨gt⟩
  let x : ZMod p := (b : ZMod p)^3
  have minus : x^(2^n) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr (dp.trans hit)
    push_cast at z
    rw [pow_mul] at z
    exact eq_neg_of_add_eq_zero_left z
  have ord : orderOf x = 2^(n+1) := by
    apply orderOf_eq_prime_pow
    · rw [minus]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, minus]; norm_num
  have nz : x ≠ 0 := by
    intro e
    rw [e, zero_pow (by positivity : 2^n ≠ 0)] at minus
    exact (neg_ne_zero.mpr one_ne_zero) minus.symm
  have d : 2^(n+1) ∣ p-1 := by
    rw [← ord, orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one nz
  have le := Nat.le_of_dvd (show 0 < p-1 by omega) d
  change N.Prime
  by_contra h
  have bound : p^2 ≤ 3*2^(n+1)+1 := Nat.minFac_sq_le_self (show 0 < N by unfold N; omega) h
  rw [sq] at bound
  have := Nat.mul_le_mul_right p (show 4 ≤ p by omega)
  omega

private lemma euler {n b : ℕ} [Fact (3*2^(n+1)+1).Prime]
    (neg : legendreSym (3*2^(n+1)+1) b = -1) : 3*2^(n+1)+1 ∣ b^(3*2^n)+1 := by
  have e := legendreSym.eq_pow (3*2^(n+1)+1) b
  rw [neg, show (3*2^(n+1)+1)/2 = 3*2^n by rw [pow_succ]; omega] at e
  push_cast at e
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← e, neg_add_cancel]

private lemma period (n d m : ℕ) (e : 2^d ≡ 1 [MOD m]) :
    2^n ≡ 2^(n%d) [MOD m] := by
  have h := (e.pow (n/d)).mul_left (2^(n%d))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h

private lemma nonzero {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (lt : m < p) :
    p % m ≠ 0 := by
  intro e
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e) with h|h <;> omega

/-- For an adjacent prime pair the residues at 7 are completely forced.
At 5 the only choice is between two pairs of residues. -/
lemma patterns (k : ℕ) (hk : 3 ≤ k)
    (lo : (3*2^k+1).Prime) (hi : (3*2^(k+1)+1).Prime) :
    k%3 = 2 ∧ (3*2^k+1)%7 = 6 ∧ (3*2^(k+1)+1)%7 = 4 ∧
    (((k+1)%4 = 1 ∧ (3*2^k+1)%5 = 4 ∧ (3*2^(k+1)+1)%5 = 2) ∨
     ((k+1)%4 = 2 ∧ (3*2^k+1)%5 = 2 ∧ (3*2^(k+1)+1)%5 = 3)) := by
  have big : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [pow_succ] at hi ⊢
  have p7 := nonzero (m := 7) lo (by decide) (by omega)
  have q7 := nonzero (m := 7) hi (by decide) (by omega)
  have p5 := nonzero (m := 5) lo (by decide) (by omega)
  have q5 := nonzero (m := 5) hi (by decide) (by omega)
  have h7 : k%3 = 2 ∧ 2^k % 7 = 4 := by
    have h : 2^k % 7 = 2^(k%3) % 7 := period k 3 7 (by decide)
    have t : k%3 < 3 := Nat.mod_lt _ (by decide)
    generalize he : k%3 = r at h t
    interval_cases r <;> norm_num at h <;> omega
  refine ⟨h7.1, by omega, by omega, ?_⟩
  have h : 2^k % 5 = 2^(k%4) % 5 := period k 4 5 (by decide)
  have t : k%4 < 4 := Nat.mod_lt _ (by decide)
  generalize he : k%4 = r at h t
  interval_cases r <;> norm_num at h <;> omega

private lemma recip {p q r : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p%4 = 1) (hq : q ≠ 2) (e : p%q = r) :
    legendreSym p q = legendreSym q r := by
  rw [← legendreSym.quadratic_reciprocity_one_mod_four hp hq,
      legendreSym.mod q, ← Int.natCast_emod, e]

private lemma four (k : ℕ) (hk : 2 ≤ k) : (3*2^k+1)%4 = 1 := by
  have d : 4 ∣ 2^k := pow_dvd_pow 2 hk
  omega

/-- Witnesses can be synchronized without a primality search for a base.
At the larger prime, 5 is a nonsquare and 7 is a square. At the smaller
prime, multiplying by 7 changes the sign when necessary. -/
lemma synchronize (n : ℕ) (hn : 17 ≤ n)
    (lo : (3*2^(n+1)+1).Prime) (hi : (3*2^(n+2)+1).Prime) :
    ∃ j b : ℕ, ((n = 12*j+28 ∧ b = 5) ∨ (n = 12*j+19 ∧ b = 35)) ∧
      3*2^(n+1)+1 ∣ b^(3*2^n)+1 ∧ 3*2^(n+2)+1 ∣ b^(3*2^(n+1))+1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (3*2^(n+1)+1).Prime := ⟨lo⟩
  let : Fact (3*2^(n+2)+1).Prime := ⟨hi⟩
  have h := four (n+1) (by omega)
  have g := four (n+2) (by omega)
  obtain ⟨k3,l7,u7,alt⟩ := patterns (n+1) (by omega) lo hi
  rcases alt with ⟨k4,l5,u5⟩ | ⟨k4,l5,u5⟩
  · refine ⟨(n-19)/12, 35, Or.inr ⟨by omega, rfl⟩, euler ?_, euler ?_⟩
    · rw [show (↑(35:ℕ) : ℤ) = ↑(5:ℕ) * ↑(7:ℕ) by decide, legendreSym.mul,
        recip h (by decide : 5 ≠ 2) l5, recip h (by decide : 7 ≠ 2) l7]
      decide
    · rw [show (↑(35:ℕ) : ℤ) = ↑(5:ℕ) * ↑(7:ℕ) by decide, legendreSym.mul,
        recip g (by decide : 5 ≠ 2) u5, recip g (by decide : 7 ≠ 2) u7]
      decide
  · exact ⟨(n-28)/12, 5, Or.inl ⟨by omega,rfl⟩, euler ((recip h (by decide : 5 ≠ 2) l5).trans (by decide)),
      euler ((recip g (by decide : 5 ≠ 2) u5).trans (by decide))⟩

/-- A hit precludes both a proper gcd and a failed modular squaring test. -/
private lemma passes {n b : ℕ} (hn : 2 ≤ n)
    (hit : 3*2^(n+1)+1 ∣ b^(3*2^n)+1) :
    let f := (fun n b : ℕ =>
      let m := 3*2^(n+1)+1
      let r := Nat.rec (motive := fun _ => ℕ) (b^3) (fun _ x => x^2 % m) n
      (r+1)%m != 0)
    let d := fun n : ℕ =>
      let m := 3*2^(n+1)+1
      let z := Nat.gcd m (Nat.factorial 512)
      1 < z && z < m
    d n = false ∧ f n b = false := by
  let m := 3*2^(n+1)+1
  have prime := certificate n b hn hit
  constructor
  · rcases (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left m (Nat.factorial 512)) with e|e
    · change (decide (1 < Nat.gcd m (Nat.factorial 512)) && _) = false
      rw [e]; simp
    · change (decide (1 < Nat.gcd m (Nat.factorial 512)) &&
        decide (Nat.gcd m (Nat.factorial 512) < m)) = false
      rw [e]; simp [m]
  · let r := fun i : ℕ => Nat.rec (motive := fun _ => ℕ) (b^3) (fun _ x => x^2 % m) i
    have red (i : ℕ) : r i ≡ b^(3*2^i) [MOD m] := by
      induction i with
      | zero => simp [r]; rfl
      | succ i ih =>
        change (r i)^2 % m ≡ b^(3*2^(i+1)) [MOD m]
        rw [pow_succ 2, ← mul_assoc, pow_mul b]
        exact (Nat.mod_modEq _ _).trans (ih.pow 2)
    have z := ((red n).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hit)
    change ((r n + 1)%m != 0) = false
    simp [show (r n+1)%m = 0 from z]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a369615.R2.lean#L371-L383 (via LTS Wiki)
-- Credit: @vick33 for the modular iteration method in the parent-level finite check.
-- Here gcd with 512! gives a shortcut, and the only fallback is the
-- appropriate synchronized test. Each block checks 16 pairs of indices.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem blocks : ∀ j : ℕ, j < 52 →
    let f := (fun n b : ℕ =>
      let m := 3*2^(n+1)+1
      let r := Nat.rec (motive := fun _ => ℕ) (b^3) (fun _ x => x^2 % m) n
      (r+1)%m != 0)
    let d := fun n : ℕ =>
      let m := 3*2^(n+1)+1
      let z := Nat.gcd m (Nat.factorial 512)
      1 < z && z < m
    let test := fun n b => d n || d (n+1) || f n b || f (n+1) b
    let g := fun j => test (12*j+19) 35 && test (12*j+28) 5
    let h := (fun j => (List.range 16).all fun i => g (16*j+i))
    h j = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel
  | 43, _ => by decide +kernel
  | 44, _ => by decide +kernel
  | 45, _ => by decide +kernel
  | 46, _ => by decide +kernel
  | 47, _ => by decide +kernel
  | 48, _ => by decide +kernel
  | 49, _ => by decide +kernel
  | 50, _ => by decide +kernel
  | 51, _ => by decide +kernel
  | j+52, h => by omega

/-- No synchronized pair is possible in the first 832 rows. -/
lemma gap {n j b : ℕ} (hn : 17 ≤ n)
    (shape : (n = 12*j+28 ∧ b = 5) ∨ (n = 12*j+19 ∧ b = 35))
    (lo : 3*2^(n+1)+1 ∣ b^(3*2^n)+1)
    (hi : 3*2^(n+2)+1 ∣ b^(3*2^(n+1))+1) : 832 ≤ j := by
  by_contra! hj
  let f := (fun n b : ℕ =>
    let m := 3*2^(n+1)+1
    let r := Nat.rec (motive := fun _ => ℕ) (b^3) (fun _ x => x^2 % m) n
    (r+1)%m != 0)
  let d := fun n : ℕ =>
    let m := 3*2^(n+1)+1
    let z := Nat.gcd m (Nat.factorial 512)
    1 < z && z < m
  let test := fun n b => d n || d (n+1) || f n b || f (n+1) b
  let g := fun j => test (12*j+19) 35 && test (12*j+28) 5
  let h := (fun j => (List.range 16).all fun i => g (16*j+i))
  have block : h (j/16) = true := blocks _ (by omega)
  simp only [h, List.all_eq_true, List.mem_range] at block
  have row := block (j%16) (Nat.mod_lt _ (by decide))
  rw [show 16*(j/16)+j%16 = j by omega] at row
  have l : d n = false ∧ f n b = false := passes (by omega) lo
  have u : d (n+1) = false ∧ f (n+1) b = false := passes (by omega) hi
  have bad : test n b = false := by simp only [test,l.1,l.2,u.1,u.2,Bool.or_self]
  obtain ⟨r,s⟩ := Bool.and_eq_true _ _ |>.mp row
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Bool.false_ne_true (bad.symm.trans s)
  · exact Bool.false_ne_true (bad.symm.trans r)

/-- In particular this bound on the plus branch is unconditional. -/
theorem lower_bound (a : ℕ) (ha : 19 ≤ a)
    (big : IsPrimePow (3*2^a+1)) (small : (3*2^(a-1)+1).Prime) : 10005 ≤ a := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2, by omega⟩
  obtain ⟨j,b,shape,lo,hi⟩ := synchronize n (by omega) small
    (collapse _ (by omega) big)
  have := gap (by omega) shape lo hi
  omega

/-- In particular this covers the interval requested for the plus part
of the other root reduction, for all k from 18 through 6999. -/
theorem finite_plus (k : ℕ) (lk : 18 ≤ k) (uk : k < 10004) :
    ¬ ((3*2^k+1).Prime ∧ (6*2^k+1).Prime) := by
  rintro ⟨small,big⟩
  rw [show 6*2^k+1 = 3*2^(k+1)+1 by ring] at big
  have := lower_bound (k+1) (by omega) big.isPrimePow small
  omega

theorem decimal_gap (a : ℕ) (ha : 19 ≤ a)
    (big : IsPrimePow (3*2^a+1)) (small : (3*2^(a-1)+1).Prime) :
    10^3000 < 3*2^a+1 := by
  have bound := lower_bound a ha big small
  apply lt_of_lt_of_le (b := 3*2^10005+1)
  · decide +kernel
  · gcongr; decide

private lemma no_pair (h : OMA.R_oeis_a369615_R1.H2) (n b : ℕ) (hn : 17 ≤ n) :
    let x := b^(3*2^n)
    ¬ (3*2^(n+1)+1 ∣ x+1 ∧ 3*2^(n+2)+1 ∣ x^2+1) := by
  intro x pair
  have lo := certificate n b (by omega) pair.1
  have hi := certificate (n+1) b (by omega) (by
    rw [show b^(3*2^(n+1)) = (b^(3*2^n))^2 by rw [pow_succ, ← mul_assoc, pow_mul b]]; exact pair.2)
  obtain ⟨_,_,_,alt⟩ := patterns (n+1) (by omega) lo hi
  exact h (n+2) (by omega) (by omega) ⟨hi.isPrimePow,lo⟩

/-- Exclude adjacent hits starting at exponent 12j+29 in the base 5 test. -/
def H1 : Prop :=
  ∀ j : ℕ, 832 ≤ j →
    let n := 12*j+28
    let x := 5^(3*2^n)
    ¬ (3*2^(n+1)+1 ∣ x+1 ∧ 3*2^(n+2)+1 ∣ x^2+1)

/-- Exclude adjacent hits starting at exponent 12j+20 in the base 35 test. -/
def H2 : Prop :=
  ∀ j : ℕ, 832 ≤ j →
    let n := 12*j+19
    let x := 35^(3*2^n)
    ¬ (3*2^(n+1)+1 ∣ x+1 ∧ 3*2^(n+2)+1 ∣ x^2+1)

theorem necessary (h : OMA.R_oeis_a369615_R1.H2) : H1 ∧ H2 :=
  ⟨fun j _ => no_pair h (12*j+28) 5 (by omega),
   fun j _ => no_pair h (12*j+19) 35 (by omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a369615_R1.H2 := by
  rintro h₅ h₃₅ a ha _ ⟨big,small⟩
  obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2, by omega⟩
  obtain ⟨j,b,shape,lo,hi⟩ := synchronize n (by omega) small
    (collapse _ (by omega) big)
  have hj := gap (by omega) shape lo hi
  rw [show b^(3*2^(n+1)) = (b^(3*2^n))^2 by rw [pow_succ, ← mul_assoc, pow_mul b]] at hi
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h₅ j hj ⟨lo,hi⟩
  · exact h₃₅ j hj ⟨lo,hi⟩

end OMA.R_oeis_a369615_R1_H2_R2
