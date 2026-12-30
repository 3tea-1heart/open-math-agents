import OMAReductions.R_oeis_a235399_R3

-- Reduction oeis-a235399.R3.H2.R1 of step oeis-a235399.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a235399_R3_H2_R1

/-!
## A235399. Prime certificates and a discrete concentration criterion

For q congruent to 2 modulo 3 the digit sum of its cube is 9j + 8,
where j is the quotient by 9. We give explicit prime certificates for
every j from 61 to 100. Block 60 is already certified in the parent.

For m ≥ 101, take L = floor((2m+3)/3), r = floor(√m), and count the
eligible primes below 10^L by their index j. Write C for this histogram
and N for its total mass. H1 bounds the first absolute moment about m.
H2 bounds the sum of squared consecutive differences over the whole
range of possible indices, without naming a target bin.

If C(m) = 0, the triangularly weighted mass W within distance r of m
is at least rN/2 by H1. Summation by parts along each ray from the hole
followed by Cauchy–Schwarz gives 5(2W)² ≤ 2r⁵ ∑ (ΔC)². By H2 the
right side is at most 4r²N², which is too small. The concentration
criterion is proved for arbitrary finite samples.

The certificate method adapts @jh005479-sudo's parent reduction.
The forty primes here use only the factors 2, 5 and 7 in q−1.
-/

open OMA.S_oeis_a235399 Finset

/-- A fifth-power bound on the squared summation weights. -/
private lemma weights (r : ℕ) :
    5 * (∑ i ∈ range r, ((r-i)*(r-i-1))^2) ≤ r^5 := by
  have h : 5 * (∑ i ∈ range r, ((i+1)*i)^2) ≤ r^5 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,mul_add]
      nlinarith only [ih, Nat.zero_le (r*r),Nat.zero_le r]
  rw [← sum_range_reflect (fun i => ((i+1)*i)^2) r] at h
  convert h using 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show r-1-i=r-i-1 by omega,show r-i-1+1=r-i by omega]

/-- Summation by parts on one side of an empty bin. -/
private lemma slope (f : ℕ → ℕ) (h : f 0 = 0) (r : ℕ) :
    2 * (∑ i ∈ range r, (r-i)*f i) ≤
      ∑ i ∈ range r, (r-i)*(r-i-1)*Nat.dist (f i) (f (i+1)) := by
  let w (i : ℕ) := (r-i)*(r-i-1)
  let a (i : ℕ) := 2*((r-i)*f i)+w i*f i
  have hs : (∑ i ∈ range r, a i) = ∑ i ∈ range r, a (i+1) := by
    have e := sum_range_succ' a r
    rw [sum_range_succ] at e
    simpa [a,w,h] using e
  have step (i : ℕ) (hi : i ∈ range r) :
      a (i+1) ≤ w i*Nat.dist (f i) (f (i+1)) + w i*f i := by
    rw [mem_range] at hi
    have id : 2*(r-(i+1))+w (i+1) = w i := by
      dsimp [w]
      rw [show r-(i+1)=r-i-1 by omega]
      by_cases hh : r-i=1
      · simp [hh]
      have : r-i-1-1+2 = r-i := by omega
      conv_rhs => lhs; rw [← this]
      ring
    have hdist : f (i+1) ≤ Nat.dist (f i) (f (i+1)) + f i := by
      unfold Nat.dist; omega
    dsimp only [a]
    rw [← mul_assoc,← add_mul,id,← mul_add]
    exact Nat.mul_le_mul_left _ hdist
  have le := sum_le_sum step
  rw [← hs] at le
  unfold a at le
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at le
  exact Nat.le_of_add_le_add_right le

/-- Control triangular mass by the squared differences along a ray. -/
private lemma one_side (f : ℕ → ℕ) (h : f 0 = 0) (r : ℕ) :
    5 * (2 * (∑ i ∈ range r, (r-i)*f i))^2 ≤
      r^5 * ∑ i ∈ range r, (Nat.dist (f i) (f (i+1)))^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (range r) (fun i => (r-i)*(r-i-1))
    (fun i => Nat.dist (f i) (f (i+1)))
  have le := Nat.mul_le_mul_left 5 ((Nat.pow_le_pow_left (slope f h r) 2).trans cs)
  rw [← mul_assoc] at le
  exact le.trans (Nat.mul_le_mul_right _ (weights r))

/-- The two rays use disjoint edges in the full range. -/
private lemma subwindow (C : ℕ → ℕ) {r m M : ℕ} (hr : r ≤ m) (hM : m+r ≤ M) :
    (∑ i ∈ range r, (Nat.dist (C (m-i)) (C (m-(i+1))))^2) +
    (∑ i ∈ range r, (Nat.dist (C (m+i)) (C (m+(i+1))))^2) ≤
      ∑ j ∈ range M, (Nat.dist (C j) (C (j+1)))^2 := by
  let d (j : ℕ) := (Nat.dist (C j) (C (j+1)))^2
  have left : (∑ i ∈ range r, (Nat.dist (C (m-i)) (C (m-(i+1))))^2) ≤
      ∑ j ∈ range m, d j := by
    rw [← sum_range_reflect d m]
    refine le_trans ?_ (sum_le_sum_of_subset (range_mono hr))
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    unfold d
    rw [Nat.dist_comm,show m-1-i=m-(i+1) by omega,show m-(i+1)+1=m-i by omega]
  have le : (∑ j ∈ range (m+r),d j) ≤ ∑ j ∈ range M,d j :=
    sum_le_sum_of_subset (range_mono hM)
  rw [sum_range_add] at le
  exact (Nat.add_le_add_right left _).trans le

/-- An empty central bin forces a large sum of squared differences. -/
private lemma hole_cost (C : ℕ → ℕ) {r m M : ℕ} (hr : r ≤ m) (hM : m+r ≤ M)
    (h : C m = 0) :
    5*(2*((∑ i ∈ range r, (r-i)*C (m-i)) + ∑ i ∈ range r, (r-i)*C (m+i)))^2 ≤
      2*r^5*(∑ j ∈ range M, (Nat.dist (C j) (C (j+1)))^2) := by
  have l := one_side (fun i => C (m-i)) (by simpa using h) r
  have u := one_side (fun i => C (m+i)) (by simpa using h) r
  have e := Nat.mul_le_mul_left (r^5) (subwindow C hr hM)
  rw [mul_add] at e
  have lu := (Nat.add_le_add l u).trans e
  have cs (a b : ℕ) : 5*(2*(a+b))^2 ≤ 2*(5*(2*a)^2 + 5*(2*b)^2) := by
    zify
    nlinarith only [sq_nonneg ((a : ℤ) - b)]
  rw [mul_assoc 2]
  exact (cs _ _).trans (Nat.mul_le_mul_left 2 lu)

/-- Pointwise comparison with two triangular weights. -/
private lemma tent (x m r : ℕ) :
    r ≤ Nat.dist x m +
      ((∑ i ∈ range r, (r-i)*(if x=m-i then 1 else 0)) +
       (∑ i ∈ range r, (r-i)*(if x=m+i then 1 else 0))) := by
  by_cases far : r ≤ Nat.dist x m
  · omega
  obtain h | h := le_total x m
  · rw [Nat.dist_eq_sub_of_le h] at far ⊢
    have le := single_le_sum (s := range r)
      (f := fun i => (r-i)*(if x=m-i then 1 else 0 : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show m-x < r by omega))
    rw [if_pos (show x=m-(m-x) by omega),mul_one] at le
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h] at far ⊢
    have le := single_le_sum (s := range r)
      (f := fun i => (r-i)*(if x=m+i then 1 else 0 : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show x-m < r by omega))
    rw [if_pos (show x=m+(x-m) by omega),mul_one] at le
    omega

/-- The first absolute moment controls the mass in the two triangles. -/
private lemma mass (P : Finset ℕ) (f : ℕ → ℕ) (m r : ℕ)
    (h : 2*(∑ p ∈ P, Nat.dist (f p) m) ≤ r*P.card) :
    let C := fun j => (P.filter fun p => f p = j).card
    r*P.card ≤ 2*((∑ i ∈ range r,(r-i)*C (m-i)) + ∑ i ∈ range r,(r-i)*C (m+i)) := by
  have le := sum_le_sum (s := P) (fun p _ => tent (f p) m r)
  rw [sum_const,smul_eq_mul,mul_comm P.card,sum_add_distrib,sum_add_distrib] at le
  have switch (g : ℕ → ℕ) :
      (∑ p ∈ P, ∑ i ∈ range r, (r-i)*(if f p = g i then 1 else 0)) =
        ∑ i ∈ range r, (r-i)*(P.filter fun p => f p = g i).card := by
    rw [sum_comm]
    simp only [card_filter,mul_sum]
  rw [switch (fun i => m-i),switch (fun i => m+i)] at le
  dsimp only
  omega

/-- Two sample statistics guarantee that a prescribed bin is occupied. -/
private lemma force_bin (P : Finset ℕ) (f : ℕ → ℕ) {m r M : ℕ} (hn : 0 < P.card)
    (hr : 0 < r) (hm : r ≤ m) (hM : m+r ≤ M)
    (h : 2*(∑ p ∈ P, Nat.dist (f p) m) ≤ r*P.card)
    (e : let C := fun j => (P.filter fun p => f p = j).card
         r^3*(∑ j ∈ range M,(Nat.dist (C j) (C (j+1)))^2) ≤ 2*P.card^2) :
    ∃ p ∈ P, f p = m := by
  let C := fun j => (P.filter fun p => f p = j).card
  by_contra! empty
  have zero : C m = 0 := by
    change (P.filter _).card = 0
    rw [card_eq_zero,filter_eq_empty_iff]
    exact empty
  have upper := hole_cost C hm hM zero
  have lower := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (mass P f m r h) 2)
  have le := lower.trans upper
  let E := ∑ j ∈ range M,(Nat.dist (C j) (C (j+1)))^2
  change 5*(r*P.card)^2 ≤ 2*r^5*E at le
  change r^3*E ≤ 2*P.card^2 at e
  have h' := Nat.mul_le_mul_left (2*r^2) e
  have pos : 0 < (r*P.card)^2 := by positivity
  nlinarith only [le,h',pos]

private theorem binary_power {M : Type} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Full multiplicative order gives a Lucas certificate at each explicit witness prime. -/
private theorem cert (i k l g m : ℕ)
    (verified : let n := 2^i * 5^k * 7^l
                let a : ZMod (n+1) := g
                (decide (digitSum ((n+1)^3)=m) && decide (npowBinRec n a=1) &&
                 [2,5,7].all (fun q => n%q != 0 || decide (npowBinRec (n/q) a ≠ 1))) = true) :
    good m := by
  let n := 2^i * 5^k * 7^l
  let a : ZMod (n+1) := g
  change ((decide (digitSum ((n+1)^3)=m) && decide (npowBinRec n a=1)) &&
    [2,5,7].all (fun q => n%q != 0 || decide (npowBinRec (n/q) a ≠ 1))) = true at verified
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at verified
  obtain ⟨⟨ds,total⟩,primes⟩ := verified
  refine ⟨n+1,lucas_primality _ a ?_ ?_,ds⟩
  · exact (binary_power n a).symm.trans total
  · intro q pq dq
    change q ∣ n at dq
    have d := dq
    dsimp [n] at d
    simp only [Nat.Prime.dvd_mul pq] at d
    have one (v : ℕ) (pv : v.Prime) (e : ℕ) (de : q ∣ v^e) : q = v :=
      (Nat.prime_dvd_prime_iff_eq pq pv).mp (pq.dvd_of_dvd_pow de)
    have member : q ∈ [2,5,7] := by
      rcases d with (h|h)|h
      · simp [one 2 (by decide) _ h]
      · simp [one 5 (by decide) _ h]
      · simp [one 7 (by decide) _ h]
    have H := primes q member
    simp [Nat.mod_eq_zero_of_dvd dq,binary_power] at H
    exact H



set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_61 (m : ℕ) (low : 61 ≤ m) (high : m ≤ 65) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 117 5 1 6 557 (by decide)
  · exact cert 131 5 0 3 566 (by decide)
  · exact cert 107 3 6 3 575 (by decide)
  · exact cert 128 18 0 3 584 (by decide)
  · exact cert 143 5 0 3 593 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_66 (m : ℕ) (low : 66 ≤ m) (high : m ≤ 70) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 128 6 1 6 602 (by decide)
  · exact cert 118 2 5 3 611 (by decide)
  · exact cert 127 13 0 3 620 (by decide)
  · exact cert 125 3 5 3 629 (by decide)
  · exact cert 126 6 7 3 638 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_71 (m : ℕ) (low : 71 ≤ m) (high : m ≤ 75) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 167 5 0 7 647 (by decide)
  · exact cert 139 5 2 3 656 (by decide)
  · exact cert 143 17 0 3 665 (by decide)
  · exact cert 145 13 0 3 674 (by decide)
  · exact cert 146 6 4 3 683 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_76 (m : ℕ) (low : 76 ≤ m) (high : m ≤ 80) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 132 0 7 3 692 (by decide)
  · exact cert 142 0 6 3 701 (by decide)
  · exact cert 144 0 5 3 710 (by decide)
  · exact cert 180 0 1 3 719 (by decide)
  · exact cert 152 2 7 3 728 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_81 (m : ℕ) (low : 81 ≤ m) (high : m ≤ 85) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 153 5 2 3 737 (by decide)
  · exact cert 178 10 0 3 746 (by decide)
  · exact cert 158 14 0 3 755 (by decide)
  · exact cert 156 2 6 3 764 (by decide)
  · exact cert 174 0 1 3 773 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_86 (m : ℕ) (low : 86 ≤ m) (high : m ≤ 90) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 190 0 1 3 782 (by decide)
  · exact cert 173 15 0 3 791 (by decide)
  · exact cert 184 2 0 3 800 (by decide)
  · exact cert 167 1 6 13 809 (by decide)
  · exact cert 164 10 7 6 818 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_91 (m : ℕ) (low : 91 ≤ m) (high : m ≤ 95) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 160 12 5 6 827 (by decide)
  · exact cert 190 6 4 3 836 (by decide)
  · exact cert 157 13 6 3 845 (by decide)
  · exact cert 183 5 3 3 854 (by decide)
  · exact cert 172 14 3 3 863 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem rows_96 (m : ℕ) (low : 96 ≤ m) (high : m ≤ 100) :
    good (9*m+8) := by
  interval_cases m
  · exact cert 170 8 6 6 872 (by decide)
  · exact cert 198 12 2 6 881 (by decide)
  · exact cert 196 10 1 3 890 (by decide)
  · exact cert 200 0 7 3 899 (by decide)
  · exact cert 189 13 4 3 908 (by decide)

private theorem prefixRange (m : ℕ) (low : 61 ≤ m) (high : m ≤ 100) : good (9*m+8) := by
  by_cases step61 : m ≤ 65
  · exact rows_61 m (by omega) (by omega)
  by_cases step66 : m ≤ 70
  · exact rows_66 m (by omega) (by omega)
  by_cases step71 : m ≤ 75
  · exact rows_71 m (by omega) (by omega)
  by_cases step76 : m ≤ 80
  · exact rows_76 m (by omega) (by omega)
  by_cases step81 : m ≤ 85
  · exact rows_81 m (by omega) (by omega)
  by_cases step86 : m ≤ 90
  · exact rows_86 m (by omega) (by omega)
  by_cases step91 : m ≤ 95
  · exact rows_91 m (by omega) (by omega)
  exact rows_96 m (by omega) (by omega)

/-- The eligible primes give the right residue for the digit sum. -/
private lemma eight {q : ℕ} (h : q%3=2) : digitSum (q^3)%9 = 8 := by
  have hd := Nat.modEq_nine_digits_sum (q^3)
  unfold digitSum
  change (q^3)%9 = _ at hd
  rw [← hd,Nat.pow_mod]
  have hh : q%9 = 2 ∨ q%9 = 5 ∨ q%9 = 8 := by omega
  rcases hh with h' | h' | h' <;> rw [h']

/-- Bound the total absolute deviation of the prime-cube indices. -/
def H1 : Prop :=
  ∀ m : ℕ, 101 ≤ m →
    let L := (2*m+3)/3
    let P := (range (10^L)).filter (fun q => q.Prime ∧ q%3=2)
    2*(∑ q ∈ P, Nat.dist (digitSum (q^3)/9) m) ≤ m.sqrt * P.card

/-- Bound the squared differences of neighboring counts at each decimal length. -/
def H2 : Prop :=
  ∀ L : ℕ, 68 ≤ L →
    let P := (range (10^L)).filter (fun q => q.Prime ∧ q%3=2)
    let C := fun j => (P.filter fun q => digitSum (q^3)/9 = j).card
    (3*L/2).sqrt^3 * (∑ j ∈ range (3*L), (Nat.dist (C j) (C (j+1)))^2) ≤ 2*P.card^2

/-- The concentration criterion fills every index beyond 100. -/
lemma large_sums (ha : H1) (hb : H2) (m : ℕ) (hm : 101 ≤ m) : good (9*m+8) := by
  let L := (2*m+3)/3
  let P := (range (10^L)).filter (fun q => q.Prime ∧ q%3=2)
  let f (q : ℕ) := digitSum (q^3)/9
  let C := fun j => (P.filter fun q => f q = j).card
  let E := ∑ j ∈ range (3*L), (Nat.dist (C j) (C (j+1)))^2
  have hL : 68 ≤ L := by unfold L; omega
  have hN : 0 < P.card := by
    have h10 : 10^1 ≤ (10:ℕ)^L := Nat.pow_le_pow_right (by decide) (by omega)
    exact card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide⟩⟩
  have hr : m.sqrt ≤ (3*L/2).sqrt := Nat.sqrt_le_sqrt (by dsimp [L];omega)
  have e : m.sqrt^3 * E ≤ 2*P.card^2 :=
    (Nat.mul_le_mul_right E (Nat.pow_le_pow_left hr 3)).trans (hb L hL)
  have hM : m+m.sqrt ≤ 3*L := by
    have := Nat.sqrt_le_self m
    dsimp [L]
    omega
  obtain ⟨q,hq,h⟩ := force_bin P f hN (Nat.sqrt_pos.mpr (by omega))
    (Nat.sqrt_le_self m) hM (ha m hm) e
  obtain ⟨_,pr,rem⟩ := mem_filter.mp hq
  refine ⟨q,pr,?_⟩
  have := eight rem
  dsimp [f] at h
  omega

theorem main : H1 → H2 → OMA.R_oeis_a235399_R3.H2 := by
  have small : good 548 := (A235399Finite.first_sixty 60 (by decide) (by decide)).2
  intro ha hb p _ hp h8
  let m := (digitSum (p^3)-9)/9
  have hm : 60 ≤ m := by dsimp [m]; omega
  rw [show digitSum (p^3)-9=9*m+8 by dsimp [m];omega]
  by_cases base : m=60
  · rw [base]
    exact small
  by_cases cut : m ≤ 100
  · exact prefixRange m (by omega) cut
  exact large_sums ha hb m (by omega)
end OMA.R_oeis_a235399_R3_H2_R1
