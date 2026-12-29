import OMAReductions.R_oeis_a217500_R1

-- Reduction oeis-a217500.R1.H2.R2 of step oeis-a217500.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a217500_R1_H2_R2

/-!
## A217500. A bound on a rectangle of residues and its translate

We settle all n < 116 directly. Sieving f(n) by eleven small primes
and testing the companion primes leaves seven exponents, from 863
through 21191. For each of these, repeated squaring of 7 fails the
necessary congruence proved below.

Write p = f(n), M = 2^p − 1 and d = floor(M/2)/p. Fermat makes this
last division exact. If M were prime, its residues modulo 3, 7 and 4
would force both −3 and 7 to be squares by quadratic reciprocity.
Thus 2, 7^d and (−3)^d are all roots of X^p − 1 modulo M.

Form the set S of values 2^i (7^d)^j for 0 ≤ i < n+37, 0 ≤ j < 2n+1.
The rectangle has A = (n+37)(2n+1) = p+n+2 positions. Multiplication
by z = (−3)^d preserves cardinality, and S ∪ zS consists of roots of
the same polynomial. Consequently

    2 |S| ≤ p + |S ∩ zS|.

The two open estimates have different roles. H1 controls repetitions
within the rectangle using only bases 2 and 7. H2 controls overlap
with a translate using the third base. Together they give |S ∪ zS| ≥ A,
contradicting the degree bound. Neither estimate assumes M prime.

Source: https://oeis.org/A217500. The parent reduction by @loopstudioapp
handles the complementary case where 2p+1 is prime.
-/

open OMA.S_oeis_a217500
/-- The residues of the Mersenne number that enter quadratic reciprocity. -/
lemma residues {p : ℕ} (h : 5 ≤ p) (r : p%3 = 2) (odd : p%2 = 1) :
    (2^p-1)%3 = 1 ∧ (2^p-1)%7 = 3 ∧ (2^p-1)%4 = 3 := by
  have h3 : 2^p ≡ 2 [MOD 3] := by
    conv_lhs => rw [show p = 2*(p/2)+1 by omega,pow_add,pow_mul,pow_one]
    simpa using (((by decide : 2^2 ≡ 1 [MOD 3]).pow (p/2)).mul_right 2)
  have h7 : 2^p ≡ 4 [MOD 7] := by
    conv_lhs => rw [show p = 3*(p/3)+2 by omega,pow_add,pow_mul]
    simpa using (((by decide : 2^3 ≡ 1 [MOD 7]).pow (p/3)).mul_right 4)
  have h4 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 (by omega : 2 ≤ p))
  change 2^p%4 = 0 at h4
  have pos : 1 ≤ 2^p := Nat.one_le_two_pow
  change 2^p%3 = 2 at h3
  change 2^p%7 = 4 at h7
  omega

/-- The squares modulo seven exclude three. -/
lemma three_not_square : ¬ IsSquare (3 : ZMod 7) := by
  rw [isSquare_iff_exists_sq]
  decide +kernel

/-- Quadratic reciprocity and Euler’s criterion at the two small bases. -/
lemma signs {M : ℕ} [Fact M.Prime] (a : M%3=1) (b : M%7=3) (c : M%4=3) :
    (-3 : ZMod M)^(M/2)=1 ∧ (7 : ZMod M)^(M/2)=1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have t : legendreSym M 3 = -1 := by
    have e := legendreSym.quadratic_reciprocity_three_mod_four (by decide : 3%4=3) c
    rw [legendreSym.mod 3 M, ←Int.natCast_emod,a] at e
    simpa using e
  have u : legendreSym M 7 = 1 := by
    have e := legendreSym.quadratic_reciprocity_three_mod_four (by decide : 7%4=3) c
    have w : legendreSym 7 3 = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      push_cast
      exact three_not_square
    rw [legendreSym.mod 7 M, ←Int.natCast_emod,b] at e
    norm_num [w] at e
    exact e
  have q := legendreSym.eq_pow M 3
  have v := legendreSym.eq_pow M 7
  rw [t] at q
  rw [u] at v
  norm_num at q v
  rw [neg_pow,show (-1 : ZMod M)^(M/2) = -1 by
    exact Odd.neg_one_pow (by rw [Nat.odd_iff];omega)]
  exact ⟨by rw [←q];ring,v.symm⟩

/-- Reduce after each squaring to evaluate the power with small intermediate residues. -/
lemma recurrence (M j : ℕ) :
    (((fun x : ℕ => x^2 % M)^[j]) 7 : ZMod M) = (7 : ZMod M)^(2^j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ 2 j,pow_mul]
    rw [ZMod.natCast_mod,Nat.cast_pow,ih]

/-- Under primality the orbit of seven would return to seven after p−1 squarings. -/
lemma initial_test {p : ℕ} (h : 5 ≤ p) (r : p%3=2) (odd : p%2=1)
    (bad : ((fun x : ℕ => x^2 % (2^p-1))^[p-1]) 7 % (2^p-1) ≠ 7) :
    ¬ (2^p-1).Prime := by
  intro pr
  let M := 2^p-1
  have : Fact (Nat.Prime M) := ⟨pr⟩
  obtain ⟨a,b,c⟩ := residues h r odd
  have w := (signs (M:=M) a b c).2
  have e : 2^(p-1) = M/2+1 := by
    have eq : 2^p=2^(p-1)*2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega),pow_succ]
    unfold M
    omega
  have bound : 7 < M := by
    have u := Nat.pow_le_pow_right (by decide : 0<2) h
    unfold M
    omega
  have q := recurrence M (p-1)
  rw [e,pow_succ,w,one_mul] at q
  change (((fun x : ℕ => x^2 % M)^[p-1]) 7 : ZMod M) = ((7 : ℕ) : ZMod M) at q
  have v := (ZMod.natCast_eq_natCast_iff _ _ M).mp q
  exact bad (Eq.trans v (Nat.mod_eq_of_lt bound))

/-- A finite sieve leaves just seven exponents after excluding prime companions. -/
lemma classify {n : ℕ} (hn : n < 116) (hp : (f n).Prime)
    (hq : ¬ (2*f n+1).Prime) :
    f n=863 ∨ f n=1091 ∨ f n=1871 ∨ f n=4451 ∨ f n=9011 ∨ f n=15731 ∨ f n=21191 := by
  have cert : ∀ i : Fin 116,
      (5 ∣ f i.val ∨ 3 ∣ f i.val ∨ 19 ∣ f i.val ∨ 7 ∣ f i.val ∨ 11 ∣ f i.val ∨
        67 ∣ f i.val ∨ 59 ∣ f i.val ∨ 13 ∣ f i.val ∨ 43 ∣ f i.val ∨
        101 ∣ f i.val ∨ 31 ∣ f i.val) ∨
      (f i.val=191 ∨ f i.val=2963 ∨ f i.val=3491 ∨ f i.val=3863 ∨
        f i.val=21611 ∨ f i.val=29363 ∨ f i.val=30851) ∨
      (f i.val=863 ∨ f i.val=1091 ∨ f i.val=1871 ∨ f i.val=4451 ∨
        f i.val=9011 ∨ f i.val=15731 ∨ f i.val=21191) := by
    decide +kernel
  have eq := cert ⟨n,hn⟩
  dsimp only at eq
  rcases eq with e|e|e
  · have nn : 1 ≤ n := by
      by_contra! w
      rw [show n=0 by omega] at hp
      exact (by decide : ¬ (f 0).Prime) hp
    have big : 109 ≤ f n := by unfold f;omega
    have small : ∀ k : ℕ, k ∣ f n → k = 1 ∨ k = f n := hp.eq_one_or_self_of_dvd
    rcases e with u|u|u|u|u|u|u|u|u|u|u
    · have := small 5 u;omega
    · have := small 3 u;omega
    · have := small 19 u;omega
    · have := small 7 u;omega
    · have := small 11 u;omega
    · have := small 67 u;omega
    · have := small 59 u;omega
    · have := small 13 u;omega
    · have := small 43 u;omega
    · have := small 101 u;omega
    · have := small 31 u;omega
  · exfalso
    apply hq
    rcases e with u|u|u|u|u|u|u <;> rw [u] <;> norm_num
  · exact e



set_option maxRecDepth 24191 in
/-- Check each of the seven resulting congruences in the kernel. -/
lemma small_cases {n : ℕ} (hn : n < 116) (hp : (f n).Prime)
    (hq : ¬ (2*f n+1).Prime) : ¬ (2^(f n)-1 : ℕ).Prime := by
  rcases classify hn hp hq with u|u|u|u|u|u|u
  all_goals rw [u]
  all_goals apply initial_test (by decide) (by decide) (by decide)
  all_goals decide +kernel

open Finset Polynomial

/-- A finite set of p-th roots of unity has at most p elements in a field. -/
lemma root_bound {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (T : Finset K) (all : ∀ x ∈ T, x^p=1) : T.card ≤ p := by
  have h : T.val ⊆ (X^p-C (1 : K)).roots := by
    intro x hx
    apply (mem_roots (X_pow_sub_C_ne_zero hp (1 : K))).mpr
    simp [Polynomial.IsRoot, all x hx]
  simpa only [natDegree_X_pow_sub_C] using card_le_degree_of_subset_roots h

/-- Raise the two quadratic residues to d to obtain p-th roots of unity. -/
lemma roots {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) (r : p%3=2) (odd : p%2=1)
    (M : ℕ) (he : M = 2^p-1) [Fact M.Prime] :
    let d := M/2/p
    (2 : ZMod M)^p = 1 ∧ ((7 : ZMod M)^d)^p = 1 ∧ ((-3 : ZMod M)^d)^p = 1 := by
  obtain ⟨a,b,c⟩ := residues h r odd
  rw [←he] at a b c
  obtain ⟨u,v⟩ := signs a b c
  have e : M/2=2^(p-1)-1 := by
    have eq : 2^p=2^(p-1)*2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega),pow_succ]
    omega
  have co : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (fun z => by have := Nat.le_of_dvd (by decide : 0 < 2) z; omega)).symm
  have div : p ∣ M/2 := by
    rw [e]
    have hc := Nat.ModEq.pow_card_sub_one_eq_one hp co
    exact Nat.modEq_zero_iff_dvd.mp (hc.sub_right Nat.one_le_two_pow (by decide : 1 ≤ 1))
  have two : (2 : ZMod M)^p = 1 := by
    have q : ((2^p-1 : ℕ) : ZMod M) = 0 := by rw [←he,ZMod.natCast_self]
    rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at q
    exact sub_eq_zero.mp q
  dsimp only
  rw [←pow_mul,←pow_mul,Nat.div_mul_cancel div]
  exact ⟨two,v,u⟩

/-- Count the roots in the union of a rectangle and its multiplicative translate. -/
lemma grid_bound {K : Type*} [Field K] [DecidableEq K] {p : ℕ} (hp : 0 < p)
    {x y z : K} (a : x^p=1) (b : y^p=1) (c : z^p=1) (s t : ℕ) :
    let S := (range s ×ˢ range t).image (fun ij => x^ij.1*y^ij.2)
    2*S.card ≤ p+(S ∩ S.image (fun u => z*u)).card := by
  intro S
  have hS (u : K) (hu : u ∈ S) : u^p=1 := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hu
    dsimp only
    rw [mul_pow,←pow_mul,mul_comm i p,pow_mul,a,one_pow,one_mul,
      ←pow_mul,mul_comm j p,pow_mul,b,one_pow]
  have nz : z ≠ 0 := by
    intro k
    rw [k,zero_pow hp.ne'] at c
    exact zero_ne_one c
  have sub : (S ∪ S.image (fun u => z*u)).card ≤ p := by
    apply root_bound hp
    intro u hu
    rcases mem_union.mp hu with e|e
    · exact hS u e
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp e
      rw [mul_pow,c,hS v hv,one_mul]
  have eq := card_union_add_card_inter S (S.image (fun u => z*u))
  rw [card_image_of_injective S (show Function.Injective (fun u => z*u)
    from fun _ _ h => mul_left_cancel₀ nz h)] at eq
  omega

/-- At least three quarters of the rectangle size in distinct values. -/
def H1 : Prop :=
  ∀ n : ℕ, 116 ≤ n → (f n).Prime → f n%3=2 → ¬ (2*f n+1).Prime →
    ∀ M : ℕ, M = 2^(f n)-1 →
    let d := M/2/(f n)
    let S := (range (n+37) ×ˢ range (2*n+1)).image
      (fun ij => (2 : ZMod M)^ij.1*((7 : ZMod M)^d)^ij.2)
    3*((n+37)*(2*n+1)) ≤ 4*S.card

/-- The intersection with the translate has size at most half the rectangle size. -/
def H2 : Prop :=
  ∀ n : ℕ, 116 ≤ n → (f n).Prime → f n%3=2 → ¬ (2*f n+1).Prime →
    ∀ M : ℕ, M = 2^(f n)-1 →
    let d := M/2/(f n)
    let S := (range (n+37) ×ˢ range (2*n+1)).image
      (fun ij => (2 : ZMod M)^ij.1*((7 : ZMod M)^d)^ij.2)
    2*(S ∩ S.image (fun u => (-3 : ZMod M)^d*u)).card ≤ (n+37)*(2*n+1)

theorem main : H1 → H2 → OMA.R_oeis_a217500_R1.H2 := by
  intro first second n hp hr hq
  by_cases h : n < 116
  · exact small_cases h hp hq
  intro hm
  let M := 2^(f n)-1
  have lower := first n (by omega) hp hr hq M rfl
  have upper := second n (by omega) hp hr hq M rfl
  have : Fact M.Prime := ⟨hm⟩
  have h5 : 5 ≤ f n := by unfold f; omega
  have odd : f n%2 = 1 := by unfold f; omega
  obtain ⟨a,b,c⟩ := roots hp h5 hr odd M rfl
  have bound := grid_bound hp.pos a b c (n+37) (2*n+1)
  have width : (n+37)*(2*n+1)=f n+n+2 := by unfold f;ring
  dsimp only at lower upper bound
  omega
end OMA.R_oeis_a217500_R1_H2_R2
