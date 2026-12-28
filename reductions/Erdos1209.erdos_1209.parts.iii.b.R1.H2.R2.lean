import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_b_R1

-- Reduction Erdos1209.erdos_1209.parts.iii.b.R1.H2.R2 of step Erdos1209.erdos_1209.parts.iii.b.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R2

/-
Use the single shift 1. The initial segment is proved by Lucas certificates.
For all higher indices two residue computations bound both a repeated prime
and its cofactor from below. Pairing consecutive binomial coefficients
connects a repeated prime to a half harmonic sum. The remaining large
square would give a first negative Pell solution. Descent, norm exclusion
and the linked odd coefficients constrain that solution.

The finite products for indices 5, 6 and 7 are the classical factorizations
tabulated by E. W. Weisstein, Fermat Number, MathWorld, equations 12 to 14.
The products and the associated primes are checked here in the kernel.
-/

/-- Nonvanishing of the first half harmonic sum in the high order range. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 2^22 < p → 8 ≤ k →
    orderOf (2:ZMod p) = 2^(k+1) → p^3 ≤ 2^(2^k) →
    (∑ i ∈ Finset.range (p/2), ((i:ZMod p)+1)⁻¹) ≠ 0

/-- A bound on the denominator of a fundamental negative Pell solution
with a dyadic numerator and the indicated odd multipliers. -/
def H2 : Prop :=
  ∀ k t a v : ℕ, 8 ≤ k → k ≤ t → 2*(t+3) ≤ 2^k →
    Odd a → Odd v → 17 ≤ a → (∀ c : ℕ, a ≠ 1+6*c^2) →
    a+v ≡ 6*2^t [MOD 8*2^t] →
    let D := 1+2^(t+3)*a
    let y := 1+2^(t+2)*v
    let x := 2^(2^(k-1))
    2^26 < D → D % 3 = 2 → Squarefree D → y.Prime →
    x^2+1 = D*y^2 →
    (∀ u w : ℕ, 0 < u → 0 < w → u < x → ¬ ((u:ℤ)^2-D*w^2 ∣ 2*(u:ℤ))) →
    y ≤ D

variable {D u v x y k m n p a b : ℕ}

/-- Check the binary evaluation used in the finite Lucas certificates. -/
lemma residue_digits (a p n w : ℕ) (h : n < 2^w) :
    (↑((List.range w).foldr (fun i z => z^2 * a^((n/2^i)%2) % p) 1) : ZMod p) =
      (a : ZMod p)^n := by
  induction w generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [show n=0 by omega]
  | succ w ih =>
    have h' : n/2 < 2^w := by rw [pow_succ] at h; omega
    rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map,ZMod.natCast_mod]
    simp only [← Nat.div_div_eq_div_mul, pow_succ' (2:ℕ), pow_zero, Nat.div_one]
    push_cast
    rw [ih _ h',← pow_mul,← pow_add,show n/2*2+n%2=n by omega]

lemma residue_test (a p n w : ℕ) (h : n < 2^w) :
    (a : ZMod p)^n = 1 ↔
    ((List.range w).foldr (fun i z => z^2 * a^((n/2^i)%2) % p) 1) % p = 1 % p := by
  rw [← residue_digits a p n w h, ← Nat.cast_one (R := ZMod p)]
  exact ZMod.natCast_eq_natCast_iff _ _ _

lemma prime_in_list {q : ℕ} (l : List (ℕ × ℕ)) (hq : q.Prime)
    (h : q ∣ (l.map (fun t => t.1^t.2)).prod) :
    ∃ t ∈ l, q ∣ t.1 := by
  induction l with
  | nil => simp at h; exact (hq.ne_one h).elim
  | cons t l ih =>
    rw [List.map_cons,List.prod_cons,hq.dvd_mul] at h
    rcases h with d|d
    · exact ⟨t,List.mem_cons_self,hq.dvd_of_dvd_pow d⟩
    obtain ⟨x,hx,dx⟩ := ih d
    exact ⟨x,List.mem_cons_of_mem _ hx,dx⟩

lemma check_lucas (p a w : ℕ) (l : List (ℕ × ℕ))
    (fac : (l.map (fun t => t.1^t.2)).prod = p-1)
    (hs : ∀ t ∈ l, t.1.Prime) (lt : p-1 < 2^w)
    (eq : ((List.range w).foldr (fun i z => z^2 * a^(((p-1)/2^i)%2) % p) 1) % p = 1 % p)
    (ne : l.all (fun t => ((List.range w).foldr
        (fun i z => z^2 * a^(((p-1)/t.1/2^i)%2) % p) 1) % p != 1 % p) = true) :
    p.Prime := by
  apply lucas_primality p (a:ZMod p) ((residue_test _ _ _ _ lt).mpr eq)
  intro q hq d
  rw [← fac] at d
  obtain ⟨t,mt,dt⟩ := prime_in_list l hq d
  rw [(Nat.prime_dvd_prime_iff_eq hq (hs t mt)).mp dt, ne_eq,
    residue_test a p _ w ((Nat.div_le_self _ _).trans_lt lt)]
  simpa only [bne_iff_ne] using List.all_eq_true.mp ne t mt

lemma prime65537 : Nat.Prime 65537 := by
  apply check_lucas 65537 3 17 [(2,16)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact (show Nat.Prime 2 by norm_num)

lemma prime17449 : Nat.Prime 17449 := by
  apply check_lucas 17449 14 15 [(2,3), (3,1), (727,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 727 by norm_num)

lemma prime6700417 : Nat.Prime 6700417 := by
  apply check_lucas 6700417 5 23 [(2,7), (3,1), (17449,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact prime17449

lemma prime274177 : Nat.Prime 274177 := by
  apply check_lucas 274177 5 19 [(2,8), (3,2), (7,1), (17,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 7 by norm_num)
  · exact (show Nat.Prime 17 by norm_num)

lemma prime16657 : Nat.Prime 16657 := by
  apply check_lucas 16657 5 15 [(2,4), (3,1), (347,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 347 by norm_num)

lemma prime166571 : Nat.Prime 166571 := by
  apply check_lucas 166571 2 18 [(2,1), (5,1), (16657,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 5 by norm_num)
  · exact prime16657

lemma prime2998279 : Nat.Prime 2998279 := by
  apply check_lucas 2998279 3 22 [(2,1), (3,2), (166571,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact prime166571

lemma prime67280421310721 : Nat.Prime 67280421310721 := by
  apply check_lucas 67280421310721 3 46 [(2,8), (5,1), (47,1), (373,1), (2998279,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 5 by norm_num)
  · exact (show Nat.Prime 47 by norm_num)
  · exact (show Nat.Prime 373 by norm_num)
  · exact prime2998279

lemma prime52673 : Nat.Prime 52673 := by
  apply check_lucas 52673 3 16 [(2,6), (823,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 823 by norm_num)

lemma prime1896229 : Nat.Prime 1896229 := by
  apply check_lucas 1896229 2 21 [(2,2), (3,2), (52673,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact prime52673

lemma prime18533742247 : Nat.Prime 18533742247 := by
  apply check_lucas 18533742247 6 35 [(2,1), (3,3), (181,1), (1896229,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 181 by norm_num)
  · exact prime1896229

lemma prime116503103764643 : Nat.Prime 116503103764643 := by
  apply check_lucas 116503103764643 2 47 [(2,1), (7,1), (449,1), (18533742247,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 7 by norm_num)
  · exact (show Nat.Prime 449 by norm_num)
  · exact prime18533742247

lemma prime59649589127497217 : Nat.Prime 59649589127497217 := by
  apply check_lucas 59649589127497217 3 56 [(2,9), (116503103764643,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact prime116503103764643

lemma prime12497 : Nat.Prime 12497 := by
  apply check_lucas 12497 3 14 [(2,4), (11,1), (71,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 11 by norm_num)
  · exact (show Nat.Prime 71 by norm_num)

lemma prime2203 : Nat.Prime 2203 := by
  apply check_lucas 2203 5 12 [(2,1), (3,1), (367,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 367 by norm_num)

lemma prime1783 : Nat.Prime 1783 := by
  apply check_lucas 1783 10 11 [(2,1), (3,4), (11,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 11 by norm_num)

lemma prime6939437 : Nat.Prime 6939437 := by
  apply check_lucas 6939437 2 23 [(2,2), (7,1), (139,1), (1783,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 7 by norm_num)
  · exact (show Nat.Prime 139 by norm_num)
  · exact prime1783

lemma prime55515497 : Nat.Prime 55515497 := by
  apply check_lucas 55515497 3 26 [(2,3), (6939437,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact prime6939437

lemma prime733803839347 : Nat.Prime 733803839347 := by
  apply check_lucas 733803839347 2 40 [(2,1), (3,1), (2203,1), (55515497,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact prime2203
  · exact prime55515497

lemma prime5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply check_lucas 5704689200685129054721 21 73 [(2,9), (3,5), (5,1), (12497,1), (733803839347,1)] (by decide +kernel) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact (show Nat.Prime 2 by norm_num)
  · exact (show Nat.Prime 3 by norm_num)
  · exact (show Nat.Prime 5 by norm_num)
  · exact prime12497
  · exact prime733803839347

lemma squarefree_pair (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) : Squarefree (a*b) :=
  (Nat.squarefree_mul ((Nat.coprime_primes ha hb).mpr hne)).mpr
    ⟨(Nat.prime_iff.mp ha).squarefree,(Nat.prime_iff.mp hb).squarefree⟩

/-- The first eight Fermat numbers, including the three composite cases. -/
lemma initial_segment (hk : k < 8) : Squarefree k.fermatNumber := by
  interval_cases k
  · exact (Nat.prime_iff.mp (show Nat.Prime 3 by norm_num)).squarefree
  · exact (Nat.prime_iff.mp (show Nat.Prime 5 by norm_num)).squarefree
  · exact (Nat.prime_iff.mp (show Nat.Prime 17 by norm_num)).squarefree
  · exact (Nat.prime_iff.mp (show Nat.Prime 257 by norm_num)).squarefree
  · exact (Nat.prime_iff.mp prime65537).squarefree
  · rw [show Nat.fermatNumber 5 = 641*6700417 by decide +kernel]
    exact squarefree_pair (by norm_num) prime6700417 (by decide)
  · rw [show Nat.fermatNumber 6 = 274177*67280421310721 by decide +kernel]
    exact squarefree_pair prime274177 prime67280421310721 (by decide)
  · rw [show Nat.fermatNumber 7 = 59649589127497217*5704689200685129054721 by decide +kernel]
    exact squarefree_pair prime59649589127497217 prime5704689200685129054721 (by decide)
lemma two_below (hp : p.Prime) (h : p ∣ Nat.fermatNumber k) : 2 < p := by
  have u := hp.two_le
  by_contra! hi
  rw [show p = 2 by omega] at h
  obtain ⟨t,ht⟩ := Nat.odd_fermatNumber k
  omega

lemma fermat_residue (h : p ∣ Nat.fermatNumber k) :
    (2 : ZMod p)^(2^k) = -1 := by
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr h
  unfold Nat.fermatNumber at v
  push_cast at v
  exact eq_neg_of_add_eq_zero_left v

lemma fourth_root {R : Type*} [CommRing R] (w : R) (h : w^4 = -1) :
    (w-w^3)^2 = 2 := by
  linear_combination (w^2-2) * h

/-- All prime divisors of the Fermat number at index k≥2 are 1 mod 2^(k+2).
A fourth root w of −1 gives the square root w−w³ of 2. -/
lemma prime_form (hk : 2 ≤ k) (hp : p.Prime) (h : p ∣ Nat.fermatNumber k) :
    p ≡ 1 [MOD 2^(k+2)] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨two_below hp h⟩
  have e := fermat_residue h
  let w := (2:ZMod p)^(2^(k-2))
  have w4 : w^4 = -1 := by
    unfold w
    rw [← pow_mul, show (4:ℕ) = 2^2 by decide,← pow_add,Nat.sub_add_cancel hk]
    exact e
  let z := w-w^3
  have z2 : z^2 = 2 := fourth_root w w4
  have z1 : z^(2^(k+1)) = -1 := by rw [pow_succ',pow_mul,z2,e]
  have z0 : z^(2^(k+1+1)) = 1 := by rw [pow_succ (2:ℕ) (k+1),pow_mul,z1]; norm_num
  have nz : z ≠ 0 := by
    intro n
    rw [n,zero_pow (by positivity : (2:ℕ)^(k+1+1) ≠ 0)] at z0
    exact zero_ne_one z0
  have ord : orderOf z = 2^(k+1+1) :=
    orderOf_eq_prime_pow (by rw [z1]; exact ZMod.neg_one_ne_one) z0
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at d
  exact ((Nat.modEq_iff_dvd' hp.pos).mpr d).symm

lemma divisor_form (hk : 2 ≤ k) (h : a ∣ Nat.fermatNumber k) :
    a ≡ 1 [MOD 2^(k+2)] := by
  induction a using Nat.recOnMul with
  | zero =>
    rw [zero_dvd_iff] at h
    have := Nat.three_le_fermatNumber k
    omega
  | one => exact Nat.ModEq.refl _
  | prime p hp => exact prime_form hk hp h
  | mul u v ih iu =>
    have e := (ih (dvd_trans (dvd_mul_right u v) h)).mul (iu (dvd_trans (dvd_mul_left v u) h))
    simpa using e

lemma one_repr {M : ℕ} (ha : 1 ≤ a) (h : a ≡ 1 [MOD M]) :
    ∃ t, a = 1 + M*t := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' ha).mp h.symm
  exact ⟨t, by omega⟩

lemma lifted_square (hy : 1 ≤ y) (h : y ≡ 1 [MOD 2^(k+2)]) :
    y^2 ≡ 1 [MOD 2^(k+3)] := by
  obtain ⟨t,rfl⟩ := one_repr hy h
  apply Nat.ModEq.symm
  rw [show k+3=k+2+1 by rfl,pow_succ (2:ℕ) (k+2), Nat.modEq_iff_dvd' (by nlinarith)]
  refine ⟨t*(2^(k+1)*t+1),?_⟩
  rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
  ring

lemma exp_large (hk : 3 ≤ k) : k+3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

lemma cofactor_form (hk : 3 ≤ k) (eq : Nat.fermatNumber k = D*y^2) :
    D ≡ 1 [MOD 2^(k+3)] := by
  have pf := Nat.three_le_fermatNumber k
  have pos : 1 ≤ y := by
    by_contra! a
    rw [show y=0 by omega] at eq
    norm_num at eq
    omega
  have yy := divisor_form (show 2 ≤ k by omega)
    (show y ∣ Nat.fermatNumber k by rw [eq,sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have e := (Nat.ModEq.refl D).mul (lifted_square pos yy)
  rw [mul_one,← eq] at e
  apply e.symm.trans
  unfold Nat.fermatNumber
  have u : 2^k ≥ k+3 := exp_large hk
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 u)).add_right 1

lemma cofactor_mod_three (hk : 1 ≤ k) (eq : Nat.fermatNumber k = D*y^2) :
    D % 3 = 2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h : (2:ℕ)^(2^(r+1)) ≡ 1 [MOD 3] := by
    rw [pow_succ' (2:ℕ) r, pow_mul]
    simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (2^r)
  have e : D*y^2 ≡ 2 [MOD 3] := by
    rw [← eq]
    exact h.add_right 1
  change D*y^2 % 3 = 2 at e
  rw [Nat.mul_mod,sq,Nat.mul_mod y] at e
  have r₁ : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  have r₂ : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases r₁ with u|u|u <;> rcases r₂ with v|v|v <;> simp_all

lemma three_constraint (hp : p.Prime) (ho : Odd p) (h : p ∣ 3*a^2+1) :
    p ≡ 1 [MOD 3] := by
  have : Fact p.Prime := ⟨hp⟩
  have gt : 2 < p := by obtain ⟨t,ht⟩ := ho; have := hp.two_le; omega
  have nz : (2 : ZMod p) ≠ 0 := by
    intro eq
    have d : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num; exact eq)
    exact gt.not_ge (Nat.le_of_dvd (by decide) d)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  let r : ZMod p := (3*a-1)/2
  have rt : r^2 + r + 1 = 0 := by
    unfold r
    field_simp
    linear_combination 3 * hz
  have ne : r ≠ 1 := by
    intro hr
    rw [hr] at rt
    have z : (3:ZMod p) = 0 := by linear_combination rt
    rw [z, zero_mul, zero_add] at hz
    exact one_ne_zero hz
  have rb : r^3 = 1 := by linear_combination (r-1)*rt
  have rn : r ≠ 0 := by intro h; rw [h] at rb; norm_num at rb
  have ord : orderOf r = 3^(0+1) := orderOf_eq_prime_pow (by simpa using ne) rb
  have d := ZMod.orderOf_dvd_card_sub_one rn
  rw [ord] at d
  exact ((Nat.modEq_iff_dvd' hp.pos).mpr d).symm

lemma odd_norm_three (ho : Odd n) (h : n ∣ 3*a^2+1) :
    n ≡ 1 [MOD 3] := by
  induction n using Nat.recOnMul with
  | zero => simp at ho
  | one => exact Nat.ModEq.refl _
  | prime p hp => exact three_constraint hp ho h
  | mul u v ih jh =>
    obtain ⟨ou,ov⟩ := Nat.odd_mul.mp ho
    have e := (ih ou (dvd_trans (dvd_mul_right u v) h)).mul
      (jh ov (dvd_trans (dvd_mul_left v u) h))
    simpa using e

lemma earlier_neg (n : ℕ) :
    (2 : ZMod n.fermatNumber)^(2^n) = -1 :=
  fermat_residue (dvd_refl _)

lemma earlier_two (lt : n < k) :
    ((k.fermatNumber:ℕ) : ZMod n.fermatNumber) = 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lt
  have e := earlier_neg n
  change (↑(2^(2^(n+1+t))+1 : ℕ) : ZMod n.fermatNumber) = 2
  push_cast
  rw [pow_add (2:ℕ) (n+1) t,pow_mul,pow_succ (2:ℕ) n,pow_mul,e]
  norm_num

lemma earlier_index (hb : 0 < b) (lt : b < 2^k) :
    ∃ j < k, (2:ZMod j.fermatNumber)^b = -1 := by
  obtain ⟨j,w,hw,e⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have p : 1 ≤ w := by obtain ⟨s,hs⟩ := hw; omega
  have jl : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (lt_of_le_of_lt (show 2^j ≤ b by rw [e]; exact Nat.le_mul_of_pos_right _ p) lt)
  refine ⟨j,jl,?_⟩
  rw [e,pow_mul,earlier_neg,hw.neg_pow,one_pow]

lemma not_one_three (j : ℕ) : ¬ j.fermatNumber ≡ 1 [MOD 3] := by
  cases j with
  | zero => decide
  | succ j =>
    have e := cofactor_mod_three (k := j+1) (D := (j+1).fermatNumber) (y := 1)
      (Nat.succ_pos _) (by simp)
    change ¬ (j+1).fermatNumber % 3 = 1
    omega

/-- A lower-index Fermat number witnesses the obstruction for every
cofactor whose binary multiplier is one plus six times a square. -/
lemma earlier_obstruction (hb : 0 < b) (lt : b < 2^k)
    (eq : k.fermatNumber = (1+(1+6*a^2)*2^b)*y^2) : False := by
  obtain ⟨j,jk,neg⟩ := earlier_index hb lt
  have e := earlier_two jk
  rw [eq] at e
  push_cast at e
  rw [neg] at e
  have v : j.fermatNumber ∣ 2 * (3*(a*y)^2+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -e
  have d := (Nat.coprime_two_right.mpr (Nat.odd_fermatNumber j)).dvd_of_dvd_mul_left v
  exact not_one_three j (odd_norm_three (Nat.odd_fermatNumber j) d)

/-- A necessary quadratic residue condition at every earlier Fermat prime. -/
lemma cofactor_filter {q : ℕ} (hq : q.Prime) (odd : 2 < q)
    (res : (↑(Nat.fermatNumber k) : ZMod q) = 2)
    (eq : k.fermatNumber = D*y^2) :
    (2*D)^((q-1)/2) ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  let C := (D:ZMod q)
  have h : C * (y:ZMod q)^2 = 2 := by
    rw [eq] at res
    push_cast at res
    exact res
  have nz : (2:ZMod q) ≠ 0 := by
    intro hz
    have dv := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_num; exact hz)
    exact odd.not_ge (Nat.le_of_dvd (by decide) dv)
  have cy : C*(y:ZMod q) ≠ 0 := by
    intro z
    rw [sq,← mul_assoc,z,zero_mul] at h
    exact nz h.symm
  have o : 2*((q-1)/2) = q-1 := by obtain ⟨w,hw⟩ := hq.odd_of_ne_two (by omega); omega
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have e : (2:ZMod q)*C = (C*y)^2 := by linear_combination -C*h
  change ((2:ZMod q)*C)^((q-1)/2) = 1
  rw [e,← pow_mul,o,ZMod.pow_card_sub_one_eq_one cy]

lemma coefficient_filter {q : ℕ} (hq : q.Prime) (odd : 2 < q) (per : (2:ℕ)^16 ≡ 1 [MOD q])
    (res : (↑(Nat.fermatNumber k) : ZMod q) = 2)
    (eq : k.fermatNumber = (1+a*2^b)*y^2) :
    (2*(1+a*2^(b%16)))^((q-1)/2) ≡ 1 [MOD q] := by
  have t : (2:ZMod q)^(b%16) = 2^b := by
    have u := (ZMod.natCast_eq_natCast_iff _ _ _).mpr per
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at u
    calc
      _ = (2:ZMod q)^(b%16+16*(b/16)) := by rw [pow_add,pow_mul,u,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have eqv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (cofactor_filter hq odd res eq)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast at eqv ⊢
  rw [t]
  exact eqv

lemma tiny_coeff :
    ∀ r : Fin 16, ∀ a : Fin 17, a.val % 2 = 1 →
      (2*(1+a.val*2^r.val))^1 ≡ 1 [MOD 3] →
      (2*(1+a.val*2^r.val))^2 ≡ 1 [MOD 5] →
      (2*(1+a.val*2^r.val))^8 ≡ 1 [MOD 17] →
      (2*(1+a.val*2^r.val))^128 ≡ 1 [MOD 257] →
      a.val = 1 ∨ a.val = 7 := by
  decide +kernel

lemma coeff_lower (hk : 4 ≤ k) (hb : 0 < b) (lt : b < 2^k) (ha : Odd a)
    (eq : k.fermatNumber = (1+a*2^b)*y^2) : 17 ≤ a := by
  by_contra! low
  have h (j) (hj : j < k) (hp : j.fermatNumber.Prime) (per : (2:ℕ)^16 ≡ 1 [MOD j.fermatNumber]) :=
    coefficient_filter hp (Nat.three_le_fermatNumber j) per (earlier_two hj) eq
  have u := tiny_coeff ⟨b%16,by omega⟩ ⟨a,low⟩ (Nat.odd_iff.mp ha)
    (h 0 (by omega) (by decide) (by decide)) (h 1 (by omega) (by decide) (by decide))
    (h 2 (by omega) (by decide) (by decide)) (h 3 (by omega) (show Nat.Prime 257 by norm_num) (by decide +kernel))
  change a=1 ∨ a=7 at u
  rcases u with rfl | rfl
  · exact earlier_obstruction (a := 0) hb lt eq
  · exact earlier_obstruction (a := 1) hb lt eq

lemma residue_iterate (p k : ℕ) :
    ((List.range k).foldr (fun _ z => z^2 % p) 2 + 1) % p = Nat.fermatNumber k % p := by
  have h (i : ℕ) : (List.range i).foldr (fun _ z => z^2 % p) 2 ≡ 2^(2^i) [MOD p] := by
    induction i with
    | zero => simp; exact Nat.ModEq.refl _
    | succ i ih =>
      rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map,pow_succ (2:ℕ) i,pow_mul]
      exact (Nat.mod_mod _ _).trans (ih.pow 2)
  exact (h k).add_right 1


set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 3000000 in
lemma small_cofactor_test :
    ∀ i : Fin 15, ∀ u : Fin (2^(8-i.val)), ∀ r : Fin 128,
      let a := u.val*128+r.val
      let D := 1+2^(i.val+11)*a
      0 < a → a < 2^(15-i.val) → D%3 = 2 →
        ((List.range (i.val+8)).foldr (fun _ z => z^2 % D) 2 + 1) % D = 0 →
        (2*D)^2 % 5 = 1 → (2*D)^8 % 17 = 1 → (2*D)^128 % 257 ≠ 1 := by
  intro i
  fin_cases i <;> decide +kernel

lemma cofactor_floor (hk : 8 ≤ k) (eq : k.fermatNumber = D*y^2) : 2^26 < D := by
  by_contra! hi
  have c := cofactor_mod_three (by omega) eq
  have pos : 1 < D := by omega
  obtain ⟨a,ea⟩ := one_repr pos.le (cofactor_form (by omega) eq)
  have ap : 0 < a := by
    by_contra! z
    rw [show a=0 by omega,mul_zero,add_zero] at ea
    omega
  have le : 2^(k+3) < (2:ℕ)^26 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ap) (by omega)
  have kl := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp le
  let i := k-8
  have r : i < 15 := by unfold i; omega
  have al : a < 2^(15-i) := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^(k+3))).mp
    rw [← pow_add,show k+3+(15-i) = 26 by unfold i; omega]
    omega
  have au : a/128 < 2^(8-i) := by
    have up : 2^(15-i) ≤ (2:ℕ)^(8-i)*128 := by
      rw [show (128:ℕ)=2^7 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have bad := small_cofactor_test ⟨i,r⟩ ⟨a/128,au⟩ ⟨a%128,by omega⟩
  dsimp only at bad
  rw [show a/128*128+a%128=a by omega,show i+11=k+3 by unfold i; omega,
      show i+8=k by unfold i; omega,← ea,residue_iterate] at bad
  have q (j : ℕ) (hj : j < k) (hp : j.fermatNumber.Prime) :=
    cofactor_filter hp (Nat.three_le_fermatNumber j) (earlier_two hj) eq
  exact bad ap al c (Nat.mod_eq_zero_of_dvd (show D ∣ k.fermatNumber from ⟨y^2,eq⟩))
    (q 1 (by omega) (by decide)) (q 2 (by omega) (by decide))
    (q 3 (by omega) (show Nat.Prime 257 by norm_num))
set_option maxHeartbeats 1600000 in
lemma finite_residues :
    ∀ i : Fin 12, ∀ u : Fin (2^(7-i.val)), ∀ r : Fin 32,
      let a := u.val*32+r.val
      let p := 1+2^(i.val+10)*a
      0 < a → a < 2^(12-i.val) →
        ((List.range (i.val+8)).foldr (fun _ z => z^2 % (p^2)) 2 + 1) % (p^2) ≠ 0 := by
  decide +kernel

/-- An all-index lower bound on repeated primes, above the initial segment. -/
lemma height_floor (hk : 8 ≤ k) (hp : p.Prime) (h : p^2 ∣ k.fermatNumber) :
    2^22 < p := by
  by_contra! hi
  have d := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h
  obtain ⟨a,eq⟩ := one_repr hp.pos (prime_form (by omega) hp d)
  have pos := hp.one_lt
  have ap : 0 < a := by
    by_contra! z
    rw [show a=0 by omega,mul_zero,add_zero] at eq
    omega
  have le : 2^(k+2) < (2:ℕ)^22 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ap) (by omega)
  have kl := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp le
  let i := k-8
  have r : i < 12 := by unfold i; omega
  have al : a < 2^(12-i) := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^(k+2))).mp
    rw [← pow_add,show k+2+(12-i) = 22 by unfold i; omega]
    omega
  have au : a/32 < 2^(7-i) := by
    have up : 2^(12-i) ≤ (2:ℕ)^(7-i)*32 := by
      rw [show (32:ℕ)=2^5 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have bad := finite_residues ⟨i,r⟩ ⟨a/32,au⟩ ⟨a%32,by omega⟩
  dsimp only at bad
  rw [show a/32*32+a%32=a by omega,show i+10=k+2 by unfold i; omega,
      show i+8=k by unfold i; omega,← eq,residue_iterate] at bad
  exact bad ap al (Nat.mod_eq_zero_of_dvd h)

lemma multiplier_pair {B : ℕ} (pos : 0 < B) (hv : Odd v)
    (h : (1+8*B*a)*(1+4*B*v)^2 ≡ 1 [MOD (8*B)*(8*B)]) :
    ∃ j : ℕ, a+v=6*B+(8*B)*j := by
  rw [show (1+8*B*a)*(1+4*B*v)^2 =
    (8*B)*(8*B)*(a*(v+2*B*v^2)) + (1+8*B*(a+v+2*B*v^2)) by ring] at h
  have h₁ := (Nat.ModEq.modulus_mul_add.symm.trans h)
  have h₂ : 1+8*B*(a+v+2*B*v^2) ≡ 1+8*B*0 [MOD 8*B*(8*B)] := by
    simpa only [mul_zero,add_zero] using h₁
  have h₃ := Nat.ModEq.mul_left_cancel' (show 8*B ≠ 0 by positivity)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) h₂)
  have e : v^2 ≡ 1 [MOD 4] := by
    obtain ⟨z,rfl⟩ := hv
    rw [show (2*z+1)^2=4*(z*(z+1))+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have t := e.mul_left' (2*B)
  rw [show 2*B*4=8*B by ring,mul_one] at t
  have s : a+v+2*B ≡ 6*B+2*B [MOD 8*B] := by
    rw [show 6*B+2*B=8*B by ring]
    exact (t.symm.add_left (a+v)).trans (h₃.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)
  have r := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) s
  have lo : 6*B ≤ a+v := by
    by_contra! h
    exact h.ne (r.eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' lo).mp r.symm
  exact ⟨j,by omega⟩

lemma bit_spacing {t : ℕ} (hd : 1 < D) (ybig : 2^(t+2) < y)
    (eq : k.fermatNumber = D*y^2) : 2*(t+3) ≤ 2^k := by
  unfold Nat.fermatNumber at eq
  have l : 2^((t+2)*2+1) < 2^(2^k) := by
    rw [pow_succ, pow_mul]
    have z : 2*y^2 ≤ D*y^2 := Nat.mul_le_mul_right _ hd
    have := Nat.pow_lt_pow_left ybig (by decide : 2 ≠ 0)
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp l
  omega

lemma extended_form {t : ℕ} (hi : t+3 ≤ 2^k)
    (eq : k.fermatNumber = D*(1+2^(t+2)*v)^2) :
    ∃ a, D=1+2^(t+3)*a := by
  have form : 1+2^(t+2)*v ≡ 1 [MOD 2^(t+2)] := by
    rw [add_comm 1]; exact Nat.ModEq.modulus_mul_add
  have h := (Nat.ModEq.refl D).mul (lifted_square (by omega) form)
  rw [mul_one,← eq] at h
  have hc : k.fermatNumber ≡ 1 [MOD 2^(t+3)] := by
    simpa only [Nat.fermatNumber,zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 hi)).add_right 1
  have dg : 0 < D := by
    by_contra! z
    rw [show D=0 by omega,zero_mul] at eq
    have := Nat.three_le_fermatNumber k
    omega
  exact one_repr dg (h.symm.trans hc)

/-- The odd parts of D−1 and y−1 have linked binary expansions. -/
lemma linked_coefficients (hk : 4 ≤ k) (hy : 1 < y) (eq : k.fermatNumber = D*y^2) :
    ∃ t a v j : ℕ, k ≤ t ∧ 2*(t+3) ≤ 2^k ∧ Odd a ∧ Odd v ∧
      17 ≤ a ∧ (∀ c : ℕ, a ≠ 1+6*c^2) ∧ D = 1+2^(t+3)*a ∧ y = 1+2^(t+2)*v ∧
      a+v = 6*2^t + 8*2^t*j := by
  have hd : 1 < D := by have := cofactor_mod_three (by omega) eq; omega
  have dy : y ∣ k.fermatNumber := by
    rw [eq,sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨z,ez⟩ := one_repr hy.le (divisor_form (by omega) dy)
  have pz : 0 < z := by
    by_contra! zl
    rw [show z=0 by omega,mul_zero,add_zero] at ez
    omega
  obtain ⟨r,v,hv,ev⟩ := Nat.exists_eq_two_pow_mul_odd pz.ne'
  let t := k+r
  have ey : y = 1+2^(t+2)*v := by
    rw [ez,ev,show t+2=k+2+r by unfold t; omega,pow_add (2:ℕ) (k+2) r,mul_assoc]
  have big : 2^(t+2) < y := by
    have pv : 0 < v := by obtain ⟨s,es⟩ := hv; omega
    have := Nat.le_mul_of_pos_right (2^(t+2)) pv
    omega
  have hi := bit_spacing hd big eq
  obtain ⟨a,ea⟩ := extended_form (by omega : t+3 ≤ 2^k) (ey ▸ eq : k.fermatNumber = D*(1+2^(t+2)*v)^2)
  have fe : (1+8*2^t*a)*(1+4*2^t*v)^2 ≡ 1 [MOD 8*2^t*(8*2^t)] := by
    rw [show 8*2^t=2^(t+3) by rw [pow_add]; ring,show 4*2^t=2^(t+2) by rw [pow_add]; ring,
        ← ey,← ea,← eq,← sq,← pow_mul,mul_comm (t+3)]
    simpa only [Nat.fermatNumber,zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 hi)).add_right 1
  obtain ⟨j,ej⟩ := multiplier_pair (by positivity) hv fe
  have oa : Odd a := by
    obtain ⟨s,es⟩ := hv
    rw [mul_assoc] at ej
    rw [Nat.odd_iff]
    omega
  have e : k.fermatNumber=(1+a*2^(t+3))*y^2 := by rw [mul_comm a,← ea,eq]
  have u : t+3 < 2^k := by omega
  refine ⟨t,a,v,j,by unfold t; omega,hi,oa,hv,coeff_lower hk (by omega) u oa e,?_,ea,ey,ej⟩
  intro c hc
  rw [hc] at e
  exact earlier_obstruction (by omega) u e
/-- Multiplication by the inverse square of a smaller negative Pell unit
strictly decreases the absolute value of the first coordinate. -/
lemma contract {u x z : ℤ} (hu : 0 < u) (h : u < x) (hz : 0 ≤ z)
    (e : z^2 = (u^2+1)*(x^2+1)) : |(2*u^2+1)*x-2*u*z| < x := by
  have h₁ : u*x < z := by
    by_contra! ge
    have l := pow_le_pow_left₀ hz ge 2
    nlinarith [sq_nonneg x,sq_nonneg u]
  have xp := hu.trans h
  have h₂ : u*z < (u^2+1)*x := by
    by_contra! ge
    have l := pow_le_pow_left₀ (show 0 ≤ (u^2+1)*x by positivity) ge 2
    have v : u^2 < x^2 := by nlinarith
    have w := mul_pos (show 0 < u^2+1 by positivity) (sub_pos.mpr v)
    linarith only [w,l,congrArg (fun t => u^2*t) e]
  exact abs_lt.mpr ⟨by linarith,by linarith [mul_lt_mul_of_pos_left h₁ hu]⟩

lemma norm_action {D u v x y : ℤ} (hu : u^2+1=D*v^2) (hx : x^2+1=D*y^2) :
    ((2*u^2+1)*x-2*u*(D*v*y))^2 + 1 = D*((2*u^2+1)*y-2*u*v*x)^2 := by
  have e : (2*u^2+1)^2 - D*(2*u*v)^2 = 1 := by
    linear_combination 4*u^2 * hu
  have z : x^2-D*y^2 = -1 := by linarith
  have t := congrArg (fun q => q * (x^2-D*y^2)) e
  linarith only [t,z]

lemma descent (hu : 0 < u) (huv : u^2+1=D*v^2) (hxy : x^2+1=D*y^2)
    (h : u < x) :
    ∃ a b : ℕ, a^2+1=D*b^2 ∧ a < x ∧ (u ∣ a ↔ u ∣ x) ∧ (2*u ∣ a ↔ 2*u ∣ x) := by
  have h₁ : (u:ℤ)^2+1=(D:ℤ)*v^2 := by exact_mod_cast huv
  have h₂ : (x:ℤ)^2+1=(D:ℤ)*y^2 := by exact_mod_cast hxy
  let z : ℤ := D*v*y
  have e : z^2 = ((u:ℤ)^2+1)*((x:ℤ)^2+1) := by rw [h₁,h₂]; unfold z; ring
  let a : ℤ := (2*(u:ℤ)^2+1)*x-2*u*z
  let b : ℤ := (2*(u:ℤ)^2+1)*y-2*u*v*x
  have eq : a^2+1=(D:ℤ)*b^2 := norm_action h₁ h₂
  have small : |a| < (x:ℤ) :=
    contract (by exact_mod_cast hu) (by exact_mod_cast h) (by unfold z; positivity) e
  have dv : ((2*u:ℕ):ℤ) ∣ a - x := by
    refine ⟨(u:ℤ)*x-z,?_⟩
    unfold a
    push_cast
    ring
  have eqd (m : ℕ) (hm : m ∣ 2*u) : m ∣ a.natAbs ↔ m ∣ x := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs,← Int.natCast_dvd_natCast]
    have aux : (m:ℤ) ∣ a-x := dvd_trans (Int.natCast_dvd_natCast.mpr hm) dv
    exact ⟨fun t => by simpa using dvd_sub t aux,fun t => by simpa using dvd_add aux t⟩
  refine ⟨a.natAbs,b.natAbs,?_,?_,eqd u (dvd_mul_left _ _),eqd _ (dvd_refl _)⟩
  · rw [← Int.natAbs_sq a,← Int.natAbs_sq b] at eq
    exact_mod_cast eq
  · rw [← Int.natCast_natAbs] at small
    exact_mod_cast small

lemma x_pos (hd : 1 < D) (eq : x^2+1=D*y^2) : 0 < x := by
  by_contra! h
  have zero : x = 0 := by omega
  rw [zero] at eq
  norm_num at eq
  have dv : D ∣ 1 := ⟨y^2,eq⟩
  have := Nat.eq_one_of_dvd_one dv
  omega

lemma primitive_div (hd : 1 < D) (uv : u^2+1=D*v^2)
    (least : ∀ a b : ℕ, a^2+1=D*b^2 → u ≤ a)
    (xy : x^2+1=D*y^2) : u ∣ x ∧ ¬ 2*u ∣ x := by
  have hu := x_pos hd uv
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rcases (least x y xy).eq_or_lt with e|l
    · subst x
      refine ⟨dvd_refl _,fun h => ?_⟩
      have := Nat.le_of_dvd hu h
      omega
    obtain ⟨a,b,ab,lt,eq₁,eq₂⟩ := descent hu uv xy l
    rw [← eq₁,← eq₂]
    exact ih a lt ab

/-- A power-of-two first coordinate forces minimality among all solutions. -/
lemma primitive_pow (hd : 1 < D) (xy : (2^k)^2+1=D*y^2)
    (ab : a^2+1=D*b^2) : 2^k ≤ a := by
  classical
  have H : ∃ z : ℕ, ∃ w : ℕ, z^2+1=D*w^2 := ⟨2^k,y,xy⟩
  obtain ⟨v,hv⟩ := Nat.find_spec H
  have u (z w : ℕ) (e : z^2+1=D*w^2) : Nat.find H ≤ z := Nat.find_min' H ⟨w,e⟩
  obtain ⟨dvd,nd⟩ := primitive_div hd hv u xy
  obtain ⟨i,le,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  have f : i = k := by
    by_contra! h
    apply nd
    rw [eq, mul_comm,← pow_succ]
    exact Nat.pow_dvd_pow _ (by omega)
  exact (show 2^k = Nat.find H by rw [eq,f]).le.trans (u a b ab)

lemma contract_pos {r x z : ℤ} (hr : 1 < r) (hx : 0 < x) (hz : 0 ≤ z)
    (e : z^2 = (r^2-1)*(x^2+1)) (h : r < 2*x^2+1) :
    |r*x-z| < x := by
  have lo : (r-1)*x < z := by
    by_contra! ge
    have b := pow_le_pow_left₀ hz ge 2
    have u : 0 < (r-1)*(2*x^2+r+1) :=
      mul_pos (by linarith) (by nlinarith)
    linarith only [e,b,u]
  have hi : z < (r+1)*x := by
    by_contra! ge
    have b := pow_le_pow_left₀ (show 0 ≤ (r+1)*x by positivity) ge 2
    have u : 0 < (r+1)*(2*x^2+1-r) :=
      mul_pos (by linarith) (by linarith)
    linarith only [e,b,u]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The square of the least negative unit is the least nontrivial positive unit. -/
lemma positive_bound (hd : 1 < D) (hx : x^2+1 = D*y^2)
    (least : ∀ a b : ℕ, a^2+1=D*b^2 → x ≤ a)
    (h : 1 < a) (eq : a^2=D*b^2+1) : 2*x^2+1 ≤ a := by
  have h₁ : (a:ℤ)^2-1 = (D:ℤ)*b^2 := sub_eq_iff_eq_add.mpr (by exact_mod_cast eq)
  have h₂ : (x:ℤ)^2+1=(D:ℤ)*y^2 := by exact_mod_cast hx
  let z : ℤ := D*b*y
  let r : ℤ := a*x-z
  let s : ℤ := (a:ℤ)*y-b*x
  have e : z^2 = ((a:ℤ)^2-1)*((x:ℤ)^2+1) := by rw [h₁,h₂]; unfold z; ring
  have ep : r^2+1=(D:ℤ)*s^2 := by
    have hstep : (a:ℤ)^2-D*b^2=1 := by linarith
    have hn : (x:ℤ)^2-D*y^2 = -1 := by linarith
    have v := congrArg (fun t => t*((x:ℤ)^2-D*y^2)) hstep
    unfold r s z
    linarith only [v,hn]
  by_contra! hi
  have lt : |r| < (x:ℤ) := contract_pos (by exact_mod_cast h)
    (by exact_mod_cast x_pos hd hx) (by unfold z; positivity) e (by exact_mod_cast hi)
  rw [← Int.natAbs_sq r,← Int.natAbs_sq s] at ep
  rw [← Int.natCast_natAbs] at lt
  exact (least r.natAbs s.natAbs (by exact_mod_cast ep)).not_gt (by exact_mod_cast lt)

/-- A small value of a²−Db² dividing 2a would give a forbidden positive unit. -/
lemma norm_obstruction (hd : 1 < D) (xy : (2^k)^2+1=D*y^2)
    (ha : 0 < a) (hb : 0 < b) (lt : a < 2^k) :
    ¬ ((a:ℤ)^2-D*b^2 ∣ 2*(a:ℤ)) := by
  rintro ⟨t,ht⟩
  let r : ℤ := a*t-1
  let s : ℤ := b*t
  have eq : r^2=(D:ℤ)*s^2+1 := by
    unfold r s
    linear_combination -t * ht
  have nz : t ≠ 0 := by
    intro z
    rw [z,mul_zero] at ht
    have : 0 < 2*(a:ℤ) := by positivity
    omega
  have sp : s^2 > 0 := sq_pos_of_ne_zero (by unfold s; exact mul_ne_zero (by positivity) nz)
  have dp : (0:ℤ) < D := by omega
  have h : 1 < r.natAbs := by
    have v : (1:ℤ) < r^2 := by linarith [mul_pos dp sp]
    rw [← Int.natAbs_sq r] at v
    by_contra! h
    have a : (r.natAbs:ℤ) ≤ 1 := by exact_mod_cast h
    nlinarith [show (0:ℤ) ≤ r.natAbs by positivity]
  have e : r.natAbs^2 = D*s.natAbs^2 + 1 := by
    rw [← Int.natAbs_sq r,← Int.natAbs_sq s] at eq
    exact_mod_cast eq
  have low := positive_bound hd xy (fun _ _ => primitive_pow hd xy) h e
  have up : t.natAbs ≤ 2*a := by
    apply Nat.le_of_dvd (by positivity)
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    push_cast
    exact ⟨(a:ℤ)^2-D*b^2,by rw [mul_comm t]; exact ht⟩
  have u : r.natAbs ≤ a*t.natAbs+1 := by
    have v := Int.natAbs_sub_le ((a:ℤ)*t) 1
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] using v
  nlinarith [Nat.mul_le_mul_left a up,Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)]

open Finset

lemma binomial_pairs (n r : ℕ) :
    ∑ i ∈ range r, (n+1).choose (2*i+2) =
      ∑ i ∈ range (2*r), n.choose (i+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,show 2*(r+1) = 2*r+1+1 by omega,
      sum_range_succ (fun i => n.choose (i+1)),sum_range_succ (fun i => n.choose (i+1)),
      Nat.choose_succ_succ,add_assoc]

lemma even_binomial (op : Odd p) :
    (∑ i ∈ range (p/2), p.choose (2*i+2)) + 1 = 2^(p-1) := by
  obtain ⟨n,rfl⟩ := op
  rw [show (2*n+1)/2 = n by omega,binomial_pairs, Nat.add_sub_cancel]
  simpa [sum_range_succ' (fun i => (2*n).choose i)] using Nat.sum_range_choose (2*n)

lemma inner_dvd (hp : p.Prime) (lo : 0 < a) (hi : a < p) : p ∣ p.choose a :=
  hp.dvd_choose hi (by omega) (le_refl _)

lemma row_sign (hp : p.Prime) (ha : a < p) :
    (((p-1).choose a : ℕ) : ZMod p) = (-1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr (inner_dvd hp (Nat.succ_pos _) ha)
    rw [Nat.choose_succ_right _ _ hp.pos,Nat.cast_add,ih (by omega)] at h
    rw [pow_succ]
    linear_combination h

lemma even_term (hp : p.Prime) (i : ℕ) (hi : 2*i+2 < p) :
    (-2 : ZMod p) * ((p.choose (2*i+2)/p : ℕ) : ZMod p) = ((i:ZMod p)+1)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let u := p.choose (2*i+2)/p
  have z : u*(2*i+2) = (p-1).choose (2*i+1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc,show p*u=p.choose (2*i+2) from Nat.mul_div_cancel' (inner_dvd hp (by omega) hi)]
    have e := Nat.add_one_mul_choose_eq (p-1) (2*i+1)
    rw [Nat.sub_add_cancel hp.pos] at e
    exact e.symm
  have sign := row_sign hp (show 2*i+1 < p by omega)
  rw [← z,pow_succ, pow_mul] at sign
  norm_num at sign
  have nz : (i:ZMod p)+1 ≠ 0 := by
    rw [← Nat.cast_succ,Ne,ZMod.natCast_eq_zero_iff]
    intro d
    have := Nat.le_of_dvd (Nat.succ_pos _) d
    omega
  apply mul_right_cancel₀ nz
  rw [inv_mul_cancel₀ nz]
  change -2*(u:ZMod p)*(i+1)=1
  linear_combination -sign

lemma quotient_sum (hp : p.Prime) (op : Odd p) :
    p * (∑ i ∈ range (p/2), p.choose (2*i+2)/p) + 1 = 2^(p-1) := by
  rw [mul_sum,← even_binomial op]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨t,et⟩ := op
  exact Nat.mul_div_cancel' (inner_dvd hp (by omega) (by have := mem_range.mp hi; omega))

lemma harmonic_zero (hp : p.Prime) (op : Odd p)
    (h : (2:ZMod (p^2))^(p-1) = 1) :
    (∑ i ∈ range (p/2), ((i:ZMod p)+1)⁻¹) = 0 := by
  let S := ∑ i ∈ range (p/2), p.choose (2*i+2)/p
  have e : p*S+1 ≡ 1 [MOD p^2] := by
    rw [show p*S+1=2^(p-1) from quotient_sum hp op]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact h
  have d : p^2 ∣ p*S := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by simpa only [zero_add] using e :
      p*S+1 ≡ 0+1 [MOD p^2]))
  rw [sq] at d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mul_dvd_mul_left hp.pos d)
  calc
    _ = (-2 : ZMod p)*(↑S) := by
      unfold S
      rw [Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      obtain ⟨t,et⟩ := op
      exact (even_term hp i (by omega)).symm
    _ = _ := by rw [z,mul_zero]

lemma repeated_order (hp : p.Prime) (h : p^2 ∣ k.fermatNumber) :
    orderOf (2:ZMod p) = 2^(k+1) ∧ (2:ZMod (p^2))^(p-1)=1 := by
  have d := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨two_below hp d⟩
  have e := fermat_residue d
  have ord : orderOf (2:ZMod p) = 2^(k+1) := by
    apply orderOf_eq_prime_pow
    · rw [e]; exact ZMod.neg_one_ne_one
    · rw [pow_succ (2:ℕ) k,pow_mul,e]
      norm_num
  have nz : (2:ZMod p) ≠ 0 := by
    intro z
    rw [z,zero_pow (by positivity : 2^k ≠ (0:ℕ))] at e
    exact neg_ne_zero.mpr one_ne_zero e.symm
  have od := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at od
  obtain ⟨t,ht⟩ := od
  refine ⟨ord,?_⟩
  rw [ht,pow_mul,pow_succ (2:ℕ) k,pow_mul,fermat_residue h]
  norm_num

lemma harmonic_growth (hh : H1) (hk : 8 ≤ k) (hp : p.Prime)
    (dv : p^2 ∣ k.fermatNumber) : k.fermatNumber ≤ p^3 := by
  obtain ⟨ord,lifted⟩ := repeated_order hp dv
  by_contra! small
  have small' : p^3 ≤ 2^(2^k) := by unfold Nat.fermatNumber at small; omega
  exact hh p k hp (height_floor hk hp dv) hk ord small'
    (harmonic_zero hp (hp.odd_of_ne_two (two_below hp
      (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) dv)).ne') lifted)

/-- The harmonic bound applies also to any repeated prime of the cofactor. -/
lemma cofactor_squarefree (hh : H1) (hk : 8 ≤ k) (hp : p.Prime)
    (eq : k.fermatNumber = D*p^2) : D ≤ p ∧ Squarefree D := by
  have dv : p^2 ∣ k.fermatNumber := by rw [eq]; exact dvd_mul_left _ _
  have h := harmonic_growth hh hk hp dv
  rw [eq,show p^3=p*p^2 by ring] at h
  have dp : D ≤ p := le_of_mul_le_mul_right h (pow_pos hp.pos _)
  refine ⟨dp,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro q hq dd
  have z : q^2 ∣ D := by simpa only [sq] using dd
  have d : q^2 ∣ k.fermatNumber := by rw [eq]; exact dvd_mul_of_dvd_left z _
  have pd : 0 < D := by have := cofactor_mod_three (by omega) eq; omega
  have qd := Nat.le_of_dvd pd z
  have qp : q < p := by nlinarith [hq.one_lt]
  have e := harmonic_growth hh hk hq d
  rw [eq] at e
  have w := Nat.mul_le_mul_right (p^2) qd
  have pp : q < p^2 := by nlinarith
  have g := Nat.mul_lt_mul_of_pos_left pp (pow_pos hq.pos 2)
  nlinarith only [g,w,e]

lemma pell_growth (hb : H2) (hk : 8 ≤ k) (hp : p.Prime)
    (eq : k.fermatNumber = D*p^2) (sf : Squarefree D) : p < D := by
  obtain ⟨t,a,v,j,kt,sp,oa,ov,lo,exc,ed,ep,bits⟩ :=
    linked_coefficients (by omega) hp.one_lt eq
  have res : a+v ≡ 6*2^t [MOD 8*2^t] := by
    rw [bits,add_comm (6*2^t)]
    exact Nat.ModEq.modulus_mul_add
  have bound := hb k t a v hk kt sp oa ov lo exc res
  dsimp only at bound
  rw [← ed,← ep] at bound
  have pm := cofactor_mod_three (by omega) eq
  have hd : 1 < D := by omega
  have xy : (2^(2^(k-1)))^2+1=D*p^2 := by
    rw [← eq,← pow_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rfl
  have le : p ≤ D := bound (cofactor_floor hk eq) pm sf hp xy
    (fun _ _ => norm_obstruction hd xy)
  apply lt_of_le_of_ne le
  intro e
  have zz : 2^(t+2)*v = 2^(t+3)*a := by omega
  rw [show t+3=t+2+1 by rfl,pow_succ (2:ℕ) (t+2),mul_assoc] at zz
  have v2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(t+2)) zz
  rw [Nat.odd_iff] at ov
  omega

lemma squarefree_fermat (hh : H1) (hb : H2) (k : ℕ) : Squarefree k.fermatNumber := by
  rcases lt_or_ge k 8 with hk|hk
  · exact initial_segment hk
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp d
  obtain ⟨D,hd⟩ := d
  rw [mul_comm (p*p),← sq] at hd
  obtain ⟨le,sf⟩ := cofactor_squarefree hh hk hp hd
  exact le.not_gt (pell_growth hb hk hp hd sf)

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1.H2 := by
  intro hh hb
  refine ⟨0,by decide,by decide,by decide,?_⟩
  intro k p hp _ d
  have bad : p*p ∣ k.fermatNumber := by
    simpa only [Nat.fermatNumber,sq,mul_zero,zero_add,add_comm 1] using d
  exact Nat.squarefree_iff_prime_squarefree.mp (squarefree_fermat hh hb k) p hp bad

end OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R2
