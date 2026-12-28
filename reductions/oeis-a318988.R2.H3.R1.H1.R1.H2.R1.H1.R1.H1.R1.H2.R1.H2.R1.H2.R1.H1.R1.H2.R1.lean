import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- If the seventh power contributes no new factor, no higher power can.
lemma stopAtSix (A B : ℕ) (h : Nat.gcd A (B^7) ∣ B^6) (i : ℕ) :
    Nat.gcd A (B^i) ∣ B^6 := by
  induction i with
  | zero => simp
  | succ i ih =>
    let g := Nat.gcd A (B^(i+1))
    have l : g ∣ A := Nat.gcd_dvd_left _ _
    have r : g ∣ B^i * B := by rw [← pow_succ]; exact Nat.gcd_dvd_right _ _
    have d : g ∣ Nat.gcd A (B^i)*B := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_trans l (Nat.dvd_mul_right _ _)) r
    have q : g ∣ B^7 := by
      rw [show (7 : ℕ) = 6+1 by decide, pow_succ]
      exact dvd_trans d (Nat.mul_dvd_mul ih dvd_rfl)
    exact dvd_trans (Nat.dvd_gcd l q) h

-- Replacing a square by its root costs at most a square on the gcd.
lemma squareGcd (A N M : ℕ) (h : N ∣ A^2) :
    Nat.gcd N M ∣ (Nat.gcd A M)^2 := by
  let z := Nat.gcd N M
  have r : z ∣ M := Nat.gcd_dvd_right _ _
  have u : z ∣ A*A := by rw [← sq]; exact dvd_trans (Nat.gcd_dvd_left _ _) h
  have v : z ∣ A*Nat.gcd A M := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd u (dvd_trans r (Nat.dvd_mul_left _ _))
  rw [sq,← Nat.gcd_mul_right]
  exact Nat.dvd_gcd v (dvd_trans r (Nat.dvd_mul_right _ _))

lemma contract (A N B : ℕ) (ap : 0 < A) (h : N ∣ A^2)
    (test : Nat.gcd A (B^7) ∣ B^6 ∧ Nat.gcd A (B^7) ≤ 2^52) :
    Nat.gcd N (B^20) = Nat.gcd N (B^21) ∧
    Nat.gcd N (B^20) ∣ B^12 ∧ Nat.gcd N (B^20) ≤ 2^104 := by
  have small := stopAtSix A B test.1 21
  have up : Nat.gcd A (B^21) ∣ Nat.gcd A (B^7) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans small (Nat.pow_dvd_pow B (by decide)))
  have div : Nat.gcd N (B^21) ∣ B^12 := by
    rw [show (12 : ℕ) = 6*2 by decide, pow_mul]
    exact dvd_trans (squareGcd _ _ _ h) (pow_dvd_pow_of_dvd small 2)
  have both : Nat.gcd N (B^20) = Nat.gcd N (B^21) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.pow_dvd_pow _ (by decide)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans div (Nat.pow_dvd_pow _ (by decide)))
  refine ⟨both,by rw [both]; exact div,?_⟩
  rw [both]
  have le : Nat.gcd A (B^21) ≤ 2^52 :=
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ap) up).trans test.2
  have p : 0 < Nat.gcd A (B^21) := Nat.gcd_pos_of_pos_left _ ap
  have d := Nat.le_of_dvd (pow_pos p 2) (squareGcd A N (B^21) h)
  exact d.trans (by
    rw [show (104 : ℕ) = 52*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left le 2)

-- Separate the square between two coprime factors. The coefficients
-- multiply to D, even when D itself is not squarefree.
lemma splitPair (A B D z : ℕ) (ap : 0 < A) (bp : 0 < B) (zp : 0 < z)
    (cop : A.Coprime B) (eq : A*B = D*z^2) :
    ∃ k l u v : ℕ, 0 < k ∧ 0 < l ∧ 0 < u ∧ 0 < v ∧
      k*l = D ∧ A = k*u^2 ∧ B = l*v^2 := by
  let u := Nat.gcd A z
  let v := z/u
  have up : 0 < u := Nat.gcd_pos_of_pos_left _ ap
  have ua : u ∣ A := Nat.gcd_dvd_left _ _
  have uz : u ∣ z := Nat.gcd_dvd_right _ _
  have zv : u*v = z := Nat.mul_div_cancel' uz
  have vp : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at zv
    omega
  have vs : v ∣ B := by
    have root : z ∣ A*B := by
      rw [eq,sq]; exact dvd_trans (Nat.dvd_mul_right z z) (Nat.dvd_mul_left _ _)
    have h : u*v ∣ u*((A/u)*B) := by
      rw [zv,← mul_assoc,Nat.mul_div_cancel' ua]
      exact root
    have rel : v.Coprime (A/u) := (Nat.coprime_div_gcd_div_gcd up).symm
    exact rel.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left up h)
  have h1 : u^2 ∣ A := by
    apply ((Nat.Coprime.of_dvd_left ua cop).pow_left 2).dvd_of_dvd_mul_right
    rw [eq]
    exact dvd_trans (pow_dvd_pow_of_dvd uz 2) (Nat.dvd_mul_left _ _)
  have h2 : v^2 ∣ B := by
    apply ((Nat.Coprime.of_dvd_left vs cop.symm).pow_left 2).dvd_of_dvd_mul_left
    rw [eq,← zv,mul_pow]
    exact dvd_trans (Nat.dvd_mul_left (v^2) (u^2)) (Nat.dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  rw [mul_comm] at hk hl
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,zero_mul] at hk
    omega
  have lp : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega,zero_mul] at hl
    omega
  refine ⟨k,l,u,v,kp,lp,up,vp,?_,hk,hl⟩
  apply Nat.mul_left_cancel (pow_pos zp 2)
  calc
    _ = A*B := by rw [← zv,hk,hl]; ring
    _ = _ := by rw [eq,mul_comm]

-- The common factor of x-1 and x+1 is either 1 or 2.
lemma separate (x y D : ℕ) (hx : 1 < x) (hy : 0 < y)
    (odd : ¬2 ∣ D) (norm : x^2 = D*y^2+1) :
    ∃ t k l u v : ℕ, (t = 1 ∨ t = 2) ∧ 0 < k ∧ 0 < l ∧ 0 < u ∧ 0 < v ∧
      k*l = D ∧ x = t*k*u^2+1 ∧ x+1 = t*l*v^2 := by
  have prod : (x-1)*(x+1) = D*y^2 := by
    have eq : (x-1+1)*(x+1) = x*(x+1) := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  by_cases even : x%2 = 0
  · have cop : (x-1).Coprime (x+1) := by
      let g := Nat.gcd (x-1) (x+1)
      have a : g ∣ x-1 := Nat.gcd_dvd_left _ _
      have b : g ∣ x+1 := Nat.gcd_dvd_right _ _
      have h := Nat.dvd_sub b a
      rw [show x+1-(x-1) = 2 by omega] at h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with q|q
      · exact q
      · rw [q] at a
        omega
    obtain ⟨k,l,u,v,kp,lp,up,vp,kl,hk,hl⟩ :=
      splitPair _ _ _ _ (by omega) (by omega) hy cop prod
    refine ⟨1,k,l,u,v,Or.inl rfl,kp,lp,up,vp,kl,?_,?_⟩
    · rw [one_mul]; omega
    · simpa only [one_mul] using hl
  · let a := (x-1)/2
    have ha : x-1 = 2*a := by unfold a; omega
    have hb : x+1 = 2*(a+1) := by unfold a; omega
    have evenY : 2 ∣ y := by
      have h : 2 ∣ D*y^2 := by rw [← prod,ha]; exact ⟨a*(x+1),by ring⟩
      exact Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp h).resolve_left odd)
    obtain ⟨z,hz⟩ := evenY
    have small : a*(a+1)=D*z^2 := by
      rw [ha,hb,hz] at prod
      nlinarith only [prod]
    have cop : a.Coprime (a+1) := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      exact Nat.eq_one_of_dvd_one (by
        have h := Nat.dvd_sub (Nat.gcd_dvd_right a (a+1)) (Nat.gcd_dvd_left a (a+1))
        simpa only [Nat.add_sub_cancel_left] using h)
    obtain ⟨k,l,u,v,kp,lp,up,vp,kl,hk,hl⟩ :=
      splitPair _ _ _ _ (by omega) (by omega) (by omega) cop small
    refine ⟨2,k,l,u,v,Or.inr rfl,kp,lp,up,vp,kl,?_,?_⟩
    · rw [mul_assoc,← hk]; omega
    · rw [mul_assoc,← hl,hb]

-- Turn a smaller split solution back into a positive point on the conic.
lemma earlier (x D w z : ℕ) (dp : 0 < D)
    (first : ∀ a b : ℤ, 1 < a → a < (x : ℤ) → 0 < b → b ≤ a →
      a^2-(D : ℤ)*b^2 ≠ 1)
    (wp : 1 < w) (zp : 0 < z) (lt : w < x) (eq : w^2 = D*z^2+1) : False := by
  have h : z^2 ≤ D*z^2 := by
    simpa using Nat.mul_le_mul_right (z^2) (show 1 ≤ D by omega)
  have le : z ≤ w := by nlinarith
  have cast : (w : ℤ)^2 = (D : ℤ)*(z : ℤ)^2+1 := by exact_mod_cast eq
  apply first w z (by omega) (by omega) (by omega) (by omega)
  omega

lemma liftSplit (x D t k l u v : ℕ) (dp : 0 < D) (tp : 0 < t)
    (kp : 0 < k) (up : 0 < u) (vp : 0 < v) (kl : k*l = D)
    (gap : t*k*u^2+2 = t*l*v^2)
    (first : ∀ a b : ℤ, 1 < a → a < (x : ℤ) → 0 < b → b ≤ a →
      a^2-(D : ℤ)*b^2 ≠ 1) : x ≤ t*k*u^2+1 := by
  by_contra! h
  have hp : 0 < t*k*u^2 := Nat.mul_pos (Nat.mul_pos tp kp) (pow_pos up _)
  apply earlier x D (t*k*u^2+1) (t*u*v) dp first (by omega)
    (Nat.mul_pos (Nat.mul_pos tp up) vp) h
  calc
    _ = t*k*u^2*(t*k*u^2+2)+1 := by ring
    _ = _ := by rw [gap,← kl]; ring

-- When t=2 and l=1 the original point would be a square of
-- a smaller unit. Exclude exactly this boundary for the split test.
lemma boundary (x D t k l u v : ℕ) (dp : 0 < D)
    (up : 0 < u) (vp : 0 < v) (kl : k*l = D)
    (one : x = t*k*u^2+1) (two : x+1 = t*l*v^2)
    (first : ∀ a b : ℤ, 1 < a → a < (x : ℤ) → 0 < b → b ≤ a →
      a^2-(D : ℤ)*b^2 ≠ 1) (even : t = 2) : l ≠ 1 := by
  intro ll
  subst t l
  rw [mul_one] at kl
  subst k
  rw [mul_one] at two
  have eq : v^2 = D*u^2+1 := by rw [mul_assoc] at one; omega
  have big : 0 < D*u^2 := Nat.mul_pos dp (pow_pos up _)
  have w : 1 < v := by nlinarith
  have low : v < x := by nlinarith
  exact earlier x D v u dp first w up low eq

-- Each coordinate fits in half of the exponent bound (rounded up).
lemma rootSize (L x a u : ℕ) (ap : 0 < a) (height : x ≤ 2^L)
    (ub : a*u^2 ≤ x+1) : u ≤ 2^((L+1)/2) := by
  have h : u^2 ≤ a*u^2 := by
    simpa using Nat.mul_le_mul_right (u^2) (show 1 ≤ a by omega)
  have lim : 2^L ≤ (2^((L+1)/2) : ℕ)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! gt
  let T := 2^((L+1)/2)
  have tp : 0 < T := by unfold T; exact pow_pos (by decide) _
  have too : (T+1)^2 ≤ u^2 := Nat.pow_le_pow_left gt _
  change 2^L ≤ T^2 at lim
  nlinarith only [too,tp,lim,h,ub,height]

lemma reduceSteps (D B L x y : ℕ) (s : ℤ)
    (dp : 0 < D) (odd : ¬2 ∣ D) (hx : 1 < x) (hy : 0 < y)
    (sign : s = 1 ∨ s = -1) (height : x ≤ 2^L) (norm : x^2 = D*y^2+1)
    (first : ∀ a b : ℤ, 1 < a → a < (x : ℤ) → 0 < b → b ≤ a →
      a^2-(D : ℤ)*b^2 ≠ 1)
    (long : ∀ t k l u v : ℕ, (t = 1 ∨ t = 2) → 0 < k → 0 < l → 0 < u → 0 < v →
        k*l = D → t*k*u^2+2 = t*l*v^2 → (t = 2 → l ≠ 1) →
        t*k*u^2+1 ≤ 2^L → u ≤ 2^((L+1)/2) → v ≤ 2^((L+1)/2) →
        (∀ i j : ℕ, 0 < i → 0 < j → i < u → t*k*i^2+2 ≠ t*l*j^2) →
        let A := if s = 1 then t*k*u else t*l*v
        Nat.gcd A (B^7) ∣ B^6 ∧ Nat.gcd A (B^7) ≤ 2^52) :
    let N := ((x : ℤ)-s).natAbs
    Nat.gcd N (B^20) = Nat.gcd N (B^21) ∧
    Nat.gcd N (B^20) ∣ B^12 ∧ Nat.gcd N (B^20) ≤ 2^104 := by
  obtain ⟨t,k,l,u,v,choice,kp,lp,up,vp,kl,one,two⟩ := separate x y D hx hy odd norm
  have tp : 0 < t := by omega
  have gap : t*k*u^2+2 = t*l*v^2 := by omega
  have hu := rootSize L x (t*k) u (Nat.mul_pos tp kp) height (by omega)
  have hv := rootSize L x (t*l) v (Nat.mul_pos tp lp) height (by omega)
  have tiny : ∀ i j : ℕ, 0 < i → 0 < j → i < u → t*k*i^2+2 ≠ t*l*j^2 := by
    intro i j ip jp iu gap'
    have lo := liftSplit x D t k l i j dp tp kp ip jp kl gap' first
    have less : i^2 < u^2 := by nlinarith
    have lt := Nat.mul_lt_mul_of_pos_left less (Nat.mul_pos tp kp)
    omega
  have test := long t k l u v choice kp lp up vp kl gap
    (boundary x D t k l u v dp up vp kl one two first) (by omega) hu hv tiny
  dsimp only
  rcases sign with rfl|rfl
  · have a : ((x : ℤ)-1).natAbs = t*k*u^2 := by omega
    rw [a]
    apply contract (t*k*u) _ B (Nat.mul_pos (Nat.mul_pos tp kp) up)
    · exact ⟨t*k,by ring⟩
    · simpa using test
  · have a : ((x : ℤ)- -1).natAbs = t*l*v^2 := by omega
    rw [a]
    apply contract (t*l*v) _ B (Nat.mul_pos (Nat.mul_pos tp lp) vp)
    · exact ⟨t*l,by ring⟩
    · simpa using test

-- Check the first positive point separately for each distribution k*l = D.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card = 9 → (∀ p ∈ C, p.Prime ∧ 5 ≤ p ∧ p ≤ 239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V < B →
  ∀ (S : Finset ℕ) (r : ℕ), S.card+C.card = 22 → 3∈S → Disjoint C S →
    r∈S → r < 4096 → (∀ q ∈ S, q.Prime ∧ 2 < q) → (∀ q ∈ C ∪ S, q ≤ r) →
    (∀ q ∈ (C ∪ S).erase r, q ≤ 239) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ S,q) → ¬r ∣ f → g ∣ B →
    (3*f*g)%4 = 3 →
    ((s = 1 ∧ f%4 = 1 ∧ g%4 = 1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s = -1 ∧ f%4 = 3 ∧ g%4 = 3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  let D := 3*f*g
  let L := (12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)
  ∀ t k l u v : ℕ, (t = 1 ∨ t = 2) → 0 < k → 0 < l → 0 < u → 0 < v →
    k*l = D → t*k*u^2+2 = t*l*v^2 → (t = 2 → l ≠ 1) →
    t*k*u^2+1 ≤ 2^L → u ≤ 2^((L+1)/2) → v ≤ 2^((L+1)/2) →
    (∀ i j : ℕ, 0 < i → 0 < j → i < u → t*k*i^2+2 ≠ t*l*j^2) →
    let A := if s = 1 then t*k*u else t*l*v
    Nat.gcd A (B^7) ∣ B^6 ∧ Nat.gcd A (B^7) ≤ 2^52

-- No minimality or large height bound remains in the divisor test.
def H2 : Prop :=
  ∀ C : Finset ℕ, C.card = 9 → (∀ p ∈ C, p.Prime ∧ 5 ≤ p ∧ p ≤ 239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V < B →
  ∀ (S : Finset ℕ) (r : ℕ), S.card+C.card = 22 → 3∈S → Disjoint C S →
    r∈S → r < 4096 → (∀ q ∈ S, q.Prime ∧ 2 < q) → (∀ q ∈ C ∪ S, q ≤ r) →
    (∀ q ∈ (C ∪ S).erase r, q ≤ 239) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ S,q) → ¬r ∣ f → g ∣ B →
    (3*f*g)%4 = 3 →
    ((s = 1 ∧ f%4 = 1 ∧ g%4 = 1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s = -1 ∧ f%4 = 3 ∧ g%4 = 3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ d : ℕ, d ≤ 2^104 → d ∣ B^12 → 1 < (d : ℤ)+s →
    ∀ w : ℤ, 0 < w → w ≤ (d : ℤ)+s →
    (d : ℤ)*(d+2*s) = 3*(f : ℤ)*g*w^2 →
    (5 ∈ C ∧ (5 : ℤ) ∣ (d : ℤ)+2*s) ∨ (r < 179 ∧ (179 : ℤ) ∣ (d : ℤ)+2*s)

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro long short C nine cp B V ratio S r count three dis rz small sp top tight br
    f g s fd miss gd parity filter x y hx hy le height norm first
  obtain ⟨X,rfl⟩ : ∃ n : ℕ, x = (n : ℤ) := ⟨x.toNat,by omega⟩
  obtain ⟨Y,rfl⟩ : ∃ n : ℕ, y = (n : ℤ) := ⟨y.toNat,by omega⟩
  let D := 3*f*g
  let L := (12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)
  have cast : (D : ℤ) = 3*(f : ℤ)*g := by simp [D]
  rw [← cast] at norm first
  have eq : X^2 = D*Y^2+1 := by
    exact_mod_cast (show (X : ℤ)^2 = (D : ℤ)*(Y : ℤ)^2+1 by omega)
  have limit : X ≤ 2^L := by exact_mod_cast height
  have sign : s = 1 ∨ s = -1 := filter.imp (fun h => h.1) (fun h => h.1)
  have ht := long C nine cp ratio S r count three dis rz small sp top tight br
    f g s fd miss gd parity filter
  obtain ⟨stable,bounded,lim⟩ := reduceSteps D B L X Y s (by unfold D; omega)
    (by unfold D; omega) (by omega) (by omega) sign limit eq first ht
  let N := ((X : ℤ)-s).natAbs
  by_cases good : Nat.gcd N (B^20) < N
  · exact Or.inl ⟨good,stable⟩
  right
  have absx : (N : ℤ) = (X : ℤ)-s := Int.natAbs_of_nonneg (by omega)
  have same := Nat.le_antisymm (le_of_not_gt good)
    (Nat.le_of_dvd (show 0 < N by omega) (Nat.gcd_dvd_left _ (B^20)))
  have div : N ∣ B^12 := same.symm ▸ bounded
  have out := short C nine cp ratio S r count three dis rz small sp top tight br
    f g s fd miss gd parity filter N ((le_of_not_gt good).trans lim) div
    (by omega) (Y : ℤ) hy (by omega) (by
      rw [absx]
      rw [cast] at norm
      rcases sign with rfl|rfl <;> linarith only [norm])
  rw [show (N : ℤ)+2*s = (X : ℤ)+s by omega] at out
  exact out

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
