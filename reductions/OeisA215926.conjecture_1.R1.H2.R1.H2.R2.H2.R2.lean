import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2
import Mathlib

/-!
Three distinct odd primes at high dyadic levels
Credit: @TianXyousa

For any two of the primes, write U = p^(2i+1) and V = q^(2j+1), where
i and j are the multiplicities in the odd square root. Omitting the third
prime gives U V < B^2 (U+V) with B = 2^(a+1) (p-1) (q-1). In particular
the pair with i >= 3 and j >= 2 avoids p^4 <= q^3 and q^2 <= p^3.
This result is proved here, for every ordering of the primes.

The arithmetic lemmas specialize the author's standalone A215926 product
estimate, LTS Wiki d2f464d85ef82225cb07. All arguments needed here are
included directly. The reduction leaves the cases below as hypotheses.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

section Estimates

variable {L A B F H K R S P Y D a b c m n p q r : ℕ}

/- Bounding the rounding error from a single omitted prime. -/

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma minor (bp : 2≤B) (gt : B<A)
    (h : A*Y=B*R+K) (v : R≤Y) : A*Y≤B^2*K:=by
  have d : B*Y+Y≤A*Y:=by simpa [Nat.add_mul] using Nat.mul_le_mul_right Y gt
  have l:=Nat.mul_le_mul_left B v
  have f : Y≤K:=by omega
  have g:=Nat.mul_le_mul_left B (v.trans f)
  have i : B+1≤B^2:=by nlinarith
  rw [h]
  exact (Nat.add_le_add_right g K).trans (by simpa [add_mul] using Nat.mul_le_mul_right K i)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma easy (ab : A≤B) (b : r≤B) (ka : 0<K) (h : H*Y=B+r*K)
    (hp : 2≤H) : A*Y≤B^2*K:=by
  have z : Y≤B*K:=by
    have g:=Nat.mul_le_mul_right K b
    have i : B≤B*K:=Nat.le_mul_of_pos_right B ka
    have l:=Nat.mul_le_mul_right Y hp
    omega
  exact (Nat.mul_le_mul ab z).trans_eq (by ring)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma balanced (ab : A≤B) (b : 2*r≤B) (k : 2≤K)
    (h : Y=B+r*K) : A*Y≤B^2*K:=by
  have z : Y≤B*K:=by
    have g:=Nat.mul_le_mul_right K b
    rw [mul_assoc] at g
    have i:=Nat.mul_le_mul_left B k
    omega
  exact (Nat.mul_le_mul ab z).trans_eq (by ring)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma oneLeft (h : Y=B+r*K) (f : B=A+1)
    (e : B=r+1) (p : 1<r) (q : r^2+r+1≤Y) : A*Y≤B^2*K:=by
  have a : A=r:=by omega
  have k : r≤K:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
    nlinarith only [q,h,e]
  rw [h,e,a]
  nlinarith [Nat.mul_le_mul_left r k]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma oneRight (h : Y=B+r) (f : B=A+F)
    (e : B=F*r+1) (p : 1<r) (q : r^2+r+1≤Y) : A*Y≤B^2:=by
  have k : r≤F:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r by omega)
    nlinarith only [q,h,e]
  rw [h]
  have u:=Nat.mul_le_mul_right B k
  nlinarith only [u,congrArg (·*B) f,congrArg (·*r) f,Nat.zero_le (F*r)]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma approx (bp : 2≤B) (neq : A≠B) (pr : 1<r) (kp : 0<K)
    (h : A*Y=B*R+K) (v : R≤Y) (q : r^2+r+1≤Y)
    (d : (r-1)*Y+1=r*R) : A*Y≤B^2*K:=by
  rcases lt_or_gt_of_ne neq with j|j
  swap
  · exact minor bp j h v
  obtain ⟨F,f⟩:=Nat.exists_eq_add_of_le j.le
  have fp : 0<F:=by omega
  have e : B*Y=B+r*K+F*r*Y:=by
    nlinarith only [congrArg (·*r*Y) f,congrArg (·*r) h,congrArg (B*·) d,
      congrArg (·*Y*B) (Nat.sub_add_cancel pr.le)]
  have u : F*r<B:=by
    by_contra! bad
    have l:=Nat.mul_le_mul_right Y bad
    omega
  obtain ⟨H,b⟩:=Nat.exists_eq_add_of_le u.le
  have ph : 0<H:=by omega
  have z : H*Y=B+r*K:=by
    nlinarith only [congrArg (·*Y) b,e]
  rcases lt_or_ge H 2 with w|w
  swap
  · exact easy j.le (by nlinarith [Nat.le_mul_of_pos_left r fp]) kp z w
  have l : H=1:=by omega
  rw [l,one_mul] at z
  rw [l] at b
  rcases lt_or_ge F 2 with t|t
  · have l : F=1:=by omega
    rw [l,one_mul] at b
    exact oneLeft z (by omega) b pr q
  rcases lt_or_ge K 2 with g|g
  · have i : K=1:=by omega
    rw [i,mul_one] at z ⊢
    exact oneRight z f b pr q
  exact balanced j.le (by nlinarith [Nat.mul_le_mul_right r t]) g z

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma ratio {x d y w : ℕ} (bp : 2≤B) (neq : A≠B) (pr : 1<r) (kp : 0<K)
    (h : A*Y=B*R+K) (v : R≤Y) (q : r^2+r+1≤Y)
    (e : (r-1)*Y+1=r*R) (pos : 0<x*d) (bal : K*y+x+B*R*y=P*R*w) (df : B=P*d) :
    w<B^2*(w-d*y):=by
  have u:=approx bp neq pr kp h v q e
  have l : K*w+x*d+A*Y*(d*y)=A*Y*w:=by
    rw [h]
    nlinarith only [congrArg (·*d) bal,congrArg (·*R*w) df]
  have a : d*y≤w:=by
    by_contra! bad
    have:=Nat.mul_le_mul_left (A*Y) bad.le
    omega
  have c : K*w+x*d=A*Y*(w-d*y):=by
    have g:=congrArg (A*Y*·) (Nat.sub_add_cancel a)
    rw [mul_add] at g
    omega
  suffices h₀ : K*w<K*(B^2*(w-d*y)) from Nat.lt_of_mul_lt_mul_left h₀
  calc
    K*w < K*w+x*d := Nat.lt_add_of_pos_right pos
    _ = _ := c
    _ ≤ B^2*K*(w-d*y) := Nat.mul_le_mul_right _ u
    _ = K*(B^2*(w-d*y)) := by ring

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma lowerPair {X Z : ℕ} (x : 0<X) (y : 0<Z)
    (h : X*Z<B^2*(X*Z-(X-1)*(Z-1))) :
    X*Z<B^2*(X+Z):=by
  apply lt_of_lt_of_le h
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [congrArg (·*(Z-1)) (Nat.sub_add_cancel x),
    congrArg (X*·) (Nat.sub_add_cancel y),Nat.sub_add_cancel y]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma cutoff {X Z U V : ℕ} (ux : U≤X) (vz : V≤Z) (up : 0<U) (vp : 0<V)
    (h : X*Z<B^2*(X+Z)) : U*V<B^2*(U+V):=by
  suffices w : X*Z*(U*V)<X*Z*(B^2*(U+V)) from Nat.lt_of_mul_lt_mul_left w
  calc
    X*Z*(U*V)<B^2*(X+Z)*(U*V):=Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = B^2*(X*V*U+Z*U*V) :=by ring
    _ ≤ B^2*(X*Z*U+Z*X*V) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vz))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ux)))
    _ = X*Z*(B^2*(U+V)):=by ring

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma cross (p₀ : 0<p) (q₀ : 0<q)
    (s : p^7*q^5<B^2*(p^7+q^5)) (b : B*(p+q)≤p^2*q^2) :
    q^3<p^4 ∨ p^3<q^2:=by
  by_contra! bad
  obtain ⟨r,t⟩:=bad
  have a : p^7+q^5≤p^3*q^2*(p+q):=by
    nlinarith only [Nat.mul_le_mul_right (p^3) r,Nat.mul_le_mul_right (q^2) r,
      Nat.mul_le_mul_right (p^4) t,Nat.mul_le_mul_right (q^3) t,
      Nat.mul_le_mul (show p^4≤q^3 from r) t,
      Nat.mul_le_mul_left (q^3-p^4) t,congrArg (·*q^2) (Nat.sub_add_cancel r),
      congrArg (·*p^3) (Nat.sub_add_cancel r)]
  have z:=Nat.mul_lt_mul_of_pos_right s (show 0<(p+q)^2 by positivity)
  apply z.not_ge
  calc
    B^2*(p^7+q^5)*(p+q)^2=(B*(p+q))^2*(p^7+q^5):=by ring
    _ ≤ (p^2*q^2)^2*(p^3*q^2*(p+q)):=Nat.mul_le_mul (Nat.pow_le_pow_left b _) a
    _ = p^7*q^5*(q*(p+q)):=by ring
    _ ≤ p^7*q^5*(p+q)^2:=Nat.mul_le_mul_left _ (by nlinarith)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma pred (h : 1<p) : (p+1)*(p-1)≤p^2:=by
  nlinarith only [congrArg (·*(p+1)) (Nat.sub_add_cancel h.le)]

/- A product bound after omitting the third prime. We use X, Z, R for the three
prime powers in the square and S, T, Y for their divisor sums. -/

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma local_bounds {X S : ℕ} (hp : 1 < p) (hx : p^2 ≤ X)
    (hs : (p-1)*S+1 = p*X) :
    X ≤ S ∧ p^2+p+1 ≤ S ∧ (p+1)*X ≤ p*S := by
  have h : 0 < p-1 := by omega
  have u := Nat.sub_add_cancel hp.le
  have v : p ≤ X := (Nat.le_pow (by decide : 0 < 2)).trans hx
  refine ⟨Nat.le_of_mul_le_mul_left ?_ h, Nat.le_of_mul_le_mul_left ?_ h,
    Nat.le_of_mul_le_mul_left ?_ h⟩
  · nlinarith only [hs, congrArg (· * X) u, show 1 ≤ X by omega]
  · nlinarith only [hs, Nat.mul_le_mul_left p hx, congrArg (· * (p^2+p+1)) u]
  · nlinarith only [v, congrArg (p * ·) hs, congrArg (· * ((p+1)*X)) u]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma product_defect {x d w y : ℕ} (ao : Odd A) (yo : Odd Y) (be : Even B)
    (bp : 0 < B) (rp : 0 < R) (base : x ≤ y) (strict : d*y < w)
    (law : x + A*Y*y = L*R*w) (df : B = L*d) :
    ∃ K : ℕ, 0 < K ∧ A*Y = B*R+K ∧ K*y+x+B*R*y = L*R*w := by
  have lp : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at df
    omega
  have lt : B*R < A*Y := by
    rcases lt_trichotomy (A*Y) (B*R) with a|a|a
    · have g := Nat.mul_le_mul_right y (show A*Y+1 ≤ B*R from a)
      nlinarith only [g, base, law, congrArg (· * R * y) df,
        Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos lp rp)]
    · exact False.elim ((Nat.not_even_iff_odd.mpr (ao.mul yo)) (a ▸ be.mul_right R))
    · exact a
  obtain ⟨K, h⟩ := Nat.exists_eq_add_of_le lt.le
  exact ⟨K, by omega, h, by nlinarith only [law, congrArg (· * y) h]⟩

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma product_bound {X Z S T : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hL : 2 ≤ L) (le : Even L) (po : Odd p) (qo : Odd q)
    (px : p^2 ≤ X) (qz : q^2 ≤ Z) (rr : r^2 ≤ R)
    (gs : (p-1)*S+1 = p*X) (gt : (q-1)*T+1 = q*Z) (gy : (r-1)*Y+1 = r*R)
    (he : 1+(L-1)*(S*T*Y) = L*(X*Z*R)) :
    (p*X)*(q*Z) < (L*((p-1)*(q-1)))^2*(p*X+q*Z) ∧
    L*((p-1)*(q-1))*(p+q) ≤ p^2*q^2 := by
  obtain ⟨xs, _, ps⟩ := local_bounds hp px gs
  obtain ⟨zt, _, qt⟩ := local_bounds hq qz gt
  obtain ⟨ry, uy, _⟩ := local_bounds hr rr gy
  have xp : p ≤ X := (Nat.le_pow (by decide : 0 < 2)).trans px
  have zp : q ≤ Z := (Nat.le_pow (by decide : 0 < 2)).trans qz
  have rp : 0 < R := lt_of_lt_of_le (by positivity) rr
  have x : 0 < p*X := Nat.mul_pos (by omega) (by omega)
  have z : 0 < q*Z := Nat.mul_pos (by omega) (by omega)
  let d := (p-1)*(q-1)
  let A := (L-1)*(p*q)
  let B := L*d
  have dp : 0 < d := Nat.mul_pos (by omega) (by omega)
  have bp : 2 ≤ B := hL.trans (Nat.le_mul_of_pos_right L dp)
  have be : Even B := le.mul_right d
  have oddL : Odd (L-1) := by
    have h := Nat.even_iff.mp le
    exact Nat.odd_iff.mpr (by omega)
  have ao : Odd A := oddL.mul (po.mul qo)
  have yo : Odd Y := by
    have h := Nat.even_iff.mp (le.mul_right (X*Z*R))
    have t : Odd ((L-1)*(S*T*Y)) := Nat.odd_iff.mpr (by omega)
    exact t.of_dvd_nat (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have ne : A ≠ B := fun e => Nat.not_even_iff_odd.mpr ao (e ▸ be)
  have base := Nat.mul_le_mul (xp.trans xs) (zp.trans zt)
  have prod : d*(S*T) = (p*X-1)*(q*Z-1) := by
    rw [show p*X-1=(p-1)*S by omega, show q*Z-1=(q-1)*T by omega]
    unfold d
    ring
  have lt : d*(S*T) < (p*X)*(q*Z) := by
    rw [prod]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_left (by omega) x)
  have law : p*q+A*Y*(S*T) = L*R*((p*X)*(q*Z)) := by
    unfold A
    nlinarith only [congrArg (p*q * ·) he]
  obtain ⟨K, kp, hk, bal⟩ := product_defect ao yo be (by omega) rp base lt law (rfl : B = L*d)
  have est := ratio bp ne hr kp hk ry uy gy (Nat.mul_pos (show 0 < p*q by positivity) dp)
    bal (rfl : B = L*d)
  rw [prod] at est
  refine ⟨lowerPair x z est, ?_⟩
  have t : (L-1)*(S*T) < L*(X*Z) := by
    suffices g : (L-1)*(S*T)*R < L*(X*Z)*R from Nat.lt_of_mul_lt_mul_right g
    have g := Nat.mul_le_mul_left ((L-1)*(S*T)) ry
    nlinarith only [he,g]
  have h : (L-1)*((p+1)*(q+1)) < L*(p*q) := by
    suffices g : (L-1)*((p+1)*(q+1))*(X*Z) < L*(p*q)*(X*Z) from
      Nat.lt_of_mul_lt_mul_right g
    calc
      _ = (L-1)*(((p+1)*X)*((q+1)*Z)) := by ring
      _ ≤ (L-1)*((p*S)*(q*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ps qt)
      _ = (L-1)*(S*T)*(p*q) := by ring
      _ < L*(X*Z)*(p*q) := Nat.mul_lt_mul_of_pos_right t (by positivity)
      _ = L*(p*q)*(X*Z) := by ring
  have t₀ : L*(p+q) ≤ (p+1)*(q+1) := by
    have v : 0 < L := by omega
    nlinarith only [h,congrArg (· * ((p+1)*(q+1))) (Nat.sub_add_cancel v),v]
  calc
    _ = L*(p+q)*((p-1)*(q-1)) := by ring
    _ ≤ (p+1)*(q+1)*((p-1)*(q-1)) := Nat.mul_le_mul_right _ t₀
    _ = (p+1)*(p-1)*((q+1)*(q-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul (pred hp) (pred hq)

/- From the normalized divisor-sum equation to each ordered pair of primes. -/

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma third_prime (hc : b.primeFactors.card = 3)
    (pi : p ∈ b.primeFactors) (qi : q ∈ b.primeFactors) (e : p ≠ q) :
    ∃ r, r ∈ b.primeFactors ∧ p ≠ r ∧ q ≠ r ∧ b.primeFactors = {p,q,r} := by
  have qm : q ∈ b.primeFactors.erase p := mem_erase.mpr ⟨e.symm,qi⟩
  have c : ((b.primeFactors.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem qm, card_erase_of_mem pi, hc]
  obtain ⟨r, hr⟩ := card_eq_one.mp c
  have rm : r ∈ (b.primeFactors.erase p).erase q := by simp [hr]
  obtain ⟨rq, t⟩ := mem_erase.mp rm
  obtain ⟨rp, ri⟩ := mem_erase.mp t
  refine ⟨r, ri, rp.symm, rq.symm, ?_⟩
  rw [← hr, insert_erase qm, insert_erase pi]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma factor_data (ho : Odd b) (pi : p ∈ b.primeFactors) :
    let X := p^(2*b.factorization p)
    p^2 ≤ X ∧ (p-1)*σ 1 X+1 = p*X := by
  have pp := Nat.prime_of_mem_primeFactors pi
  have ep := pp.factorization_pos_of_dvd ho.pos.ne' (Nat.dvd_of_mem_primeFactors pi)
  dsimp only
  refine ⟨Nat.pow_le_pow_right pp.pos (by omega), ?_⟩
  rw [sigma_one_apply_prime_pow pp, mul_comm (p-1)]
  simpa only [Nat.sub_add_cancel pp.one_lt.le, pow_succ'] using
    geom_sum_mul_add (p-1) (2*b.factorization p+1)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma three_products (ho : Odd b)
    (ss : b.primeFactors = {p,q,r}) (i : p ≠ q) (j : p ≠ r) (k : q ≠ r) :
    let X := p^(2*b.factorization p)
    let Z := q^(2*b.factorization q)
    let R := r^(2*b.factorization r)
    b^2 = X*Z*R ∧ σ 1 (b^2) = σ 1 X * σ 1 Z * σ 1 R := by
  have f : b^2 = ∏ t ∈ b.primeFactors, t^(2*b.factorization t) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ho.pos.ne', ← prod_pow]
    apply prod_congr rfl
    intro t _
    rw [← pow_mul, Nat.mul_comm]
  have g : σ 1 (b^2) = ∏ t ∈ b.primeFactors, σ 1 (t^(2*b.factorization t)) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 ho.pos.ne'),
      Nat.primeFactors_pow _ (by decide : 2≠0)]
    apply prod_congr rfl
    intro t mt
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors mt), Nat.factorization_pow]
    simp [Finsupp.smul_apply]
  rw [ss, prod_insert (by simp [i,j]), prod_insert (by simp [k]), prod_singleton,
    ← mul_assoc] at f g
  exact ⟨f,g⟩

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
theorem pair_gap (ho : Odd b) (hc : b.primeFactors.card = 3)
    (he : 1+(2^(a+1)-1)*σ 1 (b^2) = 2^(a+1)*b^2)
    (pi : p ∈ b.primeFactors) (qi : q ∈ b.primeFactors) (i : p ≠ q) :
    let U := p^(2*b.factorization p+1)
    let V := q^(2*b.factorization q+1)
    U*V < (2^(a+1)*((p-1)*(q-1)))^2*(U+V) ∧
    (3 ≤ b.factorization p → 2 ≤ b.factorization q → q^3 < p^4 ∨ p^3 < q^2) := by
  obtain ⟨r, ri, j, k, ss⟩ := third_prime hc pi qi i
  obtain ⟨f, g⟩ := three_products ho ss i j k
  have hp := (Nat.prime_of_mem_primeFactors pi).one_lt
  have hq := (Nat.prime_of_mem_primeFactors qi).one_lt
  have hr := (Nat.prime_of_mem_primeFactors ri).one_lt
  have pow : 2 ≤ 2^(a+1) := Nat.le_pow (by omega)
  have ev : Even (2^(a+1)) := by rw [pow_succ]; exact even_two.mul_left _
  obtain ⟨px,gs⟩ := factor_data ho pi
  obtain ⟨qz,gt⟩ := factor_data ho qi
  obtain ⟨rr,gy⟩ := factor_data ho ri
  have norm : 1+(2^(a+1)-1)*(σ 1 (p^(2*b.factorization p)) *
      σ 1 (q^(2*b.factorization q)) * σ 1 (r^(2*b.factorization r))) =
      2^(a+1)*(p^(2*b.factorization p)*q^(2*b.factorization q)*r^(2*b.factorization r)) := by
    rw [← g, ← f]
    exact he
  obtain ⟨area, lev⟩ := product_bound hp hq hr pow ev
    (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors pi))
    (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors qi)) px qz rr gs gt gy norm
  rw [← pow_succ', ← pow_succ'] at area
  refine ⟨area, ?_⟩
  intro h₁ h₂
  have u : 0 < p := by omega
  have v : 0 < q := by omega
  have t := cutoff (Nat.pow_le_pow_right u (show 7 ≤ 2*b.factorization p+1 by omega))
    (Nat.pow_le_pow_right v (show 5 ≤ 2*b.factorization q+1 by omega))
    (pow_pos u _) (pow_pos v _) area
  exact cross u v t lev

end Estimates

/-- The ordered exponents of the three primes in b are 2, 4, 2.
The original odd part therefore has exponents 4, 8, 4. -/
def H1 : Prop :=
  ∀ a b p q r : ℕ, 11 ≤ a → Odd b → b.primeFactors = {p,q,r} →
    p < q → q < r → 2^(a+1) < p →
    b.factorization p = 2 → b.factorization q = 4 → b.factorization r = 2 →
    1 + (2^(a+1)-1) * σ 1 (b^2) ≠ 2^(a+1) * b^2

/-- At least two primes are repeated in b, outside the fixed shape.
Both the product estimate and the forbidden interval are available for every pair. -/
def H2 : Prop :=
  ∀ a b : ℕ, 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2^(a+1) < p) →
    (∃ p ∈ b.primeFactors, ∃ q ∈ b.primeFactors,
      p ≠ q ∧ 2 ≤ b.factorization p ∧ 2 ≤ b.factorization q) →
    (¬ ∃ p q r : ℕ, b.primeFactors = {p,q,r} ∧ p < q ∧ q < r ∧
      b.factorization p = 2 ∧ b.factorization q = 4 ∧ b.factorization r = 2) →
    (∀ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors, p ≠ q →
      let U := p^(2*b.factorization p+1)
      let V := q^(2*b.factorization q+1)
      U*V < (2^(a+1)*((p-1)*(q-1)))^2*(U+V) ∧
      (3 ≤ b.factorization p → 2 ≤ b.factorization q → q^3 < p^4 ∨ p^3 < q^2)) →
    1 + (2^(a+1)-1) * σ 1 (b^2) ≠ 2^(a+1) * b^2

/-- In b at most one prime is repeated, so the other two occur just once.
The product bound still applies to every ordered pair. -/
def H3 : Prop :=
  ∀ a b : ℕ, 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2^(a+1) < p) →
    (∀ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors, p ≠ q →
      b.factorization p = 1 ∨ b.factorization q = 1) →
    (∀ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors, p ≠ q →
      let U := p^(2*b.factorization p+1)
      let V := q^(2*b.factorization q+1)
      U*V < (2^(a+1)*((p-1)*(q-1)))^2*(U+V)) →
    1 + (2^(a+1)-1) * σ 1 (b^2) ≠ 2^(a+1) * b^2

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2.H2 := by
  intro fixed repeated sparse a b ha ho hc hl he
  by_cases shape : ∃ p q r : ℕ, b.primeFactors = {p,q,r} ∧ p < q ∧ q < r ∧
      b.factorization p = 2 ∧ b.factorization q = 4 ∧ b.factorization r = 2
  · obtain ⟨p,q,r,s,i,j,ep,eq,er⟩ := shape
    exact fixed a b p q r ha ho s i j (hl p (by simp [s])) ep eq er he
  by_cases two : ∃ p ∈ b.primeFactors, ∃ q ∈ b.primeFactors,
      p ≠ q ∧ 2 ≤ b.factorization p ∧ 2 ≤ b.factorization q
  · exact repeated a b ha ho hc hl two shape
      (fun _ pi _ qi h => pair_gap ho hc he pi qi h) he
  refine sparse a b ha ho hc hl ?_ (fun _ pi _ qi h => (pair_gap ho hc he pi qi h).1) he
  intro p pi q qi h
  have fp := (Nat.prime_of_mem_primeFactors pi).factorization_pos_of_dvd ho.pos.ne'
    (Nat.dvd_of_mem_primeFactors pi)
  have fq := (Nat.prime_of_mem_primeFactors qi).factorization_pos_of_dvd ho.pos.ne'
    (Nat.dvd_of_mem_primeFactors qi)
  by_contra! ne
  exact two ⟨p,pi,q,qi,h,by omega,by omega⟩

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R2
