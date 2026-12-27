import OMAReductions.R_wp_agrawal_s_conjecture_R1

-- Reduction wp-agrawal-s-conjecture.R1.H4.R3 of step wp-agrawal-s-conjecture.R1.H4
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_agrawal_s_conjecture_R1_H4_R3

/-!
## Two arithmetic obstructions to a failed prime-power lift

Write m = p^k, d = mp and T = n². Assume m divides T−1 but d does not.
Then T^p is 1 modulo d. Some prime q dividing n must have q^(2(p−1))
different from 1 modulo d. We separate two issues.

* For q² dividing n, pass to the quotient by X^d−1 modulo q². Taking
  q-th powers kills perturbations by multiples of q. Combining the
  given identity at y and y^q, with y^n = X, gives the identity with
  exponent q. At each lower period the interior binomial coefficients
  divided by q become reciprocals modulo q, grouped by residue class.
  H1 is the remaining local arithmetic lift for these harmonic sums.
  Induction then makes every repeated prime regular, so an exceptional
  prime occurs exactly once.
* For every q dividing n, Frobenius and separability reduce the
  original exponent to n/q over the prime field. We extract the
  corresponding signed binomial sums. H2 asks for a prime for which
  the power relations below force a small index, given these sums
  and the restrictions on prime factors. Both questions are open here.

The key lower bound is unconditional under the failed lift and the
polynomial hypothesis. In characteristic q, take the least multiple
L of d that kills x−1 multiplicatively for every nontrivial d-th root
x. It divides n^(2p)−1. Every congruence of products of powers of n
and q modulo d holds modulo L by combining iteration with Frobenius.

Fix a primitive d-th root z and put w = z^(T−1). For each primitive
x = z^a, choose j with aj = 1 modulo p. Then x^(T^j) = wx. The ratio
(wx−1)/(x−1) is a power of (x−1)^(T−1), so its order divides
g = L / gcd(L,T−1). These m(p−1) ratios are distinct and omit two
other g-th roots, 1 and w. Thus g ≥ m(p−1)+2, contradicting H2.
-/

open Polynomial Finset
open scoped Classical
lemma times {T : ℕ} (h : 1 ≤ T) (p : ℕ) :
    (∑ i ∈ range p, T^i)*(T-1)=T^p-1 := by
  have e := geom_sum_mul_add (T-1) p
  rw [Nat.sub_add_cancel h] at e
  omega

/-- The lower congruence makes the order of the square divide p at the next level. -/
lemma cycle {n p k : ℕ} (hn : 1 < n) (_hp : p.Prime) (hk : 1 ≤ k)
    (base : p^k ∣ n^2-1) :
    p ∣ ∑ i ∈ range p, (n^2)^i ∧ p^(k+1) ∣ (n^2)^p-1 := by
  have h : 1 ≤ n^2 := by nlinarith
  have hm : n^2 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' h).mpr
    ((show p ∣ p^k by simpa using pow_dvd_pow p hk).trans base)).symm
  have s : (∑ i ∈ range p, (n^2)^i) ≡ ∑ _i ∈ range p, 1 [MOD p] :=
    Nat.ModEq.sum fun i _ => by simpa using hm.pow i
  have d : p ∣ ∑ i ∈ range p, (n^2)^i := by
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using s
  refine ⟨d,?_⟩
  have e : (∑ i ∈ range p, (n^2)^i)*(n^2-1)=(n^2)^p-1 := by
    exact times h p
  rw [pow_succ,←e,mul_comm]
  exact Nat.mul_dvd_mul d base

lemma at_root {n d q : ℕ} {K : Type} [Field K] [CharP K q]
    (m : q ∣ n) (l : ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣
      (X - 1) ^ n - (X ^ n - 1))
    (x : K) (hx : x^d = 1) : (x-1)^n = x^n-1 := by
  let f := ZMod.castHom m K
  have a := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x l (by
    simp [eval₂_pow,hx,Nat.minFac_pos n |>.ne'])
  simpa [eval₂_pow,sub_eq_zero] using a

/-- The translation identity persists under iteration. -/
lemma repeat_root {K : Type} [Field K] {n d : ℕ}
    (e : ∀ x : K, x^d=1 → (x-1)^n = x^n-1) (i : ℕ)
    (x : K) (hx : x^d=1) : (x-1)^(n^i) = x^(n^i)-1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,ih,e _ (by rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]),pow_mul]

lemma fix_one {K : Type} [Field K] {d a : ℕ} (pa : 0 < a) (x : K)
    (hx : x^d=1) (ha : d ∣ a-1) : x^a=x := by
  obtain ⟨t,e⟩ := ha
  calc
    _ = x^(1+d*t) := by congr 1;omega
    _ = _ := by rw [pow_add,pow_one,pow_mul,hx,one_pow,mul_one]

lemma prim (q d : ℕ) [Fact q.Prime] (h : q.Coprime d) :
    ∃ z : AlgebraicClosure (ZMod q), IsPrimitiveRoot z d := by
  let K := AlgebraicClosure (ZMod q)
  have : NeZero (d : K) :=
    ⟨fun t => (Nat.Prime.dvd_iff_not_coprime (Fact.out : q.Prime)).mp
      ((CharP.cast_eq_zero_iff K q d).mp t) h⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K d

lemma mobius {K : Type} [Field K] (w : K) (h : w ≠ 1) {x y : K}
    (a : x ≠ 1) (b : y ≠ 1)
    (m : (w*x-1)/(x-1)=(w*y-1)/(y-1)) : x=y := by
  have e := (div_eq_div_iff (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)).mp m
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y)*(w-1)=0 by linear_combination -e)).resolve_right
  exact sub_ne_zero.mpr h

lemma avoid {K : Type} [Field K] {x w : K} (a : x ≠ 1) (b : x ≠ 0) (h : w ≠ 1) :
    (w*x-1)/(x-1) ≠ 1 ∧ (w*x-1)/(x-1) ≠ w := by
  have c := sub_ne_zero.mpr a
  constructor
  · intro e
    have f := (div_eq_iff c).mp e
    exact (sub_ne_zero.mpr h) ((mul_eq_zero.mp
      (show (w-1)*x = 0 by linear_combination f)).resolve_right b)
  · intro e
    have f := (div_eq_iff c).mp e
    exact h (by linear_combination f)

/-- A fractional linear map avoiding two further roots gives the cardinality bound. -/
lemma root_count {α : Type} {K : Type} [Field K] (w : K) (h : w ≠ 1)
    (A : Finset α) (g : ℕ) (p : 0 < g) (z : α → K)
    (a : ∀ i ∈ A, z i ≠ 1 ∧ z i ≠ 0)
    (b : Set.InjOn z ↑(A)) (u : w^g = 1)
    (v : ∀ i ∈ A, ((w*z i-1)/(z i-1))^g=1) : A.card+2 ≤ g := by
  let f (i : α) := (w*z i-1)/(z i-1)
  let F := (A).image f
  have inj : Set.InjOn f ↑(A) := by
    intro i hi j hj eq
    exact b hi hj (mobius w h (a i hi).1 (a j hj).1 eq)
  have no1 : (1:K) ∉ F := by
    intro t
    obtain ⟨i,hi,e⟩ := mem_image.mp t
    exact (avoid (a i hi).1 (a i hi).2 h).1 e
  have no2 : w ∉ insert 1 F := by
    intro t
    obtain ⟨i,hi,e⟩ := mem_image.mp ((mem_insert.mp t).resolve_left h)
    exact (avoid (a i hi).1 (a i hi).2 h).2 e
  have sub : insert w (insert (1:K) F) ⊆ nthRootsFinset g 1 := by
    intro t mt
    apply (mem_nthRootsFinset p _).mpr
    rcases mem_insert.mp mt with rfl|mt
    · exact u
    rcases mem_insert.mp mt with rfl|mt
    · exact one_pow _
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mt
    exact v i hi
  have cnt := card_le_card sub
  rw [card_insert_of_notMem no2,card_insert_of_notMem no1,
    show #F=A.card from card_image_of_injOn inj,nthRootsFinset_def] at cnt
  exact cnt.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots g (1:K)))

/-- A single exponent preserves all relations between products of powers of n and q. -/
lemma least_period {K : Type} [Field K] {q n d : ℕ} [Fact q.Prime] [CharP K q]
    (e : ∀ x : K, x^d=1 → (x-1)^n=x^n-1)
    (u : ℕ) (pu : 1 < n^u) (a : d ∣ n^u - 1) :
    ∃ L : ℕ, d ∣ L ∧ L ∣ n^u-1 ∧
      (∀ x : K, x^d=1 → x≠1 → (x-1)^L=1) ∧
      (∀ i j k l : ℕ, n^i*q^j ≡ n^k*q^l [MOD d] → n^i*q^j ≡ n^k*q^l [MOD L]) := by
  let P (b : ℕ) := d ∣ b ∧ ∀ x : K, x^d=1 → x≠1 → (x-1)^b=1
  have ok : P (n^u-1) := by
    refine ⟨a,fun x hx h => ?_⟩
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [←pow_succ,Nat.sub_add_cancel pu.le,one_mul,repeat_root e _ x hx,fix_one pu.le x hx a]
  have ex : ∃ b, 0 < b ∧ P b := ⟨_,by omega,ok⟩
  let L := Nat.find ex
  have hL : 0 < L ∧ P L := Nat.find_spec ex
  have least {b : ℕ} (hb : P b) : L ∣ b := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra h
    apply Nat.find_min ex (Nat.mod_lt b hL.1)
    refine ⟨Nat.pos_of_ne_zero h,?_,fun x hx he => ?_⟩
    · rw [Nat.mod_eq_sub_mul_div]
      exact Nat.dvd_sub hb.1 (dvd_mul_of_dvd_left hL.2.1 _)
    · exact (pow_eq_pow_of_modEq (show b%L ≡ b [MOD L] by simp [Nat.ModEq])
        (hL.2.2 _ hx he)).trans (hb.2 _ hx he)
  refine ⟨L,hL.2.1,least ok,hL.2.2,?_⟩
  have mix (i j : ℕ) (x : K) (hx : x^d=1) : (x-1)^(n^i*q^j)=x^(n^i*q^j)-1 := by
    rw [pow_mul,pow_mul,repeat_root e _ x hx,sub_pow_char_pow,one_pow]
  have le (i j k l : ℕ) (m : n^i*q^j ≤ n^k*q^l)
      (h : n^i*q^j ≡ n^k*q^l [MOD d]) : n^i*q^j ≡ n^k*q^l [MOD L] := by
    refine (Nat.modEq_iff_dvd' m).mpr (least ⟨(Nat.modEq_iff_dvd' m).mp h,?_⟩)
    intro x hx he
    apply mul_right_cancel₀ (pow_ne_zero (n^i*q^j) (sub_ne_zero.mpr he))
    rw [←pow_add,Nat.sub_add_cancel m,one_mul,mix _ _ x hx,mix _ _ x hx,pow_eq_pow_of_modEq h hx]
  intro i j k l h
  rcases le_total (n^i*q^j) (n^k*q^l) with m|m
  · exact le _ _ _ _ m h
  · exact (le _ _ _ _ m h.symm).symm

/-- Count the images of every primitive root under the same fractional linear map. -/
lemma field_bound {K : Type} [Field K] {p m T L : ℕ}
    (pp : p.Prime) (pm : p ∣ m) (pm0 : 0 < m) (pt : 1 < T)
    (base : m ∣ T-1) (fail : ¬ m*p ∣ T-1)
    (z : K) (hz : IsPrimitiveRoot z (m*p))
    (orbit : ∀ x : K, x^(m*p)=1 → (x-1)^T=x^T-1)
    (hL : m*p ∣ L) (pL : 0 < L)
    (last : ∀ x : K, x^(m*p)=1 → x ≠ 1 → (x-1)^L=1) :
    m*(p-1)+2 ≤ L / Nat.gcd L (T-1) := by
  let w := z^(T-1)
  let A := range m ×ˢ Ico 1 p
  let a (i : ℕ × ℕ) := i.2+p*i.1
  let r (i : ℕ × ℕ) := z^(a i)
  let g := L / Nat.gcd L (T-1)
  have pT : 0 < T := by omega
  have wp : w ≠ 1 := fun e => fail (hz.dvd_of_pow_eq_one _ e)
  have zp : z ≠ 0 := hz.ne_zero (mul_pos pm0 pp.pos).ne'
  have rpow (i : ℕ × ℕ) : (r i)^(m*p) = 1 := by
    unfold r;rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have wfix : w^p = 1 := by
    unfold w
    rw [←pow_mul]
    exact (hz.pow_eq_one_iff_dvd _).mpr (Nat.mul_dvd_mul_right base p)
  have wt : w^T = w := fix_one pT _ wfix (pm.trans base)
  have dig (i : ℕ × ℕ) (hi : i ∈ A) : 1 ≤ i.2 ∧ i.2 < p ∧ a i % p=i.2 := by
    obtain ⟨h,l⟩ := mem_Ico.mp (mem_product.mp hi).2
    exact ⟨h,l,by unfold a;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]⟩
  have small (i : ℕ × ℕ) (hi : i ∈ A) : a i < m*p := by
    have b := Nat.mul_le_mul_left p (show i.1+1 ≤ m from mem_range.mp (mem_product.mp hi).1)
    have u := (dig i hi).2.1
    rw [mul_comm m p]
    rw [Nat.mul_succ] at b
    unfold a
    omega
  have inj : Set.InjOn r ↑A := by
    intro i hi j hj e
    have eq := hz.pow_inj (small i hi) (small j hj) e
    have u : i.2=j.2 := by rw [← (dig i hi).2.2,eq,(dig j hj).2.2]
    unfold a at eq
    rw [u] at eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left pp.pos (Nat.add_left_cancel eq)) u
  have good (i : ℕ × ℕ) (hi : i ∈ A) : r i ≠ 1 ∧ r i ≠ 0 :=
    ⟨hz.pow_ne_one_of_pos_of_lt (by have := (dig i hi).1;unfold a;omega) (small i hi),
      pow_ne_zero _ zp⟩
  have pg : 0 < g := Nat.div_pos
    (Nat.le_of_dvd pL (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pL)
  have dg : L ∣ (T-1)*g := by
    obtain ⟨t,ht⟩ := Nat.gcd_dvd_right L (T-1)
    refine ⟨t,?_⟩
    calc
      _ = (Nat.gcd L (T-1)*t)*g := congrArg (· * g) ht
      _ = (g*Nat.gcd L (T-1))*t := by ring
      _ = _ := by rw [show g*Nat.gcd L (T-1)=L from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have wg : w^g = 1 := by
    unfold w
    rw [←pow_mul]
    exact (hz.pow_eq_one_iff_dvd _).mpr (hL.trans dg)
  rw [←show A.card=m*(p-1) by unfold A;rw [card_product,card_range,Nat.card_Ico]]
  refine root_count w wp A g pg r good inj wg ?_
  intro i hi
  have x := rpow i
  have rn := sub_ne_zero.mpr (good i hi).1
  have ca : (a i).Coprime p := by
    rw [Nat.coprime_comm,pp.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero,(dig i hi).2.2]
    exact (show 0 < i.2 from (dig i hi).1).ne'
  obtain ⟨j,_,hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime ca pp.one_lt
  have iter (b : ℕ) : (r i)^(T^b)=w^(a i*b)*r i := by
    induction b with
    | zero => simp
    | succ b ih =>
      have one : z^T=w*z := by unfold w;rw [←pow_succ,Nat.sub_add_cancel pT]
      rw [pow_succ,pow_mul,ih,mul_pow,←pow_mul,mul_comm _ T,pow_mul,wt,Nat.mul_succ,
        pow_add,mul_assoc]
      congr 1
      unfold r
      rw [←pow_mul,mul_comm,pow_mul,one,mul_pow]
  have tr : (w*r i-1)/(r i-1) = (r i-1)^(T^j-1) := by
    apply (div_eq_iff rn).mpr
    have eq : a i*j ≡ 1 [MOD p] := by rw [Nat.ModEq,hj,Nat.mod_eq_of_lt pp.one_lt]
    rw [←pow_succ,Nat.sub_add_cancel (pow_pos pT _),repeat_root orbit j _ x,iter,
      pow_eq_pow_of_modEq eq wfix,pow_one]
  obtain ⟨t,ht⟩ := dg
  rw [tr,←pow_mul,←times pT j,mul_assoc,ht,mul_comm L t,←mul_assoc,mul_comm _ L,pow_mul,
    last _ x (good i hi).1,one_pow]

/-- Failure forces a large index for a divisor of n^(2p)−1 in every residue characteristic. -/
lemma period_bound {n p k q : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hk : 1 ≤ k) (cop : n.Coprime p)
    (base : p^k ∣ n^2-1) (fail : ¬ p^(k+1) ∣ n^2-1)
    (l : ((X : (ZMod n)[X]) ^ (p^(k+1)) - 1) ^ n.minFac ∣
      (X - 1) ^ n - (X ^ n - 1)) (hq : q.Prime) (m : q ∣ n)
    : ∃ L : ℕ, p^(k+1) ∣ L ∧ L ∣ n^(2*p)-1 ∧
      (∀ i j b c : ℕ, n^i*q^j ≡ n^b*q^c [MOD p^(k+1)] → n^i*q^j ≡ n^b*q^c [MOD L]) ∧
      p^k*(p-1)+2 ≤ L / Nat.gcd L (n^2-1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨z,hz⟩ := prim q _ ((cop.of_dvd_left m).pow_right (k+1))
  have t := (cycle hn hp hk base).2
  have e : ∀ x : K, x^(p^(k+1)) = 1 → (x-1)^n = x^n-1 := at_root m l
  rw [←pow_mul] at t
  have pu := Nat.one_lt_pow (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp.ne_zero) hn
  obtain ⟨L,hL,u,v,b⟩ := least_period e _ pu t
  have pL : 0 < L := Nat.pos_of_dvd_of_pos u (by omega)
  refine ⟨L,hL,u,b,?_⟩
  rw [pow_succ p k] at hz fail e hL v
  exact field_bound hp (by simpa using pow_dvd_pow p hk) (pow_pos hp.pos _)
    (by nlinarith : 1 < n^2) base fail z hz (repeat_root e 2) hL pL v

/-- Taking the q-th power removes perturbations by q when q² vanishes. -/
lemma nil_lift {R : Type} [CommRing R] {q : ℕ} (hq : q.Prime)
    (zero : (q:R)^2 = 0) (x y : R) : (x+q*y)^q=x^q := by
  have t := add_pow_prime_pow_eq hq x ((q:R)*y) 1
  rw [pow_one,mul_pow,pow_eq_zero_of_le hq.two_le zero,zero_mul,add_zero] at t
  rw [show (q:R)*x*(q*y) = (q:R)^2*(x*y) by ring,zero,zero_mul,zero_mul,add_zero] at t
  exact t

lemma lift_link {R : Type} [CommRing R] {q n : ℕ} (hq : q.Prime)
    (zero : (q:R)^2 = 0) (div : q ∣ n) (x : R) : (x^q-1)^n=((x-1)^n)^q := by
  have t := add_pow_prime_pow_eq hq (x-1) 1 1
  rw [pow_one,sub_add_cancel,one_pow,mul_one,mul_assoc (q:R)] at t
  obtain ⟨y,e⟩ : ∃ y : R, x^q-1=(x-1)^q+q*y := by
    refine ⟨(x-1)*∑ k ∈ Ioo 0 q, (x-1)^(k-1)*(1:R)^(q-k-1)*(↑(q.choose k / q)),?_⟩
    linear_combination t
  rw [e,←pow_mul,mul_comm n,pow_mul]
  obtain ⟨d,rfl⟩ := div
  rw [pow_mul,pow_mul ((x-1)^q),nil_lift hq zero]

lemma full_eval {R : Type} [CommRing R] {n d : ℕ}
    (f : ZMod n →+* R) (l : ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣
      (X - 1) ^ n - (X ^ n - 1)) (x : R) (hx : x^d=1) :
    (x-1)^n=x^n-1 := by
  have a := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x l (by
    simp [eval₂_pow,hx,Nat.minFac_pos n |>.ne'])
  simpa [eval₂_pow,sub_eq_zero] using a

/-- Descend from exponent n to exponent q over the ring modulo q². -/
lemma vertical {n d q : ℕ} (hn : 1 < n) (pd : 0 < d) (cop : n.Coprime d)
    (l : ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣
      (X - 1) ^ n - (X ^ n - 1)) (hq : q.Prime) (m : q^2 ∣ n) :
    ((X : (ZMod (q^2))[X])^d-1) ∣ (X-1)^q-(X^q-1) := by
  let I := Ideal.span ({(X : (ZMod (q^2))[X])^d-1} : Set ((ZMod (q^2))[X]))
  let R := (ZMod (q^2))[X] ⧸ I
  let π : (ZMod (q^2))[X] →+* R := Ideal.Quotient.mk I
  let x := π X
  let f : ZMod n →+* R := (π.comp C).comp (ZMod.castHom m (ZMod (q^2)))
  have xpow : x^d = 1 := by
    have t : π (X^d-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr dvd_rfl)
    simpa only [map_sub,map_pow,map_one,sub_eq_zero] using t
  have nil : (q:R)^2=0 := by
    have t := congrArg (π.comp C) (ZMod.natCast_self (q^2))
    rw [map_natCast,map_zero,Nat.cast_pow] at t
    exact t
  let a := n^(d.totient-1)
  have fix : (x^a)^n=x := by
    have e : a*n=n^d.totient := by
      unfold a
      rw [←pow_succ,Nat.sub_add_cancel (Nat.totient_pos.mpr pd)]
    rw [←pow_mul,e]
    have pa : 0 < n^d.totient := pow_pos (by omega) _
    obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' pa).mp (Nat.ModEq.pow_totient cop).symm
    calc
      _ = x^(1+d*t) := by congr 1;omega
      _ = _ := by rw [pow_add,pow_one,pow_mul,xpow,one_pow,mul_one]
  have y : (x^a)^d=1 := by rw [←pow_mul,mul_comm,pow_mul,xpow,one_pow]
  have v : ((x^a)^q)^d=1 := by rw [←pow_mul,mul_comm,pow_mul,y,one_pow]
  have b := full_eval f l _ v
  rw [lift_link hq nil ((dvd_pow_self q (by decide : 2 ≠ 0)).trans m),
    full_eval f l _ y,fix,←pow_mul,mul_comm q n,pow_mul,fix] at b
  apply Ideal.mem_span_singleton.mp
  change _ ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π _ = 0
  simpa only [map_sub,map_pow,map_one,sub_eq_zero] using b

/-- Remove one Frobenius factor over the prime field. -/
lemma cofactor {n d q : ℕ} (cop : n.Coprime d)
    (l : ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣
      (X - 1) ^ n - (X ^ n - 1)) (hq : q.Prime) (m : q ∣ n) :
    ((X : (ZMod q)[X])^d-1) ∣ (X-1)^(n/q) - (X^(n/q)-1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ne : (d:ZMod q) ≠ 0 := fun t => hq.dvd_iff_not_coprime.mp
    ((ZMod.natCast_eq_zero_iff _ _).mp t) (cop.of_dvd_left m)
  have sq : Squarefree ((X : (ZMod q)[X])^d-1) := by
    simpa using (separable_X_pow_sub_C (1:ZMod q) ne one_ne_zero).squarefree
  have u := Polynomial.map_dvd (ZMod.castHom m (ZMod q))
    ((dvd_pow_self _ (Nat.minFac_pos n).ne').trans l)
  simp only [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X] at u
  rw [←sq.dvd_pow_iff_dvd hq.ne_zero,sub_pow_char (p:=q),sub_pow_char (X^(n/q) : (ZMod q)[X]) 1 (p:=q),one_pow,
    ←pow_mul,←pow_mul,Nat.div_mul_cancel m]
  exact u

/-- The linear coefficient survives and the leading terms cancel. -/
lemma width {a d r : ℕ} (hr : 1 < r) (h : 1 < a) (ne : ¬ r ∣ a)
    (l : ((X : (ZMod r)[X])^d-1) ∣ (X-1)^a - (X^a-1)) :
    d < a := by
  let _ : Fact (1 < r) := ⟨hr⟩
  let D : (ZMod r)[X] := (X-1)^a - (X^a-1)
  have nz : D ≠ 0 := by
    intro e
    have u := congrArg (fun g : (ZMod r)[X] => g.coeff 1) e
    unfold D at u
    change ((X-1 : (ZMod r)[X])^a - (X^a-1)).coeff 1 = 0 at u
    rw [show (X - 1 : (ZMod r)[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_sub,coeff_X_add_C_pow,coeff_sub,coeff_X_pow,coeff_one,
      if_neg h.ne,if_neg (by decide : (1:ℕ) ≠ 0),sub_zero,sub_zero,Nat.choose_one_right] at u
    have unit : IsUnit ((-1 : ZMod r)^(a-1)) := (isUnit_one.neg).pow _
    exact ne ((ZMod.natCast_eq_zero_iff a r).mp (unit.mul_right_eq_zero.mp u))
  have m : Monic ((X : (ZMod r)[X])^d-1) := by
    by_cases t : d=0
    · simp [t] at l
      exact (nz l).elim
    simpa using monic_X_pow_sub_C (1:ZMod r) t
  have b : D.natDegree ≤ a-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    unfold D
    rw [show (X - 1 : (ZMod r)[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_sub,coeff_X_add_C_pow,coeff_sub,coeff_X_pow,coeff_one,
      if_neg (by omega : j ≠ 0),sub_zero]
    by_cases t : a=j
    · subst j; simp
    · simp [Ne.symm t, Nat.choose_eq_zero_of_lt (by omega : a < j)]
  obtain ⟨u,e⟩ := l
  have hu : u ≠ 0 := fun z => nz (by simpa [D,z] using e)
  unfold D at b
  rw [e,m.natDegree_mul' hu,show ((X : (ZMod r)[X])^d-1).natDegree=d by
      simpa using (natDegree_X_pow_sub_C (n:=d) (r:=(1:ZMod r)))] at b
  omega

lemma product_of_local {d e n : ℕ} (hn : 0 < n)
    (step : ∀ q : ℕ, q.Prime → q ∣ n → q^e ≡ 1 [MOD d]) :
    n^e ≡ 1 [MOD d] := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => rw [one_pow]
  | prime a h => exact step a h dvd_rfl
  | mul a b ha hb =>
    have a' := ha (Nat.pos_of_mul_pos_right hn)
      (fun q h w => step q h (dvd_mul_of_dvd_left w _))
    have b' := hb (Nat.pos_of_mul_pos_left hn)
      (fun q h w => step q h (dvd_mul_of_dvd_right w _))
    simpa [mul_pow] using a'.mul b'

/-- At least one prime divisor must fail the congruence with exponent 2(p−1). -/
lemma foreign {n p k : ℕ} (hn : 1 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (base : p^k ∣ n^2-1) (fail : ¬ p^(k+1) ∣ n^2-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ p^(k+1) ∣ q^(2*(p-1))-1 := by
  by_contra! h
  have b : n^(2*(p-1)) ≡ 1 [MOD p^(k+1)] := by
    apply product_of_local (by omega)
    exact fun q hq hqn => ((Nat.modEq_iff_dvd' (pow_pos hq.pos _)).mpr (h q hq hqn)).symm
  have t := ((Nat.modEq_iff_dvd' (by positivity : 0 < (n^2)^p)).mpr (cycle hn hp hk base).2).symm
  rw [pow_mul] at b
  have z := b.mul_right (n^2)
  rw [←pow_succ,Nat.sub_add_cancel hp.pos,one_mul] at z
  exact fail ((Nat.modEq_iff_dvd' (by positivity : 0 < n^2)).mp (t.symm.trans z))

lemma cofactor_width {n d q : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (cop : n.Coprime d) (l : ((X : (ZMod n)[X]) ^ d - 1) ^ n.minFac ∣
      (X - 1) ^ n - (X ^ n - 1)) (hq : q.Prime) (m : q ∣ n) (t : ¬ q^2 ∣ n) :
    d < n/q := by
  have e := Nat.mul_div_cancel' m
  have p : 1 < n/q := by
    by_contra! h
    interval_cases b : n/q
    · rw [mul_zero] at e
      omega
    · rw [mul_one] at e
      exact hc (e ▸ hq)
  have z : ¬ q ∣ n/q := fun w => t (by rw [sq]; exact e ▸ Nat.mul_dvd_mul_left q w)
  exact width hq.one_lt p z (cofactor cop l hq m)

/-- Read the signed binomial sums as coefficients in the cyclic group algebra. -/
lemma residue_sum {r d a : ℕ}
    (h : ((X : (ZMod r)[X])^d-1) ∣ (X-1)^a-(X^a-1)) (b : ZMod d) :
    (∑ i ∈ range (a+1), if (i : ZMod d)=b then (-1 : ZMod r)^(i+a) * (a.choose i : ZMod r)
      else 0) = (if (a : ZMod d)=b then 1 else 0) - (if (0 : ZMod d)=b then 1 else 0) := by
  let R := AddMonoidAlgebra (ZMod r) (ZMod d)
  let x : R := AddMonoidAlgebra.single 1 1
  have powx (i : ℕ) : x^i=AddMonoidAlgebra.single (i : ZMod d) 1 := by
    unfold x
    rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,mul_one,one_pow]
  have hd : x^d=1 := by rw [powx,ZMod.natCast_self,AddMonoidAlgebra.one_def]
  have u := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap (ZMod r) R) x h
    (by simp [eval₂_pow,hd])
  have v : (x-1)^a=x^a-1 := by simpa [eval₂_pow,sub_eq_zero] using u
  rw [sub_pow] at v
  have t (i : ℕ) : (-1:R)^(i+a)*x^i*(1:R)^(a-i)*(a.choose i : R) =
      AddMonoidAlgebra.single (i : ZMod d) ((-1 : ZMod r)^(i+a) * (a.choose i : ZMod r)) := by
    rw [one_pow,mul_one,powx,AddMonoidAlgebra.one_def,←AddMonoidAlgebra.single_neg,
      AddMonoidAlgebra.single_pow,smul_zero,AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,zero_add,add_zero,mul_one]
  simp_rw [t] at v
  rw [powx,AddMonoidAlgebra.one_def] at v
  have t' := congrArg AddMonoidAlgebra.coeff v
  rw [AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_sub] at t'
  have w := congrArg (fun y : ZMod d →₀ ZMod r => y b) t'
  simpa only [Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,Finsupp.sub_apply] using w

/-- Divide an equation by q and pass from modulus q² to modulus q. -/
lemma cancel_prime {q : ℕ} (hq : q.Prime)
    (x : ZMod (q^2)) (h : q*x=0) :
    ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) x = 0 := by
  let _ : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have d : q^2 ∣ q*x.val := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
    exact h
  have d' : q*q ∣ q*x.val := (sq q) ▸ d
  nth_rw 1 [←ZMod.natCast_zmod_val x]
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hq.pos d'

lemma binom_sign {q : ℕ} (hq : q.Prime) (i : ℕ) (hi : i < q) :
    ((q-1).choose i : ZMod q) = (-1 : ZMod q)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := Nat.choose_succ_succ (q-1) i
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hq.pos] at e
    have v := (ZMod.natCast_eq_zero_iff _ _).mpr (hq.dvd_choose_self (Nat.succ_ne_zero i) hi)
    rw [e,Nat.cast_add,ih (by omega)] at v
    rw [pow_succ]
    linear_combination v

/-- An interior signed binomial coefficient divided by q gives the reciprocal of its index. -/
lemma term {q : ℕ} (hq : q.Prime) (oq : Odd q) (i : ℕ) (a : 0 < i) (b : i < q) :
    (-1 : ZMod q)^(i+q) * (↑(q.choose i / q) : ZMod q) = (i : ZMod q)⁻¹ := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ni : (i : ZMod q) ≠ 0 := fun t => Nat.not_dvd_of_pos_of_lt a b
    ((ZMod.natCast_eq_zero_iff _ _).mp t)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have t := Nat.add_one_mul_choose_eq (q-1) j
  rw [Nat.sub_add_cancel hq.pos] at t
  have v : q.choose (j+1) / q * (j+1) = (q-1).choose j := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [←mul_assoc,Nat.mul_div_cancel' (hq.dvd_choose_self a.ne' b),t]
  have z := congrArg (fun i : ℕ => (i : ZMod q)) v
  simp only [Nat.cast_mul,binom_sign hq j (by omega)] at z
  apply mul_right_cancel₀ ni
  rw [mul_assoc,z,inv_mul_cancel₀ ni,pow_add _ (j+1),oq.neg_one_pow,pow_succ]
  have s : ((-1 : ZMod q)^j)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];simp
  linear_combination s

/-- Every residue class has vanishing reciprocal sum, with inverse of zero equal to zero. -/
lemma reciprocal {q d : ℕ} (hq : q.Prime) (oq : Odd q)
    (h : ((X : (ZMod (q^2))[X])^d-1) ∣ (X-1)^q-(X^q-1)) (b : ZMod d) :
    (∑ i ∈ range q, if (i : ZMod d)=b then (i : ZMod q)⁻¹ else 0) = 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let R := ZMod (q^2)
  let f (i : ℕ) := if (i : ZMod d)=b then (-1:R)^(i+q) * (q.choose i : R) else 0
  let g (i : ℕ) := if (i : ZMod d)=b then (-1:R)^(i+q) * (↑(q.choose i / q) : R) else 0
  have m := residue_sum h b
  change ∑ i ∈ range (q+1), f i = _ at m
  have start : f 0 = -(if (0 : ZMod d)=b then 1 else 0) := by
    unfold f;by_cases e : (0 : ZMod d)=b <;> simp [oq.neg_one_pow,e]
  have stop : f q = (if (q : ZMod d)=b then 1 else 0) := by
    unfold f;simp [pow_add,oq.neg_one_pow]
  let s := (range q).erase 0
  have zero : ∑ i ∈ s, f i = 0 := by
    rw [sum_range_succ,←add_sum_erase _ f (mem_range.mpr hq.pos),start,stop] at m
    unfold s
    linear_combination m
  have vanish : (q:R)*(∑ i ∈ s, g i)=0 := by
    rw [mul_sum,←zero]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨a,c⟩ := mem_erase.mp hi
    have t := Nat.mul_div_cancel' (hq.dvd_choose_self a (mem_range.mp c))
    unfold f g
    split
    · rw [mul_left_comm,←Nat.cast_mul,t]
    · rw [mul_zero]
  have v := cancel_prime hq _ vanish
  rw [map_sum] at v
  rw [←add_sum_erase _ _ (mem_range.mpr hq.pos)]
  simp only [Nat.cast_zero,inv_zero,ite_self,zero_add]
  refine Eq.trans ?_ v
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨a,c⟩ := mem_erase.mp hi
  unfold g
  split
  · rw [map_mul,map_pow,map_neg,map_one,map_natCast,term hq oq i (Nat.pos_of_ne_zero a)
      (mem_range.mp c)]
  · rw [map_zero]

/-- Local lift from the vanishing of the reciprocal sums at one prime. -/
def H1 : Prop :=
  ∀ q p j : ℕ, q.Prime → p.Prime → q.Coprime p →
    ((p = 2 ∧ 3 ≤ j) ∨ (3 ≤ p ∧ 1 ≤ j)) →
    p^(j+1) < q → p^(q-1) ≡ 1 [MOD q^2] →
    p^j ∣ q^(2*(p-1))-1 →
    (∀ b : ZMod (p^(j+1)), (∑ i ∈ range q,
      if (i : ZMod (p^(j+1)))=b then (i : ZMod q)⁻¹ else 0) = 0) →
    p^(j+1) ∣ q^(2*(p-1))-1

/-- Find one prime at which every divisor preserving the power relations has small index. -/
def H2 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → n.Coprime p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p^k ∣ n^2-1 → ¬ p^(k+1) ∣ n^2-1 →
    p^(n-1) ≡ 1 [MOD n] →
    (p^(k+1)+1)*n.minFac ≤ n →
    (Odd n → (p^(k+1)+2)*n.minFac ≤ n) →
    let d := p^(k+1)
    let e := 2*(p-1)
    (∃ a : ℕ, a.Prime ∧ a ∣ n ∧ ¬ a^2 ∣ n ∧ ¬ d ∣ a^e-1) →
    (∀ q : ℕ, q.Prime → q^2 ∣ n → d < q ∧ d ∣ q^e-1 ∧ p^(q-1) ≡ 1 [MOD q^2]) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → d < n/q) →
    (∀ q : ℕ, q.Prime → q ∣ n → ∀ b : ZMod d,
      (∑ i ∈ range (n/q+1), if (i : ZMod d)=b then
        (-1 : ZMod q)^(i+n/q) * ((n/q).choose i : ZMod q) else 0) =
        (if (↑(n/q) : ZMod d)=b then 1 else 0) - (if (0 : ZMod d)=b then 1 else 0)) →
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ∀ L : ℕ, d ∣ L → L ∣ n^(2*p)-1 →
      (∀ i j b c : ℕ, n^i*q^j ≡ n^b*q^c [MOD d] → n^i*q^j ≡ n^b*q^c [MOD L]) →
      L / Nat.gcd L (n^2-1) ≤ p^k*(p-1)+1

lemma base_two {q : ℕ} (h : q.Coprime 2) : 2^3 ∣ q^2-1 := by
  have a : Odd q := Nat.odd_iff.mpr (by
    have t : ¬ 2 ∣ q := fun t => Nat.prime_two.dvd_iff_not_coprime.mp t h.symm
    omega)
  obtain ⟨k,rfl⟩ := a
  rcases Nat.even_or_odd k with ⟨i,t⟩|⟨i,t⟩
  · subst k;refine ⟨2*i^2+i,?_⟩
    apply Nat.sub_eq_of_eq_add
    ring
  · subst k;refine ⟨2*i^2+3*i+1,?_⟩
    apply Nat.sub_eq_of_eq_add
    ring

lemma lower_period {R : Type} [CommRing R] {a b : ℕ} (s : a ∣ b) :
    ((X : R[X])^a-1) ∣ X^b-1 := by
  obtain ⟨j,rfl⟩ := s
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow ((X : R[X])^a) 1 j

/-- Apply the local lift at each successive period for the same repeated prime. -/
lemma repeat_prime (local_step : H1) {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q.Coprime p) (caseP : (p=2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k))
    (test : p^(q-1) ≡ 1 [MOD q^2])
    (pol : ((X : (ZMod (q^2))[X])^(p^(k+1))-1) ∣ (X-1)^q - (X^q-1)) :
    p^(k+1) < q ∧ p^(k+1) ∣ q^(2*(p-1))-1 := by
  have z : p^(k+1) < q := width (by nlinarith [hq.one_lt]) hq.one_lt
    (Nat.not_dvd_of_pos_of_lt hq.pos (by nlinarith [hq.one_lt])) pol
  have three : 2 < q := (show 2 ≤ p^(k+1) from hp.two_le.trans
    (Nat.le_self_pow (by omega) _)).trans_lt z
  have oq := hq.odd_of_ne_two three.ne'
  have first : p^(if p=2 then 3 else 1) ∣ q^(2*(p-1))-1 := by
    split
    · rename_i t;subst p;exact base_two h
    · have a := Nat.ModEq.pow_card_sub_one_eq_one hp h
      have b := a.pow 2
      rw [←pow_mul,mul_comm (p-1),one_pow] at b
      rw [pow_one]
      exact (Nat.modEq_iff_dvd' (pow_pos hq.pos _)).mp b.symm
  refine ⟨z,?_⟩
  have run (i : ℕ) (li : (if p=2 then 3 else 1) ≤ i) (hi : i ≤ k+1) :
      p^i ∣ q^(2*(p-1))-1 := by
    induction i,li using Nat.le_induction with
    | base => exact first
    | succ j lj ih =>
      have s : p^(j+1) ∣ p^(k+1) := pow_dvd_pow p hi
      apply local_step q p j hq hp h _ ((Nat.le_of_dvd (pow_pos hp.pos _) s).trans_lt z)
        test (ih (by omega)) (reciprocal hq oq ((lower_period s).trans pol))
      split at lj <;> omega
  exact run _ (by split <;> omega) le_rfl

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1.H4 := by
  intro h1 h2 n p k hn hc hp hcop caseP base size odd _ test w l
  have cop := hcop.pow_right (k+1)
  have hk : 1 ≤ k := by omega
  have repeated (q : ℕ) (hq : q.Prime) (u : q^2 ∣ n) :
      p^(k+1) < q ∧ p^(k+1) ∣ q^(2*(p-1))-1 ∧ p^(q-1) ≡ 1 [MOD q^2] := by
    have m := (dvd_pow_self q (by decide : 2 ≠ 0)).trans u
    have a := repeat_prime h1 hq hp (hcop.of_dvd_left m) caseP (w q hq u)
      (vertical hn (pow_pos hp.pos _) cop l hq u)
    exact ⟨a.1,a.2,w q hq u⟩
  by_contra fail
  obtain ⟨a,ha,div,t⟩ := foreign hn hp hk base fail
  have once : ¬ a^2 ∣ n := fun z => t (repeated a ha z).2.1
  obtain ⟨q,hq,m,b⟩ := h2 n p k hn hc hp hcop caseP base fail test size odd
    ⟨a,ha,div,once,t⟩ repeated (fun _ => cofactor_width hn hc cop l) (fun _ h m =>
      residue_sum (cofactor cop l h m))
  obtain ⟨L,hL,u,v,large⟩ := period_bound hn hp hk hcop base fail l hq m
  have small := b L hL u v
  omega
end OMA.R_wp_agrawal_s_conjecture_R1_H4_R3
