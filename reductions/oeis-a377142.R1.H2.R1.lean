import OMAReductions.R_oeis_a377142_R1

-- Reduction oeis-a377142.R1.H2.R1 of step oeis-a377142.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a377142_R1_H2_R1

open OMA.S_oeis_a377142
open Finset
open scoped Classical

/- Write M = 2^p - 1 for an odd prime p. The first count ignores all
   prime divisors above the cube root, so it can include composites.
   If a composite survives then it has exactly two prime factors x < y.
   Each is 1 mod 2p, and their residues mod 8 are 1 and 7 in some order.
   Writing x = 2pu+1 and y = 2pv+1 turns the exceptional cases into the
   indicated representations of (2^(p-1) - 1)/p. The identity exact_count
   is unconditional. The two quantitative bounds are separate hypotheses,
   with a gap of n/2 to supply unboundedly many distinct terms. -/

private lemma factor_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ 2^p-1) : orderOf (2 : ZMod q) = p := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide)
  have he : (2 : ZMod q)^p = 1 := by
    have := (ZMod.natCast_eq_natCast_iff 1 (2^p) q).mpr ((Nat.modEq_iff_dvd' h2).mpr hd)
    simpa using this.symm
  apply ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one he)).resolve_left
  rw [orderOf_eq_one_iff]
  have h : (1 : ZMod q) ≠ 0 := one_ne_zero
  intro a
  apply h
  linear_combination a

private lemma order_factor {p q : ℕ} (h : orderOf (2 : ZMod q) = p) :
    q ∣ 2^p-1 := by
  have h2 : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide)
  apply (Nat.modEq_iff_dvd' h2).mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,← h,pow_orderOf_eq_one]

private lemma factor_shape {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hd : q ∣ 2^p-1) :
    (q % 8 = 1 ∨ q % 8 = 7) ∧ ∃ u : ℕ, 0 < u ∧ q = 2*p*u+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have odd := hp.odd_of_ne_two (by omega)
  have ho := factor_order hp hq hd
  have hpow : (2 : ZMod q)^p = 1 := by rw [← ho, pow_orderOf_eq_one]
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro h
    apply hne
    simpa only [h,Nat.cast_ofNat] using ZMod.natCast_self q
  have pd : p ∣ q-1 := by
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have td : 2 ∣ q-1 := by
    have := hq.odd_of_ne_two hq2
    rw [Nat.odd_iff] at this
    omega
  obtain ⟨u,hu⟩ := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd td pd
  have hq1 := hq.one_lt
  refine ⟨(ZMod.exists_sq_eq_two_iff hq2).mp ?_, u, ?_, by omega⟩
  · obtain ⟨n,hn⟩ := odd
    refine ⟨(2 : ZMod q)^(n+1), ?_⟩
    rw [← pow_add, show n+1+(n+1) = p+1 by omega, pow_succ, hpow, one_mul]
  · by_contra! ha
    rw [show u = 0 by omega, mul_zero] at hu
    omega

-- Three or more factors would force the least one's cube to be at most M.
private lemma rough_split {p M : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : M = 2^p-1)
    (hr : ∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3)
    (hn : ¬M.Prime) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ 2^p ≤ x^3 ∧ M = x*y := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp3
  have hm : 1 < M := by omega
  let x := M.minFac
  have hx : x.Prime := Nat.minFac_prime hm.ne'
  have dx : x ∣ M := Nat.minFac_dvd M
  have cx := hr x hx (factor_order hp hx (hM ▸ dx))
  obtain ⟨y,hy⟩ := dx
  have xy : x ≤ y := by
    have b : x^2 ≤ M := Nat.minFac_sq_le_self (by omega) hn
    rw [sq,hy] at b
    exact Nat.le_of_mul_le_mul_left b hx.pos
  have py : y.Prime := by
    by_contra h
    have hy' : 1 < y := hx.one_lt.trans_le xy
    have yy := Nat.minFac_sq_le_self (show 0 < y by omega) h
    have le : x ≤ y.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hy'.ne').two_le
      ((Nat.minFac_dvd y).trans (by rw [hy]; exact dvd_mul_left ..))
    have h₁ : x^2 ≤ y := (Nat.pow_le_pow_left le 2).trans yy
    have h₂ : x^3 ≤ M := by rw [pow_succ',hy]; exact Nat.mul_le_mul_left _ h₁
    omega
  have unequal : x ≠ y := by
    rintro rfl
    have h8 : 8 ∣ 2^p := pow_dvd_pow 2 hp3
    have ax := (factor_shape hp hp3 hx (by rw [← hM,hy];exact dvd_mul_right ..)).1
    have hxx : x*x%8=1 := by rw [Nat.mul_mod]; rcases ax with a|a <;> rw [a]
    omega
  exact ⟨x,y,hx,py,lt_of_le_of_ne xy unequal,cx,hy⟩

private lemma eq_product {p u v : ℕ} (hp : 3 ≤ p) :
    2^p-1 = (2*p*u+1)*(2*p*v+1) ↔ 2^(p-1) = 1+p*(u+v+2*p*u*v) := by
  have he : (2:ℕ)^p = 2*2^(p-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have id : (2*p*u+1)*(2*p*v+1)+1 = 2*(1+p*(u+v+2*p*u*v)) := by ring
  have := Nat.one_le_pow p 2 (by decide)
  omega

private lemma balanced_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3) ∧ ¬ (2^p-1 : ℕ).Prime ↔
    (∃ u v : ℕ, 0 < u ∧ u < v ∧
        (2*p*u+1).Prime ∧ (2*p*v+1).Prime ∧
        ((4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v)) ∧
        2^p ≤ (2*p*u+1)^3 ∧
        2^(p-1) = 1+p*(u+v+2*p*u*v)) := by
  constructor
  · rintro ⟨hr,hn⟩
    obtain ⟨x,y,hx,hy,hlt,low,prod⟩ := rough_split hp hp3 rfl hr hn
    obtain ⟨mx,u,hu,xu⟩ := factor_shape hp hp3 hx (by rw [prod];exact dvd_mul_right ..)
    obtain ⟨my,v,hv,yv⟩ := factor_shape hp hp3 hy (by rw [prod];exact dvd_mul_left ..)
    have cop : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr
      (hp.odd_of_ne_two (by omega))).pow_left 2
    have congr (a b : ℕ) (h : a = 2*p*b+1) :
        (a%8 = 1 → 4 ∣ b) ∧ (a%8 = 7 → Odd b) := by
      constructor
      · intro ha
        apply cop.dvd_of_dvd_mul_left
        rw [mul_assoc] at h
        omega
      · intro ha
        rw [Nat.odd_iff]
        by_contra! hb
        have z : 2 ∣ p*b := dvd_mul_of_dvd_right (show 2 ∣ b by omega) _
        rw [mul_assoc] at h
        omega
    have sel : (4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v) := by
      have e : x*y%8=7 := by
        have a : 8 ∣ 2^p := pow_dvd_pow 2 hp3
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hp3
        omega
      rw [Nat.mul_mod] at e
      rcases mx with m|m <;> rcases my with k|k
      · rw [m,k] at e; contradiction
      · exact Or.inl ⟨(congr _ _ xu).1 m,(congr _ _ yv).2 k⟩
      · exact Or.inr ⟨(congr _ _ xu).2 m,(congr _ _ yv).1 k⟩
      · rw [m,k] at e; contradiction
    subst x y
    exact ⟨u,v,hu,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_lt_succ hlt),
      hx,hy,sel,low,(eq_product hp3).mp prod⟩
  · rintro ⟨u,v,_,huv,hx,hy,_,low,h⟩
    have prod := (eq_product hp3).mpr h
    have hxy : 2*p*u+1 < 2*p*v+1 :=
      Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left huv (by omega))
    constructor
    · intro q hq horder
      have d := order_factor horder
      rw [prod] at d
      rcases hq.dvd_mul.mp d with d|d
      · rwa [← (hx.dvd_iff_eq hq.ne_one).mp d]
      · rw [← (hy.dvd_iff_eq hq.ne_one).mp d]
        exact low.trans (Nat.pow_le_pow_left hxy.le _)
    · rw [prod]
      exact Nat.not_prime_mul hx.ne_one hy.ne_one


private lemma prime_survives {p : ℕ} (hp : 3 ≤ p) (hm : (2^p-1 : ℕ).Prime) :
    (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3) := by
  intro q hq he
  have h := (hm.dvd_iff_eq hq.ne_one).mp (order_factor he)
  have := hq.two_le
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have s : q+1 ≤ q^2 := by nlinarith [hq.two_le]
  exact le_trans (show 2^p ≤ q^2 by omega) (Nat.pow_le_pow_right hq.pos (by decide))

/-- A counting identity for every cutoff, independent of both estimates. -/
theorem exact_count (n : ℕ) :
    ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3)).card =
    ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (2^p-1 : ℕ).Prime).card +
    ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (∃ u v : ℕ, 0 < u ∧ u < v ∧
        (2*p*u+1).Prime ∧ (2*p*v+1).Prime ∧
        ((4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v)) ∧
        2^p ≤ (2*p*u+1)^3 ∧
        2^(p-1) = 1+p*(u+v+2*p*u*v))).card := by
  let S := ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3))
  have he := Finset.card_filter_add_card_filter_not (s:=S) (fun p => (2^p-1 : ℕ).Prime)
  have prime : (S.filter fun p => (2^p-1 : ℕ).Prime) =
      ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (2^p-1 : ℕ).Prime) := by
    ext p
    simp only [S, mem_filter]
    constructor
    · exact fun ⟨⟨h,hp,_⟩,hm⟩ => ⟨h,hp,hm⟩
    · exact fun ⟨h,hp,hm⟩ => ⟨⟨h,hp,prime_survives (mem_Icc.mp h).1 hm⟩,hm⟩
  have rest : (S.filter fun p => ¬ (2^p-1 : ℕ).Prime) =
      ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (∃ u v : ℕ, 0 < u ∧ u < v ∧
        (2*p*u+1).Prime ∧ (2*p*v+1).Prime ∧
        ((4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v)) ∧
        2^p ≤ (2*p*u+1)^3 ∧
        2^(p-1) = 1+p*(u+v+2*p*u*v))) := by
    ext p
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨h,hp,hr⟩,hn⟩
      exact ⟨h,hp,(balanced_iff hp (mem_Icc.mp h).1).mp ⟨hr,hn⟩⟩
    · rintro ⟨h,hp,hb⟩
      obtain ⟨hr,hn⟩ := (balanced_iff hp (mem_Icc.mp h).1).mpr hb
      exact ⟨⟨h,hp,hr⟩,hn⟩
  rw [prime,rest] at he
  exact he.symm

-- Mersenne construction from Robert Israel's comment at https://oeis.org/A377142
private lemma term_of_prime {p : ℕ} (hp : 3 ≤ p) (hm : (2^p-1 : ℕ).Prime) :
    T (2^(p-1)) := by
  have eq : 2*2^(p-1) = (2:ℕ)^p := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  refine ⟨by positivity, ?_⟩
  rw [eq,Nat.totient_prime hm,Nat.totient_prime_pow Nat.prime_two (by omega : 0 < p)]
  have := hm.two_le
  simp only [Nat.reduceSub, mul_one]
  omega

/-- Lower estimate on the number of odd prime exponents up to 2^n absent
    from orders of 2 at primes under the cube-root threshold. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    2*n ≤ ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3)).card

/-- Upper estimate for representations of the base-two Fermat quotient
    as u + v + 2puv with two balanced prime factors of opposite types. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (∃ u v : ℕ, 0 < u ∧ u < v ∧
        (2*p*u+1).Prime ∧ (2*p*v+1).Prime ∧
        ((4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v)) ∧
        2^p ≤ (2*p*u+1)^3 ∧
        2^(p-1) = 1+p*(u+v+2*p*u*v))).card ≤ 3*n

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1.H2 := by
  rintro low ⟨N,high⟩
  change Set.Infinite {m : ℕ | T m}
  intro hf
  let V := hf.toFinset
  obtain ⟨n,hn,hl⟩ := low (N + 2*V.card + 1)
  have hu := high n (by omega)
  have eq := exact_count n
  have many : V.card < ((Finset.Icc 3 (2^n)).filter fun p : ℕ => p.Prime ∧
      (2^p-1 : ℕ).Prime).card := by omega
  apply many.not_ge
  apply Finset.card_le_card_of_injOn (fun p => 2^(p-1))
  · intro p hp
    obtain ⟨hv,_,hm⟩ := mem_filter.mp hp
    exact hf.mem_toFinset.mpr (term_of_prime (mem_Icc.mp hv).1 hm)
  · intro p hp q hq h
    have a := (mem_Icc.mp (mem_filter.mp hp).1).1
    have b := (mem_Icc.mp (mem_filter.mp hq).1).1
    have : p-1 = q-1 := Nat.pow_right_injective (by decide : 2 ≤ 2) h
    omega

end OMA.R_oeis_a377142_R1_H2_R1
