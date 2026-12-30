import OMAReductions.R_oeis_a223893_R1

-- Reduction oeis-a223893.R1.H2.R2 of step oeis-a223893.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a223893_R1_H2_R2

open Finset

-- Source: Frank M. Jackson's OEIS A223893. See also @para1lel's
-- note 1039382 for the distinction between triples with and without
-- repeated summands, and for the pair-to-finset idiom.
--
-- The tail is equivalent to an adjacent binary statement. For odd n
-- the pair for n-5 or n-7 can be extended even when its summands
-- include the extra prime. Two copies of 5 make 3+7 and two copies
-- of 7 make 3+11.
--
-- For even N use both totals N and N-2. Let R contain odd x below
-- N with x > 2 and every prime divisor greater than x^(2/5).
-- T counts the ordered off-diagonal pairs from R, and M counts a
-- product of two primes paired with a member of R. M accounts
-- exactly for the pairs in T having a composite first entry.
--
-- The two estimates are independent. Their common comparison value
-- is |R|²/N times the sum of A(r)/D(r) at the two totals r. For an
-- odd prime p the classes 0 and r to avoid modulo p coincide when
-- p divides r, leaving p-1 choices instead of p-2. The estimates use
-- only integer arithmetic after clearing denominators.

/-- Lower bound on the adjacent correlations after removing small divisors. -/
def H1 : Prop :=
  ∀ N : ℕ, 200 < N → N%2 = 0 →
    let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
    let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let T := (range N ×ˢ range N).filter fun z => W z.1 z.2 ∧
      z.1^2 < z.1.minFac^5 ∧ z.2^2 < z.2.minFac^5
    R.card^2 * (A N * D (N-2) + A (N-2) * D N) <
      N * D N * D (N-2) * T.card

/-- Upper bound on the contribution from a marked product of two primes. -/
def H2 : Prop :=
  ∀ N : ℕ, 200 < N → N%2 = 0 →
    let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
    let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let M := ((range N ×ˢ range N) ×ˢ range N).filter fun z =>
      let p := z.1.1
      let q := z.1.2
      let y := z.2
      W (p*q) y ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^2 < p^3 ∧ y^2 < y.minFac^5
    N * D N * D (N-2) * (2*M.card) ≤
      R.card^2 * (A N * D (N-2) + A (N-2) * D N)

lemma pair_set (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ a ∈ s, Nat.Prime a) ∧ ∑ a ∈ s, a = p+q := by
  refine ⟨{p,q},?_,?_,?_⟩
  · simp [hd]
  · simp [hp,hq]
  · simp [hd]

lemma triple_set (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ a ∈ s, Nat.Prime a) ∧ ∑ a ∈ s, a = p+q+r := by
  refine ⟨{p,q,r},?_,?_,?_⟩
  · simp [hpq,hpr,hqr]
  · simp [hp,hq,hr]
  · simp [hpq,hpr,hqr,add_assoc]

-- If the prime to be added already occurs, replace the two copies.
lemma twin_lift (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (hr : r = 5 ∨ r = 7) (h : 200 < p+q+r) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ a ∈ s, Nat.Prime a) ∧ ∑ a ∈ s, a = p+q+r := by
  have fix (s : ℕ) (hs : s.Prime) (hh : 200 < r+r+s) :
      ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ a ∈ S, Nat.Prime a) ∧ ∑ a ∈ S, a = r+r+s := by
    rcases hr with rfl|rfl
    · exact triple_set 3 7 s (by decide) (by decide) hs (by decide) (by omega) (by omega)
    · exact triple_set 3 11 s (by decide) (by decide) hs (by decide) (by omega) (by omega)
  by_cases a : p = r
  · rw [show p+q+r = r+r+q by omega]
    exact fix q hq (by omega)
  by_cases b : q = r
  · rw [show p+q+r = r+r+p by omega]
    exact fix p hp (by omega)
  exact triple_set p q r hp hq (by rcases hr with rfl|rfl <;> decide) hd a b

lemma adjacent_suffices
    (cover : ∀ N : ℕ, 196 ≤ N → N%2 = 0 →
      ∃ p q : ℕ, 2 < p ∧ 2 < q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p+q = N ∨ p+q+2 = N))
    (n : ℕ) (hn : 200 < n) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ a ∈ s, Nat.Prime a) ∧ ∑ a ∈ s, a = n := by
  by_cases he : n%2 = 0
  · obtain ⟨p,q,hp',hq',hp,hq,hd,h|h⟩ := cover n (by omega) he
    · rw [← h]
      exact pair_set p q hp hq hd
    · rw [← h]
      exact triple_set p q 2 hp hq (by decide) hd (by omega) (by omega)
  · obtain ⟨p,q,_,_,hp,hq,hd,h|h⟩ := cover (n-5) (by omega) (by omega)
    · rw [show n = p+q+5 by omega]
      exact twin_lift p q 5 hp hq hd (by decide) (by omega)
    · rw [show n = p+q+7 by omega]
      exact twin_lift p q 7 hp hq hd (by decide) (by omega)

-- Conversely a solution at an even argument must use a prime pair.
lemma adjacent_necessary (n : ℕ) (hn : 200 < n) (he : n%2 = 0)
    (h : ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ a ∈ s, Nat.Prime a) ∧ ∑ a ∈ s, a = n) :
    ∃ p q : ℕ, 2 < p ∧ 2 < q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p+q = n ∨ p+q+2 = n) := by
  obtain ⟨s,hc,hp,hs⟩ := h
  have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases cases with h|h|h|h
  · rw [card_eq_zero.mp h,sum_empty] at hs
    omega
  · obtain ⟨p,rfl⟩ := card_eq_one.mp h
    have hu := (hp p (by simp)).eq_two_or_odd
    rw [sum_singleton] at hs
    omega
  · obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp h
    have h₁ := hp p (by simp)
    have h₂ := hp q (by simp)
    simp [hpq] at hs
    have ep := h₁.eq_two_or_odd
    have hq := h₂.eq_two_or_odd
    have lp := h₁.two_le
    have := h₂.two_le
    exact ⟨p,q,by omega,by omega,h₁,h₂,hpq,Or.inl hs⟩
  · obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := card_eq_three.mp h
    have h₁ := hp p (by simp)
    have h₂ := hp q (by simp)
    have h₃ := hp r (by simp)
    simp [hpq,hpr,hqr] at hs
    have ep := h₁.eq_two_or_odd
    have eq := h₂.eq_two_or_odd
    have er := h₃.eq_two_or_odd
    have lp := h₁.two_le
    have lq := h₂.two_le
    have lr := h₃.two_le
    rcases (show p = 2 ∨ q = 2 ∨ r = 2 by omega) with h|h|h
    · exact ⟨q,r,by omega,by omega,h₂,h₃,hqr,Or.inr (by omega)⟩
    · exact ⟨p,r,by omega,by omega,h₁,h₃,hpr,Or.inr (by omega)⟩
    · exact ⟨p,q,by omega,by omega,h₁,h₂,hpq,Or.inr (by omega)⟩

-- The binary rule is exactly equivalent to the original tail.
lemma tail_iff :
    (∀ n : ℕ, 200 < n → 6 < n → ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n) ↔
    (∀ N : ℕ, 200 < N → N%2 = 0 →
      ∃ p q : ℕ, 2 < p ∧ 2 < q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p+q = N ∨ p+q+2 = N)) := by
  constructor
  · exact fun h N hn he => adjacent_necessary N hn he (h N hn (by omega))
  · intro h n hn _
    refine adjacent_suffices ?_ n hn
    intro N hN he
    by_cases hbig : 200 < N
    · exact h N hbig he
    rcases (show N = 196 ∨ N = 198 ∨ N = 200 by omega) with rfl|rfl|rfl
    · exact ⟨3,193,by norm_num⟩
    · exact ⟨5,193,by norm_num⟩
    · exact ⟨3,197,by norm_num⟩

lemma tight_implies_loose (x : ℕ) (hx : 2 < x) (h : x^2 < x.minFac^5) :
    x < x.minFac^3 := by
  have hle : x.minFac^5 ≤ (x.minFac^3)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.minFac_prime (show x ≠ 1 by omega)).pos (by decide)
  exact lt_of_not_ge (fun he => (h.trans_le hle).not_ge (Nat.pow_le_pow_left he 2))

-- The only composites in the tighter sift are products of two
-- primes, possibly equal. The larger factor is below u^(3/2).
lemma balanced (x : ℕ) (hx : 2 < x) (h : x^2 < x.minFac^5) (hn : ¬ x.Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧ v^2 < u^3 ∧ u*v = x := by
  let u := x.minFac
  let v := x/u
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have hxu : u*v = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have huv : u ≤ v := Nat.minFac_le_div (by omega) hn
  have ht : v^2 < u^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (u^2))
    rw [← mul_pow, hxu, ← pow_add]
    exact h
  have hv : v.Prime := by
    by_contra hnv
    have hv0 : 2 ≤ v := hu.two_le.trans huv
    have hd : v.minFac ∣ x := (Nat.minFac_dvd v).trans (by rw [← hxu]; exact dvd_mul_left _ _)
    have hm : u ≤ v.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : v ≠ 1)).two_le hd
    have hh : u^2 ≤ v := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) hnv)
    have hle : u^3 ≤ x := by
      calc
        _ = u*u^2 := by ring
        _ ≤ u*v := Nat.mul_le_mul_left u hh
        _ = x := hxu
    exact (tight_implies_loose x hx h).not_ge hle
  exact ⟨u,v,hu,hv,huv,ht,hxu⟩

-- One composite mark per side, correcting exactly for pairs with two marks.
lemma reflection_count (A : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ A, z.swap ∈ A) :
    (A.filter fun z => z.1.Prime ∧ z.2.Prime).card +
      2 * (A.filter fun z => ¬ z.1.Prime).card =
    A.card + (A.filter fun z => ¬ z.1.Prime ∧ ¬ z.2.Prime).card := by
  let L := A.filter fun z => ¬ z.1.Prime
  let R := A.filter fun z => ¬ z.2.Prime
  have eq : L.card = R.card := by
    apply card_bij (fun z _ => z.swap)
    · intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hs z a,b⟩
    · intro a _ b _ e
      simpa using congrArg Prod.swap e
    · intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      exact ⟨z.swap,mem_filter.mpr ⟨hs z a,b⟩,by simp⟩
  have hu : L ∪ R = A.filter (fun z => ¬ (z.1.Prime ∧ z.2.Prime)) := by
    ext z
    simp only [L,R,mem_union,mem_filter]
    tauto
  have hi : L ∩ R = A.filter (fun z => ¬ z.1.Prime ∧ ¬ z.2.Prime) := by
    ext z
    simp only [L,R,mem_inter,mem_filter]
    tauto
  have e := card_union_add_card_inter L R
  rw [hu,hi,← eq] at e
  have f := card_filter_add_card_filter_not (s := A) (fun z => z.1.Prime ∧ z.2.Prime)
  dsimp [L] at e
  omega

lemma first_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : p ≤ q) :
    (p*q).minFac = p := by
  have h : (p*q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  have hp2 := hp.two_le
  have hprod : 1 < p*q := by nlinarith
  have hmp := Nat.minFac_prime (ne_of_gt hprod)
  rcases hmp.dvd_mul.mp (Nat.minFac_dvd (p*q)) with a|b
  · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp a
  · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp b
    omega

lemma tight_of_product (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hl : p ≤ q) (h : q^2 < p^3) :
    (p*q)^2 < (p*q).minFac^5 ∧ ¬ (p*q).Prime := by
  have he := first_factor p q hp hq hl
  constructor
  · rw [he,mul_pow,show p^5 = p^2*p^3 by ring]
    exact Nat.mul_lt_mul_of_pos_left h (pow_pos hp.pos 2)
  · intro H
    rw [H.minFac_eq] at he
    exact (show p < p*q from by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos).ne he.symm

-- Count the composite first entries without counting ambiguous
-- factorizations. This is a bijection, even for squares of primes.
lemma marked_count (N : ℕ) (W : ℕ → ℕ → Prop) [∀ x y, Decidable (W x y)]
    (hW : ∀ x y, W x y → 2 < x ∧ x < N ∧ y < N) :
    let T := (range N ×ˢ range N).filter fun z => W z.1 z.2 ∧
      z.1^2 < z.1.minFac^5 ∧ z.2^2 < z.2.minFac^5
    let M := ((range N ×ˢ range N) ×ˢ range N).filter fun z =>
      let p := z.1.1
      let q := z.1.2
      let y := z.2
      W (p*q) y ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^2 < p^3 ∧ y^2 < y.minFac^5
    M.card = (T.filter fun z => ¬ z.1.Prime).card := by
  intro T M
  apply card_bij (fun z _ => (z.1.1*z.1.2,z.2))
  · rintro ⟨⟨p,q⟩,y⟩ hz
    obtain ⟨hw,hp,hq,hl,hb,hy⟩ := (mem_filter.mp hz).2
    obtain ⟨ht,hc⟩ := tight_of_product p q hp hq hl hb
    obtain ⟨_,hu,hv⟩ := hW (p*q) y hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hu,
      mem_range.mpr hv⟩,hw,ht,hy⟩,hc⟩
  · rintro ⟨⟨p,q⟩,y⟩ hz ⟨⟨a,b⟩,w⟩ hz' e
    obtain ⟨_,hp,hq,hl,_⟩ := (mem_filter.mp hz).2
    obtain ⟨_,ha,hb,hl',_⟩ := (mem_filter.mp hz').2
    obtain ⟨he,hw⟩ := Prod.mk.inj e
    change p*q = a*b at he
    change y = w at hw
    have hf : p = a := by
      rw [← first_factor p q hp hq hl, he, first_factor a b ha hb hl']
    subst a w
    have := Nat.eq_of_mul_eq_mul_left hp.pos he
    rw [this]
  · rintro ⟨x,y⟩ hz
    obtain ⟨hT,hx⟩ := mem_filter.mp hz
    obtain ⟨hw,ht,hy⟩ := (mem_filter.mp hT).2
    obtain ⟨hx',hN,hy'⟩ := hW x y hw
    obtain ⟨p,q,hp,hq,hl,hb,h⟩ := balanced x hx' ht hx
    have hq' : q < N := by
      have hle : q ≤ p*q := by simpa using Nat.mul_le_mul_right q hp.pos
      omega
    refine ⟨((p,q),y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (hl.trans_lt hq'),mem_range.mpr hq'⟩,mem_range.mpr hy'⟩,?_,hp,hq,hl,hb,hy⟩,?_⟩
    · exact h.symm ▸ hw
    · exact Prod.ext h rfl

-- The two independent estimates use a common scale. The term for
-- double marks is favorable, even if it is completely discarded.
lemma pair_from_bounds (N scale mass : ℕ) :
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let T := (range N ×ˢ range N).filter fun z => W z.1 z.2 ∧
      z.1^2 < z.1.minFac^5 ∧ z.2^2 < z.2.minFac^5
    let M := ((range N ×ˢ range N) ×ˢ range N).filter fun z =>
      let p := z.1.1
      let q := z.1.2
      let y := z.2
      W (p*q) y ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^2 < p^3 ∧ y^2 < y.minFac^5
    mass < scale*T.card → scale*(2*M.card) ≤ mass →
    ∃ p q : ℕ, 2 < p ∧ 2 < q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p+q = N ∨ p+q+2 = N) := by
  intro W T M hl hu
  have hs (z : ℕ × ℕ) (hz : z ∈ T) : z.swap ∈ T := by
    obtain ⟨hz,hw,hx,hy⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    obtain ⟨a,b,c,d,e,f⟩ := hw
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,⟨b,a,d,c,Ne.symm e,?_⟩,hy,hx⟩
    dsimp
    omega
  have hw : ∀ x y, W x y → 2 < x ∧ x < N ∧ y < N := by
    rintro x y ⟨a,b,_,_,_,e⟩
    omega
  have hcount : M.card = (T.filter fun z => ¬ z.1.Prime).card :=
    marked_count N W hw
  have hlt : 2*M.card < T.card := Nat.lt_of_mul_lt_mul_left (hu.trans_lt hl)
  have he := reflection_count T hs
  rw [← hcount] at he
  have hn : 0 < (T.filter fun z => z.1.Prime ∧ z.2.Prime).card := by omega
  obtain ⟨⟨p,q⟩,hpq⟩ := card_pos.mp hn
  obtain ⟨hT,hp,hq⟩ := mem_filter.mp hpq
  obtain ⟨a,b,_,_,e,f⟩ := (mem_filter.mp hT).2.1
  exact ⟨p,q,a,b,hp,hq,e,f⟩

theorem main : H1 → H2 → OMA.R_oeis_a223893_R1.H2 := by
  intro lower upper
  apply tail_iff.mpr
  intro N hN he
  let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
  let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
  let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
  exact pair_from_bounds N (N * D N * D (N-2)) (R.card^2 * (A N * D (N-2) + A (N-2) * D N))
    (lower N hN he) (upper N hN he)

end OMA.R_oeis_a223893_R1_H2_R2
