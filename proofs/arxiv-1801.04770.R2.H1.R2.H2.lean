import OMAReductions.R_arxiv_1801_04770_R2_H1_R2
import Mathlib

/-!
# Local multiplicities in a ramified Chebyshev chain

For an odd index n and an odd prime q away from the seed and index,
the q-order of 1 - T_n(z), when positive, is exactly twice the q-order
of T_q(z) - z. The latter test has no n in its exponent.

We use this to give the exponent-ten part of the parent step an
equivalent local obstruction. For exponents eight and twelve the
second level is sufficient, using an existing quartic theorem as
a separate formalization target.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f62666c86b860088eee602054349baf4c5c55af1/reductions/arxiv-1801.04770.R2.H1.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-1801.04770.R2.lean (common_twist and odd_trace_identities by @yuka30240)

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

/-- The one-coefficient, odd squarefree case of Yuan and Li,
Acta Arith. 139 (2009), Theorem 1.4, https://doi.org/10.4064/aa139-3-6.
All solutions here have both coordinates positive. -/
def H1 : Prop :=
  ∀ d X Y u v : ℕ, Squarefree d → Odd d → 2 < X → 2 < Y →
    d*u^2+2 = X^4 → d*v^2+2 = Y^4 → X = Y

/-- One exceptional multiplicity suffices. Only primes larger than p
and prime to g are tested. The converse is proved below as well. -/
def H2 : Prop :=
  ∀ g p : ℕ, 3 ≤ g → p.Prime → Odd p → p ∣ g →
    let z : ℤ := 1 - ((g^10:ℕ):ℤ)
    ∃ q : ℕ, q.Prime ∧ p < q ∧ ¬ q ∣ g ∧
      (q:ℤ) ∣ 1 - (T ℤ ((p^5:ℕ):ℤ)).eval z ∧
      ¬ 5 ∣ ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q

section Multiplicity

lemma discard_unit {b : ℤ} {q : ℕ} (a : ℤ) (hb : ¬ (q:ℤ) ∣ b) :
    (a*b).natAbs.factorization q = a.natAbs.factorization q := by
  have hu : ¬ q ∣ b.natAbs := fun h =>
    hb (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hb0 : b.natAbs ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  by_cases ha : a.natAbs = 0
  · simp [Int.natAbs_mul,ha]
  rw [Int.natAbs_mul,Nat.factorization_mul ha hb0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu,add_zero]

/-- Once the trace is 1 mod q, multiplying its index by a number
prime to q leaves its distance from 1 unchanged in q-adic order. -/
lemma preserve (z : ℤ) (n m q : ℕ) (hq : q.Prime) (hm : ¬ q ∣ m)
    (hn : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z) :
    (1 - (T ℤ ((n*m:ℕ):ℤ)).eval z).natAbs.factorization q =
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q := by
  rw [trace_mult]
  let a := (T ℤ (n:ℤ)).eval z
  obtain ⟨u,hu⟩ := linear_term a m
  change (1 - (T ℤ (m:ℤ)).eval a).natAbs.factorization q = _
  rw [hu,show 1 - (1 + (m:ℤ)^2 * (a-1) + (a-1)^2 * u) =
    (1-a)*((m:ℤ)^2 - (1-a)*u) by ring]
  apply discard_unit
  intro h
  have hq2 : (q:ℤ) ∣ (m:ℤ)^2 := by
    have hd : (q:ℤ) ∣ (1-a)*u := dvd_mul_of_dvd_left hn u
    simpa only [sub_add_cancel] using dvd_add h hd
  exact hm (hq.dvd_of_dvd_pow (show q ∣ m^2 by exact_mod_cast hq2))

lemma compare_orders (z : ℤ) (n m q : ℕ) (hq : q.Prime) (hn : ¬ q ∣ n) (hm : ¬ q ∣ m)
    (hn' : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z)
    (hm' : (q:ℤ) ∣ 1 - (T ℤ (m:ℤ)).eval z) :
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q =
    (1 - (T ℤ (m:ℤ)).eval z).natAbs.factorization q := by
  rw [← preserve z n m q hq hm hn',← preserve z m n q hq hn hm',Nat.mul_comm n m]

lemma adjacent_product (z : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (1 - (T ℤ ((q+1:ℕ):ℤ)).eval z) * (1 - (T ℤ ((q-1:ℕ):ℤ)).eval z) =
    ((T ℤ (q:ℤ)).eval z - z)^2 := by
  have h := (trace_pair z q 1).1
  rw [T_one,eval_X] at h
  rw [Nat.cast_add,Nat.cast_sub hq,Nat.cast_one,← h]
  ring


/-- For an odd n, both neighbors cannot contribute unless q divides
the seed. No restriction on the size of n relative to q is needed. -/
theorem local_order (z : ℤ) {n q : ℕ} (hn : Odd n) (hq : q.Prime) (ho : Odd q)
    (hqn : ¬ q ∣ n) (hz : ¬ (q:ℤ) ∣ 1-z)
    (hd : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z) :
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q =
      2 * ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
  have hq2 := hq.two_le
  have hm : ¬ q ∣ q-1 := fun h => by
    have := Nat.le_of_dvd (show 0 < q-1 by omega) h
    omega
  have hp : ¬ q ∣ q+1 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)
  have disj (hplus : (q:ℤ) ∣ 1 - (T ℤ ((q+1:ℕ):ℤ)).eval z)
      (hminus : (q:ℤ) ∣ 1 - (T ℤ ((q-1:ℕ):ℤ)).eval z) : False := by
    have h₂ := trace_sub (show q-1 ≤ q+1 by omega) hplus hminus
    rw [show q+1-(q-1)=2 by omega] at h₂
    have h := trace_gcd n 2 hd h₂
    rw [hn.coprime_two_right.gcd_eq_one,Nat.cast_one,T_one,eval_X] at h
    exact hz h
  have pair := congrArg (fun a : ℤ => a.natAbs.factorization q)
    (adjacent_product z q (by omega))
  rw [Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at pair
  obtain ⟨m,hm',h⟩ := neighbor_one z hq ho
  rcases hm' with rfl|rfl
  · rw [mul_comm (1 - (T ℤ ((q+1:ℕ):ℤ)).eval z),
      discard_unit _ (fun h' => disj h' h)] at pair
    exact (compare_orders z n (q-1) q hq hqn hm hd h).trans pair
  · rw [discard_unit _ (disj h)] at pair
    exact (compare_orders z n (q+1) q hq hqn hp hd h).trans pair

/-- A common test for every odd multiplier of the seed. -/
lemma local_value (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {x n q : ℕ} (hx : 3 ≤ x) (hn : Odd n) (hq : q.Prime) (ho : Odd q)
    (hqn : ¬ q ∣ n) (hz : ¬ q ∣ x) (hd : q ∣ V x n) :
    let z : ℤ := 1-x
    (V x n).factorization q = 2 * ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
  let z : ℤ := 1-x
  have he : (V x n : ℤ) = 1 - (T ℤ (n:ℤ)).eval z := odd_value V hv hx hn
  have hqz : ¬ (q:ℤ) ∣ 1-z := by
    simp only [z,sub_sub_cancel]
    exact fun h => hz (by exact_mod_cast h)
  have hd' : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z := by rw [← he]; exact_mod_cast hd
  have hh := local_order z hn hq ho hqn hqz hd'
  rw [← he,Int.natAbs_natCast] at hh
  exact hh

end Multiplicity

section Quartics

/-- The companion quotient is integral: a polynomial difference has a factor r-1. -/
lemma companion (A : ℤ) (ha : 3 ≤ A) {n : ℕ} (hn : Odd n) :
    ∃ y : ℤ, (T ℤ (n:ℤ)).eval (A-1) + 1 - (A-2)*y^2 = 2 := by
  obtain ⟨i,hi⟩ := hn
  have hi' : (n:ℤ) = 2*(i:ℤ)+1 := by exact_mod_cast hi
  have h := (odd_trace_identities (A-1) i).2
  have h₁ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ ((i:ℤ)+1))
  have h₂ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ (i:ℤ))
  rw [T_eval_one] at h₁ h₂
  obtain ⟨y,hy⟩ := dvd_sub h₁ h₂
  rw [sub_sub_sub_cancel_right] at hy
  rw [hy,mul_pow] at h
  have he := mul_left_cancel₀ (show A-1-1 ≠ 0 by omega)
    (show (A-1-1)*((T ℤ (2*(i:ℤ)+1)).eval (A-1)-1) = (A-1-1)*((A-1-1)*y^2) by
      rw [h]; ring)
  refine ⟨y,?_⟩
  rw [hi']
  linarith only [he]


/-- A consequence for all positive multiples of four. Either base
being odd suffices, and no coprimality of the bases is required. -/
theorem odd_multiple_four (h : H1) {a b e : ℕ} (ha : 2 < a) (hb : 2 < b)
    (ho : Odd a ∨ Odd b) (he : 0 < e) (h4 : 4 ∣ e)
    (hs : IsSquare (((a:ℤ)^e-2)*((b:ℤ)^e-2))) : a = b := by
  obtain ⟨z,hz⟩ := hs
  have ha' := ha.trans_le (Nat.le_self_pow he.ne' a)
  have hb' := hb.trans_le (Nat.le_self_pow he.ne' b)
  have hs' : (a^e-2)*(b^e-2) = z.natAbs^2 := by
    zify [ha'.le,hb'.le]
    rw [sq_abs,sq,hz]
  obtain ⟨d,u,v,hd,hu,hv⟩ := common_twist (by omega) hs'
  have hod : Odd d := by
    rcases ho with ho|ho
    · have hodd : Odd (a^e) := ho.pow
      have h₀ : Odd (a^e-2) := by rw [Nat.odd_iff] at hodd ⊢; omega
      exact Odd.of_dvd_nat h₀ ⟨u^2,hu.symm⟩
    · have hodd : Odd (b^e) := ho.pow
      have h₀ : Odd (b^e-2) := by rw [Nat.odd_iff] at hodd ⊢; omega
      exact Odd.of_dvd_nat h₀ ⟨v^2,hv.symm⟩
  obtain ⟨k,rfl⟩ := h4
  have hk : k ≠ 0 := by omega
  apply Nat.pow_left_injective hk
  apply h d (a^k) (b^k) u v hd hod (ha.trans_le (Nat.le_self_pow hk a))
    (hb.trans_le (Nat.le_self_pow hk b))
  · rw [← pow_mul,Nat.mul_comm k 4]; omega
  · rw [← pow_mul,Nat.mul_comm k 4]; omega

/-- The second level alone yields the quartic contradiction. -/
lemma quartic_bridge (h : H1) {g p e t : ℕ} (hg : 3 ≤ g) (hog : Odd g)
    (hp : p.Prime) (ho : Odd p) (he : 0 < e) (hd : 4 ∣ e)
    (ht : (T ℤ ((p^2:ℕ):ℤ)).eval ((g:ℤ)^e-1) + 1 =
      (p:ℤ)^4*((g*t:ℕ):ℤ)^e) : False := by
  have hA : 3 ≤ (g:ℤ)^e := by
    exact_mod_cast (hg.trans (Nat.le_self_pow he.ne' g))
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0,mul_zero,Nat.cast_zero,zero_pow he.ne',mul_zero] at ht
    have := (increasing ((g:ℤ)^e-1) (by omega) (p^2)).1
    omega
  obtain ⟨y,hy⟩ := companion _ hA (show Odd (p^2) from ho.pow)
  rw [ht,Nat.cast_mul,mul_pow] at hy
  obtain ⟨k,rfl⟩ := hd
  have hk : 1 ≤ t^k := pow_pos (show 0 < t by omega) k
  have hga : 2 < g^k := hg.trans (Nat.le_self_pow (by omega : k ≠ 0) _)
  have hpb : 1 < p*t^k := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hk)
  have hlt := lt_mul_of_one_lt_right (show 0 < g^k by omega) hpb
  apply hlt.ne
  apply odd_multiple_four h hga (hga.trans hlt) (Or.inl hog.pow)
    (by decide : 0 < 4) (dvd_refl _)
  have hh : ((↑(g^k*(p*t^k)) : ℤ)^4 - 2) = ((g:ℤ)^(4*k)-2)*y^2 := by
    push_cast
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k 4]
    linarith only [hy]
  refine ⟨((g:ℤ)^(4*k)-2)*y,?_⟩
  rw [hh,Nat.cast_pow,← pow_mul,Nat.mul_comm k 4]
  ring

end Quartics

section PowerTest

lemma reconstruct {u e : ℕ} (hu : 0 < u)
    (h : ∀ q : ℕ, q.Prime → q ∣ u → e ∣ u.factorization q) :
    ∃ t : ℕ, u = t^e := by
  refine ⟨∏ q ∈ u.primeFactors, q^(u.factorization q / e),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans ?_
  apply Finset.prod_congr rfl
  intro q hq
  rw [← pow_mul,Nat.div_mul_cancel (h q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq))]

lemma drop_factor {q a b : ℕ} (ha : ¬ q ∣ a) :
    (a*b).factorization q = b.factorization q := by
  have ha₀ : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.factorization_mul ha₀ hb,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ha,zero_add]

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

/-- Strip exactly two copies of p at every level. No power assumption. -/
lemma strip_p {x p : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hd : p^3 ∣ x) (j : ℕ) :
    ∃ u : ℕ, V x (p^j) = x*(p^(2*j)*u) ∧
      ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u := by
  induction j with
  | zero =>
    refine ⟨1,by simp [first_value V hv hx],fun _ hq _ => hq.not_dvd_one⟩
  | succ j ih =>
    obtain ⟨u,hu,hclean⟩ := ih
    have hy := hx.trans (le_value V hv hx (pow_pos hp.pos j))
    have hdy : p^3 ∣ V x (p^j) := by rw [hu]; exact dvd_mul_of_dvd_left hd _
    obtain ⟨v,hv',hclean'⟩ := ramified_multiplier V hv hy hp ho hdy
    refine ⟨u*v,?_,?_⟩
    · rw [pow_succ,compose_value V hv hx (pow_pos hp.pos _),hv',hu,
        show 2*(j+1)=2*j+2 by omega,pow_add]
      ring
    intro q hq hle hquv
    exact (hq.dvd_mul.mp hquv).elim (hclean q hq hle) (hclean' q hq hle)


/-- Exact criterion at any level j and any even exponent 2*b.
At the last level j=b, the extra p^(2*j) is itself a full power. -/
theorem power_iff {x p : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hd : p^3 ∣ x) (j b : ℕ) :
    (∃ t : ℕ, V x (p^j) = x*(p^(2*j)*t^(2*b))) ↔
    ∀ q : ℕ, q.Prime → p < q → ¬q ∣ x → q ∣ V x (p^j) →
      b ∣ ((T ℤ (q:ℤ)).eval (1-(x:ℤ)) - (1-x)).natAbs.factorization q := by
  have haux (q : ℕ) (hq : q.Prime) (hlt : p < q) (hqx : ¬ q ∣ x)
      (hqd : q ∣ V x (p^j)) :
      (V x (p^j)).factorization q =
        2 * ((T ℤ (q:ℤ)).eval (1-(x:ℤ)) - (1-x)).natAbs.factorization q := by
    have hqn : ¬ q ∣ p^j := fun h =>
      hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
    have hqo : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
    exact local_value V hv hx ho.pow hq hqo hqn hqx hqd
  constructor
  · rintro ⟨t,ht⟩ q hq hlt hqx hqd
    have hpq : ¬ q ∣ p^(2*j) := fun h =>
      hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
    have hh := haux q hq hlt hqx hqd
    rw [ht,drop_factor hqx,drop_factor hpq,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,mul_assoc] at hh
    exact ⟨t.factorization q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh.symm⟩
  intro h
  obtain ⟨u,hu,hclean⟩ := strip_p V hv hx hp ho hd j
  have hu0 : 0 < u := by
    have hle := le_value V hv hx (pow_pos hp.pos j)
    by_contra! hh
    rw [hu,show u=0 by omega,mul_zero,mul_zero] at hle
    omega
  have hpow : ∀ q : ℕ, q.Prime → q ∣ u → 2*b ∣ u.factorization q := by
    intro q hq hqu
    have hlt : p < q := lt_of_not_ge fun hle => hclean q hq hle hqu
    have hpq : ¬ q ∣ p^(2*j) := fun h =>
      hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
    have hqu' : q ∣ p^(2*j)*u := dvd_mul_of_dvd_right hqu _
    have hqd : q ∣ V x (p^j) := by rw [hu]; exact dvd_mul_of_dvd_right hqu' _
    have hqx : ¬ q ∣ x := by
      intro hq'
      obtain ⟨w,hw,hm⟩ := quotient_value V hv hx (show Odd (p^j) from ho.pow)
      have he := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) (hw.symm.trans hu)
      rw [he] at hm
      have hd' := divides_index hq hqu' hq' hm
      exact hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hd'))
    have hh := haux q hq hlt hqx hqd
    rw [hu,drop_factor hqx,drop_factor hpq] at hh
    rw [hh]
    exact mul_dvd_mul (dvd_refl 2) (h q hq hlt hqx hqd)
  obtain ⟨t,ht⟩ := reconstruct hu0 hpow
  exact ⟨t,by rw [hu,ht]⟩

end PowerTest


section Assembly

/-- If the local test never fires then we recover every intermediate
power, along with a prime new to that level as required by the parent. -/
theorem necessary (h : OMA.R_arxiv_1801_04770_R2_H1_R2.H2) : H2 := by
  intro g p hg hp ho hd
  let x := g^10
  let z := 1-(x:ℤ)
  obtain ⟨V,hv⟩ := realize
  have hg' : 2 ≤ g := by omega
  have hx : 3 ≤ x := large_seed hg' (by decide : 3 ≤ 10)
  have hp3 : p^3 ∣ x :=
    dvd_trans (pow_dvd_pow p (by decide : 3 ≤ 10)) (pow_dvd_pow_of_dvd hd 10)
  by_contra hnone
  have hall : ∀ q : ℕ, q.Prime → p < q → ¬q ∣ x → q ∣ V x (p^5) →
      5 ∣ ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
    intro q hq hlt hqx hqd
    by_contra he
    have hqg : ¬ q ∣ g := fun hqg => hqx (dvd_pow hqg (by decide : 10 ≠ 0))
    refine hnone ⟨q,hq,hlt,hqg,?_,he⟩
    change (q:ℤ) ∣ 1 - (T ℤ ((p^5:ℕ):ℤ)).eval (1-(x:ℤ))
    rw [← odd_value V hv hx (show Odd (p^5) from ho.pow)]
    exact_mod_cast hqd
  obtain ⟨t,ht⟩ := (power_iff V hv hx hp ho hp3 5 5).mpr hall
  have hbig : 1 < p^5 := hp.one_lt.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) p)
  have htop : V (g^10) (p^5) = g^10*(p*t)^10 := by
    rw [mul_pow]
    exact ht
  obtain ⟨r,hr,_,hrp,hcases⟩ :=
    prime_descent V hv hg' (by decide : 3 ≤ 10) ho.pow hbig htop
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
  subst r
  obtain ⟨_,hdata⟩ := hcases.resolve_left (fun h' => h'.1 hd)
  apply h g 10 p hg (by omega) hp ho hd (Or.inr rfl)
  intro j hj hj'
  obtain ⟨_,w,hw,hrough⟩ := hdata j hj'
  obtain ⟨q,hq,hqw,hprev,hord⟩ := level_factor V hv hg' (by decide : 3 ≤ 10) hp ho hd hj hw
  refine ⟨w,?_,hrough,q,hq,hqw,?_,hord⟩
  · have hh := hv _ (p^j) hx
    change (V (g^10) (p^j) : ℤ) = _ at hh
    rw [hw] at hh
    simpa only [x,Nat.cast_mul,Nat.cast_pow] using hh.symm
  · intro h'
    apply hprev
    have hh := hv _ (p^(j-1)) hx
    change (V (g^10) (p^(j-1)) : ℤ) =
      (T ℤ ((p^(j-1):ℕ):ℤ)).eval (((g^10:ℕ):ℤ)-1)+1 at hh
    rw [Nat.cast_pow g] at hh
    rw [← hh] at h'
    exact_mod_cast h'

/-- A witness in H2 rules out the last level without assumptions
about any of the earlier levels. -/
theorem local_obstruction (h : H2) {g p t : ℕ} (hg : 3 ≤ g)
    (hp : p.Prime) (ho : Odd p) (hd : p ∣ g)
    (ht : (T ℤ ((p^5:ℕ):ℤ)).eval ((g:ℤ)^10-1) + 1 =
      (p:ℤ)^10*((g*t:ℕ):ℤ)^10) : False := by
  obtain ⟨V,hv⟩ := realize
  have hx : 3 ≤ g^10 := large_seed (by omega : 2 ≤ g) (by decide)
  have hp3 : p^3 ∣ g^10 :=
    dvd_trans (pow_dvd_pow p (by decide : 3 ≤ 10)) (pow_dvd_pow_of_dvd hd 10)
  have ht' : V (g^10) (p^5) = p^10*(g*t)^10 := by
    have hh := hv _ (p^5) hx
    rw [Nat.cast_pow g,ht] at hh
    exact_mod_cast hh
  have hm : V (g^10) (p^5) = g^10*(p^(2*5)*t^(2*5)) := by
    rw [ht',mul_pow]
    ring
  obtain ⟨q,hq,hlt,hqg,hqd,hfail⟩ := h g p hg hp ho hd
  have hqx : ¬ q ∣ g^10 := fun h' => hqg (hq.dvd_of_dvd_pow h')
  have hqv : q ∣ V (g^10) (p^5) := by
    rw [← odd_value V hv hx (show Odd (p^5) from ho.pow)] at hqd
    exact_mod_cast hqd
  exact hfail ((power_iff V hv hx hp ho hp3 5 5).mp ⟨t,hm⟩ q hq hlt hqx hqv)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R2.H2 := by
  intro h₁ h₂ g e p hg he hp ho hd hge hchain
  by_cases h : e = 10
  · subst e
    obtain ⟨t,ht,_⟩ := hchain 5 (by decide) (by decide)
    exact local_obstruction h₂ hg hp ho hd ht
  have hog := hge.resolve_right h
  obtain ⟨t,ht,_⟩ := hchain 2 (by decide) (by omega)
  have hd4 : 4 ∣ e := by omega
  exact quartic_bridge h₁ hg hog hp ho (by omega : 0 < e) hd4 ht

theorem characterization (h₁ : H1) : OMA.R_arxiv_1801_04770_R2_H1_R2.H2 ↔ H2 :=
  ⟨necessary,main h₁⟩

end Assembly
end OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1


section

/-!
# A square first coordinate in the Pell equation of norm two

This is the first-coefficient-one case of Theorem 1.4 of P. Yuan
and Y. Li, Squares in Lehmer sequences and the Diophantine equation
Ax⁴ − By² = 2, Acta Arithmetica 139 (2009), 275–302.
https://doi.org/10.4064/aa139-3-6

The least positive solution parametrizes the orbit at odd indices.
On the associated quotients, quadratic reciprocity gives two sign
rules. Acting on a pair of indices yields a period for two affine
functions of one variable. We use periods 120 and 320 to check
the lifts at 3 and 5 in finite tables. A prime step cannot produce
a square. Thus every square coordinate is the least one.

The final lemma unique allows arbitrary odd d, including those with
square factors. We specialize it to the exact hypothesis of the
merged reduction.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608
noncomputable section
namespace TwoLogs
open Set Real


/-! ## A periodicity lemma for pairs of odd indices

The sign rules are those of the real odd-index Lehmer sequence. The
proof uses the same reciprocity idea as Yuan and Li, Acta Arith. 139
(2009), 275–302, https://doi.org/10.4064/aa139-3-6.
-/
namespace OddIndex

abbrev Pair := ℤ → ℤ → ℤ

def eps (x : ℤ) : ℤ := if x%8=3 ∨ x%8=5 then -1 else 1
def swapSign (x y : ℤ) : ℤ := if eps x= -1 ∧ eps y= -1 then -1 else 1

structure Rules (J : Pair) : Prop where
  reflect : ∀ x y, x%2=1 → y%2=1 → J (-x) y=J x y
  reciprocal : ∀ x y, x%2=1 → y%2=1 → J x y=swapSign x y*J y x
  two : ∀ x y, x%2=1 → y%2=1 → J (x+2*y) y=eps y*J x y

lemma eps_same {x y : ℤ} (h : x%8=y%8) : eps x=eps y := by simp only [eps,h]
lemma eps_sq (x : ℤ) : eps x*eps x=1 := by unfold eps;split <;> norm_num
lemma eps_ne (x : ℤ) : eps x≠0 := by unfold eps;split <;> norm_num
lemma swap_same {x y u v : ℤ} (hx : x%8=u%8) (hy : y%8=v%8) :
    swapSign x y=swapSign u v := by simp only [swapSign,eps_same hx,eps_same hy]

lemma all_steps (f : ℤ → ℤ) (h : ∀ k, f (k+1)=f k) (k : ℤ) : f k=f 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h _).trans ih
  | pred n ih =>
    have hh := h (-(n:ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.symm.trans ih

variable {J : Pair}

lemma Rules.period (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) (k : ℤ) :
    J (x+4*k*y) y=J x y := by
  let f := fun i : ℤ => J (x+4*i*y) y
  have ht (i) : f (i+1)=f i := by
    have hh : (x+4*i*y)%2=1 := by rw [mul_assoc];omega
    unfold f
    rw [show x+4*(i+1)*y=x+4*i*y+2*y+2*y by ring,h.two (x+4*i*y+2*y) y (by omega) hy,
      h.two _ _ hh hy,← mul_assoc,eps_sq,one_mul]
  simpa [f] using all_steps f ht k

lemma eight_steps (f k : ℤ → ℤ) (h : ∀ i, f (i+1)=k i*f i)
    (hs : ∀ i, k i*k i=1) (hp : ∀ i, k (i+4)=k i) (i : ℤ) :
    f (i+8)=f i := by
  let w (j : ℤ) := k (j+3)*k (j+2)*k (j+1)*k j
  have step (j : ℤ) : f (j+4)=w j*f j := by
    rw [show j+4=j+3+1 by ring,h,
      show j+3=j+2+1 by ring,h (j+2),
      show j+2=j+1+1 by ring,h (j+1),h j]
    unfold w
    ring
  have per : w (i+4)=w i := by
    unfold w
    rw [show i+4+3=i+3+4 by ring,show i+4+2=i+2+4 by ring,
        show i+4+1=i+1+4 by ring,hp,hp,hp,hp]
  have sqw : w i*w i=1 := by
    rw [← sq]
    simp only [w,mul_pow]
    simp only [sq,hs,one_mul]
  rw [show i+8=i+4+4 by ring,step,step,per,← mul_assoc,sqw,one_mul]

lemma Rules.diagonal (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) (k : ℤ) :
    J (x+8*k*(x-y)) (y+8*k*(x-y))=J x y := by
  let z (i : ℤ) := x+i*(x-y)
  have hi (i) : z i%2=1 := by
    obtain ⟨n,hn⟩ : (2:ℤ)∣x-y := by omega
    unfold z
    rw [hn,show i*(2*n)=2*(i*n) by ring]
    omega
  have hz (i) : z (i+1)= -z (i-1)+2*z i := by unfold z;ring
  have h8 (i) : z (i+4)%8=z i%8 := by
    unfold z
    rw [add_mul]
    omega
  let f (i : ℤ) := J (z i) (z (i-1))
  let v (i : ℤ) := eps (z i)*swapSign (z (i-1)) (z i)
  have step (i) : f (i+1)=v i*f i := by
    unfold f v
    rw [add_sub_cancel_right,hz,h.two (-z (i-1)) _ (by have := hi (i-1);omega) (hi i),
      h.reflect _ _ (hi (i-1)) (hi i),h.reciprocal _ _ (hi (i-1)) (hi i),mul_assoc]
  have sqv (i) : v i*v i=1 := by
    unfold v
    rw [mul_mul_mul_comm,eps_sq,one_mul]
    unfold swapSign
    split <;> norm_num
  have perp (i) : v (i+4)=v i := by
    unfold v
    rw [eps_same (h8 i),show i+4-1=i-1+4 by ring,swap_same (h8 (i-1)) (h8 i)]
  have ht := all_steps (fun j => f (8*j)) (fun j => by
    rw [show 8*(j+1)=8*j+8 by ring]
    exact eight_steps f v step sqv perp _) k
  dsimp only [f,z] at ht
  rw [show x+(8*k-1)*(x-y)=y+8*k*(x-y) by ring,mul_zero,
    show x+(0-1)*(x-y)=y by ring,zero_mul,add_zero] at ht
  exact ht

end OddIndex


namespace OddIndex

/-- Move along a fixed direction by eight times the determinant. -/
def Along (J : Pair) (a b : ℤ) : Prop :=
  ∀ x y k : ℤ, x%2=1 → y%2=1 →
  J (x+8*k*a*(x*b-y*a)) (y+8*k*b*(x*b-y*a))=J x y

variable {J : Pair} {a b : ℤ}

lemma increment (x k u d : ℤ) : (x+8*k*u*d)%8=x%8 := by
  simp only [mul_assoc]
  omega

lemma Along.exchange (h : Rules J) (H : Along J a b) : Along J b a := by
  intro x y k hx hy
  have h1 := increment x k b (x*a-y*b)
  have h2 := increment y k a (x*a-y*b)
  rw [h.reciprocal (x+8*k*b*(x*a-y*b)) (y+8*k*a*(x*a-y*b)) (by omega) (by omega),
    swap_same h1 h2,h.reciprocal _ _ hx hy]
  have ht := H y x (-k) hy hx
  rw [show y+8*(-k)*a*(y*b-x*a)=y+8*k*a*(x*a-y*b) by ring,
      show x+8*(-k)*b*(y*b-x*a)=x+8*k*b*(x*a-y*b) by ring] at ht
  rw [ht]

lemma Along.negate (h : Rules J) (H : Along J a b) : Along J (-a) b := by
  intro x y k hx hy
  have ht := H (-x) y (-k) (by omega) hy
  rw [show -x+8*(-k)*a*(-x*b-y*a)= -(x+8*k*(-a)*(x*b-y*(-a))) by ring,
    show y+8*(-k)*b*(-x*b-y*a)=y+8*k*b*(x*b-y*(-a)) by ring] at ht
  have h1 := increment x k (-a) (x*b-y*(-a))
  have h2 := increment y k b (x*b-y*(-a))
  rw [h.reflect (x+8*k*(-a)*(x*b-y*(-a))) (y+8*k*b*(x*b-y*(-a)))
    (by omega) (by omega),h.reflect _ _ hx hy] at ht
  exact ht

lemma Along.absolute (h : Rules J) (H : Along J (a.natAbs:ℤ) b) : Along J a b := by
  rw [Int.natCast_natAbs] at H
  rcases abs_choice a with he|he
  · rwa [he] at H
  rw [he] at H
  simpa only [neg_neg] using Along.negate h H

lemma Along.shear (h : Rules J) (H : Along J (a-2*b) b) : Along J a b := by
  intro x y k hx hy
  let u := x+8*k*a*(x*b-y*a)
  let v := y+8*k*b*(x*b-y*a)
  have h1 : u%8=x%8 := increment _ _ _ _
  have h2 : v%8=y%8 := increment _ _ _ _
  have ht := H (x-2*y) y k (by omega) hy
  rw [show x-2*y+8*k*(a-2*b)*((x-2*y)*b-y*(a-2*b))=u-2*v by unfold u v;ring,
    show y+8*k*b*((x-2*y)*b-y*(a-2*b))=v by unfold v;ring] at ht
  change J u v=J x y
  have hv := h.two (u-2*v) v (by omega) (by omega)
  have hy' := h.two (x-2*y) y (by omega) hy
  rw [sub_add_cancel,ht,eps_same h2] at hv
  rw [sub_add_cancel] at hy'
  exact hv.trans hy'.symm

lemma Rules.direction (h : Rules J) (c d : ℕ) : Along J (c:ℤ) (d:ℤ) := by
  suffices H : ∀ n : ℕ, ∀ a b : ℕ, a+b≤n → Along J (a:ℤ) (b:ℤ) from H (c+d) c d le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have descend (a b : ℕ) (h₀ : a+b≤n) (h₁ : b<a) : Along J (a:ℤ) (b:ℤ) := by
      by_cases hb : b=0
      · subst b
        intro x y k hx hy
        have ht := h.period hx hy (-2*k*a*a)
        rw [show x+4*(-2*k*a*a)*y=x+8*k*(a:ℤ)*(x*0-y*a) by ring] at ht
        simpa only [Nat.cast_zero,mul_zero,zero_mul,add_zero] using ht
      apply Along.shear h
      apply Along.absolute h
      have hh : ((a:ℤ)-2*b).natAbs+b<n := by omega
      exact ih _ hh _ _ le_rfl
    intro a b hn
    rcases lt_trichotomy a b with he|he|he
    · exact Along.exchange h (descend b a (by omega) he)
    · subst b
      intro x y k hx hy
      convert h.diagonal hx hy (k*a*a) using 2 <;> ring
    exact descend a b hn he

/-- For arguments ax+r and bx+s, the symbol has period 8(rb-sa). -/
theorem Rules.periodic_pair (h : Rules J) (a b : ℕ) (x y r s : ℤ)
    (hx : ((a:ℤ)*x+r)%2=1) (hy : ((b:ℤ)*x+s)%2=1)
    (he : 8*(r*b-s*a) ∣ y-x) :
    J ((a:ℤ)*y+r) ((b:ℤ)*y+s)=J ((a:ℤ)*x+r) ((b:ℤ)*x+s) := by
  obtain ⟨k,hk⟩ := he
  have hv : y=x+8*(r*b-s*a)*k := by linarith only [hk]
  rw [hv]
  have ht := h.direction a b _ _ k hx hy
  rw [show (a:ℤ)*x+r+8*k*a*(((a:ℤ)*x+r)*b-((b:ℤ)*x+s)*a)=
     (a:ℤ)*(x+8*(r*b-s*a)*k)+r by ring,
     show (b:ℤ)*x+s+8*k*b*(((a:ℤ)*x+r)*b-((b:ℤ)*x+s)*a)=
     (b:ℤ)*(x+8*(r*b-s*a)*k)+s by ring] at ht
  exact ht

end OddIndex


namespace OddIndex

def near (x y : ℤ) := (x+y)%(2*y)-y
def coefficient (x y : ℤ) := (x+y)/(2*y)
def nextSign (x y : ℤ) :=
  if coefficient x y%2=0 then (1:ℤ) else eps y

/-- Zero signals no certificate. Any nonzero return certifies the exact sign. -/
def readPair : ℕ → ℤ → ℤ → ℤ
  | 0,_,_ => 0
  | l+1,x,y =>
    if y=1 then 1 else
      let t := |near x y|
      nextSign x y * swapSign t y * readPair l y t

lemma near_decomp (x y : ℤ) : near x y+2*coefficient x y*y=x := by
  unfold near coefficient
  linear_combination Int.emod_add_mul_ediv (x+y) (2*y)

lemma near_odd {x : ℤ} (hx : x%2=1) (y : ℤ) : near x y%2=1 := by
  have hh := near_decomp x y
  rw [mul_assoc] at hh
  omega

variable {J : Pair}

lemma Rules.evaluate_step (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) :
    J x y=nextSign x y * swapSign |near x y| y * J y |near x y| := by
  have ht := near_odd hx y
  have ha : |near x y|%2=1 := by rcases abs_choice (near x y) with e|e <;> rw [e] <;> omega
  have hg : J (near x y) y=swapSign |near x y| y * J y |near x y| := by
    rw [← h.reciprocal _ _ ha hy]
    rcases abs_choice (near x y) with he|he
    · rw [he]
    rw [he,h.reflect _ _ ht hy]
  have hh := near_decomp x y
  rw [mul_assoc,← hg]
  unfold nextSign
  split
  · next he =>
      have heq : x=near x y+4*(coefficient x y/2)*y := by
        have hm : coefficient x y=2*(coefficient x y/2) := by omega
        rw [hm] at hh
        linarith only [hh]
      exact (congrArg (fun r => J r y) heq).trans ((h.period ht hy _).trans (one_mul _).symm)
  next he =>
    have heq : x=near x y+2*y+4*(coefficient x y/2)*y := by
      have hm : coefficient x y=2*(coefficient x y/2)+1 := by omega
      rw [hm] at hh
      linarith only [hh]
    have hh' := h.period (x:=near x y+2*y) (by omega) hy (coefficient x y/2)
    rw [← heq,h.two _ _ ht hy] at hh'
    exact hh'

lemma Rules.evaluate (h : Rules J) (h₁ : ∀ x : ℤ, x%2=1 → J x 1=1) (n : ℕ) (x y : ℤ)
    (hx : x%2=1) (hy : y%2=1) (hr : readPair n x y≠0) :
    J x y=readPair n x y := by
  induction n generalizing x y with
  | zero => exact (hr rfl).elim
  | succ n ih =>
    rw [readPair] at hr ⊢
    by_cases e : y=1
    · rw [if_pos e,e,h₁ x hx]
    rw [if_neg e] at hr ⊢
    have ht := near_odd hx y
    have ha : |near x y|%2=1 := by rcases abs_choice (near x y) with e|e <;> rw [e] <;> omega
    have hn : readPair n y |near x y|≠0 := right_ne_zero_of_mul hr
    exact (h.evaluate_step hx hy).trans
      (congrArg (fun v => nextSign x y*swapSign |near x y| y*v) (ih _ _ hy ha hn))

lemma Rules.replace_left (h : Rules J) {x y w : ℤ} (hw : w%2=1) (hy : y%2=1)
    (he : 4*y ∣ x-w) : J x y=J w y := by
  obtain ⟨k,hk⟩ := he
  rw [show x=w+4*k*y by linarith only [hk]]
  exact h.period hw hy k

end OddIndex



namespace OddIndex

structure Condition (J : Pair) (p : ℤ) (m : Bool) : Prop extends Rules J where
  unit : ∀ x : ℤ, x%2=1 → J x 1=1
  restriction : ∀ q : ℕ, q%2=1 → J p q ≠ 0 →
    J p q=if m then jacobiSym p q else 1

def startModuli : List ℕ := [3,5,7,9,15,21,35,45,63,105,315]

def agreesAt (m : Bool) (x q : ℕ) : Bool :=
  let c := readPair 324 x q
  decide (c=0 ∨ c=(if m then jacobiSym (x:ℤ) q else 1))

def route (m : Bool) (x : ℤ) : Prop :=
  (x%3=1 ∧ (x%5=1 ∨ (m=true ∧ x%5=3))) ∨
  (if m then x%315=8 else x%315=307)

lemma start_properties : ∀ q ∈ startModuli, q%2=1 ∧ (4*q:ℤ) ∣ 1260 := by
  unfold startModuli
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
lemma initial_table :
    (List.range 1260).all (fun x =>
      !(decide (x%4=1 ∧ x%3≠0 ∧ x%5≠0 ∧ (x%7≠0 ∨ x=1253))) ||
      [false,true].all fun m =>
        !(startModuli.all (agreesAt m x)) ||
        decide (((x:ℤ)%3=1 ∧ ((x:ℤ)%5=1 ∨ (m=true ∧ (x:ℤ)%5=3))) ∨
          (if m then (x:ℤ)%315=8 else (x:ℤ)%315=307)))=true := by
  decide +kernel

variable {J : Pair} {p : ℤ} {m : Bool}

lemma Condition.base (hc : Condition J p m) (hp : p%4=1) (h3 : p%3≠0)
    (h5 : p%5≠0) (h7 : p%7≠0 ∨ p= -7) : route m p := by
  let z := (p%1260).toNat
  have hz : (z:ℤ)=p%1260 := by unfold z;omega
  have he : (1260:ℤ) ∣ p-z := by omega
  have hs : (z:ℤ)%2=1 := by omega
  have hstart : startModuli.all (agreesAt m z)=true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨ho,hd⟩ := start_properties q hq
    have hq' : (q:ℤ)%2=1 := by omega
    have hj := hc.toRules.replace_left hs hq' (hd.trans he)
    have hn : jacobiSym p q=jacobiSym z q := by
      apply jacobiSym.mod_left'
      symm
      exact Int.modEq_iff_dvd.mpr ((dvd_mul_left (q:ℤ) 4).trans (hd.trans he))
    unfold agreesAt
    apply decide_eq_true
    by_cases hn' : readPair 324 z q=0
    · exact Or.inl hn'
    right
    have hv := hj.trans (hc.toRules.evaluate hc.unit 324 _ _ hs hq' hn')
    rw [← hv,hc.restriction q ho (by rw [hv];exact hn'),hn]
  have hi := List.all_eq_true.mp initial_table z (List.mem_range.mpr (by omega))
  have hh : z%4=1 ∧ z%3≠0 ∧ z%5≠0 ∧ (z%7≠0 ∨ z=1253) := by omega
  rw [decide_eq_true hh,Bool.not_true,Bool.false_or] at hi
  have ht := List.all_eq_true.mp hi m ((show ∀ x : Bool, x∈[false,true] by decide) m)
  simp only [hstart,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ht
  unfold route
  rw [show p%3=(z:ℤ)%3 by omega,show p%5=(z:ℤ)%5 by omega,show p%315=(z:ℤ)%315 by omega]
  exact ht

end OddIndex


namespace OddIndex

lemma endless {p l : ℤ} (hl : l.natAbs≠1) (h₀ : l ∣ p)
    (hs : ∀ (k : ℕ) (u : ℤ), p=l^(k+1)*u → l ∣ u) : p=0 := by
  by_contra hn
  have hm : ∀ k : ℕ, l^(k+1) ∣ p := by
    intro k
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := hs k u hu
      exact ⟨v,by rw [hu,hv,← mul_assoc,← pow_succ]⟩
  obtain ⟨k,hk⟩ := FiniteMultiplicity.def.mp (Int.finiteMultiplicity_iff.mpr ⟨hl,hn⟩)
  exact hk (hm k)

def threeSet : List ℕ := [3,9,27,81]

lemma three_range (k : ℕ) : 3^(k+1)%120 ∈ threeSet := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    exact (show ∀ u ∈ threeSet, u*(3%120)%120 ∈ threeSet by unfold threeSet;decide) _ ih

def good3 (m : Bool) (z t D : ℕ) : Bool :=
  let a := (t:ℤ)*z+1
  let v := readPair 1240 a (3*D*z)
  decide (v≠0 ∧ v≠(if m then jacobiSym a D else 1))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
lemma three_table : ∀ z ∈ threeSet, ∀ t : Fin 60, ∀ m : Bool,
    (t.val*z+1)%4=1 →
    ((t.val*z+1)%5=1 ∨ (m=true ∧ (t.val*z+1)%5=3)) →
    t.val%3≠0 → ∃ D ∈ ([1,5] : List ℕ), good3 m z t.val D=true := by
  unfold threeSet
  decide +kernel

lemma three_symbol (p : ℤ) (hp : p%3=1) (k D : ℕ) (hd : 0<D) :
    jacobiSym p (3*D*3^(k+1))=jacobiSym p D := by
  have h : jacobiSym p 3=1 := by
    rw [jacobiSym.mod_left,show p%(↑(3:ℕ):ℤ)=1 from hp,jacobiSym.one_left]
  rw [jacobiSym.mul_right' _ (by positivity) (by positivity),jacobiSym.pow_right,
    jacobiSym.mul_right' _ (by decide) hd.ne',h,one_pow,mul_one,one_mul]

variable {J : Pair} {p : ℤ} {m : Bool}

set_option maxHeartbeats 1800000 in
lemma Condition.rise_three (hc : Condition J p m) (hp : p%4=1) (h3 : p%3=1)
    (h5 : p%5=1 ∨ (m=true ∧ p%5=3)) : p=1 := by
  apply sub_eq_zero.mp
  apply endless (l:=3) (by decide) (by omega)
  intro k u hu
  let X : ℕ := 3^(k+1)
  let z := X%120
  let t := (u%60).toNat
  have hr : z ∈ threeSet := three_range k
  have hx : (X:ℤ)%120=z := by unfold z;omega
  have ht : (t:ℤ)=u%60 := by unfold t;omega
  have hu' : p-1=(X:ℤ)*u := by unfold X;push_cast;exact hu
  obtain ⟨v,hv⟩ : (60:ℤ) ∣ u-t := by omega
  obtain ⟨w,hw⟩ : (120:ℤ) ∣ (X:ℤ)-z := by omega
  let A := (t:ℤ)*z+1
  have hA : (60:ℤ) ∣ p-A := by
    refine ⟨(X:ℤ)*v+2*t*w,?_⟩
    unfold A
    linear_combination hu'+(X:ℤ)*hv+(t:ℤ)*hw
  by_contra hno
  have hA' : (((t*z+1:ℕ):ℤ))=A := by simp [A]
  obtain ⟨D,hD,hd⟩ := three_table z hr ⟨t,by omega⟩ m
    (by change (t*z+1)%4=1;omega)
    (by
      change (t*z+1)%5=1 ∨ m=true ∧ (t*z+1)%5=3
      rcases h5 with e|⟨em,e⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨em,by omega⟩)
    (by change t%3≠0;omega)
  have hD0 : 0<D := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide
  have hn : ((3*D:ℕ):ℤ)*z%2=1 := by
    have hv : ∀ i ∈ threeSet, ∀ d ∈ ([1,5] : List ℕ), (3*d*i)%2=1 := by
      unfold threeSet;decide
    exact_mod_cast hv z hr D hD
  have hn' : 8*((1:ℤ)*(3*D:ℕ)-0*(t:ℤ)) ∣ (X:ℤ)-z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> norm_num <;> omega
  have hread : readPair 1240 A (↑(3*D:ℕ)*z)≠0 ∧
      readPair 1240 A (↑(3*D:ℕ)*z)≠(if m then jacobiSym A D else 1) := by
    simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using of_decide_eq_true hd
  have he : J A (↑(3*D:ℕ)*z)=readPair 1240 A (↑(3*D:ℕ)*z) :=
    hc.toRules.evaluate hc.unit _ _ _ (by omega) hn hread.1
  have hp' : J ((t:ℤ)*X+1) (↑(3*D:ℕ)*X)=J A (↑(3*D:ℕ)*z) := by
    simpa only [add_zero,A] using hc.toRules.periodic_pair t (3*D) z X 1 0
      (by change A%2=1;omega) (by rw [add_zero];exact hn) hn'
  have hdiv : 4*((3*D:ℕ):ℤ)*(X:ℤ) ∣ p-((t:ℤ)*X+1) := by
    have hm : p-((t:ℤ)*X+1)=60*v*(X:ℤ) := by linear_combination hu'+(X:ℤ)*hv
    rw [hm]
    apply mul_dvd_mul_right
    apply dvd_mul_of_dvd_left
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide
  let q := 3*D*X
  have hq : q%2=1 := Nat.odd_iff.mp (Odd.mul (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide) (Odd.pow (by decide : Odd (3:ℕ))))
  have hq' : (q:ℤ)%2=1 := by omega
  have ht' : ((t:ℤ)*X+1)%2=1 := by
    rw [show (t:ℤ)*X+1=p-60*(v*X) by linear_combination -hu'-(X:ℤ)*hv]
    omega
  have ha : J p q=readPair 1240 A (↑(3*D:ℕ)*z) := by
    rw [hc.toRules.replace_left ht' hq' (by unfold q; rw [Nat.cast_mul,← mul_assoc];exact hdiv)]
    unfold q
    rw [Nat.cast_mul,hp',he]
  have hm : jacobiSym p q=jacobiSym A D := by
    rw [three_symbol p h3 k D hD0]
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
                        rcases hD with rfl|rfl <;> decide : (D:ℤ) ∣ 60) hA
  have ht₁ := hc.restriction q hq (by rw [ha];exact hread.1)
  rw [ha,hm] at ht₁
  exact hread.2 ht₁

end OddIndex


namespace OddIndex

def smallD : List ℕ := [1,3,7,9,21,63]

def good5 (z t D a : ℕ) : Bool :=
  let y := D*z%320
  decide ((a*D)%5=t ∧ (a*y)%4=1 ∧ readPair 1700 ((a:ℤ)*y+(-8)) (5*y)= -1)

lemma Dsmall : ∀ d∈smallD, 0<d ∧ d%2=1 ∧ d∣63 := by unfold smallD;decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12500000 in
lemma five_table : ∀ z : Fin 320, z.val%20=5 → ∀ t : Fin 5, t.val≠0 →
    ∃ D ∈ smallD, ∃ a ∈ List.range 20, good5 z.val t.val D a=true := by
  unfold smallD
  decide +kernel

lemma five_range (k : ℕ) : 5^(k+1)%20=5 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

lemma symbol_eight {q : ℕ} (hq : q%2=1) : jacobiSym 8 q=eps q := by
  have ho := Nat.odd_iff.mpr hq
  rw [show (8:ℤ)=4*2 by norm_num,jacobiSym.mul_left,jacobiSym.at_four ho,one_mul,
    jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
  unfold eps
  split_ifs <;> omega

lemma symbol_five {p : ℤ} (hp : p%315=8) (k D : ℕ) (hd : 0<D) (hd' : D∣63) :
    jacobiSym p (5*(D*5^(k+1)))=jacobiSym 8 (5*(D*5^(k+1))) := by
  have h5 : jacobiSym p 5=jacobiSym 8 5 := by
    apply jacobiSym.mod_left'
    omega
  have hD : jacobiSym p D=jacobiSym 8 D := by
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (by exact_mod_cast hd' : (D:ℤ)∣63) (by omega)
  simp only [jacobiSym.mul_right' _ (show (5:ℕ)≠0 by decide)
    (show D*5^(k+1)≠0 by positivity),jacobiSym.mul_right' _ hd.ne'
      (show (5:ℕ)^(k+1)≠0 by positivity),jacobiSym.pow_right,h5,hD]

def orient (p : ℤ) (m : Bool) := if m then -p else p
def translate (p : ℤ) (m : Bool) (q : ℕ) :=
  if m then orient p m+2*q else orient p m

variable {J : Pair} {p : ℤ} {m : Bool}

lemma Condition.shift_five (hc : Condition J p m) (hp : p%4=1)
    (he : if m then p%315=8 else p%315=307) (k D : ℕ) (hd : D∈smallD) :
    let q := 5*(D*5^(k+1))
    J (translate p m q) q≠ -1 := by
  let q := 5*(D*5^(k+1))
  obtain ⟨hD,hd2,hd3⟩ := Dsmall D hd
  have ho : q%2=1 := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).mul
    ((Nat.odd_iff.mpr hd2).mul (Odd.pow (by decide : Odd (5:ℕ)))))
  have ho' : (q:ℤ)%2=1 := by omega
  change J (translate p m q) q≠ -1
  cases m
  · simp only [translate,orient,Bool.false_eq_true,if_false]
    intro h
    have H := hc.restriction q ho (by omega)
    simp only [Bool.false_eq_true,if_false] at H
    omega
  simp only [translate,orient,if_true]
  rw [hc.two (-p) _ (by omega) ho',hc.reflect _ _ (by omega) ho']
  intro h
  have hn : J p q≠0 := by intro hz;rw [hz,mul_zero] at h;omega
  have hr := hc.restriction q ho hn
  simp only [if_true] at he hr
  rw [hr,show jacobiSym p q=jacobiSym 8 q from symbol_five he k D hD hd3,
    symbol_eight ho,eps_sq] at h
  omega

lemma modulus_five (k D a : ℕ) (t u : ℤ) (h : t+8=(5:ℤ)^(k+1)*u)
    (ht : t%315=307) (hd : D ∈ smallD) (ha : (a*D:ℤ)%5=u%5) :
    ((5*(D*5^(k+1)):ℕ):ℤ) ∣ t-((a:ℤ)*(D*5^(k+1):ℕ)+(-8)) := by
  obtain ⟨_,_,hg⟩ := Dsmall D hd
  have hv : (D:ℤ) ∣ 63 := by exact_mod_cast hg
  have hc : IsCoprime (D:ℤ) (5:ℤ) :=
    (show IsCoprime (63:ℤ) 5 from ⟨2,-25,by decide⟩).of_isCoprime_of_dvd_left hv
  have h₀ : (D:ℤ) ∣ u :=
    (show IsCoprime (D:ℤ) ((5:ℤ)^(k+1)) from hc.pow_right).dvd_of_dvd_mul_left
      (by rw [← h];exact hv.trans (by omega))
  have h₁ := hc.mul_dvd (dvd_sub h₀ (dvd_mul_left _ (a:ℤ)))
    (show (5:ℤ) ∣ u-a*D by omega)
  obtain ⟨w,hw⟩ := h₁
  refine ⟨w,?_⟩
  push_cast
  linear_combination h+(5:ℤ)^(k+1)*hw

end OddIndex


namespace OddIndex

variable {J : Pair} {p : ℤ} {m : Bool}

lemma coprime_four (q : ℕ) (hq : q%2=1) : IsCoprime (4:ℤ) (q:ℤ) := by
  obtain ⟨a,ha⟩ : (2:ℤ) ∣ (q:ℤ)-1 := by omega
  have h : IsCoprime (2:ℤ) (q:ℤ) := ⟨-a,1,by linarith only [ha]⟩
  rw [show (4:ℤ)=2^2 by norm_num]
  exact h.pow_left

set_option maxHeartbeats 1600000 in
lemma Condition.witness_five (hc : Condition J p m) {k D a : ℕ} (hD : D∈smallD)
    {t : ℕ} (ht : good5 (5^(k+1)%320) t D a=true) :
    let Y := D*5^(k+1)
    ((a:ℤ)*Y+(-8))%4=1 ∧ J ((a:ℤ)*Y+(-8)) (5*(Y:ℤ))= -1 := by
  let Y := D*5^(k+1)
  let y := Y%320
  have h₀ : D*(5^(k+1)%320)%320=y := by
    unfold y Y
    rw [Nat.mul_mod D (5^(k+1)),Nat.mul_mod D (_%320),Nat.mod_mod]
  unfold good5 at ht
  rw [h₀] at ht
  have hh := of_decide_eq_true ht
  have hd := (Dsmall D hD).2.1
  have hY : Y%2=1 := Nat.odd_iff.mp
    ((Nat.odd_iff.mpr hd).mul (Odd.pow (by decide : Odd (5:ℕ))))
  have hw : (320:ℤ) ∣ (Y:ℤ)-y := by unfold y;omega
  have hA : ((a:ℤ)*y+(-8))%4=1 := by
    have : (((a*y:ℕ):ℤ))%4=1 := by exact_mod_cast hh.2.1
    rw [Nat.cast_mul] at this
    omega
  have hB : (↑(5:ℕ)*(y:ℤ)+0)%2=1 := by norm_num;unfold y;omega
  have hZ : readPair 1700 ((a:ℤ)*y+(-8)) (5*(y:ℤ))= -1 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh.2.2
  have hu := hc.toRules.evaluate hc.unit 1700 ((a:ℤ)*y+(-8)) (5*y)
    (by omega) (by norm_num at hB;omega) (by rw [hZ];decide)
  have he := hc.toRules.periodic_pair a 5 y Y (-8) 0 (by omega) hB
    (by norm_num;omega)
  norm_num only [Nat.cast_ofNat,add_zero] at he
  refine ⟨?_,he.trans (hu.trans hZ)⟩
  obtain ⟨w,hw⟩ := hw
  have hh₀ : (4:ℤ) ∣ (a:ℤ)*Y-a*y := ⟨80*a*w,by linear_combination (a:ℤ)*hw⟩
  have hm : (a:ℤ)*y+(-8) ≡ (a:ℤ)*Y+(-8) [ZMOD 4] := by
    rw [Int.modEq_iff_dvd,add_sub_add_right_eq_sub]
    exact hh₀
  exact Eq.trans (show ((a:ℤ)*Y+(-8))%4=((a:ℤ)*y+(-8))%4 from hm.symm) hA

set_option maxHeartbeats 1800000 in
lemma Condition.rise_five (hc : Condition J p m) (hp : p%4=1)
    (he : if m then p%315=8 else p%315=307) : False := by
  let T := orient p m
  have ht : T%315=307 := by unfold T orient;cases m <;> simp at he ⊢ <;> omega
  have ht' : T%2=1 := by unfold T orient;split <;> omega
  suffices H : T+8=0 by omega
  apply endless (l:=5) (by decide) (by omega)
  intro k u hu
  by_contra hn
  let z := 5^(k+1)%320
  let t := (u%5).toNat
  have hz : z%20=5 := by have := five_range k;unfold z;omega
  have th : t < 5 ∧ t≠0 := by unfold t;omega
  obtain ⟨D,hD,a,_,hg⟩ := five_table ⟨z,Nat.mod_lt _ (by decide)⟩ hz ⟨t,th.1⟩ th.2
  let Y := D*5^(k+1)
  let q := 5*Y
  have hq : q%2=1 := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).mul
    ((Nat.odd_iff.mpr (Dsmall D hD).2.1).mul (Odd.pow (by decide : Odd (5:ℕ)))))
  have ha : (a:ℤ)*D%5=u%5 := by
    have ht₁ : a*D%5=t := (of_decide_eq_true hg).1
    have ht₂ : (((a*D:ℕ):ℤ))%5=t := by exact_mod_cast ht₁
    rw [Nat.cast_mul] at ht₂
    unfold t at ht₂
    omega
  obtain ⟨ha₄,hJ⟩ := hc.witness_five (k:=k) hD (a:=a) (t:=t) hg
  change ((a:ℤ)*Y+(-8))%4=1 at ha₄
  have hd : (q:ℤ) ∣ T-((a:ℤ)*Y+(-8)) := modulus_five k D a T u hu ht hD ha
  have hd₁ : (q:ℤ) ∣ translate p m q-((a:ℤ)*Y+(-8)) := by
    change (q:ℤ) ∣ (if m then T+2*q else T)-_
    split
    · rw [add_sub_right_comm]
      exact dvd_add hd (dvd_mul_left _ _)
    exact hd
  have hd₂ : (4:ℤ) ∣ translate p m q-((a:ℤ)*Y+(-8)) := by
    unfold translate orient
    cases m <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega
  have hr := hc.toRules.replace_left (by omega : ((a:ℤ)*Y+(-8))%2=1)
    (by omega : (q:ℤ)%2=1) ((coprime_four q hq).mul_dvd hd₂ hd₁)
  apply hc.shift_five hp he k D hD
  change J (translate p m q) (q:ℤ)= -1
  rw [hr,show (q:ℤ)=5*(Y:ℤ) by unfold q; norm_cast]
  exact hJ

theorem Condition.index_one (h : Condition J p m) (hp : p%4=1) (h3 : p%3≠0)
    (h5 : p%5≠0) (h7 : p%7≠0 ∨ p= -7) : p=1 := by
  rcases h.base hp h3 h5 h7 with ⟨e,t⟩|e
  · exact h.rise_three hp e t
  exact (h.rise_five hp e).elim

end OddIndex


/-! ## The odd indices for x² − d y² = 2 -/
namespace OddIndex
open Zsqrtd

abbrev RealOrder (d : ℕ) := Zsqrtd (d:ℤ)

structure Point (d : ℕ) where
  z : RealOrder d
  hd : Odd d
  pos : 0<z.re
  other : 0<z.im
  hn : z.norm=2

variable {d : ℕ} (A : Point d)

lemma Point.norm_eq : A.z.re^2-(d:ℤ)*A.z.im^2=2 := by
  have h := A.hn
  rw [norm_def] at h
  linarith only [h]

lemma Point.large : 1<A.z.re := by
  have hd : (0:ℤ)<d := by exact_mod_cast A.hd.pos
  have h : A.z.im^2>0 := sq_pos_of_ne_zero A.other.ne'
  have ht := mul_pos hd h
  nlinarith only [ht,A.norm_eq,A.pos]

lemma Point.mod_two : A.z.re%2=1 := by
  have h : (A.z.re:ZMod 4)^2-(d:ZMod 4)*(A.z.im:ZMod 4)^2=2 := by
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using
      congrArg (fun a : ℤ => (a:ZMod 4)) A.norm_eq
  have tab : ∀ a b c : ZMod 4, a^2-c*b^2=2 → c.val%2=1 → a.val%2=1 := by decide +kernel
  have ht := tab A.z.re A.z.im d h (by
    rw [ZMod.val_natCast]
    have := Nat.odd_iff.mp A.hd
    omega)
  have he := ZMod.val_intCast (n:=4) A.z.re
  omega

def Point.step (A : Point d) : RealOrder d :=
  ⟨A.z.re^2-1,A.z.re*A.z.im⟩

lemma Point.step_norm : A.step.norm=1 := by
  simp only [step,norm_def]
  linear_combination A.z.re^2*A.norm_eq

def Point.unit (A : Point d) : (RealOrder d)ˣ where
  val := A.step
  inv := star A.step
  val_inv := by rw [← norm_eq_mul_conj,A.step_norm,Int.cast_one]
  inv_val := by rw [mul_comm,← norm_eq_mul_conj,A.step_norm,Int.cast_one]

lemma Point.star_step : star A.step * A.z=star A.z := by
  ext
  · simp only [step,re_mul,re_star,im_star]
    linear_combination A.z.re*A.norm_eq
  simp only [step,im_mul,re_star,im_star]
  ring

def Point.rot (A : Point d) (i : ℤ) : RealOrder d := ↑(A.unit^i)
def Point.walk (A : Point d) (i : ℤ) : RealOrder d := A.rot i*A.z

lemma Point.rot_add (i j : ℤ) : A.rot (i+j)=A.rot i*A.rot j := by
  rw [rot,zpow_add,Units.val_mul]
  rfl

lemma Point.rot_star (i : ℤ) : star (A.rot i)=A.rot (-i) := by
  let g := Units.map (starRingEnd (RealOrder d)).toMonoidHom
  have hu : g A.unit=A.unit⁻¹ := Units.ext rfl
  have hh := map_zpow g A.unit i
  rw [hu,inv_zpow,← zpow_neg] at hh
  exact congrArg Units.val hh

lemma Point.walk_zero : A.walk 0=A.z := by simp [walk,rot]

lemma Point.walk_add (i j : ℤ) : A.walk (i+j)=A.rot i*A.walk j := by
  rw [walk,rot_add,mul_assoc,walk]

lemma Point.rot_one : A.rot 1=A.step := by rw [rot,zpow_one]; rfl

lemma Point.walk_star (i : ℤ) : A.walk (-i-1)=star (A.walk i) := by
  rw [sub_eq_add_neg,walk_add,walk,← A.rot_star 1,A.rot_one,A.star_step,
    walk,star_mul,A.rot_star,mul_comm]

lemma Point.walk_norm (i : ℤ) : (A.walk i).norm=2 := by
  have hmul : A.walk i*star (A.walk i)=A.z*star A.z := by
    rw [walk,star_mul,rot_star]
    calc
      _ = (A.rot i*A.rot (-i))*(A.z*star A.z) := by ring
      _ = _ := by rw [← rot_add,add_neg_cancel];simp [rot]
  have he := congrArg Zsqrtd.re hmul
  rw [← norm_eq_mul_conj,← norm_eq_mul_conj,re_intCast,re_intCast,A.hn] at he
  exact he

lemma Point.walk_pos_nat (i : ℕ) :
    0<(A.walk i).re ∧ 0<(A.walk i).im ∧ A.z.re ∣ (A.walk i).re := by
  induction i with
  | zero => rw [Nat.cast_zero,walk_zero];exact ⟨A.pos,A.other,dvd_refl _⟩
  | succ i ih =>
    have hd : (0:ℤ)<d := by exact_mod_cast A.hd.pos
    have hu := A.pos
    have hv := A.other
    have ht : 0<A.z.re^2-1 := by nlinarith only [A.large]
    obtain ⟨ha,hb,hc⟩ := ih
    rw [Nat.cast_succ,add_comm,walk_add,rot_one]
    simp only [re_mul,im_mul,step]
    refine ⟨by positivity,by positivity,?_⟩
    exact dvd_add (dvd_mul_of_dvd_right hc _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

lemma Point.walk_pos (i : ℤ) : 0<(A.walk i).re ∧ A.z.re ∣ (A.walk i).re := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (A.walk i).re=(A.walk k).re := by
    rcases le_or_gt 0 i with h|h
    · exact ⟨i.toNat,by rw [Int.toNat_of_nonneg h]⟩
    exact ⟨(-i-1).toNat,by rw [Int.toNat_of_nonneg (show 0 ≤ -i-1 by omega),
      walk_star,re_star]⟩
  rw [hk]
  exact ⟨(A.walk_pos_nat k).1,(A.walk_pos_nat k).2.2⟩

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A : Point d)

def half (n : ℤ) := (n-1)/2
def Point.F (A : Point d) (n : ℤ) :=
  ((A.walk (half n)).re/A.z.re).toNat

lemma Point.first (n : ℤ) : A.z.re*(A.F n:ℤ)=(A.walk (half n)).re := by
  obtain ⟨ht,h⟩ := A.walk_pos (half n)
  rw [F,Int.toNat_of_nonneg (Int.ediv_nonneg ht.le A.pos.le),Int.mul_ediv_cancel' h]

lemma Point.one : A.F 1=1 := by
  have h := A.first 1
  rw [show half 1=0 by decide,walk_zero] at h
  exact_mod_cast mul_left_cancel₀ A.pos.ne' (h.trans (mul_one _).symm)

lemma Point.neg {n : ℤ} (h : n%2=1) : A.F (-n)=A.F n := by
  have he := A.first (-n)
  rw [show half (-n)= -half n-1 by unfold half;omega,walk_star,re_star,
    ← A.first n] at he
  exact_mod_cast mul_left_cancel₀ A.pos.ne' he

lemma Point.shift {n m : ℤ} (hn : n%2=1) (hm : m%2=1) :
    (A.F m:ℤ) ∣ (A.F (n+2*m):ℤ)+A.F n := by
  let i := half n
  let j := half m
  let k := i+j+1
  have h₁ : half (n+2*m)=k+j := by unfold k i j half;omega
  have h₂ : -half n-1= -k+j := by unfold k i j;ring
  refine ⟨2*(A.rot k).re,?_⟩
  apply mul_left_cancel₀ A.pos.ne'
  rw [mul_add,A.first,A.first,← mul_assoc,A.first,h₁,← re_star (A.walk (half n)),
    ← walk_star,h₂,walk_add,walk_add (i:= -k),← A.rot_star]
  simp only [re_mul,re_star,im_star]
  unfold j
  ring

lemma Point.recur (n : ℤ) :
    (A.F (n+4):ℤ)+A.F n=2*(A.z.re^2-1)*(A.F (n+2):ℤ) := by
  let i := half (n+2)
  have h₁ : half (n+4)=1+i := by unfold i half;omega
  have h₂ : half n= -1+i := by unfold i half;omega
  apply mul_left_cancel₀ A.pos.ne'
  rw [mul_add,A.first,A.first,mul_left_comm,A.first,h₁,h₂,walk_add,walk_add (i:= -1),
    ← A.rot_star,A.rot_one]
  simp only [re_mul,re_star,im_star,step]
  unfold i
  ring

lemma Point.three : (A.F 3:ℤ)=2*A.z.re^2-3 := by
  have h := A.recur (-1)
  rw [show (-1:ℤ)+4=3 by decide,show (-1:ℤ)+2=1 by decide,A.neg (n:=1) (by decide),
    A.one,Nat.cast_one] at h
  linarith only [h]

lemma Point.mod_eight : (8:ℤ) ∣ A.z.re^2-1 := by
  obtain ⟨a,ha⟩ : (2:ℤ)∣A.z.re-1 := by have := A.mod_two;omega
  have he : A.z.re=2*a+1 := by omega
  obtain ⟨b,hb⟩ : (2:ℤ)∣a*(a+1) := by
    rcases (show 2∣a ∨ 2∣a+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  exact ⟨b,by rw [he];linear_combination 4*hb⟩

lemma epsilon_step (n : ℤ) (hn : n%2=1) : eps (n+4)= -eps n := by
  unfold eps
  split_ifs <;> omega

lemma Point.sign_nat (i : ℕ) :
    (A.F (2*(i:ℤ)+1):ℤ)%8=eps (2*i+1)%8 := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [A.one,eps]
  | one =>
    have h := A.mod_eight
    norm_num [A.three,eps]
    omega
  | more i hi _ =>
    have h := A.recur (2*i+1)
    obtain ⟨z,hz⟩ := A.mod_eight
    rw [hz,show 2*(8*z)*(A.F (2*(i:ℤ)+1+2):ℤ)=
      16*(z*A.F (2*i+1+2)) by ring] at h
    rw [show 2*((↑(i+2:ℕ)):ℤ)+1=2*i+1+4 by push_cast;ring,epsilon_step _ (by omega)]
    omega

lemma Point.sign {n : ℤ} (hn : n%2=1) : (A.F n:ℤ)%8=eps n%8 := by
  have hpar : |n|%2=1 := by rcases abs_choice n with h|h <;> rw [h] <;> omega
  have hgt := abs_nonneg n
  obtain ⟨i,hi⟩ : ∃ i : ℕ, |n|=2*(i:ℤ)+1 := ⟨(half |n|).toNat,by unfold half;omega⟩
  have ht := A.sign_nat i
  rw [← hi] at ht
  rcases abs_choice n with h|h
  · rwa [h] at ht
  rwa [h,A.neg hn,show eps (-n)=eps n by unfold eps;split_ifs <;> omega] at ht

end OddIndex


namespace OddIndex

variable {d : ℕ} (A : Point d)

lemma Point.mod_seed (i : ℕ) :
    A.z.re ∣ (A.F (2*(i:ℤ)+1):ℤ)-(-1)^i*(2*i+1) := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [A.one]
  | one =>
    norm_num [A.three]
    exact ⟨2*A.z.re,by ring⟩
  | more i h₀ h₁ =>
    let n := 2*(i:ℤ)+1
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    rw [show 2*((↑(i+1:ℕ)):ℤ)+1=n+2 by unfold n;push_cast;ring,pow_succ] at hv
    rw [show 2*((↑(i+2:ℕ)):ℤ)+1=n+4 by unfold n;push_cast;ring,pow_add]
    change (A.F n:ℤ)-(-1)^i*n=A.z.re*u at hu
    refine ⟨2*A.z.re*A.F (n+2)-u-2*v,?_⟩
    linear_combination A.recur n-hu-2*hv

lemma Point.odd_val {n : ℤ} (hn : n%2=1) : Odd (A.F n) := by
  have hh := A.sign hn
  unfold eps at hh
  rw [Nat.odd_iff]
  split at hh <;> omega

lemma Point.three_iff {n : ℤ} (hn : n%2=1) : (A.F n)%4=3 ↔ eps n= -1 := by
  have hh := A.sign hn
  have hs : eps n= -1 ∨ eps n=1 := by unfold eps;split <;> simp
  rcases hs with h|h <;> rw [h] at hh ⊢
  · exact iff_of_true (by omega) rfl
  exact iff_of_false (by omega) (by decide)

lemma Point.minus {n : ℤ} (hn : n%2=1) : ZMod.χ₄ (A.F n)=eps n := by
  have hh := A.sign hn
  unfold eps at *
  split_ifs at *
  · exact ZMod.χ₄_nat_three_mod_four (by omega)
  exact ZMod.χ₄_nat_one_mod_four (by omega)

def Point.symbol (A : Point d) : Pair := fun x y => jacobiSym (A.F x) (A.F y)

lemma Point.rules : Rules A.symbol := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx _
    simp only [symbol,A.neg hx]
  · intro x y hx hy
    have h := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (A.odd_val hx))
      (Nat.odd_iff.mp (A.odd_val hy))).symm
    unfold symbol swapSign
    rw [h]
    simp only [A.three_iff hx,A.three_iff hy]
    split <;> simp
  intro x y hx hy
  have he : -(A.F x:ℤ) ≡ (A.F (x+2*y):ℤ) [ZMOD (A.F y:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact A.shift hx hy
  unfold symbol
  rw [← jacobiSym.mod_left' he,jacobiSym.neg _ (A.odd_val hy),A.minus hy]

lemma Point.at_one (x : ℤ) (_ : x%2=1) : A.symbol x 1=1 := by
  rw [symbol,A.one,jacobiSym.one_right]

lemma plain_factor {w : ℕ} {a : ℤ} (hn : jacobiSym (a^2) w≠0) :
    jacobiSym (a^2) w=1 := by
  rcases eq_or_ne w 0 with e|e
  · rw [e,jacobiSym.zero_right]
  haveI : NeZero w := ⟨e⟩
  apply jacobiSym.sq_one'
  by_contra h
  have hh := jacobiSym.eq_zero_iff_not_coprime.mpr h
  rw [jacobiSym.pow_left,hh] at hn
  simp at hn

lemma Point.square_condition {p t : ℕ} (hp : (A.F p:ℕ)=t^2)
    {r : ℤ} (hr : r=p ∨ r= -(p:ℤ)) (ho : p%2=1) : Condition A.symbol r false := by
  refine ⟨A.rules,A.at_one,?_⟩
  intro q _ hn
  have he : A.F r=t^2 := by
    rcases hr with rfl|rfl
    · exact hp
    rw [A.neg (by omega : (p:ℤ)%2=1),hp]
  simp only [symbol,he,Nat.cast_pow,Bool.false_eq_true,if_false] at hn ⊢
  exact plain_factor hn

lemma Point.prime_flip {p : ℕ} (hp : p%4=1) (hps : (p:ℤ) ∣ A.z.re)
    {q : ℕ} (hq : q%2=1) : jacobiSym (p:ℤ) (A.F q)=jacobiSym p q := by
  have hq' : (q:ℤ)%2=1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hp (A.odd_val hq'),
    jacobiSym.quadratic_reciprocity_one_mod_four hp (Nat.odd_iff.mpr hq)]
  obtain ⟨i,rfl⟩ := Nat.odd_iff.mpr hq
  have had := hps.trans (A.mod_seed i)
  have hh : (-1:ℤ)^i*(2*i+1) ≡ (A.F (2*(i:ℤ)+1):ℤ) [ZMOD (p:ℤ)] :=
    Int.modEq_iff_dvd.mpr had
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← jacobiSym.mod_left' hh,
    jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four hp,one_pow,one_mul]

lemma Point.twisted_condition {p t : ℕ} (he : A.F p=p*t^2) (hps : (p:ℤ) ∣ A.z.re)
    (hp : p%4=1) : Condition A.symbol (p:ℤ) true := by
  refine ⟨A.rules,A.at_one,?_⟩
  intro q hq hn
  simp only [symbol,he,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,if_true] at hn ⊢
  rw [plain_factor (right_ne_zero_of_mul hn),mul_one,A.prime_flip hp hps hq]

end OddIndex


namespace OddIndex

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26547
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/arxiv-1801.04770.R1.H2.R1.H3.R1.lean#L25-L37 (via LTS Wiki)
-- Credit: @yuka30240
lemma common_twist {A B x : ℕ} (ha : 0 < A) (h : A * B = x ^ 2) :
    ∃ d u v : ℕ, Squarefree d ∧ d * u ^ 2 = A ∧ d * v ^ 2 = B := by
  obtain ⟨d, u, hd, hu, hA, hfree⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hux : u ^ 2 ∣ x ^ 2 := ⟨d * B, by rw [← h, ← hA]; ring⟩
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hux
  rw [← hA, hw, mul_pow, mul_assoc] at h
  have hB := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) h
  obtain ⟨v, hv⟩ := (hfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show d ∣ w ^ 2 from ⟨B, hB.symm⟩)
  refine ⟨d, u, v, hfree, by simpa [mul_comm] using hA, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [hB, hv]
  ring


lemma square_mod (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  exact (show ∀ y : Fin 8, y.val^2%8=0 ∨ y.val^2%8=1 ∨ y.val^2%8=4 by decide)
    ⟨x%8,Nat.mod_lt _ (by decide)⟩

lemma prime_test {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hs : p%8=1 ∨ p%8=7)
    {J : Pair} {m : Bool} (h : ∀ r : ℤ, (r=p ∨ r= -(p:ℤ)) → r%4=1 → Condition J r m) : False := by
  have h3 : p%3≠0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have h5 : p%5≠0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero he)
    omega
  have h7 : p%7≠0 ∨ p=7 := by
    by_cases he : p%7=0
    · exact .inr ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
       (Nat.dvd_of_mod_eq_zero he)).symm
    exact .inl he
  obtain ⟨r,hr,he⟩ : ∃ r : ℤ, (r=p ∨ r= -(p:ℤ)) ∧ r%4=1 := by
    rcases hs with ht|ht
    · exact ⟨p,.inl rfl,by omega⟩
    exact ⟨-(p:ℤ),.inr rfl,by omega⟩
  have h₁ := (h r hr he).index_one he (by omega) (by omega) (by omega)
  have := hp.one_lt
  omega

variable {d : ℕ} (A : Point d)

lemma Point.no_square {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (h : A.F p=x^2) : False := by
  have hh := A.sign (by omega : (p:ℤ)%2=1)
  rw [h] at hh
  have := square_mod x
  have hs : p%8=1 ∨ p%8=7 := by
    unfold eps at hh
    split at hh <;> omega
  exact prime_test hp ho hs (m:=false) (J:=A.symbol) fun _ hr _ =>
    A.square_condition h hr ho

lemma Point.no_multiple {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hd : (p:ℤ) ∣ A.z.re) (h : A.F p=p*x^2) : False := by
  have hh := A.sign (by omega : (p:ℤ)%2=1)
  rw [h] at hh
  have he : (p%8)*(x^2%8)%8=p*x^2%8 := (Nat.mul_mod _ _ _).symm
  have hs : p%8=1 := by
    rcases square_mod x with ht|ht|ht <;> rw [ht] at he <;>
      unfold eps at hh <;> split at hh <;> omega
  apply prime_test hp ho (Or.inl hs) (m:=true) (J:=A.symbol)
  intro r hr hr₁
  rw [show r=p by omega]
  exact A.twisted_condition h hd (by omega)

lemma Point.prime_exclusion {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hs : A.z.re*(A.F p:ℤ)=(x:ℤ)^2) : False := by
  have hz : (A.z.re.toNat:ℤ)=A.z.re := Int.toNat_of_nonneg A.pos.le
  have hu : A.z.re.toNat*A.F p=x^2 := by
    rw [← hz] at hs
    exact_mod_cast hs
  obtain ⟨e,u,v,_,hx,hy⟩ := common_twist (show 0<A.z.re.toNat by have := A.pos;omega) hu
  have hd : (e:ℤ) ∣ A.z.re := by
    rw [← hz]
    exact_mod_cast (show e ∣ A.z.re.toNat from ⟨u^2,hx.symm⟩)
  have hv : (e:ℤ) ∣ A.F p := by exact_mod_cast (show e ∣ A.F p from ⟨v^2,hy.symm⟩)
  have hpp : e ∣ p := by
    obtain ⟨i,hi⟩ := Nat.odd_iff.mpr ho
    have hpi : (p:ℤ)=2*i+1 := by exact_mod_cast hi
    have hmod := hd.trans (A.mod_seed i)
    rw [← hpi] at hmod
    have ha := dvd_sub hv hmod
    rw [sub_sub_cancel] at ha
    have hc : (e:ℤ) ∣ p := by
      rcases Nat.even_or_odd i with h|h
      · rwa [h.neg_one_pow,one_mul] at ha
      rwa [h.neg_one_pow,neg_one_mul,dvd_neg] at ha
    exact_mod_cast hc
  rcases (Nat.dvd_prime hp).mp hpp with rfl|rfl
  · rw [one_mul] at hy
    exact A.no_square hp ho hy.symm
  exact A.no_multiple hp ho hd hy.symm

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A : Point d)

lemma Point.square_step : A.z^2=2*A.step := by
  ext
  · simp only [step,sq,re_mul,re_ofNat,im_ofNat]
    linear_combination -A.norm_eq
  simp only [step,sq,im_mul,re_ofNat,im_ofNat]
  ring

lemma Point.rebase (B : Point d) (k : ℤ) (h : B.z=A.walk k) :
    B.unit=A.unit^(2*k+1) := by
  have hh : (2:RealOrder d)*B.step=2*A.rot (2*k+1) := by
    rw [← B.square_step,h,walk,mul_pow,A.square_step,A.rot_add,A.rot_one,
      two_mul k,A.rot_add]
    ring
  apply Units.ext
  change B.step=A.rot (2*k+1)
  have h₁ := congrArg Zsqrtd.re hh
  have h₂ := congrArg Zsqrtd.im hh
  simp only [re_mul,im_mul,re_ofNat,im_ofNat,zero_mul,mul_zero,add_zero] at h₁ h₂
  ext <;> omega

lemma Point.composition (B : Point d) (i j : ℤ) (h : B.z=A.walk i) :
    B.walk j=A.walk ((2*i+1)*j+i) := by
  rw [A.walk_add,walk,rot,A.rebase B i h,h,← zpow_mul]
  rfl

lemma Point.exists_at (i : ℕ) : ∃ B : Point d, B.z=A.walk i := by
  have ht := A.walk_pos_nat i
  exact ⟨⟨A.walk i,A.hd,ht.1,ht.2.1,A.walk_norm i⟩,rfl⟩

lemma Point.exclusion (i : ℕ) (hi : 0 < i) (x : ℕ) :
    (A.walk i).re≠(x:ℤ)^2 := by
  intro hs
  obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show 2*i+1≠1 by omega)
  have ho : Odd (p*t) := ⟨i,ht.symm⟩
  have hpo := Odd.of_dvd_nat ho (dvd_mul_right _ _)
  have hto := Odd.of_dvd_nat ho (dvd_mul_left _ _)
  obtain ⟨j,hj⟩ := hto
  obtain ⟨B,hB⟩ := A.exists_at j
  apply B.prime_exclusion (x:=x) hp (Nat.odd_iff.mp hpo)
  rw [B.first,A.composition B _ _ hB]
  obtain ⟨l,hl⟩ := hpo
  have he : half (p:ℤ)=l := by unfold half;omega
  have heq : (2*(j:ℤ)+1)*half (p:ℤ)+j=i := by
    rw [he]
    rw [hl,hj] at ht
    exact_mod_cast (show (2*j+1)*l+j=i by nlinarith only [ht])
  rw [heq,hs]

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A B : Point d)

def Point.back (A B : Point d) := star A.step*B.z

lemma Point.back_pos : 0<(A.back B).re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hpos : 0<A.step.re := by
    change 0<A.z.re^2-1
    nlinarith only [A.large]
  have him : 0<A.step.im := mul_pos A.pos A.other
  have h₁ := A.step_norm
  rw [norm_def] at h₁
  let w := A.step.re*B.z.re+d*A.step.im*B.z.im
  have hw : 0<w := add_pos (mul_pos hpos B.pos) (mul_pos (mul_pos hd him) B.other)
  have he : (A.back B).re*w=B.z.re^2+2*d*A.step.im^2 := by
    simp only [back,w,re_mul,re_star,im_star]
    linear_combination B.z.re^2*h₁+(d:ℤ)*A.step.im^2*B.norm_eq
  apply pos_of_mul_pos_left _ hw.le
  rw [he]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero B.pos.ne') (by positivity)

lemma Point.back_def : (A.back B).re=B.z.re-
    (d:ℤ)*A.z.im*(A.z.re*B.z.im-B.z.re*A.z.im) := by
  simp only [back,step,re_mul,re_star,im_star]
  linear_combination B.z.re*A.norm_eq

lemma Point.compare : (d:ℤ)*((A.z.re*B.z.im)^2-(B.z.re*A.z.im)^2)=
    2*(B.z.re^2-A.z.re^2) := by
  linear_combination B.z.re^2*A.norm_eq-A.z.re^2*B.norm_eq

lemma Point.back_le (h : A.z.re≤B.z.re) : (A.back B).re≤B.z.re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh := sub_nonneg.mpr (pow_le_pow_left₀ A.pos.le h 2)
  have h' := nonneg_of_mul_nonneg_right ((A.compare B).symm ▸
    (mul_nonneg (by norm_num : (0:ℤ)≤2) hh)) hd
  have he := (sq_le_sq₀ (mul_pos B.pos A.other).le (mul_pos A.pos B.other).le).mp
    (sub_nonneg.mp h')
  rw [back_def]
  exact sub_le_self _ (mul_nonneg (mul_pos hd A.other).le (sub_nonneg.mpr he))

lemma Point.back_lt (h : A.z.re<B.z.re) : (A.back B).re<B.z.re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh := sub_pos.mpr ((sq_lt_sq₀ A.pos.le B.pos.le).mpr h)
  have h' : 0<(A.z.re*B.z.im)^2-(B.z.re*A.z.im)^2 := by
    apply pos_of_mul_pos_right _ hd.le
    rw [A.compare B]
    exact mul_pos (by decide) hh
  have he := (sq_lt_sq₀ (mul_pos B.pos A.other).le (mul_pos A.pos B.other).le).mp
    (sub_pos.mp h')
  rw [back_def]
  exact sub_lt_self _ (mul_pos (mul_pos hd A.other) (sub_pos.mpr he))

lemma Point.same (h : A.z.re=B.z.re) : B.z=A.z := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh : B.z.im^2=A.z.im^2 := by
    apply mul_left_cancel₀ hd.ne'
    have h₁ := A.norm_eq
    rw [h] at h₁
    linarith only [h₁,B.norm_eq]
  ext
  · exact h.symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right
    (by have := A.other;have := B.other;omega)

def Minimal (A : Point d) := ∀ B : Point d, A.z.re ≤ B.z.re

lemma Point.down (hm : Minimal A) (hl : A.z.re<B.z.re) :
    ∃ C : Point d, C.z.re<B.z.re ∧ B.z=A.step*C.z := by
  let u := A.back B
  have h₁ : 0<u.re := A.back_pos B
  have h₂ : u.re<B.z.re := A.back_lt B hl
  have hz : B.z=A.step*u := (A.unit.mul_inv_cancel_left B.z).symm
  have hN : u.norm=2 := by rw [show u=star A.step*B.z from rfl,norm_mul,norm_conj,
    A.step_norm,B.hn,one_mul]
  have hi : u.im≠0 := by
    intro h
    rw [norm_def,h] at hN
    norm_num at hN
    rcases le_or_gt u.re 1 with hx|hx <;> nlinarith only [h₁,hx,hN]
  rcases lt_or_gt_of_ne hi with h|h
  · let C : Point d := ⟨star u,A.hd,by rw [re_star];exact h₁,by rw [im_star];exact neg_pos.mpr h,
        by rw [norm_conj,hN]⟩
    have he : (A.back C).re=B.z.re := by
      rw [hz]
      change (star A.step*star u).re=_
      rw [mul_comm,← star_mul,re_star]
    have hh : (A.back C).re≤u.re := A.back_le C (hm C)
    rw [he] at hh
    exact (not_le.mpr h₂ hh).elim
  exact ⟨⟨u,A.hd,h₁,h,hN⟩,h₂,hz⟩

lemma Point.orbit (A B : Point d) (hm : Minimal A) : ∃ n : ℕ, B.z=A.walk n := by
  rcases (hm B).eq_or_lt with he|hl
  · exact ⟨0,by rw [Nat.cast_zero,A.walk_zero];exact A.same B he⟩
  obtain ⟨C,hc,hh⟩ := A.down B hm hl
  obtain ⟨n,hn⟩ := Point.orbit A C hm
  exact ⟨n+1,by rw [Nat.cast_succ,add_comm,A.walk_add,A.rot_one,← hn,hh]⟩
termination_by B.z.re.toNat
decreasing_by have := C.pos;omega

lemma least (P : Point d) : ∃ A : Point d, Minimal A := by
  classical
  have h : ∃ n : ℕ, ∃ B : Point d, B.z.re.toNat=n := ⟨_,P,rfl⟩
  obtain ⟨A,ha⟩ := Nat.find_spec h
  refine ⟨A,fun B => ?_⟩
  have he := Nat.find_min' h (show ∃ C : Point d, C.z.re.toNat=B.z.re.toNat from ⟨B,rfl⟩)
  have := A.pos
  have := B.pos
  omega

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d x y u v : ℕ}

lemma from_quartic (ho : Odd d) (h : d*u^2+2=x^4) :
    ∃ P : Point d, P.z=⟨(x:ℤ)^2,u⟩ := by
  have hx : 1<x := by
    by_contra! he
    interval_cases x <;> norm_num at h <;> omega
  have hu : 0<u := by
    by_contra! he
    rw [show u=0 by omega] at h
    have hh := Nat.pow_le_pow_left (show 2≤x by omega) 4
    norm_num at h hh
    omega
  refine ⟨⟨⟨(x:ℤ)^2,u⟩,ho,by dsimp;positivity,by dsimp;positivity,?_⟩,rfl⟩
  rw [Zsqrtd.norm_def]
  have hh : (d:ℤ)*u^2+2=(x:ℤ)^4 := by exact_mod_cast h
  dsimp
  linear_combination -hh

lemma start_of_square (A B : Point d) (h : Minimal A) (hx : B.z.re=(x:ℤ)^2) :
    B.z=A.z := by
  obtain ⟨n,hn⟩ := A.orbit B h
  by_cases h0 : n=0
  · rw [hn,h0,Nat.cast_zero,A.walk_zero]
  exact (A.exclusion n (by omega) x (hn ▸ hx)).elim

/-- The case with first coefficient one of Yuan and Li, Theorem 1.4.
    The coefficient d need not be squarefree. -/
theorem unique (ho : Odd d) (h : d*u^2+2=x^4) (k : d*v^2+2=y^4) :
    x=y ∧ u=v := by
  obtain ⟨P,hP⟩ := from_quartic ho h
  obtain ⟨Q,hQ⟩ := from_quartic ho k
  obtain ⟨A,ha⟩ := least P
  have hp := start_of_square (x:=x) A P ha (by rw [hP])
  have hq := start_of_square (x:=y) A Q ha (by rw [hQ])
  have he := hp.trans hq.symm
  rw [hP,hQ] at he
  have h₁ : (x:ℤ)^2=(y:ℤ)^2 := congrArg Zsqrtd.re he
  have h₂ : (u:ℤ)=v := congrArg Zsqrtd.im he
  have hx := (sq_eq_sq_iff_eq_or_eq_neg.mp h₁)
  omega

end OddIndex

end TwoLogs
end

theorem omaChildProof0 : OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1.H1 := by
  intro d X Y u v _ hd _ _ hx hy
  exact (TwoLogs.OddIndex.unique hd hx hy).1

end

section

/-!
# A prime of exceptional multiplicity in a ramified trace tower

A counterexample would give five consecutive fifth powers after removing
the ramified prime. The parent step supplies the equivalence with the
valuation test and the divisibility of the consecutive multipliers.

* Index 3 leads to a rational descent on a twist of the fifth cyclotomic
  polynomial. See cyclotomic_five.
* Index 5 is excluded by a polynomial gap at the next two levels.
* Index 7 uses the product of levels two and three and explicit alternating
  truncations of a binomial series.
* For p at least 11 set s to the small quadratic unit raised to p².
  Combine the last three quotients with weights summing to five.
  In make_approximation a weighted pigeonhole argument produces two
  integer polynomials P,Q with high contact at zero. Repeated operations
  preserving that contact give exact identities at the conjugate of s.
  Their first determinant has a root there of high multiplicity, which
  contradicts its coefficient sum. See determinant_contradiction and large_gap.

The use of the last three quotients is motivated by the ordinary integer
case of Bennett and Levin, The Nagell–Ljunggren equation via Runge’s
method, Theorem 4 and section 5, https://arxiv.org/abs/1312.4037 .
The reciprocal quadratic unit and the auxiliary determinant argument
are treated directly here.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378933
-- Parent trace identities by @yuka30240, via the imported reductions.

noncomputable section
namespace TwoLogs

/-! ## A fifth cyclotomic divisor of the first ramified quotient

This section uses the squarefree part with odd valuations only.
The descent and the finite congruence checks do not assume squarefreeness of the seed.
-/
namespace Ramified
open NumberTheorySymbols

lemma take_square {k x a b w : ℕ} (hk : 0<k) (hx : 0<x) (hf : Squarefree k)
    (he : k*x^2*a=b*w^2) : k ∣ a*b := by
  have h₁ : x^2 ∣ (b*w)^2 := by
    refine ⟨k*a*b,?_⟩
    rw [show (b*w)^2=b*w^2*b by ring,← he]
    ring
  obtain ⟨r,hr⟩ := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp h₁
  have h₂ : k*(a*b)=r^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hx 2)
    rw [← mul_pow,← hr,show x^2*(k*(a*b))=k*x^2*a*b by ring,he]
    ring
  obtain ⟨s,hs⟩ := (hf.dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp
    (show k ∣ r^2 from ⟨_,h₂.symm⟩)
  refine ⟨s^2, Nat.eq_of_mul_eq_mul_left hk ?_⟩
  rw [h₂,hs]
  ring

lemma cyclotomic_descent {z c b w : ℤ} (he : c*(z^5-1)=b*w^2) :
    ∃ k u : ℕ, 0<k ∧ 0<u ∧ Squarefree k ∧
      (k:ℤ)*u^2=z^4+z^3+z^2+z+1 ∧ (k:ℤ) ∣ 5*c*b := by
  let N := z^4+z^3+z^2+z+1
  have hN : 0<N := by
    have h : 2*N=(z^2+z)^2+(z+1)^2+z^4+1 := by unfold N;ring
    nlinarith only [h,sq_nonneg (z^2+z),sq_nonneg (z+1),sq_nonneg (z^2)]
  obtain ⟨k,u,hk,hu,hs,hf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0<N.toNat)
  have h₀ : (k:ℤ)*u^2=N := by
    have he' := congrArg (fun t : ℕ => (t:ℤ)) hs
    simp only [Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hN.le] at he'
    rw [mul_comm,he']
  refine ⟨k,u,hk,hu,hf,h₀,?_⟩
  have h : (k:ℤ)*u^2*(c*(z-1))=b*w^2 := by rw [h₀,← he];unfold N;ring
  have hd : (k:ℤ) ∣ (c*(z-1))*b := by
    rw [Int.natCast_dvd,Int.natAbs_mul]
    apply take_square hk hu hf (w:=w.natAbs)
    have hh := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using hh
  obtain ⟨r,hr⟩ := hd
  refine ⟨(u:ℤ)^2*c*b-r*(z^3+2*z^2+3*z+4),?_⟩
  unfold N at h₀
  linear_combination -(c*b)*h₀-(z^3+2*z^2+3*z+4)*hr

lemma sq_odd_mod {k u : ℕ} {z : ℤ} (ho : z%2=1)
    (h : (k:ℤ)*u^2=z^4+z^3+z^2+z+1) :
    k%2=1 ∧ u%2=1 ∧ k%8=(z^4+z^3+z^2+z+1)%8 := by
  have hz : ∀ a b t : ZMod 8,
      t.val%2=1 → a*b^2=t^4+t^3+t^2+t+1 →
      a.val%2=1 ∧ b.val%2=1 ∧ a=t^4+t^3+t^2+t+1 := by decide +kernel
  have hm : (k:ZMod 8)*u^2=(z:ZMod 8)^4+z^3+z^2+z+1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_one] using
      congrArg (fun x : ℤ => (x:ZMod 8)) h
  have ht := hz k u z (by have := ZMod.val_intCast (n:=8) z;omega) hm
  obtain ⟨ha,hb,hc⟩ := ht
  rw [ZMod.val_natCast] at ha hb
  have hd : (k:ZMod 8)=((z^4+z^3+z^2+z+1:ℤ):ZMod 8) := by push_cast;exact hc
  have he := congrArg ZMod.val hd
  rw [ZMod.val_natCast] at he
  have := ZMod.val_intCast (n:=8) (z^4+z^3+z^2+z+1)
  omega

end Ramified


namespace Ramified
open NumberTheorySymbols

lemma cyclo_mod {k u : ℕ} {z : ℤ} (h : (k:ℤ)*u^2=z^4+z^3+z^2+z+1)
    (q : ℕ) : (k:ZMod q)*u^2=(z:ZMod q)^4+z^3+z^2+z+1 := by
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_one] using
    congrArg (fun x : ℤ => (x:ZMod q)) h

lemma mod_neg {k u t : ℕ}
    (h : (k:ℤ)*u^2=(-(t:ℤ))^4+(-(t:ℤ))^3+(-(t:ℤ))^2+(-(t:ℤ))+1) (q : ℕ) :
    (k:ZMod q)*u^2=(t:ZMod q)^4-t^3+t^2-t+1 := by
  have hh := cyclo_mod h q
  push_cast at hh
  linear_combination hh

lemma reduce_three {w t : ℕ} (hd : 3 ∣ w) (hx : 2*w^2=3*(t^5+1)) :
    2 ∣ w ∧ 5 ∣ w ∧ ∃ u : ℕ, (5:ℤ)*u^2=(t:ℤ)^4-t^3+t^2-t+1 := by
  have h : 2*(w:ℤ)^2=3*((t:ℤ)^5+1) := by exact_mod_cast hx
  obtain ⟨k,u,hk,_,_,hy,hk'⟩ := cyclotomic_descent (z:= -(t:ℤ)) (c:= -3)
    (b:=2) (w:=w) (by linear_combination -h)
  have hk30 : k ∣ 30 := by rw [Int.natCast_dvd] at hk';exact hk'
  have hv : k≤30 := Nat.le_of_dvd (by decide) hk30
  have hodd : t%2=1 := by
    have hu : t^5%2=1 := by omega
    rw [Nat.pow_mod] at hu
    by_contra ht
    rw [show t%2=0 by omega] at hu
    norm_num at hu
  have ho := sq_odd_mod (z:= -(t:ℤ)) (by omega) hy
  have hm : (k:ZMod 3)=2 := by
    obtain ⟨a,ha⟩ := hd
    have h' : t^5+1=6*a^2 := by
      rw [ha] at hx
      nlinarith only [hx]
    have p : (t:ZMod 3)^5+1=6*(a:ZMod 3)^2 := by
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun x : ℕ => (x:ZMod 3)) h'
    have key : ∀ t a k u : ZMod 3, t^5+1=6*a^2 → k*u^2=t^4-t^3+t^2-t+1 → k=2 := by decide +kernel
    exact key _ _ _ _ p (mod_neg hy 3)
  have hke : k=5 := by
    have hm' := congrArg ZMod.val hm
    rw [ZMod.val_natCast,show (2:ZMod 3).val=2 by decide] at hm'
    have tab : ∀ r : Fin 31, r.val ∣ 30 → r.val%3=2 → r.val%2=1 → r.val=5 := by decide +kernel
    exact tab ⟨k,by omega⟩ hk30 hm' ho.1
  subst k
  have hh (q : ℕ) : 2*(w:ZMod q)^2=3*((t:ZMod q)^5+1) := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x:ZMod q)) hx
  have h8 : ∀ t w u : ZMod 8, 2*w^2=3*(t^5+1) → 5*u^2=t^4-t^3+t^2-t+1 →
      w.val%2=0 := by decide +kernel
  have h5 : ∀ t w : ZMod 5, 2*w^2=3*(t^5+1) → t^4-t^3+t^2-t+1=0 → w=0 := by decide +kernel
  have hx8 := h8 t w u (hh _) (by simpa only [Nat.cast_ofNat] using mod_neg hy 8)
  have hx5 := h5 t w (hh _) (by
    have hb := mod_neg hy 5
    rw [ZMod.natCast_self,zero_mul] at hb
    exact hb.symm)
  rw [ZMod.val_natCast] at hx8
  refine ⟨by omega,(ZMod.natCast_eq_zero_iff _ _).mp hx5,u,?_⟩
  push_cast at hy
  linear_combination hy

end Ramified


namespace Ramified
open NumberTheorySymbols

lemma symbol_congr {a b : ℤ} {k : ℕ} (hd : (k:ℤ) ∣ b-a) :
    jacobiSym a k=jacobiSym b k := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd).eq

lemma symbol_of_factor {a b w : ℤ} {q : ℕ} (hd : (q:ℤ) ∣ b-a*w^2)
    (h : jacobiSym b q ≠ 0) : jacobiSym a q = jacobiSym b q := by
  have hv := symbol_congr hd
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at hv
  rcases jacobiSym.trichotomy w q with h'|h'|h' <;> rw [h'] at hv <;> norm_num at hv
  · exact (h hv.symm).elim
  · exact hv
  · exact hv

end Ramified


namespace Ramified
open NumberTheorySymbols

lemma flip_seven {k : ℕ} (ho : k%2=1) : jacobiSym (-7) k=jacobiSym k 7 := by
  have h := jacobiSym.neg 7 (Nat.odd_iff.mpr ho)
  rw [h]
  rcases (show k%4=1 ∨ k%4=3 by omega) with h₁|h₁
  · rw [ZMod.χ₄_nat_one_mod_four h₁,one_mul]
    exact (jacobiSym.quadratic_reciprocity_one_mod_four h₁ (by decide : Odd (7:ℕ))).symm
  rw [ZMod.χ₄_nat_three_mod_four h₁,neg_one_mul]
  exact (jacobiSym.quadratic_reciprocity_three_mod_four h₁ (by decide : (7:ℕ)%4=3)).symm

lemma reduce_seven {w t : ℕ} (hd : 7 ∣ w)
    (he : 8*w^6+28*w^2=7*(t^5+1)+28*w^4) : 5 ∣ w := by
  by_contra hw
  have h : 8*(w:ℤ)^6+28*(w:ℤ)^2=7*((t:ℤ)^5+1)+28*(w:ℤ)^4 := by exact_mod_cast he
  let B := 2*(w:ℤ)^4-7*(w:ℤ)^2+7
  obtain ⟨k,u,_,_,_,hs,hdiv⟩ := cyclotomic_descent (z:= -(t:ℤ)) (c:= -7)
    (b:=4*B) (w:=w) (by unfold B;linear_combination -h)
  have hodd : t%2=1 := by
    have hv : t^5%2=1 := by omega
    rw [Nat.pow_mod] at hv
    by_contra ht
    rw [show t%2=0 by omega] at hv
    norm_num at hv
  have ho := (sq_odd_mod (z:= -(t:ℤ)) (by omega) hs).1
  have hn5 : ¬ 5 ∣ k := by
    intro hz
    have h5 : 8*(w:ZMod 5)^6+28*(w:ZMod 5)^2=7*((t:ZMod 5)^5+1)+28*(w:ZMod 5)^4 := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
        congrArg (fun x : ℕ => (x:ZMod 5)) he
    have hs' := mod_neg hs 5
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hz,zero_mul] at hs'
    have tab : ∀ w t : ZMod 5, 8*w^6+28*w^2=7*(t^5+1)+28*w^4 →
        0=t^4-t^3+t^2-t+1 → w=0 := by decide +kernel
    exact hw ((ZMod.natCast_eq_zero_iff _ _).mp (tab w t h5 hs'))
  have ht : t%7=6 := by
    obtain ⟨v,hv⟩ := hd
    have h₁ : 7 ∣ t^5+1 := by
      rw [hv] at he
      refine ⟨8*7^4*v^6+28*v^2-28*7^2*v^4,?_⟩
      have h₀ : 7*(t^5+1)+49*(28*7^2*v^4)=49*(8*7^4*v^6+28*v^2) := by
        nlinarith only [he]
      omega
    have h' := Nat.mod_eq_zero_of_dvd h₁
    rw [Nat.add_mod,Nat.pow_mod] at h'
    have tab : ∀ a : Fin 7, (a.val^5%7+1%7)%7=0 → a.val=6 := by decide +kernel
    exact tab ⟨t%7,by omega⟩ h'
  have h7 : (7:ℤ) ∣ 5-(k:ℤ)*u^2 := by
    have ht' : (-(t:ℤ)) ≡ 1 [ZMOD 7] := by unfold Int.ModEq;omega
    have ha := ((((ht'.pow 4).add (ht'.pow 3)).add (ht'.pow 2)).add ht').add_right 1
    rw [hs]
    exact Int.modEq_iff_dvd.mp (ha.trans (by decide : (1:ℤ)^4+1^3+1^2+1+1 ≡ 5 [ZMOD 7]))
  have hn7 : ¬7 ∣ k := by
    rintro ⟨r,hr⟩
    rw [hr] at h7
    push_cast at h7
    rw [mul_assoc] at h7
    omega
  have hco : IsCoprime (k:ℤ) 140 := by
    have h₂ := (Nat.odd_iff.mpr ho).coprime_two_right.pow_right 2
    have h₅ := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hn5).symm
    have h₇ := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr hn7).symm
    exact ((h₂.mul_right h₅).mul_right h₇).isCoprime
  have hb : (k:ℤ) ∣ B := by
    apply hco.dvd_of_dvd_mul_left
    rw [show 140*B= -(5*(-7)*(4*B)) by ring,dvd_neg]
    exact hdiv
  have hJ : jacobiSym 5 7= -1 := by norm_num
  have hK : jacobiSym (-7) k= -1 := (flip_seven ho).trans
    ((symbol_of_factor (a:=k) (b:=5) (q:=7) (w:=u) h7 (by rw [hJ];decide)).trans hJ)
  have hsq : (k:ℤ) ∣ (4*(w:ℤ)^2-7)^2- -7 := by
    rw [show (4*(w:ℤ)^2-7)^2- -7=8*B by unfold B;ring]
    exact dvd_mul_of_dvd_right hb _
  have hne := (symbol_congr hsq).symm.trans hK
  rw [jacobiSym.pow_left] at hne
  nlinarith only [hne,sq_nonneg (jacobiSym (4*(w:ℤ)^2-7) k)]

end Ramified


namespace Ramified

/- A rational descent at 2. We only need the two square classes represented by 1
   and 5 and do not need a rank computation. -/
lemma reduce_fraction (x : ℚ) (hx : 0<x) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧ x*v=u ∧ x.den=v := by
  refine ⟨x.num.natAbs,x.den,Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne',
    x.den_pos,x.reduced,?_,rfl⟩
  have h' : (x.num.natAbs:ℚ)=x.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]
  rw [h']
  exact ((div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den).symm

lemma int_square_of_rat {a : ℤ} {r : ℚ} (h : (a:ℚ)=r^2) :
    ∃ k : ℤ, a=k^2 := by
  obtain ⟨k,hk⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (a:ℚ) from
    ⟨r,by rw [h,sq]⟩)
  exact ⟨k,by rw [hk,sq]⟩

lemma twist_root {u v : ℕ} (hu : 0<u) (hv : 0<v) (hco : u.Coprime v)
    {C : ℤ} {t : ℚ} (he : ((u:ℤ)*v*((u:ℤ)^2+125*(v:ℤ)^2-C*u*v) : ℤ) = t^2 ∨
       (-((u:ℤ)*v*((u:ℤ)^2+125*(v:ℤ)^2-C*u*v)) : ℤ) = t^2) :
    ∃ m : ℕ, u*v=m^2 ∨ u*v=5*m^2 := by
  let E : ℤ := (u:ℤ)^2+125*(v:ℤ)^2-C*u*v
  obtain ⟨k,m,hk,hm,hf,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hu hv)
  have h : k*m^2=u*v := by rw [mul_comm,hf]
  have hsq : ∃ r : ℕ, k*m^2*E.natAbs=1*r^2 := by
    rw [h]
    rcases he with he|he
    · obtain ⟨r,hr⟩ := int_square_of_rat he
      refine ⟨r.natAbs,?_⟩
      simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,one_mul] using
        congrArg Int.natAbs hr
    obtain ⟨r,hr⟩ := int_square_of_rat he
    refine ⟨r.natAbs,?_⟩
    simpa only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,one_mul] using
      congrArg Int.natAbs hr
  obtain ⟨r,hr⟩ := hsq
  have hkE : (k:ℤ) ∣ E := by
    rw [Int.natCast_dvd]
    simpa only [mul_one] using take_square hk hm hs hr
  have hkF : k ∣ u^2+125*v^2 := by
    have hh : (k:ℤ) ∣ (u:ℤ)*v := by exact_mod_cast (show k ∣ u*v from ⟨_,h.symm⟩)
    have hd : (k:ℤ) ∣ (u:ℤ)^2+125*(v:ℤ)^2 := by
      rw [show (u:ℤ)^2+125*(v:ℤ)^2=E+C*((u:ℤ)*v) by unfold E;ring]
      exact dvd_add hkE (dvd_mul_of_dvd_right hh C)
    exact_mod_cast hd
  have huv : k ∣ u*v := ⟨_,h.symm⟩
  have h₁ : k ∣ u^3 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left huv (125*v))).mp
    rw [show u*v*(125*v)+u^3=u*(u^2+125*v^2) by ring]
    exact dvd_mul_of_dvd_right hkF u
  have h₂ : k ∣ 125*v^3 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left huv u)).mp
    rw [show u*v*u+125*v^3=v*(u^2+125*v^2) by ring]
    exact dvd_mul_of_dvd_right hkF v
  have h₃ := Nat.dvd_gcd (dvd_mul_of_dvd_right h₁ 125) h₂
  rw [Nat.gcd_mul_left,((hco.pow_left 3).pow_right 3).gcd_eq_one,mul_one] at h₃
  have hd : k ∣ 5 := (hs.dvd_pow_iff_dvd (by decide : (3:ℕ)≠0)).mp h₃
  refine ⟨m,?_⟩
  rcases (Nat.dvd_prime (by decide : (5:ℕ).Prime)).mp hd with hk'|hk'
  · left
    rw [hk',one_mul] at h
    exact h.symm
  right
  rw [hk'] at h
  exact h.symm

lemma square_choice {A B t : ℚ} {C : ℤ} (ha : 0<A) (hab : A*B=125)
    (hs : A+B=C+t^2 ∨ A+B=C-t^2) :
    ∃ r : ℚ, 0<r ∧ (A=r^2 ∨ B=r^2) := by
  obtain ⟨u,v,hu,hv,hc,he,_⟩ := reduce_fraction _ ha
  have hu' : (0:ℚ)<u := by exact_mod_cast hu
  have hv' : (0:ℚ)<v := by exact_mod_cast hv
  have hb : B*u=125*v := by rw [← he];linear_combination v*hab
  have heq : (u:ℚ)*v*(u^2+125*(v:ℚ)^2-C*u*v)=(t*u*v)^2 ∨
      -((u:ℚ)*v*(u^2+125*(v:ℚ)^2-C*u*v))=(t*u*v)^2 := by
    rcases hs with hh|hh
    · left
      linear_combination ((u:ℚ)*v)^2*hh-u^2*(v:ℚ)*he-u*(v:ℚ)^2*hb
    right
    linear_combination -((u:ℚ)*v)^2*hh+u^2*(v:ℚ)*he+u*(v:ℚ)^2*hb
  obtain ⟨m,h⟩ := twist_root hu hv hc (C:=C) (t:=t*u*v) (by push_cast;exact heq)
  have hm : 0 < m := by
    by_contra! hm
    rw [show m=0 by omega] at h
    have hm' := Nat.mul_pos hu hv
    simp at h
    omega
  rcases h with h|h
  · have h' : (u:ℚ)*v=(m:ℚ)^2 := by exact_mod_cast h
    refine ⟨m/(v:ℚ),by positivity,Or.inl ?_⟩
    rw [div_pow,eq_div_iff (by positivity)]
    linear_combination v*he+h'
  have h' : (u:ℚ)*v=5*(m:ℚ)^2 := by exact_mod_cast h
  refine ⟨25*m/(u:ℚ),by positivity,Or.inr ?_⟩
  rw [div_pow,eq_div_iff (by positivity)]
  linear_combination u*hb+125*h'

end Ramified


namespace Ramified

lemma odd_at_least_one {r s : ℕ} (hc : r.Coprime s) : r%2=1 ∨ s%2=1 := by
  by_contra! hn
  have h := Nat.dvd_gcd (by omega : 2 ∣ r) (by omega : 2 ∣ s)
  rw [hc.gcd_eq_one] at h
  omega

lemma negative_quartic {x y : ℚ} (hx : 0<x)
    (he : y^2= -x^4+50*x^2-125) : False := by
  obtain ⟨r,s,_,hs,hc,he',_⟩ := reduce_fraction _ hx
  have hv : ((-(r:ℤ)^4+50*(r:ℤ)^2*s^2-125*(s:ℤ)^4:ℤ):ℚ)=(y*s^2)^2 := by
    push_cast
    rw [← he']
    linear_combination -((s:ℚ)^4)*he
  obtain ⟨z,hz⟩ := int_square_of_rat hv
  have hm : -(r:ZMod 32)^4+50*(r:ZMod 32)^2*s^2-125*(s:ZMod 32)^4=(z:ZMod 32)^2 := by
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast,
      Int.cast_pow,Int.cast_ofNat] using congrArg (fun i : ℤ => (i:ZMod 32)) hz
  have tab : ∀ a b : ZMod 32, a.val%2=1 ∨ b.val%2=1 →
      let j := -a^4+50*a^2*b^2-125*b^4
      j.val%8=7 ∨ j.val%8=3 ∨ j.val=20 := by decide +kernel
  have ns : ∀ a : ZMod 32, ¬((a^2).val%8=7 ∨ (a^2).val%8=3 ∨ (a^2).val=20) := by decide +kernel
  have hh := tab r s (by rw [ZMod.val_natCast,ZMod.val_natCast];have := odd_at_least_one hc;omega)
  exact ns z (by rw [← hm];exact hh)

lemma plus_quartic_odd {r s : ℕ} {z : ℤ} (hc : r.Coprime s)
    (hz : (r:ℤ)^4-25*(r:ℤ)^2*s^2+125*(s:ℤ)^4=z^2) :
    Odd ((r:ℤ)^4-125*(s:ℤ)^4) := by
  have hm : (r:ZMod 8)^4-25*(r:ZMod 8)^2*s^2+125*(s:ZMod 8)^4=(z:ZMod 8)^2 := by
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      Int.cast_pow,Int.cast_ofNat] using congrArg (fun i : ℤ => (i:ZMod 8)) hz
  have tab : ∀ a b c : ZMod 8, a.val%2=1 ∨ b.val%2=1 →
      a^4-25*a^2*b^2+125*b^4=c^2 → (a^4-125*b^4).val%2=1 := by decide +kernel
  have hh := tab r s z (by rw [ZMod.val_natCast,ZMod.val_natCast];have := odd_at_least_one hc;omega) hm
  have ha : (((r:ℤ)^4-125*(s:ℤ)^4:ℤ):ZMod 8)=(r:ZMod 8)^4-125*(s:ZMod 8)^4 := by push_cast;rfl
  rw [← ha] at hh
  have := ZMod.val_intCast (n:=8) ((r:ℤ)^4-125*(s:ℤ)^4)
  exact Int.odd_iff.mpr (by omega)

end Ramified


namespace Ramified

lemma no_neg_choice {u v : ℚ} (hv : 0<v)
    (h : v^4+125=v^2*(50-(2*u)^2)) : False := by
  exact negative_quartic (y:=2*u*v) hv (by linear_combination h)

lemma get_square_from_pair {a b t : ℚ} {c : ℤ} (ha : 0<a) (hab : a*b=125)
    (hs : a+b=c+t^2 ∨ a+b=c-t^2) :
    ∃ r : ℚ, 0<r ∧ r^4+125=r^2*(a+b) := by
  obtain ⟨r,hr,hr'⟩ := square_choice ha hab hs
  refine ⟨r,hr,?_⟩
  rcases hr' with rfl|rfl <;> linear_combination -hab

lemma lift_halves {u t : ℚ} (h : u^4+125=u^2*(25+t^2)) :
    ∃ v : ℚ, 0<v ∧ v^4+50*v^2+125=(2*u*v)^2 := by
  let a := 2*u^2-25+2*u*t
  let b := 2*u^2-25-2*u*t
  have hab : a*b=125 := by unfold a b;linear_combination 4*h
  have hs : a+b= -50+(2*u)^2 := by unfold a b;ring
  rcases lt_trichotomy 0 a with ha|ha|ha
  · obtain ⟨v,hv,hv'⟩ := get_square_from_pair (c:=-50) (t:=2*u) ha hab
      (Or.inl (by push_cast;exact hs))
    refine ⟨v,hv,?_⟩
    rw [hs] at hv'
    linear_combination hv'
  · rw [← ha,zero_mul] at hab
    norm_num at hab
  obtain ⟨v,hv,hv'⟩ := get_square_from_pair (c:=50) (t:=2*u) (neg_pos.mpr ha)
    (b:=-b) (by rw [neg_mul_neg,hab]) (Or.inr (by push_cast;linear_combination -hs))
  exact (no_neg_choice (u:=u) hv (by linear_combination hv'-v^2*hs)).elim

lemma get_next_root {u v : ℚ} (h : v^4+50*v^2+125=(2*u*v)^2) :
    ∃ r : ℚ, 0<r ∧ r^4+125=r^2*(25+v^2) ∧
      (r^4-125)^2=4*u^2*r^2*(r^4-25*r^2+125) := by
  let a := (v^2+25+2*u*v)/2
  let b := (v^2+25-2*u*v)/2
  have hab : a*b=125 := by unfold a b;linear_combination h/4
  have hs : a+b=25+v^2 := by unfold a b;ring
  have ha : 0<a := by
    have hp : 0<a*b := by rw [hab];norm_num
    rcases (mul_pos_iff.mp hp) with h'|h'
    · exact h'.1
    nlinarith only [h'.1,h'.2,hs,sq_nonneg v]
  obtain ⟨r,hr,he⟩ := get_square_from_pair (c:=25) (t:=v) ha hab
    (Or.inl (by push_cast;exact hs))
  rw [hs] at he
  refine ⟨r,hr,he,?_⟩
  linear_combination (r^4+125+r^2*(25+v^2)-4*u^2*r^2)*he+r^4*h

end Ramified

namespace Ramified

lemma denominator_step {u v r : ℚ} (hu : 0<u) (hr : 0<r)
    (he : r^4+125=r^2*(25+v^2))
    (hf : (r^4-125)^2=4*u^2*r^2*(r^4-25*r^2+125))
    {m : ℕ} (hd : 2^m ∣ r.den) : 2^(m+1) ∣ u.den := by
  obtain ⟨R,S,_,_,hc,hr',hS⟩ := reduce_fraction _ hr
  obtain ⟨U,D,_,_,_,hu',hD⟩ := reduce_fraction _ hu
  have hsq : (((R:ℤ)^4-25*(R:ℤ)^2*S^2+125*(S:ℤ)^4:ℤ):ℚ)=(v*R*S)^2 := by
    push_cast
    rw [← hr']
    linear_combination (S:ℚ)^4*he
  obtain ⟨z,hz⟩ := int_square_of_rat hsq
  have odd := plus_quartic_odd hc hz
  have hi : ((D:ℤ)*((R:ℤ)^4-125*(S:ℤ)^4))^2=(2*(S:ℤ)*R*U*z)^2 := by
    rw [mul_pow _ z,← hz]
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [← hu',← hr']
    linear_combination (D:ℚ)^2*(S:ℚ)^8*hf
  let N := (R:ℤ)^4-125*(S:ℤ)^4
  have h₁ : D*N.natAbs=2*S*R*U*z.natAbs := by
    have h₂ := congrArg Int.natAbs hi
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      show (2:ℤ).natAbs=2 by rfl] at h₂
    exact Nat.pow_left_injective (by decide : (2:ℕ)≠0) h₂
  rw [hS] at hd
  rw [hD]
  apply (((show Odd N.natAbs from odd.natAbs).coprime_two_right.symm.pow_left (m+1)).dvd_mul_right
    (m:=D)).mp
  rw [h₁,pow_succ']
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (mul_dvd_mul_left _ hd) _) _) _

lemma every_den {u t : ℚ} (hu : 0<u) (he : u^4+125=u^2*(25+t^2))
    (m : ℕ) : 2^m ∣ u.den := by
  induction m generalizing u t with
  | zero => simp
  | succ m ih =>
    obtain ⟨v,_,hv'⟩ := lift_halves he
    obtain ⟨r,hr,h₁,h₂⟩ := get_next_root hv'
    exact denominator_step hu hr h₁ h₂ (ih hr h₁)

lemma no_base_quartic {u t : ℚ} (hu : 0<u) (he : u^4+125=u^2*(25+t^2)) :
    False := by
  have h := Nat.le_of_dvd u.den_pos (every_den hu he u.den)
  have hg : ∀ n : ℕ, n<2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ];omega
  exact (hg _).not_ge h

end Ramified


namespace Ramified

/-- The normalization is motivated by Jianing Song's note for OEIS A323748, p.4
(https://oeis.org/A323748/a323748.pdf#page=4). The argument above uses only
elementary square classes and a descent on the powers of 2 in a denominator. -/
theorem cyclotomic_five {x y : ℚ} (h : x^4+x^3+x^2+x+1=5*y^2) : x=1 := by
  by_contra hn
  have h₁ : x-1≠0 := sub_ne_zero.mpr hn
  let a := 25*(x^2+1+2*|y|)/(x-1)^2
  let b := 25*(x^2+1-2*|y|)/(x-1)^2
  let t := 5*(x+1)/(x-1)
  have ha : 0<a := by unfold a;positivity
  have hab : a*b=125 := by
    unfold a b
    rw [div_mul_div_comm,div_eq_iff (by positivity)]
    linear_combination 500*h-2500*(sq_abs y)
  have hs : a+b=25+t^2 := by unfold a b t;field_simp;ring
  obtain ⟨u,hu,he⟩ := get_square_from_pair (c:=25) (t:=t) ha hab
    (Or.inl (by push_cast;exact hs))
  rw [hs] at he
  exact no_base_quartic hu he

theorem no_three {w t : ℕ} (hd : 3 ∣ w) (hx : 2*w^2=3*(t^5+1)) : False := by
  obtain ⟨_,_,u,h⟩ := reduce_three hd hx
  have h' : (5:ℚ)*u^2=(t:ℚ)^4-t^3+t^2-t+1 := by exact_mod_cast h
  have hz := cyclotomic_five (x:=-(t:ℚ)) (y:=u) (by linear_combination -h')
  linarith only [hz,show (0:ℚ)≤t by positivity]

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2
open OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1

section Layers
variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma first_five_levels {g p : ℕ} (hg : 3≤g) (hp : p.Prime) (ho : Odd p) (hd : p ∣ g)
    (hnone : ¬∃ q : ℕ, q.Prime ∧ p<q ∧ ¬q ∣ g ∧
      (q:ℤ) ∣ 1-(T ℤ ((p^5:ℕ):ℤ)).eval (1-((g^10:ℕ):ℤ)) ∧
      ¬5 ∣ ((T ℤ (q:ℤ)).eval (1-((g^10:ℕ):ℤ))-(1-((g^10:ℕ):ℤ))).natAbs.factorization q)
    (j : ℕ) (hj : j≤5) :
    ∃ t : ℕ, V (g^10) (p^j)=g^10*(p^(2*j)*t^10) := by
  have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
  have hp3 : p^3 ∣ g^10 :=
    dvd_trans (pow_dvd_pow p (by decide : 3≤10)) (pow_dvd_pow_of_dvd hd 10)
  apply (power_iff V hv hx hp ho hp3 j 5).mpr
  intro q hq hlt hqx hqd
  by_contra he
  have hqg : ¬ q ∣ g := fun hqg => hqx (dvd_pow hqg (by decide : 10≠0))
  refine hnone ⟨q,hq,hlt,hqg,?_,he⟩
  rw [← odd_value V hv hx (show Odd (p^5) from ho.pow)]
  exact_mod_cast hqd.trans (index_dvd V hv hx ho.pow (pow_dvd_pow p hj))

lemma one_layer {x p : ℕ} (hx : 3≤x) (hp : p.Prime) (ho : Odd p) (hd : p^3 ∣ x)
    (hs : ∀ j : ℕ, j≤5 → ∃ t : ℕ, V x (p^j)=x*(p^(2*j)*t^10))
    (j : ℕ) (hj : j<5) :
    ∃ t : ℕ, V (V x (p^j)) p=V x (p^j)*(p^2*t^10) := by
  have hpos := pow_pos hp.pos j
  have hx' := hx.trans (le_value V hv hx hpos)
  obtain ⟨u,hu⟩ := hs j hj.le
  obtain ⟨v,he⟩ := hs (j+1) hj
  have hd' : p^3 ∣ V x (p^j) := by rw [hu];exact dvd_mul_of_dvd_left hd _
  obtain ⟨r,hr,_⟩ := ramified_multiplier V hv hx' hp ho hd'
  have hmain : u^10*r=v^10 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x*p^(2*j)*p^2 from
      Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp.pos _)) (pow_pos hp.pos _))
    rw [pow_succ,compose_value V hv hx hpos,hr,hu,show 2*(j+1)=2*j+2 by omega,pow_add] at he
    nlinarith only [he]
  obtain ⟨t,ht⟩ := (Nat.pow_dvd_pow_iff (by decide : (10:ℕ)≠0)).mp
    (show u^10 ∣ v^10 from ⟨r,hmain.symm⟩)
  refine ⟨t,?_⟩
  rw [ht,mul_pow] at hmain
  rw [hr,hu]
  rw [show x*(p^(2*j)*u^10)*(p^2*r)=x*(p^(2*j)*p^2)*(u^10*r) by ring,hmain]
  ring

lemma half_is_fifth {x p i t : ℕ} (hx : 3≤x) (hi : p=2*i+1)
    (h : V x p=x*(p^2*t^10)) (F : ℕ → ℕ)
    (hf : ∀ i : ℕ, (x:ℤ)*(F i:ℤ) =
      (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1)) :
    F i=p*t^5 := by
  have h₁ : (p:ℤ)=2*(i:ℤ)+1 := by exact_mod_cast hi
  have h₂ := hv x p hx
  rw [h,h₁,half_product hx F hf] at h₂
  have h₃ : x*(p^2*t^10)=x*(F i)^2 := by exact_mod_cast h₂
  apply Nat.pow_left_injective (by decide : (2:ℕ)≠0)
  change (F i)^2=(p*t^5)^2
  rw [← Nat.eq_of_mul_eq_mul_left (by omega : 0<x) h₃]
  ring

end Layers

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

lemma half_polys {x : ℕ} (hx : 3≤x) (F : ℕ → ℕ)
    (hf : ∀ i : ℕ, (x:ℤ)*(F i:ℤ) =
      (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1)) :
    (F 1:ℤ)=2*x-3 ∧ (F 2:ℤ)=4*(x:ℤ)^2-10*x+5 ∧
    (F 3:ℤ)=8*(x:ℤ)^3-28*(x:ℤ)^2+28*x-7 := by
  have h₁ := half_step hx F hf 0
  have h₂ := half_step hx F hf 1
  have h₃ := half_step hx F hf 2
  have hT₂ : T ℤ 2=2*X^2-1 := by
    have hh := T_add_two ℤ 0
    rw [zero_add,zero_add,T_one,T_zero] at hh
    rw [hh];ring
  have hT₃ : T ℤ 3=2*X*(2*X^2-1)-X := by
    have hh := T_add_two ℤ 1
    rw [show (1:ℤ)+2=3 by decide,one_add_one_eq_two,hT₂,T_one] at hh
    exact hh
  rw [half_zero hx F hf] at h₁
  norm_num only [Nat.cast_zero,zero_add,Nat.cast_one,Nat.cast_ofNat,one_add_one_eq_two,
    show (2:ℤ)+1=3 by decide,show (2:ℕ)+1=3 by decide,T_one,hT₂,hT₃,eval_X,eval_ofNat,
    eval_mul,eval_pow,eval_sub,eval_one] at h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁
  · linear_combination h₂-h₁
  · linear_combination h₃-h₂+h₁

section Small
variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma rule_three {g t : ℕ} (hg : 3≤g)
    (h : V (g^10) 3=g^10*(3^2*t^10)) : 2*(g^5)^2=3*(t^5+1) := by
  have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
  obtain ⟨F,hf⟩ := half_values _ hx
  have hh := (half_polys hx F hf).1
  rw [half_is_fifth V hv hx (by decide : 3=2*1+1) h F hf] at hh
  push_cast at hh
  have he : 2*((g:ℤ)^5)^2=3*((t:ℤ)^5+1) := by linear_combination -hh
  exact_mod_cast he

lemma rule_seven {g t : ℕ} (hg : 3≤g) (hd : 7 ∣ g)
    (h : V (g^10) 7=g^10*(7^2*t^10)) :
    5 ∣ g ∧ 8*(g:ℤ)^30+28*(g:ℤ)^10=7*((t:ℤ)^5+1)+28*(g:ℤ)^20 := by
  have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
  obtain ⟨F,hf⟩ := half_values _ hx
  have hh := (half_polys hx F hf).2.2
  rw [half_is_fifth V hv hx (by decide : 7=2*3+1) h F hf] at hh
  push_cast at hh
  refine ⟨?_,by linear_combination -hh⟩
  apply (show Nat.Prime 5 by decide).dvd_of_dvd_pow (n:=5)
  apply reduce_seven (t:=t) (dvd_pow hd (by decide : (5:ℕ)≠0))
  have he : 8*((g:ℤ)^5)^6+28*((g:ℤ)^5)^2=7*((t:ℤ)^5+1)+28*((g:ℤ)^5)^4 := by
    linear_combination -hh
  exact_mod_cast he

lemma fifth_trace {x : ℕ} (hx : 3≤x) :
    let y : ℤ := 2*((x:ℤ)-1)
    2*((V x 5:ℤ)-1)=y^5-5*y^3+5*y ∧
    ∀ t : ℕ, V x 5=x*(5^2*t^10) → y^2-y-1=5*(t:ℤ)^5 := by
  obtain ⟨F,hf⟩ := half_values _ hx
  have hh := (half_polys hx F hf).2.1
  dsimp only
  constructor
  · have he := hv x 5 hx
    rw [show ((5:ℕ):ℤ)=2*((2:ℕ):ℤ)+1 by decide,half_product hx F hf,hh] at he
    linear_combination 2*he
  intro t h
  rw [half_is_fifth V hv hx (by decide : 5=2*2+1) h F hf] at hh
  push_cast at hh
  linear_combination -hh

end Small

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev

lemma at_zero_mod {x p t : ℕ} (ho : Odd p)
    (he : (T ℤ (p:ℤ)).eval ((x:ℤ)-1)+1=x*((p:ℤ)^2*t^10)) :
    (x:ℤ)-1 ∣ (p:ℤ)^2*t^10-1 := by
  obtain ⟨r,hr⟩ := Polynomial.sub_dvd_eval_sub ((x:ℤ)-1) 0 (T ℤ (p:ℤ))
  rw [T_eval_zero_of_odd ℤ (by exact_mod_cast ho : Odd (p:ℤ)),sub_zero,sub_zero] at hr
  exact ⟨r-(p:ℤ)^2*t^10,by linear_combination hr-he⟩

lemma force_eleven {g p t : ℕ} (ho : Odd p)
    (he : (T ℤ (p:ℤ)).eval ((g:ℤ)^10-1)+1=(g:ℤ)^10*((p:ℤ)^2*t^10)) :
    11 ∣ g ∨ p%11=1 ∨ p%11=10 := by
  by_cases hg : 11 ∣ g
  · exact Or.inl hg
  right
  have h := at_zero_mod (x:=g^10) (t:=t) ho (by push_cast;exact he)
  obtain ⟨r,hr⟩ := h
  have hz := congrArg (fun j : ℤ => (j:ZMod 11)) hr
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one,
    Int.cast_natCast,Nat.cast_pow] at hz
  have tab : ∀ a b c r : ZMod 11, a≠0 →
      b^2*c^10-1=(a^10-1)*r → b.val=1 ∨ b.val=10 := by
    intro a b c r ha
    have hh : ∀ x : ZMod 11, x≠0 → x^10=1 := by decide +kernel
    rw [hh a ha,sub_self,zero_mul]
    have tab' : ∀ x y : ZMod 11, x^2*y^10-1=0 → x.val=1 ∨ x.val=10 := by decide +kernel
    exact tab' b c
  have hh := tab g p t r (fun h' => hg ((ZMod.natCast_eq_zero_iff _ _).mp h')) hz
  rwa [ZMod.val_natCast] at hh

end Ramified


namespace Ramified

/-! With y=2(x-1), write C(y)=y^5-5y^3+5y and L(y)=y²-y-1.
    The consecutive quotients give 5u^5=L(C(y)), 5v^5=L(C(C(y))).
    Write C_k(z+1/z)=z^k+z^(-k). The first four terms of the expansion
    at infinity suggest P=125 C_18 - 100 C_13 + 90 C_8 - 84 C_3.
    Both comparisons below are exact polynomial identities in y. -/

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 15000 in
lemma lower_fifth (y : ℤ) (hy : 16≤y) :
  let a := y^5-5*y^3+5*y
  let b := a^5-5*a^3+5*a
  let P := -70 - 1048*y + 8685*y^2 + 9016*y^3 - 65700*y^4 - 18200*y^5 + 172530*y^6 + 15600*y^7 - 222660*y^8 -
    6500*y^9 + 160875*y^10 + 1300*y^11 - 68250*y^12 - 100*y^13 + 16875*y^14 - 2250*y^16 + 125*y^18
  let W := 125^5*(a^2-a-1)^4*(b^2-b-1)
  P^5<W := by
  intro a b P W
  apply sub_pos.mp
  have h₀ : 0<y := by omega
  have h₁ : 0≤y-16 := by omega
  have h : W-P^5=
      153226185779527555908350978418851365389072674911609131046900713672915864324109599825833097757507+(y-16)*(
      9576636611220472244271936151178210336817042181975570690431294604557241520256849989116370914727 +
      598539788201279515266996009448638146051065136373473168151955912784827595016053124397740595647*y
      +
      37408736762579969704187250590539884128191571023342073009497244549051724688503319961523360392*y^2
      +
      2338046047661248106511703161908742758011973188958879563093577784315732793031433299723411087*y^3
      +
      146127877978828006656981447619296422375748324309929972693348611519733299564436019619316632*y^4
      + 9132992373676750416061340476206026398484270269370623293334288219983331225177324693140229*y^5
      + 570812023354796901003833779762876649905266891835663955833393013748958203473135640163919*y^6
      + 35675751459674806312739611235179790619079180739728997239587063359309767816994290309489*y^7 +
      2229734466229675394546225702198736913692448796233062327474191459956993970218044562254*y^8 +
      139358404139354712159139106387421057105778049764566395467136966249758907463345149249*y^9 +
      8709900258709669509946194149213816069111128110285399716696060385716402333965468339*y^10 +
      544368766169354344371637134325863504319445506892837482293503747632061606312188269*y^11 +
      34023047885584646523227320895366469019965344180802342643344053940639207222141434*y^12 +
      2126440492849040407701707555960404313747834011300146415209178331186522514787909*y^13 +
      132902530803065025481356722247525269609239625706259150949996605986772947860599*y^14 +
      8306408175191564092584795140470329350577476606641196933613372469069798308050*y^15 +
      519150510949472755786549696279395584411092287915074811556249567423842038800*y^16 +
      32446906934342047236659356017462224025693267994692177970810292665216310925*y^17 +
      2027931683396377952291209751091389001605829249668248199095148830357544925*y^18 +
      126745730212273622018200609443211812600364328104261152723375655016976425*y^19 +
      7921608138267101376137538090200738287522770506556083971679688476460125*y^20 +
      495100508641693836008596130637546142970173156663975964051714740445750*y^21 +
      30943781790105864750537258164846633935635822194873729794439858442625*y^22 +
      1933986361881616546908578635302914620977238891727117028365121837625*y^23 +
      120874147617601034181786164706432163811077620893583811969048112625*y^24 +
      7554634226100064636361635294152010238192322670364227692419989375*y^25 +
      472164639131254039772602205884500639886711382300697352434717500*y^26 +
      29510289945703377485787637867781289992987509416602241981911250*y^27 +
      1844393121606461092861727366736330624981315852881064789486250*y^28 +
      115274570100403818303857960421020663949658394285822252508125*y^29 +
      7204660631275238643991122526313791014521626424892827056250*y^30 +
      450291289454702415249445157894612080322009871542592900000*y^31 +
      28143205590918900953090322368413727942821141861798525000*y^32 +
      1758950349432431309568145148025711874963214385650603125*y^33 +
      109934396839526956848009071751208995525848182108728125*y^34 +
      6870899802470434803000566984575357992309551224787500*y^35 +
      429431237654402175187535436824768463120931796787500*y^36 +
      26839452353400135949220964711910266353139664662500*y^37 +
      1677465772087508496826310113207208000789231381250*y^38 +
      104841610755469281051644436692278757665936990625*y^39 +
      6552600672216830065727875920173641471788828125*y^40 +
      409537542013551879107963865370550721109531250*y^41 +
      25596096375846992444201199874991764905234375*y^42 +
      1599756023490437027775187279574779282968750*y^43 +
      99984751468152314254993918501989055234375*y^44 + 6249046966759519636138610321059473046875*y^45
      + 390565435422469970510742396984096093750*y^46 + 24410339713904374718642991755580468750*y^47 +
      1525646232119025484748951336551171875*y^48 + 95352889507438659095680652703515625*y^49 +
      5959555594214372707111811390625000*y^50 + 372472224638500613225525179687500*y^51 +
      23279514040028652894761390625000*y^52 + 1454969627481418539887425781250*y^53 +
      90935601694200179019242187500*y^54 + 5683475109279009669589843750*y^55 +
      355217198086830804501953125*y^56 + 22201074414420588681640625*y^57 +
      1387566650613542832031250*y^58 + 86722967566509140625000*y^59 + 5420239682950869140625*y^60 +
      338760413736562500000*y^61 + 21167870243056640625*y^62 + 1323297207656250000*y^63 +
      83010820107421875*y^64 + 5173603271484375*y^65 + 309073242187500*y^66 + 19759277343750*y^67 +
      1661132812500*y^68 + 97412109375*y^69) := by
    unfold W b a P
    ring
  rw [h]
  positivity

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 15000 in
lemma upper_fifth (y : ℤ) (hy : 16≤y) :
  let a := y^5-5*y^3+5*y
  let b := a^5-5*a^3+5*a
  let P := -70 - 1048*y + 8685*y^2 + 9016*y^3 - 65700*y^4 - 18200*y^5 + 172530*y^6 + 15600*y^7 - 222660*y^8 -
    6500*y^9 + 160875*y^10 + 1300*y^11 - 68250*y^12 - 100*y^13 + 16875*y^14 - 2250*y^16 + 125*y^18
  let W := 125^5*(a^2-a-1)^4*(b^2-b-1)
  W<(P+1)^5 := by
  intro a b P W
  apply sub_pos.mp
  have h₀ : 0<y := by omega
  have h₁ : 0≤y-16 := by omega
  have h : (P+1)^5-W=
      304262292114921913648329213606009724400013746991851049160604029781646574014473413922679671562024+(y-16)*(
      19016393257182619603020575850375607775000859186990690572537751861352910875904588370165669875953 +
      1188524578573913725188785990648475485937553699186918160783609491334556929744036773056947160898*y
      +
      74282786160869607824299124415529717871097106199182385048975593208409808109002298623092079888*y^2
      +
      4642674135054350489018695275970607366943569137448899065560974575525613006812667930472706683*y^3
      +
      290167133440896905563668454748162960433973071090556191597560910970350812925821876778610368*y^4
      +
      18135445840056056597729278421760185027123316943159761974847556935646925805455594835745151*y^5
      + 1133465365003503537358079901360011564195207308947485123427972308477932860803718045949441*y^6
      + 70841585312718971084879993835000722762200456809217820214248269279870924619869813805936*y^7 +
      4427599082044935692804999614687545172637528550576113763390516829991801646975704822526*y^8 +
      276724942627808480800312475917971573289845534411007110211907301872015137500714357346*y^9 +
      17295308914238030050019529744873223330615345900687944388244206371887167141606517441*y^10 +
      1080956807139876878126220609054576458163459118792996524265262925076449896104626461*y^11 +
      67559800446242304882888788065911028635216194924562282766578862896344162709828666*y^12 +
      4222487527890144055180549254119439289701012182785142672911000878790438794312116*y^13 +
      263905470493134003448784328382464955606313261424071417057517826175311372273601*y^14 +
      16494091905820875215549020523904059725394578839004463566874587486178306228000*y^15 +
      1030880744113804700971813782744003732837161177437778969699401557061147047000*y^16 +
      64430046507112793810738361421500233302322573589861183278572370804946773950*y^17 +
      4026877906694549613171147588843764581395160849366337005687514220372599075*y^18 +
      251679869168409350823196724302735286337197553085400682590733782764573825*y^19 +
      15729991823025584426449795268920955396074847067797307921123343000025875*y^20 +
      983124488939099026653112204307559712254677941732440600251863659367750*y^21 +
      61445280558693689165819512769222482015917371456262069007133184107375*y^22 +
      3840330034918355572863719548076405125994835712856068383385016786125*y^23 +
      240020627182397223303982471754775320374677038779001814399906557375*y^24 +
      15001289198899826456498904484673457523417341214933388156992065625*y^25 +
      937580574931239153531181530292091095213898419877172754510312500*y^26 +
      58598785933202447095698845643255693450803883475034213434007500*y^27 +
      3662424120825152943481177852703480840246666602028567707888750*y^28 +
      228901507551572058967573615793967552623248746566053629816875*y^29 +
      14306344221973253685473350987122972532932623836314254118750*y^30 +
      894146513873328355342084436695185645191596293342747618750*y^31 +
      55884157117083022208880277293448617098189790349904850000*y^32 +
      3492759819817688888055017330840681500779240084433303125*y^33 +
      218297488738605555503438583177952608911410336019021875*y^34 +
      13643593046162847218964911448499528746982198870118750*y^35 +
      852724565385177951185306965232722205107244211087500*y^36 +
      53295285336573621949081685415278781374453210806250*y^37 +
      3330955333535851371817605526481335834342096743750*y^38 +
      208184708345990710738600291528429217355920118750*y^39 +
      13011544271624419421162415537854411733063046875*y^40 +
      813221516976526213822679015538668534775937500*y^41 +
      50826344811032888363966096269526786269765625*y^42 +
      3176646550689555522735399109897531481093750*y^43 +
      198540409418097220150959753353640097890625*y^44 +
      12408775588631076264190018190017889453125*y^45 + 775548474289442273636013290326000781250*y^46
      + 48471779643090140552919038374790625000*y^47 + 3029486227693131591725826997370703125*y^48 +
      189342889230821155181029335737890625*y^49 + 11833930576926903316912913546875000*y^50 +
      739620661057829753034366164062500*y^51 + 46226291315982471216291578125000*y^52 +
      2889143207269171429262359375000*y^53 + 180571450479775120309820312500*y^54 +
      11285715651609335863798828125*y^55 + 705357224088807485185546875*y^56 +
      44084826969849564833984375*y^57 + 2755302244737618886718750*y^58 +
      172206338547597890625000*y^59 + 10762834387059287109375*y^60 + 672681704990390625000*y^61 +
      42048053983505859375*y^62 + 2627698579941406250*y^63 + 163860629111328125*y^64 +
      10255845947265625*y^65 + 659438476562500*y^66 + 40772949218750*y^67 + 1932617187500*y^68 +
      127197265625*y^69 + 19531250000*y^70 + 1220703125*y^71) := by
    unfold W b a P
    ring
  rw [h]
  positivity

lemma no_fifth_pair {y a b u v : ℤ} (hy : 16≤y) (ha : a=y^5-5*y^3+5*y)
    (hb : b=a^5-5*a^3+5*a) (hu : a^2-a-1=5*u^5) (hv : b^2-b-1=5*v^5) :
    False := by
  let P := -70 - 1048*y + 8685*y^2 + 9016*y^3 - 65700*y^4 - 18200*y^5 + 172530*y^6 + 15600*y^7 - 222660*y^8 -
    6500*y^9 + 160875*y^10 + 1300*y^11 - 68250*y^12 - 100*y^13 + 16875*y^14 - 2250*y^16 + 125*y^18
  have hw : 125^5*(a^2-a-1)^4*(b^2-b-1)=(625*u^4*v)^5 := by rw [hu,hv];ring
  have hl : P^5<125^5*(a^2-a-1)^4*(b^2-b-1) := by rw [hb,ha];exact lower_fifth y hy
  have hr : 125^5*(a^2-a-1)^4*(b^2-b-1)<(P+1)^5 := by rw [hb,ha];exact upper_fifth y hy
  rw [hw] at hl hr
  have odd : Odd (5:ℕ) := by decide
  have hl' := odd.pow_lt_pow.mp hl
  have hr' := odd.pow_lt_pow.mp hr
  omega

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2_H1_R2

theorem exclude_five (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {x : ℕ} (hx : 9≤x) (hd : 5^3 ∣ x)
    (hs : ∀ j : ℕ, j≤5 → ∃ t : ℕ, V x (5^j)=x*(5^(2*j)*t^10)) : False := by
  have hp : Nat.Prime 5 := by decide
  have ho : Odd (5:ℕ) := by decide
  have hx' : 3≤x := by omega
  have h₁ := hx'.trans (le_value V hv hx' (by decide : 0<5))
  have h₂ := h₁.trans (le_value V hv h₁ (by decide : 0<5))
  obtain ⟨u,hu⟩ := one_layer V hv hx' hp ho hd hs 1 (by decide)
  obtain ⟨v,hw⟩ := one_layer V hv hx' hp ho hd hs 2 (by decide)
  rw [pow_one] at hu
  rw [show (5:ℕ)^2=5*5 by rfl,compose_value V hv hx' (by decide : 0<5)] at hw
  exact no_fifth_pair (y:=2*((x:ℤ)-1)) (u:=u) (v:=v) (by omega)
    (fifth_trace V hv hx').1 (fifth_trace V hv h₁).1
    ((fifth_trace V hv h₁).2 u hu) ((fifth_trace V hv h₂).2 v hw)

end Ramified

namespace Ramified

open Finset

/- Denominator-cleared coefficients of (1+z)^(-2/5), up to degree 40.
The two opposite signs will give both inequalities needed for the gap. -/
set_option maxHeartbeats 1300000 in
lemma coefficients :
    ∃ d : ℕ → ℤ, d 0=5^49 ∧
      (∀ i : ℕ, i<40 → 5*((i:ℤ)+1)*d (i+1)= -(5*(i:ℤ)+2)*d i) ∧
      (∀ i≤40, |d i|≤5^49) ∧ d 39≤0 ∧ 0≤d 40 ∧ d 40+1≤d 38 := by
  let seq : ℕ → ℕ := Nat.rec (5^49) (fun i a => (5*i+2)*a/(5*(i+1)))
  let d : ℕ → ℤ := fun i => (-1:ℤ)^i*Int.ofNat (seq i)
  have hc : ∀ i : Fin 40, 5*((i.val:ℤ)+1)*d (i.val+1)= -(5*(i.val:ℤ)+2)*d i.val := by
    unfold d seq
    decide +kernel
  have hb : ∀ i : Fin 41, |d i.val|≤5^49 := by
    unfold d seq
    decide +kernel
  refine ⟨d,?_,fun i hi => hc ⟨i,hi⟩,fun i hi => hb ⟨i,by omega⟩,?_,?_,?_⟩ <;>
    unfold d seq <;> decide +kernel

lemma binomial_jet (d : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i<n, 5*((i:ℝ)+1)*d (i+1)= -(5*(i:ℝ)+2)*d i) (x : ℝ) (hx : 0≤x) :
    HasDerivAt (fun t => ∑ i ∈ range (n+1), d i*t^i)
      (((5*(n:ℝ)+2)*d n*x^n-2*(∑ i ∈ range (n+1), d i*x^i))/(5*(1+x))) x := by
  induction n with
  | zero =>
    simp only [range_one,sum_singleton,pow_zero,mul_one,Nat.cast_zero,
      mul_zero,zero_add,sub_self,zero_div]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have h := (ih (fun i hi => hc i (by omega))).add
      ((hasDerivAt_pow (n+1) x).const_mul (d (n+1)))
    simp only [sum_range_succ _ (n+1)]
    convert! h using 1
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    linear_combination -x^n*(hc n (by omega))

/-- The sign of the last coefficient controls the truncation error
without an appeal to convergence of the Taylor series. -/
lemma binomial_bounds (d : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i<n, 5*((i:ℝ)+1)*d (i+1)= -(5*(i:ℝ)+2)*d i) (z : ℝ) (hz : 0≤z) :
    let P := ∑ i ∈ range (n+1), d i*z^i
    (d n≤0 → P^5*(1+z)^2≤(d 0)^5) ∧
    (0≤d n → (d 0)^5≤P^5*(1+z)^2) := by
  let p := fun x : ℝ => ∑ i ∈ range (n+1), d i*x^i
  let f := fun x : ℝ => (p x)^5*(1+x)^2
  have hder (x : ℝ) (hx : 0≤x) :
      HasDerivAt f ((p x)^4*(1+x)*(5*(n:ℝ)+2)*x^n*d n) x := by
    have h : HasDerivAt p (((5*(n:ℝ)+2)*d n*x^n-2*p x)/(5*(1+x))) x :=
      binomial_jet d n hc x hx
    have hh := (h.pow 5).mul (((hasDerivAt_id' x).const_add (1:ℝ)).pow 2)
    unfold f
    convert! hh using 1
    norm_num
    field_simp
    ring
  have hd : DifferentiableOn ℝ f (Set.Ici 0) := fun x hx =>
    (hder x hx).differentiableAt.differentiableWithinAt
  have he : f 0=(d 0)^5 := by
    have hp : p 0=d 0 := by
      unfold p
      rw [sum_eq_single 0]
      · simp
      · intro i _ hi
        rw [zero_pow hi,mul_zero]
      · simp
    simp [f,hp]
  have hx : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have hy : z ∈ Set.Ici (0:ℝ) := hz
  change (d n≤0 → f z≤(d 0)^5) ∧ (0≤d n → (d 0)^5≤f z)
  rw [← he]
  constructor
  · intro hn
    have hm := antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) hd.continuousOn
      (hd.mono interior_subset) (by
        intro x hx'
        have hx₀ : 0≤x := interior_subset hx'
        rw [(hder x hx₀).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
    exact hm hx hy hz
  intro hn
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hd.continuousOn
    (hd.mono interior_subset) (by
      intro x hx'
      have hx₀ : 0≤x := interior_subset hx'
      rw [(hder x hx₀).deriv]
      positivity)
  exact hm hx hy hz

end Ramified


namespace Ramified

open Finset

lemma reverse_error (d : ℕ → ℝ) (D z : ℝ) (hd : 0<D) (hz : 0<z) (hz' : z≤1/2)
    (hb : ∀ i≤38, |d i|≤D) :
    let E := ∑ i ∈ range 39, d i*z^(39-i)
    |E-d 38*z|≤2*D*z^2 := by
  have hall (n : ℕ) (hn : n≤38) :
      |∑ i ∈ range n, d i*z^(n-i)|≤2*D*z := by
    induction n with
    | zero => simp;positivity
    | succ n ih =>
      have he : (∑ i ∈ range (n+1), d i*z^(n+1-i))=
          ((∑ i ∈ range n, d i*z^(n-i))+d n)*z := by
        rw [sum_range_succ,add_mul,Finset.sum_mul,Nat.add_sub_cancel_left,pow_one]
        congr 1
        refine sum_congr rfl ?_
        intro i hi
        rw [show n+1-i=n-i+1 by have := mem_range.mp hi;omega,pow_succ,mul_assoc]
      rw [he,abs_mul,abs_of_pos hz]
      apply mul_le_mul_of_nonneg_right _ hz.le
      apply (abs_add_le _ _).trans
      have ha := ih (by omega)
      nlinarith only [ha,hb n (by omega),mul_le_mul_of_nonneg_left hz' hd.le]
  have he : (∑ i ∈ range 39, d i*z^(39-i))-d 38*z=
      (∑ i ∈ range 38, d i*z^(38-i))*z := by
    rw [show 39=38+1 by rfl,sum_range_succ,Nat.add_sub_cancel_left,pow_one,
      add_sub_cancel_right,Finset.sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    rw [show 38+1-i=38-i+1 by have := mem_range.mp hi;omega,pow_succ,mul_assoc]
  dsimp only
  rw [he,abs_mul,abs_of_pos hz,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hall 38 le_rfl) hz.le

lemma root_squeeze {u D z L U : ℝ} (hd : 0<D) (hz : 0<z) (hz' : z≤1/2)
    (he : u^5*(1+z)^2=(1+z^49)*(1+z^343))
    (hl : L^5*(1+z)^2≤D^5) (hu : D^5≤U^5*(1+z)^2) :
    L<D*u ∧ D*u≤U+2*D*z^49 := by
  have ho : Odd (5:ℕ) := by decide
  have hpos : 0<(1+z)^2 := by positivity
  have hlow : 1<(1+z^49)*(1+z^343) := by
    nlinarith only [pow_pos hz 49,pow_pos hz 343,mul_pos (pow_pos hz 49) (pow_pos hz 343)]
  have hup : (1+z^49)*(1+z^343)≤(1+z^49)^5 := by
    calc
      _ ≤ (1+z^49)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_of_le_one hz.le (by linarith) (by decide : (49:ℕ)≤343)))
          (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [pow_pos hz 49] : 1≤1+z^49) (by decide)
  have hd' : 0<D^5 := by positivity
  have hfull : (D*u)^5*(1+z)^2=D^5*((1+z^49)*(1+z^343)) := by
    rw [mul_pow,mul_assoc,he]
  constructor
  · apply ho.pow_lt_pow.mp
    apply lt_of_mul_lt_mul_right _ hpos.le
    rw [hfull]
    exact hl.trans_lt (lt_mul_of_one_lt_right hd' hlow)
  have hbound : D*u≤U*(1+z^49) := by
    apply ho.pow_le_pow.mp
    apply le_of_mul_le_mul_right _ hpos
    rw [hfull,mul_pow U,mul_right_comm (U^5)]
    exact (mul_le_mul_of_nonneg_left hup hd'.le).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
  rcases le_total U (2*D) with ht|ht
  · nlinarith only [hbound,mul_le_mul_of_nonneg_right ht (pow_pos hz 49).le]
  have h : D*u≤2*D := by
    have hsm := pow_le_pow_of_le_one hz.le (by linarith : z≤1) (by decide : (0:ℕ)≤49)
    rw [pow_zero] at hsm
    apply ho.pow_le_pow.mp
    apply le_of_mul_le_mul_right _ hpos
    rw [hfull,mul_comm 2 D,mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd'.le
    apply hup.trans
    calc
      _ ≤ (2:ℝ)^5 := by gcongr;linarith
      _ ≤ _ := by nlinarith only [hz,sq_nonneg z]
  linarith only [h,ht,show 0<2*D*z^49 by positivity]

end Ramified


namespace Ramified

open Finset

lemma last_gap {D z a b P E u : ℝ}
    (hd : 0<D) (hz : 0<z) (hsm : z≤1/2) (hdz : 10*D*z<1)
    (h₀ : b+1≤a) (ha : a≤D)
    (he : |E-a*z|≤2*D*z^2)
    (hl : P<D*u) (hu : D*u≤P+b*z^40+2*D*z^49) :
    D*u < P+z^39*E ∧ P+z^39*E < D*u+z^39 := by
  obtain ⟨hm,hM⟩ := abs_le.mp he
  have ht : 0<z^39 := pow_pos hz _
  have h₁ : b*z+2*D*z^2<E := by
    nlinarith only [mul_lt_mul_of_pos_right hdz hz,
      mul_le_mul_of_nonneg_right h₀ hz.le,hm,show 0<D*z^2 by positivity]
  have h₂ : E<1 := by
    nlinarith only [hM,hdz,mul_le_mul_of_nonneg_right ha hz.le,
      mul_le_mul_of_nonneg_left hsm (show 0≤D*z by positivity)]
  have hzz : z^49≤z^41 := pow_le_pow_of_le_one hz.le (by linarith) (by decide)
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left h₁ ht,hu,
      mul_le_mul_of_nonneg_left hzz (by positivity : 0≤2*D)]
  nlinarith only [mul_lt_mul_of_pos_left h₂ ht,hl]

lemma sandwich_seven (d : ℕ → ℝ) (z u : ℝ) (hz : 0<z) (hz' : z≤1/2)
    (hd : 0<d 0) (hsmall : 10*d 0*z<1)
    (hc : ∀ i : ℕ, i<40 → 5*((i:ℝ)+1)*d (i+1)= -(5*(i:ℝ)+2)*d i)
    (hb : ∀ i≤40, |d i|≤d 0) (h₁ : d 39≤0) (h₂ : 0≤d 40)
    (h₃ : d 40+1≤d 38) (he : u^5*(1+z)^2=(1+z^49)*(1+z^343)) :
    let P := ∑ i ∈ range 40, d i*z^i
    let E := ∑ i ∈ range 39, d i*z^(39-i)
    d 0*u < P+z^39*E ∧ P+z^39*E < d 0*u+z^39 := by
  have h₄ := (binomial_bounds d 39 (fun i h => hc i (by omega)) z hz.le).1 h₁
  have h₅ := (binomial_bounds d 40 hc z hz.le).2 h₂
  obtain ⟨hl,hu⟩ := root_squeeze hd hz hz' he h₄ h₅
  rw [sum_range_succ _ 40] at hu
  exact last_gap hd hz hz' hsmall h₃ ((le_abs_self _).trans (hb 38 (by omega)))
    (reverse_error d _ z hd hz hz' (fun i h => hb i (by omega))) hl hu

/- A trace partner for z supplies an integer strictly between D R and D R + 1. -/
set_option maxHeartbeats 1000000 in
lemma seven_normalized (z : ℝ) (hz : 0<z) (hsmall : 10*(5:ℝ)^49*z<1)
    (R : ℤ) (he : ((R:ℝ)*z^39)^5*(1+z)^2=(1+z^49)*(1+z^343))
    (htr : ∀ n : ℕ, ∃ k : ℤ, (k:ℝ)*z^n=1+z^(2*n)) :
    False := by
  obtain ⟨d,hd,hc,hb,h₁,h₂,h₃⟩ := coefficients
  let D := fun i => (d i:ℝ)
  have hd' : D 0=5^49 := by unfold D;rw [hd];norm_num
  have hz' : z≤1/2 := by linarith only [hsmall,hz]
  have hs := sandwich_seven D z (R*z^39) hz hz' (by rw [hd'];positivity) (by rw [hd'];exact hsmall)
    (fun i h => by unfold D;exact_mod_cast hc i h)
    (fun i h => by rw [hd'];unfold D;exact_mod_cast hb i h)
    (by unfold D;exact_mod_cast h₁) (by unfold D;exact_mod_cast h₂)
    (by unfold D;exact_mod_cast h₃) he
  choose k hk using htr
  let K := (∑ i ∈ range 39, d i*k (39-i))+d 39
  have hK : (K:ℝ)*z^39=(∑ i ∈ range 40, D i*z^i)+z^39*(∑ i ∈ range 39, D i*z^(39-i)) := by
    unfold K D
    push_cast
    rw [add_mul,sum_mul,show 40=39+1 by rfl,sum_range_succ _ 39,add_right_comm
      (∑ i ∈ range 39, (d i:ℝ)*z^i),Finset.mul_sum,← sum_add_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    have hle : i≤39 := (mem_range.mp hi).le
    calc
      _ = (d i:ℝ)*z^i*((k (39-i):ℝ)*z^(39-i)) := by
        rw [show z^39=z^i*z^(39-i) by rw [← pow_add];congr 1;omega]
        ring
      _ = _ := by
        rw [hk,show 2*(39-i)=(39-i)+(39-i) by omega,pow_add]
        rw [show z^39=z^i*z^(39-i) by rw [← pow_add];congr 1;omega]
        ring
  obtain ⟨hl,hu⟩ := hs
  rw [← hK] at hl hu
  have hpos := pow_pos hz 39
  have hl' : d 0*R<K := by
    have h : D 0*R<(K:ℝ) := lt_of_mul_lt_mul_right (by rw [mul_assoc];exact hl) hpos.le
    unfold D at h
    exact_mod_cast h
  have hu' : K<d 0*R+1 := by
    have h : (K:ℝ)<D 0*R+1 := lt_of_mul_lt_mul_right
      (by rw [add_mul,one_mul,mul_assoc];exact hu) hpos.le
    unfold D at h
    exact_mod_cast h
  omega

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev

lemma choose_inverse {Y B : ℝ} (hY : 2≤Y) (hB : B<Y) :
    ∃ z : ℝ, 0<z ∧ B*z<1 ∧ 2*Y*z=1+z^2 := by
  let c := Real.sqrt (Y^2-1)
  have hc : 0≤c := Real.sqrt_nonneg _
  have hs : c^2=Y^2-1 := Real.sq_sqrt (by nlinarith)
  have hh : (Y+c)*(Y-c)=1 := by nlinarith only [hs]
  have hz : 0<Y-c := pos_of_mul_pos_right (by rw [hh];norm_num : 0<(Y+c)*(Y-c)) (by linarith)
  exact ⟨Y-c,hz,(mul_lt_mul_of_pos_right (show B<Y+c by linarith) hz).trans_eq hh,
    by nlinarith only [hs]⟩

/-- No field extension is needed. All normalized trace identities use
z² - 2Yz + 1 = 0 and the integer Chebyshev recurrence. -/
lemma normalized_trace (Y : ℤ) (z : ℝ) (h : 2*(Y:ℝ)*z=1+z^2) (n : ℕ) :
    2*(((T ℤ (n:ℤ)).eval Y:ℤ):ℝ)*z^n=1+z^(2*n) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num;exact h
  | more n h₀ h₁ =>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by norm_num,T_add_two,eval_sub,eval_mul,
      eval_mul,eval_ofNat,eval_X,← show ((n+1:ℕ):ℤ)=(n:ℤ)+1 by norm_num]
    rw [show 2*(n+1)=2*n+2 by omega,pow_add z (2*n) 2] at h₁
    rw [show 2*(n+2)=2*n+4 by omega,pow_add z (2*n)]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    rw [pow_add z n 2]
    rw [pow_succ z n] at h₁
    linear_combination 2*(Y:ℝ)*z*h₁-z^2*h₀+(1+z^(2*n)*z^2)*h

lemma normalized_odd {x n p t j i : ℕ} {z : ℝ}
    (hn : n=2*i+1) (hz : 0<z) (he : 2*(((x:ℤ)-1:ℤ):ℝ)*z=1+z^2)
    (hv : (T ℤ (n:ℤ)).eval ((x:ℤ)-1)+1=(x:ℤ)*((p:ℤ)^(2*j)*t^10)) :
    (p:ℝ)^j*(t:ℝ)^5*z^i*(1+z)=1+z^n := by
  have ht := normalized_trace _ _ he n
  have hxx : 2*(x:ℝ)*z=(1+z)^2 := by
    push_cast at he
    linear_combination he
  have hh : 2*(((T ℤ (n:ℤ)).eval ((x:ℤ)-1)+1:ℤ):ℝ)*z^n=(1+z^n)^2 := by
    rw [show 2*n=n+n by omega,pow_add] at ht
    push_cast
    linear_combination ht
  rw [hv] at hh
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hh
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hp : z^n=(z^i)^2*z := by rw [hn,mul_comm 2 i,pow_succ,pow_mul]
  rw [hp] at hh ⊢
  rw [show 2*j=j*2 by omega,pow_mul] at hh
  linear_combination hh-((p:ℝ)^j)^2*(t:ℝ)^10*(z^i)^2*hxx

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev

set_option maxHeartbeats 1600000 in
lemma thirty_one {g t : ℕ}
    (h : 8*(g:ℤ)^30+28*(g:ℤ)^10=7*((t:ℤ)^5+1)+28*(g:ℤ)^20) : 31 ∣ g := by
  have hh := congrArg (fun k : ℤ => (k:ZMod 31)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_natCast,Int.cast_ofNat] at hh
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  by_contra hnd
  have hg : (g:ZMod 31)≠0 := fun e => hnd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hp : ((g:ZMod 31)^10)^3=1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hg
  have tab : ∀ a : ZMod 31, a^3=1 →
      (8*a^3+28*a-7-28*a^2)^6≠0 ∧ (8*a^3+28*a-7-28*a^2)^6≠7^6 := by decide +kernel
  have ht : (7*(t:ZMod 31)^5)^6=0 ∨ (7*(t:ZMod 31)^5)^6=7^6 := by
    by_cases he : (t:ZMod 31)=0
    · left;rw [he];norm_num
    right
    rw [mul_pow,← pow_mul,show (t:ZMod 31)^(5*6)=1 from ZMod.pow_card_sub_one_eq_one he,mul_one]
  have hs := tab _ hp
  have hq : 8*((g:ZMod 31)^10)^3+28*(g:ZMod 31)^10-7-28*((g:ZMod 31)^10)^2=7*(t:ZMod 31)^5 := by
    linear_combination hh
  rw [hq] at hs
  exact ht.elim hs.1 hs.2

lemma lower_seven {g : ℕ} (hg : 3≤g) (h₁ : 7 ∣ g) (h₂ : 5 ∣ g) (h₃ : 11 ∣ g)
    (h₄ : 31 ∣ g) : 11935≤g := by
  have hl := Nat.lcm_dvd (Nat.lcm_dvd h₁ h₂) (Nat.lcm_dvd h₃ h₄)
  rw [show Nat.lcm (Nat.lcm 7 5) (Nat.lcm 11 31)=11935 by decide +kernel] at hl
  exact Nat.le_of_dvd (lt_of_lt_of_le (by decide : (0:ℕ)<3) hg) hl

set_option maxHeartbeats 1600000 in
/-- At levels 2 and 3 the trace multipliers contribute 7^(2+3),
a perfect fifth power. The resulting integer is 7*t₂*t₃. -/
theorem no_seven_tower {x u v : ℕ} (hx : 11935^10 ≤ x)
    (hu : (T ℤ ((7^2:ℕ):ℤ)).eval ((x:ℤ)-1)+1=(x:ℤ)*(7^(2*2)*(u:ℤ)^10))
    (hv : (T ℤ ((7^3:ℕ):ℤ)).eval ((x:ℤ)-1)+1=(x:ℤ)*(7^(2*3)*(v:ℤ)^10)) : False := by
  have hh : (11935:ℝ)^10≤x := by exact_mod_cast hx
  have ha : (2:ℝ)≤(((x:ℤ)-1:ℤ):ℝ) := by push_cast;linarith only [hh]
  have hb : 10*(5:ℝ)^49<(((x:ℤ)-1:ℤ):ℝ) := by push_cast;linarith only [hh]
  obtain ⟨z,hz,hsmall,he⟩ := choose_inverse ha hb
  have h₂ := normalized_odd (x:=x) (j:=2) (p:=7) (t:=u) (n:=49) (i:=24) (by decide) hz he hu
  have h₃ := normalized_odd (x:=x) (j:=3) (p:=7) (t:=v) (n:=343) (i:=171) (by decide) hz he hv
  refine seven_normalized z hz hsmall (7*(u:ℤ)*v) ?_ ?_
  · rw [← h₂,← h₃]
    push_cast
    ring
  intro n
  refine ⟨2*(T ℤ (n:ℤ)).eval ((x:ℤ)-1),?_⟩
  rw [Int.cast_mul,Int.cast_ofNat]
  exact normalized_trace _ _ he n

end Ramified


namespace Ramified

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2_H1_R2

theorem exclude_seven (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {g : ℕ} (hg : 3≤g) (hd : 7 ∣ g)
    (hs : ∀ j : ℕ, j≤5 → ∃ t : ℕ, V (g^10) (7^j)=g^10*(7^(2*j)*t^10)) : False := by
  have hx := large_seed (by omega : 2≤g) (by decide : 3≤10)
  obtain ⟨t,h₁⟩ := hs 1 (by decide)
  obtain ⟨u,h₂⟩ := hs 2 (by decide)
  obtain ⟨v,h₃⟩ := hs 3 (by decide)
  rw [pow_one] at h₁
  obtain ⟨h₅,h₇⟩ := rule_seven V hv hg hd h₁
  have h₁₁ : 11 ∣ g := by
    have htr := hv (g^10) 7 hx
    rw [h₁] at htr
    have h := force_eleven (g:=g) (p:=7) (t:=t) (by decide) (by
      push_cast at htr
      simpa only [Nat.cast_ofNat,show (7:ℤ)^2=49 by decide] using htr.symm)
    exact h.resolve_right (by decide)
  have h := lower_seven hg hd h₅ h₁₁ (thirty_one (g:=g) (t:=t) h₇)
  apply no_seven_tower (u:=u) (v:=v) (Nat.pow_le_pow_left h 10)
  · rw [← hv _ _ hx,h₂]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← hv _ _ hx,h₃]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

end Ramified


namespace Ramified

lemma separated_pow {t x : ℝ} (hx : 0≤x) (h : x+1<t)
    {n : ℕ} (hn : 0<n) : x^n+1<t^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using h
    | succ n =>
      have ht : 0<t := by linarith
      have ha := ih (by omega)
      rw [pow_succ x (n+1),pow_succ t (n+1)]
      nlinarith only [hx,h,mul_lt_mul_of_pos_right ha ht,
        mul_le_mul_of_nonneg_left h.le (pow_nonneg hx (n+1))]

lemma strong_inverse {x v : ℕ} (hx : 4≤x) (hv : v≤x) :
    ∃ z t : ℝ, 0<z ∧ z<1 ∧ z*t=1 ∧ (v:ℝ)+1<t ∧
      2*(((x:ℤ)-1:ℤ):ℝ)*z=1+z^2 := by
  let y := (x:ℝ)-1
  let c := Real.sqrt (y^2-1)
  have hy : 3≤y := by unfold y;linarith [show 4≤(x:ℝ) by exact_mod_cast hx]
  have hc : 0≤c := Real.sqrt_nonneg _
  have hcc : c^2=y^2-1 := Real.sq_sqrt (by nlinarith)
  have hc₂ : 2<c := by nlinarith only [hy,hcc,hc]
  have ht : 1<y+c := by linarith
  have he : (y-c)*(y+c)=1 := by nlinarith only [hcc]
  have hz : 0<y-c := pos_of_mul_pos_left (by rw [he];norm_num : 0<(y-c)*(y+c)) (by linarith)
  have hz' : y-c<1 := by nlinarith only [hz,ht,he]
  refine ⟨y-c,y+c,hz,hz',he,?_,?_⟩
  · unfold y
    linarith only [hc₂,show (v:ℝ)≤x by exact_mod_cast hv]
  push_cast
  change 2*y*(y-c)=1+(y-c)^2
  nlinarith only [hcc]

/- Combine three consecutive quotients using nonnegative weights that sum to five. -/
set_option maxHeartbeats 600000 in
lemma three_quotients {a b i p m : ℕ} (hi : p=2*i+1)
    (ha : a+b=4) (hm : (p-1)*(a+b*p+p^2)=10*m)
    (s u v w : ℝ)
    (h₁ : (p:ℝ)*u^5*s^i*(1+s)=1+s^p)
    (h₂ : (p:ℝ)*v^5*(s^p)^i*(1+s^p)=1+s^(p^2))
    (h₃ : (p:ℝ)*w^5*(s^(p^2))^i*(1+s^(p^2))=1+s^(p^3)) :
    ((p:ℝ)*u^a*v^b*w*s^m)^5*((1+s)^a*(1+s^p)^b*(1+s^(p^2)))=
      (1+s^p)^a*(1+s^(p^2))^b*(1+s^(p^3)) := by
  have hc : i*a+p*i*b+p^2*i=5*m := by
    rw [show p-1=2*i by omega] at hm
    nlinarith only [hm]
  have H : (p:ℝ)^a*(p:ℝ)^b*(p:ℝ)=(p:ℝ)^5 := by
    rw [← pow_add,ha];ring
  have S : (s^i)^a*((s^p)^i)^b*(s^(p^2))^i=(s^m)^5 := by
    rw [← pow_mul,← pow_mul s p,← pow_mul,← pow_mul,← pow_add,← pow_add,hc,
      mul_comm 5 m,pow_mul]
  calc
    _ = ((p:ℝ)^a*(p:ℝ)^b*p)*((s^i)^a*((s^p)^i)^b*(s^(p^2))^i)*
        (u^a*v^b*w)^5*((1+s)^a*(1+s^p)^b*(1+s^(p^2))) := by rw [H,S];ring
    _ = ((p:ℝ)*u^5*s^i*(1+s))^a*((p:ℝ)*v^5*(s^p)^i*(1+s^p))^b*
        ((p:ℝ)*w^5*(s^(p^2))^i*(1+s^(p^2))) := by
      simp only [mul_pow]
      ring
    _ = _ := by rw [h₁,h₂,h₃]

end Ramified

namespace Ramified

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2_H1_R2

section Normalize
variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma trace_power {x : ℕ} (hx : 3≤x) {z : ℝ} (he : 2*(((x:ℤ)-1:ℤ):ℝ)*z=1+z^2)
    (k : ℕ) : 2*(((V x k:ℤ)-1:ℤ):ℝ)*z^k=1+(z^k)^2 := by
  rw [hv _ _ hx,add_sub_cancel_right,← pow_mul,mul_comm k]
  exact normalized_trace _ _ he k

lemma layer_real {x p i : ℕ} (hx : 3≤x) (hp : p.Prime) (ho : Odd p)
    (hi : p=2*i+1) (hd : p^3 ∣ x)
    (hs : ∀ j : ℕ, j≤5 → ∃ t : ℕ, V x (p^j)=x*(p^(2*j)*t^10))
    {z : ℝ} (hz : 0<z) (he : 2*(((x:ℤ)-1:ℤ):ℝ)*z=1+z^2)
    (j : ℕ) (hj : j<3) :
    ∃ u : ℕ, (p:ℝ)*(u:ℝ)^5*((z^(p^2))^(p^j))^i*(1+(z^(p^2))^(p^j))=
      1+(z^(p^2))^(p^(j+1)) := by
  obtain ⟨u,hu⟩ := one_layer V hv hx hp ho hd hs (2+j) (by omega)
  have hx' := hx.trans (le_value V hv hx (pow_pos hp.pos (2+j)))
  have h := hv _ p hx'
  rw [hu] at h
  have hmul := normalized_odd (x:=V x (p^(2+j))) (p:=p) (j:=1) (t:=u) hi
    (pow_pos hz (p^(2+j))) (trace_power V hv hx he _) (by
      simp only [Nat.cast_mul,Nat.cast_pow] at h
      simpa only [Nat.mul_one] using h.symm)
  rw [pow_one] at hmul
  refine ⟨u,?_⟩
  rw [pow_succ p j,pow_mul (z^(p^2)) (p^j) p,← pow_mul z,← pow_add]
  exact hmul

end Normalize
end Ramified


namespace FifthApprox

lemma power_step (n k : ℕ) : (n+1)^(k+1)≤(n+1)*n^k+k*(n+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := Nat.mul_le_mul_right (n+1) ih
    have hb := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (Nat.le_succ n) k)
    change n^k*(n+1)≤(n+1)^k*(n+1) at hb
    simp only [pow_succ] at ha ⊢
    nlinarith only [ha,hb]

lemma numerical_scale {N : ℕ} (hN : 1000≤N) : N^200≤5^N := by
  induction N, hN using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have ht := power_step n 200
    have hq : (n+1)^200≤5*n^200 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<n+1 by omega)
      rw [pow_succ' _ 200] at ht
      generalize (n+1)^200=A at ht ⊢
      generalize n^200=B at ht ⊢
      nlinarith only [ht,Nat.mul_le_mul_right A (show 1000≤4*(n+1) by omega)]
    rw [pow_succ' 5]
    exact hq.trans (Nat.mul_le_mul_left 5 ih)

lemma exponent_budget {p : ℕ} (hp : 11≤p) (hp5 : ¬5 ∣ p) :
    1000≤p^3 ∧ 7*(p/5)≥p ∧ 5*(p/5)*(p^2+p+1)≤p^3-1 ∧
    100*(79*p^3/100+p/5*(p^2+p+1))≤99*p^3 ∧ 4*(p/5)+22≤p^3 := by
  have hN := Nat.pow_le_pow_left hp 3
  have h₁ := Nat.mul_le_mul_right (p^2+p+1) (show 5*(p/5)+1≤p by omega)
  have h₂ : 5*(p/5)*(p^2+p+1)+1≤p^3 := by nlinarith only [h₁]
  have h₂' : 5*(p/5*(p^2+p+1))+1≤p^3 := by rw [← mul_assoc];exact h₂
  have h₃ : 4*(p/5)+22≤p^3 := by
    have hv := Nat.le_self_pow (by decide : 3≠(0:ℕ)) p
    omega
  omega

lemma choose_weights {p : ℕ} (hp : 11≤p) (ho : Odd p) (hp5 : ¬5 ∣ p) :
    ∃ a b m : ℕ, a+b=4 ∧ b≤2 ∧
      (p-1)*(a+b*p+p^2)=10*m ∧ 100*(2*m)≤22*p^3 := by
  have he : ∃ a b : ℕ, a+b=4 ∧ b≤2 ∧ 10 ∣ (p-1)*(a+b*p+p^2) := by
    let r : Fin 10 := ⟨p%10,by omega⟩
    have tab : ∀ j : Fin 10, ¬5 ∣ j.val → j.val%2=1 →
        ∃ a b : Fin 5, a.val+b.val=4 ∧ b.val≤2 ∧
          (j.val+9)*(a.val+b.val*j.val+j.val^2)%10=0 := by decide +kernel
    obtain ⟨a,b,hab,hb,h⟩ := tab r (by change ¬5 ∣ p%10;omega)
      (by change p%10%2=1;have := Nat.odd_iff.mp ho;omega)
    refine ⟨a.val,b.val,hab,hb,?_⟩
    have h₁ : p-1 ≡ r.val+9 [MOD 10] := by change (p-1)%10=(p%10+9)%10;omega
    have h₂ : p ≡ r.val [MOD 10] := by change p%10=p%10%10;omega
    apply Nat.dvd_of_mod_eq_zero
    exact Eq.trans (h₁.mul (((h₂.mul_left b.val).add_left a.val).add (h₂.pow 2))) h
  obtain ⟨a,b,hab,hb,m,hm⟩ := he
  refine ⟨a,b,m,hab,hb,hm,?_⟩
  have hi : (p-1)*(a+b*p+p^2)≤(p-1)*(2+2*p+p^2) := by
    apply Nat.mul_le_mul_left
    nlinarith only [hab,Nat.mul_le_mul_right (p-1) hb,
      show p-1+1=p by omega,show b*(p-1)+b=b*p by rw [← Nat.mul_succ,show (p-1).succ=p by omega]]
  have hr : (p-1)*(2+2*p+p^2)+2=p^3+p^2 := by
    nlinarith only [congrArg (fun n => n*(2+2*p+p^2)) (show p-1+1=p by omega)]
  have hp' := Nat.mul_le_mul_right (p^2) (by omega : 10≤p)
  nlinarith only [hm,hi,hr,hp']

end FifthApprox


/-! ## The coefficients of the auxiliary series

The binomial coefficients at a fifth of an integer have denominators
supported only at 5. We prove the explicit denominator and size bounds. -/
namespace FifthApprox

open Finset Polynomial

lemma descending_product (a : ℝ) (n : ℕ) :
    (∏ i ∈ range n, (a-(i:ℝ)))=n.factorial*Ring.choose a n := by
  rw [← nsmul_eq_mul,← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp
  | succ k ih => simp [prod_range_succ,descPochhammer_succ_right,smeval_mul,smeval_natCast,ih]

lemma cleared_product (c : ℤ) (n : ℕ) :
    ((∏ i ∈ range n, (c-5*(i:ℤ)):ℤ):ℝ)=5^n*n.factorial*Ring.choose ((c:ℝ)/5) n := by
  rw [mul_assoc,← descending_product,Int.cast_prod]
  rw [show (5:ℝ)^n=∏ _i ∈ range n, (5:ℝ) by simp,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  push_cast
  ring

lemma integral_product (r : ℤ) (n : ℕ) :
    (∏ i ∈ range n, (5*r-5*(i:ℤ)))=5^n*n.factorial*Ring.choose r n := by
  apply (Int.cast_injective (α:=ℝ))
  rw [cleared_product,Int.cast_mul,Int.cast_ofNat,show 5*(r:ℝ)/5=r by ring]
  have h : ((Ring.choose r n:ℤ):ℝ)=Ring.choose (r:ℝ) n :=
    Ring.map_choose (Int.castRingHom ℝ) r n
  push_cast
  rw [h]

lemma prime_to_five_part (c : ℤ) (n L : ℕ) (hL : Nat.Coprime 5 L) (hd : L ∣ n.factorial) :
    (L:ℤ) ∣ ∏ i ∈ range n, (c-5*(i:ℤ)) := by
  obtain ⟨u,v,h⟩ := (show IsCoprime (5:ℤ) L from hL.isCoprime)
  have hm : c ≡ 5*(u*c) [ZMOD (L:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-v*c,by linear_combination c*h⟩
  have hc (j : ℕ) : (∏ i ∈ range j, (c-5*(i:ℤ))) ≡
      (∏ i ∈ range j, (5*(u*c)-5*(i:ℤ))) [ZMOD (L:ℤ)] := by
    induction j with
    | zero => exact Int.ModEq.refl _
    | succ j ih =>
      rw [prod_range_succ,prod_range_succ]
      exact ih.mul (hm.sub (Int.ModEq.refl _))
  have hd' : (L:ℤ) ∣ ∏ i ∈ range n, (5*(u*c)-5*(i:ℤ)) := by
    rw [integral_product]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hd : (L:ℤ) ∣ n.factorial) _) _
  have hh := dvd_sub hd' (Int.modEq_iff_dvd.mp (hc n))
  rwa [sub_sub_cancel] at hh

lemma choose_integral (c : ℤ) (n : ℕ) :
    ∃ k : ℤ, (5:ℝ)^(5*n/4)*Ring.choose ((c:ℝ)/5) n=k := by
  let e := n.factorial.factorization 5
  let L := n.factorial / 5^e
  have hp : Nat.Prime 5 := by decide
  have hco : Nat.Coprime 5 L := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero n)
  have hfac : 5^e*L=n.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hL : 0<L := Nat.ordCompl_pos 5 (Nat.factorial_ne_zero n)
  obtain ⟨k,hk⟩ := prime_to_five_part c n L hco (by rw [←hfac];exact dvd_mul_left _ _)
  have ht : (5:ℝ)^(n+e)*Ring.choose ((c:ℝ)/5) n=k := by
    have hh := cleared_product c n
    rw [hk,Int.cast_mul,Int.cast_natCast,← hfac,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
    apply mul_left_cancel₀ (by positivity : (L:ℝ)≠0)
    rw [pow_add]
    linear_combination -hh
  have he : e≤n/4 := Nat.factorization_factorial_le_div_pred hp n
  have hm : n+e≤5*n/4 := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨5^d*k,?_⟩
  rw [hd,pow_add,mul_right_comm,ht,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm]

lemma choose_small (c : ℤ) (hc : |c|≤5) (n : ℕ) :
    |Ring.choose ((c:ℝ)/5) n| ≤ 1 := by
  have hc' : |(c:ℝ)/5| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]
    have h : |(c:ℝ)|≤5 := by exact_mod_cast hc
    linarith
  have hn : (0:ℝ)<n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_one,← abs_of_pos hn,← abs_mul,← descending_product,Finset.abs_prod]
  have hf : ∏ i ∈ range n, ((i:ℝ)+1)=|(n.factorial:ℝ)| := by
    rw [abs_of_pos hn]
    rw [← Finset.prod_range_add_one_eq_factorial n]
    simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  rw [← hf]
  refine prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  linarith

end FifthApprox


namespace FifthApprox
open Finset PowerSeries

lemma raise_den {x : ℝ} {i j : ℕ} (hi : i≤j) (h : ∃ z : ℤ, (5:ℝ)^i*x=z) :
    ∃ z : ℤ, (5:ℝ)^j*x=z := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact ⟨z*5^a,by rw [pow_add,mul_right_comm,hz,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]⟩

lemma prod_den {x y : ℝ} {i j k : ℕ} (hij : i+j≤k)
    (hx : ∃ z : ℤ, (5:ℝ)^i*x=z) (hy : ∃ z : ℤ, (5:ℝ)^j*y=z) :
    ∃ z : ℤ, (5:ℝ)^k*(x*y)=z := by
  apply raise_den hij
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨u*v,by rw [pow_add,mul_mul_mul_comm,hu,hv,Int.cast_mul]⟩

lemma sum_den {ι : Type*} (s : Finset ι) (w : ι → ℝ) (k : ℕ)
    (h : ∀ i ∈ s, ∃ z : ℤ, (5:ℝ)^k*w i=z) :
    ∃ z : ℤ, (5:ℝ)^k*(∑ i ∈ s, w i)=z := by
  classical
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i,by rw [Finset.mul_sum,Int.cast_sum];exact sum_congr rfl hz⟩

lemma expand_bounds (c : ℤ) (hc : |c|≤5) (p : ℕ) (hp : p≠0) (n : ℕ) :
    let f := expand p hp (PowerSeries.binomialSeries ℝ ((c:ℝ)/5))
    |coeff n f|≤1 ∧ ∃ z : ℤ, (5:ℝ)^(5*n/4)*coeff n f=z := by
  dsimp only
  rw [PowerSeries.coeff_expand]
  split_ifs
  · rw [PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
    have hd := Nat.div_le_self n p
    exact ⟨choose_small c hc _,raise_den (by omega : 5*(n/p)/4 ≤ 5*n/4) (choose_integral c _)⟩
  exact ⟨by simp,0,by simp⟩

lemma product_bounds (f g : PowerSeries ℝ) (k : ℕ)
    (hf : ∀ n : ℕ, |coeff n f|≤((n:ℝ)+1)^k ∧ ∃ z : ℤ, (5:ℝ)^(5*n/4)*coeff n f=z)
    (hg : ∀ n : ℕ, |coeff n g|≤1 ∧ ∃ z : ℤ, (5:ℝ)^(5*n/4)*coeff n g=z)
    (n : ℕ) :
    |coeff n (f*g)|≤((n:ℝ)+1)^(k+1) ∧
      ∃ z : ℤ, (5:ℝ)^(5*n/4)*coeff n (f*g)=z := by
  rw [PowerSeries.coeff_mul]
  constructor
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ij ∈ antidiagonal n, ((n:ℝ)+1)^k := by
        apply sum_le_sum
        intro ij hij
        rw [abs_mul]
        have hi := (Finset.HasAntidiagonal.mem_antidiagonal.mp hij : ij.1+ij.2=n)
        have hm : (ij.1:ℝ)≤n := by exact_mod_cast (show ij.1≤n by omega)
        apply (mul_le_mul (hf ij.1).1 (hg ij.2).1 (abs_nonneg _) (by positivity)).trans
        rw [mul_one]
        gcongr
      _ = _ := by rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one,pow_succ']
  apply sum_den
  intro ij hij
  have hi := (Finset.HasAntidiagonal.mem_antidiagonal.mp hij : ij.1+ij.2=n)
  exact prod_den (by omega : 5*ij.1/4+5*ij.2/4≤5*n/4) (hf _).2 (hg _).2

lemma binomial_power (x : ℝ) (n : ℕ) :
    (PowerSeries.binomialSeries ℝ x)^n=PowerSeries.binomialSeries ℝ ((n:ℝ)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,PowerSeries.binomialSeries_add]

lemma series_factor (a b : ℕ) (p : ℕ) (hp : p≠0) :
    (expand p hp (PowerSeries.binomialSeries ℝ (((b:ℤ)-(a:ℤ):ℤ)/ (5:ℝ))))^5*
      (1+(X:PowerSeries ℝ)^p)^a=(1+X^p)^b := by
  have h : (PowerSeries.binomialSeries ℝ (((b:ℤ)-(a:ℤ):ℤ)/(5:ℝ)))^5*
      (1+(X:PowerSeries ℝ))^a=(1+X)^b := by
    rw [binomial_power,← PowerSeries.binomialSeries_nat (R:=ℝ) (A:=ℝ) a,
      ← PowerSeries.binomialSeries_nat (R:=ℝ) (A:=ℝ) b,← PowerSeries.binomialSeries_add]
    congr 1
    push_cast
    ring
  simpa only [map_mul,map_pow,map_add,map_one,PowerSeries.expand_X] using
    congrArg (expand p hp) h

lemma make_series (a b p : ℕ) (ha : a≤4) (hb : b≤4) (hp : p≠0) :
    ∃ F : PowerSeries ℝ, (∀ n : ℕ, |coeff n F|≤((n:ℝ)+1)^2 ∧
        ∃ z : ℤ, (5:ℝ)^(5*n/4)*coeff n F=z) ∧
      constantCoeff F=1 ∧
      F^5*((1+X)^a*(1+X^p)^b*(1+X^(p^2)))=(1+X^p)^a*(1+X^(p^2))^b := by
  let f := fun (u v j : ℕ) (hj : j≠0) =>
    expand j hj (PowerSeries.binomialSeries ℝ (((v:ℤ)-(u:ℤ):ℤ)/(5:ℝ)))
  let f₀ := f a 0 1 one_ne_zero
  let f₁ := f b a p hp
  let f₂ := f 1 b (p^2) (pow_ne_zero _ hp)
  refine ⟨f₀*f₁*f₂,?_,?_,?_⟩
  · intro n
    apply product_bounds (k:=1)
    · apply product_bounds (k:=0)
      · intro i
        rw [pow_zero]
        exact expand_bounds ((0:ℤ)-a) (by rw [abs_le];constructor <;> omega) 1 one_ne_zero i
      exact expand_bounds ((a:ℤ)-b) (by rw [abs_le];constructor <;> omega) p hp
    exact expand_bounds ((b:ℤ)-1) (by rw [abs_le];constructor <;> omega) (p^2) (pow_ne_zero _ hp)
  · simp [f₀,f₁,f₂,f]
  have h₀ : f₀^5*(1+X)^a=1 := by
    simpa only [pow_one,pow_zero] using series_factor a 0 1 one_ne_zero
  have h₁ : f₁^5*(1+X^p)^b=(1+X^p)^a := series_factor b a p hp
  have h₂ : f₂^5*(1+X^(p^2))=(1+X^(p^2))^b := by
    simpa only [pow_one] using series_factor 1 b (p^2) (pow_ne_zero _ hp)
  calc
    _ = f₀^5*(1+X)^a*(f₁^5*(1+X^p)^b)*(f₂^5*(1+X^(p^2))) := by ring
    _ = _ := by rw [h₀,h₁,h₂,one_mul]

end FifthApprox


namespace FifthApprox

open Polynomial Finset

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x=z
def IntegralCoeffs (p : ℝ[X]) : Prop := ∀ i : ℕ, Whole (p.coeff i)

lemma Whole.zero : Whole 0 := ⟨0,by simp⟩
lemma Whole.one : Whole 1 := ⟨1,by simp⟩
lemma Whole.nat (n : ℕ) : Whole n := ⟨n,by simp⟩
lemma Whole.int (n : ℤ) : Whole n := ⟨n,rfl⟩

lemma Whole.add {x y : ℝ} (h : Whole x) (g : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by simp⟩

lemma Whole.mul {x y : ℝ} (h : Whole x) (g : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,by simp⟩

lemma Whole.sub {x y : ℝ} (h : Whole x) (g : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,by simp⟩

lemma Whole.total {ι : Type*} {f : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  classical
  unfold Whole at *
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i,by rw [Int.cast_sum];exact sum_congr rfl hz⟩

lemma Whole.small {x : ℝ} (h : Whole x) (hs : |x|<1) : x=0 := by
  obtain ⟨a,rfl⟩ := h
  have hh : |a|<1 := by exact_mod_cast hs
  have := abs_lt.mp hh
  simp [show a=0 by omega]

lemma IntegralCoeffs.leading {p : ℝ[X]} (hp : IntegralCoeffs p) (hn : p≠0) :
    1≤|p.leadingCoeff| := by
  by_contra! h
  exact (leadingCoeff_ne_zero.mpr hn) ((hp _).small h)

lemma IntegralCoeffs.constant {a : ℝ} (ha : Whole a) : IntegralCoeffs (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  exact Whole.zero

lemma IntegralCoeffs.variableX : IntegralCoeffs X := by
  intro i
  rw [coeff_X]
  split_ifs
  · exact Whole.one
  exact Whole.zero

lemma IntegralCoeffs.unity : IntegralCoeffs 1 := by
  simpa using IntegralCoeffs.constant Whole.one

lemma IntegralCoeffs.add {p q : ℝ[X]} (hp : IntegralCoeffs p) (hq : IntegralCoeffs q) :
    IntegralCoeffs (p+q) := by
  intro i
  rw [coeff_add]
  exact (hp i).add (hq i)

lemma IntegralCoeffs.sub {p q : ℝ[X]} (hp : IntegralCoeffs p) (hq : IntegralCoeffs q) :
    IntegralCoeffs (p-q) := by
  intro i
  rw [coeff_sub]
  exact (hp i).sub (hq i)

lemma IntegralCoeffs.mul {p q : ℝ[X]} (hp : IntegralCoeffs p) (hq : IntegralCoeffs q) :
    IntegralCoeffs (p*q) := by
  intro i
  rw [coeff_mul]
  exact Whole.total fun ij _ => (hp ij.1).mul (hq ij.2)

lemma IntegralCoeffs.pow {p : ℝ[X]} (hp : IntegralCoeffs p) (n : ℕ) :
    IntegralCoeffs (p^n) := by
  induction n with
  | zero => rw [pow_zero];exact IntegralCoeffs.unity
  | succ n ih => rw [pow_succ];exact ih.mul hp

lemma IntegralCoeffs.diff {p : ℝ[X]} (hp : IntegralCoeffs p) :
    IntegralCoeffs (derivative p) := by
  intro i
  rw [coeff_derivative]
  exact (hp (i+1)).mul ((Whole.nat i).add Whole.one)

lemma IntegralCoeffs.total {ι : Type*} {p : ι → ℝ[X]} {s : Finset ι}
    (h : ∀ i ∈ s, IntegralCoeffs (p i)) : IntegralCoeffs (∑ i ∈ s, p i) := by
  intro j
  rw [finsetSum_coeff]
  exact Whole.total fun i hi => h i hi j

end FifthApprox

namespace FifthApprox

open Finset Polynomial

def mass (f : ℝ[X]) : ℝ := f.sum (fun _ x => |x|)

lemma mass_range (f : ℝ[X]) {n : ℕ} (hn : f.natDegree<n) :
    mass f=∑ i ∈ range n, |f.coeff i| :=
  f.sum_over_range' (f:=fun _ x => |x|) (fun _ => abs_zero) n hn

lemma mass_basic (f : ℝ[X]) : 0 ≤ mass f := by
  rw [mass_range _ (Nat.lt_succ_self _)]
  exact sum_nonneg fun i _ => abs_nonneg _

lemma mass_coeff (f : ℝ[X]) (i : ℕ) : |f.coeff i| ≤ mass f := by
  rw [mass_range _ (by omega : f.natDegree<f.natDegree+i+1)]
  exact single_le_sum (f:=fun j => |f.coeff j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))

lemma mass_zero : mass 0=0 := by simp [mass]

lemma mass_const (x : ℝ) : mass (C x)=|x| := by
  rw [mass_range _ (by simp : (C x).natDegree<1)]
  simp

lemma mass_one : mass 1=1 := by simpa using mass_const 1

lemma mass_add (f g : ℝ[X]) : mass (f+g) ≤ mass f+mass g := by
  let n := max f.natDegree g.natDegree+1
  have hf : f.natDegree<n := by unfold n;omega
  have hg : g.natDegree<n := by unfold n;omega
  have hfg : (f+g).natDegree<n := by have := natDegree_add_le f g;unfold n;omega
  rw [mass_range _ hfg,mass_range _ hf,mass_range _ hg,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add];apply abs_add_le

lemma mass_neg (f : ℝ[X]) : mass (-f)=mass f := by
  rw [mass_range _ (Nat.lt_succ_self _),natDegree_neg,mass_range f (Nat.lt_succ_self _)]
  simp

lemma mass_sub (f g : ℝ[X]) : mass (f-g) ≤ mass f+mass g := by
  simpa only [sub_eq_add_neg,mass_neg] using mass_add f (-g)

lemma mass_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) :
    mass (∑ i ∈ s, F i) ≤ ∑ i ∈ s, mass (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

lemma mass_shift (f : ℝ[X]) : mass (X*f)=mass f := by
  have h : (X*f).natDegree<f.natDegree+1+1 := by
    have h := natDegree_mul_le (p:=(X:ℝ[X])) (q:=f)
    rw [natDegree_X] at h
    omega
  rw [mass_range _ h,Finset.sum_range_succ',mass_range f (Nat.lt_succ_self _)]
  simp [coeff_X_mul]

lemma mass_X_pow_mul (f : ℝ[X]) (n : ℕ) : mass (X^n*f)=mass f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,mass_shift,ih]

lemma mass_X_pow (n : ℕ) : mass (X^n)=1 := by
  simpa only [mul_one,mass_one] using mass_X_pow_mul 1 n

lemma mass_scale (c : ℝ) (f : ℝ[X]) : mass (C c*f)=|c| * mass f := by
  have h : (C c*f).natDegree<f.natDegree+1 := by
    have h := natDegree_mul_le (p:=C c) (q:=f)
    rw [natDegree_C] at h
    omega
  rw [mass_range _ h,mass_range f (Nat.lt_succ_self _),mul_sum]
  simp only [coeff_C_mul,abs_mul]

lemma mass_mul (f g : ℝ[X]) : mass (f*g) ≤ mass f*mass g := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,Finset.sum_mul]
  rw [mass_range f (Nat.lt_succ_self _),Finset.sum_mul]
  apply (mass_sum _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mul_assoc,mass_scale,mass_X_pow_mul])

lemma mass_pow (f : ℝ[X]) (i : ℕ) : mass (f^i) ≤ mass f^i := by
  induction i with
  | zero => simp [mass_one]
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_basic f))

lemma mass_deriv {f : ℝ[X]} {n : ℕ} (hn : f.natDegree<n) :
    mass (derivative f)≤n*mass f := by
  rw [derivative_apply,f.sum_over_range' (by intro i;simp) _ hn,mass_range f hn,mul_sum]
  apply (mass_sum _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [mass_scale,mass_X_pow,mul_one,abs_mul,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (abs_nonneg _)

lemma mass_eval {z : ℝ} (hz : 0≤z) (hz' : z≤1) (p : ℝ[X]) :
    |p.eval z| ≤ mass p := by
  rw [eval_eq_sum_range,mass_range p (Nat.lt_succ_self _)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg hz i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz hz')

lemma mass_big {z : ℝ} (hz : 1≤z) (p : ℝ[X]) {k : ℕ} (hk : p.natDegree≤k) :
    |p.eval z| ≤ mass p*z^k := by
  rw [eval_eq_sum_range,mass_range p (Nat.lt_succ_self _),Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤z) i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by have := mem_range.mp hi;omega))
    (abs_nonneg _)

lemma mass_tail {z : ℝ} (hz : 0≤z) (hz' : z≤1) {p : ℝ[X]} {k : ℕ}
    (hk : X^k ∣ p) : |p.eval z| ≤ mass p*z^k := by
  obtain ⟨g,rfl⟩ := hk
  rw [mass_X_pow_mul,eval_mul,eval_pow,eval_X,abs_mul,abs_of_nonneg (pow_nonneg hz k),mul_comm]
  exact mul_le_mul_of_nonneg_right (mass_eval hz hz' g) (pow_nonneg hz k)

lemma mass_root {T : ℝ} (hT : 1≤T) (f : ℝ[X]) :
    (T-1)*mass f ≤ mass ((X-C T)*f) := by
  have h := mass_sub (X*f) ((X-C T)*f)
  rw [show X*f-(X-C T)*f=C T*f by ring,mass_scale,abs_of_pos (by linarith : 0<T),
    mass_shift] at h
  linarith only [h]

lemma mass_high_root {T : ℝ} (hT : 1≤T) (f : ℝ[X]) {r : ℕ} (hd : (X-C T)^r ∣ f) :
    (T-1)^r*|f.leadingCoeff| ≤ mass f := by
  obtain ⟨g,rfl⟩ := hd
  have hm : ((X-C T)^r*g).leadingCoeff=g.leadingCoeff := by
    rw [leadingCoeff_mul,((monic_X_sub_C T).pow r).leadingCoeff,one_mul]
  rw [hm]
  clear hm
  induction r with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul];exact mass_coeff g _
  | succ r ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith : 0≤T-1)).trans (mass_root hT _)

end FifthApprox


namespace FifthApprox

open Finset

/-- The missing low denominators are paid for in the input box.
Only the high denominators contribute to the output box. -/
def preCost (N i : ℕ) := (5*(N/2-i)+3)/4
def postCost (N j : ℕ) := (5*(j-N/2))/4

lemma cost_cover {i j N : ℕ} (hi : i≤j) :
    5*(j-i)/4 ≤ preCost N i+postCost N j := by
  unfold preCost postCost
  omega

lemma triangular (N k : ℕ) (h : k<N) :
    (∑ i ∈ range N, (k-i))*2=(k+1)*k := by
  have h' : (∑ i ∈ range N, (k-i))=∑ i ∈ range (k+1), (k-i) := by
    symm
    refine sum_subset (range_mono h) ?_
    intro i _ hi
    have hn := mt Finset.mem_range.mpr hi
    omega
  rw [h']
  have h₁ := sum_range_reflect (fun i => i) (k+1)
  rw [Nat.add_sub_cancel] at h₁
  rw [h₁,sum_range_id_mul_two,Nat.add_sub_cancel]

lemma cost_total {N L : ℕ} (hN : 1000≤N) (hL : L<N) :
    25*((∑ i ∈ range (L+1), preCost N i)+(∑ j ∈ range N, postCost N j)) ≤ 8*N*N := by
  let k := N/2
  have h₁ : (∑ i ∈ range (L+1), preCost N i) ≤ ∑ i ∈ range N, preCost N i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hL) (fun _ _ _ => Nat.zero_le _)
  have h₂ : (∑ j ∈ range N, postCost N j) ≤ ∑ i ∈ range N, preCost N i := by
    rw [← sum_range_reflect (preCost N) N]
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    unfold postCost preCost
    omega
  have hb : 4*(∑ i ∈ range N, preCost N i)≤5*(∑ i ∈ range N, (k-i))+3*N := by
    rw [mul_sum,mul_sum,mul_comm 3 N]
    calc
      _ ≤ ∑ i ∈ range N, (5*(k-i)+3) := by
        refine sum_le_sum fun i _ => ?_
        unfold preCost k
        omega
      _ = _ := by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have htr := triangular N k (by unfold k;omega)
  have hk : 4*((k+1)*k)≤(N+2)*N := by
    have hh := Nat.mul_le_mul (by unfold k;omega : 2*(k+1)≤N+2) (by unfold k;omega : 2*k≤N)
    nlinarith only [hh]
  have hn := Nat.mul_le_mul_right N hN
  nlinarith only [h₁,h₂,hb,htr,hk,hn]

lemma box_cardinality {N M L : ℕ} (hN : 1000≤N) (hL : L<N)
    (hML : 136*N≤100*((M+1)+(L+1))) :
    Fintype.card (∀ i : Fin N, Fin (5^(N+N/30+postCost N i.val))) <
    Fintype.card ((Fin (M+1) → Fin (5^N)) ×
      (∀ i : Fin (L+1), Fin (5^(N-preCost N i.val)))) := by
  let f := fun i : ℕ => N-preCost N i
  let g := fun i : ℕ => N+N/30+postCost N i
  have h₁ : (L+1)*N≤(∑ i ∈ range (L+1), f i)+(∑ i ∈ range (L+1), preCost N i) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range (L+1), N := by simp
      _ ≤ _ := sum_le_sum fun i _ => by unfold f;omega
  have h₂ : (∑ i ∈ range N, g i)=N*(N+N/30)+∑ i ∈ range N, postCost N i := by
    unfold g
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have h₃ := cost_total hN hL
  have he : (∑ i ∈ range N, g i)<N*(M+1)+∑ i ∈ range (L+1), f i := by
    have hp : 0<N := by omega
    nlinarith only [h₁,h₂,h₃,Nat.mul_le_mul_right N hML,
      Nat.mul_le_mul_left N (show 30*(N/30)≤N by omega),Nat.mul_pos hp hp]
  have h' : (5:ℕ)^(∑ i ∈ range N, g i)<5^(N*(M+1)+∑ i ∈ range (L+1), f i) :=
    Nat.pow_lt_pow_right (by decide) he
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_pi,Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => 5^g i) N,
    Fin.prod_univ_eq_prod_range (fun i => 5^f i) (L+1),prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,← pow_mul,← pow_add]
  exact h'

lemma room_for_output {N : ℕ} (hN : 1000≤N) : 5*N^3 ≤ 5^(N/30) := by
  have hn := numerical_scale hN
  have hn' : N^4≤5^(N/30) := by
    by_contra! ha
    have hb := Nat.pow_le_pow_left ha.le 30
    have hc : (5:ℕ)^30≤N^80 :=
      (Nat.pow_le_pow_left (by omega : 5≤N) 30).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 30≤80))
    have hd := Nat.mul_le_mul hb hc
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at hd
    have he := Nat.pow_lt_pow_right (by decide : 1<(5:ℕ)) (show N<N/30*30+30 by omega)
    exact he.not_ge (hd.trans hn)
  rw [show N^4=N*N^3 by ring] at hn'
  exact (Nat.mul_le_mul_right (N^3) (by omega : 5≤N)).trans hn'

end FifthApprox


namespace FifthApprox
open Finset

/-- An integer grid in a bounded interval admits an exact finite encoding. -/
lemma grid_encode {I : Type} {N : ℕ} (hN : 1000≤N) (c : I → ℕ → ℝ)
    (hc : ∀ x j, j<N → |c x j|≤2*(5:ℝ)^N*N^3)
    (hi : ∀ x j, j<N → ∃ k : ℤ, (5:ℝ)^(postCost N j)*c x j=k) :
    ∃ f : I → ∀ i : Fin N, Fin (5^(N+N/30+postCost N i.val)),
      ∀ x y, f x=f y → ∀ j<N, c x j=c y j := by
  have hm : ∀ x : I, ∀ i : Fin N, ∃ z : ℤ, (5:ℝ)^(postCost N i.val)*c x i.val=z :=
    fun x i => hi x _ i.isLt
  choose z hz using hm
  let B := fun j => 5^(N+postCost N j)*N^3
  have hb (x : I) (i : Fin N) : |z x i|≤2*(B i.val:ℤ) := by
    have hr : |(z x i:ℝ)|≤2*(B i.val:ℝ) := by
      rw [← hz,abs_mul,abs_of_pos (by positivity : 0<(5:ℝ)^(postCost N i.val))]
      apply (mul_le_mul_of_nonneg_left (hc x i.val i.isLt) (by positivity : 0≤(5:ℝ)^(postCost N i.val))).trans
      unfold B
      push_cast
      rw [pow_add]
      exact le_of_eq (by ring)
    exact_mod_cast hr
  have hsize (j : ℕ) : 5*B j≤5^(N+N/30+postCost N j) := by
    rw [add_right_comm N,pow_add _ (N+postCost N j)]
    unfold B
    rw [← mul_assoc,mul_comm 5,mul_assoc]
    exact Nat.mul_le_mul_left _ (room_for_output hN)
  have hp (j : ℕ) : 0<B j := by
    have : 0<N := by omega
    unfold B
    positivity
  have hf (x : I) (i : Fin N) : (z x i+2*(B i.val:ℤ)).toNat<5^(N+N/30+postCost N i.val) := by
    have h₁ := abs_le.mp (hb x i)
    have h₂ := hsize i.val
    have h₃ := hp i.val
    omega
  refine ⟨fun x i => ⟨_,hf x i⟩,?_⟩
  intro x y h j hj
  let i : Fin N := ⟨j,hj⟩
  have hxy : (z x i+2*(B i.val:ℤ)).toNat=(z y i+2*(B i.val:ℤ)).toNat :=
    congrArg Fin.val (congrFun h i)
  have he : z x i=z y i := by
    have hx := abs_le.mp (hb x i)
    have hy := abs_le.mp (hb y i)
    omega
  apply mul_left_cancel₀ (by positivity : (5:ℝ)^(postCost N i.val)≠0)
  exact (hz x i).trans ((congrArg (fun k : ℤ => (k:ℝ)) he).trans (hz y i).symm)

/-- A vector in the box, with the designated divisibility at each coordinate. -/
def vectorEntry {n : ℕ} (N : ℕ) (v : ℕ → ℕ)
    (x : ∀ i : Fin n, Fin (5^(N-v i.val))) (j : ℕ) : ℕ :=
  if h : j<n then 5^(v j)*(x ⟨j,h⟩).val else 0

lemma entry_injective {n : ℕ} {N : ℕ} {v : ℕ → ℕ}
    {x y : ∀ i : Fin n, Fin (5^(N-v i.val))}
    (h : ∀ i, i<n → vectorEntry N v x i=vectorEntry N v y i) : x=y := by
  funext i
  apply Fin.ext
  have hi := h i.val i.isLt
  rw [vectorEntry,vectorEntry,dif_pos i.isLt,dif_pos i.isLt] at hi
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hi

lemma entry_size {n : ℕ} {N : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i≤N)
    (x : ∀ i : Fin n, Fin (5^(N-v i.val))) (j : ℕ) :
    vectorEntry N v x j<5^N ∧ 5^(v j) ∣ vectorEntry N v x j := by
  unfold vectorEntry
  split_ifs with h
  · refine ⟨?_,dvd_mul_right _ _⟩
    have hi := Nat.mul_lt_mul_of_pos_left (x ⟨j,h⟩).isLt (by positivity : 0<5^(v j))
    rw [← pow_add,Nat.add_sub_of_le (hv _)] at hi
    exact hi
  exact ⟨by positivity,dvd_zero _⟩

end FifthApprox


namespace FifthApprox

open Polynomial Finset

def fromVector {n : ℕ} (N : ℕ) (v : ℕ → ℕ)
    (x : ∀ i : Fin n, Fin (5^(N-v i.val))) : ℝ[X] :=
  ∑ i ∈ range n, C (vectorEntry N v x i:ℝ)*X^i

lemma fromVector_coeff {n : ℕ} (N : ℕ) (v : ℕ → ℕ)
    (x : ∀ i : Fin n, Fin (5^(N-v i.val))) (j : ℕ) :
    (fromVector N v x).coeff j=vectorEntry N v x j := by
  rw [fromVector,finsetSum_coeff,Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  · intro i _ hij
    rw [coeff_C_mul_X_pow,if_neg (Ne.symm hij)]
  intro hj
  rw [coeff_C_mul_X_pow,if_pos rfl,vectorEntry,dif_neg (mt Finset.mem_range.mpr hj),Nat.cast_zero]

lemma fromVector_data {n : ℕ} {N : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i≤N)
    (x : ∀ i : Fin (n+1), Fin (5^(N-v i.val))) :
    let P := fromVector N v x
    P.natDegree≤n ∧ IntegralCoeffs P ∧ mass P≤((n:ℝ)+1)*5^N ∧
      (∀ j, |P.coeff j|≤(5:ℝ)^N) := by
  let P := fromVector N v x
  have hd : P.natDegree≤n := by
    unfold P fromVector
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];have := mem_range.mp hi;omega)
  have hh (i : ℕ) : |P.coeff i|≤(5:ℝ)^N := by
    unfold P
    rw [fromVector_coeff,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (entry_size hv x i).1.le
  refine ⟨hd,?_,?_,hh⟩
  · intro i
    rw [fromVector_coeff]
    exact Whole.nat _
  change mass P≤_
  rw [mass_range P (show P.natDegree<n+1 by omega)]
  exact (sum_le_sum (s:=range (n+1)) (fun i _ => hh i)).trans (by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one])

lemma input_den {N : ℕ} {n : ℕ} (y : ∀ i : Fin n, Fin (5^(N-preCost N i.val))) (i : ℕ)
    (hN : 1000≤N) : ∃ k : ℤ, (fromVector N (preCost N) y).coeff i=(5:ℝ)^(preCost N i)*k := by
  obtain ⟨k,hk⟩ := (entry_size (N:=N) (v:=preCost N)
    (by intro i;unfold preCost;omega) y i).2
  rw [fromVector_coeff,hk]
  exact ⟨k,by push_cast;rfl⟩

lemma residual_size {P Q : ℝ[X]} {N : ℕ} (hN : 1000≤N)
    (hp : ∀ i, |P.coeff i|≤(5:ℝ)^N) (hq : ∀ i, |Q.coeff i|≤(5:ℝ)^N)
    (F : PowerSeries ℝ) (hf : ∀ n, |F.coeff n|≤((n:ℝ)+1)^2)
    (j : ℕ) (hj : j<N) :
    |PowerSeries.coeff j ((P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F)|≤2*(5:ℝ)^N*N^3 := by
  rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_mul]
  apply (abs_sub _ _).trans
  have h₀ : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have hn : (0:ℝ)≤N := by positivity
  have h₁ : (j:ℝ)+1≤N := by exact_mod_cast (by omega : j+1≤N)
  have h₂ : (5:ℝ)^N≤5^N*N^3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₀)
  calc
    _ ≤ (5:ℝ)^N*N^3 + ∑ _a ∈ antidiagonal j, (5:ℝ)^N*N^2 := by
      refine add_le_add ((hp j).trans h₂) ((abs_sum_le_sum_abs _ _).trans ?_)
      apply sum_le_sum
      intro a ha
      rw [abs_mul,Polynomial.coeff_coe]
      have hab := (Finset.HasAntidiagonal.mem_antidiagonal.mp ha : a.1+a.2=j)
      have hv : (a.2:ℝ)+1≤N := by exact_mod_cast (by omega : a.2+1≤N)
      exact mul_le_mul (hq a.1) ((hf a.2).trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0≤(5:ℝ)^N*N^2)]

lemma residual_integer {P Q : ℝ[X]} {N : ℕ} (hp : IntegralCoeffs P)
    (hq : ∀ i, ∃ k : ℤ, Q.coeff i=(5:ℝ)^(preCost N i)*k)
    (F : PowerSeries ℝ) (hf : ∀ n, ∃ k : ℤ, (5:ℝ)^(5*n/4)*F.coeff n=k)
    (j : ℕ) : ∃ k : ℤ, (5:ℝ)^(postCost N j)*PowerSeries.coeff j
      ((P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F)=k := by
  rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_mul,mul_sub,mul_sum]
  change Whole _
  have hpow : Whole ((5:ℝ)^(postCost N j)) := ⟨5^(postCost N j),by norm_cast⟩
  refine Whole.sub (hpow.mul (hp j)) ?_
  apply Whole.total
  intro a ha
  rw [Polynomial.coeff_coe]
  obtain ⟨k,hk⟩ := hq a.1
  have hab := (Finset.HasAntidiagonal.mem_antidiagonal.mp ha : a.1+a.2=j)
  have hd : 5*a.2/4≤preCost N a.1+postCost N j := by
    have := cost_cover (N:=N) (i:=a.1) (j:=j) (by omega)
    rwa [show j-a.1=a.2 by omega] at this
  obtain ⟨v,hv⟩ := raise_den hd (hf a.2)
  rw [hk]
  refine ⟨k*v,?_⟩
  rw [Int.cast_mul,← hv,pow_add]
  ring

end FifthApprox


namespace FifthApprox

open Polynomial

lemma truncated_zero {P : ℝ[X]} {N : ℕ} (hp : P.natDegree<N)
    (h : (PowerSeries.X:PowerSeries ℝ)^N ∣ (P:PowerSeries ℝ)) : P=0 := by
  ext j
  rw [coeff_zero]
  by_cases hj : j<N
  · simpa only [Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.mp h j hj
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma auxiliary_ne {P Q : ℝ[X]} {N : ℕ} {F : PowerSeries ℝ}
    (hF : PowerSeries.constantCoeff F=1)
    (hp : P.natDegree<N) (hq : Q.natDegree<N)
    (h : (PowerSeries.X:PowerSeries ℝ)^N ∣ (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F)
    (hne : ¬(P=0 ∧ Q=0)) : P≠0 ∧ Q≠0 := by
  constructor
  · intro he
    have hu : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hF];exact isUnit_one)
    apply hne
    refine ⟨he,truncated_zero hq ?_⟩
    rw [he,Polynomial.coe_zero,zero_sub,dvd_neg] at h
    obtain ⟨r,hr⟩ := hu.exists_right_inv
    simpa only [mul_assoc,hr,mul_one] using dvd_mul_of_dvd_left h r
  intro he
  apply hne
  rw [he,Polynomial.coe_zero,zero_mul,sub_zero] at h
  exact ⟨truncated_zero hp h,he⟩

lemma different_vectors {M N : ℕ} (v : ℕ → ℕ)
    {x y : ∀ i : Fin (M+1), Fin (5^(N-v i.val))}
    (h : fromVector N v x-fromVector N v y=0) : x=y := by
  apply entry_injective
  intro i _
  have hi := congrArg (fun p : ℝ[X] => p.coeff i) (sub_eq_zero.mp h)
  simp only [fromVector_coeff] at hi
  exact_mod_cast hi

lemma difference_bound {p q : ℝ[X]} {N : ℕ}
    (hp : ∀ i, |p.coeff i|≤(5:ℝ)^N) (hq : ∀ i, |q.coeff i|≤(5:ℝ)^N)
    (hpn : ∀ i, 0≤p.coeff i) (hqn : ∀ i, 0≤q.coeff i)
    (hn : (p-q).natDegree<N) :
    mass (p-q)≤ (5:ℝ)^N*N := by
  rw [mass_range _ hn]
  calc
    _ ≤ ∑ _i ∈ Finset.range N, (5:ℝ)^N := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [coeff_sub,abs_le]
      have h₁ := (le_abs_self _).trans (hp i)
      have h₂ := (le_abs_self _).trans (hq i)
      constructor <;> linarith only [h₁,h₂,hpn i,hqn i]
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

set_option maxHeartbeats 1300000 in
theorem make_approximation {N M L : ℕ} (hN : 1000≤N) (hM : M<N) (hL : L<N)
    (hML : 136*N≤100*((M+1)+(L+1)))
    (F : PowerSeries ℝ) (hF : PowerSeries.constantCoeff F=1)
    (hf : ∀ n : ℕ, |PowerSeries.coeff n F|≤((n:ℝ)+1)^2 ∧
        ∃ z : ℤ, (5:ℝ)^(5*n/4)*PowerSeries.coeff n F=z) :
    ∃ P Q : ℝ[X], P≠0 ∧ Q≠0 ∧ IntegralCoeffs P ∧ IntegralCoeffs Q ∧
      P.natDegree≤M ∧ Q.natDegree≤L ∧ mass P≤(5:ℝ)^N*N ∧ mass Q≤(5:ℝ)^N*N ∧
      (PowerSeries.X:PowerSeries ℝ)^N ∣ (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F := by
  let I := (Fin (M+1) → Fin (5^N)) × (∀ i : Fin (L+1), Fin (5^(N-preCost N i.val)))
  let P := fun z : I => fromVector (n:=M+1) N (fun _ => 0) z.1
  let Q := fun z : I => fromVector (n:=L+1) N (preCost N) z.2
  let c := fun (z : I) (i : ℕ) =>
    PowerSeries.coeff i ((P z:PowerSeries ℝ)-(Q z:PowerSeries ℝ)*F)
  have hb (i : ℕ) : preCost N i≤N := by unfold preCost;omega
  have h₁ := fun z : I => fromVector_data (v:=fun _ => 0) (N:=N) (n:=M)
    (fun _ => Nat.zero_le _) z.1
  have h₂ := fun z : I => fromVector_data (n:=L) hb z.2
  obtain ⟨f,hf'⟩ := grid_encode hN c
    (fun z j hj => residual_size hN (h₁ z).2.2.2 (h₂ z).2.2.2 F (fun i => (hf i).1) j hj)
    (fun z j _ => residual_integer (h₁ z).2.1 (fun i => input_den z.2 i hN) F (fun i => (hf i).2) j)
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (box_cardinality hN hL hML)
  have hd : (PowerSeries.X:PowerSeries ℝ)^N ∣
      ((P x-P y:ℝ[X]):PowerSeries ℝ)-((Q x-Q y:ℝ[X]):PowerSeries ℝ)*F := by
    rw [Polynomial.coe_sub,Polynomial.coe_sub,sub_mul,sub_sub_sub_comm]
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub,sub_eq_zero]
    exact hf' x y he j hj
  have hp : (P x-P y).natDegree≤M := (natDegree_sub_le (P x) (P y)).trans (max_le (h₁ x).1 (h₁ y).1)
  have hq : (Q x-Q y).natDegree≤L := (natDegree_sub_le (Q x) (Q y)).trans (max_le (h₂ x).1 (h₂ y).1)
  have hne := auxiliary_ne hF (hp.trans_lt hM) (hq.trans_lt hL) hd (by
    rintro ⟨h,k⟩
    exact hxy (Prod.ext (different_vectors (M:=M) (N:=N) (fun _ => 0) h)
      (different_vectors (M:=L) (N:=N) (preCost N) k)))
  refine ⟨_,_,hne.1,hne.2,(h₁ x).2.1.sub (h₁ y).2.1,(h₂ x).2.1.sub (h₂ y).2.1,hp,hq,?_,?_,hd⟩
  · exact difference_bound (h₁ x).2.2.2 (h₁ y).2.2.2
      (fun i => by rw [fromVector_coeff];positivity) (fun i => by rw [fromVector_coeff];positivity)
      (hp.trans_lt hM)
  exact difference_bound (h₂ x).2.2.2 (h₂ y).2.2.2
    (fun i => by rw [fromVector_coeff];positivity) (fun i => by rw [fromVector_coeff];positivity)
    (hq.trans_lt hL)

end FifthApprox


namespace FifthApprox

open Polynomial Finset

/-- An elementary descent for a quadratic unit s strictly between 0 and 1. -/
lemma independent {s T : ℝ} {c : ℤ} (hs : 0<s) (h₁ : s<1)
    (ht : s*T=1) (hc : s+T=c) (b a : ℤ) (he : (a:ℝ)+b*s=0) : b=0 := by
  suffices aux : ∀ n : ℕ, ∀ b a : ℤ, b.natAbs=n → (a:ℝ)+b*s=0 → b=0 from
    aux _ b a rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b a hb he
    by_contra hne
    have hbp : 0 < |(b:ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
    have hap : |(a:ℝ)| < |(b:ℝ)| := by
      rw [show (a:ℝ)= -(b*s) by linarith only [he],abs_neg,abs_mul,abs_of_pos hs]
      exact mul_lt_of_lt_one_right hbp h₁
    have hna : (-a).natAbs<n := by
      rw [Int.natAbs_neg,← hb]
      have ht' : (a.natAbs:ℝ)<(b.natAbs:ℝ) := by simpa using hap
      exact_mod_cast ht'
    have ha : -a=0 := ih _ hna (-a) (a*c+b) rfl (by
      push_cast
      linear_combination T*he-a*hc-b*ht)
    have ha' : a=0 := neg_eq_zero.mp ha
    rw [ha',Int.cast_zero,zero_add] at he
    exact hne (by exact_mod_cast (mul_eq_zero.mp he).resolve_right hs.ne')

def Paired (s T x y : ℝ) : Prop :=
  ∃ a b : ℤ, x=(a:ℝ)+b*s ∧ y=(a:ℝ)+b*T

lemma Paired.scalar {s T x : ℝ} (h : Whole x) : Paired s T x x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,0,by simp,by simp⟩

lemma Paired.sum_pair {s T x y u v : ℝ} (h : Paired s T x y) (g : Paired s T u v) :
    Paired s T (x+u) (y+v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := g
  exact ⟨a+c,b+d,by push_cast;ring,by push_cast;ring⟩

lemma Paired.shift {s T x y : ℝ} {c : ℤ} (h : Paired s T x y)
    (ht : s*T=1) (hc : s+T=c) : Paired s T (x*s) (y*T) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨-b,a+b*c,?_,?_⟩
  · push_cast
    linear_combination b*s*hc-b*ht
  push_cast
  linear_combination b*T*hc-b*ht

lemma Paired.mono {s T x : ℝ} {c : ℤ} (h : Whole x)
    (ht : s*T=1) (hc : s+T=c) (n : ℕ) : Paired s T (x*s^n) (x*T^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mul_one];exact Paired.scalar h
  | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc];exact ih.shift ht hc

lemma Paired.eval {s T : ℝ} {c : ℤ} (ht : s*T=1) (hc : s+T=c)
    {f : ℝ[X]} (hf : IntegralCoeffs f) : Paired s T (f.eval s) (f.eval T) := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  generalize range (f.natDegree+1)=S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Paired.scalar Whole.zero
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Paired.mono (hf i) ht hc i).sum_pair ih

lemma exact_at_large {s T : ℝ} {c : ℤ} (hs : 0<s) (h₁ : s<1)
    (ht : s*T=1) (hc : s+T=c) {f : ℝ[X]} (hf : IntegralCoeffs f)
    (he : |f.eval s| * |f.eval T| < 1) : f.eval T=0 := by
  obtain ⟨a,b,ha,hb⟩ := Paired.eval ht hc hf
  have hw : Whole (f.eval s*f.eval T) := by
    refine ⟨a^2+a*b*c+b^2,?_⟩
    rw [ha,hb]
    push_cast
    linear_combination a*b*hc+b^2*ht
  rw [← abs_mul] at he
  rcases mul_eq_zero.mp (hw.small he) with heq|heq
  · have hz := independent hs h₁ ht hc b a (ha.symm.trans heq)
    rw [hz,Int.cast_zero,zero_mul,add_zero] at ha hb
    exact hb.trans (ha.symm.trans heq)
  exact heq

end FifthApprox


namespace FifthApprox

open Polynomial

lemma from_series_zero {p : ℝ[X]} {N : ℕ}
    (h : (PowerSeries.X:PowerSeries ℝ)^N ∣ (p:PowerSeries ℝ)) :
    X^N ∣ p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  simpa only [Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.mp h j hj

lemma truncated_data (F : PowerSeries ℝ) {N : ℕ} (hN : 0<N)
    (hf : ∀ i, |F.coeff i|≤((i:ℝ)+1)^2) :
    let J := PowerSeries.trunc N F
    mass J≤(N:ℝ)^3 ∧ (PowerSeries.X:PowerSeries ℝ)^N ∣ (J:PowerSeries ℝ)-F := by
  have hd : (PowerSeries.trunc N F).natDegree<N := by
    rcases N with _|n
    · omega
    exact PowerSeries.natDegree_trunc_lt F n
  constructor
  · rw [mass_range _ hd]
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (N:ℝ)^2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [PowerSeries.coeff_trunc,if_pos (Finset.mem_range.mp hi)]
        have hh : (i:ℝ)+1≤N := by exact_mod_cast (Finset.mem_range.mp hi : i+1≤N)
        exact (hf i).trans (by gcongr)
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,if_pos hi,sub_self]

lemma trunc_equation {F : PowerSeries ℝ} {J B G : ℝ[X]} {N : ℕ}
    (he : F^5*(B:PowerSeries ℝ)=(G:PowerSeries ℝ))
    (hj : (PowerSeries.X:PowerSeries ℝ)^N ∣ (J:PowerSeries ℝ)-F) :
    X^N ∣ J^5*B-G := by
  apply from_series_zero
  rw [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,← he,← sub_mul]
  exact dvd_mul_of_dvd_left (hj.trans (sub_dvd_pow_sub_pow _ _ 5)) _

lemma trunc_pair {F : PowerSeries ℝ} {J P Q : ℝ[X]} {N : ℕ}
    (he : (PowerSeries.X:PowerSeries ℝ)^N ∣ (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F)
    (hj : (PowerSeries.X:PowerSeries ℝ)^N ∣ (J:PowerSeries ℝ)-F) :
    X^N ∣ P-Q*J := by
  apply from_series_zero
  rw [Polynomial.coe_sub,Polynomial.coe_mul]
  have h := dvd_sub he (dvd_mul_of_dvd_right hj (Q:PowerSeries ℝ))
  rw [mul_sub,sub_sub_sub_cancel_right] at h
  exact h

/-- A uniform bound that permits either sign of the truncated polynomial. -/
lemma lipschitz_fifth {u : ℝ} (hu : 1/2≤u) (x : ℝ) :
    |x-u|≤32*|x^5-u^5| := by
  let p := x^4+x^3*u+x^2*u^2+x*u^3+u^4
  have h : (1:ℝ)≤32*p := by
    have h₁ : (1/2:ℝ)^4≤u^4 := by gcongr
    unfold p
    nlinarith only [h₁,sq_nonneg (x^2+x*u),sq_nonneg (x*u+u^2),sq_nonneg (x^2)]
  rw [show x^5-u^5=(x-u)*p by unfold p;ring,abs_mul,
    abs_of_pos (by linarith : 0<p),mul_left_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) h

lemma u_bounds {u b c t : ℝ} (hb : 1≤b) (hb' : b≤32) (hc : 1≤c) (hc' : c≤16)
    (ht : 0≤t) (ht' : t≤1) (h : u^5*b=c*(1+t)) :
    1/2≤u ∧ u≤3 := by
  have hpos : 0<b := by linarith
  have ho : Odd (5:ℕ) := by decide
  constructor
  · apply ho.pow_le_pow.mp
    apply le_of_mul_le_mul_right _ hpos
    rw [h]
    nlinarith only [hb',hc,ht,mul_nonneg (by linarith : 0≤c) ht]
  apply ho.pow_le_pow.mp
  apply le_of_mul_le_mul_right _ hpos
  rw [h]
  nlinarith only [hb,hc',mul_le_mul_of_nonneg_left ht' (by linarith : 0≤c)]

lemma trunc_approximation {B G J : ℝ[X]} {z u N : ℝ} {k : ℕ}
    (hN : 1000≤N) (hz : 0≤z) (hz' : z≤1)
    (hB : mass B≤32) (hG : mass G≤16) (hJ : mass J≤N^3)
    (hb : 1≤B.eval z) (hu : 1/2≤u)
    (he : u^5*B.eval z=G.eval z*(1+z^k)) (hd : X^k ∣ J^5*B-G) :
    |J.eval z-u|≤N^18*z^k := by
  have hn : 1≤N := by linarith
  have hn₀ : 0<N := by linarith
  have hg := (mass_eval hz hz' G).trans hG
  have hmass : mass (J^5*B-G)≤(N^3)^5*32+16 := by
    apply (mass_sub _ _).trans
    refine add_le_add ((mass_mul _ _).trans ?_) hG
    exact mul_le_mul ((mass_pow _ _).trans (pow_le_pow_left₀ (mass_basic _) hJ _))
      hB (mass_basic _) (by positivity)
  have heq := (mass_tail hz hz' hd).trans
    (mul_le_mul_of_nonneg_right hmass (pow_nonneg hz k))
  rw [eval_sub,eval_mul,eval_pow] at heq
  have ht : |J.eval z^5-u^5|≤((N^3)^5*32+16+16)*z^k := by
    apply (le_mul_of_one_le_right (abs_nonneg _) hb).trans
    rw [← abs_of_pos (by linarith : 0<B.eval z),← abs_mul,sub_mul,he,
      show J.eval z^5*B.eval z-G.eval z*(1+z^k)=
        (J.eval z^5*B.eval z-G.eval z)-G.eval z*z^k by ring,add_mul]
    apply (abs_sub _ _).trans
    apply add_le_add heq
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz k)]
    exact mul_le_mul_of_nonneg_right hg (pow_nonneg hz k)
  apply (lipschitz_fifth hu _).trans
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤32)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz k)
  have h₁ := one_le_pow₀ hn (n:=15)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000) hN 3
  nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤N^15)]

end FifthApprox


namespace FifthApprox

lemma trace_scale {p n r : ℕ} {T : ℝ} (hp : 11≤p) (hn : n=p^3) (hr : p≤7*r)
    (ht : (p:ℝ)^(10*p^2)<T-1) :
    (n:ℝ)^200<T ∧ 2*(n:ℝ)^4*((5:ℝ)^n)^2<(T-1)^r := by
  have pn : 1000≤n := by have := Nat.pow_le_pow_left hp 3;omega
  have hp' : (11:ℝ)≤p := by exact_mod_cast hp
  have h₁ : (1:ℝ)≤p := by linarith
  have h₂ : 0<T-1 := lt_trans (by positivity : (0:ℝ)<(p:ℝ)^(10*p^2)) ht
  have hn₀ : 0<n := by omega
  constructor
  · have h₃ : 3*200≤10*p^2 := by have := Nat.pow_le_pow_left hp 2;omega
    rw [hn,Nat.cast_pow,← pow_mul]
    exact (pow_le_pow_right₀ h₁ h₃).trans_lt (lt_trans ht (by linarith))
  have hmain : 2*n^4*(5^n)^2<30^n := by
    have hsmall : 2*n^4≤n^5 := by
      rw [pow_succ' _ 4]
      exact Nat.mul_le_mul_right _ (by omega)
    apply (Nat.mul_le_mul_right _ hsmall).trans_lt
    by_contra! hle
    have hh := Nat.pow_le_pow_left hle 40
    have hh' : (n^5*(5^n)^2)^40<(30^n)^40 := by
      calc
        _ = n^200*(25^40)^n := by
          rw [mul_pow,show (25:ℕ)=5^2 by rfl]
          simp only [← pow_mul]
          ring
        _ ≤ 5^n*(25^40)^n := Nat.mul_le_mul_right _ (numerical_scale pn)
        _ = (5*25^40)^n := (mul_pow _ _ _).symm
        _ < (30^40)^n := Nat.pow_lt_pow_left (by decide) hn₀.ne'
        _ = _ := by rw [← pow_mul,← pow_mul,mul_comm 40]
    exact hh'.not_ge hh
  have h₃ : (30:ℝ)^n<(T-1)^r := by
    by_contra! hle
    have hx : ((30:ℝ)^n)^7<((T-1)^r)^7 := by
      calc
        _ = ((30:ℝ)^7)^n := by rw [← pow_mul,← pow_mul,mul_comm n]
        _ < ((11:ℝ)^10)^n := pow_lt_pow_left₀ (by norm_num) (by positivity) hn₀.ne'
        _ ≤ ((p:ℝ)^10)^n := by gcongr
        _ ≤ ((p:ℝ)^(10*p^2))^(r*7) := by
          rw [← pow_mul,← pow_mul]
          apply pow_le_pow_right₀ h₁
          nlinarith only [hn,Nat.mul_le_mul_left (p^2) hr]
        _ ≤ ((T-1)^r)^7 := by
          rw [← pow_mul (T-1)]
          exact pow_le_pow_left₀ (by positivity) ht.le _
    exact hx.not_ge (pow_le_pow_left₀ (by positivity) hle _)
  exact lt_trans (by exact_mod_cast hmain : 2*(n:ℝ)^4*((5:ℝ)^n)^2<(30:ℝ)^n) h₃

lemma tiny_norm {N r E : ℕ} (hn : 1000≤N) (hr : 4*r+22≤N) (he : 100*E≤99*N)
    {T s : ℝ} (hs : 0<s) (htu : s*T=1) (ht : (N:ℝ)^200<T) :
    ((5:ℝ)^N*N^(2*r+20)*s^N)*(5^N*N^(2*r+2)*T^E)<1 := by
  have hn' : 25≤(N:ℝ) := by exact_mod_cast (show 25≤N by omega)
  have hn₁ : 1≤(N:ℝ) := by linarith
  have h₁ : (1:ℝ)≤T := (one_le_pow₀ hn₁).trans ht.le
  have hT : 0<T := by linarith
  have h₂ : N≤(N-E)*100 := by omega
  have hx : ((5:ℝ)^N)^2*(N:ℝ)^(4*r+22)<T^(N-E) := by
    have hr' := pow_le_pow_right₀ hn₁ hr
    refine lt_of_le_of_lt (b:=((N:ℝ)^N)^2) ?_ ?_
    · rw [← pow_mul,mul_comm N 2,pow_mul,show (5:ℝ)^2=25 by norm_num,sq ((N:ℝ)^N)]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hn' _) hr' (by positivity) (by positivity)
    by_contra! h
    have hh : (((N:ℝ)^N)^2)^100<(T^(N-E))^100 := by
      calc
        _ = ((N:ℝ)^200)^N := by simp only [← pow_mul];ring
        _ < T^N := pow_lt_pow_left₀ ht (by positivity) (by omega)
        _ ≤ _ := by rw [← pow_mul T];exact pow_le_pow_right₀ h₁ h₂
    exact hh.not_ge (pow_le_pow_left₀ (by positivity) h 100)
  calc
    _ = ((5:ℝ)^N)^2*(N:ℝ)^(4*r+22)*(s^N*T^E) := by
      rw [show 4*r+22=(2*r+20)+(2*r+2) by omega,pow_add (N:ℝ)]
      ring
    _ < T^(N-E)*(s^N*T^E) := mul_lt_mul_of_pos_right hx (by positivity)
    _ = 1 := by
      rw [mul_left_comm,← pow_add,Nat.sub_add_cancel (by omega : E≤N),← mul_pow,htu,one_pow]

end FifthApprox


namespace FifthApprox
open Polynomial

lemma at_small {s U H n : ℝ} (hs : 0 ≤ s) (hs' : s≤1)
    (hh : 0≤H) (hn : 1000≤n)
    {P Q J : ℝ[X]} (hp : mass P≤H) (hq : mass Q≤H) (hj : mass J≤n^3)
    {N : ℕ} (hd : X^N ∣ P-Q*J) (hu : |J.eval s-U|≤n^18*s^N) :
    |P.eval s-U*Q.eval s|≤H*n^19*s^N := by
  have hn₀ : 0<n := by linarith
  have ht := mass_tail hs hs' hd
  rw [eval_sub,eval_mul] at ht
  have hsum : mass (P-Q*J)≤H+H*n^3 := by
    apply (mass_sub _ _).trans
    exact add_le_add hp ((mass_mul _ _).trans (mul_le_mul hq hj (mass_basic _) hh))
  have hc : 1+n^3+n^18≤n^19 := by
    have hn' : 1≤n := by linarith
    have h₁ : 1≤n^18 := one_le_pow₀ hn'
    have h₂ : n^3≤n^18 := pow_le_pow_right₀ hn' (by decide)
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left (by linarith : 3≤n) (by positivity : 0≤n^18)]
  calc
    _ = |(P.eval s-Q.eval s*J.eval s)+Q.eval s*(J.eval s-U)| := by congr 1;ring
    _ ≤ |P.eval s-Q.eval s*J.eval s|+|Q.eval s*(J.eval s-U)| := abs_add_le _ _
    _ ≤ (H+H*n^3)*s^N+H*(n^18*s^N) := by
      rw [abs_mul (Q.eval s)]
      exact add_le_add (ht.trans (mul_le_mul_of_nonneg_right hsum (by positivity)))
        (mul_le_mul ((mass_eval hs hs' Q).trans hq) hu (abs_nonneg _) hh)
    _ = H*(1+n^3+n^18)*s^N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hh) (by positivity)

lemma at_large {T s H n A : ℝ} {m E : ℕ}
    (ht : 1≤T) (hst : s*T=1) (ha : 0≤A) (hu : A*s^m≤3)
    (hh : 0≤H) (hn : 1000≤n)
    {P Q : ℝ[X]} (hp : mass P≤H) (hq : mass Q≤H)
    (hd : P.natDegree≤E) (he : Q.natDegree+2*m≤E) :
    |P.eval T-A*T^m*Q.eval T|≤H*n*T^E := by
  have ht₀ : 0<T := by linarith
  have heq : A*T^m=A*s^m*T^(2*m) := by
    rw [mul_comm 2 m,pow_mul,sq,← mul_assoc, mul_assoc A,← mul_pow,hst,one_pow,mul_one]
  have hl := (mass_big ht P hd).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have hr := (mass_big ht Q (le_refl _)).trans (mul_le_mul_of_nonneg_right hq (by positivity))
  apply (abs_sub _ _).trans
  rw [abs_mul (A*T^m),abs_of_nonneg (by positivity : 0≤A*T^m)]
  have hmul : A*T^m*|Q.eval T|≤3*H*T^E := by
    calc
      _ ≤ A*T^m*(H*T^Q.natDegree) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = A*s^m*H*T^(Q.natDegree+2*m) := by rw [heq,pow_add];ring
      _ ≤ 3*H*T^(Q.natDegree+2*m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hh) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht he) (by positivity)
  apply (add_le_add hl hmul).trans
  nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 4≤n)
    (by positivity : 0≤H*T^E)]

set_option maxHeartbeats 600000 in
lemma force_relation {s T : ℝ} {c : ℤ} {N m r E : ℕ} (hs : 0<s)
    (hs' : s<1) (ht : s*T=1) (hc : s+T=c)
    (hN : 1000≤N) (hT : (N:ℝ)^200<T) (hr : 4*r+22≤N) (he : 100*E≤99*N)
    {A : ℝ} (hA : Whole A) (ha : 0≤A) (hu : A*s^m≤3)
    {P Q J : ℝ[X]} (hpi : IntegralCoeffs P) (hqi : IntegralCoeffs Q)
    (hp : mass P≤(5:ℝ)^N*N^(2*r+1)) (hq : mass Q≤(5:ℝ)^N*N^(2*r+1))
    (hd : P.natDegree≤E) (hdeg : Q.natDegree+2*m≤E) (hj : mass J≤(N:ℝ)^3)
    (hdv : X^N ∣ P-Q*J) (happrox : |J.eval s-A*s^m|≤(N:ℝ)^18*s^N) :
    P.eval T=A*T^m*Q.eval T := by
  have hn : (1000:ℝ)≤N := by exact_mod_cast hN
  have h₁ : (1:ℝ)≤T := (one_le_pow₀ (by linarith : (1:ℝ)≤N)).trans hT.le
  have h₀ := at_small hs.le hs'.le (by positivity) hn hp hq hj hdv happrox
  have h₂ := at_large h₁ ht ha hu (by positivity) hn hp hq hd hdeg
  have hfi := hpi.sub (((IntegralCoeffs.constant hA).mul
    (IntegralCoeffs.variableX.pow m)).mul hqi)
  have h : (P-C A*X^m*Q).eval T=0 := by
    apply exact_at_large hs hs' ht hc hfi
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    apply lt_of_le_of_lt (mul_le_mul h₀ h₂ (abs_nonneg _) (by positivity))
    have hfinal := tiny_norm hN hr he hs ht hT
    rw [show 2*r+20=(2*r+1)+19 by omega,show 2*r+2=(2*r+1)+1 by omega,
      pow_add (N:ℝ) (2*r+1) 19,pow_succ (N:ℝ) (2*r+1)] at hfinal
    simpa only [mul_assoc] using hfinal
  simpa only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero] using h

end FifthApprox


namespace FifthApprox

open Polynomial

lemma jet_mul {A B C₁ p q : ℝ[X]} (hp : A*derivative p=B*p) (hq : A*derivative q=C₁*q) :
    A*derivative (p*q)=(B+C₁)*(p*q) := by
  rw [derivative_mul]
  linear_combination q*hp+p*hq

lemma jet_pow {A B p : ℝ[X]} (hp : A*derivative p=B*p) (n : ℕ) :
    A*derivative (p^n)=(n:ℝ[X])*B*p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact jet_mul ih hp

lemma beam (j : ℕ) : X*derivative (1+X^j:ℝ[X])=(j:ℝ[X])*X^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_add,derivative_one,zero_add,derivative_pow_succ,derivative_X,mul_one,
      map_add,map_one,C_eq_natCast,Nat.cast_succ,pow_succ]
    ring

lemma pair_jet {F : PowerSeries ℝ} {A B G H L : ℝ[X]}
    (hb : (B:PowerSeries ℝ)≠0) (hf : F≠0)
    (h : F^5*(B:PowerSeries ℝ)=(G:PowerSeries ℝ))
    (h₁ : A*derivative B=H*B) (h₂ : A*derivative G=L*G) :
    ((((5:ℝ[X])*A:ℝ[X]):PowerSeries ℝ))*(PowerSeries.derivative ℝ) F=
      ((L-H:ℝ[X]):PowerSeries ℝ)*F := by
  have h₁' := congrArg (fun p : ℝ[X] => (p:PowerSeries ℝ)) h₁
  have h₂' := congrArg (fun p : ℝ[X] => (p:PowerSeries ℝ)) h₂
  simp only [Polynomial.coe_mul] at h₁' h₂'
  have hd := congrArg (PowerSeries.derivative ℝ) h
  rw [Derivation.leibniz,PowerSeries.derivative_pow,PowerSeries.derivative_coe,
    PowerSeries.derivative_coe,smul_eq_mul,smul_eq_mul] at hd
  have h₅ : ((5:ℝ[X]):PowerSeries ℝ)=5 := by
    change Polynomial.coeToPowerSeries.ringHom (5:ℝ[X]) = 5
    rw [map_ofNat]
  rw [Polynomial.coe_mul,h₅,Polynomial.coe_sub]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 hf) hb)
  linear_combination (A:PowerSeries ℝ)*hd+h₂'-F^5*h₁'-(L:PowerSeries ℝ)*h

lemma preserve_order {F : PowerSeries ℝ} {D E P Q : ℝ[X]} {N : ℕ}
    (hf : ((X*D:ℝ[X]):PowerSeries ℝ)*(PowerSeries.derivative ℝ) F=(E:PowerSeries ℝ)*F)
    (h : (PowerSeries.X:PowerSeries ℝ)^N ∣ (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F) :
    (PowerSeries.X:PowerSeries ℝ)^N ∣ ((X*D*derivative P:ℝ[X]):PowerSeries ℝ)-
      ((X*D*derivative Q+E*Q:ℝ[X]):PowerSeries ℝ)*F := by
  let f := (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F
  have he : ((X*D:ℝ[X]):PowerSeries ℝ)*(PowerSeries.derivative ℝ) f =
      ((X*D*derivative P:ℝ[X]):PowerSeries ℝ)-
      ((X*D*derivative Q+E*Q:ℝ[X]):PowerSeries ℝ)*F := by
    unfold f
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
      PowerSeries.derivative_coe]
    simp only [Polynomial.coe_mul,Polynomial.coe_add] at hf ⊢
    linear_combination -(Q:PowerSeries ℝ)*hf
  rw [← he,Polynomial.coe_mul,Polynomial.coe_X,mul_right_comm]
  apply dvd_mul_of_dvd_left
  have hv : (PowerSeries.X:PowerSeries ℝ)^N ∣ f := h
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [← pow_one (PowerSeries.X:PowerSeries ℝ),PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_derivative,PowerSeries.X_pow_dvd_iff.mp hv _ hn,
      zero_mul]

end FifthApprox


namespace FifthApprox
open Polynomial

lemma euler_coeff (P : ℝ[X]) (n : ℕ) :
    (X*derivative P).coeff n=P.coeff n*(n:ℝ) := by
  cases n with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

lemma euler_degree (P : ℝ[X]) : (X*derivative P).natDegree≤P.natDegree := by
  by_cases h : P.natDegree=0
  · rw [derivative_of_natDegree_zero h,mul_zero,natDegree_zero,h]
  have hd := natDegree_derivative_le P
  have hx := natDegree_mul_le (p:=(X:ℝ[X])) (q:=derivative P)
  rw [natDegree_X] at hx
  omega

lemma degree_product {f g : ℝ[X]} {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree≤n) :
    (f*g).natDegree ≤ m+n := natDegree_mul_le.trans (Nat.add_le_add hf hg)

lemma step_top (P D E : ℝ[X]) {h : ℕ} (hd : D.natDegree≤h) (he : E.natDegree≤h) :
    (X*D*derivative P+E*P).coeff (h+P.natDegree)=
      (D.coeff h*P.natDegree+E.coeff h)*P.leadingCoeff := by
  rw [mul_comm X D,mul_assoc,coeff_add,
    coeff_mul_add_eq_of_natDegree_le hd (euler_degree P),
    coeff_mul_add_eq_of_natDegree_le he (le_refl P.natDegree),euler_coeff,coeff_natDegree]
  ring

/-- The top coefficient detects independence before evaluation. -/
lemma wedge_nonzero (P Q D E : ℝ[X]) {h N m : ℕ} (hp : P≠0) (hq : Q≠0)
    (hd : D.natDegree≤h) (he : E.natDegree≤h)
    (hd' : D.coeff h=5) (he' : E.coeff h=10*(m:ℝ)-N) (hn : ¬5 ∣ N) :
    P*(X*D*derivative Q+E*Q)-(X*D*derivative P)*Q ≠ 0 := by
  have h₁ (f : ℝ[X]) : (X*D*derivative f).natDegree≤h+f.natDegree := by
    rw [mul_comm X D,mul_assoc]
    exact degree_product hd (euler_degree _)
  have h₂ := natDegree_add_le_of_degree_le (h₁ Q) (degree_product he (le_refl Q.natDegree))
  have h₃ : (X*D*derivative P).coeff (h+P.natDegree)=(5:ℝ)*P.natDegree*P.leadingCoeff := by
    rw [mul_comm X D,mul_assoc,coeff_mul_add_eq_of_natDegree_le hd (euler_degree P),
      hd',euler_coeff,coeff_natDegree]
    ring
  intro hz
  have hx := congrArg (fun f : ℝ[X] => f.coeff (P.natDegree+(h+Q.natDegree))) (sub_eq_zero.mp hz)
  rw [coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) h₂,step_top Q D E hd he,
    hd',he',coeff_natDegree,show P.natDegree+(h+Q.natDegree)=h+P.natDegree+Q.natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (h₁ P) (le_refl Q.natDegree),h₃,coeff_natDegree] at hx
  have hc : (N:ℝ)=5*((Q.natDegree:ℝ)-P.natDegree+2*m) := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
    linear_combination -hx
  have hc' : (N:ℤ)=5*((Q.natDegree:ℤ)-P.natDegree+2*m) := by exact_mod_cast hc
  exact hn (by omega)

end FifthApprox


namespace FifthApprox

open Polynomial

lemma lift_order {T : ℝ} {f A : ℝ[X]} (ha : A.eval T≠0) (h₀ : f.eval T=0)
    {i : ℕ} (hf : (X-C T)^i ∣ f) (hd : (X-C T)^i ∣ A*derivative f) :
    (X-C T)^(i+1) ∣ f := by
  cases i with
  | zero =>
    rw [pow_one]
    exact dvd_iff_isRoot.mpr h₀
  | succ n =>
    let J := X-C T
    obtain ⟨g,hg⟩ := hf
    obtain ⟨k,hk⟩ := hd
    have hh : A*(C ((n:ℝ)+1)*g+J*derivative g)=J*k := by
      have hj : J≠0 := X_sub_C_ne_zero _
      apply mul_left_cancel₀ (pow_ne_zero n hj)
      rw [hg,derivative_mul,derivative_pow_succ,derivative_sub,derivative_X,derivative_C,sub_zero,
        pow_succ (X-C T) n] at hk
      unfold J
      linear_combination hk
    have hEval := congrArg (Polynomial.eval T) hh
    simp only [J,eval_mul,eval_add,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero] at hEval
    have he : g.eval T=0 := (mul_eq_zero.mp ((mul_eq_zero.mp hEval).resolve_left ha)).resolve_left
      (by positivity : (n:ℝ)+1≠0)
    obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr (show g.IsRoot T from he)
    exact ⟨v,by rw [hg,hv,pow_succ (X-C T) (n+1),mul_assoc]⟩

lemma wedge_order {T u : ℝ} {A E : ℝ[X]} (ha : A.eval T≠0)
    (P Q : ℕ → ℝ[X]) (hp : ∀ i, P (i+1)=A*derivative (P i))
    (hq : ∀ i, Q (i+1)=A*derivative (Q i)+E*Q i)
    {r : ℕ} (he : ∀ i≤r, (P i).eval T=u*(Q i).eval T) :
    (X-C T)^r ∣ P 0*Q 1-P 1*Q 0 := by
  let W := fun i j => P i*Q j-P j*Q i
  have eq (i j : ℕ) : A*derivative (W i j)=W (i+1) j+W i (j+1)-E*W i j := by
    unfold W
    rw [derivative_sub,derivative_mul,derivative_mul,hp i,hp j,hq i,hq j]
    ring
  have hd (n : ℕ) (i j : ℕ) (hi : i+n≤r+1) (hj : j+n≤r+1) : (X-C T)^n ∣ W i j := by
    induction n generalizing i j with
    | zero => rw [pow_zero];exact one_dvd _
    | succ n ih =>
      have h := ih i j (by omega) (by omega)
      refine lift_order ha ?_ h ?_
      · unfold W
        rw [eval_sub,eval_mul,eval_mul,he i (by omega),he j (by omega)]
        ring
      rw [eq]
      exact dvd_sub (dvd_add (ih (i+1) j (by omega) (by omega))
        (ih i (j+1) (by omega) (by omega))) (dvd_mul_of_dvd_right h _)
  exact hd r 0 1 (by omega) (by omega)

end FifthApprox


namespace FifthApprox

open Polynomial

lemma row_degree {D E P : ℝ[X]} {l h : ℕ}
    (hd : D.natDegree≤h) (he : E.natDegree≤h) (hp : P.natDegree≤l) :
    (X*D*derivative P+E*P).natDegree≤l+h := by
  rw [mul_comm X D,mul_assoc,add_comm l]
  exact natDegree_add_le_of_degree_le (degree_product hd ((euler_degree P).trans hp))
    (degree_product he hp)

lemma row_height {N : ℕ} {H : ℝ} (hN : 1000≤N)
    {D E P : ℝ[X]} (hd : mass D≤40) (he : mass E≤(16:ℝ)*N)
    (hp : P.natDegree<N) (hb : mass P≤H) : mass (X*D*derivative P+E*P)≤H*N^2 := by
  have hn : 1000≤(N:ℝ) := by exact_mod_cast hN
  have hh := (mass_basic P).trans hb
  rw [mul_comm X D,mul_assoc]
  apply (mass_add _ _).trans
  have h₁ : mass (D*(X*derivative P))≤40*(N*H) := by
    apply (mass_mul _ _).trans
    rw [mass_shift]
    exact mul_le_mul hd ((mass_deriv hp).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (mass_basic _) (by norm_num)
  have h₂ : mass (E*P)≤(16:ℝ)*N*H :=
    (mass_mul _ _).trans (mul_le_mul he hb (mass_basic _) (by positivity))
  apply (add_le_add h₁ h₂).trans
  nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 56≤(N:ℝ))
    (by positivity : 0≤(N:ℝ)*H)]

lemma row_integer {D E P : ℝ[X]} (hd : IntegralCoeffs D) (he : IntegralCoeffs E)
    (hp : IntegralCoeffs P) : IntegralCoeffs (X*D*derivative P+E*P) :=
  ((IntegralCoeffs.variableX.mul hd).mul hp.diff).add (he.mul hp)

lemma rows_induction {N h r l : ℕ} (hn : 1000≤N) (hdeg : l+r*h<N)
    {D E : ℝ[X]} (hdi : IntegralCoeffs D) (hei : IntegralCoeffs E)
    (hd : D.natDegree≤h) (he : E.natDegree≤h)
    (hdm : mass D≤40) (hem : mass E≤(16:ℝ)*N)
    (P : ℕ → ℝ[X]) (hi : IntegralCoeffs (P 0)) (hp : (P 0).natDegree≤l)
    (hs : mass (P 0)≤(5:ℝ)^N*N)
    (hrec : ∀ i, P (i+1)=X*D*derivative (P i)+E*P i)
    (i : ℕ) (hir : i≤r) :
    IntegralCoeffs (P i) ∧ (P i).natDegree≤l+i*h ∧
      mass (P i)≤(5:ℝ)^N*N^(2*i+1) := by
  induction i with
  | zero => simpa using And.intro hi (And.intro hp hs)
  | succ i ih =>
    obtain ⟨hii,hip,hih⟩ := ih (by omega)
    have ht := Nat.mul_le_mul_right h (show i≤r by omega)
    have hr : (P i).natDegree<N := by omega
    rw [hrec,Nat.succ_mul,← add_assoc,show 2*(i+1)+1=(2*i+1)+2 by omega,
      pow_add (N:ℝ) (2*i+1) 2,← mul_assoc ((5:ℝ)^N)]
    exact ⟨row_integer hdi hei hii,row_degree hd he hip,row_height hn hdm hem hr hih⟩

lemma rows_uniform {N h r l : ℕ} (hn : 1000≤N) {P : ℕ → ℝ[X]}
    (hP : ∀ i≤r, IntegralCoeffs (P i) ∧ (P i).natDegree≤l+i*h ∧
      mass (P i)≤(5:ℝ)^N*N^(2*i+1))
    (i : ℕ) (hi : i≤r) :
    IntegralCoeffs (P i) ∧ (P i).natDegree≤l+r*h ∧ mass (P i)≤(5:ℝ)^N*N^(2*r+1) := by
  obtain ⟨ha,hb,hc⟩ := hP i hi
  refine ⟨ha,hb.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right h hi)),hc.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1≤N) : 1≤(N:ℝ)) (by omega))
    (by positivity)

lemma wedge_bound (N : ℕ) (P Q : ℕ → ℝ[X])
    (hp : mass (P 0)≤(5:ℝ)^N*N) (hq : mass (Q 0)≤(5:ℝ)^N*N)
    (hp' : mass (P 1)≤(5:ℝ)^N*N^3) (hq' : mass (Q 1)≤(5:ℝ)^N*N^3) :
    mass (P 0*Q 1-P 1*Q 0)≤2*(N:ℝ)^4*((5:ℝ)^N)^2 := by
  apply (mass_sub _ _).trans
  have h₁ := (mass_mul _ _).trans (mul_le_mul hp hq' (mass_basic _) (by positivity))
  have h₂ := (mass_mul _ _).trans (mul_le_mul hp' hq (mass_basic _) (by positivity))
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end FifthApprox


namespace FifthApprox

open Polynomial

/- A common approximation with sufficiently small degree cannot persist
through all differentiated pairs. -/
set_option maxHeartbeats 1500000 in
theorem determinant_contradiction {N M m h r : ℕ}
    (hn : 1000≤N) (hm : 2*m≤M) (hr : 1≤r) (hr' : 4*r+22≤N)
    (he : 100*(M+r*h)≤99*N) (h5 : ¬ 5 ∣ N)
    {D E : ℝ[X]} (hdi : IntegralCoeffs D) (hei : IntegralCoeffs E)
    (hd : D.natDegree≤h) (hed : E.natDegree≤h)
    (hd' : D.coeff h=5) (he' : E.coeff h=10*(m:ℝ)-N)
    (hdm : mass D≤40) (hem : mass E≤(16:ℝ)*N)
    {s T A : ℝ} {c : ℤ} (hs : 0<s) (hs' : s<1) (ht : s*T=1) (hc : s+T=c)
    (hT : (N:ℝ)^200<T) (hT' : 2*(N:ℝ)^4*((5:ℝ)^N)^2<(T-1)^r)
    (hA : Whole A) (ha : 0≤A) (hu : A*s^m≤3) (hdt : D.eval T≠0)
    {F : PowerSeries ℝ} (hf : ((X*D:ℝ[X]):PowerSeries ℝ)*(PowerSeries.derivative ℝ) F=
      (E:PowerSeries ℝ)*F)
    {J : ℝ[X]} (hj : mass J≤(N:ℝ)^3)
    (hjd : (PowerSeries.X:PowerSeries ℝ)^N ∣ (J:PowerSeries ℝ)-F)
    (happrox : |J.eval s-A*s^m|≤(N:ℝ)^18*s^N)
    {P₀ Q₀ : ℝ[X]} (hp : P₀≠0) (hq : Q₀≠0)
    (hpi : IntegralCoeffs P₀) (hqi : IntegralCoeffs Q₀)
    (hpd : P₀.natDegree≤M) (hqd : Q₀.natDegree≤M-2*m)
    (hpm : mass P₀≤(5:ℝ)^N*N) (hqm : mass Q₀≤(5:ℝ)^N*N)
    (hpf : (PowerSeries.X:PowerSeries ℝ)^N ∣ (P₀:PowerSeries ℝ)-(Q₀:PowerSeries ℝ)*F) :
    False := by
  let P : ℕ → ℝ[X] := Nat.rec P₀ (fun _ f => X*D*derivative f)
  let Q : ℕ → ℝ[X] := Nat.rec Q₀ (fun _ f => X*D*derivative f+E*f)
  have pr (i : ℕ) : P (i+1)=X*D*derivative (P i) := rfl
  have qr (i : ℕ) : Q (i+1)=X*D*derivative (Q i)+E*Q i := rfl
  have hd₀ : IntegralCoeffs 0 := by intro i;rw [coeff_zero];exact Whole.zero
  have hp₁ := rows_induction (l:=M) (h:=h) (r:=r) hn (by omega) hdi hd₀ hd
    (by simp) hdm (by rw [mass_zero];positivity) P hpi hpd hpm (by intro i;rw [pr,zero_mul,add_zero])
  have hq₁ := rows_induction (l:=M-2*m) (h:=h) (r:=r) hn (by omega) hdi hei hd hed
    hdm hem Q hqi hqd hqm qr
  have hrow (i : ℕ) : (PowerSeries.X:PowerSeries ℝ)^N ∣
      (P i).toPowerSeries-(Q i).toPowerSeries*F := by
    induction i with
    | zero => exact hpf
    | succ i ih => exact preserve_order hf ih
  have hzero (i : ℕ) (hi : i≤r) : (P i).eval T=A*T^m*(Q i).eval T := by
    obtain ⟨h₁,h₂,h₃⟩ := rows_uniform hn hp₁ i hi
    obtain ⟨h₄,h₅,h₆⟩ := rows_uniform hn hq₁ i hi
    exact force_relation hs hs' ht hc hn hT hr' he hA ha hu h₁ h₄ h₃ h₆ h₂
      (by omega) hj (trunc_pair (hrow i) hjd) happrox
  have ht₁ : (1:ℝ)≤T := (one_le_pow₀
    (by exact_mod_cast (by omega : 1≤N) : (1:ℝ)≤N)).trans hT.le
  have hden : (X*D).eval T≠0 := by
    rw [eval_mul,eval_X]
    exact mul_ne_zero (by linarith) hdt
  have hw := wedge_order hden P Q pr qr hzero
  let W := P 0*Q 1-P 1*Q 0
  have hne : W≠0 := wedge_nonzero P₀ Q₀ D E hp hq hd hed hd' he' h5
  have hi : IntegralCoeffs W :=
    (hpi.mul (hq₁ 1 hr).1).sub ((hp₁ 1 hr).1.mul hqi)
  have hw₁ : (T-1)^r ≤ mass W := by
    apply (le_mul_of_one_le_right (pow_nonneg (sub_nonneg.mpr ht₁) r) (hi.leading hne)).trans
    exact mass_high_root ht₁ W hw
  have hw₂ := wedge_bound N P Q hpm hqm (hp₁ 1 hr).2.2 (hq₁ 1 hr).2.2
  exact hT'.not_ge (hw₁.trans hw₂)

end FifthApprox


namespace FifthApprox
open Polynomial

def face (i : ℕ) : ℝ[X] := 1+X^i

def shape (p a b c : ℕ) : ℝ[X] := (face 1)^a*(face p)^b*(face (p^2))^c

def lamp (i j k : ℕ) : ℝ[X] := X^i*face j*face k

def weight (p a b c : ℕ) : ℝ[X] :=
  C (a:ℝ)*lamp 1 p (p^2)+C ((b:ℝ)*p)*lamp p 1 (p^2)+C ((c:ℝ)*p^2)*lamp (p^2) 1 p

lemma face_lead (i : ℕ) (hi : i≠0) :
    (face i).natDegree ≤ i ∧ (face i).coeff i=1 := by
  unfold face
  exact ⟨natDegree_add_le_of_degree_le (by simp) (by simp),by simp [coeff_one,hi]⟩

lemma lamp_lead (i j k : ℕ) (hj : j≠0) (hk : k≠0) :
    (lamp i j k).natDegree ≤ i+j+k ∧ (lamp i j k).coeff (i+j+k)=1 := by
  obtain ⟨h₁,h₂⟩ := face_lead j hj
  obtain ⟨h₃,h₄⟩ := face_lead k hk
  have h₅ : (X^i:ℝ[X]).natDegree ≤ i := by simp
  have h₆ := degree_product h₅ h₁
  refine ⟨degree_product h₆ h₃,?_⟩
  unfold lamp
  rw [coeff_mul_add_eq_of_natDegree_le h₆ h₃,coeff_mul_add_eq_of_natDegree_le h₅ h₁,
    h₂,h₄,coeff_X_pow_self,one_mul,one_mul]

lemma weight_lead (p a b c : ℕ) (hp : p≠0) :
    let h := p^2+p+1
    (weight p a b c).natDegree≤h ∧
      (weight p a b c).coeff h=(a:ℝ)+b*(p:ℝ)+c*(p:ℝ)^2 := by
  have l₁ := lamp_lead 1 p (p^2) hp (pow_ne_zero _ hp)
  have l₂ := lamp_lead p 1 (p^2) one_ne_zero (pow_ne_zero _ hp)
  have l₃ := lamp_lead (p^2) 1 p one_ne_zero hp
  rw [show 1+p+p^2=p^2+p+1 by omega] at l₁
  rw [show p+1+p^2=p^2+p+1 by omega] at l₂
  rw [show p^2+1+p=p^2+p+1 by omega] at l₃
  dsimp only [weight]
  constructor
  · exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans l₁.1)
        ((natDegree_C_mul_le _ _).trans l₂.1)) ((natDegree_C_mul_le _ _).trans l₃.1)
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,l₁.2,l₂.2,l₃.2]
  simp

lemma face_int (i : ℕ) : IntegralCoeffs (face i) :=
  IntegralCoeffs.unity.add (IntegralCoeffs.variableX.pow _)

lemma lamp_int (i j k : ℕ) : IntegralCoeffs (lamp i j k) :=
  ((IntegralCoeffs.variableX.pow i).mul (face_int j)).mul (face_int k)

lemma weight_int (p a b c : ℕ) : IntegralCoeffs (weight p a b c) := by
  have h₂ : Whole ((b:ℝ)*p) := (Whole.nat b).mul (Whole.nat p)
  have h₃ : Whole ((c:ℝ)*p^2) := (Whole.nat c).mul (by rw [sq];exact (Whole.nat p).mul (Whole.nat p))
  exact (((IntegralCoeffs.constant (Whole.nat _)).mul (lamp_int _ _ _)).add
    ((IntegralCoeffs.constant h₂).mul (lamp_int _ _ _))).add
    ((IntegralCoeffs.constant h₃).mul (lamp_int _ _ _))

lemma face_mass (i : ℕ) : mass (face i)≤2 := by
  unfold face
  exact (mass_add _ _).trans (by rw [mass_one,mass_X_pow];norm_num)

lemma lamp_mass (i j k : ℕ) : mass (lamp i j k)≤4 := by
  have h := (mass_mul (X^i) (face j)).trans
    (mul_le_mul (le_of_eq (mass_X_pow i)) (face_mass j) (mass_basic _) (by norm_num))
  exact (mass_mul _ _).trans ((mul_le_mul h (face_mass k) (mass_basic _) (by norm_num)).trans
    (by norm_num))

lemma weight_mass (p a b c : ℕ) :
    mass (weight p a b c)≤4*((a:ℝ)+b*(p:ℝ)+c*(p:ℝ)^2) := by
  unfold weight
  apply (mass_add _ _).trans
  apply (add_le_add (mass_add _ _) le_rfl).trans
  rw [mass_scale,mass_scale,mass_scale,abs_of_nonneg (by positivity : 0≤(a:ℝ)),
    abs_of_nonneg (by positivity : 0≤(b:ℝ)*p),abs_of_nonneg (by positivity : 0≤(c:ℝ)*p^2)]
  nlinarith only [
    mul_le_mul_of_nonneg_left (lamp_mass 1 p (p^2)) (Nat.cast_nonneg a : 0≤(a:ℝ)),
    mul_le_mul_of_nonneg_left (lamp_mass p 1 (p^2)) (by positivity : 0≤(b:ℝ)*p),
    mul_le_mul_of_nonneg_left (lamp_mass (p^2) 1 p) (by positivity : 0≤(c:ℝ)*p^2)]

lemma shape_mass (p a b c : ℕ) : mass (shape p a b c)≤2^(a+b+c) := by
  have hp (i n : ℕ) : mass (face i^n)≤(2:ℝ)^n :=
    (mass_pow _ _).trans (pow_le_pow_left₀ (mass_basic _) (face_mass i) n)
  unfold shape
  rw [pow_add,pow_add]
  apply (mass_mul _ _).trans
  exact mul_le_mul ((mass_mul _ _).trans
    (mul_le_mul (hp _ _) (hp _ _) (mass_basic _) (by positivity))) (hp _ _)
    (mass_basic _) (by positivity)

lemma shape_eval (p a b c : ℕ) (s : ℝ) :
    (shape p a b c).eval s=(1+s)^a*(1+s^p)^b*(1+s^(p^2))^c := by
  simp [shape,face]

lemma shape_at_least (p a b c : ℕ) {s : ℝ} (hs : 0 ≤ s) : 1≤(shape p a b c).eval s := by
  have hh (i n : ℕ) : 1≤(1+s^i)^n := one_le_pow₀ (le_add_of_nonneg_right (pow_nonneg hs i))
  rw [shape_eval]
  simpa only [pow_one] using one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hh 1 a) (hh p b)) (hh (p^2) c)

end FifthApprox


namespace FifthApprox
open Polynomial

def triple (p : ℕ) : ℝ[X] := face 1*face p*face (p^2)

lemma triple_lead (p : ℕ) (hp : p≠0) :
    let h := p^2+p+1
    (triple p).natDegree≤h ∧ (triple p).coeff h=1 := by
  dsimp only [triple]
  rw [show p^2+p+1=1+p+p^2 by omega]
  have h₁ := face_lead 1 one_ne_zero
  have h₂ := face_lead p hp
  have h₃ := face_lead (p^2) (pow_ne_zero _ hp)
  have h₄ := degree_product h₁.1 h₂.1
  exact ⟨degree_product h₄ h₃.1,by
    rw [coeff_mul_add_eq_of_natDegree_le h₄ h₃.1,
      coeff_mul_add_eq_of_natDegree_le h₁.1 h₂.1,h₁.2,h₂.2,h₃.2,one_mul,one_mul]⟩

lemma shape_jet (p a b c : ℕ) : X*triple p*derivative (shape p a b c)=
    weight p a b c*shape p a b c := by
  have h₁ : X*triple p*derivative (face 1)=lamp 1 p (p^2)*face 1 := by
    unfold triple lamp
    rw [show derivative (face 1)=1 by simp [face],pow_one]
    ring
  have h₂ : X*triple p*derivative (face p)=C (p:ℝ)*lamp p 1 (p^2)*face p := by
    unfold triple lamp
    rw [C_eq_natCast]
    unfold face
    linear_combination ((1+X^1)*(1+X^p)*(1+X^(p^2)))*beam p
  have h₃ : X*triple p*derivative (face (p^2))=C ((p:ℝ)^2)*lamp (p^2) 1 p*face (p^2) := by
    unfold triple lamp
    rw [map_pow,C_eq_natCast]
    have h := beam (p^2)
    rw [Nat.cast_pow] at h
    unfold face
    linear_combination ((1+X^1)*(1+X^p)*(1+X^(p^2)))*h
  have hh := jet_mul (jet_mul (jet_pow h₁ a) (jet_pow h₂ b)) (jet_pow h₃ c)
  unfold shape weight
  rw [hh,map_mul,map_mul]
  simp only [C_eq_natCast]
  ring

lemma profile_data (p a b : ℕ) (hp : p≠0) (hp' : 11≤p) (hab : a+b=4) (hb' : b≤2)
    {N m : ℕ} (hn : N=p^3) (hm : (p-1)*(a+b*p+p^2)=10*m) :
    let h := p^2+p+1
    let D := C (5:ℝ)*triple p
    let E := weight p 0 a b-weight p a b 1
    IntegralCoeffs D ∧ IntegralCoeffs E ∧ D.natDegree≤h ∧ E.natDegree≤h ∧
    D.coeff h=5 ∧ E.coeff h=10*(m:ℝ)-N ∧ mass D≤40 ∧ mass E≤(16:ℝ)*N := by
  intro h D E
  have ht := triple_lead p hp
  have hl := weight_lead p 0 a b hp
  have hr := weight_lead p a b 1 hp
  have h₅ : Whole 5 := ⟨5,by norm_num⟩
  have hdi : IntegralCoeffs D := (IntegralCoeffs.constant h₅).mul
    (((face_int 1).mul (face_int p)).mul (face_int (p^2)))
  refine ⟨hdi,(weight_int _ _ _ _).sub (weight_int _ _ _ _),
    (natDegree_C_mul_le _ _).trans ht.1, (natDegree_sub_le _ _).trans (max_le hl.1 hr.1),?_,?_,?_,?_⟩
  · unfold D h;rw [coeff_C_mul,ht.2,mul_one]
  · unfold E h
    rw [coeff_sub,hl.2,hr.2,hn]
    have h₀ : ((p:ℝ)-1)*(a+(b:ℝ)*p+(p:ℝ)^2)=10*(m:ℝ) := by
      have h' := congrArg (fun n : ℕ => (n:ℝ)) hm
      rw [Nat.cast_mul,Nat.cast_sub (by omega)] at h'
      push_cast at h'
      exact h'
    push_cast
    linear_combination h₀
  · unfold D
    rw [mass_scale]
    have hh : mass (triple p)≤2^(1+1+1) := by
      simpa only [triple,shape,pow_one] using shape_mass p 1 1 1
    norm_num at hh ⊢
    linarith
  unfold E
  apply (mass_sub _ _).trans
  apply (add_le_add (weight_mass _ _ _ _) (weight_mass _ _ _ _)).trans
  have hhi : p^2+p+1≤N := by
    rw [hn]
    have hh : 3≤p := by omega
    nlinarith only [hh,Nat.mul_le_mul_right (p^2) hh,Nat.mul_le_mul_right p hh]
  have hhi' : (p:ℝ)^2+p+1≤N := by exact_mod_cast hhi
  have hab' : (a:ℝ)+b=4 := by exact_mod_cast hab
  have hb : (b:ℝ)+1≤4 := by exact_mod_cast (by omega : b+1≤4)
  have ha : (a:ℝ)≤4 := by exact_mod_cast (by omega : a≤4)
  push_cast
  nlinarith only [hhi',ha,mul_le_mul_of_nonneg_right hb (sq_nonneg (p:ℝ)),
    congrArg (fun x : ℝ => x*p) hab']

end FifthApprox


namespace FifthApprox
open Polynomial

lemma triple_pos (p : ℕ) {u : ℝ} (hu : 0≤u) : 0<(triple p).eval u := by
  simp only [triple,face,eval_mul,eval_add,eval_pow,eval_X,eval_one]
  positivity

lemma series_shape (p a b : ℕ) (F : PowerSeries ℝ)
    (hf : F^5*((1+PowerSeries.X)^a*(1+PowerSeries.X^p)^b*(1+PowerSeries.X^(p^2)))=
       (1+PowerSeries.X^p)^a*(1+PowerSeries.X^(p^2))^b) :
    F^5*(shape p a b 1:PowerSeries ℝ)=(shape p 0 a b:PowerSeries ℝ) := by
  simpa only [shape,face,pow_one,pow_zero,one_mul,Polynomial.coe_mul,
    Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X] using hf

lemma differential_shape (p a b : ℕ) {F : PowerSeries ℝ}
    (hF : PowerSeries.constantCoeff F=1)
    (hf : F^5*(shape p a b 1:PowerSeries ℝ)=(shape p 0 a b:PowerSeries ℝ)) :
    ((X*(C (5:ℝ)*triple p):ℝ[X]):PowerSeries ℝ)*PowerSeries.derivative ℝ F=
      ((weight p 0 a b-weight p a b 1:ℝ[X]):PowerSeries ℝ)*F := by
  have hb : (shape p a b 1:PowerSeries ℝ)≠0 := by
    rw [Ne,Polynomial.coe_eq_zero_iff]
    intro hz
    have := shape_at_least p a b 1 (le_refl (0:ℝ))
    rw [hz,eval_zero] at this
    norm_num at this
  have h₀ : F≠0 := by intro he;rw [he,map_zero] at hF;norm_num at hF
  rw [show X*(C (5:ℝ)*triple p)=(5:ℝ[X])*(X*triple p) by rw [map_ofNat];ring]
  exact pair_jet hb h₀ hf (shape_jet p a b 1) (shape_jet p 0 a b)

set_option maxHeartbeats 1600000 in
theorem large_gap {p a b m : ℕ} (hp : 11≤p) (hp₅ : ¬5 ∣ p)
    (ha : a+b=4) (hb : b≤2) (hm : (p-1)*(a+b*p+p^2)=10*m)
    (hm' : 100*(2*m)≤22*p^3)
    {s T A : ℝ} {c : ℤ} (hs : 0<s) (hs' : s<1) (ht : s*T=1) (hc : s+T=c)
    (hT : (p:ℝ)^(10*p^2)<T-1) (hA : Whole A) (h₀ : 0≤A)
    (he : (A*s^m)^5*((1+s)^a*(1+s^p)^b*(1+s^(p^2)))=
      (1+s^p)^a*(1+s^(p^2))^b*(1+s^(p^3))) : False := by
  let N := p^3
  let M := 79*N/100
  let r := p/5
  let h := p^2+p+1
  have pn : p≠0 := by omega
  obtain ⟨hn,hpr,_,hmd,hr⟩ := exponent_budget hp hp₅
  have hdeg : 100*(M+r*h)≤99*N := hmd
  have hN : 1000≤N := hn
  have hbad : ¬5 ∣ N := fun hz => hp₅ ((show Nat.Prime 5 by decide).dvd_of_dvd_pow hz)
  have hM : M<N := by unfold M;omega
  have hL : M-2*m<N := by omega
  have hm₀ : 2*m≤M := by unfold M N;omega
  have hml : 136*N≤100*((M+1)+(M-2*m+1)) := by unfold M N;omega
  have hri : 1≤r := by unfold r;omega
  obtain ⟨hx,hx'⟩ := trace_scale (n:=N) (r:=r) hp rfl hpr hT
  obtain ⟨F,hf,hfc,heq⟩ := make_series a b p (by omega) (by omega) pn
  have hseries := series_shape p a b F heq
  have hdif := differential_shape p a b hfc hseries
  obtain ⟨P,Q,hp',hq',hpi,hqi,hpd,hqd,hpm,hqm,hpf⟩ :=
    make_approximation hN hM hL hml F hfc hf
  let J := PowerSeries.trunc N F
  obtain ⟨hJ,hjd⟩ := truncated_data F (by omega : 0<N) (fun i => (hf i).1)
  let B := shape p a b 1
  let G := shape p 0 a b
  have hB : mass B≤32 := (shape_mass p a b 1).trans (by rw [ha];norm_num)
  have hG : mass G≤16 := (shape_mass p 0 a b).trans (by rw [zero_add,ha];norm_num)
  have hbe : 1≤B.eval s := shape_at_least p a b 1 hs.le
  have hge : 1≤G.eval s := shape_at_least p 0 a b hs.le
  have hval : (A*s^m)^5*B.eval s=G.eval s*(1+s^N) := by
    unfold B G N
    rw [shape_eval,shape_eval,pow_zero,pow_one,one_mul]
    exact he
  have hev (L : ℝ[X]) := (le_abs_self (L.eval s)).trans (mass_eval hs.le hs'.le L)
  have hu := u_bounds hbe ((hev B).trans hB) hge ((hev G).trans hG)
    (pow_nonneg hs.le N) (pow_le_one₀ hs.le hs'.le) hval
  have happ := trunc_approximation (N:=N) (by exact_mod_cast hN) hs.le hs'.le hB hG hJ
    hbe hu.1 hval (trunc_equation hseries hjd)
  obtain ⟨hdi,hei,hd,hed,hd',he',hdm,hem⟩ :=
    profile_data p a b pn hp ha hb (N:=N) rfl hm
  have ht' : 0<T := by
    have : 0≤(p:ℝ)^(10*p^2) := by positivity
    linarith
  have hdt : (C (5:ℝ)*triple p).eval T≠0 := by
    rw [eval_mul,eval_C]
    exact mul_ne_zero (by norm_num) (triple_pos p ht'.le).ne'
  exact determinant_contradiction (N:=N) (M:=M) (m:=m) (h:=h) (r:=r)
    hN hm₀ hri hr hdeg hbad hdi hei hd hed hd' he' hdm hem
    hs hs' ht hc hx hx' hA h₀ hu.2 hdt hdif hJ hjd happ hp' hq' hpi hqi hpd hqd hpm hqm hpf

end FifthApprox

namespace Ramified

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2_H1_R2

theorem exclude_large (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {x p : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 11≤p)
    (hx : 4≤x) (hp' : p^10≤x) (hd : p^3 ∣ x)
    (hs : ∀ j : ℕ, j≤5 → ∃ t : ℕ, V x (p^j)=x*(p^(2*j)*t^10)) : False := by
  have h₅ : ¬5 ∣ p := by
    intro h
    have hh := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h
    omega
  obtain ⟨a,b,m,ha,hb,hm,hm'⟩ := FifthApprox.choose_weights hl ho h₅
  obtain ⟨i,hi⟩ := ho.exists_bit1
  obtain ⟨z,t,hz,hz',ht,hpt,he⟩ := strong_inverse hx hp'
  let s := z^(p^2)
  let T := t^(p^2)
  have h₁ : s*T=1 := by unfold s T;rw [← mul_pow,ht,one_pow]
  have h₂ : 0<s := pow_pos hz _
  have h₃ : s<1 := pow_lt_one₀ hz.le hz' (pow_ne_zero _ hp.ne_zero)
  have h₄ : (p:ℝ)^(10*p^2)<T-1 := by
    rw [pow_mul]
    push_cast at hpt
    exact lt_sub_iff_add_lt.mpr (separated_pow (by positivity) hpt (pow_pos hp.pos _))
  let c := 2*((V x (p^2):ℤ)-1)
  have hc : s+T=c := by
    have h := trace_power V hv (by omega : 3≤x) he (p^2)
    apply mul_right_cancel₀ h₂.ne'
    unfold c
    rw [Int.cast_mul,Int.cast_ofNat]
    change 2*(((V x (p^2):ℤ)-1:ℤ):ℝ)*s=1+s^2 at h
    linear_combination h₁-h
  have h := layer_real V hv (by omega : 3≤x) hp ho hi hd hs hz he
  obtain ⟨u,hu⟩ := h 0 (by decide)
  obtain ⟨v,hv'⟩ := h 1 (by decide)
  obtain ⟨w,hw⟩ := h 2 (by decide)
  simp only [Nat.zero_add,pow_zero,pow_one] at hu
  simp only [pow_one] at hv'
  have hi' : FifthApprox.Whole ((p:ℝ)*(u:ℝ)^a*(v:ℝ)^b*w) :=
    ⟨(p:ℤ)*(u:ℤ)^a*(v:ℤ)^b*w,by push_cast;rfl⟩
  exact FifthApprox.large_gap hl h₅ ha hb hm hm' h₂ h₃ h₁ hc h₄ hi' (by positivity)
    (three_quotients hi ha hm s u v w hu hv' hw)

end Ramified


namespace Ramified
open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2_H1_R2

theorem fifth_witness : OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1.H2 := by
  intro g p hg hp ho hd
  obtain ⟨V,hv⟩ := realize
  by_contra hnone
  have hs := first_five_levels V hv hg hp ho hd hnone
  have hx := Nat.pow_le_pow_left hg 10
  have h₁ : p^3 ∣ g^10 :=
    dvd_trans (pow_dvd_pow p (by decide : 3≤10)) (pow_dvd_pow_of_dvd hd 10)
  by_cases hlarge : 11≤p
  · exact exclude_large V hv hp ho hlarge (by omega : 4≤g^10)
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) 10) h₁ hs
  have ht : ∀ q : Fin 11, q.val.Prime → Odd q.val → q.val=3 ∨ q.val=5 ∨ q.val=7 := by
    decide +kernel
  rcases ht ⟨p,by omega⟩ hp ho with h|h|h
  · change p=3 at h
    subst p
    obtain ⟨t,h₃⟩ := hs 1 (by decide)
    rw [pow_one] at h₃
    exact no_three (dvd_pow hd (by decide : (5:ℕ)≠0)) (rule_three V hv hg h₃)
  · change p=5 at h
    subst p
    exact exclude_five V hv (by omega : 9≤g^10) h₁ hs
  change p=7 at h
  subst p
  exact exclude_seven V hv hg hd hs

end Ramified


end TwoLogs
end

theorem omaChildProof1 : OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1.H2 := by
  exact TwoLogs.Ramified.fifth_witness

end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2.H2 :=
  OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
