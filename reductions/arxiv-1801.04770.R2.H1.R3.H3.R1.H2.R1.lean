import OMAReductions.R_arxiv_1801_04770_R2_H1_R3_H3_R1
import Mathlib

/-!
# The quartic 128 X⁴ − 127 Y² = 1 at a prime index

Descend from any nontrivial solution to the largest prime divisor p
of its odd Pell index. There are no ramified odd primes at the seed
256. Every prime q of the new multiplier satisfies q = ±1 mod p,
and the q-order of the multiplier is twice that of T_q(-255) + 255.

H1 is a finite sieve on a second-order recurrence. H2 asks only for
one prime with odd local order, for primes in the two surviving
classes. The converse to the infinite part is included.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385626
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378933 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-1801.04770.R2.lean (trace identities by @yuka30240)
-- Source: https://arxiv.org/abs/2603.05809 (motivation for sieving Pell indices)

namespace OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1
open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2

/-- The first-coordinate recurrence at 128. It suffices to sieve
j modulo 420 using the primes 3, 11, 13, 83, 631 and 1381. -/
def H1 : Prop :=
  ∀ F : ℕ → ℤ, F 0 = 1 → F 1 = 509 →
    (∀ j, F (j+2) = 510*F (j+1) - F j) →
    ∀ j t : ℕ, F j = (t:ℤ)^2 → (2*j+1)%840 = 1 ∨ (2*j+1)%840 = 839

/-- A single local witness in the prime-index case. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → (p%840 = 1 ∨ p%840 = 839) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (p ∣ q-1 ∨ p ∣ q+1) ∧
      (q:ℤ) ∣ 1 - (T ℤ (p:ℤ)).eval (-255) ∧
      Odd (((T ℤ (q:ℤ)).eval (-255) - (-255)).natAbs.factorization q)

section Trace

lemma trace_pair (x m n : ℤ) :
    let a := (T ℤ m).eval x
    let b := (T ℤ n).eval x
    let c := (T ℤ (m+n)).eval x
    let d := (T ℤ (m-n)).eval x
    (c-1)*(d-1) = (a-b)^2 ∧ (d-a*b)^2 = (a^2-1)*(b^2-1) := by
  have h₁ := trace_product x m n
  have h₂ := trace_product x (m+n) (m-n)
  rw [show m+n+(m-n) = m+m by ring, show m+n-(m-n) = n+n by ring] at h₂
  have h₃ := trace_product x m m
  have h₄ := trace_product x n n
  rw [sub_self,T_zero,eval_one] at h₃ h₄
  have he : (T ℤ (m+n)).eval x * (T ℤ (m-n)).eval x =
      ((T ℤ m).eval x)^2 + ((T ℤ n).eval x)^2 - 1 := by
    linarith only [h₂,h₃,h₄]
  dsimp only
  constructor
  · linear_combination he + h₁
  · linear_combination -he - (T ℤ (m-n)).eval x * h₁

lemma trace_sub {x z : ℤ} {m n : ℕ} (hmn : n ≤ m)
    (hm : z ∣ 1 - (T ℤ (m : ℤ)).eval x)
    (hn : z ∣ 1 - (T ℤ (n : ℤ)).eval x) :
    z ∣ 1 - (T ℤ ((m-n : ℕ) : ℤ)).eval x := by
  rw [Nat.cast_sub hmn]
  generalize ha : (T ℤ (m : ℤ)).eval x = a at hm
  generalize hb : (T ℤ (n : ℤ)).eval x = b at hn
  let d := (T ℤ ((m : ℤ)-n)).eval x
  have h := (trace_pair x m n).2
  rw [ha,hb] at h
  have h₁ : z ∣ a^2-1 := by
    rw [show a^2-1 = (1-a)*(-(a+1)) by ring]
    exact dvd_mul_of_dvd_left hm _
  have h₂ : z ∣ b^2-1 := by
    rw [show b^2-1 = (1-b)*(-(b+1)) by ring]
    exact dvd_mul_of_dvd_left hn _
  have h₃ : z ∣ d-a*b := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [h,sq z]
    exact mul_dvd_mul h₁ h₂
  change z ∣ 1-d
  rw [show 1-d = (1-a)+a*(1-b)-(d-a*b) by ring]
  exact dvd_sub (dvd_add hm (dvd_mul_of_dvd_right hn a)) h₃

lemma trace_gcd {x z : ℤ} (m n : ℕ)
    (hm : z ∣ 1 - (T ℤ (m : ℤ)).eval x)
    (hn : z ∣ 1 - (T ℤ (n : ℤ)).eval x) :
    z ∣ 1 - (T ℤ ((m.gcd n : ℕ) : ℤ)).eval x := by
  by_cases hm0 : m = 0
  · simpa [hm0] using hn
  by_cases hn0 : n = 0
  · simpa [hn0] using hm
  rcases le_total n m with h | h
  · rw [← Nat.gcd_sub_self_left h]
    exact trace_gcd (m-n) n (trace_sub h hm hn) hn
  · rw [← Nat.gcd_sub_self_right h]
    exact trace_gcd m (n-m) hm (trace_sub h hn hm)
termination_by m+n
decreasing_by all_goals omega

/-- First-order expansion around 1, over the integers and with no denominator. -/
lemma linear_term (x : ℤ) (n : ℕ) :
    ∃ u : ℤ, (T ℤ (n : ℤ)).eval x = 1 + (n : ℤ)^2 * (x-1) + (x-1)^2 * u := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,by simp⟩
  | one => exact ⟨0,by simp⟩
  | more n h₀ h₁ =>
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    push_cast at hv ⊢
    refine ⟨2*x*v-u+2*((n:ℤ)+1)^2,?_⟩
    rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,hu,hv]
    ring

lemma trace_mult (x : ℤ) (m n : ℕ) :
    (T ℤ ((m*n:ℕ) : ℤ)).eval x = (T ℤ (n : ℤ)).eval ((T ℤ (m : ℤ)).eval x) := by
  rw [Nat.cast_mul,mul_comm (m:ℤ),T_mul,eval_comp]

/-- At an odd prime q the q-th trace is the identity modulo q. -/
lemma trace_frobenius (x : ℤ) (q : ℕ) (hq : q.Prime) (ho : Odd q) :
    (q : ℤ) ∣ (T ℤ (q : ℤ)).eval x - x := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    have hlt := hq.two_le
    rw [Nat.odd_iff] at ho
    have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) h2
    omega
  have h := congrArg (Polynomial.eval (x : ZMod q))
    (Polynomial.Chebyshev.C_comp_two_mul_X (ZMod q) (q : ℤ))
  rw [eval_comp,eval_mul,eval_ofNat,eval_X,eval_mul,eval_ofNat,
    ← dickson_one_one_eq_chebyshev_C, dickson_one_one_zmod_p,eval_pow,eval_X,ZMod.pow_card] at h
  have h' := mul_left_cancel₀ hne h.symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  have he := eval_intCast_map (Int.castRingHom (ZMod q)) (T ℤ (q : ℤ)) x
  rw [map_T,Int.cast_id] at he
  exact he.symm.trans h'

end Trace


lemma odd_mod_two (x : ℤ) {n : ℕ} (ho : Odd n) :
    (2 : ℤ) ∣ (T ℤ (n : ℤ)).eval x - x := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show (2 : ℤ)*((k:ℤ)+1)+1 = (2*(k:ℤ)+1)+2 by ring,
      T_add_two,eval_sub,eval_mul,eval_mul,eval_ofNat,eval_X]
    obtain ⟨w,hw⟩ := ih
    refine ⟨x*(T ℤ (2*(k:ℤ)+1+1)).eval x - x - w,?_⟩
    linarith only [hw]

lemma neighbor_one (x : ℤ) {q : ℕ} (hq : q.Prime) (ho : Odd q) :
    ∃ m : ℕ, (m = q-1 ∨ m = q+1) ∧ (q : ℤ) ∣ 1 - (T ℤ (m : ℤ)).eval x := by
  have h := (trace_pair x q 1).1
  rw [T_one,eval_X] at h
  have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hd := dvd_pow (trace_frobenius x q hq ho) (by decide : (2 : ℕ) ≠ 0)
  rw [← h] at hd
  rcases hq'.dvd_or_dvd hd with h₁ | h₁
  · refine ⟨q+1, Or.inr rfl, ?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    simpa only [neg_sub] using (dvd_neg.mpr h₁)
  · refine ⟨q-1, Or.inl rfl, ?_⟩
    rw [Nat.cast_sub (show 1 ≤ q by have := hq.two_le; omega),Nat.cast_one]
    simpa only [neg_sub] using (dvd_neg.mpr h₁)

/-- A prime q no bigger than the odd prime index p can divide the
shifted trace only if it already divides the original shift. -/
lemma short_prime (x : ℤ) {p q : ℕ} (hp : p.Prime) (hop : Odd p)
    (hq : q.Prime) (hle : q ≤ p) (h : (q : ℤ) ∣ 1 - (T ℤ (p : ℤ)).eval x) :
    (q : ℤ) ∣ 1-x := by
  have add (hu : (q : ℤ) ∣ (T ℤ (p : ℤ)).eval x - x) : (q : ℤ) ∣ 1-x := by
    simpa only [sub_add_sub_cancel] using dvd_add h hu
  rcases hq.eq_two_or_odd with h2|ho
  · apply add
    rw [h2]
    exact odd_mod_two x hop
  rcases hle.eq_or_lt with he | ht
  · subst q
    exact add (trace_frobenius x p hp hop)
  obtain ⟨m,hm,hd⟩ := neighbor_one x hq (Nat.odd_iff.mpr ho)
  have hh : m ≠ 0 ∧ m < p := by
    have := hq.two_le
    rw [Nat.odd_iff] at hop
    omega
  have he := (Nat.coprime_of_lt_prime hh.1 hh.2 hp).gcd_eq_one
  have hz := trace_gcd p m h hd
  simpa only [he,Nat.cast_one,T_one,eval_X] using hz

lemma increasing (x : ℤ) (hx : 1 < x) (m : ℕ) :
    1 ≤ (T ℤ (m:ℤ)).eval x ∧ (T ℤ (m:ℤ)).eval x < (T ℤ ((m+1:ℕ):ℤ)).eval x := by
  induction m with
  | zero => simp [hx]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] at ih ⊢
    rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat]
    exact ⟨ih.1.trans ih.2.le,by nlinarith [ih.1,ih.2]⟩

lemma realize : ∃ V : ℕ → ℕ → ℕ, ∀ x n : ℕ, 3 ≤ x →
    (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1 := by
  refine ⟨fun x n => ((T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1).toNat,?_⟩
  intro x n hx
  exact Int.toNat_of_nonneg (by linarith [(increasing ((x:ℤ)-1) (by omega) n).1])

section Values

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma first_value {x : ℕ} (hx : 3 ≤ x) : V x 1 = x := by
  have h := hv x 1 hx
  simp only [Nat.cast_one,T_one,eval_X,sub_add_cancel] at h
  exact_mod_cast h

lemma mono_value {x : ℕ} (hx : 3 ≤ x) : StrictMono (V x) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h := (increasing ((x:ℤ)-1) (by omega) m).2
  have hu : (V x m : ℤ) < V x (m+1) := by
    rw [hv _ _ hx,hv _ _ hx]
    linarith only [h]
  exact_mod_cast hu

lemma le_value {x n : ℕ} (hx : 3 ≤ x) (hn : 0 < n) : x ≤ V x n := by
  exact (first_value V hv hx).symm.le.trans ((mono_value V hv hx).monotone hn)

lemma compose_value {x m : ℕ} (hx : 3 ≤ x) (hm : 0 < m) (n : ℕ) :
    V x (m*n) = V (V x m) n := by
  have h' := le_value V hv hx hm
  have he : (V x (m*n) : ℤ) = V (V x m) n := by
    rw [hv _ _ hx,hv _ _ (hx.trans h'), hv _ _ hx, add_sub_cancel_right,trace_mult]
  exact_mod_cast he

lemma odd_value {x n : ℕ} (hx : 3 ≤ x) (hn : Odd n) :
    (V x n : ℤ) = 1 - (T ℤ (n:ℤ)).eval ((1:ℤ)-x) := by
  have hno : Odd (n:ℤ) := by exact_mod_cast hn
  rw [hv _ _ hx,show (1:ℤ)-x = -((x:ℤ)-1) by ring,T_eval_neg,Int.negOnePow_odd _ hno]
  simp
  ring

lemma quotient_value {x n : ℕ} (hx : 3 ≤ x) (hn : Odd n) :
    ∃ u : ℕ, V x n = x*u ∧ (x:ℤ) ∣ (u:ℤ)-(n:ℤ)^2 := by
  obtain ⟨t,ht⟩ := linear_term (1-(x:ℤ)) n
  have he : (V x n : ℤ) = x*((n:ℤ)^2 - x*t) := by
    rw [odd_value V hv hx hn,ht]
    ring
  have hp : 0 ≤ (n:ℤ)^2 - x*t :=
    nonneg_of_mul_nonneg_right (he ▸ Nat.cast_nonneg (V x n)) (show (0:ℤ)<x by omega)
  refine ⟨((n:ℤ)^2 - x*t).toNat,?_,?_⟩
  · exact_mod_cast (show (V x n : ℤ) = x*((((n:ℤ)^2 - x*t).toNat : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg hp,he])
  · rw [Int.toNat_of_nonneg hp]
    exact ⟨-t,by ring⟩


lemma index_dvd {x m n : ℕ} (hx : 3 ≤ x) (hn : Odd n) (hm : m ∣ n) :
    V x m ∣ V x n := by
  obtain ⟨a,rfl⟩ := hm
  have h1 : 0 < m := (Odd.of_dvd_nat hn (dvd_mul_right m a)).pos
  rw [compose_value V hv hx h1]
  obtain ⟨t,ht,_⟩ := quotient_value V hv (hx.trans (le_value V hv hx h1))
    (Odd.of_dvd_nat hn (dvd_mul_left a m))
  exact ⟨t,ht⟩

end Values

lemma largest {n : ℕ} (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hne : n.primeFactors.Nonempty := ⟨r,hr.mem_primeFactors hd (by omega)⟩
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  exact ⟨p,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,
    fun q hq hqn => Finset.le_max' _ _ (hq.mem_primeFactors hqn (by omega))⟩

lemma split_power {u v w e : ℕ} (hc : u.Coprime v) (he : u*v = w^e) :
    ∃ t : ℕ, u = t^e := by
  apply exists_eq_pow_of_mul_eq_pow _ he
  change IsUnit (Nat.gcd u v)
  rw [hc.gcd_eq_one]
  exact isUnit_one


lemma divides_index {x u n q : ℕ} (hq : q.Prime) (hu : q ∣ u) (hx : q ∣ x)
    (h : (x:ℤ) ∣ (u:ℤ) - (n:ℤ)^2) : q ∣ n := by
  have hl : (q:ℤ) ∣ (u:ℤ) - (n:ℤ)^2 := dvd_trans (by exact_mod_cast hx) h
  have hq' : (q:ℤ) ∣ (u:ℤ) := by exact_mod_cast hu
  have hz : (q:ℤ) ∣ (n:ℤ)^2 := by
    simpa only [sub_sub_cancel] using dvd_sub hq' hl
  exact hq.dvd_of_dvd_pow (show q ∣ n^2 by exact_mod_cast hz)

section Rough

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

/-- All prime divisors at most p of the new multiplier at prime index p
are p itself, and this exception requires p to divide the seed. -/
lemma prime_multiplier {x p w : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hw : V x p = x*w) (hmod : (x:ℤ) ∣ (w:ℤ) - (p:ℤ)^2)
    {q : ℕ} (hq : q.Prime) (hle : q ≤ p) (hd : q ∣ w) : q = p ∧ q ∣ x := by
  have hd' : q ∣ V x p := by rw [hw]; exact dvd_mul_of_dvd_right hd _
  have hd'' : (q:ℤ) ∣ (V x p : ℤ) := by exact_mod_cast hd'
  rw [odd_value V hv hx ho] at hd''
  have hz := short_prime _ hp ho hq hle hd''
  rw [sub_sub_cancel] at hz
  have hqx : q ∣ x := by exact_mod_cast hz
  exact ⟨(Nat.prime_dvd_prime_iff_eq hq hp).mp (divides_index hq hd hqx hmod), hqx⟩

/-- At a divisor of the original index, the part of its multiplier
with no prime factor at most p is itself a full e-th power. -/
lemma clean_factor {x m n p u b w e : ℕ}
    (hx : 3 ≤ x) (hm : 0 < m) (hn : Odd n) (hmi : m ∣ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p)
    (hvalue : V x n = x*w^e) (hu : V x m = x*(b*u))
    (hb : ∀ q : ℕ, q.Prime → q ∣ b → q ≤ p)
    (hclean : ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u) :
    ∃ t : ℕ, u = t^e := by
  obtain ⟨r,rfl⟩ := hmi
  have hm' := hx.trans (le_value V hv hx hm)
  obtain ⟨R,hR,hmod⟩ := quotient_value V hv hm' (Odd.of_dvd_nat hn (dvd_mul_left r m))
  rw [compose_value V hv hx hm,hR,hu, mul_assoc] at hvalue
  have he : u*(b*R) = w^e := by
    rw [show u*(b*R) = b*u*R by ring]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) hvalue
  apply split_power _ he
  apply Nat.coprime_of_dvd'
  intro q hq hqu hqb
  exfalso
  refine hclean q hq ?_ hqu
  rcases hq.dvd_mul.mp hqb with hd | hd
  · exact hb q hq hd
  · have hd' : q ∣ V x m := by
      rw [hu]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqu b) x
    exact hmax q hq (dvd_mul_of_dvd_right (divides_index hq hd hd' hmod) m)

lemma prime_order {x p q j : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hq : q.Prime) (hle : p < q)
    (hd : q ∣ V x (p^(j+1))) (hf : ¬ q ∣ V x (p^j)) :
    (p^(j+1) ∣ q-1 ∨ p^(j+1) ∣ q+1) ∧ 2*p^(j+1) ≤ q+1 := by
  have hqo : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
  obtain ⟨m,hm,ht⟩ := neighbor_one (1-(x:ℤ)) hq hqo
  have hd' : (q:ℤ) ∣ (V x (p^(j+1)):ℤ) := by exact_mod_cast hd
  rw [odd_value V hv hx ho.pow] at hd'
  have hg := trace_gcd _ _ hd' ht
  obtain ⟨i, hi, hpow⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^(j+1)) m)
  have he : i=j+1 := by
    by_contra! h
    have hge : i ≤ j := by omega
    rw [hpow,← odd_value V hv hx ho.pow] at hg
    have hgi : q ∣ V x (p^i) := by exact_mod_cast hg
    exact hf (dvd_trans hgi (index_dvd V hv hx ho.pow (pow_dvd_pow p hge)))
  have hpm : p^(j+1) ∣ m := by
    have hg' := Nat.gcd_dvd_right (p^(j+1)) m
    rw [hpow,he] at hg'
    exact hg'
  refine ⟨hm.elim (fun h => Or.inl (h ▸ hpm)) (fun h => Or.inr (h ▸ hpm)),?_⟩
  have hm' : 0 < m ∧ m ≤ q+1 := by have := hq.two_le; omega
  have hme : Even m := by
    rw [Nat.odd_iff] at hqo
    exact ⟨m/2,by omega⟩
  obtain ⟨k,hk⟩ := hpm
  have hk' : 2 ≤ k := by
    have hkn : Odd (p^(j+1)) := ho.pow
    by_contra! hh
    interval_cases k
    · simp at hk; omega
    · simp at hk
      exact (Nat.not_even_iff_odd.mpr hkn) (hk ▸ hme)
  calc
    _ ≤ k*p^(j+1) := Nat.mul_le_mul_right _ hk'
    _ = m := (Nat.mul_comm _ _).trans hk.symm
    _ ≤ _ := hm'.2

end Rough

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

lemma smaller {A t u v : ℤ} (ha : 1 < A) (ht : t=A-1)
    (hu : 1 < u) (hv : 0 < v) (h : A*u^2-t*v^2=1) :
    0 < (2*A-1)*u-2*t*v ∧ (2*A-1)*u-2*t*v < u ∧ 0 < (2*A-1)*v-2*A*u := by
  have ht' : 0 < t := by omega
  have he : t*(v^2-u^2)=u^2-1 := by rw [ht] at h ⊢;linear_combination -h
  have hg : u < v := by
    by_contra! h₁
    have h₂ : v^2-u^2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hv.le h₁ 2)
    nlinarith only [he,hu,mul_nonpos_of_nonneg_of_nonpos ht'.le h₂]
  have hl : 2*t < u := by
    by_contra! h₁
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by omega : 0 ≤ u+1) (by omega : u+1 ≤ v) 2) ht'.le
    nlinarith only [he,h₂,ht',mul_le_mul_of_nonneg_right h₁ (by omega : 0 ≤ u)]
  have hs : 0 < 2*A-1 := by omega
  have h₁ : ((2*A-1)*u-2*t*v)*((2*A-1)*u+2*t*v)=u^2+4*t := by
    rw [ht] at h ⊢
    linear_combination 4*(A-1)*h
  have h₂ : ((2*A-1)*v-2*A*u)*((2*A-1)*v+2*A*u)=v^2-4*A := by
    rw [ht] at h
    linear_combination -4*A*h
  refine ⟨pos_of_mul_pos_left (h₁.symm ▸ (by positivity : 0 < u^2+4*t)) (by positivity),?_,?_⟩
  · have hh := mul_lt_mul_of_pos_left hg ht'
    rw [ht] at hh ⊢
    linarith
  apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (2*A-1)*v+2*A*u)
  rw [h₂]
  nlinarith only [ha,pow_le_pow_left₀ (by omega : 0 ≤ 2*A) (by omega : 2*A ≤ v) 2]

lemma orbit : ∃ F G : ℕ → ℤ, F 0 = 1 ∧ G 0 = 1 ∧
    ∀ i, F (i+1) = 255*F i + 254*G i ∧ G (i+1) = 256*F i + 255*G i := by
  let pair : ℕ → ℤ × ℤ := Nat.rec (1,1)
    (fun _ a => (255*a.1+254*a.2,256*a.1+255*a.2))
  exact ⟨fun i => (pair i).1,fun i => (pair i).2,rfl,rfl,fun i => ⟨rfl,rfl⟩⟩

section Orbit

variable (F G : ℕ → ℤ) (hf : F 0 = 1) (hg : G 0 = 1)
variable (hs : ∀ i, F (i+1) = 255*F i + 254*G i ∧ G (i+1) = 256*F i + 255*G i)
include hf hg hs

lemma pos_pair (j : ℕ) : 0 < F j ∧ 0 < G j := by
  induction j with
  | zero => simp [hf,hg]
  | succ j ih => rw [(hs j).1,(hs j).2];omega

lemma norm_pair (j : ℕ) : 128*(F j)^2-127*(G j)^2=1 := by
  induction j with
  | zero => norm_num [hf,hg]
  | succ j ih =>
    rw [(hs j).1,(hs j).2]
    linear_combination ih

lemma all_pairs {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (h : 128*u^2-127*v^2=1) : ∃ j, F j=u ∧ G j=v := by
  by_cases hh : u=1
  · have hv' : v=1 := by rw [hh] at h;nlinarith
    exact ⟨0,hf.trans hh.symm,hg.trans hv'.symm⟩
  have hl : 0 < 255*u - 254*v ∧ 255*u - 254*v < u ∧ 0 < 255*v - 256*u := by
    simpa only [show (2:ℤ)*128-1=255 by decide,show (2:ℤ)*127=254 by decide,show (2:ℤ)*128=256 by decide,show (256:ℤ)-1=255 by decide] using smaller (A:=128) (t:=127) (u:=u) (v:=v) (by decide) (by decide)
      (by omega) hv h
  have he : 128*(255*u-254*v)^2-127*(255*v-256*u)^2=1 := by linear_combination h
  obtain ⟨j,hj,hk⟩ := all_pairs hl.1 hl.2.2 he
  exact ⟨j+1,by rw [(hs j).1,hj,hk];ring,by rw [(hs j).2,hj,hk];ring⟩
termination_by u.toNat
decreasing_by omega

lemma traces (j : ℕ) :
    (T ℤ (j:ℤ)).eval 255 = 128*F j-127*G j ∧
    (T ℤ ((j:ℤ)+1)).eval 255 = 128*F j+127*G j := by
  induction j with
  | zero => norm_num [hf,hg]
  | succ j ih =>
    rw [Nat.cast_succ,show (j:ℤ)+1+1 = j+2 by ring,T_add_two,
      eval_sub,eval_mul,eval_mul,eval_ofNat,eval_X,ih.2,ih.1,(hs j).1,(hs j).2]
    constructor <;> ring

lemma trace_square (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    (j : ℕ) : (V 256 (2*j+1) : ℤ) = 256*(F j)^2 := by
  have h := (odd_trace_identities 255 j).1
  rw [(traces F G hf hg hs j).1,(traces F G hf hg hs j).2] at h
  rw [hv _ _ (by decide)]
  push_cast
  linarith only [h]

lemma recurrence : F 1 = 509 ∧ ∀ j, F (j+2) = 510*F (j+1) - F j := by
  constructor
  · rw [(hs 0).1,hf,hg];norm_num
  intro j
  rw [(hs (j+1)).1,(hs j).1,(hs j).2]
  ring

end Orbit

lemma away {p : ℕ} (hp : p.Prime) (ho : Odd p) : ¬ p ∣ 256 := by
  intro h
  have hd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^8 by exact h)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
  rw [Nat.odd_iff] at ho
  omega

section PrimeIndex

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma new_factor {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ u, V 256 p = 256*u ∧ (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u) := by
  have hx : 3 ≤ (256:ℕ) := by decide
  obtain ⟨u,hu,hmod⟩ := quotient_value V hv hx ho
  refine ⟨u,hu,?_⟩
  intro q hq hle hd
  obtain ⟨eq,hqg⟩ := prime_multiplier V hv hx hp ho hu hmod hq hle hd
  subst q
  exact away hp ho hqg

/-- Passing to a prime divisor of the odd index preserves the fourth
power condition when that prime is the largest one. -/
lemma descent {n x : ℕ} (hn : Odd n) (hbig : 1 < n) (hvalue : V 256 n = 256*x^4) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n ∧ ∃ t : ℕ, V 256 p = 256*t^4 := by
  obtain ⟨p,hp,hpn,hmax⟩ := largest hbig
  have ho := Odd.of_dvd_nat hn hpn
  obtain ⟨u,hu,hc⟩ := new_factor V hv hp ho
  obtain ⟨t,ht⟩ := clean_factor V hv (x:=256) (by decide) hp.pos hn hpn hmax hvalue
    (b:=1) (u:=u) (by simpa using hu) (fun _ hq h => (hq.not_dvd_one h).elim) hc
  exact ⟨p,hp,ho,hpn,t,by rw [hu,ht]⟩

lemma reflect_trace {p : ℕ} (ho : Odd p) :
    (V 256 p : ℤ) = 1 - (T ℤ (p:ℤ)).eval (-255) := by
  simpa only [show (1:ℤ)-((256:ℕ):ℤ) = -255 by decide] using
    odd_value V hv (x:=256) (by decide) ho

lemma order_eq {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hl : p < q) (hd : q ∣ V 256 p) :
    (V 256 p).factorization q =
    2 * ((T ℤ (q:ℤ)).eval (-255) - (-255)).natAbs.factorization q := by
  have hqo := hq.odd_of_ne_two (by have := hp.two_le; omega)
  have hqp : ¬ q ∣ p := fun h => hl.not_ge (Nat.le_of_dvd hp.pos h)
  simpa only [show (1:ℤ)-((256:ℕ):ℤ) = -255 by decide] using
    local_value V hv (x:=256) (by decide) ho hq hqo hqp (away hq hqo) hd

/-- The one-prime certificate is also necessary, even outside the sieve. -/
lemma local_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (∃ q : ℕ, q.Prime ∧ p < q ∧ (p ∣ q-1 ∨ p ∣ q+1) ∧
      (q:ℤ) ∣ 1 - (T ℤ (p:ℤ)).eval (-255) ∧
      Odd (((T ℤ (q:ℤ)).eval (-255) - (-255)).natAbs.factorization q)) ↔
      ¬ ∃ t : ℕ, V 256 p = 256*t^4 := by
  have hx : 3 ≤ (256:ℕ) := by decide
  constructor
  · rintro ⟨q,hq,hl,_,hd,hh⟩ ⟨t,ht⟩
    rw [← reflect_trace V hv ho] at hd
    have hm := order_eq V hv hp ho hq hl (by exact_mod_cast hd)
    have hq0 := away hq (hq.odd_of_ne_two (by have := hp.two_le; omega))
    rw [ht,drop_factor hq0,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hm
    rw [Nat.odd_iff] at hh
    omega
  intro h
  obtain ⟨u,hu,hc⟩ := new_factor V hv hp ho
  have hpos : 0 < u := by have := le_value V hv hx hp.pos; omega
  by_contra hw
  apply h
  suffices ∃ t : ℕ, u=t^4 by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,by rw [hu,ht]⟩
  apply reconstruct hpos
  intro q hq hqu
  have hl := lt_of_not_ge (fun hl => hc q hq hl hqu)
  have hd : q ∣ V 256 p := by rw [hu]; exact dvd_mul_of_dvd_right hqu _
  have hm := order_eq V hv hp ho hq hl hd
  have hq0 := away hq (hq.odd_of_ne_two (by have := hp.two_le; omega))
  have hpm : p ∣ q-1 ∨ p ∣ q+1 := by
    have he := prime_order V hv (j:=0) hx hp ho hq hl (by simpa using hd)
      (by simpa [first_value V hv hx] using hq0)
    simpa using he.1
  have hqz : (q:ℤ) ∣ 1 - (T ℤ (p:ℤ)).eval (-255) := by
    rw [← reflect_trace V hv ho]
    exact_mod_cast hd
  have he := fun hh => hw ⟨q,hq,hl,hpm,hqz,hh⟩
  rw [hu,drop_factor hq0] at hm
  obtain ⟨r,hr⟩ := Nat.not_odd_iff_even.mp he
  exact ⟨r,by rw [hm,hr];ring⟩

end PrimeIndex

lemma recover_square (F G : ℕ → ℤ) (hf : F 0 = 1) (hg : G 0 = 1)
    (hs : ∀ i, F (i+1) = 255*F i + 254*G i ∧ G (i+1) = 256*F i + 255*G i)
    (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {j t : ℕ} (ht : V 256 (2*j+1) = 256*t^4) : F j = (t:ℤ)^2 := by
  have he := trace_square F G hf hg hs V hv j
  rw [ht] at he
  push_cast at he
  have heq : (F j)^2 = ((t:ℤ)^2)^2 := by rw [← pow_mul]; norm_num;linarith only [he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with he'|he'
  · exact he'
  have := (pos_pair F G hf hg hs j).1
  nlinarith [sq_nonneg (t:ℤ)]

/-- The prime-index local obstruction follows back from the original quartic. -/
theorem converse : OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1.H2 → H2 := by
  intro h p hp ho _
  obtain ⟨V,hv⟩ := realize
  obtain ⟨F,G,hf,hg,hs⟩ := orbit
  apply (local_iff V hv hp ho).mpr
  rintro ⟨t,ht⟩
  obtain ⟨j,hj⟩ := ho
  rw [hj] at ht
  have ht' := recover_square F G hf hg hs V hv ht
  have hlt : 1 < F j := by
    have := hp.two_le
    cases j with
    | zero => omega
    | succ j => have := pos_pair F G hf hg hs j; rw [(hs j).1];omega
  have ht1 : 1 < t := by
    by_contra! hsmall
    have : (t:ℤ) ≤ 1 := by exact_mod_cast hsmall
    nlinarith [(Nat.cast_nonneg t : (0:ℤ) ≤ t)]
  apply h t (G j).toNat ht1
  have he := norm_pair F G hf hg hs j
  rw [ht',← pow_mul,show (2:ℕ)*2 = 4 by decide] at he
  have hcast : 127*((G j).toNat:ℤ)^2+1 = 128*(t:ℤ)^4 := by
    rw [Int.toNat_of_nonneg (pos_pair F G hf hg hs j).2.le]
    linarith only [he]
  exact_mod_cast hcast

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1.H2 := by
  intro sieve witness x y hx heq
  obtain ⟨F,G,hf,hg,hs⟩ := orbit
  obtain ⟨V,hv⟩ := realize
  have he : 127*(y:ℤ)^2+1 = 128*(x:ℤ)^4 := by exact_mod_cast heq
  have hx' : 1 < (x:ℤ)^2 := by
    have : 1 < (x:ℤ) := by exact_mod_cast hx
    nlinarith
  have h : 128*((x:ℤ)^2)^2-127*(y:ℤ)^2=1 := by rw [← pow_mul]; norm_num;linarith only [he]
  have hy : 0 < (y:ℤ) := by nlinarith [(Nat.cast_nonneg y : (0:ℤ) ≤ y)]
  obtain ⟨k,hk,_⟩ := all_pairs F G hf hg hs (by omega : 0 < (x:ℤ)^2) hy h
  have hk' : k ≠ 0 := by rintro rfl;omega
  have hval : V 256 (2*k+1) = 256*x^4 := by
    have hu := trace_square F G hf hg hs V hv k
    rw [hk,← pow_mul] at hu
    exact_mod_cast (show (V 256 (2*k+1):ℤ) = 256*(x:ℤ)^4 from hu)
  obtain ⟨p,hp,ho,_,t,ht⟩ := descent V hv ⟨k,rfl⟩ (by omega) hval
  have hr := recurrence F G hf hg hs
  have hsieve : p%840 = 1 ∨ p%840 = 839 := by
    obtain ⟨j,hj⟩ := ho
    rw [hj] at ht ⊢
    exact sieve F hf hr.1 hr.2 j t (recover_square F G hf hg hs V hv ht)
  exact (local_iff V hv hp ho).mp (witness p hp ho hsieve) ⟨t,ht⟩

end OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1
