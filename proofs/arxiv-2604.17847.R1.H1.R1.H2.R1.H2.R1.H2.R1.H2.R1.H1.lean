import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Goel. Reduced rank three is missing throughout the 301 to 600 branch

Source: Aradhya Goel, https://arxiv.org/abs/2604.17847 .
Credit: @pyaf for the original problem and @wispiANt for the rank lemmas.
@Nutcasey and @Antamansid (PR 251654) developed the earlier reductions,
including the multiplier-three screen for d up to 99. @para1lel
(PR 375514) used the same obstruction for two of the primes up to 300.
The multiplicative-order checker and 226 prime certificates come from
Justin Dehorty's Number Rosette proof in PR 384582. The Fibonacci
tables at https://mersennus.net/fibonacci/ supplied candidate factors.

The present calculation covers the next interval. The hypotheses force
d = (q+1)/2. Two early zeros and the divisibility of F_d leave nine pairs.
A prime of reduced rank three divides F_(3d) but does not divide F_d.
We check the quotient, so we need no bound on the prime itself. None of
the factors is 1 mod q. Thus the proposed coverage below q already fails
at 3. This proves the implication and does not assert an unconditional
missing multiplier above q.

In each primality certificate a full turn has length n-1. For each prime
divisor r of this length, the label has not returned at (n-1)/r.
Every exponent, prime factor and quotient equality is checked in Lean.
-/

namespace RosetteOrder

/-- Exponent read in radix 16. The bound is checked in the certificate. -/
def walk (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, t => ((walk n b h (t/16))^16 * b^(t%16)) % n

lemma walk_spec (n b h t : ℕ) (ht : t < 16^h) :
    (walk n b h t : ZMod n) = (b : ZMod n)^t := by
  induction h generalizing t with
  | zero =>
    simp only [pow_zero] at ht
    have he : t = 0 := by omega
    simp [he, walk]
  | succ h ih =>
    have hv : t/16 < 16^h := by
      rw [pow_succ] at ht
      omega
    rw [walk, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ hv,
        ← pow_mul, ← pow_add, show t/16*16+t%16=t by omega]

/-- Support and multiplicities are separate. -/
def vol (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun x => x.1^x.2).prod

lemma in_support {n q : ℕ} {xs : List (ℕ × ℕ)}
    (hq : q.Prime) (hc : ∀ x ∈ xs, Nat.Prime x.1)
    (hn : vol xs = n) (hd : q ∣ n) : ∃ x ∈ xs, x.1 = q := by
  rw [← hn, vol] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact ⟨x, hx, (Nat.prime_dvd_prime_iff_eq hq (hc x hx) |>.mp
    (hq.dvd_of_dvd_pow hqr)).symm⟩

def traceOK (n b h : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  1 < n && n-1 < 16^h && vol xs == n-1 &&
    walk n b h (n-1) == 1 &&
    xs.all fun x => walk n b h ((n-1)/x.1) != 1

def Full (n b : ℕ) : Prop := n.Prime ∧ orderOf (b : ZMod n) = n-1

theorem complete (n b h : ℕ) (xs : List (ℕ × ℕ))
    (hc : ∀ x ∈ xs, Nat.Prime x.1) (ok : traceOK n b h xs = true) :
    Full n b := by
  simp only [traceOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hn,hl⟩,hv⟩,hw⟩,hes⟩ := ok
  have whole : (b : ZMod n)^(n-1) = 1 := by
    rw [← walk_spec n b h _ hl,hw,Nat.cast_one]
  have proper : ∀ q : ℕ, q.Prime → q ∣ n-1 → (b : ZMod n)^((n-1)/q) ≠ 1 := by
    intro q hq hd hr
    obtain ⟨x,hx,rfl⟩ := in_support hq hc hv hd
    have hl' := (Nat.div_le_self (n-1) x.1).trans_lt hl
    rw [← walk_spec n b h _ hl'] at hr
    apply hes x hx
    rw [← Nat.cast_one (R := ZMod n),ZMod.natCast_eq_natCast_iff'] at hr
    have hh : 0 < h := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, pow_zero] at hl
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [walk,Nat.mod_mod,Nat.mod_eq_of_lt hn] at hr
    exact hr
  exact ⟨lucas_primality n _ whole proper,
    orderOf_eq_of_pow_and_pow_div_prime (Nat.sub_pos_of_lt hn) whole proper⟩
end RosetteOrder

namespace RosetteOrder
def ProperList (xs : List (ℕ × ℕ)) : Prop := ∀ x ∈ xs, Nat.Prime x.1
theorem stop : ProperList [] := by simp [ProperList]
theorem branch {p : ℕ} (h : Nat.Prime p) (e : ℕ) {xs : List (ℕ × ℕ)}
    (tail : ProperList xs) : ProperList ((p,e)::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h'
  · exact h
  · exact tail _ h'

end RosetteOrder

namespace ReducedReturn
open OMA.S_arxiv_2604_17847 OMA.R_arxiv_2604_17847_R1_H1_R1 RosetteOrder

private theorem half {q d : ℕ} (hhi : q ≤ 600) (hq : q%4=1)
    (ho : Odd d) (hd : 99 < d) (hdiv : d ∣ q+1) : d = q/2+1 := by
  obtain ⟨t, ht⟩ := hdiv
  have hodd := Nat.odd_iff.mp ho
  have htop : t ≤ 5 := by
    by_contra! hh
    have : 101*6 ≤ d*t := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases t <;> omega

private def possible (q : ℕ) : Bool :=
  decide (300 < q) && q%4 == 1 && decide q.Prime &&
  Nat.fib (q/2+1) % q == 0 && Nat.fib 31 % q != 0 && Nat.fib 59 % q != 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem all_rows :
    ∀ a : Fin 601, possible a.val = true →
      a.val=313 ∨ a.val=317 ∨ a.val=337 ∨ a.val=373 ∨ a.val=397 ∨
      a.val=433 ∨ a.val=457 ∨ a.val=577 ∨ a.val=593 := by decide +kernel

private theorem rows {q d : ℕ} (hlo : 300 < q) (hhi : q ≤ 600) (hp : q.Prime)
    (hq : q%4=1) (ho : Odd d) (hr : d = rankOfApparition q) (hdiv : d ∣ q+1)
    (hd : 99 < d) :
    q=313 ∨ q=317 ∨ q=337 ∨ q=373 ∨ q=397 ∨ q=433 ∨ q=457 ∨ q=577 ∨ q=593 := by
  have hqf := fib_at_rank q
  rw [←hr, half hhi hq ho hd hdiv] at hqf
  have no (m : ℕ) (hm : 0 < m) (hs : m ≤ 99) : Nat.fib m % q ≠ 0 := by
    intro hz
    have he : rankOfApparition q ≤ m :=
      Nat.sInf_le (s:={k | 0<k ∧ q ∣ Nat.fib k}) ⟨hm,Nat.dvd_of_mod_eq_zero hz⟩
    omega
  apply all_rows ⟨q,by omega⟩
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨hlo,hq⟩,hp⟩,Nat.mod_eq_zero_of_dvd hqf⟩,no 31 (by decide) (by decide)⟩,
    no 59 (by decide) (by decide)⟩

private theorem quotient_dvd {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hr : rankOfApparition p / (rankOfApparition p).gcd d = 3) :
    p ∣ Nat.fib (d*3) / Nat.fib d := by
  have ht : p ∣ Nat.fib (d*3) := (normalized_rank_test hd).mpr (hr.symm ▸ dvd_refl 3)
  have hs : ¬ p ∣ Nat.fib d := by
    intro h
    have hx := (normalized_rank_test (b:=p) (t:=1) hd).mp (by simpa using h)
    rw [hr] at hx
    exact (by decide : ¬ (3:ℕ) ∣ 1) hx
  have hdiv := Nat.fib_dvd d (d*3) (dvd_mul_right _ _)
  have h := hp.dvd_mul.mp (show p ∣ Nat.fib d * (Nat.fib (d*3) / Nat.fib d) by
    rw [Nat.mul_div_cancel' hdiv]; exact ht)
  exact h.resolve_left hs

private theorem row (q d : ℕ) (xs : List (ℕ × ℕ)) (h : ProperList xs)
    (cert : vol xs = Nat.fib (d*3) / Nat.fib d ∧ (xs.all fun x => x.1 % q != 1) = true)
    {p : ℕ} (hp : p.Prime) (hq : 1 < q) (ha : p ≡ 1 [MOD q])
    (hd : p ∣ Nat.fib (d*3) / Nat.fib d) : False := by
  obtain ⟨x,hx,hxp⟩ := in_support hp h cert.1 hd
  have hh := List.all_eq_true.mp cert.2 x hx
  have hm : p%q = 1%q := ha
  rw [Nat.mod_eq_of_lt hq] at hm
  exact (bne_iff_ne.mp hh) (hxp ▸ hm)

end ReducedReturn

namespace ReducedReturn
open OMA.S_arxiv_2604_17847 RosetteOrder

-- Each node uses a complete multiplicative orbit at the claimed prime.
private theorem c0 : Nat.Prime 2 := Nat.prime_two

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c1 : Nat.Prime 3 :=
  (complete 3 2 1 _ (branch c0 1 stop) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c2 : Nat.Prime 5 :=
  (complete 5 2 1 _ (branch c0 2 stop) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c3 : Nat.Prime 7 :=
  (complete 7 3 1 _ (branch c0 1 (branch c1 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c4 : Nat.Prime 11 :=
  (complete 11 2 1 _ (branch c0 1 (branch c2 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c5 : Nat.Prime 13 :=
  (complete 13 2 1 _ (branch c0 2 (branch c1 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c6 : Nat.Prime 17 :=
  (complete 17 3 2 _ (branch c0 4 stop) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c7 : Nat.Prime 19 :=
  (complete 19 2 2 _ (branch c0 1 (branch c1 2 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c8 : Nat.Prime 23 :=
  (complete 23 5 2 _ (branch c0 1 (branch c4 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c9 : Nat.Prime 29 :=
  (complete 29 2 2 _ (branch c0 2 (branch c3 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c10 : Nat.Prime 31 :=
  (complete 31 3 2 _ (branch c0 1 (branch c1 1 (branch c2 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c11 : Nat.Prime 37 :=
  (complete 37 2 2 _ (branch c0 2 (branch c1 2 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c12 : Nat.Prime 41 :=
  (complete 41 6 2 _ (branch c0 3 (branch c2 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c13 : Nat.Prime 43 :=
  (complete 43 3 2 _ (branch c0 1 (branch c1 1 (branch c3 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c14 : Nat.Prime 47 :=
  (complete 47 5 2 _ (branch c0 1 (branch c8 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c15 : Nat.Prime 53 :=
  (complete 53 2 2 _ (branch c0 2 (branch c5 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c16 : Nat.Prime 59 :=
  (complete 59 2 2 _ (branch c0 1 (branch c9 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c17 : Nat.Prime 61 :=
  (complete 61 2 2 _ (branch c0 2 (branch c1 1 (branch c2 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c18 : Nat.Prime 67 :=
  (complete 67 2 2 _ (branch c0 1 (branch c1 1 (branch c4 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c19 : Nat.Prime 71 :=
  (complete 71 7 2 _ (branch c0 1 (branch c2 1 (branch c3 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c20 : Nat.Prime 73 :=
  (complete 73 5 2 _ (branch c0 3 (branch c1 2 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c21 : Nat.Prime 79 :=
  (complete 79 3 2 _ (branch c0 1 (branch c1 1 (branch c5 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c22 : Nat.Prime 83 :=
  (complete 83 2 2 _ (branch c0 1 (branch c12 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c23 : Nat.Prime 89 :=
  (complete 89 3 2 _ (branch c0 3 (branch c4 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c24 : Nat.Prime 97 :=
  (complete 97 5 2 _ (branch c0 5 (branch c1 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c25 : Nat.Prime 101 :=
  (complete 101 2 2 _ (branch c0 2 (branch c2 2 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c26 : Nat.Prime 103 :=
  (complete 103 5 2 _ (branch c0 1 (branch c1 1 (branch c6 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c27 : Nat.Prime 107 :=
  (complete 107 2 2 _ (branch c0 1 (branch c15 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c28 : Nat.Prime 109 :=
  (complete 109 6 2 _ (branch c0 2 (branch c1 3 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c29 : Nat.Prime 113 :=
  (complete 113 3 2 _ (branch c0 4 (branch c3 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c30 : Nat.Prime 127 :=
  (complete 127 3 2 _ (branch c0 1 (branch c1 2 (branch c3 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c31 : Nat.Prime 131 :=
  (complete 131 2 2 _ (branch c0 1 (branch c2 1 (branch c5 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c32 : Nat.Prime 137 :=
  (complete 137 3 2 _ (branch c0 3 (branch c6 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c33 : Nat.Prime 149 :=
  (complete 149 2 2 _ (branch c0 2 (branch c11 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c34 : Nat.Prime 157 :=
  (complete 157 5 2 _ (branch c0 2 (branch c1 1 (branch c5 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c35 : Nat.Prime 163 :=
  (complete 163 2 2 _ (branch c0 1 (branch c1 4 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c36 : Nat.Prime 173 :=
  (complete 173 2 2 _ (branch c0 2 (branch c13 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c37 : Nat.Prime 179 :=
  (complete 179 2 2 _ (branch c0 1 (branch c23 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c38 : Nat.Prime 181 :=
  (complete 181 2 2 _ (branch c0 2 (branch c1 2 (branch c2 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c39 : Nat.Prime 193 :=
  (complete 193 5 2 _ (branch c0 6 (branch c1 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c40 : Nat.Prime 197 :=
  (complete 197 2 2 _ (branch c0 2 (branch c3 2 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c41 : Nat.Prime 199 :=
  (complete 199 3 2 _ (branch c0 1 (branch c1 2 (branch c4 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c42 : Nat.Prime 211 :=
  (complete 211 2 2 _ (branch c0 1 (branch c1 1 (branch c2 1 (branch c3 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c43 : Nat.Prime 229 :=
  (complete 229 6 2 _ (branch c0 2 (branch c1 1 (branch c7 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c44 : Nat.Prime 239 :=
  (complete 239 7 2 _ (branch c0 1 (branch c3 1 (branch c6 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c45 : Nat.Prime 257 :=
  (complete 257 3 3 _ (branch c0 8 stop) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c46 : Nat.Prime 263 :=
  (complete 263 5 3 _ (branch c0 1 (branch c31 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c47 : Nat.Prime 283 :=
  (complete 283 3 3 _ (branch c0 1 (branch c1 1 (branch c14 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c48 : Nat.Prime 293 :=
  (complete 293 2 3 _ (branch c0 2 (branch c20 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c49 : Nat.Prime 307 :=
  (complete 307 5 3 _ (branch c0 1 (branch c1 2 (branch c6 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c50 : Nat.Prime 311 :=
  (complete 311 17 3 _ (branch c0 1 (branch c2 1 (branch c10 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c51 : Nat.Prime 347 :=
  (complete 347 2 3 _ (branch c0 1 (branch c36 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c52 : Nat.Prime 349 :=
  (complete 349 2 3 _ (branch c0 2 (branch c1 1 (branch c9 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c53 : Nat.Prime 359 :=
  (complete 359 7 3 _ (branch c0 1 (branch c37 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c54 : Nat.Prime 367 :=
  (complete 367 6 3 _ (branch c0 1 (branch c1 1 (branch c17 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c55 : Nat.Prime 379 :=
  (complete 379 2 3 _ (branch c0 1 (branch c1 3 (branch c3 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c56 : Nat.Prime 389 :=
  (complete 389 2 3 _ (branch c0 2 (branch c24 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c57 : Nat.Prime 419 :=
  (complete 419 2 3 _ (branch c0 1 (branch c4 1 (branch c7 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c58 : Nat.Prime 421 :=
  (complete 421 2 3 _ (branch c0 2 (branch c1 1 (branch c2 1 (branch c3 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c59 : Nat.Prime 433 :=
  (complete 433 5 3 _ (branch c0 4 (branch c1 3 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c60 : Nat.Prime 443 :=
  (complete 443 2 3 _ (branch c0 1 (branch c5 1 (branch c6 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c61 : Nat.Prime 461 :=
  (complete 461 2 3 _ (branch c0 2 (branch c2 1 (branch c8 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c62 : Nat.Prime 479 :=
  (complete 479 13 3 _ (branch c0 1 (branch c44 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c63 : Nat.Prime 569 :=
  (complete 569 3 3 _ (branch c0 3 (branch c19 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c64 : Nat.Prime 593 :=
  (complete 593 3 3 _ (branch c0 4 (branch c11 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c65 : Nat.Prime 613 :=
  (complete 613 2 3 _ (branch c0 2 (branch c1 2 (branch c6 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c66 : Nat.Prime 617 :=
  (complete 617 3 3 _ (branch c0 3 (branch c3 1 (branch c4 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c67 : Nat.Prime 619 :=
  (complete 619 2 3 _ (branch c0 1 (branch c1 1 (branch c26 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c68 : Nat.Prime 631 :=
  (complete 631 3 3 _ (branch c0 1 (branch c1 2 (branch c2 1 (branch c3 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c69 : Nat.Prime 653 :=
  (complete 653 2 3 _ (branch c0 2 (branch c35 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c70 : Nat.Prime 659 :=
  (complete 659 2 3 _ (branch c0 1 (branch c3 1 (branch c14 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c71 : Nat.Prime 661 :=
  (complete 661 2 3 _ (branch c0 2 (branch c1 1 (branch c2 1 (branch c4 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c72 : Nat.Prime 701 :=
  (complete 701 2 3 _ (branch c0 2 (branch c2 2 (branch c3 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c73 : Nat.Prime 719 :=
  (complete 719 11 3 _ (branch c0 1 (branch c53 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c74 : Nat.Prime 727 :=
  (complete 727 5 3 _ (branch c0 1 (branch c1 1 (branch c4 2 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c75 : Nat.Prime 761 :=
  (complete 761 6 3 _ (branch c0 3 (branch c2 1 (branch c7 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c76 : Nat.Prime 773 :=
  (complete 773 2 3 _ (branch c0 2 (branch c39 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c77 : Nat.Prime 797 :=
  (complete 797 2 3 _ (branch c0 2 (branch c41 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c78 : Nat.Prime 811 :=
  (complete 811 3 3 _ (branch c0 1 (branch c1 4 (branch c2 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c79 : Nat.Prime 911 :=
  (complete 911 17 3 _ (branch c0 1 (branch c2 1 (branch c3 1 (branch c5 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c80 : Nat.Prime 947 :=
  (complete 947 2 3 _ (branch c0 1 (branch c4 1 (branch c13 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c81 : Nat.Prime 997 :=
  (complete 997 7 3 _ (branch c0 2 (branch c1 1 (branch c22 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c82 : Nat.Prime 1013 :=
  (complete 1013 3 3 _ (branch c0 2 (branch c4 1 (branch c8 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c83 : Nat.Prime 1063 :=
  (complete 1063 3 3 _ (branch c0 1 (branch c1 2 (branch c16 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c84 : Nat.Prime 1093 :=
  (complete 1093 5 3 _ (branch c0 2 (branch c1 1 (branch c3 1 (branch c5 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c85 : Nat.Prime 1103 :=
  (complete 1103 5 3 _ (branch c0 1 (branch c7 1 (branch c9 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c86 : Nat.Prime 1123 :=
  (complete 1123 2 3 _ (branch c0 1 (branch c1 1 (branch c4 1 (branch c6 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c87 : Nat.Prime 1181 :=
  (complete 1181 7 3 _ (branch c0 2 (branch c2 1 (branch c16 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c88 : Nat.Prime 1187 :=
  (complete 1187 2 3 _ (branch c0 1 (branch c64 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c89 : Nat.Prime 1193 :=
  (complete 1193 3 3 _ (branch c0 3 (branch c33 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c90 : Nat.Prime 1201 :=
  (complete 1201 11 3 _ (branch c0 4 (branch c1 1 (branch c2 2 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c91 : Nat.Prime 1229 :=
  (complete 1229 2 3 _ (branch c0 2 (branch c49 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c92 : Nat.Prime 1373 :=
  (complete 1373 2 3 _ (branch c0 2 (branch c3 3 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c93 : Nat.Prime 1423 :=
  (complete 1423 3 3 _ (branch c0 1 (branch c1 2 (branch c21 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c94 : Nat.Prime 1451 :=
  (complete 1451 2 3 _ (branch c0 1 (branch c2 2 (branch c9 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c95 : Nat.Prime 1459 :=
  (complete 1459 3 3 _ (branch c0 1 (branch c1 6 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c96 : Nat.Prime 1559 :=
  (complete 1559 19 3 _ (branch c0 1 (branch c7 1 (branch c12 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c97 : Nat.Prime 1697 :=
  (complete 1697 3 3 _ (branch c0 5 (branch c15 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c98 : Nat.Prime 1811 :=
  (complete 1811 6 3 _ (branch c0 1 (branch c2 1 (branch c38 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c99 : Nat.Prime 1823 :=
  (complete 1823 5 3 _ (branch c0 1 (branch c79 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c100 : Nat.Prime 1867 :=
  (complete 1867 2 3 _ (branch c0 1 (branch c1 1 (branch c50 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c101 : Nat.Prime 2029 :=
  (complete 2029 2 3 _ (branch c0 2 (branch c1 1 (branch c5 2 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c102 : Nat.Prime 2053 :=
  (complete 2053 2 3 _ (branch c0 2 (branch c1 3 (branch c7 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c103 : Nat.Prime 2069 :=
  (complete 2069 2 3 _ (branch c0 2 (branch c4 1 (branch c14 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c104 : Nat.Prime 2207 :=
  (complete 2207 5 3 _ (branch c0 1 (branch c85 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c105 : Nat.Prime 2221 :=
  (complete 2221 2 3 _ (branch c0 2 (branch c1 1 (branch c2 1 (branch c11 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c106 : Nat.Prime 2269 :=
  (complete 2269 2 3 _ (branch c0 2 (branch c1 4 (branch c3 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c107 : Nat.Prime 2351 :=
  (complete 2351 13 3 _ (branch c0 1 (branch c2 2 (branch c14 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c108 : Nat.Prime 2381 :=
  (complete 2381 3 3 _ (branch c0 2 (branch c2 1 (branch c3 1 (branch c6 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c109 : Nat.Prime 2459 :=
  (complete 2459 2 3 _ (branch c0 1 (branch c91 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c110 : Nat.Prime 2467 :=
  (complete 2467 2 3 _ (branch c0 1 (branch c1 2 (branch c32 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c111 : Nat.Prime 2609 :=
  (complete 2609 3 3 _ (branch c0 4 (branch c35 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c112 : Nat.Prime 2657 :=
  (complete 2657 3 3 _ (branch c0 5 (branch c22 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c113 : Nat.Prime 2729 :=
  (complete 2729 3 3 _ (branch c0 3 (branch c4 1 (branch c10 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c114 : Nat.Prime 2777 :=
  (complete 2777 3 3 _ (branch c0 3 (branch c51 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c115 : Nat.Prime 2903 :=
  (complete 2903 5 3 _ (branch c0 1 (branch c94 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c116 : Nat.Prime 3049 :=
  (complete 3049 11 3 _ (branch c0 3 (branch c1 1 (branch c30 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c117 : Nat.Prime 3163 :=
  (complete 3163 3 3 _ (branch c0 1 (branch c1 1 (branch c6 1 (branch c10 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c118 : Nat.Prime 3299 :=
  (complete 3299 2 3 _ (branch c0 1 (branch c6 1 (branch c24 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c119 : Nat.Prime 3347 :=
  (complete 3347 2 3 _ (branch c0 1 (branch c3 1 (branch c44 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c120 : Nat.Prime 3359 :=
  (complete 3359 11 3 _ (branch c0 1 (branch c8 1 (branch c20 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c121 : Nat.Prime 3691 :=
  (complete 3691 2 3 _ (branch c0 1 (branch c1 2 (branch c2 1 (branch c12 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c122 : Nat.Prime 4139 :=
  (complete 4139 2 4 _ (branch c0 1 (branch c103 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c123 : Nat.Prime 4201 :=
  (complete 4201 11 4 _ (branch c0 3 (branch c1 1 (branch c2 2 (branch c3 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c124 : Nat.Prime 4373 :=
  (complete 4373 2 4 _ (branch c0 2 (branch c84 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c125 : Nat.Prime 4549 :=
  (complete 4549 6 4 _ (branch c0 2 (branch c1 1 (branch c55 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c126 : Nat.Prime 4993 :=
  (complete 4993 5 4 _ (branch c0 7 (branch c1 1 (branch c5 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c127 : Nat.Prime 5209 :=
  (complete 5209 17 4 _ (branch c0 3 (branch c1 1 (branch c3 1 (branch c10 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c128 : Nat.Prime 5227 :=
  (complete 5227 2 4 _ (branch c0 1 (branch c1 1 (branch c5 1 (branch c18 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c129 : Nat.Prime 5441 :=
  (complete 5441 3 4 _ (branch c0 6 (branch c2 1 (branch c6 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c130 : Nat.Prime 5521 :=
  (complete 5521 11 4 _ (branch c0 4 (branch c1 1 (branch c2 1 (branch c8 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c131 : Nat.Prime 5807 :=
  (complete 5807 5 4 _ (branch c0 1 (branch c115 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c132 : Nat.Prime 6163 :=
  (complete 6163 3 4 _ (branch c0 1 (branch c1 1 (branch c5 1 (branch c21 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c133 : Nat.Prime 6203 :=
  (complete 6203 2 4 _ (branch c0 1 (branch c3 1 (branch c60 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c134 : Nat.Prime 6701 :=
  (complete 6701 2 4 _ (branch c0 2 (branch c2 2 (branch c18 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c135 : Nat.Prime 6719 :=
  (complete 6719 11 4 _ (branch c0 1 (branch c120 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c136 : Nat.Prime 7207 :=
  (complete 7207 3 4 _ (branch c0 1 (branch c1 1 (branch c90 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c137 : Nat.Prime 7237 :=
  (complete 7237 2 4 _ (branch c0 2 (branch c1 3 (branch c18 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c138 : Nat.Prime 8461 :=
  (complete 8461 6 4 _ (branch c0 2 (branch c1 2 (branch c2 1 (branch c14 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c139 : Nat.Prime 8707 :=
  (complete 8707 5 4 _ (branch c0 1 (branch c1 1 (branch c94 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c140 : Nat.Prime 9133 :=
  (complete 9133 6 4 _ (branch c0 2 (branch c1 1 (branch c75 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c141 : Nat.Prime 9397 :=
  (complete 9397 2 4 _ (branch c0 2 (branch c1 4 (branch c9 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c142 : Nat.Prime 10321 :=
  (complete 10321 7 4 _ (branch c0 4 (branch c1 1 (branch c2 1 (branch c13 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c143 : Nat.Prime 10973 :=
  (complete 10973 2 4 _ (branch c0 2 (branch c5 1 (branch c42 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c144 : Nat.Prime 11173 :=
  (complete 11173 5 4 _ (branch c0 2 (branch c1 1 (branch c3 2 (branch c7 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c145 : Nat.Prime 13859 :=
  (complete 13859 2 4 _ (branch c0 1 (branch c5 2 (branch c12 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c146 : Nat.Prime 14431 :=
  (complete 14431 3 4 _ (branch c0 1 (branch c1 1 (branch c2 1 (branch c5 1 (branch c11 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c147 : Nat.Prime 14489 :=
  (complete 14489 3 4 _ (branch c0 3 (branch c98 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c148 : Nat.Prime 19441 :=
  (complete 19441 13 4 _ (branch c0 4 (branch c1 5 (branch c2 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c149 : Nat.Prime 19801 :=
  (complete 19801 13 4 _ (branch c0 3 (branch c1 2 (branch c2 2 (branch c4 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c150 : Nat.Prime 20809 :=
  (complete 20809 7 4 _ (branch c0 3 (branch c1 2 (branch c6 2 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c151 : Nat.Prime 21701 :=
  (complete 21701 2 4 _ (branch c0 2 (branch c2 2 (branch c3 1 (branch c10 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c152 : Nat.Prime 23227 :=
  (complete 23227 3 4 _ (branch c0 1 (branch c1 1 (branch c3 2 (branch c21 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c153 : Nat.Prime 23741 :=
  (complete 23741 2 4 _ (branch c0 2 (branch c2 1 (branch c88 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c154 : Nat.Prime 24121 :=
  (complete 24121 13 4 _ (branch c0 3 (branch c1 2 (branch c2 1 (branch c18 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c155 : Nat.Prime 26777 :=
  (complete 26777 3 4 _ (branch c0 3 (branch c119 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c156 : Nat.Prime 27481 :=
  (complete 27481 7 4 _ (branch c0 3 (branch c1 1 (branch c2 1 (branch c43 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c157 : Nat.Prime 27551 :=
  (complete 27551 17 4 _ (branch c0 1 (branch c2 2 (branch c7 1 (branch c9 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c158 : Nat.Prime 28559 :=
  (complete 28559 11 4 _ (branch c0 1 (branch c28 1 (branch c31 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c159 : Nat.Prime 29021 :=
  (complete 29021 2 4 _ (branch c0 2 (branch c2 1 (branch c94 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c160 : Nat.Prime 32647 :=
  (complete 32647 3 4 _ (branch c0 1 (branch c1 1 (branch c129 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c161 : Nat.Prime 33757 :=
  (complete 33757 2 4 _ (branch c0 2 (branch c1 1 (branch c9 1 (branch c24 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c162 : Nat.Prime 34843 :=
  (complete 34843 2 4 _ (branch c0 1 (branch c1 1 (branch c131 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c163 : Nat.Prime 39619 :=
  (complete 39619 2 4 _ (branch c0 1 (branch c1 2 (branch c10 1 (branch c19 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c164 : Nat.Prime 43403 :=
  (complete 43403 2 4 _ (branch c0 1 (branch c151 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c165 : Nat.Prime 44617 :=
  (complete 44617 5 4 _ (branch c0 3 (branch c1 1 (branch c4 1 (branch c5 2 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c166 : Nat.Prime 46183 :=
  (complete 46183 3 4 _ (branch c0 1 (branch c1 1 (branch c13 1 (branch c37 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c167 : Nat.Prime 52691 :=
  (complete 52691 2 4 _ (branch c0 1 (branch c2 1 (branch c4 1 (branch c62 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c168 : Nat.Prime 54323 :=
  (complete 54323 2 4 _ (branch c0 1 (branch c34 1 (branch c36 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c169 : Nat.Prime 55103 :=
  (complete 55103 5 4 _ (branch c0 1 (branch c157 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c170 : Nat.Prime 58043 :=
  (complete 58043 2 4 _ (branch c0 1 (branch c159 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c171 : Nat.Prime 61487 :=
  (complete 61487 5 4 _ (branch c0 1 (branch c19 1 (branch c59 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c172 : Nat.Prime 61927 :=
  (complete 61927 3 4 _ (branch c0 1 (branch c1 1 (branch c142 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c173 : Nat.Prime 62617 :=
  (complete 62617 5 4 _ (branch c0 3 (branch c1 1 (branch c111 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c174 : Nat.Prime 88337 :=
  (complete 88337 3 5 _ (branch c0 4 (branch c130 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c175 : Nat.Prime 99223 :=
  (complete 99223 3 5 _ (branch c0 1 (branch c1 1 (branch c8 1 (branch c73 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c176 : Nat.Prime 113027 :=
  (complete 113027 2 5 _ (branch c0 1 (branch c10 1 (branch c99 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c177 : Nat.Prime 123449 :=
  (complete 123449 3 5 _ (branch c0 3 (branch c5 1 (branch c88 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c178 : Nat.Prime 124819 :=
  (complete 124819 2 5 _ (branch c0 1 (branch c1 1 (branch c19 1 (branch c48 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c179 : Nat.Prime 135721 :=
  (complete 135721 7 5 _ (branch c0 3 (branch c1 2 (branch c2 1 (branch c5 1 (branch c9 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c180 : Nat.Prime 139493 :=
  (complete 139493 2 5 _ (branch c0 2 (branch c13 1 (branch c78 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c181 : Nat.Prime 184733 :=
  (complete 184733 2 5 _ (branch c0 2 (branch c166 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c182 : Nat.Prime 195883 :=
  (complete 195883 2 5 _ (branch c0 1 (branch c1 1 (branch c160 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c183 : Nat.Prime 269851 :=
  (complete 269851 2 5 _ (branch c0 1 (branch c1 1 (branch c2 2 (branch c3 1 (branch c45 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c184 : Nat.Prime 317483 :=
  (complete 317483 2 5 _ (branch c0 1 (branch c4 1 (branch c146 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c185 : Nat.Prime 318271 :=
  (complete 318271 3 5 _ (branch c0 1 (branch c1 1 (branch c2 1 (branch c26 2 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c186 : Nat.Prime 348259 :=
  (complete 348259 2 5 _ (branch c0 1 (branch c1 1 (branch c170 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c187 : Nat.Prime 378011 :=
  (complete 378011 2 5 _ (branch c0 1 (branch c2 1 (branch c26 1 (branch c54 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c188 : Nat.Prime 443489 :=
  (complete 443489 3 5 _ (branch c0 5 (branch c145 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c189 : Nat.Prime 499277 :=
  (complete 499277 2 5 _ (branch c0 2 (branch c178 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c190 : Nat.Prime 641467 :=
  (complete 641467 2 5 _ (branch c0 1 (branch c1 3 (branch c3 1 (branch c97 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c191 : Nat.Prime 756023 :=
  (complete 756023 5 5 _ (branch c0 1 (branch c187 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c192 : Nat.Prime 783533 :=
  (complete 783533 2 5 _ (branch c0 2 (branch c182 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c193 : Nat.Prime 969457 :=
  (complete 969457 5 5 _ (branch c0 4 (branch c1 1 (branch c7 1 (branch c83 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c194 : Nat.Prime 1180853 :=
  (complete 1180853 2 6 _ (branch c0 2 (branch c10 1 (branch c23 1 (branch c27 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c195 : Nat.Prime 1370683 :=
  (complete 1370683 2 6 _ (branch c0 1 (branch c1 4 (branch c138 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c196 : Nat.Prime 1405163 :=
  (complete 1405163 2 6 _ (branch c0 1 (branch c4 1 (branch c8 1 (branch c114 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c197 : Nat.Prime 1503959 :=
  (complete 1503959 7 6 _ (branch c0 1 (branch c37 1 (branch c123 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c198 : Nat.Prime 1593899 :=
  (complete 1593899 2 6 _ (branch c0 1 (branch c9 1 (branch c156 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c199 : Nat.Prime 1638311 :=
  (complete 1638311 11 6 _ (branch c0 1 (branch c2 1 (branch c36 1 (branch c80 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c200 : Nat.Prime 1773059 :=
  (complete 1773059 2 6 _ (branch c0 1 (branch c3 1 (branch c23 1 (branch c93 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c201 : Nat.Prime 1820837 :=
  (complete 1820837 2 6 _ (branch c0 2 (branch c6 1 (branch c155 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c202 : Nat.Prime 2058577 :=
  (complete 2058577 5 6 _ (branch c0 4 (branch c1 1 (branch c5 1 (branch c118 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c203 : Nat.Prime 2380673 :=
  (complete 2380673 3 6 _ (branch c0 7 (branch c3 1 (branch c112 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c204 : Nat.Prime 3591767 :=
  (complete 3591767 5 6 _ (branch c0 1 (branch c9 1 (branch c172 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c205 : Nat.Prime 4536139 :=
  (complete 4536139 3 6 _ (branch c0 1 (branch c1 1 (branch c191 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c206 : Nat.Prime 5092337 :=
  (complete 5092337 3 6 _ (branch c0 4 (branch c185 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c207 : Nat.Prime 5380909 :=
  (complete 5380909 11 6 _ (branch c0 2 (branch c1 1 (branch c5 1 (branch c6 1 (branch c101 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c208 : Nat.Prime 5482733 :=
  (complete 5482733 2 6 _ (branch c0 2 (branch c195 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c209 : Nat.Prime 6376021 :=
  (complete 6376021 2 6 _ (branch c0 2 (branch c1 1 (branch c2 1 (branch c3 1 (branch c6 1 (branch c7 1 (branch c14 1 stop))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c210 : Nat.Prime 9947521 :=
  (complete 9947521 7 6 _ (branch c0 7 (branch c1 2 (branch c2 1 (branch c4 1 (branch c34 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c211 : Nat.Prime 12792151 :=
  (complete 12792151 3 6 _ (branch c0 1 (branch c1 2 (branch c2 2 (branch c3 1 (branch c10 1 (branch c31 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c212 : Nat.Prime 14341273 :=
  (complete 14341273 13 6 _ (branch c0 3 (branch c1 1 (branch c4 1 (branch c168 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c213 : Nat.Prime 15841039 :=
  (complete 15841039 3 6 _ (branch c0 1 (branch c1 1 (branch c86 1 (branch c107 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c214 : Nat.Prime 17393213 :=
  (complete 17393213 2 7 _ (branch c0 2 (branch c72 1 (branch c133 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c215 : Nat.Prime 20799139 :=
  (complete 20799139 2 7 _ (branch c0 1 (branch c1 1 (branch c62 1 (branch c137 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c216 : Nat.Prime 25250237 :=
  (complete 25250237 3 7 _ (branch c0 2 (branch c4 1 (branch c6 1 (branch c161 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c217 : Nat.Prime 33793189 :=
  (complete 33793189 7 7 _ (branch c0 2 (branch c1 1 (branch c4 1 (branch c5 1 (branch c14 1 (branch c57 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c218 : Nat.Prime 39536047 :=
  (complete 39536047 3 7 _ (branch c0 1 (branch c1 3 (branch c4 1 (branch c25 1 (branch c70 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c219 : Nat.Prime 40738697 :=
  (complete 40738697 3 7 _ (branch c0 3 (branch c206 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c220 : Nat.Prime 49703551 :=
  (complete 49703551 17 7 _ (branch c0 1 (branch c1 1 (branch c2 2 (branch c5 1 (branch c19 1 (branch c53 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c221 : Nat.Prime 55092353 :=
  (complete 55092353 3 7 _ (branch c0 7 (branch c3 1 (branch c171 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c222 : Nat.Prime 64466747 :=
  (complete 64466747 2 7 _ (branch c0 1 (branch c8 1 (branch c68 1 (branch c105 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c223 : Nat.Prime 86047639 :=
  (complete 86047639 3 7 _ (branch c0 1 (branch c1 1 (branch c212 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c224 : Nat.Prime 87163649 :=
  (complete 87163649 3 7 _ (branch c0 8 (branch c4 1 (branch c5 1 (branch c108 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c225 : Nat.Prime 90404609 :=
  (complete 90404609 3 7 _ (branch c0 8 (branch c3 2 (branch c136 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c226 : Nat.Prime 150665453 :=
  (complete 150665453 2 7 _ (branch c0 2 (branch c3 1 (branch c207 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c227 : Nat.Prime 170299777 :=
  (complete 170299777 13 7 _ (branch c0 7 (branch c1 1 (branch c188 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c228 : Nat.Prime 204737879 :=
  (complete 204737879 11 7 _ (branch c0 1 (branch c13 1 (branch c203 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c229 : Nat.Prime 207991391 :=
  (complete 207991391 11 7 _ (branch c0 1 (branch c2 1 (branch c215 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c230 : Nat.Prime 247923119 :=
  (complete 247923119 11 7 _ (branch c0 1 (branch c8 1 (branch c67 1 (branch c139 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c231 : Nat.Prime 262465741 :=
  (complete 262465741 6 7 _ (branch c0 2 (branch c1 2 (branch c2 1 (branch c61 1 (branch c117 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c232 : Nat.Prime 389028907 :=
  (complete 389028907 2 8 _ (branch c0 1 (branch c1 5 (branch c3 1 (branch c36 1 (branch c71 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c233 : Nat.Prime 403225271 :=
  (complete 403225271 7 8 _ (branch c0 1 (branch c2 1 (branch c3 1 (branch c65 1 (branch c141 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c234 : Nat.Prime 418406623 :=
  (complete 418406623 5 8 _ (branch c0 1 (branch c1 1 (branch c23 1 (branch c192 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c235 : Nat.Prime 505004741 :=
  (complete 505004741 2 8 _ (branch c0 2 (branch c2 1 (branch c216 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c236 : Nat.Prime 508338143 :=
  (complete 508338143 5 8 _ (branch c0 1 (branch c5 2 (branch c197 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c237 : Nat.Prime 644210009 :=
  (complete 644210009 3 8 _ (branch c0 3 (branch c5 1 (branch c10 1 (branch c42 1 (branch c80 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c238 : Nat.Prime 1197737977 :=
  (complete 1197737977 5 8 _ (branch c0 3 (branch c1 1 (branch c77 1 (branch c173 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c239 : Nat.Prime 1942187531 :=
  (complete 1942187531 2 8 _ (branch c0 1 (branch c2 1 (branch c56 1 (branch c189 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c240 : Nat.Prime 2407563577 :=
  (complete 2407563577 7 8 _ (branch c0 3 (branch c1 2 (branch c4 1 (branch c81 1 (branch c116 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c241 : Nat.Prime 2507261597 :=
  (complete 2507261597 2 8 _ (branch c0 2 (branch c3 2 (branch c211 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c242 : Nat.Prime 2892947489 :=
  (complete 2892947489 3 8 _ (branch c0 5 (branch c225 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c243 : Nat.Prime 3331306969 :=
  (complete 3331306969 23 8 _ (branch c0 3 (branch c1 1 (branch c4 1 (branch c43 1 (branch c169 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c244 : Nat.Prime 4247447779 :=
  (complete 4247447779 10 8 _ (branch c0 1 (branch c1 2 (branch c3 1 (branch c121 1 (branch c140 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c245 : Nat.Prime 5544140243 :=
  (complete 5544140243 2 9 _ (branch c0 1 (branch c13 1 (branch c222 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c246 : Nat.Prime 6086529497 :=
  (complete 6086529497 3 9 _ (branch c0 3 (branch c132 1 (branch c177 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c247 : Nat.Prime 10069148777 :=
  (complete 10069148777 3 9 _ (branch c0 3 (branch c14 1 (branch c66 1 (branch c164 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c248 : Nat.Prime 23143579913 :=
  (complete 23143579913 3 9 _ (branch c0 3 (branch c242 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c249 : Nat.Prime 33264841459 :=
  (complete 33264841459 3 9 _ (branch c0 1 (branch c1 1 (branch c245 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c250 : Nat.Prime 34340322389 :=
  (complete 34340322389 2 9 _ (branch c0 2 (branch c6 1 (branch c235 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c251 : Nat.Prime 46065741413 :=
  (complete 46065741413 2 9 _ (branch c0 2 (branch c74 1 (branch c213 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c252 : Nat.Prime 66867680393 :=
  (complete 66867680393 3 9 _ (branch c0 3 (branch c29 1 (branch c100 1 (branch c163 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c253 : Nat.Prime 71712588373 :=
  (complete 71712588373 2 10 _ (branch c0 2 (branch c1 1 (branch c115 1 (branch c202 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c254 : Nat.Prime 474337752503 :=
  (complete 474337752503 5 10 _ (branch c0 1 (branch c110 1 (branch c122 1 (branch c152 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c255 : Nat.Prime 475251088369 :=
  (complete 475251088369 13 10 _ (branch c0 4 (branch c1 1 (branch c3 1 (branch c95 1 (branch c193 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c256 : Nat.Prime 693436238281 :=
  (complete 693436238281 11 10 _ (branch c0 3 (branch c1 3 (branch c2 1 (branch c7 1 (branch c217 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c257 : Nat.Prime 839941070587 :=
  (complete 839941070587 2 10 _ (branch c0 1 (branch c1 1 (branch c8 1 (branch c246 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c258 : Nat.Prime 1337353607861 :=
  (complete 1337353607861 2 11 _ (branch c0 2 (branch c2 1 (branch c252 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c259 : Nat.Prime 2452101841867 :=
  (complete 2452101841867 2 11 _ (branch c0 1 (branch c1 1 (branch c35 1 (branch c241 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c260 : Nat.Prime 2596770745241 :=
  (complete 2596770745241 12 11 _ (branch c0 3 (branch c2 1 (branch c3 1 (branch c8 1 (branch c233 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c261 : Nat.Prime 4160617429687 :=
  (complete 4160617429687 3 11 _ (branch c0 1 (branch c1 1 (branch c256 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c262 : Nat.Prime 4531100550901 :=
  (complete 4531100550901 2 11 _ (branch c0 2 (branch c1 1 (branch c2 2 (branch c3 1 (branch c4 1 (branch c10 1 (branch c14 1 (branch c17 1 (branch c104 1 stop))))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c263 : Nat.Prime 6653195235383 :=
  (complete 6653195235383 5 11 _ (branch c0 1 (branch c9 1 (branch c28 1 (branch c48 1 (branch c204 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c264 : Nat.Prime 17350983579613 :=
  (complete 17350983579613 2 11 _ (branch c0 2 (branch c1 1 (branch c14 1 (branch c174 1 (branch c186 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c265 : Nat.Prime 22160360068697 :=
  (complete 22160360068697 3 12 _ (branch c0 3 (branch c144 1 (branch c230 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c266 : Nat.Prime 24963704578123 :=
  (complete 24963704578123 2 12 _ (branch c0 1 (branch c1 1 (branch c261 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c267 : Nat.Prime 56577374511737 :=
  (complete 56577374511737 3 12 _ (branch c0 3 (branch c5 1 (branch c175 1 (branch c208 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c268 : Nat.Prime 110892099229949 :=
  (complete 110892099229949 2 12 _ (branch c0 2 (branch c198 1 (branch c214 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c269 : Nat.Prime 171647128930691 :=
  (complete 171647128930691 2 12 _ (branch c0 1 (branch c2 1 (branch c3 1 (branch c259 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c270 : Nat.Prime 1558450527658669 :=
  (complete 1558450527658669 2 13 _ (branch c0 2 (branch c1 3 (branch c3 1 (branch c15 1 (branch c153 1 (branch c199 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c271 : Nat.Prime 1787351856251809 :=
  (complete 1787351856251809 29 13 _ (branch c0 5 (branch c1 1 (branch c3 1 (branch c4 1 (branch c87 1 (branch c228 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c272 : Nat.Prime 13365011107113019 :=
  (complete 13365011107113019 2 14 _ (branch c0 1 (branch c1 1 (branch c13 1 (branch c28 1 (branch c255 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c273 : Nat.Prime 32083440797931137 :=
  (complete 32083440797931137 3 14 _ (branch c0 7 (branch c76 1 (branch c96 1 (branch c229 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c274 : Nat.Prime 38957913000769327 :=
  (complete 38957913000769327 3 14 _ (branch c0 1 (branch c1 1 (branch c48 1 (branch c265 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c275 : Nat.Prime 170078096730304537 :=
  (complete 170078096730304537 5 15 _ (branch c0 3 (branch c1 1 (branch c113 1 (branch c260 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c276 : Nat.Prime 230951153527168807 :=
  (complete 230951153527168807 6 15 _ (branch c0 1 (branch c1 3 (branch c220 1 (branch c223 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c277 : Nat.Prime 498599676163546051 :=
  (complete 498599676163546051 2 15 _ (branch c0 1 (branch c1 1 (branch c2 2 (branch c45 1 (branch c184 1 (branch c219 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c278 : Nat.Prime 1687660768854638059 :=
  (complete 1687660768854638059 2 16 _ (branch c0 1 (branch c1 1 (branch c5 1 (branch c9 1 (branch c13 1 (branch c264 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c279 : Nat.Prime 2034006412414558643 :=
  (complete 2034006412414558643 2 16 _ (branch c0 1 (branch c63 1 (branch c271 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c280 : Nat.Prime 5102342901909136111 :=
  (complete 5102342901909136111 3 16 _ (branch c0 1 (branch c1 1 (branch c2 1 (branch c275 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c281 : Nat.Prime 16312246063516015073 :=
  (complete 16312246063516015073 3 16 _ (branch c0 5 (branch c231 1 (branch c239 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c282 : Nat.Prime 29741582560754259311 :=
  (complete 29741582560754259311 14 17 _ (branch c0 1 (branch c2 1 (branch c6 1 (branch c10 1 (branch c135 1 (branch c257 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c283 : Nat.Prime 40729012583008994401 :=
  (complete 40729012583008994401 7 17 _ (branch c0 5 (branch c1 1 (branch c2 2 (branch c5 1 (branch c23 1 (branch c34 1 (branch c167 1 (branch c200 1 stop)))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c284 : Nat.Prime 2065654437769784976131 :=
  (complete 2065654437769784976131 6 18 _ (branch c0 1 (branch c2 1 (branch c6 1 (branch c27 1 (branch c125 1 (branch c266 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c285 : Nat.Prime 10539959581235374923817 :=
  (complete 10539959581235374923817 5 19 _ (branch c0 3 (branch c1 2 (branch c40 1 (branch c134 1 (branch c268 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c286 : Nat.Prime 43508982371482300295873 :=
  (complete 43508982371482300295873 3 19 _ (branch c0 6 (branch c236 1 (branch c258 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c287 : Nat.Prime 275363930639344038915061 :=
  (complete 275363930639344038915061 2 20 _ (branch c0 2 (branch c1 5 (branch c2 1 (branch c4 1 (branch c40 1 (branch c58 1 (branch c100 1 (branch c249 1 stop)))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c288 : Nat.Prime 6787401249951238846156189 :=
  (complete 6787401249951238846156189 6 21 _ (branch c0 2 (branch c1 1 (branch c5 1 (branch c286 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c289 : Nat.Prime 7740375893128522664035331 :=
  (complete 7740375893128522664035331 2 21 _ (branch c0 1 (branch c2 1 (branch c3 1 (branch c237 1 (branch c269 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c290 : Nat.Prime 12615632641152025840707529 :=
  (complete 12615632641152025840707529 23 21 _ (branch c0 3 (branch c1 1 (branch c4 1 (branch c6 2 (branch c15 1 (branch c158 1 (branch c190 1 (branch c227 1 stop)))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c291 : Nat.Prime 15480751786257045328070663 :=
  (complete 15480751786257045328070663 5 21 _ (branch c0 1 (branch c289 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c292 : Nat.Prime 17340889195212892399797173 :=
  (complete 17340889195212892399797173 3 21 _ (branch c0 2 (branch c19 1 (branch c102 1 (branch c282 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c293 : Nat.Prime 904631677874647406183595497 :=
  (complete 904631677874647406183595497 3 23 _ (branch c0 3 (branch c8 1 (branch c47 1 (branch c162 1 (branch c277 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c294 : Nat.Prime 1226244816494972899766403949 :=
  (complete 1226244816494972899766403949 13 23 _ (branch c0 2 (branch c1 2 (branch c3 1 (branch c41 1 (branch c147 1 (branch c278 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c295 : Nat.Prime 1324942784219119216527803923 :=
  (complete 1324942784219119216527803923 5 23 _ (branch c0 1 (branch c1 1 (branch c4 1 (branch c47 1 (branch c201 1 (branch c274 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c296 : Nat.Prime 190712495267189794196948122591 :=
  (complete 190712495267189794196948122591 21 25 _ (branch c0 1 (branch c1 1 (branch c2 1 (branch c5 1 (branch c15 1 (branch c205 1 (branch c279 1 stop))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c297 : Nat.Prime 278322729430535973418632252901 :=
  (complete 278322729430535973418632252901 10 25 _ (branch c0 2 (branch c1 1 (branch c2 2 (branch c4 1 (branch c7 1 (branch c108 1 (branch c180 1 (branch c272 1 stop)))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c298 : Nat.Prime 1546955496914011708926068859553573 :=
  (complete 1546955496914011708926068859553573 2 28 _ (branch c0 2 (branch c1 1 (branch c33 1 (branch c69 1 (branch c295 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c299 : Nat.Prime 3749820124519564382436790915557860953 :=
  (complete 3749820124519564382436790915557860953 10 31 _ (branch c0 3 (branch c1 1 (branch c25 1 (branch c298 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c300 : Nat.Prime 4967694409687530204298076715216528113 :=
  (complete 4967694409687530204298076715216528113 3 31 _ (branch c0 4 (branch c7 1 (branch c240 1 (branch c288 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c301 : Nat.Prime 44997841494234772589241490986694331437 :=
  (complete 44997841494234772589241490986694331437 13 32 _ (branch c0 2 (branch c1 1 (branch c299 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c302 : Nat.Prime 516975898656776821074144595127483817001 :=
  (complete 516975898656776821074144595127483817001 7 33 _ (branch c0 3 (branch c1 1 (branch c2 3 (branch c4 1 (branch c11 1 (branch c24 1 (branch c34 1 (branch c226 1 (branch c232 1 (branch c254 1 stop)))))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c303 : Nat.Prime 668992760480767819582862823825087160037161 :=
  (complete 668992760480767819582862823825087160037161 17 35 _ (branch c0 3 (branch c1 1 (branch c2 1 (branch c3 1 (branch c7 1 (branch c10 1 (branch c15 1 (branch c40 1 (branch c165 1 (branch c196 1 (branch c284 1 stop))))))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c304 : Nat.Prime 162751072978203956526214336056099206378553569 :=
  (complete 162751072978203956526214336056099206378553569 3 37 _ (branch c0 5 (branch c176 1 (branch c301 1 stop))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c305 : Nat.Prime 932699779426192039767669517873373284542762481 :=
  (complete 932699779426192039767669517873373284542762481 7 38 _ (branch c0 4 (branch c1 2 (branch c2 1 (branch c8 1 (branch c41 1 (branch c42 1 (branch c128 1 (branch c154 1 (branch c251 1 (branch c276 1 stop)))))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c306 : Nat.Prime 11451679269411697337009089362255999092646667621 :=
  (complete 11451679269411697337009089362255999092646667621 2 39 _ (branch c0 2 (branch c1 1 (branch c2 1 (branch c3 2 (branch c43 1 (branch c126 1 (branch c183 1 (branch c238 1 (branch c285 1 stop))))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c307 : Nat.Prime 11186897901825435794193298555595969192403232613767 :=
  (complete 11186897901825435794193298555595969192403232613767 5 41 _ (branch c0 1 (branch c1 2 (branch c40 1 (branch c218 1 (branch c234 1 (branch c296 1 stop)))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c308 : Nat.Prime 108374637487602189019153916665068012733827793168549 :=
  (complete 108374637487602189019153916665068012733827793168549 2 42 _ (branch c0 2 (branch c1 2 (branch c15 1 (branch c52 1 (branch c304 1 stop))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c309 : Nat.Prime 178990366429206972707092776889535507078451721820273 :=
  (complete 178990366429206972707092776889535507078451721820273 3 42 _ (branch c0 4 (branch c307 1 stop)) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c310 : Nat.Prime 990247390997789028481005389110964053494879604494595137113 :=
  (complete 990247390997789028481005389110964053494879604494595137113 3 48 _ (branch c0 3 (branch c224 1 (branch c280 1 (branch c297 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c311 : Nat.Prime 826608750527809744474596539379378188053717355161507912524406106478650809 :=
  (complete 826608750527809744474596539379378188053717355161507912524406106478650809 26 60 _ (branch c0 3 (branch c1 1 (branch c3 1 (branch c7 1 (branch c143 1 (branch c181 1 (branch c244 1 (branch c250 1 (branch c267 1 (branch c291 1 stop)))))))))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c312 : Nat.Prime 1577321592017158109450513522899099388393094597641506814552471341884857815320857 :=
  (complete 1577321592017158109450513522899099388393094597641506814552471341884857815320857 3 65 _ (branch c0 3 (branch c24 1 (branch c109 1 (branch c311 1 stop)))) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem c313 : Nat.Prime 259070929148989699406914373699389213998575959861202637075200737598051692209715422282187741 :=
  (complete 259070929148989699406914373699389213998575959861202637075200737598051692209715422282187741 6 75 _ (branch c0 2 (branch c1 6 (branch c2 1 (branch c4 1 (branch c5 1 (branch c46 1 (branch c253 1 (branch c263 1 (branch c310 1 stop))))))))) (by decide +kernel)).1

-- Multiplicities in the quotient table are checked by equality in each row.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no313 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 313])
    (hd : p ∣ Nat.fib (157*3) / Nat.fib 157) : False :=
  row 313 157 _ (branch c0 1 (branch c210 1 (branch c283 1 (branch c302 1 stop))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no317 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 317])
    (hd : p ∣ Nat.fib (159*3) / Nat.fib 159) : False :=
  row 317 159 _ (branch c6 1 (branch c270 1 (branch c308 1 stop)))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no337 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 337])
    (hd : p ∣ Nat.fib (169*3) / Nat.fib 169) : False :=
  row 337 169 _ (branch c0 1 (branch c82 1 (branch c179 1 (branch c247 1 (branch c292 1 (branch c293 1 stop))))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no373 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 373])
    (hd : p ∣ Nat.fib (187*3) / Nat.fib 187) : False :=
  row 373 187 _ (branch c0 1 (branch c149 1 (branch c209 1 (branch c273 1 (branch c309 1 stop)))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no397 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 397])
    (hd : p ∣ Nat.fib (199*3) / Nat.fib 199) : False :=
  row 397 199 _ (branch c0 1 (branch c89 1 (branch c221 1 (branch c294 1 (branch c305 1 stop)))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no433 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 433])
    (hd : p ∣ Nat.fib (217*3) / Nat.fib 217) : False :=
  row 433 217 _ (branch c0 1 (branch c58 1 (branch c127 1 (branch c248 1 (branch c262 1 (branch c281 1 (branch c303 1 stop)))))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no457 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 457])
    (hd : p ∣ Nat.fib (229*3) / Nat.fib 229) : False :=
  row 457 229 _ (branch c0 1 (branch c92 1 (branch c243 1 (branch c300 1 (branch c306 1 stop)))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no577 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 577])
    (hd : p ∣ Nat.fib (289*3) / Nat.fib 289) : False :=
  row 577 289 _ (branch c0 1 (branch c150 1 (branch c194 1 (branch c209 1 (branch c290 1 (branch c312 1 stop))))))
    (by decide +kernel) h (by decide) ha hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem no593 {p : ℕ} (h : p.Prime) (ha : p ≡ 1 [MOD 593])
    (hd : p ∣ Nat.fib (297*3) / Nat.fib 297) : False :=
  row 593 297 _ (branch c106 1 (branch c124 1 (branch c148 1 (branch c287 1 (branch c313 1 stop)))))
    (by decide +kernel) h (by decide) ha hd

end ReducedReturn

namespace ReducedReturn
open OMA.S_arxiv_2604_17847

theorem missing_three {q d : ℕ} (hlo : 300 < q) (hhi : q ≤ 600) (hp : q.Prime)
    (hq : q%4=1) (ho : Odd d) (hr : d = rankOfApparition q) (hdiv : d ∣ q+1)
    (hd : 99 < d) {p : ℕ} (prime : p.Prime) (align : p ≡ 1 [MOD q]) :
    rankOfApparition p / (rankOfApparition p).gcd d ≠ 3 := by
  intro he
  have h3 := quotient_dvd prime (by omega : 0 < d) he
  have h := rows hlo hhi hp hq ho hr hdiv hd
  have m := half hhi hq ho hd hdiv
  rw [m] at h3
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show 313/2+1 = 157 by decide] at h3
    exact no313 prime align h3
  · rw [show 317/2+1 = 159 by decide] at h3
    exact no317 prime align h3
  · rw [show 337/2+1 = 169 by decide] at h3
    exact no337 prime align h3
  · rw [show 373/2+1 = 187 by decide] at h3
    exact no373 prime align h3
  · rw [show 397/2+1 = 199 by decide] at h3
    exact no397 prime align h3
  · rw [show 433/2+1 = 217 by decide] at h3
    exact no433 prime align h3
  · rw [show 457/2+1 = 229 by decide] at h3
    exact no457 prime align h3
  · rw [show 577/2+1 = 289 by decide] at h3
    exact no577 prime align h3
  · rw [show 593/2+1 = 297 by decide] at h3
    exact no593 prime align h3

end ReducedReturn

theorem OMA.solution :
    OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q d hlo hhi hp _ hq ho hr _ hdiv _ _ hd _ _ cover _
  obtain ⟨p,prime,align,h3,_⟩ := cover 3 (by omega) (by decide) (by decide)
  exact False.elim (ReducedReturn.missing_three hlo hhi hp hq ho hr hdiv hd prime align h3)
