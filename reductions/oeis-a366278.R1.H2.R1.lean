import OMAReductions.R_oeis_a366278_R1
import Mathlib

-- Credit: @kumagi
/-!
# Odd prime exponents and the length obstruction for A366278

We extend the complementary-block argument of PR #393590 (our fourth
power branch) to all odd prime exponents, following the gap observations
of @perturbedmuffin and others. If the prime does not divide the binary
length, every prime factor of the Mersenne number is 1 modulo p².
Only a prefix of the sparse mask is needed to determine the possible root.
-/

namespace OMA.R_oeis_a366278_R1_H2_R1
open OMA.S_oeis_a366278 Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/oeis-a366278.R1.lean#L45-L56 (via LTS Wiki)
private theorem dvd_exponent {d n : ℕ} :
    d ∣ powerExponent n ↔ ∀ p : ℕ, d ∣ n.factorization p := by
  rw [powerExponent, Finset.dvd_gcd_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · exact h p hp
    · have hz : n.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ n.factorization.support by simpa [Nat.support_factorization] using hp))
      simp [hz]
  · intro h p _; exact h p

private theorem unshift {d a n : ℕ} (h : d ∣ powerExponent (2^a * shiftPrimes n)) :
    d ∣ a ∧ d ∣ powerExponent n := by
  classical
  let Q (p : ℕ) := sInf {q : ℕ | p < q ∧ q.Prime}
  have spec (p) : p < Q p ∧ (Q p).Prime := by
    apply Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime})
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,hq,hprime⟩
  have inj {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (he : Q p = Q r) : p = r := by
    have lt {i j : ℕ} (hj : j.Prime) (hij : i < j) : Q i ≤ j :=
      Nat.sInf_le (show j ∈ {q : ℕ | i < q ∧ q.Prime} from ⟨hij,hj⟩)
    rcases lt_trichotomy p r with hl | hl | hl
    · have := lt hr hl
      have := (spec r).1
      omega
    · exact hl
    · have := lt hp hl
      have := (spec p).1
      omega
  have big (p) (hp : p ∈ n.primeFactors) : 2 < Q p :=
    (Nat.prime_of_mem_primeFactors hp).two_le.trans_lt (spec p).1
  have nz (p) (_ : p ∈ n.primeFactors) : Q p ^ n.factorization p ≠ 0 :=
    pow_ne_zero _ (spec p).2.ne_zero
  have eq (r : ℕ) : d ∣ (2^a).factorization r +
      ∑ p ∈ n.primeFactors, (Q p ^ n.factorization p).factorization r := by
    have hh := dvd_exponent.mp h r
    change d ∣ (2^a * ∏ p ∈ n.primeFactors, Q p ^ n.factorization p).factorization r at hh
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz), Finsupp.add_apply,
      Nat.factorization_prod_apply nz] at hh
    exact hh
  constructor
  · specialize eq 2
    rw [sum_eq_zero] at eq
    · simpa [Nat.prime_two.factorization_pow] using eq
    · intro p hp
      rw [(spec p).2.factorization_pow, Finsupp.single_eq_of_ne (big p hp).ne]
  · rw [powerExponent, Finset.dvd_gcd_iff]
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    specialize eq (Q p)
    rw [sum_eq_single p, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_of_ne (big p hp).ne', (spec p).2.factorization_pow,
      Finsupp.single_eq_same, zero_add] at eq
    · exact eq
    · intro r hr ne
      have hpr : Q p ≠ Q r := fun e => ne (inj pp (Nat.prime_of_mem_primeFactors hr) e).symm
      rw [(spec r).2.factorization_pow, Finsupp.single_eq_of_ne hpr]
    · exact fun bad => False.elim (bad hp)

private theorem perfect {d m : ℕ} (hm : 0 < m) (h : d ∣ powerExponent m) :
    ∃ x : ℕ, m = x^d := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / d), ?_⟩
  rw [← prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hm.ne').symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, Nat.div_mul_cancel (dvd_exponent.mp h p)]

-- Append k disjoint d-bit blocks starting at position L.
private theorem blocks {d : ℕ} (hd : 0 < d) {L r : ℕ} {S : Finset ℕ}
    (bound : ∀ i ∈ S, i+d ≤ L)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+d ≤ j)
    (eq : r + (2^d-1) * (∑ i ∈ S, 2^i) = 2^L) (k : ℕ) :
    ∃ T : Finset ℕ, (0 ∈ S ∨ (L = 0 ∧ 0 < k) → 0 ∈ T) ∧
      (∀ i ∈ T, i+d ≤ L+d*k) ∧
      (∀ i ∈ T, ∀ j ∈ T, i < j → i+d ≤ j) ∧
      r + (2^d-1) * (∑ i ∈ T, 2^i) = 2^(L+d*k) := by
  induction k with
  | zero =>
    simp only [mul_zero, add_zero]
    exact ⟨S, by simp, bound, sep, eq⟩
  | succ k ih =>
    obtain ⟨T, h0, hb, hs, he⟩ := ih
    rw [Nat.mul_succ]
    let b := L+d*k
    have hnot : b ∉ T := fun h => by have := hb _ h; unfold b at *; omega
    refine ⟨insert b T, ?_, ?_, ?_, ?_⟩
    · intro h
      by_cases z : b = 0
      · simp [z]
      · apply mem_insert_of_mem
        apply h0
        unfold b at z
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by by_contra! hn; rw [h.1, show k = 0 by omega] at z; simp at z⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · unfold b; omega
      · have := hb _ hi; omega
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
      · omega
      · have := hb _ hj; unfold b at *; omega
      · exact hb _ hi
      · exact hs _ hi _ hj hij
    · rw [sum_insert hnot, show L+(d*k+d) = b+d by unfold b; omega, pow_add 2 b d]
      change r + (2^d-1) * (∑ i ∈ T, 2^i) = 2^b at he
      rw [mul_add, Nat.sub_mul, one_mul]
      have pos := Nat.one_le_pow d 2 (by decide)
      have := Nat.mul_le_mul_right (2^b) pos
      rw [mul_comm (2^d) (2^b)] at *
      omega

-- Carry along the pending number of zeros. The terminal one contributes one
-- extra factor of two, so its block count uses a+1 instead of a.
private theorem encode {d : ℕ} (hd : 0 < d) {f : ℕ → ℕ} (hf : HasPermutationRule f) (n : ℕ) (hn : 0 < n)
    (a : ℕ) (h : d ∣ powerExponent (2^a * f n)) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ (∀ i ∈ S, i+d ≤ (Nat.digits 2 n).length+a) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+d ≤ j) ∧
      Nat.ofDigits 2 (Nat.digits 2 n).reverse + (2^d-1) * (∑ i ∈ S, 2^i) =
        2^((Nat.digits 2 n).length+a) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      rw [hf.2.1, ← pow_succ] at h
      have hv := dvd_exponent.mp h 2
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hv
      obtain ⟨k,hk⟩ := hv
      obtain ⟨T,h0,hb,hs,he⟩ := blocks hd (L := 0) (r := 1) (S := ∅)
        (by simp) (by simp) (by simp) k
      have hlen : (Nat.digits 2 1).length+a = 0+d*k := by
        rw [show Nat.digits 2 1 = [1] by decide]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [hlen]
      exact ⟨T,h0 (Or.inr ⟨rfl,by by_contra! hx; rw [show k=0 by omega, mul_zero] at hk; omega⟩),hb,hs,by
        rw [show Nat.ofDigits 2 (Nat.digits 2 1).reverse = 1 by decide]; exact he⟩
    let t := n/2
    have ht : 0 < t := by unfold t; omega
    have hlt : t < n := by unfold t; omega
    rcases show n = 2*t ∨ n = 2*t+1 by unfold t; omega with even | odd
    · have dig : Nat.digits 2 n = 0 :: Nat.digits 2 t := by
        rw [even, Nat.digits_base_mul (by decide : 1 < 2) ht]
      rw [even, (hf.2.2 t ht).1, ← mul_assoc, ← pow_succ] at h
      rw [dig, Nat.ofDigits_reverse_cons, List.length_cons, mul_zero, add_zero,
        show (Nat.digits 2 t).length + 1 + a = (Nat.digits 2 t).length + (a+1) by omega]
      exact ih t hlt ht _ h
    · have dig : Nat.digits 2 n = 1 :: Nat.digits 2 t := by
        rw [odd, add_comm]
        exact Nat.digits_add 2 (by decide) 1 t (by decide) (by simp)
      rw [odd, (hf.2.2 t ht).2] at h
      obtain ⟨⟨k,hk⟩,htf⟩ := unshift h
      obtain ⟨S,hz,hb,hs,he⟩ := ih t hlt ht 0 (by simpa using htf)
      simp only [add_zero] at hb he
      rw [dig, Nat.ofDigits_reverse_cons, List.length_cons, mul_one, hk]
      have eq : Nat.ofDigits 2 (Nat.digits 2 t).reverse + 2^(Nat.digits 2 t).length +
          (2^d-1) * (∑ i ∈ S, 2^i) = 2^((Nat.digits 2 t).length+1) := by
        rw [pow_succ]; omega
      obtain ⟨T,h0,hb',hs',he'⟩ := blocks hd (S := S) (by
        intro i hi
        have := hb _ hi
        omega) hs eq k
      exact ⟨T,h0 (Or.inl hz),hb',hs',he'⟩

private theorem complement {d : ℕ} (hd : 0 < d) {f : ℕ → ℕ} (hf : HasPermutationRule f) {m : ℕ}
    (hm : 1 < m) (ho : Odd m)
    (h : d ∣ powerExponent (f (reverseOddPart m))) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ (∀ i ∈ S, i+d ≤ (Nat.digits 2 m).length) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+d ≤ j) ∧
      m + (2^d-1) * (∑ i ∈ S, 2^i) = 2^(Nat.digits 2 m).length := by
  let n := Nat.ofDigits 2 (Nat.digits 2 m).reverse
  have ht := Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  have rev : reverseOddPart m = n := by simp [reverseOddPart, ht, n]
  have dig : Nat.digits 2 n = (Nat.digits 2 m).reverse := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro i hi
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hi)
    · intro hi
      rw [List.getLast_reverse]
      simp [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < m), Nat.odd_iff.mp ho]
  have np : 0 < n := by
    apply Nat.pos_of_ne_zero
    rw [← Nat.digits_ne_nil_iff_ne_zero (b := 2), dig]
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr (by omega : m ≠ 0)
  rw [rev] at h
  have res := encode hd hf n np 0 (by simpa using h)
  simpa only [dig, List.reverse_reverse, List.length_reverse, Nat.ofDigits_digits, add_zero] using res


-- Each factor sees the obstruction separately, even for a composite Mersenne number.
private theorem prime_constraint {p L x q : ℕ} (hp : p.Prime) (hL : ¬p ∣ L)
    (hq : q.Prime) (hm : q ∣ 2^p-1) (he : x^p ≡ 2^L [MOD q]) :
    p^2 ∣ q-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q)^p = 1 := by
    have e := (Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))).mpr hm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr e.symm
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero this
  have ord := orderOf_eq_prime htwo hne
  have nz : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at htwo
    exact zero_ne_one htwo
  have hx : (x : ZMod q)^p = 2^L := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have xn : (x : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hx
    exact (pow_ne_zero L nz) hx.symm
  have dvd : p ∣ q-1 := by
    rw [← ord]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  obtain ⟨a,ha⟩ := dvd
  have hi : (2 : ZMod q)^(L*a) = 1 := by
    rw [pow_mul, ← hx, ← pow_mul, ← ha]
    exact ZMod.pow_card_sub_one_eq_one xn
  have hpa : p ∣ a := (hp.dvd_mul.mp (ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hi)).resolve_left hL
  rw [ha, sq]
  exact mul_dvd_mul_left p hpa

private theorem multiply_constraints {p N : ℕ} (hN : N ≠ 0)
    (hf : ∀ q : ℕ, q.Prime → q ∣ N → p^2 ∣ q-1) :
    1 ≡ N [MOD p^2] := by
  have h : (∏ _q ∈ N.primeFactors, (1 : ℕ)) ≡
      (∏ q ∈ N.primeFactors, q^N.factorization q) [MOD p^2] := by
    apply Nat.ModEq.prod
    intro q hq
    obtain ⟨hq',hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    have hh := (Nat.modEq_iff_dvd' hq'.pos).mpr (hf q hq' hdiv)
    simpa using hh.pow (N.factorization q)
  have eq : (∏ q ∈ N.primeFactors, q^N.factorization q) = N := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN
  simpa [eq] using h

private theorem exceptional {p L x z : ℕ} (hp : p.Prime) (ho : Odd p)
    (hL : ¬p ∣ L) (eq : x^p + (2^p-1)*z = 2^L) :
    p^2 ∣ 2^(p-1)-1 ∧ ∀ q : ℕ, q.Prime → q ∣ 2^p-1 → p^2 ∣ q-1 := by
  have fac (q : ℕ) (hq : q.Prime) (hm : q ∣ 2^p-1) : p^2 ∣ q-1 := by
    apply prime_constraint (x := x) hp hL hq hm
    rw [← eq]
    simpa using (Nat.ModEq.refl (x^p)).add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm z)).symm
  have big := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne_zero
  have div : p^2 ∣ (2^p-1)-1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^p-1)).mp (multiply_constraints (by omega) fac)
  have eq' : (2^p-1)-1 = 2*(2^(p-1)-1) := by
    have he : 2^p = 2*2^(p-1) := by rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    omega
  rw [eq'] at div
  exact ⟨((Nat.coprime_two_left.mpr ho).symm.pow_left 2).dvd_of_dvd_mul_left div,fac⟩

-- The quotient of the difference of two odd p-th powers by the
-- difference of the bases is odd. Thus every low bit of the power
-- determines one low bit of its odd root.
private theorem cancel_power {p x y k : ℕ} (ho : Odd p) (ox : Odd x) (oy : Odd y)
    (le : y ≤ x) (dv : 2^k ∣ x^p-y^p) : 2^k ∣ x-y := by
  let g := ∑ i ∈ range p, x^i * y^(p-1-i)
  have mod : g ≡ ∑ _i ∈ range p, (1 : ℕ) [MOD 2] := by
    apply Nat.ModEq.sum
    intro i _
    exact Nat.odd_iff.mp (ox.pow.mul oy.pow)
  have og : Odd g := by
    rw [Nat.odd_iff]
    simpa [Nat.ModEq, Nat.odd_iff.mp ho] using mod
  rw [← geom_sum₂_mul_of_ge le p] at dv
  exact ((Nat.coprime_two_left.mpr og).pow_left k).dvd_of_dvd_mul_left dv

private theorem long_word {p x L : ℕ} (hp : p.Prime) (ho : Odd p)
    (ox : Odd x) (hx : 1 < x^p) (hlt : x^p < 2^L)
    (S : Finset ℕ) (hz : 0 ∈ S) (hb : ∀ i ∈ S, i+p ≤ L)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+p ≤ j)
    (eq : x^p + (2^p-1) * (∑ i ∈ S, 2^i) = 2^L) :
    p^2 < L ∧ 2^p ∣ x-1 := by
  have high : 2^p ∣ ∑ i ∈ S.erase 0, 2^i := by
    apply dvd_sum
    intro i hi
    obtain ⟨nz, mem⟩ := mem_erase.mp hi
    exact pow_dvd_pow 2 (by simpa using hs _ hz _ mem (Nat.pos_of_ne_zero nz))
  have pv : p ≤ L := by simpa using hb _ hz
  have dvd : 2^p ∣ x^p + (2^p-1) := by
    rw [← add_sum_erase _ _ hz, pow_zero, mul_add, mul_one, ← add_assoc] at eq
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right high (2^p-1))).mpr
      (eq.symm ▸ pow_dvd_pow 2 pv)
  have pz := Nat.one_le_pow p 2 (by decide)
  rw [show x^p+(2^p-1) = (x^p-1)+2^p by omega] at dvd
  have xp : 1 < x := by
    by_contra! h
    exact hx.not_ge (by simpa using Nat.pow_le_pow_left h p)
  have dv := cancel_power (k := p) ho ox (by decide : Odd 1) xp.le (by
    rw [one_pow]
    exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr dvd)
  have xb := Nat.le_of_dvd (by omega : 0 < x-1) dv
  have lt := (Nat.pow_lt_pow_left (by omega : 2^p < x) hp.ne_zero).trans hlt
  rw [← pow_mul, ← sq] at lt
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt, dv⟩

private theorem recover {p L k x : ℕ} (ho : Odd p) (ox : Odd x) (ux : x < 2^k)
    (kl : k ≤ L) (S : Finset ℕ)
    (eq : x^p + (2^p-1) * (∑ i ∈ S, 2^i) = 2^L) :
    sInf {y : ℕ | Odd y ∧ y < 2^k ∧
      2^k ∣ y^p + (2^p-1) * (∑ i ∈ S with i < k, 2^i)} = x := by
  let z := (2^p-1) * (∑ i ∈ S with i < k, 2^i)
  have hx : 2^k ∣ x^p + z := by
    have high : 2^k ∣ ∑ i ∈ S with ¬ i < k, 2^i := by
      apply dvd_sum
      intro i hi
      exact pow_dvd_pow _ (le_of_not_gt (mem_filter.mp hi).2)
    rw [← sum_filter_add_sum_filter_not S (fun i => i < k), mul_add, ← add_assoc] at eq
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right high (2^p-1))).mpr
      (eq.symm ▸ pow_dvd_pow 2 kl)
  let A := {y : ℕ | Odd y ∧ y < 2^k ∧ 2^k ∣ y^p + z}
  have mem : x ∈ A := ⟨ox,ux,hx⟩
  have h := Nat.sInf_mem (show A.Nonempty from ⟨x,mem⟩)
  have yle := Nat.sInf_le mem
  have dvd := Nat.dvd_sub hx h.2.2
  rw [Nat.add_sub_add_right] at dvd
  have hd := cancel_power ho ox h.1 yle dvd
  change sInf A = x
  by_contra ne
  have := Nat.le_of_dvd (by omega : 0 < x-sInf A) hd
  omega

/-- Aligned lengths. A prefix mask determines at most one odd p-th root
and the completed complement must contain two positions less than p apart. -/
def H1 : Prop :=
  ∀ (p k : ℕ), p.Prime → Odd p → p < k →
    let L := p*k
    ∀ T : Finset ℕ, 0 ∈ T → (∀ i ∈ T, i < k) →
    (∀ i ∈ T, ∀ j ∈ T, i < j → i+p ≤ j) →
    let x := sInf {y : ℕ | Odd y ∧ y < 2^k ∧
      2^k ∣ y^p + (2^p-1) * (∑ i ∈ T, 2^i)}
    1 < x → 2^p ∣ x-1 → 2^L ≤ 2*x^p → x^p < 2^L →
    (2^p-1) ∣ 2^L - x^p →
    let z := (2^L - x^p)/(2^p-1)
    ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+p

/-- Nonaligned lengths are confined to the exceptional Wieferich case.
Even here every prime factor must separately satisfy the square condition. -/
def H2 : Prop :=
  ∀ (p L : ℕ), p.Prime → Odd p → p^2 < L → ¬ p ∣ L →
    p^2 ∣ 2^(p-1)-1 → (∀ q : ℕ, q.Prime → q ∣ 2^p-1 → p^2 ∣ q-1) →
    let k := (L-1)/p + 1
    ∀ T : Finset ℕ, 0 ∈ T → (∀ i ∈ T, i < k) →
    (∀ i ∈ T, ∀ j ∈ T, i < j → i+p ≤ j) →
    let x := sInf {y : ℕ | Odd y ∧ y < 2^k ∧
      2^k ∣ y^p + (2^p-1) * (∑ i ∈ T, 2^i)}
    1 < x → 2^p ∣ x-1 → 2^L ≤ 2*x^p → x^p < 2^L →
    (2^p-1) ∣ 2^L - x^p →
    let z := (2^L - x^p)/(2^p-1)
    ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+p

theorem main : H1 → H2 → OMA.R_oeis_a366278_R1.H2 := by
  intro h₁ h₂ f hf m p hm om hp ho hmP h
  have half := Nat.base_pow_length_digits_le 2 m (by decide) (by omega)
  have lt : m < 2^(Nat.digits 2 m).length := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨S,h0,hb,hs,eq⟩ := complement hp.pos hf hm om h
  obtain ⟨x,hx⟩ := perfect (by omega : 0 < m) hmP
  subst m
  let L := (Nat.digits 2 (x^p)).length
  change x^p + (2^p-1) * (∑ i ∈ S, 2^i) = 2^L at eq
  have ox : Odd x := by
    rw [Nat.odd_iff, Nat.pow_mod] at om
    rw [Nat.odd_iff]
    have := Nat.mod_lt x (by decide : 0 < 2)
    by_contra! bad
    rw [show x%2 = 0 by omega, zero_pow hp.ne_zero] at om
    norm_num at om
  obtain ⟨big,res⟩ := long_word hp ho ox hm lt S h0 hb hs eq
  change p^2 < L at big
  have pos : 1 < x := by
    by_contra! hsmall
    exact hm.not_ge (by simpa using Nat.pow_le_pow_left hsmall p)
  let k := (L-1)/p + 1
  have kl : k ≤ L := by unfold k; have := Nat.div_le_self (L-1) p; omega
  have ub : L ≤ p*k := by
    have := Nat.lt_mul_div_succ (L-1) hp.pos
    unfold k
    omega
  have kp : p < k := by
    by_contra! hsmall
    rw [sq] at big
    exact big.not_ge (ub.trans (Nat.mul_le_mul_left p hsmall))
  have ux : x < 2^k := by
    rw [← Nat.pow_lt_pow_iff_left hp.ne_zero, ← pow_mul, mul_comm k p]
    exact lt.trans_le (Nat.pow_le_pow_right (by decide) ub)
  let T := S.filter fun i => i < k
  have hz : 0 ∈ T := mem_filter.mpr ⟨h0,by omega⟩
  have tl : ∀ i ∈ T, i < k := fun _ hi => (mem_filter.mp hi).2
  have ts : ∀ i ∈ T, ∀ j ∈ T, i < j → i+p ≤ j :=
    fun _ hi _ hj => hs _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  have dif : 2^L - x^p = (2^p-1) * (∑ i ∈ S, 2^i) := by omega
  have dv : (2^p-1) ∣ 2^L - x^p := by rw [dif]; exact dvd_mul_right _ _
  have rt := recover ho ox ux kl S eq
  let z := (2^L - x^p)/(2^p-1)
  have bad : ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+p := by
    by_cases hL : p ∣ L
    · have le : p*k ≤ L := by
        obtain ⟨a,ha⟩ := hL
        apply show k ≤ a → p*k ≤ L from fun he => ha.symm ▸ Nat.mul_le_mul_left p he
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm a p]; omega)
      have e := le.antisymm ub
      have A := h₁ p k hp ho kp T hz tl ts
      dsimp only [T] at A
      rw [e,rt] at A
      exact A pos res half lt dv
    · obtain ⟨wie,fac⟩ := exceptional hp ho hL eq
      have B := h₂ p L hp ho big hL wie fac T hz tl ts
      dsimp only [T] at B
      rw [rt] at B
      exact B pos res half lt dv
  have mp : 0 < 2^p - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne_zero)
  unfold z at bad
  rw [dif, Nat.mul_div_cancel_left _ mp] at bad
  obtain ⟨i,hi,j,hj,ij,close⟩ := bad
  have hi' : i ∈ S := by simpa using List.mem_toFinset.mpr hi
  have hj' : j ∈ S := by simpa using List.mem_toFinset.mpr hj
  exact close.not_ge (hs _ hi' _ hj' ij)

end OMA.R_oeis_a366278_R1_H2_R1
