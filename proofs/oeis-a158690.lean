import OMAStatements.S_oeis_a158690
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

open OMA.S_oeis_a158690 Finset

-- The alternating sum kills all polynomial degrees below the set size.
lemma vanish (f : ℕ → ℤ) (s : Finset ℕ) (n : ℕ) (h : n<s.card) :
    ∑ t ∈ s.powerset, (-1:ℤ)^t.card*(∑ i ∈ t, f i)^n=0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp at h
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [sum_powerset_insert hi,←sum_add_distrib]
    trans ∑ t ∈ s.powerset, -((-1:ℤ)^t.card *
      ∑ k ∈ range n, (∑ j ∈ t,f j)^k * f i^(n-k) * (n.choose k:ℤ))
    · refine sum_congr rfl fun t ht => ?_
      have a : i ∉ t := notMem_mono (mem_powerset.mp ht) hi
      rw [card_insert_of_notMem a,sum_insert a,add_comm (f i),add_pow,sum_range_succ,
        Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,pow_succ]
      ring
    rw [sum_neg_distrib,neg_eq_zero]
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    rw [← sum_mul,← sum_mul,ih k (by have := mem_range.mp hk; omega),zero_mul,zero_mul]

lemma extendSum {n m : ℕ} (h : n≤m) : a n = ∑ j ∈ range (m+1), w j n := by
  unfold a
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro j _ hj
  simpa only [w,sum_neg_distrib] using
    vanish (fun i => -(2*(i:ℤ)+1)) (range j) n (by simp at hj ⊢; omega)

lemma transfer {u v k : ℕ} (h : ∀ x : ℤ, x^u ≡ x^v [ZMOD (k:ℤ)]) :
    a u ≡ a v [ZMOD (k:ℤ)] := by
  rw [extendSum (le_max_left u v),extendSum (le_max_right u v)]
  unfold w
  exact Int.ModEq.sum fun j _ => Int.ModEq.sum fun s _ => Int.ModEq.mul_left _ (h _)

-- A nonunit vanishes by exponent e. Units repeat by Euler's theorem.
lemma period {p e n d : ℕ} (hp : p.Prime) (hn : e≤n) (hd : (p^e).totient ∣ d) (x : ℤ) :
    x^(n+d) ≡ x^n [ZMOD ((p^e:ℕ):ℤ)] := by
  by_cases hx : (p:ℤ) ∣ x
  · have h : ((p^e:ℕ):ℤ) ∣ x^n := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow_of_dvd hx e).trans (pow_dvd_pow _ hn)
    rw [pow_add,Int.modEq_iff_dvd]
    exact dvd_sub h (dvd_mul_of_dvd_left h _)
  have c : x.natAbs.Coprime (p^e) :=
    ((hp.coprime_iff_not_dvd.mpr (fun h => hx (Int.natCast_dvd.mpr h))).symm).pow_right e
  have cp : IsCoprime x ((p^e:ℕ):ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using c)
  have hu := cp.map (Int.castRingHom (ZMod (p^e)))
  rw [map_natCast,ZMod.natCast_self,isCoprime_zero_right] at hu
  have u : IsUnit (x:ZMod (p^e)) := hu
  have a : (x:ZMod (p^e))^(p^e).totient=1 := by
    rw [← u.unit_spec,←Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  obtain ⟨k,rfl⟩ := hd
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_pow,Int.cast_pow,pow_add,pow_mul,a,one_pow,mul_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a158690.main := by
  constructor
  · intro k hk
    refine ⟨k,fun n hn => transfer fun x => ?_⟩
    have h : k≠0 := by omega
    have prod : (∏ p ∈ k.primeFactors, ((p^k.factorization p:ℕ):ℤ))=k :=
      by rw [← Nat.cast_prod]; exact congrArg Nat.cast (Nat.prod_factorization_pow_eq_self h)
    rw [Int.modEq_iff_dvd,← prod]
    apply prod_dvd_of_coprime
    · intro p hp q hq ne
      exact Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr ne |>.pow _ _)
    intro p hp
    have t := Nat.prime_of_mem_primeFactors hp
    exact (period (e:=k.factorization p) t ((Nat.lt_pow_self t.one_lt).le.trans ((Nat.ordProj_le p h).trans hn))
      (Nat.totient_dvd_of_dvd (Nat.ordProj_dvd k p)) x).dvd
  · intro i p n k hp hn hk
    obtain _|k := k
    · omega
    have h : p^k+(p^(k+1)).totient=p^(k+1) := by
      have e := congrArg (p^k * ·) (show 1+(p-1)=p by have := hp.one_lt; omega)
      rw [Nat.totient_prime_pow_succ hp,pow_succ]
      simpa [mul_add] using e
    have e : n*p^(k+1)+i=n*p^k+i+(p^(k+1)).totient*n := by
      calc
        _ = n*(p^k+(p^(k+1)).totient)+i := by rw [h]
        _ = _ := by ring
    rw [Nat.add_sub_cancel,e]
    apply transfer
    exact period hp (by
      have : k<p^k := Nat.lt_pow_self hp.one_lt
      have := Nat.le_mul_of_pos_left (p^k) hn
      omega) (dvd_mul_right _ _)
