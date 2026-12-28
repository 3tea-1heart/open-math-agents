import OMAReductions.R_oeis_a339883_R1

-- Reduction oeis-a339883.R1.H1.R1
-- Credit: @kumagi
-- Source: https://oeis.org/A339883 (conjecture 1), https://oeis.org/A050498

/-!
# Five equal totients at distance six

Exactly one argument is a multiple of 5. In the other four arguments the
primes ≥ 7 form disjoint sets. Their union S must satisfy
  ∏ p∈S, p/(p−1) ≥ (5x/(4(x+24)))⁴.
An initial segment of primes maximizes this ratio at fixed cardinality
and minimizes the product of the primes. Iterating these comparisons
rules out all x below 10^15, and gives stronger bounds if S omits 7
or both 7 and 11. Only x below 300 are checked individually.

For the remaining cases let A and B be the products of p and p−1 over
each prime support. The equations t Aᵢ = (x+6i) Bᵢ for i = 0,1 determine
both x and the common totient t. The final three questions ask which
supports can realize these forced values.
-/

namespace OMA.R_oeis_a339883_R1_H1_R1
open Finset OMA.S_oeis_a339883

/-- If a set of primes has no more members than an initial segment,
its product of p/(p-1) cannot be larger. Compare the unmatched primes
on opposite sides of the cutoff z. -/
lemma compare (S T : Finset ℕ) (z : ℕ) (hz : 2 ≤ z)
    (hs : ∀ p ∈ S, p ∉ T → z ≤ p)
    (ht : ∀ p ∈ T, p < z) (hc : S.card ≤ T.card) :
    (∏ p ∈ S, p) * (∏ p ∈ T, (p-1)) ≤ (∏ p ∈ S, (p-1)) * (∏ p ∈ T, p) := by
  let U := S ∩ T
  let A := S \ U
  let B := T \ U
  have hsu : U ⊆ S := inter_subset_left
  have htu : U ⊆ T := inter_subset_right
  have hc' : A.card ≤ B.card := by
    dsimp [A,B]
    rw [card_sdiff_of_subset hsu,card_sdiff_of_subset htu]
    omega
  have ha : (∏ p ∈ A, p)*(z-1)^A.card ≤ (∏ p ∈ A, (p-1))*z^A.card := by
    rw [← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    have hl := hs p h fun hT => h' (mem_inter.mpr ⟨h,hT⟩)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ z by omega)]
  have hb : (∏ p ∈ B, (p-1))*z^B.card ≤ (∏ p ∈ B, p)*(z-1)^B.card := by
    rw [← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have hl := ht p (mem_sdiff.mp hp).1
    by_cases hh : p=0
    · simp [hh]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ z by omega)]
  have he : z^A.card*(z-1)^B.card ≤ (z-1)^A.card*z^B.card := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hc'
    rw [hm,pow_add,pow_add,← mul_assoc,← mul_assoc,mul_comm (z^A.card)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hab : (∏ p ∈ A, p)*(∏ p ∈ B, (p-1)) ≤ (∏ p ∈ A, (p-1))*(∏ p ∈ B, p) := by
    have h := Nat.mul_le_mul ha hb
    rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ p ∈ A, (p-1))] at h
    have hp : 0 < z-1 := by omega
    exact le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ he)) (by positivity)
  rw [← prod_sdiff hsu,← prod_sdiff htu,← prod_sdiff (f := fun p => p-1) hsu,
    ← prod_sdiff (f := fun p => p) htu, mul_mul_mul_comm,
    mul_mul_mul_comm (∏ p ∈ S \ U, (p-1)), mul_comm (∏ p ∈ U,p)]
  exact Nat.mul_le_mul_right _ hab

lemma radical (S T : Finset ℕ) (z : ℕ) (hz : 2 ≤ z)
    (hs : ∀ p ∈ S, p ∉ T → z ≤ p)
    (ht : ∀ p ∈ T, p < z) (hc : T.card < S.card) :
    z*(∏ p ∈ T, p) ≤ ∏ p ∈ S, p := by
  let U := S ∩ T
  have hsu : U ⊆ S := inter_subset_left
  have htu : U ⊆ T := inter_subset_right
  have hc' : (T \ U).card+1 ≤ (S \ U).card := by
    rw [card_sdiff_of_subset hsu,card_sdiff_of_subset htu]
    have := card_le_card htu
    omega
  rw [← prod_sdiff htu,← prod_sdiff hsu,← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ z*(∏ _p ∈ T \ U, z) :=
      Nat.mul_le_mul_left _ (prod_le_prod' fun p hp => (ht p (mem_sdiff.mp hp).1).le)
    _ ≤ ∏ _p ∈ S \ U, z := by
      rw [prod_const,prod_const,mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hc'
    _ ≤ _ := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      exact hs p h fun hT => h' (mem_inter.mpr ⟨h,hT⟩)

/-- The factor from 2 and 3 is the same throughout the progression.
Multiplying every argument by 6 removes the case distinction. -/
lemma lift_six {x i : ℕ} (h : (x+6*i).totient = x.totient) :
    (6*(x+6*i)).totient = (6*x).totient := by
  have hi := Nat.totient_gcd_mul_totient_mul 6 (x+6*i)
  rw [Nat.gcd_add_mul_left_right,h,← Nat.totient_gcd_mul_totient_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 6))) hi

lemma clean {n : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (5 ≤ ·)
    (6*n).totient * (∏ p ∈ S, p) = 2*n * (∏ p ∈ S, (p-1)) := by
  intro S
  have he : (6*n).primeFactors = insert 2 (insert 3 S) := by
    rw [Nat.primeFactors_mul (by decide) hn.ne',show (6:ℕ).primeFactors = {2,3} by
      rw [show 6=2*3 by rfl,Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
      rfl]
    ext p
    simp only [S,mem_union,mem_insert,mem_singleton,mem_filter]
    by_cases h : p ∈ n.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors h
      have ha : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
        by_contra! hh
        have hu := hh.2.2
        interval_cases p <;> first | omega | revert hp; decide
      tauto
    · tauto
  have h2 : 2 ∉ insert 3 S := by simp [S]
  have h3 : 3 ∉ S := by simp [S]
  have h := Nat.totient_mul_prod_primeFactors (6*n)
  rw [he,prod_insert h2,prod_insert h3,prod_insert h2,prod_insert h3] at h
  norm_num at h
  nlinarith

lemma five {n : ℕ} (hn : 0 < n) (hd : 5 ∣ n) :
    5*(6*n).totient ≤ 8*n := by
  let S := n.primeFactors.filter (5 ≤ ·)
  have hm : 5 ∈ S := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide,hd,hn.ne'⟩,le_rfl⟩
  have h := clean hn
  change (6*n).totient * (∏ p ∈ S, p) = 2*n * (∏ p ∈ S, (p-1)) at h
  rw [← mul_prod_erase _ _ hm,← mul_prod_erase _ (fun p => p-1) hm] at h
  have hp : 0 < ∏ p ∈ S.erase 5, p :=
    prod_pos fun _ h => Nat.pos_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase h)).1
  have ht : (∏ p ∈ S.erase 5, (p-1)) ≤ ∏ p ∈ S.erase 5, p :=
    prod_le_prod' fun _ _ => Nat.sub_le _ _
  apply le_of_mul_le_mul_right _ hp
  norm_num at h
  nlinarith [Nat.mul_le_mul_left n ht]

lemma unique_index (x : ℕ) (i j p : ℕ) (hi : i < 5) (hj : j < 5)
    (hp : p.Prime) (hl : 5 ≤ p) (h : p ∣ x+6*i) (h' : p ∣ x+6*j) : i=j := by
  have hc : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p <;> revert hd hp <;> decide)
  have sub (a b : ℕ) (ha : a < 5) (hu : p ∣ x+6*a) (hv : p ∣ x+6*b) : a ≤ b := by
    have hd := Nat.dvd_sub hu hv
    rw [Nat.add_sub_add_left,← Nat.mul_sub] at hd
    by_contra! hlt
    have := Nat.le_of_dvd (by omega : 0 < a-b) (hc.dvd_of_dvd_mul_left hd)
    omega
  exact le_antisymm (sub i j hi h h') (sub j i hj h' h)

/-- S consists precisely of the primes above 3 in the four terms
other than the multiple of 5. Each enters the product only once. -/
theorem profile (x : ℕ) (hx : 0 < x)
    (he : ∀ i < 5, (x+6*i).totient = x.totient) :
    ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ 7 ≤ p) ∧
      (∀ p : ℕ, p ∈ S ↔ 5 ≤ p ∧ p.Prime ∧ ∃ i < 5, ¬5 ∣ x+6*i ∧ p ∣ x+6*i) ∧
      (∏ p ∈ S, (p-1)) ∣ x.totient^4 ∧
      (∏ p ∈ S, p) ≤ (x+24)^4 ∧
      (5*x)^4 * (∏ p ∈ S, (p-1)) ≤ (4*(x+24))^4 * (∏ p ∈ S, p) := by
  obtain ⟨a,ha,hd⟩ : ∃ a < 5, 5 ∣ x+6*a := by
    refine ⟨(5-x%5)%5,by omega,by omega⟩
  let I := (range 5).erase a
  let F := fun i : ℕ => (x+6*i).primeFactors.filter (5 ≤ ·)
  have hic : I.card = 4 := by
    rw [show I = (range 5).erase a from rfl,card_erase_of_mem (mem_range.mpr ha),card_range]
  have memI (i : ℕ) : i ∈ I ↔ i < 5 ∧ ¬5 ∣ x+6*i := by
    rw [show I = (range 5).erase a from rfl,mem_erase,mem_range]
    exact ⟨fun h => ⟨h.2,fun hv => h.1 (unique_index x i a 5 h.2 ha (by decide) le_rfl hv hd)⟩,
      fun h => ⟨fun heq => h.2 (heq.symm ▸ hd),h.1⟩⟩
  have memF (i p : ℕ) : p ∈ F i ↔ p.Prime ∧ p ∣ x+6*i ∧ 5 ≤ p := by
    simp [F,Nat.mem_primeFactors,hx.ne',and_assoc]
  have hdis : (↑I : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨pr,h1,h2⟩ := (memF i p).mp hp
    exact hij (unique_index x i j p ((memI _).mp hi).1 ((memI _).mp hj).1 pr h2 h1
      ((memF j p).mp hq).2.1)
  have hbound := five (by omega : 0 < x+6*a) hd
  rw [lift_six (he a ha)] at hbound
  have one (i : ℕ) (hi : i ∈ I) :
      5*x * (∏ p ∈ F i, (p-1)) ≤ 4*(x+24) * (∏ p ∈ F i, p) := by
    have hc := clean (by omega : 0 < x+6*i)
    change (6*(x+6*i)).totient * (∏ p ∈ F i, p) =
      2*(x+6*i) * (∏ p ∈ F i, (p-1)) at hc
    rw [lift_six (he i ((memI _).mp hi).1)] at hc
    have ht : 5*(6*x).totient ≤ 8*(x+24) := by omega
    have hu := Nat.mul_le_mul_right (∏ p ∈ F i, p) ht
    have hv := Nat.mul_le_mul_right (∏ p ∈ F i, (p-1)) (show x ≤ x+6*i by omega)
    linarith
  refine ⟨I.biUnion F,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨pr,h1,h2⟩ := (memF i p).mp hp'
    have hn : p ≠ 5 := fun e => ((memI _).mp hi).2 (e ▸ h1)
    exact ⟨pr,by by_contra! h; interval_cases p <;> first | omega | revert pr; decide⟩
  · intro p
    simp only [mem_biUnion,memF,memI]
    constructor
    · rintro ⟨i,⟨hi,h5⟩,hp,hd,hp5⟩
      exact ⟨hp5,hp,i,hi,h5,hd⟩
    rintro ⟨hp5,hp,i,hi,h5,hd⟩
    exact ⟨i,⟨hi,h5⟩,hp,hd,hp5⟩
  · rw [prod_biUnion hdis,← hic,← prod_const]
    apply prod_dvd_prod_of_dvd
    intro i hi
    rw [← he i ((memI _).mp hi).1, Nat.totient_eq_div_primeFactors_mul]
    have hsub : F i ⊆ (x+6*i).primeFactors := filter_subset _ _
    apply dvd_mul_of_dvd_right
    rw [← prod_sdiff hsub]
    exact dvd_mul_left _ _
  · rw [prod_biUnion hdis,← hic,← prod_const]
    apply prod_le_prod'
    intro i hi
    have hu := ((memI _).mp hi).1
    have hsub : F i ⊆ (x+6*i).primeFactors := filter_subset _ _
    have hdiv := Nat.prod_primeFactors_dvd (x+6*i)
    rw [← prod_sdiff hsub] at hdiv
    have hdiv := dvd_of_mul_left_dvd hdiv
    exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  · have hh := prod_le_prod' one
    rw [prod_mul_distrib,prod_mul_distrib (f := fun _ => 4*(x+24)),prod_const,prod_const,hic] at hh
    rw [prod_biUnion hdis,prod_biUnion hdis]
    exact hh

/-- Turn a bound for the starting point into a stronger one. The
calculation at the threshold b suffices for all x ≥ b. -/
theorem advance (x b c z : ℕ) (S T : Finset ℕ) (hz : 2 ≤ z)
    (hs : ∀ p ∈ S, p ∉ T → z ≤ p) (ht : ∀ p ∈ T, p < z)
    (hpos : ∀ p ∈ S, 2 ≤ p)
    (hu : (∏ p ∈ S, p) ≤ (x+24)^4)
    (hr : (5*x)^4 * (∏ p ∈ S, (p-1)) ≤ (4*(x+24))^4 * (∏ p ∈ S, p))
    (check : (4*(b+24))^4 * (∏ p ∈ T, p) < (5*b)^4 * (∏ p ∈ T, (p-1)) ∧
       (c+24)^4 ≤ z*(∏ p ∈ T, p))
    (hx : b ≤ x) :
    T.card < S.card ∧ c ≤ x := by
  have h : T.card < S.card := by
    by_contra! hc
    have h1 := compare S T z hz hs ht hc
    let A := ∏ p ∈ S, p
    let B := ∏ p ∈ S, (p-1)
    let C := ∏ p ∈ T, p
    let D := ∏ p ∈ T, (p-1)
    have hp : 0 < B := prod_pos fun p h => by have := hpos p h; omega
    have hm : (5*x)^4 * D ≤ (4*(x+24))^4 * C := by
      apply le_of_mul_le_mul_left _ hp
      calc
        _ = (5*x)^4 * B * D := by ring
        _ ≤ (4*(x+24))^4 * A * D := Nat.mul_le_mul_right D hr
        _ = (4*(x+24))^4 * (A*D) := by ring
        _ ≤ (4*(x+24))^4 * (B*C) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have he : (5*b) * (4*(x+24)) ≤ (5*x) * (4*(b+24)) := by linarith
    have eq := Nat.pow_le_pow_left he 4
    rw [mul_pow (5*b),mul_pow (5*x)] at eq
    apply check.1.not_ge
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4*(x+24))^4)
    change (4*(x+24))^4 * ((5*b)^4*D) ≤ (4*(x+24))^4 * ((4*(b+24))^4*C)
    calc
      _ = (5*b)^4 * (4*(x+24))^4 * D := by ring
      _ ≤ (5*x)^4 * (4*(b+24))^4 * D := Nat.mul_le_mul_right _ eq
      _ = (4*(b+24))^4 * ((5*x)^4 * D) := by ring
      _ ≤ (4*(b+24))^4 * ((4*(x+24))^4*C) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  have hl := check.2.trans ((radical S T z hz hs ht h).trans hu)
  exact ⟨h,by
    by_contra! hh
    exact hl.not_gt (Nat.pow_lt_pow_left (by omega) (by decide))⟩

lemma divisibility {x k : ℕ} {S : Finset ℕ} (hx : 0 < x)
    (hp : ∀ p ∈ S, p.Prime ∧ 7 ≤ p)
    (hd : (∏ p ∈ S, (p-1)) ∣ x.totient^4)
    (hc : 4*k < S.card) : 2^(k+1) ∣ x.totient := by
  have h : 2^S.card ∣ x.totient^4 := by
    apply dvd_trans _ hd
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨pr,hl⟩ := hp p h
    have ho := pr.eq_two_or_odd
    omega
  have ht := (Nat.totient_pos.mpr hx).ne'
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero _ ht),Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul] at h
  rw [Nat.prime_two.pow_dvd_iff_le_factorization ht]
  omega

/-- A short wheel for the numerical inequalities. Only containment
of the primes is needed, not correctness of a primality test. -/
lemma wheel {p : ℕ} (hp : p.Prime) :
    (p ≤ 23 ∧ p.Prime) ∨ (p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0 ∧ p%11 ≠ 0 ∧
      p%13 ≠ 0 ∧ p%17 ≠ 0 ∧ p%19 ≠ 0 ∧ p%23 ≠ 0) := by
  by_cases h : p ≤ 23
  · exact Or.inl ⟨h,hp⟩
  right
  have hh (q : ℕ) (hq : q.Prime) (hu : q ≤ 23) : p%q ≠ 0 := fun hq' =>
    h (((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hq')).symm.le.trans hu)
  exact ⟨hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),hh 5 (by decide) (by decide),
    hh 7 (by decide) (by decide),hh 11 (by decide) (by decide),hh 13 (by decide) (by decide),
    hh 17 (by decide) (by decide),hh 19 (by decide) (by decide),hh 23 (by decide) (by decide)⟩

lemma step {x b c z l k : ℕ} {S : Finset ℕ} (hz : 2 ≤ z)
    (hs : ∀ p ∈ S, p.Prime ∧ l ≤ p) (hl : 2 ≤ l)
    (hu : (∏ p ∈ S, p) ≤ (x+24)^4)
    (hr : (5*x)^4 * (∏ p ∈ S, (p-1)) ≤ (4*(x+24))^4 * (∏ p ∈ S, p))
    (hx : b ≤ x)
    (check : let T := (Ico l z).filter (fun p => (p ≤ 23 ∧ p.Prime) ∨
          (p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0 ∧ p%11 ≠ 0 ∧
            p%13 ≠ 0 ∧ p%17 ≠ 0 ∧ p%19 ≠ 0 ∧ p%23 ≠ 0))
             T.card = k ∧
             (4*(b+24))^4 * (∏ p ∈ T, p) < (5*b)^4 * (∏ p ∈ T, (p-1)) ∧
             (c+24)^4 ≤ z*(∏ p ∈ T, p)) :
    k < S.card ∧ c ≤ x := by
  let T := (Ico l z).filter (fun p => (p ≤ 23 ∧ p.Prime) ∨
          (p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0 ∧ p%11 ≠ 0 ∧
            p%13 ≠ 0 ∧ p%17 ≠ 0 ∧ p%19 ≠ 0 ∧ p%23 ≠ 0))
  have h : ∀ p ∈ S, p ∉ T → z ≤ p := by
    intro p h h'
    exact le_of_not_gt fun hp =>
      h' (mem_filter.mpr ⟨mem_Ico.mpr ⟨(hs p h).2,hp⟩,wheel (hs p h).1⟩)
  obtain ⟨ha,hb⟩ := check
  rw [← ha]
  exact advance x b c z S T hz h (fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).2)
    (fun p hp => hl.trans (hs p hp).2) hu hr hb hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem large {x : ℕ} (hx : 300 ≤ x) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 7 ≤ p)
    (hu : (∏ p ∈ S, p) ≤ (x+24)^4)
    (hr : (5*x)^4 * (∏ p ∈ S, (p-1)) ≤ (4*(x+24))^4 * (∏ p ∈ S, p)) :
    (33 < S.card ∧ 10^15 ≤ x) ∧
    (7 ∉ S → 71 < S.card ∧ 10^38 ≤ x) ∧
    (7 ∉ S → 11 ∉ S → 120 < S.card ∧ 10^72 ≤ x) := by
  have a := step (z := 41) (k := 9) (c := 1000) (by decide) hs (by decide) hu hr hx (by decide +kernel)
  have b := step (z := 101) (k := 22) (c := 32000) (by decide) hs (by decide) hu hr a.2 (by decide +kernel)
  have g := step (z := 157) (k := 33) (c := 10^15) (by decide) hs (by decide) hu hr b.2 (by decide +kernel)
  have h11 (h7 : 7 ∉ S) (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨pr,hl⟩ := hs p hp
    have hne : p ≠ 7 := fun he => h7 (he ▸ hp)
    refine ⟨pr,?_⟩
    by_contra! hh
    interval_cases p <;> first | omega | revert pr; decide
  refine ⟨g,fun h7 => step (z := 383) (by decide) (h11 h7) (by decide) hu hr g.2 (by decide +kernel),?_⟩
  intro h7 h
  have h13 (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 13 ≤ p := by
    obtain ⟨pr,hl⟩ := h11 h7 p hp
    have hne : p ≠ 11 := fun he => h (he ▸ hp)
    refine ⟨pr,?_⟩
    by_contra! hh
    interval_cases p <;> first | omega | revert pr; decide
  exact step (z := 701) (by decide) h13 (by decide) hu hr g.2 (by decide +kernel)

/-- The first two supports force both the start and the common
totient. No search over prime exponents is needed. -/
lemma reconstruct (x t a b c d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (h0 : t*a = x*b) (h1 : t*c = (x+6)*d) :
    let D := c*b-a*d
    0 < D ∧ D ∣ 6*a*d ∧ D ∣ 6*b*d ∧ (6*a*d)/D=x ∧ (6*b*d)/D=t := by
  intro D
  have hx : D*x = 6*a*d := by
    unfold D
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    calc
      c*b*x = c*(x*b) := by ring
      _ = c*(t*a) := by rw [h0]
      _ = a*(t*c) := by ring
      _ = _ := by rw [h1]; ring
  have ht : D*t = 6*b*d := by
    unfold D
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    calc
      c*b*t = b*(t*c) := by ring
      _ = b*((x+6)*d) := by rw [h1]
      _ = 6*b*d + d*(x*b) := by ring
      _ = _ := by rw [← h0]; ring
  have hpos : 0 < D := Nat.pos_of_mul_pos_right (show 0 < D*x by rw [hx]; positivity)
  exact ⟨hpos,⟨x,hx.symm⟩,⟨t,ht.symm⟩,by rw [← hx,Nat.mul_div_cancel_left _ hpos],
    by rw [← ht,Nat.mul_div_cancel_left _ hpos]⟩

lemma exclude (h : OMA.R_oeis_a339883_R1.H1) (F : ℕ → Finset ℕ) (x t : ℕ) (hx : 0 < x)
    (hf : ∀ i < 5, F i = (x+6*i).primeFactors ∧
      t * (∏ p ∈ F i, p) = (x+6*i) * (∏ p ∈ F i, (p-1))) : False := by
  have he (i : ℕ) (hi : i < 5) : (x+6*i).totient = t := by
    obtain ⟨hF,he⟩ := hf i hi
    rw [hF,← Nat.totient_mul_prod_primeFactors] at he
    exact Nat.eq_of_mul_eq_mul_right
      (prod_pos fun _ h => Nat.pos_of_mem_primeFactors h) he.symm
  have h0 : x.totient = t := by simpa using he 0 (by decide)
  have eq (i : ℕ) (hi : i < 5) := (he i hi).trans h0.symm
  exact h x ⟨hx,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)⟩ (eq 4 (by decide))

/-- 7 occurs outside the multiple of 5. -/
def H1 : Prop := ∀ F : ℕ → Finset ℕ,
  let A := fun i => ∏ p ∈ F i, p
  let B := fun i => ∏ p ∈ F i, (p-1)
  let D := A 1 * B 0 - A 0 * B 1
  let x := 6 * A 0 * B 1 / D
  let t := 6 * B 0 * B 1 / D
  0 < D → D ∣ 6 * A 0 * B 1 → D ∣ 6 * B 0 * B 1 →
  10^15 ≤ x → 2^9 ∣ t →
  (∀ i < 5, F i = (x+6*i).primeFactors ∧ t * A i = (x+6*i) * B i) →
  ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ 5 ≤ p ∧ p.Prime ∧ ∃ i < 5, ¬5 ∣ x+6*i ∧ p ∣ x+6*i) →
  7 ∈ S → 33 < S.card → False

/-- Outside the multiple of 5, 11 occurs but 7 does not. -/
def H2 : Prop := ∀ F : ℕ → Finset ℕ,
  let A := fun i => ∏ p ∈ F i, p
  let B := fun i => ∏ p ∈ F i, (p-1)
  let D := A 1 * B 0 - A 0 * B 1
  let x := 6 * A 0 * B 1 / D
  let t := 6 * B 0 * B 1 / D
  0 < D → D ∣ 6 * A 0 * B 1 → D ∣ 6 * B 0 * B 1 →
  10^38 ≤ x → 2^18 ∣ t →
  (∀ i < 5, F i = (x+6*i).primeFactors ∧ t * A i = (x+6*i) * B i) →
  ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ 5 ≤ p ∧ p.Prime ∧ ∃ i < 5, ¬5 ∣ x+6*i ∧ p ∣ x+6*i) →
  7 ∉ S → 11 ∈ S → 71 < S.card → False

/-- Neither 7 nor 11 occurs outside the multiple of 5. -/
def H3 : Prop := ∀ F : ℕ → Finset ℕ,
  let A := fun i => ∏ p ∈ F i, p
  let B := fun i => ∏ p ∈ F i, (p-1)
  let D := A 1 * B 0 - A 0 * B 1
  let x := 6 * A 0 * B 1 / D
  let t := 6 * B 0 * B 1 / D
  0 < D → D ∣ 6 * A 0 * B 1 → D ∣ 6 * B 0 * B 1 →
  10^72 ≤ x → 2^31 ∣ t →
  (∀ i < 5, F i = (x+6*i).primeFactors ∧ t * A i = (x+6*i) * B i) →
  ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ 5 ≤ p ∧ p.Prime ∧ ∃ i < 5, ¬5 ∣ x+6*i ∧ p ∣ x+6*i) →
  7 ∉ S → 11 ∉ S → 120 < S.card → False

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma small : ∀ x : ℕ, x < 300 → 1 ≤ x →
    Nat.totient (x+6) = Nat.totient x → Nat.totient (x+12) = Nat.totient x →
    Nat.totient (x+18) = Nat.totient x → Nat.totient (x+24) ≠ Nat.totient x := by
  decide +kernel

lemma setup {x : ℕ} (hx : IsStart x) (he : (x+24).totient = x.totient) :
    ∀ i < 5, (x+6*i).totient = x.totient := by
  intro i hi
  interval_cases i
  · rfl
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2
  · exact he

/-- No five-term run starts below 10^15. Any common value for five
terms must be divisible by 512. -/
theorem obstruction {x : ℕ} (hx : IsStart x) (he : (x+24).totient = x.totient) :
    10^15 ≤ x ∧ 512 ∣ x.totient := by
  have h0 : 300 ≤ x := le_of_not_gt fun hl =>
    small x hl hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 he
  obtain ⟨S,hp,_,hd,hu,hr⟩ := profile x hx.1 (setup hx he)
  obtain ⟨hc,hl⟩ := (large h0 hp hu hr).1
  exact ⟨hl,divisibility (k := 8) hx.1 hp hd (by omega)⟩

theorem below_quadrillion {x : ℕ} (h : IsStart x) (hx : x < 10^15) :
    (x+24).totient ≠ x.totient := fun e => hx.not_ge (obstruction h e).1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339883_R1.H1 := by
  intro h1 h2 h3 x hx he
  obtain ⟨hbig,hd9⟩ := obstruction hx he
  have h := setup hx he
  let F := fun i : ℕ => (x+6*i).primeFactors
  let A := fun i => ∏ p ∈ F i, p
  let B := fun i => ∏ p ∈ F i, (p-1)
  have hf (i : ℕ) (hi : i < 5) :
      F i = (x+6*i).primeFactors ∧ x.totient * A i = (x+6*i) * B i := by
    refine ⟨rfl,?_⟩
    rw [← h i hi]
    exact Nat.totient_mul_prod_primeFactors _
  have ha : 0 < A 0 := prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  have hb : 0 < B 1 := prod_pos fun _ hp => Nat.sub_pos_of_lt
    (Nat.prime_of_mem_primeFactors hp).one_lt
  obtain ⟨hp,hdx,hdt,ex,et⟩ := reconstruct x x.totient (A 0) (B 0) (A 1) (B 1)
    ha hb (hf 0 (by decide)).2 (hf 1 (by decide)).2
  obtain ⟨S,hs,hm,hd,hu,hr⟩ := profile x hx.1 h
  obtain ⟨hc,h7,h11⟩ := large (by omega) hs hu hr
  by_cases hmem : 7 ∈ S
  · have hc1 := h1 F hp hdx hdt
    rw [ex,et] at hc1
    exact hc1 hbig hd9 hf S hm hmem hc.1
  by_cases hmem' : 11 ∈ S
  · have hc2 := h2 F hp hdx hdt
    rw [ex,et] at hc2
    obtain ⟨hn,hl⟩ := h7 hmem
    exact hc2 hl (divisibility (k := 17) hx.1 hs hd (by omega)) hf S hm hmem hmem' hn
  have hc3 := h3 F hp hdx hdt
  rw [ex,et] at hc3
  obtain ⟨hn,hl⟩ := h11 hmem hmem'
  exact hc3 hl (divisibility (k := 30) hx.1 hs hd (by omega)) hf S hm hmem hmem' hn

theorem exact_reduction : (H1 ∧ H2 ∧ H3) ↔ OMA.R_oeis_a339883_R1.H1 := by
  refine ⟨fun ⟨h1,h2,h3⟩ => main h1 h2 h3,?_⟩
  intro h
  refine ⟨?_,?_,?_⟩
  all_goals
    intro F A B D x t _ _ _ hx _ hf
    exact False.elim (exclude h F x t (by omega) hf)

end OMA.R_oeis_a339883_R1_H1_R1
