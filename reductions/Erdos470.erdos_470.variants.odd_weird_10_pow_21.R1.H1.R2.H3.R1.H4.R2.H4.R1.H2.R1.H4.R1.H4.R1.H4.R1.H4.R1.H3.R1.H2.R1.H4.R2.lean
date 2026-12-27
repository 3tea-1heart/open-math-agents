import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R2 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R2

/-!
## Small excess and a divisor-pair test for the odd weird number bound

Write x = σ(n) − 2n. Any subset of proper divisors summing to x gives
the required subset summing to n by taking its complement.

* The divisors of 5103 already span [807,1133] by subset sums.
  We insert the remaining proper divisors in increasing order. The
  scaled lower bound prevents a gap, using the size limit and the
  product of the smaller prime factors. This handles every x ≥ 807.
* For smaller x we certify subset sums by shifts and bitwise OR.
  A bound on abundancy provides a prime at most 53 above 7, and a
  second such prime if the first is at least 31. Parity and these
  certificates leave just 2, 6, 14, 18, 26 and 42.
* At least two primes above 7 occur once. Otherwise n is at least
  5103 · 37 · 73465381², already larger than the strict upper bound.

Remove two such primes p < q and put n = u p q, A = σ(u), B = 2u − A.
Deficiency of u and up makes both B and t = Bp − A positive, and

    (Bp − A)(Bq − A) = 2uA − Bx = C.

Thus only the smaller divisor t of each factor pair of C is needed.
Both candidate primes are determined by u, x and t. The hypotheses
below are finite arithmetic bounds on seven-prime cofactors. H1 handles
x prime to 3, forcing both primes into the class 1 modulo 3. H2 handles
3 dividing x. The excluded small primes in each test come from explicit
witnesses for x. Both tests remain to be proved.
-/

open Finset
lemma small_seed (x : ℕ) (lo : 27 ≤ x) (hi : x ≤ 41) :
    ∃ A ⊆ ({1,3,7,9,21,27} : Finset ℕ), ∑ a ∈ A, a = x := by
  have cert : ∀ y : Fin 42, 27 ≤ y.val →
      ∃ A ∈ ({1,3,7,9,21,27} : Finset ℕ).powerset, ∑ a ∈ A, a = y.val := by decide +kernel
  obtain ⟨A,h,e⟩ := cert ⟨x,by omega⟩ lo
  exact ⟨A,mem_powerset.mp h,e⟩

lemma ternary (S : Finset ℕ) (a b : ℕ)
    (cover : ∀ x, a ≤ x → x ≤ b → ∃ A ⊆ S, ∑ d ∈ A, d = x) :
    ∀ x, 3*a+6 ≤ x → x ≤ 3*b+2 →
      ∃ A ⊆ insert 1 (insert 7 (S.image (3*·))), ∑ d ∈ A, d = x := by
  intro x lo hi
  have parts : ∃ y r : ℕ, a ≤ y ∧ y ≤ b ∧ (r=0 ∨ r=1 ∨ r=8) ∧ x=3*y+r := by
    by_cases h0 : x%3=0
    · exact ⟨x/3,0,by omega,by omega,by omega,by omega⟩
    by_cases h1 : x%3=1
    · exact ⟨x/3,1,by omega,by omega,by omega,by omega⟩
    by_cases h2 : x/3 ≤ b
    · exact ⟨x/3-2,8,by omega,by omega,by omega,by omega⟩
    omega
  obtain ⟨y,r,hl,hu,hr,ex⟩ := parts
  obtain ⟨A,ha,e⟩ := cover y hl hu
  let B := A.image (3*·)
  have hb : B ⊆ S.image (3*·) := image_subset_image ha
  have e' : ∑ d ∈ B, d = 3*y := by
    unfold B
    rw [sum_image (by intro i _ j _ h; dsimp at h; omega),← mul_sum,e]
  have h1 : 1 ∉ B := by simp [B]
  have h7 : 7 ∉ B := by simp [B]; omega
  rcases hr with rfl|rfl|rfl
  · exact ⟨B,hb.trans ((subset_insert ..).trans (subset_insert ..)),by omega⟩
  · refine ⟨insert 1 B,insert_subset_insert _ (hb.trans (subset_insert ..)),?_⟩
    rw [sum_insert h1]; omega
  · refine ⟨insert 1 (insert 7 B),insert_subset_insert _ (insert_subset_insert _ hb),?_⟩
    rw [sum_insert (by simp [h1]),sum_insert h7]; omega

/-- Apply the ternary construction three times from the small seed. -/
lemma core_interval :
    ∀ x, 807 ≤ x → x ≤ 1133 → ∃ A ⊆ ({1,3,7,9,21,27,63,81,189,243,567,729} : Finset ℕ), ∑ d ∈ A, d = x := by
  have a := ternary _ 27 41 small_seed
  have b := ternary _ 87 125 a
  have c := ternary _ 267 377 b
  intro x h k
  obtain ⟨A,u,v⟩ := c x h k
  exact ⟨A,u.trans (by decide +kernel),v⟩


/-- Insert additional terms in order while preserving a full interval of subset sums. -/
lemma interval_extend (S D : Finset ℕ) (a b : ℕ) (dis : Disjoint S D)
    (base : ∀ x, a ≤ x → x ≤ b → ∃ A ⊆ S, ∑ d ∈ A, d = x)
    (bound : ∀ y ∈ D, y+a ≤ b+1+(∑ z ∈ D with z < y, z)) :
    ∀ x, a ≤ x → x ≤ b+(∑ z ∈ D, z) → ∃ A ⊆ S ∪ D, ∑ d ∈ A, d = x := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro x ha hb
    by_cases hd : D.Nonempty
    · let y := D.max' hd
      have hy : y ∈ D := D.max'_mem hd
      have yy := bound y hy
      have he : D.filter (fun z => z < y) = D.erase y := by
        ext z
        rw [mem_filter,mem_erase]
        constructor
        · exact fun p => ⟨p.2.ne,p.1⟩
        · intro p
          exact ⟨p.2,lt_of_le_of_ne (le_max' D z p.2) p.1⟩
      rw [he] at yy
      have small : ∀ u ∈ D.erase y, u+a ≤ b+1+(∑ z ∈ D.erase y with z < u, z) := by
        intro u hu
        obtain ⟨hne,hm⟩ := mem_erase.mp hu
        have eq : (D.erase y).filter (fun z => z < u) = D.filter (fun z => z < u) := by
          have hg : u ≤ y := le_max' D u hm
          ext z
          simp only [mem_filter,mem_erase]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by omega,h.1⟩,h.2⟩⟩
        rw [eq]
        exact bound u hm
      have f := ih (D.erase y) (erase_ssubset hy) (dis.mono_right (erase_subset y D)) small
      by_cases hl : x ≤ b+∑ z ∈ D.erase y, z
      · obtain ⟨A,hA,e⟩ := f x ha hl
        exact ⟨A,hA.trans (union_subset_union (Subset.refl _) (erase_subset y D)),e⟩
      · have e := add_sum_erase D (fun z => z) hy
        obtain ⟨A,hA,ef⟩ := f (x-y) (by omega) (by omega)
        have hn : y ∉ A := by
          intro hy'
          rcases mem_union.mp (hA hy') with l|r
          · exact disjoint_left.mp dis l hy
          · exact (mem_erase.mp r).1 rfl
        refine ⟨insert y A, insert_subset (mem_union_right _ hy)
          (hA.trans (union_subset_union (Subset.refl _) (erase_subset y D))),?_⟩
        rw [sum_insert hn]; omega
    · rw [not_nonempty_iff_eq_empty.mp hd,sum_empty,add_zero] at hb
      obtain ⟨A,hA,e⟩ := base x ha hb
      exact ⟨A,hA.trans subset_union_left,e⟩

lemma small_table (z : ℕ) (hz : z < 3641) :
    let W := ({1,3,7,9,21,27,63,81,189,243,567,729,1701} : Finset ℕ)
    z+1 ≤ (∑ x ∈ W with x ≤ z, x) + (if z < 21 then 3 else 0) := by
  intro W
  have block (i b c : ℕ) (le : i ≤ z) (hb : b ≤ (∑ a ∈ W with a ≤ i, a) + c) :
      b ≤ (∑ a ∈ W with a ≤ z, a) + c := by
    refine hb.trans (Nat.add_le_add_right (sum_le_sum_of_subset ?_) _)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 le⟩
  have h0 : 0 ≤ z → 1 ≤ (∑ a ∈ W with a ≤ z, a) + 3 :=
    fun h => block 0 1 3 h (by unfold W; decide +kernel)
  have h1 : 1 ≤ z → 3 ≤ (∑ a ∈ W with a ≤ z, a) + 3 :=
    fun h => block 1 3 3 h (by unfold W; decide +kernel)
  have h3 : 3 ≤ z → 7 ≤ (∑ a ∈ W with a ≤ z, a) + 3 :=
    fun h => block 3 7 3 h (by unfold W; decide +kernel)
  have h7 : 7 ≤ z → 9 ≤ (∑ a ∈ W with a ≤ z, a) + 3 :=
    fun h => block 7 9 3 h (by unfold W; decide +kernel)
  have h9 : 9 ≤ z → 21 ≤ (∑ a ∈ W with a ≤ z, a) + 3 :=
    fun h => block 9 21 3 h (by unfold W; decide +kernel)
  have h21 : 21 ≤ z → 27 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 21 27 0 h (by unfold W; decide +kernel)
  have h27 : 27 ≤ z → 63 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 27 63 0 h (by unfold W; decide +kernel)
  have h63 : 63 ≤ z → 81 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 63 81 0 h (by unfold W; decide +kernel)
  have h81 : 81 ≤ z → 189 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 81 189 0 h (by unfold W; decide +kernel)
  have h189 : 189 ≤ z → 243 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 189 243 0 h (by unfold W; decide +kernel)
  have h243 : 243 ≤ z → 567 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 243 567 0 h (by unfold W; decide +kernel)
  have h567 : 567 ≤ z → 729 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 567 729 0 h (by unfold W; decide +kernel)
  have h729 : 729 ≤ z → 1701 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 729 1701 0 h (by unfold W; decide +kernel)
  have h1701 : 1701 ≤ z → 3641 ≤ (∑ a ∈ W with a ≤ z, a) + 0 :=
    fun h => block 1701 3641 0 h (by unfold W; decide +kernel)
  split <;> omega

/-- A scaled family of divisors below d suffices to bridge the next gap. -/
lemma scaled_lower (n d q : ℕ) (hn : 5103*q ∣ n) (hq : 0 < q) (bad : ¬ q ∣ 5103)
    (hd : d ≤ n) (hd' : 0 < d) (up : d ≤ 3641*q) (step : q ≤ 109 ∨ 21*q < d) :
    let S := ({1,3,7,9,21,27,63,81,189,243,567,729} : Finset ℕ)
    d+807 ≤ 1133+1+(∑ z ∈ n.properDivisors \ S with z < d, z) := by
  intro S
  let W := ({1,3,7,9,21,27,63,81,189,243,567,729,1701} : Finset ℕ)
  let z := (d-1)/q
  have h1 : z*q ≤ d-1 := Nat.div_mul_le_self _ _
  have h2 : d ≤ (z+1)*q := by
    have h : d-1 < (z+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
    omega
  have hz : z < 3641 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  let A := W.filter (fun x => x ≤ z)
  have sub : A.image (fun a => a*q) ⊆ ((n.properDivisors \ S).filter fun x => x < d) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,le⟩ := mem_filter.mp ha
    have div : a ∣ 5103 := (show ∀ a ∈ W, a ∣ 5103 by unfold W; decide +kernel) a hw
    have sm := Nat.mul_le_mul_right q le
    refine mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨dvd_trans (Nat.mul_dvd_mul_right div q) hn, by omega⟩,?_⟩,by omega⟩
    intro hc
    exact bad (dvd_trans (dvd_mul_left q a)
      ((show ∀ a ∈ S, a ∣ 5103 by unfold S; decide +kernel) _ hc))
  have lb := sum_le_sum_of_subset (f := fun z : ℕ => z) sub
  rw [sum_image (by
    intro x hx y hy e
    exact Nat.eq_of_mul_eq_mul_right hq e),← sum_mul] at lb
  have t : z+1 ≤ (∑ x ∈ A, x) + (if z < 21 then 3 else 0) := small_table z hz
  have t' := Nat.mul_le_mul_right q t
  rw [add_mul (∑ x ∈ A, x)] at t'
  split at t'
  · have : (z+1)*q ≤ 21*q := Nat.mul_le_mul_right q (by omega)
    omega
  · rw [zero_mul] at t'
    omega

lemma geometric_cap (p k t : ℕ) (h : t+1 ≤ p) :
    t * (∑ j ∈ range (k+1), p^j) ≤ (t+1)*p^k := by
  rw [sum_range_succ]
  have e : (∑ j ∈ range k, p^j) * (p-1) + 1 = p^k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using geom_sum_mul_add (p-1) k
  have h' := Nat.mul_le_mul_left (∑ j ∈ range k, p^j) (show t ≤ p-1 by omega)
  rw [mul_add,add_mul,one_mul,mul_comm t (∑ j ∈ range k, p^j)]
  omega

lemma small_prime (n : ℕ) (hn : 0 < n) (ha : n.Abundant) (h3 : 3 ∣ n) (h7 : 7 ∣ n)
    (hc : n.primeFactors.card = 9) :
    ∃ p ∈ n.primeFactors, p ≠ 3 ∧ p ≠ 7 ∧ p ≤ 53 := by
  by_contra! h
  let S := (n.primeFactors.erase 3).erase 7
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,hn.ne'⟩
  have m7 : 7 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,hn.ne'⟩⟩
  have cardS : S.card = 7 := by unfold S; rw [card_erase_of_mem m7,card_erase_of_mem m3,hc]
  let A := fun p : ℕ => ∑ j ∈ range (n.factorization p+1), p^j
  let B := fun p : ℕ => p^n.factorization p
  have cap : (∏ p ∈ S, 53 * A p) ≤ ∏ p ∈ S, 54 * B p := by
    apply prod_le_prod'
    intro p hp
    obtain ⟨u,v⟩ := mem_erase.mp hp
    obtain ⟨a,b⟩ := mem_erase.mp v
    exact geometric_cap p _ 53 (h p b a u)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,cardS] at cap
  have a3 : 2 * A 3 ≤ 3 * B 3 := geometric_cap 3 _ _ (by decide)
  have a7 : 6 * A 7 ≤ 7 * B 7 := geometric_cap 7 _ _ (by decide)
  have comb := Nat.mul_le_mul a3 (Nat.mul_le_mul a7 cap)
  have e (f : ℕ → ℕ) : f 3 * (f 7 * (∏ p ∈ S, f p)) = ∏ p ∈ n.primeFactors, f p := by
    unfold S
    rw [mul_prod_erase _ _ m7,mul_prod_erase _ _ m3]
  have bound : (2*6*53^7) * (∏ p ∈ n.primeFactors, A p) ≤
      (3*7*54^7) * (∏ p ∈ n.primeFactors, B p) := by
    rw [← e A,← e B]
    linarith only [comb]
  have ea : (∏ p ∈ n.primeFactors, A p) = (∑ i ∈ n.properDivisors, i) + n :=
    (Nat.sum_divisors hn.ne').symm.trans Nat.sum_divisors_eq_sum_properDivisors_add_self
  have eb : (∏ p ∈ n.primeFactors, B p) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [ea,eb] at bound
  unfold Nat.Abundant at ha
  omega

/-- The proper divisor 81081 already has too large a sum of proper divisors. -/
lemma exclude_pair (n : ℕ) (hn : 0 < n)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (h : 5103 ∣ n)
    (a : 11 ∣ n) (b : 13 ∣ n) : False := by
  have ab := (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd a b
  have fav := (show Nat.Coprime 5103 (11*13) by decide).mul_dvd_of_dvd_of_dvd h ab
  have lb := Nat.le_of_dvd hn fav
  have hd := hp 81081 (Nat.mem_properDivisors.mpr
    ⟨dvd_trans (show 81081 ∣ 5103*(11*13) by decide) fav,by omega⟩)
  let W : Finset ℕ := {1,3,7,9,11,13,21,27,33,39,63,77,81,91,99,117,143,189,231,273,297,351,429,567,693,819,891,1001,1053,1287,2079,2457,3003,3861,6237,7371,9009,11583,27027}
  have sub : W ⊆ Nat.properDivisors 81081 := by
    intro d h
    exact Nat.mem_properDivisors.mpr
      ((show ∀ d ∈ W, d ∣ 81081 ∧ d < 81081 by unfold W; decide +kernel) d h)
  have lt := (sum_le_sum_of_subset (f := fun x : ℕ => x) sub).trans_lt hd
  exact (show ¬(∑ x ∈ W, x) < 81081 by unfold W; decide +kernel) lt

lemma peel (S : Finset ℕ) (n a b : ℕ) (hs : S.card = n + 1)
    (h : ∀ p ∈ S, Nat.Prime p ∧ a ≤ p)
    (next : ∀ p : Fin b, Nat.Prime p.val → a ≤ p.val → p.val=a) :
    ∃ T : Finset ℕ, T.card = n ∧ (∀ p ∈ T, Nat.Prime p ∧ b ≤ p) ∧
      a * (∏ p ∈ T,p) ≤ ∏ p ∈ S,p := by
  let m := S.min' (card_pos.mp (show 0 < S.card by omega))
  have hm : m ∈ S := min'_mem _ _
  refine ⟨S.erase m,by rw [card_erase_of_mem hm,hs]; rfl,?_,?_⟩
  · intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have lt : m < p := lt_of_le_of_ne (min'_le S p hp) (Ne.symm hne)
    refine ⟨(h p hp).1,?_⟩
    by_contra! l
    have eq : p=a := next ⟨p,l⟩ (h p hp).1 (h p hp).2
    have := (h m hm).2
    omega
  · exact (Nat.mul_le_mul_right _ (h m hm).2).trans (mul_prod_erase S (fun p => p) hm).le

/-- Successively remove the least prime, using the exclusion of the pair 11 and 13. -/
lemma sharp_product (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ 11 ≤ p)
    (he : 11 ∈ S → 13 ∈ S → False) (j : ℕ) (hs : S.card = j+6) :
    73465381 * 37^j ≤ ∏ p ∈ S, p := by
  let m := S.min' (card_pos.mp (show 0 < S.card by omega))
  have hm : m ∈ S := min'_mem _ _
  let T := S.erase m
  have ct : T.card = j+5 := by unfold T; rw [card_erase_of_mem hm,hs]; omega
  have small (p : ℕ) (hx : p ∈ S) (lt : p < 23) : p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by
    have check : ∀ a : Fin 23, Nat.Prime a.val → 11 ≤ a.val →
        a.val=11 ∨ a.val=13 ∨ a.val=17 ∨ a.val=19 := by decide +kernel
    exact check ⟨p,lt⟩ (h p hx).1 (h p hx).2
  have low (p : ℕ) (hx : p ∈ T) : 17 ≤ p := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hx
    have lt : m < p := lt_of_le_of_ne (min'_le S p hp) (Ne.symm hne)
    by_contra! l
    have a := small p hp (by omega)
    have b := small m hm (by omega)
    exact he ((show m = 11 by omega) ▸ hm) ((show p = 13 by omega) ▸ hp)
  have init (p : ℕ) (hp : p ∈ T) : Nat.Prime p ∧ 17 ≤ p :=
    ⟨(h p (mem_erase.mp hp).2).1,low p hp⟩
  have l0 : 11 * (∏ p ∈ T,p) ≤ ∏ p ∈ S,p :=
    (Nat.mul_le_mul_right _ (h m hm).2).trans (mul_prod_erase S (fun p => p) hm).le
  obtain ⟨S1,c1,h1,l1⟩ := peel T (j+4) 17 19 ct init (by decide +kernel)
  obtain ⟨S2,c2,h2,l2⟩ := peel S1 (j+3) 19 23 c1 h1 (by decide +kernel)
  obtain ⟨S3,c3,h3,l3⟩ := peel S2 (j+2) 23 29 c2 h2 (by decide +kernel)
  obtain ⟨S4,c4,h4,l4⟩ := peel S3 (j+1) 29 31 c3 h3 (by decide +kernel)
  obtain ⟨S5,c5,h5,l5⟩ := peel S4 j 31 37 c4 h4 (by decide +kernel)
  have l6 : 37^j ≤ ∏ p ∈ S5,p := by
    rw [←c5,←prod_const]
    exact prod_le_prod' fun p hp => (h5 p hp).2
  omega

lemma six_bound (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ 11 ≤ p)
    (he : 11 ∈ S → 13 ∈ S → False) (hs : S.card = 6) : 73465381 ≤ ∏ p ∈ S, p := by
  simpa using sharp_product S h he 0 hs

lemma size_contradiction (j z r : ℕ) (hj : 1 ≤ j) (ht : j ≤ 6) (hz : 11^j ≤ z)
    (six : j=6 → 73465381 ≤ z) (size : 5103*(z*r^(7-j)) < 10^21) : r ≤ 170*z := by
  by_contra! h
  let b := if j=6 then 73465381 else 11^j
  have le : b ≤ z := by unfold b; split <;> [exact six ‹_›; exact hz]
  have big : 10^21 ≤ 5103*(b*(170*b)^(7-j)) := by
    unfold b
    interval_cases j <;> decide +kernel
  have lb := Nat.mul_le_mul_left 5103
    (Nat.mul_le_mul le (Nat.pow_le_pow_left (show 170*b ≤ r by omega) (7-j)))
  exact size.not_ge (big.trans lb)

lemma sparse_prod (M : Finset ℕ) (h : ∀ p ∈ M, Nat.Prime p ∧ 11 ≤ p)
    (he : 11 ∈ M → 13 ∈ M → False) (hc : M.card = 7)
    (hs : 5103 * (∏ p ∈ M, p) < 10^21) (hl : ∃ p ∈ M, p ≤ 53) :
    ∀ r ∈ M, r ≤ 170 * (∏ p ∈ M with p < r, p) := by
  intro r hr
  let A := M.filter (fun p => p < r)
  let B := M.filter (fun p => ¬p < r)
  have pos : 0 < ∏ p ∈ A,p := prod_pos fun p hp =>
    (h p (mem_filter.mp hp).1).1.pos
  change r ≤ 170 * (∏ p ∈ A, p)
  by_cases sm : r ≤ 53
  · omega
  have c : A.card + B.card = 7 := (card_filter_add_card_filter_not (s:=M) (fun p => p < r)).trans hc
  have l : 1 ≤ A.card := by
    obtain ⟨p,hp,lt⟩ := hl
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,by omega⟩⟩
  have u : 1 ≤ B.card := card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,by omega⟩⟩
  have ha : A ⊆ M := filter_subset _ _
  apply size_contradiction A.card _ _ l (by omega)
  · rw [←prod_const]
    exact prod_le_prod' (fun p hp => (h p (ha hp)).2)
  · exact six_bound A (fun p hp => h p (ha hp)) (fun a b => he (ha a) (ha b))
  · have lb : r^B.card ≤ ∏ p ∈ B,p := by
      rw [←prod_const]
      exact prod_le_prod' (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
    rw [show 7-A.card=B.card by omega]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lb)) ?_
    unfold A B
    rwa [prod_filter_mul_prod_filter_not]

/-- Find a divisor of m just below the requested scale, within the stated factor. -/
lemma dense_divisors (m : ℕ) (hm : 0 < m)
    (chain : ∀ r ∈ m.primeFactors, r ≤ 170*(∏ p ∈ m.primeFactors with p < r, p))
    (t : ℕ) (ht : 1 < t) (htm : t ≤ 170*m) :
    ∃ q, q ∣ m ∧ q < t ∧ t ≤ 170*q ∧
      ((∃ p ∈ m.primeFactors, 7 < p ∧ p < t) → ¬q ∣ 5103) := by
  induction m using Nat.strong_induction_on generalizing t with
  | h m ih =>
    by_cases e : m = 1
    · subst m
      exact ⟨1,dvd_refl _,ht,htm,by simp⟩
    obtain ⟨w,hw,wd⟩ := Nat.exists_prime_and_dvd e
    have ne : m.primeFactors.Nonempty := ⟨w,Nat.mem_primeFactors.mpr ⟨hw,wd,hm.ne'⟩⟩
    let r := m.primeFactors.max' ne
    have hr : r ∈ m.primeFactors := max'_mem _ _
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    let z := m / r
    have eq : r*z=m := Nat.mul_div_cancel' rd
    have zp : 0 < z := Nat.div_pos (Nat.le_of_dvd hm rd) rp.pos
    have lt : z < m := Nat.div_lt_self hm rp.one_lt
    have mem (p : ℕ) : p ∈ m.primeFactors ↔ p=r ∨ p ∈ z.primeFactors := by
      conv_lhs => rw [←eq,Nat.primeFactors_mul rp.ne_zero zp.ne',Nat.Prime.primeFactors rp]
      simp
    have smaller (p : ℕ) (hp : p ∈ m.primeFactors) :
        (m.primeFactors.filter fun a => a < p) = z.primeFactors.filter (fun a => a < p) := by
      have le : p ≤ r := le_max' _ _ hp
      ext a
      rw [mem_filter,mem_filter,mem]
      exact ⟨fun h => ⟨h.1.resolve_left (by omega),h.2⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩
    have sub (p : ℕ) (hp : p ∈ z.primeFactors) :
        p ≤ 170 * (∏ x ∈ z.primeFactors with x < p, x) := by
      have pe := (mem p).mpr (Or.inr hp)
      rw [←smaller p pe]; exact chain p pe
    by_cases b : t ≤ r
    · have rn := chain r hr
      rw [smaller r hr] at rn
      have div : (∏ x ∈ z.primeFactors with x < r, x) ∣ z :=
        dvd_trans (prod_dvd_prod_of_subset _ z.primeFactors (fun x => x) (filter_subset _ _))
          (Nat.prod_primeFactors_dvd z)
      have bound := Nat.le_of_dvd zp div
      obtain ⟨q,hq,l,u,guard⟩ := ih z lt zp sub t ht (by omega)
      refine ⟨q,dvd_trans hq (eq ▸ dvd_mul_left _ _),l,u,?_⟩
      rintro ⟨p,hp,low,high⟩
      exact guard ⟨p,((mem p).mp hp).resolve_left (by omega),low,high⟩
    · let v := (t-1)/r+1
      have hv : 1 < v := by
        have h : 1 ≤ (t-1)/r := (Nat.le_div_iff_mul_le rp.pos).mpr (by omega)
        unfold v; omega
      have hu : v ≤ 170*z := by
        apply Nat.succ_le_of_lt
        rw [Nat.div_lt_iff_lt_mul rp.pos]
        rw [show 170*z*r=170*m by rw [←eq]; ring]
        omega
      obtain ⟨q,hq,l,u,_⟩ := ih z lt zp sub v hv hu
      have left : q*r ≤ t-1 := (Nat.le_div_iff_mul_le rp.pos).mp (Nat.le_of_lt_succ l)
      have right : t-1 < (170*q)*r := (Nat.div_lt_iff_lt_mul rp.pos).mp (Nat.lt_of_succ_le u)
      refine ⟨r*q,by rw [←eq];exact Nat.mul_dvd_mul_left _ hq,by rw [mul_comm];omega,
        by rw [mul_comm r q,←mul_assoc];omega,?_⟩
      rintro ⟨p,hp,low,_⟩ hd
      have le : p ≤ r := le_max' _ _ hp
      have dr : r ∣ 5103 := dvd_trans (dvd_mul_right _ _) hd
      have hc := rp.dvd_mul.mp (show r ∣ 3^6*7 from dr)
      rcases hc with g|g
      · have := Nat.le_of_dvd (show 0 < 3 by decide) (rp.dvd_of_dvd_pow g); omega
      · have := Nat.le_of_dvd (show 0 < 7 by decide) g; omega

lemma prime_chain (n m : ℕ) (hm : 0 < m) (eq : n = 5103*m) (hn : n < 10^21)
    (ho : Odd n) (ha : n.Abundant) (hp : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9) (h5 : ¬5 ∣ n) (h7 : 7 ∣ n) :
    let M := (n.primeFactors.erase 3).erase 7
    (∀ p ∈ M, Nat.Prime p ∧ 11 ≤ p) ∧ (11 ∈ M → 13 ∈ M → False) ∧ M.card = 7 ∧
    M ⊆ m.primeFactors ∧ (∃ p ∈ M, p ≤ 53) ∧
    (∃ p ∈ m.primeFactors, 7 < p ∧ p ≤ 53) ∧
    ∀ r ∈ m.primeFactors, r ≤ 170*(∏ p ∈ m.primeFactors with p < r, p) := by
  have pos : 0 < n := by omega
  let M := (n.primeFactors.erase 3).erase 7
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,pos.ne'⟩
  have m7 : 7 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,pos.ne'⟩⟩
  have cardM : M.card = 7 := by unfold M; rw [card_erase_of_mem m7,card_erase_of_mem m3,hc]
  have mem (p : ℕ) : p ∈ n.primeFactors ↔ p=3 ∨ p=7 ∨ p ∈ m.primeFactors := by
    conv_lhs => rw [eq,Nat.primeFactors_mul (by decide) hm.ne',
      show Nat.primeFactors 5103 = {3,7} by decide +kernel]
    simp
  have sub : M ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨u,v⟩ := mem_erase.mp hp
    obtain ⟨w,x⟩ := mem_erase.mp v
    exact (((mem p).mp x).resolve_left w).resolve_left u
  have prime (p : ℕ) (hx : p ∈ M) : Nat.Prime p ∧ 11 ≤ p := by
    obtain ⟨u,v⟩ := mem_erase.mp hx
    obtain ⟨w,x⟩ := mem_erase.mp v
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp x
    refine ⟨a,?_⟩
    by_contra! l
    have check : ∀ z : Fin 11, Nat.Prime z.val →
        z.val = 2 ∨ z.val = 3 ∨ z.val = 5 ∨ z.val = 7 := by decide +kernel
    have := check ⟨p,l⟩ a
    change p=2 ∨ p=3 ∨ p=5 ∨ p=7 at this
    have not2 : ¬2 ∣ n := by obtain ⟨k,h⟩ := ho; omega
    rcases this with rfl|rfl|rfl|rfl <;> contradiction
  have ex : 11 ∈ M → 13 ∈ M → False := by
    have dvd (p : ℕ) (h : p ∈ M) : p ∣ n :=
      Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_erase.mp h).2).2
    exact fun u v => exclude_pair n pos hp (by rw [eq];exact dvd_mul_right _ _) (dvd _ u) (dvd _ v)
  have sm : ∃ p ∈ M, p ≤ 53 := by
    obtain ⟨p,hu,v,w,l⟩ := small_prime n pos ha h3 h7 hc
    exact ⟨p,mem_erase.mpr ⟨w,mem_erase.mpr ⟨v,hu⟩⟩,l⟩
  have bound : 5103 * (∏ p ∈ M,p) < 10^21 := by
    have h := Nat.le_of_dvd hm (dvd_trans
      (prod_dvd_prod_of_subset _ _ (fun p => p) sub) (Nat.prod_primeFactors_dvd m))
    omega
  refine ⟨prime,ex,cardM,sub,sm,?_,?_⟩
  · obtain ⟨p,h,l⟩ := sm
    exact ⟨p,sub h,by have := (prime p h).2; omega,l⟩
  intro r hr
  have lp : 0 < ∏ p ∈ m.primeFactors with p < r,p :=
    prod_pos fun p h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos
  by_cases small : r ≤ 7
  · omega
  have rm : r ∈ M := mem_erase.mpr ⟨by omega,mem_erase.mpr
    ⟨by omega,(mem r).mpr (Or.inr (Or.inr hr))⟩⟩
  have le := sparse_prod M prime ex cardM bound sm r rm
  have su : M.filter (· < r) ⊆ m.primeFactors.filter (· < r) := by
    intro p hx
    exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  exact le.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd lp
    (prod_dvd_prod_of_subset _ _ (fun p => p) su)))

lemma pick_scale (m d : ℕ) (hm : 0 < m) (hd : d ∣ 5103*m) (lt : d < 5103*m)
    (sm : ∃ p ∈ m.primeFactors, 7 < p ∧ p ≤ 53)
    (chain : ∀ r ∈ m.primeFactors, r ≤ 170*(∏ p ∈ m.primeFactors with p < r, p)) :
    ∃ q : ℕ, q ∣ m ∧ 0 < q ∧ ¬q ∣ 5103 ∧ d ≤ 3641*q ∧ (q ≤ 109 ∨ 21*q < d) := by
  obtain ⟨p,hp,lo,hi⟩ := sm
  by_cases l : d ≤ 3641*p
  · obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨p,dv,pr.pos,?_,l,Or.inl (by omega)⟩
    intro e
    rcases pr.dvd_mul.mp (show p ∣ 3^6*7 from e) with g|g
    · have := Nat.le_of_dvd (show 0 < 3 by decide) (pr.dvd_of_dvd_pow g); omega
    · have := Nat.le_of_dvd (show 0 < 7 by decide) g; omega
  have dbl : 2*d ≤ 5103*m := by
    obtain ⟨a,eq⟩ := hd
    have ha : 2 ≤ a := by
      by_contra! g
      interval_cases a <;> simp at eq <;> omega
    rw [eq,mul_comm 2 d]
    exact Nat.mul_le_mul_left _ ha
  let t := (d-1)/21+1
  have tl : p < t := by unfold t; omega
  have tu : t ≤ 170*m := by unfold t; omega
  obtain ⟨q,dv,ul,hu,h⟩ := dense_divisors m hm chain t (by omega) tu
  unfold t at ul hu
  exact ⟨q,dv,by omega,h ⟨p,hp,lo,tl⟩,by omega,Or.inr (by omega)⟩

lemma divisor_core (n : ℕ) (ho : Odd n) (h6 : 6 ≤ n.factorization 3) (h7 : 7 ∣ n) :
    5103 ∣ n := by
  have nz : n ≠ 0 := by obtain ⟨a,h⟩ := ho; omega
  exact (show Nat.Coprime (3^6) 7 by decide).mul_dvd_of_dvd_of_dvd
    (((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization nz).mpr h6) h7

/-- Unconditional coverage once the excess reaches 807. -/
lemma large_excess (n : ℕ) (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9)
    (h6 : 6 ≤ n.factorization 3) (h5 : ¬5 ∣ n) (h7 : 7 ∣ n)
    (big : n+807 ≤ ∑ d ∈ n.properDivisors,d) : n.Pseudoperfect := by
  have pos : 0 < n := by obtain ⟨a,h⟩ := ho; omega
  obtain ⟨m,eq⟩ := divisor_core n ho h6 h7
  have hm : 0 < m := by omega
  obtain ⟨_,_,_,_,_,sm,chain⟩ := prime_chain n m hm eq hn ho ha hp h3 hc h5 h7
  let S := ({1,3,7,9,21,27,63,81,189,243,567,729} : Finset ℕ)
  have sub : S ⊆ n.properDivisors := by
    intro d h
    obtain ⟨a,b⟩ := (show ∀ z ∈ S, z ∣ 5103 ∧ z < 5103 by unfold S; decide +kernel) d h
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans a ⟨m,eq⟩,by omega⟩
  let D := n.properDivisors \ S
  have bound (d : ℕ) (hd : d ∈ D) : d+807 ≤ 1133+1+(∑ z ∈ D with z < d,z) := by
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hd).1
    have hd' := Nat.pos_of_dvd_of_pos dvd pos
    obtain ⟨q,dv,qp,hq,up,step⟩ := pick_scale m d hm (eq ▸ dvd) (by omega) sm chain
    have div : 5103*q ∣ n := by rw [eq]; exact Nat.mul_dvd_mul_left _ dv
    exact scaled_lower n d q div qp hq lt.le hd' up step
  have e : (∑ d ∈ D,d) + (∑ d ∈ S,d) = ∑ d ∈ n.properDivisors,d := sum_sdiff sub
  have s : (∑ d ∈ S,d) = 1940 := by unfold S; decide +kernel
  obtain ⟨A,hA,ea⟩ := interval_extend S D 807 1133 (by
    rw [disjoint_left]; intro x hx hy; exact (Finset.mem_sdiff.mp hy).2 hx)
    core_interval bound n (by omega) (by omega)
  exact ⟨pos,A,hA.trans (union_subset sub sdiff_subset),ea⟩

/-- Every set bit supplies an actual subset of the list of distinct divisors. -/
lemma sums_by_bits :
    let bits := fun L : List ℕ => L.foldr (fun d z => z ||| (z <<< d)) (1 : ℕ)
    ∀ (L : List ℕ) (x : ℕ), L.Nodup → (bits L).testBit x = true →
      ∃ S ⊆ L.toFinset, ∑ a ∈ S,a = x := by
  intro bits L
  induction L with
  | nil =>
    intro x _ he
    cases x with
    | zero => exact ⟨∅,empty_subset _,sum_empty⟩
    | succ x => simp [bits,Nat.testBit_succ] at he
  | cons d L ih =>
    intro x hd he
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    change (bits L ||| (bits L <<< d)).testBit x = true at he
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at he
    rw [List.toFinset_cons]
    rcases he with h|h
    · obtain ⟨A,ha,e⟩ := ih x hl h
      exact ⟨A,ha.trans (subset_insert ..),e⟩
    · obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp h
      have le := of_decide_eq_true l
      obtain ⟨A,ha,e⟩ := ih (x-d) hl r
      have hy : d ∉ A := fun z => hn (List.mem_toFinset.mp (ha z))
      refine ⟨insert d A,insert_subset_insert _ ha,?_⟩
      rw [sum_insert hy]; omega

set_option maxRecDepth 6000 in
lemma small_residual (n p x : ℕ) (pr : Nat.Prime p) (lo : 11 ≤ p) (hi : p ≤ 53)
    (dv : 5103*p ∣ n) (hn : 0 < n) (hx : x ≤ 806)
    (fail : ¬ ∃ S ⊆ n.properDivisors, ∑ d ∈ S,d = x) :
    Odd x ∨ x ∈ ([2,6,14,18,26,42] : List ℕ) ∨ (x=50 ∧ p=53) ∨ (x=54 ∧ p=31) ∨
      (x=62 ∧ p=47) ∨ (x=86 ∧ p=41) := by
  let bits := fun L : List ℕ => L.foldr (fun d z => z ||| (z <<< d)) (1 : ℕ)
  let D := ([1,3,7,9,21,27,63,81,189,243,567,729] : List ℕ)
  let L := fun r : ℕ => D ++ ((D.take 8).map (fun a => a*r))
  let M := (2^807-2^87 : ℕ)
  have cert : ∀ y : Fin 54, Nat.Prime y.val → 11 ≤ y.val →
      (L y.val).Nodup ∧ (∀ z ∈ L y.val, z ∣ 5103*y.val ∧ z < 5103*y.val) ∧
      (bits (L y.val) &&& M = M) ∧
      ∀ v : Fin 87, (bits (L y.val)).testBit v.val = true ∨ v.val%2=1 ∨
        v.val ∈ ([2,6,14,18,26,42] : List ℕ) ∨ (v.val=50 ∧ y.val=53) ∨
        (v.val=54 ∧ y.val=31) ∨ (v.val=62 ∧ y.val=47) ∨ (v.val=86 ∧ y.val=41) := by
    unfold M L D bits
    decide +kernel
  obtain ⟨nod,sub,cover,h⟩ := cert ⟨p,by omega⟩ pr lo
  have out : (bits (L p)).testBit x ≠ true := by
    intro hb
    obtain ⟨S,s,e⟩ := sums_by_bits (L p) x nod hb
    refine fail ⟨S,?_ ,e⟩
    intro a ha
    obtain ⟨d,u⟩ := sub a (List.mem_toFinset.mp (s ha))
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans d dv,lt_of_lt_of_le u (Nat.le_of_dvd hn dv)⟩
  by_cases sm : x < 87
  · rcases (h ⟨x,sm⟩).resolve_left out with odd | rest
    · exact Or.inl (Nat.odd_iff.mpr odd)
    · exact Or.inr rest
  have mask : M.testBit x = true := by
    have check : ∀ v : Fin 807, 87 ≤ v.val → M.testBit v.val = true := by
      unfold M
      decide +kernel
    exact check ⟨x,by omega⟩ (show 87 ≤ x by omega)
  have eq := congrArg (fun z : ℕ => z.testBit x) cover
  dsimp only at eq
  rw [Nat.testBit_and,mask,Bool.and_true] at eq
  exact (out eq).elim

/-- The strict size limit forces two distinct simple prime factors above 7. -/
lemma two_single (n : ℕ) (hn : n < 10^21) (pos : 0 < n) (h3 : 3 ∣ n)
    (h6 : 6 ≤ n.factorization 3) (h7 : 7 ∣ n) :
    let M := (n.primeFactors.erase 3).erase 7
    (∀ p ∈ M, Nat.Prime p ∧ 11 ≤ p) → (11 ∈ M → 13 ∈ M → False) → M.card = 7 →
    ∃ p ∈ M, ∃ q ∈ M, p < q ∧ n.factorization p = 1 ∧ n.factorization q = 1 := by
  intro M prime ex card
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,pos.ne'⟩
  have m7 : 7 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,pos.ne'⟩⟩
  let B := fun p => p^n.factorization p
  have big : 5103 * (∏ r ∈ M,B r) ≤ n := by
    have a3 : 729 ≤ B 3 := Nat.pow_le_pow_right (by decide : 0 < 3) h6
    have a7 : 7 ≤ B 7 := Nat.le_self_pow (by
      have := (show Nat.Prime 7 by decide).factorization_pos_of_dvd pos.ne' h7; omega) _
    have eq : B 3 * (B 7 * (∏ r ∈ M,B r)) = n := by
      unfold M
      rw [mul_prod_erase _ _ m7,mul_prod_erase _ _ m3]
      exact (Nat.prod_primeFactors_pow_factorization pos.ne').symm
    rw [show 5103 = 729*7 by decide,mul_assoc]
    exact (Nat.mul_le_mul a3 (Nat.mul_le_mul_right _ a7)).trans eq.le
  have many (p : ℕ) (hp : p ∈ M) : ∃ q ∈ M.erase p, n.factorization q = 1 := by
    by_contra! he
    have cm : (M.erase p).card = 6 := by rw [card_erase_of_mem hp,card]
    have bm := sharp_product M prime ex 1 card
    have be := six_bound (M.erase p) (fun r hr => prime r (mem_erase.mp hr).2)
      (fun i j => ex (mem_erase.mp i).2 (mem_erase.mp j).2) cm
    have pe (r : ℕ) (hr : r ∈ M) : 0 < n.factorization r :=
      (prime r hr).1.factorization_pos_of_dvd pos.ne'
        (Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hr).2).2)
    have bp : p ≤ B p := Nat.le_self_pow (pe p hp).ne' _
    have other : (∏ r ∈ M.erase p,r) * (∏ r ∈ M.erase p,r) ≤ ∏ r ∈ M.erase p,B r := by
      rw [←prod_mul_distrib]
      apply prod_le_prod'
      intro r hr
      have := he r hr
      have := pe r (mem_erase.mp hr).2
      rw [←sq]
      exact Nat.pow_le_pow_right (prime r (mem_erase.mp hr).2).1.pos (by omega)
    have lb := Nat.mul_le_mul bm be
    rw [←mul_prod_erase _ (fun r => r) hp,mul_assoc p] at lb
    have fin := lb.trans (Nat.mul_le_mul bp other)
    rw [mul_prod_erase _ B hp] at fin
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨p,hp,ep⟩ := many a ha
  obtain ⟨q,hq,eq⟩ := many p (mem_erase.mp hp).2
  rcases lt_or_gt_of_ne (mem_erase.mp hq).1 with l|l
  · exact ⟨q,(mem_erase.mp hq).2,p,(mem_erase.mp hp).2,l,eq,ep⟩
  · exact ⟨p,(mem_erase.mp hp).2,q,(mem_erase.mp hq).2,l,ep,eq⟩

lemma second_prime (n : ℕ) (hn : 0 < n) (ha : n.Abundant) (h3 : 3 ∣ n) (h7 : 7 ∣ n) :
    let M := (n.primeFactors.erase 3).erase 7
    (∀ p ∈ M, Nat.Prime p ∧ 11 ≤ p) → M.card = 7 →
    ∀ p ∈ M, 31 ≤ p → ∃ q ∈ M, q ≠ p ∧ q ≤ 53 := by
  intro M prime hc p hp lp
  by_contra! h
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,hn.ne'⟩
  have m7 : 7 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,hn.ne'⟩⟩
  let T := M.erase p
  have ct : T.card = 6 := by unfold T; rw [card_erase_of_mem hp,hc]
  have low (r : ℕ) (hr : r ∈ T) : 59 ≤ r := by
    obtain ⟨u,v⟩ := mem_erase.mp hr
    have l := h r v u
    by_contra! lt
    exact (show ∀ z : Fin 59, 53 < z.val → ¬ Nat.Prime z.val by decide +kernel)
      ⟨r,lt⟩ l (prime r v).1
  let q := T.min' (card_pos.mp (show 0 < T.card by omega))
  have hq : q ∈ T := min'_mem _ _
  let U := T.erase q
  have cu : U.card = 5 := by unfold U; rw [card_erase_of_mem hq,ct]
  let A := fun p : ℕ => ∑ j ∈ range (n.factorization p+1), p^j
  let B := fun p : ℕ => p^n.factorization p
  have cap : (∏ r ∈ U, 60 * A r) ≤ ∏ r ∈ U, 61 * B r := by
    apply prod_le_prod'
    intro r hr
    obtain ⟨u,v⟩ := mem_erase.mp hr
    have lt : q < r := lt_of_le_of_ne (min'_le T r v) (Ne.symm u)
    have := low q hq
    apply geometric_cap
    by_contra! l
    have : r = 60 := by omega
    exact (by decide : ¬Nat.Prime 60) (this ▸ (prime r (mem_erase.mp v).2).1)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,cu] at cap
  have a3 : 2 * A 3 ≤ 3 * B 3 := geometric_cap 3 _ _ (by decide)
  have a7 : 6 * A 7 ≤ 7 * B 7 := geometric_cap 7 _ _ (by decide)
  have ap : 30 * A p ≤ 31 * B p := geometric_cap p _ _ lp
  have aq : 58 * A q ≤ 59 * B q := geometric_cap q _ _ (low q hq)
  have comb := Nat.mul_le_mul a3 (Nat.mul_le_mul a7 (Nat.mul_le_mul ap (Nat.mul_le_mul aq cap)))
  have e (f : ℕ → ℕ) : f 3 * (f 7 * (f p * (f q * (∏ r ∈ U, f r)))) =
      ∏ r ∈ n.primeFactors, f r := by
    unfold U
    rw [mul_prod_erase _ _ hq]
    unfold T
    rw [mul_prod_erase _ _ hp]
    unfold M
    rw [mul_prod_erase _ _ m7,mul_prod_erase _ _ m3]
  have bound : (2*6*30*58*60^5) * (∏ r ∈ n.primeFactors, A r) ≤
      (3*7*31*59*61^5) * (∏ r ∈ n.primeFactors, B r) := by
    rw [← e A,← e B]
    linarith only [comb]
  have ea : (∏ p ∈ n.primeFactors, A p) = (∑ i ∈ n.properDivisors, i) + n :=
    (Nat.sum_divisors hn.ne').symm.trans Nat.sum_divisors_eq_sum_properDivisors_add_self
  have eb : (∏ p ∈ n.primeFactors, B p) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [ea,eb] at bound
  unfold Nat.Abundant at ha
  omega

/-- All remaining possibilities for the excess and two factors that can be removed. -/
lemma six_gaps (n : ℕ) (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9)
    (h6 : 6 ≤ n.factorization 3) (h5 : ¬5 ∣ n) (h7 : 7 ∣ n)
    (bad : ¬ n.Pseudoperfect) :
    let x := (∑ d ∈ n.properDivisors,d) - n
    x ∈ ([2,6,14,18,26,42] : List ℕ) ∧
    (¬ ∃ S ⊆ n.properDivisors, ∑ d ∈ S,d = x) ∧
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ 11 ≤ p ∧ p < q ∧
      n.factorization p = 1 ∧ n.factorization q = 1 := by
  intro x
  have pos : 0 < n := by obtain ⟨a,h⟩ := ho; omega
  have sum : (∑ d ∈ n.properDivisors,d) = n+x := by
    unfold Nat.Abundant at ha
    unfold x
    omega
  have hx : x ≤ 806 := by
    by_contra! lt
    exact bad (large_excess n hn ho ha hp h3 hc h6 h5 h7 (by omega))
  have fail : ¬ ∃ S ⊆ n.properDivisors, ∑ d ∈ S,d = x := by
    rintro ⟨S,sub,e⟩
    refine bad ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
    have := sum_sdiff (f:=fun z => z) sub
    omega
  obtain ⟨m,eq⟩ := divisor_core n ho h6 h7
  let M := (n.primeFactors.erase 3).erase 7
  obtain ⟨prime,ex,card,sub,sm,_⟩ := prime_chain n m (by omega) eq hn ho ha hp h3 hc h5 h7
  obtain ⟨p,pp,q,qq,pq,ep,eq'⟩ := two_single n hn pos h3 h6 h7 prime ex card
  refine ⟨?_,fail,p,q,(prime p pp).1,(prime q qq).1,(prime p pp).2,pq,ep,eq'⟩
  have ev : ¬ Odd x := by
    have pn : p ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp pp).2).2
    have np : ¬2 ∣ p := fun h => (show ¬2 ∣ n by obtain ⟨a,e⟩ := ho; omega)
      (dvd_trans h (Nat.dvd_of_mem_primeFactors pn))
    have d : 2 ∣ ∑ i ∈ n.divisors,i := by
      rw [Nat.sum_divisors pos.ne']
      refine dvd_trans ?_ (dvd_prod_of_mem (fun r => ∑ j ∈ range (n.factorization r+1),r^j) pn)
      rw [ep,sum_range_succ,sum_range_one,pow_zero,pow_one]
      omega
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,sum] at d
    rintro ⟨k,h⟩
    omega
  by_contra no
  have rule (r : ℕ) (hr : r ∈ M) (l : r ≤ 53) :
      (x=50 ∧ r=53) ∨ (x=54 ∧ r=31) ∨ (x=62 ∧ r=47) ∨ (x=86 ∧ r=41) := by
    have dv : 5103*r ∣ n := by
      rw [eq]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_primeFactors (sub hr))
    exact ((small_residual n r x (prime r hr).1 (prime r hr).2 l dv pos hx fail).resolve_left ev).resolve_left no
  obtain ⟨r,hr,lr⟩ := sm
  have a := rule r hr lr
  obtain ⟨s,hs,ne,ls⟩ := second_prime n pos ha h3 h7 prime card r hr (by omega)
  have b := rule s hs ls
  omega

lemma split_one (n p : ℕ) (hn : 0 < n) (pr : Nat.Prime p) (ep : n.factorization p = 1) :
    ∃ u, n = u*p ∧ 0 < u ∧ ¬p ∣ u ∧ u.primeFactors.card + 1 = n.primeFactors.card ∧
    (∀ r, r ≠ p → u.factorization r = n.factorization r) ∧
    (∑ d ∈ n.divisors,d) = (∑ d ∈ u.divisors,d) * (p+1) := by
  have dp : p ∣ n := by
    simpa using (pr.pow_dvd_iff_le_factorization hn.ne').mpr (show 1 ≤ n.factorization p by omega)
  obtain ⟨u,e⟩ := dp
  rw [mul_comm] at e
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at e; omega
  have nd : ¬ p ∣ u := by
    intro h
    have a := (pr.pow_dvd_iff_le_factorization hn.ne').mp
      (show p^2 ∣ n by rw [sq,e]; exact Nat.mul_dvd_mul h (dvd_refl _))
    omega
  refine ⟨u,e,hu,nd,?_,?_,?_⟩
  · have no : p ∉ u.primeFactors := fun h => nd (Nat.dvd_of_mem_primeFactors h)
    rw [e,Nat.primeFactors_mul hu.ne' pr.ne_zero,pr.primeFactors,union_comm,
      singleton_union,card_insert_of_notMem no]
  · intro r h
    rw [e,Nat.factorization_mul hu.ne' pr.ne_zero,Finsupp.add_apply,pr.factorization,
      Finsupp.single_eq_of_ne h,add_zero]
  · have cop := (pr.coprime_iff_not_dvd.mpr nd).symm
    rw [e,cop.sum_divisors_mul,pr.divisors,sum_pair pr.one_lt.ne,add_comm 1]

/-- Explicit witnesses exclude further small primes for each of the four larger gaps. -/
lemma forbid_small (n x : ℕ) (pos : 0 < n) (core : 5103 ∣ n)
    (gaps : x ∈ ([2,6,14,18,26,42] : List ℕ))
    (fail : ¬ ∃ S ⊆ n.properDivisors, ∑ d ∈ S,d = x) :
  let bans : ℕ → List ℕ := fun z =>
    if z=14 then [11,13] else if z=18 then [11,17] else
    if z=26 then [13,17,19,23] else if z=42 then [11,13,17,23,29,31,41] else []
  ∀ p ∈ bans x, ¬ p ∣ n := by
  intro bans p hp dvd
  let W : List (Finset ℕ) := [{3,11},{1,13},{7,11},{1,17},{1,3,9,13},{9,17},{7,19},{3,23},
    {9,33},{3,39},{1,3,21,17},{3,7,9,23},{1,3,9,29},{1,3,7,31},{1,41}]
  have table : ∀ z ∈ ([2,6,14,18,26,42] : List ℕ), ∀ r ∈ bans z,
      Nat.Coprime 5103 r ∧ ∃ S ∈ W, (∑ d ∈ S,d) = z ∧ (∀ d ∈ S, d ∣ 5103*r ∧ d < 5103*r) := by
    unfold bans W
    decide +kernel
  obtain ⟨cop,S,_,e,s⟩ := table x gaps p hp
  have dv := cop.mul_dvd_of_dvd_of_dvd core dvd
  refine fail ⟨S,?_,e⟩
  intro d hd
  obtain ⟨v,w⟩ := s d hd
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans v dv,lt_of_lt_of_le w (Nat.le_of_dvd pos dv)⟩

/-- Factor the equation for the excess and recover both primes by division. -/
lemma factor_pair (u A x p q : ℕ) (lt : A < 2*u) (pq : p < q)
    (low : A*(p+1) < 2*(u*p)) (eq : A*(p+1)*(q+1) = 2*(u*p*q)+x) :
    let B := 2*u-A
    let C := 2*u*A-B*x
    ∃ t ∈ C.divisors, t*t < C ∧ B ∣ A+t ∧ B ∣ A+C/t ∧
      (A+t)/B=p ∧ (A+C/t)/B=q := by
  intro B C
  have rel : B+A=2*u := Nat.sub_add_cancel lt.le
  have hb : 0 < B := by omega
  have hp : A < B*p := by nlinarith only [congrArg (· * p) rel,low]
  have hl := Nat.mul_lt_mul_of_pos_left pq hb
  let t := B*p-A
  let s := B*q-A
  have tp : A+t=B*p := by unfold t; omega
  have sq : A+s=B*q := by unfold s; omega
  have pos : 0 < t := by unfold t; omega
  have ts : t < s := by omega
  have h : t*q + x = A*(p+1) := by
    nlinarith only [congrArg (· * q) tp,congrArg (fun z => z*p*q) rel,eq]
  have id : t*s + B*x = 2*u*A := by
    suffices t*s + B*x + t*A = 2*u*A + t*A from Nat.add_right_cancel this
    calc
      _ = t*(A+s) + B*x := by ring
      _ = t*(B*q) + B*x := by rw [sq]
      _ = B * (t*q + x) := by ring
      _ = B * (A*(p+1)) := by rw [h]
      _ = (B*p+B)*A := by ring
      _ = _ := by rw [←tp]; nlinarith only [congrArg (· * A) rel]
  have fact : C=t*s := by unfold C; omega
  have div : C/t=s := Nat.div_eq_of_eq_mul_right pos fact
  refine ⟨t,Nat.mem_divisors.mpr ⟨⟨s,fact⟩,?_⟩,?_,⟨p,tp⟩,⟨q,by rw [div,sq]⟩,
    Nat.div_eq_of_eq_mul_right hb tp,by rw [div];exact Nat.div_eq_of_eq_mul_right hb sq⟩
  · rw [fact]; exact (Nat.mul_pos pos (pos.trans ts)).ne'
  · rw [fact]; exact Nat.mul_lt_mul_of_pos_left ts pos

lemma residue_three (p q A x : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (lp : 11 ≤ p) (pq : p < q) (eq : (A*(p+1)*(q+1)) % 10206 = x)
    (x2 : x%3 = 2) : 13 ≤ p ∧ 19 ≤ q ∧ p%3 = 1 ∧ q%3 = 1 ∧ A%3 = 2 := by
  have nz (r : ℕ) (pr : Nat.Prime r) (lr : 11 ≤ r) : r%3 ≠ 0 := by
    intro e
    rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero e) with e|e <;> omega
  have e3 : (A*(p+1)*(q+1)) % 3 = 2 := by omega
  have ep : p%3=1 := by
    have nd := nz p hp lp
    by_contra! h
    have d : 3 ∣ p+1 := by omega
    have d' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d A) (q+1)
    omega
  have eq' : q%3=1 := by
    have nd := nz q hq (by omega)
    by_contra! h
    have d : 3 ∣ q+1 := by omega
    have d' := dvd_mul_of_dvd_right d (A*(p+1))
    omega
  have em : A%3=2 := by
    have h : (p+1)%3=2 := by omega
    have k : (q+1)%3=2 := by omega
    rw [Nat.mul_mod,Nat.mul_mod A,h,k] at e3
    omega
  refine ⟨by omega,?_,ep,eq',em⟩
  by_contra! small
  have : q=16 := by omega
  exact (show ¬ Nat.Prime 16 by decide) (this ▸ hq)

/-- Excess prime to 3. Both missing primes are 1 modulo 3. -/
def H1 : Prop :=
  ∀ u : ℕ, u*247 < 10^21 → Odd u → 7 ∣ u → ¬5 ∣ u → u.primeFactors.card=7 →
    6 ≤ u.factorization 3 → u.factorization 3 < 8 →
    ∀ x ∈ ([2,14,26] : List ℕ),
    let A := ∑ d ∈ u.divisors,d
    let B := 2*u-A
    let C := 2*u*A-B*x
    0 < B → A%3 = 2 → Nat.gcd u A ∣ x →
    ∀ t ∈ C.divisors, t*t < C → B ∣ A+t → B ∣ A+C/t →
    let p := (A+t)/B
    let q := (A+C/t)/B
    Nat.Prime p → Nat.Prime q → 13 ≤ p → 19 ≤ q → p%3 = 1 → q%3 = 1 → p < q →
    ¬p ∣ u → ¬q ∣ u → A*(p+1)*(q+1)%10206 = x →
    let bans : List ℕ := if x=14 then [11,13] else if x=26 then [13,17,19,23] else []
    (∀ r ∈ bans, ¬r ∣ u*p*q) → 10^21 ≤ u*p*q

/-- Excess divisible by 3, with 3-adic valuation one or two. -/
def H2 : Prop :=
  ∀ u : ℕ, u*143 < 10^21 → Odd u → 7 ∣ u → ¬5 ∣ u → u.primeFactors.card=7 →
    6 ≤ u.factorization 3 → u.factorization 3 < 8 →
    ∀ x ∈ ([6,18,42] : List ℕ),
    let A := ∑ d ∈ u.divisors,d
    let B := 2*u-A
    let C := 2*u*A-B*x
    0 < B → ¬27 ∣ A → Nat.gcd u A ∣ x →
    ∀ t ∈ C.divisors, t*t < C → B ∣ A+t → B ∣ A+C/t →
    let p := (A+t)/B
    let q := (A+C/t)/B
    Nat.Prime p → Nat.Prime q → 11 ≤ p → p < q →
    ¬p ∣ u → ¬q ∣ u → A*(p+1)*(q+1)%10206 = x →
    let bans : List ℕ := if x=18 then [11,17] else if x=42 then [11,13,17,23,29,31,41] else []
    (∀ r ∈ bans, ¬r ∣ u*p*q) → 10^21 ≤ u*p*q

lemma finish_pairs (h1 : H1) (h2 : H2) (u x A p q : ℕ)
    (hu : Odd u) (h7 : 7 ∣ u) (h5 : ¬5 ∣ u) (hc : u.primeFactors.card=7)
    (h6 : 6 ≤ u.factorization 3) (h8 : u.factorization 3 < 8) (ha : A = ∑ d ∈ u.divisors,d)
    (hA : A < 2*u) (gaps : x ∈ ([2,6,14,18,26,42] : List ℕ))
    (pr : Nat.Prime p) (qr : Nat.Prime q) (lp : 11 ≤ p) (pq : p < q)
    (np : ¬p ∣ u) (nq : ¬q ∣ u) (low : A*(p+1) < 2*(u*p))
    (eq : A*(p+1)*(q+1) = 2*(u*p*q)+x) (core : 5103 ∣ u*p*q)
    (bans : let F : ℕ → List ℕ := fun z =>
      if z=14 then [11,13] else if z=18 then [11,17] else
      if z=26 then [13,17,19,23] else if z=42 then [11,13,17,23,29,31,41] else []
      ∀ r ∈ F x, ¬r ∣ u*p*q) : 10^21 ≤ u*p*q := by
  by_contra! small
  have modx : A*(p+1)*(q+1)%10206 = x := by
    have : x < 10206 := by simp at gaps; omega
    omega
  have gcd : Nat.gcd u A ∣ x := by
    have d1 : Nat.gcd u A ∣ 2*(u*p*q) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u A) p) q) 2
    rw [Nat.dvd_add_iff_right d1,←eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right u A) _) _
  obtain ⟨t,mem,lt,d1,d2,rp,rq⟩ := factor_pair u A x p q hA pq low eq
  by_cases div : x%3 = 2
  · have hx : x ∈ ([2,14,26] : List ℕ) := by simp at gaps ⊢; omega
    obtain ⟨pl,ql,mp,mq,ma⟩ := residue_three p q A x pr qr lp pq modx div
    have size : u*247 < 10^21 := by
      rw [mul_assoc] at small
      exact lt_of_le_of_lt (Nat.mul_le_mul_left u (Nat.mul_le_mul pl ql)) small
    have h := h1 u size hu h7 h5 hc h6 h8 x hx
    dsimp only at h
    rw [←ha] at h
    specialize h (by omega) ma gcd t mem lt d1 d2
    rw [rp,rq] at h
    apply small.not_ge
    apply h pr qr pl ql mp mq pq np nq modx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> exact bans
  · have hx : x ∈ ([6,18,42] : List ℕ) := by simp at gaps ⊢; omega
    have ma : ¬27 ∣ A := by
      intro d
      have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d (p+1)) (q+1)
      simp at hx
      omega
    have lq : 13 ≤ q := by
      by_contra! l
      have : q=12 := by omega
      exact (show ¬ Nat.Prime 12 by decide) (this ▸ qr)
    have size : u*143 < 10^21 := by
      rw [mul_assoc] at small
      exact lt_of_le_of_lt (Nat.mul_le_mul_left u (Nat.mul_le_mul lp lq)) small
    have h := h2 u size hu h7 h5 hc h6 h8 x hx
    dsimp only at h
    rw [←ha] at h
    specialize h (by omega) ma gcd t mem lt d1 d2
    rw [rp,rq] at h
    apply small.not_ge
    apply h pr qr lp pq np nq modx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> exact bans

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 n hn ho ha hp h3 hc h6 h8 h5 h7
  by_contra bad
  have pos : 0 < n := by obtain ⟨a,h⟩ := ho; omega
  let x := (∑ d ∈ n.properDivisors,d) - n
  obtain ⟨gaps,fail,p,q,pr,qr,lp,pq,ep,eq⟩ := six_gaps n hn ho ha hp h3 hc h6 h5 h7 bad
  have core := divisor_core n ho h6 h7
  have bans := forbid_small n x pos core gaps fail
  obtain ⟨v,nv,hv,nq,cv,fv,sv⟩ := split_one n q pos qr eq
  obtain ⟨u,vu,hu,np,cu,fu,su⟩ := split_one v p hv pr ((fv p pq.ne).trans ep)
  have e : n=u*p*q := by rw [nv,vu]
  have un : u ∣ n := by rw [e,mul_assoc];exact dvd_mul_right _ _
  have vn : v ∣ n := ⟨q,nv⟩
  have vl : v < n := by
    rw [nv]
    simpa using Nat.mul_lt_mul_of_pos_left qr.one_lt hv
  have uv : u < v := by
    rw [vu]
    simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt hu
  have uf := hp u (Nat.mem_properDivisors.mpr ⟨un,uv.trans vl⟩)
  have vf := hp v (Nat.mem_properDivisors.mpr ⟨vn,vl⟩)
  let A := ∑ d ∈ u.divisors,d
  have hA : A < 2*u := by
    unfold A
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at uf
    omega
  have low : A*(p+1) < 2*(u*p) := by
    unfold A
    rw [←su,←vu,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at vf
    omega
  have val : A*(p+1)*(q+1) = 2*(u*p*q)+x := by
    unfold A x
    rw [←su,←sv,←e,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  have div7 : 7 ∣ u := by
    rw [e] at h7
    have d7 : Nat.Prime 7 := by decide
    rw [d7.dvd_mul,d7.dvd_mul] at h7
    rcases h7 with (a|a)|a
    · exact a
    · rcases (Nat.dvd_prime pr).mp a with h|h <;> omega
    · rcases (Nat.dvd_prime qr).mp a with h|h <;> omega
  have od : Odd u := by rw [e,Nat.odd_mul,Nat.odd_mul] at ho;exact ho.1.1
  have f3 : u.factorization 3 = n.factorization 3 :=
    (fu 3 (by omega)).trans (fv 3 (by omega))
  have qn : ¬ q ∣ u := fun h => nq (by rw [vu]; exact dvd_mul_of_dvd_left h p)
  apply hn.not_ge
  rw [e]
  exact finish_pairs h1 h2 u x A p q od div7 (fun h => h5 (dvd_trans h un)) (by omega)
    (by omega) (by omega) rfl hA gaps pr qr lp pq np qn low val (e ▸ core) (e ▸ bans)
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R2
