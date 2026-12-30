import OMAReductions.R_oeis_a389523_R2

-- Source: https://oeis.org/A389523 (Zhi-Wei Sun, 16 November 2025)
-- Credit: @JeremyDevs for the statement
-- Credit: @para1lel for the parent #288878 and practical prefix argument
-- Credit: @JJYYY-JJY for the practical-number lemma in A209312
-- Credit: @kumagi for the residual convolution and signed weights
-- The character calculation is adapted from #384375.

/-!
# A389523, the signed estimate

Group the quadruples by r = d²m. The first factor X(n-r) counts
admissible x with the second coordinate recovered by a square root.
The other factor uses just divisors of r. Both tests are explicit:
the practical condition is replaced by inequalities on divisor prefixes.

The sign of a negative contribution depends only on r, since
removing d² preserves all parities at inert primes. In this case
every available d costs one. Otherwise the gain is the product
of the adjusted split exponents plus one in each factor, minus one
for the deleted unit.

Odd losses are confined to 315 and multiples of nine at least 2835.
Even losses start at 560 in the classes 1,3 modulo eight and at
1260 in the classes 5,7, with different square-divisibility constraints.
We exhibit witnesses at these cutoffs for infinitely many inputs.
Both remaining convolution inequalities are necessary as well as
jointly sufficient. No estimate for their general size is assumed.
-/

namespace OMA.R_oeis_a389523_R2_H2_R1
open OMA.S_oeis_a389523 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a209312.R1.H2.R2.lean#L20-L134 (via LTS Wiki)
lemma covers_insert {s : Finset ℕ} {d : ℕ} (hs : (∀ k : ℕ, k ≤ ∑ a ∈ s, a → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ a ∈ t, a = k)) (hds : d ∉ s)
    (hd : d ≤ (∑ a ∈ s, a) + 1) : (∀ k : ℕ, k ≤ ∑ a ∈ insert d s, a → ∃ t : Finset ℕ, t ⊆ insert d s ∧ ∑ a ∈ t, a = k) := by
  intro k hk
  rw [sum_insert hds] at hk
  by_cases h : k ≤ ∑ a ∈ s, a
  · obtain ⟨t, ht, heq⟩ := hs k h
    exact ⟨t, ht.trans (subset_insert _ _), heq⟩
  · obtain ⟨t, ht, heq⟩ := hs (k - d) (by omega)
    have hdt : d ∉ t := fun h ↦ hds (ht h)
    refine ⟨insert d t, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (ht ha)
    · rw [sum_insert hdt, heq]
      omega

lemma covers_of_prefix_bounds (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ≤ (∑ a ∈ s.filter (· < d), a) + 1) : (∀ k : ℕ, k ≤ ∑ a ∈ s, a → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ a ∈ t, a = k) := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro k hk
    have heq : k = 0 := by simpa using hk
    exact ⟨∅, empty_subset _, by simp [heq]⟩
  | insert d s hd ih =>
    have hds : d ∉ s := fun h ↦ (lt_irrefl d) (hd d h)
    refine covers_insert ?_ hds ?_
    · apply ih
      intro a ha
      have h := hs a (mem_insert_of_mem ha)
      rwa [filter_insert, if_neg (not_lt_of_ge (hd a ha).le)] at h
    · have h := hs d (mem_insert_self d s)
      rwa [filter_insert, if_neg (lt_irrefl d), filter_true_of_mem hd] at h

theorem prefix_criterion (a : ℕ) : Good a ↔ ∀ j ∈ (2*a).divisors,
    j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1 := by
  constructor
  · rintro (h|h) j hj
    · exact False.elim ((Nat.mem_divisors.mp hj).2 h)
    by_contra! hgap
    let k := (∑ t ∈ (2*a).divisors with t<j, t)+1
    have hk : k < j := hgap
    have hj' : j ≤ ∑ t ∈ (2*a).divisors, t := single_le_sum (fun t _ => Nat.zero_le t) hj
    obtain ⟨s,hs,he⟩ := h.2 k (hk.le.trans hj')
    have hsub : s ⊆ (2*a).divisors.filter (· < j) := by
      intro b hb
      have ht : b ≤ k := by
        rw [← he]
        exact single_le_sum (fun i _ => Nat.zero_le i) hb
      exact mem_filter.mpr ⟨hs hb,ht.trans_lt hk⟩
    have hle := sum_le_sum_of_subset (f:=fun t : ℕ => t) hsub
    rw [he] at hle
    unfold k at hle
    omega
  intro h
  by_cases he : 2*a=0
  · exact .inl he
  exact .inr ⟨by omega,covers_of_prefix_bounds _ h⟩

/-- Every odd admissible coordinate except one must be a multiple of three. -/
theorem odd_good (x : ℕ) (h : Good x) (ho : Odd x) : x=1 ∨ 3 ∣ x := by
  by_contra! hh
  have hx : 0 < x := by rcases ho with ⟨a,ha⟩;omega
  have hg : Practical (2*x) := h.resolve_left (by omega)
  have hx' : 4 ≤ 2*x := by omega
  have he : 2*x ≤ ∑ t ∈ (2*x).divisors, t := single_le_sum (fun t _ => Nat.zero_le t)
    (Nat.mem_divisors_self _ (by omega))
  obtain ⟨s,hs,hsum⟩ := hg.2 4 (hx'.trans he)
  have sub : s ⊆ ({1,2}:Finset ℕ) := by
    intro i hi
    have hle : i ≤ 4 := by rw [← hsum];exact single_le_sum (fun j _ => Nat.zero_le j) hi
    have hd := Nat.dvd_of_mem_divisors (hs hi)
    have hi' := Nat.pos_of_mem_divisors (hs hi)
    rw [Nat.odd_iff] at ho
    simp only [mem_insert,mem_singleton]
    interval_cases i <;> omega
  have := sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  norm_num [hsum] at this

open ArithmeticFunction

lemma local_sum (p k : ℕ) (hp : Nat.Prime p) :
    (∑ d ∈ (p^k).divisors, ZMod.χ₈' d) =
    if p=2 then 1 else if p%8=5 ∨ p%8=7 then (if Even k then 1 else 0)
    else (k:ℤ)+1 := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow,map_pow]
  by_cases he : p=2
  · rw [if_pos he, ZMod.χ₈'_nat_eq_if_mod_eight, if_pos (by omega)]
    simp
  rw [if_neg he,ZMod.χ₈'_nat_eq_if_mod_eight]
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr he
  rw [if_neg (show p%2 ≠ 0 by omega)]
  by_cases hb : p%8=5 ∨ p%8=7
  · rw [if_pos hb, if_neg (show ¬(p%8=1 ∨ p%8=3) by omega)]
    have eq := geom_sum_mul (-1:ℤ) (k+1)
    rw [pow_succ] at eq
    by_cases hk : Even k
    · rw [if_pos hk]
      rw [hk.neg_one_pow] at eq
      linarith
    rw [if_neg hk]
    rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow] at eq
    linarith
  rw [if_neg hb,if_pos (show p%8=1 ∨ p%8=3 by omega)]
  simp

lemma factors (m : ℕ) (hm : m ≠ 0) :
    let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
      (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
    (∑ j ∈ m.divisors, ZMod.χ₈' j) = ((∏ p ∈ m.primeFactors, w p : ℕ) : ℤ) := by
  intro w
  let f : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₈' n,by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change ZMod.χ₈' (1:ℕ) = 1
      simp
    intro i j _
    change ZMod.χ₈' ((i*j:ℕ) : ZMod 8) = ZMod.χ₈' i * ZMod.χ₈' j
    rw [Nat.cast_mul,map_mul]
  let F : ArithmeticFunction ℤ := f * ↑ArithmeticFunction.zeta
  have hf' : F.IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have hsum (a : ℕ) : F a = ∑ d ∈ a.divisors, ZMod.χ₈' d :=
    coe_mul_zeta_apply (f:=f)
  rw [← hsum,IsMultiplicative.multiplicative_factorization F hf' hm]
  simp only [Finsupp.prod,Nat.support_factorization]
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [hsum,local_sum p _ (Nat.prime_of_mem_primeFactors hp)]
  unfold w
  split_ifs <;> simp

/-- Removing any square divisor leaves the inert parities unchanged.
Only the split exponents need to be adjusted for each d. -/
theorem square_quotient (r d m : ℕ) (hr : 0 < r) (he : r=d^2*m) :
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    (∑ e ∈ m.divisors.erase 1, ZMod.χ₈' e) =
      if A r then ((B r d - 1 : ℕ) : ℤ) else -1 := by
  intro A B
  have hm : m ≠ 0 := right_ne_zero_of_mul (he ▸ hr.ne' : d^2*m ≠ 0)
  have hd : d^2 ≠ 0 := left_ne_zero_of_mul (he ▸ hr.ne' : d^2*m ≠ 0)
  let w := fun p : ℕ => if p=2 then 1 else if p%8=5 ∨ p%8=7 then
      (if Even (m.factorization p) then 1 else 0) else m.factorization p+1
  have hprod : (∑ j ∈ m.divisors, ZMod.χ₈' j) = ((∏ p ∈ r.primeFactors, w p : ℕ) : ℤ) := by
    have h : (∑ j ∈ m.divisors, ZMod.χ₈' j) = ((∏ p ∈ m.primeFactors, w p : ℕ) : ℤ) :=
      factors m hm
    rw [h]
    congr 1
    have hs := Nat.primeFactors_mono (show m∣r from ⟨d^2,by rw [he,mul_comm]⟩) hr.ne'
    apply prod_subset hs
    intro p hp hn
    have hx := Nat.prime_of_mem_primeFactors hp
    have hz := Nat.factorization_eq_zero_of_not_dvd
      (show ¬ p ∣ m from fun h => hn (Nat.mem_primeFactors.mpr ⟨hx,h,hm⟩))
    simp [w,hz]
  have hv (p : ℕ) : r.factorization p = 2*d.factorization p + m.factorization p := by
    rw [he,Nat.factorization_mul hd hm,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have hp (p : ℕ) : Even (r.factorization p) ↔ Even (m.factorization p) := by
    rw [Nat.even_iff,Nat.even_iff,hv]
    omega
  have hsum := sum_erase_add m.divisors (fun e : ℕ => ZMod.χ₈' e)
      (Nat.one_mem_divisors.mpr hm)
  rw [Nat.cast_one,map_one,hprod] at hsum
  by_cases ha : A r
  · have hB : ∏ p ∈ r.primeFactors, w p = B r d := by
      unfold B
      rw [prod_filter]
      apply prod_congr rfl
      intro p hpr
      have hprime := Nat.prime_of_mem_primeFactors hpr
      have ho := Nat.Prime.mod_two_eq_one_iff_ne_two hprime
      unfold w
      by_cases hb : p%8=5 ∨ p%8=7
      · rw [if_neg (by omega : p ≠ 2),if_pos hb,if_pos ((hp p).mp (ha p hpr hb)),if_neg (by omega)]
      rw [if_neg hb,hv]
      split_ifs <;> omega
    have hpos : 0 < B r d := prod_pos fun _ _ => Nat.succ_pos _
    rw [if_pos ha]
    omega
  rw [if_neg ha]
  unfold A at ha
  push Not at ha
  obtain ⟨p,hpr,hb,ho⟩ := ha
  have hz : w p=0 := by
    unfold w
    rw [if_neg (by omega : p≠2),if_pos hb,if_neg (mt (hp p).mpr ho)]
  rw [prod_eq_zero hpr hz,Nat.cast_zero] at hsum
  omega

lemma pair_iff (t x z : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    (Good x ∧ Good z ∧ 2*x^2+z^2=t) ↔ x ∈ X t ∧ z=(t-2*x^2).sqrt := by
  intro G X
  constructor
  · rintro ⟨hx,hz,he⟩
    have hs : z=(t-2*x^2).sqrt := by rw [← he,Nat.add_sub_cancel_left,sq z,Nat.sqrt_eq]
    have hl : x ≤ (t/2).sqrt := by rw [Nat.le_sqrt,← sq];omega
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,hs⟩
    dsimp only
    rw [← hs]
    exact ⟨(prefix_criterion _).mp hx,(prefix_criterion _).mp hz,he⟩
  rintro ⟨h,rfl⟩
  obtain ⟨hx,hz,he⟩ := (mem_filter.mp h).2
  exact ⟨(prefix_criterion _).mpr hx,(prefix_criterion _).mpr hz,he⟩

lemma scale_iff (r d m : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    (Good d ∧ 0 < d ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ r=d^2*m) ↔
    d ∈ D r ∧ m=r/d^2 := by
  intro G D
  constructor
  · rintro ⟨hg,hd,hm,hl,hc,rfl⟩
    have ht : 0 < d^2*m := by positivity
    have hx := Nat.mul_div_cancel_left m (pow_pos hd 2)
    refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _,ht.ne'⟩,?_⟩,hx.symm⟩
    dsimp only
    rw [hx]
    exact ⟨(prefix_criterion _).mp hg,dvd_mul_right _ _,hm,hl,hc⟩
  rintro ⟨h,rfl⟩
  obtain ⟨hd,hg,he,hm,hl,hc⟩ := mem_filter.mp h
  exact ⟨(prefix_criterion _).mpr hg,Nat.pos_of_mem_divisors hd,hm,hl,hc,(Nat.mul_div_cancel' he).symm⟩

lemma in_fiber (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (r : ℕ) (hr : r ≤ n) (x z d m : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    ((x,z,d,m) ∈ S ∧ d^2*m=r) ↔
      (x,d) ∈ X (n-r) ×ˢ D r ∧ z=(n-r-2*x^2).sqrt ∧ m=r/d^2 := by
  intro G X D
  have hP : (Good x ∧ Good z ∧ 2*x^2+z^2=n-r) ↔
      x ∈ X (n-r) ∧ z=(n-r-2*x^2).sqrt := pair_iff _ _ _
  have hD : (Good d ∧ 0 < d ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ r=d^2*m) ↔
      d ∈ D r ∧ m=r/d^2 := scale_iff _ _ _
  rw [hS,mem_product]
  constructor
  · rintro ⟨⟨hx,hz,hd,h₁,h₂,h₃,h₄,h₅⟩,he⟩
    obtain ⟨hX,hz'⟩ := hP.mp ⟨hx,hz,by omega⟩
    obtain ⟨hY,hm'⟩ := hD.mp ⟨hd,h₁,h₂,h₃,h₄,he.symm⟩
    exact ⟨⟨hX,hY⟩,hz',hm'⟩
  rintro ⟨⟨hX,hY⟩,hz',hm'⟩
  obtain ⟨hx,hz,ht⟩ := hP.mpr ⟨hX,hz'⟩
  obtain ⟨hd,h₁,h₂,h₃,h₄,he⟩ := hD.mpr ⟨hY,hm'⟩
  exact ⟨⟨hx,hz,hd,h₁,h₂,h₃,h₄,by omega⟩,he.symm⟩

/-- Every weight in the quotient variable gives a one-dimensional convolution. -/
theorem convolution (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (f : ℕ → ℤ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    (∑ t ∈ S, f t.2.2.2) =
      ∑ r ∈ Icc 1 n, ((X (n-r)).card:ℤ) * ∑ d ∈ D r, f (r/d^2) := by
  intro G X D
  let R := fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1^2*t.2.2.2
  have hr : ∀ t ∈ S, R t ∈ Icc 1 n := by
    rintro ⟨x,z,d,m⟩ ht
    obtain ⟨_,_,_,hd,hm,_,_,he⟩ := (hS x z d m).mp ht
    have hp : 0 < d^2*m := by positivity
    exact mem_Icc.mpr ⟨hp,by dsimp only [R];omega⟩
  rw [← sum_fiberwise_of_maps_to hr]
  apply sum_congr rfl
  intro r h
  have hf (x z d m : ℕ) : (x,z,d,m) ∈ S.filter (fun t => R t=r) ↔
      (x,d) ∈ X (n-r) ×ˢ D r ∧ z=(n-r-2*x^2).sqrt ∧ m=r/d^2 := by
    rw [mem_filter]
    exact in_fiber n S hS r (mem_Icc.mp h).2 x z d m
  calc
    _ = ∑ u ∈ X (n-r) ×ˢ D r, f (r/u.2^2) := by
      apply sum_bij (fun t _ => (t.1,t.2.2.1))
      · rintro ⟨x,z,d,m⟩ ht
        exact ((hf x z d m).mp ht).1
      · rintro ⟨x,z,d,m⟩ ht ⟨y,w,b,k⟩ hs e
        change (x,d)=(y,b) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨_,rfl,rfl⟩ := (hf x z d m).mp ht
        obtain ⟨_,rfl,rfl⟩ := (hf x w d k).mp hs
        rfl
      · rintro ⟨x,d⟩ hx
        exact ⟨(x,(n-r-2*x^2).sqrt,d,r/d^2),(hf _ _ _ _).mpr ⟨hx,rfl,rfl⟩,rfl⟩
      rintro ⟨x,z,d,m⟩ ht
      exact congrArg f ((hf x z d m).mp ht).2.2
    _ = _ := by simp only [sum_product,sum_const,nsmul_eq_mul]

lemma mul_square (m k : ℕ) (h : ∀ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) → Even (m.factorization p)) :
    ∀ p ∈ (k^2*m).primeFactors, (p%8=5 ∨ p%8=7) → Even ((k^2*m).factorization p) := by
  intro p hp hr
  obtain ⟨hprime,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hm := right_ne_zero_of_mul hn
  have hv : Even (m.factorization p) := by
    by_cases e : p ∣ m
    · exact h p (Nat.mem_primeFactors.mpr ⟨hprime,e,hm⟩) hr
    rw [Nat.factorization_eq_zero_of_not_dvd e]
    exact ⟨0,rfl⟩
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn) hm,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  exact (even_two.mul_right _).add hv

lemma inert_dvd (p a b : ℕ) (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (hd : p ∣ a^2+2*b^2) : p ∣ a ∧ p ∣ b := by
  let : Fact (p.Prime) := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hb : (b : ZMod p) = 0 := by
    by_contra e
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(a : ZMod p)/b,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 e)]
      linear_combination -h
    have := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mp hs
    omega
  rw [hb] at h
  have ha : (a : ZMod p) = 0 := by simpa using h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ha,(ZMod.natCast_eq_zero_iff _ _).mp hb⟩

lemma inert (m : ℕ) (h : ∃ a b : ℕ, m = a^2+2*b^2) :
    ∀ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) → Even (m.factorization p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hp hr
    obtain ⟨a,b,he⟩ := h
    obtain ⟨hprime,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    rw [he] at hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_dvd p a b hprime hr hd
    have eq : m = p^2*(a^2+2*b^2) := by rw [he];ring
    have hl : a^2+2*b^2 < m := by
      have ht : 0 < a^2+2*b^2 := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at eq;omega)
      rw [eq]
      exact lt_mul_of_one_lt_left ht (one_lt_pow₀ hprime.one_lt (by decide))
    rw [eq] at hp ⊢
    exact mul_square _ p (ih _ hl ⟨a,b,rfl⟩) p hp hr

set_option maxHeartbeats 0 in
lemma small_split :
    ∀ m ∈ range 65, m%8=1 ∨ m%8=3 → m≠35 →
      ∃ a ∈ range 9, ∃ b ∈ range 6, m = a^2+2*b^2 := by
  decide +kernel

lemma bad_size (r d : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    d ∈ D r → ¬A r → 35*d^2 ≤ r ∧ 3 ≤ d ∧ (Odd d → r=315 ∨ 9 ≤ d) := by
  intro G D A hd ha
  obtain ⟨hg,h₀,h₁,h₂,h₃,he⟩ :=
    (scale_iff r d (r/d^2)).mpr ⟨hd,rfl⟩
  let m := r/d^2
  have hm : 1 < m := h₁
  have hmul : r = d^2*m := he
  have hsplit : m=35 ∨ 65 ≤ m := by
    by_contra! h
    obtain ⟨a,_,b,_,he'⟩ := small_split m (mem_range.mpr h.2) h₃ h.1
    have hrep : ∃ a b : ℕ, r=a^2+2*b^2 := by
      refine ⟨d*a,d*b,?_⟩
      rw [hmul,he']
      ring
    exact ha (inert r hrep)
  have hl : 35 ≤ m := by omega
  have hs : 3 ≤ d := by
    by_contra! ht
    have hb : (2*d+1)^2 ≤ 5^2 := Nat.pow_le_pow_left (by omega) _
    change m ≤ _ at h₂
    omega
  refine ⟨by rw [hmul,mul_comm];exact Nat.mul_le_mul_left _ hl,hs,?_⟩
  intro ho
  have h := odd_good d hg ho
  rw [Nat.odd_iff] at ho
  by_cases h₄ : d=3
  · left
    change m ≤ _ at h₂
    rw [h₄] at hmul h₂
    omega
  right
  omega

lemma parity_support (n r x d : ℕ) (hr : r ≤ n) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    x ∈ X (n-r) → d ∈ D r →
    (r%8=1 ∨ r%8=3 ∨ (n%8=1 ∨ n%8=3) ∧ r%8=0 ∧ d%4=0 ∨
      (n%8=5 ∨ n%8=7) ∧ r%8=4 ∧ d%4=2) := by
  intro G X D hx hd
  obtain ⟨_,_,ht⟩ := (pair_iff (n-r) x (n-r-2*x^2).sqrt).mpr ⟨hx,rfl⟩
  obtain ⟨_,_,_,_,hc,he⟩ := (scale_iff r d (r/d^2)).mpr ⟨hd,rfl⟩
  have hr' : r%8=1 ∨ r%8=3 ∨ r%8=0 ∧ d%4=0 ∨ r%8=4 ∧ d%4=2 := by
    have e : r%8=((d%8)^2%8*((r/d^2)%8))%8 := by
      conv_lhs => rw [he,Nat.mul_mod,Nat.pow_mod]
    have hh := Nat.mod_lt d (by decide : 0<8)
    interval_cases hd' : d%8 <;> rcases hc with h|h <;> rw [h] at e <;> norm_num at e <;> omega
  have sqres (a : ℕ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0<8)
    interval_cases h : a%8 <;> decide
  have h₁ := sqres x
  have h₂ := sqres (n-r-2*x^2).sqrt
  rw [Nat.odd_iff] at ho
  omega

/-- If 2d contains exactly two factors of two, the sum of its
power-of-two divisors is 7. Representing 8 forces a small odd prime. -/
lemma next_prime (d : ℕ) (hg : Good d) (hd : 6 ≤ d) (he : d%4=2) :
    3 ∣ d ∨ 5 ∣ d ∨ 7 ∣ d := by
  by_contra! h
  have hp : Practical (2*d) := hg.resolve_left (by omega)
  have hle : 2*d ≤ ∑ t ∈ (2*d).divisors, t := single_le_sum (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors_self _ (by omega))
  obtain ⟨s,hs,hsum⟩ := hp.2 8 (by omega)
  have sub : s ⊆ ({1,2,4}:Finset ℕ) := by
    intro i hi
    have hi₁ : i ≤ 8 := by rw [← hsum];exact single_le_sum (fun j _ => Nat.zero_le j) hi
    have hi₂ := Nat.pos_of_mem_divisors (hs hi)
    have hi₃ := Nat.dvd_of_mem_divisors (hs hi)
    simp only [mem_insert,mem_singleton]
    interval_cases i <;> omega
  have := sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  norm_num [hsum] at this

theorem loss_support (n r x d : ℕ) (hr : r ≤ n) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      (n%8=1 ∨ n%8=3) ∧ 16 ∣ r ∧ 560 ≤ r ∨
      (n%8=5 ∨ n%8=7) ∧ r%8=4 ∧ (9 ∣ r ∨ 25 ∣ r ∨ 49 ∣ r) ∧ 1260 ≤ r
    x ∈ X (n-r) → d ∈ D r → ¬A r → E r := by
  intro G X D A E hx hd ha
  have hs := parity_support n r x d hr ho hx hd
  obtain ⟨h₁,h₂,h₃⟩ := bad_size r d hd ha
  have big (a : ℕ) (he : a ≤ d) : 35*a^2 ≤ r :=
    le_trans (Nat.mul_le_mul_left 35 (Nat.pow_le_pow_left he 2)) h₁
  have hm := (scale_iff r d (r/d^2)).mpr ⟨hd,rfl⟩
  have dvd : d^2 ∣ r := (mem_filter.mp hd).2.2.1
  have lift (a : ℕ) (ha : a ∣ d) : a^2 ∣ r := (pow_dvd_pow_of_dvd ha 2).trans dvd
  have ht : Odd d ∨ r%2=0 := by
    by_cases he : Odd d
    · exact .inl he
    right
    rw [Nat.odd_iff] at he
    have hv : d ∣ r := (dvd_pow_self d (by decide : 2≠0)).trans dvd
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (show 2 ∣ d by omega) hv)
  have odd3 (h : r%8=1 ∨ r%8=3) : 9 ∣ r := by
    have ho := ht.resolve_right (by omega)
    exact lift 3 ((odd_good d hm.1 ho).resolve_left (by omega))
  unfold E
  rcases hs with h|h|h|h
  · rcases h₃ (ht.resolve_right (by omega)) with he|he
    · exact .inl he
    exact .inr (.inl ⟨.inl h,odd3 (.inl h),big 9 he⟩)
  · rcases h₃ (ht.resolve_right (by omega)) with he|he
    · exact .inl he
    exact .inr (.inl ⟨.inr h,odd3 (.inr h),big 9 he⟩)
  · exact .inr (.inr (.inl ⟨h.1,lift 4 (by omega),big 4 (by omega)⟩))
  refine .inr (.inr (.inr ⟨h.1,h.2.1,?_,big 6 (by omega)⟩))
  rcases next_prime d hm.1 (by omega) h.2.2 with he|he|he
  · exact .inl (lift 3 he)
  · exact .inr (.inl (lift 5 he))
  exact .inr (.inr (lift 7 he))

lemma one_residual (n r : ℕ) (hr : r ∈ Icc 1 n) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      (n%8=1 ∨ n%8=3) ∧ 16 ∣ r ∧ 560 ≤ r ∨
      (n%8=5 ∨ n%8=7) ∧ r%8=4 ∧ (9 ∣ r ∨ 25 ∣ r ∨ 49 ∣ r) ∧ 1260 ≤ r
    let gain := fun r : ℕ => if A r then
      (X (n-r)).card * ∑ d ∈ D r, (B r d-1) else 0
    let loss := fun r : ℕ => if E r ∧ ¬A r then (X (n-r)).card * (D r).card else 0
    let f := fun m : ℕ => ∑ e ∈ m.divisors.erase 1, ZMod.χ₈' e
    ((X (n-r)).card:ℤ) * (∑ d ∈ D r, f (r/d^2)) = (gain r:ℤ) - (loss r:ℤ) := by
  intro G X D A B E gain loss f
  obtain ⟨hp,hl⟩ := mem_Icc.mp hr
  have term (d) (hd : d ∈ D r) :
      f (r/d^2) = if A r then ((B r d - 1 : ℕ):ℤ) else -1 := by
    have ht : d^2 ∣ r := (mem_filter.mp hd).2.2.1
    exact square_quotient r d _ hp (Nat.mul_div_cancel' ht).symm
  by_cases ha : A r
  · have he : (∑ d ∈ D r, f (r/d^2)) = ∑ d ∈ D r, ((B r d - 1 : ℕ):ℤ) := by
      exact sum_congr rfl fun d hd => (term d hd).trans (if_pos ha)
    rw [he]
    simp only [gain,loss,ha,not_true_eq_false,and_false,if_true,if_false,
      Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_sum]
  have he : (∑ d ∈ D r, f (r/d^2)) = ∑ _d ∈ D r, (-1:ℤ) :=
    sum_congr rfl fun d hd => (term d hd).trans (if_neg ha)
  rw [he,sum_const,nsmul_eq_mul]
  by_cases hX : (X (n-r)).Nonempty
  · by_cases hD : (D r).Nonempty
    · obtain ⟨x,hx⟩ := hX
      obtain ⟨d,hd⟩ := hD
      have hE : E r := loss_support n r x d hl ho hx hd ha
      simp [gain,loss,ha,hE]
    simp [gain,loss,ha,not_nonempty_iff_eq_empty.mp hD]
  simp [gain,loss,ha,not_nonempty_iff_eq_empty.mp hX]

theorem exact_sum (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      (n%8=1 ∨ n%8=3) ∧ 16 ∣ r ∧ 560 ≤ r ∨
      (n%8=5 ∨ n%8=7) ∧ r%8=4 ∧ (9 ∣ r ∨ 25 ∣ r ∨ 49 ∣ r) ∧ 1260 ≤ r
    let gain := fun r : ℕ => if A r then
      (X (n-r)).card * ∑ d ∈ D r, (B r d-1) else 0
    let loss := fun r : ℕ => if E r ∧ ¬A r then (X (n-r)).card * (D r).card else 0
    let f := fun m : ℕ => ∑ e ∈ m.divisors.erase 1, ZMod.χ₈' e
    (∑ t ∈ S, f t.2.2.2) =
      ((∑ r ∈ Icc 1 n, gain r : ℕ):ℤ) - ((∑ r ∈ Icc 1 n, loss r : ℕ):ℤ) := by
  intro G X D A B E gain loss f
  rw [convolution n S hS f,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl fun r hr => one_residual n r hr ho

/-- The specification in H2 always defines a finite set. -/
theorem exists_table (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m := by
  classical
  let U := range (n+1)
  let P := fun (x z d m : ℕ) => Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m
  refine ⟨(U ×ˢ U ×ˢ U ×ˢ U).filter (fun t => P t.1 t.2.1 t.2.2.1 t.2.2.2),?_⟩
  intro x z d m
  change _ ↔ P x z d m
  simp only [mem_filter,mem_product,U,mem_range,and_iff_right_iff_imp]
  rintro ⟨_,_,_,hd,hm,_,_,hn⟩
  have lt (a : ℕ) : a ≤ a^2 := by nlinarith
  have hl : d^2 ≤ d^2*m := Nat.le_mul_of_pos_right _ (by omega)
  have hr : m ≤ d^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have := lt x
  have := lt z
  have := lt d
  omega

lemma case1 (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (hn : n%8=1 ∨ n%8=3) :
    (-(n.log2 : ℤ) ≤ ∑ t ∈ S, ∑ e ∈ t.2.2.2.divisors.erase 1, ZMod.χ₈' e) ↔
   (let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      16 ∣ r ∧ 560 ≤ r
    let gain := fun r : ℕ => if A r then
      (X (n-r)).card * ∑ d ∈ D r, (B r d-1) else 0
    let loss := fun r : ℕ => if E r ∧ ¬A r then (X (n-r)).card * (D r).card else 0
    (∑ r ∈ Icc 1 n, loss r) ≤ n.log2 + ∑ r ∈ Icc 1 n, gain r) := by
  have he := exact_sum n S hS (Nat.odd_iff.mpr (by omega))
  have hx : ¬ (n%8=5 ∨ n%8=7) := by omega
  dsimp only at he ⊢
  simp only [hn,hx,true_and,false_and,or_false] at he
  rw [he]
  omega

lemma case2 (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (hn : n%8=5 ∨ n%8=7) :
    (-(n.log2 : ℤ) ≤ ∑ t ∈ S, ∑ e ∈ t.2.2.2.divisors.erase 1, ZMod.χ₈' e) ↔
   (let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      r%8=4 ∧ (9 ∣ r ∨ 25 ∣ r ∨ 49 ∣ r) ∧ 1260 ≤ r
    let gain := fun r : ℕ => if A r then
      (X (n-r)).card * ∑ d ∈ D r, (B r d-1) else 0
    let loss := fun r : ℕ => if E r ∧ ¬A r then (X (n-r)).card * (D r).card else 0
    (∑ r ∈ Icc 1 n, loss r) ≤ n.log2 + ∑ r ∈ Icc 1 n, gain r) := by
  have he := exact_sum n S hS (Nat.odd_iff.mpr (by omega))
  have hx : ¬ (n%8=1 ∨ n%8=3) := by omega
  dsimp only at he ⊢
  simp only [hn,hx,true_and,false_and,false_or] at he
  rw [he]
  omega

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → (n%8=1 ∨ n%8=3) →
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      16 ∣ r ∧ 560 ≤ r
    let gain := fun r : ℕ => if A r then
      (X (n-r)).card * ∑ d ∈ D r, (B r d-1) else 0
    let loss := fun r : ℕ => if E r ∧ ¬A r then (X (n-r)).card * (D r).card else 0
    (∑ r ∈ Icc 1 n, loss r) ≤ n.log2 + ∑ r ∈ Icc 1 n, gain r

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → (n%8=5 ∨ n%8=7) →
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let A := fun r : ℕ => ∀ p ∈ r.primeFactors, p%8=5 ∨ p%8=7 → Even (r.factorization p)
    let B := fun r d : ℕ => ∏ p ∈ r.primeFactors with p%8=1 ∨ p%8=3,
      (r.factorization p - 2*d.factorization p + 1)
    let E := fun r : ℕ => r=315 ∨ (r%8=1 ∨ r%8=3) ∧ 9 ∣ r ∧ 2835 ≤ r ∨
      r%8=4 ∧ (9 ∣ r ∨ 25 ∣ r ∨ 49 ∣ r) ∧ 1260 ≤ r
    let gain := fun r : ℕ => if A r then
      (X (n-r)).card * ∑ d ∈ D r, (B r d-1) else 0
    let loss := fun r : ℕ => if E r ∧ ¬A r then (X (n-r)).card * (D r).card else 0
    (∑ r ∈ Icc 1 n, loss r) ≤ n.log2 + ∑ r ∈ Icc 1 n, gain r

theorem main : H1 → H2 → OMA.R_oeis_a389523_R2.H2 := by
  intro h₁ h₂ n hn ho S hS
  rw [Nat.odd_iff] at ho
  by_cases h : n%8=1 ∨ n%8=3
  · exact (case1 n S hS h).mpr (h₁ n hn h)
  have he : n%8=5 ∨ n%8=7 := by omega
  exact (case2 n S hS he).mpr (h₂ n hn he)

theorem converse (h : OMA.R_oeis_a389523_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn ho
    obtain ⟨S,hS⟩ := exists_table n
    exact (case1 n S hS ho).mp (h n hn (Nat.odd_iff.mpr (by omega)) S hS)
  intro n hn ho
  obtain ⟨S,hS⟩ := exists_table n
  exact (case2 n S hS ho).mp (h n hn (Nat.odd_iff.mpr (by omega)) S hS)


lemma loss_at_35 :
    (∑ e ∈ (35:ℕ).divisors.erase 1, ZMod.χ₈' e) = -1 := by
  have hd : (35:ℕ).divisors.erase 1 = {5,7,35} := by decide +kernel
  rw [hd]
  norm_num [sum_insert,ZMod.χ₈'_nat_eq_if_mod_eight]

/-- The four support cutoffs are attained by individual negative terms
on arbitrarily large odd inputs. This says nothing negative about their
sum after other residuals are included. -/
theorem sharp_support (r : ℕ) (hr : r=315 ∨ r=560 ∨ r=1260 ∨ r=2835)
    (k : ℕ) (hk : 12 ≤ k) :
    ∃ n : ℕ, 16777216 ≤ n ∧ 2^k ≤ n ∧ Odd n ∧
      ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      (∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
        1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) →
      ∃ t ∈ S, t.2.2.1^2*t.2.2.2=r ∧
        (∑ e ∈ t.2.2.2.divisors.erase 1, ZMod.χ₈' e) = -1 := by
  have h₁ : Good 1 := (prefix_criterion _).mpr (by decide +kernel)
  have h₃ : Good 3 := OMA.R_oeis_a389523_R2.scale (a:=3) h₁ (by decide)
  have h₂ (j : ℕ) : Good (2^j) := by
    induction j with
    | zero => simpa using h₁
    | succ j ih => rw [pow_succ']; exact OMA.R_oeis_a389523_R2.double_coord ih
  have aux : ∃ d z : ℕ, Good d ∧ Good z ∧ 3 ≤ d ∧ d^2*35=r ∧ Odd (z^2+r) := by
    have h₀ : Good 0 := .inl rfl
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨3,0,h₃,h₀,le_rfl,rfl,by decide⟩
    · exact ⟨4,1,h₂ 2,h₁,by decide,rfl,by decide⟩
    · exact ⟨6,1,OMA.R_oeis_a389523_R2.double_coord h₃,h₁,by decide,rfl,by decide⟩
    exact ⟨9,0,OMA.R_oeis_a389523_R2.scale (a:=3) h₃ (by decide),h₀,by decide,rfl,by decide⟩
  obtain ⟨d,z,hd,hz,hl,he,ho⟩ := aux
  have hpow : 4096 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have hp : 4096^2 ≤ (2^k)^2 := Nat.pow_le_pow_left hpow _
  have hx : 2^k ≤ (2^k)^2 := by nlinarith
  rw [Nat.odd_iff] at ho
  refine ⟨2*(2^k)^2+z^2+r,by omega,by omega,Nat.odd_iff.mpr (by omega),?_⟩
  intro S hS
  refine ⟨(2^k,z,d,35),(hS _ _ _ _).mpr ?_,he,loss_at_35⟩
  have hs := Nat.pow_le_pow_left (show 7 ≤ 2*d+1 by omega) 2
  exact ⟨h₂ k,hz,hd,by omega,by decide,by omega,by decide,by rw [he]⟩

end OMA.R_oeis_a389523_R2_H2_R1
