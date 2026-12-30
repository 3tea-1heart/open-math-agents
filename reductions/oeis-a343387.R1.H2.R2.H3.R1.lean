import OMAReductions.R_oeis_a343387_R1_H2_R2
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction oeis-a343387.R1.H2.R2.H3.R1 of step oeis-a343387.R1.H2.R2.H3
-- Credit: @winsid96

/-!
# A bounded test for descending from four exceptional primes in A343387

For a positive residual w write w = 2^a t with t odd. Call a prime
exceptional when it is 5 or 7 modulo eight and its valuation in t is odd.
The exceptional primes form the unique finite set that can occur in a
stage witness for w. Their number is even exactly when t is 1 or 3
modulo eight.

In those two classes, failure of stages zero and two means that at least
four exceptional primes p < q < r < s occur. Spacing in the two inert
classes forces p+8 ≤ r, q+8 ≤ s, and s ≥ 23. This bounds a search for
p, then q, then r. Conversely three hits already force a fourth prime
by parity. Below 10465 = 5·7·13·23 the class test alone suffices.

H1 proves the exact criterion, including w = 0. H2 asks for a suitable
shift and branch when no short odd part settles the question. This
existence statement remains open.

The prime norm argument follows @YevhenDiachenko0 and @GearoidDC.
The valuation criterion adapts @barislabs's proof for A275169.
-/

namespace OMA.R_oeis_a343387_R1_H2_R2_H3_R1

open Finset

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/oeis-a275169.R1.H2.R1.H1.lean#L7-L8 (via LTS Wiki)
lemma smallDiff {s : ℕ} (i j : Fin (s + 1)) :
    ((i.val : ℤ) - j.val).natAbs ≤ s := by omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/oeis-a275169.R1.H2.R1.H1.lean#L10-L64 (via LTS Wiki)
theorem split_prime : ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2 := by
  intro p hp h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr h
  let s := Nat.sqrt p
  have hs : s ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro he
    exact hp.not_isSquare ⟨s, by rw [← pow_two, he]⟩
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun i => i.1.val + r * i.2.val
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← pow_two]
    exact Nat.lt_succ_sqrt' p)
  let x : ℤ := (i.1.val : ℤ) - j.1.val
  let y : ℤ := (i.2.val : ℤ) - j.2.val
  have hx : (x : ZMod p) = -r * y := by
    dsimp [x,y]
    push_cast
    dsimp [f] at eq
    linear_combination eq
  have hd : p ∣ x.natAbs ^ 2 + 2 * y.natAbs ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have cast (z : ℤ) : (z.natAbs : ZMod p) ^ 2 = (z : ZMod p) ^ 2 := by
      have h := congrArg (fun a : ℤ => (a : ZMod p)) (show (z.natAbs : ℤ) ^ 2 = z ^ 2 by simp)
      simpa only [Int.cast_pow, Int.cast_natCast] using h
    push_cast
    rw [cast x, cast y, hx, mul_pow, neg_sq, sq r, ← hr]
    ring
  have pos : 0 < x.natAbs ^ 2 + 2 * y.natAbs ^ 2 := by
    by_contra! hz
    have h0 : x.natAbs = 0 ∧ y.natAbs = 0 := by
      constructor <;> nlinarith
    dsimp [x,y] at h0
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have bound : x.natAbs ^ 2 + 2 * y.natAbs ^ 2 < 3 * p := by
    have h1 : x.natAbs ≤ s := smallDiff _ _
    have h2 : y.natAbs ≤ s := smallDiff _ _
    have a := Nat.pow_le_pow_left h1 2
    have b := Nat.pow_le_pow_left h2 2
    omega
  obtain ⟨k,hk⟩ := hd
  have kl : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0 < p * k)
  have ku : k < 3 := by nlinarith [hp.pos]
  interval_cases k
  · exact ⟨y.natAbs, x.natAbs, by omega⟩
  · have he : Even x.natAbs := by
      have : Even (x.natAbs ^ 2) := by rw [Nat.even_iff]; omega
      rw [Nat.even_iff] at this ⊢
      rw [Nat.pow_mod] at this
      by_contra hodd
      have hmod : x.natAbs % 2 = 1 := by omega
      rw [hmod] at this
      contradiction
    obtain ⟨t,ht⟩ := he
    exact ⟨t,y.natAbs,by rw [ht] at hk; nlinarith⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/reductions/oeis-a275169.R1.H2.R1.lean#L32-L57 (via LTS Wiki)
theorem norm_of_even (m : ℕ)
    (hm : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)) :
    ∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2 := by
  let norms : Submonoid ℕ := {
    carrier := {m | ∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2}
    one_mem' := ⟨0, 1, rfl⟩
    mul_mem' := by
      rintro _ _ ⟨y, z, rfl⟩ ⟨u, v, rfl⟩
      refine ⟨y * v + z * u, ((z : ℤ) * v - 2 * y * u).natAbs, ?_⟩
      zify
      simp only [sq_abs]
      ring }
  change m ∈ norms
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, 0, rfl⟩
  rw [Nat.prod_primeFactors_pow_factorization hm0]
  apply norms.prod_mem
  intro p hp
  have hPrime := Nat.prime_of_mem_primeFactors hp
  by_cases h2 : p = 2
  · exact norms.pow_mem ⟨1, 0, by simp [h2]⟩ _
  by_cases hSplit : p % 8 = 1 ∨ p % 8 = 3
  · exact norms.pow_mem (split_prime p hPrime hSplit) _
  have hOdd := Nat.odd_iff.mp (hPrime.odd_of_ne_two h2)
  obtain ⟨k, hk⟩ := hm p hPrime (by omega)
  exact ⟨0, p ^ k, by simp [hk, ← mul_two, pow_mul]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/reductions/oeis-a275169.R1.H2.R1.lean#L60-L72 (via LTS Wiki)
theorem inert_not_dvd {p u v : ℕ} [Fact p.Prime] (hp : ¬ IsSquare (-2 : ZMod p))
    (hc : u.Coprime v) : ¬ p ∣ 2 * u ^ 2 + v ^ 2 := by
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  by_cases hu : (u : ZMod p) = 0
  · have hv : (v : ZMod p) = 0 := by simpa [hu] using h
    rw [ZMod.natCast_eq_zero_iff] at hu hv
    exact Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt hu hv hc
  apply hp
  refine (isSquare_iff_exists_sq _).mpr ⟨(v : ZMod p) / u, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ hu)]
  linear_combination -h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/reductions/oeis-a275169.R1.H2.R1.lean#L75-L89 (via LTS Wiki)
theorem even_of_norm (p : ℕ) (hp : p.Prime) (hi : p % 8 = 5 ∨ p % 8 = 7)
    (m : ℕ) : (∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2) → Even (m.factorization p) := by
  rintro ⟨y, z, rfl⟩
  let : Fact p.Prime := ⟨hp⟩
  have hn : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  by_cases h : y = 0 ∧ z = 0
  · simp [h.1, h.2]
  obtain ⟨g, u, v, hg, hc, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.pos_of_ne_zero (mt Nat.gcd_eq_zero_iff.mp h))
  have hd := inert_not_dvd hn hc
  have hn0 : 2 * u ^ 2 + v ^ 2 ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero p)
  rw [mul_pow, mul_pow, ← mul_assoc, ← add_mul, Nat.factorization_mul hn0 (pow_ne_zero _ hg.ne')]
  simp [Nat.factorization_eq_zero_of_not_dvd hd, Nat.factorization_pow, two_smul]

end

section

lemma prod_count (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (q : ℕ) :
    (∏ p ∈ P, p).factorization q = if q ∈ P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
  have e : (∑ p ∈ P, p.factorization q) = ∑ p ∈ P, if p = q then 1 else 0 := by
    refine sum_congr rfl fun p h => ?_
    rw [(hp p h).factorization, Finsupp.single_apply]
  rw [e]
  simp

/-- The prime list of a positive stage witness is uniquely determined by the residual. -/
lemma canonical {r : ℕ} (hr : 0 < r) (P : Finset ℕ) :
    ((∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
      ∃ x y : ℕ, r = (∏ p ∈ P, p) * (x^2 + 2*y^2)) ↔
    (∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (r.factorization p)) := by
  constructor
  · rintro ⟨hP,x,y,he⟩ p
    have hprim : ∀ p ∈ P, Nat.Prime p := fun p h => (hP p h).1
    have hpos : x^2+2*y^2 ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at he
      omega
    have hval : r.factorization p =
        (if p ∈ P then 1 else 0) + (x^2 + 2*y^2).factorization p := by
      rw [he, Nat.factorization_mul (prod_ne_zero_iff.mpr fun q h => (hprim q h).ne_zero)
        hpos, Finsupp.add_apply, prod_count P hprim]
    constructor
    · intro hp
      obtain ⟨h,hi⟩ := hP p hp
      have hh := even_of_norm p h hi (x^2+2*y^2) ⟨y,x,add_comm _ _⟩
      refine ⟨h,hi,?_⟩
      rw [hval,if_pos hp,Nat.even_iff]
      rw [Nat.even_iff] at hh
      omega
    · rintro ⟨h,hi,ho⟩
      by_contra hnp
      apply ho
      rw [hval,if_neg hnp,zero_add]
      exact even_of_norm p h hi _ ⟨y,x,add_comm _ _⟩
  · intro hP
    have hprim : ∀ p ∈ P, Nat.Prime p := fun p h => ((hP p).mp h).1
    have hd : (∏ p ∈ P, p) ∣ r := by
      apply prod_primes_dvd _ (fun p hp => (hprim p hp).prime)
      intro p hp
      by_contra hnd
      exact ((hP p).mp hp).2.2 (by rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp)
    obtain ⟨u,hu⟩ := hd
    have hu0 : u ≠ 0 := fun h => hr.ne' (by rw [hu,h,mul_zero])
    have hv (p : ℕ) (h : p.Prime) (hi : p%8=5 ∨ p%8=7) : Even (u.factorization p) := by
      have e : r.factorization p = (if p ∈ P then 1 else 0) + u.factorization p := by
        rw [hu,Nat.factorization_mul (prod_ne_zero_iff.mpr fun q h => (hprim q h).ne_zero)
          hu0,Finsupp.add_apply,prod_count P hprim]
      have he : p ∈ P ↔ ¬ Even (r.factorization p) := by simp [hP p,h,hi]
      rw [Nat.even_iff] at he ⊢
      by_cases hmem : p ∈ P
      · rw [if_pos hmem] at e
        have ho := he.mp hmem
        omega
      · rw [if_neg hmem,zero_add] at e
        by_contra hodd
        exact hmem (he.mpr (by rw [e]; exact hodd))
    obtain ⟨y,x,hy⟩ := norm_of_even u hv
    exact ⟨fun p h => ⟨hprim p h,((hP p).mp h).2.1⟩,x,y,by rw [hu,hy,add_comm (x^2)]⟩

lemma strip {a t p : ℕ} (ht : 0 < t) (hp : p.Prime) (hi : p%8=5 ∨ p%8=7) :
    (2^a*t).factorization p = t.factorization p := by
  have h2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  rw [Nat.factorization_mul (by positivity) ht.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)), zero_add]

lemma odd_list {a t : ℕ} (ht : 0 < t) (P : Finset ℕ) :
    (∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even ((2^a*t).factorization p)) ↔
    (∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)) := by
  apply forall_congr'
  intro p
  by_cases hp : p.Prime ∧ (p%8=5 ∨ p%8=7)
  · rw [strip ht hp.1 hp.2]
  · simp only [← and_assoc, hp, false_and]

/-- Multiplication by one exceptional prime interchanges the two odd residue classes. -/
lemma flip {p m : ℕ} (hp : p%8=5 ∨ p%8=7) (hm : Odd m) :
    ((p*m)%8 = 1 ∨ (p*m)%8 = 3) ↔ ¬ (m%8 = 1 ∨ m%8 = 3) := by
  rw [Nat.odd_iff] at hm
  have h8 : m%8 = 1 ∨ m%8 = 3 ∨ m%8 = 5 ∨ m%8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases hp with h|h <;> rcases h8 with e|e|e|e <;> norm_num [h,e]

lemma odd_norm {x y : ℕ} (h : Odd (x^2 + 2*y^2)) :
    (x^2 + 2*y^2)%8 = 1 ∨ (x^2 + 2*y^2)%8 = 3 := by
  have sq8 (a : ℕ) : a^2%8 = 0 ∨ a^2%8 = 1 ∨ a^2%8 = 4 := by
    rw [Nat.pow_mod]
    have ha : a%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases a%8 <;> decide
  have hx := sq8 x
  have hy := sq8 y
  rw [Nat.odd_iff] at h
  omega

lemma norm_parity (P : Finset ℕ) (hP : ∀ p ∈ P, p%8 = 5 ∨ p%8 = 7)
    (x y : ℕ) (h : Odd ((∏ p ∈ P, p) * (x^2 + 2*y^2))) :
    (((∏ p ∈ P, p) * (x^2 + 2*y^2))%8 = 1 ∨
     ((∏ p ∈ P, p) * (x^2 + 2*y^2))%8 = 3) ↔ Even P.card := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [prod_empty, one_mul] at h ⊢
    exact iff_of_true (odd_norm h) (by simp)
  | @insert p P hp ih =>
    rw [prod_insert hp, mul_assoc] at h ⊢
    have hodd := (Nat.odd_mul.mp h).2
    rw [flip (hP p (mem_insert_self _ _)) hodd,
      ih (fun q hq => hP q (mem_insert_of_mem hq)) hodd, card_insert_of_notMem hp]
    simp only [Nat.even_iff]
    omega

/-- Normalize the residual by stripping powers of two. -/
lemma odd_decomposition {t : ℕ} (ht : Odd t) (P : Finset ℕ)
    (hP : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)) :
    (∏ p ∈ P, p) ∣ t ∧ ((t%8=1 ∨ t%8=3) ↔ Even P.card) := by
  obtain ⟨hp,x,y,he⟩ := (canonical (show 0 < t by
    rw [Nat.odd_iff] at ht; omega) P).mpr hP
  refine ⟨⟨_,he⟩, ?_⟩
  rw [he] at ht ⊢
  exact norm_parity P (fun p h => (hp p h).2) x y ht

/-- A fourth prime need never be searched for. The three bounds apply
successively, using the spacing of the classes 5 and 7 modulo eight. -/
lemma no_triple {t : ℕ} (ht : 0 < t) (P : Finset ℕ)
    (hP : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p))
    (even : Even P.card) (div : (∏ p ∈ P, p) ∣ t) :
    P.card ≤ 2 ↔
    let B := fun p : ℕ => p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)
    ∀ p q r : ℕ, p < q → q < r →
      p*(p+2)*(p+8)*(p+10) ≤ t → p*q*(q+2)*(q+8) ≤ t → p*q*r*max (r+2) 23 ≤ t →
      B p → B q → ¬ B r := by
  dsimp only
  constructor
  · intro hc p q r hpq hqr _ _ _ hp hq hr
    have sub : ({p,q,r} : Finset ℕ) ⊆ P := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨(hP _).mpr hp,(hP _).mpr hq,(hP _).mpr hr⟩
    have hle := card_le_card sub
    have hpr := hpq.trans hqr
    simp [hpq.ne,hqr.ne,hpr.ne] at hle
    omega
  · intro avoid
    by_contra h
    rw [Nat.even_iff] at even
    let f := P.orderEmbOfFin (k := P.card) rfl
    have m (i : Fin P.card) : f i ∈ P := orderEmbOfFin_mem P rfl i
    have four : ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ∃ s ∈ P, p < q ∧ q < r ∧ r < s := by
      refine ⟨_,m ⟨0,by omega⟩,_,m ⟨1,by omega⟩,_,m ⟨2,by omega⟩,_,m ⟨3,by omega⟩,
        f.strictMono ?_, f.strictMono ?_, f.strictMono ?_⟩ <;> exact Nat.lt_succ_self _
    obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hqr,hrs⟩ := four
    have sub : ({p,q,r,s} : Finset ℕ) ⊆ P := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hp,hq,hr,hs⟩
    have hb := Nat.le_of_dvd ht ((prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans div)
    have hpr := hpq.trans hqr
    have hqs := hqr.trans hrs
    have hps := hpq.trans hqs
    simp [hpq.ne,hpr.ne,hps.ne,hqr.ne,hqs.ne,hrs.ne,← mul_assoc] at hb
    have ap := (hP p).mp hp
    have aq := (hP q).mp hq
    have ar := (hP r).mp hr
    have as' := (hP s).mp hs
    have a := ap.2.1
    have b := aq.2.1
    have c := ar.2.1
    have e := as'.2.1
    refine avoid p q r hpq hqr ?_ ?_ ?_ ap aq ar
    · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left p (show p+2 ≤ q by omega)) (by omega)) (by omega)) hb
    · exact le_trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left (p*q) (show q+2 ≤ r by omega)) (by omega)) hb
    · have ns15 : s ≠ 15 := by
        intro he
        have h : Nat.Prime 15 := he ▸ as'.1
        exact (by decide : ¬ Nat.Prime 15) h
      have ns21 : s ≠ 21 := by
        intro he
        have h : Nat.Prime 21 := he ▸ as'.1
        exact (by decide : ¬ Nat.Prime 21) h
      exact le_trans (Nat.mul_le_mul_left (p*q*r) (show max (r+2) 23 ≤ s by omega)) hb

/-- The first possible product of four distinct exceptional primes is
5·7·13·23. Below it the residue class alone suffices. -/
lemma short_test {t : ℕ} (ht : t < 10465) :
    let B := fun p : ℕ => p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)
    ∀ p q r : ℕ, p < q → q < r →
      p*(p+2)*(p+8)*(p+10) ≤ t → p*q*(q+2)*(q+8) ≤ t → p*q*r*max (r+2) 23 ≤ t →
      B p → B q → ¬ B r := by
  intro B p q r hpq hqr _ _ bound hp hq hr
  have a := hp.2.1
  have b := hq.2.1
  have c := hr.2.1
  have lo : 5*7*13*23 ≤ p*q*r*max (r+2) 23 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (by omega)) (le_max_right _ _)
  omega

/-- A single residual can be tested without finding a representation or
factoring it completely. This step is proved below. -/
def H1 : Prop :=
  ∀ w : ℕ,
    (∃ (x y : ℕ) (P : Finset ℕ), (P.card = 0 ∨ P.card = 2) ∧
      (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
      w = (∏ p ∈ P, p) * (x^2 + 2*y^2)) ↔
    (w = 0 ∨ ∃ a t : ℕ, w = 2^a*t ∧ (t%8=1 ∨ t%8=3) ∧
    let B := fun p : ℕ => p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)
    ∀ p q r : ℕ, p < q → q < r →
      p*(p+2)*(p+8)*(p+10) ≤ t → p*q*(q+2)*(q+8) ≤ t → p*q*r*max (r+2) 23 ≤ t →
      B p → B q → ¬ B r)

theorem h1_proved : H1 := by
  intro w
  by_cases hw : w = 0
  · exact iff_of_true ⟨0,0,∅,Or.inl rfl,by simp,by simp [hw]⟩ (Or.inl hw)
  constructor
  · rintro ⟨x,y,P,hc,hp,he⟩
    obtain ⟨a,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hw
    have hpos : 0 < t := by rw [Nat.odd_iff] at ht; omega
    have hlist := (odd_list (a := a) hpos P).mp
      ((canonical (Nat.pos_of_ne_zero hw) P).mp ⟨hp,x,y,he⟩)
    obtain ⟨hd,hm⟩ := odd_decomposition ht P hlist
    have hE : Even P.card := by rw [Nat.even_iff]; omega
    exact Or.inr ⟨a,t,rfl,hm.mpr hE,(no_triple hpos P hlist hE hd).mp (by omega)⟩
  · rintro (hz|⟨a,t,rfl,ht,ha⟩)
    · exact (hw hz).elim
    have hpos : 0 < t := by omega
    have hodd : Odd t := by rw [Nat.odd_iff]; omega
    let P := t.primeFactors.filter fun p => (p%8=5 ∨ p%8=7) ∧ ¬ Even (t.factorization p)
    have hlist : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p) := by
      intro p
      constructor
      · intro hp
        exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
      · rintro ⟨h,hp,ho⟩
        refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h,?_,hpos.ne'⟩,hp,ho⟩
        by_contra hnd
        exact ho (by rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp)
    obtain ⟨hd,hm⟩ := odd_decomposition hodd P hlist
    have he := hm.mp ht
    have hc := (no_triple hpos P hlist he hd).mpr ha
    obtain ⟨hp,x,y,eq⟩ := (canonical (Nat.pos_of_ne_zero hw) P).mpr
      ((odd_list hpos P).mpr hlist)
    rw [Nat.even_iff] at he
    exact ⟨x,y,P,by omega,hp,eq⟩

end

/-- Open part. Find a shift for which the bounded triple test has no hit. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    let stage (k : ℕ) : Prop :=
      ∃ (z x y : ℕ) (P : Finset ℕ), 0 < z ∧ z^4/8 ≤ n ∧ P.card = k ∧
        (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
        let t := (∏ p ∈ P, p) * (x^2 + 2*y^2)
        n - z^4/8 = t ∨ 2*(n - z^4/8)+1 = t
    stage 4 →
    (∀ z a t : ℕ, 0 < z → z^4/8 ≤ n →
      (n-z^4/8 = 2^a*t ∨ 2*(n-z^4/8)+1 = 2^a*t) →
      (t%8=1 ∨ t%8=3) → 10465 ≤ t) →
    ∃ z w : ℕ, 0 < z ∧ z^4/8 ≤ n ∧
      (n-z^4/8 = w ∨ 2*(n-z^4/8)+1 = w) ∧
      (w = 0 ∨ ∃ a t : ℕ, w = 2^a*t ∧ (t%8=1 ∨ t%8=3) ∧
      let B := fun p : ℕ => p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)
      ∀ p q r : ℕ, p < q → q < r →
        p*(p+2)*(p+8)*(p+10) ≤ t → p*q*(q+2)*(q+8) ≤ t → p*q*r*max (r+2) 23 ≤ t →
        B p → B q → ¬ B r)

theorem converse (h : OMA.R_oeis_a343387_R1_H2_R2.H3) : H2 := by
  intro n hn stage h4 _
  rcases h n hn h4 with ⟨z,x,y,P,hz,hle,hc,hp,he⟩|⟨z,x,y,P,hz,hle,hc,hp,he⟩
  · exact ⟨z,(∏ p ∈ P, p) * (x^2+2*y^2),hz,hle,he,(h1_proved _).mp ⟨x,y,P,Or.inl hc,hp,rfl⟩⟩
  · exact ⟨z,(∏ p ∈ P, p) * (x^2+2*y^2),hz,hle,he,(h1_proved _).mp ⟨x,y,P,Or.inr hc,hp,rfl⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1_H2_R2.H3 := by
  intro sieve chooseShift n hn stage h4
  have useTest (z w : ℕ) (hz : 0 < z) (hle : z^4/8 ≤ n)
      (hw : n-z^4/8 = w ∨ 2*(n-z^4/8)+1 = w)
      (ht : (w = 0 ∨ ∃ a t : ℕ, w = 2^a*t ∧ (t%8=1 ∨ t%8=3) ∧
        let B := fun p : ℕ => p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ ¬ Even (t.factorization p)
        ∀ p q r : ℕ, p < q → q < r →
          p*(p+2)*(p+8)*(p+10) ≤ t → p*q*(q+2)*(q+8) ≤ t → p*q*r*max (r+2) 23 ≤ t →
          B p → B q → ¬ B r)) :
      stage 0 ∨ stage 2 := by
    obtain ⟨x,y,P,hc,hp,rfl⟩ := (sieve w).mpr ht
    rcases hc with h|h
    · exact Or.inl ⟨z,x,y,P,hz,hle,h,hp,hw⟩
    · exact Or.inr ⟨z,x,y,P,hz,hle,h,hp,hw⟩
  by_cases large : ∀ z a t : ℕ, 0 < z → z^4/8 ≤ n →
      (n-z^4/8 = 2^a*t ∨ 2*(n-z^4/8)+1 = 2^a*t) →
      (t%8=1 ∨ t%8=3) → 10465 ≤ t
  · obtain ⟨z,w,hz,hle,hw,test⟩ := chooseShift n hn h4 large
    exact useTest z w hz hle hw test
  push Not at large
  obtain ⟨z,a,t,hz,hle,hw,ht,hsmall⟩ := large
  exact useTest z _ hz hle hw (Or.inr ⟨a,t,rfl,ht,short_test hsmall⟩)

end OMA.R_oeis_a343387_R1_H2_R2_H3_R1
