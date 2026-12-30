import OMAReductions.R_Erdos770_erdos_770_variants_three_R1
import Mathlib

-- Reduction Erdos770.erdos_770.variants.three.R1.H2.R2 of step Erdos770.erdos_770.variants.three.R1.H2
-- Credit: @Katsurado

/-!
At X = 256 k³, a witness of order p > k³ forces a collision of
2^i 3^j in each of the boxes [0,k] × [0,256 k²] and its transpose.
Neither coordinate can be shared by the colliding points. The two
remaining signs give the two factors of d below.

The common square costs at most 2 k³ / m witnesses, by the size of
its product and the lower bound q > 2^(3m). Outside the square we
need only primes shared by the two disjoint strips. A third collision,
on the square of side ⌊√X⌋, restricts their support further. Exclude
all primes already accounted for by the small square.
The open estimates ask for a count in the intermediate range and
a bound on the product of distinct large primes along a subsequence.
Their exponents are O(X^(2/3)). Neither estimate quantifies over p
or tests divisibility of the two original exponential sequences.
-/

namespace OMA.R_Erdos770_erdos_770_variants_three_R1_H2_R2

open Finset
open OMA.R_Erdos770_erdos_770_variants_three_R1 (dvd_pow_sub_one_iff)

/-- Count the medium prime factors shared by the two strips. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    let k : ℕ := 2^m
    let X := 256*k^3
    let L := 256*k^2
    let d (a b : ℕ) := (2^a * 3^b - 1) * Nat.dist (2^a) (3^b)
    let u := ∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d a b
    let v := ∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d b a
    let s := ∏ a ∈ Icc 1 k, ∏ b ∈ Icc 1 k, d a b
    let w := ∏ a ∈ Icc 1 X.sqrt, ∏ b ∈ Icc 1 X.sqrt, d a b
    let C := (Nat.gcd (Nat.gcd u v) w).primeFactors \ s.primeFactors
    m * (C.filter fun q => (q % 24 = 1 ∨ q % 24 = 23) ∧
      k^3 * Nat.sqrt (Nat.log 2 X) < q ∧ q ≤ X^2).card ≤ 8*k^3

/-- Bound the part of the radical above the quadratic threshold. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    let k : ℕ := 2^m
    let X := 256*k^3
    let L := 256*k^2
    let d (a b : ℕ) := (2^a * 3^b - 1) * Nat.dist (2^a) (3^b)
    let u := ∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d a b
    let v := ∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d b a
    let s := ∏ a ∈ Icc 1 k, ∏ b ∈ Icc 1 k, d a b
    let w := ∏ a ∈ Icc 1 X.sqrt, ∏ b ∈ Icc 1 X.sqrt, d a b
    let C := (Nat.gcd (Nat.gcd u v) w).primeFactors \ s.primeFactors
    (∏ q ∈ C.filter (fun q => (q % 24 = 1 ∨ q % 24 = 23) ∧ X^2 < q), q)
      ≤ 2^(48*k^3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/Erdos770.erdos_770.variants.three.R1.H2.R1.lean#L34-L43 (via LTS Wiki)
lemma prime_order {a p q : ℕ} (hp : p.Prime) (ha : 1 < a)
    (haq : a < q) (hd : q ∣ a ^ p - 1) : orderOf (a : ZMod q) = p := by
  have hpow := (dvd_pow_sub_one_iff (by omega : 1 ≤ a)).mp hd
  have hne : (a : ZMod q) ≠ 1 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' a 1 q).1 (by simpa using h)
    simp [Nat.mod_eq_of_lt haq, Nat.mod_eq_of_lt (show 1 < q by omega)] at this
    omega
  exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))

-- uses note #43291
-- @jared-jasinski's root count on a square, here on a rectangle with
-- both coordinates kept, so the collision produces a nonzero relation.
lemma rect_collision {p q A B : ℕ} (hq : q.Prime) (hp : 0 < p)
    (h₂ : (2 : ZMod q)^p = 1) (h₃ : (3 : ZMod q)^p = 1)
    (hsize : p < (A+1)*(B+1)) :
    ∃ i j s t : ℕ, i ≤ A ∧ j ≤ B ∧ s ≤ A ∧ t ≤ B ∧ (i,j) ≠ (s,t) ∧
      (2 : ZMod q)^i * 3^j = 2^s * 3^t := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let box := range (A+1) ×ˢ range (B+1)
  let roots := (Polynomial.nthRoots p (1 : ZMod q)).toFinset
  let f (z : ℕ × ℕ) : ZMod q := 2^z.1 * 3^z.2
  have small : roots.card < box.card := by
    have h := (Multiset.toFinset_card_le _).trans
      (Polynomial.card_nthRoots p (1 : ZMod q))
    exact lt_of_le_of_lt h (by simpa [box] using hsize)
  have maps : Set.MapsTo f box roots := by
    intro z _
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots hp).mpr
    dsimp [f]
    rw [mul_pow, pow_right_comm (2 : ZMod q) _ p,
      pow_right_comm (3 : ZMod q) _ p, h₂, h₃, one_pow, one_pow, one_mul]
  obtain ⟨⟨i,j⟩, hx, ⟨s,t⟩, hy, ne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to small maps
  simp only [box, mem_product, mem_range, Nat.lt_succ_iff] at hx hy
  exact ⟨i, j, s, t, hx.1, hx.2, hy.1, hy.2, ne, he⟩

/- Order rules out a repeated row or column. Orient the first
coordinate difference positively, and allow both signs in the other. -/
set_option maxHeartbeats 600000 in
lemma relation_of_collision {R : Type*} [CommRing R] [IsDomain R]
    {x y : R} {p A B : ℕ} (hp : 0 < p)
    (o2 : orderOf x = p) (o3 : orderOf y = p) (ha : A < p) (hb : B < p)
    (collision : ∃ i j s t : ℕ, i ≤ A ∧ j ≤ B ∧ s ≤ A ∧ t ≤ B ∧
      (i,j) ≠ (s,t) ∧ x^i * y^j = x^s * y^t) :
    ∃ a ∈ Icc 1 A, ∃ b ∈ Icc 1 B, x^a = y^b ∨ x^a * y^b = 1 := by
  have h₂ := ((orderOf_eq_iff hp).mp o2).1
  have h₃ := ((orderOf_eq_iff hp).mp o3).1
  have nz₂ : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at h₂
    exact zero_ne_one h₂
  have nz₃ : y ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at h₃
    exact zero_ne_one h₃
  obtain ⟨i, j, s, t, hi, hj, hs, ht, ne, he⟩ := collision
  have first : i ≠ s := by
    intro h
    rw [h] at he
    have hjt : j = t := pow_injOn_Iio_orderOf (x := y)
      (show j < orderOf y from o3.symm ▸ hj.trans_lt hb)
      (show t < orderOf y from o3.symm ▸ ht.trans_lt hb)
      (mul_left_cancel₀ (pow_ne_zero _ nz₂) he)
    exact ne (Prod.ext h hjt)
  have second : j ≠ t := by
    intro h
    rw [h] at he
    exact first (pow_injOn_Iio_orderOf (x := x)
      (show i < orderOf x from o2.symm ▸ hi.trans_lt ha)
      (show s < orderOf x from o2.symm ▸ hs.trans_lt ha)
      (mul_right_cancel₀ (pow_ne_zero _ nz₃) he))
  obtain ⟨i, j, s, t, hi, hj, ht, hsi, hjt, e⟩ :
      ∃ i j s t : ℕ, i ≤ A ∧ j ≤ B ∧ t ≤ B ∧ s < i ∧ j ≠ t ∧
        x^i * y^j = x^s * y^t := by
    rcases lt_or_gt_of_ne first with h | h
    · exact ⟨s, t, i, j, hs, ht, hj, h, second.symm, he.symm⟩
    · exact ⟨i, j, s, t, hi, hj, ht, h, second, he⟩
  let a := i - s
  have aeq : i = a + s := (Nat.sub_add_cancel hsi.le).symm
  refine ⟨a, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rcases lt_or_gt_of_ne hjt with h | h
  · let b := t - j
    have beq : t = b + j := (Nat.sub_add_cancel h.le).symm
    refine ⟨b, mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ?_⟩
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero s nz₂) (pow_ne_zero j nz₃))
    rw [aeq, beq, pow_add, pow_add, mul_assoc, mul_left_comm (x^s)] at e
    exact e
  · let b := j - t
    have beq : j = b + t := (Nat.sub_add_cancel h.le).symm
    refine ⟨b, mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ?_⟩
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero s nz₂) (pow_ne_zero t nz₃))
    rw [aeq, beq, pow_add, pow_add, mul_mul_mul_comm] at e
    rw [one_mul]
    exact e

lemma short_pair {p q A B : ℕ} (hq : q.Prime) (hp : 0 < p)
    (o2 : orderOf (2 : ZMod q) = p) (o3 : orderOf (3 : ZMod q) = p)
    (ha : A < p) (hb : B < p) (hsize : p < (A+1)*(B+1)) :
    ∃ a ∈ Icc 1 A, ∃ b ∈ Icc 1 B,
      q ∣ (2^a * 3^b - 1) * Nat.dist (2^a) (3^b) := by
  let : Fact q.Prime := ⟨hq⟩
  have h₂ := ((orderOf_eq_iff hp).mp o2).1
  have h₃ := ((orderOf_eq_iff hp).mp o3).1
  obtain ⟨a, ha', b, hb', e⟩ := relation_of_collision hp o2 o3 ha hb
    (rect_collision hq hp h₂ h₃ hsize)
  refine ⟨a, ha', b, hb', ?_⟩
  rcases e with same | same
  · apply dvd_mul_of_dvd_right
    have casts : ((2^a : ℕ) : ZMod q) = ((3^b : ℕ) : ZMod q) := by
      push_cast
      exact same
    rw [← ZMod.natCast_eq_zero_iff]
    rcases le_total (2^a : ℕ) (3^b) with le | le
    · rw [Nat.dist_eq_sub_of_le le, Nat.cast_sub le, casts, sub_self]
    · rw [Nat.dist_eq_sub_of_le_right le, Nat.cast_sub le, casts, sub_self]
  · apply dvd_mul_of_dvd_left
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by positivity : 0 < (2^a * 3^b : ℕ)),
      sub_eq_zero]
    push_cast
    exact same

lemma mixed_ne {a b : ℕ} (ha : 1 ≤ a) :
    (2^a * 3^b - 1) * Nat.dist (2^a) (3^b) ≠ 0 := by
  have h₁ : 2 ≤ (2 : ℕ)^a := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h₂ : 1 ≤ (3 : ℕ)^b := by exact Nat.one_le_pow b 3 (by decide)
  have h₃ := Nat.mul_le_mul h₁ h₂
  refine mul_ne_zero (by omega) ?_
  intro h
  have dvd : 2 ∣ (2 : ℕ)^a := dvd_pow_self 2 (by omega)
  rw [Nat.eq_of_dist_eq_zero h] at dvd
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow dvd)

lemma square_size (k : ℕ) :
    (∏ a ∈ Icc 1 k, ∏ b ∈ Icc 1 k,
      (2^a * 3^b - 1) * Nat.dist (2^a) (3^b)) ≤ 2^(6*k^3) := by
  calc
    _ ≤ ∏ _a ∈ Icc 1 k, ∏ _b ∈ Icc 1 k, (2 : ℕ)^(6*k) := by
      apply prod_le_prod'
      intro a ha
      apply prod_le_prod'
      intro b hb
      have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp ha).2
      have h₂ := Nat.pow_le_pow_right (by decide : 0 < 3) (mem_Icc.mp hb).2
      have h₃ : 2^a * 3^b ≤ (2 : ℕ)^(3*k) := by
        calc
          _ ≤ (2 : ℕ)^k * 3^k := Nat.mul_le_mul h₁ h₂
          _ ≤ (2^3 : ℕ)^k := by
            rw [← mul_pow]
            exact Nat.pow_le_pow_left (by decide) k
          _ = _ := (pow_mul 2 3 k).symm
      have ha' : 2^a ≤ (2 : ℕ)^a * 3^b := Nat.le_mul_of_pos_right _ (by positivity)
      have hb' : 3^b ≤ (2 : ℕ)^a * 3^b := Nat.le_mul_of_pos_left _ (by positivity)
      rw [show 6*k = 3*k + 3*k by omega, pow_add]
      refine Nat.mul_le_mul ((Nat.sub_le _ _).trans h₃) ?_
      rcases le_total (2^a : ℕ) (3^b) with h | h
      · rw [Nat.dist_eq_sub_of_le h]
        exact (Nat.sub_le _ _).trans (hb'.trans h₃)
      · rw [Nat.dist_eq_sub_of_le_right h]
        exact (Nat.sub_le _ _).trans (ha'.trans h₃)
    _ = _ := by
      simp only [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
      congr 1
      ring

-- Adapted from the prime-factor product bound in A055940.card_primeFactors_le_log.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/oeis-a055940.lean#L639-L644 (via LTS Wiki)
lemma support_size {r s : ℕ} (S : Finset ℕ) (hr : ∀ q ∈ S, 2^r ≤ q)
    (hb : (∏ q ∈ S, q) ≤ 2^s) : r * S.card ≤ s := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (pow_card_le_prod S (fun q => q) (2^r) hr).trans hb

lemma square_cost {m k n : ℕ} (hk : k = 2^m) (hn : n ≠ 0)
    (bound : n ≤ 2^(6*k^3)) :
    m * (n.primeFactors.filter fun q => k^3 < q).card ≤ 2*k^3 := by
  let S := n.primeFactors.filter fun q => k^3 < q
  have hprod : (∏ q ∈ S, q) ≤ 2^(6*k^3) := by
    have h := prod_dvd_prod_of_subset S n.primeFactors (fun q => q) (filter_subset _ _)
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (h.trans (Nat.prod_primeFactors_dvd n))).trans bound
  have hlow : ∀ q ∈ S, 2^(m*3) ≤ q := by
    intro q hq
    rw [pow_mul, ← hk]
    exact (mem_filter.mp hq).2.le
  have h := support_size S hlow hprod
  rw [Nat.mul_comm m 3, Nat.mul_assoc] at h
  change m * S.card ≤ 2*k^3
  omega

lemma tail_cost {m k X : ℕ} (hk : k = 2^m) (hX : k^3 ≤ X)
    (S : Finset ℕ) (large : ∀ q ∈ S, X^2 < q)
    (hprod : (∏ q ∈ S, q) ≤ 2^(48*k^3)) :
    m * S.card ≤ 8*k^3 := by
  have hlow : ∀ q ∈ S, 2^(m*6) ≤ q := by
    intro q hq
    rw [pow_mul, ← hk, show 6 = 3*2 by decide, pow_mul]
    exact (Nat.pow_le_pow_left hX 2).trans (large q hq).le
  have h := support_size S hlow hprod
  rw [Nat.mul_comm m 6, Nat.mul_assoc] at h
  omega

/-- Cut both rectangles along their common square. -/
lemma route {k L q : ℕ} (d : ℕ → ℕ → ℕ)
    (h₁ : ∃ a ∈ Icc 1 k, ∃ b ∈ Icc 1 L, q ∣ d a b)
    (h₂ : ∃ a ∈ Icc 1 L, ∃ b ∈ Icc 1 k, q ∣ d a b) :
    q ∣ (∏ a ∈ Icc 1 k, ∏ b ∈ Icc 1 k, d a b) ∨
    q ∣ Nat.gcd (∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d a b)
      (∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d b a) := by
  have inside {x y : ℕ} {A B : Finset ℕ} (f : ℕ → ℕ → ℕ)
      (hx : x ∈ A) (hy : y ∈ B) (h : q ∣ f x y) :
      q ∣ ∏ i ∈ A, ∏ j ∈ B, f i j :=
    (h.trans (dvd_prod_of_mem (f x) hy)).trans (dvd_prod_of_mem _ hx)
  obtain ⟨a, ha, b, hb, hab⟩ := h₁
  obtain ⟨c, hc, e, he, hce⟩ := h₂
  obtain ⟨b₁, bL⟩ := mem_Icc.mp hb
  obtain ⟨c₁, cL⟩ := mem_Icc.mp hc
  rcases le_or_gt b k with h | h
  · exact .inl (inside d ha (mem_Icc.mpr ⟨b₁, h⟩) hab)
  rcases le_or_gt c k with g | g
  · exact .inl (inside d (mem_Icc.mpr ⟨c₁, g⟩) he hce)
  exact .inr (Nat.dvd_gcd
    (inside d ha (mem_Ioc.mpr ⟨h, bL⟩) hab)
    (inside (fun a b => d b a) he (mem_Ioc.mpr ⟨g, cL⟩) hce))

/-- Count only distinct exponents, even when there are many witnessing primes. -/
lemma combine {A B : Set ℕ} (P S U V : Finset ℕ) {m y : ℕ} (f : ℕ → ℕ)
    (hm : 0 < m) (hy : m ≤ y)
    (hp : m * P.card ≤ y) (hs : m * S.card ≤ 2*y)
    (hu : m * U.card ≤ 8*y) (hv : m * V.card ≤ 8*y)
    (hb : 256*y ≤ 4*m + 4*m*(B.ncard+1))
    (cover : ∀ p ∈ A, p ∈ P ∨ ∃ q ∈ S ∪ U ∪ V, f q = p) :
    3*A.ncard ≤ B.ncard := by
  let E := S ∪ U ∪ V
  have sub : A ⊆ ↑(P ∪ E.image f) := by
    intro p h
    rcases cover p h with g | g
    · exact mem_union.mpr (.inl g)
    · exact mem_union.mpr (.inr (mem_image.mpr g))
  have c := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at c
  have c₁ : A.ncard ≤ P.card + E.card :=
    (c.trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)
  have c₂ : E.card ≤ S.card + U.card + V.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have c₃ := Nat.mul_le_mul_left m (c₁.trans (Nat.add_le_add_left c₂ _))
  simp only [Nat.mul_add] at c₃
  rw [Nat.mul_assoc 4 m, Nat.mul_add m _ 1, Nat.mul_one] at hb
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 3]
  omega

/- Transfer the two strip estimates to a count of exponents. The same
modulus cannot contribute more than one exponent since its image under
f is fixed. No upper bound for the number of witnesses per exponent is needed. -/
set_option maxHeartbeats 600000 in
lemma strip_count {A B : Set ℕ} (m k X L : ℕ) (P : Finset ℕ) (f : ℕ → ℕ)
    (hm : 0 < m) (hk : k = 2^m) (hmy : m ≤ k^3) (hX : k^3 ≤ X)
    (hp : m * P.card ≤ k^3)
    (hb : 256*k^3 ≤ 4*m + 4*m*(B.ncard+1)) :
    let d (a b : ℕ) := (2^a * 3^b - 1) * Nat.dist (2^a) (3^b)
    let u := ∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d a b
    let v := ∏ a ∈ Icc 1 k, ∏ b ∈ Ioc k L, d b a
    let s := ∏ a ∈ Icc 1 k, ∏ b ∈ Icc 1 k, d a b
    let w := ∏ a ∈ Icc 1 X.sqrt, ∏ b ∈ Icc 1 X.sqrt, d a b
    let C := (Nat.gcd (Nat.gcd u v) w).primeFactors \ s.primeFactors
    let U := C.filter fun q => (q % 24 = 1 ∨ q % 24 = 23) ∧
      k^3 * Nat.sqrt (Nat.log 2 X) < q ∧ q ≤ X^2
    let V := C.filter fun q => (q % 24 = 1 ∨ q % 24 = 23) ∧ X^2 < q
    m * U.card ≤ 8*k^3 →
    (∏ q ∈ V, q) ≤ 2^(48*k^3) →
    (∀ p ∈ A, p ∈ P ∨ ∃ q : ℕ, q.Prime ∧ f q = p ∧
      (q % 24 = 1 ∨ q % 24 = 23) ∧ k^3 < q ∧ k^3 * Nat.sqrt (Nat.log 2 X) < q ∧
      (∃ a ∈ Icc 1 k, ∃ b ∈ Icc 1 L, q ∣ d a b) ∧
      (∃ a ∈ Icc 1 L, ∃ b ∈ Icc 1 k, q ∣ d a b) ∧
      (∃ a ∈ Icc 1 X.sqrt, ∃ b ∈ Icc 1 X.sqrt, q ∣ d a b)) →
    3*A.ncard ≤ B.ncard := by
  intro d u v n w C U V hu prod cover
  let S := n.primeFactors.filter fun q => k^3 < q
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun _ ha =>
    prod_ne_zero_iff.mpr fun _ _ => mixed_ne (mem_Icc.mp ha).1
  have nu : u ≠ 0 := prod_ne_zero_iff.mpr fun _ ha =>
    prod_ne_zero_iff.mpr fun _ _ => mixed_ne (mem_Icc.mp ha).1
  have ng : Nat.gcd u v ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero nu)).ne'
  have ngw : Nat.gcd (Nat.gcd u v) w ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ng)).ne'
  have hs : m * S.card ≤ 2*k^3 := square_cost hk hn (square_size k)
  have hv := tail_cost hk hX V (fun _ h => (mem_filter.mp h).2.2) prod
  apply combine P S U V f hm hmy hp hs hu hv hb
  intro p h
  rcases cover p h with hp' | ⟨q, pq, fq, res, qk, qlo, pair₁, pair₂, pair₃⟩
  · exact .inl hp'
  refine .inr ⟨q, ?_, fq⟩
  by_cases sq : q ∣ n
  · have hq : q ∈ S := mem_filter.mpr ⟨pq.mem_primeFactors sq hn, qk⟩
    exact mem_union.mpr (.inl (mem_union.mpr (.inl hq)))
  have strips : q ∣ Nat.gcd u v := (route d pair₁ pair₂).resolve_left sq
  obtain ⟨a, ha, b, hb', hab⟩ := pair₃
  have hw : q ∣ w := (hab.trans (dvd_prod_of_mem (d a) hb')).trans (dvd_prod_of_mem _ ha)
  have hq : q ∈ C := mem_sdiff.mpr
    ⟨pq.mem_primeFactors (Nat.dvd_gcd strips hw) ngw, fun h => sq (Nat.dvd_of_mem_primeFactors h)⟩
  rcases le_or_gt q (X^2) with cut | cut
  · have hqu : q ∈ U := mem_filter.mpr ⟨hq, res, qlo, cut⟩
    exact mem_union.mpr (.inl (mem_union.mpr (.inr hqu)))
  · have hqv : q ∈ V := mem_filter.mpr ⟨hq, res, cut⟩
    exact mem_union.mpr (.inr hqv)

lemma dimensions {m k X L : ℕ} (hm : 9 ≤ m)
    (hk : k = 2^m) (hX : X = 256*k^3) (hL : L = 256*k^2) :
    m ≤ k^3 ∧ k ≤ k^3 ∧ L < k^3 ∧ X.sqrt < k^3 ∧ X < (k+1)*(L+1) := by
  have h : 256 < k := by
    rw [hk]
    exact lt_of_lt_of_le (by decide : 256 < 2^9) (Nat.pow_le_pow_right (by decide) hm)
  have hk₃ : k ≤ k^3 := Nat.le_self_pow (by decide) _
  refine ⟨(show m ≤ k by rw [hk]; exact (Nat.lt_two_pow_self (n := m)).le).trans hk₃, hk₃, ?_, ?_, ?_⟩
  · rw [hL, show k^3 = k*k^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right h (by positivity)
  · rw [Nat.sqrt_lt, hX]
    exact Nat.mul_lt_mul_of_pos_right (h.trans_le hk₃) (by positivity)
  · have eq : X = k * L := by rw [hL, hX]; ring
    rw [eq, Nat.succ_mul, Nat.mul_succ]
    omega

/-- Chebyshev above at the small cutoff, with ε = log 2. -/
lemma small_primes :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      m * Nat.primeCounting ((2^m)^3) ≤ (2^m)^3 := by
  have logpos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le logpos)
  obtain ⟨N, hN⟩ := exists_nat_ge B
  refine ⟨max N 2, ?_⟩
  intro m hm
  let y : ℕ := (2^m)^3
  have hmy : m ≤ y := (Nat.lt_two_pow_self (n := m)).le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have hy : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hNy : N ≤ y := (le_max_left N 2).trans (hm.trans hmy)
  have h := hB (y : ℝ) (hN.trans (by exact_mod_cast hNy))
  rw [Nat.floor_natCast] at h
  have hπ := (le_div_iff₀ (Real.log_pos hy)).mp h
  have logy : Real.log y = 3 * (m : ℝ) * Real.log 2 := by
    dsimp [y]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [logy, (by norm_num : (4 : ℝ) = 2 ^ 2), Real.log_pow] at hπ
  push_cast at hπ
  have hreal : (m : ℝ) * (Nat.primeCounting y : ℝ) ≤ y := by
    apply le_of_mul_le_mul_right _ logpos
    linarith only [hπ]
  exact_mod_cast hreal

/-- Chebyshev below at a power of two. -/
lemma large_primes {X e : ℕ} (he : 1 ≤ e) (hx : X = 2^e) :
    X ≤ e+1 + e * Nat.primeCounting X := by
  have hx' : (1 : ℝ) < X := by
    have h : 1 < X := he.trans_lt (hx.symm ▸ Nat.lt_two_pow_self (n := e))
    exact_mod_cast h
  have hπ := (div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge X)
  have hlog : Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) * 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by linarith) (by norm_num)] at hlog
  have logx : Real.log X = (e : ℝ) * Real.log 2 := by
    rw [hx, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [logx] at hlog hπ
  have hreal : (X : ℝ) ≤ (e : ℝ)+1 + (e : ℝ) * (Nat.primeCounting X : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    linarith only [hlog, hπ]
  exact_mod_cast hreal

lemma odd_primes (X : ℕ) :
    Nat.primeCounting X ≤ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard + 1 := by
  let T := {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}
  have fin : T.Finite := (Set.finite_Iic X).subset fun _ h => h.2.2
  have sub : (↑(Nat.primesLE X) : Set ℕ) ⊆ insert 2 T := by
    intro p hp
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
    by_cases h : p = 2
    · exact Set.mem_insert_iff.mpr (.inl h)
    · have := prime.two_le
      exact Set.mem_insert_iff.mpr (.inr ⟨prime, by omega, le⟩)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard sub (fin.insert 2)).trans (Set.ncard_insert_le 2 T)

lemma denominator {X k m : ℕ} (hm : 9 ≤ m) (hk : k = 2^m) (hX : X = 256*k^3) :
    256*k^3 ≤ 4*m + 4*m*({p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard+1) := by
  have hx : X = 2^(8+m*3) := by
    rw [hX, hk, pow_add, pow_mul]
    norm_num
  rw [← hX]
  exact (large_primes (by omega) hx).trans
    (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (odd_primes X)))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_variants_three_R1.H2 := by
  rintro ⟨N, mid⟩ tail M
  obtain ⟨N', sm⟩ := small_primes
  obtain ⟨m, hm, big⟩ := tail (max 9 (max M (max N N')))
  let k : ℕ := 2^m
  let L := 256*k^2
  let X := 256*k^3
  have hm9 : 9 ≤ m := by omega
  have hX : k^3 ≤ X := by unfold X; omega
  obtain ⟨hmy, hky, hLy, hTy, box⟩ := dimensions (k := k) (X := X) (L := L) hm9 rfl rfl rfl
  refine ⟨X, le_trans (by omega : M ≤ m) (hmy.trans hX), ?_⟩
  have hp : m * (Nat.primesLE (k^3)).card ≤ k^3 := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact sm m (by omega)
  refine strip_count m k X L (Nat.primesLE (k^3)) (fun q => orderOf (2 : ZMod q))
    (by omega) rfl hmy hX hp (denominator hm9 rfl rfl) (mid m (by omega)) big ?_
  rintro p ⟨pp, _, px, q, pq, dvd, res, h₂, h₃, lo⟩
  rcases le_or_gt p (k^3) with low | high
  · exact .inl (Nat.mem_primesLE.mpr ⟨low, pp⟩)
  have pq' := pq.two_le
  have bound := Nat.le_of_dvd (by omega : 0 < q-1) dvd
  have o2 : orderOf (2 : ZMod q) = p := by
    simpa only [Nat.cast_ofNat] using prime_order (a := 2) pp (by decide) (by omega) h₂
  have o3 : orderOf (3 : ZMod q) = p := by
    simpa only [Nat.cast_ofNat] using prime_order (a := 3) pp (by decide) (by omega) h₃
  have cut := (Nat.mul_le_mul_right (Nat.sqrt (Nat.log 2 X)) high.le).trans_lt lo
  have box' : p < (L+1)*(k+1) := by rw [mul_comm]; exact px.trans_lt box
  exact .inr ⟨q, pq, o2, res, by omega, cut,
    short_pair pq pp.pos o2 o3 (hky.trans_lt high) (hLy.trans high) (px.trans_lt box),
    short_pair pq pp.pos o2 o3 (hLy.trans high) (hky.trans_lt high) box',
    short_pair pq pp.pos o2 o3 (hTy.trans high) (hTy.trans high)
      (px.trans_lt (Nat.lt_succ_sqrt X))⟩

end OMA.R_Erdos770_erdos_770_variants_three_R1_H2_R2
