import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1

-- Reduction OeisA38771.conjecture1.R1.H2.R1.H1.R2 of step OeisA38771.conjecture1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R2

/-
A sieve and a count of complementary prime factors for the lower endpoint
of OEIS A038771.

Write P for the product of the first n primes and p for the next prime.
For an integer k at least two, put u = p + floor(p/k) and X = P + p*u.
The comparison sum over n < N is the sum of M(n)^2, where M counts
integers in [p,u] coprime to P.

Two independent estimates remain open.

* H1 is a lower estimate for the number A of ordered integer pairs q,r
  in [p,u] with q*r ≤ p*u for which P+q*r has no divisor between 2 and
  the cube root of X. At arbitrarily narrow scales, the weighted sum
  of n*A(n) must exceed the comparison sum by a fixed positive fraction
  for arbitrarily large N. The fraction may depend on k.
* H2 is an upper estimate for a sum over primes d between the cube root
  and the square root of X. Only the last multiple d*floor(X/d) matters.
  Count it when the quotient is a larger prime and the displacement from
  P is composite and at least p^2. The weight is one for a square
  displacement and two otherwise. For all sufficiently large k, the sum
  of n*D(n) must be at most the comparison sum up to any positive
  relative error for sufficiently large N.

The finite argument forces both inputs of a surviving pair to be prime.
If there is no prime hit, a surviving value has exactly two prime factors.
The smaller one determines its displacement, hence at most two ordered
pairs, or just one for a square displacement. A square surviving value
can cost two extra pairs in total. Thus A(n) ≤ D(n) + 2 for large n
without a hit.

Chebyshev bounds give enough nearby primes to make the comparison sum
grow faster than any constant times N^2. This absorbs both the square
exception and any finite prefix. The moment estimates then force prime
hits at arbitrarily large n.
-/

open Filter Finset
open scoped Classical

/-- A lower bound on the first moment of a sieve truncated at the cube root.
Both inputs range over all integers in the interval. -/
def H1 : Prop :=
  ∃ᶠ k : ℕ in atTop,
    let M (n : ℕ) :=
      let p := Nat.nth Nat.Prime n
      let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
      ((Icc p (p + p / k)).filter (fun a ↦ a.Coprime P)).card
    let A (n : ℕ) :=
      let p := Nat.nth Nat.Prime n
      let u := p + p / k
      let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
      let X := P + p * u
      ∑ q ∈ Icc p u, ((Icc p u).filter fun r ↦
        q * r ≤ p * u ∧ ∀ d : ℕ, 2 ≤ d → d ^ 3 ≤ X → ¬ d ∣ P + q * r).card
    ∃ j : ℕ, 0 < j ∧ ∃ᶠ N : ℕ in atTop,
      (j + 1) * (∑ n ∈ range N, M n ^ 2) ≤ j * (∑ n ∈ range N, n * A n)

/-- An upper bound on a weighted count of primes d for which the quotient
X / d is a larger prime and the last multiple of d up to X has composite
displacement from P. Square displacements have only one ordering. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let M (n : ℕ) :=
      let p := Nat.nth Nat.Prime n
      let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
      ((Icc p (p + p / k)).filter (fun a ↦ a.Coprime P)).card
    let D (n : ℕ) :=
      let p := Nat.nth Nat.Prime n
      let u := p + p / k
      let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
      let X := P + p * u
      let T := (Icc 2 (Nat.sqrt X)).filter fun d ↦
        let s := X / d
        d.Prime ∧ X < d ^ 3 ∧ s.Prime ∧ d < s ∧ P + p ^ 2 ≤ d * s ∧ ¬ (d * s - P).Prime
      ∑ d ∈ T, if IsSquare (d * (X / d) - P) then 1 else 2
    ∀ l : ℕ, ∀ᶠ N : ℕ in atTop,
      l * (∑ n ∈ range N, n * D n) ≤ (l + 1) * (∑ n ∈ range N, M n ^ 2)

theorem primorial_dvd_iff {n d : ℕ} (hd : d.Prime) :
    d ∣ ∏ i ∈ range n, Nat.nth Nat.Prime i ↔ d < Nat.nth Nat.Prime n := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [(Nat.prime_iff.mp hd).dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, hi, hi'⟩
    rw [(Nat.prime_dvd_prime_iff_eq hd (Nat.prime_nth_prime i)).mp hi']
    exact mono (mem_range.mp hi)
  · intro h
    refine ⟨Nat.count Nat.Prime d, mem_range.mpr (mono.lt_iff_lt.mp ?_), ?_⟩
    · rwa [Nat.nth_count hd]
    · rw [Nat.nth_count hd]

theorem first_divisors {n d q r : ℕ} (hd : d.Prime) (hq : q.Prime) (hr : r.Prime)
    (hq₀ : Nat.nth Nat.Prime n ≤ q) (hr₀ : Nat.nth Nat.Prime n ≤ r)
    (hh : d ∣ (∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r) :
    Nat.nth Nat.Prime n ≤ d ∧ d ≠ q ∧ d ≠ r := by
  have hn : ¬d ∣ q * r := by
    intro h
    have hs := (primorial_dvd_iff hd).mp ((Nat.dvd_add_left h).mp hh)
    rcases hd.dvd_mul.mp h with h | h
    · exact hs.not_ge (((Nat.prime_dvd_prime_iff_eq hd hq).mp h).symm ▸ hq₀)
    · exact hs.not_ge (((Nat.prime_dvd_prime_iff_eq hd hr).mp h).symm ▸ hr₀)
  refine ⟨le_of_not_gt (fun ht ↦ hn ((Nat.dvd_add_right
    ((primorial_dvd_iff hd).mpr ht)).mp hh)), ?_, ?_⟩
  · rintro rfl
    exact hn (dvd_mul_right d r)
  · rintro rfl
    exact hn (dvd_mul_left d q)

theorem congruent_eq {a b x y d P : ℕ} (ha : a ≤ x) (hb : a ≤ y) (hc : x ≤ b)
    (he : y ≤ b) (hw : b < a + d) (hx : d ∣ P + x) (hy : d ∣ P + y) :
    x = y := by
  have hxy := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  apply (Nat.ModEq.add_left_cancel (Nat.ModEq.refl P) hxy).eq_of_abs_lt
  rw [abs_lt]
  omega

theorem row_inj {a b d q r s P : ℕ} (hd : d.Prime) (hq : q.Prime) (hne : d ≠ q)
    (hr : a ≤ r) (hs : a ≤ s) (hr' : r ≤ b) (hs' : s ≤ b) (hw : b < a + d)
    (hx : d ∣ P + q * r) (hy : d ∣ P + q * s) : r = s := by
  have hxy := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have cp := hd.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hd hq).mp hne)
  have ho := Nat.ModEq.cancel_left_of_coprime cp
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl P) hxy)
  apply ho.eq_of_abs_lt
  rw [abs_lt]
  omega

theorem minFac_spec {n q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq₀ : Nat.nth Nat.Prime n ≤ q) (hr₀ : Nat.nth Nat.Prime n ≤ r) :
    let d := ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).minFac
    d.Prime ∧ Nat.nth Nat.Prime n ≤ d ∧ d ≠ q ∧ d ≠ r := by
  have h : 1 < q * r := lt_of_lt_of_le (show 1 < 2 * 2 by decide)
    (Nat.mul_le_mul hq.two_le hr.two_le)
  have hne : (∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r ≠ 1 := by omega
  exact ⟨Nat.minFac_prime hne, first_divisors (Nat.minFac_prime hne) hq hr hq₀ hr₀
    (Nat.minFac_dvd _)⟩

/-- The distinct least prime divisors in a fixed row number exactly
as many as there are input primes. -/
theorem row_spectrum {n u q : ℕ} (hu : u < 2 * Nat.nth Nat.Prime n)
    (hq : q ∈ (Icc (Nat.nth Nat.Prime n) u).filter Nat.Prime) :
    let S := (Icc (Nat.nth Nat.Prime n) u).filter Nat.Prime
    let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let F := S.image (fun r ↦ (P + q * r).minFac)
    F.card = S.card := by
  intro S P F
  obtain ⟨hq', hqp⟩ := mem_filter.mp hq
  obtain ⟨hq₀, _⟩ := mem_Icc.mp hq'
  apply card_image_of_injOn
  intro r mr s ms he
  obtain ⟨hru, hr⟩ := mem_filter.mp mr
  obtain ⟨hsu, _⟩ := mem_filter.mp ms
  obtain ⟨hr₀, hr₁⟩ := mem_Icc.mp hru
  obtain ⟨hs₀, hs₁⟩ := mem_Icc.mp hsu
  obtain ⟨hd, hd₀, hne, _⟩ := minFac_spec hqp hr hq₀ hr₀
  change (P + q * r).minFac = (P + q * s).minFac at he
  have hs : (P + q * r).minFac ∣ P + q * s := he.symm ▸ Nat.minFac_dvd _
  exact row_inj hd hqp hne hr₀ hs₀ hr₁ hs₁ (by omega) (Nat.minFac_dvd _) hs

/-- A prime factor larger than the whole offset window identifies the
unordered prime pair, including when that pair is diagonal. -/
theorem large_collision {P q r a b d u : ℕ} (hd : u ^ 2 < d)
    (hq : q.Prime) (hr : r.Prime) (ha : a.Prime)
    (hqu : q ≤ u) (hru : r ≤ u) (hau : a ≤ u) (hbu : b ≤ u)
    (h1 : d ∣ P + q * r) (h2 : d ∣ P + a * b) : a = q ∨ a = r := by
  have hqr : q * r ≤ u ^ 2 := (Nat.mul_le_mul hqu hru).trans_eq (sq u).symm
  have hab : a * b ≤ u ^ 2 := (Nat.mul_le_mul hau hbu).trans_eq (sq u).symm
  have eq := congruent_eq (Nat.zero_le _) (Nat.zero_le _) hqr hab (by omega) h1 h2
  have dvd : a ∣ q * r := by rw [eq]; exact dvd_mul_right _ _
  exact (ha.dvd_mul.mp dvd).imp (Nat.prime_dvd_prime_iff_eq ha hq).mp
    (Nat.prime_dvd_prime_iff_eq ha hr).mp

theorem cofactor_prime {x : ℕ} (hx : 1 < x) (hn : ¬ x.Prime) (hc : x < x.minFac ^ 3) :
    (x / x.minFac).Prime := by
  let d := x.minFac
  let s := x / d
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have he : d * s = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hs : d ≤ s := Nat.minFac_le_div (by omega) hn
  have hs' : 1 < s := hd.one_lt.trans_le hs
  by_contra h
  have hsmall : s.minFac ^ 2 ≤ s := Nat.minFac_sq_le_self (by omega) h
  have hdvd : s.minFac ∣ x :=
    (Nat.minFac_dvd s).trans (show s ∣ x from he ▸ dvd_mul_left s d)
  have hlow : d ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le hdvd
  apply hc.not_ge
  calc
    d ^ 3 = d * d ^ 2 := by ring
    _ ≤ d * s := Nat.mul_le_mul_left d ((Nat.pow_le_pow_left hlow 2).trans hsmall)
    _ = x := he

theorem window_prime {n a : ℕ} (ha : Nat.nth Nat.Prime n ≤ a)
    (hb : a < 2 * Nat.nth Nat.Prime n) :
    a.Coprime (∏ i ∈ range n, Nat.nth Nat.Prime i) ↔ a.Prime := by
  constructor
  · intro hc
    by_contra hn
    have h2 := (Nat.prime_nth_prime n).two_le
    have hd := Nat.minFac_prime (by omega : a ≠ 1)
    have hle : a.minFac ≤ a / 2 :=
      (Nat.minFac_le_div (by omega) hn).trans (Nat.div_le_div_left hd.two_le (by decide))
    have hdiv := (primorial_dvd_iff (n := n) hd).mpr (by omega)
    exact hd.ne_one ((Nat.Coprime.of_dvd_left (Nat.minFac_dvd _) hc).eq_one_of_dvd hdiv)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (mt (primorial_dvd_iff hp).mp ha.not_gt)

theorem sieve_units {n a b : ℕ}
    (ha : Nat.nth Nat.Prime n ≤ a) (hb : a < 2 * Nat.nth Nat.Prime n)
    (hs : ∀ d : ℕ, 2 ≤ d → d < Nat.nth Nat.Prime n →
      ¬ d ∣ (∏ i ∈ range n, Nat.nth Nat.Prime i) + a * b) : a.Prime := by
  apply (window_prime ha hb).mp
  apply Nat.coprime_of_dvd
  intro d hd hda hdP
  exact hs d hd.two_le ((primorial_dvd_iff hd).mp hdP) (dvd_add hdP (dvd_mul_of_dvd_left hda b))

/-- Sieving all integer inputs forces both to be prime. For large n,
the cube root cut also puts the least factor above the offset width. -/
theorem survivor_spec {n u q r : ℕ}
    (hu : u < 2 * Nat.nth Nat.Prime n)
    (hp : u ^ 6 ≤ ∏ i ∈ range n, Nat.nth Nat.Prime i)
    (hq : q ∈ Icc (Nat.nth Nat.Prime n) u) (hr : r ∈ Icc (Nat.nth Nat.Prime n) u) :
    let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let d := (P + q * r).minFac
    (∀ j : ℕ, 2 ≤ j → j ^ 3 ≤ P + Nat.nth Nat.Prime n * u → ¬ j ∣ P + q * r) →
    q.Prime ∧ r.Prime ∧ u ^ 2 < d ∧ P + Nat.nth Nat.Prime n * u < d ^ 3 := by
  intro P d hs
  obtain ⟨hq₀, hqu⟩ := mem_Icc.mp hq
  obtain ⟨hr₀, hru⟩ := mem_Icc.mp hr
  have h₂ := (Nat.prime_nth_prime n).two_le
  have hq2 : 2 ≤ q := h₂.trans hq₀
  have hr2 : 2 ≤ r := h₂.trans hr₀
  have hmin : d.Prime := Nat.minFac_prime
    (by have := Nat.mul_le_mul hq2 hr2; omega)
  have hlarge : P + Nat.nth Nat.Prime n * u < d ^ 3 :=
    lt_of_not_ge fun h ↦ hs d hmin.two_le h (Nat.minFac_dvd _)
  have hw : (u ^ 2) ^ 3 ≤ P + Nat.nth Nat.Prime n * u := by
    rw [← pow_mul]
    exact hp.trans (Nat.le_add_right _ _)
  have hd : u ^ 2 < d := lt_of_not_ge fun h ↦
    hlarge.not_ge ((Nat.pow_le_pow_left h 3).trans hw)
  have small (j : ℕ) (hj : 2 ≤ j) (hlt : j < Nat.nth Nat.Prime n) :
      ¬j ∣ P + q * r := by
    apply hs j hj
    exact (Nat.pow_le_pow_left
      (hlt.le.trans (hq₀.trans (hqu.trans (Nat.le_self_pow (by decide) _)))) 3).trans hw
  refine ⟨sieve_units (b := r) hq₀ (hqu.trans_lt hu) small,
    sieve_units (b := q) hr₀ (hru.trans_lt hu) ?_, hd, hlarge⟩
  simpa only [Nat.mul_comm r q] using small

/-- The window is shorter than d, so the complementary prime s
must equal the quotient of the top endpoint by d. -/
theorem last_multiple {x d s X : ℕ} (hd : 0 < d) (he : d * s = x)
    (hlo : x ≤ X) (hhi : X < x + d) : X / d = s := by
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm s d, he]
    exact hhi
  · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm, he]
    exact hlo

theorem quotient_mem {p u q r P : ℕ} (hp : 2 ≤ p) (hpu : p ≤ u)
    (hq : p ≤ q) (hr : p ≤ r) (hqr : q * r ≤ p * u)
    (hn : ¬ (P + q * r).Prime) (hd : u ^ 2 < (P + q * r).minFac)
    (h3 : P + p * u < (P + q * r).minFac ^ 3) :
    let X := P + p * u
    let D := (Icc (u ^ 2 + 1) (Nat.sqrt X)).filter fun d ↦
      let s := X / d
      d.Prime ∧ X < d ^ 3 ∧ s.Prime ∧ d ≤ s ∧ P + p ^ 2 ≤ d * s ∧ ¬ (d * s - P).Prime
    (P + q * r).minFac ∈ D := by
  intro X D
  let x := P + q * r
  let d := x.minFac
  let s := x / d
  have hq' : q < q * r := by
    simpa using (Nat.mul_lt_mul_of_pos_left (show 1 < r by omega) (show 0 < q by omega))
  have hx : 1 < x := by dsimp [x]; omega
  have hnp : ¬ (q * r).Prime :=
    Nat.not_prime_of_dvd_of_lt (dvd_mul_right q r) (hp.trans hq) hq'
  have hle : x ≤ X := Nat.add_le_add_left hqr P
  have hd' : d.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hds : d ≤ s := Nat.minFac_le_div (by omega : 0 < x) hn
  have he : d * s = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have lhs : p * u ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hpu
  have htop : X < x + d := by
    change u ^ 2 < d at hd
    unfold X x
    omega
  have hl := last_multiple hd'.pos he hle htop
  have hs : s.Prime := cofactor_prime hx hn (hle.trans_lt h3)
  have hsq : d ≤ Nat.sqrt X :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hds).trans (he.trans_le hle))
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hsq⟩, hd', h3, ?_⟩
  change (X / d).Prime ∧ d ≤ X / d ∧ P + p ^ 2 ≤ d * (X / d) ∧ ¬ (d * (X / d) - P).Prime
  rw [hl, he, show x = P + q * r from rfl, Nat.add_sub_cancel_left, sq]
  exact ⟨hs, hds, Nat.add_le_add_left (Nat.mul_le_mul hq hr) _, hnp⟩

theorem square_pair {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : IsSquare (q * r)) :
    q = r := by
  obtain ⟨t, ht⟩ := hs
  have hqt : q ∣ t := by
    have h : q ∣ t * t := ht ▸ dvd_mul_right q r
    exact (hq.dvd_mul.mp h).elim id id
  have htr : t ∣ r := by
    obtain ⟨z, hz⟩ := hqt
    have h : q * r = q * (z * t) := by
      rw [← mul_assoc, ← hz, ht]
    rw [Nat.eq_of_mul_eq_mul_left hq.pos h]
    exact dvd_mul_left _ _
  rcases (Nat.dvd_prime hr).mp htr with h1 | he
  · exact (hq.not_dvd_one (h1 ▸ hqt)).elim
  · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp (he ▸ hqt)

theorem incidence_bound (S D : Finset ℕ) (L : ℕ → Finset ℕ) (w : ℕ → ℕ)
    (hs : ∀ q ∈ S, L q ⊆ D)
    (ht : ∀ d ∈ D, (S.filter (fun q ↦ d ∈ L q)).card ≤ w d) :
    ∑ q ∈ S, (L q).card ≤ ∑ d ∈ D, w d := by
  have eh (q : ℕ) (hq : q ∈ S) : D.filter (fun d ↦ d ∈ L q) = L q := by
    ext d
    exact mem_filter.trans ⟨And.right, fun h ↦ ⟨hs q hq h, h⟩⟩
  calc
    ∑ q ∈ S, (L q).card =
        ∑ q ∈ S, (D.filter (fun d ↦ d ∈ L q)).card :=
      sum_congr rfl (fun q hq ↦ congrArg Finset.card (eh q hq).symm)
    _ = ∑ d ∈ D, (S.filter (fun q ↦ d ∈ L q)).card := by
      simp_rw [card_filter]
      exact sum_comm
    _ ≤ _ := sum_le_sum ht

theorem at_most_two {P u d X : ℕ} (S : Finset ℕ) (hd : u ^ 2 < d)
    (hs : ∀ q ∈ S, q.Prime ∧ q ≤ u) (L : ℕ → Finset ℕ)
    (ht : X ≤ P + u ^ 2)
    (hl : ∀ q ∈ S, d ∈ L q → ∃ r ∈ S, d ∣ P + q * r ∧ P + q * r ≤ X) :
    (S.filter (fun q ↦ d ∈ L q)).card ≤
      if IsSquare (d * (X / d) - P) then 1 else 2 := by
  by_cases h : (S.filter (fun q ↦ d ∈ L q)).Nonempty
  · obtain ⟨q, hq⟩ := h
    obtain ⟨mq, hdq⟩ := mem_filter.mp hq
    obtain ⟨r, mr, hqr, hle⟩ := hl q mq hdq
    have hi : (S.filter (fun q ↦ d ∈ L q)) ⊆ ({q, r} : Finset ℕ) := by
      intro a ha
      obtain ⟨ma, hda⟩ := mem_filter.mp ha
      obtain ⟨b, mb, hab, _⟩ := hl a ma hda
      rw [mem_insert, mem_singleton]
      exact large_collision hd (hs q mq).1 (hs r mr).1 (hs a ma).1
        (hs q mq).2 (hs r mr).2 (hs a ma).2 (hs b mb).2 hqr hab
    refine (card_le_card hi).trans ?_
    split
    · rename_i hsquare
      have he : d * (X / d) = P + q * r := by
        obtain ⟨s, he⟩ := hqr
        rw [last_multiple (by omega : 0 < d) he.symm hle (by omega)]
        exact he.symm
      rw [he, Nat.add_sub_cancel_left] at hsquare
      rw [square_pair (hs q mq).1 (hs r mr).1 hsquare]
      simp
    · exact card_le_two
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- At most one large square can fall in the interval. -/
theorem remove_square {p u : ℕ} (P : ℕ) (hpu : p ≤ u) :
    let X := P + p * u
    let D := (Icc (u ^ 2 + 1) (Nat.sqrt X)).filter fun d ↦
      let s := X / d
      d.Prime ∧ X < d ^ 3 ∧ s.Prime ∧ d ≤ s ∧ P + p ^ 2 ≤ d * s ∧ ¬ (d * s - P).Prime
    let T := (Icc 2 (Nat.sqrt X)).filter fun d ↦
      let s := X / d
      d.Prime ∧ X < d ^ 3 ∧ s.Prime ∧ d < s ∧ P + p ^ 2 ≤ d * s ∧ ¬ (d * s - P).Prime
    let w := fun d : ℕ ↦ if IsSquare (d * (X / d) - P) then (1 : ℕ) else 2
    (∑ d ∈ D, w d) ≤ (∑ d ∈ T, w d) + 2 := by
  intro X D T w
  have hs (d : ℕ) (hd : d ∈ D \ T) :
      u ^ 2 < d ∧ P ≤ d * d ∧ d * d ≤ P + u ^ 2 := by
    obtain ⟨hD, hT⟩ := mem_sdiff.mp hd
    obtain ⟨hb, hd', h3, hp, he, hx, hnp⟩ := mem_filter.mp hD
    have hb' := mem_Icc.mp hb
    rcases he.eq_or_lt with heq | hlt
    · rw [← heq] at hx
      have lhs : p * u ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hpu
      exact ⟨hb'.1, (Nat.le_add_right _ _).trans hx,
        (Nat.le_sqrt.mp hb'.2).trans (Nat.add_le_add_left lhs P)⟩
    · exact (hT (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd'.two_le, hb'.2⟩,
        hd', h3, hp, hlt, hx, hnp⟩)).elim
  have hu {d e : ℕ} (hd : d ∈ D \ T) (he : e ∈ D \ T) : d ≤ e := by
    by_contra! h
    obtain ⟨_, _, hd'⟩ := hs d hd
    obtain ⟨hu, he', _⟩ := hs e he
    have hmul := Nat.mul_le_mul (show e + 1 ≤ d from h) h.le
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hc : (D \ T).card ≤ 1 := card_le_one.mpr fun _ h _ g ↦ le_antisymm (hu h g) (hu g h)
  have hsub : (∑ d ∈ D ∩ T, w d) ≤ ∑ d ∈ T, w d :=
    sum_le_sum_of_subset inter_subset_right
  have hd : (∑ d ∈ D \ T, w d) ≤ 2 := by
    calc
      _ ≤ ∑ _d ∈ D \ T, 2 := sum_le_sum fun d _ ↦ by dsimp [w]; split <;> omega
      _ ≤ 2 := by rw [sum_const, smul_eq_mul]; omega
  have he := sum_sdiff (f := w) (show D ∩ T ⊆ D from inter_subset_left)
  have hset : D \ (D ∩ T) = D \ T := by
    rw [Finset.inter_comm]
    exact Finset.sdiff_inter_self_right D T
  rw [hset] at he
  omega

/-- Count surviving pairs by rows and then by least prime factors.
This estimate also includes possible repeated prime factors. -/
theorem triangular_sieve {n u : ℕ} (hp : Nat.nth Nat.Prime n ≤ u)
    (hu : u < 2 * Nat.nth Nat.Prime n)
    (hP : u ^ 6 ≤ ∏ i ∈ range n, Nat.nth Nat.Prime i) :
    let p := Nat.nth Nat.Prime n
    let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let X := P + p * u
    let S := (Icc p u).filter Nat.Prime
    let A := ∑ q ∈ Icc p u, ((Icc p u).filter fun r ↦
      q * r ≤ p * u ∧ ∀ d : ℕ, 2 ≤ d → d ^ 3 ≤ X → ¬ d ∣ P + q * r).card
    let D := (Icc (u ^ 2 + 1) (Nat.sqrt X)).filter fun d ↦
      let s := X / d
      d.Prime ∧ X < d ^ 3 ∧ s.Prime ∧ d ≤ s ∧ P + p ^ 2 ≤ d * s ∧ ¬ (d * s - P).Prime
    let w := fun d : ℕ ↦ if IsSquare (d * (X / d) - P) then (1 : ℕ) else 2
    (∀ q ∈ S, ∀ r ∈ S, q * r ≤ p * u → ¬ (P + q * r).Prime) → A ≤ ∑ d ∈ D, w d := by
  intro p P X S A D w hn
  let G (q : ℕ) := (Icc p u).filter fun r ↦
    q * r ≤ p * u ∧ ∀ d : ℕ, 2 ≤ d → d ^ 3 ≤ X → ¬ d ∣ P + q * r
  let L (q : ℕ) := (G q).image fun r ↦ (P + q * r).minFac
  have hs (r : ℕ) (hr : r ∈ S) : r.Prime ∧ r ≤ u :=
    ⟨(mem_filter.mp hr).2, (mem_Icc.mp (mem_filter.mp hr).1).2⟩
  have hg (q : ℕ) (hq : q ∈ Icc p u) (r : ℕ) (hr : r ∈ G q) :
      q.Prime ∧ r ∈ S ∧ u ^ 2 < (P + q * r).minFac ∧ X < (P + q * r).minFac ^ 3 := by
    obtain ⟨hru, _, hx⟩ := mem_filter.mp hr
    obtain ⟨h₁, h₂, h₃⟩ := survivor_spec hu hP hq hru hx
    exact ⟨h₁, mem_filter.mpr ⟨hru, h₂⟩, h₃⟩
  have ha : A = ∑ q ∈ S, (L q).card := by
    calc
      _ = ∑ q ∈ S, (G q).card := by
        symm
        apply sum_filter_of_ne
        intro q hq h0
        obtain ⟨r, hr⟩ := card_ne_zero.mp h0
        exact (hg q hq r hr).1
      _ = _ := by
        apply sum_congr rfl
        intro q hq
        have h := hg q (mem_filter.mp hq).1
        exact (card_image_of_injOn ((card_image_iff.mp (row_spectrum hu hq)).mono
          (show (G q : Set ℕ) ⊆ (S : Set ℕ) from fun r hr ↦ (h r hr).2.1))).symm
  rw [ha]
  apply incidence_bound
  · intro q hq d hd
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hd
    obtain ⟨hru, hqr, _⟩ := mem_filter.mp hr
    obtain ⟨_, mr, hd₁, hd₂⟩ := hg q (mem_filter.mp hq).1 r hr
    exact quotient_mem (Nat.prime_nth_prime n).two_le hp
      (mem_Icc.mp (mem_filter.mp hq).1).1 (mem_Icc.mp hru).1 hqr (hn q hq r mr hqr) hd₁ hd₂
  · intro d hd
    have hdu : u ^ 2 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have ht : X ≤ P + u ^ 2 := by
      rw [sq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _
    apply at_most_two (P := P) S hdu hs L ht
    intro q hq hqd
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hqd
    exact ⟨r, (hg q (mem_filter.mp hq).1 r hr).2.1, Nat.minFac_dvd _,
      Nat.add_le_add_left (mem_filter.mp hr).2.1 P⟩

theorem prefix_le {f g : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ C : ℕ, ∀ N, ∑ n ∈ range N, f n ≤ C + ∑ n ∈ range N, g n := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  refine ⟨∑ n ∈ range m, f n, ?_⟩
  intro N
  rcases le_total N m with hN | hN
  · exact (sum_le_sum_of_subset (range_mono hN)).trans (Nat.le_add_right _ _)
  · induction N, hN using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ j hj ih =>
      rw [sum_range_succ, sum_range_succ, ← Nat.add_assoc]
      exact Nat.add_le_add ih (hm j hj)

/-- A finite initial segment and two extra ordered pairs per index
cannot account for a positive relative excess. -/
theorem compare_moments {A D M : ℕ → ℕ}
    (hm : ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, C * N ^ 2 < ∑ n ∈ range N, M n ^ 2)
    (ha : ∃ j : ℕ, 0 < j ∧ ∃ᶠ N : ℕ in atTop,
      (j + 1) * (∑ n ∈ range N, M n ^ 2) ≤ j * (∑ n ∈ range N, n * A n))
    (hd : ∀ l : ℕ, ∀ᶠ N : ℕ in atTop,
      l * (∑ n ∈ range N, n * D n) ≤ (l + 1) * (∑ n ∈ range N, M n ^ 2)) :
    ∃ᶠ n in atTop, D n + 2 < A n := by
  by_contra h
  have he := not_frequently.mp h
  simp only [not_lt] at he
  have hf : ∀ᶠ n in atTop, n * A n ≤ n * D n + 2 * n := by
    filter_upwards [he] with n hn
    exact (Nat.mul_le_mul_left n hn).trans_eq (by ring)
  obtain ⟨C, hc⟩ := prefix_le hf
  obtain ⟨j, _, hj⟩ := ha
  obtain ⟨N, hN, hb, hx, hp⟩ := (hj.and_eventually
    ((hd (2 * j)).and ((hm (2 * j * (C + 2))).and (eventually_ge_atTop 1)))).exists
  let X := ∑ n ∈ range N, M n ^ 2
  let Y := ∑ n ∈ range N, n * D n
  have hs : ∑ n ∈ range N, n ≤ N ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ range N, N := sum_le_sum fun i hi ↦ (mem_range.mp hi).le
      _ = _ := by simp [sq]
  have hu : ∑ n ∈ range N, n * A n ≤ C + (Y + 2 * N ^ 2) := by
    have hh := hc N
    rw [sum_add_distrib, ← mul_sum] at hh
    exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hs) Y) C)
  have hcp : C ≤ C * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  apply (lt_irrefl (2 * ((j + 1) * X)))
  calc
    _ ≤ 2 * (j * (∑ n ∈ range N, n * A n)) := Nat.mul_le_mul_left _ hN
    _ ≤ 2 * (j * (C + (Y + 2 * N ^ 2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ ≤ 2 * (j * (C * N ^ 2 + (Y + 2 * N ^ 2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcp _))
    _ = 2 * j * Y + 2 * j * (C + 2) * N ^ 2 := by ring
    _ < (2 * j + 1) * X + X := Nat.add_lt_add_of_le_of_lt hb hx
    _ = _ := by ring

/-- A crude lower bound sufficient to find many primes in one short
multiplicative interval. No estimate on gaps between successive primes
is required. -/
theorem many_primes {t : ℕ} (ht : 40000 ≤ t) : 2 * t ^ 9 ≤ (t ^ 10).primeCounting := by
  have ht' : (40000 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hlog : Real.log (t : ℝ) ≤ (t : ℝ) / 100 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (t : ℝ) / 200 by positivity)
    rw [Real.log_div htpos.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 200 by norm_num)]
  have h1 : (t : ℝ) ≤ (t : ℝ) ^ 10 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 10 ≠ 0) t)
  have h2 : (t : ℝ) ^ 10 + 1 ≤ (t : ℝ) ^ 11 := by
    rw [pow_succ]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (t : ℝ) - 2 by linarith)
      (show (0 : ℝ) ≤ (t : ℝ) ^ 10 by positivity)]
  have hs := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hs
  have h := (Chebyshev.psi_ge (t ^ 10)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (t ^ 10))
  rw [Nat.cast_pow, Real.log_pow] at h
  norm_num at h hs
  by_contra! hsmall
  have hpc : ((t ^ 10).primeCounting : ℝ) < 2 * (t : ℝ) ^ 9 := by exact_mod_cast hsmall
  have upper := mul_le_mul hpc.le
    (show 10 * Real.log (t : ℝ) ≤ (t : ℝ) / 10 by linarith)
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg t)) (by positivity)
  have lower := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show 0 ≤ (t : ℝ) ^ 10 by positivity)
  linarith

theorem same_box {p q m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hp : m ≤ p)
    (he : p * k / m = q * k / m) : q ≤ p + p / k := by
  have hu := Nat.mod_lt (q * k) hm
  have hq := Nat.div_add_mod (q * k) m
  rw [← he] at hq
  have hpk := Nat.div_add_mod (p * k) m
  have hb : (q - p) * k ≤ p := by
    rw [Nat.sub_mul]
    omega
  have := (Nat.le_div_iff_mul_le hk).mpr hb
  omega

/-- Partition the prime indices from t^9 to 2*t^9 into at most k*t+1
boxes according to the quotient of k times the prime by t^9. -/
theorem cluster {t k : ℕ} (ht : 40000 ≤ t) (hk : 2 ≤ k) (htk : 2 * (k + 1) ≤ t) :
    ∃ I : Finset ℕ, I ⊆ range (t ^ 10) ∧ 2 * t ^ 7 ≤ I.card ∧
      ∀ i ∈ I, ∀ j ∈ I,
        Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime i + Nat.nth Nat.Prime i / k := by
  have ht' : 0 < t := by omega
  have ht9 : 0 < t ^ 9 := by positivity
  let J := Ico (t ^ 9) (2 * t ^ 9)
  let f (i : ℕ) := Nat.nth Nat.Prime i * k / (t ^ 9)
  have hπ : 2 * t ^ 9 ≤ Nat.count Nat.Prime (t ^ 10 + 1) := many_primes ht
  have hp (i : ℕ) (hi : i ∈ J) : Nat.nth Nat.Prime i ≤ t ^ 10 := by
    by_contra! h
    have hc := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).2
      (show t ^ 10 + 1 ≤ Nat.nth Nat.Prime i from h)
    exact (mem_Ico.mp hi).2.not_ge (hπ.trans hc)
  have hf (i : ℕ) (hi : i ∈ J) : f i ∈ range (k * t + 1) := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul ht9).2
    calc
      _ ≤ (t ^ 10) * k := Nat.mul_le_mul_right _ (hp i hi)
      _ = (k * t) * t ^ 9 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ht9
  have hs : (range (k * t + 1)).card * (2 * t ^ 7) ≤ J.card := by
    have hc : J.card = t ^ 9 := by unfold J; rw [Nat.card_Ico]; omega
    rw [hc, card_range]
    calc
      _ ≤ ((k + 1) * t) * (2 * t ^ 7) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2 * (k + 1)) * t ^ 8 := by ring
      _ ≤ t * t ^ 8 := Nat.mul_le_mul_right _ htk
      _ = _ := by ring
  obtain ⟨y, _, hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    (nonempty_range_iff.mpr (by omega)) hs
  refine ⟨_, ?_, hy, ?_⟩
  · intro i hi
    have hh := hp i (mem_filter.mp hi).1
    apply mem_range.mpr
    have := Nat.add_two_le_nth_prime i
    omega
  · intro i hi j hj
    obtain ⟨hi', hfi⟩ := mem_filter.mp hi
    exact same_box ht9 (by omega)
      ((mem_Ico.mp hi').1.trans (by have := Nat.add_two_le_nth_prime i; omega))
      (hfi.trans (mem_filter.mp hj).2.symm)

/-- Each prime in the lower half sees every prime in the upper half. -/
theorem cluster_mass {N k h : ℕ} {I : Finset ℕ} (hi : I ⊆ range N) (hc : 2 * h ≤ I.card)
    (hI : ∀ i ∈ I, ∀ j ∈ I,
        Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime i + Nat.nth Nat.Prime i / k) :
    let M (n : ℕ) := ((Icc (Nat.nth Nat.Prime n)
      (Nat.nth Nat.Prime n + Nat.nth Nat.Prime n / k)).filter Nat.Prime).card
    h ^ 3 ≤ ∑ n ∈ range N, M n ^ 2 := by
  intro M
  let e := I.orderEmbOfFin rfl
  let a (i : Fin h) := e ⟨i.val, by omega⟩
  let b (i : Fin h) := e ⟨i.val + h, by omega⟩
  have ma (i : Fin h) : a i ∈ I := I.orderEmbOfFin_mem rfl _
  have mb (i : Fin h) : b i ∈ I := I.orderEmbOfFin_mem rfl _
  have ia : Function.Injective a := by
    intro i j hij
    exact Fin.ext (congrArg (@Fin.val I.card) (e.injective hij))
  have ib : Function.Injective b := by
    intro i j hij
    have he : i.val + h = j.val + h := congrArg Fin.val (e.injective hij)
    exact Fin.ext (Nat.add_right_cancel he)
  let L := univ.image a
  let U := univ.image (Nat.nth Nat.Prime ∘ b)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have cl : L.card = h := by rw [card_image_of_injective _ ia, card_univ, Fintype.card_fin]
  have cu : U.card = h := by
    rw [card_image_of_injective _ (mono.injective.comp ib), card_univ, Fintype.card_fin]
  have lo : L ⊆ range N := image_subset_iff.mpr fun i _ ↦ hi (ma i)
  have hm (n : ℕ) (hn : n ∈ L) : h ≤ M n := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    rw [← cu]
    apply card_le_card
    apply image_subset_iff.mpr
    intro j _
    have le : a i ≤ b j := e.monotone (Fin.le_def.mpr (by dsimp; omega))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mono.monotone le, hI _ (ma i) _ (mb j)⟩,
      Nat.prime_nth_prime _⟩
  calc
    h ^ 3 = ∑ _n ∈ L, h ^ 2 := by simp [cl]; ring
    _ ≤ ∑ n ∈ L, M n ^ 2 := sum_le_sum fun n hn ↦ Nat.pow_le_pow_left (hm n hn) _
    _ ≤ _ := sum_le_sum_of_subset lo

theorem tenth_root (N : ℕ) : ∃ t : ℕ, t ^ 10 ≤ N ∧ N < (t + 1) ^ 10 := by
  have h : ∃ a : ℕ, N < a ^ 10 :=
    ⟨N + 1, (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide) _)⟩
  have hn := Nat.find_spec h
  have hz : Nat.find h ≠ 0 := by
    intro he
    rw [he] at hn
    simp at hn
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hz
  refine ⟨t, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [ht] at hn

theorem mass_dominates {k : ℕ} (hk : 2 ≤ k) (C : ℕ) :
    let M (n : ℕ) := ((Icc (Nat.nth Nat.Prime n)
      (Nat.nth Nat.Prime n + Nat.nth Nat.Prime n / k)).filter Nat.Prime).card
    ∀ᶠ N : ℕ in atTop, C * N ^ 2 < ∑ n ∈ range N, M n ^ 2 := by
  intro M
  let H := 40000 + 2 * (k + 1) + C * 2 ^ 20
  filter_upwards [eventually_ge_atTop (H ^ 10)] with N hN
  obtain ⟨t, ht, ht'⟩ := tenth_root N
  have hh : H ≤ t := by
    by_contra! h
    exact ht'.not_ge ((Nat.pow_le_pow_left (show t + 1 ≤ H from h) 10).trans hN)
  unfold H at hh
  have hp : 0 < t := by omega
  obtain ⟨I, hi, hc, hj⟩ := cluster (t := t) (by omega) hk (by omega)
  have bound : N ≤ (2 * t) ^ 10 :=
    ht'.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    C * N ^ 2 ≤ C * ((2 * t) ^ 10) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = (C * 2 ^ 20) * (t ^ 20) := by ring
    _ < t * t ^ 20 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (t ^ 7) ^ 3 := by ring
    _ ≤ _ := cluster_mass (hi.trans (range_mono ht)) hc hj

theorem primorial_large :
    ∀ᶠ n : ℕ in atTop,
      (2 * Nat.nth Nat.Prime n) ^ 6 ≤ ∏ i ∈ range n, Nat.nth Nat.Prime i := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 60 (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop 40000,
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))] with n hn hh
  have hπ : 2 * n ^ 9 ≤ Nat.count Nat.Prime (n ^ 10 + 1) := many_primes hn
  have hp : Nat.nth Nat.Prime n ≤ n ^ 10 := by
    by_contra! h
    have hc := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).2
      (show n ^ 10 + 1 ≤ Nat.nth Nat.Prime n from h)
    have hbad := hπ.trans hc
    have := Nat.le_self_pow (by decide : 9 ≠ 0) n
    omega
  change (n : ℝ) ^ 60 / 2 ^ n < 1 / 64 at hh
  have h64 : (64 : ℝ) * (n : ℝ) ^ 60 ≤ 2 ^ n := by
    have h := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp hh
    linarith
  calc
    _ ≤ (2 * n ^ 10) ^ 6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp) _
    _ = 64 * n ^ 60 := by ring
    _ ≤ 2 ^ n := by exact_mod_cast h64
    _ = ∏ _i ∈ range n, 2 := by simp
    _ ≤ _ := prod_le_prod' fun i _ ↦ (Nat.prime_nth_prime i).two_le

theorem unit_mass {k : ℕ} (hk : 2 ≤ k) (C : ℕ) :
    let M (n : ℕ) :=
      let p := Nat.nth Nat.Prime n
      let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
      ((Icc p (p + p / k)).filter (fun a ↦ a.Coprime P)).card
    ∀ᶠ N : ℕ in atTop, C * N ^ 2 < ∑ n ∈ range N, M n ^ 2 := by
  intro M
  filter_upwards [mass_dominates hk C] with N hN
  refine hN.trans_le (sum_le_sum ?_)
  intro n _
  apply Nat.pow_le_pow_left
  apply card_le_card
  intro a ha
  obtain ⟨hw, hp⟩ := mem_filter.mp ha
  obtain ⟨ha₀, ha₁⟩ := mem_Icc.mp hw
  have h := Nat.div_lt_self (Nat.prime_nth_prime n).pos hk
  exact mem_filter.mpr ⟨hw, (window_prime ha₀ (by omega)).mpr hp⟩

theorem product_bound {p k q r : ℕ} {ε : ℝ} (hk : 2 ≤ k)
    (he : 1 < (k : ℝ) * ε) (hqr : q * r ≤ p * (p + p / k)) :
    (q * r : ℝ) ≤ (1 + ε) * (p : ℝ) ^ 2 := by
  have h : k * (q * r) ≤ (k + 1) * p ^ 2 := by
    calc
      k * (q * r) ≤ k * (p * (p + p / k)) := Nat.mul_le_mul_left k hqr
      _ = k * p ^ 2 + p * (k * (p / k)) := by ring
      _ ≤ k * p ^ 2 + p * p := Nat.add_le_add_left
        (Nat.mul_le_mul_left p (Nat.mul_div_le p k)) _
      _ = (k + 1) * p ^ 2 := by ring
  have hh : (k : ℝ) * (q * r) ≤ (k + 1 : ℝ) * p ^ 2 := by exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (mul_le_mul_iff_right₀ hk').mp
  calc
    _ ≤ ((k : ℝ) + 1) * (p : ℝ) ^ 2 := hh
    _ ≤ (k + k * ε : ℝ) * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

theorem narrow_enough {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, 2 ≤ k ∧ 1 < (k : ℝ) * ε := by
  obtain ⟨k, h⟩ := exists_nat_gt (max 1 (1 / ε))
  have hk : 1 < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) h)
  exact ⟨k, hk, (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) h)⟩

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1.H1 := by
  intro hA hD ε hε
  obtain ⟨l, hl, he⟩ := narrow_enough hε
  obtain ⟨k, ha, hd, hkl⟩ := (hA.and_eventually (hD.and (eventually_ge_atTop l))).exists
  have hk := hl.trans hkl
  have he' : 1 < (k : ℝ) * ε :=
    he.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hε.le)
  have many := compare_moments (unit_mass hk) ha hd
  refine (many.and_eventually primorial_large).mono ?_
  rintro n ⟨hn, hP⟩
  let p := Nat.nth Nat.Prime n
  let u := p + p / k
  let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let S := (Icc p u).filter Nat.Prime
  have hu : u < 2 * Nat.nth Nat.Prime n := by
    have := Nat.div_lt_self (Nat.prime_nth_prime n).pos hk
    unfold u p
    omega
  have hpu : p ≤ u := Nat.le_add_right _ _
  have hw : ∃ q ∈ S, ∃ r ∈ S, q * r ≤ p * u ∧ (P + q * r).Prime := by
    by_contra! h
    exact hn.not_ge ((triangular_sieve hpu hu ((Nat.pow_le_pow_left hu.le _).trans hP) h).trans
      (remove_square P hpu))
  obtain ⟨q, hq, r, hr, hqr, hp⟩ := hw
  obtain ⟨hq', hqp⟩ := mem_filter.mp hq
  obtain ⟨hr', hrp⟩ := mem_filter.mp hr
  obtain ⟨hq₀, _⟩ := mem_Icc.mp hq'
  obtain ⟨hr₀, _⟩ := mem_Icc.mp hr'
  exact ⟨q, r, ⟨hqp, hrp, hq₀, hr₀, hp⟩, product_bound hk he' hqr⟩

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R2
