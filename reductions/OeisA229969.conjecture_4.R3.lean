import FormalConjectures.OEIS.«229969»
import Mathlib

/-!
Sift the two neighbours of 2xyz simultaneously, leaving a factor-of-two
window at the square root. The survivors on each side are exactly the
primes and the products of two comparable primes larger than 401.
The two open estimates each concern only one of these product counts.
They are sufficient conditions, not asserted to be necessary. The extra
small-divisor cutoff matters at small inputs, for example n = 318.
-/

namespace OMA.R_OeisA229969_conjecture_4_R3

open scoped Classical

/-- Balanced products on the lower side occupy less than half of the sifted pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n →
    let sift := fun m : ℕ => ∀ d : ℕ, 2 ≤ d → d ∣ m → d ^ 2 ≤ m →
      401 < d ∧ m < 2 * d ^ 2
    let mid := fun a : ℕ × ℕ => 2 * a.1 * a.2 * (n - (a.1 + a.2))
    let S := (({3, 6} : Finset ℕ) ×ˢ Finset.range n).filter fun a =>
      0 < a.2 ∧ a.1 + a.2 < n ∧ (2 * a.2 + 1).Prime ∧
        sift (mid a - 1) ∧ sift (mid a + 1)
    2 * (S.filter fun a => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      401 < p ∧ p ≤ q ∧ q < 2 * p ∧ mid a - 1 = p * q).card < S.card

/-- Balanced products on the upper side occupy less than half of the sifted pairs. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n →
    let sift := fun m : ℕ => ∀ d : ℕ, 2 ≤ d → d ∣ m → d ^ 2 ≤ m →
      401 < d ∧ m < 2 * d ^ 2
    let mid := fun a : ℕ × ℕ => 2 * a.1 * a.2 * (n - (a.1 + a.2))
    let S := (({3, 6} : Finset ℕ) ×ˢ Finset.range n).filter fun a =>
      0 < a.2 ∧ a.1 + a.2 < n ∧ (2 * a.2 + 1).Prime ∧
        sift (mid a - 1) ∧ sift (mid a + 1)
    2 * (S.filter fun a => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      401 < p ∧ p ≤ q ∧ q < 2 * p ∧ mid a + 1 = p * q).card < S.card

/-- The least factor of a composite survivor has a cofactor too
small to contain two factors as large as the least factor. -/
lemma balanced_of_composite {m : ℕ} (hm : 1 < m)
    (hs : ∀ d : ℕ, 2 ≤ d → d ∣ m → d ^ 2 ≤ m → 401 < d ∧ m < 2 * d ^ 2)
    (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 401 < p ∧ p ≤ q ∧ q < 2 * p ∧ m = p * q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
  obtain ⟨hbig, hsmall⟩ := hs p hp.two_le (Nat.minFac_dvd m) hsq
  obtain ⟨q, hq⟩ : p ∣ m := Nat.minFac_dvd m
  have hle : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    simpa only [← hq, sq] using hsq
  have hlt : q < 2 * p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    calc
      p * q = m := hq.symm
      _ < 2 * p ^ 2 := hsmall
      _ = p * (2 * p) := by ring
  refine ⟨p, q, hp, ?_, hbig, hle, hlt, hq⟩
  by_contra hcomp
  have hr : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : q.minFac ∣ m := hq.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hpr : p ≤ q.minFac := Nat.minFac_le_of_dvd hr.two_le hdiv
  have hbound := Nat.minFac_sq_le_self (show 0 < q by omega) hcomp
  nlinarith [Nat.pow_le_pow_left hpr 2]

/-- Conversely a product in that window passes every sieve test.
This includes the square case. -/
lemma sift_of_balanced {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : 401 < p) (hle : p ≤ q) (hlt : q < 2 * p) :
    ∀ d : ℕ, 2 ≤ d → d ∣ p * q → d ^ 2 ≤ p * q →
      401 < d ∧ p * q < 2 * d ^ 2 := by
  intro d hd hdvd _
  have hr : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hfac := hr.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) hdvd)
  have hmin : p ≤ d.minFac := by
    rcases hfac with h | h
    · exact (((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one).ge
    · exact hle.trans (((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one).ge
  have hpd := hmin.trans (Nat.minFac_le (by omega))
  refine ⟨by omega, ?_⟩
  calc
    p * q < p * (2 * p) := Nat.mul_lt_mul_of_pos_left hlt hp.pos
    _ = 2 * p ^ 2 := by ring
    _ ≤ 2 * d ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpd _)

/-- A prime cannot have a nontrivial divisor at most its square root. -/
lemma sift_of_prime {m : ℕ} (hm : m.Prime) :
    ∀ d : ℕ, 2 ≤ d → d ∣ m → d ^ 2 ≤ m → 401 < d ∧ m < 2 * d ^ 2 := by
  intro d hd hdiv hsq
  obtain rfl := (Nat.dvd_prime hm).mp hdiv |>.resolve_left (by omega)
  nlinarith

lemma escape {α : Type} (S : Finset α) (L U : α → Prop)
    (hl : 2 * (S.filter L).card < S.card)
    (hu : 2 * (S.filter U).card < S.card) :
    ∃ a ∈ S, ¬ L a ∧ ¬ U a := by
  by_contra! h
  have sub : S ⊆ S.filter L ∪ S.filter U := by
    intro a ha
    by_cases hh : L a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h a ha hh⟩)
  have hle := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_4 := by
  intro hl hu n hn
  let sift := fun m : ℕ => ∀ d : ℕ, 2 ≤ d → d ∣ m → d ^ 2 ≤ m →
    401 < d ∧ m < 2 * d ^ 2
  let mid := fun a : ℕ × ℕ => 2 * a.1 * a.2 * (n - (a.1 + a.2))
  let S := (({3, 6} : Finset ℕ) ×ˢ Finset.range n).filter fun a =>
    0 < a.2 ∧ a.1 + a.2 < n ∧ (2 * a.2 + 1).Prime ∧
      sift (mid a - 1) ∧ sift (mid a + 1)
  let bad := fun m : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    401 < p ∧ p ≤ q ∧ q < 2 * p ∧ m = p * q
  obtain ⟨⟨x,y⟩, hmem, hm, hp⟩ := escape S (fun a => bad (mid a - 1))
    (fun a => bad (mid a + 1)) (hl n hn) (hu n hn)
  obtain ⟨hxy, hy, hlt, hlin, hs, ht⟩ := Finset.mem_filter.mp hmem
  have hx : x = 3 ∨ x = 6 := by simpa using (Finset.mem_product.mp hxy).1
  change 0 < y at hy
  change x + y < n at hlt
  let z := n - (x + y)
  have hz : 0 < z := Nat.sub_pos_of_lt hlt
  have hmid : 6 ≤ 2 * x * y * z := by
    calc
      6 = 2 * 3 * 1 * 1 := by rfl
      _ ≤ 2 * x * y * z := by gcongr <;> omega
  refine ⟨x, y, z, hy, hz, Nat.add_sub_of_le hlt.le, hx, hlin, ?_, ?_⟩
  · exact of_not_not fun hc => hm (balanced_of_composite
      (m := 2 * x * y * z - 1) (by omega) hs hc)
  · exact of_not_not fun hc => hp (balanced_of_composite
      (m := 2 * x * y * z + 1) (by omega) ht hc)

end OMA.R_OeisA229969_conjecture_4_R3
