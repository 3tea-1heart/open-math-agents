import OMAReductions.R_oeis_a246452_R1_H2_R1

-- Credit: @kumagi
/-! A truncated sieve for Goldbach's other other conjecture. -/
namespace OMA.R_oeis_a246452_R1_H2_R1_H2_R2

open OMA.S_oeis_a246452 Finset
open scoped Classical

/-- At most one prime greater than d can divide d²+1. -/
lemma gap_unique {d p q : ℕ} (h : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (dp : d < p) (dq : d < q) (a : p ∣ d^2 + 1) (b : q ∣ d^2 + 1) : p = q := by
  by_contra ne
  have prod := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd a b
  have upper := Nat.le_of_dvd (by positivity) prod
  nlinarith [Nat.mul_le_mul (show d+1 ≤ p by omega) (show d+1 ≤ q by omega)]

/-- A composite missed by the truncated trial divisions is encoded by an odd gap.
The lower cutoff z/2 ensures that the gap uniquely identifies the omitted prime. -/
lemma gap_exists {z D : ℕ} (hz : 0 < z) (he : Even z) (hc : ¬InA z)
    (pass : ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1) :
    ∃ d p : ℕ, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ D ∧ d < p ∧ p.Prime ∧ p ∣ d^2 + 1 ∧ z = p + d := by
  let p := (z^2 + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by nlinarith)
  have hv : p ∣ z^2 + 1 := Nat.minFac_dvd _
  have ub : p^2 ≤ z^2 + 1 := Nat.minFac_sq_le_self (by positivity) hc
  have hle : p ≤ z := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left (show z+1 ≤ p by omega) 2]
  have cut : ¬ (p + p ≤ z ∨ p + D < z) := fun h => pass p hp h hv
  have ev := Nat.even_iff.mp he
  have po : p % 2 = 1 := by
    apply Nat.odd_iff.mp
    apply hp.odd_of_ne_two
    intro e
    rw [e, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, ev] at hv
    norm_num at hv
  let d := z - p
  have hd : z = p + d := by omega
  have od : d % 2 = 1 := by omega
  have dv : p ∣ d^2 + 1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right p (p + 2*d))).mpr
    convert hv using 1
    rw [hd]
    ring
  have low : 3 ≤ d := by
    by_contra h
    rw [show d = 1 by omega] at dv
    have := Nat.le_of_dvd (by decide) dv
    have := hp.two_le
    omega
  exact ⟨d, p, od, low, by omega, by omega, hp, dv, hd⟩

/-- Select one failed summand of each pair. Since each pair is represented in
only one orientation, repeated gaps imply repeated pairs, including on the diagonal. -/
lemma sieve {m D : ℕ} (hm : Even m) (S : Finset ℕ)
    (hs : ∀ x ∈ S, 0 < x ∧ x < m ∧ Even x ∧
      (∀ q : ℕ, q.Prime → (q + q ≤ x ∨ q + D < x) → ¬ q ∣ x^2 + 1) ∧
      (∀ q : ℕ, q.Prime → (q + q ≤ m-x ∨ q + D < m-x) → ¬ q ∣ (m-x)^2 + 1))
    (orient : ∀ x ∈ S, ∀ y ∈ S, x + y = m → x = y) (many : D/2 < S.card) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  by_contra fail
  let bad (x : ℕ) := if InA x then m-x else x
  have inj : Set.InjOn bad ↑S := by
    intro x hx y hy eq
    have h := orient x hx y hy
    have lx := (hs x hx).2.1
    have ly := (hs y hy).2.1
    dsimp [bad] at eq
    split_ifs at eq <;> omega
  have encode (x : ℕ) (hx : x ∈ S) :
      ∃ d p : ℕ, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ D ∧ d < p ∧ p.Prime ∧
        p ∣ d^2 + 1 ∧ bad x = p + d := by
    obtain ⟨pos, lt, ev, sx, sy⟩ := hs x hx
    dsimp [bad]
    split_ifs with ha
    · have hb : ¬InA (m-x) := by
        intro hb
        apply fail
        rcases le_total x (m-x) with h | h
        · exact ⟨x, m-x, ha, hb, h, by omega⟩
        · exact ⟨m-x, x, hb, ha, h, by omega⟩
      exact gap_exists (by omega) (by rw [Nat.even_iff] at hm ev ⊢; omega) hb sy
    · exact gap_exists pos ev ha sx
  choose! d p hd using encode
  have bound : S.card ≤ (Icc 1 (D/2)).card := by
    refine card_le_card_of_injOn (fun x => d x / 2) ?_ ?_
    · intro x hx
      obtain ⟨_, lo, hi, _⟩ := hd x hx
      change d x / 2 ∈ Icc 1 (D/2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx y hy eq
      obtain ⟨ox, lx, _, dx, px, ax, ex⟩ := hd x hx
      obtain ⟨oy, _, _, dy, py, ay, ey⟩ := hd y hy
      change d x / 2 = d y / 2 at eq
      have ed : d y = d x := by omega
      rw [ed] at dy ay ey
      have ep := gap_unique (by omega) px py dx dy ax ay
      exact inj hx hy (by rw [ex, ey, ep])
  rw [Nat.card_Icc] at bound
  omega

lemma residues {m : ℕ} (hl : 550 < m) (ha : InA m) :
    Even m ∧ (m % 10 = 0 ∨ m % 10 = 4 ∨ m % 10 = 6) := by
  have avoid (p : ℕ) (hp : 2 ≤ p) (h : p ≤ 5) : ¬ p ∣ m^2 + 1 := by
    intro dv
    have := (Nat.prime_def_lt.mp ha).2 p (by nlinarith) dv
    omega
  have me : m % 2 = 0 := by
    by_contra h
    apply avoid 2 le_rfl (by decide)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show m % 2 = 1 by omega]
  refine ⟨Nat.even_iff.mpr me, ?_⟩
  by_contra h
  apply avoid 5 (by decide) le_rfl
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  rcases (show m % 5 = 2 ∨ m % 5 = 3 by omega) with e | e <;> rw [e]

/-- For multiples of ten count by the smaller summand. -/
def H1 : Prop :=
  ∀ m : ℕ, 550 < m → InA m → m % 10 = 0 →
    let D := m / (Nat.log 2 m)^2
    let pass (z : ℕ) := ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1
    D/2 < ((Icc 2 (m/2)).filter fun x => Even x ∧ pass x ∧ pass (m-x)).card

/-- For the other two residues count by the summand divisible by ten. -/
def H2 : Prop :=
  ∀ m : ℕ, 550 < m → InA m → (m % 10 = 4 ∨ m % 10 = 6) →
    let D := m / (Nat.log 2 m)^2
    let pass (z : ℕ) := ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1
    D/2 < ((Icc 1 (m-1)).filter fun x => x % 10 = 0 ∧ pass x ∧ pass (m-x)).card

theorem main : H1 → H2 → OMA.R_oeis_a246452_R1_H2_R1.H2 := by
  intro h1 h2 m hl ha _
  obtain ⟨ev, r | r⟩ := residues hl ha
  · refine sieve ev _ ?_ ?_ (h1 m hl ha r)
    · intro x hx
      obtain ⟨hx, hx', pair⟩ := mem_filter.mp hx
      obtain ⟨lb, ub⟩ := mem_Icc.mp hx
      exact ⟨by omega, by omega, hx', pair⟩
    · intro x hx y hy h
      have ux := (mem_Icc.mp (mem_filter.mp hx).1).2
      have uy := (mem_Icc.mp (mem_filter.mp hy).1).2
      omega
  · refine sieve ev _ ?_ ?_ (h2 m hl ha r)
    · intro x hx
      obtain ⟨hx, hx', pair⟩ := mem_filter.mp hx
      obtain ⟨lb, ub⟩ := mem_Icc.mp hx
      exact ⟨lb, by omega, Nat.even_iff.mpr (by omega), pair⟩
    · intro x hx y hy h
      have rx := (mem_filter.mp hx).2.1
      have ry := (mem_filter.mp hy).2.1
      omega

end OMA.R_oeis_a246452_R1_H2_R1_H2_R2
