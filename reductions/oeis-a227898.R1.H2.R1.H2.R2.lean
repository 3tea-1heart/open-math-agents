import OMAReductions.R_oeis_a227898_R1_H2_R1

-- Credit: @kumagi
namespace OMA.R_oeis_a227898_R1_H2_R1_H2_R2
open Finset ArithmeticFunction

/-- When the least prime factor exceeds the two-fifths power, a composite
has exactly two prime factors counted with multiplicity. -/
theorem two_factors {m : ℕ} (hm : 1 < m) (h : m^2 < m.minFac^5)
    (hc : ¬ m.Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q := by
  let p := m.minFac
  let q := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ m := Nat.minFac_dvd m
  have he : p*q = m := Nat.mul_div_cancel' hd
  have hq : 1 < q := by
    by_contra! small
    interval_cases q
    · simp at he; omega
    · rw [mul_one] at he
      exact hc (he ▸ hp)
  refine ⟨p,q,hp,?_,he.symm⟩
  by_contra bad
  have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd hd))
  have hs : p^2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans
    (Nat.minFac_sq_le_self (by omega) bad)
  have hcube : p^3 ≤ m := by
    calc
      _ = p*p^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul_left _ hs
      _ = m := he
  apply (not_lt_of_ge _ h)
  calc
    p^5 ≤ p^(3*2) := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p^3)^2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hcube 2

theorem prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp,pow_one]

theorem rough_sign {m : ℕ} (hm : 1 < m) (h : m^2 < m.minFac^5) :
    liouville m = if m.Prime then -1 else 1 := by
  split
  · exact prime_sign ‹_›
  · obtain ⟨p,q,hp,hq,rfl⟩ := two_factors hm h ‹_›
    rw [liouville_apply_mul,prime_sign hp,prime_sign hq]
    norm_num

/-- Pair correlations minus first moments give weight six to three
primes, minus two to exactly one prime and zero in the other cases. -/
theorem score {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (ax : x^2 < x.minFac^5) (ay : y^2 < y.minFac^5) (az : z^2 < z.minFac^5) :
    (liouville (x*y) + liouville (y*z) + liouville (z*x)) -
      (liouville x + liouville y + liouville z) =
      6 * (if x.Prime ∧ y.Prime ∧ z.Prime then 1 else 0) -
      2 * (if liouville x + liouville y + liouville z = 1 then 1 else 0) := by
  rw [liouville_apply_mul,liouville_apply_mul,liouville_apply_mul,
    rough_sign hx ax,rough_sign hy ay,rough_sign hz az]
  by_cases h1 : x.Prime <;> by_cases h2 : y.Prime <;> by_cases h3 : z.Prime <;>
    norm_num [h1,h2,h3]

/-- The identity is valid on arbitrary finite sets of rough triples.
In particular no three-factor Liouville correlation is needed. -/
theorem moment_identity (A : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ A, 1 < x ∧ 1 < f x ∧ 1 < g x ∧
      x^2 < x.minFac^5 ∧ (f x)^2 < (f x).minFac^5 ∧ (g x)^2 < (g x).minFac^5) :
    (∑ x ∈ A, (liouville (x*f x) + liouville (f x*g x) + liouville (g x*x))) -
      (∑ x ∈ A, (liouville x + liouville (f x) + liouville (g x))) =
      6 * ((A.filter (fun x => x.Prime ∧ (f x).Prime ∧ (g x).Prime)).card : ℤ) -
      2 * ((A.filter (fun x => liouville x + liouville (f x) + liouville (g x) = 1)).card : ℤ) := by
  rw [← sum_boole,← sum_boole,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨a,b,c,d,e,i⟩ := h x hx
  exact score a b c d e i

/-- Strict first moment bound on the three sifted inputs. -/
def H1 : Prop := ∀ n : ℕ, 5000 < n →
    let f := fun x : ℕ => x+6
    let g := fun x : ℕ => n+(n-x)^2
    let A := (Ico 2 n).filter (fun x =>
      x^2 < x.minFac^5 ∧ (f x)^2 < (f x).minFac^5 ∧ (g x)^2 < (g x).minFac^5)
    2 * (∑ x ∈ A, (liouville x + liouville (f x) + liouville (g x))) < -(A.card : ℤ)

/-- Lower bound for the sum of the three pair correlations on the same set. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n →
    let f := fun x : ℕ => x+6
    let g := fun x : ℕ => n+(n-x)^2
    let A := (Ico 2 n).filter (fun x =>
      x^2 < x.minFac^5 ∧ (f x)^2 < (f x).minFac^5 ∧ (g x)^2 < (g x).minFac^5)
    (-(A.card : ℤ)) ≤ 2 * (∑ x ∈ A,
      (liouville (x*f x) + liouville (f x*g x) + liouville (g x*x)))

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R1.H2 := by
  intro first pairs n _ hn
  let f := fun x : ℕ => x+6
  let g := fun x : ℕ => n+(n-x)^2
  let A := (Ico 2 n).filter (fun x =>
    x^2 < x.minFac^5 ∧ (f x)^2 < (f x).minFac^5 ∧ (g x)^2 < (g x).minFac^5)
  have h : ∀ x ∈ A, 1 < x ∧ 1 < f x ∧ 1 < g x ∧
      x^2 < x.minFac^5 ∧ (f x)^2 < (f x).minFac^5 ∧ (g x)^2 < (g x).minFac^5 := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp ha).1,by dsimp [f]; omega,by dsimp [g]; omega,hb⟩
  have hdiff := lt_of_lt_of_le (first n hn) (pairs n hn)
  have hid := moment_identity A f g h
  have hpos : 0 < (A.filter (fun x => x.Prime ∧ (f x).Prime ∧ (g x).Prime)).card := by
    have hnonneg : (0 : ℤ) ≤ ((A.filter (fun x =>
      liouville x + liouville (f x) + liouville (g x) = 1)).card : ℤ) := by positivity
    zify
    linarith only [hdiff,hid,hnonneg]
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  obtain ⟨ha,hx,hf,hg⟩ := mem_filter.mp hx
  exact ⟨x,hx,(mem_Ico.mp (mem_filter.mp ha).1).2,hf,hg⟩

end OMA.R_oeis_a227898_R1_H2_R1_H2_R2
