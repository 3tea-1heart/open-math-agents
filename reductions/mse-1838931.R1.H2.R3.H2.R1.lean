import OMAReductions.R_mse_1838931_R1_H2_R3

-- Credit: @kumagi
-- Source: https://math.stackexchange.com/questions/1838931
/-!
Prime detection on factorial quotients by a folded Möbius sum.
The small-divisor transfer is motivated by @winsid96's companion
reduction on the other residue class. No collision bound is needed.
-/
namespace OMA.R_mse_1838931_R1_H2_R3_H2_R1

open Finset ArithmeticFunction OMA.R_mse_1838931_R1_H2_R3
open scoped ArithmeticFunction.Moebius

/-- Small Möbius argument, including the diagonal. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p % 4 = 3 →
    (3 : ℤ)*p < 4*(Nat.log 2 p : ℤ) *
      ∑ m ∈ Ico p.sqrt p, ∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧
        a ≤ m.factorial / a % p, μ a * ((m.factorial / a % p).primeFactors.card : ℤ)

/-- Large Möbius argument, with the small factor carrying the divisor weight. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p % 4 = 3 →
    -(3 : ℤ)*p ≤ 4*(Nat.log 2 p : ℤ) *
      ∑ m ∈ Ico p.sqrt p, ∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧
        a < m.factorial / a % p, μ (m.factorial / a % p) * (a.primeFactors.card : ℤ)

lemma indicator (r : ℕ) (hr : 0 < r) :
    ∑ z ∈ r.divisorsAntidiagonal, μ z.1 * (z.2.primeFactors.card : ℤ) =
      if r.Prime then 1 else 0 := by
  have h : ∀ n > 0, ∑ i ∈ Nat.divisors n, (if i.Prime then (1 : ℤ) else 0) =
      (n.primeFactors.card : ℤ) := by
    intro n hn
    have eq : n.divisors.filter Nat.Prime = n.primeFactors := by
      ext q
      simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
      tauto
    rw [← sum_filter, eq]
    simp
  simpa using (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun i => if i.Prime then 1 else 0) (g := fun n => n.primeFactors.card)).mp h r hr

lemma fold_sum (r : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ z ∈ r.divisorsAntidiagonal with z.1 ≤ z.2, f z.1 z.2) +
      (∑ z ∈ r.divisorsAntidiagonal with z.1 < z.2, f z.2 z.1) =
        ∑ z ∈ r.divisorsAntidiagonal, f z.1 z.2 := by
  have swap :
      (∑ z ∈ r.divisorsAntidiagonal with z.1 < z.2, f z.2 z.1) =
      ∑ z ∈ r.divisorsAntidiagonal with ¬ z.1 ≤ z.2, f z.1 z.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) (by simp)
    · rintro ⟨a,b⟩ h
      simpa [Nat.mem_divisorsAntidiagonal, mul_comm] using h
    · rintro ⟨a,b⟩ h
      simpa [Nat.mem_divisorsAntidiagonal, mul_comm] using h
  rw [swap, sum_filter_add_sum_filter_not]

lemma transfer {p m a : ℕ} (hp : p.Prime) (hm : m < p)
    (ha : 0 < a) (le : a ≤ m) :
    (a ∣ m.factorial / p ↔ a ∣ m.factorial % p) ∧
    (a ∣ m.factorial / p → m.factorial % p = a * (m.factorial / a % p)) := by
  have dv := Nat.dvd_factorial ha le
  have co : a.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd ha d).not_gt (le.trans_lt hm))).symm
  have tot : a ∣ p * (m.factorial / p) + m.factorial % p := by
    rwa [Nat.div_add_mod]
  have iff : a ∣ m.factorial / p ↔ a ∣ m.factorial % p := by
    constructor
    · intro d
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right d p)).mp tot
    · intro d
      exact co.dvd_of_dvd_mul_left ((Nat.dvd_add_left d).mp tot)
  refine ⟨iff, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := iff.mp h
  obtain ⟨c, hc⟩ := h
  have eq : m.factorial = a * (p*c+b) := by
    calc
      _ = p * (m.factorial / p) + m.factorial % p := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [hb, hc]; ring
  have lt : b < p := (Nat.le_mul_of_pos_left b ha).trans_lt (hb ▸ Nat.mod_lt m.factorial hp.pos)
  rw [hb, eq, Nat.mul_div_cancel_left _ ha, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

lemma positive_residue {p m : ℕ} (hp : p.Prime) (hm : m < p) : 0 < m.factorial % p := by
  by_contra! h
  exact hm.not_ge (hp.dvd_factorial.mp (Nat.dvd_of_mod_eq_zero (by omega)))

lemma reindex {p m : ℕ} (hp : p.Prime) (hm : m < p) (lo : p.sqrt ≤ m)
    (rel : ℕ → ℕ → Prop) [DecidableRel rel] (bound : ∀ a b, rel a b → a ≤ b)
    (f : ℕ → ℕ → ℤ) :
    (∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧ rel a (m.factorial / a % p),
      f a (m.factorial / a % p)) =
    ∑ z ∈ (m.factorial % p).divisorsAntidiagonal with rel z.1 z.2, f z.1 z.2 := by
  have pos := positive_residue hp hm
  have recover (a b : ℕ) (eq : a*b = m.factorial % p) (r : rel a b) :
      a ∈ Icc 1 p.sqrt ∧ a ∣ m.factorial / p ∧ m.factorial / a % p = b := by
    have ha : 0 < a := Nat.pos_of_mul_pos_right (eq.symm ▸ pos : 0 < a*b)
    have le : a ≤ p.sqrt := by
      apply Nat.le_sqrt.mpr
      exact (Nat.mul_le_mul_left a (bound _ _ r)).trans (eq.trans_le (Nat.mod_lt _ hp.pos).le)
    have tr := transfer hp hm ha (le.trans lo)
    have d := tr.1.mpr (show a ∣ m.factorial % p from ⟨b, eq.symm⟩)
    exact ⟨mem_Icc.mpr ⟨ha, le⟩, d, Nat.eq_of_mul_eq_mul_left ha ((tr.2 d).symm.trans eq.symm)⟩
  refine sum_nbij' (fun a => (a, m.factorial / a % p)) Prod.fst ?_ ?_ (by simp) ?_ (by simp)
  · intro a h
    obtain ⟨ha, d, r⟩ := mem_filter.mp h
    obtain ⟨pa, le⟩ := mem_Icc.mp ha
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨((transfer hp hm pa (le.trans lo)).2 d).symm, pos.ne'⟩, r⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨hv, r⟩ := mem_filter.mp h
    obtain ⟨ha, d, recov⟩ := recover a b (Nat.mem_divisorsAntidiagonal.mp hv).1 r
    exact mem_filter.mpr ⟨ha, d, by simpa only [recov] using (show rel a b from r)⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨hv, r⟩ := mem_filter.mp h
    exact Prod.ext rfl (recover a b (Nat.mem_divisorsAntidiagonal.mp hv).1 r).2.2

/-- The two sums detect primes exactly, even at square residues. -/
theorem detect {p m : ℕ} (hp : p.Prime) (hm : m < p) (lo : p.sqrt ≤ m) :
    (∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧ a ≤ m.factorial / a % p,
        μ a * ((m.factorial / a % p).primeFactors.card : ℤ)) +
    (∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧ a < m.factorial / a % p,
        μ (m.factorial / a % p) * (a.primeFactors.card : ℤ)) =
      if (m.factorial % p).Prime then 1 else 0 := by
  rw [reindex hp hm lo (· ≤ ·) (fun _ _ h => h) (fun a b => μ a * (b.primeFactors.card : ℤ)),
      reindex hp hm lo (· < ·) (fun _ _ h => h.le) (fun a b => μ b * (a.primeFactors.card : ℤ)),
      fold_sum _ (fun a b => μ a * (b.primeFactors.card : ℤ))]
  exact indicator _ (positive_residue hp hm)

lemma exclusions {p q : ℕ} (hp : p.Prime) (pl : 256 < p) (pc : p % 4 = 3)
    (hq : q.Prime) (ql : q < p) : (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1 := by
  have uq (x : ℕ) (lt : x < p) (e : (q : ZMod p) = x) : q = x := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ql, Nat.mod_eq_of_lt lt] at h
  constructor
  · intro h
    exact hq.ne_one (uq 1 hp.one_lt (by simpa using h))
  · intro h
    have eq : ((p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
    have pq := uq (p-1) (by omega) (h.trans eq.symm)
    have two := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (by omega)
    omega

lemma interior {p q m : ℕ} (hp : p.Prime) (pl : 256 < p) (pc : p % 4 = 3)
    (hq : q.Prime) (ql : q < p) (hm : m < p)
    (eq : (q : ZMod p) = m.factorial) : m < p-2 ∧ m ≠ (p-1)/2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, hn⟩ := exclusions hp pl pc hq ql
  constructor
  · by_contra! h
    rcases (show m = p-1 ∨ m = p-2 by omega) with h | h
    · exact hn (eq.trans (by rw [h]; exact ZMod.wilsons_lemma p))
    · have e := reflection hp 1 hp.one_lt
      rw [show p-1-1 = m by omega] at e
      exact h1 (eq.trans (by simpa using e))
  · intro h
    have e := reflection hp m hm
    rw [show p-1-m = m by omega, ← eq, ← sq,
      show m+1 = 2*((m+1)/2) by omega, pow_mul, neg_one_sq, one_pow] at e
    exact (sq_eq_one_iff.mp e).elim h1 hn

theorem main : H1 → H2 → OMA.R_mse_1838931_R1_H2_R3.H2 := by
  intro lower upper p hp pl pc _ short
  obtain ⟨m, hm, prime⟩ : ∃ m ∈ Ico p.sqrt p, (m.factorial % p).Prime := by
    by_contra! no
    have A := lower p hp pl pc
    have B := upper p hp pl pc
    have h := add_lt_add_of_lt_of_le A B
    rw [← mul_add, ← sum_add_distrib] at h
    have zero : (∑ m ∈ Ico p.sqrt p, ((∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧
        a ≤ m.factorial / a % p, μ a * ((m.factorial / a % p).primeFactors.card : ℤ)) +
      (∑ a ∈ Icc 1 p.sqrt with a ∣ m.factorial / p ∧ a < m.factorial / a % p,
        μ (m.factorial / a % p) * (a.primeFactors.card : ℤ)))) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [detect hp (mem_Ico.mp hi).2 (mem_Ico.mp hi).1, if_neg (no i hi)]
    rw [zero, mul_zero] at h
    omega
  obtain ⟨lo, hi⟩ := mem_Ico.mp hm
  let q := m.factorial % p
  have ql : q < p := Nat.mod_lt _ hp.pos
  have modq : q ≡ m.factorial [MOD p] := Nat.mod_modEq _ _
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr modq
  obtain ⟨top, center⟩ := interior hp pl pc prime ql hi eq
  have low : 3 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  rcases lt_or_gt_of_ne center with l | g
  · have big : 32 < m := by
      by_contra! small
      exact short ⟨q, m, prime, ql, by omega, small, Or.inl ⟨by omega, modq⟩⟩
    exact ⟨q, m, prime, ql, big, l, Or.inl ⟨by omega, modq⟩⟩
  · let k := p-1-m
    have reflected : (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k+1) := by
      rw [eq, mul_comm, ← reflection hp k (by unfold k; omega),
        show p-1-k = m by unfold k; omega]
    have big : 32 < k := by
      by_contra! small
      exact short ⟨q, k, prime, ql, by unfold k; omega, small, Or.inr reflected⟩
    exact ⟨q, k, prime, ql, big, by unfold k; omega, Or.inr reflected⟩

end OMA.R_mse_1838931_R1_H2_R3_H2_R1
