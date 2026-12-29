import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1
import Mathlib

/-!
For a balanced pair q = 2pk+1 and s = 2pl+1, the equation qs+1 = 2^p
forces pk+1 + pq l to vanish modulo 2^(p-1). Keep primality only on q.
The two open estimates are a progression upper bound and cancellation in
a sum of geometric quotients. The latter is needed only after summing over
indices k giving primes of the progression and over the nonzero frequencies.
-/

namespace OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1

open Finset Filter
open scoped Topology Classical

private def modulus (p : ℕ) : ℕ := 2 ^ (p - 1)
private def width (p : ℕ) : ℕ := 2 ^ ((p + 1) / 2)
private def indices (p : ℕ) :=
  (Icc 1 (width p / p)).filter fun k => (2*p*k + 1).Prime
private def exponents (j : ℕ) :=
  (range (2^j + 1)).filter fun p => 64 ≤ p ∧ p.Prime

private noncomputable def root (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (modulus p : ℂ))

private def step (p k : ℕ) := p * (2*p*k + 1)

private noncomputable def wave (p k h : ℕ) : ℝ :=
  let z := root p ^ (h * step p k)
  (root p ^ (h * (p*k + 1)) * ((z ^ width p - 1) / (z - 1))).re

private noncomputable def remainderTerm (p : ℕ) : ℝ :=
  (∑ k ∈ indices p, ∑ h ∈ (range (modulus p)).erase 0, wave p k h) / (modulus p : ℝ)

private lemma mod_pos (p : ℕ) : 0 < modulus p := by
  unfold modulus
  positivity

private lemma primitive (p : ℕ) : IsPrimitiveRoot (root p) (modulus p) :=
  Complex.isPrimitiveRoot_exp _ (mod_pos p).ne'

private lemma detect (p x : ℕ) :
    (∑ h ∈ range (modulus p), (root p ^ (h*x)).re) =
      if modulus p ∣ x then (modulus p : ℝ) else 0 := by
  simp_rw [mul_comm _ x, pow_mul]
  rw [← Complex.re_sum]
  split_ifs with hd
  · simp [((primitive p).pow_eq_one_iff_dvd x).mpr hd]
  · have ne : root p ^ x ≠ 1 := mt ((primitive p).pow_eq_one_iff_dvd x).mp hd
    have he := geom_sum_mul (root p ^ x) (modulus p)
    rw [← pow_mul, mul_comm x, pow_mul, (primitive p).pow_eq_one, one_pow, sub_self] at he
    rw [(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ne)]
    simp

private lemma geometric {p k h : ℕ} (hp : Odd p)
    (hh : h ∈ (range (modulus p)).erase 0) :
    wave p k h = ∑ l ∈ range (width p),
      (root p ^ (h * (p*k + 1 + step p k * l))).re := by
  have oddStep : Odd (step p k) := hp.mul ⟨p*k, by ring⟩
  have cop : (modulus p).Coprime (step p k) :=
    (Nat.coprime_two_left.mpr oddStep).pow_left _
  have ne : root p ^ (h * step p k) ≠ 1 := by
    intro he
    have hd := cop.dvd_of_dvd_mul_right (((primitive p).pow_eq_one_iff_dvd _).mp he)
    exact (not_le_of_gt (mem_range.mp (mem_erase.mp hh).2))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_erase.mp hh).1) hd)
  have eval : ((root p ^ (h * step p k)) ^ width p - 1) /
      (root p ^ (h * step p k) - 1) =
      ∑ l ∈ range (width p), (root p ^ (h * step p k)) ^ l :=
    (div_eq_iff (sub_ne_zero.mpr ne)).mpr (geom_sum_mul _ _).symm
  unfold wave
  dsimp only
  rw [eval, Finset.mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_add h (p*k + 1), ← mul_assoc h (step p k), pow_add, pow_mul _ (h * step p k)]

private noncomputable def hits (p k : ℕ) : ℝ :=
  ∑ l ∈ range (width p),
    if modulus p ∣ p*k + 1 + step p k * l then (1 : ℝ) else 0

private lemma count_modes {p : ℕ} (hp : Odd p) (k : ℕ) :
    hits p k * (modulus p : ℝ) =
      (∑ h ∈ (range (modulus p)).erase 0, wave p k h) + width p := by
  let f := fun h l : ℕ => (root p ^ (h * (p*k + 1 + step p k * l))).re
  calc
    _ = ∑ l ∈ range (width p), ∑ h ∈ range (modulus p), f h l := by
      unfold hits
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro l _
      dsimp only [f]
      rw [detect]
      split <;> simp
    _ = _ := by
      rw [sum_comm, ← sum_erase_add _ _ (mem_range.mpr (mod_pos p))]
      congr 1
      · exact sum_congr rfl fun h hh => (geometric hp hh (k := k)).symm
      · simp [f]

private lemma total_modes {p : ℕ} (hp : Odd p) :
    (∑ k ∈ indices p, hits p k) = remainderTerm p +
      (indices p).card * (width p : ℝ) / (modulus p : ℝ) := by
  unfold remainderTerm
  rw [← add_div, eq_div_iff (by exact_mod_cast (mod_pos p).ne' : (modulus p : ℝ) ≠ 0),
    Finset.sum_mul]
  simp_rw [count_modes hp, sum_add_distrib, sum_const, nsmul_eq_mul]

private lemma width_sq {p : ℕ} (hp : Odd p) :
    width p ^ 2 = 4 * modulus p := by
  have h := Nat.odd_iff.mp hp
  unfold width modulus
  rw [← pow_mul, show (p+1)/2 * 2 = 2 + (p-1) by omega, pow_add]
  rfl

private lemma twice_mod {p : ℕ} (hp : 0 < p) : 2 * modulus p = 2^p := by
  unfold modulus
  rw [← pow_succ', Nat.sub_add_cancel hp]

private def balanced (p : ℕ) : Prop :=
  64 ≤ p ∧ p.Prime ∧ ∃ k l : ℕ,
    let q := 2*p*k + 1
    let s := 2*p*l + 1
    q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q*s ∧ s ≤ p^2*q

/-- Bounding both coordinates separately lets the l-sum run over a full interval. -/
private lemma in_box {p : ℕ} (hb : balanced p) :
    ∃ k ∈ indices p, ∃ l ∈ range (width p), modulus p ∣ p*k + 1 + step p k * l := by
  obtain ⟨h64, hp, k, l, hq, _, hle, hm, hs⟩ := hb
  let q := 2*p*k + 1
  let s := 2*p*l + 1
  have he : q*s + 1 = 2 * modulus p := by
    rw [twice_mod hp.pos, ← hm, mersenne, Nat.sub_add_cancel (show 1 ≤ 2^p from Nat.one_le_pow _ _ (by decide))]
  have small : q*s ≤ width p ^ 2 := by
    rw [width_sq (hp.odd_of_ne_two (by omega))]
    omega
  have qq : q ≤ width p := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rw [sq]; exact (Nat.mul_le_mul_left q hle).trans small)
  have ss : s ≤ p * width p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      s^2 = s*s := sq s
      _ ≤ (p^2*q)*s := Nat.mul_le_mul_right s hs
      _ = p^2*(q*s) := mul_assoc _ _ _
      _ ≤ p^2*width p^2 := Nat.mul_le_mul_left _ small
      _ = _ := (mul_pow _ _ _).symm
  have hk : k ∈ indices p := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hq⟩
    · by_contra! h
      have h0 : k = 0 := by omega
      simp [h0] at hq
      exact Nat.not_prime_one hq
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      unfold q at qq
      rw [mul_assoc] at qq
      rw [mul_comm k]
      omega
  have hl : l < width p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    unfold s at ss
    rw [mul_assoc] at ss
    omega
  refine ⟨k, hk, l, mem_range.mpr hl, ?_⟩
  have exactHit : p*k + 1 + step p k * l = modulus p := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← he]
    unfold q s step
    ring
  rw [exactHit]

private lemma covers {p : ℕ} (hb : balanced p) :
    1 ≤ ∑ k ∈ indices p, hits p k := by
  obtain ⟨k, hk, l, hl, hd⟩ := in_box hb
  have nn (k l : ℕ) : 0 ≤
      (if modulus p ∣ p*k + 1 + step p k * l then (1 : ℝ) else 0) := by
    split <;> norm_num
  have one : 1 ≤ hits p k := by
    simpa only [hits, if_pos hd] using single_le_sum (fun i _ => nn k i) hl
  exact one.trans (single_le_sum (f := hits p)
    (fun i _ => sum_nonneg fun l _ => nn i l) hk)

private lemma principal {p : ℕ} {C : ℝ} (hp : p.Prime) (h64 : 64 ≤ p)
    (hc : (indices p).card * (p : ℝ)^2 ≤ C * width p) :
    (indices p).card * (width p : ℝ) / (modulus p : ℝ) ≤
      4*C * (1 / (p : ℝ)^2) := by
  have hm : 0 < (modulus p : ℝ) := by exact_mod_cast mod_pos p
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have sqw : (width p : ℝ)^2 = 4 * (modulus p : ℝ) := by
    exact_mod_cast width_sq (hp.odd_of_ne_two (by omega))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hm (by positivity)]
  calc
    _ = ((indices p).card * (p : ℝ)^2) * width p := by ring
    _ ≤ (C * width p) * width p := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = C * (width p : ℝ)^2 := by ring
    _ = _ := by rw [sqw]; ring

private lemma total_bound {C : ℝ} (hC : 0 < C)
    (sieve : ∀ p : ℕ, 64 ≤ p → p.Prime →
      (indices p).card * (p : ℝ)^2 ≤ C * width p) (j : ℕ) :
    (((range (2^j + 1)).filter balanced).card : ℝ) ≤
      (∑ p ∈ exponents j, |remainderTerm p|) +
        4*C * ∑' p : ℕ, 1 / (p : ℝ)^2 := by
  let E := (range (2^j + 1)).filter balanced
  have sub : E ⊆ exponents j := by
    intro p h
    obtain ⟨hr, hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hr, hb.1, hb.2.1⟩
  have summ : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  calc
    _ = ∑ _p ∈ E, (1 : ℝ) := by simp [E]
    _ ≤ ∑ p ∈ E, (|remainderTerm p| + 4*C * (1 / (p : ℝ)^2)) := by
      apply sum_le_sum
      intro p h
      have hb : balanced p := (mem_filter.mp h).2
      have h64 := hb.1
      have hp := hb.2.1
      have hcount := covers hb
      rw [total_modes (hp.odd_of_ne_two (by omega))] at hcount
      exact hcount.trans (add_le_add (le_abs_self _) (principal hp h64 (sieve p h64 hp)))
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _)
        (mul_le_mul_of_nonneg_left (summ.sum_le_tsum E (fun _ _ => by positivity))
          (by positivity))

/-- A uniform upper sieve bound for primes in one progression at exponential range. -/
def H1 : Prop :=
  let width := fun p : ℕ => (2 : ℕ) ^ ((p + 1) / 2)
  let indices := fun p : ℕ => (Icc 1 (width p / p)).filter fun k => (2*p*k + 1).Prime
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 64 ≤ p → p.Prime →
    (indices p).card * (p : ℝ)^2 ≤ C * width p

/-- Mean cancellation in the nonconstant modes of the incomplete geometric sums. -/
def H2 : Prop :=
  let modulus := fun p : ℕ => (2 : ℕ) ^ (p - 1)
  let width := fun p : ℕ => (2 : ℕ) ^ ((p + 1) / 2)
  let indices := fun p : ℕ => (Icc 1 (width p / p)).filter fun k => (2*p*k + 1).Prime
  let exponents := fun j : ℕ => (range (2^j + 1)).filter fun p => 64 ≤ p ∧ p.Prime
  let root := fun p : ℕ => Complex.exp (2 * Real.pi * Complex.I / (modulus p : ℂ))
  let wave := fun p k h : ℕ =>
    let z := root p ^ (h * (p * (2*p*k + 1)))
    (root p ^ (h * (p*k + 1)) * ((z ^ width p - 1) / (z - 1))).re
  let remainderTerm := fun p : ℕ =>
    (∑ k ∈ indices p, ∑ h ∈ (range (modulus p)).erase 0, wave p k h) / (modulus p : ℝ)
  Tendsto (fun j : ℕ => (∑ p ∈ exponents j, |remainderTerm p|) / (j : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1.H2 := by
  rintro ⟨C, hC, sieve⟩ cancel
  change Tendsto (fun j : ℕ => (∑ p ∈ exponents j, |remainderTerm p|) / (j : ℝ)) atTop (𝓝 0) at cancel
  have upper := cancel.add (tendsto_const_div_atTop_nhds_zero_nat
    (4*C * ∑' p : ℕ, 1 / (p : ℝ)^2))
  rw [add_zero] at upper
  suffices lim : Tendsto (fun j : ℕ =>
    (((range (2^j + 1)).filter balanced).card : ℝ) / (j : ℝ)) atTop (𝓝 0) by
    unfold OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1.H2
    dsimp only
    refine lim.congr' (Eventually.of_forall fun j => ?_)
    congr 3
    ext p
    simp only [mem_filter, balanced]
  apply squeeze_zero (fun _ => by positivity) _ upper
  intro j
  rw [← add_div]
  exact div_le_div_of_nonneg_right (total_bound hC sieve j) (by positivity)

end OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1
