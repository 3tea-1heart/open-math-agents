import OMAReductions.R_OeisA232616_conjecture_2_R2_H3_R1

/-!
Exclude every exponent shared by n and a power representation of z.
The gap bound is strict even if the shared exponent is two and
the smaller base is exactly one below the larger.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H3_R1_H1_R2

private theorem gap (y q : ℕ) (hy : 1 ≤ y) (hq : 2 ≤ q) :
    y ^ q + q * y < (y+1) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => nlinarith
  | succ q hq ih =>
    have big : y+1 ≤ (y+1)^q := Nat.le_self_pow (by omega) _
    have mul := Nat.mul_le_mul_left y ih.le
    rw [pow_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (q*y) hy]

private theorem primitive (x z n p : ℕ) (hx : 1 < x) (hz : 1 < z) (hn : 1 < n)
    (eq : x^n - n = z^p) (q : ℕ) (hq : 1 < q) (div : q ∣ n) (a : ℕ) : z ≠ a^q := by
  intro za
  obtain ⟨d,hd⟩ := div
  have dp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, mul_zero] at hd
    omega
  have grow : ∀ t : ℕ, t+1 ≤ x^t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (x^t) hx]
  have pos : 0 < z^p := pow_pos (by omega) _
  have identity : x^n = z^p + n := by omega
  have high : x^n = (x^d)^q := by rw [hd,mul_comm q d,pow_mul]
  have low : z^p = (a^p)^q := by rw [za,← pow_mul,mul_comm q p,pow_mul]
  rw [high, low] at identity
  have small : a^p < x^d :=
    (Nat.pow_lt_pow_iff_left (show q ≠ 0 by omega)).mp (by omega)
  let y := x^d - 1
  have dy : d ≤ y := by unfold y; have := grow d; omega
  have step := gap y q (by omega) hq
  have top : y+1 = x^d := by unfold y; omega
  rw [top] at step
  have bot := Nat.pow_le_pow_left (show a^p ≤ y by omega) q
  have nn := Nat.mul_le_mul_left q dy
  omega

def H1 : Prop := ∀ (x z n p : ℕ), 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    (∀ a : ℕ, x ≠ a ^ p) →
    n.Prime →
    (∀ q : ℕ, 1 < q → q ∣ n → ∀ a : ℕ, z ≠ a ^ q) →
    x ^ n - n = z ^ p → False

def H2 : Prop := ∀ (x z n p : ℕ), 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    (∀ a : ℕ, x ≠ a ^ p) →
    ¬ n.Prime →
    (∀ q : ℕ, 1 < q → q ∣ n → ∀ a : ℕ, z ≠ a ^ q) →
    x ^ n - n = z ^ p → False

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2_H3_R1.H1 := by
  intro prime composite x z n p hx hz hn hp big nd fac base eq
  have core := primitive x z n p hx hz hn eq
  by_cases h : n.Prime
  · exact prime x z n p hx hz hn hp big nd fac base h core eq
  · exact composite x z n p hx hz hn hp big nd fac base h core eq

end OMA.R_OeisA232616_conjecture_2_R2_H3_R1_H1_R2
