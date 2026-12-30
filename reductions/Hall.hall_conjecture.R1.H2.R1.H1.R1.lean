import OMAReductions.R_Hall_hall_conjecture_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1

-- Exclude a growing interval on both sides of each square.
def H1 : Prop :=
  ∀ n d y k : ℤ, 0 < k → 1024*k ≤ n → 0 ≤ y →
    y^2 = (n^2 + d)^3 + k → n^4 < |d|^5

-- The small positive gap forces the exact representative modulo 8n.
def H2 : Prop :=
  ∀ n d y k : ℤ, 0 < k → 1024*k ≤ n → 0 ≤ y → 0 ≤ d → d ≤ 2*n →
    y^2 = (n^2 + d)^3 + k →
    let P := 8*n^4 + 12*n^2*d + 3*d^2
    let e := d^3*(8*n^2+9*d) - 2*P*(P % (8*n))
    32*n^2*k ≤ e ∧ e ≤ 64*n^2*k

-- Only this step remains. It has one input x and a single modular test.
-- There is no search for the square ordinate or for a coprime pair.
-- The filter removes intervals around all rational squares p²/h²
-- for denominators up to a bound that grows as the residual shrinks.
def H3 : Prop :=
  ∃ C : ℕ, ∀ x : ℕ,
    let n : ℤ := x.sqrt
    let d : ℤ := x - n^2
    let P := 8*n^4 + 12*n^2*d + 3*d^2
    let e := d^3*(8*n^2+9*d) - 2*P*(P % (8*n))
    0 < e →
    (∀ h p : ℤ, 1 ≤ h → h*n ≤ p → h = 1 ∨ 32*h^5*e ≤ n^3 →
      p^4 < |h^2*x - p^2|^5) →
    n^3 ≤ (C : ℤ)*e

lemma filtered (hw : H1) (n x y k e : ℤ) (hk : 0 < k)
    (hn : 1024*k ≤ n) (hy : 0 ≤ y) (he : 32*n^2*k ≤ e)
    (heq : y^2 = x^3+k) (h p : ℤ) (hh : 1 ≤ h) (hp : h*n ≤ p)
    (hc : h = 1 ∨ 32*h^5*e ≤ n^3) :
    p^4 < |h^2*x-p^2|^5 := by
  have hn' : 0 < n := by omega
  have hh' : 0 < h := by omega
  have hlim : 1024*h^5*k ≤ n := by
    rcases hc with rfl|hc
    · simpa using hn
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    linarith only [hc, mul_le_mul_of_nonneg_left he (show 0 ≤ h^5 by positivity)]
  have hb : 1024*(h^6*k) ≤ p := by
    linarith only [mul_le_mul_of_nonneg_left hlim hh'.le, hp]
  apply hw p _ (h^3*y) (h^6*k) (by positivity) hb (by positivity)
  linear_combination h^6*heq

private lemma bound (hw : H1) (hr : H2) (C : ℕ)
    (hc : ∀ x : ℕ,
                    let n : ℤ := x.sqrt
                    let d : ℤ := x - n^2
                    let P := 8*n^4 + 12*n^2*d + 3*d^2
                    let e := d^3*(8*n^2+9*d) - 2*P*(P % (8*n))
                    0 < e →
                    (∀ h p : ℤ, 1 ≤ h → h*n ≤ p → h = 1 ∨ 32*h^5*e ≤ n^3 →
                      p^4 < |h^2*x - p^2|^5) →
                    n^3 ≤ (C : ℤ)*e)
    (x y k : ℕ) (hk : 0 < k) (heq : y^2 = x^3+k) :
    x < ((1024+64*C+1)*k)^2 := by
  let n : ℤ := x.sqrt
  have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
  have h : n ≤ (1024+64*(C:ℤ))*k := by
    by_cases hn : 1024*(k:ℤ) ≤ n
    · have hn' : 0 < n := by omega
      have hlo : n^2 ≤ (x:ℤ) := by
        unfold n
        exact_mod_cast Nat.sqrt_le' x
      have hup : (x:ℤ) < (n+1)^2 := by
        unfold n
        exact_mod_cast Nat.lt_succ_sqrt' x
      have heq' : (y:ℤ)^2 = (x:ℤ)^3+k := by exact_mod_cast heq
      have heq'' : (y:ℤ)^2 = (n^2+((x:ℤ)-n^2))^3+k := by
        rw [heq']; ring
      obtain ⟨hl, hu⟩ := hr n (x-n^2) y k hk' hn (by positivity)
        (by omega) (by linarith) heq''
      have he := lt_of_lt_of_le (by positivity : (0:ℤ) < 32*n^2*k) hl
      have ha := hc x he (filtered hw n x y k _ hk' hn (by positivity) hl heq')
      let d : ℤ := x - n^2
      let P := 8*n^4 + 12*n^2*d + 3*d^2
      let e := d^3*(8*n^2+9*d) - 2*P*(P % (8*n))
      change n^3 ≤ (C:ℤ)*e at ha
      change e ≤ 64*n^2*k at hu
      apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
      linarith only [ha, mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg C),
        show 0 < n^2*k by positivity]
    · linarith [show 0 ≤ (C:ℤ)*k by positivity]
  have hb : x.sqrt ≤ (1024+64*C)*k := by unfold n at h; exact_mod_cast h
  refine lt_of_lt_of_le (Nat.lt_succ_sqrt' x) (Nat.pow_le_pow_left ?_ 2)
  rw [Nat.add_mul, one_mul]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Hall_hall_conjecture_R1_H2_R1.H1 := by
  rintro hw hr ⟨C, hc⟩
  refine ⟨1024+64*C+1, ?_⟩
  intro a b _ q r hq h _
  have hdiv : q*b^3+r = a^2 := by
    unfold q r
    rw [Nat.mul_comm, Nat.div_add_mod]
  have heq : (q*a)^2 = (q*b)^3+q^2*r := by
    rw [mul_pow, ← hdiv]
    ring
  have hu := bound hw hr C hc (q*b) (q*a) (q^2*r) (by positivity) heq
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
  calc
    q*b < ((1024+64*C+1)*(q^2*r))^2 := hu
    _ = q*((1024+64*C+1)^2*(q^3*r^2)) := by ring

end OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1
