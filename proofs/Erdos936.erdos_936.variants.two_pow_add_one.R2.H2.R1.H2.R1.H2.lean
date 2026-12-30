import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H2_R1

-- Step Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://www.erdosproblems.com/936
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388307

/-!
A direct descent for square products. If (x²+1)(y²+1) is square then
x and y have the same power of 2 dividing them. We do not need a fundamental
unit, or a squarefree decomposition of the multiplier.
-/
namespace SquareClassDescent

/-- The two divisibility tests agree one doubling above every common divisor. -/
def Match (x y : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ x → d ∣ y → (2*d ∣ x ↔ 2*d ∣ y)

theorem flip {x y : ℤ} (h : Match x y) : Match y x :=
  fun d a b => (h d b a).symm

theorem smaller {x y z : ℤ} (hx : 0 ≤ x) (hy : x < y)
    (hz : z^2 = (x^2+1)*(y^2+1))
    (ih : ∀ v w : ℤ, 0 ≤ v → v < y → w^2 = (x^2+1)*(v^2+1) → Match x v) :
    Match x y := by
  have h0 : 0 < y := by omega
  have hz' : |z|^2 = (x^2+1)*(y^2+1) := by rwa [sq_abs]
  have pos : 0 < x := by
    by_contra! e
    have he : x = 0 := by omega
    rw [he] at hz'
    have h1 : y < |z| := (sq_lt_sq₀ (by omega) (abs_nonneg z)).mp (by nlinarith)
    have h2 : |z| < y+1 := (sq_lt_sq₀ (abs_nonneg z) (by omega)).mp (by nlinarith)
    omega
  have lower : x*y < |z| := by
    apply (sq_lt_sq₀ (mul_nonneg hx h0.le) (abs_nonneg z)).mp
    rw [hz']
    nlinarith [sq_nonneg x, sq_nonneg y]
  have upper : x*|z| < (x^2+1)*y := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    have h := mul_pos (show 0 < x^2+1 by positivity)
      (sub_pos.mpr ((sq_lt_sq₀ hx h0.le).mpr hy))
    rw [mul_pow, hz']
    linarith only [h]
  let r := |z|-x*y
  have hr : 0 < x*r := mul_pos pos (sub_pos.mpr lower)
  have hr' : x*r < y := by unfold r; linarith only [upper]
  let v := y - 2*x*r
  let w := |z| - 2*(x^2+1)*r
  have hv : |v| < y := by unfold v; rw [abs_lt]; constructor <;> linarith
  have eq : w^2 = (x^2+1)*(|v|^2+1) := by
    rw [sq_abs]
    unfold w v r
    linear_combination hz'
  intro d dx dy
  have keep : 2*d ∣ 2*x*r := dvd_mul_of_dvd_left (mul_dvd_mul_left 2 dx) r
  have dv : d ∣ |v| := by
    apply (dvd_abs _ _).mpr
    exact dvd_sub dy ((dvd_mul_left d 2).trans keep)
  rw [ih |v| w (abs_nonneg _) hv eq d dx dv, dvd_abs]
  exact dvd_sub_left keep

theorem match_of_square (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z^2 = (x^2+1)*(y^2+1)) : Match x y := by
  suffices H : ∀ n : ℕ, ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → a+b < n →
      c^2 = (a^2+1)*(b^2+1) → Match a b by
    exact H (x+y+1).toNat x y z hx hy (by omega) hz
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b c ha hb hab hc
    rcases lt_trichotomy a b with lt|eq|gt
    · apply smaller ha lt hc
      exact fun v w hv h e => ih a v w ha hv (by omega) e
    · subst b
      exact fun _ _ _ => Iff.rfl
    · apply flip
      rw [mul_comm] at hc
      apply smaller hb gt hc
      exact fun v w hv h e => ih b v w hb hv (by omega) e

/-- The common multiplier can be eliminated even if it has repeated prime factors. -/
theorem common_multiplier (t x y a b : ℕ) (ht : 0 < t)
    (ha : t*(x^2+1) = a^2) (hb : t*(y^2+1) = b^2) :
    ∀ d : ℕ, d ∣ x → d ∣ y → (2*d ∣ x ↔ 2*d ∣ y) := by
  have hs : (a*b)^2 = t^2*((x^2+1)*(y^2+1)) := by
    rw [mul_pow, ← ha, ← hb]
    ring
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (n := 2) (by decide)).mp
    (show t^2 ∣ (a*b)^2 by rw [hs]; exact dvd_mul_right _ _)
  rw [hz, mul_pow] at hs
  have e := Nat.mul_left_cancel (show 0 < t^2 by positivity) hs
  have m := match_of_square x y z (by positivity) (by positivity) (by exact_mod_cast e)
  intro d dx dy
  have q := m d (by exact_mod_cast dx) (by exact_mod_cast dy)
  exact_mod_cast q

/-- At each positive multiplier all square hits have the same 2-adic order,
even if the odd parts of the inputs are allowed to vary independently. -/
theorem equal_exponents (t m n u v a b : ℕ) (ht : 0 < t)
    (hu : Odd u) (hv : Odd v)
    (ha : t*((2^m*u)^2+1) = a^2) (hb : t*((2^n*v)^2+1) = b^2) : m = n := by
  have le (i j r s c e : ℕ) (hr : Odd r)
      (hc : t*((2^i*r)^2+1) = c^2) (he : t*((2^j*s)^2+1) = e^2) : j ≤ i := by
    by_contra! lt
    have dvd : 2*2^i ∣ 2^j*s := by
      rw [mul_comm, ← pow_succ]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 lt) s
    have div := (common_multiplier t _ _ _ _ ht hc he (2^i) (dvd_mul_right _ _)
      ((dvd_mul_left (2^i) 2).trans dvd)).mpr dvd
    rw [mul_comm 2] at div
    obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (show 0 < 2^i by positivity) div
    obtain ⟨l,hl⟩ := hr
    omega
  exact Nat.le_antisymm (le n m v u b a hv hb ha) (le m n u v a b hu ha hb)

theorem unique (t m n a b : ℕ) (ht : 0 < t)
    (ha : t*(2^(2*m)+1) = a^2) (hb : t*(2^(2*n)+1) = b^2) : m = n := by
  apply equal_exponents t m n 1 1 a b ht (by decide) (by decide)
  · simpa only [mul_one, ← pow_mul, Nat.mul_comm m 2] using ha
  · simpa only [mul_one, ← pow_mul, Nat.mul_comm n 2] using hb

end SquareClassDescent

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H2_R1.H2 := by
  intro t ht
  apply Filter.eventually_atTop.mpr
  by_cases ex : ∃ m a : ℕ, t * (2^(2*m)+1) = a^2
  · obtain ⟨m,a,ha⟩ := ex
    refine ⟨m+1, fun n hn b hb => ?_⟩
    have eq := SquareClassDescent.unique t m n a b ht ha hb
    omega
  · exact ⟨0,fun n _ b hb => ex ⟨n,b,hb⟩⟩
