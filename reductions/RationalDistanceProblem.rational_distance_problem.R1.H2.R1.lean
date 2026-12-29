import OMAReductions.R_RationalDistanceProblem_rational_distance_problem_R1

-- Credit: @kumagi
/-!
# A local test for the signed distance differences of a square

Write the signed lower lengths as (qt+p)/2, (qt-p)/2 and the upper
ones as (pt+q)/2, (pt-q)/2. This builds in the British flag identity.
The remaining condition is even in t. Clearing p=P/R and q=Q/R
and completing the square in ((P²-Q²)t)² gives the modular test below.
The same integers P,Q,R must work at every prime. The local roots may vary.
-/

namespace OMA.R_RationalDistanceProblem_rational_distance_problem_R1_H2_R1

/-- The two roots of the outer square need not be chosen coherently at the primes. -/
lemma nested_lift
    (obstruct : ∀ a b : ℤ, ¬ IsSquare a → ¬ IsSquare b →
      ∃ l : ℕ, l.Prime ∧ ¬ IsSquare (a : ZMod l) ∧ ¬ IsSquare (b : ZMod l))
    (B D : ℤ)
    (h : ∀ l : ℕ, l.Prime → ∃ s : ZMod l, (s ^ 2 - B) ^ 2 = D) :
    ∃ s : ℤ, (s ^ 2 - B) ^ 2 = D := by
  have hd : IsSquare D := by
    by_contra hn
    obtain ⟨l, hl, hn', _⟩ := obstruct D D hn hn
    obtain ⟨s, hs⟩ := h l hl
    exact hn' ⟨s ^ 2 - B, by rw [← sq, hs]⟩
  obtain ⟨d, rfl⟩ := IsSquare.exists_sq D hd
  have hor : IsSquare (B + d) ∨ IsSquare (B - d) := by
    by_contra! hn
    obtain ⟨l, hl, hp, hm⟩ := obstruct _ _ hn.1 hn.2
    let _ : Fact l.Prime := ⟨hl⟩
    obtain ⟨s, hs⟩ := h l hl
    rw [Int.cast_pow] at hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact hp ⟨s, by rw [Int.cast_add, ← sq]; linear_combination -he⟩
    · exact hm ⟨s, by rw [Int.cast_sub, ← sq]; linear_combination -he⟩
  rcases hor with hp | hm
  · obtain ⟨s, hs⟩ := IsSquare.exists_sq _ hp
    exact ⟨s, by rw [← hs]; ring⟩
  · obtain ⟨s, hs⟩ := IsSquare.exists_sq _ hm
    exact ⟨s, by rw [← hs]; ring⟩

/-- A rational length whose squared value is integral can be lifted integrally. -/
lemma scale_length (A B : ℤ) (r : ℚ) (hr : (A : ℚ) ^ 2 + B ^ 2 = r ^ 2) :
    ∃ m : ℤ, A ^ 2 + B ^ 2 = m ^ 2 := by
  apply IsSquare.exists_sq
  apply Rat.isSquare_intCast_iff.mp
  exact ⟨r, by push_cast; rw [hr, sq]⟩

/-- Use the common denominator of just the two coordinates. -/
lemma glue (x y a b c d : ℚ) (hy : y ≠ 0)
    (ha : x ^ 2 + y ^ 2 = a ^ 2)
    (hb : (1 - x) ^ 2 + y ^ 2 = b ^ 2)
    (hc : (1 - x) ^ 2 + (1 - y) ^ 2 = c ^ 2)
    (hd : x ^ 2 + (1 - y) ^ 2 = d ^ 2) :
    OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H2 := by
  let N : ℤ := x.den * (y.den : ℤ)
  let X : ℤ := x.num * (y.den : ℤ)
  let Y : ℤ := y.num * (x.den : ℤ)
  have hn : N ≠ 0 := mul_ne_zero (by exact_mod_cast x.den_ne_zero)
    (by exact_mod_cast y.den_ne_zero)
  have hx' : (X : ℚ) = N * x := by
    dsimp [X, N]
    push_cast
    rw [← x.den_mul_eq_num]
    ring
  have hy' : (Y : ℚ) = N * y := by
    dsimp [Y, N]
    push_cast
    rw [← y.den_mul_eq_num]
    ring
  have hY : Y ≠ 0 := by
    exact_mod_cast (show (Y : ℚ) ≠ 0 by
      rw [hy']; exact mul_ne_zero (by exact_mod_cast hn) hy)
  obtain ⟨A, hA⟩ := scale_length X Y (N * a) (by
    rw [hx', hy']; linear_combination (N : ℚ) ^ 2 * ha)
  obtain ⟨B, hB⟩ := scale_length (N - X) Y (N * b) (by
    rw [Int.cast_sub, hx', hy']; linear_combination (N : ℚ) ^ 2 * hb)
  obtain ⟨C, hC⟩ := scale_length (N - X) (N - Y) (N * c) (by
    rw [Int.cast_sub, Int.cast_sub, hx', hy']; linear_combination (N : ℚ) ^ 2 * hc)
  obtain ⟨D, hD⟩ := scale_length X (N - Y) (N * d) (by
    rw [Int.cast_sub, hx', hy']; linear_combination (N : ℚ) ^ 2 * hd)
  refine ⟨X, Y, A, N - X, Y, B, Y * C, Y * D, hA, hB, ?_, ?_, ?_⟩
  · convert mul_ne_zero hn hY using 1
    ring
  · linear_combination Y ^ 2 * hD
  · linear_combination Y ^ 2 * (hB + hD - hA - hC)

/-- Reflect in the horizontal midline when the first altitude vanishes. -/
lemma recover (x y a b c d : ℚ)
    (ha : x ^ 2 + y ^ 2 = a ^ 2)
    (hb : (1 - x) ^ 2 + y ^ 2 = b ^ 2)
    (hc : (1 - x) ^ 2 + (1 - y) ^ 2 = c ^ 2)
    (hd : x ^ 2 + (1 - y) ^ 2 = d ^ 2) :
    OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H2 := by
  by_cases hy : y = 0
  · exact glue x (1 - y) d c b a (by simp [hy]) hd hc (by simpa using hb) (by simpa using ha)
  · exact glue x y a b c d hy ha hb hc hd

/-- The same residual occurs in all four squared lengths. -/
lemma lengths (p q t : ℚ)
    (h : (4 + (p ^ 2 - q ^ 2) * (1 - t ^ 2)) ^ 2 =
      16 * (1 - p ^ 2) * (q ^ 2 * t ^ 2 - 1)) :
    OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H2 := by
  apply recover ((1 + p * q * t) / 2) ((4 + (p ^ 2 - q ^ 2) * (1 - t ^ 2)) / 8)
    ((q * t + p) / 2) ((q * t - p) / 2) ((p * t - q) / 2) ((p * t + q) / 2)
  all_goals linear_combination h / 64

/-- Complete the square in t², with no square-root choices or divisions. -/
lemma completion (P Q R t : ℚ) :
    let U := P ^ 2 - Q ^ 2
    let B := U ^ 2 - 8 * P ^ 2 * Q ^ 2 + 4 * R ^ 2 * (P ^ 2 + Q ^ 2)
    let D := -16 * (R ^ 2 - P ^ 2) * (R ^ 2 - Q ^ 2) *
      (P ^ 4 - 6 * P ^ 2 * Q ^ 2 + Q ^ 4)
    ((U * t) ^ 2 - B) ^ 2 - D =
      U ^ 2 * ((4 * R ^ 2 + U * (1 - t ^ 2)) ^ 2 -
        16 * (R ^ 2 - P ^ 2) * (Q ^ 2 * t ^ 2 - R ^ 2)) := by
  dsimp only
  ring

lemma decode (P Q R s : ℚ) (hr : R ≠ 0) (hu : P ^ 2 - Q ^ 2 ≠ 0)
    (hs : (s ^ 2 - ((P ^ 2 - Q ^ 2) ^ 2 - 8 * P ^ 2 * Q ^ 2 +
      4 * R ^ 2 * (P ^ 2 + Q ^ 2))) ^ 2 =
      -16 * (R ^ 2 - P ^ 2) * (R ^ 2 - Q ^ 2) *
        (P ^ 4 - 6 * P ^ 2 * Q ^ 2 + Q ^ 4)) :
    OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, (P ^ 2 - Q ^ 2) * t = s :=
    ⟨s / (P ^ 2 - Q ^ 2), mul_div_cancel₀ _ hu⟩
  have eq := completion P Q R t
  dsimp only at eq
  rw [ht, hs, sub_self] at eq
  have h := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero 2 hu))
  apply lengths (P / R) (Q / R) t
  field_simp
  linear_combination h

/-- A rational root of the monic nested equation already gives all the local tests. -/
lemma nested_reduce (B D : ℤ) (r : ℚ) (h : (r ^ 2 - B) ^ 2 = D)
    (l : ℕ) : ∃ s : ZMod l, (s ^ 2 - B) ^ 2 = D := by
  have hi : ∃ z : ℤ, r ^ 2 - B = z := by
    have hd : IsSquare D := Rat.isSquare_intCast_iff.mp ⟨_, by rw [← h, sq (r ^ 2 - B)]⟩
    obtain ⟨z, hz⟩ := IsSquare.exists_sq _ hd
    rw [hz, Int.cast_pow] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
    · exact ⟨z, he⟩
    · exact ⟨-z, by rw [Int.cast_neg, he]⟩
  obtain ⟨z, hz⟩ := hi
  have hs : IsSquare (B + z) := by
    apply Rat.isSquare_intCast_iff.mp
    exact ⟨r, by rw [Int.cast_add, ← sq]; linear_combination -hz⟩
  obtain ⟨s, hs⟩ := IsSquare.exists_sq _ hs
  rw [hz] at h
  have he : (s ^ 2 - B) ^ 2 = D := by
    rw [← hs, add_sub_cancel_left]
    exact_mod_cast h
  exact ⟨s, by exact_mod_cast congrArg (fun v : ℤ => (v : ZMod l)) he⟩

/-- The quartic chart does not discard a point off the horizontal midline.
Flipping the sign of b is allowed since the lengths enter only through squares. -/
lemma chart_aux (x y a b c d : ℚ) (hy : 2 * y ≠ 1) (hp : a - b ≠ 0)
    (ha : x ^ 2 + y ^ 2 = a ^ 2)
    (hb : (1 - x) ^ 2 + y ^ 2 = b ^ 2)
    (hc : (1 - x) ^ 2 + (1 - y) ^ 2 = c ^ 2)
    (hd : x ^ 2 + (1 - y) ^ 2 = d ^ 2) :
    ∃ p q t : ℚ, p ^ 2 - q ^ 2 ≠ 0 ∧
      (4 + (p ^ 2 - q ^ 2) * (1 - t ^ 2)) ^ 2 =
        16 * (1 - p ^ 2) * (q ^ 2 * t ^ 2 - 1) := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, (a - b) * t = d + c :=
    ⟨(d + c) / (a - b), mul_div_cancel₀ _ hp⟩
  have hq : (d - c) * t = a + b := by
    apply mul_left_cancel₀ hp
    linear_combination (d - c) * ht + ha - hb + hc - hd
  have hx : 2 * x = 1 + (a - b) * ((d - c) * t) := by
    linear_combination ha - hb - (a - b) * hq
  have ht' : 8 * y = 4 + ((a - b) ^ 2 - (d - c) ^ 2) * (1 - t ^ 2) := by
    linear_combination 2 * (ha + hb - hc - hd) +
      ((a - b) * t + (d + c)) * ht - ((d - c) * t + (a + b)) * hq
  refine ⟨a - b, d - c, t, ?_, ?_⟩
  · intro he
    rw [he] at ht'
    exact hy (by linarith)
  · rw [← ht', ← mul_pow, hq]
    rw [hq] at hx
    linear_combination 64 * ha - 16 * (2 * x + (1 + (a - b) * (a + b))) * hx

lemma chart (x y a b c d : ℚ)
    (ha : x ^ 2 + y ^ 2 = a ^ 2)
    (hb : (1 - x) ^ 2 + y ^ 2 = b ^ 2)
    (hc : (1 - x) ^ 2 + (1 - y) ^ 2 = c ^ 2)
    (hd : x ^ 2 + (1 - y) ^ 2 = d ^ 2) :
    ∃ p q t : ℚ, p ^ 2 - q ^ 2 ≠ 0 ∧
      (4 + (p ^ 2 - q ^ 2) * (1 - t ^ 2)) ^ 2 =
        16 * (1 - p ^ 2) * (q ^ 2 * t ^ 2 - 1) := by
  have off : 2 * y ≠ 1 ∨ 2 * x ≠ 1 := by
    by_contra! h
    have he : (2 * a) ^ 2 = 2 := by
      linear_combination -4 * ha + (2 * y + 1) * h.1 + (2 * x + 1) * h.2
    have hi : IsSquare (2 : ℤ) := by
      apply Rat.isSquare_intCast_iff.mp
      exact ⟨2 * a, by push_cast; rw [← sq, he]⟩
    obtain ⟨z, hz⟩ := IsSquare.exists_sq _ hi
    have hbound : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith
    obtain ⟨hl, hu⟩ := hbound
    interval_cases z <;> norm_num at hz
  rcases off with hy | hx
  · by_cases hp : a - b = 0
    · apply chart_aux x y a (-b) c d hy _ ha (by simpa using hb) hc hd
      intro he
      have : a = 0 := by linarith
      have : b = 0 := by linarith
      nlinarith [sq_nonneg y, sq_nonneg (x - 1/2)]
    · exact chart_aux x y a b c d hy hp ha hb hc hd
  · by_cases hp : a - d = 0
    · apply chart_aux y x a (-d) c b hx _ (by linarith) (by nlinarith) (by linarith) (by linarith)
      intro he
      have : a = 0 := by linarith
      have : d = 0 := by linarith
      nlinarith [sq_nonneg x, sq_nonneg (y - 1/2)]
    · exact chart_aux y x a d c b hx hp (by linarith) (by linarith) (by linarith) (by linarith)

/-- Necessity of the local tests for a rational four-distance configuration.
In particular clearing denominators does not lose primes dividing the scale. -/
lemma necessary (x y a b c d : ℚ)
    (ha : x ^ 2 + y ^ 2 = a ^ 2)
    (hb : (1 - x) ^ 2 + y ^ 2 = b ^ 2)
    (hc : (1 - x) ^ 2 + (1 - y) ^ 2 = c ^ 2)
    (hd : x ^ 2 + (1 - y) ^ 2 = d ^ 2) :
    ∃ P Q R : ℤ, R ≠ 0 ∧ P ^ 2 - Q ^ 2 ≠ 0 ∧
    let B := (P ^ 2 - Q ^ 2) ^ 2 - 8 * P ^ 2 * Q ^ 2 + 4 * R ^ 2 * (P ^ 2 + Q ^ 2)
    let D := -16 * (R ^ 2 - P ^ 2) * (R ^ 2 - Q ^ 2) *
      (P ^ 4 - 6 * P ^ 2 * Q ^ 2 + Q ^ 4)
    ∀ l : ℕ, l.Prime → ∃ s : ZMod l, (s ^ 2 - B) ^ 2 = D := by
  obtain ⟨p, q, t, hu, ht⟩ := chart x y a b c d ha hb hc hd
  let R : ℤ := p.den * (q.den : ℤ)
  let P : ℤ := p.num * (q.den : ℤ)
  let Q : ℤ := q.num * (p.den : ℤ)
  have hr : R ≠ 0 := mul_ne_zero (by exact_mod_cast p.den_ne_zero)
    (by exact_mod_cast q.den_ne_zero)
  have hp : (P : ℚ) = R * p := by
    dsimp [P, R]
    push_cast
    rw [← p.den_mul_eq_num]
    ring
  have hq : (Q : ℚ) = R * q := by
    dsimp [Q, R]
    push_cast
    rw [← q.den_mul_eq_num]
    ring
  refine ⟨P, Q, R, hr, ?_, ?_⟩
  · have hn : (P : ℚ) ^ 2 - Q ^ 2 ≠ 0 := by
      rw [hp, hq, mul_pow, mul_pow, ← mul_sub]
      exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hr)) hu
    exact_mod_cast hn
  · dsimp only
    intro l _
    apply nested_reduce _ _ (((P : ℚ) ^ 2 - Q ^ 2) * t) _ l
    push_cast
    apply sub_eq_zero.mp
    rw [completion]
    refine mul_eq_zero.mpr (Or.inr ?_)
    rw [hp, hq]
    linear_combination (R : ℚ) ^ 4 * ht

/-- Find one fixed triple passing a finite-field test at every prime. -/
def H1 : Prop :=
  ∃ P Q R : ℤ, R ≠ 0 ∧ P ^ 2 - Q ^ 2 ≠ 0 ∧
    let B := (P ^ 2 - Q ^ 2) ^ 2 - 8 * P ^ 2 * Q ^ 2 + 4 * R ^ 2 * (P ^ 2 + Q ^ 2)
    let D := -16 * (R ^ 2 - P ^ 2) * (R ^ 2 - Q ^ 2) *
      (P ^ 4 - 6 * P ^ 2 * Q ^ 2 + Q ^ 4)
    ∀ l : ℕ, l.Prime → ∃ s : ZMod l, (s ^ 2 - B) ^ 2 = D

/-- Simultaneous quadratic nonresidues, allowing dependent square classes. -/
def H2 : Prop :=
  ∀ a b : ℤ, ¬ IsSquare a → ¬ IsSquare b →
    ∃ l : ℕ, l.Prime ∧ ¬ IsSquare (a : ZMod l) ∧ ¬ IsSquare (b : ZMod l)

theorem main : H1 → H2 → OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H2 := by
  rintro ⟨P, Q, R, hr, hu, h⟩ obstruct
  dsimp only at h
  obtain ⟨s, hs⟩ := nested_lift obstruct _ _ h
  exact decode P Q R s (by exact_mod_cast hr) (by exact_mod_cast hu) (by exact_mod_cast hs)

end OMA.R_RationalDistanceProblem_rational_distance_problem_R1_H2_R1
