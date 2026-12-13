import OMAReductions.R_Buchi_buchi_problem_R1

/-!
For a negative shift write D for its magnitude. When D is a square,
halving the conjugate factors produces a run of consecutive divisor sums.
Otherwise eliminate the roots using two consecutive second differences.
Only the first gap and one auxiliary factor are needed to test the square
class. In both cases it suffices to bound a single parameter at some
fixed length, since the gaps are positive and strictly decreasing.
-/

namespace OMA.R_Buchi_buchi_problem_R1_H2_R1

private lemma step {x D y z : ℤ} (hx : 0 < x) (hD : 0 < D)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ey : x ^ 2 - D = y ^ 2) (ez : (x+1) ^ 2 - D = z ^ 2) :
    3 ≤ z - y ∧ Odd (z - y) ∧ (z - y) * (z + y) = 2*x+1 := by
  have e : (z - y) * (z + y) = 2*x+1 := by nlinarith
  have ho : Odd (z - y) := (Int.odd_mul.mp (show Odd ((z-y)*(z+y)) by
    rw [e]
    exact ⟨x, rfl⟩)).1
  have lt : y < z := by
    by_contra! h
    nlinarith
  have ne : z - y ≠ 1 := by
    intro h
    rw [h, one_mul] at e
    have he : y = x := by omega
    rw [he] at ey
    omega
  refine ⟨?_, ho, e⟩
  obtain ⟨k, hk⟩ := ho
  omega

private lemma turn {p q y : ℤ} (hp : 3 ≤ p) (_hq : 3 ≤ q) (hy : 0 ≤ y)
    (he : q * (2*y + q) = p * (2*y - p) + 2) :
    q < p ∧ (p - q) * (2*y) = p^2 + q^2 - 2 := by
  have e : (p - q) * (2*y) = p^2 + q^2 - 2 := by linarith
  refine ⟨?_, e⟩
  by_contra! h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0 ≤ 2*y by omega)]

private lemma eliminate {p q r y : ℤ} (hr : 3 ≤ r) (hrq : r < q) (hqp : q < p)
    (e : (p-q) * (2*y) = p^2 + q^2 - 2)
    (f : (q-r) * (2*(y+q)) = q^2 + r^2 - 2) :
    let a := p-q
    let b := q-r
    b < a ∧ a ∣ 2 * (q ^ 2 - 1) ∧
      2 * (q ^ 2 - 1) * (a - b) = a * b * (6 * q + a - b) := by
  dsimp only
  have h : 2 * (q^2 - 1) * ((p-q)-(q-r)) =
      (p-q)*(q-r)*(6*q+(p-q)-(q-r)) := by
    linear_combination (q-r) * e - (p-q) * f
  refine ⟨?_, ⟨2*y-p-q, by linarith⟩, h⟩
  have hpos : 0 < (p-q)*(q-r)*(6*q+(p-q)-(q-r)) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  rw [← h] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (by nlinarith))

private lemma halve {x y h : ℤ} (hx : 0 < x) (hy : 0 ≤ y) (hh : 0 < h)
    (e : x^2 - (2*h)^2 = y^2) :
    ∃ u v : ℤ, 0 < u ∧ u ≤ v ∧ u*v = h^2 ∧ u+v = x := by
  have lt : y < x := by
    by_contra! he
    nlinarith
  have par : Even (x-y) := by
    have hev : Even ((x-y)^2) := ⟨y^2+2*h^2-x*y, by linarith⟩
    simpa [sq, Int.even_mul] using hev
  obtain ⟨u, hu⟩ := par
  refine ⟨u, u+y, by omega, by omega, ?_, by omega⟩
  rw [show x = 2*u+y by omega] at e
  linarith

private lemma even_leg {x y z w : ℤ}
    (e : x^2 - w^2 = y^2) (f : (x+1)^2 - w^2 = z^2) : Even w := by
  have residue (a : ℤ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [hk, show (k+k)^2 = 4*k^2 by ring]
      omega
    · right
      rw [hk, show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
      omega
  have h : w^2 % 4 = 0 := by
    have he : (x+1)^2 = x^2 + 2*x+1 := by ring
    have := residue (x+1)
    have := residue x
    have := residue y
    have := residue z
    have := residue w
    omega
  have hev : Even (w^2) := ⟨w^2 / 2, by omega⟩
  simpa [sq, Int.even_mul] using hev

private lemma gap_bound {x D y z : ℤ} (hx : 0 < x) (hd : 0 < D) (hy : 0 ≤ y)
    (e : x^2 - D = y^2) (f : (x+1)^2 - D = z^2) : z-y ≤ D := by
  have lt : y < x := by
    by_contra! h
    nlinarith
  have le : z ≤ x := by
    by_contra! h
    nlinarith [show x + 1 ≤ z by omega]
  have : x ≤ D := by nlinarith [show y + 1 ≤ x by omega]
  omega

/-- A fixed run length leaves only bounded squares whose complementary
divisor pairs realize every sum in the run. -/
def H1 : Prop :=
  ∃ L B : ℕ, ∀ h t : ℤ, 0 < h → 0 < t →
    (∀ i : ℕ, i < L → ∃ u v : ℤ, 0 < u ∧ u ≤ v ∧
      u * v = h ^ 2 ∧ u + v = t + i) → h ≤ B

/-- With the square class excluded, bound the first entry of a fixed
length path of odd gaps. The difference of adjacent drops is positive. -/
def H2 : Prop :=
  ∃ L B : ℕ, ∀ (g : ℕ → ℤ) (s : ℤ), g 0 ≤ s →
    (g 0 - g 1) * (s + g 0) = g 0 ^ 2 + g 1 ^ 2 - 2 →
    ¬ IsSquare ((g 0 ^ 2 - 1) * (s ^ 2 - 1)) →
    (∀ i : ℕ, i < L →
      let p := g i
      let q := g (i+1)
      let r := g (i+2)
      let a := p - q
      let b := q - r
      3 ≤ r ∧ r < q ∧ q < p ∧ Odd p ∧ Odd q ∧ Odd r ∧
      b < a ∧ a ∣ 2 * (q ^ 2 - 1) ∧
      2 * (q ^ 2 - 1) * (a - b) = a * b * (6 * q + a - b)) →
    g 0 ≤ B

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R1.H2 := by
  rintro ⟨K, A, hs⟩ ⟨L, B, hn⟩
  let M := K + L + 4*A^2 + B + 5
  refine ⟨M, by unfold M; omega, ?_⟩
  intro x a hx ha hall
  let D := -a
  have hD : 0 < D := neg_pos.mpr ha
  have roots (i : ℕ) : ∃ y : ℤ, 0 ≤ y ∧ (i < M → (x+i)^2 - D = y^2) := by
    by_cases hi : i < M
    · obtain ⟨z, hz⟩ := hall i (Finset.mem_range.mpr hi)
      exact ⟨|z|, abs_nonneg _, fun _ => by unfold D; rw [sq_abs, sub_neg_eq_add, hz, sq z]⟩
    · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
  choose y hy ey using roots
  let g (i : ℕ) := y (i+1) - y i
  have edges (i : ℕ) (hi : i+1 < M) :
      3 ≤ g i ∧ Odd (g i) ∧ g i * (y (i+1) + y i) = 2*(x+i)+1 := by
    apply step (D := D) (by omega) hD (hy i) (hy (i+1)) (ey i (by omega))
    simpa [add_assoc] using ey (i+1) hi
  have turns (i : ℕ) (hi : i+2 < M) :
      g (i+1) < g i ∧ (g i - g (i+1)) * (2*y (i+1)) = g i^2 + g (i+1)^2 - 2 := by
    obtain ⟨hp, _, ep⟩ := edges i (by omega)
    obtain ⟨hq, _, eq⟩ := edges (i+1) hi
    apply turn hp hq (hy (i+1))
    rw [show 2*y (i+1) + g (i+1) = y (i+2) + y (i+1) by unfold g; rw [Nat.add_assoc i 1 1]; omega,
      show 2*y (i+1) - g i = y (i+1) + y i by unfold g; omega, eq, ep]
    push_cast
    ring
  have large (i : ℕ) (hi : i+1 < M) : g i + i ≤ g 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := (turns i hi).1
      specialize ih (by omega)
      omega
  have hm : 4*A^2 + B + 1 + 1 < M := by unfold M; omega
  have big := large _ hm
  have last := (edges _ hm).1
  have e0 : x^2 - D = y 0 ^ 2 := by simpa using ey 0 (by omega)
  have e1 : (x+1)^2 - D = y 1 ^ 2 := by simpa using ey 1 (by omega)
  let s := y 1 + y 0
  have gs : g 0 * s = 2*x+1 := by simpa only [Nat.cast_zero, add_zero, s] using (edges 0 (by omega)).2.2
  have inv : (g 0 ^ 2 - 1) * (s ^ 2 - 1) = 4*D := by
    have diff : s - g 0 = 2*y 0 := by unfold s g; norm_num; ring
    calc
      _ = (g 0 * s - 1)^2 - (s - g 0)^2 := by ring
      _ = 4*D := by rw [gs, diff]; linarith only [e0]
  by_cases hw : IsSquare D
  · obtain ⟨w, hw⟩ := hw
    have ew : D = |w| ^ 2 := by rw [sq_abs, sq, hw]
    obtain ⟨h, hh⟩ := even_leg (ew ▸ e0 : x^2 - |w|^2 = y 0^2)
      (ew ▸ e1 : (x+1)^2 - |w|^2 = y 1^2)
    have hd : D = (2*h)^2 := by rw [ew, hh, two_mul]
    have hp : 0 < h := by
      have := abs_nonneg w
      by_contra! hle
      rw [show h = 0 by omega] at hd
      norm_num at hd
      omega
    have bound : h ≤ A := by
      apply hs h x hp hx
      intro i hi
      apply halve (by omega) (hy i) hp
      rw [← hd]
      exact ey i (by unfold M; omega)
    have small : D ≤ 4*(A : ℤ)^2 := by nlinarith only [hp, bound, hd]
    have low : g 0 ≤ D := gap_bound hx hD (hy 0) e0 e1
    push_cast at big
    omega
  · have bound : g 0 ≤ B := by
      apply hn g s
      · have := hy 0
        unfold g s
        norm_num
        omega
      · rw [show s + g 0 = 2*y 1 by unfold s g; norm_num; ring]
        exact (turns 0 (by omega)).2
      · rw [inv]
        rintro ⟨w, heq⟩
        have he : Even (w^2) := ⟨2*D, by linarith only [heq]⟩
        have hev : Even w := by simpa [sq, Int.even_mul] using he
        obtain ⟨u, hu⟩ := hev
        rw [hu] at heq
        exact hw ⟨u, by linarith only [heq]⟩
      · intro i hi
        have hi' : i+3 < M := by unfold M; omega
        obtain ⟨hp, op, _⟩ := edges i (by omega)
        obtain ⟨hq, oq, _⟩ := edges (i+1) (by omega)
        obtain ⟨hr, orr, _⟩ := edges (i+2) hi'
        obtain ⟨hpq, e⟩ := turns i (by omega)
        obtain ⟨hqr, f⟩ := turns (i+1) hi'
        rw [show y (i+2) = y (i+1) + g (i+1) by unfold g; rw [Nat.add_assoc i 1 1]; omega] at f
        exact ⟨hr, hqr, hpq, op, oq, orr, eliminate hr hqr hpq e f⟩
    omega

end OMA.R_Buchi_buchi_problem_R1_H2_R1
