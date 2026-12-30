import OMAReductions.R_oeis_a305709_R3

-- Reduction oeis-a305709.R3.H1.R1 of step oeis-a305709.R3.H1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A305709
-- Parent: @Cameron-Lyons, reductions/oeis-a305709.R3.lean

/-!
A square-product witness is determined by its sum L. The gap d and
half-root v are forced, so testing all pairs in an interval of length
4a+2 reduces to testing fewer than 8a+4 sums by integer square roots.
This works for every positive a, without a Pell assumption.

For the transfer, one move with 17 + 12√2 preserves b modulo four.
Three moves give the stride (99 + 70√2)² of R3. We split according to
the half of the new sum interval containing the witness. Both subgoals
involve only natural arithmetic. The converse below uses R3.stepsSuffice
to show that fixing the smaller stride and dropping the conic exclusions
does not strengthen the conjunction.
-/

namespace OMA.R_oeis_a305709_R3_H1_R1
/-- Transfer a hit in the lower half (including the midpoint) of the next sum interval. -/
def H1 : Prop :=
  let hit := fun n L : ℕ =>
    let v := Nat.sqrt (L^2 / 8)
    let d := Nat.sqrt (L^2 - 8*v^2)
    0 < d ∧ L^2 = 8*v^2 + d^2 ∧ 4*n^2 + d < L ∧ L + d < 4*(n+1)^2
  ∃ B : ℕ, ∀ a b : ℕ, B < a → 8*a*(a+1)+1 = b^2 → b%4 = 1 →
    let c := 17*a + 6*b + 8
    ∀ L : ℕ, L ≤ 4*c*(c+1) + 2 → hit c L → ∃ K, hit a K

/-- Transfer a hit in the upper half of the next sum interval. -/
def H2 : Prop :=
  let hit := fun n L : ℕ =>
    let v := Nat.sqrt (L^2 / 8)
    let d := Nat.sqrt (L^2 - 8*v^2)
    0 < d ∧ L^2 = 8*v^2 + d^2 ∧ 4*n^2 + d < L ∧ L + d < 4*(n+1)^2
  ∃ B : ℕ, ∀ a b : ℕ, B < a → 8*a*(a+1)+1 = b^2 → b%4 = 1 →
    let c := 17*a + 6*b + 8
    ∀ L : ℕ, 4*c*(c+1) + 2 < L → hit c L → ∃ K, hit a K

/-- At a fixed sum, the width of the interval forces the square root of
half the product. The next square would increase eight times the square
by 16v+8, strictly more than the largest possible squared gap. -/
lemma forcedRoot {a x y : ℕ} (ha : 0 < a)
    (hx : 2*a^2 < x) (hxy : x < y) (hy : y < 2*(a+1)^2)
    (z : ℕ) (hz : 2*a^2*x*y = z^2) :
    (x+y)^2 = 8 * (Nat.sqrt ((x+y)^2 / 8))^2 + (y-x)^2 := by
  have hd : a^2 ∣ z^2 := ⟨2*x*y, by rw [← hz]; ring⟩
  obtain ⟨w, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hd
  have hw : 2*x*y = w^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a^2 by positivity)
    linear_combination hz
  have we : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ w^2 by rw [← hw]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨v, rfl⟩ := we
  have pv : x*y = 2*v^2 := by nlinarith only [hw]
  have va : a^2 ≤ v := by
    by_contra! h
    have e := Nat.mul_self_lt_mul_self h
    have f := Nat.mul_lt_mul_of_lt_of_lt hx (hx.trans hxy)
    nlinarith only [e, f, pv]
  have gap : y-x ≤ 4*a := by nlinarith [Nat.sub_add_cancel hxy.le]
  have eq : (x+y)^2 = 8*v^2 + (y-x)^2 := by
    zify [hxy.le] at pv ⊢
    linear_combination 4 * pv
  have small : (y-x)^2 < 16*v+8 := by
    nlinarith only [Nat.pow_le_pow_left gap 2, va]
  have root : v = Nat.sqrt ((x+y)^2 / 8) := by
    rw [Nat.eq_sqrt', Nat.le_div_iff_mul_le (by decide : 0 < 8),
      Nat.div_lt_iff_lt_mul (by decide : 0 < 8)]
    constructor <;> nlinarith only [eq, small, Nat.zero_le ((y-x)^2)]
  rw [← root, eq]

/-- Exact one-dimensional test, with no coprimality or parity assumptions. -/
lemma scan_iff (a : ℕ) (ha : 0 < a) :
    (∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2) ↔
    ∃ L : ℕ, let v := Nat.sqrt (L^2 / 8)
             let d := Nat.sqrt (L^2 - 8*v^2)
             0 < d ∧ L^2 = 8*v^2 + d^2 ∧ 4*a^2 + d < L ∧ L + d < 4*(a+1)^2 := by
  constructor
  · rintro ⟨x, y, z, hx, hxy, hy, eq⟩
    have e := forcedRoot ha hx hxy hy z eq
    refine ⟨x+y, ?_⟩
    have sub : (x+y)^2 - 8 * (Nat.sqrt ((x+y)^2 / 8))^2 = (y-x)^2 := by omega
    simp only [sub, Nat.sqrt_eq']
    exact ⟨by omega, e, by omega, by omega⟩
  · rintro ⟨L, h⟩
    let v := Nat.sqrt (L^2 / 8)
    let d := Nat.sqrt (L^2 - 8*v^2)
    change 0 < d ∧ L^2 = 8*v^2 + d^2 ∧ 4*a^2 + d < L ∧ L + d < 4*(a+1)^2 at h
    obtain ⟨hd, eq, lo, hi⟩ := h
    apply OMA.R_oeis_a305709_R3.fromNorm (L := L) (D := d) (W := 2*(v:ℤ))
    · exact_mod_cast hd
    · zify at eq
      linear_combination eq
    · zify at lo
      linarith
    · exact_mod_cast hi

lemma move {a b : ℕ} (e : 8*a*(a+1)+1 = b^2) (hb : b%4 = 1) :
    8*(17*a + 6*b + 8)*(17*a + 6*b + 8 + 1)+1 = (48*a + 17*b + 24)^2 ∧
    (48*a + 17*b + 24)%4 = 1 := by
  constructor
  · linear_combination e
  · omega

lemma three_moves (a b c : ℕ)
    (e : ((⟨99,70⟩ : ℤ√2)^(2*1 : ℕ)*(⟨(b:ℤ),2*(a:ℤ)+1⟩ : ℤ√2)).im = 2*(c:ℤ)+1) :
    let u := 17*a + 6*b + 8
    let v := 48*a + 17*b + 24
    c = 17*(17*u + 6*v + 8) + 6*(48*u + 17*v + 24) + 8 := by
  rw [mul_one, pow_two, Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at e
  norm_num at e
  omega

/-- The parent transfer already implies both short transfers, since its
bounded-gap theorem yields a witness at every sufficiently large boundary. -/
theorem converse (transfer : OMA.R_oeis_a305709_R3.H1) : H1 ∧ H2 := by
  obtain ⟨h, B, hp, ht⟩ := transfer
  have all := OMA.R_oeis_a305709_R3.stepsSuffice hp ht
  constructor <;> refine ⟨B, ?_⟩ <;> intro a b ha e r _ _ _ _ <;>
    exact (scan_iff a (by omega)).mp (all a b ha e r)

/-- All three short moves can be reversed with the same threshold. -/
theorem main : H1 → H2 → OMA.R_oeis_a305709_R3.H1 := by
  rintro ⟨B, lo⟩ ⟨C, hi⟩
  have back (a b : ℕ) (ha : max B C < a) (e : 8*a*(a+1)+1 = b^2) (r : b%4 = 1) :
      let c := 17*a + 6*b + 8
      (∃ x y z : ℕ, 2*c^2 < x ∧ x < y ∧ y < 2*(c+1)^2 ∧ 2*c^2*x*y = z^2) →
        ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2 := by
    intro c h
    obtain ⟨L, hit⟩ := (scan_iff c (by omega)).mp h
    apply (scan_iff a (by omega)).mpr
    rcases le_or_gt L (4*c*(c+1) + 2) with left | right
    · exact lo a b (by omega) e r L left hit
    · exact hi a b (by omega) e r L right hit
  refine ⟨1, max B C, by decide, ?_⟩
  intro a b c ha e r _ step atc
  obtain ⟨e₁, r₁⟩ := move e r
  obtain ⟨e₂, r₂⟩ := move e₁ r₁
  rw [three_moves a b c step] at atc
  exact back a b ha e r (back _ _ (by omega) e₁ r₁ (back _ _ (by omega) e₂ r₂ atc))

end OMA.R_oeis_a305709_R3_H1_R1
