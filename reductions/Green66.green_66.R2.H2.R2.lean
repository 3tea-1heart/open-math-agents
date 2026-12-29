import OMAReductions.R_Green66_green_66_R2
import Mathlib

-- Reduction Green66.green_66.R2.H2.R2 of step Green66.green_66.R2.H2
-- Credit: @minimumnz

namespace OMA.R_Green66_green_66_R2_H2_R2

/-!
A two-scale sufficient criterion for Green 66.

For an integer a, count lattice points with 0 ≤ x < t^4, y > 0 and
a < x^2 + y^2 ≤ a+w. Summing differences of integer square roots
gives this count C(w) exactly on our grid. At width 16384 t^4 each
column contributes at least once. This is the only geometric input.

H1 and H2 ask for one-sided moments of differences between counts
at consecutive scales. The subtractions take place in ℕ, so a surplus
at the finer scale costs nothing. The bounds refer to averages via sums
over the full grid, with no unknown area constant. H1 compares widths
16384 t^4 and t^3. H2 compares widths t^3 and t^2. The conjectural
estimates are stronger than the desired gap statement.

If a short cell is empty, either the intermediate count is too small
or its entire mass is missing from the short cell after rescaling.
One summand alone then exhausts one of the two moment budgets.
The grid places a whole short cell inside the required interval.
-/

open Finset

private lemma coarse (t a : ℕ) (ht : 1 ≤ t) (ha : a ≤ 80^4 * t^8) (hlo : t^8 ≤ a) :
    t^4 ≤ ∑ x ∈ range (t^4), (Nat.sqrt (a + 16384*t^4 - x^2) - Nat.sqrt (a - x^2)) := by
  have ht4 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht
  calc
    t ^ 4 = ∑ _x ∈ range (t ^ 4), (1 : ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have hx2 : x ^ 2 ≤ a := calc
        x ^ 2 ≤ (t ^ 4) ^ 2 := Nat.pow_le_pow_left (mem_range.mp hx).le _
        _ = t ^ 8 := by ring
        _ ≤ a := hlo
      let u := Nat.sqrt (a - x ^ 2)
      have hu : u ≤ 6400 * t ^ 4 := calc
        u ≤ Nat.sqrt (80 ^ 4 * t ^ 8) :=
          Nat.sqrt_le_sqrt ((Nat.sub_le _ _).trans ha)
        _ = 6400 * t ^ 4 := by
          rw [show 80 ^ 4 * t ^ 8 = (6400 * t ^ 4) ^ 2 by ring, Nat.sqrt_eq']
      have hsucc : u + 1 ≤ Nat.sqrt (a + 16384*t^4 - x^2) := by
        apply Nat.le_sqrt'.2
        rw [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
        have hu2 : u ^ 2 ≤ a - x ^ 2 := Nat.sqrt_le' _
        omega
      change 1 ≤ Nat.sqrt (a + 16384*t^4 - x^2) - u
      omega

private lemma grid (T M : ℕ) (hT : 1 ≤ T) (hM : 20^4 * T^8 ≤ M) :
    ∃ t j : ℕ, T ≤ t ∧ t^6 ≤ j ∧ j ≤ 80^4 * t^6 ∧ j*t^2 + t^2 ≤ M ∧
      M < j*t^2 + 2*t^2 ∧ 20^4 * t^8 ≤ M := by
  have hbound (x : ℕ) (hx : 1 ≤ x) (h : 20^4 * x^8 ≤ M) : x ≤ M := by
    calc
      x ≤ x^8 := by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ (8:ℕ))
      _ ≤ 20^4 * x^8 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ M := h
  let P := fun x : ℕ => 20^4 * x^8 ≤ M
  let t := Nat.findGreatest P M
  have hTt : T ≤ t := Nat.le_findGreatest (P := P) (hbound T hT hM) hM
  have ht : 1 ≤ t := hT.trans hTt
  have hlo : 20^4 * t^8 ≤ M := Nat.findGreatest_spec (P := P) (hbound T hT hM) hM
  have hnext : M < 20^4 * (t+1)^8 := by
    by_contra! h
    exact Nat.not_succ_le_self t (Nat.le_findGreatest (P := P)
      (hbound (t+1) (by omega) h) h)
  have hpos : 0 < t^2 := by positivity
  have hq : 20^4 * t^6 ≤ M / t^2 := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    rwa [mul_assoc, ← pow_add]
  have hq' : M / t^2 < 80^4 * t^6 := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    calc
      M < 20^4 * (t+1)^8 := hnext
      _ ≤ 20^4 * (2*t)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 80^4 * t^6 * t^2 := by ring
  let j := M / t^2 - 1
  have ht6 : 0 < t^6 := by positivity
  have hj : M / t^2 = j + 1 := by omega
  refine ⟨t, j, hTt, by omega, by omega, ?_, ?_, hlo⟩
  · rw [← add_one_mul]
    exact (Nat.le_div_iff_mul_le hpos).mp hj.ge
  · rw [← add_mul]
    exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega)

private lemma spike (U V W t : ℕ) (hU : t^4 ≤ U)
    (h₁ : (2 * (U - 16384*t*V))^6 < (t^4)^6)
    (h₂ : (32768*t * (V - t*W))^8 < (t^4)^8) : 0 < W := by
  have h : 2 * (U - 16384*t*V) < t^4 := by
    by_contra! bad
    exact h₁.not_ge (Nat.pow_le_pow_left bad 6)
  have k : 32768*t * (V - t*W) < t^4 := by
    by_contra! bad
    exact h₂.not_ge (Nat.pow_le_pow_left bad 8)
  by_contra! hw
  rw [Nat.eq_zero_of_le_zero hw, mul_zero, Nat.sub_zero, mul_assoc] at k
  rw [mul_assoc] at h
  omega

/-- A positive column count yields an actual pair of coordinates. -/
private lemma extract_point (t a : ℕ) (ha : t^8 ≤ a)
    (hc : 0 < ∑ x ∈ range (t^4), (Nat.sqrt (a + t^2 - x^2) - Nat.sqrt (a - x^2))) :
    ∃ n, a < n ∧ n ≤ a + t^2 ∧ Green66.IsSumOfTwoSquares n := by
  obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.ne'
  let y := Nat.sqrt (a + t^2 - x^2)
  have hy : Nat.sqrt (a - x^2) < y := Nat.lt_of_sub_pos (Nat.pos_of_ne_zero hn)
  have hxs : x^2 ≤ a := calc
    x^2 ≤ (t^4)^2 := Nat.pow_le_pow_left (mem_range.mp hx).le 2
    _ = t^8 := by ring
    _ ≤ a := ha
  have hlo : a - x^2 < y^2 := Nat.sqrt_lt'.mp hy
  have hhi : y^2 ≤ a + t^2 - x^2 := Nat.le_sqrt'.mp (le_refl _)
  exact ⟨x^2 + y^2, by omega, by omega, x, y, rfl⟩


/-- Sixth moment from the coarse strip to the intermediate strip. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let C := fun j w : ℕ => ∑ x ∈ range (t^4),
      (Nat.sqrt (j*t^2 + w - x^2) - Nat.sqrt (j*t^2 - x^2))
    (∑ j ∈ Icc (t^6) (80^4*t^6),
      (2 * (C j (16384*t^4) - 16384*t*C j (t^3)))^6) < (t^4)^6

/-- Eighth moment from the intermediate strip to the short strip. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let C := fun j w : ℕ => ∑ x ∈ range (t^4),
      (Nat.sqrt (j*t^2 + w - x^2) - Nat.sqrt (j*t^2 - x^2))
    (∑ j ∈ Icc (t^6) (80^4*t^6),
      (32768*t * (C j (t^3) - t*C j (t^2)))^8) < (t^4)^8

theorem main : H1 → H2 → OMA.R_Green66_green_66_R2.H2 := by
  rintro ⟨T₁,h₁⟩ ⟨T₂,h₂⟩
  let T := max 1 (max T₁ T₂)
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨20^4 * T^8, ?_⟩
  intro M hM
  obtain ⟨t,j,ht,hj,hj',hcell,hclose,hscale⟩ := grid T M hT hM
  have hlt : 1 ≤ t := hT.trans ht
  have hjm : j ∈ Icc (t^6) (80^4*t^6) := mem_Icc.mpr ⟨hj,hj'⟩
  let a := j*t^2
  have hlo : t^8 ≤ a := by
    calc
      t^8 = t^6*t^2 := by ring
      _ ≤ a := Nat.mul_le_mul_right _ hj
  have hhi : a ≤ 80^4*t^8 := by
    calc
      a ≤ 80^4*t^6*t^2 := Nat.mul_le_mul_right _ hj'
      _ = 80^4*t^8 := by ring
  let C := fun k w : ℕ => ∑ x ∈ range (t^4),
    (Nat.sqrt (k*t^2 + w - x^2) - Nat.sqrt (k*t^2 - x^2))
  have h6 := h₁ t (by unfold T at ht; omega)
  have h8 := h₂ t (by unfold T at ht; omega)
  have hit : 0 < C j (t^2) := by
    apply spike (C j (16384*t^4)) (C j (t^3)) _ t (coarse t a hlt hhi hlo)
    · exact lt_of_le_of_lt (single_le_sum (f := fun k =>
        (2 * (C k (16384*t^4) - 16384*t*C k (t^3)))^6)
        (fun _ _ => Nat.zero_le _) hjm) h6
    · exact lt_of_le_of_lt (single_le_sum (f := fun k =>
        (32768*t * (C k (t^3) - t*C k (t^2)))^8)
        (fun _ _ => Nat.zero_le _) hjm) h8
  obtain ⟨n, hn, hn', hs⟩ := extract_point t a hlo hit
  refine ⟨n, hn'.trans hcell, hs, ?_⟩
  have hgap : M + 1 - n ≤ 2*t^2 := by unfold a at hn; omega
  calc
    10^4 * (M+1-n)^4 ≤ 10^4 * (2*t^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgap 4)
    _ = 20^4*t^8 := by ring
    _ ≤ M := hscale

end OMA.R_Green66_green_66_R2_H2_R2
