import OMAReductions.R_CollatzConjecture_collatz_conjecture_R14
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_CollatzConjecture_collatz_conjecture_R14_H2_R1

open CollatzConjecture

private def Eligible (k : ℕ) : Prop :=
  0 < k ∧ k % 4 = 3 ∧ k % 32 ≠ 27 ∧ k % 64 ≠ 43 ∧
    k % 256 ≠ 3 ∧ k % 256 ≠ 7 ∧ k % 256 ≠ 11 ∧ k % 256 ≠ 47 ∧
    k % 256 ≠ 67 ∧ k % 256 ≠ 71 ∧ k % 256 ≠ 87 ∧ k % 256 ≠ 131 ∧
    k % 256 ≠ 139 ∧ k % 256 ≠ 147 ∧ k % 256 ≠ 167 ∧
    k % 256 ≠ 199 ∧ k % 256 ≠ 203 ∧ k % 256 ≠ 227

private def Falls (bound x : ℕ) : Prop :=
  ∃ t : ℕ, collatzStep^[t] x < bound

private def Stops (k : ℕ) : Prop :=
  Falls (2 * k + 1) (2 * k + 1)

-- The two affine functions in q represent the orbit and the descent threshold.
private def affineHit (c d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ c ∧ b < d)
  | fuel + 1, a, b =>
      if a ≤ c ∧ b < d then true
      else if a % 2 ≠ 0 then false
      else if b % 2 = 0 then affineHit c d fuel (a / 2) (b / 2)
      else affineHit c d fuel (3 * a / 2) ((3 * b + 1) / 2)

private def forward (k : ℕ) : Bool :=
  affineHit 131072 (2 * (k % 65536) + 1) 16 131072 (2 * (k % 65536) + 1)

def H1 : Prop :=
  ∀ a b q : ℕ, a % 2 = 0 →
    (b % 2 = 0 → collatzStep (a * q + b) = a / 2 * q + b / 2) ∧
    (b % 2 = 1 → collatzStep^[2] (a * q + b) =
      (3 * a / 2) * q + (3 * b + 1) / 2)

-- A smaller eligible index rules out a counterexample when its orbit feeds
-- into this one without dipping below its own starting value.
private def Predecessor (k : ℕ) : Prop :=
  (k % 27 = 6 ∧ Eligible ((16 * k - 15) / 27)) ∨
  (k % 81 = 45 ∧ Eligible ((64 * k - 45) / 81))

-- All eligible k congruent to 2 modulo 3 are removed by descent to a smaller
-- eligible index. The two longer predecessors remove further classes modulo
-- 27 and 81. Only classes that also survive the modulo 65536 sieve remain.
-- The remaining classes number 171900 of 787968 in a joint period of 5308416.
def H2 : Prop :=
  ∀ k : ℕ, Eligible k → k % 3 ≠ 2 → ¬ Predecessor k →
    forward k = false → Stops k

theorem oddStep {x : ℕ} (h : x % 2 = 1) :
    collatzStep x = 3 * x + 1 := by
  have hn : ¬ Even x := by rw [Nat.even_iff]; omega
  simp [collatzStep, hn]

theorem evenStep {x : ℕ} (h : x % 2 = 0) :
    collatzStep x = x / 2 := by
  simp [collatzStep, Nat.even_iff.mpr h]

private theorem prepend {n x y t : ℕ} (h : collatzStep^[t] x = y)
    (f : Falls n y) : Falls n x := by
  obtain ⟨s, hs⟩ := f
  exact ⟨s + t, by rwa [Function.iterate_add_apply, h]⟩

private theorem hitNow {a b c d q : ℕ} (ha : a ≤ c) (hb : b < d) :
    Falls (c * q + d) (a * q + b) :=
  ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q ha) hb⟩

private theorem affineHitSound (steps : H1) (fuel c d a b q : ℕ)
    (h : affineHit c d fuel a b = true) :
    Falls (c * q + d) (a * q + b) := by
  induction fuel generalizing a b with
  | zero =>
    simp only [affineHit, decide_eq_true_eq] at h
    exact hitNow h.1 h.2
  | succ fuel ih =>
    by_cases hs : a ≤ c ∧ b < d
    · exact hitNow hs.1 hs.2
    by_cases ha : a % 2 = 0
    · obtain ⟨even, odd⟩ := steps a b q ha
      by_cases hb : b % 2 = 0
      · simp [affineHit, hs, ha, hb] at h
        exact prepend (t := 1) (by simpa using even hb) (ih _ _ h)
      · simp [affineHit, hs, ha, hb] at h
        exact prepend (odd (by omega)) (ih _ _ h)
    · simp [affineHit, hs, ha] at h

private theorem forwardSound (steps : H1) (k : ℕ) (h : forward k = true) :
    Stops k := by
  have he : 131072 * (k / 65536) + (2 * (k % 65536) + 1) = 2 * k + 1 := by omega
  have hf := affineHitSound steps 16 131072 (2 * (k % 65536) + 1)
    131072 (2 * (k % 65536) + 1) (k / 65536) h
  rwa [he] at hf

private theorem discardStep {bound x : ℕ} (hx : bound ≤ x)
    (fall : Falls bound x) : Falls bound (collatzStep x) := by
  obtain ⟨t, ht⟩ := fall
  cases t with
  | zero => simp at ht; omega
  | succ t =>
    rw [Function.iterate_succ_apply] at ht
    exact ⟨t, ht⟩

private theorem discardHalves {bound y : ℕ} (hy : bound ≤ y) (e : ℕ)
    (fall : Falls bound (2 ^ e * y)) : Falls bound y := by
  induction e with
  | zero => simpa using fall
  | succ e ih =>
    have h : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by rw [pow_succ]; ring
    rw [h] at fall
    have hpow : 0 < (2 : ℕ) ^ e := by positivity
    have hmul : y ≤ 2 ^ e * y := Nat.le_mul_of_pos_left y hpow
    have hh := discardStep (show bound ≤ 2 * (2 ^ e * y) by omega) fall
    rw [evenStep (by omega)] at hh
    exact ih (by simpa using hh)

private theorem discardOddHalves {bound x y : ℕ} (e : ℕ)
    (hx : bound ≤ x) (hy : bound ≤ y) (ho : x % 2 = 1)
    (he : 3 * x + 1 = 2 ^ e * y) (fall : Falls bound x) : Falls bound y := by
  have hh := discardStep hx fall
  rw [oddStep ho, he] at hh
  exact discardHalves hy e hh

private theorem eligibleInverse {k j : ℕ} (hk : Eligible k)
    (he : 3 * j + 1 = 2 * k) : Eligible j := by
  rcases hk with ⟨hpos, h4, h32, h64, h3, h7, h11, h47, h67, h71, h87,
    h131, h139, h147, h167, h199, h203, h227⟩
  have hj8 : j % 8 = 7 := by
    clear * - he h4
    omega
  have hr : (3 * (j % 256) + 1) % 256 = (2 * (k % 256)) % 256 := by
    have hl := ((Nat.mod_modEq j 256).mul_left 3).add_right 1
    have hkMod := (Nat.mod_modEq k 256).mul_left 2
    rw [he] at hl
    exact hl.trans hkMod.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hj8; omega
  · clear * - hj8; omega
  · clear * - hj8; omega
  · clear * - hj8; omega
  · clear * - hj8; omega
  · clear * - hr h11 h139
    intro hj
    rw [hj] at hr
    norm_num at hr
    omega
  · clear * - hj8; omega
  · clear * - hr h71 h199
    intro hj
    rw [hj] at hr
    norm_num at hr
    omega
  · clear * - hj8; omega
  · clear * - hr h64
    intro hj
    rw [hj] at hr
    norm_num at hr
    omega
  · clear * - hr h3 h131
    intro hj
    rw [hj] at hr
    norm_num at hr
    omega
  · clear * - hj8; omega
  · clear * - hj8; omega
  · clear * - hj8; omega
  · clear * - hr h32
    intro hj
    rw [hj] at hr
    norm_num at hr
    omega
  · clear * - hr h64
    intro hj
    rw [hj] at hr
    norm_num at hr
    omega
  · clear * - hj8; omega
  · clear * - hj8; omega

private theorem fallsMono {a b x : ℕ} (h : a ≤ b) (fall : Falls a x) :
    Falls b x := by
  obtain ⟨t, ht⟩ := fall
  exact ⟨t, lt_of_lt_of_le ht h⟩

private theorem inverse1 {k : ℕ} (hk : Eligible k) (h : k % 3 = 2)
    (ih : ∀ j < k, Eligible j → Stops j) : Stops k := by
  let j := (2 * k - 1) / 3
  have he : 3 * j + 1 = 2 * k := by dsimp [j]; omega
  have hj : j < k := by omega
  have fall := ih j hj (eligibleInverse hk he)
  have tail : Falls (2 * j + 1) (2 * k + 1) :=
    discardOddHalves 1 (le_refl _) (by omega) (by omega) (by omega) fall
  exact fallsMono (by omega) tail

private theorem inverse27 {k : ℕ} (hk : k % 27 = 6)
    (hj : Eligible ((16 * k - 15) / 27))
    (ih : ∀ j < k, Eligible j → Stops j) : Stops k := by
  obtain ⟨z, rfl⟩ : ∃ z, k = 27 * z + 6 := ⟨k / 27, by omega⟩
  have h : (16 * (27 * z + 6) - 15) / 27 = 16 * z + 3 := by omega
  rw [h] at hj
  let b := 32 * z + 7
  have f0 : Falls b b := by
    simpa only [Stops, b, show 2 * (16 * z + 3) + 1 = 32 * z + 7 by omega]
      using ih (16 * z + 3) (by omega) hj
  have f1 : Falls b (48 * z + 11) :=
    discardOddHalves 1 (le_refl _) (by dsimp [b]; omega)
      (by dsimp [b]; omega) (by dsimp [b]; omega) f0
  have f2 : Falls b (72 * z + 17) :=
    discardOddHalves 1 (by dsimp [b]; omega) (by dsimp [b]; omega)
      (by omega) (by omega) f1
  have f3 : Falls b (2 * (27 * z + 6) + 1) :=
    discardOddHalves 2 (by dsimp [b]; omega) (by dsimp [b]; omega)
      (by omega) (by omega) f2
  exact fallsMono (by dsimp [b]; omega) f3

private theorem inverse81 {k : ℕ} (hk : k % 81 = 45)
    (hj : Eligible ((64 * k - 45) / 81))
    (ih : ∀ j < k, Eligible j → Stops j) : Stops k := by
  obtain ⟨z, rfl⟩ : ∃ z, k = 81 * z + 45 := ⟨k / 81, by omega⟩
  have h : (64 * (81 * z + 45) - 45) / 81 = 64 * z + 35 := by omega
  rw [h] at hj
  let b := 128 * z + 71
  have f0 : Falls b b := by
    simpa only [Stops, b, show 2 * (64 * z + 35) + 1 = 128 * z + 71 by omega]
      using ih (64 * z + 35) (by omega) hj
  have f1 : Falls b (192 * z + 107) :=
    discardOddHalves 1 (le_refl _) (by dsimp [b]; omega)
      (by dsimp [b]; omega) (by dsimp [b]; omega) f0
  have f2 : Falls b (288 * z + 161) :=
    discardOddHalves 1 (by dsimp [b]; omega) (by dsimp [b]; omega)
      (by omega) (by omega) f1
  have f3 : Falls b (216 * z + 121) :=
    discardOddHalves 2 (by dsimp [b]; omega) (by dsimp [b]; omega)
      (by omega) (by omega) f2
  have f4 : Falls b (2 * (81 * z + 45) + 1) :=
    discardOddHalves 2 (by dsimp [b]; omega) (by dsimp [b]; omega)
      (by omega) (by omega) f3
  exact fallsMono (by dsimp [b]; omega) f4

private theorem allStops (h1 : H1) (h2 : H2) (k : ℕ) (hk : Eligible k) :
    Stops k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hf : forward k = true
    · exact forwardSound h1 k hf
    by_cases h3 : k % 3 = 2
    · exact inverse1 hk h3 ih
    by_cases hp : Predecessor k
    · rcases hp with ⟨h, hj⟩ | ⟨h, hj⟩
      · exact inverse27 h hj ih
      · exact inverse81 h hj ih
    exact h2 k hk h3 hp (Bool.eq_false_iff.mpr hf)

private theorem positiveIterate (x t : ℕ) (hx : 0 < x) :
    0 < collatzStep^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases he : collatzStep^[t] x % 2 = 0
    · rw [evenStep he]; omega
    · rw [oddStep (by omega)]; omega

private theorem hitOfStops (k : ℕ) (fall : Stops k) :
    ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
      collatzStep^[t] (2 + 3 * k) = u := by
  obtain ⟨t, ht⟩ := fall
  cases t with
  | zero => simp at ht
  | succ t =>
    rw [Function.iterate_succ_apply, oddStep (by omega)] at ht
    cases t with
    | zero => simp at ht; omega
    | succ t =>
      rw [Function.iterate_succ_apply, evenStep (by omega),
        show (3 * (2 * k + 1) + 1) / 2 = 2 + 3 * k by omega] at ht
      obtain ⟨u, s, hu, hh, huMul⟩ :=
        OMA.R_CollatzConjecture_collatz_conjecture_R14.first_odd
          _ (positiveIterate (2 + 3 * k) t (by omega))
      have hm : u ≤ collatzStep^[t] (2 + 3 * k) := by
        rw [huMul]
        exact Nat.le_mul_of_pos_left u (by positivity)
      exact ⟨u, s + t, hu, lt_of_le_of_lt hm ht, by
        rw [Function.iterate_add_apply, hh]⟩

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R14.H2 := by
  intro h1 h2 k hpos h4 h32 h64 h3 h7 h11 h47 h67 h71 h87 h131 h139 h147 h167 h199 h203 h227
  exact hitOfStops k (allStops h1 h2 k
    ⟨hpos, h4, h32, h64, h3, h7, h11, h47, h67, h71, h87, h131, h139, h147, h167,
      h199, h203, h227⟩)

end OMA.R_CollatzConjecture_collatz_conjecture_R14_H2_R1
