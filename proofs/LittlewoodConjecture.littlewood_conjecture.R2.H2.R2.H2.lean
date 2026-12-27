import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2

-- Proof of step LittlewoodConjecture.littlewood_conjecture.R2.H2.R2.H2
-- Credit: @zebramaster

/-!
Finite transference for linear forms in two real variables

Given `s, t : ℝ`, integers `A, B, C` with `B ≠ 0`, and positive integers `M, T`, set
`a = max 1 |A|`, `b = |B|`, and `L = 2 * M * T * a`. By the pigeonhole principle applied to
`k ∈ {0, ..., L * b}` mapped to the pair consisting of the bin `⌊L * fract (k * T * s)⌋ ∈ Fin L`
and the residue `(k * T * C - A * ⌊k * T * s⌋) mod b ∈ Fin b`, two distinct indices `k₁ < k₂`
collide. Setting `n = (k₂ - k₁) * T` and `p = ⌊k₂ * T * s⌋ - ⌊k₁ * T * s⌋` yields
`|n * s - p| < 1 / L ≤ 1 / 2`, so `p` is the unique nearest integer to `n * s`, and `B` divides
`n * C - A * p`, giving an integer `q` with `B * (n * t - q) = n * (A * s + B * t - C) - A * (n * s - p)`.
The triangle inequality completes the transference estimate.
-/

namespace OMA.Proof_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2_H2

private lemma distToNearestInt_le_abs_sub (x : ℝ) (q : ℤ) :
    distToNearestInt x ≤ |x - q| := by
  unfold distToNearestInt
  have hhalf : |x - round x| ≤ 1 / 2 := abs_sub_round x
  by_cases hq : q = round x
  · rw [hq]
  · have h1 : (1 : ℝ) ≤ |(q : ℝ) - round x| := by
      have hi : (1 : ℤ) ≤ |q - round x| := Int.one_le_abs (sub_ne_zero.mpr hq)
      exact_mod_cast hi
    have htri : |(q : ℝ) - round x| ≤ |x - round x| + |x - q| := by
      have hrew : (q : ℝ) - round x = (x - round x) - (x - q) := by ring
      rw [hrew]
      exact abs_sub _ _
    linarith

private lemma distToNearestInt_eq_abs_sub_of_lt_half {x : ℝ} {p : ℤ}
    (hp : |x - p| < 1 / 2) : distToNearestInt x = |x - p| := by
  unfold distToNearestInt
  have hhalf : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have heq : round x = p := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round x : ℝ) - p| := by
      have hi : (1 : ℤ) ≤ |round x - p| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast hi
    have htri : |(round x : ℝ) - p| ≤ |x - p| + |x - round x| := by
      have hrew : (round x : ℝ) - p = (x - p) - (x - round x) := by ring
      rw [hrew]
      exact abs_sub _ _
    linarith
  rw [heq]

private lemma natAbs_cast_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma transference :
    OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2.H2 := by
  intro s t A B C hB M T hM hT
  let a : ℕ := max 1 A.natAbs
  let b : ℕ := B.natAbs
  let L : ℕ := 2 * M * T * a
  have ha_ge1 : 1 ≤ a := le_max_left 1 A.natAbs
  have hb_pos : 0 < b := Int.natAbs_pos.mpr hB
  have hb_int_pos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb_pos
  have hL_ge2 : 2 ≤ L := by
    have h1 : 1 ≤ M * T * a := Nat.mul_pos (Nat.mul_pos hM hT) (by omega)
    dsimp [L]
    nlinarith
  have hL_pos : 0 < L := by omega
  have ha_cast : (a : ℝ) = max 1 |(A : ℝ)| := by
    simp [a, Nat.cast_max]
  have hb_cast : (b : ℝ) = |(B : ℝ)| := natAbs_cast_eq_abs B
  let f : Fin (L * b + 1) → Fin L × Fin b := fun k =>
    let xk : ℝ := (k.val : ℝ) * (T : ℝ) * s
    let bin : ℕ := Nat.floor ((L : ℝ) * Int.fract xk)
    have hbin : bin < L := by
      apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg xk))).mpr
      exact mul_lt_of_lt_one_right (by exact_mod_cast hL_pos) (Int.fract_lt_one xk)
    let rem : ℤ := ((k.val : ℤ) * (T : ℤ) * C - A * ⌊xk⌋) % (b : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hb_int_pos.ne'
    have hremb : rem < (b : ℤ) := Int.emod_lt_of_pos _ hb_int_pos
    have hrem_lt : rem.toNat < b := by omega
    (⟨bin, hbin⟩, ⟨rem.toNat, hrem_lt⟩)
  have hcard : Fintype.card (Fin L × Fin b) < Fintype.card (Fin (L * b + 1)) := by
    simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨k₁, k₂, hlt, hbin_eq, hrem_eq⟩ :
      ∃ k₁ k₂ : Fin (L * b + 1), k₁.val < k₂.val ∧ (f k₁).1 = (f k₂).1 ∧ (f k₁).2 = (f k₂).2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, congrArg Prod.fst hfeq, congrArg Prod.snd hfeq⟩
    · exact ⟨j, i, h, (congrArg Prod.fst hfeq).symm, (congrArg Prod.snd hfeq).symm⟩
  let d : ℕ := k₂.val - k₁.val
  let n : ℕ := d * T
  have hd_ge1 : 1 ≤ d := by omega
  have hd_le : d ≤ L * b := by omega
  have hn_ge : T ≤ n := by
    calc T = 1 * T := (one_mul T).symm
      _ ≤ d * T := Nat.mul_le_mul_right T hd_ge1
  have hn_le_nat : n ≤ L * b * T := Nat.mul_le_mul_right T hd_le
  have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) * (T : ℝ) ^ 2 * max 1 |(A : ℝ)| * |(B : ℝ)| := by
    have h1 : (n : ℝ) ≤ ((L * b * T : ℕ) : ℝ) := by exact_mod_cast hn_le_nat
    have h2 : ((L * b * T : ℕ) : ℝ) =
        2 * (M : ℝ) * (T : ℝ) ^ 2 * max 1 |(A : ℝ)| * |(B : ℝ)| := by
      simp only [L, Nat.cast_mul, Nat.cast_ofNat, ha_cast, hb_cast]
      ring
    linarith
  let x₁ : ℝ := (k₁.val : ℝ) * (T : ℝ) * s
  let x₂ : ℝ := (k₂.val : ℝ) * (T : ℝ) * s
  let p : ℤ := ⌊x₂⌋ - ⌊x₁⌋
  have hd_cast_real : (d : ℝ) = (k₂.val : ℝ) - (k₁.val : ℝ) := by
    dsimp [d]
    rw [Nat.cast_sub hlt.le]
  have hns : (n : ℝ) * s = x₂ - x₁ := by
    dsimp [n, x₁, x₂]
    rw [Nat.cast_mul, hd_cast_real]
    ring
  have hns_sub_p : (n : ℝ) * s - (p : ℝ) = Int.fract x₂ - Int.fract x₁ := by
    simp only [Int.fract, hns, p, Int.cast_sub]
    ring
  have hfloor_eq : Nat.floor ((L : ℝ) * Int.fract x₁) = Nat.floor ((L : ℝ) * Int.fract x₂) := by
    have hv := congrArg Fin.val hbin_eq
    simpa [f, x₁, x₂] using hv
  let m : ℕ := Nat.floor ((L : ℝ) * Int.fract x₁)
  have hm1_le : (m : ℝ) ≤ (L : ℝ) * Int.fract x₁ :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg x₁))
  have hm1_lt : (L : ℝ) * Int.fract x₁ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm2_le : (m : ℝ) ≤ (L : ℝ) * Int.fract x₂ := by
    rw [show m = Nat.floor ((L : ℝ) * Int.fract x₂) from hfloor_eq]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg x₂))
  have hm2_lt : (L : ℝ) * Int.fract x₂ < (m : ℝ) + 1 := by
    rw [show m = Nat.floor ((L : ℝ) * Int.fract x₂) from hfloor_eq]
    exact Nat.lt_floor_add_one _
  have hL_mul_lt : (L : ℝ) * |(n : ℝ) * s - (p : ℝ)| < 1 := by
    rw [hns_sub_p]
    have hL_pos_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    rw [← abs_of_pos hL_pos_real, ← abs_mul]
    rw [abs_lt]
    constructor <;> linarith
  have hp_lt_half : |(n : ℝ) * s - (p : ℝ)| < 1 / 2 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
    have hnn : 0 ≤ |(n : ℝ) * s - (p : ℝ)| := abs_nonneg _
    nlinarith
  have hdist_s : distToNearestInt ((n : ℝ) * s) = |(n : ℝ) * s - (p : ℝ)| :=
    distToNearestInt_eq_abs_sub_of_lt_half hp_lt_half
  have hfirst : 2 * (M : ℝ) * (T : ℝ) * max 1 |(A : ℝ)| * distToNearestInt ((n : ℝ) * s) ≤ 1 := by
    rw [hdist_s]
    have hL_cast : (L : ℝ) = 2 * (M : ℝ) * (T : ℝ) * max 1 |(A : ℝ)| := by
      simp only [L, Nat.cast_mul, Nat.cast_ofNat, ha_cast]
    rw [← hL_cast]
    exact hL_mul_lt.le
  let r₁ : ℤ := (k₁.val : ℤ) * (T : ℤ) * C - A * ⌊x₁⌋
  let r₂ : ℤ := (k₂.val : ℤ) * (T : ℤ) * C - A * ⌊x₂⌋
  have hrem_toNat : (r₁ % (b : ℤ)).toNat = (r₂ % (b : ℤ)).toNat := by
    have hv := congrArg Fin.val hrem_eq
    simpa [f, r₁, r₂, x₁, x₂] using hv
  have hr1_nn : 0 ≤ r₁ % (b : ℤ) := Int.emod_nonneg _ hb_int_pos.ne'
  have hr2_nn : 0 ≤ r₂ % (b : ℤ) := Int.emod_nonneg _ hb_int_pos.ne'
  have hmod_eq : r₁ % (b : ℤ) = r₂ % (b : ℤ) := by omega
  have hsub_r : r₂ - r₁ = (b : ℤ) * (r₂ / (b : ℤ) - r₁ / (b : ℤ)) := by
    have h1 := Int.emod_add_mul_ediv r₁ (b : ℤ)
    have h2 := Int.emod_add_mul_ediv r₂ (b : ℤ)
    linarith
  have hd_cast_int : (d : ℤ) = (k₂.val : ℤ) - (k₁.val : ℤ) := by
    dsimp [d]
    exact Int.ofNat_sub hlt.le
  have hsub_eq : (n : ℤ) * C - A * p = r₂ - r₁ := by
    dsimp [n, r₁, r₂, p]
    rw [hd_cast_int]
    ring
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (n : ℤ) * C - A * p = B * q := by
    let q₀ : ℤ := r₂ / (b : ℤ) - r₁ / (b : ℤ)
    rcases Int.natAbs_eq B with hBpos | hBneg
    · refine ⟨q₀, ?_⟩
      rw [hsub_eq, hsub_r]
      dsimp [b, q₀]
      rw [← hBpos]
    · refine ⟨-q₀, ?_⟩
      rw [hsub_eq, hsub_r]
      have hB' : -(b : ℤ) = B := hBneg.symm
      calc (b : ℤ) * q₀ = -(b : ℤ) * (-q₀) := by ring
        _ = B * (-q₀) := by rw [hB']
  have hq_real : (n : ℝ) * (C : ℝ) - (A : ℝ) * (p : ℝ) = (B : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have hid : (B : ℝ) * ((n : ℝ) * t - (q : ℝ)) =
      (n : ℝ) * ((A : ℝ) * s + (B : ℝ) * t - (C : ℝ)) -
        (A : ℝ) * ((n : ℝ) * s - (p : ℝ)) := by
    linarith
  have hB_mul : |(B : ℝ)| * |(n : ℝ) * t - (q : ℝ)| ≤
      |(A : ℝ)| * |(n : ℝ) * s - (p : ℝ)| +
        (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| := by
    calc |(B : ℝ)| * |(n : ℝ) * t - (q : ℝ)|
        = |(B : ℝ) * ((n : ℝ) * t - (q : ℝ))| := (abs_mul _ _).symm
      _ = |(n : ℝ) * ((A : ℝ) * s + (B : ℝ) * t - (C : ℝ)) -
            (A : ℝ) * ((n : ℝ) * s - (p : ℝ))| := by rw [hid]
      _ ≤ |(n : ℝ) * ((A : ℝ) * s + (B : ℝ) * t - (C : ℝ))| +
            |(A : ℝ) * ((n : ℝ) * s - (p : ℝ))| := abs_sub _ _
      _ = (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| +
            |(A : ℝ)| * |(n : ℝ) * s - (p : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ = |(A : ℝ)| * |(n : ℝ) * s - (p : ℝ)| +
            (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| := add_comm _ _
  have hsecond : |(B : ℝ)| * distToNearestInt ((n : ℝ) * t) ≤
      max 1 |(A : ℝ)| * distToNearestInt ((n : ℝ) * s) +
        (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| := by
    calc |(B : ℝ)| * distToNearestInt ((n : ℝ) * t)
        ≤ |(B : ℝ)| * |(n : ℝ) * t - (q : ℝ)| :=
          mul_le_mul_of_nonneg_left (distToNearestInt_le_abs_sub _ q) (abs_nonneg _)
      _ ≤ |(A : ℝ)| * |(n : ℝ) * s - (p : ℝ)| +
            (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| := hB_mul
      _ ≤ max 1 |(A : ℝ)| * |(n : ℝ) * s - (p : ℝ)| +
            (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| := by
          gcongr
          exact le_max_right _ _
      _ = max 1 |(A : ℝ)| * distToNearestInt ((n : ℝ) * s) +
            (n : ℝ) * |(A : ℝ) * s + (B : ℝ) * t - (C : ℝ)| := by rw [hdist_s]
  exact ⟨n, hn_ge, hn_le, hfirst, hsecond⟩

end OMA.Proof_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2_H2

theorem OMA.solution :
    OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2.H2 :=
  OMA.Proof_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2_H2.transference
