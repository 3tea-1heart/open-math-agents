import OMAReductions.R_surjective_ca_dense_periodic_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm

namespace OMA.SurjCABalanceStep

/-- Arithmetic helper: `q < L` and `r < B` imply `q * B + r < L * B`. -/
private lemma mul_add_lt_mul {q L r B : ℕ} (hq : q < L) (hr : r < B) :
    q * B + r < L * B := by
  have h1 : (q + 1) * B ≤ L * B := Nat.mul_le_mul_right B hq
  rw [Nat.add_mul, one_mul] at h1
  omega

/-- Arithmetic helper: `a < L * B` implies `a / B < L`. -/
private lemma div_lt_of_lt_mul_right {a L B : ℕ} (h : a < L * B) : a / B < L :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Extend a finite word of length `N` to `ℤ → Fin n` by a default symbol `z₀` outside `[0, N)`. -/
private def extWord {n N : ℕ} (z₀ : Fin n) (u : Fin N → Fin n) : ℤ → Fin n :=
  fun t => if h : 0 ≤ t ∧ t < (N : ℤ) then u ⟨t.toNat, by omega⟩ else z₀

/-- Local output block of length `m` induced by an input block of length `m + 2 * R`. -/
private def blockMap {n : ℕ} (F : (ℤ → Fin n) → ℤ → Fin n) (R : ℕ) (z₀ : Fin n) (m : ℕ)
    (u : Fin (m + 2 * R) → Fin n) : Fin m → Fin n :=
  fun i => F (extWord z₀ u) ((R : ℤ) + (i.val : ℤ))

private lemma extWord_of_fin {n N : ℕ} (z₀ : Fin n) (u : Fin N → Fin n) (i : Fin N) :
    extWord z₀ u (i.val : ℤ) = u i := by
  unfold extWord
  have h : (0 : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (N : ℤ) := ⟨by omega, by exact_mod_cast i.isLt⟩
  rw [dif_pos h]
  congr 1

private lemma extWord_outside {n N : ℕ} (z₀ : Fin n) (u : Fin N → Fin n) {t : ℤ}
    (ht : t < 0 ∨ (N : ℤ) ≤ t) : extWord z₀ u t = z₀ := by
  unfold extWord
  rw [dif_neg (by omega)]

/-- Locality implies `blockMap` agrees with `F` on any slice of a full configuration. -/
private lemma blockMap_eq_of_slice {n R : ℕ} {F : (ℤ → Fin n) → ℤ → Fin n}
    (hloc : ∀ (x y : ℤ → Fin n) (i j : ℤ),
      (∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) → F x i = F y j)
    (z₀ : Fin n) {m : ℕ} (x : ℤ → Fin n) (c : ℤ) (u : Fin (m + 2 * R) → Fin n)
    (hu : ∀ j : Fin (m + 2 * R), x (c + (j.val : ℤ)) = u j) (i : Fin m) :
    F x (c + (R : ℤ) + (i.val : ℤ)) = blockMap F R z₀ m u i := by
  unfold blockMap
  apply hloc x (extWord z₀ u) (c + (R : ℤ) + (i.val : ℤ)) ((R : ℤ) + (i.val : ℤ))
  intro k hk
  have hlt : (0 : ℤ) ≤ (R : ℤ) + (i.val : ℤ) + k ∧
      (R : ℤ) + (i.val : ℤ) + k < ((m + 2 * R : ℕ) : ℤ) := by
    have hi := i.isLt
    have hka : -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by omega
    omega
  unfold extWord
  rw [dif_pos hlt]
  have hidx : c + (((R : ℤ) + (i.val : ℤ) + k).toNat : ℤ) = c + (R : ℤ) + (i.val : ℤ) + k := by
    omega
  rw [← hu ⟨((R : ℤ) + (i.val : ℤ) + k).toNat, by omega⟩, hidx]

/-- Surjectivity of `F` implies surjectivity of every finite `blockMap`. -/
private lemma blockMap_surjective {n R : ℕ} {F : (ℤ → Fin n) → ℤ → Fin n}
    (hsurj : Function.Surjective F)
    (hloc : ∀ (x y : ℤ → Fin n) (i j : ℤ),
      (∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) → F x i = F y j)
    (z₀ : Fin n) (m : ℕ) : Function.Surjective (blockMap F R z₀ m) := by
  intro v
  let y : ℤ → Fin n := fun t =>
    if h : (R : ℤ) ≤ t ∧ t < (R : ℤ) + (m : ℤ) then v ⟨(t - R).toNat, by omega⟩ else z₀
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨fun j => x (j.val : ℤ), funext fun i => ?_⟩
  have h1 := blockMap_eq_of_slice hloc z₀ x 0 (fun j => x (j.val : ℤ)) (fun j => by simp) i
  rw [zero_add] at h1
  rw [← h1, hx]
  dsimp only [y]
  have hi : (R : ℤ) ≤ (R : ℤ) + (i.val : ℤ) ∧ (R : ℤ) + (i.val : ℤ) < (R : ℤ) + (m : ℤ) := by
    have := i.isLt; omega
  rw [dif_pos hi]
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- Pure natural-number exponential domination: for `a < b` and any `C > 0`, `a^L * C < b^L` eventually. -/
private lemma exists_pow_mul_lt_pow {a b C : ℕ} (hab : a < b) (hC : 0 < C) :
    ∃ L : ℕ, 1 ≤ L ∧ a ^ L * C < b ^ L := by
  have hb : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hr_nonneg : 0 ≤ (a : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg a) hb.le
  have hr_lt : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one hb).mpr (by exact_mod_cast hab)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have hpos : 0 < (1 : ℝ) / (C : ℝ) := div_pos one_pos (by exact_mod_cast hC)
  have hev := (Metric.tendsto_atTop.mp htend) (1 / (C : ℝ)) hpos
  obtain ⟨N, hN⟩ := hev
  let L := max N 1
  refine ⟨L, le_max_right N 1, ?_⟩
  have hL := hN L (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg L), div_pow] at hL
  have hbL : 0 < (b : ℝ) ^ L := pow_pos hb L
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have h1 : (a : ℝ) ^ L * (C : ℝ) < (b : ℝ) ^ L := by
    rw [div_lt_div_iff₀ hbL hC', one_mul] at hL
    exact hL
  exact_mod_cast h1

/-- Replacing one aligned block matching `u₀` by `u₁` (from a finite-difference collision) preserves `F`. -/
private lemma replace_block_preserves_F {n R K : ℕ} {F : (ℤ → Fin n) → ℤ → Fin n}
    (hloc : ∀ (x y : ℤ → Fin n) (i j : ℤ),
      (∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) → F x i = F y j)
    {x' y' : ℤ → Fin n} (hF : F x' = F y')
    (hagree : ∀ t : ℤ, (t < (2 * R : ℤ) ∨ (2 * R + K : ℤ) ≤ t) → x' t = y' t)
    (z : ℤ → Fin n) (c : ℤ)
    (hmatch : ∀ t : ℤ, c ≤ t → t < c + ((K + 4 * R : ℕ) : ℤ) → z t = x' (t - c)) :
    let z' : ℤ → Fin n := fun t =>
      if c ≤ t ∧ t < c + ((K + 4 * R : ℕ) : ℤ) then y' (t - c) else z t
    F z' = F z := by
  intro z'
  funext i
  by_cases hmid : c + (R : ℤ) ≤ i ∧ i < c + ((K + 3 * R : ℕ) : ℤ)
  · have h1 : F z' i = F y' (i - c) := by
      apply hloc z' y' i (i - c)
      intro k hk
      have hka : -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by omega
      have hmem : c ≤ i + k ∧ i + k < c + ((K + 4 * R : ℕ) : ℤ) := by omega
      dsimp only [z']
      rw [if_pos hmem]
      congr 1; omega
    have h2 : F z i = F x' (i - c) := by
      apply hloc z x' i (i - c)
      intro k hk
      have hka : -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by omega
      have hmem : c ≤ i + k ∧ i + k < c + ((K + 4 * R : ℕ) : ℤ) := by omega
      rw [hmatch (i + k) hmem.1 hmem.2]
      congr 1; omega
    rw [h1, h2, hF]
  · apply hloc z' z i i
    intro k hk
    have hka : -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by omega
    dsimp only [z']
    split_ifs with hmem
    · rw [hmatch (i + k) hmem.1 hmem.2]
      exact (hagree (i + k - c) (by omega)).symm
    · rfl

/-- Step 1 (Moore–Myhill pre-injectivity): a surjective CA cannot collide on configurations differing
only on a finite interval `[0, K)`. -/
private lemma pre_injective {n R K : ℕ} (hn : 2 ≤ n) (hK : 0 < K)
    {F : (ℤ → Fin n) → ℤ → Fin n} (hsurj : Function.Surjective F)
    (hloc : ∀ (x y : ℤ → Fin n) (i j : ℤ),
      (∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) → F x i = F y j)
    {x y : ℤ → Fin n} (hagree : ∀ t : ℤ, (t < 0 ∨ (K : ℤ) ≤ t) → x t = y t)
    (hF : F x = F y) : x = y := by
  by_contra hne
  have hdiff : ∃ t₀ : ℤ, x t₀ ≠ y t₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨t₀, ht₀⟩ := hdiff
  have ht₀_bounds : 0 ≤ t₀ ∧ t₀ < (K : ℤ) := by
    by_contra hbad
    exact ht₀ (hagree t₀ (by omega))
  let z₀ : Fin n := ⟨0, by omega⟩
  let x' : ℤ → Fin n := fun t => x (t - (2 * R : ℤ))
  let y' : ℤ → Fin n := fun t => y (t - (2 * R : ℤ))
  have hF' : F x' = F y' := by
    funext i
    have h1 : F x' i = F x (i - (2 * R : ℤ)) :=
      hloc x' x i (i - (2 * R : ℤ)) (fun k _ => by dsimp only [x']; congr 1; omega)
    have h2 : F y' i = F y (i - (2 * R : ℤ)) :=
      hloc y' y i (i - (2 * R : ℤ)) (fun k _ => by dsimp only [y']; congr 1; omega)
    rw [h1, h2, hF]
  have hagree' : ∀ t : ℤ, (t < (2 * R : ℤ) ∨ (2 * R + K : ℤ) ≤ t) → x' t = y' t := by
    intro t ht
    exact hagree (t - (2 * R : ℤ)) (by omega)
  let B := K + 4 * R
  have hB_pos : 0 < B := by omega
  let u₀ : Fin B → Fin n := fun j => x' (j.val : ℤ)
  let u₁ : Fin B → Fin n := fun j => y' (j.val : ℤ)
  have hu_ne : u₀ ≠ u₁ := by
    intro heq
    have hidx : 2 * R + t₀.toNat < B := by omega
    have h1 := congrFun heq ⟨2 * R + t₀.toNat, hidx⟩
    dsimp only [u₀, u₁, x', y'] at h1
    have hsub : ((2 * R + t₀.toNat : ℕ) : ℤ) - (2 * R : ℤ) = t₀ := by omega
    rw [hsub] at h1
    exact ht₀ h1
  have hnB_pos : 0 < n ^ B := Nat.pow_pos (by omega)
  obtain ⟨L, hL1, hpow⟩ := exists_pow_mul_lt_pow (a := n ^ B - 1) (b := n ^ B)
    (C := n ^ (2 * R)) (by omega) (Nat.pow_pos (by omega))
  have h2R_le : 2 * R ≤ L * B := by
    have : 1 * B ≤ L * B := Nat.mul_le_mul_right B hL1
    omega
  let m := L * B - 2 * R
  have hm_add : m + 2 * R = L * B := Nat.sub_add_cancel h2R_le
  let stepBlock : (Fin (L * B) → Fin n) → ℕ → (Fin (L * B) → Fin n) := fun U q =>
    if hq : q < L then
      if ∀ r : Fin B, U ⟨q * B + r.val, mul_add_lt_mul hq r.isLt⟩ = u₀ r then
        fun j =>
          if hj : q * B ≤ j.val ∧ j.val < q * B + B then
            u₁ ⟨j.val - q * B, by omega⟩
          else U j
      else U
    else U
  have hstep_pres : ∀ (U : Fin (L * B) → Fin n) (q : ℕ),
      F (extWord z₀ (stepBlock U q)) = F (extWord z₀ U) := by
    intro U q
    dsimp only [stepBlock]
    split_ifs with hq hmatch
    · have hqLB : q * B + B ≤ L * B := by
        have h1 : (q + 1) * B ≤ L * B := Nat.mul_le_mul_right B hq
        rw [Nat.add_mul, one_mul] at h1; exact h1
      have hmatch' : ∀ t : ℤ, ((q * B : ℕ) : ℤ) ≤ t →
          t < ((q * B : ℕ) : ℤ) + ((K + 4 * R : ℕ) : ℤ) →
          extWord z₀ U t = x' (t - ((q * B : ℕ) : ℤ)) := by
        intro t ht1 ht2
        have hlt : t < ((L * B : ℕ) : ℤ) := by omega
        unfold extWord
        rw [dif_pos ⟨by omega, hlt⟩]
        let r : Fin B := ⟨t.toNat - q * B, by omega⟩
        have hr_eq : (⟨t.toNat, by omega⟩ : Fin (L * B)) =
            ⟨q * B + r.val, mul_add_lt_mul hq r.isLt⟩ := by
          ext; dsimp only [r]; omega
        rw [hr_eq, hmatch r]
        dsimp only [u₀, r]
        congr 1; omega
      have hrep := replace_block_preserves_F hloc hF' hagree' (extWord z₀ U) ((q * B : ℕ) : ℤ) hmatch'
      have heq_ext : extWord z₀ (fun j : Fin (L * B) =>
          if hj : q * B ≤ j.val ∧ j.val < q * B + B then u₁ ⟨j.val - q * B, by omega⟩ else U j) =
          (fun t => if ((q * B : ℕ) : ℤ) ≤ t ∧ t < ((q * B : ℕ) : ℤ) + ((K + 4 * R : ℕ) : ℤ) then
            y' (t - ((q * B : ℕ) : ℤ)) else extWord z₀ U t) := by
        funext t
        by_cases htin : ((q * B : ℕ) : ℤ) ≤ t ∧ t < ((q * B : ℕ) : ℤ) + ((K + 4 * R : ℕ) : ℤ)
        · rw [if_pos htin]
          unfold extWord
          rw [dif_pos (by omega)]
          dsimp only
          rw [dif_pos (by omega)]
          dsimp only [u₁]
          congr 1; omega
        · rw [if_neg htin]
          unfold extWord
          by_cases h0 : (0 : ℤ) ≤ t ∧ t < ((L * B : ℕ) : ℤ)
          · rw [dif_pos h0, dif_pos h0]
            dsimp only
            rw [dif_neg (by omega)]
          · rw [dif_neg h0, dif_neg h0]
      rw [heq_ext]
      exact hrep
    · rfl
    · rfl
  let cleanAux : ℕ → (Fin (L * B) → Fin n) → (Fin (L * B) → Fin n) :=
    Nat.rec id (fun q rec U => stepBlock (rec U) q)
  have hclean_pres : ∀ t (U : Fin (L * B) → Fin n),
      F (extWord z₀ (cleanAux t U)) = F (extWord z₀ U) := by
    intro t
    induction t with
    | zero => intro U; rfl
    | succ q ih =>
      intro U
      change F (extWord z₀ (stepBlock (cleanAux q U) q)) = F (extWord z₀ U)
      rw [hstep_pres, ih]
  have hstep_other : ∀ (U : Fin (L * B) → Fin n) (q p : ℕ) (hp : p < L) (hne' : p ≠ q) (r : Fin B),
      stepBlock U q ⟨p * B + r.val, mul_add_lt_mul hp r.isLt⟩ =
        U ⟨p * B + r.val, mul_add_lt_mul hp r.isLt⟩ := by
    intro U q p hp hne' r
    dsimp only [stepBlock]
    split_ifs with hq hmatch
    · dsimp only
      rw [dif_neg]
      intro hbad
      have hr := r.isLt
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have h1 : (p + 1) * B ≤ q * B := Nat.mul_le_mul_right B hlt
        rw [Nat.add_mul, one_mul] at h1
        omega
      · have h1 : (q + 1) * B ≤ p * B := Nat.mul_le_mul_right B hgt
        rw [Nat.add_mul, one_mul] at h1
        omega
    · rfl
    · rfl
  have hstep_self : ∀ (U : Fin (L * B) → Fin n) (q : ℕ) (hq : q < L),
      (fun r : Fin B => stepBlock U q ⟨q * B + r.val, mul_add_lt_mul hq r.isLt⟩) ≠ u₀ := by
    intro U q hq
    dsimp only [stepBlock]
    rw [dif_pos hq]
    split_ifs with hmatch
    · intro heq
      apply hu_ne
      symm
      funext r
      have h1 := congrFun heq r
      have hcond : q * B ≤ q * B + r.val ∧ q * B + r.val < q * B + B := by
        have := r.isLt; omega
      dsimp only at h1
      rw [dif_pos hcond] at h1
      have hr_eq : (⟨q * B + r.val - q * B, by omega⟩ : Fin B) = r := Fin.ext (by dsimp only; omega)
      rw [hr_eq] at h1
      exact h1
    · intro heq
      exact hmatch (fun r => congrFun heq r)
  have hclean_avoid : ∀ t (U : Fin (L * B) → Fin n) (p : ℕ), p < t → (hpL : p < L) →
      (fun r : Fin B => cleanAux t U ⟨p * B + r.val, mul_add_lt_mul hpL r.isLt⟩) ≠ u₀ := by
    intro t
    induction t with
    | zero => intro _ p hp; omega
    | succ q ih =>
      intro U p hp hpL
      change (fun r : Fin B => stepBlock (cleanAux q U) q ⟨p * B + r.val, mul_add_lt_mul hpL r.isLt⟩) ≠ u₀
      by_cases hpq : p = q
      · subst hpq
        exact hstep_self (cleanAux p U) p hpL
      · have hfun : (fun r : Fin B => stepBlock (cleanAux q U) q ⟨p * B + r.val, mul_add_lt_mul hpL r.isLt⟩) =
            (fun r : Fin B => cleanAux q U ⟨p * B + r.val, mul_add_lt_mul hpL r.isLt⟩) :=
          funext fun r => hstep_other (cleanAux q U) q p hpL hpq r
        rw [hfun]
        exact ih U p (by omega) hpL
  let Good := Fin L → {u : Fin B → Fin n // u ≠ u₀}
  let glue : Good → (Fin (L * B) → Fin n) := fun g j =>
    (g ⟨j.val / B, div_lt_of_lt_mul_right j.isLt⟩).val
      ⟨j.val % B, Nat.mod_lt _ hB_pos⟩
  let mapOut : Good → (Fin m → Fin n) := fun g =>
    blockMap F R z₀ m (fun j : Fin (m + 2 * R) => glue g ⟨j.val, by omega⟩)
  have hmap_surj : Function.Surjective mapOut := by
    intro v
    obtain ⟨U₀, hU₀⟩ := blockMap_surjective hsurj hloc z₀ m v
    let U : Fin (L * B) → Fin n := fun j => U₀ ⟨j.val, by omega⟩
    let U' := cleanAux L U
    let g : Good := fun q =>
      ⟨fun r => U' ⟨q.val * B + r.val, mul_add_lt_mul q.isLt r.isLt⟩,
        hclean_avoid L U q.val q.isLt q.isLt⟩
    refine ⟨g, funext fun i => ?_⟩
    have hglue_eq : (fun j : Fin (m + 2 * R) => glue g ⟨j.val, by omega⟩) =
        (fun j : Fin (m + 2 * R) => U' ⟨j.val, by omega⟩) := by
      funext j
      dsimp only [glue, g]
      congr 1
      ext
      have := Nat.div_add_mod j.val B
      rw [mul_comm] at this
      exact this
    dsimp only [mapOut]
    rw [hglue_eq]
    have hext_eq : extWord z₀ (fun j : Fin (m + 2 * R) => U' ⟨j.val, by omega⟩) = extWord z₀ U' := by
      funext t
      unfold extWord
      by_cases ht : (0 : ℤ) ≤ t ∧ t < ((L * B : ℕ) : ℤ)
      · rw [dif_pos (by omega), dif_pos ht]
      · rw [dif_neg (by omega), dif_neg ht]
    have hext_eq0 : extWord z₀ U = extWord z₀ U₀ := by
      funext t
      unfold extWord
      by_cases ht : (0 : ℤ) ≤ t ∧ t < ((L * B : ℕ) : ℤ)
      · rw [dif_pos ht, dif_pos (by omega)]
      · rw [dif_neg ht, dif_neg (by omega)]
    unfold blockMap
    rw [hext_eq, hclean_pres L U, hext_eq0]
    exact congrFun hU₀ i
  have hcard_le : Fintype.card (Fin m → Fin n) ≤ Fintype.card Good :=
    Fintype.card_le_of_surjective mapOut hmap_surj
  have hcard_cod : Fintype.card (Fin m → Fin n) = n ^ m := by simp
  have hcard_good : Fintype.card Good = (n ^ B - 1) ^ L := by
    simp [Good, Fintype.card_subtype_compl]
  rw [hcard_cod, hcard_good] at hcard_le
  have hmul_le : n ^ (L * B) ≤ (n ^ B - 1) ^ L * n ^ (2 * R) := by
    calc n ^ (L * B) = n ^ (m + 2 * R) := by rw [hm_add]
      _ = n ^ m * n ^ (2 * R) := Nat.pow_add n m (2 * R)
      _ ≤ (n ^ B - 1) ^ L * n ^ (2 * R) := Nat.mul_le_mul_right _ hcard_le
  have hLB : n ^ (L * B) = (n ^ B) ^ L := by rw [mul_comm, Nat.pow_mul]
  omega

/-- Step 2 (Balance Theorem): every word of length `M` has at least `n ^ (2 * R)` preimages of length `M + 2 * R`. -/
private lemma card_preimage_ge {n M R : ℕ} (hn : 2 ≤ n) (hM : 0 < M) (hR : 1 ≤ R)
    {F : (ℤ → Fin n) → ℤ → Fin n} (hsurj : Function.Surjective F)
    (hloc : ∀ (x y : ℤ → Fin n) (i j : ℤ),
      (∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) → F x i = F y j)
    (w : Fin M → Fin n) :
    n ^ (2 * R) ≤
      (Finset.univ.filter fun u : Fin (M + 2 * R) → Fin n =>
        blockMap F R ⟨0, by omega⟩ M u = w).card := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let fib : (Fin M → Fin n) → Finset (Fin (M + 2 * R) → Fin n) :=
    fun v => Finset.univ.filter fun u => blockMap F R z₀ M u = v
  by_contra hlt
  push Not at hlt
  have hsum : ∑ v : Fin M → Fin n, (fib v).card = n ^ (M + 2 * R) := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (M + 2 * R) → Fin n)))
      (t := (Finset.univ : Finset (Fin M → Fin n))) (f := blockMap F R z₀ M) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  have hex_big : ∃ w' : Fin M → Fin n, n ^ (2 * R) + 1 ≤ (fib w').card := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ v : Fin M → Fin n, (fib v).card < ∑ _v : Fin M → Fin n, n ^ (2 * R) :=
      Finset.sum_lt_sum (fun v _ => Nat.le_of_lt_succ (hall v))
        ⟨w, Finset.mem_univ w, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul, ← Nat.pow_add] at hsum_le
    omega
  obtain ⟨w', hw'⟩ := hex_big
  let D := M + 2 * R
  have hD_pos : 0 < D := by omega
  obtain ⟨L, hL1, hpow⟩ := exists_pow_mul_lt_pow (a := n ^ (2 * R)) (b := (fib w').card)
    (C := n ^ (2 * R)) (by omega) (Nat.pow_pos (by omega))
  let cat : (Fin L → {u // u ∈ fib w'}) → (Fin (L * D) → Fin n) := fun tup j =>
    (tup ⟨j.val / D, div_lt_of_lt_mul_right j.isLt⟩).val
      ⟨j.val % D, Nat.mod_lt _ hD_pos⟩
  let obs : (Fin L → {u // u ∈ fib w'}) → (Fin (L + 1) → Fin (2 * R) → Fin n) :=
    fun tup p t => F (extWord z₀ (cat tup)) (((p.val * D : ℕ) : ℤ) - (R : ℤ) + (t.val : ℤ))
  have hcard_lt : Fintype.card (Fin (L + 1) → Fin (2 * R) → Fin n) <
      Fintype.card (Fin L → {u // u ∈ fib w'}) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    calc (n ^ (2 * R)) ^ (L + 1) = (n ^ (2 * R)) ^ L * n ^ (2 * R) := by rw [Nat.pow_succ]
      _ < (fib w').card ^ L := hpow
  obtain ⟨tup₁, tup₂, hne, hobs⟩ := Fintype.exists_ne_map_eq_of_card_lt obs hcard_lt
  have hF_eq : F (extWord z₀ (cat tup₁)) = F (extWord z₀ (cat tup₂)) := by
    funext i
    by_cases hrange : -(R : ℤ) ≤ i ∧ i < ((L * D : ℕ) : ℤ) + (R : ℤ)
    · let s := (i + (R : ℤ)).toNat
      have hs_lt : s < L * D + 2 * R := by omega
      let q := s / D
      let r := s % D
      have hsr : q * D + r = s := by
        have := Nat.div_add_mod s D; rw [mul_comm] at this; exact this
      have hr_lt : r < D := Nat.mod_lt s hD_pos
      have hq_le : q ≤ L := by
        by_contra hqgt
        have h1 : (L + 1) * D ≤ q * D := Nat.mul_le_mul_right D (by omega)
        rw [Nat.add_mul, one_mul] at h1
        have hD_gt : 2 * R < D := by dsimp only [D]; omega
        omega
      by_cases hgap : r < 2 * R
      · have h1 := congrFun (congrFun hobs ⟨q, by omega⟩) ⟨r, hgap⟩
        dsimp only [obs] at h1
        have hi_eq : ((q * D : ℕ) : ℤ) - (R : ℤ) + (r : ℤ) = i := by omega
        rw [hi_eq] at h1
        exact h1
      · have hq_lt : q < L := by
          by_contra hqge
          have hqe : q = L := by omega
          have hqD : q * D = L * D := by rw [hqe]
          omega
        let j : Fin M := ⟨r - 2 * R, by omega⟩
        have hi_eq : ((q * D : ℕ) : ℤ) + (R : ℤ) + (j.val : ℤ) = i := by
          dsimp only [j]; omega
        have hslice : ∀ tup : Fin L → {u // u ∈ fib w'},
            F (extWord z₀ (cat tup)) i = w' j := by
          intro tup
          rw [← hi_eq]
          have h1 := blockMap_eq_of_slice hloc z₀ (extWord z₀ (cat tup)) ((q * D : ℕ) : ℤ)
            (tup ⟨q, hq_lt⟩).val (fun a => by
              have hlt : q * D + a.val < L * D := mul_add_lt_mul hq_lt a.isLt
              have hcast : ((q * D : ℕ) : ℤ) + (a.val : ℤ) = ((q * D + a.val : ℕ) : ℤ) := by omega
              rw [hcast, extWord_of_fin z₀ (cat tup) ⟨q * D + a.val, hlt⟩]
              dsimp only [cat]
              have hdiv : (q * D + a.val) / D = q := by
                rw [Nat.mul_comm, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt a.isLt, add_zero]
              have hmod : (q * D + a.val) % D = a.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
              have hq_fin : (⟨(q * D + a.val) / D, div_lt_of_lt_mul_right hlt⟩ : Fin L) = ⟨q, hq_lt⟩ := by
                ext; exact hdiv
              have ha_fin : (⟨(q * D + a.val) % D, Nat.mod_lt _ hD_pos⟩ : Fin D) = a := by
                ext; exact hmod
              rw [hq_fin, ha_fin]) j
          rw [h1]
          have hmem := (Finset.mem_filter.mp (tup ⟨q, hq_lt⟩).property).2
          exact congrFun hmem j
        rw [hslice tup₁, hslice tup₂]
    · apply hloc (extWord z₀ (cat tup₁)) (extWord z₀ (cat tup₂)) i i
      intro k hk
      have hka : -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by omega
      have hout : i + k < 0 ∨ ((L * D : ℕ) : ℤ) ≤ i + k := by omega
      rw [extWord_outside z₀ (cat tup₁) hout, extWord_outside z₀ (cat tup₂) hout]
  have hagree : ∀ t : ℤ, (t < 0 ∨ ((L * D : ℕ) : ℤ) ≤ t) →
      extWord z₀ (cat tup₁) t = extWord z₀ (cat tup₂) t := fun t ht => by
    rw [extWord_outside z₀ (cat tup₁) ht, extWord_outside z₀ (cat tup₂) ht]
  have hext_eq := pre_injective hn (Nat.mul_pos (by omega) hD_pos) hsurj hloc hagree hF_eq
  apply hne
  funext q
  apply Subtype.ext
  funext a
  have hlt : q.val * D + a.val < L * D := mul_add_lt_mul q.isLt a.isLt
  have h1 := congrFun hext_eq ((q.val * D + a.val : ℕ) : ℤ)
  rw [extWord_of_fin z₀ (cat tup₁) ⟨q.val * D + a.val, hlt⟩,
      extWord_of_fin z₀ (cat tup₂) ⟨q.val * D + a.val, hlt⟩] at h1
  dsimp only [cat] at h1
  have hdiv : (q.val * D + a.val) / D = q.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt a.isLt, add_zero]
  have hmod : (q.val * D + a.val) % D = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hq_fin : (⟨(q.val * D + a.val) / D, div_lt_of_lt_mul_right hlt⟩ : Fin L) = q := by
    ext; exact hdiv
  have ha_fin : (⟨(q.val * D + a.val) % D, Nat.mod_lt _ hD_pos⟩ : Fin D) = a := by
    ext; exact hmod
  rw [hq_fin, ha_fin] at h1
  exact h1

end OMA.SurjCABalanceStep

open OMA.SurjCABalanceStep in
theorem OMA.solution : OMA.R_surjective_ca_dense_periodic_R1_H2_R2.H1 := by
  intro n M R hn hM F hsurj hloc w S hS
  let z₀ : Fin n := ⟨0, hn⟩
  by_cases hn1 : n = 1
  · subst hn1
    simp only [one_pow]
    have hmem : (fun _ : Fin (M + 2 * R) => z₀) ∈ S := by
      apply hS (fun _ => z₀)
      intro i
      exact Subsingleton.elim _ _
    exact Finset.one_le_card.mpr ⟨_, hmem⟩
  · have hn2 : 2 ≤ n := by omega
    by_cases hR0 : R = 0
    · subst hR0
      simp only [mul_zero, pow_zero]
      obtain ⟨u, hu⟩ := blockMap_surjective hsurj hloc z₀ M w
      have hmem : u ∈ S := by
        have h1 := hS (extWord z₀ u) (fun i => by
          have := congrFun hu i
          simpa [blockMap] using this)
        convert h1 using 1
        funext i
        exact (extWord_of_fin z₀ u i).symm
      exact Finset.one_le_card.mpr ⟨u, hmem⟩
    · have hR1 : 1 ≤ R := by omega
      have hsub : (Finset.univ.filter fun u : Fin (M + 2 * R) → Fin n =>
          blockMap F R z₀ M u = w) ⊆ S := by
        intro u hu
        have hbm := (Finset.mem_filter.mp hu).2
        have h1 := hS (extWord z₀ u) (fun i => congrFun hbm i)
        convert h1 using 1
        funext i
        exact (extWord_of_fin z₀ u i).symm
      exact le_trans (card_preimage_ge hn2 hM hR1 hsurj hloc w) (Finset.card_le_card hsub)
