import OMAStatements.S_ctln_clique_rule_threshold_logarithmic
import Mathlib

/-
Adapted from the-omega-institute/trureturing (Apache-2.0, see LICENSE),
https://github.com/the-omega-institute/trureturing/tree/5919e07a5f97d5ad25eddd8d325a1570d1e117a2/D5/S3
The modules identified below are combined here, ported to the target Mathlib
and connected to the directed-graph statement in the final section.
The cascade construction is due to W. Liu, arXiv:2612.00072v2.
-/

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascade.lean -/
section

/-!
The cascade of Liu, arXiv:2612.00072v2, §3 and Proposition 3.1,
at the parameters used in #41210.
-/

open scoped BigOperators Matrix Polynomial
open Finset Polynomial

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascade

noncomputable section

abbrev Nonhub (k : ℕ) := Fin 5 ⊕ (Fin (k - 2) × Fin 3)
abbrev CoreIndex (k : ℕ) := Unit ⊕ Nonhub k

def hub (k : ℕ) : CoreIndex k := .inl ()
def base (k : ℕ) (i : Fin 5) : CoreIndex k := .inr (.inl i)
def tower (k : ℕ) (i : Fin (k - 2)) (j : Fin 3) : CoreIndex k :=
  .inr (.inr (i, j))

-- The order within the base is 2, 1, 5, 3, 4.
def nodeTwo (k : ℕ) : CoreIndex k := base k 0
def nodeOne (k : ℕ) : CoreIndex k := base k 1
def nodeFive (k : ℕ) : CoreIndex k := base k 2
def nodeThree (k : ℕ) : CoreIndex k := base k 3
def nodeFour (k : ℕ) : CoreIndex k := base k 4

-- The order within a tower level is P, B, A.
-- Level 1 uses the base vertices. Every use of a level in the recurrence is in 1 ≤ ℓ < k.
def nodeP (k ℓ : ℕ) : CoreIndex k :=
  if h : 2 ≤ ℓ ∧ ℓ < k then tower k ⟨ℓ - 2, by omega⟩ 0 else nodeThree k

def nodeA (k ℓ : ℕ) : CoreIndex k :=
  if h : 2 ≤ ℓ ∧ ℓ < k then tower k ⟨ℓ - 2, by omega⟩ 2 else nodeFour k

def R : ℕ := 1024
def M (k : ℕ) : ℕ := R ^ (k - 2)
def W₀ (k : ℕ) : ℕ := R * Nat.lcmUpto (k - 1)
def U (k ℓ : ℕ) : ℕ := M k * W₀ k * R ^ (ℓ - 1)

/-- Integral paper weights. At a tower level ℓ, ℓ divides Uℓ. -/
def weight (k : ℕ) : CoreIndex k → ℕ
  | .inl _ => 1
  | .inr (.inl i) =>
    if i = 1 then M k else
    if i = 3 then (k * M k - 1) * W₀ k else
    if i = 4 then W₀ k else 1
  | .inr (.inr (i, j)) =>
    let ℓ := i.val + 2
    if j = 0 then (k - ℓ) * (U k ℓ / ℓ) else
    if j = 1 then 1 else U k ℓ

def hit {k : ℕ} (i j : CoreIndex k) : ℂ := if j = i then 1 else 0

/-- Paper non-edge entries. The summands in each row have distinct columns. -/
def nonedge (k : ℕ) : Matrix (CoreIndex k) (CoreIndex k) ℂ := Matrix.of fun i j =>
  match i with
  | .inl _ => hit (nodeA k (k - 1)) j + hit (nodeP k (k - 1)) j
  | .inr (.inl i) =>
    if i = 0 then hit (hub k) j else
    if i = 1 then hit (nodeTwo k) j else
    if i = 2 then hit (hub k) j + hit (nodeOne k) j else
    if i = 3 then hit (nodeFive k) j else
      hit (nodeOne k) j + hit (nodeFive k) j
  | .inr (.inr (i, q)) =>
    if q = 0 then hit (nodeTwo k) j else
    if q = 1 then hit (nodeA k (i.val + 1)) j + hit (nodeP k (i.val + 1)) j else
      hit (tower k i 1) j

/-- The effective matrix ND_w - 1e₀ᵀ, expressed entrywise. -/
def cascadeT (k : ℕ) : Matrix (CoreIndex k) (CoreIndex k) ℂ :=
  fun i j => nonedge k i j * (weight k j : ℂ) - hit (hub k) j

def cascadeShift (k : ℕ) (t : ℂ) : Matrix (CoreIndex k) (CoreIndex k) ℂ :=
  Matrix.scalar (CoreIndex k) t - cascadeT k

theorem level_dvd_U (k ℓ : ℕ) (h₁ : 1 ≤ ℓ) (h₂ : ℓ < k) : ℓ ∣ U k ℓ := by
  have hd : ℓ ∣ Nat.lcmUpto (k - 1) := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h₁, by omega⟩)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd R) (M k)) _

theorem weightP_cast (k : ℕ) (i : Fin (k - 2)) :
    (weight k (tower k i 0) : ℂ) =
      ((k : ℂ) - (i.val + 2 : ℕ)) / (i.val + 2 : ℕ) * (U k (i.val + 2) : ℂ) := by
  have hle : i.val + 2 ≤ k := by have := i.isLt; omega
  have hd := level_dvd_U k (i.val + 2) (by omega) (by have := i.isLt; omega)
  change (((k - (i.val + 2)) * (U k (i.val + 2) / (i.val + 2)) : ℕ) : ℂ) = _
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_div_charZero hd]
  ring

def levelSum (k : ℕ) (x : CoreIndex k → ℂ) (ℓ : ℕ) : ℂ :=
  (weight k (nodeA k ℓ) : ℂ) * x (nodeA k ℓ) +
    (weight k (nodeP k ℓ) : ℂ) * x (nodeP k ℓ)

private theorem shift_apply (k : ℕ) (t : ℂ) (x : CoreIndex k → ℂ) (i : CoreIndex k) :
    (cascadeShift k t).mulVec x i =
      t * x i + x (hub k) - (nonedge k).mulVec (fun j => (weight k j : ℂ) * x j) i := by
  rw [cascadeShift, Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  have h : (∑ j : CoreIndex k, hit (hub k) j * x j) = x (hub k) := by
    simp [hit, ite_mul]
  simp only [Matrix.mulVec, dotProduct, cascadeT, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, h]
  ring

private theorem mulVec_hit {k : ℕ} (a : CoreIndex k) (v : CoreIndex k → ℂ) :
    (∑ j : CoreIndex k, hit a j * v j) = v a := by
  simp [hit, ite_mul]

private theorem mulVec_hit_add {k : ℕ} (a b : CoreIndex k) (v : CoreIndex k → ℂ) :
    (∑ j : CoreIndex k, (hit a j + hit b j) * v j) = v a + v b := by
  simp only [add_mul, Finset.sum_add_distrib, mulVec_hit]

theorem hub_row (k : ℕ) (t : ℂ) (x : CoreIndex k → ℂ) :
    (cascadeShift k t).mulVec x (hub k) = (t + 1) * x (hub k) - levelSum k x (k - 1) := by
  rw [shift_apply]
  simp only [Matrix.mulVec, dotProduct, hub, nonedge, Matrix.of_apply, mulVec_hit_add, levelSum]
  ring

theorem nonhub_base_rows (k : ℕ) (t r : ℂ) (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    t * x (nodeTwo k) = r ∧
    t * x (nodeOne k) + x (hub k) - x (nodeTwo k) = r ∧
    t * x (nodeFive k) - (M k : ℂ) * x (nodeOne k) = r ∧
    t * x (nodeThree k) + x (hub k) - x (nodeFive k) = r ∧
    t * x (nodeFour k) + x (hub k) -
      ((M k : ℂ) * x (nodeOne k) + x (nodeFive k)) = r := by
  have h₂ := hx (.inl 0)
  have h₁ := hx (.inl 1)
  have h₅ := hx (.inl 2)
  have h₃ := hx (.inl 3)
  have h₄ := hx (.inl 4)
  rw [shift_apply] at h₂ h₁ h₅ h₃ h₄
  simp only [Fin.isValue, Fin.reduceEq, Matrix.mulVec, dotProduct, nonedge, Matrix.of_apply,
    mulVec_hit_add, mulVec_hit, ite_true, ite_false, weight, Nat.cast_one, one_mul,
    hub, base, nodeTwo, nodeOne, nodeFive, nodeThree, nodeFour]
    at h₂ h₁ h₅ h₃ h₄ ⊢
  exact ⟨by linear_combination h₂, h₁, by linear_combination h₅, h₃, h₄⟩

theorem nonhub_tower_rows (k : ℕ) (t r : ℂ) (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r)
    (i : Fin (k - 2)) :
    t * x (tower k i 0) + x (hub k) - x (nodeTwo k) = r ∧
    t * x (tower k i 1) + x (hub k) - levelSum k x (i.val + 1) = r ∧
    t * x (tower k i 2) + x (hub k) - x (tower k i 1) = r := by
  have hP := hx (.inr (i, 0))
  have hB := hx (.inr (i, 1))
  have hA := hx (.inr (i, 2))
  rw [shift_apply] at hP hB hA
  simp only [Fin.isValue, Fin.reduceEq, Matrix.mulVec, dotProduct, nonedge, Matrix.of_apply,
    mulVec_hit_add, mulVec_hit, ite_true, ite_false, weight, Nat.cast_one, one_mul,
    nodeTwo, base, tower, levelSum]
    at hP hB hA ⊢
  exact ⟨hP, hB, hA⟩

def H (t : ℂ) : ℂ := 1 + t⁻¹

theorem mul_H (t : ℂ) (ht : t ≠ 0) : t * H t = t + 1 := by
  rw [H, mul_add, mul_one, mul_inv_cancel₀ ht]

def shiftedSum (k : ℕ) (t r : ℂ) (x : CoreIndex k → ℂ) (ℓ : ℕ) : ℂ :=
  levelSum k x ℓ - r * H t

theorem hub_from_nonhub (k : ℕ) (t r : ℂ) (ht : t ≠ 0) (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    x (hub k) = r * H t - t * x (nodeOne k) := by
  obtain ⟨h₂, h₁, _⟩ := nonhub_base_rows k t r x hx
  apply mul_left_cancel₀ ht
  linear_combination t * h₁ + h₂ - r * (mul_H t ht)

theorem recurrence_base (k : ℕ) (hk : 3 ≤ k) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    shiftedSum k t r x 1 =
      (U k 1 : ℂ) * ((k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2) * x (nodeOne k) -
        r * H t := by
  obtain ⟨_, _, h₅, h₃, h₄⟩ := nonhub_base_rows k t r x hx
  have h₀ := hub_from_nonhub k t r ht x hx
  have hkM : 1 ≤ k * M k := by
    have hM : 0 < M k := pow_pos (by decide : 0 < R) _
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) hM)
  have hthree : x (nodeThree k) = (1 + (M k : ℂ) / t ^ 2) * x (nodeOne k) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    calc
      t ^ 2 * x (nodeThree k) = (t ^ 2 + (M k : ℂ)) * x (nodeOne k) := by
        linear_combination t * h₃ + h₅ - t * h₀ - r * (mul_H t ht)
      _ = _ := by field_simp [ht]
  have hfour : x (nodeFour k) = x (nodeThree k) + (M k : ℂ) / t * x (nodeOne k) := by
    apply mul_left_cancel₀ ht
    calc
      t * x (nodeFour k) = t * x (nodeThree k) + (M k : ℂ) * x (nodeOne k) := by
        linear_combination h₄ - h₃
      _ = _ := by field_simp [ht]
  unfold shiftedSum levelSum
  rw [show nodeA k 1 = nodeFour k by simp [nodeA],
      show nodeP k 1 = nodeThree k by simp [nodeP], hfour, hthree]
  rw [show weight k (nodeFour k) = W₀ k from rfl,
    show weight k (nodeThree k) = (k * M k - 1) * W₀ k from rfl]
  norm_num [U, Nat.cast_sub hkM, Nat.cast_mul]
  field_simp [ht]
  ring

theorem recurrence_step (k : ℕ) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ ∧ ℓ < k) :
    shiftedSum k t r x ℓ =
      (U k ℓ : ℂ) / t ^ 2 * shiftedSum k t r x (ℓ - 1) +
        (U k ℓ : ℂ) * ((k : ℂ) / ℓ + t⁻¹) * x (nodeOne k) - r * H t := by
  let i : Fin (k - 2) := ⟨ℓ - 2, by omega⟩
  have hi : i.val + 2 = ℓ := by dsimp [i]; omega
  have hprev : i.val + 1 = ℓ - 1 := by omega
  obtain ⟨hP, hB, hA⟩ := nonhub_tower_rows k t r x hx i
  obtain ⟨_, h₁, _⟩ := nonhub_base_rows k t r x hx
  have h₀ := hub_from_nonhub k t r ht x hx
  have hp : x (tower k i 0) = x (nodeOne k) := by
    apply mul_left_cancel₀ ht
    linear_combination hP - h₁
  have ha : x (tower k i 2) = (1 + t⁻¹) * x (nodeOne k) +
      shiftedSum k t r x (ℓ - 1) / t ^ 2 := by
    rw [hprev] at hB
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    calc
      t ^ 2 * x (tower k i 2) = (t ^ 2 + t) * x (nodeOne k) +
          shiftedSum k t r x (ℓ - 1) := by
        unfold shiftedSum
        linear_combination t * hA + hB - (t + 1) * h₀ - r * (mul_H t ht)
      _ = _ := by field_simp [ht]
  change levelSum k x ℓ - r * H t = _
  unfold levelSum
  rw [show nodeA k ℓ = tower k i 2 by simp [nodeA, hℓ, i],
      show nodeP k ℓ = tower k i 0 by simp [nodeP, hℓ, i]]
  have hwA : weight k (tower k i 2) = U k ℓ := by
    change U k (i.val + 2) = _
    rw [hi]
  rw [hwA, weightP_cast, hi, hp, ha]
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  field_simp [ht, hℓ0]
  ring

private def suffix (k : ℕ) (t : ℂ) (ℓ n : ℕ) : ℂ :=
  ∏ j ∈ Ioc ℓ n, (U k j : ℂ) / t ^ 2

private def sourceCoeff (k : ℕ) (t : ℂ) (ℓ : ℕ) : ℂ :=
  (U k ℓ : ℂ) * ((k : ℂ) / ℓ + t⁻¹)

private def baseExtra (k : ℕ) (t : ℂ) : ℂ :=
  (U k 1 : ℂ) * ((k : ℂ) * M k / t ^ 2)

private def cascadeCoeff (k : ℕ) (t : ℂ) : ℂ :=
  t ^ 2 + t + (∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1) * sourceCoeff k t ℓ) +
    suffix k t 1 (k - 1) * baseExtra k t

private theorem unroll (k : ℕ) (t : ℂ) (g s : ℕ → ℂ) (d : ℂ)
    (hbase : s 1 = g 1 + d)
    (hstep : ∀ n, 1 ≤ n → n + 1 < k →
      s (n + 1) = (U k (n + 1) : ℂ) / t ^ 2 * s n + g (n + 1))
    (n : ℕ) (hn : 1 ≤ n) (hnk : n < k) :
    s n = (∑ ℓ ∈ Icc 1 n, suffix k t ℓ n * g ℓ) + suffix k t 1 n * d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa [suffix] using hbase
    · have hn₁ : 1 ≤ n := by omega
      have hsuffix (ℓ : ℕ) (hℓ : ℓ ≤ n) :
          suffix k t ℓ (n + 1) = suffix k t ℓ n * ((U k (n + 1) : ℂ) / t ^ 2) :=
        Finset.prod_Ioc_succ_top hℓ _
      have hsum : (∑ ℓ ∈ Icc 1 n, suffix k t ℓ (n + 1) * g ℓ) =
          ((U k (n + 1) : ℂ) / t ^ 2) * (∑ ℓ ∈ Icc 1 n, suffix k t ℓ n * g ℓ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rw [hsuffix ℓ (mem_Icc.mp hℓ).2]
        ring
      rw [hstep n hn₁ hnk, ih hn₁ (by omega),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hsum, hsuffix 1 hn₁]
      simp [suffix]
      ring

private theorem top_sum (k : ℕ) (hk : 3 ≤ k) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    shiftedSum k t r x (k - 1) =
      ((∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1) * sourceCoeff k t ℓ) +
        suffix k t 1 (k - 1) * baseExtra k t) * x (nodeOne k) -
      r * H t * (∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1)) := by
  let g (ℓ : ℕ) := sourceCoeff k t ℓ * x (nodeOne k) - r * H t
  have hbase : shiftedSum k t r x 1 = g 1 + baseExtra k t * x (nodeOne k) := by
    rw [recurrence_base k hk t r ht x hx]
    simp [g, sourceCoeff, baseExtra]
    ring
  have hstep (n : ℕ) (hn : 1 ≤ n) (hnk : n + 1 < k) :
      shiftedSum k t r x (n + 1) =
        (U k (n + 1) : ℂ) / t ^ 2 * shiftedSum k t r x n + g (n + 1) := by
    rw [recurrence_step k t r ht x hx (n + 1) ⟨by omega, hnk⟩]
    simp [g, sourceCoeff]
    ring
  rw [unroll k t g (shiftedSum k t r x) _ hbase hstep (k - 1) (by omega) (by omega)]
  simp only [g, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem hub_after_elimination (k : ℕ) (hk : 3 ≤ k) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    (cascadeShift k t).mulVec x (hub k) =
      r + r * (t + H t * (∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1))) -
        cascadeCoeff k t * x (nodeOne k) := by
  have htop : levelSum k x (k - 1) = shiftedSum k t r x (k - 1) + r * H t := by
    unfold shiftedSum
    ring
  rw [hub_row, hub_from_nonhub k t r ht x hx, htop, top_sum k hk t r ht x hx]
  unfold cascadeCoeff
  linear_combination r * (mul_H t ht)

/-- The suffix product Aⱼ in Proposition 3.1, with the level numbering of U. -/
def levelProduct (k j : ℕ) : ℂ := ∏ ℓ ∈ Icc (k - j) (k - 1), (U k ℓ : ℂ)

def cascadeE (k : ℕ) : ℂ[X] :=
  X ^ (2 * k) +
    (∑ j ∈ Icc 1 (k - 1), C ((k : ℂ) / (k - j : ℕ) * levelProduct k j) * X ^ (2 * k - 2 * j)) +
    C ((k : ℂ) * M k * levelProduct k (k - 1))

def cascadeP (k : ℕ) : ℂ[X] :=
  cascadeE k + C ((2 * (k : ℂ))⁻¹) * (cascadeE k).derivative

theorem cascadeE_by_level (k : ℕ) :
    cascadeE k =
      X ^ (2 * k) +
        (∑ ℓ ∈ Icc 1 (k - 1), C ((k : ℂ) / ℓ * levelProduct k (k - ℓ)) * X ^ (2 * ℓ)) +
        C ((k : ℂ) * M k * levelProduct k (k - 1)) := by
  unfold cascadeE
  apply congrArg (fun tail : ℂ[X] => X ^ (2 * k) + tail + C ((k : ℂ) * M k * levelProduct k (k - 1)))
  refine Finset.sum_bij' (fun j _ => k - j) (fun ℓ _ => k - ℓ) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ℓ hℓ
    have := mem_Icc.mp hℓ
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro ℓ hℓ
    have := mem_Icc.mp hℓ
    omega
  · intro j hj
    have := mem_Icc.mp hj
    rw [show k - (k - j) = j by omega, show 2 * k - 2 * j = 2 * (k - j) by omega]

private theorem cascadeP_eval (k : ℕ) (hk : 3 ≤ k) (t : ℂ) :
    (cascadeP k).eval t = t ^ (2 * k) + t ^ (2 * k - 1) +
      (∑ ℓ ∈ Icc 1 (k - 1),
        levelProduct k (k - ℓ) * ((k : ℂ) / ℓ * t ^ (2 * ℓ) + t ^ (2 * ℓ - 1))) +
      (k : ℂ) * M k * levelProduct k (k - 1) := by
  have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold cascadeP
  rw [cascadeE_by_level]
  simp only [derivative_add, derivative_sum, derivative_X_pow, derivative_C_mul_X_pow,
    derivative_C, add_zero, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_finsetSum,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_add, Finset.mul_sum]
  have hlead : (2 * (k : ℂ))⁻¹ * (2 * (k : ℂ) * t ^ (2 * k - 1)) =
      t ^ (2 * k - 1) := by
    field_simp [hk₀]
  rw [hlead]
  have hsum :
      (∑ ℓ ∈ Icc 1 (k - 1), (k : ℂ) / ℓ * levelProduct k (k - ℓ) * t ^ (2 * ℓ)) +
      (∑ ℓ ∈ Icc 1 (k - 1),
        (2 * (k : ℂ))⁻¹ * (((k : ℂ) / ℓ * levelProduct k (k - ℓ)) *
          (2 * (ℓ : ℂ)) * t ^ (2 * ℓ - 1))) =
      ∑ ℓ ∈ Icc 1 (k - 1),
        levelProduct k (k - ℓ) * ((k : ℂ) / ℓ * t ^ (2 * ℓ) + t ^ (2 * ℓ - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ₁ := (mem_Icc.mp hℓ).1
    have hℓ₀ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    field_simp [hk₀, hℓ₀]
  rw [← hsum]
  ring

private theorem suffix_mul_U (k : ℕ) (t : ℂ) (ℓ : ℕ)
    (hℓ : ℓ ∈ Icc 1 (k - 1)) :
    suffix k t ℓ (k - 1) * (U k ℓ : ℂ) =
      levelProduct k (k - ℓ) / t ^ (2 * (k - 1 - ℓ)) := by
  have hbound := (mem_Icc.mp hℓ).2
  unfold suffix levelProduct
  rw [show k - (k - ℓ) = ℓ by omega, ← Finset.Ioc_insert_left hbound,
    Finset.prod_insert Finset.left_notMem_Ioc, Finset.prod_div_distrib, Finset.prod_const,
    Nat.card_Ioc, pow_mul]
  ring

private theorem scale_suffix (k : ℕ) (t : ℂ) (ht : t ≠ 0) (ℓ : ℕ)
    (hℓ : ℓ ∈ Icc 1 (k - 1)) :
    t ^ (2 * k - 2) * (suffix k t ℓ (k - 1) * (U k ℓ : ℂ)) =
      levelProduct k (k - ℓ) * t ^ (2 * ℓ) := by
  have hbound := (mem_Icc.mp hℓ).2
  rw [suffix_mul_U k t ℓ hℓ, show 2 * k - 2 = 2 * ℓ + 2 * (k - 1 - ℓ) by omega, pow_add]
  field_simp [ht]

private theorem cascadeCoeff_eq (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : t ≠ 0) :
    cascadeCoeff k t = (cascadeP k).eval t / t ^ (2 * k - 2) := by
  apply (eq_div_iff (pow_ne_zero _ ht)).2
  rw [mul_comm (cascadeCoeff k t)]
  unfold cascadeCoeff
  simp only [mul_add, Finset.mul_sum]
  have hsum : (∑ ℓ ∈ Icc 1 (k - 1),
      t ^ (2 * k - 2) * (suffix k t ℓ (k - 1) * sourceCoeff k t ℓ)) =
      ∑ ℓ ∈ Icc 1 (k - 1),
        levelProduct k (k - ℓ) * ((k : ℂ) / ℓ * t ^ (2 * ℓ) + t ^ (2 * ℓ - 1)) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ₁ := (mem_Icc.mp hℓ).1
    unfold sourceCoeff
    rw [← mul_assoc (suffix k t ℓ (k - 1)), ← mul_assoc (t ^ (2 * k - 2)),
      scale_suffix k t ht ℓ hℓ]
    have htℓ : t ^ (2 * ℓ) = t ^ (2 * ℓ - 1) * t := by
      rw [← pow_succ, show 2 * ℓ - 1 + 1 = 2 * ℓ by omega]
    rw [htℓ]
    have hℓ₀ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    field_simp [ht, hℓ₀]
  have hextra : t ^ (2 * k - 2) * (suffix k t 1 (k - 1) * baseExtra k t) =
      (k : ℂ) * M k * levelProduct k (k - 1) := by
    have h₁ : 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    unfold baseExtra
    rw [← mul_assoc (suffix k t 1 (k - 1)), ← mul_assoc (t ^ (2 * k - 2)),
      scale_suffix k t ht 1 h₁]
    norm_num
    field_simp [ht]
  have hlead₂ : t ^ (2 * k - 2) * t ^ 2 = t ^ (2 * k) := by
    rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
  have hlead₁ : t ^ (2 * k - 2) * t = t ^ (2 * k - 1) := by
    rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  rw [hsum, hextra, cascadeP_eval k hk t, hlead₂, hlead₁]

private def rank (k : ℕ) : Nonhub k → ℕ
  | .inl i => i.val
  | .inr (i, j) => 5 + 3 * i.val + j.val

private theorem rank_injective (k : ℕ) : Function.Injective (rank k) := by
  intro a b h
  rcases a with i | ⟨i, q⟩ <;> rcases b with j | ⟨j, p⟩
  · exact congrArg Sum.inl (Fin.ext h)
  · change i.val = 5 + 3 * j.val + p.val at h
    have := i.isLt
    omega
  · change 5 + 3 * i.val + q.val = j.val at h
    have := j.isLt
    omega
  · change 5 + 3 * i.val + q.val = 5 + 3 * j.val + p.val at h
    have hq := q.isLt
    have hp := p.isLt
    have hij : i.val = j.val := by omega
    have hqp : q.val = p.val := by omega
    rw [Fin.ext hij, Fin.ext hqp]

private theorem hit_earlier {k : ℕ} {i j a : Nonhub k}
    (h : rank k i ≤ rank k j) (ha : rank k a < rank k i) :
    hit (.inr a) (.inr j) = 0 := by
  have hj : j ≠ a := by
    rintro rfl
    omega
  simp [hit, hj]

theorem nonedge_lower (k : ℕ) {i j : Nonhub k}
    (h : rank k i ≤ rank k j) : nonedge k (.inr i) (.inr j) = 0 := by
  rcases i with i | ⟨i, q⟩
  · have h₀ : hit (hub k) (.inr j) = 0 := by simp [hit, hub]
    fin_cases i
    · simpa [nonedge] using h₀
    · simpa [nonedge, nodeTwo, base] using
        (hit_earlier h (a := .inl 0) (by norm_num [rank]))
    · simp [nonedge, h₀, nodeOne, base,
        hit_earlier h (a := .inl 1) (by norm_num [rank])]
    · simpa [nonedge, nodeFive, base] using
        (hit_earlier h (a := .inl 2) (by norm_num [rank]))
    · simp [nonedge, nodeOne, nodeFive, base,
        hit_earlier h (a := .inl 1) (by norm_num [rank]),
        hit_earlier h (a := .inl 2) (by norm_num [rank])]
  · fin_cases q
    · simpa [nonedge, nodeTwo, base] using
        (hit_earlier h (a := .inl 0) (by norm_num [rank]))
    · have hA : hit (nodeA k (i.val + 1)) (.inr j) = 0 := by
        unfold nodeA
        split
        · simp only [tower]
          apply hit_earlier h
          norm_num [rank]
          omega
        · simp only [nodeFour, base]
          apply hit_earlier h
          norm_num [rank]
          omega
      have hP : hit (nodeP k (i.val + 1)) (.inr j) = 0 := by
        unfold nodeP
        split
        · simp only [tower]
          apply hit_earlier h
          norm_num [rank]
          omega
        · simp only [nodeThree, base]
          apply hit_earlier h
          norm_num [rank]
          omega
      simp [nonedge, hA, hP]
    · simpa [nonedge, tower] using
        (hit_earlier h (a := .inr (i, 1)) (by norm_num [rank]))

private theorem lowerBlock_det (k : ℕ) (hk : 3 ≤ k) (t : ℂ) :
    (cascadeShift k t).toBlocks₂₂.det = t ^ (3 * k - 1) := by
  let decEq : DecidableEq (Nonhub k) := inferInstance
  let _ : LinearOrder (Nonhub k) := LinearOrder.lift' (rank k) (rank_injective k)
  let _ : DecidableEq (Nonhub k) := decEq
  let D : Matrix (Nonhub k) (Nonhub k) ℂ := (cascadeShift k t).toBlocks₂₂
  change D.det = _
  have htri : ∀ i j : Nonhub k, rank k i < rank k j → D i j = 0 := by
    intro i j hij
    have hij' : (Sum.inr i : CoreIndex k) ≠ .inr j := by
      intro he
      exact (ne_of_lt hij) (congrArg (rank k) (Sum.inr.inj he))
    change cascadeShift k t (.inr i) (.inr j) = 0
    simp [cascadeShift, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij',
      cascadeT, nonedge_lower k (le_of_lt hij), hit, hub]
  have hdiag (i : Nonhub k) : D i i = t := by
    change cascadeShift k t (.inr i) (.inr i) = t
    simp [cascadeShift, Matrix.sub_apply, Matrix.scalar_apply, cascadeT,
      nonedge_lower k (i := i) (j := i) le_rfl, hit, hub]
  rw [Matrix.det_of_isLowerTriangular D (fun i j hij => htri i j hij)]
  simp_rw [hdiag]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  simp [Nonhub]
  omega

private theorem product_column {α β γ : Type*} [Fintype β]
    (B : Matrix α β ℂ) (C : Matrix β γ ℂ) (j : γ) :
    (B * C).col j = B *ᵥ C.col j := rfl

private theorem shift_det (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : t ≠ 0) :
    (cascadeShift k t).det = t ^ (3 * k - 1) * (cascadeCoeff k t / t) := by
  let S := cascadeShift k t
  let A₀ := S.toBlocks₁₁
  let B₀ := S.toBlocks₁₂
  let C₀ := S.toBlocks₂₁
  let D := S.toBlocks₂₂
  have hD : D.det = t ^ (3 * k - 1) := lowerBlock_det k hk t
  let _ : Invertible D := Matrix.invertibleOfIsUnitDet D
    (isUnit_iff_ne_zero.mpr (by
      rw [hD]
      exact pow_ne_zero _ ht))
  have hS : S = Matrix.fromBlocks A₀ B₀ C₀ D := (Matrix.fromBlocks_toBlocks S).symm
  let x : CoreIndex k → ℂ := Sum.elim (fun _ => 1) (- (⅟D * C₀).col ())
  have hx : ∀ i : Nonhub k, S.mulVec x (.inr i) = 0 := by
    intro i
    rw [hS, Matrix.fromBlocks_mulVec]
    change (C₀ *ᵥ (fun _ => 1)) i + (D *ᵥ (- (⅟D * C₀).col ())) i = 0
    have hDC : D * (⅟D * C₀) = C₀ := by
      rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
    rw [Matrix.mulVec_neg, ← product_column, hDC]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
  have hSchur : S.mulVec x (hub k) = (A₀ - B₀ * ⅟D * C₀) () () := by
    rw [hS, Matrix.fromBlocks_mulVec]
    change (A₀ *ᵥ (fun _ => 1)) () + (B₀ *ᵥ (- (⅟D * C₀).col ())) () = _
    rw [Matrix.mulVec_neg, ← product_column, ← Matrix.mul_assoc]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.sub_apply, sub_eq_add_neg]
  have hx₁ : x (nodeOne k) = -t⁻¹ := by
    have h₀ := hub_from_nonhub k t 0 ht x hx
    have hx₀ : x (hub k) = 1 := rfl
    rw [hx₀] at h₀
    simp only [zero_mul, zero_sub] at h₀
    apply mul_left_cancel₀ ht
    rw [mul_neg, mul_inv_cancel₀ ht]
    linear_combination h₀
  have hSchurValue : (A₀ - B₀ * ⅟D * C₀) () () = cascadeCoeff k t / t := by
    rw [← hSchur]
    change (cascadeShift k t).mulVec x (hub k) = _
    rw [hub_after_elimination k hk t 0 ht x hx, hx₁]
    simp [div_eq_mul_inv]
  change S.det = _
  rw [hS, Matrix.det_fromBlocks₂₂, hD, Matrix.det_unique]
  change t ^ (3 * k - 1) * (A₀ - B₀ * ⅟D * C₀) () () = _
  rw [hSchurValue]

private theorem determinant_scale (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : t ≠ 0) (a : ℂ) :
    t ^ (3 * k - 1) * (a / t ^ (2 * k - 2) / t) = t ^ k * a := by
  have hp : t ^ (3 * k - 1) = t ^ k * t ^ (2 * k - 2) * t := by
    rw [← pow_add, ← pow_succ, show k + (2 * k - 2) + 1 = 3 * k - 1 by omega]
  rw [hp]
  field_simp [ht]

/-- The characteristic polynomial in Liu, Proposition 3.1, at the parameters of #41210. -/
theorem cascade_charpoly (k : ℕ) (hk : 3 ≤ k) :
    (cascadeT k).charpoly = X ^ k * cascadeP k := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro t ht
  have ht₀ : t ≠ 0 := fun he => ht.2 (by simpa using he)
  change (cascadeT k).charpoly.eval t = (X ^ k * cascadeP k).eval t
  rw [Matrix.eval_charpoly]
  change (cascadeShift k t).det = _
  rw [shift_det k hk t ht₀, cascadeCoeff_eq k hk t ht₀, determinant_scale k hk t ht₀]
  simp

/-- The vertex-1 coordinate of a solution with constant right-hand side one. -/
theorem cascade_resolvent_coordinate (k : ℕ) (hk : 3 ≤ k)
    (t : ℂ) (ht : t ≠ 0) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    ((cascadeP k).eval t / t ^ (2 * k - 2)) * x (nodeOne k) =
      t + (1 + t⁻¹) *
        (∑ ℓ ∈ Icc 1 (k - 1), ∏ j ∈ Ioc ℓ (k - 1), (U k j : ℂ) / t ^ 2) := by
  have hdet : (cascadeShift k t).det = t ^ k * (cascadeP k).eval t := by
    rw [cascadeShift, ← Matrix.eval_charpoly, cascade_charpoly k hk]
    simp
  have hcoeff_div : cascadeCoeff k t / t = ((cascadeP k).eval t / t ^ (2 * k - 2)) / t := by
    apply mul_left_cancel₀ (pow_ne_zero (3 * k - 1) ht)
    rw [← shift_det k hk t ht, hdet, determinant_scale k hk t ht]
  have hcoeff : cascadeCoeff k t = (cascadeP k).eval t / t ^ (2 * k - 2) := by
    have h := congrArg (fun y : ℂ => y * t) hcoeff_div
    simpa only [div_mul_cancel₀ _ ht] using h
  have hrow := hub_after_elimination k hk t 1 ht x (fun i => congrFun hx (.inr i))
  rw [congrFun hx (hub k), hcoeff] at hrow
  dsimp [H, suffix] at hrow ⊢
  linear_combination hrow

end
end D5.S3.Combinatorics.SpectralGraph.CtlnCascade

end

/- D5/S3/Zeros/SeparatedPolynomialRoots.lean -/
section

namespace SeparatedPolynomialSign

open scoped BigOperators Polynomial

/-- A finite geometric tail with decay at least `1 / 512`, including the empty tail. -/
private theorem geometricTail (u : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ t < N, 512 * u (t + 1) ≤ u t) (hterminal : 0 ≤ u N) :
    511 * (∑ t ∈ Finset.range N, u (t + 1)) ≤ u 0 := by
  have telescope (d : ℕ) (hd : d ≤ N) :
      511 * (∑ t ∈ Finset.range d, u (t + 1)) + u d ≤ u 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hnext := hstep d (by omega)
      rw [Finset.sum_range_succ]
      linarith
  linarith [telescope N le_rfl]

/-- On the full scaling interval, the two neighboring terms control the
evaluation up to a signed error of at most `9 / 2044` times the pivot term. -/
private theorem signedEvalEstimate (p : ℝ[X])
    (hc : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (hgap : ∀ j, j + 1 < p.natDegree →
      768 * (p.coeff j / p.coeff (j + 1)) ≤ p.coeff (j + 1) / p.coeff (j + 2))
    (m : ℕ) (hm : m < p.natDegree)
    (α : ℝ) (hαlo : 3 / 4 ≤ α) (hαhi : α ≤ 5 / 4) :
    let r := p.coeff m / p.coeff (m + 1)
    let b := p.coeff m * (α * r) ^ m
    0 < b ∧
      |(-1 : ℝ) ^ m * p.eval (-(α * r)) - (1 - α) * b| ≤ (9 / 2044) * b := by
  let n := p.natDegree
  let c := p.coeff
  let r (j : ℕ) := c j / c (j + 1)
  change ∀ j, j + 1 < n → 768 * r j ≤ r (j + 1) at hgap
  let x := α * r m
  let b (j : ℕ) := c j * x ^ j
  change 0 < b m ∧
    |(-1 : ℝ) ^ m * p.eval (-x) - (1 - α) * b m| ≤ (9 / 2044) * b m

  have r_pos (j : ℕ) (hj : j < n) : 0 < r j :=
    div_pos (hc j hj.le) (hc (j + 1) (by omega))
  have hx : 0 < x := mul_pos (by linarith) (r_pos m hm)
  have b_pos (j : ℕ) (hj : j ≤ n) : 0 < b j :=
    mul_pos (hc j hj) (pow_pos hx j)
  refine ⟨b_pos m hm.le, ?_⟩

  have r_mono (j k : ℕ) (hjk : j ≤ k) (hk : k < n) : r j ≤ r k := by
    induction k with
    | zero =>
      have : j = 0 := by omega
      subst j
      exact le_rfl
    | succ k ih =>
      by_cases he : j = k + 1
      · subst j
        exact le_rfl
      · exact (ih (by omega) (by omega)).trans (by
          have h := hgap k (by omega)
          have hp := r_pos k (by omega)
          linarith)
  have step (j : ℕ) (hj : j < n) : r j * b (j + 1) = x * b j := by
    change (c j / c (j + 1)) * (c (j + 1) * x ^ (j + 1)) = x * (c j * x ^ j)
    rw [← mul_assoc, div_mul_cancel₀ _ (hc (j + 1) (by omega)).ne', pow_succ]
    ring
  have hcentral : b (m + 1) = α * b m := by
    apply mul_left_cancel₀ (r_pos m hm).ne'
    calc
      r m * b (m + 1) = x * b m := step m hm
      _ = r m * (α * b m) := by dsimp [x]; ring
  have hleft (j : ℕ) (hj : j < m) : 512 * b j ≤ b (j + 1) := by
    have hgap' := (hgap j (by omega)).trans (r_mono (j + 1) m (by omega) hm)
    have hrx : 512 * r j ≤ x := by
      have hscale := mul_le_mul_of_nonneg_right hαlo (r_pos m hm).le
      change (3 / 4 : ℝ) * r m ≤ x at hscale
      linarith
    apply le_of_mul_le_mul_left _ (r_pos j (by omega))
    calc
      r j * (512 * b j) = (512 * r j) * b j := by ring
      _ ≤ x * b j := mul_le_mul_of_nonneg_right hrx (b_pos j (by omega)).le
      _ = r j * b (j + 1) := (step j (by omega)).symm
  have hright (j : ℕ) (hmj : m + 1 ≤ j) (hj : j < n) : 512 * b (j + 1) ≤ b j := by
    have hgap' := (hgap m (by omega)).trans (r_mono (m + 1) j hmj hj)
    have hxr : 512 * x ≤ r j := by
      have hscale := mul_le_mul_of_nonneg_right hαhi (r_pos m hm).le
      change x ≤ (5 / 4 : ℝ) * r m at hscale
      have hp := r_pos m hm
      linarith
    apply le_of_mul_le_mul_left _ hx
    calc
      x * (512 * b (j + 1)) = (512 * x) * b (j + 1) := by ring
      _ ≤ r j * b (j + 1) := mul_le_mul_of_nonneg_right hxr (b_pos (j + 1) (by omega)).le
      _ = x * b j := step j hj

  let N := n - (m + 1)
  have hleftSum : 511 * (∑ t ∈ Finset.range m, b (m - 1 - t)) ≤ b m := by
    have h := geometricTail (fun t => b (m - t)) m (by
      intro t ht
      have he : m - 1 - t + 1 = m - t := by omega
      have hs := hleft (m - 1 - t) (by omega)
      rw [he] at hs
      simpa only [Nat.sub_sub, Nat.add_comm] using hs) (by simpa using (b_pos 0 (Nat.zero_le n)).le)
    simpa only [Nat.sub_zero, Nat.sub_sub, Nat.add_comm] using h
  have hrightSum : 511 * (∑ t ∈ Finset.range N, b (m + 2 + t)) ≤ b (m + 1) := by
    have h := geometricTail (fun t => b (m + 1 + t)) N (by
      intro t ht
      rw [← Nat.add_assoc]
      exact hright (m + 1 + t) (by omega) (by dsimp [N] at ht; omega)) (by
      have he : m + 1 + N = n := by dsimp [N]; omega
      rw [he]
      exact (b_pos n le_rfl).le)
    simpa only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm (m + 1) _ 1] using h

  let F (j : ℕ) := c j * (-x) ^ j
  let L := ∑ t ∈ Finset.range m, F (m - 1 - t)
  let R := ∑ t ∈ Finset.range N, F (m + 2 + t)
  have heval : p.eval (-x) = L + F m + F (m + 1) + R := by
    rw [Polynomial.eval_eq_sum_range]
    change ∑ j ∈ Finset.range (n + 1), F j = _
    have hn : n + 1 = (m + 2) + N := by dsimp [N]; omega
    rw [hn, Finset.sum_range_add F, Finset.sum_range_succ, Finset.sum_range_succ,
      ← Finset.sum_range_reflect F m]
  have abs_F (j : ℕ) (hj : j ≤ n) : |F j| = b j := by
    change |c j * (-x) ^ j| = c j * x ^ j
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hx, abs_of_pos (hc j hj)]
  have habsL : |L| ≤ ∑ t ∈ Finset.range m, b (m - 1 - t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro t ht
    exact abs_F _ (by omega)
  have habsR : |R| ≤ ∑ t ∈ Finset.range N, b (m + 2 + t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro t ht
    have ht' := Finset.mem_range.mp ht
    dsimp [N] at ht'
    exact abs_F _ (by omega)
  have htail : 511 * |L + R| ≤ b m + b (m + 1) := by
    linarith [abs_add_le L R]
  have herror : |L + R| ≤ (9 / 2044) * b m := by
    rw [hcentral] at htail
    have hscale := mul_le_mul_of_nonneg_right hαhi (b_pos m hm.le).le
    linarith

  let s := (-1 : ℝ) ^ m
  have abs_s : |s| = 1 := by simp [s, abs_pow]
  have square_s : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow]
    norm_num
  have signed_F (j : ℕ) : F j = (-1 : ℝ) ^ j * b j := by
    change c j * (-x) ^ j = (-1 : ℝ) ^ j * (c j * x ^ j)
    rw [← neg_one_mul x, mul_pow]
    ring
  have hpair : s * (F m + F (m + 1)) = (1 - α) * b m := by
    rw [signed_F m, signed_F (m + 1), pow_succ, hcentral]
    change s * (s * b m + s * (-1) * (α * b m)) = _
    calc
      _ = (s * s) * ((1 - α) * b m) := by ring
      _ = _ := by rw [square_s, one_mul]
  change |s * p.eval (-x) - (1 - α) * b m| ≤ _
  rw [heval, ← hpair]
  have he : s * (L + F m + F (m + 1) + R) - s * (F m + F (m + 1)) =
      s * (L + R) := by ring
  rw [he, abs_mul, abs_s, one_mul]
  exact herror

/-- Positive coefficients with successively separated ratios bracket a root
around the negative of every coefficient ratio. -/
theorem exists_root_Ioo (p : ℝ[X])
    (hc : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (hgap : ∀ j, j + 1 < p.natDegree →
      768 * (p.coeff j / p.coeff (j + 1)) ≤ p.coeff (j + 1) / p.coeff (j + 2))
    (m : ℕ) (hm : m < p.natDegree) :
    let r := p.coeff m / p.coeff (m + 1)
    ∃ z ∈ Set.Ioo (-(5 / 4 : ℝ) * r) (-(3 / 4 : ℝ) * r), p.eval z = 0 := by
  let r := p.coeff m / p.coeff (m + 1)
  let a := -(5 / 4 : ℝ) * r
  let b := -(3 / 4 : ℝ) * r
  let s := (-1 : ℝ) ^ m
  let f (z : ℝ) := s * p.eval z
  change ∃ z ∈ Set.Ioo a b, p.eval z = 0
  have hr : 0 < r := div_pos (hc m hm.le) (hc (m + 1) (by omega))
  have hab : a < b := mul_lt_mul_of_pos_right (by norm_num) hr
  have estimate (α : ℝ) (hlo : 3 / 4 ≤ α) (hhi : α ≤ 5 / 4) :
      let B := p.coeff m * (α * r) ^ m
      |f (-α * r) - (1 - α) * B| < (1 / 4) * B := by
    obtain ⟨hB, hbound⟩ := signedEvalEstimate p hc hgap m hm α hlo hhi
    rw [neg_mul]
    exact hbound.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hB)
  have ha : f a < 0 := by
    have h := (abs_lt.mp (estimate (5 / 4) (by norm_num) le_rfl)).2
    change f a - (1 - (5 / 4 : ℝ)) * (p.coeff m * ((5 / 4 : ℝ) * r) ^ m) <
      (1 / 4 : ℝ) * (p.coeff m * ((5 / 4 : ℝ) * r) ^ m) at h
    linarith
  have hb : 0 < f b := by
    have h := (abs_lt.mp (estimate (3 / 4) le_rfl (by norm_num))).1
    change -((1 / 4 : ℝ) * (p.coeff m * ((3 / 4 : ℝ) * r) ^ m)) <
      f b - (1 - (3 / 4 : ℝ)) * (p.coeff m * ((3 / 4 : ℝ) * r) ^ m) at h
    linarith
  have hf : ContinuousOn f (Set.Icc a b) := continuousOn_const.mul p.continuousOn
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hab.le hf
    (show 0 ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  refine ⟨z, ⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩, ?_⟩
  · intro he
    exact ha.ne (he ▸ hzero)
  · intro he
    exact hb.ne' (he ▸ hzero)
  · exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by norm_num [s]))

end SeparatedPolynomialSign

namespace SeparatedPolynomialFactorization

open scoped BigOperators Polynomial
open Polynomial

private theorem factorization_of_distinct_roots {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] (p : R[X]) (hp : p.Monic) (hdeg : p.natDegree = Fintype.card ι)
    (z : ι → R) (hinj : Function.Injective z) (hzero : ∀ i, p.IsRoot (z i)) :
    p = (∏ i, (X - C (z i))) ∧ p.roots.card = Fintype.card ι ∧ p.roots.Nodup := by
  classical
  let S := Finset.univ.image z
  have hScard : S.card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots hp.ne_zero).mpr (hzero i)
  have hcard_le : p.roots.card ≤ S.val.card := by
    simpa [hdeg, hScard] using card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle hcard_le
  have hcard : p.roots.card = Fintype.card ι := by
    rw [← heq]
    exact hScard
  refine ⟨?_, hcard, heq ▸ S.nodup⟩
  calc
    p = (p.roots.map fun x => X - C x).prod :=
      (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hdeg.symm)).symm
    _ = ∏ x ∈ S, (X - C x) := by rw [← heq]; rfl
    _ = ∏ i, (X - C (z i)) := Finset.prod_image hinj.injOn

/-- One root in each of `k` disjoint sets exhausts the roots of a monic
polynomial of degree `k`, with every root occurring once. -/
theorem exists_factorization_of_disjoint {k : ℕ} (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree = k)
    (s : Fin k → Set ℝ) (hdisjoint : Pairwise fun i j => Disjoint (s i) (s j))
    (hroot : ∀ i, ∃ z ∈ s i, p.IsRoot z) :
    ∃ z : Fin k → ℝ, (∀ i, z i ∈ s i) ∧ Function.Injective z ∧
      p = (∏ i, (X - C (z i))) ∧ p.roots.card = k ∧ p.roots.Nodup := by
  classical
  choose z hz hzero using hroot
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdisjoint hne) (hz i) (hij.symm ▸ hz j)
  refine ⟨z, hz, hinj, ?_⟩
  simpa only [Fintype.card_fin] using
    factorization_of_distinct_roots p hp (by simpa only [Fintype.card_fin] using hdeg)
      z hinj hzero

/-- Strict endpoint sign changes in disjoint intervals give all linear
factors, with one simple root in each interval. -/
theorem exists_factorization_of_sign_intervals {k : ℕ} (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree = k) (a b : Fin k → ℝ)
    (hab : ∀ i, a i < b i)
    (hdisjoint : Pairwise fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hsign : ∀ i, p.eval (a i) * p.eval (b i) < 0) :
    ∃ z : Fin k → ℝ, (∀ i, z i ∈ Set.Ioo (a i) (b i)) ∧ Function.Injective z ∧
      p = (∏ i, (X - C (z i))) ∧ p.roots.card = k ∧ p.roots.Nodup := by
  refine exists_factorization_of_disjoint p hp hdeg (fun i => Set.Ioo (a i) (b i))
    hdisjoint ?_
  intro i
  rcases mul_neg_iff.mp (hsign i) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' (hab i).le p.continuousOn ⟨hb, ha⟩
  · exact intermediate_value_Ioo (hab i).le p.continuousOn ⟨ha, hb⟩

/-- Adjacent positive coefficient ratios separated by a factor of at least
`768` yield a real linear factor in every strict ratio bracket. -/
theorem exists_factorization_of_ratio_gap {k : ℕ} (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree = k)
    (hc : ∀ j ≤ k, 0 < p.coeff j)
    (hgap : ∀ j, j + 1 < k →
      768 * (p.coeff j / p.coeff (j + 1)) ≤ p.coeff (j + 1) / p.coeff (j + 2)) :
    let r (i : Fin k) := p.coeff i / p.coeff (i.val + 1)
    ∃ ρ : Fin k → ℝ, (∀ i, (3 / 4 : ℝ) * r i < ρ i ∧ ρ i < (5 / 4 : ℝ) * r i) ∧
      Function.Injective ρ ∧ p = (∏ i, (X + C (ρ i))) ∧ p.roots.card = k ∧
      p.roots.Nodup := by
  let r (i : Fin k) := p.coeff i / p.coeff (i.val + 1)
  let s (i : Fin k) := Set.Ioo (-(5 / 4 : ℝ) * r i) (-(3 / 4 : ℝ) * r i)
  have hpos (i : Fin k) : 0 < r i :=
    div_pos (hc i i.isLt.le) (hc (i.val + 1) i.isLt)
  have hmono : Monotone r := by
    cases k with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hstep : 768 * r i.castSucc ≤ r i.succ := hgap i (Nat.succ_lt_succ i.isLt)
      linarith [hpos i.castSucc]
  have hordered {i j : Fin k} (hij : i < j) : Disjoint (s i) (s j) := by
    have hij' : i.val + 1 ≤ j.val := hij
    let iNext : Fin k := ⟨i.val + 1, hij'.trans_lt j.isLt⟩
    have hstep : 768 * r i ≤ r iNext := hgap i iNext.isLt
    have hscale : 768 * r i ≤ r j := hstep.trans (hmono (show iNext ≤ j from hij'))
    have hsep : -(3 / 4 : ℝ) * r j ≤ -(5 / 4 : ℝ) * r i := by
      linarith [hpos i]
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (hy.2.trans_le hsep).not_gt hx.1
  have hdisjoint : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hordered h
    · exact (hordered h).symm
  have hroot (i : Fin k) : ∃ z ∈ s i, p.IsRoot z := by
    exact SeparatedPolynomialSign.exists_root_Ioo p (by simpa only [hdeg] using hc)
      (by simpa only [hdeg] using hgap) i (hdeg ▸ i.isLt)
  obtain ⟨z, hz, hinj, hprod, hcard, hnodup⟩ :=
    exists_factorization_of_disjoint p hp hdeg s hdisjoint hroot
  refine ⟨fun i => -z i, ?_, neg_injective.comp hinj, ?_, hcard, hnodup⟩
  · intro i
    have hlo := (hz i).1
    have hhi := (hz i).2
    change -(5 / 4 : ℝ) * r i < z i at hlo
    change z i < -(3 / 4 : ℝ) * r i at hhi
    change (3 / 4 : ℝ) * r i < -z i ∧ -z i < (5 / 4 : ℝ) * r i
    exact ⟨by linarith, by linarith⟩
  · simpa only [C_neg, sub_eq_add_neg] using hprod

/-- The factorization lifts to the even complex polynomial. Each positive
radius contributes the two simple roots `± I * √(ρ i)`. -/
theorem even_lift_factorization {k : ℕ} (p : ℝ[X]) (hp : p.Monic) (hdeg : p.natDegree = k)
    (ρ : Fin k → ℝ) (hpos : ∀ i, 0 < ρ i) (hinj : Function.Injective ρ)
    (hprod : p = ∏ i, (X + C (ρ i))) :
    let E := (p.map Complex.ofRealHom).comp (X ^ 2)
    let z (m : Fin k × Bool) :=
      if m.2 then Complex.I * (Real.sqrt (ρ m.1) : ℂ) else
        -(Complex.I * (Real.sqrt (ρ m.1) : ℂ))
    E = (∏ i, (X ^ 2 + C (ρ i : ℂ))) ∧
      E = (∏ m, (X - C (z m))) ∧ E.roots.card = 2 * k ∧ E.roots.Nodup := by
  let E := (p.map Complex.ofRealHom).comp (X ^ 2)
  let z (m : Fin k × Bool) :=
    if m.2 then Complex.I * (Real.sqrt (ρ m.1) : ℂ) else
      -(Complex.I * (Real.sqrt (ρ m.1) : ℂ))
  have hquadratic : E = ∏ i, (X ^ 2 + C (ρ i : ℂ)) := by
    simp only [E, hprod, Polynomial.map_prod, Polynomial.prod_comp, Polynomial.map_add,
      map_X, map_C, Complex.ofRealHom_eq_coe, add_comp, X_comp, C_comp]
  have hsq (m : Fin k × Bool) : z m ^ 2 = -(ρ m.1 : ℂ) := by
    have hcast : (Real.sqrt (ρ m.1) : ℂ) ^ 2 = (ρ m.1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos m.1).le]
    rcases m with ⟨i, b⟩
    cases b <;> simp [z, mul_pow, Complex.I_sq, hcast]
  have hz_inj : Function.Injective z := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    have hs := congrArg (fun w : ℂ => w ^ 2) hab
    change z (i, a) ^ 2 = z (j, b) ^ 2 at hs
    rw [hsq, hsq] at hs
    have hij : i = j := hinj (Complex.ofReal_injective (neg_injective hs))
    subst j
    have hsqrt := Real.sqrt_pos.mpr (hpos i)
    have him := congrArg Complex.im hab
    cases a <;> cases b <;> simp [z] at him ⊢ <;> linarith
  have hzero (m : Fin k × Bool) : E.IsRoot (z m) := by
    rw [hquadratic, Polynomial.isRoot_prod]
    refine ⟨m.1, Finset.mem_univ _, ?_⟩
    simp [Polynomial.IsRoot, hsq]
  have hmonic : E.Monic := by
    unfold E Monic
    rw [leadingCoeff_comp (by simp), (hp.map _).leadingCoeff,
      (monic_X_pow _).leadingCoeff, one_pow, mul_one]
  have hdegE : E.natDegree = Fintype.card (Fin k × Bool) := by
    simp [E, natDegree_comp, hp.natDegree_map, hdeg, Fintype.card_prod]
  refine ⟨hquadratic, ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm k 2] using
    factorization_of_distinct_roots E hmonic hdegE z hz_inj hzero

end SeparatedPolynomialFactorization

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors.lean -/
section

/-! The even polynomial of the weighted cascade of Liu, arXiv:2612.00072v2, §3. -/

namespace CtlnCascadeFactorization

open scoped BigOperators Polynomial
open Finset Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (levelProduct M R U W₀ cascadeE cascadeE_by_level)

noncomputable section

/-- The ratio of the coefficients at degrees `j` and `j + 1`, for `j < k`. -/
def cascadeScale (k j : ℕ) : ℝ :=
  if j = 0 then (M k : ℝ) else ((j : ℝ) + 1) / j * (U k j : ℝ)

private def suffix (k j : ℕ) : ℝ :=
  ∏ ℓ ∈ Icc j (k - 1), (U k ℓ : ℝ)

private def cascadeCoeff (k j : ℕ) : ℝ :=
  if j = 0 then (k : ℝ) * (M k : ℝ) * suffix k 1 else (k : ℝ) / j * suffix k j

private def Q (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Icc 0 k, C (cascadeCoeff k j) * X ^ j

private theorem M_pos (k : ℕ) : 0 < (M k : ℝ) := by
  have h : 0 < M k := pow_pos (by decide : 0 < R) _
  exact_mod_cast h

private theorem W₀_lower (k : ℕ) : (1024 : ℝ) ≤ (W₀ k : ℝ) := by
  have h : R * 1 ≤ W₀ k := Nat.mul_le_mul_left R (Nat.lcmUpto_pos (k - 1))
  have h' : 1024 ≤ W₀ k := by simpa [R] using h
  exact_mod_cast h'

private theorem U_pos (k j : ℕ) : 0 < (U k j : ℝ) := by
  simp only [U, Nat.cast_mul, Nat.cast_pow]
  exact mul_pos (mul_pos (M_pos k) (by linarith [W₀_lower k]))
    (pow_pos (by norm_num [R]) _)

private theorem U_one (k : ℕ) : (U k 1 : ℝ) = (M k : ℝ) * (W₀ k : ℝ) := by
  simp [U, Nat.cast_mul]

private theorem U_succ (k j : ℕ) (hj : 1 ≤ j) :
    (U k (j + 1) : ℝ) = 1024 * (U k j : ℝ) := by
  have hpow : R ^ j = R ^ (j - 1) * R := by
    rw [← pow_succ, show j - 1 + 1 = j by omega]
  have h : U k (j + 1) = U k j * R := by
    unfold U
    rw [show j + 1 - 1 = j by omega, hpow, ← mul_assoc (M k * W₀ k)]
  rw [h, Nat.cast_mul, show (R : ℝ) = 1024 by norm_num [R]]
  exact mul_comm _ _

private theorem suffix_pos (k j : ℕ) : 0 < suffix k j :=
  Finset.prod_pos fun ℓ _ => U_pos k ℓ

private theorem suffix_step (k j : ℕ) (hj : j < k) :
    suffix k j = (U k j : ℝ) * suffix k (j + 1) := by
  have hIoc : Ioc j (k - 1) = Icc (j + 1) (k - 1) := by
    ext ℓ
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold suffix
  rw [← Finset.Ioc_insert_left (show j ≤ k - 1 by omega),
    Finset.prod_insert Finset.left_notMem_Ioc, hIoc]

private theorem Q_coeff (k j : ℕ) :
    (Q k).coeff j = if j ≤ k then cascadeCoeff k j else 0 := by
  simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    mem_Icc, Nat.zero_le, true_and]

private theorem coeff_zero (k : ℕ) :
    cascadeCoeff k 0 = (k : ℝ) * (M k : ℝ) * suffix k 1 := by
  simp [cascadeCoeff]

private theorem coeff_of_pos (k j : ℕ) (hj : j ≠ 0) :
    cascadeCoeff k j = (k : ℝ) / j * suffix k j := by
  simp [cascadeCoeff, hj]

private theorem coeff_top (k : ℕ) (hk : 3 ≤ k) : cascadeCoeff k k = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [coeff_of_pos k k (by omega)]
  simp [suffix, Finset.Icc_eq_empty_of_lt (show k - 1 < k by omega), hk0]

private theorem Q_monic_degree (k : ℕ) (hk : 3 ≤ k) :
    (Q k).Monic ∧ (Q k).natDegree = k := by
  have hle : (Q k).natDegree ≤ k := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [Q_coeff, if_neg (not_le_of_gt hj)]
  have htop : (Q k).coeff k = 1 := by
    rw [Q_coeff, if_pos le_rfl, coeff_top k hk]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one k hle htop,
    natDegree_eq_of_le_of_coeff_ne_zero hle ?_⟩
  simp [htop]

private theorem Q_coeff_pos (k : ℕ) (hk : 3 ≤ k) (j : ℕ) (hj : j ≤ k) :
    0 < (Q k).coeff j := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Q_coeff, if_pos hj]
  by_cases h : j = 0
  · rw [h, coeff_zero]
    exact mul_pos (mul_pos hkpos (M_pos k)) (suffix_pos k 1)
  · have hjpos : 0 < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    rw [coeff_of_pos k j h]
    exact mul_pos (div_pos hkpos hjpos) (suffix_pos k j)

private theorem Q_ratio (k : ℕ) (hk : 3 ≤ k) (j : ℕ) (hj : j < k) :
    (Q k).coeff j / (Q k).coeff (j + 1) = cascadeScale k j := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Q_coeff k j, if_pos hj.le, Q_coeff k (j + 1), if_pos (by omega : j + 1 ≤ k)]
  by_cases h : j = 0
  · subst j
    change cascadeCoeff k 0 / cascadeCoeff k 1 = cascadeScale k 0
    rw [coeff_zero, coeff_of_pos k 1 (by decide), cascadeScale, if_pos rfl]
    norm_num only [Nat.cast_one, div_one]
    field_simp [hk0, (suffix_pos k 1).ne']
  · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast h
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [coeff_of_pos k j h, coeff_of_pos k (j + 1) (by omega), suffix_step k j hj,
      cascadeScale, if_neg h, Nat.cast_add, Nat.cast_one]
    field_simp [hk0, hj0, hj1, (suffix_pos k (j + 1)).ne']

private theorem scale_gap (k j : ℕ) :
    768 * cascadeScale k j ≤ cascadeScale k (j + 1) := by
  by_cases h : j = 0
  · subst j
    change 768 * cascadeScale k 0 ≤ cascadeScale k 1
    have hW : (2048 : ℝ) ≤ 2 * (W₀ k : ℝ) := by linarith [W₀_lower k]
    calc
      _ = 768 * (M k : ℝ) := by simp [cascadeScale]
      _ ≤ 2048 * (M k : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (M_pos k).le
      _ ≤ (2 * (W₀ k : ℝ)) * (M k : ℝ) :=
        mul_le_mul_of_nonneg_right hW (M_pos k).le
      _ = cascadeScale k 1 := by
        simp only [cascadeScale, if_neg (by decide : (1 : ℕ) ≠ 0), U_one, Nat.cast_one, div_one]
        ring
  · have hj : 1 ≤ j := by omega
    have hnext : j + 1 ≠ 0 := by omega
    have hx : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hx0 : 0 < (j : ℝ) := by linarith
    have hx1 : 0 < (j : ℝ) + 1 := by linarith
    have hgap : 768 * (((j : ℝ) + 1) / j) ≤
        1024 * (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hx0 hx1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (j : ℝ) + 3 by linarith)]
    simp only [cascadeScale, if_neg h, if_neg hnext, Nat.cast_add, Nat.cast_one,
      U_succ k j hj]
    calc
      _ = (768 * (((j : ℝ) + 1) / j)) * (U k j : ℝ) := by ring
      _ ≤ (1024 * (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1))) * (U k j : ℝ) :=
        mul_le_mul_of_nonneg_right hgap (U_pos k j).le
      _ = _ := by ring

private theorem Q_ratio_gap (k : ℕ) (hk : 3 ≤ k) (j : ℕ) (hj : j + 1 < k) :
    768 * ((Q k).coeff j / (Q k).coeff (j + 1)) ≤
      (Q k).coeff (j + 1) / (Q k).coeff (j + 2) := by
  rw [Q_ratio k hk j (by omega), Q_ratio k hk (j + 1) hj]
  exact scale_gap k j

private theorem Q_by_level (k : ℕ) (hk : 3 ≤ k) :
    Q k = X ^ k + (∑ j ∈ Icc 1 (k - 1), C (cascadeCoeff k j) * X ^ j) +
      C (cascadeCoeff k 0) := by
  have hIoc : Ioc 0 k = Icc 1 k := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  have hIco : Ico 1 k = Icc 1 (k - 1) := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  unfold Q
  rw [← Finset.Ioc_insert_left (Nat.zero_le k), Finset.sum_insert Finset.left_notMem_Ioc,
    hIoc, ← Finset.Ico_insert_right (show 1 ≤ k by omega),
    Finset.sum_insert Finset.right_notMem_Ico, hIco, coeff_top k hk]
  simp only [pow_zero, mul_one, map_one, one_mul]
  ac_rfl

private theorem ofReal_suffix (k j : ℕ) (hj : j ≤ k) :
    (suffix k j : ℂ) = levelProduct k (k - j) := by
  unfold suffix levelProduct
  simp only [show k - (k - j) = j by omega, Complex.ofReal_prod, Complex.ofReal_natCast]

private theorem cascadeE_eq_even_lift (k : ℕ) (hk : 3 ≤ k) :
    cascadeE k = ((Q k).map Complex.ofRealHom).comp (X ^ 2) := by
  have hconst : (cascadeCoeff k 0 : ℂ) = (k : ℂ) * M k * levelProduct k (k - 1) := by
    simp only [coeff_zero, Complex.ofReal_mul, ofReal_suffix k 1 (by omega),
      Complex.ofReal_natCast]
  have hmid (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) :
      (cascadeCoeff k j : ℂ) = (k : ℂ) / j * levelProduct k (k - j) := by
    have ⟨hjmin, hjmax⟩ := mem_Icc.mp hj
    simp only [coeff_of_pos k j (by omega), Complex.ofReal_mul, Complex.ofReal_div,
      ofReal_suffix k j (by omega), Complex.ofReal_natCast]
  have hsum :
      (∑ j ∈ Icc 1 (k - 1), C (cascadeCoeff k j : ℂ) * X ^ (2 * j)) =
        ∑ j ∈ Icc 1 (k - 1), C ((k : ℂ) / j * levelProduct k (k - j)) * X ^ (2 * j) :=
    Finset.sum_congr rfl fun j hj => by rw [hmid j hj]
  simp only [cascadeE_by_level, Q_by_level k hk, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_sum, map_X, map_C, Complex.ofRealHom_eq_coe,
    add_comp, pow_comp, X_comp, Polynomial.sum_comp, mul_comp, C_comp, ← pow_mul, hconst, hsum]

/-- The even cascade polynomial factors with one radius in each strict ratio bracket.
Index `i : Fin k` uses the ratio of the coefficients at degrees `i` and `i + 1` in `Q`. -/
private theorem cascadeE_factorization (k : ℕ) (hk : 3 ≤ k) :
    ∃ ρ : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ρ i ∧
        ρ i < (5 / 4 : ℝ) * cascadeScale k i) ∧
      cascadeE k = ∏ i, (X ^ 2 + C (ρ i : ℂ)) := by
  obtain ⟨hmonic, hdeg⟩ := Q_monic_degree k hk
  obtain ⟨ρ, hbracket, hinj, hprod, _, _⟩ :=
    SeparatedPolynomialFactorization.exists_factorization_of_ratio_gap (Q k)
      hmonic hdeg (Q_coeff_pos k hk) (Q_ratio_gap k hk)
  have hpos (i : Fin k) : 0 < ρ i := by
    have hratio : 0 < (Q k).coeff i / (Q k).coeff (i.val + 1) :=
      div_pos (Q_coeff_pos k hk i i.isLt.le)
        (Q_coeff_pos k hk (i.val + 1) i.isLt)
    exact (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hratio).trans (hbracket i).1
  obtain ⟨heven, _, _, _⟩ :=
    SeparatedPolynomialFactorization.even_lift_factorization (Q k) hmonic hdeg ρ hpos hinj hprod
  refine ⟨ρ, ?_, (cascadeE_eq_even_lift k hk).trans heven⟩
  intro i
  simpa only [Q_ratio k hk i i.isLt] using hbracket i

end

end CtlnCascadeFactorization

namespace CtlnCascadeFrequencyBounds

open scoped BigOperators Polynomial
open Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (M R U cascadeE)
open CtlnCascadeFactorization (cascadeScale)

private theorem cascadeScale_pos (k j : ℕ) : 0 < cascadeScale k j := by
  by_cases hj : j = 0
  · simpa [cascadeScale, hj] using CtlnCascadeFactorization.M_pos k
  · rw [cascadeScale, if_neg hj]
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj)
    exact mul_pos (div_pos (by linarith) hjpos) (CtlnCascadeFactorization.U_pos k j)

private theorem cascadeScale_mono (k : ℕ) : Monotone (cascadeScale k) := by
  refine monotone_nat_of_le_succ fun j => ?_
  linarith [cascadeScale_pos k j, CtlnCascadeFactorization.scale_gap k j]

private theorem cascadeScale_bounds (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    (1024 : ℝ) ≤ cascadeScale k i ∧ cascadeScale k i ≤ 2 * (U k (k - 1) : ℝ) := by
  have hM : (1024 : ℝ) ≤ (M k : ℝ) := by
    have hpow : R ≤ M k := by
      unfold M
      exact le_self_pow₀ (by norm_num [R]) (by omega : k - 2 ≠ 0)
    exact_mod_cast (show 1024 ≤ M k from hpow)
  have hfirst : (M k : ℝ) ≤ cascadeScale k i := by
    have h := cascadeScale_mono k (Nat.zero_le i.val)
    rwa [show cascadeScale k 0 = (M k : ℝ) by simp [cascadeScale]] at h
  have hlast : cascadeScale k i ≤ cascadeScale k (k - 1) :=
    cascadeScale_mono k (by have := i.isLt; omega)
  have hlast_pos : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k - 1)
  have hratio : (((k - 1 : ℕ) : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < ((k - 1 : ℕ) : ℝ))).2
    linarith
  refine ⟨hM.trans hfirst, hlast.trans ?_⟩
  rw [cascadeScale, if_neg (by omega : k - 1 ≠ 0)]
  exact mul_le_mul_of_nonneg_right hratio (CtlnCascadeFactorization.U_pos k (k - 1)).le

private theorem quadratic_eq_linear_pair (r : ℝ) (hr : 0 ≤ r) :
    (X ^ 2 + C (r : ℂ) : ℂ[X]) =
      (X - C ((Real.sqrt r : ℂ) * Complex.I)) *
      (X - C (-((Real.sqrt r : ℂ) * Complex.I))) := by
  have hsq : ((Real.sqrt r : ℂ) * Complex.I) ^ 2 = -(r : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr, mul_neg_one]
  calc
    _ = X ^ 2 - C ((Real.sqrt r : ℂ) * Complex.I) ^ 2 := by
      rw [← Polynomial.C_pow, hsq, Polynomial.C_neg, sub_neg_eq_add]
    _ = _ := by
      rw [Polynomial.C_neg]
      ring

/-- The radii from the cascade ratio brackets give positive frequencies and paired linear factors. -/
theorem cascadeE_frequency_bounds (k : ℕ) (hk : 3 ≤ k) :
    ∃ ρ ω : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ρ i ∧
        ρ i < (5 / 4 : ℝ) * cascadeScale k i) ∧
      (∀ i, ω i = Real.sqrt (ρ i) ∧ ω i ^ 2 = ρ i) ∧
      (∀ i, 4 < ω i) ∧
      (∀ (i : Fin k) (hi : i.val + 1 < k), 16 * ω i < ω ⟨i.val + 1, hi⟩) ∧
      (∀ i, ω i ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ∧
      cascadeE k = ∏ i, ((X - C ((ω i : ℂ) * Complex.I)) *
        (X - C (-((ω i : ℂ) * Complex.I)))) := by
  obtain ⟨ρ, hbracket, hfactor⟩ := CtlnCascadeFactorization.cascadeE_factorization k hk
  let ω (i : Fin k) : ℝ := Real.sqrt (ρ i)
  have hρlower (i : Fin k) : 16 < ρ i := by
    linarith [(cascadeScale_bounds k hk i).1, (hbracket i).1]
  have hρpos (i : Fin k) : 0 ≤ ρ i := by linarith [hρlower i]
  have hωnonneg (i : Fin k) : 0 ≤ ω i := Real.sqrt_nonneg _
  have hωsq (i : Fin k) : ω i ^ 2 = ρ i := Real.sq_sqrt (hρpos i)
  refine ⟨ρ, ω, hbracket, fun i => ⟨rfl, hωsq i⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 4) (hωnonneg i)).mp
    rw [hωsq i, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact hρlower i
  · intro i hi
    let j : Fin k := ⟨i.val + 1, hi⟩
    change 16 * ω i < ω j
    have hscale : 768 * cascadeScale k i ≤ cascadeScale k j := CtlnCascadeFactorization.scale_gap k i.val
    have hρgap : 256 * ρ i < ρ j := by
      linarith only [hscale, (hbracket i).2, (hbracket j).1, (cascadeScale_pos k i.val).le]
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num) (hωnonneg i)) (hωnonneg j)).mp
    rwa [mul_pow, hωsq i, hωsq j, show (16 : ℝ) ^ 2 = 256 by norm_num]
  · intro i
    have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
    rw [hωsq i]
    calc
      ρ i ≤ (5 / 2 : ℝ) * (U k (k - 1) : ℝ) := by
        linarith [(hbracket i).2, (cascadeScale_bounds k hk i).2]
      _ ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (CtlnCascadeFactorization.U_pos k (k - 1)).le
  · rw [hfactor]
    exact Finset.prod_congr rfl fun i _ => quadratic_eq_linear_pair (ρ i) (hρpos i)

end CtlnCascadeFrequencyBounds

end

/- D5/S3/Zeros/SeparatedComplexProduct.lean -/
section

namespace SeparatedComplexProduct

open scoped BigOperators

variable {k : ℕ}

/-- The two imaginary centers at frequency `ω i`, with `false` selecting the positive sign. -/
def center (ω : Fin k → ℝ) (p : Fin k × Bool) : ℂ :=
  match p.2 with
  | false => (ω p.1 : ℂ) * Complex.I
  | true => -((ω p.1 : ℂ) * Complex.I)

private theorem center_norm (ω : Fin k → ℝ) (p : Fin k × Bool) :
    ‖center ω p‖ = |ω p.1| := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [center, Complex.norm_real, Real.norm_eq_abs]

private theorem frequency_gap (ω : Fin k → ℝ) (hω : ∀ i, 4 < ω i)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → 16 * ω i < ω j)
    {i j : Fin k} (hij : i < j) : 16 * ω i < ω j := by
  have hmono : StrictMono ω := by
    cases k with
    | zero =>
      intro a
      exact Fin.elim0 a
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      linarith only [hstep a.castSucc a.succ rfl, hω a.castSucc]
  change i.val < j.val at hij
  let next : Fin k := ⟨i.val + 1, by
    have hj := j.isLt
    omega⟩
  have hnext : next ≤ j := by
    change i.val + 1 ≤ j.val
    omega
  exact (hstep i next rfl).trans_le (hmono.monotone hnext)

/-- Distinct signed centers have distance strictly greater than eight. -/
theorem center_separated (ω : Fin k → ℝ) (hω : ∀ i, 4 < ω i)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → 16 * ω i < ω j)
    {p q : Fin k × Bool} (hpq : p ≠ q) : 8 < ‖center ω p - center ω q‖ := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  by_cases hij : i = j
  · subst j
    have him : 8 < |(center ω (i, b) - center ω (i, c)).im| := by
      cases b <;> cases c
      · exact (hpq rfl).elim
      · apply lt_of_lt_of_le _ (le_abs_self _)
        simp only [center, Complex.sub_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]
        linarith only [hω i]
      · apply lt_of_lt_of_le _ (neg_le_abs _)
        simp only [center, Complex.sub_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]
        linarith only [hω i]
      · exact (hpq rfl).elim
    exact him.trans_le (Complex.abs_im_le_norm _)
  · have hi : 0 ≤ ω i := by linarith only [hω i]
    have hj : 0 ≤ ω j := by linarith only [hω j]
    have hd := abs_norm_sub_norm_le (center ω (i, b)) (center ω (j, c))
    rw [center_norm ω (i, b), center_norm ω (j, c)] at hd
    change abs (abs (ω i) - abs (ω j)) ≤ _ at hd
    rw [abs_of_nonneg hi, abs_of_nonneg hj] at hd
    apply lt_of_lt_of_le _ hd
    rcases lt_or_gt_of_ne hij with h | h
    · exact (show 8 < -(ω i - ω j) by
        linarith only [frequency_gap ω hω hstep h, hω i]).trans_le (neg_le_abs _)
    · exact (show 8 < ω i - ω j by
        linarith only [frequency_gap ω hω hstep h, hω j]).trans_le (le_abs_self _)

/-- The real part gives a uniform lower bound on the distance to each signed center. -/
theorem norm_sub_center_ge (ω : Fin k → ℝ) {t : ℂ}
    (ht : t.re ≤ -(1 / (k : ℝ))) (p : Fin k × Bool) :
    1 / (k : ℝ) ≤ ‖t - center ω p‖ := by
  have hre : (center ω p).re = 0 := by
    rcases p with ⟨i, b⟩
    cases b <;> simp [center, Complex.neg_re]
  have hd := Complex.abs_re_le_norm (t - center ω p)
  rw [Complex.sub_re, hre, sub_zero] at hd
  simpa only [neg_neg] using (neg_le_neg ht).trans ((neg_le_abs t.re).trans hd)

private theorem signed_pair (ω : Fin k → ℝ) (t : ℂ) (i : Fin k) :
    (t - center ω (i, true)) * (t - center ω (i, false)) =
      t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ) := by
  change (t - (-((ω i : ℂ) * Complex.I))) * (t - (ω i : ℂ) * Complex.I) = _
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hsquare : ((ω i : ℂ) * Complex.I) ^ 2 = -((ω i ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, hI, mul_neg_one, Complex.ofReal_pow]
  calc
    _ = t ^ 2 - ((ω i : ℂ) * Complex.I) ^ 2 := by ring
    _ = _ := by rw [hsquare, sub_neg_eq_add]

/-- Reindex the quadratic product as a product over all signed centers. -/
theorem prod_sub_center_eq (ω : Fin k → ℝ) (t : ℂ) :
    (∏ p : Fin k × Bool, (t - center ω p)) =
      ∏ i : Fin k, (t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ)) := by
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ =>
    (Fintype.prod_bool (fun b => t - center ω (i, b))).trans (signed_pair ω t i)

/-- At most one quadratic factor requires the distance bound from the real part. -/
theorem norm_prod_lower_bound (hk : 0 < k) (ω : Fin k → ℝ) (L : ℝ)
    (hω : ∀ i, 4 < ω i) (hL : ∀ i, ω i ^ 2 ≤ L)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → 16 * ω i < ω j)
    (t : ℂ) (ht : t.re ≤ -(1 / (k : ℝ))) :
    (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) ≤
      ‖∏ i : Fin k, (t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ))‖ := by
  let i₀ : Fin k := ⟨0, hk⟩
  let factor : Fin k → ℂ := fun i => t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ)
  let weight : Fin k → ℝ := fun i => max (‖t‖ ^ 2) (ω i ^ 2)
  let loss : ℝ := (k : ℝ) ^ 2 * L
  let inBand : Fin k → Prop := fun i => ‖t‖ / 2 ≤ ω i ∧ ω i ≤ 2 * ‖t‖
  have hkReal : 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hkPos : 0 < (k : ℝ) := by linarith only [hkReal]
  have hL₁ : 1 ≤ L := by
    nlinarith only [hω i₀, hL i₀, sq_nonneg (ω i₀ - 4)]
  have hL₀ : 0 ≤ L := by linarith only [hL₁]
  have hloss : 1 ≤ loss := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ loss := mul_le_mul (one_le_pow₀ hkReal) hL₁ (by norm_num) (sq_nonneg _)
  have hpos (i : Fin k) : 0 ≤ ω i := by linarith only [hω i]
  have hnorm (i : Fin k) :
      ‖factor i‖ = ‖t - center ω (i, true)‖ * ‖t - center ω (i, false)‖ := by
    rw [← Complex.norm_mul]
    exact congrArg (fun z : ℂ => ‖z‖) (signed_pair ω t i).symm
  have hfar (i : Fin k) (hi : ¬ inBand i) : weight i ≤ 4 * ‖factor i‖ := by
    have hd (b : Bool) : max ‖t‖ (ω i) / 2 ≤ ‖t - center ω (i, b)‖ := by
      have hrev := abs_norm_sub_norm_le t (center ω (i, b))
      rw [center_norm ω (i, b), abs_of_nonneg (hpos i)] at hrev
      by_cases hleft : ω i < ‖t‖ / 2
      · rw [max_eq_left (by linarith only [hleft, norm_nonneg t])]
        linarith only [hleft, (le_abs_self (‖t‖ - ω i)).trans hrev]
      · have hright : 2 * ‖t‖ < ω i :=
          lt_of_not_ge (fun h => hi ⟨le_of_not_gt hleft, h⟩)
        rw [max_eq_right (by linarith only [hright, norm_nonneg t])]
        linarith only [hright, (neg_le_abs (‖t‖ - ω i)).trans hrev]
    have hmax : weight i = max ‖t‖ (ω i) ^ 2 := by
      dsimp only [weight]
      by_cases h : ‖t‖ ≤ ω i
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg t) h 2)]
      · have h' := le_of_not_ge h
        rw [max_eq_left h', max_eq_left (pow_le_pow_left₀ (hpos i) h' 2)]
    have hhalf : 0 ≤ max ‖t‖ (ω i) / 2 :=
      div_nonneg ((norm_nonneg t).trans (le_max_left _ _)) (by norm_num)
    have hp := mul_le_mul (hd true) (hd false) hhalf (norm_nonneg _)
    rw [hmax, hnorm]
    nlinarith only [hp]
  have hnear (i : Fin k) (hi : inBand i) : weight i ≤ 4 * (loss * ‖factor i‖) := by
    have hsq : (1 / (k : ℝ)) ^ 2 ≤ ‖factor i‖ := by
      rw [hnorm, pow_two]
      exact mul_le_mul (norm_sub_center_ge ω ht (i, true))
        (norm_sub_center_ge ω ht (i, false)) (by positivity) (norm_nonneg _)
    rw [div_pow, one_pow] at hsq
    have hscaled := (div_le_iff₀ (pow_pos hkPos 2)).mp hsq
    have htω : ‖t‖ ≤ 2 * ω i := by linarith only [hi.1]
    have hweight : weight i ≤ 4 * L := by
      apply max_le
      · have hs := pow_le_pow_left₀ (norm_nonneg t) htω 2
        nlinarith only [hs, hL i]
      · nlinarith only [hL i, hL₀]
    calc
      weight i ≤ 4 * L := hweight
      _ ≤ 4 * (loss * ‖factor i‖) := by
        dsimp only [loss]
        nlinarith only [mul_le_mul_of_nonneg_left hscaled hL₀]
  have hband_order {i j : Fin k} (hi : inBand i) (hj : inBand j) (hij : i < j) :
      False := by
    linarith only [frequency_gap ω hω hstep hij, hi.1, hj.2, norm_nonneg t]
  obtain ⟨exceptional, hother⟩ : ∃ j : Fin k, ∀ i, i ≠ j → ¬ inBand i := by
    by_cases h : ∃ j, inBand j
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, fun i hij hi => ?_⟩
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact hband_order hi hj hij
      · exact hband_order hj hi hji
    · -- When every factor is far, the first factor can also absorb the loss.
      exact ⟨i₀, fun i _ hi => h ⟨i, hi⟩⟩
  let scale : Fin k → ℝ := fun i => if i = exceptional then loss else 1
  have hpoint (i : Fin k) : weight i ≤ 4 * (scale i * ‖factor i‖) := by
    by_cases hi : i = exceptional
    · simp only [scale, if_pos hi]
      by_cases hb : inBand i
      · exact hnear i hb
      · have h := mul_nonneg (sub_nonneg.mpr hloss) (norm_nonneg (factor i))
        nlinarith only [hfar i hb, h]
    · simpa only [scale, if_neg hi, one_mul] using hfar i (hother i hi)
  have hscale : (∏ i : Fin k, scale i) = loss := by
    exact Fintype.prod_ite_eq' exceptional (fun _ : Fin k => loss)
  have hprod : (∏ i : Fin k, weight i) ≤ (4 : ℝ) ^ k * (loss * ‖∏ i, factor i‖) := by
    calc
      _ ≤ ∏ i : Fin k, (4 * (scale i * ‖factor i‖)) :=
        Finset.prod_le_prod (fun i _ => (sq_nonneg _).trans (le_max_left _ _))
          (fun i _ => hpoint i)
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, hscale, Complex.norm_prod]
  change (∏ i : Fin k, weight i) / ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) ≤ ‖∏ i, factor i‖
  rw [mul_assoc]
  change (∏ i : Fin k, weight i) / ((4 : ℝ) ^ k * loss) ≤ ‖∏ i, factor i‖
  have hdenom : 0 < (4 : ℝ) ^ k * loss :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hloss)
  exact (div_le_iff₀ hdenom).mpr (by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod)

end SeparatedComplexProduct

namespace SeparatedComplexLogDerivative

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Logarithmic derivative of a finite product of linear factors. -/
theorem derivative_eval_div_eq_sum (c : ι → ℂ) (t : ℂ)
    (hne : ∀ i, t - c i ≠ 0) :
    let E : ℂ[X] := ∏ i, (X - C (c i))
    E.derivative.eval t / E.eval t = ∑ i, 1 / (t - c i) := by
  classical
  dsimp
  simp only [derivative_prod_finset, derivative_X_sub_C, mul_one,
    eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul Finset.univ (fun j => t - c j) hi]
  have hprod : (∏ j ∈ Finset.univ.erase i, (t - c j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  field_simp [hprod, hne i]

/-- The distance from a point in the prescribed half-plane to each center. -/
theorem one_div_le_distance {k : ℕ} (hk : 0 < k) (c t : ℂ)
    (hc : c.re = 0) (ht : t.re ≤ -(1 / (k : ℝ))) :
    1 / (k : ℝ) ≤ ‖t - c‖ := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := Complex.abs_re_le_norm (t - c)
  rw [Complex.sub_re, hc, sub_zero, abs_of_nonpos (by
    linarith [show 0 < 1 / (k : ℝ) by positivity])] at h
  linarith

/-- The reciprocal-distance sum is controlled by a closest center and its complement. -/
theorem norm_sum_reciprocal_lt {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card ι = 2 * k) (c : ι → ℂ) (t : ℂ)
    (hc : ∀ i, (c i).re = 0)
    (hsep : ∀ i j, i ≠ j → 8 < ‖c i - c j‖)
    (ht : t.re ≤ -(1 / (k : ℝ))) :
    ‖∑ i, 1 / (t - c i)‖ < 3 * (k : ℝ) / 2 := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcardpos : 0 < Fintype.card ι := by omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hcardpos
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset ι) (fun j => ‖t - c j‖)
      Finset.univ_nonempty
  have hd (j : ι) : 1 / (k : ℝ) ≤ ‖t - c j‖ :=
    one_div_le_distance hk (c j) t (hc j) ht
  have hdistpos (j : ι) : 0 < ‖t - c j‖ :=
    lt_of_lt_of_le (by positivity) (hd j)
  have hnear : ‖1 / (t - c i)‖ ≤ (k : ℝ) := by
    rw [Complex.norm_div, norm_one, div_le_iff₀ (hdistpos i)]
    have h := (div_le_iff₀ hkR).mp (hd i)
    simpa [mul_comm] using h
  have hfar (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ‖1 / (t - c j)‖ ≤ (1 / 4 : ℝ) := by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have htriangle : ‖c j - c i‖ ≤ ‖t - c i‖ + ‖t - c j‖ := by
      have heq : c j - c i = (t - c i) - (t - c j) := by ring
      rw [heq]
      exact norm_sub_le _ _
    have hfour : 4 < ‖t - c j‖ := by
      linarith [hsep j i hji, hmin j (Finset.mem_univ j)]
    rw [Complex.norm_div, norm_one, div_le_iff₀ (hdistpos j)]
    linarith
  have herase : (Finset.univ.erase i).card = 2 * k - 1 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_univ, hcard]
  have hcount : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    norm_num
  calc
    ‖∑ j, 1 / (t - c j)‖ ≤ ∑ j, ‖1 / (t - c j)‖ :=
      norm_sum_le _ _
    _ = (∑ j ∈ Finset.univ.erase i, ‖1 / (t - c j)‖) +
        ‖1 / (t - c i)‖ := (Finset.sum_erase_add _ _ hi).symm
    _ ≤ (∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ)) + (k : ℝ) :=
      add_le_add (Finset.sum_le_sum hfar) hnear
    _ = (2 * (k : ℝ) - 1) * (1 / 4) + (k : ℝ) := by
      simp [herase, hcount, nsmul_eq_mul]
    _ < 3 * (k : ℝ) / 2 := by linarith

/-- Both bounds for the linear-factor polynomial and its derivative perturbation.
The finite carrier may in particular be `Fin k × Bool`. -/
theorem bounds {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card ι = 2 * k) (c : ι → ℂ) (t : ℂ)
    (hc : ∀ i, (c i).re = 0)
    (hsep : ∀ i j, i ≠ j → 8 < ‖c i - c j‖)
    (ht : t.re ≤ -(1 / (k : ℝ))) :
    let E : ℂ[X] := ∏ i, (X - C (c i))
    let P : ℂ[X] := E + C (1 / (2 * (k : ℂ))) * E.derivative
    ‖E.derivative.eval t / E.eval t‖ < 3 * (k : ℝ) / 2 ∧
      ‖E.eval t‖ / 4 ≤ ‖P.eval t‖ := by
  classical
  dsimp only
  let E : ℂ[X] := ∏ i, (X - C (c i))
  change ‖E.derivative.eval t / E.eval t‖ < 3 * (k : ℝ) / 2 ∧
    ‖E.eval t‖ / 4 ≤ ‖(E + C (1 / (2 * (k : ℂ))) * E.derivative).eval t‖
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hne (i : ι) : t - c i ≠ 0 := by
    have h := one_div_le_distance hk (c i) t (hc i) ht
    intro hz
    rw [hz, norm_zero] at h
    exact (not_le_of_gt (by positivity : 0 < 1 / (k : ℝ))) h
  have hE : E.eval t ≠ 0 := by
    simp only [E, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  have hlog : ‖E.derivative.eval t / E.eval t‖ < 3 * (k : ℝ) / 2 := by
    rw [show E.derivative.eval t / E.eval t = ∑ i, 1 / (t - c i) from
      derivative_eval_div_eq_sum c t hne]
    exact norm_sum_reciprocal_lt hk hcard c t hc hsep ht
  refine ⟨hlog, ?_⟩
  rw [Complex.norm_div, div_lt_iff₀ (norm_pos_iff.mpr hE)] at hlog
  have hnorm : ‖(2 * (k : ℂ))‖ = 2 * (k : ℝ) := by
    simp
  have hpert : ‖1 / (2 * (k : ℂ)) * E.derivative.eval t‖ <
      3 * ‖E.eval t‖ / 4 := by
    rw [Complex.norm_mul, Complex.norm_div, norm_one, hnorm]
    have hrewrite : (1 / (2 * (k : ℝ))) * ‖E.derivative.eval t‖ =
        ‖E.derivative.eval t‖ / (2 * (k : ℝ)) := by ring
    rw [hrewrite, div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
    nlinarith
  simp only [eval_add, eval_mul, eval_C]
  have htriangle := norm_sub_le
    (E.eval t + 1 / (2 * (k : ℂ)) * E.derivative.eval t)
    (1 / (2 * (k : ℂ)) * E.derivative.eval t)
  rw [add_sub_cancel_right] at htriangle
  nlinarith [htriangle, hpert]

end SeparatedComplexLogDerivative

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.lean -/
section

/-!
The separated frequencies bound the denominator on the left half-plane.
For bounded shifts, the forced coordinate identity and the level recurrence
then control every coordinate of the cascade solution.
-/

namespace CtlnCascadeDenominator
open scoped BigOperators Polynomial
open Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (U cascadeE cascadeP)
open CtlnCascadeFactorization (cascadeScale)

/-- The frequencies in the ratio brackets give a denominator bound throughout the left half-plane. -/
theorem cascadeP_denominator_bound (k : ℕ) (hk : 3 ≤ k) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    ∃ ω : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ω i ^ 2 ∧
        ω i ^ 2 < (5 / 4 : ℝ) * cascadeScale k i) ∧
      cascadeE k = (∏ i, (X ^ 2 + C ((ω i ^ 2 : ℝ) : ℂ))) ∧
      ∀ t : ℂ, t.re ≤ -(1 / (k : ℝ)) →
        (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L) ≤
          ‖(cascadeP k).eval t‖ := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  obtain ⟨ρ, ω, hbracket, hsqrt, hω, hgap, hL, hlinear⟩ :=
    CtlnCascadeFrequencyBounds.cascadeE_frequency_bounds k hk
  have hkpos : 0 < k := by omega
  have hstep (i j : Fin k) (hij : j.val = i.val + 1) : 16 * ω i < ω j := by
    have hj := j.isLt
    have hi : i.val + 1 < k := by omega
    have heq : (⟨i.val + 1, hi⟩ : Fin k) = j := Fin.ext hij.symm
    simpa only [heq] using hgap i hi
  let c := SeparatedComplexProduct.center ω
  have hcenters : cascadeE k = ∏ p : Fin k × Bool, (X - C (c p)) := by
    rw [hlinear, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  have hquadratic : cascadeE k = ∏ i, (X ^ 2 + C ((ω i ^ 2 : ℝ) : ℂ)) := by
    rw [hlinear]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsq : ((ω i : ℂ) * Complex.I) ^ 2 = -((ω i ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_neg_one]
    calc
      _ = X ^ 2 - C ((ω i : ℂ) * Complex.I) ^ 2 := by
        rw [Polynomial.C_neg]
        ring
      _ = _ := by rw [← Polynomial.C_pow, hsq, Polynomial.C_neg, sub_neg_eq_add]
  refine ⟨ω, fun i => ?_, hquadratic, ?_⟩
  · rw [(hsqrt i).2]
    exact hbracket i
  · intro t ht
    have heval : (cascadeE k).eval t =
        ∏ i : Fin k, (t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ)) := by
      rw [hcenters]
      simp only [eval_prod, eval_sub, eval_X, eval_C]
      exact SeparatedComplexProduct.prod_sub_center_eq ω t
    have hprod :
        (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) ≤
          ‖(cascadeE k).eval t‖ := by
      rw [heval]
      exact SeparatedComplexProduct.norm_prod_lower_bound hkpos ω L hω hL hstep t ht
    have hcard : Fintype.card (Fin k × Bool) = 2 * k := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
    have hre (p : Fin k × Bool) : (c p).re = 0 := by
      rcases p with ⟨i, b⟩
      cases b <;> simp [c, SeparatedComplexProduct.center, Complex.neg_re]
    have hsep (p q : Fin k × Bool) (hpq : p ≠ q) : 8 < ‖c p - c q‖ :=
      SeparatedComplexProduct.center_separated ω hω hstep hpq
    have hpert : ‖(cascadeE k).eval t‖ / 4 ≤ ‖(cascadeP k).eval t‖ := by
      unfold cascadeP
      rw [hcenters]
      simpa only [one_div] using
        (SeparatedComplexLogDerivative.bounds hkpos hcard c t hre hsep ht).2
    have hdenom :
        (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L = ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) * 4 := by
      rw [pow_succ]
      ring
    rw [hdenom, ← div_div]
    exact (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 4)).trans hpert

end CtlnCascadeDenominator

namespace CtlnCascadeSuffixEstimate
open scoped BigOperators Polynomial
open Finset Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (U cascadeE cascadeP)
open CtlnCascadeFactorization (cascadeScale)

/-- The lower radius bracket suffices to bound every normalized cascade suffix. -/
private theorem normalized_suffix_le (k : ℕ) (hk : 0 < k) (ω : Fin k → ℝ)
    (hbracket : ∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ω i ^ 2)
    (t : ℂ) (ℓ : ℕ) :
    (∏ j ∈ Ioc ℓ (k - 1), ‖(U k j : ℂ) / t ^ 2‖) ≤
      (4 / 3 : ℝ) ^ k * ∏ i : Fin k, max 1 (ω i ^ 2 / ‖t‖ ^ 2) := by
  classical
  let s : Finset ℕ := Ioc ℓ (k - 1)
  let q (i : Fin k) : ℝ := max 1 (ω i ^ 2 / ‖t‖ ^ 2)
  let g (i : Fin k) : ℝ := (4 / 3 : ℝ) * q i
  have hq (i : Fin k) : 1 ≤ q i := le_max_left _ _
  have hg (i : Fin k) : 1 ≤ g i := by
    calc
      1 ≤ (4 / 3 : ℝ) := by norm_num
      _ = (4 / 3 : ℝ) * 1 := (mul_one _).symm
      _ ≤ g i := mul_le_mul_of_nonneg_left (hq i) (by norm_num)
  have hfull : (∏ i : Fin k, g i) = (4 / 3 : ℝ) ^ k * ∏ i : Fin k, q i := by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (∏ j ∈ s, ‖(U k j : ℂ) / t ^ 2‖) ≤ (4 / 3 : ℝ) ^ k * ∏ i : Fin k, q i
  rw [← hfull]
  by_cases hempty : k - 1 ≤ ℓ
  · have hs : s = ∅ := Finset.Ioc_eq_empty_of_le hempty
    rw [hs, Finset.prod_empty]
    exact Finset.one_le_prod fun i _ => hg i
  -- The paper uses the one-based frequency j + 1, which has Fin value j.
  let shift (j : ℕ) : Fin k := if hj : j < k then ⟨j, hj⟩ else ⟨0, hk⟩
  have hbounds {j : ℕ} (hj : j ∈ s) : 0 < j ∧ j < k := by
    have h := Finset.mem_Ioc.mp (show j ∈ Ioc ℓ (k - 1) from hj)
    omega
  have hshift {j : ℕ} (hj : j ∈ s) : (shift j).val = j := by
    simp [shift, (hbounds hj).2]
  have hinj : Set.InjOn shift (↑s : Set ℕ) := by
    intro a ha b hb hab
    calc
      a = (shift a).val := (hshift (Finset.mem_coe.mp ha)).symm
      _ = (shift b).val := congrArg Fin.val hab
      _ = b := hshift (Finset.mem_coe.mp hb)
  have hsub : (∏ j ∈ s, g (shift j)) ≤ ∏ i : Fin k, g i := by
    rw [← Finset.prod_image hinj]
    exact Finset.prod_mono_set_of_one_le hg (Finset.subset_univ _)
  refine le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_) hsub
  intro j hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (hbounds hj).1
  have hratio : (1 : ℝ) ≤ ((j : ℝ) + 1) / (j : ℝ) :=
    (le_div_iff₀ hjpos).2 (by linarith)
  have hscale : (U k j : ℝ) ≤ cascadeScale k j := by
    rw [cascadeScale, if_neg (Nat.ne_of_gt (hbounds hj).1)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg (U k j))
  have hω := hbracket (shift j)
  change (3 / 4 : ℝ) * cascadeScale k (shift j).val < ω (shift j) ^ 2 at hω
  rw [hshift hj] at hω
  have hU : (U k j : ℝ) ≤ (4 / 3 : ℝ) * ω (shift j) ^ 2 := by
    linarith only [hscale, hω]
  calc
    ‖(U k j : ℂ) / t ^ 2‖ = (U k j : ℝ) / ‖t‖ ^ 2 := by
      rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast]
    _ ≤ ((4 / 3 : ℝ) * ω (shift j) ^ 2) / ‖t‖ ^ 2 :=
      div_le_div_of_nonneg_right hU (sq_nonneg ‖t‖)
    _ = (4 / 3 : ℝ) * (ω (shift j) ^ 2 / ‖t‖ ^ 2) := mul_div_assoc _ _ _
    _ ≤ g (shift j) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- The denominator bound and all suffix bounds use the same frequency family. -/
private theorem cascadeP_denominator_and_suffix_bound (k : ℕ) (hk : 3 ≤ k) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    ∃ ω : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ω i ^ 2 ∧
        ω i ^ 2 < (5 / 4 : ℝ) * cascadeScale k i) ∧
      cascadeE k = (∏ i, (X ^ 2 + C ((ω i ^ 2 : ℝ) : ℂ))) ∧
      (∀ t : ℂ, t.re ≤ -(1 / (k : ℝ)) →
        (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L) ≤
          ‖(cascadeP k).eval t‖) ∧
      (∀ (t : ℂ) (ℓ : ℕ),
        (∏ j ∈ Ioc ℓ (k - 1), ‖(U k j : ℂ) / t ^ 2‖) ≤
          (4 / 3 : ℝ) ^ k * ∏ i : Fin k, max 1 (ω i ^ 2 / ‖t‖ ^ 2)) := by
  dsimp only
  obtain ⟨ω, hbracket, hfactor, hdenom⟩ :=
    CtlnCascadeDenominator.cascadeP_denominator_bound k hk
  exact ⟨ω, hbracket, hfactor, hdenom,
    normalized_suffix_le k (by omega) ω (fun i => (hbracket i).1)⟩

end CtlnCascadeSuffixEstimate

namespace CtlnCascadeNodeOneBound
open scoped BigOperators Polynomial
open Finset
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex M R U W₀ cascadeP cascadeShift cascade_resolvent_coordinate nodeOne)

/-- The bound on the vertex-one coordinate of a unit-forced cascade solution for
`t.re ≤ -1 / k` and `‖t‖ ≤ L`. -/
private theorem cascade_resolvent_nodeOne_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ (32 : ℝ) ^ k * L ^ 4 := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  change ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ (32 : ℝ) ^ k * L ^ 4
  intro htL
  let a : ℝ := ‖t‖
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk₁
  have ha_lower : 1 / (k : ℝ) ≤ a := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ a := Complex.abs_re_le_norm t
  -- The half-plane keeps t and every power of its norm away from zero.
  have ha : 0 < a := (div_pos zero_lt_one hkpos).trans_le ha_lower
  have ht_ne : t ≠ 0 := norm_pos_iff.mp ha
  have ha_sq : 0 < a ^ 2 := pow_pos ha _
  have ha_mul : 1 ≤ a * (k : ℝ) := (div_le_iff₀ hkpos).mp ha_lower
  have hinv : ‖t⁻¹‖ ≤ (k : ℝ) := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ ha).2 (by simpa only [mul_comm] using ha_mul)
  have huNat : 0 < U k (k - 1) := by
    unfold U M W₀
    have hR : 0 < R := by norm_num [R]
    exact mul_pos (mul_pos (pow_pos hR _) (mul_pos hR (Nat.lcmUpto_pos _))) (pow_pos hR _)
  have hu : (1 : ℝ) ≤ (U k (k - 1) : ℝ) :=
    by exact_mod_cast (show 1 ≤ U k (k - 1) from huNat)
  have hL : 16 * (k : ℝ) ^ 2 ≤ L := by
    change 16 * (k : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (sq_nonneg (k : ℝ)))
  have hLpos : 0 < L :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (pow_pos hkpos 2)).trans_le hL
  let D : ℝ := (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L
  have hD : 0 < D :=
    mul_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 4) _) (pow_pos hkpos _)) hLpos

  obtain ⟨ω, _, _, hdenom, hsuffix⟩ :=
    CtlnCascadeSuffixEstimate.cascadeP_denominator_and_suffix_bound k hk
  let Q : ℝ := ∏ i : Fin k, max 1 (ω i ^ 2 / a ^ 2)
  have hQ₁ : 1 ≤ Q := Finset.one_le_prod fun _ _ => le_max_left _ _
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one hQ₁
  -- Extract one factor of a² from each of the k denominator factors.
  have hprod : (∏ i : Fin k, max (a ^ 2) (ω i ^ 2)) = a ^ (2 * k) * Q := by
    calc
      _ = ∏ i : Fin k, a ^ 2 * max 1 (ω i ^ 2 / a ^ 2) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        symm
        rw [mul_max_of_nonneg _ _ ha_sq.le, mul_one,
          mul_comm (a ^ 2) (ω i ^ 2 / a ^ 2), div_mul_cancel₀ _ ha_sq.ne']
      _ = a ^ (2 * k) * Q := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul]

  let coefficient : ℂ := (cascadeP k).eval t / t ^ (2 * k - 2)
  let suffix (ℓ : ℕ) : ℂ := ∏ j ∈ Ioc ℓ (k - 1), (U k j : ℂ) / t ^ 2
  let suffixSum : ℂ := ∑ ℓ ∈ Icc 1 (k - 1), suffix ℓ
  let numerator : ℂ := t + (1 + t⁻¹) * suffixSum
  have hcoordinate : coefficient * x (nodeOne k) = numerator :=
    cascade_resolvent_coordinate k hk t ht_ne x hx
  have hcoordinateNorm : ‖coefficient‖ * ‖x (nodeOne k)‖ = ‖numerator‖ := by
    simpa only [Complex.norm_mul] using congrArg (fun z : ℂ => ‖z‖) hcoordinate

  have hdenom' : (a ^ (2 * k) * Q) / D ≤ ‖(cascadeP k).eval t‖ := by
    rw [← hprod]
    exact hdenom t ht
  have ha_pow : 0 < a ^ (2 * k - 2) := pow_pos ha _
  have hcoefficient_mul :
      ‖coefficient‖ * a ^ (2 * k - 2) = ‖(cascadeP k).eval t‖ := by
    dsimp only [coefficient]
    rw [Complex.norm_div, Complex.norm_pow]
    exact div_mul_cancel₀ _ ha_pow.ne'
  have hcoefficient : a ^ 2 * Q ≤ ‖coefficient‖ * D := by
    apply le_of_mul_le_mul_right _ ha_pow
    calc
      (a ^ 2 * Q) * a ^ (2 * k - 2) = a ^ (2 * k) * Q := by
        rw [mul_right_comm, ← pow_add, show 2 + (2 * k - 2) = 2 * k by omega]
      _ ≤ ‖(cascadeP k).eval t‖ * D := (div_le_iff₀ hD).mp hdenom'
      _ = (‖coefficient‖ * a ^ (2 * k - 2)) * D :=
        congrArg (fun r : ℝ => r * D) hcoefficient_mul.symm
      _ = (‖coefficient‖ * D) * a ^ (2 * k - 2) := mul_right_comm _ _ _

  have hterm (ℓ : ℕ) : ‖suffix ℓ‖ ≤ (4 / 3 : ℝ) ^ k * Q := by
    dsimp only [suffix]
    rw [Complex.norm_prod]
    exact hsuffix t ℓ
  have hsum : ‖suffixSum‖ ≤ (k : ℝ) * ((4 / 3 : ℝ) ^ k * Q) := by
    have hcard : ((Icc 1 (k - 1)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show (Icc 1 (k - 1)).card ≤ k by rw [Nat.card_Icc]; omega)
    calc
      ‖suffixSum‖ ≤ ∑ ℓ ∈ Icc 1 (k - 1), ‖suffix ℓ‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ ∈ Icc 1 (k - 1), (4 / 3 : ℝ) ^ k * Q :=
        Finset.sum_le_sum fun ℓ _ => hterm ℓ
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (pow_nonneg (by norm_num) _) hQ.le)
  have hforce : ‖(1 : ℂ) + t⁻¹‖ ≤ 1 + (k : ℝ) := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖t⁻¹‖ := norm_add_le _ _
      _ ≤ _ := by simpa only [norm_one] using add_le_add (le_refl _) hinv
  have hlevels : (1 + (k : ℝ)) * (k : ℝ) ≤ L := by
    refine le_trans ?_ hL
    nlinarith only [mul_nonneg hkpos.le (sub_nonneg.mpr hk₁), sq_nonneg (k : ℝ)]
  have hbase : (4 / 3 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have htwoQ : 1 ≤ (2 : ℝ) ^ k * Q := by
    simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ k)
        hQ₁ zero_le_one (pow_nonneg (by norm_num) _)
  have hnum : ‖numerator‖ ≤ 2 * L * (2 : ℝ) ^ k * Q := by
    have hQbase : 0 ≤ (4 / 3 : ℝ) ^ k * Q :=
      mul_nonneg (pow_nonneg (by norm_num) _) hQ.le
    calc
      ‖numerator‖ ≤ a + ‖(1 : ℂ) + t⁻¹‖ * ‖suffixSum‖ := by
        dsimp only [numerator, a]
        simpa only [Complex.norm_mul] using norm_add_le t ((1 + t⁻¹) * suffixSum)
      _ ≤ L + (1 + (k : ℝ)) * ((k : ℝ) * ((4 / 3 : ℝ) ^ k * Q)) :=
        add_le_add htL (mul_le_mul hforce hsum (norm_nonneg _) (add_nonneg zero_le_one hkpos.le))
      _ = L + ((1 + (k : ℝ)) * (k : ℝ)) * ((4 / 3 : ℝ) ^ k * Q) :=
        congrArg (fun r : ℝ => L + r) (mul_assoc _ _ _).symm
      _ ≤ L + L * ((4 / 3 : ℝ) ^ k * Q) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hlevels hQbase)
      _ ≤ L * ((2 : ℝ) ^ k * Q) + L * ((2 : ℝ) ^ k * Q) := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left htwoQ hLpos.le
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase hQ.le) hLpos.le
      _ = 2 * L * (2 : ℝ) ^ k * Q := by ring

  -- Cancel the common positive frequency product before bounding the inverse radius.
  have hcancel : a ^ 2 * ‖x (nodeOne k)‖ ≤ 2 * L * (2 : ℝ) ^ k * D := by
    apply le_of_mul_le_mul_right _ hQ
    calc
      (a ^ 2 * ‖x (nodeOne k)‖) * Q = (a ^ 2 * Q) * ‖x (nodeOne k)‖ :=
        mul_right_comm _ _ _
      _ ≤ (‖coefficient‖ * D) * ‖x (nodeOne k)‖ :=
        mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _)
      _ = ‖numerator‖ * D := by rw [mul_right_comm, hcoordinateNorm]
      _ ≤ (2 * L * (2 : ℝ) ^ k * Q) * D := mul_le_mul_of_nonneg_right hnum hD.le
      _ = (2 * L * (2 : ℝ) ^ k * D) * Q := mul_right_comm _ _ _
  have ha_inv_sq : 1 ≤ (k : ℝ) ^ 2 * a ^ 2 := by
    have hs := pow_le_pow_left₀ zero_le_one ha_mul 2
    simpa only [one_pow, mul_pow, mul_comm (a ^ 2) ((k : ℝ) ^ 2)] using hs
  have hbudget : 8 * (k : ℝ) ^ 4 ≤ L ^ 2 := by
    have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
      (sq_nonneg (k : ℝ))) hL 2
    nlinarith only [hs, sq_nonneg ((k : ℝ) ^ 2)]
  have hpowers : (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) = 4 * (8 : ℝ) ^ k := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, show (2 : ℝ) * 4 = 8 by norm_num, mul_comm]
  calc
    ‖x (nodeOne k)‖ ≤ ((k : ℝ) ^ 2 * a ^ 2) * ‖x (nodeOne k)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha_inv_sq (norm_nonneg _)
    _ = (k : ℝ) ^ 2 * (a ^ 2 * ‖x (nodeOne k)‖) := mul_assoc _ _ _
    _ ≤ (k : ℝ) ^ 2 * (2 * L * (2 : ℝ) ^ k * D) :=
      mul_le_mul_of_nonneg_left hcancel (sq_nonneg (k : ℝ))
    _ = ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * (2 * (k : ℝ) ^ 4 * L ^ 2) := by
      dsimp only [D]
      ring
    _ = (8 : ℝ) ^ k * ((8 * (k : ℝ) ^ 4) * L ^ 2) := by
      rw [hpowers]
      ring
    _ ≤ (8 : ℝ) ^ k * (L ^ 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbudget (sq_nonneg L))
        (pow_nonneg (by norm_num) _)
    _ = (8 : ℝ) ^ k * L ^ 4 := by ring
    _ ≤ (32 : ℝ) ^ k * L ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (pow_nonneg hLpos.le _)

end CtlnCascadeNodeOneBound

namespace MonotoneRecurrenceBound

/-- Two endpoint bounds control a recurrence whose multiplier norms are nondecreasing.
The recurrence and forcing are needed only on `[2, k - 1]`. -/
private theorem norm_le_of_monotone_recurrence {A : Type*} [SeminormedRing A] [NormMulClass A]
    {k : ℕ} {B : ℝ} {r s f : ℕ → A}
    (hmono : MonotoneOn (fun j => ‖r j‖) (Set.Icc 2 (k - 1)))
    (hrec : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → s j = r j * s (j - 1) + f j)
    (hforcing : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → ‖f j‖ ≤ B)
    (hleft : ‖s 1‖ ≤ B) (hright : ‖s (k - 1)‖ ≤ B) :
    ∀ ⦃j⦄, j ∈ Set.Icc 1 (k - 1) → ‖s j‖ ≤ (k : ℝ) * B := by
  classical
  intro j hj
  obtain ⟨hj_left, hj_right⟩ := Set.mem_Icc.mp hj
  have hB : 0 ≤ B := (norm_nonneg _).trans hleft
  have hfirst_le : 1 ≤ k - 1 := hj_left.trans hj_right
  -- Include the left endpoint even if every recurrence multiplier has norm above one.
  let eligible (i : ℕ) : Prop := i = 1 ∨ (2 ≤ i ∧ ‖r i‖ ≤ 1)
  let m := Nat.findGreatest eligible (k - 1)
  have hfirst : eligible 1 := Or.inl rfl
  have hm_left : 1 ≤ m := Nat.le_findGreatest hfirst_le hfirst
  have hm_right : m ≤ k - 1 := Nat.findGreatest_le (P := eligible) _
  have hm_eligible : eligible m := Nat.findGreatest_spec hfirst_le hfirst
  have hsmall {i : ℕ} (hi : 2 ≤ i) (him : i ≤ m) : ‖r i‖ ≤ 1 := by
    rcases hm_eligible with hm_eq | ⟨hm_two, hm_norm⟩
    · omega
    · exact (hmono ⟨hi, him.trans hm_right⟩ ⟨hm_two, hm_right⟩ him).trans hm_norm
  have hlarge {i : ℕ} (hmi : m < i) (hi : i ≤ k - 1) : 1 < ‖r i‖ := by
    have hnot : ¬ eligible i := Nat.findGreatest_is_greatest hmi hi
    exact lt_of_not_ge (fun h => hnot (Or.inr ⟨by omega, h⟩))
  have hforward_step {i : ℕ} (hi : i ∈ Set.Icc 2 (k - 1)) (hri : ‖r i‖ ≤ 1) :
      ‖s i‖ ≤ ‖s (i - 1)‖ + B := calc
    ‖s i‖ = ‖r i * s (i - 1) + f i‖ := by rw [hrec hi]
    _ ≤ ‖r i‖ * ‖s (i - 1)‖ + ‖f i‖ := by
      simpa only [norm_mul] using norm_add_le (r i * s (i - 1)) (f i)
    _ ≤ ‖s (i - 1)‖ + B :=
      add_le_add (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hri (norm_nonneg (s (i - 1)))) (hforcing hi)
  have hbackward_step {i : ℕ} (hi : i ∈ Set.Icc 2 (k - 1)) (hri : 1 ≤ ‖r i‖) :
      ‖s (i - 1)‖ ≤ ‖s i‖ + B := by
    have heq : s i - f i = r i * s (i - 1) := by
      rw [hrec hi, add_sub_cancel_right]
    calc
      ‖s (i - 1)‖ ≤ ‖r i‖ * ‖s (i - 1)‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hri (norm_nonneg (s (i - 1)))
      _ = ‖s i - f i‖ := by rw [heq, norm_mul]
      _ ≤ ‖s i‖ + B := (norm_sub_le _ _).trans (add_le_add le_rfl (hforcing hi))
  have hforward (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : ‖s i‖ ≤ (i : ℝ) * B := by
    revert him
    refine Nat.le_induction (m := 1) (P := fun n _ => n ≤ m → ‖s n‖ ≤ (n : ℝ) * B)
      ?_ ?_ i hi
    · intro _
      simpa only [Nat.cast_one, one_mul] using hleft
    · intro n hn ih hn_succ
      have hstep := hforward_step
        (i := n + 1) ⟨by omega, hn_succ.trans hm_right⟩ (hsmall (by omega) hn_succ)
      calc
        ‖s (n + 1)‖ ≤ ‖s n‖ + B := by simpa only [Nat.add_sub_cancel] using hstep
        _ ≤ (n : ℝ) * B + B := add_le_add (ih (by omega)) le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * B := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hbackward (i : ℕ) (hi : i ≤ k - 1) (hmi : m ≤ i) :
      ‖s i‖ ≤ ((k - i : ℕ) : ℝ) * B := by
    revert hmi
    refine Nat.decreasingInduction
      (motive := fun n _ => m ≤ n → ‖s n‖ ≤ ((k - n : ℕ) : ℝ) * B) ?_ ?_ hi
    · intro n hn ih hmn
      have hn_succ : n + 1 ≤ k - 1 := hn
      have hstep := hbackward_step
        (i := n + 1) ⟨by omega, hn_succ⟩ (hlarge (by omega) hn_succ).le
      have hdist : k - n = (k - (n + 1)) + 1 := by omega
      calc
        ‖s n‖ ≤ ‖s (n + 1)‖ + B := by simpa only [Nat.add_sub_cancel] using hstep
        _ ≤ ((k - (n + 1) : ℕ) : ℝ) * B + B := add_le_add (ih (by omega)) le_rfl
        _ = ((k - n : ℕ) : ℝ) * B := by
          rw [hdist, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · intro _
      have hdist : k - (k - 1) = 1 := by omega
      simpa only [hdist, Nat.cast_one, one_mul] using hright
  by_cases hjm : j ≤ m
  · exact (hforward j hj_left hjm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hB)
  · exact (hbackward j hj_right (by omega)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k j)) hB)

end MonotoneRecurrenceBound

namespace CtlnCascadeLevelSumBound
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex Nonhub M R U W₀ cascadeShift hub nodeOne)

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (H levelSum shiftedSum mul_H hub_from_nonhub hub_row recurrence_base recurrence_step)

/-- Uniform bound on the unshifted level sums of a unit-forced cascade solution. -/
private theorem cascade_resolvent_levelSum_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    let X : ℝ := (32 : ℝ) ^ k * L ^ 4
    ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  let X : ℝ := (32 : ℝ) ^ k * L ^ 4
  change ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X
  intro htL hxOne
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have htLower : 1 / (k : ℝ) ≤ ‖t‖ := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ ‖t‖ := Complex.abs_re_le_norm t
  have htpos : 0 < ‖t‖ := (div_pos zero_lt_one hkpos).trans_le htLower
  have htne : t ≠ 0 := norm_pos_iff.mp htpos
  have htInv : ‖t⁻¹‖ ≤ (k : ℝ) := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ htpos).2 (by
      simpa only [mul_comm] using (div_le_iff₀ hkpos).mp htLower)

  have hR : (1 : ℝ) ≤ (R : ℝ) := by norm_num [R]
  have hW : (1 : ℝ) ≤ (W₀ k : ℝ) := by
    have hLCM : (1 : ℝ) ≤ (Nat.lcmUpto (k - 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.lcmUpto (k - 1) from Nat.lcmUpto_pos _)
    rw [W₀, Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul hR hLCM zero_le_one (by positivity)
  have hM₁ : (1 : ℝ) ≤ (M k : ℝ) := by
    rw [M, Nat.cast_pow]
    exact one_le_pow₀ hR
  have hMU (j : ℕ) : (M k : ℝ) ≤ (U k j : ℝ) := by
    rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    have hpow : 1 ≤ (R : ℝ) ^ (j - 1) := one_le_pow₀ hR
    have hMW : (M k : ℝ) ≤ (M k : ℝ) * (W₀ k : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (M k : ℝ))
    exact hMW.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ (M k : ℝ) * (W₀ k : ℝ) by positivity))
  have hUmono : Monotone (fun j : ℕ => (U k j : ℝ)) := by
    intro i j hij
    simp only [U, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (show i - 1 ≤ j - 1 by omega))
      (by positivity)
  have hUtop₁ : (1 : ℝ) ≤ (U k (k - 1) : ℝ) := hM₁.trans (hMU _)
  have hUtopL : (U k (k - 1) : ℝ) ≤ L := by
    change (U k (k - 1) : ℝ) ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    have hkSq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 16 * (k : ℝ) ^ 2 by linarith)
        (by positivity : 0 ≤ (U k (k - 1) : ℝ))
  have hUL {j : ℕ} (hj : j ≤ k - 1) : (U k j : ℝ) ≤ L :=
    (hUmono hj).trans hUtopL
  have hML : (M k : ℝ) ≤ L := (hMU _).trans hUtopL
  have hkL : 1 + (k : ℝ) ≤ L := calc
    _ ≤ 16 * (k : ℝ) ^ 2 := by nlinarith only [hk₁, sq_nonneg ((k : ℝ) - 1)]
    _ ≤ L := by
      change 16 * (k : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hUtop₁
        (show 0 ≤ 16 * (k : ℝ) ^ 2 by positivity)
  have hL₁ : 1 ≤ L := by linarith only [hk₁, hkL]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hkL' : (k : ℝ) ≤ L := by linarith only [hkL]
  have hInvL : ‖t⁻¹‖ ≤ L := htInv.trans hkL'
  have hX₁ : 1 ≤ X := by
    change 1 ≤ (32 : ℝ) ^ k * L ^ 4
    simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 32))
        (one_le_pow₀ (n := 4) hL₁) zero_le_one (by positivity)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX₁

  let B : ℝ := 4 * L ^ 5 * X
  let s : ℕ → ℂ := shiftedSum k t 1 x
  let r (j : ℕ) : ℂ := (U k j : ℂ) / t ^ 2
  let f (j : ℕ) : ℂ := (U k j : ℂ) * ((k : ℂ) / j + t⁻¹) * x (nodeOne k) - H t
  have hxNonhub : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = 1 :=
    fun i => congrFun hx (.inr i)
  have hH : ‖H t‖ ≤ L := calc
    ‖H t‖ ≤ 1 + ‖t⁻¹‖ := by
      simpa only [H, norm_one] using norm_add_le (1 : ℂ) t⁻¹
    _ ≤ L := (add_le_add (le_refl _) htInv).trans hkL
  have hLpow (n : ℕ) (hn : 1 ≤ n) : L ≤ L ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ hn
  have hShiftBudget : L ≤ L ^ 5 * X :=
    (hLpow 5 (by decide)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ (pow_nonneg hL₀ 5))
  have hQuadBudget : L ^ 2 * X ≤ L ^ 5 * X :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ (by decide : 2 ≤ 5)) hX₀
  have hBudget₀ : 0 ≤ L ^ 5 * X := mul_nonneg (pow_nonneg hL₀ _) hX₀

  have hmono : MonotoneOn (fun j => ‖r j‖) (Set.Icc 2 (k - 1)) := by
    intro i _ j _ hij
    simp only [r, Complex.norm_div, Complex.norm_natCast, Complex.norm_pow]
    exact div_le_div_of_nonneg_right (hUmono hij) (sq_nonneg ‖t‖)
  have hrec : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → s j = r j * s (j - 1) + f j := by
    intro j hj
    obtain ⟨hj₂, hjTop⟩ := Set.mem_Icc.mp hj
    simpa only [s, r, f, one_mul, add_sub_assoc] using
      recurrence_step k t 1 htne x hxNonhub j ⟨hj₂, by omega⟩
  have hforcing : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → ‖f j‖ ≤ B := by
    intro j hj
    obtain ⟨hj₂, hjTop⟩ := Set.mem_Icc.mp hj
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hratio : ‖(k : ℂ) / j‖ ≤ L := by
      simp only [Complex.norm_div, Complex.norm_natCast]
      exact (div_le_self hkpos.le hj₁).trans hkL'
    have hcoeff : ‖(k : ℂ) / j + t⁻¹‖ ≤ 2 * L := by
      calc
        _ ≤ ‖(k : ℂ) / j‖ + ‖t⁻¹‖ := norm_add_le _ _
        _ ≤ 2 * L := by linarith only [hratio, hInvL]
    have hterm : ‖(U k j : ℂ) * ((k : ℂ) / j + t⁻¹) * x (nodeOne k)‖ ≤
        2 * (L ^ 5 * X) := by
      simp only [Complex.norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (L * (2 * L)) * X :=
          mul_le_mul (mul_le_mul (hUL hjTop) hcoeff (norm_nonneg _) hL₀)
            hxOne (norm_nonneg _) (mul_nonneg hL₀ (by positivity))
        _ = 2 * (L ^ 2 * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQuadBudget (by norm_num)
    calc
      ‖f j‖ ≤ ‖(U k j : ℂ) * ((k : ℂ) / j + t⁻¹) * x (nodeOne k)‖ + ‖H t‖ :=
        norm_sub_le _ _
      _ ≤ B := by
        dsimp only [B]
        linarith only [hterm, hH, hShiftBudget, hBudget₀]

  have hleft : ‖s 1‖ ≤ B := by
    have hbase : s 1 =
        (U k 1 : ℂ) * ((k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2) * x (nodeOne k) -
          H t := by
      simpa only [s, one_mul] using recurrence_base k hk t 1 htne x hxNonhub
    have hbaseExtra : ‖(k : ℂ) * M k / t ^ 2‖ ≤ L ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow]
      simp only [Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow]
      calc
        _ ≤ (L * L) * L ^ 2 :=
          mul_le_mul (mul_le_mul hkL' hML (by positivity) hL₀)
            (pow_le_pow_left₀ (norm_nonneg _) hInvL 2) (sq_nonneg _) (mul_nonneg hL₀ hL₀)
        _ = _ := by ring
    have hcoeff : ‖(k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2‖ ≤ 3 * L ^ 4 := calc
      _ ≤ ‖(k : ℂ) + t⁻¹‖ + ‖(k : ℂ) * M k / t ^ 2‖ := norm_add_le _ _
      _ ≤ (‖(k : ℂ)‖ + ‖t⁻¹‖) + ‖(k : ℂ) * M k / t ^ 2‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ _ := by
        rw [Complex.norm_natCast]
        linarith only [hkL', hInvL, hbaseExtra, hLpow 4 (by decide)]
    have hterm :
        ‖(U k 1 : ℂ) * ((k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2) * x (nodeOne k)‖ ≤
          3 * (L ^ 5 * X) := by
      simp only [Complex.norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (L * (3 * L ^ 4)) * X :=
          mul_le_mul (mul_le_mul (hUL (by omega : 1 ≤ k - 1)) hcoeff (norm_nonneg _) hL₀)
            hxOne (norm_nonneg _) (mul_nonneg hL₀ (by positivity))
        _ = _ := by ring
    rw [hbase]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [B]
    linarith only [hterm, hH, hShiftBudget]

  have hright : ‖s (k - 1)‖ ≤ B := by
    have hrow := hub_row k t x
    rw [congrFun hx (hub k), hub_from_nonhub k t 1 htne x hxNonhub] at hrow
    have htop : s (k - 1) = t - (t + 1) * t * x (nodeOne k) := by
      change levelSum k x (k - 1) - 1 * H t = _
      linear_combination hrow + mul_H t htne
    have htPlus : ‖t + 1‖ ≤ 2 * L := by
      have h := norm_add_le t (1 : ℂ)
      rw [norm_one] at h
      linarith only [h, htL, hL₁]
    have hterm : ‖(t + 1) * t * x (nodeOne k)‖ ≤ 2 * (L ^ 5 * X) := by
      simp only [Complex.norm_mul]
      calc
        _ ≤ ((2 * L) * L) * X :=
          mul_le_mul (mul_le_mul htPlus htL (norm_nonneg _) (by positivity))
            hxOne (norm_nonneg _) (mul_nonneg (by positivity) hL₀)
        _ = 2 * (L ^ 2 * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQuadBudget (by norm_num)
    rw [htop]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [B]
    linarith only [htL, hterm, hShiftBudget, hBudget₀]

  intro ℓ hℓ₁ hℓk
  have hs := MonotoneRecurrenceBound.norm_le_of_monotone_recurrence
    hmono hrec hforcing hleft hright (j := ℓ) ⟨hℓ₁, by omega⟩
  have hUnshift : levelSum k x ℓ = s ℓ + H t := by
    simp only [s, shiftedSum, one_mul, sub_add_cancel]
  have hUnshiftBudget : L ≤ L ^ 6 * X :=
    (hLpow 6 (by decide)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ (pow_nonneg hL₀ 6))
  calc
    ‖levelSum k x ℓ‖ ≤ ‖s ℓ‖ + ‖H t‖ := by rw [hUnshift]; exact norm_add_le _ _
    _ ≤ (k : ℝ) * B + L := add_le_add hs hH
    _ ≤ L * B + L ^ 6 * X := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hkL' (mul_nonneg
          (mul_nonneg (by norm_num) (pow_nonneg hL₀ _)) hX₀)
      · exact hUnshiftBudget
    _ = 5 * L ^ 6 * X := by dsimp only [B]; ring

end CtlnCascadeLevelSumBound

namespace CtlnCascadeCoordinateBounds
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex Nonhub M R U W₀ cascadeShift hub nodeOne nodeTwo nodeThree nodeFour nodeFive)

section

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (tower H levelSum nonhub_base_rows nonhub_tower_rows hub_from_nonhub)

/-- Reconstruct and bound each coordinate from the unit-forced rows. -/
private theorem cascade_coordinate_bound_of_levelSum_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    let X : ℝ := (32 : ℝ) ^ k * L ^ 4
    ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X) →
      ∀ i : CoreIndex k, ‖x i‖ ≤ 9 * L ^ 8 * X := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  let X : ℝ := (32 : ℝ) ^ k * L ^ 4
  change ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X) →
    ∀ i : CoreIndex k, ‖x i‖ ≤ 9 * L ^ 8 * X
  intro htL hxOne hlevels
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have htLower : 1 / (k : ℝ) ≤ ‖t‖ := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ ‖t‖ := Complex.abs_re_le_norm t
  have htpos : 0 < ‖t‖ := (div_pos zero_lt_one hkpos).trans_le htLower
  have htne : t ≠ 0 := norm_pos_iff.mp htpos
  have htInv : ‖t⁻¹‖ ≤ (k : ℝ) := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ htpos).2 (by
      simpa only [mul_comm] using (div_le_iff₀ hkpos).mp htLower)

  have hR : (1 : ℝ) ≤ (R : ℝ) := by norm_num [R]
  have hW : (1 : ℝ) ≤ (W₀ k : ℝ) := by
    have hlcm : (1 : ℝ) ≤ (Nat.lcmUpto (k - 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.lcmUpto (k - 1) from Nat.lcmUpto_pos _)
    rw [W₀, Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul hR hlcm zero_le_one (by positivity)
  have hM : (1 : ℝ) ≤ (M k : ℝ) := by
    rw [M, Nat.cast_pow]
    exact one_le_pow₀ hR
  have hMU : (M k : ℝ) ≤ (U k (k - 1) : ℝ) := by
    rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    have hfactor : (1 : ℝ) ≤ (W₀ k : ℝ) * (R : ℝ) ^ (k - 1 - 1) := by
      simpa only [one_mul] using
        mul_le_mul hW (one_le_pow₀ (n := k - 1 - 1) hR) zero_le_one (by positivity)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (M k : ℝ) by positivity)
  have hU : (1 : ℝ) ≤ (U k (k - 1) : ℝ) := hM.trans hMU
  have hLlarge : 16 * (k : ℝ) ^ 2 ≤ L := by
    change 16 * (k : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU
      (show 0 ≤ 16 * (k : ℝ) ^ 2 by positivity)
  have hkL : (k : ℝ) ≤ L := by
    refine le_trans ?_ hLlarge
    nlinarith only [mul_le_mul_of_nonneg_left hk₁ hkpos.le]
  have hL₁ : 1 ≤ L := hk₁.trans hkL
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hInvL : ‖t⁻¹‖ ≤ L := htInv.trans hkL
  have hML : (M k : ℝ) ≤ L := by
    refine hMU.trans ?_
    change (U k (k - 1) : ℝ) ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    have hs : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 16 * (k : ℝ) ^ 2 by linarith only [hs])
      (show 0 ≤ (U k (k - 1) : ℝ) by positivity)
  have hX₁ : 1 ≤ X := by
    change 1 ≤ (32 : ℝ) ^ k * L ^ 4
    simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 32))
        (one_le_pow₀ (n := 4) hL₁) zero_le_one (by positivity)

  let Y : ℝ := L ^ 6 * X
  have hY₀ : 0 ≤ Y := mul_nonneg (pow_nonneg hL₀ _) (zero_le_one.trans hX₁)
  have hbudget (n : ℕ) (hn : n ≤ 6) : L ^ n * X ≤ Y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hn) (zero_le_one.trans hX₁)
  have hX : X ≤ Y := by simpa only [pow_zero, one_mul] using hbudget 0 (by decide)
  have hLX : L * X ≤ Y := by simpa only [pow_one] using hbudget 1 (by decide)
  have hL : L ≤ Y := (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ hL₀ : L ≤ L * X).trans hLX
  have hY₁ : 1 ≤ Y := hX₁.trans hX
  have hYL : Y ≤ L * Y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL₁ hY₀
  have hLY₀ : 0 ≤ L * Y := mul_nonneg hL₀ hY₀
  have hLYL : L * Y ≤ L * (L * Y) := mul_le_mul_of_nonneg_left hYL hL₀

  -- Cancel the row's factor t and bound the resulting inverse.
  have rowBound {z rhs : ℂ} {B : ℝ} (hrow : t * z = rhs) (hrhs : ‖rhs‖ ≤ B) :
      ‖z‖ ≤ L * B := by
    have hsolve : z = t⁻¹ * rhs := by
      simpa only [← mul_assoc, inv_mul_cancel₀ htne, one_mul] using
        congrArg (fun w : ℂ => t⁻¹ * w) hrow
    rw [hsolve, Complex.norm_mul]
    exact mul_le_mul hInvL hrhs (norm_nonneg _) hL₀

  have hxNonhub : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = 1 :=
    fun i => congrFun hx (.inr i)
  obtain ⟨h₂, h₁, h₅, h₃, h₄⟩ := nonhub_base_rows k t 1 x hxNonhub
  have h₀ := hub_from_nonhub k t 1 htne x hxNonhub
  have hdEq : 1 - x (hub k) = t * x (nodeOne k) - t⁻¹ := by
    rw [h₀, H]
    ring
  have hd : ‖1 - x (hub k)‖ ≤ 2 * Y := calc
    _ ≤ ‖t * x (nodeOne k)‖ + ‖t⁻¹‖ := by rw [hdEq]; exact norm_sub_le _ _
    _ ≤ L * X + L := by
      rw [Complex.norm_mul]
      exact add_le_add (mul_le_mul htL hxOne (norm_nonneg _) hL₀) hInvL
    _ ≤ _ := by linarith only [hLX, hL]
  have hxHub : ‖x (hub k)‖ ≤ 3 * Y := calc
    _ = ‖(1 : ℂ) - (1 - x (hub k))‖ := by rw [sub_sub_cancel]
    _ ≤ 1 + ‖1 - x (hub k)‖ := by
      simpa only [norm_one] using norm_sub_le (1 : ℂ) (1 - x (hub k))
    _ ≤ _ := by linarith only [hd, hY₁]
  have hxTwo : ‖x (nodeTwo k)‖ ≤ Y := by
    have hb := rowBound h₂ (by rw [norm_one] : ‖(1 : ℂ)‖ ≤ 1)
    rw [mul_one] at hb
    exact hb.trans hL
  have hmass : ‖(M k : ℂ) * x (nodeOne k)‖ ≤ L * X := by
    rw [Complex.norm_mul, Complex.norm_natCast]
    exact mul_le_mul hML hxOne (norm_nonneg _) hL₀
  have hxFive : ‖x (nodeFive k)‖ ≤ 2 * Y := by
    have hrow : t * x (nodeFive k) = 1 + (M k : ℂ) * x (nodeOne k) := by
      linear_combination h₅
    have hrhs : ‖1 + (M k : ℂ) * x (nodeOne k)‖ ≤ 2 * (L * X) := calc
      _ ≤ 1 + ‖(M k : ℂ) * x (nodeOne k)‖ := by
        simpa only [norm_one] using norm_add_le (1 : ℂ) ((M k : ℂ) * x (nodeOne k))
      _ ≤ _ := by
        have hone : 1 ≤ L * X := hL₁.trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ hL₀)
        linarith only [hmass, hone]
    calc
      _ ≤ L * (2 * (L * X)) := rowBound hrow hrhs
      _ = 2 * (L ^ 2 * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget 2 (by decide)) (by norm_num)

  -- The remaining rows have right-hand sides of the form 1 - x(hub) + v.
  have addRowBound {z v : ℂ} {B : ℝ} (hrow : t * z = (1 - x (hub k)) + v)
      (hv : ‖v‖ ≤ B) : ‖z‖ ≤ L * (2 * Y + B) :=
    rowBound hrow ((norm_add_le _ _).trans (add_le_add hd hv))
  have hxThree : ‖x (nodeThree k)‖ ≤ 7 * (L * Y) := calc
    _ ≤ L * (2 * Y + 2 * Y) := addRowBound (by linear_combination h₃) hxFive
    _ = 4 * (L * Y) := by ring
    _ ≤ _ := by linarith only [hLY₀]
  have hxFour : ‖x (nodeFour k)‖ ≤ 7 * (L * Y) := by
    have hrow : t * x (nodeFour k) =
        (1 - x (hub k)) + ((M k : ℂ) * x (nodeOne k) + x (nodeFive k)) := by
      linear_combination h₄
    have hrhs : ‖(M k : ℂ) * x (nodeOne k) + x (nodeFive k)‖ ≤ 3 * Y := calc
      _ ≤ ‖(M k : ℂ) * x (nodeOne k)‖ + ‖x (nodeFive k)‖ := norm_add_le _ _
      _ ≤ Y + 2 * Y := add_le_add (hmass.trans hLX) hxFive
      _ = _ := by ring
    calc
      _ ≤ L * (2 * Y + 3 * Y) := addRowBound hrow hrhs
      _ = 5 * (L * Y) := by ring
      _ ≤ _ := by linarith only [hLY₀]

  have hsmall (z : ℂ) (hz : ‖z‖ ≤ 7 * (L * Y)) : ‖z‖ ≤ 9 * (L * (L * Y)) := by
    linarith only [hz, hLY₀, hLYL]
  have hsmallY (z : ℂ) (hz : ‖z‖ ≤ 3 * Y) : ‖z‖ ≤ 9 * (L * (L * Y)) :=
    hsmall z (by linarith only [hz, hYL, hLY₀])

  intro i
  have htarget : 9 * L ^ 8 * X = 9 * (L * (L * Y)) := by dsimp only [Y]; ring
  rw [htarget]
  rcases i with u | i
  · cases u
    exact hsmallY _ hxHub
  rcases i with i | ⟨j, q⟩
  · fin_cases i
    · exact hsmallY _ (hxTwo.trans (by linarith only [hY₀]))
    · exact hsmallY _ ((hxOne.trans hX).trans (by linarith only [hY₀]))
    · exact hsmallY _ (hxFive.trans (by linarith only [hY₀]))
    · exact hsmall _ hxThree
    · exact hsmall _ hxFour
  · obtain ⟨hP, hB, hA⟩ := nonhub_tower_rows k t 1 x hxNonhub j
    have hxP : x (tower k j 0) = x (nodeOne k) := by
      apply mul_left_cancel₀ htne
      linear_combination hP - h₁
    have hj := j.isLt
    have hprev : ‖levelSum k x (j.val + 1)‖ ≤ 5 * Y := by
      simpa only [Y, mul_assoc] using hlevels (j.val + 1) (by omega) (by omega)
    have hxB : ‖x (tower k j 1)‖ ≤ 7 * (L * Y) := calc
      _ ≤ L * (2 * Y + 5 * Y) := addRowBound (by linear_combination hB) hprev
      _ = _ := by ring
    have hxA : ‖x (tower k j 2)‖ ≤ 9 * (L * (L * Y)) := calc
      _ ≤ L * (2 * Y + 7 * (L * Y)) := addRowBound (by linear_combination hA) hxB
      _ ≤ L * (9 * (L * Y)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hYL]) hL₀
      _ = _ := by ring
    fin_cases q
    · change ‖x (tower k j 0)‖ ≤ _
      rw [hxP]
      exact hsmallY _ ((hxOne.trans hX).trans (by linarith only [hY₀]))
    · exact hsmall _ hxB
    · exact hxA

end

/-- All core coordinates of the unit-forced solution satisfy the same resolvent bound. -/
theorem cascade_resolvent_coordinate_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    let X : ℝ := (32 : ℝ) ^ k * L ^ 4
    ‖t‖ ≤ L → ∀ i : CoreIndex k, ‖x i‖ ≤ 9 * L ^ 8 * X := by
  dsimp only
  intro htL
  have hxOne := CtlnCascadeNodeOneBound.cascade_resolvent_nodeOne_bound k hk t ht x hx htL
  exact cascade_coordinate_bound_of_levelSum_bound k hk t ht x hx htL hxOne
    (CtlnCascadeLevelSumBound.cascade_resolvent_levelSum_bound k hk t ht x hx htL hxOne)

end CtlnCascadeCoordinateBounds

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.lean -/
section

/-!
A row bound controls the resolvent at large shifts. Together with the
bounded-shift estimates, it gives a uniform bound for the weighted scalar
in the padded quotient. The exponential size estimates give integer
padding of every target size above the stated threshold.
-/

namespace CtlnCascadeRowWeightBounds
open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade

private theorem hit_zero_or_one {k : ℕ} (a j : CoreIndex k) :
    hit a j = 0 ∨ hit a j = 1 := by
  by_cases h : j = a
  · exact Or.inr (by simp [hit, h])
  · exact Or.inl (by simp [hit, h])

private theorem hit_add_zero_or_one {k : ℕ} {a b j : CoreIndex k} (hab : a ≠ b) :
    hit a j + hit b j = 0 ∨ hit a j + hit b j = 1 := by
  by_cases h : j = a
  · subst j
    exact Or.inr (by simp [hit, hab])
  · simpa only [hit, if_neg h, zero_add] using hit_zero_or_one b j

private theorem nodeA_ne_nodeP (k ℓ : ℕ) : nodeA k ℓ ≠ nodeP k ℓ := by
  by_cases h : 2 ≤ ℓ ∧ ℓ < k
  · simp [nodeA, nodeP, h, tower]
  · simp [nodeA, nodeP, h, nodeFour, nodeThree, base]

/-- Every entry of the cascade non-edge matrix is zero or one. -/
theorem nonedge_zero_or_one (k : ℕ) (i j : CoreIndex k) :
    nonedge k i j = 0 ∨ nonedge k i j = 1 := by
  rcases i with ⟨⟩ | (i | ⟨i, q⟩)
  · simpa only [nonedge, Matrix.of_apply] using
      hit_add_zero_or_one (j := j) (nodeA_ne_nodeP k (k - 1))
  · fin_cases i
    · simpa [nonedge] using hit_zero_or_one (hub k) j
    · simpa [nonedge] using hit_zero_or_one (nodeTwo k) j
    · simpa [nonedge] using
        hit_add_zero_or_one (j := j) (show hub k ≠ nodeOne k by simp [hub, nodeOne, base])
    · simpa [nonedge] using hit_zero_or_one (nodeFive k) j
    · simpa [nonedge] using
        hit_add_zero_or_one (j := j) (show nodeOne k ≠ nodeFive k by simp [nodeOne, nodeFive, base])
  · fin_cases q
    · simpa [nonedge] using hit_zero_or_one (nodeTwo k) j
    · simpa [nonedge] using hit_add_zero_or_one (j := j) (nodeA_ne_nodeP k (i.val + 1))
    · simpa [nonedge] using hit_zero_or_one (tower k i 1) j

/-- A cascade entry is bounded by its column weight plus the hub indicator. -/
private theorem cascadeT_entry_norm_le (k : ℕ) (_hk : 3 ≤ k) (i j : CoreIndex k) :
    ‖cascadeT k i j‖ ≤ (weight k j : ℝ) + (if j = hub k then 1 else 0) := by
  have hweight : ‖nonedge k i j * (weight k j : ℂ)‖ ≤ (weight k j : ℝ) := by
    rcases nonedge_zero_or_one k i j with h | h
    · rw [h, zero_mul, norm_zero]
      exact Nat.cast_nonneg _
    · rw [h, one_mul, Complex.norm_natCast]
  have hhub : ‖hit (hub k) j‖ = (if j = hub k then 1 else 0 : ℝ) := by
    by_cases h : j = hub k <;> simp [hit, h]
  calc
    ‖cascadeT k i j‖ ≤ ‖nonedge k i j * (weight k j : ℂ)‖ + ‖hit (hub k) j‖ :=
      norm_sub_le _ _
    _ ≤ (weight k j : ℝ) + (if j = hub k then 1 else 0) := by
      rw [← hhub]
      exact add_le_add hweight le_rfl

/-- With `S` the total natural-valued weight, every row has sum of norms at most `S + 1`. -/
private theorem cascadeT_row_norm_sum_le (k : ℕ) (hk : 3 ≤ k) (i : CoreIndex k) :
    (∑ j : CoreIndex k, ‖cascadeT k i j‖) ≤
      ((∑ j : CoreIndex k, weight k j : ℕ) : ℝ) + 1 := by
  calc
    _ ≤ ∑ j : CoreIndex k, ((weight k j : ℝ) + (if j = hub k then 1 else 0)) :=
      Finset.sum_le_sum (fun j _ => cascadeT_entry_norm_le k hk i j)
    _ = _ := by simp [Finset.sum_add_distrib, Nat.cast_sum]

end CtlnCascadeRowWeightBounds

namespace CtlnLargeRadiusResolvent
open Matrix

/-- A solution of the shifted system with right-hand side one is bounded by
`2 / ‖t‖` in every coordinate when `‖t‖` is at least twice the row-sum bound. -/
private theorem norm_mul_norm_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (z : ι → ℂ) (t : ℂ) (D : ℝ)
    (hsolve : (t • (1 : Matrix ι ι ℂ) - T) *ᵥ z = (1 : ι → ℂ))
    (hrows : ∀ i, (∑ j, ‖T i j‖) ≤ D)
    (hradius : 2 * D ≤ ‖t‖) (ht : 0 < ‖t‖) (i : ι) :
    ‖t‖ * ‖z i‖ ≤ 2 := by
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    ⟨i, Finset.mem_univ i⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsolve
  have hcoord := congrFun hsolve k
  change t * z k - (T *ᵥ z) k = 1 at hcoord
  have hrow : ‖(T *ᵥ z) k‖ ≤ D * ‖z k‖ := by
    unfold Matrix.mulVec dotProduct
    calc
      ‖∑ j, T k j * z j‖ ≤ ∑ j, ‖T k j * z j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖T k j‖ * ‖z k‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j, ‖T k j‖) * ‖z k‖ := Finset.sum_mul .. |>.symm
      _ ≤ D * ‖z k‖ := mul_le_mul_of_nonneg_right (hrows k) (norm_nonneg _)
  have hmaxRow : ‖t‖ * ‖z k‖ ≤ 1 + D * ‖z k‖ := by
    calc
      ‖t‖ * ‖z k‖ = ‖t * z k‖ := (norm_mul _ _).symm
      _ = ‖1 + (T *ᵥ z) k‖ := congrArg (fun x : ℂ => ‖x‖) (sub_eq_iff_eq_add.mp hcoord)
      _ ≤ ‖(1 : ℂ)‖ + ‖(T *ᵥ z) k‖ := norm_add_le _ _
      _ ≤ 1 + D * ‖z k‖ := by
        simpa only [norm_one, add_comm] using add_le_add_left hrow 1
  have hscaledRadius := mul_le_mul_of_nonneg_right hradius (norm_nonneg (z k))
  calc
    ‖t‖ * ‖z i‖ ≤ ‖t‖ * ‖z k‖ :=
      mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) ht.le
    _ ≤ 2 := by linarith only [hmaxRow, hscaledRadius]

end CtlnLargeRadiusResolvent

namespace CtlnCascadeUniformResolvent
open Matrix
open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex Nonhub R M W₀ U weight cascadeT cascadeShift cascadeP cascade_charpoly)

/-- The radius covers twice the row-sum bound obtained from the total core weight. -/
private theorem two_mul_weight_sum_add_one_le (k : ℕ) (hk : 3 ≤ k) :
    2 * (((∑ i : CoreIndex k, weight k i : ℕ) : ℝ) + 1) ≤
      16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) := by
  classical
  let u := U k (k - 1)
  have hk₁ : 1 ≤ k := by omega
  have hR : 1 ≤ R := by norm_num [R]
  have hM : 1 ≤ M k := by
    unfold M
    exact one_le_pow₀ hR
  have hW : 1 ≤ W₀ k := by
    unfold W₀
    exact one_le_mul_of_one_le_of_one_le hR (Nat.lcmUpto_pos _)
  have hbase : M k * W₀ k ≤ u := by
    change M k * W₀ k ≤ (M k * W₀ k) * R ^ (k - 1 - 1)
    exact le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hR)
  have hMle : M k ≤ u := (le_mul_of_one_le_right (Nat.zero_le _) hW).trans hbase
  have hWle : W₀ k ≤ u := (le_mul_of_one_le_left (Nat.zero_le _) hM).trans hbase
  have hu : 1 ≤ u := hM.trans hMle
  have hkU : u ≤ k * u := le_mul_of_one_le_left (Nat.zero_le _) hk₁
  have hU (j : ℕ) (hj : j ≤ k - 1) : U k j ≤ u := by
    change M k * W₀ k * R ^ (j - 1) ≤ M k * W₀ k * R ^ (k - 1 - 1)
    exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hR (by omega))
  have hweight (i : CoreIndex k) : weight k i ≤ k * u := by
    rcases i with ⟨⟩ | (i | ⟨j, q⟩)
    · exact hu.trans hkU
    · by_cases hOne : i = 1
      · simpa only [weight, if_pos hOne] using hMle.trans hkU
      by_cases hThree : i = 3
      · simp only [weight, if_neg hOne, if_pos hThree]
        calc
          (k * M k - 1) * W₀ k ≤ (k * M k) * W₀ k :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = k * (M k * W₀ k) := Nat.mul_assoc _ _ _
          _ ≤ k * u := Nat.mul_le_mul_left _ hbase
      by_cases hFour : i = 4
      · simpa only [weight, if_neg hOne, if_neg hThree, if_pos hFour]
          using hWle.trans hkU
      · simpa only [weight, if_neg hOne, if_neg hThree, if_neg hFour]
          using hu.trans hkU
    · let ℓ := j.val + 2
      have hℓ : ℓ ≤ k - 1 := by
        have hj := j.isLt
        dsimp only [ℓ]
        omega
      change (if q = 0 then (k - ℓ) * (U k ℓ / ℓ) else if q = 1 then 1 else U k ℓ) ≤ k * u
      by_cases hP : q = 0
      · rw [if_pos hP]
        exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.div_le_self _ _).trans (hU ℓ hℓ))
      by_cases hB : q = 1
      · simpa only [if_neg hP, if_pos hB] using hu.trans hkU
      · simpa only [if_neg hP, if_neg hB] using (hU ℓ hℓ).trans hkU
  have hcard : Fintype.card (CoreIndex k) = 3 * k := by
    simp only [CoreIndex, Nonhub, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_fin]
    omega
  have hsum : (∑ i : CoreIndex k, weight k i) ≤ 3 * k ^ 2 * u := by
    calc
      (∑ i : CoreIndex k, weight k i) ≤ ∑ _i : CoreIndex k, k * u :=
        Finset.sum_le_sum fun i _ => hweight i
      _ = 3 * k ^ 2 * u := by
        rw [Finset.sum_const, Finset.card_univ, hcard, Nat.nsmul_eq_mul]
        ring
  have hku : 1 ≤ k ^ 2 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) hu
  have hsize : 2 * ((∑ i : CoreIndex k, weight k i) + 1) ≤ 16 * k ^ 2 * u := by
    rw [Nat.mul_assoc 3] at hsum
    rw [Nat.mul_assoc 16]
    omega
  exact_mod_cast hsize

/-- The actual cascade pencil is invertible on `Re t ≤ -1/k`. For its solution `z` with
right-hand side one, the weighted scalar `‖t * (w ⬝ᵥ z)‖` is strictly below the clone weight
whenever `K ≥ 10 * 32^k * L^14`. -/
theorem cascade_uniform_resolvent (k : ℕ) (hk : 3 ≤ k) (K : ℝ) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    10 * (32 : ℝ) ^ k * L ^ 14 ≤ K →
      ∀ t : ℂ, t.re ≤ -(1 / (k : ℝ)) →
        (cascadeShift k t).det ≠ 0 ∧
          ‖t * ((fun i : CoreIndex k => (weight k i : ℂ)) ⬝ᵥ
            ((cascadeShift k t)⁻¹ *ᵥ (1 : CoreIndex k → ℂ)))‖ < K := by
  classical
  intro L hK t ht
  let S : ℝ := ((∑ i : CoreIndex k, weight k i : ℕ) : ℝ)
  let X : ℝ := (32 : ℝ) ^ k * L ^ 4
  have hsize : 2 * (S + 1) ≤ L := two_mul_weight_sum_add_one_le k hk
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hSL : S ≤ L := by linarith only [hsize, hS]
  have hL₁ : 1 ≤ L := by linarith only [hsize, hS]
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htLower : 1 / (k : ℝ) ≤ ‖t‖ := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ ‖t‖ := Complex.abs_re_le_norm t
  have htpos : 0 < ‖t‖ := (div_pos zero_lt_one hkpos).trans_le htLower
  have htne : t ≠ 0 := norm_pos_iff.mp htpos
  obtain ⟨ω, _hbrackets, _hfactor, hdenom⟩ :=
    CtlnCascadeDenominator.cascadeP_denominator_bound k hk
  have hprod : 0 < ∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2) :=
    Finset.prod_pos fun i _ => (pow_pos htpos 2).trans_le (le_max_left _ (ω i ^ 2))
  have hdenom_pos : 0 < (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L :=
    mul_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos hkpos _)) hL
  have hP : (cascadeP k).eval t ≠ 0 :=
    norm_pos_iff.mp ((div_pos hprod hdenom_pos).trans_le (hdenom t ht))
  have hdet : (cascadeShift k t).det ≠ 0 := by
    rw [cascadeShift, ← Matrix.eval_charpoly, cascade_charpoly k hk,
      Polynomial.eval_mul, Polynomial.eval_X_pow]
    exact mul_ne_zero (pow_ne_zero _ htne) hP
  refine ⟨hdet, ?_⟩
  let z := (cascadeShift k t)⁻¹ *ᵥ (1 : CoreIndex k → ℂ)
  change ‖t * ((fun i : CoreIndex k => (weight k i : ℂ)) ⬝ᵥ z)‖ < K
  have hsolve : cascadeShift k t *ᵥ z = (1 : CoreIndex k → ℂ) := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hscaled (i : CoreIndex k) : ‖t‖ * ‖z i‖ ≤ 9 * L ^ 9 * X := by
    by_cases htL : ‖t‖ ≤ L
    · have hcoord : ‖z i‖ ≤ 9 * L ^ 8 * X :=
        CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound k hk t ht z hsolve htL i
      calc
        _ ≤ L * (9 * L ^ 8 * X) := mul_le_mul htL hcoord (norm_nonneg _) hL.le
        _ = _ := by ring
    · have hsolve' : (t • (1 : Matrix (CoreIndex k) (CoreIndex k) ℂ) - cascadeT k) *ᵥ z =
          (1 : CoreIndex k → ℂ) := by
        simpa only [cascadeShift, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hsolve
      have hradius : 2 * (S + 1) ≤ ‖t‖ := hsize.trans (le_of_lt (lt_of_not_ge htL))
      have hlarge : ‖t‖ * ‖z i‖ ≤ 2 :=
        CtlnLargeRadiusResolvent.norm_mul_norm_le_two (cascadeT k) z t (S + 1) hsolve'
          (CtlnCascadeRowWeightBounds.cascadeT_row_norm_sum_le k hk) hradius htpos i
      have hX₁ : 1 ≤ X :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 32))
          (one_le_pow₀ hL₁)
      calc
        _ ≤ 2 := hlarge
        _ ≤ 9 := by norm_num
        _ ≤ 9 * L ^ 9 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL₁)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hX₁
  calc
    ‖t * ((fun i : CoreIndex k => (weight k i : ℂ)) ⬝ᵥ z)‖ =
        ‖t‖ * ‖∑ i : CoreIndex k, (weight k i : ℂ) * z i‖ := by rw [norm_mul, dotProduct]
    _ ≤ ‖t‖ * ∑ i : CoreIndex k, ‖(weight k i : ℂ) * z i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ S * (9 * L ^ 9 * X) := by
      dsimp only [S]
      rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ = (weight k i : ℝ) * (‖t‖ * ‖z i‖) := by
          rw [norm_mul, Complex.norm_natCast]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (hscaled i) (Nat.cast_nonneg _)
    _ ≤ L * (9 * L ^ 9 * X) := mul_le_mul_of_nonneg_right hSL (by positivity)
    _ = 9 * (32 : ℝ) ^ k * L ^ 14 := by dsimp only [X]; ring
    _ < 10 * (32 : ℝ) ^ k * L ^ 14 := by
      simpa only [mul_assoc] using
        mul_lt_mul_of_pos_right (by norm_num : (9 : ℝ) < 10)
          (show 0 < (32 : ℝ) ^ k * L ^ 14 by positivity)
    _ ≤ K := hK

end CtlnCascadeUniformResolvent

namespace CtlnCascadeExponentialSize
open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade

def L (k : ℕ) : ℕ := 16 * k ^ 2 * U k (k - 1)

def S (k : ℕ) : ℕ := ∑ i : CoreIndex k, weight k i

private theorem lcmUpto_le_two_pow (m : ℕ) : Nat.lcmUpto m ≤ 2 ^ (8 * m) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hψ := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) hm
  rw [Chebyshev.psi_eq_log_lcmUpto] at hψ
  have hlog : (Real.log 4 + 4) * (m : ℝ) ≤ (8 * m : ℕ) * Real.log 2 := by
    rw [Real.log_four_eq]
    have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hm' : (0 : ℝ) ≤ m := by positivity
    have hconst : (4 : ℝ) < 6 * Real.log 2 := by linarith
    have hscaled := mul_le_mul_of_nonneg_left (le_of_lt hconst) hm'
    push_cast at hscaled ⊢
    nlinarith
  have hlog' : Real.log (Nat.lcmUpto m : ℝ) ≤ Real.log ((2 : ℝ) ^ (8 * m)) := by
    rw [Real.log_pow]
    exact hψ.trans hlog
  have hpos : (0 : ℝ) < Nat.lcmUpto m := by exact_mod_cast Nat.lcmUpto_pos m
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (8 * m) := by positivity
  have hreal : (Nat.lcmUpto m : ℝ) ≤ (2 : ℝ) ^ (8 * m) :=
    (Real.strictMonoOn_log.le_iff_le (show (Nat.lcmUpto m : ℝ) ∈ Set.Ioi 0 from hpos)
      (show (2 : ℝ) ^ (8 * m) ∈ Set.Ioi 0 from hpowpos)).mp hlog'
  exact_mod_cast hreal

private theorem U_top_le_two_pow (k : ℕ) (hk : 2 ≤ k) :
    U k (k - 1) ≤ 2 ^ (40 * k) := by
  let edgeExponent := 10 * (k - 2)
  let lcmExponent := 8 * (k - 1)
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hR : R = (2 : ℕ) ^ 10 := by norm_num [R]
  have hpower : R ^ (k - 2) = (2 : ℕ) ^ edgeExponent := by
    rw [hR]
    exact (pow_mul (2 : ℕ) 10 (k - 2)).symm
  have hlcm : Nat.lcmUpto (k - 1) ≤ 2 ^ lcmExponent := lcmUpto_le_two_pow (k - 1)
  calc
    U k (k - 1) = 2 ^ edgeExponent * (2 ^ 10 * Nat.lcmUpto (k - 1)) * 2 ^ edgeExponent := by
      rw [U, M, W₀, hsub, hpower, hR]
    _ ≤ 2 ^ edgeExponent * (2 ^ 10 * 2 ^ lcmExponent) * 2 ^ edgeExponent :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlcm))
    _ = (2 ^ edgeExponent * 2 ^ 10) * 2 ^ lcmExponent * 2 ^ edgeExponent :=
      congrArg (fun n : ℕ => n * 2 ^ edgeExponent) (Nat.mul_assoc _ _ _).symm
    _ = 2 ^ (edgeExponent + 10 + lcmExponent + edgeExponent) := by
      simp only [pow_add]
    _ ≤ 2 ^ (40 * k) := by
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      dsimp [edgeExponent, lcmExponent]
      omega

end CtlnCascadeExponentialSize

namespace CtlnCascadePaddingSize
open CtlnCascadeExponentialSize (L S)
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (U)

/-- The minimum clone weight used by the uniform resolvent estimate. -/
def K₀ (k : ℕ) : ℕ := 10 * 32 ^ k * L k ^ 14

private theorem L_le_two_pow (k : ℕ) (hk : 3 ≤ k) : L k ≤ 2 ^ (44 * k) := by
  have hkpow : k ≤ (2 : ℕ) ^ k := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  calc
    L k = 2 ^ 4 * k ^ 2 * U k (k - 1) := rfl
    _ ≤ 2 ^ 4 * (2 ^ k) ^ 2 * 2 ^ (40 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkpow 2))
        (CtlnCascadeExponentialSize.U_top_le_two_pow k (by omega))
    _ = 2 ^ (4 + k * 2 + 40 * k) := by simp only [pow_add, pow_mul]
    _ ≤ 2 ^ (44 * k) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem S_add_K₀_le_two_pow (k : ℕ) (hk : 3 ≤ k) :
    S k + K₀ k ≤ 2 ^ (640 * k) := by
  have hL := L_le_two_pow k hk
  have hS : S k ≤ L k := by
    have hsize : 2 * (S k + 1) ≤ L k := by
      unfold S L
      exact_mod_cast CtlnCascadeUniformResolvent.two_mul_weight_sum_add_one_le k hk
    omega
  have hSBound : S k ≤ 2 ^ (625 * k) :=
    hS.trans (hL.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hKBound : K₀ k ≤ 2 ^ (625 * k) := calc
    K₀ k = 10 * (2 ^ 5) ^ k * L k ^ 14 := rfl
    _ ≤ 2 ^ 4 * (2 ^ 5) ^ k * (2 ^ (44 * k)) ^ 14 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (10 : ℕ) ≤ 2 ^ 4))
        (Nat.pow_le_pow_left hL 14)
    _ = 2 ^ (4 + 5 * k + (44 * k) * 14) := by simp only [pow_add, pow_mul]
    _ ≤ 2 ^ (625 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    S k + K₀ k ≤ 2 ^ (625 * k) + 2 ^ (625 * k) := Nat.add_le_add hSBound hKBound
    _ = 2 ^ (625 * k + 1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ 2 ^ (640 * k) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every target size at or above the threshold is attained by the clone weight `n - S k`. -/
theorem exact_padding_size (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ^ (640 * k) ≤ n) :
    ∃ K : ℕ, K = n - S k ∧ K₀ k ≤ K ∧ S k + K = n := by
  have hbudget : S k + K₀ k ≤ n := (S_add_K₀_le_two_pow k hk).trans hn
  exact ⟨n - S k, rfl, by omega, Nat.add_sub_of_le (by omega)⟩

end CtlnCascadePaddingSize

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore.lean -/
section

/-!
# Positive solutions on the CTLN cascade core

A backward recurrence controls the tower coordinates and the base forcing
at the fixed cascade parameter `c = k`.
-/

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascadePositiveCore

open CtlnCascade (CoreIndex M R U W₀ hub nodeOne nodeTwo nodeFive nodeA nodeP nonedge weight)

/-- The ratio of the level's P weight to its A weight in the scalar solve. -/
private noncomputable def alpha (k ℓ : ℕ) : ℝ := ((k : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ)

/-- The equations for the constant coefficient and the negative coefficient of `x`
in the backward expression `d ℓ - e ℓ * x` for the tower A coordinate. -/
private structure BackwardCoefficients (k : ℕ) (d e : ℕ → ℝ) : Prop where
  top_d : d (k - 1) = ((k : ℝ) ^ 2 - (k : ℝ) + 1) / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ))
  top_e : e (k - 1) = alpha k (k - 1) + 1 / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ))
  step_d : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < k - 1 →
    d ℓ = ((k : ℝ) - 1 + d (ℓ + 1)) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ))
  step_e : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < k - 1 →
    e ℓ = alpha k ℓ + e (ℓ + 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ))

private theorem R_one_le : (1 : ℝ) ≤ (R : ℝ) := by norm_num [R]

private theorem M_one_le (k : ℕ) : (1 : ℝ) ≤ (M k : ℝ) := by
  rw [M, Nat.cast_pow]
  exact one_le_pow₀ R_one_le

private theorem W₀_one_le (k : ℕ) : (1 : ℝ) ≤ (W₀ k : ℝ) := by
  have hlcm : (1 : ℝ) ≤ (Nat.lcmUpto (k - 1) : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.lcmUpto (k - 1) from Nat.lcmUpto_pos (k - 1))
  rw [W₀, Nat.cast_mul]
  simpa only [one_mul] using mul_le_mul R_one_le hlcm zero_le_one (by linarith [R_one_le])

private theorem U_one_le (k ℓ : ℕ) : (1 : ℝ) ≤ (U k ℓ : ℝ) := by
  have hMU : (1 : ℝ) ≤ (M k : ℝ) * (W₀ k : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul (M_one_le k) (W₀_one_le k) zero_le_one (by linarith [M_one_le k])
  rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  simpa only [one_mul] using
    mul_le_mul hMU (one_le_pow₀ (n := ℓ - 1) R_one_le) zero_le_one (by linarith)

private theorem U_le_W₀_mul_M_sq (k ℓ : ℕ) (hℓ : ℓ ≤ k - 1) :
    (U k ℓ : ℝ) ≤ (W₀ k : ℝ) * (M k : ℝ) ^ 2 := by
  have hpow : (R : ℝ) ^ (ℓ - 1) ≤ (M k : ℝ) := by
    rw [M, Nat.cast_pow]
    exact pow_le_pow_right₀ R_one_le (by omega)
  rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ (M k : ℝ) * (W₀ k : ℝ) * (M k : ℝ) :=
      mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (by linarith [M_one_le k]) (by linarith [W₀_one_le k]))
    _ = _ := by ring

private theorem alpha_bounds {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ < k) :
    0 < alpha k ℓ ∧ alpha k ℓ ≤ (k : ℝ) - 1 := by
  have hℓ₁ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓlt : (ℓ : ℝ) < (k : ℝ) := by exact_mod_cast hℓk
  unfold alpha
  exact ⟨div_pos (sub_pos.mpr hℓlt) (by linarith),
    (div_le_self (sub_nonneg.mpr hℓlt.le) hℓ₁).trans (by linarith)⟩

/-- Both backward coefficient bounds hold throughout the tower, including when
the top and bottom are both level 2. -/
private theorem coefficient_bounds {k : ℕ} (hk : 3 ≤ k) {d e : ℕ → ℝ}
    (h : BackwardCoefficients k d e) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)) ≤ d ℓ ∧
      d ℓ < 1 ∧ 0 < e ℓ ∧ e ℓ ≤ (k : ℝ) := by
  have hk₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden (j : ℕ) : (k : ℝ) < (k : ℝ) ^ 2 * (U k j : ℝ) := by
    calc
      (k : ℝ) < (k : ℝ) ^ 2 := by
        calc
          (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
          _ < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_left (by linarith) hkpos
          _ = (k : ℝ) ^ 2 := (pow_two _).symm
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (U_one_le k j) (sq_nonneg (k : ℝ))
  have hdenpos (j : ℕ) : 0 < (k : ℝ) ^ 2 * (U k j : ℝ) := hkpos.trans (hden j)
  refine Nat.decreasingInduction'
    (P := fun j => ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (U k j : ℝ)) ≤ d j ∧
      d j < 1 ∧ 0 < e j ∧ e j ≤ (k : ℝ)) ?_ hℓk ?_
  · intro j hj hjℓ ih
    have hj₂ : 2 ≤ j := hℓ.trans hjℓ
    have ha := alpha_bounds hj₂ (show j < k by omega)
    have hdnext : 0 < d (j + 1) :=
      (div_pos (by linarith) (hdenpos (j + 1))).trans_le ih.1
    have henext : e (j + 1) / ((k : ℝ) ^ 2 * (U k j : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (hdenpos j)).2
      rw [one_mul]
      exact ih.2.2.2.trans (hden j).le
    rw [h.step_d j hj₂ hj, h.step_e j hj₂ hj]
    refine ⟨div_le_div_of_nonneg_right (by linarith) (hdenpos j).le, ?_, ?_, ?_⟩
    · apply (div_lt_iff₀ (hdenpos j)).2
      rw [one_mul]
      exact (show (k : ℝ) - 1 + d (j + 1) < (k : ℝ) by linarith [ih.2.1]).trans
        (hden j)
    · exact add_pos ha.1 (div_pos ih.2.2.1 (hdenpos j))
    · linarith [ha.2]
  · have ha := alpha_bounds (show 2 ≤ k - 1 by omega) (show k - 1 < k by omega)
    have hfactor : (k : ℝ) ^ 3 * (U k (k - 1) : ℝ) =
        (k : ℝ) * ((k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) := by ring
    have htop_pos : 0 < (k : ℝ) ^ 3 * (U k (k - 1) : ℝ) := by
      rw [hfactor]
      exact mul_pos hkpos (hdenpos (k - 1))
    have htop_div : ((k : ℝ) ^ 2 - (k : ℝ) + 1) / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ)) =
        ((k : ℝ) ^ 2 - (k : ℝ) + 1) / (k : ℝ) / ((k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) := by
      rw [div_div, ← hfactor]
    have hnum₁ : (k : ℝ) - 1 ≤ ((k : ℝ) ^ 2 - (k : ℝ) + 1) / (k : ℝ) :=
      (le_div_iff₀ hkpos).2 (by nlinarith)
    have hnum₂ : ((k : ℝ) ^ 2 - (k : ℝ) + 1) / (k : ℝ) < (k : ℝ) :=
      (div_lt_iff₀ hkpos).2 (by nlinarith)
    have hsmall : (1 : ℝ) / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ)) ≤ 1 := by
      rw [hfactor]
      have hD : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) := by
        linarith [hden (k - 1)]
      apply (div_le_iff₀ (mul_pos hkpos (hdenpos (k - 1)))).2
      rw [one_mul]
      calc
        (1 : ℝ) ≤ (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) := hD
        _ ≤ _ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) by linarith)
              (hdenpos (k - 1)).le
    rw [h.top_d, h.top_e]
    refine ⟨?_, ?_, ?_, by linarith [ha.2]⟩
    · rw [htop_div]
      exact div_le_div_of_nonneg_right hnum₁ (hdenpos (k - 1)).le
    · rw [htop_div]
      apply (div_lt_iff₀ (hdenpos (k - 1))).2
      rw [one_mul]
      exact hnum₂.trans (hden (k - 1))
    · exact add_pos ha.1 (one_div_pos.mpr htop_pos)

/-- The bottom equation gives the exact value of `x`, the quantitative
upper bound, and the strict inequalities needed by the base and clone rows. -/
private theorem x_bounds {k : ℕ} (hk : 3 ≤ k) {d e : ℕ → ℝ}
    (h : BackwardCoefficients k d e) {x : ℝ}
    (hbottom : d 2 - e 2 * x = (k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 * x -
      ((k : ℝ) - 1)) :
    x = ((k : ℝ) - 1 + d 2) / ((k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 + e 2) ∧
      0 < x ∧ x < 1 / ((k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2) ∧
      x < 1 ∧ (1 + (k : ℝ) ^ 2 * (M k : ℝ)) * x < 1 := by
  have hk₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hMpos : (0 : ℝ) < (M k : ℝ) := by linarith [M_one_le k]
  have hWpos : (0 : ℝ) < (W₀ k : ℝ) := by linarith [W₀_one_le k]
  obtain ⟨hdlo, hdhi, hepos, _⟩ := coefficient_bounds hk h (ℓ := 2) (by decide) (by omega)
  have hdpos : 0 < d 2 := (div_pos (by linarith)
    (mul_pos (pow_pos hkpos _) (by linarith [U_one_le k 2]))).trans_le hdlo
  let D : ℝ := (k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2
  let B : ℝ := (k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2
  have hDpos : 0 < D := mul_pos (mul_pos (pow_pos hkpos _) hWpos) (pow_pos hMpos _)
  have hB : B = (k : ℝ) * D := by
    dsimp [B, D]
    ring
  have hBpos : 0 < B := by
    rw [hB]
    exact mul_pos hkpos hDpos
  have hden : 0 < B + e 2 := add_pos hBpos hepos
  have hx : x = ((k : ℝ) - 1 + d 2) / (B + e 2) := by
    apply (eq_div_iff hden.ne').2
    change x * ((k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 + e 2) = _
    linear_combination -hbottom
  have hxpos : 0 < x := by
    rw [hx]
    exact div_pos (by linarith) hden
  have hxupper : x < 1 / D := by
    rw [hx]
    calc
      _ < (k : ℝ) / (B + e 2) := div_lt_div_of_pos_right (by linarith) hden
      _ ≤ (k : ℝ) / B :=
        div_le_div_of_nonneg_left hkpos.le hBpos (by linarith)
      _ = _ := by rw [hB, ← div_div, div_self hkpos.ne']
  let a : ℝ := (k : ℝ) ^ 2 * (M k : ℝ)
  have ha : 2 ≤ a := by
    calc
      (2 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      _ ≤ a := by
        simpa only [mul_one, a] using
          mul_le_mul_of_nonneg_left (M_one_le k) (sq_nonneg (k : ℝ))
  have hcoeff : 1 + a ≤ D := by
    calc
      1 + a ≤ 2 * a := by linarith
      _ ≤ a ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ a)
      _ ≤ (W₀ k : ℝ) * a ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (W₀_one_le k) (sq_nonneg a)
      _ = D := by
        dsimp [a, D]
        ring
  have hbase : (1 + a) * x < 1 := by
    rw [mul_comm]
    apply (lt_div_iff₀ (show 0 < 1 + a by linarith)).1
    exact hxupper.trans_le (one_div_le_one_div_of_le (by linarith) hcoeff)
  refine ⟨hx, hxpos, hxupper, ?_, hbase⟩
  exact (show x ≤ (1 + a) * x from by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) hxpos.le).trans_lt hbase

/-- The quantitative gap between the correction and the intercept makes every
reconstructed A coordinate strictly between zero and one. -/
private theorem tower_bounds {k : ℕ} (hk : 3 ≤ k) {d e : ℕ → ℝ}
    (h : BackwardCoefficients k d e) {x : ℝ}
    (hbottom : d 2 - e 2 * x = (k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 * x -
      ((k : ℝ) - 1)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    e ℓ * x < 1 / ((k : ℝ) ^ 3 * (W₀ k : ℝ) * (M k : ℝ) ^ 2) ∧
      1 / ((k : ℝ) ^ 3 * (W₀ k : ℝ) * (M k : ℝ) ^ 2) < d ℓ ∧
      0 < d ℓ - e ℓ * x ∧ d ℓ - e ℓ * x < 1 := by
  have hk₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨hdlo, hdhi, hepos, hehi⟩ := coefficient_bounds hk h hℓ hℓk
  obtain ⟨_, hxpos, hxupper, _, _⟩ := x_bounds hk h hbottom
  let C : ℝ := (k : ℝ) ^ 3 * (W₀ k : ℝ) * (M k : ℝ) ^ 2
  have hfactor : (k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 = (k : ℝ) * C := by
    dsimp [C]
    ring
  have heprod : e ℓ * x < 1 / C := by
    calc
      e ℓ * x ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_right hehi hxpos.le
      _ < (k : ℝ) * (1 / ((k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_left hxupper hkpos
      _ = _ := by rw [mul_one_div, hfactor, ← div_div, div_self hkpos.ne']
  have hdenpos : 0 < (k : ℝ) ^ 2 * (U k ℓ : ℝ) :=
    mul_pos (pow_pos hkpos _) (by linarith [U_one_le k ℓ])
  have hdenle : (k : ℝ) ^ 2 * (U k ℓ : ℝ) ≤ C := by
    calc
      _ ≤ (k : ℝ) ^ 2 * ((W₀ k : ℝ) * (M k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (U_le_W₀_mul_M_sq k ℓ hℓk) (sq_nonneg _)
      _ ≤ C := by
        have hKpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by decide)
        unfold C
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hKpow
          (mul_nonneg (by linarith [W₀_one_le k]) (sq_nonneg _))
  have hd : 1 / C < d ℓ := by
    calc
      _ ≤ 1 / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)) :=
        one_div_le_one_div_of_le hdenpos hdenle
      _ < ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)) :=
        div_lt_div_of_pos_right (by linarith) hdenpos
      _ ≤ _ := hdlo
  exact ⟨heprod, hd, sub_pos.mpr (heprod.trans hd),
    (sub_lt_self _ (mul_pos hepos hxpos)).trans hdhi⟩

/-- The coefficient pair at a given distance below the top level. -/
private noncomputable def backwardPair (k : ℕ) : ℕ → ℝ × ℝ
  | 0 =>
    let ℓ := k - 1
    let den := (k : ℝ) ^ 3 * (U k ℓ : ℝ)
    (((k : ℝ) ^ 2 - (k : ℝ) + 1) / den, alpha k ℓ + 1 / den)
  | n + 1 =>
    let ℓ := k - 1 - (n + 1)
    let den := (k : ℝ) ^ 2 * (U k ℓ : ℝ)
    let next := backwardPair k n
    (((k : ℝ) - 1 + next.1) / den, alpha k ℓ + next.2 / den)

private theorem exists_backwardCoefficients (k : ℕ) :
    ∃ d e : ℕ → ℝ, BackwardCoefficients k d e := by
  let coeff (ℓ : ℕ) := backwardPair k (k - 1 - ℓ)
  let d (ℓ : ℕ) := (coeff ℓ).1
  let e (ℓ : ℕ) := (coeff ℓ).2
  have step (ℓ : ℕ) (hℓ : ℓ < k - 1) :
      coeff ℓ =
        (((k : ℝ) - 1 + d (ℓ + 1)) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)),
          alpha k ℓ + e (ℓ + 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ))) := by
    have hdist : k - 1 - ℓ = (k - 1 - (ℓ + 1)) + 1 := by omega
    have hlevel : k - 1 - ((k - 1 - (ℓ + 1)) + 1) = ℓ := by omega
    change backwardPair k (k - 1 - ℓ) = _
    rw [hdist]
    simp only [backwardPair, hlevel, d, e, coeff]
  refine ⟨d, e, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [d, coeff, Nat.sub_self, backwardPair]
  · simp only [e, coeff, Nat.sub_self, backwardPair]
  · intro ℓ _ hℓ
    exact congrArg Prod.fst (step ℓ hℓ)
  · intro ℓ _ hℓ
    exact congrArg Prod.snd (step ℓ hℓ)

section CoreSolve

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (hit levelSum weightP_cast)

/-- At the cascade parameter `c = k`, the actual core system has a strictly positive
real solution. The matrix acts on the real solution via the embedding into `ℂ`. -/
theorem exists_positive_core_solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ v : CoreIndex k → ℝ, (∀ i, 0 < v i) ∧
      (1 + (k : ℂ) • (nonedge k * Matrix.diagonal (fun j => (weight k j : ℂ)))).mulVec
        (fun j => (v j : ℂ)) = fun _ => 1 := by
  classical
  obtain ⟨d, e, hc⟩ := exists_backwardCoefficients k
  let K : ℝ := k
  let m : ℝ := M k
  let W : ℝ := W₀ k
  have hK₃ : 3 ≤ K := by
    change (3 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  have hK : 0 < K := by linarith
  have hk₀ : (k : ℝ) ≠ 0 := hK.ne'
  have hm₁ : 1 ≤ m := M_one_le k
  have hm : 0 < m := zero_lt_one.trans_le hm₁
  have hW : 0 < W := zero_lt_one.trans_le (W₀_one_le k)
  have hU (ℓ : ℕ) : (0 : ℝ) < (U k ℓ : ℝ) := zero_lt_one.trans_le (U_one_le k ℓ)
  let B : ℝ := K ^ 5 * W * m ^ 2
  let x : ℝ := (K - 1 + d 2) / (B + e 2)
  have he : 0 < e 2 :=
    (coefficient_bounds hk hc (ℓ := 2) (by decide) (by omega)).2.2.1
  have hden : 0 < B + e 2 :=
    add_pos (mul_pos (mul_pos (pow_pos hK _) hW) (pow_pos hm _)) he
  have hbottom : d 2 - e 2 * x = B * x - (K - 1) := by
    have hx : x * (B + e 2) = K - 1 + d 2 := div_mul_cancel₀ _ hden.ne'
    linear_combination -hx
  obtain ⟨_, hxpos, _, hxlt, hxbase⟩ := x_bounds hk hc hbottom

  let a (ℓ : ℕ) := d ℓ - e ℓ * x
  let b (ℓ : ℕ) := (1 - a ℓ) / K
  let vHub := (K - 1 + x) / K ^ 2
  let vTwo := (1 - x) / K
  let vFive := (1 - (1 + K ^ 2 * m) * x) / K
  let vThree := (1 + K ^ 2 * m) * x
  let vFour := (1 + K * (K - 1) * m) * x
  let v : CoreIndex k → ℝ := fun
    | .inl _ => vHub
    | .inr (.inl j) =>
      if j = 0 then vTwo else
      if j = 1 then x else
      if j = 2 then vFive else
      if j = 3 then vThree else vFour
    | .inr (.inr (i, j)) =>
      if j = 0 then x else if j = 1 then b (i.val + 2) else a (i.val + 2)
  have hbounds (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hlt : ℓ ≤ k - 1) : 0 < a ℓ ∧ a ℓ < 1 :=
    (tower_bounds hk hc hbottom hℓ hlt).2.2
  have hlevelIndex (i : Fin (k - 2)) : 2 ≤ i.val + 2 ∧ i.val + 2 < k := by
    have := i.isLt
    omega
  have hKsub : 0 ≤ K - 1 := by linarith
  refine ⟨v, ?_, ?_⟩
  · intro i
    rcases i with ⟨⟩ | (j | ⟨i, j⟩)
    · exact div_pos (add_pos_of_nonneg_of_pos hKsub hxpos) (pow_pos hK _)
    · fin_cases j
      · exact div_pos (sub_pos.mpr hxlt) hK
      · exact hxpos
      · exact div_pos (sub_pos.mpr hxbase) hK
      · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (sq_nonneg K) hm.le)) hxpos
      · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (mul_nonneg hK.le hKsub) hm.le)) hxpos
    · obtain ⟨ha₀, ha₁⟩ := hbounds (i.val + 2) (hlevelIndex i).1
        (show i.val + 2 ≤ k - 1 by have := (hlevelIndex i).2; omega)
      fin_cases j
      · exact hxpos
      · exact div_pos (sub_pos.mpr ha₁) hK
      · exact ha₀
  · let z : CoreIndex k → ℂ := fun i => (v i : ℂ)
    let wz : CoreIndex k → ℂ := fun i => (weight k i : ℂ) * z i
    have castRow (u y : ℝ) (h : u + K * y = 1) :
        (u : ℂ) + (k : ℂ) * (y : ℂ) = 1 := by
      simpa only [K, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_one] using congrArg (fun r : ℝ => (r : ℂ)) h

    -- The bottom forcing comes from the weighted sum at the two base vertices of level 1.
    have hbaseLevel : levelSum k z 1 = ((K ^ 3 * W * m ^ 2 * x : ℝ) : ℂ) := by
      have hmass : 1 ≤ k * M k := by
        have hmNat : 1 ≤ M k := by exact_mod_cast (M_one_le k)
        exact Nat.mul_pos (by omega) (by omega)
      have hnot : ¬ (2 ≤ (1 : ℕ) ∧ 1 < k) := by omega
      simp only [levelSum, nodeA, nodeP, dif_neg hnot]
      change (W₀ k : ℂ) * (vFour : ℂ) +
        (((k * M k - 1) * W₀ k : ℕ) : ℂ) * (vThree : ℂ) = _
      simp only [Nat.cast_mul, Nat.cast_sub hmass, Nat.cast_one, vFour, vThree, K, m, W,
        Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    have hlevel (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hlt : ℓ < k) :
        levelSum k z ℓ = (((U k ℓ : ℝ) * (a ℓ + alpha k ℓ * x) : ℝ) : ℂ) := by
      let i : Fin (k - 2) := ⟨ℓ - 2, by omega⟩
      have hi : i.val + 2 = ℓ := by dsimp [i]; omega
      have hAi : nodeA k ℓ = .inr (.inr (i, 2)) := by
        rw [nodeA, dif_pos ⟨hℓ, hlt⟩] <;> rfl
      have hPi : nodeP k ℓ = .inr (.inr (i, 0)) := by
        rw [nodeP, dif_pos ⟨hℓ, hlt⟩] <;> rfl
      have hwA : weight k (.inr (.inr (i, 2))) = U k (i.val + 2) := rfl
      have hwP : (weight k (.inr (.inr (i, 0))) : ℂ) =
          ((k : ℂ) - (i.val + 2 : ℕ)) / (i.val + 2 : ℕ) * (U k (i.val + 2) : ℂ) :=
        weightP_cast k i
      have hzA : z (.inr (.inr (i, 2))) = (a ℓ : ℂ) := by
        change (a (i.val + 2) : ℂ) = (a ℓ : ℂ)
        rw [hi]
      have hzP : z (.inr (.inr (i, 0))) = (x : ℂ) := rfl
      rw [levelSum, hAi, hPi, hwA, hwP, hi, hzA, hzP]
      simp only [alpha, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_natCast]
      ring

    -- The top condition gives the hub row. The bottom and step equations give the B rows.
    have hrowHub : vHub + K * ((U k (k - 1) : ℝ) *
        (a (k - 1) + alpha k (k - 1) * x)) = 1 := by
      dsimp only [vHub, a, K]
      rw [hc.top_d, hc.top_e]
      field_simp [hk₀, (hU (k - 1)).ne'] <;> ring
    have hbottomLevel : a 2 = K ^ 2 * (K ^ 3 * W * m ^ 2 * x) - (K - 1) := by
      change d 2 - e 2 * x = _
      dsimp only [B] at hbottom
      linear_combination hbottom
    have hstep (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hlt : ℓ < k - 1) :
        a (ℓ + 1) = K ^ 2 * ((U k ℓ : ℝ) * (a ℓ + alpha k ℓ * x)) - (K - 1) := by
      dsimp only [a, K]
      rw [hc.step_d ℓ hℓ hlt, hc.step_e ℓ hℓ hlt]
      field_simp [hk₀, (hU ℓ).ne'] <;> ring
    have bRow (ℓ : ℕ) (y : ℝ) (hy : a ℓ = K ^ 2 * y - (K - 1)) :
        (b ℓ : ℂ) + (k : ℂ) * (y : ℂ) = 1 := by
      apply castRow
      dsimp only [b]
      rw [hy]
      field_simp [hK.ne'] <;> ring
    have hrowTwo : vTwo + K * vHub = 1 := by
      dsimp only [vTwo, vHub]
      field_simp [hK.ne'] <;> ring
    have hrowOne : x + K * vTwo = 1 := by
      dsimp only [vTwo]
      field_simp [hK.ne'] <;> ring
    have hrowFive : vFive + K * (vHub + m * x) = 1 := by
      dsimp only [vFive, vHub]
      field_simp [hK.ne'] <;> ring
    have hrowThree : vThree + K * vFive = 1 := by
      dsimp only [vThree, vFive]
      field_simp [hK.ne'] <;> ring
    have hrowFour : vFour + K * (m * x + vFive) = 1 := by
      dsimp only [vFour, vFive]
      field_simp [hK.ne'] <;> ring
    have aRow (ℓ : ℕ) : (a ℓ : ℂ) + (k : ℂ) * (b ℓ : ℂ) = 1 := by
      apply castRow
      dsimp only [b]
      field_simp [hK.ne'] <;> ring

    -- Reduce the actual matrix multiplication to its one- and two-column rows.
    have hwHub : wz (hub k) = (vHub : ℂ) := by
      simp only [wz, weight, hub, Nat.cast_one, one_mul, z, v]
    have hwTwo : wz (nodeTwo k) = (vTwo : ℂ) := by
      change wz (.inr (.inl 0)) = _
      change ((1 : ℕ) : ℂ) * (vTwo : ℂ) = _
      rw [Nat.cast_one, one_mul]
    have hwOne : wz (nodeOne k) = ((m * x : ℝ) : ℂ) := by
      change (M k : ℂ) * (x : ℂ) = _
      simp only [m, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hwFive : wz (nodeFive k) = (vFive : ℂ) := by
      change wz (.inr (.inl 2)) = _
      change ((1 : ℕ) : ℂ) * (vFive : ℂ) = _
      rw [Nat.cast_one, one_mul]
    have hwB (i : Fin (k - 2)) : wz (.inr (.inr (i, 1))) = (b (i.val + 2) : ℂ) := by
      change ((1 : ℕ) : ℂ) * (b (i.val + 2) : ℂ) = _
      rw [Nat.cast_one, one_mul]
    have hdiag : (Matrix.diagonal (fun j => (weight k j : ℂ))).mulVec z = wz := by
      funext i
      exact Matrix.mulVec_diagonal _ _ _
    change (1 + (k : ℂ) • (nonedge k * Matrix.diagonal (fun j => (weight k j : ℂ)))).mulVec
      z = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hdiag]
    funext i
    change z i + (k : ℂ) * (nonedge k).mulVec wz i = 1
    rcases i with ⟨⟩ | (j | ⟨i, j⟩)
    · simp only [Matrix.mulVec, dotProduct, nonedge, Matrix.of_apply, hit, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      change (vHub : ℂ) + (k : ℂ) * levelSum k z (k - 1) = 1
      rw [hlevel (k - 1) (by omega) (by omega)]
      exact castRow _ _ hrowHub
    · fin_cases j <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, Matrix.mulVec, dotProduct, nonedge,
          Matrix.of_apply, hit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_false]
      · rw [hwHub]
        exact castRow _ _ hrowTwo
      · rw [hwTwo]
        exact castRow _ _ hrowOne
      · rw [hwHub, hwOne, ← Complex.ofReal_add]
        exact castRow _ _ hrowFive
      · rw [hwFive]
        exact castRow _ _ hrowThree
      · rw [hwOne, hwFive, ← Complex.ofReal_add]
        exact castRow _ _ hrowFour
    · fin_cases j <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, Matrix.mulVec, dotProduct, nonedge,
          Matrix.of_apply, hit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_false]
      · rw [hwTwo]
        exact castRow _ _ hrowOne
      · change (b (i.val + 2) : ℂ) + (k : ℂ) * levelSum k z (i.val + 1) = 1
        by_cases hi : i.val = 0
        · have hi₁ : i.val + 1 = 1 := by omega
          have hi₂ : i.val + 2 = 2 := by omega
          rw [hi₁, hi₂, hbaseLevel]
          exact bRow 2 _ hbottomLevel
        · have hlo : 2 ≤ i.val + 1 := by omega
          have hlt : i.val + 1 < k - 1 := by have := i.isLt; omega
          rw [hlevel (i.val + 1) hlo (by omega)]
          exact bRow _ _ (hstep (i.val + 1) hlo hlt)
      · change (a (i.val + 2) : ℂ) + (k : ℂ) * wz (.inr (.inr (i, 1))) = 1
        rw [hwB]
        exact aRow (i.val + 2)

end CoreSolve

end D5.S3.Combinatorics.SpectralGraph.CtlnCascadePositiveCore

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.lean -/
section

/-!
# Weighted clique blow-up

The stability and positivity transfer in
[Liu, Lemma 2.2](https://arxiv.org/abs/2612.00072v2) uses class averages for complex
eigenvectors and the class-constant lift for real solutions.
-/

open scoped BigOperators Matrix

namespace CtlnCascadeCliqueBlowup

variable {ι R : Type*}

abbrev Vertex (p : ι → ℕ) := Sigma (fun i => Fin (p i))

theorem card_vertex [Fintype ι] (p : ι → ℕ) :
    Fintype.card (Vertex p) = ∑ i, p i := by
  simp only [Vertex, Fintype.card_sigma, Fintype.card_fin]

/-- Rows are targets and columns are sources, as in the CTLN matrix. -/
def blowupNonedge (p : ι → ℕ) (N : Matrix ι ι R) : Matrix (Vertex p) (Vertex p) R :=
  Matrix.of fun a b => N a.1 b.1

/-- The directed graph encoded by a zero-diagonal, binary non-edge matrix. -/
def blowupAdj [Zero R] (p : ι → ℕ) (N : Matrix ι ι R) (source target : Vertex p) : Prop :=
  source ≠ target ∧ blowupNonedge p N target source = 0

/-- A missing arc between two distinct classes survives any positive choice of class sizes. -/
theorem exists_missing_arc [Zero R] (p : ι → ℕ) (N : Matrix ι ι R)
    (hp : ∀ i, 0 < p i) {target source : ι} (hne : source ≠ target)
    (hN : N target source ≠ 0) :
    ∃ a b : Vertex p, a ≠ b ∧ ¬ blowupAdj p N a b := by
  refine ⟨⟨source, ⟨0, hp source⟩⟩, ⟨target, ⟨0, hp target⟩⟩, ?_, ?_⟩
  · intro h
    exact hne (congrArg Sigma.fst h)
  · intro h
    exact hN h.2

section Matrices

variable [CommRing R]

private def coupling (N : Matrix ι ι R) (ε δ : R) : Matrix ι ι R :=
  (1 - ε) • (Matrix.of (fun _ _ => 1) : Matrix ι ι R) + (δ + ε) • N

/-- The CTLN matrix from the nonedge entries and the two CTLN parameters. -/
def ctlnMatrixWithParameters [DecidableEq ι] (N : Matrix ι ι R) (ε δ : R) : Matrix ι ι R :=
  ε • (1 : Matrix ι ι R) + Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N

/-- Restricting the CTLN matrix along an injection restricts its nonedge matrix. -/
theorem ctlnMatrixWithParameters_submatrix {κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (N : Matrix ι ι R) (ε δ : R) (e : κ → ι) (he : Function.Injective e) :
    (ctlnMatrixWithParameters N ε δ).submatrix e e =
      ctlnMatrixWithParameters (N.submatrix e e) ε δ := by
  ext i j
  simp [ctlnMatrixWithParameters, Matrix.submatrix_apply, Matrix.one_apply, he.eq_iff]

/-- The full CTLN matrix `ε I + (1 - ε) J + (δ + ε) N` on the blow-up vertices. -/
def blowupMatrix [DecidableEq ι] (p : ι → ℕ) (N : Matrix ι ι R) (ε δ : R) :
    Matrix (Vertex p) (Vertex p) R :=
  ctlnMatrixWithParameters (blowupNonedge p N) ε δ

/-- The quotient is `ε I + (1 - ε) 𝟙 pᵀ + (δ + ε) N Dₚ`. -/
def quotientMatrix [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (N : Matrix ι ι R) (ε δ : R) : Matrix ι ι R :=
  ε • (1 : Matrix ι ι R) + coupling N ε δ * Matrix.diagonal (fun j => (p j : R))

end Matrices

variable [Fintype ι] [DecidableEq ι] (p : ι → ℕ)

omit [Fintype ι] in
theorem blowupMatrix_ofReal (N : Matrix ι ι ℝ) (ε δ : ℝ) :
    (blowupMatrix p N ε δ).map Complex.ofReal =
      blowupMatrix p (N.map Complex.ofReal) (ε : ℂ) (δ : ℂ) := by
  apply Matrix.ext
  intro a b
  by_cases h : a = b <;>
    simp [blowupMatrix, ctlnMatrixWithParameters, blowupNonedge, h, smul_eq_mul]

theorem quotientMatrix_ofReal (N : Matrix ι ι ℝ) (ε δ : ℝ) :
    (quotientMatrix p N ε δ).map Complex.ofReal =
      quotientMatrix p (N.map Complex.ofReal) (ε : ℂ) (δ : ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;>
    simp [quotientMatrix, coupling, Matrix.mul_diagonal, h, smul_eq_mul]

/-- Give each vertex the coordinate of its class. -/
def lift (y : ι → R) : Vertex p → R := fun a => y a.1

section MulVec

variable [CommRing R] (N : Matrix ι ι R) (ε δ : R)

private def classSum (x : Vertex p → R) (i : ι) : R := ∑ a : Fin (p i), x ⟨i, a⟩

private theorem blowupMatrix_mulVec_apply (x : Vertex p → R) (a : Vertex p) :
    (blowupMatrix p N ε δ *ᵥ x) a = ε * x a + (coupling N ε δ *ᵥ classSum p x) a.1 := by
  have hform : blowupMatrix p N ε δ =
      ε • 1 + coupling (blowupNonedge p N) ε δ := by
    apply Matrix.ext
    intro i j
    simp only [blowupMatrix, ctlnMatrixWithParameters, coupling, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one, add_assoc]
  rw [hform, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change ε * x a + (∑ b : Vertex p, coupling N ε δ a.1 b.1 * x b) =
    ε * x a + ∑ j, coupling N ε δ a.1 j * classSum p x j
  simp only [Fintype.sum_sigma, classSum, Finset.mul_sum]

/-- The class-constant subspace carries the quotient action. -/
theorem blowupMatrix_mulVec_lift (y : ι → R) :
    blowupMatrix p N ε δ *ᵥ lift p y = lift p (quotientMatrix p N ε δ *ᵥ y) := by
  have hsum : classSum p (lift p y) = Matrix.diagonal (fun j => (p j : R)) *ᵥ y := by
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [classSum, lift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  funext a
  rw [blowupMatrix_mulVec_apply, hsum, Matrix.mulVec_mulVec, quotientMatrix,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end MulVec

/-- Every full solution is the class-constant lift of a quotient solution when `ε ≠ 0`. -/
theorem blowupMatrix_mulVec_one_iff (N : Matrix ι ι ℝ) (ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hε : ε ≠ 0) (x : Vertex p → ℝ) :
    blowupMatrix p N ε δ *ᵥ x = 1 ↔
      ∃ y : ι → ℝ, quotientMatrix p N ε δ *ᵥ y = 1 ∧ x = lift p y := by
  constructor
  · intro hx
    let rep (i : ι) : Vertex p := ⟨i, ⟨0, hp i⟩⟩
    let y (i : ι) : ℝ := x (rep i)
    have hlift : x = lift p y := by
      funext a
      rcases a with ⟨i, k⟩
      have ha := congrFun hx (⟨i, k⟩ : Vertex p)
      have hi := congrFun hx (⟨i, ⟨0, hp i⟩⟩ : Vertex p)
      rw [blowupMatrix_mulVec_apply] at ha hi
      change x ⟨i, k⟩ = x (rep i)
      exact mul_left_cancel₀ hε (add_right_cancel (ha.trans hi.symm))
    rw [hlift, blowupMatrix_mulVec_lift] at hx
    exact ⟨y, funext (fun i => congrFun hx (rep i)), hlift⟩
  · rintro ⟨y, hy, rfl⟩
    rw [blowupMatrix_mulVec_lift, hy]
    funext a
    rfl

theorem exists_positive_solution_iff (N : Matrix ι ι ℝ) (ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hε : 0 < ε) :
    (∃ x : Vertex p → ℝ, (∀ a, 0 < x a) ∧ blowupMatrix p N ε δ *ᵥ x = 1) ↔
      (∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ quotientMatrix p N ε δ *ᵥ y = 1) := by
  constructor
  · rintro ⟨x, hpos, hx⟩
    obtain ⟨y, hy, rfl⟩ := (blowupMatrix_mulVec_one_iff p N ε δ hp hε.ne' x).mp hx
    exact ⟨y, fun i => hpos ⟨i, ⟨0, hp i⟩⟩, hy⟩
  · rintro ⟨y, hpos, hy⟩
    exact ⟨lift p y, fun a => hpos a.1,
      (blowupMatrix_mulVec_one_iff p N ε δ hp hε.ne' (lift p y)).mpr ⟨y, hy, rfl⟩⟩

private noncomputable def classAverage (x : Vertex p → ℂ) (i : ι) : ℂ :=
  classSum p x i / (p i : ℂ)

private theorem diagonal_mulVec_classAverage (hp : ∀ i, (p i : ℂ) ≠ 0) (x : Vertex p → ℂ) :
    Matrix.diagonal (fun j => (p j : ℂ)) *ᵥ classAverage p x = classSum p x := by
  funext i
  rw [Matrix.mulVec_diagonal, classAverage, ← mul_div_assoc, mul_div_cancel_left₀ _ (hp i)]

omit [Fintype ι] [DecidableEq ι] in
private theorem classAverage_smul (z : ℂ) (x : Vertex p → ℂ) :
    classAverage p (z • x) = z • classAverage p x := by
  funext i
  change (∑ a : Fin (p i), z * x ⟨i, a⟩) / (p i : ℂ) =
    z * ((∑ a : Fin (p i), x ⟨i, a⟩) / (p i : ℂ))
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Averaging the full matrix action over each class gives the quotient action on averages. -/
private theorem classAverage_mulVec (N : Matrix ι ι ℂ) (ε δ : ℂ)
    (hp : ∀ i, (p i : ℂ) ≠ 0) (x : Vertex p → ℂ) :
    classAverage p (blowupMatrix p N ε δ *ᵥ x) =
      quotientMatrix p N ε δ *ᵥ classAverage p x := by
  funext i
  rw [quotientMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, diagonal_mulVec_classAverage p hp]
  change (∑ a : Fin (p i), (blowupMatrix p N ε δ *ᵥ x) ⟨i, a⟩) / (p i : ℂ) =
    ε * (classSum p x i / (p i : ℂ)) + (coupling N ε δ *ᵥ classSum p x) i
  simp_rw [blowupMatrix_mulVec_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ (hp i)]
  simp only [classSum]

private theorem shifted_mulVec_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (z : ℂ) (x : α → ℂ) :
    (z • (1 : Matrix α α ℂ) - A) *ᵥ x = 0 ↔ A *ᵥ x = z • x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact eq_comm

/-- Positive stability of the blow-up is equivalent to positive stability of its quotient. -/
theorem positiveStable_blowupMatrix_iff (N : Matrix ι ι ℂ) (ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hε : 0 < ε) :
    (∀ z : ℂ, z.re ≤ 0 → (z • 1 - blowupMatrix p N (ε : ℂ) (δ : ℂ)).det ≠ 0) ↔
      (∀ z : ℂ, z.re ≤ 0 → (z • 1 - quotientMatrix p N (ε : ℂ) (δ : ℂ)).det ≠ 0) := by
  let A := blowupMatrix p N (ε : ℂ) (δ : ℂ)
  let Q := quotientMatrix p N (ε : ℂ) (δ : ℂ)
  change (∀ z : ℂ, z.re ≤ 0 → (z • 1 - A).det ≠ 0) ↔
    (∀ z : ℂ, z.re ≤ 0 → (z • 1 - Q).det ≠ 0)
  constructor
  · intro hA z hz hdet
    obtain ⟨y, hy, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hyEig := (shifted_mulVec_eq_zero_iff Q z y).mp hker
    apply hA z hz
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨lift p y, ?_, (shifted_mulVec_eq_zero_iff A z (lift p y)).mpr ?_⟩
    · intro hzero
      apply hy
      funext i
      exact congrFun hzero (⟨i, ⟨0, hp i⟩⟩ : Vertex p)
    · calc
        A *ᵥ lift p y = lift p (Q *ᵥ y) :=
          blowupMatrix_mulVec_lift p N (ε : ℂ) (δ : ℂ) y
        _ = lift p (z • y) := congrArg (lift p) hyEig
        _ = z • lift p y := rfl
  · intro hQ z hz hdet
    obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hxEig := (shifted_mulVec_eq_zero_iff A z x).mp hker
    have hpC (i : ι) : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hp i))
    have havgEig : Q *ᵥ classAverage p x = z • classAverage p x := calc
      _ = classAverage p (A *ᵥ x) := (classAverage_mulVec p N (ε : ℂ) (δ : ℂ) hpC x).symm
      _ = classAverage p (z • x) := congrArg (classAverage p) hxEig
      _ = _ := classAverage_smul p z x
    have havg : classAverage p x = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hQ z hz)
      ((shifted_mulVec_eq_zero_iff Q z (classAverage p x)).mpr havgEig)
    have hsum : classSum p x = 0 := by
      rw [← diagonal_mulVec_classAverage p hpC x, havg, Matrix.mulVec_zero]
    have hshift : z - (ε : ℂ) ≠ 0 := by
      intro h
      have heq : z.re = ε := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re (sub_eq_zero.mp h)
      exact (not_lt_of_ge hz) (heq.symm ▸ hε)
    apply hx
    funext a
    have hrow := congrFun hxEig a
    change (blowupMatrix p N (ε : ℂ) (δ : ℂ) *ᵥ x) a = z * x a at hrow
    rw [blowupMatrix_mulVec_apply, hsum, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at hrow
    have hvanish : (z - (ε : ℂ)) * x a = 0 := by rw [sub_mul, hrow, sub_self]
    exact (mul_eq_zero.mp hvanish).resolve_left hshift

end CtlnCascadeCliqueBlowup

end

/- D5/S3/LinearAlgebra/Matrix/RankOnePadding.lean -/
section

/-!
# Rank-one padding and positive stability

The padded compression has a scalar resolvent correction in its shifted determinant.

The block decomposition is the one used in Liu, *Unbounded Parameter Thresholds for
Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*,
[Lemma 2.3](https://arxiv.org/abs/2612.00072).
On the closed left half-plane the inverse of the scalar pivot is uniformly bounded.
After division by the positive small parameter, the Schur complement is a shifted
matrix whose distance from the limiting compression tends uniformly to zero.
-/

namespace CtlnCascadePadding

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `I + 𝟙 wᵀ / K` on the core coordinates. -/
noncomputable def paddingMetric (w : ι → ℝ) (K : ℝ) : Matrix ι ι ℂ :=
  1 + (K : ℂ)⁻¹ • Matrix.vecMulVec (1 : ι → ℂ) (fun i => (w i : ℂ))

/-- The limiting core compression after appending the clone of weight `K`. -/
noncomputable def paddedCompression (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ) :
    Matrix ι ι ℂ :=
  1 + (k : ℂ) • ((paddingMetric w K)⁻¹ * T)

/-- The scalar resolvent numerator that controls the rank-one correction. -/
noncomputable def resolventScalar (T : Matrix ι ι ℂ) (w : ι → ℝ) (t : ℂ) : ℂ :=
  t * ((fun i => (w i : ℂ)) ⬝ᵥ ((t • (1 : Matrix ι ι ℂ) - T)⁻¹ *ᵥ (1 : ι → ℂ)))

theorem paddingMetric_det (w : ι → ℝ) (K : ℝ) :
    (paddingMetric w K).det = ((1 + K⁻¹ * ∑ i, w i : ℝ) : ℂ) := by
  have hsum : ((fun i => (w i : ℂ)) ⬝ᵥ (1 : ι → ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.one_apply, mul_one, Complex.ofReal_sum]
  rw [paddingMetric, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hsum]
  simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-- Left multiplication by the padding metric reduces the shifted compression to a scaled
rank-one perturbation of the core resolvent pencil. -/
theorem paddedCompression_pencil_factor
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ) (z t : ℂ)
    (ht : z - 1 = (k : ℂ) * t) (hP : IsUnit (paddingMetric w K).det) :
    paddingMetric w K * (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K) =
      (k : ℂ) • ((t • (1 : Matrix ι ι ℂ) - T) +
        (t / (K : ℂ)) • Matrix.vecMulVec (1 : ι → ℂ) (fun i => (w i : ℂ))) := by
  calc
    _ = paddingMetric w K *
        (((k : ℂ) * t) • (1 : Matrix ι ι ℂ) - (k : ℂ) • ((paddingMetric w K)⁻¹ * T)) := by
          simp only [paddedCompression, ← ht, sub_smul, one_smul, sub_sub]
    _ = (k : ℂ) • (t • paddingMetric w K - T) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
            Matrix.mul_nonsing_inv_cancel_left _ _ hP, smul_sub, smul_smul]
    _ = _ := by
          rw [paddingMetric, smul_add, smul_smul, ← div_eq_mul_inv, add_sub_right_comm]

/-- The shifted compression determinant factors into the core determinant and one scalar
correction, after clearing the invertible padding metric. -/
theorem paddedCompression_pencil_det
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ) (z t : ℂ)
    (ht : z - 1 = (k : ℂ) * t) (hP : IsUnit (paddingMetric w K).det)
    (hA : IsUnit (t • (1 : Matrix ι ι ℂ) - T).det) :
    (paddingMetric w K).det * (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K).det =
      (k : ℂ) ^ Fintype.card ι *
        ((t • (1 : Matrix ι ι ℂ) - T).det * (1 + resolventScalar T w t / (K : ℂ))) := by
  let A := t • (1 : Matrix ι ι ℂ) - T
  let u := (t / (K : ℂ)) • (1 : ι → ℂ)
  let v : ι → ℂ := fun i => (w i : ℂ)
  have hscalar : v ⬝ᵥ (A⁻¹ *ᵥ u) = resolventScalar T w t / (K : ℂ) := by
    simp only [A, u, v, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, resolventScalar,
      div_eq_mul_inv]
    ac_rfl
  have hdet_unit :
      (1 + replicateRow Unit v * replicateCol Unit (A⁻¹ *ᵥ u)).det =
        1 + resolventScalar T w t / (K : ℂ) := by
    calc
      _ = (1 + replicateRow Unit v * replicateCol Unit (A⁻¹ *ᵥ u) : Matrix Unit Unit ℂ) () () :=
        Matrix.det_unique _
      _ = 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) := rfl
      _ = _ := congrArg (fun x : ℂ => 1 + x) hscalar
  rw [← Matrix.det_mul, paddedCompression_pencil_factor T w k K z t ht hP, Matrix.det_smul]
  change (k : ℂ) ^ Fintype.card ι * (A + (t / (K : ℂ)) •
    Matrix.vecMulVec (1 : ι → ℂ) v).det = _
  rw [← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_add_replicateCol_mul_replicateRow (A := A) hA u v,
    Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, hdet_unit]

/-- A pointwise resolvent bound strictly below the clone weight implies positive stability
of the padded compression. -/
theorem paddedCompression_det_ne_zero_of_lt
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ)
    (hk : 0 < k) (hw : 0 ≤ ∑ i, w i)
    (hcore : ∀ t : ℂ, t.re ≤ -(1 / k) → (t • (1 : Matrix ι ι ℂ) - T).det ≠ 0)
    (hbound : ∀ t : ℂ, t.re ≤ -(1 / k) → ‖resolventScalar T w t‖ < K)
    (z : ℂ) (hz_nonpos : z.re ≤ 0) :
    (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K).det ≠ 0 := by
  let t : ℂ := (z - 1) / (k : ℂ)
  have ht : t.re ≤ -(1 / k) := by
    dsimp only [t]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, ← neg_div]
    have hshift : z.re - 1 ≤ -1 := by
      simpa only [zero_sub] using sub_le_sub_right hz_nonpos (1 : ℝ)
    exact div_le_div_of_nonneg_right hshift hk.le
  have hK : 0 < K := (norm_nonneg _).trans_lt (hbound t ht)
  have hk₀ : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have ht_scale : z - 1 = (k : ℂ) * t := by
    exact (mul_div_cancel₀ (z - 1) hk₀).symm
  have hP : IsUnit (paddingMetric w K).det := by
    rw [isUnit_iff_ne_zero, paddingMetric_det, Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (inv_nonneg.mpr hK.le) hw)).ne'
  have hnorm : ‖resolventScalar T w t / (K : ℂ)‖ < 1 := by
    rw [Complex.norm_div, Complex.norm_of_nonneg hK.le, div_lt_one₀ hK]
    exact hbound t ht
  have hcorrection : 1 + resolventScalar T w t / (K : ℂ) ≠ 0 := by
    intro hz
    have heq : resolventScalar T w t / (K : ℂ) = -1 := eq_neg_of_add_eq_zero_right hz
    rw [heq, norm_neg, norm_one] at hnorm
    exact (lt_irrefl _) hnorm
  have hproduct := paddedCompression_pencil_det T w k K z t ht_scale hP
    (isUnit_iff_ne_zero.mpr (hcore t ht))
  intro hzero
  rw [hzero, mul_zero] at hproduct
  exact (mul_ne_zero (pow_ne_zero _ hk₀) (mul_ne_zero (hcore t ht) hcorrection)) hproduct.symm

end CtlnCascadePadding

namespace CtlnCascadeSmallParameter

open Filter Matrix Set
open scoped Matrix Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex square matrix is positive stable if its shifted determinant is nonzero
throughout the closed left half-plane. -/
def PositiveStable (A : Matrix ι ι ℂ) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → (z • (1 : Matrix ι ι ℂ) - A).det ≠ 0

theorem positiveStable_iff_spectrum {A : Matrix ι ι ℂ} :
    PositiveStable A ↔ spectrum ℂ A ⊆ {z : ℂ | 0 < z.re} := by
  constructor
  · intro h z hz
    change 0 < z.re
    by_contra! hn
    apply (spectrum.mem_iff.mp hz)
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    simpa only [Algebra.algebraMap_eq_smul_one] using h z hn
  · intro h z hz
    have hn : z ∉ spectrum ℂ A := fun hs => (not_lt_of_ge hz) (h hs)
    have hu : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hn
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

open scoped Matrix.Norms.Operator in
/-- Stability persists in a neighborhood of a positive-stable finite matrix. -/
private theorem eventually_positiveStable {A : Matrix ι ι ℂ} (hA : PositiveStable A) :
    ∀ᶠ M in 𝓝 A, PositiveStable M := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((upperHemicontinuous_spectrum ℂ (Matrix ι ι ℂ)).forall_isOpen
    A _ hopen (positiveStable_iff_spectrum.mp hA)).mono
      (fun _ h => positiveStable_iff_spectrum.mpr h)

/-- Eliminate the scalar pivot and divide the remaining shifted block by the parameter. -/
private theorem block_shift_det_ne_zero
    (a e z : ℂ) (B : Matrix Unit ι ℂ) (C : Matrix ι Unit ℂ) (D : Matrix ι ι ℂ)
    (hp : z - a ≠ 0) (he : e ≠ 0)
    (hD : ((z / e) • (1 : Matrix ι ι ℂ) -
      (D + (e * (z - a)⁻¹) • (C * B))).det ≠ 0) :
    (z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) -
      fromBlocks (a • (1 : Matrix Unit Unit ℂ)) (e • B) (e • C) (e • D)).det ≠ 0 := by
  let p := z - a
  have hpInv : (p • (1 : Matrix Unit Unit ℂ)) * (p⁻¹ • (1 : Matrix Unit Unit ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hp, one_smul]
  let pivotInv : Invertible (p • (1 : Matrix Unit Unit ℂ)) :=
    invertibleOfRightInverse _ _ hpInv
  have hpDet : (p • (1 : Matrix Unit Unit ℂ)).det = p := by
    rw [Matrix.det_unique]
    simp
  have hscalar : z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) =
      fromBlocks (z • (1 : Matrix Unit Unit ℂ)) 0 0 (z • (1 : Matrix ι ι ℂ)) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [smul_zero]
  have hshift : z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) -
      fromBlocks (a • (1 : Matrix Unit Unit ℂ)) (e • B) (e • C) (e • D) =
      fromBlocks (p • (1 : Matrix Unit Unit ℂ)) ((-e) • B) ((-e) • C)
        (z • (1 : Matrix ι ι ℂ) - e • D) := by
    rw [hscalar, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [← sub_eq_add_neg, zero_sub, neg_smul, p, sub_smul]
  have hleft : ((-e) • C) * (p⁻¹ • (1 : Matrix Unit Unit ℂ)) = ((-e) * p⁻¹) • C := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hcorrection : (((-e) * p⁻¹) • C) * ((-e) • B) =
      (e * (e * p⁻¹)) • (C * B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (-e) * p⁻¹ * (-e) = e * (e * p⁻¹) by ring]
  have hschur : (z • (1 : Matrix ι ι ℂ) - e • D) -
      ((-e) • C) * (p⁻¹ • (1 : Matrix Unit Unit ℂ)) * ((-e) • B) =
      e • ((z / e) • (1 : Matrix ι ι ℂ) - (D + (e * p⁻¹) • (C * B))) := by
    rw [hleft, hcorrection, smul_sub, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ z he, sub_sub]
  rw [hshift, Matrix.det_fromBlocks₁₁, invOf_eq_right_inv hpInv, hschur, hpDet, Matrix.det_smul]
  exact mul_ne_zero hp (mul_ne_zero (pow_ne_zero _ he) hD)

/-- A block matrix with a positive limiting scalar pivot and positive-stable limiting
compression is positive stable for all sufficiently small positive parameters. -/
theorem positiveStable_fromBlocks_small_parameter
    (a : ℝ → ℂ) (B : ℝ → Matrix Unit ι ℂ) (C : ℝ → Matrix ι Unit ℂ)
    (D : ℝ → Matrix ι ι ℂ)
    (ha : ContinuousAt a 0) (hB : ContinuousAt B 0) (hC : ContinuousAt C 0)
    (hD : ContinuousAt D 0) (ha₀ : 0 < (a 0).re) (hD₀ : PositiveStable (D 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      PositiveStable (fromBlocks (a ε • (1 : Matrix Unit Unit ℂ))
        ((ε : ℂ) • B ε) ((ε : ℂ) • C ε) ((ε : ℂ) • D ε)) := by
  let margin := (a 0).re / 2
  have hmargin : 0 < margin := half_pos ha₀
  have haNear : ∀ᶠ ε in 𝓝 (0 : ℝ), margin < (a ε).re :=
    (Complex.continuous_re.continuousAt.comp ha).tendsto.eventually
      (Ioi_mem_nhds (half_lt_self ha₀))
  let correction (ε : ℝ) (r : ℂ) := D ε + ((ε : ℂ) * r) • (C ε * B ε)
  have hstableNear : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ r ∈ Metric.closedBall (0 : ℂ) margin⁻¹, PositiveStable (correction ε r) := by
    refine (isCompact_closedBall (0 : ℂ) margin⁻¹).eventually_forall_of_forall_eventually ?_
    intro r _
    have hmul : Continuous (fun x : Matrix ι Unit ℂ × Matrix Unit ι ℂ => x.1 * x.2) :=
      continuous_fst.matrix_mul continuous_snd
    have hfst : ContinuousAt (Prod.fst : ℝ × ℂ → ℝ) (0, r) := continuousAt_fst
    have hpair : ContinuousAt (fun x : ℝ × ℂ => (C x.1, B x.1)) (0, r) := by
      have hCfst := ContinuousAt.comp (x := ((0 : ℝ), r)) (f := Prod.fst) (g := C) hC hfst
      have hBfst := ContinuousAt.comp (x := ((0 : ℝ), r)) (f := Prod.fst) (g := B) hB hfst
      exact hCfst.prodMk hBfst
    have hCB : ContinuousAt (fun x : ℝ × ℂ => C x.1 * B x.1) (0, r) :=
      hmul.continuousAt.comp hpair
    have hcast : ContinuousAt (fun x : ℝ × ℂ => (x.1 : ℂ)) (0, r) :=
      Complex.continuous_ofReal.continuousAt.comp hfst
    have hscalar : ContinuousAt (fun x : ℝ × ℂ => (x.1 : ℂ) * x.2) (0, r) :=
      hcast.mul continuousAt_snd
    have hcont : ContinuousAt (fun x : ℝ × ℂ => correction x.1 x.2) (0, r) := by
      have hDfst := ContinuousAt.comp (x := ((0 : ℝ), r)) (f := Prod.fst) (g := D) hD hfst
      exact hDfst.add (hscalar.smul hCB)
    have hzero : correction 0 r = D 0 := by simp [correction]
    have hlocal := eventually_positiveStable hD₀
    rw [← hzero] at hlocal
    exact hcont.tendsto.eventually hlocal
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (haNear.and hstableNear)
  refine ⟨δ, hδ, fun ε hε hεδ z hz => ?_⟩
  have hdist : dist ε (0 : ℝ) < δ := by simpa [Real.dist_eq, abs_of_pos hε] using hεδ
  obtain ⟨haε, hstableε⟩ := hnear hdist
  have hpNorm : margin ≤ ‖z - a ε‖ := calc
    margin ≤ -(z - a ε).re := by rw [Complex.sub_re]; linarith only [haε, hz]
    _ ≤ |(z - a ε).re| := neg_le_abs _
    _ ≤ ‖z - a ε‖ := Complex.abs_re_le_norm _
  have hp : z - a ε ≠ 0 := norm_pos_iff.mp (hmargin.trans_le hpNorm)
  have hr : (z - a ε)⁻¹ ∈ Metric.closedBall (0 : ℂ) margin⁻¹ := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_anti₀ hmargin hpNorm
  have hzScaled : (z / (ε : ℂ)).re ≤ 0 := by
    rw [Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg hz hε.le
  exact block_shift_det_ne_zero _ _ _ _ _ _ hp (Complex.ofReal_ne_zero.mpr hε.ne')
    (hstableε _ hr _ hzScaled)

/-- Given coordinates separating the positive rank-one direction from the kernel of the
leading matrix, positive stability of the limiting compression implies positive stability
of the full perturbed matrix for all sufficiently small positive parameters. The compression
is the lower-right block of the perturbing matrix in these coordinates. -/
theorem positiveStable_rankOne_small_parameter
    {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (B : ℝ → Matrix n n ℂ) (c : ℝ → ℂ) (a : ℂ)
    (P : Matrix (Unit ⊕ ι) n ℂ) (Q : Matrix n (Unit ⊕ ι) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hR : P * R * Q = fromBlocks (a • (1 : Matrix Unit Unit ℂ)) 0 0 0)
    (hB : ContinuousAt B 0) (hc : ContinuousAt c 0) (ha : 0 < (c 0 * a).re)
    (hcomp : PositiveStable (P * B 0 * Q).toBlocks₂₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      PositiveStable (c ε • R + (ε : ℂ) • B ε) := by
  let G (ε : ℝ) := P * B ε * Q
  let pivot (ε : ℝ) := c ε * a + (ε : ℂ) * G ε (Sum.inl ()) (Sum.inl ())
  have hL : Continuous (fun V : Matrix n n ℂ => P * V) :=
    continuous_const.matrix_mul continuous_id
  have hRight : Continuous (fun V : Matrix (Unit ⊕ ι) n ℂ => V * Q) :=
    continuous_id.matrix_mul continuous_const
  have hG : ContinuousAt G 0 := hRight.continuousAt.comp (hL.continuousAt.comp hB)
  have hEntry : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ =>
      V (Sum.inl ()) (Sum.inl ())) := continuous_apply_apply _ _
  have hPivot : ContinuousAt pivot 0 := (hc.mul continuousAt_const).add
    (Complex.continuous_ofReal.continuousAt.mul (hEntry.continuousAt.comp hG))
  have h₁₂ : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => V.toBlocks₁₂) :=
    continuous_id.matrix_submatrix Sum.inl Sum.inr
  have h₂₁ : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => V.toBlocks₂₁) :=
    continuous_id.matrix_submatrix Sum.inr Sum.inl
  have h₂₂ : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => V.toBlocks₂₂) :=
    continuous_id.matrix_submatrix Sum.inr Sum.inr
  obtain ⟨δ, hδ, hstable⟩ := positiveStable_fromBlocks_small_parameter pivot
    (fun ε => (G ε).toBlocks₁₂) (fun ε => (G ε).toBlocks₂₁) (fun ε => (G ε).toBlocks₂₂)
    hPivot (h₁₂.continuousAt.comp hG) (h₂₁.continuousAt.comp hG) (h₂₂.continuousAt.comp hG)
    (by simpa [pivot] using ha) hcomp
  refine ⟨δ, hδ, fun ε hε hεδ z hz => ?_⟩
  let A := c ε • R + (ε : ℂ) • B ε
  have h₁₁ : (G ε).toBlocks₁₁ =
      G ε (Sum.inl ()) (Sum.inl ()) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    simp [Matrix.toBlocks₁₁]
  have hform : P * A * Q = fromBlocks (pivot ε • (1 : Matrix Unit Unit ℂ))
      ((ε : ℂ) • (G ε).toBlocks₁₂) ((ε : ℂ) • (G ε).toBlocks₂₁)
      ((ε : ℂ) • (G ε).toBlocks₂₂) := calc
    P * A * Q = c ε • (P * R * Q) + (ε : ℂ) • G ε := by
      simp only [A, G, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [hR]
      conv_lhs =>
        rw [Matrix.fromBlocks_smul, ← Matrix.fromBlocks_toBlocks (G ε),
          Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      simp only [smul_zero, zero_add, h₁₁, smul_smul, ← add_smul, pivot]
  have hshift : P * (z • (1 : Matrix n n ℂ) - A) * Q =
      z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) - P * A * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
  change (z • (1 : Matrix n n ℂ) - A).det ≠ 0
  rw [← Matrix.det_conj_of_mul_eq_one hPQ hQP, hshift, hform]
  exact hstable ε hε hεδ z hz

end CtlnCascadeSmallParameter

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.lean -/
section

/-!
# The padded CTLN cascade quotient

Weighted coordinates separate the rank-one term from the core compression.
At the fixed ratio `δ(1 - ε) / ε = k - 1`, the compression controls stability
and the positive core solution gives a positive padded solution for small `ε > 0`.
-/

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient

open Filter Matrix
open scoped BigOperators Matrix Topology
open CtlnCascade (CoreIndex hub nodeTwo nonedge weight U cascadeT cascadeShift)
open CtlnCascadePadding (paddingMetric paddedCompression resolventScalar)
open CtlnCascadeSmallParameter (PositiveStable)
open CtlnCascadeRowWeightBounds (nonedge_zero_or_one)
open CtlnCascadeUniformResolvent (cascade_uniform_resolvent)

abbrev PaddedIndex (k : ℕ) := Unit ⊕ CoreIndex k

/-- The clone has weight `K` and the core retains its cascade weights. -/
private noncomputable def paddedWeights (k : ℕ) (K : ℝ) : PaddedIndex k → ℝ :=
  Sum.elim (fun _ => K) (fun i => (weight k i : ℝ))

private noncomputable def coreWeight (k : ℕ) : CoreIndex k → ℂ :=
  fun i => (weight k i : ℂ)

private noncomputable def totalWeight (k : ℕ) (K : ℝ) : ℝ :=
  K + ∑ i : CoreIndex k, (weight k i : ℝ)

private theorem totalWeight_pos (k : ℕ) {K : ℝ} (hK : 0 < K) :
    0 < totalWeight k K :=
  add_pos_of_pos_of_nonneg hK (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- The padded non-edge matrix has a zero clone column and a clone row supported at the hub. -/
def paddedNonedge (k : ℕ) : Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  fromBlocks 0 (Matrix.of fun _ j => if j = hub k then 1 else 0) 0 (nonedge k)

/-- Weight each column of the padded non-edge matrix by its class size. -/
private noncomputable def weightedNonedge (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  paddedNonedge k * diagonal (fun j => (paddedWeights k K j : ℂ))

private noncomputable def leadingMatrix (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  vecMulVec (1 : PaddedIndex k → ℂ) (fun j => (paddedWeights k K j : ℂ))

/-- The actual padded quotient with parameters `ε` and `δ`. -/
noncomputable def paddedQuotient (k : ℕ) (K ε δ : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  (1 - (ε : ℂ)) • leadingMatrix k K + (ε : ℂ) • 1 +
    ((δ + ε : ℝ) : ℂ) • weightedNonedge k K

/-- Integral clone weights give the class quotient used by the clique blow-up. -/
theorem paddedQuotient_eq_quotientMatrix (k K : ℕ) (ε δ : ℝ) :
    paddedQuotient k (K : ℝ) ε δ =
      CtlnCascadeCliqueBlowup.quotientMatrix (Sum.elim (fun _ : Unit => K) (weight k))
        (paddedNonedge k) (ε : ℂ) (δ : ℂ) := by
  let p : PaddedIndex k → ℕ := Sum.elim (fun _ : Unit => K) (weight k)
  have hweights : (fun j => (paddedWeights k (K : ℝ) j : ℂ)) = (fun j => (p j : ℂ)) := by
    funext j
    dsimp only [p]
    cases j <;> simp [paddedWeights]
  let D := diagonal (fun j => (paddedWeights k (K : ℝ) j : ℂ))
  let J : Matrix (PaddedIndex k) (PaddedIndex k) ℂ := Matrix.of fun _ _ => 1
  have hlead : J * D = leadingMatrix k (K : ℝ) := by
    apply Matrix.ext
    intro i j
    dsimp only [J, D]
    simp only [Matrix.mul_diagonal, Matrix.of_apply, one_mul, leadingMatrix,
      Matrix.vecMulVec_apply, Pi.one_apply]
  change _ = (ε : ℂ) • 1 + ((1 - (ε : ℂ)) • J +
    ((δ : ℂ) + (ε : ℂ)) • paddedNonedge k) * diagonal (fun j => (p j : ℂ))
  rw [← hweights, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  change _ = (ε : ℂ) • 1 + ((1 - (ε : ℂ)) • (J * D) +
    ((δ : ℂ) + (ε : ℂ)) • weightedNonedge k (K : ℝ))
  rw [hlead, paddedQuotient, Complex.ofReal_add]
  ac_rfl

/-- The weighted mean on the padded coordinates. -/
private noncomputable def weightedMean (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) : ℂ :=
  (totalWeight k K : ℂ)⁻¹ * ((fun j => (paddedWeights k K j : ℂ)) ⬝ᵥ x)

/-- Send `(s,u)` to `(s - wᵀu/K, s𝟙 + u)`. -/
private noncomputable def fromCoordinates (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  fromBlocks 1 (-((K : ℂ)⁻¹) • replicateRow Unit (coreWeight k))
    (replicateCol Unit (1 : CoreIndex k → ℂ)) 1

/-- Recover the weighted mean and subtract it from the core entries. -/
private noncomputable def toCoordinates (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  let meanRow := (totalWeight k K : ℂ)⁻¹ • (fun j => (paddedWeights k K j : ℂ))
  Matrix.of fun i =>
    match i with
    | .inl _ => meanRow
    | .inr i => (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) (.inr i) - meanRow

private theorem fromCoordinates_clone (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) :
    (fromCoordinates k K *ᵥ x) (.inl ()) =
      x (.inl ()) - (coreWeight k ⬝ᵥ (x ∘ Sum.inr)) / (K : ℂ) := by
  rw [fromCoordinates, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.replicateRow_mulVec_eq_const, Pi.add_apply, Pi.smul_apply,
    Function.const_apply, Function.comp_apply, smul_eq_mul, neg_mul]
  rw [div_eq_mul_inv, mul_comm ((K : ℂ)⁻¹), sub_eq_add_neg]

private theorem fromCoordinates_core (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) (i : CoreIndex k) :
    (fromCoordinates k K *ᵥ x) (.inr i) = x (.inl ()) + x (.inr i) := by
  rw [fromCoordinates, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Matrix.one_mulVec, Pi.add_apply, Function.comp_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, Pi.one_apply,
    one_mul, Function.comp_apply, Fintype.sum_unique]

private theorem toCoordinates_mean (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) :
    (toCoordinates k K *ᵥ x) (.inl ()) = weightedMean k K x := by
  change ((totalWeight k K : ℂ)⁻¹ • (fun j => (paddedWeights k K j : ℂ))) ⬝ᵥ x = _
  rw [smul_dotProduct, smul_eq_mul, weightedMean]

private theorem toCoordinates_core (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) (i : CoreIndex k) :
    (toCoordinates k K *ᵥ x) (.inr i) = x (.inr i) - weightedMean k K x := by
  change ((1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) (.inr i) -
    (totalWeight k K : ℂ)⁻¹ • (fun j => (paddedWeights k K j : ℂ))) ⬝ᵥ x = _
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, weightedMean]
  change ((1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) *ᵥ x) (.inr i) - _ = _
  rw [Matrix.one_mulVec]

/-- The weighted sum vanishes on the core-coordinate subspace, where `s = 0`. -/
private theorem weightedSum_fromCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K)
    (x : PaddedIndex k → ℂ) :
    (fun j => (paddedWeights k K j : ℂ)) ⬝ᵥ (fromCoordinates k K *ᵥ x) =
      (totalWeight k K : ℂ) * x (.inl ()) := by
  have hcast : (totalWeight k K : ℂ) = (K : ℂ) + ∑ i, coreWeight k i := by
    simp only [totalWeight, Complex.ofReal_add, Complex.ofReal_sum, coreWeight,
      Complex.ofReal_natCast]
  have hclone : (fun _ : Unit => (K : ℂ)) ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inl) =
      (K : ℂ) * (fromCoordinates k K *ᵥ x) (.inl ()) := by
    simp only [dotProduct, Fintype.sum_unique, Function.comp_apply]
  have hcore : coreWeight k ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inr) =
      (∑ i, coreWeight k i) * x (.inl ()) + coreWeight k ⬝ᵥ (x ∘ Sum.inr) := by
    simp only [dotProduct, Function.comp_apply, fromCoordinates_core, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
  have hK₀ : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  rw [Matrix.dotProduct_block]
  change ((fun _ : Unit => (K : ℂ)) ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inl)) +
    coreWeight k ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inr) = _
  rw [hclone, hcore, hcast, fromCoordinates_clone, mul_sub, mul_div_cancel₀ _ hK₀]
  ring

private theorem toCoordinates_mul_fromCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K) :
    toCoordinates k K * fromCoordinates k K = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  have hn : (totalWeight k K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (totalWeight_pos k hK).ne'
  have hmean : weightedMean k K (fromCoordinates k K *ᵥ x) = x (.inl ()) := by
    rw [weightedMean, weightedSum_fromCoordinates k hK, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext i
  cases i with
  | inl i => cases i; rw [toCoordinates_mean, hmean]
  | inr i => rw [toCoordinates_core, hmean, fromCoordinates_core]; ring

private theorem fromCoordinates_mul_toCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K) :
    fromCoordinates k K * toCoordinates k K = 1 :=
  mul_eq_one_comm.mp (toCoordinates_mul_fromCoordinates k hK)

private theorem leadingMatrix_conjugate (k : ℕ) {K : ℝ} (hK : 0 < K) :
    toCoordinates k K * leadingMatrix k K * fromCoordinates k K =
      fromBlocks ((totalWeight k K : ℂ) • (1 : Matrix Unit Unit ℂ)) 0 0 0 := by
  let D : Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
    fromBlocks ((totalWeight k K : ℂ) • (1 : Matrix Unit Unit ℂ)) 0 0 0
  have hlead (x : PaddedIndex k → ℂ) (i : PaddedIndex k) :
      (leadingMatrix k K *ᵥ (fromCoordinates k K *ᵥ x)) i =
        (totalWeight k K : ℂ) * x (.inl ()) := by
    rw [← weightedSum_fromCoordinates k hK x]
    simp only [leadingMatrix, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.one_apply, one_mul]
  have hD (x : PaddedIndex k → ℂ) : D *ᵥ x =
      Sum.elim (fun a => (totalWeight k K : ℂ) * x (.inl a)) (0 : CoreIndex k → ℂ) := by
    dsimp only [D]
    rw [Matrix.fromBlocks_mulVec]
    funext i
    cases i with
    | inl a =>
        simp only [Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    | inr i =>
        simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  have hcomm : leadingMatrix k K * fromCoordinates k K = fromCoordinates k K * D := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    simp only [← Matrix.mulVec_mulVec]
    funext i
    rw [hlead]
    cases i with
    | inl i =>
        cases i
        simp only [fromCoordinates_clone, hD, Sum.elim_inl, Sum.elim_comp_inr,
          dotProduct_zero, zero_div, sub_zero]
    | inr i =>
        simp only [fromCoordinates_core, hD, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
  change _ = D
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, toCoordinates_mul_fromCoordinates k hK,
    Matrix.one_mul]

private theorem paddingMetric_mulVec (k : ℕ) (K : ℝ) (u : CoreIndex k → ℂ) (i : CoreIndex k) :
    (paddingMetric (fun j => (weight k j : ℝ)) K *ᵥ u) i =
      u i + (coreWeight k ⬝ᵥ u) / (K : ℂ) := by
  have hcast : (fun j : CoreIndex k => ((weight k j : ℝ) : ℂ)) = coreWeight k := by
    funext j
    exact Complex.ofReal_natCast _
  have houter : (vecMulVec (1 : CoreIndex k → ℂ) (coreWeight k) *ᵥ u) i =
      coreWeight k ⬝ᵥ u := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, one_mul]
  simp only [paddingMetric, hcast, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, houter]
  rw [div_eq_mul_inv, mul_comm ((K : ℂ)⁻¹)]

private theorem paddingMetric_toCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K)
    (x : PaddedIndex k → ℂ) :
    paddingMetric (fun j => (weight k j : ℝ)) K *ᵥ ((toCoordinates k K *ᵥ x) ∘ Sum.inr) =
      fun i => x (.inr i) - x (.inl ()) := by
  have hx : fromCoordinates k K *ᵥ (toCoordinates k K *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, fromCoordinates_mul_toCoordinates k hK, Matrix.one_mulVec]
  funext i
  have hclone := congrFun hx (Sum.inl ())
  have hcore := congrFun hx (Sum.inr i)
  rw [fromCoordinates_clone] at hclone
  rw [fromCoordinates_core] at hcore
  rw [paddingMetric_mulVec, Function.comp_apply]
  linear_combination hcore - hclone

private theorem paddingMetric_det_isUnit (k : ℕ) {K : ℝ} (hK : 0 < K) :
    IsUnit (paddingMetric (fun j => (weight k j : ℝ)) K).det := by
  rw [isUnit_iff_ne_zero, CtlnCascadePadding.paddingMetric_det, Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (inv_nonneg.mpr hK.le) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))).ne'

private theorem weightedNonedge_blocks (k : ℕ) (K : ℝ) :
    weightedNonedge k K = fromBlocks 0 (Matrix.of fun _ j => if j = hub k then 1 else 0)
      0 (nonedge k * diagonal (coreWeight k)) := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simp [weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · by_cases hj : j = hub k
    · subst j
      simp [weightedNonedge, paddedNonedge, paddedWeights, Matrix.mul_diagonal, hub, weight]
    · simp [weightedNonedge, paddedNonedge, Matrix.mul_diagonal, hj]
  · simp [weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · simp [weightedNonedge, paddedNonedge, paddedWeights, Matrix.mul_diagonal, coreWeight]

section CoreDifference

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (hit)

private theorem weightedNonedge_coreDifference (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) :
    (fun i : CoreIndex k => (weightedNonedge k K *ᵥ x) (.inr i) -
      (weightedNonedge k K *ᵥ x) (.inl ())) = cascadeT k *ᵥ (x ∘ Sum.inr) := by
  rw [weightedNonedge_blocks, Matrix.fromBlocks_mulVec]
  funext i
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add, Matrix.mulVec,
    dotProduct, Matrix.mul_diagonal, Matrix.of_apply, cascadeT, coreWeight, hit, sub_mul,
    Finset.sum_sub_distrib]

end CoreDifference

private theorem weightedNonedge_compression (k : ℕ) {K : ℝ} (hK : 0 < K) :
    (toCoordinates k K * weightedNonedge k K * fromCoordinates k K).toBlocks₂₂ =
      (paddingMetric (fun j => (weight k j : ℝ)) K)⁻¹ * cascadeT k := by
  refine Matrix.ext_iff_mulVec.mpr fun u => ?_
  let x : PaddedIndex k → ℂ := Sum.elim (0 : Unit → ℂ) u
  let A := toCoordinates k K * weightedNonedge k K * fromCoordinates k K
  have hblock : A.toBlocks₂₂ *ᵥ u = (A *ᵥ x) ∘ Sum.inr := by
    funext i
    change (A (.inr i) ∘ Sum.inr) ⬝ᵥ u = A (.inr i) ⬝ᵥ x
    have hsplit := Matrix.dotProduct_block (A (.inr i)) x
    dsimp only [x] at hsplit ⊢
    simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero, zero_add] using hsplit.symm
  let G := paddingMetric (fun j => (weight k j : ℝ)) K
  let y := weightedNonedge k K *ᵥ (fromCoordinates k K *ᵥ x)
  have hcore : (fromCoordinates k K *ᵥ x) ∘ Sum.inr = u := by
    funext i
    change (fromCoordinates k K *ᵥ x) (.inr i) = u i
    rw [fromCoordinates_core]
    exact zero_add (u i)
  have hG : G *ᵥ ((toCoordinates k K *ᵥ y) ∘ Sum.inr) = cascadeT k *ᵥ u := by
    dsimp only [G]
    rw [paddingMetric_toCoordinates k hK]
    dsimp only [y]
    rw [weightedNonedge_coreDifference, hcore]
  change A.toBlocks₂₂ *ᵥ u = (G⁻¹ * cascadeT k) *ᵥ u
  calc
    A.toBlocks₂₂ *ᵥ u = (A *ᵥ x) ∘ Sum.inr := hblock
    _ = (toCoordinates k K *ᵥ y) ∘ Sum.inr := by
      dsimp only [A, y]
      simp only [← Matrix.mulVec_mulVec]
    _ = G⁻¹ *ᵥ (G *ᵥ ((toCoordinates k K *ᵥ y) ∘ Sum.inr)) := by
      rw [Matrix.mulVec_mulVec _ G⁻¹ G,
        Matrix.nonsing_inv_mul G (paddingMetric_det_isUnit k hK), Matrix.one_mulVec]
    _ = (G⁻¹ * cascadeT k) *ᵥ u := by rw [hG, Matrix.mulVec_mulVec]

/-- In the weighted coordinates the limiting perturbation has lower-right block
`I + k (I + 𝟙 wᵀ/K)⁻¹ T`. -/
private theorem paddedQuotient_compression (k : ℕ) {K : ℝ} (hK : 0 < K) :
    (toCoordinates k K * (1 + (k : ℂ) • weightedNonedge k K) *
      fromCoordinates k K).toBlocks₂₂ =
      paddedCompression (cascadeT k) (fun j => (weight k j : ℝ)) (k : ℝ) K := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    toCoordinates_mul_fromCoordinates k hK]
  have hone : (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ).toBlocks₂₂ = 1 :=
    Matrix.submatrix_one (α := ℂ) (Sum.inr : CoreIndex k → PaddedIndex k) Sum.inr_injective
  change (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ).toBlocks₂₂ +
    (k : ℂ) • (toCoordinates k K * weightedNonedge k K *
      fromCoordinates k K).toBlocks₂₂ = _
  rw [hone, weightedNonedge_compression k hK, paddedCompression, Complex.ofReal_natCast]

private theorem positiveStable_compression (k : ℕ) (hk : 3 ≤ k) {K : ℝ}
    (hsize : 10 * (32 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ^ 14 ≤ K) :
    PositiveStable (paddedCompression (cascadeT k) (fun j => (weight k j : ℝ)) (k : ℝ) K) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hres (t : ℂ) (ht : t.re ≤ -(1 / (k : ℝ))) :
      (t • (1 : Matrix (CoreIndex k) (CoreIndex k) ℂ) - cascadeT k).det ≠ 0 ∧
        ‖resolventScalar (cascadeT k) (fun j => (weight k j : ℝ)) t‖ < K := by
    obtain ⟨hdet, hbound⟩ := cascade_uniform_resolvent k hk K hsize t ht
    rw [cascadeShift, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hdet hbound
    exact ⟨hdet, by simpa only [resolventScalar, Complex.ofReal_natCast] using hbound⟩
  exact CtlnCascadePadding.paddedCompression_det_ne_zero_of_lt
    (cascadeT k) (fun j => (weight k j : ℝ)) (k : ℝ) K hkpos
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun t ht => (hres t ht).1) (fun t ht => (hres t ht).2)

private noncomputable def coefficient (k : ℕ) (ε : ℝ) : ℝ :=
  1 + ((k : ℝ) - 1) / (1 - ε)

/-- At the fixed ratio `δ(1-ε)/ε = k-1`, the padded quotient is positive stable for
all sufficiently small positive `ε` at each clone weight satisfying the resolvent bound. -/
theorem positiveStable_paddedQuotient (k : ℕ) (hk : 3 ≤ k) {K : ℝ}
    (hsize : 10 * (32 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ^ 14 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < r →
      PositiveStable (paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε))) := by
  have hbound := (cascade_uniform_resolvent k hk K hsize
    (-(1 / (k : ℝ)) : ℝ) (by simp)).2
  have hK : 0 < K := (norm_nonneg _).trans_lt hbound
  let B (ε : ℝ) : Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
    1 + (coefficient k ε : ℂ) • weightedNonedge k K
  let c (ε : ℝ) : ℂ := 1 - (ε : ℂ)
  have hcoef : ContinuousAt (coefficient k) 0 :=
    continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) (by norm_num))
  have hB : ContinuousAt B 0 := by
    dsimp only [B]
    exact continuousAt_const.add
      ((Complex.continuous_ofReal.continuousAt.comp hcoef).smul continuousAt_const)
  have hc : ContinuousAt c 0 := by
    dsimp only [c]
    exact continuousAt_const.sub Complex.continuous_ofReal.continuousAt
  have hcoef₀ : coefficient k 0 = k := by simp [coefficient]
  have ha : 0 < (c 0 * (totalWeight k K : ℂ)).re := by
    dsimp only [c]
    simpa using totalWeight_pos k hK
  have hcomp : PositiveStable (toCoordinates k K * B 0 * fromCoordinates k K).toBlocks₂₂ := by
    dsimp only [B]
    rw [hcoef₀, Complex.ofReal_natCast, paddedQuotient_compression k hK]
    exact positiveStable_compression k hk hsize
  obtain ⟨r, hr, hstable⟩ := CtlnCascadeSmallParameter.positiveStable_rankOne_small_parameter
    (leadingMatrix k K) B c (totalWeight k K : ℂ) (toCoordinates k K) (fromCoordinates k K)
    (toCoordinates_mul_fromCoordinates k hK) (fromCoordinates_mul_toCoordinates k hK)
    (leadingMatrix_conjugate k hK) hB hc ha hcomp
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun ε hε hεr => ?_⟩
  have hsplit : ((((k : ℝ) - 1) * ε / (1 - ε) + ε : ℝ) : ℂ) =
      (ε : ℂ) * (coefficient k ε : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [coefficient, div_eq_mul_inv]
    ring
  have hquot : paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) =
      c ε • leadingMatrix k K + (ε : ℂ) • B ε := by
    rw [paddedQuotient]
    dsimp only [B, c]
    rw [smul_add, smul_smul, hsplit, add_assoc]
  rw [hquot]
  exact hstable ε hε (hεr.trans_le (min_le_left _ _))

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonsingular limit with strictly positive inverse applied to ones preserves both
properties in a neighborhood of zero. -/
private theorem eventually_inverse_mulVec_one_pos (B : ℝ → Matrix ι ι ℝ)
    (hB : ContinuousAt B 0) (hdet : (B 0).det ≠ 0)
    (hpos : ∀ i, 0 < ((B 0)⁻¹ *ᵥ (1 : ι → ℝ)) i) :
    ∀ᶠ ε in 𝓝 0, (B ε).det ≠ 0 ∧ ∀ i, 0 < ((B ε)⁻¹ *ᵥ (1 : ι → ℝ)) i := by
  have hdetCont : ContinuousAt (fun ε => (B ε).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp hB
  have hInv : ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) (B 0) := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hMul : Continuous (fun A : Matrix ι ι ℝ => A *ᵥ (1 : ι → ℝ)) :=
    continuous_id.matrix_mulVec continuous_const
  have hb : ContinuousAt (fun ε => (B ε)⁻¹ *ᵥ (1 : ι → ℝ)) 0 :=
    hMul.continuousAt.comp (hInv.comp hB)
  refine (hdetCont.eventually_ne hdet).and (Filter.eventually_all.mpr fun i => ?_)
  exact continuousAt_const.eventually_lt ((continuous_apply i).continuousAt.comp hb) (hpos i)

omit [DecidableEq ι] in
/-- The rank-one quotient has the displayed positive solution whenever `B b = 𝟙`,
`b` is strictly positive, and the weights are nonnegative. -/
private theorem positive_rankOne_solve (B : Matrix ι ι ℝ) (p b : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hp : ∀ i, 0 ≤ p i) (hbpos : ∀ i, 0 < b i)
    (hb : B *ᵥ b = 1) :
    let d := ε + (1 - ε) * (p ⬝ᵥ b)
    0 < d ∧ (∀ i, 0 < b i / d) ∧
      ((1 - ε) • vecMulVec (1 : ι → ℝ) p + ε • B) *ᵥ (fun i => b i / d) = 1 := by
  let d := ε + (1 - ε) * (p ⬝ᵥ b)
  have hdot : 0 ≤ p ⬝ᵥ b := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hbpos i).le
  have hd : 0 < d := add_pos_of_pos_of_nonneg hε (mul_nonneg (sub_nonneg.mpr hε₁) hdot)
  have hR : vecMulVec (1 : ι → ℝ) p *ᵥ b = (p ⬝ᵥ b) • (1 : ι → ℝ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, one_mul,
      Pi.smul_apply, smul_eq_mul, mul_one]
  have hscaled : (fun i => b i / d) = d⁻¹ • b := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨hd, fun i => div_pos (hbpos i) hd, ?_⟩
  change ((1 - ε) • vecMulVec (1 : ι → ℝ) p + ε • B) *ᵥ (fun i => b i / d) = 1
  simp only [hscaled, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, hR, hb]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [show (1 - ε) * (p ⬝ᵥ b) + ε = d from add_comm _ _, inv_mul_cancel₀ hd.ne']

private theorem det_one_add_int_smul_ne_zero (A : Matrix ι ι ℤ) (k : ℕ) (hk : 1 < k) :
    (1 + (k : ℝ) • A.map (Int.castRingHom ℝ)).det ≠ 0 := by
  let D : Matrix ι ι ℤ := 1 + (k : ℤ) • A
  have mapD (R : Type) [CommRing R] :
      (Int.castRingHom R).mapMatrix D = 1 + (k : R) • A.map (Int.castRingHom R) := by
    change (Int.castRingHom R).mapMatrix (1 + (k : ℤ) • A) = _
    rw [map_add, map_one]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, map_natCast]
  have hD : D.det ≠ 0 := by
    let : Fact (1 < k) := ⟨hk⟩
    have hmod : (Int.castRingHom (ZMod k)) D.det = 1 := by
      rw [RingHom.map_det, mapD, ZMod.natCast_self, zero_smul, add_zero, Matrix.det_one]
    intro hz
    rw [hz, map_zero] at hmod
    exact zero_ne_one hmod
  rw [← mapD ℝ, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hD

end General

private theorem nonedge_integral (k : ℕ) (i j : CoreIndex k) :
    ∃ m : ℤ, (m : ℂ) = nonedge k i j := by
  rcases nonedge_zero_or_one k i j with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

private noncomputable def coreWeighted (k : ℕ) : Matrix (CoreIndex k) (CoreIndex k) ℝ :=
  Matrix.of fun i j => (nonedge k i j).re * (weight k j : ℝ)

private theorem ofReal_coreWeighted (k : ℕ) (i j : CoreIndex k) :
    (coreWeighted k i j : ℂ) = nonedge k i j * (weight k j : ℂ) := by
  obtain ⟨m, hm⟩ := nonedge_integral k i j
  simp only [coreWeighted, Matrix.of_apply, ← hm, Complex.intCast_re, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_natCast]

private noncomputable def coreBlock (k : ℕ) (c : ℝ) : Matrix (CoreIndex k) (CoreIndex k) ℝ :=
  1 + c • coreWeighted k

private theorem coreBlock_det_ne_zero (k : ℕ) (hk : 1 < k) :
    (coreBlock k k).det ≠ 0 := by
  let A : Matrix (CoreIndex k) (CoreIndex k) ℤ := Matrix.of fun i j =>
    (nonedge_integral k i j).choose * (weight k j : ℤ)
  have hA : A.map (Int.castRingHom ℝ) = coreWeighted k := by
    apply Matrix.ext
    intro i j
    have hentry := congrArg Complex.re (nonedge_integral k i j).choose_spec
    simp only [Complex.intCast_re] at hentry
    simp only [A, Matrix.map_apply, Matrix.of_apply, coreWeighted, map_mul, map_natCast]
    rw [show (Int.castRingHom ℝ) (nonedge_integral k i j).choose = _ from hentry]
  simpa only [coreBlock, hA] using det_one_add_int_smul_ne_zero A k hk

private theorem coreBlock_map (k : ℕ) : (coreBlock k k).map Complex.ofRealHom =
    1 + (k : ℂ) • (nonedge k * diagonal (fun j => (weight k j : ℂ))) := by
  apply Matrix.ext
  intro i j
  simp only [coreBlock, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    ofReal_coreWeighted, Matrix.mul_diagonal]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private noncomputable def hubRow (k : ℕ) : Matrix Unit (CoreIndex k) ℝ :=
  Matrix.of fun _ j => if j = hub k then 1 else 0

private noncomputable def paddedWeighted (k : ℕ) : Matrix (PaddedIndex k) (PaddedIndex k) ℝ :=
  fromBlocks 0 (hubRow k) 0 (coreWeighted k)

private noncomputable def paddedPerturbation (k : ℕ) (ε : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℝ :=
  1 + coefficient k ε • paddedWeighted k

private theorem paddedPerturbation_zero (k : ℕ) :
    paddedPerturbation k 0 = fromBlocks 1 ((k : ℝ) • hubRow k) 0 (coreBlock k k) := by
  have hcoef : coefficient k 0 = (k : ℝ) := by simp [coefficient]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [paddedPerturbation, hcoef, paddedWeighted, coreBlock, Matrix.one_apply]

private theorem paddedPerturbation_det_ne_zero (k : ℕ) (hk : 3 ≤ k) :
    (paddedPerturbation k 0).det ≠ 0 := by
  rw [paddedPerturbation_zero, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  exact coreBlock_det_ne_zero k (by omega)

private theorem exists_positive_limit_solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ y : PaddedIndex k → ℝ, (∀ i, 0 < y i) ∧ paddedPerturbation k 0 *ᵥ y = 1 := by
  obtain ⟨v, hvpos, hvℂ⟩ := CtlnCascadePositiveCore.exists_positive_core_solution k hk
  have hv : coreBlock k k *ᵥ v = 1 := by
    funext i
    apply Complex.ofReal_injective
    change Complex.ofRealHom ((coreBlock k k *ᵥ v) i) = (1 : ℂ)
    rw [RingHom.map_mulVec, coreBlock_map]
    exact congrFun hvℂ i
  have hrow : coreWeighted k (nodeTwo k) = hubRow k () := by
    funext j
    change (if j = hub k then (1 : ℂ) else 0).re * (weight k j : ℝ) = hubRow k () j
    by_cases hj : j = hub k
    · subst j
      have hweight : weight k (hub k) = 1 := rfl
      simp [hubRow, hweight]
    · simp [hubRow, hj]
  have hhub (u : Unit) : (hubRow k *ᵥ v) u = v (hub k) := by
    cases u
    simp [Matrix.mulVec, dotProduct, hubRow, ite_mul]
  have htwo : v (nodeTwo k) + (k : ℝ) * v (hub k) = 1 := by
    have h := congrFun hv (nodeTwo k)
    rw [coreBlock, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h
    have heq : (coreWeighted k *ᵥ v) (nodeTwo k) = (hubRow k *ᵥ v) () := by
      change coreWeighted k (nodeTwo k) ⬝ᵥ v = hubRow k () ⬝ᵥ v
      rw [hrow]
    rw [heq, hhub] at h
    exact h
  let y : PaddedIndex k → ℝ := Sum.elim (fun _ => v (nodeTwo k)) v
  refine ⟨y, ?_, ?_⟩
  · rintro (u | i)
    · exact hvpos (nodeTwo k)
    · exact hvpos i
  · rw [paddedPerturbation_zero, Matrix.fromBlocks_mulVec]
    funext i
    rcases i with u | i
    · simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply, y]
      have hhub' :
          (hubRow k *ᵥ
            (Sum.elim (fun _ : Unit => v (nodeTwo k)) v ∘ Sum.inr)) u = v (hub k) := by
        cases u
        simp [Matrix.mulVec, dotProduct, hubRow, ite_mul]
      rw [hhub', Pi.one_apply]
      exact htwo
    · simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add]
      exact congrFun hv i

private theorem paddedWeighted_map (k : ℕ) (K : ℝ) :
    (paddedWeighted k).map Complex.ofReal = weightedNonedge k K := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simp [paddedWeighted, weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · by_cases hj : j = hub k
    · subst j
      simp [paddedWeighted, weightedNonedge, paddedNonedge, paddedWeights, hubRow,
        Matrix.mul_diagonal, hub, weight]
    · simp [paddedWeighted, weightedNonedge, paddedNonedge, hubRow, Matrix.mul_diagonal, hj]
  · simp [paddedWeighted, weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · simp [paddedWeighted, weightedNonedge, paddedNonedge, paddedWeights,
      Matrix.mul_diagonal, ofReal_coreWeighted]

private theorem quotient_eq_map (k : ℕ) (K ε : ℝ) :
    ((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
      ε • paddedPerturbation k ε).map Complex.ofRealHom =
      paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) := by
  let p := paddedWeights k K
  let δ := ((k : ℝ) - 1) * ε / (1 - ε)
  have hcoeff : δ + ε = ε * coefficient k ε := by
    simp only [δ, coefficient, div_eq_mul_inv]
    ring
  change _ = (1 - (ε : ℂ)) • vecMulVec (1 : PaddedIndex k → ℂ) (fun j => (p j : ℂ)) +
    (ε : ℂ) • 1 + ((δ + ε : ℝ) : ℂ) • weightedNonedge k K
  apply Matrix.ext
  intro i j
  have hw : (paddedWeighted k i j : ℂ) = weightedNonedge k K i j :=
    congrArg (fun A : Matrix (PaddedIndex k) (PaddedIndex k) ℂ => A i j)
      (paddedWeighted_map k K)
  have h1 : ((1 : Matrix (PaddedIndex k) (PaddedIndex k) ℝ) i j : ℂ) =
      (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hcoeff]
  simp only [paddedPerturbation, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, one_mul, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, h1, hw]
  ring

/-- For every nonnegative clone weight, the padded quotient at the fixed ratio `k - 1`
has a strictly positive real solution for every sufficiently small positive `ε`. -/
theorem exists_positive_paddedQuotient_solution (k : ℕ) (hk : 3 ≤ k) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < r →
      ∃ x : PaddedIndex k → ℝ, (∀ i, 0 < x i) ∧
        paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) *ᵥ
          (fun i => (x i : ℂ)) = 1 := by
  let B := paddedPerturbation k
  let p := paddedWeights k K
  have hp (i : PaddedIndex k) : 0 ≤ p i := by
    rcases i with u | i
    · exact hK
    · exact Nat.cast_nonneg _
  have hc : ContinuousAt (coefficient k) 0 :=
    continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) (by norm_num))
  have hB : ContinuousAt B 0 := continuousAt_const.add (hc.smul continuousAt_const)
  have hdet := paddedPerturbation_det_ne_zero k hk
  obtain ⟨y, hypos, hy⟩ := exists_positive_limit_solution k hk
  have hbase : (B 0)⁻¹ *ᵥ (1 : PaddedIndex k → ℝ) = y := by
    rw [← hy, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hnear := eventually_inverse_mulVec_one_pos B hB hdet (by rw [hbase]; exact hypos)
  obtain ⟨r, hr, hrange⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun ε hε hεr => ?_⟩
  have hdist : dist ε (0 : ℝ) < r := by
    simpa [Real.dist_eq, abs_of_pos hε] using hεr.trans_le (min_le_left r 1)
  obtain ⟨hdetε, hbpos⟩ := hrange hdist
  let b := (B ε)⁻¹ *ᵥ (1 : PaddedIndex k → ℝ)
  have hb : B ε *ᵥ b = 1 := by
    change B ε *ᵥ ((B ε)⁻¹ *ᵥ (1 : PaddedIndex k → ℝ)) = 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetε),
      Matrix.one_mulVec]
  obtain ⟨_, hxpos, hx⟩ := positive_rankOne_solve (B ε) p b hε
    (hεr.le.trans (min_le_right r 1)) hp hbpos hb
  let x (i : PaddedIndex k) := b i / (ε + (1 - ε) * (p ⬝ᵥ b))
  have hsolve : ((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
      ε • paddedPerturbation k ε) *ᵥ x = 1 := hx
  refine ⟨x, hxpos, ?_⟩
  funext i
  change (paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) *ᵥ
    (Complex.ofRealHom ∘ x)) i = (1 : ℂ)
  rw [← quotient_eq_map]
  have hmap :
      (((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
          ε • paddedPerturbation k ε).map Complex.ofRealHom *ᵥ
        (Complex.ofRealHom ∘ x)) i =
        Complex.ofRealHom ((((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ)
          (paddedWeights k K) + ε • paddedPerturbation k ε) *ᵥ x) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      map_sum, map_mul]
  have hi : Complex.ofRealHom
      ((((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
        ε • paddedPerturbation k ε) *ᵥ x) i) = (1 : ℂ) := by
    have h := congrArg (fun z : ℝ => Complex.ofRealHom z) (congrFun hsolve i)
    simpa only [Pi.one_apply, map_one] using h
  exact hmap.trans hi

end D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.lean -/
section

open scoped BigOperators Polynomial

namespace CtlnCascadeNondegeneracy

open CtlnCascadeCliqueBlowup (ctlnMatrixWithParameters ctlnMatrixWithParameters_submatrix)

variable {ι : Type*} [DecidableEq ι]

/-- The real CTLN matrix `I - W` with `δ = q * e / (1 - e)`. -/
noncomputable def ctlnMatrix (N : Matrix ι ι ℝ) (q e : ℝ) : Matrix ι ι ℝ :=
  ctlnMatrixWithParameters N e (q * e / (1 - e))

/-- Restrict the rows and columns to the same finite set. -/
def principalBlock (A : Matrix ι ι ℝ) (s : Finset ι) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Every nonempty principal block and each of its all-ones column replacements
has nonzero determinant. -/
def RegularBlocks (A : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, s.Nonempty →
    let B := principalBlock A s
    B.det ≠ 0 ∧ ∀ j : s, (B.updateCol j (fun _ => 1)).det ≠ 0

private theorem principalBlock_ctlnMatrix (N : Matrix ι ι ℝ) (q e : ℝ) (s : Finset ι) :
    principalBlock (ctlnMatrix N q e) s =
      e • (1 : Matrix s s ℝ) + Matrix.of (fun _ _ => 1 - e) +
        (q * e / (1 - e) + e) • principalBlock N s :=
  ctlnMatrixWithParameters_submatrix N e (q * e / (1 - e))
    (Subtype.val : s → ι) Subtype.val_injective

/-- The principal block of `(1 - X) A(X)`, expressed over real polynomials. -/
private noncomputable def clearedMatrix (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι) :
    Matrix s s ℝ[X] :=
  Matrix.of fun i j =>
    (1 - Polynomial.X) * (Polynomial.X * Polynomial.C ((1 : Matrix s s ℝ) i j) +
      (1 - Polynomial.X)) +
    (Polynomial.C q * Polynomial.X + (1 - Polynomial.X) * Polynomial.X) *
      Polynomial.C (N i j)

private theorem eval_clearedMatrix (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι)
    {e : ℝ} (he : 1 - e ≠ 0) :
    (Polynomial.evalRingHom e).mapMatrix (clearedMatrix N q s) =
      (1 - e) • principalBlock (ctlnMatrix N q e) s := by
  have hcoeff : (1 - e) * (q * e / (1 - e) + e) = q * e + (1 - e) * e := by
    rw [mul_add, mul_comm (1 - e) (q * e / (1 - e)), div_mul_cancel₀ _ he]
  rw [principalBlock_ctlnMatrix]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    clearedMatrix, Matrix.of_apply, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, principalBlock, Matrix.submatrix_apply]
  rw [← hcoeff]
  ring

private theorem eval_clearedDet (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι)
    {e : ℝ} (he : 1 - e ≠ 0) :
    (clearedMatrix N q s).det.eval e =
      (1 - e) ^ Fintype.card s * (principalBlock (ctlnMatrix N q e) s).det := by
  change Polynomial.evalRingHom e (clearedMatrix N q s).det = _
  rw [RingHom.map_det, eval_clearedMatrix N q s he, Matrix.det_smul]

private theorem eval_clearedColDet (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι) (j : s)
    {e : ℝ} (he : 1 - e ≠ 0) :
    ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)).det.eval e =
      (1 - e) ^ Fintype.card s *
        ((principalBlock (ctlnMatrix N q e) s).updateCol j (fun _ => 1)).det := by
  -- Clearing the denominator also scales the replacement column.
  have hmap :
      (Polynomial.evalRingHom e).mapMatrix
        ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)) =
      (1 - e) • (principalBlock (ctlnMatrix N q e) s).updateCol j (fun _ => 1) := by
    have hblock := eval_clearedMatrix N q s he
    rw [RingHom.mapMatrix_apply] at hblock ⊢
    rw [Matrix.map_updateCol, hblock]
    ext i k
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateCol_self, Function.comp_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Matrix.smul_apply,
        smul_eq_mul, mul_one]
    · simp only [Matrix.updateCol_ne hk, Matrix.smul_apply]
  change Polynomial.evalRingHom e
    ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)).det = _
  rw [RingHom.map_det, hmap, Matrix.det_smul]

private theorem scalar_add_const_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : ℝ) (ha : a ≠ 0) (hrow : a + b * (Fintype.card κ : ℝ) ≠ 0) :
    let B : Matrix κ κ ℝ := a • (1 : Matrix κ κ ℝ) + Matrix.of (fun _ _ => b)
    B.det ≠ 0 ∧ ∀ j : κ, (B.updateCol j (fun _ => 1)).det ≠ 0 := by
  let B : Matrix κ κ ℝ := a • (1 : Matrix κ κ ℝ) + Matrix.of (fun _ _ => b)
  change B.det ≠ 0 ∧ ∀ j : κ, (B.updateCol j (fun _ => 1)).det ≠ 0
  have hab : a * (b / a) = b := by rw [mul_comm, div_mul_cancel₀ _ ha]
  have hfactor : B =
      a • (1 + Matrix.vecMulVec (fun _ : κ => b / a) (fun _ : κ => (1 : ℝ))) := by
    ext i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.vecMulVec_apply, mul_one, mul_add, hab]
  have hdot : (fun _ : κ => (1 : ℝ)) ⬝ᵥ (fun _ : κ => b / a) =
      (Fintype.card κ : ℝ) * (b / a) := by
    simp [dotProduct, nsmul_eq_mul]
  have hratio : 1 + (Fintype.card κ : ℝ) * (b / a) =
      (a + b * (Fintype.card κ : ℝ)) / a := by
    apply (eq_div_iff ha).2
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha, mul_comm (Fintype.card κ : ℝ) b]
  have hdet : B.det ≠ 0 := by
    rw [hfactor, Matrix.det_smul, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow, hdot, hratio]
    exact mul_ne_zero (pow_ne_zero _ ha) (div_ne_zero hrow ha)
  have hsum (i : κ) : ∑ k, B i k = a + b * (Fintype.card κ : ℝ) := by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm (Fintype.card κ : ℝ) b]
  have hones :
      (fun i : κ => ∑ k, (a + b * (Fintype.card κ : ℝ))⁻¹ • B i k) =
        (fun _ : κ => (1 : ℝ)) := by
    funext i
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum]
    exact inv_mul_cancel₀ hrow
  refine ⟨hdet, fun j => ?_⟩
  rw [← hones, Matrix.det_updateCol_sum, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hrow) hdet

private theorem testPoint_nondegenerate (N : Matrix ι ι ℝ) {q : ℝ} (hq : 1 < q) :
    RegularBlocks (ctlnMatrix N q (1 + q)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsub : 1 - (1 + q) = -q := by ring
  have hden : 1 - (1 + q) ≠ 0 := by linarith
  have hcoeff : q * (1 + q) / (1 - (1 + q)) + (1 + q) = 0 := by
    have hquot : q * (1 + q) / (1 - (1 + q)) = -(1 + q) := by
      apply (div_eq_iff hden).2
      rw [hsub]
      ring
    rw [hquot, neg_add_cancel]
  intro s hs
  have hcard : 0 < Fintype.card s := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hs
  have hrow : (1 + q) + (-q) * (Fintype.card s : ℝ) ≠ 0 := by
    by_cases h : Fintype.card s = 1
    · rw [h, Nat.cast_one]
      linarith
    · have hone : 1 ≤ Fintype.card s := Nat.succ_le_of_lt hcard
      have htwo : 2 ≤ Fintype.card s := Nat.succ_le_of_lt (lt_of_le_of_ne hone (Ne.symm h))
      have htwo' : (2 : ℝ) ≤ (Fintype.card s : ℝ) := by exact_mod_cast htwo
      have hmul := mul_le_mul_of_nonneg_left htwo' hq0.le
      linarith
  have hblock : principalBlock (ctlnMatrix N q (1 + q)) s =
      (1 + q) • (1 : Matrix s s ℝ) + Matrix.of (fun _ _ => -q) := by
    rw [principalBlock_ctlnMatrix, hcoeff, zero_smul, add_zero, hsub]
  rw [hblock]
  exact scalar_add_const_det_ne_zero (κ := s) (1 + q) (-q) (by linarith) hrow

variable [Fintype ι]

/-- Liu's fixed-`q` nondegeneracy lemma (arXiv:2612.00072v2, Lemma 2.1).
For any real nonedge matrix, only finitely many parameters in `(0, 1)` are degenerate. -/
theorem finite_degenerate_parameters (N : Matrix ι ι ℝ) {q : ℝ} (hq : 1 < q) :
    Set.Finite {e | e ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ RegularBlocks (ctlnMatrix N q e)} := by
  classical
  let P (s : {s : Finset ι // s.Nonempty}) : ℝ[X] := (clearedMatrix N q s.val).det
  let Q (s : {s : Finset ι // s.Nonempty}) (j : s.val) : ℝ[X] :=
    ((clearedMatrix N q s.val).updateCol j (fun _ => 1 - Polynomial.X)).det
  have htest : 1 - (1 + q) ≠ 0 := by linarith
  have htestBlock := testPoint_nondegenerate N hq
  have finiteRoots (p : ℝ[X]) (hp : p.eval (1 + q) ≠ 0) :
      Set.Finite {e | p.IsRoot e} := by
    apply Polynomial.finite_setOfPred_isRoot
    intro hzero
    exact hp (by rw [hzero, Polynomial.eval_zero])
  have hfinite :
      (⋃ s, {e | (P s).IsRoot e} ∪ ⋃ j, {e | (Q s j).IsRoot e}).Finite := by
    refine Set.finite_iUnion fun s => Set.Finite.union ?_ (Set.finite_iUnion fun j => ?_)
    · apply finiteRoots
      change (clearedMatrix N q s.val).det.eval (1 + q) ≠ 0
      rw [eval_clearedDet N q s.val htest]
      exact mul_ne_zero (pow_ne_zero _ htest) (htestBlock s.val s.property).1
    · apply finiteRoots
      change ((clearedMatrix N q s.val).updateCol j (fun _ => 1 - Polynomial.X)).det.eval
        (1 + q) ≠ 0
      rw [eval_clearedColDet N q s.val j htest]
      exact mul_ne_zero (pow_ne_zero _ htest) ((htestBlock s.val s.property).2 j)
  apply hfinite.subset
  intro e he
  change e ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ RegularBlocks (ctlnMatrix N q e) at he
  have hden : 1 - e ≠ 0 := sub_ne_zero.mpr (ne_of_gt he.1.2)
  by_contra hroot
  apply he.2
  intro s hs
  refine ⟨?_, fun j => ?_⟩
  · intro hzero
    apply hroot
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Or.inl ?_⟩
    change (clearedMatrix N q s).det.eval e = 0
    rw [eval_clearedDet N q s hden, hzero, mul_zero]
  · intro hzero
    apply hroot
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)⟩
    change ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)).det.eval e = 0
    rw [eval_clearedColDet N q s j hden, hzero, mul_zero]

/-- Every nonempty open subinterval of `(0, 1)` contains a nondegenerate parameter
for the same fixed `q`. -/
theorem exists_nondegenerate_in_Ioo (N : Matrix ι ι ℝ) {q : ℝ} (hq : 1 < q)
    {a b : ℝ} (hab : a < b) (hI : Set.Ioo a b ⊆ Set.Ioo 0 1) :
    ∃ e ∈ Set.Ioo a b, RegularBlocks (ctlnMatrix N q e) := by
  obtain ⟨e, he, hgood⟩ :=
    (Set.Ioo_infinite hab).exists_notMem_finite (finite_degenerate_parameters N hq)
  refine ⟨e, he, ?_⟩
  by_contra hbad
  exact hgood ⟨hI he, hbad⟩

end CtlnCascadeNondegeneracy

end

/- D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.lean -/
section

/-!
# Exact-size CTLN witnesses at the cascade ratio

For each `k ≥ 3` and each `n ≥ 2 ^ (640 * k)`, the cascade yields a size-`n`
witness at the exact ratio `q = k - 1`. For each `n ≥ 2 ^ 1920`, choosing
`k = Nat.log 2 n / 640` gives `Real.log (n : ℝ) / 1280 ≤ q`, as in
[Liu's logarithmic lower-bound question](https://arxiv.org/html/2612.00072v2#S5).
Rows of the nonedge matrix are targets and columns are sources.
-/

open Matrix
open scoped BigOperators Matrix

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex hub nodeTwo nodeA nodeP nonedge weight M R W₀ U)
open CtlnCascadeExponentialSize (L S)
open CtlnCascadePaddingSize (K₀ exact_padding_size)
open CtlnCascadeRowWeightBounds (nonedge_zero_or_one)
open D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient
  (PaddedIndex paddedNonedge paddedQuotient paddedQuotient_eq_quotientMatrix
    positiveStable_paddedQuotient exists_positive_paddedQuotient_solution)
open CtlnCascadeCliqueBlowup
  (Vertex card_vertex blowupNonedge ctlnMatrixWithParameters ctlnMatrixWithParameters_submatrix
    blowupMatrix quotientMatrix blowupMatrix_ofReal quotientMatrix_ofReal
    exists_positive_solution_iff positiveStable_blowupMatrix_iff)
open CtlnCascadeNondegeneracy (ctlnMatrix exists_nondegenerate_in_Ioo)
open CtlnCascadeSmallParameter (PositiveStable)

/-- An exact-size, non-clique CTLN with legal parameters, a linearly stable full-support
fixed point at uniform input one, and global nondegeneracy. -/
def HasWitness (n : ℕ) (q : ℝ) : Prop :=
  1 < q ∧
  ∃ N : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, N i j = 0 ∨ N i j = 1) ∧
    (∀ i, N i i = 0) ∧
    (∃ target source, target ≠ source ∧ N target source = 1) ∧
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ ε < δ / (1 + δ) ∧
      δ * (1 - ε) / ε = q ∧
      let A := ctlnMatrixWithParameters N ε δ
      (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 1) ∧
      PositiveStable (A.map Complex.ofReal) ∧ CtlnCascadeNondegeneracy.RegularBlocks A

private theorem U_pos (k ℓ : ℕ) : 0 < U k ℓ :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0 < R))
    (Nat.mul_pos (by decide : 0 < R) (Nat.lcmUpto_pos (k - 1))))
    (Nat.pow_pos (by decide : 0 < R))

section WeightPositivity

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (level_dvd_U)

private theorem weight_pos (k : ℕ) (hk : 3 ≤ k) (i : CoreIndex k) : 0 < weight k i := by
  have hM : 0 < M k := Nat.pow_pos (by decide : 0 < R)
  have hW : 0 < W₀ k := Nat.mul_pos (by decide : 0 < R) (Nat.lcmUpto_pos (k - 1))
  rcases i with u | (i | ⟨i, j⟩)
  · exact Nat.zero_lt_one
  · simp only [weight]
    split
    · exact hM
    · split
      · have hmass : k ≤ k * M k := by
          simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ M k from hM)
        exact Nat.mul_pos (by omega) hW
      · split
        · exact hW
        · exact Nat.zero_lt_one
  · have hi := i.isLt
    have hℓ : i.val + 2 < k := by omega
    simp only [weight]
    split
    · have hdvd := level_dvd_U k (i.val + 2) (by omega) hℓ
      exact Nat.mul_pos (by omega)
        (Nat.div_pos (Nat.le_of_dvd (U_pos k _) hdvd) (by omega))
    · split
      · exact Nat.zero_lt_one
      · exact U_pos k _

end WeightPositivity

private theorem paddedNonedge_binary (k : ℕ) (i j : PaddedIndex k) :
    paddedNonedge k i j = 0 ∨ paddedNonedge k i j = 1 := by
  rcases i with u | i <;> rcases j with v | j
  · exact Or.inl rfl
  · by_cases h : j = hub k <;> simp [paddedNonedge, h]
  · exact Or.inl rfl
  · exact nonedge_zero_or_one k i j

section NonedgeEntries

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (hit nonedge_lower)

private theorem paddedNonedge_diag (k : ℕ) (i : PaddedIndex k) : paddedNonedge k i i = 0 := by
  rcases i with u | (u | i)
  · rfl
  · cases u
    change nonedge k (.inl ()) (.inl ()) = 0
    have hA : (Sum.inl () : CoreIndex k) ≠ nodeA k (k - 1) := by
      unfold nodeA
      split <;> exact Sum.inl_ne_inr
    have hP : (Sum.inl () : CoreIndex k) ≠ nodeP k (k - 1) := by
      unfold nodeP
      split <;> exact Sum.inl_ne_inr
    simp [nonedge, hit, hA, hP]
  · exact nonedge_lower k (i := i) (j := i) le_rfl

private theorem nonedge_two_hub (k : ℕ) : nonedge k (nodeTwo k) (hub k) = 1 := by
  change hit (hub k) (hub k) = 1
  simp [hit]

end NonedgeEntries

/-- Every size at or above the exponential threshold admits a witness at the exact ratio. -/
private theorem exists_exact_size_witness (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ^ (640 * k) ≤ n) :
    HasWitness n ((k : ℝ) - 1) := by
  classical
  obtain ⟨K, _, hK₀, hcard⟩ := exact_padding_size k n hk hn
  have hL : 0 < L k := by
    unfold L
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (U_pos k _)
  have hK : 0 < K := by
    apply lt_of_lt_of_le _ hK₀
    unfold K₀
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos hL)
  have hsize :
      10 * (32 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ^ 14 ≤ (K : ℝ) := by
    unfold K₀ L at hK₀
    exact_mod_cast hK₀
  let p : PaddedIndex k → ℕ := Sum.elim (fun _ : Unit => K) (weight k)
  have hp (i : PaddedIndex k) : 0 < p i := by
    rcases i with u | i
    · exact hK
    · exact weight_pos k hk i
  have hvertex : Fintype.card (Vertex p) = n := by
    rw [card_vertex, Fintype.sum_sum_type]
    change (∑ _ : Unit, K) + S k = n
    rw [Fintype.sum_unique]
    exact (Nat.add_comm K (S k)).trans hcard
  let e : Fin n ≃ Vertex p := (Fintype.equivFinOfCardEq hvertex).symm
  let B : Matrix (PaddedIndex k) (PaddedIndex k) ℝ := (paddedNonedge k).map Complex.re
  let N : Matrix (Fin n) (Fin n) ℝ := (blowupNonedge p B).submatrix e e
  have hBmap : B.map Complex.ofReal = paddedNonedge k := by
    apply Matrix.ext
    intro i j
    change Complex.ofReal (paddedNonedge k i j).re = paddedNonedge k i j
    rcases paddedNonedge_binary k i j with h | h <;> simp [h]

  obtain ⟨rStable, hrStable, hrStable₁, hstable⟩ := positiveStable_paddedQuotient k hk hsize
  obtain ⟨rSolve, hrSolve, _, hsolve⟩ :=
    exists_positive_paddedQuotient_solution k hk (K := (K : ℝ)) (Nat.cast_nonneg K)
  let r := min rStable rSolve
  have hr : 0 < r := lt_min hrStable hrSolve
  have hr₁ : r ≤ 1 := (min_le_left rStable rSolve).trans hrStable₁
  let q : ℝ := (k : ℝ) - 1
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : 1 < q := by
    dsimp only [q]
    linarith
  obtain ⟨ε, hε, hnondegenerate⟩ :=
    exists_nondegenerate_in_Ioo N hq hr (fun _ he => ⟨he.1, he.2.trans_le hr₁⟩)
  have hε₁ : ε < 1 := hε.2.trans_le hr₁
  have hden : 0 < 1 - ε := sub_pos.mpr hε₁
  let δ := q * ε / (1 - ε)
  have hδpos : 0 < δ := div_pos (mul_pos (zero_lt_one.trans hq) hε.1) hden
  have hδ : δ * (1 - ε) = q * ε := div_mul_cancel₀ _ hden.ne'
  have hratio : δ * (1 - ε) / ε = q := by
    rw [hδ, mul_div_cancel_right₀ _ hε.1.ne']
  have hlegal : ε < δ / (1 + δ) := by
    apply (lt_div_iff₀ (add_pos zero_lt_one hδpos)).2
    have h := mul_lt_mul_of_pos_right hq hε.1
    rw [one_mul, ← hδ] at h
    linarith only [h]

  have hquot : paddedQuotient k (K : ℝ) ε δ = (quotientMatrix p B ε δ).map Complex.ofReal := by
    rw [quotientMatrix_ofReal, hBmap]
    exact paddedQuotient_eq_quotientMatrix k K ε δ
  obtain ⟨y, hypos, hy⟩ := hsolve ε hε.1 (hε.2.trans_le (min_le_right rStable rSolve))
  have hyReal : quotientMatrix p B ε δ *ᵥ y = 1 := by
    funext i
    apply Complex.ofReal_injective
    change Complex.ofRealHom ((quotientMatrix p B ε δ *ᵥ y) i) = (1 : ℂ)
    rw [RingHom.map_mulVec]
    change ((quotientMatrix p B ε δ).map Complex.ofReal *ᵥ
      (fun j => Complex.ofReal (y j))) i = (1 : ℂ)
    rw [← hquot]
    exact congrFun hy i
  obtain ⟨x, hxpos, hx⟩ :=
    (exists_positive_solution_iff p B ε δ hp hε.1).mpr ⟨y, hypos, hyReal⟩
  have hsQuot : PositiveStable (paddedQuotient k (K : ℝ) ε δ) :=
    hstable ε hε.1 (hε.2.trans_le (min_le_left rStable rSolve))
  have hsBlowup : PositiveStable ((blowupMatrix p B ε δ).map Complex.ofReal) := by
    rw [hquot, quotientMatrix_ofReal, hBmap] at hsQuot
    rw [blowupMatrix_ofReal, hBmap]
    exact (positiveStable_blowupMatrix_iff p (paddedNonedge k) ε δ hp hε.1).mpr hsQuot

  let A := ctlnMatrix N q ε
  have hA : A = (blowupMatrix p B ε δ).submatrix e e := by
    exact (ctlnMatrixWithParameters_submatrix (blowupNonedge p B) ε δ e e.injective).symm
  have hxFin : A *ᵥ (x ∘ e) = 1 := by
    rw [hA, Matrix.submatrix_mulVec_equiv]
    have hcomp : (x ∘ e) ∘ e.symm = x := by
      funext a
      simp
    rw [hcomp, hx]
    rfl
  have hsFin : PositiveStable (A.map Complex.ofReal) := by
    intro z hz
    rw [hA, ← Matrix.submatrix_map]
    have hshift :
        (z • (1 : Matrix (Vertex p) (Vertex p) ℂ) -
          (blowupMatrix p B ε δ).map Complex.ofReal).submatrix e e =
        z • (1 : Matrix (Fin n) (Fin n) ℂ) -
          ((blowupMatrix p B ε δ).map Complex.ofReal).submatrix e e := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, e.injective.eq_iff]
    rw [← hshift, Matrix.det_submatrix_equiv_self]
    exact hsBlowup z hz

  refine ⟨hq, N, ?_, ?_, ?_, ε, δ, hε.1, hε₁, hδpos, hlegal, hratio, ?_⟩
  · intro i j
    change (paddedNonedge k (e i).1 (e j).1).re = 0 ∨
      (paddedNonedge k (e i).1 (e j).1).re = 1
    rcases paddedNonedge_binary k (e i).1 (e j).1 with h | h <;> simp [h]
  · intro i
    change (paddedNonedge k (e i).1 (e i).1).re = 0
    rw [paddedNonedge_diag, Complex.zero_re]
  · let two : Vertex p := ⟨.inr (nodeTwo k), ⟨0, hp _⟩⟩
    let hubVertex : Vertex p := ⟨.inr (hub k), ⟨0, hp _⟩⟩
    refine ⟨e.symm two, e.symm hubVertex, ?_, ?_⟩
    · intro h
      have hc := congrArg (fun a : Vertex p => a.1) (e.symm.injective h)
      have hcore : nodeTwo k = hub k := Sum.inr.inj hc
      exact Sum.inr_ne_inl hcore
    · change B (e (e.symm two)).1 (e (e.symm hubVertex)).1 = 1
      simp only [Equiv.apply_symm_apply]
      change (nonedge k (nodeTwo k) (hub k)).re = 1
      simp [nonedge_two_hub]
  · change (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 1) ∧
      PositiveStable (A.map Complex.ofReal) ∧ CtlnCascadeNondegeneracy.RegularBlocks A
    exact ⟨⟨x ∘ e, fun i => hxpos (e i), hxFin⟩, hsFin, hnondegenerate⟩

private theorem log_lower {n m : ℕ} (h : 2 ^ m ≤ n) : m ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) h

/-- The floor logarithm selects a witness for every size above the fixed threshold. -/
private theorem exists_exact_size_witness_of_log (n : ℕ) (hn : 2 ^ (1920 : ℕ) ≤ n) :
    HasWitness n (((Nat.log 2 n / 640 : ℕ) : ℝ) - 1) := by
  let k := Nat.log 2 n / 640
  have hlog : 1920 ≤ Nat.log 2 n := log_lower hn
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < (640 : ℕ))).2 hlog
  have hmul : 640 * k ≤ Nat.log 2 n := by
    rw [Nat.mul_comm 640]
    exact Nat.div_mul_le_self (Nat.log 2 n) 640
  have hnpos : 0 < n := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hn
  exact exists_exact_size_witness k n hk (Nat.pow_le_of_le_log hnpos.ne' hmul)

/-- The witnessed ratio is bounded below by a positive constant times the natural logarithm. -/
theorem exists_logarithmic_witnesses :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ q : ℝ, a * Real.log (n : ℝ) ≤ q ∧
      HasWitness n q := by
  refine ⟨1 / 1280, by norm_num, 2 ^ 1920, fun n hn => ?_⟩
  let k := Nat.log 2 n / 640
  refine ⟨(k : ℝ) - 1, ?_, exists_exact_size_witness_of_log n hn⟩
  have hlog : 1920 ≤ Nat.log 2 n := log_lower hn
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < (640 : ℕ))).2 hlog
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnpos : 0 < n := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hn
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n).succ := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
  have hln := Real.log_le_log (show 0 < (n : ℝ) by exact_mod_cast hnpos) hpow
  rw [Real.log_pow] at hln
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)))
  have hlnBound : Real.log (n : ℝ) ≤ ((Nat.log 2 n).succ : ℝ) :=
    hln.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog₂)
  have hdiv : Nat.log 2 n < (k + 1) * 640 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (640 : ℕ))).1 (Nat.lt_succ_self k)
  have hlogBound : ((Nat.log 2 n).succ : ℝ) ≤ 640 * ((k : ℝ) + 1) := by
    exact_mod_cast (show (Nat.log 2 n).succ ≤ 640 * (k + 1) by omega)
  linarith only [hlnBound, hlogBound, hkR]

end D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize

end

open OMA.S_ctln_clique_rule_threshold_logarithmic
open D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
open CtlnCascadeCliqueBlowup (ctlnMatrixWithParameters)

/-- The nonedge matrix has targets in rows and sources in columns. -/
private theorem cascade_exception {n : ℕ} {q : ℝ} (h : HasWitness n q) :
    Exception n q := by
  classical
  obtain ⟨_, N, hbin, hdiag, ⟨i, j, hij, hmiss⟩, ε, δ, hε, _, hδ, hleg, hq,
    hsol, hstable, hblocks⟩ := h
  let G : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ N v u = 0
  have heq : A G ε δ = ctlnMatrixWithParameters N ε δ := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [A, ctlnMatrixWithParameters, hdiag]
    · rcases hbin u v with hzero | hone
      · simp [A, G, huv, Ne.symm huv, ctlnMatrixWithParameters, hzero]
      · simp [A, G, huv, ctlnMatrixWithParameters, hone]
  refine ⟨G, ε, δ, hε, hδ, by rwa [add_comm δ], hq.symm,
    ⟨j, i, hij.symm, by simp [G, hmiss]⟩, ?_⟩
  rw [heq]
  refine ⟨?_, hsol, ?_⟩
  · intro s hs
    obtain ⟨hdet, hcol⟩ := hblocks s hs
    refine ⟨hdet, fun k => ?_⟩
    have hupdate :
        (CtlnCascadeNondegeneracy.principalBlock (ctlnMatrixWithParameters N ε δ) s).updateCol
          k (fun _ => 1) =
          (fun a b : s => if b = k then (1 : ℝ) else ctlnMatrixWithParameters N ε δ a b) := by
      ext a b
      exact Matrix.updateCol_apply
    rw [← hupdate]
    exact hcol k
  · exact fun _ hz => CtlnCascadeSmallParameter.positiveStable_iff_spectrum.mp hstable hz

theorem OMA.solution : type_of% @OMA.S_ctln_clique_rule_threshold_logarithmic.main := by
  obtain ⟨c, hc, N, hN⟩ := exists_logarithmic_witnesses
  refine ⟨c, hc, N, fun n hn => ?_⟩
  obtain ⟨q, hq, hw⟩ := hN n hn
  exact ⟨q, hq, cascade_exception hw⟩
