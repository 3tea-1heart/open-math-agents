import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R6
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

/-
Proof of `GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H2.R6.H1`.
Author: Xavier Butler (with AI research assistance).

Constructs an exact graceful labeling `g : V → {0, ..., |E(T)|}` for every four-leg spider
`S(1^a, 3^c, 4^d)` (`a, c, d : ℕ`), which in particular satisfies `g v ≤ |E(T)| ≤ K - 1`
whenever `|E(T)| + 2 ≤ K`:
1. When `c + d = 2 * q + 1` is odd, a 10-band piecewise-affine `0`-center graceful labeling
   splits the `c + d` long legs into `q` Type-A legs and `q + 1` Type-B legs, interleaving
   adjacent stride-2 edge bands to cover `[1, 3*c + 4*d]`, and attaches the `a` pendant legs
   at `[3*c + 4*d + 1, a + 3*c + 4*d]`.
2. When `c + d` is even and nonzero, a universal 1-leg attachment shifts the `0`-center odd
   labeling by `+1` (attaching a 3-leg `1 — (m - 1) — 0 — m`) when `c ≥ 1`, or by `+2`
   (attaching a 4-leg `2 — (m - 1) — 1 — m — 0`) when `c = 0, d ≥ 2`.
3. When `c = d = 0`, the identity labeling on `{0, ..., a}` is graceful.
-/

namespace GracefulSpiderR6

/-- Directed parent-to-child adjacency on the BFS vertex numbering `{0, ..., a + 3*c + 4*d}`
of the spider `S(1^a, 3^c, 4^d)`. -/
private def SpiderEdge (a c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + c + d) ∨
  (a < x ∧ x ≤ a + c + d ∧ y = x + c + d) ∨
  (a + c + d < x ∧ x ≤ a + 2 * c + 2 * d ∧ y = x + c + d) ∨
  (a + 3 * c + 2 * d < x ∧ x ≤ a + 3 * c + 3 * d ∧ y = x + d)

/-
### Part 1: Leg classification for odd `c + d = 2 * q + 1`
-/

/-- Maps a long-leg index `k ∈ [1, c + d]` to `(isTypeB, idx)`, with `q` Type-A legs
(`dA = d / 2` of length 4 at `idx ∈ [0, dA)` and `cA = q - dA` of length 3 at `idx ∈ [dA, q)`)
and `r = q + 1` Type-B legs (`cB = r - dB` of length 3 at `idx ∈ [0, cB)` and `dB = d - dA`
of length 4 at `idx ∈ [cB, r)`). -/
private def legSlot (c d k : ℕ) : Bool × ℕ :=
  let q := (c + d) / 2
  let r := q + 1
  let dA := d / 2
  let dB := d - dA
  let cA := q - dA
  let cB := r - dB
  if k ≤ cA then (false, dA + (k - 1))
  else if k ≤ c then (true, k - cA - 1)
  else if k ≤ c + dA then (false, k - c - 1)
  else (true, cB + (k - c - dA - 1))

private lemma legSlot_bounds {c d q k : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) :
    ((legSlot c d k).1 = false ∧ (legSlot c d k).2 < q) ∨
    ((legSlot c d k).1 = true ∧ (legSlot c d k).2 < q + 1) := by
  unfold legSlot
  dsimp only
  split_ifs <;> simp <;> omega

private lemma legSlot_inj {c d q k₁ k₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (h1a : 1 ≤ k₁) (h2a : 1 ≤ k₂)
    (heq : legSlot c d k₁ = legSlot c d k₂) : k₁ = k₂ := by
  unfold legSlot at heq
  dsimp only at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    false_and] at heq <;> omega

private def invA (c d i : ℕ) : ℕ :=
  let dA := d / 2
  if i < dA then c + 1 + i else 1 + (i - dA)

private def invB (c d j : ℕ) : ℕ :=
  let q := (c + d) / 2
  let r := q + 1
  let dA := d / 2
  let dB := d - dA
  let cA := q - dA
  let cB := r - dB
  if j < cB then cA + 1 + j else c + dA + 1 + (j - cB)

private lemma invA_spec {c d q i : ℕ} (hcd : c + d = 2 * q + 1) (hi : i < q) :
    1 ≤ invA c d i ∧ invA c d i ≤ c + d ∧ legSlot c d (invA c d i) = (false, i) := by
  unfold invA legSlot
  dsimp only
  split_ifs <;> simp <;> omega

private lemma invB_spec {c d q j : ℕ} (hcd : c + d = 2 * q + 1) (hj : j < q + 1) :
    1 ≤ invB c d j ∧ invB c d j ≤ c + d ∧ legSlot c d (invB c d j) = (true, j) := by
  unfold invB legSlot
  dsimp only
  split_ifs <;> simp <;> omega

private lemma legSlot_depth4_A {c d q s : ℕ} (hcd : c + d = 2 * q + 1)
    (hs1 : 1 ≤ s) (hs2 : s ≤ d / 2) :
    legSlot c d (c + s) = (false, s - 1) := by
  unfold legSlot
  dsimp only
  split_ifs <;> simp <;> omega

private lemma legSlot_depth4_B {c d q s : ℕ} (hcd : c + d = 2 * q + 1)
    (hs1 : d / 2 < s) (hs2 : s ≤ d) :
    legSlot c d (c + s) = (true, (q + 1 - (d - d / 2)) + (s - d / 2 - 1)) := by
  unfold legSlot
  dsimp only
  split_ifs <;> simp <;> omega

/-
### Part 2: Exact `0`-center graceful labeling for odd `c + d`
-/

/-- The 10-band piecewise-affine `0`-center graceful labeling of `S(1^a, 3^c, 4^d)` for odd `c + d`. -/
private def gOdd (a c d p : ℕ) : ℕ :=
  let n := c + d
  let q := n / 2
  let r := q + 1
  let dA := d / 2
  let dB := d - dA
  if p = 0 then 0
  else if p ≤ a then 3 * c + 4 * d + p
  else if p ≤ a + n then
    let sl := legSlot c d (p - a)
    if sl.1 then 3 * q + 2 * r + d + 1 + sl.2 else 1 + sl.2
  else if p ≤ a + 2 * n then
    let sl := legSlot c d (p - a - n)
    if sl.1 then q + r - sl.2 else 3 * q + 2 * r + d - sl.2
  else if p ≤ a + 3 * n then
    let sl := legSlot c d (p - a - 2 * n)
    if sl.1 then 2 * q + r + d + 1 + sl.2 else q + r + 1 + sl.2
  else
    let s := p - a - 3 * n
    if s ≤ dA then 2 * q + r + d - (s - 1)
    else 2 * q + r + dB - (s - dA - 1)

/-- Strictly ordered band index (`0..9`) of each vertex under `gOdd`. -/
private def bandOdd (a c d p : ℕ) : ℕ :=
  let n := c + d
  let dA := d / 2
  if p = 0 then 0
  else if p ≤ a then 9
  else if p ≤ a + n then
    if (legSlot c d (p - a)).1 then 8 else 1
  else if p ≤ a + 2 * n then
    if (legSlot c d (p - a - n)).1 then 2 else 7
  else if p ≤ a + 3 * n then
    if (legSlot c d (p - a - 2 * n)).1 then 6 else 3
  else
    let s := p - a - 3 * n
    if s ≤ dA then 5 else 4

private lemma gOdd_zero (a c d : ℕ) : gOdd a c d 0 = 0 := by
  simp [gOdd]

/-- Lower bound of band `b` (`0..9`) in `{0, ..., a + 3*c + 4*d}`. -/
private def bandLo (c d b : ℕ) : ℕ :=
  let q := (c + d) / 2
  let r := q + 1
  let dB := d - d / 2
  match b with
  | 0 => 0
  | 1 => 1
  | 2 => q + 1
  | 3 => q + r + 1
  | 4 => 2 * q + r + 1
  | 5 => 2 * q + r + dB + 1
  | 6 => 2 * q + r + d + 1
  | 7 => 2 * q + 2 * r + d + 1
  | 8 => 3 * q + 2 * r + d + 1
  | _ => 3 * c + 4 * d + 1

/-- Upper bound of band `b` (`0..9`) in `{0, ..., a + 3*c + 4*d}`. -/
private def bandHi (a c d b : ℕ) : ℕ :=
  let q := (c + d) / 2
  let r := q + 1
  let dB := d - d / 2
  match b with
  | 0 => 0
  | 1 => q
  | 2 => q + r
  | 3 => 2 * q + r
  | 4 => 2 * q + r + dB
  | 5 => 2 * q + r + d
  | 6 => 2 * q + 2 * r + d
  | 7 => 3 * q + 2 * r + d
  | 8 => 3 * q + 3 * r + d
  | _ => a + 3 * c + 4 * d

private lemma bandHi_step {a c d q b : ℕ} (hcd : c + d = 2 * q + 1) (hb : b ≤ 8) :
    bandHi a c d b ≤ bandHi a c d (b + 1) := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;>
    simp [bandHi] <;> omega

private lemma bandHi_mono {a c d q b₁ b₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (h12 : b₁ ≤ b₂) (hb2 : b₂ ≤ 9) :
    bandHi a c d b₁ ≤ bandHi a c d b₂ := by
  induction b₂ with
  | zero =>
    have h0 : b₁ = 0 := by omega
    rw [h0]
  | succ k ih =>
    by_cases hlt : b₁ ≤ k
    · exact (ih hlt (by omega)).trans (bandHi_step hcd (by omega))
    · have heq : b₁ = k + 1 := by omega
      rw [heq]

private lemma bandLo_succ_eq {a c d q b : ℕ} (hcd : c + d = 2 * q + 1) (hb : b ≤ 8) :
    bandLo c d (b + 1) = bandHi a c d b + 1 := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;>
    simp [bandLo, bandHi] <;> omega

private lemma band_strict {a c d q b₁ b₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (h12 : b₁ < b₂) (hb2 : b₂ ≤ 9) :
    bandHi a c d b₁ < bandLo c d b₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, b₂ = k + 1 := ⟨b₂ - 1, by omega⟩
  rw [bandLo_succ_eq (a := a) hcd (by omega)]
  have hm := bandHi_mono (a := a) hcd (b₁ := b₁) (b₂ := k) (by omega) (by omega)
  omega

private lemma gOdd_in_band {a c d q p : ℕ} (hcd : c + d = 2 * q + 1)
    (hp : p ≤ a + 3 * c + 4 * d) :
    bandOdd a c d p ≤ 9 ∧
    bandLo c d (bandOdd a c d p) ≤ gOdd a c d p ∧
    gOdd a c d p ≤ bandHi a c d (bandOdd a c d p) := by
  unfold gOdd bandOdd
  dsimp only
  by_cases h0 : p = 0
  · simp [h0, bandLo, bandHi]
  by_cases ha : p ≤ a
  · simp [h0, ha, bandLo, bandHi]; omega
  by_cases h1 : p ≤ a + (c + d)
  · have hb := legSlot_bounds hcd (k := p - a) (by omega) (by omega)
    rcases hb with ⟨hf, hlt⟩ | ⟨ht, hlt⟩
    · simp [h0, ha, h1, hf, bandLo, bandHi]; omega
    · simp [h0, ha, h1, ht, bandLo, bandHi]; omega
  by_cases h2 : p ≤ a + 2 * (c + d)
  · have hb := legSlot_bounds hcd (k := p - a - (c + d)) (by omega) (by omega)
    rcases hb with ⟨hf, hlt⟩ | ⟨ht, hlt⟩
    · simp [h0, ha, h1, h2, hf, bandLo, bandHi]; omega
    · simp [h0, ha, h1, h2, ht, bandLo, bandHi]; omega
  by_cases h3 : p ≤ a + 3 * (c + d)
  · have hb := legSlot_bounds hcd (k := p - a - 2 * (c + d)) (by omega) (by omega)
    rcases hb with ⟨hf, hlt⟩ | ⟨ht, hlt⟩
    · simp [h0, ha, h1, h2, h3, hf, bandLo, bandHi]; omega
    · simp [h0, ha, h1, h2, h3, ht, bandLo, bandHi]; omega
  · by_cases hs : p - a - 3 * (c + d) ≤ d / 2
    · simp [h0, ha, h1, h2, h3, hs, bandLo, bandHi]; omega
    · simp [h0, ha, h1, h2, h3, hs, bandLo, bandHi]; omega

private lemma gOdd_le {a c d q p : ℕ} (hcd : c + d = 2 * q + 1)
    (hp : p ≤ a + 3 * c + 4 * d) :
    gOdd a c d p ≤ a + 3 * c + 4 * d := by
  obtain ⟨hb, _, hhi⟩ := gOdd_in_band hcd hp
  have htop : bandHi a c d (bandOdd a c d p) ≤ bandHi a c d 9 :=
    bandHi_mono hcd hb (le_refl 9)
  simpa [bandHi] using hhi.trans htop

private lemma bandOdd_eq_of_gOdd_eq {a c d q p₁ p₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (hp₁ : p₁ ≤ a + 3 * c + 4 * d) (hp₂ : p₂ ≤ a + 3 * c + 4 * d)
    (heq : gOdd a c d p₁ = gOdd a c d p₂) :
    bandOdd a c d p₁ = bandOdd a c d p₂ := by
  obtain ⟨hb1, hlo1, hhi1⟩ := gOdd_in_band hcd hp₁
  obtain ⟨hb2, hlo2, hhi2⟩ := gOdd_in_band hcd hp₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := band_strict (a := a) hcd hlt hb2
    omega
  · have hsep := band_strict (a := a) hcd hgt hb1
    omega

private lemma bandOdd_iff_0 (a c d p : ℕ) : bandOdd a c d p = 0 ↔ p = 0 := by
  unfold bandOdd; dsimp only
  by_cases h0 : p = 0
  · simp [h0]
  rw [if_neg h0]
  by_cases ha : p ≤ a; · simp [ha, h0]
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + d)
  · rw [if_pos h1]; cases (legSlot c d (p - a)).1 <;> simp [h0]
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + d)
  · rw [if_pos h2]; cases (legSlot c d (p - a - (c + d))).1 <;> simp [h0]
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + d)
  · rw [if_pos h3]; cases (legSlot c d (p - a - 2 * (c + d))).1 <;> simp [h0]
  rw [if_neg h3]; by_cases hs : p - a - 3 * (c + d) ≤ d / 2 <;> simp [hs, h0]

private lemma bandOdd_iff_9 (a c d p : ℕ) : bandOdd a c d p = 9 ↔ p ≠ 0 ∧ p ≤ a := by
  unfold bandOdd; dsimp only
  by_cases h0 : p = 0; · simp [h0]
  rw [if_neg h0]
  by_cases ha : p ≤ a; · simp [ha, h0]
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + d)
  · rw [if_pos h1]; cases (legSlot c d (p - a)).1 <;> simp [ha]
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + d)
  · rw [if_pos h2]; cases (legSlot c d (p - a - (c + d))).1 <;> simp [ha]
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + d)
  · rw [if_pos h3]; cases (legSlot c d (p - a - 2 * (c + d))).1 <;> simp [ha]
  rw [if_neg h3]; by_cases hs : p - a - 3 * (c + d) ≤ d / 2 <;> simp [hs, ha]

private lemma bandOdd_iff_18 (a c d p : ℕ) :
    (bandOdd a c d p = 1 ∨ bandOdd a c d p = 8) ↔ a < p ∧ p ≤ a + (c + d) := by
  unfold bandOdd; dsimp only
  by_cases h0 : p = 0; · simp [h0]
  rw [if_neg h0]
  by_cases ha : p ≤ a; · simp [ha]
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + d)
  · rw [if_pos h1]; cases (legSlot c d (p - a)).1 <;> simp [h1] <;> omega
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + d)
  · rw [if_pos h2]; cases (legSlot c d (p - a - (c + d))).1 <;> simp [h1]
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + d)
  · rw [if_pos h3]; cases (legSlot c d (p - a - 2 * (c + d))).1 <;> simp [h1]
  rw [if_neg h3]; by_cases hs : p - a - 3 * (c + d) ≤ d / 2 <;> simp [hs, h1]

private lemma bandOdd_iff_27 (a c d p : ℕ) :
    (bandOdd a c d p = 2 ∨ bandOdd a c d p = 7) ↔
      a + (c + d) < p ∧ p ≤ a + 2 * (c + d) := by
  unfold bandOdd; dsimp only
  by_cases h0 : p = 0; · simp [h0]
  rw [if_neg h0]
  by_cases ha : p ≤ a; · simp [ha]; omega
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + d)
  · rw [if_pos h1]; cases (legSlot c d (p - a)).1 <;> simp <;> omega
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + d)
  · rw [if_pos h2]; cases (legSlot c d (p - a - (c + d))).1 <;> simp [h2] <;> omega
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + d)
  · rw [if_pos h3]; cases (legSlot c d (p - a - 2 * (c + d))).1 <;> simp [h2]
  rw [if_neg h3]; by_cases hs : p - a - 3 * (c + d) ≤ d / 2 <;> simp [hs, h2]

private lemma bandOdd_iff_36 (a c d p : ℕ) :
    (bandOdd a c d p = 3 ∨ bandOdd a c d p = 6) ↔
      a + 2 * (c + d) < p ∧ p ≤ a + 3 * (c + d) := by
  unfold bandOdd; dsimp only
  by_cases h0 : p = 0; · simp [h0]
  rw [if_neg h0]
  by_cases ha : p ≤ a; · simp [ha]; omega
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + d)
  · rw [if_pos h1]; cases (legSlot c d (p - a)).1 <;> simp <;> omega
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + d)
  · rw [if_pos h2]; cases (legSlot c d (p - a - (c + d))).1 <;> simp <;> omega
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + d)
  · rw [if_pos h3]; cases (legSlot c d (p - a - 2 * (c + d))).1 <;> simp [h3] <;> omega
  rw [if_neg h3]; by_cases hs : p - a - 3 * (c + d) ≤ d / 2 <;> simp [hs, h3]

private lemma bandOdd_iff_45 (a c d p : ℕ) :
    (bandOdd a c d p = 4 ∨ bandOdd a c d p = 5) ↔ a + 3 * (c + d) < p := by
  unfold bandOdd; dsimp only
  by_cases h0 : p = 0; · simp [h0]
  rw [if_neg h0]
  by_cases ha : p ≤ a; · simp [ha]; omega
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + d)
  · rw [if_pos h1]; cases (legSlot c d (p - a)).1 <;> simp <;> omega
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + d)
  · rw [if_pos h2]; cases (legSlot c d (p - a - (c + d))).1 <;> simp <;> omega
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + d)
  · rw [if_pos h3]; cases (legSlot c d (p - a - 2 * (c + d))).1 <;> simp <;> omega
  rw [if_neg h3]; by_cases hs : p - a - 3 * (c + d) ≤ d / 2 <;> simp [hs] <;> omega

private lemma gOdd_inj_layer1 {a c d q p₁ p₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (l1 : a < p₁) (u1 : p₁ ≤ a + (c + d)) (l2 : a < p₂) (u2 : p₂ ≤ a + (c + d))
    (hb : bandOdd a c d p₁ = bandOdd a c d p₂) (heq : gOdd a c d p₁ = gOdd a c d p₂) :
    p₁ = p₂ := by
  have hb_eval : ∀ p, a < p → p ≤ a + (c + d) →
      bandOdd a c d p = if (legSlot c d (p - a)).1 then 8 else 1 := by
    intro p hl hu; unfold bandOdd; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos hu]
  have hg_eval : ∀ p, a < p → p ≤ a + (c + d) →
      gOdd a c d p = if (legSlot c d (p - a)).1 then
        3 * ((c + d) / 2) + 2 * ((c + d) / 2 + 1) + d + 1 + (legSlot c d (p - a)).2
      else 1 + (legSlot c d (p - a)).2 := by
    intro p hl hu; unfold gOdd; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos hu]
  rw [hb_eval p₁ l1 u1, hb_eval p₂ l2 u2] at hb
  rw [hg_eval p₁ l1 u1, hg_eval p₂ l2 u2] at heq
  have hflg : (legSlot c d (p₁ - a)).1 = (legSlot c d (p₂ - a)).1 := by
    cases hf1 : (legSlot c d (p₁ - a)).1 <;> cases hf2 : (legSlot c d (p₂ - a)).1 <;>
      simp [hf1, hf2] at hb ⊢
  rw [hflg] at heq
  have hsnd : (legSlot c d (p₁ - a)).2 = (legSlot c d (p₂ - a)).2 := by
    cases hf2 : (legSlot c d (p₂ - a)).1 <;> simp [hf2] at heq <;> omega
  have hk := legSlot_inj hcd (by omega) (by omega) (Prod.ext hflg hsnd)
  omega

private lemma gOdd_inj_layer2 {a c d q p₁ p₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (l1 : a + (c + d) < p₁) (u1 : p₁ ≤ a + 2 * (c + d))
    (l2 : a + (c + d) < p₂) (u2 : p₂ ≤ a + 2 * (c + d))
    (hb : bandOdd a c d p₁ = bandOdd a c d p₂) (heq : gOdd a c d p₁ = gOdd a c d p₂) :
    p₁ = p₂ := by
  have hb_eval : ∀ p, a + (c + d) < p → p ≤ a + 2 * (c + d) →
      bandOdd a c d p = if (legSlot c d (p - a - (c + d))).1 then 2 else 7 := by
    intro p hl hu; unfold bandOdd; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu]
  have hg_eval : ∀ p, a + (c + d) < p → p ≤ a + 2 * (c + d) →
      gOdd a c d p = if (legSlot c d (p - a - (c + d))).1 then
        (c + d) / 2 + ((c + d) / 2 + 1) - (legSlot c d (p - a - (c + d))).2
      else 3 * ((c + d) / 2) + 2 * ((c + d) / 2 + 1) + d - (legSlot c d (p - a - (c + d))).2 := by
    intro p hl hu; unfold gOdd; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu]
  rw [hb_eval p₁ l1 u1, hb_eval p₂ l2 u2] at hb
  rw [hg_eval p₁ l1 u1, hg_eval p₂ l2 u2] at heq
  have hflg : (legSlot c d (p₁ - a - (c + d))).1 = (legSlot c d (p₂ - a - (c + d))).1 := by
    cases hf1 : (legSlot c d (p₁ - a - (c + d))).1 <;>
      cases hf2 : (legSlot c d (p₂ - a - (c + d))).1 <;> simp [hf1, hf2] at hb ⊢
  have hb1 := legSlot_bounds hcd (k := p₁ - a - (c + d)) (by omega) (by omega)
  have hb2 := legSlot_bounds hcd (k := p₂ - a - (c + d)) (by omega) (by omega)
  rw [hflg] at heq
  have hsnd : (legSlot c d (p₁ - a - (c + d))).2 = (legSlot c d (p₂ - a - (c + d))).2 := by
    cases hf2 : (legSlot c d (p₂ - a - (c + d))).1 <;>
      simp [hf2] at heq hb1 hb2 hflg <;> omega
  have hk := legSlot_inj hcd (by omega) (by omega) (Prod.ext hflg hsnd)
  omega

private lemma gOdd_inj_layer3 {a c d q p₁ p₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (l1 : a + 2 * (c + d) < p₁) (u1 : p₁ ≤ a + 3 * (c + d))
    (l2 : a + 2 * (c + d) < p₂) (u2 : p₂ ≤ a + 3 * (c + d))
    (hb : bandOdd a c d p₁ = bandOdd a c d p₂) (heq : gOdd a c d p₁ = gOdd a c d p₂) :
    p₁ = p₂ := by
  have hb_eval : ∀ p, a + 2 * (c + d) < p → p ≤ a + 3 * (c + d) →
      bandOdd a c d p = if (legSlot c d (p - a - 2 * (c + d))).1 then 6 else 3 := by
    intro p hl hu; unfold bandOdd; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu]
  have hg_eval : ∀ p, a + 2 * (c + d) < p → p ≤ a + 3 * (c + d) →
      gOdd a c d p = if (legSlot c d (p - a - 2 * (c + d))).1 then
        2 * ((c + d) / 2) + ((c + d) / 2 + 1) + d + 1 + (legSlot c d (p - a - 2 * (c + d))).2
      else (c + d) / 2 + ((c + d) / 2 + 1) + 1 + (legSlot c d (p - a - 2 * (c + d))).2 := by
    intro p hl hu; unfold gOdd; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu]
  rw [hb_eval p₁ l1 u1, hb_eval p₂ l2 u2] at hb
  rw [hg_eval p₁ l1 u1, hg_eval p₂ l2 u2] at heq
  have hflg : (legSlot c d (p₁ - a - 2 * (c + d))).1 =
      (legSlot c d (p₂ - a - 2 * (c + d))).1 := by
    cases hf1 : (legSlot c d (p₁ - a - 2 * (c + d))).1 <;>
      cases hf2 : (legSlot c d (p₂ - a - 2 * (c + d))).1 <;> simp [hf1, hf2] at hb ⊢
  rw [hflg] at heq
  have hsnd : (legSlot c d (p₁ - a - 2 * (c + d))).2 =
      (legSlot c d (p₂ - a - 2 * (c + d))).2 := by
    cases hf2 : (legSlot c d (p₂ - a - 2 * (c + d))).1 <;> simp [hf2] at heq <;> omega
  have hk := legSlot_inj hcd (by omega) (by omega) (Prod.ext hflg hsnd)
  omega

/-- Decodes the structural region of `p` from its band `b ∈ {0..9}` and proves injectivity
within each band. -/
private lemma gOdd_inj {a c d q p₁ p₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (hp₁ : p₁ ≤ a + 3 * c + 4 * d) (hp₂ : p₂ ≤ a + 3 * c + 4 * d)
    (heq : gOdd a c d p₁ = gOdd a c d p₂) : p₁ = p₂ := by
  have hb := bandOdd_eq_of_gOdd_eq hcd hp₁ hp₂ heq
  by_cases b0 : bandOdd a c d p₁ = 0
  · have e1 := (bandOdd_iff_0 a c d p₁).mp b0
    have e2 := (bandOdd_iff_0 a c d p₂).mp (hb ▸ b0); omega
  by_cases b9 : bandOdd a c d p₁ = 9
  · obtain ⟨n1, a1⟩ := (bandOdd_iff_9 a c d p₁).mp b9
    obtain ⟨n2, a2⟩ := (bandOdd_iff_9 a c d p₂).mp (hb ▸ b9)
    unfold gOdd at heq; dsimp only at heq
    rw [if_neg n1, if_pos a1, if_neg n2, if_pos a2] at heq; omega
  by_cases b18 : bandOdd a c d p₁ = 1 ∨ bandOdd a c d p₁ = 8
  · obtain ⟨l1, u1⟩ := (bandOdd_iff_18 a c d p₁).mp b18
    obtain ⟨l2, u2⟩ := (bandOdd_iff_18 a c d p₂).mp (hb ▸ b18)
    exact gOdd_inj_layer1 hcd l1 u1 l2 u2 hb heq
  by_cases b27 : bandOdd a c d p₁ = 2 ∨ bandOdd a c d p₁ = 7
  · obtain ⟨l1, u1⟩ := (bandOdd_iff_27 a c d p₁).mp b27
    obtain ⟨l2, u2⟩ := (bandOdd_iff_27 a c d p₂).mp (hb ▸ b27)
    exact gOdd_inj_layer2 hcd l1 u1 l2 u2 hb heq
  by_cases b36 : bandOdd a c d p₁ = 3 ∨ bandOdd a c d p₁ = 6
  · obtain ⟨l1, u1⟩ := (bandOdd_iff_36 a c d p₁).mp b36
    obtain ⟨l2, u2⟩ := (bandOdd_iff_36 a c d p₂).mp (hb ▸ b36)
    exact gOdd_inj_layer3 hcd l1 u1 l2 u2 hb heq
  · have b45 : bandOdd a c d p₁ = 4 ∨ bandOdd a c d p₁ = 5 := by
      have hle := (gOdd_in_band hcd hp₁).1; omega
    have l1 := (bandOdd_iff_45 a c d p₁).mp b45
    have l2 := (bandOdd_iff_45 a c d p₂).mp (hb ▸ b45)
    have hb_eval : ∀ p, a + 3 * (c + d) < p →
        bandOdd a c d p = if p - a - 3 * (c + d) ≤ d / 2 then 5 else 4 := by
      intro p hl; unfold bandOdd; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    have hg_eval : ∀ p, a + 3 * (c + d) < p →
        gOdd a c d p = if p - a - 3 * (c + d) ≤ d / 2 then
          2 * ((c + d) / 2) + ((c + d) / 2 + 1) + d - (p - a - 3 * (c + d) - 1)
        else 2 * ((c + d) / 2) + ((c + d) / 2 + 1) + (d - d / 2) -
          (p - a - 3 * (c + d) - d / 2 - 1) := by
      intro p hl; unfold gOdd; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    rw [hb_eval p₁ l1, hb_eval p₂ l2] at hb
    rw [hg_eval p₁ l1, hg_eval p₂ l2] at heq
    by_cases hs1 : p₁ - a - 3 * (c + d) ≤ d / 2 <;>
      by_cases hs2 : p₂ - a - 3 * (c + d) ≤ d / 2 <;>
      simp [hs1, hs2] at hb heq <;> omega

/- Evaluation helpers for `gOdd` on each of the four depth layers. -/

private lemma gOdd_layer1_A {a c d q k i : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) (hsl : legSlot c d k = (false, i)) :
    gOdd a c d (a + k) = 1 + i := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hsub : a + k - a = k := by omega
  rw [hsub, hsl]; simp

private lemma gOdd_layer1_B {a c d q k j : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) (hsl : legSlot c d k = (true, j)) :
    gOdd a c d (a + k) = 5 * q + d + 3 + j := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hsub : a + k - a = k := by omega
  rw [hsub, hsl]; simp; omega

private lemma gOdd_layer2_A {a c d q k i : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) (hsl : legSlot c d k = (false, i)) :
    gOdd a c d (a + (c + d) + k) = 5 * q + d + 2 - i := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hsub : a + (c + d) + k - a - (c + d) = k := by omega
  rw [hsub, hsl]; simp; omega

private lemma gOdd_layer2_B {a c d q k j : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) (hsl : legSlot c d k = (true, j)) :
    gOdd a c d (a + (c + d) + k) = 2 * q + 1 - j := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hsub : a + (c + d) + k - a - (c + d) = k := by omega
  rw [hsub, hsl]; simp; omega

private lemma gOdd_layer3_A {a c d q k i : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) (hsl : legSlot c d k = (false, i)) :
    gOdd a c d (a + 2 * (c + d) + k) = 2 * q + 2 + i := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  have hsub : a + 2 * (c + d) + k - a - 2 * (c + d) = k := by omega
  rw [hsub, hsl]; simp; omega

private lemma gOdd_layer3_B {a c d q k j : ℕ} (hcd : c + d = 2 * q + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ c + d) (hsl : legSlot c d k = (true, j)) :
    gOdd a c d (a + 2 * (c + d) + k) = 3 * q + d + 2 + j := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  have hsub : a + 2 * (c + d) + k - a - 2 * (c + d) = k := by omega
  rw [hsub, hsl]; simp; omega

private lemma gOdd_layer4_A {a c d q s : ℕ} (hcd : c + d = 2 * q + 1)
    (hs1 : 1 ≤ s) (hs2 : s ≤ d / 2) :
    gOdd a c d (a + 3 * (c + d) + s) = 3 * q + d + 1 - (s - 1) := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have hsub : a + 3 * (c + d) + s - a - 3 * (c + d) = s := by omega
  rw [hsub, if_pos hs2]; omega

private lemma gOdd_layer4_B {a c d q s : ℕ} (hcd : c + d = 2 * q + 1)
    (hs1 : d / 2 < s) (hs2 : s ≤ d) :
    gOdd a c d (a + 3 * (c + d) + s) = 3 * q + (d - d / 2) + 1 - (s - d / 2 - 1) := by
  unfold gOdd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have hsub : a + 3 * (c + d) + s - a - 3 * (c + d) = s := by omega
  rw [hsub, if_neg (by omega)]; omega

/-- Every edge difference `e ∈ [1, a + 3*c + 4*d]` is realized under `gOdd` when `c + d = 2*q + 1`. -/
private lemma gOdd_cover {a c d q e : ℕ} (hcd : c + d = 2 * q + 1)
    (he1 : 1 ≤ e) (he2 : e ≤ a + 3 * c + 4 * d) :
    ∃ x y, x ≤ a + 3 * c + 4 * d ∧ y ≤ a + 3 * c + 4 * d ∧
      SpiderEdge a c d x y ∧ Nat.dist (gOdd a c d x) (gOdd a c d y) = e := by
  by_cases hA : e ≤ q
  · obtain ⟨hk1, hk2, hsl⟩ := invA_spec hcd (i := e - 1) (by omega)
    refine ⟨0, a + invA c d (e - 1), by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
    rw [gOdd_zero, gOdd_layer1_A hcd hk1 hk2 hsl]; unfold Nat.dist; omega
  by_cases hB : e ≤ q + d
  · rcases Nat.even_or_odd' (q + d - e) with ⟨t, ht | ht⟩
    · let dA := d / 2
      let dB := d - dA
      let s := d - t
      have hs1 : dA < s := by omega
      have hs2 : s ≤ d := by omega
      have hsl := legSlot_depth4_B hcd hs1 hs2
      refine ⟨a + 2 * (c + d) + (c + s), a + 3 * (c + d) + s, by omega, by omega,
        Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [gOdd_layer3_B hcd (by omega) (by omega) hsl, gOdd_layer4_B hcd hs1 hs2]
      unfold Nat.dist; omega
    · let s := t + 1
      have hs1 : 1 ≤ s := by omega
      have hs2 : s ≤ d / 2 := by omega
      have hsl := legSlot_depth4_A hcd hs1 hs2
      refine ⟨a + 2 * (c + d) + (c + s), a + 3 * (c + d) + s, by omega, by omega,
        Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [gOdd_layer3_A hcd (by omega) (by omega) hsl, gOdd_layer4_A hcd hs1 hs2]
      unfold Nat.dist; omega
  by_cases hC : e ≤ 3 * q + d + 1
  · rcases Nat.even_or_odd' (3 * q + d + 1 - e) with ⟨t, ht | ht⟩
    · obtain ⟨hk1, hk2, hsl⟩ := invB_spec hcd (j := q - t) (by omega)
      refine ⟨a + (c + d) + invB c d (q - t), a + 2 * (c + d) + invB c d (q - t),
        by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [gOdd_layer2_B hcd hk1 hk2 hsl, gOdd_layer3_B hcd hk1 hk2 hsl]
      unfold Nat.dist; omega
    · obtain ⟨hk1, hk2, hsl⟩ := invA_spec hcd (i := t) (by omega)
      refine ⟨a + (c + d) + invA c d t, a + 2 * (c + d) + invA c d t,
        by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [gOdd_layer2_A hcd hk1 hk2 hsl, gOdd_layer3_A hcd hk1 hk2 hsl]
      unfold Nat.dist; omega
  by_cases hD : e ≤ 5 * q + d + 2
  · rcases Nat.even_or_odd' (5 * q + d + 2 - e) with ⟨t, ht | ht⟩
    · obtain ⟨hk1, hk2, hsl⟩ := invB_spec hcd (j := q - t) (by omega)
      refine ⟨a + invB c d (q - t), a + (c + d) + invB c d (q - t),
        by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
      rw [gOdd_layer1_B hcd hk1 hk2 hsl, gOdd_layer2_B hcd hk1 hk2 hsl]
      unfold Nat.dist; omega
    · obtain ⟨hk1, hk2, hsl⟩ := invA_spec hcd (i := t) (by omega)
      refine ⟨a + invA c d t, a + (c + d) + invA c d t,
        by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
      rw [gOdd_layer1_A hcd hk1 hk2 hsl, gOdd_layer2_A hcd hk1 hk2 hsl]
      unfold Nat.dist; omega
  by_cases hE : e ≤ 6 * q + d + 3
  · obtain ⟨hk1, hk2, hsl⟩ := invB_spec hcd (j := e - (5 * q + d + 3)) (by omega)
    refine ⟨0, a + invB c d (e - (5 * q + d + 3)),
      by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
    rw [gOdd_zero, gOdd_layer1_B hcd hk1 hk2 hsl]; unfold Nat.dist; omega
  · let y := e - (3 * c + 4 * d)
    refine ⟨0, y, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
    rw [gOdd_zero]
    unfold gOdd; dsimp only
    rw [if_neg (by omega), if_pos (by omega)]
    unfold Nat.dist; omega

/-
### Part 3: Universal 1-leg attachments for even `c + d`
-/

/-- Embeds `S(1^a, 3^(c+1), 4^d)` minus the `c+1`-st 3-leg into `S(1^a, 3^c, 4^d)`
and labels the extra 3-leg as `(m - 1, 0, m)` while shifting the base labeling by `+1`. -/
private def gAttach3 (a c d p : ℕ) : ℕ :=
  let n := c + 1 + d
  let n' := c + d
  let m := a + 3 * (c + 1) + 4 * d
  if p = 0 then 1
  else if p ≤ a then gOdd a c d p + 1
  else if p ≤ a + n then
    let k := p - a
    if k < c + 1 then gOdd a c d (a + k) + 1
    else if k = c + 1 then m - 1
    else gOdd a c d (a + k - 1) + 1
  else if p ≤ a + 2 * n then
    let k := p - a - n
    if k < c + 1 then gOdd a c d (a + n' + k) + 1
    else if k = c + 1 then 0
    else gOdd a c d (a + n' + k - 1) + 1
  else if p ≤ a + 3 * n then
    let k := p - a - 2 * n
    if k < c + 1 then gOdd a c d (a + 2 * n' + k) + 1
    else if k = c + 1 then m
    else gOdd a c d (a + 2 * n' + k - 1) + 1
  else
    let s := p - a - 3 * n
    gOdd a c d (a + 3 * n' + s) + 1

/-- Map from non-extra vertices of `S(1^a, 3^(c+1), 4^d)` to `{0, ..., a + 3*c + 4*d}`. -/
private def proj3 (a c d p : ℕ) : ℕ :=
  let n := c + 1 + d
  let n' := c + d
  if p ≤ a then p
  else if p ≤ a + n then
    let k := p - a
    if k < c + 1 then a + k else a + k - 1
  else if p ≤ a + 2 * n then
    let k := p - a - n
    if k < c + 1 then a + n' + k else a + n' + k - 1
  else if p ≤ a + 3 * n then
    let k := p - a - 2 * n
    if k < c + 1 then a + 2 * n' + k else a + 2 * n' + k - 1
  else
    let s := p - a - 3 * n
    a + 3 * n' + s

private def lift3 (a c d u : ℕ) : ℕ :=
  let n := c + 1 + d
  let n' := c + d
  if u ≤ a then u
  else if u ≤ a + n' then
    let k := u - a
    if k ≤ c then a + k else a + k + 1
  else if u ≤ a + 2 * n' then
    let k := u - a - n'
    if k ≤ c then a + n + k else a + n + k + 1
  else if u ≤ a + 3 * n' then
    let k := u - a - 2 * n'
    if k ≤ c then a + 2 * n + k else a + 2 * n + k + 1
  else
    let s := u - a - 3 * n'
    a + 3 * n + s

private lemma gAttach3_eq_proj {a c d p : ℕ}
    (h1 : p ≠ a + (c + 1)) (h2 : p ≠ a + (c + 1 + d) + (c + 1))
    (h3 : p ≠ a + 2 * (c + 1 + d) + (c + 1)) :
    gAttach3 a c d p = gOdd a c d (proj3 a c d p) + 1 := by
  unfold gAttach3 proj3; dsimp only
  by_cases h0 : p = 0
  · simp [h0, gOdd_zero]
  split_ifs <;> first | rfl | omega

private lemma proj3_le {a c d p : ℕ} (hp : p ≤ a + 3 * (c + 1) + 4 * d) :
    proj3 a c d p ≤ a + 3 * c + 4 * d := by
  unfold proj3; dsimp only
  by_cases ha : p ≤ a; · rw [if_pos ha]; omega
  rw [if_neg ha]
  by_cases h1 : p ≤ a + (c + 1 + d)
  · rw [if_pos h1]; by_cases hk : p - a < c + 1 <;> simp [hk] <;> omega
  rw [if_neg h1]
  by_cases h2 : p ≤ a + 2 * (c + 1 + d)
  · rw [if_pos h2]; by_cases hk : p - a - (c + 1 + d) < c + 1 <;> simp [hk] <;> omega
  rw [if_neg h2]
  by_cases h3 : p ≤ a + 3 * (c + 1 + d)
  · rw [if_pos h3]; by_cases hk : p - a - 2 * (c + 1 + d) < c + 1 <;> simp [hk] <;> omega
  rw [if_neg h3]; omega

private lemma proj3_layer (a c d p : ℕ) :
    (p ≤ a → proj3 a c d p ≤ a) ∧
    (a < p → p ≤ a + (c + 1 + d) → p ≠ a + (c + 1) →
      a < proj3 a c d p ∧ proj3 a c d p ≤ a + (c + d)) ∧
    (a + (c + 1 + d) < p → p ≤ a + 2 * (c + 1 + d) → p ≠ a + (c + 1 + d) + (c + 1) →
      a + (c + d) < proj3 a c d p ∧ proj3 a c d p ≤ a + 2 * (c + d)) ∧
    (a + 2 * (c + 1 + d) < p → p ≤ a + 3 * (c + 1 + d) →
      p ≠ a + 2 * (c + 1 + d) + (c + 1) →
      a + 2 * (c + d) < proj3 a c d p ∧ proj3 a c d p ≤ a + 3 * (c + d)) ∧
    (a + 3 * (c + 1 + d) < p → a + 3 * (c + d) < proj3 a c d p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold proj3; dsimp only; rw [if_pos h]; exact h
  · intro l u hne; unfold proj3; dsimp only; rw [if_neg (by omega), if_pos u]
    by_cases hk : p - a < c + 1 <;> simp [hk] <;> omega
  · intro l u hne; unfold proj3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos u]
    by_cases hk : p - a - (c + 1 + d) < c + 1 <;> simp [hk] <;> omega
  · intro l u hne; unfold proj3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos u]
    by_cases hk : p - a - 2 * (c + 1 + d) < c + 1 <;> simp [hk] <;> omega
  · intro l; unfold proj3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma proj3_region_of_val {a c d p : ℕ}
    (h1 : p ≠ a + (c + 1)) (h2 : p ≠ a + (c + 1 + d) + (c + 1))
    (h3 : p ≠ a + 2 * (c + 1 + d) + (c + 1)) :
    (proj3 a c d p ≤ a → p ≤ a) ∧
    (a < proj3 a c d p → proj3 a c d p ≤ a + (c + d) → a < p ∧ p ≤ a + (c + 1 + d)) ∧
    (a + (c + d) < proj3 a c d p → proj3 a c d p ≤ a + 2 * (c + d) →
      a + (c + 1 + d) < p ∧ p ≤ a + 2 * (c + 1 + d)) ∧
    (a + 2 * (c + d) < proj3 a c d p → proj3 a c d p ≤ a + 3 * (c + d) →
      a + 2 * (c + 1 + d) < p ∧ p ≤ a + 3 * (c + 1 + d)) ∧
    (a + 3 * (c + d) < proj3 a c d p → a + 3 * (c + 1 + d) < p) := by
  have L := proj3_layer a c d p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hv; by_contra h
    by_cases r1 : p ≤ a + (c + 1 + d); · have := L.2.1 (by omega) r1 h1; omega
    by_cases r2 : p ≤ a + 2 * (c + 1 + d); · have := L.2.2.1 (by omega) r2 h2; omega
    by_cases r3 : p ≤ a + 3 * (c + 1 + d); · have := L.2.2.2.1 (by omega) r3 h3; omega
    have := L.2.2.2.2 (by omega); omega
  · intro hl hu; by_contra h
    by_cases r0 : p ≤ a; · have := L.1 r0; omega
    by_cases r2 : p ≤ a + 2 * (c + 1 + d); · have := L.2.2.1 (by omega) r2 h2; omega
    by_cases r3 : p ≤ a + 3 * (c + 1 + d); · have := L.2.2.2.1 (by omega) r3 h3; omega
    have := L.2.2.2.2 (by omega); omega
  · intro hl hu; by_contra h
    by_cases r0 : p ≤ a; · have := L.1 r0; omega
    by_cases r1 : p ≤ a + (c + 1 + d); · have := L.2.1 (by omega) r1 h1; omega
    by_cases r3 : p ≤ a + 3 * (c + 1 + d); · have := L.2.2.2.1 (by omega) r3 h3; omega
    have := L.2.2.2.2 (by omega); omega
  · intro hl hu; by_contra h
    by_cases r0 : p ≤ a; · have := L.1 r0; omega
    by_cases r1 : p ≤ a + (c + 1 + d); · have := L.2.1 (by omega) r1 h1; omega
    by_cases r2 : p ≤ a + 2 * (c + 1 + d); · have := L.2.2.1 (by omega) r2 h2; omega
    have := L.2.2.2.2 (by omega); omega
  · intro hl; by_contra h
    by_cases r0 : p ≤ a; · have := L.1 r0; omega
    by_cases r1 : p ≤ a + (c + 1 + d); · have := L.2.1 (by omega) r1 h1; omega
    by_cases r2 : p ≤ a + 2 * (c + 1 + d); · have := L.2.2.1 (by omega) r2 h2; omega
    have := L.2.2.2.1 (by omega) (by omega) h3; omega

private lemma proj3_inj {a c d p₁ p₂ : ℕ}
    (h1a : p₁ ≠ a + (c + 1)) (h2a : p₁ ≠ a + (c + 1 + d) + (c + 1))
    (h3a : p₁ ≠ a + 2 * (c + 1 + d) + (c + 1))
    (h1b : p₂ ≠ a + (c + 1)) (h2b : p₂ ≠ a + (c + 1 + d) + (c + 1))
    (h3b : p₂ ≠ a + 2 * (c + 1 + d) + (c + 1))
    (heq : proj3 a c d p₁ = proj3 a c d p₂) : p₁ = p₂ := by
  have L₁ := proj3_layer a c d p₁
  have R₂ := proj3_region_of_val h1b h2b h3b
  by_cases ha₁ : p₁ ≤ a
  · have ha₂ := R₂.1 (heq ▸ L₁.1 ha₁)
    unfold proj3 at heq; dsimp only at heq; rw [if_pos ha₁, if_pos ha₂] at heq; exact heq
  by_cases h1₁ : p₁ ≤ a + (c + 1 + d)
  · have b₁ := L₁.2.1 (by omega) h1₁ h1a
    have h1₂ := R₂.2.1 (heq ▸ b₁.1) (heq ▸ b₁.2)
    have h_ev : ∀ p, a < p → p ≤ a + (c + 1 + d) →
        proj3 a c d p = if p - a < c + 1 then a + (p - a) else a + (p - a) - 1 := by
      intro p hl hu; unfold proj3; dsimp only; rw [if_neg (by omega), if_pos hu]
    rw [h_ev p₁ (by omega) h1₁, h_ev p₂ h1₂.1 h1₂.2] at heq
    by_cases k1 : p₁ - a < c + 1 <;> by_cases k2 : p₂ - a < c + 1 <;>
      simp [k1, k2] at heq <;> omega
  by_cases h2₁ : p₁ ≤ a + 2 * (c + 1 + d)
  · have b₁ := L₁.2.2.1 (by omega) h2₁ h2a
    have h2₂ := R₂.2.2.1 (heq ▸ b₁.1) (heq ▸ b₁.2)
    have h_ev : ∀ p, a + (c + 1 + d) < p → p ≤ a + 2 * (c + 1 + d) →
        proj3 a c d p = if p - a - (c + 1 + d) < c + 1 then
          a + (c + d) + (p - a - (c + 1 + d))
        else a + (c + d) + (p - a - (c + 1 + d)) - 1 := by
      intro p hl hu; unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos hu]
    rw [h_ev p₁ (by omega) h2₁, h_ev p₂ h2₂.1 h2₂.2] at heq
    by_cases k1 : p₁ - a - (c + 1 + d) < c + 1 <;>
      by_cases k2 : p₂ - a - (c + 1 + d) < c + 1 <;>
      simp [k1, k2] at heq <;> omega
  by_cases h3₁ : p₁ ≤ a + 3 * (c + 1 + d)
  · have b₁ := L₁.2.2.2.1 (by omega) h3₁ h3a
    have h3₂ := R₂.2.2.2.1 (heq ▸ b₁.1) (heq ▸ b₁.2)
    have h_ev : ∀ p, a + 2 * (c + 1 + d) < p → p ≤ a + 3 * (c + 1 + d) →
        proj3 a c d p = if p - a - 2 * (c + 1 + d) < c + 1 then
          a + 2 * (c + d) + (p - a - 2 * (c + 1 + d))
        else a + 2 * (c + d) + (p - a - 2 * (c + 1 + d)) - 1 := by
      intro p hl hu; unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu]
    rw [h_ev p₁ (by omega) h3₁, h_ev p₂ h3₂.1 h3₂.2] at heq
    by_cases k1 : p₁ - a - 2 * (c + 1 + d) < c + 1 <;>
      by_cases k2 : p₂ - a - 2 * (c + 1 + d) < c + 1 <;>
      simp [k1, k2] at heq <;> omega
  · have h4₂ := R₂.2.2.2.2 (heq ▸ L₁.2.2.2.2 (by omega))
    have h_ev : ∀ p, a + 3 * (c + 1 + d) < p →
        proj3 a c d p = a + 3 * (c + d) + (p - a - 3 * (c + 1 + d)) := by
      intro p hl; unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h_ev p₁ (by omega), h_ev p₂ h4₂] at heq
    omega

private lemma gAttach3_extra_vals (a c d : ℕ) :
    gAttach3 a c d (a + (c + 1)) = a + 3 * (c + 1) + 4 * d - 1 ∧
    gAttach3 a c d (a + (c + 1 + d) + (c + 1)) = 0 ∧
    gAttach3 a c d (a + 2 * (c + 1 + d) + (c + 1)) = a + 3 * (c + 1) + 4 * d := by
  refine ⟨?_, ?_, ?_⟩
  · unfold gAttach3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_pos (by omega)]
  · unfold gAttach3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_pos (by omega)]
  · unfold gAttach3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_neg (by omega), if_pos (by omega)]

private lemma gAttach3_le {a c d q p : ℕ} (hcd : c + d = 2 * q + 1)
    (hp : p ≤ a + 3 * (c + 1) + 4 * d) :
    gAttach3 a c d p ≤ a + 3 * (c + 1) + 4 * d := by
  by_cases h1 : p = a + (c + 1)
  · rw [h1, (gAttach3_extra_vals a c d).1]; omega
  by_cases h2 : p = a + (c + 1 + d) + (c + 1)
  · rw [h2, (gAttach3_extra_vals a c d).2.1]; omega
  by_cases h3 : p = a + 2 * (c + 1 + d) + (c + 1)
  · rw [h3, (gAttach3_extra_vals a c d).2.2]
  rw [gAttach3_eq_proj h1 h2 h3]
  have hle := gOdd_le hcd (proj3_le hp)
  omega

private lemma gAttach3_inj {a c d q p₁ p₂ : ℕ} (hcd : c + d = 2 * q + 1)
    (hp₁ : p₁ ≤ a + 3 * (c + 1) + 4 * d) (hp₂ : p₂ ≤ a + 3 * (c + 1) + 4 * d)
    (heq : gAttach3 a c d p₁ = gAttach3 a c d p₂) : p₁ = p₂ := by
  have hev := gAttach3_extra_vals a c d
  have hrange : ∀ p ≤ a + 3 * (c + 1) + 4 * d,
      p ≠ a + (c + 1) → p ≠ a + (c + 1 + d) + (c + 1) →
      p ≠ a + 2 * (c + 1 + d) + (c + 1) →
      1 ≤ gAttach3 a c d p ∧ gAttach3 a c d p ≤ a + 3 * c + 4 * d + 1 := by
    intro p hp h1 h2 h3
    rw [gAttach3_eq_proj h1 h2 h3]
    have hle := gOdd_le hcd (proj3_le hp)
    omega
  by_cases h1a : p₁ = a + (c + 1)
  · rw [h1a, hev.1] at heq
    by_cases h1b : p₂ = a + (c + 1); · omega
    by_cases h2b : p₂ = a + (c + 1 + d) + (c + 1); · rw [h2b, hev.2.1] at heq; omega
    by_cases h3b : p₂ = a + 2 * (c + 1 + d) + (c + 1); · rw [h3b, hev.2.2] at heq; omega
    have hr := hrange p₂ hp₂ h1b h2b h3b; omega
  by_cases h2a : p₁ = a + (c + 1 + d) + (c + 1)
  · rw [h2a, hev.2.1] at heq
    by_cases h1b : p₂ = a + (c + 1); · rw [h1b, hev.1] at heq; omega
    by_cases h2b : p₂ = a + (c + 1 + d) + (c + 1); · omega
    by_cases h3b : p₂ = a + 2 * (c + 1 + d) + (c + 1); · rw [h3b, hev.2.2] at heq; omega
    have hr := hrange p₂ hp₂ h1b h2b h3b; omega
  by_cases h3a : p₁ = a + 2 * (c + 1 + d) + (c + 1)
  · rw [h3a, hev.2.2] at heq
    by_cases h1b : p₂ = a + (c + 1); · rw [h1b, hev.1] at heq; omega
    by_cases h2b : p₂ = a + (c + 1 + d) + (c + 1); · rw [h2b, hev.2.1] at heq; omega
    by_cases h3b : p₂ = a + 2 * (c + 1 + d) + (c + 1); · omega
    have hr := hrange p₂ hp₂ h1b h2b h3b; omega
  have hr₁ := hrange p₁ hp₁ h1a h2a h3a
  by_cases h1b : p₂ = a + (c + 1); · rw [h1b, hev.1] at heq; omega
  by_cases h2b : p₂ = a + (c + 1 + d) + (c + 1); · rw [h2b, hev.2.1] at heq; omega
  by_cases h3b : p₂ = a + 2 * (c + 1 + d) + (c + 1); · rw [h3b, hev.2.2] at heq; omega
  rw [gAttach3_eq_proj h1a h2a h3a, gAttach3_eq_proj h1b h2b h3b] at heq
  have hpj := gOdd_inj hcd (proj3_le hp₁) (proj3_le hp₂) (by omega)
  exact proj3_inj h1a h2a h3a h1b h2b h3b hpj

private lemma lift3_props {a c d u : ℕ} (hu : u ≤ a + 3 * c + 4 * d) :
    lift3 a c d u ≤ a + 3 * (c + 1) + 4 * d ∧
    lift3 a c d u ≠ a + (c + 1) ∧
    lift3 a c d u ≠ a + (c + 1 + d) + (c + 1) ∧
    lift3 a c d u ≠ a + 2 * (c + 1 + d) + (c + 1) ∧
    proj3 a c d (lift3 a c d u) = u := by
  by_cases ha : u ≤ a
  · have hl : lift3 a c d u = u := by unfold lift3; dsimp only; rw [if_pos ha]
    rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    unfold proj3; dsimp only; rw [if_pos ha]
  by_cases h1 : u ≤ a + (c + d)
  · by_cases hk : u - a ≤ c
    · have hl : lift3 a c d u = a + (u - a) := by
        unfold lift3; dsimp only; rw [if_neg ha, if_pos h1, if_pos hk]
      rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold proj3; dsimp only; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
    · have hl : lift3 a c d u = a + (u - a) + 1 := by
        unfold lift3; dsimp only; rw [if_neg ha, if_pos h1, if_neg hk]
      rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold proj3; dsimp only; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
  by_cases h2 : u ≤ a + 2 * (c + d)
  · by_cases hk : u - a - (c + d) ≤ c
    · have hl : lift3 a c d u = a + (c + 1 + d) + (u - a - (c + d)) := by
        unfold lift3; dsimp only; rw [if_neg ha, if_neg h1, if_pos h2, if_pos hk]
      rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
    · have hl : lift3 a c d u = a + (c + 1 + d) + (u - a - (c + d)) + 1 := by
        unfold lift3; dsimp only; rw [if_neg ha, if_neg h1, if_pos h2, if_neg hk]
      rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
  by_cases h3 : u ≤ a + 3 * (c + d)
  · by_cases hk : u - a - 2 * (c + d) ≤ c
    · have hl : lift3 a c d u = a + 2 * (c + 1 + d) + (u - a - 2 * (c + d)) := by
        unfold lift3; dsimp only; rw [if_neg ha, if_neg h1, if_neg h2, if_pos h3, if_pos hk]
      rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_pos (by omega)]; omega
    · have hl : lift3 a c d u = a + 2 * (c + 1 + d) + (u - a - 2 * (c + d)) + 1 := by
        unfold lift3; dsimp only; rw [if_neg ha, if_neg h1, if_neg h2, if_pos h3, if_neg hk]
      rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold proj3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega)]; omega
  · have hl : lift3 a c d u = a + 3 * (c + 1 + d) + (u - a - 3 * (c + d)) := by
      unfold lift3; dsimp only; rw [if_neg ha, if_neg h1, if_neg h2, if_neg h3]
    rw [hl]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    unfold proj3; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma lift3_edge {a c d x y : ℕ}
    (hxy : SpiderEdge a c d x y) :
    SpiderEdge a (c + 1) d (lift3 a c d x) (lift3 a c d y) := by
  unfold SpiderEdge at hxy ⊢
  rcases hxy with ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · left
    have hx : lift3 a c d 0 = 0 := by unfold lift3; dsimp only; rw [if_pos (Nat.zero_le a)]
    rw [hx]; refine ⟨rfl, ?_, ?_⟩
    · by_cases hy : y ≤ a
      · unfold lift3; dsimp only; rw [if_pos hy]; omega
      · unfold lift3; dsimp only; rw [if_neg hy, if_pos (by omega : y ≤ a + (c + d))]
        by_cases hk : y - a ≤ c
        · rw [if_pos hk]; omega
        · rw [if_neg hk]; omega
    · by_cases hy : y ≤ a
      · unfold lift3; dsimp only; rw [if_pos hy]; omega
      · unfold lift3; dsimp only; rw [if_neg hy, if_pos (by omega : y ≤ a + (c + d))]
        by_cases hk : y - a ≤ c
        · rw [if_pos hk]; omega
        · rw [if_neg hk]; omega
  · right; left
    have hkx : lift3 a c d x = if x - a ≤ c then a + (x - a) else a + (x - a) + 1 := by
      unfold lift3; dsimp only; rw [if_neg (by omega), if_pos (by omega : x ≤ a + (c + d))]
    have hky : lift3 a c d (x + c + d) =
        if x + c + d - a - (c + d) ≤ c then a + (c + 1 + d) + (x + c + d - a - (c + d))
        else a + (c + 1 + d) + (x + c + d - a - (c + d)) + 1 := by
      unfold lift3; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hkx, hky]
    by_cases hk : x - a ≤ c
    · rw [if_pos hk, if_pos (by omega)]; omega
    · rw [if_neg hk, if_neg (by omega)]; omega
  · right; right; left
    have hkx : lift3 a c d x =
        if x - a - (c + d) ≤ c then a + (c + 1 + d) + (x - a - (c + d))
        else a + (c + 1 + d) + (x - a - (c + d)) + 1 := by
      unfold lift3; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hky : lift3 a c d (x + c + d) =
        if x + c + d - a - 2 * (c + d) ≤ c then a + 2 * (c + 1 + d) + (x + c + d - a - 2 * (c + d))
        else a + 2 * (c + 1 + d) + (x + c + d - a - 2 * (c + d)) + 1 := by
      unfold lift3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hkx, hky]
    by_cases hk : x - a - (c + d) ≤ c
    · rw [if_pos hk, if_pos (by omega)]; omega
    · rw [if_neg hk, if_neg (by omega)]; omega
  · right; right; right
    have hkx : lift3 a c d x = a + 2 * (c + 1 + d) + (x - a - 2 * (c + d)) + 1 := by
      unfold lift3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega)]
    have hky : lift3 a c d (x + d) = a + 3 * (c + 1 + d) + (x + d - a - 3 * (c + d)) := by
      unfold lift3; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hkx, hky]; omega

private lemma gAttach3_cover {a c d q e : ℕ} (hcd : c + d = 2 * q + 1)
    (he1 : 1 ≤ e) (he2 : e ≤ a + 3 * (c + 1) + 4 * d) :
    ∃ x y, x ≤ a + 3 * (c + 1) + 4 * d ∧ y ≤ a + 3 * (c + 1) + 4 * d ∧
      SpiderEdge a (c + 1) d x y ∧ Nat.dist (gAttach3 a c d x) (gAttach3 a c d y) = e := by
  by_cases hbase : e ≤ a + 3 * c + 4 * d
  · obtain ⟨x, y, hx, hy, hedge, hdist⟩ := gOdd_cover hcd he1 hbase
    obtain ⟨lx_le, lx1, lx2, lx3, lx_p⟩ := lift3_props (a := a) (c := c) (d := d) hx
    obtain ⟨ly_le, ly1, ly2, ly3, ly_p⟩ := lift3_props (a := a) (c := c) (d := d) hy
    refine ⟨lift3 a c d x, lift3 a c d y, lx_le, ly_le, lift3_edge hedge, ?_⟩
    rw [gAttach3_eq_proj lx1 lx2 lx3, gAttach3_eq_proj ly1 ly2 ly3, lx_p, ly_p]
    unfold Nat.dist at hdist ⊢; omega
  · have hev := gAttach3_extra_vals a c d
    have h0 : gAttach3 a c d 0 = 1 := by simp [gAttach3]
    by_cases heA : e = a + 3 * c + 4 * d + 1
    · refine ⟨0, a + (c + 1), by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      rw [h0, hev.1]; unfold Nat.dist; omega
    by_cases heB : e = a + 3 * c + 4 * d + 2
    · refine ⟨a + (c + 1), a + (c + 1 + d) + (c + 1), by omega, by omega,
        Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
      rw [hev.1, hev.2.1]; unfold Nat.dist; omega
    · refine ⟨a + (c + 1 + d) + (c + 1), a + 2 * (c + 1 + d) + (c + 1), by omega, by omega,
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [hev.2.1, hev.2.2]; unfold Nat.dist; omega

/-- Embeds `S(1^a, 3^0, 4^(d+1))` minus the `d+1`-st 4-leg into `S(1^a, 3^0, 4^d)`
and labels the extra 4-leg as `(m - 1, 1, m, 0)` while shifting the base labeling by `+2`. -/
private def gAttach4 (a d p : ℕ) : ℕ :=
  let n := d + 1
  let m := a + 4 * (d + 1)
  if p = 0 then 2
  else if p ≤ a then gOdd a 0 d p + 2
  else if p ≤ a + n then
    if p < a + n then gOdd a 0 d p + 2 else m - 1
  else if p ≤ a + 2 * n then
    if p < a + 2 * n then gOdd a 0 d (p - 1) + 2 else 1
  else if p ≤ a + 3 * n then
    if p < a + 3 * n then gOdd a 0 d (p - 2) + 2 else m
  else
    if p < a + 4 * n then gOdd a 0 d (p - 3) + 2 else 0

private def proj4 (a d p : ℕ) : ℕ :=
  let n := d + 1
  if p ≤ a then p
  else if p ≤ a + n then p
  else if p ≤ a + 2 * n then p - 1
  else if p ≤ a + 3 * n then p - 2
  else p - 3

private def lift4 (a d u : ℕ) : ℕ :=
  if u ≤ a + d then u
  else if u ≤ a + 2 * d then u + 1
  else if u ≤ a + 3 * d then u + 2
  else u + 3

private lemma gAttach4_eq_proj {a d p : ℕ} (hp : p ≤ a + 4 * (d + 1))
    (h1 : p ≠ a + (d + 1)) (h2 : p ≠ a + 2 * (d + 1))
    (h3 : p ≠ a + 3 * (d + 1)) (h4 : p ≠ a + 4 * (d + 1)) :
    gAttach4 a d p = gOdd a 0 d (proj4 a d p) + 2 := by
  unfold gAttach4 proj4; dsimp only
  by_cases h0 : p = 0
  · simp [h0, gOdd_zero]
  split_ifs <;> first | rfl | omega

private lemma proj4_le {a d p : ℕ} (hp : p ≤ a + 4 * (d + 1))
    (h1 : p ≠ a + (d + 1)) (h2 : p ≠ a + 2 * (d + 1))
    (h3 : p ≠ a + 3 * (d + 1)) (h4 : p ≠ a + 4 * (d + 1)) :
    proj4 a d p ≤ a + 4 * d := by
  unfold proj4; dsimp only
  by_cases ha : p ≤ a; · rw [if_pos ha]; omega
  rw [if_neg ha]
  by_cases h1' : p ≤ a + (d + 1); · rw [if_pos h1']; omega
  rw [if_neg h1']
  by_cases h2' : p ≤ a + 2 * (d + 1); · rw [if_pos h2']; omega
  rw [if_neg h2']
  by_cases h3' : p ≤ a + 3 * (d + 1); · rw [if_pos h3']; omega
  rw [if_neg h3']; omega

private lemma proj4_inj {a d p₁ p₂ : ℕ}
    (hp₁ : p₁ ≤ a + 4 * (d + 1)) (hp₂ : p₂ ≤ a + 4 * (d + 1))
    (h1a : p₁ ≠ a + (d + 1)) (h2a : p₁ ≠ a + 2 * (d + 1))
    (h3a : p₁ ≠ a + 3 * (d + 1)) (h4a : p₁ ≠ a + 4 * (d + 1))
    (h1b : p₂ ≠ a + (d + 1)) (h2b : p₂ ≠ a + 2 * (d + 1))
    (h3b : p₂ ≠ a + 3 * (d + 1)) (h4b : p₂ ≠ a + 4 * (d + 1))
    (heq : proj4 a d p₁ = proj4 a d p₂) : p₁ = p₂ := by
  unfold proj4 at heq; dsimp only at heq
  split_ifs at heq <;> omega

private lemma gAttach4_extra_vals (a d : ℕ) :
    gAttach4 a d (a + (d + 1)) = a + 4 * (d + 1) - 1 ∧
    gAttach4 a d (a + 2 * (d + 1)) = 1 ∧
    gAttach4 a d (a + 3 * (d + 1)) = a + 4 * (d + 1) ∧
    gAttach4 a d (a + 4 * (d + 1)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gAttach4; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  · unfold gAttach4; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega)]
  · unfold gAttach4; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_neg (by omega)]
  · unfold gAttach4; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

private lemma gAttach4_le {a d q p : ℕ} (hd : 0 + d = 2 * q + 1)
    (hp : p ≤ a + 4 * (d + 1)) :
    gAttach4 a d p ≤ a + 4 * (d + 1) := by
  by_cases h1 : p = a + (d + 1); · rw [h1, (gAttach4_extra_vals a d).1]; omega
  by_cases h2 : p = a + 2 * (d + 1); · rw [h2, (gAttach4_extra_vals a d).2.1]; omega
  by_cases h3 : p = a + 3 * (d + 1); · rw [h3, (gAttach4_extra_vals a d).2.2.1]
  by_cases h4 : p = a + 4 * (d + 1); · rw [h4, (gAttach4_extra_vals a d).2.2.2]; omega
  rw [gAttach4_eq_proj hp h1 h2 h3 h4]
  have hle := gOdd_le hd (by have := proj4_le hp h1 h2 h3 h4; omega)
  omega

private lemma gAttach4_inj {a d q p₁ p₂ : ℕ} (hd : 0 + d = 2 * q + 1)
    (hp₁ : p₁ ≤ a + 4 * (d + 1)) (hp₂ : p₂ ≤ a + 4 * (d + 1))
    (heq : gAttach4 a d p₁ = gAttach4 a d p₂) : p₁ = p₂ := by
  have hev := gAttach4_extra_vals a d
  have hrange : ∀ p ≤ a + 4 * (d + 1),
      p ≠ a + (d + 1) → p ≠ a + 2 * (d + 1) → p ≠ a + 3 * (d + 1) → p ≠ a + 4 * (d + 1) →
      2 ≤ gAttach4 a d p ∧ gAttach4 a d p ≤ a + 4 * d + 2 := by
    intro p hp h1 h2 h3 h4
    rw [gAttach4_eq_proj hp h1 h2 h3 h4]
    have hle := gOdd_le hd (by have := proj4_le hp h1 h2 h3 h4; omega)
    omega
  by_cases h1a : p₁ = a + (d + 1)
  · rw [h1a, hev.1] at heq
    by_cases h1b : p₂ = a + (d + 1); · omega
    by_cases h2b : p₂ = a + 2 * (d + 1); · rw [h2b, hev.2.1] at heq; omega
    by_cases h3b : p₂ = a + 3 * (d + 1); · rw [h3b, hev.2.2.1] at heq; omega
    by_cases h4b : p₂ = a + 4 * (d + 1); · rw [h4b, hev.2.2.2] at heq; omega
    have hr := hrange p₂ hp₂ h1b h2b h3b h4b; omega
  by_cases h2a : p₁ = a + 2 * (d + 1)
  · rw [h2a, hev.2.1] at heq
    by_cases h1b : p₂ = a + (d + 1); · rw [h1b, hev.1] at heq; omega
    by_cases h2b : p₂ = a + 2 * (d + 1); · omega
    by_cases h3b : p₂ = a + 3 * (d + 1); · rw [h3b, hev.2.2.1] at heq; omega
    by_cases h4b : p₂ = a + 4 * (d + 1); · rw [h4b, hev.2.2.2] at heq; omega
    have hr := hrange p₂ hp₂ h1b h2b h3b h4b; omega
  by_cases h3a : p₁ = a + 3 * (d + 1)
  · rw [h3a, hev.2.2.1] at heq
    by_cases h1b : p₂ = a + (d + 1); · rw [h1b, hev.1] at heq; omega
    by_cases h2b : p₂ = a + 2 * (d + 1); · rw [h2b, hev.2.1] at heq; omega
    by_cases h3b : p₂ = a + 3 * (d + 1); · omega
    by_cases h4b : p₂ = a + 4 * (d + 1); · rw [h4b, hev.2.2.2] at heq; omega
    have hr := hrange p₂ hp₂ h1b h2b h3b h4b; omega
  by_cases h4a : p₁ = a + 4 * (d + 1)
  · rw [h4a, hev.2.2.2] at heq
    by_cases h1b : p₂ = a + (d + 1); · rw [h1b, hev.1] at heq; omega
    by_cases h2b : p₂ = a + 2 * (d + 1); · rw [h2b, hev.2.1] at heq; omega
    by_cases h3b : p₂ = a + 3 * (d + 1); · rw [h3b, hev.2.2.1] at heq; omega
    by_cases h4b : p₂ = a + 4 * (d + 1); · omega
    have hr := hrange p₂ hp₂ h1b h2b h3b h4b; omega
  have hr₁ := hrange p₁ hp₁ h1a h2a h3a h4a
  by_cases h1b : p₂ = a + (d + 1); · rw [h1b, hev.1] at heq; omega
  by_cases h2b : p₂ = a + 2 * (d + 1); · rw [h2b, hev.2.1] at heq; omega
  by_cases h3b : p₂ = a + 3 * (d + 1); · rw [h3b, hev.2.2.1] at heq; omega
  by_cases h4b : p₂ = a + 4 * (d + 1); · rw [h4b, hev.2.2.2] at heq; omega
  rw [gAttach4_eq_proj hp₁ h1a h2a h3a h4a, gAttach4_eq_proj hp₂ h1b h2b h3b h4b] at heq
  have hpj := gOdd_inj hd
    (by have := proj4_le hp₁ h1a h2a h3a h4a; omega)
    (by have := proj4_le hp₂ h1b h2b h3b h4b; omega) (by omega)
  exact proj4_inj hp₁ hp₂ h1a h2a h3a h4a h1b h2b h3b h4b hpj

private lemma lift4_props {a d u : ℕ} (hu : u ≤ a + 4 * d) :
    lift4 a d u ≤ a + 4 * (d + 1) ∧
    lift4 a d u ≠ a + (d + 1) ∧
    lift4 a d u ≠ a + 2 * (d + 1) ∧
    lift4 a d u ≠ a + 3 * (d + 1) ∧
    lift4 a d u ≠ a + 4 * (d + 1) ∧
    proj4 a d (lift4 a d u) = u := by
  unfold lift4 proj4; dsimp only
  split_ifs <;> omega

private lemma lift4_edge {a d x y : ℕ}
    (hxy : SpiderEdge a 0 d x y) :
    SpiderEdge a 0 (d + 1) (lift4 a d x) (lift4 a d y) := by
  unfold SpiderEdge at hxy ⊢
  rcases hxy with ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · left; unfold lift4; split_ifs <;> omega
  · right; left; unfold lift4; split_ifs <;> omega
  · right; right; left; unfold lift4; split_ifs <;> omega
  · right; right; right; unfold lift4; split_ifs <;> omega

private lemma gAttach4_cover {a d q e : ℕ} (hd : 0 + d = 2 * q + 1)
    (he1 : 1 ≤ e) (he2 : e ≤ a + 4 * (d + 1)) :
    ∃ x y, x ≤ a + 4 * (d + 1) ∧ y ≤ a + 4 * (d + 1) ∧
      SpiderEdge a 0 (d + 1) x y ∧ Nat.dist (gAttach4 a d x) (gAttach4 a d y) = e := by
  by_cases hbase : e ≤ a + 4 * d
  · obtain ⟨x, y, hx, hy, hedge, hdist⟩ := gOdd_cover hd he1 (by omega)
    obtain ⟨lx_le, lx1, lx2, lx3, lx4, lx_p⟩ := lift4_props (a := a) (d := d) (by omega : x ≤ a + 4 * d)
    obtain ⟨ly_le, ly1, ly2, ly3, ly4, ly_p⟩ := lift4_props (a := a) (d := d) (by omega : y ≤ a + 4 * d)
    refine ⟨lift4 a d x, lift4 a d y, lx_le, ly_le, lift4_edge hedge, ?_⟩
    rw [gAttach4_eq_proj lx_le lx1 lx2 lx3 lx4, gAttach4_eq_proj ly_le ly1 ly2 ly3 ly4, lx_p, ly_p]
    unfold Nat.dist at hdist ⊢; omega
  · have hev := gAttach4_extra_vals a d
    have h0 : gAttach4 a d 0 = 2 := by simp [gAttach4]
    by_cases heA : e = a + 4 * d + 1
    · refine ⟨0, a + (d + 1), by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      rw [h0, hev.1]; unfold Nat.dist; omega
    by_cases heB : e = a + 4 * d + 2
    · refine ⟨a + (d + 1), a + 2 * (d + 1), by omega, by omega,
        Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
      rw [hev.1, hev.2.1]; unfold Nat.dist; omega
    by_cases heC : e = a + 4 * d + 3
    · refine ⟨a + 2 * (d + 1), a + 3 * (d + 1), by omega, by omega,
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [hev.2.1, hev.2.2.1]; unfold Nat.dist; omega
    · refine ⟨a + 3 * (d + 1), a + 4 * (d + 1), by omega, by omega,
        Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [hev.2.2.1, hev.2.2.2]; unfold Nat.dist; omega

/-
### Part 4: Unified exact graceful labeling for all `S(1^a, 3^c, 4^d)`
-/

private theorem spider_graceful_exists (a c d : ℕ) :
    ∃ f : ℕ → ℕ,
      (∀ p ≤ a + 3 * c + 4 * d, f p ≤ a + 3 * c + 4 * d) ∧
      (∀ p₁ ≤ a + 3 * c + 4 * d, ∀ p₂ ≤ a + 3 * c + 4 * d, f p₁ = f p₂ → p₁ = p₂) ∧
      (∀ e, 1 ≤ e → e ≤ a + 3 * c + 4 * d →
        ∃ x y, x ≤ a + 3 * c + 4 * d ∧ y ≤ a + 3 * c + 4 * d ∧
          SpiderEdge a c d x y ∧ Nat.dist (f x) (f y) = e) := by
  by_cases hzero : c + d = 0
  · have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    subst hc; subst hd
    refine ⟨id, fun p hp => hp, fun _ _ _ _ h => h, fun e he1 he2 => ?_⟩
    refine ⟨0, e, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
    unfold Nat.dist; simp
  rcases Nat.even_or_odd' (c + d) with ⟨q, hcd | hcd⟩
  · by_cases hc : 1 ≤ c
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hodd : c' + d = 2 * (q - 1) + 1 := by omega
      exact ⟨gAttach3 a c' d,
        fun p hp => gAttach3_le hodd hp,
        fun p₁ hp₁ p₂ hp₂ h => gAttach3_inj hodd hp₁ hp₂ h,
        fun e he1 he2 => gAttach3_cover hodd he1 he2⟩
    · have hc0 : c = 0 := by omega
      subst hc0
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hodd : 0 + d' = 2 * (q - 1) + 1 := by omega
      refine ⟨gAttach4 a d',
        fun p hp => by simpa using gAttach4_le hodd (by omega),
        fun p₁ hp₁ p₂ hp₂ h => gAttach4_inj hodd (by omega) (by omega) h,
        fun e he1 he2 => ?_⟩
      obtain ⟨x, y, hx, hy, hedge, hdist⟩ := gAttach4_cover hodd he1 (by omega)
      exact ⟨x, y, by omega, by omega, hedge, hdist⟩
  · exact ⟨gOdd a c d,
      fun p hp => gOdd_le hcd hp,
      fun p₁ hp₁ p₂ hp₂ h => gOdd_inj hcd hp₁ hp₂ h,
      fun e he1 he2 => gOdd_cover hcd he1 he2⟩

private lemma card_eq_of_bij_le {V : Type} [Fintype V] (m : ℕ) (φ : V → ℕ)
    (hinj : Function.Injective φ) (hle : ∀ v, φ v ≤ m) (hsurj : ∀ p ≤ m, ∃ v, φ v = p) :
    Fintype.card V = m + 1 := by
  let e : V ≃ Fin (m + 1) := Equiv.ofBijective (fun v => ⟨φ v, Nat.lt_succ_of_le (hle v)⟩)
    ⟨fun v₁ v₂ h => hinj (congrArg Fin.val h),
     fun ⟨p, hp⟩ => by
       obtain ⟨v, hv⟩ := hsurj p (Nat.lt_succ_iff.mp hp)
       exact ⟨v, Fin.ext hv⟩⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

end GracefulSpiderR6

theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R6.H1 := by
  intro V _ _ T _ K htree hspider _ _ hK1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rcases hspider with ⟨a, b, c, d, φ, hb0, hφ_inj, hφ_le, hφ_surj, hAdj⟩
  subst hb0
  have hle' : ∀ v, φ v ≤ a + 3 * c + 4 * d := fun v => by simpa using hφ_le v
  have hsurj' : ∀ p ≤ a + 3 * c + 4 * d, ∃ v, φ v = p := fun p hp => hφ_surj p (by omega)
  have hcardV : Fintype.card V = a + 3 * c + 4 * d + 1 :=
    GracefulSpiderR6.card_eq_of_bij_le (a + 3 * c + 4 * d) φ hφ_inj hle' hsurj'
  have hcardE : T.edgeFinset.card = a + 3 * c + 4 * d := by
    have htree_card := htree.card_edgeFinset
    omega
  obtain ⟨f, hf_le, hf_inj, hf_cov⟩ := GracefulSpiderR6.spider_graceful_exists a c d
  refine ⟨fun v => f (φ v), ?_, ?_, ?_⟩
  · intro v₁ v₂ heq
    exact hφ_inj (hf_inj (φ v₁) (hle' v₁) (φ v₂) (hle' v₂) heq)
  · intro v
    dsimp only
    have h1 := hf_le (φ v) (hle' v)
    omega
  · intro e he
    rw [Finset.mem_Icc] at he
    obtain ⟨x, y, hx, hy, hedge, hdist⟩ := hf_cov e he.1 (by omega)
    obtain ⟨vx, hvx⟩ := hsurj' x hx
    obtain ⟨vy, hvy⟩ := hsurj' y hy
    refine ⟨vx, vy, ?_, ?_⟩
    · rw [hAdj]
      left
      rw [hvx, hvy]
      simpa [GracefulSpiderR6.SpiderEdge] using hedge
    · dsimp only
      rw [hvx, hvy]
      exact hdist
