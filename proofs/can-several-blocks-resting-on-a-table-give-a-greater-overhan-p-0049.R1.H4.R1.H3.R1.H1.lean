import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H3_R1

-- Step can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1.H3.R1.H1:
-- hypothesis H1 of reduction can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1.H3.R1
-- Credit: @bdolan02
-- Prior art & attribution:
--   Parabolic r-slab / d-stack construction: Mike Paterson and Uri Zwick, "Overhang"
--   (doi:10.4169/193009709X469797 / Amer. Math. Monthly 116(1), 2009).
--   Reduction R1.H4.R1.H3.R1: @jobiweiss (PR #397808).

namespace ParabolicHarmonicSingleBase

open Finset
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

/-! ### Generic finite-index balanced stack & transport to `Stack N` -/

structure GenStack (ι : Type) [Fintype ι] where
  x : ι → ℝ
  layer : ι → ℕ
  F : ι → Option ι → ℝ
  p : ι → Option ι → ℝ

def GenBalanced {ι : Type} [Fintype ι] (g : GenStack ι) : Prop :=
  (∀ i, 1 ≤ g.layer i ∧ g.layer i ≤ Fintype.card ι) ∧
  (∀ i j, i ≠ j → g.layer i = g.layer j → (1 : ℝ) ≤ |g.x i - g.x j|) ∧
  (∀ i j, 0 ≤ g.F i j) ∧
  (∀ i j, g.F i j ≠ 0 →
    g.layer i = (match j with | none => 0 | some k => g.layer k) + 1 ∧
    g.p i j ∈ Set.Icc (g.x i - 1 / 2) (g.x i + 1 / 2) ∧
    g.p i j ∈ (match j with
      | none => Set.Iic (0 : ℝ)
      | some k => Set.Icc (g.x k - 1 / 2) (g.x k + 1 / 2))) ∧
  (∀ i, ∑ j : Option ι, g.F i j = 1 + ∑ k : ι, g.F k (some i)) ∧
  (∀ i, ∑ j : Option ι, g.F i j * g.p i j = g.x i + ∑ k : ι, g.F k (some i) * g.p k (some i))

def GenSingleBase {ι : Type} [Fintype ι] (g : GenStack ι) : Prop :=
  ∃! i : ι, g.layer i = 1

lemma gen_table_sum {ι : Type} [Fintype ι] (g : GenStack ι) (hg : GenBalanced g) :
    ∑ i : ι, g.F i none = (Fintype.card ι : ℝ) := by
  have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => hg.2.2.2.2.1 i)
  simp_rw [Fintype.sum_option, Finset.sum_add_distrib] at htot
  rw [Finset.sum_comm (f := fun i k => g.F k (some i))] at htot
  simpa using htot

lemma gen_to_stack {ι : Type} [Fintype ι] {N : ℕ} (hN : 0 < N) (e : Fin N ≃ ι)
    (g : GenStack ι) (hg : GenBalanced g) (hsb : GenSingleBase g)
    (i₀ : ι) (R : ℝ) (hR : R ≤ g.x i₀ + 1 / 2) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ R ≤ overhang hN t := by
  have hcard : Fintype.card ι = N := by
    rw [← Fintype.card_fin N]
    exact Fintype.card_congr e.symm
  let t : Stack N := { x := fun a => g.x (e a), layer := fun a => g.layer (e a) }
  let eOpt : Option (Fin N) ≃ Option ι := Equiv.optionCongr e
  let F' : Fin N → Option (Fin N) → ℝ := fun a b => g.F (e a) (eOpt b)
  let p' : Fin N → Option (Fin N) → ℝ := fun a b => g.p (e a) (eOpt b)
  refine ⟨t, ⟨⟨fun a => ?_, fun a b hab hlay => ?_⟩, F', p', ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [t, hcard] using hg.1 (e a)
  · exact hg.2.1 (e a) (e b) (fun h => hab (e.injective h)) hlay
  · intro a b; exact hg.2.2.1 (e a) (eOpt b)
  · intro a b hne
    have h := hg.2.2.2.1 (e a) (eOpt b) hne
    cases b with
    | none => simpa [t, p', eOpt, supportLayer, supportInterval] using h
    | some c => simpa [t, p', eOpt, supportLayer, supportInterval] using h
  · intro a
    have h := hg.2.2.2.2.1 (e a)
    have h1 : ∑ b : Option (Fin N), F' a b = ∑ j : Option ι, g.F (e a) j :=
      Equiv.sum_comp eOpt (fun j => g.F (e a) j)
    have h2 : ∑ k : Fin N, F' k (some a) = ∑ k : ι, g.F k (some (e a)) :=
      Equiv.sum_comp e (fun k => g.F k (some (e a)))
    rw [h1, h2]; exact h
  · intro a
    have h := hg.2.2.2.2.2 (e a)
    have h1 : ∑ b : Option (Fin N), F' a b * p' a b = ∑ j : Option ι, g.F (e a) j * g.p (e a) j :=
      Equiv.sum_comp eOpt (fun j => g.F (e a) j * g.p (e a) j)
    have h2 : ∑ k : Fin N, F' k (some a) * p' k (some a) =
        ∑ k : ι, g.F k (some (e a)) * g.p k (some (e a)) :=
      Equiv.sum_comp e (fun k => g.F k (some (e a)) * g.p k (some (e a)))
    rw [h1, h2]; exact h
  · rcases hsb with ⟨b, hb, huniq⟩
    refine ⟨e.symm b, by simpa [t] using hb, fun a ha => ?_⟩
    exact e.injective (by simpa using huniq (e a) ha)
  · refine hR.trans ?_
    have hle := Finset.le_sup' (f := fun a : Fin N => t.x a + 1 / 2)
      (Finset.mem_univ (e.symm i₀))
    simpa [t, overhang] using hle

/-! ### Harmonic under-stacking step: `Option ι` adds one base block at layer 1 -/

noncomputable def harmonicStep {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : GenStack ι) : GenStack (Option ι) :=
  let k : ℝ := Fintype.card ι
  let δ : ℝ := (1 / 2 : ℝ) / (k + 1)
  { x := fun a => match a with
      | none => -k / (2 * (k + 1))
      | some i => g.x i + δ
    layer := fun a => match a with
      | none => 1
      | some i => g.layer i + 1
    F := fun a b => match a, b with
      | none, none => k + 1
      | none, some _ => 0
      | some _, none => 0
      | some i, some none => g.F i none
      | some i, some (some j) => g.F i (some j)
    p := fun a b => match a, b with
      | none, none => 0
      | none, some _ => 0
      | some _, none => 0
      | some i, some none => g.p i none + δ
      | some i, some (some j) => g.p i (some j) + δ }

lemma harmonicStep_balanced {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : GenStack ι) (hg : GenBalanced g)
    (hbase0 : ∀ i : ι, g.F i none ≠ 0 → g.p i none = 0) :
    GenBalanced (harmonicStep g) ∧ GenSingleBase (harmonicStep g) ∧
    (∀ a : Option ι, (harmonicStep g).F a none ≠ 0 → (harmonicStep g).p a none = 0) := by
  set k : ℝ := (Fintype.card ι : ℝ)
  set δ : ℝ := (1 / 2 : ℝ) / (k + 1)
  have hk_nn : 0 ≤ k := Nat.cast_nonneg _
  have hk1_pos : 0 < k + 1 := by linarith
  have hδ_pos : 0 < δ := by positivity
  have htable : ∑ i : ι, g.F i none = k := gen_table_sum g hg
  have hmom0 : ∑ i : ι, g.F i none * (g.p i none + δ) = k * δ := by
    have hterm : ∀ i : ι, g.F i none * (g.p i none + δ) = g.F i none * δ := by
      intro i
      by_cases h0 : g.F i none = 0
      · simp [h0]
      · rw [hbase0 i h0, zero_add]
    simp_rw [hterm, ← Finset.sum_mul, htable]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- layer bounds
    intro a
    cases a with
    | none =>
      simp only [harmonicStep, Fintype.card_option]
      omega
    | some i =>
      have hi := hg.1 i
      simp only [harmonicStep, Fintype.card_option]
      omega
  · -- same-layer separation
    intro a b hab hlay
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some j =>
        have hj := (hg.1 j).1
        simp only [harmonicStep] at hlay
        omega
    | some i =>
      cases b with
      | none =>
        have hi := (hg.1 i).1
        simp only [harmonicStep] at hlay
        omega
      | some j =>
        simp only [harmonicStep] at hlay ⊢
        have hij : i ≠ j := fun h => hab (congrArg some h)
        have hsep := hg.2.1 i j hij (by omega)
        simpa [add_sub_add_right_eq_sub] using hsep
  · -- nonnegative forces
    intro a b
    cases a with
    | none =>
      cases b with
      | none => simp only [harmonicStep]; linarith
      | some _ => simp [harmonicStep]
    | some i =>
      cases b with
      | none => simp [harmonicStep]
      | some c =>
        cases c with
        | none => exact hg.2.2.1 i none
        | some j => exact hg.2.2.1 i (some j)
  · -- contact geometry
    intro a b hne
    cases a with
    | none =>
      cases b with
      | none =>
        simp only [harmonicStep, Set.mem_Icc, Set.mem_Iic]
        refine ⟨trivial, ⟨?_, ?_⟩, le_refl 0⟩
        · have : -k / (2 * (k + 1)) - 1 / 2 ≤ 0 := by
            have h1 : -k / (2 * (k + 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            linarith
          exact this
        · have : -k / (2 * (k + 1)) + 1 / 2 = δ := by
            dsimp [δ]; field_simp; ring
          linarith
      | some _ => exact absurd rfl hne
    | some i =>
      cases b with
      | none => exact absurd rfl hne
      | some c =>
        cases c with
        | none =>
          have h := hg.2.2.2.1 i none hne
          have hp0 : g.p i none = 0 := hbase0 i hne
          simp only [harmonicStep, Set.mem_Icc] at h ⊢
          refine ⟨by omega, ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩, ?_, ?_⟩
          · rw [hp0, zero_add]
            have h1 : -k / (2 * (k + 1)) - 1 / 2 ≤ 0 := by
              have : -k / (2 * (k + 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              linarith
            linarith
          · rw [hp0, zero_add]
            have h2 : -k / (2 * (k + 1)) + 1 / 2 = δ := by
              dsimp [δ]; field_simp; ring
            linarith
        | some j =>
          have h := hg.2.2.2.1 i (some j) hne
          simp only [harmonicStep, Set.mem_Icc] at h ⊢
          exact ⟨by omega, ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
            ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩⟩
  · -- force balance
    intro a
    cases a with
    | none =>
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      simp only [harmonicStep, Finset.sum_const_zero, add_zero, zero_add]
      rw [htable]; ring
    | some i =>
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      simp only [harmonicStep, zero_add]
      have h := hg.2.2.2.2.1 i
      rw [Fintype.sum_option] at h
      exact h
  · -- moment balance
    intro a
    cases a with
    | none =>
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      simp only [harmonicStep, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [hmom0]
      dsimp [δ]; field_simp; ring
    | some i =>
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      simp only [harmonicStep, zero_mul, zero_add]
      have hF := hg.2.2.2.2.1 i
      rw [Fintype.sum_option] at hF
      have hM := hg.2.2.2.2.2 i
      rw [Fintype.sum_option] at hM
      have hFδ : (g.F i none + ∑ j : ι, g.F i (some j)) * δ =
          (1 + ∑ k : ι, g.F k (some i)) * δ := congrArg (· * δ) hF
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      linarith
  · -- single base
    refine ⟨none, rfl, fun a ha => ?_⟩
    cases a with
    | none => rfl
    | some i =>
      have hi := (hg.1 i).1
      simp only [harmonicStep] at ha
      omega
  · -- base contact at 0
    intro a hne
    cases a with
    | none => rfl
    | some _ => exact absurd rfl hne

/-! ### Exact Paterson-Zwick parabolic `(d + 1)`-stack -/

/-- Index type for the parabolic `(d + 1)`-stack:
`base` (layer 1), `wide k t j` (`k < d`, `t ≤ k` from top down, `j < k + 2`),
and `mid k t j` (`k < d`, `t < k` from top down, `j < k + 1`). -/
inductive ParIdx (d : ℕ) where
  | base : ParIdx d
  | wide (k : Fin d) (t : Fin (k.1 + 1)) (j : Fin (k.1 + 2)) : ParIdx d
  | mid  (k : Fin d) (t : Fin k.1)       (j : Fin (k.1 + 1)) : ParIdx d
deriving DecidableEq

/-- Equivalence between `ParIdx d` and an explicit sum/sigma type for `Fintype` and `card`. -/
def parIdxEquiv (d : ℕ) :
    ParIdx d ≃
      Unit ⊕ ((k : Fin d) × (Fin (k.1 + 1) × Fin (k.1 + 2) ⊕ Fin k.1 × Fin (k.1 + 1))) where
  toFun
    | .base => Sum.inl ()
    | .wide k t j => Sum.inr ⟨k, Sum.inl (t, j)⟩
    | .mid k t j => Sum.inr ⟨k, Sum.inr (t, j)⟩
  invFun
    | Sum.inl () => .base
    | Sum.inr ⟨k, Sum.inl (t, j)⟩ => .wide k t j
    | Sum.inr ⟨k, Sum.inr (t, j)⟩ => .mid k t j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨k, ⟨t, j⟩ | ⟨t, j⟩⟩ <;> rfl

instance instFintypeParIdx (d : ℕ) : Fintype (ParIdx d) :=
  Fintype.ofEquiv _ (parIdxEquiv d).symm

lemma card_parIdx_mul_three (d : ℕ) :
    3 * Fintype.card (ParIdx d) = 3 + d * (d + 1) * (2 * d + 1) := by
  have hcard : Fintype.card (ParIdx d) = 1 + ∑ k ∈ Finset.range d, 2 * (k + 1) ^ 2 := by
    rw [Fintype.card_congr (parIdxEquiv d), Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      Fintype.card (Fin (k + 1) × Fin (k + 2) ⊕ Fin k × Fin (k + 1))) d]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard]
  clear hcard
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [ih, show 3 * (2 * (n + 1) ^ 2) + n * (n + 1) * (2 * n + 1) =
      (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) by ring]

lemma one_add_sq_le_card_parIdx (d : ℕ) : 1 + d ^ 2 ≤ Fintype.card (ParIdx d) := by
  have h := card_parIdx_mul_three d
  nlinarith

/-- Uniform top load `B` on slab `k` (`r = k + 2`) when `rem` slabs sit above it. -/
noncomputable def topLoad : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 =>
      2 * ((k : ℝ) + 2) + ((k : ℝ) + 3) / ((k : ℝ) + 2) * topLoad (k + 1) n

lemma topLoad_nonneg (k n : ℕ) : 0 ≤ topLoad k n := by
  induction n generalizing k with
  | zero => simp [topLoad]
  | succ n ih =>
    simp only [topLoad]
    have h := ih (k + 1)
    positivity

/-- Top load on slab `k : Fin d` inside the `(d + 1)`-stack. -/
noncomputable def slabB (d : ℕ) (k : ℕ) : ℝ :=
  topLoad k (d - 1 - k)

/-- Edge force `A_r` (`r = k + 2`) output by the bottom row of slab `k`. -/
noncomputable def slabA (d : ℕ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) + ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) * slabB d k

lemma slabB_nonneg (d k : ℕ) : 0 ≤ slabB d k := topLoad_nonneg _ _

lemma slabA_pos (d k : ℕ) : 0 < slabA d k := by
  unfold slabA
  have hB := slabB_nonneg d k
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) * slabB d k := by positivity
  linarith

lemma slabB_eq_two_slabA {d k : ℕ} (hk : k + 1 < d) :
    slabB d k = 2 * slabA d (k + 1) := by
  unfold slabA slabB
  have hsub : d - 1 - k = (d - 1 - (k + 1)) + 1 := by omega
  rw [hsub, topLoad]
  push_cast
  have hne : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Flow 1 weight on row `t` (`0 ≤ t ≤ k`) of slab `k` (`k ≥ 1`, `r = k + 2`). -/
noncomputable def W1 (k t j : ℕ) : ℝ :=
  if j = 0 ∨ j = k + 1 then
    1 + (3 / 2 : ℝ) * t - (t : ℝ) ^ 2 / (2 * (k : ℝ))
  else
    1 + 2 * (t : ℝ) + (t : ℝ) ^ 2 / (k : ℝ) ^ 2

/-- Flow 2 weight on row `t` (`0 ≤ t ≤ k`) of slab `k` (`k ≥ 1`, `r = k + 2`). -/
noncomputable def W2 (k t j : ℕ) : ℝ :=
  if j = 0 ∨ j = k + 1 then
    1 - (t : ℝ) / (2 * ((k : ℝ) + 1))
  else
    1 + (t : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))

/-- Combined weight `W1 + B * W2` on row `t` of slab `k`. -/
noncomputable def Wtot (d k t j : ℕ) : ℝ :=
  W1 k t j + slabB d k * W2 k t j

/-- Combined parabolic shift parameter `c_t = c1(t) + B * c2(t)`. -/
noncomputable def cTot (d k t : ℕ) : ℝ :=
  (2 * (t : ℝ) + 1) / (k : ℝ) ^ 2 + slabB d k / ((k : ℝ) * ((k : ℝ) + 1))

/-- Parabolic transfer force `s_j = c_t * j * (k + 1 - j)`. -/
noncomputable def sForce (d k t j : ℕ) : ℝ :=
  cTot d k t * (j : ℝ) * ((k : ℝ) + 1 - (j : ℝ))

lemma sForce_zero (d k t : ℕ) : sForce d k t 0 = 0 := by simp [sForce]

lemma sForce_top (d k t : ℕ) : sForce d k t (k + 1) = 0 := by
  simp [sForce]

lemma sForce_nonneg (d k t j : ℕ) (hj : j ≤ k + 1) : 0 ≤ sForce d k t j := by
  unfold sForce cTot
  have hB := slabB_nonneg d k
  have hc : 0 ≤ (2 * (t : ℝ) + 1) / (k : ℝ) ^ 2 + slabB d k / ((k : ℝ) * ((k : ℝ) + 1)) := by
    positivity
  have hjk : (0 : ℝ) ≤ (k : ℝ) + 1 - (j : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hj
    linarith
  exact mul_nonneg (mul_nonneg hc (Nat.cast_nonneg j)) hjk

/-- Leftward split of `Wtot` from `wide k t j` to `mid k t (j - 1)`. -/
noncomputable def Lsplit (d k t j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = k + 1 then Wtot d k t j else Wtot d k t j / 2

/-- Rightward split of `Wtot` from `wide k t j` to `mid k t j`. -/
noncomputable def Rsplit (d k t j : ℕ) : ℝ :=
  if j = k + 1 then 0 else if j = 0 then Wtot d k t j else Wtot d k t j / 2

/-- Residual direct-center force from `mid k t j` to `wide k (t + 1) j`. -/
noncomputable def Amid (d k t j : ℕ) : ℝ :=
  Rsplit d k t j + (1 - sForce d k t j - sForce d k t (j + 1)) / 2

/-- Residual direct-center force from `mid k t j` to `wide k (t + 1) (j + 1)`. -/
noncomputable def Bmid (d k t j : ℕ) : ℝ :=
  Lsplit d k t (j + 1) + (1 - sForce d k t j - sForce d k t (j + 1)) / 2

/-- Key quadratic bound: `2 * (j*(k+1-j) + (j+1)*(k-j)) ≤ (k+2)*k`. -/
lemma quad_pair_le (k j : ℝ) :
    2 * (j * (k + 1 - j) + (j + 1) * (k - j)) ≤ (k + 2) * k := by
  nlinarith [sq_nonneg (k - 2 * j)]

lemma W1_ge_of_lt {k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) :
    (if j = 0 ∨ j = k + 1 then (1 : ℝ) + t else 1 + 2 * (t : ℝ)) ≤ W1 k t j := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht_le : (t : ℝ) ≤ k := by exact_mod_cast ht.le
  unfold W1
  split_ifs
  · have hdiv : (t : ℝ) ^ 2 / (2 * (k : ℝ)) ≤ (t : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    linarith
  · have : 0 ≤ (t : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
    linarith

lemma W2_ge_of_lt {k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) :
    (if j = 0 ∨ j = k + 1 then (1 / 2 : ℝ) else 1) ≤ W2 k t j := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht_le : (t : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show t ≤ k + 1 by omega)
  unfold W2
  split_ifs
  · have hdiv : (t : ℝ) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · have : 0 ≤ (t : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by positivity
    linarith

lemma Wtot_nonneg {d k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) : 0 ≤ Wtot d k t j := by
  unfold Wtot
  have h1 := W1_ge_of_lt (j := j) hk ht
  have h2 := W2_ge_of_lt (j := j) hk ht
  have hB := slabB_nonneg d k
  have h1' : (0 : ℝ) ≤ W1 k t j := by
    split_ifs at h1 <;> linarith [Nat.cast_nonneg (α := ℝ) t]
  have h2' : (0 : ℝ) ≤ W2 k t j := by
    split_ifs at h2 <;> linarith
  nlinarith

lemma Lsplit_nonneg {d k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) : 0 ≤ Lsplit d k t j := by
  unfold Lsplit
  have hW := Wtot_nonneg (d := d) (j := j) hk ht
  split_ifs <;> linarith

lemma Rsplit_nonneg {d k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) : 0 ≤ Rsplit d k t j := by
  unfold Rsplit
  have hW := Wtot_nonneg (d := d) (j := j) hk ht
  split_ifs <;> linarith

lemma Lsplit_add_Rsplit (d k t j : ℕ) :
    Lsplit d k t j + Rsplit d k t j = Wtot d k t j := by
  unfold Lsplit Rsplit
  by_cases h0 : j = 0
  · subst h0; simp
  · by_cases h1 : j = k + 1
    · subst h1; simp
    · simp [h0, h1]

lemma sForce_pair_bound (d k t j : ℕ) (hk : 1 ≤ k) (ht : t < k) :
    sForce d k t j + sForce d k t (j + 1) ≤
      (2 * (t : ℝ) + 1) * ((k : ℝ) + 2) / (2 * (k : ℝ)) +
      slabB d k * (((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hB := slabB_nonneg d k
  have hq := quad_pair_le (k : ℝ) (j : ℝ)
  have hc_nn : 0 ≤ cTot d k t := by
    unfold cTot; positivity
  have hsum : sForce d k t j + sForce d k t (j + 1) =
      cTot d k t * ((j : ℝ) * ((k : ℝ) + 1 - (j : ℝ)) +
        ((j : ℝ) + 1) * ((k : ℝ) - (j : ℝ))) := by
    unfold sForce; push_cast; ring
  rw [hsum]
  have h1 : cTot d k t * ((j : ℝ) * ((k : ℝ) + 1 - (j : ℝ)) +
      ((j : ℝ) + 1) * ((k : ℝ) - (j : ℝ))) ≤
      cTot d k t * (((k : ℝ) + 2) * (k : ℝ) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hc_nn
    linarith
  refine h1.trans_eq ?_
  unfold cTot
  field_simp

lemma flow1_gap {k t : ℕ} (hk : 1 ≤ k) (ht : t < k) :
    (2 * (t : ℝ) + 1) * ((k : ℝ) + 2) / (2 * (k : ℝ)) < 2 * (t : ℝ) + 2 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ (by positivity)]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have ht0 : t = 0 := by omega
    subst ht0; norm_num
  · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith

lemma flow2_gap {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) < 1 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one (by positivity)]
  linarith

lemma Amid_pos {d k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) (hj : j ≤ k) :
    0 < Amid d k t j := by
  unfold Amid
  have hB := slabB_nonneg d k
  have hR : (2 * (t : ℝ) + 1) / 2 + slabB d k / 2 ≤ Rsplit d k t j := by
    unfold Rsplit Wtot
    have hne : j ≠ k + 1 := by omega
    rw [if_neg hne]
    by_cases h0 : j = 0
    · rw [if_pos h0, h0]
      have h1 := W1_ge_of_lt (j := 0) hk ht
      have h2 := W2_ge_of_lt (j := 0) hk ht
      simp only [true_or, ↓reduceIte] at h1 h2
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    · rw [if_neg h0]
      have h1 := W1_ge_of_lt (j := j) hk ht
      have h2 := W2_ge_of_lt (j := j) hk ht
      simp only [h0, hne, or_self, ↓reduceIte] at h1 h2
      nlinarith
  have hs := sForce_pair_bound d k t j hk ht
  have hf1 := flow1_gap hk ht
  have hf2 := flow2_gap hk
  nlinarith

lemma Bmid_pos {d k t j : ℕ} (hk : 1 ≤ k) (ht : t < k) (hj : j ≤ k) :
    0 < Bmid d k t j := by
  unfold Bmid
  have hB := slabB_nonneg d k
  have hL : (2 * (t : ℝ) + 1) / 2 + slabB d k / 2 ≤ Lsplit d k t (j + 1) := by
    unfold Lsplit Wtot
    have hne0 : j + 1 ≠ 0 := by omega
    rw [if_neg hne0]
    by_cases htop : j + 1 = k + 1
    · rw [if_pos htop, htop]
      have h1 := W1_ge_of_lt (j := k + 1) hk ht
      have h2 := W2_ge_of_lt (j := k + 1) hk ht
      simp only [or_true, ↓reduceIte] at h1 h2
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    · rw [if_neg htop]
      have h1 := W1_ge_of_lt (j := j + 1) hk ht
      have h2 := W2_ge_of_lt (j := j + 1) hk ht
      simp only [hne0, htop, or_self, ↓reduceIte] at h1 h2
      nlinarith
  have hs := sForce_pair_bound d k t j hk ht
  have hf1 := flow1_gap hk ht
  have hf2 := flow2_gap hk
  nlinarith

/-- Step identity for `Wtot`: the incoming weight on `wide k (t + 1) j` plus own weight `1`
equals `Wtot d k (t + 1) j`. -/
lemma Wtot_step_zero {d k t : ℕ} (hk : 1 ≤ k) :
    1 + (Amid d k t 0 + sForce d k t 0) = Wtot d k (t + 1) 0 := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Amid, Rsplit, zero_add, if_neg (show (0 : ℕ) ≠ k + 1 by omega),
    Wtot, W1, W2, sForce, cTot]
  simp only [true_or, ↓reduceIte]
  push_cast
  field_simp
  ring

lemma Wtot_step_top {d k t : ℕ} (hk : 1 ≤ k) :
    1 + (Bmid d k t k + sForce d k t (k + 1)) = Wtot d k (t + 1) (k + 1) := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Bmid, Lsplit, if_neg (show k + 1 ≠ 0 by omega),
    Wtot, W1, W2, sForce, cTot]
  simp only [or_true, ↓reduceIte]
  push_cast
  field_simp
  ring

lemma Wtot_step_inner {d k t j : ℕ} (hk : 1 ≤ k) (hj0 : 0 < j) (hj1 : j < k + 1) :
    1 + ((Bmid d k t (j - 1) + sForce d k t j) + (Amid d k t j + sForce d k t j)) =
      Wtot d k (t + 1) j := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hj_sub : j - 1 + 1 = j := by omega
  have hne0 : j ≠ 0 := by omega
  have hne1 : j ≠ k + 1 := by omega
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  unfold Bmid Amid
  rw [hj_sub]
  have hLR := Lsplit_add_Rsplit d k t j
  have hW : Wtot d k (t + 1) j - Wtot d k t j = 2 + cTot d k t := by
    unfold Wtot W1 W2 cTot
    simp only [hne0, hne1, or_self, ↓reduceIte]
    push_cast
    field_simp
    ring
  have hs_diff : 2 * sForce d k t j - sForce d k t (j - 1) - sForce d k t (j + 1) =
      2 * cTot d k t := by
    unfold sForce
    rw [hcast]
    push_cast
    ring
  linarith

lemma Wtot_zero (d k j : ℕ) (_hk : 1 ≤ k) : Wtot d k 0 j = 1 + slabB d k := by
  unfold Wtot W1 W2
  split_ifs <;> simp

lemma Wtot_bottom_end (d k j : ℕ) (hk : 1 ≤ k) (he : j = 0 ∨ j = k + 1) :
    Wtot d k k j = slabA d k := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold Wtot W1 W2 slabA
  simp only [he, ↓reduceIte]
  field_simp
  ring

lemma Wtot_bottom_inner (d k j : ℕ) (hk : 1 ≤ k) (h0 : j ≠ 0) (h1 : j ≠ k + 1) :
    Wtot d k k j = 2 * slabA d k := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold Wtot W1 W2 slabA
  simp only [h0, h1, or_self, ↓reduceIte]
  field_simp
  ring

/-! ### Explicit `GenStack (ParIdx d)` definition -/

noncomputable def parX {d : ℕ} : ParIdx d → ℝ
  | .base => 0
  | .wide k _ j => (j.1 : ℝ) - ((k.1 : ℝ) + 1) / 2
  | .mid k _ j => (j.1 : ℝ) - (k.1 : ℝ) / 2

def parLayer {d : ℕ} : ParIdx d → ℕ
  | .base => 1
  | .wide k t _ => 2 + k.1 ^ 2 + 2 * (k.1 - t.1)
  | .mid k t _ => 1 + k.1 ^ 2 + 2 * (k.1 - t.1)

noncomputable def parF (d : ℕ) : ParIdx d → Option (ParIdx d) → ℝ
  | .base, none => 1 + if 0 < d then 2 * slabA d 0 else 0
  | .base, some _ => 0
  | .wide _ _ _, none => 0
  | .wide k t j, some b =>
    if t.1 < k.1 then
      match b with
      | .mid k' t' j' =>
        if k' = k ∧ t'.1 = t.1 then
          (if j'.1 + 1 = j.1 then Lsplit d k.1 t.1 j.1 else 0) +
          (if j'.1 = j.1 then Rsplit d k.1 t.1 j.1 else 0)
        else 0
      | _ => 0
    else
      if k.1 = 0 then
        match b with
        | .base => slabA d 0
        | _ => 0
      else
        match b with
        | .wide k' t' j' =>
          if k'.1 + 1 = k.1 ∧ t'.1 = 0 then
            (if j'.1 + 1 = j.1 then slabA d k.1 else 0) +
            (if j'.1 = j.1 then slabA d k.1 else 0)
          else 0
        | _ => 0
  | .mid _ _ _, none => 0
  | .mid k t j, some b =>
    match b with
    | .wide k' t' j' =>
      if k' = k ∧ t'.1 = t.1 + 1 then
        (if j'.1 = j.1 then Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1 else 0) +
        (if j'.1 = j.1 + 1 then Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1) else 0)
      else 0
    | _ => 0

noncomputable def parP (d : ℕ) : ParIdx d → Option (ParIdx d) → ℝ
  | .base, _ => 0
  | .wide k t j, _ => parX (.wide k t j)
  | .mid k t j, none => 0
  | .mid k t j, some b =>
    let v : ℝ := parX (.mid k t j)
    let uL : ℝ := v - 1 / 2
    let uR : ℝ := v + 1 / 2
    match b with
    | .wide _ _ j' =>
      if j'.1 = j.1 then
        (Amid d k.1 t.1 j.1 * uL + sForce d k.1 t.1 j.1 * v) /
          (Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1)
      else if j'.1 = j.1 + 1 then
        (Bmid d k.1 t.1 j.1 * uR + sForce d k.1 t.1 (j.1 + 1) * v) /
          (Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1))
      else 0
    | _ => 0

noncomputable def parStack (d : ℕ) : GenStack (ParIdx d) :=
  { x := parX, layer := parLayer, F := parF d, p := parP d }

/-! ### Verification of `GenBalanced (parStack d)` and `GenSingleBase (parStack d)` -/

lemma parLayer_range {d : ℕ} (i : ParIdx d) : 1 ≤ parLayer i ∧ parLayer i ≤ Fintype.card (ParIdx d) := by
  have hmax := one_add_sq_le_card_parIdx d
  cases i with
  | base =>
    simp only [parLayer]
    exact ⟨le_refl 1, by omega⟩
  | wide k t j =>
    simp only [parLayer]
    have hk : k.1 + 1 ≤ d := k.2
    have h1 : 2 + k.1 ^ 2 + 2 * (k.1 - t.1) ≤ 1 + (k.1 + 1) ^ 2 := by
      have : k.1 - t.1 ≤ k.1 := Nat.sub_le _ _
      nlinarith
    have h2 : 1 + (k.1 + 1) ^ 2 ≤ 1 + d ^ 2 := by nlinarith
    omega
  | mid k t j =>
    simp only [parLayer]
    have hk : k.1 + 1 ≤ d := k.2
    have h1 : 1 + k.1 ^ 2 + 2 * (k.1 - t.1) ≤ 1 + (k.1 + 1) ^ 2 := by
      have : k.1 - t.1 ≤ k.1 := Nat.sub_le _ _
      nlinarith
    have h2 : 1 + (k.1 + 1) ^ 2 ≤ 1 + d ^ 2 := by nlinarith
    omega

lemma parLayer_wide_bounds {d : ℕ} (k : Fin d) (t : Fin (k.1 + 1)) (j : Fin (k.1 + 2)) :
    2 + k.1 ^ 2 ≤ parLayer (.wide k t j) ∧ parLayer (.wide k t j) ≤ 1 + (k.1 + 1) ^ 2 := by
  simp only [parLayer]
  have : k.1 - t.1 ≤ k.1 := Nat.sub_le _ _
  constructor <;> nlinarith

lemma parLayer_mid_bounds {d : ℕ} (k : Fin d) (t : Fin k.1) (j : Fin (k.1 + 1)) :
    2 + k.1 ^ 2 ≤ parLayer (.mid k t j) ∧ parLayer (.mid k t j) ≤ 1 + (k.1 + 1) ^ 2 := by
  simp only [parLayer]
  have h1 : 1 ≤ k.1 - t.1 := by omega
  have h2 : k.1 - t.1 ≤ k.1 := Nat.sub_le _ _
  constructor <;> nlinarith

lemma parLayer_k_eq {k1 k2 L : ℕ}
    (h1 : 2 + k1 ^ 2 ≤ L ∧ L ≤ 1 + (k1 + 1) ^ 2)
    (h2 : 2 + k2 ^ 2 ≤ L ∧ L ≤ 1 + (k2 + 1) ^ 2) : k1 = k2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : k1 + 1 ≤ k2 := hlt
    nlinarith
  · have : k2 + 1 ≤ k1 := hgt
    nlinarith

lemma parStack_sep {d : ℕ} (i j : ParIdx d) (hne : i ≠ j) (hlay : parLayer i = parLayer j) :
    (1 : ℝ) ≤ |parX i - parX j| := by
  cases i with
  | base =>
    cases j with
    | base => exact absurd rfl hne
    | wide k t j' =>
      have := (parLayer_wide_bounds k t j').1
      simp only [parLayer] at hlay; omega
    | mid k t j' =>
      have := (parLayer_mid_bounds k t j').1
      simp only [parLayer] at hlay; omega
  | wide k1 t1 j1 =>
    cases j with
    | base =>
      have := (parLayer_wide_bounds k1 t1 j1).1
      simp only [parLayer] at hlay; omega
    | wide k2 t2 j2 =>
      have hk : k1.1 = k2.1 := parLayer_k_eq (parLayer_wide_bounds k1 t1 j1)
        (hlay ▸ parLayer_wide_bounds k2 t2 j2)
      have hk' : k1 = k2 := Fin.ext hk
      subst hk'
      simp only [parLayer] at hlay
      have ht : t1 = t2 := Fin.ext (by omega)
      subst ht
      have hj : j1.1 ≠ j2.1 := fun h => hne (by congr 1; exact Fin.ext h)
      simp only [parX]
      have hdiff : ((j1.1 : ℝ) - ((k1.1 : ℝ) + 1) / 2) - ((j2.1 : ℝ) - ((k1.1 : ℝ) + 1) / 2) =
          (j1.1 : ℝ) - (j2.1 : ℝ) := by ring
      rw [hdiff]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have : (j1.1 : ℝ) + 1 ≤ (j2.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j2.1 : ℝ) + 1 ≤ (j1.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    | mid k2 t2 j2 =>
      have hk : k1.1 = k2.1 := parLayer_k_eq (parLayer_wide_bounds k1 t1 j1)
        (hlay ▸ parLayer_mid_bounds k2 t2 j2)
      simp only [parLayer, hk] at hlay
      omega
  | mid k1 t1 j1 =>
    cases j with
    | base =>
      have := (parLayer_mid_bounds k1 t1 j1).1
      simp only [parLayer] at hlay; omega
    | wide k2 t2 j2 =>
      have hk : k1.1 = k2.1 := parLayer_k_eq (parLayer_mid_bounds k1 t1 j1)
        (hlay ▸ parLayer_wide_bounds k2 t2 j2)
      simp only [parLayer, hk] at hlay
      omega
    | mid k2 t2 j2 =>
      have hk : k1.1 = k2.1 := parLayer_k_eq (parLayer_mid_bounds k1 t1 j1)
        (hlay ▸ parLayer_mid_bounds k2 t2 j2)
      have hk' : k1 = k2 := Fin.ext hk
      subst hk'
      simp only [parLayer] at hlay
      have ht : t1 = t2 := Fin.ext (by omega)
      subst ht
      have hj : j1.1 ≠ j2.1 := fun h => hne (by congr 1; exact Fin.ext h)
      simp only [parX]
      have hdiff : ((j1.1 : ℝ) - (k1.1 : ℝ) / 2) - ((j2.1 : ℝ) - (k1.1 : ℝ) / 2) =
          (j1.1 : ℝ) - (j2.1 : ℝ) := by ring
      rw [hdiff]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have : (j1.1 : ℝ) + 1 ≤ (j2.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j2.1 : ℝ) + 1 ≤ (j1.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith

lemma parStack_nonneg (d : ℕ) (i : ParIdx d) (b : Option (ParIdx d)) : 0 ≤ parF d i b := by
  cases i with
  | base =>
    cases b with
    | none =>
      simp only [parF]
      split_ifs
      · linarith [slabA_pos d 0]
      · norm_num
    | some _ => simp [parF]
  | wide k t j =>
    cases b with
    | none => simp [parF]
    | some b =>
      simp only [parF]
      by_cases ht : t.1 < k.1
      · rw [if_pos ht]
        cases b with
        | mid k' t' j' =>
          dsimp only
          have hk1 : 1 ≤ k.1 := by omega
          have hL := Lsplit_nonneg (d := d) (j := j.1) hk1 ht
          have hR := Rsplit_nonneg (d := d) (j := j.1) hk1 ht
          split_ifs <;> linarith
        | _ => exact le_refl 0
      · rw [if_neg ht]
        by_cases hk0 : k.1 = 0
        · rw [if_pos hk0]
          cases b with
          | base => exact (slabA_pos d 0).le
          | _ => exact le_refl 0
        · rw [if_neg hk0]
          cases b with
          | wide k' t' j' =>
            dsimp only
            have hA := (slabA_pos d k.1).le
            split_ifs <;> linarith
          | _ => exact le_refl 0
  | mid k t j =>
    cases b with
    | none => simp [parF]
    | some b =>
      simp only [parF]
      cases b with
      | wide k' t' j' =>
        dsimp only
        have hk1 : 1 ≤ k.1 := by have := t.2; omega
        have hA := (Amid_pos (d := d) hk1 t.2 (by omega : j.1 ≤ k.1)).le
        have hB := (Bmid_pos (d := d) hk1 t.2 (by omega : j.1 ≤ k.1)).le
        have hs0 := sForce_nonneg d k.1 t.1 j.1 (by omega)
        have hs1 := sForce_nonneg d k.1 t.1 (j.1 + 1) (by omega)
        split_ifs <;> linarith
      | _ => exact le_refl 0

lemma parStack_touch (d : ℕ) (i : ParIdx d) (b : Option (ParIdx d)) :
    parF d i b ≠ 0 →
    parLayer i = (match b with | none => 0 | some c => parLayer c) + 1 ∧
    parP d i b ∈ Set.Icc (parX i - 1 / 2) (parX i + 1 / 2) ∧
    parP d i b ∈ (match b with
      | none => Set.Iic (0 : ℝ)
      | some c => Set.Icc (parX c - 1 / 2) (parX c + 1 / 2)) := by
  intro hne
  cases i with
  | base =>
    cases b with
    | none =>
      simp only [parLayer, parP, parX, Set.mem_Icc, Set.mem_Iic]
      refine ⟨trivial, ⟨by norm_num, by norm_num⟩, le_refl 0⟩
    | some _ => exact absurd rfl hne
  | wide k t j =>
    cases b with
    | none => exact absurd rfl hne
    | some c =>
      simp only [parF] at hne
      by_cases ht : t.1 < k.1
      · rw [if_pos ht] at hne
        cases c with
        | mid k' t' j' =>
          dsimp only at hne
          by_cases hkt : k' = k ∧ t'.1 = t.1
          · rw [if_pos hkt] at hne
            rcases hkt with ⟨rfl, ht'⟩
            have hjcase : j'.1 + 1 = j.1 ∨ j'.1 = j.1 := by
              by_contra h
              push_neg at h
              simp [h.1, h.2] at hne
            simp only [parLayer, parP, parX, Set.mem_Icc]
            refine ⟨by omega, ⟨by linarith, by linarith⟩, ?_⟩
            rcases hjcase with h1 | h2
            · have : (j'.1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast h1
              constructor <;> linarith
            · have : (j'.1 : ℝ) = (j.1 : ℝ) := by exact_mod_cast h2
              constructor <;> linarith
          · rw [if_neg hkt] at hne; exact absurd rfl hne
        | _ => exact absurd rfl hne
      · rw [if_neg ht] at hne
        have htk : t.1 = k.1 := by omega
        by_cases hk0 : k.1 = 0
        · rw [if_pos hk0] at hne
          cases c with
          | base =>
            simp only [parLayer, parP, parX, Set.mem_Icc, hk0, htk]
            have hjle : j.1 ≤ 1 := by omega
            have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
            have hj1 : (j.1 : ℝ) ≤ 1 := by exact_mod_cast hjle
            refine ⟨by omega, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          | _ => exact absurd rfl hne
        · rw [if_neg hk0] at hne
          cases c with
          | wide k' t' j' =>
            dsimp only at hne
            by_cases hkt : k'.1 + 1 = k.1 ∧ t'.1 = 0
            · rw [if_pos hkt] at hne
              rcases hkt with ⟨hk', ht'⟩
              have hjcase : j'.1 + 1 = j.1 ∨ j'.1 = j.1 := by
                by_contra h
                push_neg at h
                simp [h.1, h.2] at hne
              simp only [parLayer, parP, parX, Set.mem_Icc]
              have hlay : 2 + k.1 ^ 2 + 2 * (k.1 - t.1) =
                  (2 + k'.1 ^ 2 + 2 * (k'.1 - t'.1)) + 1 := by
                rw [htk, ht', ← hk']; ring_nf; omega
              refine ⟨hlay, ⟨by linarith, by linarith⟩, ?_⟩
              have hkcast : (k'.1 : ℝ) + 1 = (k.1 : ℝ) := by exact_mod_cast hk'
              rcases hjcase with h1 | h2
              · have : (j'.1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast h1
                constructor <;> linarith
              · have : (j'.1 : ℝ) = (j.1 : ℝ) := by exact_mod_cast h2
                constructor <;> linarith
            · rw [if_neg hkt] at hne; exact absurd rfl hne
          | _ => exact absurd rfl hne
  | mid k t j =>
    cases b with
    | none => exact absurd rfl hne
    | some c =>
      simp only [parF] at hne
      cases c with
      | wide k' t' j' =>
        dsimp only at hne
        by_cases hkt : k' = k ∧ t'.1 = t.1 + 1
        · rw [if_pos hkt] at hne
          rcases hkt with ⟨hk_eq, ht'⟩
          subst k'
          have hk1 : 1 ≤ k.1 := by have := t.2; omega
          have hA := Amid_pos (d := d) hk1 t.2 (by omega : j.1 ≤ k.1)
          have hB := Bmid_pos (d := d) hk1 t.2 (by omega : j.1 ≤ k.1)
          have hs0 := sForce_nonneg d k.1 t.1 j.1 (by omega)
          have hs1 := sForce_nonneg d k.1 t.1 (j.1 + 1) (by omega)
          have hjcase : j'.1 = j.1 ∨ j'.1 = j.1 + 1 := by
            by_contra h
            push_neg at h
            simp [h.1, h.2] at hne
          simp only [parLayer, parP, parX, Set.mem_Icc]
          have hlay : 1 + k.1 ^ 2 + 2 * (k.1 - t.1) =
              (2 + k.1 ^ 2 + 2 * (k.1 - t'.1)) + 1 := by omega
          refine ⟨hlay, ?_⟩
          rcases hjcase with h1 | h2
          · rw [if_pos h1]
            have hjcast : (j'.1 : ℝ) = (j.1 : ℝ) := by exact_mod_cast h1
            have hden : 0 < Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1 := by linarith
            set v : ℝ := (j.1 : ℝ) - (k.1 : ℝ) / 2 with hv
            have hlo : v - 1 / 2 ≤ (Amid d k.1 t.1 j.1 * (v - 1 / 2) + sForce d k.1 t.1 j.1 * v) /
                (Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1) := by
              rw [le_div_iff₀ hden]; nlinarith
            have hhi : (Amid d k.1 t.1 j.1 * (v - 1 / 2) + sForce d k.1 t.1 j.1 * v) /
                (Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1) ≤ v := by
              rw [div_le_iff₀ hden]; nlinarith
            exact ⟨⟨hlo, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          · have hne1 : j'.1 ≠ j.1 := by omega
            rw [if_neg hne1, if_pos h2]
            have hjcast : (j'.1 : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast h2
            have hden : 0 < Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1) := by linarith
            set v : ℝ := (j.1 : ℝ) - (k.1 : ℝ) / 2 with hv
            have hlo : v ≤ (Bmid d k.1 t.1 j.1 * (v + 1 / 2) + sForce d k.1 t.1 (j.1 + 1) * v) /
                (Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1)) := by
              rw [le_div_iff₀ hden]; nlinarith
            have hhi : (Bmid d k.1 t.1 j.1 * (v + 1 / 2) + sForce d k.1 t.1 (j.1 + 1) * v) /
                (Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1)) ≤ v + 1 / 2 := by
              rw [div_le_iff₀ hden]; nlinarith
            exact ⟨⟨by linarith, hhi⟩, ⟨by linarith, by linarith⟩⟩
        · rw [if_neg hkt] at hne; exact absurd rfl hne
      | _ => exact absurd rfl hne

/-! ### Sum helpers for force and moment balance -/

lemma sum_parIdx {d : ℕ} (f : ParIdx d → ℝ) :
    ∑ i : ParIdx d, f i =
      f .base +
      ∑ k : Fin d, ((∑ t : Fin (k.1 + 1), ∑ j : Fin (k.1 + 2), f (.wide k t j)) +
        (∑ t : Fin k.1, ∑ j : Fin (k.1 + 1), f (.mid k t j))) := by
  rw [← Equiv.sum_comp (parIdxEquiv d).symm f]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

lemma sum_fin_ite_eq {n : ℕ} (a : ℕ) (ha : a < n) (v : ℝ) :
    (∑ j : Fin n, if j.1 = a then v else 0) = v := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro j _ hne
    have : j.1 ≠ a := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_fin_ite_succ_eq {n : ℕ} (a : ℕ) (ha : 0 < a) (han : a ≤ n) (v : ℝ) :
    (∑ j : Fin n, if j.1 + 1 = a then v else 0) = v := by
  rw [Finset.sum_eq_single ⟨a - 1, by omega⟩]
  · simp [Nat.sub_add_cancel ha]
  · intro j _ hne
    have : j.1 + 1 ≠ a := fun h => hne (Fin.ext (by dsimp; omega))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_fin_ite_eq_zero {n : ℕ} (a : ℕ) (ha : n ≤ a) (v : ℝ) :
    (∑ j : Fin n, if j.1 = a then v else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have : j.1 ≠ a := by omega
  simp [this]

lemma sum_fin_ite_succ_eq_zero {n : ℕ} (v : ℝ) :
    (∑ j : Fin n, if j.1 + 1 = 0 then v else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  simp

lemma sum_eq_add_two {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) (a b : α)
    (hab : a ≠ b) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact h0 x hx.2 hx.1
  rw [hrest, add_zero]

lemma parStack_out_force_wide {d : ℕ} (k : Fin d) (t : Fin (k.1 + 1)) (j : Fin (k.1 + 2)) :
    ∑ b : Option (ParIdx d), parF d (.wide k t j) b =
      if t.1 < k.1 then Wtot d k.1 t.1 j.1
      else if j.1 = 0 ∨ j.1 = k.1 + 1 then slabA d k.1
      else 2 * slabA d k.1 := by
  rw [Fintype.sum_option, sum_parIdx]
  by_cases ht : t.1 < k.1
  · simp only [parF, if_pos ht, zero_add, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨t.1, ht⟩]
      · simp only [true_and, ↓reduceIte, Finset.sum_add_distrib]
        by_cases hj0 : j.1 = 0
        · rw [hj0, sum_fin_ite_succ_eq_zero, sum_fin_ite_eq 0 (by omega), zero_add]
          simp [Rsplit]
        · by_cases hj1 : j.1 = k.1 + 1
          · rw [hj1, sum_fin_ite_succ_eq (k.1 + 1) (by omega) (by omega),
              sum_fin_ite_eq_zero (k.1 + 1) (by omega), add_zero]
            simp [Lsplit]
          · rw [sum_fin_ite_succ_eq j.1 (by omega) (by omega),
              sum_fin_ite_eq j.1 (by omega)]
            exact Lsplit_add_Rsplit d k.1 t.1 j.1
      · intro t' _ ht'
        have : t'.1 ≠ t.1 := fun h => ht' (Fin.ext (by dsimp; exact h))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [if_neg ht]
    by_cases hk0 : k.1 = 0
    · simp only [parF, if_neg ht, if_pos hk0, zero_add, Finset.sum_const_zero, add_zero]
      have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
      rcases hj with h0 | h1
      · simp [hk0, h0]
      · simp [hk0, h1]
    · simp only [parF, if_neg ht, if_neg hk0, zero_add, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp only [Nat.sub_add_cancel (show 1 ≤ k.1 by omega), and_self, ↓reduceIte,
            Finset.sum_add_distrib]
          by_cases hj0 : j.1 = 0
          · rw [hj0, sum_fin_ite_succ_eq_zero, sum_fin_ite_eq 0 (by omega)]
            simp [hj0]
          · by_cases hj1 : j.1 = k.1 + 1
            · rw [hj1, sum_fin_ite_succ_eq (k.1 + 1) (by omega) (by omega),
                sum_fin_ite_eq_zero (k.1 + 1) (by omega)]
              simp [hj1]
            · rw [sum_fin_ite_succ_eq j.1 (by omega) (by omega),
                sum_fin_ite_eq j.1 (by omega)]
              simp [hj0, hj1]; ring
        · intro t' _ ht'
          have : t'.1 ≠ 0 := fun h => ht' (Fin.ext (by dsimp; exact h))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        have : k'.1 + 1 ≠ k.1 := fun h => hk' (Fin.ext (by dsimp; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma parStack_out_force_mid {d : ℕ} (k : Fin d) (t : Fin k.1) (j : Fin (k.1 + 1)) :
    ∑ b : Option (ParIdx d), parF d (.mid k t j) b =
      (Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1) +
      (Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1)) := by
  rw [Fintype.sum_option, sum_parIdx]
  simp only [parF, zero_add, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single ⟨t.1 + 1, by have := t.2; omega⟩]
    · simp only [true_and, ↓reduceIte, Finset.sum_add_distrib]
      rw [sum_fin_ite_eq j.1 (by have := j.2; omega),
        sum_fin_ite_eq (j.1 + 1) (by have := j.2; omega)]
    · intro t' _ ht'
      have : t'.1 ≠ t.1 + 1 := fun h => ht' (Fin.ext (by dsimp; exact h))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k' _ hk'
    simp [hk']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma parStack_out_moment_mid {d : ℕ} (k : Fin d) (t : Fin k.1) (j : Fin (k.1 + 1)) :
    ∑ b : Option (ParIdx d), parF d (.mid k t j) b * parP d (.mid k t j) b =
      (Amid d k.1 t.1 j.1 * (parX (.mid k t j) - 1 / 2) +
        sForce d k.1 t.1 j.1 * parX (.mid k t j)) +
      (Bmid d k.1 t.1 j.1 * (parX (.mid k t j) + 1 / 2) +
        sForce d k.1 t.1 (j.1 + 1) * parX (.mid k t j)) := by
  have hk1 : 1 ≤ k.1 := by have := t.2; omega
  have hA := Amid_pos (d := d) hk1 t.2 (by omega : j.1 ≤ k.1)
  have hB := Bmid_pos (d := d) hk1 t.2 (by omega : j.1 ≤ k.1)
  have hs0 := sForce_nonneg d k.1 t.1 j.1 (by omega)
  have hs1 := sForce_nonneg d k.1 t.1 (j.1 + 1) (by omega)
  have hdA : Amid d k.1 t.1 j.1 + sForce d k.1 t.1 j.1 ≠ 0 := by linarith
  have hdB : Bmid d k.1 t.1 j.1 + sForce d k.1 t.1 (j.1 + 1) ≠ 0 := by linarith
  rw [Fintype.sum_option, sum_parIdx]
  simp only [parF, parP, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single ⟨t.1 + 1, by have := t.2; omega⟩]
    · simp only [true_and, ↓reduceIte]
      have hne_fin : (⟨j.1, by have := j.2; omega⟩ : Fin (k.1 + 2)) ≠
          ⟨j.1 + 1, by have := j.2; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [sum_eq_add_two _ ⟨j.1, by have := j.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩ hne_fin]
      · simp only [show j.1 ≠ j.1 + 1 by omega, show j.1 + 1 ≠ j.1 by omega, ↓reduceIte,
          add_zero, zero_add]
        rw [mul_div_cancel₀ _ hdA, mul_div_cancel₀ _ hdB]
      · intro j' hne1 hne2
        have h1 : j'.1 ≠ j.1 := fun h => hne1 (Fin.ext (by dsimp; exact h))
        have h2 : j'.1 ≠ j.1 + 1 := fun h => hne2 (Fin.ext (by dsimp; exact h))
        simp [h1, h2]
    · intro t' _ ht'
      have : t'.1 ≠ t.1 + 1 := fun h => ht' (Fin.ext (by dsimp; exact h))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k' _ hk'
    simp [hk']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma parStack_in_base {d : ℕ} :
    (∑ l : ParIdx d, parF d l (some .base) =
      if 0 < d then 2 * slabA d 0 else 0) ∧
    (∑ l : ParIdx d, parF d l (some .base) * parP d l (some .base) = 0) := by
  rw [sum_parIdx, sum_parIdx]
  simp only [parF, parP, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
  by_cases hd : 0 < d
  · simp only [if_pos hd]
    constructor
    · rw [Finset.sum_eq_single ⟨0, hd⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [Fin.sum_univ_two, two_mul]
        · intro t _ ht
          exact absurd (Fin.ext (by have := t.2; dsimp at *; omega)) ht
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        have hk0 : k'.1 ≠ 0 := fun h => hk' (Fin.ext (by dsimp; exact h))
        apply Finset.sum_eq_zero; intro t _
        apply Finset.sum_eq_zero; intro j _
        split_ifs <;> simp [hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨0, hd⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [Fin.sum_univ_two, parX]; ring
        · intro t _ ht
          exact absurd (Fin.ext (by have := t.2; dsimp at *; omega)) ht
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        have hk0 : k'.1 ≠ 0 := fun h => hk' (Fin.ext (by dsimp; exact h))
        apply Finset.sum_eq_zero; intro t _
        apply Finset.sum_eq_zero; intro j _
        split_ifs <;> simp [hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [if_neg hd]
    have h0 : d = 0 := by omega
    subst h0
    simp

lemma parStack_in_mid {d : ℕ} (k : Fin d) (t : Fin k.1) (j : Fin (k.1 + 1)) :
    (∑ l : ParIdx d, parF d l (some (.mid k t j)) =
      Rsplit d k.1 t.1 j.1 + Lsplit d k.1 t.1 (j.1 + 1)) ∧
    (∑ l : ParIdx d, parF d l (some (.mid k t j)) * parP d l (some (.mid k t j)) =
      Rsplit d k.1 t.1 j.1 * (parX (.mid k t j) - 1 / 2) +
      Lsplit d k.1 t.1 (j.1 + 1) * (parX (.mid k t j) + 1 / 2)) := by
  have ht : t.1 < k.1 := t.2
  rw [sum_parIdx, sum_parIdx]
  simp only [parF, parP, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
  constructor
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨t.1, by omega⟩]
      · simp only [if_pos ht, true_and, ↓reduceIte, Finset.sum_add_distrib]
        have hL : (∑ x : Fin (k.1 + 2), if j.1 + 1 = x.1 then Lsplit d k.1 t.1 x.1 else 0) =
            Lsplit d k.1 t.1 (j.1 + 1) := by
          rw [Finset.sum_eq_single ⟨j.1 + 1, by have := j.2; omega⟩]
          · simp
          · intro x _ hx
            have : j.1 + 1 ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : (∑ x : Fin (k.1 + 2), if j.1 = x.1 then Rsplit d k.1 t.1 x.1 else 0) =
            Rsplit d k.1 t.1 j.1 := by
          rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
          · simp
          · intro x _ hx
            have : j.1 ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR]; ring
      · intro t' _ ht'
        apply Finset.sum_eq_zero; intro j' _
        by_cases hlt : t'.1 < k.1
        · have : t.1 ≠ t'.1 := fun h => ht' (Fin.ext (by dsimp; exact h.symm))
          simp [if_pos hlt, this]
        · simp [if_neg hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      apply Finset.sum_eq_zero; intro t' _
      apply Finset.sum_eq_zero; intro j' _
      by_cases hlt : t'.1 < k'.1
      · have : k ≠ k' := hk'.symm
        simp [if_pos hlt, this]
      · simp [if_neg hlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨t.1, by omega⟩]
      · simp only [if_pos ht, true_and, ↓reduceIte]
        have hne_fin : (⟨j.1, by have := j.2; omega⟩ : Fin (k.1 + 2)) ≠
            ⟨j.1 + 1, by have := j.2; omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [sum_eq_add_two _ ⟨j.1, by have := j.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩ hne_fin]
        · simp only [show j.1 + 1 ≠ j.1 by omega, show j.1 ≠ j.1 + 1 by omega, ↓reduceIte,
            add_zero, zero_add, parX]
          push_cast; ring
        · intro j' hne1 hne2
          have h1 : j.1 + 1 ≠ j'.1 := fun h => hne2 (Fin.ext (by dsimp; exact h.symm))
          have h2 : j.1 ≠ j'.1 := fun h => hne1 (Fin.ext (by dsimp; exact h.symm))
          simp [h1, h2]
      · intro t' _ ht'
        apply Finset.sum_eq_zero; intro j' _
        by_cases hlt : t'.1 < k.1
        · have : t.1 ≠ t'.1 := fun h => ht' (Fin.ext (by dsimp; exact h.symm))
          simp [if_pos hlt, this]
        · simp [if_neg hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      apply Finset.sum_eq_zero; intro t' _
      apply Finset.sum_eq_zero; intro j' _
      by_cases hlt : t'.1 < k'.1
      · have : k ≠ k' := hk'.symm
        simp [if_pos hlt, this]
      · simp [if_neg hlt]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma parStack_in_wide_top {d : ℕ} (k : Fin d) (j : Fin (k.1 + 2)) :
    (∑ l : ParIdx d, parF d l (some (.wide k ⟨0, by omega⟩ j)) = slabB d k.1) ∧
    (∑ l : ParIdx d, parF d l (some (.wide k ⟨0, by omega⟩ j)) *
        parP d l (some (.wide k ⟨0, by omega⟩ j)) = slabB d k.1 * parX (.wide k ⟨0, by omega⟩ j)) := by
  have hmidF : ∀ k' : Fin d, ∑ t' : Fin k'.1, ∑ j' : Fin (k'.1 + 1),
      parF d (.mid k' t' j') (some (.wide k ⟨0, by omega⟩ j)) = 0 := by
    intro k'; apply Finset.sum_eq_zero; intro t' _; apply Finset.sum_eq_zero; intro j' _
    simp [parF]
  have hmidM : ∀ k' : Fin d, ∑ t' : Fin k'.1, ∑ j' : Fin (k'.1 + 1),
      parF d (.mid k' t' j') (some (.wide k ⟨0, by omega⟩ j)) *
        parP d (.mid k' t' j') (some (.wide k ⟨0, by omega⟩ j)) = 0 := by
    intro k'; apply Finset.sum_eq_zero; intro t' _; apply Finset.sum_eq_zero; intro j' _
    simp [parF]
  rw [sum_parIdx, sum_parIdx]
  simp_rw [hmidF, hmidM, add_zero]
  simp only [parF, parP, zero_mul, zero_add]
  by_cases htop : k.1 + 1 < d
  · have hB := slabB_eq_two_slabA htop
    constructor
    · rw [Finset.sum_eq_single ⟨k.1 + 1, htop⟩]
      · rw [Finset.sum_eq_single ⟨k.1 + 1, Nat.lt_succ_self _⟩]
        · simp only [lt_self_iff_false, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            true_and, Finset.sum_add_distrib]
          have h1 : (∑ x : Fin (k.1 + 1 + 2), if j.1 + 1 = x.1 then slabA d (k.1 + 1) else 0) =
              slabA d (k.1 + 1) := by
            rw [Finset.sum_eq_single ⟨j.1 + 1, by have := j.2; omega⟩]
            · simp
            · intro x _ hx
              have : j.1 + 1 ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : (∑ x : Fin (k.1 + 1 + 2), if j.1 = x.1 then slabA d (k.1 + 1) else 0) =
              slabA d (k.1 + 1) := by
            rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
            · simp
            · intro x _ hx
              have : j.1 ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, hB]; ring
        · intro t' _ ht'
          have hne_t : t'.1 ≠ k.1 + 1 := fun h => ht' (Fin.ext (by dsimp; exact h))
          have hlt : t'.1 < k.1 + 1 := by have := t'.2; dsimp at this; omega
          apply Finset.sum_eq_zero; intro j' _
          dsimp only; rw [if_pos hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        apply Finset.sum_eq_zero; intro t' _
        apply Finset.sum_eq_zero; intro j' _
        have hne : k.1 + 1 ≠ k'.1 := fun h => hk' (Fin.ext (by dsimp; exact h.symm))
        by_cases h1 : t'.1 < k'.1
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : k'.1 = 0
          · rw [if_pos h2]
          · rw [if_neg h2, if_neg (by intro h; exact hne h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨k.1 + 1, htop⟩]
      · rw [Finset.sum_eq_single ⟨k.1 + 1, Nat.lt_succ_self _⟩]
        · simp only [lt_self_iff_false, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            true_and]
          have hne_fin : (⟨j.1, by have := j.2; omega⟩ : Fin (k.1 + 1 + 2)) ≠
              ⟨j.1 + 1, by have := j.2; omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [sum_eq_add_two _ ⟨j.1, by have := j.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩ hne_fin]
          · simp only [show j.1 + 1 ≠ j.1 by omega, show j.1 ≠ j.1 + 1 by omega, ↓reduceIte,
              add_zero, zero_add, parX, hB]
            push_cast; ring
          · intro j' hne1 hne2
            have h1 : j.1 + 1 ≠ j'.1 := fun h => hne2 (Fin.ext (by dsimp; exact h.symm))
            have h2 : j.1 ≠ j'.1 := fun h => hne1 (Fin.ext (by dsimp; exact h.symm))
            simp [h1, h2]
        · intro t' _ ht'
          have hne_t : t'.1 ≠ k.1 + 1 := fun h => ht' (Fin.ext (by dsimp; exact h))
          have hlt : t'.1 < k.1 + 1 := by have := t'.2; dsimp at this; omega
          apply Finset.sum_eq_zero; intro j' _
          dsimp only; rw [if_pos hlt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        apply Finset.sum_eq_zero; intro t' _
        apply Finset.sum_eq_zero; intro j' _
        have hne : k.1 + 1 ≠ k'.1 := fun h => hk' (Fin.ext (by dsimp; exact h.symm))
        by_cases h1 : t'.1 < k'.1
        · rw [if_pos h1, zero_mul]
        · rw [if_neg h1]
          by_cases h2 : k'.1 = 0
          · rw [if_pos h2, zero_mul]
          · rw [if_neg h2, if_neg (by intro h; exact hne h.1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- Topmost slab: `k.1 = d - 1`, `slabB = 0`
    have hkd : d - 1 - k.1 = 0 := by omega
    have hB0 : slabB d k.1 = 0 := by simp [slabB, hkd, topLoad]
    rw [hB0, zero_mul]
    constructor
    · apply Finset.sum_eq_zero; intro k' _
      apply Finset.sum_eq_zero; intro t' _
      apply Finset.sum_eq_zero; intro j' _
      have hne : k.1 + 1 ≠ k'.1 := by have := k'.2; omega
      by_cases h1 : t'.1 < k'.1
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : k'.1 = 0
        · rw [if_pos h2]
        · rw [if_neg h2, if_neg (by intro h; exact hne h.1)]
    · apply Finset.sum_eq_zero; intro k' _
      apply Finset.sum_eq_zero; intro t' _
      apply Finset.sum_eq_zero; intro j' _
      have hne : k.1 + 1 ≠ k'.1 := by have := k'.2; omega
      by_cases h1 : t'.1 < k'.1
      · rw [if_pos h1, zero_mul]
      · rw [if_neg h1]
        by_cases h2 : k'.1 = 0
        · rw [if_pos h2, zero_mul]
        · rw [if_neg h2, if_neg (by intro h; exact hne h.1), zero_mul]

lemma parStack_in_wide_succ {d : ℕ} (k : Fin d) (t0 : ℕ) (ht0 : t0 < k.1) (j : Fin (k.1 + 2)) :
    (1 + ∑ l : ParIdx d, parF d l (some (.wide k ⟨t0 + 1, by omega⟩ j)) =
      Wtot d k.1 (t0 + 1) j.1) ∧
    (parX (.wide k ⟨t0 + 1, by omega⟩ j) +
      ∑ l : ParIdx d, parF d l (some (.wide k ⟨t0 + 1, by omega⟩ j)) *
        parP d l (some (.wide k ⟨t0 + 1, by omega⟩ j)) =
      Wtot d k.1 (t0 + 1) j.1 * parX (.wide k ⟨t0 + 1, by omega⟩ j)) := by
  have hk1 : 1 ≤ k.1 := by omega
  have hwideF : ∀ k' : Fin d, ∑ t' : Fin (k'.1 + 1), ∑ j' : Fin (k'.1 + 2),
      parF d (.wide k' t' j') (some (.wide k ⟨t0 + 1, by omega⟩ j)) = 0 := by
    intro k'; apply Finset.sum_eq_zero; intro t' _; apply Finset.sum_eq_zero; intro j' _
    simp [parF]
  have hwideM : ∀ k' : Fin d, ∑ t' : Fin (k'.1 + 1), ∑ j' : Fin (k'.1 + 2),
      parF d (.wide k' t' j') (some (.wide k ⟨t0 + 1, by omega⟩ j)) *
        parP d (.wide k' t' j') (some (.wide k ⟨t0 + 1, by omega⟩ j)) = 0 := by
    intro k'; apply Finset.sum_eq_zero; intro t' _; apply Finset.sum_eq_zero; intro j' _
    simp [parF]
  rw [sum_parIdx, sum_parIdx]
  simp_rw [hwideF, hwideM, zero_add]
  simp only [parF, parP, zero_mul, zero_add]
  constructor
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨t0, ht0⟩]
      · simp only [true_and, ↓reduceIte, Finset.sum_add_distrib]
        by_cases hj0 : j.1 = 0
        · rw [hj0]
          have h1 : (∑ x : Fin (k.1 + 1),
              if (0 : ℕ) = x.1 then Amid d k.1 t0 x.1 + sForce d k.1 t0 x.1 else 0) =
              Amid d k.1 t0 0 + sForce d k.1 t0 0 := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro x _ hx
              have : (0 : ℕ) ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : (∑ x : Fin (k.1 + 1),
              if (0 : ℕ) = x.1 + 1 then Bmid d k.1 t0 x.1 + sForce d k.1 t0 (x.1 + 1) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x _; simp
          rw [h1, h2, add_zero]
          exact Wtot_step_zero hk1
        · by_cases hj1 : j.1 = k.1 + 1
          · rw [hj1]
            have h1 : (∑ x : Fin (k.1 + 1),
                if k.1 + 1 = x.1 then Amid d k.1 t0 x.1 + sForce d k.1 t0 x.1 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro x _
              have : k.1 + 1 ≠ x.1 := by have := x.2; omega
              simp [this]
            have h2 : (∑ x : Fin (k.1 + 1),
                if k.1 + 1 = x.1 + 1 then Bmid d k.1 t0 x.1 + sForce d k.1 t0 (x.1 + 1) else 0) =
                Bmid d k.1 t0 k.1 + sForce d k.1 t0 (k.1 + 1) := by
              rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
              · simp
              · intro x _ hx
                have : k.1 ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2, zero_add]
            exact Wtot_step_top hk1
          · have h1 : (∑ x : Fin (k.1 + 1),
                if j.1 = x.1 then Amid d k.1 t0 x.1 + sForce d k.1 t0 x.1 else 0) =
                Amid d k.1 t0 j.1 + sForce d k.1 t0 j.1 := by
              rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
              · simp
              · intro x _ hx
                have : j.1 ≠ x.1 := fun h => hx (Fin.ext (by dsimp; exact h.symm))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h2 : (∑ x : Fin (k.1 + 1),
                if j.1 = x.1 + 1 then Bmid d k.1 t0 x.1 + sForce d k.1 t0 (x.1 + 1) else 0) =
                Bmid d k.1 t0 (j.1 - 1) + sForce d k.1 t0 j.1 := by
              rw [Finset.sum_eq_single ⟨j.1 - 1, by have := j.2; omega⟩]
              · simp [Nat.sub_add_cancel (show 1 ≤ j.1 by omega)]
              · intro x _ hx
                have : j.1 ≠ x.1 + 1 := fun h => hx (Fin.ext (by dsimp; omega))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2]
            have hstep := Wtot_step_inner (d := d) (t := t0) (j := j.1) hk1 (by omega)
              (by have := j.2; omega)
            linarith
      · intro t' _ ht'
        have : t0 ≠ t'.1 := fun h => ht' (Fin.ext (by dsimp; exact h.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      have : k ≠ k' := hk'.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨t0, ht0⟩]
      · simp only [true_and, ↓reduceIte]
        by_cases hj0 : j.1 = 0
        · have hA := Amid_pos (d := d) hk1 ht0 (by omega : 0 ≤ k.1)
          have hs0 := sForce_nonneg d k.1 t0 0 (by omega)
          have hdA : Amid d k.1 t0 0 + sForce d k.1 t0 0 ≠ 0 := by linarith
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [hj0, show (0 : ℕ) ≠ 0 + 1 by omega, ↓reduceIte, add_zero]
            rw [mul_div_cancel₀ _ hdA]
            have hW := Wtot_step_zero (d := d) (t := t0) hk1
            simp only [sForce_zero, add_zero, parX, hj0] at hW ⊢
            rw [← hW]; ring
          · intro j' _ hj'
            have h1 : j.1 ≠ j'.1 := fun h => hj' (Fin.ext (by dsimp; omega))
            have h2 : j.1 ≠ j'.1 + 1 := by omega
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hj1 : j.1 = k.1 + 1
          · have hB := Bmid_pos (d := d) hk1 ht0 (le_refl k.1)
            have hs1 := sForce_nonneg d k.1 t0 (k.1 + 1) (le_refl _)
            have hdB : Bmid d k.1 t0 k.1 + sForce d k.1 t0 (k.1 + 1) ≠ 0 := by linarith
            rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
            · simp only [hj1, show k.1 + 1 ≠ k.1 by omega, ↓reduceIte, zero_add]
              rw [mul_div_cancel₀ _ hdB]
              have hW := Wtot_step_top (d := d) (t := t0) hk1
              simp only [sForce_top, add_zero, parX, hj1] at hW ⊢
              rw [← hW]; push_cast; ring
            · intro j' _ hj'
              have h1 : j.1 ≠ j'.1 := by have := j'.2; omega
              have h2 : j.1 ≠ j'.1 + 1 := fun h => hj' (Fin.ext (by dsimp; omega))
              simp [h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hA := Amid_pos (d := d) hk1 ht0 (by have := j.2; omega : j.1 ≤ k.1)
            have hB := Bmid_pos (d := d) hk1 ht0 (by have := j.2; omega : j.1 - 1 ≤ k.1)
            have hs0 := sForce_nonneg d k.1 t0 j.1 (by have := j.2; omega)
            have hdA : Amid d k.1 t0 j.1 + sForce d k.1 t0 j.1 ≠ 0 := by linarith
            have hdB : Bmid d k.1 t0 (j.1 - 1) + sForce d k.1 t0 (j.1 - 1 + 1) ≠ 0 := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ j.1)]; linarith
            have hne_fin : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (k.1 + 1)) ≠
                ⟨j.1, by have := j.2; omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [sum_eq_add_two _ ⟨j.1 - 1, by have := j.2; omega⟩ ⟨j.1, by have := j.2; omega⟩ hne_fin]
            · have hsub : j.1 - 1 + 1 = j.1 := by omega
              simp only [show j.1 ≠ j.1 - 1 by omega, show j.1 ≠ j.1 + 1 by omega, hsub,
                ↓reduceIte, zero_add, add_zero]
              rw [mul_div_cancel₀ _ (by simpa [hsub] using hdB), mul_div_cancel₀ _ hdA]
              have hW := Wtot_step_inner (d := d) (t := t0) (j := j.1) hk1 (by omega)
                (by have := j.2; omega)
              have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
              simp only [parX, hcast] at hW ⊢
              rw [← hW]; ring
            · intro j' hne1 hne2
              have h1 : j.1 ≠ j'.1 := fun h => hne2 (Fin.ext (by dsimp; exact h.symm))
              have h2 : j.1 ≠ j'.1 + 1 := fun h => hne1 (Fin.ext (by dsimp; omega))
              simp [h1, h2]
      · intro t' _ ht'
        have : t0 ≠ t'.1 := fun h => ht' (Fin.ext (by dsimp; exact h.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      have : k ≠ k' := hk'.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma parStack_balanced (d : ℕ) :
    GenBalanced (parStack d) ∧ GenSingleBase (parStack d) ∧
    (∀ i : ParIdx d, (parStack d).F i none ≠ 0 → (parStack d).p i none = 0) := by
  refine ⟨⟨parLayer_range, parStack_sep, parStack_nonneg d,
    fun i b hne => by cases b <;> exact parStack_touch d i _ hne, ?_, ?_⟩, ?_, ?_⟩
  · -- force balance
    intro i
    cases i with
    | base =>
      have hin := (parStack_in_base (d := d)).1
      rw [Fintype.sum_option]
      simp only [parStack, parF, Finset.sum_const_zero, add_zero] at hin ⊢
      rw [hin]
    | wide k t j =>
      rcases t with ⟨tval, htval⟩
      cases tval with
      | zero =>
        simp only [parStack]
        rw [parStack_out_force_wide, (parStack_in_wide_top k j).1]
        by_cases hk0 : k.1 = 0
        · simp only [hk0, lt_self_iff_false, ↓reduceIte]
          have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
          simp only [hj, ↓reduceIte, slabA, Nat.cast_zero, zero_add]
          ring
        · have hlt : 0 < k.1 := by omega
          rw [if_pos hlt, Wtot_zero d k.1 j.1 (by omega)]
      | succ t0 =>
        simp only [parStack]
        rw [parStack_out_force_wide, (parStack_in_wide_succ k t0 (by omega) j).1]
        by_cases hlt : t0 + 1 < k.1
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          have htk : t0 + 1 = k.1 := by omega
          rw [htk]
          by_cases he : j.1 = 0 ∨ j.1 = k.1 + 1
          · rw [if_pos he, Wtot_bottom_end d k.1 j.1 (by omega) he]
          · rw [if_neg he]
            push_neg at he
            exact (Wtot_bottom_inner d k.1 j.1 (by omega) he.1 he.2).symm
    | mid k t j =>
      simp only [parStack]
      rw [parStack_out_force_mid, (parStack_in_mid k t j).1]
      unfold Amid Bmid; ring
  · -- moment balance
    intro i
    cases i with
    | base =>
      have hin := (parStack_in_base (d := d)).2
      rw [Fintype.sum_option]
      simp only [parStack, parF, parP, parX, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add] at hin ⊢
      exact hin.symm
    | wide k t j =>
      rcases t with ⟨tval, htval⟩
      cases tval with
      | zero =>
        simp only [parStack]
        have houtM : ∑ b : Option (ParIdx d),
            parF d (.wide k ⟨0, htval⟩ j) b * parP d (.wide k ⟨0, htval⟩ j) b =
            (∑ b : Option (ParIdx d), parF d (.wide k ⟨0, htval⟩ j) b) *
              parX (.wide k ⟨0, htval⟩ j) := by
          simp only [parP, ← Finset.sum_mul]
        rw [houtM, parStack_out_force_wide, (parStack_in_wide_top k j).2]
        by_cases hk0 : k.1 = 0
        · simp only [hk0, lt_self_iff_false, ↓reduceIte]
          have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
          simp only [hj, ↓reduceIte, slabA, Nat.cast_zero, zero_add]
          ring
        · have hlt : 0 < k.1 := by omega
          rw [if_pos hlt, Wtot_zero d k.1 j.1 (by omega)]
          ring
      | succ t0 =>
        simp only [parStack]
        have houtM : ∑ b : Option (ParIdx d),
            parF d (.wide k ⟨t0 + 1, htval⟩ j) b * parP d (.wide k ⟨t0 + 1, htval⟩ j) b =
            (∑ b : Option (ParIdx d), parF d (.wide k ⟨t0 + 1, htval⟩ j) b) *
              parX (.wide k ⟨t0 + 1, htval⟩ j) := by
          simp only [parP, ← Finset.sum_mul]
        rw [houtM, parStack_out_force_wide, (parStack_in_wide_succ k t0 (by omega) j).2]
        by_cases hlt : t0 + 1 < k.1
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          congr 1
          have htk : t0 + 1 = k.1 := by omega
          rw [htk]
          by_cases he : j.1 = 0 ∨ j.1 = k.1 + 1
          · rw [if_pos he, Wtot_bottom_end d k.1 j.1 (by omega) he]
          · rw [if_neg he]
            push_neg at he
            rw [Wtot_bottom_inner d k.1 j.1 (by omega) he.1 he.2]
    | mid k t j =>
      simp only [parStack]
      rw [parStack_out_moment_mid, (parStack_in_mid k t j).2]
      unfold Amid Bmid; ring
  · -- single base
    refine ⟨.base, rfl, fun i hi => ?_⟩
    cases i with
    | base => rfl
    | wide k t j =>
      have := (parLayer_wide_bounds k t j).1
      simp only [parStack] at hi; omega
    | mid k t j =>
      have := (parLayer_mid_bounds k t j).1
      simp only [parStack] at hi; omega
  · -- base contact at 0
    intro i hne
    cases i with
    | base => rfl
    | wide _ _ _ => exact absurd rfl hne
    | mid _ _ _ => exact absurd rfl hne

lemma parStack_exists_rightmost (d : ℕ) :
    ∃ i₀ : ParIdx d, (parStack d).x i₀ = (d : ℝ) / 2 := by
  cases d with
  | zero => exact ⟨.base, by simp [parStack, parX]⟩
  | succ n =>
    refine ⟨.wide ⟨n, Nat.lt_succ_self n⟩ ⟨0, Nat.zero_lt_succ n⟩ ⟨n + 1, Nat.lt_succ_self _⟩, ?_⟩
    simp only [parStack, parX]
    push_cast
    ring

/-! ### Iterated harmonic under-stacking from `m` to `N` -/

lemma harmonic_iterate_gen {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : GenStack ι) (hg : GenBalanced g) (hsb : GenSingleBase g)
    (hbase0 : ∀ i : ι, g.F i none ≠ 0 → g.p i none = 0) (i₀ : ι) :
    ∀ k : ℕ, ∃ (ι' : Type) (_ : Fintype ι') (_ : DecidableEq ι')
      (g' : GenStack ι') (i' : ι'),
      Fintype.card ι' = Fintype.card ι + k ∧
      GenBalanced g' ∧ GenSingleBase g' ∧
      (∀ a : ι', g'.F a none ≠ 0 → g'.p a none = 0) ∧
      g'.x i' = g.x i₀ +
        (∑ r ∈ Finset.range (Fintype.card ι + k), (1 / 2 : ℝ) / ((r : ℝ) + 1) -
          ∑ r ∈ Finset.range (Fintype.card ι), (1 / 2 : ℝ) / ((r : ℝ) + 1)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨ι, inferInstance, inferInstance, g, i₀, by omega, hg, hsb, hbase0, by simp⟩
  | succ k ih =>
    obtain ⟨ι', _, _, g', i', hcard', hg', hsb', hbase', hx'⟩ := ih
    obtain ⟨hg'', hsb'', hbase''⟩ := harmonicStep_balanced g' hg' hbase'
    refine ⟨Option ι', inferInstance, inferInstance, harmonicStep g', some i',
      by rw [Fintype.card_option, hcard']; omega, hg'', hsb'', hbase'', ?_⟩
    simp only [harmonicStep, hx', hcard']
    rw [show Fintype.card ι + (k + 1) = (Fintype.card ι + k) + 1 by omega,
      Finset.sum_range_succ]
    push_cast
    ring

lemma exists_single_base_parabolic_harmonic {N d m : ℕ} (hN : 0 < N)
    (hm : 3 + d * (d + 1) * (2 * d + 1) = 3 * m) (hmN : m ≤ N) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
      (d : ℝ) / 2 +
        (∑ r ∈ Finset.range N, (1 / 2 : ℝ) / ((r : ℝ) + 1) -
          ∑ r ∈ Finset.range m, (1 / 2 : ℝ) / ((r : ℝ) + 1)) + 1 / 2 ≤
        overhang hN t := by
  have hcard_m : Fintype.card (ParIdx d) = m := by
    have h3 := card_parIdx_mul_three d
    omega
  obtain ⟨hg, hsb, hbase0⟩ := parStack_balanced d
  obtain ⟨i₀, hi₀⟩ := parStack_exists_rightmost d
  obtain ⟨ι', _, _, g', i', hcard', hg', hsb', _, hx'⟩ :=
    harmonic_iterate_gen (parStack d) hg hsb hbase0 i₀ (N - m)
  have hcardN : Fintype.card ι' = N := by omega
  have e : Fin N ≃ ι' := (Fintype.equivFinOfCardEq hcardN).symm
  refine gen_to_stack hN e g' hg' hsb' i' _ ?_
  rw [hx', hi₀, hcard_m, show m + (N - m) = N by omega]

end ParabolicHarmonicSingleBase

theorem OMA.solution :
    OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H3_R1.H1 := by
  intro N hN s i _
  let C (n : ℕ) := ∑ k ∈ Finset.range n, (1 / 2 : ℝ) / ((k : ℝ) + 1)
  by_cases h : ∃ d m : ℕ, 3 + d * (d + 1) * (2 * d + 1) = 3 * m ∧ m ≤ N ∧
      s.x i ≤ (d : ℝ) / 2 + (C N - C m)
  · left
    obtain ⟨d, m, hm, hmN, hle⟩ := h
    obtain ⟨t, ht, htsb, hov⟩ :=
      ParabolicHarmonicSingleBase.exists_single_base_parabolic_harmonic hN hm hmN
    exact ⟨t, ht, htsb, by dsimp [C] at hle; linarith⟩
  · right
    intro d m hm hmN
    push_neg at h
    exact h d m hm hmN
