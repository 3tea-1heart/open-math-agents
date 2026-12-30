import FormalConjectures.GreensOpenProblems.«97»
import Mathlib

/-!
# 环面皇后计数的三步归约

第一步在任意小壳层外构造吸收集，允许删去满足两个一次关系和一个二次关系的点集。
第二步给出外层预留区，直接保证等量删除后的近完美匹配。
第三步在预留区外选出满足计数下界且行集相同的部分匹配族。
对每个部分匹配做两轮补全。将完整排列限制到公共行集便可恢复它，故无需再计重。

改编自 lefttosolve2/open-math-agents 的 Green97.green_97.variants.bowtell_keevash.R1 及其子步骤。
https://github.com/lefttosolve2/open-math-agents/tree/9158def2fe8379aff804e2ae75ed5f727d388001
原文件采用 Apache-2.0 许可。原归约由 @minimumnz 提出，组合构造和计数证明来自
@bigdegenenergy，熵上界来自 @yuka30240。本版合并公共引理，修改归约接口和计数论证。
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R2

open Filter Topology Finset Green97
open scoped BigOperators

/-- 任意小壳层都能扩充为可吸收满足模关系的删除集的内核。 -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
    let L := Nat.log 2 n
    let s := n / L ^ 50
    let v := n / L ^ 60
    let k := n / L ^ 200
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∀ (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n)),
      VR.card = v → VC.card = v → VM.card = v → VP.card = v →
      ∃ (BR BC : Finset (Fin n)) (BM BP : Finset (ZMod n)),
        VR ⊆ BR ∧ VC ⊆ BC ∧ VM ⊆ BM ∧ VP ⊆ BP ∧
        BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
        (∑ m ∈ BM, m) = (∑ c ∈ BC, (c.val : ZMod n)) - (∑ r ∈ BR, (r.val : ZMod n)) ∧
        (∑ u ∈ BP, u) = (∑ c ∈ BC, (c.val : ZMod n)) + (∑ r ∈ BR, (r.val : ZMod n)) ∧
        (∑ m ∈ BM, m ^ 2) + (∑ u ∈ BP, u ^ 2) =
          2 * ((∑ r ∈ BR, (r.val : ZMod n) ^ 2) + (∑ c ∈ BC, (c.val : ZMod n) ^ 2)) ∧
        ∀ (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
          SR ⊆ VR → SC ⊆ VC → SM ⊆ VM → SP ⊆ VP →
          SR.card ≤ 3 * k → SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
          ((∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) ∧
         (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) ∧
         (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
           2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2))) →
        ∃ M : Finset (Fin n × Fin n),
            (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
            M.image Prod.fst = BR \ SR ∧ M.image Prod.snd = BC \ SC ∧
            M.image dm = BM \ SM ∧ M.image dp = BP \ SP

/-- 外层预留区同时满足度数条件与删除后的整数匹配条件。 -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let L := Nat.log 2 n; let s := n / L ^ 2; let k := n / L ^ 8; let Δ := n / L ^ 40; let t := n / L ^ 50
  let F := Finset (Fin n); let G := Finset (ZMod n); let P := Fin n × Fin n
  let dm (p : P) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : P) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∀ (B1 B2 : F) (B3 B4 : G), B1.card = t → B2.card = t → B3.card = t → B4.card = t →
  ∃ (E1 E2 U1 U2 : F) (E3 E4 U3 U4 : G) (D : ℕ),
  let A1 := E1 ∪ B1; let A2 := E2 ∪ B2; let A3 := E3 ∪ B3; let A4 := E4 ∪ B4
  let av (p : P) := p.1 ∉ A1 ∧ p.2 ∉ A2 ∧ dm p ∉ A3 ∧ dp p ∉ A4
  let ok (d : ℕ) := D ≤ d + Δ ∧ d ≤ D + Δ
  Disjoint E1 B1 ∧ Disjoint E2 B2 ∧ Disjoint E3 B3 ∧ Disjoint E4 B4 ∧
  U1 ⊆ E1 ∧ U2 ⊆ E2 ∧ U3 ⊆ E3 ∧ U4 ⊆ E4 ∧
  E1.card = s - t ∧ E2.card = s - t ∧ E3.card = s - t ∧ E4.card = s - t ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
  (∀ r ∉ A1, ok (univ.filter (av ⟨r, ·⟩)).card) ∧ (∀ c ∉ A2, ok (univ.filter (av ⟨·, c⟩)).card) ∧
  (∀ m ∉ A3, ok (univ.filter fun p ↦ av p ∧ dm p = m).card) ∧
  (∀ u ∉ A4, ok (univ.filter fun p ↦ av p ∧ dp p = u).card) ∧
  (∀ r ∉ A1, 12 * k ≤ (univ.filter fun c ↦ c ∈ U2 ∧ dm (r, c) ∈ U3 ∧ dp (r, c) ∈ U4).card) ∧
  (∀ c ∉ A2, 12 * k ≤ (univ.filter fun r ↦ r ∈ U1 ∧ dm (r, c) ∈ U3 ∧ dp (r, c) ∈ U4).card) ∧
  (∀ m ∉ A3, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ U1 ∧ p.2 ∈ U2 ∧ dp p ∈ U4).card) ∧
  (∀ u ∉ A4, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ U1 ∧ p.2 ∈ U2 ∧ dm p ∈ U3).card) ∧
  ∀ (S1 S2 : F) (S3 S4 : G), S1 ⊆ U1 → S2 ⊆ U2 → S3 ⊆ U3 → S4 ⊆ U4 →
  S1.card = S2.card → S1.card = S3.card → S1.card = S4.card → S1.card ≤ 3 * k →
  let X1 := E1 \ S1; let X2 := E2 \ S2; let X3 := E3 \ S3; let X4 := E4 \ S4
  ∃ M : Finset P,
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  (∀ p ∈ M, p.1 ∈ X1 ∧ p.2 ∈ X2 ∧ dm p ∈ X3 ∧ dp p ∈ X4) ∧ X1.card ≤ M.card + n / L ^ 200

/-- 在余下的近正则棋盘中，某一固定行集上已有足够多的部分匹配。 -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
    let s := n / (Nat.log 2 n) ^ 2
    let k := n / (Nat.log 2 n) ^ 8
    let Δ := n / (Nat.log 2 n) ^ 40
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∀ (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D : ℕ),
      let av := fun p : Fin n × Fin n ↦ p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
      AR.card = s ∧ AC.card = s ∧ AM.card = s ∧ AP.card = s ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
      (∀ r ∉ AR, let d := (univ.filter fun c : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := (univ.filter fun r : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ m ∉ AM, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dm p = m).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dp p = u).card; D ≤ d + Δ ∧ d ≤ D + Δ) →
      ∃ (R : Finset (Fin n)) (G : Finset (Finset (Fin n × Fin n))),
        0 < G.card ∧ -3 - ε ≤ Real.log (G.card : ℝ) / (n : ℝ) - Real.log (n : ℝ) ∧
        ∀ M ∈ G, M.image Prod.fst = R ∧
          (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
          (∀ p ∈ M, av p) ∧ n ≤ M.card + s + k

section

/-
# Logarithmic upper bound for toroidal queens

We discretize Luria's random-priority entropy argument (arXiv:1705.05225).
Reveal rows in decreasing priority order. Conditional on a row's priority,
a wrong column remains available only if three independent priorities are
at most that threshold. Averaging over a finite grid avoids tie and measure
issues. First send the board size to infinity, then the grid size.

Credit: @yuka30240. MechaNuggan's note identified the three distinct blockers.
-/
-- uses note #140735

open Finset Filter Green97
open scoped BigOperators Topology
namespace QueenBound
noncomputable section

open Fin.CommRing

private abbrev Row (k : ℕ) := Fin (k + 1)
private abbrev Board (k : ℕ) := Equiv.Perm (Row k)

private def placements (k : ℕ) : Finset (Board k) := univ.filter IsToroidalQueens

private def blockers {k : ℕ} (σ : Board k) (i c : Row k) : Finset (Row k) :=
  univ.filter fun j => σ j = c ∨ σ j - j = c - i ∨ σ j + j = c + i

private lemma legal {k : ℕ} {σ : Board k} (h : σ ∈ placements k) :
    Function.Injective (fun j => σ j - j) ∧ Function.Injective (fun j => σ j + j) := by
  have h' := (mem_filter.mp h).2
  change (Function.Injective fun j : Row k => ((σ j).val : Row k) - (j.val : Row k)) ∧
    (Function.Injective fun j : Row k => ((σ j).val : Row k) + (j.val : Row k)) at h'
  simpa only [Fin.cast_val_eq_self] using h'

private lemma correct_blockers {k : ℕ} {σ : Board k} (hσ : σ ∈ placements k) (i : Row k) :
    blockers σ i (σ i) = {i} := by
  ext j
  simp only [blockers, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact σ.injective h
    · exact (legal hσ).1 h
    · exact (legal hσ).2 h
  · rintro rfl; exact Or.inl rfl

/-- Each wrong square in an odd torus has three distinct blockers outside
its own row, one for each of its column and two diagonals. -/
private lemma wrong_blockers {k : ℕ} (hu : IsUnit (2 : Row k)) {σ : Board k}
    (hσ : σ ∈ placements k) (i c : Row k) (hc : c ≠ σ i) :
    i ∉ blockers σ i c ∧ (blockers σ i c).card = 3 := by
  have hd := legal hσ
  obtain ⟨a, ha⟩ := σ.surjective c
  obtain ⟨b, hb⟩ := (Finite.surjective_of_injective hd.1) (c-i)
  obtain ⟨d, he⟩ := (Finite.surjective_of_injective hd.2) (c+i)
  change σ b - b = c - i at hb
  change σ d + d = c + i at he
  have hab : a ≠ b := by
    rintro rfl
    rw [ha] at hb
    exact hc ((congrArg σ ((sub_right_inj.mp hb))).symm.trans ha).symm
  have had : a ≠ d := by
    rintro rfl
    rw [ha] at he
    exact hc ((congrArg σ (add_left_cancel he)).symm.trans ha).symm
  have hbd : b ≠ d := by
    rintro rfl
    have hbi : b = i := hu.mul_right_cancel (by linear_combination he - hb)
    subst b
    exact hc (sub_left_inj.mp hb).symm
  have hset : blockers σ i c = {a,b,d} := by
    ext j
    simp only [blockers, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← ha, Equiv.apply_eq_iff_eq, ha, ← hb, ← he]
    exact or_congr_right (or_congr (hd.1.eq_iff) (hd.2.eq_iff))
  constructor
  · simp [blockers, hc.symm]
  · simp [hset, hab, had, hbd]

private def available {k m : ℕ} (σ : Board k) (l : Row k → Fin m) (i : Row k) :
    Finset (Row k) :=
  univ.filter fun c => ∀ j ∈ blockers σ i c, l j ≤ l i

private lemma available_pos {k m : ℕ} {σ : Board k} (hσ : σ ∈ placements k)
    (l : Row k → Fin m) (i : Row k) : 0 < (available σ l i).card := by
  apply card_pos.mpr
  exact ⟨σ i, by simp [available, correct_blockers hσ]⟩

private lemma available_covers {k m : ℕ} (l : Row k → Fin m) (i : Row k)
    (T : Finset (Board k)) (hT : T ⊆ placements k)
    (hfix : ∀ a ∈ T, ∀ b ∈ T, ∀ j, (l i).val < (l j).val → a j = b j)
    {σ : Board k} (hσ : σ ∈ T) :
    (T.image (fun τ => τ i)).card ≤ (available σ l i).card := by
  apply card_le_card
  rintro c hc
  obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hc
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j hj
  by_contra! hlt
  have h := hfix σ hσ τ hτ j hlt
  have hblock := (mem_filter.mp hj).2
  change σ j = τ i ∨ σ j - j = τ i - i ∨ σ j + j = τ i + i at hblock
  rw [h] at hblock
  have hji : j = i := by
    rcases hblock with H | H | H
    · exact τ.injective H
    · exact (legal (hT hτ)).1 H
    · exact (legal (hT hτ)).2 H
  exact hlt.ne (congrArg l hji.symm)

/-- The loss of entropy in one finite partition is at most the logarithm
of the number of nonempty classes. -/
private lemma partition_bound {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (hs : s.Nonempty) :
    (s.card : ℝ) * Real.log s.card ≤
      (s.card : ℝ) * Real.log (s.image f).card +
      ∑ b ∈ s.image f, ((s.filter (fun a => f a = b)).card : ℝ) *
        Real.log (s.filter (fun a => f a = b)).card := by
  classical
  let B := s.image f
  let w (b : β) : ℝ := (s.filter (fun a => f a = b)).card
  have hsum : ∑ b ∈ B, w b = (s.card : ℝ) := by
    dsimp [B, w]
    exact_mod_cast (card_eq_sum_card_image f s).symm
  have hB : (0 : ℝ) < B.card := by exact_mod_cast (hs.image f).card_pos
  have hS : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := sum_le_sum (s := B) (f := fun b => w b *
    (Real.log s.card - Real.log B.card - Real.log (w b)))
    (g := fun b => (s.card : ℝ) / B.card - w b) (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have hw : 0 < w (f a) := by
        dsimp [w]
        exact Nat.cast_pos.mpr (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩)
      have h := Real.log_le_sub_one_of_pos (show 0 < (s.card : ℝ) / B.card / w (f a) by positivity)
      rw [Real.log_div (by positivity) hw.ne', Real.log_div hS.ne' hB.ne'] at h
      calc
        _ ≤ w (f a) * ((s.card : ℝ) / B.card / w (f a) - 1) :=
          mul_le_mul_of_nonneg_left h hw.le
        _ = _ := by field_simp)
  simp_rw [mul_sub] at h
  simp only [sum_sub_distrib, ← sum_mul, hsum, sum_const, nsmul_eq_mul] at h
  have hcancel : (B.card : ℝ) * (s.card / B.card) = s.card := by field_simp
  rw [hcancel] at h
  change _ ≤ (s.card : ℝ) * Real.log B.card + ∑ b ∈ B, w b * Real.log (w b)
  linarith

/-- Reveal coordinates in decreasing label order and partition the remaining
objects by their value at the next coordinate. Ties may be broken arbitrarily. -/
private lemma reveal_bound {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (v : α → ι → κ) (hv : Function.Injective v) (S : Finset α)
    (label : ι → ℕ) (cap : α → ι → ℕ)
    (hcap : ∀ i (T : Finset α), T ⊆ S →
      (∀ a ∈ T, ∀ b ∈ T, ∀ j, label i < label j → v a j = v b j) →
      ∀ a ∈ T, (T.image (fun b => v b i)).card ≤ cap a i) :
    (S.card : ℝ) * Real.log S.card ≤ ∑ a ∈ S, ∑ i, Real.log (cap a i) := by
  classical
  suffices H : ∀ J : Finset ι, ∀ T ⊆ S,
      (∀ a ∈ T, ∀ b ∈ T, ∀ j ∉ J, v a j = v b j) →
      (T.card : ℝ) * Real.log T.card ≤ ∑ a ∈ T, ∑ j ∈ J, Real.log (cap a j) by
    exact H univ S Subset.rfl (by simp)
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro T hTS hagree
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · have hcard : T.card = 1 := le_antisymm (card_le_one.mpr (by
        intro a ha b hb
        exact hv (funext (fun j => hagree a ha b hb j (by simp))))) hT.card_pos
      simp [hcard]
    obtain ⟨i, hi, hmax⟩ := J.exists_max_image label hJ
    let f (a : α) := v a i
    let B := T.image f
    let C (b : κ) := T.filter (fun a => f a = b)
    have hnext (b : κ) : ((C b).card : ℝ) * Real.log (C b).card ≤
        ∑ a ∈ C b, ∑ j ∈ J.erase i, Real.log (cap a j) := by
      apply ih (J.erase i) (erase_ssubset hi) (C b) ((filter_subset _ _).trans hTS)
      intro a ha d hd j hj
      obtain ⟨ha, hab⟩ := mem_filter.mp ha
      obtain ⟨hd, hdb⟩ := mem_filter.mp hd
      by_cases hji : j = i
      · subst j; exact hab.trans hdb.symm
      · exact hagree a ha d hd j (fun hjJ => hj (mem_erase.mpr ⟨hji, hjJ⟩))
    have hcur (a) (ha : a ∈ T) : Real.log B.card ≤ Real.log (cap a i) := by
      have h := hcap i T hTS (fun a ha b hb j hj =>
        hagree a ha b hb j (fun hmem => (hmax j hmem).not_gt hj)) a ha
      exact Real.log_le_log (by exact_mod_cast (hT.image f).card_pos) (by exact_mod_cast h)
    calc
      _ ≤ (T.card : ℝ) * Real.log B.card + ∑ b ∈ B, ((C b).card : ℝ) * Real.log (C b).card :=
        partition_bound T f hT
      _ ≤ (∑ a ∈ T, Real.log (cap a i)) +
          ∑ b ∈ B, ∑ a ∈ C b, ∑ j ∈ J.erase i, Real.log (cap a j) := by
        apply add_le_add
        · simpa using sum_le_sum hcur
        · exact sum_le_sum (fun b _ => hnext b)
      _ = _ := by
        rw [show (∑ b ∈ B, ∑ a ∈ C b, ∑ j ∈ J.erase i, Real.log (cap a j)) =
            ∑ a ∈ T, ∑ j ∈ J.erase i, Real.log (cap a j) from
            sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha) _,
          ← sum_add_distrib]
        exact sum_congr rfl (fun a _ => (add_comm ..).trans (sum_erase_add _ _ hi))

private def slice {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (i : ι) (t : Fin m) :
    Finset (ι → Fin m) := univ.filter fun l => l i = t

private def choices {ι : Type*} [DecidableEq ι] {m : ℕ} (i : ι) (t : Fin m)
    (j : ι) : Finset (Fin m) := if j = i then {t} else univ

private lemma mem_choices {ι : Type*} [DecidableEq ι] {m : ℕ} (i : ι) (t : Fin m)
    (l : ι → Fin m) : (∀ j, l j ∈ choices i t j) ↔ l i = t := by
  constructor
  · intro h; simpa [choices] using h i
  · intro h j; by_cases e : j = i <;> simp_all [choices]

private lemma slice_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (i : ι) (t : Fin m) :
    slice i t = Fintype.piFinset (choices i t) := by
  ext l; simp [slice, Fintype.mem_piFinset, mem_choices]

private lemma slice_card {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (i : ι) (t : Fin m) :
    (slice i t).card = m ^ (Fintype.card ι - 1) := by
  rw [slice_pi, Fintype.card_piFinset]
  simp_rw [choices, apply_ite Finset.card, card_singleton, card_univ, Fintype.card_fin]
  rw [Finset.prod_ite]
  simp [Finset.filter_ne', card_erase_of_mem]

private def fraction {m : ℕ} (t : Fin m) : ℝ := (t.val + 1 : ℕ) / (m : ℝ)

private lemma box_card {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (i : ι) (t : Fin m)
    (S : Finset ι) (hi : i ∉ S) :
    (((slice i t).filter (fun l => ∀ j ∈ S, l j ≤ t)).card : ℝ) =
      (slice i t).card * (fraction t) ^ S.card := by
  classical
  let R (j : ι) := if j ∈ S then Iic t else choices i t j
  have hset : (slice i t).filter (fun l => ∀ j ∈ S, l j ≤ t) = Fintype.piFinset R := by
    ext l
    simp only [mem_filter, slice, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hl, h⟩ j
      by_cases hj : j ∈ S
      · simpa [R, hj] using h j hj
      · simpa [R, hj] using (mem_choices i t l).mpr hl j
    · intro h
      constructor
      · simpa [R, hi, choices] using h i
      · intro j hj; simpa [R, hj] using h j
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt).ne'
  rw [hset, slice_pi, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod]
  calc
    _ = ∏ j, ((choices i t j).card : ℝ) * (if j ∈ S then fraction t else 1) := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [R, hj, choices, hji, fraction, Fin.card_Iic]
        field_simp
      · simp [R, hj]
    _ = _ := by rw [prod_mul_distrib]; simp [prod_ite_mem]

/-- The tangent-line inequality for the logarithm bounds a sum of logarithms
using an upper bound on the arithmetic mean. -/
private lemma sum_log_le {α : Type*} (s : Finset α) (x : α → ℝ) {z : ℝ}
    (hz : 0 < z) (hx : ∀ a ∈ s, 0 < x a) (hm : ∑ a ∈ s, x a ≤ s.card * z) :
    ∑ a ∈ s, Real.log (x a) ≤ s.card * Real.log z := by
  have h := sum_le_sum (s := s) (f := fun a => Real.log (x a) - Real.log z)
    (g := fun a => x a / z - 1) (by
      intro a ha
      simpa [Real.log_div (hx a ha).ne' hz.ne'] using
        Real.log_le_sub_one_of_pos (div_pos (hx a ha) hz))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, mul_one] at h
  linarith [(div_le_iff₀ hz).mpr hm]

/-- Condition on the label t of row i. Each wrong column survives with
probability ((t+1)/m)^3, by independence of its three blockers' labels. -/
private lemma conditional_bound {k m : ℕ} (hu : IsUnit (2 : Row k))
    {σ : Board k} (hσ : σ ∈ placements k) (i : Row k) (t : Fin m) :
    ∑ l ∈ slice i t, Real.log (available σ l i).card ≤
      (slice i t).card * Real.log (1 + (k+1 : ℕ) * (fraction t)^3) := by
  classical
  have hq : 0 ≤ fraction t := by unfold fraction; positivity
  apply sum_log_le _ _ (by positivity) (fun l _ => Nat.cast_pos.mpr (available_pos hσ l i))
  let S := slice i t
  let b : ℝ := S.card
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hcount (c : Row k) : (((S.filter (fun l => c ∈ available σ l i)).card) : ℝ) ≤
      b * fraction t ^ 3 + (if c = σ i then b else 0) := by
    by_cases h : c = σ i
    · rw [if_pos h]
      have hle := card_le_card (filter_subset (fun l => c ∈ available σ l i) S)
      have : (((S.filter (fun l => c ∈ available σ l i)).card) : ℝ) ≤ b := Nat.cast_le.mpr hle
      linarith [mul_nonneg hb (pow_nonneg hq 3)]
    · rw [if_neg h, add_zero]
      obtain ⟨hi, hthree⟩ := wrong_blockers hu hσ i c h
      have hset : S.filter (fun l => c ∈ available σ l i) =
          S.filter (fun l => ∀ j ∈ blockers σ i c, l j ≤ t) := by
        ext l
        by_cases hl : l ∈ S
        · have ht : l i = t := (mem_filter.mp hl).2
          simp [hl, available, ht]
        · simp [hl]
      rw [hset]
      dsimp only [b, S]
      have e := box_card i t (blockers σ i c) hi
      rw [hthree] at e
      apply le_of_eq
      refine Eq.trans ?_ e
      congr 2
      ext l
      simp
  have hsum : (∑ l ∈ S, ((available σ l i).card : ℝ)) =
      ∑ c, (((S.filter (fun l => c ∈ available σ l i)).card) : ℝ) := by
    calc
      _ = ∑ l ∈ S, ∑ c : Row k, (if c ∈ available σ l i then (1 : ℝ) else 0) := by simp
      _ = _ := by rw [sum_comm]; simp
  change (∑ l ∈ S, ((available σ l i).card : ℝ)) ≤ b * _
  rw [hsum]
  calc
    _ ≤ ∑ c : Row k, (b * fraction t ^ 3 + (if c = σ i then b else 0)) :=
      sum_le_sum (fun c _ => hcount c)
    _ = _ := by simp [sum_add_distrib, Row]; ring

private def grid (m n : ℕ) : ℝ :=
  (∑ t : Fin m, Real.log (1 + (n : ℝ) * (fraction t)^3)) / m

private lemma finite_upper {k m : ℕ} (hu : IsUnit (2 : Row k)) (hm : 0 < m)
    (hpos : 0 < numToroidalQueens (k+1)) :
    Real.log (numToroidalQueens (k+1)) / (k+1 : ℕ) ≤ grid m (k+1) := by
  classical
  let S := placements k
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.mpr hpos
  have hm' : (m : ℝ) > 0 := by exact_mod_cast hm
  let G := ∑ t : Fin m, Real.log (1 + (k+1 : ℕ) * (fraction t)^3)
  have hrow (σ : Board k) (hσ : σ ∈ S) (i : Row k) :
      ∑ l : Row k → Fin m, Real.log (available σ l i).card ≤ (m : ℝ)^k * G := by
    rw [← sum_fiberwise univ (fun l : Row k → Fin m => l i)]
    calc
      _ ≤ ∑ t : Fin m, ((slice i t).card : ℝ) * Real.log (1 + (k+1 : ℕ) * (fraction t)^3) :=
        sum_le_sum (fun t _ => conditional_bound hu hσ i t)
      _ = _ := by simp only [slice_card, Row, Fintype.card_fin, Nat.add_sub_cancel,
                              Nat.cast_pow, ← mul_sum, G]
  have hrev (l : Row k → Fin m) : (S.card : ℝ) * Real.log S.card ≤
      ∑ σ ∈ S, ∑ i, Real.log (available σ l i).card :=
    reveal_bound (fun σ : Board k => (σ : Row k → Row k))
      (fun _ _ h => Equiv.ext (congrFun h)) S (fun i => (l i).val) _
      (fun i T hT hfix _ hσ => available_covers l i T hT hfix hσ)
  have H : (m : ℝ)^(k+1) * (S.card * Real.log S.card) ≤
      (S.card : ℝ) * ((k+1 : ℕ) * ((m : ℝ)^k * G)) := by
    calc
      _ = ∑ _l : Row k → Fin m, (S.card : ℝ) * Real.log S.card := by simp [Row]
      _ ≤ ∑ l : Row k → Fin m, ∑ σ ∈ S, ∑ i, Real.log (available σ l i).card :=
        sum_le_sum (fun l _ => hrev l)
      _ = ∑ σ ∈ S, ∑ i, ∑ l : Row k → Fin m, Real.log (available σ l i).card := by
        rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ _σ ∈ S, ∑ _i : Row k, ((m : ℝ)^k * G) :=
        sum_le_sum fun σ hσ => sum_le_sum fun i _ => hrow σ hσ i
      _ = _ := by simp [Row]
  change Real.log S.card / (k+1 : ℕ) ≤ G / m
  rw [div_le_div_iff₀ (by positivity) hm']
  apply le_of_mul_le_mul_left (a := (m : ℝ)^k * S.card) _ (by positivity)
  rw [pow_succ] at H
  linarith only [H]

private def gridLimit (m : ℕ) : ℝ := (∑ t : Fin m, Real.log (fraction t ^ 3)) / m

/-- Fix the number of priority levels and send the board size to infinity. -/
private lemma grid_tendsto (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => grid m n - Real.log n) atTop (𝓝 (gridLimit m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm (t : Fin m) :
      Tendsto (fun n : ℕ => Real.log (1 / (n : ℝ) + fraction t ^ 3)) atTop
        (𝓝 (Real.log (fraction t ^ 3))) := by
    have hf : 0 < fraction t := by unfold fraction; positivity
    apply Filter.Tendsto.log _ (by positivity)
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const (fraction t ^ 3)
  apply ((tendsto_finsetSum univ (fun t _ => hterm t)).div_const (m : ℝ)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog (t : Fin m) : Real.log (1 / (n : ℝ) + fraction t ^ 3) =
      Real.log (1 + (n : ℝ) * fraction t ^ 3) - Real.log n := by
    have hf : 0 ≤ fraction t := by unfold fraction; positivity
    rw [← Real.log_div (by positivity) hn'.ne']
    congr 1
    field_simp
  simp only [grid, hlog, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The right-endpoint logarithms sum to log(m!) - m log m. Stirling's
bounded remainder then gives the factor -3 from the three blocking lines. -/
private lemma gridLimit_tendsto : Tendsto gridLimit atTop (𝓝 (-3)) := by
  obtain ⟨a, ha, hst⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have hrem := (hst.log ha.ne').div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun m : ℕ => Real.log 2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((hrem.add ((hconst.add hlog).const_mul (1/2 : ℝ))).sub_const 1).const_mul 3
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hprod : (∏ t : Fin m, (t.val+1 : ℕ)) = m.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun x => x+1), prod_range_add_one_eq_factorial]
  have hsum : (∑ t : Fin m, Real.log ((t.val+1 : ℕ) : ℝ)) = Real.log (m.factorial : ℝ) := by
    rw [← hprod, Nat.cast_prod, Real.log_prod]
    intro t _; positivity
  have hnorm (t : Fin m) : Real.log (fraction t ^ 3) =
      3 * (Real.log ((t.val + 1 : ℕ) : ℝ) - Real.log m) := by
    rw [Real.log_pow, fraction, Real.log_div (by positivity) hmp.ne']; norm_num
  simp only [gridLimit, hnorm, ← mul_sum, sum_sub_distrib, hsum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Stirling.log_stirlingSeq_formula,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmp.ne',
    Real.log_div hmp.ne' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

private lemma upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
    Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log n ≤ -3 + ε := by
  intro ε hε
  have hchoose := gridLimit_tendsto.eventually_lt_const (show (-3 : ℝ) < -3 + ε by linarith)
  obtain ⟨m, hm, hlim⟩ := ((eventually_ge_atTop 1).and hchoose).exists
  have hgrid := (grid_tendsto m hm).eventually_lt_const hlim
  have hlarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3
  apply eventually_inf_principal.mpr
  filter_upwards [hgrid, hlarge] with n hn hl hmod
  change n % 6 = 1 ∨ n % 6 = 5 at hmod
  cases n with
  | zero => omega
  | succ k =>
    have hcop : Nat.Coprime 2 (k+1) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    have hu : IsUnit (2 : ZMod (k+1)) := by
      simpa using (ZMod.isUnit_iff_coprime 2 (k+1)).mpr hcop
    by_cases hpos : 0 < numToroidalQueens (k+1)
    · exact (sub_le_sub_right (finite_upper hu hm hpos) _).trans hn.le
    · have hzero := Nat.eq_zero_of_not_pos hpos
      simp only [hzero, Nat.cast_zero, Real.log_zero, zero_div, zero_sub]
      change 3 ≤ Real.log ((k+1 : ℕ) : ℝ) at hl
      linarith

end
end QueenBound

end

private def DenseShell : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
    let L := Nat.log 2 n
    let v := n / L ^ 60
    let k := n / L ^ 200
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n)),
      VR.card = v ∧ VC.card = v ∧ VM.card = v ∧ VP.card = v ∧
      (∀ r : Fin n, 12 * k ≤ (univ.filter fun c ↦ c ∈ VC ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ c : Fin n, 12 * k ≤ (univ.filter fun r ↦ r ∈ VR ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ m : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dp p ∈ VP).card) ∧
      (∀ u : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dm p ∈ VM).card)

private def InnerCore : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let s := n / (Nat.log 2 n) ^ 50; let k := n / (Nat.log 2 n) ^ 200
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∃ (BR BC VR VC : Finset (Fin n)) (BM BP VM VP : Finset (ZMod n)),
  VR ⊆ BR ∧ VC ⊆ BC ∧ VM ⊆ BM ∧ VP ⊆ BP ∧
  BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
  (∀ r ∉ BR, 12 * k ≤ (univ.filter fun c ↦ c ∈ VC ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
  (∀ c ∉ BC, 12 * k ≤ (univ.filter fun r ↦ r ∈ VR ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
  (∀ m ∉ BM, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dp p ∈ VP).card) ∧
  (∀ u ∉ BP, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dm p ∈ VM).card) ∧
  ∀ (XR XC : Finset (Fin n)) (XM XP : Finset (ZMod n)),
  BR \ VR ⊆ XR → XR ⊆ BR → BC \ VC ⊆ XC → XC ⊆ BC →
  BM \ VM ⊆ XM → XM ⊆ BM → BP \ VP ⊆ XP → XP ⊆ BP →
  s - 3 * k ≤ XR.card → XR.card = XC.card → XR.card = XM.card → XR.card = XP.card →
  (∑ m ∈ XM, m) = (∑ c ∈ XC, (c.val : ZMod n)) - (∑ r ∈ XR, (r.val : ZMod n)) →
  (∑ u ∈ XP, u) = (∑ c ∈ XC, (c.val : ZMod n)) + (∑ r ∈ XR, (r.val : ZMod n)) →
  (∑ m ∈ XM, m ^ 2) + (∑ u ∈ XP, u ^ 2) =
    2 * ((∑ r ∈ XR, (r.val : ZMod n) ^ 2) + (∑ c ∈ XC, (c.val : ZMod n) ^ 2)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  M.image Prod.fst = XR ∧ M.image Prod.snd = XC ∧ M.image dm = XM ∧ M.image dp = XP

private def FinishInside : Prop :=
  ∀ (n s k : ℕ) (B1 B2 V1 V2 : Finset (Fin n)) (B3 B4 V3 V4 : Finset (ZMod n)),
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  (n % 6 = 1 ∨ n % 6 = 5) → V1 ⊆ B1 → V2 ⊆ B2 → V3 ⊆ B3 → V4 ⊆ B4 →
  B1.card = s → B2.card = s → B3.card = s → B4.card = s →
  (∀ r ∉ B1, 12 * k ≤ (univ.filter fun c ↦ c ∈ V2 ∧ dm (r, c) ∈ V3 ∧ dp (r, c) ∈ V4).card) →
  (∀ c ∉ B2, 12 * k ≤ (univ.filter fun r ↦ r ∈ V1 ∧ dm (r, c) ∈ V3 ∧ dp (r, c) ∈ V4).card) →
  (∀ m ∉ B3, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ V1 ∧ p.2 ∈ V2 ∧ dp p ∈ V4).card) →
  (∀ u ∉ B4, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ V1 ∧ p.2 ∈ V2 ∧ dm p ∈ V3).card) →
  (∀ (X1 X2 : Finset (Fin n)) (X3 X4 : Finset (ZMod n)),
  B1 \ V1 ⊆ X1 → X1 ⊆ B1 → B2 \ V2 ⊆ X2 → X2 ⊆ B2 →
  B3 \ V3 ⊆ X3 → X3 ⊆ B3 → B4 \ V4 ⊆ X4 → X4 ⊆ B4 →
  s - 3 * k ≤ X1.card → X1.card = X2.card → X1.card = X3.card → X1.card = X4.card →
  (∑ m ∈ X3, m) = (∑ c ∈ X2, (c.val : ZMod n)) - (∑ r ∈ X1, (r.val : ZMod n)) →
  (∑ u ∈ X4, u) = (∑ c ∈ X2, (c.val : ZMod n)) + (∑ r ∈ X1, (r.val : ZMod n)) →
  (∑ m ∈ X3, m ^ 2) + (∑ u ∈ X4, u ^ 2) =
    2 * ((∑ r ∈ X1, (r.val : ZMod n) ^ 2) + (∑ c ∈ X2, (c.val : ZMod n) ^ 2)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  M.image Prod.fst = X1 ∧ M.image Prod.snd = X2 ∧ M.image dm = X3 ∧ M.image dp = X4) →
  ∀ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) →
  (∀ p ∈ M, p.1 ∉ B1 ∧ p.2 ∉ B2 ∧ dm p ∉ B3 ∧ dp p ∉ B4) → n ≤ M.card + s + k →
  ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ p ∈ M, σ p.1 = p.2

private def CoverOutside : Prop :=
  ∀ (n s k : ℕ) (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n)),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    Odd n →
    AR.card = s → AC.card = s → AM.card = s → AP.card = s →
    UR ⊆ AR → UC ⊆ AC → UM ⊆ AM → UP ⊆ AP →
    (∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) →
    (∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) →
    (∀ m ∉ AM, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card) →
    (∀ u ∉ AP, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card) →
    ∀ M : Finset (Fin n × Fin n),
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) →
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) →
      n ≤ M.card + s + k →
      ∃ Q : Finset (Fin n × Fin n),
        M ⊆ Q ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
        (∀ q ∈ Q, q.1 ∉ AR \ UR ∧ q.2 ∉ AC \ UC ∧ dm q ∉ AM \ UM ∧ dp q ∉ AP \ UP) ∧
        (∀ r ∉ AR, ∃ q ∈ Q, q.1 = r) ∧ (∀ c ∉ AC, ∃ q ∈ Q, q.2 = c) ∧
        (∀ m ∉ AM, ∃ q ∈ Q, dm q = m) ∧ (∀ u ∉ AP, ∃ q ∈ Q, dp q = u) ∧
        Q.card ≤ n - s + 3 * k

private def Reserve : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
    let s := n / (Nat.log 2 n) ^ 2
    let k := n / (Nat.log 2 n) ^ 8
    let Δ := n / (Nat.log 2 n) ^ 40
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n)) (D : ℕ),
      let av := fun p : Fin n × Fin n ↦ p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
      UR ⊆ AR ∧ UC ⊆ AC ∧ UM ⊆ AM ∧ UP ⊆ AP ∧
      AR.card = s ∧ AC.card = s ∧ AM.card = s ∧ AP.card = s ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
      (∀ r ∉ AR, let d := (univ.filter fun c : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := (univ.filter fun r : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ m ∉ AM, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dm p = m).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dp p = u).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) ∧
      (∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) ∧
      (∀ m ∉ AM, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card) ∧
      (∀ u ∉ AP, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card) ∧
      ∀ Q : Finset (Fin n × Fin n),
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) →
        (∀ q ∈ Q, q.1 ∉ AR \ UR ∧ q.2 ∉ AC \ UC ∧ dm q ∉ AM \ UM ∧ dp q ∉ AP \ UP) →
        (∀ r ∉ AR, ∃ q ∈ Q, q.1 = r) → (∀ c ∉ AC, ∃ q ∈ Q, q.2 = c) →
        (∀ m ∉ AM, ∃ q ∈ Q, dm q = m) → (∀ u ∉ AP, ∃ q ∈ Q, dp q = u) →
        Q.card ≤ n - s + 3 * k →
        ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ q ∈ Q, σ q.1 = q.2

section
-- Credit: @bigdegenenergy

/-
Probabilistic Existence of a Cover-Down Shell of Size `n / L^60`

Proves `DenseShell`:
for sufficiently large `n ≡ 1, 5 (mod 6)`, using independent Bernoulli weights with parameter
`p = v / (4 * n)` (`v = n / L^60`, `k = n / L^200`), the upper tail on each part size and the
lower tail on each of the `4 * n` cover-down degrees sum to strictly less than `1`, yielding
subsets of cardinality at most `v` with all cover-down degrees at least `12 * k`, which are
then padded to exact cardinality `v`.
-/

namespace ShellSampling

open Filter Topology Finset Green97
open scoped BigOperators

private def toZ {n : ℕ} (i : Fin n) : ZMod n := (i.val : ZMod n)

private def ofZ {n : ℕ} [NeZero n] (x : ZMod n) : Fin n := ⟨x.val, ZMod.val_lt x⟩

private lemma toZ_ofZ {n : ℕ} [NeZero n] (x : ZMod n) : toZ (ofZ x) = x :=
  ZMod.natCast_zmod_val x

private lemma ofZ_toZ {n : ℕ} [NeZero n] (i : Fin n) : ofZ (toZ i) = i :=
  Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private def equivFinZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun := toZ
  invFun := ofZ
  left_inv := ofZ_toZ
  right_inv := toZ_ofZ

private def w {n : ℕ} (p : ℝ) (f : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if f i then p else 1 - p

private lemma w_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Fin n → Bool) :
    0 ≤ w p f := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases f i <;> simp <;> linarith

private lemma sum_prod_bool {n : ℕ} (g : Fin n → Bool → ℝ) :
    (∑ f : Fin n → Bool, ∏ i : Fin n, g i (f i)) = ∏ i : Fin n, (g i true + g i false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]

private lemma sum_w_eq_one {n : ℕ} (p : ℝ) : ∑ f : Fin n → Bool, w p f = 1 := by
  unfold w
  rw [sum_prod_bool (fun _ b ↦ if b then p else 1 - p)]
  simp

private def equivComp {n : ℕ} (π : Fin n ≃ Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun f := f ∘ π
  invFun f := f ∘ π.symm
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp

private lemma w_comp {n : ℕ} (p : ℝ) (π : Fin n ≃ Fin n) (f : Fin n → Bool) :
    w p (f ∘ π) = w p f :=
  Equiv.prod_comp π (fun i ↦ if f i then p else 1 - p)

private def cardTrue {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ f i = true).card

private lemma prod_ite_const_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ) :
    (∏ i : α, if P i then c else (1 : ℝ)) = c ^ (univ.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_w_mul_two_pow {n : ℕ} (p : ℝ) :
    (∑ f : Fin n → Bool, w p f * (2 : ℝ) ^ cardTrue f) = (1 + p) ^ n := by
  have hterm : ∀ f : Fin n → Bool,
      w p f * (2 : ℝ) ^ cardTrue f = ∏ i : Fin n, if f i then 2 * p else 1 - p := by
    intro f
    unfold w cardTrue
    rw [← prod_ite_const_one (fun i : Fin n ↦ f i = true) (2 : ℝ)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases f i <;> simp <;> ring
  simp_rw [hterm]
  rw [sum_prod_bool (fun _ b ↦ if b then 2 * p else 1 - p)]
  simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : 2 * p + (1 - p) = 1 + p := by ring
  simp [h1]

private lemma upper_tail_one {n v : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ f : Fin n → Bool, if v < cardTrue f then w p f else 0) ≤
      (1 + p) ^ n / (2 : ℝ) ^ v := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  rw [le_div_iff₀ h2pos, Finset.sum_mul]
  calc (∑ f : Fin n → Bool, (if v < cardTrue f then w p f else 0) * (2 : ℝ) ^ v)
      ≤ ∑ f : Fin n → Bool, w p f * (2 : ℝ) ^ cardTrue f := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        split_ifs with h
        · refine mul_le_mul_of_nonneg_left ?_ (w_nonneg hp0 hp1 f)
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt h)
        · rw [zero_mul]
          exact mul_nonneg (w_nonneg hp0 hp1 f) (by positivity)
    _ = (1 + p) ^ n := sum_w_mul_two_pow p

private def equivTriple (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool × Bool) where
  toFun t i := (t.1 i, t.2.1 i, t.2.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private def countTriples {n : ℕ} (π₁ π₂ π₃ : Fin n ≃ Fin n)
    (f₁ f₂ f₃ : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ f₁ (π₁ i) = true ∧ f₂ (π₂ i) = true ∧ f₃ (π₃ i) = true).card

private lemma sum_w3_half_pow_id {n : ℕ} (p : ℝ) :
    (∑ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 *
        (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2) =
      (1 - p ^ 3 / 2) ^ n := by
  let G : Bool × Bool × Bool → ℝ := fun b ↦
    (if b.1 then p else 1 - p) * (if b.2.1 then p else 1 - p) * (if b.2.2 then p else 1 - p) *
      (if b.1 = true ∧ b.2.1 = true ∧ b.2.2 = true then (1 / 2 : ℝ) else 1)
  have hterm : ∀ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 *
        (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2 =
      ∏ i : Fin n, G (equivTriple n t i) := by
    intro t
    have hcard : countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2 =
        (univ.filter fun i : Fin n ↦ t.1 i = true ∧ t.2.1 i = true ∧ t.2.2 i = true).card := rfl
    rw [hcard, ← prod_ite_const_one
      (fun i : Fin n ↦ t.1 i = true ∧ t.2.1 i = true ∧ t.2.2 i = true) (1 / 2 : ℝ)]
    unfold w
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (equivTriple n) (fun F : Fin n → Bool × Bool × Bool ↦ ∏ i : Fin n, G (F i))]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool × Bool × Bool) ↦ G b)]
  have hG : (∑ b : Bool × Bool × Bool, G b) = 1 - p ^ 3 / 2 := by
    simp [G, Fintype.sum_prod_type]
    ring
  simp_rw [hG]
  simp

private lemma sum_w3_half_pow {n : ℕ} (p : ℝ) (π₁ π₂ π₃ : Fin n ≃ Fin n) :
    (∑ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 *
        (1 / 2 : ℝ) ^ countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2) =
      (1 - p ^ 3 / 2) ^ n := by
  let e : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
    Equiv.prodCongr (equivComp π₁) (Equiv.prodCongr (equivComp π₂) (equivComp π₃))
  have hrew : ∀ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 * (1 / 2 : ℝ) ^ countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2 =
      w p (e t).1 * w p (e t).2.1 * w p (e t).2.2 *
        (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
          (e t).1 (e t).2.1 (e t).2.2 := by
    intro t
    have h1 : w p (e t).1 = w p t.1 := w_comp p π₁ t.1
    have h2 : w p (e t).2.1 = w p t.2.1 := w_comp p π₂ t.2.1
    have h3 : w p (e t).2.2 = w p t.2.2 := w_comp p π₃ t.2.2
    rw [h1, h2, h3]
    rfl
  simp_rw [hrew]
  rw [Equiv.sum_comp e (fun t ↦ w p t.1 * w p t.2.1 * w p t.2.2 *
    (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2)]
  exact sum_w3_half_pow_id p

private lemma lower_tail_triple {n M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π₁ π₂ π₃ : Fin n ≃ Fin n) :
    (∑ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      if countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2 < M
      then w p t.1 * w p t.2.1 * w p t.2.2 else 0) ≤
      (2 : ℝ) ^ M * (1 - p ^ 3 / 2) ^ n := by
  rw [← sum_w3_half_pow p π₁ π₂ π₃, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hw : 0 ≤ w p t.1 * w p t.2.1 * w p t.2.2 :=
    mul_nonneg (mul_nonneg (w_nonneg hp0 hp1 t.1) (w_nonneg hp0 hp1 t.2.1))
      (w_nonneg hp0 hp1 t.2.2)
  split_ifs with h
  · set c := countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ c := by
      have hle : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ c :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt h)
      have h1 : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by
        rw [← mul_pow]; norm_num
      linarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M)]
    calc w p t.1 * w p t.2.1 * w p t.2.2
        = (w p t.1 * w p t.2.1 * w p t.2.2) * 1 := (mul_one _).symm
      _ ≤ (w p t.1 * w p t.2.1 * w p t.2.2) * ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left hpow hw
      _ = (2 : ℝ) ^ M * (w p t.1 * w p t.2.1 * w p t.2.2 * (1 / 2 : ℝ) ^ c) := by ring
  · exact mul_nonneg (by positivity) (mul_nonneg hw (by positivity))

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : (Real.exp (1 / 4 : ℝ)) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
    rw [hpow]; linarith [show (3 : ℝ) < (3 / 2 : ℝ) ^ 4 by norm_num]
  by_contra hgt
  push Not at hgt
  have hge : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) 4
  linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma eventually_scale_bound :
    ∀ᶠ n : ℕ in atTop,
      12 ≤ Nat.log 2 n ∧ 4096 * (Nat.log 2 n) ^ 180 * (Nat.log 2 n + 1) ≤ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 181 (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 181 / (2 : ℝ) ^ m < 1 / 10000 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine Filter.eventually_atTop.mpr ⟨2 ^ max M 12, fun n hn ↦ ?_⟩
  have hL_ge : max M 12 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  have hL12 : 12 ≤ Nat.log 2 n := le_trans (le_max_right M 12) hL_ge
  have hLM : M ≤ Nat.log 2 n := le_trans (le_max_left M 12) hL_ge
  refine ⟨hL12, ?_⟩
  set L := Nat.log 2 n
  have hratio := hM L hLM
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hL181 : (L : ℝ) ^ 181 * 10000 < (2 : ℝ) ^ L := by
    have h1 := (div_lt_iff₀ h2L_pos).mp hratio
    linarith
  have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  have h2Ln : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    have hpos : n ≠ 0 := by
      have : 1 ≤ 2 ^ max M 12 := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast Nat.pow_log_le_self 2 hpos
  have hreal : (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1) ≤ (n : ℝ) := by
    have hstep1 : (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1) ≤ (8192 : ℝ) * (L : ℝ) ^ 181 := by
      have hpow_nn : (0 : ℝ) ≤ (L : ℝ) ^ 180 := by positivity
      calc (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1)
          ≤ (4096 : ℝ) * (L : ℝ) ^ 180 * (2 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = (8192 : ℝ) * (L : ℝ) ^ 181 := by ring
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) ^ 181 := by positivity
    linarith
  exact_mod_cast hreal

private lemma exists_shell_of_bounds {n : ℕ} (hodd : Odd n)
    (hL12 : 12 ≤ Nat.log 2 n)
    (hscale : 4096 * (Nat.log 2 n) ^ 180 * (Nat.log 2 n + 1) ≤ n) :
    let L := Nat.log 2 n
    let v := n / L ^ 60
    let k := n / L ^ 200
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n)),
      VR.card = v ∧ VC.card = v ∧ VM.card = v ∧ VP.card = v ∧
      (∀ r : Fin n, 12 * k ≤ (univ.filter fun c ↦ c ∈ VC ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ c : Fin n, 12 * k ≤ (univ.filter fun r ↦ r ∈ VR ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ m : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dp p ∈ VP).card) ∧
      (∀ u : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dm p ∈ VM).card) := by
  dsimp only
  set L := Nat.log 2 n
  set v := n / L ^ 60
  set k := n / L ^ 200
  have hn_pos : 0 < n := by rcases hodd with ⟨m, rfl⟩; omega
  have : NeZero n := ⟨by omega⟩
  have h2u : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  rcases h2u with ⟨u2, hu2⟩
  let inv2 : ZMod n := ((u2⁻¹ : (ZMod n)ˣ) : ZMod n)
  have h2inv : (2 : ZMod n) * inv2 = 1 := by
    change (2 : ZMod n) * ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) = 1
    rw [← hu2]
    exact Units.mul_inv u2
  have hL60_pos : 0 < L ^ 60 := by positivity
  have hL180_pos : 0 < L ^ 180 := by positivity
  have hL200_pos : 0 < L ^ 200 := by positivity
  have hL60_le_L180 : L ^ 60 ≤ L ^ 180 := Nat.pow_le_pow_right (by omega) (by omega)
  have hv_le_n : v ≤ n := Nat.div_le_self n _
  have hv_ge : 2048 * L ^ 120 * (L + 1) ≤ v := by
    refine (Nat.le_div_iff_mul_le hL60_pos).mpr ?_
    have hmul : 2048 * L ^ 120 * (L + 1) * L ^ 60 = 2048 * L ^ 180 * (L + 1) := by ring
    rw [hmul]
    exact le_trans (by nlinarith) hscale
  have hv16 : 16 ≤ v := by
    have h1 : 1 ≤ L ^ 120 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hv_half : (n : ℝ) / (2 * (L : ℝ) ^ 60) ≤ (v : ℝ) := by
    have hdiv : n < (v + 1) * L ^ 60 := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ n hL60_pos
    have hL60_le : 2 * L ^ 60 ≤ n := by nlinarith
    have h2v : n ≤ 2 * v * L ^ 60 := by
      have : 1 ≤ v := by omega
      have : (v + 1) * L ^ 60 ≤ 2 * v * L ^ 60 := by nlinarith
      omega
    have h2v_r : (n : ℝ) ≤ (v : ℝ) * (2 * (L : ℝ) ^ 60) := by
      have : (n : ℝ) ≤ ((2 * v * L ^ 60 : ℕ) : ℝ) := by exact_mod_cast h2v
      push_cast at this
      linarith
    exact (div_le_iff₀ (by positivity)).mpr h2v_r
  let p : ℝ := (v : ℝ) / (4 * (n : ℝ))
  have hp0 : 0 ≤ p := by positivity
  have hp14 : p ≤ 1 / 4 := by
    have hvn : (v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hv_le_n
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show p = (v : ℝ) / (4 * (n : ℝ)) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp1 : p ≤ 1 := by linarith
  have hp_lo : 1 / (8 * (L : ℝ) ^ 60) ≤ p := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    calc 1 / (8 * (L : ℝ) ^ 60)
        = ((n : ℝ) / (2 * (L : ℝ) ^ 60)) / (4 * (n : ℝ)) := by field_simp [hn_r.ne']; ring
      _ ≤ (v : ℝ) / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hv_half (by positivity)
  -- Bijections for each of the 4 cover-down directions
  let eFZ := equivFinZMod n
  let πR_C (r : Fin n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πR_M (r : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.subRight (toZ r)).trans eFZ.symm)
  let πR_P (r : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.addRight (toZ r)).trans eFZ.symm)
  let πC_R (c : Fin n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πC_M (c : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.subLeft (toZ c)).trans eFZ.symm)
  let πC_P (c : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.addLeft (toZ c)).trans eFZ.symm)
  let mul2 : ZMod n ≃ ZMod n := {
    toFun := fun x ↦ 2 * x
    invFun := fun x ↦ inv2 * x
    left_inv := fun x ↦ by
      calc inv2 * (2 * x) = ((2 : ZMod n) * inv2) * x := by ring
        _ = 1 * x := by rw [h2inv]
        _ = x := one_mul x
    right_inv := fun x ↦ by
      calc 2 * (inv2 * x) = ((2 : ZMod n) * inv2) * x := by ring
        _ = 1 * x := by rw [h2inv]
        _ = x := one_mul x
  }
  let πM_R (m : ZMod n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πM_C (m : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.addLeft m).trans eFZ.symm)
  let πM_P (m : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans (mul2.trans ((Equiv.addLeft m).trans eFZ.symm))
  let πP_R (u : ZMod n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πP_C (u : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.subLeft u).trans eFZ.symm)
  let πP_M (u : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans (mul2.trans ((Equiv.subLeft u).trans eFZ.symm))
  -- Product space Ω = (Fin n → Bool)^4
  let Ω := (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)
  let W : Ω → ℝ := fun ω ↦ w p ω.1 * w p ω.2.1 * w p ω.2.2.1 * w p ω.2.2.2
  have hW_nn : ∀ ω : Ω, 0 ≤ W ω := fun ω ↦
    mul_nonneg (mul_nonneg (mul_nonneg (w_nonneg hp0 hp1 ω.1) (w_nonneg hp0 hp1 ω.2.1))
      (w_nonneg hp0 hp1 ω.2.2.1)) (w_nonneg hp0 hp1 ω.2.2.2)
  have hW_sum : ∑ ω : Ω, W ω = 1 := by
    simp only [Ω, W, Fintype.sum_prod_type, ← Finset.mul_sum, sum_w_eq_one, mul_one]
  -- Upper tail numeric bound: (1 + p)^n / 2^v < 1 / 16
  have hupper_num : (1 + p) ^ n / (2 : ℝ) ^ v < 1 / 16 := by
    have h1 : (1 + p) ^ n ≤ Real.exp ((v : ℝ) / 4) := by
      have hle : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      calc (1 + p) ^ n
          ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (by linarith) hle n
        _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
        _ = Real.exp ((v : ℝ) / 4) := by
            congr 1
            have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
            simp only [p]; field_simp [hn_r.ne']
    have h2 : Real.exp ((v : ℝ) / 4) / (2 : ℝ) ^ v ≤ (3 / 4 : ℝ) ^ v := by
      have hexp : Real.exp ((v : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ v := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ v
      linarith [exp_quarter_le]
    have h3 : (3 / 4 : ℝ) ^ v ≤ (3 / 4 : ℝ) ^ 16 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hv16
    have h4 : (3 / 4 : ℝ) ^ 16 < (1 / 16 : ℝ) := by norm_num
    calc (1 + p) ^ n / (2 : ℝ) ^ v
        ≤ Real.exp ((v : ℝ) / 4) / (2 : ℝ) ^ v := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (3 / 4 : ℝ) ^ v := h2
      _ ≤ (3 / 4 : ℝ) ^ 16 := h3
      _ < 1 / 16 := h4
  -- Lower tail numeric bound: 4 * n * (2^(12*k) * (1 - p^3/2)^n) < 1 / 2
  have h1sub_nn : 0 ≤ 1 - p ^ 3 / 2 := by
    have : p ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hp0 hp14 3
    linarith [show (1 / 4 : ℝ) ^ 3 / 2 ≤ 1 by norm_num]
  have hlower_one : (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n ≤
      Real.exp (-(2 * ((L : ℝ) + 1))) := by
    have h2pow : (2 : ℝ) ^ (12 * k) ≤ Real.exp ((12 * k : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ (12 * k)
          ≤ (Real.exp 1) ^ (12 * k) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = Real.exp (((12 * k : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((12 * k : ℕ) : ℝ) := by rw [mul_one]
    have h1sub : (1 - p ^ 3 / 2) ^ n ≤ Real.exp (-((n : ℝ) * (p ^ 3 / 2))) := by
      have hle : 1 - p ^ 3 / 2 ≤ Real.exp (-(p ^ 3 / 2)) := by
        linarith [Real.add_one_le_exp (-(p ^ 3 / 2))]
      calc (1 - p ^ 3 / 2) ^ n
          ≤ (Real.exp (-(p ^ 3 / 2))) ^ n := pow_le_pow_left₀ h1sub_nn hle n
        _ = Real.exp ((n : ℝ) * (-(p ^ 3 / 2))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-((n : ℝ) * (p ^ 3 / 2))) := by congr 1; ring
    have hexp_mul : Real.exp ((12 * k : ℕ) : ℝ) * Real.exp (-((n : ℝ) * (p ^ 3 / 2))) =
        Real.exp (((12 * k : ℕ) : ℝ) - (n : ℝ) * (p ^ 3 / 2)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hnp3 : (n : ℝ) / (1024 * (L : ℝ) ^ 180) ≤ (n : ℝ) * (p ^ 3 / 2) := by
      have hp3 : (1 / (8 * (L : ℝ) ^ 60)) ^ 3 ≤ p ^ 3 :=
        pow_le_pow_left₀ (by positivity) hp_lo 3
      have hsimp : (1 / (8 * (L : ℝ) ^ 60)) ^ 3 / 2 = 1 / (1024 * (L : ℝ) ^ 180) := by
        ring
      calc (n : ℝ) / (1024 * (L : ℝ) ^ 180)
          = (n : ℝ) * (1 / (1024 * (L : ℝ) ^ 180)) := by ring
        _ = (n : ℝ) * ((1 / (8 * (L : ℝ) ^ 60)) ^ 3 / 2) := by rw [hsimp]
        _ ≤ (n : ℝ) * (p ^ 3 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp3 (by norm_num)) (by positivity)
    have h12k : ((12 * k : ℕ) : ℝ) ≤ (n : ℝ) / (2048 * (L : ℝ) ^ 180) := by
      have hL20 : 24576 ≤ L ^ 20 := by
        have h1 : 12 ^ 20 ≤ L ^ 20 := Nat.pow_le_pow_left hL12 20
        have h2 : 24576 ≤ 12 ^ 20 := by norm_num
        omega
      have hk_mul : k * L ^ 200 ≤ n := Nat.div_mul_le_self n _
      have hnat : 12 * k * (2048 * L ^ 180) ≤ n := by
        have h1 : 12 * k * (2048 * L ^ 180) = k * (24576 * L ^ 180) := by ring
        have h2 : 24576 * L ^ 180 ≤ L ^ 20 * L ^ 180 := Nat.mul_le_mul_right _ hL20
        have h3 : L ^ 20 * L ^ 180 = L ^ 200 := by ring
        rw [h1]
        exact le_trans (Nat.mul_le_mul_left k (h3 ▸ h2)) hk_mul
      have hreal : ((12 * k : ℕ) : ℝ) * (2048 * (L : ℝ) ^ 180) ≤ (n : ℝ) := by
        have : ((12 * k * (2048 * L ^ 180) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        push_cast at this ⊢
        linarith
      exact (le_div_iff₀ (by positivity)).mpr hreal
    have hgap : 2 * ((L : ℝ) + 1) ≤ (n : ℝ) / (2048 * (L : ℝ) ^ 180) := by
      have hreal : (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1) ≤ (n : ℝ) := by
        have : ((4096 * L ^ 180 * (L + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hscale
        push_cast at this
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hdiff : ((12 * k : ℕ) : ℝ) - (n : ℝ) * (p ^ 3 / 2) ≤ -(2 * ((L : ℝ) + 1)) := by
      have : (n : ℝ) / (1024 * (L : ℝ) ^ 180) = 2 * ((n : ℝ) / (2048 * (L : ℝ) ^ 180)) := by ring
      linarith
    calc (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n
        ≤ Real.exp ((12 * k : ℕ) : ℝ) * Real.exp (-((n : ℝ) * (p ^ 3 / 2))) :=
          mul_le_mul h2pow h1sub (by positivity) (by positivity)
      _ = Real.exp (((12 * k : ℕ) : ℝ) - (n : ℝ) * (p ^ 3 / 2)) := hexp_mul
      _ ≤ Real.exp (-(2 * ((L : ℝ) + 1))) := Real.exp_le_exp.mpr hdiff
  have hlower_sum : 4 * (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) < 1 / 2 := by
    have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
    have h2_le : (2 : ℝ) ^ (L + 1) ≤ Real.exp ((L : ℝ) + 1) := by
      calc (2 : ℝ) ^ (L + 1)
          ≤ (Real.exp 1) ^ (L + 1) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = Real.exp (((L + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((L : ℝ) + 1) := by push_cast; rw [mul_one]
    have hexp_prod : Real.exp ((L : ℝ) + 1) * Real.exp (-(2 * ((L : ℝ) + 1))) =
        Real.exp (-((L : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_small : Real.exp (-((L : ℝ) + 1)) ≤ 1 / 1024 := by
      have h10 : (10 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show 10 ≤ L + 1 by omega)
      have h1 : Real.exp (-((L : ℝ) + 1)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (1024 : ℝ) ≤ Real.exp 10 := by
        calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 10
          _ = Real.exp ((10 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 10).symm
          _ = Real.exp 10 := by norm_num
      have h3 : Real.exp (-10) = (Real.exp 10)⁻¹ := Real.exp_neg 10
      calc Real.exp (-((L : ℝ) + 1))
          ≤ Real.exp (-10) := h1
        _ = (Real.exp 10)⁻¹ := h3
        _ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 1024 := by norm_num
    calc 4 * (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n)
        ≤ 4 * Real.exp ((L : ℝ) + 1) * Real.exp (-(2 * ((L : ℝ) + 1))) := by
          have h1 : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := le_trans hn_lt h2_le
          have h2 : 4 * (n : ℝ) ≤ 4 * Real.exp ((L : ℝ) + 1) := by linarith
          have hnn : 0 ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n :=
            mul_nonneg (by positivity) (pow_nonneg h1sub_nn n)
          exact mul_le_mul h2 hlower_one hnn (by positivity)
      _ = 4 * (Real.exp ((L : ℝ) + 1) * Real.exp (-(2 * ((L : ℝ) + 1)))) := by ring
      _ = 4 * Real.exp (-((L : ℝ) + 1)) := by rw [hexp_prod]
      _ ≤ 4 * (1 / 1024) := by linarith
      _ < 1 / 2 := by norm_num
  -- Union bound over all 4 size events and 4*n degree events on Ω
  let badW : Ω → ℝ := fun ω ↦
    (if v < cardTrue ω.1 then W ω else 0) +
    (if v < cardTrue ω.2.1 then W ω else 0) +
    (if v < cardTrue ω.2.2.1 then W ω else 0) +
    (if v < cardTrue ω.2.2.2 then W ω else 0) +
    (∑ r : Fin n, if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) +
    (∑ c : Fin n, if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) +
    (∑ m : ZMod n, if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0) +
    (∑ u : ZMod n, if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0)
  have hsum_bad1 : (∑ ω : Ω, if v < cardTrue ω.1 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 : Fin n → Bool,
        (∑ f2 : Fin n → Bool, ∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          if v < cardTrue f1 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        if v < cardTrue f1 then w p f1 else 0 := by
      intro f1
      split_ifs
      · simp only [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp_rw [hrew]
    exact upper_tail_one hp0 hp1
  have hsum_bad2 : (∑ ω : Ω, if v < cardTrue ω.2.1 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 f2 : Fin n → Bool,
        (∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          if v < cardTrue f2 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f1 * (if v < cardTrue f2 then w p f2 else 0) := by
      intro f1 f2
      split_ifs
      · simp only [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp only [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    exact upper_tail_one hp0 hp1
  have hsum_bad3 : (∑ ω : Ω, if v < cardTrue ω.2.2.1 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 f2 f3 : Fin n → Bool,
        (∑ f4 : Fin n → Bool,
          if v < cardTrue f3 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        (w p f1 * w p f2) * (if v < cardTrue f3 then w p f3 else 0) := by
      intro f1 f2 f3
      split_ifs
      · simp only [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp only [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, mul_one, one_mul]
    exact upper_tail_one hp0 hp1
  have hsum_bad4 : (∑ ω : Ω, if v < cardTrue ω.2.2.2 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if v < cardTrue f4 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        (w p f1 * w p f2 * w p f3) * (if v < cardTrue f4 then w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp only [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, mul_one, one_mul]
    exact upper_tail_one hp0 hp1
  have hsum_degR : ∀ r : Fin n,
      (∑ ω : Ω, if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro r
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πR_C r) (πR_M r) (πR_P r)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if countTriples (πR_C r) (πR_M r) (πR_P r) f2 f3 f4 < 12 * k
          then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f1 * (if countTriples (πR_C r) (πR_M r) (πR_P r) f2 f3 f4 < 12 * k
          then w p f2 * w p f3 * w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    exact hlt
  have hsum_degC : ∀ c : Fin n,
      (∑ ω : Ω, if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro c
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πC_R c) (πC_M c) (πC_P c)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
          then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f2 * (if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
          then w p f1 * w p f3 * w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp_rw [hrew]
    have hswap : ∀ f1 : Fin n → Bool,
        (∑ f2 : Fin n → Bool, ∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          w p f2 * (if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
            then w p f1 * w p f3 * w p f4 else 0)) =
        ∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
            then w p f1 * w p f3 * w p f4 else 0 := by
      intro f1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    simp_rw [hswap]
    exact hlt
  have hsum_degM : ∀ m : ZMod n,
      (∑ ω : Ω, if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro m
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πM_R m) (πM_C m) (πM_P m)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
          then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f3 * (if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
          then w p f1 * w p f2 * w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp_rw [hrew]
    have hswap : ∀ f1 f2 : Fin n → Bool,
        (∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          w p f3 * (if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
            then w p f1 * w p f2 * w p f4 else 0)) =
        ∑ f4 : Fin n → Bool,
          if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
            then w p f1 * w p f2 * w p f4 else 0 := by
      intro f1 f2
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    simp_rw [hswap]
    exact hlt
  have hsum_degP : ∀ u : ZMod n,
      (∑ ω : Ω, if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro u
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πP_R u) (πP_C u) (πP_M u)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 : Fin n → Bool,
        (∑ f4 : Fin n → Bool,
          if countTriples (πP_R u) (πP_C u) (πP_M u) f1 f2 f3 < 12 * k
            then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        if countTriples (πP_R u) (πP_C u) (πP_M u) f1 f2 f3 < 12 * k
          then w p f1 * w p f2 * w p f3 else 0 := by
      intro f1 f2 f3
      split_ifs
      · simp_rw [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp_rw [hrew]
    exact hlt
  have hbad_lt_one : ∑ ω : Ω, badW ω < 1 := by
    simp only [badW, Finset.sum_add_distrib]
    have hR : (∑ ω : Ω, ∑ r : Fin n,
        if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ r : Fin n, ∑ ω : Ω,
            if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
          ≤ ∑ _r : Fin n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun r _ ↦ hsum_degR r
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp
    have hC : (∑ ω : Ω, ∑ c : Fin n,
        if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ c : Fin n, ∑ ω : Ω,
            if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
          ≤ ∑ _c : Fin n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun c _ ↦ hsum_degC c
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp
    have hM : (∑ ω : Ω, ∑ m : ZMod n,
        if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ m : ZMod n, ∑ ω : Ω,
            if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0)
          ≤ ∑ _m : ZMod n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun m _ ↦ hsum_degM m
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp [ZMod.card]
    have hP : (∑ ω : Ω, ∑ u : ZMod n,
        if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ u : ZMod n, ∑ ω : Ω,
            if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0)
          ≤ ∑ _u : ZMod n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun u _ ↦ hsum_degP u
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp [ZMod.card]
    linarith
  have hexists : ∃ ω : Ω,
      cardTrue ω.1 ≤ v ∧ cardTrue ω.2.1 ≤ v ∧ cardTrue ω.2.2.1 ≤ v ∧ cardTrue ω.2.2.2 ≤ v ∧
      (∀ r : Fin n, 12 * k ≤ countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2) ∧
      (∀ c : Fin n, 12 * k ≤ countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2) ∧
      (∀ m : ZMod n, 12 * k ≤ countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2) ∧
      (∀ u : ZMod n, 12 * k ≤ countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1) := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ ω : Ω, W ω ≤ ∑ ω : Ω, badW ω := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hw0 := hW_nn ω
      have hterm_nn : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then W ω else 0 := by
        intro P _; split_ifs <;> linarith
      have hsR_nn : 0 ≤ ∑ r : Fin n,
          if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun r _ ↦ hterm_nn _
      have hsC_nn : 0 ≤ ∑ c : Fin n,
          if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun c _ ↦ hterm_nn _
      have hsM_nn : 0 ≤ ∑ m : ZMod n,
          if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun m _ ↦ hterm_nn _
      have hsP_nn : 0 ≤ ∑ u : ZMod n,
          if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun u _ ↦ hterm_nn _
      have h1_nn := hterm_nn (v < cardTrue ω.1)
      have h2_nn := hterm_nn (v < cardTrue ω.2.1)
      have h3_nn := hterm_nn (v < cardTrue ω.2.2.1)
      have h4_nn := hterm_nn (v < cardTrue ω.2.2.2)
      by_cases h1 : cardTrue ω.1 ≤ v
      · by_cases h2 : cardTrue ω.2.1 ≤ v
        · by_cases h3 : cardTrue ω.2.2.1 ≤ v
          · by_cases h4 : cardTrue ω.2.2.2 ≤ v
            · by_cases hR : ∀ r : Fin n, 12 * k ≤ countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2
              · by_cases hC : ∀ c : Fin n, 12 * k ≤ countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2
                · by_cases hM : ∀ m : ZMod n, 12 * k ≤ countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2
                  · rcases hnone ω h1 h2 h3 h4 hR hC hM with ⟨u, hu⟩
                    have hleP : W ω ≤ ∑ u' : ZMod n,
                        if countTriples (πP_R u') (πP_C u') (πP_M u') ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0 := by
                      have hmem := Finset.single_le_sum (f := fun u' : ZMod n ↦
                        if countTriples (πP_R u') (πP_C u') (πP_M u') ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0)
                        (fun u' _ ↦ hterm_nn _) (Finset.mem_univ u)
                      rwa [if_pos hu] at hmem
                    dsimp only [badW]; linarith
                  · push Not at hM; rcases hM with ⟨m, hm⟩
                    have hleM : W ω ≤ ∑ m' : ZMod n,
                        if countTriples (πM_R m') (πM_C m') (πM_P m') ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0 := by
                      have hmem := Finset.single_le_sum (f := fun m' : ZMod n ↦
                        if countTriples (πM_R m') (πM_C m') (πM_P m') ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0)
                        (fun m' _ ↦ hterm_nn _) (Finset.mem_univ m)
                      rwa [if_pos hm] at hmem
                    dsimp only [badW]; linarith
                · push Not at hC; rcases hC with ⟨c, hc⟩
                  have hleC : W ω ≤ ∑ c' : Fin n,
                      if countTriples (πC_R c') (πC_M c') (πC_P c') ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 := by
                    have hmem := Finset.single_le_sum (f := fun c' : Fin n ↦
                      if countTriples (πC_R c') (πC_M c') (πC_P c') ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
                      (fun c' _ ↦ hterm_nn _) (Finset.mem_univ c)
                    rwa [if_pos hc] at hmem
                  dsimp only [badW]; linarith
              · push Not at hR; rcases hR with ⟨r, hr⟩
                have hleR : W ω ≤ ∑ r' : Fin n,
                    if countTriples (πR_C r') (πR_M r') (πR_P r') ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 := by
                  have hmem := Finset.single_le_sum (f := fun r' : Fin n ↦
                    if countTriples (πR_C r') (πR_M r') (πR_P r') ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
                    (fun r' _ ↦ hterm_nn _) (Finset.mem_univ r)
                  rwa [if_pos hr] at hmem
                dsimp only [badW]; linarith
            · have hlt : v < cardTrue ω.2.2.2 := by omega
              dsimp only [badW]; rw [if_pos hlt]; linarith
          · have hlt : v < cardTrue ω.2.2.1 := by omega
            dsimp only [badW]; rw [if_pos hlt]; linarith
        · have hlt : v < cardTrue ω.2.1 := by omega
          dsimp only [badW]; rw [if_pos hlt]; linarith
      · have hlt : v < cardTrue ω.1 := by omega
        dsimp only [badW]; rw [if_pos hlt]; linarith
    linarith [hW_sum, hbad_lt_one]
  rcases hexists with ⟨⟨fR, fC, fM, fP⟩, hfR, hfC, hfM, hfP, hdegR, hdegC, hdegM, hdegP⟩
  let VR0 : Finset (Fin n) := univ.filter fun i : Fin n ↦ fR i = true
  let VC0 : Finset (Fin n) := univ.filter fun i : Fin n ↦ fC i = true
  let VM0 : Finset (ZMod n) := univ.filter fun x : ZMod n ↦ fM (ofZ x) = true
  let VP0 : Finset (ZMod n) := univ.filter fun x : ZMod n ↦ fP (ofZ x) = true
  have hVM0_card : VM0.card = cardTrue fM := by
    refine Finset.card_bij (fun x _ ↦ ofZ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VM0] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      have := congrArg toZ hxy
      rwa [toZ_ofZ, toZ_ofZ] at this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VM0] at hi ⊢
      exact ⟨toZ i, by rwa [ofZ_toZ], ofZ_toZ i⟩
  have hVP0_card : VP0.card = cardTrue fP := by
    refine Finset.card_bij (fun x _ ↦ ofZ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VP0] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      have := congrArg toZ hxy
      rwa [toZ_ofZ, toZ_ofZ] at this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VP0] at hi ⊢
      exact ⟨toZ i, by rwa [ofZ_toZ], ofZ_toZ i⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VR0) hfR
      (by simpa [Finset.card_univ, Fintype.card_fin] using hv_le_n) with
    ⟨VR, hVR0, _, hVRc⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VC0) hfC
      (by simpa [Finset.card_univ, Fintype.card_fin] using hv_le_n) with
    ⟨VC, hVC0, _, hVCc⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VM0) (hVM0_card.symm ▸ hfM)
      (by simpa [Finset.card_univ, ZMod.card] using hv_le_n) with ⟨VM, hVM0, _, hVMc⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VP0) (hVP0_card.symm ▸ hfP)
      (by simpa [Finset.card_univ, ZMod.card] using hv_le_n) with ⟨VP, hVP0, _, hVPc⟩
  refine ⟨VR, VC, VM, VP, hVRc, hVCc, hVMc, hVPc, ?_, ?_, ?_, ?_⟩
  · intro r
    refine le_trans (hdegR r) ?_
    refine Finset.card_le_card fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, πR_C, πR_M, πR_P, eFZ,
      Equiv.refl_apply, Equiv.trans_apply, Equiv.subRight_apply, Equiv.addRight,
      equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hc ⊢
    exact ⟨hVC0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩),
      hVM0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.1⟩),
      hVP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2⟩)⟩
  · intro c
    refine le_trans (hdegC c) ?_
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, πC_R, πC_M, πC_P, eFZ,
      Equiv.refl_apply, Equiv.trans_apply, Equiv.subLeft_apply, Equiv.addLeft,
      equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hr ⊢
    exact ⟨hVR0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩),
      hVM0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩),
      hVP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩)⟩
  · intro m
    refine le_trans (hdegM m) ?_
    refine Finset.card_le_card_of_injOn (fun r ↦ (r, ofZ (m + toZ r))) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, πM_R, πM_C, πM_P,
        eFZ, mul2, Equiv.refl_apply, Equiv.trans_apply, Equiv.addLeft,
        equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hr ⊢
      have hdm : toZ (ofZ (m + toZ r)) - toZ r = m := by rw [toZ_ofZ]; ring
      have hdp : toZ (ofZ (m + toZ r)) + toZ r = m + 2 * toZ r := by rw [toZ_ofZ]; ring
      refine ⟨hdm, hVR0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩),
        hVC0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩), ?_⟩
      change toZ (ofZ (m + toZ r)) + toZ r ∈ VP
      rw [hdp]
      exact hVP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩)
    · intro r1 _ r2 _ hEq
      exact congrArg Prod.fst hEq
  · intro u
    refine le_trans (hdegP u) ?_
    refine Finset.card_le_card_of_injOn (fun r ↦ (r, ofZ (u - toZ r))) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, πP_R, πP_C, πP_M,
        eFZ, mul2, Equiv.refl_apply, Equiv.trans_apply, Equiv.subLeft_apply,
        equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hr ⊢
      have hdp : toZ (ofZ (u - toZ r)) + toZ r = u := by rw [toZ_ofZ]; ring
      have hdm : toZ (ofZ (u - toZ r)) - toZ r = u - 2 * toZ r := by rw [toZ_ofZ]; ring
      refine ⟨hdp, hVR0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩),
        hVC0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩), ?_⟩
      change toZ (ofZ (u - toZ r)) - toZ r ∈ VM
      rw [hdm]
      exact hVM0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩)
    · intro r1 _ r2 _ hEq
      exact congrArg Prod.fst hEq

theorem prove_H2 :
    DenseShell := by
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hsc : ∀ᶠ n : ℕ in toroidalDegrees,
      12 ≤ Nat.log 2 n ∧ 4096 * (Nat.log 2 n) ^ 180 * (Nat.log 2 n + 1) ≤ n :=
    Filter.Eventually.filter_mono inf_le_left eventually_scale_bound
  filter_upwards [hmod, hsc] with n hmodn ⟨hL12, hscale⟩
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  exact exists_shell_of_bounds hodd hL12 hscale

end ShellSampling

private theorem denseShell :
    DenseShell :=
  ShellSampling.prove_H2
end

section
-- Credit: @bigdegenenergy

/-
Deterministic Greedy Cover-Down and Zero-Defect Completion for Toroidal n-Queens

Proves `FinishInside`:
given `n ≡ 1, 5 (mod 6)`, a core reserve `(B1, B2, B3, B4)` of size `s` with cover-down shell
`(V1, V2, V3, V4)` of degree at least `12 * k` and zero-defect absorption, any toroidal matching
`M` avoiding `B` of size at least `n - s - k` greedily covers all vertices outside `B` into `V`
leaving a zero-defect uncovered core `(X1, X2, X3, X4)` of size at least `s - 3 * k`, which is
matched by absorption and glued into a full toroidal queens permutation extending `M`.
-/

namespace InnerCompletion

open Finset Green97
open scoped BigOperators

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) - (p.1.val : ZMod n)

private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) + (p.1.val : ZMod n)

private def IsMatch {n : ℕ} (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q

private lemma isMatch_insert {n : ℕ} {Q : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    (hQ : IsMatch Q)
    (hdisj : ∀ q ∈ Q, e.1 ≠ q.1 ∧ e.2 ≠ q.2 ∧ dm e ≠ dm q ∧ dp e ≠ dp q) :
    IsMatch (insert e Q) := by
  intro p hp q hq hne
  rcases mem_insert.mp hp with rfl | hpQ <;> rcases mem_insert.mp hq with rfl | hqQ
  · exact absurd rfl hne
  · exact hdisj q hqQ
  · have h := hdisj p hpQ
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact hQ p hpQ q hqQ hne

private lemma fin_zmod_inj {n : ℕ} [NeZero n] {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  apply Fin.ext
  have ha : ((a.val : ZMod n)).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have hb : ((b.val : ZMod n)).val = b.val := ZMod.val_natCast_of_lt b.isLt
  rw [← ha, ← hb, h]

private lemma two_mul_cancel_zmod {n : ℕ} (hodd : Odd n) {x y : ZMod n}
    (h : (2 : ZMod n) * x = (2 : ZMod n) * y) : x = y := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  exact hu.mul_left_cancel h

private lemma card_filter_le_one_of_subsingleton {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (h : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (s.filter P).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  exact h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2

private lemma card_filter_or3_le_three {α : Type*} [DecidableEq α]
    (s : Finset α) (P₁ P₂ P₃ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (h₁ : ∀ a ∈ s, ∀ b ∈ s, P₁ a → P₁ b → a = b)
    (h₂ : ∀ a ∈ s, ∀ b ∈ s, P₂ a → P₂ b → a = b)
    (h₃ : ∀ a ∈ s, ∀ b ∈ s, P₃ a → P₃ b → a = b) :
    (s.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card ≤ 3 := by
  have hsub : s.filter (fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x) ⊆
      (s.filter P₁) ∪ ((s.filter P₂) ∪ (s.filter P₃)) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxs, h1 | h2 | h3⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hxs, h1⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hxs, h2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hxs, h3⟩))
  calc (s.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card
      ≤ ((s.filter P₁) ∪ ((s.filter P₂) ∪ (s.filter P₃))).card := card_le_card hsub
    _ ≤ (s.filter P₁).card + ((s.filter P₂) ∪ (s.filter P₃)).card := card_union_le _ _
    _ ≤ (s.filter P₁).card + ((s.filter P₂).card + (s.filter P₃).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ 1 + (1 + 1) :=
        Nat.add_le_add (card_filter_le_one_of_subsingleton s P₁ h₁)
          (Nat.add_le_add (card_filter_le_one_of_subsingleton s P₂ h₂)
            (card_filter_le_one_of_subsingleton s P₃ h₃))
    _ = 3 := by norm_num

private lemma exists_unblocked {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Cand : Finset α) (E : Finset β) (bad : β → α → Prop)
    [∀ e, DecidablePred (bad e)]
    (hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3)
    (hcard : 3 * E.card < Cand.card) :
    ∃ x ∈ Cand, ∀ e ∈ E, ¬ bad e x := by
  classical
  by_contra hnone
  push Not at hnone
  have hsub : Cand ⊆ E.biUnion fun e ↦ Cand.filter (bad e) := by
    intro x hx
    rcases hnone x hx with ⟨e, he, hbe⟩
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hx, hbe⟩⟩
  have hle : Cand.card ≤ 3 * E.card := by
    calc Cand.card
        ≤ (E.biUnion fun e ↦ Cand.filter (bad e)).card := card_le_card hsub
      _ ≤ ∑ e ∈ E, (Cand.filter (bad e)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ E, 3 := sum_le_sum hbad
      _ = 3 * E.card := by simp [sum_const, mul_comm]
  omega

private lemma stage1_rows {n k : ℕ} [NeZero n]
    (AR AC _UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovR : ∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card)
    (M : Finset (Fin n × Fin n)) (hM : IsMatch M)
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (S : Finset (Fin n)) (hS_out : ∀ r ∈ S, r ∉ AR)
    (hS_uncov : ∀ r ∈ S, ∀ p ∈ M, p.1 ≠ r) (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E.card = S.card ∧ IsMatch (M ∪ E) ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ UP) ∧
      (∀ r ∈ S, ∃ e ∈ E, e.1 = r) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, rfl, by simpa using hM, by simp, by simp⟩
  | @insert r S' hrS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AR := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, p.1 ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by have := card_insert_of_notMem hrS'; omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hEcard, hME, hEprop, hEcov⟩
    have hr_out : r ∉ AR := hS_out r (mem_insert_self r S')
    let Cand : Finset (Fin n) :=
      univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovR r hr_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert r S').card = S'.card + 1 := card_insert_of_notMem hrS'
      omega
    let bad : (Fin n × Fin n) → Fin n → Prop :=
      fun e c ↦ e.2 = c ∨ dm e = dm (r, c) ∨ dp e = dp (r, c)
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun c ↦ e.2 = c) (fun c ↦ dm e = dm (r, c)) (fun c ↦ dp e = dp (r, c)) ?_ ?_ ?_
      · intro a _ b _ ha hb; exact ha.symm.trans hb
      · intro a _ b _ ha hb
        have h : dm (r, a) = dm (r, b) := ha.symm.trans hb
        dsimp only [dm] at h; exact fin_zmod_inj (sub_left_inj.mp h)
      · intro a _ b _ ha hb
        have h : dp (r, a) = dp (r, b) := ha.symm.trans hb
        dsimp only [dp] at h; exact fin_zmod_inj (add_right_cancel h)
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨c, hcCand, hcGood⟩
    rcases (mem_filter.mp hcCand).2 with ⟨hcUC, hdmUM, hdpUP⟩
    have hne_E : (r, c) ∉ E := fun hmem ↦ hrS' (hEprop (r, c) hmem).1
    have hdisj : ∀ q ∈ M ∪ E, (r, c).1 ≠ q.1 ∧ (r, c).2 ≠ q.2 ∧
        dm (r, c) ≠ dm q ∧ dp (r, c) ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨(hS_uncov r (mem_insert_self r S') q hqM).symm, ?_, ?_, ?_⟩
        · intro heq; exact hqav.2.1 (heq ▸ hUC hcUC)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hdmUM)
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hdpUP)
      · have hnb := hcGood q hqE
        have hqS' := (hEprop q hqE).1
        refine ⟨fun heq ↦ hrS' ((show r = q.1 from heq) ▸ hqS'), ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert (r, c) E, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hrS']
    · rw [union_insert]; exact isMatch_insert hME hdisj
    · intro e he
      rcases mem_insert.mp he with rfl | heE
      · exact ⟨mem_insert_self r S', hcUC, hdmUM, hdpUP⟩
      · have hp := hEprop e heE; exact ⟨mem_insert_of_mem hp.1, hp.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨(x, c), mem_insert_self _ _, rfl⟩
      · rcases hEcov x hxS' with ⟨e, heE, her⟩; exact ⟨e, mem_insert_of_mem heE, her⟩

private lemma stage2_cols {n k : ℕ} [NeZero n]
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovC : ∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card)
    (M E₁ : Finset (Fin n × Fin n)) (hME₁ : IsMatch (M ∪ E₁))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₁prop : ∀ e ∈ E₁, e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ UP) (hE₁card : E₁.card ≤ k)
    (S : Finset (Fin n)) (hS_out : ∀ c ∈ S, c ∉ AC)
    (hS_uncov : ∀ c ∈ S, ∀ p ∈ M, p.2 ≠ c) (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₁ ⊆ E ∧ E.card = E₁.card + S.card ∧ IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₁, e.1 ∈ UR ∧ e.2 ∈ S ∧ dm e ∈ UM ∧ dp e ∈ UP) ∧
      (∀ c ∈ S, ∃ e ∈ E, e.2 = c) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨E₁, Subset.refl _, by simp, hME₁, by simp, by simp⟩
  | @insert c S' hcS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AC := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, p.2 ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by have := card_insert_of_notMem hcS'; omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₁E, hEcard, hME, hEprop, hEcov⟩
    have hc_out : c ∉ AC := hS_out c (mem_insert_self c S')
    let Cand : Finset (Fin n) :=
      univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovC c hc_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert c S').card = S'.card + 1 := card_insert_of_notMem hcS'
      omega
    let bad : (Fin n × Fin n) → Fin n → Prop :=
      fun e r ↦ e.1 = r ∨ dm e = dm (r, c) ∨ dp e = dp (r, c)
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun r ↦ e.1 = r) (fun r ↦ dm e = dm (r, c)) (fun r ↦ dp e = dp (r, c)) ?_ ?_ ?_
      · intro a _ b _ ha hb; exact ha.symm.trans hb
      · intro a _ b _ ha hb
        have h : dm (a, c) = dm (b, c) := ha.symm.trans hb
        dsimp only [dm] at h; exact fin_zmod_inj (sub_right_inj.mp h)
      · intro a _ b _ ha hb
        have h : dp (a, c) = dp (b, c) := ha.symm.trans hb
        dsimp only [dp] at h; exact fin_zmod_inj (add_left_cancel h)
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨r, hrCand, hrGood⟩
    rcases (mem_filter.mp hrCand).2 with ⟨hrUR, hdmUM, hdpUP⟩
    have hne_cE : ∀ q ∈ E, q.2 ≠ c := by
      intro q hqE heq
      by_cases hq1 : q ∈ E₁
      · exact hc_out (heq ▸ hUC (hE₁prop q hq1).1)
      · exact hcS' (heq ▸ (hEprop q (Finset.mem_sdiff.mpr ⟨hqE, hq1⟩)).2.1)
    have hne_E : (r, c) ∉ E := fun hmem ↦ hne_cE (r, c) hmem rfl
    have hdisj : ∀ q ∈ M ∪ E, (r, c).1 ≠ q.1 ∧ (r, c).2 ≠ q.2 ∧
        dm (r, c) ≠ dm q ∧ dp (r, c) ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, (hS_uncov c (mem_insert_self c S') q hqM).symm, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hrUR)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hdmUM)
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hdpUP)
      · have hnb := hrGood q hqE
        refine ⟨?_, (hne_cE q hqE).symm, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert (r, c) E, Subset.trans hE₁E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hcS']; omega
    · rw [union_insert]; exact isMatch_insert hME hdisj
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heIns, heNot1⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hrUR, mem_insert_self c S', hdmUM, hdpUP⟩
      · have hp := hEprop e (Finset.mem_sdiff.mpr ⟨heE, heNot1⟩)
        exact ⟨hp.1, mem_insert_of_mem hp.2.1, hp.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨(r, x), mem_insert_self _ _, rfl⟩
      · rcases hEcov x hxS' with ⟨e, heE, hec⟩; exact ⟨e, mem_insert_of_mem heE, hec⟩

private lemma stage3_dminus {n k : ℕ} [NeZero n] (hodd : Odd n)
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovM : ∀ m ∉ AM, 12 * k ≤
      (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card)
    (M E₂ : Finset (Fin n × Fin n)) (hME₂ : IsMatch (M ∪ E₂))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₂prop : ∀ e ∈ E₂, dm e ∈ UM ∧ dp e ∈ UP) (hE₂card : E₂.card ≤ 2 * k)
    (S : Finset (ZMod n)) (hS_out : ∀ m ∈ S, m ∉ AM)
    (hS_uncov : ∀ m ∈ S, ∀ p ∈ M, dm p ≠ m) (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₂ ⊆ E ∧ E.card = E₂.card + S.card ∧ IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₂, e.1 ∈ UR ∧ e.2 ∈ UC ∧ dm e ∈ S ∧ dp e ∈ UP) ∧
      (∀ m ∈ S, ∃ e ∈ E, dm e = m) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨E₂, Subset.refl _, by simp, hME₂, by simp, by simp⟩
  | @insert m S' hmS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AM := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, dm p ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by have := card_insert_of_notMem hmS'; omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₂E, hEcard, hME, hEprop, hEcov⟩
    have hm_out : m ∉ AM := hS_out m (mem_insert_self m S')
    let Cand : Finset (Fin n × Fin n) :=
      univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovM m hm_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert m S').card = S'.card + 1 := card_insert_of_notMem hmS'
      omega
    let bad : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun e p ↦ e.1 = p.1 ∨ e.2 = p.2 ∨ dp e = dp p
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun p ↦ e.1 = p.1) (fun p ↦ e.2 = p.2) (fun p ↦ dp e = dp p) ?_ ?_ ?_
      · intro a ha b hb h1 h2
        have h1eq : a.1 = b.1 := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm] at hdm; rw [h1eq] at hdm
        exact Prod.ext h1eq (fin_zmod_inj (sub_left_inj.mp hdm))
      · intro a ha b hb h1 h2
        have h2eq : a.2 = b.2 := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm] at hdm; rw [h2eq] at hdm
        exact Prod.ext (fin_zmod_inj (sub_right_inj.mp hdm)) h2eq
      · intro a ha b hb h1 h2
        have hdp : dp a = dp b := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm, dp] at hdm hdp
        have h2c : (2 : ZMod n) * (a.2.val : ZMod n) = (2 : ZMod n) * (b.2.val : ZMod n) := by
          linear_combination hdm + hdp
        have h2eq : a.2 = b.2 := fin_zmod_inj (two_mul_cancel_zmod hodd h2c)
        rw [h2eq] at hdm
        exact Prod.ext (fin_zmod_inj (sub_right_inj.mp hdm)) h2eq
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨p, hpCand, hpGood⟩
    rcases (mem_filter.mp hpCand).2 with ⟨hpdm, hpUR, hpUC, hpUP⟩
    have hne_mE : ∀ q ∈ E, dm q ≠ m := by
      intro q hqE heq
      by_cases hq2 : q ∈ E₂
      · exact hm_out (heq ▸ hUM (hE₂prop q hq2).1)
      · exact hmS' (heq ▸ (hEprop q (Finset.mem_sdiff.mpr ⟨hqE, hq2⟩)).2.2.1)
    have hne_E : p ∉ E := fun hmem ↦ hne_mE p hmem hpdm
    have hdisj : ∀ q ∈ M ∪ E, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hpUR)
        · intro heq; exact hqav.2.1 (heq ▸ hUC hpUC)
        · rw [hpdm]; exact (hS_uncov m (mem_insert_self m S') q hqM).symm
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hpUP)
      · have hnb := hpGood q hqE
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · rw [hpdm]; exact (hne_mE q hqE).symm
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert p E, Subset.trans hE₂E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hmS']; omega
    · rw [union_insert]; exact isMatch_insert hME hdisj
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heIns, heNot2⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hpUR, hpUC, hpdm ▸ mem_insert_self m S', hpUP⟩
      · have hp := hEprop e (Finset.mem_sdiff.mpr ⟨heE, heNot2⟩)
        exact ⟨hp.1, hp.2.1, mem_insert_of_mem hp.2.2.1, hp.2.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨p, mem_insert_self _ _, hpdm⟩
      · rcases hEcov x hxS' with ⟨e, heE, hed⟩; exact ⟨e, mem_insert_of_mem heE, hed⟩

private lemma stage4_dplus {n k : ℕ} [NeZero n] (hodd : Odd n)
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovP : ∀ u ∉ AP, 12 * k ≤
      (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card)
    (M E₃ : Finset (Fin n × Fin n)) (hME₃ : IsMatch (M ∪ E₃))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₃prop : ∀ e ∈ E₃, dp e ∈ UP) (hE₃card : E₃.card ≤ 3 * k)
    (S : Finset (ZMod n)) (hS_out : ∀ u ∈ S, u ∉ AP)
    (hS_uncov : ∀ u ∈ S, ∀ p ∈ M, dp p ≠ u) (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₃ ⊆ E ∧ E.card = E₃.card + S.card ∧ IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₃, e.1 ∈ UR ∧ e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ S) ∧
      (∀ u ∈ S, ∃ e ∈ E, dp e = u) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨E₃, Subset.refl _, by simp, hME₃, by simp, by simp⟩
  | @insert u S' huS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AP := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, dp p ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by have := card_insert_of_notMem huS'; omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₃E, hEcard, hME, hEprop, hEcov⟩
    have hu_out : u ∉ AP := hS_out u (mem_insert_self u S')
    let Cand : Finset (Fin n × Fin n) :=
      univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM
    have hCand : 12 * k ≤ Cand.card := hcovP u hu_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert u S').card = S'.card + 1 := card_insert_of_notMem huS'
      omega
    let bad : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun e p ↦ e.1 = p.1 ∨ e.2 = p.2 ∨ dm e = dm p
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun p ↦ e.1 = p.1) (fun p ↦ e.2 = p.2) (fun p ↦ dm e = dm p) ?_ ?_ ?_
      · intro a ha b hb h1 h2
        have h1eq : a.1 = b.1 := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dp] at hdp; rw [h1eq] at hdp
        exact Prod.ext h1eq (fin_zmod_inj (add_right_cancel hdp))
      · intro a ha b hb h1 h2
        have h2eq : a.2 = b.2 := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dp] at hdp; rw [h2eq] at hdp
        exact Prod.ext (fin_zmod_inj (add_left_cancel hdp)) h2eq
      · intro a ha b hb h1 h2
        have hdm : dm a = dm b := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm, dp] at hdm hdp
        have h2c : (2 : ZMod n) * (a.2.val : ZMod n) = (2 : ZMod n) * (b.2.val : ZMod n) := by
          linear_combination hdm + hdp
        have h2eq : a.2 = b.2 := fin_zmod_inj (two_mul_cancel_zmod hodd h2c)
        rw [h2eq] at hdp
        exact Prod.ext (fin_zmod_inj (add_left_cancel hdp)) h2eq
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨p, hpCand, hpGood⟩
    rcases (mem_filter.mp hpCand).2 with ⟨hpdp, hpUR, hpUC, hpUM⟩
    have hne_uE : ∀ q ∈ E, dp q ≠ u := by
      intro q hqE heq
      by_cases hq3 : q ∈ E₃
      · exact hu_out (heq ▸ hUP (hE₃prop q hq3))
      · exact huS' (heq ▸ (hEprop q (Finset.mem_sdiff.mpr ⟨hqE, hq3⟩)).2.2.2)
    have hne_E : p ∉ E := fun hmem ↦ hne_uE p hmem hpdp
    have hdisj : ∀ q ∈ M ∪ E, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hpUR)
        · intro heq; exact hqav.2.1 (heq ▸ hUC hpUC)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hpUM)
        · rw [hpdp]; exact (hS_uncov u (mem_insert_self u S') q hqM).symm
      · have hnb := hpGood q hqE
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
        · rw [hpdp]; exact (hne_uE q hqE).symm
    refine ⟨insert p E, Subset.trans hE₃E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem huS']; omega
    · rw [union_insert]; exact isMatch_insert hME hdisj
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heIns, heNot3⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hpUR, hpUC, hpUM, hpdp ▸ mem_insert_self u S'⟩
      · have hp := hEprop e (Finset.mem_sdiff.mpr ⟨heE, heNot3⟩)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, mem_insert_of_mem hp.2.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨p, mem_insert_self _ _, hpdp⟩
      · rcases hEcov x hxS' with ⟨e, heE, hed⟩; exact ⟨e, mem_insert_of_mem heE, hed⟩

private lemma card_uncovered {α : Type*} [Fintype α] [DecidableEq α]
    {n s : ℕ} (hcardU : Fintype.card α = n)
    (A : Finset α) (hA : A.card = s)
    {β : Type*} [DecidableEq β] (M : Finset β) (f : β → α)
    (hinj : Set.InjOn f M) (hdisj : ∀ p ∈ M, f p ∉ A) :
    ((univ \ A) \ M.image f).card = n - s - M.card ∧ M.card + s ≤ n := by
  have hc1 : (univ \ A).card = n - s := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ A), card_univ, hcardU, hA]
  have hsub2 : M.image f ⊆ univ \ A := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨mem_univ _, hdisj p hp⟩
  have hfim : (M.image f).card = M.card := card_image_of_injOn hinj
  have hle : M.card ≤ n - s := by rw [← hfim, ← hc1]; exact card_le_card hsub2
  have hsle : s ≤ n := by rw [← hA, ← hcardU]; exact card_le_univ A
  refine ⟨?_, by omega⟩
  rw [card_sdiff, inter_eq_left.mpr hsub2, hc1, hfim]

private lemma sum_zmod_eq_zero {n : ℕ} [NeZero n] (hodd : Odd n) :
    (∑ x : ZMod n, x) = 0 := by
  have hneg : (∑ x : ZMod n, x) = ∑ x : ZMod n, -x := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun x ↦ by simp)
  rw [Finset.sum_neg_distrib] at hneg
  have h2 : (2 : ZMod n) * (∑ x : ZMod n, x) = (2 : ZMod n) * 0 := by
    linear_combination hneg
  exact two_mul_cancel_zmod hodd h2

private lemma sum_sq_zmod_eq_zero {n : ℕ} [NeZero n] (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    (∑ x : ZMod n, x ^ 2) = 0 := by
  have hodd : Odd n := by rcases hmod with h | h <;> exact ⟨n / 2, by omega⟩
  have hu2 : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  have hcop3 : Nat.Coprime 3 n :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)
  have hu3 : IsUnit (3 : ZMod n) := (ZMod.isUnit_iff_coprime 3 n).mpr hcop3
  let u2 := hu2.unit
  have hmul : (∑ x : ZMod n, x ^ 2) = ∑ x : ZMod n, ((2 : ZMod n) * x) ^ 2 := by
    refine (Fintype.sum_equiv u2.mulLeft (fun x ↦ ((2 : ZMod n) * x) ^ 2)
      (fun x ↦ x ^ 2) ?_).symm
    intro x
    change ((2 : ZMod n) * x) ^ 2 = ((u2 : ZMod n) * x) ^ 2
    simp [u2]
  have h4 : (∑ x : ZMod n, x ^ 2) = 4 * (∑ x : ZMod n, x ^ 2) := by
    conv_lhs => rw [hmul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have h3 : (3 : ZMod n) * (∑ x : ZMod n, x ^ 2) = (3 : ZMod n) * 0 := by
    linear_combination -h4
  exact hu3.mul_left_cancel h3

private lemma sum_fin_eq_sum_zmod {n : ℕ} [NeZero n] (g : ZMod n → ZMod n) :
    (∑ r : Fin n, g (r.val : ZMod n)) = ∑ x : ZMod n, g x := by
  have hbij : Function.Bijective (fun r : Fin n ↦ (r.val : ZMod n)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h ↦ fin_zmod_inj h, by simp⟩
  exact Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ ↦ rfl)

private lemma sum_compl_eq_neg {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [AddCommGroup R]
    (I : Finset α) (g : α → R) (htot : (∑ x : α, g x) = 0) :
    (∑ x ∈ univ \ I, g x) = - ∑ x ∈ I, g x := by
  have hadd : (∑ x ∈ univ \ I, g x) + (∑ x ∈ I, g x) = ∑ x : α, g x := by
    rw [Finset.sum_sdiff (subset_univ I)]
  rw [htot] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

theorem h4_proof :
    FinishInside := by
  intro n s k BR BC VR VC BM BP VM VP
  dsimp only
  intro hmod hVR hVC hVM hVP hBR hBC hBM hBP
    hcovR hcovC hcovM hcovP hAbs M hM hMav hMcard
  have hodd : Odd n := by rcases hmod with h | h <;> exact ⟨n / 2, by omega⟩
  have hn_pos : 0 < n := by rcases hodd with ⟨t, rfl⟩; omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hMatch : IsMatch M := hM
  -- Step 1: Greedy cover-down into (VR, VC, VM, VP)
  let LR : Finset (Fin n) := (univ \ BR) \ M.image Prod.fst
  let LC : Finset (Fin n) := (univ \ BC) \ M.image Prod.snd
  let LM : Finset (ZMod n) := (univ \ BM) \ M.image dm
  let LP : Finset (ZMod n) := (univ \ BP) \ M.image dp
  have hLR_info := card_uncovered (Fintype.card_fin n) BR hBR M Prod.fst
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).1 hEq)
    (fun p hp ↦ (hMav p hp).1)
  have hLC_info := card_uncovered (Fintype.card_fin n) BC hBC M Prod.snd
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.1 hEq)
    (fun p hp ↦ (hMav p hp).2.1)
  have hLM_info := card_uncovered (ZMod.card n) BM hBM M dm
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.2.1 hEq)
    (fun p hp ↦ (hMav p hp).2.2.1)
  have hLP_info := card_uncovered (ZMod.card n) BP hBP M dp
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.2.2 hEq)
    (fun p hp ↦ (hMav p hp).2.2.2)
  have hLR_card : LR.card = n - s - M.card := hLR_info.1
  have hLC_card : LC.card = n - s - M.card := hLC_info.1
  have hLM_card : LM.card = n - s - M.card := hLM_info.1
  have hLP_card : LP.card = n - s - M.card := hLP_info.1
  have hMs_le : M.card + s ≤ n := hLR_info.2
  have hk'_le : n - s - M.card ≤ k := by omega
  rcases stage1_rows BR BC VR VC BM BP VM VP hVC hVM hVP hcovR M hMatch hMav LR
    (fun r hr ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2)
    (fun r hr p hp hEq ↦ (Finset.mem_sdiff.mp hr).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₁, hE₁card, hME₁, hE₁prop, hE₁cov⟩
  rcases stage2_cols BR BC VR VC BM BP VM VP hVR hVC hVM hVP hcovC M E₁ hME₁ hMav
    (fun e he ↦ (hE₁prop e he).2) (by omega) LC
    (fun c hc ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2)
    (fun c hc p hp hEq ↦ (Finset.mem_sdiff.mp hc).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₂, hE₁₂, hE₂card, hME₂, hE₂prop, hE₂cov⟩
  have hE₂_mp : ∀ e ∈ E₂, dm e ∈ VM ∧ dp e ∈ VP := by
    intro e he
    by_cases he1 : e ∈ E₁
    · exact (hE₁prop e he1).2.2
    · exact (hE₂prop e (Finset.mem_sdiff.mpr ⟨he, he1⟩)).2.2
  rcases stage3_dminus hodd BR BC VR VC BM BP VM VP hVR hVC hVM hVP hcovM M E₂ hME₂ hMav
    hE₂_mp (by omega) LM
    (fun m hm ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2)
    (fun m hm p hp hEq ↦ (Finset.mem_sdiff.mp hm).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₃, hE₂₃, hE₃card, hME₃, hE₃prop, hE₃cov⟩
  have hE₃_p : ∀ e ∈ E₃, dp e ∈ VP := by
    intro e he
    by_cases he2 : e ∈ E₂
    · exact (hE₂_mp e he2).2
    · exact (hE₃prop e (Finset.mem_sdiff.mpr ⟨he, he2⟩)).2.2.2
  rcases stage4_dplus hodd BR BC VR VC BM BP VM VP hVR hVC hVM hVP hcovP M E₃ hME₃ hMav
    hE₃_p (by omega) LP
    (fun u hu ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2)
    (fun u hu p hp hEq ↦ (Finset.mem_sdiff.mp hu).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₄, hE₃₄, hE₄card, hME₄, hE₄prop, hE₄cov⟩
  let Q : Finset (Fin n × Fin n) := M ∪ E₄
  have hMQ : M ⊆ Q := subset_union_left
  have hQm : IsMatch Q := hME₄
  have hQav : ∀ q ∈ Q, q.1 ∉ BR \ VR ∧ q.2 ∉ BC \ VC ∧ dm q ∉ BM \ VM ∧ dp q ∉ BP \ VP := by
    intro q hq
    rcases mem_union.mp hq with hqM | hq4
    · have ha := hMav q hqM
      exact ⟨fun h ↦ ha.1 (Finset.mem_sdiff.mp h).1, fun h ↦ ha.2.1 (Finset.mem_sdiff.mp h).1,
        fun h ↦ ha.2.2.1 (Finset.mem_sdiff.mp h).1, fun h ↦ ha.2.2.2 (Finset.mem_sdiff.mp h).1⟩
    · by_cases hq1 : q ∈ E₁
      · have hp := hE₁prop q hq1
        have hr_out : q.1 ∉ BR := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.1).1).2
        exact ⟨fun h ↦ hr_out (Finset.mem_sdiff.mp h).1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.1,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.2⟩
      · by_cases hq2 : q ∈ E₂
        · have hp := hE₂prop q (Finset.mem_sdiff.mpr ⟨hq2, hq1⟩)
          have hc_out : q.2 ∉ BC := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.2.1).1).2
          exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hp.1, fun h ↦ hc_out (Finset.mem_sdiff.mp h).1,
            fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.2⟩
        · by_cases hq3 : q ∈ E₃
          · have hp := hE₃prop q (Finset.mem_sdiff.mpr ⟨hq3, hq2⟩)
            have hm_out : dm q ∉ BM := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.2.2.1).1).2
            exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hp.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.1,
              fun h ↦ hm_out (Finset.mem_sdiff.mp h).1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.2⟩
          · have hp := hE₄prop q (Finset.mem_sdiff.mpr ⟨hq4, hq3⟩)
            have hu_out : dp q ∉ BP := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.2.2.2).1).2
            exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hp.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.1,
              fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ hu_out (Finset.mem_sdiff.mp h).1⟩
  have hQr : ∀ r ∉ BR, ∃ q ∈ Q, q.1 = r := by
    intro r hr
    by_cases hcov : r ∈ M.image Prod.fst
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩; exact ⟨p, mem_union_left _ hp, rfl⟩
    · rcases hE₁cov r (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hr⟩, hcov⟩) with ⟨e, he1, her⟩
      exact ⟨e, mem_union_right _ (hE₃₄ (hE₂₃ (hE₁₂ he1))), her⟩
  have hQc : ∀ c ∉ BC, ∃ q ∈ Q, q.2 = c := by
    intro c hc
    by_cases hcov : c ∈ M.image Prod.snd
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩; exact ⟨p, mem_union_left _ hp, rfl⟩
    · rcases hE₂cov c (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hc⟩, hcov⟩) with ⟨e, he2, hec⟩
      exact ⟨e, mem_union_right _ (hE₃₄ (hE₂₃ he2)), hec⟩
  have hQdm : ∀ m ∉ BM, ∃ q ∈ Q, dm q = m := by
    intro m hm
    by_cases hcov : m ∈ M.image dm
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩; exact ⟨p, mem_union_left _ hp, rfl⟩
    · rcases hE₃cov m (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hm⟩, hcov⟩) with ⟨e, he3, hem⟩
      exact ⟨e, mem_union_right _ (hE₃₄ he3), hem⟩
  have hQdp : ∀ u ∉ BP, ∃ q ∈ Q, dp q = u := by
    intro u hu
    by_cases hcov : u ∈ M.image dp
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩; exact ⟨p, mem_union_left _ hp, rfl⟩
    · rcases hE₄cov u (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hu⟩, hcov⟩) with ⟨e, he4, heu⟩
      exact ⟨e, mem_union_right _ he4, heu⟩
  have hQcard : Q.card ≤ n - s + 3 * k := by
    calc (M ∪ E₄).card ≤ M.card + E₄.card := card_union_le M E₄
      _ = M.card + 4 * (n - s - M.card) := by omega
      _ ≤ n - s + 3 * k := by omega
  -- Step 2: Zero-defect uncovered core (XR, XC, XM, XP)
  classical
  let IR := Q.image Prod.fst
  let IC := Q.image Prod.snd
  let IM := Q.image dm
  let IP := Q.image dp
  let XR := univ \ IR
  let XC := univ \ IC
  let XM := univ \ IM
  let XP := univ \ IP
  have hIR_inj : Set.InjOn Prod.fst Q := fun p hp q hq hEq ↦ by_contra fun hne ↦ (hQm p hp q hq hne).1 hEq
  have hIC_inj : Set.InjOn Prod.snd Q := fun p hp q hq hEq ↦ by_contra fun hne ↦ (hQm p hp q hq hne).2.1 hEq
  have hIM_inj : Set.InjOn dm Q := fun p hp q hq hEq ↦ by_contra fun hne ↦ (hQm p hp q hq hne).2.2.1 hEq
  have hIP_inj : Set.InjOn dp Q := fun p hp q hq hEq ↦ by_contra fun hne ↦ (hQm p hp q hq hne).2.2.2 hEq
  have hIR_card : IR.card = Q.card := card_image_of_injOn hIR_inj
  have hIC_card : IC.card = Q.card := card_image_of_injOn hIC_inj
  have hIM_card : IM.card = Q.card := card_image_of_injOn hIM_inj
  have hIP_card : IP.card = Q.card := card_image_of_injOn hIP_inj
  have hXR_card : XR.card = n - Q.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hIR_card]
  have hXC_card : XC.card = n - Q.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hIC_card]
  have hXM_card : XM.card = n - Q.card := by
    rw [card_sdiff, inter_univ, card_univ, ZMod.card, hIM_card]
  have hXP_card : XP.card = n - Q.card := by
    rw [card_sdiff, inter_univ, card_univ, ZMod.card, hIP_card]
  have hXR_sub : XR ⊆ BR := by
    intro r hr; by_contra hrB
    rcases hQr r hrB with ⟨q, hq, rfl⟩
    exact (Finset.mem_sdiff.mp hr).2 (mem_image_of_mem _ hq)
  have hXC_sub : XC ⊆ BC := by
    intro c hc; by_contra hcB
    rcases hQc c hcB with ⟨q, hq, rfl⟩
    exact (Finset.mem_sdiff.mp hc).2 (mem_image_of_mem _ hq)
  have hXM_sub : XM ⊆ BM := by
    intro m hm; by_contra hmB
    rcases hQdm m hmB with ⟨q, hq, rfl⟩
    exact (Finset.mem_sdiff.mp hm).2 (mem_image_of_mem _ hq)
  have hXP_sub : XP ⊆ BP := by
    intro u hu; by_contra huB
    rcases hQdp u huB with ⟨q, hq, rfl⟩
    exact (Finset.mem_sdiff.mp hu).2 (mem_image_of_mem _ hq)
  have hBR_XR : BR \ VR ⊆ XR := by
    intro r hr
    refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun hrI ↦ ?_⟩
    rcases mem_image.mp hrI with ⟨q, hq, rfl⟩
    exact (hQav q hq).1 hr
  have hBC_XC : BC \ VC ⊆ XC := by
    intro c hc
    refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun hcI ↦ ?_⟩
    rcases mem_image.mp hcI with ⟨q, hq, rfl⟩
    exact (hQav q hq).2.1 hc
  have hBM_XM : BM \ VM ⊆ XM := by
    intro m hm
    refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun hmI ↦ ?_⟩
    rcases mem_image.mp hmI with ⟨q, hq, rfl⟩
    exact (hQav q hq).2.2.1 hm
  have hBP_XP : BP \ VP ⊆ XP := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨mem_univ _, fun huI ↦ ?_⟩
    rcases mem_image.mp huI with ⟨q, hq, rfl⟩
    exact (hQav q hq).2.2.2 hu
  have hsum1_z : (∑ x : ZMod n, x) = 0 := sum_zmod_eq_zero hodd
  have hsum2_z : (∑ x : ZMod n, x ^ 2) = 0 := sum_sq_zmod_eq_zero hmod
  have hsum1_f : (∑ r : Fin n, (r.val : ZMod n)) = 0 := by
    rw [sum_fin_eq_sum_zmod (fun x ↦ x), hsum1_z]
  have hsum2_f : (∑ r : Fin n, (r.val : ZMod n) ^ 2) = 0 := by
    rw [sum_fin_eq_sum_zmod (fun x ↦ x ^ 2), hsum2_z]
  have hsumXR : (∑ r ∈ XR, (r.val : ZMod n)) = - ∑ q ∈ Q, (q.1.val : ZMod n) := by
    rw [sum_compl_eq_neg IR _ hsum1_f, Finset.sum_image hIR_inj]
  have hsumXC : (∑ c ∈ XC, (c.val : ZMod n)) = - ∑ q ∈ Q, (q.2.val : ZMod n) := by
    rw [sum_compl_eq_neg IC _ hsum1_f, Finset.sum_image hIC_inj]
  have hsumXM : (∑ m ∈ XM, m) = - ∑ q ∈ Q, dm q := by
    rw [sum_compl_eq_neg IM _ hsum1_z, Finset.sum_image hIM_inj]
  have hsumXP : (∑ u ∈ XP, u) = - ∑ q ∈ Q, dp q := by
    rw [sum_compl_eq_neg IP _ hsum1_z, Finset.sum_image hIP_inj]
  have hsumXR2 : (∑ r ∈ XR, (r.val : ZMod n) ^ 2) = - ∑ q ∈ Q, (q.1.val : ZMod n) ^ 2 := by
    rw [sum_compl_eq_neg IR _ hsum2_f, Finset.sum_image hIR_inj]
  have hsumXC2 : (∑ c ∈ XC, (c.val : ZMod n) ^ 2) = - ∑ q ∈ Q, (q.2.val : ZMod n) ^ 2 := by
    rw [sum_compl_eq_neg IC _ hsum2_f, Finset.sum_image hIC_inj]
  have hsumXM2 : (∑ m ∈ XM, m ^ 2) = - ∑ q ∈ Q, (dm q) ^ 2 := by
    rw [sum_compl_eq_neg IM _ hsum2_z, Finset.sum_image hIM_inj]
  have hsumXP2 : (∑ u ∈ XP, u ^ 2) = - ∑ q ∈ Q, (dp q) ^ 2 := by
    rw [sum_compl_eq_neg IP _ hsum2_z, Finset.sum_image hIP_inj]
  have hlin1 : (∑ m ∈ XM, m) = (∑ c ∈ XC, (c.val : ZMod n)) - (∑ r ∈ XR, (r.val : ZMod n)) := by
    rw [hsumXM, hsumXC, hsumXR]
    have hq : (∑ q ∈ Q, dm q) = (∑ q ∈ Q, (q.2.val : ZMod n)) - (∑ q ∈ Q, (q.1.val : ZMod n)) := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [hq]; ring
  have hlin2 : (∑ u ∈ XP, u) = (∑ c ∈ XC, (c.val : ZMod n)) + (∑ r ∈ XR, (r.val : ZMod n)) := by
    rw [hsumXP, hsumXC, hsumXR]
    have hq : (∑ q ∈ Q, dp q) = (∑ q ∈ Q, (q.2.val : ZMod n)) + (∑ q ∈ Q, (q.1.val : ZMod n)) := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hq]; ring
  have hquad : (∑ m ∈ XM, m ^ 2) + (∑ u ∈ XP, u ^ 2) =
      2 * ((∑ r ∈ XR, (r.val : ZMod n) ^ 2) + (∑ c ∈ XC, (c.val : ZMod n) ^ 2)) := by
    rw [hsumXM2, hsumXP2, hsumXR2, hsumXC2]
    have hq : (∑ q ∈ Q, (dm q) ^ 2) + (∑ q ∈ Q, (dp q) ^ 2) =
        2 * ((∑ q ∈ Q, (q.1.val : ZMod n) ^ 2) + (∑ q ∈ Q, (q.2.val : ZMod n) ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [dm, dp]; ring
    linear_combination -hq
  -- Step 3: Apply inner absorber and glue Q ∪ M_abs into a toroidal queens permutation
  rcases hAbs XR XC XM XP hBR_XR hXR_sub hBC_XC hXC_sub hBM_XM hXM_sub hBP_XP hXP_sub
    (by omega) (by omega) (by omega) (by omega) hlin1 hlin2 hquad with
    ⟨M_abs, hM_abs_m, hM_abs_R, hM_abs_C, hM_abs_M, hM_abs_P⟩
  let F : Finset (Fin n × Fin n) := Q ∪ M_abs
  have hQM_coords : ∀ p ∈ M_abs, ∀ q ∈ Q,
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
    intro p hp q hq
    have hpR : p.1 ∈ XR := by rw [← hM_abs_R]; exact mem_image_of_mem _ hp
    have hpC : p.2 ∈ XC := by rw [← hM_abs_C]; exact mem_image_of_mem _ hp
    have hpM : dm p ∈ XM := by rw [← hM_abs_M]; exact mem_image_of_mem _ hp
    have hpP : dp p ∈ XP := by rw [← hM_abs_P]; exact mem_image_of_mem _ hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hEq; exact (Finset.mem_sdiff.mp hpR).2 (by rw [hEq]; exact mem_image_of_mem _ hq)
    · intro hEq; exact (Finset.mem_sdiff.mp hpC).2 (by rw [hEq]; exact mem_image_of_mem _ hq)
    · intro hEq; exact (Finset.mem_sdiff.mp hpM).2 (by rw [hEq]; exact mem_image_of_mem _ hq)
    · intro hEq; exact (Finset.mem_sdiff.mp hpP).2 (by rw [hEq]; exact mem_image_of_mem _ hq)
  have hFm : IsMatch F := by
    intro p hp q hq hne
    rcases mem_union.mp hp with hpQ | hpA <;> rcases mem_union.mp hq with hqQ | hqA
    · exact hQm p hpQ q hqQ hne
    · have h := hQM_coords q hqA p hpQ
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    · exact hQM_coords p hpA q hqQ
    · exact hM_abs_m p hpA q hqA hne
  have hF_cov : ∀ r : Fin n, ∃ p ∈ F, p.1 = r := by
    intro r
    by_cases hrI : r ∈ IR
    · rcases mem_image.mp hrI with ⟨q, hq, rfl⟩
      exact ⟨q, mem_union_left _ hq, rfl⟩
    · have hrX : r ∈ XR := Finset.mem_sdiff.mpr ⟨mem_univ _, hrI⟩
      rw [← hM_abs_R] at hrX
      rcases mem_image.mp hrX with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_right _ hp, rfl⟩
  let f : Fin n → Fin n := fun r ↦ (Classical.choose (hF_cov r)).2
  have hf_mem : ∀ r : Fin n, (r, f r) ∈ F := by
    intro r
    have hspec := Classical.choose_spec (hF_cov r)
    have heq : (r, f r) = Classical.choose (hF_cov r) := Prod.ext hspec.2.symm rfl
    exact heq ▸ hspec.1
  have hf_inj : Function.Injective f := by
    intro r1 r2 hEq
    by_contra hne
    have hpne : (r1, f r1) ≠ (r2, f r2) := fun h ↦ hne (congrArg Prod.fst h)
    exact (hFm (r1, f r1) (hf_mem r1) (r2, f r2) (hf_mem r2) hpne).2.1 hEq
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · intro r1 r2 hEq
    by_contra hne
    have hpne : (r1, f r1) ≠ (r2, f r2) := fun h ↦ hne (congrArg Prod.fst h)
    exact (hFm (r1, f r1) (hf_mem r1) (r2, f r2) (hf_mem r2) hpne).2.2.1 hEq
  · intro r1 r2 hEq
    by_contra hne
    have hpne : (r1, f r1) ≠ (r2, f r2) := fun h ↦ hne (congrArg Prod.fst h)
    exact (hFm (r1, f r1) (hf_mem r1) (r2, f r2) (hf_mem r2) hpne).2.2.2 hEq
  · intro p hpM
    have hpF : p ∈ F := mem_union_left _ (hMQ hpM)
    have hEq : (p.1, f p.1) = p := by
      by_contra hne
      exact (hFm (p.1, f p.1) (hf_mem p.1) p hpF hne).1 rfl
    have h2 : f p.1 = p.2 := (Prod.mk.inj hEq).2
    exact h2

end InnerCompletion

private theorem finishInside :
    FinishInside :=
  InnerCompletion.h4_proof
end

section
-- Credit: @bigdegenenergy

/-
Deterministic Greedy Cover-Down in the Linear Toroidal Queens Hypergraph

Proves `CoverOutside`:
for any odd `n` and any toroidal matching `M` avoiding reserve `(AR, AC, AM, AP)` with at most
`k` uncovered vertices per part outside the reserve, greedily covering the uncovered rows,
columns, minus-diagonals, and plus-diagonals one by one using edges with three endpoints in the
outer shell `(UR, UC, UM, UP)` succeeds whenever every vertex outside the reserve has cover-down
degree at least `12 * k`. Linearity of the toroidal hypergraph for odd `n` ensures each already
added edge blocks at most 3 candidate extensions at any uncovered vertex.
-/

namespace GreedyCover

open Finset

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) - (p.1.val : ZMod n)

private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) + (p.1.val : ZMod n)

private def IsMatch {n : ℕ} (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q

private lemma isMatch_insert {n : ℕ} {Q : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    (hQ : IsMatch Q)
    (hdisj : ∀ q ∈ Q, e.1 ≠ q.1 ∧ e.2 ≠ q.2 ∧ dm e ≠ dm q ∧ dp e ≠ dp q) :
    IsMatch (insert e Q) := by
  intro p hp q hq hne
  rcases mem_insert.mp hp with rfl | hpQ <;> rcases mem_insert.mp hq with rfl | hqQ
  · exact absurd rfl hne
  · exact hdisj q hqQ
  · have h := hdisj p hpQ
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact hQ p hpQ q hqQ hne

private lemma fin_zmod_inj {n : ℕ} [NeZero n] {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  apply Fin.ext
  have ha : ((a.val : ZMod n)).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have hb : ((b.val : ZMod n)).val = b.val := ZMod.val_natCast_of_lt b.isLt
  rw [← ha, ← hb, h]

private lemma two_mul_cancel_zmod {n : ℕ} (hodd : Odd n) {x y : ZMod n}
    (h : (2 : ZMod n) * x = (2 : ZMod n) * y) : x = y := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  exact hu.mul_left_cancel h

private lemma card_filter_le_one_of_subsingleton {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (h : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (s.filter P).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  exact h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2

private lemma card_filter_or3_le_three {α : Type*} [DecidableEq α]
    (s : Finset α) (P₁ P₂ P₃ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (h₁ : ∀ a ∈ s, ∀ b ∈ s, P₁ a → P₁ b → a = b)
    (h₂ : ∀ a ∈ s, ∀ b ∈ s, P₂ a → P₂ b → a = b)
    (h₃ : ∀ a ∈ s, ∀ b ∈ s, P₃ a → P₃ b → a = b) :
    (s.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card ≤ 3 := by
  have hsub : s.filter (fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x) ⊆
      (s.filter P₁) ∪ ((s.filter P₂) ∪ (s.filter P₃)) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxs, h1 | h2 | h3⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hxs, h1⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hxs, h2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hxs, h3⟩))
  calc (s.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card
      ≤ ((s.filter P₁) ∪ ((s.filter P₂) ∪ (s.filter P₃))).card := card_le_card hsub
    _ ≤ (s.filter P₁).card + ((s.filter P₂) ∪ (s.filter P₃)).card := card_union_le _ _
    _ ≤ (s.filter P₁).card + ((s.filter P₂).card + (s.filter P₃).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ 1 + (1 + 1) :=
        Nat.add_le_add (card_filter_le_one_of_subsingleton s P₁ h₁)
          (Nat.add_le_add (card_filter_le_one_of_subsingleton s P₂ h₂)
            (card_filter_le_one_of_subsingleton s P₃ h₃))
    _ = 3 := by norm_num

private lemma exists_unblocked {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Cand : Finset α) (E : Finset β) (bad : β → α → Prop)
    [∀ e, DecidablePred (bad e)]
    (hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3)
    (hcard : 3 * E.card < Cand.card) :
    ∃ x ∈ Cand, ∀ e ∈ E, ¬ bad e x := by
  classical
  by_contra hnone
  push Not at hnone
  have hsub : Cand ⊆ E.biUnion fun e ↦ Cand.filter (bad e) := by
    intro x hx
    rcases hnone x hx with ⟨e, he, hbe⟩
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hx, hbe⟩⟩
  have hle : Cand.card ≤ 3 * E.card := by
    calc Cand.card
        ≤ (E.biUnion fun e ↦ Cand.filter (bad e)).card := card_le_card hsub
      _ ≤ ∑ e ∈ E, (Cand.filter (bad e)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ E, 3 := sum_le_sum hbad
      _ = 3 * E.card := by simp [sum_const, mul_comm]
  omega

private lemma stage1_rows {n k : ℕ} [NeZero n]
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovR : ∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card)
    (M : Finset (Fin n × Fin n))
    (hM : IsMatch M)
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (S : Finset (Fin n)) (hS_out : ∀ r ∈ S, r ∉ AR)
    (hS_uncov : ∀ r ∈ S, ∀ p ∈ M, p.1 ≠ r)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E.card = S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ UP) ∧
      (∀ r ∈ S, ∃ e ∈ E, e.1 = r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, rfl, by simpa using hM, by simp, by simp⟩
  | @insert r S' hrS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AR := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, p.1 ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem hrS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hEcard, hME, hEprop, hEcov⟩
    have hr_out : r ∉ AR := hS_out r (mem_insert_self r S')
    let Cand : Finset (Fin n) :=
      univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovR r hr_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert r S').card = S'.card + 1 := card_insert_of_notMem hrS'
      omega
    let bad : (Fin n × Fin n) → Fin n → Prop :=
      fun e c ↦ e.2 = c ∨ dm e = dm (r, c) ∨ dp e = dp (r, c)
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun c ↦ e.2 = c) (fun c ↦ dm e = dm (r, c)) (fun c ↦ dp e = dp (r, c)) ?_ ?_ ?_
      · intro a _ b _ ha hb; exact ha.symm.trans hb
      · intro a _ b _ ha hb
        have h : dm (r, a) = dm (r, b) := ha.symm.trans hb
        dsimp only [dm] at h
        exact fin_zmod_inj (sub_left_inj.mp h)
      · intro a _ b _ ha hb
        have h : dp (r, a) = dp (r, b) := ha.symm.trans hb
        dsimp only [dp] at h
        exact fin_zmod_inj (add_right_cancel h)
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨c, hcCand, hcGood⟩
    rcases (mem_filter.mp hcCand).2 with ⟨hcUC, hdmUM, hdpUP⟩
    have hne_E : (r, c) ∉ E := by
      intro hmem
      exact hrS' (hEprop (r, c) hmem).1
    have hdisj : ∀ q ∈ M ∪ E, (r, c).1 ≠ q.1 ∧ (r, c).2 ≠ q.2 ∧
        dm (r, c) ≠ dm q ∧ dp (r, c) ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨(hS_uncov r (mem_insert_self r S') q hqM).symm, ?_, ?_, ?_⟩
        · intro heq; exact hqav.2.1 (heq ▸ hUC hcUC)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hdmUM)
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hdpUP)
      · have hnb := hcGood q hqE
        have hqS' := (hEprop q hqE).1
        refine ⟨fun heq ↦ hrS' ((show r = q.1 from heq) ▸ hqS'), ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert (r, c) E, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hrS']
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases mem_insert.mp he with rfl | heE
      · exact ⟨mem_insert_self r S', hcUC, hdmUM, hdpUP⟩
      · have hp := hEprop e heE
        exact ⟨mem_insert_of_mem hp.1, hp.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨(x, c), mem_insert_self _ _, rfl⟩
      · rcases hEcov x hxS' with ⟨e, heE, her⟩
        exact ⟨e, mem_insert_of_mem heE, her⟩

private lemma stage2_cols {n k : ℕ} [NeZero n]
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovC : ∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card)
    (M E₁ : Finset (Fin n × Fin n))
    (hME₁ : IsMatch (M ∪ E₁))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₁prop : ∀ e ∈ E₁, e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ UP)
    (hE₁card : E₁.card ≤ k)
    (S : Finset (Fin n)) (hS_out : ∀ c ∈ S, c ∉ AC)
    (hS_uncov : ∀ c ∈ S, ∀ p ∈ M, p.2 ≠ c)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₁ ⊆ E ∧
      E.card = E₁.card + S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₁, e.1 ∈ UR ∧ e.2 ∈ S ∧ dm e ∈ UM ∧ dp e ∈ UP) ∧
      (∀ c ∈ S, ∃ e ∈ E, e.2 = c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E₁, Subset.refl _, by simp, hME₁, by simp, by simp⟩
  | @insert c S' hcS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AC := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, p.2 ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem hcS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₁E, hEcard, hME, hEprop, hEcov⟩
    have hc_out : c ∉ AC := hS_out c (mem_insert_self c S')
    let Cand : Finset (Fin n) :=
      univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovC c hc_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert c S').card = S'.card + 1 := card_insert_of_notMem hcS'
      omega
    let bad : (Fin n × Fin n) → Fin n → Prop :=
      fun e r ↦ e.1 = r ∨ dm e = dm (r, c) ∨ dp e = dp (r, c)
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun r ↦ e.1 = r) (fun r ↦ dm e = dm (r, c)) (fun r ↦ dp e = dp (r, c)) ?_ ?_ ?_
      · intro a _ b _ ha hb; exact ha.symm.trans hb
      · intro a _ b _ ha hb
        have h : dm (a, c) = dm (b, c) := ha.symm.trans hb
        dsimp only [dm] at h
        exact fin_zmod_inj (sub_right_inj.mp h)
      · intro a _ b _ ha hb
        have h : dp (a, c) = dp (b, c) := ha.symm.trans hb
        dsimp only [dp] at h
        exact fin_zmod_inj (add_left_cancel h)
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨r, hrCand, hrGood⟩
    rcases (mem_filter.mp hrCand).2 with ⟨hrUR, hdmUM, hdpUP⟩
    have hne_cE : ∀ q ∈ E, q.2 ≠ c := by
      intro q hqE heq
      by_cases hq1 : q ∈ E₁
      · exact hc_out (heq ▸ hUC (hE₁prop q hq1).1)
      · exact hcS' (heq ▸ (hEprop q (Finset.mem_sdiff.mpr ⟨hqE, hq1⟩)).2.1)
    have hne_E : (r, c) ∉ E := fun hmem ↦ hne_cE (r, c) hmem rfl
    have hdisj : ∀ q ∈ M ∪ E, (r, c).1 ≠ q.1 ∧ (r, c).2 ≠ q.2 ∧
        dm (r, c) ≠ dm q ∧ dp (r, c) ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, (hS_uncov c (mem_insert_self c S') q hqM).symm, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hrUR)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hdmUM)
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hdpUP)
      · have hnb := hrGood q hqE
        refine ⟨?_, (hne_cE q hqE).symm, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert (r, c) E, Subset.trans hE₁E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hcS']; omega
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heIns, heNot1⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hrUR, mem_insert_self c S', hdmUM, hdpUP⟩
      · have hp := hEprop e (Finset.mem_sdiff.mpr ⟨heE, heNot1⟩)
        exact ⟨hp.1, mem_insert_of_mem hp.2.1, hp.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨(r, x), mem_insert_self _ _, rfl⟩
      · rcases hEcov x hxS' with ⟨e, heE, hec⟩
        exact ⟨e, mem_insert_of_mem heE, hec⟩

private lemma stage3_dminus {n k : ℕ} [NeZero n] (hodd : Odd n)
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovM : ∀ m ∉ AM, 12 * k ≤
      (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card)
    (M E₂ : Finset (Fin n × Fin n))
    (hME₂ : IsMatch (M ∪ E₂))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₂prop : ∀ e ∈ E₂, dm e ∈ UM ∧ dp e ∈ UP)
    (hE₂card : E₂.card ≤ 2 * k)
    (S : Finset (ZMod n)) (hS_out : ∀ m ∈ S, m ∉ AM)
    (hS_uncov : ∀ m ∈ S, ∀ p ∈ M, dm p ≠ m)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₂ ⊆ E ∧
      E.card = E₂.card + S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₂, e.1 ∈ UR ∧ e.2 ∈ UC ∧ dm e ∈ S ∧ dp e ∈ UP) ∧
      (∀ m ∈ S, ∃ e ∈ E, dm e = m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E₂, Subset.refl _, by simp, hME₂, by simp, by simp⟩
  | @insert m S' hmS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AM := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, dm p ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem hmS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₂E, hEcard, hME, hEprop, hEcov⟩
    have hm_out : m ∉ AM := hS_out m (mem_insert_self m S')
    let Cand : Finset (Fin n × Fin n) :=
      univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovM m hm_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert m S').card = S'.card + 1 := card_insert_of_notMem hmS'
      omega
    let bad : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun e p ↦ e.1 = p.1 ∨ e.2 = p.2 ∨ dp e = dp p
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun p ↦ e.1 = p.1) (fun p ↦ e.2 = p.2) (fun p ↦ dp e = dp p) ?_ ?_ ?_
      · intro a ha b hb h1 h2
        have h1eq : a.1 = b.1 := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm] at hdm
        rw [h1eq] at hdm
        exact Prod.ext h1eq (fin_zmod_inj (sub_left_inj.mp hdm))
      · intro a ha b hb h1 h2
        have h2eq : a.2 = b.2 := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm] at hdm
        rw [h2eq] at hdm
        exact Prod.ext (fin_zmod_inj (sub_right_inj.mp hdm)) h2eq
      · intro a ha b hb h1 h2
        have hdp : dp a = dp b := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm, dp] at hdm hdp
        have h2c : (2 : ZMod n) * (a.2.val : ZMod n) = (2 : ZMod n) * (b.2.val : ZMod n) := by
          linear_combination hdm + hdp
        have h2eq : a.2 = b.2 := fin_zmod_inj (two_mul_cancel_zmod hodd h2c)
        rw [h2eq] at hdm
        exact Prod.ext (fin_zmod_inj (sub_right_inj.mp hdm)) h2eq
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨p, hpCand, hpGood⟩
    rcases (mem_filter.mp hpCand).2 with ⟨hpdm, hpUR, hpUC, hpUP⟩
    have hne_mE : ∀ q ∈ E, dm q ≠ m := by
      intro q hqE heq
      by_cases hq2 : q ∈ E₂
      · exact hm_out (heq ▸ hUM (hE₂prop q hq2).1)
      · exact hmS' (heq ▸ (hEprop q (Finset.mem_sdiff.mpr ⟨hqE, hq2⟩)).2.2.1)
    have hne_E : p ∉ E := fun hmem ↦ hne_mE p hmem hpdm
    have hdisj : ∀ q ∈ M ∪ E, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hpUR)
        · intro heq; exact hqav.2.1 (heq ▸ hUC hpUC)
        · rw [hpdm]; exact (hS_uncov m (mem_insert_self m S') q hqM).symm
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hpUP)
      · have hnb := hpGood q hqE
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · rw [hpdm]; exact (hne_mE q hqE).symm
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert p E, Subset.trans hE₂E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hmS']; omega
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heIns, heNot2⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hpUR, hpUC, hpdm ▸ mem_insert_self m S', hpUP⟩
      · have hp := hEprop e (Finset.mem_sdiff.mpr ⟨heE, heNot2⟩)
        exact ⟨hp.1, hp.2.1, mem_insert_of_mem hp.2.2.1, hp.2.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨p, mem_insert_self _ _, hpdm⟩
      · rcases hEcov x hxS' with ⟨e, heE, hed⟩
        exact ⟨e, mem_insert_of_mem heE, hed⟩

private lemma stage4_dplus {n k : ℕ} [NeZero n] (hodd : Odd n)
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovP : ∀ u ∉ AP, 12 * k ≤
      (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card)
    (M E₃ : Finset (Fin n × Fin n))
    (hME₃ : IsMatch (M ∪ E₃))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₃prop : ∀ e ∈ E₃, dp e ∈ UP)
    (hE₃card : E₃.card ≤ 3 * k)
    (S : Finset (ZMod n)) (hS_out : ∀ u ∈ S, u ∉ AP)
    (hS_uncov : ∀ u ∈ S, ∀ p ∈ M, dp p ≠ u)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₃ ⊆ E ∧
      E.card = E₃.card + S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₃, e.1 ∈ UR ∧ e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ S) ∧
      (∀ u ∈ S, ∃ e ∈ E, dp e = u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E₃, Subset.refl _, by simp, hME₃, by simp, by simp⟩
  | @insert u S' huS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AP := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, dp p ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem huS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₃E, hEcard, hME, hEprop, hEcov⟩
    have hu_out : u ∉ AP := hS_out u (mem_insert_self u S')
    let Cand : Finset (Fin n × Fin n) :=
      univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM
    have hCand : 12 * k ≤ Cand.card := hcovP u hu_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert u S').card = S'.card + 1 := card_insert_of_notMem huS'
      omega
    let bad : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun e p ↦ e.1 = p.1 ∨ e.2 = p.2 ∨ dm e = dm p
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun p ↦ e.1 = p.1) (fun p ↦ e.2 = p.2) (fun p ↦ dm e = dm p) ?_ ?_ ?_
      · intro a ha b hb h1 h2
        have h1eq : a.1 = b.1 := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dp] at hdp
        rw [h1eq] at hdp
        exact Prod.ext h1eq (fin_zmod_inj (add_right_cancel hdp))
      · intro a ha b hb h1 h2
        have h2eq : a.2 = b.2 := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dp] at hdp
        rw [h2eq] at hdp
        exact Prod.ext (fin_zmod_inj (add_left_cancel hdp)) h2eq
      · intro a ha b hb h1 h2
        have hdm : dm a = dm b := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm, dp] at hdm hdp
        have h2c : (2 : ZMod n) * (a.2.val : ZMod n) = (2 : ZMod n) * (b.2.val : ZMod n) := by
          linear_combination hdm + hdp
        have h2eq : a.2 = b.2 := fin_zmod_inj (two_mul_cancel_zmod hodd h2c)
        rw [h2eq] at hdp
        exact Prod.ext (fin_zmod_inj (add_left_cancel hdp)) h2eq
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨p, hpCand, hpGood⟩
    rcases (mem_filter.mp hpCand).2 with ⟨hpdp, hpUR, hpUC, hpUM⟩
    have hne_uE : ∀ q ∈ E, dp q ≠ u := by
      intro q hqE heq
      by_cases hq3 : q ∈ E₃
      · exact hu_out (heq ▸ hUP (hE₃prop q hq3))
      · exact huS' (heq ▸ (hEprop q (Finset.mem_sdiff.mpr ⟨hqE, hq3⟩)).2.2.2)
    have hne_E : p ∉ E := fun hmem ↦ hne_uE p hmem hpdp
    have hdisj : ∀ q ∈ M ∪ E, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hpUR)
        · intro heq; exact hqav.2.1 (heq ▸ hUC hpUC)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hpUM)
        · rw [hpdp]; exact (hS_uncov u (mem_insert_self u S') q hqM).symm
      · have hnb := hpGood q hqE
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
        · rw [hpdp]; exact (hne_uE q hqE).symm
    refine ⟨insert p E, Subset.trans hE₃E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem huS']; omega
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heIns, heNot3⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hpUR, hpUC, hpUM, hpdp ▸ mem_insert_self u S'⟩
      · have hp := hEprop e (Finset.mem_sdiff.mpr ⟨heE, heNot3⟩)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, mem_insert_of_mem hp.2.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨p, mem_insert_self _ _, hpdp⟩
      · rcases hEcov x hxS' with ⟨e, heE, hed⟩
        exact ⟨e, mem_insert_of_mem heE, hed⟩

private lemma card_uncovered {α : Type*} [Fintype α] [DecidableEq α]
    {n s : ℕ} (hcardU : Fintype.card α = n)
    (A : Finset α) (hA : A.card = s)
    {β : Type*} [DecidableEq β] (M : Finset β) (f : β → α)
    (hinj : Set.InjOn f M)
    (hdisj : ∀ p ∈ M, f p ∉ A) :
    ((univ \ A) \ M.image f).card = n - s - M.card ∧ M.card + s ≤ n := by
  have hsub1 : A ⊆ univ := subset_univ A
  have hc1 : (univ \ A).card = n - s := by
    rw [card_sdiff, inter_eq_left.mpr hsub1, card_univ, hcardU, hA]
  have hsub2 : M.image f ⊆ univ \ A := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨mem_univ _, hdisj p hp⟩
  have hfim : (M.image f).card = M.card := card_image_of_injOn hinj
  have hle : M.card ≤ n - s := by
    rw [← hfim, ← hc1]
    exact card_le_card hsub2
  have hsle : s ≤ n := by
    rw [← hA, ← hcardU]
    exact card_le_univ A
  refine ⟨?_, by omega⟩
  rw [card_sdiff, inter_eq_left.mpr hsub2, hc1, hfim]

theorem h3_proof : CoverOutside := by
  intro n s k AR AC UR UC AM AP UM UP
  dsimp only
  intro hodd hAR hAC hAM hAP hUR hUC hUM hUP
    hcovR hcovC hcovM hcovP M hM hMav hMcard
  have hn_pos : 0 < n := by rcases hodd with ⟨t, rfl⟩; omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hMatch : IsMatch M := hM
  let LR : Finset (Fin n) := (univ \ AR) \ M.image Prod.fst
  let LC : Finset (Fin n) := (univ \ AC) \ M.image Prod.snd
  let LM : Finset (ZMod n) := (univ \ AM) \ M.image dm
  let LP : Finset (ZMod n) := (univ \ AP) \ M.image dp
  have hLR_info := card_uncovered (Fintype.card_fin n) AR hAR M Prod.fst
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).1 hEq)
    (fun p hp ↦ (hMav p hp).1)
  have hLC_info := card_uncovered (Fintype.card_fin n) AC hAC M Prod.snd
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.1 hEq)
    (fun p hp ↦ (hMav p hp).2.1)
  have hLM_info := card_uncovered (ZMod.card n) AM hAM M dm
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.2.1 hEq)
    (fun p hp ↦ (hMav p hp).2.2.1)
  have hLP_info := card_uncovered (ZMod.card n) AP hAP M dp
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.2.2 hEq)
    (fun p hp ↦ (hMav p hp).2.2.2)
  have hLR_card : LR.card = n - s - M.card := hLR_info.1
  have hLC_card : LC.card = n - s - M.card := hLC_info.1
  have hLM_card : LM.card = n - s - M.card := hLM_info.1
  have hLP_card : LP.card = n - s - M.card := hLP_info.1
  have hMs_le : M.card + s ≤ n := hLR_info.2
  have hk'_le : n - s - M.card ≤ k := by omega
  rcases stage1_rows AR AC UR UC AM AP UM UP hUC hUM hUP hcovR M hMatch hMav LR
    (fun r hr ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2)
    (fun r hr p hp hEq ↦ (Finset.mem_sdiff.mp hr).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₁, hE₁card, hME₁, hE₁prop, hE₁cov⟩
  rcases stage2_cols AR AC UR UC AM AP UM UP hUR hUC hUM hUP hcovC M E₁ hME₁ hMav
    (fun e he ↦ (hE₁prop e he).2) (by omega) LC
    (fun c hc ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2)
    (fun c hc p hp hEq ↦ (Finset.mem_sdiff.mp hc).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₂, hE₁₂, hE₂card, hME₂, hE₂prop, hE₂cov⟩
  have hE₂_mp : ∀ e ∈ E₂, dm e ∈ UM ∧ dp e ∈ UP := by
    intro e he
    by_cases he1 : e ∈ E₁
    · exact (hE₁prop e he1).2.2
    · exact (hE₂prop e (Finset.mem_sdiff.mpr ⟨he, he1⟩)).2.2
  rcases stage3_dminus hodd AR AC UR UC AM AP UM UP hUR hUC hUM hUP hcovM M E₂ hME₂ hMav
    hE₂_mp (by omega) LM
    (fun m hm ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2)
    (fun m hm p hp hEq ↦ (Finset.mem_sdiff.mp hm).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₃, hE₂₃, hE₃card, hME₃, hE₃prop, hE₃cov⟩
  have hE₃_p : ∀ e ∈ E₃, dp e ∈ UP := by
    intro e he
    by_cases he2 : e ∈ E₂
    · exact (hE₂_mp e he2).2
    · exact (hE₃prop e (Finset.mem_sdiff.mpr ⟨he, he2⟩)).2.2.2
  rcases stage4_dplus hodd AR AC UR UC AM AP UM UP hUR hUC hUM hUP hcovP M E₃ hME₃ hMav
    hE₃_p (by omega) LP
    (fun u hu ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2)
    (fun u hu p hp hEq ↦ (Finset.mem_sdiff.mp hu).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₄, hE₃₄, hE₄card, hME₄, hE₄prop, hE₄cov⟩
  refine ⟨M ∪ E₄, subset_union_left, hME₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases mem_union.mp hq with hqM | hq4
    · have ha := hMav q hqM
      exact ⟨fun h ↦ ha.1 (Finset.mem_sdiff.mp h).1, fun h ↦ ha.2.1 (Finset.mem_sdiff.mp h).1,
        fun h ↦ ha.2.2.1 (Finset.mem_sdiff.mp h).1, fun h ↦ ha.2.2.2 (Finset.mem_sdiff.mp h).1⟩
    · by_cases hq1 : q ∈ E₁
      · have hp := hE₁prop q hq1
        have hr_out : q.1 ∉ AR := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.1).1).2
        exact ⟨fun h ↦ hr_out (Finset.mem_sdiff.mp h).1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.1,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.2⟩
      · by_cases hq2 : q ∈ E₂
        · have hp := hE₂prop q (Finset.mem_sdiff.mpr ⟨hq2, hq1⟩)
          have hc_out : q.2 ∉ AC := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.2.1).1).2
          exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hp.1, fun h ↦ hc_out (Finset.mem_sdiff.mp h).1,
            fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.2⟩
        · by_cases hq3 : q ∈ E₃
          · have hp := hE₃prop q (Finset.mem_sdiff.mpr ⟨hq3, hq2⟩)
            have hm_out : dm q ∉ AM := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.2.2.1).1).2
            exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hp.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.1,
              fun h ↦ hm_out (Finset.mem_sdiff.mp h).1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.2⟩
          · have hp := hE₄prop q (Finset.mem_sdiff.mpr ⟨hq4, hq3⟩)
            have hu_out : dp q ∉ AP := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp.2.2.2).1).2
            exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hp.1, fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.1,
              fun h ↦ (Finset.mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ hu_out (Finset.mem_sdiff.mp h).1⟩
  · intro r hr
    by_cases hcov : r ∈ M.image Prod.fst
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have hrLR : r ∈ LR := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hr⟩, hcov⟩
      rcases hE₁cov r hrLR with ⟨e, he1, her⟩
      exact ⟨e, mem_union_right _ (hE₃₄ (hE₂₃ (hE₁₂ he1))), her⟩
  · intro c hc
    by_cases hcov : c ∈ M.image Prod.snd
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have hcLC : c ∈ LC := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hc⟩, hcov⟩
      rcases hE₂cov c hcLC with ⟨e, he2, hec⟩
      exact ⟨e, mem_union_right _ (hE₃₄ (hE₂₃ he2)), hec⟩
  · intro m hm
    by_cases hcov : m ∈ M.image dm
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have hmLM : m ∈ LM := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hm⟩, hcov⟩
      rcases hE₃cov m hmLM with ⟨e, he3, hem⟩
      exact ⟨e, mem_union_right _ (hE₃₄ he3), hem⟩
  · intro u hu
    by_cases hcov : u ∈ M.image dp
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have huLP : u ∈ LP := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hu⟩, hcov⟩
      rcases hE₄cov u huLP with ⟨e, he4, heu⟩
      exact ⟨e, mem_union_right _ he4, heu⟩
  · calc (M ∪ E₄).card ≤ M.card + E₄.card := card_union_le M E₄
      _ = M.card + 4 * (n - s - M.card) := by omega
      _ ≤ n - s + 3 * k := by omega

end GreedyCover

private theorem coverOutside : CoverOutside :=
  GreedyCover.h3_proof
end

private lemma sdiff_subset_of_sdiff_subset {α : Type*} [DecidableEq α]
    {B V X : Finset α} (hBVX : B \ V ⊆ X) : B \ X ⊆ V := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxX⟩
  by_contra hxV
  exact hxX (hBVX (Finset.mem_sdiff.mpr ⟨hxB, hxV⟩))

private lemma sdiff_sdiff_of_subset {α : Type*} [DecidableEq α]
    {B X : Finset α} (hXB : X ⊆ B) : B \ (B \ X) = X := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨_, hnot⟩
    by_contra hx
    exact hnot ⟨by assumption, hx⟩
  · intro hx
    exact ⟨hXB hx, fun h ↦ h.2 hx⟩

private lemma sum_sdiff_sub {α β : Type*} [DecidableEq α] [AddCommGroup β]
    {B X : Finset α} (hXB : X ⊆ B) (f : α → β) :
    ∑ x ∈ B \ X, f x = (∑ x ∈ B, f x) - ∑ x ∈ X, f x := by
  have h := Finset.sum_sdiff (f := f) hXB
  exact eq_sub_of_add_eq h

private lemma inner_core (h3 : H1) : InnerCore := by
  filter_upwards [denseShell, h3] with n h2n h3n
  dsimp only at h2n h3n ⊢
  rcases h2n with ⟨VR, VC, VM, VP, hVRc, hVCc, hVMc, hVPc, hcovR, hcovC, hcovM, hcovP⟩
  rcases h3n VR VC VM VP hVRc hVCc hVMc hVPc with
    ⟨BR, BC, BM, BP, hVRB, hVCB, hVMB, hVPB, hBRc, hBCc, hBMc, hBPc,
     hBsumM, hBsumP, hBquad, hBabs⟩
  refine ⟨BR, BC, VR, VC, BM, BP, VM, VP,
    hVRB, hVCB, hVMB, hVPB, hBRc, hBCc, hBMc, hBPc,
    fun r _ ↦ hcovR r, fun c _ ↦ hcovC c, fun m _ ↦ hcovM m, fun u _ ↦ hcovP u, ?_⟩
  intro XR XC XM XP hBRVX hXRB hBCVX hXCB hBMVX hXMB hBPVX hXPB
    hXlo hXRC hXRM hXRP hXsumM hXsumP hXquad
  set SR := BR \ XR
  set SC := BC \ XC
  set SM := BM \ XM
  set SP := BP \ XP
  have hSRV : SR ⊆ VR := sdiff_subset_of_sdiff_subset hBRVX
  have hSCV : SC ⊆ VC := sdiff_subset_of_sdiff_subset hBCVX
  have hSMV : SM ⊆ VM := sdiff_subset_of_sdiff_subset hBMVX
  have hSPV : SP ⊆ VP := sdiff_subset_of_sdiff_subset hBPVX
  have hSR_card : SR.card = BR.card - XR.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXRB]
  have hSC_card : SC.card = BC.card - XC.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXCB]
  have hSM_card : SM.card = BM.card - XM.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXMB]
  have hSP_card : SP.card = BP.card - XP.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXPB]
  have hXR_le : XR.card ≤ BR.card := Finset.card_le_card hXRB
  have hSR_le : SR.card ≤ 3 * (n / (Nat.log 2 n) ^ 200) := by omega
  have hSR_SC : SR.card = SC.card := by omega
  have hSR_SM : SR.card = SM.card := by omega
  have hSR_SP : SR.card = SP.card := by omega
  have hSsumM : (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) := by
    rw [sum_sdiff_sub hXMB, sum_sdiff_sub hXCB, sum_sdiff_sub hXRB, hBsumM, hXsumM]
    ring
  have hSsumP : (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) := by
    rw [sum_sdiff_sub hXPB, sum_sdiff_sub hXCB, sum_sdiff_sub hXRB, hBsumP, hXsumP]
    ring
  have hSquad : (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) := by
    rw [sum_sdiff_sub hXMB, sum_sdiff_sub hXPB, sum_sdiff_sub hXRB, sum_sdiff_sub hXCB]
    have h1 : (∑ m ∈ BM, m ^ 2) - (∑ m ∈ XM, m ^ 2) + ((∑ u ∈ BP, u ^ 2) - (∑ u ∈ XP, u ^ 2)) =
        ((∑ m ∈ BM, m ^ 2) + (∑ u ∈ BP, u ^ 2)) - ((∑ m ∈ XM, m ^ 2) + (∑ u ∈ XP, u ^ 2)) := by
      ring
    rw [h1, hBquad, hXquad]
    ring
  rcases hBabs SR SC SM SP hSRV hSCV hSMV hSPV hSR_le hSR_SC hSR_SM hSR_SP ⟨hSsumM, hSsumP, hSquad⟩ with
    ⟨M, hMm, hMR, hMC, hMM, hMP⟩
  refine ⟨M, hMm, ?_, ?_, ?_, ?_⟩
  · rwa [sdiff_sdiff_of_subset hXRB] at hMR
  · rwa [sdiff_sdiff_of_subset hXCB] at hMC
  · rwa [sdiff_sdiff_of_subset hXMB] at hMM
  · rwa [sdiff_sdiff_of_subset hXPB] at hMP

private lemma image_card_of_inj {α β : Type*} [DecidableEq β] (Q : Finset α) (f : α → β)
    (hinj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → f p ≠ f q) : (Q.image f).card = Q.card := by
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq hEq
  by_contra hne
  exact hinj p hp q hq hne hEq

private lemma shell_inter_card {α : Type*} [Fintype α] [DecidableEq α]
    (A U I : Finset α) (hUA : U ⊆ A) (hcov : ∀ x ∉ A, x ∈ I)
    (havoid : ∀ x ∈ I, x ∉ A \ U) :
    (I ∩ U).card + (Fintype.card α - A.card) = I.card := by
  have hpart : I = (I ∩ U) ∪ (Finset.univ \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · left
        refine ⟨hx, ?_⟩
        by_contra hxU
        exact havoid x hx (Finset.mem_sdiff.mpr ⟨hxA, hxU⟩)
      · right; exact hxA
    · rintro (⟨hx, _⟩ | hxA)
      · exact hx
      · exact hcov x hxA
  have hdisj : Disjoint (I ∩ U) (Finset.univ \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (hUA (Finset.mem_inter.mp hx1).2)
  have hcard_sdiff : (Finset.univ \ A).card = Fintype.card α - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  conv_rhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, hcard_sdiff]

set_option maxHeartbeats 800000 in
private lemma make_reserve (h1 : H1) (h2 : H2) : Reserve := by
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hge4 : ∀ᶠ n : ℕ in toroidalDegrees, 4 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 4)
  filter_upwards [inner_core h1, h2, hmod, hge4] with n h1n h2n hmodn hn4
  dsimp only at h1n h2n ⊢
  set L := Nat.log 2 n
  set s := n / L ^ 2
  set k := n / L ^ 8
  set Δ := n / L ^ 40
  set s_abs := n / L ^ 50
  set k_nib := n / L ^ 200
  let dm : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
  have hL2 : 2 ≤ L := by
    have h := Nat.log_mono_right (b := 2) (show 2 ^ 2 ≤ n by omega)
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hs_abs_le_s : s_abs ≤ s := by
    refine Nat.div_le_div_left ?_ (by positivity)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hs_le_n : s ≤ n := Nat.div_le_self n _
  rcases h1n with ⟨BR, BC, VR, VC, BM, BP, VM, VP,
    hVR, hVC, hVM, hVP, hBR, hBC, hBM, hBP,
    hBcovR, hBcovC, hBcovM, hBcovP, hBabs⟩
  rcases h2n BR BC BM BP hBR hBC hBM hBP with
    ⟨A0R, A0C, UR, UC, A0M, A0P, UM, UP, D,
     hDisjR, hDisjC, hDisjM, hDisjP,
     hURA0, hUCA0, hUMA0, hUPA0,
     hA0R, hA0C, hA0M, hA0P,
     hDlo, hDhi, hdegR, hdegC, hdegM, hdegP,
     hcovR, hcovC, hcovM, hcovP, hresidual⟩
  let AR := A0R ∪ BR
  let AC := A0C ∪ BC
  let AM := A0M ∪ BM
  let AP := A0P ∪ BP
  have hAR_card : AR.card = s := by
    rw [Finset.card_union_of_disjoint hDisjR, hA0R, hBR]; omega
  have hAC_card : AC.card = s := by
    rw [Finset.card_union_of_disjoint hDisjC, hA0C, hBC]; omega
  have hAM_card : AM.card = s := by
    rw [Finset.card_union_of_disjoint hDisjM, hA0M, hBM]; omega
  have hAP_card : AP.card = s := by
    rw [Finset.card_union_of_disjoint hDisjP, hA0P, hBP]; omega
  have hUR_AR : UR ⊆ AR := Finset.Subset.trans hURA0 Finset.subset_union_left
  have hUC_AC : UC ⊆ AC := Finset.Subset.trans hUCA0 Finset.subset_union_left
  have hUM_AM : UM ⊆ AM := Finset.Subset.trans hUMA0 Finset.subset_union_left
  have hUP_AP : UP ⊆ AP := Finset.Subset.trans hUPA0 Finset.subset_union_left
  refine ⟨AR, AC, UR, UC, AM, AP, UM, UP, D,
    hUR_AR, hUC_AC, hUM_AM, hUP_AP,
    hAR_card, hAC_card, hAM_card, hAP_card,
    hDlo, hDhi, hdegR, hdegC, hdegM, hdegP,
    hcovR, hcovC, hcovM, hcovP, ?_⟩
  intro Q hQm hQav hQr hQc hQdm hQdp hQcard
  classical
  have : NeZero n := ⟨by omega⟩
  let IR := Q.image Prod.fst
  let IC := Q.image Prod.snd
  let IM := Q.image dm
  let IP := Q.image dp
  have hIR_card : IR.card = Q.card :=
    image_card_of_inj Q Prod.fst (fun p hp q hq hne ↦ (hQm p hp q hq hne).1)
  have hIC_card : IC.card = Q.card :=
    image_card_of_inj Q Prod.snd (fun p hp q hq hne ↦ (hQm p hp q hq hne).2.1)
  have hIM_card : IM.card = Q.card :=
    image_card_of_inj Q dm (fun p hp q hq hne ↦ (hQm p hp q hq hne).2.2.1)
  have hIP_card : IP.card = Q.card :=
    image_card_of_inj Q dp (fun p hp q hq hne ↦ (hQm p hp q hq hne).2.2.2)
  let SR := IR ∩ UR
  let SC := IC ∩ UC
  let SM := IM ∩ UM
  let SP := IP ∩ UP
  have hSR_eq : SR.card + (n - s) = Q.card := by
    have h := shell_inter_card AR UR IR hUR_AR
      (fun r hr ↦ by rcases hQr r hr with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun r hr ↦ by rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩; exact (hQav q hq).1)
    simpa [Fintype.card_fin, hAR_card, hIR_card] using h
  have hSC_eq : SC.card + (n - s) = Q.card := by
    have h := shell_inter_card AC UC IC hUC_AC
      (fun c hc ↦ by rcases hQc c hc with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun c hc ↦ by rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩; exact (hQav q hq).2.1)
    simpa [Fintype.card_fin, hAC_card, hIC_card] using h
  have hSM_eq : SM.card + (n - s) = Q.card := by
    have h := shell_inter_card AM UM IM hUM_AM
      (fun m hm ↦ by rcases hQdm m hm with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun m hm ↦ by rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩; exact (hQav q hq).2.2.1)
    simpa [ZMod.card, hAM_card, hIM_card] using h
  have hSP_eq : SP.card + (n - s) = Q.card := by
    have h := shell_inter_card AP UP IP hUP_AP
      (fun u hu ↦ by rcases hQdp u hu with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun u hu ↦ by rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩; exact (hQav q hq).2.2.2)
    simpa [ZMod.card, hAP_card, hIP_card] using h
  have hSR_SC : SR.card = SC.card := by omega
  have hSR_SM : SR.card = SM.card := by omega
  have hSR_SP : SR.card = SP.card := by omega
  have hSR_le : SR.card ≤ 3 * k := by omega
  have hSR_sub : SR ⊆ UR := Finset.inter_subset_right
  have hSC_sub : SC ⊆ UC := Finset.inter_subset_right
  have hSM_sub : SM ⊆ UM := Finset.inter_subset_right
  have hSP_sub : SP ⊆ UP := Finset.inter_subset_right
  have hrounded := hresidual SR SC SM SP hSR_sub hSC_sub hSM_sub hSP_sub hSR_SC hSR_SM hSR_SP hSR_le
  have hX0R_card : (A0R \ SR).card = (s - s_abs) - SR.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.Subset.trans hSR_sub hURA0), hA0R]
  obtain ⟨M, hMm, hMin, hMcard⟩ := hrounded
  have hSR_le_A0 : SR.card ≤ s - s_abs := by
    calc SR.card ≤ A0R.card := Finset.card_le_card (Finset.Subset.trans hSR_sub hURA0)
      _ = s - s_abs := hA0R
  have hQM_disj_coords : ∀ p ∈ M, ∀ q ∈ Q,
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
    intro p hp q hq
    rcases hMin p hp with ⟨hpR, hpC, hpM, hpP⟩
    rcases Finset.mem_sdiff.mp hpR with ⟨hpA0R, hpSR⟩
    rcases Finset.mem_sdiff.mp hpC with ⟨hpA0C, hpSC⟩
    rcases Finset.mem_sdiff.mp hpM with ⟨hpA0M, hpSM⟩
    rcases Finset.mem_sdiff.mp hpP with ⟨hpA0P, hpSP⟩
    rcases hQav q hq with ⟨hqR, hqC, hqM, hqP⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hEq
      have hqUR : q.1 ∈ UR := by
        by_contra hnot
        exact hqR (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hEq ▸ hpA0R), hnot⟩)
      exact hpSR (Finset.mem_inter.mpr ⟨hEq ▸ Finset.mem_image_of_mem _ hq, hEq ▸ hqUR⟩)
    · intro hEq
      have hqUC : q.2 ∈ UC := by
        by_contra hnot
        exact hqC (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hEq ▸ hpA0C), hnot⟩)
      exact hpSC (Finset.mem_inter.mpr ⟨hEq ▸ Finset.mem_image_of_mem _ hq, hEq ▸ hqUC⟩)
    · intro hEq
      have hqA0M : dm q ∈ A0M := by rw [← hEq]; exact hpA0M
      have hqUM : dm q ∈ UM := by
        by_contra hnot
        exact hqM (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hqA0M, hnot⟩)
      have hpIM : dm p ∈ IM := by rw [hEq]; exact Finset.mem_image_of_mem _ hq
      have hpUM : dm p ∈ UM := by rw [hEq]; exact hqUM
      exact hpSM (Finset.mem_inter.mpr ⟨hpIM, hpUM⟩)
    · intro hEq
      have hqA0P : dp q ∈ A0P := by rw [← hEq]; exact hpA0P
      have hqUP : dp q ∈ UP := by
        by_contra hnot
        exact hqP (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hqA0P, hnot⟩)
      have hpIP : dp p ∈ IP := by rw [hEq]; exact Finset.mem_image_of_mem _ hq
      have hpUP : dp p ∈ UP := by rw [hEq]; exact hqUP
      exact hpSP (Finset.mem_inter.mpr ⟨hpIP, hpUP⟩)
  have hDisjQM : Disjoint Q M := by
    rw [Finset.disjoint_left]
    intro p hpQ hpM
    exact (hQM_disj_coords p hpM p hpQ).1 rfl
  have hQM_match : ∀ p ∈ Q ∪ M, ∀ q ∈ Q ∪ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
    intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hpQ | hpM <;>
    rcases Finset.mem_union.mp hq with hqQ | hqM
    · exact hQm p hpQ q hqQ hne
    · have h := hQM_disj_coords q hqM p hpQ
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    · exact hQM_disj_coords p hpM q hqQ
    · exact hMm p hpM q hqM hne
  have hQM_avoidB : ∀ p ∈ Q ∪ M, p.1 ∉ BR ∧ p.2 ∉ BC ∧ dm p ∉ BM ∧ dp p ∉ BP := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpQ | hpM
    · rcases hQav p hpQ with ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hB
        exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjR (hURA0 hU) hB⟩)
      · intro hB
        exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjC (hUCA0 hU) hB⟩)
      · intro hB
        exact h3 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjM (hUMA0 hU) hB⟩)
      · intro hB
        exact h4 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjP (hUPA0 hU) hB⟩)
    · rcases hMin p hpM with ⟨hpR, hpC, hpM', hpP⟩
      exact ⟨Finset.disjoint_left.mp hDisjR (Finset.mem_sdiff.mp hpR).1,
        Finset.disjoint_left.mp hDisjC (Finset.mem_sdiff.mp hpC).1,
        Finset.disjoint_left.mp hDisjM (Finset.mem_sdiff.mp hpM').1,
        Finset.disjoint_left.mp hDisjP (Finset.mem_sdiff.mp hpP).1⟩
  have hQM_card : n ≤ (Q ∪ M).card + s_abs + k_nib := by
    rw [Finset.card_union_of_disjoint hDisjQM]
    omega
  rcases finishInside n s_abs k_nib BR BC VR VC BM BP VM VP hmodn
    hVR hVC hVM hVP hBR hBC hBM hBP
    hBcovR hBcovC hBcovM hBcovP hBabs
    (Q ∪ M) hQM_match hQM_avoidB hQM_card with ⟨σ, hσ, hσQM⟩
  exact ⟨σ, hσ, fun q hq ↦ hσQM q (Finset.mem_union_left M hq)⟩

/-- 完整排列在公共行集上的图像确定了它所扩充的部分匹配。 -/
private lemma count_of_fixed_rows {n : ℕ} (R : Finset (Fin n))
    (G : Finset (Finset (Fin n × Fin n)))
    (hG : ∀ M ∈ G, M.image Prod.fst = R ∧
      ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ p ∈ M, σ p.1 = p.2) :
    G.card ≤ numToroidalQueens n := by
  let T : Finset (Equiv.Perm (Fin n)) := univ.filter IsToroidalQueens
  let restrict (σ : Equiv.Perm (Fin n)) := R.image (fun i ↦ (i, σ i))
  have sub : G ⊆ T.image restrict := by
    intro M hM
    obtain ⟨hR, σ, hσ, he⟩ := hG M hM
    refine mem_image.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩, ?_⟩
    change R.image (fun i ↦ (i, σ i)) = M
    rw [← hR, image_image]
    calc
      M.image ((fun i ↦ (i, σ i)) ∘ Prod.fst) = M.image id := by
        apply Finset.image_congr
        intro p hp
        exact Prod.ext rfl (he p hp)
      _ = M := image_id
  exact (card_le_card sub).trans card_image_le

private lemma lower (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
      0 < numToroidalQueens n ∧
      -3 - ε ≤ Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ) := by
  intro ε hε
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  filter_upwards [make_reserve h1 h2, h3 ε hε, hmod] with n h1n h2n hmodn
  dsimp only at h1n h2n
  set s := n / (Nat.log 2 n) ^ 2
  set k := n / (Nat.log 2 n) ^ 8
  set Δ := n / (Nat.log 2 n) ^ 40
  let dm : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
  rcases h1n with ⟨AR, AC, UR, UC, AM, AP, UM, UP, D,
    hUR, hUC, hUM, hUP, hAR, hAC, hAM, hAP, hDlo, hDhi,
    hdegR, hdegC, hdegM, hdegP, hcovR, hcovC, hcovM, hcovP, hAbs⟩
  rcases h2n AR AC AM AP D ⟨hAR, hAC, hAM, hAP, hDlo, hDhi, hdegR, hdegC, hdegM, hdegP⟩ with
    ⟨R, G, hGpos, hGlog, hG⟩
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  have hcount : G.card ≤ numToroidalQueens n := by
    apply count_of_fixed_rows R G
    intro M hM
    obtain ⟨hrows, hm, ha, hc⟩ := hG M hM
    refine ⟨hrows, ?_⟩
    rcases coverOutside n s k AR AC UR UC AM AP UM UP hodd hAR hAC hAM hAP hUR hUC hUM hUP
      hcovR hcovC hcovM hcovP M hm ha hc with
      ⟨Q, hMQ, hQm, hQav, hQr, hQc, hQdm, hQdp, hQcard⟩
    rcases hAbs Q hQm hQav hQr hQc hQdm hQdp hQcard with ⟨σ, hσ, hQσ⟩
    exact ⟨σ, hσ, fun p hp ↦ hQσ p (hMQ hp)⟩
  refine ⟨lt_of_lt_of_le hGpos hcount, hGlog.trans ?_⟩
  have hle := Real.log_le_log (Nat.cast_pos.mpr hGpos : (0 : ℝ) < G.card)
    (Nat.cast_le.mpr hcount : (G.card : ℝ) ≤ numToroidalQueens n)
  exact sub_le_sub (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)) le_rfl

theorem main : H1 → H2 → H3 → type_of% @Green97.green_97.variants.bowtell_keevash := by
  intro h1 h2 h3
  have hlower := lower h1 h2 h3
  have hlog : Tendsto
      (fun n : ℕ ↦ Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      toroidalDegrees (𝓝 (-3)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [QueenBound.upper (ε / 2) hε2, hlower (ε / 2) hε2] with n hu hl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hl.2]
  have hexp := (Real.continuous_exp.tendsto (-3)).comp hlog
  refine hexp.congr' ?_
  have hge1 : ∀ᶠ n : ℕ in toroidalDegrees, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  filter_upwards [hge1, hlower 1 one_pos] with n hn hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hT_pos : (0 : ℝ) < (numToroidalQueens n : ℝ) := Nat.cast_pos.2 hpos.1
  simp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log hn_pos, Real.rpow_def_of_pos hT_pos]
  congr 1
  ring

end OMA.R_Green97_green_97_variants_bowtell_keevash_R2
