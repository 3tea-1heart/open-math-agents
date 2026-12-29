import OMAReductions.R_g_mms_universal_constant_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Fixed-n MMS approximation: small n, NIDO normalization, and valid reductions R1 & R2

Reduction R1 of `g-mms-universal-constant.R1.H2`.

Proves inside the reduction (zero `sorry`, standard axioms):
- `n = 1` (1-MMS) and `n = 2` (1-MMS by cut-and-choose);
- Reduction from arbitrary nonnegative additive valuations to normalized identically ordered
  (`NIDO`) instances via exact maximin partitions, rescaling, sorting, and Hall's theorem
  (adapted from `OMA79H1.normsort`, Lin-Liu-Tao-Wu-Zhang arXiv 2611.33052v2);
- Single-item valid reduction `R1` (eliminating `w i g ≥ c`) and pair valid reduction `R2`
  (eliminating `w i g_{n-1} + w i g_n ≥ c` when `n + 1 ≤ m`, via pigeonhole);
- Monotonicity wrapper `c'(n) = min (c'(n - 1)) (c_H3 n)` so `H3` needs no monotonicity assumption.

Leaves three genuine subproblems on R1+R2-irreducible normalized ordered instances:
- `H1` (`n = 3`, `4/5`-MMS; known `11/12 > 4/5`, Feige-Sapir-Tauber 2021);
- `H2` (`n = 4`, `4/5`-MMS; known `4/5`, Feige-Sapir-Tauber 2021);
- `H3` (`n ≥ 5`, existence of some `c(n) > 7/9` for each fixed `n`).
-/

open Finset
open OMA.S_g_mms_universal_constant

namespace OMA.R_g_mms_universal_constant_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin 3 → Fin m → ℝ) (P : Fin 3 → Fin m → Fin 3),
    (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
    (∀ i k, OMA.S_g_mms_universal_constant.bundle (w i) (P i) k = 1) →
    (∀ i g, w i g < 4/5) →
    (∀ (hm : 4 ≤ m) (i : Fin 3), w i ⟨2, by omega⟩ + w i ⟨3, by omega⟩ < 4/5) →
    ∃ a : Fin m → Fin 3, ∀ i, (4/5 : ℝ) ≤ OMA.S_g_mms_universal_constant.bundle (w i) a i

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin 4 → Fin m → ℝ) (P : Fin 4 → Fin m → Fin 4),
    (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
    (∀ i k, OMA.S_g_mms_universal_constant.bundle (w i) (P i) k = 1) →
    (∀ i g, w i g < 4/5) →
    (∀ (hm : 5 ≤ m) (i : Fin 4), w i ⟨3, by omega⟩ + w i ⟨4, by omega⟩ < 4/5) →
    ∃ a : Fin m → Fin 4, ∀ i, (4/5 : ℝ) ≤ OMA.S_g_mms_universal_constant.bundle (w i) a i

def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ c : ℝ, 7/9 < c ∧ ∀ (m : ℕ) (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n),
    (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
    (∀ i k, OMA.S_g_mms_universal_constant.bundle (w i) (P i) k = 1) →
    (∀ i g, w i g < c) →
    (∀ (hm : n + 1 ≤ m) (i : Fin n), w i ⟨n - 1, by omega⟩ + w i ⟨n, by omega⟩ < c) →
    ∃ a : Fin m → Fin n, ∀ i, c ≤ OMA.S_g_mms_universal_constant.bundle (w i) a i

theorem bundle_nonneg {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g)
    (a : Fin m → Fin n) (i : Fin n) : 0 ≤ bundle v a i :=
  sum_nonneg fun g _ => hv g

theorem sum_bundle {n m : ℕ} (v : Fin m → ℝ) (a : Fin m → Fin n) :
    ∑ k : Fin n, bundle v a k = ∑ g : Fin m, v g := by
  unfold bundle
  simpa [sum_filter] using sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))
    (f := fun k g => if a g = k then v g else 0) |>.trans (by
      refine sum_congr rfl fun g _ => by simp)

/-- Rescale each bundle of a partition to value 1 and sort each agent's goods descendingly;
Hall's marriage theorem transfers any allocation of the sorted instance back. -/
theorem normsort {n m : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (P : Fin n → Fin m → Fin n) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (h1 : ∀ i k, t i ≤ bundle (u i) (P i) k) :
    ∃ (w : Fin n → Fin m → ℝ) (Q : Fin n → Fin m → Fin n),
      (∀ i g, 0 ≤ w i g) ∧ (∀ i, Antitone (w i)) ∧ (∀ i k, bundle (w i) (Q i) k = 1) ∧
      ∀ A : Fin m → Fin n, ∃ a : Fin m → Fin n,
        ∀ i, t i * bundle (w i) A i ≤ bundle (u i) a i := by
  classical
  set w0 : Fin n → Fin m → ℝ := fun i g => u i g / bundle (u i) (P i) (P i g)
  have hβ : ∀ i g, 0 < bundle (u i) (P i) (P i g) := fun i g => (ht i).trans_le (h1 i _)
  have hw0 : ∀ i g, 0 ≤ w0 i g := fun i g => div_nonneg (hu i g) (hβ i g).le
  have huw : ∀ i g, t i * w0 i g ≤ u i g := fun i g => by
    calc t i * w0 i g ≤ bundle (u i) (P i) (P i g) * w0 i g :=
          mul_le_mul_of_nonneg_right (h1 i _) (hw0 i g)
      _ = u i g := by have := (hβ i g).ne'; simp only [w0]; field_simp
  have hcls : ∀ i k, ∑ g ∈ univ.filter (fun g => P i g = k), w0 i g = 1 := fun i k => by
    rw [sum_congr rfl (g := fun g => u i g / bundle (u i) (P i) k)
      fun g hg => by simp only [w0, (mem_filter.mp hg).2], ← sum_div]
    exact div_self ((ht i).trans_le (h1 i k)).ne'
  set σ : Fin n → Equiv.Perm (Fin m) := fun i => Tuple.sort (fun g => -w0 i g)
  have hσ : ∀ i, Antitone (fun g => w0 i (σ i g)) := fun i a b hab =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun g => -w0 i g) hab)
  refine ⟨fun i r => w0 i (σ i r), fun i r => P i (σ i r), fun i r => hw0 _ _, hσ, fun i k => ?_, ?_⟩
  · unfold bundle
    rw [sum_filter, Equiv.sum_comp (σ i) (fun g => if P i g = k then w0 i g else 0), ← sum_filter]
    exact hcls i k
  · intro A
    obtain ⟨f, hfi, hf⟩ : ∃ f : Fin m → Fin m, Function.Injective f ∧
        ∀ r : Fin m, f r ∈ univ.filter (fun g => w0 (A r) (σ (A r) r) ≤ w0 (A r) g) := by
      apply (all_card_le_biUnion_card_iff_exists_injective _).1
      intro s
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      calc s.card ≤ (Iic (s.max' hs)).card := card_le_card fun q hq => mem_Iic.mpr (le_max' s q hq)
        _ = ((Iic (s.max' hs)).image (σ (A (s.max' hs)))).card :=
          (card_image_of_injective _ (σ _).injective).symm
        _ ≤ (univ.filter (fun g => w0 (A (s.max' hs)) (σ (A (s.max' hs)) (s.max' hs)) ≤
              w0 (A (s.max' hs)) g)).card := card_le_card fun g hg => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hg
          exact mem_filter.mpr ⟨mem_univ _, hσ _ (mem_Iic.mp hq)⟩
        _ ≤ _ := card_le_card (subset_biUnion_of_mem
          (fun r : Fin m => univ.filter fun g => w0 (A r) (σ (A r) r) ≤ w0 (A r) g) (max'_mem s hs))
    set e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
    refine ⟨fun g => A (e.symm g), fun i => ?_⟩
    have e1 : bundle (u i) (fun g => A (e.symm g)) i = ∑ r : Fin m, if A r = i then u i (f r) else 0 := by
      unfold bundle
      rw [sum_filter, ← Equiv.sum_comp e]
      simp [e]
    rw [e1]
    unfold bundle
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun r _ => ?_
    by_cases hr : A r = i
    · have := (mem_filter.mp (hf r)).2
      rw [hr] at this
      simp only [hr, if_true]
      exact (mul_le_mul_of_nonneg_left this (ht i).le).trans (huw i _)
    · simp [hr]

/-- For `n = 1`, giving every good to agent 0 achieves value 1. -/
theorem nido_n1 {m : ℕ} (w : Fin 1 → Fin m → ℝ) (P : Fin 1 → Fin m → Fin 1)
    (hP : ∀ i k, bundle (w i) (P i) k = 1) :
    ∃ a : Fin m → Fin 1, ∀ i, (1 : ℝ) ≤ bundle (w i) a i := by
  refine ⟨fun _ => 0, fun i => ?_⟩
  fin_cases i
  show (1 : ℝ) ≤ bundle (w 0) (fun _ => 0) 0
  have h1 : (fun _ : Fin m => (0 : Fin 1)) = P 0 := by funext g; exact Subsingleton.elim _ _
  rw [h1, hP 0 0]

/-- For `n = 2`, cut-and-choose achieves value 1 for both agents. -/
theorem nido_n2 {m : ℕ} (w : Fin 2 → Fin m → ℝ) (P : Fin 2 → Fin m → Fin 2)
    (hP : ∀ i k, bundle (w i) (P i) k = 1) :
    ∃ a : Fin m → Fin 2, ∀ i, (1 : ℝ) ≤ bundle (w i) a i := by
  have hsum : bundle (w 1) (P 0) 0 + bundle (w 1) (P 0) 1 = 2 := by
    have h1 := sum_bundle (w 1) (P 0)
    have h2 := sum_bundle (w 1) (P 1)
    have : ∑ k : Fin 2, bundle (w 1) (P 1) k = 2 := by
      simp [Fin.sum_univ_two, hP 1 0, hP 1 1]; norm_num
    rw [Fin.sum_univ_two] at h1
    linarith
  by_cases h0 : (1 : ℝ) ≤ bundle (w 1) (P 0) 0
  · refine ⟨fun g => if P 0 g = 0 then 1 else 0, fun i => ?_⟩
    fin_cases i
    · show (1 : ℝ) ≤ bundle (w 0) (fun g => if P 0 g = 0 then (1 : Fin 2) else 0) 0
      have : bundle (w 0) (fun g => if P 0 g = 0 then (1 : Fin 2) else 0) 0 =
          bundle (w 0) (P 0) 1 := by
        unfold bundle; congr 1; ext g; simp only [mem_filter, mem_univ, true_and]
        have hx : P 0 g = 0 ∨ P 0 g = 1 := by
          have := (P 0 g).isLt; omega
        rcases hx with hx | hx <;> simp [hx]
      rw [this, hP 0 1]
    · show (1 : ℝ) ≤ bundle (w 1) (fun g => if P 0 g = 0 then (1 : Fin 2) else 0) 1
      have : bundle (w 1) (fun g => if P 0 g = 0 then (1 : Fin 2) else 0) 1 =
          bundle (w 1) (P 0) 0 := by
        unfold bundle; congr 1; ext g; simp only [mem_filter, mem_univ, true_and]
        split_ifs with h <;> simp [h]
      rw [this]; exact h0
  · refine ⟨P 0, fun i => ?_⟩
    fin_cases i
    · show (1 : ℝ) ≤ bundle (w 0) (P 0) 0; rw [hP 0 0]
    · show (1 : ℝ) ≤ bundle (w 1) (P 0) 1; linarith

/-- Helper: merge two distinct bundles `a ≠ b` of a `(k + 1)`-partition into a `k`-partition. -/
theorem exists_merge_two {k : ℕ} (a b : Fin (k + 1)) (hab : a ≠ b) :
    ∃ φ : Fin (k + 1) → Fin k, ∃ c : Fin k,
      (∀ x, φ x = c ↔ x = a ∨ x = b) ∧
      ∀ r, r ≠ c → ∀ x, φ x = r ↔ x = b.succAbove r := by
  have hmem : ∃ c : Fin k, b.succAbove c = a := by
    obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hab
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hmem
  let φ : Fin (k + 1) → Fin k := fun x =>
    if h : x = b then c else Classical.choose (Fin.exists_succAbove_eq h)
  have hφ_ne : ∀ r : Fin k, φ (b.succAbove r) = r := by
    intro r
    have hne : b.succAbove r ≠ b := Fin.succAbove_ne b r
    simp only [φ, dif_neg hne]
    exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
  refine ⟨φ, c, fun x => ?_, fun r hrc x => ?_⟩
  · constructor
    · intro hx
      by_cases hb : x = b
      · exact Or.inr hb
      · left
        have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hb)
        simp only [φ, dif_neg hb] at hx
        rw [← hspec, hx, hc]
    · rintro (rfl | rfl)
      · rw [← hc]; exact hφ_ne c
      · simp [φ]
  · constructor
    · intro hx
      by_cases hb : x = b
      · simp [φ, hb] at hx; exact absurd hx.symm hrc
      · have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hb)
        simp only [φ, dif_neg hb] at hx
        rw [← hspec, hx]
    · rintro rfl; exact hφ_ne r

/-- Single-item valid reduction `R1`: if `c ≤ w i0 g0`, give `g0` to `i0` and reduce to `k` agents. -/
theorem valid_R1 {k m : ℕ} (hk : 0 < k) {c : ℝ}
    (w : Fin (k + 1) → Fin (m + 1) → ℝ) (P : Fin (k + 1) → Fin (m + 1) → Fin (k + 1))
    (hw0 : ∀ i g, 0 ≤ w i g) (hP : ∀ i b, bundle (w i) (P i) b = 1)
    (i0 : Fin (k + 1)) (g0 : Fin (m + 1)) (hg0 : c ≤ w i0 g0)
    (ih : ∀ (m' : ℕ) (w' : Fin k → Fin m' → ℝ) (P' : Fin k → Fin m' → Fin k),
      (∀ i g, 0 ≤ w' i g) → (∀ i, Antitone (w' i)) → (∀ i b, bundle (w' i) (P' i) b = 1) →
      ∃ a' : Fin m' → Fin k, ∀ i, c ≤ bundle (w' i) a' i) :
    ∃ a : Fin (m + 1) → Fin (k + 1), ∀ i, c ≤ bundle (w i) a i := by
  let u : Fin k → Fin m → ℝ := fun j g => w (i0.succAbove j) (g0.succAbove g)
  have hu0 : ∀ j g, 0 ≤ u j g := fun j g => hw0 _ _
  have hpart : ∀ j : Fin k, ∃ q : Fin m → Fin k, ∀ r, 1 ≤ bundle (u j) q r := by
    intro j
    let a := P (i0.succAbove j) g0
    let b := a.succAbove ⟨0, hk⟩
    have hab : a ≠ b := (Fin.succAbove_ne a _).symm
    obtain ⟨φ, cr, hcr, hother⟩ := exists_merge_two a b hab
    refine ⟨fun g => φ (P (i0.succAbove j) (g0.succAbove g)), fun r => ?_⟩
    by_cases hrc : r = cr
    · subst hrc
      have hsum_rem : bundle (u j) (fun g => φ (P (i0.succAbove j) (g0.succAbove g))) r =
          (bundle (w (i0.succAbove j)) (P (i0.succAbove j)) a - w (i0.succAbove j) g0) +
          bundle (w (i0.succAbove j)) (P (i0.succAbove j)) b := by
        have e_all : bundle (w (i0.succAbove j)) (P (i0.succAbove j)) a +
            bundle (w (i0.succAbove j)) (P (i0.succAbove j)) b =
            ∑ x : Fin (m + 1), if φ (P (i0.succAbove j) x) = r then w (i0.succAbove j) x else 0 := by
          unfold bundle
          rw [sum_filter, sum_filter, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          simp only [hcr]
          by_cases h1 : P (i0.succAbove j) x = a <;> by_cases h2 : P (i0.succAbove j) x = b
          · exact absurd (h1.symm.trans h2) hab
          · simp [h1, hab]
          · simp [h2, hab.symm]
          · simp [h1, h2]
        rw [Fin.sum_univ_succAbove _ g0] at e_all
        have hga : φ (P (i0.succAbove j) g0) = r := (hcr _).2 (Or.inl rfl)
        simp only [hga, if_true] at e_all
        unfold bundle at e_all ⊢
        rw [sum_filter]
        dsimp only [u]
        linarith
      rw [hsum_rem, hP _ a, hP _ b]
      have hle : w (i0.succAbove j) g0 ≤ bundle (w (i0.succAbove j)) (P (i0.succAbove j)) a :=
        single_le_sum (fun x _ => hw0 _ x) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      rw [hP _ a] at hle
      linarith
    · have heq : bundle (u j) (fun g => φ (P (i0.succAbove j) (g0.succAbove g))) r =
          bundle (w (i0.succAbove j)) (P (i0.succAbove j)) (b.succAbove r) := by
        unfold bundle
        rw [sum_filter, sum_filter, Fin.sum_univ_succAbove _ g0]
        have hg0ne : P (i0.succAbove j) g0 ≠ b.succAbove r := fun h => by
          have h1 : φ (P (i0.succAbove j) g0) = r := (hother r hrc _).2 h
          have h2 : φ (P (i0.succAbove j) g0) = cr := (hcr _).2 (Or.inl rfl)
          exact hrc (h1.symm.trans h2)
        simp only [hg0ne, if_false, zero_add]
        refine sum_congr rfl fun g _ => ?_
        simp only [hother r hrc, u]
      rw [heq, hP]
  choose Q hQ using hpart
  obtain ⟨w', Q', hw'0, hw'anti, hQ', trans⟩ :=
    normsort u hu0 Q (fun _ => 1) (fun _ => by norm_num) hQ
  obtain ⟨A', hA'⟩ := ih m w' Q' hw'0 hw'anti hQ'
  obtain ⟨a', ha'⟩ := trans A'
  let a : Fin (m + 1) → Fin (k + 1) := fun x =>
    if h : x = g0 then i0 else i0.succAbove (a' (Classical.choose (Fin.exists_succAbove_eq h)))
  refine ⟨a, fun i => ?_⟩
  by_cases hi : i = i0
  · subst hi
    refine le_trans hg0 ?_
    exact single_le_sum (fun x _ => hw0 _ x) (mem_filter.mpr ⟨mem_univ _, by simp [a]⟩)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have hval : bundle (w (i0.succAbove j)) a (i0.succAbove j) = bundle (u j) a' j := by
      unfold bundle
      rw [sum_filter, sum_filter, Fin.sum_univ_succAbove _ g0]
      have hg0ne : a g0 ≠ i0.succAbove j := by simp [a]
      simp only [hg0ne, if_false, zero_add]
      refine sum_congr rfl fun g _ => ?_
      have hne : g0.succAbove g ≠ g0 := Fin.succAbove_ne g0 g
      have ha_g : a (g0.succAbove g) = i0.succAbove (a' g) := by
        dsimp only [a]
        rw [dif_neg hne]
        congr 2
        exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      rw [ha_g]
      simp only [Fin.succAbove_right_injective.eq_iff, u]
    rw [hval]
    have := ha' j
    simp only [one_mul] at this
    exact (hA' j).trans this

/-- Pair valid reduction `R2`: when `k + 2 ≤ m + 2`, if `c ≤ w i0 ⟨k⟩ + w i0 ⟨k+1⟩`,
allocate `{⟨k⟩, ⟨k+1⟩}` to `i0` and reduce to `k` agents (using pigeonhole for `w j g1 + w j g2 ≤ 1`). -/
theorem valid_R2 {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) {c : ℝ}
    (w : Fin (k + 1) → Fin (m + 2) → ℝ) (P : Fin (k + 1) → Fin (m + 2) → Fin (k + 1))
    (hw0 : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hP : ∀ i b, bundle (w i) (P i) b = 1)
    (i0 : Fin (k + 1))
    (hp : c ≤ w i0 ⟨k, by omega⟩ + w i0 ⟨k + 1, by omega⟩)
    (ih : ∀ (m' : ℕ) (w' : Fin k → Fin m' → ℝ) (P' : Fin k → Fin m' → Fin k),
      (∀ i g, 0 ≤ w' i g) → (∀ i, Antitone (w' i)) → (∀ i b, bundle (w' i) (P' i) b = 1) →
      ∃ a' : Fin m' → Fin k, ∀ i, c ≤ bundle (w' i) a' i) :
    ∃ a : Fin (m + 2) → Fin (k + 1), ∀ i, c ≤ bundle (w i) a i := by
  let g1 : Fin (m + 2) := ⟨k, by omega⟩
  let g2 : Fin (m + 2) := ⟨k + 1, by omega⟩
  have hg12 : g1 ≠ g2 := by intro h; have := congrArg Fin.val h; dsimp [g1, g2] at this; omega
  let emb : Fin m → Fin (m + 2) := fun g =>
    if h : g.val < k then ⟨g.val, by omega⟩ else ⟨g.val + 2, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h
    dsimp [emb] at h
    split_ifs at h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hemb_ne1 : ∀ g, emb g ≠ g1 := fun g h => by
    dsimp [emb, g1] at h; split_ifs at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
  have hemb_ne2 : ∀ g, emb g ≠ g2 := fun g h => by
    dsimp [emb, g2] at h; split_ifs at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
  have hemb_surj : ∀ x : Fin (m + 2), x ≠ g1 → x ≠ g2 → ∃ g : Fin m, emb g = x := by
    intro x h1 h2
    have hv1 : x.val ≠ k := fun h => h1 (Fin.ext h)
    have hv2 : x.val ≠ k + 1 := fun h => h2 (Fin.ext h)
    by_cases hlt : x.val < k
    · exact ⟨⟨x.val, by omega⟩, by dsimp [emb]; simp [hlt]⟩
    · exact ⟨⟨x.val - 2, by omega⟩, by
        dsimp [emb]
        rw [if_neg (by omega : ¬ x.val - 2 < k)]
        exact Fin.ext (by dsimp; omega)⟩
  let u : Fin k → Fin m → ℝ := fun j g => w (i0.succAbove j) (emb g)
  have hu0 : ∀ j g, 0 ≤ u j g := fun j g => hw0 _ _
  -- Pigeonhole: for every agent i, w i g1 + w i g2 ≤ 1.
  have hpig : ∀ i : Fin (k + 1), w i g1 + w i g2 ≤ 1 := by
    intro i
    have hcard : Fintype.card (Fin (k + 1)) < Fintype.card (Fin (k + 2)) := by simp
    let f : Fin (k + 2) → Fin (k + 1) := fun t => P i ⟨t.val, by omega⟩
    obtain ⟨t1, t2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    let x1 : Fin (m + 2) := ⟨t1.val, by omega⟩
    let x2 : Fin (m + 2) := ⟨t2.val, by omega⟩
    have hxne : x1 ≠ x2 := fun h => hne (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h))
    have hsub : ({x1, x2} : Finset (Fin (m + 2))) ⊆ univ.filter (fun x => P i x = f t1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx2
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · rw [mem_singleton.mp hx2]; exact mem_filter.mpr ⟨mem_univ _, heq.symm⟩
    have hsum_le : w i x1 + w i x2 ≤ bundle (w i) (P i) (f t1) := by
      calc w i x1 + w i x2 = ∑ x ∈ ({x1, x2} : Finset _), w i x := (sum_pair hxne).symm
        _ ≤ ∑ x ∈ univ.filter (fun x => P i x = f t1), w i x :=
            sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw0 i x)
    rw [hP i (f t1)] at hsum_le
    have hpair : w i g1 + w i g2 ≤ w i x1 + w i x2 := by
      have ht1 : t1.val ≤ k + 1 := Nat.lt_succ_iff.mp t1.isLt
      have ht2 : t2.val ≤ k + 1 := Nat.lt_succ_iff.mp t2.isLt
      have hne_v : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · have h1 : w i g1 ≤ w i x1 := hanti i (Fin.mk_le_mk.mpr (by omega))
        have h2 : w i g2 ≤ w i x2 := hanti i (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have h1 : w i g1 ≤ w i x2 := hanti i (Fin.mk_le_mk.mpr (by omega))
        have h2 : w i g2 ≤ w i x1 := hanti i (Fin.mk_le_mk.mpr (by omega))
        linarith
    linarith
  -- Helper: sum over Fin (m+2) splits into g1, g2, and emb image.
  have sum_split : ∀ F : Fin (m + 2) → ℝ,
      ∑ x : Fin (m + 2), F x = F g1 + F g2 + ∑ g : Fin m, F (emb g) := by
    intro F
    have hdisj : Disjoint ({g1, g2} : Finset (Fin (m + 2))) (univ.image emb) := by
      rw [disjoint_left]
      intro x hx1 hx2
      obtain ⟨g, _, rfl⟩ := mem_image.mp hx2
      rcases mem_insert.mp hx1 with h | h
      · exact hemb_ne1 g h
      · exact hemb_ne2 g (mem_singleton.mp h)
    have hunion : ({g1, g2} : Finset (Fin (m + 2))) ∪ (univ.image emb) = univ := by
      ext x; simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, iff_true]
      by_cases h1 : x = g1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x = g2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (hemb_surj x h1 h2)
    rw [← hunion, sum_union hdisj, sum_pair hg12, sum_image (fun x _ y _ h => hemb_inj h)]
  have hpart : ∀ j : Fin k, ∃ q : Fin m → Fin k, ∀ r, 1 ≤ bundle (u j) q r := by
    intro j
    let a := P (i0.succAbove j) g1
    let b := if P (i0.succAbove j) g2 ≠ a then P (i0.succAbove j) g2 else a.succAbove ⟨0, hk⟩
    have hab : a ≠ b := by
      by_cases h : P (i0.succAbove j) g2 ≠ a
      · simp only [b, if_pos h]; exact h.symm
      · simp only [b, if_neg h]; exact (Fin.succAbove_ne a _).symm
    have hg2_ab : P (i0.succAbove j) g2 = a ∨ P (i0.succAbove j) g2 = b := by
      by_cases h : P (i0.succAbove j) g2 ≠ a
      · exact Or.inr (by simp [b, h])
      · push Not at h; exact Or.inl h
    obtain ⟨φ, cr, hcr, hother⟩ := exists_merge_two a b hab
    refine ⟨fun g => φ (P (i0.succAbove j) (emb g)), fun r => ?_⟩
    by_cases hrc : r = cr
    · subst hrc
      have e_all : bundle (w (i0.succAbove j)) (P (i0.succAbove j)) a +
          bundle (w (i0.succAbove j)) (P (i0.succAbove j)) b =
          ∑ x : Fin (m + 2), if φ (P (i0.succAbove j) x) = r then w (i0.succAbove j) x else 0 := by
        unfold bundle
        rw [sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [hcr]
        by_cases h1 : P (i0.succAbove j) x = a <;> by_cases h2 : P (i0.succAbove j) x = b
        · exact absurd (h1.symm.trans h2) hab
        · simp [h1, hab]
        · simp [h2, hab.symm]
        · simp [h1, h2]
      rw [sum_split] at e_all
      have hga1 : φ (P (i0.succAbove j) g1) = r := (hcr _).2 (Or.inl rfl)
      have hga2 : φ (P (i0.succAbove j) g2) = r := (hcr _).2 hg2_ab
      simp only [hga1, hga2, if_true] at e_all
      have hsum_rem : bundle (u j) (fun g => φ (P (i0.succAbove j) (emb g))) r =
          ∑ g : Fin m, if φ (P (i0.succAbove j) (emb g)) = r then w (i0.succAbove j) (emb g) else 0 := by
        unfold bundle; rw [sum_filter]
      rw [hP _ a, hP _ b] at e_all
      have hpg := hpig (i0.succAbove j)
      linarith
    · have heq : bundle (u j) (fun g => φ (P (i0.succAbove j) (emb g))) r =
          bundle (w (i0.succAbove j)) (P (i0.succAbove j)) (b.succAbove r) := by
        unfold bundle
        rw [sum_filter, sum_filter, sum_split]
        have hg1ne : P (i0.succAbove j) g1 ≠ b.succAbove r := fun h =>
          hrc (((hother r hrc _).2 h).symm.trans ((hcr _).2 (Or.inl rfl)))
        have hg2ne : P (i0.succAbove j) g2 ≠ b.succAbove r := fun h =>
          hrc (((hother r hrc _).2 h).symm.trans ((hcr _).2 hg2_ab))
        simp only [hg1ne, hg2ne, if_false, zero_add]
        refine sum_congr rfl fun g _ => ?_
        simp only [hother r hrc, u]
      rw [heq, hP]
  choose Q hQ using hpart
  obtain ⟨w', Q', hw'0, hw'anti, hQ', trans⟩ :=
    normsort u hu0 Q (fun _ => 1) (fun _ => by norm_num) hQ
  obtain ⟨A', hA'⟩ := ih m w' Q' hw'0 hw'anti hQ'
  obtain ⟨a', ha'⟩ := trans A'
  let a : Fin (m + 2) → Fin (k + 1) := fun x =>
    if h1 : x = g1 then i0
    else if h2 : x = g2 then i0
    else i0.succAbove (a' (Classical.choose (hemb_surj x h1 h2)))
  refine ⟨a, fun i => ?_⟩
  by_cases hi : i = i0
  · subst i
    refine le_trans hp ?_
    have hsub : ({g1, g2} : Finset (Fin (m + 2))) ⊆ univ.filter (fun x => a x = i0) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx2
      · exact mem_filter.mpr ⟨mem_univ _, by simp [a]⟩
      · rw [mem_singleton.mp hx2]; exact mem_filter.mpr ⟨mem_univ _, by simp [a]⟩
    calc w i0 g1 + w i0 g2 = ∑ x ∈ ({g1, g2} : Finset _), w i0 x := (sum_pair hg12).symm
      _ ≤ bundle (w i0) a i0 := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw0 i0 x)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have hval : bundle (w (i0.succAbove j)) a (i0.succAbove j) = bundle (u j) a' j := by
      unfold bundle
      rw [sum_filter, sum_filter, sum_split]
      have hne0 : i0 ≠ i0.succAbove j := (Fin.succAbove_ne i0 j).symm
      have hg1_eq : a g1 = i0 := by simp [a]
      have hg2_eq : a g2 = i0 := by simp [a, hg12.symm]
      rw [hg1_eq, hg2_eq, if_neg hne0, if_neg hne0, zero_add, zero_add]
      refine sum_congr rfl fun g _ => ?_
      have hn1 := hemb_ne1 g
      have hn2 := hemb_ne2 g
      have ha_g : a (emb g) = i0.succAbove (a' g) := by
        dsimp only [a]
        rw [dif_neg hn1, dif_neg hn2]
        congr 2
        exact hemb_inj (Classical.choose_spec (hemb_surj (emb g) hn1 hn2))
      rw [ha_g]
      simp only [Fin.succAbove_right_injective.eq_iff, u]
    rw [hval]
    have := ha' j
    simp only [one_mul] at this
    exact (hA' j).trans this

/-- Induction over all `n ≥ 1` on normalized ordered instances, with a monotone threshold `c' n`. -/
theorem nido_all (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ n : ℕ, 0 < n → ∃ c : ℝ, 7/9 < c ∧ ∀ (m : ℕ) (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n),
      (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) → (∀ i b, bundle (w i) (P i) b = 1) →
      ∃ a : Fin m → Fin n, ∀ i, c ≤ bundle (w i) a i := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, by norm_num, fun m w P _ _ hP => nido_n1 w P hP⟩
    have hk : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨cprev, hcprev_gt, hprev⟩ := ih hk
    -- Target constant `ctgt` for `n = k + 1` and its irreducible solver `hcore`.
    have hstep : ∃ ctgt : ℝ, 7/9 < ctgt ∧
        ∀ (m : ℕ) (w : Fin (k + 1) → Fin m → ℝ) (P : Fin (k + 1) → Fin m → Fin (k + 1)),
          (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) → (∀ i b, bundle (w i) (P i) b = 1) →
          (∀ i g, w i g < ctgt) →
          (∀ (hm : k + 2 ≤ m) (i : Fin (k + 1)), w i ⟨k, by omega⟩ + w i ⟨k + 1, by omega⟩ < ctgt) →
          ∃ a : Fin m → Fin (k + 1), ∀ i, ctgt ≤ bundle (w i) a i := by
      by_cases hk2 : k = 2
      · subst hk2; exact ⟨4/5, by norm_num, h1⟩
      by_cases hk3 : k = 3
      · subst hk3; exact ⟨4/5, by norm_num, h2⟩
      by_cases hk1 : k = 1
      · subst hk1
        exact ⟨1, by norm_num, fun m w P _ _ hP _ _ => nido_n2 w P hP⟩
      have hge5 : 5 ≤ k + 1 := by omega
      obtain ⟨ch, hch_gt, hch⟩ := h3 (k + 1) hge5
      exact ⟨ch, hch_gt, fun m w P hw0 hanti hP hR1 hR2 =>
        hch m w P hw0 hanti hP hR1 (fun hm i => hR2 hm i)⟩
    obtain ⟨ctgt, hctgt_gt, hcore⟩ := hstep
    let c := min cprev ctgt
    have hc_gt : 7/9 < c := lt_min hcprev_gt hctgt_gt
    have hc_prev : c ≤ cprev := min_le_left _ _
    have hc_tgt : c ≤ ctgt := min_le_right _ _
    have hprev_c : ∀ (m' : ℕ) (w' : Fin k → Fin m' → ℝ) (P' : Fin k → Fin m' → Fin k),
        (∀ i g, 0 ≤ w' i g) → (∀ i, Antitone (w' i)) → (∀ i b, bundle (w' i) (P' i) b = 1) →
        ∃ a' : Fin m' → Fin k, ∀ i, c ≤ bundle (w' i) a' i := by
      intro m' w' P' hw0' hanti' hP'
      obtain ⟨a', ha'⟩ := hprev m' w' P' hw0' hanti' hP'
      exact ⟨a', fun i => hc_prev.trans (ha' i)⟩
    refine ⟨c, hc_gt, fun m w P hw0 hanti hP => ?_⟩
    by_cases hR1 : ∃ i0 g0, c ≤ w i0 g0
    · obtain ⟨i0, g0, hg0⟩ := hR1
      cases m with
      | zero => exact Fin.elim0 g0
      | succ m' => exact valid_R1 hk w P hw0 hP i0 g0 hg0 hprev_c
    · push Not at hR1
      by_cases hR2 : ∃ (hm : k + 2 ≤ m) (i0 : Fin (k + 1)), c ≤ w i0 ⟨k, by omega⟩ + w i0 ⟨k + 1, by omega⟩
      · obtain ⟨hm, i0, hp⟩ := hR2
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        exact valid_R2 hk (by omega) w P hw0 hanti hP i0 hp hprev_c
      · push Not at hR2
        -- Here every single item < c ≤ ctgt and every pair {k, k+1} < c ≤ ctgt.
        -- Apply hcore? Wait: hcore expects `< ctgt`, which follows from `< c ≤ ctgt`!
        obtain ⟨a, ha⟩ := hcore m w P hw0 hanti hP
          (fun i g => (hR1 i g).trans_le hc_tgt)
          (fun hm i => (hR2 hm i).trans_le hc_tgt)
        exact ⟨a, fun i => hc_tgt.trans (ha i)⟩

theorem main : H1 → H2 → H3 → OMA.R_g_mms_universal_constant_R1.H2 := by
  classical
  intro h1 h2 h3 n hn
  obtain ⟨c, hc_gt, hc_nido⟩ := nido_all h1 h2 h3 n hn
  refine ⟨c, hc_gt, fun m v hv => ?_⟩
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have hopt : ∀ u : Fin m → ℝ, ∃ P : Fin m → Fin n, ∀ P',
      univ.inf' hne (bundle u P') ≤ univ.inf' hne (bundle u P) := fun u => by
    obtain ⟨P, _, hP⟩ := exists_max_image (univ : Finset (Fin m → Fin n))
      (fun P' => univ.inf' hne (bundle u P')) univ_nonempty
    exact ⟨P, fun P' => hP P' (mem_univ P')⟩
  choose P hP using hopt
  set mu : (Fin m → ℝ) → ℝ := fun u => univ.inf' hne (bundle u (P u))
  have F2 : ∀ u (b : Fin m → Fin n) z, (∀ j, z ≤ bundle u b j) → z ≤ mu u := fun u b z hz =>
    (le_inf' hne _ fun j _ => hz j).trans (hP u b)
  by_cases hpos : ∃ j, 0 < mu (v j)
  · obtain ⟨j0, hj0⟩ := hpos
    set u : Fin n → Fin m → ℝ := fun i => if 0 < mu (v i) then v i else v j0
    have hu : ∀ i, 0 < mu (u i) ∧ ∀ g, 0 ≤ u i g := fun i => by
      by_cases h : 0 < mu (v i)
      · rw [show u i = v i from if_pos h]; exact ⟨h, hv i⟩
      · rw [show u i = v j0 from if_neg h]; exact ⟨hj0, hv j0⟩
    obtain ⟨w1, Q1, hw10, hw1anti, hQ1, T1⟩ :=
      normsort u (fun i g => (hu i).2 g) (fun i => P (u i))
        (fun i => mu (u i)) (fun i => (hu i).1) (fun i k => inf'_le _ (mem_univ k))
    obtain ⟨A1, hA1⟩ := hc_nido m w1 Q1 hw10 hw1anti hQ1
    obtain ⟨a, ha⟩ := T1 A1
    refine ⟨a, fun i b z hz => ?_⟩
    have hb0 : 0 ≤ bundle (v i) a i := bundle_nonneg (hv i) a i
    by_cases h : 0 < mu (v i)
    · have hui : u i = v i := if_pos h
      have hz' : z ≤ mu (u i) := by rw [hui]; exact F2 _ b z hz
      have e1 : mu (u i) * bundle (w1 i) A1 i ≤ bundle (v i) a i := by
        rw [← hui]; exact ha i
      have e2 : c ≤ bundle (w1 i) A1 i := hA1 i
      have hm1 : 0 < mu (u i) := (hu i).1
      nlinarith [mul_le_mul_of_nonneg_left e2 hm1.le]
    · nlinarith [(F2 _ b z hz).trans (not_lt.mp h)]
  · push Not at hpos
    exact ⟨fun _ => ⟨0, hn⟩, fun i b z hz => by
      nlinarith [(F2 _ b z hz).trans (hpos i), bundle_nonneg (hv i) (fun _ => ⟨0, hn⟩) i]⟩

end OMA.R_g_mms_universal_constant_R1_H2_R1
