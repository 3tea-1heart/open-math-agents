import OMAReductions.R_efx_existence_additive_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Proof of `efx-existence-additive.R1.H2.R1.H1`

Existence of complete EFX allocations for 3 agents with positive integer additive valuations
(Chaudhury–Garg–Mehlhorn 2020; simplified proof following Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta,
arXiv:2205.07638, Section 3).

1. **Non-degenerate perturbation:** Replace `w i g` by `W i g = 2^m * w i g + 2^(g.val)`.
   Since `∑ g ∈ S, 2^(g.val) < 2^m`, `W` preserves weak inequalities on `w` (so EFX for `W`
   implies EFX for `w`) and assigns strictly distinct values to distinct subsets of `Fin m`.
2. **Plaut–Roughgarden EFX-partition lemmas (`k = 2` and `k = 3`):** Obtained directly without
   recursion by maximizing `min` (for `k = 2`) or `4 * min + #{b | min < val b}` (for `k = 3`)
   over the finite set of partitions.
3. **Invariant and potential:** Maintain a 3-partition `a : Fin m → Fin 3` where bundles `0` and `1`
   are EFX-feasible for agent `0` and bundle `2` is EFX-feasible for agent `1` or agent `2`,
   maximizing `φ(a) = min (val 0 (bundle a 0)) (val 0 (bundle a 1))`. If no permutation of the
   bundles yields an EFX allocation, the Akrami et al. two-case reallocation strictly increases `φ`,
   contradicting maximality.
-/

namespace EFX3R1H2R1H1

open Finset OMA.S_efx_existence_additive

private lemma fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  match k with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr rfl)

section Perturbation

variable {m : ℕ}

private def pertWeight (w : Fin 3 → Fin m → ℕ) (i : Fin 3) (g : Fin m) : ℕ :=
  2 ^ m * w i g + 2 ^ g.val

private def val (W : Fin 3 → Fin m → ℕ) (i : Fin 3) (S : Finset (Fin m)) : ℕ :=
  ∑ g ∈ S, W i g

private lemma sum_two_pow_lt (S : Finset (Fin m)) :
    ∑ g ∈ S, 2 ^ g.val < 2 ^ m := by
  have hle : ∑ g ∈ S, 2 ^ g.val ≤ ∑ g : Fin m, 2 ^ g.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum : ∀ n : ℕ, ∑ g : Fin n, 2 ^ g.val + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
  have := hsum m
  omega

private lemma sum_two_pow_lt_of_lt {k : ℕ} (S : Finset (Fin m)) (hk : ∀ g ∈ S, g.val < k) :
    ∑ g ∈ S, 2 ^ g.val < 2 ^ k := by
  have h1 : ∀ n : ℕ, ∀ T : Finset ℕ, (∀ x ∈ T, x < n) → ∑ x ∈ T, 2 ^ x < 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro T hT
      have hTe : T = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; exact Nat.not_lt_zero x (hT x hx)
      rw [hTe]; simp
    | succ n ih =>
      intro T hT
      by_cases hn : n ∈ T
      · have hsub : ∀ x ∈ T.erase n, x < n := by
          intro x hx
          have hx1 := Finset.mem_of_mem_erase hx
          have hx2 := Finset.ne_of_mem_erase hx
          have := hT x hx1
          omega
        have hlt := ih (T.erase n) hsub
        have hsum : ∑ x ∈ T, 2 ^ x = 2 ^ n + ∑ x ∈ T.erase n, 2 ^ x := by
          rw [← Finset.add_sum_erase _ _ hn]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      · have hsub : ∀ x ∈ T, x < n := by
          intro x hx
          have := hT x hx
          have hne : x ≠ n := fun h => hn (h ▸ hx)
          omega
        have hlt := ih T hsub
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
  have himg : ∑ g ∈ S, 2 ^ g.val = ∑ x ∈ S.image Fin.val, 2 ^ x := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact Fin.ext h
  rw [himg]
  apply h1 k (S.image Fin.val)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
  exact hk g hg

private lemma sum_two_pow_inj {S T : Finset (Fin m)}
    (heq : ∑ g ∈ S, 2 ^ g.val = ∑ g ∈ T, 2 ^ g.val) : S = T := by
  by_contra hne
  let D := (S \ T) ∪ (T \ S)
  have hD : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext g
    constructor
    · intro hg
      by_contra hnot
      have : g ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
      rw [hempty] at this
      exact Finset.notMem_empty g this
    · intro hg
      by_contra hnot
      have : g ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
      rw [hempty] at this
      exact Finset.notMem_empty g this
  obtain ⟨gmax, hgmax_mem, hgmax_max⟩ := Finset.exists_max_image D Fin.val hD
  have hagree : ∀ g : Fin m, gmax.val < g.val → (g ∈ S ↔ g ∈ T) := by
    intro g hgt
    constructor
    · intro hgS
      by_contra hgT
      have hmem : g ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hgS, hgT⟩)
      have := hgmax_max g hmem
      omega
    · intro hgT
      by_contra hgS
      have hmem : g ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hgT, hgS⟩)
      have := hgmax_max g hmem
      omega
  let S_hi := S.filter (fun g => gmax.val < g.val)
  let T_hi := T.filter (fun g => gmax.val < g.val)
  let S_lo := S.filter (fun g => g.val ≤ gmax.val)
  let T_lo := T.filter (fun g => g.val ≤ gmax.val)
  have hhi_eq : S_hi = T_hi := by
    ext g
    simp only [S_hi, T_hi, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hagree g h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hagree g h2).mpr h1, h2⟩⟩
  have hS_split : ∑ g ∈ S, 2 ^ g.val = ∑ g ∈ S_hi, 2 ^ g.val + ∑ g ∈ S_lo, 2 ^ g.val := by
    have := Finset.sum_filter_add_sum_filter_not S (fun g : Fin m => gmax.val < g.val) (fun g => 2 ^ g.val)
    have hnot : S.filter (fun g => ¬ gmax.val < g.val) = S_lo := by
      ext g; simp only [S_lo, Finset.mem_filter, not_lt]
    rw [← hnot]
    exact this.symm
  have hT_split : ∑ g ∈ T, 2 ^ g.val = ∑ g ∈ T_hi, 2 ^ g.val + ∑ g ∈ T_lo, 2 ^ g.val := by
    have := Finset.sum_filter_add_sum_filter_not T (fun g : Fin m => gmax.val < g.val) (fun g => 2 ^ g.val)
    have hnot : T.filter (fun g => ¬ gmax.val < g.val) = T_lo := by
      ext g; simp only [T_lo, Finset.mem_filter, not_lt]
    rw [← hnot]
    exact this.symm
  have hlo_eq : ∑ g ∈ S_lo, 2 ^ g.val = ∑ g ∈ T_lo, 2 ^ g.val := by
    rw [hS_split, hT_split, hhi_eq] at heq
    omega
  rcases Finset.mem_union.mp hgmax_mem with hST | hTS
  · rcases Finset.mem_sdiff.mp hST with ⟨hgS, hgT⟩
    have hge : 2 ^ gmax.val ≤ ∑ g ∈ S_lo, 2 ^ g.val :=
      Finset.single_le_sum (f := fun g : Fin m => 2 ^ g.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hgS, le_refl _⟩)
    have hlt : ∑ g ∈ T_lo, 2 ^ g.val < 2 ^ gmax.val := by
      apply sum_two_pow_lt_of_lt T_lo
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hg1, hg2⟩
      have hne' : g ≠ gmax := fun h => hgT (h ▸ hg1)
      have : g.val ≠ gmax.val := fun h => hne' (Fin.ext h)
      omega
    omega
  · rcases Finset.mem_sdiff.mp hTS with ⟨hgT, hgS⟩
    have hge : 2 ^ gmax.val ≤ ∑ g ∈ T_lo, 2 ^ g.val :=
      Finset.single_le_sum (f := fun g : Fin m => 2 ^ g.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hgT, le_refl _⟩)
    have hlt : ∑ g ∈ S_lo, 2 ^ g.val < 2 ^ gmax.val := by
      apply sum_two_pow_lt_of_lt S_lo
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hg1, hg2⟩
      have hne' : g ≠ gmax := fun h => hgS (h ▸ hg1)
      have : g.val ≠ gmax.val := fun h => hne' (Fin.ext h)
      omega
    omega

private lemma val_pert_eq (w : Fin 3 → Fin m → ℕ) (i : Fin 3) (S : Finset (Fin m)) :
    val (pertWeight w) i S = 2 ^ m * (∑ g ∈ S, w i g) + ∑ g ∈ S, 2 ^ g.val := by
  simp only [val, pertWeight, Finset.sum_add_distrib, Finset.mul_sum]

private lemma val_pert_le_imp (w : Fin 3 → Fin m → ℕ) (i : Fin 3) {S T : Finset (Fin m)}
    (h : val (pertWeight w) i S ≤ val (pertWeight w) i T) :
    ∑ g ∈ S, w i g ≤ ∑ g ∈ T, w i g := by
  rw [val_pert_eq, val_pert_eq] at h
  have h1 := sum_two_pow_lt S
  have h2 := sum_two_pow_lt T
  by_contra hgt
  push Not at hgt
  have hmul : 2 ^ m * (∑ g ∈ T, w i g + 1) ≤ 2 ^ m * ∑ g ∈ S, w i g :=
    Nat.mul_le_mul_left (2 ^ m) hgt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private lemma val_pert_inj (w : Fin 3 → Fin m → ℕ) (i : Fin 3) {S T : Finset (Fin m)}
    (h : val (pertWeight w) i S = val (pertWeight w) i T) : S = T := by
  rw [val_pert_eq, val_pert_eq] at h
  have h1 := sum_two_pow_lt S
  have h2 := sum_two_pow_lt T
  have hmod : (∑ g ∈ S, 2 ^ g.val) = (∑ g ∈ T, 2 ^ g.val) := by
    have hm1 : (2 ^ m * (∑ g ∈ S, w i g) + ∑ g ∈ S, 2 ^ g.val) % 2 ^ m = ∑ g ∈ S, 2 ^ g.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hm2 : (2 ^ m * (∑ g ∈ T, w i g) + ∑ g ∈ T, 2 ^ g.val) % 2 ^ m = ∑ g ∈ T, 2 ^ g.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    rw [← hm1, ← hm2, h]
  exact sum_two_pow_inj hmod

private lemma val_pert_pos (w : Fin 3 → Fin m → ℕ) (hw : ∀ i g, 0 < w i g) (i : Fin 3) (g : Fin m) :
    0 < pertWeight w i g := by
  dsimp only [pertWeight]
  have := hw i g
  have : 0 < 2 ^ g.val := Nat.pos_of_ne_zero (by positivity)
  omega

end Perturbation

section Core

variable {m : ℕ} {W : Fin 3 → Fin m → ℕ}

private def bundle (a : Fin m → Fin 3) (k : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun g => a g = k)

private lemma bundle_disjoint (a : Fin m → Fin 3) {j k : Fin 3} (hjk : j ≠ k) :
    Disjoint (bundle a j) (bundle a k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hjk (h1.symm.trans h2)

private lemma mem_bundle_iff (a : Fin m → Fin 3) (k : Fin 3) (g : Fin m) :
    g ∈ bundle a k ↔ a g = k := by
  simp [bundle]

private lemma bundle_union_all (a : Fin m → Fin 3) :
    bundle a 0 ∪ bundle a 1 ∪ bundle a 2 = Finset.univ := by
  ext g
  simp only [Finset.mem_union, mem_bundle_iff, Finset.mem_univ, iff_true]
  rcases fin3_eq (a g) with h | h | h <;> simp [h]

private lemma val_erase_lt (hpos : ∀ i g, 0 < W i g) (i : Fin 3) {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∈ S) : val W i (S.erase g) < val W i S := by
  have h := Finset.add_sum_erase S (W i) hg
  have hp := hpos i g
  dsimp only [val]
  omega

private lemma val_insert_gt (hpos : ∀ i g, 0 < W i g) (i : Fin 3) {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∉ S) : val W i S < val W i (insert g S) := by
  dsimp only [val]
  rw [Finset.sum_insert hg]
  have hp := hpos i g
  omega

private lemma val_mono (i : Fin 3) {S T : Finset (Fin m)} (h : S ⊆ T) :
    val W i S ≤ val W i T :=
  Finset.sum_le_sum_of_subset h

private lemma val_union_disjoint (i : Fin 3) {S T : Finset (Fin m)} (h : Disjoint S T) :
    val W i (S ∪ T) = val W i S + val W i T :=
  Finset.sum_union h

/-- Agent `i` finds bundle `k` of `a` EFX-feasible. -/
private def EFXFeasible (W : Fin 3 → Fin m → ℕ) (i : Fin 3) (a : Fin m → Fin 3) (k : Fin 3) : Prop :=
  ∀ b : Fin 3, ∀ g ∈ bundle a b, val W i ((bundle a b).erase g) ≤ val W i (bundle a k)

private lemma efxFeasible_of_max (hpos : ∀ i g, 0 < W i g) (i : Fin 3) (a : Fin m → Fin 3)
    (k : Fin 3) (hmax : ∀ b : Fin 3, val W i (bundle a b) ≤ val W i (bundle a k)) :
    EFXFeasible W i a k := by
  intro b g hg
  exact le_trans (val_erase_lt hpos i hg).le (hmax b)

/-- A 3-partition constructed from three disjoint sets covering `univ`. -/
private def mkPart3 (X0 X1 : Finset (Fin m)) : Fin m → Fin 3 :=
  fun g => if g ∈ X0 then 0 else if g ∈ X1 then 1 else 2

private lemma bundle_mkPart3 {X0 X1 X2 : Finset (Fin m)}
    (h01 : Disjoint X0 X1) (h02 : Disjoint X0 X2) (h12 : Disjoint X1 X2)
    (hcov : X0 ∪ X1 ∪ X2 = Finset.univ) :
    bundle (mkPart3 X0 X1) 0 = X0 ∧
    bundle (mkPart3 X0 X1) 1 = X1 ∧
    bundle (mkPart3 X0 X1) 2 = X2 := by
  have hcov' : ∀ g : Fin m, g ∈ X0 ∨ g ∈ X1 ∨ g ∈ X2 := by
    intro g
    have : g ∈ X0 ∪ X1 ∪ X2 := by rw [hcov]; exact Finset.mem_univ g
    simpa [Finset.mem_union, or_assoc] using this
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp only [mem_bundle_iff, mkPart3]
    split_ifs with h0 h1 <;> simp_all
  · ext g
    simp only [mem_bundle_iff, mkPart3]
    split_ifs with h0 h1
    · simp only [Fin.reduceEq, false_iff]
      exact Finset.disjoint_left.mp h01 h0
    · simp [h1]
    · simp [h1]
  · ext g
    simp only [mem_bundle_iff, mkPart3]
    split_ifs with h0 h1
    · simp only [Fin.reduceEq, false_iff]
      exact Finset.disjoint_left.mp h02 h0
    · simp only [Fin.reduceEq, false_iff]
      exact Finset.disjoint_left.mp h12 h1
    · simp only [true_iff]
      rcases hcov' g with h | h | h
      · exact (h0 h).elim
      · exact (h1 h).elim
      · exact h

/-- Plaut–Roughgarden 2-partition lemma. -/
private lemma pr_two (hpos : ∀ i g, 0 < W i g) (i : Fin 3) (U S0 : Finset (Fin m)) (hS0 : S0 ⊆ U) :
    ∃ A : Finset (Fin m), A ⊆ U ∧
      min (val W i S0) (val W i (U \ S0)) ≤ min (val W i A) (val W i (U \ A)) ∧
      (∀ g ∈ U \ A, val W i ((U \ A).erase g) ≤ val W i A) ∧
      (∀ g ∈ A, val W i (A.erase g) ≤ val W i (U \ A)) := by
  let P := U.powerset
  have hne : P.Nonempty := ⟨S0, Finset.mem_powerset.mpr hS0⟩
  let f : Finset (Fin m) → ℕ := fun A => min (val W i A) (val W i (U \ A))
  obtain ⟨A, hAP, hAmax⟩ := Finset.exists_max_image P f hne
  have hAU : A ⊆ U := Finset.mem_powerset.mp hAP
  refine ⟨A, hAU, hAmax S0 (Finset.mem_powerset.mpr hS0), ?_, ?_⟩
  · intro g hg
    by_contra hgt
    push Not at hgt
    have hgU : g ∈ U := (Finset.mem_sdiff.mp hg).1
    have hgA : g ∉ A := (Finset.mem_sdiff.mp hg).2
    let A' := insert g A
    have hA'U : A' ⊆ U := Finset.insert_subset hgU hAU
    have hsdiff : U \ A' = (U \ A).erase g := by
      ext x
      simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    have h1 : val W i A < val W i A' := val_insert_gt hpos i hgA
    have h2 : val W i A < val W i (U \ A') := by rw [hsdiff]; exact hgt
    have hmin_lt : f A < f A' := by
      dsimp only [f]
      have hle : min (val W i A) (val W i (U \ A)) ≤ val W i A := min_le_left _ _
      exact lt_min (lt_of_le_of_lt hle h1) (lt_of_le_of_lt hle h2)
    have hle' := hAmax A' (Finset.mem_powerset.mpr hA'U)
    omega
  · intro g hg
    by_contra hgt
    push Not at hgt
    have hgU : g ∈ U := hAU hg
    let A' := A.erase g
    have hA'U : A' ⊆ U := (Finset.erase_subset g A).trans hAU
    have hsdiff : U \ A' = insert g (U \ A) := by
      ext x
      simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hxg : x = g
      · subst hxg; simp [hgU]
      · simp [hxg]
    have hgnot : g ∉ U \ A := fun h => (Finset.mem_sdiff.mp h).2 hg
    have h1 : val W i (U \ A) < val W i A' := hgt
    have h2 : val W i (U \ A) < val W i (U \ A') := by
      rw [hsdiff]; exact val_insert_gt hpos i hgnot
    have hmin_lt : f A < f A' := by
      dsimp only [f]
      have hle : min (val W i A) (val W i (U \ A)) ≤ val W i (U \ A) := min_le_right _ _
      exact lt_min (lt_of_le_of_lt hle h1) (lt_of_le_of_lt hle h2)
    have hle' := hAmax A' (Finset.mem_powerset.mpr hA'U)
    omega

private def min3 (W : Fin 3 → Fin m → ℕ) (i : Fin 3) (a : Fin m → Fin 3) : ℕ :=
  min (val W i (bundle a 0)) (min (val W i (bundle a 1)) (val W i (bundle a 2)))

private lemma min3_le (W : Fin 3 → Fin m → ℕ) (i : Fin 3) (a : Fin m → Fin 3) (k : Fin 3) :
    min3 W i a ≤ val W i (bundle a k) := by
  rcases fin3_eq k with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

private lemma exists_min3_attained (W : Fin 3 → Fin m → ℕ) (i : Fin 3) (a : Fin m → Fin 3) :
    ∃ k : Fin 3, val W i (bundle a k) = min3 W i a := by
  dsimp only [min3]
  rcases min_cases (val W i (bundle a 0)) (min (val W i (bundle a 1)) (val W i (bundle a 2))) with
    ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨0, h.symm⟩
  · rcases min_cases (val W i (bundle a 1)) (val W i (bundle a 2)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

private lemma le_min3 {W : Fin 3 → Fin m → ℕ} {i : Fin 3} {a : Fin m → Fin 3} {t : ℕ}
    (h : ∀ k : Fin 3, t ≤ val W i (bundle a k)) : t ≤ min3 W i a :=
  le_min (h 0) (le_min (h 1) (h 2))

/-- Plaut–Roughgarden 3-partition lemma. -/
private lemma pr_three (hpos : ∀ i g, 0 < W i g) (i : Fin 3) (a0 : Fin m → Fin 3) :
    ∃ a : Fin m → Fin 3,
      min3 W i a0 ≤ min3 W i a ∧
      (∀ k : Fin 3, EFXFeasible W i a k) := by
  let score : (Fin m → Fin 3) → ℕ := fun a =>
    4 * min3 W i a + (Finset.univ.filter (fun k : Fin 3 => min3 W i a < val W i (bundle a k))).card
  have hne : (Finset.univ : Finset (Fin m → Fin 3)).Nonempty := ⟨a0, Finset.mem_univ _⟩
  obtain ⟨a, _, hamax⟩ := Finset.exists_max_image Finset.univ score hne
  have hmin_ge : min3 W i a0 ≤ min3 W i a := by
    have hsc := hamax a0 (Finset.mem_univ a0)
    have hc1 : (Finset.univ.filter (fun k : Fin 3 => min3 W i a0 < val W i (bundle a0 k))).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hc2 : (Finset.univ.filter (fun k : Fin 3 => min3 W i a < val W i (bundle a k))).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans (by simp)
    dsimp only [score] at hsc
    omega
  refine ⟨a, hmin_ge, ?_⟩
  intro k b g hg
  by_contra hgt
  push Not at hgt
  obtain ⟨ℓ, hℓ⟩ := exists_min3_attained W i a
  have hlt_min : val W i (bundle a ℓ) < val W i ((bundle a b).erase g) :=
    lt_of_le_of_lt (by rw [hℓ]; exact min3_le W i a k) hgt
  have hbneℓ : b ≠ ℓ := by
    intro heq
    subst heq
    have := val_erase_lt hpos i hg
    omega
  let a' : Fin m → Fin 3 := Function.update a g ℓ
  have hbund_ℓ : bundle a' ℓ = insert g (bundle a ℓ) := by
    ext x
    simp only [mem_bundle_iff, Finset.mem_insert, a', Function.update]
    split_ifs with hx
    · subst hx; simp
    · simp [hx]
  have hbund_b : bundle a' b = (bundle a b).erase g := by
    ext x
    simp only [mem_bundle_iff, Finset.mem_erase, a', Function.update]
    split_ifs with hx
    · subst hx; simp [hbneℓ.symm]
    · simp [hx]
  have hbund_other : ∀ c : Fin 3, c ≠ ℓ → c ≠ b → bundle a' c = bundle a c := by
    intro c hcℓ hcb
    ext x
    simp only [mem_bundle_iff, a', Function.update]
    split_ifs with hx
    · subst hx
      have hax : a x = b := (mem_bundle_iff a b x).mp hg
      simp [hcℓ.symm, hax, hcb.symm]
    · rfl
  have hg_not_ℓ : g ∉ bundle a ℓ := Finset.disjoint_left.mp (bundle_disjoint a hbneℓ) hg
  have hval_ℓ : min3 W i a < val W i (bundle a' ℓ) := by
    rw [hbund_ℓ, ← hℓ]
    exact val_insert_gt hpos i hg_not_ℓ
  have hval_b : min3 W i a < val W i (bundle a' b) := by
    rw [hbund_b, ← hℓ]
    exact hlt_min
  have hval_ge : ∀ c : Fin 3, min3 W i a ≤ val W i (bundle a' c) := by
    intro c
    by_cases hcℓ : c = ℓ
    · rw [hcℓ]; exact hval_ℓ.le
    · by_cases hcb : c = b
      · rw [hcb]; exact hval_b.le
      · rw [hbund_other c hcℓ hcb]; exact min3_le W i a c
  have hmin_a' : min3 W i a ≤ min3 W i a' := le_min3 hval_ge
  have hscore_lt : score a < score a' := by
    by_cases hstrict : min3 W i a < min3 W i a'
    · have hc1 : (Finset.univ.filter (fun c : Fin 3 => min3 W i a < val W i (bundle a c))).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans (by simp)
      dsimp only [score]
      omega
    · have hmeq : min3 W i a' = min3 W i a := by omega
      dsimp only [score]
      rw [hmeq]
      have hssub : Finset.univ.filter (fun c : Fin 3 => min3 W i a < val W i (bundle a c)) ⊂
          Finset.univ.filter (fun c : Fin 3 => min3 W i a < val W i (bundle a' c)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_ℓ⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hℓ, lt_self_iff_false, not_false_eq_true]
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          by_cases hcℓ : c = ℓ
          · rw [hcℓ]; exact hval_ℓ
          · by_cases hcb : c = b
            · rw [hcb]; exact hval_b
            · rw [hbund_other c hcℓ hcb]; exact hc
      have hcard_lt := Finset.card_lt_card hssub
      omega
  have hle' := hamax a' (Finset.mem_univ a')
  omega

/-- Reorder the 3 bundles of `a` by a permutation `σ : Equiv.Perm (Fin 3)`. -/
private def permBundles (a : Fin m → Fin 3) (σ : Equiv.Perm (Fin 3)) : Fin m → Fin 3 :=
  fun g => σ.symm (a g)

private lemma bundle_permBundles (a : Fin m → Fin 3) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    bundle (permBundles a σ) k = bundle a (σ k) := by
  ext g
  simp only [mem_bundle_iff, permBundles]
  exact σ.symm_apply_eq

private lemma efxFeasible_permBundles (a : Fin m → Fin 3) (σ : Equiv.Perm (Fin 3))
    (i k : Fin 3) (h : EFXFeasible W i a (σ k)) :
    EFXFeasible W i (permBundles a σ) k := by
  intro b g hg
  rw [bundle_permBundles] at hg
  rw [bundle_permBundles, bundle_permBundles]
  exact h (σ b) g hg

/-- A 3-partition satisfies the Akrami et al. invariant. -/
private def Good (W : Fin 3 → Fin m → ℕ) (a : Fin m → Fin 3) : Prop :=
  EFXFeasible W 0 a 0 ∧ EFXFeasible W 0 a 1 ∧ (EFXFeasible W 1 a 2 ∨ EFXFeasible W 2 a 2)

/-- Potential function `φ(a) = min(val 0 (bundle a 0), val 0 (bundle a 1))`. -/
private def phi (W : Fin 3 → Fin m → ℕ) (a : Fin m → Fin 3) : ℕ :=
  min (val W 0 (bundle a 0)) (val W 0 (bundle a 1))

private lemma good_of_pr_three (hpos : ∀ i g, 0 < W i g) (a : Fin m → Fin 3)
    (hefx0 : ∀ k : Fin 3, EFXFeasible W 0 a k) :
    ∃ a' : Fin m → Fin 3, Good W a' ∧ min3 W 0 a ≤ phi W a' := by
  obtain ⟨bstar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun k => val W 1 (bundle a k)) ⟨0, Finset.mem_univ _⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap bstar 2
  let a' := permBundles a σ
  have hgood : Good W a' := by
    refine ⟨efxFeasible_permBundles a σ 0 0 (hefx0 (σ 0)),
            efxFeasible_permBundles a σ 0 1 (hefx0 (σ 1)), .inl ?_⟩
    apply efxFeasible_of_max hpos 1 a' 2
    intro b
    rw [bundle_permBundles, bundle_permBundles]
    have hσ2 : σ 2 = bstar := Equiv.swap_apply_right bstar 2
    rw [hσ2]
    exact hmax (σ b) (Finset.mem_univ _)
  have hphi : min3 W 0 a ≤ phi W a' := by
    dsimp only [phi]
    rw [bundle_permBundles, bundle_permBundles]
    exact le_min (min3_le W 0 a (σ 0)) (min3_le W 0 a (σ 1))
  exact ⟨a', hgood, hphi⟩

private def IsCompleteEFX (W : Fin 3 → Fin m → ℕ) (a : Fin m → Fin 3) : Prop :=
  ∀ i : Fin 3, EFXFeasible W i a i

private lemma complete_of_feasible_01 (hpos : ∀ i g, 0 < W i g) (a : Fin m → Fin 3)
    (hgood : Good W a)
    (h12 : EFXFeasible W 1 a 0 ∨ EFXFeasible W 1 a 1 ∨ EFXFeasible W 2 a 0 ∨ EFXFeasible W 2 a 1) :
    ∃ b : Fin m → Fin 3, IsCompleteEFX W b := by
  have makePerm : ∀ (k0 k1 k2 : Fin 3), k0 ≠ k1 → k0 ≠ k2 → k1 ≠ k2 →
      EFXFeasible W 0 a k0 → EFXFeasible W 1 a k1 → EFXFeasible W 2 a k2 →
      ∃ b : Fin m → Fin 3, IsCompleteEFX W b := by
    intro k0 k1 k2 h01 h02 h12' hf0 hf1 hf2
    let f : Fin 3 → Fin 3 := ![k0, k1, k2]
    have hinj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
        first | rfl | exact (h01 hxy).elim | exact (h01 hxy.symm).elim
              | exact (h02 hxy).elim | exact (h02 hxy.symm).elim
              | exact (h12' hxy).elim | exact (h12' hxy.symm).elim
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨permBundles a σ, fun i => ?_⟩
    apply efxFeasible_permBundles a σ i i
    rcases fin3_eq i with rfl | rfl | rfl
    · simpa [σ, f] using hf0
    · simpa [σ, f] using hf1
    · simpa [σ, f] using hf2
  have hfav : ∀ i : Fin 3, ∃ k : Fin 3, EFXFeasible W i a k := by
    intro i
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun b => val W i (bundle a b)) ⟨0, Finset.mem_univ _⟩
    exact ⟨k, efxFeasible_of_max hpos i a k (fun b => hk b (Finset.mem_univ _))⟩
  obtain ⟨hf00, hf01, h2ok⟩ := hgood
  rcases h2ok with hf12 | hf22
  · rcases h12 with hf10 | hf11 | hf20 | hf21
    · obtain ⟨k2, hfk2⟩ := hfav 2
      rcases fin3_eq k2 with rfl | rfl | rfl
      · exact makePerm 1 2 0 (by decide) (by decide) (by decide) hf01 hf12 hfk2
      · exact makePerm 0 2 1 (by decide) (by decide) (by decide) hf00 hf12 hfk2
      · exact makePerm 1 0 2 (by decide) (by decide) (by decide) hf01 hf10 hfk2
    · obtain ⟨k2, hfk2⟩ := hfav 2
      rcases fin3_eq k2 with rfl | rfl | rfl
      · exact makePerm 1 2 0 (by decide) (by decide) (by decide) hf01 hf12 hfk2
      · exact makePerm 0 2 1 (by decide) (by decide) (by decide) hf00 hf12 hfk2
      · exact makePerm 0 1 2 (by decide) (by decide) (by decide) hf00 hf11 hfk2
    · exact makePerm 1 2 0 (by decide) (by decide) (by decide) hf01 hf12 hf20
    · exact makePerm 0 2 1 (by decide) (by decide) (by decide) hf00 hf12 hf21
  · rcases h12 with hf10 | hf11 | hf20 | hf21
    · exact makePerm 1 0 2 (by decide) (by decide) (by decide) hf01 hf10 hf22
    · exact makePerm 0 1 2 (by decide) (by decide) (by decide) hf00 hf11 hf22
    · obtain ⟨k1, hfk1⟩ := hfav 1
      rcases fin3_eq k1 with rfl | rfl | rfl
      · exact makePerm 1 0 2 (by decide) (by decide) (by decide) hf01 hfk1 hf22
      · exact makePerm 0 1 2 (by decide) (by decide) (by decide) hf00 hfk1 hf22
      · exact makePerm 1 2 0 (by decide) (by decide) (by decide) hf01 hfk1 hf20
    · obtain ⟨k1, hfk1⟩ := hfav 1
      rcases fin3_eq k1 with rfl | rfl | rfl
      · exact makePerm 1 0 2 (by decide) (by decide) (by decide) hf01 hfk1 hf22
      · exact makePerm 0 1 2 (by decide) (by decide) (by decide) hf00 hfk1 hf22
      · exact makePerm 0 2 1 (by decide) (by decide) (by decide) hf00 hfk1 hf21

/-- Observation 1 (Akrami et al.): if agent `i` finds neither bundle `0` nor bundle `1`
EFX-feasible, then bundle `2` is nonempty and its best `(k-1)`-subset strictly beats both `0` and `1`. -/
private lemma obs_no_feasible_01 (hpos : ∀ i g, 0 < W i g) (i : Fin 3) (a : Fin m → Fin 3)
    (hnot0 : ¬ EFXFeasible W i a 0) (hnot1 : ¬ EFXFeasible W i a 1) :
    ∃ g ∈ bundle a 2,
      (∀ h ∈ bundle a 2, val W i ((bundle a 2).erase h) ≤ val W i ((bundle a 2).erase g)) ∧
      val W i (bundle a 0) < val W i ((bundle a 2).erase g) ∧
      val W i (bundle a 1) < val W i ((bundle a 2).erase g) := by
  have hne2 : (bundle a 2).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    by_cases h01 : val W i (bundle a 1) ≤ val W i (bundle a 0)
    · apply hnot0
      apply efxFeasible_of_max hpos i a 0
      intro b
      rcases fin3_eq b with rfl | rfl | rfl
      · exact le_refl _
      · exact h01
      · rw [hempty]; simp [val]
    · apply hnot1
      apply efxFeasible_of_max hpos i a 1
      intro b
      rcases fin3_eq b with rfl | rfl | rfl
      · omega
      · exact le_refl _
      · rw [hempty]; simp [val]
  obtain ⟨g, hg, hgmax⟩ := Finset.exists_max_image (bundle a 2)
    (fun h => val W i ((bundle a 2).erase h)) hne2
  refine ⟨g, hg, hgmax, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    by_cases h01 : val W i (bundle a 1) ≤ val W i (bundle a 0)
    · apply hnot0
      intro b h hb
      rcases fin3_eq b with rfl | rfl | rfl
      · exact (val_erase_lt hpos i hb).le
      · exact le_trans (val_erase_lt hpos i hb).le h01
      · exact le_trans (hgmax h hb) hle
    · apply hnot1
      intro b h hb
      rcases fin3_eq b with rfl | rfl | rfl
      · exact le_trans (val_erase_lt hpos i hb).le (by omega)
      · exact (val_erase_lt hpos i hb).le
      · exact le_trans (hgmax h hb) (by omega)
  · by_contra hle
    push Not at hle
    by_cases h01 : val W i (bundle a 0) ≤ val W i (bundle a 1)
    · apply hnot1
      intro b h hb
      rcases fin3_eq b with rfl | rfl | rfl
      · exact le_trans (val_erase_lt hpos i hb).le h01
      · exact (val_erase_lt hpos i hb).le
      · exact le_trans (hgmax h hb) hle
    · apply hnot0
      intro b h hb
      rcases fin3_eq b with rfl | rfl | rfl
      · exact (val_erase_lt hpos i hb).le
      · exact le_trans (val_erase_lt hpos i hb).le (by omega)
      · exact le_trans (hgmax h hb) (by omega)

/-- Existence of an inclusion-minimal subset of `S` with `val W 0` strictly exceeding `t`. -/
private lemma exists_min_subset_gt (S : Finset (Fin m)) (t : ℕ) (hS : t < val W 0 S) :
    ∃ M : Finset (Fin m), M ⊆ S ∧ t < val W 0 M ∧
      ∀ h ∈ M, val W 0 (M.erase h) ≤ t := by
  let C := S.powerset.filter (fun M => t < val W 0 M)
  have hne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hS⟩⟩
  obtain ⟨M, hMC, hMmin⟩ := Finset.exists_min_image C Finset.card hne
  rcases Finset.mem_filter.mp hMC with ⟨hMp, hMgt⟩
  have hMS : M ⊆ S := Finset.mem_powerset.mp hMp
  refine ⟨M, hMS, hMgt, ?_⟩
  intro h hh
  by_contra hgt
  push Not at hgt
  have hmem : M.erase h ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset h M).trans hMS), hgt⟩
  have hcard_le := hMmin (M.erase h) hmem
  have hcard_lt : (M.erase h).card < M.card := Finset.card_erase_lt_of_mem hh
  omega

/-- Case 1 reallocation: when `val i (insert g (bundle a 0)) < val i ((bundle a 2).erase g)` for
some `i ∈ {1, 2}`, we obtain a `Good` partition strictly increasing `phi`. -/
private lemma case1_improve (hpos : ∀ i g, 0 < W i g) (a : Fin m → Fin 3)
    (ha_good : Good W a) (ha_lt : val W 0 (bundle a 0) < val W 0 (bundle a 1))
    (i : Fin 3) (hi : i = 1 ∨ i = 2) (g : Fin m) (hg : g ∈ bundle a 2)
    (hlt1 : val W i (bundle a 1) < val W i ((bundle a 2).erase g))
    (hlt_ins : val W i (insert g (bundle a 0)) < val W i ((bundle a 2).erase g)) :
    ∃ z : Fin m → Fin 3, Good W z ∧ phi W a < phi W z := by
  have hphi_eq : phi W a = val W 0 (bundle a 0) := min_eq_left ha_lt.le
  have hg0 : g ∉ bundle a 0 := Finset.disjoint_left.mp (bundle_disjoint a (by decide : (2 : Fin 3) ≠ 0)) hg
  have hg1' : g ∉ bundle a 1 := Finset.disjoint_left.mp (bundle_disjoint a (by decide : (2 : Fin 3) ≠ 1)) hg
  have hins_gt : val W 0 (bundle a 0) < val W 0 (insert g (bundle a 0)) :=
    val_insert_gt hpos 0 hg0
  obtain ⟨X0', hX0'_sub, hX0'_gt, hX0'_min⟩ :=
    exists_min_subset_gt (insert g (bundle a 0)) (val W 0 (bundle a 0)) hins_gt
  let X1' := bundle a 1
  let X2' := ((bundle a 2).erase g) ∪ ((insert g (bundle a 0)) \ X0')
  have h01' : Disjoint X0' X1' := by
    refine Finset.disjoint_of_subset_left hX0'_sub ?_
    rw [Finset.disjoint_insert_left]
    exact ⟨hg1', bundle_disjoint a (by decide : (0 : Fin 3) ≠ 1)⟩
  have h02' : Disjoint X0' X2' := by
    dsimp only [X2']
    rw [Finset.disjoint_union_right]
    constructor
    · refine Finset.disjoint_of_subset_left hX0'_sub ?_
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase g _, Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
        (bundle_disjoint a (by decide : (0 : Fin 3) ≠ 2))⟩
    · exact disjoint_sdiff_self_right
  have h12' : Disjoint X1' X2' := by
    dsimp only [X1', X2']
    rw [Finset.disjoint_union_right]
    constructor
    · exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
        (bundle_disjoint a (by decide : (1 : Fin 3) ≠ 2))
    · refine Finset.disjoint_of_subset_right Finset.sdiff_subset ?_
      rw [Finset.disjoint_insert_right]
      exact ⟨hg1', bundle_disjoint a (by decide : (1 : Fin 3) ≠ 0)⟩
  have hcov' : X0' ∪ X1' ∪ X2' = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_union, X1', X2', Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_erase]
    have hall : x ∈ bundle a 0 ∨ x ∈ bundle a 1 ∨ x ∈ bundle a 2 := by
      have := bundle_union_all a
      have hx : x ∈ bundle a 0 ∪ bundle a 1 ∪ bundle a 2 := by rw [this]; exact Finset.mem_univ x
      simpa [Finset.mem_union, or_assoc] using hx
    by_cases hx0 : x ∈ X0'
    · exact .inl (.inl hx0)
    · rcases hall with h0 | h1 | h2
      · exact .inr (.inr ⟨.inr h0, hx0⟩)
      · exact .inl (.inr h1)
      · by_cases hxg : x = g
        · exact .inr (.inr ⟨.inl hxg, hx0⟩)
        · exact .inr (.inl ⟨hxg, h2⟩)
  let a' := mkPart3 X0' X1'
  obtain ⟨hb0, hb1, hb2⟩ := bundle_mkPart3 h01' h02' h12' hcov'
  have hphi' : phi W a < phi W a' := by
    rw [hphi_eq]
    dsimp only [phi]
    rw [hb0, hb1]
    exact lt_min hX0'_gt ha_lt
  have hfe_i2 : EFXFeasible W i a' 2 := by
    apply efxFeasible_of_max hpos i a' 2
    have hge2 : val W i ((bundle a 2).erase g) ≤ val W i (bundle a' 2) := by
      rw [hb2]; exact val_mono i Finset.subset_union_left
    intro b
    rcases fin3_eq b with rfl | rfl | rfl
    · rw [hb0]; exact le_trans (val_mono i hX0'_sub) (le_trans hlt_ins.le hge2)
    · rw [hb1]; exact le_trans hlt1.le hge2
    · exact le_refl _
  by_cases h0ok : EFXFeasible W 0 a' 0 ∧ EFXFeasible W 0 a' 1
  · refine ⟨a', ⟨h0ok.1, h0ok.2, ?_⟩, hphi'⟩
    rcases hi with rfl | rfl
    · exact .inl hfe_i2
    · exact .inr hfe_i2
  · have hX01_ok : ∀ h ∈ bundle a' 1, val W 0 ((bundle a' 1).erase h) ≤ val W 0 (bundle a' 0) := by
      intro h hh
      rw [hb1] at hh ⊢
      rw [hb0]
      exact le_trans (ha_good.1 1 h hh) hX0'_gt.le
    have hX10_ok : ∀ h ∈ bundle a' 0, val W 0 ((bundle a' 0).erase h) ≤ val W 0 (bundle a' 1) := by
      intro h hh
      rw [hb0] at hh ⊢
      rw [hb1]
      exact le_trans (hX0'_min h hh) ha_lt.le
    have hval2_gt : phi W a' < val W 0 (bundle a' 2) := by
      by_contra hle2
      push Not at hle2
      apply h0ok
      constructor
      · intro b h hh
        rcases fin3_eq b with rfl | rfl | rfl
        · exact (val_erase_lt hpos 0 hh).le
        · exact hX01_ok h hh
        · have hlt := val_erase_lt hpos 0 hh
          have hle := min_le_left (val W 0 (bundle a' 0)) (val W 0 (bundle a' 1))
          dsimp only [phi] at hle2
          omega
      · intro b h hh
        rcases fin3_eq b with rfl | rfl | rfl
        · exact hX10_ok h hh
        · exact (val_erase_lt hpos 0 hh).le
        · have hlt := val_erase_lt hpos 0 hh
          have hle := min_le_right (val W 0 (bundle a' 0)) (val W 0 (bundle a' 1))
          dsimp only [phi] at hle2
          omega
    have hmin3_a' : phi W a' ≤ min3 W 0 a' := by
      apply le_min3
      intro k
      rcases fin3_eq k with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact hval2_gt.le
    obtain ⟨y, hymin, hyefx⟩ := pr_three hpos 0 a'
    obtain ⟨z, hzgood, hzphi⟩ := good_of_pr_three hpos y hyefx
    exact ⟨z, hzgood, by omega⟩

/-- Case 2c compression helper: given a 3-partition `y` with `bundle y 0 = X1`, `EFXFeasible W k_keep y k_keep`,
and `val W 0 X1 < val W 0 (bundle y k_env)`, produces a `Good` partition with `phi ≥ val W 0 X1`. -/
private lemma compress_improve (hpos : ∀ i g, 0 < W i g) (y : Fin m → Fin 3)
    (k_env k_keep : Fin 3)
    (hpair : (k_env = 1 ∧ k_keep = 2) ∨ (k_env = 2 ∧ k_keep = 1))
    (hfe_keep : EFXFeasible W k_keep y k_keep)
    (hgt_env : val W 0 (bundle y 0) < val W 0 (bundle y k_env)) :
    ∃ v : Fin m → Fin 3, Good W v ∧ val W 0 (bundle y 0) ≤ phi W v := by
  obtain ⟨M, hMsub, hMgt, hMmin⟩ := exists_min_subset_gt (bundle y k_env) (val W 0 (bundle y 0)) hgt_env
  let Z0 := bundle y 0
  let Z1 := M
  let Z2 := bundle y k_keep ∪ (bundle y k_env \ M)
  have hke_ne0 : k_env ≠ 0 := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hkk_ne0 : k_keep ≠ 0 := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hke_ne_kk : k_env ≠ k_keep := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h01' : Disjoint Z0 Z1 :=
    Finset.disjoint_of_subset_right hMsub (bundle_disjoint y hke_ne0.symm)
  have h02' : Disjoint Z0 Z2 := by
    dsimp only [Z0, Z2]
    rw [Finset.disjoint_union_right]
    exact ⟨bundle_disjoint y hkk_ne0.symm,
           Finset.disjoint_of_subset_right Finset.sdiff_subset (bundle_disjoint y hke_ne0.symm)⟩
  have h12' : Disjoint Z1 Z2 := by
    dsimp only [Z1, Z2]
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left hMsub (bundle_disjoint y hke_ne_kk),
           disjoint_sdiff_self_right⟩
  have hcov' : Z0 ∪ Z1 ∪ Z2 = Finset.univ := by
    have hall := bundle_union_all y
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_union, Z0, Z1, Z2, Finset.mem_sdiff]
    have hx : x ∈ bundle y 0 ∨ x ∈ bundle y 1 ∨ x ∈ bundle y 2 := by
      have : x ∈ bundle y 0 ∪ bundle y 1 ∪ bundle y 2 := by rw [hall]; exact Finset.mem_univ x
      simpa [Finset.mem_union, or_assoc] using this
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hxM : x ∈ M <;> tauto
    · by_cases hxM : x ∈ M <;> tauto
  let z := mkPart3 Z0 Z1
  obtain ⟨hz0, hz1, hz2⟩ := bundle_mkPart3 h01' h02' h12' hcov'
  have hphi_z : phi W z = val W 0 (bundle y 0) := by
    dsimp only [phi]
    rw [hz0, hz1]
    exact min_eq_left hMgt.le
  have hfe_keep_z : EFXFeasible W k_keep z 2 := by
    have hge : val W k_keep (bundle y k_keep) ≤ val W k_keep (bundle z 2) := by
      rw [hz2]; exact val_mono k_keep Finset.subset_union_left
    intro b g hg
    rcases fin3_eq b with rfl | rfl | rfl
    · rw [hz0] at hg ⊢
      exact le_trans (hfe_keep 0 g hg) hge
    · rw [hz1] at hg ⊢
      have hsub : M.erase g ⊆ (bundle y k_env).erase g := Finset.erase_subset_erase g hMsub
      exact le_trans (val_mono k_keep hsub) (le_trans (hfe_keep k_env g (hMsub hg)) hge)
    · exact (val_erase_lt hpos k_keep hg).le
  by_cases h0z : EFXFeasible W 0 z 0 ∧ EFXFeasible W 0 z 1
  · refine ⟨z, ⟨h0z.1, h0z.2, ?_⟩, hphi_z.ge⟩
    rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .inr hfe_keep_z
    · exact .inl hfe_keep_z
  · have hZ2_gt : val W 0 (bundle y 0) < val W 0 (bundle z 2) := by
      by_contra hle2
      push Not at hle2
      apply h0z
      constructor
      · intro b g hg
        rcases fin3_eq b with rfl | rfl | rfl
        · exact (val_erase_lt hpos 0 hg).le
        · rw [hz1] at hg ⊢; rw [hz0]; exact hMmin g hg
        · rw [hz0]; exact le_trans (val_erase_lt hpos 0 hg).le hle2
      · intro b g hg
        rcases fin3_eq b with rfl | rfl | rfl
        · rw [hz0] at hg ⊢; rw [hz1]; exact le_trans (val_erase_lt hpos 0 hg).le hMgt.le
        · exact (val_erase_lt hpos 0 hg).le
        · rw [hz1]; exact le_trans (val_erase_lt hpos 0 hg).le (le_trans hle2 hMgt.le)
    have hmin3_z : val W 0 (bundle y 0) ≤ min3 W 0 z := by
      apply le_min3
      intro k
      rcases fin3_eq k with rfl | rfl | rfl
      · rw [hz0]
      · rw [hz1]; exact hMgt.le
      · exact hZ2_gt.le
    obtain ⟨u, humin, huefx⟩ := pr_three hpos 0 z
    obtain ⟨v, hvgood, hvphi⟩ := good_of_pr_three hpos u huefx
    exact ⟨v, hvgood, by omega⟩

/-- Main Akrami et al. existence theorem for non-degenerate positive additive valuations. -/
private lemma exists_complete_efx (hm : 3 < m) (hpos : ∀ i g, 0 < W i g)
    (hinj : ∀ i S T, val W i S = val W i T → S = T) :
    ∃ a : Fin m → Fin 3, IsCompleteEFX W a := by
  open scoped Classical in
  let G := Finset.univ.filter (fun a : Fin m → Fin 3 => Good W a)
  have hGne : G.Nonempty := by
    obtain ⟨a0, _, hefx0⟩ := pr_three hpos 0 (fun _ => 0)
    obtain ⟨a1, hgood1, _⟩ := good_of_pr_three hpos a0 hefx0
    exact ⟨a1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood1⟩⟩
  obtain ⟨a_raw, ha_mem, hamax⟩ := Finset.exists_max_image G (phi W) hGne
  have ha_raw_good : Good W a_raw := (Finset.mem_filter.mp ha_mem).2
  by_contra hno_efx
  push Not at hno_efx
  have hno_better : ∀ a' : Fin m → Fin 3, Good W a' → ¬ phi W a_raw < phi W a' := by
    intro a' hg' hlt
    have := hamax a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩)
    omega
  have h01_ne_raw : bundle a_raw 0 ≠ bundle a_raw 1 := by
    intro heq
    have h0empty : bundle a_raw 0 = ∅ := by
      have hdisj := bundle_disjoint a_raw (show (0 : Fin 3) ≠ 1 by decide)
      rw [← heq] at hdisj
      exact disjoint_self.mp hdisj
    have h1empty : bundle a_raw 1 = ∅ := heq.symm.trans h0empty
    have h2univ : bundle a_raw 2 = Finset.univ := by
      have h := bundle_union_all a_raw
      rw [h0empty, h1empty] at h
      simpa using h
    have hcard2 : 2 ≤ (bundle a_raw 2).card := by
      rw [h2univ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨g1, hg1⟩ : (bundle a_raw 2).Nonempty := Finset.card_pos.mp (by omega)
    have hne_er : ((bundle a_raw 2).erase g1).Nonempty := by
      have : 0 < ((bundle a_raw 2).erase g1).card := by
        rw [Finset.card_erase_of_mem hg1]; omega
      exact Finset.card_pos.mp this
    obtain ⟨g2, hg2⟩ := hne_er
    have hpos_er : 0 < val W 0 ((bundle a_raw 2).erase g1) := by
      have hle := Finset.single_le_sum (f := W 0) (fun _ _ => Nat.zero_le _) hg2
      have := hpos 0 g2
      dsimp only [val]
      omega
    have hfe := ha_raw_good.1 2 g1 hg1
    rw [h0empty] at hfe
    simp only [val, Finset.sum_empty] at hfe
    exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos_er hfe)
  have hval01_ne : val W 0 (bundle a_raw 0) ≠ val W 0 (bundle a_raw 1) :=
    fun h => h01_ne_raw (hinj 0 _ _ h)
  let a : Fin m → Fin 3 :=
    if val W 0 (bundle a_raw 0) < val W 0 (bundle a_raw 1) then a_raw
    else permBundles a_raw (Equiv.swap 0 1)
  have hswap2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have ha_good : Good W a := by
    dsimp only [a]
    split_ifs
    · exact ha_raw_good
    · refine ⟨efxFeasible_permBundles a_raw (Equiv.swap 0 1) 0 0 (by simpa using ha_raw_good.2.1),
              efxFeasible_permBundles a_raw (Equiv.swap 0 1) 0 1 (by simpa using ha_raw_good.1), ?_⟩
      rcases ha_raw_good.2.2 with h | h
      · exact .inl (efxFeasible_permBundles a_raw (Equiv.swap 0 1) 1 2 (by rw [hswap2]; exact h))
      · exact .inr (efxFeasible_permBundles a_raw (Equiv.swap 0 1) 2 2 (by rw [hswap2]; exact h))
  have ha_lt : val W 0 (bundle a 0) < val W 0 (bundle a 1) := by
    dsimp only [a]
    split_ifs with hlt
    · exact hlt
    · rw [bundle_permBundles, bundle_permBundles]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
  have ha_phi : phi W a = phi W a_raw := by
    dsimp only [a, phi]
    split_ifs
    · rfl
    · rw [bundle_permBundles, bundle_permBundles]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact min_comm _ _
  have hphi_eq : phi W a = val W 0 (bundle a 0) := min_eq_left ha_lt.le
  have hnot01 : ¬ (EFXFeasible W 1 a 0 ∨ EFXFeasible W 1 a 1 ∨
      EFXFeasible W 2 a 0 ∨ EFXFeasible W 2 a 1) := by
    intro h
    obtain ⟨b, hb⟩ := complete_of_feasible_01 hpos a ha_good h
    exact hno_efx b hb
  obtain ⟨g1, hg1_mem, _, _, hg1_lt1⟩ := obs_no_feasible_01 hpos 1 a
    (fun h => hnot01 (.inl h)) (fun h => hnot01 (.inr (.inl h)))
  obtain ⟨g2, hg2_mem, _, _, hg2_lt1⟩ := obs_no_feasible_01 hpos 2 a
    (fun h => hnot01 (.inr (.inr (.inl h)))) (fun h => hnot01 (.inr (.inr (.inr h))))
  by_cases hc1 : val W 1 (insert g1 (bundle a 0)) < val W 1 ((bundle a 2).erase g1)
  · obtain ⟨z, hzgood, hzphi⟩ := case1_improve hpos a ha_good ha_lt 1 (.inl rfl) g1 hg1_mem hg1_lt1 hc1
    exact hno_better z hzgood (by omega)
  by_cases hc2 : val W 2 (insert g2 (bundle a 0)) < val W 2 ((bundle a 2).erase g2)
  · obtain ⟨z, hzgood, hzphi⟩ := case1_improve hpos a ha_good ha_lt 2 (.inr rfl) g2 hg2_mem hg2_lt1 hc2
    exact hno_better z hzgood (by omega)
  -- Case 2
  push Not at hc1 hc2
  let U := bundle a 0 ∪ bundle a 2
  have hS1_sub : insert g1 (bundle a 0) ⊆ U :=
    Finset.insert_subset (Finset.mem_union_right _ hg1_mem) Finset.subset_union_left
  have hS1_diff : U \ insert g1 (bundle a 0) = (bundle a 2).erase g1 := by
    ext x
    simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
    constructor
    · rintro ⟨hx0 | hx2, hne, hx0'⟩
      · exact (hx0' hx0).elim
      · exact ⟨hne, hx2⟩
    · rintro ⟨hne, hx2⟩
      exact ⟨.inr hx2, hne, Finset.disjoint_right.mp (bundle_disjoint a (by decide : (0 : Fin 3) ≠ 2)) hx2⟩
  have hS2_sub : insert g2 (bundle a 0) ⊆ U :=
    Finset.insert_subset (Finset.mem_union_right _ hg2_mem) Finset.subset_union_left
  have hS2_diff : U \ insert g2 (bundle a 0) = (bundle a 2).erase g2 := by
    ext x
    simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
    constructor
    · rintro ⟨hx0 | hx2, hne, hx0'⟩
      · exact (hx0' hx0).elim
      · exact ⟨hne, hx2⟩
    · rintro ⟨hne, hx2⟩
      exact ⟨.inr hx2, hne, Finset.disjoint_right.mp (bundle_disjoint a (by decide : (0 : Fin 3) ≠ 2)) hx2⟩
  obtain ⟨A, hAU, hAmin, hAefx1, hAefx2⟩ := pr_two hpos 1 U (insert g1 (bundle a 0)) hS1_sub
  let Y1 : Finset (Fin m) := if val W 2 A ≤ val W 2 (U \ A) then A else U \ A
  let Y2 : Finset (Fin m) := if val W 2 A ≤ val W 2 (U \ A) then U \ A else A
  have hY1_sub : Y1 ⊆ U := by dsimp only [Y1]; split_ifs; exact hAU; exact Finset.sdiff_subset
  have hY2_sub : Y2 ⊆ U := by dsimp only [Y2]; split_ifs; exact Finset.sdiff_subset; exact hAU
  have hY12_disj : Disjoint Y1 Y2 := by
    dsimp only [Y1, Y2]; split_ifs
    · exact disjoint_sdiff_self_right
    · exact disjoint_sdiff_self_left
  have hY12_union : Y1 ∪ Y2 = U := by
    dsimp only [Y1, Y2]; split_ifs
    · exact Finset.union_sdiff_of_subset hAU
    · rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hAU
  have hY_disj_X1_1 : Disjoint (bundle a 1) Y1 := by
    refine Finset.disjoint_of_subset_right hY1_sub ?_
    dsimp only [U]
    rw [Finset.disjoint_union_right]
    exact ⟨bundle_disjoint a (by decide), bundle_disjoint a (by decide)⟩
  have hY_disj_X1_2 : Disjoint (bundle a 1) Y2 := by
    refine Finset.disjoint_of_subset_right hY2_sub ?_
    dsimp only [U]
    rw [Finset.disjoint_union_right]
    exact ⟨bundle_disjoint a (by decide), bundle_disjoint a (by decide)⟩
  have hY_cov : bundle a 1 ∪ Y1 ∪ Y2 = Finset.univ := by
    rw [Finset.union_assoc, hY12_union]
    dsimp only [U]
    have h := bundle_union_all a
    ext x
    have hx : x ∈ bundle a 0 ∪ bundle a 1 ∪ bundle a 2 := by rw [h]; exact Finset.mem_univ x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢
    tauto
  let y := mkPart3 (bundle a 1) Y1
  obtain ⟨hy0, hy1, hy2⟩ := bundle_mkPart3 hY_disj_X1_1 hY_disj_X1_2 hY12_disj hY_cov
  have hy_fe1 : EFXFeasible W 1 y 1 := by
    have hvalY1_gt : val W 1 (bundle a 1) < val W 1 Y1 := by
      have h1 : val W 1 ((bundle a 2).erase g1) ≤ min (val W 1 A) (val W 1 (U \ A)) := by
        rw [hS1_diff] at hAmin
        have : min (val W 1 (insert g1 (bundle a 0))) (val W 1 ((bundle a 2).erase g1)) =
            val W 1 ((bundle a 2).erase g1) := min_eq_right hc1
        omega
      have h2 : min (val W 1 A) (val W 1 (U \ A)) ≤ val W 1 Y1 := by
        dsimp only [Y1]; split_ifs
        · exact min_le_left _ _
        · exact min_le_right _ _
      omega
    intro b g hg
    rcases fin3_eq b with rfl | rfl | rfl
    · rw [hy0] at hg ⊢; rw [hy1]; exact le_trans (val_erase_lt hpos 1 hg).le hvalY1_gt.le
    · exact (val_erase_lt hpos 1 hg).le
    · rw [hy2] at hg ⊢; rw [hy1]
      dsimp only [Y1, Y2] at hg ⊢
      split_ifs at hg ⊢
      · exact hAefx1 g hg
      · exact hAefx2 g hg
  have hy_fe2 : EFXFeasible W 2 y 2 := by
    have h2_ge_1 : val W 2 Y1 ≤ val W 2 Y2 := by
      dsimp only [Y1, Y2]; split_ifs with hle
      · exact hle
      · omega
    have hsum_Y : val W 2 Y1 + val W 2 Y2 = val W 2 U := by
      rw [← val_union_disjoint 2 hY12_disj, hY12_union]
    have hsum_S2 : val W 2 (insert g2 (bundle a 0)) + val W 2 ((bundle a 2).erase g2) = val W 2 U := by
      rw [← hS2_diff, ← val_union_disjoint 2 disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hS2_sub]
    have h2_gt_X1 : val W 2 (bundle a 1) < val W 2 Y2 := by omega
    apply efxFeasible_of_max hpos 2 y 2
    intro b
    rcases fin3_eq b with rfl | rfl | rfl
    · rw [hy0, hy2]; exact h2_gt_X1.le
    · rw [hy1, hy2]; exact h2_ge_1
    · exact le_refl _
  by_cases h0_ok : EFXFeasible W 0 y 0
  · exact hno_efx y (fun i => by rcases fin3_eq i with rfl | rfl | rfl; exact h0_ok; exact hy_fe1; exact hy_fe2)
  have hex : ∃ b : Fin 3, ∃ g ∈ bundle y b, val W 0 (bundle y 0) < val W 0 ((bundle y b).erase g) := by
    by_contra h
    push Not at h
    exact h0_ok h
  obtain ⟨b, g, hg, hgt⟩ := hex
  rcases fin3_eq b with rfl | rfl | rfl
  · have := val_erase_lt hpos 0 hg; omega
  · have hlt : val W 0 (bundle y 0) < val W 0 (bundle y 1) :=
      lt_trans hgt (val_erase_lt hpos 0 hg)
    obtain ⟨v, hvgood, hvphi⟩ := compress_improve hpos y 1 2 (.inl ⟨rfl, rfl⟩) hy_fe2 hlt
    rw [hy0] at hvphi
    exact hno_better v hvgood (by omega)
  · have hlt : val W 0 (bundle y 0) < val W 0 (bundle y 2) :=
      lt_trans hgt (val_erase_lt hpos 0 hg)
    obtain ⟨v, hvgood, hvphi⟩ := compress_improve hpos y 2 1 (.inr ⟨rfl, rfl⟩) hy_fe1 hlt
    rw [hy0] at hvphi
    exact hno_better v hvgood (by omega)

end Core

private lemma h1_proof : OMA.R_efx_existence_additive_R1_H2_R1.H1 := by
  intro m w hm hw
  let W := pertWeight w
  have hpos : ∀ i g, 0 < W i g := val_pert_pos w hw
  have hinj : ∀ i S T, val W i S = val W i T → S = T := fun i _ _ h => val_pert_inj w i h
  obtain ⟨a, ha⟩ := exists_complete_efx hm hpos hinj
  refine ⟨a, ?_⟩
  intro i j _ g hgj _
  have hfe := ha i j g ((mem_bundle_iff a j g).mpr hgj)
  have hnat : ∑ h ∈ (bundle a j).erase g, w i h ≤ ∑ h ∈ bundle a i, w i h :=
    val_pert_le_imp w i hfe
  have hfilt1 : Finset.univ.filter (fun h => a h = j ∧ some h ≠ some g) = (bundle a j).erase g := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_bundle_iff,
      ne_eq, Option.some.injEq]
    tauto
  have hfilt2 : Finset.univ.filter (fun h => a h = i ∧ some h ≠ none) = bundle a i := by
    ext h
    simp [mem_bundle_iff]
  dsimp only [bundleVal]
  rw [hfilt1, hfilt2]
  have hreal : ((∑ h ∈ (bundle a j).erase g, w i h : ℕ) : ℝ) ≤
      ((∑ h ∈ bundle a i, w i h : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_sum] using hreal

end EFX3R1H2R1H1

theorem OMA.solution : OMA.R_efx_existence_additive_R1_H2_R1.H1 :=
  EFX3R1H2R1H1.h1_proof
