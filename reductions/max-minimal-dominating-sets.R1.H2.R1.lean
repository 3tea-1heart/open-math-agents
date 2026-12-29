import OMAReductions.R_max_minimal_dominating_sets_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Reduction of max-minimal-dominating-sets.R1.H2

Take the first violating order. Maximize the number of inclusion-minimal
dominating sets and then take an inclusion-maximal graph among those maximizers.
Adding all edges outside representatives of the minimal closed neighborhoods
preserves the family, hence this graph already has the corresponding clique.
Test for large modules only after this normalization.

H1 isolates orders 7 to 9. The two remaining cases start at order 10 and
distinguish whether every vertex represents a different minimal neighborhood.
They include the numerical obstruction to every packing and incidence bound
proved below, plus restrictions on degrees, twins, set sizes and frequencies.

The n ≤ 5 proof is credited in section Base. The module and disconnected
branches reuse the argument by @Qwert-ly in the parent R1 (PR #353530).
For private rows of a split graph see Couturier, Letourneur and Liedloff,
doi:10.1016/j.tcs.2014.11.006. The proof below works on an arbitrary incidence
matrix, allowing a separate choice of the projections and of a row basis.
-/

namespace OMA.R_max_minimal_dominating_sets_R1_H2_R1

open OMA.S_max_minimal_dominating_sets

/-- The next three orders. This is a separate certificate so that the two
unbounded steps can import the reduction without replaying the enumeration. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 9 → ∀ G : SimpleGraph (Fin n), count G ^ 6 ≤ 15 ^ n

/-- All centers are necessary. No two distinct closed neighborhoods are comparable. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let N := fun x ↦ insert x (G.neighborSet x)
    10 ≤ n → G.Connected →
    (∀ M : Finset (Fin n), 5 ≤ M.card → M.card < n →
      ∃ v : Fin n, v ∉ M ∧ (∃ u ∈ M, G.Adj v u) ∧ (∃ w ∈ M, ¬ G.Adj v w)) →
    (∀ k < n, ∀ J : SimpleGraph (Fin k), count J ^ 6 ≤ 15 ^ k) →
    (∀ H : SimpleGraph (Fin n), count H ≤ count G) →
    (∀ H : SimpleGraph (Fin n), G < H → count H < count G) →
    (∃ D, OMA.S_max_minimal_dominating_sets.Minimal G D ∧ 15 ^ n < (n.choose D.card) ^ 6) →
    (∀ (P U : Finset (Fin n)) (R : Finset (Finset (Fin n))),
      (∀ A : Set (Fin n),
        _root_.Minimal (· ∈ Set.range N) A →
        (A ∩ (P : Set (Fin n))).Subsingleton) →
      (∀ A : Set (Fin n),
        _root_.Minimal (· ∈ Set.range N) A →
        ∀ x ∈ U, x ∈ A → ∃ B ∈ R, x ∈ B ∧ (B : Set (Fin n)) ⊆ A) →
      15 ^ n < (2 ^ (3 * (Pᶜ \ U).card) * 3 ^ (U.card + R.card)) ^ 2) →
    (∀ x, ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z → G.neighborSet x = G.neighborSet y →
      G.neighborSet x = G.neighborSet z → False) →
    (∀ D, OMA.S_max_minimal_dominating_sets.Minimal G D → 2 ≤ D.card ∧ D.card + 3 ≤ n) →
    (∀ a b, N a ⊆ N b → a = b) →
    count G ^ 6 ≤ 15 ^ n

/-- Some centers are redundant. Outside the chosen centers there is a nonempty clique. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let N := fun x ↦ insert x (G.neighborSet x)
    10 ≤ n → G.Connected →
    (∀ M : Finset (Fin n), 5 ≤ M.card → M.card < n →
      ∃ v : Fin n, v ∉ M ∧ (∃ u ∈ M, G.Adj v u) ∧ (∃ w ∈ M, ¬ G.Adj v w)) →
    (∀ k < n, ∀ J : SimpleGraph (Fin k), count J ^ 6 ≤ 15 ^ k) →
    (∀ H : SimpleGraph (Fin n), count H ≤ count G) →
    (∀ H : SimpleGraph (Fin n), G < H → count H < count G) →
    (∃ D, OMA.S_max_minimal_dominating_sets.Minimal G D ∧ 15 ^ n < (n.choose D.card) ^ 6) →
    (∀ (P U : Finset (Fin n)) (R : Finset (Finset (Fin n))),
      (∀ A : Set (Fin n),
        _root_.Minimal (· ∈ Set.range N) A →
        (A ∩ (P : Set (Fin n))).Subsingleton) →
      (∀ A : Set (Fin n),
        _root_.Minimal (· ∈ Set.range N) A →
        ∀ x ∈ U, x ∈ A → ∃ B ∈ R, x ∈ B ∧ (B : Set (Fin n)) ⊆ A) →
      15 ^ n < (2 ^ (3 * (Pᶜ \ U).card) * 3 ^ (U.card + R.card)) ^ 2) →
    (∀ x, ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z → G.neighborSet x = G.neighborSet y →
      G.neighborSet x = G.neighborSet z → False) →
    (∀ D, OMA.S_max_minimal_dominating_sets.Minimal G D → 2 ≤ D.card ∧ D.card + 3 ≤ n) →
    (∀ x y z, (∀ v, G.Adj x v ↔ v = y ∨ v = z) → G.Adj y z →
      count G < 200 * Set.ncard {D : Finset (Fin n) |
        OMA.S_max_minimal_dominating_sets.Minimal G D ∧ y ∈ D ∧ z ∈ D}) →
    (∀ v w, w ≠ v → N w ⊆ N v →
      363 * count G < 1000 * Set.ncard {D : Finset (Fin n) |
        OMA.S_max_minimal_dominating_sets.Minimal G D ∧ v ∈ D}) →
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (∃ w ≠ a, N w ⊆ N a) →
      N a ⊆ N b →
      N b ⊆ N c → False) →
    (∃ C : Finset (Fin n), C ≠ Finset.univ ∧
      (∀ v, ∃ c ∈ C, N c ⊆ N v) ∧
      (∀ a ∈ C, ∀ b ∈ C, N a ⊆ N b → a = b) ∧
      (∀ a ∉ C, ∀ b ∉ C, a ≠ b → G.Adj a b)) →
    count G ^ 6 ≤ 15 ^ n

section Witnesses

variable {α : Type} [DecidableEq α]

/-- The four branching inequalities for q = 3^(-1/3). -/
theorem costs {q : ℝ} (hq : 0 ≤ q) (hc : q ^ 3 = 1 / 3) :
    q ≤ 1 ∧ 2 * q ^ 2 ≤ 1 ∧ q + q ^ 4 ≤ 1 ∧ q + 2 * q ^ 6 ≤ 1 ∧
      q ^ 3 + 2 * q ^ 4 + q ^ 5 ≤ 1 := by
  have h : q ≤ 7 / 10 := by
    by_contra! ht
    have := pow_lt_pow_left₀ ht (by norm_num) (by decide : 3 ≠ 0)
    linarith
  have h2 : q ^ 2 ≤ 49 / 100 := by nlinarith
  have h4 : q ^ 4 = q / 3 := by rw [pow_succ, hc]; ring
  have h5 : q ^ 5 = q ^ 2 / 3 := by rw [pow_succ, h4]; ring
  have h6 : q ^ 6 = 1 / 9 := by rw [show 6 = 3 * 2 by rfl, pow_mul, hc]; norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A branch fixes all columns in S. A row can be retired if it only sees S or
already sees a fixed selected column. No surviving column can use it as a private row. -/
theorem retire {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {U : Finset α} {R T : Finset (Finset α)} {S : Finset α} {W : Finset (Finset α)}
    (ih : ∀ (V : Finset α) (B E : Finset (Finset α)), V.card < U.card →
      (∀ D ∈ E, D ⊆ V ∧ ∀ x ∈ D, ∃ A ∈ B, x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x) →
      (E.card : ℝ) * q ^ (V.card + B.card) ≤ 1)
    (ok : ∀ D ∈ T, D ⊆ U ∧ ∀ x ∈ D, ∃ A ∈ R, x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x)
    (sU : S ⊆ U) (wR : W ⊆ R) (hs : S.Nonempty)
    (fixed : ∀ D ∈ T, ∀ E ∈ T, ∀ x ∈ S, x ∈ D → x ∈ E)
    (kill : ∀ D ∈ T, ∀ A ∈ W, A ∩ U ⊆ S ∨ ∃ y ∈ S, y ∈ D ∧ y ∈ A)
    {k : ℕ} (hk : k ≤ S.card + W.card) :
    (T.card : ℝ) * q ^ (U.card + R.card) ≤ q ^ k := by
  let V := U \ S
  let B := R \ W
  let E := T.image (fun D ↦ D \ S)
  have vcard : V.card = U.card - S.card := Finset.card_sdiff_of_subset sU
  have bcard : B.card = R.card - W.card := Finset.card_sdiff_of_subset wR
  have hsub := Finset.card_le_card sU
  have hw := Finset.card_le_card wR
  have hpos := Finset.card_pos.mpr hs
  have he : E.card = T.card := by
    apply Finset.card_image_of_injOn
    intro D hd F hf eq
    change D \ S = F \ S at eq
    ext x
    by_cases hx : x ∈ S
    · exact ⟨fixed D hd F hf x hx, fixed F hf D hd x hx⟩
    · have := Finset.ext_iff.mp eq x
      simpa [hx] using this
  have ok' : ∀ D ∈ E, D ⊆ V ∧ ∀ x ∈ D, ∃ A ∈ B, x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x := by
    intro D hd
    obtain ⟨F, hf, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨fu, priv⟩ := ok F hf
    refine ⟨Finset.sdiff_subset_sdiff fu (Finset.Subset.refl _), ?_⟩
    intro x hx
    obtain ⟨xf, xs⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨A, ar, xa, uniq⟩ := priv x xf
    have naw : A ∉ W := by
      intro aw
      rcases kill F hf A aw with h | ⟨y, ys, yf, ya⟩
      · exact xs (h (Finset.mem_inter.mpr ⟨xa, fu xf⟩))
      · exact xs (uniq y yf ya ▸ ys)
    exact ⟨A, Finset.mem_sdiff.mpr ⟨ar, naw⟩, xa,
      fun y hy ↦ uniq y (Finset.mem_sdiff.mp hy).1⟩
  have hi := ih V B E (by omega) ok'
  rw [he] at hi
  calc
    _ = ((T.card : ℝ) * q ^ (V.card + B.card)) * q ^ (S.card + W.card) := by
      rw [mul_assoc, ← pow_add, show V.card + B.card + (S.card + W.card) =
        U.card + R.card by omega]
    _ ≤ 1 * q ^ (S.card + W.card) := mul_le_mul_of_nonneg_right hi (pow_nonneg hq _)
    _ ≤ q ^ k := by rw [one_mul]; exact pow_le_pow_of_le_one hq hq1 hk

set_option maxHeartbeats 1600000 in
/-- Count the possible traces on arbitrary columns U with private witnesses in R.
This estimate does not assume that the columns and the rows come from a graph. -/
theorem witness_weight {q : ℝ} (hq : 0 ≤ q) (hc : q ^ 3 = 1 / 3)
    (U : Finset α) (R F : Finset (Finset α))
    (ok : ∀ D ∈ F, D ⊆ U ∧ ∀ x ∈ D, ∃ A ∈ R, x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x) :
    (F.card : ℝ) * q ^ (U.card + R.card) ≤ 1 := by
  classical
  obtain ⟨hq1, c2, c4, c6, c345⟩ := costs hq hc
  induction U using (measure (fun s : Finset α ↦ s.card)).wf.induction generalizing R F with
  | h U ih =>
  have smaller (V : Finset α) (B E : Finset (Finset α)) (hv : V.card < U.card)
      (he : ∀ D ∈ E, D ⊆ V ∧ ∀ x ∈ D, ∃ A ∈ B, x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x) :
      (E.card : ℝ) * q ^ (V.card + B.card) ≤ 1 := ih V hv B E he
  let mass (T : Finset (Finset α)) := (T.card : ℝ) * q ^ (U.card + R.card)
  let N (x : α) := R.filter (fun A ↦ x ∈ A)
  have split (T : Finset (Finset α)) (p : Finset α → Prop) [DecidablePred p] :
      mass T = mass (T.filter p) + mass (T.filter fun D ↦ ¬ p D) := by
    unfold mass
    rw [← add_mul, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have skipAll {x : α} (xu : x ∈ U) (miss : ∀ D ∈ F, x ∉ D) : mass F ≤ q := by
    rw [← pow_one q]
    exact retire hq hq1 (S := {x}) (W := ∅) smaller ok (Finset.singleton_subset_iff.mpr xu)
      (Finset.empty_subset _) (Finset.singleton_nonempty _)
      (by
        intro D hd E _ y hy yd
        rw [Finset.mem_singleton.mp hy] at yd
        exact (miss D hd yd).elim)
      (by simp) (by simp)
  have skipOne {x : α} (xu : x ∈ U) :
      mass (F.filter fun D ↦ x ∉ D) ≤ q := by
    rw [← pow_one q]
    exact retire hq hq1 (S := {x}) (W := ∅) smaller
      (fun D hd ↦ ok D (Finset.mem_filter.mp hd).1) (Finset.singleton_subset_iff.mpr xu)
      (Finset.empty_subset _) (Finset.singleton_nonempty _)
      (by
        intro D hd E _ y hy yd
        rw [Finset.mem_singleton.mp hy] at yd
        exact ((Finset.mem_filter.mp hd).2 yd).elim)
      (by simp) (by simp)
  have pick {T : Finset (Finset α)} (tf : T ⊆ F) {S : Finset α} (su : S ⊆ U)
      {x : α} (xs : x ∈ S) (fixedPart : ∀ D ∈ T, ∀ z ∈ S, z ∈ D ↔ z = x)
      {k : ℕ} (hk : k ≤ S.card + (N x).card) : mass T ≤ q ^ k := by
    refine retire hq hq1 smaller (fun D hd ↦ ok D (tf hd)) su
      (show N x ⊆ R from Finset.filter_subset _ _) ⟨x, xs⟩ ?_ ?_ hk
    · intro D hd E he z zs zd
      exact (fixedPart E he z zs).mpr ((fixedPart D hd z zs).mp zd)
    · intro D hd A ha
      exact Or.inr ⟨x, xs, (fixedPart D hd x xs).mpr rfl, (Finset.mem_filter.mp ha).2⟩
  have emptyRow {T : Finset (Finset α)} (tf : T ⊆ F) {A : Finset α} (ar : A ∈ R)
      (hne : (A ∩ U).Nonempty) (miss : ∀ D ∈ T, ∀ z ∈ A ∩ U, z ∉ D) :
      mass T ≤ q ^ ((A ∩ U).card + 1) := by
    refine retire hq hq1 smaller (fun D hd ↦ ok D (tf hd)) (Finset.inter_subset_right)
      (Finset.singleton_subset_iff.mpr ar) hne ?_ ?_ (by simp)
    · intro D hd E _ y hy yd
      exact (miss D hd y hy yd).elim
    · intro D _ B hb
      exact Or.inl (by rw [Finset.mem_singleton.mp hb])
  change mass F ≤ 1
  by_cases hu : ¬ U.Nonempty
  · have hle : F.card ≤ 1 := Finset.card_le_one.mpr fun D hd E he ↦ by
      have hU := Finset.not_nonempty_iff_eq_empty.mp hu
      exact (Finset.subset_empty.mp (hU ▸ (ok D hd).1)).trans
        (Finset.subset_empty.mp (hU ▸ (ok E he).1)).symm
    exact mul_le_one₀ (by exact_mod_cast hle : (F.card : ℝ) ≤ 1)
      (pow_nonneg hq _) (pow_le_one₀ hq hq1)
  have useOne {x : α} (xu : x ∈ U) :
      mass (F.filter fun D ↦ x ∈ D) ≤ q ^ (1 + (N x).card) := by
    refine pick (Finset.filter_subset _ _) (Finset.singleton_subset_iff.mpr xu)
      (Finset.mem_singleton_self x) ?_ (by simp)
    intro D hd z h
    rw [Finset.mem_singleton.mp h]
    simp [(Finset.mem_filter.mp hd).2]
  have exclusive {T : Finset (Finset α)} (tf : T ⊆ F) {x : α} (xu : x ∈ U)
      {A : Finset α} (xa : x ∈ A)
      (hp : ∀ D ∈ T, x ∈ D ∧ ∀ y ∈ D, y ∈ A → y = x) :
      mass T ≤ q ^ ((A ∩ U).card + (N x).card) := by
    refine pick tf Finset.inter_subset_right (Finset.mem_inter.mpr ⟨xa, xu⟩) ?_ le_rfl
    intro D hd z hz
    exact ⟨fun h ↦ (hp D hd).2 z h (Finset.mem_inter.mp hz).1,
      fun h ↦ h.symm ▸ (hp D hd).1⟩
  -- Zero incidences exclude a column. Three or more give a (1,4) branch.
  by_cases hz : ∃ x ∈ U, (N x).card = 0
  · obtain ⟨x, xu, h0⟩ := hz
    refine (skipAll xu ?_).trans hq1
    intro D hd xd
    obtain ⟨A, ar, xa, _⟩ := (ok D hd).2 x xd
    exact (Finset.card_pos.mpr (show (N x).Nonempty from
      ⟨A, Finset.mem_filter.mpr ⟨ar, xa⟩⟩)).ne' h0
  by_cases hh : ∃ x ∈ U, 3 ≤ (N x).card
  · obtain ⟨x, xu, hx⟩ := hh
    rw [split F (fun D ↦ x ∈ D), add_comm]
    exact (add_le_add (skipOne xu) ((useOne xu).trans
      (pow_le_pow_of_le_one hq hq1 (by omega : 4 ≤ 1 + (N x).card)))).trans c4
  push Not at hz hh
  -- A column with a unique row can be selected only by itself in that row.
  by_cases h1 : ∃ x ∈ U, (N x).card = 1
  · obtain ⟨x, xu, hx⟩ := h1
    obtain ⟨A, ha⟩ := Finset.card_eq_one.mp hx
    obtain ⟨ar, xa⟩ := Finset.mem_filter.mp (show A ∈ N x by simp [ha])
    have xm : x ∈ A ∩ U := Finset.mem_inter.mpr ⟨xa, xu⟩
    have chosen := exclusive (Finset.filter_subset (fun D ↦ x ∈ D) F) xu xa (by
      intro D hd
      obtain ⟨df, xd⟩ := Finset.mem_filter.mp hd
      obtain ⟨B, br, xb, h⟩ := (ok D df).2 x xd
      have bn : B ∈ N x := Finset.mem_filter.mpr ⟨br, xb⟩
      have ba : B = A := Finset.mem_singleton.mp (ha ▸ bn)
      exact ⟨xd, ba ▸ h⟩)
    rw [hx] at chosen
    rw [split F (fun D ↦ x ∈ D)]
    by_cases hb : 3 ≤ (A ∩ U).card
    · rw [add_comm]
      exact (add_le_add (skipOne xu) (chosen.trans
        (pow_le_pow_of_le_one hq hq1 (by omega : 4 ≤ (A ∩ U).card + 1)))).trans c4
    have hpos := Finset.card_pos.mpr (show (A ∩ U).Nonempty from ⟨x, xm⟩)
    by_cases hs : (A ∩ U).card = 1
    · have missing := emptyRow (Finset.filter_subset (fun D ↦ x ∉ D) F) ar ⟨x, xm⟩ (by
        intro D hd z hz'
        rw [Finset.card_le_one.mp hs.le z hz' x xm]
        exact (Finset.mem_filter.mp hd).2)
      rw [hs] at chosen missing
      exact (add_le_add chosen missing).trans (by norm_num; linarith)
    have h2 : (A ∩ U).card = 2 := by omega
    obtain ⟨y, ym, yx⟩ : ∃ y ∈ A ∩ U, y ≠ x := by
      by_contra! he
      have : (A ∩ U).card ≤ 1 := Finset.card_le_one.mpr
        (fun a ha b hb ↦ (he a ha).trans (he b hb).symm)
      omega
    have pair : A ∩ U = {x, y} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · exact Finset.insert_subset xm (Finset.singleton_subset_iff.mpr ym)
      · simp [h2, yx.symm]
    let T := F.filter fun D ↦ x ∉ D
    have tf : T ⊆ F := Finset.filter_subset _ _
    have second := exclusive (Finset.Subset.trans (Finset.filter_subset (fun D ↦ y ∈ D) T) tf)
      (Finset.mem_inter.mp ym).2 (Finset.mem_inter.mp ym).1 (by
        intro D hd
        obtain ⟨dt, yd⟩ := Finset.mem_filter.mp hd
        refine ⟨yd, fun z zd za ↦ ?_⟩
        have zm : z ∈ A ∩ U := Finset.mem_inter.mpr ⟨za, (ok D (tf dt)).1 zd⟩
        rw [pair, Finset.mem_insert, Finset.mem_singleton] at zm
        exact zm.resolve_left fun e ↦ (Finset.mem_filter.mp dt).2 (e ▸ zd))
    have noneChosen := emptyRow (Finset.Subset.trans
        (Finset.filter_subset (fun D ↦ y ∉ D) T) tf) ar ⟨x, xm⟩ (by
      intro D hd z hz'
      obtain ⟨dt, yd⟩ := Finset.mem_filter.mp hd
      rw [pair, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact (Finset.mem_filter.mp dt).2
      · exact yd)
    rw [h2] at chosen second noneChosen
    have sy := hz y (Finset.mem_inter.mp ym).2
    have second' := second.trans (pow_le_pow_of_le_one hq hq1 (by omega : 3 ≤ 2 + (N y).card))
    rw [split T (fun D ↦ y ∈ D)]
    exact (add_le_add chosen (add_le_add second' noneChosen)).trans (by norm_num; linarith)
  push Not at h1
  have deg (x : α) (xu : x ∈ U) : (N x).card = 2 := by
    have := hz x xu
    have := hh x xu
    have := h1 x xu
    omega
  -- Every column now sees two rows. In a short row, branch on its first selected column.
  have q3 : q ^ 3 + q ^ 2 ≤ 1 := by linarith
  have q4 : q ^ 3 + q ^ 4 + q ^ 3 ≤ 1 := by
    have q43 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq hq1 (by decide)
    linarith
  have first (x : α) (xu : x ∈ U) : mass (F.filter fun D ↦ x ∈ D) ≤ q ^ 3 := by
    simpa [deg x xu] using useOne xu
  have second {x y : α} (xu : x ∈ U) (yu : y ∈ U) (xy : x ≠ y) :
      mass ((F.filter fun D ↦ x ∉ D).filter fun D ↦ y ∈ D) ≤ q ^ 4 := by
    refine pick (T := (F.filter fun D ↦ x ∉ D).filter fun D ↦ y ∈ D)
      (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (S := {x, y}) (Finset.insert_subset xu (Finset.singleton_subset_iff.mpr yu))
      (show y ∈ ({x, y} : Finset α) by simp) ?_ (by simp [xy, deg y yu])
    intro D hd z hz'
    obtain ⟨dt, yd⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, xd⟩ := Finset.mem_filter.mp dt
    rw [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · simp [xd, xy]
    · simp [yd]
  by_cases hs : ∃ A ∈ R, (A ∩ U).Nonempty ∧ (A ∩ U).card ≤ 3
  · obtain ⟨A, ar, ne, hsize⟩ := hs
    have hpos := Finset.card_pos.mpr ne
    have su : A ∩ U ⊆ U := Finset.inter_subset_right
    rcases (show (A ∩ U).card = 1 ∨ (A ∩ U).card = 2 ∨ (A ∩ U).card = 3 by omega)
      with h | h | h
    · obtain ⟨x, eq⟩ := Finset.card_eq_one.mp h
      have xu : x ∈ U := su (by simp [eq])
      have last := emptyRow (Finset.filter_subset (fun D ↦ x ∉ D) F) ar ne (by
        intro D hd z hz'
        rw [eq, Finset.mem_singleton] at hz'
        exact hz'.symm ▸ (Finset.mem_filter.mp hd).2)
      rw [h] at last
      rw [split F (fun D ↦ x ∈ D)]
      exact (add_le_add (first x xu) last).trans q3
    · obtain ⟨x, y, xy, eq⟩ := Finset.card_eq_two.mp h
      have xu : x ∈ U := su (by simp [eq])
      have yu : y ∈ U := su (by simp [eq])
      let T := F.filter fun D ↦ x ∉ D
      have last := emptyRow
        (Finset.Subset.trans (Finset.filter_subset (fun D ↦ y ∉ D) T)
          (Finset.filter_subset _ _)) ar ne (by
        intro D hd z hz'
        obtain ⟨dt, yd⟩ := Finset.mem_filter.mp hd
        rw [eq, Finset.mem_insert, Finset.mem_singleton] at hz'
        exact hz'.elim (fun e ↦ e.symm ▸ (Finset.mem_filter.mp dt).2) (fun e ↦ e.symm ▸ yd))
      rw [h] at last
      rw [split F (fun D ↦ x ∈ D), split T (fun D ↦ y ∈ D), ← add_assoc]
      exact (add_le_add (add_le_add (first x xu) (second xu yu xy)) last).trans q4
    · obtain ⟨x, y, z, xy, xz, yz, eq⟩ := Finset.card_eq_three.mp h
      have xu : x ∈ U := su (by simp [eq])
      have yu : y ∈ U := su (by simp [eq])
      have zu : z ∈ U := su (by simp [eq])
      let T := F.filter fun D ↦ x ∉ D
      let V := T.filter fun D ↦ y ∉ D
      have vf : V ⊆ F := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have third : mass (V.filter fun D ↦ z ∈ D) ≤ q ^ 5 := by
        refine pick (Finset.Subset.trans (Finset.filter_subset _ _) vf) su
          (show z ∈ A ∩ U by simp [eq]) ?_ (by rw [h, deg z zu])
        intro D hd u hu'
        obtain ⟨dv, zd⟩ := Finset.mem_filter.mp hd
        obtain ⟨dt, yd⟩ := Finset.mem_filter.mp dv
        have xd := (Finset.mem_filter.mp dt).2
        simp only [eq, Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with rfl | rfl | rfl
        · simp [xd, xz]
        · simp [yd, yz]
        · simp [zd]
      have last := emptyRow (Finset.Subset.trans (Finset.filter_subset (fun D ↦ z ∉ D) V) vf)
        ar ne (by
          intro D hd u hu'
          obtain ⟨dv, zd⟩ := Finset.mem_filter.mp hd
          obtain ⟨dt, yd⟩ := Finset.mem_filter.mp dv
          have xd := (Finset.mem_filter.mp dt).2
          simp only [eq, Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact xd
          · exact yd
          · exact zd)
      rw [h] at last
      rw [split F (fun D ↦ x ∈ D), split T (fun D ↦ y ∈ D), split V (fun D ↦ z ∈ D)]
      exact (add_le_add (first x xu) (add_le_add (second xu yu xy)
        (add_le_add third last))).trans (by norm_num; linarith)
  push Not at hs
  -- In long rows, selecting x must leave it alone in one of its two rows.
  obtain ⟨x, xu⟩ := not_not.mp hu
  obtain ⟨A, B, _, eq⟩ := Finset.card_eq_two.mp (deg x xu)
  have long {T : Finset (Finset α)} (tf : T ⊆ F) {L : Finset α} (ln : L ∈ N x)
      (hp : ∀ D ∈ T, x ∈ D ∧ ∀ y ∈ D, y ∈ L → y = x) : mass T ≤ q ^ 6 := by
    obtain ⟨lr, xl⟩ := Finset.mem_filter.mp ln
    have hl := hs L lr ⟨x, Finset.mem_inter.mpr ⟨xl, xu⟩⟩
    exact (exclusive tf xu xl hp).trans
      (pow_le_pow_of_le_one hq hq1 (by rw [deg x xu]; omega))
  let T := F.filter (fun D ↦ x ∈ D)
  let p := fun D : Finset α ↦ ∀ y ∈ D, y ∈ A → y = x
  have tf : T ⊆ F := Finset.filter_subset _ _
  have ha := long (Finset.Subset.trans (Finset.filter_subset p T) tf)
    (show A ∈ N x by simp [eq]) (by
      intro D hd
      obtain ⟨dt, hp⟩ := Finset.mem_filter.mp hd
      exact ⟨(Finset.mem_filter.mp dt).2, hp⟩)
  have hb := long (Finset.Subset.trans (Finset.filter_subset (fun D ↦ ¬ p D) T) tf)
    (show B ∈ N x by simp [eq]) (by
      intro D hd
      obtain ⟨dt, hp⟩ := Finset.mem_filter.mp hd
      obtain ⟨df, xd⟩ := Finset.mem_filter.mp dt
      obtain ⟨L, lr, xl, uniq⟩ := (ok D df).2 x xd
      have ln : L ∈ N x := Finset.mem_filter.mpr ⟨lr, xl⟩
      rw [eq, Finset.mem_insert, Finset.mem_singleton] at ln
      rcases ln with rfl | rfl
      · exact (hp uniq).elim
      · exact ⟨xd, uniq⟩)
  rw [split F (fun D ↦ x ∈ D), split T p, add_comm]
  exact (add_le_add (skipOne xu) (add_le_add ha hb)).trans (by linarith)

/-- Irredundant column sets in a finite incidence matrix: a sharp bound, cubed. -/
theorem witness_cube (U : Finset α) (R F : Finset (Finset α))
    (ok : ∀ D ∈ F, D ⊆ U ∧ ∀ x ∈ D, ∃ A ∈ R, x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x) :
    F.card ^ 3 ≤ 3 ^ (U.card + R.card) := by
  let q : ℝ := (1 / 3 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hc : q ^ 3 = 1 / 3 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hw := witness_weight hq hc U R F ok
  have hm := pow_le_pow_left₀ (by positivity) hw 3
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 3, pow_mul, hc, one_pow, one_div, inv_pow,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at hm
  exact_mod_cast hm

end Witnesses

variable {n : ℕ} {G : SimpleGraph (Fin n)} {D E P : Finset (Fin n)}

/-- Only the inclusion-minimal closed neighborhoods have to be hit. -/
theorem dominates_iff_hits :
    Dominates G D ↔ ∀ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
      ∃ x ∈ D, x ∈ A := by
  constructor
  · intro h A hA
    obtain ⟨v, rfl⟩ := hA.1
    rcases h v with hv | ⟨x, hx, hxv⟩
    · exact ⟨v, hv, Set.mem_insert v _⟩
    · exact ⟨x, hx, Set.mem_insert_of_mem _ hxv.symm⟩
  · intro h v
    obtain ⟨A, hsub, hmin⟩ :=
      exists_minimal_le_of_wellFoundedLT
        (· ∈ Set.range fun w ↦ insert w (G.neighborSet w))
        (insert v (G.neighborSet v)) ⟨v, rfl⟩
    obtain ⟨x, hx, hxA⟩ := h A hmin
    rcases Set.mem_insert_iff.mp (hsub hxA) with rfl | hvx
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, (G.adj_comm v x).mp hvx⟩

/-- Every selected vertex has a private row even after deleting all nonminimal rows. -/
theorem private_row (hD : OMA.S_max_minimal_dominating_sets.Minimal G D)
    {x : Fin n} (hx : x ∈ D) :
    ∃ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A ∧
      x ∈ A ∧ ∀ y ∈ D, y ∈ A → y = x := by
  have he := mt dominates_iff_hits.mpr (hD.2 x hx)
  push Not at he
  obtain ⟨A, hA, hmiss⟩ := he
  have only : ∀ y ∈ D, y ∈ A → y = x := by
    intro y hy h
    by_contra hne
    exact hmiss y (Finset.mem_erase.mpr ⟨hne, hy⟩) h
  obtain ⟨y, hy, h⟩ := dominates_iff_hits.mp hD.1 A hA
  exact ⟨A, hA, only y hy h ▸ h, only⟩

/-- Coincidence off a packing forces coincidence on it, one private row at a time. -/
theorem recover
    (hP : ∀ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
      (A ∩ (P : Set (Fin n))).Subsingleton)
    (hD : OMA.S_max_minimal_dominating_sets.Minimal G D) (hE : Dominates G E)
    (h : D \ P = E \ P) : D ⊆ E := by
  intro x hx
  by_cases hp : x ∈ P
  · obtain ⟨A, hA, hxA, only⟩ := private_row hD hx
    obtain ⟨y, hy, hyA⟩ := dominates_iff_hits.mp hE A hA
    have hyx : y = x := by
      by_cases hyp : y ∈ P
      · exact hP A hA ⟨hyA, hyp⟩ ⟨hxA, hp⟩
      · have hdiff : y ∈ D \ P := h.symm ▸ Finset.mem_sdiff.mpr ⟨hy, hyp⟩
        exact only y (Finset.mem_sdiff.mp hdiff).1 hyA
    exact hyx ▸ hy
  · have hdiff : x ∈ E \ P := h ▸ Finset.mem_sdiff.mpr ⟨hx, hp⟩
    exact (Finset.mem_sdiff.mp hdiff).1

/-- The trace outside the packing determines a minimal dominating set. -/
theorem packing_bound (G : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (hP : ∀ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
      (A ∩ (P : Set (Fin n))).Subsingleton) :
    count G ≤ 2 ^ (n - P.card) := by
  classical
  unfold count
  calc
    _ ≤ (Pᶜ.powerset).card := by
      apply Finset.card_le_card_of_injOn (fun D : Finset (Fin n) ↦ D \ P)
      · intro D _
        exact Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · intro D hD E hE he
        have a := (Finset.mem_filter.mp hD).2
        have b := (Finset.mem_filter.mp hE).2
        exact Finset.Subset.antisymm (recover hP a b.1 he) (recover hP b a.1 he.symm)
    _ = _ := by rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

/-- The threshold 7/20 is sufficient, using integer powers only. -/
theorem packing_threshold (G : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (hP : ∀ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
      (A ∩ (P : Set (Fin n))).Subsingleton)
    (hsize : 7 * n ≤ 20 * P.card) : count G ^ 6 ≤ 15 ^ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  calc
    _ ≤ ((2 ^ (n - P.card)) ^ 6) ^ 10 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (packing_bound G P hP) 6) 10
    _ = 2 ^ ((n - P.card) * 6 * 10) := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ 2 ^ (39 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ 39) ^ n := Nat.pow_mul _ _ _
    _ ≤ (15 ^ 10) ^ n := Nat.pow_le_pow_left (by decide) n
    _ = (15 ^ n) ^ 10 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 10 n]

/-- A basis of rows need only reproduce each incidence in the selected columns U
by a smaller row. Split the outside trace into U and the remaining free bits.
Private rows give the cubic bound on U, even if different rows use the same basis. -/
theorem projection_cube (G : SimpleGraph (Fin n)) (P U : Finset (Fin n))
    (R : Finset (Finset (Fin n)))
    (hP : ∀ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
      (A ∩ (P : Set (Fin n))).Subsingleton)
    (hR : ∀ A : Set (Fin n),
      _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
      ∀ x ∈ U, x ∈ A → ∃ B ∈ R, x ∈ B ∧ (B : Set (Fin n)) ⊆ A) :
    count G ^ 3 ≤ 2 ^ (3 * (Pᶜ \ U).card) * 3 ^ (U.card + R.card) := by
  classical
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  let T := F.image (fun D ↦ D ∩ U)
  let L := Pᶜ \ U
  have cube : T.card ^ 3 ≤ 3 ^ (U.card + R.card) := by
    apply witness_cube
    intro D hd
    obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro x hx
    obtain ⟨xe, xu⟩ := Finset.mem_inter.mp hx
    obtain ⟨A, ha, xa, h⟩ := private_row (Finset.mem_filter.mp he).2 xe
    obtain ⟨B, br, xb, ba⟩ := hR A ha x xu xa
    exact ⟨B, br, xb, fun y hy yb ↦ h y (Finset.mem_inter.mp hy).1 (ba yb)⟩
  have code : count G ≤ (L.powerset ×ˢ T).card := by
    change F.card ≤ _
    refine Finset.card_le_card_of_injOn (fun D : Finset (Fin n) ↦ (D ∩ L, D ∩ U)) ?_ ?_
    · intro D hd
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_image.mpr ⟨D, hd, rfl⟩⟩
    · intro D hd E he eq
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
      have tr : D \ P = E \ P := by
        ext x
        by_cases xp : x ∈ P
        · simp [xp]
        by_cases xu : x ∈ U
        · simpa [xp, xu] using Finset.ext_iff.mp e₂ x
        · simpa [L, xp, xu] using Finset.ext_iff.mp e₁ x
      have a : OMA.S_max_minimal_dominating_sets.Minimal G D := (Finset.mem_filter.mp hd).2
      have b : OMA.S_max_minimal_dominating_sets.Minimal G E := (Finset.mem_filter.mp he).2
      exact Finset.Subset.antisymm (recover hP a b.1 tr) (recover hP b a.1 tr.symm)
  rw [Finset.card_product, Finset.card_powerset] at code
  refine (Nat.pow_le_pow_left code 3).trans ?_
  rw [mul_pow, ← Nat.pow_mul, Nat.mul_comm L.card 3]
  exact Nat.mul_le_mul_left _ cube

/-- Convert a symmetric reflexive incidence relation on a smaller vertex set to
a simple graph on Fin. The input family need only inject into its minimal covers. -/
theorem smaller_graph (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (V : Finset (Fin n)) (lt : V.card < n)
    (r : Fin n → Fin n → Prop) (refl : ∀ x, r x x) (sym : ∀ x y, r x y → r y x)
    (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → Prop)
    (inj : ∀ D ∈ F, ∀ E ∈ F, (∀ v ∈ V, p D v ↔ p E v) → D = E)
    (hit : ∀ D ∈ F, ∀ v ∈ V, ∃ u ∈ V, p D u ∧ r u v)
    (priv : ∀ D ∈ F, ∀ u ∈ V, p D u → ∃ v ∈ V, ∀ w ∈ V, p D w → r w v → w = u) :
    F.card ^ 6 ≤ 15 ^ V.card := by
  classical
  let e : Fin V.card ≃ {v : Fin n // v ∈ V} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let f := fun i ↦ (e i).val
  have fv (i : Fin V.card) : f i ∈ V := (e i).2
  have fe {v : Fin n} (h : v ∈ V) : ∃ i, f i = v := by
    obtain ⟨i, hi⟩ := e.surjective ⟨v, h⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let H : SimpleGraph (Fin V.card) := {
    Adj := fun i j ↦ i ≠ j ∧ r (f i) (f j)
    symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, sym _ _ h.2⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩
  }
  let image := fun D ↦ Finset.univ.filter (fun i ↦ p D (f i))
  have mem (D : Finset (Fin n)) (i : Fin V.card) : i ∈ image D ↔ p D (f i) := by
    simp [image]
  have valid (D) (hd : D ∈ F) : OMA.S_max_minimal_dominating_sets.Minimal H (image D) := by
    constructor
    · intro i
      obtain ⟨x, hx, dx, rxi⟩ := hit D hd (f i) (fv i)
      obtain ⟨j, rfl⟩ := fe hx
      by_cases ji : j = i
      · subst j
        exact Or.inl ((mem D i).mpr dx)
      · exact Or.inr ⟨j, (mem D j).mpr dx, ji, rxi⟩
    · intro i hi dom
      obtain ⟨v, hv, one⟩ := priv D hd (f i) (fv i) ((mem D i).mp hi)
      obtain ⟨j, rfl⟩ := fe hv
      have excl (k) (hk : k ∈ (image D).erase i) (h : r (f k) (f j)) : False := by
        obtain ⟨ne, kd⟩ := Finset.mem_erase.mp hk
        exact ne (e.injective (Subtype.ext (one (f k) (fv k) ((mem D k).mp kd) h)))
      rcases dom j with hj | ⟨k, hk, h⟩
      · exact excl j hj (refl _)
      · exact excl k hk h.2
  have card : F.card ≤ count H := by
    unfold count
    refine Finset.card_le_card_of_injOn image ?_ ?_
    · intro D hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid D hd⟩
    · intro D hd E he eq
      apply inj D hd E he
      intro v hv
      obtain ⟨j, rfl⟩ := fe hv
      rw [← mem, ← mem, eq]
  exact (Nat.pow_le_pow_left card 6).trans (ih _ lt H)

/-- Minimality after a deletion provides a private closed neighborhood. -/
theorem private_vertex {D : Finset (Fin n)}
    (hd : OMA.S_max_minimal_dominating_sets.Minimal G D) {u : Fin n} (hu : u ∈ D) :
    ∃ v, (u = v ∨ G.Adj u v) ∧ ∀ w ∈ D, w = v ∨ G.Adj w v → w = u := by
  have h := hd.2 u hu
  unfold Dominates at h
  push Not at h
  obtain ⟨v, h0, h1⟩ := h
  have only (w) (hw : w ∈ D) (hit : w = v ∨ G.Adj w v) : w = u := by
    by_contra ne
    have e := Finset.mem_erase.mpr ⟨ne, hw⟩
    rcases hit with rfl | adj
    · exact h0 e
    · exact h1 w e adj
  refine ⟨v, ?_, only⟩
  rcases hd.1 v with hv | ⟨w, hw, h⟩
  · exact Or.inl (only v hv (Or.inl rfl)).symm
  · exact Or.inr (only w hw (Or.inr h) ▸ h)

theorem scale_branch {a b m k d : ℕ} (h : a ^ 6 ≤ 15 ^ m) (cost : m + k ≤ n)
    (ratio : d ^ 6 ≤ b ^ 6 * 15 ^ k) : (d * a) ^ 6 ≤ b ^ 6 * 15 ^ n := by
  rw [mul_pow]
  calc
    _ ≤ b ^ 6 * 15 ^ k * 15 ^ m := Nat.mul_le_mul ratio h
    _ = b ^ 6 * 15 ^ (m + k) := by rw [Nat.add_comm m k, pow_add, mul_assoc]
    _ ≤ b ^ 6 * 15 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cost)

set_option maxHeartbeats 1800000 in
/-- Count traces on a remainder V. A tag y permits missing the rows in T, but when
the tag is used all the other private witnesses have to be outside T.
The two classes with a nonempty trace on T and without the tag can be combined
in one smaller graph when T is a singleton. -/
theorem support_bound
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (V T : Finset (Fin n)) (tv : T ⊆ V) (small : V.card + 1 < n)
    (y : Fin n) (hy : y ∉ V)
    (r : Fin n → Fin n → Prop) (refl : ∀ a, r a a) (sym : ∀ a b, r a b → r b a)
    (F : Finset (Finset (Fin n)))
    (separate : ∀ {D E}, D ∈ F → E ∈ F → (y ∈ D ↔ y ∈ E) →
      (∀ v ∈ V, v ∈ D ↔ v ∈ E) → D = E)
    (cover : ∀ {D}, D ∈ F → ∀ {v}, v ∈ V → (y ∈ D → v ∉ T) → ∃ w ∈ V, w ∈ D ∧ r w v)
    (witness : ∀ {D}, D ∈ F → ∀ {u}, u ∈ V → u ∈ D →
      ∃ v ∈ V, (y ∈ D → v ∉ T) ∧ ∀ w ∈ D, r w v → w = u) :
    ∃ a c b : ℕ, F.card = a + c + b ∧ a ^ 6 ≤ 15 ^ V.card ∧ c ^ 6 ≤ 15 ^ V.card ∧
      b ^ 6 ≤ 15 ^ (V.card - T.card) ∧ (T.card = 0 → c = 0) ∧
      (T.card = 1 → (a + c) ^ 6 ≤ 15 ^ (V.card + 1)) ∧ ((∀ D ∈ F, y ∈ D) → a = 0) := by
  classical
  let A := F.filter (fun D ↦ y ∉ D)
  let M := F.filter (fun D ↦ y ∈ D)
  let B := M.filter (fun D ↦ ¬ ∃ z ∈ T, z ∈ D)
  let C := M.filter (fun D ↦ ∃ z ∈ T, z ∈ D)
  have specA {D} (h : D ∈ A) : D ∈ F ∧ y ∉ D := Finset.mem_filter.mp h
  have specB {D} (h : D ∈ B) : D ∈ F ∧ y ∈ D ∧ ∀ z ∈ T, z ∉ D := by
    obtain ⟨dm, hno⟩ := Finset.mem_filter.mp h
    obtain ⟨df, dy⟩ := Finset.mem_filter.mp dm
    exact ⟨df, dy, fun z zt dz ↦ hno ⟨z, zt, dz⟩⟩
  have specC {D} (h : D ∈ C) : D ∈ F ∧ y ∈ D ∧ ∃ z ∈ T, z ∈ D := by
    obtain ⟨dm, hz⟩ := Finset.mem_filter.mp h
    obtain ⟨df, dy⟩ := Finset.mem_filter.mp dm
    exact ⟨df, dy, hz⟩
  have total : F.card = A.card + C.card + B.card := by
    have a : M.card + A.card = F.card := Finset.card_filter_add_card_filter_not _
    have b : C.card + B.card = M.card := Finset.card_filter_add_card_filter_not _
    change F.card = _
    omega
  have bndA : A.card ^ 6 ≤ 15 ^ V.card := by
    refine smaller_graph ih V (by omega) r refl sym A (fun D u ↦ u ∈ D) ?_ ?_ ?_
    · intro D hd E he h
      exact separate (specA hd).1 (specA he).1 (iff_of_false (specA hd).2 (specA he).2) h
    · intro D hd v hv
      exact cover (specA hd).1 hv (fun dy ↦ ((specA hd).2 dy).elim)
    · intro D hd u hu du
      obtain ⟨v, hv, _, h⟩ := witness (specA hd).1 hu du
      exact ⟨v, hv, fun w _ ↦ h w⟩
  have bndB : B.card ^ 6 ≤ 15 ^ (V \ T).card := by
    have sz := Finset.card_sdiff_of_subset tv
    refine smaller_graph ih (V \ T) (by omega) r refl sym B (fun D u ↦ u ∈ D) ?_ ?_ ?_
    · intro D hd E he h
      obtain ⟨df, dy, nd⟩ := specB hd
      obtain ⟨ef, ey, ne⟩ := specB he
      apply separate df ef (iff_of_true dy ey)
      intro v hv
      by_cases vt : v ∈ T
      · exact iff_of_false (nd v vt) (ne v vt)
      · exact h v (Finset.mem_sdiff.mpr ⟨hv, vt⟩)
    · intro D hd v hv
      obtain ⟨df, _, nd⟩ := specB hd
      obtain ⟨vv, vt⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨w, hw, dw, h⟩ := cover df vv (fun _ ↦ vt)
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hw, fun t ↦ nd w t dw⟩, dw, h⟩
    · intro D hd u hu du
      obtain ⟨df, dy, _⟩ := specB hd
      obtain ⟨v, hv, nt, h⟩ := witness df (Finset.mem_sdiff.mp hu).1 du
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, nt dy⟩, fun w _ ↦ h w⟩
  have bndC : C.card ^ 6 ≤ 15 ^ V.card := by
    let s := fun a b ↦ r a b ∨ (a ∈ T ∧ b ∈ T)
    refine smaller_graph ih V (by omega) s (fun a ↦ Or.inl (refl a))
      (fun a b h ↦ h.imp (sym a b) And.symm) C (fun D u ↦ u ∈ D) ?_ ?_ ?_
    · intro D hd E he h
      exact separate (specC hd).1 (specC he).1 (iff_of_true (specC hd).2.1 (specC he).2.1) h
    · intro D hd v hv
      obtain ⟨df, _, z, zt, dz⟩ := specC hd
      by_cases vt : v ∈ T
      · exact ⟨z, tv zt, dz, Or.inr ⟨zt, vt⟩⟩
      · obtain ⟨w, hw, dw, h⟩ := cover df hv (fun _ ↦ vt)
        exact ⟨w, hw, dw, Or.inl h⟩
    · intro D hd u hu du
      obtain ⟨df, dy, _⟩ := specC hd
      obtain ⟨v, hv, nt, h⟩ := witness df hu du
      exact ⟨v, hv, fun w _ dw hw ↦ h w dw (hw.resolve_right fun hh ↦ nt dy hh.2)⟩

  rw [Finset.card_sdiff_of_subset tv] at bndB
  refine ⟨A.card, C.card, B.card, total, bndA, bndC, bndB, ?_, ?_, ?_⟩
  · intro h0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D dc
    obtain ⟨v, vt, _⟩ := (specC dc).2.2
    exact (Finset.card_pos.mpr (show T.Nonempty from ⟨v, vt⟩)).ne' h0
  · intro ht
    obtain ⟨z, tz⟩ := Finset.card_eq_one.mp ht
    have zv : z ∈ V := tv (by simp [tz])
    have zy : z ≠ y := fun h ↦ hy (h ▸ zv)
    let W := insert y V
    let f := fun w ↦ if w = y then z else w
    have fy : f y = z := if_pos rfl
    have fv {v} (hv : v ∈ V) : f v = v := if_neg (fun h : v = y ↦ hy (h ▸ hv))
    have fw {w} (hw : w ∈ W) : f w ∈ V := by
      rcases Finset.mem_insert.mp hw with h | h
      · rw [h, fy]; exact zv
      · rw [fv h]; exact h
    have yw : y ∈ W := Finset.mem_insert_self _ _
    have wc : W.card = V.card + 1 := Finset.card_insert_of_notMem hy
    let L := A ∪ C
    have ac : Disjoint A C :=
      Finset.disjoint_left.mpr (fun _ da dc ↦ (specA da).2 (specC dc).2.1)
    have lf {D} (dl : D ∈ L) : D ∈ F := by
      rcases Finset.mem_union.mp dl with h | h
      · exact (specA h).1
      · exact (specC h).1
    have dz {D} (dl : D ∈ L) (dy : y ∈ D) : z ∈ D := by
      have dc := (Finset.mem_union.mp dl).resolve_left (fun h ↦ (specA h).2 dy)
      obtain ⟨w, wt, dw⟩ := (specC dc).2.2
      rw [tz, Finset.mem_singleton] at wt
      exact wt ▸ dw
    let p := fun (D : Finset (Fin n)) w ↦ w ∈ D ∧ (w ≠ z ∨ y ∉ D)
    have proj {D} (dl : D ∈ L) {w} (pw : p D w) : f w ∈ D := by
      by_cases wy : w = y
      · rw [wy, fy]
        exact dz dl (wy ▸ pw.1)
      · simpa [f, wy] using pw.1
    have inject {D} {u w} (pu : p D u) (pw : p D w) (eq : f u = f w) : u = w := by
      by_cases uy : u = y
      · by_cases wy : w = y
        · exact uy.trans wy.symm
        · rw [uy, fy, show f w = w from if_neg wy] at eq
          exact ((pw.2.resolve_right (not_not.mpr (uy ▸ pu.1))) eq.symm).elim
      · by_cases wy : w = y
        · rw [wy, fy, show f u = u from if_neg uy] at eq
          exact ((pu.2.resolve_right (not_not.mpr (wy ▸ pw.1))) eq).elim
        · simpa [f, uy, wy] using eq
    have together : L.card ^ 6 ≤ 15 ^ W.card := by
      refine smaller_graph ih W (by omega) (fun a b ↦ r (f a) (f b))
        (fun a ↦ refl _) (fun a b ↦ sym _ _) L p ?_ ?_ ?_
      · intro D dl E el eq
        have agree : y ∈ D ↔ y ∈ E := by simpa [p, zy.symm] using eq y yw
        apply separate (lf dl) (lf el) agree
        intro w wv
        have e := eq w (Finset.mem_insert_of_mem wv)
        by_cases dy : y ∈ D
        · by_cases wz : w = z
          · rw [wz]
            exact iff_of_true (dz dl dy) (dz el (agree.mp dy))
          · simpa [p, wz] using e
        · simpa [p, dy, not_congr agree |>.mp dy] using e
      · intro D dl v vw
        have h : ∃ w ∈ V, w ∈ D ∧ r w (f v) := by
          by_cases vt : f v ∈ T ∧ y ∈ D
          · exact ⟨f v, fw vw, (Finset.mem_singleton.mp (tz ▸ vt.1)).symm ▸ dz dl vt.2, refl _⟩
          · exact cover (lf dl) (fw vw) fun d t ↦ vt ⟨t, d⟩
        obtain ⟨w, wv, wd, hr⟩ := h
        by_cases wz : w = z ∧ y ∈ D
        · exact ⟨y, yw, ⟨wz.2, Or.inl zy.symm⟩, by rw [fy, ← wz.1]; exact hr⟩
        · refine ⟨w, Finset.mem_insert_of_mem wv, ⟨wd, ?_⟩, by rw [fv wv]; exact hr⟩
          exact or_iff_not_imp_left.mpr (fun h d ↦ wz ⟨not_not.mp h, d⟩)
      · intro D dl u uw pu
        obtain ⟨v, vv, _, one⟩ := witness (lf dl) (fw uw) (proj dl pu)
        refine ⟨v, Finset.mem_insert_of_mem vv, ?_⟩
        intro w _ pw hv
        rw [fv vv] at hv
        exact inject pw pu (one _ (proj dl pw) hv)
    rw [wc, show L = A ∪ C by rfl, Finset.card_union_of_disjoint ac] at together
    exact together
  · intro yes
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun D h ↦ (specA h).2 (yes D (specA h).1))

set_option maxHeartbeats 700000 in
/-- A pendant vertex cannot occur in a smallest counterexample. Suppress its edge,
distinguishing whether the support's other neighbors are hit. -/
theorem leaf_bound (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (x y : Fin n) (leaf : ∀ v, G.Adj x v ↔ v = y) : count G ^ 6 ≤ 15 ^ n := by
  classical
  have xy := ((leaf y).mpr rfl).ne
  let V := ({x, y} : Finset (Fin n))ᶜ
  let T := V.filter (fun v ↦ G.Adj y v)
  have mem (v) : v ∈ V ↔ v ≠ x ∧ v ≠ y := by simp [V]
  have tv : T ⊆ V := Finset.filter_subset _ _
  have tmem (v) : v ∈ T ↔ v ∈ V ∧ G.Adj y v := Finset.mem_filter
  have size : V.card + 2 = n := by
    simpa [V, xy] using Finset.card_compl_add_card ({x, y} : Finset (Fin n))
  have tvcard := Finset.card_le_card tv
  let r := fun a b ↦ a = b ∨ G.Adj a b
  have refl (a) : r a a := Or.inl rfl
  have sym (a b) (h : r a b) : r b a := h.imp Eq.symm SimpleGraph.Adj.symm
  have nox {v} (hv : v ∈ V) : ¬ r x v := by
    obtain ⟨ne, ne'⟩ := (mem v).mp hv
    exact fun h ↦ h.elim ne.symm (fun a ↦ ne' ((leaf v).mp a))
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  have mds {D} (hd : D ∈ F) : OMA.S_max_minimal_dominating_sets.Minimal G D :=
    (Finset.mem_filter.mp hd).2
  have alt {D} (hd : D ∈ F) : x ∈ D ↔ y ∉ D := by
    constructor
    · intro dx dy
      obtain ⟨v, hx, unique⟩ := private_vertex (mds hd) dx
      apply xy.symm
      apply unique y dy
      rcases hx with rfl | hx
      · exact Or.inr ((leaf y).mpr rfl).symm
      · exact Or.inl ((leaf v).mp hx).symm
    · intro dy
      rcases (mds hd).1 x with h | ⟨v, dv, adj⟩
      · exact h
      · exact (dy ((leaf v).mp adj.symm ▸ dv)).elim
  have separate {D E} (hd : D ∈ F) (he : E ∈ F) (agree : y ∈ D ↔ y ∈ E)
      (same : ∀ v ∈ V, v ∈ D ↔ v ∈ E) : D = E := by
    ext v
    by_cases vx : v = x
    · subst v
      rw [alt hd, alt he, agree]
    by_cases vy : v = y
    · subst v
      exact agree
    exact same v ((mem v).mpr ⟨vx, vy⟩)
  have cover {D} (hd : D ∈ F) {v} (hv : v ∈ V) (h : y ∈ D → v ∉ T) :
      ∃ w ∈ V, w ∈ D ∧ r w v := by
    rcases (mds hd).1 v with vd | ⟨w, wd, adj⟩
    · exact ⟨v, hv, vd, refl v⟩
    refine ⟨w, (mem w).mpr ⟨?_, ?_⟩, wd, Or.inr adj⟩
    · rintro rfl
      exact nox hv (Or.inr adj)
    · rintro rfl
      exact h wd ((tmem v).mpr ⟨hv, adj⟩)
  have witness {D} (hd : D ∈ F) {u} (hu : u ∈ V) (du : u ∈ D) :
      ∃ v ∈ V, (y ∈ D → v ∉ T) ∧ ∀ w ∈ D, r w v → w = u := by
    obtain ⟨v, hv, unique⟩ := private_vertex (mds hd) du
    refine ⟨v, (mem v).mpr ⟨?_, ?_⟩, ?_, unique⟩
    · rintro rfl
      exact nox hu (sym _ _ hv)
    · intro vy
      subst v
      apply ((mem u).mp hu).2
      by_cases dy : y ∈ D
      · exact (unique _ dy (refl _)).symm
      · have dx := (alt hd).mpr dy
        exact (((mem u).mp hu).1 (unique x dx (Or.inr ((leaf y).mpr rfl))).symm).elim
    · intro dy vt
      exact ((mem u).mp hu).2 (unique y dy (Or.inr ((tmem v).mp vt).2)).symm
  obtain ⟨a, c, b, total, bndA, bndC, bndB, noneHit, joint, _⟩ :=
    support_bound ih V T tv (by omega) y (fun h ↦ ((mem y).mp h).2 rfl)
      r refl sym F separate cover witness
  change count G = _ at total
  have scaledA := scale_branch (d := 12) (b := 5) bndA size.le (by decide)
  have scaledC := scale_branch (d := 12) (b := 5) bndC size.le (by decide)
  by_cases ht : T.card = 1
  · have scaledL := scale_branch (d := 3) (b := 2) (k := 1) (joint ht) (by omega : _ ≤ n)
      (by decide)
    have scaledB := scale_branch (d := 3) (b := 1) (k := 3) bndB (by omega : _ ≤ n) (by decide)
    have sum := OMA.R_max_minimal_dominating_sets_R1.pow6_add_le scaledL scaledB
    rw [total]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3 ^ 6)
    rw [← mul_pow, mul_add 3 (a + c)]
    exact sum
  by_cases h0 : T.card = 0
  · have cz := noneHit h0
    have scaledB := scale_branch (d := 12) (b := 5) (k := 2) bndB (by omega : _ ≤ n) (by decide)
    have sum := OMA.R_max_minimal_dominating_sets_R1.pow6_add_le scaledA scaledB
    rw [total, cz, Nat.add_zero]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12 ^ 6)
    rw [← mul_pow, mul_add 12 a]
    exact sum.trans (Nat.mul_le_mul_right _ (by decide))
  have scaledB := scale_branch (d := 12) (b := 2) (k := 4) bndB (by omega : _ ≤ n) (by decide)
  have sum := OMA.R_max_minimal_dominating_sets_R1.pow6_add3_le scaledA scaledC scaledB
  rw [total]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12 ^ 6)
  rw [← mul_pow, mul_add 12 (a + c), mul_add 12 a]
  exact sum

/-- Exact arithmetic for the two sides of a triangle with a degree-two tip.
The entries a,c,b and e,f come from support_bound, using the joint bound
when the first support has just one outside neighbor. -/
theorem triangle_arith {r s t a c b e f : ℕ} (sz : r + 3 = n) (st : s ≤ t) (tr : t ≤ r)
    (ha : a ^ 6 ≤ 15 ^ r) (hc : c ^ 6 ≤ 15 ^ r) (hb : b ^ 6 ≤ 15 ^ (r - s))
    (hs0 : s = 0 → c = 0) (hs1 : s = 1 → (a + c) ^ 6 ≤ 15 ^ (r + 1))
    (he : e ^ 6 ≤ 15 ^ r) (hf : f ^ 6 ≤ 15 ^ (r - t)) (ht0 : t = 0 → e = 0) :
    (1000 * (a + c + b + (e + f))) ^ 6 ≤ 995 ^ 6 * 15 ^ n := by
  have add {u v i j : ℕ} (h : (1000 * u) ^ 6 ≤ i ^ 6 * 15 ^ n)
      (k : (1000 * v) ^ 6 ≤ j ^ 6 * 15 ^ n) :
      (1000 * (u + v)) ^ 6 ≤ (i + j) ^ 6 * 15 ^ n := by
    rw [Nat.mul_add]
    exact OMA.R_max_minimal_dominating_sets_R1.pow6_add_le h k
  have a' := scale_branch (b := 259) (d := 1000) ha sz.le (by decide)
  have c' := scale_branch (b := 259) (d := 1000) hc sz.le (by decide)
  have e' := scale_branch (b := 259) (d := 1000) he sz.le (by decide)
  by_cases h : s ≤ 1
  · have hleft : (1000 * (a + c + b)) ^ 6 ≤ 571 ^ 6 * 15 ^ n := by
      by_cases h0 : s = 0
      · have b' := scale_branch (b := 259) (d := 1000) (k := 3) hb
          (by omega : _ ≤ n) (by decide)
        rw [hs0 h0, add_zero]
        exact (add a' b').trans (Nat.mul_le_mul_right _ (by decide))
      · have ac' := scale_branch (b := 406) (d := 1000) (k := 2) (hs1 (by omega))
          (by omega : _ ≤ n) (by decide)
        have b' := scale_branch (b := 165) (d := 1000) (k := 4) hb
          (by omega : _ ≤ n) (by decide)
        exact add ac' b'
    have hright : (1000 * (e + f)) ^ 6 ≤ 424 ^ 6 * 15 ^ n := by
      by_cases h0 : t = 0
      · rw [ht0 h0, zero_add]
        exact scale_branch (k := 3) hf (by omega) (by decide)
      · have f' := scale_branch (b := 165) (d := 1000) (k := 4) hf
          (by omega : _ ≤ n) (by decide)
        exact add e' f'
    exact add hleft hright
  · have b' := scale_branch (b := 105) (d := 1000) (k := 5) hb (by omega : _ ≤ n) (by decide)
    have f' := scale_branch (b := 105) (d := 1000) (k := 5) hf (by omega : _ ≤ n) (by decide)
    exact (add (add (add a' c') b') (add e' f')).trans (Nat.mul_le_mul_right _ (by decide))

set_option maxHeartbeats 950000 in
/-- For a degree-two triangle tip with neighbors y,z, this counts every minimal
dominating set except those that select both neighbors. -/
theorem triangle_rest (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (x y z : Fin n) (tip : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (adj : G.Adj y z)
    (F : Finset (Finset (Fin n)))
    (hf : ∀ D ∈ F, OMA.S_max_minimal_dominating_sets.Minimal G D ∧ ¬ (y ∈ D ∧ z ∈ D)) :
    (1000 * F.card) ^ 6 ≤ 995 ^ 6 * 15 ^ n := by
  classical
  have xy := (tip y).mpr (Or.inl rfl)
  have xz := (tip z).mpr (Or.inr rfl)
  let V := ({x, y, z} : Finset (Fin n))ᶜ
  let T := fun u ↦ V.filter (G.Adj u)
  have mem (v) : v ∈ V ↔ v ≠ x ∧ v ≠ y ∧ v ≠ z := by simp [V]
  have size : V.card + 3 = n := by
    simpa [V, xy.ne, xz.ne, adj.ne] using
      Finset.card_compl_add_card ({x, y, z} : Finset (Fin n))
  let r := fun a b ↦ a = b ∨ G.Adj a b
  have refl (a) : r a a := Or.inl rfl
  have sym (a b) (h : r a b) : r b a := h.imp Eq.symm SimpleGraph.Adj.symm
  have hit (D) (hd : D ∈ F) :
      x ∈ D ∨ y ∈ D ∨ z ∈ D := by
    rcases (hf D hd).1.1 x with h | ⟨u, hu, a⟩
    · exact Or.inl h
    rcases (tip u).mp a.symm with e | e
    · exact Or.inr (Or.inl (e ▸ hu))
    · exact Or.inr (Or.inr (e ▸ hu))
  have allhit {u v} (hu : u ∉ V) (hv : v ∉ V) : r u v := by
    have h (w) (hw : w ∉ V) : w = x ∨ w = y ∨ w = z := by
      by_contra! h; exact hw ((mem w).mpr h)
    rcases h _ hu with rfl | rfl | rfl <;> rcases h _ hv with rfl | rfl | rfl <;>
      first | exact refl _ | exact Or.inr xy | exact Or.inr xz | exact Or.inr adj |
        exact Or.inr xy.symm | exact Or.inr xz.symm | exact Or.inr adj.symm
  have xor {D} (hd : D ∈ F) : x ∈ D ↔ y ∉ D ∧ z ∉ D := by
    constructor
    · intro xd
      obtain ⟨v, hv, one⟩ := private_vertex (hf D hd).1 xd
      have nv : v ∉ V := by
        intro h
        obtain ⟨a, b, c⟩ := (mem v).mp h
        exact hv.elim a.symm (fun h' ↦ ((tip v).mp h').elim b c)
      exact ⟨fun dy ↦ xy.ne (one y dy (allhit (by simp [mem]) nv)).symm,
        fun dz ↦ xz.ne (one z dz (allhit (by simp [mem]) nv)).symm⟩
    · rintro ⟨ny, nz⟩
      exact (hit D hd).resolve_right (fun h ↦ h.elim ny nz)
  have branch (p q : Fin n) (hpq : (p = y ∧ q = z) ∨ (p = z ∧ q = y))
      (L : Finset (Finset (Fin n))) (sub : L ⊆ F) (nq : ∀ D ∈ L, q ∉ D) :
      ∃ a c b : ℕ, L.card = a + c + b ∧ a ^ 6 ≤ 15 ^ V.card ∧ c ^ 6 ≤ 15 ^ V.card ∧
        b ^ 6 ≤ 15 ^ (V.card - (T p).card) ∧ ((T p).card = 0 → c = 0) ∧
        ((T p).card = 1 → (a + c) ^ 6 ≤ 15 ^ (V.card + 1)) ∧
        ((∀ D ∈ L, p ∈ D) → a = 0) := by
    have hp : p ∉ V := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mem]
    refine support_bound ih V (T p) (Finset.filter_subset _ _) (by omega) p hp r refl sym L
      ?_ ?_ ?_
    · intro D E dl el agree same
      have ysame : y ∈ D ↔ y ∈ E := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact agree
        · exact iff_of_false (nq _ dl) (nq _ el)
      have zsame : z ∈ D ↔ z ∈ E := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_false (nq _ dl) (nq _ el)
        · exact agree
      ext v
      by_cases vx : v = x
      · subst v
        rw [xor (sub dl), xor (sub el), ysame, zsame]
      by_cases vy : v = y
      · exact vy.symm ▸ ysame
      by_cases vz : v = z
      · exact vz.symm ▸ zsame
      exact same v ((mem v).mpr ⟨vx, vy, vz⟩)
    · intro D dl v hv h
      rcases (hf D (sub dl)).1.1 v with vd | ⟨w, wd, av⟩
      · exact ⟨v, hv, vd, refl v⟩
      refine ⟨w, ?_, wd, Or.inr av⟩
      have wx : w ≠ x := by
        intro e
        exact ((tip v).mp (e ▸ av)).elim ((mem v).mp hv).2.1 ((mem v).mp hv).2.2
      have wp : w ≠ p := fun e ↦ h (e ▸ wd) (Finset.mem_filter.mpr ⟨hv, e ▸ av⟩)
      have wq : w ≠ q := fun e ↦ nq _ dl (e ▸ wd)
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem w).mpr ⟨wx, wp, wq⟩
      · exact (mem w).mpr ⟨wx, wq, wp⟩
    · intro D dl u hu du
      obtain ⟨v, _, one⟩ := private_vertex (hf D (sub dl)).1 du
      have vv : v ∈ V := by
        by_contra nv
        have no (w) (nw : w ∉ V) (dw : w ∈ D) : False := nw ((one w dw (allhit nw nv)).symm ▸ hu)
        rcases hit D (sub dl) with dx | dy | dz
        · exact no x (by simp [mem]) dx
        · exact no y (by simp [mem]) dy
        · exact no z (by simp [mem]) dz
      refine ⟨v, vv, ?_, one⟩
      intro dp vt
      exact hp ((one p dp (Or.inr (Finset.mem_filter.mp vt).2)).symm ▸ hu)
  obtain ⟨p, q, pq, ord⟩ : ∃ p q, ((p = y ∧ q = z) ∨ (p = z ∧ q = y)) ∧
      (T p).card ≤ (T q).card := by
    rcases le_total (T y).card (T z).card with h | h
    · exact ⟨y, z, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨z, y, Or.inr ⟨rfl, rfl⟩, h⟩
  have avoid (D : Finset (Fin n)) (hd : D ∈ F.filter fun D ↦ q ∈ D) : p ∉ D := by
    obtain ⟨df, qd⟩ := Finset.mem_filter.mp hd
    rcases pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun pd ↦ (hf D df).2 ⟨pd, qd⟩
    · exact fun pd ↦ (hf D df).2 ⟨qd, pd⟩
  obtain ⟨a, c, b, eq, ha, hc, hb, h0, h1, _⟩ :=
    branch p q pq (F.filter fun D ↦ q ∉ D) (Finset.filter_subset _ _)
      (fun _ h ↦ (Finset.mem_filter.mp h).2)
  have qp : (q = y ∧ p = z) ∨ (q = z ∧ p = y) := by
    rcases pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  obtain ⟨d, e, f, eq', _, he, hF, h0', _, zero⟩ :=
    branch q p qp (F.filter fun D ↦ q ∈ D) (Finset.filter_subset _ _) avoid
  rw [zero (fun _ h ↦ (Finset.mem_filter.mp h).2), zero_add] at eq'
  have total := Finset.card_filter_add_card_filter_not (s := F) (fun D ↦ q ∈ D)
  rw [eq, eq', add_comm] at total
  rw [← total]
  exact triangle_arith size ord (Finset.card_le_card (Finset.filter_subset _ _))
    ha hc hb h0 h1 he hF h0'

/-- At a degree-two tip of a triangle, more than one in 200 minimal sets must
contain both neighbors in a least-order violation. -/
theorem triangle_pair (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (bad : 15 ^ n < count G ^ 6)
    (x y z : Fin n) (tip : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (adj : G.Adj y z) :
    count G < 200 * Set.ncard {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ y ∈ D ∧ z ∈ D} := by
  classical
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  let P := fun D : Finset (Fin n) ↦ y ∈ D ∧ z ∈ D
  let A := F.filter P
  let B := F.filter fun D ↦ ¬ P D
  have eq : {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ y ∈ D ∧ z ∈ D} = (A : Set _) := by
    ext D
    simp [A, F, P]
  rw [eq, Set.ncard_coe_finset]
  have tot : A.card + B.card = count G := Finset.card_filter_add_card_filter_not P
  have rest := triangle_rest G ih x y z tip adj B (by
    intro D h
    obtain ⟨df, hn⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp df).2, hn⟩)
  have lt : (1000 * B.card) ^ 6 < (995 * count G) ^ 6 := by
    rw [mul_pow 995]
    exact rest.trans_lt (Nat.mul_lt_mul_of_pos_left bad (by decide))
  have hl : 1000 * B.card < 995 * count G :=
    lt_of_not_ge fun h ↦ lt.not_ge (Nat.pow_le_pow_left h 6)
  omega

/-- Comparable closed neighborhoods rule out the pair required by triangle_pair. -/
theorem comparable_tip (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (x y z : Fin n) (tip : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (ne : y ≠ z)
    (sub : insert y (G.neighborSet y) ⊆ insert z (G.neighborSet z)) :
    count G ^ 6 ≤ 15 ^ n := by
  have adj : G.Adj y z :=
    ((G.adj_comm z y).mp ((Set.mem_insert_iff.mp (sub (Set.mem_insert _ _))).resolve_left ne))
  by_contra! bad
  have pair := triangle_pair G ih bad x y z tip adj
  have empty : {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ y ∈ D ∧ z ∈ D} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro D ⟨hd, dy, dz⟩
    obtain ⟨v, hv, uniq⟩ := private_vertex hd dy
    have vy : v ∈ insert y (G.neighborSet y) :=
      Set.mem_insert_iff.mpr (hv.imp_left Eq.symm)
    exact ne (uniq _ dz ((Set.mem_insert_iff.mp (sub vy)).imp_left Eq.symm)).symm
  simp [empty] at pair

/-- Delete any group of rows which still have witnesses for their redundancy
outside that group. All minimal sets avoiding the group survive the deletion. -/
theorem avoidance (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (Z : Finset (Fin n)) (nz : Z.Nonempty)
    (hz : ∀ v ∈ Z, ∃ w ∉ Z, insert w (G.neighborSet w) ⊆ insert v (G.neighborSet v)) :
    (Set.ncard {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ Disjoint D Z}) ^ 6 ≤ 15 ^ (n - Z.card) := by
  classical
  let F := Finset.univ.filter (fun D ↦ OMA.S_max_minimal_dominating_sets.Minimal G D ∧ Disjoint D Z)
  have eq : {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ Disjoint D Z} = (F : Set _) := by
    ext
    simp [F]
  rw [eq, Set.ncard_coe_finset]
  let V := Zᶜ
  have sub {D} (hd : D ∈ F) : D ⊆ V :=
    fun _ h ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp (Finset.mem_filter.mp hd).2.2 h)
  have cv : V.card = n - Z.card := by simp [V, Finset.card_compl]
  have lt : V.card < n := by
    have h := Finset.card_pos.mpr nz
    have h' := Finset.card_le_univ Z
    rw [Fintype.card_fin] at h'
    omega
  rw [← cv]
  refine smaller_graph ih V lt (fun a b ↦ a = b ∨ G.Adj a b)
    (fun _ ↦ Or.inl rfl) (fun _ _ h ↦ h.imp Eq.symm SimpleGraph.Adj.symm)
    F (fun D u ↦ u ∈ D) ?_ ?_ ?_
  · intro D hd E he h
    ext u
    exact ⟨fun ud ↦ (h u (sub hd ud)).mp ud, fun ue ↦ (h u (sub he ue)).mpr ue⟩
  · intro D hd v hv
    rcases (Finset.mem_filter.mp hd).2.1.1 v with vd | ⟨u, du, adj⟩
    · exact ⟨v, hv, vd, Or.inl rfl⟩
    · exact ⟨u, sub hd du, du, Or.inr adj⟩
  · intro D hd u _ du
    obtain ⟨v, _, uniq⟩ := private_vertex (Finset.mem_filter.mp hd).2.1 du
    by_cases vz : v ∈ Z
    · obtain ⟨w, wz, inc⟩ := hz v vz
      refine ⟨w, Finset.mem_compl.mpr wz, ?_⟩
      intro a _ da ha
      have aw : a ∈ insert w (G.neighborSet w) :=
        Set.mem_insert_iff.mpr (ha.imp_right SimpleGraph.Adj.symm)
      exact uniq a da ((Set.mem_insert_iff.mp (inc aw)).imp_right SimpleGraph.Adj.symm)
    · exact ⟨v, Finset.mem_compl.mpr vz, fun w _ ↦ uniq w⟩

/-- A redundant row must have its vertex selected in strictly more than 36.3%
of the minimal sets in a graph of least violating order. -/
theorem frequent (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (bad : 15 ^ n < count G ^ 6)
    {v w : Fin n} (wv : w ≠ v) (inc : insert w (G.neighborSet w) ⊆ insert v (G.neighborSet v)) :
    363 * count G < 1000 * Set.ncard {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ v ∈ D} := by
  classical
  have avoid := avoidance G ih {v} (Finset.singleton_nonempty _) (by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact ⟨w, by simp [wv], inc⟩)
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  let A := F.filter (fun D ↦ v ∈ D)
  let B := F.filter (fun D ↦ v ∉ D)
  have eq₁ : {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ v ∈ D} = (A : Set _) := by
    ext
    simp [A, F]
  have eq₂ : {D : Finset (Fin n) |
      OMA.S_max_minimal_dominating_sets.Minimal G D ∧ Disjoint D {v}} = (B : Set _) := by
    ext
    simp [B, F]
  rw [eq₁, Set.ncard_coe_finset]
  rw [eq₂, Set.ncard_coe_finset, Finset.card_singleton] at avoid
  have total : A.card + B.card = count G :=
    Finset.card_filter_add_card_filter_not (fun D ↦ v ∈ D)
  have h : (1000 * B.card) ^ 6 ≤ 637 ^ 6 * 15 ^ n := by
    have vn := v.isLt
    exact scale_branch (k := 1) avoid (by omega) (by decide)
  have lt : (1000 * B.card) ^ 6 < (637 * count G) ^ 6 := by
    rw [mul_pow 637]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_left bad (by decide))
  have hl : 1000 * B.card < 637 * count G :=
    lt_of_not_ge fun h ↦ lt.not_ge (Nat.pow_le_pow_left h 6)
  omega

/-- Three distinct vertices with comparable closed neighborhoods cannot all
have a redundant row in a counterexample of least order. -/
theorem no_chain (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (bad : 15 ^ n < count G ^ 6)
    (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (red : ∃ w ≠ a, insert w (G.neighborSet w) ⊆ insert a (G.neighborSet a))
    (s : insert a (G.neighborSet a) ⊆ insert b (G.neighborSet b))
    (t : insert b (G.neighborSet b) ⊆ insert c (G.neighborSet c)) : False := by
  classical
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  let L := fun v : Fin n ↦ F.filter fun D ↦ v ∈ D
  have freq (v w : Fin n) (wv : w ≠ v)
      (inc : insert w (G.neighborSet w) ⊆ insert v (G.neighborSet v)) :
      363 * count G < 1000 * (L v).card := by
    have eq : {D : Finset (Fin n) |
        OMA.S_max_minimal_dominating_sets.Minimal G D ∧ v ∈ D} = (L v : Set _) := by
      ext
      simp [L, F]
    simpa only [eq, Set.ncard_coe_finset] using frequent G ih bad wv inc
  have disj {v w : Fin n} (ne : v ≠ w)
      (inc : insert v (G.neighborSet v) ⊆ insert w (G.neighborSet w)) :
      Disjoint (L v) (L w) := by
    apply Finset.disjoint_left.mpr
    intro D hv hw
    obtain ⟨df, vd⟩ := Finset.mem_filter.mp hv
    obtain ⟨p, hp, one⟩ := private_vertex (Finset.mem_filter.mp df).2 vd
    have pv : p ∈ insert v (G.neighborSet v) := Set.mem_insert_iff.mpr (hp.imp_left Eq.symm)
    exact ne (one w (Finset.mem_filter.mp hw).2 ((Set.mem_insert_iff.mp (inc pv)).imp_left
      Eq.symm)).symm
  have sub (v) : L v ⊆ F := Finset.filter_subset _ _
  have upper := Finset.card_le_card (Finset.union_subset (Finset.union_subset
    (sub a) (sub b)) (sub c))
  rw [Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨disj ac (s.trans t), disj bc t⟩),
    Finset.card_union_of_disjoint (disj ab s)] at upper
  change _ ≤ count G at upper
  obtain ⟨w, wa, inc⟩ := red
  have ha := freq a w wa inc
  have hb := freq b a ab s
  have hc := freq c b bc t
  omega

/-- Among three vertices with identical open neighborhoods, selecting any two
forces selection of all three. -/
theorem force_third {D : Finset (Fin n)}
    (hd : OMA.S_max_minimal_dominating_sets.Minimal G D)
    (a b c : Fin n) (ne : a ≠ b)
    (ab : G.neighborSet a = G.neighborSet b) (ac : G.neighborSet a = G.neighborSet c)
    (da : a ∈ D) (db : b ∈ D) : c ∈ D := by
  rcases hd.1 c with dc | ⟨w, dw, wc⟩
  · exact dc
  obtain ⟨u, hu, uniq⟩ := private_vertex hd da
  rcases hu with h | au
  · subst u
    have aw : G.Adj a w := show w ∈ G.neighborSet a from ac.symm ▸ wc.symm
    exact (aw.ne (uniq w dw (Or.inr aw.symm)).symm).elim
  · have bu : G.Adj b u := show u ∈ G.neighborSet b from ab ▸ au
    exact (ne (uniq b db (Or.inr bu)).symm).elim

/-- Deleting a false twin is injective on covers outside the directed event
"x selected, y not selected". A third twin is needed to preserve private rows. -/
theorem twin_drop (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (sy : G.neighborSet x = G.neighborSet y) (sz : G.neighborSet x = G.neighborSet z)
    (F : Finset (Finset (Fin n)))
    (hf : ∀ D ∈ F, OMA.S_max_minimal_dominating_sets.Minimal G D ∧ (x ∈ D → y ∈ D)) :
    F.card ^ 6 ≤ 15 ^ (n - 1) := by
  classical
  let V := ({x} : Finset (Fin n))ᶜ
  have nv (v) : v ∈ V ↔ v ≠ x := by simp [V]
  have vc : V.card = n - 1 := by simp [V, Finset.card_compl]
  have xl := x.isLt
  have yz' := sy.symm.trans sz
  have recover (D E) (hd : D ∈ F) (he : E ∈ F) (h : ∀ v ∈ V, v ∈ D ↔ v ∈ E)
      (dx : x ∈ D) : x ∈ E := by
    have dy := (hf D hd).2 dx
    have dz := force_third (hf D hd).1 x y z xy sy sz dx dy
    exact force_third (hf E he).1 y z x yz yz' sy.symm
      ((h y ((nv y).mpr xy.symm)).mp dy) ((h z ((nv z).mpr xz.symm)).mp dz)
  rw [← vc]
  refine smaller_graph ih V (by omega) (fun a b ↦ a = b ∨ G.Adj a b)
    (fun _ ↦ Or.inl rfl) (fun _ _ h ↦ h.imp Eq.symm SimpleGraph.Adj.symm)
    F (fun D u ↦ u ∈ D) ?_ ?_ ?_
  · intro D hd E he h
    ext v
    by_cases eq : v = x
    · subst v
      exact ⟨recover D E hd he h, recover E D he hd (fun u hu ↦ (h u hu).symm)⟩
    exact h v ((nv v).mpr eq)
  · intro D hd v hv
    rcases (hf D hd).1.1 v with dv | ⟨w, dw, wv⟩
    · exact ⟨v, hv, dv, Or.inl rfl⟩
    by_cases eq : w = x
    · subst w
      have yv : G.Adj y v := show v ∈ G.neighborSet y from sy ▸ wv
      exact ⟨y, (nv y).mpr xy.symm, (hf D hd).2 dw, Or.inr yv⟩
    exact ⟨w, (nv w).mpr eq, dw, Or.inr wv⟩
  · intro D hd u uv du
    obtain ⟨v, _, uniq⟩ := private_vertex (hf D hd).1 du
    by_cases eq : v = x
    · subst v
      have missing : x ∉ D := fun dx ↦ ((nv u).mp uv) (uniq x dx (Or.inl rfl)).symm
      obtain ⟨a, ax, an, ae⟩ : ∃ a, a ≠ x ∧ a ∉ D ∧ G.neighborSet x = G.neighborSet a := by
        by_cases dy : y ∈ D
        · exact ⟨z, xz.symm,
            fun dz ↦ missing (force_third (hf D hd).1 y z x yz yz' sy.symm dy dz), sz⟩
        · exact ⟨y, xy.symm, dy, sy⟩
      refine ⟨a, (nv a).mpr ax, ?_⟩
      intro w _ dw hw
      have aw := (hw.resolve_left fun e ↦ an (e ▸ dw)).symm
      have xw : G.Adj x w := show w ∈ G.neighborSet x from ae.symm ▸ aw
      exact uniq w dw (Or.inr xw.symm)
    · exact ⟨v, (nv v).mpr eq, fun w _ ↦ uniq w⟩

/-- The three directed events around the cycle are disjoint. Each would be too
frequent. Thus a smallest obstruction has no triple of false twins. -/
theorem no_open_triple (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (bad : 15 ^ n < count G ^ 6)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (sy : G.neighborSet x = G.neighborSet y) (sz : G.neighborSet x = G.neighborSet z) :
    False := by
  classical
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  let L := fun u v : Fin n ↦ F.filter fun D ↦ u ∈ D ∧ v ∉ D
  have high (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (p : G.neighborSet a = G.neighborSet b) (q : G.neighborSet a = G.neighborSet c) :
      count G < 3 * (L a b).card := by
    let T := F.filter fun D ↦ ¬ (a ∈ D ∧ b ∉ D)
    have small := twin_drop G ih a b c ab ac bc p q T (by
      intro D hd
      obtain ⟨df, h⟩ := Finset.mem_filter.mp hd
      exact ⟨(Finset.mem_filter.mp df).2, fun da ↦ Classical.byContradiction fun bn ↦ h ⟨da, bn⟩⟩)
    have xl := a.isLt
    have le : (3 * T.card) ^ 6 ≤ 2 ^ 6 * 15 ^ n := scale_branch (k := 1) small (by omega)
      (by decide)
    have lt : 3 * T.card < 2 * count G := by
      by_contra! e
      have h := (Nat.pow_le_pow_left e 6).trans le
      rw [mul_pow] at h
      exact bad.not_ge (Nat.le_of_mul_le_mul_left h (by decide))
    have total : (L a b).card + T.card = count G :=
      Finset.card_filter_add_card_filter_not (fun D ↦ a ∈ D ∧ b ∉ D)
    omega
  have disj (a b c : Fin n) : Disjoint (L a b) (L b c) :=
    Finset.disjoint_left.mpr fun _ h k ↦
      (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp k).2.1
  have sub (a b) : L a b ⊆ F := Finset.filter_subset _ _
  have h := Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (sub x y) (sub y z)) (sub z x))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨(disj z x y).symm, disj y z x⟩),
      Finset.card_union_of_disjoint (disj x y z)] at h
  change _ ≤ count G at h
  have a := high x y z xy xz yz sy sz
  have b := high y z x yz xy.symm xz.symm (sy.symm.trans sz) sy.symm
  have c := high z x y xz.symm yz.symm xy sz.symm (sz.symm.trans sy)
  omega

/-- In a minimal violation, a minimal dominating set omits at least three vertices.
If it omitted at most two, each private row would have to consist of those two
and the selected vertex. Such a row cannot be centered outside the set. -/
theorem omit_three (G : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (bad : 15 ^ n < count G ^ 6) (hn : 6 ≤ n)
    (deg : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b)
    (D : Finset (Fin n)) (hd : OMA.S_max_minimal_dominating_sets.Minimal G D) :
    D.card + 3 ≤ n := by
  classical
  by_contra! h
  let N := fun v ↦ (insert v (G.neighborSet v)).toFinset
  have mem (u v) : u ∈ N v ↔ u = v ∨ G.Adj v u := by simp [N]
  have sym {a b} (h : a ∈ N b) : b ∈ N a :=
    (mem _ _).mpr (((mem _ _).mp h).imp Eq.symm SimpleGraph.Adj.symm)
  have size (v) : 3 ≤ (N v).card := by
    obtain ⟨a, b, va, vb, ab⟩ := deg v
    exact Finset.two_lt_card.mpr ⟨v, (mem _ _).mpr (.inl rfl),
      a, (mem _ _).mpr (.inr va), b, (mem _ _).mpr (.inr vb), va.ne, vb.ne, ab⟩
  have dc : Dᶜ.card ≤ 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hnD : 4 ≤ D.card := by omega
  have out {x} (dx : x ∈ D) : x ∉ Dᶜ := fun h ↦ Finset.mem_compl.mp h dx
  have row (x) (dx : x ∈ D) : ∃ v, N v = insert x Dᶜ := by
    obtain ⟨v, _, uniq⟩ := private_vertex hd dx
    refine ⟨v, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y yv
      by_cases dy : y ∈ D
      · have eq := uniq y dy (((mem _ _).mp yv).imp_right SimpleGraph.Adj.symm)
        exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_compl.mpr dy))
    · rw [Finset.card_insert_of_notMem (out dx)]
      exact le_trans (by omega : Dᶜ.card + 1 ≤ 3) (size _)
  have same (x) (dx : x ∈ D) : G.neighborSet x = (Dᶜ : Finset (Fin n)) := by
    obtain ⟨v, eq⟩ := row x dx
    have vd : v ∈ D := by
      by_contra outside
      have sub : D.image (fun a ↦ insert a Dᶜ) ⊆ (N v).image N := by
        intro s hs
        obtain ⟨a, da, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨u, hu⟩ := row a da
        exact Finset.mem_image.mpr ⟨u, sym (by rw [hu]; simp [outside]), hu⟩
      have le := (Finset.card_le_card sub).trans Finset.card_image_le
      have inj : Set.InjOn (fun a ↦ insert a Dᶜ) (D : Set (Fin n)) :=
        fun _ da _ _ he ↦ (Finset.insert_inj (out da)).mp he
      rw [Finset.card_image_of_injOn inj, eq, Finset.card_insert_of_notMem (out dx)] at le
      omega
    have vx : v = x := by
      have vv : v ∈ N v := (mem v v).mpr (.inl rfl)
      rw [eq] at vv
      exact (Finset.mem_insert.mp vv).resolve_right (out vd)
    subst v
    ext y
    have yy := (mem y x).symm.trans (Finset.ext_iff.mp eq y)
    by_cases yx : y = x
    · subst y
      simp [dx]
    · simpa [yx] using yy
  obtain ⟨x, dx, y, dy, z, dz, xy, xz, yz⟩ := Finset.two_lt_card.mp
    (by omega : 2 < D.card)
  exact no_open_triple G ih bad x y z xy xz yz
    ((same _ dx).trans (same _ dy).symm) ((same _ dx).trans (same _ dz).symm)

section Six

/-- If the pairs of a six-set are colored with both colors, at least four triples
are mixed. At a vertex with incident pairs of both colors the two nonempty
color classes have total size five. Every cross choice yields a different triple. -/
theorem mixed_triples (P : Finset (Finset (Fin 6))) (p2 : ∀ p ∈ P, p.card = 2)
    (pos : 0 < P.card) (lt : P.card < 15) :
    ∃ M : Finset (Finset (Fin 6)), 4 ≤ M.card ∧ ∀ t ∈ M, t.card = 3 ∧
      (∃ p ∈ P, p ⊆ t) ∧ ∃ p ⊆ t, p.card = 2 ∧ p ∉ P := by
  classical
  obtain ⟨x, y, z, xy, xz, inP, outP⟩ :
      ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ ({x, y} : Finset (Fin 6)) ∈ P ∧
        ({x, z} : Finset (Fin 6)) ∉ P := by
    by_contra! h
    obtain ⟨s, hs⟩ := Finset.card_pos.mp pos
    obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.mp (p2 s hs)
    have full : Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)) ⊆ P := by
      intro p hp
      obtain ⟨u, v, uv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      by_cases au : a = u
      · subst u
        exact h a b v ab uv hs
      · have hua : ({u, a} : Finset (Fin 6)) ∈ P := by
          rw [Finset.pair_comm]
          exact h a b u ab au hs
        exact h u a v (Ne.symm au) uv hua
    have count := Finset.card_le_card full
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at count
    exact lt.not_ge (le_trans (by decide : 15 ≤ Nat.choose 6 2) count)
  let S := (Finset.univ : Finset (Fin 6)).erase x
  let U := S.filter fun a ↦ ({x, a} : Finset (Fin 6)) ∈ P
  let V := S.filter fun b ↦ ({x, b} : Finset (Fin 6)) ∉ P
  have sum : U.card + V.card = 5 := by
    have eq : U.card + V.card = S.card := Finset.card_filter_add_card_filter_not _
    simpa [S] using eq
  have yu : y ∈ U := Finset.mem_filter.mpr ⟨by simp [S, xy.symm], inP⟩
  have zv : z ∈ V := Finset.mem_filter.mpr ⟨by simp [S, xz.symm], outP⟩
  have up := Finset.card_pos.mpr (show U.Nonempty from ⟨y, yu⟩)
  have vp := Finset.card_pos.mpr (show V.Nonempty from ⟨z, zv⟩)
  have prod : 4 ≤ U.card * V.card := by
    have h : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
    rcases h with h | h | h | h <;> rw [h] <;> omega
  let f := fun ab : Fin 6 × Fin 6 ↦ ({x, ab.1, ab.2} : Finset (Fin 6))
  have ux {a} (h : a ∈ U) : a ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1
  have vx {a} (h : a ∈ V) : a ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1
  have uv {a b} (ha : a ∈ U) (hb : b ∈ V) : a ≠ b := by
    rintro rfl
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  refine ⟨(U ×ˢ V).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_product]
    · exact prod
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
      obtain ⟨au,bv⟩ := Finset.mem_product.mp h
      obtain ⟨cu,dv⟩ := Finset.mem_product.mp k
      have ac : a = c := by
        have i : a ∈ f (c,d) := eq ▸ (show a ∈ f (a,b) by simp [f])
        simpa [f, ux au, uv au dv] using i
      have bd : b = d := by
        have i : b ∈ f (c,d) := eq ▸ (show b ∈ f (a,b) by simp [f])
        simpa [f, vx bv, (uv cu bv).symm] using i
      exact Prod.ext ac bd
  · intro t ht
    obtain ⟨⟨a,b⟩, h, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨au,bv⟩ := Finset.mem_product.mp h
    exact ⟨by simp [f, (ux au).symm, (vx bv).symm, uv au bv],
      ⟨{x,a}, (Finset.mem_filter.mp au).2, by simp [f]⟩,
      ⟨{x,b}, by simp [f], by simp [(vx bv).symm], (Finset.mem_filter.mp bv).2⟩⟩

/-- Incidences between pairs P and triples T, each of whose pairs lies in P.
A proper nonempty P loses at least four incidences to mixed triples. -/
theorem six_incidence (P T : Finset (Finset (Fin 6)))
    (p2 : ∀ p ∈ P, p.card = 2)
    (t3 : ∀ t ∈ T, t.card = 3 ∧ ∀ p ⊆ t, p.card = 2 → p ∈ P)
    (pos : 0 < P.card) (lt : P.card < 15) : 3 * T.card + 4 ≤ 4 * P.card := by
  classical
  obtain ⟨M, hm, mixed⟩ := mixed_triples P p2 pos lt
  have dis : Disjoint T M := by
    apply Finset.disjoint_left.mpr
    intro t ht mt
    obtain ⟨p, pt, pc, np⟩ := (mixed t mt).2.2
    exact np ((t3 t ht).2 p pt pc)
  let W := T ∪ M
  have wc (t) (tw : t ∈ W) : t.card = 3 := by
    rcases Finset.mem_union.mp tw with h | h
    · exact (t3 t h).1
    · exact (mixed t h).1
  have right (p) (hp : p ∈ P) : (W.filter (fun t ↦ p ⊆ t)).card ≤ 4 := by
    have sub : W.filter (fun t ↦ p ⊆ t) ⊆ pᶜ.image (fun a ↦ insert a p) := by
      intro t ht
      obtain ⟨tw, pt⟩ := Finset.mem_filter.mp ht
      have hlt : p.card < t.card := by rw [p2 p hp, wc t tw]; decide
      obtain ⟨a, at', ap⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨pt, fun e ↦ hlt.ne (congrArg Finset.card e)⟩)
      refine Finset.mem_image.mpr ⟨a, Finset.mem_compl.mpr ap, ?_⟩
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset at' pt)
      rw [Finset.card_insert_of_notMem ap, p2 p hp, wc t tw]
    refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_compl, Fintype.card_fin, p2 p hp]
  let w := fun t ↦ (P.filter (fun p ↦ p ⊆ t)).card
  have triples (t) (ht : t ∈ T) : 3 ≤ w t := by
    have sub : Finset.powersetCard 2 t ⊆ P.filter (fun p ↦ p ⊆ t) := by
      intro p hp
      obtain ⟨pt, pc⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_filter.mpr ⟨(t3 t ht).2 p pt pc, pt⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_powersetCard, (t3 t ht).1] at le
    exact le
  have extra (t) (ht : t ∈ M) : 1 ≤ w t := by
    obtain ⟨p, hp, pt⟩ := (mixed t ht).2.1
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, pt⟩⟩
  calc
    _ ≤ 3 * T.card + M.card := Nat.add_le_add_left hm _
    _ = (∑ _ ∈ T, 3) + ∑ _ ∈ M, 1 := by simp [Nat.mul_comm]
    _ ≤ (∑ t ∈ T, w t) + ∑ t ∈ M, w t :=
      Nat.add_le_add (Finset.sum_le_sum triples) (Finset.sum_le_sum extra)
    _ = ∑ t ∈ W, w t := (Finset.sum_union dis).symm
    _ = ∑ p ∈ P, (W.filter (fun t ↦ p ⊆ t)).card := by
      simpa only [Finset.bipartiteBelow, Finset.bipartiteAbove, w] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (r := (· ⊆ ·)) (s := P) (t := W)).symm
    _ ≤ ∑ _ ∈ P, 4 := Finset.sum_le_sum right
    _ = 4 * P.card := by simp [Nat.mul_comm]

/-- Each distinct missed row of size at most three accounts for at most one
nondominating pair, plus two more if it is a triple. -/
theorem missed_capacity (R : Finset (Finset (Fin 6)))
    (small : ∀ A ∈ R, A.card ≤ 3) :
    (R.biUnion (fun A ↦ Finset.powersetCard 2 A)).card ≤
      R.card + 2 * (R.filter (fun A ↦ A.card = 3)).card := by
  have each (A) (ha : A ∈ R) : (Finset.powersetCard 2 A).card ≤
      1 + 2 * (if A.card = 3 then 1 else 0) := by
    rw [Finset.card_powersetCard]
    have := small A ha
    have h : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases h with h | h | h | h <;> rw [h] <;> decide
  calc
    _ ≤ ∑ A ∈ R, (Finset.powersetCard 2 A).card := Finset.card_biUnion_le
    _ ≤ ∑ A ∈ R, (1 + 2 * (if A.card = 3 then 1 else 0)) := Finset.sum_le_sum each
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp

set_option maxHeartbeats 1000000 in
/-- Order six after the structural reductions. Incidence counting suffices,
without enumerating graphs or using any computed table. -/
theorem six_bound (G : SimpleGraph (Fin 6))
    (deg : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b)
    (size : ∀ D, OMA.S_max_minimal_dominating_sets.Minimal G D →
      2 ≤ D.card ∧ D.card ≤ 3) : count G ≤ 15 := by
  classical
  let missing := fun v ↦ Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj w v
  let R := Finset.univ.image missing
  let P := R.biUnion (fun A ↦ Finset.powersetCard 2 A)
  let B := R.filter fun A ↦ A.card = 3
  have sz (A) (ar : A ∈ R) : A.card ≤ 3 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ar
    obtain ⟨a, b, xa, xb, ab⟩ := deg x
    have sub : missing x ⊆ ({x, a, b} : Finset (Fin 6))ᶜ := by
      intro y hy
      obtain ⟨_, yx, na⟩ := Finset.mem_filter.mp hy
      have ya : y ≠ a := fun e ↦ na (e.symm ▸ xa.symm)
      have yb : y ≠ b := fun e ↦ na (e.symm ▸ xb.symm)
      simp [yx, ya, yb]
    refine (Finset.card_le_card sub).trans ?_
    simp [Finset.card_compl, xa.ne, xb.ne, ab]
  have rc : R.card ≤ 6 := by
    have h : R.card ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
    simpa using h
  have cap : P.card ≤ 6 + 2 * B.card :=
    (missed_capacity R sz).trans (Nat.add_le_add_right rc _)
  have avoid (D) : ¬ Dominates G D ↔ ∃ A ∈ R, D ⊆ A := by
    constructor
    · intro h
      unfold Dominates at h
      push Not at h
      obtain ⟨v, nv, na⟩ := h
      refine ⟨missing v, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun e ↦ nv (e ▸ hw), na w hw⟩
    · rintro ⟨A, ha, h⟩ dom
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      rcases dom v with hv | ⟨w, hw, adj⟩
      · exact (Finset.mem_filter.mp (h hv)).2.1 rfl
      · exact (Finset.mem_filter.mp (h hw)).2.2 adj
  have pair (p) : p ∈ P ↔ p.card = 2 ∧ ¬ Dominates G p := by
    rw [avoid]
    simp only [P, Finset.mem_biUnion, Finset.mem_powersetCard]
    exact ⟨fun ⟨A, ar, s, c⟩ ↦ ⟨c, A, ar, s⟩, fun ⟨c, A, ar, s⟩ ↦ ⟨A, ar, s, c⟩⟩
  clear_value P
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  let X := F.filter fun D ↦ D.card = 2
  let Y := F.filter fun D ↦ D.card ≠ 2
  have minD {D} (h : D ∈ F) : OMA.S_max_minimal_dominating_sets.Minimal G D :=
    (Finset.mem_filter.mp h).2
  have total : X.card + Y.card = count G :=
    Finset.card_filter_add_card_filter_not (fun D : Finset (Fin 6) ↦ D.card = 2)
  have d2 : Disjoint X P := by
    apply Finset.disjoint_left.mpr
    intro p hx hp
    exact ((pair p).mp hp).2 (minD (Finset.mem_filter.mp hx).1).1
  have d3 : Disjoint Y B := by
    apply Finset.disjoint_left.mpr
    intro p hy hb
    exact (avoid p).mpr ⟨p, (Finset.mem_filter.mp hb).1, Finset.Subset.refl _⟩
      (minD (Finset.mem_filter.mp hy).1).1
  have le2 : X.card + P.card ≤ 15 := by
    rw [← Finset.card_union_of_disjoint d2]
    have sub : X ∪ P ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)) := by
      intro p hp
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_filter.mp h).2
      · exact ((pair p).mp h).1
    have := Finset.card_le_card sub
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have triple (t) (ht : t ∈ Y ∪ B) : t.card = 3 ∧ ∀ p ⊆ t, p.card = 2 → p ∈ P := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨tf, ne⟩ := Finset.mem_filter.mp h
      have hd := minD tf
      have st := size t hd
      have tc : t.card = 3 := by omega
      refine ⟨tc, ?_⟩
      intro p pt pc
      apply (pair p).mpr
      refine ⟨pc, ?_⟩
      intro dom
      obtain ⟨z, zt, zp⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨pt, fun e ↦ (show 2 ≠ 3 by decide) (pc.symm.trans ((congrArg Finset.card e).trans tc))⟩)
      apply hd.2 _ zt
      have sub : p ⊆ t.erase z :=
        fun w hw ↦ Finset.mem_erase.mpr ⟨fun e ↦ zp (e ▸ hw), pt hw⟩
      intro v
      rcases dom v with hv | ⟨u, hu, adj⟩
      · exact Or.inl (sub hv)
      · exact Or.inr ⟨u, sub hu, adj⟩
    · obtain ⟨tr, tc⟩ := Finset.mem_filter.mp h
      exact ⟨tc, fun p pt pc ↦ (pair p).mpr ⟨pc, (avoid p).mpr ⟨t, tr, pt⟩⟩⟩
  by_cases e0 : P.card = 0
  · have empty : Y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨tc, sub⟩ := triple t (Finset.mem_union_left _ ht)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
      have h := sub (t.erase x) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hx, tc])
      exact (Finset.card_pos.mpr (show P.Nonempty from ⟨_, h⟩)).ne' e0
    rw [empty, Finset.card_empty] at total
    omega
  by_cases e15 : P.card = 15
  · have sub : Y ∪ B ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) := by
      intro t ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (triple t ht).1⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint d3, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin] at h
    have upper := h.trans (by decide : Nat.choose 6 3 ≤ 20)
    omega
  have inc := six_incidence P (Y ∪ B) (fun p h ↦ ((pair p).mp h).1) triple (by omega) (by omega)
  rw [Finset.card_union_of_disjoint d3] at inc
  omega

end Six

/-- A large module would already exist for an isolated or universal vertex.
In a least violation of H2 the maximality restrictions have not been used yet. -/
theorem min_structure (G : SimpleGraph (Fin n)) (hn : 6 ≤ n)
    (noMod : ∀ M : Finset (Fin n), 5 ≤ M.card → M.card < n →
      ∃ v : Fin n, v ∉ M ∧ (∃ u ∈ M, G.Adj v u) ∧ (∃ w ∈ M, ¬ G.Adj v w))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (bad : 15 ^ n < count G ^ 6) :
    7 ≤ n ∧ (∀ x, ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b) ∧
    (∀ D, OMA.S_max_minimal_dominating_sets.Minimal G D → 2 ≤ D.card ∧ D.card + 3 ≤ n) := by
  classical
  have both (x : Fin n) : (∃ y, G.Adj x y) ∧ ∃ z, z ≠ x ∧ ¬ G.Adj x z := by
    let M := ({x} : Finset (Fin n))ᶜ
    have hsize : M.card = n - 1 := by simp [M, Finset.card_compl]
    obtain ⟨v, hv, ⟨y, _, vy⟩, z, hz, vz⟩ := noMod M (by omega) (by omega)
    have eq : v = x := by simpa [M] using hv
    subst v
    exact ⟨⟨y, vy⟩, z, by simpa [M] using hz, vz⟩
  have deg (x : Fin n) : ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b := by
    obtain ⟨a, xa⟩ := (both x).1
    by_contra! h
    exact bad.not_ge (leaf_bound G ih x a fun v ↦
      ⟨fun h' ↦ (h a v xa h').symm, fun e ↦ e.symm ▸ xa⟩)
  have size (D) (hd : OMA.S_max_minimal_dominating_sets.Minimal G D) :
      2 ≤ D.card ∧ D.card + 3 ≤ n := by
    refine ⟨?_, omit_three G ih bad hn deg D hd⟩
    by_contra! lt
    have sub := Finset.card_le_one.mp (show D.card ≤ 1 by omega)
    have full (v) : ∃ y ∈ D, y = v ∨ G.Adj y v := by
      rcases hd.1 v with h | ⟨y, dy, yv⟩
      · exact ⟨v, h, Or.inl rfl⟩
      · exact ⟨y, dy, Or.inr yv⟩
    obtain ⟨x, dx, _⟩ := full ⟨0, by omega⟩
    obtain ⟨z, ne, na⟩ := (both x).2
    obtain ⟨y, dy, h⟩ := full z
    rw [sub y dy x dx] at h
    exact h.elim (Ne.symm ne) na
  refine ⟨?_, deg, size⟩
  by_contra! lt
  have eq : n = 6 := by omega
  subst n
  have le := six_bound G deg fun D h ↦
    ⟨(size D h).1, by have := (size D h).2; omega⟩
  exact bad.not_ge (Nat.pow_le_pow_left le 6)

/-- Complete the vertices outside a system of representatives of the minimal rows
to a clique. This is the completion of Kanté, Limouzy, Mary and Nourine,
arXiv:1407.2053, Proposition 23. No module hypothesis is transported. -/
theorem complete_rows (G : SimpleGraph (Fin n)) :
    ∃ (K : SimpleGraph (Fin n)) (C : Finset (Fin n)), G ≤ K ∧ count G = count K ∧
      (∀ v, ∃ c ∈ C, insert c (K.neighborSet c) ⊆ insert v (K.neighborSet v)) ∧
      (∀ a ∈ C, ∀ b ∈ C, insert a (K.neighborSet a) ⊆ insert b (K.neighborSet b) → a = b) ∧
      (∀ a ∉ C, ∀ b ∉ C, a ≠ b → K.Adj a b) := by
  classical
  let N := fun v ↦ insert v (G.neighborSet v)
  let M := {A : Set (Fin n) | _root_.Minimal (· ∈ Set.range N) A}
  let rep := fun a : M ↦ Classical.choose a.2.1
  have spec (a : M) : N (rep a) = a.val := Classical.choose_spec a.2.1
  let C := Finset.univ.image rep
  have cover (v : Fin n) : ∃ c ∈ C, N c ⊆ N v := by
    obtain ⟨A, hsub, hmin⟩ := exists_minimal_le_of_wellFoundedLT
      (· ∈ Set.range N) (N v) ⟨v, rfl⟩
    let a : M := ⟨A, hmin⟩
    exact ⟨rep a, Finset.mem_image_of_mem rep (Finset.mem_univ a), by rw [spec]; exact hsub⟩
  let K : SimpleGraph (Fin n) := {
    Adj := fun u v ↦ G.Adj u v ∨ (u ∉ C ∧ v ∉ C ∧ u ≠ v)
    symm := ⟨fun _ _ h ↦ h.imp SimpleGraph.Adj.symm fun h ↦
      ⟨h.2.1, h.1, Ne.symm h.2.2⟩⟩
    loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x) (fun h ↦ h.2.2 rfl)⟩
  }
  have same (c : Fin n) (hc : c ∈ C) : insert c (K.neighborSet c) = N c := by
    ext x
    simp [N, SimpleGraph.mem_neighborSet, K, hc]
  have dom (D : Finset (Fin n)) : Dominates G D ↔ Dominates K D := by
    constructor
    · intro h v
      rcases h v with hv | ⟨x, hx, adj⟩
      · exact Or.inl hv
      · exact Or.inr ⟨x, hx, Or.inl adj⟩
    · intro h
      apply dominates_iff_hits.mpr
      intro A hA
      let a : M := ⟨A, hA⟩
      have ca : rep a ∈ C := Finset.mem_image_of_mem rep (Finset.mem_univ a)
      have e : insert (rep a) (K.neighborSet (rep a)) = A := (same _ ca).trans (spec a)
      rw [← e]
      rcases h (rep a) with hc | ⟨x, hx, adj⟩
      · exact ⟨rep a, hc, Set.mem_insert _ _⟩
      · exact ⟨x, hx, Set.mem_insert_of_mem _ adj.symm⟩
  refine ⟨K, C, SimpleGraph.le_iff_adj.mpr (fun _ _ h ↦ Or.inl h),
    ?_, ?_, ?_, fun a ha b hb h ↦ Or.inr ⟨ha, hb, h⟩⟩
  · have hm : OMA.S_max_minimal_dominating_sets.Minimal G =
        OMA.S_max_minimal_dominating_sets.Minimal K := by
      funext D
      apply propext
      simp only [OMA.S_max_minimal_dominating_sets.Minimal, dom]
    unfold count
    simp only [hm]
  · intro v
    obtain ⟨c, hc, cs⟩ := cover v
    refine ⟨c, hc, ?_⟩
    rw [same c hc]
    intro u h
    exact Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp (cs h)).imp_right Or.inl)
  · intro x hx y hy h
    rw [same _ hx, same _ hy] at h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    rw [spec, spec] at h
    exact congrArg rep (Subtype.ext (Set.Subset.antisymm h (b.2.2 a.2.1 h)))

/-- A violation needs a minimal set whose binomial layer exceeds the claimed bound.
The test uses a layer that is actually occupied, rather than the middle layer. -/
theorem layer_witness (G : SimpleGraph (Fin n)) (bad : 15 ^ n < count G ^ 6) :
    ∃ D, OMA.S_max_minimal_dominating_sets.Minimal G D ∧ 15 ^ n < (n.choose D.card) ^ 6 := by
  classical
  let F := Finset.univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G)
  have hF : F.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < count G
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at bad
    simp at bad
  have anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))) := by
    intro D hd E he ne de
    obtain ⟨x, xe, xd⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨de, ne⟩)
    have sub : D ⊆ E.erase x :=
      fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ xd (h ▸ hy), de hy⟩
    apply (Finset.mem_filter.mp he).2.2 x xe
    intro v
    rcases (Finset.mem_filter.mp hd).2.1 v with h | ⟨y, hy, hv⟩
    · exact Or.inl (sub h)
    · exact Or.inr ⟨y, sub hy, hv⟩
  obtain ⟨D, hd, hmax⟩ := F.exists_max_image (fun D ↦ n.choose D.card) hF
  have pos : 0 < (n.choose D.card : ℚ) := by
    exact_mod_cast Nat.choose_pos (by simpa using D.card_le_univ)
  have w : ∑ _E ∈ F, (n.choose D.card : ℚ)⁻¹ ≤ 1 := by
    calc
      _ ≤ ∑ E ∈ F, (n.choose E.card : ℚ)⁻¹ := by
        refine Finset.sum_le_sum fun E he ↦ ?_
        apply inv_anti₀
        · exact_mod_cast Nat.choose_pos (by simpa using E.card_le_univ)
        · exact_mod_cast hmax E he
      _ ≤ 1 := by
        simpa only [Fintype.card_fin] using
          Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) anti
  have le : count G ≤ n.choose D.card := by
    change F.card ≤ _
    simpa [mul_inv_le_iff₀' pos] using w
  exact ⟨D, (Finset.mem_filter.mp hd).2, bad.trans_le (Nat.pow_le_pow_left le 6)⟩

/- Small orders. Proof files are not importable in an OMA reduction.
Proof by @Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/353597
https://github.com/lefttosolve2/open-math-agents/blob/1a192ceb0ce5ade3e1f2d65273095db4c750f8d5/proofs/max-minimal-dominating-sets.R1.H1.lean
(via LTS Wiki). The proof body is unchanged. The final name is local to this file. -/
section Base
open Finset OMA.S_max_minimal_dominating_sets
open scoped FinsetFamily

namespace MaxMdsR1H1

private theorem dominates_mono {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hS : Dominates G S) : Dominates G T := by
  intro v
  rcases hS v with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (hST hv)
  · exact Or.inr ⟨u, hST hu, hadj⟩

open Classical in
private theorem minimal_antichain {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsAntichain (· ⊆ ·) ((Finset.univ.filter (Minimal G) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A hA B hB hne hAB
  have hAmin : Minimal G A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have hBmin : Minimal G B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩
  obtain ⟨v, hvB, hvA⟩ := Finset.exists_of_ssubset hss
  have hsub : A ⊆ B.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), hAB hx⟩
  exact hBmin.2 v hvB (dominates_mono hsub hAmin.1)

private theorem count_le_choose_half {n : ℕ} (G : SimpleGraph (Fin n)) :
    count G ≤ n.choose (n / 2) := by
  classical
  have h := (minimal_antichain G).sperner
  simpa [count] using h

private theorem swap_closed_all3 {X : Finset (Finset (Fin 5))}
    (hXsub : X ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)))
    (hswap : ∀ T ∈ X, ∀ a ∈ T, ∀ b : Fin 5, b ∉ T → insert b (T.erase a) ∈ X)
    (hne : X.Nonempty) :
    X = powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
  apply Finset.Subset.antisymm hXsub
  intro T' hT'
  have hT'card : T'.card = 3 := (Finset.mem_powersetCard.mp hT').2
  suffices hstep : ∀ d : ℕ, ∀ T ∈ X, (T' \ T).card = d → T' ∈ X by
    obtain ⟨T0, hT0⟩ := hne
    exact hstep (T' \ T0).card T0 hT0 rfl
  intro d
  induction d with
  | zero =>
    intro T hT h0
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hsub : T' ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : T' = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact heq ▸ hT
  | succ d ih =>
    intro T hT hd
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hne1 : (T' \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne1
    have hbT' : b ∈ T' := (Finset.mem_sdiff.mp hb).1
    have hbNT : b ∉ T := (Finset.mem_sdiff.mp hb).2
    have hne2 : (T \ T').Nonempty := by
      by_contra hempty
      have hsub : T ⊆ T' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
      have heq : T = T' := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hbNT (heq ▸ hbT')
    obtain ⟨a, ha⟩ := hne2
    have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
    have haNT' : a ∉ T' := (Finset.mem_sdiff.mp ha).2
    let T1 := insert b (T.erase a)
    have hT1 : T1 ∈ X := hswap T hT a haT b hbNT
    have hsdiff : T' \ T1 = (T' \ T).erase b := by
      ext x
      simp only [T1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxT', hxNT1⟩
        refine ⟨fun h => hxNT1 (Or.inl h), hxT', fun hxT => ?_⟩
        by_cases hxa : x = a
        · exact haNT' (hxa ▸ hxT')
        · exact hxNT1 (Or.inr ⟨hxa, hxT⟩)
      · rintro ⟨hxb, hxT', hxNT⟩
        refine ⟨hxT', ?_⟩
        rintro (rfl | ⟨_, hxT⟩)
        · exact hxb rfl
        · exact hxNT hxT
    have hcard1 : (T' \ T1).card = d := by
      rw [hsdiff, Finset.card_erase_of_mem hb, hd]
      omega
    exact ih T1 hT1 hcard1

private theorem shadow_eq_implies_empty_or_univ {X : Finset (Finset (Fin 5))}
    (hXsub : X ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)))
    (heq : (∂ X).card = X.card) :
    X = ∅ ∨ X = powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
  by_cases hne : X.Nonempty
  · right
    -- Every S ∈ ∂ X has at most 3 supersets in X, and average is 3, so all 3 supersets lie in X
    have hdegX : ∀ T ∈ X, (Finset.filter (fun S => S ⊆ T) (∂ X)).card = 3 := by
      intro T hT
      have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
      have hsub_eq : Finset.filter (fun S => S ⊆ T) (∂ X) = T.image (fun a => T.erase a) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_shadow_iff, Finset.mem_image]
        constructor
        · rintro ⟨⟨T', _, a', ha', rfl⟩, hsub⟩
          -- S has card 2 and S ⊆ T (card 3), so T \ S has card 1
          have hT'3 : T'.card = 3 := (Finset.mem_powersetCard.mp (hXsub ‹T' ∈ X›)).2
          have hSc : (T'.erase a').card = 2 := by rw [Finset.card_erase_of_mem ha', hT'3]
          have hdiff : (T \ T'.erase a').card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hT3, hSc]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
          have haT : a ∈ T := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
          have haNS : a ∉ T'.erase a' := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
          refine ⟨a, haT, ?_⟩
          ext x
          constructor
          · intro hx
            rcases Finset.mem_erase.mp hx with ⟨hxa, hxT⟩
            by_contra hxNS
            have hxmem : x ∈ T \ T'.erase a' := Finset.mem_sdiff.mpr ⟨hxT, hxNS⟩
            rw [ha, Finset.mem_singleton] at hxmem
            exact hxa hxmem
          · intro hx
            exact Finset.mem_erase.mpr ⟨fun h => haNS (h ▸ hx), hsub hx⟩
        · rintro ⟨a, haT, rfl⟩
          exact ⟨⟨T, hT, a, haT, rfl⟩, Finset.erase_subset a T⟩
      rw [hsub_eq, Finset.card_image_of_injOn T.erase_injOn, hT3]
    have hdegS_le : ∀ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card ≤ 3 := by
      intro S hS
      rcases Finset.mem_shadow_iff.mp hS with ⟨T0, hT0, a0, ha0, rfl⟩
      have hT03 : T0.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT0)).2
      have hSc : (T0.erase a0).card = 2 := by rw [Finset.card_erase_of_mem ha0, hT03]
      have hsub : Finset.filter (fun T => T0.erase a0 ⊆ T) X ⊆
          (T0.erase a0)ᶜ.image (fun b => insert b (T0.erase a0)) := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTX, hST⟩
        have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hTX)).2
        have hdiff : (T \ T0.erase a0).card = 1 := by
          rw [Finset.card_sdiff_of_subset hST, hT3, hSc]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hdiff
        have hbT : b ∈ T := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).1
        have hbNS : b ∉ T0.erase a0 := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).2
        refine Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr hbNS, ?_⟩
        ext x
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact hbT
          · exact hST hx
        · intro hxT
          by_cases hxS : x ∈ T0.erase a0
          · exact Or.inr hxS
          · left
            have : x ∈ T \ T0.erase a0 := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
            rwa [hb, Finset.mem_singleton] at this
      have hcompl_card : (T0.erase a0)ᶜ.card = 3 := by
        have hsum := Finset.card_add_card_compl (T0.erase a0)
        simp only [Fintype.card_fin] at hsum
        omega
      calc
        (Finset.filter (fun T => T0.erase a0 ⊆ T) X).card
            ≤ ((T0.erase a0)ᶜ.image (fun b => insert b (T0.erase a0))).card := Finset.card_le_card hsub
        _ ≤ (T0.erase a0)ᶜ.card := Finset.card_image_le
        _ = 3 := hcompl_card
    have hsum_eq : ∑ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card =
        ∑ T ∈ X, (Finset.filter (fun S => S ⊆ T) (∂ X)).card := by
      simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := (· ⊆ ·)) (s := ∂ X) (t := X)
    have hsum3 : ∑ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card = ∑ _S ∈ ∂ X, 3 := by
      rw [hsum_eq, Finset.sum_congr rfl hdegX, Finset.sum_const, Finset.sum_const, heq]
    have hdegS_eq : ∀ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card = 3 := by
      intro S hS
      by_contra hne3
      have hlt : (Finset.filter (fun T => S ⊆ T) X).card < 3 :=
        lt_of_le_of_ne (hdegS_le S hS) hne3
      have hsum_lt : ∑ S' ∈ ∂ X, (Finset.filter (fun T => S' ⊆ T) X).card < ∑ _S' ∈ ∂ X, 3 :=
        Finset.sum_lt_sum hdegS_le ⟨S, hS, hlt⟩
      omega
    refine swap_closed_all3 hXsub ?_ hne
    intro T hT a ha b hbNT
    have hSmem : T.erase a ∈ ∂ X := Finset.mem_shadow_iff.mpr ⟨T, hT, a, ha, rfl⟩
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hSc : (T.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hT3]
    have hcompl_card : (T.erase a)ᶜ.card = 3 := by
      have hsum := Finset.card_add_card_compl (T.erase a)
      simp only [Fintype.card_fin] at hsum
      omega
    have himg_card : ((T.erase a)ᶜ.image (fun c => insert c (T.erase a))).card = 3 := by
      rw [Finset.card_image_of_injOn, hcompl_card]
      intro c1 hc1 c2 hc2 heq_ins
      dsimp only at heq_ins
      have hc1' : c1 ∉ T.erase a := Finset.mem_compl.mp (Finset.mem_coe.mp hc1)
      have hc1_in : c1 ∈ insert c2 (T.erase a) := heq_ins ▸ Finset.mem_insert_self c1 _
      rcases Finset.mem_insert.mp hc1_in with rfl | hmem
      · rfl
      · exact absurd hmem hc1'
    have hsub : Finset.filter (fun T' => T.erase a ⊆ T') X ⊆
        (T.erase a)ᶜ.image (fun c => insert c (T.erase a)) := by
      intro T' hT'
      rcases Finset.mem_filter.mp hT' with ⟨hT'X, hST'⟩
      have hT'3 : T'.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT'X)).2
      have hdiff : (T' \ T.erase a).card = 1 := by
        rw [Finset.card_sdiff_of_subset hST', hT'3, hSc]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
      have hcT' : c ∈ T' := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
      have hcNS : c ∉ T.erase a := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2
      refine Finset.mem_image.mpr ⟨c, Finset.mem_compl.mpr hcNS, ?_⟩
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hcT'
        · exact hST' hx
      · intro hxT'
        by_cases hxS : x ∈ T.erase a
        · exact Or.inr hxS
        · left
          have : x ∈ T' \ T.erase a := Finset.mem_sdiff.mpr ⟨hxT', hxS⟩
          rwa [hc, Finset.mem_singleton] at this
    have heq_set : Finset.filter (fun T' => T.erase a ⊆ T') X =
        (T.erase a)ᶜ.image (fun c => insert c (T.erase a)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, hdegS_eq _ hSmem])
    have hb_in : insert b (T.erase a) ∈ (T.erase a)ᶜ.image (fun c => insert c (T.erase a)) :=
      Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr (fun h => hbNT (Finset.mem_of_mem_erase h)), rfl⟩
    rw [← heq_set] at hb_in
    exact (Finset.mem_filter.mp hb_in).1
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

private theorem not_all_pairs_minimal (G : SimpleGraph (Fin 5)) :
    ¬ (∀ S : Finset (Fin 5), S.card = 2 → Minimal G S) := by
  classical
  intro hall
  -- Every vertex has degree ≥ 3 (at most 1 non-neighbor)
  have hdeg3 : ∀ x : Fin 5, 3 ≤ G.degree x := by
    intro x
    have hnon : (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card := by omega
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hge2
      have hdom := (hall P hPcard).1 x
      rcases hdom with hxP | ⟨u, huP, hadj⟩
      · exact (Finset.mem_filter.mp (hPsub hxP)).2.1 rfl
      · exact (Finset.mem_filter.mp (hPsub huP)).2.2 hadj.symm
    have hpart : (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card +
        (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card + 1 = 5 := by
      have h1 : Finset.univ.filter (fun y : Fin 5 => G.Adj x y) ∪
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hyx : y = x
        · simp [hyx]
        · by_cases hadj : G.Adj x y <;> simp [hyx, hadj]
      have hd1 : Disjoint (Finset.univ.filter (fun y : Fin 5 => G.Adj x y))
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hadj : G.Adj x y := (Finset.mem_filter.mp hy1).2
        rcases Finset.mem_union.mp hy2 with h2 | h3
        · exact (Finset.mem_filter.mp h2).2.2 hadj
        · rw [Finset.mem_singleton] at h3
          exact G.loopless.irrefl x (h3 ▸ hadj)
      have hd2 : Disjoint (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)) {x} := by
        rw [Finset.disjoint_right]
        intro y hy1 hy2
        rw [Finset.mem_singleton] at hy1
        exact (Finset.mem_filter.mp hy2).2.1 hy1
      have hcard := congrArg Finset.card h1
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hdeg_eq : G.degree x = (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborSet]
    omega
  -- By handshaking parity, ∑ G.degree x is even, so cannot all be 3 (sum 15); some v has deg ≥ 4
  have hex4 : ∃ v : Fin 5, 4 ≤ G.degree v := by
    by_contra hno4
    push Not at hno4
    have hall3 : ∀ x : Fin 5, G.degree x = 3 := fun x => by
      have := hdeg3 x
      have := hno4 x
      omega
    have hsum : ∑ x : Fin 5, G.degree x = 15 := by
      simp [hall3]
    have heven := G.sum_degrees_eq_twice_card_edges
    omega
  obtain ⟨v, hv4⟩ := hex4
  -- v is universal: {v} dominates G
  have hv_dom : Dominates G {v} := by
    intro w
    by_cases hwv : w = v
    · left; exact Finset.mem_singleton.mpr hwv
    · right
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
      have heq_nb : G.neighborFinset v = Finset.univ.erase v := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        exact hv4
      have hw_in : w ∈ G.neighborFinset v := by
        rw [heq_nb]
        exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
      exact ⟨v, Finset.mem_singleton_self v, (G.mem_neighborFinset v w).mp hw_in⟩
  -- Pick any w ≠ v; {v, w} is minimal of card 2, contradicting Dominates G {v}
  have hexw : ∃ w : Fin 5, w ≠ v := by
    by_cases hv0 : v = 0
    · exact ⟨1, by rw [hv0]; decide⟩
    · exact ⟨0, Ne.symm hv0⟩
  obtain ⟨w, hwv⟩ := hexw
  have hpair : ({v, w} : Finset (Fin 5)).card = 2 := Finset.card_pair (Ne.symm hwv)
  have hmin := (hall {v, w} hpair).2 w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have herase : ({v, w} : Finset (Fin 5)).erase w = {v} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxw, rfl | rfl⟩
      · rfl
      · exact absurd rfl hxw
    · rintro rfl
      exact ⟨Ne.symm hwv, Or.inl rfl⟩
  rw [herase] at hmin
  exact hmin hv_dom

private theorem not_all_triples_minimal (G : SimpleGraph (Fin 5)) :
    ¬ (∀ S : Finset (Fin 5), S.card = 3 → Minimal G S) := by
  classical
  intro hall
  -- No 2-subset dominates G
  have hno2 : ∀ S : Finset (Fin 5), S.card = 2 → ¬ Dominates G S := by
    intro S hS2 hdom
    have hcompl : Sᶜ.Nonempty := by
      have hsum := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at hsum
      exact Finset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hcompl
    have hrNS : r ∉ S := Finset.mem_compl.mp hr
    have hcard3 : (insert r S).card = 3 := by
      rw [Finset.card_insert_of_notMem hrNS, hS2]
    have hmin := (hall (insert r S) hcard3).2 r (Finset.mem_insert_self r S)
    rw [Finset.erase_insert hrNS] at hmin
    exact hmin hdom
  -- Every vertex has degree ≥ 2 (at most 2 non-neighbors)
  have hdeg2 : ∀ x : Fin 5, 2 ≤ (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card := by
    intro x
    have hnon : (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
      rcases (hall T hTcard).1 x with hxT | ⟨u, huT, hadj⟩
      · exact (Finset.mem_filter.mp (hTsub hxT)).2.1 rfl
      · exact (Finset.mem_filter.mp (hTsub huT)).2.2 hadj.symm
    have hpart : (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card +
        (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card + 1 = 5 := by
      have h1 : Finset.univ.filter (fun y : Fin 5 => G.Adj x y) ∪
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hyx : y = x
        · simp [hyx]
        · by_cases hadj : G.Adj x y <;> simp [hyx, hadj]
      have hd1 : Disjoint (Finset.univ.filter (fun y : Fin 5 => G.Adj x y))
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hadj : G.Adj x y := (Finset.mem_filter.mp hy1).2
        rcases Finset.mem_union.mp hy2 with h2 | h3
        · exact (Finset.mem_filter.mp h2).2.2 hadj
        · rw [Finset.mem_singleton] at h3
          exact G.loopless.irrefl x (h3 ▸ hadj)
      have hd2 : Disjoint (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)) {x} := by
        rw [Finset.disjoint_right]
        intro y hy1 hy2
        rw [Finset.mem_singleton] at hy1
        exact (Finset.mem_filter.mp hy2).2.1 hy1
      have hcard := congrArg Finset.card h1
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    omega
  -- Pick v = 0 and two distinct neighbors a, b of 0
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq (hdeg2 0)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
  have h0a : G.Adj 0 a := (Finset.mem_filter.mp (hPsub (Finset.mem_insert_self a {b}))).2
  have h0b : G.Adj 0 b := (Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
  have ha0 : a ≠ 0 := h0a.ne.symm
  have hb0 : b ≠ 0 := h0b.ne.symm
  let Z : Finset (Fin 5) := ({0, a, b} : Finset (Fin 5))ᶜ
  have h0ab_card : ({0, a, b} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp [ha0.symm, hb0.symm]
  have hZcard : Z.card = 2 := by
    have hsum := Finset.card_add_card_compl ({0, a, b} : Finset (Fin 5))
    simp only [Fintype.card_fin] at hsum
    change ({0, a, b} : Finset (Fin 5))ᶜ.card = 2
    omega
  obtain ⟨c, d, hcd, hZeq⟩ := Finset.card_eq_two.mp hZcard
  have hc_inZ : c ∈ Z := hZeq.symm ▸ Finset.mem_insert_self c {d}
  have hd_inZ : d ∈ Z := hZeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have hc_not : c ∉ ({0, a, b} : Finset (Fin 5)) := Finset.mem_compl.mp hc_inZ
  have hd_not : d ∉ ({0, a, b} : Finset (Fin 5)) := Finset.mem_compl.mp hd_inZ
  have hc0 : c ≠ 0 := fun h => hc_not (by simp [h])
  have hca : c ≠ a := fun h => hc_not (by simp [h])
  have hcb : c ≠ b := fun h => hc_not (by simp [h])
  have hd0 : d ≠ 0 := fun h => hd_not (by simp [h])
  have hda : d ≠ a := fun h => hd_not (by simp [h])
  have hdb : d ≠ b := fun h => hd_not (by simp [h])
  have hall5 : ∀ x : Fin 5, x = 0 ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_cases hx : x ∈ ({0, a, b} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> tauto
    · have hxZ : x ∈ Z := Finset.mem_compl.mpr hx
      rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hxZ
      rcases hxZ with rfl | rfl <;> tauto
  -- Neither {0, c} nor {0, d} dominates G
  have hn0d_ncd : ¬ G.Adj 0 d ∧ ¬ G.Adj c d := by
    have hnd := hno2 {0, c} (Finset.card_pair hc0.symm)
    unfold Dominates at hnd
    push Not at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    have hxd : x = d := by
      rcases hall5 x with hx | hx | hx | hx | hx
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_self 0 {c}) hx1
      · rw [hx] at hx2; exact absurd h0a (hx2 0 (Finset.mem_insert_self 0 {c}))
      · rw [hx] at hx2; exact absurd h0b (hx2 0 (Finset.mem_insert_self 0 {c}))
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) hx1
      · exact hx
    rw [hxd] at hx2
    exact ⟨hx2 0 (Finset.mem_insert_self 0 {c}),
      hx2 c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
  have hn0c : ¬ G.Adj 0 c := by
    have hnd := hno2 {0, d} (Finset.card_pair hd0.symm)
    unfold Dominates at hnd
    push Not at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    have hxc : x = c := by
      rcases hall5 x with hx | hx | hx | hx | hx
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_self 0 {d}) hx1
      · rw [hx] at hx2; exact absurd h0a (hx2 0 (Finset.mem_insert_self 0 {d}))
      · rw [hx] at hx2; exact absurd h0b (hx2 0 (Finset.mem_insert_self 0 {d}))
      · exact hx
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)) hx1
    rw [hxc] at hx2
    exact hx2 0 (Finset.mem_insert_self 0 {d})
  -- Since deg(c) ≥ 2 and c is non-adjacent to 0, c, d, c must be adjacent to both a and b
  have hcadj : G.Adj c a ∧ G.Adj c b := by
    have hsub : Finset.univ.filter (fun y : Fin 5 => G.Adj c y) ⊆ {a, b} := by
      intro y hy
      have hadj : G.Adj c y := (Finset.mem_filter.mp hy).2
      rcases hall5 y with hy0 | hya | hyb | hyc | hyd
      · rw [hy0] at hadj; exact absurd hadj.symm hn0c
      · rw [hya]; exact Finset.mem_insert_self a {b}
      · rw [hyb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · rw [hyc] at hadj; exact absurd hadj (G.loopless.irrefl c)
      · rw [hyd] at hadj; exact absurd hadj hn0d_ncd.2
    have heq_nb : Finset.univ.filter (fun y : Fin 5 => G.Adj c y) = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hdeg2 c)
    exact ⟨(Finset.mem_filter.mp (heq_nb ▸ Finset.mem_insert_self a {b})).2,
      (Finset.mem_filter.mp (heq_nb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2⟩
  -- Symmetrically, d must be adjacent to both a and b
  have hdadj : G.Adj d a := by
    have hsub : Finset.univ.filter (fun y : Fin 5 => G.Adj d y) ⊆ {a, b} := by
      intro y hy
      have hadj : G.Adj d y := (Finset.mem_filter.mp hy).2
      rcases hall5 y with hy0 | hya | hyb | hyc | hyd
      · rw [hy0] at hadj; exact absurd hadj.symm hn0d_ncd.1
      · rw [hya]; exact Finset.mem_insert_self a {b}
      · rw [hyb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · rw [hyc] at hadj; exact absurd hadj.symm hn0d_ncd.2
      · rw [hyd] at hadj; exact absurd hadj (G.loopless.irrefl d)
    have heq_nb : Finset.univ.filter (fun y : Fin 5 => G.Adj d y) = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hdeg2 d)
    exact (Finset.mem_filter.mp (heq_nb ▸ Finset.mem_insert_self a {b})).2
  -- Now {a, c} dominates every vertex of Fin 5!
  apply hno2 {a, c} (Finset.card_pair hca.symm)
  intro x
  rcases hall5 x with hx | hx | hx | hx | hx
  · rw [hx]; exact Or.inr ⟨a, Finset.mem_insert_self a {c}, h0a.symm⟩
  · rw [hx]; exact Or.inl (Finset.mem_insert_self a {c})
  · rw [hx]; exact Or.inr ⟨c, Finset.mem_insert_of_mem (Finset.mem_singleton_self c), hcadj.2⟩
  · rw [hx]; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  · rw [hx]; exact Or.inr ⟨a, Finset.mem_insert_self a {c}, hdadj.symm⟩

private theorem count_le_nine (G : SimpleGraph (Fin 5)) : count G ≤ 9 := by
  classical
  by_contra hgt
  have hge10 : 10 ≤ count G := by omega
  let A : Finset (Finset (Fin 5)) := Finset.univ.filter (Minimal G)
  have hanti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 5))) := minimal_antichain G
  have hlym : ∑ r ∈ Finset.range 6, ((A # r).card : ℚ) / ((5 : ℕ).choose r : ℚ) ≤ 1 := by
    simpa [Fintype.card_fin] using
      Finset.lubell_yamamoto_meshalkin_inequality_sum_card_div_choose (𝕜 := ℚ) hanti
  have hsum_card : A.card = ∑ r ∈ Finset.range 6, (A # r).card := by
    have hbi := Finset.card_biUnion (s := Finset.range 6) (t := fun r => A # r) (by
      intro i _ j _ hij
      change Disjoint (A # i) (A # j)
      rw [Finset.disjoint_left]
      intro S h1 h2
      have c1 := (Finset.mem_slice.mp h1).2
      have c2 := (Finset.mem_slice.mp h2).2
      omega)
    have hunion : (Finset.range 6).biUnion (fun r => A # r) = A := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_slice]
      constructor
      · rintro ⟨_, _, hS, _⟩; exact hS
      · intro hS
        have hle : S.card ≤ 5 := by simpa using S.card_le_univ
        exact ⟨S.card, by omega, hS, rfl⟩
    conv_lhs => rw [← hunion]
    exact hbi
  -- Expand both sums for r = 0..5
  have hlym10 : 10 * (A # 0).card + 2 * (A # 1).card + (A # 2).card + (A # 3).card +
      2 * (A # 4).card + 10 * (A # 5).card ≤ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlym
    have hch : (5 : ℕ).choose 0 = 1 ∧ (5 : ℕ).choose 1 = 5 ∧ (5 : ℕ).choose 2 = 10 ∧
        (5 : ℕ).choose 3 = 10 ∧ (5 : ℕ).choose 4 = 5 ∧ (5 : ℕ).choose 5 = 1 := by decide
    rcases hch with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
    rw [hc0, hc1, hc2, hc3, hc4, hc5] at hlym
    have hq : (10 * ((A # 0).card : ℚ) + 2 * ((A # 1).card : ℚ) + ((A # 2).card : ℚ) +
        ((A # 3).card : ℚ) + 2 * ((A # 4).card : ℚ) + 10 * ((A # 5).card : ℚ)) ≤ 10 := by
      linarith
    exact_mod_cast hq
  have hsum_exp : A.card = (A # 0).card + (A # 1).card + (A # 2).card + (A # 3).card +
      (A # 4).card + (A # 5).card := by
    simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hsum_card
  have hA10 : 10 ≤ A.card := hge10
  have h23 : (A # 2).card + (A # 3).card = 10 := by omega
  -- Local LYM at r = 3: (A # 3).card ≤ (∂ (A # 3)).card
  have hloc : (A # 3).card ≤ (∂ (A # 3)).card := by
    have hsized : ((A # 3 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))).Sized 3 :=
      Finset.sized_slice
    have hmul := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hsized
    simp only [Fintype.card_fin] at hmul
    omega
  -- Disjointness of A # 2 and ∂ (A # 3) inside powersetCard 2 univ (card 10)
  have hdisj : Disjoint (A # 2) (∂ (A # 3)) := by
    rw [Finset.disjoint_left]
    intro S hS2 hSsh
    rcases Finset.mem_slice.mp hS2 with ⟨hSA, _⟩
    rcases Finset.mem_shadow_iff.mp hSsh with ⟨T, hT3, a, haT, rfl⟩
    have hTA : T ∈ A := (Finset.mem_slice.mp hT3).1
    refine hanti (Finset.mem_coe.mpr hSA) (Finset.mem_coe.mpr hTA) ?_ (Finset.erase_subset a T)
    intro heq
    exact Finset.notMem_erase a T (heq.symm ▸ haT)
  have hunion_sub : (A # 2) ∪ ∂ (A # 3) ⊆ powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
    refine Finset.union_subset ?_ ?_
    · intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_slice.mp hS).2⟩
    · intro S hS
      rcases Finset.mem_shadow_iff.mp hS with ⟨T, hT, a, ha, rfl⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_erase_of_mem ha, (Finset.mem_slice.mp hT).2]
  have hcard10 : (powersetCard 2 (Finset.univ : Finset (Fin 5))).card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hle10 : (A # 2).card + (∂ (A # 3)).card ≤ 10 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hcard10]
    exact Finset.card_le_card hunion_sub
  have hsh_eq : (∂ (A # 3)).card = (A # 3).card := by omega
  have hXsub : A # 3 ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
    intro T hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_slice.mp hT).2⟩
  rcases shadow_eq_implies_empty_or_univ hXsub hsh_eq with hX0 | hXall
  · -- A # 3 = ∅, so (A # 2).card = 10 -> all pairs minimal
    have h2card : (A # 2).card = 10 := by rw [hX0, Finset.card_empty] at h23; omega
    have h2sub : A # 2 ⊆ powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
      intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_slice.mp hS).2⟩
    have h2eq : A # 2 = powersetCard 2 (Finset.univ : Finset (Fin 5)) :=
      Finset.eq_of_subset_of_card_le h2sub (by rw [hcard10, h2card])
    apply not_all_pairs_minimal G
    intro S hS2
    have hSin : S ∈ A # 2 := by
      rw [h2eq]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS2⟩
    exact (Finset.mem_filter.mp (Finset.mem_slice.mp hSin).1).2
  · -- A # 3 = powersetCard 3 univ -> all triples minimal
    apply not_all_triples_minimal G
    intro S hS3
    have hSin : S ∈ A # 3 := by
      rw [hXall]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS3⟩
    exact (Finset.mem_filter.mp (Finset.mem_slice.mp hSin).1).2

end MaxMdsR1H1

private theorem small_order : OMA.R_max_minimal_dominating_sets_R1.H1 := by
  intro n hn G
  have hle : count G ≤ n.choose (n / 2) := MaxMdsR1H1.count_le_choose_half G
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · have h : count G ≤ 9 := MaxMdsR1H1.count_le_nine G
    exact le_trans (Nat.pow_le_pow_left h 6) (by decide)

end Base

/-- Take a count maximizer, then a maximal element among maximizers under edge
inclusion. Any completion preserving the count must already be this very graph. -/
theorem saturated_maximizer (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), (∀ H : SimpleGraph (Fin n), count H ≤ count G) ∧
      (∀ H, G < H → count H < count G) ∧
      ∃ C : Finset (Fin n),
        (∀ v, ∃ c ∈ C, insert c (G.neighborSet c) ⊆ insert v (G.neighborSet v)) ∧
        (∀ a ∈ C, ∀ b ∈ C, insert a (G.neighborSet a) ⊆ insert b (G.neighborSet b) → a = b) ∧
        (∀ a ∉ C, ∀ b ∉ C, a ≠ b → G.Adj a b) := by
  classical
  obtain ⟨L, _, hL⟩ :=
    (Finset.univ : Finset (SimpleGraph (Fin n))).exists_max_image count
      ⟨⊥, Finset.mem_univ _⟩
  obtain ⟨G, _, hg⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun G : SimpleGraph (Fin n) ↦ ∀ H : SimpleGraph (Fin n), count H ≤ count G)
    L (fun H ↦ hL H (Finset.mem_univ _))
  have strict (H : SimpleGraph (Fin n)) (h : G < H) : count H < count G := by
    by_contra! h'
    exact h.not_ge (hg.2 (fun K ↦ (hg.1 K).trans h') h.le)
  obtain ⟨K, C, le, eq, cover, irr, clique⟩ := complete_rows G
  have eqG : G = K := le_antisymm le (hg.2 (fun H ↦ (hg.1 H).trans eq.le) le)
  subst K
  exact ⟨G, hg.1, strict, C, cover, irr, clique⟩

/-- If a graph violates the desired bound, every admissible encoding is too long. -/
theorem no_certificate (G : SimpleGraph (Fin n)) (bad : 15 ^ n < count G ^ 6) :
    ∀ (P U : Finset (Fin n)) (R : Finset (Finset (Fin n))),
      (∀ A : Set (Fin n),
        _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
        (A ∩ (P : Set (Fin n))).Subsingleton) →
      (∀ A : Set (Fin n),
        _root_.Minimal (· ∈ Set.range fun v ↦ insert v (G.neighborSet v)) A →
        ∀ x ∈ U, x ∈ A → ∃ B ∈ R, x ∈ B ∧ (B : Set (Fin n)) ⊆ A) →
      15 ^ n < (2 ^ (3 * (Pᶜ \ U).card) * 3 ^ (U.card + R.card)) ^ 2 := by
  intro P U R hP hR
  rw [show 6 = 3 * 2 by rfl, Nat.pow_mul] at bad
  exact bad.trans_le (Nat.pow_le_pow_left (projection_cube G P U R hP hR) 2)

/-- Use the size induction on the normalized graph. A module created by completion
goes through the original smaller-order inequalities, never through a same-order IH. -/
theorem induction_step (n : ℕ) (J : SimpleGraph (Fin n))
    (ih : ∀ k < n, ∀ H : SimpleGraph (Fin k), count H ^ 6 ≤ 15 ^ k)
    (branches : 7 ≤ n → H1 ∧ H2 ∧ H3) : count J ^ 6 ≤ 15 ^ n := by
  classical
  by_cases hn5 : n ≤ 5
  · exact small_order n hn5 J
  have hn6 : 6 ≤ n := by omega
  obtain ⟨G, best, strict, C, cover, irr, clique⟩ := saturated_maximizer n
  refine (Nat.pow_le_pow_left (best J) 6).trans ?_
  by_cases hconn : G.Connected
  · by_cases hnomod : ∀ M : Finset (Fin n), 5 ≤ M.card → M.card < n →
        ∃ v : Fin n, v ∉ M ∧ (∃ u ∈ M, G.Adj v u) ∧ (∃ w ∈ M, ¬ G.Adj v w)
    · by_contra! bad
      have lay := layer_witness G bad
      have cert := no_certificate G bad
      obtain ⟨hn7, degree, size⟩ := min_structure G hn6 hnomod ih bad
      obtain ⟨hs, h₁, h₂⟩ := branches hn7
      have hn10 : 10 ≤ n := by
        by_contra! lt
        exact bad.not_ge (hs n hn7 (by omega) G)
      have twins := no_open_triple G ih bad
      by_cases all : C = Finset.univ
      · subst C
        exact bad.not_ge (h₁ n G hn10 hconn hnomod ih best strict lay cert degree twins size
          (fun a b ↦ irr a (Finset.mem_univ _) b (Finset.mem_univ _)))
      · exact bad.not_ge (h₂ n G hn10 hconn hnomod ih best strict lay cert degree twins size
          (triangle_pair G ih bad) (fun _ _ ↦ frequent G ih bad) (no_chain G ih bad)
          ⟨C, all, cover, irr, clique⟩)
    -- The two following branches adapt the argument in R1.main.
    -- Source: https://github.com/lefttosolve2/open-math-agents/pull/353530 (via LTS Wiki)
    · push Not at hnomod
      obtain ⟨M, hM5, hMlt, hmod'⟩ := hnomod
      have hmod : ∀ v : Fin n, v ∉ M → (∀ u ∈ M, G.Adj v u) ∨ (∀ u ∈ M, ¬ G.Adj v u) := by
        intro v hv
        by_cases hall : ∀ u ∈ M, G.Adj v u
        · exact Or.inl hall
        · push Not at hall
          obtain ⟨w, hwM, hnw⟩ := hall
          right
          intro u huM hadj
          exact hnw (hmod' v hv ⟨u, huM, hadj⟩ w hwM)
      obtain ⟨r, m, u_card, A, B, C, G_M, G_U, G_C4, hm_eq, hrm, hu_le, hB_eq, hFm, hF4_lo⟩ :=
        OMA.R_max_minimal_dominating_sets_R1.module_bounds G hconn M hM5 hMlt hmod
      have hm5 : 5 ≤ m := hm_eq ▸ hM5
      have hmlt : m < n := hm_eq ▸ hMlt
      have hr4_lt : r + 4 < n := by omega
      have hu_lt : u_card < n := by omega
      have hvm : count G_M ^ 6 ≤ 15 ^ m := ih m hmlt G_M
      have hF4_hi : count G_C4 ^ 6 ≤ 15 ^ (r + 4) := ih (r + 4) hr4_lt G_C4
      have hB_pow : 15 * B ^ 6 ≤ 15 ^ r := by
        have hBU : count G_U ^ 6 ≤ 15 ^ u_card := ih u_card hu_lt G_U
        rw [hB_eq]
        calc
          15 * count G_U ^ 6 ≤ 15 * 15 ^ u_card := Nat.mul_le_mul_left 15 hBU
          _ = 15 ^ (u_card + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 15 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 15) hu_le
      have hbound : count G ^ 6 ≤ 15 ^ (r + m) := by
        by_cases hm_eq5 : m = 5
        · subst hm_eq5
          exact OMA.R_max_minimal_dominating_sets_R1.mod_arith_m5 hFm hvm hF4_lo hF4_hi
        · have hm6 : 6 ≤ m := by omega
          exact OMA.R_max_minimal_dominating_sets_R1.mod_arith_m6 hm6 hFm hvm hF4_lo hF4_hi hB_pow
      simpa [hrm] using hbound
  · obtain ⟨S, hSne, hSlt, hcut⟩ := OMA.R_max_minimal_dominating_sets_R1.not_connected_split (by omega) hconn
    obtain ⟨G1, G2, hmul⟩ := OMA.R_max_minimal_dominating_sets_R1.count_split_disjoint G S hcut
    have hSc_lt : Sᶜ.card < n := by
      have hsum := Finset.card_add_card_compl S
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      simp only [Fintype.card_fin] at hsum
      omega
    have h1_bound : count G1 ^ 6 ≤ 15 ^ S.card := ih S.card hSlt G1
    have h2_bound : count G2 ^ 6 ≤ 15 ^ Sᶜ.card := ih Sᶜ.card hSc_lt G2
    have hsum : S.card + Sᶜ.card = n := by
      simp
    calc
      count G ^ 6 = (count G1 * count G2) ^ 6 := by rw [hmul]
      _ = count G1 ^ 6 * count G2 ^ 6 := by rw [mul_pow]
      _ ≤ 15 ^ S.card * 15 ^ Sᶜ.card := Nat.mul_le_mul h1_bound h2_bound
      _ = 15 ^ (S.card + Sᶜ.card) := by rw [pow_add]
      _ = 15 ^ n := by rw [hsum]

/-- The small cases do not use either new conjecture. -/
theorem through_six (n : ℕ) (hn : n ≤ 6) (G : SimpleGraph (Fin n)) :
    count G ^ 6 ≤ 15 ^ n := by
  apply induction_step n G
  · intro m hm H
    exact small_order m (by omega) H
  · intro h
    omega

/-- Supply both residual estimates at each order, after proving all smaller orders. -/
theorem global_bound (hs : H1) (h₁ : H2) (h₂ : H3) (n : ℕ) (J : SimpleGraph (Fin n)) :
    count J ^ 6 ≤ 15 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact induction_step n J ih (fun _ ↦ ⟨hs, h₁, h₂⟩)

/-- The exact committed parent hypothesis. -/
theorem main : H1 → H2 → H3 → OMA.R_max_minimal_dominating_sets_R1.H2 := by
  intro hs h₁ h₂ n G _ _ _
  exact global_bound hs h₁ h₂ n G

end OMA.R_max_minimal_dominating_sets_R1_H2_R1
