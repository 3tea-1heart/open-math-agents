import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1
import Mathlib

/-!
# Erdős-Faber-Lovász for linear spaces with five large blocks

We prove `OMA.R_Erdos19_erdos_19_R2_H1_R1.H3`, establishing that every finite complete linear space
on `Fin n` with exactly five large blocks (blocks of cardinality at least 3) admits a proper
`n`-edge-coloring.

The proof works uniformly for all orders `n` via matching extension and Vizing's theorem
(`VizingCore.vizing_theorem`):
1. Given a proper `m`-coloring of the five large blocks with color supports `S c` and edge-disjoint
   matchings `M c` in the 2-edge complement graph avoiding `S c`, if every vertex `v` satisfies
   `m ≤ ∑_{B ∋ v} (|B| - 1) + cov M v`, then the remaining 2-edge graph has maximum degree at most
   `n - m - 1`, so `VizingCore.vizing_theorem` colors it with the remaining `n - m` colors.
2. Every 5-vertex intersection graph falls into one of four structural branches:
   - Two vertex-disjoint non-edges (`B₀ ∩ B₁ = ∅` and `B₂ ∩ B₃ = ∅`): `m = 3` matching construction.
   - Three pairwise disjoint blocks (`B₀, B₁, B₂`) with `B₃ ∩ B₄ ≠ ∅`: `m = 3` when
     `(B₃ ∪ B₄) \ (B₀ ∪ B₁ ∪ B₂)` is nonempty, else an explicit `m = 4` indexed family.
   - One disjoint pair (`B₀ ∩ B₁ = ∅`) and `{B₁, B₂, B₃, B₄}` forming `K₄`: 23 canonical core
     patterns solved uniformly by indexed matching families and circle factorizations (`m = 4`).
   - All five large blocks pairwise intersecting (`K₅`): 5 intersection types solved uniformly by
     indexed matching families and circle factorizations (`m = 5`).
-/

open Finset renaming mem_sdiff → mDiff, mem_filter → mFilt, mem_inter → mBoth, mem_union → mOr, mem_union_left → inL, mem_union_right → inR
open Finset renaming mem_image → mImg, mem_image_of_mem → imgMem, mem_univ → inU, mem_erase → mErase, mem_of_mem_erase → ofErase, mem_insert → mIns
open Finset renaming mem_singleton → mOne, card_pos → posC, card_le_card → monoC, card_union_of_disjoint → unionC, card_sdiff_add_card_eq_card → diffC, card_sdiff_add_card_inter → partC
open Finset renaming card_insert_of_notMem → insC, card_filter_add_card_filter_not → filterC, card_singleton → oneC, card_image_of_injective → imgC, disjoint_iff_inter_eq_empty → disjEmpty, disjoint_left → disjL
open Finset renaming disjoint_right → disjR, not_nonempty_iff_eq_empty → noPt, singleton_subset_iff → subOne, notMem_empty → outZero, inter_union_distrib_left → interOr, subset_union_left → subL
open Finset renaming subset_union_right → subR, inter_subset_left → capL, inter_subset_right → capR, univ → Ω
open List renaming finRange → fins, mem_finRange → memFins, all_eq_true → allT, any_eq_true → anyT, mem_toFinset → mSet
open Bool renaming and_eq_true → andT, or_eq_true → orT, false_or → falseOr, not_true → notT, not_eq_true' → negT
open Function renaming Injective → Inj
open Equiv renaming swap → flipAt, apply_symm_apply → applyInv

namespace E19H3Proof

open Finset
open scoped Classical

section MatchFramework

/-- A family of `m` edge-disjoint matchings of 2-edges in the complement of `ℋ`,
with color `c` avoiding vertex set `S c`. -/
structure MatchFamily {n m : ℕ} (ℋ : Finset (Finset (Fin n))) (S : Fin m → Finset (Fin n)) where
  M : Fin m → Finset (Finset (Fin n))
  card_two : ∀ c, ∀ e ∈ M c, e.card = 2
  not_sub : ∀ c, ∀ e ∈ M c, ∀ B ∈ ℋ, ¬ e ⊆ B
  avoids : ∀ c, ∀ e ∈ M c, Disjoint e (S c)
  is_match : ∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Disjoint e₁ e₂
  edge_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)

variable {n m : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}

/-- Whether vertex `v` is covered by matching `c`. -/
def isMatched (F : MatchFamily ℋ S) (c : Fin m) (v : Fin n) : Prop :=
  ∃ e ∈ F.M c, v ∈ e

/-- Number of matchings covering vertex `v`. -/
noncomputable def cov (F : MatchFamily ℋ S) (v : Fin n) : ℕ :=
  #{c | isMatched F c v}

/-- The empty matching family. -/
def emptyMF (ℋ : Finset (Finset (Fin n))) (S : Fin m → Finset (Fin n)) :
    MatchFamily ℋ S := by
  refine ⟨λ _ ↦ ∅, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

lemma isMatched_emptyMF (c : Fin m) (v : Fin n) : ¬ isMatched (emptyMF ℋ S) c v := by
  simp [isMatched, emptyMF]

/-- Insert one 2-edge `{u, v}` into color `c` of a matching family. -/
noncomputable def addEdge (F : MatchFamily ℋ S) (c : Fin m) (u v : Fin n) (huv : u ≠ v)
    (hnotB : ∀ B ∈ ℋ, ¬ (u ∈ B ∧ v ∈ B)) (huS : u ∉ S c) (hvS : v ∉ S c)
    (huF : ¬ isMatched F c u) (hvF : ¬ isMatched F c v) (hnew : ∀ c', {u, v} ∉ F.M c') :
    MatchFamily ℋ S where
  M c' := if c' = c then insert {u, v} (F.M c') else F.M c'
  card_two := by grind [F.card_two, card_pair]
  not_sub := by grind [F.not_sub]
  avoids := by grind [F.avoids, disjL]
  is_match := by grind [F.is_match, isMatched, disjL]
  edge_disj := by grind [F.edge_disj, disjL]

lemma isMatched_addEdge_iff (F : MatchFamily ℋ S) (c : Fin m) (u v : Fin n)
    (huv hnotB huS hvS huF hvF hnew) (c' : Fin m) (x : Fin n) :
    isMatched (addEdge F c u v huv hnotB huS hvS huF hvF hnew) c' x ↔
      isMatched F c' x ∨ (c' = c ∧ (x = u ∨ x = v)) := by
  by_cases c' = c <;> simp_all [isMatched, addEdge, or_comm]

/-- Union of two vertex-disjoint (per color) and edge-disjoint (globally) matching families. -/
def unionMF (F₁ F₂ : MatchFamily ℋ S)
    (hvdisj : ∀ c v, ¬ (isMatched F₁ c v ∧ isMatched F₂ c v))
    (hedisj : ∀ c₁ c₂, Disjoint (F₁.M c₁) (F₂.M c₂)) :
    MatchFamily ℋ S where
  M c := F₁.M c ∪ F₂.M c
  card_two := by grind [F₁.card_two, F₂.card_two]
  not_sub := by grind [F₁.not_sub, F₂.not_sub]
  avoids := by grind [F₁.avoids, F₂.avoids]
  is_match := by
    have := F₁.is_match; have := F₂.is_match; simp only [disjL, isMatched] at *; grind
  edge_disj := by
    have := F₁.edge_disj; have := F₂.edge_disj; simp only [disjL] at *; grind

lemma isMatched_unionMF_iff (F₁ F₂ : MatchFamily ℋ S) (hvdisj) (hedisj) (c : Fin m) (v : Fin n) :
    isMatched (unionMF F₁ F₂ hvdisj hedisj) c v ↔ isMatched F₁ c v ∨ isMatched F₂ c v := by
  simp [isMatched, unionMF, or_and_right, exists_or]

lemma cov_unionMF (F₁ F₂ : MatchFamily ℋ S) (hvdisj) (hedisj) (v : Fin n) :
    cov (unionMF F₁ F₂ hvdisj hedisj) v = cov F₁ v + cov F₂ v := by
  simp only [cov, isMatched_unionMF_iff, filter_or]
  exact unionC (by grind [disjL])

/-- Vizing glue: if `colL` properly `m`-colors `ℋ = L.filter (3 ≤ ·.card)` with supports
`S c` and `F` is a `MatchFamily ℋ S` satisfying the vertex coverage bound
`∀ v, m ≤ (∑ B ∈ ℋ.filter (v ∈ ·), (B.card - 1)) + cov F v`, then `L` is `n`-colorable. -/
lemma color_of_matchFamily (hm : m ≤ n)
    (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (colL : Finset (Fin n) → Fin m)
    (hcolL : ∀ A ∈ L.filter (λ a ↦ 3 ≤ a.card), ∀ B ∈ L.filter (λ a ↦ 3 ≤ a.card),
      A ≠ B → (A ∩ B).Nonempty → colL A ≠ colL B)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ A ∈ L.filter (λ a ↦ 3 ≤ a.card), A ⊆ S (colL A))
    (F : MatchFamily (L.filter (λ a ↦ 3 ≤ a.card)) S)
    (hcov_deg : ∀ v : Fin n,
      m ≤ (∑ B ∈ (L.filter (λ a ↦ 3 ≤ a.card)).filter (λ B ↦ v ∈ B), (B.card - 1)) + cov F v) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let G := {e ∈ L | #e = 2 ∧ ∀ c, e ∉ F.M c}
  have ⟨g, hg, hG⟩ := OptMCVC.VizingCore.vizing_theorem (G := G) (k := n - m) (by grind) λ v ↦ by
    choose! E hE using λ c (h : isMatched F c v) => h
    let U := {e ∈ G | v ∈ e} ∪ (({c | isMatched F c v} : Finset _).image E ∪
        {e ∈ L.filter (3 ≤ #·) | v ∈ e})
    have hU : ∀ e ∈ U, v ∈ e ∧ (#e = 2 ∧ (e ∈ L ∨ ∃ c, e ∈ F.M c) ∨ e ∈ L ∧ 3 ≤ #e) := by
      have := F.card_two
      intro e h
      simp only [mOr, mImg, mFilt, inU, true_and, G, U] at h ⊢
      grind
    have key : ∑ e ∈ U, (#e - 1) ≤ #(Ω.erase v) := by
      rw [← sum_congr rfl λ e h ↦ card_erase_of_mem (hU e h).1, ← card_biUnion]
      · exact monoC λ x ↦ by simp; tauto
      intro a ha b hb h
      have ⟨va, ha⟩ := hU a ha
      have ⟨vb, hb⟩ := hU b hb
      refine disjL.2 λ w x y ↦ ?_
      rw [mErase] at x y
      have q : #{v, w} = 2 := card_pair x.1.symm
      have hp : {v, w} ⊆ a := insert_subset va (subOne.2 x.2)
      have hr : {v, w} ⊆ b := insert_subset vb (subOne.2 y.2)
      have hq (e : Finset (Fin n)) (i : {v, w} ⊆ e) (j : #e = 2) := eq_of_subset_of_card_le i (by omega)
      have hl := monoC (subset_inter hp hr)
      rcases ha with ⟨u, i | ⟨c, i⟩⟩ | i <;> rcases hb with ⟨t, j | ⟨d, j⟩⟩ | j <;> first
        | exact h ((hq a hp u).symm.trans (hq b hr t))
        | exact F.not_sub c a i b (mFilt.2 j) (hq a hp u ▸ hr)
        | exact F.not_sub d b j a (mFilt.2 i) (hq b hr t ▸ hp)
        | have := hlin a (by tauto) b (by tauto) h; omega
    rw [sum_union, sum_union, sum_image, sum_const_nat (m := 1), sum_const_nat (m := 1)] at key
    · have := hcov_deg v
      simp [cov] at *
      have := v.pos
      show #{e ∈ G | v ∈ e} + 1 ≤ _
      omega
    any_goals simp only [mFilt, G]; grind
    · grind [F.card_two]
    · exact λ c h d i e ↦ by_contra λ j ↦ disjL.1 (F.edge_disj c d j)
        (hE c (by simpa using h)).1 (e ▸ (hE d (by simpa using i)).1)
    · refine disjL.2 λ e i j ↦ ?_
      simp at i j
      obtain ⟨c, h, rfl⟩ := i
      have := F.card_two c _ (hE c h).1
      omega
    · refine disjL.2 λ e i j ↦ ?_
      simp [G] at i j
      obtain ⟨c, h, rfl⟩ | j := j
      · exact i.1.2.2 c (hE c h).1
      omega
  have : ∀ e : L, ∃ k : Fin n, (3 ≤ #e.1 ∧ k.1 = colL e) ∨ (∃ c, e.1 ∈ F.M c ∧ k.1 = c) ∨
      ∃ c, g e = some c ∧ k.1 = m + c := by
    intro ⟨e, h⟩
    have := hsize e h
    by_cases i : 3 ≤ #e
    · exact ⟨⟨colL e, by omega⟩, by simp [i]⟩
    by_cases j : ∃ c, e ∈ F.M c
    · have ⟨c, j⟩ := j
      exact ⟨⟨c, by omega⟩, .inr (.inl ⟨c, j, rfl⟩)⟩
    have : e ∈ G := mFilt.2 ⟨h, by omega, by tauto⟩
    rw [← hG] at this
    have ⟨c, k⟩ := Option.isSome_iff_exists.1 (mFilt.1 this).2
    exact ⟨⟨m + c, by omega⟩, .inr (.inr ⟨c, k, rfl⟩)⟩
  choose f hf using this
  refine ⟨f, λ A B h ⟨v, i⟩ e ↦ ?_⟩
  have h : A.1 ≠ B := by grind
  have ⟨i, j⟩ := mBoth.1 i
  replace e := congrArg Fin.val e
  rcases hf A with ⟨p, q⟩ | ⟨c, p, q⟩ | ⟨c, p, q⟩ <;>
    rcases hf B with ⟨r, s⟩ | ⟨d, r, s⟩ | ⟨d, r, s⟩ <;> try omega
  · exact hcolL A (by simp [*]) B (by simp [*]) h ⟨v, by simp [*]⟩ (Fin.ext (by omega))
  · exact disjL.1 (F.avoids d B r) j ((Fin.ext (by omega) : colL A = d) ▸ hS A (by simp [*]) i)
  · exact disjL.1 (F.avoids c A p) i ((Fin.ext (by omega) : colL B = c) ▸ hS B (by simp [*]) j)
  · exact disjL.1 (F.is_match c A p B ((Fin.ext (by omega) : d = c) ▸ r) h) i j
  · exact disjL.1 (hg.2 A B c p ((Fin.ext (by omega) : d = c) ▸ r) h) i j

end MatchFramework

section CircleFactorization

variable {n m : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}

/-- Circle method: for odd `#Y ≥ m`, color `c` pairs `i` with `2c - i` in `Y ≃ ZMod #Y`
and the remaining vertex with the outside vertex `P c`. -/
lemma circleOdd (Y : Finset (Fin n)) (P : Fin m → Fin n) (hB : ∀ B ∈ ℋ, Disjoint Y B)
    (hS : ∀ c, Disjoint Y (S c)) (hP : ∀ c, P c ∉ Y) (hQ : ∀ c, P c ∉ S c) (ho : #Y % 2 = 1)
    (hm : m ≤ #Y) : ∃ F : MatchFamily ℋ S, (∀ c v, isMatched F c v ↔ v ∈ Y ∨ v = P c) ∧
      ∀ c, ∀ e ∈ F.M c, ∃ x ∈ e, x ∈ Y := by
  have : NeZero #Y := ⟨by omega⟩
  obtain ⟨a, hY, hi, hs⟩ : ∃ a : ZMod #Y → Fin n, (∀ i, a i ∈ Y) ∧ (∀ i j, a i = a j → i = j) ∧
      ∀ v ∈ Y, ∃ i, a i = v := by
    let e : ZMod #Y ≃ Y := Fintype.equivOfCardEq (by simp)
    exact ⟨λ i ↦ e i, by simp, by simp [← Subtype.ext_iff], λ v h ↦ ⟨e.symm ⟨v, h⟩, by simp⟩⟩
  have hu (i j : ZMod #Y) : i = j ∨ 2 * i ≠ 2 * j := or_iff_not_imp_right.2 λ h ↦
    ((ZMod.isUnit_iff_coprime 2 _).2 (by simpa [Nat.odd_iff])).mul_left_cancel (not_not.1 h)
  have hc : ∀ c d : Fin m, (c.1 : ZMod #Y) = d.1 → c = d := λ c d h ↦ by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext h
  let g (c : Fin m) (i : ZMod #Y) := if i = c.1 then P c else a (2 * c.1 - i)
  simp only [disjL] at hB hS
  refine ⟨⟨λ c ↦ Ω.image λ i ↦ {a i, g c i}, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [mImg]
    rintro c _ ⟨i, -, rfl⟩
    exact card_pair (by grind [hu i c.1])
  · simp only [mImg]
    rintro c _ ⟨i, -, rfl⟩
    grind
  · simp only [mImg, disjL]
    rintro c _ ⟨i, -, rfl⟩
    grind
  · simp only [mImg, disjL]
    rintro c _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    grind
  · simp only [mImg, disjL]
    rintro c d h _ ⟨i, -, rfl⟩ ⟨j, -, k⟩
    have : a j ∈ ({a i, g c i} : Finset _) := k ▸ by simp
    have : g d j ∈ ({a i, g c i} : Finset _) := k ▸ by simp
    have : g c i ∈ ({a j, g d j} : Finset _) := k ▸ by simp
    clear k
    grind [hu c.1 d.1, hu i c.1, hu j d.1]
  · simp only [isMatched, mImg]
    refine λ c v ↦ ⟨by grind, ?_⟩
    rintro (h | h)
    · obtain ⟨i, rfl⟩ := hs v h
      exact ⟨_, ⟨i, inU _, rfl⟩, by simp⟩
    · exact ⟨_, ⟨c.1, inU _, rfl⟩, by simp [g, h]⟩
  · simp only [mImg]
    grind

/-- Extend a matching family on `V \ Z` to cover all of `Z` when `z ≥ m` is odd or `z ≥ m + 1` is even.
For odd `z ≥ m`, each color `c` pairs its unique uncovered `Z`-vertex with a supplied free vertex `w c ∈ V \ (Z ∪ S c)`. -/
lemma circleZFamily (ℋ : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n)) (Z : Finset (Fin n))
    (hZ_disj_B : ∀ B ∈ ℋ, Disjoint Z B)
    (hZ_disj_S : ∀ c, Disjoint Z (S c))
    (w : Fin m → Fin n)
    (hw_notZ : ∀ c, w c ∉ Z)
    (hw_notS : ∀ c, w c ∉ S c)
    (hbig : (Z.card % 2 = 1 ∧ m ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ m + 1 ≤ Z.card)) :
    ∃ F : MatchFamily ℋ S,
      (∀ v ∈ Z, ∀ c, isMatched F c v) ∧
      (∀ c v, v ∉ Z → isMatched F c v → Z.card % 2 = 1 ∧ v = w c) ∧
      (∀ c, ∀ e ∈ F.M c, ∃ x ∈ e, x ∈ Z) := by
  obtain h | h := hbig
  · have ⟨F, a, b⟩ := circleOdd Z w hZ_disj_B hZ_disj_S hw_notZ hw_notS h.1 h.2
    exact ⟨F, by grind, by grind, b⟩
  have ⟨p, q⟩ := posC.1 (by omega : 0 < #Z)
  have := card_erase_of_mem q
  have ⟨F, a, b⟩ := circleOdd (ℋ := ℋ) (S := S) (Z.erase p) (λ _ ↦ p)
    (λ B h ↦ (hZ_disj_B B h).mono_left (erase_subset ..))
    (λ c ↦ (hZ_disj_S c).mono_left (erase_subset ..)) (by simp)
    (λ c ↦ disjL.1 (hZ_disj_S c) q) (by omega) (by omega)
  exact ⟨F, by grind, by grind, by grind⟩

end CircleFactorization

section ExplicitLists

/-- Build a `MatchFamily` from an explicit `Fin m → List (Fin n × Fin n)`. -/
noncomputable def mfOfPairs {n m : ℕ} (ℋ : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n))
    (L : Fin m → List (Fin n × Fin n))
    (hne : ∀ c, ∀ p ∈ L c, p.1 ≠ p.2)
    (hnotB : ∀ c, ∀ p ∈ L c, ∀ B ∈ ℋ, ¬ (p.1 ∈ B ∧ p.2 ∈ B))
    (hav : ∀ c, ∀ p ∈ L c, p.1 ∉ S c ∧ p.2 ∉ S c)
    (hmatch : ∀ c, ∀ p ∈ L c, ∀ q ∈ L c,
      ({p.1, p.2} : Finset (Fin n)) ≠ {q.1, q.2} → Disjoint ({p.1, p.2} : Finset (Fin n)) {q.1, q.2})
    (hedisj : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ p ∈ L c₁, ∀ q ∈ L c₂,
      ({p.1, p.2} : Finset (Fin n)) ≠ {q.1, q.2}) :
    MatchFamily ℋ S where
  M := λ c ↦ (L c).toFinset.image (λ p ↦ ({p.1, p.2} : Finset (Fin n)))
  card_two := λ c e he ↦ by
    obtain ⟨p, hp, rfl⟩ := mImg.mp he
    exact card_pair (hne c p (mSet.mp hp))
  not_sub := λ c e he B hB hsub ↦ by
    obtain ⟨p, hp, rfl⟩ := mImg.mp he
    exact hnotB c p (mSet.mp hp) B hB ⟨hsub (by simp), hsub (by simp)⟩
  avoids := λ c e he ↦ by
    obtain ⟨p, hp, rfl⟩ := mImg.mp he
    have ⟨h1, h2⟩ := hav c p (mSet.mp hp)
    rw [disjL]; intro x hx
    simp only [mIns, mOne] at hx
    rcases hx with rfl | rfl <;> assumption
  is_match := λ c e₁ h₁ e₂ h₂ hne_e ↦ by
    obtain ⟨p, hp, rfl⟩ := mImg.mp h₁
    obtain ⟨q, hq, rfl⟩ := mImg.mp h₂
    exact hmatch c p (mSet.mp hp) q (mSet.mp hq) hne_e
  edge_disj := λ c₁ c₂ hne_c ↦ by
    rw [disjL]; intro e h₁ h₂
    obtain ⟨p, hp, rfl⟩ := mImg.mp h₁
    have ⟨q, hq, heq⟩ := mImg.mp h₂
    exact hedisj c₁ c₂ hne_c p (mSet.mp hp) q (mSet.mp hq) heq.symm

lemma isMatched_mfOfPairs {n m : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {L : Fin m → List (Fin n × Fin n)}
    (hne hnotB hav hmatch hedisj) (c : Fin m) (v : Fin n) :
    isMatched (mfOfPairs ℋ S L hne hnotB hav hmatch hedisj) c v ↔
      ∃ p ∈ L c, v = p.1 ∨ v = p.2 := by
  unfold isMatched mfOfPairs; dsimp only
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨p, hp, rfl⟩ := mImg.mp he
    simp only [mIns, mOne] at hv
    exact ⟨p, mSet.mp hp, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨{p.1, p.2}, imgMem _ (mSet.mpr hp), ?_⟩
    simp only [mIns, mOne]; exact hv

lemma cov_ge_of_isMatched_one {n m : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily ℋ S} {v : Fin n}
    (c : Fin m) (hc : isMatched F c v) : 1 ≤ cov F v :=
  posC.mpr ⟨c, mFilt.mpr ⟨inU _, hc⟩⟩

lemma cov_ge_of_isMatched_two {n m : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily ℋ S} {v : Fin n}
    (c₁ c₂ : Fin m) (hne : c₁ ≠ c₂) (h1 : isMatched F c₁ v) (h2 : isMatched F c₂ v) :
    2 ≤ cov F v := by
  have hsub : ({c₁, c₂} : Finset (Fin m)) ⊆ Ω.filter (λ c ↦ isMatched F c v) := by
    intro c hc; simp only [mIns, mOne] at hc
    rcases hc with rfl | rfl <;> exact mFilt.mpr ⟨inU _, ‹_›⟩
  calc 2 = ({c₁, c₂} : Finset (Fin m)).card := (card_pair hne).symm
    _ ≤ cov F v := monoC hsub

lemma cov_eq_m_of_forall {n m : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily ℋ S} {v : Fin n}
    (hall : ∀ c : Fin m, isMatched F c v) : cov F v = m := by
  unfold cov
  have : Ω.filter (λ c : Fin m => isMatched F c v) = Ω := by
    ext c; simp [hall c]
  rw [this, card_univ, Fintype.card_fin]

/-- Helper for extracting distinct elements of a Finset by size. -/
lemma exists_two_of_card_ge_two {α : Type*} {s : Finset α} (h : 2 ≤ s.card) :
    ∃ a b : α, a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  have ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < s.card)
  exact ⟨a, b, ha, hb, hab⟩

lemma exists_three_of_card_eq_three {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  have ⟨a, ha⟩ := posC.mp (by omega : 0 < s.card)
  have h2 : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, h]
  have ⟨b, c, hbc, hser⟩ := card_eq_two.mp h2
  have hba : b ≠ a := (mErase.mp (hser ▸ mem_insert_self b {c})).1
  have hca : c ≠ a := (mErase.mp (hser ▸ mem_insert_of_mem (mem_singleton_self c))).1
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_⟩
  rw [← insert_erase ha, hser]

lemma exists_four_of_card_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  have ⟨a, ha⟩ := posC.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, h]
  have ⟨b, c, d, hbc, hbd, hcd, hser⟩ := exists_three_of_card_eq_three h3
  have hba : b ≠ a := (mErase.mp (by rw [hser]; simp : b ∈ s.erase a)).1
  have hca : c ≠ a := (mErase.mp (by rw [hser]; simp : c ∈ s.erase a)).1
  have hda : d ≠ a := (mErase.mp (by rw [hser]; simp : d ∈ s.erase a)).1
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, hser]

lemma pair_ne_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_of_mem (mem_singleton_self d)
    simp only [mIns, mOne] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with h1 | h1 <;> rcases hd with h2 | h2 <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | (subst h1; exact Or.inl ⟨rfl, rfl⟩) | (subst h2; exact Or.inl ⟨rfl, rfl⟩) |
      (subst h1; exact Or.inr ⟨rfl, rfl⟩) | (subst h2; exact Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm a b

lemma ne_of_mem_notMem {α : Type*} (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∉ s) : a ≠ b :=
  λ h ↦ hb (h ▸ ha)

lemma ne_of_notMem_mem {α : Type*} (s : Finset α) {a b : α} (ha : a ∉ s) (hb : b ∈ s) : a ≠ b :=
  λ h ↦ ha (h.symm ▸ hb)

lemma card_sdiff_pair_ge {n : ℕ} {A B : Finset (Fin n)} (hA : 3 ≤ A.card)
    (hAB : (A ∩ B).card ≤ 1) : 2 ≤ (A \ B).card := by
  have h := partC A B
  omega

lemma pair_Z_nonZ_ne_Z_Z {α : Type*} [DecidableEq α] {Z : Finset α}
    {z₁ z₂ z₃ w : α} (hz1 : z₁ ∈ Z) (hz2 : z₂ ∈ Z) (hw : w ∉ Z) :
    ({z₁, z₂} : Finset α) ≠ {z₃, w} := by
  intro h
  have hwmem : w ∈ ({z₁, z₂} : Finset α) := h ▸ by simp
  simp only [mIns, mOne] at hwmem
  rcases hwmem with rfl | rfl <;> exact hw ‹_›

lemma pair_Z_nonZ_eq_iff {α : Type*} [DecidableEq α] {Z : Finset α}
    {z₁ z₂ w₁ w₂ : α} (hz1 : z₁ ∈ Z) (hz2 : z₂ ∈ Z) (hw1 : w₁ ∉ Z) (hw2 : w₂ ∉ Z) :
    ({z₁, w₁} : Finset α) = {z₂, w₂} ↔ z₁ = z₂ ∧ w₁ = w₂ := by
  rw [pair_ne_iff]
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact h
    · exact (hw2 (h1 ▸ hz1)).elim
  · exact Or.inl

lemma pair_disj_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset α) {c, d} := by
  rw [disjL]; intro x hx1 hx2
  simp only [mIns, mOne] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl

/-- Boolean checker verifying all 5 `MatchFamily` axioms on an indexed pair table `T : Fin m → List (Fin K × Fin K)`. -/
def checkIdxTable {m K : ℕ} (neRel goodEdge : Fin K → Fin K → Bool) (avoidsRel : Fin m → Fin K → Bool)
    (T : Fin m → List (Fin K × Fin K)) : Bool :=
  (fins m).all (λ c ↦
    (T c).all (λ p ↦ neRel p.1 p.2 && goodEdge p.1 p.2 && avoidsRel c p.1 && avoidsRel c p.2) &&
    (T c).all (λ p ↦ (T c).all (λ q ↦
      (p == q) || (neRel p.1 q.1 && neRel p.1 q.2 && neRel p.2 q.1 && neRel p.2 q.2)))) &&
  (fins m).all (λ c₁ ↦ (fins m).all (λ c₂ ↦
    (c₁ == c₂) || (T c₁).all (λ p ↦ (T c₂).all (λ q ↦
      (neRel p.1 q.1 || neRel p.2 q.2) && (neRel p.1 q.2 || neRel p.2 q.1)))))

/-- Build a `MatchFamily` from an indexed pair table `T : Fin m → List (Fin K × Fin K)` whose
validity is discharged in one step by `decide` on `checkIdxTable`. -/
noncomputable def mfOfIdx {n m K : ℕ} (ℋ : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n))
    (v : Fin K → Fin n)
    (neRel : Fin K → Fin K → Bool) (hneRel : ∀ a b, neRel a b = true → v a ≠ v b)
    (goodEdge : Fin K → Fin K → Bool) (hgoodEdge : ∀ a b, goodEdge a b = true → ∀ X ∈ ℋ, ¬ (v a ∈ X ∧ v b ∈ X))
    (avoidsRel : Fin m → Fin K → Bool) (havoidsRel : ∀ c a, avoidsRel c a = true → v a ∉ S c)
    (T : Fin m → List (Fin K × Fin K))
    (hcheck : checkIdxTable neRel goodEdge avoidsRel T = true) :
    MatchFamily ℋ S :=
  mfOfPairs ℋ S (λ c ↦ (T c).map (λ p ↦ (v p.1, v p.2)))
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (allT.mp h1 c (memFins c))
      have hp1 := allT.mp ((andT _ _).mp hc).1 p hp
      simp only [andT] at hp1
      exact hneRel p.1 p.2 hp1.1.1.1)
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r hr X hX
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (allT.mp h1 c (memFins c))
      have hp1 := allT.mp ((andT _ _).mp hc).1 p hp
      simp only [andT] at hp1
      exact hgoodEdge p.1 p.2 hp1.1.1.2 X hX)
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (allT.mp h1 c (memFins c))
      have hp1 := allT.mp ((andT _ _).mp hc).1 p hp
      simp only [andT] at hp1
      exact ⟨havoidsRel c p.1 hp1.1.2, havoidsRel c p.2 hp1.2⟩)
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r₁ hr₁ r₂ hr₂ hne
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr₂
      have hpq : p ≠ q := λ h ↦ hne (by subst h; rfl)
      have hc := (allT.mp h1 c (memFins c))
      have hpqB := allT.mp (allT.mp ((andT _ _).mp hc).2 p hp) q hq
      have hfalse : (p == q) = false := beq_false_of_ne hpq
      simp only [hfalse, falseOr, andT] at hpqB
      exact pair_disj_of_ne (hneRel _ _ hpqB.1.1.1) (hneRel _ _ hpqB.1.1.2)
        (hneRel _ _ hpqB.1.2) (hneRel _ _ hpqB.2))
    (by
      have h2 := (andT _ _).mp hcheck |>.2
      intro c₁ c₂ hne r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr₂
      have hc := allT.mp (allT.mp h2 c₁ (memFins c₁)) c₂ (memFins c₂)
      have hfalse : (c₁ == c₂) = false := beq_false_of_ne hne
      simp only [hfalse, falseOr] at hc
      have hpqB := allT.mp (allT.mp hc p hp) q hq
      simp only [andT, orT] at hpqB
      rw [pair_ne_iff] at heq
      rcases heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rcases hpqB.1 with ha | hb
        · exact hneRel _ _ ha h1
        · exact hneRel _ _ hb h2'
      · rcases hpqB.2 with ha | hb
        · exact hneRel _ _ ha h1
        · exact hneRel _ _ hb h2')

lemma isMatched_mfOfIdx_iff {n m K : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {v : Fin K → Fin n}
    {neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck} (c : Fin m) (x : Fin n) :
    isMatched (mfOfIdx ℋ S v neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck) c x ↔
      ∃ p ∈ T c, x = v p.1 ∨ x = v p.2 := by
  dsimp only [mfOfIdx]; rw [isMatched_mfOfPairs]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨p, hp, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨(v p.1, v p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩

lemma isMatched_mfOfIdx_of_any {n m K : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {v : Fin K → Fin n}
    {neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck} (c : Fin m) (a : Fin K)
    (h : (T c).any (λ p ↦ (p.1 == a) || (p.2 == a)) = true) :
    isMatched (mfOfIdx ℋ S v neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck) c (v a) := by
  rw [isMatched_mfOfIdx_iff]
  have ⟨p, hp, hpa⟩ := anyT.mp h
  simp only [orT, beq_iff_eq] at hpa
  refine ⟨p, hp, ?_⟩
  rcases hpa with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma mfOfIdx_hit_subset {n m K : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {v : Fin K → Fin n}
    {neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck}
    (W : Finset (Fin n)) (inW : Fin K → Bool) (hinW : ∀ a, inW a = true → v a ∈ W)
    (hall : (fins m).all (λ c ↦ (T c).all (λ p ↦ inW p.1 || inW p.2)) = true) :
    ∀ c, ∀ e ∈ (mfOfIdx ℋ S v neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck).M c,
      ∃ x ∈ e, x ∈ W := by
  intro c e he
  dsimp only [mfOfIdx, mfOfPairs] at he
  obtain ⟨r, hr, rfl⟩ := mImg.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mSet.mp hr)
  have h1 := allT.mp (allT.mp hall c (memFins c)) p hp
  rcases (orT _ _).mp h1 with h | h
  · exact ⟨v p.1, by simp, hinW p.1 h⟩
  · exact ⟨v p.2, by simp, hinW p.2 h⟩

/-- Helper: given four blocks `B : Fin 4 → Finset (Fin n)` with `ℋ = Ω.image B` and `B` injective,
the sum `∑ X ∈ ℋ.filter (v ∈ ·), (X.card - 1)` equals `∑ i : Fin 4, if v ∈ B i then (B i).card - 1 else 0`. -/
lemma sum_deg_four {n : ℕ} (B : Fin 4 → Finset (Fin n)) (injB : Inj B) (v : Fin n) :
    ∑ X ∈ ((Ω : Finset (Fin 4)).image B).filter (λ X ↦ v ∈ X), (X.card - 1) =
      ∑ i : Fin 4, if v ∈ B i then (B i).card - 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_image (λ i _ j _ h ↦ injB h)]

end ExplicitLists

/-- Match every vertex of `U` into free vertices of `P` in color `c`, preserving all other colors
and leaving a precise count of remaining free vertices in `P`. -/
lemma matchInto {n m : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily ℋ S) (c : Fin m) (U P : Finset (Fin n))
    (hUP : Disjoint U P)
    (hnotB : ∀ u ∈ U, ∀ v ∈ P, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c)
    (hPS : ∀ v ∈ P, v ∉ S c)
    (hUF : ∀ u ∈ U, ¬ isMatched F c u)
    (hnew : ∀ u ∈ U, ∀ v ∈ P, ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c')
    (hcard : U.card ≤ (P.filter (λ v ↦ ¬ isMatched F c v)).card) :
    ∃ F' : MatchFamily ℋ S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ u ∈ U, isMatched F' c u) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ P) ∧
      (∀ c' e, e ∈ F'.M c' → e ∈ F.M c' ∨ (c' = c ∧ ∃ u ∈ U, ∃ v ∈ P, e = {u, v})) ∧
      (P.filter (λ v ↦ ¬ isMatched F' c v)).card + U.card =
        (P.filter (λ v ↦ ¬ isMatched F c v)).card := by
  induction U using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨F, λ _ _ h ↦ h, by simp, λ _ _ _ ↦ Iff.rfl, λ _ h ↦ Or.inl h,
      λ _ _ h ↦ Or.inl h, by simp⟩
  | @insert a U ha ih =>
    have haU := mem_insert_self a U
    rw [insC ha] at hcard ⊢
    have ⟨b, hb⟩ := posC.mp (by omega : 0 < (P.filter (λ v ↦ ¬ isMatched F c v)).card)
    have ⟨hbP, hbF⟩ := mFilt.mp hb
    rw [disjL] at hUP
    let F1 := addEdge F c a b (by grind) (hnotB a haU b hbP) (hUS a haU) (hPS b hbP) (hUF a haU) hbF (hnew a haU b hbP)
    have hI c' x : isMatched F1 c' x ↔ _ := isMatched_addEdge_iff ..
    have hM c' e : e ∈ F1.M c' ↔ e ∈ F.M c' ∨ c' = c ∧ e = {a, b} := by grind [addEdge]
    have hPfilt : P.filter (λ v ↦ ¬ isMatched F1 c v) = (P.filter (λ v ↦ ¬ isMatched F c v)).erase b := by
      grind
    have hr := card_erase_of_mem hb
    rw [← hPfilt] at hr
    have ⟨F', h1, h2, h3, h4, h5, h6⟩ := ih F1 (disjL.2 (by grind)) (by grind) (by grind) (by grind)
      (λ u hu v hv c' h ↦ by
        have : u ∈ ({u, v} : Finset _) := by simp
        grind) (by omega)
    refine ⟨F', by grind, by grind, by grind, by grind, λ c' e he ↦ ?_, by omega⟩
    have := h5 c' e he
    grind

/-- Match `U` into `P₁` first, then `P₂` in color `c`. If any vertex of `P₁` remains unmatched
in color `c`, then `P₂` was completely untouched! -/
lemma matchIntoTwo {n m : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily ℋ S) (c : Fin m) (U P₁ P₂ : Finset (Fin n))
    (hUP1 : Disjoint U P₁) (hUP2 : Disjoint U P₂) (hP12 : Disjoint P₁ P₂)
    (hnotB1 : ∀ u ∈ U, ∀ v ∈ P₁, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hnotB2 : ∀ u ∈ U, ∀ v ∈ P₂, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c) (hP1S : ∀ v ∈ P₁, v ∉ S c) (hP2S : ∀ v ∈ P₂, v ∉ S c)
    (hUF : ∀ u ∈ U, ¬ isMatched F c u)
    (hnew1 : ∀ u ∈ U, ∀ v ∈ P₁, ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c')
    (hnew2 : ∀ u ∈ U, ∀ v ∈ P₂, ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c')
    (hcard : U.card ≤ (P₁.filter (λ v ↦ ¬ isMatched F c v)).card +
                      (P₂.filter (λ v ↦ ¬ isMatched F c v)).card) :
    ∃ F' : MatchFamily ℋ S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ u ∈ U, isMatched F' c u) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ P₁ ∨ v ∈ P₂) ∧
      (∀ c' e, e ∈ F'.M c' → e ∈ F.M c' ∨ (c' = c ∧ ∃ u ∈ U, ∃ v ∈ P₁ ∪ P₂, e = {u, v})) ∧
      ((∃ v ∈ P₁, ¬ isMatched F' c v) → ∀ w ∈ P₂, isMatched F' c w ↔ isMatched F c w) ∧
      ((∀ v ∈ P₁, ¬ isMatched F' c v) → P₁.Nonempty → U = ∅) := by
  let k := min U.card (P₁.filter (λ v ↦ ¬ isMatched F c v)).card
  have ⟨U₁, hU₁sub, hU₁card⟩ := exists_subset_card_eq (Nat.min_le_left U.card (P₁.filter (λ v ↦ ¬ isMatched F c v)).card)
  let U₂ := U \ U₁
  have hU₂sub : U₂ ⊆ U := sdiff_subset
  have hU₁₂disj : Disjoint U₁ U₂ := disjoint_sdiff_self_right
  have hUcard : U₁.card + U₂.card = U.card := by
    rw [add_comm]; exact diffC hU₁sub
  have ⟨F₁, h1mono, h1cov, h1other, h1only, h1edges, h1rem⟩ := matchInto F c U₁ P₁
    (disjoint_of_subset_left hU₁sub hUP1)
    (λ u hu ↦ hnotB1 u (hU₁sub hu))
    (λ u hu ↦ hUS u (hU₁sub hu)) hP1S
    (λ u hu ↦ hUF u (hU₁sub hu))
    (λ u hu ↦ hnew1 u (hU₁sub hu))
    (by rw [hU₁card]; exact Nat.min_le_right _ _)
  have hP2_same : ∀ v ∈ P₂, isMatched F₁ c v ↔ isMatched F c v := by
    intro v hv
    constructor
    · intro hm
      rcases h1only v hm with h | hU1 | hP1
      · exact h
      · exact (disjL.mp hUP2 (hU₁sub hU1) hv).elim
      · exact (disjL.mp hP12 hP1 hv).elim
    · exact h1mono c v
  have hP2_filt : P₂.filter (λ v ↦ ¬ isMatched F₁ c v) = P₂.filter (λ v ↦ ¬ isMatched F c v) := by
    ext v; simp only [mFilt]
    exact ⟨λ ⟨hv, h⟩ ↦ ⟨hv, λ hm ↦ h ((hP2_same v hv).mpr hm)⟩,
           λ ⟨hv, h⟩ ↦ ⟨hv, λ hm ↦ h ((hP2_same v hv).mp hm)⟩⟩
  have hU2_card : U₂.card ≤ (P₂.filter (λ v ↦ ¬ isMatched F₁ c v)).card := by
    rw [hP2_filt]
    omega
  have ⟨F₂, h2mono, h2cov, h2other, h2only, h2edges, _⟩ := matchInto F₁ c U₂ P₂
    (disjoint_of_subset_left hU₂sub hUP2)
    (λ u hu ↦ hnotB2 u (hU₂sub hu))
    (λ u hu ↦ hUS u (hU₂sub hu)) hP2S
    (λ u hu hm ↦ by
      rcases h1only u hm with hF | hU1 | hP1
      · exact hUF u (hU₂sub hu) hF
      · exact disjL.mp hU₁₂disj hU1 hu
      · exact disjL.mp hUP1 (hU₂sub hu) hP1)
    (λ u hu v hv c' hmem ↦ by
      rcases h1edges c' _ hmem with hF | ⟨_, u', hu', v', hv', heq⟩
      · exact hnew2 u (hU₂sub hu) v hv c' hF
      · rw [pair_ne_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact disjL.mp hU₁₂disj hu' hu
        · exact disjL.mp hUP1 (hU₂sub hu) hv')
    hU2_card
  have hP1_same : ∀ v ∈ P₁, isMatched F₂ c v ↔ isMatched F₁ c v := by
    intro v hv
    constructor
    · intro hm
      rcases h2only v hm with h | hU2 | hP2
      · exact h
      · exact (disjL.mp hUP1 (hU₂sub hU2) hv).elim
      · exact (disjL.mp hP12 hv hP2).elim
    · exact h2mono c v
  refine ⟨F₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' v hm; exact h2mono c' v (h1mono c' v hm)
  · intro u hu
    by_cases hu1 : u ∈ U₁
    · exact h2mono c u (h1cov u hu1)
    · exact h2cov u (mDiff.mpr ⟨hu, hu1⟩)
  · intro c' v hc'; rw [h2other c' v hc', h1other c' v hc']
  · intro v hv
    rcases h2only v hv with h1 | hU2 | hP2
    · rcases h1only v h1 with hF | hU1 | hP1
      · exact Or.inl hF
      · exact Or.inr (Or.inl (hU₁sub hU1))
      · exact Or.inr (Or.inr (Or.inl hP1))
    · exact Or.inr (Or.inl (hU₂sub hU2))
    · exact Or.inr (Or.inr (Or.inr hP2))
  · intro c' e he
    rcases h2edges c' e he with h1 | ⟨rfl, u, hu, v, hv, rfl⟩
    · rcases h1edges c' e h1 with hF | ⟨rfl, u, hu, v, hv, rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨rfl, u, hU₁sub hu, v, inL _ hv, rfl⟩
    · exact Or.inr ⟨rfl, u, hU₂sub hu, v, inR _ hv, rfl⟩
  · rintro ⟨v, hvP1, hvfree⟩ w hwP2
    have hvfree1 : ¬ isMatched F₁ c v := λ hm ↦ hvfree (h2mono c v hm)
    have hpos : 0 < (P₁.filter (λ x ↦ ¬ isMatched F₁ c x)).card :=
      posC.mpr ⟨v, mFilt.mpr ⟨hvP1, hvfree1⟩⟩
    have hU2_empty : U₂ = ∅ := by
      have : U₁.card = U.card := by omega
      exact card_eq_zero.mp (by omega)
    constructor
    · intro hm
      rcases h2only w hm with h1 | hU2 | hP2
      · exact (hP2_same w hwP2).mp h1
      · rw [hU2_empty] at hU2; exact (outZero w hU2).elim
      · -- Wait: `h2only` can give `w ∈ P₂`, so inspect edges of `F₂` directly!
        have ⟨e, he, hwe⟩ := hm
        rcases h2edges c e he with h1 | ⟨_, u, hu, _, _, _⟩
        · exact (hP2_same w hwP2).mp ⟨e, h1, hwe⟩
        · rw [hU2_empty] at hu; exact (outZero u hu).elim
    · exact λ hm ↦ h2mono c w (h1mono c w hm)
  · intro hall hP1ne
    have hfilt_eq : P₁.filter (λ v ↦ ¬ isMatched F₁ c v) = P₁.filter (λ v ↦ ¬ isMatched F c v) := by
      ext v; simp only [mFilt]
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv, λ hm ↦ h (h1mono c v hm)⟩
      · rintro ⟨hv, _⟩; exact ⟨hv, λ hm ↦ hall v hv (h2mono c v hm)⟩
    have hU1_zero : U₁.card = 0 := by rw [hfilt_eq] at h1rem; omega
    have ⟨v0, hv0⟩ := hP1ne
    have hv0F : ¬ isMatched F c v0 := λ hm ↦ hall v0 hv0 (h2mono c v0 (h1mono c v0 hm))
    have hP1pos : 0 < (P₁.filter (λ v ↦ ¬ isMatched F c v)).card :=
      posC.mpr ⟨v0, mFilt.mpr ⟨hv0, hv0F⟩⟩
    exact card_eq_zero.mp (by omega)

/-- Helper: cardinality of `A \ (B ∪ C)` is at least `|A| - |A ∩ B| - |A ∩ C|`. -/
lemma card_sdiff_union_ge {α : Type*} [DecidableEq α] (A B C : Finset α) :
    A.card ≤ (A \ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card := by
  have h1 := partC A (B ∪ C)
  have h2 : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := interOr A B C
  have h3 := card_union_le (A ∩ B) (A ∩ C)
  rw [h2] at h1; omega

/-- Helper: cardinality of `A \ (B ∪ C ∪ D)` is at least `|A| - |A ∩ B| - |A ∩ C| - |A ∩ D|`. -/
lemma card_sdiff_union3_ge {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    A.card ≤ (A \ (B ∪ C ∪ D)).card + (A ∩ B).card + (A ∩ C).card + (A ∩ D).card := by
  have h1 := partC A (B ∪ C ∪ D)
  have h2 : A ∩ (B ∪ C ∪ D) = (A ∩ B) ∪ (A ∩ C) ∪ (A ∩ D) := by
    rw [interOr, interOr]
  have h3 := card_union_le ((A ∩ B) ∪ (A ∩ C)) (A ∩ D)
  have h4 := card_union_le (A ∩ B) (A ∩ C)
  rw [h2] at h1; omega


section PatternEngine

lemma exists_five_of_card_eq_five {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 5) :
    ∃ a b c d e : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      s = {a, b, c, d, e} := by
  have ⟨a, ha⟩ := posC.mp (by omega : 0 < s.card)
  have h4 : (s.erase a).card = 4 := by rw [card_erase_of_mem ha, h]
  have ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, hser⟩ := exists_four_of_card_eq_four h4
  have hba : b ≠ a := (mErase.mp (by rw [hser]; simp : b ∈ s.erase a)).1
  have hca : c ≠ a := (mErase.mp (by rw [hser]; simp : c ∈ s.erase a)).1
  have hda : d ≠ a := (mErase.mp (by rw [hser]; simp : d ∈ s.erase a)).1
  have hea : e ≠ a := (mErase.mp (by rw [hser]; simp : e ∈ s.erase a)).1
  refine ⟨a, b, c, d, e, hba.symm, hca.symm, hda.symm, hea.symm, hbc, hbd, hbe, hcd, hce, hde, ?_⟩
  rw [← insert_erase ha, hser]

lemma sum_deg_five {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B) (v : Fin n) :
    ∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1) =
      ∑ i : Fin 5, if v ∈ B i then (B i).card - 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_image (λ i _ j _ h ↦ injB h)]

lemma sum_deg_five_ge_two_blocks {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i, 3 ≤ (B i).card) (v : Fin n) (i j : Fin 5) (hij : i ≠ j)
    (hi : v ∈ B i) (hj : v ∈ B j) :
    4 ≤ ∑ k : Fin 5, if v ∈ B k then (B k).card - 1 else 0 := by
  have hsub : ({i, j} : Finset (Fin 5)) ⊆ Ω := subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := λ k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0) hsub (λ _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hij, if_pos hi, if_pos hj] at hle
  have := hB3 i; have := hB3 j; omega

lemma sum_deg_five_ge_one_block {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (v : Fin n) (i : Fin 5) (hi : v ∈ B i) :
    (B i).card - 1 ≤ ∑ k : Fin 5, if v ∈ B k then (B k).card - 1 else 0 := by
  have hle := Finset.single_le_sum (f := λ k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0)
    (λ _ _ ↦ Nat.zero_le _) (inU i)
  simpa [hi] using hle

lemma sum_deg_five_ge_three_blocks {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i, 3 ≤ (B i).card) (v : Fin n) (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : v ∈ B i) (hj : v ∈ B j) (hk : v ∈ B k) :
    6 ≤ ∑ r : Fin 5, if v ∈ B r then (B r).card - 1 else 0 := by
  have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ Ω := subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := λ k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0) hsub (λ _ _ _ ↦ Nat.zero_le _)
  have hi_not : i ∉ ({j, k} : Finset (Fin 5)) := by simp [hij, hik]
  rw [Finset.sum_insert hi_not, Finset.sum_pair hjk, if_pos hi, if_pos hj, if_pos hk] at hle
  have := hB3 i; have := hB3 j; have := hB3 k; omega

lemma sum_deg_five_ge_two_blocks_exact {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (v : Fin n) (i j : Fin 5) (hij : i ≠ j) (hi : v ∈ B i) (hj : v ∈ B j) :
    ((B i).card - 1) + ((B j).card - 1) ≤ ∑ k : Fin 5, if v ∈ B k then (B k).card - 1 else 0 := by
  have hsub : ({i, j} : Finset (Fin 5)) ⊆ Ω := subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := λ k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0) hsub (λ _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hij, if_pos hi, if_pos hj] at hle
  exact hle

lemma checkIdxTable_sublist_guard {m K : ℕ}
    {neRel goodEdge : Fin K → Fin K → Bool} {avoidsRel : Fin m → Fin K → Bool}
    {valid : Fin K → Bool}
    {T T' : Fin m → List (Fin K × Fin K)}
    (hsub : ∀ c, ∀ p ∈ T' c, p ∈ T c)
    (hval : ∀ c, ∀ p ∈ T' c, valid p.1 = true ∧ valid p.2 = true)
    (hchk : checkIdxTable neRel goodEdge avoidsRel T = true) :
    checkIdxTable
      (λ a b ↦ valid a && valid b && neRel a b)
      (λ a b ↦ valid a && valid b && goodEdge a b)
      (λ c a ↦ valid a && avoidsRel c a) T' = true := by
  unfold checkIdxTable at hchk ⊢
  simp only [andT, allT] at hchk ⊢
  refine ⟨λ c hc ↦ ?_, λ c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  · have h1 := hchk.1 c hc
    refine ⟨λ p hp ↦ ?_, λ p hp q hq ↦ ?_⟩
    · have hv := hval c p hp
      have hp1 := h1.1 p (hsub c p hp)
      exact ⟨⟨⟨⟨⟨hv.1, hv.2⟩, hp1.1.1.1⟩, ⟨⟨hv.1, hv.2⟩, hp1.1.1.2⟩⟩, ⟨hv.1, hp1.1.2⟩⟩, ⟨hv.2, hp1.2⟩⟩
    · cases hpq : (p == q)
      · have hv1 := hval c p hp; have hv2 := hval c q hq
        have h2 := h1.2 p (hsub c p hp) q (hsub c q hq)
        simp only [hpq, falseOr, andT] at h2 ⊢
        exact ⟨⟨⟨⟨⟨hv1.1, hv2.1⟩, h2.1.1.1⟩, ⟨⟨hv1.1, hv2.2⟩, h2.1.1.2⟩⟩,
                ⟨⟨hv1.2, hv2.1⟩, h2.1.2⟩⟩, ⟨⟨hv1.2, hv2.2⟩, h2.2⟩⟩
      · simp [hpq]
  · cases heq : (c₁ == c₂)
    · have h2 := hchk.2 c₁ hc₁ c₂ hc₂
      simp only [heq, falseOr, allT] at h2 ⊢
      intro p hp q hq
      have hv1 := hval c₁ p hp; have hv2 := hval c₂ q hq
      have hpq := h2 p (hsub c₁ p hp) q (hsub c₂ q hq)
      simp only [andT, orT] at hpq ⊢
      refine ⟨?_, ?_⟩
      · rcases hpq.1 with h | h
        · exact Or.inl ⟨⟨hv1.1, hv2.1⟩, h⟩
        · exact Or.inr ⟨⟨hv1.2, hv2.2⟩, h⟩
      · rcases hpq.2 with h | h
        · exact Or.inl ⟨⟨hv1.1, hv2.2⟩, h⟩
        · exact Or.inr ⟨⟨hv1.2, hv2.1⟩, h⟩
    · simp [heq]

lemma cov_ge_of_countP {n m : ℕ} {ℋ : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily ℋ S} {v : Fin n}
    (pred : Fin m → Bool) (hpred : ∀ c, pred c = true → isMatched F c v) :
    (fins m).countP pred ≤ cov F v := by
  unfold cov
  have hsub : (Ω.filter (λ c : Fin m => pred c = true)) ⊆ Ω.filter (λ c ↦ isMatched F c v) := by
    intro c hc
    simp only [mFilt, inU, true_and] at hc ⊢
    exact hpred c hc
  calc (fins m).countP pred
      = ((fins m).filter pred).length := by rw [List.countP_eq_length_filter]
    _ = ((fins m).filter pred).toFinset.card := by
        rw [List.toFinset_card_of_nodup ((List.nodup_finRange m).filter pred)]
    _ = (Ω.filter (λ c : Fin m => pred c = true)).card := by
        congr 1; ext c; simp [List.mem_filter]
    _ ≤ (Ω.filter (λ c ↦ isMatched F c v)).card := monoC hsub

lemma exists_enum_le_five {α : Type*} [DecidableEq α] (s : Finset α) (d : α) (hs : s.card ≤ 5) :
    ∃ zs : Fin 5 → α,
      (∀ r : Fin 5, r.1 < s.card → zs r ∈ s) ∧
      (∀ r t : Fin 5, r.1 < s.card → t.1 < s.card → r ≠ t → zs r ≠ zs t) ∧
      (∀ x ∈ s, ∃ r : Fin 5, r.1 < s.card ∧ x = zs r) := by
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · refine ⟨λ _ ↦ d, λ r hr ↦ by omega, λ r _ hr ↦ by omega, λ x hx ↦ ?_⟩
    rw [card_eq_zero.mp h0] at hx; exact (outZero x hx).elim
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    refine ⟨![a, d, d, d, d], λ r hr ↦ ?_, λ r t hr ht hne ↦ ?_, λ x hx ↦ ?_⟩
    · fin_cases r <;> simp_all
    · fin_cases r <;> fin_cases t <;> simp_all
    · exact ⟨0, by simp, mOne.mp hx⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    refine ⟨![a, b, d, d, d], λ r hr ↦ ?_, λ r t hr ht hne ↦ ?_, λ x hx ↦ ?_⟩
    · fin_cases r <;> simp_all
    · fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mIns, mOne] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [hab], rfl⟩
      · exact ⟨1, by simp [hab], rfl⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := exists_three_of_card_eq_three h3
    have hcard : ({a, b, c} : Finset α).card = 3 := h3
    refine ⟨![a, b, c, d, d], λ r hr ↦ ?_, λ r t hr ht hne ↦ ?_, λ x hx ↦ ?_⟩
    · rw [hcard] at hr; fin_cases r <;> simp_all
    · rw [hcard] at hr ht; fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mIns, mOne] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  · obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := exists_four_of_card_eq_four h4
    have hcard : ({a, b, c, e} : Finset α).card = 4 := h4
    refine ⟨![a, b, c, e, d], λ r hr ↦ ?_, λ r t hr ht hne ↦ ?_, λ x hx ↦ ?_⟩
    · rw [hcard] at hr; fin_cases r <;> simp_all
    · rw [hcard] at hr ht; fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mIns, mOne] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
  · obtain ⟨a, b, c, e, f, hab, hac, hae, haf, hbc, hbe, hbf, hce, hcf, hef, rfl⟩ := exists_five_of_card_eq_five h5
    have hcard : ({a, b, c, e, f} : Finset α).card = 5 := h5
    refine ⟨![a, b, c, e, f], λ r hr ↦ ?_, λ r t hr ht hne ↦ ?_, λ x hx ↦ ?_⟩
    · rw [hcard] at hr; fin_cases r <;> simp_all
    · rw [hcard] at hr ht; fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mIns, mOne] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩

lemma countP_fin5_eq_one_iff (p : Fin 5 → Bool) (i : Fin 5) (hi : p i = true) :
    ((fins 5).countP p = 1) ↔ (∀ j : Fin 5, j ≠ i → p j = false) := by
  have hcard : (fins 5).countP p = (Ω.filter (λ j : Fin 5 => p j = true)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter p)]
    congr 1; ext j; simp [List.mem_filter]
  rw [hcard]
  have him : i ∈ Ω.filter (λ j : Fin 5 => p j = true) := by simp [hi]
  constructor
  · intro h1 j hji
    have ⟨k, hk⟩ := card_eq_one.mp h1
    have hik : i = k := mOne.mp (hk ▸ him)
    by_contra hne
    have hjt : p j = true := by cases h : p j <;> simp_all
    have hjk : j = k := mOne.mp (hk ▸ mFilt.mpr ⟨inU j, hjt⟩)
    exact hji (hjk.trans hik.symm)
  · intro hall
    have heq : Ω.filter (λ j : Fin 5 => p j = true) = {i} := by
      ext j; simp only [mFilt, inU, true_and, mOne]
      constructor
      · intro hj; by_contra hji; rw [hall j hji] at hj; cases hj
      · rintro rfl; exact hi
    rw [heq, oneC]

lemma countP_fin5_pos_iff (p : Fin 5 → Bool) :
    1 ≤ (fins 5).countP p ↔ ∃ i : Fin 5, p i = true := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, List.countP_eq_zero]
  constructor
  · intro h; by_contra hall; push Not at hall
    exact h (λ i _ ↦ hall i)
  · rintro ⟨i, hi⟩ hall; have := hall i (memFins i); simp [hi] at this

lemma countP_fin5_eq_two_of_only {p : Fin 5 → Bool} {i j : Fin 5} (hij : i ≠ j)
    (hi : p i = true) (hj : p j = true) (hother : ∀ k : Fin 5, k ≠ i → k ≠ j → p k = false) :
    (fins 5).countP p = 2 := by
  have hcard : (fins 5).countP p = (Ω.filter (λ k : Fin 5 => p k = true)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter p)]
    congr 1; ext k; simp [List.mem_filter]
  rw [hcard]
  have heq : Ω.filter (λ k : Fin 5 => p k = true) = {i, j} := by
    ext k; simp only [mFilt, inU, true_and, mIns, mOne]
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · by_cases hkj : k = j
        · exact Or.inr hkj
        · rw [hother k hki hkj] at hk; cases hk
    · rintro (rfl | rfl) <;> assumption
  rw [heq, card_pair hij]

/- ### Generic `m = 4` Pattern Solver (for all 23 `chi4` patterns + `K23e_subB`) -/

def m4Mask (C : ℕ) (μ : Fin C → Fin 5 → Bool) (a : Fin (C + 10)) (i : Fin 5) : Bool :=
  if h : a.1 < C then μ ⟨a.1, h⟩ i
  else if a.1 < C + 5 then false
  else a.1 - (C + 5) == i.1

def m4Ne (C : ℕ) (caseBU : Fin 5 → Option (Fin C)) (a b : Fin (C + 10)) : Bool :=
  (a != b) &&
  (fins 5).all (λ i ↦
    match caseBU i with
    | none => true
    | some u => !((a.1 == u.1 && b.1 == C + 5 + i.1) || (b.1 == u.1 && a.1 == C + 5 + i.1)))

def m4Good (C : ℕ) (μ : Fin C → Fin 5 → Bool) (a b : Fin (C + 10)) : Bool :=
  (fins 5).all (λ i ↦ !(m4Mask C μ a i && m4Mask C μ b i))

def m4Avoids (C : ℕ) (μ : Fin C → Fin 5 → Bool) (c : Fin 4) (a : Fin (C + 10)) : Bool :=
  match c.1 with
  | 0 => !(m4Mask C μ a 0 || m4Mask C μ a 1)
  | 1 => !(m4Mask C μ a 2)
  | 2 => !(m4Mask C μ a 3)
  | _ => !(m4Mask C μ a 4)

def m4IsCoreIdx (C : ℕ) (caseBU : Fin 5 → Option (Fin C)) (a : Fin (C + 10)) : Bool :=
  if _h : a.1 < C + 5 then true
  else
    let i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
    (caseBU i).isSome

def m4CoreList (C : ℕ) (caseBU : Fin 5 → Option (Fin C))
    (L : List (Fin (C + 10) × Fin (C + 10))) : List (Fin (C + 10) × Fin (C + 10)) :=
  L.filter (λ p ↦ m4IsCoreIdx C caseBU p.1 && m4IsCoreIdx C caseBU p.2)

def m4InList (C : ℕ) (L : List (Fin (C + 10) × Fin (C + 10))) (a : Fin (C + 10)) : Bool :=
  L.any (λ p ↦ p.1 == a || p.2 == a)

def m4CheckTable (C : ℕ) (μ : Fin C → Fin 5 → Bool) (caseBU : Fin 5 → Option (Fin C))
    (z : Fin 6) (T : Fin 4 → List (Fin (C + 10) × Fin (C + 10))) : Bool :=
  let coreSize (i : Fin 5) : ℕ := (fins C).countP (λ a ↦ μ a i)
  let degCore (a : Fin C) : ℕ := (fins 5).countP (λ i ↦ μ a i)
  let Tc (c : Fin 4) := m4CoreList C caseBU (T c)
  let okCheck := checkIdxTable (m4Ne C caseBU) (m4Good C μ) (m4Avoids C μ) T
  let okZRange := (fins 4).all (λ c ↦ (T c).all (λ p ↦
    (!(C ≤ p.1.1 && p.1.1 < C + 5) || p.1.1 < C + z.1) &&
    (!(C ≤ p.2.1 && p.2.1 < C + 5) || p.2.1 < C + z.1)))
  let okZCov := (fins 5).all (λ r ↦ !(r.1 < z.1) ||
    (fins 4).all (λ c ↦ m4InList C (Tc c) ⟨C + r.1, by omega⟩))
  let okBU := (fins 5).all (λ i ↦
    match caseBU i with
    | none => true
    | some u => μ u i && (degCore u == 1) && (coreSize i == 3))
  let okSize := (fins 5).all (λ i ↦ 3 ≤ coreSize i) &&
                (fins C).all (λ a ↦ 1 ≤ degCore a) &&
                (fins 4).all (λ c ↦ (fins C).any (λ a ↦ m4Avoids C μ c ⟨a.1, by omega⟩))
  let okCore := (fins C).all (λ a ↦
    !(degCore a == 1) ||
    (fins 5).all (λ i ↦
      !(μ a i) ||
      (if coreSize i == 3 then
        match caseBU i with
        | some u =>
          if a == u then
            (fins 4).any (λ c1 ↦
              (fins 4).any (λ c2 ↦
                (c1 != c2) &&
                m4InList C (Tc c1) ⟨a.1, by omega⟩ &&
                m4InList C (Tc c2) ⟨C + 5 + i.1, by omega⟩))
          else
            2 ≤ (fins 4).countP (λ c ↦ m4InList C (Tc c) ⟨a.1, by omega⟩)
        | none =>
          2 ≤ (fins 4).countP (λ c ↦ m4InList C (Tc c) ⟨a.1, by omega⟩)
      else
        1 ≤ (fins 4).countP (λ c ↦ m4InList C (Tc c) ⟨a.1, by omega⟩))))
  let okOpt := (fins 5).all (λ i ↦
    !(coreSize i == 3 && (caseBU i).isNone) ||
    ((fins 4).any (λ c ↦ m4InList C (T c) ⟨C + 5 + i.1, by omega⟩) &&
     (fins 4).all (λ c ↦ (T c).all (λ p ↦
       (!(p.1.1 == C + 5 + i.1) || m4IsCoreIdx C caseBU p.2) &&
       (!(p.2.1 == C + 5 + i.1) || m4IsCoreIdx C caseBU p.1)))))
  okCheck && okZRange && okZCov && okBU && okSize && okCore && okOpt

def m4CheckAll (C : ℕ) (μ : Fin C → Fin 5 → Bool) (caseBU : Fin 5 → Option (Fin C))
    (T : Fin 6 → Fin 4 → List (Fin (C + 10) × Fin (C + 10))) : Bool :=
  (fins 6).all (λ z ↦ m4CheckTable C μ caseBU z (T z))

private lemma solve_m4_pattern_step {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (κ : Fin C → Fin n) (hCoreInj : Inj κ)
    (μ : Fin C → Fin 5 → Bool)
    (hμ : ∀ a : Fin C, ∀ i : Fin 5, μ a i = true ↔ κ a ∈ B i)
    (hκ : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ)
    (caseBU : Fin 5 → Option (Fin C))
    (z : Fin 6) (Tz : Fin 4 → List (Fin (C + 10) × Fin (C + 10)))
    (hTz : m4CheckTable C μ caseBU z Tz = true)
    (zs : Fin 5 → Fin n)
    (hzZ : ∀ r : Fin 5, r.1 < z.1 → ∀ i : Fin 5, zs r ∉ B i)
    (hzne : ∀ r t : Fin 5, r.1 < z.1 → t.1 < z.1 → r ≠ t → zs r ≠ zs t) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      (∀ r : Fin 5, r.1 < z.1 → ∀ c : Fin 4, isMatched F c (zs r)) ∧
      (∀ c : Fin 4, ∀ v : Fin n, (∀ i : Fin 5, v ∉ B i) →
        (∀ r : Fin 5, r.1 < z.1 → v ≠ zs r) → ¬ isMatched F c v) ∧
      (∀ v : Fin n, (∃ i : Fin 5, v ∈ B i) →
        4 ≤ (∑ i : Fin 5, if v ∈ B i then (B i).card - 1 else 0) + cov F v) := by
  let ℋ := (Ω : Finset (Fin 5)).image B
  let S : Fin 4 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3, B 4]
  let Κ : Finset (Fin n) := Ω.image κ
  unfold m4CheckTable at hTz
  simp only [andT] at hTz
  obtain ⟨⟨⟨⟨⟨⟨hChk, hZRange⟩, hZCov⟩, hBU⟩, hSize⟩, hCoreCov⟩, hOptCov⟩ := hTz
  obtain ⟨⟨hSize3, hDegPos⟩, _hAvoidCore⟩ := hSize
  have hcoreSize : ∀ i : Fin 5, (B i ∩ Κ).card = (fins C).countP (λ a ↦ μ a i) := by
    intro i
    have h1 : B i ∩ Κ = (Ω.filter (λ a : Fin C => μ a i = true)).image κ := by
      ext v; simp only [mBoth, Κ, mImg, inU, true_and, mFilt]
      constructor
      · rintro ⟨hvB, a, rfl⟩; exact ⟨a, (hμ a i).mpr hvB, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(hμ a i).mp ha, a, rfl⟩
    rw [h1, imgC _ hCoreInj, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C).filter _)]
    congr 1; ext a; simp [List.mem_filter]
  have hcoreSize_ge3 : ∀ i : Fin 5, 3 ≤ (B i ∩ Κ).card := λ i ↦ by
    rw [hcoreSize i]
    exact of_decide_eq_true (allT.mp hSize3 i (memFins i))
  have hcore_in_some_B : ∀ a : Fin C, ∃ i : Fin 5, κ a ∈ B i := λ a ↦ by
    have hp := of_decide_eq_true (allT.mp hDegPos a (memFins a))
    have ⟨i, hi⟩ := (countP_fin5_pos_iff (μ a)).mp hp
    exact ⟨i, (hμ a i).mp hi⟩
  let active (i : Fin 5) : Bool := (caseBU i).isSome || ((B i).card == 4 && decide (B i \ Κ).Nonempty)
  let keep (a : Fin (C + 10)) : Bool :=
    if _h : a.1 < C + 5 then true else active ⟨a.1 - (C + 5), by omega⟩
  let valid (a : Fin (C + 10)) : Bool :=
    if a.1 < C then true
    else if a.1 < C + 5 then decide (a.1 < C + z.1)
    else active ⟨a.1 - (C + 5), by omega⟩
  let T' : Fin 4 → List (Fin (C + 10) × Fin (C + 10)) :=
    λ c ↦ (Tz c).filter (λ p ↦ keep p.1 && keep p.2)
  have hT'sub : ∀ c, ∀ p ∈ T' c, p ∈ Tz c := λ c p hp ↦ (List.mem_filter.mp hp).1
  have hT'val : ∀ c, ∀ p ∈ T' c, valid p.1 = true ∧ valid p.2 = true := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [andT] at hp2
    have hzr := allT.mp (allT.mp hZRange c (memFins c)) p hp1
    simp only [andT, orT, negT] at hzr
    have mk : ∀ a : Fin (C + 10), keep a = true →
        ((C ≤ a.1 && a.1 < C + 5) = false ∨ decide (a.1 < C + z.1) = true) → valid a = true := by
      intro a hka hza
      dsimp only [valid, keep] at hka ⊢
      split_ifs with h1 h2
      · rfl
      · rcases hza with h | h
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega
        · exact h
      · rw [dif_neg h2] at hka; exact hka
    exact ⟨mk p.1 hp2.1 hzr.1, mk p.2 hp2.2 hzr.2⟩
  have hCoreSubT' : ∀ c, ∀ p ∈ m4CoreList C caseBU (Tz c), p ∈ T' c := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [andT] at hp2
    apply List.mem_filter.mpr; refine ⟨hp1, ?_⟩
    simp only [andT]
    have hle : ∀ a : Fin (C + 10), m4IsCoreIdx C caseBU a = true → keep a = true := by
      intro a ha; dsimp only [keep, m4IsCoreIdx] at ha ⊢
      by_cases hlt : a.1 < C + 5
      · rw [dif_pos hlt]
      · rw [dif_neg hlt] at ha ⊢; simp [active, ha]
    exact ⟨hle p.1 hp2.1, hle p.2 hp2.2⟩
  let phi (a : Fin (C + 10)) : Fin n :=
    if h1 : a.1 < C then κ ⟨a.1, h1⟩
    else if h2 : a.1 < C + 5 then zs ⟨a.1 - C, by omega⟩
    else
      let i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
      if h3 : (B i).card = 4 ∧ (B i \ Κ).Nonempty then h3.2.choose
      else match caseBU i with
        | some u => κ u
        | none => κ ⟨0, hCpos⟩
  have hphi_core : ∀ a : Fin C, phi ⟨a.1, by omega⟩ = κ a := λ a ↦ by
    dsimp only [phi]; rw [dif_pos a.2]
  have hphi_z : ∀ r : Fin 5, phi ⟨C + r.1, by omega⟩ = zs r := λ r ↦ by
    dsimp only [phi]; rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; dsimp only; omega
  have hΦ : ∀ a : Fin (C + 10), valid a = true → ∀ i : Fin 5,
      m4Mask C μ a i = true ↔ phi a ∈ B i := by
    intro a hva i
    dsimp only [m4Mask, phi, valid] at hva ⊢
    by_cases h1 : a.1 < C
    · rw [dif_pos h1, dif_pos h1]; exact hμ ⟨a.1, h1⟩ i
    · by_cases h2 : a.1 < C + 5
      · rw [if_neg h1, if_pos h2] at hva
        rw [dif_neg h1, if_pos h2, dif_neg h1, dif_pos h2]
        have hlt : a.1 < C + z.1 := of_decide_eq_true hva
        have hnot := hzZ ⟨a.1 - C, by omega⟩ (by dsimp only; omega) i
        simp [hnot]
      · rw [if_neg h1, if_neg h2] at hva
        rw [dif_neg h1, if_neg h2, dif_neg h1, dif_neg h2]
        set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
        have hj_eq : (a.1 - (C + 5) == i.1) = true ↔ j = i := by
          simp only [beq_iff_eq, Fin.ext_iff, j]
        rw [hj_eq]
        by_cases h3 : (B j).card = 4 ∧ (B j \ Κ).Nonempty
        · rw [dif_pos h3]
          have hmem := mDiff.mp h3.2.choose_spec
          constructor
          · rintro rfl; exact hmem.1
          · intro hbi; by_contra hji
            exact hmem.2 (hκ j i hji (mBoth.mpr ⟨hmem.1, hbi⟩))
        · rw [dif_neg h3]
          cases hbu : caseBU j with
          | none =>
            dsimp only [active] at hva; rw [hbu] at hva
            simp only [Option.isSome_none, falseOr, andT, beq_iff_eq, decide_eq_true_eq] at hva
            exact (h3 hva).elim
          | some u =>
            have hbu_ok := allT.mp hBU j (memFins j)
            rw [hbu] at hbu_ok
            simp only [andT, beq_iff_eq] at hbu_ok
            constructor
            · rintro rfl; exact (hμ u j).mp hbu_ok.1.1
            · intro hbi; by_contra hji
              have hfalse := (countP_fin5_eq_one_iff (μ u) j hbu_ok.1.1).mp hbu_ok.1.2 i (Ne.symm hji)
              have htrue := (hμ u i).mpr hbi
              rw [hfalse] at htrue; cases htrue
  have hphi_in_some_B_of_nonZ : ∀ a : Fin (C + 10), valid a = true →
      (a.1 < C ∨ C + 5 ≤ a.1) → ∃ i : Fin 5, phi a ∈ B i := by
    intro a hva hor
    rcases hor with h1 | h2
    · have ⟨i, hi⟩ := hcore_in_some_B ⟨a.1, h1⟩
      exact ⟨i, by dsimp only [phi]; rw [dif_pos h1]; exact hi⟩
    · set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
      refine ⟨j, (hΦ a hva j).mp ?_⟩
      dsimp only [m4Mask]; rw [dif_neg (by omega), if_neg (by omega)]; simp [j]
  have hneRel : ∀ a b : Fin (C + 10),
      (valid a && valid b && m4Ne C caseBU a b) = true → phi a ≠ phi b := by
    intro a b hab
    simp only [andT] at hab
    obtain ⟨⟨hva, hvb⟩, hne⟩ := hab
    unfold m4Ne at hne
    simp only [andT, bne_iff_ne] at hne
    have ⟨hne_ab, hbu_ne⟩ := hne
    by_cases haZ : C ≤ a.1 ∧ a.1 < C + 5
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · have hva' : a.1 < C + z.1 := by
          dsimp only [valid] at hva; rw [if_neg (by omega), if_pos haZ.2] at hva
          exact of_decide_eq_true hva
        have hvb' : b.1 < C + z.1 := by
          dsimp only [valid] at hvb; rw [if_neg (by omega), if_pos hbZ.2] at hvb
          exact of_decide_eq_true hvb
        dsimp only [phi]
        rw [dif_neg (by omega), dif_pos haZ.2, dif_neg (by omega), dif_pos hbZ.2]
        exact hzne ⟨a.1 - C, by omega⟩ ⟨b.1 - C, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (λ h ↦ hne_ab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · have ⟨i, hi⟩ := hphi_in_some_B_of_nonZ b hvb (by omega)
        have ha_not : phi a ∉ B i := by
          have := (hΦ a hva i).not
          dsimp only [m4Mask] at this; rw [dif_neg (by omega), if_pos haZ.2] at this
          simpa using this
        exact λ h ↦ ha_not (h ▸ hi)
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · have ⟨i, hi⟩ := hphi_in_some_B_of_nonZ a hva (by omega)
        have hb_not : phi b ∉ B i := by
          have := (hΦ b hvb i).not
          dsimp only [m4Mask] at this; rw [dif_neg (by omega), if_pos hbZ.2] at this
          simpa using this
        exact λ h ↦ hb_not (h ▸ hi)
      · by_cases haC : a.1 < C
        · by_cases hbC : b.1 < C
          · dsimp only [phi]; rw [dif_pos haC, dif_pos hbC]
            intro h; exact hne_ab (Fin.ext (congrArg (λ x : Fin C => x.1) (hCoreInj h)))
          · set j : Fin 5 := ⟨b.1 - (C + 5), by omega⟩
            dsimp only [phi]; rw [dif_pos haC, dif_neg (by omega), dif_neg (by omega)]
            change κ ⟨a.1, haC⟩ ≠ _
            split_ifs with h3
            · intro heq; exact (mDiff.mp h3.2.choose_spec).2 (heq ▸ imgMem κ (inU _))
            · cases hbu : caseBU j with
              | none =>
                dsimp only [valid] at hvb; rw [if_neg (by omega), if_neg (by omega)] at hvb
                dsimp only [active] at hvb; change ((caseBU j).isSome || _) = true at hvb
                rw [hbu] at hvb
                simp only [Option.isSome_none, falseOr, andT, beq_iff_eq, decide_eq_true_eq] at hvb
                exact (h3 hvb).elim
              | some u =>
                intro heq
                have hu_eq : (⟨a.1, haC⟩ : Fin C) = u := hCoreInj heq
                have hno := allT.mp hbu_ne j (memFins j)
                rw [hbu] at hno
                have ha_val : a.1 = u.1 := congrArg Fin.val hu_eq
                have hb_val : b.1 = C + 5 + j.1 := by dsimp only [j]; omega
                simp [ha_val, hb_val] at hno
        · by_cases hbC : b.1 < C
          · set i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
            dsimp only [phi]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hbC]
            split_ifs with h3
            · intro heq; exact (mDiff.mp h3.2.choose_spec).2 (heq.symm ▸ imgMem κ (inU _))
            · cases hbu : caseBU i with
              | none =>
                dsimp only [valid] at hva; rw [if_neg (by omega), if_neg (by omega)] at hva
                dsimp only [active] at hva; change ((caseBU i).isSome || _) = true at hva
                rw [hbu] at hva
                simp only [Option.isSome_none, falseOr, andT, beq_iff_eq, decide_eq_true_eq] at hva
                exact (h3 hva).elim
              | some u =>
                intro heq
                have hu_eq : u = ⟨b.1, hbC⟩ := hCoreInj heq
                have hno := allT.mp hbu_ne i (memFins i)
                rw [hbu] at hno
                have hb_val : b.1 = u.1 := (congrArg Fin.val hu_eq).symm
                have ha_val : a.1 = C + 5 + i.1 := by dsimp only [i]; omega
                simp [hb_val, ha_val] at hno
          · set i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
            set j : Fin 5 := ⟨b.1 - (C + 5), by omega⟩
            have hij : i ≠ j := λ h ↦ hne_ab (Fin.ext (by have := congrArg Fin.val h; dsimp [i, j] at this; omega))
            have hai : phi a ∈ B i := (hΦ a hva i).mp (by
              dsimp only [m4Mask]; rw [dif_neg (by omega), if_neg (by omega)]; simp [i])
            have hbi : phi b ∉ B i := (hΦ b hvb i).not.mp (by
              dsimp only [m4Mask]; rw [dif_neg (by omega), if_neg (by omega)]
              simp [Fin.ext_iff, j, i] at hij ⊢; omega)
            exact λ h ↦ hbi (h ▸ hai)
  have hgoodEdge : ∀ a b : Fin (C + 10),
      (valid a && valid b && m4Good C μ a b) = true →
      ∀ X ∈ ℋ, ¬ (phi a ∈ X ∧ phi b ∈ X) := by
    intro a b hab X hX hboth
    simp only [andT] at hab
    obtain ⟨⟨hva, hvb⟩, hgood⟩ := hab
    obtain ⟨i, _, rfl⟩ := mImg.mp hX
    have hgi := allT.mp hgood i (memFins i)
    have hma := (hΦ a hva i).mpr hboth.1
    have hmb := (hΦ b hvb i).mpr hboth.2
    simp [hma, hmb] at hgi
  have havoidsRel : ∀ c : Fin 4, ∀ a : Fin (C + 10),
      (valid a && m4Avoids C μ c a) = true → phi a ∉ S c := by
    intro c a ha
    simp only [andT] at ha
    have ⟨hva, hav⟩ := ha
    dsimp only [m4Avoids] at hav
    fin_cases c <;> dsimp only [S] at hav ⊢
    · simp only [negT, Bool.or_eq_false_iff] at hav
      change phi a ∉ B 0 ∪ B 1; rw [mOr, not_or]
      exact ⟨(λ h ↦ by rw [(hΦ a hva 0).mpr h] at hav; cases hav.1),
             (λ h ↦ by rw [(hΦ a hva 1).mpr h] at hav; cases hav.2)⟩
    · simp only [negT] at hav
      exact λ h ↦ by rw [(hΦ a hva 2).mpr h] at hav; cases hav
    · simp only [negT] at hav
      exact λ h ↦ by rw [(hΦ a hva 3).mpr h] at hav; cases hav
    · simp only [negT] at hav
      exact λ h ↦ by rw [(hΦ a hva 4).mpr h] at hav; cases hav
  have hchk' := checkIdxTable_sublist_guard hT'sub hT'val hChk
  let F : MatchFamily ℋ S :=
    mfOfIdx ℋ S phi
      (λ a b ↦ valid a && valid b && m4Ne C caseBU a b) hneRel
      (λ a b ↦ valid a && valid b && m4Good C μ a b) hgoodEdge
      (λ c a ↦ valid a && m4Avoids C μ c a) havoidsRel
      T' hchk'
  have hitκ : ∀ c : Fin 4, ∀ a : Fin (C + 10),
      m4InList C (m4CoreList C caseBU (Tz c)) a = true → isMatched F c (phi a) := by
    intro c a ha
    have ⟨p, hp, hpa⟩ := anyT.mp ha
    exact isMatched_mfOfIdx_of_any c a (anyT.mpr ⟨p, hCoreSubT' c p hp, hpa⟩)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro r hr c
    have h1 := allT.mp hZCov r (memFins r)
    simp only [hr, decide_true, notT, falseOr] at h1
    have h2 := allT.mp h1 c (memFins c)
    rw [← hphi_z r]
    exact hitκ c ⟨C + r.1, by omega⟩ h2
  · intro c v hvZ hvnotZ hm
    rw [isMatched_mfOfIdx_iff] at hm
    have ⟨p, hp, hpv⟩ := hm
    have hv := hT'val c p hp
    have hnot : ∀ a : Fin (C + 10), valid a = true → phi a ≠ v := by
      intro a hva heq
      by_cases hmid : C ≤ a.1 ∧ a.1 < C + 5
      · have hlt : a.1 < C + z.1 := by
          dsimp only [valid] at hva; rw [if_neg (by omega), if_pos hmid.2] at hva
          exact of_decide_eq_true hva
        have hpeq : phi a = zs ⟨a.1 - C, by omega⟩ := by
          dsimp only [phi]; rw [dif_neg (by omega), dif_pos hmid.2]
        exact hvnotZ ⟨a.1 - C, by omega⟩ (by dsimp; omega) (heq.symm.trans hpeq)
      · have ⟨i, hi⟩ := hphi_in_some_B_of_nonZ a hva (by omega)
        exact hvZ i (heq ▸ hi)
    rcases hpv with rfl | rfl
    · exact hnot p.1 hv.1 rfl
    · exact hnot p.2 hv.2 rfl
  · intro v ⟨i, hvi⟩
    by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
    · have ⟨j, hji, hvj⟩ := htwo
      have := sum_deg_five_ge_two_blocks B hB3 v i j hji.symm hvi hvj; omega
    · push Not at htwo
      have hge1 := sum_deg_five_ge_one_block B v i hvi
      by_cases h5 : 5 ≤ (B i).card
      · omega
      · by_cases hcore : v ∈ Κ
        · obtain ⟨a, _, rfl⟩ := mImg.mp hcore
          have hma : μ a i = true := (hμ a i).mpr hvi
          have hdeg1 : (fins 5).countP (λ k ↦ μ a k) = 1 :=
            (countP_fin5_eq_one_iff (μ a) i hma).mpr (λ j hji ↦ by
              cases hj : μ a j
              · rfl
              · exact (htwo j hji ((hμ a j).mp hj)).elim)
          have ha_ok := allT.mp hCoreCov a (memFins a)
          simp only [hdeg1, beq_self_eq_true, notT, falseOr] at ha_ok
          have hai_ok := allT.mp ha_ok i (memFins i)
          simp only [hma, notT, falseOr] at hai_ok
          by_cases hcs3 : (fins C).countP (λ b ↦ μ b i) = 3
          · simp only [hcs3, beq_self_eq_true, ↓reduceIte] at hai_ok
            cases hbu : caseBU i with
            | none =>
              rw [hbu] at hai_ok
              have h2 : 2 ≤ (fins 4).countP (λ c ↦ m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩) :=
                of_decide_eq_true hai_ok
              have hcov2 := cov_ge_of_countP (F := F) (v := κ a)
                (λ c ↦ m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩)
                (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
              have := hB3 i; omega
            | some u =>
              rw [hbu] at hai_ok
              by_cases hau : a = u
              · subst hau; simp only [beq_self_eq_true, ↓reduceIte] at hai_ok
                have ⟨c1, _, hc1⟩ := anyT.mp hai_ok
                have ⟨c2, _, hc2⟩ := anyT.mp hc1
                simp only [andT, bne_iff_ne] at hc2
                have hm1 : isMatched F c1 (κ a) := by
                  rw [← hphi_core a]; exact hitκ c1 ⟨a.1, by omega⟩ hc2.1.2
                by_cases hcard4 : (B i).card = 4
                · have := cov_ge_of_isMatched_one c1 hm1; omega
                · have hcard3 : (B i).card = 3 := by have := hB3 i; omega
                  have hphi_sw : phi ⟨C + 5 + i.1, by omega⟩ = κ a := by
                    dsimp only [phi]; rw [dif_neg (by omega), dif_neg (by omega)]
                    have hi_eq : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
                    rw [hi_eq, dif_neg (by omega), hbu]
                  have hm2 : isMatched F c2 (κ a) := by
                    rw [← hphi_sw]; exact hitκ c2 ⟨C + 5 + i.1, by omega⟩ hc2.2
                  have := cov_ge_of_isMatched_two c1 c2 hc2.1.1 hm1 hm2; omega
              · have hne_au : (a == u) = false := beq_false_of_ne hau
                simp only [hne_au, Bool.false_eq_true, ↓reduceIte] at hai_ok
                have h2 : 2 ≤ (fins 4).countP (λ c ↦ m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩) :=
                  of_decide_eq_true hai_ok
                have hcov2 := cov_ge_of_countP (F := F) (v := κ a)
                  (λ c ↦ m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩)
                  (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
                have := hB3 i; omega
          · have hcs_ne : ((fins C).countP (λ b ↦ μ b i) == 3) = false := beq_false_of_ne hcs3
            simp only [hcs_ne, Bool.false_eq_true, ↓reduceIte] at hai_ok
            have h1 : 1 ≤ (fins 4).countP (λ c ↦ m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩) :=
              of_decide_eq_true hai_ok
            have hcov1 := cov_ge_of_countP (F := F) (v := κ a)
              (λ c ↦ m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩)
              (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
            have hge4 : 4 ≤ (B i).card := by
              have hle := monoC (capL (s₁ := B i) (s₂ := Κ))
              have := hcoreSize_ge3 i; rw [hcoreSize i] at hle this; omega
            omega
        · have hv_sdiff : v ∈ B i \ Κ := mDiff.mpr ⟨hvi, hcore⟩
          have hne_sdiff : (B i \ Κ).Nonempty := ⟨v, hv_sdiff⟩
          have hsum_card := partC (B i) Κ
          have hge3 := hcoreSize_ge3 i
          have hpos_sd : 1 ≤ (B i \ Κ).card := posC.mpr hne_sdiff
          have hcard4 : (B i).card = 4 := by omega
          have hcs3 : (B i ∩ Κ).card = 3 := by omega
          have hsd1 : (B i \ Κ).card = 1 := by omega
          have hphi_v : phi ⟨C + 5 + i.1, by omega⟩ = v := by
            dsimp only [phi]; rw [dif_neg (by omega), dif_neg (by omega)]
            have hi_eq : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
            simp only [hi_eq, hcard4, hne_sdiff, and_self, ↓reduceDIte]
            have ⟨w, hw⟩ := card_eq_one.mp hsd1
            have h1 : hne_sdiff.choose = w := mOne.mp (hw ▸ hne_sdiff.choose_spec)
            have h2 : v = w := mOne.mp (hw ▸ hv_sdiff)
            exact h1.trans h2.symm
          have hcs3' : (fins C).countP (λ b ↦ μ b i) = 3 := by
            rw [← hcoreSize i]; exact hcs3
          cases hbu : caseBU i with
          | some u =>
            have hbu_ok := allT.mp hBU i (memFins i)
            rw [hbu] at hbu_ok
            simp only [andT, beq_iff_eq] at hbu_ok
            have hu_ok := allT.mp hCoreCov u (memFins u)
            simp only [hbu_ok.1.2, beq_self_eq_true, notT, falseOr] at hu_ok
            have hui_ok := allT.mp hu_ok i (memFins i)
            simp only [hbu_ok.1.1, notT, falseOr, hcs3', beq_self_eq_true, ↓reduceIte, hbu] at hui_ok
            have ⟨c1, _, hc1⟩ := anyT.mp hui_ok
            have ⟨c2, _, hc2⟩ := anyT.mp hc1
            simp only [andT] at hc2
            have hm : isMatched F c2 v := by
              rw [← hphi_v]; exact hitκ c2 ⟨C + 5 + i.1, by omega⟩ hc2.2
            have := cov_ge_of_isMatched_one c2 hm; omega
          | none =>
            have hopt_i := allT.mp hOptCov i (memFins i)
            simp only [hcs3', beq_self_eq_true, hbu, Option.isNone_none, Bool.and_self,
                       notT, falseOr, andT] at hopt_i
            have ⟨c, _, hc⟩ := anyT.mp hopt_i.1
            have ⟨p, hp, hpa⟩ := anyT.mp hc
            have hother := allT.mp (allT.mp hopt_i.2 c (memFins c)) p hp
            simp only [andT, orT, negT] at hother
            have hact_i : active i = true := by
              dsimp only [active]; simp [hcard4, hne_sdiff]
            have hkeep_i : keep ⟨C + 5 + i.1, by omega⟩ = true := by
              dsimp only [keep]; rw [dif_neg (by omega)]
              have hi_eq : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
              rw [hi_eq]; exact hact_i
            have hle_k : ∀ a : Fin (C + 10), m4IsCoreIdx C caseBU a = true → keep a = true := by
              intro a ha; dsimp only [keep, m4IsCoreIdx] at ha ⊢
              by_cases hlt : a.1 < C + 5
              · rw [dif_pos hlt]
              · rw [dif_neg hlt] at ha ⊢; simp [active, ha]
            have hpT' : p ∈ T' c := by
              apply List.mem_filter.mpr; refine ⟨hp, ?_⟩
              simp only [andT]
              simp only [orT, beq_iff_eq] at hpa
              rcases hpa with h1 | h2
              · refine ⟨h1 ▸ hkeep_i, hle_k p.2 ?_⟩
                have hval1 : p.1.1 = C + 5 + i.1 := congrArg Fin.val h1
                rcases hother.1 with hf | ht
                · simp [hval1] at hf
                · exact ht
              · refine ⟨hle_k p.1 ?_, h2 ▸ hkeep_i⟩
                have hval2 : p.2.1 = C + 5 + i.1 := congrArg Fin.val h2
                rcases hother.2 with hf | ht
                · simp [hval2] at hf
                · exact ht
            have hm : isMatched F c v := by
              rw [← hphi_v]
              exact isMatched_mfOfIdx_of_any c ⟨C + 5 + i.1, by omega⟩ (anyT.mpr ⟨p, hpT', hpa⟩)
            have := cov_ge_of_isMatched_one c hm; omega

lemma solve_m4_pattern {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (κ : Fin C → Fin n) (hCoreInj : Inj κ)
    (μ : Fin C → Fin 5 → Bool)
    (hμ : ∀ a : Fin C, ∀ i : Fin 5, μ a i = true ↔ κ a ∈ B i)
    (hκ : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ)
    (caseBU : Fin 5 → Option (Fin C))
    (T : Fin 6 → Fin 4 → List (Fin (C + 10) × Fin (C + 10)))
    (hAll : m4CheckAll C μ caseBU T = true) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  let ℋ := (Ω : Finset (Fin 5)).image B
  let S : Fin 4 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3, B 4]
  let V_S : Finset (Fin n) := B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4
  let Z : Finset (Fin n) := Ω \ V_S
  have hZB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i hvi
    apply (mDiff.mp hv).2; dsimp only [V_S]
    fin_cases i
    · exact inL _ (inL _ (inL _ (inL _ hvi)))
    · exact inL _ (inL _ (inL _ (inR _ hvi)))
    · exact inL _ (inL _ (inR _ hvi))
    · exact inL _ (inR _ hvi)
    · exact inR _ hvi
  have hVS_or_Z : ∀ v : Fin n, v ∈ Z ∨ ∃ i : Fin 5, v ∈ B i := by
    intro v
    by_cases hv : v ∈ V_S
    · right; dsimp only [V_S] at hv; simp only [mOr] at hv
      rcases hv with (((h | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    · exact Or.inl (mDiff.mpr ⟨inU v, hv⟩)
  -- Helper: extract dummy w c ∈ V_S \ S c from m4CheckTable 0
  have hdummyW : ∃ w : Fin 4 → Fin n, (∀ c, w c ∉ Z) ∧ (∀ c, w c ∉ S c) := by
    have hT0 := allT.mp hAll 0 (memFins 0)
    unfold m4CheckTable at hT0
    simp only [andT] at hT0
    have hDegPos := hT0.1.1.2.1.2
    have hAv := hT0.1.1.2.2
    have hex : ∀ c : Fin 4, ∃ v : Fin n, v ∉ Z ∧ v ∉ S c := by
      intro c
      have hc := allT.mp hAv c (memFins c)
      have ⟨a, _, ha⟩ := anyT.mp hc
      refine ⟨κ a, ?_, ?_⟩
      · intro hZ
        have hp := of_decide_eq_true (allT.mp hDegPos a (memFins a))
        have ⟨i, hi⟩ := (countP_fin5_pos_iff (μ a)).mp hp
        exact hZB (κ a) hZ i ((hμ a i).mp hi)
      · have hmk : ∀ i : Fin 5, m4Mask C μ ⟨a.1, by omega⟩ i = μ a i := λ i ↦ by
          dsimp only [m4Mask]; rw [dif_pos a.2]
        dsimp only [m4Avoids] at ha
        fin_cases c <;> dsimp only [S] at ha ⊢
        · rw [hmk 0, hmk 1] at ha
          simp only [negT, Bool.or_eq_false_iff] at ha
          change κ a ∉ B 0 ∪ B 1; rw [mOr, not_or]
          exact ⟨(λ h ↦ by rw [(hμ a 0).mpr h] at ha; cases ha.1),
                 (λ h ↦ by rw [(hμ a 1).mpr h] at ha; cases ha.2)⟩
        · rw [hmk 2] at ha; simp only [negT] at ha
          exact λ h ↦ by rw [(hμ a 2).mpr h] at ha; cases ha
        · rw [hmk 3] at ha; simp only [negT] at ha
          exact λ h ↦ by rw [(hμ a 3).mpr h] at ha; cases ha
        · rw [hmk 4] at ha; simp only [negT] at ha
          exact λ h ↦ by rw [(hμ a 4).mpr h] at ha; cases ha
    exact ⟨λ c ↦ (hex c).choose, λ c ↦ (hex c).choose_spec.1, λ c ↦ (hex c).choose_spec.2⟩
  by_cases hz5 : Z.card ≤ 5
  · have ⟨zs, hzs_mem, hzs_ne, hzs_surj⟩ := exists_enum_le_five Z (κ ⟨0, hCpos⟩) hz5
    let zf : Fin 6 := ⟨Z.card, by omega⟩
    have hTz := allT.mp hAll zf (memFins zf)
    have ⟨F, hF_Z, _, hF_VS⟩ := solve_m4_pattern_step hCpos B hB3 κ hCoreInj μ hμ
      hκ caseBU zf (T zf) hTz zs (λ r hr ↦ hZB (zs r) (hzs_mem r hr)) hzs_ne
    refine ⟨F, λ v ↦ ?_⟩
    rw [sum_deg_five B injB v]
    rcases hVS_or_Z v with hvZ | hvVS
    · obtain ⟨r, hr, rfl⟩ := hzs_surj v hvZ
      have hcov : cov F (zs r) = 4 := cov_eq_m_of_forall (hF_Z r hr)
      omega
    · exact hF_VS v hvVS
  · -- Z.card ≥ 6: if even, T 0 + circleZFamily Z; if odd, pick z0 ∈ Z, T 1 on z0 + circleZFamily (Z.erase z0)!
    have ⟨w, hw_notZ, hw_notS⟩ := hdummyW
    by_cases heven : Z.card % 2 = 0
    · have hT0 := allT.mp hAll 0 (memFins 0)
      have ⟨F0, _, hF0_noZ, hF0_VS⟩ := solve_m4_pattern_step hCpos B hB3 κ hCoreInj μ hμ
        hκ caseBU 0 (T 0) hT0 (λ _ ↦ κ ⟨0, hCpos⟩) (λ _ h ↦ by omega) (λ _ _ h ↦ by omega)
      have hZ_disj_B : ∀ X ∈ ℋ, Disjoint Z X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mImg.mp hX
        exact disjL.mpr (λ v hv ↦ hZB v hv i)
      have hZ_disj_S : ∀ c : Fin 4, Disjoint Z (S c) := λ c ↦
        disjL.mpr (λ v hv ↦ by fin_cases c <;> simp [S, hZB v hv])
      have hbig : (Z.card % 2 = 1 ∧ 4 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 4 + 1 ≤ Z.card) := Or.inr ⟨heven, by omega⟩
      have ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily ℋ S Z hZ_disj_B hZ_disj_S w hw_notZ hw_notS hbig
      have hdisj : ∀ c : Fin 4, ∀ v : Fin n, ¬ (isMatched F0 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ : v ∈ Z
        · exact hF0_noZ c v (hZB v hvZ) (λ _ h ↦ by omega) h1
        · have := (hFZ_only c v hvZ h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 4, Disjoint (F0.M c₁) (FZ.M c₂) := λ c₁ c₂ ↦
        disjL.mpr (λ e he1 he2 ↦ by
          have ⟨x, hx, hxZ⟩ := hFZ_hit c₂ e he2
          exact hF0_noZ c₁ x (hZB x hxZ) (λ _ h ↦ by omega) ⟨e, he1, hx⟩)
      refine ⟨unionMF F0 FZ hdisj hedisj, λ v ↦ ?_⟩
      rw [sum_deg_five B injB v]
      rcases hVS_or_Z v with hvZ | hvVS
      · have hcov : cov (unionMF F0 FZ hdisj hedisj) v = 4 :=
          cov_eq_m_of_forall (λ c ↦ (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inr (hFZ_cov v hvZ c)))
        omega
      · have hmono : cov F0 v ≤ cov (unionMF F0 FZ hdisj hedisj) v := by
          unfold cov; apply monoC; intro c hc
          simp only [mFilt, inU, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF0_VS v hvVS; omega
    · -- Z.card ≥ 7, odd!
      have ⟨z0, hz0⟩ := posC.mp (by omega : 0 < Z.card)
      let Z' : Finset (Fin n) := Z.erase z0
      have hZ'card : Z'.card = Z.card - 1 := card_erase_of_mem hz0
      have hZ'even : Z'.card % 2 = 0 := by omega
      have hT1 := allT.mp hAll 1 (memFins 1)
      let zs1 : Fin 5 → Fin n := λ _ ↦ z0
      have ⟨F1, hF1_z0, hF1_noZ', hF1_VS⟩ := solve_m4_pattern_step hCpos B hB3 κ hCoreInj μ hμ
        hκ caseBU 1 (T 1) hT1 zs1 (λ _ _ ↦ hZB z0 hz0) (λ r t hr ht hne ↦ by
          have : r = t := Fin.ext (by omega); exact (hne this).elim)
      have hZ'_disj_B : ∀ X ∈ ℋ, Disjoint Z' X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mImg.mp hX
        exact disjL.mpr (λ v hv ↦ hZB v (ofErase hv) i)
      have hZ'_disj_S : ∀ c : Fin 4, Disjoint Z' (S c) := λ c ↦
        disjL.mpr (λ v hv ↦ by fin_cases c <;> simp [S, hZB v (ofErase hv)])
      have hw_notZ' : ∀ c, w c ∉ Z' := λ c h ↦ hw_notZ c (ofErase h)
      have hbig : (Z'.card % 2 = 1 ∧ 4 ≤ Z'.card) ∨ (Z'.card % 2 = 0 ∧ 4 + 1 ≤ Z'.card) := Or.inr ⟨hZ'even, by omega⟩
      have ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily ℋ S Z' hZ'_disj_B hZ'_disj_S w hw_notZ' hw_notS hbig
      have hdisj : ∀ c : Fin 4, ∀ v : Fin n, ¬ (isMatched F1 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ' : v ∈ Z'
        · exact hF1_noZ' c v (hZB v (ofErase hvZ'))
            (λ r _ ↦ (mErase.mp hvZ').1) h1
        · have := (hFZ_only c v hvZ' h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 4, Disjoint (F1.M c₁) (FZ.M c₂) := λ c₁ c₂ ↦
        disjL.mpr (λ e he1 he2 ↦ by
          have ⟨x, hx, hxZ'⟩ := hFZ_hit c₂ e he2
          exact hF1_noZ' c₁ x (hZB x (ofErase hxZ'))
            (λ r _ ↦ (mErase.mp hxZ').1) ⟨e, he1, hx⟩)
      refine ⟨unionMF F1 FZ hdisj hedisj, λ v ↦ ?_⟩
      rw [sum_deg_five B injB v]
      rcases hVS_or_Z v with hvZ | hvVS
      · by_cases hv0 : v = z0
        · subst hv0
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 4 :=
            cov_eq_m_of_forall (λ c ↦ (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inl (hF1_z0 0 (by simp) c)))
          omega
        · have hvZ' : v ∈ Z' := mErase.mpr ⟨hv0, hvZ⟩
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 4 :=
            cov_eq_m_of_forall (λ c ↦ (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inr (hFZ_cov v hvZ' c)))
          omega
      · have hmono : cov F1 v ≤ cov (unionMF F1 FZ hdisj hedisj) v := by
          unfold cov; apply monoC; intro c hc
          simp only [mFilt, inU, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF1_VS v hvVS; omega


/- ### Generic `m = 5` Pattern Solver (for all 5 `K₅` types) -/

inductive M5Mode (C : ℕ) where
  | sw2Pair (u v : Fin C)
  | sw3Opt1 (u : Fin C)
  | opt2
  | opt1
  deriving DecidableEq

def m5Mask (C : ℕ) (μ : Fin C → Fin 5 → Bool) (a : Fin (C + 15)) (i : Fin 5) : Bool :=
  if h : a.1 < C then μ ⟨a.1, h⟩ i
  else if a.1 < C + 5 then false
  else if a.1 < C + 10 then a.1 - (C + 5) == i.1
  else a.1 - (C + 10) == i.1

def m5Ne (C : ℕ) (mode : Fin 5 → M5Mode C) (a b : Fin (C + 15)) : Bool :=
  (a != b) &&
  (fins 5).all (λ i ↦
    let s1 := C + 5 + i.1
    let s2 := C + 10 + i.1
    let badPair (x y : ℕ) : Bool := (a.1 == x && b.1 == y) || (b.1 == x && a.1 == y)
    match mode i with
    | .sw2Pair u v => !(badPair u.1 s1 || badPair v.1 s2 || badPair s1 s2)
    | .sw3Opt1 u => !(badPair u.1 s1 || badPair s1 s2)
    | .opt2 => !(badPair s1 s2)
    | .opt1 => true)

def m5Good (C : ℕ) (μ : Fin C → Fin 5 → Bool) (a b : Fin (C + 15)) : Bool :=
  (fins 5).all (λ i ↦ !(m5Mask C μ a i && m5Mask C μ b i))

def m5Avoids (C : ℕ) (μ : Fin C → Fin 5 → Bool) (c : Fin 5) (a : Fin (C + 15)) : Bool :=
  !(m5Mask C μ a c)

def m5IsCoreIdx (C : ℕ) (mode : Fin 5 → M5Mode C) (a : Fin (C + 15)) : Bool :=
  if a.1 < C + 5 then true
  else if h : a.1 < C + 10 then
    match mode ⟨a.1 - (C + 5), by omega⟩ with
    | .sw2Pair _ _ => true
    | .sw3Opt1 _ => true
    | _ => false
  else
    match mode ⟨a.1 - (C + 10), by omega⟩ with
    | .sw2Pair _ _ => true
    | _ => false

def m5CoreList (C : ℕ) (mode : Fin 5 → M5Mode C)
    (L : List (Fin (C + 15) × Fin (C + 15))) : List (Fin (C + 15) × Fin (C + 15)) :=
  L.filter (λ p ↦ m5IsCoreIdx C mode p.1 && m5IsCoreIdx C mode p.2)

def m5InList (C : ℕ) (L : List (Fin (C + 15) × Fin (C + 15))) (a : Fin (C + 15)) : Bool :=
  L.any (λ p ↦ p.1 == a || p.2 == a)

def m5CheckTable (C : ℕ) (μ : Fin C → Fin 5 → Bool) (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (T : Fin 5 → List (Fin (C + 15) × Fin (C + 15))) : Bool :=
  let coreSize (i : Fin 5) : ℕ := (fins C).countP (λ a ↦ μ a i)
  let degCore (a : Fin C) : ℕ := (fins 5).countP (λ i ↦ μ a i)
  let Tc (c : Fin 5) := m5CoreList C mode (T c)
  let okCheck := checkIdxTable (m5Ne C mode) (m5Good C μ) (m5Avoids C μ) T
  let okZRange := (fins 5).all (λ c ↦ (T c).all (λ p ↦
    (!(C ≤ p.1.1 && p.1.1 < C + 5) || p.1.1 < C + z.1) &&
    (!(C ≤ p.2.1 && p.2.1 < C + 5) || p.2.1 < C + z.1)))
  let okZCov := (fins 5).all (λ r ↦ !(r.1 < z.1) ||
    (fins 5).all (λ c ↦ m5InList C (Tc c) ⟨C + r.1, by omega⟩))
  let okMode := (fins 5).all (λ i ↦
    match mode i with
    | .sw2Pair u v =>
      (u != v) && μ u i && (degCore u == 1) &&
      μ v i && (degCore v == 1) && (coreSize i == 3) &&
      (2 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨u.1, by omega⟩)) &&
      (2 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨v.1, by omega⟩)) &&
      (3 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨u.1, by omega⟩ || m5InList C (Tc c) ⟨C + 5 + i.1, by omega⟩)) &&
      (3 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨v.1, by omega⟩ || m5InList C (Tc c) ⟨C + 10 + i.1, by omega⟩)) &&
      (fins 5).any (λ c1 ↦ (fins 5).any (λ c2 ↦
        (c1 != c2) && m5InList C (Tc c1) ⟨C + 5 + i.1, by omega⟩ && m5InList C (Tc c2) ⟨C + 10 + i.1, by omega⟩))
    | .sw3Opt1 u =>
      μ u i && (degCore u == 1) && (coreSize i == 3) &&
      (2 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨u.1, by omega⟩)) &&
      (3 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨u.1, by omega⟩ || m5InList C (Tc c) ⟨C + 5 + i.1, by omega⟩)) &&
      (fins 5).any (λ c1 ↦ (fins 5).any (λ c2 ↦
        (c1 != c2) && m5InList C (Tc c1) ⟨C + 5 + i.1, by omega⟩ && m5InList C (T c2) ⟨C + 10 + i.1, by omega⟩)) &&
      (fins 5).all (λ c ↦ (T c).all (λ p ↦
        (!(p.1.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.1)))
    | .opt2 =>
      (coreSize i == 3) &&
      (fins 5).any (λ c1 ↦ (fins 5).any (λ c2 ↦
        (c1 != c2) && m5InList C (T c1) ⟨C + 5 + i.1, by omega⟩ && m5InList C (T c2) ⟨C + 10 + i.1, by omega⟩)) &&
      (fins 5).all (λ c ↦ (T c).all (λ p ↦
        (!(p.1.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.1) &&
        (!(p.1.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.1)))
    | .opt1 =>
      (coreSize i == 4) &&
      (fins 5).any (λ c ↦ m5InList C (T c) ⟨C + 5 + i.1, by omega⟩) &&
      (fins 5).all (λ c ↦ (T c).all (λ p ↦
        (!(p.1.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.1) &&
        (p.1.1 != C + 10 + i.1) && (p.2.1 != C + 10 + i.1))))
  let okCoreDeg := (fins C).all (λ a ↦
    (1 ≤ degCore a) &&
    -- Every deg-1 κ vertex in block i must be one of the mode's named u/v!
    (!(degCore a == 1) ||
      (fins 5).all (λ i ↦ !(μ a i) ||
        match mode i with
        | .sw2Pair u v => (a == u) || (a == v)
        | .sw3Opt1 u => (a == u)
        | _ => false)) &&
    -- Every deg-2 κ vertex between two coreSize==3 blocks needs cov >= 1 in Tc!
    (!(degCore a == 2) ||
      (fins 5).all (λ i ↦ (fins 5).all (λ j ↦
        !(i != j && μ a i && μ a j && coreSize i == 3 && coreSize j == 3) ||
        (1 ≤ (fins 5).countP (λ c ↦ m5InList C (Tc c) ⟨a.1, by omega⟩))))))
  let okAvoid := (fins 5).all (λ c ↦
    (fins C).any (λ a ↦ m5Avoids C μ c ⟨a.1, by omega⟩))
  okCheck && okZRange && okZCov && okMode && okCoreDeg && okAvoid

def m5CheckAll (C : ℕ) (μ : Fin C → Fin 5 → Bool) (mode : Fin 5 → M5Mode C)
    (T : Fin 6 → Fin 5 → List (Fin (C + 15) × Fin (C + 15))) : Bool :=
  (fins 6).all (λ z ↦ m5CheckTable C μ mode z (T z))

private def m5Active1 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) : Bool :=
  match mode i with
  | .sw2Pair _ _ => true
  | .sw3Opt1 _ => true
  | .opt2 => ((B i).card == 4 || (B i).card == 5)
  | .opt1 => ((B i).card == 5)

private def m5Active2 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) : Bool :=
  match mode i with
  | .sw2Pair _ _ => true
  | .sw3Opt1 _ => ((B i).card == 4 || (B i).card == 5)
  | .opt2 => ((B i).card == 4 || (B i).card == 5)
  | .opt1 => false

private def m5Keep {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C)
    (a : Fin (C + 15)) : Bool :=
  if a.1 < C + 5 then true
  else if h : a.1 < C + 10 then m5Active1 B mode ⟨a.1 - (C + 5), by omega⟩
  else m5Active2 B mode ⟨a.1 - (C + 10), by omega⟩

private def m5Valid {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (a : Fin (C + 15)) : Bool :=
  if a.1 < C then true
  else if a.1 < C + 5 then decide (a.1 < C + z.1)
  else if h : a.1 < C + 10 then m5Active1 B mode ⟨a.1 - (C + 5), by omega⟩
  else m5Active2 B mode ⟨a.1 - (C + 10), by omega⟩

private noncomputable def m5X1 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n) (i : Fin 5) : Fin n :=
  if h : (B i \ Ω.image κ).Nonempty then h.choose else κ ⟨0, hCpos⟩

private noncomputable def m5X2 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n) (i : Fin 5) : Fin n :=
  if h : ((B i \ Ω.image κ).erase (m5X1 hCpos B κ i)).Nonempty then h.choose else m5X1 hCpos B κ i

private noncomputable def m5Phi {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n)
    (mode : Fin 5 → M5Mode C) (zs : Fin 5 → Fin n) (a : Fin (C + 15)) : Fin n :=
  if h1 : a.1 < C then κ ⟨a.1, h1⟩
  else if h2 : a.1 < C + 5 then zs ⟨a.1 - C, by omega⟩
  else if h3 : a.1 < C + 10 then
    let i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
    match mode i with
    | .sw2Pair u _ => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B κ i else κ u
    | .sw3Opt1 u => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B κ i else κ u
    | .opt2 => m5X1 hCpos B κ i
    | .opt1 => m5X1 hCpos B κ i
  else
    let i : Fin 5 := ⟨a.1 - (C + 10), by omega⟩
    match mode i with
    | .sw2Pair _ v => if (B i).card = 4 then m5X1 hCpos B κ i else if (B i).card = 5 then m5X2 hCpos B κ i else κ v
    | .sw3Opt1 _ => if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i
    | .opt2 => if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i
    | .opt1 => κ ⟨0, hCpos⟩

private lemma m5X1_spec {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n) (i : Fin 5)
    (h : (B i \ Ω.image κ).Nonempty) : m5X1 hCpos B κ i ∈ B i \ Ω.image κ := by
  unfold m5X1; rw [dif_pos h]; exact h.choose_spec

private lemma m5X2_spec {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n) (i : Fin 5)
    (h2 : 2 ≤ (B i \ Ω.image κ).card) :
    m5X2 hCpos B κ i ∈ B i \ Ω.image κ ∧ m5X2 hCpos B κ i ≠ m5X1 hCpos B κ i := by
  have h1 : (B i \ Ω.image κ).Nonempty := posC.mp (by omega)
  have her : ((B i \ Ω.image κ).erase (m5X1 hCpos B κ i)).Nonempty := by
    apply posC.mp; rw [card_erase_of_mem (m5X1_spec hCpos B κ i h1)]; omega
  unfold m5X2; rw [dif_pos her]
  exact ⟨ofErase her.choose_spec, (mErase.mp her.choose_spec).1⟩

private lemma m5_badPair_symm (a b x y : ℕ) :
    ((a == x && b == y) || (b == x && a == y)) = ((b == x && a == y) || (a == x && b == y)) :=
  Bool.or_comm _ _

private lemma m5Phi_s1 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n)
    (mode : Fin 5 → M5Mode C) (zs : Fin 5 → Fin n) (i : Fin 5) :
    m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ =
      match mode i with
      | .sw2Pair u _ => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B κ i else κ u
      | .sw3Opt1 u => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B κ i else κ u
      | .opt2 => m5X1 hCpos B κ i
      | .opt1 => m5X1 hCpos B κ i := by
  unfold m5Phi; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have hi : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5Phi_s2 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n)
    (mode : Fin 5 → M5Mode C) (zs : Fin 5 → Fin n) (i : Fin 5) :
    m5Phi hCpos B κ mode zs ⟨C + 10 + i.1, by omega⟩ =
      match mode i with
      | .sw2Pair _ v => if (B i).card = 4 then m5X1 hCpos B κ i else if (B i).card = 5 then m5X2 hCpos B κ i else κ v
      | .sw3Opt1 _ => if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i
      | .opt2 => if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i
      | .opt1 => κ ⟨0, hCpos⟩ := by
  unfold m5Phi; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hi : (⟨C + 10 + i.1 - (C + 10), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5Keep_s1 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) :
    m5Keep B mode ⟨C + 5 + i.1, by omega⟩ = m5Active1 B mode i := by
  unfold m5Keep; dsimp only
  rw [if_neg (by omega), dif_pos (by omega)]
  have hi : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5Keep_s2 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) :
    m5Keep B mode ⟨C + 10 + i.1, by omega⟩ = m5Active2 B mode i := by
  unfold m5Keep; dsimp only
  rw [if_neg (by omega), dif_neg (by omega)]
  have hi : (⟨C + 10 + i.1 - (C + 10), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5_build_mf {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n))
    (κ : Fin C → Fin n) (hCoreInj : Inj κ)
    (μ : Fin C → Fin 5 → Bool)
    (hμ : ∀ a : Fin C, ∀ i : Fin 5, μ a i = true ↔ κ a ∈ B i)
    (hκ : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ)
    (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (Tz : Fin 5 → List (Fin (C + 15) × Fin (C + 15)))
    (hTz : m5CheckTable C μ mode z Tz = true)
    (zs : Fin 5 → Fin n)
    (hzZ : ∀ r : Fin 5, r.1 < z.1 → ∀ i : Fin 5, zs r ∉ B i)
    (hzne : ∀ r t : Fin 5, r.1 < z.1 → t.1 < z.1 → r ≠ t → zs r ≠ zs t) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      (∀ r : Fin 5, r.1 < z.1 → ∀ c : Fin 5, isMatched F c (zs r)) ∧
      (∀ c : Fin 5, ∀ v : Fin n, (∀ i : Fin 5, v ∉ B i) →
        (∀ r : Fin 5, r.1 < z.1 → v ≠ zs r) → ¬ isMatched F c v) ∧
      (∀ c : Fin 5, ∀ a : Fin (C + 15),
        m5InList C (m5CoreList C mode (Tz c)) a = true → isMatched F c (m5Phi hCpos B κ mode zs a)) ∧
      (∀ c : Fin 5, ∀ a : Fin (C + 15),
        m5Keep B mode a = true → m5InList C (Tz c) a = true →
        (∀ p ∈ Tz c, (p.1.1 = a.1 → m5IsCoreIdx C mode p.2 = true) ∧
          (p.2.1 = a.1 → m5IsCoreIdx C mode p.1 = true)) →
        isMatched F c (m5Phi hCpos B κ mode zs a)) := by
  let ℋ := (Ω : Finset (Fin 5)).image B
  let Κ : Finset (Fin n) := Ω.image κ
  let phi := m5Phi hCpos B κ mode zs
  let keep := m5Keep B mode
  let valid := m5Valid B mode z
  unfold m5CheckTable at hTz
  simp only [andT] at hTz
  obtain ⟨⟨⟨⟨⟨hChk, hZRange⟩, hZCov⟩, hMode⟩, hCoreDeg⟩, _hAvoid⟩ := hTz
  have hcoreSize : ∀ i : Fin 5, (B i ∩ Κ).card = (fins C).countP (λ a ↦ μ a i) := by
    intro i
    have h1 : B i ∩ Κ = (Ω.filter (λ a : Fin C => μ a i = true)).image κ := by
      ext v; simp only [mBoth, Κ, mImg, inU, true_and, mFilt]
      constructor
      · rintro ⟨hvB, a, rfl⟩; exact ⟨a, (hμ a i).mpr hvB, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(hμ a i).mp ha, a, rfl⟩
    rw [h1, imgC _ hCoreInj, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C).filter _)]
    congr 1; ext a; simp [List.mem_filter]
  have hcore_in_some_B : ∀ a : Fin C, ∃ i : Fin 5, κ a ∈ B i := λ a ↦ by
    have ha := allT.mp hCoreDeg a (memFins a)
    simp only [andT] at ha
    have ⟨i, hi⟩ := (countP_fin5_pos_iff (μ a)).mp (of_decide_eq_true ha.1.1)
    exact ⟨i, (hμ a i).mp hi⟩
  have hx_only : ∀ i : Fin 5, ∀ x ∈ B i \ Κ, x ∈ B i ∧ ∀ j : Fin 5, j ≠ i → x ∉ B j := by
    intro i x hx
    have ⟨hxi, hxnc⟩ := mDiff.mp hx
    exact ⟨hxi, λ j hji hxj ↦ hxnc (hκ i j hji.symm (mBoth.mpr ⟨hxi, hxj⟩))⟩
  let T' : Fin 5 → List (Fin (C + 15) × Fin (C + 15)) :=
    λ c ↦ (Tz c).filter (λ p ↦ keep p.1 && keep p.2)
  have hT'sub : ∀ c, ∀ p ∈ T' c, p ∈ Tz c := λ c p hp ↦ (List.mem_filter.mp hp).1
  have hT'val : ∀ c, ∀ p ∈ T' c, valid p.1 = true ∧ valid p.2 = true := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [andT] at hp2
    have hzr := allT.mp (allT.mp hZRange c (memFins c)) p hp1
    simp only [andT, orT, negT] at hzr
    have mk : ∀ a : Fin (C + 15), keep a = true →
        ((C ≤ a.1 && a.1 < C + 5) = false ∨ decide (a.1 < C + z.1) = true) → valid a = true := by
      intro a hka hza
      dsimp only [valid, keep, m5Valid, m5Keep] at hka ⊢
      by_cases h1 : a.1 < C
      · rw [if_pos h1]
      · by_cases h2 : a.1 < C + 5
        · rw [if_neg h1, if_pos h2]
          rcases hza with h | h
          · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega
          · exact h
        · rw [if_neg h1, if_neg h2]; rw [if_neg h2] at hka; exact hka
    exact ⟨mk p.1 hp2.1 hzr.1, mk p.2 hp2.2 hzr.2⟩
  have hle_k : ∀ a : Fin (C + 15), m5IsCoreIdx C mode a = true → keep a = true := by
    intro a ha; dsimp only [keep, m5Keep, m5IsCoreIdx] at ha ⊢
    by_cases h1 : a.1 < C + 5
    · rw [if_pos h1]
    · rw [if_neg h1] at ha ⊢
      by_cases h2 : a.1 < C + 10
      · rw [dif_pos h2] at ha ⊢; dsimp only [m5Active1]
        cases hm : mode ⟨a.1 - (C + 5), by omega⟩ <;> rw [hm] at ha <;> simp_all
      · rw [dif_neg h2] at ha ⊢; dsimp only [m5Active2]
        cases hm : mode ⟨a.1 - (C + 10), by omega⟩ <;> rw [hm] at ha <;> simp_all
  have hCoreSubT' : ∀ c, ∀ p ∈ m5CoreList C mode (Tz c), p ∈ T' c := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [andT] at hp2
    exact List.mem_filter.mpr ⟨hp1, by simp only [andT]; exact ⟨hle_k p.1 hp2.1, hle_k p.2 hp2.2⟩⟩
  have hphi_z : ∀ r : Fin 5, phi ⟨C + r.1, by omega⟩ = zs r := λ r ↦ by
    dsimp only [phi, m5Phi]; rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; dsimp only; omega
  have hcs_mode : ∀ i : Fin 5,
      match mode i with
      | .sw2Pair u v =>
        u ≠ v ∧ μ u i = true ∧ (fins 5).countP (λ k ↦ μ u k) = 1 ∧
        μ v i = true ∧ (fins 5).countP (λ k ↦ μ v k) = 1 ∧
        (B i ∩ Κ).card = 3
      | .sw3Opt1 u =>
        μ u i = true ∧ (fins 5).countP (λ k ↦ μ u k) = 1 ∧
        (B i ∩ Κ).card = 3
      | .opt2 => (B i ∩ Κ).card = 3
      | .opt1 => (B i ∩ Κ).card = 4 := by
    intro i
    have hm := allT.mp hMode i (memFins i)
    cases hmi : mode i with
    | sw2Pair u v =>
      rw [hmi] at hm; simp only [andT, bne_iff_ne, beq_iff_eq] at hm
      exact ⟨hm.1.1.1.1.1.1.1.1.1.1, hm.1.1.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.1.1.2,
             hm.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.2, by rw [hcoreSize i]; exact hm.1.1.1.1.1.2⟩
    | sw3Opt1 u =>
      rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm
      exact ⟨hm.1.1.1.1.1.1, hm.1.1.1.1.1.2, by rw [hcoreSize i]; exact hm.1.1.1.1.2⟩
    | opt2 =>
      rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm
      rw [hcoreSize i]; exact hm.1.1
    | opt1 =>
      rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm
      rw [hcoreSize i]; exact hm.1.1
  have hsd_card : ∀ i : Fin 5, (B i \ Κ).card + (B i ∩ Κ).card = (B i).card :=
    λ i ↦ partC (B i) Κ
  have hΦ : ∀ a : Fin (C + 15), valid a = true → ∀ i : Fin 5,
      m5Mask C μ a i = true ↔ phi a ∈ B i := by
    intro a hva i
    dsimp only [m5Mask, phi, m5Phi, valid, m5Valid] at hva ⊢
    by_cases h1 : a.1 < C
    · rw [dif_pos h1, dif_pos h1]; exact hμ ⟨a.1, h1⟩ i
    · by_cases h2 : a.1 < C + 5
      · rw [if_neg h1, if_pos h2] at hva
        rw [dif_neg h1, if_pos h2, dif_neg h1, dif_pos h2]
        have hlt : a.1 < C + z.1 := of_decide_eq_true hva
        simp [hzZ ⟨a.1 - C, by omega⟩ (by dsimp; omega) i]
      · by_cases h3 : a.1 < C + 10
        · rw [if_neg h1, if_neg h2, dif_pos h3] at hva
          rw [dif_neg h1, if_neg h2, if_pos h3, dif_neg h1, dif_neg h2, dif_pos h3]
          set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
          have hj_eq : (a.1 - (C + 5) == i.1) = true ↔ j = i := by simp only [beq_iff_eq, Fin.ext_iff, j]
          rw [hj_eq]
          have hcm := hcs_mode j
          cases hmj : mode j with
          | sw2Pair u v =>
            rw [hmj] at hcm; dsimp only at hcm ⊢
            split_ifs with h45
            · have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · exact ⟨λ h ↦ h ▸ (hμ u j).mp hcm.2.1, λ h ↦ by
                by_contra hji
                have hf := (countP_fin5_eq_one_iff (μ u) j hcm.2.1).mp hcm.2.2.1 i (Ne.symm hji)
                rw [(hμ u i).mpr h] at hf; cases hf⟩
          | sw3Opt1 u =>
            rw [hmj] at hcm; dsimp only at hcm ⊢
            split_ifs with h45
            · have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · exact ⟨λ h ↦ h ▸ (hμ u j).mp hcm.1, λ h ↦ by
                by_contra hji
                have hf := (countP_fin5_eq_one_iff (μ u) j hcm.1).mp hcm.2.1 i (Ne.symm hji)
                rw [(hμ u i).mpr h] at hf; cases hf⟩
          | opt2 =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hva; rw [hmj] at hva
            simp only [orT, beq_iff_eq] at hva
            have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
            have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
            exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
          | opt1 =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hva; rw [hmj] at hva
            simp only [beq_iff_eq] at hva
            have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
            have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
            exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
        · rw [if_neg h1, if_neg h2, dif_neg h3] at hva
          rw [dif_neg h1, if_neg h2, if_neg h3, dif_neg h1, dif_neg h2, dif_neg h3]
          set j : Fin 5 := ⟨a.1 - (C + 10), by omega⟩
          have hj_eq : (a.1 - (C + 10) == i.1) = true ↔ j = i := by simp only [beq_iff_eq, Fin.ext_iff, j]
          rw [hj_eq]
          have hcm := hcs_mode j
          cases hmj : mode j with
          | sw2Pair u v =>
            rw [hmj] at hcm; dsimp only at hcm ⊢
            by_cases h4 : (B j).card = 4
            · rw [if_pos h4]
              have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · by_cases h5 : (B j).card = 5
              · rw [if_neg h4, if_pos h5]
                have ⟨hx2m, _⟩ := m5X2_spec hCpos B κ j (by have := hsd_card j; dsimp only [Κ] at *; omega)
                have ⟨hmem, hnot⟩ := hx_only j (m5X2 hCpos B κ j) hx2m
                exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
              · rw [if_neg h4, if_neg h5]
                exact ⟨λ h ↦ h ▸ (hμ v j).mp hcm.2.2.2.1, λ h ↦ by
                  by_contra hji
                  have hf := (countP_fin5_eq_one_iff (μ v) j hcm.2.2.2.1).mp hcm.2.2.2.2.1 i (Ne.symm hji)
                  rw [(hμ v i).mpr h] at hf; cases hf⟩
          | sw3Opt1 u =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hva; rw [hmj] at hva
            simp only [orT, beq_iff_eq] at hva
            by_cases h4 : (B j).card = 4
            · rw [if_pos h4]
              have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · rw [if_neg h4]
              have h5 : (B j).card = 5 := by omega
              have ⟨hx2m, _⟩ := m5X2_spec hCpos B κ j (by have := hsd_card j; dsimp only [Κ] at *; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X2 hCpos B κ j) hx2m
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
          | opt2 =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hva; rw [hmj] at hva
            simp only [orT, beq_iff_eq] at hva
            by_cases h4 : (B j).card = 4
            · rw [if_pos h4]
              have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B κ j) (m5X1_spec hCpos B κ j hne)
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · rw [if_neg h4]
              have h5 : (B j).card = 5 := by omega
              have ⟨hx2m, _⟩ := m5X2_spec hCpos B κ j (by have := hsd_card j; dsimp only [Κ] at *; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X2 hCpos B κ j) hx2m
              exact ⟨λ h ↦ h ▸ hmem, λ h ↦ by by_contra hji; exact hnot i (Ne.symm hji) h⟩
          | opt1 =>
            dsimp only [m5Active2] at hva; rw [hmj] at hva; cases hva
  have hphi_in_some_B : ∀ a : Fin (C + 15), valid a = true →
      (a.1 < C ∨ C + 5 ≤ a.1) → ∃ i : Fin 5, phi a ∈ B i := by
    intro a hva hor
    rcases hor with h1 | h2
    · have ⟨i, hi⟩ := hcore_in_some_B ⟨a.1, h1⟩
      exact ⟨i, by dsimp only [phi, m5Phi]; rw [dif_pos h1]; exact hi⟩
    · by_cases h3 : a.1 < C + 10
      · set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
        refine ⟨j, (hΦ a hva j).mp ?_⟩
        dsimp only [m5Mask]; rw [dif_neg (by omega), if_neg (by omega), if_pos h3]; simp [j]
      · set j : Fin 5 := ⟨a.1 - (C + 10), by omega⟩
        refine ⟨j, (hΦ a hva j).mp ?_⟩
        dsimp only [m5Mask]; rw [dif_neg (by omega), if_neg (by omega), if_neg h3]; simp [j]
  have hneRel : ∀ a b : Fin (C + 15),
      (valid a && valid b && m5Ne C mode a b) = true → phi a ≠ phi b := by
    intro a b hab
    simp only [andT] at hab
    obtain ⟨⟨hva, hvb⟩, hne⟩ := hab
    unfold m5Ne at hne
    simp only [andT, bne_iff_ne] at hne
    have ⟨hne_ab, hmode_ne⟩ := hne
    by_cases haZ : C ≤ a.1 ∧ a.1 < C + 5
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · have hva' : a.1 < C + z.1 := by
          dsimp only [valid, m5Valid] at hva; rw [if_neg (by omega), if_pos haZ.2] at hva; exact of_decide_eq_true hva
        have hvb' : b.1 < C + z.1 := by
          dsimp only [valid, m5Valid] at hvb; rw [if_neg (by omega), if_pos hbZ.2] at hvb; exact of_decide_eq_true hvb
        dsimp only [phi, m5Phi]; rw [dif_neg (by omega), dif_pos haZ.2, dif_neg (by omega), dif_pos hbZ.2]
        exact hzne ⟨a.1 - C, by omega⟩ ⟨b.1 - C, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (λ h ↦ hne_ab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · have ⟨i, hi⟩ := hphi_in_some_B b hvb (by omega)
        have ha_not : phi a ∉ B i := (hΦ a hva i).not.mp (by
          dsimp only [m5Mask]; rw [dif_neg (by omega), if_pos haZ.2]; simp)
        exact λ h ↦ ha_not (h ▸ hi)
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · have ⟨i, hi⟩ := hphi_in_some_B a hva (by omega)
        have hb_not : phi b ∉ B i := (hΦ b hvb i).not.mp (by
          dsimp only [m5Mask]; rw [dif_neg (by omega), if_pos hbZ.2]; simp)
        exact λ h ↦ hb_not (h ▸ hi)
      · have hcore_vs_extra : ∀ (cIdx : Fin C) (eIdx : Fin (C + 15)),
            C + 5 ≤ eIdx.1 → valid eIdx = true →
            (∀ i : Fin 5,
              let s1 := C + 5 + i.1; let s2 := C + 10 + i.1
              let badPair (x y : ℕ) : Bool := (cIdx.1 == x && eIdx.1 == y) || (eIdx.1 == x && cIdx.1 == y)
              (match mode i with
              | .sw2Pair u v => !(badPair u.1 s1 || badPair v.1 s2 || badPair s1 s2)
              | .sw3Opt1 u => !(badPair u.1 s1 || badPair s1 s2)
              | .opt2 => !(badPair s1 s2)
              | .opt1 => true) = true) →
            κ cIdx ≠ phi eIdx := by
          intro cIdx eIdx he hve hno
          dsimp only [phi, m5Phi, valid, m5Valid] at hve ⊢
          rw [if_neg (by omega), if_neg (by omega)] at hve
          rw [dif_neg (by omega), dif_neg (by omega)]
          by_cases h3 : eIdx.1 < C + 10
          · rw [dif_pos h3] at hve; rw [dif_pos h3]
            set j : Fin 5 := ⟨eIdx.1 - (C + 5), by omega⟩
            have hcm := hcs_mode j
            have hnoj := hno j
            have heval : eIdx.1 = C + 5 + j.1 := by dsimp [j]; omega
            cases hmj : mode j with
            | sw2Pair u v =>
              rw [hmj] at hcm hnoj; dsimp only at hcm hnoj ⊢
              split_ifs with h45
              · have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
                intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
              · intro h; have heq : cIdx = u := hCoreInj h
                have hcval : cIdx.1 = u.1 := congrArg Fin.val heq
                simp [hcval, heval] at hnoj
            | sw3Opt1 u =>
              rw [hmj] at hcm hnoj; dsimp only at hcm hnoj ⊢
              split_ifs with h45
              · have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
                intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
              · intro h; have heq : cIdx = u := hCoreInj h
                have hcval : cIdx.1 = u.1 := congrArg Fin.val heq
                simp [hcval, heval] at hnoj
            | opt2 =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hve; rw [hmj] at hve
              simp only [orT, beq_iff_eq] at hve
              have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
            | opt1 =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hve; rw [hmj] at hve
              simp only [beq_iff_eq] at hve
              have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
              intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
          · rw [dif_neg h3] at hve; rw [dif_neg h3]
            set j : Fin 5 := ⟨eIdx.1 - (C + 10), by omega⟩
            have hcm := hcs_mode j
            have hnoj := hno j
            have heval : eIdx.1 = C + 10 + j.1 := by dsimp [j]; omega
            cases hmj : mode j with
            | sw2Pair u v =>
              rw [hmj] at hcm hnoj; dsimp only at hcm hnoj ⊢
              by_cases h4 : (B j).card = 4
              · rw [if_pos h4]
                have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
                intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
              · by_cases h5 : (B j).card = 5
                · rw [if_neg h4, if_pos h5]
                  have ⟨hx2m, _⟩ := m5X2_spec hCpos B κ j (by have := hsd_card j; dsimp only [Κ] at *; omega)
                  intro h; exact (mDiff.mp hx2m).2 (h ▸ imgMem κ (inU cIdx))
                · rw [if_neg h4, if_neg h5]
                  intro h; have heq : cIdx = v := hCoreInj h
                  have hcval : cIdx.1 = v.1 := congrArg Fin.val heq
                  simp [hcval, heval] at hnoj
            | sw3Opt1 u =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hve; rw [hmj] at hve
              simp only [orT, beq_iff_eq] at hve
              by_cases h4 : (B j).card = 4
              · rw [if_pos h4]
                have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
                intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
              · rw [if_neg h4]
                have h5 : (B j).card = 5 := by omega
                have ⟨hx2m, _⟩ := m5X2_spec hCpos B κ j (by have := hsd_card j; dsimp only [Κ] at *; omega)
                intro h; exact (mDiff.mp hx2m).2 (h ▸ imgMem κ (inU cIdx))
            | opt2 =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hve; rw [hmj] at hve
              simp only [orT, beq_iff_eq] at hve
              by_cases h4 : (B j).card = 4
              · rw [if_pos h4]
                have hne : (B j \ Κ).Nonempty := posC.mp (by have := hsd_card j; omega)
                intro h; exact (mDiff.mp (m5X1_spec hCpos B κ j hne)).2 (h ▸ imgMem κ (inU cIdx))
              · rw [if_neg h4]
                have h5 : (B j).card = 5 := by omega
                have ⟨hx2m, _⟩ := m5X2_spec hCpos B κ j (by have := hsd_card j; dsimp only [Κ] at *; omega)
                intro h; exact (mDiff.mp hx2m).2 (h ▸ imgMem κ (inU cIdx))
            | opt1 =>
              dsimp only [m5Active2] at hve; rw [hmj] at hve; cases hve
        by_cases haC : a.1 < C
        · by_cases hbC : b.1 < C
          · dsimp only [phi, m5Phi]; rw [dif_pos haC, dif_pos hbC]
            intro h; exact hne_ab (Fin.ext (congrArg (λ x : Fin C => x.1) (hCoreInj h)))
          · rw [show phi a = κ ⟨a.1, haC⟩ by dsimp only [phi, m5Phi]; rw [dif_pos haC]]
            exact hcore_vs_extra ⟨a.1, haC⟩ b (by omega) hvb (λ i ↦ allT.mp hmode_ne i (memFins i))
        · by_cases hbC : b.1 < C
          · rw [show phi b = κ ⟨b.1, hbC⟩ by dsimp only [phi, m5Phi]; rw [dif_pos hbC]]
            refine (hcore_vs_extra ⟨b.1, hbC⟩ a (by omega) hva (λ i ↦ ?_)).symm
            have hi := allT.mp hmode_ne i (memFins i)
            cases hmi : mode i
            · rw [hmi] at hi; dsimp only at hi ⊢; rw [m5_badPair_symm b.1 a.1, m5_badPair_symm b.1 a.1, m5_badPair_symm b.1 a.1]; exact hi
            · rw [hmi] at hi; dsimp only at hi ⊢; rw [m5_badPair_symm b.1 a.1, m5_badPair_symm b.1 a.1]; exact hi
            · rw [hmi] at hi; dsimp only at hi ⊢; rw [m5_badPair_symm b.1 a.1]; exact hi
            · rfl
          · let blk (x : Fin (C + 15)) : Fin 5 :=
              if h : x.1 < C + 10 then ⟨x.1 - (C + 5), by omega⟩ else ⟨x.1 - (C + 10), by omega⟩
            have hblk_mem : ∀ x : Fin (C + 15), C + 5 ≤ x.1 → valid x = true → phi x ∈ B (blk x) := by
              intro x hx hvx; refine (hΦ x hvx (blk x)).mp ?_
              dsimp only [m5Mask, blk]; rw [dif_neg (by omega), if_neg (by omega)]
              by_cases hlt : x.1 < C + 10 <;> simp [hlt]
            have hblk_not : ∀ x : Fin (C + 15), C + 5 ≤ x.1 → valid x = true → ∀ j : Fin 5, j ≠ blk x → phi x ∉ B j := by
              intro x hx hvx j hj; refine (hΦ x hvx j).not.mp ?_
              dsimp only [m5Mask, blk] at hj ⊢; rw [dif_neg (by omega), if_neg (by omega)]
              by_cases hlt : x.1 < C + 10
              · rw [dif_pos hlt] at hj; rw [if_pos hlt]; simp only [beq_iff_eq]
                intro heq; exact hj (Fin.ext heq.symm)
              · rw [dif_neg hlt] at hj; rw [if_neg hlt]; simp only [beq_iff_eq]
                intro heq; exact hj (Fin.ext heq.symm)
            by_cases hbe : blk a = blk b
            · set i : Fin 5 := blk a
              have hi := allT.mp hmode_ne i (memFins i)
              have hpair : (a.1 = C + 5 + i.1 ∧ b.1 = C + 10 + i.1) ∨ (b.1 = C + 5 + i.1 ∧ a.1 = C + 10 + i.1) := by
                have ha15 := a.2; have hb15 := b.2
                dsimp only [i, blk] at hbe ⊢
                by_cases h1 : a.1 < C + 10 <;> by_cases h2 : b.1 < C + 10
                · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe
                  exact (hne_ab (Fin.ext (by omega))).elim
                · left; simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe ⊢; omega
                · right; simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe ⊢; omega
                · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe
                  exact (hne_ab (Fin.ext (by omega))).elim
              cases hmi : mode i with
              | opt1 =>
                rcases hpair with ⟨_, hb10⟩ | ⟨_, ha10⟩
                · dsimp only [valid, m5Valid] at hvb; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)] at hvb
                  have hj_eq : (⟨b.1 - (C + 10), by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
                  rw [hj_eq] at hvb; dsimp only [m5Active2] at hvb; rw [hmi] at hvb; cases hvb
                · dsimp only [valid, m5Valid] at hva; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)] at hva
                  have hj_eq : (⟨a.1 - (C + 10), by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
                  rw [hj_eq] at hva; dsimp only [m5Active2] at hva; rw [hmi] at hva; cases hva
              | sw2Pair u v =>
                rw [hmi] at hi; dsimp only at hi
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
              | sw3Opt1 u =>
                rw [hmi] at hi; dsimp only at hi
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
              | opt2 =>
                rw [hmi] at hi; dsimp only at hi
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
            · exact λ h ↦ hblk_not b (by omega) hvb (blk a) hbe (h ▸ hblk_mem a (by omega) hva)
  have hgoodEdge : ∀ a b : Fin (C + 15),
      (valid a && valid b && m5Good C μ a b) = true →
      ∀ X ∈ ℋ, ¬ (phi a ∈ X ∧ phi b ∈ X) := by
    intro a b hab X hX hboth
    simp only [andT] at hab
    obtain ⟨⟨hva, hvb⟩, hgood⟩ := hab
    obtain ⟨i, _, rfl⟩ := mImg.mp hX
    have hgi := allT.mp hgood i (memFins i)
    simp [(hΦ a hva i).mpr hboth.1, (hΦ b hvb i).mpr hboth.2] at hgi
  have havoidsRel : ∀ c : Fin 5, ∀ a : Fin (C + 15),
      (valid a && m5Avoids C μ c a) = true → phi a ∉ B c := by
    intro c a ha hmem
    simp only [andT] at ha
    have ⟨hva, hav⟩ := ha
    dsimp only [m5Avoids] at hav
    rw [(hΦ a hva c).mpr hmem] at hav; cases hav
  have hchk' := checkIdxTable_sublist_guard hT'sub hT'val hChk
  let F : MatchFamily ℋ B :=
    mfOfIdx ℋ B phi
      (λ a b ↦ valid a && valid b && m5Ne C mode a b) hneRel
      (λ a b ↦ valid a && valid b && m5Good C μ a b) hgoodEdge
      (λ c a ↦ valid a && m5Avoids C μ c a) havoidsRel
      T' hchk'
  have hitκ : ∀ c : Fin 5, ∀ a : Fin (C + 15),
      m5InList C (m5CoreList C mode (Tz c)) a = true → isMatched F c (phi a) := by
    intro c a ha
    have ⟨p, hp, hpa⟩ := anyT.mp ha
    exact isMatched_mfOfIdx_of_any c a (anyT.mpr ⟨p, hCoreSubT' c p hp, hpa⟩)
  have hhit_opt : ∀ c : Fin 5, ∀ a : Fin (C + 15),
      keep a = true → m5InList C (Tz c) a = true →
      (∀ p ∈ Tz c, (p.1.1 = a.1 → m5IsCoreIdx C mode p.2 = true) ∧
        (p.2.1 = a.1 → m5IsCoreIdx C mode p.1 = true)) →
      isMatched F c (phi a) := by
    intro c a hka ha hother
    have ⟨p, hp, hpa⟩ := anyT.mp ha
    have hpT' : p ∈ T' c := by
      apply List.mem_filter.mpr; refine ⟨hp, ?_⟩
      simp only [andT]
      simp only [orT, beq_iff_eq] at hpa
      rcases hpa with h1 | h2
      · exact ⟨h1 ▸ hka, hle_k p.2 ((hother p hp).1 (congrArg Fin.val h1))⟩
      · exact ⟨hle_k p.1 ((hother p hp).2 (congrArg Fin.val h2)), h2 ▸ hka⟩
    exact isMatched_mfOfIdx_of_any c a (anyT.mpr ⟨p, hpT', hpa⟩)
  refine ⟨F, ?_, ?_, hitκ, hhit_opt⟩
  · intro r hr c
    have h1 := allT.mp hZCov r (memFins r)
    simp only [hr, decide_true, notT, falseOr] at h1
    have h2 := allT.mp h1 c (memFins c)
    rw [← hphi_z r]; exact hitκ c ⟨C + r.1, by omega⟩ h2
  · intro c v hvZ hvnotZ hm
    rw [isMatched_mfOfIdx_iff] at hm
    have ⟨p, hp, hpv⟩ := hm
    have hv := hT'val c p hp
    have hnot : ∀ a : Fin (C + 15), valid a = true → phi a ≠ v := by
      intro a hva heq
      by_cases hmid : C ≤ a.1 ∧ a.1 < C + 5
      · have hlt : a.1 < C + z.1 := by
          dsimp only [valid, m5Valid] at hva; rw [if_neg (by omega), if_pos hmid.2] at hva; exact of_decide_eq_true hva
        have hpeq : phi a = zs ⟨a.1 - C, by omega⟩ := by
          dsimp only [phi, m5Phi]; rw [dif_neg (by omega), dif_pos hmid.2]
        exact hvnotZ ⟨a.1 - C, by omega⟩ (by dsimp; omega) (heq.symm.trans hpeq)
      · have ⟨i, hi⟩ := hphi_in_some_B a hva (by omega)
        exact hvZ i (heq ▸ hi)
    rcases hpv with rfl | rfl
    · exact hnot p.1 hv.1 rfl
    · exact hnot p.2 hv.2 rfl

private lemma m5_cov_pair_extra {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (κ : Fin C → Fin n)
    (F : MatchFamily ((Ω : Finset (Fin 5)).image B) B)
    (i : Fin 5) (v : Fin n) (hv_sd : v ∈ B i \ Ω.image κ)
    (hcs3 : (B i ∩ Ω.image κ).card = 3)
    (h45 : (B i).card = 4 ∨ (B i).card = 5)
    (c1 c2 : Fin 5) (hcne : c1 ≠ c2)
    (hm1 : isMatched F c1 (m5X1 hCpos B κ i))
    (hm2 : isMatched F c2 (if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i)) :
    5 ≤ ((B i).card - 1) + cov F v := by
  have hsd : (B i \ Ω.image κ).card + (B i ∩ Ω.image κ).card = (B i).card :=
    partC (B i) (Ω.image κ)
  have hne_sd : (B i \ Ω.image κ).Nonempty := ⟨v, hv_sd⟩
  rcases h45 with h4 | h5
  · have hsd1 : (B i \ Ω.image κ).card = 1 := by omega
    have hv_eq : m5X1 hCpos B κ i = v := by
      have ⟨w, hw⟩ := card_eq_one.mp hsd1
      exact (mOne.mp (hw ▸ m5X1_spec hCpos B κ i hne_sd)).trans
        (mOne.mp (hw ▸ hv_sd)).symm
    rw [if_pos h4, hv_eq] at hm2; rw [hv_eq] at hm1
    have := cov_ge_of_isMatched_two c1 c2 hcne hm1 hm2; omega
  · have hsd2 : (B i \ Ω.image κ).card = 2 := by omega
    have ⟨hx2m, hx2ne⟩ := m5X2_spec hCpos B κ i (by omega)
    rw [if_neg (by omega)] at hm2
    have hpair_eq : B i \ Ω.image κ = {m5X1 hCpos B κ i, m5X2 hCpos B κ i} := by
      symm; apply eq_of_subset_of_card_le
      · intro w hw; simp only [mIns, mOne] at hw
        rcases hw with rfl | rfl
        · exact m5X1_spec hCpos B κ i hne_sd
        · exact hx2m
      · rw [card_pair hx2ne.symm, hsd2]
    rw [hpair_eq] at hv_sd; simp only [mIns, mOne] at hv_sd
    rcases hv_sd with rfl | rfl
    · have := cov_ge_of_isMatched_one c1 hm1; omega
    · have := cov_ge_of_isMatched_one c2 hm2; omega

private lemma solve_m5_pattern_step {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (κ : Fin C → Fin n) (hCoreInj : Inj κ)
    (μ : Fin C → Fin 5 → Bool)
    (hμ : ∀ a : Fin C, ∀ i : Fin 5, μ a i = true ↔ κ a ∈ B i)
    (hκ : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ)
    (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (Tz : Fin 5 → List (Fin (C + 15) × Fin (C + 15)))
    (hTz : m5CheckTable C μ mode z Tz = true)
    (zs : Fin 5 → Fin n)
    (hzZ : ∀ r : Fin 5, r.1 < z.1 → ∀ i : Fin 5, zs r ∉ B i)
    (hzne : ∀ r t : Fin 5, r.1 < z.1 → t.1 < z.1 → r ≠ t → zs r ≠ zs t) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      (∀ r : Fin 5, r.1 < z.1 → ∀ c : Fin 5, isMatched F c (zs r)) ∧
      (∀ c : Fin 5, ∀ v : Fin n, (∀ i : Fin 5, v ∉ B i) →
        (∀ r : Fin 5, r.1 < z.1 → v ≠ zs r) → ¬ isMatched F c v) ∧
      (∀ v : Fin n, (∃ i : Fin 5, v ∈ B i) →
        5 ≤ (∑ i : Fin 5, if v ∈ B i then (B i).card - 1 else 0) + cov F v) := by
  obtain ⟨F, hF_Z, hF_noZ, hitκ, hhit_opt⟩ :=
    m5_build_mf hCpos B κ hCoreInj μ hμ hκ mode z Tz hTz zs hzZ hzne
  refine ⟨F, hF_Z, hF_noZ, ?_⟩
  let Κ : Finset (Fin n) := Ω.image κ
  unfold m5CheckTable at hTz
  simp only [andT] at hTz
  obtain ⟨⟨⟨⟨⟨_hChk, _hZRange⟩, _hZCov⟩, hMode⟩, hCoreDeg⟩, _hAvoid⟩ := hTz
  have hcoreSize : ∀ i : Fin 5, (B i ∩ Κ).card = (fins C).countP (λ a ↦ μ a i) := by
    intro i
    have h1 : B i ∩ Κ = (Ω.filter (λ a : Fin C => μ a i = true)).image κ := by
      ext v; simp only [mBoth, Κ, mImg, inU, true_and, mFilt]
      constructor
      · rintro ⟨hvB, a, rfl⟩; exact ⟨a, (hμ a i).mpr hvB, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(hμ a i).mp ha, a, rfl⟩
    rw [h1, imgC _ hCoreInj, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C).filter _)]
    congr 1; ext a; simp [List.mem_filter]
  have hphi_core : ∀ a : Fin C, m5Phi hCpos B κ mode zs ⟨a.1, by omega⟩ = κ a := λ a ↦ by
    unfold m5Phi; rw [dif_pos a.2]
  have hcs_mode : ∀ i : Fin 5,
      match mode i with
      | .sw2Pair _ _ => (B i ∩ Κ).card = 3
      | .sw3Opt1 _ => (B i ∩ Κ).card = 3
      | .opt2 => (B i ∩ Κ).card = 3
      | .opt1 => (B i ∩ Κ).card = 4 := by
    intro i
    have hm := allT.mp hMode i (memFins i)
    cases hmi : mode i with
    | sw2Pair u v => rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1.1.1.1.2
    | sw3Opt1 u => rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1.1.1.2
    | opt2 => rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1
    | opt1 => rw [hmi] at hm; simp only [andT, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1
  intro v ⟨i, hvi⟩
  by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
  · have ⟨j, hji, hvj⟩ := htwo
    by_cases hthree : ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ v ∈ B k
    · have ⟨k, hki, hkj, hvk⟩ := hthree
      have := sum_deg_five_ge_three_blocks B hB3 v i j k hji.symm hki.symm hkj.symm hvi hvj hvk; omega
    · push Not at hthree
      have hsum2 := sum_deg_five_ge_two_blocks_exact B v i j hji.symm hvi hvj
      by_cases hbig : 4 ≤ (B i).card ∨ 4 ≤ (B j).card
      · have := hB3 i; have := hB3 j; omega
      · have hi3 : (B i).card = 3 := by have := hB3 i; omega
        have hj3 : (B j).card = 3 := by have := hB3 j; omega
        have hvcore : v ∈ Κ := hκ i j hji.symm (mBoth.mpr ⟨hvi, hvj⟩)
        obtain ⟨a, _, rfl⟩ := mImg.mp hvcore
        have hmai : μ a i = true := (hμ a i).mpr hvi
        have hmaj : μ a j = true := (hμ a j).mpr hvj
        have hdeg2 : (fins 5).countP (λ k ↦ μ a k) = 2 :=
          countP_fin5_eq_two_of_only hji.symm hmai hmaj (λ k hki hkj ↦ by
            cases hk : μ a k
            · rfl
            · exact (hthree k hki hkj ((hμ a k).mp hk)).elim)
        have hcsi3 : (fins C).countP (λ b ↦ μ b i) = 3 := by
          rw [← hcoreSize i]; have hcm := hcs_mode i; have hle := monoC (capL (s₁ := B i) (s₂ := Κ))
          cases hmi : mode i <;> rw [hmi] at hcm <;> omega
        have hcsj3 : (fins C).countP (λ b ↦ μ b j) = 3 := by
          rw [← hcoreSize j]; have hcm := hcs_mode j; have hle := monoC (capL (s₁ := B j) (s₂ := Κ))
          cases hmj : mode j <;> rw [hmj] at hcm <;> omega
        have ha_ok := allT.mp hCoreDeg a (memFins a)
        simp only [andT] at ha_ok
        have hd2 := ha_ok.2
        simp only [hdeg2, beq_self_eq_true, notT, falseOr] at hd2
        have hij_ok := allT.mp (allT.mp hd2 i (memFins i)) j (memFins j)
        have hne_ij : (i != j) = true := bne_iff_ne.mpr hji.symm
        simp only [hne_ij, hmai, hmaj, hcsi3, hcsj3, beq_self_eq_true, Bool.and_self, notT, falseOr] at hij_ok
        have hcov1 := cov_ge_of_countP (F := F) (v := κ a)
          (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
          (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
        have h1 := of_decide_eq_true hij_ok
        omega
  · push Not at htwo
    have hge1 := sum_deg_five_ge_one_block B v i hvi
    by_cases h6 : 6 ≤ (B i).card
    · omega
    · have hcm := hcs_mode i
      have hmi_ok := allT.mp hMode i (memFins i)
      by_cases hvcore : v ∈ Κ
      · obtain ⟨a, _, rfl⟩ := mImg.mp hvcore
        have hma : μ a i = true := (hμ a i).mpr hvi
        have hdeg1 : (fins 5).countP (λ k ↦ μ a k) = 1 :=
          (countP_fin5_eq_one_iff (μ a) i hma).mpr (λ j hji ↦ by
            cases hj : μ a j
            · rfl
            · exact (htwo j hji ((hμ a j).mp hj)).elim)
        have ha_ok := allT.mp hCoreDeg a (memFins a)
        simp only [andT] at ha_ok
        have hd1 := ha_ok.1.2
        simp only [hdeg1, beq_self_eq_true, notT, falseOr] at hd1
        have hai := allT.mp hd1 i (memFins i)
        simp only [hma, notT, falseOr] at hai
        cases hmi : mode i with
        | opt2 => rw [hmi] at hai; cases hai
        | opt1 => rw [hmi] at hai; cases hai
        | sw3Opt1 u =>
          rw [hmi] at hai hmi_ok
          have hau : a = u := of_decide_eq_true (by simpa using hai)
          subst hau; simp only [andT] at hmi_ok
          by_cases h3 : (B i).card = 3
          · have hphi_s1 : m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ = κ a := by
              rw [m5Phi_s1, hmi]; dsimp only; rw [if_neg (by omega)]
            have h3c : 3 ≤ (fins 5).countP (λ c ↦
                m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩) :=
              of_decide_eq_true hmi_ok.1.1.2
            have hcov3 := cov_ge_of_countP (F := F) (v := κ a)
              (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                        m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩)
              (λ c hc ↦ by
                rcases (orT _ _).mp hc with h | h
                · rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ h
                · rw [← hphi_s1]; exact hitκ c ⟨C + 5 + i.1, by omega⟩ h)
            omega
          · have h2c : 2 ≤ (fins 5).countP (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩) :=
              of_decide_eq_true hmi_ok.1.1.1.2
            have hcov2 := cov_ge_of_countP (F := F) (v := κ a)
              (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
              (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
            have := hB3 i; omega
        | sw2Pair u v' =>
          rw [hmi] at hai hmi_ok
          simp only [orT, beq_iff_eq] at hai
          simp only [andT] at hmi_ok
          rcases hai with rfl | rfl
          · by_cases h3 : (B i).card = 3
            · have hphi_s1 : m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ = κ a := by
                rw [m5Phi_s1, hmi]; dsimp only; rw [if_neg (by omega)]
              have h3c : 3 ≤ (fins 5).countP (λ c ↦
                  m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                  m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.1.2
              have hcov3 := cov_ge_of_countP (F := F) (v := κ a)
                (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                          m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩)
                (λ c hc ↦ by
                  rcases (orT _ _).mp hc with h | h
                  · rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ h
                  · rw [← hphi_s1]; exact hitκ c ⟨C + 5 + i.1, by omega⟩ h)
              omega
            · have h2c : 2 ≤ (fins 5).countP (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.1.1.1.2
              have hcov2 := cov_ge_of_countP (F := F) (v := κ a)
                (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
                (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
              have := hB3 i; omega
          · by_cases h3 : (B i).card = 3
            · have hphi_s2 : m5Phi hCpos B κ mode zs ⟨C + 10 + i.1, by omega⟩ = κ a := by
                rw [m5Phi_s2, hmi]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
              have h3c : 3 ≤ (fins 5).countP (λ c ↦
                  m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                  m5InList C (m5CoreList C mode (Tz c)) ⟨C + 10 + i.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.2
              have hcov3 := cov_ge_of_countP (F := F) (v := κ a)
                (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                          m5InList C (m5CoreList C mode (Tz c)) ⟨C + 10 + i.1, by omega⟩)
                (λ c hc ↦ by
                  rcases (orT _ _).mp hc with h | h
                  · rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ h
                  · rw [← hphi_s2]; exact hitκ c ⟨C + 10 + i.1, by omega⟩ h)
              omega
            · have h2c : 2 ≤ (fins 5).countP (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.1.1.2
              have hcov2 := cov_ge_of_countP (F := F) (v := κ a)
                (λ c ↦ m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
                (λ c hc ↦ by rw [← hphi_core a]; exact hitκ c ⟨a.1, by omega⟩ hc)
              have := hB3 i; omega
      · have hv_sd : v ∈ B i \ Κ := mDiff.mpr ⟨hvi, hvcore⟩
        have hne_sd : (B i \ Κ).Nonempty := ⟨v, hv_sd⟩
        have hpos_sd : 1 ≤ (B i \ Κ).card := posC.mpr hne_sd
        have hsd := partC (B i) Κ
        cases hmi : mode i with
        | opt1 =>
          rw [hmi] at hcm hmi_ok
          have hcard5 : (B i).card = 5 := by omega
          have hsd1 : (B i \ Κ).card = 1 := by omega
          have hv_eq_x1 : m5X1 hCpos B κ i = v := by
            have ⟨w, hw⟩ := card_eq_one.mp hsd1
            exact (mOne.mp (hw ▸ m5X1_spec hCpos B κ i hne_sd)).trans
              (mOne.mp (hw ▸ hv_sd)).symm
          have hphi_s1 : m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ = v := by
            rw [m5Phi_s1, hmi]; exact hv_eq_x1
          simp only [andT] at hmi_ok
          have ⟨c, _, hc⟩ := anyT.mp hmi_ok.1.2
          have hka : m5Keep B mode ⟨C + 5 + i.1, by omega⟩ = true := by
            rw [m5Keep_s1]; unfold m5Active1; rw [hmi]; simp [hcard5]
          have hm := hhit_opt c ⟨C + 5 + i.1, by omega⟩ hka hc (λ p hp ↦ by
            have hpp := allT.mp (allT.mp hmi_ok.2 c (memFins c)) p hp
            simp only [andT, orT, negT] at hpp
            refine ⟨λ h1 ↦ ?_, λ h2 ↦ ?_⟩
            · rcases hpp.1.1.1 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.1.1.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          rw [hphi_s1] at hm
          have := cov_ge_of_isMatched_one c hm; omega
        | sw2Pair u v' =>
          rw [hmi] at hcm hmi_ok
          have h45 : (B i).card = 4 ∨ (B i).card = 5 := by omega
          simp only [andT] at hmi_ok
          have ⟨c1, _, hc1⟩ := anyT.mp hmi_ok.2
          have ⟨c2, _, hc2⟩ := anyT.mp hc1
          simp only [andT, bne_iff_ne] at hc2
          have hm1 := hitκ c1 ⟨C + 5 + i.1, by omega⟩ hc2.1.2
          have hm2 := hitκ c2 ⟨C + 10 + i.1, by omega⟩ hc2.2
          have hphi_s1 : m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ = m5X1 hCpos B κ i := by
            rw [m5Phi_s1, hmi]; dsimp only; rw [if_pos h45]
          have hphi_s2 : m5Phi hCpos B κ mode zs ⟨C + 10 + i.1, by omega⟩ =
              (if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i) := by
            rw [m5Phi_s2, hmi]; dsimp only
            rcases h45 with h4 | h5
            · rw [if_pos h4, if_pos h4]
            · rw [if_neg (by omega), if_pos h5, if_neg (by omega)]
          rw [hphi_s1] at hm1; rw [hphi_s2] at hm2
          have := m5_cov_pair_extra hCpos B κ F i v hv_sd hcm h45 c1 c2 hc2.1.1 hm1 hm2; omega
        | sw3Opt1 u =>
          rw [hmi] at hcm hmi_ok
          have h45 : (B i).card = 4 ∨ (B i).card = 5 := by omega
          simp only [andT] at hmi_ok
          have ⟨c1, _, hc1⟩ := anyT.mp hmi_ok.1.2
          have ⟨c2, _, hc2⟩ := anyT.mp hc1
          simp only [andT, bne_iff_ne] at hc2
          have hm1 := hitκ c1 ⟨C + 5 + i.1, by omega⟩ hc2.1.2
          have hka2 : m5Keep B mode ⟨C + 10 + i.1, by omega⟩ = true := by
            rw [m5Keep_s2]; unfold m5Active2; rw [hmi]; simp [h45]
          have hm2 := hhit_opt c2 ⟨C + 10 + i.1, by omega⟩ hka2 hc2.2 (λ p hp ↦ by
            have hpp := allT.mp (allT.mp hmi_ok.2 c2 (memFins c2)) p hp
            simp only [andT, orT, negT] at hpp
            refine ⟨λ h1 ↦ ?_, λ h2 ↦ ?_⟩
            · rcases hpp.1 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          have hphi_s1 : m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ = m5X1 hCpos B κ i := by
            rw [m5Phi_s1, hmi]; dsimp only; rw [if_pos h45]
          have hphi_s2 : m5Phi hCpos B κ mode zs ⟨C + 10 + i.1, by omega⟩ =
              (if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i) := by
            rw [m5Phi_s2, hmi]
          rw [hphi_s1] at hm1; rw [hphi_s2] at hm2
          have := m5_cov_pair_extra hCpos B κ F i v hv_sd hcm h45 c1 c2 hc2.1.1 hm1 hm2; omega
        | opt2 =>
          rw [hmi] at hcm hmi_ok
          have h45 : (B i).card = 4 ∨ (B i).card = 5 := by omega
          simp only [andT] at hmi_ok
          have ⟨c1, _, hc1⟩ := anyT.mp hmi_ok.1.2
          have ⟨c2, _, hc2⟩ := anyT.mp hc1
          simp only [andT, bne_iff_ne] at hc2
          have hka1 : m5Keep B mode ⟨C + 5 + i.1, by omega⟩ = true := by
            rw [m5Keep_s1]; unfold m5Active1; rw [hmi]; simp [h45]
          have hka2 : m5Keep B mode ⟨C + 10 + i.1, by omega⟩ = true := by
            rw [m5Keep_s2]; unfold m5Active2; rw [hmi]; simp [h45]
          have hm1 := hhit_opt c1 ⟨C + 5 + i.1, by omega⟩ hka1 hc2.1.2 (λ p hp ↦ by
            have hpp := allT.mp (allT.mp hmi_ok.2 c1 (memFins c1)) p hp
            simp only [andT, orT, negT] at hpp
            refine ⟨λ h1 ↦ ?_, λ h2 ↦ ?_⟩
            · rcases hpp.1.1.1 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.1.1.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          have hm2 := hhit_opt c2 ⟨C + 10 + i.1, by omega⟩ hka2 hc2.2 (λ p hp ↦ by
            have hpp := allT.mp (allT.mp hmi_ok.2 c2 (memFins c2)) p hp
            simp only [andT, orT, negT] at hpp
            refine ⟨λ h1 ↦ ?_, λ h2 ↦ ?_⟩
            · rcases hpp.1.2 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          have hphi_s1 : m5Phi hCpos B κ mode zs ⟨C + 5 + i.1, by omega⟩ = m5X1 hCpos B κ i := by
            rw [m5Phi_s1, hmi]
          have hphi_s2 : m5Phi hCpos B κ mode zs ⟨C + 10 + i.1, by omega⟩ =
              (if (B i).card = 4 then m5X1 hCpos B κ i else m5X2 hCpos B κ i) := by
            rw [m5Phi_s2, hmi]
          rw [hphi_s1] at hm1; rw [hphi_s2] at hm2
          have := m5_cov_pair_extra hCpos B κ F i v hv_sd hcm h45 c1 c2 hc2.1.1 hm1 hm2; omega

lemma solve_m5_pattern {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (κ : Fin C → Fin n) (hCoreInj : Inj κ)
    (μ : Fin C → Fin 5 → Bool)
    (hμ : ∀ a : Fin C, ∀ i : Fin 5, μ a i = true ↔ κ a ∈ B i)
    (hκ : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ)
    (mode : Fin 5 → M5Mode C)
    (T : Fin 6 → Fin 5 → List (Fin (C + 15) × Fin (C + 15)))
    (hAll : m5CheckAll C μ mode T = true) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  let ℋ := (Ω : Finset (Fin 5)).image B
  let V_S : Finset (Fin n) := B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4
  let Z : Finset (Fin n) := Ω \ V_S
  have hZB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i hvi
    apply (mDiff.mp hv).2; dsimp only [V_S]
    fin_cases i
    · exact inL _ (inL _ (inL _ (inL _ hvi)))
    · exact inL _ (inL _ (inL _ (inR _ hvi)))
    · exact inL _ (inL _ (inR _ hvi))
    · exact inL _ (inR _ hvi)
    · exact inR _ hvi
  have hVS_or_Z : ∀ v : Fin n, v ∈ Z ∨ ∃ i : Fin 5, v ∈ B i := by
    intro v
    by_cases hv : v ∈ V_S
    · right; dsimp only [V_S] at hv; simp only [mOr] at hv
      rcases hv with (((h | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    · exact Or.inl (mDiff.mpr ⟨inU v, hv⟩)
  have hdummyW : ∃ w : Fin 5 → Fin n, (∀ c, w c ∉ Z) ∧ (∀ c, w c ∉ B c) := by
    have hT0 := allT.mp hAll 0 (memFins 0)
    unfold m5CheckTable at hT0
    simp only [andT] at hT0
    have hCoreDeg := hT0.1.2
    have hAv := hT0.2
    have hex : ∀ c : Fin 5, ∃ v : Fin n, v ∉ Z ∧ v ∉ B c := by
      intro c
      have hc := allT.mp hAv c (memFins c)
      have ⟨a, _, ha⟩ := anyT.mp hc
      refine ⟨κ a, ?_, ?_⟩
      · intro hZ
        have hda := allT.mp hCoreDeg a (memFins a)
        simp only [andT] at hda
        have ⟨i, hi⟩ := (countP_fin5_pos_iff (μ a)).mp (of_decide_eq_true hda.1.1)
        exact hZB (κ a) hZ i ((hμ a i).mp hi)
      · intro hBc
        dsimp only [m5Avoids, m5Mask] at ha
        rw [dif_pos a.2, (hμ a c).mpr hBc] at ha; cases ha
    exact ⟨λ c ↦ (hex c).choose, λ c ↦ (hex c).choose_spec.1, λ c ↦ (hex c).choose_spec.2⟩
  by_cases hz5 : Z.card ≤ 5
  · have ⟨zs, hzs_mem, hzs_ne, hzs_surj⟩ := exists_enum_le_five Z (κ ⟨0, hCpos⟩) hz5
    let zf : Fin 6 := ⟨Z.card, by omega⟩
    have hTz := allT.mp hAll zf (memFins zf)
    have ⟨F, hF_Z, _, hF_VS⟩ := solve_m5_pattern_step hCpos B hB3 κ hCoreInj μ hμ
      hκ mode zf (T zf) hTz zs (λ r hr ↦ hZB (zs r) (hzs_mem r hr)) hzs_ne
    refine ⟨F, λ v ↦ ?_⟩
    rw [sum_deg_five B injB v]
    rcases hVS_or_Z v with hvZ | hvVS
    · obtain ⟨r, hr, rfl⟩ := hzs_surj v hvZ
      have hcov : cov F (zs r) = 5 := cov_eq_m_of_forall (hF_Z r hr)
      omega
    · exact hF_VS v hvVS
  · have ⟨w, hw_notZ, hw_notB⟩ := hdummyW
    by_cases heven : Z.card % 2 = 0
    · have hT0 := allT.mp hAll 0 (memFins 0)
      have ⟨F0, _, hF0_noZ, hF0_VS⟩ := solve_m5_pattern_step hCpos B hB3 κ hCoreInj μ hμ
        hκ mode 0 (T 0) hT0 (λ _ ↦ κ ⟨0, hCpos⟩) (λ _ h ↦ by omega) (λ _ _ h ↦ by omega)
      have hZ_disj_B : ∀ X ∈ ℋ, Disjoint Z X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mImg.mp hX
        exact disjL.mpr (λ v hv ↦ hZB v hv i)
      have hZ_disj_S : ∀ c : Fin 5, Disjoint Z (B c) := λ c ↦
        disjL.mpr (λ v hv ↦ hZB v hv c)
      have hbig : (Z.card % 2 = 1 ∧ 5 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 5 + 1 ≤ Z.card) := Or.inr ⟨heven, by omega⟩
      have ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily ℋ B Z hZ_disj_B hZ_disj_S w hw_notZ hw_notB hbig
      have hdisj : ∀ c : Fin 5, ∀ v : Fin n, ¬ (isMatched F0 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ : v ∈ Z
        · exact hF0_noZ c v (hZB v hvZ) (λ _ h ↦ by omega) h1
        · have := (hFZ_only c v hvZ h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 5, Disjoint (F0.M c₁) (FZ.M c₂) := λ c₁ c₂ ↦
        disjL.mpr (λ e he1 he2 ↦ by
          have ⟨x, hx, hxZ⟩ := hFZ_hit c₂ e he2
          exact hF0_noZ c₁ x (hZB x hxZ) (λ _ h ↦ by omega) ⟨e, he1, hx⟩)
      refine ⟨unionMF F0 FZ hdisj hedisj, λ v ↦ ?_⟩
      rw [sum_deg_five B injB v]
      rcases hVS_or_Z v with hvZ | hvVS
      · have hcov : cov (unionMF F0 FZ hdisj hedisj) v = 5 :=
          cov_eq_m_of_forall (λ c ↦ (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inr (hFZ_cov v hvZ c)))
        omega
      · have hmono : cov F0 v ≤ cov (unionMF F0 FZ hdisj hedisj) v := by
          unfold cov; apply monoC; intro c hc
          simp only [mFilt, inU, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF0_VS v hvVS; omega
    · have ⟨z0, hz0⟩ := posC.mp (by omega : 0 < Z.card)
      let Z' : Finset (Fin n) := Z.erase z0
      have hZ'card : Z'.card = Z.card - 1 := card_erase_of_mem hz0
      have hZ'even : Z'.card % 2 = 0 := by omega
      have hT1 := allT.mp hAll 1 (memFins 1)
      let zs1 : Fin 5 → Fin n := λ _ ↦ z0
      have ⟨F1, hF1_z0, hF1_noZ', hF1_VS⟩ := solve_m5_pattern_step hCpos B hB3 κ hCoreInj μ hμ
        hκ mode 1 (T 1) hT1 zs1 (λ _ _ ↦ hZB z0 hz0) (λ r t hr ht hne ↦ by
          have : r = t := Fin.ext (by omega); exact (hne this).elim)
      have hZ'_disj_B : ∀ X ∈ ℋ, Disjoint Z' X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mImg.mp hX
        exact disjL.mpr (λ v hv ↦ hZB v (ofErase hv) i)
      have hZ'_disj_S : ∀ c : Fin 5, Disjoint Z' (B c) := λ c ↦
        disjL.mpr (λ v hv ↦ hZB v (ofErase hv) c)
      have hw_notZ' : ∀ c, w c ∉ Z' := λ c h ↦ hw_notZ c (ofErase h)
      have hbig : (Z'.card % 2 = 1 ∧ 5 ≤ Z'.card) ∨ (Z'.card % 2 = 0 ∧ 5 + 1 ≤ Z'.card) := Or.inr ⟨hZ'even, by omega⟩
      have ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily ℋ B Z' hZ'_disj_B hZ'_disj_S w hw_notZ' hw_notB hbig
      have hdisj : ∀ c : Fin 5, ∀ v : Fin n, ¬ (isMatched F1 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ' : v ∈ Z'
        · exact hF1_noZ' c v (hZB v (ofErase hvZ'))
            (λ r _ ↦ (mErase.mp hvZ').1) h1
        · have := (hFZ_only c v hvZ' h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 5, Disjoint (F1.M c₁) (FZ.M c₂) := λ c₁ c₂ ↦
        disjL.mpr (λ e he1 he2 ↦ by
          have ⟨x, hx, hxZ'⟩ := hFZ_hit c₂ e he2
          exact hF1_noZ' c₁ x (hZB x (ofErase hxZ'))
            (λ r _ ↦ (mErase.mp hxZ').1) ⟨e, he1, hx⟩)
      refine ⟨unionMF F1 FZ hdisj hedisj, λ v ↦ ?_⟩
      rw [sum_deg_five B injB v]
      rcases hVS_or_Z v with hvZ | hvVS
      · by_cases hv0 : v = z0
        · subst hv0
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 5 :=
            cov_eq_m_of_forall (λ c ↦ (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inl (hF1_z0 0 (by simp) c)))
          omega
        · have hvZ' : v ∈ Z' := mErase.mpr ⟨hv0, hvZ⟩
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 5 :=
            cov_eq_m_of_forall (λ c ↦ (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inr (hFZ_cov v hvZ' c)))
          omega
      · have hmono : cov F1 v ≤ cov (unionMF F1 FZ hdisj hedisj) v := by
          unfold cov; apply monoC; intro c hc
          simp only [mFilt, inU, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF1_VS v hvVS; omega

end PatternEngine

section PatternTables

def maskOf {n : ℕ} (bits : Fin n → ℕ) (a : Fin n) (i : Fin 5) :=
  (bits a >>> i.1) % 2 == 1

def mask_O4_t0 := maskOf (n := 12) ![30, 2, 2, 4, 4, 8, 8, 16, 16, 1, 1, 1]
def caseBU_O4_t0 : Fin 5 → Option (Fin 12) := ![some 9, some 1, some 3, some 5, some 7]

-- Store a row of the matching table as digits in base n²+1. A nonzero
-- digit encodes one ordered edge. Zero rows represent empty matchings.
def edges {n : ℕ} [NeZero n] : ℕ → ℕ → List (Fin n × Fin n)
  | 0,_ => []
  | k+1, x =>
    if x = 0 then [] else
      let m := n*n+1
      let e := x % m - 1
      (Fin.ofNat n (e/n), Fin.ofNat n e) :: edges k (x/m)

def matchTable {n r : ℕ} [NeZero n] (a : List ℕ) (i : Fin 6) (j : Fin r) :
    List (Fin n × Fin n) :=
  edges 8 (a.getD (r*i.val+j.val) 0)

def tab_O4_t0 : Fin 6 → Fin 4 → List (Fin 22 × Fin 22) :=
  matchTable [
    33018894, 26875, 113562516, 61929889,
    37436453, 23413712827, 111612834, 108230457,
    32046653, 14570380950603, 47710125404, 13082187,
    13043613558, 13340603483754, 3927698094, 43086775110,
    10085743882615, 25492656124, 21500192868, 3698240057038662,
    4105609074568, 3768035007590616, 10184214621029119, 22216138344672]
lemma chk_O4_t0 : m4CheckAll 12 mask_O4_t0 caseBU_O4_t0 tab_O4_t0 = true := by decide +kernel

def mask_O4_t1 := maskOf (n := 11) ![30, 2, 2, 5, 4, 8, 8, 16, 16, 1, 1]
def caseBU_O4_t1 : Fin 5 → Option (Fin 11) := ![some 9, some 1, some 4, some 5, some 7]
def tab_O4_t1 : Fin 6 → Fin 4 → List (Fin 21 × Fin 21) :=
  matchTable [
    40839, 11987, 10056612, 170526,
    18024114, 34211917, 10511454, 166876,
    34033802, 12985959357, 30696290292, 44657721,
    13332153208, 18318616873, 36602149313, 55598102,
    15055268108, 11914195994, 1197987990743, 2049854546104,
    5122208989308, 53276313, 3357005067094765, 14056690169461]
lemma chk_O4_t1 : m4CheckAll 11 mask_O4_t1 caseBU_O4_t1 tab_O4_t1 = true := by decide +kernel

def mask_O4_t2 := maskOf (n := 10) ![30, 2, 2, 5, 4, 9, 8, 16, 16, 1]
def caseBU_O4_t2 : Fin 5 → Option (Fin 10) := ![some 9, some 1, some 4, some 6, some 7]
def tab_O4_t2 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20) :=
  matchTable [
    58312, 30093876, 318, 23983,
    50334, 26750118, 61875305, 145780,
    23383324, 1749124526, 7331298, 96057,
    26944205, 7818910, 61519624, 19579225817,
    10663129559, 23368499372, 24725667831, 17900462174,
    10672786061, 9372056932499, 8284779751704, 44627182]
lemma chk_O4_t2 : m4CheckAll 10 mask_O4_t2 caseBU_O4_t2 tab_O4_t2 = true := by decide +kernel

def mask_O4_t3 := maskOf (n := 9) ![30, 2, 2, 5, 4, 9, 8, 17, 16]
def caseBU_O4_t3 : Fin 5 → Option (Fin 9) := ![none, some 1, some 4, some 6, some 8]
def tab_O4_t3 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    119, 13441, 110103, 268,
    176, 35260428, 129770, 20099,
    182, 35192008, 5050436, 39776386,
    15666457, 12765864660, 5577148, 29560008,
    20909304, 35193461, 3792755994, 11650148449,
    7565774864, 12738744019, 2731705453, 15212439927]
lemma chk_O4_t3 : m4CheckAll 9 mask_O4_t3 caseBU_O4_t3 tab_O4_t3 = true := by decide +kernel

def mask_O3tr_v0 := maskOf (n := 9) ![29, 6, 10, 18, 4, 8, 16, 1, 1]
def caseBU_O3tr_v0 : Fin 5 → Option (Fin 9) := ![some 7, none, some 4, some 5, some 6]
def tab_O3tr_v0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    119, 105807, 56033, 117819,
    29862, 105522, 62081, 102635,
    43622, 38206021, 45150988, 44367986,
    10823982, 13869768095, 41090086, 29821378,
    15798949, 13824436282, 20647216, 11651721692,
    4767199200, 5004442942011, 7333577601, 13457236591]
lemma chk_O3tr_v0 : m4CheckAll 9 mask_O3tr_v0 caseBU_O3tr_v0 tab_O3tr_v0 = true := by decide +kernel

def mask_O3tr_t0 := maskOf (n := 10) ![28, 6, 10, 18, 4, 8, 16, 1, 1, 1]
def caseBU_O3tr_t0 : Fin 5 → Option (Fin 10) := ![some 7, none, some 4, some 5, some 6]
def tab_O3tr_t0 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20) :=
  matchTable [
    87, 52978624, 180, 26177479,
    42312, 26933774, 21005354238, 218,
    50337, 21240135725, 11890685600, 96048,
    16975345, 11666212210, 52353974, 41579097,
    93647, 8489492756290, 9378812372, 18031836583,
    33066294, 8516455554828, 4252512649972, 8235388888891]
lemma chk_O3tr_t0 : m4CheckAll 10 mask_O3tr_t0 caseBU_O3tr_t0 tab_O3tr_t0 = true := by decide +kernel

def mask_O3tr_t1 := maskOf (n := 9) ![28, 6, 10, 18, 5, 8, 16, 1, 1]
def caseBU_O3tr_t1 : Fin 5 → Option (Fin 9) := ![some 7, none, none, some 5, some 6]
def tab_O3tr_t1 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    102, 55194, 40466686, 269,
    112759, 38574899, 103350, 55924,
    37106, 38205670, 40433776, 75476,
    40695137, 13865451606, 20254090, 28117815,
    15805826, 13822856877, 14633363656, 11082856436,
    14776470964, 5055011642215, 16489621881, 7337350747]
lemma chk_O3tr_t1 : m4CheckAll 9 mask_O3tr_t1 caseBU_O3tr_t1 tab_O3tr_t1 = true := by decide +kernel

def mask_O3tr_t2 := maskOf (n := 8) ![28, 6, 10, 18, 5, 9, 16, 1]
def caseBU_O3tr_t2 : Fin 5 → Option (Fin 8) := ![some 7, none, none, none, some 6]
def tab_O3tr_t2 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18) :=
  matchTable [
    277, 27293611, 252, 290,
    151, 30926502, 82048, 88875,
    90179, 10051119151, 58658, 54421,
    60929, 10051122405, 28997627, 19386724,
    29320679, 3266608027631, 32589205, 6987993508,
    16011950, 3266613743764, 9426893333, 22442777]
lemma chk_O3tr_t2 : m4CheckAll 8 mask_O3tr_t2 caseBU_O3tr_t2 tab_O3tr_t2 = true := by decide +kernel

def mask_O3tr_t3 := maskOf (n := 7) ![28, 6, 10, 18, 5, 9, 17]
def caseBU_O3tr_t3 : Fin 5 → Option (Fin 7) := ![none, none, none, none, none]
def tab_O3tr_t3 : Fin 6 → Fin 4 → List (Fin 17 × Fin 17) :=
  matchTable [
    0, 80009, 70406, 207,
    120, 22100152, 23366001, 59864,
    128, 6409049422, 6773119193, 20560834,
    44788, 1858630056239, 6776147661, 13159744,
    42759, 1837411544170, 6702985888, 4232373515,
    10139708, 5084654841, 1964742322429, 1844896018517]
lemma chk_O3tr_t3 : m4CheckAll 7 mask_O3tr_t3 caseBU_O3tr_t3 tab_O3tr_t3 = true := by decide +kernel

def mask_O3in_p2_0 := maskOf (n := 9) ![14, 18, 21, 24, 2, 4, 8, 1, 1]
def caseBU_O3in_p2_0 : Fin 5 → Option (Fin 9) := ![some 7, some 4, some 5, some 6, none]
def tab_O3in_p2_0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    120, 45790242, 268, 61842,
    126515, 15251240, 186, 20159245,
    43622, 45805125, 72226, 39780722,
    45805491, 10955388, 38600246, 28643076,
    13439796, 16566925114, 41090441, 11556058857,
    4719761272, 2683399869783, 16489621881, 14263550323]
lemma chk_O3in_p2_0 : m4CheckAll 9 mask_O3in_p2_0 caseBU_O3in_p2_0 tab_O3in_p2_0 = true := by decide +kernel

def mask_O3in_p2_1 := maskOf (n := 8) ![14, 18, 21, 24, 2, 4, 9, 1]
def caseBU_O3in_p2_1 : Fin 5 → Option (Fin 8) := ![some 7, some 4, some 5, none, none]
def tab_O3in_p2_1 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18) :=
  matchTable [
    94, 33155978, 275, 249,
    150, 32943777, 78149, 87245,
    30704, 10775388802, 57359, 53135,
    60604, 10706733530, 28786374, 19809558,
    9991304, 3501992178256, 56705, 7057814884,
    15906325, 3479688415639, 19613958, 9153935277]
lemma chk_O3in_p2_1 : m4CheckAll 8 mask_O3in_p2_1 caseBU_O3in_p2_1 tab_O3in_p2_1 = true := by decide +kernel

def mask_O3in_0_0 := maskOf (n := 10) ![14, 18, 20, 24, 2, 4, 8, 1, 1, 1]
def caseBU_O3in_0_0 : Fin 5 → Option (Fin 10) := ![some 7, some 4, some 5, some 6, none]
def tab_O3in_0_0 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20) :=
  matchTable [
    107, 62615438, 162, 29232276,
    155393, 51934, 25477745, 148586,
    50738, 25106915371, 49136744, 28557434,
    62160426, 26471826, 9237789490, 12808698510,
    20362992, 10015943837867, 11851127347, 17966070176,
    24923131482, 4768357105903, 19512996711, 4615415551159]
lemma chk_O3in_0_0 : m4CheckAll 10 mask_O3in_0_0 caseBU_O3in_0_0 tab_O3in_0_0 = true := by decide +kernel

def mask_O3in_1_0 := maskOf (n := 9) ![14, 18, 20, 24, 2, 5, 8, 1, 1]
def caseBU_O3in_1_0 : Fin 5 → Option (Fin 9) := ![some 7, some 4, none, some 6, none]
def tab_O3in_1_0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    126646, 30910, 0, 120484,
    111674, 45764944, 186, 61727,
    40404088, 16693372797, 74390, 72225,
    40433049, 16646859058, 73303, 29426081,
    16596271732, 16061037, 11219286, 11557238244,
    14634288224, 5997223899195, 29578173, 8096357595]
lemma chk_O3in_1_0 : m4CheckAll 9 mask_O3in_1_0 caseBU_O3in_1_0 tab_O3in_1_0 = true := by decide +kernel

def mask_O3in_2_0 := maskOf (n := 8) ![14, 18, 20, 24, 2, 5, 9, 1]
def caseBU_O3in_2_0 : Fin 5 → Option (Fin 8) := ![some 7, some 4, none, none, none]
def tab_O3in_2_0 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18) :=
  matchTable [
    94849, 101856, 258, 235,
    89197, 33155024, 152, 86595,
    30826079, 33115052, 57359, 55075,
    28995030, 10775394654, 13576374, 19703933,
    10018488179, 32905756, 8506705, 6851106433,
    9421495700, 3502001380014, 19930833, 8089657777]
lemma chk_O3in_2_0 : m4CheckAll 8 mask_O3in_2_0 caseBU_O3in_2_0 tab_O3in_2_0 = true := by decide +kernel

def mask_O3in_0_1 := maskOf (n := 10) ![14, 18, 20, 24, 2, 4, 8, 17, 1, 1]
def caseBU_O3in_0_1 : Fin 5 → Option (Fin 10) := ![some 8, some 4, some 5, some 6, none]
def tab_O3in_0_1 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20) :=
  matchTable [
    126, 89, 197, 79774,
    206, 51934, 210, 53216124,
    50738, 92034, 92446, 54607187,
    19869362, 59596431, 13440134, 40295103,
    17299354, 5704517541, 52997576, 17838394183,
    33387896, 37094756, 10743392574, 5114435726499]
lemma chk_O3in_0_1 : m4CheckAll 10 mask_O3in_0_1 caseBU_O3in_0_1 tab_O3in_0_1 = true := by decide +kernel

def mask_O3in_1_1 := maskOf (n := 9) ![14, 18, 20, 24, 2, 5, 8, 17, 1]
def caseBU_O3in_1_1 : Fin 5 → Option (Fin 9) := ![some 8, some 4, none, some 6, none]
def tab_O3in_1_1 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    308, 159, 271, 339,
    111674, 61716, 105528, 177,
    111678, 72216, 70776, 75483,
    40433049, 82356, 10818912, 27593637,
    14626287641, 11219286, 73308, 10892845894,
    14634288224, 15775033499, 29447129, 32040879]
lemma chk_O3in_1_1 : m4CheckAll 9 mask_O3in_1_1 caseBU_O3in_1_1 tab_O3in_1_1 = true := by decide +kernel

def mask_O3in_2_1 := maskOf (n := 8) ![14, 18, 20, 24, 2, 5, 9, 17]
def caseBU_O3in_2_1 : Fin 5 → Option (Fin 8) := ![none, some 4, none, none, none]
def tab_O3in_2_1 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18) :=
  matchTable [
    94849, 76779, 0, 258,
    94723, 76849, 88547, 84001,
    30826079, 24982899, 57675, 55070,
    30790980, 24987779, 28786374, 19703926,
    10018482006, 8109838580, 62554, 6850998209,
    9421495700, 3310484770639, 19613958, 22548402]
lemma chk_O3in_2_1 : m4CheckAll 8 mask_O3in_2_1 caseBU_O3in_2_1 tab_O3in_2_1 = true := by decide +kernel

def mask_O2_sh_0 := maskOf (n := 8) ![6, 10, 18, 13, 20, 24, 1, 1]
def caseBU_O2_sh_0 : Fin 5 → Option (Fin 8) := ![some 6, none, none, none, none]
def tab_O2_sh_0 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18) :=
  matchTable [
    95501, 32575511, 83654, 236,
    95375, 27293001, 32504052, 88545,
    31037979, 10600368827, 55408, 54095,
    31002880, 10600374679, 28892002, 19490408,
    10087349830, 10600376304, 4371452631, 6850787283,
    10074046950, 3445119888139, 9391508958, 8123246527]
lemma chk_O2_sh_0 : m4CheckAll 8 mask_O2_sh_0 caseBU_O2_sh_0 tab_O2_sh_0 = true := by decide +kernel

def mask_O2_sh_1 := maskOf (n := 8) ![6, 10, 18, 13, 20, 24, 17, 1]
def caseBU_O2_sh_1 : Fin 5 → Option (Fin 8) := ![some 7, none, none, none, none]
def tab_O2_sh_1 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18) :=
  matchTable [
    95501, 258, 129, 235,
    95375, 84002, 90172, 76845,
    31037979, 27305027, 57347, 53123,
    31002880, 27312504, 28892008, 19171573,
    10087349830, 27313804, 13682006, 6850574733,
    9490363200, 3255457103139, 20564583, 21069652]
lemma chk_O2_sh_1 : m4CheckAll 8 mask_O2_sh_1 caseBU_O2_sh_1 tab_O2_sh_1 = true := by decide +kernel

def mask_O2_pr_0 := maskOf (n := 9) ![6, 10, 18, 12, 20, 24, 1, 1, 1]
def caseBU_O2_pr_0 : Fin 5 → Option (Fin 9) := ![some 6, none, none, none, none]
def tab_O2_pr_0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    45460270, 38576288, 56381, 55523,
    43094827, 16356837325, 15642924, 186,
    43094834, 38467386, 45020309, 71862,
    16454217501, 5612159876418, 73303, 7285987218,
    5957295702426, 5002776703036, 17895653, 11034110234,
    5647318589956, 2140476613910291, 13786446249, 7288995511]
lemma chk_O2_pr_0 : m4CheckAll 9 mask_O2_pr_0 caseBU_O2_pr_0 tab_O2_pr_0 = true := by decide +kernel

def mask_O2_pr_1 := maskOf (n := 9) ![6, 10, 18, 12, 20, 24, 5, 1, 1]
def caseBU_O2_pr_1 : Fin 5 → Option (Fin 9) := ![some 7, none, none, none, none]
def tab_O2_pr_1 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    125580, 38182829, 269, 156,
    118911, 38189731, 124346, 97188,
    45460142, 38205660, 72224, 70401,
    45418874, 13822331253, 73304, 15683153160,
    16456579189, 38214350, 7276160364, 10891008020,
    16436667400, 5612075361763, 28529821, 12697050347]
lemma chk_O2_pr_1 : m4CheckAll 9 mask_O2_pr_1 caseBU_O2_pr_1 tab_O2_pr_1 = true := by decide +kernel

def mask_O2_pr_2 := maskOf (n := 9) ![6, 10, 18, 12, 20, 24, 5, 9, 1]
def caseBU_O2_pr_2 : Fin 5 → Option (Fin 9) := ![some 8, none, none, none, none]
def tab_O2_pr_2 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    346, 105497, 271, 0,
    125428, 105522, 96828, 172,
    125434, 38203850, 74386, 71849,
    45418874, 38206025, 73310, 27981693,
    45414532, 13824698370, 73669, 11222941748,
    23013268, 5921180900611, 28660865, 31909835]
lemma chk_O2_pr_2 : m4CheckAll 9 mask_O2_pr_2 caseBU_O2_pr_2 tab_O2_pr_2 = true := by decide +kernel

def mask_O2_pr_3 := maskOf (n := 9) ![6, 10, 18, 12, 20, 24, 5, 9, 17]
def caseBU_O2_pr_3 : Fin 5 → Option (Fin 9) := ![none, none, none, none, none]
def tab_O2_pr_3 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    0, 105610, 0, 0,
    176, 38493085, 174, 175,
    182, 13839628696, 70768, 71486,
    77288, 13839628699, 73298, 27590727,
    73308, 13839637386, 73669, 10938707305,
    23275356, 5009992262279, 27612513, 30468351]
lemma chk_O2_pr_3 : m4CheckAll 9 mask_O2_pr_3 caseBU_O2_pr_3 tab_O2_pr_3 = true := by decide +kernel

def mask_K23e_subB := maskOf (n := 9) ![28, 9, 17, 10, 18, 1, 2, 4, 4]
def caseBU_K23e_subB : Fin 5 → Option (Fin 9) := ![some 5, some 6, some 7, none, none]
def tab_K23e_subB : Fin 6 → Fin 4 → List (Fin 19 × Fin 19) :=
  matchTable [
    127393, 0, 50784, 20553936,
    120363, 124706, 106605, 102626,
    46116448, 71130, 21959099, 75114,
    43578467, 45157510, 13701888, 28641989,
    16694161961, 80546, 5808205476, 11650934710,
    15772929540, 16344550723, 14734418545, 8001481739]
lemma chk_K23e_subB : m4CheckAll 9 mask_K23e_subB caseBU_K23e_subB tab_K23e_subB = true := by decide +kernel

def mask_K5_T5 := maskOf (n := 11) ![31, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16]
def mode_K5_T5 : Fin 5 → M5Mode 11 := ![.sw2Pair ⟨1, by decide⟩ ⟨2, by decide⟩, .sw2Pair ⟨3, by decide⟩ ⟨4, by decide⟩, .sw2Pair ⟨5, by decide⟩ ⟨6, by decide⟩, .sw2Pair ⟨7, by decide⟩ ⟨8, by decide⟩, .sw2Pair ⟨9, by decide⟩ ⟨10, by decide⟩]
def tab_K5_T5 : Fin 6 → Fin 5 → List (Fin 26 × Fin 26) :=
  matchTable [
    59024757, 57710326739, 59482, 76172260, 36792977,
    238488448, 136914226572, 16893475, 74101737346, 66428039830,
    102563873844273, 136946172176, 83576964365, 55555662195, 17427717477,
    167719756887, 16235085429828, 140389053524177, 27954340256248, 17843421878,
    130985445931186, 12932378120136, 51044830607393, 37993533076916833, 17066360406453,
    73297076107691260, 132759047194299, 82927836134821824, 6797043105935, 8418852138089902]
lemma chk_K5_T5 : m5CheckAll 11 mask_K5_T5 mode_K5_T5 tab_K5_T5 = true := by decide +kernel

def mask_K5_T3b := maskOf (n := 8) ![7, 9, 17, 10, 18, 12, 20, 24]
def mode_K5_T3b : Fin 5 → M5Mode 8 := ![.opt2, .opt2, .opt2, .opt1, .opt1]
def tab_K5_T3b : Fin 6 → Fin 5 → List (Fin 23 × Fin 23) :=
  matchTable [
    246365, 197050, 209675, 184746, 0,
    98490091, 248226, 110617549, 162365, 103884960,
    59203501264, 118369862, 123710138, 130167129, 55021399516,
    16632002575609025, 68899837484, 85509328, 65572001931, 64998860,
    29641502963654, 31394076815136, 65623693365, 37880321309, 38030037828,
    27586812722480, 29634770365219, 65572885513, 30999688146307, 62308511036]
lemma chk_K5_T3b : m5CheckAll 8 mask_K5_T3b mode_K5_T3b tab_K5_T3b = true := by decide +kernel

def mask_K5_T2 := maskOf (n := 10) ![3, 5, 9, 17, 6, 10, 18, 12, 20, 24]
def mode_K5_T2 : Fin 5 → M5Mode 10 := ![.opt1, .opt1, .opt1, .opt1, .opt1]
def tab_K5_T2 : Fin 6 → Fin 5 → List (Fin 25 × Fin 25) :=
  matchTable [
    287742, 383, 0, 300909, 0,
    257, 254, 186785510, 167179812, 285083,
    118176341610, 150654040, 173033, 175531, 167115334,
    160469102, 118637889533, 176916620, 118519582, 105848626270,
    181177, 117166026438, 180552, 65960494432219, 43802245411016400,
    101692738, 111481489507, 94564215759, 46210191478126015, 137729028]
lemma chk_K5_T2 : m5CheckAll 10 mask_K5_T2 mode_K5_T2 tab_K5_T2 = true := by decide +kernel

def mask_K5_T4 := maskOf (n := 9) ![15, 17, 18, 20, 24, 1, 2, 4, 8]
def mode_K5_T4 : Fin 5 → M5Mode 9 := ![.sw3Opt1 ⟨5, by decide⟩, .sw3Opt1 ⟨6, by decide⟩, .sw3Opt1 ⟨7, by decide⟩, .sw3Opt1 ⟨8, by decide⟩, .opt1]
def tab_K5_T4 : Fin 6 → Fin 5 → List (Fin 24 × Fin 24) :=
  matchTable [
    253728, 267857, 305969, 169075577, 213087,
    147115605, 115631, 102166661592, 265067, 126072409,
    102246967883, 64731553, 152956585, 84692757243, 42757665,
    93258883094, 88456715763, 102069866959, 84692955159, 53743739,
    55995138324, 16307921414256380159, 56378671956, 101039851, 93811215184,
    53722578197855, 56506883082111, 58812479009328, 48683241641345, 80019963712]
lemma chk_K5_T4 : m5CheckAll 9 mask_K5_T4 mode_K5_T4 tab_K5_T4 = true := by decide +kernel

def mask_K5_T3a := maskOf (n := 7) ![7, 25, 1, 10, 18, 12, 20]
def mode_K5_T3a : Fin 5 → M5Mode 7 := ![.sw3Opt1 ⟨2, by decide⟩, .opt2, .opt2, .opt2, .opt2]
def tab_K5_T3a : Fin 6 → Fin 5 → List (Fin 22 × Fin 22) :=
  matchTable [
    162548, 173901, 89054779, 109061379, 103938945,
    151966, 40921591432, 67875423, 108934069, 43227727150,
    40693307754, 43424976162, 50835272248, 53148813918, 11376805,
    69019543, 19846945984002, 25835014233404, 43285249606, 48076313860,
    18682096270303, 19856390268227, 24655115283504, 21023289272800, 25262311560,
    17296674181178, 10244158377664876, 18581271092829, 25648902794382, 50369054850]
lemma chk_K5_T3a : m5CheckAll 7 mask_K5_T3a mode_K5_T3a tab_K5_T3a = true := by decide +kernel

end PatternTables


-- Read incidence, disjointness and separation requirements from a single mask.
def slots {m n : ℕ} (p : Fin m → Fin n → Bool) : List (Fin m × Fin n) :=
  (fins m).flatMap λ i ↦ ((fins n).filter (p i)).map (λ j ↦ (i, j))

lemma slot {m n : ℕ} {p : Fin m → Fin n → Bool} {i : Fin m} {j : Fin n}
    (h : p i j = true) : (i,j) ∈ slots p := by
  exact List.mem_flatMap.mpr ⟨i, memFins i, List.mem_map.mpr
    ⟨j, List.mem_filter.mpr ⟨memFins j, h⟩, rfl⟩⟩

def Checks {α : Type*} (xs : List α) (P : α → Prop) :=
  xs.foldr (λ x b ↦ P x ∧ b) True

lemma checks {α : Type*} {xs : List α} {P : α → Prop} :
    Checks xs P ↔ ∀ x ∈ xs, P x := by
  unfold Checks
  induction xs <;> simp_all

def apart {C : ℕ} (p : Fin C → Fin 5 → Bool) (i j : Fin 5) :=
  decide (i.val < j.val) && !((fins C).any (λ a ↦ p a i && p a j))

def together {C : ℕ} (p : Fin C → Fin 5 → Bool) (a b : Fin C) :=
  decide (a.val < b.val) && (fins 5).any (λ i ↦ p a i && p b i)

section Chi4Solver

lemma inter_eq_singleton_of_mem {α : Type*} [DecidableEq α] {A B : Finset α}
    (hlin : (A ∩ B).card ≤ 1) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) :
    A ∩ B = {x} := by
  symm; apply eq_of_subset_of_card_le
  · exact subOne.mpr (mBoth.mpr ⟨hxA, hxB⟩)
  · rw [oneC]; exact hlin

lemma mem_inter_unique {α : Type*} [DecidableEq α] {A B : Finset α}
    (hlin : (A ∩ B).card ≤ 1) {x y : α}
    (hxA : x ∈ A) (hxB : x ∈ B) (hyA : y ∈ A) (hyB : y ∈ B) : y = x := by
  have heq := inter_eq_singleton_of_mem hlin hxA hxB
  exact mOne.mp (heq ▸ mBoth.mpr ⟨hyA, hyB⟩)

lemma exists_one_avoid {α : Type*} [DecidableEq α] {A : Finset α}
    (h3 : 3 ≤ A.card) (a b : α) : ∃ x ∈ A, x ≠ a ∧ x ≠ b := by
  have hlt : ({a, b} : Finset α).card ≤ 2 := card_le_two
  have hpos : 0 < (A \ {a, b}).card := by
    have := partC A ({a, b} : Finset α)
    have : (A ∩ {a, b}).card ≤ ({a, b} : Finset α).card := monoC capR
    omega
  have ⟨x, hx⟩ := posC.mp hpos
  have ⟨hxA, hxn⟩ := mDiff.mp hx
  simp only [mIns, mOne, not_or] at hxn
  exact ⟨x, hxA, hxn.1, hxn.2⟩

lemma exists_two_avoid {α : Type*} [DecidableEq α] {A : Finset α}
    (h3 : 3 ≤ A.card) (a : α) : ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ a ∧ y ≠ a := by
  have hpos : 2 ≤ (A \ {a}).card := by
    have := partC A ({a} : Finset α)
    have : (A ∩ {a}).card ≤ 1 := by
      calc (A ∩ {a}).card ≤ ({a} : Finset α).card := monoC capR
        _ = 1 := oneC a
    omega
  have ⟨x, y, hx, hy, hxy⟩ := exists_two_of_card_ge_two hpos
  have ⟨hxA, hxa⟩ := mDiff.mp hx
  have ⟨hyA, hya⟩ := mDiff.mp hy
  exact ⟨x, y, hxA, hyA, hxy, mOne.not.mp hxa, mOne.not.mp hya⟩

lemma exists_three_in_block {α : Type*} [DecidableEq α] {A : Finset α}
    (h3 : 3 ≤ A.card) : ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have ⟨x, hx⟩ := posC.mp (by omega : 0 < A.card)
  have ⟨y, z, hy, hz, hyz, hyx, hzx⟩ := exists_two_avoid h3 x
  exact ⟨x, y, z, hx, hy, hz, hyx.symm, hzx.symm, hyz⟩

-- A pair of intersecting blocks already provides both required memberships.
lemma meet4 {n : ℕ} {B : Fin 5 → Finset (Fin n)}
    (h : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (i j : Fin 5) (hij : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j := by decide) :
    ∃ v, v ∈ B i ∧ v ∈ B j := by
  have ⟨v,hv⟩ := h i j hij.1 hij.2.1 hij.2.2
  exact ⟨v, mBoth.mp hv⟩

lemma meet5 {n : ℕ} {B : Fin 5 → Finset (Fin n)}
    (h : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (i j : Fin 5) (hij : i ≠ j := by decide) : ∃ v, v ∈ B i ∧ v ∈ B j := by
  have ⟨v,hv⟩ := h i j hij
  exact ⟨v, mBoth.mp hv⟩

lemma noTriple {n : ℕ} {B : Fin 5 → Finset (Fin n)}
    (h : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k))
    (v : Fin n) (i j k : Fin 5) (hv : v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)
    (hd : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide) : False := by
  have ⟨a,b,c,d,e,f⟩ := hd
  exact h v i j k a b c d e f hv

lemma core_from_pos_and_pairs {n C : ℕ}
    {B : Fin 5 → Finset (Fin n)}
    (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    {κ : Fin C → Fin n} {mask : Fin C → Fin 5 → Bool}
    (hdeg : (fins C).all (λ a ↦ (fins 5).any (λ i ↦ mask a i)) = true)
    (facts : Checks (slots mask) (λ p ↦ κ p.1 ∈ B p.2) ∧
      Checks (slots (apart mask)) (λ p ↦ Disjoint (B p.1) (B p.2)) ∧
      Checks (slots (together mask)) (λ p ↦ κ p.1 ≠ κ p.2)) :
    (Inj κ) ∧
    (∀ a : Fin C, ∀ i : Fin 5, mask a i = true ↔ κ a ∈ B i) ∧
    (∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ) := by
  have ⟨hpos_ok, hdisj_ok, hne_ok⟩ := facts
  have hpos : ∀ a : Fin C, ∀ i : Fin 5, mask a i = true → κ a ∈ B i := by
    exact λ a i hai ↦ checks.mp hpos_ok (a,i) (slot hai)
  have hdisj : ∀ i j : Fin 5, i ≠ j → (∀ a : Fin C, ¬ (mask a i = true ∧ mask a j = true)) → Disjoint (B i) (B j) := by
    intro i j hij hno
    have aux : ∀ u v : Fin 5, u.1 < v.1 → (∀ a : Fin C, ¬ (mask a u = true ∧ mask a v = true)) → Disjoint (B u) (B v) := by
      intro u v huv hnouv
      have he : (fins C).any (λ a ↦ mask a u && mask a v) = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        have ⟨a, _, ha⟩ := anyT.mp hh
        exact hnouv a ((andT _ _).mp ha)
      exact checks.mp hdisj_ok (u,v) (slot (by simp [apart, huv, he]))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact aux i j hlt hno
    · exact (aux j i hgt (λ a ⟨h1, h2⟩ ↦ hno a ⟨h2, h1⟩)).symm
  have hpair_ne : ∀ i : Fin 5, ∀ a b : Fin C, a ≠ b → mask a i = true → mask b i = true → κ a ≠ κ b := by
    intro i a b hab hai hbi
    have aux : ∀ u v : Fin C, u.1 < v.1 → mask u i = true → mask v i = true → κ u ≠ κ v := by
      intro u v huv hui hvi
      have hany : (fins 5).any (λ k ↦ mask u k && mask v k) = true :=
        anyT.mpr ⟨i, memFins i, by simp [hui, hvi]⟩
      exact checks.mp hne_ok (u,v) (slot (by simp [together, huv, hany]))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact aux a b hlt hai hbi
    · exact (aux b a hgt hbi hai).symm
  have hdeg' : ∀ a : Fin C, ∃ i : Fin 5, mask a i = true := λ a ↦ by
    have ⟨i, _, hi⟩ := anyT.mp (allT.mp hdeg a (memFins a))
    exact ⟨i, hi⟩
  have hμ : ∀ a : Fin C, ∀ i : Fin 5, mask a i = true ↔ κ a ∈ B i := by
    intro a i
    refine ⟨hpos a i, λ hai ↦ ?_⟩
    cases hmi : mask a i
    · exfalso
      have ⟨j, haj⟩ := hdeg' a
      have hji : j ≠ i := λ h ↦ by subst h; rw [hmi] at haj; cases haj
      by_cases hex : ∃ b : Fin C, mask b i = true ∧ mask b j = true
      · have ⟨b, hbi, hbj⟩ := hex
        have hba : b ≠ a := λ h ↦ by subst h; rw [hmi] at hbi; cases hbi
        have hne := hpair_ne j a b hba.symm haj hbj
        exact hne (mem_inter_unique (lin i j hji.symm) (hpos b i hbi) (hpos b j hbj) hai (hpos a j haj))
      · push Not at hex
        exact disjL.mp (hdisj i j hji.symm (λ b ⟨h1, h2⟩ ↦ hex b h1 h2)) hai (hpos a j haj)
    · rfl
  have hCoreInj : Inj κ := by
    intro a b hab
    by_contra hne
    have ⟨i, hai⟩ := hdeg' a
    have hbi : mask b i = true := (hμ b i).mpr (hab ▸ hpos a i hai)
    exact hpair_ne i a b hne hai hbi hab
  have hκ : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ Ω.image κ := by
    intro i j hij x hx
    by_cases hex : ∃ a : Fin C, mask a i = true ∧ mask a j = true
    · have ⟨a, hai, haj⟩ := hex
      have ⟨hxi, hxj⟩ := mBoth.mp hx
      have heq := mem_inter_unique (lin i j hij) (hpos a i hai) (hpos a j haj) hxi hxj
      exact heq ▸ imgMem κ (inU a)
    · push Not at hex
      exact (disjL.mp (hdisj i j hij (λ a ⟨h1, h2⟩ ↦ hex a h1 h2)) (mBoth.mp hx).1 (mBoth.mp hx).2).elim
  exact ⟨hCoreInj, hμ, hκ⟩

private lemma perm_m4_234 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (e : Equiv.Perm (Fin 5))
    (he0 : e 0 = 0) (he1 : e 1 = 1)
    (hres : ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image (B ∘ e)) ![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image (B ∘ e)).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨F, hF⟩ := hres
  have hH : (Ω : Finset (Fin 5)).image (B ∘ e) = (Ω : Finset (Fin 5)).image B := by
    ext X; simp only [mImg, inU, true_and, Function.comp_apply]
    exact ⟨λ ⟨i, hi⟩ ↦ ⟨e i, hi⟩, λ ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  let σ (c : Fin 4) : Fin 4 :=
    if h : c.1 = 0 then 0 else ⟨(e.symm ⟨c.1 + 1, by omega⟩).1 - 1, by omega⟩
  have hge2 : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → e.symm k = 2 ∨ e.symm k = 3 ∨ e.symm k = 4 := by
    intro k hk0 hk1
    have hne0 : e.symm k ≠ 0 := λ h ↦ hk0 (by have := congrArg e h; rwa [applyInv, he0] at this)
    have hne1 : e.symm k ≠ 1 := λ h ↦ hk1 (by have := congrArg e h; rwa [applyInv, he1] at this)
    have hlt := (e.symm k).2
    have h0' : (e.symm k).1 ≠ 0 := λ h ↦ hne0 (Fin.ext h)
    have h1' : (e.symm k).1 ≠ 1 := λ h ↦ hne1 (Fin.ext h)
    have : (e.symm k).1 = 2 ∨ (e.symm k).1 = 3 ∨ (e.symm k).1 = 4 := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hσ_spec : ∀ c : Fin 4,
      (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ c) =
      (![B 0 ∪ B 1, B 2, B 3, B 4] : Fin 4 → Finset (Fin n)) c := by
    intro c
    fin_cases c
    · simp [σ, he0, he1]
    · change (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ 1) = B 2
      rcases hge2 2 (by decide) (by decide) with h | h | h
      · have hσ1 : σ 1 = 1 := by ext; simp [σ, h]
        rw [hσ1]; dsimp; conv_lhs => rw [← h, applyInv]
      · have hσ1 : σ 1 = 2 := by ext; simp [σ, h]
        rw [hσ1]; dsimp; conv_lhs => rw [← h, applyInv]
      · have hσ1 : σ 1 = 3 := by ext; simp [σ, h]
        rw [hσ1]; dsimp; conv_lhs => rw [← h, applyInv]
    · change (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ 2) = B 3
      rcases hge2 3 (by decide) (by decide) with h | h | h
      · have hσ2 : σ 2 = 1 := by ext; simp [σ, h]
        rw [hσ2]; dsimp; conv_lhs => rw [← h, applyInv]
      · have hσ2 : σ 2 = 2 := by ext; simp [σ, h]
        rw [hσ2]; dsimp; conv_lhs => rw [← h, applyInv]
      · have hσ2 : σ 2 = 3 := by ext; simp [σ, h]
        rw [hσ2]; dsimp; conv_lhs => rw [← h, applyInv]
    · change (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ 3) = B 4
      rcases hge2 4 (by decide) (by decide) with h | h | h
      · have hσ3 : σ 3 = 1 := by ext; simp [σ, h]
        rw [hσ3]; dsimp; conv_lhs => rw [← h, applyInv]
      · have hσ3 : σ 3 = 2 := by ext; simp [σ, h]
        rw [hσ3]; dsimp; conv_lhs => rw [← h, applyInv]
      · have hσ3 : σ 3 = 3 := by ext; simp [σ, h]
        rw [hσ3]; dsimp; conv_lhs => rw [← h, applyInv]
  have hσ_inj : Inj σ := by
    intro a b hab
    have hgt : ∀ c : Fin 4, c.1 ≠ 0 → 2 ≤ (e.symm ⟨c.1 + 1, by omega⟩).1 := λ c hc ↦ by
      rcases hge2 ⟨c.1 + 1, by omega⟩ (λ h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (λ h ↦ by have := congrArg Fin.val h; dsimp at this; omega) with h | h | h <;> simp [h]
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso; dsimp only [σ] at hab; rw [dif_pos ha, dif_neg hb] at hab
      have := congrArg Fin.val hab; dsimp at this; have := hgt b hb; omega
    · exfalso; dsimp only [σ] at hab; rw [dif_neg ha, dif_pos hb] at hab
      have := congrArg Fin.val hab; dsimp at this; have := hgt a ha; omega
    · dsimp only [σ] at hab; rw [dif_neg ha, dif_neg hb] at hab
      have hval := congrArg Fin.val hab; dsimp at hval
      have hga := hgt a ha; have hgb := hgt b hb
      have heq : e.symm ⟨a.1 + 1, by omega⟩ = e.symm ⟨b.1 + 1, by omega⟩ := Fin.ext (by omega)
      have h2 := e.symm.injective heq
      have h3 := congrArg Fin.val h2; dsimp at h3; exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let F' : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4] :=
    { M := λ c ↦ F.M (σ c)
      card_two := λ c x hx ↦ F.card_two (σ c) x hx
      not_sub := λ c x hx E hE ↦ F.not_sub (σ c) x hx E (hH.symm ▸ hE)
      avoids := λ c x hx ↦ by rw [← hσ_spec c]; exact F.avoids (σ c) x hx
      is_match := λ c x hx y hy hne ↦ F.is_match (σ c) x hx y hy hne
      edge_disj := λ c₁ c₂ hne ↦ F.edge_disj (σ c₁) (σ c₂) (hσ_inj.ne hne) }
  refine ⟨F', λ v ↦ ?_⟩
  have hcov : cov F' v = cov F v := by
    unfold cov
    refine card_bij (λ c _ ↦ σ c) (λ c hc ↦ ?_) (λ c₁ _ c₂ _ h ↦ hσ_inj h) (λ c hc ↦ ?_)
    · simp only [mFilt, inU, true_and] at hc ⊢; exact hc
    · obtain ⟨c', rfl⟩ := hσ_surj c
      refine ⟨c', ?_, rfl⟩
      simp only [mFilt, inU, true_and] at hc ⊢; exact hc
  rw [hcov, ← hH]
  exact hF v

private lemma exists_perm_234_sort (p : Fin 5 → Bool) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = 0 ∧ e 1 = 1 ∧
      (p (e 2) = false → p (e 3) = false ∧ p (e 4) = false) ∧
      (p (e 3) = false → p (e 4) = false) := by
  have hs23_2 : flipAt (2 : Fin 5) 3 2 = 3 := by decide
  have hs23_3 : flipAt (2 : Fin 5) 3 3 = 2 := by decide
  have hs23_4 : flipAt (2 : Fin 5) 3 4 = 4 := by decide
  have hs24_2 : flipAt (2 : Fin 5) 4 2 = 4 := by decide
  have hs24_3 : flipAt (2 : Fin 5) 4 3 = 3 := by decide
  have hs24_4 : flipAt (2 : Fin 5) 4 4 = 2 := by decide
  have hs34_2 : flipAt (3 : Fin 5) 4 2 = 2 := by decide
  have hs34_3 : flipAt (3 : Fin 5) 4 3 = 4 := by decide
  have hs34_4 : flipAt (3 : Fin 5) 4 4 = 3 := by decide
  have hc_2 : ((flipAt (2 : Fin 5) 3).trans (flipAt 3 4)) 2 = 4 := by decide
  have hc_3 : ((flipAt (2 : Fin 5) 3).trans (flipAt 3 4)) 3 = 2 := by decide
  have hc_4 : ((flipAt (2 : Fin 5) 3).trans (flipAt 3 4)) 4 = 3 := by decide
  have hc2_2 : ((flipAt (2 : Fin 5) 4).trans (flipAt 3 4)) 2 = 3 := by decide
  have hc2_3 : ((flipAt (2 : Fin 5) 4).trans (flipAt 3 4)) 3 = 4 := by decide
  have hc2_4 : ((flipAt (2 : Fin 5) 4).trans (flipAt 3 4)) 4 = 2 := by decide
  cases h2 : p 2 <;> cases h3 : p 3 <;> cases h4 : p 4
  · exact ⟨Equiv.refl _, rfl, rfl, λ _ ↦ ⟨h3, h4⟩, λ _ ↦ h4⟩
  · exact ⟨flipAt 2 4, by decide, by decide, by simp [hs24_2, hs24_3, hs24_4, h2, h3, h4], by simp [hs24_3, hs24_4, h2, h3, h4]⟩
  · exact ⟨flipAt 2 3, by decide, by decide, by simp [hs23_2, hs23_3, hs23_4, h2, h3, h4], by simp [hs23_3, hs23_4, h2, h3, h4]⟩
  · exact ⟨(flipAt 2 4).trans (flipAt 3 4), by decide, by decide, by simp [hc2_2, hc2_3, hc2_4, h2, h3, h4], by simp [hc2_3, hc2_4, h2, h3, h4]⟩
  · exact ⟨Equiv.refl _, rfl, rfl, by simp [h2, h3, h4], by simp [h2, h3, h4]⟩
  · exact ⟨flipAt 3 4, by decide, by decide, by simp [hs34_2, hs34_3, hs34_4, h2, h3, h4], by simp [hs34_3, hs34_4, h2, h3, h4]⟩
  · exact ⟨Equiv.refl _, rfl, rfl, by simp [h2, h3, h4], by simp [h2, h3, h4]⟩
  · exact ⟨Equiv.refl _, rfl, rfl, by simp [h2, h3, h4], by simp [h2, h3, h4]⟩

-- Group 0: K23e_subB
lemma solve_K23e_subB {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h02 : Disjoint (B 0) (B 2)) (h12 : Disjoint (B 1) (B 2))
    (v0 : Fin n) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∈ B 4)
    (h03 : (B 0 ∩ B 3).Nonempty) (h04 : (B 0 ∩ B 4).Nonempty)
    (h13 : (B 1 ∩ B 3).Nonempty) (h14 : (B 1 ∩ B 4).Nonempty) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p1, hp1⟩ := h03; have ⟨hp1_0, hp1_3⟩ := mBoth.mp hp1
  have ⟨p2, hp2⟩ := h04; have ⟨hp2_0, hp2_4⟩ := mBoth.mp hp2
  have ⟨p3, hp3⟩ := h13; have ⟨hp3_1, hp3_3⟩ := mBoth.mp hp3
  have ⟨p4, hp4⟩ := h14; have ⟨hp4_1, hp4_4⟩ := mBoth.mp hp4
  have ⟨q5, hq5, hq5_1, hq5_2⟩ := exists_one_avoid (hB3 0) p1 p2
  have ⟨q6, hq6, hq6_3, hq6_4⟩ := exists_one_avoid (hB3 1) p3 p4
  have ⟨q7, q8, hq7, hq8, hq78, hq7_0, hq8_0⟩ := exists_two_avoid (hB3 2) v0
  have hv0_not0 : v0 ∉ B 0 := disjR.mp h02 hv0_2
  have hv0_not1 : v0 ∉ B 1 := disjR.mp h12 hv0_2
  have hp1_nv0 : p1 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hp1_0)
  have hp2_nv0 : p2 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hp2_0)
  have hp3_nv0 : p3 ≠ v0 := λ h ↦ hv0_not1 (h ▸ hp3_1)
  have hp4_nv0 : p4 ≠ v0 := λ h ↦ hv0_not1 (h ▸ hp4_1)
  have hp12 : p1 ≠ p2 := λ h ↦ hp1_nv0 (mem_inter_unique (lin 3 4 (by decide)) hv0_3 hv0_4 hp1_3 (h ▸ hp2_4))
  have hp34 : p3 ≠ p4 := λ h ↦ hp3_nv0 (mem_inter_unique (lin 3 4 (by decide)) hv0_3 hv0_4 hp3_3 (h ▸ hp4_4))
  have hp13 : p1 ≠ p3 := λ h ↦ disjL.mp h01 hp1_0 (h ▸ hp3_1)
  have hp24 : p2 ≠ p4 := λ h ↦ disjL.mp h01 hp2_0 (h ▸ hp4_1)
  let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, p4, q5, q6, q7, q8]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_K23e_subB)
    (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
  exact solve_m4_pattern (by decide : 0 < 9) B injB hB3 κ hI mask_K23e_subB hM hIC
    caseBU_K23e_subB tab_K23e_subB chk_K23e_subB

-- Group 1: O4
private lemma solve_chi4_O4 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∈ B 4) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨e, he0, he1, hs2, hs3⟩ := exists_perm_234_sort (λ i ↦ decide (B 0 ∩ B i).Nonempty)
  refine perm_m4_234 B e he0 he1 ?_
  let B' := B ∘ e
  have hB'inj : Inj B' := injB.comp e.injective
  have hB'3 : ∀ i, 3 ≤ (B' i).card := λ i ↦ hB3 (e i)
  have lin' : ∀ i j, i ≠ j → (B' i ∩ B' j).card ≤ 1 := λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij)
  have h01' : Disjoint (B' 0) (B' 1) := by simpa [B', he0, he1] using h01
  have hv0' : ∀ i : Fin 5, i ≠ 0 → v0 ∈ B' i := λ i hi ↦ by
    have hne : e i ≠ 0 := λ h ↦ hi (e.injective (h.trans he0.symm))
    change v0 ∈ B (e i)
    match h : e i with
    | ⟨0, _⟩ => exact (hne h).elim
    | ⟨1, _⟩ => exact hv0_1
    | ⟨2, _⟩ => exact hv0_2
    | ⟨3, _⟩ => exact hv0_3
    | ⟨4, _⟩ => exact hv0_4
  have hv0_1' := hv0' 1 (by decide); have hv0_2' := hv0' 2 (by decide)
  have hv0_3' := hv0' 3 (by decide); have hv0_4' := hv0' 4 (by decide)
  have hv0_not0 : v0 ∉ B' 0 := disjR.mp h01' hv0_1'
  have ⟨u1, w1, hu1, hw1, huw1, hu1v, hw1v⟩ := exists_two_avoid (hB'3 1) v0
  have hdisj_of_f : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = false → Disjoint (B' 0) (B' i) := λ i hf ↦ by
    simp only [decide_eq_false_iff_not, noPt] at hf
    exact disjEmpty.mpr (by simpa [B', he0] using hf)
  have hne_of_t : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = true → (B' 0 ∩ B' i).Nonempty := λ i ht ↦ by
    simpa [B', he0] using of_decide_eq_true ht
  cases h2 : decide (B 0 ∩ B (e 2)).Nonempty
  · have ⟨h3, h4⟩ := hs2 h2
    have hd02 := hdisj_of_f 2 h2; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
    have ⟨u2, w2, hu2, hw2, huw2, hu2v, hw2v⟩ := exists_two_avoid (hB'3 2) v0
    have ⟨u3, w3, hu3, hw3, huw3, hu3v, hw3v⟩ := exists_two_avoid (hB'3 3) v0
    have ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB'3 4) v0
    have ⟨q9, q10, q11, hq9, hq10, hq11, h910, h911, h1011⟩ := exists_three_in_block (hB'3 0)
    let κ : Fin 12 → Fin n := ![v0, u1, w1, u2, w2, u3, w3, u4, w4, q9, q10, q11]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O4_t0)
      (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 12) B' hB'inj hB'3 κ hI mask_O4_t0 hM hIC caseBU_O4_t0 tab_O4_t0 chk_O4_t0
  · have ⟨p3, hp3⟩ := hne_of_t 2 h2; have ⟨hp3_0, hp3_2⟩ := mBoth.mp hp3
    have hp3v : p3 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hp3_0)
    have ⟨u2, hu2, hu2v, hu2p⟩ := exists_one_avoid (hB'3 2) v0 p3
    cases h3 : decide (B 0 ∩ B (e 3)).Nonempty
    · have h4 := hs3 h3
      have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
      have ⟨u3, w3, hu3, hw3, huw3, hu3v, hw3v⟩ := exists_two_avoid (hB'3 3) v0
      have ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB'3 4) v0
      have ⟨q9, q10, hq9, hq10, h910, hq9p, hq10p⟩ := exists_two_avoid (hB'3 0) p3
      let κ : Fin 11 → Fin n := ![v0, u1, w1, p3, u2, u3, w3, u4, w4, q9, q10]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O4_t1)
        (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 11) B' hB'inj hB'3 κ hI mask_O4_t1 hM hIC caseBU_O4_t1 tab_O4_t1 chk_O4_t1
    · have ⟨p5, hp5⟩ := hne_of_t 3 h3; have ⟨hp5_0, hp5_3⟩ := mBoth.mp hp5
      have hp5v : p5 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hp5_0)
      have hp35 : p3 ≠ p5 := λ h ↦ hp3v (mem_inter_unique (lin' 2 3 (by decide)) hv0_2' hv0_3' hp3_2 (h ▸ hp5_3))
      have ⟨u3, hu3, hu3v, hu3p⟩ := exists_one_avoid (hB'3 3) v0 p5
      cases h4 : decide (B 0 ∩ B (e 4)).Nonempty
      · have hd04 := hdisj_of_f 4 h4
        have ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB'3 4) v0
        have ⟨q9, hq9, hq9_3, hq9_5⟩ := exists_one_avoid (hB'3 0) p3 p5
        let κ : Fin 10 → Fin n := ![v0, u1, w1, p3, u2, p5, u3, u4, w4, q9]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O4_t2)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 10) B' hB'inj hB'3 κ hI mask_O4_t2 hM hIC caseBU_O4_t2 tab_O4_t2 chk_O4_t2
      · have ⟨p7, hp7⟩ := hne_of_t 4 h4; have ⟨hp7_0, hp7_4⟩ := mBoth.mp hp7
        have hp7v : p7 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hp7_0)
        have hp37 : p3 ≠ p7 := λ h ↦ hp3v (mem_inter_unique (lin' 2 4 (by decide)) hv0_2' hv0_4' hp3_2 (h ▸ hp7_4))
        have hp57 : p5 ≠ p7 := λ h ↦ hp5v (mem_inter_unique (lin' 3 4 (by decide)) hv0_3' hv0_4' hp5_3 (h ▸ hp7_4))
        have ⟨u4, hu4, hu4v, hu4p⟩ := exists_one_avoid (hB'3 4) v0 p7
        let κ : Fin 9 → Fin n := ![v0, u1, w1, p3, u2, p5, u3, p7, u4]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O4_t3)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 κ hI mask_O4_t3 hM hIC caseBU_O4_t3 tab_O4_t3 chk_O4_t3

-- Group 2: O3_tr
private lemma solve_chi4_O3tr {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_1 : v0 ∉ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∈ B 4) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  by_cases hv0_0 : v0 ∈ B 0
  · have ⟨p1, hp1_1, hp1_2⟩ := meet4 hK4 1 2
    have ⟨p2, hp2_1, hp2_3⟩ := meet4 hK4 1 3
    have ⟨p3, hp3_1, hp3_4⟩ := meet4 hK4 1 4
    have hp1v : p1 ≠ v0 := λ h ↦ hv0_1 (h ▸ hp1_1)
    have hp2v : p2 ≠ v0 := λ h ↦ hv0_1 (h ▸ hp2_1)
    have hp3v : p3 ≠ v0 := λ h ↦ hv0_1 (h ▸ hp3_1)
    have hp12 : p1 ≠ p2 := λ h ↦ hp1v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 hp1_2 (h ▸ hp2_3))
    have hp13 : p1 ≠ p3 := λ h ↦ hp1v (mem_inter_unique (lin 2 4 (by decide)) hv0_2 hv0_4 hp1_2 (h ▸ hp3_4))
    have hp23 : p2 ≠ p3 := λ h ↦ hp2v (mem_inter_unique (lin 3 4 (by decide)) hv0_3 hv0_4 hp2_3 (h ▸ hp3_4))
    have ⟨u4, hu4, hu4v, hu4p⟩ := exists_one_avoid (hB3 2) v0 p1
    have ⟨u5, hu5, hu5v, hu5p⟩ := exists_one_avoid (hB3 3) v0 p2
    have ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB3 4) v0 p3
    have ⟨q7, q8, hq7, hq8, h78, hq7v, hq8v⟩ := exists_two_avoid (hB3 0) v0
    let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3tr_v0)
      (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 9) B injB hB3 κ hI mask_O3tr_v0 hM hIC caseBU_O3tr_v0 tab_O3tr_v0 chk_O3tr_v0
  · have ⟨e, he0, he1, hs2, hs3⟩ := exists_perm_234_sort (λ i ↦ decide (B 0 ∩ B i).Nonempty)
    refine perm_m4_234 B e he0 he1 ?_
    let B' := B ∘ e
    have hB'inj : Inj B' := injB.comp e.injective
    have hB'3 : ∀ i, 3 ≤ (B' i).card := λ i ↦ hB3 (e i)
    have lin' : ∀ i j, i ≠ j → (B' i ∩ B' j).card ≤ 1 := λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij)
    have h01' : Disjoint (B' 0) (B' 1) := by simpa [B', he0, he1] using h01
    have hK4' : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B' i ∩ B' j).Nonempty := λ i j hi hj hij ↦
      hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm))) (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij)
    have hv0_0' : v0 ∉ B' 0 := by simpa [B', he0] using hv0_0
    have hv0_1' : v0 ∉ B' 1 := by simpa [B', he1] using hv0_1
    have hv0' : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → v0 ∈ B' i := λ i h0 h1 ↦ by
      have he0' : e i ≠ 0 := λ h ↦ h0 (e.injective (h.trans he0.symm))
      have he1' : e i ≠ 1 := λ h ↦ h1 (e.injective (h.trans he1.symm))
      change v0 ∈ B (e i)
      match h : e i with
      | ⟨0, _⟩ => exact (he0' h).elim
      | ⟨1, _⟩ => exact (he1' h).elim
      | ⟨2, _⟩ => exact hv0_2
      | ⟨3, _⟩ => exact hv0_3
      | ⟨4, _⟩ => exact hv0_4
    have hv0_2' := hv0' 2 (by decide) (by decide); have hv0_3' := hv0' 3 (by decide) (by decide)
    have hv0_4' := hv0' 4 (by decide) (by decide)
    have ⟨p1, hp1_1, hp1_2⟩ := meet4 hK4' 1 2
    have ⟨p2, hp2_1, hp2_3⟩ := meet4 hK4' 1 3
    have ⟨p3, hp3_1, hp3_4⟩ := meet4 hK4' 1 4
    have hp1v : p1 ≠ v0 := λ h ↦ hv0_1' (h ▸ hp1_1)
    have hp2v : p2 ≠ v0 := λ h ↦ hv0_1' (h ▸ hp2_1)
    have hp3v : p3 ≠ v0 := λ h ↦ hv0_1' (h ▸ hp3_1)
    have hp12 : p1 ≠ p2 := λ h ↦ hp1v (mem_inter_unique (lin' 2 3 (by decide)) hv0_2' hv0_3' hp1_2 (h ▸ hp2_3))
    have hp13 : p1 ≠ p3 := λ h ↦ hp1v (mem_inter_unique (lin' 2 4 (by decide)) hv0_2' hv0_4' hp1_2 (h ▸ hp3_4))
    have hp23 : p2 ≠ p3 := λ h ↦ hp2v (mem_inter_unique (lin' 3 4 (by decide)) hv0_3' hv0_4' hp2_3 (h ▸ hp3_4))
    have hdisj_of_f : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = false → Disjoint (B' 0) (B' i) := λ i hf ↦ by
      simp only [decide_eq_false_iff_not, noPt] at hf
      exact disjEmpty.mpr (by simpa [B', he0] using hf)
    have hne_of_t : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = true → (B' 0 ∩ B' i).Nonempty := λ i ht ↦ by
      simpa [B', he0] using of_decide_eq_true ht
    cases h2 : decide (B 0 ∩ B (e 2)).Nonempty
    · have ⟨h3, h4⟩ := hs2 h2
      have hd02 := hdisj_of_f 2 h2; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
      have ⟨u4, hu4, hu4v, hu4p⟩ := exists_one_avoid (hB'3 2) v0 p1
      have ⟨u5, hu5, hu5v, hu5p⟩ := exists_one_avoid (hB'3 3) v0 p2
      have ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB'3 4) v0 p3
      have ⟨q7, q8, q9, hq7, hq8, hq9, h78, h79, h89⟩ := exists_three_in_block (hB'3 0)
      let κ : Fin 10 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8, q9]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O3tr_t0)
        (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 10) B' hB'inj hB'3 κ hI mask_O3tr_t0 hM hIC caseBU_O3tr_t0 tab_O3tr_t0 chk_O3tr_t0
    · have ⟨u4, hu4⟩ := hne_of_t 2 h2; have ⟨hu4_0, hu4_2⟩ := mBoth.mp hu4
      have hu4v : u4 ≠ v0 := λ h ↦ hv0_0' (h ▸ hu4_0)
      have hu4p1 : u4 ≠ p1 := λ h ↦ disjL.mp h01' hu4_0 (h ▸ hp1_1)
      cases h3 : decide (B 0 ∩ B (e 3)).Nonempty
      · have h4 := hs3 h3; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
        have ⟨u5, hu5, hu5v, hu5p⟩ := exists_one_avoid (hB'3 3) v0 p2
        have ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB'3 4) v0 p3
        have ⟨q7, q8, hq7, hq8, h78, hq7u, hq8u⟩ := exists_two_avoid (hB'3 0) u4
        let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O3tr_t1)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 κ hI mask_O3tr_t1 hM hIC caseBU_O3tr_t1 tab_O3tr_t1 chk_O3tr_t1
      · have ⟨u5, hu5⟩ := hne_of_t 3 h3; have ⟨hu5_0, hu5_3⟩ := mBoth.mp hu5
        have hu5v : u5 ≠ v0 := λ h ↦ hv0_0' (h ▸ hu5_0)
        have hu5p2 : u5 ≠ p2 := λ h ↦ disjL.mp h01' hu5_0 (h ▸ hp2_1)
        have hu45 : u4 ≠ u5 := λ h ↦ hu4v (mem_inter_unique (lin' 2 3 (by decide)) hv0_2' hv0_3' hu4_2 (h ▸ hu5_3))
        cases h4 : decide (B 0 ∩ B (e 4)).Nonempty
        · have hd04 := hdisj_of_f 4 h4
          have ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB'3 4) v0 p3
          have ⟨q7, hq7, hq7_4, hq7_5⟩ := exists_one_avoid (hB'3 0) u4 u5
          let κ : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
          have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O3tr_t2)
            (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
          exact solve_m4_pattern (by decide : 0 < 8) B' hB'inj hB'3 κ hI mask_O3tr_t2 hM hIC caseBU_O3tr_t2 tab_O3tr_t2 chk_O3tr_t2
        · have ⟨u6, hu6⟩ := hne_of_t 4 h4; have ⟨hu6_0, hu6_4⟩ := mBoth.mp hu6
          have hu6v : u6 ≠ v0 := λ h ↦ hv0_0' (h ▸ hu6_0)
          have hu6p3 : u6 ≠ p3 := λ h ↦ disjL.mp h01' hu6_0 (h ▸ hp3_1)
          have hu46 : u4 ≠ u6 := λ h ↦ hu4v (mem_inter_unique (lin' 2 4 (by decide)) hv0_2' hv0_4' hu4_2 (h ▸ hu6_4))
          have hu56 : u5 ≠ u6 := λ h ↦ hu5v (mem_inter_unique (lin' 3 4 (by decide)) hv0_3' hv0_4' hu5_3 (h ▸ hu6_4))
          let κ : Fin 7 → Fin n := ![v0, p1, p2, p3, u4, u5, u6]
          have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O3tr_t3)
            (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
          exact solve_m4_pattern (by decide : 0 < 7) B' hB'inj hB'3 κ hI mask_O3tr_t3 hM hIC caseBU_O3tr_t3 tab_O3tr_t3 chk_O3tr_t3

-- Group 3: O3_in
private lemma solve_chi4_O3in_p2 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4)
    (p2 : Fin n) (hp2_0 : p2 ∈ B 0) (hp2_2 : p2 ∈ B 2) (hp2_4 : p2 ∈ B 4) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p1, hp1_1, hp1_4⟩ := meet4 hK4 1 4
  have ⟨p3, hp3_3, hp3_4⟩ := meet4 hK4 3 4
  have hv0_not0 : v0 ∉ B 0 := disjR.mp h01 hv0_1
  have hp1v : p1 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp1_4)
  have hp2v : p2 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp2_4)
  have hp3v : p3 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp3_4)
  have hp12 : p1 ≠ p2 := λ h ↦ hp1v (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp1_1 (h ▸ hp2_2))
  have hp13 : p1 ≠ p3 := λ h ↦ hp1v (mem_inter_unique (lin 1 3 (by decide)) hv0_1 hv0_3 hp1_1 (h ▸ hp3_3))
  have hp23 : p2 ≠ p3 := λ h ↦ hp2v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 hp2_2 (h ▸ hp3_3))
  have ⟨u4, hu4, hu4v, hu4p1⟩ := exists_one_avoid (hB3 1) v0 p1
  have ⟨u5, hu5, hu5v, hu5p2⟩ := exists_one_avoid (hB3 2) v0 p2
  by_cases h03 : (B 0 ∩ B 3).Nonempty
  · have ⟨u6, hu6⟩ := h03; have ⟨hu6_0, hu6_3⟩ := mBoth.mp hu6
    have hu6v : u6 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hu6_0)
    have hu6p2 : u6 ≠ p2 := λ h ↦ hu6v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 (h ▸ hp2_2) hu6_3)
    have hu6p3 : u6 ≠ p3 := λ h ↦ hu6p2 (mem_inter_unique (lin 0 4 (by decide)) hp2_0 hp2_4 hu6_0 (h ▸ hp3_4))
    have ⟨q7, hq7, hq7_2, hq7_6⟩ := exists_one_avoid (hB3 0) p2 u6
    let κ : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_p2_1)
      (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 8) B injB hB3 κ hI mask_O3in_p2_1 hM hIC caseBU_O3in_p2_1 tab_O3in_p2_1 chk_O3in_p2_1
  · have hd03 : Disjoint (B 0) (B 3) := disjEmpty.mpr (noPt.mp h03)
    have ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
    have ⟨q7, q8, hq7, hq8, h78, hq7p, hq8p⟩ := exists_two_avoid (hB3 0) p2
    let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_p2_0)
      (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 9) B injB hB3 κ hI mask_O3in_p2_0 hM hIC caseBU_O3in_p2_0 tab_O3in_p2_0 chk_O3in_p2_0

private lemma solve_chi4_O3in_plain {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4)
    (p1 p2 p3 : Fin n) (hp1_1 : p1 ∈ B 1) (hp1_4 : p1 ∈ B 4)
    (hp2_2 : p2 ∈ B 2) (hp2_4 : p2 ∈ B 4) (hp2_not0 : p2 ∉ B 0)
    (hp3_3 : p3 ∈ B 3) (hp3_4 : p3 ∈ B 4) (hp3_not0 : p3 ∉ B 0)
    (h23ord : (B 0 ∩ B 2).Nonempty ∨ ¬ (B 0 ∩ B 3).Nonempty) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have hv0_not0 : v0 ∉ B 0 := disjR.mp h01 hv0_1
  have hp1_not0 : p1 ∉ B 0 := disjR.mp h01 hp1_1
  have hp1v : p1 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp1_4)
  have hp2v : p2 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp2_4)
  have hp3v : p3 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp3_4)
  have hp12 : p1 ≠ p2 := λ h ↦ hp1v (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp1_1 (h ▸ hp2_2))
  have hp13 : p1 ≠ p3 := λ h ↦ hp1v (mem_inter_unique (lin 1 3 (by decide)) hv0_1 hv0_3 hp1_1 (h ▸ hp3_3))
  have hp23 : p2 ≠ p3 := λ h ↦ hp2v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 hp2_2 (h ▸ hp3_3))
  have ⟨u4, hu4, hu4v, hu4p1⟩ := exists_one_avoid (hB3 1) v0 p1
  by_cases h04 : (B 0 ∩ B 4).Nonempty
  · have ⟨q7, hq7⟩ := h04; have ⟨hq7_0, hq7_4⟩ := mBoth.mp hq7
    have hq7_1 : q7 ≠ p1 := λ h ↦ hp1_not0 (h ▸ hq7_0)
    have hq7_2 : q7 ≠ p2 := λ h ↦ hp2_not0 (h ▸ hq7_0)
    have hq7_3 : q7 ≠ p3 := λ h ↦ hp3_not0 (h ▸ hq7_0)
    by_cases h02 : (B 0 ∩ B 2).Nonempty
    · have ⟨u5, hu5⟩ := h02; have ⟨hu5_0, hu5_2⟩ := mBoth.mp hu5
      have hu5v : u5 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hu5_0)
      have hu5p2 : u5 ≠ p2 := λ h ↦ hp2_not0 (h ▸ hu5_0)
      have hu5q7 : u5 ≠ q7 := λ h ↦ hu5p2 (mem_inter_unique (lin 2 4 (by decide)) hp2_2 hp2_4 hu5_2 (h ▸ hq7_4))
      by_cases h03 : (B 0 ∩ B 3).Nonempty
      · have ⟨u6, hu6⟩ := h03; have ⟨hu6_0, hu6_3⟩ := mBoth.mp hu6
        have hu6v : u6 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hu6_0)
        have hu6p3 : u6 ≠ p3 := λ h ↦ hp3_not0 (h ▸ hu6_0)
        have hu6q7 : u6 ≠ q7 := λ h ↦ hu6p3 (mem_inter_unique (lin 3 4 (by decide)) hp3_3 hp3_4 hu6_3 (h ▸ hq7_4))
        have hu56 : u5 ≠ u6 := λ h ↦ hu5v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 hu5_2 (h ▸ hu6_3))
        let κ : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_2_1)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 8) B injB hB3 κ hI mask_O3in_2_1 hM hIC caseBU_O3in_2_1 tab_O3in_2_1 chk_O3in_2_1
      · have hd03 : Disjoint (B 0) (B 3) := disjEmpty.mpr (noPt.mp h03)
        have ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
        have ⟨q8, hq8, hq8_5, hq8_7⟩ := exists_one_avoid (hB3 0) u5 q7
        let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_1_1)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B injB hB3 κ hI mask_O3in_1_1 hM hIC caseBU_O3in_1_1 tab_O3in_1_1 chk_O3in_1_1
    · have h03 : ¬ (B 0 ∩ B 3).Nonempty := h23ord.resolve_left h02
      have hd02 : Disjoint (B 0) (B 2) := disjEmpty.mpr (noPt.mp h02)
      have hd03 : Disjoint (B 0) (B 3) := disjEmpty.mpr (noPt.mp h03)
      have ⟨u5, hu5, hu5v, hu5p2⟩ := exists_one_avoid (hB3 2) v0 p2
      have ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
      have ⟨q8, q9, hq8, hq9, h89, hq8_7, hq9_7⟩ := exists_two_avoid (hB3 0) q7
      let κ : Fin 10 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8, q9]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_0_1)
        (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 10) B injB hB3 κ hI mask_O3in_0_1 hM hIC caseBU_O3in_0_1 tab_O3in_0_1 chk_O3in_0_1
  · have hd04 : Disjoint (B 0) (B 4) := disjEmpty.mpr (noPt.mp h04)
    by_cases h02 : (B 0 ∩ B 2).Nonempty
    · have ⟨u5, hu5⟩ := h02; have ⟨hu5_0, hu5_2⟩ := mBoth.mp hu5
      have hu5v : u5 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hu5_0)
      have hu5p2 : u5 ≠ p2 := λ h ↦ hp2_not0 (h ▸ hu5_0)
      by_cases h03 : (B 0 ∩ B 3).Nonempty
      · have ⟨u6, hu6⟩ := h03; have ⟨hu6_0, hu6_3⟩ := mBoth.mp hu6
        have hu6v : u6 ≠ v0 := λ h ↦ hv0_not0 (h ▸ hu6_0)
        have hu6p3 : u6 ≠ p3 := λ h ↦ hp3_not0 (h ▸ hu6_0)
        have hu56 : u5 ≠ u6 := λ h ↦ hu5v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 hu5_2 (h ▸ hu6_3))
        have ⟨q7, hq7, hq7_5, hq7_6⟩ := exists_one_avoid (hB3 0) u5 u6
        let κ : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_2_0)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 8) B injB hB3 κ hI mask_O3in_2_0 hM hIC caseBU_O3in_2_0 tab_O3in_2_0 chk_O3in_2_0
      · have hd03 : Disjoint (B 0) (B 3) := disjEmpty.mpr (noPt.mp h03)
        have ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
        have ⟨q7, q8, hq7, hq8, h78, hq7_5, hq8_5⟩ := exists_two_avoid (hB3 0) u5
        let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_1_0)
          (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B injB hB3 κ hI mask_O3in_1_0 hM hIC caseBU_O3in_1_0 tab_O3in_1_0 chk_O3in_1_0
    · have h03 : ¬ (B 0 ∩ B 3).Nonempty := h23ord.resolve_left h02
      have hd02 : Disjoint (B 0) (B 2) := disjEmpty.mpr (noPt.mp h02)
      have hd03 : Disjoint (B 0) (B 3) := disjEmpty.mpr (noPt.mp h03)
      have ⟨u5, hu5, hu5v, hu5p2⟩ := exists_one_avoid (hB3 2) v0 p2
      have ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
      have ⟨q7, q8, q9, hq7, hq8, hq9, h78, h79, h89⟩ := exists_three_in_block (hB3 0)
      let κ : Fin 10 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8, q9]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O3in_0_0)
        (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 10) B injB hB3 κ hI mask_O3in_0_0 hM hIC caseBU_O3in_0_0 tab_O3in_0_0 chk_O3in_0_0

private lemma solve_chi4_O3in {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p1, hp1_1, hp1_4⟩ := meet4 hK4 1 4
  have ⟨p2, hp2_2, hp2_4⟩ := meet4 hK4 2 4
  have ⟨p3, hp3_3, hp3_4⟩ := meet4 hK4 3 4
  by_cases hp2_0 : p2 ∈ B 0
  · exact solve_chi4_O3in_p2 B injB hB3 lin h01 hK4 v0 hv0_1 hv0_2 hv0_3 hv0_4 p2 hp2_0 hp2_2 hp2_4
  · by_cases hp3_0 : p3 ∈ B 0
    · let e : Equiv.Perm (Fin 5) := flipAt 2 3
      have he0 : e 0 = 0 := by decide
      have he1 : e 1 = 1 := by decide
      have he2 : e 2 = 3 := by decide
      have he3 : e 3 = 2 := by decide
      have he4 : e 4 = 4 := by decide
      refine perm_m4_234 B e he0 he1 ?_
      exact solve_chi4_O3in_p2 (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
        (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
        (by dsimp; rw [he0, he1]; exact h01)
        (λ i j hi hj hij ↦ hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm)))
          (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
        v0 (by dsimp; rw [he1]; exact hv0_1) (by dsimp; rw [he2]; exact hv0_3)
        (by dsimp; rw [he3]; exact hv0_2) (by dsimp; rw [he4]; exact hv0_4)
        p3 (by dsimp; rw [he0]; exact hp3_0) (by dsimp; rw [he2]; exact hp3_3) (by dsimp; rw [he4]; exact hp3_4)
    · by_cases h02 : (B 0 ∩ B 2).Nonempty
      · exact solve_chi4_O3in_plain B injB hB3 lin h01 v0 hv0_1 hv0_2 hv0_3 hv0_4
          p1 p2 p3 hp1_1 hp1_4 hp2_2 hp2_4 hp2_0 hp3_3 hp3_4 hp3_0 (Or.inl h02)
      · by_cases h03 : (B 0 ∩ B 3).Nonempty
        · let e : Equiv.Perm (Fin 5) := flipAt 2 3
          have he0 : e 0 = 0 := by decide
          have he1 : e 1 = 1 := by decide
          have he2 : e 2 = 3 := by decide
          have he3 : e 3 = 2 := by decide
          have he4 : e 4 = 4 := by decide
          refine perm_m4_234 B e he0 he1 ?_
          exact solve_chi4_O3in_plain (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
            (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
            (by dsimp; rw [he0, he1]; exact h01)
            v0 (by dsimp; rw [he1]; exact hv0_1) (by dsimp; rw [he2]; exact hv0_3)
            (by dsimp; rw [he3]; exact hv0_2) (by dsimp; rw [he4]; exact hv0_4)
            p1 p3 p2 (by dsimp; rw [he1]; exact hp1_1) (by dsimp; rw [he4]; exact hp1_4)
            (by dsimp; rw [he2]; exact hp3_3) (by dsimp; rw [he4]; exact hp3_4) (by dsimp; rw [he0]; exact hp3_0)
            (by dsimp; rw [he3]; exact hp2_2) (by dsimp; rw [he4]; exact hp2_4) (by dsimp; rw [he0]; exact hp2_0)
            (Or.inl (by dsimp; rw [he0, he2]; exact h03))
        · exact solve_chi4_O3in_plain B injB hB3 lin h01 v0 hv0_1 hv0_2 hv0_3 hv0_4
            p1 p2 p3 hp1_1 hp1_4 hp2_2 hp2_4 hp2_0 hp3_3 hp3_4 hp3_0 (Or.inr h03)

-- Group 4: O2
private lemma solve_chi4_O2_sh {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (hno3 : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k))
    (p3 : Fin n) (hp3_0 : p3 ∈ B 0) (hp3_2 : p3 ∈ B 2) (hp3_3 : p3 ∈ B 3) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p0, hp0_1, hp0_2⟩ := meet4 hK4 1 2
  have ⟨p1, hp1_1, hp1_3⟩ := meet4 hK4 1 3
  have ⟨p2, hp2_1, hp2_4⟩ := meet4 hK4 1 4
  have ⟨p4, hp4_2, hp4_4⟩ := meet4 hK4 2 4
  have ⟨p5, hp5_3, hp5_4⟩ := meet4 hK4 3 4
  have hp01 : p0 ≠ p1 := λ h ↦ noTriple hno3 p0 1 2 3 ⟨hp0_1, hp0_2, h ▸ hp1_3⟩
  have hp02 : p0 ≠ p2 := λ h ↦ noTriple hno3 p0 1 2 4 ⟨hp0_1, hp0_2, h ▸ hp2_4⟩
  have hp12 : p1 ≠ p2 := λ h ↦ noTriple hno3 p1 1 3 4 ⟨hp1_1, hp1_3, h ▸ hp2_4⟩
  have hp03 : p0 ≠ p3 := λ h ↦ noTriple hno3 p0 1 2 3 ⟨hp0_1, hp0_2, h ▸ hp3_3⟩
  have hp04 : p0 ≠ p4 := λ h ↦ noTriple hno3 p0 1 2 4 ⟨hp0_1, hp0_2, h ▸ hp4_4⟩
  have hp34 : p3 ≠ p4 := λ h ↦ noTriple hno3 p3 2 3 4 ⟨hp3_2, hp3_3, h ▸ hp4_4⟩
  have hp13 : p1 ≠ p3 := λ h ↦ noTriple hno3 p1 1 2 3 ⟨hp1_1, h ▸ hp3_2, hp1_3⟩
  have hp15 : p1 ≠ p5 := λ h ↦ noTriple hno3 p1 1 3 4 ⟨hp1_1, hp1_3, h ▸ hp5_4⟩
  have hp35 : p3 ≠ p5 := λ h ↦ noTriple hno3 p3 2 3 4 ⟨hp3_2, hp3_3, h ▸ hp5_4⟩
  have hp24 : p2 ≠ p4 := λ h ↦ noTriple hno3 p2 1 2 4 ⟨hp2_1, h ▸ hp4_2, hp2_4⟩
  have hp25 : p2 ≠ p5 := λ h ↦ noTriple hno3 p2 1 3 4 ⟨hp2_1, h ▸ hp5_3, hp2_4⟩
  have hp45 : p4 ≠ p5 := λ h ↦ noTriple hno3 p4 2 3 4 ⟨hp4_2, h ▸ hp5_3, hp4_4⟩
  by_cases h04 : (B 0 ∩ B 4).Nonempty
  · have ⟨q6, hq6⟩ := h04; have ⟨hq6_0, hq6_4⟩ := mBoth.mp hq6
    have hq6_2 : q6 ≠ p2 := λ h ↦ disjL.mp h01 hq6_0 (h ▸ hp2_1)
    have hq6_3 : q6 ≠ p3 := λ h ↦ noTriple hno3 p3 2 3 4 ⟨hp3_2, hp3_3, h ▸ hq6_4⟩
    have hq6_4' : q6 ≠ p4 := λ h ↦ hq6_3 (mem_inter_unique (lin 0 2 (by decide)) hp3_0 hp3_2 hq6_0 (h ▸ hp4_2))
    have hq6_5 : q6 ≠ p5 := λ h ↦ hq6_3 (mem_inter_unique (lin 0 3 (by decide)) hp3_0 hp3_3 hq6_0 (h ▸ hp5_3))
    have ⟨q7, hq7, hq7_3, hq7_6⟩ := exists_one_avoid (hB3 0) p3 q6
    let κ : Fin 8 → Fin n := ![p0, p1, p2, p3, p4, p5, q6, q7]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O2_sh_1)
      (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 8) B injB hB3 κ hI mask_O2_sh_1 hM hIC caseBU_O2_sh_1 tab_O2_sh_1 chk_O2_sh_1
  · have hd04 : Disjoint (B 0) (B 4) := disjEmpty.mpr (noPt.mp h04)
    have ⟨q6, q7, hq6, hq7, h67, hq6_3, hq7_3⟩ := exists_two_avoid (hB3 0) p3
    let κ : Fin 8 → Fin n := ![p0, p1, p2, p3, p4, p5, q6, q7]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_O2_sh_0)
      (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 8) B injB hB3 κ hI mask_O2_sh_0 hM hIC caseBU_O2_sh_0 tab_O2_sh_0 chk_O2_sh_0

private lemma solve_chi4_O2 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (hno3 : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p3, hp3_2, hp3_3⟩ := meet4 hK4 2 3
  have ⟨p4, hp4_2, hp4_4⟩ := meet4 hK4 2 4
  have ⟨p5, hp5_3, hp5_4⟩ := meet4 hK4 3 4
  by_cases h30 : p3 ∈ B 0
  · exact solve_chi4_O2_sh B injB hB3 lin h01 hK4 hno3 p3 h30 hp3_2 hp3_3
  · by_cases h40 : p4 ∈ B 0
    · let e : Equiv.Perm (Fin 5) := flipAt 3 4
      have he0 : e 0 = 0 := by decide
      have he1 : e 1 = 1 := by decide
      have he2 : e 2 = 2 := by decide
      have he3 : e 3 = 4 := by decide
      refine perm_m4_234 B e he0 he1 ?_
      exact solve_chi4_O2_sh (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
        (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
        (by dsimp; rw [he0, he1]; exact h01)
        (λ i j hi hj hij ↦ hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm)))
          (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
        (λ v i j k hi hj hk hij hik hjk ↦ hno3 v (e i) (e j) (e k)
          (λ h ↦ hi (e.injective (h.trans he0.symm))) (λ h ↦ hj (e.injective (h.trans he0.symm)))
          (λ h ↦ hk (e.injective (h.trans he0.symm))) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk))
        p4 (by dsimp; rw [he0]; exact h40) (by dsimp; rw [he2]; exact hp4_2) (by dsimp; rw [he3]; exact hp4_4)
    · by_cases h50 : p5 ∈ B 0
      · let e : Equiv.Perm (Fin 5) := flipAt 2 4
        have he0 : e 0 = 0 := by decide
        have he1 : e 1 = 1 := by decide
        have he2 : e 2 = 4 := by decide
        have he3 : e 3 = 3 := by decide
        refine perm_m4_234 B e he0 he1 ?_
        exact solve_chi4_O2_sh (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
          (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
          (by dsimp; rw [he0, he1]; exact h01)
          (λ i j hi hj hij ↦ hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm)))
            (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
          (λ v i j k hi hj hk hij hik hjk ↦ hno3 v (e i) (e j) (e k)
            (λ h ↦ hi (e.injective (h.trans he0.symm))) (λ h ↦ hj (e.injective (h.trans he0.symm)))
            (λ h ↦ hk (e.injective (h.trans he0.symm))) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk))
          p5 (by dsimp; rw [he0]; exact h50) (by dsimp; rw [he2]; exact hp5_4) (by dsimp; rw [he3]; exact hp5_3)
      · have ⟨e, he0, he1, hs2, hs3⟩ := exists_perm_234_sort (λ i ↦ decide (B 0 ∩ B i).Nonempty)
        refine perm_m4_234 B e he0 he1 ?_
        let B' := B ∘ e
        have hB'inj : Inj B' := injB.comp e.injective
        have hB'3 : ∀ i, 3 ≤ (B' i).card := λ i ↦ hB3 (e i)
        have lin' : ∀ i j, i ≠ j → (B' i ∩ B' j).card ≤ 1 := λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij)
        have h01' : Disjoint (B' 0) (B' 1) := by simpa [B', he0, he1] using h01
        have hK4' : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B' i ∩ B' j).Nonempty := λ i j hi hj hij ↦
          hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm))) (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij)
        have hno3' : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B' i ∧ v ∈ B' j ∧ v ∈ B' k) :=
          λ v i j k hi hj hk hij hik hjk ↦ hno3 v (e i) (e j) (e k)
            (λ h ↦ hi (e.injective (h.trans he0.symm))) (λ h ↦ hj (e.injective (h.trans he0.symm)))
            (λ h ↦ hk (e.injective (h.trans he0.symm))) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
        have hno_inter0 : ∀ (i j : Fin 5) (v : Fin n), i ≠ 0 → j ≠ 0 → i ≠ 1 → j ≠ 1 → i ≠ j → v ∈ B' i → v ∈ B' j → v ∉ B' 0 := by
          intro i j v hi0 hj0 hi1 hj1 hij hvi hvj hv0
          have hei0 : e i ≠ 0 := λ h ↦ hi0 (e.injective (h.trans he0.symm))
          have hej0 : e j ≠ 0 := λ h ↦ hj0 (e.injective (h.trans he0.symm))
          have hei1 : e i ≠ 1 := λ h ↦ hi1 (e.injective (h.trans he1.symm))
          have hej1 : e j ≠ 1 := λ h ↦ hj1 (e.injective (h.trans he1.symm))
          have heij : e i ≠ e j := e.injective.ne hij
          have hv0' : v ∈ B 0 := by simpa [B', he0] using hv0
          have hvi' : v ∈ B (e i) := hvi
          have hvj' : v ∈ B (e j) := hvj
          generalize ha : e i = a at hei0 hei1 heij hvi'
          generalize hb : e j = b at hej0 hej1 heij hvj'
          fin_cases a <;> fin_cases b <;>
            first | exact hei0 rfl | exact hei1 rfl | exact hej0 rfl | exact hej1 rfl | exact heij rfl
                  | exact h30 (mem_inter_unique (lin 2 3 (by decide)) hp3_2 hp3_3 hvi' hvj' ▸ hv0')
                  | exact h30 (mem_inter_unique (lin 2 3 (by decide)) hp3_2 hp3_3 hvj' hvi' ▸ hv0')
                  | exact h40 (mem_inter_unique (lin 2 4 (by decide)) hp4_2 hp4_4 hvi' hvj' ▸ hv0')
                  | exact h40 (mem_inter_unique (lin 2 4 (by decide)) hp4_2 hp4_4 hvj' hvi' ▸ hv0')
                  | exact h50 (mem_inter_unique (lin 3 4 (by decide)) hp5_3 hp5_4 hvi' hvj' ▸ hv0')
                  | exact h50 (mem_inter_unique (lin 3 4 (by decide)) hp5_3 hp5_4 hvj' hvi' ▸ hv0')
        have ⟨q0, hq0_1, hq0_2⟩ := meet4 hK4' 1 2
        have ⟨q1, hq1_1, hq1_3⟩ := meet4 hK4' 1 3
        have ⟨q2, hq2_1, hq2_4⟩ := meet4 hK4' 1 4
        have ⟨q3, hq3_2, hq3_3⟩ := meet4 hK4' 2 3
        have ⟨q4, hq4_2, hq4_4⟩ := meet4 hK4' 2 4
        have ⟨q5, hq5_3, hq5_4⟩ := meet4 hK4' 3 4
        have hq01 : q0 ≠ q1 := λ h ↦ noTriple hno3' q0 1 2 3 ⟨hq0_1, hq0_2, h ▸ hq1_3⟩
        have hq02 : q0 ≠ q2 := λ h ↦ noTriple hno3' q0 1 2 4 ⟨hq0_1, hq0_2, h ▸ hq2_4⟩
        have hq12 : q1 ≠ q2 := λ h ↦ noTriple hno3' q1 1 3 4 ⟨hq1_1, hq1_3, h ▸ hq2_4⟩
        have hq03 : q0 ≠ q3 := λ h ↦ noTriple hno3' q0 1 2 3 ⟨hq0_1, hq0_2, h ▸ hq3_3⟩
        have hq04 : q0 ≠ q4 := λ h ↦ noTriple hno3' q0 1 2 4 ⟨hq0_1, hq0_2, h ▸ hq4_4⟩
        have hq34 : q3 ≠ q4 := λ h ↦ noTriple hno3' q3 2 3 4 ⟨hq3_2, hq3_3, h ▸ hq4_4⟩
        have hq13 : q1 ≠ q3 := λ h ↦ noTriple hno3' q1 1 2 3 ⟨hq1_1, h ▸ hq3_2, hq1_3⟩
        have hq15 : q1 ≠ q5 := λ h ↦ noTriple hno3' q1 1 3 4 ⟨hq1_1, hq1_3, h ▸ hq5_4⟩
        have hq35 : q3 ≠ q5 := λ h ↦ noTriple hno3' q3 2 3 4 ⟨hq3_2, hq3_3, h ▸ hq5_4⟩
        have hq24 : q2 ≠ q4 := λ h ↦ noTriple hno3' q2 1 2 4 ⟨hq2_1, h ▸ hq4_2, hq2_4⟩
        have hq25 : q2 ≠ q5 := λ h ↦ noTriple hno3' q2 1 3 4 ⟨hq2_1, h ▸ hq5_3, hq2_4⟩
        have hq45 : q4 ≠ q5 := λ h ↦ noTriple hno3' q4 2 3 4 ⟨hq4_2, h ▸ hq5_3, hq4_4⟩
        have hdisj_of_f : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = false → Disjoint (B' 0) (B' i) := λ i hf ↦ by
          simp only [decide_eq_false_iff_not, noPt] at hf
          exact disjEmpty.mpr (by simpa [B', he0] using hf)
        have hne_of_t : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = true → (B' 0 ∩ B' i).Nonempty := λ i ht ↦ by
          simpa [B', he0] using of_decide_eq_true ht
        cases h2 : decide (B 0 ∩ B (e 2)).Nonempty
        · have ⟨h3, h4⟩ := hs2 h2
          have hd02 := hdisj_of_f 2 h2; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
          have ⟨r6, r7, r8, hr6, hr7, hr8, h67, h68, h78⟩ := exists_three_in_block (hB'3 0)
          let κ : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
          have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O2_pr_0)
            (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
          exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 κ hI mask_O2_pr_0 hM hIC caseBU_O2_pr_0 tab_O2_pr_0 chk_O2_pr_0
        · have ⟨r6, hr6⟩ := hne_of_t 2 h2; have ⟨hr6_0, hr6_2⟩ := mBoth.mp hr6
          have hr6_q0 : r6 ≠ q0 := λ h ↦ disjL.mp h01' hr6_0 (h ▸ hq0_1)
          have hr6_q3 : r6 ≠ q3 := λ h ↦ hno_inter0 2 3 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hq3_3) hr6_0
          have hr6_q4 : r6 ≠ q4 := λ h ↦ hno_inter0 2 4 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hq4_4) hr6_0
          cases h3 : decide (B 0 ∩ B (e 3)).Nonempty
          · have h4 := hs3 h3; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
            have ⟨r7, r8, hr7, hr8, h78, hr7_6, hr8_6⟩ := exists_two_avoid (hB'3 0) r6
            let κ : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
            have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O2_pr_1)
              (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
            exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 κ hI mask_O2_pr_1 hM hIC caseBU_O2_pr_1 tab_O2_pr_1 chk_O2_pr_1
          · have ⟨r7, hr7⟩ := hne_of_t 3 h3; have ⟨hr7_0, hr7_3⟩ := mBoth.mp hr7
            have hr7_q1 : r7 ≠ q1 := λ h ↦ disjL.mp h01' hr7_0 (h ▸ hq1_1)
            have hr7_q3 : r7 ≠ q3 := λ h ↦ hno_inter0 2 3 r7 (by decide) (by decide) (by decide) (by decide) (by decide) (h ▸ hq3_2) hr7_3 hr7_0
            have hr7_q5 : r7 ≠ q5 := λ h ↦ hno_inter0 3 4 r7 (by decide) (by decide) (by decide) (by decide) (by decide) hr7_3 (h ▸ hq5_4) hr7_0
            have hr67 : r6 ≠ r7 := λ h ↦ hno_inter0 2 3 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hr7_3) hr6_0
            cases h4 : decide (B 0 ∩ B (e 4)).Nonempty
            · have hd04 := hdisj_of_f 4 h4
              have ⟨r8, hr8, hr8_6, hr8_7⟩ := exists_one_avoid (hB'3 0) r6 r7
              let κ : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
              have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O2_pr_2)
                (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
              exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 κ hI mask_O2_pr_2 hM hIC caseBU_O2_pr_2 tab_O2_pr_2 chk_O2_pr_2
            · have ⟨r8, hr8⟩ := hne_of_t 4 h4; have ⟨hr8_0, hr8_4⟩ := mBoth.mp hr8
              have hr8_q2 : r8 ≠ q2 := λ h ↦ disjL.mp h01' hr8_0 (h ▸ hq2_1)
              have hr8_q4 : r8 ≠ q4 := λ h ↦ hno_inter0 2 4 r8 (by decide) (by decide) (by decide) (by decide) (by decide) (h ▸ hq4_2) hr8_4 hr8_0
              have hr8_q5 : r8 ≠ q5 := λ h ↦ hno_inter0 3 4 r8 (by decide) (by decide) (by decide) (by decide) (by decide) (h ▸ hq5_3) hr8_4 hr8_0
              have hr68 : r6 ≠ r8 := λ h ↦ hno_inter0 2 4 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hr8_4) hr6_0
              have hr78 : r7 ≠ r8 := λ h ↦ hno_inter0 3 4 r7 (by decide) (by decide) (by decide) (by decide) (by decide) hr7_3 (h ▸ hr8_4) hr7_0
              let κ : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
              have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin' (κ := κ) (mask := mask_O2_pr_3)
                (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
              exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 κ hI mask_O2_pr_3 hM hIC caseBU_O2_pr_3 tab_O2_pr_3 chk_O2_pr_3

lemma solve_chi4 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  by_cases h4 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∈ B 2 ∧ v0 ∈ B 3 ∧ v0 ∈ B 4
  · have ⟨v0, h1, h2, h3, h4'⟩ := h4
    exact solve_chi4_O4 B injB hB3 lin h01 v0 h1 h2 h3 h4'
  · by_cases h3tr : ∃ v0 : Fin n, v0 ∉ B 1 ∧ v0 ∈ B 2 ∧ v0 ∈ B 3 ∧ v0 ∈ B 4
    · have ⟨v0, h1, h2, h3, h4'⟩ := h3tr
      exact solve_chi4_O3tr B injB hB3 lin h01 hK4 v0 h1 h2 h3 h4'
    · by_cases h3in4 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∈ B 2 ∧ v0 ∈ B 3 ∧ v0 ∉ B 4
      · have ⟨v0, h1, h2, h3, h4'⟩ := h3in4
        exact solve_chi4_O3in B injB hB3 lin h01 hK4 v0 h1 h2 h3 h4'
      · by_cases h3in3 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∈ B 2 ∧ v0 ∉ B 3 ∧ v0 ∈ B 4
        · have ⟨v0, h1, h2, h3, h4'⟩ := h3in3
          let e : Equiv.Perm (Fin 5) := flipAt 3 4
          have he0 : e 0 = 0 := by decide
          have he1 : e 1 = 1 := by decide
          have he2 : e 2 = 2 := by decide
          have he3 : e 3 = 4 := by decide
          have he4 : e 4 = 3 := by decide
          refine perm_m4_234 B e he0 he1 ?_
          exact solve_chi4_O3in (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
            (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
            (by dsimp; rw [he0, he1]; exact h01)
            (λ i j hi hj hij ↦ hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm)))
              (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
            v0 (by dsimp; rw [he1]; exact h1) (by dsimp; rw [he2]; exact h2)
            (by dsimp; rw [he3]; exact h4') (by dsimp; rw [he4]; exact h3)
        · by_cases h3in2 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∉ B 2 ∧ v0 ∈ B 3 ∧ v0 ∈ B 4
          · have ⟨v0, h1, h2, h3, h4'⟩ := h3in2
            let e : Equiv.Perm (Fin 5) := flipAt 2 4
            have he0 : e 0 = 0 := by decide
            have he1 : e 1 = 1 := by decide
            have he2 : e 2 = 4 := by decide
            have he3 : e 3 = 3 := by decide
            have he4 : e 4 = 2 := by decide
            refine perm_m4_234 B e he0 he1 ?_
            exact solve_chi4_O3in (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
              (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
              (by dsimp; rw [he0, he1]; exact h01)
              (λ i j hi hj hij ↦ hK4 (e i) (e j) (λ h ↦ hi (e.injective (h.trans he0.symm)))
                (λ h ↦ hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
              v0 (by dsimp; rw [he1]; exact h1) (by dsimp; rw [he2]; exact h4')
              (by dsimp; rw [he3]; exact h3) (by dsimp; rw [he4]; exact h2)
          · refine solve_chi4_O2 B injB hB3 lin h01 hK4 (λ v i j k hi hj hk hij hik hjk ⟨hvi, hvj, hvk⟩ ↦ ?_)
            have h3le : 3 ≤ (if v ∈ B 1 then 1 else 0) + (if v ∈ B 2 then 1 else 0) +
                (if v ∈ B 3 then 1 else 0) + (if v ∈ B 4 then 1 else 0) := by
              have hsum : ∑ x ∈ ({1, 2, 3, 4} : Finset (Fin 5)), (if v ∈ B x then 1 else 0) =
                  (if v ∈ B 1 then 1 else 0) + (if v ∈ B 2 then 1 else 0) +
                  (if v ∈ B 3 then 1 else 0) + (if v ∈ B 4 then 1 else 0) := by
                rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]; ring
              rw [← hsum]
              have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ {1, 2, 3, 4} := by
                intro x hx; simp only [mIns, mOne] at hx
                rcases hx with rfl | rfl | rfl <;> fin_cases x <;> simp_all
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := λ x : Fin 5 => if v ∈ B x then 1 else 0) hsub (λ _ _ _ ↦ Nat.zero_le _)
              rw [sum_insert (by simp [hij, hik]), sum_pair hjk, if_pos hvi, if_pos hvj, if_pos hvk] at hle
              omega
            by_cases h1 : v ∈ B 1 <;> by_cases h2 : v ∈ B 2 <;> by_cases h3 : v ∈ B 3 <;> by_cases h4' : v ∈ B 4
            · exact h4 ⟨v, h1, h2, h3, h4'⟩
            · exact h3in4 ⟨v, h1, h2, h3, h4'⟩
            · exact h3in3 ⟨v, h1, h2, h3, h4'⟩
            · simp [h1, h2, h3, h4'] at h3le
            · exact h3in2 ⟨v, h1, h2, h3, h4'⟩
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · exact h3tr ⟨v, h1, h2, h3, h4'⟩
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le

end Chi4Solver

section K5Solver

private lemma perm_m5_result {n : ℕ} (B : Fin 5 → Finset (Fin n)) (e : Equiv.Perm (Fin 5))
    (hres : ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image (B ∘ e)) (B ∘ e),
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image (B ∘ e)).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨F, hF⟩ := hres
  have hH : (Ω : Finset (Fin 5)).image (B ∘ e) = (Ω : Finset (Fin 5)).image B := by
    ext X; simp only [mImg, inU, true_and, Function.comp_apply]
    exact ⟨λ ⟨i, hi⟩ ↦ ⟨e i, hi⟩, λ ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  let F' : MatchFamily ((Ω : Finset (Fin 5)).image B) B :=
    { M := λ c ↦ F.M (e.symm c)
      card_two := λ c x hx ↦ F.card_two (e.symm c) x hx
      not_sub := λ c x hx E hE ↦ F.not_sub (e.symm c) x hx E (hH.symm ▸ hE)
      avoids := λ c x hx ↦ by
        have := F.avoids (e.symm c) x hx
        simpa [Function.comp_apply] using this
      is_match := λ c x hx y hy hne ↦ F.is_match (e.symm c) x hx y hy hne
      edge_disj := λ c₁ c₂ hne ↦ F.edge_disj (e.symm c₁) (e.symm c₂) (e.symm.injective.ne hne) }
  refine ⟨F', λ v ↦ ?_⟩
  have hcov : cov F' v = cov F v := by
    unfold cov
    refine card_bij (λ c _ ↦ e.symm c) (λ c hc ↦ ?_) (λ c₁ _ c₂ _ h ↦ e.symm.injective h) (λ c hc ↦ ?_)
    · simp only [mFilt, inU, true_and] at hc ⊢; exact hc
    · refine ⟨e c, ?_, by simp⟩
      simp only [mFilt, inU, true_and] at hc ⊢
      simpa [F', isMatched] using hc
  rw [hcov, ← hH]
  exact hF v

private lemma solve_K5_T5 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (v0 : Fin n) (hv0 : ∀ i : Fin 5, v0 ∈ B i) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have hv0_0 := hv0 0; have hv0_1 := hv0 1; have hv0_2 := hv0 2; have hv0_3 := hv0 3; have hv0_4 := hv0 4
  have ⟨u0, w0, hu0, hw0, huw0, hu0v, hw0v⟩ := exists_two_avoid (hB3 0) v0
  have ⟨u1, w1, hu1, hw1, huw1, hu1v, hw1v⟩ := exists_two_avoid (hB3 1) v0
  have ⟨u2, w2, hu2, hw2, huw2, hu2v, hw2v⟩ := exists_two_avoid (hB3 2) v0
  have ⟨u3, w3, hu3, hw3, huw3, hu3v, hw3v⟩ := exists_two_avoid (hB3 3) v0
  have ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB3 4) v0
  let κ : Fin 11 → Fin n := ![v0, u0, w0, u1, w1, u2, w2, u3, w3, u4, w4]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_K5_T5)
    (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 11) B injB hB3 κ hI mask_K5_T5 hM hIC mode_K5_T5 tab_K5_T5 chk_K5_T5

private lemma solve_K5_T4 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p1, hp1_0, hp1_4⟩ := meet5 hK5 0 4
  have ⟨p2, hp2_1, hp2_4⟩ := meet5 hK5 1 4
  have ⟨p3, hp3_2, hp3_4⟩ := meet5 hK5 2 4
  have ⟨p4, hp4_3, hp4_4⟩ := meet5 hK5 3 4
  have ⟨q0, hq0, hq0_v0, hq0_p1⟩ := exists_one_avoid (hB3 0) v0 p1
  have ⟨q1, hq1, hq1_v0, hq1_p2⟩ := exists_one_avoid (hB3 1) v0 p2
  have ⟨q2, hq2, hq2_v0, hq2_p3⟩ := exists_one_avoid (hB3 2) v0 p3
  have ⟨q3, hq3, hq3_v0, hq3_p4⟩ := exists_one_avoid (hB3 3) v0 p4
  have hp1v : p1 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp1_4)
  have hp2v : p2 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp2_4)
  have hp3v : p3 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp3_4)
  have hp4v : p4 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp4_4)
  have hp12 : p1 ≠ p2 := λ h ↦ hp1v (mem_inter_unique (lin 0 1 (by decide)) hv0_0 hv0_1 hp1_0 (h ▸ hp2_1))
  have hp13 : p1 ≠ p3 := λ h ↦ hp1v (mem_inter_unique (lin 0 2 (by decide)) hv0_0 hv0_2 hp1_0 (h ▸ hp3_2))
  have hp14 : p1 ≠ p4 := λ h ↦ hp1v (mem_inter_unique (lin 0 3 (by decide)) hv0_0 hv0_3 hp1_0 (h ▸ hp4_3))
  have hp23 : p2 ≠ p3 := λ h ↦ hp2v (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp2_1 (h ▸ hp3_2))
  have hp24 : p2 ≠ p4 := λ h ↦ hp2v (mem_inter_unique (lin 1 3 (by decide)) hv0_1 hv0_3 hp2_1 (h ▸ hp4_3))
  have hp34 : p3 ≠ p4 := λ h ↦ hp3v (mem_inter_unique (lin 2 3 (by decide)) hv0_2 hv0_3 hp3_2 (h ▸ hp4_3))
  let κ : Fin 9 → Fin n := ![v0, p1, p2, p3, p4, q0, q1, q2, q3]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_K5_T4)
    (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 9) B injB hB3 κ hI mask_K5_T4 hM hIC mode_K5_T4 tab_K5_T4 chk_K5_T4

private lemma solve_K5_T3a {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (v0 v1 : Fin n) (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∉ B 3) (hv0_4 : v0 ∉ B 4)
    (hv1_0 : v1 ∈ B 0) (hv1_3 : v1 ∈ B 3) (hv1_4 : v1 ∈ B 4) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have hv10 : v1 ≠ v0 := λ h ↦ hv0_3 (h ▸ hv1_3)
  have hv1_1 : v1 ∉ B 1 := λ h ↦ hv10 (mem_inter_unique (lin 0 1 (by decide)) hv0_0 hv0_1 hv1_0 h)
  have hv1_2 : v1 ∉ B 2 := λ h ↦ hv10 (mem_inter_unique (lin 0 2 (by decide)) hv0_0 hv0_2 hv1_0 h)
  have ⟨q0, hq0, hq0_v0, hq0_v1⟩ := exists_one_avoid (hB3 0) v0 v1
  have ⟨p13, hp13_1, hp13_3⟩ := meet5 hK5 1 3
  have ⟨p14, hp14_1, hp14_4⟩ := meet5 hK5 1 4
  have ⟨p23, hp23_2, hp23_3⟩ := meet5 hK5 2 3
  have ⟨p24, hp24_2, hp24_4⟩ := meet5 hK5 2 4
  have hp13_v0 : p13 ≠ v0 := λ h ↦ hv0_3 (h ▸ hp13_3)
  have hp13_v1 : p13 ≠ v1 := λ h ↦ hv1_1 (h ▸ hp13_1)
  have hp14_v0 : p14 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp14_4)
  have hp14_v1 : p14 ≠ v1 := λ h ↦ hv1_1 (h ▸ hp14_1)
  have hp23_v0 : p23 ≠ v0 := λ h ↦ hv0_3 (h ▸ hp23_3)
  have hp23_v1 : p23 ≠ v1 := λ h ↦ hv1_2 (h ▸ hp23_2)
  have hp24_v0 : p24 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp24_4)
  have hp24_v1 : p24 ≠ v1 := λ h ↦ hv1_2 (h ▸ hp24_2)
  have hp1314 : p13 ≠ p14 := λ h ↦ hp13_v1 (mem_inter_unique (lin 3 4 (by decide)) hv1_3 hv1_4 hp13_3 (h ▸ hp14_4))
  have hp2324 : p23 ≠ p24 := λ h ↦ hp23_v1 (mem_inter_unique (lin 3 4 (by decide)) hv1_3 hv1_4 hp23_3 (h ▸ hp24_4))
  have hp1323 : p13 ≠ p23 := λ h ↦ hp13_v0 (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp13_1 (h ▸ hp23_2))
  have hp1424 : p14 ≠ p24 := λ h ↦ hp14_v0 (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp14_1 (h ▸ hp24_2))
  let κ : Fin 7 → Fin n := ![v0, v1, q0, p13, p14, p23, p24]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_K5_T3a)
    (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 7) B injB hB3 κ hI mask_K5_T3a hM hIC mode_K5_T3a tab_K5_T3a chk_K5_T3a

private lemma solve_K5_T3b {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (v0 v7 : Fin n) (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∉ B 3) (hv0_4 : v0 ∉ B 4)
    (hv7_3 : v7 ∈ B 3) (hv7_4 : v7 ∈ B 4) (hv7_0 : v7 ∉ B 0) (hv7_1 : v7 ∉ B 1) (hv7_2 : v7 ∉ B 2) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p03, hp03_0, hp03_3⟩ := meet5 hK5 0 3
  have ⟨p04, hp04_0, hp04_4⟩ := meet5 hK5 0 4
  have ⟨p13, hp13_1, hp13_3⟩ := meet5 hK5 1 3
  have ⟨p14, hp14_1, hp14_4⟩ := meet5 hK5 1 4
  have ⟨p23, hp23_2, hp23_3⟩ := meet5 hK5 2 3
  have ⟨p24, hp24_2, hp24_4⟩ := meet5 hK5 2 4
  have h03_v0 : p03 ≠ v0 := λ h ↦ hv0_3 (h ▸ hp03_3)
  have h04_v0 : p04 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp04_4)
  have h13_v0 : p13 ≠ v0 := λ h ↦ hv0_3 (h ▸ hp13_3)
  have h14_v0 : p14 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp14_4)
  have h23_v0 : p23 ≠ v0 := λ h ↦ hv0_3 (h ▸ hp23_3)
  have h24_v0 : p24 ≠ v0 := λ h ↦ hv0_4 (h ▸ hp24_4)
  have h03_v7 : p03 ≠ v7 := λ h ↦ hv7_0 (h ▸ hp03_0)
  have h04_v7 : p04 ≠ v7 := λ h ↦ hv7_0 (h ▸ hp04_0)
  have h13_v7 : p13 ≠ v7 := λ h ↦ hv7_1 (h ▸ hp13_1)
  have h14_v7 : p14 ≠ v7 := λ h ↦ hv7_1 (h ▸ hp14_1)
  have h23_v7 : p23 ≠ v7 := λ h ↦ hv7_2 (h ▸ hp23_2)
  have h24_v7 : p24 ≠ v7 := λ h ↦ hv7_2 (h ▸ hp24_2)
  have h0304 : p03 ≠ p04 := λ h ↦ h03_v7 (mem_inter_unique (lin 3 4 (by decide)) hv7_3 hv7_4 hp03_3 (h ▸ hp04_4))
  have h1314 : p13 ≠ p14 := λ h ↦ h13_v7 (mem_inter_unique (lin 3 4 (by decide)) hv7_3 hv7_4 hp13_3 (h ▸ hp14_4))
  have h2324 : p23 ≠ p24 := λ h ↦ h23_v7 (mem_inter_unique (lin 3 4 (by decide)) hv7_3 hv7_4 hp23_3 (h ▸ hp24_4))
  have h0313 : p03 ≠ p13 := λ h ↦ h03_v0 (mem_inter_unique (lin 0 1 (by decide)) hv0_0 hv0_1 hp03_0 (h ▸ hp13_1))
  have h0323 : p03 ≠ p23 := λ h ↦ h03_v0 (mem_inter_unique (lin 0 2 (by decide)) hv0_0 hv0_2 hp03_0 (h ▸ hp23_2))
  have h1323 : p13 ≠ p23 := λ h ↦ h13_v0 (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp13_1 (h ▸ hp23_2))
  have h0414 : p04 ≠ p14 := λ h ↦ h04_v0 (mem_inter_unique (lin 0 1 (by decide)) hv0_0 hv0_1 hp04_0 (h ▸ hp14_1))
  have h0424 : p04 ≠ p24 := λ h ↦ h04_v0 (mem_inter_unique (lin 0 2 (by decide)) hv0_0 hv0_2 hp04_0 (h ▸ hp24_2))
  have h1424 : p14 ≠ p24 := λ h ↦ h14_v0 (mem_inter_unique (lin 1 2 (by decide)) hv0_1 hv0_2 hp14_1 (h ▸ hp24_2))
  let κ : Fin 8 → Fin n := ![v0, p03, p04, p13, p14, p23, p24, v7]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_K5_T3b)
    (by decide) (by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 8) B injB hB3 κ hI mask_K5_T3b hM hIC mode_K5_T3b tab_K5_T3b chk_K5_T3b

private lemma solve_K5_T2 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (hno3 : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  have ⟨p01, hp01_0, hp01_1⟩ := meet5 hK5 0 1
  have ⟨p02, hp02_0, hp02_2⟩ := meet5 hK5 0 2
  have ⟨p03, hp03_0, hp03_3⟩ := meet5 hK5 0 3
  have ⟨p04, hp04_0, hp04_4⟩ := meet5 hK5 0 4
  have ⟨p12, hp12_1, hp12_2⟩ := meet5 hK5 1 2
  have ⟨p13, hp13_1, hp13_3⟩ := meet5 hK5 1 3
  have ⟨p14, hp14_1, hp14_4⟩ := meet5 hK5 1 4
  have ⟨p23, hp23_2, hp23_3⟩ := meet5 hK5 2 3
  have ⟨p24, hp24_2, hp24_4⟩ := meet5 hK5 2 4
  have ⟨p34, hp34_3, hp34_4⟩ := meet5 hK5 3 4
  let κ : Fin 10 → Fin n := ![p01, p02, p03, p04, p12, p13, p14, p23, p24, p34]
  have hpos_ok : Checks (slots mask_K5_T2) (λ p ↦ κ p.1 ∈ B p.2) :=
    by repeat' (first | apply And.intro | exact True.intro | assumption | exact Ne.symm (by assumption))
  have hpos : ∀ a : Fin 10, ∀ i : Fin 5, mask_K5_T2 a i = true → κ a ∈ B i :=
    λ a i hai ↦ checks.mp hpos_ok (a,i) (slot hai)
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs lin (κ := κ) (mask := mask_K5_T2)
    (by decide) ⟨hpos_ok, True.intro, checks.mpr (λ p hp hEq ↦ by
      have hex : (slots (together mask_K5_T2)).all (λ p ↦ (fins 5).any (λ i ↦
        (fins 5).any (λ j ↦ (fins 5).any (λ k ↦
          i != j && i != k && j != k && mask_K5_T2 p.1 i && mask_K5_T2 p.1 j && mask_K5_T2 p.2 k)))) = true := by decide +kernel
      have h1 := allT.mp hex p hp
      have ⟨i, _, hi⟩ := anyT.mp h1
      have ⟨j, _, hj⟩ := anyT.mp hi
      have ⟨k, _, hk⟩ := anyT.mp hj
      simp only [andT, bne_iff_ne] at hk
      exact hno3 (κ p.1) i j k hk.1.1.1.1.1 hk.1.1.1.1.2 hk.1.1.1.2
        ⟨hpos p.1 i hk.1.1.2, hpos p.1 j hk.1.2, hEq ▸ hpos p.2 k hk.2⟩)⟩
  exact solve_m5_pattern (by decide : 0 < 10) B injB hB3 κ hI mask_K5_T2 hM hIC mode_K5_T2 tab_K5_T2 chk_K5_T2

lemma solve_K5 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  by_cases h5 : ∃ v0 : Fin n, ∀ i : Fin 5, v0 ∈ B i
  · have ⟨v0, hv0⟩ := h5
    exact solve_K5_T5 B injB hB3 lin v0 hv0
  · by_cases h4 : ∃ v0 : Fin n, ∃ k : Fin 5, v0 ∉ B k ∧ ∀ i : Fin 5, i ≠ k → v0 ∈ B i
    · have ⟨v0, k, hnk, hmk⟩ := h4
      let e : Equiv.Perm (Fin 5) := flipAt k 4
      refine perm_m5_result B e ?_
      apply solve_K5_T4 (B ∘ e) (injB.comp e.injective) (λ i ↦ hB3 (e i))
        (λ i j hij ↦ lin (e i) (e j) (e.injective.ne hij))
        (λ i j hij ↦ hK5 (e i) (e j) (e.injective.ne hij)) v0
      · exact hmk (e 0) (λ h ↦ by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · exact hmk (e 1) (λ h ↦ by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · exact hmk (e 2) (λ h ↦ by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · exact hmk (e 3) (λ h ↦ by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · simpa [e] using hnk
    · by_cases h3 : ∃ v0 : Fin n, ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v0 ∈ B i ∧ v0 ∈ B j ∧ v0 ∈ B k
      · have ⟨v0, i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩ := h3
        have hrem : (Ω \ ({i, j, k} : Finset (Fin 5))).card = 2 := by
          have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ Ω := subset_univ _
          rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin]
          have hi_not : i ∉ ({j, k} : Finset (Fin 5)) := by simp [hij, hik]
          rw [insC hi_not, card_pair hjk]
        have ⟨r, s, hrs, hreq⟩ := card_eq_two.mp hrem
        have hr_mem : r ∈ Ω \ ({i, j, k} : Finset (Fin 5)) := by rw [hreq]; simp
        have hs_mem : s ∈ Ω \ ({i, j, k} : Finset (Fin 5)) := by rw [hreq]; simp
        have hri : r ≠ i := λ h ↦ (mDiff.mp hr_mem).2 (by simp [h])
        have hrj : r ≠ j := λ h ↦ (mDiff.mp hr_mem).2 (by simp [h])
        have hrk : r ≠ k := λ h ↦ (mDiff.mp hr_mem).2 (by simp [h])
        have hsi : s ≠ i := λ h ↦ (mDiff.mp hs_mem).2 (by simp [h])
        have hsj : s ≠ j := λ h ↦ (mDiff.mp hs_mem).2 (by simp [h])
        have hsk : s ≠ k := λ h ↦ (mDiff.mp hs_mem).2 (by simp [h])
        let f : Fin 5 → Fin 5 := ![i, j, k, r, s]
        have hfinj : Inj f := by
          intro a b hab; fin_cases a <;> fin_cases b <;>
            simp [f] at hab ⊢ <;>
            first | exact absurd hab hij | exact absurd hab hik | exact absurd hab hjk |
                    exact absurd hab hri.symm | exact absurd hab hrj.symm | exact absurd hab hrk.symm |
                    exact absurd hab hsi.symm | exact absurd hab hsj.symm | exact absurd hab hsk.symm |
                    exact absurd hab hrs | exact absurd hab hij.symm | exact absurd hab hik.symm |
                    exact absurd hab hjk.symm | exact absurd hab hri | exact absurd hab hrj |
                    exact absurd hab hrk | exact absurd hab hsi | exact absurd hab hsj |
                    exact absurd hab hsk | exact absurd hab hrs.symm
        let e : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        have hv0_not_r : v0 ∉ B r := λ hvr ↦ by
          by_cases hvs : v0 ∈ B s
          · exact h5 ⟨v0, λ t ↦ by
              have ht := e.surjective t; obtain ⟨a, rfl⟩ := ht
              fin_cases a <;> simpa [e, f] using (by assumption)⟩
          · exact h4 ⟨v0, s, hvs, λ t hts ↦ by
              have ht := e.surjective t; obtain ⟨a, rfl⟩ := ht
              fin_cases a
              · simpa [e, f] using hvi
              · simpa [e, f] using hvj
              · simpa [e, f] using hvk
              · simpa [e, f] using hvr
              · exact (hts (by simp [e, f])).elim⟩
        have hv0_not_s : v0 ∉ B s := λ hvs ↦
          h4 ⟨v0, r, hv0_not_r, λ t htr ↦ by
            have ht := e.surjective t; obtain ⟨a, rfl⟩ := ht
            fin_cases a
            · simpa [e, f] using hvi
            · simpa [e, f] using hvj
            · simpa [e, f] using hvk
            · exact (htr (by simp [e, f])).elim
            · simpa [e, f] using hvs⟩
        have ⟨p, hp⟩ := hK5 r s hrs
        have ⟨hpr, hps⟩ := mBoth.mp hp
        by_cases hpi : p ∈ B i
        · refine perm_m5_result B e ?_
          exact solve_K5_T3a (B ∘ e) (injB.comp e.injective) (λ a ↦ hB3 (e a))
            (λ a b hab ↦ lin (e a) (e b) (e.injective.ne hab))
            (λ a b hab ↦ hK5 (e a) (e b) (e.injective.ne hab))
            v0 p hvi hvj hvk hv0_not_r hv0_not_s hpi hpr hps
        · by_cases hpj : p ∈ B j
          · let e' : Equiv.Perm (Fin 5) := (flipAt 0 1).trans e
            have he0 : e' 0 = j := by change f (flipAt (0 : Fin 5) 1 0) = j; rw [show flipAt (0 : Fin 5) 1 0 = 1 by decide]; rfl
            have he1 : e' 1 = i := by change f (flipAt (0 : Fin 5) 1 1) = i; rw [show flipAt (0 : Fin 5) 1 1 = 0 by decide]; rfl
            have he2 : e' 2 = k := by change f (flipAt (0 : Fin 5) 1 2) = k; rw [show flipAt (0 : Fin 5) 1 2 = 2 by decide]; rfl
            have he3 : e' 3 = r := by change f (flipAt (0 : Fin 5) 1 3) = r; rw [show flipAt (0 : Fin 5) 1 3 = 3 by decide]; rfl
            have he4 : e' 4 = s := by change f (flipAt (0 : Fin 5) 1 4) = s; rw [show flipAt (0 : Fin 5) 1 4 = 4 by decide]; rfl
            refine perm_m5_result B e' ?_
            exact solve_K5_T3a (B ∘ e') (injB.comp e'.injective) (λ a ↦ hB3 (e' a))
              (λ a b hab ↦ lin (e' a) (e' b) (e'.injective.ne hab))
              (λ a b hab ↦ hK5 (e' a) (e' b) (e'.injective.ne hab))
              v0 p (by dsimp; rw [he0]; exact hvj) (by dsimp; rw [he1]; exact hvi) (by dsimp; rw [he2]; exact hvk)
              (by dsimp; rw [he3]; exact hv0_not_r) (by dsimp; rw [he4]; exact hv0_not_s)
              (by dsimp; rw [he0]; exact hpj) (by dsimp; rw [he3]; exact hpr) (by dsimp; rw [he4]; exact hps)
          · by_cases hpk : p ∈ B k
            · let e' : Equiv.Perm (Fin 5) := (flipAt 0 2).trans e
              have he0 : e' 0 = k := by change f (flipAt (0 : Fin 5) 2 0) = k; rw [show flipAt (0 : Fin 5) 2 0 = 2 by decide]; rfl
              have he1 : e' 1 = j := by change f (flipAt (0 : Fin 5) 2 1) = j; rw [show flipAt (0 : Fin 5) 2 1 = 1 by decide]; rfl
              have he2 : e' 2 = i := by change f (flipAt (0 : Fin 5) 2 2) = i; rw [show flipAt (0 : Fin 5) 2 2 = 0 by decide]; rfl
              have he3 : e' 3 = r := by change f (flipAt (0 : Fin 5) 2 3) = r; rw [show flipAt (0 : Fin 5) 2 3 = 3 by decide]; rfl
              have he4 : e' 4 = s := by change f (flipAt (0 : Fin 5) 2 4) = s; rw [show flipAt (0 : Fin 5) 2 4 = 4 by decide]; rfl
              refine perm_m5_result B e' ?_
              exact solve_K5_T3a (B ∘ e') (injB.comp e'.injective) (λ a ↦ hB3 (e' a))
                (λ a b hab ↦ lin (e' a) (e' b) (e'.injective.ne hab))
                (λ a b hab ↦ hK5 (e' a) (e' b) (e'.injective.ne hab))
                v0 p (by dsimp; rw [he0]; exact hvk) (by dsimp; rw [he1]; exact hvj) (by dsimp; rw [he2]; exact hvi)
                (by dsimp; rw [he3]; exact hv0_not_r) (by dsimp; rw [he4]; exact hv0_not_s)
                (by dsimp; rw [he0]; exact hpk) (by dsimp; rw [he3]; exact hpr) (by dsimp; rw [he4]; exact hps)
            · refine perm_m5_result B e ?_
              exact solve_K5_T3b (B ∘ e) (injB.comp e.injective) (λ a ↦ hB3 (e a))
                (λ a b hab ↦ lin (e a) (e b) (e.injective.ne hab))
                (λ a b hab ↦ hK5 (e a) (e b) (e.injective.ne hab))
                v0 p hvi hvj hvk hv0_not_r hv0_not_s hpr hps hpi hpj hpk
      · push Not at h3
        exact solve_K5_T2 B injB hB3 lin hK5 (λ v i j k hij hik hjk ⟨hi, hj, hk⟩ ↦ h3 v i j k hij hik hjk hi hj hk)

end K5Solver

section K23eSolver

set_option maxHeartbeats 600000 in
lemma solve_K23e_subA {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h02 : Disjoint (B 0) (B 2)) (h12 : Disjoint (B 1) (B 2))
    (p34 : Fin n) (hp34_3 : p34 ∈ B 3) (hp34_4 : p34 ∈ B 4)
    (hp34_0 : p34 ∉ B 0) (hp34_1 : p34 ∉ B 1) (hp34_2 : p34 ∉ B 2)
    (h03 : (B 0 ∩ B 3).Nonempty) (h04 : (B 0 ∩ B 4).Nonempty)
    (h13 : (B 1 ∩ B 3).Nonempty) (h14 : (B 1 ∩ B 4).Nonempty)
    (h23 : (B 2 ∩ B 3).Nonempty) (h24 : (B 2 ∩ B 4).Nonempty) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1 ∪ B 2, B 3, B 4],
      ∀ v : Fin n, 3 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  let ℋ : Finset (Finset (Fin n)) := (Ω : Finset (Fin 5)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1 ∪ B 2, B 3, B 4]
  let Z : Finset (Fin n) := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
  have hZB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mDiff.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · simp only [S, Matrix.cons_val_zero, Fin.zero_eta, mOr, not_or]
      exact ⟨⟨hZB v hv 0, hZB v hv 1⟩, hZB v hv 2⟩
    · simpa [S] using hZB v hv 3
    · simpa [S] using hZB v hv 4
  have hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ ℋ, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩; obtain ⟨i, _, rfl⟩ := mImg.mp hE; exact hZB z hz i hzE
  -- Key sizes: |B 3| >= 4, |B 4| >= 4, and for i in {0,1,2}, |B i \ (B 3 u B 4)| <= 1 when |B i| = 3!
  have ⟨p03, hp03⟩ := h03; have ⟨hp03_0, hp03_3⟩ := mBoth.mp hp03
  have ⟨p04, hp04⟩ := h04; have ⟨hp04_0, hp04_4⟩ := mBoth.mp hp04
  have ⟨p13, hp13⟩ := h13; have ⟨hp13_1, hp13_3⟩ := mBoth.mp hp13
  have ⟨p14, hp14⟩ := h14; have ⟨hp14_1, hp14_4⟩ := mBoth.mp hp14
  have ⟨p23, hp23⟩ := h23; have ⟨hp23_2, hp23_3⟩ := mBoth.mp hp23
  have ⟨p24, hp24⟩ := h24; have ⟨hp24_2, hp24_4⟩ := mBoth.mp hp24
  have hB3_ge4 : 4 ≤ (B 3).card := by
    have hsub : ({p03, p13, p23, p34} : Finset (Fin n)) ⊆ B 3 := by
      intro x hx; simp only [mIns, mOne] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h01' : p03 ≠ p13 := λ h ↦ disjL.mp h01 hp03_0 (h ▸ hp13_1)
    have h02' : p03 ≠ p23 := λ h ↦ disjL.mp h02 hp03_0 (h ▸ hp23_2)
    have h12' : p13 ≠ p23 := λ h ↦ disjL.mp h12 hp13_1 (h ▸ hp23_2)
    have h0p : p03 ≠ p34 := λ h ↦ hp34_0 (h ▸ hp03_0)
    have h1p : p13 ≠ p34 := λ h ↦ hp34_1 (h ▸ hp13_1)
    have h2p : p23 ≠ p34 := λ h ↦ hp34_2 (h ▸ hp23_2)
    calc 4 = ({p03, p13, p23, p34} : Finset (Fin n)).card := by
          rw [insC (by simp [h01', h02', h0p]),
              insC (by simp [h12', h1p]),
              card_pair h2p]
      _ ≤ (B 3).card := monoC hsub
  have hB4_ge4 : 4 ≤ (B 4).card := by
    have hsub : ({p04, p14, p24, p34} : Finset (Fin n)) ⊆ B 4 := by
      intro x hx; simp only [mIns, mOne] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h01' : p04 ≠ p14 := λ h ↦ disjL.mp h01 hp04_0 (h ▸ hp14_1)
    have h02' : p04 ≠ p24 := λ h ↦ disjL.mp h02 hp04_0 (h ▸ hp24_2)
    have h12' : p14 ≠ p24 := λ h ↦ disjL.mp h12 hp14_1 (h ▸ hp24_2)
    have h0p : p04 ≠ p34 := λ h ↦ hp34_0 (h ▸ hp04_0)
    have h1p : p14 ≠ p34 := λ h ↦ hp34_1 (h ▸ hp14_1)
    have h2p : p24 ≠ p34 := λ h ↦ hp34_2 (h ▸ hp24_2)
    calc 4 = ({p04, p14, p24, p34} : Finset (Fin n)).card := by
          rw [insC (by simp [h01', h02', h0p]),
              insC (by simp [h12', h1p]),
              card_pair h2p]
      _ ≤ (B 4).card := monoC hsub
  have hp034 : p03 ≠ p04 := λ h ↦ hp34_0 (mem_inter_unique (lin 3 4 (by decide)) hp34_3 hp34_4 hp03_3 (h ▸ hp04_4) ▸ hp03_0)
  have hp134 : p13 ≠ p14 := λ h ↦ hp34_1 (mem_inter_unique (lin 3 4 (by decide)) hp34_3 hp34_4 hp13_3 (h ▸ hp14_4) ▸ hp13_1)
  have hp234 : p23 ≠ p24 := λ h ↦ hp34_2 (mem_inter_unique (lin 3 4 (by decide)) hp34_3 hp34_4 hp23_3 (h ▸ hp24_4) ▸ hp23_2)
  have hB0m3 : 2 ≤ (B 0 \ B 3).card := card_sdiff_pair_ge (hB3 0) (lin 0 3 (by decide))
  have hB1m3 : 2 ≤ (B 1 \ B 3).card := card_sdiff_pair_ge (hB3 1) (lin 1 3 (by decide))
  have hB0m4 : 2 ≤ (B 0 \ B 4).card := card_sdiff_pair_ge (hB3 0) (lin 0 4 (by decide))
  have hB1m4 : 2 ≤ (B 1 \ B 4).card := card_sdiff_pair_ge (hB3 1) (lin 1 4 (by decide))
  have hB2m4 : 2 ≤ (B 2 \ B 4).card := card_sdiff_pair_ge (hB3 2) (lin 2 4 (by decide))
  -- Step 1: cover Z with F1 such that F1 never touches B 1 in M 1, never touches B 0 u B 2 in M 2, and every edge hits Z!
  have hF1 : ∃ F1 : MatchFamily ℋ S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) ∧
      (∀ v ∈ B 1, ¬ isMatched F1 1 v) ∧
      (∀ v ∈ B 0 ∪ B 2, ¬ isMatched F1 2 v) := by
    by_cases hz0 : Z.card = 0
    · refine ⟨emptyMF ℋ S, ?_, by simp [emptyMF], by simp [emptyMF, isMatched], by simp [emptyMF, isMatched]⟩
      intro v hv; rw [card_eq_zero.mp hz0] at hv; exact (outZero v hv).elim
    · by_cases hz1 : Z.card = 1
      · have ⟨z0, hZeq⟩ := card_eq_one.mp hz1
        have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
        have ⟨w1, hw1⟩ := posC.mp (by omega : 0 < (B 0 \ B 3).card)
        have ⟨w2, hw2⟩ := posC.mp (by omega : 0 < (B 1 \ B 4).card)
        have hw1_0 : w1 ∈ B 0 := (mDiff.mp hw1).1; have hw1_3 : w1 ∉ B 3 := (mDiff.mp hw1).2
        have hw2_1 : w2 ∈ B 1 := (mDiff.mp hw2).1; have hw2_4 : w2 ∉ B 4 := (mDiff.mp hw2).2
        have hp34_notZ : p34 ∉ Z := λ h ↦ hZB p34 h 3 hp34_3
        have hw1_notZ : w1 ∉ Z := λ h ↦ hZB w1 h 0 hw1_0
        have hw2_notZ : w2 ∉ Z := λ h ↦ hZB w2 h 1 hw2_1
        have hp34_notS0 : p34 ∉ S 0 := by simp [S, hp34_0, hp34_1, hp34_2]
        have hp34_ne_w1 : p34 ≠ w1 := λ h ↦ hp34_0 (h ▸ hw1_0)
        have hp34_ne_w2 : p34 ≠ w2 := λ h ↦ hp34_1 (h ▸ hw2_1)
        have hw1_ne_w2 : w1 ≠ w2 := λ h ↦ disjL.mp h01 hw1_0 (h ▸ hw2_1)
        let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, p34)], [(z0, w1)], [(z0, w2)] ]
        let F1 := mfOfPairs ℋ S L
          (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp <;>
              exact ne_of_mem_notMem Z hz0Z (by assumption))
          (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> subst hp <;>
              exact hnot_H_Z z0 hz0Z _ E hE)
          (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp
              · exact ⟨hZ_notS z0 hz0Z 0, hp34_notS0⟩
              · exact ⟨hZ_notS z0 hz0Z 1, by simpa [S] using hw1_3⟩
              · exact ⟨hZ_notS z0 hz0Z 2, by simpa [S] using hw2_4⟩)
          (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;> subst hp <;> subst hq <;> exact (hne rfl).elim)
          (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
                simp [L] at hp hq; subst hp; subst hq
                rw [pair_Z_nonZ_eq_iff hz0Z hz0Z (by assumption) (by assumption)] at heq
                first | exact hp34_ne_w1 heq.2 | exact hp34_ne_w1 heq.2.symm
                      | exact hp34_ne_w2 heq.2 | exact hp34_ne_w2 heq.2.symm
                      | exact hw1_ne_w2 heq.2 | exact hw1_ne_w2 heq.2.symm))
        refine ⟨F1, ?_, ?_, ?_, ?_⟩
        · intro v hv c; rw [hZeq, mOne] at hv; subst hv
          rw [isMatched_mfOfPairs]; fin_cases c <;> simp [L]
        · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mImg.mp he
          have hp' := mSet.mp hp
          fin_cases c <;> simp [L] at hp' <;> subst hp' <;> exact ⟨z0, mem_insert_self _ _, hz0Z⟩
        · intro v hv hm; rw [isMatched_mfOfPairs] at hm; have ⟨p, hp, hv'⟩ := hm
          simp [L] at hp; subst hp; rcases hv' with rfl | rfl
          · exact hZB v hz0Z 1 hv
          · exact disjL.mp h01 hw1_0 hv
        · intro v hv hm; rw [isMatched_mfOfPairs] at hm; have ⟨p, hp, hv'⟩ := hm
          simp [L] at hp; subst hp; rcases hv' with rfl | rfl
          · rcases mOr.mp hv with h | h; exact hZB v hz0Z 0 h; exact hZB v hz0Z 2 h
          · rcases mOr.mp hv with h | h; exact disjL.mp h01 h hw2_1; exact disjL.mp h12 hw2_1 h
      · by_cases hz2 : Z.card = 2
        · have ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
          have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
          have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
          have ⟨a1, b1, ha1, hb1, hab1⟩ := exists_two_of_card_ge_two hB0m3
          have ⟨a2, b2, ha2, hb2, hab2⟩ := exists_two_of_card_ge_two hB1m4
          have ha1_0 := (mDiff.mp ha1).1; have ha1_3 := (mDiff.mp ha1).2
          have hb1_0 := (mDiff.mp hb1).1; have hb1_3 := (mDiff.mp hb1).2
          have ha2_1 := (mDiff.mp ha2).1; have ha2_4 := (mDiff.mp ha2).2
          have hb2_1 := (mDiff.mp hb2).1; have hb2_4 := (mDiff.mp hb2).2
          have h1notZ : ∀ x ∈ B 0, x ∉ Z := λ x hx hZ ↦ hZB x hZ 0 hx
          have h2notZ : ∀ x ∈ B 1, x ∉ Z := λ x hx hZ ↦ hZB x hZ 1 hx
          have hdisj01_ne : ∀ x ∈ B 0, ∀ y ∈ B 1, x ≠ y := λ x hx y hy h ↦ disjL.mp h01 hx (h ▸ hy)
          let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, z1)], [(z0, a1), (z1, b1)], [(z0, a2), (z1, b2)] ]
          let F1 := mfOfPairs ℋ S L
            (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
                · exact hz01
                · exact ne_of_mem_notMem Z hz0Z (h1notZ a1 ha1_0)
                · exact ne_of_mem_notMem Z hz1Z (h1notZ b1 hb1_0)
                · exact ne_of_mem_notMem Z hz0Z (h2notZ a2 ha2_1)
                · exact ne_of_mem_notMem Z hz1Z (h2notZ b2 hb2_1))
            (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl <;>
                first | exact hnot_H_Z z0 hz0Z _ E hE | exact hnot_H_Z z1 hz1Z _ E hE)
            (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
                · exact ⟨hZ_notS z0 hz0Z 0, hZ_notS z1 hz1Z 0⟩
                · exact ⟨hZ_notS z0 hz0Z 1, by simpa [S] using ha1_3⟩
                · exact ⟨hZ_notS z1 hz1Z 1, by simpa [S] using hb1_3⟩
                · exact ⟨hZ_notS z0 hz0Z 2, by simpa [S] using ha2_4⟩
                · exact ⟨hZ_notS z1 hz1Z 2, by simpa [S] using hb2_4⟩)
            (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;>
                rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hne rfl).elim | (
                  apply pair_disj_of_ne <;> first
                    | exact hz01 | exact hz01.symm | exact hab1 | exact hab1.symm | exact hab2 | exact hab2.symm
                    | exact ne_of_mem_notMem Z (by assumption) (h1notZ _ (by assumption))
                    | exact ne_of_notMem_mem Z (h1notZ _ (by assumption)) (by assumption)
                    | exact ne_of_mem_notMem Z (by assumption) (h2notZ _ (by assumption))
                    | exact ne_of_notMem_mem Z (h2notZ _ (by assumption)) (by assumption)))
            (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
                  simp [L] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                  all_goals first
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h1notZ _ (by assumption)) heq
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h1notZ _ (by assumption)) heq.symm
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h2notZ _ (by assumption)) heq
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h2notZ _ (by assumption)) heq.symm
                    | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (h1notZ _ (by assumption)) (h2notZ _ (by assumption))] at heq
                       exact hdisj01_ne _ (by assumption) _ (by assumption) heq.2)
                    | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (h2notZ _ (by assumption)) (h1notZ _ (by assumption))] at heq
                       exact hdisj01_ne _ (by assumption) _ (by assumption) heq.2.symm)))
          refine ⟨F1, ?_, ?_, ?_, ?_⟩
          · intro v hv c; rw [hZeq] at hv; simp only [mIns, mOne] at hv
            rw [isMatched_mfOfPairs]; rcases hv with rfl | rfl <;> fin_cases c <;> simp [L]
          · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mImg.mp he
            have hp' := mSet.mp hp
            fin_cases c <;> simp [L] at hp' <;> rcases hp' with rfl | rfl <;>
              first | exact ⟨z0, mem_insert_self _ _, hz0Z⟩ | exact ⟨z1, mem_insert_self _ _, hz1Z⟩
          · intro v hv hm; rw [isMatched_mfOfPairs] at hm; have ⟨p, hp, hv'⟩ := hm
            simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
            · exact hZB v hz0Z 1 hv
            · exact disjL.mp h01 ha1_0 hv
            · exact hZB v hz1Z 1 hv
            · exact disjL.mp h01 hb1_0 hv
          · intro v hv hm; rw [isMatched_mfOfPairs] at hm; have ⟨p, hp, hv'⟩ := hm
            simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
            · rcases mOr.mp hv with h | h; exact hZB v hz0Z 0 h; exact hZB v hz0Z 2 h
            · rcases mOr.mp hv with h | h; exact disjL.mp h01 h ha2_1; exact disjL.mp h12 ha2_1 h
            · rcases mOr.mp hv with h | h; exact hZB v hz1Z 0 h; exact hZB v hz1Z 2 h
            · rcases mOr.mp hv with h | h; exact disjL.mp h01 h hb2_1; exact disjL.mp h12 hb2_1 h
        · -- |Z| >= 3: circleZFamily with w = ![p34, w1, w2]!
          have ⟨w1, hw1⟩ := posC.mp (by omega : 0 < (B 0 \ B 3).card)
          have ⟨w2, hw2⟩ := posC.mp (by omega : 0 < (B 1 \ B 4).card)
          have hw1_0 := (mDiff.mp hw1).1; have hw1_3 := (mDiff.mp hw1).2
          have hw2_1 := (mDiff.mp hw2).1; have hw2_4 := (mDiff.mp hw2).2
          let w : Fin 3 → Fin n := ![p34, w1, w2]
          have hZ_disj_B : ∀ X ∈ ℋ, Disjoint Z X := by
            intro X hX; obtain ⟨i, _, rfl⟩ := mImg.mp hX; exact disjL.mpr (λ v hv ↦ hZB v hv i)
          have hZ_disj_S : ∀ c : Fin 3, Disjoint Z (S c) := λ c ↦ disjL.mpr (λ v hv ↦ hZ_notS v hv c)
          have hw_notZ : ∀ c : Fin 3, w c ∉ Z := λ c h ↦ by
            fin_cases c
            · exact hZB p34 h 3 hp34_3
            · exact hZB w1 h 0 hw1_0
            · exact hZB w2 h 1 hw2_1
          have hw_notS : ∀ c : Fin 3, w c ∉ S c := λ c ↦ by
            fin_cases c
            · simp [w, S, hp34_0, hp34_1, hp34_2]
            · simpa [w, S] using hw1_3
            · simpa [w, S] using hw2_4
          have hbig : (Z.card % 2 = 1 ∧ 3 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 3 + 1 ≤ Z.card) := by omega
          have ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily ℋ S Z hZ_disj_B hZ_disj_S w hw_notZ hw_notS hbig
          refine ⟨FZ, hFZ_cov, hFZ_hit, ?_, ?_⟩
          · intro v hv hm
            have hvZ : v ∉ Z := λ h ↦ hZB v h 1 hv
            have heq := (hFZ_only 1 v hvZ hm).2
            dsimp [w] at heq; subst heq; exact disjL.mp h01 hw1_0 hv
          · intro v hv hm
            have hvZ : v ∉ Z := λ h ↦ by
              rcases mOr.mp hv with h0 | h2; exact hZB v h 0 h0; exact hZB v h 2 h2
            have heq := (hFZ_only 2 v hvZ hm).2
            dsimp [w] at heq; subst heq
            rcases mOr.mp hv with h0 | h2; exact disjL.mp h01 h0 hw2_1; exact disjL.mp h12 hw2_1 h2
  have ⟨F1, hF1_Z, hF1_hitZ, hF1_noB1, hF1_noB02⟩ := hF1
  -- Step 2: define U0, U1, U2 (the ONLY vertices in V_S needing cov >= 1!)
  let U0 : Finset (Fin n) := (if (B 0).card = 3 then B 0 \ (B 3 ∪ B 4) else ∅).filter (λ v ↦ cov F1 v = 0)
  let U1 : Finset (Fin n) := (if (B 1).card = 3 then B 1 \ (B 3 ∪ B 4) else ∅).filter (λ v ↦ cov F1 v = 0)
  let U2 : Finset (Fin n) := (if (B 2).card = 3 then B 2 \ (B 3 ∪ B 4) else ∅).filter (λ v ↦ cov F1 v = 0)
  have hU_card1 : ∀ (i : Fin 5) (a b : Fin n), a ∈ B i → b ∈ B i → a ∈ B 3 → b ∈ B 4 → a ≠ b →
      ((if (B i).card = 3 then B i \ (B 3 ∪ B 4) else ∅).filter (λ v ↦ cov F1 v = 0)).card ≤ 1 := by
    intro i a b ha hb ha3 hb4 hab
    calc ((if (B i).card = 3 then B i \ (B 3 ∪ B 4) else ∅).filter (λ v ↦ cov F1 v = 0)).card
        ≤ (if (B i).card = 3 then B i \ (B 3 ∪ B 4) else ∅).card := monoC (filter_subset _ _)
      _ ≤ 1 := by
        split_ifs with h3
        · have hsub : ({a, b} : Finset (Fin n)) ⊆ B i ∩ (B 3 ∪ B 4) := by
            intro x hx; simp only [mIns, mOne] at hx
            rcases hx with rfl | rfl
            · exact mBoth.mpr ⟨ha, inL _ ha3⟩
            · exact mBoth.mpr ⟨hb, inR _ hb4⟩
          have h2 : 2 ≤ (B i ∩ (B 3 ∪ B 4)).card := by rw [← card_pair hab]; exact monoC hsub
          have := partC (B i) (B 3 ∪ B 4); omega
        · simp
  have hU0_le1 : U0.card ≤ 1 := hU_card1 0 p03 p04 hp03_0 hp04_0 hp03_3 hp04_4 hp034
  have hU1_le1 : U1.card ≤ 1 := hU_card1 1 p13 p14 hp13_1 hp14_1 hp13_3 hp14_4 hp134
  have hU2_le1 : U2.card ≤ 1 := hU_card1 2 p23 p24 hp23_2 hp24_2 hp23_3 hp24_4 hp234
  have hU0_sub : ∀ u ∈ U0, u ∈ B 0 ∧ u ∉ B 1 ∧ u ∉ B 2 ∧ u ∉ B 3 ∧ u ∉ B 4 ∧ ∀ c, ¬ isMatched F1 c u := by
    intro u hu; have ⟨hu', hc0⟩ := mFilt.mp hu
    split_ifs at hu' with h3
    · have ⟨h0, h34⟩ := mDiff.mp hu'; simp only [mOr, not_or] at h34
      refine ⟨h0, disjL.mp h01 h0, disjL.mp h02 h0, h34.1, h34.2, λ c hm ↦ ?_⟩
      have := cov_ge_of_isMatched_one c hm; omega
    · exact (outZero u hu').elim
  have hU1_sub : ∀ u ∈ U1, u ∈ B 1 ∧ u ∉ B 0 ∧ u ∉ B 2 ∧ u ∉ B 3 ∧ u ∉ B 4 ∧ ∀ c, ¬ isMatched F1 c u := by
    intro u hu; have ⟨hu', hc0⟩ := mFilt.mp hu
    split_ifs at hu' with h3
    · have ⟨h1, h34⟩ := mDiff.mp hu'; simp only [mOr, not_or] at h34
      refine ⟨h1, disjR.mp h01 h1, disjL.mp h12 h1, h34.1, h34.2, λ c hm ↦ ?_⟩
      have := cov_ge_of_isMatched_one c hm; omega
    · exact (outZero u hu').elim
  have hU2_sub : ∀ u ∈ U2, u ∈ B 2 ∧ u ∉ B 0 ∧ u ∉ B 1 ∧ u ∉ B 3 ∧ u ∉ B 4 ∧ ∀ c, ¬ isMatched F1 c u := by
    intro u hu; have ⟨hu', hc0⟩ := mFilt.mp hu
    split_ifs at hu' with h3
    · have ⟨h2, h34⟩ := mDiff.mp hu'; simp only [mOr, not_or] at h34
      refine ⟨h2, disjR.mp h02 h2, disjR.mp h12 h2, h34.1, h34.2, λ c hm ↦ ?_⟩
      have := cov_ge_of_isMatched_one c hm; omega
    · exact (outZero u hu').elim
  -- Step 2a: Match U0 into B 1 \ B 3 in color 1!
  obtain ⟨F2, h2_mono, h2_cov, h2_other, h2_only, h2_edges, _⟩ :=
    matchInto F1 1 U0 (B 1 \ B 3)
      (disjL.mpr λ u hu hv ↦ (hU0_sub u hu).2.1 (mDiff.mp hv).1)
      (λ u hu v hv X hX ⟨huX, hvX⟩ ↦ by
        obtain ⟨k, _, rfl⟩ := mImg.mp hX; have hU := hU0_sub u hu; have hv1 := (mDiff.mp hv).1
        fin_cases k
        · exact disjL.mp h01 hvX hv1
        · exact hU.2.1 huX
        · exact hU.2.2.1 huX
        · exact hU.2.2.2.1 huX
        · exact hU.2.2.2.2.1 huX)
      (λ u hu ↦ by simpa [S] using (hU0_sub u hu).2.2.2.1)
      (λ v hv ↦ by simpa [S] using (mDiff.mp hv).2)
      (λ u hu ↦ (hU0_sub u hu).2.2.2.2.2 1)
      (λ u hu _ _ c' he ↦ (hU0_sub u hu).2.2.2.2.2 c' ⟨_, he, by simp⟩)
      (by have : (B 1 \ B 3).filter (λ v ↦ ¬ isMatched F1 1 v) = B 1 \ B 3 :=
            filter_true_of_mem λ v hv ↦ hF1_noB1 v (mDiff.mp hv).1
          rw [this]; omega)
  -- Step 2b: Match U1 into (B 2 \ B 4) \ U2 in color 2!
  let P1 : Finset (Fin n) := (B 2 \ B 4) \ U2
  have hP1_free : (P1.filter (λ v ↦ ¬ isMatched F2 2 v)) = P1 :=
    filter_true_of_mem λ v hv hm ↦
      hF1_noB02 v (inR _ (mDiff.mp (mDiff.mp hv).1).1) ((h2_other 2 v (by decide)).mp hm)
  have hP1_card : U1.card ≤ P1.card := by
    have hU2_sub24 : U2 ⊆ B 2 \ B 4 := λ x hx ↦ mDiff.mpr ⟨(hU2_sub x hx).1, (hU2_sub x hx).2.2.2.2.1⟩
    rw [show P1.card = (B 2 \ B 4).card - U2.card from card_sdiff_of_subset hU2_sub24]; omega
  obtain ⟨F3, h3_mono, h3_cov, h3_other, h3_only, h3_edges, _⟩ :=
    matchInto F2 2 U1 P1
      (disjL.mpr λ u hu hv ↦ (hU1_sub u hu).2.2.1 (mDiff.mp (mDiff.mp hv).1).1)
      (λ u hu v hv X hX ⟨huX, hvX⟩ ↦ by
        obtain ⟨k, _, rfl⟩ := mImg.mp hX; have hU := hU1_sub u hu
        have hv2 := (mDiff.mp (mDiff.mp hv).1).1
        fin_cases k
        · exact hU.2.1 huX
        · exact disjL.mp h12 hvX hv2
        · exact hU.2.2.1 huX
        · exact hU.2.2.2.1 huX
        · exact hU.2.2.2.2.1 huX)
      (λ u hu ↦ by simpa [S] using (hU1_sub u hu).2.2.2.2.1)
      (λ v hv ↦ by simpa [S] using (mDiff.mp (mDiff.mp hv).1).2)
      (λ u hu hm ↦ (hU1_sub u hu).2.2.2.2.2 2 ((h2_other 2 u (by decide)).mp hm))
      (λ u hu v hv c' he ↦ by
        rcases h2_edges c' _ he with h1 | ⟨_, u0, hu0, v0, hv0, heq⟩
        · exact (hU1_sub u hu).2.2.2.2.2 c' ⟨_, h1, by simp⟩
        · rw [pair_ne_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hU0_sub u hu0).2.1 (hU1_sub u hu).1
          · exact disjL.mp h02 (hU0_sub v hu0).1 (mDiff.mp (mDiff.mp hv).1).1)
      (by rw [hP1_free]; exact hP1_card)
  -- Step 2c: Match U2 into B 0 \ B 4 in color 2!
  have hB0m4_free : (B 0 \ B 4).filter (λ v ↦ ¬ isMatched F3 2 v) = B 0 \ B 4 :=
    filter_true_of_mem λ v hv hm ↦ by
      rcases h3_only v hm with h2 | hU1' | hP1'
      · exact hF1_noB02 v (inL _ (mDiff.mp hv).1) ((h2_other 2 v (by decide)).mp h2)
      · exact (hU1_sub v hU1').2.1 (mDiff.mp hv).1
      · exact disjL.mp h02 (mDiff.mp hv).1 (mDiff.mp (mDiff.mp hP1').1).1
  obtain ⟨F4, h4_mono, h4_cov, _, _, _, _⟩ :=
    matchInto F3 2 U2 (B 0 \ B 4)
      (disjL.mpr λ u hu hv ↦ (hU2_sub u hu).2.1 (mDiff.mp hv).1)
      (λ u hu v hv X hX ⟨huX, hvX⟩ ↦ by
        obtain ⟨k, _, rfl⟩ := mImg.mp hX; have hU := hU2_sub u hu; have hv0 := (mDiff.mp hv).1
        fin_cases k
        · exact hU.2.1 huX
        · exact hU.2.2.1 huX
        · exact disjL.mp h02 hv0 hvX
        · exact hU.2.2.2.1 huX
        · exact hU.2.2.2.2.1 huX)
      (λ u hu ↦ by simpa [S] using (hU2_sub u hu).2.2.2.2.1)
      (λ v hv ↦ by simpa [S] using (mDiff.mp hv).2)
      (λ u hu hm ↦ by
        rcases h3_only u hm with h2 | hU1' | hP1'
        · exact (hU2_sub u hu).2.2.2.2.2 2 ((h2_other 2 u (by decide)).mp h2)
        · exact (hU1_sub u hU1').2.2.1 (hU2_sub u hu).1
        · exact (mDiff.mp hP1').2 hu)
      (λ u hu v hv c' he ↦ by
        rcases h3_edges c' _ he with h2 | ⟨_, u1, hu1, v1, hv1, heq⟩
        · rcases h2_edges c' _ h2 with h1 | ⟨_, u0, hu0, v0, hv0, heq⟩
          · exact (hU2_sub u hu).2.2.2.2.2 c' ⟨_, h1, by simp⟩
          · rw [pair_ne_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hU0_sub u hu0).2.2.1 (hU2_sub u hu).1
            · exact disjL.mp h12 (mDiff.mp hv0).1 (hU2_sub u hu).1
        · rw [pair_ne_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hU1_sub u hu1).2.2.1 (hU2_sub u hu).1
          · exact (mDiff.mp hv1).2 hu)
      (by rw [hB0m4_free]; omega)
  -- Final verification for all v : Fin n!
  refine ⟨F4, λ v ↦ ?_⟩
  rw [sum_deg_five B injB v]
  have hmono14 : ∀ c x, isMatched F1 c x → isMatched F4 c x := λ c x h ↦
    h4_mono c x (h3_mono c x (h2_mono c x h))
  have hcov_mono : cov F1 v ≤ cov F4 v := by
    unfold cov; apply monoC; intro c hc; simp only [mFilt, inU, true_and] at hc ⊢
    exact hmono14 c v hc
  by_cases hvZ : v ∈ Z
  · have hcov3 : cov F4 v = 3 := cov_eq_m_of_forall (λ c ↦ hmono14 c v (hF1_Z v hvZ c))
    omega
  · have hvVS : ∃ i : Fin 5, v ∈ B i := by
      by_contra hnone; push Not at hnone
      apply hvZ; refine mDiff.mpr ⟨inU v, ?_⟩
      simp only [mOr, not_or]
      exact ⟨⟨⟨⟨hnone 0, hnone 1⟩, hnone 2⟩, hnone 3⟩, hnone 4⟩
    have ⟨i, hvi⟩ := hvVS
    by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
    · have ⟨j, hji, hvj⟩ := htwo
      have := sum_deg_five_ge_two_blocks B hB3 v i j hji.symm hvi hvj; omega
    · push Not at htwo
      have h1 := sum_deg_five_ge_one_block B v i hvi
      by_cases h4 : 4 ≤ (B i).card
      · omega
      · have h3 : (B i).card = 3 := by have := hB3 i; omega
        by_cases hc0 : cov F1 v = 0
        · fin_cases i
          · change (B 0).card = 3 at h3; change v ∈ B 0 at hvi; change (B 0).card - 1 ≤ _ at h1
            have hvU0 : v ∈ U0 := mFilt.mpr ⟨by
              rw [if_pos h3]
              exact mDiff.mpr ⟨hvi, by simp [htwo 3 (by decide), htwo 4 (by decide)]⟩, hc0⟩
            have hm := h4_mono 1 v (h3_mono 1 v (h2_cov v hvU0))
            have := cov_ge_of_isMatched_one 1 hm; omega
          · change (B 1).card = 3 at h3; change v ∈ B 1 at hvi; change (B 1).card - 1 ≤ _ at h1
            have hvU1 : v ∈ U1 := mFilt.mpr ⟨by
              rw [if_pos h3]
              exact mDiff.mpr ⟨hvi, by simp [htwo 3 (by decide), htwo 4 (by decide)]⟩, hc0⟩
            have hm := h4_mono 2 v (h3_cov v hvU1)
            have := cov_ge_of_isMatched_one 2 hm; omega
          · change (B 2).card = 3 at h3; change v ∈ B 2 at hvi; change (B 2).card - 1 ≤ _ at h1
            have hvU2 : v ∈ U2 := mFilt.mpr ⟨by
              rw [if_pos h3]
              exact mDiff.mpr ⟨hvi, by simp [htwo 3 (by decide), htwo 4 (by decide)]⟩, hc0⟩
            have hm := h4_cov v hvU2
            have := cov_ge_of_isMatched_one 2 hm; omega
          · change (B 3).card = 3 at h3; omega
          · change (B 4).card = 3 at h3; omega
        · omega

end K23eSolver

section TwoDisjointM3

private lemma pick_two_priority {α : Type*} [DecidableEq α] (P Q : Finset α)
    (hdisj : Disjoint P Q) (hcard : 2 ≤ P.card + Q.card) :
    ∃ a b : α, a ≠ b ∧ a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧
      (P.card ≤ 2 → ∀ x ∈ P, x = a ∨ x = b) ∧
      (2 ≤ P.card → a ∈ P ∧ b ∈ P) ∧
      (P.card = 1 → (a ∈ P ∧ b ∈ Q) ∨ (b ∈ P ∧ a ∈ Q)) := by
  by_cases h2 : 2 ≤ P.card
  · have ⟨a, b, ha, hb, hab⟩ := exists_two_of_card_ge_two h2
    refine ⟨a, b, hab, inL _ ha, inL _ hb, ?_, λ _ ↦ ⟨ha, hb⟩, λ h ↦ by omega⟩
    intro hle x hx
    have hpeq : P = {a, b} := by
      symm; apply eq_of_subset_of_card_le
      · exact insert_subset ha (subOne.mpr hb)
      · rw [card_pair hab]; omega
    rw [hpeq] at hx; simpa using hx
  · by_cases h1 : P.card = 1
    · have ⟨a, hPeq⟩ := card_eq_one.mp h1
      have ha : a ∈ P := hPeq ▸ mem_singleton_self a
      have ⟨b, hb⟩ := posC.mp (by omega : 0 < Q.card)
      have hab : a ≠ b := λ h ↦ disjL.mp hdisj ha (h ▸ hb)
      refine ⟨a, b, hab, inL _ ha, inR _ hb, ?_, λ h ↦ by omega, λ _ ↦ Or.inl ⟨ha, hb⟩⟩
      intro _ x hx; rw [hPeq, mOne] at hx; exact Or.inl hx
    · have h0 : P = ∅ := card_eq_zero.mp (by omega)
      have ⟨a, b, ha, hb, hab⟩ := exists_two_of_card_ge_two (by omega : 2 ≤ Q.card)
      refine ⟨a, b, hab, inR _ ha, inR _ hb, ?_, λ h ↦ by omega, λ h ↦ by omega⟩
      intro _ x hx; rw [h0] at hx; exact (outZero x hx).elim

private lemma two_disj_sdiff_pair_identity {α : Type*} [DecidableEq α]
    (B0 B1 B2 B3 B4 : Finset α)
    (h01 : Disjoint B0 B1) (h23 : Disjoint B2 B3)
    (hB3_2 : 3 ≤ B2.card) (hB3_3 : 3 ≤ B3.card)
    (hl20 : (B2 ∩ B0).card ≤ 1) (hl21 : (B2 ∩ B1).card ≤ 1)
    (hl30 : (B3 ∩ B0).card ≤ 1) (hl31 : (B3 ∩ B1).card ≤ 1) :
    2 + (B4 ∩ (B0 ∪ B1) ∩ (B2 ∪ B3)).card ≤
      ((B2 ∪ B3) \ (B0 ∪ B1 ∪ B4)).card + (B4 ∩ (B2 ∪ B3)).card := by
  have hsingle : ∀ (C : Finset α), 3 ≤ C.card → (C ∩ B0).card ≤ 1 → (C ∩ B1).card ≤ 1 →
      1 + (C ∩ (B0 ∪ B1) ∩ B4).card ≤ (C \ (B0 ∪ B1 ∪ B4)).card + (C ∩ B4).card := by
    intro C hC hl0 hl1
    have h1 := partC C (B0 ∪ B1 ∪ B4)
    have h2 : C ∩ (B0 ∪ B1 ∪ B4) = (C ∩ (B0 ∪ B1)) ∪ (C ∩ B4) := interOr C (B0 ∪ B1) B4
    have h3 := card_union_add_card_inter (C ∩ (B0 ∪ B1)) (C ∩ B4)
    have h4 : (C ∩ (B0 ∪ B1)) ∩ (C ∩ B4) = C ∩ (B0 ∪ B1) ∩ B4 := by ext x; simp; tauto
    have h5 : (C ∩ (B0 ∪ B1)).card ≤ 2 := by
      rw [interOr]; have := card_union_le (C ∩ B0) (C ∩ B1); omega
    rw [h2] at h1; rw [h4] at h3; omega
  have hC2 := hsingle B2 hB3_2 hl20 hl21
  have hC3 := hsingle B3 hB3_3 hl30 hl31
  have hP0 : ((B2 ∪ B3) \ (B0 ∪ B1 ∪ B4)).card =
      (B2 \ (B0 ∪ B1 ∪ B4)).card + (B3 \ (B0 ∪ B1 ∪ B4)).card := by
    rw [union_sdiff_distrib, unionC (Disjoint.mono sdiff_subset sdiff_subset h23)]
  have hS : (B4 ∩ (B2 ∪ B3)).card = (B2 ∩ B4).card + (B3 ∩ B4).card := by
    rw [interOr, unionC (Disjoint.mono capR capR h23),
        inter_comm B4 B2, inter_comm B4 B3]
  have hT : (B4 ∩ (B0 ∪ B1) ∩ (B2 ∪ B3)).card =
      (B2 ∩ (B0 ∪ B1) ∩ B4).card + (B3 ∩ (B0 ∪ B1) ∩ B4).card := by
    have heq : B4 ∩ (B0 ∪ B1) ∩ (B2 ∪ B3) = (B2 ∩ (B0 ∪ B1) ∩ B4) ∪ (B3 ∩ (B0 ∪ B1) ∩ B4) := by
      ext x; simp; tauto
    have hdisj : Disjoint (B2 ∩ (B0 ∪ B1) ∩ B4) (B3 ∩ (B0 ∪ B1) ∩ B4) :=
      Disjoint.mono (capL.trans capL) (capL.trans capL) h23
    rw [heq, unionC hdisj]
  omega

private lemma two_disj_Q2_identity {α : Type*} [DecidableEq α]
    (Bi B2 B3 B4 : Finset α)
    (h23 : Disjoint B2 B3) (hBi3 : Bi.card = 3) (hB2_3 : 3 ≤ B2.card) (hB3_3 : 3 ≤ B3.card) :
    (Bi \ (B2 ∪ B3 ∪ B4)).card + 3 ≤ ((B2 ∪ B3) \ (Bi ∪ B4)).card + (B4 ∩ (B2 ∪ B3)).card := by
  have hAi := partC Bi (B2 ∪ B3 ∪ B4)
  have hAi2 : Bi ∩ (B2 ∪ B3 ∪ B4) = (Bi ∩ (B2 ∪ B3)) ∪ (Bi ∩ B4) := interOr Bi (B2 ∪ B3) B4
  have hAi3 := card_union_add_card_inter (Bi ∩ (B2 ∪ B3)) (Bi ∩ B4)
  have hAi4 : (Bi ∩ (B2 ∪ B3)) ∩ (Bi ∩ B4) = Bi ∩ (B2 ∪ B3) ∩ B4 := by ext x; simp; tauto
  have hsingle : ∀ (C : Finset α), 3 ≤ C.card →
      3 + (C ∩ Bi ∩ B4).card ≤ (C \ (Bi ∪ B4)).card + (C ∩ Bi).card + (C ∩ B4).card := by
    intro C hC
    have h1 := partC C (Bi ∪ B4)
    have h2 : C ∩ (Bi ∪ B4) = (C ∩ Bi) ∪ (C ∩ B4) := interOr C Bi B4
    have h3 := card_union_add_card_inter (C ∩ Bi) (C ∩ B4)
    have h4 : (C ∩ Bi) ∩ (C ∩ B4) = C ∩ Bi ∩ B4 := by ext x; simp; tauto
    rw [h2] at h1; rw [h4] at h3; omega
  have hC2 := hsingle B2 hB2_3
  have hC3 := hsingle B3 hB3_3
  have hQ2 : ((B2 ∪ B3) \ (Bi ∪ B4)).card = (B2 \ (Bi ∪ B4)).card + (B3 \ (Bi ∪ B4)).card := by
    rw [union_sdiff_distrib, unionC (Disjoint.mono sdiff_subset sdiff_subset h23)]
  have hI : (Bi ∩ (B2 ∪ B3)).card = (B2 ∩ Bi).card + (B3 ∩ Bi).card := by
    rw [interOr, unionC (Disjoint.mono capR capR h23),
        inter_comm Bi B2, inter_comm Bi B3]
  have hS : (B4 ∩ (B2 ∪ B3)).card = (B2 ∩ B4).card + (B3 ∩ B4).card := by
    rw [interOr, unionC (Disjoint.mono capR capR h23),
        inter_comm B4 B2, inter_comm B4 B3]
  have hT : (Bi ∩ (B2 ∪ B3) ∩ B4).card = (B2 ∩ Bi ∩ B4).card + (B3 ∩ Bi ∩ B4).card := by
    have heq : Bi ∩ (B2 ∪ B3) ∩ B4 = (B2 ∩ Bi ∩ B4) ∪ (B3 ∩ Bi ∩ B4) := by ext x; simp; tauto
    have hdisj : Disjoint (B2 ∩ Bi ∩ B4) (B3 ∩ Bi ∩ B4) :=
      Disjoint.mono (capL.trans capL) (capL.trans capL) h23
    rw [heq, unionC hdisj]
  rw [hAi2] at hAi; rw [hAi4] at hAi3
  omega

private lemma two_disj_z2_mf {n : ℕ} (ℋ : Finset (Finset (Fin n))) (S : Fin 3 → Finset (Fin n))
    (Z : Finset (Fin n)) (z0 z1 a1 b1 a2 b2 : Fin n)
    (hz01 : z0 ≠ z1) (hab1 : a1 ≠ b1) (hab2 : a2 ≠ b2)
    (hz0Z : z0 ∈ Z) (hz1Z : z1 ∈ Z)
    (ha1Z : a1 ∉ Z) (hb1Z : b1 ∉ Z) (ha2Z : a2 ∉ Z) (hb2Z : b2 ∉ Z)
    (hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c)
    (ha1S : a1 ∉ S 1) (hb1S : b1 ∉ S 1) (ha2S : a2 ∉ S 2) (hb2S : b2 ∉ S 2)
    (ha2_ne1 : a2 ≠ a1 ∧ a2 ≠ b1) (hb2_ne1 : b2 ≠ a1 ∧ b2 ≠ b1)
    (hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ ℋ, ¬ (z ∈ E ∧ y ∈ E)) :
    ∃ F1 : MatchFamily ℋ S,
      (∀ v, isMatched F1 0 v ↔ v = z0 ∨ v = z1) ∧
      (∀ v, isMatched F1 1 v ↔ v = z0 ∨ v = a1 ∨ v = z1 ∨ v = b1) ∧
      (∀ v, isMatched F1 2 v ↔ v = z0 ∨ v = a2 ∨ v = z1 ∨ v = b2) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) := by
  let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, z1)], [(z0, a1), (z1, b1)], [(z0, a2), (z1, b2)] ]
  let F1 := mfOfPairs ℋ S L
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact hz01
        · exact ne_of_mem_notMem Z hz0Z ha1Z
        · exact ne_of_mem_notMem Z hz1Z hb1Z
        · exact ne_of_mem_notMem Z hz0Z ha2Z
        · exact ne_of_mem_notMem Z hz1Z hb2Z)
    (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl <;>
        first | exact hnot_H_Z z0 hz0Z _ E hE | exact hnot_H_Z z1 hz1Z _ E hE)
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact ⟨hZ_notS z0 hz0Z 0, hZ_notS z1 hz1Z 0⟩
        · exact ⟨hZ_notS z0 hz0Z 1, ha1S⟩
        · exact ⟨hZ_notS z1 hz1Z 1, hb1S⟩
        · exact ⟨hZ_notS z0 hz0Z 2, ha2S⟩
        · exact ⟨hZ_notS z1 hz1Z 2, hb2S⟩)
    (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hne rfl).elim | (
          apply pair_disj_of_ne <;> first
            | exact hz01 | exact hz01.symm | exact hab1 | exact hab1.symm | exact hab2 | exact hab2.symm
            | exact ne_of_mem_notMem Z (by assumption) (by assumption)
            | exact ne_of_notMem_mem Z (by assumption) (by assumption)))
    (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
          simp [L] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          all_goals first
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (by assumption) heq
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (by assumption) heq.symm
            | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (by assumption) (by assumption)] at heq
               first | exact ha2_ne1.1 heq.2.symm | exact ha2_ne1.2 heq.2.symm
                     | exact hb2_ne1.1 heq.2.symm | exact hb2_ne1.2 heq.2.symm
                     | exact ha2_ne1.1 heq.2 | exact ha2_ne1.2 heq.2
                     | exact hb2_ne1.1 heq.2 | exact hb2_ne1.2 heq.2)))
  refine ⟨F1, ?_, ?_, ?_, ?_⟩
  · intro v; rw [isMatched_mfOfPairs]; simp [L]
  · intro v; rw [isMatched_mfOfPairs]; simp [L]; tauto
  · intro v; rw [isMatched_mfOfPairs]; simp [L]; tauto
  · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mImg.mp he
    have hp' := mSet.mp hp; fin_cases c <;> simp [L] at hp' <;> rcases hp' with rfl | rfl <;>
      first | exact ⟨z0, mem_insert_self _ _, hz0Z⟩ | exact ⟨z1, mem_insert_self _ _, hz1Z⟩

private lemma two_disj_step1_z2 {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h23 : Disjoint (B 2) (B 3))
    (hz2 : (Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)).card = 2) :
    let ℋ : Finset (Finset (Fin n)) := (Ω : Finset (Fin 5)).image B
    let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2 ∪ B 3, B 4]
    let Z : Finset (Fin n) := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
    let A : Fin 5 → Finset (Fin n) :=
      ![B 0 \ (B 2 ∪ B 3 ∪ B 4), B 1 \ (B 2 ∪ B 3 ∪ B 4), B 2 \ (B 0 ∪ B 1 ∪ B 4),
        B 3 \ (B 0 ∪ B 1 ∪ B 4), B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)]
    let X : Fin 5 → Finset (Fin n) := λ i ↦ if (B i).card = 3 then A i else ∅
    ∃ F1 : MatchFamily ℋ S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) ∧
      ((X 4).filter (λ v ↦ cov F1 v = 0)).card ≤
        (((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 0 v)).card +
        (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 1 v)).card ∧
      ((∀ i : Fin 5, (i = 0 ∨ i = 1) → ((X i).filter (λ v ↦ cov F1 v = 0)).Nonempty →
          (((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v)).card ≤ 1) ∧
       (∀ i : Fin 5, (i = 2 ∨ i = 3) → ((X i).filter (λ v ↦ cov F1 v = 0)).Nonempty →
          (((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v)).card ≤ 1 ∨
          ((((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v)).card ≤ 2 ∧
           (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧
           ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x)))) := by
  intro ℋ S Z A X
  have hZB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mDiff.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · change v ∉ B 0 ∪ B 1; simp only [mOr, not_or]; exact ⟨hZB v hv 0, hZB v hv 1⟩
    · change v ∉ B 2 ∪ B 3; simp only [mOr, not_or]; exact ⟨hZB v hv 2, hZB v hv 3⟩
    · change v ∉ B 4; exact hZB v hv 4
  have hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ ℋ, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩; obtain ⟨i, _, rfl⟩ := mImg.mp hE; exact hZB z hz i hzE
  have hB0m23 : 1 ≤ (B 0 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 0) (B 2) (B 3); have := hB3 0
    have := lin 0 2 (by decide); have := lin 0 3 (by decide); omega
  have hB1m23 : 1 ≤ (B 1 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 1) (B 2) (B 3); have := hB3 1
    have := lin 1 2 (by decide); have := lin 1 3 (by decide); omega
  have hB2m4 : 2 ≤ (B 2 \ B 4).card := card_sdiff_pair_ge (hB3 2) (lin 2 4 (by decide))
  have hB3m4 : 2 ≤ (B 3 \ B 4).card := card_sdiff_pair_ge (hB3 3) (lin 3 4 (by decide))
  have hP01_ge : (X 4).Nonempty → (X 4).card + 1 ≤
      ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).card + ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card := by
    intro hne
    have hB4_3 : (B 4).card = 3 := by
      have ⟨x, hx⟩ := hne; dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero x hx).elim
    have hX4eq : X 4 = A 4 := by dsimp only [ X]; rw [if_pos hB4_3]
    have h1 := two_disj_sdiff_pair_identity (B 0) (B 1) (B 2) (B 3) (B 4) h01 h23 (hB3 2) (hB3 3)
      (lin 2 0 (by decide)) (lin 2 1 (by decide)) (lin 3 0 (by decide)) (lin 3 1 (by decide))
    have h2 := two_disj_sdiff_pair_identity (B 2) (B 3) (B 0) (B 1) (B 4) h23 h01 (hB3 0) (hB3 1)
      (lin 0 2 (by decide)) (lin 0 3 (by decide)) (lin 1 2 (by decide)) (lin 1 3 (by decide))
    have ht_eq : (B 4 ∩ (B 2 ∪ B 3) ∩ (B 0 ∪ B 1)).card = (B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3)).card := by
      congr 1; ext x; simp; tauto
    have hA4 := partC (B 4) (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
    have hA4_u : B 4 ∩ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) = (B 4 ∩ (B 0 ∪ B 1)) ∪ (B 4 ∩ (B 2 ∪ B 3)) := by
      ext x; simp; tauto
    have hA4_c := card_union_add_card_inter (B 4 ∩ (B 0 ∪ B 1)) (B 4 ∩ (B 2 ∪ B 3))
    have hA4_i : (B 4 ∩ (B 0 ∪ B 1)) ∩ (B 4 ∩ (B 2 ∪ B 3)) = B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3) := by
      ext x; simp; tauto
    rw [hA4_u] at hA4; rw [hA4_i] at hA4_c; rw [hX4eq]
    change (B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card + 1 ≤ _
    omega
  have hX4_sub_A4 : X 4 ⊆ A 4 := by dsimp only [ X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA4_notB : ∀ x ∈ A 4, x ∈ B 4 ∧ x ∉ B 0 ∧ x ∉ B 1 ∧ x ∉ B 2 ∧ x ∉ B 3 := by
    intro x hx; change x ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) at hx
    simp only [mDiff, mOr, not_or] at hx
    exact ⟨hx.1, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2, hx.2.2⟩
  have ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
  change Z = {z0, z1} at hZeq
  have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
  have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
  let Q1_pool : Finset (Fin n) := (B 0 ∪ B 1) \ (B 2 ∪ B 3)
  have hQ1_ge2 : 2 ≤ Q1_pool.card := by
    have heq : Q1_pool = (B 0 \ (B 2 ∪ B 3)) ∪ (B 1 \ (B 2 ∪ B 3)) := union_sdiff_distrib (B 0) (B 1) (B 2 ∪ B 3)
    rw [heq, unionC (Disjoint.mono sdiff_subset sdiff_subset h01)]; omega
  have hX4_disj_Q1 : Disjoint (X 4) Q1_pool := disjL.mpr λ x hx hq ↦ by
    have hA := hA4_notB x (hX4_sub_A4 hx)
    rcases mOr.mp (mDiff.mp hq).1 with h0 | h1; exact hA.2.1 h0; exact hA.2.2.1 h1
  obtain ⟨a1, b1, hab1, ha1_m, hb1_m, h1_cov, h1_big, _⟩ :=
    pick_two_priority (X 4) Q1_pool hX4_disj_Q1 (by omega)
  let P2_pri : Finset (Fin n) := (X 0 ∪ X 1) \ {a1, b1}
  let Q2_pool : Finset (Fin n) := (B 2 ∪ B 3) \ B 4
  have hQ2_ge4 : 4 ≤ Q2_pool.card := by
    have heq : Q2_pool = (B 2 \ B 4) ∪ (B 3 \ B 4) := union_sdiff_distrib (B 2) (B 3) (B 4)
    rw [heq, unionC (Disjoint.mono sdiff_subset sdiff_subset h23)]; omega
  have hX01_sub : ∀ x ∈ X 0 ∪ X 1, (x ∈ B 0 ∨ x ∈ B 1) ∧ x ∉ B 2 ∧ x ∉ B 3 ∧ x ∉ B 4 := by
    intro x hx; rcases mOr.mp hx with h0 | h1
    · dsimp only [ X] at h0; split_ifs at h0 with hc
      · change x ∈ B 0 \ (B 2 ∪ B 3 ∪ B 4) at h0; simp only [mDiff, mOr, not_or] at h0
        exact ⟨Or.inl h0.1, h0.2.1.1, h0.2.1.2, h0.2.2⟩
      · exact (outZero x h0).elim
    · dsimp only [ X] at h1; split_ifs at h1 with hc
      · change x ∈ B 1 \ (B 2 ∪ B 3 ∪ B 4) at h1; simp only [mDiff, mOr, not_or] at h1
        exact ⟨Or.inr h1.1, h1.2.1.1, h1.2.1.2, h1.2.2⟩
      · exact (outZero x h1).elim
  have hP2_disj_Q2 : Disjoint P2_pri Q2_pool := disjL.mpr λ x hx hq ↦ by
    have h := hX01_sub x (mDiff.mp hx).1
    rcases mOr.mp (mDiff.mp hq).1 with h2 | h3; exact h.2.1 h2; exact h.2.2.1 h3
  obtain ⟨a2, b2, hab2, ha2_m, hb2_m, h2_cov, h2_big, _⟩ :=
    pick_two_priority P2_pri Q2_pool hP2_disj_Q2 (by omega)
  have h1_props : ∀ v ∈ X 4 ∪ Q1_pool, v ∉ Z ∧ v ∉ S 1 ∧ v ∉ B 2 ∧ v ∉ B 3 := by
    intro v hv; rcases mOr.mp hv with h | h
    · have hA := hA4_notB v (hX4_sub_A4 h)
      exact ⟨λ hZ ↦ hZB v hZ 4 hA.1, by change v ∉ B 2 ∪ B 3; simp [hA.2.2.2.1, hA.2.2.2.2], hA.2.2.2.1, hA.2.2.2.2⟩
    · have ⟨h01v, h23v⟩ := mDiff.mp h
      have hnotZ : v ∉ Z := λ hZ ↦ by rcases mOr.mp h01v with h0 | h1; exact hZB v hZ 0 h0; exact hZB v hZ 1 h1
      simp only [mOr, not_or] at h23v
      exact ⟨hnotZ, by change v ∉ B 2 ∪ B 3; simp [h23v.1, h23v.2], h23v.1, h23v.2⟩
  have h2_props : ∀ v ∈ P2_pri ∪ Q2_pool, v ∉ Z ∧ v ∉ S 2 ∧ v ≠ a1 ∧ v ≠ b1 := by
    intro v hv; rcases mOr.mp hv with h | h
    · have ⟨hx01, hnab⟩ := mDiff.mp h; have hsub := hX01_sub v hx01
      have hnotZ : v ∉ Z := λ hZ ↦ by rcases hsub.1 with h0 | h1; exact hZB v hZ 0 h0; exact hZB v hZ 1 h1
      simp only [mIns, mOne, not_or] at hnab
      exact ⟨hnotZ, by change v ∉ B 4; exact hsub.2.2.2, hnab.1, hnab.2⟩
    · have ⟨h23v, h4v⟩ := mDiff.mp h
      have hnotZ : v ∉ Z := λ hZ ↦ by rcases mOr.mp h23v with h2 | h3; exact hZB v hZ 2 h2; exact hZB v hZ 3 h3
      have hna1 : v ≠ a1 := λ heq ↦ by
        subst heq; rcases mOr.mp h23v with h2 | h3; exact (h1_props v ha1_m).2.2.1 h2; exact (h1_props v ha1_m).2.2.2 h3
      have hnb1 : v ≠ b1 := λ heq ↦ by
        subst heq; rcases mOr.mp h23v with h2 | h3; exact (h1_props v hb1_m).2.2.1 h2; exact (h1_props v hb1_m).2.2.2 h3
      exact ⟨hnotZ, by change v ∉ B 4; exact h4v, hna1, hnb1⟩
  have ⟨F1, hM0, hM1, hM2, hF1_hit⟩ := two_disj_z2_mf ℋ S Z z0 z1 a1 b1 a2 b2
    hz01 hab1 hab2 hz0Z hz1Z
    (h1_props a1 ha1_m).1 (h1_props b1 hb1_m).1 (h2_props a2 ha2_m).1 (h2_props b2 hb2_m).1
    hZ_notS (h1_props a1 ha1_m).2.1 (h1_props b1 hb1_m).2.1 (h2_props a2 ha2_m).2.1 (h2_props b2 hb2_m).2.1
    ⟨(h2_props a2 ha2_m).2.2.1, (h2_props a2 ha2_m).2.2.2⟩
    ⟨(h2_props b2 hb2_m).2.2.1, (h2_props b2 hb2_m).2.2.2⟩ hnot_H_Z
  have hM0_no : ∀ v, v ∉ Z → ¬ isMatched F1 0 v := λ v hvZ hm ↦ by
    rcases (hM0 v).mp hm with rfl | rfl; exact hvZ hz0Z; exact hvZ hz1Z
  have hX4_cov_le2 : (X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x := λ hle x hx ↦ by
    rcases h1_cov hle x hx with rfl | rfl
    · exact cov_ge_of_isMatched_one 1 ((hM1 x).mpr (Or.inr (Or.inl rfl)))
    · exact cov_ge_of_isMatched_one 1 ((hM1 x).mpr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨F1, ?_, hF1_hit, ?_, ?_, ?_⟩
  · intro v hv c; rw [hZeq] at hv; simp only [mIns, mOne] at hv
    rcases hv with rfl | rfl <;> fin_cases c
    · exact (hM0 v).mpr (Or.inl rfl)
    · exact (hM1 v).mpr (Or.inl rfl)
    · exact (hM2 v).mpr (Or.inl rfl)
    · exact (hM0 v).mpr (Or.inr rfl)
    · exact (hM1 v).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (hM2 v).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · by_cases hle2 : (X 4).card ≤ 2
    · have hemp : (X 4).filter (λ v ↦ cov F1 v = 0) = ∅ := filter_eq_empty_iff.mpr λ x hx h0 ↦ by
        have := hX4_cov_le2 hle2 x hx; omega
      rw [hemp]; simp
    · have ⟨ha1X, hb1X⟩ := h1_big (by omega)
      have hX4ne : (X 4).Nonempty := ⟨a1, ha1X⟩
      have hU4_le : ((X 4).filter (λ v ↦ cov F1 v = 0)).card ≤ (X 4).card - 2 := by
        have ha1c : 1 ≤ cov F1 a1 := cov_ge_of_isMatched_one 1 ((hM1 a1).mpr (Or.inr (Or.inl rfl)))
        have hb1c : 1 ≤ cov F1 b1 := cov_ge_of_isMatched_one 1 ((hM1 b1).mpr (Or.inr (Or.inr (Or.inr rfl))))
        have hsub : (X 4).filter (λ v ↦ cov F1 v = 0) ⊆ ((X 4).erase a1).erase b1 := λ x hx ↦
          mErase.mpr ⟨λ h ↦ by subst h; have := (mFilt.mp hx).2; omega,
            mErase.mpr ⟨λ h ↦ by subst h; have := (mFilt.mp hx).2; omega, (mFilt.mp hx).1⟩⟩
        calc _ ≤ (((X 4).erase a1).erase b1).card := monoC hsub
          _ = (X 4).card - 2 := by rw [card_erase_of_mem (mErase.mpr ⟨hab1.symm, hb1X⟩), card_erase_of_mem ha1X]; omega
      have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 0 v) =
          (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := filter_true_of_mem λ v hv ↦ hM0_no v λ hZ ↦ by
        rcases mOr.mp (mDiff.mp hv).1 with h2 | h3; exact hZB v hZ 2 h2; exact hZB v hZ 3 h3
      have hP1_all : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 1 v) =
          (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4) := filter_true_of_mem λ v hv hm ↦ by
        rcases (hM1 v).mp hm with rfl | rfl | rfl | rfl
        · rcases mOr.mp (mDiff.mp hv).1 with h0 | h1; exact hZB v hz0Z 0 h0; exact hZB v hz0Z 1 h1
        · exact (mDiff.mp hv).2 (inR _ (hA4_notB v (hX4_sub_A4 ha1X)).1)
        · rcases mOr.mp (mDiff.mp hv).1 with h0 | h1; exact hZB v hz1Z 0 h0; exact hZB v hz1Z 1 h1
        · exact (mDiff.mp hv).2 (inR _ (hA4_notB v (hX4_sub_A4 hb1X)).1)
      rw [hP0_all, hP1_all]; have := hP01_ge hX4ne; omega
  · intro i hi ⟨u, hu⟩
    have huX : u ∈ X 0 ∪ X 1 := by
      rcases hi with rfl | rfl; exact inL _ (mFilt.mp hu).1; exact inR _ (mFilt.mp hu).1
    have huc0 : cov F1 u = 0 := (mFilt.mp hu).2
    have hu_not1 : u ≠ a1 ∧ u ≠ b1 :=
      ⟨λ h ↦ by subst h; have := cov_ge_of_isMatched_one 1 ((hM1 u).mpr (Or.inr (Or.inl rfl))); omega,
       λ h ↦ by subst h; have := cov_ge_of_isMatched_one 1 ((hM1 u).mpr (Or.inr (Or.inr (Or.inr rfl)))); omega⟩
    have huP2 : u ∈ P2_pri := mDiff.mpr ⟨huX, by simp [hu_not1.1, hu_not1.2]⟩
    have hP2_ge3 : 3 ≤ P2_pri.card := by
      by_contra hlt
      rcases h2_cov (by omega) u huP2 with rfl | rfl
      · have := cov_ge_of_isMatched_one 2 ((hM2 u).mpr (Or.inr (Or.inl rfl))); omega
      · have := cov_ge_of_isMatched_one 2 ((hM2 u).mpr (Or.inr (Or.inr (Or.inr rfl)))); omega
    have ⟨ha2P, hb2P⟩ := h2_big (by omega)
    have hemp : ((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v) = ∅ :=
      filter_eq_empty_iff.mpr λ v hv hm ↦ by
        rcases (hM2 v).mp hm with rfl | rfl | rfl | rfl
        · rcases mOr.mp (mDiff.mp hv).1 with h2 | h3; exact hZB v hz0Z 2 h2; exact hZB v hz0Z 3 h3
        · exact disjL.mp hP2_disj_Q2 ha2P (mDiff.mpr ⟨(mDiff.mp hv).1, λ h4 ↦ (mDiff.mp hv).2 (inR _ h4)⟩)
        · rcases mOr.mp (mDiff.mp hv).1 with h2 | h3; exact hZB v hz1Z 2 h2; exact hZB v hz1Z 3 h3
        · exact disjL.mp hP2_disj_Q2 hb2P (mDiff.mpr ⟨(mDiff.mp hv).1, λ h4 ↦ (mDiff.mp hv).2 (inR _ h4)⟩)
    rw [hemp]; simp
  · intro i _ _; right
    refine ⟨?_, hM0_no, hX4_cov_le2⟩
    have hsub : ((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v) ⊆ {a2, b2} := λ v hv ↦ by
      have hv1 := (mFilt.mp hv).1; have hm := (mFilt.mp hv).2
      rcases (hM2 v).mp hm with rfl | rfl | rfl | rfl
      · exact (by rcases mOr.mp (mDiff.mp hv1).1 with h0 | h1; exact hZB v hz0Z 0 h0; exact hZB v hz0Z 1 h1 : False).elim
      · exact mem_insert_self _ _
      · exact (by rcases mOr.mp (mDiff.mp hv1).1 with h0 | h1; exact hZB v hz1Z 0 h0; exact hZB v hz1Z 1 h1 : False).elim
      · exact mem_insert_of_mem (mem_singleton_self _)
    exact (monoC hsub).trans card_le_two

private lemma two_disj_step1 {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h23 : Disjoint (B 2) (B 3)) :
    let ℋ : Finset (Finset (Fin n)) := (Ω : Finset (Fin 5)).image B
    let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2 ∪ B 3, B 4]
    let Z : Finset (Fin n) := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
    let A : Fin 5 → Finset (Fin n) :=
      ![B 0 \ (B 2 ∪ B 3 ∪ B 4), B 1 \ (B 2 ∪ B 3 ∪ B 4), B 2 \ (B 0 ∪ B 1 ∪ B 4),
        B 3 \ (B 0 ∪ B 1 ∪ B 4), B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)]
    let X : Fin 5 → Finset (Fin n) := λ i ↦ if (B i).card = 3 then A i else ∅
    ∃ F1 : MatchFamily ℋ S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) ∧
      -- P0/P1 free bound for covering U4 = X 4.filter (cov F1 = 0):
      ((X 4).filter (λ v ↦ cov F1 v = 0)).card ≤
        (((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 0 v)).card +
        (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 1 v)).card ∧
      -- M2 non-Z touches for Q2 (i in {0,1} vs i in {2,3}):
      ((∀ i : Fin 5, (i = 0 ∨ i = 1) → ((X i).filter (λ v ↦ cov F1 v = 0)).Nonempty →
          (((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v)).card ≤ 1) ∧
       (∀ i : Fin 5, (i = 2 ∨ i = 3) → ((X i).filter (λ v ↦ cov F1 v = 0)).Nonempty →
          (((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v)).card ≤ 1 ∨
          ((((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v)).card ≤ 2 ∧
           (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧
           ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x)))) := by
  intro ℋ S Z A X
  have hZB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mDiff.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · change v ∉ B 0 ∪ B 1; simp only [mOr, not_or]; exact ⟨hZB v hv 0, hZB v hv 1⟩
    · change v ∉ B 2 ∪ B 3; simp only [mOr, not_or]; exact ⟨hZB v hv 2, hZB v hv 3⟩
    · change v ∉ B 4; exact hZB v hv 4
  have hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ ℋ, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩; obtain ⟨i, _, rfl⟩ := mImg.mp hE; exact hZB z hz i hzE
  have hB0m23 : 1 ≤ (B 0 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 0) (B 2) (B 3); have := hB3 0
    have := lin 0 2 (by decide); have := lin 0 3 (by decide); omega
  have hB1m23 : 1 ≤ (B 1 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 1) (B 2) (B 3); have := hB3 1
    have := lin 1 2 (by decide); have := lin 1 3 (by decide); omega
  have hB2m01 : 1 ≤ (B 2 \ (B 0 ∪ B 1)).card := by
    have := card_sdiff_union_ge (B 2) (B 0) (B 1); have := hB3 2
    have := lin 2 0 (by decide); have := lin 2 1 (by decide); omega
  have hB1m4 : 2 ≤ (B 1 \ B 4).card := card_sdiff_pair_ge (hB3 1) (lin 1 4 (by decide))
  have hB2m4 : 2 ≤ (B 2 \ B 4).card := card_sdiff_pair_ge (hB3 2) (lin 2 4 (by decide))
  have hB3m4 : 2 ≤ (B 3 \ B 4).card := card_sdiff_pair_ge (hB3 3) (lin 3 4 (by decide))
  -- Triple-saving bound: |P0| + |P1| >= |X 4| + 1 whenever X 4 is nonempty (and >= 0 always)!
  have hP01_ge : (X 4).Nonempty → (X 4).card + 1 ≤
      ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).card + ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card := by
    intro hne
    have hB4_3 : (B 4).card = 3 := by
      have ⟨x, hx⟩ := hne; dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero x hx).elim
    have hX4eq : X 4 = A 4 := by dsimp only [ X]; rw [if_pos hB4_3]
    have h1 := two_disj_sdiff_pair_identity (B 0) (B 1) (B 2) (B 3) (B 4) h01 h23 (hB3 2) (hB3 3)
      (lin 2 0 (by decide)) (lin 2 1 (by decide)) (lin 3 0 (by decide)) (lin 3 1 (by decide))
    have h2 := two_disj_sdiff_pair_identity (B 2) (B 3) (B 0) (B 1) (B 4) h23 h01 (hB3 0) (hB3 1)
      (lin 0 2 (by decide)) (lin 0 3 (by decide)) (lin 1 2 (by decide)) (lin 1 3 (by decide))
    have ht_eq : (B 4 ∩ (B 2 ∪ B 3) ∩ (B 0 ∪ B 1)).card = (B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3)).card := by
      congr 1; ext x; simp; tauto
    have hA4 := partC (B 4) (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
    have hA4_u : B 4 ∩ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) = (B 4 ∩ (B 0 ∪ B 1)) ∪ (B 4 ∩ (B 2 ∪ B 3)) := by
      ext x; simp; tauto
    have hA4_c := card_union_add_card_inter (B 4 ∩ (B 0 ∪ B 1)) (B 4 ∩ (B 2 ∪ B 3))
    have hA4_i : (B 4 ∩ (B 0 ∪ B 1)) ∩ (B 4 ∩ (B 2 ∪ B 3)) = B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3) := by
      ext x; simp; tauto
    rw [hA4_u] at hA4; rw [hA4_i] at hA4_c; rw [hX4eq]
    change (B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card + 1 ≤ _
    omega
  have hX4_sub_A4 : X 4 ⊆ A 4 := by dsimp only [ X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA4_notB : ∀ x ∈ A 4, x ∈ B 4 ∧ x ∉ B 0 ∧ x ∉ B 1 ∧ x ∉ B 2 ∧ x ∉ B 3 := by
    intro x hx; change x ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) at hx
    simp only [mDiff, mOr, not_or] at hx
    exact ⟨hx.1, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2, hx.2.2⟩
  -- Helper: pick w0 (in X 4 if nonempty, else B 2 \ (B 0 u B 1)), w1 in B 0 \ (B 2 u B 3), w2 in B 1 \ B 4!
  have hw_pick : ∃ w0 w1 w2 : Fin n,
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
      w0 ∉ Z ∧ w1 ∉ Z ∧ w2 ∉ Z ∧
      w0 ∉ S 0 ∧ w1 ∉ S 1 ∧ w2 ∉ S 2 ∧
      ((X 4).Nonempty → w0 ∈ X 4) := by
    have ⟨w1, hw1⟩ := posC.mp (by omega : 0 < (B 0 \ (B 2 ∪ B 3)).card)
    have ⟨w2, hw2⟩ := posC.mp (by omega : 0 < (B 1 \ B 4).card)
    have hw1_0 := (mDiff.mp hw1).1; have hw1_23 := (mDiff.mp hw1).2
    have hw2_1 := (mDiff.mp hw2).1; have hw2_4 := (mDiff.mp hw2).2
    have hw12 : w1 ≠ w2 := λ h ↦ disjL.mp h01 hw1_0 (h ▸ hw2_1)
    have hw1Z : w1 ∉ Z := λ h ↦ hZB w1 h 0 hw1_0
    have hw2Z : w2 ∉ Z := λ h ↦ hZB w2 h 1 hw2_1
    have hw1S : w1 ∉ S 1 := by simpa [S] using hw1_23
    have hw2S : w2 ∉ S 2 := by simpa [S] using hw2_4
    by_cases hX4 : (X 4).Nonempty
    · have ⟨w0, hw0⟩ := hX4
      have hA := hA4_notB w0 (hX4_sub_A4 hw0)
      refine ⟨w0, w1, w2, λ h ↦ hA.2.1 (h ▸ hw1_0), λ h ↦ hA.2.2.1 (h ▸ hw2_1), hw12,
        λ h ↦ hZB w0 h 4 hA.1, hw1Z, hw2Z,
        by simp [S, hA.2.1, hA.2.2.1], hw1S, hw2S, λ _ ↦ hw0⟩
    · have ⟨w0, hw0⟩ := posC.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 1)).card)
      have hw0_2 := (mDiff.mp hw0).1; have hw0_01 := (mDiff.mp hw0).2
      simp only [mOr, not_or] at hw0_01
      refine ⟨w0, w1, w2, λ h ↦ hw0_01.1 (h ▸ hw1_0), λ h ↦ hw0_01.2 (h ▸ hw2_1), hw12,
        λ h ↦ hZB w0 h 2 hw0_2, hw1Z, hw2Z,
        by simp [S, hw0_01.1, hw0_01.2], hw1S, hw2S, λ h ↦ (hX4 h).elim⟩
  by_cases hz0 : Z.card = 0
  · refine ⟨emptyMF ℋ S, ?_, by simp [emptyMF], ?_, ?_, ?_⟩
    · intro v hv; rw [card_eq_zero.mp hz0] at hv; exact (outZero v hv).elim
    · have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (λ v ↦ ¬ isMatched (emptyMF ℋ S) 0 v) =
          (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := by simp [emptyMF, isMatched]
      have hP1_all : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ ¬ isMatched (emptyMF ℋ S) 1 v) =
          (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4) := by simp [emptyMF, isMatched]
      rw [hP0_all, hP1_all]
      by_cases hX4 : (X 4).Nonempty
      · have hle : ((X 4).filter (λ v ↦ cov (emptyMF ℋ S) v = 0)).card ≤ (X 4).card := monoC (filter_subset _ _)
        have := hP01_ge hX4; omega
      · rw [noPt.mp hX4]; simp
    · intro i _ _; simp [emptyMF, isMatched]
    · intro i _ _; left; simp [emptyMF, isMatched]
  · by_cases hz1 : Z.card = 1
    · have ⟨z0, hZeq⟩ := card_eq_one.mp hz1
      have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
      have ⟨w0, w1, w2, h01w, h02w, h12w, hw0Z, hw1Z, hw2Z, hw0S, hw1S, hw2S, hw0X4⟩ := hw_pick
      let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, w0)], [(z0, w1)], [(z0, w2)] ]
      let F1 := mfOfPairs ℋ S L
        (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact ne_of_mem_notMem Z hz0Z (by assumption))
        (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact hnot_H_Z z0 hz0Z _ E hE)
        (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact ⟨hZ_notS z0 hz0Z _, by assumption⟩)
        (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;> subst hp <;> subst hq <;> exact (hne rfl).elim)
        (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
              simp [L] at hp hq; subst hp; subst hq
              rw [pair_Z_nonZ_eq_iff hz0Z hz0Z (by assumption) (by assumption)] at heq
              first | exact h01w heq.2 | exact h01w heq.2.symm
                    | exact h02w heq.2 | exact h02w heq.2.symm
                    | exact h12w heq.2 | exact h12w heq.2.symm))
      have hF1_only : ∀ (c : Fin 3) (v : Fin n), v ∉ Z → isMatched F1 c v → v = ![w0, w1, w2] c := by
        intro c v hvZ hm; rw [isMatched_mfOfPairs] at hm; have ⟨p, hp, hv⟩ := hm
        fin_cases c <;> simp [L] at hp <;> subst hp <;> rcases hv with rfl | rfl <;> first | exact (hvZ hz0Z).elim | rfl
      refine ⟨F1, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv c; rw [hZeq, mOne] at hv; subst hv
        rw [isMatched_mfOfPairs]; fin_cases c <;> simp [L]
      · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mImg.mp he
        have hp' := mSet.mp hp; fin_cases c <;> simp [L] at hp' <;> subst hp' <;> exact ⟨z0, mem_insert_self _ _, hz0Z⟩
      · by_cases hX4 : (X 4).Nonempty
        · have hw0_mem := hw0X4 hX4
          have hw0_cov : 1 ≤ cov F1 w0 := cov_ge_of_isMatched_one 0 (by rw [isMatched_mfOfPairs]; simp [L])
          have hU4_le : ((X 4).filter (λ v ↦ cov F1 v = 0)).card ≤ (X 4).card - 1 := by
            have hsub : (X 4).filter (λ v ↦ cov F1 v = 0) ⊆ (X 4).erase w0 := λ x hx ↦
              mErase.mpr ⟨λ h ↦ by subst h; have := (mFilt.mp hx).2; omega, (mFilt.mp hx).1⟩
            calc _ ≤ ((X 4).erase w0).card := monoC hsub
              _ = (X 4).card - 1 := card_erase_of_mem hw0_mem
          have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 0 v) =
              (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := filter_true_of_mem λ v hv hm ↦ by
            have hvZ : v ∉ Z := λ h ↦ by
              rcases mOr.mp (mDiff.mp hv).1 with h2 | h3; exact hZB v h 2 h2; exact hZB v h 3 h3
            have heq := hF1_only 0 v hvZ hm; dsimp at heq; subst heq
            exact (mDiff.mp hv).2 (inR _ (hA4_notB v (hX4_sub_A4 hw0_mem)).1)
          have hP1_ge : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card - 1 ≤
              (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ ¬ isMatched F1 1 v)).card := by
            have h1 := filterC (s := (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)) (p := λ v ↦ isMatched F1 1 v)
            have hsub : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ isMatched F1 1 v) ⊆ {w1} := λ v hv ↦ by
              have hv1 := (mFilt.mp hv).1
              have hvZ : v ∉ Z := λ h ↦ by
                rcases mOr.mp (mDiff.mp hv1).1 with h0 | h1; exact hZB v h 0 h0; exact hZB v h 1 h1
              exact mOne.mpr (by simpa using hF1_only 1 v hvZ (mFilt.mp hv).2)
            have hc := monoC hsub; rw [oneC] at hc; omega
          rw [hP0_all]; have := hP01_ge hX4; omega
        · rw [noPt.mp hX4]; simp
      · intro i _ _
        have hsub : ((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v) ⊆ {w2} := λ v hv ↦ by
          have hv1 := (mFilt.mp hv).1
          have hvZ : v ∉ Z := λ h ↦ by
            rcases mOr.mp (mDiff.mp hv1).1 with h2 | h3; exact hZB v h 2 h2; exact hZB v h 3 h3
          exact mOne.mpr (by simpa using hF1_only 2 v hvZ (mFilt.mp hv).2)
        calc _ ≤ ({w2} : Finset (Fin n)).card := monoC hsub
          _ = 1 := oneC w2
      · intro i _ _; left
        have hsub : ((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched F1 2 v) ⊆ {w2} := λ v hv ↦ by
          have hv1 := (mFilt.mp hv).1
          have hvZ : v ∉ Z := λ h ↦ by
            rcases mOr.mp (mDiff.mp hv1).1 with h0 | h1; exact hZB v h 0 h0; exact hZB v h 1 h1
          exact mOne.mpr (by simpa using hF1_only 2 v hvZ (mFilt.mp hv).2)
        calc _ ≤ ({w2} : Finset (Fin n)).card := monoC hsub
          _ = 1 := oneC w2
    · by_cases hz2 : Z.card = 2
      · exact two_disj_step1_z2 B hB3 lin h01 h23 hz2
      · -- |Z| >= 3: circleZFamily with w = ![w0, w1, w2]!
        have ⟨w0, w1, w2, _, _, _, hw0Z, hw1Z, hw2Z, hw0S, hw1S, hw2S, hw0X4⟩ := hw_pick
        let w : Fin 3 → Fin n := ![w0, w1, w2]
        have hZ_disj_B : ∀ E ∈ ℋ, Disjoint Z E := by
          intro E hE; obtain ⟨i, _, rfl⟩ := mImg.mp hE; exact disjL.mpr (λ v hv ↦ hZB v hv i)
        have hZ_disj_S : ∀ c : Fin 3, Disjoint Z (S c) := λ c ↦ disjL.mpr (λ v hv ↦ hZ_notS v hv c)
        have hw_notZ : ∀ c : Fin 3, w c ∉ Z := λ c ↦ by fin_cases c <;> assumption
        have hw_notS : ∀ c : Fin 3, w c ∉ S c := λ c ↦ by fin_cases c <;> assumption
        have hbig : (Z.card % 2 = 1 ∧ 3 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 3 + 1 ≤ Z.card) := by omega
        have ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily ℋ S Z hZ_disj_B hZ_disj_S w hw_notZ hw_notS hbig
        refine ⟨FZ, hFZ_cov, hFZ_hit, ?_, ?_, ?_⟩
        · by_cases hX4 : (X 4).Nonempty
          · have hw0_mem := hw0X4 hX4
            have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (λ v ↦ ¬ isMatched FZ 0 v) =
                (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := filter_true_of_mem λ v hv hm ↦ by
              have hvZ : v ∉ Z := λ h ↦ by
                rcases mOr.mp (mDiff.mp hv).1 with h2 | h3; exact hZB v h 2 h2; exact hZB v h 3 h3
              have heq := (hFZ_only 0 v hvZ hm).2; dsimp [w] at heq; subst heq
              exact (mDiff.mp hv).2 (inR _ (hA4_notB v (hX4_sub_A4 hw0_mem)).1)
            have hP1_ge : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card - 1 ≤
                (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ ¬ isMatched FZ 1 v)).card := by
              have h1 := filterC (s := (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)) (p := λ v ↦ isMatched FZ 1 v)
              have hsub : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (λ v ↦ isMatched FZ 1 v) ⊆ {w1} := λ v hv ↦ by
                have hv1 := (mFilt.mp hv).1
                have hvZ : v ∉ Z := λ h ↦ by
                  rcases mOr.mp (mDiff.mp hv1).1 with h0 | h1; exact hZB v h 0 h0; exact hZB v h 1 h1
                exact mOne.mpr (by simpa [w] using (hFZ_only 1 v hvZ (mFilt.mp hv).2).2)
              have hc := monoC hsub; rw [oneC] at hc; omega
            have hU4_le : ((X 4).filter (λ v ↦ cov FZ v = 0)).card ≤ (X 4).card := monoC (filter_subset _ _)
            rw [hP0_all]; have := hP01_ge hX4; omega
          · rw [noPt.mp hX4]; simp
        · intro i _ _
          have hsub : ((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (λ v ↦ isMatched FZ 2 v) ⊆ {w2} := λ v hv ↦ by
            have hv1 := (mFilt.mp hv).1
            have hvZ : v ∉ Z := λ h ↦ by
              rcases mOr.mp (mDiff.mp hv1).1 with h2 | h3; exact hZB v h 2 h2; exact hZB v h 3 h3
            exact mOne.mpr (by simpa [w] using (hFZ_only 2 v hvZ (mFilt.mp hv).2).2)
          calc _ ≤ ({w2} : Finset (Fin n)).card := monoC hsub
            _ = 1 := oneC w2
        · intro i _ _; left
          have hsub : ((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (λ v ↦ isMatched FZ 2 v) ⊆ {w2} := λ v hv ↦ by
            have hv1 := (mFilt.mp hv).1
            have hvZ : v ∉ Z := λ h ↦ by
              rcases mOr.mp (mDiff.mp hv1).1 with h0 | h1; exact hZB v h 0 h0; exact hZB v h 1 h1
            exact mOne.mpr (by simpa [w] using (hFZ_only 2 v hvZ (mFilt.mp hv).2).2)
          calc _ ≤ ({w2} : Finset (Fin n)).card := monoC hsub
            _ = 1 := oneC w2

-- Helper: match min(|U|, |V|) pairs between two disjoint sets U, V of completely uncovered vertices in color c
private lemma matchPairMin {n m : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily ℋ S) (c : Fin m) (U V : Finset (Fin n))
    (hUV : Disjoint U V)
    (hnotB : ∀ u ∈ U, ∀ v ∈ V, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c) (hVS : ∀ v ∈ V, v ∉ S c)
    (hU0 : ∀ u ∈ U, ∀ c', ¬ isMatched F c' u)
    (hV0 : ∀ v ∈ V, ∀ c', ¬ isMatched F c' v) :
    ∃ F' : MatchFamily ℋ S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ V) ∧
      ((U.filter (λ u ↦ cov F' u = 0)) = ∅ ∨ (V.filter (λ v ↦ cov F' v = 0)) = ∅) ∧
      ((U.filter (λ u ↦ cov F' u = 0)).card + min U.card V.card ≤ U.card) ∧
      ((V.filter (λ v ↦ cov F' v = 0)).card + min U.card V.card ≤ V.card) ∧
      ((U.filter (λ u ↦ isMatched F' c u)).card = min U.card V.card) ∧
      ((V.filter (λ v ↦ isMatched F' c v)).card = min U.card V.card) ∧
      (min U.card V.card = 0 → ∀ v, isMatched F' c v ↔ isMatched F c v) := by
  let k := min U.card V.card
  have ⟨U₁, hU₁sub, hU₁card⟩ := exists_subset_card_eq (Nat.min_le_left U.card V.card)
  have hVfree : V.filter (λ v ↦ ¬ isMatched F c v) = V := filter_true_of_mem λ v hv ↦ hV0 v hv c
  have ⟨F', hmono, hU₁cov, hother, honly, hedges, hrem⟩ := matchInto F c U₁ V
    (disjoint_of_subset_left hU₁sub hUV)
    (λ u hu ↦ hnotB u (hU₁sub hu))
    (λ u hu ↦ hUS u (hU₁sub hu)) hVS
    (λ u hu ↦ hU0 u (hU₁sub hu) c)
    (λ u hu _ _ c' he ↦ hU0 u (hU₁sub hu) c' ⟨_, he, by simp⟩)
    (by rw [hVfree, hU₁card]; exact Nat.min_le_right _ _)
  have hUfilt : (U.filter (λ u ↦ isMatched F' c u)).card = k := by
    have heq : U.filter (λ u ↦ isMatched F' c u) = U₁ := by
      ext u; simp only [mFilt]
      constructor
      · rintro ⟨huU, ⟨e, he, hue⟩⟩
        rcases hedges c e he with hold | ⟨_, u', hu', v', hv', rfl⟩
        · exact (hU0 u huU c ⟨e, hold, hue⟩).elim
        · simp only [mIns, mOne] at hue
          rcases hue with rfl | rfl
          · exact hu'
          · exact (disjL.mp hUV huU hv').elim
      · intro hu1; exact ⟨hU₁sub hu1, hU₁cov u hu1⟩
    rw [heq, hU₁card]
  have hVfilt : (V.filter (λ v ↦ isMatched F' c v)).card = k := by
    have h1 := filterC (s := V) (p := λ v ↦ isMatched F' c v)
    rw [hVfree] at hrem; dsimp only [k] at hU₁card ⊢; omega
  have hU_uncov : (U.filter (λ u ↦ cov F' u = 0)).card + k ≤ U.card := by
    have hsub : U.filter (λ u ↦ cov F' u = 0) ⊆ U \ U₁ := λ u hu ↦ by
      have ⟨huU, hc0⟩ := mFilt.mp hu
      refine mDiff.mpr ⟨huU, λ hu1 ↦ ?_⟩
      have := cov_ge_of_isMatched_one c (hU₁cov u hu1); omega
    calc (U.filter (λ u ↦ cov F' u = 0)).card + k
        ≤ (U \ U₁).card + U₁.card := by rw [hU₁card]; exact Nat.add_le_add_right (monoC hsub) _
      _ = U.card := diffC hU₁sub
  have hV_uncov : (V.filter (λ v ↦ cov F' v = 0)).card + k ≤ V.card := by
    have hsub : V.filter (λ v ↦ cov F' v = 0) ⊆ V.filter (λ v ↦ ¬ isMatched F' c v) := λ v hv ↦
      mFilt.mpr ⟨(mFilt.mp hv).1, λ hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hv).2; omega⟩
    have h1 := filterC (s := V) (p := λ v ↦ isMatched F' c v)
    have hc := monoC hsub; omega
  refine ⟨F', hmono, hother, λ v hv ↦ by rcases honly v hv with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (hU₁sub h)); exact Or.inr (Or.inr h), ?_, hU_uncov, hV_uncov, hUfilt, hVfilt, ?_⟩
  · by_cases hle : U.card ≤ V.card
    · left; exact card_eq_zero.mp (by dsimp only [k] at hU_uncov; omega)
    · right; exact card_eq_zero.mp (by dsimp only [k] at hV_uncov; omega)
  · intro hk0 v
    have hU1e : U₁ = ∅ := card_eq_zero.mp (by rw [hU₁card]; exact hk0)
    constructor
    · intro hm; have ⟨e, he, hve⟩ := hm
      rcases hedges c e he with h | ⟨_, u, hu, _, _, _⟩
      · exact ⟨e, h, hve⟩
      · rw [hU1e] at hu; exact (outZero u hu).elim
    · exact hmono c v

lemma solve_two_disjoint_m3 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (injB : Inj B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h23 : Disjoint (B 2) (B 3)) :
    ∃ F : MatchFamily ((Ω : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2 ∪ B 3, B 4],
      ∀ v : Fin n, 3 ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image B).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v := by
  let ℋ : Finset (Finset (Fin n)) := (Ω : Finset (Fin 5)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2 ∪ B 3, B 4]
  let Z : Finset (Fin n) := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
  let A : Fin 5 → Finset (Fin n) :=
    ![B 0 \ (B 2 ∪ B 3 ∪ B 4), B 1 \ (B 2 ∪ B 3 ∪ B 4), B 2 \ (B 0 ∪ B 1 ∪ B 4),
      B 3 \ (B 0 ∪ B 1 ∪ B 4), B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)]
  let X : Fin 5 → Finset (Fin n) := λ i ↦ if (B i).card = 3 then A i else ∅
  have hZB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mDiff.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hA₀ : ∀ i : Fin 5, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Fin 5, j ≠ i → v ∉ B j := by
    intro i v hv; fin_cases i
    · change v ∈ B 0 \ (B 2 ∪ B 3 ∪ B 4) at hv; simp only [mDiff, mOr, not_or] at hv
      refine ⟨hv.1, λ j hj ↦ ?_⟩; fin_cases j
      · exact (hj rfl).elim
      · exact disjL.mp h01 hv.1
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact hv.2.2
    · change v ∈ B 1 \ (B 2 ∪ B 3 ∪ B 4) at hv; simp only [mDiff, mOr, not_or] at hv
      refine ⟨hv.1, λ j hj ↦ ?_⟩; fin_cases j
      · exact disjR.mp h01 hv.1
      · exact (hj rfl).elim
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact hv.2.2
    · change v ∈ B 2 \ (B 0 ∪ B 1 ∪ B 4) at hv; simp only [mDiff, mOr, not_or] at hv
      refine ⟨hv.1, λ j hj ↦ ?_⟩; fin_cases j
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact (hj rfl).elim
      · exact disjL.mp h23 hv.1
      · exact hv.2.2
    · change v ∈ B 3 \ (B 0 ∪ B 1 ∪ B 4) at hv; simp only [mDiff, mOr, not_or] at hv
      refine ⟨hv.1, λ j hj ↦ ?_⟩; fin_cases j
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact disjR.mp h23 hv.1
      · exact (hj rfl).elim
      · exact hv.2.2
    · change v ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) at hv; simp only [mDiff, mOr, not_or] at hv
      refine ⟨hv.1, λ j hj ↦ ?_⟩; fin_cases j
      · exact hv.2.1.1.1
      · exact hv.2.1.1.2
      · exact hv.2.1.2
      · exact hv.2.2
      · exact (hj rfl).elim
  have hXA : ∀ i : Fin 5, X i ⊆ A i := λ i ↦ by dsimp only [ X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hnot_H_A : ∀ i : Fin 5, ∀ u ∈ A i, ∀ v : Fin n, v ∉ B i → ∀ E ∈ ℋ, ¬ (u ∈ E ∧ v ∈ E) := by
    intro i u hu v hv E hE ⟨huE, hvE⟩
    obtain ⟨k, _, rfl⟩ := mImg.mp hE
    by_cases hki : k = i
    · subst hki; exact hv hvE
    · exact (hA₀ i u hu).2 k hki huE
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := λ i j hij ↦
    disjL.mpr λ v hvi hvj ↦ (hA₀ i v hvi).2 j hij.symm (hA₀ j v hvj).1
  -- Step 1: cover Z!
  have ⟨F1, hF1_Z, _, hF1_U4_bound, hF1_M2_01, hF1_M2_23⟩ := two_disj_step1 B hB3 lin h01 h23
  -- Step 2a & 2b: cover U4 in M 0 (into P0) then M 1 (into P1)!
  let U4 : Finset (Fin n) := (X 4).filter (λ v ↦ cov F1 v = 0)
  let P0 : Finset (Fin n) := (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)
  let P1 : Finset (Fin n) := (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)
  have hU4_free : ∀ u ∈ U4, ∀ c : Fin 3, ¬ isMatched F1 c u := λ u hu c hm ↦ by
    have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hu).2; omega
  let k4a := min U4.card (P0.filter (λ v ↦ ¬ isMatched F1 0 v)).card
  have ⟨U4a, hU4a_sub, hU4a_card⟩ := exists_subset_card_eq (Nat.min_le_left U4.card (P0.filter (λ v ↦ ¬ isMatched F1 0 v)).card)
  let U4b : Finset (Fin n) := U4 \ U4a
  obtain ⟨F2a, h2a_mono, h2a_cov, h2a_other, h2a_only, h2a_edges, _⟩ :=
    matchInto F1 0 U4a P0
      (disjL.mpr λ u hu hv ↦ (mDiff.mp hv).2 (inR _ (hA₀ 4 u (hXA 4 (mFilt.mp (hU4a_sub hu)).1)).1))
      (λ u hu v hv ↦ hnot_H_A 4 u (hXA 4 (mFilt.mp (hU4a_sub hu)).1) v λ h4 ↦ (mDiff.mp hv).2 (inR _ h4))
      (λ u hu ↦ by
        have hA := hA₀ 4 u (hXA 4 (mFilt.mp (hU4a_sub hu)).1)
        simp [S, hA.2 0 (by decide), hA.2 1 (by decide)])
      (λ v hv ↦ by
        have h := (mDiff.mp hv).2; simp only [mOr, not_or] at h; simp [S, h.1.1, h.1.2])
      (λ u hu ↦ hU4_free u (hU4a_sub hu) 0)
      (λ u hu _ _ c' he ↦ hU4_free u (hU4a_sub hu) c' ⟨_, he, by simp⟩)
      (by rw [hU4a_card]; exact Nat.min_le_right _ _)
  have hP1_same : P1.filter (λ v ↦ ¬ isMatched F2a 1 v) = P1.filter (λ v ↦ ¬ isMatched F1 1 v) := by
    ext v; simp only [mFilt, h2a_other 1 v (by decide)]
  have hU4b_card : U4b.card ≤ (P1.filter (λ v ↦ ¬ isMatched F2a 1 v)).card := by
    rw [hP1_same]
    have hsum : U4b.card + U4a.card = U4.card := diffC hU4a_sub
    change U4.card ≤ (P0.filter (λ v ↦ ¬ isMatched F1 0 v)).card + (P1.filter (λ v ↦ ¬ isMatched F1 1 v)).card at hF1_U4_bound
    omega
  obtain ⟨F2, h2_mono, h2_cov, h2_other, _, _, _⟩ :=
    matchInto F2a 1 U4b P1
      (disjL.mpr λ u hu hv ↦ (mDiff.mp hv).2 (inR _ (hA₀ 4 u (hXA 4 (mFilt.mp (mDiff.mp hu).1).1)).1))
      (λ u hu v hv ↦ hnot_H_A 4 u (hXA 4 (mFilt.mp (mDiff.mp hu).1).1) v λ h4 ↦ (mDiff.mp hv).2 (inR _ h4))
      (λ u hu ↦ by
        have hA := hA₀ 4 u (hXA 4 (mFilt.mp (mDiff.mp hu).1).1)
        simp [S, hA.2 2 (by decide), hA.2 3 (by decide)])
      (λ v hv ↦ by
        have h := (mDiff.mp hv).2; simp only [mOr, not_or] at h; simp [S, h.1.1, h.1.2])
      (λ u hu hm ↦ hU4_free u (mDiff.mp hu).1 1 ((h2a_other 1 u (by decide)).mp hm))
      (λ u hu _ _ c' he ↦ by
        rcases h2a_edges c' _ he with h1 | ⟨_, u', hu', v', hv', heq⟩
        · exact hU4_free u (mDiff.mp hu).1 c' ⟨_, h1, by simp⟩
        · rw [pair_ne_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (mDiff.mp hu).2 hu'
          · exact (mDiff.mp hv').2 (inR _ (hA₀ 4 u (hXA 4 (mFilt.mp (mDiff.mp hu).1).1)).1))
      hU4b_card
  have hF2_M2 : ∀ v, isMatched F2 2 v ↔ isMatched F1 2 v := λ v ↦ by
    rw [h2_other 2 v (by decide), h2a_other 2 v (by decide)]
  have hF2_M0_of_U4emp : U4 = ∅ → ∀ v, isMatched F2 0 v ↔ isMatched F1 0 v := λ hU4e v ↦ by
    rw [h2_other 0 v (by decide)]
    have hU4ae : U4a = ∅ := subset_empty.mp (hU4e ▸ hU4a_sub)
    constructor
    · intro hm; have ⟨e, he, hve⟩ := hm
      rcases h2a_edges 0 e he with h1 | ⟨_, u, hu, _, _, _⟩
      · exact ⟨e, h1, hve⟩
      · rw [hU4ae] at hu; exact (outZero u hu).elim
    · exact h2a_mono 0 v
  have hF2_X4 : ∀ v ∈ X 4, 1 ≤ cov F2 v := λ v hv ↦ by
    by_cases hc0 : cov F1 v = 0
    · have hvU4 : v ∈ U4 := mFilt.mpr ⟨hv, hc0⟩
      by_cases hva : v ∈ U4a
      · exact cov_ge_of_isMatched_one 0 (h2_mono 0 v (h2a_cov v hva))
      · exact cov_ge_of_isMatched_one 1 (h2_cov v (mDiff.mpr ⟨hvU4, hva⟩))
    · have hle : cov F1 v ≤ cov F2 v := by
        unfold cov; apply monoC; intro c hc; simp only [mFilt, inU, true_and] at hc ⊢
        exact h2_mono c v (h2a_mono c v hc)
      omega
  -- Step 2c: match U2 vs U3 in M 0!
  let U2 : Finset (Fin n) := (X 2).filter (λ v ↦ cov F2 v = 0)
  let U3 : Finset (Fin n) := (X 3).filter (λ v ↦ cov F2 v = 0)
  obtain ⟨F3a, h3a_mono, h3a_other, _, h3a_emp, h3a_u2, h3a_u3, _, _, h3a_zero⟩ :=
    matchPairMin F2 0 U2 U3
      (Disjoint.mono ((filter_subset _ _).trans (hXA 2)) ((filter_subset _ _).trans (hXA 3)) (hA_disj 2 3 (by decide)))
      (λ u hu v hv ↦ hnot_H_A 2 u (hXA 2 (mFilt.mp hu).1) v ((hA₀ 3 v (hXA 3 (mFilt.mp hv).1)).2 2 (by decide)))
      (λ u hu ↦ by have h := hA₀ 2 u (hXA 2 (mFilt.mp hu).1); simp [S, h.2 0 (by decide), h.2 1 (by decide)])
      (λ v hv ↦ by have h := hA₀ 3 v (hXA 3 (mFilt.mp hv).1); simp [S, h.2 0 (by decide), h.2 1 (by decide)])
      (λ u hu c hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hu).2; omega)
      (λ v hv c hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hv).2; omega)
  -- Step 2d: match U0 vs U1 in M 1!
  let U0 : Finset (Fin n) := (X 0).filter (λ v ↦ cov F3a v = 0)
  let U1 : Finset (Fin n) := (X 1).filter (λ v ↦ cov F3a v = 0)
  obtain ⟨F3, h3_mono, h3_other, _, h3_emp, h3_u0, h3_u1, _, _, _⟩ :=
    matchPairMin F3a 1 U0 U1
      (Disjoint.mono ((filter_subset _ _).trans (hXA 0)) ((filter_subset _ _).trans (hXA 1)) (hA_disj 0 1 (by decide)))
      (λ u hu v hv ↦ hnot_H_A 0 u (hXA 0 (mFilt.mp hu).1) v ((hA₀ 1 v (hXA 1 (mFilt.mp hv).1)).2 0 (by decide)))
      (λ u hu ↦ by have h := hA₀ 0 u (hXA 0 (mFilt.mp hu).1); simp [S, h.2 2 (by decide), h.2 3 (by decide)])
      (λ v hv ↦ by have h := hA₀ 1 v (hXA 1 (mFilt.mp hv).1); simp [S, h.2 2 (by decide), h.2 3 (by decide)])
      (λ u hu c hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hu).2; omega)
      (λ v hv c hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hv).2; omega)
  -- Step 2e: match V01 vs V23 in M 2!
  let V01 : Finset (Fin n) := (X 0 ∪ X 1).filter (λ v ↦ cov F3 v = 0)
  let V23 : Finset (Fin n) := (X 2 ∪ X 3).filter (λ v ↦ cov F3 v = 0)
  have hF3_M2 : ∀ v, isMatched F3 2 v ↔ isMatched F1 2 v := λ v ↦ by
    rw [h3_other 2 v (by decide), h3a_other 2 v (by decide), hF2_M2]
  obtain ⟨F4, h4_mono, h4_other, h4_only, h4_emp, h4_v01, h4_v23, h4_v01m, h4_v23m, _⟩ :=
    matchPairMin F3 2 V01 V23
      (disjL.mpr λ v hv1 hv2 ↦ by
        rcases mOr.mp (mFilt.mp hv1).1 with h0 | h1 <;>
        rcases mOr.mp (mFilt.mp hv2).1 with h2 | h3
        · exact disjL.mp (hA_disj 0 2 (by decide)) (hXA 0 h0) (hXA 2 h2)
        · exact disjL.mp (hA_disj 0 3 (by decide)) (hXA 0 h0) (hXA 3 h3)
        · exact disjL.mp (hA_disj 1 2 (by decide)) (hXA 1 h1) (hXA 2 h2)
        · exact disjL.mp (hA_disj 1 3 (by decide)) (hXA 1 h1) (hXA 3 h3))
      (λ u hu v hv ↦ by
        rcases mOr.mp (mFilt.mp hu).1 with h0 | h1 <;>
        rcases mOr.mp (mFilt.mp hv).1 with h2 | h3
        · exact hnot_H_A 0 u (hXA 0 h0) v ((hA₀ 2 v (hXA 2 h2)).2 0 (by decide))
        · exact hnot_H_A 0 u (hXA 0 h0) v ((hA₀ 3 v (hXA 3 h3)).2 0 (by decide))
        · exact hnot_H_A 1 u (hXA 1 h1) v ((hA₀ 2 v (hXA 2 h2)).2 1 (by decide))
        · exact hnot_H_A 1 u (hXA 1 h1) v ((hA₀ 3 v (hXA 3 h3)).2 1 (by decide)))
      (λ u hu ↦ by
        rcases mOr.mp (mFilt.mp hu).1 with h0 | h1
        · simpa [S] using (hA₀ 0 u (hXA 0 h0)).2 4 (by decide)
        · simpa [S] using (hA₀ 1 u (hXA 1 h1)).2 4 (by decide))
      (λ v hv ↦ by
        rcases mOr.mp (mFilt.mp hv).1 with h2 | h3
        · simpa [S] using (hA₀ 2 v (hXA 2 h2)).2 4 (by decide)
        · simpa [S] using (hA₀ 3 v (hXA 3 h3)).2 4 (by decide))
      (λ u hu c hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hu).2; omega)
      (λ v hv c hm ↦ by have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hv).2; omega)
  have hmono14 : ∀ c v, isMatched F1 c v → isMatched F4 c v := λ c v h ↦
    h4_mono c v (h3_mono c v (h3a_mono c v (h2_mono c v (h2a_mono c v h))))
  have hmono24 : ∀ c v, isMatched F2 c v → isMatched F4 c v := λ c v h ↦
    h4_mono c v (h3_mono c v (h3a_mono c v h))
  -- Helper: finish once all X 0..X 3 are covered in F' extending F4!
  have hfinish : ∀ F' : MatchFamily ℋ S,
      (∀ c v, isMatched F4 c v → isMatched F' c v) →
      (∀ i : Fin 5, ∀ v ∈ X i, 1 ≤ cov F' v) →
      ∃ F : MatchFamily ℋ S,
        ∀ v : Fin n, 3 ≤ (∑ E ∈ ℋ.filter (λ E ↦ v ∈ E), (E.card - 1)) + cov F v := by
    intro F' hmono' hcovX
    refine ⟨F', λ v ↦ ?_⟩
    rw [sum_deg_five B injB v]
    by_cases hvZ : v ∈ Z
    · have hcov3 : cov F' v = 3 := cov_eq_m_of_forall (λ c ↦ hmono' c v (hmono14 c v (hF1_Z v hvZ c)))
      omega
    · have hvVS : ∃ i : Fin 5, v ∈ B i := by
        by_contra hnone; push Not at hnone
        apply hvZ; refine mDiff.mpr ⟨inU v, ?_⟩
        simp only [mOr, not_or]
        exact ⟨⟨⟨⟨hnone 0, hnone 1⟩, hnone 2⟩, hnone 3⟩, hnone 4⟩
      have ⟨i, hvi⟩ := hvVS
      by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
      · have ⟨j, hji, hvj⟩ := htwo
        have := sum_deg_five_ge_two_blocks B hB3 v i j hji.symm hvi hvj; omega
      · push Not at htwo
        have h1 := sum_deg_five_ge_one_block B v i hvi
        by_cases h4 : 4 ≤ (B i).card
        · omega
        · have h3 : (B i).card = 3 := by have := hB3 i; omega
          have hvA : v ∈ A i := by
            fin_cases i
            · change v ∈ B 0 \ (B 2 ∪ B 3 ∪ B 4); simp only [mDiff, mOr, not_or]
              exact ⟨hvi, ⟨htwo 2 (by decide), htwo 3 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 1 \ (B 2 ∪ B 3 ∪ B 4); simp only [mDiff, mOr, not_or]
              exact ⟨hvi, ⟨htwo 2 (by decide), htwo 3 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 2 \ (B 0 ∪ B 1 ∪ B 4); simp only [mDiff, mOr, not_or]
              exact ⟨hvi, ⟨htwo 0 (by decide), htwo 1 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 3 \ (B 0 ∪ B 1 ∪ B 4); simp only [mDiff, mOr, not_or]
              exact ⟨hvi, ⟨htwo 0 (by decide), htwo 1 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3); simp only [mDiff, mOr, not_or]
              exact ⟨hvi, ⟨⟨⟨htwo 0 (by decide), htwo 1 (by decide)⟩, htwo 2 (by decide)⟩, htwo 3 (by decide)⟩⟩
          have hvX : v ∈ X i := by dsimp only [ X]; rw [if_pos h3]; exact hvA
          have := hcovX i v hvX; omega
  have hcMono : ∀ {F F' : MatchFamily ℋ S}, (∀ c v, isMatched F c v → isMatched F' c v) → ∀ v, cov F v ≤ cov F' v := by
    intro F F' hm v; unfold cov; apply monoC; intro c hc; simp only [mFilt, inU, true_and] at hc ⊢; exact hm c v hc
  -- Step 2f / 2g: inspect whether V01_rem or V23_rem is nonempty!
  let W01 : Finset (Fin n) := V01.filter (λ v ↦ cov F4 v = 0)
  let W23 : Finset (Fin n) := V23.filter (λ v ↦ cov F4 v = 0)
  have hc₄ : ∀ i : Fin 5, ∀ v ∈ X i, cov F4 v = 0 →
      ((i = 0 ∨ i = 1) → v ∈ W01) ∧ ((i = 2 ∨ i = 3) → v ∈ W23) := by
    intro i v hv hc0
    have hc3 : cov F3 v = 0 := by have := hcMono h4_mono v; omega
    constructor
    · rintro (rfl | rfl) <;> exact mFilt.mpr ⟨mFilt.mpr ⟨by simp [hv], hc3⟩, hc0⟩
    · rintro (rfl | rfl) <;> exact mFilt.mpr ⟨mFilt.mpr ⟨by simp [hv], hc3⟩, hc0⟩
  by_cases hW01 : W01.Nonempty
  · -- W23 = ∅! And W01 is wholly inside ONE of X 0 or X 1 (call it X i)!
    have hW23e : W23 = ∅ := h4_emp.resolve_left (nonempty_iff_ne_empty.mp hW01)
    have hex01 : ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ W01 ⊆ X i ∧ (B i).card = 3 := by
      have ⟨w, hw⟩ := hW01
      have hw3 : cov F3 w = 0 := (mFilt.mp (mFilt.mp hw).1).2
      have hw3a : cov F3a w = 0 := by have := hcMono h3_mono w; omega
      rcases mOr.mp (mFilt.mp (mFilt.mp hw).1).1 with h0 | h1
      · have hU1e : U1.filter (λ v ↦ cov F3 v = 0) = ∅ :=
          h3_emp.resolve_left (nonempty_iff_ne_empty.mp ⟨w, mFilt.mpr ⟨mFilt.mpr ⟨h0, hw3a⟩, hw3⟩⟩)
        have hB0_3 : (B 0).card = 3 := by dsimp only [ X] at h0; split_ifs at h0 with hc; exact hc; exact (outZero w h0).elim
        refine ⟨0, Or.inl rfl, λ x hx ↦ ?_, hB0_3⟩
        rcases mOr.mp (mFilt.mp (mFilt.mp hx).1).1 with hx0 | hx1
        · exact hx0
        · exfalso; have hx3 := (mFilt.mp (mFilt.mp hx).1).2
          have hx3a : cov F3a x = 0 := by have := hcMono h3_mono x; omega
          exact outZero x (hU1e ▸ mFilt.mpr ⟨mFilt.mpr ⟨hx1, hx3a⟩, hx3⟩)
      · have hU0e : U0.filter (λ v ↦ cov F3 v = 0) = ∅ :=
          h3_emp.resolve_right (nonempty_iff_ne_empty.mp ⟨w, mFilt.mpr ⟨mFilt.mpr ⟨h1, hw3a⟩, hw3⟩⟩)
        have hB1_3 : (B 1).card = 3 := by dsimp only [ X] at h1; split_ifs at h1 with hc; exact hc; exact (outZero w h1).elim
        refine ⟨1, Or.inr rfl, λ x hx ↦ ?_, hB1_3⟩
        rcases mOr.mp (mFilt.mp (mFilt.mp hx).1).1 with hx0 | hx1
        · exfalso; have hx3 := (mFilt.mp (mFilt.mp hx).1).2
          have hx3a : cov F3a x = 0 := by have := hcMono h3_mono x; omega
          exact outZero x (hU0e ▸ mFilt.mpr ⟨mFilt.mpr ⟨hx0, hx3a⟩, hx3⟩)
        · exact hx1
    have ⟨i, hi01, hWsub, hBi3⟩ := hex01
    let Q2 : Finset (Fin n) := (B 2 ∪ B 3) \ (B i ∪ B 4)
    have hW_A : W01.card + min V01.card V23.card ≤ (A i).card := by
      have hV01_sub : V01 ⊆ X i := λ x hx ↦ by
        rcases hi01 with rfl | rfl
        · rcases mOr.mp (mFilt.mp hx).1 with h0 | h1
          · exact h0
          · exfalso; have ⟨w, hw⟩ := hW01
            have hw0 : w ∈ X 0 := hWsub hw
            have hw3 : cov F3 w = 0 := (mFilt.mp (mFilt.mp hw).1).2
            have hw3a : cov F3a w = 0 := by have := hcMono h3_mono w; omega
            have hU1e : U1.filter (λ v ↦ cov F3 v = 0) = ∅ :=
              h3_emp.resolve_left (nonempty_iff_ne_empty.mp ⟨w, mFilt.mpr ⟨mFilt.mpr ⟨hw0, hw3a⟩, hw3⟩⟩)
            have hx3 := (mFilt.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcMono h3_mono x; omega
            exact outZero x (hU1e ▸ mFilt.mpr ⟨mFilt.mpr ⟨h1, hx3a⟩, hx3⟩)
        · rcases mOr.mp (mFilt.mp hx).1 with h0 | h1
          · exfalso; have ⟨w, hw⟩ := hW01
            have hw1 : w ∈ X 1 := hWsub hw
            have hw3 : cov F3 w = 0 := (mFilt.mp (mFilt.mp hw).1).2
            have hw3a : cov F3a w = 0 := by have := hcMono h3_mono w; omega
            have hU0e : U0.filter (λ v ↦ cov F3 v = 0) = ∅ :=
              h3_emp.resolve_right (nonempty_iff_ne_empty.mp ⟨w, mFilt.mpr ⟨mFilt.mpr ⟨hw1, hw3a⟩, hw3⟩⟩)
            have hx3 := (mFilt.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcMono h3_mono x; omega
            exact outZero x (hU0e ▸ mFilt.mpr ⟨mFilt.mpr ⟨h0, hx3a⟩, hx3⟩)
          · exact h1
      have hle : V01.card ≤ (A i).card := monoC (hV01_sub.trans (hXA i))
      change W01.card + min V01.card V23.card ≤ V01.card at h4_v01
      omega
    have hQ2_ge : (A i).card + 1 ≤ Q2.card := by
      have hid := two_disj_Q2_identity (B i) (B 2) (B 3) (B 4) h23 hBi3 (hB3 2) (hB3 3)
      have hs23 : (B 4 ∩ (B 2 ∪ B 3)).card ≤ 2 := by
        rw [interOr]; have := card_union_le (B 4 ∩ B 2) (B 4 ∩ B 3)
        have := lin 4 2 (by decide); have := lin 4 3 (by decide); omega
      have hAeq : A i = B i \ (B 2 ∪ B 3 ∪ B 4) := by rcases hi01 with rfl | rfl <;> rfl
      rw [hAeq]; dsimp only [Q2]; omega
    have hF1_M2_le1 : (Q2.filter (λ v ↦ isMatched F1 2 v)).card ≤ 1 := by
      apply hF1_M2_01 i hi01
      have ⟨w, hw⟩ := hW01
      have hw1 : cov F1 w = 0 := by have := hcMono hmono14 w; have := (mFilt.mp hw).2; omega
      exact ⟨w, mFilt.mpr ⟨hWsub hw, hw1⟩⟩
    have hQ2_m4 : (Q2.filter (λ v ↦ isMatched F4 2 v)).card ≤ 1 + min V01.card V23.card := by
      have hsub : Q2.filter (λ v ↦ isMatched F4 2 v) ⊆
          (Q2.filter (λ v ↦ isMatched F1 2 v)) ∪ (V23.filter (λ v ↦ isMatched F4 2 v)) := by
        intro v hv; have ⟨hvQ, hm4⟩ := mFilt.mp hv
        rcases h4_only v hm4 with h3 | hV01 | hV23
        · exact inL _ (mFilt.mpr ⟨hvQ, (hF3_M2 v).mp h3⟩)
        · exfalso; rcases mOr.mp (mFilt.mp hV01).1 with h0 | h1
          · rcases mOr.mp (mDiff.mp hvQ).1 with h2 | h3
            · exact (hA₀ 0 v (hXA 0 h0)).2 2 (by decide) h2
            · exact (hA₀ 0 v (hXA 0 h0)).2 3 (by decide) h3
          · rcases mOr.mp (mDiff.mp hvQ).1 with h2 | h3
            · exact (hA₀ 1 v (hXA 1 h1)).2 2 (by decide) h2
            · exact (hA₀ 1 v (hXA 1 h1)).2 3 (by decide) h3
        · exact inR _ (mFilt.mpr ⟨hV23, hm4⟩)
      have hc := (monoC hsub).trans (card_union_le _ _)
      rw [h4_v23m] at hc; omega
    have hQ2_free : W01.card ≤ (Q2.filter (λ v ↦ ¬ isMatched F4 2 v)).card := by
      have h1 := filterC (s := Q2) (p := λ v ↦ isMatched F4 2 v)
      omega
    obtain ⟨F5, h5_mono, h5_cov, _, _, _, _⟩ :=
      matchInto F4 2 W01 Q2
        (disjL.mpr λ u hu hv ↦ (mDiff.mp hv).2 (inL _ (hA₀ i u (hXA i (hWsub hu))).1))
        (λ u hu v hv ↦ hnot_H_A i u (hXA i (hWsub hu)) v λ hi' ↦ (mDiff.mp hv).2 (inL _ hi'))
        (λ u hu ↦ by simpa [S] using (hA₀ i u (hXA i (hWsub hu))).2 4 (by rcases hi01 with rfl | rfl <;> decide))
        (λ v hv ↦ by simpa [S] using λ h4 ↦ (mDiff.mp hv).2 (inR _ h4))
        (λ u hu hm ↦ by have := cov_ge_of_isMatched_one 2 hm; have := (mFilt.mp hu).2; omega)
        (λ u hu v _ c' he ↦ by have := cov_ge_of_isMatched_one c' ⟨{u, v}, he, mem_insert_self u {v}⟩; have := (mFilt.mp hu).2; omega)
        hQ2_free
    refine hfinish F5 h5_mono λ k v hv ↦ ?_
    by_cases hc4 : cov F4 v = 0
    · fin_cases k
      · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hc₄ 0 v hv hc4).1 (Or.inl rfl)))
      · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hc₄ 1 v hv hc4).1 (Or.inr rfl)))
      · exact (outZero v (hW23e ▸ (hc₄ 2 v hv hc4).2 (Or.inl rfl))).elim
      · exact (outZero v (hW23e ▸ (hc₄ 3 v hv hc4).2 (Or.inr rfl))).elim
      · have := hF2_X4 v hv; have := hcMono hmono24 v; omega
    · have := hcMono h5_mono v; omega
  · have hW01e : W01 = ∅ := noPt.mp hW01
    by_cases hW23 : W23.Nonempty
    · -- W23 is wholly inside ONE of X 2 or X 3 (call it X i, partner j = 5 - i)!
      have hex23 : ∃ i j : Fin 5, ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧ W23 ⊆ X i ∧ (B i).card = 3 ∧
          W23.card + min U2.card U3.card + min V01.card V23.card ≤ (A i).card := by
        have ⟨w, hw⟩ := hW23
        have hw3 : cov F3 w = 0 := (mFilt.mp (mFilt.mp hw).1).2
        have hw3a : cov F3a w = 0 := by have := hcMono h3_mono w; omega
        have hw2 : cov F2 w = 0 := by have := hcMono h3a_mono w; omega
        rcases mOr.mp (mFilt.mp (mFilt.mp hw).1).1 with h2 | h3
        · have hU3e : U3.filter (λ v ↦ cov F3a v = 0) = ∅ :=
            h3a_emp.resolve_left (nonempty_iff_ne_empty.mp ⟨w, mFilt.mpr ⟨mFilt.mpr ⟨h2, hw2⟩, hw3a⟩⟩)
          have hB2_3 : (B 2).card = 3 := by dsimp only [ X] at h2; split_ifs at h2 with hc; exact hc; exact (outZero w h2).elim
          have hV23_sub : V23 ⊆ U2.filter (λ v ↦ cov F3a v = 0) := λ x hx ↦ by
            have hx3 := (mFilt.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcMono h3_mono x; omega
            have hx2 : cov F2 x = 0 := by have := hcMono h3a_mono x; omega
            rcases mOr.mp (mFilt.mp hx).1 with h2' | h3'
            · exact mFilt.mpr ⟨mFilt.mpr ⟨h2', hx2⟩, hx3a⟩
            · exact (outZero x (hU3e ▸ mFilt.mpr ⟨mFilt.mpr ⟨h3', hx2⟩, hx3a⟩)).elim
          have hle1 : V23.card ≤ (U2.filter (λ v ↦ cov F3a v = 0)).card := monoC hV23_sub
          have hle2 : U2.card ≤ (A 2).card := monoC ((filter_subset _ _).trans (hXA 2))
          change W23.card + min V01.card V23.card ≤ V23.card at h4_v23
          exact ⟨2, 3, Or.inl ⟨rfl, rfl⟩, (filter_subset _ _).trans (hV23_sub.trans ((filter_subset _ _).trans (filter_subset _ _))), hB2_3, by omega⟩
        · have hU2e : U2.filter (λ v ↦ cov F3a v = 0) = ∅ :=
            h3a_emp.resolve_right (nonempty_iff_ne_empty.mp ⟨w, mFilt.mpr ⟨mFilt.mpr ⟨h3, hw2⟩, hw3a⟩⟩)
          have hB3_3 : (B 3).card = 3 := by dsimp only [ X] at h3; split_ifs at h3 with hc; exact hc; exact (outZero w h3).elim
          have hV23_sub : V23 ⊆ U3.filter (λ v ↦ cov F3a v = 0) := λ x hx ↦ by
            have hx3 := (mFilt.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcMono h3_mono x; omega
            have hx2 : cov F2 x = 0 := by have := hcMono h3a_mono x; omega
            rcases mOr.mp (mFilt.mp hx).1 with h2' | h3'
            · exact (outZero x (hU2e ▸ mFilt.mpr ⟨mFilt.mpr ⟨h2', hx2⟩, hx3a⟩)).elim
            · exact mFilt.mpr ⟨mFilt.mpr ⟨h3', hx2⟩, hx3a⟩
          have hle1 : V23.card ≤ (U3.filter (λ v ↦ cov F3a v = 0)).card := monoC hV23_sub
          have hle2 : U3.card ≤ (A 3).card := monoC ((filter_subset _ _).trans (hXA 3))
          change W23.card + min V01.card V23.card ≤ V23.card at h4_v23
          exact ⟨3, 2, Or.inr ⟨rfl, rfl⟩, (filter_subset _ _).trans (hV23_sub.trans ((filter_subset _ _).trans (filter_subset _ _))), hB3_3, by omega⟩
      have ⟨i, j, hij, hWsub, hBi3, hW_A⟩ := hex23
      let Q2 : Finset (Fin n) := (B 0 ∪ B 1) \ (B i ∪ B 4)
      have hQ2_id : (A i).card + 3 ≤ Q2.card + (B 4 ∩ (B 0 ∪ B 1)).card := by
        have hid := two_disj_Q2_identity (B i) (B 0) (B 1) (B 4) h01 hBi3 (hB3 0) (hB3 1)
        have hAeq : A i = B i \ (B 0 ∪ B 1 ∪ B 4) := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        rw [hAeq]; exact hid
      have hs01_le2 : (B 4 ∩ (B 0 ∪ B 1)).card ≤ 2 := by
        rw [interOr]; have := card_union_le (B 4 ∩ B 0) (B 4 ∩ B 1)
        have := lin 4 0 (by decide); have := lin 4 1 (by decide); omega
      have hQ2_m4_sub : Q2.filter (λ v ↦ isMatched F4 2 v) ⊆
          (Q2.filter (λ v ↦ isMatched F1 2 v)) ∪ (V01.filter (λ v ↦ isMatched F4 2 v)) := by
        intro v hv; have ⟨hvQ, hm4⟩ := mFilt.mp hv
        rcases h4_only v hm4 with h3 | hV01 | hV23
        · exact inL _ (mFilt.mpr ⟨hvQ, (hF3_M2 v).mp h3⟩)
        · exact inR _ (mFilt.mpr ⟨hV01, hm4⟩)
        · exfalso; rcases mOr.mp (mFilt.mp hV23).1 with h2 | h3
          · rcases mOr.mp (mDiff.mp hvQ).1 with h0 | h1
            · exact (hA₀ 2 v (hXA 2 h2)).2 0 (by decide) h0
            · exact (hA₀ 2 v (hXA 2 h2)).2 1 (by decide) h1
          · rcases mOr.mp (mDiff.mp hvQ).1 with h0 | h1
            · exact (hA₀ 3 v (hXA 3 h3)).2 0 (by decide) h0
            · exact (hA₀ 3 v (hXA 3 h3)).2 1 (by decide) h1
      have hV01m_le : (V01.filter (λ v ↦ isMatched F4 2 v)).card ≤ min V01.card V23.card := le_of_eq h4_v01m
      have hQ2_m4_le : (Q2.filter (λ v ↦ isMatched F4 2 v)).card ≤
          (Q2.filter (λ v ↦ isMatched F1 2 v)).card + min V01.card V23.card := by
        have := (monoC hQ2_m4_sub).trans (card_union_le _ _); omega
      have hQ2_split := filterC (s := Q2) (p := λ v ↦ isMatched F4 2 v)
      by_cases hfit : W23.card ≤ (Q2.filter (λ v ↦ ¬ isMatched F4 2 v)).card
      · obtain ⟨F5, h5_mono, h5_cov, _, _, _, _⟩ :=
          matchInto F4 2 W23 Q2
            (disjL.mpr λ u hu hv ↦ (mDiff.mp hv).2 (inL _ (hA₀ i u (hXA i (hWsub hu))).1))
            (λ u hu v hv ↦ hnot_H_A i u (hXA i (hWsub hu)) v λ hi' ↦ (mDiff.mp hv).2 (inL _ hi'))
            (λ u hu ↦ by simpa [S] using (hA₀ i u (hXA i (hWsub hu))).2 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
            (λ v hv ↦ by simpa [S] using λ h4 ↦ (mDiff.mp hv).2 (inR _ h4))
            (λ u hu hm ↦ by have := cov_ge_of_isMatched_one 2 hm; have := (mFilt.mp hu).2; omega)
            (λ u hu v _ c' he ↦ by have := cov_ge_of_isMatched_one c' ⟨{u, v}, he, mem_insert_self u {v}⟩; have := (mFilt.mp hu).2; omega)
            hfit
        refine hfinish F5 h5_mono λ k v hv ↦ ?_
        by_cases hc4 : cov F4 v = 0
        · fin_cases k
          · exact (outZero v (hW01e ▸ (hc₄ 0 v hv hc4).1 (Or.inl rfl))).elim
          · exact (outZero v (hW01e ▸ (hc₄ 1 v hv hc4).1 (Or.inr rfl))).elim
          · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hc₄ 2 v hv hc4).2 (Or.inl rfl)))
          · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hc₄ 3 v hv hc4).2 (Or.inr rfl)))
          · have := hF2_X4 v hv; have := hcMono hmono24 v; omega
        · have := hcMono h5_mono v; omega
      · -- Q2 is short by 1! Forces z = 2 branch, k23 = 0, s01 = 2, U4 = ∅, M 0 untouched on V_S!
        have hne_i : ((X i).filter (λ v ↦ cov F1 v = 0)).Nonempty := by
          have ⟨w, hw⟩ := hW23
          have hw1 : cov F1 w = 0 := by have := hcMono hmono14 w; have := (mFilt.mp hw).2; omega
          exact ⟨w, mFilt.mpr ⟨hWsub hw, hw1⟩⟩
        have hi23 : i = 2 ∨ i = 3 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
        have hbr := hF1_M2_23 i hi23 hne_i
        change (Q2.filter (λ v ↦ isMatched F1 2 v)).card ≤ 1 ∨
            ((Q2.filter (λ v ↦ isMatched F1 2 v)).card ≤ 2 ∧
             (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧ ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x)) at hbr
        have hright : (Q2.filter (λ v ↦ isMatched F1 2 v)).card ≤ 2 ∧
            (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧ ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x) :=
          hbr.resolve_left (λ hle1 ↦ hfit (by omega))
        have ⟨hF1_le2, hM0_no, hX4_le2⟩ := hright
        have hk23_zero : min U2.card U3.card = 0 := by omega
        have hs01_eq2 : (B 4 ∩ (B 0 ∪ B 1)).card = 2 := by omega
        have hQ2_m1 : W23.card - 1 ≤ (Q2.filter (λ v ↦ ¬ isMatched F4 2 v)).card := by omega
        have hX4_card_le1 : (X 4).card ≤ 1 := by
          dsimp only [ X]; split_ifs with h43
          · have h1 := partC (B 4) (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
            have hsub : B 4 ∩ (B 0 ∪ B 1) ⊆ B 4 ∩ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) :=
              inter_subset_inter_left (subL.trans subL)
            have hle := monoC hsub
            change (B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card ≤ 1; omega
          · simp
        have hU4_emp : U4 = ∅ := filter_eq_empty_iff.mpr λ x hx h0 ↦ by
          have := hX4_le2 (by omega) x hx; omega
        have hF4_M0_no : ∀ v, v ∉ Z → ¬ isMatched F4 0 v := λ v hvZ hm ↦ by
          rw [h4_other 0 v (by decide), h3_other 0 v (by decide), h3a_zero hk23_zero, hF2_M0_of_U4emp hU4_emp] at hm
          exact hM0_no v hvZ hm
        -- Pick u0 ∈ W23 and v0 ∈ B j \ (B 0 u B 1), add {u0, v0} in M 0, then match W23.erase u0 into Q2 in M 2!
        have ⟨u0, hu0⟩ := hW23
        have hBj_m01 : 1 ≤ (B j \ (B 0 ∪ B 1)).card := by
          have := card_sdiff_union_ge (B j) (B 0) (B 1); have := hB3 j
          have := lin j 0 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          have := lin j 1 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide); omega
        have ⟨v0, hv0⟩ := posC.mp (by omega : 0 < (B j \ (B 0 ∪ B 1)).card)
        have hv0_j := (mDiff.mp hv0).1; have hv0_01 := (mDiff.mp hv0).2
        have hu0_A := hXA i (hWsub hu0)
        have hv0_notBi : v0 ∉ B i := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact disjR.mp h23 hv0_j
          · exact disjL.mp h23 hv0_j
        have hv0_notZ : v0 ∉ Z := λ hZ ↦ hZB v0 hZ j hv0_j
        have hu0_free4 : ∀ c : Fin 3, ¬ isMatched F4 c u0 := λ c hm ↦ by
          have := cov_ge_of_isMatched_one c hm; have := (mFilt.mp hu0).2; omega
        let F4b := addEdge F4 0 u0 v0
          (λ h ↦ hv0_notBi (h ▸ (hA₀ i u0 hu0_A).1))
          (hnot_H_A i u0 hu0_A v0 hv0_notBi)
          (by have h := hA₀ i u0 hu0_A
              simp [S, h.2 0 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide),
                       h.2 1 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)])
          (by simpa [S] using hv0_01)
          (hu0_free4 0) (hF4_M0_no v0 hv0_notZ)
          (λ c' he ↦ hu0_free4 c' ⟨_, he, by simp⟩)
        have hF4b_M2 : ∀ v, isMatched F4b 2 v ↔ isMatched F4 2 v := λ v ↦ by
          rw [isMatched_addEdge_iff]; simp
        have hQ2_free' : (W23.erase u0).card ≤ (Q2.filter (λ v ↦ ¬ isMatched F4b 2 v)).card := by
          have heq : Q2.filter (λ v ↦ ¬ isMatched F4b 2 v) = Q2.filter (λ v ↦ ¬ isMatched F4 2 v) := by
            ext v; simp only [mFilt, hF4b_M2]
          rw [heq, card_erase_of_mem hu0]; exact hQ2_m1
        obtain ⟨F5, h5_mono, h5_cov, _, _, _, _⟩ :=
          matchInto F4b 2 (W23.erase u0) Q2
            (disjL.mpr λ u hu hv ↦ (mDiff.mp hv).2 (inL _ (hA₀ i u (hXA i (hWsub (ofErase hu)))).1))
            (λ u hu v hv ↦ hnot_H_A i u (hXA i (hWsub (ofErase hu))) v λ hi' ↦ (mDiff.mp hv).2 (inL _ hi'))
            (λ u hu ↦ by simpa [S] using (hA₀ i u (hXA i (hWsub (ofErase hu)))).2 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
            (λ v hv ↦ by simpa [S] using λ h4 ↦ (mDiff.mp hv).2 (inR _ h4))
            (λ u hu hm ↦ by
              rw [hF4b_M2] at hm
              have := cov_ge_of_isMatched_one 2 hm; have := (mFilt.mp (ofErase hu)).2; omega)
            (λ u hu _ _ c' he ↦ by
              have hu_free4 : ∀ c'', ¬ isMatched F4 c'' u := λ c'' hm ↦ by
                have := cov_ge_of_isMatched_one c'' hm; have := (mFilt.mp (ofErase hu)).2; omega
              have hne_u0 : u ≠ u0 := (mErase.mp hu).1
              have hne_v0 : u ≠ v0 := λ h ↦ hv0_notBi (h ▸ (hA₀ i u (hXA i (hWsub (ofErase hu)))).1)
              have hm4b : isMatched F4b c' u := ⟨_, he, by simp⟩
              rw [isMatched_addEdge_iff] at hm4b
              rcases hm4b with hm4 | ⟨_, h1 | h2⟩
              · exact hu_free4 c' hm4
              · exact hne_u0 h1
              · exact hne_v0 h2)
            hQ2_free'
        refine hfinish F5 (λ c v h ↦ h5_mono c v ((isMatched_addEdge_iff ..).mpr (Or.inl h))) λ k v hv ↦ ?_
        by_cases hc4 : cov F4 v = 0
        · fin_cases k
          · exact (outZero v (hW01e ▸ (hc₄ 0 v hv hc4).1 (Or.inl rfl))).elim
          · exact (outZero v (hW01e ▸ (hc₄ 1 v hv hc4).1 (Or.inr rfl))).elim
          · have hvW := (hc₄ 2 v hv hc4).2 (Or.inl rfl)
            by_cases hvu : v = u0
            · subst hvu; exact cov_ge_of_isMatched_one 0 (h5_mono 0 v ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)))
            · exact cov_ge_of_isMatched_one 2 (h5_cov v (mErase.mpr ⟨hvu, hvW⟩))
          · have hvW := (hc₄ 3 v hv hc4).2 (Or.inr rfl)
            by_cases hvu : v = u0
            · subst hvu; exact cov_ge_of_isMatched_one 0 (h5_mono 0 v ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)))
            · exact cov_ge_of_isMatched_one 2 (h5_cov v (mErase.mpr ⟨hvu, hvW⟩))
          · have := hF2_X4 v hv; have := hcMono hmono24 v; omega
        · have := hcMono (λ c x h ↦ h5_mono c x ((isMatched_addEdge_iff ..).mpr (Or.inl h))) v; omega
    · -- Both W01 = ∅ and W23 = ∅: F4 already covers everything!
      have hW23e : W23 = ∅ := noPt.mp hW23
      refine hfinish F4 (λ _ _ h ↦ h) λ k v hv ↦ ?_
      by_cases hc4 : cov F4 v = 0
      · fin_cases k
        · exact (outZero v (hW01e ▸ (hc₄ 0 v hv hc4).1 (Or.inl rfl))).elim
        · exact (outZero v (hW01e ▸ (hc₄ 1 v hv hc4).1 (Or.inr rfl))).elim
        · exact (outZero v (hW23e ▸ (hc₄ 2 v hv hc4).2 (Or.inl rfl))).elim
        · exact (outZero v (hW23e ▸ (hc₄ 3 v hv hc4).2 (Or.inr rfl))).elim
        · have := hF2_X4 v hv; have := hcMono hmono24 v; omega
      · omega

end TwoDisjointM3

section MainDispatch

private lemma color_of_perm_blocks {n m : ℕ} (hm : m ≤ n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (B : Fin 5 → Finset (Fin n)) (hHimg : (Ω : Finset (Fin 5)).image B = L.filter (λ a ↦ 3 ≤ a.card))
    (e : Equiv.Perm (Fin 5)) (col : Fin 5 → Fin m) (S : Fin m → Finset (Fin n))
    (hcol_disj : ∀ i j : Fin 5, i ≠ j → col i = col j → Disjoint (B (e i)) (B (e j)))
    (hS : ∀ i : Fin 5, B (e i) ⊆ S (col i))
    (F : MatchFamily ((Ω : Finset (Fin 5)).image (B ∘ e)) S)
    (hFcov : ∀ v : Fin n, m ≤ (∑ X ∈ ((Ω : Finset (Fin 5)).image (B ∘ e)).filter (λ X ↦ v ∈ X), (X.card - 1)) + cov F v) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
  let ℋ := L.filter (λ a ↦ 3 ≤ a.card)
  let B' : Fin 5 → Finset (Fin n) := B ∘ e
  have hB'img : (Ω : Finset (Fin 5)).image B' = ℋ := by
    dsimp only [ℋ]; rw [← hHimg]; ext X; simp only [mImg, inU, true_and, B', Function.comp_apply]
    exact ⟨λ ⟨a, ha⟩ ↦ ⟨e a, ha⟩, λ ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩⟩
  let idxOf (A : Finset (Fin n)) : Fin 5 :=
    if h : A ∈ ℋ then (mImg.mp (hB'img.symm ▸ h)).choose else 0
  have hidx_spec : ∀ A ∈ ℋ, B' (idxOf A) = A := λ A hA ↦ by
    dsimp only [idxOf]; rw [dif_pos hA]
    exact (mImg.mp (hB'img.symm ▸ hA)).choose_spec.2
  let colL : Finset (Fin n) → Fin m := λ A ↦ col (idxOf A)
  have hcolL : ∀ A ∈ ℋ, ∀ C ∈ ℋ, A ≠ C → (A ∩ C).Nonempty → colL A ≠ colL C := by
    intro A hA C hC hne hne_inter hceq
    have hidx_ne : idxOf A ≠ idxOf C := λ h ↦ hne (by rw [← hidx_spec A hA, ← hidx_spec C hC, h])
    have hd := hcol_disj (idxOf A) (idxOf C) hidx_ne hceq
    have ⟨v, hv⟩ := hne_inter
    rw [← hidx_spec A hA, ← hidx_spec C hC] at hv
    exact disjL.mp hd (mBoth.mp hv).1 (mBoth.mp hv).2
  have hSL : ∀ A ∈ ℋ, A ⊆ S (colL A) := λ A hA ↦ by
    have h := hS (idxOf A); change B' (idxOf A) ⊆ S (colL A) at h; rwa [hidx_spec A hA] at h
  let F' : MatchFamily ℋ S :=
    { M := F.M
      card_two := F.card_two
      not_sub := λ c e' he X hX ↦ F.not_sub c e' he X (hB'img ▸ hX)
      avoids := F.avoids
      is_match := F.is_match
      edge_disj := F.edge_disj }
  exact color_of_matchFamily hm L hsize hlin colL hcolL S hSL F' (λ v ↦ by
    have h := hFcov v
    have hsum : (∑ X ∈ ((Ω : Finset (Fin 5)).image (B ∘ e)).filter (λ X ↦ v ∈ X), (X.card - 1)) =
        ∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (X.card - 1) := by rw [hB'img]
    rw [hsum] at h; exact h)

private lemma perm_from_four (i j k l : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j ∧ e 2 = k ∧ e 3 = l := by
  have hcard : ((Ω : Finset (Fin 5)) \ {i, j, k, l}).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        insC (by simp [hij, hik, hil]),
        insC (by simp [hjk, hjl]), card_pair hkl]
  have ⟨r, hreq⟩ := card_eq_one.mp hcard
  have hr := mDiff.mp (hreq ▸ mem_singleton_self r)
  simp only [mIns, mOne, not_or] at hr
  let f : Fin 5 → Fin 5 := ![i, j, k, l, r]
  have hfinj : Inj f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact absurd hab hij | exact absurd hab hij.symm
            | exact absurd hab hik | exact absurd hab hik.symm
            | exact absurd hab hil | exact absurd hab hil.symm
            | exact absurd hab hjk | exact absurd hab hjk.symm
            | exact absurd hab hjl | exact absurd hab hjl.symm
            | exact absurd hab hkl | exact absurd hab hkl.symm
            | exact absurd hab (Ne.symm hr.2.1) | exact absurd hab hr.2.1
            | exact absurd hab (Ne.symm hr.2.2.1) | exact absurd hab hr.2.2.1
            | exact absurd hab (Ne.symm hr.2.2.2.1) | exact absurd hab hr.2.2.2.1
            | exact absurd hab (Ne.symm hr.2.2.2.2) | exact absurd hab hr.2.2.2.2
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), rfl, rfl, rfl, rfl⟩

private lemma perm_from_three (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  have hcard : ((Ω : Finset (Fin 5)) \ {i, j, k}).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        insC (by simp [hij, hik]), card_pair hjk]
  have ⟨r, s, hrs, hreq⟩ := card_eq_two.mp hcard
  have hr := mDiff.mp (hreq ▸ mem_insert_self r {s})
  simp only [mIns, mOne, not_or] at hr
  have ⟨e, h0, h1, h2, _⟩ := perm_from_four i j k r hij hik (Ne.symm hr.2.1) hjk (Ne.symm hr.2.2.1) (Ne.symm hr.2.2.2)
  exact ⟨e, h0, h1, h2⟩

private lemma perm_from_two (i j : Fin 5) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j := by
  have hcard : ((Ω : Finset (Fin 5)) \ {i, j}).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
  have ⟨k, hk⟩ := posC.mp (by omega : 0 < ((Ω : Finset (Fin 5)) \ {i, j}).card)
  have hk' := mDiff.mp hk; simp only [mIns, mOne, not_or] at hk'
  have ⟨e, h0, h1, _⟩ := perm_from_three i j k hij (Ne.symm hk'.2.1) (Ne.symm hk'.2.2)
  exact ⟨e, h0, h1⟩

lemma solve_five_large_blocks {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcard5 : (L.filter (λ a ↦ 3 ≤ a.card)).card = 5) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
  let ℋ := L.filter (λ a ↦ 3 ≤ a.card)
  obtain ⟨B0, B1, B2, B3, B4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hHeq⟩ :=
    exists_five_of_card_eq_five hcard5
  let B : Fin 5 → Finset (Fin n) := ![B0, B1, B2, B3, B4]
  have injB : Inj B := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [B] at hij <;>
      first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim
            | exact (h02 hij).elim | exact (h02 hij.symm).elim
            | exact (h03 hij).elim | exact (h03 hij.symm).elim
            | exact (h04 hij).elim | exact (h04 hij.symm).elim
            | exact (h12 hij).elim | exact (h12 hij.symm).elim
            | exact (h13 hij).elim | exact (h13 hij.symm).elim
            | exact (h14 hij).elim | exact (h14 hij.symm).elim
            | exact (h23 hij).elim | exact (h23 hij.symm).elim
            | exact (h24 hij).elim | exact (h24 hij.symm).elim
            | exact (h34 hij).elim | exact (h34 hij.symm).elim
  have hHimg : (Ω : Finset (Fin 5)).image B = ℋ := by
    dsimp only [ℋ]; rw [hHeq]; ext X
    simp only [mImg, inU, true_and, mIns, mOne]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [B]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have hBmem : ∀ i : Fin 5, B i ∈ ℋ := λ i ↦ hHimg ▸ imgMem B (inU i)
  have hBL : ∀ i : Fin 5, B i ∈ L := λ i ↦ (mFilt.mp (hBmem i)).1
  have hB3 : ∀ i : Fin 5, 3 ≤ (B i).card := λ i ↦ (mFilt.mp (hBmem i)).2
  have lin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1 := λ i j hij ↦
    hlin (B i) (hBL i) (B j) (hBL j) (λ h ↦ hij (injB h))
  have hn5 : 5 ≤ n := by
    have h1 := card_sdiff_pair_ge (hB3 1) (lin 1 0 (by decide))
    have h2 : (B 0 ∪ B 1).card = (B 0).card + (B 1 \ B 0).card := by
      rw [← union_sdiff_self_eq_union, unionC disjoint_sdiff]
    have h3 : (B 0 ∪ B 1).card ≤ n := by
      calc (B 0 ∪ B 1).card ≤ (Ω : Finset (Fin n)).card := monoC (subset_univ _)
        _ = n := by rw [card_univ, Fintype.card_fin]
    have := hB3 0; omega
  -- Case 1: Two vertex-disjoint non-edges!
  by_cases h2disj : ∃ i j k l : Fin 5,
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ Disjoint (B i) (B j) ∧ Disjoint (B k) (B l)
  · have ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, hBij, hBkl⟩ := h2disj
    have ⟨e, he0, he1, he2, he3⟩ := perm_from_four i j k l hij hik hil hjk hjl hkl
    have hd01 : Disjoint (B (e 0)) (B (e 1)) := by rw [he0, he1]; exact hBij
    have hd23 : Disjoint (B (e 2)) (B (e 3)) := by rw [he2, he3]; exact hBkl
    have ⟨F, hFcov⟩ := solve_two_disjoint_m3 (B ∘ e) (injB.comp e.injective) (λ a ↦ hB3 (e a))
      (λ a b hab ↦ lin (e a) (e b) (e.injective.ne hab)) hd01 hd23
    exact color_of_perm_blocks (by omega : 3 ≤ n) L hsize hlin B hHimg e ![0, 0, 1, 1, 2]
      ![B (e 0) ∪ B (e 1), B (e 2) ∪ B (e 3), B (e 4)]
      (λ a b hab hcol ↦ by
        fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;>
          first | exact hd01 | exact hd01.symm | exact hd23 | exact hd23.symm)
      (λ a ↦ by fin_cases a <;> simp [subL, subR]) F hFcov
  · -- Case 2: Three pairwise disjoint blocks (and no 2-matching of non-edges outside -> K_{2,3}+e)!
    by_cases h3disj : ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        Disjoint (B i) (B j) ∧ Disjoint (B i) (B k) ∧ Disjoint (B j) (B k)
    · have ⟨i, j, k, hij, hik, hjk, hBij, hBik, hBjk⟩ := h3disj
      have ⟨e, he0, he1, he2⟩ := perm_from_three i j k hij hik hjk
      let B' := B ∘ e
      have hd01 : Disjoint (B' 0) (B' 1) := by dsimp [B']; rw [he0, he1]; exact hBij
      have hd02 : Disjoint (B' 0) (B' 2) := by dsimp [B']; rw [he0, he2]; exact hBik
      have hd12 : Disjoint (B' 1) (B' 2) := by dsimp [B']; rw [he1, he2]; exact hBjk
      have hne_cross : ∀ a b : Fin 5, a ≠ b → (a = 3 ∨ a = 4 ∨ b = 3 ∨ b = 4) → (B' a ∩ B' b).Nonempty := by
        intro a b hab hor
        by_contra hnot
        have hd : Disjoint (B' a) (B' b) := disjEmpty.mpr (noPt.mp hnot)
        -- Find a pair among {0, 1, 2} disjoint from {a, b}!
        have hex : ∃ u v : Fin 5, u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ Disjoint (B' u) (B' v) := by
          fin_cases a <;> fin_cases b <;> simp at hab hor ⊢
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
        have ⟨u, v, huv, hua, hub, hva, hvb, hduv⟩ := hex
        exact h2disj ⟨e a, e b, e u, e v, e.injective.ne hab, e.injective.ne hua.symm, e.injective.ne hva.symm,
          e.injective.ne hub.symm, e.injective.ne hvb.symm, e.injective.ne huv, hd, hduv⟩
      have ⟨p34, hp34⟩ := hne_cross 3 4 (by decide) (Or.inl rfl)
      have ⟨hp34_3, hp34_4⟩ := mBoth.mp hp34
      by_cases hp2 : p34 ∈ B' 2
      · have ⟨F, hFcov⟩ := solve_K23e_subB B' (injB.comp e.injective) (λ a ↦ hB3 (e a))
          (λ a b hab ↦ lin (e a) (e b) (e.injective.ne hab)) hd01 hd02 hd12
          p34 hp2 hp34_3 hp34_4
          (hne_cross 0 3 (by decide) (by decide)) (hne_cross 0 4 (by decide) (by decide))
          (hne_cross 1 3 (by decide) (by decide)) (hne_cross 1 4 (by decide) (by decide))
        exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e ![0, 0, 1, 2, 3]
          ![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)]
          (λ a b hab hcol ↦ by fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;> first | exact hd01 | exact hd01.symm)
          (λ a ↦ by fin_cases a <;> simp [subL, subR]) F hFcov
      · by_cases hp1 : p34 ∈ B' 1
        · let e' : Equiv.Perm (Fin 5) := (flipAt 1 2).trans e
          have he'0 : e' 0 = e 0 := by change e (flipAt (1 : Fin 5) 2 0) = e 0; rw [show flipAt (1 : Fin 5) 2 0 = 0 by decide]
          have he'1 : e' 1 = e 2 := by change e (flipAt (1 : Fin 5) 2 1) = e 2; rw [show flipAt (1 : Fin 5) 2 1 = 2 by decide]
          have he'2 : e' 2 = e 1 := by change e (flipAt (1 : Fin 5) 2 2) = e 1; rw [show flipAt (1 : Fin 5) 2 2 = 1 by decide]
          have he'3 : e' 3 = e 3 := by change e (flipAt (1 : Fin 5) 2 3) = e 3; rw [show flipAt (1 : Fin 5) 2 3 = 3 by decide]
          have he'4 : e' 4 = e 4 := by change e (flipAt (1 : Fin 5) 2 4) = e 4; rw [show flipAt (1 : Fin 5) 2 4 = 4 by decide]
          have ⟨F, hFcov⟩ := solve_K23e_subB (B ∘ e') (injB.comp e'.injective) (λ a ↦ hB3 (e' a))
            (λ a b hab ↦ lin (e' a) (e' b) (e'.injective.ne hab))
            (by dsimp; rw [he'0, he'1]; exact hd02) (by dsimp; rw [he'0, he'2]; exact hd01) (by dsimp; rw [he'1, he'2]; exact hd12.symm)
            p34 (by dsimp; rw [he'2]; exact hp1) (by dsimp; rw [he'3]; exact hp34_3) (by dsimp; rw [he'4]; exact hp34_4)
            (by dsimp; rw [he'0, he'3]; exact hne_cross 0 3 (by decide) (by decide))
            (by dsimp; rw [he'0, he'4]; exact hne_cross 0 4 (by decide) (by decide))
            (by dsimp; rw [he'1, he'3]; exact hne_cross 2 3 (by decide) (by decide))
            (by dsimp; rw [he'1, he'4]; exact hne_cross 2 4 (by decide) (by decide))
          exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e' ![0, 0, 1, 2, 3]
            ![B (e' 0) ∪ B (e' 1), B (e' 2), B (e' 3), B (e' 4)]
            (λ a b hab hcol ↦ by
              fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢
              · rw [he'0, he'1]; exact hd02
              · rw [he'0, he'1]; exact hd02.symm)
            (λ a ↦ by fin_cases a <;> simp [subL, subR]) F hFcov
        · by_cases hp0 : p34 ∈ B' 0
          · let e' : Equiv.Perm (Fin 5) := (flipAt 0 2).trans e
            have he'0 : e' 0 = e 2 := by change e (flipAt (0 : Fin 5) 2 0) = e 2; rw [show flipAt (0 : Fin 5) 2 0 = 2 by decide]
            have he'1 : e' 1 = e 1 := by change e (flipAt (0 : Fin 5) 2 1) = e 1; rw [show flipAt (0 : Fin 5) 2 1 = 1 by decide]
            have he'2 : e' 2 = e 0 := by change e (flipAt (0 : Fin 5) 2 2) = e 0; rw [show flipAt (0 : Fin 5) 2 2 = 0 by decide]
            have he'3 : e' 3 = e 3 := by change e (flipAt (0 : Fin 5) 2 3) = e 3; rw [show flipAt (0 : Fin 5) 2 3 = 3 by decide]
            have he'4 : e' 4 = e 4 := by change e (flipAt (0 : Fin 5) 2 4) = e 4; rw [show flipAt (0 : Fin 5) 2 4 = 4 by decide]
            have ⟨F, hFcov⟩ := solve_K23e_subB (B ∘ e') (injB.comp e'.injective) (λ a ↦ hB3 (e' a))
              (λ a b hab ↦ lin (e' a) (e' b) (e'.injective.ne hab))
              (by dsimp; rw [he'0, he'1]; exact hd12.symm) (by dsimp; rw [he'0, he'2]; exact hd02.symm) (by dsimp; rw [he'1, he'2]; exact hd01.symm)
              p34 (by dsimp; rw [he'2]; exact hp0) (by dsimp; rw [he'3]; exact hp34_3) (by dsimp; rw [he'4]; exact hp34_4)
              (by dsimp; rw [he'0, he'3]; exact hne_cross 2 3 (by decide) (by decide))
              (by dsimp; rw [he'0, he'4]; exact hne_cross 2 4 (by decide) (by decide))
              (by dsimp; rw [he'1, he'3]; exact hne_cross 1 3 (by decide) (by decide))
              (by dsimp; rw [he'1, he'4]; exact hne_cross 1 4 (by decide) (by decide))
            exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e' ![0, 0, 1, 2, 3]
              ![B (e' 0) ∪ B (e' 1), B (e' 2), B (e' 3), B (e' 4)]
              (λ a b hab hcol ↦ by
                fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢
                · rw [he'0, he'1]; exact hd12.symm
                · rw [he'0, he'1]; exact hd12)
              (λ a ↦ by fin_cases a <;> simp [subL, subR]) F hFcov
          · have ⟨F, hFcov⟩ := solve_K23e_subA B' (injB.comp e.injective) (λ a ↦ hB3 (e a))
              (λ a b hab ↦ lin (e a) (e b) (e.injective.ne hab)) hd01 hd02 hd12
              p34 hp34_3 hp34_4 hp0 hp1 hp2
              (hne_cross 0 3 (by decide) (by decide)) (hne_cross 0 4 (by decide) (by decide))
              (hne_cross 1 3 (by decide) (by decide)) (hne_cross 1 4 (by decide) (by decide))
              (hne_cross 2 3 (by decide) (by decide)) (hne_cross 2 4 (by decide) (by decide))
            exact color_of_perm_blocks (by omega : 3 ≤ n) L hsize hlin B hHimg e ![0, 0, 0, 1, 2]
              ![B (e 0) ∪ B (e 1) ∪ B (e 2), B (e 3), B (e 4)]
              (λ a b hab hcol ↦ by
                fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;>
                  first | exact hd01 | exact hd01.symm | exact hd02 | exact hd02.symm | exact hd12 | exact hd12.symm)
              (λ a ↦ by
                fin_cases a
                · exact subL.trans subL
                · exact subR.trans subL
                · exact subR
                · exact Subset.rfl
                · exact Subset.rfl) F hFcov
    · -- Case 3: At least one disjoint pair (and complement is a star -> chi4)!
      by_cases h1disj : ∃ i j : Fin 5, i ≠ j ∧ Disjoint (B i) (B j)
      · have ⟨i, j, hij, hBij⟩ := h1disj
        -- Show either all disjoint pairs touch i, or all disjoint pairs touch j!
        have hstar : (∃ c d : Fin 5, c ≠ d ∧ Disjoint (B c) (B d) ∧
            ∀ a b : Fin 5, a ≠ c → b ≠ c → a ≠ b → (B a ∩ B b).Nonempty) := by
          by_cases h_i_center : ∀ a b : Fin 5, a ≠ i → b ≠ i → a ≠ b → (B a ∩ B b).Nonempty
          · exact ⟨i, j, hij, hBij, h_i_center⟩
          · push Not at h_i_center
            have ⟨a, b, hai, hbi, hab, he⟩ := h_i_center
            have hBab : Disjoint (B a) (B b) := disjEmpty.mpr he
            -- Since ¬h2disj, {a, b} must intersect {i, j}; since a, b ≠ i, one of a, b equals j!
            have hj_eq : a = j ∨ b = j := by
              by_contra hno; push Not at hno
              exact h2disj ⟨i, j, a, b, hij, hai.symm, hbi.symm, hno.1.symm, hno.2.symm, hab, hBij, hBab⟩
            -- Now show j is the star center!
            refine ⟨j, i, hij.symm, hBij.symm, λ u v huj hvj huv ↦ ?_⟩
            by_contra hnot
            have hBuv : Disjoint (B u) (B v) := disjEmpty.mpr (noPt.mp hnot)
            -- Pick k ≠ i, j with Disjoint (B j) (B k) from {a, b}:
            have hk_ex : ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ Disjoint (B j) (B k) := by
              rcases hj_eq with rfl | rfl
              · exact ⟨b, hbi, hab.symm, hBab⟩
              · exact ⟨a, hai, hab, hBab.symm⟩
            have ⟨k, hki, hkj, hBjk⟩ := hk_ex
            -- {u, v} must hit {i, j} (by ¬h2disj on (i, j) and (u, v)), and u, v ≠ j, so one of u, v is i!
            have hi_eq : u = i ∨ v = i := by
              by_contra hno; push Not at hno
              exact h2disj ⟨i, j, u, v, hij, hno.1.symm, hno.2.symm, huj.symm, hvj.symm, huv, hBij, hBuv⟩
            -- Pick l ≠ i, j with Disjoint (B i) (B l) from {u, v}:
            have hl_ex : ∃ l : Fin 5, l ≠ i ∧ l ≠ j ∧ Disjoint (B i) (B l) := by
              rcases hi_eq with rfl | rfl
              · exact ⟨v, huv.symm, hvj, hBuv⟩
              · exact ⟨u, huv, huj, hBuv.symm⟩
            have ⟨l, hli, hlj, hBil⟩ := hl_ex
            by_cases hkl : k = l
            · subst hkl; exact h3disj ⟨i, j, k, hij, hki.symm, hkj.symm, hBij, hBil, hBjk⟩
            · exact h2disj ⟨i, l, j, k, hli.symm, hij, hki.symm, hlj, Ne.symm hkl, hkj.symm, hBil, hBjk⟩
        have ⟨c, d, hcd, hBcd, hK4⟩ := hstar
        have ⟨e, he0, he1⟩ := perm_from_two c d hcd
        have hd01 : Disjoint (B (e 0)) (B (e 1)) := by rw [he0, he1]; exact hBcd
        have ⟨F, hFcov⟩ := solve_chi4 (B ∘ e) (injB.comp e.injective) (λ a ↦ hB3 (e a))
          (λ a b hab ↦ lin (e a) (e b) (e.injective.ne hab)) hd01
          (λ a b ha hb hab ↦ hK4 (e a) (e b) (λ h ↦ ha (e.injective (h.trans he0.symm)))
            (λ h ↦ hb (e.injective (h.trans he0.symm))) (e.injective.ne hab))
        exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e ![0, 0, 1, 2, 3]
          ![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)]
          (λ a b hab hcol ↦ by fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;> first | exact hd01 | exact hd01.symm)
          (λ a ↦ by fin_cases a <;> simp [subL, subR]) F hFcov
      · -- Case 4: K_5!
        push Not at h1disj
        have hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty := λ i j hij ↦
          not_disjoint_iff_nonempty_inter.mp (h1disj i j hij)
        have ⟨F, hFcov⟩ := solve_K5 B injB hB3 lin hK5
        exact color_of_perm_blocks hn5 L hsize hlin B hHimg (Equiv.refl _) id B
          (λ a b hab hcol ↦ (hab hcol).elim) (λ _ ↦ Subset.rfl) F hFcov

end MainDispatch

end E19H3Proof

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1.H3 := by
  intro n L _b hsize hlin _hcov hcard5 _hb _hb3 _hmax _hdef _hn _hd
  exact E19H3Proof.solve_five_large_blocks L hsize hlin hcard5
