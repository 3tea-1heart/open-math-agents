import OMAReductions.R_Green70_green_70_R1_H2_R1
import Mathlib

/-!
# Uniform blocker matrices on separated cliques

Induct on the requested clique size. Consecutive intervals in lexicographic
order retain every blocker of their internal pairs. Thus a large obstruction
contains many ordered, disjoint cliques one below the requested size.

Color a pair of cliques by the entire matrix of open-segment counts between
them. The line bound gives a finite palette. An ordered selection argument
makes the matrix constant across all pairs. Each diagonal entry is positive,
since a zero gives a visible transversal. This leaves the complete multipartite
pattern and the patterns with a further blocked entry.
-/

namespace OMA.R_Green70_green_70_R1_H2_R1_H2_R1

open Finset Green70
open scoped Classical

private abbrev Pt := ℝ × ℝ

/-- First make each row constant to its right. -/
private lemma rows (C : Type) [Fintype C] (m : ℕ) :
    ∃ N : ℕ, ∀ (α : Type) [LinearOrder α] (s : Finset α), N ≤ #s →
      ∀ c : α → α → C, ∃ f : Fin m → α, StrictMono f ∧ (∀ i, f i ∈ s) ∧
        ∃ g : Fin m → C, ∀ i j, i < j → c (f i) (f j) = g i := by
  induction m with
  | zero =>
    exact ⟨0, fun _ _ _ _ _ => ⟨Fin.elim0, fun {i} => Fin.elim0 i,
      fun i => Fin.elim0 i, Fin.elim0, fun i => Fin.elim0 i⟩⟩
  | succ m ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨Fintype.card C * N + 2, ?_⟩
    intro α _ s hs c
    have hn : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' hn
    have ha : a ∈ s := s.min'_mem hn
    obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := s.erase a) (t := univ) (n := N) (f := c a) (fun _ _ => mem_univ _)
      (by rw [card_univ, card_erase_of_mem ha]; omega)
    obtain ⟨f, hf, hm, g, hg⟩ := ih α _ hb.le c
    have ht (i : Fin m) := mem_filter.mp (hm i)
    refine ⟨Fin.cons a f, ?_, ?_, Fin.cons b g, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j =>
          obtain ⟨hne, hmem⟩ := mem_erase.mp (ht j).1
          exact lt_of_le_of_ne (s.min'_le _ hmem) (Ne.symm hne)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
        | succ j => exact hf (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact mem_of_mem_erase (ht i).1
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (ht j).2
        | succ i => exact hg i j (Fin.succ_lt_succ_iff.mp hij)

private lemma uniform (C : Type) [Fintype C] (m : ℕ) :
    ∃ N : ℕ, ∀ c : Fin N → Fin N → C, ∃ f : Fin m → Fin N,
      StrictMono f ∧ ∃ b : C, ∀ i j, i < j → c (f i) (f j) = b := by
  obtain ⟨N, hn⟩ := rows C (Fintype.card C * m + 1)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨f, hf, _, g, hg⟩ := hn (Fin N) univ (by simp) c
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ) (n := m) (f := g) (fun _ _ => mem_univ _) (by simp)
  obtain ⟨s, hs, he⟩ := exists_subset_card_eq hb.le
  let e := s.orderEmbOfFin he
  refine ⟨f ∘ e, hf.comp e.strictMono, b, fun i j hij => ?_⟩
  exact (hg _ _ (e.strictMono hij)).trans (mem_filter.mp (hs (s.orderEmbOfFin_mem he i))).2

private lemma between {x y z : Pt} (h : toLex x ≤ toLex y)
    (hz : z ∈ openSegment ℝ x y) : toLex x ≤ toLex z ∧ toLex z ≤ toLex y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  simp only [Prod.Lex.le_iff, ofLex_toLex, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  rcases h with h | ⟨h, h'⟩
  · constructor
    · left
      nlinarith [mul_pos hb (sub_pos.mpr h), congrArg (fun r => r * x.1) hab]
    · left
      nlinarith [mul_pos ha (sub_pos.mpr h), congrArg (fun r => r * y.1) hab]
  · have he : a * x.1 + b * y.1 = y.1 := by rw [h, ← add_mul, hab, one_mul]
    refine ⟨Or.inr ⟨h.trans he.symm, ?_⟩, Or.inr ⟨he, ?_⟩⟩
    · nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h'), congrArg (fun r => r * x.2) hab]
    · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h'), congrArg (fun r => r * y.2) hab]

private def Blocks {t m : ℕ} (P : Finset Pt) (v : Fin m → Fin t → Pt) : Prop :=
  (∀ i a, v i a ∈ P) ∧ (∀ i, Function.Injective (v i)) ∧
  (∀ i a b, a ≠ b → Visible P (v i a) (v i b)) ∧
  ∀ i j, i < j → ∀ a b, toLex (v i a) < toLex (v j b)

private lemma blocks {k t B M : ℕ}
    (ih : ∀ S : Finset Pt, B ≤ #S → HasCollinear k S ∨ HasMutuallyVisible t S)
    (P : Finset Pt) (hp : M * B ≤ #P) (hk : ¬ HasCollinear k P) :
    ∃ v : Fin M → Fin t → Pt, Blocks P v := by
  let L := P.image toLex
  have hL : #L = #P := card_image_of_injective P toLex.injective
  let e := L.orderIsoOfFin hL
  let p (i : Fin #P) := ofLex (e i).val
  have pm (i : Fin #P) : p i ∈ P := by
    obtain ⟨x, hx, he⟩ := mem_image.mp (e i).property
    simpa [p, ← he] using hx
  have ps (x : Pt) (hx : x ∈ P) : ∃ i, p i = x := by
    obtain ⟨i, hi⟩ := e.surjective ⟨toLex x, mem_image_of_mem _ hx⟩
    exact ⟨i, by simp [p, hi]⟩
  have plt (i j : Fin #P) : toLex (p i) < toLex (p j) ↔ i < j :=
    e.lt_iff_lt
  let f (i : Fin M) (j : Fin B) : Fin #P :=
    ⟨i.val * B + j.val, by
      have := Nat.mul_le_mul_right B i.isLt
      rw [Nat.succ_mul] at this
      omega⟩
  let S (i : Fin M) := univ.image (fun j => p (f i j))
  have hs (i : Fin M) : S i ⊆ P := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact pm _
  have stay (i : Fin M) (x y : Pt) (hx : x ∈ S i) (hy : y ∈ S i)
      (z : Pt) (hz : z ∈ P) (hz' : z ∈ openSegment ℝ x y) : z ∈ S i := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, rfl⟩ := ps z hz
    have bounds : (f i a ≤ c ∧ c ≤ f i b) ∨ (f i b ≤ c ∧ c ≤ f i a) := by
      rcases le_total (toLex (p (f i a))) (toLex (p (f i b))) with h | h
      · have H := between h hz'
        exact Or.inl ⟨le_of_not_gt (fun h' => H.1.not_gt ((plt _ _).mpr h')),
          le_of_not_gt (fun h' => H.2.not_gt ((plt _ _).mpr h'))⟩
      · rw [openSegment_symm] at hz'
        have H := between h hz'
        exact Or.inr ⟨le_of_not_gt (fun h' => H.1.not_gt ((plt _ _).mpr h')),
          le_of_not_gt (fun h' => H.2.not_gt ((plt _ _).mpr h'))⟩
    simp only [Fin.le_def, f] at bounds
    refine mem_image.mpr ⟨⟨c.val - i.val * B, by omega⟩, mem_univ _, congrArg p ?_⟩
    apply Fin.ext
    dsimp [f]
    omega
  have step (i : Fin M) : ∃ u : Fin t → Pt, (∀ a, u a ∈ S i) ∧
      Function.Injective u ∧ ∀ a b, a ≠ b → Visible P (u a) (u b) := by
    have hc : #(S i) = B := by
      unfold S
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b h
      have h' : f i a = f i b := e.injective (Subtype.ext (congrArg toLex h))
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
    rcases ih (S i) hc.ge with ⟨T, hT, he, hl⟩ | ⟨T, hT, he, hv⟩
    · exact (hk ⟨T, hT.trans (hs i), he, hl⟩).elim
    · let g := (equivFinOfCardEq he).symm
      have hi : Function.Injective (fun a => (g a).val) := Subtype.val_injective.comp g.injective
      refine ⟨fun a => (g a).val, fun a => hT (g a).property, hi, ?_⟩
      intro a b hab z hz hz'
      exact hv (g a).property (g b).property (hi.ne hab) z
        (stay i _ _ (hT (g a).property) (hT (g b).property) z hz hz') hz'
  choose v hv hi hvi using step
  refine ⟨v, fun i a => hs i (hv i a), hi, hvi, ?_⟩
  intro i j hij a b
  obtain ⟨r, _, hr⟩ := mem_image.mp (hv i a)
  obtain ⟨s, _, hs'⟩ := mem_image.mp (hv j b)
  rw [← hr, ← hs', plt, Fin.lt_def]
  have := Nat.mul_le_mul_right B (show i.val + 1 ≤ j.val from hij)
  rw [Nat.succ_mul] at this
  dsimp [f]
  omega

private noncomputable def countBetween (P : Finset Pt) (x y : Pt) : ℕ :=
  #(P.filter fun z => z ∈ openSegment ℝ x y)

private lemma bounded {k : ℕ} {P : Finset Pt} (hk : ¬ HasCollinear k P)
    (x y : Pt) : countBetween P x y < k := by
  by_contra! h
  obtain ⟨S, hs, he⟩ := exists_subset_card_eq (s := P.filter fun z =>
    z ∈ openSegment ℝ x y) h
  apply hk
  refine ⟨S, hs.trans (filter_subset _ _), he, ?_⟩
  apply Collinear.subset (s₂ := insert x (S : Set Pt)) (Set.subset_insert _ _)
  rw [collinear_iff_of_mem (Set.mem_insert x _)]
  refine ⟨y - x, ?_⟩
  intro z hz
  rcases hz with rfl | hz
  · exact ⟨0, by simp⟩
  · obtain ⟨a, b, _, _, hab, rfl⟩ := (mem_filter.mp (hs hz)).2
    refine ⟨b, ?_⟩
    rw [vadd_eq_add, show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
    abel

private lemma clear {P : Finset Pt} {x y : Pt} (h : countBetween P x y = 0) :
    Visible P x y := by
  intro z hz hz'
  have hp : 0 < countBetween P x y := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hz'⟩⟩
  exact (ne_of_gt hp) h

/-- All pairs of rows have the same matrix, read from left to right. -/
private def Pattern {m t k : ℕ} (P : Finset Pt) (v : Fin m → Fin t → Pt)
    (A : Fin t → Fin t → Fin k) : Prop :=
  ∀ i j, i < j → ∀ a b, countBetween P (v i a) (v j b) = (A a b).val

private lemma diagonal {k t m : ℕ} {P : Finset Pt} {v : Fin m → Fin t → Pt}
    {A : Fin t → Fin t → Fin k} (hv : Blocks P v) (ha : Pattern P v A)
    (hm : t + 1 ≤ m) (hn : ¬ HasMutuallyVisible (t + 1) P) :
    ∀ a, 0 < (A a a).val := by
  intro a
  by_contra! h
  let f (i : Fin m) := v i a
  have hi : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((hv.2.2.2 _ _ hlt a a).ne (congrArg toLex hij)).elim
    · exact he
    · exact ((hv.2.2.2 _ _ hgt a a).ne (congrArg toLex hij.symm)).elim
  apply hn
  apply HasMutuallyVisible.mono hm
  refine ⟨univ.image f, ?_, by rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin], ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hv.1 i a
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => hxy (congrArg f he)) with hlt | hgt
    · exact clear ((ha _ _ hlt a a).trans (Nat.eq_zero_of_le_zero h))
    · intro z hz hz'
      rw [openSegment_symm] at hz'
      exact clear ((ha _ _ hgt a a).trans (Nat.eq_zero_of_le_zero h)) z hz hz'

/-- Bound the number of separated rows when all different columns see one another. -/
def H1 : Prop :=
  ∀ k t : ℕ, 4 ≤ k → 1 ≤ t → ∃ B : ℕ, ∀ (m : ℕ) (P : Finset (ℝ × ℝ))
    (v : Fin m → Fin t → (ℝ × ℝ)) (A : Fin t → Fin t → Fin k),
    ¬ HasCollinear k P → ¬ HasMutuallyVisible (t + 1) P →
    (∀ i a, v i a ∈ P) → (∀ i, Function.Injective (v i)) →
    (∀ i a b, a ≠ b → Visible P (v i a) (v i b)) →
    (∀ i j, i < j → ∀ a b, toLex (v i a) < toLex (v j b)) →
    (∀ i j, i < j → ∀ a b,
      #(P.filter fun z => z ∈ openSegment ℝ (v i a) (v j b)) = (A a b).val) →
    (∀ a, 0 < (A a a).val) →
    (∀ a b, a ≠ b → (A a b).val = 0) → m ≤ B

/-- Bound the number of rows when a fixed extra ordered pair of columns is blocked
between every two rows, with the same positive multiplicity. -/
def H2 : Prop :=
  ∀ k t : ℕ, 4 ≤ k → 1 ≤ t → ∃ B : ℕ, ∀ (m : ℕ) (P : Finset (ℝ × ℝ))
    (v : Fin m → Fin t → (ℝ × ℝ)) (A : Fin t → Fin t → Fin k),
    ¬ HasCollinear k P → ¬ HasMutuallyVisible (t + 1) P →
    (∀ i a, v i a ∈ P) → (∀ i, Function.Injective (v i)) →
    (∀ i a b, a ≠ b → Visible P (v i a) (v i b)) →
    (∀ i j, i < j → ∀ a b, toLex (v i a) < toLex (v j b)) →
    (∀ i j, i < j → ∀ a b,
      #(P.filter fun z => z ∈ openSegment ℝ (v i a) (v j b)) = (A a b).val) →
    (∀ a, 0 < (A a a).val) →
    (∃ a b, a ≠ b ∧ 0 < (A a b).val) → m ≤ B

theorem main : H1 → H2 → OMA.R_Green70_green_70_R1_H2_R1.H2 := by
  intro h₁ h₂ k ℓ hk hℓ
  have amplify {k t : ℕ} (hk : 4 ≤ k) (ht : 1 ≤ t)
      (ih : ∃ N : ℕ, ∀ P : Finset Pt, N ≤ #P →
        HasCollinear k P ∨ HasMutuallyVisible t P) :
      ∃ N : ℕ, ∀ P : Finset Pt, N ≤ #P →
        HasCollinear k P ∨ HasMutuallyVisible (t + 1) P := by
    obtain ⟨B, hb⟩ := ih
    obtain ⟨u, hu⟩ := h₁ k t hk ht
    obtain ⟨w, hw⟩ := h₂ k t hk ht
    let m := t + 1 + u + w
    obtain ⟨M, hM⟩ := uniform (Fin t → Fin t → Fin k) m
    refine ⟨M * B, ?_⟩
    intro P hp
    by_contra! h
    obtain ⟨v, hv⟩ := blocks hb P hp h.1
    let c (i j : Fin M) (a b : Fin t) : Fin k :=
      ⟨countBetween P (v i a) (v j b), bounded h.1 _ _⟩
    obtain ⟨f, hf, A, ha⟩ := hM c
    have hv' : Blocks P (v ∘ f) :=
      ⟨fun i => hv.1 (f i), fun i => hv.2.1 (f i), fun i => hv.2.2.1 (f i),
        fun _ _ hij => hv.2.2.2 _ _ (hf hij)⟩
    have ha' : Pattern P (v ∘ f) A := by
      intro i j hij a b
      exact congrArg Fin.val (congrFun (congrFun (ha i j hij) a) b)
    have hd := diagonal hv' ha' (by unfold m; omega) h.2
    by_cases h0 : ∀ a b, a ≠ b → (A a b).val = 0
    · have := hu _ _ _ _ h.1 h.2 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 ha' hd h0
      unfold m at this
      omega
    · push Not at h0
      obtain ⟨a, b, hab, hn⟩ := h0
      have := hw _ _ _ _ h.1 h.2 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 ha' hd ⟨a, b, hab, Nat.pos_of_ne_zero hn⟩
      unfold m at this
      omega

  have hpos : 1 ≤ ℓ := by omega
  clear hℓ
  induction ℓ, hpos using Nat.le_induction with
  | base =>
    refine ⟨1, ?_⟩
    intro P hp
    obtain ⟨x, hx⟩ := card_pos.mp hp
    exact Or.inr ⟨{x}, singleton_subset_iff.mpr hx, card_singleton _,
      by simp [Set.Pairwise]⟩
  | succ t ht ih => exact amplify hk ht ih

end OMA.R_Green70_green_70_R1_H2_R1_H2_R1
