import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-!
Separate the exact small-k branch into its two distinct numerical cases.
The corresponding shifted pair classifications have respectively 128 and
1024 recursive types, and benefit from separate kernel verification. All
nontrivial hypotheses of the parent, including the first crossover, upward
closure, and strict pair mass, are retained. Both cases have complete local
Lean proofs; an integrated standalone check was not completed within the
resource bound, so this reduction separates the two finite obligations.
-/
open Finset UV FinsetFamily
namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- Exact small crossover case k = 3, with all remaining parent constraints. -/
def H1 : Prop :=
  ∀ N t : ℕ, 3*3 ≤ t → t ≤ 3*3 + (3-1)/2 →
    (3*3-1).choose 3 ≤ t.choose 3 - (t-(3-1)).choose 3 →
    (∀ m, 3*3 ≤ m → m < t → m.choose 3 - (m-(3-1)).choose 3 < (3*3-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*3-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching 3 →
    (t.choose 3-(t-(3-1)).choose 3)+(3*3-4).choose 2 <
      (t-B.card)*(G.filter fun e=>e.card=2).card+(3*3-1).choose 3 →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(3-1)).choose 3)

/-- Exact small crossover case k = 4, with all remaining parent constraints. -/
def H2 : Prop :=
  ∀ N t : ℕ, 3*4 ≤ t → t ≤ 3*4 + (4-1)/2 →
    (3*4-1).choose 3 ≤ t.choose 3 - (t-(4-1)).choose 3 →
    (∀ m, 3*4 ≤ m → m < t → m.choose 3 - (m-(4-1)).choose 3 < (3*4-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*4-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching 4 →
    (t.choose 3-(t-(4-1)).choose 3)+(3*4-4).choose 2 <
      (t-B.card)*(G.filter fun e=>e.card=2).card+(3*4-1).choose 3 →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(4-1)).choose 3)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 N k t hk htlo htup hcross hfirst B G hB hsize hshift hup hno hkle hmass
  have h : k=3 ∨ k=4 := by omega
  rcases h with rfl|rfl
  · exact h1 N t htlo htup hcross hfirst B G hB hsize hshift hup hno hmass
  · exact h2 N t htlo htup hcross hfirst B G hB hsize hshift hup hno hmass

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

namespace Child0

/-!
# Exact small crossover case k = 3 for Erdos 1020

We prove `OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1`:
for `k = 3`, the first crossover parameters force `t = 10`, `B.card = 8`, `t - B.card = 2`,
pair count `10 ≤ |G_2|`, and target `2 * |G_2| + |G_3| ≤ 64`.

Transporting `G` along the unique order isomorphism `Fin 8 ≃o B` yields a shifted,
upward-closed 2/3-uniform hypergraph `H` on `Fin 8` with no 3-matching and at least 10 pairs.
Every shifted 2-graph on `Fin 8` belongs to the 128-leaf binary classification tree
`enumShifted 0 7`. For each leaf with at least 10 pairs, either the pairs together with their
upward-closed triples already contain a 3-matching, or else the pairs plus all triples that do
not complete a 3-matching with two forced edges satisfy `2 * |H_2| + |allowed_3| ≤ 64`
(indeed at most 62 across all 8 surviving pair profiles).
-/

namespace OMA.P_Erdos1020_k3

open Finset FinsetFamily

/-- Encode a vertex subset of `Fin 8` as an 8-bit mask. -/
private def maskOfList (e : Finset (Fin 8)) : List (Fin 8) → ℕ
  | [] => 0
  | x :: xs => (if x ∈ e then 1 <<< x.val else 0) ||| maskOfList e xs

private def maskOfFinset (e : Finset (Fin 8)) : ℕ :=
  maskOfList e (List.finRange 8)

private def pairMask (a b : ℕ) : ℕ :=
  (1 <<< a) ||| (1 <<< b)

private def tripleMask (a b c : ℕ) : ℕ :=
  (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

private lemma testBit_maskOfList (e : Finset (Fin 8)) (L : List (Fin 8)) (k : ℕ) :
    (maskOfList e L).testBit k = true ↔ ∃ x ∈ L, x ∈ e ∧ x.val = k := by
  induction L with
  | nil => simp [maskOfList]
  | cons a xs ih =>
    simp only [maskOfList, Nat.testBit_lor, Bool.or_eq_true_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hxe, hxk⟩)
      · split_ifs at h with ha
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq,
            Nat.testBit_one_eq_true_iff_self_eq_zero] at h
          exact ⟨a, Or.inl rfl, ha, by omega⟩
        · simp at h
      · exact ⟨x, Or.inr hx, hxe, hxk⟩
    · rintro ⟨x, rfl | hx, hxe, hxk⟩
      · left
        rw [if_pos hxe, hxk]
        simp [Nat.testBit_shiftLeft]
      · right
        exact ⟨x, hx, hxe, hxk⟩

private lemma testBit_maskOfFinset (e : Finset (Fin 8)) (k : ℕ) :
    (maskOfFinset e).testBit k = true ↔ ∃ hk : k < 8, (⟨k, hk⟩ : Fin 8) ∈ e := by
  rw [maskOfFinset, testBit_maskOfList]
  constructor
  · rintro ⟨x, _, hxe, rfl⟩
    exact ⟨x.isLt, hxe⟩
  · rintro ⟨hk, hmem⟩
    exact ⟨⟨k, hk⟩, List.mem_finRange _, hmem, rfl⟩

private lemma pairMask_eq (a b : Fin 8) (hab : a ≠ b) :
    maskOfFinset ({a, b} : Finset (Fin 8)) = pairMask a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, testBit_maskOfFinset]
  simp only [pairMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true_iff,
    Bool.and_eq_true_iff, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, rfl | rfl⟩
    · left; exact ⟨le_rfl, Nat.sub_self _⟩
    · right; exact ⟨le_rfl, Nat.sub_self _⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hk : k = a.val := by omega
      subst hk
      exact ⟨a.isLt, Or.inl rfl⟩
    · have hk : k = b.val := by omega
      subst hk
      exact ⟨b.isLt, Or.inr rfl⟩

private lemma tripleMask_eq (a b c : Fin 8) :
    maskOfFinset ({a, b, c} : Finset (Fin 8)) = tripleMask a.val b.val c.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, testBit_maskOfFinset]
  simp only [tripleMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true_iff,
    Bool.and_eq_true_iff, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, rfl | rfl | rfl⟩
    · left; left; exact ⟨le_rfl, Nat.sub_self _⟩
    · left; right; exact ⟨le_rfl, Nat.sub_self _⟩
    · right; exact ⟨le_rfl, Nat.sub_self _⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have hk : k = a.val := by omega
      subst hk
      exact ⟨a.isLt, Or.inl rfl⟩
    · have hk : k = b.val := by omega
      subst hk
      exact ⟨b.isLt, Or.inr (Or.inl rfl)⟩
    · have hk : k = c.val := by omega
      subst hk
      exact ⟨c.isLt, Or.inr (Or.inr rfl)⟩

private lemma disjoint_of_land_eq_zero {e₁ e₂ : Finset (Fin 8)}
    (h : (maskOfFinset e₁ &&& maskOfFinset e₂) = 0) : Disjoint e₁ e₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h0 := congrArg (fun n => n.testBit x.val) h
  rw [Nat.testBit_land, Nat.zero_testBit] at h0
  have h1 : (maskOfFinset e₁).testBit x.val = true := (testBit_maskOfFinset e₁ x.val).mpr ⟨x.isLt, hx₁⟩
  have h2 : (maskOfFinset e₂).testBit x.val = true := (testBit_maskOfFinset e₂ x.val).mpr ⟨x.isLt, hx₂⟩
  rw [h1, h2] at h0
  exact Bool.noConfusion h0

/-- Build the list of pairs `(i, j)` with `i < j ≤ r` (as `Nat × Nat`). -/
private def rowPairs (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 =>
    if i < r + 1 then (i, r + 1) :: rowPairs i r else []

private lemma mem_rowPairs {i r a b : ℕ} :
    (a, b) ∈ rowPairs i r ↔ a = i ∧ i < b ∧ b ≤ r := by
  induction r with
  | zero =>
    simp only [rowPairs, List.not_mem_nil, false_iff]
    omega
  | succ r ih =>
    unfold rowPairs
    split_ifs with h
    · simp only [List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩) <;> omega
      · rintro ⟨rfl, h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, h1, by omega⟩
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, h1, h2⟩
      omega

/-- Enumerate all `2^(r - i)` shifted 2-graphs on `{i, ..., r}`. -/
private def enumShifted : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _ => [[]]
  | fuel + 1, i, r =>
    if r ≤ i then [[]]
    else
      enumShifted fuel i (r - 1) ++
      (enumShifted fuel (i + 1) r).map (fun E => rowPairs i r ++ E)

private lemma enumShifted_complete (H : Finset (Finset (Fin 8)))
    (hshift : ∀ e ∈ H, ∀ i j : Fin 8, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ H) :
    ∀ fuel i r : ℕ, r < 8 → r - i ≤ fuel →
      (∀ a b : Fin 8, i ≤ a.val → a < b → ({a, b} : Finset (Fin 8)) ∈ H → b.val ≤ r) →
      ∃ E ∈ enumShifted fuel i r,
        (∀ p ∈ E, i ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ r) ∧
        (∀ a b : Fin 8, i ≤ a.val → a < b → (({a, b} : Finset (Fin 8)) ∈ H ↔ (a.val, b.val) ∈ E)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i r hr hle hbound
    refine ⟨[], by simp [enumShifted], by simp, ?_⟩
    intro a b ha hab
    simp only [List.not_mem_nil, iff_false]
    intro hmem
    have hb := hbound a b ha hab hmem
    have : a.val < b.val := hab
    omega
  | succ fuel ih =>
    intro i r hr hle hbound
    unfold enumShifted
    split_ifs with hri
    · refine ⟨[], by simp, by simp, ?_⟩
      intro a b ha hab
      simp only [List.not_mem_nil, iff_false]
      intro hmem
      have hb := hbound a b ha hab hmem
      have : a.val < b.val := hab
      omega
    · have hir : i < r := by omega
      have hi8 : i < 8 := by omega
      let fi : Fin 8 := ⟨i, hi8⟩
      let fr : Fin 8 := ⟨r, hr⟩
      by_cases hir_mem : ({fi, fr} : Finset (Fin 8)) ∈ H
      · have hnext : ∀ a b : Fin 8, i + 1 ≤ a.val → a < b →
            ({a, b} : Finset (Fin 8)) ∈ H → b.val ≤ r :=
          fun a b ha hab hm => hbound a b (by omega) hab hm
        obtain ⟨E, hE_mem, hE_rng, hE_iff⟩ := ih (i + 1) r hr (by omega) hnext
        refine ⟨rowPairs i r ++ E, List.mem_append_right _ (List.mem_map.mpr ⟨E, hE_mem, rfl⟩), ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨rfl, hlt, hle'⟩ := mem_rowPairs.mp h1
            exact ⟨le_rfl, hlt, hle'⟩
          · obtain ⟨h1, h2, h3⟩ := hE_rng p h2
            exact ⟨by omega, h2, h3⟩
        · intro a b ha hab
          rcases eq_or_lt_of_le ha with hia | hia
          · have hfa : a = fi := Fin.ext hia.symm
            subst hfa
            have hbi : i < b.val := hab
            rw [List.mem_append, mem_rowPairs]
            constructor
            · intro hmem
              left
              exact ⟨rfl, hbi, hbound fi b le_rfl hab hmem⟩
            · rintro (⟨_, _, hbr⟩ | hInE)
              · rcases eq_or_lt_of_le hbr with hEq | hlt
                · have hfb : b = fr := Fin.ext hEq
                  subst hfb
                  exact hir_mem
                · have hsh := hshift {fi, fr} hir_mem b fr hlt
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self fr))
                    (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨Fin.ne_of_gt hab, Fin.ne_of_lt hlt⟩)
                  have heq : insert b (({fi, fr} : Finset (Fin 8)).erase fr) = {fi, b} := by
                    ext x
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
                    have hne : fi ≠ fr := Fin.ne_of_lt (by change i < r; omega)
                    constructor
                    · rintro (rfl | ⟨hxr, rfl | rfl⟩)
                      · exact Or.inr rfl
                      · exact Or.inl rfl
                      · exact (hxr rfl).elim
                    · rintro (rfl | rfl)
                      · exact Or.inr ⟨hne, Or.inl rfl⟩
                      · exact Or.inl rfl
                  rwa [heq] at hsh
              · exfalso
                have := (hE_rng _ hInE).1
                change i + 1 ≤ i at this
                omega
          · rw [List.mem_append, mem_rowPairs]
            have hne : a.val ≠ i := by omega
            simp only [hne, false_and, false_or]
            exact hE_iff a b (by omega) hab
      · have hbound' : ∀ a b : Fin 8, i ≤ a.val → a < b →
            ({a, b} : Finset (Fin 8)) ∈ H → b.val ≤ r - 1 := by
          intro a b ha hab hmem
          have hbr := hbound a b ha hab hmem
          rcases eq_or_lt_of_le hbr with hEq | hlt
          · exfalso
            have hfb : b = fr := Fin.ext hEq
            subst hfb
            rcases eq_or_lt_of_le ha with hia | hia
            · exact hir_mem (by rwa [show fi = a from Fin.ext hia])
            · have hia' : fi < a := hia
              have hsh := hshift {a, fr} hmem fi a hia'
                (Finset.mem_insert_self a _)
                (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨Fin.ne_of_lt hia', Fin.ne_of_lt (by change i < r; omega)⟩)
              have heq : insert fi (({a, fr} : Finset (Fin 8)).erase a) = {fi, fr} := by
                ext x
                simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
                have hne : fr ≠ a := Fin.ne_of_gt hab
                constructor
                · rintro (rfl | ⟨hxa, rfl | rfl⟩)
                  · exact Or.inl rfl
                  · exact (hxa rfl).elim
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hne, Or.inr rfl⟩
              exact hir_mem (heq ▸ hsh)
          · omega
        obtain ⟨E, hE_mem, hE_rng, hE_iff⟩ := ih i (r - 1) (by omega) (by omega) hbound'
        refine ⟨E, List.mem_append_left _ hE_mem, ?_, hE_iff⟩
        intro p hp
        obtain ⟨h1, h2, h3⟩ := hE_rng p hp
        exact ⟨h1, h2, by omega⟩

private def allTriples8 : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      if a < b then
        (List.range 8).flatMap fun c =>
          if b < c then [(a, b, c)] else []
      else []

private lemma mem_allTriples8 {a b c : ℕ} :
    (a, b, c) ∈ allTriples8 ↔ a < b ∧ b < c ∧ c < 8 := by
  simp only [allTriples8, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    split_ifs at h with hab
    · simp only [List.mem_flatMap, List.mem_range] at h
      obtain ⟨c', hc', h'⟩ := h
      split_ifs at h' with hbc
      · simp only [List.mem_singleton, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl⟩ := h'
        exact ⟨hab, hbc, hc'⟩
      · simp at h'
    · simp at h
  · rintro ⟨hab, hbc, hc8⟩
    refine ⟨a, by omega, b, by omega, ?_⟩
    rw [if_pos hab]
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨c, hc8, ?_⟩
    rw [if_pos hbc]
    simp

private def containsPair (E : List (ℕ × ℕ)) (a b c : ℕ) : Bool :=
  E.any fun p => (p.1 == a && p.2 == b) || (p.1 == a && p.2 == c) || (p.1 == b && p.2 == c)

private def forcedMasks (E : List (ℕ × ℕ)) : List ℕ :=
  E.map (fun p => pairMask p.1 p.2) ++
  (allTriples8.filter (fun t => containsPair E t.1 t.2.1 t.2.2)).map
    (fun t => tripleMask t.1 t.2.1 t.2.2)

private def hasDisjointPair (ms : List ℕ) (t : ℕ) : Bool :=
  ms.any fun m1 =>
    (m1 &&& t == 0) &&
    ms.any fun m2 => (m2 &&& t == 0) && (m1 &&& m2 == 0)

private def hasDisjointTriple (ms : List ℕ) : Bool :=
  ms.any fun m1 => hasDisjointPair ms m1

private def checkProfile (E : List (ℕ × ℕ)) : Bool :=
  if E.length < 10 then true
  else
    let ms := forcedMasks E
    if hasDisjointTriple ms then true
    else
      let allowed := (allTriples8.filter fun t =>
        !(hasDisjointPair ms (tripleMask t.1 t.2.1 t.2.2))).length
      2 * E.length + allowed ≤ 64

private theorem all_profiles_ok : (enumShifted 7 0 7).all checkProfile = true := by
  decide +kernel

private lemma mask_in_forcedMasks_mem_H (H : Finset (Finset (Fin 8)))
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (E : List (ℕ × ℕ))
    (hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8)
    (hE_mem : ∀ a b : Fin 8, a < b → (a.val, b.val) ∈ E → ({a, b} : Finset (Fin 8)) ∈ H)
    {m : ℕ} (hm : m ∈ forcedMasks E) :
    ∃ e ∈ H, (e.card = 2 ∨ e.card = 3) ∧ maskOfFinset e = m := by
  simp only [forcedMasks, List.mem_append, List.mem_map, List.mem_filter] at hm
  rcases hm with ⟨⟨a, b⟩, hp, rfl⟩ | ⟨⟨a, b, c⟩, ⟨ht, hcp⟩, rfl⟩
  · obtain ⟨hab, hb8⟩ := hE_rng (a, b) hp
    let fa : Fin 8 := ⟨a, by omega⟩
    let fb : Fin 8 := ⟨b, hb8⟩
    have hlt : fa < fb := hab
    have hne : fa ≠ fb := Fin.ne_of_lt hlt
    refine ⟨{fa, fb}, hE_mem fa fb hlt hp, Or.inl (Finset.card_pair hne), pairMask_eq fa fb hne⟩
  · obtain ⟨hab, hbc, hc8⟩ := mem_allTriples8.mp ht
    let fa : Fin 8 := ⟨a, by omega⟩
    let fb : Fin 8 := ⟨b, by omega⟩
    let fc : Fin 8 := ⟨c, hc8⟩
    have hlt_ab : fa < fb := hab
    have hlt_bc : fb < fc := hbc
    have hlt_ac : fa < fc := lt_trans hlt_ab hlt_bc
    have hne_ab : fa ≠ fb := Fin.ne_of_lt hlt_ab
    have hne_ac : fa ≠ fc := Fin.ne_of_lt hlt_ac
    have hne_bc : fb ≠ fc := Fin.ne_of_lt hlt_bc
    have hcard3 : ({fa, fb, fc} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_bc]
      simp [hne_ab, hne_ac]
    simp only [containsPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcp
    obtain ⟨⟨x, y⟩, hxy, hmatch⟩ := hcp
    have htr_mem : ({fa, fb, fc} : Finset (Fin 8)) ∈ H := by
      rcases hmatch with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · have hp2 := hE_mem fa fb hlt_ab hxy
        have h3 := hup {fa, fb} hp2 (by rw [Finset.card_pair hne_ab]; omega) fc
          (by simp [hne_ac.symm, hne_bc.symm])
        have heq : insert fc ({fa, fb} : Finset (Fin 8)) = {fa, fb, fc} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rwa [heq] at h3
      · have hp2 := hE_mem fa fc hlt_ac hxy
        have h3 := hup {fa, fc} hp2 (by rw [Finset.card_pair hne_ac]; omega) fb
          (by simp [hne_ab.symm, hne_bc])
        have heq : insert fb ({fa, fc} : Finset (Fin 8)) = {fa, fb, fc} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rwa [heq] at h3
      · have hp2 := hE_mem fb fc hlt_bc hxy
        have h3 := hup {fb, fc} hp2 (by rw [Finset.card_pair hne_bc]; omega) fa
          (by simp [hne_ab, hne_ac])
        exact h3
    exact ⟨{fa, fb, fc}, htr_mem, Or.inr hcard3, tripleMask_eq fa fb fc⟩

private lemma no_disjoint_pair_of_no_matching (H : Finset (Finset (Fin 8)))
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (hno : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃)
    (E : List (ℕ × ℕ))
    (hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8)
    (hE_mem : ∀ a b : Fin 8, a < b → (a.val, b.val) ∈ E → ({a, b} : Finset (Fin 8)) ∈ H)
    {e : Finset (Fin 8)} (he : e ∈ H) :
    hasDisjointPair (forcedMasks E) (maskOfFinset e) = false := by
  cases h : hasDisjointPair (forcedMasks E) (maskOfFinset e)
  · rfl
  · exfalso
    simp only [hasDisjointPair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨m1, hm1, hd1, m2, hm2, hd2, hd12⟩ := h
    obtain ⟨e1, he1, _, rfl⟩ := mask_in_forcedMasks_mem_H H hup E hE_rng hE_mem hm1
    obtain ⟨e2, he2, _, rfl⟩ := mask_in_forcedMasks_mem_H H hup E hE_rng hE_mem hm2
    exact hno ⟨e, e1, e2, he, he1, he2,
      (disjoint_of_land_eq_zero hd1).symm,
      (disjoint_of_land_eq_zero hd2).symm,
      disjoint_of_land_eq_zero hd12⟩

private lemma no_disjoint_triple_of_no_matching (H : Finset (Finset (Fin 8)))
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (hno : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃)
    (E : List (ℕ × ℕ))
    (hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8)
    (hE_mem : ∀ a b : Fin 8, a < b → (a.val, b.val) ∈ E → ({a, b} : Finset (Fin 8)) ∈ H) :
    hasDisjointTriple (forcedMasks E) = false := by
  cases h : hasDisjointTriple (forcedMasks E)
  · rfl
  · exfalso
    simp only [hasDisjointTriple, List.any_eq_true] at h
    obtain ⟨m1, hm1, hdp⟩ := h
    obtain ⟨e1, he1, _, rfl⟩ := mask_in_forcedMasks_mem_H H hup E hE_rng hE_mem hm1
    have hf := no_disjoint_pair_of_no_matching H hup hno E hE_rng hE_mem he1
    rw [hf] at hdp
    exact Bool.noConfusion hdp

private lemma fin8_bound (H : Finset (Finset (Fin 8)))
    (hshift : ∀ e ∈ H, ∀ i j : Fin 8, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ H)
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (hno : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃)
    (hmass : 10 ≤ (H.filter fun e => e.card = 2).card) :
    2 * (H.filter fun e => e.card = 2).card + (H.filter fun e => e.card = 3).card ≤ 64 := by
  classical
  obtain ⟨E, hE_enum, hE_rng0, hE_iff⟩ := enumShifted_complete H hshift 7 0 7 (by omega) (by omega)
    (fun _ b _ _ _ => Nat.lt_succ_iff.mp b.isLt)
  have hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8 := fun p hp =>
    let ⟨_, h1, h2⟩ := hE_rng0 p hp
    ⟨h1, by omega⟩
  have hE_nodup : E.Nodup := by
    have hsub : ∀ fuel i r : ℕ, ∀ L ∈ enumShifted fuel i r, L.Nodup ∧ (∀ p ∈ L, i ≤ p.1) := by
      intro fuel
      induction fuel with
      | zero => intro i r L hL; simp [enumShifted] at hL; subst hL; simp
      | succ fuel ih =>
        intro i r L hL
        unfold enumShifted at hL
        split_ifs at hL with hri
        · simp at hL; subst hL; simp
        · rcases List.mem_append.mp hL with h1 | h2
          · exact ih i (r - 1) L h1
          · obtain ⟨L', hL', rfl⟩ := List.mem_map.mp h2
            obtain ⟨hn, hge⟩ := ih (i + 1) r L' hL'
            have hrp_nd : ∀ k, (rowPairs i k).Nodup := by
              intro k
              induction k with
              | zero => simp [rowPairs]
              | succ k ihk =>
                unfold rowPairs
                split_ifs with hik
                · rw [List.nodup_cons]
                  refine ⟨fun hm => ?_, ihk⟩
                  have := (mem_rowPairs.mp hm).2.2
                  omega
                · simp
            refine ⟨List.nodup_append.mpr ⟨hrp_nd r, hn, fun p hp q hq hEq => ?_⟩, ?_⟩
            · subst hEq
              have hpi := (mem_rowPairs.mp hp).1
              have hqi := hge p hq
              omega
            · intro p hp
              rcases List.mem_append.mp hp with h1 | h2
              · rw [(mem_rowPairs.mp h1).1]
              · have := hge p h2; omega
    exact (hsub 7 0 7 E hE_enum).1
  -- Bijection between E.toFinset and H.filter (card = 2)
  have hcard2 : (H.filter fun e => e.card = 2).card = E.length := by
    rw [← List.toFinset_card_of_nodup hE_nodup]
    symm
    refine Finset.card_bij
      (fun p (hp : p ∈ E.toFinset) =>
        let h := hE_rng p (List.mem_toFinset.mp hp)
        ({⟨p.1, by omega⟩, ⟨p.2, h.2⟩} : Finset (Fin 8))) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have hpE : (a, b) ∈ E := List.mem_toFinset.mp hp
      have hr := hE_rng (a, b) hpE
      let fa : Fin 8 := ⟨a, by omega⟩
      let fb : Fin 8 := ⟨b, hr.2⟩
      have hlt : fa < fb := hr.1
      exact Finset.mem_filter.mpr
        ⟨(hE_iff fa fb (Nat.zero_le _) hlt).mpr hpE, Finset.card_pair (Fin.ne_of_lt hlt)⟩
    · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 heq
      have hr1 := hE_rng (a1, b1) (List.mem_toFinset.mp hp1)
      have hr2 := hE_rng (a2, b2) (List.mem_toFinset.mp hp2)
      have hmem1 : (⟨a1, by omega⟩ : Fin 8) ∈ ({⟨a2, by omega⟩, ⟨b2, hr2.2⟩} : Finset (Fin 8)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hmem2 : (⟨b1, hr1.2⟩ : Fin 8) ∈ ({⟨a2, by omega⟩, ⟨b2, hr2.2⟩} : Finset (Fin 8)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hmem1 hmem2
      rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl <;> (try rfl) <;> omega
    · intro e he
      obtain ⟨heH, hce⟩ := Finset.mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hce
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a.val, b.val), List.mem_toFinset.mpr ((hE_iff a b (Nat.zero_le _) hlt).mp heH), ?_⟩
        ext x; simp [Fin.ext_iff]
      · have hba : ({b, a} : Finset (Fin 8)) ∈ H := by rwa [Finset.pair_comm]
        refine ⟨(b.val, a.val), List.mem_toFinset.mpr ((hE_iff b a (Nat.zero_le _) hgt).mp hba), ?_⟩
        ext x; simp [Fin.ext_iff, or_comm]
  -- Upper bound on H.filter (card = 3) via allowed triples
  let allowedList := allTriples8.filter fun t =>
    !(hasDisjointPair (forcedMasks E) (tripleMask t.1 t.2.1 t.2.2))
  let tripleOfNat : (ℕ × ℕ × ℕ) → Finset (Fin 8) := fun t =>
    if h : t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8 then
      {⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩, ⟨t.2.2, h.2.2⟩}
    else ∅
  have hsub3 : (H.filter fun e => e.card = 3) ⊆ (allowedList.map tripleOfNat).toFinset := by
    intro e he
    obtain ⟨heH, hce⟩ := Finset.mem_filter.mp he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hce
    have hsort3 : ∃ x y z : Fin 8, x < y ∧ y < z ∧
        ({a, b, c} : Finset (Fin 8)) = {x, y, z} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, h1, h3, rfl⟩
      · exact ⟨a, c, b, h2, h3, by ext w; simp [or_comm]⟩
      · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
      · exact ⟨c, a, b, h2, h1, by ext w; simp [or_comm, or_left_comm]⟩
      · exact ⟨b, a, c, h1, h2, by ext w; simp [or_left_comm]⟩
      · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
      · exact ⟨b, c, a, h3, h2, by ext w; simp [or_comm, or_left_comm]⟩
      · exact ⟨c, b, a, h3, h1, by ext w; simp [or_comm, or_left_comm]⟩
    obtain ⟨x, y, z, hxy, hyz, heq⟩ := hsort3
    have hno_dp := no_disjoint_pair_of_no_matching H hup hno E hE_rng
      (fun u v huv hp => (hE_iff u v (Nat.zero_le _) huv).mpr hp) heH
    rw [heq, tripleMask_eq] at hno_dp
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(x.val, y.val, z.val), ?_, ?_⟩
    · simp only [allowedList, List.mem_filter, mem_allTriples8, hno_dp, Bool.not_false, and_true]
      exact ⟨hxy, hyz, z.isLt⟩
    · simp only [tripleOfNat, x.isLt, y.isLt, z.isLt, and_self, ↓reduceDIte]
      exact heq.symm
  have hcard3 : (H.filter fun e => e.card = 3).card ≤ allowedList.length := by
    calc (H.filter fun e => e.card = 3).card
        ≤ (allowedList.map tripleOfNat).toFinset.card := Finset.card_le_card hsub3
      _ ≤ (allowedList.map tripleOfNat).length := List.toFinset_card_le _
      _ = allowedList.length := List.length_map _
  -- Invoke the kernel-certified profile check on E
  have hchk := List.all_eq_true.mp all_profiles_ok E hE_enum
  have hlen10 : ¬ E.length < 10 := by omega
  have hnodt := no_disjoint_triple_of_no_matching H hup hno E hE_rng
    (fun a b hab hp => (hE_iff a b (Nat.zero_le _) hab).mpr hp)
  simp only [checkProfile, hlen10, ↓reduceIte, hnodt, Bool.false_eq_true, decide_eq_true_eq] at hchk
  change 2 * E.length + allowedList.length ≤ 64 at hchk
  omega

end OMA.P_Erdos1020_k3

theorem result :
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro N t htlo htup hcross hfirst B G hB hsize hshift hup hno hmass
  have ht : t = 10 := by
    have h9 : t ≠ 9 := by
      intro h
      subst h
      norm_num [Nat.choose] at hcross
    omega
  subst ht
  have hB8 : B.card = 8 := hB
  rw [hB8] at hmass ⊢
  have hmass10 : 10 ≤ (G.filter fun e => e.card = 2).card := by
    norm_num [Nat.choose] at hmass
    omega
  -- Order isomorphism Fin 8 ≃o B
  let φ : Fin 8 ≃o B := B.orderIsoOfFin hB8
  let f : Fin 8 ↪ Fin N := ⟨fun x => (φ x).val, fun x y hxy =>
    φ.injective (Subtype.ext hxy)⟩
  have hf_strict : StrictMono f := fun x y hxy => φ.strictMono hxy
  have hf_mem : ∀ x : Fin 8, f x ∈ B := fun x => (φ x).property
  have hf_surj : ∀ v ∈ B, ∃ x : Fin 8, f x = v := fun v hv =>
    ⟨φ.symm ⟨v, hv⟩, by change (φ (φ.symm ⟨v, hv⟩)).val = v; simp⟩
  let H : Finset (Finset (Fin 8)) := Finset.univ.filter fun e => e.map f ∈ G
  have hmemH : ∀ e : Finset (Fin 8), e ∈ H ↔ e.map f ∈ G := by
    intro e; simp [H]
  have hpre : ∀ e ∈ G, ∃ e' : Finset (Fin 8), e'.map f = e := by
    intro e he
    have hsub := (hsize e he).1
    refine ⟨Finset.univ.filter fun x => f x ∈ e, ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hv
      obtain ⟨x, rfl⟩ := hf_surj v (hsub hv)
      exact ⟨x, hv, rfl⟩
  have hcard_eq : ∀ k : ℕ, (H.filter fun e => e.card = k).card =
      (G.filter fun e => e.card = k).card := by
    intro k
    refine Finset.card_bij (fun e _ => e.map f) ?_ ?_ ?_
    · intro e he
      obtain ⟨heH, hck⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(hmemH e).mp heH, by rw [Finset.card_map, hck]⟩
    · intro e₁ _ e₂ _ heq
      exact Finset.map_injective f heq
    · intro e he
      obtain ⟨heG, hck⟩ := Finset.mem_filter.mp he
      obtain ⟨e', rfl⟩ := hpre e heG
      exact ⟨e', Finset.mem_filter.mpr ⟨(hmemH e').mpr heG, by rwa [Finset.card_map] at hck⟩, rfl⟩
  have hH_shift : ∀ e ∈ H, ∀ i j : Fin 8, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ H := by
    intro e he i j hij hj hi
    rw [hmemH] at he ⊢
    have hsh := hshift (e.map f) he (f i) (f j) (hf_mem i) (hf_strict hij)
      (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      (fun h => hi (let ⟨x, hx, hfx⟩ := Finset.mem_map.mp h; (f.injective hfx) ▸ hx))
    have heq : (insert i (e.erase j)).map f = insert (f i) ((e.map f).erase (f j)) := by
      ext v
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl | ⟨hxj, hxe⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hxj (f.injective h), ⟨x, hxe, rfl⟩⟩
      · rintro (rfl | ⟨hvj, x, hxe, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨fun h => hvj (congrArg f h), hxe⟩, rfl⟩
    rwa [heq]
  have hH_up : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H := by
    intro e he hlt i hi
    rw [hmemH] at he ⊢
    have hu := hup (e.map f) he (by rwa [Finset.card_map]) (f i) (hf_mem i)
      (fun h => hi (let ⟨x, hx, hfx⟩ := Finset.mem_map.mp h; (f.injective hfx) ▸ hx))
    rwa [Finset.map_insert]
  have hH_no : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃ := by
    rintro ⟨e₁, e₂, e₃, h1, h2, h3, d12, d13, d23⟩
    apply hno
    have hm1 : e₁.map f ∈ G := (hmemH e₁).mp h1
    have hm2 : e₂.map f ∈ G := (hmemH e₂).mp h2
    have hm3 : e₃.map f ∈ G := (hmemH e₃).mp h3
    have hdm : ∀ {s t : Finset (Fin 8)}, Disjoint s t → Disjoint (s.map f) (t.map f) := by
      intro s t hst
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hv2
      exact Finset.disjoint_left.mp hst hx ((f.injective hxy) ▸ hy)
    have hd12 : Disjoint (e₁.map f) (e₂.map f) := hdm d12
    have hd13 : Disjoint (e₁.map f) (e₃.map f) := hdm d13
    have hd23 : Disjoint (e₂.map f) (e₃.map f) := hdm d23
    have hne1 : (e₁.map f).Nonempty := Finset.card_pos.mp (by have := (hsize _ hm1).2.1; omega)
    have hne2 : (e₂.map f).Nonempty := Finset.card_pos.mp (by have := (hsize _ hm2).2.1; omega)
    have hne12 : e₁.map f ≠ e₂.map f := fun h => by
      rw [h] at hd12; exact hne2.ne_empty (Disjoint.eq_bot_of_self hd12)
    have hne13 : e₁.map f ≠ e₃.map f := fun h => by
      rw [h] at hd13; exact hne1.ne_empty (Disjoint.eq_bot_of_self (h ▸ hd13))
    have hne23 : e₂.map f ≠ e₃.map f := fun h => by
      rw [h] at hd23; exact hne2.ne_empty (Disjoint.eq_bot_of_self (h ▸ hd23))
    refine ⟨{e₁.map f, e₂.map f, e₃.map f}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp [hne12, hne13]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact (hxy rfl).elim
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
      · exact (hxy rfl).elim
  have hbound := OMA.P_Erdos1020_k3.fin8_bound H hH_shift hH_up hH_no (by rw [hcard_eq 2]; exact hmass10)
  rw [hcard_eq 2, hcard_eq 3] at hbound
  have hsum : (∑ edge ∈ G, (10 - 8).choose (3 - edge.card)) =
      2 * (G.filter fun e => e.card = 2).card + (G.filter fun e => e.card = 3).card := by
    have hpart : G = (G.filter fun e => e.card = 2) ∪ (G.filter fun e => e.card = 3) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        have hc := (hsize e he).2
        have : e.card = 2 ∨ e.card = 3 := by omega
        rcases this with h2 | h3
        · exact Or.inl ⟨he, h2⟩
        · exact Or.inr ⟨he, h3⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint (G.filter fun e => e.card = 2) (G.filter fun e => e.card = 3) := by
      rw [Finset.disjoint_left]
      intro e h2 h3
      have := (Finset.mem_filter.mp h2).2
      have := (Finset.mem_filter.mp h3).2
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have s2 : (∑ edge ∈ G.filter (fun e => e.card = 2), (10 - 8).choose (3 - edge.card)) =
        2 * (G.filter fun e => e.card = 2).card := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]]
      simp [Nat.mul_comm]
    have s3 : (∑ edge ∈ G.filter (fun e => e.card = 3), (10 - 8).choose (3 - edge.card)) =
        (G.filter fun e => e.card = 3).card := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]]
      simp
    rw [s2, s3]
  rw [hsum]
  have hrhs : (10 : ℕ).choose 3 - (10 - (3 - 1)).choose 3 = 64 := by decide
  omega

end Child0

namespace Child1

open Finset

namespace Erdos1020H2Proof

private def hasEdge (rs : List ℕ) (i j : ℕ) : Bool :=
  decide (i < j) && decide (j ≤ rs.getD i 0)

private def allPairs : List (ℕ × ℕ) :=
  (List.range 11).flatMap fun i =>
    ((List.range 11).filter fun j => decide (i < j)).map fun j => (i, j)

private def allTriples : List (ℕ × ℕ × ℕ) :=
  (List.range 11).flatMap fun a =>
    ((List.range 11).filter fun b => decide (a < b)).flatMap fun b =>
      ((List.range 11).filter fun c => decide (b < c)).map fun c => (a, b, c)

private def pairCount (rs : List ℕ) : ℕ :=
  (allPairs.filter fun p => hasEdge rs p.1 p.2).length

private def has4Match (rs : List ℕ) : Bool :=
  hasEdge rs 0 7 && hasEdge rs 1 6 && hasEdge rs 2 5 && hasEdge rs 3 4

private def has3MatchRem (rs : List ℕ) (a b c : ℕ) : Bool :=
  let rem := (List.range 11).filter fun x => x != a && x != b && x != c
  hasEdge rs (rem.getD 0 0) (rem.getD 5 0) &&
    hasEdge rs (rem.getD 1 0) (rem.getD 4 0) &&
    hasEdge rs (rem.getD 2 0) (rem.getD 3 0)

private def simpleAllowed (rs : List ℕ) : ℕ :=
  (allTriples.filter fun t => !has3MatchRem rs t.1 t.2.1 t.2.2).length

private def idxTriples8 : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter fun j => decide (i < j)).flatMap fun j =>
      ((List.range 8).filter fun k => decide (j < k)).map fun k => (i, j, k)

private def goodShiftedWitness (rs : List ℕ) (rem : List ℕ) (a b c : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let x := rem.getD t.1 0
  let y := rem.getD t.2.1 0
  let z := rem.getD t.2.2 0
  if decide (x ≤ a) && decide (y ≤ b) && decide (z ≤ c) then
    let rem2 := rem.filter fun w => w != x && w != y && w != z
    hasEdge rs (rem2.getD 0 0) (rem2.getD 3 0) && hasEdge rs (rem2.getD 1 0) (rem2.getD 2 0)
  else
    false

private def hasShifted2PairRem (rs : List ℕ) (a b c : ℕ) : Bool :=
  let rem := (List.range 11).filter fun x => x != a && x != b && x != c
  idxTriples8.any (goodShiftedWitness rs rem a b c)

private def shiftedAllowed (rs : List ℕ) : ℕ :=
  (allTriples.filter fun t =>
    !has3MatchRem rs t.1 t.2.1 t.2.2 && !hasShifted2PairRem rs t.1 t.2.1 t.2.2).length

private def specialRS : List ℕ := [6, 6, 6, 3, 4, 5, 6, 7, 8, 9]

private def checkOne (rs : List ℕ) : Bool :=
  if pairCount rs < 15 then true
  else if has4Match rs then true
  else if 2 * pairCount rs + simpleAllowed rs ≤ 166 then true
  else if rs == specialRS then decide (2 * pairCount rs + simpleAllowed rs ≤ 167)
  else decide (2 * pairCount rs + shiftedAllowed rs ≤ 166)

private def enumR : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | d + 1, i, prevR =>
    let rest0 := (enumR d (i + 1) i).map (i :: ·)
    let restPos := ((List.range (prevR + 1)).filter fun r => decide (i < r)).flatMap fun r =>
      (enumR d (i + 1) r).map (r :: ·)
    rest0 ++ restPos

private lemma checkAll_true : (enumR 10 0 10).all checkOne = true := by
  decide +kernel

private lemma allPairs_nodup : allPairs.Nodup := by decide +kernel
private lemma allPairs_lt : ∀ q ∈ allPairs, q.1 < 11 ∧ q.2 < 11 ∧ q.1 < q.2 := by decide +kernel
private lemma allPairs_mem (a b : ℕ) (ha : a < 11) (hb : b < 11) (hab : a < b) :
    (a, b) ∈ allPairs := by
  unfold allPairs
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
    List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true hab⟩, rfl⟩⟩

private lemma allTriples_nodup : allTriples.Nodup := by decide +kernel
private lemma allTriples_mem (a b c : ℕ) (ha : a < 11) (hb : b < 11) (hc : c < 11)
    (hab : a < b) (hbc : b < c) : (a, b, c) ∈ allTriples := by
  unfold allTriples
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
    List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true hab⟩,
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc, decide_eq_true hbc⟩, rfl⟩⟩⟩

private lemma idxTriples8_lt : ∀ t ∈ idxTriples8, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 8 := by
  decide +kernel

private lemma special_triples_ok :
    hasEdge specialRS 0 1 = true ∧
    !has3MatchRem specialRS 2 7 8 = true ∧
    !has3MatchRem specialRS 3 4 9 = true ∧
    !has3MatchRem specialRS 5 6 10 = true := by
  decide +kernel

private lemma mem_enumR_aux (r : ℕ → ℕ)
    (hlo : ∀ i < 10, i ≤ r i)
    (hstep : ∀ i < 9, r (i + 1) = i + 1 ∨ r (i + 1) ≤ r i) :
    ∀ d k, d + k = 10 → ∀ prevR, (k < 10 → r k = k ∨ r k ≤ prevR) →
      ((List.range d).map fun j => r (k + j)) ∈ enumR d k prevR := by
  intro d
  induction d with
  | zero =>
    intro k _ prevR _
    simp [enumR]
  | succ d ih =>
    intro k hdk prevR hprev
    have hklt : k < 10 := by omega
    have hmap : ((List.range (d + 1)).map fun j => r (k + j)) =
        r k :: ((List.range d).map fun j => r ((k + 1) + j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      dsimp only [Function.comp_apply]
      congr 1
      omega
    rw [hmap]
    simp only [enumR]
    have hnext : k + 1 < 10 → r (k + 1) = k + 1 ∨ r (k + 1) ≤ r k := fun h =>
      hstep k (by omega)
    have hrec := ih (k + 1) (by omega) (r k) hnext
    rcases hprev hklt with heq | hle
    · apply List.mem_append_left
      rw [heq] at hrec ⊢
      exact List.mem_map.mpr ⟨_, hrec, rfl⟩
    · rcases Nat.eq_or_lt_of_le (hlo k hklt) with heq | hgt
      · apply List.mem_append_left
        rw [← heq] at hrec ⊢
        exact List.mem_map.mpr ⟨_, hrec, rfl⟩
      · apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨r k, ?_, List.mem_map.mpr ⟨_, hrec, rfl⟩⟩
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, hgt⟩

private lemma pair4_card {α : Type*} [DecidableEq α] {w x y z : α}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({w, x, y, z} : Finset α).card = 4 := by
  rw [card_insert_of_notMem (by simp [hwx, hwy, hwz]),
    card_insert_of_notMem (by simp [hxy, hxz]),
    card_insert_of_notMem (by simp [hyz]), card_singleton]

private lemma pair3_card {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).card = 3 := by
  rw [card_insert_of_notMem (by simp [hxy, hxz]), card_insert_of_notMem (by simp [hyz]),
    card_singleton]

private lemma pair2_card {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    ({x, y} : Finset α).card = 2 := by
  rw [card_insert_of_notMem (by simp [hxy]), card_singleton]

private lemma sort_pairwise_lt {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

private lemma mem_rem_lt {a b c x : ℕ} (hx : x ∈ (List.range 11).filter fun y => y != a && y != b && y != c) :
    x < 11 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.and_eq_true,
    bne_iff_ne, bne_iff_ne, bne_iff_ne] at hx
  exact ⟨hx.1, hx.2.1.1, hx.2.1.2, hx.2.2⟩

private lemma rem_props (a b c : ℕ) (ha : a < b) (hb : b < c) (hc : c < 11) :
    let rem := (List.range 11).filter fun x => x != a && x != b && x != c
    rem.length = 8 ∧ rem.Nodup ∧ rem.Pairwise (· < ·) ∧
      (∀ x ∈ rem, x < 11 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  have hall : ∀ x < 11, ∀ y < 11, ∀ z < 11, x < y → y < z →
      ((List.range 11).filter fun w => w != x && w != y && w != z).length = 8 := by
    decide +kernel
  refine ⟨hall a (by omega) b (by omega) c hc ha hb, (List.nodup_range).filter _,
    (List.pairwise_lt_range).filter _, fun x hx => mem_rem_lt hx⟩

private lemma rem2_props (rem : List ℕ) (hlen : rem.length = 8) (hnd : rem.Nodup)
    (x y z : ℕ) (hx : x ∈ rem) (hy : y ∈ rem) (hz : z ∈ rem)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let rem2 := rem.filter fun w => w != x && w != y && w != z
    rem2.length = 5 ∧ rem2.Nodup ∧
      (∀ w ∈ rem2, w ∈ rem ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z) := by
  have hmem_prop : ∀ w ∈ rem.filter (fun w => w != x && w != y && w != z),
      w ∈ rem ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro w hw
    rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true,
      bne_iff_ne, bne_iff_ne, bne_iff_ne] at hw
    exact ⟨hw.1, hw.2.1.1, hw.2.1.2, hw.2.2⟩
  have hnd2 : (rem.filter fun w => w != x && w != y && w != z).Nodup := hnd.filter _
  have hcard : (rem.filter fun w => w != x && w != y && w != z).length = 5 := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 := List.toFinset_card_of_nodup hnd2
    have heq_fs : (rem.filter fun w => w != x && w != y && w != z).toFinset =
        rem.toFinset \ {x, y, z} := by
      ext w
      simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.and_eq_true,
        bne_iff_ne, bne_iff_ne, bne_iff_ne, mem_sdiff, mem_insert, mem_singleton, not_or]
      tauto
    have hsub : ({x, y, z} : Finset ℕ) ⊆ rem.toFinset := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl <;> assumption
    rw [heq_fs, card_sdiff_of_subset hsub, h1, hlen, pair3_card hxy hxz hyz] at h2
    omega
  exact ⟨hcard, hnd2, hmem_prop⟩

private lemma disjoint_finset_of_ne {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≠ y) : Disjoint A B := by
  rw [disjoint_left]
  intro z hzA hzB
  exact h z hzA z hzB rfl

private lemma ne_of_disjoint_nonempty {α : Type*} [DecidableEq α] {A B : Finset α}
    (hd : Disjoint A B) (hA : A.Nonempty) : A ≠ B := by
  intro heq
  subst heq
  obtain ⟨x, hx⟩ := hA
  exact Finset.disjoint_left.mp hd hx hx

private lemma matching4_of_edges {α : Type*} [DecidableEq α] {G : Finset (Finset α)}
    {e1 e2 e3 e4 : Finset α}
    (h1 : e1 ∈ G) (h2 : e2 ∈ G) (h3 : e3 ∈ G) (h4 : e4 ∈ G)
    (hne1 : e1.Nonempty) (hne2 : e2.Nonempty) (hne3 : e3.Nonempty)
    (d12 : Disjoint e1 e2) (d13 : Disjoint e1 e3) (d14 : Disjoint e1 e4)
    (d23 : Disjoint e2 e3) (d24 : Disjoint e2 e4) (d34 : Disjoint e3 e4) :
    G.HasHypergraphMatching 4 := by
  refine ⟨{e1, e2, e3, e4}, ?_,
    pair4_card (ne_of_disjoint_nonempty d12 hne1) (ne_of_disjoint_nonempty d13 hne1)
      (ne_of_disjoint_nonempty d14 hne1) (ne_of_disjoint_nonempty d23 hne2)
      (ne_of_disjoint_nonempty d24 hne2) (ne_of_disjoint_nonempty d34 hne3), ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact d12
    · exact d13
    · exact d14
    · exact d12.symm
    · exact (hxy rfl).elim
    · exact d23
    · exact d24
    · exact d13.symm
    · exact d23.symm
    · exact (hxy rfl).elim
    · exact d34
    · exact d14.symm
    · exact d24.symm
    · exact d34.symm
    · exact (hxy rfl).elim

theorem main_proof : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro N t htlo htup hcross _ B G hB hsize hshift _ hno hmass
  classical
  have ht : t = 13 := by
    have hcases : t = 12 ∨ t = 13 := by omega
    rcases hcases with rfl | rfl
    · exact absurd hcross (by decide)
    · rfl
  subst ht
  have hB11 : B.card = 11 := by omega
  have hG2_ge : 15 ≤ (G.filter fun e => e.card = 2).card := by
    have h1 : (13 : ℕ).choose 3 - (13 - (4 - 1)).choose 3 = 166 := by decide
    have h2 : (3 * 4 - 4).choose 2 = 28 := by decide
    have h3 : (3 * 4 - 1).choose 3 = 165 := by decide
    rw [h1, h2, h3, hB11] at hmass
    omega
  have htarget : (13 : ℕ).choose 3 - (13 - (4 - 1)).choose 3 = 166 := by decide
  rw [htarget, hB11]
  have hsum_eq : (∑ edge ∈ G, (13 - 11).choose (3 - edge.card)) =
      2 * (G.filter fun e => e.card = 2).card + (G.filter fun e => e.card = 3).card := by
    have hpart : G = (G.filter fun e => e.card = 2) ∪ (G.filter fun e => e.card = 3) := by
      ext e
      simp only [mem_union, mem_filter]
      constructor
      · intro he
        have hs := hsize e he
        rcases (show e.card = 2 ∨ e.card = 3 by omega) with h2 | h3
        · exact Or.inl ⟨he, h2⟩
        · exact Or.inr ⟨he, h3⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint (G.filter fun e => e.card = 2) (G.filter fun e => e.card = 3) := by
      rw [disjoint_left]
      intro e h2 h3
      simp only [mem_filter] at h2 h3
      omega
    conv_lhs => rw [hpart, sum_union hdisj]
    have hs2 : ∑ edge ∈ G.filter (fun e => e.card = 2), (13 - 11).choose (3 - edge.card) =
        2 * (G.filter fun e => e.card = 2).card := by
      rw [sum_congr rfl (fun e he => (by
        have h2 := (mem_filter.mp he).2
        rw [h2]; decide : (13 - 11).choose (3 - e.card) = 2))]
      simp [mul_comm]
    have hs3 : ∑ edge ∈ G.filter (fun e => e.card = 3), (13 - 11).choose (3 - edge.card) =
        (G.filter fun e => e.card = 3).card := by
      rw [sum_congr rfl (fun e he => (by
        have h3 := (mem_filter.mp he).2
        rw [h3]; decide : (13 - 11).choose (3 - e.card) = 1))]
      simp
    rw [hs2, hs3]
  rw [hsum_eq]
  -- Order embedding f : Fin 11 ↪o Fin N
  let f : Fin 11 ↪o Fin N := B.orderEmbOfFin hB11
  have hf_mem (i : Fin 11) : f i ∈ B := B.orderEmbOfFin_mem hB11 i
  have hf_lt {i j : Fin 11} (h : i < j) : f i < f j := f.strictMono h
  have hf_inj : Function.Injective f := f.injective
  let fNat (k : ℕ) : Fin N := f ⟨k % 11, Nat.mod_lt k (by decide)⟩
  have hfNat_eq (i : Fin 11) : fNat i.val = f i := by
    simp [fNat, Nat.mod_eq_of_lt i.isLt]
  have hfNat_mem (k : ℕ) : fNat k ∈ B := hf_mem _
  have hfNat_lt {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i < j) : fNat i < fNat j := by
    have : (⟨i % 11, Nat.mod_lt i (by decide)⟩ : Fin 11) < ⟨j % 11, Nat.mod_lt j (by decide)⟩ := by
      simp [Fin.lt_def, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hij]
    exact hf_lt this
  have hfNat_ne {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : fNat i ≠ fNat j := by
    intro h
    have heq := hf_inj h
    have hv := congrArg Fin.val heq
    simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact hij hv
  -- Shifted triple monotonicity: {a,b,c} ∈ G and (x,y,z) ≤ (a,b,c) => {x,y,z} ∈ G
  have hshift_triple {a b c x y z : ℕ} (ha : a < b) (hb : b < c) (hc : c < 11)
      (hx : x < y) (hy : y < z) (hz : z < 11)
      (hxa : x ≤ a) (hyb : y ≤ b) (hzc : z ≤ c)
      (hG : ({fNat a, fNat b, fNat c} : Finset (Fin N)) ∈ G) :
      ({fNat x, fNat y, fNat z} : Finset (Fin N)) ∈ G := by
    have hstep1 : ({fNat x, fNat b, fNat c} : Finset (Fin N)) ∈ G := by
      rcases Nat.eq_or_lt_of_le hxa with rfl | hlt
      · exact hG
      · have hsh := hshift {fNat a, fNat b, fNat c} hG (fNat x) (fNat a)
          (hfNat_mem x) (hfNat_lt (by omega) (by omega) hlt) (by simp) (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hfNat_ne (by omega) (by omega) (by omega),
              hfNat_ne (by omega) (by omega) (by omega),
              hfNat_ne (by omega) hc (by omega)⟩)
        have heq : insert (fNat x) (({fNat a, fNat b, fNat c} : Finset (Fin N)).erase (fNat a)) =
            {fNat x, fNat b, fNat c} := by
          ext u; simp only [mem_insert, mem_erase, mem_singleton]
          constructor
          · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
            · exact Or.inl rfl
            · exact (hne rfl).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨hfNat_ne (by omega) (by omega) (by omega), Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨hfNat_ne hc (by omega) (by omega), Or.inr (Or.inr rfl)⟩
        rwa [heq] at hsh
    have hstep2 : ({fNat x, fNat y, fNat c} : Finset (Fin N)) ∈ G := by
      rcases Nat.eq_or_lt_of_le hyb with rfl | hlt
      · exact hstep1
      · have hsh := hshift {fNat x, fNat b, fNat c} hstep1 (fNat y) (fNat b)
          (hfNat_mem y) (hfNat_lt (by omega) (by omega) hlt) (by simp) (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hfNat_ne (by omega) (by omega) (by omega),
              hfNat_ne (by omega) (by omega) (by omega),
              hfNat_ne (by omega) hc (by omega)⟩)
        have heq : insert (fNat y) (({fNat x, fNat b, fNat c} : Finset (Fin N)).erase (fNat b)) =
            {fNat x, fNat y, fNat c} := by
          ext u; simp only [mem_insert, mem_erase, mem_singleton]
          constructor
          · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact (hne rfl).elim
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr ⟨hfNat_ne (by omega) (by omega) (by omega), Or.inl rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hfNat_ne hc (by omega) (by omega), Or.inr (Or.inr rfl)⟩
        rwa [heq] at hsh
    rcases Nat.eq_or_lt_of_le hzc with rfl | hlt
    · exact hstep2
    · have hsh := hshift {fNat x, fNat y, fNat c} hstep2 (fNat z) (fNat c)
        (hfNat_mem z) (hfNat_lt hz hc hlt) (by simp) (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hfNat_ne hz (by omega) (by omega),
            hfNat_ne hz (by omega) (by omega),
            hfNat_ne hz hc (by omega)⟩)
      have heq : insert (fNat z) (({fNat x, fNat y, fNat c} : Finset (Fin N)).erase (fNat c)) =
          {fNat x, fNat y, fNat z} := by
        ext u; simp only [mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hne rfl).elim
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨hfNat_ne (by omega) hc (by omega), Or.inl rfl⟩
          · exact Or.inr ⟨hfNat_ne (by omega) hc (by omega), Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
      rwa [heq] at hsh
  -- Define staircase r i
  let r (i : ℕ) : ℕ :=
    ((List.range 11).filter fun j => decide (i < j ∧ ({fNat i, fNat j} : Finset (Fin N)) ∈ G)).foldl max i
  have hr_ge (i : ℕ) : i ≤ r i := by
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc := by
      intro l; induction l with
      | nil => intro acc; exact le_rfl
      | cons x xs ih => intro acc; exact (le_max_left acc x).trans (ih _)
    exact hfold _ i
  have hr_le_of_mem {i j : ℕ} (hj : j < 11) (hij : i < j)
      (hmem : ({fNat i, fNat j} : Finset (Fin N)) ∈ G) : j ≤ r i := by
    have hfold : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → x ≤ l.foldl max acc := by
      intro l; induction l with
      | nil => intro _ _ hx; simp at hx
      | cons a xs ih =>
        intro acc x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxs
        · have hge : ∀ (ys : List ℕ) (m : ℕ), m ≤ ys.foldl max m := by
            intro ys; induction ys with
            | nil => intro m; exact le_rfl
            | cons y ys' ihy => intro m; exact (le_max_left m y).trans (ihy _)
          exact (le_max_right acc x).trans (hge xs _)
        · exact ih _ x hxs
    apply hfold
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hj, hij, hmem⟩
  have hr_mem_or_eq (i : ℕ) :
      r i = i ∨ (r i < 11 ∧ i < r i ∧ ({fNat i, fNat (r i)} : Finset (Fin N)) ∈ G) := by
    have hfold : ∀ (l : List ℕ) (acc : ℕ), l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
      intro l; induction l with
      | nil => intro acc; exact Or.inl rfl
      | cons y ys ih =>
        intro acc
        simp only [List.foldl_cons]
        rcases ih (max acc y) with h1 | h2
        · rw [h1]
          rcases le_total acc y with h | h
          · rw [max_eq_right h]; exact Or.inr (by simp)
          · rw [max_eq_left h]; exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem y h2)
    rcases hfold _ i with heq | hmem
    · exact Or.inl heq
    · rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
      exact Or.inr hmem
  have hr_hi (i : ℕ) (hi : i < 10) : r i ≤ 10 := by
    rcases hr_mem_or_eq i with heq | ⟨hlt, _, _⟩ <;> omega
  have hedge_iff {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i < j) :
      ({fNat i, fNat j} : Finset (Fin N)) ∈ G ↔ j ≤ r i := by
    constructor
    · exact fun h => hr_le_of_mem hj hij h
    · intro hle
      rcases hr_mem_or_eq i with heq | ⟨hrlt, _, hrmem⟩
      · omega
      · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · exact hrmem
        · have hsh := hshift {fNat i, fNat (r i)} hrmem (fNat j) (fNat (r i))
            (hfNat_mem j) (hfNat_lt hj hrlt hlt) (by simp) (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hfNat_ne hj hi (by omega), hfNat_ne hj hrlt (by omega)⟩)
          have heq_set : insert (fNat j) (({fNat i, fNat (r i)} : Finset (Fin N)).erase (fNat (r i))) =
              {fNat i, fNat j} := by
            ext x; simp only [mem_insert, mem_erase, mem_singleton]
            constructor
            · rintro (rfl | ⟨hne, rfl | rfl⟩)
              · exact Or.inr rfl
              · exact Or.inl rfl
              · exact (hne rfl).elim
            · rintro (rfl | rfl)
              · exact Or.inr ⟨hfNat_ne hi hrlt (by omega), Or.inl rfl⟩
              · exact Or.inl rfl
          rwa [heq_set] at hsh
  have hr_step (i : ℕ) (hi : i < 9) : r (i + 1) = i + 1 ∨ r (i + 1) ≤ r i := by
    rcases hr_mem_or_eq (i + 1) with heq | ⟨hrlt, hgt, hrmem⟩
    · exact Or.inl heq
    · right
      have hsh := hshift {fNat (i + 1), fNat (r (i + 1))} hrmem (fNat i) (fNat (i + 1))
        (hfNat_mem i) (hfNat_lt (by omega) (by omega) (by omega)) (by simp) (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hfNat_ne (by omega) (by omega) (by omega), hfNat_ne (by omega) hrlt (by omega)⟩)
      have heq_set : insert (fNat i) (({fNat (i + 1), fNat (r (i + 1))} : Finset (Fin N)).erase (fNat (i + 1))) =
          {fNat i, fNat (r (i + 1))} := by
        ext x; simp only [mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl⟩)
          · exact Or.inl rfl
          · exact (hne rfl).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hfNat_ne hrlt (by omega) (by omega), Or.inr rfl⟩
      rw [heq_set] at hsh
      exact hr_le_of_mem hrlt (by omega) hsh
  let rs : List ℕ := (List.range 10).map r
  have hrs_mem : rs ∈ enumR 10 0 10 := by
    have h0 := mem_enumR_aux r (fun i _ => hr_ge i) hr_step 10 0 rfl 10
      (fun _ => Or.inr (hr_hi 0 (by omega)))
    simpa [rs] using h0
  have hcheck : checkOne rs = true := List.all_eq_true.mp checkAll_true rs hrs_mem
  have hrs_getD {i : ℕ} (hi : i < 10) : rs.getD i 0 = r i := by
    have hlen : i < rs.length := by simp [rs, hi]
    rw [List.getD_eq_getElem _ _ hlen]
    simp [rs]
  have hasEdge_iff {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i < j) :
      hasEdge rs i j = true ↔ ({fNat i, fNat j} : Finset (Fin N)) ∈ G := by
    unfold hasEdge
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hrs_getD (by omega)]
    exact ⟨fun h => (hedge_iff hi hj hij).mpr h.2, fun h => ⟨hij, (hedge_iff hi hj hij).mp h⟩⟩
  have hasEdge_lt {i j : ℕ} (h : hasEdge rs i j = true) : i < j := by
    unfold hasEdge at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  -- Pair count equality
  have hG2_eq : (G.filter fun e => e.card = 2).card = pairCount rs := by
    let L := allPairs.filter fun p => hasEdge rs p.1 p.2
    have hL_nodup : L.Nodup := allPairs_nodup.filter _
    have hL_mem : ∀ p ∈ L, p.1 < 11 ∧ p.2 < 11 ∧ p.1 < p.2 ∧ hasEdge rs p.1 p.2 = true := by
      intro p hp
      rw [List.mem_filter] at hp
      have hp_all := allPairs_lt p hp.1
      exact ⟨hp_all.1, hp_all.2.1, hp_all.2.2, hp.2⟩
    have hcard_L : L.toFinset.card = pairCount rs := by
      rw [List.toFinset_card_of_nodup hL_nodup]; rfl
    rw [← hcard_L]
    apply Finset.card_bij (fun (e : Finset (Fin N)) _ =>
      let S := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e)
      let SL := S.sort (· ≤ ·)
      ((SL.getD 0 0).val, (SL.getD 1 0).val))
    · intro e he
      have heG : e ∈ G := (mem_filter.mp he).1
      have he2 : e.card = 2 := (mem_filter.mp he).2
      have heB : e ⊆ B := (hsize e heG).1
      set S := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e)
      have hScard : S.card = 2 := by
        have hmap : S.image f = e := by
          ext x; simp only [mem_image, mem_filter, mem_univ, true_and, S]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => by
            obtain ⟨i, rfl⟩ : x ∈ Set.range f := by
              change x ∈ Set.range (B.orderEmbOfFin hB11); rw [B.range_orderEmbOfFin hB11]; exact heB hx
            exact ⟨i, hx, rfl⟩⟩
        rw [← hmap, card_image_of_injective _ hf_inj] at he2; exact he2
      set SL := S.sort (· ≤ ·)
      have hSLlen : SL.length = 2 := by rw [length_sort, hScard]
      have hSLpw : SL.Pairwise (· < ·) := sort_pairwise_lt S
      rcases List.length_eq_two.mp hSLlen with ⟨i, j, hSLeq⟩
      dsimp only
      change (((SL.getD 0 0).val, (SL.getD 1 0).val) : ℕ × ℕ) ∈ L.toFinset
      rw [hSLeq] at hSLpw ⊢
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true] at hSLpw
      have hij : i.val < j.val := hSLpw.1
      have hiS : i ∈ S := by rw [← mem_sort (r := (· ≤ ·))]; change i ∈ SL; rw [hSLeq]; simp
      have hjS : j ∈ S := by rw [← mem_sort (r := (· ≤ ·))]; change j ∈ SL; rw [hSLeq]; simp
      have he_eq : ({fNat i.val, fNat j.val} : Finset (Fin N)) = e := by
        apply eq_of_subset_of_card_le
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [hfNat_eq]; exact (mem_filter.mp hiS).2
          · rw [hfNat_eq]; exact (mem_filter.mp hjS).2
        · rw [he2, pair2_card (hfNat_ne i.isLt j.isLt (by omega))]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_toFinset, L, List.mem_filter]
      exact ⟨allPairs_mem i.val j.val i.isLt j.isLt hij, (hasEdge_iff i.isLt j.isLt hij).mpr (he_eq.symm ▸ heG)⟩
    · intro e1 he1 e2 he2 heq
      have h1G : e1 ∈ G := (mem_filter.mp he1).1
      have h12 : e1.card = 2 := (mem_filter.mp he1).2
      have h2G : e2 ∈ G := (mem_filter.mp he2).1
      have h22 : e2.card = 2 := (mem_filter.mp he2).2
      have h1B : e1 ⊆ B := (hsize e1 h1G).1
      have h2B : e2 ⊆ B := (hsize e2 h2G).1
      set S1 := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e1)
      set S2 := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e2)
      have hmap1 : S1.image f = e1 := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, S1]
        exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => by
          obtain ⟨i, rfl⟩ : x ∈ Set.range f := by
            change x ∈ Set.range (B.orderEmbOfFin hB11); rw [B.range_orderEmbOfFin hB11]; exact h1B hx
          exact ⟨i, hx, rfl⟩⟩
      have hmap2 : S2.image f = e2 := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, S2]
        exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => by
          obtain ⟨i, rfl⟩ : x ∈ Set.range f := by
            change x ∈ Set.range (B.orderEmbOfFin hB11); rw [B.range_orderEmbOfFin hB11]; exact h2B hx
          exact ⟨i, hx, rfl⟩⟩
      have hS1 : S1.card = 2 := by rw [← hmap1, card_image_of_injective _ hf_inj] at h12; exact h12
      have hS2 : S2.card = 2 := by rw [← hmap2, card_image_of_injective _ hf_inj] at h22; exact h22
      rcases List.length_eq_two.mp (by rw [length_sort, hS1] : (S1.sort (· ≤ ·)).length = 2) with ⟨a0, a1, hL1⟩
      rcases List.length_eq_two.mp (by rw [length_sort, hS2] : (S2.sort (· ≤ ·)).length = 2) with ⟨b0, b1, hL2⟩
      change (((S1.sort (· ≤ ·)).getD 0 0).val, ((S1.sort (· ≤ ·)).getD 1 0).val) =
        (((S2.sort (· ≤ ·)).getD 0 0).val, ((S2.sort (· ≤ ·)).getD 1 0).val) at heq
      rw [hL1, hL2] at heq
      simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq] at heq
      have h0 : a0 = b0 := Fin.ext heq.1
      have h1 : a1 = b1 := Fin.ext heq.2
      have hSeq : S1 = S2 := by
        ext i; rw [← mem_sort (r := (· ≤ ·)), ← mem_sort (r := (· ≤ ·)), hL1, hL2, h0, h1]
      rw [← hmap1, ← hmap2, hSeq]
    · intro p hp
      rw [List.mem_toFinset] at hp
      obtain ⟨hp1, hp2, hp12, hedge⟩ := hL_mem p hp
      have heG : ({fNat p.1, fNat p.2} : Finset (Fin N)) ∈ G := (hasEdge_iff hp1 hp2 hp12).mp hedge
      refine ⟨{fNat p.1, fNat p.2}, mem_filter.mpr ⟨heG, pair2_card (hfNat_ne hp1 hp2 (by omega))⟩, ?_⟩
      set S := (univ : Finset (Fin 11)).filter (fun i => f i ∈ ({fNat p.1, fNat p.2} : Finset (Fin N)))
      have hSeq : S = {⟨p.1, hp1⟩, ⟨p.2, hp2⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, S]
        rw [← hfNat_eq i]
        constructor
        · rintro (h | h)
          · left; apply Fin.ext; by_contra hne; exact hfNat_ne i.isLt hp1 hne h
          · right; apply Fin.ext; by_contra hne; exact hfNat_ne i.isLt hp2 hne h
        · rintro (rfl | rfl) <;> simp
      have hSLlen : (S.sort (· ≤ ·)).length = 2 := by
        rw [length_sort, hSeq, pair2_card (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)]
      have hSLpw : (S.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt S
      rcases List.length_eq_two.mp hSLlen with ⟨a, b, hSLeq⟩
      dsimp only
      change (((S.sort (· ≤ ·)).getD 0 0).val, ((S.sort (· ≤ ·)).getD 1 0).val) = p
      rw [hSLeq] at hSLpw ⊢
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true] at hSLpw
      have haS : a ∈ S := by rw [← mem_sort (r := (· ≤ ·)), hSLeq]; simp
      have hbS : b ∈ S := by rw [← mem_sort (r := (· ≤ ·)), hSLeq]; simp
      rw [hSeq, mem_insert, mem_singleton] at haS hbS
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rcases haS with rfl | rfl <;> rcases hbS with rfl | rfl
      · exact absurd hSLpw.1 (lt_irrefl _)
      · rfl
      · exact absurd hSLpw.1 (by simp [Fin.lt_def]; omega)
      · exact absurd hSLpw.1 (lt_irrefl _)
  -- No 4-matching in pairs
  have hno4 : has4Match rs = false := by
    by_contra h4
    rw [Bool.not_eq_false] at h4
    unfold has4Match at h4
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h4
    have e07 : ({fNat 0, fNat 7} : Finset (Fin N)) ∈ G := (hasEdge_iff (by omega) (by omega) (by omega)).mp h4.1.1.1
    have e16 : ({fNat 1, fNat 6} : Finset (Fin N)) ∈ G := (hasEdge_iff (by omega) (by omega) (by omega)).mp h4.1.1.2
    have e25 : ({fNat 2, fNat 5} : Finset (Fin N)) ∈ G := (hasEdge_iff (by omega) (by omega) (by omega)).mp h4.1.2
    have e34 : ({fNat 3, fNat 4} : Finset (Fin N)) ∈ G := (hasEdge_iff (by omega) (by omega) (by omega)).mp h4.2
    have dpair : ∀ a b c d : ℕ, a < 11 → b < 11 → c < 11 → d < 11 →
        a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        Disjoint ({fNat a, fNat b} : Finset (Fin N)) {fNat c, fNat d} := by
      intro a b c d ha hb hc hd hac had hbc hbd
      apply disjoint_finset_of_ne
      intro u hu v hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hfNat_ne ha hc hac
      · exact hfNat_ne ha hd had
      · exact hfNat_ne hb hc hbc
      · exact hfNat_ne hb hd hbd
    exact hno (matching4_of_edges e07 e16 e25 e34 (by simp) (by simp) (by simp)
      (dpair 0 7 1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (dpair 0 7 2 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (dpair 0 7 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (dpair 1 6 2 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (dpair 1 6 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (dpair 2 5 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  -- Helper: any triple e ∈ G₃ maps to (i0, i1, i2) with has3MatchRem = false AND hasShifted2PairRem = false
  let toTriple (e : Finset (Fin N)) : ℕ × ℕ × ℕ :=
    let S := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e)
    let L := S.sort (· ≤ ·)
    ((L.getD 0 0).val, (L.getD 1 0).val, (L.getD 2 0).val)
  have htoTriple_inj : Set.InjOn toTriple (G.filter fun e => e.card = 3) := by
    intro e1 he1 e2 he2 heq
    have h1G : e1 ∈ G := (mem_filter.mp he1).1
    have h13 : e1.card = 3 := (mem_filter.mp he1).2
    have h2G : e2 ∈ G := (mem_filter.mp he2).1
    have h23 : e2.card = 3 := (mem_filter.mp he2).2
    have h1B : e1 ⊆ B := (hsize e1 h1G).1
    have h2B : e2 ⊆ B := (hsize e2 h2G).1
    set S1 := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e1)
    set S2 := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e2)
    have hmap1 : S1.image f = e1 := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, S1]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => by
        obtain ⟨i, rfl⟩ : x ∈ Set.range f := by
          change x ∈ Set.range (B.orderEmbOfFin hB11); rw [B.range_orderEmbOfFin hB11]; exact h1B hx
        exact ⟨i, hx, rfl⟩⟩
    have hmap2 : S2.image f = e2 := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, S2]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => by
        obtain ⟨i, rfl⟩ : x ∈ Set.range f := by
          change x ∈ Set.range (B.orderEmbOfFin hB11); rw [B.range_orderEmbOfFin hB11]; exact h2B hx
        exact ⟨i, hx, rfl⟩⟩
    have hS1 : S1.card = 3 := by rw [← hmap1, card_image_of_injective _ hf_inj] at h13; exact h13
    have hS2 : S2.card = 3 := by rw [← hmap2, card_image_of_injective _ hf_inj] at h23; exact h23
    rcases List.length_eq_three.mp (by rw [length_sort, hS1] : (S1.sort (· ≤ ·)).length = 3) with ⟨a0, a1, a2, hL1⟩
    rcases List.length_eq_three.mp (by rw [length_sort, hS2] : (S2.sort (· ≤ ·)).length = 3) with ⟨b0, b1, b2, hL2⟩
    change (((S1.sort (· ≤ ·)).getD 0 0).val, ((S1.sort (· ≤ ·)).getD 1 0).val,
        ((S1.sort (· ≤ ·)).getD 2 0).val) =
      (((S2.sort (· ≤ ·)).getD 0 0).val, ((S2.sort (· ≤ ·)).getD 1 0).val,
        ((S2.sort (· ≤ ·)).getD 2 0).val) at heq
    rw [hL1, hL2] at heq
    simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq] at heq
    have h0 : a0 = b0 := Fin.ext heq.1
    have h1 : a1 = b1 := Fin.ext heq.2.1
    have h2 : a2 = b2 := Fin.ext heq.2.2
    have hSeq : S1 = S2 := by
      ext i; rw [← mem_sort (r := (· ≤ ·)), ← mem_sort (r := (· ≤ ·)), hL1, hL2, h0, h1, h2]
    rw [← hmap1, ← hmap2, hSeq]
  have htoTriple_mem : ∀ e ∈ G.filter fun e => e.card = 3,
      let t := toTriple e
      t ∈ allTriples ∧ has3MatchRem rs t.1 t.2.1 t.2.2 = false ∧
        hasShifted2PairRem rs t.1 t.2.1 t.2.2 = false ∧
        e = {fNat t.1, fNat t.2.1, fNat t.2.2} := by
    intro e he
    have heG : e ∈ G := (mem_filter.mp he).1
    have he3 : e.card = 3 := (mem_filter.mp he).2
    have heB : e ⊆ B := (hsize e heG).1
    set S := (univ : Finset (Fin 11)).filter (fun i => f i ∈ e)
    have hScard : S.card = 3 := by
      have hmap : S.image f = e := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, S]
        exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => by
          obtain ⟨i, rfl⟩ : x ∈ Set.range f := by
            change x ∈ Set.range (B.orderEmbOfFin hB11); rw [B.range_orderEmbOfFin hB11]; exact heB hx
          exact ⟨i, hx, rfl⟩⟩
      rw [← hmap, card_image_of_injective _ hf_inj] at he3; exact he3
    set L := S.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [length_sort, hScard]
    have hLpw : L.Pairwise (· < ·) := sort_pairwise_lt S
    rcases List.length_eq_three.mp hLlen with ⟨i0, i1, i2, hLeq⟩
    have ht_eq : toTriple e = (i0.val, i1.val, i2.val) := by
      change (((L.getD 0 0).val, (L.getD 1 0).val, (L.getD 2 0).val) : ℕ × ℕ × ℕ) = _
      rw [hLeq]; rfl
    rw [hLeq] at hLpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hLpw
    have hi01 : i0.val < i1.val := hLpw.1.1
    have hi12 : i1.val < i2.val := hLpw.2.1
    have hi0S : i0 ∈ S := by rw [← mem_sort (r := (· ≤ ·))]; change i0 ∈ L; rw [hLeq]; simp
    have hi1S : i1 ∈ S := by rw [← mem_sort (r := (· ≤ ·))]; change i1 ∈ L; rw [hLeq]; simp
    have hi2S : i2 ∈ S := by rw [← mem_sort (r := (· ≤ ·))]; change i2 ∈ L; rw [hLeq]; simp
    have he_eq : ({fNat i0.val, fNat i1.val, fNat i2.val} : Finset (Fin N)) = e := by
      apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hfNat_eq]; exact (mem_filter.mp hi0S).2
        · rw [hfNat_eq]; exact (mem_filter.mp hi1S).2
        · rw [hfNat_eq]; exact (mem_filter.mp hi2S).2
      · rw [he3, pair3_card (hfNat_ne i0.isLt i1.isLt (by omega))
          (hfNat_ne i0.isLt i2.isLt (by omega)) (hfNat_ne i1.isLt i2.isLt (by omega))]
    set rem := (List.range 11).filter fun x => x != i0.val && x != i1.val && x != i2.val
    obtain ⟨hrem_len, hrem_nd, hrem_pw, hrem_prop⟩ := rem_props i0.val i1.val i2.val hi01 hi12 i2.isLt
    change rem.length = 8 at hrem_len
    change rem.Nodup at hrem_nd
    change rem.Pairwise (· < ·) at hrem_pw
    change ∀ x ∈ rem, x < 11 ∧ x ≠ i0.val ∧ x ≠ i1.val ∧ x ≠ i2.val at hrem_prop
    have hrem_get : ∀ k (hk : k < 8), rem.getD k 0 ∈ rem := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hrem_ne : ∀ k1 k2 (h1 : k1 < 8) (h2 : k2 < 8), k1 ≠ k2 →
        rem.getD k1 0 ≠ rem.getD k2 0 := by
      intro k1 k2 h1 h2 hne heq_r
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_r
      exact hne ((List.Nodup.getElem_inj_iff hrem_nd).mp heq_r)
    have hrem_lt_of_idx : ∀ k1 k2 (h1 : k1 < 8) (h2 : k2 < 8), k1 < k2 →
        rem.getD k1 0 < rem.getD k2 0 := by
      intro k1 k2 h1 h2 hlt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp hrem_pw k1 k2 (by omega) (by omega) hlt
    have dpair : ∀ a b c d : ℕ, a < 11 → b < 11 → c < 11 → d < 11 →
        a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        Disjoint ({fNat a, fNat b} : Finset (Fin N)) {fNat c, fNat d} := by
      intro a b c d ha hb hc hd hac had hbc hbd
      apply disjoint_finset_of_ne
      intro u hu v hv; simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hfNat_ne ha hc hac
      · exact hfNat_ne ha hd had
      · exact hfNat_ne hb hc hbc
      · exact hfNat_ne hb hd hbd
    have dtriple_pair : ∀ a b c u v : ℕ, a < 11 → b < 11 → c < 11 → u < 11 → v < 11 →
        u ≠ a → u ≠ b → u ≠ c → v ≠ a → v ≠ b → v ≠ c →
        Disjoint ({fNat a, fNat b, fNat c} : Finset (Fin N)) {fNat u, fNat v} := by
      intro a b c u v ha hb hc hu hv hua hub huc hva hvb hvc
      apply disjoint_finset_of_ne
      intro x hx y hy; simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl
      · exact hfNat_ne ha hu (Ne.symm hua)
      · exact hfNat_ne ha hv (Ne.symm hva)
      · exact hfNat_ne hb hu (Ne.symm hub)
      · exact hfNat_ne hb hv (Ne.symm hvb)
      · exact hfNat_ne hc hu (Ne.symm huc)
      · exact hfNat_ne hc hv (Ne.symm hvc)
    have hno_rem3 : has3MatchRem rs i0.val i1.val i2.val = false := by
      by_contra hrem
      rw [Bool.not_eq_false] at hrem
      unfold has3MatchRem at hrem
      rw [Bool.and_eq_true, Bool.and_eq_true] at hrem
      set r0 := rem.getD 0 0; set r1 := rem.getD 1 0; set r2 := rem.getD 2 0
      set r3 := rem.getD 3 0; set r4 := rem.getD 4 0; set r5 := rem.getD 5 0
      obtain ⟨hr0_lt, hr0_0, hr0_1, hr0_2⟩ := hrem_prop r0 (hrem_get 0 (by omega))
      obtain ⟨hr1_lt, hr1_0, hr1_1, hr1_2⟩ := hrem_prop r1 (hrem_get 1 (by omega))
      obtain ⟨hr2_lt, hr2_0, hr2_1, hr2_2⟩ := hrem_prop r2 (hrem_get 2 (by omega))
      obtain ⟨hr3_lt, hr3_0, hr3_1, hr3_2⟩ := hrem_prop r3 (hrem_get 3 (by omega))
      obtain ⟨hr4_lt, hr4_0, hr4_1, hr4_2⟩ := hrem_prop r4 (hrem_get 4 (by omega))
      obtain ⟨hr5_lt, hr5_0, hr5_1, hr5_2⟩ := hrem_prop r5 (hrem_get 5 (by omega))
      have heA : ({fNat r0, fNat r5} : Finset (Fin N)) ∈ G := (hasEdge_iff hr0_lt hr5_lt (hasEdge_lt hrem.1.1)).mp hrem.1.1
      have heB' : ({fNat r1, fNat r4} : Finset (Fin N)) ∈ G := (hasEdge_iff hr1_lt hr4_lt (hasEdge_lt hrem.1.2)).mp hrem.1.2
      have heC : ({fNat r2, fNat r3} : Finset (Fin N)) ∈ G := (hasEdge_iff hr2_lt hr3_lt (hasEdge_lt hrem.2)).mp hrem.2
      have heG' : ({fNat i0.val, fNat i1.val, fNat i2.val} : Finset (Fin N)) ∈ G := he_eq.symm ▸ heG
      exact hno (matching4_of_edges heG' heA heB' heC (by simp) (by simp) (by simp)
        (dtriple_pair _ _ _ _ _ i0.isLt i1.isLt i2.isLt hr0_lt hr5_lt hr0_0 hr0_1 hr0_2 hr5_0 hr5_1 hr5_2)
        (dtriple_pair _ _ _ _ _ i0.isLt i1.isLt i2.isLt hr1_lt hr4_lt hr1_0 hr1_1 hr1_2 hr4_0 hr4_1 hr4_2)
        (dtriple_pair _ _ _ _ _ i0.isLt i1.isLt i2.isLt hr2_lt hr3_lt hr2_0 hr2_1 hr2_2 hr3_0 hr3_1 hr3_2)
        (dpair _ _ _ _ hr0_lt hr5_lt hr1_lt hr4_lt
          (hrem_ne 0 1 (by omega) (by omega) (by omega)) (hrem_ne 0 4 (by omega) (by omega) (by omega))
          (hrem_ne 5 1 (by omega) (by omega) (by omega)) (hrem_ne 5 4 (by omega) (by omega) (by omega)))
        (dpair _ _ _ _ hr0_lt hr5_lt hr2_lt hr3_lt
          (hrem_ne 0 2 (by omega) (by omega) (by omega)) (hrem_ne 0 3 (by omega) (by omega) (by omega))
          (hrem_ne 5 2 (by omega) (by omega) (by omega)) (hrem_ne 5 3 (by omega) (by omega) (by omega)))
        (dpair _ _ _ _ hr1_lt hr4_lt hr2_lt hr3_lt
          (hrem_ne 1 2 (by omega) (by omega) (by omega)) (hrem_ne 1 3 (by omega) (by omega) (by omega))
          (hrem_ne 4 2 (by omega) (by omega) (by omega)) (hrem_ne 4 3 (by omega) (by omega) (by omega))))
    have hno_shift2 : hasShifted2PairRem rs i0.val i1.val i2.val = false := by
      by_contra hsh2
      rw [Bool.not_eq_false] at hsh2
      unfold hasShifted2PairRem at hsh2
      rw [List.any_eq_true] at hsh2
      obtain ⟨t, ht_mem, ht_ok⟩ := hsh2
      obtain ⟨ht01, ht12, ht2_8⟩ := idxTriples8_lt t ht_mem
      set x := rem.getD t.1 0
      set y := rem.getD t.2.1 0
      set z := rem.getD t.2.2 0
      have ht_ok' : (if (decide (x ≤ i0.val) && decide (y ≤ i1.val) && decide (z ≤ i2.val)) = true then
          let rem2 := rem.filter fun w => w != x && w != y && w != z
          hasEdge rs (rem2.getD 0 0) (rem2.getD 3 0) && hasEdge rs (rem2.getD 1 0) (rem2.getD 2 0)
        else false) = true := ht_ok
      split_ifs at ht_ok' with hle_xyz
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hle_xyz
      dsimp only at ht_ok'
      rw [Bool.and_eq_true] at ht_ok'
      have hx_mem : x ∈ rem := hrem_get t.1 (by omega)
      have hy_mem : y ∈ rem := hrem_get t.2.1 (by omega)
      have hz_mem : z ∈ rem := hrem_get t.2.2 (by omega)
      have hxy : x < y := hrem_lt_of_idx t.1 t.2.1 (by omega) (by omega) ht01
      have hyz : y < z := hrem_lt_of_idx t.2.1 t.2.2 (by omega) (by omega) ht12
      obtain ⟨hx_lt, hx_0, hx_1, hx_2⟩ := hrem_prop x hx_mem
      obtain ⟨hy_lt, hy_0, hy_1, hy_2⟩ := hrem_prop y hy_mem
      obtain ⟨hz_lt, hz_0, hz_1, hz_2⟩ := hrem_prop z hz_mem
      have heG' : ({fNat i0.val, fNat i1.val, fNat i2.val} : Finset (Fin N)) ∈ G := he_eq.symm ▸ heG
      have heT2 : ({fNat x, fNat y, fNat z} : Finset (Fin N)) ∈ G :=
        hshift_triple hi01 hi12 i2.isLt hxy hyz hz_lt hle_xyz.1.1 hle_xyz.1.2 hle_xyz.2 heG'
      set rem2 := rem.filter fun w => w != x && w != y && w != z
      obtain ⟨hr2_len, hr2_nd, hr2_prop⟩ := rem2_props rem hrem_len hrem_nd x y z hx_mem hy_mem hz_mem
        (by omega) (by omega) (by omega)
      change rem2.length = 5 at hr2_len
      change rem2.Nodup at hr2_nd
      change ∀ w ∈ rem2, w ∈ rem ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z at hr2_prop
      have hr2_get : ∀ k (hk : k < 5), rem2.getD k 0 ∈ rem2 := fun k hk => by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hr2_ne : ∀ k1 k2 (h1 : k1 < 5) (h2 : k2 < 5), k1 ≠ k2 →
          rem2.getD k1 0 ≠ rem2.getD k2 0 := by
        intro k1 k2 h1 h2 hne heq_r
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_r
        exact hne ((List.Nodup.getElem_inj_iff hr2_nd).mp heq_r)
      set u0 := rem2.getD 0 0; set u1 := rem2.getD 1 0; set u2 := rem2.getD 2 0; set u3 := rem2.getD 3 0
      obtain ⟨hu0_rem, hu0_x, hu0_y, hu0_z⟩ := hr2_prop u0 (hr2_get 0 (by omega))
      obtain ⟨hu1_rem, hu1_x, hu1_y, hu1_z⟩ := hr2_prop u1 (hr2_get 1 (by omega))
      obtain ⟨hu2_rem, hu2_x, hu2_y, hu2_z⟩ := hr2_prop u2 (hr2_get 2 (by omega))
      obtain ⟨hu3_rem, hu3_x, hu3_y, hu3_z⟩ := hr2_prop u3 (hr2_get 3 (by omega))
      obtain ⟨hu0_lt, hu0_0, hu0_1, hu0_2⟩ := hrem_prop u0 hu0_rem
      obtain ⟨hu1_lt, hu1_0, hu1_1, hu1_2⟩ := hrem_prop u1 hu1_rem
      obtain ⟨hu2_lt, hu2_0, hu2_1, hu2_2⟩ := hrem_prop u2 hu2_rem
      obtain ⟨hu3_lt, hu3_0, hu3_1, hu3_2⟩ := hrem_prop u3 hu3_rem
      have heA : ({fNat u0, fNat u3} : Finset (Fin N)) ∈ G :=
        (hasEdge_iff hu0_lt hu3_lt (hasEdge_lt ht_ok'.1)).mp ht_ok'.1
      have heB' : ({fNat u1, fNat u2} : Finset (Fin N)) ∈ G :=
        (hasEdge_iff hu1_lt hu2_lt (hasEdge_lt ht_ok'.2)).mp ht_ok'.2
      have dT1T2 : Disjoint ({fNat i0.val, fNat i1.val, fNat i2.val} : Finset (Fin N)) {fNat x, fNat y, fNat z} := by
        apply disjoint_finset_of_ne
        intro p hp q hq; simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact hfNat_ne i0.isLt hx_lt (Ne.symm hx_0)
        · exact hfNat_ne i0.isLt hy_lt (Ne.symm hy_0)
        · exact hfNat_ne i0.isLt hz_lt (Ne.symm hz_0)
        · exact hfNat_ne i1.isLt hx_lt (Ne.symm hx_1)
        · exact hfNat_ne i1.isLt hy_lt (Ne.symm hy_1)
        · exact hfNat_ne i1.isLt hz_lt (Ne.symm hz_1)
        · exact hfNat_ne i2.isLt hx_lt (Ne.symm hx_2)
        · exact hfNat_ne i2.isLt hy_lt (Ne.symm hy_2)
        · exact hfNat_ne i2.isLt hz_lt (Ne.symm hz_2)
      exact hno (matching4_of_edges heG' heT2 heA heB' (by simp) (by simp) (by simp)
        dT1T2
        (dtriple_pair _ _ _ _ _ i0.isLt i1.isLt i2.isLt hu0_lt hu3_lt hu0_0 hu0_1 hu0_2 hu3_0 hu3_1 hu3_2)
        (dtriple_pair _ _ _ _ _ i0.isLt i1.isLt i2.isLt hu1_lt hu2_lt hu1_0 hu1_1 hu1_2 hu2_0 hu2_1 hu2_2)
        (dtriple_pair _ _ _ _ _ hx_lt hy_lt hz_lt hu0_lt hu3_lt hu0_x hu0_y hu0_z hu3_x hu3_y hu3_z)
        (dtriple_pair _ _ _ _ _ hx_lt hy_lt hz_lt hu1_lt hu2_lt hu1_x hu1_y hu1_z hu2_x hu2_y hu2_z)
        (dpair _ _ _ _ hu0_lt hu3_lt hu1_lt hu2_lt
          (hr2_ne 0 1 (by omega) (by omega) (by omega)) (hr2_ne 0 2 (by omega) (by omega) (by omega))
          (hr2_ne 3 1 (by omega) (by omega) (by omega)) (hr2_ne 3 2 (by omega) (by omega) (by omega))))
    dsimp only
    rw [ht_eq]
    exact ⟨allTriples_mem i0.val i1.val i2.val i0.isLt i1.isLt i2.isLt hi01 hi12,
      hno_rem3, hno_shift2, he_eq.symm⟩
  -- Simple allowed bound
  have hG3_simple : (G.filter fun e => e.card = 3).card ≤ simpleAllowed rs := by
    let LT := allTriples.filter fun t => !has3MatchRem rs t.1 t.2.1 t.2.2
    have hcard_LT : LT.toFinset.card = simpleAllowed rs := by
      rw [List.toFinset_card_of_nodup (allTriples_nodup.filter _)]; rfl
    rw [← hcard_LT]
    apply Finset.card_le_card_of_injOn toTriple _ htoTriple_inj
    intro e he
    obtain ⟨hm, hno3, _, _⟩ := htoTriple_mem e he
    simp only [mem_coe, List.mem_toFinset, LT, List.mem_filter, hno3, Bool.not_false, and_true]
    exact hm
  -- Shifted allowed bound
  have hG3_shifted : (G.filter fun e => e.card = 3).card ≤ shiftedAllowed rs := by
    let LT := allTriples.filter fun t =>
      !has3MatchRem rs t.1 t.2.1 t.2.2 && !hasShifted2PairRem rs t.1 t.2.1 t.2.2
    have hcard_LT : LT.toFinset.card = shiftedAllowed rs := by
      rw [List.toFinset_card_of_nodup (allTriples_nodup.filter _)]; rfl
    rw [← hcard_LT]
    apply Finset.card_le_card_of_injOn toTriple _ htoTriple_inj
    intro e he
    obtain ⟨hm, hno3, hno2, _⟩ := htoTriple_mem e he
    simp only [mem_coe, List.mem_toFinset, LT, List.mem_filter, hno3, hno2, Bool.not_false,
      Bool.and_self, and_true]
    exact hm
  -- Final dispatch on checkOne rs = true
  unfold checkOne at hcheck
  have hnot15 : ¬ pairCount rs < 15 := by omega
  rw [if_neg hnot15, hno4] at hcheck
  simp only [Bool.false_eq_true, ite_false] at hcheck
  split_ifs at hcheck with hsimp hspec
  · omega
  · -- Special case rs = [6, 6, 6, 3, 4, 5, 6, 7, 8, 9]: {0,1}, {2,7,8}, {3,4,9}, {5,6,10} cannot all be in G
    have hrs_eq : rs = specialRS := beq_iff_eq.mp hspec
    rw [decide_eq_true_eq] at hcheck
    obtain ⟨he01_b, ht1_ok, ht2_ok, ht3_ok⟩ := special_triples_ok
    have he01 : ({fNat 0, fNat 1} : Finset (Fin N)) ∈ G :=
      (hasEdge_iff (by omega) (by omega) (by omega)).mp (hrs_eq.symm ▸ he01_b)
    let LT := allTriples.filter fun t => !has3MatchRem rs t.1 t.2.1 t.2.2
    have hcard_LT : LT.toFinset.card = simpleAllowed rs := by
      rw [List.toFinset_card_of_nodup (allTriples_nodup.filter _)]; rfl
    have hsub_im : (G.filter fun e => e.card = 3).image toTriple ⊆ LT.toFinset := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := mem_image.mp ht
      obtain ⟨hm, hno3, _, _⟩ := htoTriple_mem e he
      simp only [List.mem_toFinset, LT, List.mem_filter, hno3, Bool.not_false, and_true]
      exact hm
    have hstrict : ((G.filter fun e => e.card = 3).image toTriple) ⊂ LT.toFinset := by
      rw [ssubset_iff_of_subset hsub_im]
      by_contra hall
      push Not at hall
      have hmem1 : (2, 7, 8) ∈ (G.filter fun e => e.card = 3).image toTriple := by
        apply hall
        simp only [List.mem_toFinset, LT, List.mem_filter, hrs_eq]
        exact ⟨allTriples_mem 2 7 8 (by omega) (by omega) (by omega) (by omega) (by omega), ht1_ok⟩
      have hmem2 : (3, 4, 9) ∈ (G.filter fun e => e.card = 3).image toTriple := by
        apply hall
        simp only [List.mem_toFinset, LT, List.mem_filter, hrs_eq]
        exact ⟨allTriples_mem 3 4 9 (by omega) (by omega) (by omega) (by omega) (by omega), ht2_ok⟩
      have hmem3 : (5, 6, 10) ∈ (G.filter fun e => e.card = 3).image toTriple := by
        apply hall
        simp only [List.mem_toFinset, LT, List.mem_filter, hrs_eq]
        exact ⟨allTriples_mem 5 6 10 (by omega) (by omega) (by omega) (by omega) (by omega), ht3_ok⟩
      obtain ⟨e1, he1, heq1⟩ := mem_image.mp hmem1
      obtain ⟨e2, he2, heq2⟩ := mem_image.mp hmem2
      obtain ⟨e3, he3, heq3⟩ := mem_image.mp hmem3
      have he1_eq : e1 = {fNat 2, fNat 7, fNat 8} := by
        have h := (htoTriple_mem e1 he1).2.2.2; rw [heq1] at h; exact h
      have he2_eq : e2 = {fNat 3, fNat 4, fNat 9} := by
        have h := (htoTriple_mem e2 he2).2.2.2; rw [heq2] at h; exact h
      have he3_eq : e3 = {fNat 5, fNat 6, fNat 10} := by
        have h := (htoTriple_mem e3 he3).2.2.2; rw [heq3] at h; exact h
      have hG_e1 : ({fNat 2, fNat 7, fNat 8} : Finset (Fin N)) ∈ G := he1_eq ▸ (mem_filter.mp he1).1
      have hG_e2 : ({fNat 3, fNat 4, fNat 9} : Finset (Fin N)) ∈ G := he2_eq ▸ (mem_filter.mp he2).1
      have hG_e3 : ({fNat 5, fNat 6, fNat 10} : Finset (Fin N)) ∈ G := he3_eq ▸ (mem_filter.mp he3).1
      have dt3 : ∀ a b c u v w : ℕ, a < 11 → b < 11 → c < 11 → u < 11 → v < 11 → w < 11 →
          a ≠ u → a ≠ v → a ≠ w → b ≠ u → b ≠ v → b ≠ w → c ≠ u → c ≠ v → c ≠ w →
          Disjoint ({fNat a, fNat b, fNat c} : Finset (Fin N)) {fNat u, fNat v, fNat w} := by
        intro a b c u v w ha hb hc hu hv hw h1 h2 h3 h4 h5 h6 h7 h8 h9
        apply disjoint_finset_of_ne
        intro x hx y hy; simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact hfNat_ne ha hu h1
        · exact hfNat_ne ha hv h2
        · exact hfNat_ne ha hw h3
        · exact hfNat_ne hb hu h4
        · exact hfNat_ne hb hv h5
        · exact hfNat_ne hb hw h6
        · exact hfNat_ne hc hu h7
        · exact hfNat_ne hc hv h8
        · exact hfNat_ne hc hw h9
      have d23 : ∀ u v a b c : ℕ, u < 11 → v < 11 → a < 11 → b < 11 → c < 11 →
          u ≠ a → u ≠ b → u ≠ c → v ≠ a → v ≠ b → v ≠ c →
          Disjoint ({fNat u, fNat v} : Finset (Fin N)) {fNat a, fNat b, fNat c} := by
        intro u v a b c hu hv ha hb hc h1 h2 h3 h4 h5 h6
        apply disjoint_finset_of_ne
        intro x hx y hy; simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact hfNat_ne hu ha h1
        · exact hfNat_ne hu hb h2
        · exact hfNat_ne hu hc h3
        · exact hfNat_ne hv ha h4
        · exact hfNat_ne hv hb h5
        · exact hfNat_ne hv hc h6
      exact hno (matching4_of_edges he01 hG_e1 hG_e2 hG_e3 (by simp) (by simp) (by simp)
        (d23 0 1 2 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (d23 0 1 3 4 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (d23 0 1 5 6 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (dt3 2 7 8 3 4 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (dt3 2 7 8 5 6 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (dt3 3 4 9 5 6 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have hlt_card : ((G.filter fun e => e.card = 3).image toTriple).card < LT.toFinset.card :=
      card_lt_card hstrict
    rw [card_image_of_injOn htoTriple_inj, hcard_LT] at hlt_card
    omega
  · rw [decide_eq_true_eq] at hcheck
    omega

end Erdos1020H2Proof

theorem result : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 :=
  Erdos1020H2Proof.main_proof

end Child1

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.main Child0.result Child1.result
