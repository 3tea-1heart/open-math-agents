import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387542

/-!
# Base-scale early-board certificate at generation 48 and birth-lineage confinement

Eliminates the global unoriented edge-counting inequality `F.card ≤ E(F).card + 1` for `m ≥ 5`
by constructing `F` as the union of birth-monotone ancestor chains from `(4*s, 2*s)` to occupied
entrance sites and injecting `F.erase (4*s, 2*s)` into `E(F)` via each site's earlier neighbor:
1. `H1`: The finite base-scale early-board certificate at `m = 4` (`s = 16`, `3*2^4 = 48`).
2. `H2`: Pointwise confinement of a birth-monotone knight chain from `(4*s, 2*s)` to each occupied
   entrance site `z` inside the admissible sector for `m ≥ 5`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs mem_nbrs' knight_mem)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 (persists tips)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1 (ranks)

/-- Base-scale early-board selection and internal knight-edge bound at `m = 4` (`t = 3 * 2^4`). -/
def H1 : Prop :=
  let s := (2:ℤ)^4
  ∃ F : Finset (ℤ × ℤ), (4*s, 2*s) ∈ F ∧
    (∀ z : ℤ × ℤ, 7*s ≤ z.1 + z.2 → z.1 + z.2 ≤ 7*s + 2 →
      z.2 < z.1 → 2*z.1 - z.2 ≤ 6*s + 10 → z ∈ gen (3*2^4) → z ∈ F) ∧
    (∀ p ∈ F, p ∈ gen (3*2^4) ∧ p.2 < p.1 ∧
      let a := p.1 - 4*s
      let b := p.2 - 2*s
      0 ≤ b ∧ 0 ≤ 2*a + b ∧ 2*a - b ≤ 12 ∧ (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0)) ∧
    F.card ≤ ((F ×ˢ F).filter fun e =>
      e.1.1 + e.1.2 < e.2.1 + e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1

/-- For `m ≥ 5`, every occupied entrance site is reached from `(4*s, 2*s)` by a chain of
successive births inside the admissible sector. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    let s := (2:ℤ)^m
    ∀ z : ℤ × ℤ, 7*s ≤ z.1 + z.2 → z.1 + z.2 ≤ 7*s + 2 →
      z.2 < z.1 → 2*z.1 - z.2 ≤ 6*s + 10 → z ∈ gen (3*2^m) →
      ∃ (k : ℕ) (f : ℕ → ℤ × ℤ), f 0 = (4*s, 2*s) ∧ f k = z ∧
        (∀ i ≤ k, f i ∈ gen (3*2^m) ∧ (f i).2 < (f i).1 ∧
          let a := (f i).1 - 4*s
          let b := (f i).2 - 2*s
          0 ≤ b ∧ 0 ≤ 2*a + b ∧ 2*a - b ≤ 12 ∧ (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0)) ∧
        ∀ i < k, ∃ u < 3*2^m, f i ∈ gen u ∧ f (i + 1) ∈ gen (u + 1) \ gen u ∧
          f i ∈ nbrs (f (i + 1))

lemma reverse_nbr {p q : ℤ × ℤ} (h : p ∈ nbrs q) : q ∈ nbrs p := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub p q]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma sum_ne_of_nbr {p q : ℤ × ℤ} (h : q ∈ nbrs p) : q.1 + q.2 ≠ p.1 + p.2 := by
  rw [mem_nbrs'] at h
  rcases h with h | h | h | h | h | h | h | h <;> omega

lemma card_le_edges_succ {F : Finset (ℤ × ℤ)} {o : ℤ × ℤ} (ho : o ∈ F)
    (t : ℤ × ℤ → ℕ)
    (hpred : ∀ p ∈ F, p ≠ o → ∃ q ∈ F, q ∈ nbrs p ∧ t q < t p) :
    F.card ≤ ((F ×ˢ F).filter fun e =>
      e.1.1 + e.1.2 < e.2.1 + e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1 := by
  classical
  let E := (F ×ˢ F).filter fun e => e.1.1 + e.1.2 < e.2.1 + e.2.2 ∧ e.2 ∈ nbrs e.1
  let par (p : ℤ × ℤ) : ℤ × ℤ :=
    if h : p ∈ F ∧ p ≠ o then Classical.choose (hpred p h.1 h.2) else o
  have hpar : ∀ p ∈ F.erase o, par p ∈ F ∧ par p ∈ nbrs p ∧ t (par p) < t p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    have hc : p ∈ F ∧ p ≠ o := ⟨hmem, hne⟩
    dsimp only [par]
    rw [dif_pos hc]
    exact Classical.choose_spec (hpred p hmem hne)
  let phi (p : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
    if (par p).1 + (par p).2 < p.1 + p.2 then (par p, p) else (p, par p)
  have hmaps : ∀ p ∈ F.erase o, phi p ∈ E := by
    intro p hp
    obtain ⟨hqF, hqn, _⟩ := hpar p hp
    have hpF : p ∈ F := (mem_erase.mp hp).2
    have hne_sum : (par p).1 + (par p).2 ≠ p.1 + p.2 := sum_ne_of_nbr hqn
    dsimp only [phi, E]
    split_ifs with hlt
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hqF, hpF⟩, hlt, reverse_nbr hqn⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hpF, hqF⟩, by dsimp only; omega, hqn⟩
  have hinj : Set.InjOn phi (↑(F.erase o) : Set (ℤ × ℤ)) := by
    intro p1 hp1 p2 hp2 heq
    rw [mem_coe] at hp1 hp2
    have ht1 := (hpar p1 hp1).2.2
    have ht2 := (hpar p2 hp2).2.2
    dsimp only [phi] at heq
    split_ifs at heq with h1 h2 h2
    · exact (Prod.mk.inj heq).2
    · obtain ⟨e1, e2⟩ := Prod.mk.inj heq
      rw [e1, e2] at ht1
      omega
    · obtain ⟨e1, e2⟩ := Prod.mk.inj heq
      rw [e2, e1] at ht1
      omega
    · exact (Prod.mk.inj heq).1
  have hle : (F.erase o).card ≤ E.card := by
    calc (F.erase o).card
      _ = ((F.erase o).image phi).card := (card_image_of_injOn hinj).symm
      _ ≤ E.card := card_le_card (image_subset_iff.mpr hmaps)
  have hcard : (F.erase o).card + 1 = F.card := card_erase_add_one ho
  change F.card ≤ E.card + 1
  omega

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 m hm
  by_cases hm4 : m = 4
  · subst hm4
    exact h1
  have hm5 : 5 ≤ m := by omega
  let s : ℤ := (2:ℤ)^m
  have hs_pos : 0 < s := by positivity
  let o : ℤ × ℤ := (4*s, 2*s)
  let Z : Finset (ℤ × ℤ) :=
    (gen (3*2^m)).filter fun z =>
      7*s ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 7*s + 2 ∧ z.2 < z.1 ∧ 2*z.1 - z.2 ≤ 6*s + 10
  have hchain : ∀ z ∈ Z,
      ∃ (k : ℕ) (f : ℕ → ℤ × ℤ), f 0 = o ∧ f k = z ∧
        (∀ i ≤ k, f i ∈ gen (3*2^m) ∧ (f i).2 < (f i).1 ∧
          0 ≤ (f i).2 - 2*s ∧ 0 ≤ 2*((f i).1 - 4*s) + ((f i).2 - 2*s) ∧
          2*((f i).1 - 4*s) - ((f i).2 - 2*s) ≤ 12 ∧
          (13 ≤ (f i).2 - 2*s ∨ 0 < (f i).1 - 4*s ∨ 2*((f i).1 - 4*s) + ((f i).2 - 2*s) = 0)) ∧
        ∀ i < k, ∃ u < 3*2^m, f i ∈ gen u ∧ f (i + 1) ∈ gen (u + 1) \ gen u ∧
          f i ∈ nbrs (f (i + 1)) := by
    intro z hz
    obtain ⟨hlive, h1z, h2z, h3z, h4z⟩ := mem_filter.mp hz
    exact h2 m hm5 z h1z h2z h3z h4z hlive
  let K (z : ℤ × ℤ) : ℕ := if hz : z ∈ Z then Classical.choose (hchain z hz) else 0
  let P (z : ℤ × ℤ) : ℕ → ℤ × ℤ :=
    if hz : z ∈ Z then Classical.choose (Classical.choose_spec (hchain z hz)) else fun _ => o
  have hP : ∀ z (hz : z ∈ Z), P z 0 = o ∧ P z (K z) = z ∧
      (∀ i ≤ K z, P z i ∈ gen (3*2^m) ∧ (P z i).2 < (P z i).1 ∧
        0 ≤ (P z i).2 - 2*s ∧ 0 ≤ 2*((P z i).1 - 4*s) + ((P z i).2 - 2*s) ∧
        2*((P z i).1 - 4*s) - ((P z i).2 - 2*s) ≤ 12 ∧
        (13 ≤ (P z i).2 - 2*s ∨ 0 < (P z i).1 - 4*s ∨
          2*((P z i).1 - 4*s) + ((P z i).2 - 2*s) = 0)) ∧
      ∀ i < K z, ∃ u < 3*2^m, P z i ∈ gen u ∧ P z (i + 1) ∈ gen (u + 1) \ gen u ∧
        P z i ∈ nbrs (P z (i + 1)) := by
    intro z hz
    dsimp only [K, P]
    rw [dif_pos hz, dif_pos hz]
    exact Classical.choose_spec (Classical.choose_spec (hchain z hz))
  let F : Finset (ℤ × ℤ) :=
    insert o (Z.biUnion fun z => (range (K z + 1)).image (P z))
  have hoF : o ∈ F := mem_insert_self o _
  have hcover : ∀ z : ℤ × ℤ, 7*s ≤ z.1 + z.2 → z.1 + z.2 ≤ 7*s + 2 →
      z.2 < z.1 → 2*z.1 - z.2 ≤ 6*s + 10 → z ∈ gen (3*2^m) → z ∈ F := by
    intro z l r diag top hit
    have hz : z ∈ Z := mem_filter.mpr ⟨hit, l, r, diag, top⟩
    apply mem_insert_of_mem
    rw [mem_biUnion]
    refine ⟨z, hz, mem_image.mpr ⟨K z, mem_range.mpr (Nat.lt_succ_self _), (hP z hz).2.1⟩⟩
  have hinside : ∀ p ∈ F, p ∈ gen (3*2^m) ∧ p.2 < p.1 ∧
      0 ≤ p.2 - 2*s ∧ 0 ≤ 2*(p.1 - 4*s) + (p.2 - 2*s) ∧
      2*(p.1 - 4*s) - (p.2 - 2*s) ≤ 12 ∧
      (13 ≤ p.2 - 2*s ∨ 0 < p.1 - 4*s ∨ 2*(p.1 - 4*s) + (p.2 - 2*s) = 0) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · refine ⟨persists (by omega : 2*2^m ≤ 3*2^m) (tips m).1, ?_⟩
      simp only [o]
      refine ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (by omega))⟩
    · obtain ⟨z, hz, hi⟩ := mem_biUnion.mp hp'
      obtain ⟨i, hi_lt, rfl⟩ := mem_image.mp hi
      exact (hP z hz).2.2.1 i (Nat.lt_succ_iff.mp (mem_range.mp hi_lt))
  have hlive : ∀ p ∈ F, p ∈ gen (3*2^m) := fun p hp => (hinside p hp).1
  have hright : ∀ p ∈ F, 3 * ((2 * 2^m : ℕ) : ℤ) ≤ p.1 + p.2 := by
    intro p hp
    obtain ⟨_, _, hb, h2ab, _, _⟩ := hinside p hp
    push_cast
    omega
  let tau (p : ℤ × ℤ) : ℕ := if h : ∃ n, p ∈ gen n then Nat.find h else 0
  have htau_le : ∀ {p : ℤ × ℤ} {n : ℕ}, p ∈ gen n → tau p ≤ n := by
    intro p n h
    have h' : ∃ j, p ∈ gen j := ⟨n, h⟩
    dsimp only [tau]
    rw [dif_pos h']
    exact Nat.find_min' h' h
  have htau_gt : ∀ {p : ℤ × ℤ} {n : ℕ}, (∃ j, p ∈ gen j) → p ∉ gen n → n < tau p := by
    intro p n h' hnot
    by_contra! hle
    have hspec : p ∈ gen (tau p) := by
      dsimp only [tau] at hle ⊢
      rw [dif_pos h']
      exact Nat.find_spec h'
    exact hnot (persists hle hspec)
  have hpred : ∀ p ∈ F, p ≠ o → ∃ q ∈ F, q ∈ nbrs p ∧ tau q < tau p := by
    intro p hp hne
    have hp' : p ∈ Z.biUnion fun z => (range (K z + 1)).image (P z) :=
      (mem_insert.mp hp).resolve_left hne
    obtain ⟨z, hz, hi⟩ := mem_biUnion.mp hp'
    obtain ⟨i, hi_lt, rfl⟩ := mem_image.mp hi
    have hi_le : i ≤ K z := Nat.lt_succ_iff.mp (mem_range.mp hi_lt)
    cases i with
    | zero => exact (hne (hP z hz).1).elim
    | succ j =>
      have hj_lt : j < K z := by omega
      obtain ⟨u, _, hju, hjsucc, hj_nbr⟩ := (hP z hz).2.2.2 j hj_lt
      have hqF : P z j ∈ F := by
        apply mem_insert_of_mem
        rw [mem_biUnion]
        exact ⟨z, hz, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩⟩
      have hle_q : tau (P z j) ≤ u := htau_le hju
      have hgt_p : u < tau (P z (j + 1)) :=
        htau_gt ⟨u + 1, (mem_sdiff.mp hjsucc).1⟩ (mem_sdiff.mp hjsucc).2
      exact ⟨P z j, hqF, hj_nbr, lt_of_le_of_lt hle_q hgt_p⟩
  exact ⟨F, hoF, hcover, hinside, card_le_edges_succ hoF tau hpred⟩

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
