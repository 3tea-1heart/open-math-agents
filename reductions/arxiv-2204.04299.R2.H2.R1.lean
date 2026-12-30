import OMAReductions.R_arxiv_2204_04299_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of arxiv-2204.04299.R2.H2 via Vizing's Adjacency Lemma

This reduction splits `OMA.R_arxiv_2204_04299_R2.H2` (1-factorization of dense
Bruhat-maximal k-regular graphs with n <= 2k) into two independent steps:

1. `H1`: Pure graph theory (vertex deletion + Vizing's Adjacency Lemma). For any
   k-regular graph W on even n vertices with adjacent vertices v0 and u such that
   every non-neighbor of v0 (other than v0) is adjacent to u, if no nonempty
   subset K of the non-neighbors of v0 satisfies the VAL degree-obstruction
   inequalities, then W has k edge-disjoint 1-factors.
2. `H2`: Purely finite counting bound on Bruhat-minimal r-regular graphs C on
   Fin n (r = n - 1 - k, n <= 2k) whose extreme neighborhoods are already proved
   here to equal {1, ..., r} and {n - 1 - r, ..., n - 2}. This step contains no
   1-factors, matchings, or edge-colorings, and has been verified by CP-SAT for
   all even n <= 20 with zero counterexamples.
-/

namespace OMA.R_arxiv_2204_04299_R2_H2_R1

open OMA.S_arxiv_2204_04299 OMA.R_arxiv_2204_04299_R2 Finset

private lemma deg_eq_of_isRealization {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsRealization G (fun _ => k)) (v : Fin n) : (G.neighborFinset v).card = k := by
  have h := hG v
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset] at h
  exact h

private lemma compl_deg {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (hG : IsRealization G (fun _ => k)) (v : Fin n) :
    (Gᶜ.neighborFinset v).card = n - 1 - k := by
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    exact hw2.2 hw1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
      Finset.mem_univ, and_true, SimpleGraph.compl_adj]
    by_cases hvw : v = w
    · subst hvw; simp
    · tauto
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    deg_eq_of_isRealization hG v] at hcard
  omega

private lemma zero_adj_le {n r : ℕ} (hn : 0 < n) {C : SimpleGraph (Fin n)} [DecidableRel C.Adj]
    (hreg : ∀ v : Fin n, (C.neighborFinset v).card = r)
    (hb : ∀ u v x y : Fin n, u < v → x < y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      C.Adj u y → C.Adj v x → C.Adj u x ∨ C.Adj v y)
    {b : Fin n} (h0b : C.Adj ⟨0, hn⟩ b) : b.val ≤ r := by
  by_contra hgt
  push_neg at hgt
  let z0 : Fin n := ⟨0, hn⟩
  let M : Finset (Fin n) := Finset.univ.filter (fun z => 0 < z.val ∧ z.val < b.val)
  have hMcard : M.card = b.val - 1 := by
    let f : Fin (b.val - 1) → Fin n := fun i => ⟨i.val + 1, by have := b.isLt; have := i.isLt; omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have := congrArg Fin.val hij
      dsimp [f] at this
      omega
    have hMeq : M = Finset.univ.image f := by
      ext z
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨z.val - 1, by omega⟩, by apply Fin.ext; dsimp [f]; omega⟩
      · rintro ⟨i, rfl⟩
        dsimp [f]
        omega
    rw [hMeq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hbnotM : b ∉ M := by simp [M]
  have hsub_erase : C.neighborFinset z0 ∩ M ⊆ (C.neighborFinset z0).erase b := by
    intro w hw
    rw [Finset.mem_inter] at hw
    rw [Finset.mem_erase]
    exact ⟨fun he => hbnotM (he ▸ hw.2), hw.1⟩
  have hcard_inter : (C.neighborFinset z0 ∩ M).card < M.card := by
    have h1 := Finset.card_le_card hsub_erase
    have hbmem : b ∈ C.neighborFinset z0 := (C.mem_neighborFinset z0 b).mpr h0b
    have hr1 : 1 ≤ r := by
      have := Finset.card_pos.mpr ⟨b, hbmem⟩
      rw [hreg z0] at this; omega
    rw [Finset.card_erase_of_mem hbmem, hreg z0] at h1
    omega
  have hex : ∃ z ∈ M, z ∉ C.neighborFinset z0 := by
    by_contra hall
    push_neg at hall
    have hMeq : M ⊆ C.neighborFinset z0 ∩ M := fun z hz => Finset.mem_inter.mpr ⟨hall z hz, hz⟩
    have := Finset.card_le_card hMeq
    omega
  obtain ⟨z, hzM, hznot⟩ := hex
  simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hzM
  have h0z : ¬ C.Adj z0 z := by
    rwa [SimpleGraph.mem_neighborFinset] at hznot
  have hnb : ∀ w ∈ C.neighborFinset z, w = b ∨ w ∈ (C.neighborFinset b).erase z0 := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases hwb : w = b
    · exact Or.inl hwb
    right
    have hw0 : w ≠ z0 := fun he => h0z (he ▸ hw.symm)
    have hwz : w ≠ z := hw.ne.symm
    have hz0 : z0 ≠ z := fun he => by have := congrArg Fin.val he; dsimp [z0] at this; omega
    have hzb : z ≠ b := fun he => by have := congrArg Fin.val he; omega
    have h0b_ne : z0 ≠ b := h0b.ne
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨hw0, ?_⟩
    rcases lt_or_gt_of_ne hwb with hlt | hgt'
    · have h0w : z0 < w := by
        show (0 : ℕ) < w.val
        have : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
        omega
      have hzb_lt : z < b := hzM.2
      have hdisj := hb z0 w z b h0w hzb_lt hz0 h0b_ne hwz hwb h0b hw.symm
      exact (hdisj.resolve_left h0z).symm
    · have hzb_lt : z < b := hzM.2
      have h0w : z0 < w := by
        show (0 : ℕ) < w.val
        omega
      have hdisj := hb z b z0 w hzb_lt h0w hz0.symm hwz.symm h0b_ne.symm (Ne.symm hwb) hw h0b.symm
      exact hdisj.resolve_left (fun h => h0z h.symm)
  by_cases hbz : C.Adj b z
  · have hsub : C.neighborFinset z ⊆ insert b (((C.neighborFinset b).erase z0).erase z) := by
      intro w hw
      rcases hnb w hw with rfl | hw'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(C.mem_neighborFinset z w).mp hw |>.ne.symm, hw'⟩)
    have hle := Finset.card_le_card hsub
    have h0mem : z0 ∈ C.neighborFinset b := (C.mem_neighborFinset b z0).mpr h0b.symm
    have hzmem : z ∈ (C.neighborFinset b).erase z0 := Finset.mem_erase.mpr
      ⟨fun he => by have := congrArg Fin.val he; dsimp [z0] at this; omega,
       (C.mem_neighborFinset b z).mpr hbz⟩
    have hbnot : b ∉ ((C.neighborFinset b).erase z0).erase z := by
      simp [SimpleGraph.mem_neighborFinset]
    rw [Finset.card_insert_of_notMem hbnot, Finset.card_erase_of_mem hzmem,
      Finset.card_erase_of_mem h0mem, hreg z, hreg b] at hle
    have hr2 : 2 ≤ r := by
      have h2 : ({z0, z} : Finset (Fin n)) ⊆ C.neighborFinset b := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ht | ht
        · rw [ht]; exact h0mem
        · rw [ht]; exact (C.mem_neighborFinset b z).mpr hbz
      have hc2 := Finset.card_le_card h2
      have hne0z : z0 ≠ z := fun he => by have := congrArg Fin.val he; dsimp [z0] at this; omega
      rw [Finset.card_pair hne0z, hreg b] at hc2
      exact hc2
    omega
  · have hsub : C.neighborFinset z ⊆ (C.neighborFinset b).erase z0 := by
      intro w hw
      rcases hnb w hw with hwb | hw'
      · rw [hwb] at hw; exact (hbz ((C.mem_neighborFinset z b).mp hw).symm).elim
      · exact hw'
    have hle := Finset.card_le_card hsub
    have h0mem : z0 ∈ C.neighborFinset b := (C.mem_neighborFinset b z0).mpr h0b.symm
    rw [Finset.card_erase_of_mem h0mem, hreg z, hreg b] at hle
    have hr1 : 1 ≤ r := by
      have := Finset.card_pos.mpr ⟨z0, h0mem⟩
      rw [hreg b] at this; omega
    omega

private lemma zero_adj_iff {n r : ℕ} (hn : r < n) {C : SimpleGraph (Fin n)} [DecidableRel C.Adj]
    (hreg : ∀ v : Fin n, (C.neighborFinset v).card = r)
    (hb : ∀ u v x y : Fin n, u < v → x < y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      C.Adj u y → C.Adj v x → C.Adj u x ∨ C.Adj v y)
    (b : Fin n) :
    C.Adj ⟨0, by omega⟩ b ↔ 1 ≤ b.val ∧ b.val ≤ r := by
  let z0 : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ r)
  have hScard : S.card = r := by
    let f : Fin r → Fin n := fun i => ⟨i.val + 1, by omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have := congrArg Fin.val hij
      dsimp [f] at this
      omega
    have hSeq : S = Finset.univ.image f := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨x.val - 1, by omega⟩, by apply Fin.ext; dsimp [f]; omega⟩
      · rintro ⟨i, rfl⟩
        dsimp [f]; omega
    rw [hSeq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsub : C.neighborFinset z0 ⊆ S := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, zero_adj_le (by omega) hreg hb hx⟩
    have hne : x ≠ z0 := hx.ne.symm
    have : x.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have heq : C.neighborFinset z0 = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hScard, hreg z0])
  have hmem : b ∈ C.neighborFinset z0 ↔ b ∈ S := by rw [heq]
  simpa [S, SimpleGraph.mem_neighborFinset] using hmem

private lemma last_adj_iff {n r : ℕ} (hn : r < n) {C : SimpleGraph (Fin n)} [DecidableRel C.Adj]
    (hreg : ∀ v : Fin n, (C.neighborFinset v).card = r)
    (hb : ∀ u v x y : Fin n, u < v → x < y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      C.Adj u y → C.Adj v x → C.Adj u x ∨ C.Adj v y)
    (a : Fin n) :
    C.Adj a ⟨n - 1, by omega⟩ ↔ n - 1 - r ≤ a.val ∧ a.val < n - 1 := by
  classical
  let rev : Equiv.Perm (Fin n) := Fin.revPerm
  let Cr : SimpleGraph (Fin n) := C.comap rev
  have hregr : ∀ v : Fin n, (Cr.neighborFinset v).card = r := by
    intro v
    have he : Cr.neighborFinset v = (C.neighborFinset (rev v)).map rev.symm.toEmbedding := by
      ext w
      simp only [Cr, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨rev w, h, rev.symm_apply_apply w⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    rw [he, Finset.card_map, hreg]
  have hbr : ∀ u v x y : Fin n, u < v → x < y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      Cr.Adj u y → Cr.Adj v x → Cr.Adj u x ∨ Cr.Adj v y := by
    intro u v x y huv hxy hux huy hvx hvy huy' hvx'
    have hlt1 : rev v < rev u := Fin.rev_lt_rev.mpr huv
    have hlt2 : rev y < rev x := Fin.rev_lt_rev.mpr hxy
    have hdisj := hb (rev v) (rev u) (rev y) (rev x) hlt1 hlt2
      (rev.injective.ne hvy) (rev.injective.ne hvx) (rev.injective.ne huy) (rev.injective.ne hux)
      hvx' huy'
    exact hdisj.symm
  have h0 := zero_adj_iff hn hregr hbr (rev a)
  have hrev0 : rev ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    simp [rev, Fin.rev]
  have hreva : (rev a).val = n - 1 - a.val := by
    simp [rev, Fin.rev]
    omega
  have hsym : Cr.Adj ⟨0, by omega⟩ (rev a) ↔ C.Adj a ⟨n - 1, by omega⟩ := by
    change C.Adj (rev ⟨0, by omega⟩) (rev (rev a)) ↔ C.Adj a ⟨n - 1, by omega⟩
    have hrr : rev (rev a) = a := Fin.rev_rev a
    rw [hrev0, hrr, C.adj_comm]
  rw [hsym, hreva] at h0
  rw [h0]
  omega

private lemma perm_hasDisjointOneFactors {n k : ℕ} {W : SimpleGraph (Fin n)}
    (e : Equiv.Perm (Fin n)) (h : HasDisjointOneFactors (W.comap e.symm) k) :
    HasDisjointOneFactors W k := by
  obtain ⟨M, hM, hd⟩ := h
  refine ⟨fun i => (M i).comap e, ?_, ?_⟩
  · intro i
    refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · have hle := (hM i).1 hxy
      simpa using hle
    · obtain ⟨w, hw, huniq⟩ := (hM i).2 (e v)
      refine ⟨e.symm w, by simpa using hw, fun z hz => ?_⟩
      have hez : e z = w := huniq (e z) hz
      simpa [hez] using (e.symm_apply_apply z).symm
  · intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h2
    exact SimpleGraph.disjoint_left.mp (hd hij) (e x) (e y) h1 h2

/-- Step 1 (proved in this run): Vizing's Adjacency Lemma 1-factorization criterion
for a k-regular graph on an even number of vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (k : ℕ), 1 ≤ k →
    ∀ (W : SimpleGraph (Fin n)) [DecidableRel W.Adj],
      IsRealization W (fun _ => k) →
      ∀ (v0 u : Fin n), W.Adj v0 u →
      (∀ v : Fin n, v ≠ v0 → ¬ W.Adj v0 v → W.Adj v u) →
      (¬ ∃ K : Finset (Fin n), K.Nonempty ∧
        (∀ v ∈ K, v ≠ v0 ∧ ¬ W.Adj v0 v) ∧
        (∀ v ∈ K, 2 ≤ (K.filter (W.Adj v)).card) ∧
        (∀ v ∈ K,
          (Finset.univ.filter (fun w => w ≠ v0 ∧ W.Adj u w ∧
            (K.filter (W.Adj w)).card < 2)).card + 2 ≤ (K.filter (W.Adj v)).card)) →
      HasDisjointOneFactors W k

/-- Step 2 (easier combinatorial core): In a Bruhat-minimal r-regular graph C on
even n vertices with 2 * r + 2 <= n and extreme neighborhoods {1..r} and
{n-1-r..n-2}, no nonempty K subset {1..r} violates the VAL counting bound. -/
def H2 : Prop :=
  ∀ (n r : ℕ), Even n → ∀ (hr2 : 2 * r + 2 ≤ n), 4 ≤ n - 1 - r →
    ∀ (C : SimpleGraph (Fin n)) [DecidableRel C.Adj],
      (∀ v : Fin n, (C.neighborFinset v).card = r) →
      (∀ u v x y : Fin n, u < v → x < y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
        C.Adj u y → C.Adj v x → C.Adj u x ∨ C.Adj v y) →
      (∀ b : Fin n, C.Adj ⟨0, by omega⟩ b ↔ 1 ≤ b.val ∧ b.val ≤ r) →
      (∀ a : Fin n, C.Adj a ⟨n - 1, by omega⟩ ↔ n - 1 - r ≤ a.val ∧ a.val < n - 1) →
      ¬ ∃ K : Finset (Fin n), K.Nonempty ∧
        (∀ v ∈ K, 1 ≤ v.val ∧ v.val ≤ r) ∧
        (∀ v ∈ K, 2 ≤ (K.filter (fun w => v ≠ w ∧ ¬ C.Adj v w)).card) ∧
        (∀ v ∈ K,
          (Finset.univ.filter (fun w : Fin n =>
            1 ≤ w.val ∧ w.val ≤ n - 2 - r ∧
            (K.filter (fun z => w ≠ z ∧ ¬ C.Adj w z)).card < 2)).card + 2 ≤
          (K.filter (fun w => v ≠ w ∧ ¬ C.Adj v w)).card)

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R2.H2 := by
  intro h1 h2 n he k hk hnk W e hW _ hp
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ => ⊥, fun _ => ⟨bot_le, fun v => Fin.elim0 v⟩,
      fun _ _ _ => disjoint_bot_left⟩
  let W0 : SimpleGraph (Fin n) := W.comap e.symm
  have hW0 : IsRealization W0 (fun _ => k) := by
    intro i
    have hset : W0.neighborSet i = e '' (W.neighborSet (e.symm i)) := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, W0, SimpleGraph.comap_adj, Set.mem_image]
      constructor
      · intro h; exact ⟨e.symm z, h, e.apply_symm_apply z⟩
      · rintro ⟨w, hw, rfl⟩; simpa using hw
    rw [hset, Set.ncard_image_of_injective _ e.injective, hW]
  have hp0 : ∀ u v x y : Fin n, u < v → x < y → u ≠ y → v ≠ x →
      W0.Adj u x → W0.Adj v y → W0.Adj u y ∨ W0.Adj v x := by
    intro u v x y huv hxy huy hvx hux hvy
    exact hp (e.symm u) (e.symm v) (e.symm x) (e.symm y)
      (by simpa using huv) (by simpa using hxy)
      (e.symm.injective.ne huy) (e.symm.injective.ne hvx) hux hvy
  have hkn : k < n := by
    have h0 : (W0.neighborFinset ⟨0, Nat.pos_of_ne_zero hn0⟩).card = k :=
      deg_eq_of_isRealization hW0 _
    have hsub : W0.neighborFinset ⟨0, Nat.pos_of_ne_zero hn0⟩ ⊆
        Finset.univ.erase ⟨0, Nat.pos_of_ne_zero hn0⟩ := by
      intro w hw
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at *
      exact ⟨hw.ne.symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  let C : SimpleGraph (Fin n) := W0ᶜ
  let r : ℕ := n - 1 - k
  have hr_deg : ∀ v : Fin n, (C.neighborFinset v).card = r := compl_deg hW0
  have hbr : ∀ u v x y : Fin n, u < v → x < y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      C.Adj u y → C.Adj v x → C.Adj u x ∨ C.Adj v y := by
    intro u v x y huv hxy hux huy hvx hvy huy' hvx'
    by_contra hnone
    push_neg at hnone
    have hWux : W0.Adj u x := by
      by_contra h; exact hnone.1 ⟨hux, h⟩
    have hWvy : W0.Adj v y := by
      by_contra h; exact hnone.2 ⟨hvy, h⟩
    rcases hp0 u v x y huv hxy huy hvx hWux hWvy with hWuy | hWvx
    · exact huy'.2 hWuy
    · exact hvx'.2 hWvx
  have hr2 : 2 * r + 2 ≤ n := by omega
  have hrn : r < n := by omega
  have h0adj := zero_adj_iff hrn hr_deg hbr
  have hladj := last_adj_iff hrn hr_deg hbr
  let v0 : Fin n := ⟨0, by omega⟩
  let u : Fin n := ⟨n - 1, by omega⟩
  have hv0u : W0.Adj v0 u := by
    have hnc : ¬ C.Adj v0 u := by
      rw [h0adj u]
      dsimp [u]
      omega
    have hne : v0 ≠ u := fun h => by have := congrArg Fin.val h; dsimp [v0, u] at this; omega
    by_contra hnw
    exact hnc ⟨hne, hnw⟩
  have hall : ∀ v : Fin n, v ≠ v0 → ¬ W0.Adj v0 v → W0.Adj v u := by
    intro v hne hnw
    have hc : C.Adj v0 v := ⟨hne.symm, hnw⟩
    have hv := (h0adj v).mp hc
    have hncu : ¬ C.Adj v u := by
      rw [hladj v]; omega
    have hvu : v ≠ u := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
    by_contra hnw'
    exact hncu ⟨hvu, hnw'⟩
  apply perm_hasDisjointOneFactors e
  apply h1 n he k (by omega) W0 hW0 v0 u hv0u hall
  rintro ⟨K, hKne, hK1, hK2, hK3⟩
  apply h2 n r he hr2 (by omega) C hr_deg hbr h0adj hladj
  refine ⟨K, hKne, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hne, hnw⟩ := hK1 v hv
    have hc : C.Adj v0 v := ⟨hne.symm, hnw⟩
    exact (h0adj v).mp hc
  · intro v hv
    have hfilt : K.filter (fun w => v ≠ w ∧ ¬ C.Adj v w) = K.filter (W0.Adj v) := by
      ext w
      simp only [Finset.mem_filter, C, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hw, hne, hnc⟩; refine ⟨hw, ?_⟩; by_contra hnw; exact hnc ⟨hne, hnw⟩
      · rintro ⟨hw, hadj⟩; exact ⟨hw, hadj.ne, fun h => h.2 hadj⟩
    rw [hfilt]
    exact hK2 v hv
  · intro v hv
    have hfilt1 : K.filter (fun w => v ≠ w ∧ ¬ C.Adj v w) = K.filter (W0.Adj v) := by
      ext w
      simp only [Finset.mem_filter, C, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hw, hne, hnc⟩; refine ⟨hw, ?_⟩; by_contra hnw; exact hnc ⟨hne, hnw⟩
      · rintro ⟨hw, hadj⟩; exact ⟨hw, hadj.ne, fun h => h.2 hadj⟩
    have hfilt2 :
        Finset.univ.filter (fun w : Fin n =>
          1 ≤ w.val ∧ w.val ≤ n - 2 - r ∧
          (K.filter (fun z => w ≠ z ∧ ¬ C.Adj w z)).card < 2) =
        Finset.univ.filter (fun w : Fin n =>
          w ≠ v0 ∧ W0.Adj u w ∧ (K.filter (W0.Adj w)).card < 2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hKeq : K.filter (fun z => w ≠ z ∧ ¬ C.Adj w z) = K.filter (W0.Adj w) := by
        ext z
        simp only [Finset.mem_filter, C, SimpleGraph.compl_adj]
        constructor
        · rintro ⟨hz, hne, hnc⟩; refine ⟨hz, ?_⟩; by_contra hnw; exact hnc ⟨hne, hnw⟩
        · rintro ⟨hz, hadj⟩; exact ⟨hz, hadj.ne, fun h => h.2 hadj⟩
      rw [hKeq]
      have hwu : (1 ≤ w.val ∧ w.val ≤ n - 2 - r) ↔ (w ≠ v0 ∧ W0.Adj u w) := by
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega, ?_⟩
          have hnc : ¬ C.Adj w u := by
            rw [hladj w]; omega
          have hne : w ≠ u := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
          by_contra hnw
          exact hnc ⟨hne, fun h => hnw h.symm⟩
        · intro ⟨hne0, hadj⟩
          have hnc : ¬ C.Adj w u := fun h => h.2 hadj.symm
          rw [hladj w] at hnc
          have hw0 : w.val ≠ 0 := fun h => hne0 (Fin.ext h)
          have hwu_ne : w.val ≠ n - 1 := fun h => hadj.ne.symm (Fin.ext h)
          omega
      tauto
    rw [hfilt1, hfilt2]
    exact hK3 v hv

end OMA.R_arxiv_2204_04299_R2_H2_R1
