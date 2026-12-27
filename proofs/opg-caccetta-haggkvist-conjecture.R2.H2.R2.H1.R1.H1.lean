import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H1_R1

/-!
# Proof of opg-caccetta-haggkvist-conjecture.R2.H2.R2.H1.R1.H1

Proves the Caccetta-Haggkvist conjecture for all `(n, r)` in the subcase
`n <= 10`, `r >= 2` (which reduces to `r = 2, n in {6,7,8,9,10}` and
`r = 3, n in {8,9}`):

1. A shortest positive closed directed walk in a loopless digraph yields a
   simple directed cycle of length `k` with `2 <= k <= L`.
2. For `r = 2` (any finite nonempty loopless digraph): choose a minimum
   nonempty `S` with at most one exterior out-neighbor. If `|S| <= ceil(n/2)`,
   an internal successor walk closes a cycle inside `S`. Otherwise `|S| > n/2`
   and `S` has a unique exit `z`; BFS from `z` until hitting `S` (in `l` steps,
   landing on nonempty `A`) and BFS from `A` until reaching `z` (in `m` steps)
   give `|S^c| + |A| >= 1 + 2l` and `|S| >= |A| + 2(m-1)`, hence
   `l + m <= (n + 1)/2 = ceil(n/2)` and a closed walk of length `l + m`.
3. For `r = 3, n <= 9`: pick `v` with `indeg(v) >= 3`. Assuming no 2- or
   3-cycle, `N^+(v)` and `N^-(v)` are disjoint with no arcs from `N^+(v)` to
   `N^-(v) union {v}`, and `3 <= |N^+(v)| <= 5`. If `|N^+(v)| = 3`, every
   vertex in `N^+(v)` has an internal successor (giving a cycle of length <= 3).
   If `|N^+(v)| in {4, 5}`, every vertex in `N^+(v)` has at least 2 internal
   out-neighbors, so the `r = 2` theorem gives a cycle of length
   `<= ceil(|N^+(v)|/2) <= 3`.
-/

namespace OMA.P_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H1_R1_H1

open Finset OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators Classical

/-- A directed walk of length `L` from `u` to `v`. -/
private def HasDirWalk {V : Type} (G : Digraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ w : Fin (L + 1) → V, w ⟨0, by omega⟩ = u ∧ w ⟨L, by omega⟩ = v ∧
    ∀ i : Fin L, G.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)

private lemma hasDirWalk_zero {V : Type} (G : Digraph V) (u : V) : HasDirWalk G u u 0 :=
  ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩

private lemma hasDirWalk_snoc {V : Type} {G : Digraph V} {u v z : V} {L : ℕ}
    (hw : HasDirWalk G u v L) (hadj : G.Adj v z) : HasDirWalk G u z (L + 1) := by
  obtain ⟨w, h0, hL, hstep⟩ := hw
  refine ⟨fun i => if hi : i.val ≤ L then w ⟨i.val, by omega⟩ else z, ?_, ?_, ?_⟩
  · simpa using h0
  · simp
  · intro i
    by_cases h1 : i.val < L
    · have ha : i.val ≤ L := by omega
      have hb : i.val + 1 ≤ L := by omega
      simp only [ha, hb, dif_pos]
      exact hstep ⟨i.val, h1⟩
    · have heq : i.val = L := by omega
      have ha : i.val ≤ L := by omega
      have hb : ¬ (i.val + 1 ≤ L) := by omega
      simp only [ha, hb, dif_pos]
      have : w ⟨i.val, by omega⟩ = v := by
        rw [← hL]; congr 1; exact Fin.ext heq
      rw [this]
      exact hadj

private lemma hasDirWalk_trans {V : Type} {G : Digraph V} {u v z : V} {L1 L2 : ℕ}
    (h1 : HasDirWalk G u v L1) (h2 : HasDirWalk G v z L2) :
    HasDirWalk G u z (L1 + L2) := by
  induction L2 generalizing z with
  | zero =>
    obtain ⟨w, h0, hL, _⟩ := h2
    have hvz : v = z := by rw [← h0, ← hL]
    subst hvz
    exact h1
  | succ m ih =>
    obtain ⟨w, h0, hL, hstep⟩ := h2
    have hpre : HasDirWalk G v (w ⟨m, by omega⟩) m :=
      ⟨fun i => w ⟨i.val, by omega⟩, h0, rfl, fun i => hstep ⟨i.val, by omega⟩⟩
    have hlast : G.Adj (w ⟨m, by omega⟩) z := by
      have := hstep ⟨m, by omega⟩
      rwa [hL] at this
    exact hasDirWalk_snoc (ih hpre) hlast

private lemma finRotate_val : ∀ {k : ℕ} (i : Fin k),
    (finRotate k i).val = if i.val + 1 = k then 0 else i.val + 1
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    by_cases h : i.val + 1 = m + 1
    · have hi : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      simp [hi]
    · have hi : i ≠ Fin.last m := fun he => h (by have := congrArg Fin.val he; simp [Fin.last] at this; omega)
      rw [if_neg h, coe_finRotate_of_ne_last hi]

/-- Any positive closed directed walk in a loopless digraph gives a simple cycle of length <= L. -/
private lemma cycle_of_closed_walk {V : Type} {G : Digraph V}
    (hloop : ∀ v, ¬ G.Adj v v) {L : ℕ} (hLpos : 0 < L)
    (hex : ∃ u : V, HasDirWalk G u u L) :
    ∃ k, k ≤ L ∧ HasDirectedCycleOfLength G k := by
  let P : ℕ → Prop := fun k => 0 < k ∧ ∃ u : V, HasDirWalk G u u k
  have hP : ∃ k, P k := ⟨L, hLpos, hex⟩
  let k := Nat.find hP
  have hk_spec : P k := Nat.find_spec hP
  have hk_le : k ≤ L := Nat.find_min' hP ⟨hLpos, hex⟩
  obtain ⟨hkpos, u, w, h0, hL, hstep⟩ := hk_spec
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    have hs := hstep ⟨0, by omega⟩
    have h1 : w ⟨0, by omega⟩ = u := h0
    have h2 : w ⟨1, by omega⟩ = u := by rw [← hL]; congr 1; exact Fin.ext (show 1 = k by omega)
    rw [h1, h2] at hs
    exact hloop u hs
  let c : Fin k → V := fun i => w ⟨i.val, by omega⟩
  have hc_adj : ∀ i : Fin k, G.Adj (c i) (c (finRotate k i)) := by
    intro i
    dsimp only [c]
    by_cases hlast : i.val + 1 = k
    · have hrot : (finRotate k i).val = 0 := by rw [finRotate_val, if_pos hlast]
      have h1 : w ⟨(finRotate k i).val, by omega⟩ = u := by
        rw [← h0]; congr 1; exact Fin.ext hrot
      have h2 : w ⟨i.val + 1, by omega⟩ = u := by
        rw [← hL]; congr 1; exact Fin.ext hlast
      have hs := hstep i
      rw [h2] at hs
      rwa [h1]
    · have hlt : i.val + 1 < k := by omega
      have hrot : (finRotate k i).val = i.val + 1 := by rw [finRotate_val, if_neg hlast]
      have h1 : w ⟨(finRotate k i).val, by omega⟩ = w ⟨i.val + 1, by omega⟩ := by
        congr 1; exact Fin.ext hrot
      rw [h1]
      exact hstep i
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hlt_pair : ∃ a b : Fin k, a.val < b.val ∧ w ⟨a.val, by omega⟩ = w ⟨b.val, by omega⟩ := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    obtain ⟨a, b, hab, heq⟩ := hlt_pair
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < k := by omega
    have hwalk : HasDirWalk G (w ⟨a.val, by omega⟩) (w ⟨a.val, by omega⟩) d := by
      refine ⟨fun t => w ⟨a.val + t.val, by omega⟩, ?_, ?_, ?_⟩
      · congr 1
      · dsimp only; rw [heq]; congr 1; exact Fin.ext (by dsimp [d]; omega)
      · intro t
        exact hstep ⟨a.val + t.val, by omega⟩
    exact Nat.find_min hP hd_lt ⟨hd_pos, w ⟨a.val, by omega⟩, hwalk⟩
  exact ⟨k, hk_le, hk2, c, hc_inj, hc_adj⟩

/-- Internal successor walk in a nonempty finset yields a cycle of length <= |S|. -/
private lemma cycle_in_finset {V : Type} {G : Digraph V}
    (hloop : ∀ v, ¬ G.Adj v v) (S : Finset V) (hS : S.Nonempty)
    (hsucc : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    ∃ k, k ≤ S.card ∧ HasDirectedCycleOfLength G k := by
  choose f hfS hfadj using hsucc
  obtain ⟨x0, hx0⟩ := hS
  let seq : ℕ → S := Nat.rec ⟨x0, hx0⟩ (fun _ s => ⟨f s.val s.property, hfS s.val s.property⟩)
  have hnotinj : ¬ Function.Injective (fun i : Fin (S.card + 1) => seq i.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  have hlt_pair : ∃ a b : ℕ, a < b ∧ b ≤ S.card ∧ seq a = seq b := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨i.val, j.val, h, by omega, hij⟩
    · exact ⟨j.val, i.val, h, by omega, hij.symm⟩
  obtain ⟨a, b, hab, hb, heq⟩ := hlt_pair
  have hwalk : HasDirWalk G (seq a).val (seq a).val (b - a) := by
    refine ⟨fun t => (seq (a + t.val)).val, ?_, ?_, ?_⟩
    · dsimp only; simp
    · dsimp only
      have hab_eq : a + (b - a) = b := by omega
      rw [hab_eq, heq]
    · intro t
      dsimp only
      rw [show a + (t.val + 1) = (a + t.val) + 1 by omega]
      exact hfadj (seq (a + t.val)).val (seq (a + t.val)).property
  exact cycle_of_closed_walk hloop (by omega) ⟨(seq a).val, hwalk⟩ |> fun ⟨k, hk, hc⟩ => ⟨k, by omega, hc⟩

/-- Exterior out-neighborhood of a vertex set `S`. -/
private noncomputable def outExt {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset V :=
  (S.biUnion fun x => Finset.univ.filter fun y => G.Adj x y) \ S

/-- Caccetta-Haggkvist for minimum outdegree at least 2 (all finite nonempty loopless digraphs). -/
private lemma ch_r2 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 2 ≤ outdegree G v) :
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ ∧ HasDirectedCycleOfLength G k := by
  classical
  set n : ℕ := Fintype.card V
  have hn_ge3 : 3 ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h1 : (Finset.univ.filter fun w => G.Adj v w).card ≥ 2 := hdeg v
    have h2 : (Finset.univ.filter fun w => G.Adj v w) ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun heq => hloop v (heq ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ _⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h3
    omega
  have hex_cand : ∃ m : ℕ, ∃ S : Finset V, S.card = m ∧ S.Nonempty ∧ (outExt G S).card ≤ 1 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨(Finset.univ.erase v).card, Finset.univ.erase v, rfl, ?_, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard : (Finset.univ.erase v).card = 0 := by rw [hemp]; simp
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
      omega
    · have hsub : outExt G (Finset.univ.erase v) ⊆ {v} := by
        intro w hw
        have hnot := (Finset.mem_sdiff.mp hw).2
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hnot
        exact Finset.mem_singleton.mpr hnot
      exact (Finset.card_le_card hsub).trans (by simp)
  let sMin := Nat.find hex_cand
  obtain ⟨S, hScard, hSne, hSext⟩ := Nat.find_spec hex_cand
  have hmin : ∀ T : Finset V, T.Nonempty → T.card < S.card → 2 ≤ (outExt G T).card := by
    intro T hTne hTlt
    by_contra hlt
    have : ∃ S' : Finset V, S'.card = T.card ∧ S'.Nonempty ∧ (outExt G S').card ≤ 1 :=
      ⟨T, rfl, hTne, by omega⟩
    exact Nat.find_min hex_cand (by omega : T.card < sMin) this
  have hceil : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
    have hq : ((n : ℚ) / 2) ≤ ((n + 1) / 2 : ℕ) := by
      have : n ≤ 2 * ((n + 1) / 2) := by omega
      linarith [show (n : ℚ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℚ) by exact_mod_cast this]
    have hgt : (((n + 1) / 2 - 1 : ℕ) : ℚ) < (n : ℚ) / 2 := by
      have : 2 * ((n + 1) / 2 - 1) < n := by omega
      linarith [show (2 : ℚ) * (((n + 1) / 2 - 1 : ℕ) : ℚ) < (n : ℚ) by exact_mod_cast this]
    exact le_antisymm (Nat.ceil_le.mpr hq) (by
      by_contra hlt
      have hle : ⌈(n : ℚ) / 2⌉₊ ≤ (n + 1) / 2 - 1 := by omega
      have hle_q : (⌈(n : ℚ) / 2⌉₊ : ℚ) ≤ (((n + 1) / 2 - 1 : ℕ) : ℚ) := by exact_mod_cast hle
      linarith [Nat.le_ceil ((n : ℚ) / 2)])
  rw [hceil]
  by_cases hsmall : S.card ≤ (n + 1) / 2
  · have hsucc : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y := by
      intro x hx
      have hxout : (Finset.univ.filter fun w => G.Adj x w).card ≥ 2 := hdeg x
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ.filter fun w => G.Adj x w) ⊆ outExt G S := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hw⟩, fun hwS => hno w hwS hadj⟩
      have := (Finset.card_le_card hsub).trans hSext
      omega
    obtain ⟨k, hk, hc⟩ := cycle_in_finset hloop S hSne hsucc
    exact ⟨k, hk.trans hsmall, hc⟩
  · -- Large S: |S| > (n+1)/2, so |S^c| < |S| and |outExt G S| = 1
    have hSbig : (n + 1) / 2 < S.card := Nat.lt_of_not_ge hsmall
    have hScard_ge2 : 2 ≤ S.card := by omega
    have hSext_eq1 : (outExt G S).card = 1 := by
      by_contra hne1
      have hemp : outExt G S = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨v, hv⟩ := hSne
      let T := S.erase v
      have hTne : T.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega)
      have hTlt : T.card < S.card := by rw [Finset.card_erase_of_mem hv]; omega
      have hText : outExt G T ⊆ {v} := by
        intro w hw
        obtain ⟨hbi, hnotT⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨x, hxT, hxw⟩ := Finset.mem_biUnion.mp hbi
        by_cases hwS : w ∈ S
        · have : w = v := by
            by_contra hwv
            exact hnotT (Finset.mem_erase.mpr ⟨hwv, hwS⟩)
          exact Finset.mem_singleton.mpr this
        · have : w ∈ outExt G S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_of_mem_erase hxT, hxw⟩, hwS⟩
          rw [hemp] at this
          exact absurd this (Finset.notMem_empty w)
      have h2 := hmin T hTne hTlt
      have h1 : (outExt G T).card ≤ 1 := by simpa using Finset.card_le_card hText
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hSext_eq1
    have hz_mem : z ∈ outExt G S := by rw [hz_eq]; exact Finset.mem_singleton_self z
    have hz_notS : z ∉ S := (Finset.mem_sdiff.mp hz_mem).2
    -- One-step reachability expansion
    let stepSet : Finset V → Finset V := fun R => R ∪ outExt G R
    have hstep_sub : ∀ R, R ⊆ stepSet R := fun R => Finset.subset_union_left
    have hstep_card : ∀ R, (stepSet R).card = R.card + (outExt G R).card := by
      intro R
      exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
    -- Phase 1: BFS from {z} until hitting S
    let R : ℕ → Finset V := Nat.rec {z} (fun _ cur => stepSet cur)
    have hR_mono : ∀ i j, i ≤ j → R i ⊆ R j := by
      intro i j hij
      induction hij with
      | refl => exact Finset.Subset.refl _
      | step _ ih => exact ih.trans (hstep_sub _)
    have hR_ne : ∀ t, (R t).Nonempty := fun t => ⟨z, hR_mono 0 t (Nat.zero_le t) (Finset.mem_singleton_self z)⟩
    have hR_walk : ∀ t (w : V), w ∈ R t → ∃ s ≤ t, HasDirWalk G z w s := by
      intro t
      induction t with
      | zero =>
        intro w hw
        have hwz : w = z := Finset.mem_singleton.mp hw
        rw [hwz]
        exact ⟨0, le_rfl, hasDirWalk_zero G z⟩
      | succ t ih =>
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · obtain ⟨s, hs, hws⟩ := ih w h1
          exact ⟨s, by omega, hws⟩
        · obtain ⟨hbi, _⟩ := Finset.mem_sdiff.mp h2
          obtain ⟨x, hxR, hxw⟩ := Finset.mem_biUnion.mp hbi
          obtain ⟨s, hs, hxs⟩ := ih x hxR
          exact ⟨s + 1, by omega, hasDirWalk_snoc hxs (Finset.mem_filter.mp hxw).2⟩
    have hR_grow : ∀ t, (R t ∩ S = ∅) → 1 + 2 * t ≤ (R t).card := by
      intro t
      induction t with
      | zero => intro _; simp [R]
      | succ t ih =>
        intro hdisj
        have hdisj_prev : R t ∩ S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem] at hdisj ⊢
          intro x hx
          exact hdisj x (Finset.mem_inter.mpr ⟨hstep_sub _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
        have hsub_compl : R t ⊆ Sᶜ := by
          intro x hx
          refine Finset.mem_compl.mpr fun hxS => ?_
          have : x ∈ R t ∩ S := Finset.mem_inter.mpr ⟨hx, hxS⟩
          rw [hdisj_prev] at this
          exact absurd this (Finset.notMem_empty x)
        have hcard_lt : (R t).card < S.card := by
          have h1 := Finset.card_le_card hsub_compl
          rw [Finset.card_compl] at h1
          omega
        have h2 := hmin (R t) (hR_ne t) hcard_lt
        have hih := ih hdisj_prev
        change 1 + 2 * (t + 1) ≤ (stepSet (R t)).card
        rw [hstep_card]
        omega
    have hex_hit : ∃ t : ℕ, (R t ∩ S).Nonempty := by
      by_contra hno
      push Not at hno
      have hdisj : R n ∩ S = ∅ := hno n
      have h1 := hR_grow n hdisj
      have h2 := Finset.card_le_univ (R n)
      omega
    let l := Nat.find hex_hit
    have hl_spec : (R l ∩ S).Nonempty := Nat.find_spec hex_hit
    have hl_pos : 0 < l := by
      by_contra h0
      have hl0 : l = 0 := by omega
      rw [hl0] at hl_spec
      obtain ⟨x, hx⟩ := hl_spec
      have : x = z := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      exact hz_notS (this ▸ (Finset.mem_inter.mp hx).2)
    have hl_prev_empty : R (l - 1) ∩ S = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (Nat.find_min hex_hit (by omega : l - 1 < l))
    let A := R l ∩ S
    have hA_bound : 1 + 2 * l ≤ (Sᶜ).card + A.card := by
      have hprev_sub : R (l - 1) ⊆ Sᶜ := by
        intro x hx
        refine Finset.mem_compl.mpr fun hxS => ?_
        have : x ∈ R (l - 1) ∩ S := Finset.mem_inter.mpr ⟨hx, hxS⟩
        rw [hl_prev_empty] at this
        exact absurd this (Finset.notMem_empty x)
      have hprev_lt : (R (l - 1)).card < S.card := by
        have h1 := Finset.card_le_card hprev_sub
        rw [Finset.card_compl] at h1
        omega
      have h2 := hmin (R (l - 1)) (hR_ne (l - 1)) hprev_lt
      have hgrow := hR_grow (l - 1) hl_prev_empty
      have hRl_eq : R l = stepSet (R (l - 1)) := by
        have : l = (l - 1) + 1 := by omega
        conv_lhs => rw [this]
      have hRl_card : 1 + 2 * l ≤ (R l).card := by
        rw [hRl_eq, hstep_card]; omega
      have hRl_sub : R l ⊆ Sᶜ ∪ A := by
        intro x hx
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hxS)
      have hle := (Finset.card_le_card hRl_sub).trans (Finset.card_union_le _ _)
      omega
    -- Phase 2: BFS from A until hitting z
    let Q : ℕ → Finset V := Nat.rec A (fun _ cur => stepSet cur)
    have hQ_mono : ∀ i j, i ≤ j → Q i ⊆ Q j := by
      intro i j hij
      induction hij with
      | refl => exact Finset.Subset.refl _
      | step _ ih => exact ih.trans (hstep_sub _)
    have hQ_ne : ∀ t, (Q t).Nonempty := fun t => hl_spec.mono (hQ_mono 0 t (Nat.zero_le t))
    have hQ_walk : ∀ t (w : V), w ∈ Q t → ∃ a ∈ A, ∃ s ≤ t, HasDirWalk G a w s := by
      intro t
      induction t with
      | zero =>
        intro w hw
        exact ⟨w, hw, 0, le_rfl, hasDirWalk_zero G w⟩
      | succ t ih =>
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · obtain ⟨a, ha, s, hs, hws⟩ := ih w h1
          exact ⟨a, ha, s, by omega, hws⟩
        · obtain ⟨hbi, _⟩ := Finset.mem_sdiff.mp h2
          obtain ⟨x, hxQ, hxw⟩ := Finset.mem_biUnion.mp hbi
          obtain ⟨a, ha, s, hs, hxs⟩ := ih x hxQ
          exact ⟨a, ha, s + 1, by omega, hasDirWalk_snoc hxs (Finset.mem_filter.mp hxw).2⟩
    have hQ_subS : ∀ t, z ∉ Q t → Q t ⊆ S := by
      intro t
      induction t with
      | zero => intro _; exact Finset.inter_subset_right
      | succ t ih =>
        intro hnz
        have hnz_prev : z ∉ Q t := fun hz => hnz (hstep_sub _ hz)
        have hsub_prev := ih hnz_prev
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact hsub_prev h1
        · obtain ⟨hbi, _⟩ := Finset.mem_sdiff.mp h2
          obtain ⟨x, hxQ, hxw⟩ := Finset.mem_biUnion.mp hbi
          by_contra hwS
          have hw_ext : w ∈ outExt G S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hsub_prev hxQ, hxw⟩, hwS⟩
          rw [hz_eq, Finset.mem_singleton] at hw_ext
          exact hnz (hw_ext ▸ hw)
    have hQ_grow : ∀ t, z ∉ Q t → A.card + 2 * t ≤ (Q t).card := by
      intro t
      induction t with
      | zero => intro _; simp [Q]
      | succ t ih =>
        intro hnz
        have hnz_prev : z ∉ Q t := fun hz => hnz (hstep_sub _ hz)
        have hsub_prev := hQ_subS t hnz_prev
        have hneS : Q t ≠ S := by
          intro heq
          have hz_in : z ∈ Q (t + 1) := by
            change z ∈ stepSet (Q t)
            rw [heq]
            exact Finset.mem_union_right _ hz_mem
          exact hnz hz_in
        have hlt_prev : (Q t).card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_prev, hneS⟩)
        have h2 := hmin (Q t) (hQ_ne t) hlt_prev
        have hih := ih hnz_prev
        change A.card + 2 * (t + 1) ≤ (stepSet (Q t)).card
        rw [hstep_card]
        omega
    have hex_z : ∃ t : ℕ, z ∈ Q t := by
      refine Classical.byContradiction fun hno => ?_
      have h1 := hQ_grow n (fun hz => hno ⟨n, hz⟩)
      have h2 := Finset.card_le_univ (Q n)
      omega
    let m := @Nat.find (fun t => z ∈ Q t) (Classical.decPred _) hex_z
    have hm_spec : z ∈ Q m := @Nat.find_spec (fun t => z ∈ Q t) (Classical.decPred _) hex_z
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_spec
      exact hz_notS (Finset.mem_inter.mp hm_spec).2
    have hB_bound : A.card + 2 * (m - 1) ≤ S.card := by
      have hnz : z ∉ Q (m - 1) := @Nat.find_min (fun t => z ∈ Q t) (Classical.decPred _) hex_z _ (by omega : m - 1 < m)
      have h1 := hQ_grow (m - 1) hnz
      have h2 := Finset.card_le_card (hQ_subS (m - 1) hnz)
      omega
    -- Combine bounds: l + m <= (n + 1) / 2
    have hcompl_add : (Sᶜ).card + S.card = n := Finset.card_compl_add_card S
    have hlm_le : l + m ≤ (n + 1) / 2 := by omega
    obtain ⟨a, haA, s2, hs2, hwalk_az⟩ := hQ_walk m z hm_spec
    obtain ⟨s1, hs1, hwalk_za⟩ := hR_walk l a (Finset.mem_inter.mp haA).1
    have hs1_pos : 0 < s1 := by
      by_contra h0
      have heq0 : s1 = 0 := by omega
      subst heq0
      obtain ⟨w, hw0, hwL, _⟩ := hwalk_za
      have : z = a := by rw [← hw0, ← hwL]
      exact hz_notS (this ▸ (Finset.mem_inter.mp haA).2)
    have hclosed : HasDirWalk G z z (s1 + s2) := hasDirWalk_trans hwalk_za hwalk_az
    obtain ⟨k, hk, hc⟩ := cycle_of_closed_walk hloop (by omega) ⟨z, hclosed⟩
    exact ⟨k, by omega, hc⟩

/-- Caccetta-Haggkvist for `n <= 9`, `r = 3` (cycle of length at most 3). -/
private lemma ch_r3_le9 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 9) (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 3 ≤ outdegree G v) :
    ∃ k, k ≤ 3 ∧ HasDirectedCycleOfLength G k := by
  by_contra hno
  push Not at hno
  have hno2 : ∀ x y : V, G.Adj x y → ¬ G.Adj y x := by
    intro x y hxy hyx
    have hxy_ne : x ≠ y := by rintro rfl; exact hloop x hxy
    refine hno 2 (by omega) ⟨by omega, ![x, y], ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i; exact hxy; exact hyx
  have hno3 : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj z x := by
    intro x y z hxy hyz hzx
    have h1 : x ≠ y := by rintro rfl; exact hloop x hxy
    have h2 : y ≠ z := by rintro rfl; exact hloop y hyz
    have h3 : z ≠ x := by rintro rfl; exact hloop z hzx
    refine hno 3 (by omega) ⟨by omega, ![x, y, z], ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i; exact hxy; exact hyz; exact hzx
  -- Find a vertex v of indegree at least 3 by double-counting arcs
  have hsum_eq : ∑ v : V, (Finset.univ.filter fun u => G.Adj u v).card =
      ∑ u : V, outdegree G u := by
    simp_rw [outdegree, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge : 3 * Fintype.card V ≤ ∑ v : V, (Finset.univ.filter fun u => G.Adj u v).card := by
    rw [hsum_eq]
    calc 3 * Fintype.card V = ∑ _u : V, 3 := by simp [mul_comm]
      _ ≤ ∑ u : V, outdegree G u := Finset.sum_le_sum fun u _ => hdeg u
  obtain ⟨v, hv_in⟩ : ∃ v : V, 3 ≤ (Finset.univ.filter fun u => G.Adj u v).card := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ v : V, (Finset.univ.filter fun u => G.Adj u v).card < 3 * Fintype.card V := by
      have : ∑ v : V, (Finset.univ.filter fun u => G.Adj u v).card ≤ ∑ _v : V, 2 :=
        Finset.sum_le_sum fun v _ => Nat.le_of_lt_succ (hlt v)
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    omega
  let Np : Finset V := Finset.univ.filter fun w => G.Adj v w
  let Nm : Finset V := Finset.univ.filter fun u => G.Adj u v
  let R : Finset V := Finset.univ \ (insert v (Np ∪ Nm))
  have hNp_ge3 : 3 ≤ Np.card := hdeg v
  have hNm_ge3 : 3 ≤ Nm.card := hv_in
  have hv_notNp : v ∉ Np := fun h => hloop v (Finset.mem_filter.mp h).2
  have hv_notNm : v ∉ Nm := fun h => hloop v (Finset.mem_filter.mp h).2
  have hdisj : Disjoint Np Nm := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hno2 v w (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpart : 1 + Np.card + Nm.card + R.card = Fintype.card V := by
    have hsub : insert v (Np ∪ Nm) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_sdiff_of_subset hsub
    have h2 : (insert v (Np ∪ Nm)).card = 1 + (Np ∪ Nm).card := by
      rw [Finset.card_insert_of_notMem (by simp [hv_notNp, hv_notNm])]; omega
    have h3 : (Np ∪ Nm).card = Np.card + Nm.card := Finset.card_union_of_disjoint hdisj
    rw [Finset.card_univ] at h1
    change 1 + Np.card + Nm.card + (Finset.univ \ insert v (Np ∪ Nm)).card = Fintype.card V
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  have hint_deg : ∀ u ∈ Np, 3 ≤ (Finset.univ.filter fun w => G.Adj u w ∧ w ∈ Np).card + R.card := by
    intro u hu
    have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
    have hsub : (Finset.univ.filter fun w => G.Adj u w) ⊆
        (Finset.univ.filter fun w => G.Adj u w ∧ w ∈ Np) ∪ R := by
      intro w hw
      have huw : G.Adj u w := (Finset.mem_filter.mp hw).2
      by_cases hwNp : w ∈ Np
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hwNp⟩)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨?_, hwNp, ?_⟩
        · intro hwv; rw [hwv] at huw; exact hno2 v u hvu huw
        · intro hwNm; exact hno3 v u w hvu huw (Finset.mem_filter.mp hwNm).2
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdu := hdeg u
    rw [outdegree] at hdu
    omega
  by_cases hNp3 : Np.card = 3
  · have hsucc : ∀ u ∈ Np, ∃ w ∈ Np, G.Adj u w := by
      intro u hu
      have hi := hint_deg u hu
      have hpos : 0 < (Finset.univ.filter fun w => G.Adj u w ∧ w ∈ Np).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (Finset.mem_filter.mp hw).2.2, (Finset.mem_filter.mp hw).2.1⟩
    obtain ⟨k, hk, hc⟩ := cycle_in_finset hloop Np (Finset.card_pos.mp (by omega)) hsucc
    exact hno k (by omega) hc
  · have hR_le1 : R.card ≤ 1 := by omega
    have : Nonempty Np := (Finset.card_pos.mp (by omega)).to_subtype
    let H : Digraph Np := ⟨fun a b => G.Adj a.val b.val⟩
    have hHloop : ∀ a : Np, ¬ H.Adj a a := fun a => hloop a.val
    have hHdeg : ∀ a : Np, 2 ≤ outdegree H a := by
      intro a
      have hi := hint_deg a.val a.property
      have hbij : (Finset.univ.filter fun b : Np => H.Adj a b).card =
          (Finset.univ.filter fun w => G.Adj a.val w ∧ w ∈ Np).card := by
        refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
        · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2, b.property⟩
        · intro b1 _ b2 _ h; exact Subtype.ext h
        · intro w hw
          have hm := (Finset.mem_filter.mp hw).2
          exact ⟨⟨w, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [outdegree, hbij]
      omega
    obtain ⟨k, hk, hk2, c, hcinj, hcadj⟩ := ch_r2 H hHloop hHdeg
    have hcard_le5 : Fintype.card Np ≤ 5 := by rw [Fintype.card_coe]; omega
    have hk_le3 : k ≤ 3 := by
      have hq : ((Fintype.card Np : ℚ) / 2) ≤ (3 : ℕ) := by
        push_cast; linarith [show (Fintype.card Np : ℚ) ≤ 5 by exact_mod_cast hcard_le5]
      exact hk.trans (Nat.ceil_le.mpr hq)
    exact hno k hk_le3 ⟨hk2, fun i => (c i).val, Subtype.val_injective.comp hcinj, hcadj⟩

theorem main : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H1_R1.H1 := by
  intro V _ _ G _ r hn hr hloop hdeg hcases
  set n : ℕ := Fintype.card V
  have hr_cases : r = 2 ∨ (r = 3 ∧ n ≤ 9) := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases hr_cases with rfl | ⟨rfl, hn9⟩
  · exact ch_r2 G hloop hdeg
  · obtain ⟨k, hk3, hc⟩ := ch_r3_le9 G hn9 hloop hdeg
    have hn_ge7 : 7 ≤ n := by
      rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hceil3 : 3 ≤ ⌈(n : ℚ) / 3⌉₊ := by
      by_contra hlt
      have hle : ⌈(n : ℚ) / 3⌉₊ ≤ 2 := by omega
      have h1 : (n : ℚ) / 3 ≤ 2 := (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have h2 : (7 : ℚ) ≤ n := by exact_mod_cast hn_ge7
      linarith
    exact ⟨k, hk3.trans hceil3, hc⟩

end OMA.P_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H1_R1.H1 :=
  OMA.P_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H1_R1_H1.main
