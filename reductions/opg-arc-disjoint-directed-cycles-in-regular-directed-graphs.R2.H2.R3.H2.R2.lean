import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3
import Mathlib

-- Credit: @aasper03

/-!
In order at least twice the degree, a reciprocal perfect matching supplies
enough digons to make up the difference between the target for degree k and
the target for degree k - 1. Deleting its two arcs at each matched pair lowers
the in- and out-degree by one. This gives a strong induction step for k ≥ 5
even when the full reciprocal graph is irregular.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3_H2_R2

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

private lemma isDirectedCycle_cast {V : Type} {G : Digraph V} {a b : ℕ} (h : a = b)
    (f : Fin a → V) (hf : IsDirectedCycle G f) :
    IsDirectedCycle G (cast (by rw [h]) f : Fin b → V) := by
  subst h; exact hf

private lemma arcSet_cast {V : Type} {a b : ℕ} (h : a = b) (f : Fin a → V) :
    arcSet (cast (by rw [h]) f : Fin b → V) = arcSet f := by
  subst h; rfl

private theorem sum_rec_deg_eq_two_mul_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) :
    (∑ v : V, (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card) =
      2 * ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard := by
  classical
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let Rf : Finset (Sym2 V) := (Set.toFinite R).toFinset
  have hnc : R.ncard = Rf.card := by
    rw [Set.ncard_eq_toFinset_card R (Set.toFinite R)]
  rw [hnc]
  let P : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
  have hsum : (∑ v : V, (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card) = P.card := by
    let fiber : V → Finset (V × V) := fun v =>
      (univ.filter fun w => G.Adj v w ∧ G.Adj w v).image (fun w => (v, w))
    have h1 : P = univ.biUnion fiber := by
      ext ⟨v, w⟩
      simp [P, fiber]
    have hdis : Set.PairwiseDisjoint ((univ : Finset V) : Set V) fiber := by
      intro x _ y _ hxy
      change Disjoint (fiber x) (fiber y)
      rw [Finset.disjoint_left]
      intro p hpx hpy
      simp only [fiber, mem_image] at hpx hpy
      rcases hpx with ⟨w1, _, rfl⟩
      rcases hpy with ⟨w2, _, h2⟩
      exact hxy (Prod.mk.inj h2).1.symm
    rw [h1, card_biUnion hdis]
    apply Finset.sum_congr rfl
    intro v _
    exact (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
  rw [hsum]
  have hfiber : P.card = ∑ e ∈ Rf, (P.filter fun p => s(p.1, p.2) = e).card := by
    have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ Rf := by
      intro p hp
      simp only [P, mem_filter, mem_univ, true_and] at hp
      rw [Set.Finite.mem_toFinset]
      exact ⟨p.1, p.2, rfl, hp.1, hp.2⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.card_eq_sum_ones]
  rw [hfiber]
  have heach : ∀ e ∈ Rf, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    obtain ⟨u, v, rfl, huv, hvu⟩ := he
    have huv_ne : u ≠ v := fun h => hloop u (h ▸ huv)
    have hset : P.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [P, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨huv, hvu⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hvu, huv⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, card_pair]
    intro h
    exact huv_ne (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

private def HasReciprocalMatching {V : Type} (G : Digraph V) : Prop :=
  ∃ f : V → V, Function.Involutive f ∧ ∀ v, G.Adj v (f v)

private theorem peel_matching {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hloop : ∀ v, ¬ G.Adj v v) (horder : 2 * k ≤ Fintype.card V)
    (f : V → V) (hf : Function.Involutive f) (hadj : ∀ u, G.Adj u (f u))
    (acycLen : Fin (k.choose 2) → ℕ)
    (acyc : ∀ i, Fin (acycLen i) → V)
    (hac_A : ∀ j, IsDirectedCycle (⟨fun u v => G.Adj u v ∧ v ≠ f u⟩ : Digraph V) (acyc j))
    (hadis_A : ∀ i j, i ≠ j → Disjoint (arcSet (acyc i)) (arcSet (acyc j))) :
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let B : Digraph V := ⟨fun u v => f u = v⟩
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ B.Adj u v ∧ B.Adj v u}
  let d : ℕ := R.ncard
  let r : ℕ := k.choose 2
  let Rf : Finset (Sym2 V) := (Set.toFinite R).toFinset
  have hd_eq : Rf.card = d := (Set.ncard_eq_toFinset_card R (Set.toFinite R)).symm
  have hB_loop (u : V) : ¬ B.Adj u u := by
    intro he
    change f u = u at he
    exact hloop u (by simpa only [he] using hadj u)
  have hcard : ∀ u : V, (univ.filter (fun v => B.Adj u v ∧ B.Adj v u)).card = 1 := by
    intro u
    have h : univ.filter (fun v => B.Adj u v ∧ B.Adj v u) = {f u} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_singleton, B]
      exact ⟨fun hv => hv.1.symm, fun hv => ⟨hv.symm, hv.symm ▸ hf u⟩⟩
    rw [h, card_singleton]
  have hsum := sum_rec_deg_eq_two_mul_ncard B hB_loop
  change (∑ u : V, (univ.filter (fun v => B.Adj u v ∧ B.Adj v u)).card) = 2 * d at hsum
  simp_rw [hcard, sum_const, smul_eq_mul, card_univ, mul_one] at hsum
  have hcap : (k + 1).choose 2 ≤ d + r := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change k + k.choose 2 ≤ d + k.choose 2
    omega
  -- Pack the d digons from Rf
  let eqv : Fin d ≃ Rf := (Fintype.equivFinOfCardEq (by simp [hd_eq])).symm
  let digonPair : Fin d → V × V := fun j =>
    let he : ∃ u v, (eqv j).1 = s(u, v) ∧ B.Adj u v ∧ B.Adj v u :=
      (Set.Finite.mem_toFinset (Set.toFinite R)).mp (eqv j).2
    (he.choose, he.choose_spec.choose)
  have digonSpec : ∀ j : Fin d,
      (eqv j).1 = s((digonPair j).1, (digonPair j).2) ∧
      B.Adj (digonPair j).1 (digonPair j).2 ∧
      B.Adj (digonPair j).2 (digonPair j).1 := by
    intro j
    let he : ∃ u v, (eqv j).1 = s(u, v) ∧ B.Adj u v ∧ B.Adj v u :=
      (Set.Finite.mem_toFinset (Set.toFinite R)).mp (eqv j).2
    exact he.choose_spec.choose_spec
  let dc : Fin d → Fin 2 → V := fun j => ![(digonPair j).1, (digonPair j).2]
  have hdc : ∀ j : Fin d, IsDirectedCycle G (dc j) := by
    intro j
    have ⟨_, huv, hvu⟩ := digonSpec j
    have hne : (digonPair j).1 ≠ (digonPair j).2 := fun h => hB_loop _ (h ▸ huv)
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [dc] at hab ⊢
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
    · intro a
      fin_cases a
      · change G.Adj (digonPair j).1 (digonPair j).2
        change f (digonPair j).1 = (digonPair j).2 at huv
        simpa only [huv] using hadj (digonPair j).1
      · change G.Adj (digonPair j).2 (digonPair j).1
        change f (digonPair j).2 = (digonPair j).1 at hvu
        simpa only [hvu] using hadj (digonPair j).2
  have hdc_sym : ∀ j : Fin d, ∀ p ∈ arcSet (dc j),
      s(p.1, p.2) = (eqv j).1 ∧ B.Adj p.1 p.2 ∧ B.Adj p.2 p.1 := by
    intro j p hp
    rcases hp with ⟨a, rfl⟩
    have ⟨hs, huv, hvu⟩ := digonSpec j
    fin_cases a
    · exact ⟨hs.symm, huv, hvu⟩
    · refine ⟨?_, hvu, huv⟩
      change s((digonPair j).2, (digonPair j).1) = (eqv j).1
      rw [Sym2.eq_swap]
      exact hs.symm
  have hddis : ∀ i j : Fin d, i ≠ j → Disjoint (arcSet (dc i)) (arcSet (dc j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hi := (hdc_sym i p hpi).1
    have hj := (hdc_sym j p hpj).1
    have : (eqv i).1 = (eqv j).1 := hi.symm.trans hj
    exact hij (eqv.injective (Subtype.ext this))
  have hpc_G : ∀ j : Fin r, IsDirectedCycle G (acyc j) := fun j =>
    ⟨(hac_A j).1, (hac_A j).2.1, fun i => ((hac_A j).2.2 i).1⟩
  have hdis_dp : ∀ (i : Fin d) (j : Fin r), Disjoint (arcSet (dc i)) (arcSet (acyc j)) := by
    intro i j
    rw [Set.disjoint_left]
    rintro p hp ⟨a, ha⟩
    have hsym : f p.1 = p.2 := (hdc_sym i p hp).2.1
    have hnot : p.2 ≠ f p.1 := by
      have := ((hac_A j).2.2 a).2
      rw [← ha]
      exact this
    exact hnot hsym.symm
  let len : Fin (d + r) → ℕ := Fin.addCases (fun _ : Fin d => 2) acycLen
  let cyc : ∀ j : Fin (d + r), Fin (len j) → V :=
    Fin.addCases (motive := fun j => Fin (len j) → V)
      (fun i => cast (by simp [len]) (dc i))
      (fun j => cast (by simp [len]) (acyc j))
  have allCycles : ∀ j, IsDirectedCycle G (cyc j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [cyc, Fin.addCases_left]
      exact isDirectedCycle_cast (by simp [len]) (dc i) (hdc i)
    · simp only [cyc, Fin.addCases_right]
      exact isDirectedCycle_cast (by simp [len]) (acyc i) (hpc_G i)
  have allDis : ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
    intro i j hij
    revert hij
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · intro h
        have h' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc, Fin.addCases_left]
        rw [arcSet_cast (by simp [len]) (dc i'), arcSet_cast (by simp [len]) (dc j')]
        exact hddis i' j' h'
      · intro _
        simp only [cyc, Fin.addCases_left, Fin.addCases_right]
        rw [arcSet_cast (by simp [len]) (dc i'), arcSet_cast (by simp [len]) (acyc j')]
        exact hdis_dp i' j'
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · intro _
        simp only [cyc, Fin.addCases_left, Fin.addCases_right]
        rw [arcSet_cast (by simp [len]) (acyc i'), arcSet_cast (by simp [len]) (dc j')]
        exact (hdis_dp j' i').symm
      · intro h
        have h' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc, Fin.addCases_right]
        rw [arcSet_cast (by simp [len]) (acyc i'), arcSet_cast (by simp [len]) (acyc j')]
        exact hadis_A i' j' h'

  refine ⟨fun j => len (Fin.castLE hcap j), fun j => cyc (Fin.castLE hcap j), ?_, ?_⟩
  · exact fun j => allCycles _
  · exact fun i j hij => allDis _ _ (fun h => hij (Fin.castLE_injective _ h))

/-- The small-order case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    Fintype.card V < 2 * k →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The degree-four case with order at least eight. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 4) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = 4) →
    8 ≤ Fintype.card V →
    ∃ (len : Fin 10 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- Larger degrees and orders without a reciprocal perfect matching. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 5 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    2 * k ≤ Fintype.card V →
    (¬ HasReciprocalMatching G) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → H3 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3.H2 := by
  classical
  intro h1 h2 h3 V _ _ _
  have prove (k : ℕ) : 4 ≤ k → ∀ (G : Digraph V) [DecidableRel G.Adj],
      (∀ v, ¬ G.Adj v v) →
      (∀ v, (univ.filter (G.Adj v)).card = k) →
      (∀ v, (univ.filter (fun u => G.Adj u v)).card = k) →
      ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
        (∀ j, IsDirectedCycle G (cyc j)) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk G _ hloop hout hin
      by_cases hd : Fintype.card V < 2 * k
      · exact h1 V G k hk hloop hout hin hd
      have hn := Nat.le_of_not_gt hd
      by_cases he : k = 4
      · subst k; exact h2 V G hloop hout hin hn
      by_cases hm : HasReciprocalMatching G
      · obtain ⟨f, hf, hadj⟩ := hm
        let A : Digraph V := ⟨fun u v => G.Adj u v ∧ v ≠ f u⟩
        let _ : DecidableRel A.Adj := Classical.decRel _
        have hOut (v : V) : (univ.filter (A.Adj v)).card = k - 1 := by
          have hs : univ.filter (A.Adj v) = (univ.filter (G.Adj v)).erase (f v) := by
            ext u
            simp [A, and_comm]
          rw [hs, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hadj v⟩), hout]
        have hIn (v : V) : (univ.filter (fun u => A.Adj u v)).card = k - 1 := by
          have hs : univ.filter (fun u => A.Adj u v) = (univ.filter (fun u => G.Adj u v)).erase (f v) := by
            ext u
            have hiff : v = f u ↔ u = f v := by
              constructor <;> intro h <;> rw [h, hf]
            simp [A, hiff, and_comm]
          have hv := hadj (f v)
          rw [hf] at hv
          have hv' : f v ∈ univ.filter (fun u => G.Adj u v) := mem_filter.mpr ⟨mem_univ _, hv⟩
          rw [hs, card_erase_of_mem hv', hin]
        have hpacked := ih (k - 1) (by omega) (by omega) A
          (fun v h => hloop v h.1) hOut hIn
        have hk' : k - 1 + 1 = k := by omega
        rw [hk'] at hpacked
        obtain ⟨len, cyc, hc, hdis⟩ := hpacked
        exact peel_matching G k hloop hn f hf hadj len cyc hc hdis
      · exact h3 V G k (by omega) hloop hout hin hn hm
  intro G _ k hk hloop hout hin
  exact prove k hk G hloop hout hin

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3_H2_R2
