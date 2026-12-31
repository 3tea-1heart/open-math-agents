import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H1_Proof
namespace Helpers

/- ## Section 1: Graph edge counting and cleared-denominator fractional sparse-half cut -/

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  simp only [crossEdges, Finset.sum_union hd]

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G B₁ B₂ A hd, crossEdges_comm, crossEdges_comm G B₂ A]

private lemma crossEdges_eq_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card := by
  rw [crossEdges_comm]; dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.filter_congr fun a _ => G.adj_comm b a)

private lemma crossEdges_empty_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : crossEdges G ∅ B = 0 := by
  simp [crossEdges]

private lemma crossEdges_empty_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : crossEdges G A ∅ = 0 := by
  simp [crossEdges]

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = crossEdges G S S := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  dsimp only [crossEdges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma induce_union_indep_right_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hdisj : Disjoint S U) (hU : G.IsIndepSet (U : Set V)) :
    (G.induce ((S ∪ U : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
  have h1 := two_mul_induce_edgeSet_ncard G (S ∪ U)
  have h2 := two_mul_induce_edgeSet_ncard G S
  have hU0 : crossEdges G U U = 0 := crossEdges_indep_eq_zero G U U (by simpa using hU)
  rw [crossEdges_union_left G S U (S ∪ U) hdisj, crossEdges_union_right G S S U hdisj,
    crossEdges_union_right G U S U hdisj, hU0, crossEdges_comm G U S] at h1
  omega

private lemma induce_union_indep_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = crossEdges G A B := by
  rw [induce_union_indep_right_edge_ncard G A B hdisj hB]
  have hA0 : crossEdges G A A = 0 := crossEdges_indep_eq_zero G A A (by simpa using hA)
  have h2 := two_mul_induce_edgeSet_ncard G A
  omega

private lemma four_color_edge_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.Coloring (Fin 4)) :
    let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
    G.edgeSet.ncard =
      crossEdges G (Cf 0) (Cf 1) + crossEdges G (Cf 0) (Cf 2) + crossEdges G (Cf 0) (Cf 3) +
      crossEdges G (Cf 1) (Cf 2) + crossEdges G (Cf 1) (Cf 3) + crossEdges G (Cf 2) (Cf 3) := by
  intro Cf
  have hind : ∀ i : Fin 4, G.IsIndepSet (Cf i : Set V) := fun i x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (Cf i) (Cf j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  have huniv : ((Cf 0 ∪ Cf 1 ∪ Cf 2 ∪ Cf 3 : Finset V) : Set V) = Set.univ := by
    ext w; simp only [Cf, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    generalize h : col w = k; fin_cases k <;> simp [h]
  have heq_univ : G.edgeSet.ncard = (G.induce ((Cf 0 ∪ Cf 1 ∪ Cf 2 ∪ Cf 3 : Finset V) : Set V)).edgeSet.ncard := by
    rw [huniv]
    symm
    refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he; rcases e with ⟨⟨x, _⟩, ⟨y, _⟩⟩; exact he
    · intro e₁ e₂ _ _ h
      rcases e₁ with ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩; rcases e₂ with ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩
      simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · intro e he; rcases e with ⟨x, y⟩
      exact ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), he, rfl⟩
  rw [heq_univ]
  rw [induce_union_indep_right_edge_ncard G (Cf 0 ∪ Cf 1 ∪ Cf 2) (Cf 3)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 3 (by decide), hdisj 1 3 (by decide)⟩, hdisj 2 3 (by decide)⟩)
    (hind 3)]
  rw [induce_union_indep_right_edge_ncard G (Cf 0 ∪ Cf 1) (Cf 2)
    (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩)
    (hind 2)]
  rw [induce_union_indep_edge_ncard G (Cf 0) (Cf 1) (hdisj 0 1 (by decide)) (hind 0) (hind 1)]
  rw [crossEdges_union_left G (Cf 0 ∪ Cf 1) (Cf 2) (Cf 3)
    (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩)]
  rw [crossEdges_union_left G (Cf 0) (Cf 1) (Cf 3) (hdisj 0 1 (by decide))]
  rw [crossEdges_union_left G (Cf 0) (Cf 1) (Cf 2) (hdisj 0 1 (by decide))]
  omega

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    (T : Finset V) (k : ℕ) (t : V) (ht : t ∈ T) :
    #T * #((T.powersetCard k).filter (fun U => t ∈ U)) = k * (#T).choose k := by
  cases k with
  | zero =>
    have hempty : (T.powersetCard 0).filter (fun U => t ∈ U) = ∅ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro ⟨_, h0⟩ hmem; subst h0; exact Finset.notMem_empty t hmem
    rw [hempty]; simp
  | succ k' =>
    have hcard : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) = (#T - 1).choose k' := by
      have hbij : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) =
          #((T.erase t).powersetCard k') := by
        refine Finset.card_bij (fun U _ => U.erase t) ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
          exact ⟨Finset.erase_subset_erase t hU.1.1, by rw [Finset.card_erase_of_mem hU.2, hU.1.2]; omega⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter] at hU₁ hU₂
          rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
        · intro W hW
          simp only [Finset.mem_powersetCard] at hW
          have hnt : t ∉ W := fun h => (Finset.notMem_erase t T) (hW.1 h)
          refine ⟨insert t W, ?_, Finset.erase_insert hnt⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset ht (hW.1.trans (Finset.erase_subset t T)),
            by rw [Finset.card_insert_of_notMem hnt, hW.2]⟩, Finset.mem_insert_self t W⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ht]
    rw [hcard]
    have hTpos : 1 ≤ #T := Finset.card_pos.mpr ⟨t, ht⟩
    have hrec := Nat.add_one_mul_choose_eq (#T - 1) k'
    have hsub : #T - 1 + 1 = #T := by omega
    rw [hsub] at hrec
    linarith

private lemma fractional_sparse_half_cleared {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S T : Finset V) (hdisj : Disjoint S T) (hTind : G.IsIndepSet (T : Set V))
    (hS : 2 * #S ≤ Fintype.card V) (hST : Fintype.card V ≤ 2 * (#S + #T)) :
    let n : ℚ := Fintype.card V
    let wS : ℚ := (#S : ℚ) / n
    let wT : ℚ := (#T : ℚ) / n
    50 * (wT * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
          (1 / 2 - wS) * ((crossEdges G S T : ℚ) / n ^ 2)) ≥ wT := by
  intro n wS wT
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  by_cases hT0 : #T = 0
  · have hwT : wT = 0 := by dsimp [wT]; rw [hT0]; simp
    have h12S : 0 ≤ 1 / 2 - wS := by
      dsimp [wS]; rw [sub_nonneg, div_le_iff₀ hn_q]
      have : (2 * #S : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast hS
      linarith
    rw [hwT]; simp only [zero_mul, zero_div, zero_add]
    positivity
  · have hTpos : 0 < #T := Nat.pos_of_ne_zero hT0
    set k : ℕ := Fintype.card V / 2 - #S
    have hk_le : k ≤ #T := by omega
    have hch_pos : 0 < (#T).choose k := Nat.choose_pos hk_le
    have hU_bound : ∀ U ∈ T.powersetCard k,
        Fintype.card V ^ 2 ≤ 50 * ((G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U) := by
      intro U hU
      simp only [Finset.mem_powersetCard] at hU
      have hSU_disj : Disjoint S U := Disjoint.mono_right hU.1 hdisj
      have hU_ind : G.IsIndepSet (U : Set V) := fun x hx y hy hne hxy =>
        hTind (hU.1 hx) (hU.1 hy) hne hxy
      have hcard_SU : ((S ∪ U : Finset V) : Set V).ncard = Fintype.card V / 2 := by
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hSU_disj, hU.2]; omega
      have hhalf : 2 * ((S ∪ U : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
        rw [hcard_SU]; omega
      have hgt := hH ((S ∪ U : Finset V) : Set V) hhalf
      rw [induce_union_indep_right_edge_ncard G S U hSU_disj hU_ind] at hgt
      omega
    have hsum_le : (#T).choose k * Fintype.card V ^ 2 ≤
        50 * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard +
              ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have h1 := Finset.sum_le_sum hU_bound
      simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib] at h1
      exact h1
    have hdouble : #T * ∑ U ∈ T.powersetCard k, crossEdges G S U =
        k * (#T).choose k * crossEdges G S T := by
      have hswap : ∑ U ∈ T.powersetCard k, crossEdges G S U =
          ∑ t ∈ T, (S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)) := by
        simp_rw [crossEdges_eq_sum_right]
        have hstep : ∑ U ∈ T.powersetCard k, ∑ t ∈ U, (S.filter (fun s => G.Adj s t)).card =
            ∑ U ∈ T.powersetCard k, ∑ t ∈ T, if t ∈ U then (S.filter (fun s => G.Adj s t)).card else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ t ∈ T,
          #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U))) =
          k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by
        intro t ht
        have hc := card_powersetCard_filter_mem T k t ht
        calc #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)))
            = (S.filter (fun s => G.Adj s t)).card * (#T * #((T.powersetCard k).filter (fun U => t ∈ U))) := by ring
          _ = (S.filter (fun s => G.Adj s t)).card * (k * (#T).choose k) := by rw [hc]
          _ = k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← crossEdges_eq_sum_right]
    have hmulT : #T * ((#T).choose k * Fintype.card V ^ 2) ≤
        50 * (#T * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard) +
              #T * ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have := Nat.mul_le_mul_left (#T) hsum_le
      linarith
    rw [hdouble] at hmulT
    have hnat : #T * Fintype.card V ^ 2 ≤
        50 * (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T) := by
      have hfac : (#T).choose k * (#T * Fintype.card V ^ 2) ≤
          (#T).choose k * (50 * (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hfac hch_pos
    have hq : (#T : ℚ) * n ^ 2 ≤
        50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (k : ℚ) * (crossEdges G S T : ℚ)) := by
      dsimp only [n]; exact_mod_cast hnat
    have hk_le_q : (k : ℚ) ≤ n / 2 - (#S : ℚ) := by
      have : 2 * (k + #S) ≤ Fintype.card V := by omega
      have : (2 * (k + #S) : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast this
      linarith
    have hcr_nn : (0 : ℚ) ≤ (crossEdges G S T : ℚ) := by positivity
    have hq2 : (#T : ℚ) * n ^ 2 ≤
        50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (n / 2 - (#S : ℚ)) * (crossEdges G S T : ℚ)) := by
      nlinarith only [hq, hk_le_q, hcr_nn]
    have hn3 : (0 : ℚ) < n ^ 3 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq2 hn3.le
    have hL : (#T : ℚ) * n ^ 2 / n ^ 3 = wT := by dsimp [wT]; field_simp [hn_q.ne']
    have hR : 50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (n / 2 - (#S : ℚ)) * (crossEdges G S T : ℚ)) / n ^ 3 =
              50 * (wT * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
              (1 / 2 - wS) * ((crossEdges G S T : ℚ) / n ^ 2)) := by
      dsimp [wT, wS]; field_simp [hn_q.ne']; try ring
    linarith

/- ## Section 3: Exact Integer Degree-2 Putinar-SOS PreCut Leaf Verifier -/

private structure V7 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  deriving DecidableEq

private def zeroV7 : V7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
private def addV7 (a b : V7) : V7 := ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4, a.c5+b.c5, a.c6+b.c6⟩
private def negV7 (a : V7) : V7 := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6⟩
private def scaleV7 (c : ℤ) (a : V7) : V7 := ⟨c*a.c0, c*a.c1, c*a.c2, c*a.c3, c*a.c4, c*a.c5, c*a.c6⟩
private def x7ToV7 (a0 a1 a2 a3 a4 a5 a6 const : ℤ) : V7 :=
  ⟨const + a6, a0 - a6, a1 - a6, a2 - a6, a3 - a6, a4 - a6, a5 - a6⟩

private def evalLin (v : V7) (z0 z1 z2 z3 z4 z5 : ℚ) : ℚ :=
  (v.c0 : ℚ) + (v.c1 : ℚ) * z0 + (v.c2 : ℚ) * z1 + (v.c3 : ℚ) * z2 +
    (v.c4 : ℚ) * z3 + (v.c5 : ℚ) * z4 + (v.c6 : ℚ) * z5

private lemma evalLin_zero (z0 z1 z2 z3 z4 z5 : ℚ) : evalLin zeroV7 z0 z1 z2 z3 z4 z5 = 0 := by
  simp [evalLin, zeroV7]
private lemma evalLin_add (a b : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (addV7 a b) z0 z1 z2 z3 z4 z5 = evalLin a z0 z1 z2 z3 z4 z5 + evalLin b z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, addV7]; push_cast; ring
private lemma evalLin_neg (a : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (negV7 a) z0 z1 z2 z3 z4 z5 = -evalLin a z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, negV7]; push_cast; ring
private lemma evalLin_scale (c : ℤ) (a : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (scaleV7 c a) z0 z1 z2 z3 z4 z5 = (c : ℚ) * evalLin a z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, scaleV7]; push_cast; ring
private lemma evalLin_x7ToV7 (a0 a1 a2 a3 a4 a5 a6 const : ℤ) (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hsum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1) :
    evalLin (x7ToV7 a0 a1 a2 a3 a4 a5 a6 const) z0 z1 z2 z3 z4 z5 =
      (const : ℚ) + (a0 : ℚ)*z0 + (a1 : ℚ)*z1 + (a2 : ℚ)*z2 + (a3 : ℚ)*z3 +
        (a4 : ℚ)*z4 + (a5 : ℚ)*z5 + (a6 : ℚ)*z6 := by
  have hz6 : z6 = 1 - z0 - z1 - z2 - z3 - z4 - z5 := by linarith only [hsum]
  rw [hz6]; simp [evalLin, x7ToV7]; push_cast; ring

private structure V28 where
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  q3 : ℤ
  q4 : ℤ
  q5 : ℤ
  q6 : ℤ
  q7 : ℤ
  q8 : ℤ
  q9 : ℤ
  q10 : ℤ
  q11 : ℤ
  q12 : ℤ
  q13 : ℤ
  q14 : ℤ
  q15 : ℤ
  q16 : ℤ
  q17 : ℤ
  q18 : ℤ
  q19 : ℤ
  q20 : ℤ
  q21 : ℤ
  q22 : ℤ
  q23 : ℤ
  q24 : ℤ
  q25 : ℤ
  q26 : ℤ
  q27 : ℤ
  deriving DecidableEq

private def zeroV28 : V28 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def constV28 (k : ℤ) : V28 := ⟨k, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def addV28 (a b : V28) : V28 := ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3, a.q4 + b.q4, a.q5 + b.q5, a.q6 + b.q6, a.q7 + b.q7, a.q8 + b.q8, a.q9 + b.q9, a.q10 + b.q10, a.q11 + b.q11, a.q12 + b.q12, a.q13 + b.q13, a.q14 + b.q14, a.q15 + b.q15, a.q16 + b.q16, a.q17 + b.q17, a.q18 + b.q18, a.q19 + b.q19, a.q20 + b.q20, a.q21 + b.q21, a.q22 + b.q22, a.q23 + b.q23, a.q24 + b.q24, a.q25 + b.q25, a.q26 + b.q26, a.q27 + b.q27⟩
private def subV28 (a b : V28) : V28 := ⟨a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3, a.q4 - b.q4, a.q5 - b.q5, a.q6 - b.q6, a.q7 - b.q7, a.q8 - b.q8, a.q9 - b.q9, a.q10 - b.q10, a.q11 - b.q11, a.q12 - b.q12, a.q13 - b.q13, a.q14 - b.q14, a.q15 - b.q15, a.q16 - b.q16, a.q17 - b.q17, a.q18 - b.q18, a.q19 - b.q19, a.q20 - b.q20, a.q21 - b.q21, a.q22 - b.q22, a.q23 - b.q23, a.q24 - b.q24, a.q25 - b.q25, a.q26 - b.q26, a.q27 - b.q27⟩
private def scaleV28 (c : ℤ) (a : V28) : V28 := ⟨c * a.q0, c * a.q1, c * a.q2, c * a.q3, c * a.q4, c * a.q5, c * a.q6, c * a.q7, c * a.q8, c * a.q9, c * a.q10, c * a.q11, c * a.q12, c * a.q13, c * a.q14, c * a.q15, c * a.q16, c * a.q17, c * a.q18, c * a.q19, c * a.q20, c * a.q21, c * a.q22, c * a.q23, c * a.q24, c * a.q25, c * a.q26, c * a.q27⟩
private def prodV7 (a b : V7) : V28 := ⟨a.c0 * b.c0, a.c0 * b.c1 + b.c0 * a.c1, a.c0 * b.c2 + b.c0 * a.c2, a.c0 * b.c3 + b.c0 * a.c3, a.c0 * b.c4 + b.c0 * a.c4, a.c0 * b.c5 + b.c0 * a.c5, a.c0 * b.c6 + b.c0 * a.c6, a.c1 * b.c1, a.c1 * b.c2 + a.c2 * b.c1, a.c1 * b.c3 + a.c3 * b.c1, a.c1 * b.c4 + a.c4 * b.c1, a.c1 * b.c5 + a.c5 * b.c1, a.c1 * b.c6 + a.c6 * b.c1, a.c2 * b.c2, a.c2 * b.c3 + a.c3 * b.c2, a.c2 * b.c4 + a.c4 * b.c2, a.c2 * b.c5 + a.c5 * b.c2, a.c2 * b.c6 + a.c6 * b.c2, a.c3 * b.c3, a.c3 * b.c4 + a.c4 * b.c3, a.c3 * b.c5 + a.c5 * b.c3, a.c3 * b.c6 + a.c6 * b.c3, a.c4 * b.c4, a.c4 * b.c5 + a.c5 * b.c4, a.c4 * b.c6 + a.c6 * b.c4, a.c5 * b.c5, a.c5 * b.c6 + a.c6 * b.c5, a.c6 * b.c6⟩

private def evalPoly2 (p : V28) (z0 z1 z2 z3 z4 z5 : ℚ) : ℚ :=
  (p.q0 : ℚ) + (p.q1 : ℚ) * z0 + (p.q2 : ℚ) * z1 + (p.q3 : ℚ) * z2 + (p.q4 : ℚ) * z3 + (p.q5 : ℚ) * z4 + (p.q6 : ℚ) * z5 + (p.q7 : ℚ) * z0 * z0 + (p.q8 : ℚ) * z0 * z1 + (p.q9 : ℚ) * z0 * z2 + (p.q10 : ℚ) * z0 * z3 + (p.q11 : ℚ) * z0 * z4 + (p.q12 : ℚ) * z0 * z5 + (p.q13 : ℚ) * z1 * z1 + (p.q14 : ℚ) * z1 * z2 + (p.q15 : ℚ) * z1 * z3 + (p.q16 : ℚ) * z1 * z4 + (p.q17 : ℚ) * z1 * z5 + (p.q18 : ℚ) * z2 * z2 + (p.q19 : ℚ) * z2 * z3 + (p.q20 : ℚ) * z2 * z4 + (p.q21 : ℚ) * z2 * z5 + (p.q22 : ℚ) * z3 * z3 + (p.q23 : ℚ) * z3 * z4 + (p.q24 : ℚ) * z3 * z5 + (p.q25 : ℚ) * z4 * z4 + (p.q26 : ℚ) * z4 * z5 + (p.q27 : ℚ) * z5 * z5

private lemma evalPoly2_zero (z0 z1 z2 z3 z4 z5 : ℚ) : evalPoly2 zeroV28 z0 z1 z2 z3 z4 z5 = 0 := by
  simp [evalPoly2, zeroV28]
private lemma evalPoly2_const (k : ℤ) (z0 z1 z2 z3 z4 z5 : ℚ) : evalPoly2 (constV28 k) z0 z1 z2 z3 z4 z5 = (k : ℚ) := by
  simp [evalPoly2, constV28]
private lemma evalPoly2_add (a b : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (addV28 a b) z0 z1 z2 z3 z4 z5 = evalPoly2 a z0 z1 z2 z3 z4 z5 + evalPoly2 b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, addV28]; push_cast; ring
private lemma evalPoly2_sub (a b : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (subV28 a b) z0 z1 z2 z3 z4 z5 = evalPoly2 a z0 z1 z2 z3 z4 z5 - evalPoly2 b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, subV28]; push_cast; ring
private lemma evalPoly2_scale (c : ℤ) (a : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (scaleV28 c a) z0 z1 z2 z3 z4 z5 = (c : ℚ) * evalPoly2 a z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, scaleV28]; push_cast; ring
private lemma evalPoly2_prod (a b : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (prodV7 a b) z0 z1 z2 z3 z4 z5 = evalLin a z0 z1 z2 z3 z4 z5 * evalLin b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, evalLin, prodV7]; push_cast; ring

private def bit1000 (m i : Nat) : ℤ := if (m >>> i) &&& 1 == 1 then 1000 else 0
private def bitOn (m i : Nat) : Bool := (m >>> i) &&& 1 == 1
private def vec1000T (Tm : Nat) : V7 :=
  x7ToV7 (bit1000 Tm 0) (bit1000 Tm 1) (bit1000 Tm 2) (bit1000 Tm 3) (bit1000 Tm 4) (bit1000 Tm 5) (bit1000 Tm 6) 0
private def vec500m1000S (Sm : Nat) : V7 :=
  x7ToV7 (-bit1000 Sm 0) (-bit1000 Sm 1) (-bit1000 Sm 2) (-bit1000 Sm 3) (-bit1000 Sm 4) (-bit1000 Sm 5) (-bit1000 Sm 6) 500
private def vec1000STm500 (Sm Tm : Nat) : V7 :=
  x7ToV7 (bit1000 Sm 0 + bit1000 Tm 0) (bit1000 Sm 1 + bit1000 Tm 1) (bit1000 Sm 2 + bit1000 Tm 2)
    (bit1000 Sm 3 + bit1000 Tm 3) (bit1000 Sm 4 + bit1000 Tm 4) (bit1000 Sm 5 + bit1000 Tm 5)
    (bit1000 Sm 6 + bit1000 Tm 6) (-500)
private def vec1000A : V7 := x7ToV7 0 0 0 0 1000 1000 1000 0
private def vec1000A4 : V7 := x7ToV7 0 0 0 0 1000 0 0 0
private def vec1000A5 : V7 := x7ToV7 0 0 0 0 0 1000 0 0
private def vec1000A6 : V7 := x7ToV7 0 0 0 0 0 0 1000 0
private def vec5068m10000A : V7 := x7ToV7 0 0 0 0 (-10000) (-10000) (-10000) 5068
private def edgesOf (isSmall : Bool) : List (Nat × Nat × ℤ) :=
  if isSmall then [(0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 5, 1), (0, 6, 1), (1, 2, 2), (1, 3, 2), (1, 4, 1), (1, 6, 1), (2, 3, 2), (2, 4, 1), (2, 5, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1)] else [(0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 4, 1), (0, 5, 1), (0, 6, 1), (1, 2, 2), (1, 3, 2), (1, 5, 1), (1, 6, 1), (2, 3, 2), (2, 4, 1), (2, 6, 1), (3, 4, 1), (3, 5, 1)]
private def isIndepMask (isSmall : Bool) (Tm : Nat) : Bool :=
  (if isSmall then [1, 2, 4, 8, 16, 32, 64, 17, 34, 68, 112] else [1, 2, 4, 8, 16, 32, 64, 18, 36, 72, 112]).contains Tm
private def ceV7 (Sm Tm i j : Nat) : V7 :=
  if bitOn Sm i && bitOn Sm j then vec1000T Tm
  else if (bitOn Sm i && bitOn Tm j) || (bitOn Sm j && bitOn Tm i) then vec500m1000S Sm
  else zeroV7

private structure CutCert where
  Sm : Nat
  Tm : Nat
  dS : Nat
  fS : List (Nat × Nat)
  dST : Nat
  fST : List (Nat × Nat)
  alpha : List (Nat × Nat)

private def isSimplexNN (p : V28) : Bool :=
  (0 ≤ p.q0) &&
  (0 ≤ 2 * p.q0 + p.q1) && (0 ≤ 2 * p.q0 + p.q2) && (0 ≤ 2 * p.q0 + p.q3) &&
  (0 ≤ 2 * p.q0 + p.q4) && (0 ≤ 2 * p.q0 + p.q5) && (0 ≤ 2 * p.q0 + p.q6) &&
  (0 ≤ p.q0 + p.q1 + p.q7) && (0 ≤ p.q0 + p.q2 + p.q13) && (0 ≤ p.q0 + p.q3 + p.q18) &&
  (0 ≤ p.q0 + p.q4 + p.q22) && (0 ≤ p.q0 + p.q5 + p.q25) && (0 ≤ p.q0 + p.q6 + p.q27) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q2 + p.q8) && (0 ≤ 2 * p.q0 + p.q1 + p.q3 + p.q9) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q4 + p.q10) && (0 ≤ 2 * p.q0 + p.q1 + p.q5 + p.q11) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q6 + p.q12) && (0 ≤ 2 * p.q0 + p.q2 + p.q3 + p.q14) &&
  (0 ≤ 2 * p.q0 + p.q2 + p.q4 + p.q15) && (0 ≤ 2 * p.q0 + p.q2 + p.q5 + p.q16) &&
  (0 ≤ 2 * p.q0 + p.q2 + p.q6 + p.q17) && (0 ≤ 2 * p.q0 + p.q3 + p.q4 + p.q19) &&
  (0 ≤ 2 * p.q0 + p.q3 + p.q5 + p.q20) && (0 ≤ 2 * p.q0 + p.q3 + p.q6 + p.q21) &&
  (0 ≤ 2 * p.q0 + p.q4 + p.q5 + p.q23) && (0 ≤ 2 * p.q0 + p.q4 + p.q6 + p.q24) &&
  (0 ≤ 2 * p.q0 + p.q5 + p.q6 + p.q26)

private lemma evalPoly2_of_isSimplexNN (p : V28) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hchk : isSimplexNN p = true) :
    0 ≤ evalPoly2 p z0 z1 z2 z3 z4 z5 := by
  set z6 : ℚ := 1 - z0 - z1 - z2 - z3 - z4 - z5
  have hdecomp : evalPoly2 p z0 z1 z2 z3 z4 z5 =
      ((p.q0 : ℤ) : ℚ) * (z6 * z6) +
      ((2 * p.q0 + p.q1 : ℤ) : ℚ) * (z0 * z6) + ((2 * p.q0 + p.q2 : ℤ) : ℚ) * (z1 * z6) +
      ((2 * p.q0 + p.q3 : ℤ) : ℚ) * (z2 * z6) + ((2 * p.q0 + p.q4 : ℤ) : ℚ) * (z3 * z6) +
      ((2 * p.q0 + p.q5 : ℤ) : ℚ) * (z4 * z6) + ((2 * p.q0 + p.q6 : ℤ) : ℚ) * (z5 * z6) +
      ((p.q0 + p.q1 + p.q7 : ℤ) : ℚ) * (z0 * z0) + ((p.q0 + p.q2 + p.q13 : ℤ) : ℚ) * (z1 * z1) +
      ((p.q0 + p.q3 + p.q18 : ℤ) : ℚ) * (z2 * z2) + ((p.q0 + p.q4 + p.q22 : ℤ) : ℚ) * (z3 * z3) +
      ((p.q0 + p.q5 + p.q25 : ℤ) : ℚ) * (z4 * z4) + ((p.q0 + p.q6 + p.q27 : ℤ) : ℚ) * (z5 * z5) +
      ((2 * p.q0 + p.q1 + p.q2 + p.q8 : ℤ) : ℚ) * (z0 * z1) +
      ((2 * p.q0 + p.q1 + p.q3 + p.q9 : ℤ) : ℚ) * (z0 * z2) +
      ((2 * p.q0 + p.q1 + p.q4 + p.q10 : ℤ) : ℚ) * (z0 * z3) +
      ((2 * p.q0 + p.q1 + p.q5 + p.q11 : ℤ) : ℚ) * (z0 * z4) +
      ((2 * p.q0 + p.q1 + p.q6 + p.q12 : ℤ) : ℚ) * (z0 * z5) +
      ((2 * p.q0 + p.q2 + p.q3 + p.q14 : ℤ) : ℚ) * (z1 * z2) +
      ((2 * p.q0 + p.q2 + p.q4 + p.q15 : ℤ) : ℚ) * (z1 * z3) +
      ((2 * p.q0 + p.q2 + p.q5 + p.q16 : ℤ) : ℚ) * (z1 * z4) +
      ((2 * p.q0 + p.q2 + p.q6 + p.q17 : ℤ) : ℚ) * (z1 * z5) +
      ((2 * p.q0 + p.q3 + p.q4 + p.q19 : ℤ) : ℚ) * (z2 * z3) +
      ((2 * p.q0 + p.q3 + p.q5 + p.q20 : ℤ) : ℚ) * (z2 * z4) +
      ((2 * p.q0 + p.q3 + p.q6 + p.q21 : ℤ) : ℚ) * (z2 * z5) +
      ((2 * p.q0 + p.q4 + p.q5 + p.q23 : ℤ) : ℚ) * (z3 * z4) +
      ((2 * p.q0 + p.q4 + p.q6 + p.q24 : ℤ) : ℚ) * (z3 * z5) +
      ((2 * p.q0 + p.q5 + p.q6 + p.q26 : ℤ) : ℚ) * (z4 * z5) := by
    simp only [evalPoly2, z6]; push_cast; ring
  rw [hdecomp]
  simp only [isSimplexNN, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩
  have ht : ∀ {k : ℤ} {a b : ℚ}, 0 ≤ k → 0 ≤ a → 0 ≤ b → 0 ≤ (k : ℚ) * (a * b) :=
    fun hk ha hb => mul_nonneg ((by exact_mod_cast hk)) (mul_nonneg ha hb)
  have s0 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (ht h0 hz6 hz6) (ht h1 hz0 hz6)) (ht h2 hz1 hz6)) (ht h3 hz2 hz6)) (ht h4 hz3 hz6)) (ht h5 hz4 hz6)) (ht h6 hz5 hz6)
  have s1 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s0 (ht h7 hz0 hz0)) (ht h8 hz1 hz1)) (ht h9 hz2 hz2)) (ht h10 hz3 hz3)) (ht h11 hz4 hz4)) (ht h12 hz5 hz5)
  have s2 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s1 (ht h13 hz0 hz1)) (ht h14 hz0 hz2)) (ht h15 hz0 hz3)) (ht h16 hz0 hz4)) (ht h17 hz0 hz5)) (ht h18 hz1 hz2)
  have s3 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s2 (ht h19 hz1 hz3)) (ht h20 hz1 hz4)) (ht h21 hz1 hz5)) (ht h22 hz2 hz3)) (ht h23 hz2 hz4)) (ht h24 hz2 hz5)
  exact add_nonneg (add_nonneg (add_nonneg s3 (ht h25 hz3 hz4)) (ht h26 hz3 hz5)) (ht h27 hz4 hz5)

private def sumLin (G : List V7) (coeffs : List (Nat × Nat)) : V7 :=
  coeffs.foldl (fun acc kc => addV7 acc (scaleV7 (kc.2 : ℤ) (G.getD kc.1 zeroV7))) zeroV7
private def sumHandelman (G : List V7) (hs : List (Nat × Nat × Nat)) : V28 :=
  hs.foldl (fun acc ijc => addV28 acc (scaleV28 (ijc.2.2 : ℤ) (prodV7 (G.getD ijc.1 zeroV7) (G.getD ijc.2.1 zeroV7)))) zeroV28
private def sumSquares (qs : List (V7 × Nat)) : V28 :=
  qs.foldl (fun acc lc => addV28 acc (scaleV28 (lc.2 : ℤ) (prodV7 lc.1 lc.1))) zeroV28
private def sumNN (G : List V7) (hs : List (Nat × Nat × Nat)) (qs : List (V7 × Nat)) : V28 :=
  addV28 (sumHandelman G hs) (sumSquares qs)

private structure PreCut where
  Sm : Nat
  Tm : Nat
  uvT : V28
  uvS : V28

private def precompCuts (G : List V7) (cuts : List CutCert) : List PreCut :=
  cuts.map fun c =>
    let u := sumLin G c.alpha
    ⟨c.Sm, c.Tm, prodV7 u (vec1000T c.Tm), prodV7 u (vec500m1000S c.Sm)⟩

private def sumPreObj (pcs : List PreCut) : V28 :=
  pcs.foldl (fun acc pc => addV28 acc pc.uvT) zeroV28

private def sumPreEdge (pcs : List PreCut) (i j : Nat) : V28 :=
  pcs.foldl (fun acc pc =>
    if bitOn pc.Sm i && bitOn pc.Sm j then addV28 acc pc.uvT
    else if (bitOn pc.Sm i && bitOn pc.Tm j) || (bitOn pc.Sm j && bitOn pc.Tm i) then addV28 acc pc.uvS
    else acc) zeroV28

private def checkCutValid (isSmall : Bool) (G : List V7) (c : CutCert) : Bool :=
  (c.Sm &&& c.Tm == 0) && isIndepMask isSmall c.Tm && (0 < c.dS) && (0 < c.dST) &&
  (sumLin G c.fS == scaleV7 (c.dS : ℤ) (vec500m1000S c.Sm)) &&
  (sumLin G c.fST == scaleV7 (c.dST : ℤ) (vec1000STm500 c.Sm c.Tm))

private def checkEdgeCerts (G : List V7) (M_alpha : Nat) (betaPoly : V28) (mu4 mu5 mu6 : Nat) (pcs : List PreCut) :
    List (Nat × Nat × ℤ) → List (List (Nat × Nat × Nat) × List (V7 × Nat)) → Bool
  | [], [] => true
  | (i, j, we) :: es, (h_e, sq_e) :: cs =>
    let mu_e : Nat := (if i == 4 || j == 4 then mu4 else 0) +
                      (if i == 5 || j == 5 then mu5 else 0) +
                      (if i == 6 || j == 6 then mu6 else 0)
    let rhs_e := addV28 (constV28 ((we * (M_alpha : ℤ) + (mu_e : ℤ)) * 1000000)) betaPoly
    isSimplexNN (subV28 (subV28 rhs_e (sumPreEdge pcs i j)) (sumNN G h_e sq_e)) &&
    checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 pcs es cs
  | _, _ => false

private def unpackV7 (x : Nat) : V7 :=
  let c0 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c1 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c2 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c3 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c4 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c5 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c6 : ℤ := (x % 2048 : Nat) - 1024
  ⟨c0, c1, c2, c3, c4, c5, c6⟩

private def takeN : Nat → List Nat → List Nat × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := takeN n xs; (x :: a, r)
  | _ + 1, [] => ([], [])
private def decKV : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decKV n xs; ((x % 64, x / 64) :: a, r)
  | _ + 1, [] => ([], [])
private def decH : Nat → List Nat → List (Nat × Nat × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decH n xs; (((x / 64) % 64, x % 64, x / 4096) :: a, r)
  | _ + 1, [] => ([], [])
private def decSq (sqTbl : List V7) : Nat → List Nat → List (V7 × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decSq sqTbl n xs; ((sqTbl.getD (x % 64) zeroV7, x / 64) :: a, r)
  | _ + 1, [] => ([], [])
private def decFStbl : Nat → List Nat → List (Nat × Nat × List (Nat × Nat)) × List Nat
  | 0, xs => ([], xs)
  | n + 1, h :: len :: xs =>
    let (kv, r1) := decKV len xs
    let (rest, r2) := decFStbl n r1
    ((h % 128, h / 128, kv) :: rest, r2)
  | _ + 1, _ => ([], [])
private def decCuts (fSTbl : List (Nat × Nat × List (Nat × Nat))) : Nat → List Nat → List CutCert × List Nat
  | 0, xs => ([], xs)
  | n + 1, hdr :: lenFST :: xs =>
    let fid := hdr % 64
    let Tm := (hdr / 64) % 128
    let dST := hdr / 8192
    let (fST, r1) := decKV lenFST xs
    match r1 with
    | lenAl :: r2 =>
      let (al, r3) := decKV lenAl r2
      let (rest, r4) := decCuts fSTbl n r3
      let (Sm, dS, fS) := fSTbl.getD fid (0, 0, [])
      (⟨Sm, Tm, dS, fS, dST, fST, al⟩ :: rest, r4)
    | [] => ([], [])
  | _ + 1, _ => ([], [])
private def decEdges (sqTbl : List V7) : Nat → List Nat → List (List (Nat × Nat × Nat) × List (V7 × Nat)) × List Nat
  | 0, xs => ([], xs)
  | n + 1, lh :: xs =>
    let (he, r1) := decH lh xs
    match r1 with
    | lq :: r2 =>
      let (sqe, r3) := decSq sqTbl lq r2
      let (rest, r4) := decEdges sqTbl n r3
      ((he, sqe) :: rest, r4)
    | [] => ([], [])
  | _ + 1, _ => ([], [])

private def checkLeafCore (isSmall : Bool) (targetNum : ℤ) (G : List V7)
    (M_alpha : Nat) (beta_h : List (Nat × Nat × Nat)) (beta_sq : List (V7 × Nat))
    (mu4 mu5 mu6 : Nat) (cuts : List CutCert)
    (obj_h : List (Nat × Nat × Nat)) (obj_sq : List (V7 × Nat))
    (edge_certs : List (List (Nat × Nat × Nat) × List (V7 × Nat))) : Bool :=
  let pcs := precompCuts G cuts
  let betaPoly := sumNN G beta_h beta_sq
  let objLHS := addV28 (scaleV28 2000 (sumPreObj pcs))
                       (scaleV28 (20000 * (M_alpha : ℤ)) (prodV7 (G.getD 0 zeroV7) vec1000A))
  let objRHS := addV28 (constV28 (targetNum * 1000000 * (M_alpha : ℤ)))
               (addV28 (scaleV28 11335 betaPoly)
               (addV28 (scaleV28 (10000 * (mu4 : ℤ)) (prodV7 vec1000A4 vec5068m10000A))
               (addV28 (scaleV28 (10000 * (mu5 : ℤ)) (prodV7 vec1000A5 vec5068m10000A))
                       (scaleV28 (10000 * (mu6 : ℤ)) (prodV7 vec1000A6 vec5068m10000A)))))
  (0 < M_alpha) && cuts.all (checkCutValid isSmall G) &&
  isSimplexNN (subV28 (subV28 objLHS objRHS) (sumNN G obj_h obj_sq)) &&
  checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 pcs (edgesOf isSmall) edge_certs

private def checkLeafNats (isSmall : Bool) (targetNum : ℤ) (G : List V7) (xs : List Nat) : Bool :=
  match xs with
  | M_alpha :: mu4 :: mu5 :: mu6 :: nSq :: r0 =>
    let (sqRaw, r1) := takeN nSq r0
    let sqTbl := sqRaw.map unpackV7
    match r1 with
    | nFS :: r2 =>
      let (fSTbl, r3) := decFStbl nFS r2
      match r3 with
      | nBH :: r4 =>
        let (beta_h, r5) := decH nBH r4
        match r5 with
        | nBS :: r6 =>
          let (beta_sq, r7) := decSq sqTbl nBS r6
          match r7 with
          | nCuts :: r8 =>
            let (cuts, r9) := decCuts fSTbl nCuts r8
            match r9 with
            | nOH :: r10 =>
              let (obj_h, r11) := decH nOH r10
              match r11 with
              | nOS :: r12 =>
                let (obj_sq, r13) := decSq sqTbl nOS r12
                let (edge_certs, _) := decEdges sqTbl 15 r13
                checkLeafCore isSmall targetNum G M_alpha beta_h beta_sq mu4 mu5 mu6 cuts obj_h obj_sq edge_certs
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

-- Soundness helpers

private lemma evalLin_getD_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (k : Nat) :
    0 ≤ evalLin (G.getD k zeroV7) z0 z1 z2 z3 z4 z5 := by
  by_cases hk : k < G.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hG _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp [evalLin_zero]

private lemma evalLin_foldl_sumLin (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (coeffs : List (Nat × Nat)) (acc : V7)
    (hacc : 0 ≤ evalLin acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalLin (coeffs.foldl (fun a kc => addV7 a (scaleV7 (kc.2 : ℤ) (G.getD kc.1 zeroV7))) acc) z0 z1 z2 z3 z4 z5 := by
  induction coeffs generalizing acc with
  | nil => exact hacc
  | cons kc rest ih =>
    apply ih; rw [evalLin_add, evalLin_scale]
    have h1 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG kc.1
    have h2 : (0 : ℚ) ≤ ((kc.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h2 h1)

private lemma evalLin_sumLin_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (coeffs : List (Nat × Nat)) :
    0 ≤ evalLin (sumLin G coeffs) z0 z1 z2 z3 z4 z5 :=
  evalLin_foldl_sumLin G z0 z1 z2 z3 z4 z5 hG coeffs zeroV7 (by rw [evalLin_zero])

private lemma evalPoly2_foldl_sumHandelman (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) (acc : V28)
    (hacc : 0 ≤ evalPoly2 acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalPoly2 (hs.foldl (fun a ijc => addV28 a (scaleV28 (ijc.2.2 : ℤ) (prodV7 (G.getD ijc.1 zeroV7) (G.getD ijc.2.1 zeroV7)))) acc) z0 z1 z2 z3 z4 z5 := by
  induction hs generalizing acc with
  | nil => exact hacc
  | cons ijc rest ih =>
    apply ih; rw [evalPoly2_add, evalPoly2_scale, evalPoly2_prod]
    have h1 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG ijc.1
    have h2 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG ijc.2.1
    have h3 : (0 : ℚ) ≤ ((ijc.2.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h3 (mul_nonneg h1 h2))

private lemma evalPoly2_sumHandelman_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) :
    0 ≤ evalPoly2 (sumHandelman G hs) z0 z1 z2 z3 z4 z5 :=
  evalPoly2_foldl_sumHandelman G z0 z1 z2 z3 z4 z5 hG hs zeroV28 (by rw [evalPoly2_zero])

private lemma evalPoly2_foldl_sumSquares (z0 z1 z2 z3 z4 z5 : ℚ) (qs : List (V7 × Nat)) (acc : V28)
    (hacc : 0 ≤ evalPoly2 acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalPoly2 (qs.foldl (fun a lc => addV28 a (scaleV28 (lc.2 : ℤ) (prodV7 lc.1 lc.1))) acc) z0 z1 z2 z3 z4 z5 := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons lc rest ih =>
    apply ih; rw [evalPoly2_add, evalPoly2_scale, evalPoly2_prod]
    have h1 : (0 : ℚ) ≤ evalLin lc.1 z0 z1 z2 z3 z4 z5 * evalLin lc.1 z0 z1 z2 z3 z4 z5 := mul_self_nonneg _
    have h2 : (0 : ℚ) ≤ ((lc.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h2 h1)

private lemma evalPoly2_sumSquares_nonneg (z0 z1 z2 z3 z4 z5 : ℚ) (qs : List (V7 × Nat)) :
    0 ≤ evalPoly2 (sumSquares qs) z0 z1 z2 z3 z4 z5 :=
  evalPoly2_foldl_sumSquares z0 z1 z2 z3 z4 z5 qs zeroV28 (by rw [evalPoly2_zero])

private lemma evalPoly2_sumNN_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) (qs : List (V7 × Nat)) :
    0 ≤ evalPoly2 (sumNN G hs qs) z0 z1 z2 z3 z4 z5 := by
  dsimp [sumNN]; rw [evalPoly2_add]
  exact add_nonneg (evalPoly2_sumHandelman_nonneg G z0 z1 z2 z3 z4 z5 hG hs) (evalPoly2_sumSquares_nonneg z0 z1 z2 z3 z4 z5 qs)

private lemma evalPoly2_sumPreObj_foldl (G : List V7) (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) (acc : V28) :
    evalPoly2 ((precompCuts G cuts).foldl (fun a pc => addV28 a pc.uvT) acc) z0 z1 z2 z3 z4 z5 =
      evalPoly2 acc z0 z1 z2 z3 z4 z5 +
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum := by
  induction cuts generalizing acc with
  | nil => simp [precompCuts]
  | cons c rest ih =>
    simp only [precompCuts, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih, evalPoly2_add, evalPoly2_prod]; ring

private lemma evalPoly2_sumPreObj (G : List V7) (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (sumPreObj (precompCuts G cuts)) z0 z1 z2 z3 z4 z5 =
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum := by
  dsimp [sumPreObj]; rw [evalPoly2_sumPreObj_foldl, evalPoly2_zero, zero_add]

private lemma evalPoly2_sumPreEdge_foldl (G : List V7) (cuts : List CutCert) (i j : Nat) (z0 z1 z2 z3 z4 z5 : ℚ) (acc : V28) :
    evalPoly2 ((precompCuts G cuts).foldl (fun a pc =>
        if bitOn pc.Sm i && bitOn pc.Sm j then addV28 a pc.uvT
        else if (bitOn pc.Sm i && bitOn pc.Tm j) || (bitOn pc.Sm j && bitOn pc.Tm i) then addV28 a pc.uvS
        else a) acc) z0 z1 z2 z3 z4 z5 =
      evalPoly2 acc z0 z1 z2 z3 z4 z5 +
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum := by
  induction cuts generalizing acc with
  | nil => simp [precompCuts]
  | cons c rest ih =>
    simp only [precompCuts, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih]; dsimp [ceV7]
    split_ifs
    · rw [evalPoly2_add, evalPoly2_prod]; ring
    · rw [evalPoly2_add, evalPoly2_prod]; ring
    · rw [evalLin_zero]; ring

private lemma evalPoly2_sumPreEdge (G : List V7) (cuts : List CutCert) (i j : Nat) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (sumPreEdge (precompCuts G cuts) i j) z0 z1 z2 z3 z4 z5 =
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum := by
  dsimp [sumPreEdge]; rw [evalPoly2_sumPreEdge_foldl, evalPoly2_zero, zero_add]

private lemma sum_map_swap {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℚ) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
    (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]; clear ih
    induction l2 with
    | nil => simp
    | cons b bs ih2 => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℚ) (f : α → ℚ) :
    c * (l.map f).sum = (l.map (fun a => c * f a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map f).sum * c = (l.map (fun a => f a * c)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

private lemma checkEdgeCerts_sound (G : List V7) (M_alpha : Nat) (betaPoly : V28) (mu4 mu5 mu6 : Nat)
    (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (es : List (Nat × Nat × ℤ)) (cs : List (List (Nat × Nat × Nat) × List (V7 × Nat)))
    (hchk : checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 (precompCuts G cuts) es cs = true) :
    (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
      (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum ≤
    (1000000 : ℚ) * (M_alpha : ℚ) * (es.map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
    evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 * (es.map (fun e => Efn e.1 e.2.1)).sum +
    (1000000 : ℚ) * (mu4 : ℚ) * (es.map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum +
    (1000000 : ℚ) * (mu5 : ℚ) * (es.map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum +
    (1000000 : ℚ) * (mu6 : ℚ) * (es.map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum := by
  have hswap : (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
      (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum =
      (es.map (fun e =>
        (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5)).sum *
          Efn e.1 e.2.1)).sum := by
    have h1 : ∀ c ∈ cuts, evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
        (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum =
        (es.map (fun e => (evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5) * Efn e.1 e.2.1)).sum := by
      intro c _; rw [list_sum_map_mul_left]; refine congrArg List.sum (List.map_congr_left fun e _ => (mul_assoc _ _ _).symm)
    rw [List.map_congr_left h1, sum_map_swap]
    exact congrArg List.sum (List.map_congr_left fun e _ => (list_sum_map_mul_right cuts _ _).symm)
  rw [hswap]; clear hswap
  induction es generalizing cs with
  | nil => cases cs <;> simp [checkEdgeCerts] at hchk ⊢
  | cons e rest ih =>
    cases cs with
    | nil => simp [checkEdgeCerts] at hchk
    | cons ec restc =>
      rcases e with ⟨i, j, we⟩; rcases ec with ⟨h_e, sq_e⟩
      simp only [checkEdgeCerts, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hsimp, hrest⟩
      have hih := ih restc hrest
      have hHnn := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG h_e sq_e
      have hRnn := evalPoly2_of_isSimplexNN _ z0 z1 z2 z3 z4 z5 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hsimp
      rw [evalPoly2_sub, evalPoly2_sub, evalPoly2_add, evalPoly2_const, evalPoly2_sumPreEdge] at hRnn
      have hmu_ite : ∀ (b : Bool) (m : Nat), ((if b then m else 0 : Nat) : ℚ) * Efn i j =
          (m : ℚ) * (if b then Efn i j else 0) := by intro b m; cases b <;> simp
      have hbound : (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
          evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum ≤
          (we : ℚ) * 1000000 * (M_alpha : ℚ) + evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 +
          1000000 * ((if i == 4 || j == 4 then mu4 else 0 : Nat) : ℚ) +
          1000000 * ((if i == 5 || j == 5 then mu5 else 0 : Nat) : ℚ) +
          1000000 * ((if i == 6 || j == 6 then mu6 else 0 : Nat) : ℚ) := by
        push_cast at hRnn ⊢; linarith only [hRnn, hHnn]
      have hmul := mul_le_mul_of_nonneg_right hbound (hE_nn i j)
      simp only [List.map_cons, List.sum_cons]
      have h4 := hmu_ite (i == 4 || j == 4) mu4
      have h5 := hmu_ite (i == 5 || j == 5) mu5
      have h6 := hmu_ite (i == 6 || j == 6) mu6
      linarith only [hih, hmul, h4, h5, h6]

private lemma checkLeafCore_sound (isSmall : Bool) (targetNum : ℤ)
    (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf isSmall).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf isSmall).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf isSmall).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf isSmall).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask isSmall Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf isSmall).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (G : List V7) (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (M_alpha : Nat) (beta_h : List (Nat × Nat × Nat)) (beta_sq : List (V7 × Nat))
    (mu4 mu5 mu6 : Nat) (cuts : List CutCert)
    (obj_h : List (Nat × Nat × Nat)) (obj_sq : List (V7 × Nat))
    (edge_certs : List (List (Nat × Nat × Nat) × List (V7 × Nat)))
    (hchk : checkLeafCore isSmall targetNum G M_alpha beta_h beta_sq mu4 mu5 mu6 cuts obj_h obj_sq edge_certs = true) :
    (targetNum : ℚ) / 100000 ≤
      ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  simp only [checkLeafCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hMpos, hcuts⟩, hobj⟩, hedges⟩
  have hM_q : (0 : ℚ) < (M_alpha : ℚ) := by exact_mod_cast hMpos
  have hsum_cuts :
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum ≤
      50 * (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
        ((edgesOf isSmall).map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum := by
    have hpoint : ∀ c ∈ cuts,
        evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * (evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
          ((edgesOf isSmall).map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) := by
      intro c hc
      have hcv := hcuts c hc
      simp only [checkCutValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcv
      rcases hcv with ⟨⟨⟨⟨⟨hdisj_m, hind_m⟩, hdS⟩, hdST⟩, hfS⟩, hfST⟩
      have hSnn : 0 ≤ evalLin (vec500m1000S c.Sm) z0 z1 z2 z3 z4 z5 := by
        have h1 := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.fS
        rw [hfS, evalLin_scale] at h1
        exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hdS)
      have hSTnn : 0 ≤ evalLin (vec1000STm500 c.Sm c.Tm) z0 z1 z2 z3 z4 z5 := by
        have h1 := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.fST
        rw [hfST, evalLin_scale] at h1
        exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hdST)
      have hcs := hcut_sound c.Sm c.Tm (by simp [hdisj_m]) hind_m hSnn hSTnn
      have hu := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.alpha
      have hm := mul_le_mul_of_nonneg_left hcs hu
      linarith only [hm]
    clear hcuts hobj hedges
    induction cuts with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hpoint c (List.mem_cons_self ..)
      have h2 := ih (fun c' hc' => hpoint c' (List.mem_cons_of_mem _ hc'))
      linarith only [h1, h2]
  let betaPoly := sumNN G beta_h beta_sq
  have hedge_b := checkEdgeCerts_sound G M_alpha betaPoly mu4 mu5 mu6 cuts z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hG hE_nn (edgesOf isSmall) edge_certs hedges
  have hbeta_nn : 0 ≤ evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG beta_h beta_sq
  have hmu4_nn : (0 : ℚ) ≤ (mu4 : ℚ) := by positivity
  have hmu5_nn : (0 : ℚ) ≤ (mu5 : ℚ) := by positivity
  have hmu6_nn : (0 : ℚ) ≤ (mu6 : ℚ) := by positivity
  have hb_eV := mul_le_mul_of_nonneg_left heV_hi (by positivity : (0 : ℚ) ≤ 100000 * evalPoly2 betaPoly z0 z1 z2 z3 z4 z5)
  have hb_A4 := mul_le_mul_of_nonneg_left heA4 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu4 : ℚ))
  have hb_A5 := mul_le_mul_of_nonneg_left heA5 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu5 : ℚ))
  have hb_A6 := mul_le_mul_of_nonneg_left heA6 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu6 : ℚ))
  have hHobj := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG obj_h obj_sq
  have hRobj := evalPoly2_of_isSimplexNN _ z0 z1 z2 z3 z4 z5 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hobj
  rw [evalPoly2_sub, evalPoly2_sub, evalPoly2_add, evalPoly2_add, evalPoly2_add,
    evalPoly2_add, evalPoly2_add, evalPoly2_scale, evalPoly2_scale, evalPoly2_scale,
    evalPoly2_scale, evalPoly2_scale, evalPoly2_scale, evalPoly2_const,
    evalPoly2_sumPreObj, evalPoly2_prod, evalPoly2_prod,
    evalPoly2_prod, evalPoly2_prod, hG0] at hRobj
  have hG0_ev : evalLin ⟨1000, 0, 0, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 = 1000 := by simp [evalLin]
  rw [hG0_ev] at hRobj
  push_cast at hRobj
  have hcomb : (targetNum : ℚ) * 1000000 * (M_alpha : ℚ) ≤
      100000 * 1000000 * (M_alpha : ℚ) *
        (((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
         (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) := by
    linarith only [hsum_cuts, hedge_b, hb_eV, hb_A4, hb_A5, hb_A6, hHobj, hRobj]
  have hscale_pos : (0 : ℚ) < 100000 * 1000000 * (M_alpha : ℚ) := by positivity
  have hfin := div_le_div_of_nonneg_right hcomb hscale_pos.le
  have hL : (targetNum : ℚ) * 1000000 * (M_alpha : ℚ) / (100000 * 1000000 * (M_alpha : ℚ)) =
      (targetNum : ℚ) / 100000 := by field_simp [hM_q.ne']
  have hR : 100000 * 1000000 * (M_alpha : ℚ) *
        (((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
         (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) /
        (100000 * 1000000 * (M_alpha : ℚ)) =
        ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
        (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by field_simp [hM_q.ne']
  linarith only [hfin, hL, hR]

private lemma checkLeafNats_sound (isSmall : Bool) (targetNum : ℤ)
    (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf isSmall).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf isSmall).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf isSmall).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf isSmall).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask isSmall Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf isSmall).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (G : List V7) (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (xs : List Nat) (hchk : checkLeafNats isSmall targetNum G xs = true) :
    (targetNum : ℚ) / 100000 ≤
      ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  unfold checkLeafNats at hchk
  rcases xs with _ | ⟨M_alpha, _ | ⟨mu4, _ | ⟨mu5, _ | ⟨mu6, _ | ⟨nSq, r0⟩⟩⟩⟩⟩
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · dsimp only at hchk
    rcases h1 : (takeN nSq r0).2 with _ | ⟨nFS, r2⟩
    · rw [h1] at hchk; simp at hchk
    · rw [h1] at hchk; dsimp only at hchk
      rcases h2 : (decFStbl nFS r2).2 with _ | ⟨nBH, r4⟩
      · rw [h2] at hchk; simp at hchk
      · rw [h2] at hchk; dsimp only at hchk
        rcases h3 : (decH nBH r4).2 with _ | ⟨nBS, r6⟩
        · rw [h3] at hchk; simp at hchk
        · rw [h3] at hchk; dsimp only at hchk
          rcases h4 : (decSq ((takeN nSq r0).1.map unpackV7) nBS r6).2 with _ | ⟨nCuts, r8⟩
          · rw [h4] at hchk; simp at hchk
          · rw [h4] at hchk; dsimp only at hchk
            rcases h5 : (decCuts (decFStbl nFS r2).1 nCuts r8).2 with _ | ⟨nOH, r10⟩
            · rw [h5] at hchk; simp at hchk
            · rw [h5] at hchk; dsimp only at hchk
              rcases h6 : (decH nOH r10).2 with _ | ⟨nOS, r12⟩
              · rw [h6] at hchk; simp at hchk
              · rw [h6] at hchk; dsimp only at hchk
                exact checkLeafCore_sound isSmall targetNum z0 z1 z2 z3 z4 z5 Efn
                  hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound
                  G hG0 hG M_alpha _ _ mu4 mu5 mu6 _ _ _ _ hchk

private lemma split_step (hp : V7) (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) {P : Prop}
    (hpos : 0 ≤ evalLin hp z0 z1 z2 z3 z4 z5 →
            (G ++ [hp]).getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ →
            (∀ g ∈ G ++ [hp], 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) → P)
    (hneg : 0 ≤ evalLin (negV7 hp) z0 z1 z2 z3 z4 z5 →
            (G ++ [negV7 hp]).getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ →
            (∀ g ∈ G ++ [negV7 hp], 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) → P) : P := by
  rcases le_total 0 (evalLin hp z0 z1 z2 z3 z4 z5) with hp_nn | hn_le
  · refine hpos hp_nn ?_ ?_
    · cases G with | nil => simp [zeroV7] at hG0 | cons g gs => simpa using hG0
    · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl; exact hG g hg; exact hp_nn
  · have hneg_nn : 0 ≤ evalLin (negV7 hp) z0 z1 z2 z3 z4 z5 := by rw [evalLin_neg]; linarith only [hn_le]
    refine hneg hneg_nn ?_ ?_
    · cases G with | nil => simp [zeroV7] at hG0 | cons g gs => simpa using hG0
    · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl; exact hG g hg; exact hneg_nn

/- ## Section 4: 7-Cell Bridge and `seven_cell_contradiction` -/

private def baseFacets : List V7 :=
  [⟨1000, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1000, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1000, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1000⟩, ⟨1000, -1000, -1000, -1000, -1000, -1000, -1000⟩, ⟨-78, 0, 0, 0, 1000, 0, 0⟩, ⟨186, 0, 0, 0, -1000, 0, 0⟩, ⟨-252, 1000, 0, 0, 0, 1000, 0⟩, ⟨313, -1000, 0, 0, 0, -1000, 0⟩, ⟨-911, 3000, 0, 0, 1000, 3000, 0⟩, ⟨1067, -3000, 0, 0, -1000, -3000, 0⟩, ⟨-252, 0, 1000, 0, 0, 0, 1000⟩, ⟨313, 0, -1000, 0, 0, 0, -1000⟩, ⟨-911, 0, 3000, 0, 1000, 0, 3000⟩, ⟨1067, 0, -3000, 0, -1000, 0, -3000⟩, ⟨748, -1000, -1000, 0, -1000, -1000, -1000⟩, ⟨-687, 1000, 1000, 0, 1000, 1000, 1000⟩, ⟨2089, -3000, -3000, 0, -2000, -3000, -3000⟩, ⟨-1933, 3000, 3000, 0, 2000, 3000, 3000⟩, ⟨782, -1000, -1000, -1000, -1000, 0, 0⟩, ⟨-715, 1000, 1000, 1000, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, -1000⟩, ⟨-1000, 1000, 1000, 1000, 1000, 1000, 2000⟩]

private def initFacets : List V7 :=
  baseFacets ++ [⟨500, 0, -1000, 0, -1000, -1000, -1000⟩]

private lemma induce_biUnion_indep_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 7 → Finset V)
    (hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 7, G.IsIndepSet (P i : Set V))
    (Sm : Nat) :
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    (G.induce (S : Set V)).edgeSet.ncard =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then crossEdges G (P i) (P j) else 0 := by
  intro S
  -- Prove by induction on prefix k ≤ 7 of Fin 7!
  let cell : ℕ → Finset V := fun i => if h : i < 7 then (if bitOn Sm i then P ⟨i, h⟩ else ∅) else ∅
  have hcell_ind : ∀ i, G.IsIndepSet (cell i : Set V) := by
    intro i; dsimp [cell]
    split_ifs with h1 h2
    · exact hind ⟨i, h1⟩
    · intro x hx; simp at hx
    · intro x hx; simp at hx
  have hcell_disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j) := by
    intro i j hij; dsimp [cell]
    split_ifs with h1 h2 h3 h4
    · exact hdisj ⟨i, h1⟩ ⟨j, h3⟩ (fun h => hij (congrArg Fin.val h))
    all_goals simp
  have hpref : ∀ k ≤ 7,
      (G.induce (((Finset.range k).biUnion cell : Finset V) : Set V)).edgeSet.ncard =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        if i < j then crossEdges G (cell i) (cell j) else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.biUnion_empty, Finset.coe_empty, Finset.sum_empty]
      rw [Set.ncard_eq_zero]; ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro he
      rcases e with ⟨⟨x, hx⟩, _⟩; simp at hx
    | succ k ih =>
      have ih' := ih (by omega)
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hd : Disjoint ((Finset.range k).biUnion cell) (cell k) := by
        rw [Finset.disjoint_biUnion_left]; intro i hi
        exact hcell_disj i k (by simp only [Finset.mem_range] at hi; omega)
      rw [induce_union_indep_right_edge_ncard G _ _ hd (hcell_ind k), ih']
      have hcr : crossEdges G ((Finset.range k).biUnion cell) (cell k) =
          ∑ i ∈ Finset.range k, crossEdges G (cell i) (cell k) := by
        have hcr_m : ∀ m, (∀ i < m, Disjoint (cell i) (cell k)) →
            crossEdges G ((Finset.range m).biUnion cell) (cell k) =
            ∑ i ∈ Finset.range m, crossEdges G (cell i) (cell k) := by
          intro m; induction m with
          | zero => intro _; simp [crossEdges_empty_left]
          | succ m ihm =>
            intro hdm
            rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
            have hd' : Disjoint (cell m) ((Finset.range m).biUnion cell) := by
              rw [Finset.disjoint_biUnion_right]; intro i hi
              exact hcell_disj m i (by simp only [Finset.mem_range] at hi; omega)
            rw [crossEdges_union_left G _ _ _ hd', ihm (fun i hi => hdm i (by omega))]
        exact hcr_m k (fun i hi => hcell_disj i k (by omega))
      rw [hcr]
      rw [Finset.sum_insert Finset.notMem_range_self]
      have h0 : ∑ j ∈ insert k (Finset.range k), (if k < j then crossEdges G (cell k) (cell j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_insert, Finset.mem_range] at hj
        split_ifs with hlt <;> omega
      rw [h0, zero_add]
      have hstep : ∑ i ∈ Finset.range k, ∑ j ∈ insert k (Finset.range k),
          (if i < j then crossEdges G (cell i) (cell j) else 0) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if i < j then crossEdges G (cell i) (cell j) else 0) +
          ∑ i ∈ Finset.range k, crossEdges G (cell i) (cell k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_insert Finset.notMem_range_self]
        simp only [Finset.mem_range] at hi
        rw [if_pos hi, add_comm]
      linarith
  have hS_eq : S = (Finset.range 7).biUnion cell := by
    ext w; simp only [S, cell, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, i.isLt, by simpa [i.isLt] using hi⟩
    · rintro ⟨i, hi, hw⟩; exact ⟨⟨i, hi⟩, by simpa [hi] using hw⟩
  rw [hS_eq, hpref 7 (le_refl 7)]
  have hL : ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, (if i < j then crossEdges G (cell i) (cell j) else 0) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then crossEdges G (P i) (P j) else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [dif_pos hi, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [dif_pos hj]
    dsimp [cell]
    rw [dif_pos hi, dif_pos hj]
    by_cases h1 : i < j <;> by_cases h2 : bitOn Sm i = true <;> by_cases h3 : bitOn Sm j = true <;>
      simp [h1, h2, h3, crossEdges_empty_left, crossEdges_empty_right]
  exact hL

private lemma crossEdges_biUnion_disj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 7 → Finset V)
    (hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j))
    (Sm Tm : Nat) (hST_disj : (Sm &&& Tm == 0) = true) :
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    let T : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Tm i.val then P i else ∅)
    crossEdges G S T =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i.val < j.val ∧ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true))
        then crossEdges G (P i) (P j) else 0 := by
  intro S T
  have hbit_disj : ∀ i : Fin 7, ¬ (bitOn Sm i.val = true ∧ bitOn Tm i.val = true) := by
    intro i ⟨h1, h2⟩
    simp only [beq_iff_eq] at hST_disj
    simp only [bitOn, beq_iff_eq] at h1 h2
    have h0 : ((Sm &&& Tm) >>> i.val) &&& 1 = 0 := by rw [hST_disj]; simp
    have hland : ((Sm &&& Tm) >>> i.val) &&& 1 = ((Sm >>> i.val) &&& 1) &&& ((Tm >>> i.val) &&& 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      cases Sm.testBit (i.val + k) <;> cases Tm.testBit (i.val + k) <;> cases (1 : Nat).testBit k <;> rfl
    rw [hland, h1, h2] at h0; exact absurd h0 (by decide)
  have hsum_biU_l : ∀ (s : Finset (Fin 7)) (f : Fin 7 → Finset V) (B : Finset V),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) →
      crossEdges G (s.biUnion f) B = ∑ i ∈ s, crossEdges G (f i) B := by
    intro s f B hd
    induction s using Finset.induction_on with
    | empty => simp [crossEdges_empty_left]
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hda : Disjoint (f a) (s.biUnion f) := by
        rw [Finset.disjoint_biUnion_right]; intro j hj
        exact hd a (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      rw [crossEdges_union_left G _ _ _ hda, ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
  have hsum_biU_r : ∀ (A : Finset V) (s : Finset (Fin 7)) (f : Fin 7 → Finset V),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) →
      crossEdges G A (s.biUnion f) = ∑ i ∈ s, crossEdges G A (f i) := by
    intro A s f hd
    rw [crossEdges_comm, hsum_biU_l s f A hd]
    exact Finset.sum_congr rfl fun i _ => crossEdges_comm G _ _
  have hd_S : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (if bitOn Sm i.val then P i else ∅) (if bitOn Sm j.val then P j else ∅) := by
    intro i _ j _ hij; split_ifs <;> simp [hdisj i j hij]
  have hd_T : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (if bitOn Tm i.val then P i else ∅) (if bitOn Tm j.val then P j else ∅) := by
    intro i _ j _ hij; split_ifs <;> simp [hdisj i j hij]
  have hexp : crossEdges G S T = ∑ i : Fin 7, ∑ j : Fin 7,
      if bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0 := by
    dsimp [S, T]
    rw [hsum_biU_l _ _ _ hd_S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_biU_r _ _ _ hd_T]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : bitOn Sm i.val = true <;> by_cases h2 : bitOn Tm j.val = true <;>
      simp [h1, h2, crossEdges_empty_left, crossEdges_empty_right]
  rw [hexp]
  -- Split (i, j) into i < j and j < i (i = j impossible by hbit_disj), swap (i, j) in j < i using crossEdges_comm!
  have hsplit : ∑ i : Fin 7, ∑ j : Fin 7, (if bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j.val < i.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · by_cases h : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;> simp [hlt, h, Nat.not_lt_of_gt hlt]
    · have hij : i = j := Fin.ext heq
      subst hij
      have hno := hbit_disj i
      simp [hno]
    · by_cases h : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;> simp [hgt, h, Nat.not_lt_of_gt hgt]
  rw [hsplit, Finset.sum_comm (f := fun i j : Fin 7 => if j.val < i.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · by_cases h1 : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;>
    by_cases h2 : bitOn Sm j.val = true ∧ bitOn Tm i.val = true
    · exact absurd ⟨h1.1, h2.2⟩ (hbit_disj i)
    · simp [hlt, h1, h2]
    · simp [hlt, h1, h2, crossEdges_comm G (P j) (P i)]
    · simp [hlt, h1, h2]
  · simp [hlt]



private lemma evalLin_div_nonneg_iff (v : V7) {N : ℕ} (hN : 0 < N) (a0 a1 a2 a3 a4 a5 : ℕ) :
    0 ≤ evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) ↔
    (0 : ℤ) ≤ v.c0 * (N : ℤ) + v.c1 * (a0 : ℤ) + v.c2 * (a1 : ℤ) + v.c3 * (a2 : ℤ) +
      v.c4 * (a3 : ℤ) + v.c5 * (a4 : ℤ) + v.c6 * (a5 : ℤ) := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hmul : evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) * (N : ℚ) =
      ((v.c0 * (N : ℤ) + v.c1 * (a0 : ℤ) + v.c2 * (a1 : ℤ) + v.c3 * (a2 : ℤ) +
        v.c4 * (a3 : ℤ) + v.c5 * (a4 : ℤ) + v.c6 * (a5 : ℤ) : ℤ) : ℚ) := by
    dsimp only [evalLin]; field_simp [hNq.ne']; push_cast; ring
  constructor
  · intro h; have h1 := mul_nonneg h hNq.le; rw [hmul] at h1; exact_mod_cast h1
  · intro h
    have h1 : (0 : ℚ) ≤ evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) * (N : ℚ) := by
      rw [hmul]; exact_mod_cast h
    exact nonneg_of_mul_nonneg_left h1 hNq

private lemma sum_fin7_lt (g : Nat → Nat → ℚ) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then g i.val j.val else 0) =
    g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 0 5 + g 0 6 +
    g 1 2 + g 1 3 + g 1 4 + g 1 5 + g 1 6 +
    g 2 3 + g 2 4 + g 2 5 + g 2 6 +
    g 3 4 + g 3 5 + g 3 6 +
    g 4 5 + g 4 6 + g 5 6 := by
  have hrow : ∀ k : Nat, (∑ j : Fin 7, if k < j.val then g k j.val else 0) =
      (if k < 0 then g k 0 else 0) + (if k < 1 then g k 1 else 0) + (if k < 2 then g k 2 else 0) +
      (if k < 3 then g k 3 else 0) + (if k < 4 then g k 4 else 0) + (if k < 5 then g k 5 else 0) +
      (if k < 6 then g k 6 else 0) := fun k => by rw [Fin.sum_univ_seven]; rfl
  rw [Fin.sum_univ_seven]
  change (∑ j : Fin 7, if 0 < j.val then g 0 j.val else 0) +
         (∑ j : Fin 7, if 1 < j.val then g 1 j.val else 0) +
         (∑ j : Fin 7, if 2 < j.val then g 2 j.val else 0) +
         (∑ j : Fin 7, if 3 < j.val then g 3 j.val else 0) +
         (∑ j : Fin 7, if 4 < j.val then g 4 j.val else 0) +
         (∑ j : Fin 7, if 5 < j.val then g 5 j.val else 0) +
         (∑ j : Fin 7, if 6 < j.val then g 6 j.val else 0) = _
  rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6]
  norm_num; abel

private lemma sum_fin7_eq_edgesOf (Efn f : Nat → Nat → ℚ)
    (hz0 : Efn 0 4 = 0) (hz1 : Efn 1 5 = 0)
    (hz2 : Efn 2 6 = 0)
    (hz3 : Efn 4 5 = 0) (hz4 : Efn 4 6 = 0) (hz5 : Efn 5 6 = 0) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
    ((edgesOf true).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
  rw [sum_fin7_lt (fun i j => f i j * Efn i j)]
  simp only [edgesOf, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hz0, hz1, hz2, hz3, hz4, hz5, mul_zero, zero_add, add_zero]
  abel

private lemma baseFacets_nonneg (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hz_sum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5) (hz6 : 0 ≤ z6)
    (hC3_lo : (78 : ℚ) / 1000 ≤ z3)
    (hC3_hi : z3 ≤ 186 / 1000)
    (h0 : (252 : ℚ) / 1000 ≤ z0 + z4 ∧ z0 + z4 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z0 + z4) + (z3) ∧
      3 * (z0 + z4) + (z3) ≤ 1067 / 1000)
    (h1 : (252 : ℚ) / 1000 ≤ z1 + z5 ∧ z1 + z5 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z1 + z5) + (z3) ∧
      3 * (z1 + z5) + (z3) ≤ 1067 / 1000)
    (h2 : (252 : ℚ) / 1000 ≤ z2 + z6 ∧ z2 + z6 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z2 + z6) + (z3) ∧
      3 * (z2 + z6) + (z3) ≤ 1067 / 1000)
    (ha_lo : (218 : ℚ) / 1000 ≤ z4 + z5 + z6) (ha_hi : z4 + z5 + z6 ≤ 285 / 1000)
    (hsym1 : z5 ≤ z4) (hsym2 : z6 ≤ z5) :
    ∀ g ∈ baseFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5 := by
  rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
  rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
  rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
  intro g hg
  simp only [baseFacets, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalLin]; norm_num
  · simp only [evalLin]; norm_num; linarith only [hz0]
  · simp only [evalLin]; norm_num; linarith only [hz1]
  · simp only [evalLin]; norm_num; linarith only [hz2]
  · simp only [evalLin]; norm_num; linarith only [hz3]
  · simp only [evalLin]; norm_num; linarith only [hz4]
  · simp only [evalLin]; norm_num; linarith only [hz5]
  · simp only [evalLin]; norm_num; linarith only [hz6, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hC3_lo, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hC3_hi, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [ha_lo, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [ha_hi, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hsym1]
  · simp only [evalLin]; norm_num; linarith only [hsym2, hz_sum]

private lemma aq_div_lhs (x n : ℚ) (hn : n ≠ 0) :
    (10000 : ℚ) * x / (10000 * n ^ 2) = x / n ^ 2 := by field_simp [hn]

private lemma aq_div_eq (a b n : ℚ) (hn : n ≠ 0) :
    a * (5068 * n - 10000 * b) / (10000 * n ^ 2) = (a / n) * (5068 / 10000 - b / n) := by
  field_simp [hn]

private lemma obj_lt_of_scaled (e1 e2 a n t : ℚ) (hn : 0 < n)
    (h : 100000 * (e1 + e2) + 20000 * n * a < t * n ^ 2) :
    (e1 + e2) / n ^ 2 + (1 / 5) * (a / n) < t / 100000 := by
  have hdiv := div_lt_div_of_pos_right h (show (0 : ℚ) < 100000 * n ^ 2 by positivity)
  have h1 : (100000 * (e1 + e2) + 20000 * n * a) / (100000 * n ^ 2) = (e1 + e2) / n ^ 2 + (1 / 5) * (a / n) := by
    field_simp [hn.ne']; ring
  have h2 : t * n ^ 2 / (100000 * n ^ 2) = t / 100000 := by field_simp [hn.ne']
  linarith only [hdiv, h1, h2]

set_option maxHeartbeats 800000 in
private lemma seven_cell_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (he11335 : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (col : G.Coloring (Fin 4)) (u : V) (hu_col : col u = 3)
    (hb_le : ∀ w : V, G.Adj u w → 10000 * ((G.neighborSet u).ncard + (G.neighborSet w).ncard) ≤ 5068 * Fintype.card V)
    (hC3_lo : 78 * Fintype.card V ≤ 1000 * ({w : V | col w = 3} : Set V).ncard)
    (hC3_hi : 1000 * ({w : V | col w = 3} : Set V).ncard ≤ 186 * Fintype.card V)
    (hCbig : ∀ k : Fin 4, k ≠ 3 →
      252 * Fintype.card V ≤ 1000 * ({w : V | col w = k} : Set V).ncard ∧
      1000 * ({w : V | col w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
      911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ∧
      1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V)
    (ha_lo : 218 * Fintype.card V ≤ 1000 * (G.neighborSet u).ncard)
    (ha_hi : 1000 * (G.neighborSet u).ncard ≤ 285 * Fintype.card V)
    (hsym : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 0 ∧ G.Adj u w} : Set V).ncard ∧ ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard)
    (hobj_lt : 100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet u).ncard < 21578 * Fintype.card V ^ 2)
    (hIncl : let N : ℤ := Fintype.card V
             let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
             let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
             0 ≤ N - 2 * c 1 - 2 * c 3 - 2 * a 0 - 2 * a 1)
    (hExcl_int : let N : ℤ := Fintype.card V
                 let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
                 let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
                 True)
    (hCert : ∀ (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ),
      0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → 0 ≤ z4 → 0 ≤ z5 → 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5 →
      (∀ i j, 0 ≤ Efn i j) →
      ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 →
      ((edgesOf true).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf true).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf true).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      (∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask true Tm = true →
        0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
        0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
        evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
          50 * ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) →
      (∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) →
      True →
      (21578 : ℚ) / 100000 ≤
        ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
        (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) :
    False := by
  let n : ℚ := Fintype.card V
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hn2_q : (0 : ℚ) < n ^ 2 := by positivity
  let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
  let Af : Finset V := Finset.univ.filter (fun w => G.Adj u w)
  have hAf_ind : G.IsIndepSet (Af : Set V) := by
    intro x hx y hy hne hxy
    simp only [Af, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hcl : G.IsNClique 3 ({u, x, y} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hx
        · exact hy
        · exact hx.symm
        · exact absurd rfl hab
        · exact hxy
        · exact hy.symm
        · exact hxy.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne]
        · simp [G.ne_of_adj hx, G.ne_of_adj hy]
    exact hTF _ hcl
  have hCf_ind : ∀ k : Fin 4, G.IsIndepSet (Cf k : Set V) := fun k x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hAf_ncard : (G.neighborSet u).ncard = #Af := by
    have heq : G.neighborSet u = (Af : Set V) := by ext w; simp [Af, SimpleGraph.mem_neighborSet]
    rw [heq, Set.ncard_coe_finset]
  have hCs_eq : ∀ k : Fin 4, ({w : V | col w = k} : Set V).ncard = #(Cf k) := by
    intro k; have heq : ({w : V | col w = k} : Set V) = (Cf k : Set V) := by ext w; simp [Cf]
    rw [heq, Set.ncard_coe_finset]
  let cellCol : Fin 7 → Fin 4 := fun i =>
    match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 1 | _ => 2
  let P : Fin 7 → Finset V := fun i =>
    if i.val < 4 then Cf (cellCol i) \ Af else Cf (cellCol i) ∩ Af
  have hP_sub_Cf : ∀ i : Fin 7, P i ⊆ Cf (cellCol i) := by
    intro i; dsimp [P]; split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.inter_subset_left
  have hP_sub_Af : ∀ i : Fin 7, 4 ≤ i.val → P i ⊆ Af := by
    intro i hi; dsimp [P]; rw [if_neg (by omega)]; exact Finset.inter_subset_right
  have hP_ind : ∀ i : Fin 7, G.IsIndepSet (P i : Set V) := fun i x hx y hy hne hxy =>
    hCf_ind (cellCol i) (hP_sub_Cf i hx) (hP_sub_Cf i hy) hne hxy
  have hP_disj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    dsimp only [P] at hwi hwj
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [if_pos hi, if_pos hj, Finset.mem_sdiff, Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
      have hcc : cellCol i = cellCol j := hwi.1.symm.trans hwj.1
      exact hij (by revert hcc hi hj; fin_cases i <;> fin_cases j <;> decide)
    · simp only [if_pos hi, if_neg hj, Finset.mem_sdiff, Finset.mem_inter] at hwi hwj
      exact hwi.2 hwj.2
    · simp only [if_neg hi, if_pos hj, Finset.mem_sdiff, Finset.mem_inter] at hwi hwj
      exact hwj.2 hwi.2
    · simp only [if_neg hi, if_neg hj, Finset.mem_inter, Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
      have hcc : cellCol i = cellCol j := hwi.1.symm.trans hwj.1
      exact hij (by revert hcc hi hj; fin_cases i <;> fin_cases j <;> decide)
  have hAf_no_colu : ∀ w ∈ Af, col w ≠ 3 := by
    intro w hw hcw
    simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact col.valid hw (hu_col.trans hcw.symm)
  have hP_part : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hw : G.Adj u w
    · have hne := hAf_no_colu w (by simp [Af, hw])
      generalize hc : col w = k; fin_cases k
      · exact ⟨4, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨5, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨6, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact absurd hc hne
    · generalize hc : col w = k; fin_cases k
      · exact ⟨0, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨1, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨2, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨3, by simp [P, cellCol, Cf, Af, hc, hw]⟩
  let z : Fin 7 → ℚ := fun i => (#(P i) : ℚ) / n
  have hz_nn : ∀ i : Fin 7, 0 ≤ z i := fun i => by dsimp [z]; positivity
  have hz_sum : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 = 1 := by
    have hcard : ∑ i : Fin 7, #(P i) = Fintype.card V := by
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 7))) (t := P)
        (fun i _ j _ hij => hP_disj i j hij)
      rw [hP_part, Finset.card_univ] at hc; linarith only [hc]
    have hsum7 : ∑ i : Fin 7, #(P i) = #(P 0) + #(P 1) + #(P 2) + #(P 3) + #(P 4) + #(P 5) + #(P 6) := by
      simp [Fin.sum_univ_succ]; ring
    dsimp [z]; field_simp [hn_q.ne']
    have : (#(P 0) : ℚ) + #(P 1) + #(P 2) + #(P 3) + #(P 4) + #(P 5) + #(P 6) = n := by
      dsimp only [n]; exact_mod_cast (hsum7.symm.trans hcard)
    linarith only [this]
  have hCf_split : ∀ k : Fin 4, #(Cf k) = #(Cf k \ Af) + #(Cf k ∩ Af) := fun k => by rw [Finset.card_sdiff_add_card_inter]
  have hAf_split : #Af = #(P 4) + #(P 5) + #(P 6) := by
    have hU : Af = P 4 ∪ P 5 ∪ P 6 := by
      ext w; simp only [Finset.mem_union]
      constructor
      · intro hw; have hne := hAf_no_colu w hw
        generalize hc : col w = k; fin_cases k
        · exact Or.inl (Or.inl (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inl (Or.inr (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inr (by simp [P, cellCol, Cf, Af, hc, hw])
        · exact absurd hc hne
      · rintro ((hw | hw) | hw)
        · exact hP_sub_Af 4 (by decide) hw
        · exact hP_sub_Af 5 (by decide) hw
        · exact hP_sub_Af 6 (by decide) hw
    rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP_disj 4 6 (by decide), hP_disj 5 6 (by decide)⟩),
      Finset.card_union_of_disjoint (hP_disj 4 5 (by decide))]
  have ha_eq : ((G.neighborSet u).ncard : ℚ) / n = z 4 + z 5 + z 6 := by
    rw [hAf_ncard, hAf_split]; dsimp [z]; push_cast; ring
  have hcolu_empty : #(Cf 3 ∩ Af) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; simp only [Cf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hAf_no_colu w hw.2 hw.1
  -- Cell ncard equalities connecting c0..c5 in hIncl/hExcl_int to P 0..P 5!
  have hP0_nc : ({w : V | col w = 0 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 0) := by
    have heq : ({w : V | col w = 0 ∧ ¬ G.Adj u w} : Set V) = (P 0 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP1_nc : ({w : V | col w = 1 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 1) := by
    have heq : ({w : V | col w = 1 ∧ ¬ G.Adj u w} : Set V) = (P 1 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP2_nc : ({w : V | col w = 2 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 2) := by
    have heq : ({w : V | col w = 2 ∧ ¬ G.Adj u w} : Set V) = (P 2 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP3_nc : ({w : V | col w = 3 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 3) := by
    have heq : ({w : V | col w = 3 ∧ ¬ G.Adj u w} : Set V) = (P 3 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP4_nc : ({w : V | col w = 0 ∧ G.Adj u w} : Set V).ncard = #(P 4) := by
    have heq : ({w : V | col w = 0 ∧ G.Adj u w} : Set V) = (P 4 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP5_nc : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard = #(P 5) := by
    have heq : ({w : V | col w = 1 ∧ G.Adj u w} : Set V) = (P 5 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hhp_iff : ∀ (v : V7), 0 ≤ evalLin v (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ↔
      (0 : ℤ) ≤ v.c0 * (Fintype.card V : ℤ) + v.c1 * (#(P 0) : ℤ) + v.c2 * (#(P 1) : ℤ) +
        v.c3 * (#(P 2) : ℤ) + v.c4 * (#(P 3) : ℤ) + v.c5 * (#(P 4) : ℤ) + v.c6 * (#(P 5) : ℤ) :=
    fun v => evalLin_div_nonneg_iff v hn #(P 0) #(P 1) #(P 2) #(P 3) #(P 4) #(P 5)
  -- Forbidden pairs
  have hforb : ∀ i j : Fin 7, (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → crossEdges G (P i) (P j) = 0 := by
    intro i j h; rcases h with hcol | ⟨hi, hj⟩
    · apply crossEdges_indep_eq_zero; intro x hx y hy hne hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      have hx' : x ∈ (Cf (cellCol i) : Set V) := by rcases hx with hx | hx; exact hP_sub_Cf i hx; rw [hcol]; exact hP_sub_Cf j hx
      have hy' : y ∈ (Cf (cellCol i) : Set V) := by rcases hy with hy | hy; exact hP_sub_Cf i hy; rw [hcol]; exact hP_sub_Cf j hy
      exact hCf_ind (cellCol i) hx' hy' hne hxy
    · apply crossEdges_indep_eq_zero; intro x hx y hy hne hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      have hx' : x ∈ (Af : Set V) := by rcases hx with hx | hx; exact hP_sub_Af i hi hx; exact hP_sub_Af j hj hx
      have hy' : y ∈ (Af : Set V) := by rcases hy with hy | hy; exact hP_sub_Af i hi hy; exact hP_sub_Af j hj hy
      exact hAf_ind hx' hy' hne hxy
  let Efn : Nat → Nat → ℚ := fun i j =>
    if h : i < 7 ∧ j < 7 then (crossEdges G (P ⟨i, h.1⟩) (P ⟨j, h.2⟩) : ℚ) / n ^ 2 else 0
  have hEfn_fin : ∀ i j : Fin 7, Efn i.val j.val = (crossEdges G (P i) (P j) : ℚ) / n ^ 2 :=
    fun i j => dif_pos ⟨i.isLt, j.isLt⟩
  have hE_nn : ∀ i j, 0 ≤ Efn i j := fun i j => by dsimp [Efn]; split_ifs <;> positivity
  have hsum_all_eq_edges : ∀ (f : Nat → Nat → ℚ),
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
      ((edgesOf true).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
    intro f
    have hzero : ∀ i j : Fin 7, i.val < j.val → (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → Efn i.val j.val = 0 := by
      intro i j _ h; rw [hEfn_fin, hforb i j h]; simp
    exact sum_fin7_eq_edgesOf Efn f
      (hzero 0 4 (by decide) (Or.inl rfl))
      (hzero 1 5 (by decide) (Or.inl rfl))
      (hzero 2 6 (by decide) (Or.inl rfl))
      (hzero 4 5 (by decide) (Or.inr ⟨by decide, by decide⟩))
      (hzero 4 6 (by decide) (Or.inr ⟨by decide, by decide⟩))
      (hzero 5 6 (by decide) (Or.inr ⟨by decide, by decide⟩))
  -- Convert nat color/degree bounds to ℚ for baseFacets!
  have hC3_lo_q : (78 : ℚ) / 1000 ≤ (#(Cf 3) : ℚ) / n := by
    rw [hCs_eq 3] at hC3_lo; rw [div_le_div_iff₀ (by norm_num) hn_q]
    have : (78 : ℚ) * n ≤ 1000 * (#(Cf 3) : ℚ) := by dsimp only [n]; exact_mod_cast hC3_lo
    linarith only [this]
  have hC3_hi_q : (#(Cf 3) : ℚ) / n ≤ 186 / 1000 := by
    rw [hCs_eq 3] at hC3_hi; rw [div_le_div_iff₀ hn_q (by norm_num)]
    have : 1000 * (#(Cf 3) : ℚ) ≤ (186 : ℚ) * n := by dsimp only [n]; exact_mod_cast hC3_hi
    linarith only [this]
  have hCbig_q : ∀ k : Fin 4, k ≠ 3 →
      (252 : ℚ) / 1000 ≤ (#(Cf k) : ℚ) / n ∧ (#(Cf k) : ℚ) / n ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * ((#(Cf k) : ℚ) / n) + (#(Cf 3) : ℚ) / n ∧
      3 * ((#(Cf k) : ℚ) / n) + (#(Cf 3) : ℚ) / n ≤ 1067 / 1000 := by
    intro k hk; have h := hCbig k hk; rw [hCs_eq k, hCs_eq 3] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) hn_q]
      have : (252 : ℚ) * n ≤ 1000 * (#(Cf k) : ℚ) := by dsimp only [n]; exact_mod_cast h.1
      linarith only [this]
    · rw [div_le_div_iff₀ hn_q (by norm_num)]
      have : 1000 * (#(Cf k) : ℚ) ≤ (313 : ℚ) * n := by dsimp only [n]; exact_mod_cast h.2.1
      linarith only [this]
    · have h1 : (911 : ℚ) * n ≤ 1000 * (3 * (#(Cf k) : ℚ) + (#(Cf 3) : ℚ)) := by dsimp only [n]; exact_mod_cast h.2.2.1
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℚ) ≤ 1000 * n by positivity)
      field_simp [hn_q.ne'] at h2 ⊢; linarith only [h2]
    · have h1 : 1000 * (3 * (#(Cf k) : ℚ) + (#(Cf 3) : ℚ)) ≤ (1067 : ℚ) * n := by dsimp only [n]; exact_mod_cast h.2.2.2
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℚ) ≤ 1000 * n by positivity)
      field_simp [hn_q.ne'] at h2 ⊢; linarith only [h2]
  have ha_lo_q : (218 : ℚ) / 1000 ≤ ((G.neighborSet u).ncard : ℚ) / n := by
    rw [div_le_div_iff₀ (by norm_num) hn_q]
    have : (218 : ℚ) * n ≤ 1000 * ((G.neighborSet u).ncard : ℚ) := by dsimp only [n]; exact_mod_cast ha_lo
    linarith only [this]
  have ha_hi_q : ((G.neighborSet u).ncard : ℚ) / n ≤ 285 / 1000 := by
    rw [div_le_div_iff₀ hn_q (by norm_num)]
    have : 1000 * ((G.neighborSet u).ncard : ℚ) ≤ (285 : ℚ) * n := by dsimp only [n]; exact_mod_cast ha_hi
    linarith only [this]
  have hBase_nn : ∀ g ∈ baseFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    have h0 := hCbig_q 0 (by decide); have h1 := hCbig_q 1 (by decide); have h2 := hCbig_q 2 (by decide)
    have hc3 : (#(Cf 3) : ℚ) / n = z 3 := by
      have h := hCf_split 3; rw [hcolu_empty] at h
      have hp : #(Cf 3) = #(P 3) := by dsimp [P, cellCol]; omega
      dsimp [z]; rw [hp]
    have hc0 : (#(Cf 0) : ℚ) / n = z 0 + z 4 := by have h := hCf_split 0; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc1 : (#(Cf 1) : ℚ) / n = z 1 + z 5 := by have h := hCf_split 1; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc2 : (#(Cf 2) : ℚ) / n = z 2 + z 6 := by have h := hCf_split 2; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hP6_nc : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard = #(P 6) := by
      have heq : ({w : V | col w = 2 ∧ G.Adj u w} : Set V) = (P 6 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
      rw [heq, Set.ncard_coe_finset]
    have hsym_q1 : z 5 ≤ z 4 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP4_nc, ← hP5_nc]; exact_mod_cast hsym.1
    have hsym_q2 : z 6 ≤ z 5 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP5_nc, ← hP6_nc]; exact_mod_cast hsym.2
    rw [hc0, hc3] at h0; rw [hc1, hc3] at h1; rw [hc2, hc3] at h2; rw [hc3] at hC3_lo_q hC3_hi_q
    rw [ha_eq] at ha_lo_q ha_hi_q
    exact baseFacets_nonneg (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) hz_sum
      (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (hz_nn 6)
      hC3_lo_q hC3_hi_q h0 h1 h2 ha_lo_q ha_hi_q hsym_q1 hsym_q2
  have hInit_nn : ∀ g ∈ initFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    dsimp only at hIncl
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hIncl
    
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · subst hg; rw [hhp_iff]; dsimp only; linarith only [hIncl]
  have hExcl_z : True := by
    trivial
  -- hcut_sound, heV_hi, heA4/5/6 (reused identically!)
  have hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask true Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      0 ≤ evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ≤
        50 * ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum := by
    intro Sm Tm hST_disj hTm_ind hS_nn hST_nn
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    let T : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Tm i.val then P i else ∅)
    have hbit_disj : ∀ i : Fin 7, ¬ (bitOn Sm i.val = true ∧ bitOn Tm i.val = true) := by
      intro i ⟨h1, h2⟩; simp only [beq_iff_eq] at hST_disj; simp only [bitOn, beq_iff_eq] at h1 h2
      have h0 : ((Sm &&& Tm) >>> i.val) &&& 1 = 0 := by rw [hST_disj]; simp
      have hland : ((Sm &&& Tm) >>> i.val) &&& 1 = ((Sm >>> i.val) &&& 1) &&& ((Tm >>> i.val) &&& 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_shiftRight]
        cases Sm.testBit (i.val + k) <;> cases Tm.testBit (i.val + k) <;> cases (1 : Nat).testBit k <;> rfl
      rw [hland, h1, h2] at h0; exact absurd h0 (by decide)
    have hdisj_ST : Disjoint S T := by
      rw [Finset.disjoint_left]; intro w hwS hwT
      simp only [S, T, Finset.mem_biUnion, Finset.mem_univ, true_and] at hwS hwT
      rcases hwS with ⟨i, hi⟩; rcases hwT with ⟨j, hj⟩
      by_cases hbi : bitOn Sm i.val = true
      · by_cases hbj : bitOn Tm j.val = true
        · rw [if_pos hbi] at hi; rw [if_pos hbj] at hj
          by_cases hij : i = j
          · subst hij; exact hbit_disj i ⟨hbi, hbj⟩
          · exact Finset.disjoint_left.mp (hP_disj i j hij) hi hj
        · rw [if_neg hbj] at hj; exact Finset.notMem_empty w hj
      · rw [if_neg hbi] at hi; exact Finset.notMem_empty w hi
    have hcard_mask : ∀ M : Nat,
        (#(Finset.univ.biUnion (fun i : Fin 7 => if bitOn M i.val then P i else ∅)) : ℚ) / n =
        (if bitOn M 0 then z 0 else 0) + (if bitOn M 1 then z 1 else 0) + (if bitOn M 2 then z 2 else 0) +
        (if bitOn M 3 then z 3 else 0) + (if bitOn M 4 then z 4 else 0) + (if bitOn M 5 then z 5 else 0) +
        (if bitOn M 6 then z 6 else 0) := by
      intro M
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 7)))
        (t := fun i : Fin 7 => if bitOn M i.val then P i else ∅)
        (fun i _ j _ hij => by change Disjoint (if bitOn M i.val then P i else ∅) (if bitOn M j.val then P j else ∅); split_ifs <;> simp [hP_disj i j hij])
      rw [hc]; simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]; dsimp [z]
      have hite : ∀ (b : Bool) (i : Fin 7), ((#(if b then P i else ∅) : ℕ) : ℚ) / n = if b then (#(P i) : ℚ) / n else 0 := by
        intro b i; cases b <;> simp
      simp only [Nat.cast_add, add_div, hite]
    have hT_ev : evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = 1000 * ((#T : ℚ) / n) := by
      dsimp [vec1000T, T]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Tm]
      have hb : ∀ (k : Nat) (v : ℚ), (bit1000 Tm k : ℚ) * v = 1000 * (if bitOn Tm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]; by_cases h : ((Tm >>> k) &&& 1 == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hS_ev : evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = 1000 * (1 / 2 - (#S : ℚ) / n) := by
      dsimp [vec500m1000S, S]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Sm]
      have hb : ∀ (k : Nat) (v : ℚ), ((-bit1000 Sm k : ℤ) : ℚ) * v = -1000 * (if bitOn Sm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]; by_cases h : ((Sm >>> k) &&& 1 == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hST_ev : evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) =
        1000 * ((#S : ℚ) / n + (#T : ℚ) / n - 1 / 2) := by
      dsimp [vec1000STm500, S, T]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Sm, hcard_mask Tm]
      have hb : ∀ (k : Nat) (v : ℚ), ((bit1000 Sm k + bit1000 Tm k : ℤ) : ℚ) * v =
          1000 * (if bitOn Sm k then v else 0) + 1000 * (if bitOn Tm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]
        by_cases h1 : ((Sm >>> k) &&& 1 == 1) = true <;> by_cases h2 : ((Tm >>> k) &&& 1 == 1) = true <;>
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hS_nat : 2 * #S ≤ Fintype.card V := by
      rw [hS_ev] at hS_nn; have h1 : (#S : ℚ) / n ≤ 1 / 2 := by linarith only [hS_nn]
      rw [div_le_iff₀ hn_q] at h1
      exact_mod_cast (show ((2 * #S : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) by push_cast; linarith only [h1])
    have hST_nat : Fintype.card V ≤ 2 * (#S + #T) := by
      rw [hST_ev] at hST_nn; have h1 : 1 / 2 ≤ (#S : ℚ) / n + (#T : ℚ) / n := by linarith only [hST_nn]
      have h2 := mul_le_mul_of_nonneg_right h1 hn_q.le; field_simp [hn_q.ne'] at h2
      exact_mod_cast (show (Fintype.card V : ℚ) ≤ ((2 * (#S + #T) : ℕ) : ℚ) by push_cast; linarith only [h2])
    have hT_ind : G.IsIndepSet (T : Set V) := by
      have hsub_ind : ∀ (I : Set V), G.IsIndepSet I → (∀ i : Fin 7, bitOn Tm i.val = true → (P i : Set V) ⊆ I) → G.IsIndepSet (T : Set V) := by
        intro I hI hsub x hx y hy hne hxy
        simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨i, hi⟩; rcases hy with ⟨j, hj⟩
        by_cases hbi : bitOn Tm i.val = true
        · rw [if_pos hbi] at hi
          by_cases hbj : bitOn Tm j.val = true
          · rw [if_pos hbj] at hj; exact hI (hsub i hbi hi) (hsub j hbj hj) hne hxy
          · rw [if_neg hbj] at hj; exact absurd hj (Finset.notMem_empty y)
        · rw [if_neg hbi] at hi; exact absurd hi (Finset.notMem_empty x)
      simp only [isIndepMask, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hTm_ind
      rcases hTm_ind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ hAf_ind (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Af _ (by decide)))
    have hcut := fractional_sparse_half_cleared G hn hH S T hdisj_ST hT_ind hS_nat hST_nat
    have heS : ((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then Efn i.val j.val else 0 := by
      rw [induce_biUnion_indep_edges G P hP_disj hP_ind Sm]
      simp only [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hEfn_fin]
      · simp
    have hcrST : (crossEdges G S T : ℚ) / n ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7,
          if i.val < j.val ∧ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true))
          then Efn i.val j.val else 0 := by
      rw [crossEdges_biUnion_disj G P hP_disj Sm Tm hST_disj]
      simp only [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hEfn_fin]
      · simp
    have hRHS_eq : ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum =
        evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
        evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * ((crossEdges G S T : ℚ) / n ^ 2) := by
      rw [← hsum_all_eq_edges (fun i j => evalLin (ceV7 Sm Tm i j) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)),
        heS, hcrST, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val
      · by_cases hSS : bitOn Sm i.val = true ∧ bitOn Sm j.val = true
        · have hnotST : ¬ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩); exact hbit_disj j ⟨hSS.2, h⟩; exact hbit_disj i ⟨hSS.1, h⟩
          have hce : ceV7 Sm Tm i.val j.val = vec1000T Tm := by dsimp [ceV7]; simp [hSS.1, hSS.2]
          rw [hce, if_pos hlt, if_pos ⟨hlt, hSS⟩, if_neg (fun h => hnotST h.2)]; ring
        · by_cases hST : (bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true)
          · have h1 : (bitOn Sm i.val && bitOn Sm j.val) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hSS; simpa [Bool.and_eq_true] using h
            have h2 : ((bitOn Sm i.val && bitOn Tm j.val) || (bitOn Sm j.val && bitOn Tm i.val)) = true := by rcases hST with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
            have hce : ceV7 Sm Tm i.val j.val = vec500m1000S Sm := by
              dsimp [ceV7]; rw [if_neg (by rw [h1]; decide), if_pos h2]
            rw [hce, if_pos hlt, if_neg (fun h => hSS h.2), if_pos ⟨hlt, hST⟩]; ring
          · have h1 : (bitOn Sm i.val && bitOn Sm j.val) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hSS; simpa [Bool.and_eq_true] using h
            have h2 : ((bitOn Sm i.val && bitOn Tm j.val) || (bitOn Sm j.val && bitOn Tm i.val)) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hST; simpa [Bool.or_eq_true, Bool.and_eq_true] using h
            have hce : ceV7 Sm Tm i.val j.val = zeroV7 := by
              dsimp [ceV7]; rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)]
            rw [hce, if_pos hlt, if_neg (fun h => hSS h.2), if_neg (fun h => hST h.2), evalLin_zero]; ring
      · simp [hlt]
    dsimp only at hcut
    rw [hRHS_eq, hT_ev, hS_ev]
    have hLHS : 50 * (1000 * ((#T : ℚ) / n) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
        1000 * (1 / 2 - (#S : ℚ) / n) * ((crossEdges G S T : ℚ) / n ^ 2)) =
        1000 * (50 * (((#T : ℚ) / n) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
          (1 / 2 - (#S : ℚ) / n) * ((crossEdges G S T : ℚ) / n ^ 2))) := by ring
    rw [hLHS]; linarith only [hcut]
  have heV : (G.edgeSet.ncard : ℚ) / n ^ 2 = ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then Efn i.val j.val else 0 := by
    have h127 : Finset.univ.biUnion (fun i : Fin 7 => if bitOn 127 i.val then P i else ∅) = Finset.univ := by
      have : ∀ i : Fin 7, bitOn 127 i.val = true := fun i => by fin_cases i <;> decide
      simp only [this, ↓reduceIte]; exact hP_part
    have heq_univ : G.edgeSet.ncard = (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard := by
      rw [Finset.coe_univ]; symm
      refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he; rcases e with ⟨⟨x, _⟩, ⟨y, _⟩⟩; exact he
      · intro e₁ e₂ _ _ h
        rcases e₁ with ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩; rcases e₂ with ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩
        simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro e he; rcases e with ⟨x, y⟩; exact ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), he, rfl⟩
    rw [heq_univ, ← h127, induce_biUnion_indep_edges G P hP_disj hP_ind 127]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : bitOn 127 i.val = true := by fin_cases i <;> decide
    have hj : bitOn 127 j.val = true := by fin_cases j <;> decide
    by_cases hlt : i.val < j.val
    · simp [hlt, hi, hj, Efn, i.isLt, j.isLt]
    · simp [hlt]
  have heV_hi : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 := by
    have h1 : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum = (G.edgeSet.ncard : ℚ) / n ^ 2 := by
      rw [heV]; have h2 := hsum_all_eq_edges (fun _ _ => (1 : ℚ)); simp only [one_mul] at h2; exact h2.symm
    rw [h1, div_le_iff₀ hn2_q]
    have : (100000 * G.edgeSet.ncard : ℚ) < 11335 * n ^ 2 := by dsimp only [n]; exact_mod_cast he11335
    linarith only [this]
  have heAq_bound : ∀ q : Fin 7, 4 ≤ q.val →
      ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum ≤
      z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
    intro q hq4
    have hsum_q : ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
        (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 := by
      have h1 := hsum_all_eq_edges (fun i j => if i == q.val || j == q.val then (1 : ℚ) else 0)
      have h1' : ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
          ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0 := by
        have hmap : ((edgesOf true).map (fun e => (if e.1 == q.val || e.2.1 == q.val then (1 : ℚ) else 0) * Efn e.1 e.2.1)).sum =
            ((edgesOf true).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum := by
          congr 1; apply List.map_congr_left; intro e _; split_ifs <;> ring
        rw [← hmap, ← h1]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i.val < j.val <;> by_cases hq : i.val = q.val ∨ j.val = q.val
        · have hb : (i.val == q.val || j.val == q.val) = true := by
            rcases hq with h | h <;> simp [h]
          simp only [hlt, hq, hb, and_self, ↓reduceIte, one_mul]
        · have hb : (i.val == q.val || j.val == q.val) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact hq h
          simp only [hlt, hq, hb, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul]
        · simp only [hlt, false_and, ↓reduceIte]
        · simp only [hlt, false_and, ↓reduceIte]
      rw [h1']
      have hcr_all : crossEdges G (P q) Finset.univ = ∑ i : Fin 7, crossEdges G (P i) (P q) := by
        rw [← hP_part]
        have hsum_biU_r : ∀ (s : Finset (Fin 7)), crossEdges G (P q) (s.biUnion P) = ∑ i ∈ s, crossEdges G (P i) (P q) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [crossEdges_empty_right]
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hda : Disjoint (P a) (s.biUnion P) := by
              rw [Finset.disjoint_biUnion_right]; intro j hj; exact hP_disj a j (fun h => ha (h ▸ hj))
            rw [crossEdges_union_right G _ _ _ hda, crossEdges_comm G (P q) (P a), ih]
        exact hsum_biU_r Finset.univ
      rw [hcr_all, Nat.cast_sum, Finset.sum_div]
      have hzero_ge4 : ∀ i : Fin 7, 4 ≤ i.val → crossEdges G (P i) (P q) = 0 := fun i hi => hforb i q (Or.inr ⟨hi, hq4⟩)
      have hE_eq : ∀ i : Fin 7, (crossEdges G (P i) (P q) : ℚ) / n ^ 2 = if i.val < q.val then Efn i.val q.val else 0 := by
        intro i; by_cases hlt : i.val < q.val
        · rw [if_pos hlt, hEfn_fin]
        · rw [if_neg hlt, hzero_ge4 i (by omega)]; simp
      simp_rw [hE_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hzero_r : ∀ j : Fin 7, i.val = q.val → i.val < j.val → Efn i.val j.val = 0 := by
        intro j hi hlt; rw [hEfn_fin, hforb i j (Or.inr ⟨by omega, by omega⟩)]; simp
      have hinner : (∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0) =
          (∑ j : Fin 7, if j = q then (if i.val < q.val then Efn i.val q.val else 0) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjq : j = q
        · subst hjq; by_cases hlt : i.val < j.val <;> simp [hlt]
        · have hjne : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          by_cases hlt : i.val < j.val
          · by_cases hiq : i.val = q.val
            · rw [if_pos ⟨hlt, Or.inl hiq⟩, if_neg hjq, hzero_r j hiq hlt]
            · simp [hlt, hiq, hjne, hjq]
          · simp [hlt, hjq]
      rw [hinner, Finset.sum_ite_eq', if_pos (Finset.mem_univ q)]
    rw [hsum_q]
    have hcr_le : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) ≤ (#(P q) : ℚ) * (5068 * n - 10000 * (#Af : ℚ)) := by
      have hnat : 10000 * crossEdges G (P q) Finset.univ ≤ #(P q) * (5068 * Fintype.card V - 10000 * #Af) := by
        rw [crossEdges_comm, crossEdges_eq_sum_right]
        have hterm : ∀ w ∈ P q, 10000 * (Finset.univ.filter (fun a => G.Adj a w)).card ≤ 5068 * Fintype.card V - 10000 * #Af := by
          intro w hw
          have hwA : G.Adj u w := by
            have := hP_sub_Af q hq4 hw; simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          have hdeg : (Finset.univ.filter (fun a => G.Adj a w)).card = (G.neighborSet w).ncard := by
            have heq : G.neighborSet w = ((Finset.univ.filter (fun a => G.Adj a w) : Finset V) : Set V) := by
              ext a; simp [SimpleGraph.mem_neighborSet, G.adj_comm]
            rw [heq, Set.ncard_coe_finset]
          have hb := hb_le w hwA; rw [hAf_ncard] at hb; rw [hdeg]; omega
        have hsum_le := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_le; exact hsum_le
      have hge : 10000 * #Af ≤ 5068 * Fintype.card V := by
        rw [← hAf_ncard]; omega
      have hq' : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) ≤ (#(P q) : ℚ) * ((5068 * Fintype.card V - 10000 * #Af : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hge] at hq'; push_cast at hq'; exact hq'
    have hdiv := div_le_div_of_nonneg_right hcr_le (show (0 : ℚ) ≤ 10000 * n ^ 2 by positivity)
    have hAf_q : (#Af : ℚ) / n = z 4 + z 5 + z 6 := by rw [← hAf_ncard]; exact ha_eq
    have hL : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) / (10000 * n ^ 2) = (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 :=
      aq_div_lhs (crossEdges G (P q) Finset.univ : ℚ) n hn_q.ne'
    have hR : (#(P q) : ℚ) * (5068 * n - 10000 * (#Af : ℚ)) / (10000 * n ^ 2) = z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
      rw [← hAf_q]; exact aq_div_eq (#(P q) : ℚ) (#Af : ℚ) n hn_q.ne'
    linarith only [hdiv, hL, hR]
  have hba_ev : evalLin vec5068m10000A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 10000 = 5068 / 10000 - (z 4 + z 5 + z 6) := by
    dsimp [vec5068m10000A]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA4_ev : evalLin vec1000A4 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 4 := by
    dsimp [vec1000A4]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA5_ev : evalLin vec1000A5 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 5 := by
    dsimp [vec1000A5]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA6_ev : evalLin vec1000A6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 6 := by
    dsimp [vec1000A6]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hmain := hCert (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) Efn
    (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (by linarith only [hz_sum, hz_nn 6])
    hE_nn heV_hi
    (by rw [hA4_ev, hba_ev]; exact heAq_bound 4 (by decide))
    (by rw [hA5_ev, hba_ev]; exact heAq_bound 5 (by decide))
    (by rw [hA6_ev, hba_ev]; exact heAq_bound 6 (by decide))
    hcut_sound hInit_nn hExcl_z
  have hA_ev : evalLin vec1000A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = ((G.neighborSet u).ncard : ℚ) / n := by
    rw [ha_eq]; dsimp [vec1000A]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have heVA : ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ) / n ^ 2 =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ i.val < 4 ∧ j.val < 4 then Efn i.val j.val else 0 := by
    have h15 : ((Finset.univ.biUnion (fun i : Fin 7 => if bitOn 15 i.val then P i else ∅) : Finset V) : Set V) =
        Set.univ \ G.neighborSet u := by
      ext w; simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_diff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp [bitOn, P, Af] at hi <;> exact ⟨Set.mem_univ w, hi.2⟩
      · intro hw; generalize hc : col w = k; fin_cases k
        · exact ⟨0, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨1, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨2, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨3, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
    rw [← h15, induce_biUnion_indep_edges G P hP_disj hP_ind 15]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hbi : bitOn 15 i.val = decide (i.val < 4) := by fin_cases i <;> decide
    have hbj : bitOn 15 j.val = decide (j.val < 4) := by fin_cases j <;> decide
    by_cases hlt : i.val < j.val <;> by_cases hi4 : i.val < 4 <;> by_cases hj4 : j.val < 4
    · simp [hlt, hi4, hj4, hbi, hbj, Efn, i.isLt, j.isLt]
    all_goals simp [hlt, hi4, hj4, hbi, hbj]
  have hobj_edges : ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum =
      ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) / n ^ 2 := by
    rw [add_div, heV, heVA]
    have hcomb : (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then Efn i.val j.val else 0) +
        (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ i.val < 4 ∧ j.val < 4 then Efn i.val j.val else 0) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then (if i.val < 4 ∧ j.val < 4 then (2 : ℚ) else 1) * Efn i.val j.val else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val <;> by_cases h4 : i.val < 4 ∧ j.val < 4 <;> simp [hlt, h4] <;> ring
    rw [hcomb, hsum_all_eq_edges (fun i j => if i < 4 ∧ j < 4 then (2 : ℚ) else 1)]
    simp [edgesOf]
  rw [hA_ev, hobj_edges] at hmain
  have hlt_q : ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) / n ^ 2 +
      (1 / 5) * (((G.neighborSet u).ncard : ℚ) / n) < (21578 : ℚ) / 100000 := by
    have hq : (100000 : ℚ) * ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) +
        20000 * n * ((G.neighborSet u).ncard : ℚ) < (21578 : ℚ) * n ^ 2 := by dsimp only [n]; exact_mod_cast hobj_lt
    exact obj_lt_of_scaled (G.edgeSet.ncard : ℚ) ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)
      ((G.neighborSet u).ncard : ℚ) n (21578 : ℚ) hn_q hq
  linarith only [hmain, hlt_q]

/- ## Section 5: Per-Leaf Exact Kernel Certificates (14 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_3 : List V7 := G_1 ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩]
private def G_5 : List V7 := G_3 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_7 : List V7 := G_5 ++ [⟨500, 0, -1000, -1000, 0, 0, 0⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨500, 0, -1000, -1000, 0, 0, 0⟩]
private def G_9 : List V7 := G_7 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_11 : List V7 := G_10 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_13 : List V7 := G_2 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_14 : List V7 := G_2 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_15 : List V7 := G_14 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_16 : List V7 := G_14 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_17 : List V7 := G_16 ++ [⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_19 : List V7 := G_18 ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩]
private def G_20 : List V7 := G_18 ++ [negV7 ⟨500, -1000, -1000, 0, -1000, 0, 0⟩]
private def G_21 : List V7 := G_20 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_23 : List V7 := G_22 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_24 : List V7 := G_22 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_25 : List V7 := G_24 ++ [⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]
private def G_26 : List V7 := G_24 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]

private def L_0 : List Nat := [1000000,0,0,0,4,89453216087803403748356,112900295320694478128311,74819143528845599333469,83704604232890853950471,21,28842,7,192,6412,3220,4822,4825,4826,9631,1152025,7,24768,64016,128020,192022,192025,192027,384031,28876,7,192,6412,3216,4822,4825,4827,9631,1937,4,128,328,336,340,76898,7,1472,12808,12812,12820,12823,12824,25625,384003,6,192,128008,64020,128022,64024,128025,76881,7,1472,12808,12816,12820,12823,12824,25625,64050,5,448,8020,24023,8026,24030,134,1,94,1152049,7,7104,128016,256020,192023,192024,192028,192029,1954,4,128,328,332,340,768002,5,78912,64012,128020,192025,192030,768001,6,78912,64016,128020,192024,192025,192029,128018,6,4032,32020,32023,32025,32027,64030,1988,4,128,328,332,336,1985,6,128,328,336,340,984,985,1152010,7,66624,128012,64020,384022,384025,384026,192031,96009,5,6976,32022,16024,32025,48031,64084,5,448,8016,24023,8027,24030,217,2,89,95,234,3,88,89,90,25,641740800,5953556500,5686681623,9312968728,13575385113,4675137562,2074521630,2955547160,18390921754,12844319454,1093006107,930202396,8789558235,15771292636,16236229599,3913585693,955446554,2793899485,228943327,7757006364,6951552541,5935289886,22689949276,7739188830,5697357597,3,15867648,26185857,353093378,34,4915456,7,1472,12808,12816,12820,12823,12824,25625,7,275828928,1461353736,162135372,240772944,256763736,51870748,305425821,245889,6,128,328,332,336,984,988,4,187307795,31259734,88994840,153712155,4096066,5,448,8020,24023,8026,24030,7,117811904,856156232,706038795,828273295,212274902,446623960,999818137,8451,3,88,89,90,7,100477824,381142920,435883660,95710614,374428312,265864473,360699226,73728260,7,24768,64016,128020,192022,192025,192027,384031,7,47538368,1480483531,34535056,657293783,919282392,729610137,181242719,10245,1,91,7,201953280,330485064,328663308,316647124,159525143,555550361,386034138,1843462,7,192,6412,3220,4822,4825,4826,9631,4,499330251,140838228,142273881,210472666,1843271,7,192,6412,3216,4822,4825,4827,9631,6,43353152,61538252,453085527,750193690,395794395,334121438,12296,1,95,7,141266816,467773067,1061833423,151535126,1312150233,73862490,1015158111,1843337,7,192,6412,3216,4822,4825,4827,9631,7,214564416,369539464,103831316,69067031,358501721,515213274,22542811,8458,2,89,95,7,97588096,499467083,678128592,321322902,249201049,885463194,66083358,73728130,7,7104,128016,256020,192023,192024,192028,192029,7,144493248,734901768,63453964,188497364,113940439,299336728,650099801,4915457,7,1472,12808,12812,12820,12823,12824,25625,7,269433856,1488202632,353691852,154217488,235002134,797203418,276856541,9291,2,88,91,2,158277016,202056153,32768261,7,21824,64012,128023,128025,64026,64027,256031,1,1894744,8323,2,88,91,7,59786624,10428620,280111638,222248152,343112921,23082266,164644571,12556,1,90,4,465052239,37299544,163255706,48383327,8269,2,88,91,4,5548111,29443288,204832025,31202138,8270,1,90,7,202257600,385801675,134969940,290956438,333388121,406406170,757458975,8463,1,90,2,846935631,17666072,8272,1,92,7,33215872,753234059,390217423,195075673,201865370,325063324,206729054,8337,1,92,7,65736704,144101131,258860952,624653338,279272988,290229981,119323487,4096064,5,448,8016,24023,8027,24030,6,28359244,56253139,29584086,23127128,206672345,242166363,12555,1,95,1,394502170,8334,1,95,7,176554120,238068108,456891028,459686231,32976408,325616217,806238365,8709,1,92,7,84741888,47926411,307435663,51080984,479169116,152608669,289068895,10248,2,89,95,6,74154888,1319145995,109533715,1007127320,721052953,351403676,1843282,7,192,6412,3220,4822,4825,4826,9631,7,44444672,185576971,1162181519,375305491,252834967,663066904,827244825,9221,2,88,91,4,230154880,268425228,77132439,587790938,81922195,7,122304,64012,192026,192027,128028,512029,128030,1,84863894,1844298,7,192,6412,3216,4822,4825,4827,9631,6,495898323,208121174,701807384,577879897,62123355,791527455,123156,4,128,328,336,340,4,446503766,267774040,1086392730,205395359,123155,4,128,328,332,340,3,192426390,184721305,653364511,81921108,7,122304,64012,192026,192027,128028,512029,128030,1,68816278,0,0,11,8509453337,9382700438,9417921945,6619612570,3824948639,39166899737,20690069018,26334410267,42645665371,5591455327,13888558811,2,8185920,18305730,15,22701163288,5190473110,18250921368,38641030553,22594700699,55585830303,36530861592,43820246553,24582952474,57231255067,47691990619,32252491359,84397741727,56751896283,13835343839,2,1129384960,231478531,15,9520055702,10629707161,42929169819,61265024415,20196419098,71291995675,69467518495,14853416537,6019417690,26275575387,88394647135,39502943899,57710311071,45658244827,2945664991,2,180395331,1368792770,9,373302687,3497711064,6444119576,8682841626,41731208731,12068234780,7134668378,43577054811,31693243996,0,15,30263354585,18971854047,19869799832,10964207001,29630662043,7344059807,34593629720,26657388057,41245890075,8071001690,4347803227,3687499358,1042642586,57042085595,29427689183,1,380554625,13,1469403928,15437538713,45187319195,36754916767,8332576280,6093436441,29438023194,19751192091,78592546395,6786360986,36055144155,52653426399,7194093535,3,496188672,283265027,802451522,16,14767199638,29301982617,11764782491,15422895519,11109070360,16381560346,56297362971,5331813916,6260356639,28360402521,6234048090,11664815707,58594592351,32989148827,22432224927,8552011483,2,452499139,504805890,8,13554652376,6429848793,5167764890,17772115480,6920889881,64613488155,37058307675,6572509151,0,14,493576921,6477808408,5552002073,9401107672,22063019225,47434630362,9689523606,35467179416,40000255387,6162785817,42012829211,15649572443,5618402971,39127025371,0,19,31315739155,10166678233,71293920467,19097732313,4622316950,818144664,3349747097,2858808730,43052926363,44111074719,1183077913,5028476442,56194958875,20325287455,17033324121,84337063579,4051936927,43613263579,49000089311,1,501700610,14,9967444697,35940934616,31915312344,12207985881,3022583192,18986259865,15887259034,35211572639,13257389592,31325177369,19743614555,14981437083,29383640735,17770399711,2,239311808,269513538,15,16197423833,45139075803,6939353880,9483957273,21619508440,4293559513,24618096025,29574067610,12173952415,28175279641,14678980122,5237630491,63386535515,19657696927,14369011420,2,1153748288,298601346,17,10050196187,854291416,50379867099,1699792086,2765141272,2445665686,4268275096,1398629787,12858451480,25545795097,12468303386,16123024985,16309401178,33752192603,29356230239,23157249695,13740857311,3,44561344,143949379,17256642,18,35276427995,34911286235,2659435734,3325171094,4726007192,2162681243,10776880664,23361508889,10126202394,20073256475,5036664351,29926393433,24476530266,26988942939,40340739679,9013012122,22763976351,10595981279,1,163557635,19,75527029273,13378044447,5402792728,7064187865,30217794776,43335820505,35842827482,67887162591,809149846,7112676760,10393957785,27930060187,11711686169,35307882011,10443195934,28813723225,38119835291,12800759452,53714511579,1,29583552]
private theorem ok_0 : checkLeafNats true 21578 G_9 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,887998,707237,33506657,0,22,256001,5,35904,192011,128024,64025,64032,256002,7,35904,192011,128024,64025,128026,128031,64032,128003,7,3904,192011,128024,64025,64026,64031,64032,256004,7,35904,192011,128024,64027,64028,64031,128032,128005,6,3904,192011,128024,64027,64031,64032,48006,7,1984,32011,16024,8026,8028,24031,24032,256009,7,19776,448011,384024,192025,128026,128027,192032,236,2,88,91,186,1,90,234,3,88,89,90,128010,6,11968,64011,64024,64025,64026,64032,256076,6,11968,64011,128024,64025,128027,64032,128025,7,3904,192011,128024,64025,64026,64027,64032,128068,5,11968,64011,64024,64027,64031,128034,5,11968,64011,64024,64026,64031,96098,7,4416,48011,16023,64024,32025,48026,48031,198,1,95,48049,5,1984,32011,16024,8026,8028,128017,2,11968,64011,48050,6,1984,32011,16024,32026,8028,24031,96081,5,4416,48011,16023,16024,32025,256042,6,11968,64011,128024,64025,128026,64032,24,220014194688,157192839179,101729054743,130286878744,138319593497,37144330266,114654961691,402193715927,899239809752,226336035545,352362881754,831261270747,1031881274079,80255194585,247399978458,137708709402,457166698012,361221641820,84359800415,334586693276,52273944223,257792923356,338713118431,119940695840,0,38,10368,1,91,2,7359136920,5447295321,12544,1,90,2,14234486744,7543700000,9281,2,88,91,5,8435503575,452487128,10621244185,7349043035,4700352992,8706,1,92,3,3679622935,508346264,9043423135,9218,2,88,91,3,11210789643,1215522204,3572021407,10242,1,91,1,2104313495,9283,3,88,89,90,4,19711243864,6080584666,322139615,12034652512,12292,1,90,2,3019762972,11453754528,6144069,7,4416,48011,16023,64024,32025,48026,48027,3,182774551,51395097,1210300571,16391173,7,19776,448011,384024,192025,128026,128027,192032,1,118634969,8326,1,92,2,4904381912,1632754400,16385095,7,35904,192011,128024,64025,128026,128031,64032,7,1036331328,8895036491,78153047,5562111768,2949279322,7829961308,8750479263,8192264,4,11968,64011,64024,64025,4,247936087,2679078040,2242639900,15724831,16385097,7,35904,192011,128024,64027,64028,64031,128032,7,6819642432,33662007755,7774044248,1506743257,7835640026,2544128223,18586336,3076362,5,1984,32011,16024,8026,8028,2,6136302807,2465658848,3072139,5,1984,32011,16024,8026,8028,2,3614562135,11709466335,8194187,2,11968,64011,7,7279486912,20260252619,25494658008,9689664089,26759022618,12012319839,4652311648,8196364,5,11968,64011,64024,64026,64031,7,8426845184,49360352971,20935255704,19821651547,8495317276,23571084447,7921598304,8194189,7,3904,192011,128024,64025,64026,64027,64032,6,10198465984,52946217099,24728563416,16012322969,24164029850,9829282528,8196366,7,3904,192011,128024,64025,64026,64027,64032,5,56167776843,35881833816,22359633305,37611745370,12791451872,8192271,7,3904,192011,128024,64025,64026,64027,64032,1,13102415371,16385104,7,35904,192011,256024,64025,128026,128027,64032,5,7108951243,12533024920,4883096475,1012342876,5023126816,8192080,5,11968,64011,64024,64026,64027,3,5186420811,1633009883,308305248,16384145,6,11968,64011,128024,64025,128027,64032,6,3494305344,6587285451,5079833560,5936064025,9485583578,356890399,16386194,6,11968,64011,128024,64025,128027,64032,6,14046843584,7382435032,524272090,27453836636,13682971871,13544382944,16384083,6,11968,64011,128024,64025,128027,64032,5,8313255192,655141593,654847003,4469824223,5274788448,16388370,6,11968,64011,128024,64025,128026,64032,6,103444227275,90279338712,33143524635,70958056924,70834319071,68995737312,16384276,6,11968,64011,128024,64025,128026,64032,6,21201658112,89004125323,17445568024,15348107035,14039982748,14792195103,6144277,5,4416,48011,16023,16024,32025,5,603459968,40925834955,13439308440,14354044250,8409949919,16384085,5,11968,64011,64027,64028,64031,5,19109394443,4612782744,3002248923,773545244,3181886560,3072075,6,1984,32011,16024,32026,8028,24031,4,3115720203,2705456279,1861753880,4782929759,6144268,7,4416,48011,16023,64024,32025,48026,48031,3,6031962328,4985164313,7587247520,16384140,6,11968,64011,128024,64027,64028,64031,7,3824641024,30235749067,10497425368,13527036955,2032629340,18966160991,2574002528,8466,3,88,89,90,5,39885821451,80181809688,66357048025,123202447066,37852529056,9220,3,88,89,90,4,38455230923,2380111320,10839359385,4795430106,8266,1,92,3,4963345559,2003276888,330526880,3072528,5,1984,32011,16024,8026,8028,4,3247580160,12734223002,3460795356,4162715231,8194064,7,3904,192011,128024,64025,64026,64027,64032,3,224254144,472745946,3331342112,13,8427392239641291,1517571779576543,3236897485489623,6384770027263448,8491258917971417,1755832365053402,4588977289483801,1698161742349851,3664610738882079,3883342328587865,5828537236239962,561695302116955,2001278231173152,0,13,303288582168,472990490656,2208739721931,411948451288,675547661787,231666505180,642920240667,110906263130,470662207067,117104625244,188630853215,151281993435,24343062300,0,16,162805604376,26633453593,285815185440,2836430144203,46633231065,941511402968,898684392922,275638195676,1408016000480,189475984921,744333743642,790277170778,68174210719,775435020063,1261878802399,106043959264,0,19,29899608089,83354087456,1334626923211,201451131608,1275279196892,1860033258207,151546471895,231225079256,848439207386,488374515226,60076258906,265156453979,460440000092,519444346528,272415987423,167479809820,639593494303,569165912031,139885266912,0,14,73052512281,261464895520,2576212812491,715178242783,758934595034,97917568479,14986855904,325443081755,34757899804,234007447071,216506148443,383500461660,586015401567,676010497695,0,13,524954341408,2069810418379,140117684959,748027139552,386228803099,883543868956,34103563866,30505686619,110517298907,686417241884,1153617409823,538481772320,1073902274527,0,16,14619054104,47028662297,592837612249,270922072800,87847830999,297882318298,59996849627,88656377308,85715568095,258668074522,212416407068,884272059935,625787864666,682613540512,337768752927,913067423711,0,19,13845958679,72728354840,61918277663,303283405528,968417792735,123647709920,295684150751,140976223769,292502844954,570042623515,383912986143,58345010777,701573305947,351694505626,326378424027,182580868892,157971613471,356013860831,6042277920,0,16,373151653912,72076320793,358228672544,155354084043,109312189912,814124725723,295132845532,299891508703,23262123488,300496037403,334895523419,188231186080,113386387163,247898593055,250632079136,450251995103,0,17,54808240153,32298827808,154769265367,5780755162,263341675994,74875455003,823204546076,470638454303,170255623712,173196432988,79326574234,260734379739,435068933852,18126083808,755063256863,652333045727,87847831584,0,18,100330999831,266082103320,26224689183,25445134368,1029478511319,30725071576,457644634844,1957149164255,35433285083,693115708954,519235327519,445358241370,629426656922,100872517280,128548476635,102678660892,1024482654175,80255195168,0,15,394777059352,21212897305,23798353951,426246197280,11349071319,492762559962,214071244251,173044065817,757070620188,712580839002,548497839839,450436474652,647848724255,1504384689952,1322297276383,0,12,131632612043,122566051292,339365287448,118919366171,86043649564,570713318943,211943450144,35650754137,218558707290,523930961695,430075353055,52197079072,0,18,58586419231,779244389067,168727679704,787441169116,2395347899103,12807353816,135678567897,445535405530,102770767386,154411034139,190823659039,239205156443,239729296988,69357934234,577710196447,254778025759,84237367072,1147131697119,0,21,180593651737,30581149728,418670908107,317175026395,254237418204,905813238495,12543505881,293181162970,7377700319,620736849433,411093759514,205704631835,238565115420,285440710176,51843782233,807290013275,667419485791,430578443930,1053325780639,430075352795,51620648736,0,24,33569759255,240257568792,1013444633,41367695391,650764292823,967113999066,318081184476,1215988376287,1052802774554,274142836251,117930833436,312551683616,204077790810,10257487452,151147099744,975774127770,48741856927,519043786459,13023155935,131100042976,140965762844,277466138399,647010498527,231402293280,0]
private theorem ok_1 : checkLeafNats true 21578 G_11 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,0,1,112506260192618097998955,20,96001,6,10752,8013,8020,24024,24025,24029,1536002,7,202816,192020,128022,64024,128025,192026,576031,66435,7,3149,15060,7126,14232,19033,11933,21343,64004,3,6976,32022,32028,133,1,93,134,3,90,93,95,768009,7,42944,192013,256022,512024,256025,192026,192027,234,3,88,89,90,192076,5,6976,32022,64024,32025,96027,153625,7,3008,38413,25622,51224,25625,38426,38427,640068,6,58304,64016,128024,64027,64028,192031,1280034,6,110912,192020,320024,192026,128028,448031,512098,7,21824,64020,128023,192024,128025,64026,192031,198,1,95,576049,7,14016,64013,64020,96024,144028,48029,48032,128017,2,11968,64011,640081,5,27712,64013,128025,64031,192032,192042,5,6976,32022,64024,32025,96026,96010,5,6976,32022,16024,32025,48026,128012,6,6976,32022,32024,32026,64027,32029,26,5206409229,1454493716,7656796182,18539380760,900165657,7603834906,10962214943,81021719243,85371405014,64350704345,10955141855,20602458968,29223424858,39064245084,6032307216,22023476635,12200994329,20851865116,10968847901,1517884960,39455540893,24274847391,49047271199,25636534111,2540992352,509679583,1,89441728,38,10368,1,91,6,222280077,763342870,1217269208,338250585,389806106,125403227,12544,1,90,4,524849355,10658061,122815062,54490713,9281,2,88,91,6,695027414,972014616,213273817,264433818,482463451,757374303,8706,1,92,6,3339217099,471773015,795888472,2020524762,250760028,1811437791,9218,2,88,91,7,148910656,3116210891,1219764119,354202968,981670298,565405789,1042546975,10242,1,91,5,96388992,1405599309,1835546967,240203612,2711156127,9283,3,88,89,90,4,169853581,206882262,357766106,60214107,12292,1,90,7,83294848,2880291851,2035730008,2986217818,1220379996,175672349,2193213919,81920069,7,59712,64013,512024,256025,576026,576027,384032,5,540408278,107248664,6683162,185858971,41280799,49159173,7,42944,192013,256022,512024,256025,192026,192027,2,87191000,286043354,8326,1,92,5,215107031,22371608,290828698,224255004,87279519,4097095,3,6976,32022,32028,1,659255896,36864136,7,14016,64013,64020,96024,144028,48029,48032,1,691914905,81924361,6,110912,192020,320024,192026,128028,448031,2,404725846,739166047,9832586,7,3008,38413,25622,51224,25625,38426,38427,7,11298240,637525323,177197517,283511696,484782038,53918680,90139293,9834763,7,3008,38413,25622,51224,25625,38426,38427,7,162615488,439945357,720525272,196649050,59381019,17247645,95912416,9830668,7,3008,38413,25622,51224,25625,38426,38427,2,188308312,2997081,19661901,7,41408,38413,25622,204824,25625,115226,115227,2,110355546,398966175,81920077,6,115136,192013,512024,576026,448027,128028,3,356222040,263598811,75086303,12288142,5,6976,32022,64024,32025,96027,6,93189888,253926411,107206040,806575130,106846813,1157254559,12290191,5,6976,32022,64024,32025,96027,5,343009805,1870111256,611413082,1424674971,833053916,12292367,5,6976,32022,64024,32025,96026,6,610848333,415779606,1318362328,1469782169,1340206874,344269855,12288272,5,6976,32022,64024,32025,96026,6,1230512267,1686336024,1800245978,616405212,171898717,1431538911,40960273,5,27712,64013,128025,64031,192032,7,215358976,230306381,976280664,29904089,563363547,262436316,33138911,40960081,5,27712,64013,128027,192028,192031,6,10829056,1833580939,1003128790,1106882202,660478621,1260867807,20480072,5,10304,64020,64026,96028,96031,7,268503296,2981333963,125916749,1004233878,1550890776,771095706,471966431,32768265,7,21824,64020,128023,192024,128025,64026,192031,7,27252096,493465165,120621140,153293014,982212376,536378970,528658460,81920137,6,58304,64016,448024,64027,384028,192031,7,181413312,1012748429,460091158,1879775064,168867289,1448249818,2527234207,8463,3,88,89,90,7,106003968,108215504,343619734,945732952,160723481,387172955,978247327,9220,3,88,89,90,7,166083520,2054928088,178459481,1704087130,361232603,1463150364,1082184159,8274,1,92,4,421837271,1037904920,864704667,7392928,36864525,7,14016,64013,64020,96024,144028,48029,48032,5,46046806,575322648,1023685722,263598811,971036895,9832461,7,3008,38413,25622,51224,25625,38426,38427,7,112060992,171763213,443554388,55575576,1408803354,473183324,734078109,8709,1,96,7,254788928,251800141,271260247,670879192,274927641,671845339,178692765,8339,1,96,5,544005899,90993037,744766232,385282265,278351899,8466,1,96,4,543467480,68819417,83578459,23594720,8708,3,90,95,96,6,1625786379,194051095,238639896,457788634,365059996,901363743,8275,3,90,95,96,4,390398423,300091352,528619097,66979098,3,128900742055448,113650095322651,35286545016539,0,13,36924802457,26029278619,86699410968,38582715929,51419051546,103759668763,83856528927,63461680730,10698557019,45265565338,3224217243,13717087963,18560349919,0,10,13968254360,48078726682,33009604123,69296616991,8410347097,10602010202,16259958426,44211050143,71453427419,57378850527,0,19,292212760,29086426,31048005014,1138173337,19077199384,29995009561,4485858842,42651067935,3540379168,48740406873,24444294746,35881535071,30366791322,45526107807,29049509536,19551704795,11430856412,10823468767,28731848671,1,25743104,15,8284394203,16338002777,345371482,8092509593,10367178138,3570005464,66109048344,114832201241,125581911578,5753837145,86697014874,69124027995,46619084442,44620855008,20894762975,0,15,117007193,44117362072,2580182425,32766285211,18997560856,38967092761,112926631451,9552188959,79845181019,46709257882,17583720092,27671475871,72264156891,12461848287,26568562655,0,15,9038582489,1197290328,8699466585,8363029910,22422807962,22433277339,11237545497,38508643867,16161912351,13764556377,9321207450,34697885339,33566123679,12911183579,39631009759,0,12,135516271323,29065925464,18505950041,31014012310,23467570584,3201861018,10382661145,39357302298,46951781919,6744434265,23449659034,81542579867,1,111526272,9,66972578523,11147629401,2338674073,19883845145,13837391389,11994437210,24307086939,2346239642,17462065119,0,11,1163530970,26691331480,2530485657,33634375066,34629658011,39923562010,31280252443,1795659359,52851189403,7769831135,24836786143,0,15,99258004185,14803952472,26687407128,15972775318,9219335579,37549323800,21700113945,17589405212,36725151263,17627514457,3760330331,24331323039,61353596635,17652717279,329029599,0,13,3097662299,45179905498,127228122648,119519921689,253784663578,72679573019,96654005791,6843786841,101684803163,104443676314,78066005659,134354626207,25199216607,0,16,13341520602,10996249430,15996925336,2530485657,50460161434,5459010971,18904815128,12628788761,7361107482,37474682395,121767790111,5389178458,5589157467,25118848607,61362587359,106310944735,0,18,406807384,18423989083,8489714712,42694145051,10486723991,6976779672,4870170009,36441638298,263046560,98678277659,23092012633,21841401434,11550975579,11004982879,14381057690,58395592347,22357235359,23500920799,0,19,4658926294,12209427286,2793510296,4252534169,5073372570,13207954968,71917737498,68339263003,17092228637,43337729567,36549166682,111183452,11263805023,23840761498,7064712859,3930052255,51108411099,20722308831,19431069664,0,19,57036042966,749355737,6822663001,2770981722,39756682648,26209813914,22861133211,2338674080,6541723160,21978191385,57605809690,47646090779,28539573850,481056347,27046192794,70657906331,58644985563,62820775647,36592482271,0]
private theorem ok_2 : checkLeafNats true 21578 G_12 L_2 = true := by decide +kernel
private def L_3 : List Nat := [100000,0,0,0,1,29920096558364676342828,22,384001,5,49856,192011,64022,128024,64025,256002,6,30912,64008,64015,64022,64025,64026,192003,6,1856,96011,96015,64022,32024,64025,64004,3,6976,32022,32028,3973,7,200,1803,915,2198,920,1116,222,220,1,91,249,1,94,128056,5,11968,64011,64024,64026,64027,186,1,90,192042,5,6976,32022,64024,32025,96026,192076,5,6976,32022,64024,32025,96027,234,3,88,89,90,38514,7,192,12808,12815,12825,12826,6428,6430,244,1,92,48049,5,1984,32011,16024,8026,8028,38425,6,1984,12811,12822,6426,6427,12830,102498,6,5568,64015,12824,38425,12828,12830,128034,2,11968,64015,128068,2,11968,64019,256100,4,11968,64019,64024,64028,76889,7,1984,12811,12822,19225,6426,6427,32030,384012,7,21824,64011,192022,128024,64026,192027,64028,20,1300631574,1158098974,1229726219,369852954,634262219,436241113,3830072278,2162586586,264991707,975463643,1033237913,1621218714,1030755740,748504606,1001293402,83678811,3519153822,604391134,2575587102,1629562782,1,1055744,39,10368,1,91,5,148763158,89789912,107588890,201903387,63969310,12544,1,90,7,8117312,131560463,66880598,87333913,70949658,54834267,32412126,8449,1,94,6,19643840,172491734,125244888,48284441,65771930,88171035,8706,1,92,7,70872256,65602198,90296600,59944665,123799770,39455195,109830174,9218,2,88,91,7,9371008,25382159,186437462,38053912,94548697,119233818,31163678,10242,1,91,5,231928392,18797835,35481046,48888985,61776346,8196354,5,11968,64011,64024,64026,64027,2,58895382,61922142,8323,1,94,6,83387211,12016591,19592153,51992154,67860380,82119518,4917379,7,1984,12811,12822,19225,6426,6427,32030,1,22071454,2458116,7,192,12808,12815,12825,12826,6428,6430,6,5335680,65783624,116980043,131433939,7660502,69601497,9220,3,88,89,90,7,22500480,125909512,24064847,59665683,9582233,41920411,171423006,12292,1,90,7,31473344,273817992,223070934,60159640,36202649,57425883,248186014,24578181,5,49856,192011,64022,128024,64025,6,30121099,166053839,63850006,77139865,40025818,32391902,4096134,3,6976,32022,32028,3,27789782,25986202,6552987,16384262,6,30912,64008,64015,64022,64025,64026,2,34293064,2680604,12292359,6,1856,96011,96015,64022,32024,64025,1,77494870,8192133,3,11968,64011,64024,5,265094664,18127179,260967958,35137881,217533406,8192264,4,11968,64011,64024,64025,2,6559816,6907289,8196361,2,11968,64011,4,121279823,18872659,4959640,1955102,8194186,2,11968,64011,2,80590489,26029790,8192267,2,11968,64011,6,9187275,45793871,141701590,11019866,45714844,50218590,4097099,3,6976,32022,32028,4,7335894,10387035,6637276,14898590,3277065,5,3392,12808,12811,12825,12830,6,7566208,253247563,18597199,188888664,233385627,29457436,3072138,5,1984,32011,16024,8026,8028,7,4428160,148214934,50695960,129939738,66556827,253103452,3653150,4096268,3,6976,32022,32030,3,17770515,204313,23442846,24576076,7,21824,64011,192022,128024,64026,192027,64028,7,10950976,106498838,49331224,44490714,32317275,8939932,50611742,4096141,3,6976,32022,32030,5,244957327,21050259,24846038,288601115,75163870,12288142,5,6976,32022,64024,32025,96027,7,11670464,304883656,23818187,135124879,235960086,75754521,240685598,6144077,5,6976,32022,16024,32025,48026,7,5003840,49985430,45657112,48472218,10770651,82783324,52065054,6553871,6,5568,64015,12824,38425,12828,12830,6,7959872,17107915,29594710,29981850,13452507,32200924,8196367,2,11968,64015,6,49624648,36159247,25838230,32526360,18066652,6833054,16384143,4,11968,64019,64024,64028,6,52476502,73905368,42391898,193471579,72680412,1229022,8194191,2,11968,64019,2,2230163,1455644,2457872,6,1984,12811,12822,6426,6427,12830,5,59338895,26213273,113542746,33908251,82998558,2461969,6,1984,12811,12822,6426,6427,12830,5,221468552,84021067,178859030,68664729,72293150,2459794,6,1984,12811,12822,6426,6427,12830,2,215613640,99709918,2457747,6,1984,12811,12822,6426,6427,12830,4,147504904,8052115,302630102,147280158,8192276,2,11968,64015,4,26075930,49679003,41485532,119969502,2457685,7,192,12808,12815,12825,12826,6428,6430,7,16396416,33633931,58748559,46364374,9846488,38717721,50438750,8,128780288022,35902459934,7828487385630,22217344430806,27938414130582,61420259456414,10384950310494,9606037403550,0,16,1264239318,3470430937,17834263515,5055153363,2081805531,1127875990,2000422297,4186776986,7353030043,2637313566,4049524318,2239665818,3499923102,7808587483,11647706846,1213835166,1,18646528,10,11091108382,4012090319,3854042070,8457884886,2860852446,2937071004,4893607326,389175006,93251358,4539537310,0,18,3020624414,1162998486,434467550,13104288723,5998986198,16290776,11598988252,1278170323,7373219035,6320612760,8818484634,5814449564,5262960158,605320859,3906942620,2823866014,1128048347,9452226334,1,17901952,15,6910009864,9044328990,1583707087,1639166937,463746010,3448759518,6047307160,3551102362,1944810908,660530714,1943078430,7307658910,1634068187,3562854108,3753715614,0,17,1119092758,973402649,4969566746,9912501199,11442963411,699069401,1278428371,3292521691,12704929176,15369168282,10650916251,1692427676,578635291,8594597406,9051154078,6027282142,4554970910,0,9,4753441483,521680083,1269945750,9575736731,644507290,1213286043,1373140699,6680016606,4665063326,0,15,6204805643,5488771606,469852697,2794922699,3148190422,291853022,1351795667,3893245334,664589721,2286679579,547350110,7194457755,997934750,7243396828,2008971166,1,33772288,12,1123935183,866014163,5420749782,2113844185,4680258771,1633977558,219354331,1775420638,2244629912,5801416092,2730149406,2787653278,0,15,830182091,2477351887,12644651987,4048057306,1006154718,7138530521,9373484250,2191308182,2508113304,7370917273,2664834458,2624193947,4386678302,4971046494,7357806366,0,16,360419358,10332979738,4871779030,2931639006,5089051606,7958508505,283456474,852575198,5836699030,1673987481,4278257050,2260592030,899921502,2493982366,3856520923,408614686,0,13,1188663830,5457912346,1794982427,5542335439,996795347,1164469206,1980474334,1293546714,1804567958,216835480,3792283166,9909642910,2926171934,1,20407616,15,1783591446,4970037787,13760025118,2748506827,11098117071,14849397718,4311086041,1235272670,319067347,9010402713,2568156762,401430110,863934106,5566518942,8034437022,0,13,1905316377,449065499,1278427851,8285537231,11176469462,4222616537,7082558430,7672472985,2162054554,489883036,1623357022,2150631070,279537438,0,21,539148313,2689516043,1841324570,4221428254,1091642070,9781121753,4799771354,11560121295,10026419158,24307700697,10401969114,5717517278,7832397209,4464903578,809330076,4160759385,3472459354,7008740958,10591135390,4147050203,2736703390,0,18,100987417,284090906,471130827,1999086297,2806387418,947749843,7654560729,7580947865,508200346,632784283,704153118,4368717404,3391096414,2339530398,3448714971,5631878878,3155920670,3027675038,0]
private theorem ok_3 : checkLeafNats true 21578 G_8 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,0,0,20,128001,6,17856,128011,64019,64022,64024,64029,16002,4,2368,8008,8022,8029,5123,7,192,2568,5131,2579,5142,2584,5149,64004,3,6976,32022,32028,64006,5,448,32008,64022,32028,32029,16009,7,1472,24011,8019,16022,16024,8027,16029,250,1,93,32058,6,448,32011,48022,16024,32028,48029,236,2,88,91,32106,6,1472,16011,16019,16022,16024,32029,64089,7,1856,128011,64019,64022,64024,32027,96029,128113,5,3904,128011,64019,64024,64029,64114,3,2496,32008,32029,128012,7,7872,64011,128022,64024,64027,64028,64029,32025,6,1472,32011,16022,16024,16027,16029,128068,2,11968,64019,12898,7,1088,6408,6411,6419,6422,6424,12829,220,1,91,64084,3,2496,32008,32027,128034,7,12864,64008,64011,128022,64024,64028,128029,21,3816693771,2245349398,20190761480,58540933643,62365651475,146313822742,73532871192,62155235869,113595601611,65375994582,62293676763,153251246812,120139666141,178685134038,13086749912,133225899228,30870496477,172449961500,133738620445,20406507292,165732099869,0,36,8448,1,93,7,149836864,4485935816,5852507979,422927315,3927541078,4665497883,5824730077,10368,1,91,6,3376447563,70741587,2521843478,125425112,8389019,2038948125,2052352,6,448,32011,48022,16024,32028,48029,2,854625752,2069213,9281,2,88,91,4,1018614678,64493912,1330447388,954530205,8706,1,92,7,691588160,9007580363,3714381651,4384687190,7670151704,2389147483,4403290269,9218,2,88,91,5,180198784,1198609480,9350958422,938811420,2105154909,10242,1,91,7,182431360,1221649544,155326603,1805750675,3110459862,1657661912,3859279004,8199170,7,7872,64011,128022,64024,64027,64028,64029,2,194691160,676436509,8259,1,93,7,11955712,1312411720,326471371,5134074198,6941869464,834091292,2664961181,4098179,7,1856,128011,64019,64022,64024,32027,96029,2,590894411,2222261085,8192516,5,3904,128011,64019,64024,64029,7,1032559104,5387796683,1945248723,4774989334,4150496920,4390495707,3810267421,4097028,7,1856,128011,64019,64022,96024,32027,96029,1,874287510,4098052,7,1856,128011,64019,64022,64024,32027,96029,5,2989296534,2797712344,3349407771,3436769820,1438039325,1031172,7,1472,24011,8019,16022,16024,8027,16029,3,1262649675,151990038,1713983064,8325,1,92,6,4932575179,848085334,5108681176,5000960411,215181404,4155928541,8192262,6,17856,128011,64019,64022,64024,64029,7,49341568,701477832,212812235,713794259,964721942,322118552,2232011612,8196359,6,17856,128011,64019,64022,64024,64029,6,7325050571,1578068883,3885233174,4421614040,2785848347,6090982429,1025096,4,2368,8008,8022,8029,7,84795072,1413203464,1490538699,945547603,909073750,801989784,986343452,1638663,6,3136,51211,38419,25622,25624,38429,4,1656920715,878105875,951031704,974553181,4097097,3,6976,32022,32028,1,239507211,4103173,5,448,32008,64022,32028,32029,1,360934365,4098186,3,6976,32022,32028,4,2443089419,3057196054,60009436,2082642909,4096267,3,6976,32022,32029,1,313855510,8192076,7,7872,64011,128022,64024,64027,64028,64029,3,1246575496,487339094,20212316,8192139,7,7872,64011,128022,64024,64027,64028,64029,6,171694016,2408324363,1493995283,3833990680,2303492507,3507732637,4096077,3,2496,32008,32029,7,214624960,9681176203,2947414803,3027931798,6438397016,3806078683,7761805917,819470,7,1088,6408,6411,6419,6422,6424,12829,1,9831254,2050191,6,1472,32011,16022,16024,16027,16029,7,139008512,3017042507,1338667542,998358552,2137916827,287223452,2378486493,2048272,6,1472,32011,16022,16024,16027,16029,5,796677064,1152650635,2251758422,1263132312,531310813,8196366,7,12864,64008,64011,128022,64024,64028,128029,6,1139527240,431745163,363107414,129227288,609459164,160239581,8194190,2,11968,64019,7,32404096,3751340168,905991891,5839241302,680680920,4134125212,3231191709,8194193,6,17856,128011,64019,64022,64024,64029,6,7353468235,1851834515,3940746710,6121781464,2868211355,5753700509,8192082,6,7872,64011,128022,64024,64028,128029,7,177812288,1592648072,2459981067,742606419,2787899926,3158279964,2109186333,8192081,7,12864,64008,64011,128022,64024,64028,128029,6,16174400,937867336,1260103059,2898877974,214548188,1769167965,2052371,6,1472,32011,16022,16024,16027,16029,3,345664139,1862747158,806364637,8193103,6,7872,64011,128022,64024,64028,128029,7,4587648,2085384840,717576267,1956216022,82311835,72406876,602070941,11,6644756643851,587431698456,2062737597321942,1746221319865048,2818870646322582,3377258031883672,1884402727986588,2985196928480669,372143502943768,11559034037787,35446931363677,0,13,2091298827,15109095453,13339677192,243557864139,432580039382,125797991131,177078932189,30236476630,26078238108,87641855389,22564435483,164119213596,17617905437,0,15,146817606155,236659802646,199586955800,151779570205,9779774163,85478789846,870665241304,25565786845,100242539734,581885650136,52092728541,165031462294,443718391192,435357541912,898830919197,0,17,15894368779,499553145366,20556669464,404468015644,325516100125,67585516243,145105532120,626263365014,431598699928,545975690652,442373125533,28681741848,373502653980,404381316637,9530480412,152178308893,142806701917,0,12,45331632648,16844829206,540016063179,228220043990,312906113752,226696614619,453289870045,13086750235,35923318300,219181860381,21760161564,113647851357,0,19,5639532566,16384688648,224989729291,52536853011,298464502294,408694043160,164180431389,152126632651,203043033814,372233892572,141469270749,104344757468,274002081176,110861854108,146528110107,288532624924,290779551261,320515733277,51276449629,0,17,1028472843,66629632520,140008714955,58139919062,121593647832,253195055835,30799098588,304348198294,271464912283,659360585116,156590577176,196566337051,259031172636,107393205789,96017041117,439906539292,195251382045,0,17,516767801878,349309743644,265718944285,274976441035,252047254232,428478681819,91143652060,31207867101,87449982171,71026459868,135805146648,340870100507,218954622492,74587096605,190546704091,8398915356,153596299037,0,18,6086270998,143142535702,996709135051,299410379475,928484061910,783702172376,185943954139,856381764317,63555216600,691920602520,722592204187,370700940701,181582542360,45095597595,475244254749,42978957020,184114194141,142266496861,0,12,5247389720,25361149981,37707682315,380285485590,163374764571,186383053515,55584703896,498085344667,88602990300,62715295453,115493553948,172087150365,0,18,33578823691,190546702856,324872172043,1366047609366,243733447192,620198547996,768856687133,565181223627,961145164499,57015620310,139121111768,349245616861,310210581715,241946109144,368089056477,351304533403,96038876701,152888952604,0,10,324608676363,101164110358,113191666200,82028282397,34952925915,16147191190,34110969240,62996522520,155651024412,276250793501,0,13,3553431576,160556880406,252307038744,84275003932,168908280349,75540140747,361068683992,161371374300,76516373910,444086273560,448753530395,346813027869,148638115677,0,16,724922379,167156027912,538114576907,642831299094,239155487256,178924872220,365439676957,28863062739,244127494875,50241283283,4321141981,165296993688,203144136220,230129440285,98736723740,130860037917,0,24,3152924683,67906273302,9057230872,52454473757,219210904086,176807088668,646907347659,203483189971,151749141206,582512583384,319991083739,397643195101,9442051283,41948374230,106459636952,75939861723,85799539933,165473162776,148174710299,258294101533,76711007963,27383306012,70408410909,61742204765,0,21,17670238230,18066014236,39840710685,424727187979,315157299734,194322629144,90445021723,50168463900,249878024733,51553510104,38216848091,111539995357,20231754963,21361599702,118399845784,52699981336,140210050588,316148438557,30311413468,118346282780,61742204765,0]
private theorem ok_4 : checkLeafNats true 21578 G_6 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,950203,4,77145058705035824813282,35093966179215183877316,95441787740196799814769,37781318778166687253617,18,384001,5,49856,192011,64022,128024,64025,256002,6,30912,64008,64015,64022,64025,64026,64003,3,2496,32008,32028,128004,3,11968,64007,64019,139,1,92,128034,2,11968,64015,128068,2,11968,64019,96098,5,4416,48015,16023,16024,32025,256100,5,5696,64007,128019,64023,64024,236,2,88,91,64050,3,2496,32008,32026,220,1,91,48025,6,1984,32011,16024,8026,24027,16028,192076,5,6976,32022,64024,32025,96027,96081,5,4416,48011,16023,16024,32025,128017,2,11968,64011,192042,5,6976,32022,64024,32025,96026,256049,5,5696,64007,128011,64023,64024,25,1523212288,18187771911,7651733512,940113931,16407535639,17068683288,15200722972,22880829899,6158328281,10421957128,100797542923,38809567766,89283920408,40841286169,88632898075,19049665227,66278961882,62411670236,833385427,16006186394,9296709079,19631887833,3192509976,41600337434,29969794780,3,164917888,2425985,120461250,34,10368,1,91,2,992899731,288438556,12544,1,90,7,118480576,19779847,193190731,457743375,96887192,457968922,93296476,9281,2,88,91,3,988344584,341616779,164672924,6144258,7,5312,16011,48023,32024,16026,48027,32028,7,10700096,825210507,3689430,298415128,401327450,709816219,168867804,9218,2,88,91,7,436338880,234841480,2491380819,305493910,951849304,2770332250,749050396,10242,1,91,5,86832704,1165923271,1920642760,572376919,413525210,9283,3,88,89,90,1,1915159,1638660,2,2752,12823,3,230279563,13392599,22381340,1642756,3,2752,12807,12823,1,56286344,8199172,3,11968,64007,64019,2,357008587,207405274,3076357,6,1984,32011,16024,8026,24027,16028,7,249568000,565455687,4364948939,253674703,72101015,1601973208,504263516,3074182,6,1984,32011,16024,8026,24027,16028,7,192347328,142935048,1260821267,485727127,480100120,1021971290,108334107,3072263,6,1984,32011,16024,8026,24027,16028,1,268863834,3072136,6,1984,32011,16024,8026,24027,16028,2,685856859,765256348,16385097,6,30912,64008,64015,64022,64025,64026,4,166378643,230580632,567397403,346323164,6144266,7,4416,48011,16023,64024,32025,48027,48028,1,88877784,24578187,5,49856,192011,64022,128024,64025,2,91916568,386567068,8196364,2,11968,64015,5,1591538323,130774998,675478168,1328778586,897764251,8194188,2,11968,64019,7,274138624,516441224,2335295179,1869193487,56671447,542734936,303778140,6144268,5,4416,48015,16023,16024,32025,7,12246080,6730183,204254920,271268555,278451599,316601752,273786460,8193101,2,11968,64015,1,400939219,12288270,5,6976,32022,64024,32025,96026,6,1039173451,5785686,260394776,153784986,169555547,35589468,12292367,5,6976,32022,64024,32025,96026,7,245358720,725273287,159736584,344920331,839354072,275785050,655007580,12289094,5,6976,32022,64024,32025,96026,6,204032512,71008199,6925832,1544922319,818195927,422549656,16384141,5,5696,64007,128011,64023,64024,7,535417280,20838216,2913845003,3739975119,88139288,11853273,644731292,4096080,3,2496,32008,32027,7,303334848,969703240,2000545355,783040083,288268886,515876376,214960473,12288074,5,6976,32022,64024,32025,96027,6,875891271,255684427,523131095,2247215256,365364058,2907621339,12289093,5,6976,32022,64024,32025,96027,5,205619723,448047127,149375449,254557338,202658332,4096077,3,2496,32008,32026,7,161940736,1091434632,414921803,487397654,528856984,552220377,119400604,12288145,5,6976,32022,64024,32025,96027,3,118343384,583030555,572830108,12290191,5,6976,32022,64024,32025,96027,6,114141191,1019059528,132876751,786792147,869757272,752519323,8193104,2,11968,64019,1,1089173208,6144272,5,4416,48011,16023,16024,32025,4,427700815,392500563,108572762,51678172,8196368,2,11968,64011,2,756591695,91409048,4,98864099356,37664795009500,140943819752860,506267928712732,0,13,14789817052,41783464922,1077454042,36588369306,13703292316,23715042779,51332068889,62083515931,27897390683,64509327004,160699119323,246233552604,43547707164,3,67268160,455283457,143095683,12,19052904924,37426901532,37340152539,43287991256,19251340251,331138520,80504283,11226265112,64930280986,31176197786,16213808795,9919522460,3,515315008,21924225,60523586,16,33756168668,32585937611,30820197084,12130120664,1170687451,13299406361,45311055386,89372059163,6673430044,45674669659,28134086298,47317366427,74629252764,114220783323,73430742748,20936066844,3,429268928,99647233,16445827,12,440648216,48711197656,107829613784,27411965338,21597521308,4514203099,38498772506,32646338076,13257393819,81773827740,71005837020,22983608092,3,234569920,265295105,338029122,15,1719889948,28602503644,18513134283,76857721816,79339410394,83928462299,33963570140,14512162010,309474714,10496447964,23447967256,52365956634,14121313819,19247023771,7486498524,1,541795776,16,5680189916,3831869976,99375145675,77802545882,34203472604,21726614488,3112969626,24921863580,5226890715,37361497625,30376011290,69425358363,3385452060,35336746650,114732730075,87914895068,3,172555328,323003713,378298434,15,42884874972,6491223002,18310374616,54903829723,17647908060,1602389400,10939917722,29822735772,9504798232,213419460123,47209285148,20271797851,34452919962,311668147931,202162091740,3,505760576,48963587,145629250,12,54632428056,1946432028,46216372954,62674604764,35383272858,21613389212,5801649624,42218579419,8607675928,32889890332,9931372187,154153699036,2,416360192,119649921,16,1781788,4572873242,1656005148,123308585675,56282555098,54013252316,67130754010,4519794074,29751735708,4044154331,4017784344,34618226201,21394703898,46917187099,98398279387,99668190940,3,250537088,260526977,233295618,14,27368927708,10001748508,115123290843,109790864092,19060323290,9561560280,19085112730,29167580635,38702720536,20277315097,164623066651,32871061148,127225075419,7739606748,4,408028480,115952065,105060355,86714882,16,14020731356,116281033243,52751868444,34124206810,13194969820,70069941208,7776941019,1077921178,2673735068,3213858264,5893015064,43086038554,6259082843,28912064154,27064297116,29946394332,2,533973888,9737025,12,29729862108,98637672984,48196366876,72030884571,183947154392,279660131291,9361229275,44190320153,30686828058,36199343643,28804285980,27193038492,2,461250113,699155714,17,83384361496,37912482332,11129291480,86023410394,60687311580,32580551899,15743186330,31176807836,25563690521,30803535386,32144737819,23994779164,60325004891,2353399450,32086345372,21054338779,30809143004,3,347211008,186256449,86719234,19,2452807707,1861238812,36219044316,4737880600,1890071068,68541268696,126793990875,45887541980,30261310682,13780895130,9157920216,34304718299,6018020828,72125384218,67913332251,89441965723,36452087452,90266592987,113461438172,3,504223232,18141505,519942595,20,913494040,68423708,6899540444,20949217999,3913822938,144143700700,105426977743,91726951388,30446261464,22348973466,18900129180,18683647448,27360204251,36404008472,110763771419,42184721948,1621059226,28468299419,8600483547,923690780,2,459514688,76495425]
private theorem ok_5 : checkLeafNats true 21578 G_4 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,978659,986116,6396430,0,21,80001,7,10752,8013,8016,16024,8025,24027,8028,256003,5,11968,64011,64025,128027,64028,16004,6,1984,16011,16019,8024,8026,8028,64009,7,4544,19213,6416,51224,25625,19226,25628,640010,7,59712,64013,192024,256025,256026,64027,256028,51212,7,3648,12811,12816,12819,25624,25626,25628,128017,2,11968,64011,256018,7,19776,192011,256019,64025,256026,128027,64028,64020,6,3904,96011,96019,32024,64026,32028,192024,7,24384,6413,44816,38424,19225,134426,19228,76825,7,1728,17933,10256,30744,15385,30746,15388,128034,4,11968,64019,64026,64027,128068,2,11968,64019,96098,7,4416,48019,16023,16024,32025,48026,48027,128076,7,3136,32016,32019,64024,32025,64026,32028,1280042,7,59712,64013,512024,256025,576026,64027,256028,163,1,91,128084,4,3904,64011,128019,64026,768081,6,31296,64013,64016,192023,192025,192027,128049,5,3904,128011,64019,64024,64026,234,3,88,89,90,22,57148928000,43998068749,37415878672,146323460120,124652081177,140228452378,25152528412,17641734861,142604931800,216157733593,177249362650,37839737687,21355086874,150104425499,76698440920,109661332698,99399112152,194713638427,88660289052,24028161627,92598015643,49486419676,0,40,12544,1,90,4,400956631,3651828696,1368319385,213396380,8192257,6,4032,32016,32023,64024,32025,96026,2,733527,49620378,9282,3,88,89,90,5,1276360589,4551053912,2302569881,6697415962,2416292444,8194179,4,3904,64011,128019,64026,4,1433506327,707557912,448694297,2049550236,8196355,5,3904,64011,128019,128026,64027,2,2533913495,3105924444,8196356,5,3904,128011,64019,64024,64026,3,1427672203,744844823,735550300,6145093,7,4416,48019,16023,16024,32025,48026,48027,1,35175447,8454,3,88,89,90,3,2521251098,243356571,2766397020,8194182,7,3136,32016,32019,64024,32025,64026,32028,6,3656349824,18889572947,1959823255,2740445529,12528457178,8298741147,81924358,7,59712,64013,512024,256025,576026,64027,256028,6,3180366528,3663719120,10304539667,2995609112,9242428634,3857712028,4919559,7,1728,17933,10256,69144,15385,30746,15388,3,1121179416,562719769,597880924,8264,3,88,89,90,3,403029465,1174323226,109446172,12553,1,91,3,3541357463,328112283,4158029148,8192138,5,3904,64011,128019,64024,64026,6,8233472,112959371,56984976,19646035,75937368,379198107,4919563,7,1728,17933,10256,30744,15385,30746,15388,5,7650374413,1536690776,6592107354,3727656347,1688281180,4917388,7,1728,17933,10256,30744,15385,30746,15388,6,3112088000,5595859403,8390052503,2960645786,11194895515,8222270812,4915469,7,1728,17933,10256,30744,15385,30746,15388,3,1674729611,762702093,64888409,8192142,5,3904,128011,64019,64024,64026,5,13858320,506323,19887512,47912409,4860700,8193102,4,11968,64019,64026,64027,4,1794771275,1254284568,1606362971,3292654364,49152271,6,31296,64013,64016,192023,192025,192027,4,2707664267,6273685395,2122656475,222378332,8192078,5,3904,64011,128019,128026,64027,5,305190295,242161624,47126426,1017047771,160880540,8194190,2,11968,64011,6,3636317568,2662602187,1301010637,354153946,3303887387,716892444,8196362,4,11968,64019,64026,64027,5,62203264,3208799704,1902871001,2578308058,2387490971,8193103,2,11968,64019,5,7985870027,6941193299,523025816,320782619,2587069852,8194186,2,11968,64019,7,3583688512,849232269,2202108887,1723139736,3158314329,4408124570,3816585115,6144266,7,4416,48019,16023,16024,32025,48026,48027,6,562355405,1854301144,1609589081,2040062426,833838747,593529436,8192079,4,3904,64011,128019,64026,4,3438204939,69548627,976885783,969255132,8192528,4,3904,64011,128019,64026,4,51860435,1242270551,184571353,1043746908,12292368,7,24384,6413,44816,38424,19225,134426,19228,2,1135325976,142650972,8193040,7,3136,32016,32019,64024,32025,64026,32028,3,355512663,295418648,22408793,81920081,7,59712,64013,512024,256025,576026,64027,256028,3,3273769176,148308697,283716700,81921100,7,59712,64013,512024,256025,576026,64027,256028,3,2572823255,3990136792,8971510300,81920274,7,59712,64013,512024,256025,576026,64027,256028,5,3534701760,1590935819,1902115024,1871496659,297935451,8192147,7,3136,32016,32019,64024,32025,64026,32028,4,31104471,1975833,173918746,101481115,12288272,6,15168,48016,16023,64024,80025,144026,3,759681432,1149397017,307911836,8193099,7,3136,32016,32019,64024,32025,64026,32028,4,11232245015,10287076376,5966732505,14093392540,8268,1,90,5,44182800,122692115,1875266391,212236570,1549444508,1025108,6,1984,16011,16019,8024,8026,8028,5,821938835,3951704407,1849162712,842429915,4856126620,4096084,6,3904,96011,96019,32024,64026,32028,4,114966359,240660248,15472666,191428316,8192276,2,11968,64011,4,1835282432,1124759379,134036952,170587482,21,93600665927703,573994360893468,3411494720758475,554763335021275,495652415136602,359825607214103,1576100948280535,136442335937755,788611863786967,562203277350360,2560372818118105,440078850385432,1046274996418073,2434722060002842,505782676538969,232309259236954,71531531880027,1486293240223324,1895830477665946,228101414840027,115105524483868,0,12,2027204631,92750512152,42636017689,66101542940,34310722253,294277530331,4066157591,46661837851,34406257879,21799564827,8874591833,31223674522,0,16,2330320919,86733025304,35593158681,26587992092,184950780619,353767772891,54754534108,26326574299,27664279002,218188846618,2976552476,13762315865,301143742042,125798659738,37863790299,14394521308,0,16,1155932183,1208713240,53200655056,42530685651,48958972633,32813769435,26417161049,16867976216,6934922459,424531419,41536554520,71183255066,35657721372,37718447770,25860490908,74574616283,0,17,92202606616,42228588569,63730774044,40943784653,234614489819,2531672920,25499788123,6862562328,3007587353,39151846427,32242177239,560580055,2054546968,20913120795,2101491228,8360957529,29494994586,0,9,21605691420,186050372313,79843746651,19461325848,88763217111,6641075672,29339420121,33437169241,100332603099,0,19,96757650135,64605311707,126068282189,31974769496,32614265689,92815700826,19628360728,8764965913,178560468183,33137288411,1054574041,53908444635,24526743004,107516556824,92396901913,399357744666,19319314009,229180364378,302163801754,0,17,267161542679,279998791707,240511512604,452941226699,435045839571,324027933403,131413099228,32782410780,8322528472,3055056091,10340926935,111273433,29788505562,3270841881,3780011609,119132337754,33086572251,0,22,21607342103,96712835096,45331382297,415555611,75961049116,4881347275,254500246235,29337236188,33941472090,20414935899,5274108764,12810187800,4976378905,36454368283,16666981591,360555991,9202689497,7587821019,13473682968,44076733977,48319776345,316118682,0,12,9663016983,42753220632,42115797017,27281715228,169520956122,70718985037,11471545372,2328929751,44612580954,38876018267,6481786460,6536365787,0,14,61983571991,17162522651,29872681689,9934021465,9857008476,1731220508,2579138007,6663865880,1771030044,1693623897,926639707,4272760412,9337517723,17374934747,0,10,118530437144,51430391833,48191382219,225180566235,47738831706,6228083547,3188848152,225533797978,20534019675,5027018332,0,20,5213233176,2933362713,926154779,10287796955,128459805517,43723285336,38683759449,116766073690,308831259,96778470615,27428173272,9895974361,37489333723,14048830940,14238262808,6982809113,343706625562,203796633178,275821905562,70637876892,0,14,17092227800,179835351769,33884103388,2100224845,7875933016,17641485146,78652432,12741936347,10772403672,11427141084,8017036826,6533576281,14437226138,7068727003,0,20,28984889355,279163686935,111530008,280784302107,252166156316,453601637067,287198720723,323237610203,132874834652,19743261523,31404753948,10300720599,30029743578,160826904,5051663897,4630218329,120863606362,698725980,14838875802,17885841115,0,18,3763531795,41572352023,37375803416,42414841881,9493475354,13847085083,227424490200,450143421146,117373371100,4306473811,48043660121,8032306200,6336046105,15772640472,230654653658,8298755291,10896225754,13438354968,0]
private theorem ok_6 : checkLeafNats true 21578 G_13 L_6 = true := by decide +kernel
private def L_7 : List Nat := [100000,0,100000,37373,0,19,192001,6,27968,64011,32024,32025,32027,32029,64003,6,2496,32008,32025,32026,32027,32029,25604,5,3392,12808,12819,12826,12829,128009,6,11968,64011,64024,64025,64026,64029,128012,4,11968,64019,64026,64029,128017,2,11968,64011,128034,4,11968,64019,64026,64027,128068,2,11968,64019,64098,5,2496,32008,32024,32025,32026,96076,7,4416,48019,16023,16024,32025,48026,48029,256042,7,11968,64019,64024,64025,192026,64027,64029,96025,7,4416,48011,16023,16024,32025,48026,48029,163,1,91,128084,4,3904,64011,128019,64026,96081,5,4416,48011,16023,16024,32025,256049,7,10688,64008,128011,64023,64024,64026,64029,234,3,88,89,90,128010,6,11968,64019,64025,128026,64027,64029,186,1,90,25,20365312,5525651464,3468488723,575361049,3667980314,2709983259,1874952221,2232443400,13825458707,1893757465,27251135002,8567091739,2583265821,2441982667,2671530711,1411687129,5530972891,5893653723,1413481946,2454283739,235140637,1496446554,3577325213,2180081373,235140957,0,31,12544,1,90,5,1011392,25634888,46264139,80139034,67011995,614657,6,576,6423,1624,3225,4826,4829,3,9157017,19473050,6683035,9282,3,88,89,90,2,111257,25271581,4100355,3,2496,32008,32026,1,38119197,4097092,5,2496,32008,32024,32025,32026,2,12543001,12838554,8453,3,88,89,90,7,19255040,57947859,49861272,38232217,164845914,24520283,71450269,6146181,7,4416,48019,16023,16024,32025,48026,48029,7,4124224,126944459,54018007,24254744,59102297,131814106,94967581,16388357,7,11968,64019,64024,64025,192026,64027,64029,5,74086024,440523411,312467290,189240411,84713245,6148358,7,4416,48011,16023,16024,32025,48026,48029,5,163958216,14176793,55423514,34778331,118804829,6146183,7,4416,48011,16023,16024,32025,48026,48029,7,47762752,238476872,61184267,21519385,50786778,121779995,5084061,6144264,7,4416,48011,16023,16024,32025,48026,48029,3,91187802,18533595,40029,8193097,4,11968,64019,64026,64027,3,47240008,72734363,58605213,6144266,5,4416,48011,16023,16024,32025,6,32311168,39244680,251067339,211822675,3674073,167413594,4096073,3,2496,32008,32026,5,39113152,226208392,6825559,26629913,48248219,8194185,2,11968,64011,4,233296851,92613978,128399771,43121885,8196363,4,11968,64019,64026,64027,6,11209984,162424072,134875851,38975123,37353559,22633369,8194187,2,11968,64019,7,6592128,26596616,265360339,20469464,19954841,246093786,149097243,4096267,5,2496,32008,32024,32025,32026,4,21925128,2340555,20697689,1000477,8192074,4,3904,64011,128019,64026,6,19447040,309753864,103384531,32079705,70107227,172842269,8192524,4,3904,64011,128019,64026,5,8504320,211921864,24268363,62430489,61963549,6145036,7,4416,48019,16023,16024,32025,48026,48029,6,31640832,37169875,40220952,45045913,140724762,90739739,16384077,7,11968,64019,64024,64025,192026,64027,64029,4,276961288,662359,43980825,49030043,16385095,7,11968,64019,64024,64025,192026,64027,64029,6,302979667,72322584,73571737,289824666,134069083,48209501,16384270,7,11968,64019,64024,64025,192026,64027,64029,6,8151816,83523723,39208599,32947417,49016155,81099293,6144143,7,4416,48019,16023,16024,32025,48026,48029,3,14091354,15124699,15738973,6145094,7,4416,48019,16023,16024,32025,48026,48029,6,19348672,233046984,175896331,411481747,180054490,60655581,8263,1,90,6,6531584,120449608,56842635,27320216,88936218,31681437,8192080,6,8896,64008,64011,128019,128026,64029,3,9935257,81939162,20507803,16385105,7,10688,64008,128019,64023,64024,64026,64029,2,11306394,18638301,12292370,6,27968,64011,32024,32025,32027,32029,2,68896787,67632797,8192082,2,11968,64019,3,249672083,209139034,227662235,16,3076114427933,93634785661465,2990326473243,161225559466525,24369905190105,19653005579803,40960000001625,130667388978778,74378432775771,136837018785373,99903309948570,144581091780251,192240380692125,15101172868827,82670439646941,107281596102493,0,15,61349913,272863258,879071769,2143330845,1205850841,805171930,4836991709,4649584091,645322267,1649808925,2016699995,2451015261,1702749851,2435569373,1464252253,0,10,449794073,3024364040,452194841,20509143578,32044941851,784279003,586049049,1876473370,1445725725,1561855707,0,17,2160132122,1066053661,39381508616,5605913113,13214720538,9970262557,1981567691,919069399,1864004313,225235674,6451438301,3066619355,3900327451,1128822301,858588765,6254655131,455829149,0,17,194088985,562815002,180011037,768692765,1498874585,1869656794,3919307485,5399954907,704456218,1135040090,2414777947,1408009821,1969882778,3214096027,1395693275,4788254429,1007294301,0,9,704720921,1283674138,744644637,26956841498,35827319323,279278109,3346466458,3989849757,171657053,0,17,32239641,4644991496,9289986571,1162076697,18087158298,6647890635,293024473,116937949,376448474,467330523,80520669,586049049,376448538,3176343067,193599005,38979165,357197661,0,14,31916061,20582867464,869052953,19077624346,91619867,8223695389,2985407194,11078849245,2322998810,8608306715,1179055706,3385382491,341497501,925398747,0,11,808382489,440205832,1860821529,5012415002,4371391709,2051446298,1795098139,420697629,2312648282,556873373,235140957,0,14,4419609,51572763,433553945,23557935642,6378349083,2560541,2002895563,200360665,5199057627,1074091226,1901393371,235140637,142325403,237700957,0,15,20071485960,2025177625,3768513050,3971056155,3077177885,3534738123,3440215258,403310042,288314843,176690713,2340259355,58451485,176690777,602117723,58451805,0,14,632139802,432144413,6666994184,37380633,13182661147,1333674713,2513425115,2516509405,644511194,1424397850,623183387,3529344541,2083620445,2083620701,0,20,101101593,116408346,38600731,278557,4644991496,9289986571,869052953,18204090906,119497243,6647890635,2560733,364590555,3073603099,235140637,200361562,1101305435,116938394,1365771931,427714267,237700957,0,23,414584857,958591002,1701154845,8702796296,18426761747,2928108057,20344250906,14910911003,5422744093,2166031063,1196491481,744800986,2678944477,42493399,265225693,42493465,162764314,2324391451,768341533,173909594,7132354203,3447613147,195217117,0,15,226488346,405278749,20582867464,869052953,19077624346,91619867,8223695389,2261799642,9885999837,2322998810,8608306715,1179055706,3385382491,341497501,925398747,0,20,305946649,781426714,100757531,5026255368,17994064403,13562610202,17701421595,3278184989,1920914131,633914073,5160960730,8829215451,152376029,3352003802,1911268571,868701658,1502615003,235140637,1195816605,235140957,0]
private theorem ok_7 : checkLeafNats true 21578 G_15 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,0,0,19,384001,5,49856,192011,64022,128024,64025,512003,7,12864,64008,64011,128022,128025,64026,192027,128004,3,11968,64007,64019,32012,6,1472,16007,32019,16022,16026,16030,128017,2,11968,64011,153,3,135,89,94,128034,4,11968,64019,64026,64027,128068,2,11968,64019,64098,5,2496,32008,32024,32025,32026,32076,5,1472,32019,16022,16026,16030,192042,5,6976,32022,64024,32025,96026,163,1,91,128084,4,3904,64011,128019,64026,51281,5,3392,12808,12811,12825,12830,64049,4,2496,32007,32008,32030,234,3,88,89,90,96010,5,6976,32022,16024,32025,48026,186,1,90,64009,3,6976,32022,32030,24,9285513216,2058457095,12077690888,13966635027,4784091158,16962428952,12039901210,8277262814,38807814667,239661187603,118327996950,251525358106,179201188382,68396004043,12846449369,14726554330,90772415195,6909744344,88203338971,10609333654,9085642266,1857611355,15961679582,19082233758,0,36,12544,1,90,5,105276743,741931016,714009419,405859353,297657690,8192257,4,11968,64019,64026,64030,6,133169408,147155591,251865547,257414099,266787800,668068058,9282,3,88,89,90,3,17655574,52894362,21858459,4097091,5,2496,32008,32024,32025,32026,2,312720022,459707806,8452,3,88,89,90,7,168261824,125265299,773184854,636988696,124370073,911907930,543457694,2050180,5,1472,32019,16022,16026,16030,5,107980992,190373640,444760715,532730707,154957721,12292356,5,6976,32022,64024,32025,96026,3,620601671,90999384,370389531,16384133,7,8896,64007,64008,192019,64024,64026,64030,5,160021440,1441082515,698529432,280373785,78530075,12550,3,135,89,94,4,611803851,1705696342,765718298,1947486750,10375,3,135,89,94,7,769683584,1580769479,3911697608,268652363,1738611994,621404251,1493792926,8456,3,135,89,94,1,68816475,4096137,4,2496,32007,32008,32030,6,409526144,1915996232,513918040,49987353,1933279898,458898843,8193097,4,11968,64019,64026,64027,4,1167334422,979384794,652391579,740910622,3277066,5,3392,12808,12811,12825,12830,6,391134336,413943367,1416036296,462244939,2842472339,1271904986,4096073,3,2496,32008,32026,6,408839808,1447013832,1976753227,3518379795,727021785,797449690,8194185,2,11968,64011,6,4723960723,2002214742,272789913,1065230746,1897715995,1521351198,8196357,4,11968,64019,64026,64027,2,524001419,1155412122,8194181,2,11968,64019,6,378379904,1030725127,748410056,303751321,1038021018,1764121563,4096261,5,2496,32008,32024,32025,32026,7,84452288,1001260552,1673437523,197397144,223931993,519146458,263466974,8192074,4,3904,64011,128019,64026,6,64318208,830318023,2044166024,196770003,572786582,1129151064,8192523,4,3904,64011,128019,64026,4,1838329363,14944406,329289176,8873307,2049035,5,1472,32019,16022,16026,16030,6,2512926091,8925856979,1245524118,494687961,1599793946,2094554526,12288076,5,6976,32022,64024,32025,96026,5,247300480,97664327,1343246216,1523642387,942550490,12289095,5,6976,32022,64024,32025,96026,6,479701696,497709078,1786272856,642889689,414438874,651457563,12288269,5,6976,32022,64024,32025,96026,2,1170925643,185121434,2048142,5,1472,32019,16022,16026,16030,3,33288790,671700314,220868318,2049094,5,1472,32019,16022,16026,16030,7,554076480,585517831,3602717139,797729558,291078616,1046076122,670803806,8263,1,90,6,623166664,431393163,676652630,2207193624,3306135130,289754587,8192079,5,3904,64007,64011,128019,64026,3,567634518,1351803994,970489499,4096131,3,2496,32008,32030,6,1405248,413943367,709674187,572618006,200903323,771197022,4096272,3,2496,32008,32030,3,621642315,550198746,152978334,16385104,7,8896,64007,64008,192019,64024,64026,64030,1,294941018,24580369,5,49856,192011,64022,128024,64025,1,43142355,8192081,2,11968,64019,4,2824539731,627985304,417725082,171738910,753938,7,7816,2067,1944,3929,7898,91,2014,2,343928666,56595998,753731,7,7816,2067,1944,3929,7898,91,2014,3,224256199,112698518,189687192,13,33912274974,163162059583962,67870279074270,47775189611222,532885101499606,1249490736518366,467481685714326,3263910516120,1267453755725210,1639498280703390,666459323401882,1962811882514078,1001061970503582,0,11,87601178,48379101722,12771701278,20508238539,26086875866,29177484694,39790122394,49467455066,11491010142,48266254043,3383690974,0,11,788217878,14721118678,6594654686,78803939866,74961621534,39698150808,4681303450,9459336603,118289831450,86464128542,81757574810,0,13,801722841,75511874251,107234587354,193058464475,19169522910,14592218520,48596694425,19721127326,24868419097,33187116638,3071157914,25281865371,46701787038,0,20,2664853526,6293254170,9415282718,8943985174,26847482584,4885897947,61820155094,121519596766,37484901782,45861807512,9984677273,9254819226,1748297242,19726214686,59674453594,16945096286,85551560347,50861590235,51209807582,13297592222,0,18,8150278166,11846832158,75051598294,67618931162,71055430107,7392367070,29457998358,94814851610,89136968222,10112688856,51456762587,96585729238,57219298523,85264471262,66995123608,9916323230,106744571418,106603009566,0,16,73294770650,10695217627,91145884186,90754085579,103187620571,34742547166,108325508310,39089038742,24462804377,16884888986,25350522270,33763837466,6233167514,32848684699,65380832987,18355271582,0,14,30151987734,17228985050,19136099035,21765067486,71799129497,16650577306,54599984730,69119723102,5050656410,10159167131,18548659870,134989088475,33239987934,27012155294,0,15,38335111702,82867638810,18156401182,25839973078,54365151962,72478184158,21771867350,76203807966,21414303126,3727824280,45265253915,31849645658,62823786138,280464189083,184886642395,0,21,593309718,4911656986,110453195,12830134742,26492375515,8467042838,200316727834,158463873563,53768335902,52947296971,113385947862,119937983194,45123035867,144124818142,8584168854,21397947800,69117064730,42505344542,32639518362,8748795550,19943614171,0,17,46578303446,26492375513,7094895070,25664197146,114812019403,69820211926,59028447966,44954473688,1920906462,8423265686,11341710744,40084104602,11447248283,32390805018,64072463963,26015868570,7097853659,0,9,29414928918,101534990878,44687569622,20322219230,70749324699,37555852826,91993007771,92104939230,29691565982,0,16,11195752470,11095994394,6932541470,110453195,4654662106,47907041822,52947296971,100887610070,29135835866,105966211806,5265642902,34228082072,37970032154,42505344542,10204264094,16148658078,0,19,12880211990,7734362138,100328055318,116478743066,65542996510,19575284442,83070419678,8528434390,5089731992,35358074265,12423960089,36974663194,45625120283,24950421086,31034910362,45468554907,15673800411,5505652446,10035640222,0,22,4419969035,35380314131,21827010582,29871849498,35540705310,51105862105,38075318803,90433782294,136656724691,38222807768,48051909337,62533964510,60297315546,58740503961,49106417051,88085108314,4184708699,29048940126,7814055579,25607513758,71937636059,63696791262,0,17,17202036766,91645092299,337538077139,207070990806,13246185945,213872398810,172410503646,133722747414,82156782106,76976132811,18477630166,59657589467,104421663454,76986422488,45047686362,115963921630,37588604442,0]
private theorem ok_8 : checkLeafNats true 21578 G_17 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,53138,0,2,75889641694056639671544,72790998501413552546957,21,1920001,6,260928,64013,256016,192024,576027,192031,1024003,6,27712,64013,192025,384027,192030,128031,384017,3,32704,64008,64013,128025,6,3264,12813,25616,25624,51226,25631,802,6,64,152,154,155,157,158,384068,3,32704,64008,64021,1634,6,64,536,281,669,158,159,76876,6,1728,10256,17941,15384,30746,15391,1024042,7,43712,64021,256024,448026,32029,32030,224031,163,1,91,384084,6,192,64016,16021,144023,48026,144030,768081,5,32704,64008,64013,192025,192028,177,2,71,92,234,3,88,89,90,384012,7,10944,96007,64016,64021,96022,96024,192026,186,1,90,192009,6,14784,6413,44816,76824,57626,76831,134,1,94,178,2,71,93,139,1,95,25712,2,2752,12823,26,2527125523,169365528,3810185242,4882165791,2047922707,1536750104,13330301466,5664375323,11268895771,11087520981,17211241691,4645209310,3888379224,6753678746,4537079256,11441915355,1885619677,9321416219,16441910815,422737498,1425127007,15280158363,13237786270,52176733,1944270687,12453738399,1,167363008,40,12544,1,90,6,2317584,590872087,129068952,148530394,244639196,573688223,8192257,6,4032,32016,32023,64024,32025,96026,6,354457872,122169493,218829527,475727192,472735834,194639519,8450,3,88,89,90,7,24454144,59453781,475503959,755825496,440311386,620154909,370263199,4917378,6,1728,10256,17941,15384,30746,15391,6,208510272,2668757,308413591,250308120,144689629,205364062,65540354,7,43712,64021,256024,448026,32029,32030,224031,4,178496967,2929163,697894934,8744603,49152131,6,10688,192007,128008,128021,192023,192024,6,188987851,167506775,109768408,105225818,45927067,213329503,8196356,6,3264,12813,25616,25624,51226,25631,1,697326170,8194181,6,3264,12813,25616,25624,51226,25631,7,122720512,612836551,548326664,183842701,381139164,132536413,802860319,8192262,6,3264,12813,25616,25624,51226,25631,2,2310807,380173851,8327,2,71,92,7,36225408,135074503,1334792,222604365,37274960,510962583,309571102,50247,6,64,152,154,155,157,158,4,108230488,54495514,277116123,141046239,49152264,5,32704,64008,64013,192025,192028,6,66850496,283261191,112992328,288052944,36293397,350877020,8263,2,71,93,4,367811155,1726869,221471318,498479834,24578183,3,32704,64008,64013,7,94695680,141966613,277323032,98694810,466580509,329990878,145785503,24578179,3,32704,64008,64021,6,416377991,769579403,25303248,2082179027,579471000,1178801434,98563,6,64,536,281,669,158,159,7,116794944,119819464,75096653,226672400,92711901,314183262,34485407,24576072,6,192,64016,16021,144023,48026,144030,7,16520960,352956743,1138908360,141311896,318422938,476510,36590495,24576521,6,192,64016,16021,144023,48026,144030,2,29102672,60407391,4916233,6,1728,10256,17941,15384,30746,15391,4,138881493,254276568,579599002,354741983,65536074,7,43712,64021,256024,448026,32029,32030,224031,5,301982088,133546891,363794710,971264091,44932893,65537093,7,43712,64021,256024,448026,32029,32030,224031,7,6790912,244268552,251825933,1073265877,1408744858,215151004,241884767,65536267,7,43712,64021,256024,448026,32029,32030,224031,1,27399963,4915340,6,1728,10256,17941,15384,30746,15391,3,149307991,113557978,185841247,4916292,6,1728,10256,17941,15384,30746,15391,2,407170453,334274010,8261,1,90,6,20796928,992733255,448059720,660692954,671678428,522413279,24576077,7,192,192007,64016,16021,144023,48026,144030,2,27358539,14726298,8334,1,92,6,107489872,42786581,243642839,415732376,56987546,452171487,122884367,6,260928,64013,256016,192024,576027,192031,4,160562200,123897626,105413723,150380318,24576079,3,32704,64008,64021,5,239104403,50237080,50632217,442156122,174271455,8464,1,93,3,444271059,111134423,161473178,8270,1,93,7,91113024,140498376,35475093,312852123,120384604,206231837,417279199,8192081,6,4032,32016,32023,64024,32025,96026,7,127336384,190077959,70504525,139538326,140923035,196857373,162865247,8721,1,92,7,94568128,256690503,212311176,54005075,22624662,161653976,111815836,12295185,6,14784,6413,44816,76824,57626,76831,2,32990554,83983007,4915282,6,1728,10256,17941,15384,30746,15391,2,339200915,18198806,1638675,2,2752,12823,5,105993174,608003482,838478363,45774814,1503967,24583187,4,32704,192007,64008,64021,4,55251984,2179415,521415066,31217631,24578067,6,192,64016,16021,144023,48026,144030,5,138981760,603118864,725347416,358105181,353967711,49153043,6,10688,192007,128008,128021,192023,192024,6,1051738631,233246352,464663637,1085252759,605672860,1053688927,8468,1,95,1,2667423,3,13794625648152,189336647771674,92404371228314,0,13,5710238168,2862847002,5082887199,113331246291,14318474584,23210141018,19721069919,3529098648,3694286360,8032589342,33559848538,16056563359,15470843871,0,11,22645855443,71280882904,34807915737,34419410138,19063649754,29728368154,39672100379,7558440477,18162689567,28350563994,1801152157,2,181553344,332178689,13,949375455,23511044811,5637608155,319378456,18012705818,25204729055,6467286360,6522824026,2840937823,19861140895,6833948120,18232260127,27833837215,2,706414912,129942337,11,5150376666,1991349272,1049896159,8920319317,11037996376,7624480090,10970461599,17023673816,1905145375,3617810010,37402433183,1,197641024,14,20331844058,51691131418,2203173591,4812927704,8588153690,2700059871,12111721880,25099372059,14801356318,14648555039,37158295194,4229650076,15149926111,41544193951,1,197641024,10,5214454234,16706531807,68682420939,2572030680,61544596186,47738491611,16908764383,12149683672,1195415194,14556358302,2,387006144,82222913,12,7238218266,44166128331,23175910426,55421834463,14037833175,13360506330,3478824473,11992417820,16818292314,14012352154,65367705247,17503356895,1,140774976,13,6346486298,2511475419,27980039384,7644824799,2348561749,7129654616,30409909663,8758789592,1439766041,8633488922,6978561694,21064976031,14674364123,1,197641024,20,1093885976,3958739416,17070973402,48047592139,43765506778,16298947291,17752024088,6208353306,20288922655,6824183128,2994681183,24027665818,13313209759,4066436571,8667837976,29298202143,36081993372,22555047583,24927897307,1846945759,2,194489728,1329921,15,7251260440,20036002847,59369993427,6168257880,21810705754,5799843167,6792189336,1893795287,45293110747,7405016600,20052928026,32469009951,29199857306,16656393887,12706133983,1,872129,12,19759080474,40529904863,12486853976,46201009498,9287439832,15504336346,6441915928,18072208922,28923880991,94206477978,47974127263,9831344095,1,197641024,12,45260161739,8906568408,27960857306,7987204959,4478931992,14557103315,4166661528,13383706015,3809371672,16379450911,9319564958,40732944031,1,195330304,19,9613336,23052358170,1142735568,279515981,1344406359,174474264,20006855891,20889908440,28353811679,5407991194,15303763415,21254251992,6656423453,21333575199,5043570332,28402722463,20111005407,9207146399,12319143903,1,179991104,18,3091296792,1074184730,6918448339,138622166,37033764056,18060035295,4106106202,2392733078,24872748504,20160910810,4470707738,742217243,16619324959,18798196380,93924443807,8991774427,11914479327,7803361247,2,37604800,87075585,14,5053222943,16937845215,25733763610,5393408731,7233913690,1426723679,979158040,17843360799,8255968600,14915212760,6495204831,29138834975,3057116762,1928398493,2,123032320,118047105]
private theorem ok_9 : checkLeafNats true 21578 G_19 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,0,0,2,126375527554038083532048,87940961689322268329010,18,384001,7,49984,32013,32016,32022,64024,32025,96027,1024003,7,23616,64013,128022,256025,64026,448027,128030,384017,3,32704,64008,64013,576025,7,15936,32013,32016,96022,96025,96026,192032,768034,5,68288,128008,64012,192026,192027,384068,3,32704,64008,64021,512098,6,21824,64012,128023,128025,64026,192027,1152076,7,19008,64012,256021,192022,192025,192026,384032,192042,5,6976,32022,64024,32025,96026,163,1,91,3072084,7,68928,64013,256016,576025,384026,576030,1152031,768081,6,31296,64013,64016,192023,192025,192027,256012,6,9664,64021,64022,64026,64030,128032,96010,5,6976,32022,16024,32025,48026,186,1,90,96009,5,6976,32022,16024,32025,48032,134,1,94,514,5,64,153,154,155,158,27,16166912,5630017548,2295676951,4027957272,9261449241,5578743834,6917201952,11265176075,4248392216,29422969370,5758788301,889688848,7744733976,2029175577,5420639255,5208347673,8409707546,6637851675,9853514974,7294408152,9104803289,2013246939,6832670233,2924983834,6282667611,23349421792,2266593183,1,139135424,37,12544,1,90,6,219951816,179096203,895767002,134697179,120051678,390826847,49152257,7,31296,64012,64021,192023,192025,192026,384032,6,464829910,108364248,526009625,223971482,161004635,455640288,8450,3,88,89,90,7,139312000,677332108,42019024,16579222,82494617,237746778,168074016,73730178,7,19008,64012,256021,192022,192025,192026,384032,7,181687360,90027159,193958040,709019993,887690202,669980763,385333408,49152131,5,32704,64008,64021,192024,192031,7,121480704,193648780,360769621,148169047,59651993,45320346,198772638,36868356,7,15936,32013,32016,96022,96025,96026,192032,4,21433881,275679386,212251483,493243872,36866181,7,15936,32013,32016,96022,96025,96026,192032,7,181168832,164103179,512867159,596292057,50073434,57342619,467997534,36864262,7,15936,32013,32016,96022,96025,96026,192032,3,206914200,142228953,252575648,40960135,5,27712,64013,192027,192031,128032,5,5092563,348222424,91527961,667952671,185067104,49153095,5,68288,128008,64012,192026,192027,5,46760918,317149336,844955673,4690202,414575707,49152264,6,31296,64013,64016,192023,192025,192027,7,243445376,60210248,107698192,106625939,47980184,182535065,573641759,4096071,3,2496,32008,32026,7,248046976,298560907,112261648,8515990,298114650,601317534,612418848,24578183,3,32704,64008,64013,5,213284502,519282136,462557657,109363099,78157344,24578179,3,32704,64008,64021,4,148507475,50519254,891298522,207168155,32768259,6,21824,64012,128023,128025,64026,192027,6,107217664,131512008,680976587,137191065,259569822,124335839,196608072,7,68928,64013,256016,576025,384026,576030,1152031,5,689912851,19057942,35314648,587581978,511839519,196608521,7,68928,64013,256016,576025,384026,576030,1152031,4,191418646,290888857,351195419,567715360,73729033,7,19008,64012,256021,192022,192025,192026,384032,7,104731328,1404372043,919789782,1625087000,1259492761,887275034,73715163,12288074,5,6976,32022,64024,32025,96026,5,377664139,597753171,136402838,814415258,321773662,12289093,5,6976,32022,64024,32025,96026,6,288795541,1457977816,915733017,962691866,236119327,316300832,12288267,5,6976,32022,64024,32025,96026,4,753564747,136560025,438485851,81681568,73729092,7,19008,64012,256021,192022,192025,192026,384032,6,6924112,1103730707,665150677,56652758,1005004506,381994719,8261,1,90,7,86291840,133339211,263339670,455184985,330526170,856844763,111433312,8332,4,89,91,95,96,4,124788248,551252505,87104223,560758368,8461,4,89,91,95,96,1,51671008,24580366,7,49984,32013,32016,32022,64024,32025,96027,4,30113941,73608600,213703769,29699610,24576078,3,32704,64008,64021,3,218835094,619707096,235319450,8463,4,89,90,91,95,4,290949195,55284698,426110363,207764319,8268,4,89,90,91,95,5,374197207,145282008,190444441,189045339,157054367,49152080,7,31296,64012,64021,192023,192025,192026,384032,6,297185099,169670675,315330326,71859801,71422682,183877982,8720,4,89,91,95,96,7,176194176,227770764,484657744,82805655,79953882,147730975,374130720,8705,1,95,7,240018432,5521416,479413516,354652496,87331609,908441626,383883168,8269,1,95,5,332244627,3986709,453444824,370579354,214459424,8335,1,95,5,146064971,176187418,119053339,214425311,78735200,12561,1,96,1,378718042,8325,1,96,7,75977856,326702230,357663704,604391193,991563418,602477723,340161888,12304,1,96,6,336216277,340548182,311509336,196568666,110556639,181586208,1,269028809684634,0,9,83791340760,89507480793,23864595865,23052465562,24517076384,25898055194,79830873690,64221583003,45686839003,2,214905345,116800960,10,36046316256,4464202520,29107459488,4507444697,9337148953,64027117082,10031863323,27902715482,6486984288,35451553434,1,586119297,12,24568316630,16464446171,2891437082,13992064218,19330647446,27788768792,49832269337,32171705945,32743343706,28256613984,640399008,37417195552,2,198198913,141756544,13,53882316000,8369624409,576685464,20790470042,8172795291,6428161560,30052656665,29555627552,9108366937,61815416410,106704455323,42101081760,41468249819,0,16,6409274138,4006433568,20456857,3042682266,32721720731,2182997408,8879998488,11191023129,49648956954,1158346272,27297179226,12622317147,6404322912,30394803866,1161836187,26974152416,2,48624513,132592768,14,33192014560,14556497110,2487440790,22374380954,2072286681,1765856793,11202283034,7660062297,4263618138,34681456224,221873818,37258000032,16032069339,18814552096,1,160280641,11,7438467802,54865847008,1517655066,25835554010,13131502998,30628550042,10749105688,24868988505,67986667104,5496288927,53230467104,1,209189696,14,9537901082,10820264730,52955919576,31306073433,2702890399,23742871064,25383179801,28700591642,8324703833,45866497626,5366388320,64544655003,153917087,15841613856,1,98824193,9,8923169818,21794031001,17117951386,20207756704,3502712344,1952581210,999769691,6992721504,2463135392,1,182087936,15,5090284248,3081310937,9459270681,8665974106,7456335254,27534333336,60121212314,27350058522,4492007001,4352382554,366761567,35893479008,8992491162,26064676512,18805327904,2,310092097,23574976,13,5978731866,7714006424,2129192346,7976965531,29458916888,22352061977,85743957530,50680075866,15316362843,198317663,35338880672,2924242651,15265425440,1,46473153,13,19850171097,37379044064,20396602776,34614801818,1794581915,68928928,6604146200,11812435482,21271586394,24601376347,12384740960,4667033248,7880869600,1,223236352,19,4685861402,12232885018,635573654,6299698587,3237762462,9497077209,7891064344,23740048921,16533898778,38886290971,742671904,3570198105,19596371546,26138715739,3769026144,12635100827,15411615391,29734450912,42448054304,0,19,9012236310,10285617686,18318787098,13455442650,1050624790,2485961499,4670862683,12536415641,24103175578,1654560158,6883005855,3347531289,22448551450,22532904475,8307983961,35847816794,18708006491,30753359515,2194393120,0,21,4630437914,15674368715,902824662,35174142681,28913558240,8970797850,18871854106,43377272024,9108366742,4160083355,15353275807,23888000416,45440345626,4852569691,13087917663,13338080864,5931251358,22303635103,33208497824,10846389979,49797228256,0]
private theorem ok_10 : checkLeafNats true 21578 G_21 L_10 = true := by decide +kernel
private def L_11 : List Nat := [100000,0,0,0,0,20,48001,7,6528,8011,8016,8022,8024,16027,8033,640003,7,28096,128011,64016,192022,320027,128032,192033,128017,2,11968,64011,128025,7,4928,160011,32016,192022,96024,96031,192033,64034,5,6976,32022,32027,32031,32033,128068,2,11968,64019,128098,4,11968,64019,64027,64033,512076,7,20288,128016,64019,384022,192024,192031,384033,128042,6,7872,64011,128022,64024,64031,128033,163,1,91,640084,7,28096,128011,64016,192022,320031,128032,192033,768081,7,53184,64011,256016,448027,64031,64032,384033,32049,6,1472,32011,16022,16024,16031,16033,512106,7,22208,64016,128022,192024,64027,64032,384033,32012,7,1728,24011,8016,64022,24024,40031,48033,64010,3,6976,32022,32033,32058,6,448,32011,48022,16024,32031,48033,32009,7,2752,24011,8016,32022,24024,8031,32033,256006,7,3776,64011,256022,64027,192031,64032,128033,198,1,96,21,2333241344,3581034507,3388837904,2204631067,261828640,1217454113,2281988816,3981296339,4666102488,3267404513,3547300891,634721311,272622625,8066287003,328742304,1666459160,1337038363,708863519,922814175,8615802593,224176161,0,41,2052352,6,448,32011,48022,16024,32031,48033,5,5302864,90991126,28747288,1674655,112353953,2048257,7,2752,24011,8016,32022,24024,24031,48033,4,14755408,8795155,22710104,6782497,32768258,7,22208,64016,128022,192024,64027,64032,384033,5,34100928,9072784,27719379,31699807,17085921,32770178,7,20288,128016,64019,384022,192024,192031,384033,5,156002048,103617747,96864792,53008543,270361440,8196354,6,7872,64011,128022,64024,64031,128033,6,156796992,134614224,199878550,91264408,49028127,217417953,16384131,4,11968,64019,64024,64031,5,1966528,7082960,5062678,44710815,1861152,8196356,7,4928,160011,32016,192022,96024,96031,192033,5,518154059,284144598,170340888,120018015,318431649,8194181,7,4928,160011,32016,192022,96024,96031,192033,5,122835136,51372939,190596699,45200927,97836769,8192262,7,4928,160011,32016,192022,96024,96031,192033,6,435796811,359684310,180524312,3278875,178005471,359684321,2048135,6,1472,32011,16022,16024,16031,16033,5,872960,91701259,5010192,41639007,8022945,4097095,5,6976,32022,32027,32031,32033,4,26785366,22662040,4835035,27193055,49152264,7,53184,64011,256016,448027,64031,64032,384033,6,50581760,138466891,86467990,33605851,30534175,39718816,8192071,6,7872,64011,128022,64027,128031,128033,4,857856,8112603,5374367,20749473,8194183,2,11968,64011,5,155864256,134543499,125258587,29054687,39133025,4100355,5,6976,32022,32027,32031,32033,6,646672,71379286,68136920,51809951,15072480,99489889,8194179,2,11968,64019,6,155144256,134899211,143883035,27165535,43241120,35758753,8192259,4,11968,64019,64027,64033,2,21139547,2433888,40960072,7,28096,128011,64016,192022,320031,128032,192033,4,2861824,4729931,45472214,17365147,32769033,7,20288,128016,64019,384022,192024,192031,384033,5,17426259,26199256,2749599,107499616,15915681,8192074,6,7872,64011,128022,64024,64031,128033,4,27280656,10945816,2748191,1335137,8193093,6,7872,64011,128022,64024,64031,128033,4,39817280,14152656,75245656,31419553,8192267,6,7872,64011,128022,64024,64031,128033,2,12426072,3823521,32768140,7,20288,128016,64019,384022,192024,192031,384033,2,7368863,8721441,32769092,7,20288,128016,64019,384022,192024,192031,384033,5,272417875,154746134,47385560,88045983,179794017,2048069,6,448,32011,48022,16024,32031,48033,2,33798080,5935073,8192077,5,7872,64011,128022,128031,64033,5,29020491,28458774,17865243,27731487,24635361,8192142,7,3136,32011,32016,32024,64027,32031,64033,4,103892619,2247824,23815702,7550241,8192271,7,3136,32011,32016,32024,64027,32031,64033,4,161925643,3488214,8027803,5535457,8192080,2,11968,64019,5,756224,64463371,23842395,19269535,83512032,16384273,6,11968,64011,64027,64031,64032,128033,3,21054552,4822559,7542881,16384078,6,11968,64011,64027,64031,64032,128033,4,80144,1078102,13340440,10376097,2048082,7,2752,24011,8016,32022,24024,24031,48033,4,15691536,6827094,20137176,9786145,8192530,7,3136,32011,32016,32024,64027,32031,64033,5,87879947,420368,2650456,2887583,23003872,8705,1,95,3,8866880,11357712,127266400,8271,1,95,4,19779520,14200080,21384544,12964833,8337,1,95,4,4132288,9902736,33509216,9207841,1639507,7,3776,32011,6416,51222,32024,32031,51233,4,153760022,22643672,54789983,149823585,82003,7,128,2251,336,3222,1624,2271,3233,4,62006539,14584536,6422235,26777503,2048531,6,1472,32011,16022,16024,16031,16033,7,39839424,51678219,27055958,3148440,5249755,23295647,32598241,8194067,7,4928,160011,32016,192022,96024,96031,192033,5,24875968,2762264,781531,6684383,15974560,8193043,7,4928,160011,32016,192022,160024,96031,192033,2,21766672,3694561,18,67150443786262,25028433649688,25819802161183,66152387985441,79849013773003,54119174054619,30145354097686,15708586140703,28882232722465,74317779784915,7171925394840,4038656198047,15630937609632,6295815620001,5173887464987,19179359041056,16827140392671,11283790944224,0,13,1488248851,2826457112,1794973727,509698081,2012013259,2290131672,61449243,12295640275,241464728,350152091,532264475,378783264,98215903,0,14,954032150,138919967,569794593,3789058779,799806175,278156000,804807704,1124123675,539747734,518813215,237966881,462358239,135710432,1713072160,0,13,5487550475,97615896,443187227,1567658015,265949910,2411848408,563676192,757859867,2157012512,83935,5151795168,225351712,357029985,0,16,3884056595,21491734,2119970840,581812255,231940128,866852897,1918423771,124535519,1593680915,2411828435,1156371672,407057823,795145755,2241836576,4881348640,244705377,0,11,1207037963,218587152,18141208,3926119131,4939629279,238343190,2850571291,728196128,27821089,896087448,1362425888,0,17,8077459467,869072920,1246494751,25472086731,1752855248,3757507288,1542661147,768259295,957592800,1343681944,1604027808,1040987553,975939099,1034409503,525244383,1306195936,3002673184,0,18,430153750,6761467931,8178315295,383324192,6741807819,14870463195,14555173599,6175884000,57541648,1445414294,3946739232,1271440929,3037607643,3254273759,1635534815,6077138912,344963104,2916530273,0,14,4006293523,1356189718,2764005400,834383903,1983537185,910607051,2503959259,2141803233,370967585,12699215059,1777116385,469087640,2347054624,163706847,0,13,11212619787,2611486742,2123149336,1808474143,1915289633,9337397963,59946006,27669531,1235080225,2286273952,1192400417,1495091169,4795299873,0,19,3118747659,3111800851,769404952,449847327,1184235553,123437771,6634410704,11655844571,7216288479,832398048,4195783393,1623806998,277349403,1127437344,864728280,183146015,1529980635,1908659936,1974634209,0,17,2235953171,2579185686,972128280,188604447,2947899425,297239256,4272341728,409633816,1700398107,2483688856,28235167,244704673,1177159200,2050442785,1101207519,1385281504,1792329760,0,13,12605214731,419872795,1319796767,14504129227,3182367440,4020949718,304800792,1122436123,3667289312,599078296,777541153,1000769503,1884583968,0,14,4273991691,413007904,220885025,1898275544,1207636704,233464545,59565072,91673624,788886561,285693471,597251803,3567777504,803416033,219068449,0,19,4863238155,219668502,5725966363,7945150495,4776435744,7856222939,7962858207,6620803808,778925267,1747191190,57283992,88847903,2789242401,4642961115,2606290655,6649337568,680290272,1605601312,3786762337,0,14,3451994123,502829080,608235547,564973601,1843794646,3076584161,372286486,672511199,553747867,89097755,826533595,3151783649,965261281,1019455521,0]
private theorem ok_11 : checkLeafNats true 21578 G_23 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,0,0,20,384001,7,49984,32013,32016,32022,32025,160027,64034,768003,7,23616,64013,128022,128025,64026,320027,128032,320017,5,27712,64013,32027,32031,32032,153625,7,3008,38413,25622,25625,38426,12827,51234,1024068,7,90304,64016,64028,64031,320032,64033,192034,51298,7,2752,12823,12825,12826,25627,12832,12834,768076,7,22208,64016,128022,128025,128026,64032,320034,192042,6,6976,32022,32025,96026,64027,64034,163,1,91,1920084,6,68928,64013,256016,384026,576031,576032,640081,5,27712,64013,128025,192028,64032,320049,6,11712,64013,32026,128027,96031,64034,674,6,64,218,283,95,160,98,640012,6,32064,64016,320022,192026,128031,192034,96010,6,6976,32022,32025,48026,16027,16034,186,1,90,768009,7,42944,192013,256022,256025,192026,320027,512034,134,3,90,96,97,198,1,96,133,1,97,24,2054045709,16190930969,6010380314,14035189787,6551130146,17749119712,20382106337,2901783376,3734942550,6759957337,22842016602,5385233250,4789052442,9147717017,11897496986,4910732699,11064890786,6835623383,14237943385,33279411803,20589557346,30969079456,22217660123,1032398882,0,40,12544,1,90,6,113110806,768771226,984272539,565718239,448034400,655236130,7168257,7,5184,8013,8023,24025,48026,24028,48034,5,927326742,709509145,551809690,95164699,618626914,8450,4,89,90,91,98,7,198008768,771375834,849970011,16425116,67256799,974341280,1347300578,49154178,7,22208,64016,128022,128025,128026,64032,320034,7,262639872,249795031,601710937,541385114,56927195,549635104,205489570,12292354,6,6976,32022,32025,96026,64027,64034,6,7697152,238435728,761503257,533329242,83202716,111501919,98435,7,64,283,156,415,288,161,546,6,98737856,67075920,440008342,256908377,761028640,70931042,9832580,7,3008,38413,25622,25625,38426,12827,51234,7,115357824,940904077,357326169,604285018,522902171,485831388,930655458,9830661,7,3008,38413,25622,25625,38426,12827,51234,5,13241494,553293465,321172570,621876763,102277986,20480134,6,11712,64013,32026,128027,96031,64034,2,14905241,355684386,42054,6,64,218,283,95,160,98,3,903064473,1018606043,312643554,40960263,5,27712,64013,128025,192028,64032,6,251361088,169049357,155828176,109300060,44802655,273307297,40960070,6,27712,64013,320026,192027,192031,192032,7,224702848,497761549,151591312,38652764,238711391,331519521,162056930,20482182,5,27712,64013,32027,32031,32032,4,122090390,364092953,558048219,70138850,45315,6,64,218,283,95,160,98,3,61412045,344378518,569562202,65538179,7,90304,64016,64028,64031,320032,64033,192034,2,43927703,373281242,3277059,7,2752,12823,12825,12826,25627,12832,12834,7,111305536,649910219,329016795,686952604,99272735,451313312,267797537,122880071,6,68928,64013,256016,384026,576031,576032,5,247122646,317024666,117655519,700357728,49639074,49153032,7,22208,64016,128022,128025,128026,64032,320034,7,37133824,671302029,163559120,121840790,803844121,844521755,735872610,12288073,6,6976,32022,32025,96026,64027,64034,3,274873690,127590363,41562850,12289092,6,6976,32022,32025,96026,64027,64034,2,98312736,420589346,12288266,6,6976,32022,32025,96026,64027,64034,5,244369750,293434905,99530202,1031909339,594578208,49152139,7,22208,64016,128022,128025,128026,64032,320034,2,169091158,488305626,49153100,7,22208,64016,128022,128025,128026,64032,320034,3,380812633,915306715,735030178,8260,1,90,6,55510720,698489805,151210713,799171994,566900123,164807644,8333,1,92,2,184471319,153401177,8462,1,92,2,413217623,230614242,65536079,7,90304,64016,64028,64031,320032,64033,192034,2,152664473,365265250,98304272,7,5312,64013,640023,128025,448026,320027,512032,1,25276191,98304077,7,5312,64013,640023,128025,448026,320027,512032,2,230917527,80704345,7168081,7,5184,8013,8023,24025,48026,24028,48034,7,8851008,199357965,404159062,8285274,95415771,10594335,301246368,8721,1,92,7,142240576,124705549,231354576,306068444,368612063,32957921,513703202,8705,1,95,7,270900992,927218970,218299355,748311836,713055,58981216,606897442,8270,1,95,2,59570522,32543330,8336,1,95,6,818309771,82131094,805013082,360063003,618214495,1016047266,19661906,7,41408,38413,25622,25625,115226,89627,204834,2,455636186,139241627,81920082,6,115136,192013,576026,64027,128031,512034,3,10692313,1070319840,1077637474,20480530,6,11712,64013,32026,128027,96031,64034,5,76469526,535194330,1195277147,352734176,93847330,9832466,7,3008,38413,25622,25625,38426,12827,51234,7,215265856,189223501,596383706,371483611,489484703,626901281,43484706,9831442,7,3008,38413,25622,25625,38426,89627,128034,2,320551707,96973282,98304531,7,5312,64013,640023,128025,448026,320027,512032,4,173459479,193185754,561298203,874414560,11,233409663002,8642784420706,54994063590818,8928973489626,56637382481506,143000792020634,200964245755547,6199550617248,221236664702626,190108020958946,118446473250978,0,9,6002217817,3783811930,23005459867,23823087010,30767670875,24880539234,23577069218,15681366050,30140143778,0,15,37932705178,46367208866,2863302233,55433672282,14775727707,45309879906,39907952282,28301850267,24570758816,111963653794,25635817179,321144540,19655067362,120128641058,96627603618,0,19,277127194,6112105314,19963471254,21560489369,24200119770,30404716000,1216632290,17742149209,55008704090,51549165147,34919978592,60952659554,1720751770,26323265184,72146044578,9140881115,52645021410,7048603680,60960045218,0,19,33144858,1571168290,14850606490,1152497051,2579318176,2732205538,11925853785,25815742042,13982586459,19182982752,43265021538,28442818203,22161962656,2360243931,28118009568,24842831586,14517327904,34714773538,35398383778,0,12,15808152409,19641185114,33475457883,4163028374,10151667104,4622657113,36660315738,12656170587,58644432482,23652148890,72421086882,37025540258,0,14,20665492185,45165495003,11745256281,28028224346,1013638551,3737978458,832165474,16994539162,17549489819,5686892188,8958617307,5197960927,36715763744,27185625122,0,15,10511065826,6084301657,1269318491,48675939734,44410545561,12171363738,56464860571,5466203616,30813910617,466634330,63296816731,17609082466,12720318107,34203838171,34307307298,0,14,11204732313,21879154074,9305228699,13450016162,23130584665,21913704026,65253037666,16524605082,42883647131,33003398816,847714015,69009389280,37797938914,58930300960,0,16,30521193186,1726743385,48758223706,13983724379,5612443030,29565367705,16649557402,18655622555,1315452505,6055949978,12123240091,33983268514,33397540578,19382442016,24231225378,24283183202,0,16,3173864162,40506332566,65052054938,25572668834,28855653851,13071369824,93725607578,65855420059,155801130656,3922445985,80534795938,35547084507,3706054367,9847555808,22672414690,18857617440,0,15,18085623190,9299940761,32212448666,1115784603,15942583714,50237343322,6442694235,46963869282,37868316315,51949713058,63519741659,41105147616,43540580066,19045005344,20216621218,0,13,22637475225,18996762010,12078015899,15689205154,13906105946,7939983002,20710377122,21045282523,9217201890,15059990498,73477265440,97846777890,34005735586,0,20,1764036642,2390135638,28163400546,30110643609,12434064794,10843985307,15210571353,56676222554,38646011483,3133658720,18558850658,6513526426,25388873371,20182935200,45290784418,42531940059,36251301600,50217785058,9845708832,46561622178,0,18,3854499867,10057798486,22101275488,5227918742,2860770713,570111386,8048735650,2229769691,20055164505,47239870042,67108079195,18286466656,40847148642,1906255514,58906105499,64634648283,57159145184,36092266210,0,19,8495874074,1398886434,34640528089,4692300507,32192111451,4733240162,5078975903,3194725850,3024496217,8901359196,25892521626,36493813403,3282724511,67132597920,48871560866,37209052891,15114921692,31128200930,34782398498,0]
private theorem ok_12 : checkLeafNats true 21578 G_25 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,0,4,98406066213031320271917,75373306927888864429196,106378973106353720800464,60239639973041666546736,21,1536001,7,193088,192013,64022,512024,256025,192033,192034,192003,5,6976,32022,64024,32025,96034,512017,6,43712,64013,32028,32031,32033,64034,1152025,7,15808,192013,384014,128022,256024,128025,384026,512068,6,43712,64021,32028,32031,64032,32033,51298,7,2752,12823,25624,12825,12826,12832,12834,1152076,7,15808,384014,192021,128022,256024,128025,384026,192042,5,6976,32022,64024,32025,96026,163,2,88,98,1280084,6,46912,192016,256026,384031,320032,64034,240081,6,10752,8013,8016,48025,72028,24034,320049,6,11712,64013,128024,32026,96031,64034,674,6,64,280,218,95,160,226,76812,7,1984,25614,12821,12822,12824,51226,25633,96010,5,6976,32022,16024,32025,48026,186,1,90,1152009,7,57664,192013,384014,320022,640024,320025,384026,134,3,90,96,97,198,1,96,133,1,97,147,1,98,24,15827320843,6526054422,9857880088,14788743193,6594068512,2118221858,14912144095,2111173465,14138762145,1463255970,3632743448,4572354016,16381285916,22481999391,8468776480,6830306849,740062809,22924551772,24560002716,16219305633,47088789154,20226840353,25793513442,14100998242,3,24667712,434216001,174838082,45,12544,1,90,6,156211223,775391832,343440218,204792031,24445152,1027970722,12288257,6,5952,96014,64023,64024,32025,96026,4,60429581,68087958,196862488,81154082,8450,3,88,89,90,7,186658240,338226517,332223062,1300116952,353488089,1168436378,421732128,73730178,7,15808,384014,192021,128022,256024,128025,384026,5,4636288,453249173,536870167,289990552,678290336,12292354,5,6976,32022,64024,32025,96026,4,339728339,606118230,727114655,66918048,65536131,7,43712,64021,256024,32028,288031,64032,32033,7,146881152,16244368,528066645,242990742,369249240,246429465,525233754,73730180,7,15808,192013,384014,128022,256024,128025,384026,7,98519872,405139469,103518030,1657580950,294355545,336247194,1958602140,73728261,7,15808,192013,384014,128022,256024,128025,384026,3,51437849,76030874,123785760,20480134,6,11712,64013,128024,32026,96031,64034,4,15786891,524833816,534541849,236191260,42054,6,64,280,218,95,160,226,3,147361997,163213336,561199193,15360263,6,10752,8013,8016,48025,72028,24034,7,143460096,222080462,82234325,366606937,553611356,41319135,528908065,81990,6,64,280,538,415,160,546,7,203534144,852923542,166425560,11319705,1006074076,548898849,124311010,32770182,6,43712,64013,32028,32031,32033,64034,2,259985430,633247714,45315,6,64,280,218,95,160,226,3,49166101,41771798,165688800,32770179,6,43712,64021,32028,32031,64032,32033,5,199089878,237365336,7794649,153804448,1026383394,3277059,7,2752,12823,25624,12825,12826,12832,12834,7,111895552,67642637,55723662,3947606,291286364,180471777,585187234,81920071,6,46912,192016,256026,384031,320032,64034,7,69438272,181016853,676596886,6925080,258570652,259731936,116623969,73729032,7,15808,384014,192021,128022,256024,128025,384026,7,183015552,57543182,204036821,1220181084,53800799,564666208,555360225,12288073,5,6976,32022,64024,32025,96026,2,403978592,521843938,12289092,5,6976,32022,64024,32025,96026,5,23580631,744107352,901109017,116257626,95167968,12288266,5,6976,32022,64024,32025,96026,5,383708749,424284120,61798297,103412506,754493410,73728139,7,15808,384014,192021,128022,256024,128025,384026,5,1022511822,997647830,17345433,1200545882,988503772,73729100,7,15808,384014,192021,128022,256024,128025,384026,2,113553429,245975066,8260,1,90,6,73813056,397182030,517673046,60104089,874316826,384582108,8333,1,92,5,8748877,247771088,75005783,869651480,340423257,8462,1,92,2,185089559,55309663,32768079,6,43712,64021,32028,32031,64032,32033,1,188965272,1966352,7,192,12823,5144,2585,7706,7712,7714,1,14102815,1966157,7,192,12823,5144,2585,7706,7712,7714,2,453035095,263867682,12288081,6,5952,96014,64023,64024,32025,96026,6,193949712,448089366,600883098,11870111,75134752,180907298,8721,1,92,7,214020416,763648206,67999125,135128919,443784666,58615775,84931810,8705,1,95,7,30876160,38033047,768041048,711677850,839218591,81869024,1032169506,8270,1,95,4,677773,355685783,66138457,101327834,8336,1,95,7,46507776,97793229,588094104,383046938,294961311,68144609,838035810,2049106,4,4032,16014,16024,16026,1,100929568,12288082,6,14784,6413,44816,76824,153626,19231,4,110502355,591721944,71588698,189022496,20480530,6,11712,64013,128024,32026,96031,64034,6,26977430,764131544,135124569,555434266,379762144,431655010,73730066,7,15808,192013,384014,128022,256024,128025,384026,7,94147840,877816398,2469532698,238646108,279392927,1054616928,691507937,73729042,7,15808,192013,384014,128022,832024,128025,384026,1,20358682,1966611,7,192,12823,5144,2585,7706,7712,7714,5,166542039,104606680,250868831,175440864,398806178,24576276,6,30144,192014,64023,256024,128025,192026,2,141846,73335832,2052372,4,4032,16014,16024,16026,2,83290264,146221730,65536532,7,43712,64021,256024,32028,288031,64032,32033,6,462110803,119605654,46240792,175712474,43754463,173976480,73730068,7,15808,384014,192021,128022,256024,128025,384026,4,331670976,374171292,51479007,300381154,2052360,3,4032,16014,16026,3,92645837,64696599,75335834,2,141795474818584,280522036090394,0,11,14391280984,19757049177,16120677784,20192327065,38664734234,11814118943,47133763162,14273525402,6990239392,18609104546,12363597794,1,169988608,9,10060404056,5476558232,18330523034,28550223386,36314584608,60436964954,20763227744,18287609498,21544646306,2,162478976,157763713,15,1319539533,494212440,7812957529,32164922774,17081754,27953841689,1122891290,9687131679,3368674848,33874749018,25651889760,16603928218,409892512,10415380130,8291559456,2,238562048,707556417,11,3870700888,21102859609,12988696024,14186751513,27825407514,472028703,50895160922,13661791,11769718426,32359347874,102217760,2,113512323,82361666,12,2814944281,2391987544,15867782490,17173923226,19025724834,2541463001,18729018905,11854214687,1446557273,36427019866,31868040858,13725607584,1,35779778,12,38841795418,9591506264,19239290262,637937048,62285747610,114878375450,3403539999,40928331296,6096473,34717804122,54744938138,3767535648,3,67270403,15013696,1836830529,10,4786660186,31886873498,3711735000,11427141014,6108083608,18036430233,4714100122,7385978393,18514220576,60605609626,2,179164611,134117634,10,14316864538,19338925400,32992613721,3842655642,2959562264,5475919385,89492579866,30844597792,49876817498,123068004002,2,1007861377,287025090,13,841429846,46414193498,6111781912,14618592600,1273509271,16578549144,3726407065,6839105049,109978789402,12362626592,32177800794,4905178719,36702426786,2,38547584,2156436225,11,7810176346,8236647830,58520573336,30457431450,6230730201,13660526104,39917897242,21335627295,40720152098,77124638362,5603280544,4,9684867,360389504,332350913,141144642,10,11020284826,11883656536,7529321880,1114510745,11368789402,22111389208,36417771033,28210243098,30374581850,6324172442,2,152613504,118272386,11,49174037338,4753216856,12638954841,6290453912,37511501210,95398082074,73296819744,38021666394,61686421146,10434918050,45496400034,2,11248448,1146584897,16,7346177366,3379242328,12171822425,22807279000,25811178906,3329009055,4600305176,30882620953,17499022876,17603925536,218588761,32908899930,6105826912,11114854042,27706267296,28820600864,1,96557378,19,44564775638,23031776664,16579724697,5525120416,19590067618,9969354264,3682805273,14111114778,30022051360,73139263010,32223200858,7510238816,43496892058,437999264,73287620258,64687237090,5364213792,65690175522,64702466210,0,17,14830809814,4938543960,4794684258,3221263705,25120744856,7474021791,514766242,1414596058,3213248024,9543341599,1864885793,4037154338,5106136666,4359288415,20094617242,4877432480,15837370018,2,162853504,1009620481]
private theorem ok_13 : checkLeafNats true 21578 G_26 L_13 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf true).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf true).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf true).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask true Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf true).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (hG : ∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hExcl : True) :
    (21578 : ℚ) / 100000 ≤
      ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, 0, 0, 0⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_0 ok_0)
            (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_1 ok_1)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_12 hG0 hG L_2 ok_2)))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_8 hG0 hG L_3 ok_3))
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_6 hG0 hG L_4 ok_4))
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_4 hG0 hG L_5 ok_5))
    (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_6 ok_6)
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_7 ok_7)
        (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 0⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_8 ok_8)
          (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, -1000, 0, 0⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_9 ok_9)
            (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_10 ok_10)
              (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_22 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_11 ok_11)
                (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩ G_24 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_25 hG0 hG L_12 ok_12)
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_26 hG0 hG L_13 ok_13))))))))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ G n₀ e₀ hTF hn23 he11335 hex
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'; by_contra hle; push Not at hle; exact hno ⟨V', hV', hle⟩
  have hn_pos : 0 < Fintype.card V := by omega
  dsimp only at hex
  obtain ⟨col, u, hu_col, hb_le, hC3_lo, hC3_hi, hCbig, ha_lo, ha_hi, hsym, hobj_lt, hExtra⟩ := hex
  exact Helpers.seven_cell_contradiction G hTF hn_pos hH he11335 col u hu_col hb_le
    hC3_lo hC3_hi hCbig ha_lo ha_hi hsym hobj_lt
    hExtra trivial
    Helpers.prove_subtree
