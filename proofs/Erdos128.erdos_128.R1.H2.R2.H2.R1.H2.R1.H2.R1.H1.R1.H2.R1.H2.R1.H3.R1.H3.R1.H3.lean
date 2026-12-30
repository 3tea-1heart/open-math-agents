import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, -1000, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨1095, 1000, -2000, -2000, -1000, -3000, 0⟩, ⟨-1880, 1000, 1000, 4000, 2000, 2000, 2000⟩, ⟨1245, -2000, -2000, -2000, -1000, 1000, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ 219 * N + 200 * c 0 - 400 * c 1 - 400 * c 2 - 200 * c 3 - 600 * a 0 ∧ 0 ≤ -47 * N + 25 * c 0 + 25 * c 1 + 100 * c 2 + 50 * c 3 + 50 * a 0 + 50 * a 1 ∧ 0 ≤ 249 * N - 400 * c 0 - 400 * c 1 - 400 * c 2 - 200 * c 3 + 200 * a 0))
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
      · rw [hhp_iff]; dsimp only; linarith only [hi4]
      · rw [hhp_iff]; dsimp only; linarith only [hi5]
      · rw [hhp_iff]; dsimp only; linarith only [hi6]
      · rw [hhp_iff]; dsimp only; linarith only [hi7]
      · rw [hhp_iff]; dsimp only; linarith only [hi8]
      · rw [hhp_iff]; dsimp only; linarith only [hi9]
      · rw [hhp_iff]; dsimp only; linarith only [hi10]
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

private def G_6 : List V7 := initFacets
private def G_25 : List V7 := G_6 ++ [⟨-2125, 2000, 2000, 2000, 3000, 3000, 2000⟩]
private def G_26 : List V7 := G_6 ++ [negV7 ⟨-2125, 2000, 2000, 2000, 3000, 3000, 2000⟩]
private def G_27 : List V7 := G_25 ++ [⟨700, 0, 1000, -2000, 0, -2000, -3000⟩]
private def G_28 : List V7 := G_25 ++ [negV7 ⟨700, 0, 1000, -2000, 0, -2000, -3000⟩]
private def G_29 : List V7 := G_27 ++ [⟨-2065, 3000, 4000, 1000, 0, 2000, 4000⟩]
private def G_30 : List V7 := G_27 ++ [negV7 ⟨-2065, 3000, 4000, 1000, 0, 2000, 4000⟩]
private def G_31 : List V7 := G_28 ++ [⟨-1320, 1000, 1000, 3000, 2000, 0, 0⟩]
private def G_32 : List V7 := G_28 ++ [negV7 ⟨-1320, 1000, 1000, 3000, 2000, 0, 0⟩]
private def G_33 : List V7 := G_26 ++ [⟨-130, 0, 2000, 0, -1000, 0, -1000⟩]
private def G_34 : List V7 := G_26 ++ [negV7 ⟨-130, 0, 2000, 0, -1000, 0, -1000⟩]
private def G_35 : List V7 := G_33 ++ [⟨-250, 0, 0, 1000, 2000, -2000, -1000⟩]
private def G_36 : List V7 := G_33 ++ [negV7 ⟨-250, 0, 0, 1000, 2000, -2000, -1000⟩]
private def G_37 : List V7 := G_35 ++ [⟨-125, 2000, -1000, 1000, -1000, -1000, 0⟩]
private def G_38 : List V7 := G_35 ++ [negV7 ⟨-125, 2000, -1000, 1000, -1000, -1000, 0⟩]
private def G_39 : List V7 := G_38 ++ [⟨-1105, 3000, 0, 1000, 1000, 2000, 0⟩]
private def G_40 : List V7 := G_38 ++ [negV7 ⟨-1105, 3000, 0, 1000, 1000, 2000, 0⟩]
private def G_41 : List V7 := G_36 ++ [⟨-2020, 3000, 3000, 1000, 2000, 2000, 2000⟩]
private def G_42 : List V7 := G_36 ++ [negV7 ⟨-2020, 3000, 3000, 1000, 2000, 2000, 2000⟩]
private def G_43 : List V7 := G_34 ++ [⟨80, 2000, -1000, 0, -1000, -1000, 0⟩]
private def G_44 : List V7 := G_34 ++ [negV7 ⟨80, 2000, -1000, 0, -1000, -1000, 0⟩]
private def G_45 : List V7 := G_43 ++ [⟨-25, 0, 1000, -1000, 2000, -2000, -1000⟩]
private def G_46 : List V7 := G_43 ++ [negV7 ⟨-25, 0, 1000, -1000, 2000, -2000, -1000⟩]
private def G_47 : List V7 := G_44 ++ [⟨-1365, 1000, 2000, 2000, 3000, -1000, 0⟩]
private def G_48 : List V7 := G_44 ++ [negV7 ⟨-1365, 1000, 2000, 2000, 3000, -1000, 0⟩]
private def G_49 : List V7 := G_47 ++ [⟨-100, 2000, -2000, 1000, 0, 0, -1000⟩]
private def G_50 : List V7 := G_47 ++ [negV7 ⟨-100, 2000, -2000, 1000, 0, 0, -1000⟩]

private def L_10 : List Nat := [1000000,0,0,0,4,41348964701506031481858,14802602265712301034515,57306157506465032520716,140934022799130609570830,23,384042,3,3904,128009,64017,19584076,7,454464,1088017,1088029,1408036,832037,704038,3648039,384025,3,3904,128009,64013,163,2,88,94,28928081,7,1759168,5536013,1248034,1600035,6016037,1024038,576039,149,1,95,85440098,7,5428928,12096017,3520034,6272035,15264037,3328038,800039,9088070,7,86976,192017,320029,1280034,992036,2336037,192039,36480050,7,1478208,2176017,5440020,4800034,1152035,5184037,2688038,166,1,93,147,1,94,23936005,7,1029568,2176013,2176031,5120036,2432037,2560038,704039,240003,6,11776,16020,48030,8035,32036,16037,550406,7,23872,89629,6430,6431,64034,70436,44837,196608010,7,9016896,29248017,25792020,15168034,12672035,27648036,34944039,22272009,7,1153088,2432013,3392020,6080024,448035,2816036,3840039,23936069,7,241088,2176013,2176031,3712036,5952037,1856038,1408039,7296017,7,703296,1024013,64020,768030,384031,384037,192038,3456049,7,159168,448013,384020,256024,32036,416037,384038,1078484,7,58432,56013,126431,144034,246437,72038,65639,19584100,7,1174464,1088017,1088029,1120036,4000037,3008038,1344039,17664012,7,908864,5056009,320017,768034,2688036,1728038,1536039,7680113,7,133312,896013,64020,320024,1088035,896037,1152038,26,3097214976,1873997837,2733367313,708796440,808902686,827899939,1002954790,44287586898,4898931298,6313484902,2967446349,6509269841,2173277026,1690239844,367498338,3964548390,12854486559,1434777122,268822054,3421931047,11886122979,10329397222,2219604196,178915558,1016776998,214550823,2,36117376,131590849,40,1851392256,7,1759168,5536013,1248034,1600035,6016037,1024038,576039,7,388048384,177763089,255044189,566215327,5102882,188701604,146583973,2334720065,7,1478208,2176017,5440020,4800034,1152035,5184037,2688038,7,200912832,291889037,332346321,395904735,144360738,231617955,23913892,1253376130,7,1174464,1088017,1088029,1120036,4000037,3008038,1344039,7,157045440,181214925,96948305,328629917,126277538,150932196,74671206,1253377027,7,454464,1088017,1088029,1408036,832037,704038,3648039,7,344646784,1033628173,449707224,261915876,915713445,37230822,411738279,24576260,3,3904,128009,64017,7,45529536,926611988,2493625752,1487709538,525525923,196117926,452366503,24580101,3,3904,128009,64017,7,372700224,222648525,1512775313,805137570,205715941,520180838,771642599,24576262,3,3904,128009,64013,7,316485961,1525347661,415922065,1122357208,111211107,669518438,339238759,24578055,3,3904,128009,64013,7,481178176,804155793,441186653,374863710,235863586,1277210211,359309094,1253376072,7,454464,1088017,1088029,1408036,832037,704038,3648039,7,70380352,128340877,1650722136,117624994,131029348,34516518,356264551,24580105,3,3904,128009,64013,7,544805056,1617527177,1305694221,641609560,25466468,992349925,909274022,5468160258,7,5428928,12096017,3520034,6272035,15264037,3328038,800039,7,385478208,20798993,477611101,96459874,65517411,109565732,45526439,221184129,7,159168,448013,384020,256024,32036,416037,384038,7,301462016,192740749,414228369,406529688,994592670,91415780,45842150,1253378058,7,454464,1088017,1088029,1408036,832037,704038,3648039,2,338643072,255866641,288358539,7,73792,473617,499220,115234,793635,819238,947239,3,433000799,72326178,91733157,288358668,7,73792,473617,499220,115234,793635,819238,947239,4,20024286,92250591,2189795,117879588,1110835724,7,214336,288013,1452834,601635,3072037,3046438,448039,7,113879424,434085261,596385297,55021346,157542051,141741094,141169127,288358477,7,73792,473617,499220,115234,793635,819238,947239,2,654726237,277519909,5468160517,7,5428928,12096017,3520034,6272035,15264037,3328038,800039,5,269541713,759723480,266946082,464456549,31629671,1110835278,7,214336,288013,1452834,601635,3072037,3046438,448039,4,29801933,118876690,174534755,172047782,1110835343,7,214336,288013,1452834,601635,3072037,3046438,448039,4,151256344,64880418,76608550,3462631,221184519,7,159168,448013,384020,256024,32036,416037,384038,2,54127761,40448984,640615488,7,1071424,435231,652834,908836,2188837,780838,742439,3,192507103,74956900,201666214,24577040,3,3904,128009,64017,7,433056192,1075987149,1009691032,804082782,456244323,508943653,253498214,69017664,7,58432,56013,126431,144034,246437,72038,65639,7,132429568,354460429,219880401,33799192,156894372,11370406,205254567,1851392521,7,1759168,5536013,1248034,1600035,6016037,1024038,576039,3,839362527,254415141,216222183,1253378193,7,454464,1088017,1088029,1408036,832037,704038,3648039,7,99377024,780061080,826297501,725215906,989076707,504940774,353219815,1253376146,7,454464,1088017,1088029,1408036,832037,704038,3648039,5,795084361,223973133,183777506,313275044,341187430,1253376522,7,1174464,1088017,1088029,1120036,4000037,3008038,1344039,4,13158104,6076061,2799460,50041829,24576083,3,3904,128009,64017,6,122941265,740023448,318245283,51507044,358204453,226023143,24576148,3,3904,128009,64013,4,430874847,2473570,641504675,351358439,491520149,7,133312,896013,64020,320024,1088035,896037,1152038,3,132530146,507618277,69565159,491520525,7,133312,896013,64020,320024,1088035,896037,1152038,6,1059662813,85213918,101280802,426746531,213845413,245297510,491520270,7,133312,896013,64020,320024,1088035,896037,1152038,2,258833119,141438694,4669440523,7,781632,4544017,2240020,10560034,14208035,9216037,8832038,7,21553344,838788045,32780834,49186788,694680805,122970022,121118567,4669440271,7,781632,4544017,2240020,10560034,14208035,9216037,8832038,3,245411682,67327141,251270118,4669440085,7,781632,4544017,2240020,10560034,14208035,9216037,8832038,7,8130752,344060248,159305058,18167331,215541988,634691365,115350695,466946177,7,703296,1024013,64020,768030,384031,384037,192038,3,18158116,66825381,57514727,3564553,7,1408,6413,1620,16024,7075,4516,8679,3,219727970,410494821,45125351,19457089,6,29184,48017,16029,32030,16037,8038,3,161060900,88422181,58522791,35226134,7,23872,89629,6430,6431,64034,70436,44837,1,50499942,0,0,14,5488805410,9112262180,3995407909,186746854,484956135,1878263972,1332881574,2542602407,1175415077,1115740454,3478989095,15976786278,2029517159,917420519,3,781624194,367033539,211096641,11,8242541669,772978213,2939377631,18183981026,11127625893,7505389734,8065165540,2939570470,8194451814,7758145895,140143079,3,1596704194,343675651,6011457,11,14913221733,776943141,11120605026,29030029156,5912192994,3935131812,2821081254,1679243493,16158263653,304408935,1381517734,1,156884995,14,549090407,11596441122,54815827493,8717674470,1241245859,12489394341,1357605030,2874206375,17950948,6284196070,878323943,4185794854,2229471589,10200861031,2,853867778,540366467,16,20431676005,1637303138,1075618662,5440480357,26982299170,5112686117,1564538727,2323515302,3236284383,19000739814,2296653990,6005495975,2882484452,12426238182,3088718055,4851616037,2,1460855170,1105661187,9,25801995805,992405026,6947182117,12695865181,14412199781,955713511,1619466468,1155848423,5529155941,2,495893250,1328896769,15,2753725986,1170978662,13802072031,9138300900,26203101157,699512995,1432365223,12936661221,3460753639,4778027300,6270507303,3521550693,2602297703,884648358,5810346471,1,289081986,12,2667373413,31938611173,9848629223,914700451,3519867047,2745108708,3081361638,19231881447,3468929318,6097828198,8025504103,843921831,1,1628503425,14,10586636901,33463182877,4344477218,29237135197,6124861604,669812901,4225099942,6854994148,6879201510,2766932199,925587748,3174660389,385862055,99539431,3,746916290,59119171,1659173185,9,7410075618,2792356006,1354963172,4829456676,4901828965,1849338214,5631973798,1611557287,651475431,2,159422339,358535873,11,2474571298,4042020706,1717778276,1045764260,10004859045,7096936615,12565387557,776505638,3299350886,17771923815,3794516391,1,309744256,11,1103509023,4833891874,11939440487,281626790,2619181223,641829156,12836854053,354052390,8921041253,9238862182,3262601575,1,1008456320,16,2068878882,3656463909,16182032229,38394738655,4033664994,3348953062,2385180836,1311398116,1908996326,2145188071,1481795877,1108113702,6591150437,2565085543,4631513511,240896487,1,439584514,14,884892770,4108760610,4128929316,309438306,2368010213,5339830437,167135398,2645084389,1848367334,6067218663,5895837989,8127310181,318863719,89831847,2,404246786,206684737,16,7912302114,7971599910,9739662887,18327885663,7488026597,288897188,1818556581,2053752999,7305722084,2172041510,9351694693,1885981030,2569595239,437651878,7239473575,4311058919,0]
private theorem ok_10 : checkLeafNats true 21578 G_29 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,0,4,51629386150376248394771,102540318331042571617298,4636955502768848782502,129141572954419609257008,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,11136035,7,136768,480013,96017,1888024,608035,640036,1152039,1440081,7,81984,280013,48021,128023,40034,48035,240037,149,1,95,11520098,7,720192,1600017,64021,1024023,320034,384035,1920037,6912070,7,46784,192017,256021,960034,64035,736036,1568037,15360050,7,687168,608013,1408017,3072023,1440034,192035,960039,166,1,93,47891,7,5453,5017,1439,4450,4003,3108,4519,12672005,7,478272,1600013,704021,192031,2688036,960037,1344038,22272003,7,1196096,1312013,864034,2368035,3520036,320037,1344039,7936006,7,300608,192017,704021,960034,1024036,256037,512039,240010,6,12544,104009,16017,24034,24035,24036,307209,7,15296,128009,51213,12821,64024,12835,25636,192837,7,28429,398,21269,7064,25060,35813,10790,43136017,7,4229824,7488013,2112031,768034,2752037,384038,1088039,9536049,7,500288,1376013,1056024,640035,32037,1088038,448039,3840084,7,163392,416013,448021,192023,480034,576037,192038,20544100,7,1142592,640017,2144021,1824024,2208037,2112038,192039,8064012,7,337984,3872009,160013,672021,384034,960036,672038,1907313,7,33984,224013,83224,281635,204837,288038,6439,25,5116620800,159117325,48775185,144949282,498970659,1330876452,1109377063,17150202441,4158964301,4086534755,455795300,4040299111,681874061,4771496806,1902634065,13379974306,12593255908,2624959974,13294360547,563742882,465934500,88905894,731961766,1320237479,1055554023,3,52680384,98100481,60913410,40,92160256,7,81984,280013,48021,128023,40034,48035,240037,7,411290944,208305353,1830791818,104156505,2039581215,6040354,20638436,983040065,7,687168,608013,1408017,3072023,1440034,192035,960039,7,209833728,1077041801,874815821,571277585,183728930,327268836,35253478,1314816130,7,1142592,640017,2144021,1824024,2208037,2112038,192039,7,236170496,53386133,608122269,76903711,9481762,32874723,225377764,24577027,3,3904,128009,64021,7,305722624,148172233,946193550,497648917,526636504,406514147,264667238,24576260,3,3904,128009,64017,7,166373696,2716177481,217637386,121952663,673994658,348040422,855649575,24580101,3,3904,128009,64017,7,445264000,3674753546,796552337,989806754,31127652,65164197,606248230,24576262,3,3904,128009,64013,7,35410560,1567419721,526186445,841903000,43899171,299582054,269336423,24578055,3,3904,128009,64013,7,594945280,747545545,433019981,58463054,495037346,1494282403,762611878,24576072,3,3904,128009,64021,6,573750857,781760458,64493589,1196321752,11472613,202329894,24580105,3,3904,128009,64013,7,561850368,171545097,1027042766,20008034,129954531,521227237,206706022,737280258,7,720192,1600017,64021,1024023,320034,384035,1920037,7,438746624,72205322,251680846,346601250,359967012,147715813,117274598,610304129,7,500288,1376013,1056024,640035,32037,1088038,448039,7,404413312,106476553,281863050,60966754,17517283,195186980,322874279,24578058,3,3904,128009,64021,5,328224896,1084209482,86058005,67834269,69579298,8192139,3,1856,64009,64023,5,60525005,37568782,655291167,11971684,186332901,8192268,3,1856,64009,64023,3,93926541,47674724,45667175,98304524,7,11328,32013,64021,192023,96034,192037,192038,7,121629824,102749001,58398093,79216407,28189922,158911395,302932391,8192077,3,1856,64009,64023,5,187689752,460045789,75109922,288818469,60602599,737280517,7,720192,1600017,64021,1024023,320034,384035,1920037,4,504439434,310042840,35044578,127350693,98304078,7,11328,32013,64021,192023,96034,192037,192038,6,81411849,92435789,283306514,94692642,182866083,207712614,98304143,7,11328,32013,64021,192023,96034,192037,192038,5,85379657,82090770,101145250,122827875,218738854,610304519,7,500288,1376013,1056024,640035,32037,1088038,448039,4,347530321,38347106,51951651,270212391,1859585088,7,2878272,4544021,1856031,512034,1984037,256038,576039,3,24531160,23864164,239310695,24577040,3,3904,128009,64017,7,475756928,409142030,66009429,530612184,1391315167,1948073059,494309670,245760064,7,163392,416013,448021,192023,480034,576037,192038,7,186787008,162719369,123832525,837172558,383180056,175354980,4003750,92160521,7,81984,280013,48021,128023,40034,48035,240037,3,401739086,533039327,119473702,24578193,3,3904,128009,64021,5,225988672,1397774666,633523607,464224546,340873891,24576146,3,3904,128009,64021,4,510213961,775508046,1495395871,8005670,1314816522,7,1142592,640017,2144021,1824024,2208037,2112038,192039,3,236651992,73011938,23531685,24576083,3,3904,128009,64017,5,1516519113,732439704,357574114,589364707,1139466725,24576148,3,3904,128009,64013,7,60229376,524214025,631534221,1196581646,75732248,676598435,307651750,122060949,7,33984,224013,83224,281635,204837,288038,6439,4,70066655,32959778,410570917,106697190,122061325,7,33984,224013,83224,281635,204837,288038,6439,4,140824216,169876834,428749669,80103846,122061070,7,33984,224013,83224,281635,204837,288038,6439,3,21302690,26777254,116167527,4890624523,7,846528,4096017,21440023,7744034,5952035,5568037,2688039,5,708813453,306783714,62063907,394051493,134556710,4890624271,7,846528,4096017,21440023,7744034,5952035,5568037,2688039,3,27544674,4251685,228005414,4890624085,7,846528,4096017,21440023,7744034,5952035,5568037,2688039,5,26067797,104737823,237435042,258237540,1277457829,2760706177,7,4229824,7488013,2112031,768034,2752037,384038,1088039,4,345113369,175095455,76427684,366548773,196609033,7,20288,1152009,512013,448021,704024,448035,128036,2,230911650,839017253,2002945089,7,3152448,4288017,128021,576034,1536037,288038,1344039,3,22662754,38789284,161351717,507904534,7,300608,192017,704021,960034,1024036,256037,512039,2,65504589,23836646,0,0,8,18422358628,19579867749,10761356837,15103895523,721959074,489724135,2771634469,4861098342,3,202933504,235300227,107170946,10,7429240354,22732727845,6695081574,7688046566,21634508965,1522526374,986659044,1132149030,17804155237,4891281766,3,647216448,742275523,369014082,14,4521878629,23799072292,2294360226,9032358052,1338570917,5189482663,3920931045,657434854,554461476,6469425445,21395659109,341866855,2078751143,1023474151,3,305479424,380223937,249446275,12,708166502,8422650727,22807701029,3546048102,4357355494,23684671463,5522077861,4460562660,7406934246,3501316389,4488571174,1627457893,2,647819840,758315715,15,61428773477,24523141986,2096468838,614957986,26694387234,1203807780,784787619,11185322149,615622822,9571162342,77449509,2697537830,93591847,6971005287,778914215,3,3976427136,1088860035,386082498,10,2532251170,13635753509,6186903079,15004632930,15728441189,21055486117,4006009063,34915551589,1476721063,1508518375,2,231501121,122209858,10,6762296165,3125790693,1615448230,4735174886,695830759,13268732261,4981971302,561768870,10188999079,2180565479,4,581619776,769983745,200091203,235057986,13,13923709542,48893957029,1181660517,6607668773,2586768934,11144115751,481826978,443533475,1293953191,2889591078,633858405,3054057830,8301025767,1,72751106,9,16276837922,24377857573,26566829607,983206054,7975131303,2357885157,1222886,152136037,1584712167,2,444113792,458559043,11,8750859621,13086943205,1919555749,6124820646,7660480742,4155644196,15721695525,3940051302,3884300710,694262183,3111975399,3,301293697,229223875,493357058,10,38781440613,2758779494,729933351,451770530,472455332,18342074533,1634511141,345434406,642074919,1765112166,2,1000750785,213587138,11,6164120487,2001237541,543077990,5035812839,3836651684,16861333669,2039015590,19856927013,1939122471,29287369061,8704399718,1,1323318657,15,542922596,2201929573,19967653858,11859310567,6692845732,914716837,2388109479,1518717158,892434724,10175662373,1148168487,4441241957,7325407591,665086375,917301735,2,803148864,67943234,14,1469969252,3135301154,2348783588,3854501861,2192890018,1682094243,96368806,3371501735,2401396967,3040221477,2168334630,2786564453,7009913191,1389095399,3,665387136,432543745,112372226,15,174223970,41678242405,1573622631,6943769767,5038896482,191452706,241780900,11819096229,10245015780,1924634854,729970919,1049360679,25528899941,9179998566,2296170983,2,214204609,101170051]
private theorem ok_11 : checkLeafNats true 21578 G_30 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,0,4,73451931222967121396783,49022285703037122212891,1809455076550890923167,115182348457993799031960,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,144035,7,192,8013,16017,24024,24031,24036,24039,5376081,7,318144,992013,256021,192025,96034,768037,384039,149,1,95,82944098,7,5251008,11840017,3136021,1728034,11904037,768038,6528039,2912070,7,21888,80017,96021,400034,296036,680037,16038,1152050,7,48832,32013,192017,64027,192031,96034,128039,166,1,93,256019,7,16077,25362,40735,26850,49828,8486,59047,2304005,7,91968,128013,128021,448024,768031,224036,32037,2176003,7,113472,137613,38417,86434,595236,38438,428839,201606,7,8768,32029,3231,24034,27236,16037,1639,16128010,7,953152,5312009,64013,1344017,960034,384036,1344038,352009,7,18112,128009,64013,16021,96024,16036,16038,2304069,7,2496,256013,256021,320024,384031,160036,352037,2816017,6,280128,336013,448031,16034,96036,224039,1536049,7,54464,384013,64017,384024,320027,192029,64039,160084,6,6336,16013,16021,32027,16034,16037,1152100,6,55872,64021,256024,384027,32036,32037,11136012,7,427712,6016009,896021,2688024,2880031,960034,384036,480114,6,8896,32017,16027,48034,48037,80039,24,2394968064,1445068809,2498584589,1039990801,1425133592,791334950,2713661479,21713551945,8872157773,11214668369,7298658919,8873669284,2522841766,6477529937,3008459608,1895760994,3900077159,173438310,3130828260,4788155938,8031716902,2699823270,2317940903,14575910,4,283558016,251009,76019010,205396931,39,344064256,7,318144,992013,256021,192025,96034,768037,384039,7,364240064,598915849,196803402,485402200,251358681,971651679,19726180,73728065,7,48832,32013,192017,64027,192031,96034,128039,7,219817728,304374217,421558925,731306962,421153565,136735650,16257894,73728130,6,55872,64021,256024,384027,32036,32037,7,81242240,127490249,236722194,566385311,50003938,94044324,1636070,24577027,3,3904,128009,64021,7,285735808,64519113,204267085,2044320782,146934743,738540504,404996511,24576260,3,3904,128009,64017,7,6601216,1909857298,1299582424,792422882,16344868,102458086,630524967,24580101,3,3904,128009,64017,7,352972928,1368176841,1894295896,803739291,777646882,340894118,409648551,24576262,3,3904,128009,64013,6,880348169,441753805,1192608146,580423640,864784863,678033447,24578055,3,3904,128009,64013,7,555562304,387956945,881139351,1643610648,614100575,305919458,275073253,24576072,3,3904,128009,64021,7,39607488,514134409,542063882,898269518,335132632,26443686,160627303,24580105,3,3904,128009,64013,7,302315776,527544969,668928845,814499214,1340366936,938729243,539379815,5308416258,7,5251008,11840017,3136021,1728034,11904037,768038,6528039,7,396496640,197603274,214678744,191504027,175553634,166494436,94909479,98304129,7,54464,384013,64017,384024,320027,192029,64039,7,253228608,1045280274,67645085,367957663,58025058,158432932,253811303,24578058,3,3904,128009,64021,6,280232960,87615501,182571729,84992663,576235736,89162338,8192139,3,1856,64009,64023,4,1086601951,84572389,87443814,193920999,8192268,3,1856,64009,64023,4,123497545,65661730,76097828,31213094,8716,1,91,7,129318976,147299849,413454098,164708440,487254559,34753762,384749479,8192077,3,1856,64009,64023,6,421512856,576144221,132493346,241526693,129238118,248418023,5308416517,7,5251008,11840017,3136021,1728034,11904037,768038,6528039,4,480395850,1234505240,456966178,317287973,8270,1,91,7,21531520,299486601,171776781,127517710,536652632,338914015,67204068,8335,1,91,5,491479881,37901074,946879768,424212706,313989031,98304519,7,54464,384013,64017,384024,320027,192029,64039,4,151075224,41388829,4485922,14369255,655361088,7,1017792,1344021,256027,448029,832031,128034,768037,1,78656658,24577040,3,3904,128009,64017,7,529212544,686384905,794250381,5267480,703637019,632603301,317906855,10240064,6,6336,16013,16021,32027,16034,16037,7,86944384,323072845,85406039,539597853,4881311,42353890,125512165,344064521,7,318144,992013,256021,192025,96034,768037,384039,2,1778505614,353833567,24578193,3,3904,128009,64021,7,131347456,498964426,907440599,348471000,293072226,142802277,11416038,24576146,3,3904,128009,64021,1,688904073,24576083,3,3904,128009,64017,6,1071641097,696496010,142130594,291946085,153718054,426399847,24576148,3,3904,128009,64013,6,706669705,1172163022,16137303,350952024,54810021,464519271,172032149,7,28096,448013,64021,576024,448027,192037,320039,6,499801230,94958489,217077279,214574690,462773157,3760999,172032525,7,28096,448013,64021,576024,448027,192037,320039,6,1514441624,857036189,404418466,195559909,165327270,406656103,172032270,7,28096,448013,64021,576024,448027,192037,320039,2,391658911,77196839,30720523,6,8896,32017,16027,48034,48037,80039,4,151103181,734008718,1420853407,359268135,30720271,6,8896,32017,16027,48034,48037,80039,3,41711325,124438114,45336741,30720085,6,8896,32017,16027,48034,48037,80039,6,39099989,715919896,210448674,51633316,838657637,24324454,180226177,6,280128,336013,448031,16034,96036,224039,2,151429413,160705382,30721033,7,7168,248009,88013,24021,96024,96037,24038,2,410574495,10438690,180225089,7,280128,16013,320017,448029,16034,96036,224039,3,212529368,83752676,326810085,147456534,7,91968,128013,128021,448024,768031,224036,32037,1,68449368,0,0,8,29122171493,14568006246,3716109670,5881271832,2539439650,6255728167,2080520167,338655589,4,720231360,194485057,388577474,459774723,9,22631760472,5666600295,8143812130,7979636262,38790731743,10882009062,64735399,1970137383,12486007141,3,444156608,1009924930,51312067,13,22718903845,7786780198,33912031069,12797495142,21593860071,2133964962,1911146660,7716358309,2843207846,14144751973,2981337446,368454054,6953970151,3,219870144,56705217,3027395,14,3939840585,3850064487,3853489698,1443702309,6618105382,15410865703,2484893542,67719296991,26555500519,5124761765,1644660902,1401809063,1107949863,4842666341,2,187921600,789456899,13,5256414373,7796413986,8860698150,5762897757,1662818148,4129892198,142566504415,5194418150,61020190695,3415705764,2913769639,2524530980,648444391,3,171816192,21115201,281735363,10,25939457565,553088546,4883723814,27170768733,6702356450,27026163687,1323251877,2590050470,409368871,13642582373,3,259645121,130090498,842087171,12,34557060005,3013518246,5247165976,11199030823,11270440679,5564479455,19515799524,3884820453,13550839975,3838687591,1653541286,5097363943,3,1000190720,295889985,507472834,13,5712593511,2921649314,7160280610,89417254,19250738727,745842406,46700099421,3485026278,28457629671,1203742886,5939861671,1473194279,234776933,2,301701377,1355226370,11,1172763810,57788016152,19776362018,2811004454,23903901223,76942706525,10793838438,10574764007,5713733796,10741086375,3575736678,2,860281856,304413889,8,1231929954,20394661400,835499559,13745825766,16450775015,221161638,466626727,3417225510,3,422157504,436956737,611082178,11,21622674023,459314533,3457701410,9343792678,10267596327,4447098854,9423202469,336930983,7001422117,1071483174,3411368293,1,294564546,9,7764521575,2763748898,11604354599,276875236,1049143270,3148929190,3951265959,9201355109,1154169254,2,216821888,33496835,13,16695153225,3706111522,5428327974,564721191,7352764261,6708864870,29543823327,463914981,7171672038,1252386980,1001982117,1467193510,731171111,2,607451072,214550083,15,8611014173,12487513634,9400493605,4103476774,54652868445,3764246373,7274850150,11498047461,1603774438,3945044134,5762234535,1544751399,2291403109,1516681575,2493577639,4,613521344,223762881,557521858,10274755,18,7545234269,35277333400,3811759268,18481943718,1468704101,36380026399,14174246434,24859465567,11290396518,23541471202,7147173862,5072488423,5834840229,4578822310,5508769959,2841807143,4036020581,619895207,3,1124590016,713381378,115926659]
private theorem ok_12 : checkLeafNats true 21578 G_31 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,6448,34486,0,4,66741363338288780330065,57520032803196878894099,1816879068551770461241,105887111742797864027215,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,163,2,88,94,1440081,7,81984,280013,48021,128023,40034,48035,240037,149,1,95,11520098,7,720192,1600017,64021,1024023,320034,384035,1920037,2912070,7,21888,80017,96021,400034,296036,680037,16038,1920050,6,64704,128017,320020,384027,192034,192037,166,1,93,147,1,94,2304005,7,91968,128013,128021,448024,768031,224036,32037,240003,6,11776,16020,48030,8035,32036,16037,550406,7,23872,89629,6430,6431,64034,70436,44837,14592010,7,878528,4288009,1216017,128020,768034,1344038,384039,352009,7,18112,128009,64013,16021,96024,16036,16038,2304069,7,2496,256013,256021,320024,384031,160036,352037,3840017,7,362304,512013,128020,192027,192030,384031,192037,2880049,7,99648,416013,320020,672024,768027,192031,96037,160084,6,6336,16013,16021,32027,16034,16037,1152100,6,55872,64021,256024,384027,32036,32037,96012,4,4928,32009,16027,16039,844913,7,5568,140813,25620,192023,153624,76827,115237,25,648331264,3292626964,1368281111,174010392,2699329565,350101538,1231441955,889061966,24943665746,8196018783,3865465444,6470505062,3092021927,3706176337,6189232978,729576356,1755341734,11732258,8555435494,2068289058,1532036646,3296769638,5283506022,1345296551,5046638823,3,35159424,198389057,11122178,40,92160256,7,81984,280013,48021,128023,40034,48035,240037,7,337338560,86612041,85520269,229898776,66948123,407574877,125421863,122880065,6,64704,128017,320020,384027,192034,192037,7,117626432,648181005,237919825,182559197,175458974,45691554,200595047,73728130,6,55872,64021,256024,384027,32036,32037,7,42808640,165227538,83378328,99861086,36398047,102130402,23761060,24577027,3,3904,128009,64021,7,182020608,338174537,199468746,203958670,367015063,35305698,5987430,24576260,3,3904,128009,64017,7,1184323658,2057814674,483603927,189302808,173473307,478829922,1594982,24580101,3,3904,128009,64017,7,161106112,1716092553,705533585,90953428,469917591,1094093595,241242274,24576262,3,3904,128009,64013,5,395010889,1048357069,830263447,1085771992,151627943,24578055,3,3904,128009,64013,7,248446848,197418633,876168017,1184471771,681796766,233799267,14912742,24576072,3,3904,128009,64021,7,7473536,218182345,136245521,181518357,321819995,10546787,102308902,24580105,3,3904,128009,64013,7,239022400,986215689,641764045,1544535639,577029656,779454559,39514598,737280258,7,720192,1600017,64021,1024023,320034,384035,1920037,7,314537280,302411465,90897816,578711197,189278366,315245855,34974823,184320129,7,99648,416013,320020,672024,768027,192031,96037,7,195295360,203534794,1306011474,115414040,255133277,131390563,26018340,24578058,3,3904,128009,64021,4,122762752,147495753,110088536,141687003,8192139,3,1856,64009,64023,7,2471488,212914957,144467726,204945375,27808546,154800549,12543334,8192268,3,1856,64009,64023,6,39744653,106823576,58768223,84255589,85032230,117487591,8716,1,91,7,162992576,324683337,57877325,181661012,89628567,65858978,8685795,8192077,3,1856,64009,64023,7,22304000,225521493,803387608,481176862,141833570,112017699,34454054,737280517,7,720192,1600017,64021,1024023,320034,384035,1920037,4,1242612440,443000226,270976933,117389798,8270,1,91,6,554076809,135164114,624592151,320403480,321660255,56750562,8335,1,91,5,129932105,174343826,348543703,442233112,95216354,184320519,7,99648,416013,320020,672024,768027,192031,96037,2,194472913,69319010,655361088,7,1017792,1344021,256027,448029,832031,128034,768037,3,76646104,48173730,93734119,24577040,3,3904,128009,64017,7,254137792,795928909,30853329,978410712,1282904859,923834206,483918435,10240064,6,6336,16013,16021,32027,16034,16037,7,11676992,259146957,46327384,172638235,196595357,307408926,15611172,92160521,7,81984,280013,48021,128023,40034,48035,240037,5,771504270,132554203,92731103,177447525,10879143,24578193,3,3904,128009,64021,7,180370304,394239497,10596493,235520657,769865047,21567448,190613735,24576146,3,3904,128009,64021,3,1552337,59844326,33496551,73728522,6,55872,64021,256024,384027,32036,32037,1,8768871,24576083,3,3904,128009,64017,6,233212361,513292248,177806754,199385955,471572069,102837222,24576148,3,3904,128009,64013,3,440893582,291176921,162400099,54067349,7,5568,140813,25620,192023,153624,76827,115237,4,18982926,503088537,447315359,265989733,54067725,7,5568,140813,25620,192023,153624,76827,115237,6,12265937,20393236,751915287,176954328,903597149,124042979,54067470,7,5568,140813,25620,192023,153624,76827,115237,2,78513944,725585951,46080523,7,4416,40017,56020,184023,80034,24035,120037,7,12610560,485676361,500053645,115754264,769616475,437410909,308541919,46080271,7,4416,40017,56020,184023,80034,24035,120037,3,127714909,141533602,243156517,46080085,7,4416,40017,56020,184023,80034,24035,120037,7,677896329,114990801,24687509,52517655,65636184,131994978,842306789,245762177,7,362304,512013,128020,192027,192030,384031,192037,3,90685666,241797669,54530022,122881033,7,16192,608009,352013,288021,576024,192035,96038,3,63924637,237041183,77116002,327681089,7,486848,576017,320020,128027,640029,64034,384037,4,201868701,214094309,40098854,13033063,35226134,7,23872,89629,6430,6431,64034,70436,44837,1,87847391,0,0,10,12086375014,32920486,6623962648,622442023,855111270,111442085,91760806,1814341989,1373804966,5254756775,1,194469123,9,2232902245,790934375,24326714853,4462634470,1779979813,16584156710,21183281119,1460123815,465975527,2,398888705,1005877571,13,20630427173,7846151718,19667167069,6115678054,3579537255,5440829410,515066018,8658835621,1490651303,12227037541,5070657894,4844681639,1488857575,3,65645056,261263809,362396227,11,521847398,2346776102,26038335455,523249826,2081290405,1218463910,1045620903,4915910887,4629363045,4259350887,46406055,2,76358656,350768899,12,24826507877,2712592998,6695081446,15594149405,5257786914,20762674726,2697242471,59250636767,2400626854,2304854183,5345470695,8841677223,3,89238208,341495297,1277444483,6,7099495911,50042598941,4398880290,21449623389,386386151,2752493925,3,572516481,534675202,142521347,14,2057310818,27722826661,6263751590,8665158808,575125021,9083180575,5084804642,6184207973,5780871143,3057686694,4997458149,1925278053,67144102,5156698599,2,243166720,435364290,10,891155942,2293704216,499250717,2561619805,477178019,1736206501,972372134,6337640679,1263376741,1184577894,3,201453952,56379265,181761474,13,3075048610,75930867229,10466833954,3935360549,1410676454,27076429661,8001837030,339609766,2125654183,4393650407,961427813,980978022,4208380327,3,635978881,837913794,29793603,11,3371291814,1295975970,1343784486,2694236005,14537672677,407570406,5936830758,5867026789,5679982951,731482534,1226078631,4,183497024,206005249,318392706,135158275,8,7263917222,2738857506,5083784742,2899953511,7579809766,1910364327,17257056615,5543729639,2,20721984,219376514,10,3523195494,14302062567,2527004837,902781094,1027344551,6033430885,13283584359,646011302,1235532199,1806752231,1,499970,11,301212262,4222977510,1427625506,13029951013,2666530661,24777045983,4672460965,2259220647,596113639,2202917221,109955431,1,416197377,15,6488666725,276104038,9817646565,5415933414,808429031,909108765,3910526495,4724565538,1047254629,24174856029,1358010342,134936741,128821414,2081601767,1300334949,3,147431808,319739009,14649602,17,4341883485,1791214181,7765087064,2377069405,15813002386,12053779615,9001669798,23319549413,5862385127,52925838879,3891533346,8830293542,1788962662,22047979495,1231689893,13451626727,2136623461,2,453866050,691999043]
private theorem ok_13 : checkLeafNats true 21578 G_32 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,0,2,69386323957613749912631,9858981409270666949633,23,460842,6,10688,166424,25635,32036,57637,76840,6272076,7,100416,832021,896025,672036,96037,960038,640040,384025,7,6464,70425,83231,64035,14436,107237,54438,460835,6,4672,140824,51235,83236,57637,76839,710481,7,45632,137625,227231,102435,6437,64038,48039,149,1,95,374498,7,23296,24021,65624,105629,60835,22439,27240,198,2,89,93,172850,7,9664,3224,48029,12835,19237,22439,12840,166,1,93,4096019,7,12608,806431,268834,793635,595236,556837,473639,8384005,7,364352,464021,2112031,208035,1840036,1040038,768039,2048003,7,113728,38431,12834,281635,467236,172837,217639,7616006,7,294592,384021,1480029,776034,296035,1112036,264039,704010,7,47872,12825,51235,148836,36837,54438,153640,192009,7,12736,25625,12831,32035,33636,36837,41638,165957,7,18901,45977,5535,5987,51556,38758,38823,1254417,7,126528,512031,192035,16036,137637,57638,51239,313649,7,18752,16031,25635,54436,28837,70438,80039,30464084,7,1444928,4096021,3968025,3136031,2112034,1600038,3392039,1152100,6,59456,192021,256024,128029,64038,128039,448012,6,23232,64021,56036,72037,48038,32040,20736068,6,1998656,4032021,320024,64035,896036,1536039,27,343887872,418324501,5387198488,980267042,586321958,714498087,3016028200,709113173,33360229913,3433969187,7437080101,12871210534,6723864103,3284633191,2445129320,13242197862,3436648611,4819376295,3232016552,1369221350,6871267624,3299608934,5102217576,986376615,5962512808,189139431,685615656,1,257889024,38,45465856,7,45632,137625,227231,102435,6437,64038,48039,7,277881280,129579285,3999640,102635101,393687839,225772900,215604006,11059265,7,9664,3224,48029,12835,19237,22439,12840,7,167241600,15526232,124415903,11077860,271539173,59094887,76511400,73728130,6,59456,192021,256024,128029,64038,128039,7,49927616,477191449,514371357,211962783,5365092,279639270,100426664,401409027,7,100416,832021,896025,672036,96037,960038,640040,7,231070976,388979989,2212828447,941996963,679966628,1309572518,846706280,29491460,6,10688,166424,25635,32036,57637,76840,6,262802200,34839011,230215460,396973285,561635495,602794984,29495301,6,10688,166424,25635,32036,57637,76840,7,319871872,236474453,490277016,117053858,207546790,272954023,647243496,24576262,7,6464,70425,83231,64035,14436,107237,54438,5,470676003,37215588,677819557,431638182,261953511,24578055,7,6464,70425,83231,64035,14436,107237,54438,7,511430208,390656725,1097764760,43109475,31916644,859137959,359280744,401408072,7,100416,832021,896025,672036,96037,960038,640040,5,541257173,427709016,252288925,417039270,128017000,24580105,7,6464,70425,83231,64035,14436,107237,54438,7,357997696,246730069,278408351,153325795,387361574,719512039,323066728,23961858,7,23296,24021,65624,105629,60835,22439,27240,7,250837248,15004437,961719448,142966425,439861794,78980196,1677672,20070529,7,18752,16031,25635,54436,28837,70438,80039,7,178555520,133628120,839892189,283208483,56786788,150666533,27447080,401410058,7,100416,832021,896025,672036,96037,960038,640040,7,243882432,609122904,36032354,694062308,127046694,545645671,829206824,2744320139,7,1553728,1856021,320025,3008035,9408038,2816039,6272040,5,107948249,173668191,74992739,190567588,293464039,2744320268,7,1553728,1856021,320025,3008035,9408038,2816039,6272040,2,16644515,279133540,524288524,7,40896,1232021,1168029,208034,1040038,1488039,96040,7,204192000,477497817,367421795,202896293,349702438,252721831,94614888,2744320077,7,1553728,1856021,320025,3008035,9408038,2816039,6272040,3,111917528,382007517,94851044,23962117,7,23296,24021,65624,105629,60835,22439,27240,5,158638549,840460568,297354969,303922781,287798376,524288078,7,40896,1232021,1168029,208034,1040038,1488039,96040,4,1547839583,307371107,283737381,422998310,524288143,7,40896,1232021,1168029,208034,1040038,1488039,96040,4,814982168,735077853,72106020,534398376,20070919,7,18752,16031,25635,54436,28837,70438,80039,1,512677016,29492240,6,10688,166424,25635,32036,57637,76840,7,509995904,788886681,193446623,337949539,83772069,655160678,282517543,1949696064,7,1444928,4096021,3968025,3136031,2112034,1600038,3392039,7,15772352,53055061,989858328,569013538,177688355,156009318,109972775,45466121,7,45632,137625,227231,102435,6437,64038,48039,4,957683481,643228767,159472100,463781158,401410193,7,100416,832021,896025,672036,96037,960038,640040,4,99495616,177762790,181828903,311539048,401408146,7,100416,832021,896025,672036,96037,960038,640040,3,58934677,514362653,104324386,29491283,6,10688,166424,25635,32036,57637,76840,6,1120675224,505744217,285279325,110593763,64870439,549147048,24576148,7,6464,70425,83231,64035,14436,107237,54438,3,347039523,659764198,170267111,1073152149,7,361664,768021,1472031,2368035,1600036,3456038,3584039,5,403667993,117000607,312991651,72849829,239250278,1073152525,7,361664,768021,1472031,2368035,1600036,3456038,3584039,7,33748736,285351765,1138104152,649402137,1129102557,474081831,525605224,1073152270,7,361664,768021,1472031,2368035,1600036,3456038,3584039,3,505093535,34697062,12198439,212992523,7,60736,192021,192024,512029,320035,512039,384040,7,51738240,1672362329,1783199007,128574693,693184742,409955431,168185000,212992271,7,60736,192021,192024,512029,320035,512039,384040,2,6179545,122378461,212992085,7,60736,192021,192024,512029,320035,512039,384040,6,492901464,455262233,864705053,271863459,30998692,45897447,80283777,7,126528,512031,192035,16036,137637,57638,51239,2,229274393,3143396,24577033,7,11648,108825,6431,64035,52836,30437,92838,3,319805849,187383263,12208039,6145089,7,9664,12824,38429,12835,9637,3239,3240,1,89216355,24578198,7,6464,70425,83231,64035,14436,107237,54438,2,83589796,145812453,0,0,9,29175465497,2965394984,11652831395,982235364,1185495332,4127029541,9182431528,18937469287,8918428200,2,1255022272,899420033,8,7915374120,3839956579,11370817507,11561011495,4578773349,5182093671,804178342,1412885032,2,321607488,1177859585,14,10791904611,43055367705,13711058467,30014428708,29159196264,6012118883,11548649316,16691521828,4109388071,17767426344,3514784103,5665282470,5108443623,3014953512,2,734046016,47814209,16,5187585561,6966703652,6451402278,17458030435,5863565156,15019837415,2721851555,708835558,3049371879,1693485349,2042882342,4038150439,664095016,2075617637,3150059943,6579481000,1,576031616,16,36004595224,394257955,1928840740,1156060710,49626912296,8834233959,23156279271,534452452,1698367718,578910439,2087872804,1116338471,2681026856,2167286119,3810896295,12648024616,1,2923457,13,15864342052,18684294696,759154275,15773218662,2171467939,5523454183,3825129704,645257509,1916664102,4498901288,7861672293,579918247,4058696232,2,645902144,369932801,18,630490470,810849829,16828184102,7979746856,1491637849,11748210275,9367500388,8977528422,760911718,8890197987,33643440100,3816466724,22295894309,813738280,8646711655,2572622184,7108020647,5272029736,1,867358273,15,17546728997,22564423257,13647664739,9147336294,8973801443,4717574307,3405408484,1045997797,13313812710,3848141095,1364429096,12458121576,2184587688,487655911,2087311848,1,1176945729,12,6518023704,14732953124,6281631272,8611567203,102438503,13562972131,1463720167,3018574116,5621795112,1945635239,6823950760,1039616552,1,292143233,13,18184615448,4006946340,1261291107,27535251302,1189017571,7577995492,620194023,22644705572,8700631333,19700517159,4364781864,7249922407,8497551847,1,141475585,11,5080057375,9507538469,9523140134,7318501604,6369781990,7403104488,909306148,1001507109,2246736167,664652198,10159606184,1,551506688,13,531650084,7735813734,3299833699,18834982758,2385193188,4705806565,3400759527,2236512488,936970532,9008163173,4237183399,3387480488,2128173543,0,19,5410944536,14365074969,2524370470,18579953252,11543598695,1114511206,31365732319,18311587811,11933509604,16413984741,20046432231,1293424867,1625827558,1445726439,6591531302,704813351,386869544,1861245285,3725375911,1,521309824,17,3963254312,12315706979,9263167332,2195269479,587770020,381253859,5727217893,2251811046,4666669288,4690913574,1367296295,11407329576,11192793448,3141552550,5538290088,1509665255,6566881768,1,244468417,18,28102579737,4005783076,19266385445,16452785702,11055052643,3810765028,2266777829,320411879,2468227304,1022990628,3188656421,855857447,4343666984,3202500965,2566842728,2611083686,114448872,593693224,1,374843008]
private theorem ok_14 : checkLeafNats true 21578 G_37 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,0,0,23,409642,7,8512,64024,51235,25636,115237,12838,76841,7782476,7,127168,3059225,755234,1139236,2227238,166440,896041,960025,7,17216,224025,102431,140835,313637,102438,57640,460835,6,4672,140824,51235,83236,57637,76839,710481,7,45632,137625,227231,102435,6437,64038,48039,149,1,95,2534498,7,178112,204824,217635,128036,230439,38440,460841,9216070,7,40256,2547225,883234,960036,486439,1139240,1792041,4608050,7,262464,12834,204835,352036,889637,934439,755241,166,1,93,4096019,7,12608,806431,268834,793635,595236,556837,473639,1740805,7,86976,38425,179231,89634,140836,76838,268840,2048003,7,113728,38431,12834,281635,467236,172837,217639,288006,7,12352,6425,38434,48036,12839,22440,32041,396810,7,24064,89625,51235,52836,132837,16038,76841,704009,7,47168,115225,108835,107236,155237,137638,25640,672069,7,8384,180825,28834,24038,1639,164840,40041,1100817,7,111424,435231,166435,128037,38438,38439,12840,9676849,7,602432,678424,716835,1651237,729638,1561639,1126440,5376084,7,263744,2028825,1036834,864038,505639,1004840,544041,1792100,7,106432,198425,166434,288038,108839,454440,480041,102412,7,5504,19225,12834,20836,4837,28838,6441,896068,7,89536,275225,115234,96038,6439,211240,160041,28,1927458816,3678126111,2494144546,6586499107,2952933413,2901221414,4187197479,22193329699,28205844005,4345075239,1198974562,12714907238,9863358056,578971811,6078388390,6878116008,5184510121,3164608740,8950012197,12206340390,2717116711,6599162215,14330489254,7068432807,9632169,2995763687,20442102312,24675035689,0,39,45465856,7,45632,137625,227231,102435,6437,64038,48039,7,428375424,126915609,315996450,144892902,123746407,443709544,356924457,294912065,7,262464,12834,204835,352036,889637,934439,755241,7,232429312,78765080,44138594,529919843,820120933,67588198,400912231,114688130,7,106432,198425,166434,288038,108839,454440,480041,7,62138176,50410264,453027929,497775263,117282274,186869990,152033511,498074627,7,127168,3059225,755234,1139236,2227238,166440,896041,7,169963840,161218713,586509347,48201316,497479717,38149350,97444841,26214660,7,8512,64024,51235,25636,115237,12838,76841,7,6804224,411403293,78256610,949922083,1847650853,438380327,1540620201,26218501,7,8512,64024,51235,25636,115237,12838,76841,7,421025216,2989420376,1609624866,1189050339,364875750,487109031,167504489,61440262,7,17216,224025,102431,140835,313637,102438,57640,5,846816483,1367361509,833460774,539655655,538971432,61442055,7,17216,224025,102431,140835,313637,102438,57640,7,686619264,863583640,508476643,291687780,154404837,411836007,359096617,498073672,7,127168,3059225,755234,1139236,2227238,166440,896041,4,148779619,87800932,330511269,2446246,61444105,7,17216,224025,102431,140835,313637,102438,57640,7,451252480,21698210,345798435,311254949,792980838,581861095,479760616,162201858,7,178112,204824,217635,128036,230439,38440,460841,7,390972288,315691229,74322914,105537508,59614053,13277350,169553511,619315329,7,602432,678424,716835,1651237,729638,1561639,1126440,7,240839232,184631587,512480612,211730213,178617254,442242151,173356328,498075658,7,127168,3059225,755234,1139236,2227238,166440,896041,3,137781504,107969320,295706857,999424139,7,509248,2137634,2713635,115237,4800038,396839,1062441,3,427339225,74017634,200313832,999424268,7,509248,2137634,2713635,115237,4800038,396839,1062441,1,250703140,86016524,7,11456,243225,211234,288038,198439,275240,256041,7,268387968,360427672,363803811,365203941,29348262,86121959,5537064,999424077,7,509248,2137634,2713635,115237,4800038,396839,1062441,4,123364514,67865895,129340776,101873321,162202117,7,178112,204824,217635,128036,230439,38440,460841,4,18688034,50491812,101281384,735180009,86016078,7,11456,243225,211234,288038,198439,275240,256041,5,568008089,30329890,567122917,547479910,234927975,86016143,7,11456,243225,211234,288038,198439,275240,256041,5,137442072,81623780,198565349,5316840,482209065,619315719,7,602432,678424,716835,1651237,729638,1561639,1126440,3,226301976,190394087,368942249,26215440,7,8512,64024,51235,25636,115237,12838,76841,7,549795648,4444747679,128146210,1563586083,85900325,850492966,298226791,344064064,7,263744,2028825,1036834,864038,505639,1004840,544041,7,10232896,869954143,13219618,191673443,363061221,142708070,118101991,45466121,7,45632,137625,227231,102435,6437,64038,48039,5,1254996697,442708127,379126950,179748839,41254632,498075793,7,127168,3059225,755234,1139236,2227238,166440,896041,6,307825024,595100953,12991458,443732262,211257703,747694697,498073746,7,127168,3059225,755234,1139236,2227238,166440,896041,5,51355293,327052962,209840102,39141351,291351336,26214483,7,8512,64024,51235,25636,115237,12838,76841,6,1087310809,47049891,100781093,506792230,161285671,152446248,61440148,7,17216,224025,102431,140835,313637,102438,57640,3,1759985049,612189926,213284008,71762069,7,30656,66585,99875,153638,179239,87080,2601,3,1088191385,1382882,56162214,71762445,7,30656,66585,99875,153638,179239,87080,2601,6,1318449629,36913314,102423014,231949607,375732520,453984361,71762190,7,30656,66585,99875,153638,179239,87080,2601,2,210227623,67575400,12493323,7,4416,8034,16035,1637,1638,27239,25641,6,1100549209,1733924255,149000677,446339494,577533351,33555496,12493071,7,4416,8034,16035,1637,1638,27239,25641,5,135650788,36648229,176190375,142088296,577482025,12492885,7,4416,8034,16035,1637,1638,27239,25641,5,600566233,184971044,199297638,206884840,203627753,70453377,7,111424,435231,166435,128037,38438,38439,12840,3,580597785,3281634,88834217,90113033,7,42944,409625,230435,185636,121637,332838,12840,3,5392034,77326119,74245864,265421889,7,427712,704024,256035,531236,633637,614439,691241,3,59179236,41060584,17411433,88474631,7,35392,294424,204835,83236,288037,230438,76840,1,561821033,61442198,7,17216,224025,102431,140835,313637,102438,57640,3,226460003,692387237,439579623,0,0,10,652285475,8765548771,2937809124,22274795749,3296209188,7579371813,2605615526,457959848,828717544,19826326121,0,12,5893236260,1472091689,24654870105,669775463,26009478760,345594022,7125493991,2601953575,22502426921,3777808871,1927928296,42265774697,0,18,2722059812,260916838,1702176361,817514658,3967695017,2436159719,3298830568,10110159140,12087220517,22303529257,2651797861,23312038247,4028672360,4284815782,55413160,5952621031,5019466281,10756356713,0,16,183817830,5383337575,177256040,8677885927,3036567720,271186147,6341552357,2873919718,3821402343,7753648423,4415920487,12066576809,6460168679,9483741736,9096206889,23105596009,0,16,2630972963,10184332841,3298793063,7788369895,1263138984,11042326759,6113335528,7795620073,19993168169,17065994599,7260535144,7811979625,423025062,8894998953,10551982567,36111764073,0,13,13391898148,8496035365,6570059625,2778863843,6312327399,1073031460,6498347303,11344754985,5237164389,550312358,1604434408,98224680,11075132009,0,15,28334581285,8094275111,17896871513,18003576424,10636761064,305723620,9801943333,1414007079,2584775013,2589227368,2270480806,14076492200,15583631785,6538947048,5559228968,0,12,17823901221,1069106727,1494485160,8609650917,5918001382,9915140391,9546565989,260987302,24789785001,5063547367,10912115177,8171190824,0,17,3541149208,18162099748,20928640551,4502447657,517985894,6368516327,7760181480,12023568617,10556148004,21181286695,11747363113,8806746471,3777616232,29971175785,9619261927,11794545129,17433840233,0,15,16252876312,11907778087,23351838297,1141175906,757848291,25965627620,1227401445,11361601767,10400606500,18109368613,652417446,1144089001,7190133223,812571113,7513856553,0,10,9682347555,888825448,374929575,4089759912,1132521699,1287756005,1998293222,3139868964,3792431463,550918696,0,13,24472069736,32236951145,3758823586,4513487016,12010674403,40374544613,4801620198,2650700070,22499191141,11117242726,4605680039,4889287208,8145644073,0,16,10788501027,9764079193,392271458,2528306792,4500969447,1956038818,1850153127,9998858408,188692707,1545660649,6140586279,1905854821,1324505513,2675808743,11976706600,3559438953,0,23,7097652772,3343156773,25507800665,11031696998,19285796456,15523854185,447543458,908679335,5681064104,1488189609,7742163171,2050205924,10507729125,8253892900,14644652325,13654894887,18697640233,1433475433,847366566,2649111015,1449253352,8295111145,11932224040,0,20,15247906339,6260057639,23719601769,7379130536,7606786275,15014123748,20375210213,12600010983,2204563689,9418160420,11090114853,14911052071,14081960293,9367427431,24926189929,458201510,3410557353,5873916391,779110889,5787011625,0]
private theorem ok_15 : checkLeafNats true 21578 G_39 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,0,2,81427746977270638664721,36349215501056086549584,23,384042,3,3904,128009,64017,384076,3,3904,128009,64021,3712025,7,78912,768009,192034,384035,256037,256038,640041,7360035,7,35136,1392017,432035,352036,368039,768040,624041,707281,7,47552,40021,107225,65635,30438,81639,97641,19174421,7,37696,384021,2470434,396838,755239,2995240,2406441,7680098,7,388928,1408017,1088021,64024,832035,640039,128040,198,2,89,93,27776050,7,1452736,3072017,1600034,448035,1024037,64038,3456039,166,1,93,416019,7,1792,24017,48034,56035,48036,40039,72041,7008005,7,350464,208021,352034,328036,312037,1360040,160041,10816003,7,579264,608017,384034,1280035,2048036,736039,992041,7219206,6,244416,473617,678421,729634,1382436,614439,240010,6,12544,104009,16017,24034,24035,24036,2112009,7,143168,512009,224035,248036,104037,240038,192041,34176069,7,384832,2304021,5376025,128035,512036,832039,5696040,3123217,7,343744,64034,128035,12837,12838,217639,576041,65792049,7,3978432,5984017,736035,7232038,9184039,2752040,9376041,60032084,7,2856384,10048021,4736025,4544034,2112038,7488039,3136041,1152100,6,59456,192021,256024,128029,64038,128039,2304012,7,105664,320009,64017,384021,144036,432037,96038,9888068,7,948928,80017,1936021,32035,368036,688039,80040,27,1461608448,4986769417,4186591242,760004629,193355810,936972323,1117061156,3862737571,983200849,4296426594,1292956774,1687929960,1300206697,1689724245,868853095,4429096484,1003955810,4248635234,5728257895,817662120,3553065192,4727609638,7723923879,1635297704,2505550249,1169050087,1803749864,1,209693376,38,45261056,7,47552,40021,107225,65635,30438,81639,97641,7,342813248,201017237,289320797,39475170,100661796,110064550,156588136,1777664065,7,1452736,3072017,1600034,448035,1024037,64038,3456039,6,140509504,196915857,187156322,61514340,103028582,141555305,73728130,6,59456,192021,256024,128029,64038,128039,7,130525120,32551441,86792661,370351010,4184484,148747814,410249576,24577027,3,3904,128009,64021,7,485935424,18242121,590664217,89309538,751222502,47139176,400575145,24576260,3,3904,128009,64017,4,90355800,163517981,1042632229,83204647,24580101,3,3904,128009,64017,7,294132736,2303587338,103667281,1143091997,674877154,756252582,265110185,237568262,7,78912,768009,192034,384035,256037,256038,640041,7,43106176,170857233,383897381,417252902,217980391,72005416,405140905,237570055,7,78912,768009,192034,384035,256037,256038,640041,6,497336320,1307082890,238958545,73334114,458795875,179980775,24576072,3,3904,128009,64021,7,202746752,246950357,313932509,40677858,564665254,176126439,75633384,237572105,7,78912,768009,192034,384035,256037,256038,640041,7,480562816,338550677,244323810,814824934,334782247,175143784,103700009,491520258,7,388928,1408017,1088021,64024,832035,640039,128040,7,263184832,50645961,927987530,41032209,173018786,147454627,236810148,4210688129,7,3978432,5984017,736035,7232038,9184039,2752040,9376041,7,283115392,200860113,58768277,89352098,274359843,164277606,88259431,24578058,3,3904,128009,64021,5,99855872,1056610569,2032558730,279743249,112396200,3358720139,7,1300416,3136017,2496021,8384034,10368035,17280038,1536039,4,571089433,253598055,159016360,241237609,3358720268,7,1300416,3136017,2496021,8384034,10368035,17280038,1536039,5,151976729,5727010,7599907,64041572,165399081,60621324,7,3648,12817,147221,108829,32034,121638,172839,7,157427968,886956425,269571601,17980962,83844262,174088039,91236393,3358720077,7,1300416,3136017,2496021,8384034,10368035,17280038,1536039,6,30542360,171342041,1215726877,204072611,79192551,39556264,491520517,7,388928,1408017,1088021,64024,832035,640039,128040,4,133323082,369462936,13143138,28142948,60620878,7,3648,12817,147221,108829,32034,121638,172839,6,46860821,261593314,200689638,148828199,325510184,151418153,60620943,7,3648,12817,147221,108829,32034,121638,172839,6,152320465,765222168,436284898,553250339,245491430,47981415,4210688519,7,3978432,5984017,736035,7232038,9184039,2752040,9376041,2,181487953,215514275,24577040,3,3904,128009,64017,7,564117888,1057325513,1340555786,878957593,609150051,153297638,969917671,3842048064,7,2856384,10048021,4736025,4544034,2112038,7488039,3136041,7,70313536,13775125,77906909,293955170,312964068,294683110,20134824,45261321,7,47552,40021,107225,65635,30438,81639,97641,6,181901781,792088281,76813218,227018982,10880295,97425704,24578193,3,3904,128009,64021,3,1023775705,224260450,5862246,24576146,3,3904,128009,64021,3,8829986,161753062,6712361,24576083,3,3904,128009,64017,5,2278419018,381180386,1195396899,324498150,460576167,237568148,7,78912,768009,192034,384035,256037,256038,640041,5,271424,426550937,666650595,66061926,390812713,8560640149,7,3545664,3328021,14144035,17024038,21248039,8704040,2240041,2,429313625,156505576,8560640525,7,3545664,3328021,14144035,17024038,21248039,8704040,2240041,5,98649877,747046424,738018077,194393762,239858087,8560640270,7,3545664,3328021,14144035,17024038,21248039,8704040,2240041,2,167052199,29081256,5038080523,7,562752,9152017,7552021,6528034,10176035,3840038,11712039,7,20132864,357828437,108219810,32821283,122518438,422472743,525465641,5038080085,7,562752,9152017,7552021,6528034,10176035,3840038,11712039,7,56875392,246894933,236975321,80265053,175093027,197276135,167027176,199886977,7,343744,64034,128035,12837,12838,217639,576041,4,246698777,60291299,147684260,6212264,165889033,7,67648,656009,208021,480035,192036,288038,240041,2,257174553,21768674,632833089,7,948928,1728017,288021,32035,368036,688039,80040,3,52022361,27785122,249012836,303105031,7,102848,576017,448035,512036,128037,1280038,512041,2,67822168,365260637,237570198,7,78912,768009,192034,384035,256037,256038,640041,3,54575458,506150118,130164199,0,0,10,8138819747,3872807141,3261167846,3547158822,1164941607,11711392101,1145698728,807131561,1449933287,6529526377,1,873455233,12,5657638504,6145193577,10946967395,420362403,10168486,221956265,10638403815,1655380262,3242146087,10161129831,614423015,108030569,2,596879937,1450048,15,7452239396,13942773347,1765336925,376543076,124389603,5889505510,8185780456,1793825001,1916696868,4569373033,4337584550,2072021415,6994225577,3755481575,746629609,1,389120704,17,4333295145,4446963302,2319038307,6703266,15206567,3388098789,10220017895,2570303720,4640594153,11214227751,7194339625,15564683623,16036129129,9568008679,21112306153,364108328,10016950889,2,300636801,316057984,9,17205438054,71485568617,2398828707,10827610281,4219603366,8386537897,3050469863,23730760169,33009347113,2,117120001,74364736,10,17728030237,274036258,15174444893,1204070563,1244477604,4727523559,14398105833,2875873637,17091381609,2730645927,2,839515905,88149696,12,6504785445,18763441703,21556692569,7188362851,15766193768,10842973801,7165102243,3030989030,4726823143,10162444585,4887923175,7570696744,2,69759169,56237120,14,7276586520,57816430169,37478860390,2085660264,17520137833,6349928611,2378336421,312522983,3554396392,5321517351,1092151718,595507624,8447666601,28359208,2,404489729,440840128,14,8562976285,7934465575,3518150246,43270354537,10536478557,566400868,681707747,2055117032,1861015844,4205984103,9394272616,703195558,9970624937,7120956009,2,435432449,405348224,13,2803881511,41700370009,9362900582,12180838243,4941879459,1315010725,2269649065,11018660072,2521143588,1359690087,4435478951,1074370985,2285681127,1,340179201,9,2805323298,3111892519,8975787561,7967029477,1959307494,5251442919,2868250857,475167012,10807613799,2,576964929,244760320,12,9474061863,1633658472,20093597545,2218465443,806885542,1288689833,7348140261,4686424297,574351655,7776205097,11998476645,2471594343,2,629248833,452894656,19,3763238441,8112571993,8140449379,1621931623,988047523,106842280,14385928422,2192218343,8610396392,7715096809,154056999,681011559,2700343656,8133917033,1664940454,1631685031,3134917033,2381036009,844229225,1,260789824,14,3803832999,6527731239,140133929,19142743641,22120863331,25218360934,7613630057,3341064037,7702751395,6663801062,3107633384,2587654436,2794703272,4410509737,2,397467329,316088448,17,2822223394,3704862245,13555037737,5110110055,1862527204,5349746917,4020300006,1133967593,3089492261,1821387046,1672755495,4492618085,470268263,5250017641,1000946152,232188393,165849705,1,331656961]
private theorem ok_16 : checkLeafNats true 21578 G_40 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,0,5,76927065682381390138409,23758554140047837936655,1802684740979041281040,115580977588490836427788,40195952376917635720287,23,55552042,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,870476,7,23232,61465,7711,28194,38438,115239,117800,284185,7,5056,33305,78111,51235,74277,32038,11559,163,2,88,94,384081,7,23104,44823,38425,160031,6434,70435,25638,149,1,95,704098,6,42944,48017,48023,208029,112035,64040,198,2,89,93,1024050,7,38976,64017,64020,256023,128029,128030,64034,166,1,93,147,1,94,3072005,7,138944,396824,1305631,102435,396836,115238,153640,736003,7,36032,32020,64029,96030,64031,80035,96036,358406,7,14016,38425,102429,25630,25634,38436,12840,42240010,7,2528448,2624017,1856020,4416034,4992035,1920037,7296039,6080009,7,377664,624020,1728031,784035,112037,656038,1184039,1536069,7,10048,217624,691231,204835,217636,38438,307240,2784017,7,266752,152020,1264031,80034,392035,72037,184038,720049,7,30208,88020,152023,120024,280031,32035,40038,742484,7,37696,25623,12829,140830,128031,38434,192040,166500,7,9408,12823,41624,28829,28831,3235,32040,793612,7,47424,12831,89634,76836,128038,76839,25640,148548,7,15296,12829,12830,12831,2595,12836,41000,25,1342877713,465039383,2508075037,112607266,1427652643,3391500325,2789917777,8323531865,9748190302,5382911074,5823554662,9975678238,2235962850,3479373284,2191590947,7678522978,8031754086,1582446439,1307563880,4960602022,355162274,921577639,3339901159,3633461606,2542504295,2,81484800,47484609,42,24576256,7,23104,44823,38425,160031,6434,70435,25638,7,250102656,31460820,584526749,65845151,40809762,143894116,124815142,65536065,7,38976,64017,64020,256023,128029,128030,64034,7,101272576,160108753,220259284,139386850,103399011,94123044,7524327,10649730,7,9408,12823,41624,28829,28831,3235,32040,7,107494144,20608209,210857112,141370402,80767652,6602151,67884904,55706627,7,23232,61465,7711,28194,38438,115239,117800,7,297676352,47137497,800432222,146984674,214609571,584160422,141819431,3555328260,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,7,12420416,540036881,155787476,88080471,554466402,344800995,376266918,3555332101,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,7,229066624,639440209,583264599,130844446,482689634,345604259,573792422,18186502,7,5056,33305,78111,51235,74277,32038,11559,6,302779988,142309847,918898015,465726115,345003237,485837286,18188295,7,5056,33305,78111,51235,74277,32038,11559,7,334821632,425206225,1168301143,191292578,48470435,35411300,17866279,55705672,7,23232,61465,7711,28194,38438,115239,117800,7,257354199,791831128,399199266,239924067,170014438,437967847,366629288,18190345,7,5056,33305,78111,51235,74277,32038,11559,7,320790080,180171220,518837207,1826551775,448543266,713260771,886085798,45056258,6,42944,48017,48023,208029,112035,64040,7,191797696,84187729,129589908,243469789,178312994,136770980,11129958,46080129,7,30208,88020,152023,120024,280031,32035,40038,7,200623360,53923025,7133268,72480664,401058078,54429476,2964775,55707658,7,23232,61465,7711,28194,38438,115239,117800,4,226926336,300117012,7865826,55971875,84377739,7,37056,64017,64023,192034,230435,384038,57640,4,783407583,26803366,99535783,67548648,84377868,7,37056,64017,64023,192034,230435,384038,57640,3,130864095,225311715,158951332,9503244,7,448,46103,30749,28191,2594,5158,17960,7,151620032,205845969,173845143,853886302,275570402,311544867,628239782,84377677,7,37056,64017,64023,192034,230435,384038,57640,5,1055444701,54677730,234592867,177473703,49420456,45056517,6,42944,48017,48023,208029,112035,64040,6,434149592,232026909,159890338,121225763,131533991,141211240,9502798,7,448,46103,30749,28191,2594,5158,17960,4,141276887,41255512,271274143,256631334,9502863,7,448,46103,30749,28191,2594,5158,17960,3,77359377,408065304,165156066,46080519,7,30208,88020,152023,120024,280031,32035,40038,3,459846808,156449757,275715365,9503808,7,15296,12829,12830,12831,2595,12836,41000,1,11392806,3555329040,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,5,262226304,2065708254,1251257055,218737891,1193385382,47513664,7,37696,25623,12829,140830,128031,38434,192040,7,52978432,112728532,61558425,273303839,115029282,45593510,43502375,24576521,7,23104,44823,38425,160031,6434,70435,25638,5,725921823,94691363,60407590,230318375,354280040,55707793,7,23232,61465,7711,28194,38438,115239,117800,5,58266240,41207057,529390743,226684770,126557286,55705746,7,23232,61465,7711,28194,38438,115239,117800,5,44261140,416481309,318449055,58152166,25356519,10650122,7,9408,12823,41624,28829,28831,3235,32040,2,14492120,328244061,3555328083,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,3,309403672,2925090,29187047,18186388,7,5056,33305,78111,51235,74277,32038,11559,3,48190239,173553254,86241192,92160149,7,14912,32020,448023,240024,560031,208035,80038,3,188091743,155853283,121609192,92160525,7,14912,32020,448023,240024,560031,208035,80038,7,66339520,809393303,174536025,1076597533,58635938,331258787,3987623,92160270,7,14912,32020,448023,240024,560031,208035,80038,4,137781528,431643295,123017702,83086888,26624523,7,2944,8017,136023,88029,16030,32034,56035,7,145964224,203438615,13756696,209515481,553192030,463986783,370043238,26624271,7,2944,8017,136023,88029,16030,32034,56035,3,113957597,116762210,304690920,26624085,7,2944,8017,136023,88029,16030,32034,56035,3,20370973,301554787,238079720,178178177,7,266752,152020,1264031,80034,392035,72037,184038,3,41025058,11888803,63735652,60621833,7,32064,38425,217631,204835,12837,128038,140839,2,14865305,37686434,61441089,6,92352,80017,32020,48023,240029,48035,2,41870307,10186919,1327105031,7,407104,2304020,1216024,1280035,2368036,5184038,384039,1,174999517,18188438,7,5056,33305,78111,51235,74277,32038,11559,1,296020451,3555329110,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,5,549017693,156664162,335263587,188238503,251583848,0,0,10,1729230376,5672237027,257857763,6367402212,12319017189,2794072358,2040494376,8779385189,10293205480,6002584104,1,267708290,10,7089317410,15643469347,2902464483,2998864038,2917329123,1947175142,10723576101,2403010854,5831412135,838785512,2,641175107,1124368001,14,992024103,8410822184,7023433570,25465464679,237619048,5391169763,2024896740,1335773413,1810282726,4058663143,5212997927,156731814,1157159399,5446761000,4,244742211,437230210,105007104,575027780,13,3866945379,153061347,657574,1264531623,1671076008,1927129317,1205258470,2090436839,3430955240,2398402854,1993206247,10140477928,1771416104,3,9856963,277672192,73843393,11,8264844834,7143986723,4246112099,289548135,26960156639,2248595622,1221601447,216176867,212404452,7916071336,5801298408,3,562962819,22584384,1186076737,9,3532682786,2060728291,168925351,5336119525,411015398,4067526949,45250854,605788648,3533466152,3,42238147,87646721,360637060,12,19462440547,14718756836,3865524199,932591779,3300386982,2169477347,4784548069,5211977960,2316609828,1765570856,1926080999,6347348520,4,597520515,491285762,55984512,61714689,10,6130304995,20408236007,26977417192,5634211,1451854053,3093473511,7352207592,3901929768,2581924263,1306429928,2,51806339,165155652,10,12558140962,10058201059,11501963239,163047587,2129262758,1209268454,110319848,183097636,2282977573,1485797800,4,474474499,147515714,918431297,748651332,10,9325688357,6129928419,10725898468,4702562533,1403291879,2810509604,3960387877,947616166,1221454311,7937940008,3,488714178,178342784,6399617,9,4012316519,1390528678,331954344,689653987,328071396,1607301350,1845721319,220191012,1502583142,2,125943488,132517508,11,3418822175,4222572516,3998660774,1175914663,4059437283,15826630885,967047398,4454349092,1781504296,5834246501,4183947752,2,49776450,171506432,17,16170149407,5835544103,8746997607,13488609128,36802381791,26458208227,18034780133,7820044262,3149404327,3959159011,134424805,3581888742,6467762407,2894551333,3809925414,1382791590,1094945256,3,189537155,141608258,218221312,16,2430920223,2743776802,8095606371,6674364261,2211665895,253933731,742385831,5389986021,3257051367,589261032,5067753765,3120351526,1655978341,299391335,5083552232,2394577448,4,286181635,3835970,99656960,327892932,18,1339504103,12322743839,129349157,8104515110,24104638303,4256946019,6765950823,1956677795,3425405092,1904785576,961829091,7927797988,623347941,3060959526,970447144,9389168998,1999616423,13764876840,1,146754370]
private theorem ok_17 : checkLeafNats true 21578 G_41 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,58511,4,109763630659794500633622,128007302231934119625791,149362331849592977323025,58881173042164916292667,24,55552042,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,31360076,7,560192,3904021,128025,2048034,1792035,3072038,3200039,284185,7,5056,33305,78111,51235,74277,32038,11559,1152035,7,5952,64017,288024,160029,352031,160035,128040,384081,7,23104,44823,38425,160031,6434,70435,25638,149,1,95,144098,6,7872,8012,8017,24027,24029,24035,198,2,89,93,6528050,7,247872,1024017,1760023,1440031,544034,288035,384040,166,1,93,1107219,7,4288,96029,374431,92834,204835,3236,156840,224005,7,9664,8021,32024,96031,8035,24036,8038,2214403,7,120512,268829,384031,38434,352035,230436,217640,31232006,7,1170112,1344021,8128029,2112031,3200034,2048035,3584036,87168010,7,5478464,6208017,8320034,11584035,7168037,13504039,1856040,4787209,7,342336,1113631,704035,243237,640038,716839,499240,197,3,88,89,95,428817,7,42304,38423,188831,60835,38437,12838,16040,60465,7,3008,22039,8216,21023,2595,4646,11304,144084,7,6144,8021,16023,24025,24027,24031,8034,3072100,6,140096,192021,704024,1152027,64035,128036,2624012,7,137664,64012,320021,64036,512037,96038,160039,755313,7,8896,256023,121624,288031,108835,44838,25640,1152068,6,107456,192021,64027,128029,128031,64035,23,1262989337,64163875,1072398375,514552487,674317401,991089763,2977350873,238830941,293741924,647685666,5476857384,1597609570,638445159,2267797341,7822477154,2702432419,2377037991,1102014691,5567625444,1601624295,2458556710,71354663,1275976103,1,144924160,43,24576256,7,23104,44823,38425,160031,6434,70435,25638,7,233892416,172242709,194735768,319753631,11501922,102465894,60563687,417792065,7,247872,1024017,1760023,1440031,544034,288035,384040,7,112164608,443817627,96088223,64782434,102869155,57692838,23699111,196608130,6,140096,192021,704024,1152027,64035,128036,7,115769024,194428309,197560345,67160927,17174947,10133284,102355238,2007041027,7,560192,3904021,128025,2048034,1792035,3072038,3200039,7,315653440,56980691,1287394335,301897314,1083287011,809665766,228157543,3555328260,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,6,178228113,194808279,289131362,157723427,287205670,195451368,3555332101,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,7,184726656,310177041,776651931,226907039,326912994,489802339,450734566,18186502,7,5056,33305,78111,51235,74277,32038,11559,5,87156119,50913314,141737315,421230246,290859944,18188295,7,5056,33305,78111,51235,74277,32038,11559,4,421653440,101960341,1330381527,294696536,2007040072,7,560192,3904021,128025,2048034,1792035,3072038,3200039,6,938996874,97862485,347658905,51506210,352878182,26408615,18190345,7,5056,33305,78111,51235,74277,32038,11559,7,296386688,173906069,1106557655,29072728,268940057,129919010,258248614,9216258,6,7872,8012,8017,24027,24029,24035,7,150229312,169889612,35947537,210431195,179085858,48323747,177126436,3866753,7,3008,22039,8216,21023,2595,4646,11304,7,172859904,344613130,165178449,204487059,215323288,102853147,261200287,2007042058,7,560192,3904021,128025,2048034,1792035,3072038,3200039,7,221769088,137363916,48352531,102306530,487220259,188075174,103247399,204800139,7,84288,96012,64017,256023,480034,576035,960038,5,896856927,90914531,43952804,35368742,1878311,204800268,7,84288,96012,64017,256023,480034,576035,960038,3,54585635,7607911,222936296,8716,1,91,7,154534464,303494481,658728095,318100706,433040035,415630438,155948008,204800077,7,84288,96012,64017,256023,480034,576035,960038,5,140685080,263906009,1057008733,133738851,181774183,9216517,6,7872,8012,8017,24027,24029,24035,5,532893720,2099549,153172706,12089571,182524455,8270,1,91,5,187958743,511668895,153659363,380035686,89004136,8335,1,91,5,188488721,248707544,192553890,907043,3244582,3867143,7,3008,22039,8216,21023,2595,4646,11304,4,208610193,6869730,12956515,145599848,73729088,6,107456,192021,64027,128029,128031,64035,4,33214877,245990815,16125412,318330216,3555329040,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,6,371080640,1019654239,325929058,725785635,395763110,42479783,9216064,7,6144,8021,16023,24025,24027,24031,8034,7,8303168,156692817,430576277,240122711,83618978,6618915,32218918,24576521,7,23104,44823,38425,160031,6434,70435,25638,5,68949,428090073,393033887,73912614,114967399,2007042193,7,560192,3904021,128025,2048034,1792035,3072038,3200039,3,15191680,798787675,249270690,2007040146,7,560192,3904021,128025,2048034,1792035,3072038,3200039,4,95871377,348287839,117516518,166068519,196608522,6,140096,192021,704024,1152027,64035,128036,3,73673944,258883869,33420199,3555328083,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,4,922677578,78739729,180337122,372023971,18186388,7,5056,33305,78111,51235,74277,32038,11559,3,689577119,264813091,624405350,48332949,7,8896,256023,121624,288031,108835,44838,25640,4,481078943,35274466,215659043,57847912,48333325,7,8896,256023,121624,288031,108835,44838,25640,7,20503104,254660812,294093651,1117537431,438894429,645346,111124195,48333070,7,8896,256023,121624,288031,108835,44838,25640,4,154881368,346836767,6336163,6156838,3146251,7,5457,4183,12699,989,5023,4130,8675,7,121528192,453899161,291831771,1113939423,138841634,329185827,400141222,3145999,7,5457,4183,12699,989,5023,4130,8675,4,43191114,148875101,90278562,66384675,3145813,7,5457,4183,12699,989,5023,4130,8675,5,262415434,198931480,87967778,271774051,118649382,27445377,7,42304,38423,188831,60835,38437,12838,16040,5,630154009,112577439,4884387,31522212,77710568,60621833,7,32064,38425,217631,204835,12837,128038,140839,3,149636569,226553183,12017442,73729089,6,107456,192017,64027,128029,128031,64035,3,61753827,77296359,378855720,383386631,7,183104,550424,409635,320036,1497638,76839,921640,1,44316893,1998848534,7,1170112,1344021,8128029,2112031,3200034,2048035,3584036,2,90326175,181354216,18188439,7,5056,33305,78111,51235,74277,32038,11559,6,147443415,380087839,81233378,334850979,93500710,334700776,3555329111,7,789696,9792017,2496034,4032035,3264037,4544038,4608039,4,23361472,181264663,36307557,32459814,0,0,9,11204867939,14370326499,600324258,545155235,6913480872,13747226856,7876856102,7005596008,7957125672,1,346549825,9,7095084579,1428194918,397605030,3425691875,102652198,10303859111,2128112040,407656935,1694403112,2,25050432,789504642,12,360265059,4379358759,4514051624,7613240931,283162467,6017202023,1307195240,1580886178,6357051623,622373159,1498007974,9416124904,2,198722371,678426689,13,4224316903,4926846440,39393123,1897437160,6221658275,6954010790,3704944808,2190866661,7346821350,5259135207,10560543143,2048895400,14864001576,4,7492544,98964099,156384706,574944961,9,589682210,3957970471,5484181351,7976023912,33175484383,1572337830,2174605480,290425059,7267453160,2,135065664,570111490,7,2624087586,1588971107,1666246627,63039651,4495198440,7783913896,11509647912,2,251680899,14478338,14,12058576422,10527651417,5615191647,8127587940,10138064742,1803229155,4702545892,5463005159,1659463846,4198918312,4939610339,3584522470,3059571175,28658216,2,595584384,83803138,10,3494032930,6350669414,6283155304,6620858339,12076451815,3787753635,2789927080,3576895718,3371903207,4377647527,3,7927232,175617219,487211138,9,5829727778,5906265640,407123939,171194531,1259497639,566417638,5763881256,510888295,1331046824,4,45024512,305255811,301275202,18173761,10,4801664872,5852911587,2498492643,1622423782,5199067367,432740584,3752937894,809216423,562424295,10002786856,3,110986819,24222722,268740609,9,2536502818,388069540,1041463464,1798142179,6778882280,632732070,4615678375,6520715688,13175401000,2,271965315,34833537,11,6378685977,2322314852,6266574687,1097926631,5310998691,3384400038,3730798819,6504483046,5855324392,441330152,12064913960,3,78482944,38726147,155391681,15,4853499367,4425709095,1027188322,55197013983,629667810,29739198435,21939136488,2074060964,5010254051,213022950,5325854951,11531528424,585558312,8935573928,1857473064,3,34818051,1934850,173060289,15,2687141351,3087504930,3947447848,1818842726,3814787235,55617702,817895591,10157127848,4350138595,3390503140,1904748775,6900037864,1592572198,4842199463,4239526376,3,139533504,21576131,275543170,15,4520166887,31949284889,6105949733,2250323494,684255395,3853125799,1820473512,745736420,2343110887,3397679336,1971480870,3829324198,1408280999,11838675368,8519744040,2,100998784,16711937]
private theorem ok_18 : checkLeafNats true 21578 G_42 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,0,3,43775874760132056368207,41642156089943921634472,110653560455463648373798,23,5802,6,128,2264,675,356,997,999,384076,3,3904,128009,64021,384025,3,3904,128009,64013,32256035,7,129088,4096013,19520024,1664035,2752037,6720038,1152040,3360081,7,187776,473613,318421,494435,14436,4838,268840,149,1,95,29440098,7,1845312,704021,6784023,10560024,1984035,4480038,1920039,27392070,7,119872,3904021,320023,3456024,5760038,832039,320040,4249650,7,234304,1395224,640035,908837,550438,588839,742440,148518,7,192,56344,23076,2597,10278,25639,23080,32256019,7,129088,4096013,3392024,1664035,2752037,6720038,1152040,8448005,7,285504,1152013,896021,1472024,1504036,224037,768040,576003,7,29632,64013,128024,32035,48036,16037,96038,52736006,7,2391232,1664021,3520024,10432036,4032038,7936039,5504040,576010,7,37184,96009,32024,64035,80036,48037,96039,307209,7,15296,128009,51213,12821,64024,12835,25636,197,3,88,89,95,33792017,7,3333568,5376013,448024,896035,832036,576038,1920040,268849,6,14144,32013,83224,25635,32037,38440,7910484,7,386112,396813,947221,998425,115238,652839,998440,768012,6,35776,128009,128021,64024,32036,160037,14592068,7,1428928,2496021,448024,320035,256036,384038,768040,13696100,7,723264,1728021,1152023,4224024,192038,256039,1152040,26,1912049664,409788429,352342051,6539489317,1595252774,368853031,900296744,6903997030,2198635365,2273252198,512676712,13228864408,5941790051,7139558948,5237790246,11314767399,8056940072,7686105316,4706384102,1998674152,1207560487,1342122343,6844086695,3223673256,2721855976,493619752,2,210678080,290965121,39,215040256,7,187776,473613,318421,494435,14436,4838,268840,7,327515904,76592265,233885325,366146328,475329060,219171367,393497576,271974465,7,234304,1395224,640035,908837,550438,588839,742440,7,234446464,483148045,1147834008,349901541,197178150,173813223,84253800,876544130,7,723264,1728021,1152023,4224024,192038,256039,1152040,7,39667136,775742857,265643085,617792280,477079524,498158887,527453416,24577027,3,3904,128009,64021,7,175825920,1049156233,39521677,51038741,166534167,187064920,73125990,368900,6,128,2264,675,356,997,999,6,693052504,579074851,1732311269,508121830,556618215,659190568,372741,6,128,2264,675,356,997,999,7,446255168,781485769,56032077,2325256088,109180644,1644844967,874141352,24576262,3,3904,128009,64013,5,517972557,171388046,1320883992,941873957,29771112,24578055,3,3904,128009,64013,7,496959744,655209485,2365779736,426342371,372739046,930007335,317403432,24576072,3,3904,128009,64021,3,153381781,747713816,256069607,24580105,3,3904,128009,64013,7,289731968,287134925,3774701774,1253141208,803385061,228982887,787104104,1884160258,7,1845312,704021,6784023,10560024,1984035,4480038,1920039,7,352737920,80856661,292000536,1024863007,248366756,97797158,433901927,17203329,6,14144,32013,83224,25635,32037,38440,7,162390336,1630229769,215374477,68822680,1193188,596551654,397002728,24578058,3,3904,128009,64021,4,229863424,105600973,14901027,107318055,8192139,3,1856,64009,64023,5,630359321,557847391,197164963,71046884,263162536,8192268,3,1856,64009,64023,2,20845529,251923108,212992524,7,16704,320021,627223,332824,102437,140839,422440,7,170786560,781161865,351290189,582927000,131027939,335711719,164285224,8192077,3,1856,64009,64023,5,987319768,30885081,300576870,192329319,140497000,1884160517,7,1845312,704021,6784023,10560024,1984035,4480038,1920039,4,369387864,338467545,66601958,102319591,212992078,7,16704,320021,627223,332824,102437,140839,422440,6,303498893,255854734,311522840,128934627,74496101,285407464,212992143,7,16704,320021,627223,332824,102437,140839,422440,5,745565464,163498275,10422628,43192998,315484839,17203719,6,14144,32013,83224,25635,32037,38440,5,604715608,49196195,236383398,241757671,98632552,369680,6,128,2264,675,356,997,999,7,527723584,307208969,627688653,294647886,724237911,227198808,840887907,506265664,7,386112,396813,947221,998425,115238,652839,998440,7,78040896,20315853,391353749,44490852,756510501,127654,99884520,215040521,7,187776,473613,318421,494435,14436,4838,268840,2,188803150,337981017,24578193,3,3904,128009,64021,7,234555584,532518025,67771733,369777624,65778980,356080423,64182952,24576146,3,3904,128009,64021,3,566179278,128296614,369572072,876544522,7,723264,1728021,1152023,4224024,192038,256039,1152040,3,289997336,47897446,176752103,368723,6,128,2264,675,356,997,999,6,2451176472,1512928025,331102499,137451878,691970215,97150760,737280148,7,102336,1600013,512021,2112023,2880024,1152035,960040,5,192551502,991739160,920380889,90823715,108408103,737280525,7,102336,1600013,512021,2112023,2880024,1152035,960040,7,58586176,89538581,890480664,48832227,244976422,230209959,287773480,737280270,7,102336,1600013,512021,2112023,2880024,1152035,960040,2,12799780,172076328,33997323,7,11584,112024,92835,9637,32038,96039,86440,7,91025101,522010318,139766680,492074271,90666851,57504420,383783912,33997071,7,11584,112024,92835,9637,32038,96039,86440,5,499466584,25163363,237122214,141729511,195313320,33996884,7,11584,112024,92835,9637,32038,96039,86440,5,36502869,397805336,949871321,30120550,161873448,2162690177,7,3333568,5376013,448024,896035,832036,576038,1920040,2,212853720,192110692,108790849,7,176832,816664,148515,227877,263718,153639,138280,3,182189785,28847652,31235112,24578197,3,3904,128009,64013,4,1122105225,127619352,707933795,536992104,2064386049,7,129088,4096013,3392024,1664035,2752037,6720038,1152040,3,118842009,341514019,171530470,24576150,3,3904,128009,64013,2,945592142,306546391,0,0,7,4997245156,217794790,11597613287,1057671400,1999845669,1150462375,2964728295,1,711219008,8,20536628760,799815206,22340089383,7631697512,2315856103,6283794789,5371136423,533178855,3,354510528,265294338,114781889,16,11501786467,18578355736,9933375011,26034148900,14427444774,29980816935,4492707431,273291496,15746988326,655550759,4310739301,4545001832,1576204710,14545398183,2927020456,7299197480,1,922246400,14,3755857251,11480253976,25300473369,2184033831,3832322021,4216182758,2886211560,12657625316,304462053,12464449767,2640586984,2909792552,4219341160,5951060392,1,713800128,13,210715496,135242208792,2531665443,16997963302,112027874855,19611068005,32291145704,3104123111,15130405096,7645714725,5251889446,18813098344,26695166439,1,19337728,12,43574879768,20625950246,13911623207,3207300648,3715475048,1436911844,1084455142,7846836455,1069045992,1728256295,4661410149,6210873767,1,588526592,17,2239808867,35956041240,8962700835,9212724774,45839214119,7284749864,25048950371,23161870308,5645248740,9094367462,4362721511,4979284260,3794852133,7292025128,15553395046,9749109223,1741961768,0,14,16001603108,27039413797,3855210022,7600789031,20614137384,9459398884,1765497064,2819688744,9154537830,7635868007,3545520488,4146952614,10136398248,456849896,2,327472384,130907329,15,170618529304,101865682470,63440029223,20740818472,2334799461,7313635557,15918893288,2171382054,7382452519,2061281576,22525118824,16439757222,3039021479,7603763687,1489279528,1,759994306,9,1730143784,252380774,4987967459,875653094,5025003748,3308370152,17615140,1960069608,9610598952,1,267329536,14,17187001881,104544298527,23814932003,12126664232,16758572648,28933883879,4960643300,1085970661,14865135847,141326568,7068559654,2642200871,7290501478,10758478312,2,223254144,1323551041,9,6432163367,7828756008,450013155,9626601700,7696287973,6102010087,10609035496,2129901862,6429436392,2,971322688,1143682753,15,21623997347,973682019,22146029080,35136779801,8712607267,14351201831,2231604835,5595924070,19207784,6894016485,4406753256,3300452645,1066735912,163424678,1968839143,3,349895232,117063938,252495361,18,21972968984,90801701,30529254950,16636347943,8981632552,5236520547,905750755,2227366116,11350218982,5441792231,6614735141,1817430312,9830791526,6576396710,4744014247,6785423784,1569077735,4019448296,1,400940993,16,2027664921,7134393887,9370179107,10786641444,12051445285,7789115366,1391159272,16789502180,10515331303,5013047528,9302632741,3218155816,8613345637,14559205734,726210984,529820135,2,485023744,1700673]
private theorem ok_19 : checkLeafNats true 21578 G_45 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,109109,4,39863945666906022177814,32540925177545615856964,98319979539637832041622,90872772418461390568483,22,2624042,7,53952,192020,736024,64029,64037,352039,192040,384076,3,3904,128009,64021,384025,3,3904,128009,64013,672035,7,1472,72020,272024,144031,40035,8036,72038,144081,6,7872,8013,8016,24027,24031,24035,149,1,95,3200098,7,193088,96021,416023,320024,1120029,576035,160039,8448070,7,23488,1216021,64024,1280029,320035,1280038,128039,448050,7,17344,64020,64023,64027,64029,32038,32039,166,1,93,10368019,7,13632,896013,704020,192027,768031,192035,1728038,6528005,7,265664,384016,1280024,192027,2112031,64035,704036,1344003,7,68416,96020,64024,192031,128035,160036,96038,4864006,7,195264,448021,1088029,64031,160036,480037,704038,5824010,7,409472,192020,216036,136037,144038,640039,704040,337929,7,19776,40973,30736,94744,1316,21797,46120,197,3,88,89,95,3456017,6,328128,320013,128020,192027,768031,192035,6912049,7,238272,896013,704020,1728024,1920027,768031,192035,7872084,6,308928,928016,160021,2496027,672038,480039,2112012,7,101184,32016,384021,256024,32036,544037,96040,3763268,7,344256,51216,473621,806427,115235,230436,76838,26,1212805144,1418473508,2569252901,2448347174,3179410253,7488525144,3327767397,200835942,4318262296,1743053860,1385169958,3461756196,15366739430,11777533469,2511312422,1291699940,4732290917,6253873380,148334822,1689417959,583223528,2841278759,4675668327,519911784,3013683622,31771176,0,38,9216256,6,7872,8013,8016,24027,24031,24035,7,248246592,38776077,191085848,489809567,163575908,48394598,3218663,28672065,7,17344,64020,64023,64027,64029,32038,32039,7,153632768,417463821,173213336,643031901,36206054,139876007,21663208,196608130,6,140096,192021,704024,1152027,64035,128036,7,20466816,3081877,227886488,891247967,41406372,18417254,330691623,24577027,3,3904,128009,64021,7,99990336,14675213,289944592,621325207,96715800,197409443,194064872,167936260,7,53952,192020,736024,64029,64037,352039,192040,6,552203543,265528157,111367007,826024485,537503206,211343655,167940101,7,53952,192020,736024,64029,64037,352039,192040,7,193507648,127954381,281138836,910865688,1411189787,118031588,743682279,24576262,3,3904,128009,64013,5,360554061,143594071,1153227416,768858335,392125221,24578055,3,3904,128009,64013,7,329886912,547128212,1487642519,932926749,239577574,179361703,17391464,24576072,3,3904,128009,64021,4,206943061,338784600,9229732,47186791,24580105,3,3904,128009,64013,7,16492096,1478547789,727831696,2787463704,1694295451,456632484,1253224103,204800258,7,193088,96021,416023,320024,1120029,576035,160039,7,261322112,83649493,500893208,526003999,283800548,132279398,199545127,442368129,7,238272,896013,704020,1728024,1920027,768031,192035,5,173153536,597919135,155014948,136641317,51467944,24578058,3,3904,128009,64021,5,160022976,149101325,11212187,30808611,154210022,8192139,3,1856,64009,64023,6,46956621,505600590,14014553,934318367,156719587,20369063,8192268,3,1856,64009,64023,6,48061080,58384419,133234980,109335717,40384742,128634600,8716,1,91,7,195759424,356168589,106437776,791061976,28741595,36313379,359194023,8192077,3,1856,64009,64023,6,165453333,867498520,189043867,143103837,327764582,173741479,204800517,7,193088,96021,416023,320024,1120029,576035,160039,6,36229397,1134605592,74727257,185464998,489146343,18766504,8270,1,91,5,277803405,246410894,501535255,180503512,71797157,8335,1,91,5,140604311,700189272,35694307,59318245,312088359,442368519,7,238272,896013,704020,1728024,1920027,768031,192035,4,46078615,1021672792,290544998,290982119,167937040,7,53952,192020,736024,64029,64037,352039,192040,7,398194688,758853581,73822928,1535040919,1116352792,263030371,256991590,503808064,6,308928,928016,160021,2496027,672038,480039,7,701236425,42978381,230730640,1180910045,253754783,17690214,48401767,9216521,6,7872,8013,8016,24027,24031,24035,4,12701645,520956046,69938271,25803557,24578193,3,3904,128009,64021,3,162862080,897650072,481301607,24576146,3,3904,128009,64021,6,37458517,922360735,140812132,30614822,126685223,81107816,196608522,6,140096,192021,704024,1152027,64035,128036,5,108492056,45982181,47016870,6768999,9290408,167936083,7,53952,192020,736024,64029,64037,352039,192040,6,774013720,386949273,290497827,36653542,327705959,32759144,442368148,7,2496,1024013,64020,1728024,2688027,384031,960035,5,107420629,80687639,131595481,96456483,53065383,442368525,7,2496,1024013,64020,1728024,2688027,384031,960035,7,38438080,250178253,892920728,978604827,125592163,338289766,59382247,442368270,7,2496,1024013,64020,1728024,2688027,384031,960035,1,16227480,174080523,7,28224,64020,1056023,400029,176035,240038,160039,7,112764240,31203221,666666263,130115929,1747770591,339435363,133462630,174080271,7,28224,64020,1056023,400029,176035,240038,160039,4,188209623,241920861,15656998,76926695,174080084,7,28224,64020,1056023,400029,176035,240038,160039,6,221897429,107265175,603491160,95613859,59989478,114700583,221186177,6,328128,320013,128020,192027,768031,192035,3,51930265,109788643,14994470,204801089,7,309184,224020,96023,320024,1120029,256035,160039,5,216455384,49857699,48410468,93863910,32357608,24578197,3,3904,128009,64013,6,728094734,206583639,132240600,370559011,87882021,71492904,663554049,7,13632,896013,704020,192027,768031,192035,1728038,3,8594339,138121254,101127528,0,0,10,3813872550,1557485411,15193839587,1793186021,2155550951,4841978152,149862,99285352,4706687399,1343789608,1,477813568,7,2872583704,13617464870,5910578727,7743010783,4689553381,7696959845,14318971238,3,175221376,38155137,148149570,13,134944099,23778715160,7560750629,24249021990,11894224424,26691434469,4532951271,113608996,8139925798,5069007205,12225010087,3732429288,1794832936,2,320275904,271502979,11,512361827,1454327272,2557851174,6377641512,7375504999,36202002399,21182441443,10417960933,4149442788,1355593959,3138144744,3,98053571,310889153,22238978,15,1898063208,41085322776,9936840230,35234068007,17224492584,5285619679,7295481829,1428556005,120703207,4200511782,170334504,3738794342,452299176,3931924968,1093679656,3,396506304,217812227,855916994,7,5255874024,7630661144,9824880157,3892885029,10543953447,50071527,520042727,1,106939841,11,112981347,23380862424,2535933464,15055410725,12794263139,3099158504,1175496935,4763814181,760957285,6115932518,1313638822,1,1011313090,14,2150618472,26305091096,1322243620,34645136933,20868294182,6473180761,2982172518,7522625507,5599356902,5076285668,3293325669,10349881702,1399875943,5808347624,3,491072,365155523,162091201,12,800572776,74154227224,45508376102,32644232743,1951852136,3729143781,3637352677,174328039,1986980134,4669528486,5193480616,6808193512,3,110530944,485015299,567873090,8,31077226008,2782438949,4032296488,3110619112,187226404,1354164520,1679202661,69290408,1,242189760,12,24208807455,14516897315,1007527460,13154661925,16169715238,4787033640,7776675814,7241967591,4900448232,27166948,4712237350,4283255206,2,25208128,690546817,9,2933773800,1190540835,13207815719,13782312803,2749044584,6969542630,1785018596,7203092904,241523176,3,166274048,759178625,567242114,12,421540703,4147676644,3903755752,18566047256,842921507,9767790119,9356879400,19630602213,1383917796,2861906215,2799081832,6399691240,3,212733827,192210561,1005346498,18,2761024360,2360706342,12439791078,5355746792,18680579608,125765145,2775234083,18973951526,8465511975,1697786084,2684016870,8394848487,587155688,3564624229,3306277222,2371504487,2264578408,7415429542,2,53486339,217943746,16,12437414758,4777588196,6463964648,8142231064,42090092063,15047558691,2341246500,21930800677,5032977958,2530604647,9538094947,17036662758,9673156836,11288922405,4914669925,199084392,3,48616192,182363265,60107266]
private theorem ok_20 : checkLeafNats true 21578 G_46 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,67445,0,24,614442,7,12096,128009,140824,25635,19236,70437,76841,384076,3,3904,128009,64021,2496025,7,35392,256009,704014,288035,640037,160039,64040,2278435,7,34368,12835,28836,304037,57638,857639,614441,896081,5,56384,192014,192031,128035,64040,149,1,95,4249698,7,282944,320021,294424,192035,640039,153640,1049641,2816070,7,11584,416021,179224,108829,518438,19240,70441,3148850,7,183616,268829,473637,140838,204839,358440,499241,166,1,93,5222419,7,46912,691231,576035,1049637,947238,320039,243240,1024005,7,46272,64021,64029,192031,64036,64037,128039,569603,7,33472,48035,36836,72037,73638,83239,25641,30208006,7,1274688,1216021,5696029,448031,1920034,2560036,2048038,9024010,7,531136,3424009,480034,736035,1024036,352037,768041,448009,7,27712,192009,32014,32035,16036,48037,64039,13888069,7,122944,1568021,864025,928031,512038,2336039,32040,12544017,7,1270848,384014,3968031,1600035,1792037,448039,576040,1356849,7,83264,140824,38435,294437,192039,204840,25641,6272084,7,301504,320014,768021,256025,512031,480034,608040,144100,6,7232,24021,40024,16029,8037,16040,768012,6,35776,128009,128021,64024,32036,160037,13056113,7,297024,2816009,640024,448035,128037,1344039,2496040,19456068,7,1891776,3392021,704029,64031,768036,256038,1152040,28,1889701888,1019539491,3872407589,841449510,4028293159,1071079464,5926387753,4237521509,5028115046,4405392029,19315573656,4814193575,2783011753,4669277525,3745187174,735630697,4241245730,3441833507,2454599206,1947494242,6322595688,1337948325,2474412262,1449097640,521054695,12114472,830016041,102808169,0,42,57344256,5,56384,192014,192031,128035,64040,7,354649792,469887566,597723416,326915554,60220964,49559205,166111335,201523265,7,183616,268829,473637,140838,204839,358440,499241,7,209397568,689612120,334064803,1010812453,14603303,235359912,186718633,9216130,6,7232,24021,40024,16029,8037,16040,7,106013568,188662665,222860554,31018261,258542946,92869412,111223462,24577027,3,3904,128009,64021,7,225499136,402527497,561221514,1787485582,180046179,127897000,208855209,39321860,7,12096,128009,140824,25635,19236,70437,76841,5,64531811,1265886309,437224679,248913192,1142220649,39325701,7,12096,128009,140824,25635,19236,70437,76841,7,292257408,1021815369,1360449240,539573666,554541861,400819496,434598569,159744262,7,35392,256009,704014,288035,640037,160039,64040,5,183057496,418493923,1407587109,387468135,360553448,159746055,7,35392,256009,704014,288035,640037,160039,64040,4,665942848,405256842,536757336,84659945,24576072,3,3904,128009,64021,6,189524169,699079445,55315672,124924197,167030184,268414569,159748105,7,35392,256009,704014,288035,640037,160039,64040,7,321603392,2166259086,1101337688,370414946,463594213,137142311,603509096,271974658,7,282944,320021,294424,192035,640039,153640,1049641,7,320718784,807971480,347083106,160500518,211835367,66287144,67806825,86835329,7,83264,140824,38435,294437,192039,204840,25641,5,277108352,28721698,345435750,11444648,217588457,24578058,3,3904,128009,64021,7,183900416,532627913,41904970,70835352,35361058,37713512,73231657,176128139,7,44096,2144009,160021,256024,32037,640040,160041,5,370736025,564831071,17362854,175801127,72678248,176128268,7,44096,2144009,160021,256024,32037,640040,160041,2,49459171,154702118,18432524,7,256,48021,60824,12829,14434,35237,56040,7,161477888,95219145,482338766,207289571,516248997,182301992,145525545,176128077,7,44096,2144009,160021,256024,32037,640040,160041,5,133419157,497401176,349023389,188712294,76245353,271974917,7,282944,320021,294424,192035,640039,153640,1049641,4,132409813,779449176,38780388,422683753,18432078,7,256,48021,60824,12829,14434,35237,56040,7,24806336,856720201,3335704,434121247,112753061,300302055,265039272,18432143,7,256,48021,60824,12829,14434,35237,56040,6,116742933,820035096,85907682,141269413,52017768,249957737,86835719,7,83264,140824,38435,294437,192039,204840,25641,5,301709272,123525853,80585958,188209639,604768745,1245185088,7,1891776,3392021,704029,64031,768036,256038,1152040,2,32599517,7690527,39322640,7,12096,128009,140824,25635,19236,70437,76841,7,605787712,712452686,1355551327,866109859,303479269,153885862,459469032,401408064,7,301504,320014,768021,256025,512031,480034,608040,7,65498944,630144925,188653797,86296614,216706087,112633960,102592489,57344521,5,56384,192014,192031,128035,64040,4,621238094,70716565,355530457,56116008,24578193,3,3904,128009,64021,5,207435200,570781720,53202146,145990248,290043369,24576146,3,3904,128009,64021,2,434636709,102400807,9216522,6,7232,24021,40024,16029,8037,16040,1,467662168,39321683,7,12096,128009,140824,25635,19236,70437,76841,7,49830208,394906953,526513301,201548824,424957027,110509800,393021801,159744148,7,35392,256009,704014,288035,640037,160039,64040,4,1846337737,250172259,193453349,200719015,835584149,7,297024,2816009,640024,448035,128037,1344039,2496040,3,93627541,121280473,89844966,835584525,7,297024,2816009,640024,448035,128037,1344039,2496040,5,100865941,702149784,507423709,138913378,282769384,835584270,7,297024,2816009,640024,448035,128037,1344039,2496040,3,83508966,229764455,131289000,185139723,7,67392,64021,76835,76838,12839,358440,422441,6,857784462,326543705,862704863,406101285,173609831,484354344,185139471,7,67392,64021,76835,76838,12839,358440,422441,5,204408088,37305885,176323558,35114279,114196072,185139285,7,67392,64021,76835,76838,12839,358440,422441,5,300867157,706201048,757432985,135288870,121744233,802818177,7,1270848,384014,3968031,1600035,1792037,448039,576040,3,51091861,201484505,87503268,98305033,6,33472,704009,192014,64021,192035,192039,2,219969958,66176168,167117889,7,278336,102424,294429,166437,422439,25640,576041,3,47660772,100298918,354014823,1933312534,7,1274688,1216021,5696029,448031,1920034,2560036,2048038,1,18862568,159746199,7,35392,256009,704014,288035,640037,160039,64040,5,352161097,597119256,52917667,223315495,719878440,334235649,7,46912,691231,576035,1049637,947238,320039,243240,3,66506581,306185689,167433062,0,0,11,266524263,4202035427,22520334565,1084139750,9142597863,18060728677,12302817639,1162234278,4887771559,8211196392,5861476969,0,8,24655042072,40032884265,424474216,1374017767,2643515749,962787688,8143321512,9273281129,0,16,26756437,4667168102,9316587032,1569195556,3815532388,25237751654,3467847907,7863986405,3254925606,7502551337,27871521125,12320045415,13878192488,1127774630,11683539431,7063898664,0,18,5916673365,6166935064,5439383144,2876692454,7004493799,655227107,8200263909,1356761320,3406272745,12911659365,10835732838,5536069991,8368286056,2175449510,15441725863,3004033448,2507905511,8836618728,0,16,44740089368,11873637929,34746828391,12058429032,3231803366,112589029,2908420328,10507008358,27652503911,28986255720,13932018087,9172982184,9571428839,25016150504,9780578856,8374798953,0,13,268665446,15092598296,6867547677,10759181860,2882532968,6518978787,28240558309,5842835687,168081640,28737141093,1817299302,17772992871,2505468392,0,14,2724484648,27634546265,2565412838,1263962339,235636968,3165075749,9645717862,7365142887,12498368873,8064797094,19900225959,4386060775,6303599145,11128416873,0,16,11655652888,11077236253,15851390501,9033180713,5413426777,2022164324,12962518886,1573497064,1096116520,975538533,2898762087,13235378537,4542548391,2707888552,10373347817,11790776937,0,13,4127127064,37927147037,8016778788,7452079654,24518661673,6310942566,1063360741,524765481,92277097,6636153254,1009240551,1006795240,5535677033,0,12,15921104473,9945172197,4965189863,8717125989,7832619366,2600724841,6361762214,12329753063,33159780841,6906415656,811440681,16802724457,0,6,2764383779,8170989094,8479701219,18586110181,2269370599,120039720,0,13,6307464102,923555428,4557960806,1898502371,12853917925,10777966823,7702812905,11131709797,4414826854,19973806439,1310214504,3077597607,5440535015,0,18,8154850648,1480263017,14502438424,4629665321,3309114981,16790988391,44182546399,4933855206,1953638566,3221158115,11631569125,6184147175,17077377381,26943441255,3667806568,4503275942,10927770087,9503316456,0,19,38294888,2132342306,2661353064,15498114909,4991842151,2231801831,3546286307,858274021,5840054565,2454952231,2592672040,792324453,1168124262,2510866793,1125972390,11428452775,658676136,7995656617,1476835815,0,20,28725900825,7854134824,9598432873,2063001827,15364798693,1679272166,22885796071,16866994409,3117119781,697186600,18374629733,1012582758,50614942055,37167909225,1575430566,1433008551,5464345000,10289351143,4778129896,7880157673,0]
private theorem ok_21 : checkLeafNats true 21578 G_49 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,0,65007,0,24,384042,3,3904,128009,64017,384076,3,3904,128009,64021,448025,7,8384,96009,16034,64035,96037,16040,64041,20736035,7,132032,3264017,576035,1600037,1472038,4096039,448040,76881,5,5312,6434,12835,6440,12841,68245,7,1117,12258,3173,486,14311,2344,6953,44544098,7,2278464,8608017,5600021,3936035,1152038,864039,3264040,2105158,7,110481,353237,984,46493,371750,15207,23272,28160050,7,1430464,3648017,1216034,64035,2368037,1472038,3456040,166,1,93,2887699,7,31808,253475,640037,634918,171559,202280,138281,23808005,7,1187264,128021,3392029,1408034,1344036,2496039,3008041,2400003,7,137792,64017,208035,136036,280037,336038,288039,3200006,7,134464,128021,576029,224034,320036,192038,32040,240010,6,12544,104009,16017,24034,24035,24036,8832009,7,565184,3776009,704035,320036,896037,960039,384041,115712069,7,1203776,13952021,832035,8064038,15808039,1472040,6272041,14438417,7,1546048,1113635,2739237,1331238,243239,1472040,1920041,4416049,7,267712,64017,416024,128035,928037,576039,672040,9632084,7,483456,1152021,400025,952034,64038,1000040,496041,144100,6,7232,24021,40024,16029,8037,16040,768012,6,35776,128009,128021,64024,32036,160037,5504113,7,140224,256009,832024,448035,256037,960040,448041,11200068,7,1088576,1952021,384029,16034,480036,128038,688040,28,1386729472,2561089553,2612977699,8712228,7894081573,1042464806,803020839,4357845604,313504358,13016240745,1740423837,4112692565,6319158630,1787831656,3774469481,2009503267,10240226854,14333527593,1678354274,4346070888,392870053,221096103,2100898022,979564777,651049384,3945322984,4101057001,2038843945,0,41,4915456,5,5312,6434,12835,6440,12841,7,346819904,530528600,281261218,165771620,60724005,191677223,52834729,1802240065,7,1430464,3648017,1216034,64035,2368037,1472038,3456040,7,165090624,227984777,247259921,163735832,225319587,834329253,235328552,9216130,6,7232,24021,40024,16029,8037,16040,7,89061504,41117410,25013923,351863205,248183590,102003176,239245993,24577027,3,3904,128009,64021,7,410556928,1192178057,144266210,402365859,580605029,145584104,576592553,24576260,3,3904,128009,64017,5,314364369,46334179,1359729829,139324262,230077160,24580101,3,3904,128009,64017,7,199638464,2290379465,193585930,403147345,2615985624,1396227042,334882664,28672262,7,8384,96009,16034,64035,96037,16040,64041,5,942690904,664994083,1745914981,624279144,275450281,28674055,7,8384,96009,16034,64035,96037,16040,64041,5,551559104,566694289,265650082,9107107,6682342,24576072,3,3904,128009,64021,7,209433216,528861833,250282776,95422882,268943909,38218534,60845288,28676105,7,8384,96009,16034,64035,96037,16040,64041,7,271185920,3787390217,659406353,1013112920,745098722,1340127592,1280819369,2850816258,7,2278464,8608017,5600021,3936035,1152038,864039,3264040,7,311347712,287160009,70179473,993914712,457582050,184069732,26629990,282624129,7,267712,64017,416024,128035,928037,576039,672040,7,238250304,495598345,377589201,165392995,214517157,256945638,318775719,24578058,3,3904,128009,64021,6,156088320,1362744521,1019391640,442612706,122452835,65714728,49152139,5,6464,640009,64017,64021,192040,6,107688354,123263523,200596645,191787110,204425960,505981993,49152268,5,6464,640009,64017,64021,192040,4,115237411,58416741,134247910,78781543,72499724,7,10257,199061,207768,59933,44386,149413,223720,7,113151616,1396340937,308823441,271656485,196687718,104692263,416401320,49152077,5,6464,640009,64017,64021,192040,6,99340298,340515157,661763800,271578077,334244838,167483752,2850816517,7,2278464,8608017,5600021,3936035,1152038,864039,3264040,3,159302346,663007704,12454758,72499278,7,10257,199061,207768,59933,44386,149413,223720,7,56384128,417766601,211284962,132319395,10565989,202228456,484931177,72499343,7,10257,199061,207768,59933,44386,149413,223720,5,1151445016,205903138,64395555,63415398,47330472,282624519,7,267712,64017,416024,128035,928037,576039,672040,2,568479768,104772838,716801088,7,1088576,1952021,384029,16034,480036,128038,688040,1,117250729,24577040,3,3904,128009,64017,7,612536512,1248201,122858978,794640803,317991973,423732776,193260393,616448064,7,483456,1152021,400025,952034,64038,1000040,496041,7,68413056,27424401,309146205,70097698,386115109,56918694,17600360,4915721,5,5312,6434,12835,6440,12841,4,43314389,427733145,14635304,266101993,24578193,3,3904,128009,64021,4,258705737,276932693,45620834,244113128,24576146,3,3904,128009,64021,2,80460181,9087017,9216522,6,7232,24021,40024,16029,8037,16040,1,195087064,24576083,3,3904,128009,64017,4,1781571274,288571234,852798819,332538920,28672148,7,8384,96009,16034,64035,96037,16040,64041,3,660201225,773481497,644400553,352256149,7,140224,256009,832024,448035,256037,960040,448041,4,19992533,159179481,2397608,182797993,352256525,7,140224,256009,832024,448035,256037,960040,448041,5,325808650,1452769240,403859810,220235750,280779560,352256270,7,140224,256009,832024,448035,256037,960040,448041,4,164341414,2750119,176714984,40891305,29491723,7,3904,5129,58897,28181,38434,46115,61480,7,39117952,211642530,251460963,310613221,193635622,381364200,508112809,29491471,7,3904,5129,58897,28181,38434,46115,61480,1,82422568,29491285,7,3904,5129,58897,28181,38434,46115,61480,6,462138837,727194712,423757721,326093350,202310312,76365033,924059777,7,1546048,1113635,2739237,1331238,243239,1472040,1920041,3,320383321,35194082,11558569,786433033,7,330048,4736009,448021,704024,1984035,128036,1536041,3,158794777,269088614,30849769,1114113089,7,1713728,2752017,64021,1152029,512038,384039,576040,5,87525269,139852381,38517860,304185382,268602281,204800534,7,134464,128021,576029,224034,320036,192038,32040,2,11848680,54227177,28674199,7,8384,96009,16034,64035,96037,16040,64041,5,355688649,261345105,136928792,162212259,333047976,0,0,10,5171602979,2540955174,294958697,3732781225,10096326885,4992063718,838060263,9752148325,2823469478,4628167209,0,9,186037609,3367802473,8734656681,3173472486,3958319461,19858200934,1174120808,5108611496,12069497449,0,14,11566138904,392734244,11040552552,27370612582,659228834,2021353640,4260382947,1338005736,3510810857,16097483109,1519982950,12436367720,3321407910,6905236008,0,17,4012861602,3196295395,22902282469,4878133478,6477301992,3509074153,17769482597,7605528934,3056699751,17752906088,32521484649,4765239718,18797500839,5354375592,5607332327,14228953576,343718440,0,17,1381774872,13276158121,2527443173,4311546086,7875205352,3619842281,22613080422,27415062888,2303428969,9590348198,9835588007,17452849576,19288541609,9831414248,8731458088,20261669417,40917875305,0,14,48487732760,38268728870,11170178665,770349218,4087937251,16837146853,5316532456,13491542249,954190120,12673685861,404859238,18302540135,4596914598,1053637032,0,14,35290682917,23972734504,19749078617,5326755433,1337280741,3420760421,10077116774,7140972966,6226844071,2290608552,9393371561,4076804583,1044961832,10283711081,0,13,7766988137,23396169240,11194983973,31064593958,572061223,16380573224,30499653209,5614106217,2120399077,86260008,2787187048,8805689766,10016725416,0,15,83916654104,24066639397,81525311014,14720620072,22377617001,12675909478,97622179,876447976,10855864553,2034047334,10635618663,12558350697,18396854694,6061308328,7844866665,0,13,16908572184,21801584163,6697829925,596297256,16394581593,1022113378,18354824809,3040286947,8668756197,12381059302,9547409766,2400872870,5808544296,0,13,1791398504,8613660195,6314333733,7403664934,1488148009,12563876067,27193051365,962836710,887793896,1804753253,1122097512,4083603878,3740887464,0,12,3268089369,6874400291,1752704552,23098234409,930506601,1801951401,5113653475,26967181541,29192759653,9700825447,3498834280,15643802025,0,18,2941306403,6219130726,725280930,7539452131,10249001189,2071935208,7709051113,10662316389,13682375014,2184538472,8686102889,9612511654,8295098792,6583425449,2914220521,995838504,5744499241,1268185705,0,16,4137419369,15013606941,7455340066,2423703077,22174344742,15337371225,1228097123,9673476262,4420032739,8132368613,2273261861,7812901221,212810086,1410419112,311024168,3286010473,0,21,26748577315,46429169189,21184144934,6729811495,6517089832,1192281641,4172966050,3599382755,22723299557,18076932326,1029183719,2195654949,23540775269,22374492518,18028099943,6734616998,512117159,4815395240,4463819240,117221928,2858076713,0]
private theorem ok_22 : checkLeafNats true 21578 G_50 L_22 = true := by decide +kernel
private def L_23 : List Nat := [1000000,0,11822,158656,4,1807732838645954040840,66482953162302394047633,98457252673406871061569,73216431724131555105809,25,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,1574435,6,2496,89613,294417,19227,96038,268839,62976081,7,3087552,10304013,4480021,13056027,7872035,2304038,1728039,149,1,95,1574498,7,76224,267217,116821,326427,196835,57638,43239,205254,6,9361,32277,4888,7771,38758,999,768050,7,23616,88013,144017,80023,144027,40034,48038,166,1,93,730387,7,110733,34257,37655,3485,17125,140390,18279,2048005,6,97472,64021,192029,576031,256039,128040,8908803,7,467904,704013,640017,268835,1382438,1036839,537640,4608006,7,198976,192021,1088029,448031,128034,512038,256040,1248010,7,78016,176009,64017,96034,144035,48037,144040,2048009,7,125248,768009,192013,128024,64035,192039,128040,1049669,6,5952,38413,153621,12827,64038,179239,1968017,6,183552,352013,32017,216027,96038,72039,6528049,7,245568,832013,704017,1152023,1152027,576037,960039,7776084,7,270144,704013,1024021,2208027,480034,240035,336038,1280100,6,56256,64017,128021,192024,384027,64039,2176012,7,108224,192009,352021,160024,448037,32039,96040,7680113,6,99648,448013,128017,3072023,192035,960039,15744068,6,1507008,64017,2432021,1728027,768038,576039,244,1,91,24,1082286115,2510139429,1664397350,6783439459,6633230949,11353154151,13394420390,3215139683,303387493,6931026791,4104471651,8227832933,111502438,4066055271,20209911270,14140597735,2467128936,5357668328,4259006627,8648804517,3028007078,1684637926,3710335208,8928741799,1,23259712,44,4030464256,7,3087552,10304013,4480021,13056027,7872035,2304038,1728039,7,234361472,49105941,299448920,52783837,657486239,78466405,73711208,49152065,7,23616,88013,144017,80023,144027,40034,48038,7,146512832,491188173,9951185,216266199,36254819,159239973,246866406,81920130,6,56256,64017,128021,192024,384027,64039,7,101394240,25249293,191266329,340903711,42717154,79630566,110374504,24577027,3,3904,128009,64021,7,195100736,822961033,213322573,240398158,543125847,7263907,133580711,24576260,3,3904,128009,64017,7,3386944,413707601,337828951,280698271,61750178,622038885,236877158,24580101,3,3904,128009,64017,7,135212672,1600156745,264576586,417069265,1264177179,455538402,26774435,24576262,3,3904,128009,64013,6,163932425,843998359,41984024,309020963,873295077,426722407,24578055,3,3904,128009,64013,6,425748352,69506641,1450752983,112710749,47169826,92301222,24576072,3,3904,128009,64021,5,164369237,480312472,132508955,18136034,212733093,24580105,3,3904,128009,64013,7,194583232,71479433,693569294,2036799127,147489176,16283170,600228325,100761858,7,76224,267217,116821,326427,196835,57638,43239,7,198475584,19899981,46857041,64582171,308982365,8117858,179139878,417792129,7,245568,832013,704017,1152023,1152027,576037,960039,5,200619072,35127447,780179608,64453987,449927078,24578058,3,3904,128009,64021,6,169476544,121896789,338703831,107089181,70889058,67683430,8192139,3,1856,64009,64023,5,5796365,283647182,907816735,223880611,67804135,8192268,3,1856,64009,64023,5,159871843,349576165,189142310,99027431,40877800,8716,1,91,7,146226816,19762961,562770391,28420578,150196067,335672357,5205863,8192077,3,1856,64009,64023,5,269172117,1149187736,49337117,145131618,200270438,100762117,7,76224,267217,116821,326427,196835,57638,43239,1,589340184,8270,1,91,6,661712718,520518551,338250392,209821531,474801893,329155751,8335,1,91,4,15192465,1121630744,465770786,264109987,417792519,7,245568,832013,704017,1152023,1152027,576037,960039,5,15862545,1051216152,33517602,199720805,380949926,1007617088,6,1507008,64017,2432021,1728027,768038,576039,2,21533346,183420325,24577040,3,3904,128009,64017,7,390595648,290743501,1424137559,293994457,270779171,13742758,31536039,497664064,7,270144,704013,1024021,2208027,480034,240035,336038,7,53553280,106009493,230248727,76311581,73028387,299566246,104523751,4030464521,7,3087552,10304013,4480021,13056027,7872035,2304038,1728039,3,419703566,301382361,196770407,24578193,3,3904,128009,64021,6,45441536,201353930,250510865,1393418903,643495385,436382696,24576146,3,3904,128009,64021,2,939982175,111207330,81920522,6,56256,64017,128021,192024,384027,64039,3,194402712,3358685,20488870,24576083,3,3904,128009,64017,6,14092425,698778570,186491927,35592217,198665250,578890787,24576148,3,3904,128009,64013,2,661303310,350340583,491520149,6,99648,448013,128017,3072023,192035,960039,6,181106894,11181975,419380953,316573791,78399203,67469031,491520525,6,99648,448013,128017,3072023,192035,960039,7,14586816,281212874,149331793,833911639,337466077,187190050,62826723,491520270,6,99648,448013,128017,3072023,192035,960039,3,2335325,12728415,159056935,614400523,7,78912,640017,64021,3904023,320034,384035,960038,7,51912896,280033993,440729239,130181721,1191782303,126468194,190682979,614400271,7,78912,640017,64021,3904023,320034,384035,960038,2,63499608,97976806,614400085,7,78912,640017,64021,3904023,320034,384035,960038,5,292456266,154610197,299439383,380861080,102568483,125954177,6,183552,352013,32017,216027,96038,72039,2,83203097,3117671,98305033,6,28608,768009,64013,128021,192035,192039,1,104627302,41985089,6,61184,8013,120017,72027,32038,24039,2,7131427,70507944,294912534,7,198976,192021,1088029,448031,128034,512038,256040,2,88586277,95567015,24578199,3,3904,128009,64013,5,9846925,254800983,230684707,398608933,7976999,46745601,7,110733,34257,37655,3485,17125,140390,18279,3,138008537,23134055,110163240,131072152,7,125248,768009,192013,128024,64035,192039,128040,1,24019619,570163736,7,467904,704013,640017,268835,1382438,1036839,537640,1,80352936,0,0,12,1129497190,11832477539,9116567718,2503063720,4734646502,2077210855,2717821160,4097132901,765667687,883734888,1273854376,697403879,1,298976193,10,5208606182,155305448,5683369507,12488877608,5073983463,1507543207,2110933221,7712622949,8620218726,4704160103,3,374828928,152833090,66164097,11,268322339,5681374759,9932854824,2496202598,1016547490,5317310630,3442723048,12058990949,4906707366,8850356648,2930838056,2,71462403,621164033,13,7511598568,8522630691,3371529767,328930856,10496280550,1842055331,9221089509,965347560,19539056997,2146232678,9408358759,924428711,61598184,2,425043458,842992385,14,346433059,11863111208,10196715109,15925454439,5106726758,12230125535,1626449894,40720803815,1290365095,1567013091,2974820584,5715491174,111536551,772815272,3,10119616,213812290,1380690689,9,17546294808,14953715238,1862227816,3788928995,821041315,932591784,2851584359,8659474792,876034472,1,220534531,13,26173818405,19247879779,4535457383,15300798438,2607970279,6437406696,1750956195,1578248424,1812785509,4779272550,2705361256,5943900583,13175888359,1,647073856,8,6304933352,11538920984,6606259750,13429176166,1415411875,1837246696,857577832,93440487,2,254274368,22418498,12,1259312483,32570643992,31344621094,11716020070,10001971171,4712159399,3039529319,7104575848,5818333606,6136637864,2505734632,590891560,2,312233664,471209922,12,20317099544,18334041637,2817247203,2243422438,3155970279,4935276776,5438466405,3033626984,1214744998,623835559,1026001320,297130472,4,457241024,153091714,94719299,85980929,6,16591353381,5930378790,4123506917,692967656,288774568,7269734888,2,286336640,533918467,13,4906878489,12457088547,1679624039,8360175779,340035751,945113315,474118376,4703267173,8030390630,2338834791,9243716007,7865989544,1229842920,2,658585283,214754561,15,8148091814,14709249560,4848854563,4044867112,2796701285,5624559207,10326665189,5724235942,4179806375,4268398823,5106088168,958286181,494475622,4398606696,350075304,2,215926339,43132417,18,1522017766,4950713832,12764386840,2305918501,14321374758,443176488,16107099747,17516021351,1393981606,1225234659,2626357477,1267869926,190441703,3725072616,6522431846,6827714920,847505895,119613928,2,234464448,168748227,14,6140683750,7446742504,12336817699,32500274725,4449871398,8337754341,11281307878,6811969767,4801403112,15904778597,15267596646,13666240871,6922123624,1449970151,4,188929408,343815234,101330755,72359105]
private theorem ok_23 : checkLeafNats true 21578 G_48 L_23 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf true).map (fun e => Efn e.1 e.2.1)).sum ≤ (11335 : ℚ) / 100000)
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
  have hG0 : G_6.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-2125, 2000, 2000, 2000, 3000, 3000, 2000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨700, 0, 1000, -2000, 0, -2000, -3000⟩ G_25 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-2065, 3000, 4000, 1000, 0, 2000, 4000⟩ G_27 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_29 hG0 hG L_10 ok_10)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_30 hG0 hG L_11 ok_11))
      (fun _ hG0 hG => split_step ⟨-1320, 1000, 1000, 3000, 2000, 0, 0⟩ G_28 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_12 ok_12)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_32 hG0 hG L_13 ok_13)))
    (fun _ hG0 hG => split_step ⟨-130, 0, 2000, 0, -1000, 0, -1000⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-250, 0, 0, 1000, 2000, -2000, -1000⟩ G_33 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-125, 2000, -1000, 1000, -1000, -1000, 0⟩ G_35 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_14 ok_14)
          (fun _ hG0 hG => split_step ⟨-1105, 3000, 0, 1000, 1000, 2000, 0⟩ G_38 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_15 ok_15)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_40 hG0 hG L_16 ok_16)))
        (fun _ hG0 hG => split_step ⟨-2020, 3000, 3000, 1000, 2000, 2000, 2000⟩ G_36 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_17 ok_17)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_18 ok_18)))
      (fun _ hG0 hG => split_step ⟨80, 2000, -1000, 0, -1000, -1000, 0⟩ G_34 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-25, 0, 1000, -1000, 2000, -2000, -1000⟩ G_43 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_19 ok_19)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_46 hG0 hG L_20 ok_20))
        (fun _ hG0 hG => split_step ⟨-1365, 1000, 2000, 2000, 3000, -1000, 0⟩ G_44 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-100, 2000, -2000, 1000, 0, 0, -1000⟩ G_47 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_49 hG0 hG L_21 ok_21)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_50 hG0 hG L_22 ok_22))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_48 hG0 hG L_23 ok_23))))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
