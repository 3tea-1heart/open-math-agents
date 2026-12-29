import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, -1000, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨1095, 1000, -2000, -2000, -1000, -3000, 0⟩, ⟨-1880, 1000, 1000, 4000, 2000, 2000, 2000⟩, ⟨-1245, 2000, 2000, 2000, 1000, -1000, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ 219 * N + 200 * c 0 - 400 * c 1 - 400 * c 2 - 200 * c 3 - 600 * a 0 ∧ 0 ≤ -47 * N + 25 * c 0 + 25 * c 1 + 100 * c 2 + 50 * c 3 + 50 * a 0 + 50 * a 1 ∧ 0 ≤ -249 * N + 400 * c 0 + 400 * c 1 + 400 * c 2 + 200 * c 3 - 200 * a 0))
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (10 leaves) and Proof of `OMA.solution` -/

private def G_5 : List V7 := initFacets
private def G_7 : List V7 := G_5 ++ [⟨-1095, 1000, 1000, 1000, 2000, 1000, 1000⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨-1095, 1000, 1000, 1000, 2000, 1000, 1000⟩]
private def G_9 : List V7 := G_7 ++ [⟨-515, 2000, -1000, 2000, 1000, -2000, -1000⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨-515, 2000, -1000, 2000, 1000, -2000, -1000⟩]
private def G_11 : List V7 := G_8 ++ [⟨-315, 0, 2000, 0, 0, 0, -1000⟩]
private def G_12 : List V7 := G_8 ++ [negV7 ⟨-315, 0, 2000, 0, 0, 0, -1000⟩]
private def G_13 : List V7 := G_11 ++ [⟨-420, 2000, 0, 1000, 0, -2000, 0⟩]
private def G_14 : List V7 := G_11 ++ [negV7 ⟨-420, 2000, 0, 1000, 0, -2000, 0⟩]
private def G_15 : List V7 := G_13 ++ [⟨-2010, 3000, 2000, 1000, 2000, 3000, 3000⟩]
private def G_16 : List V7 := G_13 ++ [negV7 ⟨-2010, 3000, 2000, 1000, 2000, 3000, 3000⟩]
private def G_17 : List V7 := G_14 ++ [⟨-2440, 4000, 3000, 2000, 2000, 2000, 2000⟩]
private def G_18 : List V7 := G_14 ++ [negV7 ⟨-2440, 4000, 3000, 2000, 2000, 2000, 2000⟩]
private def G_19 : List V7 := G_12 ++ [⟨-1120, 2000, 1000, 1000, 1000, 1000, 1000⟩]
private def G_20 : List V7 := G_12 ++ [negV7 ⟨-1120, 2000, 1000, 1000, 1000, 1000, 1000⟩]
private def G_21 : List V7 := G_19 ++ [⟨1910, -1000, -3000, -1000, -2000, -3000, -4000⟩]
private def G_22 : List V7 := G_19 ++ [negV7 ⟨1910, -1000, -3000, -1000, -2000, -3000, -4000⟩]
private def G_23 : List V7 := G_20 ++ [⟨-2205, 2000, 4000, 1000, 2000, 3000, 3000⟩]
private def G_24 : List V7 := G_20 ++ [negV7 ⟨-2205, 2000, 4000, 1000, 2000, 3000, 3000⟩]

private def L_0 : List Nat := [1000000,0,0,0,6,59651651989981490236532,69304469293712076379210,9732430452731616896094,13651486454186115134697,116592040668201524184266,95679711835937190628410,22,32042,3,64,16010,16018,384076,3,3904,128009,64021,384025,3,3904,128009,64013,163,2,88,94,4992081,7,294976,832013,320021,64024,320035,128036,960037,149,1,95,4224098,7,278976,64010,256021,640024,1088029,640035,320038,198,2,89,93,2432050,7,140608,128013,192018,64024,640029,64030,320038,166,1,93,147,1,94,640005,7,20672,32013,32021,160022,160024,224031,64037,704003,6,28096,192022,128024,256030,32035,64037,384006,7,12352,6421,121622,96029,32034,6435,64037,6912010,7,346048,1984009,960010,2944022,64034,384035,768038,768009,7,34112,256009,128013,38421,153622,192024,38435,197,3,88,89,95,640017,4,61504,128013,64029,64037,5184049,7,272192,864013,2272024,1344031,160036,128037,448038,1344084,7,67776,32013,160021,192031,96034,96036,192037,3200100,7,172992,384021,960024,448029,448031,320036,256037,19212,7,704,9609,1621,1622,4824,4831,1634,24,4310622208,7712808978,11450675224,489173021,4247912479,1916366885,5552087078,11642110537,2985099874,4548334179,3663553126,12396683942,17237607250,18936722328,13477860253,6544487590,2059810338,2283042340,8249632606,2846533475,13343299557,926906596,1265285350,356567334,4,36465920,10067585,14828610,66884547,42,319488256,7,294976,832013,320021,64024,320035,128036,960037,7,417701568,91217225,70715213,483735512,423773725,5337822,196219615,155648065,7,140608,128013,192018,64024,640029,64030,320038,7,312763456,733721042,1003563222,1338067800,269699486,216627491,398171238,204800130,7,172992,384021,960024,448029,448031,320036,256037,7,203042112,353688914,313296664,1132293853,2414047,82061923,153614630,24577027,3,3904,128009,64021,7,502010432,560884234,412136669,19794274,638435812,394816229,31981862,2048260,3,64,16010,16018,7,114700032,606709770,1543845074,537549912,1035373981,88771939,1136084070,2052101,3,64,16010,16018,7,595149120,162152906,1058323544,504724130,164741092,238953509,675356582,24576262,3,3904,128009,64013,7,65977536,1273931149,366925394,1349448344,331431005,660998948,30090470,24578055,3,3904,128009,64013,7,675937280,305438922,317524370,1335756120,1207386141,497899171,354186790,24576072,3,3904,128009,64021,7,6416512,806021769,600476810,568911061,268929752,173382937,697596708,24580105,3,3904,128009,64013,7,516351936,795967565,626492558,971134488,1211139231,31294691,629881828,270336258,7,278976,64010,256021,640024,1088029,640035,320038,7,416515776,86292490,10622930,245321821,195407074,36114147,24620582,331776129,7,272192,864013,2272024,1344031,160036,128037,448038,7,252628608,488676489,306718925,874837784,729374942,160048610,196674278,24578058,3,3904,128009,64021,5,405469888,383968269,579491154,990573597,323732326,196608139,6,106176,896009,64021,320024,64035,640036,3,14901272,171448735,829898853,196608268,6,106176,896009,64021,320024,64035,640036,4,48066328,175858591,9526755,48816677,409600524,7,55488,576021,640024,1472029,1472031,1280036,384037,6,237031949,48660370,607871000,89454367,164036643,218385190,196608077,6,106176,896009,64021,320024,64035,640036,2,342271901,338032293,270336517,7,278976,64010,256021,640024,1088029,640035,320038,5,993788554,44950486,362150872,108495641,469282397,409600078,7,55488,576021,640024,1472029,1472031,1280036,384037,7,79173248,278744845,365680598,678474776,418513629,116645795,133518438,409600143,7,55488,576021,640024,1472029,1472031,1280036,384037,6,89896525,196016217,823518751,1655074,63709924,108524582,155648528,7,140608,128013,192018,64024,640029,64030,320038,1,500856223,331776519,7,272192,864013,2272024,1344031,160036,128037,448038,3,484330904,365859997,205992934,2049040,3,64,16010,16018,7,568381568,1097465165,239770574,457722136,589461727,248410211,131994916,86016064,7,67776,32013,160021,192031,96034,96036,192037,7,190084544,396057485,162483992,953691101,10066847,170050148,84983077,7168071,6,5888,40009,16013,56024,16034,16036,3,6655640,24348829,113180966,319488521,7,294976,832013,320021,64024,320035,128036,960037,5,648308174,181298453,464662175,237581732,240659301,24578193,3,3904,128009,64021,6,186664768,277949705,1102068184,120612191,134976802,132198372,24576146,3,3904,128009,64021,3,255763278,100890146,200690020,204800522,7,172992,384021,960024,448029,448031,320036,256037,3,89150232,891801821,14774118,2048083,3,64,16010,16018,6,983521929,1187536906,698777304,540917721,201985251,196728740,24576148,3,3904,128009,64013,7,22560896,796274825,64527373,810557326,848835224,290225571,126387364,638976149,7,190784,1664013,64021,3008024,64035,1024036,2688037,6,213497749,351117270,183443928,447986205,36079071,798378661,638976525,7,190784,1664013,64021,3008024,64035,1024036,2688037,4,155389014,757024413,233132323,57319525,638976270,7,190784,1664013,64021,3008024,64035,1024036,2688037,3,14392728,94414815,88033253,737280523,7,348096,192021,448024,768029,448035,1408037,1664038,4,1141207007,199917027,29848869,137544806,737280271,7,348096,192021,448024,768029,448035,1408037,1664038,4,181717144,178150493,799726175,239768613,737280085,7,348096,192021,448024,768029,448035,1408037,1664038,6,35947086,167863829,65328600,341606425,148243620,440388709,40962177,4,61504,128013,64029,64037,2,264283289,234322981,86016515,7,67776,32013,160021,192031,96034,96036,192037,1,913252767,49153033,7,3008,256009,128013,115221,76822,192024,115235,2,27572386,143185254,114689089,7,178368,64010,320018,128024,640029,128035,64038,4,222839000,123652313,493373087,173208101,24577031,4,3904,128009,64013,192024,2,583721885,40221919,0,0,10,76741882469,14222222693,14856324632,17189254685,18619356702,1489253923,3586688601,8693053029,8352409893,36423974,5,39277568,158785281,43633410,1297338499,24017476,3,12163581478,52840879717,17588873187,5,18997632,191606977,1422765442,138584707,740765956,11,557536613,5503518109,52399511064,34112730649,11094185507,13244491302,12992235109,10746009574,8743057638,10139502949,1511192998,4,279963525,425694273,332289283,401690628,8,3894452838,2319398245,9010771352,968512934,4321089049,11336902175,2252228130,7287298021,4,47926853,46342785,86682690,333346947,14,8000156261,23478706790,26518541151,930460518,11135378342,8070464920,4021446053,667121062,4496893465,9478440486,4142999455,14149154787,860469477,71633126,5,82611333,103363840,351277378,415014083,914560452,10,7324378469,7499670936,1704568230,15896819229,15162156575,1494476322,11714385445,3544847910,7075501923,3441019237,5,84141061,169521664,154506882,153804227,1047257412,11,11848987238,999179679,39000700440,32221652509,14671439391,10949703206,2690000867,3654658341,2746108198,26532178277,452221350,4,8455429,183405121,288546818,551217539,12,302457445,41605559205,11593815448,7444080038,588240408,50833581597,11722933798,848565860,10801374821,1810605926,7334116,4237040038,0,11,11469124197,2553861528,4212794781,3793864095,10988758438,34287863325,12518946,16146662950,1029752678,17463674851,2993850790,5,624005,93710720,608536194,147259203,1065321860,6,10166841957,3271796069,9828935203,5016839781,1165129571,18401515494,5,259638149,296790656,212781377,137281474,335220163,7,39444338021,25245091,15781967269,8126678557,4678690342,9656981669,153655718,2,22630017,26260674,11,22430450277,24867553894,20450559519,1699075622,7514273635,1827764068,1290004451,49712789477,766728355,765364389,2784762150,1,393498881,10,13674685279,5316490662,25174304281,886457890,2481604198,3035522915,66145548255,23762634723,2403481829,231524582,6,161212869,21871232,491311553,44623042,62587907,405604996,13,46660543901,9867642278,4655113757,931477022,17216513567,1944180258,15096288805,3348117030,8800790365,2602190691,7134873571,4699289830,2080426406,4,116843776,346429762,10736131,251189316,13,43016741725,1051255958,310732133,25739441560,48778950046,10967205279,3880301990,17475946008,26820970015,9979319845,15139583843,3219671011,6649423846,3,25207616,1228827393,216810947]
private theorem ok_0 : checkLeafNats true 21578 G_9 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,0,0,6,44249007378074981725213,1821048099316276128808,1817569379026568119355,49906363033995760944159,59546974539759435654308,114084482353588001096853,22,384042,3,3904,128009,64017,384076,3,3904,128009,64021,384025,3,3904,128009,64013,163,2,88,94,8064081,7,484544,1280013,448021,512035,256036,1600037,64038,149,1,95,4992098,7,294976,832017,320021,64024,320035,128036,960037,198,2,89,93,2688050,7,124224,128017,320020,384029,192034,192036,384037,166,1,93,147,1,94,5120005,6,213952,192020,576029,1216031,512037,640038,704003,7,26944,64017,64022,256030,32035,64037,64038,3840006,7,121024,64017,64021,1280022,768029,320034,768037,768010,7,35008,256009,64017,12821,179222,64034,76835,7296009,7,397504,2240009,256013,576020,384035,192036,960038,2560069,6,27584,64013,64021,128031,768037,320038,240017,5,23424,32013,8020,24031,24037,2400049,7,117312,176013,224020,720024,672031,240036,192037,1344084,7,67776,32013,160021,192031,96034,96036,192037,3200100,7,172992,384021,960024,448029,448031,320036,256037,6144012,7,282688,1664009,64021,1152024,960034,384036,960038,25,3404759040,1284485133,3155976209,6300745752,12402626590,4660346911,5011464228,3047178852,1469911889,4733084504,3552031633,17364349848,21035758738,2000807458,3483330086,2305558118,922068835,3251107684,7694505829,4109088614,2606901158,250902691,95127844,794114342,7135902053,3,51361216,175004353,82483842,45,516096256,7,484544,1280013,448021,512035,256036,1600037,64038,7,404403968,168153677,130160536,216564126,65010015,41366245,65764710,172032065,7,124224,128017,320020,384029,192034,192036,384037,7,257881088,307614921,74820753,594916052,474725662,6339618,31467555,204800130,7,172992,384021,960024,448029,448031,320036,256037,7,132290048,394873044,655510045,59729951,110001634,72900708,339867109,24577027,3,3904,128009,64021,7,565660864,241664845,137112849,44763938,189138659,467993380,186484069,24576260,3,3904,128009,64017,7,70075904,874005265,386421460,326010594,47661603,510851172,141257765,24580101,3,3904,128009,64017,7,530844992,451449097,897646218,529775505,330156194,60405539,388359396,24576262,3,3904,128009,64013,7,38671424,298833609,1772172749,2859036952,383334114,540421540,60753126,24578055,3,3904,128009,64013,7,561454208,393718161,253061080,2597560221,851593438,796325091,708046884,24576072,3,3904,128009,64021,7,191144192,599778825,35164429,92444949,3372899,517626340,28081574,24580105,3,3904,128009,64013,7,568320320,565960841,713172173,950763544,1719828191,1229701348,660490790,319488258,7,294976,832017,320021,64024,320035,128036,960037,7,424185280,372869400,92683998,139392415,238780322,85634789,197087206,153600129,7,117312,176013,224020,720024,672031,240036,192037,7,251049536,1053133513,303811220,778403485,491779806,103089699,58084966,24578058,3,3904,128009,64021,5,405304000,39640909,600527005,215547811,161185126,196608139,6,106176,896009,64021,320024,64035,640036,2,286162847,502187557,196608268,6,106176,896009,64021,320024,64035,640036,1,47306462,409600524,7,55488,576021,640024,1472029,1472031,1280036,384037,7,15365312,270598606,366982164,30355032,153029219,185191908,146537381,196608077,6,106176,896009,64021,320024,64035,640036,3,615722269,12381282,630397541,319488517,7,294976,832017,320021,64024,320035,128036,960037,6,603255754,12235413,28400536,547097885,39992164,481955365,409600078,7,55488,576021,640024,1472029,1472031,1280036,384037,7,70950208,446138253,252768024,417062621,127113635,64928420,35313061,409600143,7,55488,576021,640024,1472029,1472031,1280036,384037,5,632056989,24802655,188908004,14440933,132635622,172032528,7,124224,128017,320020,384029,192034,192036,384037,3,139936333,496344607,104846563,153600519,7,117312,176013,224020,720024,672031,240036,192037,2,17736216,15692381,81921088,5,127296,192021,64029,64031,128037,2,76196440,56404639,24577040,3,3904,128009,64017,7,553207104,608575309,62227860,168006616,136888483,272394468,149417125,86016064,7,67776,32013,160021,192031,96034,96036,192037,7,174121600,153299988,279484696,868532703,103433122,70974244,111564517,114688071,7,81984,256009,256017,192020,192034,640036,448038,3,208052184,1837213,72839844,516096521,7,484544,1280013,448021,512035,256036,1600037,64038,5,539018073,370719263,437601444,90377509,317552102,24578193,3,3904,128009,64021,7,51991808,37594509,353999768,309235490,632463780,30557925,394760102,24576146,3,3904,128009,64021,2,245541397,258059992,204800522,7,172992,384021,960024,448029,448031,320036,256037,3,165658968,808521821,63555813,24576083,3,3904,128009,64017,6,1432366602,4451665,43758813,7526754,411276387,231798884,24576148,3,3904,128009,64013,5,932813,677527193,302197283,413273700,167462566,86016149,7,26688,216013,392024,8035,144036,368037,8038,6,394697226,73376725,143005213,24134690,52500900,853961573,86016525,7,26688,216013,392024,8035,144036,368037,8038,3,1363544541,234902691,157468709,86016270,7,26688,216013,392024,8035,144036,368037,8038,3,55672280,109885215,59212262,1867776523,7,518336,2880017,576020,1984034,1408035,2688036,7552037,4,294219021,457946591,65467427,49593700,1867776271,7,518336,2880017,576020,1984034,1408035,2688036,7552037,2,488436061,213275173,1867776085,7,518336,2880017,576020,1984034,1408035,2688036,7552037,5,160653973,155135650,236810276,1206957413,290041446,15362177,5,23424,32013,8020,24031,24037,2,157745817,188113125,86016515,7,67776,32013,160021,192031,96034,96036,192037,2,830491103,48599334,933889033,7,369344,3712009,320013,192021,2304035,1152036,2112038,4,78138269,121304223,136989154,102494501,15361089,5,23424,32017,8020,24029,24037,4,3966942,223122911,648859045,114247334,294913031,7,36288,896009,704020,1088024,64035,640036,768038,2,16586653,122615013,15364354,5,23424,32017,8020,24029,24037,1,78006882,15364352,5,23424,32013,8020,24031,24037,3,126086488,404158493,22115359,0,0,7,8315404901,1577555556,613030051,9967892645,2001078502,21775882533,2915088678,4,549010179,296363392,500207940,172243586,10,6013191714,45134218853,6367348579,41720268767,6063384547,6739699686,7107467494,11657320741,1806145830,10768071014,6,225122691,469684800,145028229,377038785,1166886404,591878722,12,3456676708,11149858339,17291990885,93919078,4133152740,2584701090,3671382181,3583359142,7019759844,6345652516,5551663398,42819803493,3,570931392,112891521,2687997188,11,945780069,5559383577,4947109469,11240080996,21396727653,24618979,8706275493,1055230180,1902778662,12247161189,2903664998,3,89356803,7457664,1084491908,11,1863856740,12688319909,6142613026,3664086628,104704251871,12581382115,2445113507,3089918117,8960411878,3929921828,5705509158,6,486994883,553075648,86551685,94985921,1588331524,68871426,7,1616762402,4279400036,1048733859,2388105380,5843495141,10646808869,17013426534,5,4380739,820240064,35393861,563273348,1957751810,10,886773282,613680739,7643895652,2383746982,4367587295,3601975269,15801366502,14108870949,31284607333,2992093542,4,81231235,58561925,145793089,1287704962,9,18156017252,10596484709,9772001251,1264027811,6944581797,641161446,833386788,948939046,3625826662,1,148038914,13,18266116709,17421186213,7020627490,4188927525,8019199588,2201536355,26427074533,720775331,728291492,2465630438,803227940,979396901,7043361126,2,1173334912,2621498946,8,5237782041,2851210786,271587171,988203238,224254245,2691356966,7682402661,4749674854,4,450841219,701922048,239574277,566966980,8,7566759455,15111898725,2604898468,12399073445,2449746086,1867295012,930031973,29880293734,1,282747393,12,17042753055,3819251289,11815929700,3498805093,303462374,1088153764,11352639653,2857609382,2043693348,12865370405,38311446886,1719912870,3,76636099,299412801,1003619524,13,1895367526,4953531558,4895958436,272029209,8269157923,2284385830,20608247389,11414914917,29012199391,10408667107,7493535718,4672833764,7396727013,3,338924928,463956613,377683012,10,3571971618,3557099045,2846361188,417884005,9604618213,818710694,3368802532,91195686,9215265125,4752427366,2,790171200,275358785,16,5331231333,520176996,11414357349,22710625817,47915824671,23753578019,1895855716,4057273957,55287682911,23182223203,21932636325,1015199910,7644440868,17620982053,8911235366,7230171494,2,559128771,724148165]
private theorem ok_1 : checkLeafNats true 21578 G_10 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,0,0,22,76842,5,1216,38424,12834,12835,25637,358476,6,9664,25625,12831,102437,38438,89640,492825,7,10176,54425,195231,89635,240037,48038,22439,163,2,88,94,198481,7,13504,16025,83231,38435,19238,9639,3240,149,1,95,716898,7,49088,64024,294429,140835,38438,51239,38440,25670,4,64,6429,6430,6440,332850,6,18112,89624,64029,128030,12838,64039,166,1,93,147,1,94,614405,7,22848,128022,153624,320031,25635,12838,38440,128003,7,5056,32022,16024,16029,32030,16031,16035,768006,7,25664,128022,240029,112030,32031,32034,80040,10368010,7,618304,768022,2112029,704034,2048035,4864037,960040,336009,7,20736,112022,24025,40031,56035,96037,64038,1024069,7,2624,128022,256024,576031,128035,64038,192040,121617,7,12224,25630,41631,12835,12837,12838,3239,41649,6,2304,6424,1629,24030,12838,1639,706644,7,42432,81949,299551,35875,58918,97319,140840,235620,7,14784,97309,28191,20515,58918,5159,38440,3392012,7,185408,896022,64029,224034,768037,608038,480040,28,2321027072,2199543837,4202528799,2351423523,3391418406,1103831079,5051146280,9575105950,9426552227,4583294498,17961989727,4153329250,19440600925,24537872223,309897063,6784833384,12114741215,18033813478,2479573155,945985703,8135645414,11080608101,17741445478,9400166759,1708624294,3288021415,5975988648,185535016,0,39,12697856,7,13504,16025,83231,38435,19238,9639,3240,7,381418048,782885270,572934429,777734751,157444130,661078886,419297576,21299265,6,18112,89624,64029,128030,12838,64039,7,268126336,699459926,271365918,615121503,186408099,282148774,82991463,15073410,7,14784,97309,28191,20515,58918,5159,38440,7,146886208,354047896,206160226,116604003,342716389,309351,141131560,22938627,6,9664,25625,12831,102437,38438,89640,7,392405184,737480152,815618265,25429726,789981087,16925542,10816423,4915460,5,1216,38424,12834,12835,25637,7,117533504,535656600,534100125,620984419,751564389,856103079,82137768,4919301,5,1216,38424,12834,12835,25637,7,588830464,1632688989,370247070,590386979,192299749,446974694,549999079,31539462,7,10176,54425,195231,89635,240037,48038,22439,7,50131008,599719769,27563359,631352931,1162553381,1213868390,254615463,31541255,7,10176,54425,195231,89635,240037,48038,22439,7,645987456,2481787997,1973206430,675856991,997811747,1230028710,169642215,22937672,6,9664,25625,12831,102437,38438,89640,7,58632832,780196184,37194847,269962082,470755749,346437862,648094312,31543305,7,10176,54425,195231,89635,240037,48038,22439,7,513225664,1536979997,1773568799,1653255779,940549734,424884775,428591464,45875458,7,49088,64024,294429,140835,38438,51239,38440,7,311692608,973784,695115037,1039514207,121310691,138372006,506651944,2662529,6,2304,6424,1629,24030,12838,1639,7,204803840,211296790,673941533,315559519,452443875,102220518,284846888,22939658,6,9664,25625,12831,102437,38438,89640,6,217929216,1061156317,1168224991,683130083,116622439,456363368,140902539,7,105536,140824,243235,422437,460838,371239,179240,1,458772831,140902668,7,105536,140824,243235,422437,460838,371239,179240,1,62402275,75366924,7,19904,460829,396831,128035,294438,179239,166440,7,118526528,488832664,177340061,1109127710,119046501,208446438,101854951,140902477,7,105536,140824,243235,422437,460838,371239,179240,1,56616616,45875717,7,49088,64024,294429,140835,38438,51239,38440,4,636365208,293536349,109373479,882726696,75366478,7,19904,460829,396831,128035,294438,179239,166440,7,74447104,71497878,370511576,967101534,12363363,354099749,601514470,75366543,7,19904,460829,396831,128035,294438,179239,166440,5,151832280,457604317,12299429,56639334,323285095,2662919,6,2304,6424,1629,24030,12838,1639,4,645798232,261934237,369891,206719271,4916240,5,1216,38424,12834,12835,25637,7,496951424,1789787933,2005632863,1153994467,514618022,363095143,137494952,45219904,7,42432,81949,299551,35875,58918,97319,140840,7,50963008,800696025,629334045,146104287,198804899,187190310,62173799,13926471,7,17728,25624,16030,6435,60837,35238,35239,3,82347224,676224413,75291687,12698121,7,13504,16025,83231,38435,19238,9639,3240,5,34700376,694016991,51523683,564683366,372886888,22939793,6,9664,25625,12831,102437,38438,89640,5,194417152,252695513,590195558,292424231,297480232,22937746,6,9664,25625,12831,102437,38438,89640,3,161425314,165357669,88581094,15073802,7,14784,97309,28191,20515,58918,5159,38440,3,248150872,100620893,213526184,4915283,5,1216,38424,12834,12835,25637,6,889594264,166986717,72823523,384920741,433804903,334995752,31539348,7,10176,54425,195231,89635,240037,48038,22439,6,820622937,2212370911,800004835,1290061413,676667942,139452711,52428949,7,20672,192029,38430,268831,204835,217638,51239,4,505303513,583651679,3468963,15729318,52429325,7,20672,192029,38430,268831,204835,217638,51239,6,1966903197,382317343,484583203,210526502,139747111,509823912,52429070,7,20672,192029,38430,268831,204835,217638,51239,3,34918168,71951843,123256294,9044491,7,3264,62493,23071,31779,11814,25639,3624,6,568839389,2551312223,712425635,239443750,300146215,60143208,9044239,7,3264,62493,23071,31779,11814,25639,3624,2,58978663,6700200,9044053,7,3264,62493,23071,31779,11814,25639,3624,7,41125888,719817693,72939807,351117155,316695462,6700071,186039976,45220355,7,42432,81949,299551,35875,58918,97319,140840,2,142152543,68069859,6349833,7,2624,32022,25625,17635,16037,25638,1640,5,666610461,291493087,132979427,216017511,75434600,9831489,7,15424,38424,51229,25630,12835,12837,12839,2,40427288,56815523,0,0,15,9191282200,6915671592,22825985895,778860451,12786391011,10029377510,6793205989,2468903143,23824714085,38929099112,4073925030,20242434472,401967591,7766694376,21652585000,0,8,5629416995,8185706023,997390179,100282816479,36460287971,916060584,260405735,2359720488,0,19,33331054104,19594720808,26228803421,518879075,11722975079,43417163624,10423216099,32910047206,13808920551,5249620195,14848391398,9553205479,16072513768,15858104677,28134087016,6713117094,1101146599,2091108840,19510991400,0,11,3370825126,7540127143,4732556839,20668057829,5866129638,4551469287,21061179749,4769896807,1039341928,22382791080,21915626024,0,15,31916787224,14737872413,18748655139,64101258789,21662123559,6550885928,10655897443,321959783,75793557471,47796934627,18163804134,1931299043,7930726632,6320028008,4959979944,0,10,9319200280,23719405085,122055255901,65872766819,21139433443,15783262435,307280104,20173678949,1535506920,8040958504,0,21,14144964120,13854684709,2359703078,12499838503,6226765667,14682625893,2565724006,19820156775,63471757279,34123167715,22187157478,28977805288,11174070499,5819799782,2402666727,6653028584,11779856744,3425569190,11822500264,7497849319,1711327720,0,12,5186155942,5508613543,10558989859,5195839015,11014367075,5104269286,6785853669,1766557926,8759449831,6949054824,15561779624,5158865448,0,14,131916715549,1233364510,11776632355,10985752103,37872814051,5499848678,14472784099,7415392486,4163168488,20082088296,4459280806,5208267176,6100838888,8260893224,0,14,7450711461,12161676824,7669331491,12198176293,5652764200,20338657123,224020451,3579140323,6136133864,12282141094,7413758375,8188340648,4715469287,11806206504,0,13,1637127592,9542620707,18168710693,6245004839,15125190184,22393792355,4026689763,24130099429,5660260583,10843179366,17934367080,821467558,7939918376,0,12,1254032803,6529828382,1998542755,788936671,4759877606,23676368872,5657495779,231733605,101325223,4042181032,2261821927,25895692840,0,18,1202300317,163702301,171628071,35403032104,35714025309,1582073699,15809263464,3251472291,77155596255,6022621155,6216857829,750659815,2261100902,7345895783,4174240104,4028373414,8279398888,14665841192,0,18,7552095656,37077952030,14252852773,1404569127,17360197160,26985498214,50094823261,4960982883,15167080293,48790566879,4493301731,39036860392,3519789283,2285029607,14327286118,11969984871,12902320550,4531010088,0,17,6738736547,28473292319,8235443751,15340627805,2745821027,5385029480,54433064927,13270595555,15859435496,4841236837,23792527718,8980580711,7687780774,7572081063,3622730215,5378017768,2791049768,0]
private theorem ok_2 : checkLeafNats true 21578 G_15 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,0,0,2,92425213857693257683987,39153804068481402428454,22,76842,5,1216,38424,12834,12835,25637,6400076,7,79296,1472021,64024,448035,1920037,128038,128039,358425,6,7872,204825,12831,102437,38438,89640,163,2,88,94,9088081,7,610624,128021,704025,3776031,1792035,832038,448039,149,1,95,12800098,7,837568,576021,1472024,5120029,2624035,384038,1024039,198,2,89,93,294450,6,17856,115229,25631,32035,44839,32040,166,1,93,147,1,94,256005,6,8768,12821,51222,64024,128031,12835,128003,7,5056,32022,16024,16029,32030,16031,16035,1152006,7,29888,102421,217622,384029,192030,64034,38435,768010,7,38464,38421,153622,192024,128034,166435,256037,336009,7,20736,112022,24025,40031,56035,96037,64038,197,3,88,89,95,396817,7,41408,76825,121631,25635,12838,6439,64040,1766449,7,111936,332829,499231,256035,294438,64039,256040,4352084,7,215872,704021,576029,1600031,384035,128038,640039,4352100,7,235968,576021,1856029,320031,512035,896038,128039,1280012,5,66496,192021,64029,64031,512037,26,1650196480,5091213333,9189441565,8245952543,2876940323,606973990,1025126439,2418025826,1042253157,1719387495,483808616,4275852706,7966647715,7972398621,1769629219,9505085030,6632392552,4145219494,2872186850,5095778275,383789218,2687326371,1345181862,1348053350,7893317991,1735481766,2,321028800,140635905,38,581632256,7,610624,128021,704025,3776031,1792035,832038,448039,6,241186752,292750293,161510998,634141784,137580061,829396255,18841665,6,17856,115229,25631,32035,44839,32040,7,140360448,121560150,316403288,843763033,706739485,295218462,282493599,278528130,7,235968,576021,1856029,320031,512035,896038,128039,7,253869824,777900637,446745183,149914082,258892771,82211302,127191912,409601027,7,79296,1472021,64024,448035,1920037,128038,128039,7,466632064,422314333,617721375,153753378,534361891,708762662,91577128,4915460,5,1216,38424,12834,12835,25637,2,233247399,417908136,4919301,5,1216,38424,12834,12835,25637,7,305489664,326133909,2299987101,528259807,388704418,920203363,601436198,22937862,6,7872,204825,12831,102437,38438,89640,5,61440793,251060323,450610277,319812070,10257128,22939655,6,7872,204825,12831,102437,38438,89640,7,603259904,48022421,1025692381,1776297503,861935715,828584806,533243303,409600072,7,79296,1472021,64024,448035,1920037,128038,128039,7,30332864,478603029,755507736,135309730,154358757,417443686,147760487,22941705,6,7872,204825,12831,102437,38438,89640,7,477553728,496605781,887364509,785187359,359063586,858959651,519445734,819200258,7,837568,576021,1472024,5120029,2624035,384038,1024039,7,135097472,590325589,541936278,659290589,204017311,184525154,309021603,113049729,7,111936,332829,499231,256035,294438,64039,256040,7,306055744,38909974,159310488,615255257,620447645,356558942,61616223,409602058,7,79296,1472021,64024,448035,1920037,128038,128039,6,323623040,151678357,430405464,359441885,74133410,413858979,409600139,7,275264,448021,576024,832035,1280037,1152038,1152039,2,288631007,29746851,409600268,7,275264,448021,576024,832035,1280037,1152038,1152039,3,81855005,350786655,117963683,1392640524,7,206528,2496021,8768029,6464031,2944035,4608038,3456039,7,65807744,280092696,514813022,159195426,193552995,98704037,340789286,409600077,7,275264,448021,576024,832035,1280037,1152038,1152039,1,531618589,819200517,7,837568,576021,1472024,5120029,2624035,384038,1024039,4,646391448,435156505,105851165,144518695,1392640078,7,206528,2496021,8768029,6464031,2944035,4608038,3456039,7,37821888,577851357,395109151,37308706,330503075,346619814,366220328,1392640143,7,206528,2496021,8768029,6464031,2944035,4608038,3456039,4,329501144,592303385,560425373,213885927,113050119,7,111936,332829,499231,256035,294438,64039,256040,4,159287448,630266013,260422115,654768040,4916240,5,1216,38424,12834,12835,25637,7,610579968,131173013,656516632,995685341,1010008991,849153635,689540775,278528064,7,215872,704021,576029,1600031,384035,128038,640039,7,178968192,110511573,17466582,482154777,486819933,646130207,39074274,281804871,7,367296,371224,140835,1113637,614438,678439,128040,4,190865112,120360611,102885287,3546344,581632521,7,610624,128021,704025,3776031,1792035,832038,448039,5,142337880,383670041,314018719,146458723,429813286,409602193,7,79296,1472021,64024,448035,1920037,128038,128039,6,34157568,773704920,2198259801,539670877,744458530,676353190,409600146,7,79296,1472021,64024,448035,1920037,128038,128039,2,333741782,426357030,278528522,7,235968,576021,1856029,320031,512035,896038,128039,3,212343320,764977437,56447203,4915283,5,1216,38424,12834,12835,25637,7,159704128,198333205,1101110488,387366178,550918947,660027237,392684327,22937748,6,7872,204825,12831,102437,38438,89640,7,76546176,1243173529,1583591326,63946147,504659685,1366948326,112250599,3014805,7,1216,11293,16927,12323,11814,3111,552,5,43693529,141599135,58730787,37877286,28971880,3015181,7,1216,11293,16927,12323,11814,3111,552,5,645274840,2291355481,2688960925,414566054,264753319,3014926,7,1216,11293,16927,12323,11814,3111,552,3,39269912,149989667,151601384,1392640523,7,473664,448021,9664029,3392031,4992035,1664038,3968039,7,16824000,231291413,419063325,2191636127,715742499,199850022,237518119,1392640271,7,473664,448021,9664029,3392031,4992035,1664038,3968039,3,44399192,1198950,116236007,1392640085,7,473664,448021,9664029,3392031,4992035,1664038,3968039,7,92666880,477245974,261320863,149020834,414208163,571701606,123178472,278528515,7,215872,704021,576029,1600031,384035,128038,640039,3,709041055,140423395,109426280,24577033,7,9792,6421,121622,96025,70435,64037,96038,5,451584921,794172573,159335327,139101923,137878119,2,4771717155,26375991863523,0,10,7805805989,2507798040,10207168355,7954736999,16122107816,1376102375,642910371,1764215015,21448771816,15211334184,2,831650752,543994945,11,582092323,1272895015,99923811,546793319,259233767,7843870949,125815014,666409191,12985845992,43216087400,5915961832,2,98854016,221810561,14,26281956888,22185674269,5459318371,7435146856,446228327,33916725223,6137465059,15080945894,8739879143,15245494504,5454985576,9651300774,7451040167,15191603624,2,646753856,515852609,15,1470829990,3997087143,22789084774,4951774824,17954211752,42465388511,7902922723,2762905576,3059460259,3885656293,563292390,10112518376,2764765543,2176510440,23022385704,1,171038528,14,1936102755,5194262055,78342911583,25468388968,16738703197,16141752163,28765755240,11005863911,32355940328,4548884643,5774506211,1292183782,2920167782,1337719207,2,288616448,596684609,7,2455623197,3415730013,405006243,10340231139,250243303,2064275688,11165743656,2,12840064,161461185,14,15322740136,14143125016,10369910310,1919465000,4349044579,35347896166,21995239272,6550546339,6819022819,9314728166,4148181223,8047212904,10135484839,803760615,2,439752064,1061120577,7,3489334695,2343167528,30514476646,2236671971,1818601446,521406439,4126955683,2,18117120,160134337,11,1323505059,58500908573,13555148323,7532746279,17692200,11787617891,3061290856,17889159139,2319456231,1945987494,1199425959,0,11,17496180118,17428325800,17342375459,1140495971,1296029539,21853960037,7002138531,10570897379,4733069734,2815863271,21241088552,1,7345921,14,6400386470,1894077977,1877734951,3208685096,20137629539,779511655,3088263075,6324947171,21321566437,5362419943,5094254824,40171845992,8207477224,4179315240,0,13,2539021734,4149212697,9872274983,9740637736,648583011,3794433955,816642211,8957925605,2723322087,11688581479,4406970855,2168961512,13642164776,1,270539840,21,1764140455,8253285912,4153128486,2440500775,11723671135,6662792808,41680721757,6788745059,25841289119,25868257247,2904488163,1635395813,720451814,792844519,16578382056,1644984678,3861268839,11193461096,2786531752,2582157800,5848152616,0,18,7490598243,25139987869,2487076263,1115903527,15018214952,39240685151,14199600742,8960853608,31893018461,13345765219,202995560,3404728483,12750055651,20137973989,4911556839,8410114407,4063713703,7530166760,2,246953984,461003457,17,4258645528,78947875,24187008552,15743477341,4577752995,22230562783,11220924387,4773009637,1041484006,3726334310,13735676263,1291278696,4375021990,7061969319,36108712,895379943,11198200360,1,206470720]
private theorem ok_3 : checkLeafNats true 21578 G_16 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,0,2,149393595463667269438511,48916849111441212392504,22,76842,5,1216,38424,12834,12835,25637,592076,7,9792,304022,56025,8034,8037,80038,136040,230425,7,4416,25625,89631,38435,12836,115237,12838,163,2,88,94,5841,6,384,665,2271,995,356,358,149,1,95,8448098,7,559552,192020,448024,3456029,1472035,128036,768040,198,2,89,93,21376050,7,1004736,1856020,7424029,1664030,1088034,1152035,2496036,166,1,93,147,1,94,665605,7,29248,12829,179231,25634,12838,115239,12840,4800003,7,203456,64020,704022,640029,1280030,416035,320039,2944006,7,96704,128022,320025,896029,448034,128035,384039,384010,7,20288,115222,84504,56354,71715,104997,23080,35209,7,2368,4825,4831,4835,16037,3238,3239,35269,7,256,2905,2909,12831,2275,6439,5160,2352017,7,231744,104020,1112031,288035,96036,232037,32038,3737649,7,193472,448020,627229,1164831,384035,128036,665638,332884,7,19008,25625,38429,140831,12834,12835,64040,1228900,7,73536,422429,128031,179236,12838,243239,217640,2176012,7,110528,896022,192034,320037,320038,128039,320040,27,1426259968,7392645149,11702304799,6089306147,182112292,2520346662,531943464,858613012,235967907,1438631454,1631417958,5508589159,2467977053,5725480798,21170587487,5019158371,2769123304,1573861539,278653095,2815953125,1430796518,7263754533,678291752,11221211493,1707379046,260352422,2055707047,1,56459392,38,368896,6,384,665,2271,995,356,358,7,293741184,92947417,1018517789,414721759,98730275,276163239,292165288,1368064065,7,1004736,1856020,7424029,1664030,1088034,1152035,2496036,6,115678912,421344086,105504025,277463453,529009822,4229351,78643330,7,73536,422429,128031,179236,12838,243239,217640,7,159609536,185930265,436386077,602955295,247191779,40175654,60381479,37889027,7,9792,304022,56025,8034,8037,80038,136040,7,402076416,383678425,50573661,928678559,438230051,7429220,639301478,4915460,5,1216,38424,12834,12835,25637,7,116513280,225221652,1008002333,205270178,210368419,378954660,579535973,4919301,5,1216,38424,12834,12835,25637,7,386033984,7323220,504820760,929837661,197817314,369339619,333784740,14745862,7,4416,25625,89631,38435,12836,115237,12838,6,1364431582,708277343,752728483,80021220,963200101,1352401190,14747655,7,4416,25625,89631,38435,12836,115237,12838,7,546826496,266242644,1168427101,107270879,285331747,216906020,114044198,37888072,7,9792,304022,56025,8034,8037,80038,136040,7,72156352,332132696,71650851,3827812,128253093,429147494,206226856,14749705,7,4416,25625,89631,38435,12836,115237,12838,7,508964032,449034200,124450269,1931915870,66008291,1931300196,1444040999,540672258,7,559552,192020,448024,3456029,1472035,128036,768040,7,245780672,353669977,841261341,75545118,218233503,12507938,44906596,239206529,7,193472,448020,627229,1164831,384035,128036,665638,7,274518208,269327577,819476509,795391966,238868899,460891428,349548071,37890058,7,9792,304022,56025,8034,8037,80038,136040,5,300361408,400319449,862933341,461022494,44586983,201523339,7,138688,140824,204835,435236,729637,153638,307240,2,357045535,96885095,201523468,7,138688,140824,204835,435236,729637,153638,307240,2,59637347,31793895,29819404,7,6208,148509,140831,5155,84516,38439,69160,7,105079104,194669076,694259933,377801758,184951843,91780708,176764198,201523277,7,138688,140824,204835,435236,729637,153638,307240,1,430006685,540672517,7,559552,192020,448024,3456029,1472035,128036,768040,6,430147929,1760413405,307066915,997409061,76196711,390300264,29818958,7,6208,148509,140831,5155,84516,38439,69160,7,43215936,71898525,831737950,23777186,103053284,325704101,395711142,29819023,7,6208,148509,140831,5155,84516,38439,69160,6,53184344,719845661,81636003,43256932,285345125,282932904,239206919,7,193472,448020,627229,1164831,384035,128036,665638,3,149573405,247845923,97617508,4916240,5,1216,38424,12834,12835,25637,7,417746304,649935709,1830928479,946739235,256629988,250822438,191283688,21299264,7,19008,25625,38429,140831,12834,12835,64040,7,76749952,971106198,458532190,1003167455,242340323,285668772,403681446,50176071,7,59136,16020,80024,16034,136036,240037,24038,5,49900248,609194845,35111715,133904036,23710696,369161,6,384,665,2271,995,356,358,5,662202777,710537183,115301862,62682663,592312488,37890193,7,9792,304022,56025,8034,8037,80038,136040,5,104535744,267059485,242647263,41116389,591176424,37888146,7,9792,304022,56025,8034,8037,80038,136040,4,351202338,83475173,68818598,242980007,4915283,5,1216,38424,12834,12835,25637,4,265690136,376883107,139633637,380003816,14745748,7,4416,25625,89631,38435,12836,115237,12838,6,424543769,845504543,469298851,770398437,463014886,16250984,598016149,7,216128,128020,2048029,3136031,2112035,704036,1792038,3,352717977,273548191,93097832,598016525,7,216128,128020,2048029,3136031,2112035,704036,1792038,6,2294410077,423920351,505582819,58906854,52564775,92754920,598016270,7,216128,128020,2048029,3136031,2112035,704036,1792038,5,43076057,41728927,1064163,59047973,156146598,129434123,7,35136,819229,166431,115234,396835,307236,12840,7,79081792,259235097,58245917,1955183135,305588323,187672932,56826534,129433871,7,35136,819229,166431,115234,396835,307236,12840,4,170465181,34354469,22761702,500422312,129433685,7,35136,819229,166431,115234,396835,307236,12840,7,50896512,70830804,324344982,22897949,81375582,260969827,184216678,21299715,7,19008,25625,38429,140831,12834,12835,64040,2,383850015,107280035,194970633,7,97088,1049625,422435,960037,486438,281639,12840,4,521606937,589019805,455647967,144987816,475137089,7,703936,576020,1600024,2048029,512034,704035,128040,2,9398755,61732327,0,0,9,10525746792,10086942563,5380958056,9056679843,2059172003,13049616613,3818543335,6210124264,4701178408,2,115931008,790041089,9,60290008671,3864172387,14869141352,1600112607,1944254630,7988615395,1158273255,346216936,10299005480,2,99551168,224076097,12,2548450915,24250525543,1788696424,1426933736,1371420899,12378482917,12143962343,23686936934,21667690855,2843752872,2297043431,9843108328,2,207723840,1017091841,15,2406172199,15962920550,3108222822,6336862056,2648360927,1704585379,4283934948,11894139109,6594038053,1524324709,10118289766,3021220263,1331685863,10182691304,8912407080,1,836157313,13,2644874776,25701922399,12798989923,6647260774,10848520035,47656511455,13835298786,1462065379,18149513575,30384970088,4075219368,2380102120,3555609128,2,5390848,193241857,10,4931434013,49407620957,17739392867,1976866979,3568662755,442607911,2405222757,2560842088,7925889512,6294997544,1,258640257,15,10766505509,16742872675,8600962662,525977191,11857057637,33847424870,8524081123,22968416231,17215633637,8606877926,1334290663,20551948645,4859554215,510912999,2280626728,2,783978816,349928513,12,3827869286,34009773672,50932541277,31104149347,18315012071,18670909416,1187608805,842807527,1442769319,6023748008,2209323495,9147107816,1,84959808,15,3772446303,5762852451,9833903718,38168840029,1079781283,2629146595,1411487907,746858662,983787687,2106358053,7284083046,7524026728,1507285416,2263501288,2194266664,2,282457792,404515585,14,11388573273,4697990751,5203797859,19155371878,8942720872,7046895523,22316079080,3459262627,6904645863,11235617125,3880569191,1103100327,3857410535,15771691560,1,347780480,8,4761744999,6254942053,6660110312,1607719139,2405619942,1002670312,8769268070,126138856,1,233174272,13,9273218663,6224537192,6453782503,3634882725,11667622,2077931747,14090074341,4087118056,17210878245,31356504421,971676135,1847663080,4408891944,0,17,4458546723,4378351144,196343645,944027491,2452633447,23427622879,12253159,819095719,14513920229,962037992,10234583333,24375560549,15954078054,4774844776,160049574,1810319784,3151677992,2,93466880,314463297,17,41350829663,3728655971,8472639079,35874051688,47775209309,6942930782,3082442595,20586797031,6013261800,1813760163,2211973347,7571347685,4721559784,13555657064,7711615400,2936904167,2865621480,1,245097793,15,9220404838,27990370143,6247339875,8679417763,279971811,8460896231,12278802661,1210210535,9435449637,9287383397,22091602278,10085345704,555825639,208005608,2180827688,1,290829120]
private theorem ok_4 : checkLeafNats true 21578 G_17 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,0,4,89183306667613925344277,149380126289754701104165,37600278497338271958161,54749100697445013099556,22,76842,5,1216,38424,12834,12835,25637,17792076,7,207808,256010,4032021,1152035,384036,5376037,128038,230425,7,4416,25625,89631,38435,12836,115237,12838,1305635,7,11072,51224,460829,217635,25636,115238,230440,5841,6,384,665,2271,995,356,358,149,1,95,8448098,7,529472,768010,192021,320024,3456029,1600035,640036,198,2,89,93,41650,7,2112,4824,12829,4834,4835,8036,6440,166,1,93,2022419,7,1216,153629,473631,211234,390435,57636,313640,13312005,7,579136,192021,320029,3520031,384034,256038,2048039,1420803,7,67136,140829,51231,140834,249635,166439,179240,122886,7,3776,2570,2581,28189,25634,10275,23079,12672010,7,672448,3264010,1856034,2432035,4480037,1152039,192040,54409,7,3712,14425,4835,20837,8038,3239,4840,323013,7,40661,26781,100575,38563,3172,10790,33127,294417,7,30016,123231,35235,25636,27237,1638,20840,24369,7,1472,4509,4511,2595,3876,3878,4520,7808084,7,353216,1152021,832029,2368031,512034,640035,832036,7552100,7,385728,896021,2816029,192035,1600036,256038,1152039,94732,7,4928,12821,1309,3874,34597,2598,3879,27,347279360,6477111306,309366805,6600282137,8688455709,3407802403,1772556324,18342761098,2417939106,1056518822,6015505753,6876026205,164066660,12891833881,8088278565,4029507423,5990971236,1039632546,3318241443,1072863396,3616372901,552421603,1663727847,6690179365,2115381543,5353249125,2542938600,1,6592384,37,368896,6,384,665,2271,995,356,358,7,245669824,361116885,293698392,572306077,406618399,162722275,12568292,2662465,7,2112,4824,12829,4834,4835,8036,6440,7,70552064,248121930,245949273,410937117,253809634,321578659,99610919,483328130,7,385728,896021,2816029,192035,1600036,256038,1152039,7,165853056,190449930,517825177,602495453,106031139,21064871,60899176,1138689027,7,207808,256010,4032021,1152035,384036,5376037,128038,7,362171776,489065941,683187615,520842147,512438884,288225445,541506791,4915460,5,1216,38424,12834,12835,25637,6,436739101,152941986,74880035,354939364,465583653,382634856,4919301,5,1216,38424,12834,12835,25637,7,237493056,367251029,1019198301,165592927,121785122,249509795,303987876,14745862,7,4416,25625,89631,38435,12836,115237,12838,6,550569439,537138083,418499044,785641957,309769062,286346600,14747655,7,4416,25625,89631,38435,12836,115237,12838,7,495049664,198378581,235926168,1475785117,719288671,640315299,884790948,1138688072,7,207808,256010,4032021,1152035,384036,5376037,128038,7,12904640,573633418,524083989,625805144,30031330,242435684,25531685,14749705,7,4416,25625,89631,38435,12836,115237,12838,7,495003648,513735320,533481949,951665375,588113635,558236516,30813288,540672258,7,529472,768010,192021,320024,3456029,1600035,640036,7,147151424,504455690,149229397,536672605,258893218,300440547,22430567,1556609,7,1472,4509,4511,2595,3876,3878,4520,7,260849472,450878666,195361177,622441501,113771042,391142115,145001128,1138690058,7,207808,256010,4032021,1152035,384036,5376037,128038,5,257510976,438792522,182699549,154788386,529307235,56934539,7,32576,115210,35221,73635,172836,195237,57638,2,320732831,162497896,56934668,7,32576,115210,35221,73635,172836,195237,57638,4,7463065,6404767,12492067,81010600,376832524,7,33088,576021,1984029,1216031,128035,1536036,384039,7,150786432,292259992,8468511,30727138,311895843,268038116,314556456,56934477,7,32576,115210,35221,73635,172836,195237,57638,1,810231709,540672517,7,529472,768010,192021,320024,3456029,1600035,640036,4,205643658,259874456,197212125,131841189,376832078,7,33088,576021,1984029,1216031,128035,1536036,384039,7,14319936,386018520,806852639,3020706,70148451,260100708,45445925,376832143,7,33088,576021,1984029,1216031,128035,1536036,384039,5,366580106,728046621,50623906,298218212,348718181,1556999,7,1472,4509,4511,2595,3876,3878,4520,4,256091544,302681827,49565286,30021992,4916240,5,1216,38424,12834,12835,25637,7,468338816,285394773,424860637,224565919,698760291,592036388,6525991,499712064,7,353216,1152021,832029,2368031,512034,640035,832036,7,62387712,343472266,11542613,271291234,160677859,69418341,154016359,8355911,7,10048,10264,5149,26916,43557,1318,2600,3,159131736,296294365,57484323,369161,6,384,665,2271,995,356,358,4,1319260057,89109279,598981158,99109479,1138690193,7,207808,256010,4032021,1152035,384036,5376037,128038,6,34778880,167352906,142449173,344878301,190296994,208344292,1138688146,7,207808,256010,4032021,1152035,384036,5376037,128038,3,217393828,367500069,440166,4915283,5,1216,38424,12834,12835,25637,7,49758144,1191733450,871499288,520152034,958940771,285487972,344137317,14745748,7,4416,25625,89631,38435,12836,115237,12838,6,185192281,90684063,198917731,101104740,331627813,403030758,155648149,7,58688,537629,780831,550435,217636,460838,51240,6,306753817,369911455,140341731,140512292,111476581,8258470,155648525,7,58688,537629,780831,550435,217636,460838,51240,6,10284490,322217688,1010369177,2438164061,86918371,417289764,155648270,7,58688,537629,780831,550435,217636,460838,51240,4,185285983,20040995,193848614,240137192,999424523,7,265792,64021,6336029,1216031,896034,3072035,2432036,7,126224448,1259417433,959949471,120313827,248614948,120953253,309400550,999424085,7,265792,64021,6336029,1216031,896034,3072035,2432036,7,58116160,224811288,113275555,105151396,17569765,18555302,95421992,499712515,7,353216,1152021,832029,2368031,512034,640035,832036,4,522054425,18415199,216622948,251283368,434177033,7,214336,32021,2304025,960035,2144037,1088038,608039,5,1187146713,557030621,7737186,86417124,7586534,21300289,7,32192,128024,64029,44834,44835,19236,32040,1,50876327,0,0,8,4565743206,2015516900,19809118437,172902630,12253624552,18251417896,24215095656,13940271656,2,282553985,296919232,12,2313188901,24659236447,69244515,2162067046,3102590943,12380600291,1535101094,2492483752,310487270,20660664677,10800257382,590277160,3,331923713,27236352,1027523650,12,7177999971,8499177060,19164481125,15844538340,20811757798,566642980,5991315750,11076602213,17055754598,17394055527,14265346470,8734058920,1,658778883,12,16943798117,2553980774,3503486947,3115079843,4696717478,5212027108,10794485989,11851163878,2347968804,8113326373,28907456808,26411182632,2,135422848,146153218,12,5713761829,17836815972,38112167528,782075747,32970225509,8775255912,36733405151,7829174244,1458772131,328759460,1474009254,7902165350,3,307887617,183642880,331216770,5,537110116,871327907,1168496868,3149810086,2187774375,4,149297601,209581056,216608643,173975554,13,12807034406,32573556323,12806686310,6132811368,13131052902,13336201064,14402480099,429602984,5214886116,15139338469,12017207526,3658635556,4770138469,3,799237313,18093888,242363458,12,68599404121,58183063142,5182502755,4864923496,4612614307,114673829,3714840869,6204061991,41703720,909683045,1023621542,1937013159,2,362404161,225889539,10,11037087331,11628111461,7037740646,8494065256,367810531,971798694,3017881830,1257031911,5341575462,2402540008,2,242478145,74083136,11,27499828825,2269709924,968882021,4595189608,145918114,1053825188,423528675,1012685031,255236388,7024449958,5465401896,2,244621952,236160706,12,26412574297,3171022439,4031744166,3488205027,5836155108,3750815973,3398289638,8823589096,164428069,1059113317,22824302950,21078284648,2,155969027,96148674,10,13958215257,3870434919,3768490149,979241187,3320842468,10957211877,2539010278,3489810724,6870227237,123877670,2,154480896,157304131,20,10804082269,10583963235,6484391524,39491012575,13743232995,10240395238,10563454952,1143482595,14414223590,1018284263,17323460840,1752852773,9317239078,7370074408,426592613,20135373158,15863630184,4449819046,6060161448,2039024168,1,224751683,16,31403886169,19264656995,23306475110,17049147229,2832422754,2909452136,12525045731,225540263,322496680,364214500,13252520165,6696184038,2072394022,2356992296,9472883046,2205272486,3,181575297,310890947,389504962,16,14011831901,266577507,5823657826,11811198947,342620327,2407049443,6981515493,803989734,8202705189,2896189734,401041703,411851048,3183978853,6493821286,4081699238,604273192,2,107146176,382917314]
private theorem ok_5 : checkLeafNats true 21578 G_18 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,0,2,61349618973889031726100,116715546882530829157404,22,345642,7,8896,89624,19235,108837,32038,57639,25640,624076,6,7232,144021,8024,40035,16036,192037,3840025,7,62912,576014,128024,1344031,640035,256036,1728037,117539,7,22422,39000,16349,47583,25059,1830,13864,8448081,7,529472,768014,192021,320024,3456031,1600035,640036,149,1,95,12386,6,832,1048,4637,2083,548,1575,198,2,89,93,289330,7,16832,65309,46111,21795,30756,25638,37160,166,1,93,1344019,7,4032,64022,640031,224035,48037,176038,144040,256005,6,8768,12821,51222,64024,128031,12835,272003,7,10688,96022,8024,56029,88031,64035,16040,1920006,6,70464,128021,576029,256031,128037,320038,5120010,7,340672,64021,448024,320035,2048037,896038,768039,307209,7,17472,89614,25622,76824,64031,51235,115237,197,3,88,89,95,2227217,7,223424,89624,1267231,371235,102436,345637,76840,1113649,7,60736,390424,748831,185635,128036,153637,96040,9344084,7,439744,1408021,832029,2880031,128035,1600036,1024038,2688100,7,133312,384021,832024,576029,576031,128035,320036,1280012,5,66496,192021,64029,64031,512037,27,1553899520,139005973,2487603224,6015074335,3402846243,1467187236,4693426214,37504131992,13113676710,1186682197,2672588120,9867953503,5869815142,11551106472,6115243558,5839116131,5018298215,6059091935,1033254884,6153222117,404367587,6375610598,1560566052,11017427237,1228454182,10160220518,2664143400,1,208694656,40,540672256,7,529472,768014,192021,320024,3456031,1600035,640036,7,359722048,188648149,175861528,99233821,695958047,72876259,16505380,18513985,7,16832,65309,46111,21795,30756,25638,37160,7,243244864,318607384,1140535007,254290403,321215973,76398502,48561128,172032130,7,133312,384021,832024,576029,576031,128035,320036,7,54003776,138305877,190049622,62678621,248310431,134593062,31315112,39937027,6,7232,144021,8024,40035,16036,192037,7,190595392,708720142,381949205,599846360,630054367,541873699,31165476,22118660,7,8896,89624,19235,108837,32038,57639,25640,7,1351616,391544483,238644324,438687077,556098982,624718119,822733160,22122501,7,8896,89624,19235,108837,32038,57639,25640,7,411089408,853045533,878338463,310947491,691015332,227692006,352461736,245760262,7,62912,576014,128024,1344031,640035,256036,1728037,5,768356120,1864576607,782721443,525022436,1523116133,245762055,7,62912,576014,128024,1344031,640035,256036,1728037,7,533920064,3482394200,869531353,1973799263,153185571,1216249828,1282585638,39936072,6,7232,144021,8024,40035,16036,192037,6,145036181,343422744,124386589,12651423,245257253,319882919,245764105,7,62912,576014,128024,1344031,640035,256036,1728037,7,331599424,628020558,549735704,956930015,426316067,447670756,70076837,786690,6,832,1048,4637,2083,548,1575,7,344552448,114416533,495154333,492823711,70208547,61540452,204999526,71270529,7,60736,390424,748831,185635,128036,153637,96040,7,190153920,31819989,46526877,542029663,250312675,53295909,62319142,39938058,6,7232,144021,8024,40035,16036,192037,6,219712576,133216664,866846429,342615331,87757990,105471271,106496139,6,59584,128021,192024,128035,384036,448037,1,755765599,106496268,6,59584,128021,192024,128035,384036,448037,3,246053016,11758435,182116838,114688524,7,9536,192021,192024,512029,512031,64035,384036,7,188129472,493296159,112528611,105591908,249944165,86128870,5516392,106496077,6,59584,128021,192024,128035,384036,448037,3,106873176,24229661,100483238,786949,6,832,1048,4637,2083,548,1575,5,169807829,1195151256,183998053,647619046,1344648871,114688078,7,9536,192021,192024,512029,512031,64035,384036,6,655301528,945523295,287981539,479996132,538470181,4122344,114688143,7,9536,192021,192024,512029,512031,64035,384036,7,54487296,298914712,94426909,288305317,128572070,328716775,340502504,71270919,7,60736,390424,748831,185635,128036,153637,96040,4,383413208,30045539,171796326,174367976,22119440,7,8896,89624,19235,108837,32038,57639,25640,7,611401536,249173592,2919149791,1091740707,488948452,3106022,63264040,598016064,7,439744,1408021,832029,2880031,128035,1600036,1024038,7,39135232,130395157,294109656,478397087,44839205,453661478,46340072,5939271,6,7168,9624,3231,17636,30437,1640,4,144062744,336077277,149175654,149097128,540672521,7,529472,768014,192021,320024,3456031,1600035,640036,4,366491790,162365017,573455711,24619300,39938193,6,7232,144021,8024,40035,16036,192037,5,233854272,625315918,14759381,133011224,1070154343,39936146,6,7232,144021,8024,40035,16036,192037,3,419927958,149269599,479026344,172032522,7,133312,384021,832024,576029,576031,128035,320036,2,65165144,65488486,22118483,7,8896,89624,19235,108837,32038,57639,25640,7,55894080,149835918,53222307,6411364,275898021,27013862,405251559,245760148,7,62912,576014,128024,1344031,640035,256036,1728037,7,34636544,799536078,609046232,995002207,562680227,296081892,350201317,196757,5,64,1048,1567,547,548,4,329596120,682945055,79602403,647158247,197133,5,64,1048,1567,547,548,7,56593216,426371214,694580952,970051421,853465759,378450979,1092164199,196878,5,64,1048,1567,547,548,2,52554712,190998495,299008523,7,86976,32021,1824029,384031,640035,992036,448038,6,503897230,356029848,2761155871,391822115,161591268,862258023,299008271,7,86976,32021,1824029,384031,640035,992036,448038,3,109422749,23345766,274812903,299008085,7,86976,32021,1824029,384031,640035,992036,448038,6,384443800,345929117,130379359,208980643,45013862,148893799,142542977,7,223424,89624,1267231,371235,102436,345637,76840,2,12265887,147120102,49153033,7,14016,384014,12821,51222,192024,140835,128037,2,114947999,51603302,27853889,6,46016,38424,115229,38435,12838,38440,3,328005016,155553763,245629862,10651781,6,19264,32021,6424,32035,12836,70437,3,265358616,9510809,22668647,0,0,10,3009340952,13062977063,7190857256,27833706343,12289128419,3357989093,13528824166,725723558,3565902247,6385252839,2,328520705,113532352,11,11597481496,4697724445,18610865702,17901016616,3076831079,80875935711,36619147235,1489602790,11048790440,9555147239,3154991656,1,326552513,13,47924991512,12382406179,2954917413,56457737766,32571643431,8881563239,4557514598,23816472552,1043929317,6646552807,22704859558,15870544295,31166671335,2,535784641,143409472,11,13307639333,66483217959,43245557351,26901333983,6156498915,12214339558,21149915365,5093685480,6538017062,18382109032,14299470311,2,268115265,76175552,11,26639504920,9593624099,42025981477,17648584230,42540164647,2549290595,41412802531,5272967398,15350663399,16071301607,1587407336,1,211027009,12,30981436952,57730725405,11497076262,102222079527,8127244135,58900932583,2977253352,704657635,1379219685,6979844456,19195988391,51005458919,2,124397441,266940288,14,11073889823,2010342948,1607583272,18754922463,2903996643,18557158,93157671,4975393125,961042790,3058121063,2308061544,6683363752,11372968424,7142361640,1,175597121,11,1370039832,6088492573,6815213094,40004396583,11900601896,42207446631,14265207013,5523708136,11484211560,11337677224,2257041960,2,67174081,230524096,12,16957056536,52411323933,13145568806,38453093927,5031769640,1963791976,6945875939,4266219747,21031328103,3573930406,213862824,18692389351,1,243200448,15,38542566936,26865128985,15984567843,15884092965,10995013158,709449255,15491372643,6046132191,15379081187,3193014248,8895690982,6399375717,2268199334,57220917735,1897335336,2,217890177,63254400,9,21527729702,2963040483,21268748517,149612774,10271934696,507205992,6830037414,5806750119,3582679592,1,99186176,13,9579738648,2829694499,14639928871,5528098344,4317223139,8203733221,1409636582,3483937000,2818615654,11901577576,3268012519,663198184,4456094248,0,14,14148916760,14161921561,1123034655,22353315366,40783345191,63334672351,1960851683,3884943589,1025173736,10056927525,6245701992,9475418534,23637817767,30333143527,2,127969409,97421184,18,25711240733,19530544671,7011513891,11564168742,13116175911,5740967782,7747172319,16847603686,1416354019,8631597285,13022447846,1779808487,5451397352,927881575,17357797736,1878272424,7854897640,4349192744,1,169526400,16,8853091865,54979769887,16471660067,6426228260,18650777125,2631419751,37085992934,13756385509,18013821158,1615321320,4015802662,392096103,23910062440,15787330023,8832850408,1382156840,2,317998785,95261056]
private theorem ok_6 : checkLeafNats true 21578 G_21 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,0,0,21,640042,6,10944,64020,192024,192037,64038,192039,1382476,7,26304,473624,166434,102436,409637,192039,345640,1121305,7,8128,204820,112671,17954,143396,389157,250920,163,2,88,94,3840081,7,252224,64020,64024,1408031,576035,384036,256040,149,1,95,12386,6,832,1048,4637,2083,548,1575,207430,7,448,89629,16674,17955,6438,17959,33320,21376050,7,1004736,1856020,7424029,1664030,1088034,1152035,2496036,166,1,93,147,1,94,1920005,7,69568,128020,320024,384029,704031,192037,320040,4352003,7,130368,1088020,64024,1280029,64035,384038,1024040,1254406,7,49472,473629,76831,51234,76837,140838,102440,172810,7,11648,16024,9635,68837,30438,28839,1640,19968009,7,1114304,3264020,3008024,64035,1024036,7296037,4992040,422469,7,3136,73624,67229,124831,22435,12836,76840,416017,6,37824,64020,16030,112031,32036,48040,486484,7,25792,135709,74271,40994,5155,89636,92200,102500,7,5568,44824,32029,12831,6434,19236,19240,2227212,7,112704,947224,192031,371234,128036,896037,460840,28,1357246464,2977329172,148131864,5803618333,4114726943,4930887715,229122084,6190765599,5731481122,1002444326,242648616,9666250594,5436241764,8196224870,17401489256,7019419555,7512651749,5853386727,4725594276,10659301669,4832233766,16618543461,14300395878,3498752360,3524503974,2880317864,11692763624,1902291496,0,39,245760256,7,252224,64020,64024,1408031,576035,384036,256040,7,378149504,157616852,1028485405,525388831,91793379,44720294,350397480,1368064065,7,1004736,1856020,7424029,1664030,1088034,1152035,2496036,7,169744384,571718164,362191832,728839775,18892195,97712550,346125288,6553730,7,5568,44824,32029,12831,6434,19236,19240,7,16476608,322684568,128134494,263610719,7789858,56527140,304297061,88474627,7,26304,473624,166434,102436,409637,192039,345640,7,182754240,354287064,96579555,422873253,135940966,106829863,320628392,40960260,6,10944,64020,192024,192037,64038,192039,7,1734080,376461844,1653707160,67891746,1260267684,490493349,1517869734,40964101,6,10944,64020,192024,192037,64038,192039,7,388562880,486583636,714047832,280318434,858990692,5177253,341625510,71762182,7,8128,204820,112671,17954,143396,389157,250920,5,1414397528,3413438559,1439117987,960868708,2071783845,71763975,7,8128,204820,112671,17954,143396,389157,250920,7,565075008,215910612,1059494680,2321451037,400701923,387099620,120599270,88473672,7,26304,473624,166434,102436,409637,192039,345640,7,52705664,130024664,328292189,157777119,140557797,537597607,227987816,71766025,7,8128,204820,112671,17954,143396,389157,250920,7,361073344,972226644,1728098328,992306335,1377638948,171804453,662688936,786690,6,832,1048,4637,2083,548,1575,7,390242752,948884317,568170335,104596323,140491876,201553446,164873512,61440129,7,45248,128020,288024,416031,32035,128036,32040,7,220322176,11736020,422707229,255149726,251729123,136923620,47290278,88475658,7,26304,473624,166434,102436,409637,192039,345640,7,107981440,713619096,224246114,368236195,78725860,642765477,67403880,36372619,7,23488,79384,20515,128036,145957,61479,30760,3,589461343,12361315,46576936,36372748,7,23488,79384,20515,128036,145957,61479,30760,4,126564888,12508515,199545126,167851240,26214924,7,3648,83224,147229,89631,19234,108836,57640,7,267433024,356463832,177141727,402020643,27863716,728056485,156079336,36372557,7,23488,79384,20515,128036,145957,61479,30760,2,382178269,127298150,786949,6,832,1048,4637,2083,548,1575,5,1584641560,608792349,282450661,575576166,1433458919,26214478,7,3648,83224,147229,89631,19234,108836,57640,6,466347544,1064131231,124847267,553634468,959565797,76959016,26214543,7,3648,83224,147229,89631,19234,108836,57640,6,185035480,970274909,386665636,459527461,251550630,225596839,61440519,7,45248,128020,288024,416031,32035,128036,32040,2,191222872,142946013,40961040,6,10944,64020,192024,192037,64038,192039,7,561307520,74011412,690678168,2872736479,653473635,593638244,158994534,31129664,7,25792,135709,74271,40994,5155,89636,92200,7,19302912,38618516,7784792,177356701,140580191,164508452,227759077,409600071,7,485184,64020,640024,192029,192031,1280036,2176037,2,104936088,107415709,245760521,7,252224,64020,64024,1408031,576035,384036,256040,4,955407455,343973028,390194469,696763176,88475793,7,26304,473624,166434,102436,409637,192039,345640,7,262308160,36276948,846971096,110262434,342816164,20171237,308302182,6554122,7,5568,44824,32029,12831,6434,19236,19240,1,38118118,40960082,6,10944,64020,192024,192037,64038,192039,2,118336421,565152231,71762067,7,8128,204820,112671,17954,143396,389157,250920,4,95559459,136242340,242840997,124076008,196756,5,64,1048,1567,547,548,4,102373080,295626207,89381859,249645288,197133,5,64,1048,1567,547,548,7,8227200,291303832,2324304349,451902499,495340196,71773798,678183143,196878,5,64,1048,1567,547,548,5,50853720,744934879,7025059,23970404,25639720,31130123,7,8384,199709,35871,28194,94755,76836,2600,7,14481344,2594427295,405340131,548681956,103031973,48646310,175762408,31129871,7,8384,199709,35871,28194,94755,76836,2600,1,607641693,31129684,7,8384,199709,35871,28194,94755,76836,2600,6,508552728,31204061,61974499,8406694,973063975,151653160,26626177,6,37824,64020,16030,112031,32036,48040,1,44495014,1277953033,7,547904,1344020,3392024,1984035,1792036,6528037,4992040,3,131995935,44388323,102614248,327681089,7,489536,576020,576024,1536029,192035,128038,768039,2,301071512,267434726,181864581,7,368192,281624,256035,179236,1113637,768039,384040,2,111933464,64967208,0,0,12,13899179556,20245292581,31979362151,2009507811,32536119268,3946023139,16521640165,2955491686,19813517672,1754425766,32863840743,8374889000,0,13,27109811741,2678941219,353289764,17181189670,12495435622,39612155751,62562961375,14271735779,3136010216,9244956968,12932819303,21852297703,2971482664,0,18,61952874008,55282452006,65298753063,15764370984,4611012445,10077665125,24012683110,21602760551,20296271844,3830872291,14154582244,3951831332,18662451559,16674859368,17157331366,26290362791,52735736295,32812898792,0,13,18674165285,39397013031,3645466467,17709660007,1717237727,986843364,7559964965,2031298854,17256450405,40408369511,2524223911,29842856423,14478105064,0,16,4612199960,5277120029,47517304357,4579280422,58569373223,6916003683,9637517158,15175870435,10949851108,1295620323,31666329957,84578990439,3403712872,70251829735,6099311080,1220393512,0,13,22804518424,96086689309,36491961895,3980687197,18681866086,52116866919,18760443871,11006134568,14275516773,70937643367,1053063590,35594140135,4055517736,0,16,9777366552,2577221149,16858428964,14179329893,15384221663,6044166120,1188112611,15189919972,7041943848,22443776357,1210906982,30832585063,25463572840,743041446,11109444071,14694578728,0,13,23239534109,13576496676,14202762789,1859671590,17165649447,347768675,7537686374,1211492328,7022663974,8943798629,24478148967,4588919272,6400522792,0,14,10943923736,74997200413,2247456294,8596088675,40037009254,17966151527,818821096,2174490851,885016870,22681168229,18521663847,5696616808,5306743206,3021908520,0,17,63122605592,7982319139,3520140836,17401783845,27805513254,41164355111,4243736483,3104766179,8184203494,4892621092,49063225701,48932776295,10966747496,3177142694,4614551976,35398773223,8955779624,0,11,3776575011,35076326949,19126031910,8811157031,3582740008,5994313574,423385315,16237525221,1276492069,5450975654,1929738792,0,9,18047493656,4323067423,15377028644,3579783139,7219583205,209066276,7541926245,19873737191,2210740776,0,21,17362933272,11875890717,3075323427,26561156646,23290824231,12861920808,46035498855,300046184,82168969183,5730367459,2156853220,17098975208,1973889251,3436669221,1094732133,8365861223,3986127270,4572899751,26902612455,18778814952,1075001896,0,18,23454795293,6628259359,1692087842,1426515492,13600900646,45195171677,18091140966,18862061415,6208313320,140687588,1977346277,6671026470,6841780581,1057257830,1560815976,6996113830,11265280488,5350812200,0,19,38229517855,23243322915,4499744292,23568033317,10300634664,10159490916,1165145958,32446470051,6823667622,4318713827,320784611,6637201637,13434050853,975149350,1091950888,15575902565,8996583783,54079191527,2247473704,0]
private theorem ok_7 : checkLeafNats true 21578 G_22 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,0,2,149362549903733480930322,57287047856834158017537,22,76842,5,1216,38424,12834,12835,25637,672076,7,11968,144010,48025,32034,8035,136037,120040,1024025,7,19264,12825,422431,185635,76836,531237,44840,307235,6,2368,25624,115229,51235,12836,115239,1024081,7,67904,12825,422431,185635,76836,19237,44840,149,1,95,1689698,7,106816,192010,25624,729629,320035,128036,38440,15302,6,6173,671,1122,1571,2278,2856,230450,7,12352,102429,12835,64036,12837,38438,64039,166,1,93,35987,7,4509,7647,4130,7587,1124,1510,12135,1305605,7,57664,268829,204831,12835,64038,435239,204840,652803,7,33728,115229,25631,83235,89638,217639,25640,2124806,7,81984,729629,128034,25637,345638,281639,230440,2816010,7,172352,576010,64025,64034,256035,960037,320038,12809,5,896,1635,4837,3239,1640,1305669,7,7616,345629,294431,140835,51238,217639,294440,145937,7,14912,53791,2594,17955,11556,8997,26919,307249,7,17984,51224,38429,76831,25635,64036,115239,5196884,7,260288,1139229,1292831,665634,486435,448036,921640,230500,7,13376,32024,96029,19231,6435,25636,38440,265612,7,15104,46429,12834,108837,8038,1639,49640,26,804147200,3934568472,9817083933,2623602723,1548378148,2462511142,4054437928,5053801123,2549453476,1488151206,4548424360,9576707613,12813387298,1790866980,299566630,5935998818,12070041448,2578491364,6388037796,7765104806,1103243494,2199718120,5230606629,178112806,174004581,10762967398,2,159668352,255525569,39,65536256,7,67904,12825,422431,185635,76836,19237,44840,7,346095424,138884376,994129757,460028895,21663525,208712998,443410728,14745665,7,12352,102429,12835,64036,12837,38438,64039,7,129884096,941166232,953912671,100384227,364615780,645645542,235052008,14745730,7,13376,32024,96029,19231,6435,25636,38440,7,28401088,477559261,382779295,55242339,11672420,345747750,531992872,43009027,7,11968,144010,48025,32034,8035,136037,120040,7,301836736,449694040,740658009,2079780,355600741,504026727,416511656,4915460,5,1216,38424,12834,12835,25637,6,210542986,2839202,600112932,408292901,636624742,92669736,4919301,5,1216,38424,12834,12835,25637,7,296590784,1400157656,1063799071,358617698,891577764,961218534,506593384,65536262,7,19264,12825,422431,185635,76836,531237,44840,5,433336867,841678500,430851685,1073223975,225562216,65538055,7,19264,12825,422431,185635,76836,531237,44840,7,543987072,2705480472,1996353055,252222883,1167386852,1265443046,45870696,43008072,7,11968,144010,48025,32034,8035,136037,120040,7,106066304,714269450,243251288,152051490,93718692,34189477,346034472,65540105,7,19264,12825,422431,185635,76836,531237,44840,7,437471936,1994644312,1399453919,450714083,1317384868,775735334,378740007,108134658,7,106816,192010,25624,729629,320035,128036,38440,7,297129152,1842672472,498295199,450173026,150345700,355294182,175514216,19660929,7,17984,51224,38429,76831,25635,64036,115239,7,235782592,1129279384,1445663,17734114,195010596,612468902,165348839,43010058,7,11968,144010,48025,32034,8035,136037,120040,5,162115072,147155608,27538978,132839844,617144871,73728139,7,44096,128010,64024,64035,256036,256037,64040,3,290850783,182183271,92714280,73728268,7,44096,128010,64024,64035,256036,256037,64040,3,43373411,288520806,132382888,33260044,7,5824,221469,102431,3874,12835,107556,65320,7,246542656,591674136,767582623,438966755,76376676,682769509,54779366,73728077,7,44096,128010,64024,64035,256036,256037,64040,2,283673181,168614822,108134917,7,106816,192010,25624,729629,320035,128036,38440,4,621130072,398434525,64844196,98225254,33259598,7,5824,221469,102431,3874,12835,107556,65320,6,111136409,411989791,472335652,457248805,367130279,190198824,33259663,7,5824,221469,102431,3874,12835,107556,65320,5,696522264,818869149,703515172,883604261,547292326,14746128,7,12352,102429,12835,64036,12837,38438,64039,4,184651615,55679907,325731940,1166127079,19661319,7,17984,51224,38429,76831,25635,64036,115239,2,796348888,48787043,4916240,5,1216,38424,12834,12835,25637,7,518580608,1003970648,1704105881,1264408669,1133764452,254033830,1762523175,332595264,7,260288,1139229,1292831,665634,486435,448036,921640,7,1130816,550114392,74831261,179416290,77660324,59561126,128103976,19660871,6,23616,25624,12829,64036,102437,12839,2,80904216,509528093,65536521,7,67904,12825,422431,185635,76836,19237,44840,4,433692895,70632100,86487207,617223528,43010193,7,11968,144010,48025,32034,8035,136037,120040,5,78517376,1023392266,75913827,141527590,57531368,43008146,7,11968,144010,48025,32034,8035,136037,120040,4,444753048,980674911,520382820,217931238,14746122,7,13376,32024,96029,19231,6435,25636,38440,2,103886232,86613028,4915283,5,1216,38424,12834,12835,25637,7,10199488,357276042,2410009368,1007812324,263263845,1576438950,214613288,65536148,7,19264,12825,422431,185635,76836,531237,44840,5,182247075,303708516,271124837,1109222247,399597736,196757,5,64,1048,1567,547,548,5,461244191,264682979,126198436,26316903,148943016,197133,5,64,1048,1567,547,548,6,18107672,2439110877,315194851,561877860,291165478,256059624,196878,5,64,1048,1567,547,548,2,631120479,65324967,332595723,7,89152,2124829,396831,307234,1024035,806436,25640,7,74229312,632169752,1463518943,73268003,722183652,719761958,645685800,332595471,7,89152,2124829,396831,307234,1024035,806436,25640,2,119307229,114032998,332595285,7,89152,2124829,396831,307234,1024035,806436,25640,6,430358488,25742627,153548964,26629477,357921190,147610152,9341057,7,14912,53791,2594,17955,11556,8997,26919,2,230411238,95317032,3277833,5,1728,9635,16037,6439,9640,4,241874909,46412836,106347686,190851048,0,0,13,170014244,5940287014,3662095971,988424163,1671760100,16624339173,5258651878,22609459431,31312828711,35723463015,377588134,61487454695,6671243816,0,10,30947431974,1260259558,16742852839,13689264422,665151784,382683493,7219231142,2821085607,11405523431,1586203176,2,1328589120,2453505,16,1364362790,25319364136,36505909085,18072455014,22318200804,16169592805,112863459,6638745828,9493858596,21377341735,7466096936,45165402471,10760038760,8310499750,12652439976,4940974567,1,76601281,13,3788822374,1788946280,2219165859,5574191332,7078480101,2716739814,903907621,7466817830,34087270695,1285147046,17846446503,39725464039,2131089960,1,441116289,13,14801933862,12296337251,10147493732,34018076517,1293133988,1443768550,5425871079,1711761640,614697252,440904038,4484303270,139372967,8437357032,2,627370944,291486913,9,19032397350,774469859,6733990116,2904770790,16425654503,5247457573,747252006,9004099880,23492725223,2,762122560,389166593,13,38091548196,42402129447,2403506403,12667472100,3556059366,3836188904,5418879268,2641021222,4985772390,31934886,2006579687,28092631528,14350301736,2,510562624,168391169,12,1936418342,3117389987,7028013284,10730707173,31296600357,4320696614,15834368295,4991826216,1399454053,54754236775,3873466792,10047654440,2,92927360,432168321,10,6390535718,7040120803,1184483555,6652246247,3258550564,6841395496,3102226792,85420454,1531644327,12239882727,2,301831552,97532993,12,4624578083,22724347431,5219178339,3552610276,9367681254,4288215272,4308175140,14489975143,4948867494,21487995303,9171675560,8432990760,2,873247232,279390209,12,2113832486,793458534,917846243,5624232165,20931983591,1610340644,1398348071,5309385061,24172878183,2142214566,9153092008,7855966760,0,13,5726651942,2107857123,4527016164,8598460645,6894700775,1031358756,11982108965,8270350694,5461997990,15631194535,5077277096,14442138087,377264680,1,207740417,20,5859391016,13388011107,22476023396,75067303527,8843376477,6959179622,8082859880,9119262694,1550534883,90118372,9264117989,7841458407,2011662568,5683411236,2917513509,38251850023,8850729317,9768913318,11874634152,70442838503,2,258428800,87842305,16,3613460006,11469571683,23930369885,14720583526,7681542120,284158179,3893729508,10451359973,195471591,906516712,3788806437,939563302,2257140008,4755667367,14108764648,8013924904,2,98614464,233891521,16,10061809177,1589151267,9872733733,9485403686,12136678951,3811469158,5368022888,609925347,2343934181,5954775271,8552368421,2438916391,13636643173,13638486438,6479628712,7353535016,1,61553793]
private theorem ok_8 : checkLeafNats true 21578 G_23 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,0,0,0,22,576042,7,11072,176010,64024,40035,16036,136037,56040,624076,6,7232,144021,8024,40035,16036,192037,1792025,7,27456,768014,144035,128036,368037,352039,112040,204835,7,1728,44824,44829,32031,32035,38439,12840,8448081,7,529472,768014,192021,320024,3456031,1600035,640036,149,1,95,8448098,7,529472,768010,192021,320024,3456029,1600035,640036,198,2,89,93,129970,7,7616,36189,11871,2914,9635,15716,16040,166,1,93,182419,7,1088,64031,4834,25635,12838,11239,17640,1280005,7,46016,192021,64024,128029,256031,64035,512039,800003,7,39616,32021,128029,32031,112035,96038,288039,716806,7,25536,64021,192029,12831,25634,102438,102439,18048010,7,1099328,3456010,192021,448034,1792035,6272037,2112038,35209,7,2112,9614,1621,4824,4835,11237,8039,197,3,88,89,95,537617,7,54592,64014,166431,51235,38436,89639,25640,512049,7,30272,140824,192031,38435,89636,115239,25640,7808084,7,353216,1152021,832029,2368031,512034,640035,832036,2688100,7,133312,384021,832024,576029,576031,128035,320036,1280012,5,66496,192021,64029,64031,512037,28,781922304,3721314314,3098517525,284020760,3769970717,4083019811,67772452,12174271114,2527462050,79688356,12276843173,4854338214,26472080270,7390614437,1423049638,9389851560,2250634596,171488616,1156769314,7540172326,1595733858,5859972964,985606308,1623333032,715340003,1452591333,4723984677,2716088742,0,40,540672256,7,529472,768014,192021,320024,3456031,1600035,640036,7,221576000,76515534,232826709,825984408,779603231,101423459,79394086,8314945,7,7616,36189,11871,2914,9635,15716,16040,7,173542848,242698965,147846296,598909087,11928034,16683364,199256037,172032130,7,133312,384021,832024,576029,576031,128035,320036,7,113323840,921789194,613985294,625092824,320599577,636422943,371548134,39937027,6,7232,144021,8024,40035,16036,192037,7,345914048,710683086,319160405,791252120,776932895,455378531,122807140,36864260,7,11072,176010,64024,40035,16036,136037,56040,5,121962457,55567780,256710629,109944550,79390248,36868101,7,11072,176010,64024,40035,16036,136037,56040,7,257940544,204422094,619907669,49289375,151690851,122779940,16568998,114688262,7,27456,768014,144035,128036,368037,352039,112040,4,129890851,100483044,424154469,64358631,114690055,7,27456,768014,144035,128036,368037,352039,112040,7,477366784,712576078,1129942808,157735705,720935071,497384739,599322980,39936072,6,7232,144021,8024,40035,16036,192037,6,142799434,550563349,1047702744,43181474,417784036,256383333,114692105,7,27456,768014,144035,128036,368037,352039,112040,7,300264768,104969802,573765973,10002841,33874722,207442084,196628328,540672258,7,529472,768010,192021,320024,3456029,1600035,640036,7,208122112,161005845,601930909,92341599,21702819,219484324,224668454,32768129,7,30272,140824,192031,38435,89636,115239,25640,7,204535552,6010378,146658062,261366552,447300381,90661477,176723622,39938058,6,7232,144021,8024,40035,16036,192037,5,325770432,289964949,609881880,426207204,885085926,106496139,6,59584,128021,192024,128035,384036,448037,2,509324831,213164391,106496268,6,59584,128021,192024,128035,384036,448037,3,60533987,96997606,317035303,114688524,7,9536,192021,192024,512029,512031,64035,384036,7,167331968,59057038,132346840,404802911,237121635,232016036,227983656,106496077,6,59584,128021,192024,128035,384036,448037,3,20021400,208542169,565239517,540672517,7,529472,768010,192021,320024,3456029,1600035,640036,2,589621592,319582489,114688078,7,9536,192021,192024,512029,512031,64035,384036,5,737556888,606428511,261589924,274367205,246302567,114688143,7,9536,192021,192024,512029,512031,64035,384036,5,66772888,170070749,293004068,155367654,48773096,8315408,7,7616,36189,11871,2914,9635,15716,16040,4,237102307,201089060,788986471,88373288,32768519,7,30272,140824,192031,38435,89636,115239,25640,5,370259416,140923357,125503139,101818918,434426024,36865040,7,11072,176010,64024,40035,16036,136037,56040,7,468497024,661009290,156831453,418426339,529291684,115009894,187549992,499712064,7,353216,1152021,832029,2368031,512034,640035,832036,7,137473792,182010378,42721230,149831381,5700322,242894886,15973031,19660871,6,23616,25624,12829,64036,102437,12839,4,192579928,43950045,12699812,47568104,540672521,7,529472,768014,192021,320024,3456031,1600035,640036,2,132376,94880415,39938193,6,7232,144021,8024,40035,16036,192037,6,42060032,397140490,62087385,342009757,18774114,297532964,39936146,6,7232,144021,8024,40035,16036,192037,3,1016955982,35163871,154096226,172032522,7,133312,384021,832024,576029,576031,128035,320036,3,333499416,115400678,73096232,36864083,7,11072,176010,64024,40035,16036,136037,56040,7,112447296,1004740682,800579992,85302755,704338852,590181222,316176744,114688148,7,27456,768014,144035,128036,368037,352039,112040,7,82244352,1347522830,982617368,517561759,539639715,655517220,783524071,196757,5,64,1048,1567,547,548,4,211072797,439400479,304789283,119466980,197133,5,64,1048,1567,547,548,7,101392704,477495509,261521176,464476061,25784351,120290339,280896356,196878,5,64,1048,1567,547,548,3,127235416,80318244,103114983,999424523,7,265792,64021,6336029,1216031,896034,3072035,2432036,7,134091200,105261454,413562837,508958559,5978339,213157220,120375654,999424271,7,265792,64021,6336029,1216031,896034,3072035,2432036,2,58271449,90768036,999424085,7,265792,64021,6336029,1216031,896034,3072035,2432036,5,74071064,24439965,164551715,86555684,181309992,34408577,7,54592,64014,166431,51235,38436,89639,25640,3,160525785,41790627,64218086,7209993,7,2112,46094,7701,23064,23075,25637,10279,3,173813913,107465949,307873574,67585089,7,110656,48010,112024,288029,80035,32036,96040,3,247881880,290783011,141519462,0,0,11,10518939160,1247864356,6903863267,1969768676,2627672293,10053077223,6909311208,20600998183,37226650087,10432555496,6448785960,0,14,21248615960,269026851,6508463652,14404896293,14134060582,16629454376,9646327391,5813442527,1772181731,4099672292,3606915304,4157983016,15536286053,12044921384,0,17,2355770726,285062504,22546699811,1191286308,36282898022,15284917864,43299010397,1474021222,16416389092,1727354856,37599459,1851439332,4053453029,6461856036,11479046439,8268228967,31864101351,0,11,3290502681,15424267813,25102964703,11301079011,61839656935,7842105572,31998068967,6375250214,12853397799,36055431656,131299880,0,13,8706974628,117962264,284431910,5804861027,4831704679,36684937183,5718661091,3174189284,2928871716,8271595813,4823447847,117832037,1714428264,0,13,6100330008,193463844,1247430883,10087758052,24444737767,3599407336,1050978596,13353351461,19627919655,2530441512,26009049445,34685323751,5475428840,0,15,6297286168,2671146527,3994637860,2083640931,22400939999,878102499,1432119459,68016358,13020784932,9318959398,2864073000,13922732389,9209145704,973392296,2946239016,0,12,13541205528,28713051677,12626073124,18043389478,8806901288,3670366436,10219645157,5552974118,10864486695,605706536,16746367335,8918776360,0,11,23186716184,2928723491,6712198692,13420250662,15068378664,8990914152,218568933,2109061351,1757833508,9377376549,12411218407,0,15,4409341464,7785555481,11243902500,593512675,4924152037,3434170598,9551497447,1064691944,3332520228,25468946789,3996977575,415443368,32122325479,7672109544,7029086760,0,14,2465015320,137180708,2643625509,14587827752,6643398883,1462851812,17039735013,8539158760,711805220,3807263013,6284093736,29208611173,12797831656,8842889768,0,14,116979234,7106229796,110515811,3233564899,8413731044,14218385637,20052662503,3058002152,17841817893,1081014567,4588812584,27781409125,770517352,30685026791,0,19,3089724776,37466912280,1365931555,15565047332,4628899365,20508173862,4863112744,4967618147,13219538536,6759315293,14940067686,15730575327,4429109475,23602530535,5607291172,28407564583,7356164453,5773367655,33859680743,0,19,713381405,6995007014,137381416,40558982759,7240529757,6401533919,599779555,4099041508,4754360549,9763449062,869169384,2617735460,7262423333,2916632870,9647208805,3133553000,1284204968,1848388071,1267755560,0,19,19967768089,6124582436,7769376293,6247986726,3186398760,26990827097,7578282212,6004570341,14765455591,7970429160,1192364324,6194682149,6687021352,7182920037,6267861351,14638233960,1570273767,2147670504,3494570536,0]
private theorem ok_9 : checkLeafNats true 21578 G_24 L_9 = true := by decide +kernel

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
  have hG0 : G_5.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-1095, 1000, 1000, 1000, 2000, 1000, 1000⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨-515, 2000, -1000, 2000, 1000, -2000, -1000⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_0 ok_0)
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_10 hG0 hG L_1 ok_1))
    (fun _ hG0 hG => split_step ⟨-315, 0, 2000, 0, 0, 0, -1000⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-420, 2000, 0, 1000, 0, -2000, 0⟩ G_11 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-2010, 3000, 2000, 1000, 2000, 3000, 3000⟩ G_13 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_2 ok_2)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_16 hG0 hG L_3 ok_3))
        (fun _ hG0 hG => split_step ⟨-2440, 4000, 3000, 2000, 2000, 2000, 2000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_4 ok_4)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_18 hG0 hG L_5 ok_5)))
      (fun _ hG0 hG => split_step ⟨-1120, 2000, 1000, 1000, 1000, 1000, 1000⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨1910, -1000, -3000, -1000, -2000, -3000, -4000⟩ G_19 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_6 ok_6)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_7 ok_7))
        (fun _ hG0 hG => split_step ⟨-2205, 2000, 4000, 1000, 2000, 3000, 3000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_8 ok_8)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_24 hG0 hG L_9 ok_9))))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
