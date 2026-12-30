import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_Proof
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
  [⟨1000, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1000, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1000, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1000⟩, ⟨1000, -1000, -1000, -1000, -1000, -1000, -1000⟩, ⟨922, -1000, -1000, -1000, 0, -1000, -1000⟩, ⟨-814, 1000, 1000, 1000, 0, 1000, 1000⟩, ⟨-252, 1000, 0, 0, 0, 0, 0⟩, ⟨313, -1000, 0, 0, 0, 0, 0⟩, ⟨89, 2000, -1000, -1000, 0, -1000, -1000⟩, ⟨67, -2000, 1000, 1000, 0, 1000, 1000⟩, ⟨-252, 0, 1000, 0, 0, 1000, 0⟩, ⟨313, 0, -1000, 0, 0, -1000, 0⟩, ⟨89, -1000, 2000, -1000, 0, 2000, -1000⟩, ⟨67, 1000, -2000, 1000, 0, -2000, 1000⟩, ⟨-252, 0, 0, 1000, 0, 0, 1000⟩, ⟨313, 0, 0, -1000, 0, 0, -1000⟩, ⟨89, -1000, -1000, 2000, 0, -1000, 2000⟩, ⟨67, 1000, 1000, -2000, 0, 1000, -2000⟩, ⟨782, -1000, -1000, -1000, -1000, 0, 0⟩, ⟨-715, 1000, 1000, 1000, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, -1000⟩]

private def initFacets : List V7 :=
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨500, -1000, -1000, 0, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩, ⟨500, 0, -1000, -1000, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, 0⟩, ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩, ⟨-500, 0, 0, 1000, 1000, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩, ⟨-1180, 1000, -1000, 2000, 2000, 3000, 0⟩, ⟨1230, -2000, -2000, -1000, 1000, -1000, -2000⟩]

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
    (hz0 : Efn 1 4 = 0) (hz1 : Efn 2 5 = 0)
    (hz2 : Efn 3 6 = 0)
    (hz3 : Efn 4 5 = 0) (hz4 : Efn 4 6 = 0) (hz5 : Efn 5 6 = 0) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
    ((edgesOf false).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
  rw [sum_fin7_lt (fun i j => f i j * Efn i j)]
  simp only [edgesOf, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hz0, hz1, hz2, hz3, hz4, hz5, mul_zero, zero_add, add_zero]
  abel

private lemma baseFacets_nonneg (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hz_sum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5) (hz6 : 0 ≤ z6)
    (hC3_lo : (78 : ℚ) / 1000 ≤ z3 + z6)
    (hC3_hi : z3 + z6 ≤ 186 / 1000)
    (h0 : (252 : ℚ) / 1000 ≤ z0 ∧ z0 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z0) + (z3 + z6) ∧
      3 * (z0) + (z3 + z6) ≤ 1067 / 1000)
    (h1 : (252 : ℚ) / 1000 ≤ z1 + z4 ∧ z1 + z4 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z1 + z4) + (z3 + z6) ∧
      3 * (z1 + z4) + (z3 + z6) ≤ 1067 / 1000)
    (h2 : (252 : ℚ) / 1000 ≤ z2 + z5 ∧ z2 + z5 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z2 + z5) + (z3 + z6) ∧
      3 * (z2 + z5) + (z3 + z6) ≤ 1067 / 1000)
    (ha_lo : (218 : ℚ) / 1000 ≤ z4 + z5 + z6) (ha_hi : z4 + z5 + z6 ≤ 285 / 1000)
    (hsym : z5 ≤ z4) :
    ∀ g ∈ baseFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5 := by
  rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
  rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
  rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
  intro g hg
  simp only [baseFacets, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · simp only [evalLin]; norm_num; linarith only [hsym]
  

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
    (col : G.Coloring (Fin 4)) (u : V) (hu_col : col u = 0)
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
    (hsym : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard)
    (hobj_lt : 100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet u).ncard < 21658 * Fintype.card V ^ 2)
    (hIncl : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ -59 * N + 50 * c 0 - 50 * c 1 + 100 * c 2 + 100 * c 3 + 150 * a 1 ∧ 0 ≤ 123 * N - 200 * c 0 - 200 * c 1 - 100 * c 2 + 100 * c 3 - 100 * a 1 - 200 * a 2))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       True)
    (hCert : ∀ (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ),
      0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → 0 ≤ z4 → 0 ≤ z5 → 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5 →
      (∀ i j, 0 ≤ Efn i j) →
      ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 →
      ((edgesOf false).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf false).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf false).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      (∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
        0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
        0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
        evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
          50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) →
      (∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) →
      True →
      (21658 : ℚ) / 100000 ≤
        ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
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
    match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 3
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
  have hAf_no_colu : ∀ w ∈ Af, col w ≠ 0 := by
    intro w hw hcw
    simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact col.valid hw (hu_col.trans hcw.symm)
  have hP_part : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hw : G.Adj u w
    · have hne := hAf_no_colu w (by simp [Af, hw])
      generalize hc : col w = k; fin_cases k
      · exact absurd hc hne
      · exact ⟨4, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨5, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨6, by simp [P, cellCol, Cf, Af, hc, hw]⟩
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
        · exact absurd hc hne
        · exact Or.inl (Or.inl (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inl (Or.inr (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inr (by simp [P, cellCol, Cf, Af, hc, hw])
      · rintro ((hw | hw) | hw)
        · exact hP_sub_Af 4 (by decide) hw
        · exact hP_sub_Af 5 (by decide) hw
        · exact hP_sub_Af 6 (by decide) hw
    rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP_disj 4 6 (by decide), hP_disj 5 6 (by decide)⟩),
      Finset.card_union_of_disjoint (hP_disj 4 5 (by decide))]
  have ha_eq : ((G.neighborSet u).ncard : ℚ) / n = z 4 + z 5 + z 6 := by
    rw [hAf_ncard, hAf_split]; dsimp [z]; push_cast; ring
  have hcolu_empty : #(Cf 0 ∩ Af) = 0 := by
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
  have hP4_nc : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard = #(P 4) := by
    have heq : ({w : V | col w = 1 ∧ G.Adj u w} : Set V) = (P 4 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP5_nc : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard = #(P 5) := by
    have heq : ({w : V | col w = 2 ∧ G.Adj u w} : Set V) = (P 5 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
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
      ((edgesOf false).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
    intro f
    have hzero : ∀ i j : Fin 7, i.val < j.val → (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → Efn i.val j.val = 0 := by
      intro i j _ h; rw [hEfn_fin, hforb i j h]; simp
    exact sum_fin7_eq_edgesOf Efn f
      (hzero 1 4 (by decide) (Or.inl rfl))
      (hzero 2 5 (by decide) (Or.inl rfl))
      (hzero 3 6 (by decide) (Or.inl rfl))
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
    have hc0 : (#(Cf 0) : ℚ) / n = z 0 := by
      have h := hCf_split 0; rw [hcolu_empty] at h
      have hp : #(Cf 0) = #(P 0) := by dsimp [P, cellCol]; omega
      dsimp [z]; rw [hp]
    have hc1 : (#(Cf 1) : ℚ) / n = z 1 + z 4 := by have h := hCf_split 1; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc2 : (#(Cf 2) : ℚ) / n = z 2 + z 5 := by have h := hCf_split 2; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc3 : (#(Cf 3) : ℚ) / n = z 3 + z 6 := by have h := hCf_split 3; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hsym_q : z 5 ≤ z 4 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP4_nc, ← hP5_nc]; exact_mod_cast hsym
    rw [hc0, hc3] at h0; rw [hc1, hc3] at h1; rw [hc2, hc3] at h2; rw [hc3] at hC3_lo_q hC3_hi_q
    rw [ha_eq] at ha_lo_q ha_hi_q
    exact baseFacets_nonneg (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) hz_sum
      (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (hz_nn 6)
      hC3_lo_q hC3_hi_q h0 h1 h2 ha_lo_q ha_hi_q hsym_q
  have hInit_nn : ∀ g ∈ initFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    dsimp only at hIncl
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hIncl
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · rw [hhp_iff]; dsimp only; linarith only [hi11]
      · rw [hhp_iff]; dsimp only; linarith only [hi12]
  have hExcl_z : True := by
    trivial
  -- hcut_sound, heV_hi, heA4/5/6 (reused identically!)
  have hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      0 ≤ evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ≤
        50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum := by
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
      simp only [isIndepMask, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hTm_ind
      rcases hTm_ind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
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
    have hRHS_eq : ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum =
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
  have heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 := by
    have h1 : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum = (G.edgeSet.ncard : ℚ) / n ^ 2 := by
      rw [heV]; have h2 := hsum_all_eq_edges (fun _ _ => (1 : ℚ)); simp only [one_mul] at h2; exact h2.symm
    rw [h1, div_le_iff₀ hn2_q]
    have : (100000 * G.edgeSet.ncard : ℚ) < 11335 * n ^ 2 := by dsimp only [n]; exact_mod_cast he11335
    linarith only [this]
  have heAq_bound : ∀ q : Fin 7, 4 ≤ q.val →
      ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum ≤
      z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
    intro q hq4
    have hsum_q : ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
        (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 := by
      have h1 := hsum_all_eq_edges (fun i j => if i == q.val || j == q.val then (1 : ℚ) else 0)
      have h1' : ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
          ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0 := by
        have hmap : ((edgesOf false).map (fun e => (if e.1 == q.val || e.2.1 == q.val then (1 : ℚ) else 0) * Efn e.1 e.2.1)).sum =
            ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum := by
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
  have hobj_edges : ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum =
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
      (1 / 5) * (((G.neighborSet u).ncard : ℚ) / n) < (21658 : ℚ) / 100000 := by
    have hq : (100000 : ℚ) * ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) +
        20000 * n * ((G.neighborSet u).ncard : ℚ) < (21658 : ℚ) * n ^ 2 := by dsimp only [n]; exact_mod_cast hobj_lt
    exact obj_lt_of_scaled (G.edgeSet.ncard : ℚ) ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)
      ((G.neighborSet u).ncard : ℚ) n (21658 : ℚ) hn_q hq
  linarith only [hmain, hlt_q]

/- ## Section 5: Per-Leaf Exact Kernel Certificates (18 leaves) and Proof of `OMA.solution` -/

private def G_48 : List V7 := initFacets
private def G_61 : List V7 := G_48 ++ [⟨-390, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_62 : List V7 := G_48 ++ [negV7 ⟨-390, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_63 : List V7 := G_61 ++ [⟨1205, -1000, 1000, -1000, -2000, -3000, -1000⟩]
private def G_64 : List V7 := G_61 ++ [negV7 ⟨1205, -1000, 1000, -1000, -2000, -3000, -1000⟩]
private def G_65 : List V7 := G_63 ++ [⟨-1515, 3000, 1000, 1000, 2000, 0, 1000⟩]
private def G_66 : List V7 := G_63 ++ [negV7 ⟨-1515, 3000, 1000, 1000, 2000, 0, 1000⟩]
private def G_67 : List V7 := G_66 ++ [⟨2060, -1000, -3000, -3000, -2000, -2000, -3000⟩]
private def G_68 : List V7 := G_66 ++ [negV7 ⟨2060, -1000, -3000, -3000, -2000, -2000, -3000⟩]
private def G_69 : List V7 := G_64 ++ [⟨-2430, 3000, 3000, 2000, 2000, 2000, 3000⟩]
private def G_70 : List V7 := G_64 ++ [negV7 ⟨-2430, 3000, 3000, 2000, 2000, 2000, 3000⟩]
private def G_71 : List V7 := G_69 ++ [⟨-60, 1000, 0, 0, -2000, 0, 1000⟩]
private def G_72 : List V7 := G_69 ++ [negV7 ⟨-60, 1000, 0, 0, -2000, 0, 1000⟩]
private def G_73 : List V7 := G_71 ++ [⟨1020, -1000, 0, 0, -3000, -1000, -2000⟩]
private def G_74 : List V7 := G_71 ++ [negV7 ⟨1020, -1000, 0, 0, -3000, -1000, -2000⟩]
private def G_75 : List V7 := G_74 ++ [⟨-1345, 2000, -1000, 0, 2000, 3000, 1000⟩]
private def G_76 : List V7 := G_74 ++ [negV7 ⟨-1345, 2000, -1000, 0, 2000, 3000, 1000⟩]
private def G_77 : List V7 := G_76 ++ [⟨-280, 2000, 0, -1000, 0, 0, -1000⟩]
private def G_78 : List V7 := G_76 ++ [negV7 ⟨-280, 2000, 0, -1000, 0, 0, -1000⟩]
private def G_79 : List V7 := G_62 ++ [⟨-1145, 2000, 0, -1000, 2000, 2000, 2000⟩]
private def G_80 : List V7 := G_62 ++ [negV7 ⟨-1145, 2000, 0, -1000, 2000, 2000, 2000⟩]
private def G_81 : List V7 := G_79 ++ [⟨150, 0, 1000, -2000, 1000, -1000, 1000⟩]
private def G_82 : List V7 := G_79 ++ [negV7 ⟨150, 0, 1000, -2000, 1000, -1000, 1000⟩]
private def G_83 : List V7 := G_81 ++ [⟨500, 0, -1000, 0, -1000, -1000, -1000⟩]
private def G_84 : List V7 := G_81 ++ [negV7 ⟨500, 0, -1000, 0, -1000, -1000, -1000⟩]
private def G_85 : List V7 := G_84 ++ [⟨715, 0, -1000, 1000, -2000, -1000, -3000⟩]
private def G_86 : List V7 := G_84 ++ [negV7 ⟨715, 0, -1000, 1000, -2000, -1000, -3000⟩]
private def G_87 : List V7 := G_82 ++ [⟨1105, 0, 0, -1000, -3000, -3000, 0⟩]
private def G_88 : List V7 := G_82 ++ [negV7 ⟨1105, 0, 0, -1000, -3000, -3000, 0⟩]
private def G_89 : List V7 := G_88 ++ [⟨-25, 0, 1000, 0, 0, 0, -1000⟩]
private def G_90 : List V7 := G_88 ++ [negV7 ⟨-25, 0, 1000, 0, 0, 0, -1000⟩]
private def G_91 : List V7 := G_80 ++ [⟨-2360, 2000, 3000, 3000, 2000, 2000, 3000⟩]
private def G_92 : List V7 := G_80 ++ [negV7 ⟨-2360, 2000, 3000, 3000, 2000, 2000, 3000⟩]
private def G_93 : List V7 := G_92 ++ [⟨-1235, 3000, 1000, 0, 2000, 0, 0⟩]
private def G_94 : List V7 := G_92 ++ [negV7 ⟨-1235, 3000, 1000, 0, 2000, 0, 0⟩]

private def L_30 : List Nat := [1000000,0,0,53330,4,82241461258926241563676,115515456529209427348571,135485547917325207907377,14503595658639758804059,16,8832001,7,838848,1216013,64020,192022,384031,576037,192039,2240018,6,212416,64007,352017,128030,128037,32039,2944036,6,274368,512021,64022,128030,192037,64039,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,7872044,7,122688,32016,1280021,1632022,672033,576038,864039,6144009,6,95168,448009,896013,1536022,384038,576039,118656050,7,5499072,15808017,6656021,18624037,10176038,8640039,4416040,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,142,2,71,97,206,1,97,3840038,6,23616,512017,832021,768022,192036,384037,150,1,94,7872026,7,122688,1280017,32020,1632022,672033,576038,864039,20,1191399909,621536103,1375523942,2228774182,135685415,1672607016,3837904222,46511461,514311590,4172400550,5106055080,6753417191,1486743528,1192888422,6307154023,5431855208,1857337701,577132902,1773881703,6747490664,1,42943680,42,24577152,3,3904,128009,64021,5,600297493,131159902,13748191,231815271,466459880,24578304,3,3904,128009,64017,6,438698258,84878804,123147287,258898918,138806951,368092584,24576065,3,3904,128009,64021,5,7833294,24583445,334134495,468730337,139949095,24576066,3,3904,128009,64017,7,337757777,860120788,734868565,207256918,16118820,161892261,46148838,24577154,3,3904,128009,64013,5,317175565,290398935,14942117,75611686,79725671,565249155,7,838848,1216013,64020,192022,384031,576037,192039,5,36621833,642822797,9968351,169555169,70963175,565250308,7,838848,1216013,64020,192022,384031,576037,192039,4,15390677,286438623,119123681,35725928,188416068,6,274368,512021,64022,128030,192037,64039,7,273308368,245222353,110144725,209357079,150218853,21145638,68077927,143360067,6,212416,64007,352017,128030,128037,32039,7,199151184,374743441,330995349,39638429,317602597,73209318,132313383,143362309,6,212416,64007,352017,128030,128037,32039,2,22172447,303690209,180224070,7,221504,384020,64030,128031,64033,128036,576040,4,31961556,91445981,84959717,13070440,348160135,7,16832,672016,64029,288031,288037,352039,1536040,7,155356864,90764432,158304660,120916253,178578654,290566881,14444964,5554176260,7,3918912,8000013,7232016,4416023,12864037,6528038,5376039,6,107390720,41304656,233143508,177577377,3322918,103216999,84992133,6,18176,152021,144030,144037,176039,104040,7,61246848,64561041,197697172,95556509,332636511,159864293,76053031,671744263,7,398784,768017,2624023,576036,448037,256038,640040,7,945562256,512240081,192906900,1081083422,311672609,3307108,259992998,7593984261,7,5499072,15808017,6656021,18624037,10176038,8640039,4416040,5,701204176,679162321,92772629,424047461,131496616,24576264,3,3904,128009,64013,4,111471949,243399767,527753629,52453927,348160521,7,16832,672016,64029,288031,288037,352039,1536040,5,4415505,473800478,92422821,27243495,300819240,24578058,3,3904,128009,64017,7,512390608,952462868,1358854101,1625606941,1755826337,485642022,662115303,24577033,3,3904,128009,64021,7,345683264,373451209,65940624,289750420,815296157,537391270,233135591,491521035,6,182592,1024013,640016,2496023,576036,192037,7,430416397,418431505,442880853,100937822,68383013,60887142,114382631,1179650060,7,179136,256013,1408020,2496029,1728031,1728037,2112039,5,120074631,169933717,256969438,12771814,60666087,24577037,3,3904,128009,64013,7,1001454224,1251672657,184858005,103570973,231240229,124322854,181905831,671744522,7,398784,768017,2624023,576036,448037,256038,640040,4,17066384,151922005,61914975,192298789,1638475,2,2752,12823,7,814480,9124881,114640085,43073697,151023077,10611430,124023400,442369162,7,754496,1984009,640016,384023,768038,192039,384040,1,38422501,8326,1,93,6,215530769,14159828,226048933,25721446,135325479,267187880,7593988618,7,5499072,15808017,6656021,18624037,10176038,8640039,4416040,4,205443797,450758047,69036519,466283496,565255179,7,838848,1216013,64020,192022,384031,576037,192039,6,388901769,85399757,337299726,256713057,178236647,129333544,1327104138,7,741184,4544009,128016,4224023,1536038,2112039,768040,7,17792896,512077200,139173972,572183638,167369637,298621158,54513639,10251,1,93,7,2005750542,832641745,154917269,114878358,244135077,159537766,53040551,458752076,7,840128,96021,608023,928037,512038,1088039,576040,1,92451105,1327104265,7,741184,4544009,128016,4224023,1536038,2112039,768040,5,294144721,149157012,449439070,328033253,106146279,245761027,6,76608,128013,320020,768022,192036,384037,5,161954257,176865509,8060262,113443367,329332904,24578062,3,3904,128009,64013,7,47532736,349719821,504056149,459431453,246305061,88700390,78553447,84996617,6,18176,152021,144030,144037,176039,104040,3,16042388,155829989,12265575,491520271,6,182592,1024013,640016,2496023,576036,192037,2,288802469,1406760,5554177036,7,3918912,8000013,7232016,4416023,12864037,6528038,5376039,5,12714055,105384981,746025054,244252966,39484199,10245,1,94,7,563878345,246824461,254592465,316016789,698791190,283073894,193977511,245761029,6,23616,512017,832021,768022,192036,384037,7,610945097,83578637,88514193,37346005,272399318,109214,211584935,10244,1,95,3,230792974,278711781,302223400,5554180622,7,3918912,8000013,7232016,4416023,12864037,6528038,5376039,2,237281934,43477671,0,0,7,1061491813,5368341864,6544463334,979126183,17965197288,2428303464,1522129254,2,202257088,80883905,6,2533278824,5336705126,1259776422,3270572456,2331425256,8817216040,1,233346114,11,2092287335,9004550046,6804043687,7429318630,623049061,1072163174,2598377832,1914550695,853465512,282597864,9072577064,3,12987456,204692099,101277825,9,620606823,6823860134,1401141350,691378279,10073921640,1643506087,8433396136,7024519656,7485536808,2,120086016,295587329,13,6739456614,42895159912,556381349,419767656,3102726245,7878908006,10825332839,349853800,2023901543,2471270823,4466502056,1843235304,945437224,2,220561088,427921473,17,5565858270,1034581095,4654150952,2440021349,20498597797,5612746662,4319369127,7878178728,1269737445,261261288,8722028645,4277684327,19220985960,2037889381,524126568,584718759,1992133160,1,44143810,13,14705770982,11866083815,7531410342,13749347425,17811199326,1337963877,4528248166,19002353575,510609510,9491708264,4553079206,2132232615,4869052904,2,113117120,494023235,12,9896071782,1622336422,1481303208,2782684456,2580379112,4065331048,4480026535,4326861157,3513489767,427002278,164456936,8234920488,2,22036544,260916290,9,22913570718,204736421,3855419303,27391912,165877861,612940134,3433167208,2162223528,5379713576,2,564449538,194868931,18,17461629406,4078888033,1032598630,11863782561,3041178981,2336103,4571137384,16651249566,2628765605,8249083814,5354416103,2776696935,950049125,3643185511,2860652904,36809127,1286293928,2216737320,1,90509890,12,4010992998,2759230824,7495600030,19449046949,10015332264,7187871718,4134226024,7731804517,2826901862,280033640,7133440424,2696321576,1,103589249,4,2297348968,1015293928,4884584,887425446,4,48884800,204310530,542841475,56374145,19,995598805,4391100895,15842603493,2097136551,241017941,3238663518,1112503653,726078822,740599271,5076391400,21867583397,12281878502,383305703,1044469862,144193895,4345702760,4127308200,3346414056,6643542568,0,14,1866310504,745186405,967242855,423843112,3304150888,879368294,776349990,412789094,4494719335,975362408,32729510,3143338408,359152103,476158440,1,246030786,16,21550637672,8331359080,5019075493,1488409511,12010251176,209441889,15999235423,1483928933,610477415,2927597473,1060841447,5352171621,4094785639,322165032,1266727270,1885829544,1,260482754]
private theorem ok_30 : checkLeafNats false 21658 G_65 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,0,0,137426,4,123168257080587246945532,109450668231383085794489,5077284211099716150446,69941991805352839935095,17,1062401,7,102208,134413,12820,64031,64037,19239,12840,16704018,7,1591872,2528017,128020,960030,960037,288039,192041,5568036,7,528704,928021,192030,128031,320037,96039,64041,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,25606,6,1792,6430,4831,4833,1636,1641,20992044,7,535616,3072021,4096033,1024038,2176039,1728040,832041,3840009,5,126784,704009,128020,192039,768040,40000050,7,2147136,3872017,6912023,4256037,2208038,1248039,3232041,86784033,7,3918912,8000013,7232016,4416023,12864037,6528038,5376039,4736003,7,111168,448020,608030,416031,416036,192037,512040,133,1,95,10240014,7,110528,256017,640030,4480033,384039,1088040,1088041,206,1,97,9984038,7,282176,832021,1536030,512031,960036,128037,1024041,150,1,94,25,1090486303,1169113125,74948648,314073129,7258567519,752800616,882385769,1054561384,1305080937,2458752293,6565299550,7532000607,1409631845,12999567265,1859475430,5629417447,2460862565,3874400359,5813819496,2134010213,618375527,298690984,1302079913,1165453801,874514984,0,43,24577152,3,3904,128009,64021,6,84387337,359691029,98989015,481288857,304550689,208966439,24578304,3,3904,128009,64017,6,75318592,217801481,283684561,307942045,33684326,14430823,24576065,3,3904,128009,64021,5,294215765,45941593,28765087,178877409,96080039,24576066,3,3904,128009,64017,7,33865024,457200081,88547733,130313829,115165414,36708711,16663081,24577154,3,3904,128009,64013,4,982626775,96976093,42663079,368171944,67994755,7,102208,134413,12820,64031,64037,19239,12840,5,96683149,153891410,249184157,35701477,4172136,67995908,7,102208,134413,12820,64031,64037,19239,12840,5,435008479,80863713,31652388,47226408,7000745,356352068,7,528704,928021,192030,128031,320037,96039,64041,7,125677696,40465745,16929749,92064345,81312031,150123877,89755687,1069056067,7,1591872,2528017,128020,960030,960037,288039,192041,7,151155008,19534929,64859285,76367007,227805605,70717287,45185001,1069058309,7,1591872,2528017,128020,960030,960037,288039,192041,5,22456704,96755408,152766677,207931365,75985000,393216070,7,198976,1472009,128017,128021,1536023,384038,576039,2,14455975,42656745,5242951,6,5184,12817,12825,17949,10273,5156,3,189243858,28245221,31167336,8328,1,89,7,722405837,752988049,686834901,134575262,150226785,86069285,21998953,5554176260,7,3918912,8000013,7232016,4416023,12864037,6528038,5376039,5,66748224,60143056,75951060,74837789,52782052,860160133,7,179008,576021,3328025,896030,896037,1280039,832041,7,364826253,515804369,340710869,419840095,92504165,73734502,46560871,491520264,6,230976,896017,256021,2496023,576036,192037,7,118223744,71909901,112010005,21043293,187285790,44724516,8857253,2560000261,7,2147136,3872017,6912023,4256037,2208038,1248039,3232041,5,73062784,282348045,699849054,95884260,62748777,24576265,3,3904,128009,64013,5,159900041,266855826,10915287,267883229,99118375,24576266,3,3904,128009,64017,3,19943573,35037477,125455526,8715,1,89,6,216709527,6194713,246406173,26698783,126444321,71422565,24578060,3,3904,128009,64017,5,1689094797,1284006161,1762669717,703791255,45446887,24577035,3,3904,128009,64021,7,594401805,1953037968,2306198161,171050903,212560997,102058534,123841063,491521037,6,182592,1024013,640016,2496023,576036,192037,4,70843749,38163558,30289192,1352169,1179650062,7,179136,256013,1408020,2496029,1728031,1728037,2112039,4,59990997,141422817,20909351,87178217,24577039,3,3904,128009,64013,7,1697845968,1580356561,186759252,175952677,38023142,77885415,154355433,491520524,6,230976,896017,256021,2496023,576036,192037,6,154655253,343639127,21297247,33970085,1267239,27438056,1638477,2,2752,12823,7,88168960,102247697,8365781,267284697,62843487,145395234,67804453,786433164,7,1339328,3904009,640016,384021,1536023,1152038,192039,4,211788366,63976661,31768165,45612840,8327,1,93,6,29331089,144140183,162076641,16558116,7522854,71672681,2560004620,7,2147136,3872017,6912023,4256037,2208038,1248039,3232041,5,169626517,335696023,460003359,112729125,7692777,68000781,7,102208,134413,12820,64031,64037,19239,12840,4,196953673,61124181,59733655,79568551,393216140,7,198976,1472009,128017,128021,1536023,384038,576039,7,160309584,213672209,109183445,89678359,158328037,59079334,54388263,10253,1,93,6,95505296,46166741,248868831,34829281,73887268,7042472,5120000078,7,9429184,768017,22528023,6464037,2752038,8512039,4608041,2,67593943,17429865,393216267,7,198976,1472009,128017,128021,1536023,384038,576039,6,266170577,154884311,157456541,318918878,309429733,87568807,303105027,7,111168,448020,608030,416031,416036,192037,512040,5,48407249,125828517,42196903,7587176,19969385,24578064,3,3904,128009,64013,7,1247325645,938964369,1278585493,15375198,188866145,106336103,20369577,860164619,7,179008,576021,3328025,896030,896037,1280039,832041,3,89929489,297696221,134278949,491520528,6,182592,1024013,640016,2496023,576036,192037,3,55452301,7753509,98731944,5554177038,7,3918912,8000013,7232016,4416023,12864037,6528038,5376039,6,53183381,15913559,43298713,219774753,68780583,216105129,10245,1,94,4,65013137,667771169,21125734,223863207,638977029,7,282176,832021,1536030,512031,960036,128037,1024041,6,72026577,7260190,167572321,90029799,58559336,7746153,10244,1,95,3,114139797,14842657,54279461,0,0,8,2786382949,11963446743,2409654121,7590352798,2856630183,1584482662,1870801255,3945126249,2,366736064,447880897,5,18263500247,1532016097,11548583913,104261993,304257576,2,141889154,142450563,12,59958369,44229129687,1793873369,406066654,396568033,1803716073,9998714789,944388009,493680742,5502703977,34064936,1840339561,2,67633984,73824449,9,117621345,426292321,7713461719,2865620905,384403430,1486043233,540461158,293804327,611748457,3,90204544,18380098,19144003,12,1541390945,20280337879,9746707937,8011106150,100276134,4676343721,8043886569,936826977,52025446,2640320615,215161191,6138845544,2,305096064,31262787,12,14500734423,1842587102,3623360101,237180830,4910540709,3935717289,4437993445,461002849,6037424489,730196457,558324264,616241769,0,18,5135971237,2170004583,2231547237,1160426854,2399466967,113264102,12979000809,5501884009,3651835815,1256748969,627628132,3318052965,975947878,10099865705,975694246,1348790761,5931878952,6155553385,1,99527553,13,7836812174,9472746408,6702372313,10254755295,7668615070,1057019877,3185977321,963471460,1741830246,154732903,6086039913,888474024,2008865320,1,143483842,7,9234232414,2002584681,2642978265,27195954657,3216258981,1311487913,135120998,3,58046912,141961218,289890883,14,2737570903,772125801,5848249815,4276528606,940459934,928225191,857286756,1315231845,2330867814,1143605607,4243401065,328145318,43977256,1212476009,2,125476482,10328835,15,4923122782,9234240607,966587489,106546337,23129085399,18320721377,2522506854,5576574569,3437393822,3183081385,1239304294,7831202149,500726119,856013160,3006966121,2,109972992,208773825,3,15092811233,6698092446,1164290600,3,189157952,403618625,76055107,14,3205923425,911504479,10801599959,2163160537,10256066017,1213113829,2297575273,1157855141,5767989161,1462188006,5797607401,276564070,4184631653,5154351465,1,103272000,11,4896023137,650146917,166553057,2787800937,738142310,420108646,959367527,4091804008,2997938537,1213741480,2659555817,4,135946496,84923970,91719873,211535363,14,4175119262,8739108001,773006681,2626745703,10171753,21068568033,2366223975,11074361311,1560713191,10082346985,1019779175,2586003560,2215860584,2384632425,2,251192642,190302721]
private theorem ok_31 : checkLeafNats false 21658 G_67 L_31 = true := by decide +kernel
private def L_32 : List Nat := [1000000,0,0,192543,6,63505165143910538724389,149375142488373674542106,102140486213009699955968,108210162810063620719823,56077250596606573653096,133350917257029442651719,17,15360001,7,1560128,256017,1280031,1280037,384039,1728040,1472041,2240018,6,212416,64007,352017,128030,128037,32039,2656036,6,249792,464021,160030,160037,48039,32040,384108,3,3904,128009,64021,384090,3,3904,128009,64017,512073,4,11072,128009,64040,64041,3584006,6,252224,128021,960030,1216033,384037,192040,49536044,7,981312,3328012,7168021,8448033,2112038,4800039,6528040,7680009,6,259648,1280009,256017,384039,1728040,192041,17356850,7,807744,1292812,1446417,883223,2572837,1305638,1075239,35225633,7,1751104,3072021,6758437,2713638,2841639,3929640,4748841,40704003,7,892736,5632017,8960031,3456036,2048037,5952040,1472041,133,1,95,142,2,71,97,206,1,97,9472038,7,146624,1024012,960021,2048030,832036,384037,1024040,150,1,94,22,933838885,450543656,3679486760,2550690725,215975014,5757564254,1021871464,16408225694,5558417318,141752231,360458215,1630529639,1980766565,472947046,746223975,12769640,2176104809,887232936,1300994536,1587063273,1522518568,602946153,1,158619648,43,24577152,3,3904,128009,64021,3,416347925,77721959,87848361,24578304,3,3904,128009,64017,3,385613649,56742631,193877033,24576065,3,3904,128009,64021,6,400563221,53088217,135915359,332655009,288476455,203309353,24576066,3,3904,128009,64017,7,77785920,413879569,443690340,44960741,116219686,433514983,247997160,32769154,4,11072,128009,64040,64041,6,639735383,45326053,90426982,54424679,397129640,175127465,983041155,7,1560128,256017,1280031,1280037,384039,1728040,1472041,5,93296101,19807270,86195431,80946088,59879977,983042308,7,1560128,256017,1280031,1280037,384039,1728040,1472041,3,26977749,86943135,29428389,169984068,6,249792,464021,160030,160037,48039,32040,7,163640704,84523665,16006485,170594399,111243685,26158887,85079464,143360067,6,212416,64007,352017,128030,128037,32039,7,178316608,150118737,65819541,233363231,121554661,4111591,23232872,143362309,6,212416,64007,352017,128030,128037,32039,2,227661601,125008936,359424070,7,151296,784012,184021,24023,696038,768039,1104041,2,2267110,18835047,98304071,7,106944,32012,224017,192025,192030,96036,192041,4,68984421,4181030,84220136,168773417,8328,1,89,7,131317888,75254674,186980383,165220133,33931366,8293927,120857897,2254438660,7,1751104,3072021,6758437,2713638,2841639,3929640,4748841,6,43786432,116813279,105559781,15003751,53841064,174378665,589824133,7,76608,416012,704021,1248025,864030,864037,1056039,7,124432128,43068871,10721420,123689937,229909086,100937441,44808359,491520264,6,242496,256012,640017,2496023,576036,192037,7,111728320,154054791,87006092,59244629,182110366,38585761,34919332,1110835461,7,807744,1292812,1446417,883223,2572837,1305638,1075239,7,125228160,16007057,173497815,517923807,420077541,13250727,2043305,32768265,4,11072,128009,64040,64041,7,10065600,86802770,18140055,85878885,63291942,240988839,365481513,24576266,3,3904,128009,64017,2,36436753,35462686,8715,1,89,5,219884631,151986974,65853729,33956069,181339241,24578060,3,3904,128009,64017,6,242130240,581951125,278181143,192498201,50981351,464015401,24577035,3,3904,128009,64021,7,300592896,187796305,708242322,425625881,401443749,166376614,123790247,11272193037,7,6263872,21504021,29696037,14592038,4480039,6592040,47552041,3,61556390,29630247,147443625,2949122062,7,506176,4352017,6400031,6400037,6528039,2496040,5824041,3,139283349,2934686,86849127,32769039,4,11072,128009,64040,64041,7,237233536,318934412,115929041,279519903,16691748,59457765,126876712,491520524,6,242496,256012,640017,2496023,576036,192037,5,1736215,145311774,212135397,23574630,7594087,1638477,2,2752,12823,7,96375296,70118677,68693209,377552030,75161503,3433636,72080101,983041164,7,1713088,3008009,128012,1536021,1920038,576039,1536041,2,23054549,93334949,499712135,7,28736,192017,192025,896030,896037,640039,2048041,6,95313431,63057381,46233062,26150567,100858856,58174441,1110839820,7,807744,1292812,1446417,883223,2572837,1305638,1075239,4,246987477,241205273,142368926,146772575,983047181,7,1560128,256017,1280031,1280037,384039,1728040,1472041,5,171237642,47794252,54943703,85895006,60791078,359424140,7,151296,784012,184021,24023,696038,768039,1104041,7,16741632,347809109,214690533,118096102,118616231,89388328,328364201,499714061,7,28736,192017,192025,896030,896037,640039,2048041,7,9842752,109940046,65565345,8650470,17421159,31172328,22693609,925696078,6,1631168,768012,2816023,1600037,704038,1856039,2,57381222,6022055,359424267,7,151296,784012,184021,24023,696038,768039,1104041,5,363815889,402573349,187903079,9556840,81316393,2605057027,7,892736,5632017,8960031,3456036,2048037,5952040,1472041,2,51048465,42695337,32770064,4,11072,128009,64040,64041,7,260461824,14495633,272293589,32421285,20238118,163867815,19918568,589828619,7,76608,416012,704021,1248025,864030,864037,1056039,4,12162833,87027927,331730078,196455845,11272192528,7,6263872,21504021,29696037,14592038,4480039,6592040,47552041,1,95968680,2254439438,7,1751104,3072021,6758437,2713638,2841639,3929640,4748841,4,56508373,108648862,44320033,30937127,10245,1,94,1,64431070,606209029,7,146624,1024012,960021,2048030,832036,384037,1024040,5,26843025,94201057,36746918,80879015,114663912,10244,1,95,3,124101269,81524321,6898984,0,0,7,5926605918,12601443429,4232628135,6796826598,2256521321,1023830375,1308977641,5,129611137,91379330,53566019,214205892,264911173,5,4673140193,304286118,5915912617,610916841,2175969832,3,480859777,458464900,56150597,6,291812823,8674379685,1720874918,195250533,4308429352,3729185385,3,70530241,24027074,73209603,10,71656919,4365161961,8312575910,1967823207,551127400,896625063,546548137,888928745,99080744,2593065577,4,290879744,102322883,195918276,202871237,10,2049217641,20897408489,3494836134,77989801,3143403623,515639654,8517405032,841857447,9873951145,221383208,5,279404674,192127936,602766147,6308420,148251205,17,1904510309,951919976,1401124201,162653672,16417089438,3720144805,2028910502,12332505061,8840656872,1674860521,2613839973,1722075495,771692967,3188050408,1676859881,858446377,3352701545,0,18,3775628200,2945090645,8532428126,5450855781,304088423,2112058728,2814441374,7653017505,3806132135,769841253,11514533992,6041122921,489884007,1670924712,721201577,529881575,982194729,4961970793,2,906421379,225217093,15,1706657129,1597621737,1021601383,1167505317,1836677031,13879646175,2194876389,890493030,1804138600,422930789,1569536359,806111656,983464425,4833409576,1925835369,2,206063745,181780100,9,6384211038,444364137,5329585633,3548157861,1150924710,2205799,5885728873,77109607,182700649,2,126649345,404493056,16,551597158,2012747109,1179403623,5157000670,15675520926,772061094,5460486055,2726066277,2677250153,609110374,3390155111,210913640,925272487,261216743,1975568936,348629609,4,134385345,74825152,243551491,133173636,16,5156623454,166679653,1177195625,5764040151,3303736798,5702231973,751773606,106317735,2684393385,2513135590,1365321831,4697757801,9382955365,1180076391,2845538793,822975081,2,595269507,68329157,6,704460702,3960395879,96201126,593303976,1484614120,4975270505,3,137068609,302789568,368305027,13,3494961833,3421517157,11510216613,891156391,8116918184,8673294310,2276304871,633722983,9929017701,2444929383,998586792,204175849,1785231912,1,212045125,11,858100841,2603877865,6550824872,1123465319,571844967,3521878376,337254822,1831184872,5245417,690477608,2087610985,5,98135617,34630210,151642048,261272132,34797445,13,846606951,1919517607,384562281,984147285,326514014,13102114143,1543202152,5373052840,605157477,2979792999,5294160232,1355282919,1859484265,4,116258561,18750658,35579904,80096773]
private theorem ok_32 : checkLeafNats false 21658 G_68 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,0,206580,4,10548032367728068926577,73990728430866397879334,119283328388572112798836,89660829365170419645696,18,1305601,7,123456,140813,25620,38429,153631,76837,38442,435218,6,40768,64017,12829,51230,25637,12842,2816036,7,260544,256007,448021,128025,64030,64031,128037,149376108,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,1991770,7,29248,212497,92180,92198,5159,204840,163881,149376073,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,2432006,6,178496,128021,384022,768030,64033,192039,1920044,6,43584,192007,320021,128022,128041,128042,3072009,7,71616,384013,64020,320022,192031,128041,320042,21760050,7,976192,1856012,2112017,2368023,3392037,384038,1792042,13056033,7,617664,1062413,908816,1420823,2035237,230438,1075242,17356803,7,460992,716813,1446420,3110422,1881637,307238,768039,133,1,95,81038,7,11911,76,4501,13654,12702,6759,14249,206,1,97,86784038,7,1735872,10880012,7232021,15552022,9408037,1536038,3840039,150,1,94,145,2,71,93,21,1112326181,209698855,1492582878,5599994346,1221936165,3849618535,4247135463,558884119,1826702630,1247085925,2545202597,6244955615,399197671,2183161759,3761321893,7692535722,1824274407,1951041895,1833048424,3898391018,1454926506,2,40809216,180639745,44,9560065152,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,5,432050069,475039641,298381279,103253032,50520042,127469824,7,29248,212497,92180,92198,5159,204840,163881,5,8449984,172078994,308237207,133266397,195388394,9560064065,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,7,369218841,37644637,32269214,544314399,66397864,207613737,172596202,127467586,7,29248,212497,92180,92198,5159,204840,163881,7,126302400,201356945,107416212,59296534,135268261,113175078,107514279,9560065154,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,4,359002199,373080029,7053927,226812138,83559555,7,123456,140813,25620,38429,153631,76837,38442,3,68366541,129442143,88360741,83560708,7,123456,140813,25620,38429,153631,76837,38442,7,4475712,134183309,111929365,14524249,401147679,194752033,153541159,180224068,7,260544,256007,448021,128025,64030,64031,128037,7,92579392,478721479,20761617,381712531,685274781,128021094,44847082,27852867,6,40768,64017,12829,51230,25637,12842,7,142984192,69928721,83300437,267798813,192375461,52760934,140067114,27855109,6,40768,64017,12829,51230,25637,12842,4,2930247,439132958,335385759,135592423,3661824070,7,2217024,1088012,1472017,14784023,576038,6144040,8832042,1,55875178,46080071,7,58688,104017,16020,48023,56037,24039,104040,6,13815373,10598356,49724701,96286879,8633061,1297002,8328,1,89,7,134028928,47989005,61766100,110875031,143306207,83028709,26235559,835584260,7,617664,1062413,908816,1420823,2035237,230438,1075242,7,21717632,84729869,120873620,272363095,409661598,9748517,80252522,8325,2,71,89,7,104626560,85876876,189718865,159626589,424657695,116004261,28771687,5554176264,7,3580992,1856012,7232017,30912023,3264037,2304038,5760039,7,117911104,174126675,119037078,209068062,7721125,55954790,36117927,1392640261,7,976192,1856012,2112017,2368023,3392037,384038,1792042,5,142384384,131789773,66452176,35900310,196633509,9560064265,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,6,454534354,19499220,414064599,316220189,73290279,117426154,127467786,7,29248,212497,92180,92198,5159,204840,163881,3,295453137,108086164,17494505,8715,1,89,5,157431703,33195933,224932126,79401701,89181288,127469580,7,29248,212497,92180,92198,5159,204840,163881,6,149207808,631636556,357800336,1261654045,58439270,86577770,9560065035,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,7,289685824,200447564,357913492,621043991,147758821,126676326,159678698,5554177037,7,2742336,12608013,7232016,30912023,3264037,2304038,5760039,5,41476551,227127070,155707999,53152229,60911466,10254,2,71,93,4,158659413,703258142,17309094,238203178,9560065039,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,7,204025024,64175437,256787472,17038871,330052958,243373605,121270762,5554176524,7,3580992,1856012,7232017,30912023,3264037,2304038,5760039,4,251474839,42162654,94354277,34972903,1638477,2,2752,12823,7,63760832,126252309,370750109,218434974,24080351,109059111,73427881,457729164,7,844608,424016,88021,144023,888038,1128040,504042,1,34863973,8327,1,93,6,28176337,122767828,102302935,104726749,32821861,81592490,1392644620,7,976192,1856012,2112017,2368023,3392037,384038,1792042,4,394929365,104565593,99724831,5033317,83565581,7,123456,140813,25620,38429,153631,76837,38442,4,55961621,274503575,124300702,192486758,3661824140,7,2217024,1088012,1472017,14784023,576038,6144040,8832042,7,50958144,195605708,110066832,156520919,165410213,295526,35319655,10253,1,93,7,9206400,140341773,169864656,387468638,10012837,94748712,32922090,3661824267,7,2217024,1088012,1472017,14784023,576038,6144040,8832042,6,325387473,29197015,237283101,460597726,336236773,97947306,1110836227,7,460992,716813,1446420,3110422,1881637,307238,768039,3,316279389,35877477,9603306,9560066064,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,7,212138112,273998221,181446293,74909529,37481125,38950438,188597546,12811,2,71,89,3,92246935,78220254,133832997,5554176528,7,2742336,12608013,7232016,30912023,3264037,2304038,5760039,5,34075661,8129501,419080543,5767400,25592106,835585038,7,617664,1062413,908816,1420823,2035237,230438,1075242,5,55908618,114077196,57727061,278090526,83193322,10245,1,94,3,98211943,59810601,251371690,5554177029,7,1735872,10880012,7232021,15552022,9408037,1536038,3840039,5,383129630,18394982,42443367,31142441,199970858,10257,1,97,1,178794343,12810,1,94,2,80274088,16875881,457728080,7,844608,424016,88021,144023,888038,1128040,504042,2,41624167,48217386,0,0,8,4991636574,7268942949,15787627991,4318635941,5159086054,4965738474,631831080,406588074,3,517295042,47325824,161482371,5,10289026519,1315759591,6130112490,1501034920,1802267178,2,352312704,231779203,9,9112430039,2546546151,4266088357,810887079,1435133866,508307813,647653735,5362035240,1065028266,1,403776194,7,2550678890,7965013463,4510229992,1871689639,2774615978,2884618792,2292886058,2,746998594,14721728,13,363680807,1579505002,2373699031,2784572903,16911074792,9069299178,5507479146,737974186,1023166821,3173255592,1025599975,9030122,4179331624,2,106139970,353148993,16,11998192101,1772831210,891405671,418776543,2452047335,11992926047,9514682270,1117730726,7174809511,3711948714,2641528805,2742770021,1949792618,463575527,1250167272,1503914666,1,151656514,18,412070997,560256106,13013009704,1599001898,608679270,11064501719,5338396126,6716581350,1481811432,2036692842,2283816870,29864990634,67938279,2191632744,1481628009,5821221226,106924456,1653201384,2,768658498,646169091,13,2502952104,190219626,10886141399,4326684126,3903964773,9649100709,17413269418,1772578789,5298317287,15348185066,197548520,399137257,1334053354,4,261698562,278777408,204279105,477465027,7,3143320670,2163676647,646018974,10275403685,133744618,370465255,2616429096,3,26161026,252090304,156745155,17,57078567,593249386,5763605854,1060275557,159733095,13376959959,1761301991,3771430758,8183609253,2022156262,2280462693,2302335334,1622940010,257604007,625486248,2303756776,1796053482,3,181959808,37056833,268049603,13,524244062,6920758558,598394199,426587498,12567418327,1481299430,5465179623,16396134309,5431200101,817387944,63347178,693606952,2331953706,1,633778434,6,4467697127,2673866218,143153061,227539432,866224680,60340906,3,174261698,133637505,111365443,15,7479006303,1873560805,577992039,187176298,11507164631,2573583848,1578694247,35376961439,8027441061,3319338919,6113740775,5939808234,6976608613,1199708650,282364456,1,191034114,11,530228263,598881639,7031035358,15853031,1101277093,2417985450,3654375402,3377846629,1097873770,2001222120,743537130,3,148391488,248977217,12497411,12,296842343,10477888863,77735399,636507624,1874839399,26697631647,2847213479,5124638634,1692268903,7154473512,2263968298,101530218,1,265612864]
private theorem ok_33 : checkLeafNats false 21658 G_73 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,0,146162,4,19846190055297644100632,74398693042835134557401,99215115024388619027560,21649919881389913209915,22,1408001,6,132416,128007,192013,64029,64031,64037,2816018,7,260544,256007,448017,64025,64029,128030,128037,2816036,7,260544,256007,448021,128025,64030,64031,128037,13696108,7,173888,832016,1632021,640038,1408040,1120041,32043,41088090,7,606528,4352017,1952020,1920038,4224040,3360041,96043,82176073,7,867648,17600013,1088016,3840038,8448040,6720041,192043,307206,6,26816,51207,64030,38431,12841,38443,18048044,7,299328,4800007,1024016,2368021,768023,384038,2304041,6016009,7,90176,1600007,1216013,128016,256023,128038,768041,22272050,7,979776,5376007,1088012,1856017,4416023,2112037,1152038,22272033,7,859968,5376007,2624013,1856016,4416023,2112037,1152038,2544003,7,80256,672007,280013,256020,168037,24038,264043,133,1,95,307214,6,4288,102407,12830,38431,64041,38443,72192078,7,625344,832013,2368016,768040,16704041,5376042,7872043,848038,7,32576,224007,48012,56021,56037,8038,88043,150,1,94,18048026,7,359232,4800007,1984017,640020,768023,384038,2304041,145,2,71,93,14592097,7,412608,1984013,1216016,2496023,2112037,1152038,1920040,25712,2,2752,12823,6016120,7,130752,896007,320013,192016,3392023,192038,1152041,20,374775851,4921745877,3148161515,35787563,530592599,1013072734,386868325,367068267,1684755621,2039436567,406971685,117552607,3505747429,2785338858,7805068779,11333408671,10331629547,831633766,896620970,1717811819,2,53563392,152872001,45,876545152,7,173888,832016,1632021,640038,1408040,1120041,32043,5,198945360,289431189,173147927,27217823,46263592,2629634304,7,606528,4352017,1952020,1920038,4224040,3360041,96043,4,316603092,34380829,19206885,25287210,876544065,7,173888,832016,1632021,640038,1408040,1120041,32043,6,275114631,235699086,109913301,804946775,843720031,386192425,2629632066,7,606528,4352017,1952020,1920038,4224040,3360041,96043,7,129210112,95485580,258131860,21236887,365975141,30170534,362417705,5259265154,7,867648,17600013,1088016,3840038,8448040,6720041,192043,6,515382279,158698061,183243598,717701207,57096422,85112617,90113155,6,132416,128007,192013,64029,64031,64037,5,42757709,142553565,103003871,76308837,22038634,90114308,6,132416,128007,192013,64029,64031,64037,7,34641344,140102599,153956365,33103312,203107294,7386345,147748459,180224068,7,260544,256007,448021,128025,64030,64031,128037,7,72386560,280636487,112434832,91128596,635260567,256255519,10698213,180224067,7,260544,256007,448017,64025,64029,128030,128037,7,131759360,341615623,26444045,14370448,413636695,78401061,42520614,180226309,7,260544,256007,448017,64025,64029,128030,128037,5,154622535,60912972,83334997,87583966,7753769,385024070,7,130752,896007,320013,192016,3392023,192038,1152041,2,77298214,6372713,457728071,7,604224,776017,296020,816023,264038,432040,720042,6,54216583,76840013,4366420,161997919,31303205,38482923,8328,1,89,7,1091655628,956784013,159970708,58603223,449740703,115764197,88577451,1425408260,7,859968,5376007,2624013,1856016,4416023,2112037,1152038,7,41147136,44264327,81720589,10551377,159481497,7041638,223046185,8325,2,71,89,7,460109644,609323469,51507600,75299351,216307045,8437990,160302697,52224264,7,35136,8012,56017,240023,24037,72038,72042,7,132485376,90134988,13559765,75805534,117066021,1923494,22903083,1425408261,7,979776,5376007,1088012,1856017,4416023,2112037,1152038,6,111771328,375959437,93623376,579452958,196690085,102819883,5259264265,7,867648,17600013,1088016,3840038,8448040,6720041,192043,7,20143296,22294545,33165847,534017501,93029478,82832552,49330793,2629632266,7,606528,4352017,1952020,1920038,4224040,3360041,96043,2,371352663,50971499,8715,1,89,3,109483159,6683485,145082154,2629634060,7,606528,4352017,1952020,1920038,4224040,3360041,96043,7,15200960,416292812,310354064,326871895,19365798,233727912,11807531,876545035,7,173888,832016,1632021,640038,1408040,1120041,32043,7,267953920,254240199,539853393,50809365,432582551,70027430,46201129,933889037,7,412608,1984013,1216016,2496023,2112037,1152038,1920040,5,253570695,52664849,216162142,18815462,16909675,10254,2,71,93,5,309262407,65790419,73056085,18956697,455597342,5259265039,7,867648,17600013,1088016,3840038,8448040,6720041,192043,7,147092416,238868743,334679885,112242645,69907863,73463525,4342438,52224524,7,35136,8012,56017,240023,24037,72038,72042,2,41239518,60801707,1638477,2,2752,12823,7,99220173,519794128,572619665,239580119,24040037,20018538,35450027,506266764,7,861504,140813,793616,1382423,998438,614440,806441,1,17915051,8327,1,93,7,27202176,9653905,127781972,51015390,29286501,126998825,61783723,1425412620,7,979776,5376007,1088012,1856017,4416023,2112037,1152038,4,239786901,160315737,232302302,125062058,90119181,6,132416,128007,192013,64029,64031,64037,4,59935239,210623061,286401751,109068073,385024140,7,130752,896007,320013,192016,3392023,192038,1152041,7,923071437,1104216401,971303061,118752293,57347494,34572393,1504363,10253,1,93,4,216145,262622738,125586135,12143462,385024267,7,130752,896007,320013,192016,3392023,192038,1152041,6,411409991,275317455,256745169,587142359,85235933,109658661,162817027,7,80256,672007,280013,256020,168037,24038,264043,2,90573069,4822251,5259266064,7,867648,17600013,1088016,3840038,8448040,6720041,192043,7,156581568,188808647,348799437,180543696,389015577,29221727,52867173,12811,2,71,89,5,101216209,296313047,117855070,56417445,77458218,933888273,7,412608,1984013,1216016,2496023,2112037,1152038,1920040,3,29732743,124511839,161020389,1425409038,7,859968,5376007,2624013,1856016,4416023,2112037,1152038,6,162166087,102083532,44178773,16181926,32065449,841707,10245,1,94,2,296500969,1777835,54273029,7,32576,224007,48012,56021,56037,8038,88043,5,209898503,35742033,120893918,237539305,62068011,4620290066,7,625344,832013,2368016,768040,16704041,5376042,7872043,1,49678571,8723,1,94,2,107825165,80934185,19660884,6,4288,102407,12830,38431,64041,38443,1,51977448,19660885,6,26816,51207,64030,38431,12841,38443,1,2668454,0,0,10,185775205,102487146,3557299671,5868680677,916948458,432379371,8059058078,2005821349,951724389,2028423720,2,147348866,494847296,7,22728996311,3369530854,4164765160,7730665,685492648,285375082,1109916267,3,325357760,336473475,90096769,6,151122411,9195836887,1592595934,8161785320,114629035,1077582443,2,456526402,207823043,6,1452921323,3463165399,2216801766,1310057960,19515302,251718058,2,906124162,132584896,8,6980220375,714552806,1777485291,170162533,1211398568,800872875,2484861483,103189099,3,549805186,176584448,19143233,18,1279352869,6289666533,6959579626,1152611109,1404556127,1770193957,284964202,5303518679,26642388446,1999541733,2956842475,4737341029,580196203,2908747678,10248292319,3323009003,1240852841,724986539,1,289752642,12,3963356011,3483063383,8009299110,12217021608,568522024,8467846441,7965877719,1975834089,3371472875,3518003561,95123880,1355946731,2,1036221762,105112963,12,9230803423,1409082219,2239624107,1818055767,138405352,1681549215,5043927007,942200811,15284649,3130849832,3028130411,102202026,3,178020034,112998016,389917315,9,5343871454,9805128798,1166251494,10219366309,1549711270,66688939,467298730,2861967912,142289643,3,123500992,41002435,56675457,19,86302763,15846126029,616677840,10547827179,3070419819,439608350,1046860843,1070572646,3585635685,5219902949,121226726,4854921126,2365056937,2770970981,150374758,557693350,17861035,3647703659,774556395,1,33636291,15,1437405662,784561175,3951096938,5396256087,12192323031,3249436127,3570185707,18576998,2117597086,16344283045,915179494,4040571237,71149992,3111500202,191531755,2,569893826,204474947,5,1719468887,7559820777,1424377323,2992072606,2761852843,2,27650176,263439875,19,2060591565,3027218896,29845918175,8000156133,5913461227,114807589,2981798750,4849316959,281416934,2976183639,1406916055,8209712613,1349531115,21620361125,1408374694,1968773035,7579981798,2785245542,1849559403,0,7,2880827877,13551047831,4767995366,104117739,409897317,598985126,1262094761,2,87713728,18336769,13,17888276959,4031660523,4083389291,12289168279,8075088798,829556053,6569653719,608609768,1913735135,2120828907,885774760,757873257,675146347,3,134976384,25057155,175743617]
private theorem ok_34 : checkLeafNats false 21658 G_75 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,0,72076,2,35269324091289674665008,73225463288973847711041,19,9600001,7,907968,1216013,64020,192022,576031,576037,192043,14080018,7,1325248,384007,2176017,960030,768037,192043,64044,592036,7,54912,16007,104021,32030,8031,32037,8043,149376108,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,1991770,7,29248,212497,92180,92198,5159,204840,163881,149376073,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,9856044,7,141888,704007,1856021,1280022,384038,768041,512043,67584009,7,977472,8384013,1472016,13056022,3072038,4032041,4800043,87680050,7,4218304,9728017,2816023,13568037,5504038,5440043,9984044,2342433,7,103104,140813,217616,96023,326437,153638,134443,17356803,7,460992,716813,1446420,3110422,1881637,307238,768039,133,1,95,384142,7,3079,8913,147286,12766,11239,32105,49132,6752078,7,1344,176016,256021,656039,16040,1824041,768042,13568038,7,457024,224021,2624022,1856037,192038,480039,2720044,150,1,94,3968026,7,78016,576007,576017,256022,128038,384041,128043,1651217,7,15936,25613,83220,86431,105637,144042,268843,25712,2,2752,12823,21,1536172510,1278218732,5633946666,1950631013,5381960807,441324844,2614216159,4741502437,1216837095,5296780778,4185245612,843991019,9213200364,541727077,1326795110,1076660586,717887914,180079083,1183660652,865721003,1074821868,1,129889920,42,9560065152,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,6,202160144,392863895,517916383,272840104,139140075,428781228,127469824,7,29248,212497,92180,92198,5159,204840,163881,5,1129526482,1373630295,88687143,104470378,443483692,9560064065,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,5,305173703,430219342,594078943,103692585,144638572,127467586,7,29248,212497,92180,92198,5159,204840,163881,7,53837824,657160967,78546829,182868948,100983909,58449894,14979691,9560065154,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,4,122672333,551005719,29553446,90619819,614401155,7,907968,1216013,64020,192022,576031,576037,192043,3,47301767,724689567,43260010,614402308,7,907968,1216013,64020,192022,576031,576037,192043,7,52108480,210863245,192952912,538609622,61797861,32734886,182607719,37888068,7,54912,16007,104021,32030,8031,32037,8043,7,24976768,140560977,130286421,549928663,250293022,99314277,136679723,901120067,7,1325248,384007,2176017,960030,768037,192043,64044,7,98961920,95534289,249060439,229785501,113452069,96269414,15149739,901122309,7,1325248,384007,2176017,960030,768037,192043,64044,3,31643328,33553680,83294102,1683456070,7,2218944,3232017,928020,4128023,1056039,1440040,1344042,4,140112583,31943057,45553125,176811,966656135,7,20416,1472021,3232023,448040,2144042,1504043,1184044,7,140909568,177867277,98489365,422578782,159087589,43368167,166457705,149913860,7,103104,140813,217616,96023,326437,153638,134443,7,6472064,53084113,38111767,396285981,51231976,39419627,55759084,49152133,7,5952,64021,64030,64037,64042,128043,128044,7,47367104,55906957,95443664,327279391,87272297,145029610,15664043,794624263,7,541888,896017,3648023,384037,1088038,1088042,128044,7,138557568,59819153,174320853,138432150,25514790,55698025,139525162,5611520261,7,4218304,9728017,2816023,13568037,5504038,5440043,9984044,7,94263424,255054733,118677712,97516054,455314718,470959013,23956839,9560064264,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,4,336345623,20365350,190084264,114791787,127467785,7,29248,212497,92180,92198,5159,204840,163881,3,207187729,930742230,30981607,966656522,7,20416,1472021,3232023,448040,2144042,1504043,1184044,6,58762769,353027543,47779486,98000869,30917162,62992108,127469579,7,29248,212497,92180,92198,5159,204840,163881,6,216567616,359593744,321942549,446289559,744695593,54447146,9560065034,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,7,329870528,157095821,467384529,868429655,252887718,163468201,10459435,5554177036,7,2742336,12608013,7232016,30912023,3264037,2304038,5760039,7,4261824,144620241,203594709,98759126,254020901,44990118,55031466,105678861,7,15936,25613,83220,86431,105637,144042,268843,3,353879687,94789983,210760940,9560065038,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,7,168519616,283957197,16296465,96940182,324749221,109605990,93273835,794624523,7,541888,896017,3648023,384037,1088038,1088042,128044,2,270320663,179739877,1638476,2,2752,12823,7,51195392,126255120,169243028,15959254,20222439,15503593,111421930,657409163,7,1155264,752016,224021,1632038,1536040,288041,432043,1,60522213,8326,1,93,7,16194240,107467149,16169876,243182295,31091621,20249190,23093671,5611524619,7,4218304,9728017,2816023,13568037,5504038,5440043,9984044,4,16755159,235625887,102499114,459356268,614407180,7,907968,1216013,64020,192022,576031,576037,192043,6,5317329,339302359,33726566,177017385,153961131,179856620,2215936139,7,1213504,128017,2880023,3712038,4704040,4288043,2528044,7,58557568,178318097,582970965,37704279,260919717,120885094,37267755,10252,1,93,7,50966848,98167568,97796565,160650711,44082151,128610345,143349866,2215936266,7,1213504,128017,2880023,3712038,4704040,4288043,2528044,5,379281809,164967518,350503653,11068138,166196907,1110836227,7,460992,716813,1446420,3110422,1881637,307238,768039,5,36235984,168183575,46365919,115473893,60487787,9560066063,7,1563072,31808013,2048016,6912038,384039,15360040,12288041,7,180455872,402839632,102368212,230916374,82979941,59731110,97350443,49156618,7,5952,64021,64030,64037,64042,128043,128044,3,167331537,186933719,107618986,5554176272,7,2742336,12608013,7232016,30912023,3264037,2304038,5760039,3,51864485,1099370,79451116,149914637,7,103104,140813,217616,96023,326437,153638,134443,6,257287367,9823825,63141406,66093670,145290857,391531692,10245,1,94,4,119859925,128032102,207148969,59894059,868353029,7,457024,224021,2624022,1856037,192038,480039,2720044,6,55574942,31533599,432000489,101504618,33301803,77156140,432130065,7,1344,176016,256021,656039,16040,1824041,768042,2,68461286,17750183,24584274,7,3079,8913,147286,12766,11239,32105,49132,1,92120748,0,0,9,814113836,754697317,1671111786,242899301,1206045030,203368875,247978475,3433638636,12344703788,0,7,203990487,857716200,5502130155,683293098,12638661100,472566507,11103419180,2,424076992,254032193,7,7038312940,16638862807,2090173928,2676172716,4392126828,1394203372,9374051116,2,20199808,168838849,9,3027268716,16109819351,1667782120,1401407914,1274661291,4104215084,4097710700,5260536556,11428387628,1,19448960,12,6159708638,10297841111,2980238822,1639679464,315099560,2067401130,9498036652,745441771,12991728172,10800081516,131373739,9997232940,1,298764865,15,6690689516,2029757290,217564517,3864163813,15607252965,7496484843,1821485036,1395190117,593402219,7422093676,138029546,161552938,1331317418,2033437420,3128797996,0,16,10109534700,4885808039,142971942,674841705,1785132139,17665619052,14341744087,3966617062,2238986604,466573734,549280171,9538509228,661195304,327068331,5668903660,13893151532,1,84311872,11,1085305893,14825969111,3478705640,26698655717,4098529260,1979304300,4190190251,5831473836,1148349163,6502406892,4998150956,2,34754624,186059777,11,2302276076,5968880748,12105364968,1613280746,6116095909,1296533420,2140100965,161286507,1983261164,1553095208,268159658,1,554286528,17,17809445343,2764952037,15011742183,12082951020,278483857,5210870821,65000550,512582759,753583595,8309868517,177973609,383568236,654322086,820832679,4362574508,1598155499,815049452,1,62103809,15,280678890,409060459,3073291372,13374424535,1200264678,23066531308,13205583774,18892621733,10100820325,1626163563,45996456,4108536234,988850603,3223067372,7736343340,0,9,2931365350,2321872359,3647797228,1104226661,482605414,613943723,1274829352,106736298,3133180588,2,240647104,147481665,20,13489586654,15720509927,16304841194,650806367,442680426,2758796396,1006970156,7659595244,2773698412,2388527013,6441043879,5173868518,2707777515,8262240613,3464517994,5031037291,5665974636,211261866,3730492139,5443119852,0,11,4048601579,14896194412,4270876119,1687557606,845825511,1407125419,402901349,252418411,1187223974,171006635,18975468,1,74641600,17,1121117036,11246424997,1332417450,1146389419,4305896492,5073802711,4167108072,1691850219,358614950,8997820383,400496998,281409900,2947459498,5955901992,1382136363,669178603,5870750444,1,87323328]
private theorem ok_35 : checkLeafNats false 21658 G_77 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,0,0,191715,2,21690833147795755080853,42235045118104024863827,19,13440001,7,1375296,256007,576016,640031,512037,128043,1984044,7104018,7,666816,192007,32012,1088017,480030,384037,96043,592036,7,54912,16007,104021,32030,8031,32037,8043,149376108,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,47488090,7,789952,6464017,2304038,128039,5120040,4096041,2304044,2544073,7,43072,232016,144038,8039,320040,256041,568044,1152006,7,87104,128007,48021,352030,144031,144039,80041,14976044,7,272448,3264007,640016,2176021,384038,1728041,192043,7328009,7,176576,1200007,656016,224038,1008041,112043,1408044,780850,7,32704,83212,57617,32023,108837,51238,44843,10960033,7,510848,1248016,504023,1432037,736038,600043,704044,336003,7,14144,88007,8017,8030,8037,40039,56044,133,1,95,1152014,7,2624,320007,48021,160030,144031,144039,272041,6752078,7,1344,176016,256021,656039,16040,1824041,768042,13440038,7,393792,3648007,1024012,1216021,576030,576037,1536039,150,1,94,29312026,7,661056,6208007,4032017,768038,3456041,384043,640044,33024017,7,514368,256017,1216030,1792037,2944042,5312043,2752044,22,806076453,1855406535,94872021,1890378215,1312514853,882455653,2003510374,3003507820,1588184423,6478161383,2444920300,7437842021,1534039974,4865410983,353974629,1232472422,1408076139,533084582,934193575,6694304172,6054476460,5128530732,0,42,9560065152,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,4,327702869,20184279,94772008,76193707,3039234304,7,789952,6464017,2304038,128039,5120040,4096041,2304044,4,432957841,115087206,28446185,27910507,9560064065,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,7,439256144,42236625,118512917,112578585,342164254,55424937,88343275,3039232066,7,789952,6464017,2304038,128039,5120040,4096041,2304044,7,148110144,206806801,10618711,240149797,96376614,37564843,64059692,162817154,7,43072,232016,144038,8039,320040,256041,568044,7,22640832,94793424,518421591,132552358,95431465,69935979,74984236,860161155,7,1375296,256007,576016,640031,512037,128043,1984044,2,35126570,124885996,860162308,7,1375296,256007,576016,640031,512037,128043,1984044,6,48924423,49874512,62793887,23469605,132161127,109560556,37888068,7,54912,16007,104021,32030,8031,32037,8043,7,144725504,87893196,158016592,61464023,84225445,4171114,108478891,454656067,7,666816,192007,32012,1088017,480030,384037,96043,7,179863616,29757452,129317973,196470551,82557477,32279014,51201643,454658309,7,666816,192007,32012,1088017,480030,384037,96043,1,179271017,222412870,7,101184,179212,73621,240023,393638,518440,441643,2,58794854,42881449,1658880071,7,2226624,3808017,4000023,1088039,1568040,1216042,928044,5,436390151,154390111,73167591,7643242,236253612,8328,1,89,7,144410816,18741329,204906527,323642021,27165799,230867305,82306476,701440260,7,510848,1248016,504023,1432037,736038,600043,704044,7,34294400,96222353,50004633,28931486,3884261,46209323,43084268,5783685,7,2572,11221,5591,7705,20382,5477,9387,7,121350592,54141137,363950687,79362661,55993319,88882730,27656684,52224264,7,35136,8012,56017,240023,24037,72038,72042,7,108870144,119227729,164582933,265510551,35214951,25493737,53380906,49971461,7,32704,83212,57617,32023,108837,51238,44843,7,116603840,352121223,7564496,501346143,488157925,108667367,187096748,162816265,7,43072,232016,144038,8039,320040,256041,568044,7,8817920,68887184,578851415,24509094,138626281,12100715,433450988,3039232266,7,789952,6464017,2304038,128039,5120040,4096041,2304044,3,16599334,226157800,352087788,8715,1,89,2,115222634,27555948,3039234060,7,789952,6464017,2304038,128039,5120040,4096041,2304044,6,145428992,393222736,128963223,497064488,121568619,23133868,9560065035,7,1874112,8960016,17984021,6912038,384039,15360040,12288041,7,279756928,348743505,723701719,32058085,63461478,18216171,141852140,2662401037,7,1563968,5568016,15264023,672037,1216038,3040039,6304044,7,8543808,301862599,163383637,131275806,5681701,58565158,47754283,2113538062,7,514368,256017,1216030,1792037,2944042,5312043,2752044,3,611487111,209074709,155360350,162817039,7,43072,232016,144038,8039,320040,256041,568044,7,211091712,58426055,95183372,101135633,495280671,67749733,35647531,52224524,7,35136,8012,56017,240023,24037,72038,72042,3,69084439,82968357,98892202,1638477,2,2752,12823,7,88276608,88566924,22415509,56793559,63752485,14052839,96493930,354304135,7,45312,32016,1128023,368040,616042,472043,936044,5,44313681,69815077,34239782,52758251,67654572,49975820,7,32704,83212,57617,32023,108837,51238,44843,4,605807379,36844325,98388842,62949995,860167181,7,1375296,256007,576016,640031,512037,128043,1984044,4,307836503,3272102,93664680,129318825,222412940,7,101184,179212,73621,240023,393638,518440,441643,7,103118976,116318033,303556437,158045221,22494246,36215847,2126633,354306061,7,45312,32016,1128023,368040,616042,472043,936044,6,35996430,10718933,41664166,62223784,55939049,47078891,222413067,7,101184,179212,73621,240023,393638,518440,441643,6,231045009,360650647,407753374,260247461,63349350,148787883,21505027,7,14144,88007,8017,8030,8037,40039,56044,6,3647120,229544791,19740391,22514856,42871850,162045932,162818064,7,43072,232016,144038,8039,320040,256041,568044,7,178096000,279970896,326221271,41278310,127770921,98983019,161291756,5788171,7,2572,11221,5591,7705,20382,5477,9387,5,116882193,448136279,257095326,47926309,2564458,2662400528,7,1563968,5568016,15264023,672037,1216038,3040039,6304044,4,221873503,2857767,3243562,77448748,2662400273,7,1563968,5568016,15264023,672037,1216038,3040039,6304044,3,69851685,40705578,117424876,701441038,7,510848,1248016,504023,1432037,736038,600043,704044,4,120539847,203632414,26829222,38645289,10245,1,94,1,11936486,860161029,7,393792,3648007,1024012,1216021,576030,576037,1536039,4,23100935,165628126,7835615,187666473,432130066,7,1344,176016,256021,656039,16040,1824041,768042,3,7579046,46843623,1153129,0,0,12,1117762661,5491127402,6059045996,477238630,4982785495,2864396190,2425255851,2631980972,1491064806,57780650,3371043499,4802190124,2,415288320,453393089,4,17419994583,490940838,3628423592,4570409580,2,215763136,207674753,9,2091546071,5286045160,4764382699,1413421482,6568118764,286071336,7202179692,84409067,6312221484,1,297504769,9,177943015,10757572055,6115292648,165647851,433363371,2110794220,121846312,1766738538,9180629804,1,403327296,11,558630246,1077450199,3453527526,1201272296,4873696748,12223727980,3107936680,368892331,199387818,792025772,2613705516,0,22,5748134357,5180510686,8727179743,754192869,3833766378,2769208364,5242856535,6517450085,511870314,9676719575,477369835,2842032030,5933488037,3118450655,2859218917,402409450,2036758889,54618475,158345643,3473074666,2754226668,449116972,0,17,4785644454,8568234919,34844038060,692900969,2538308958,2787186022,10919630295,1288718758,1100011944,1391012265,1685768679,1420216809,8798902764,4487121452,68938345,5489138284,12191509292,0,14,2448122791,2204472677,5098849771,721786794,6241318885,434403750,2137790888,600885673,2455964076,170633705,4351498792,2557196844,2305624747,1382075180,2,96402240,443529089,10,26031208350,17117251493,274413926,246610281,888482215,995088810,25057767,597162476,3717577256,1174022700,2,201859328,39110913,19,3266781669,12257247719,4039102956,3148493734,70399083,2732729452,35652949,11757585758,3840660837,2362295654,6705841623,531433054,6101292959,2237851560,2432657322,3065616358,1457678759,989616553,375224809,2,174722880,219871937,14,804188645,2225857637,497927274,1102398822,8006542807,819041766,2126236005,2212354411,5322320298,2095544747,10560559656,2170579627,5685369516,3499973420,1,743931201,4,378342,687495590,1374538284,5253233452,2,40967104,158160001,16,13449097685,38102659550,21253382629,7148380646,13279269351,3176199276,10735826405,12100822508,15709751199,5951285157,1866442663,23874254764,8457017318,3064105318,194296555,2660727532,1,480439553,7,916124773,96360364,251185515,62519718,3987879,563796457,2180942572,2,128055104,33312193,17,5162668511,5677749150,1944651093,3366479199,7167239656,2532870055,3161028524,10048026591,96561576,262044074,875641260,255752682,1342196204,4566280744,918968937,2739260010,1578371756,1,88126208]
private theorem ok_36 : checkLeafNats false 21658 G_78 L_36 = true := by decide +kernel
private def L_37 : List Nat := [1000000,0,0,103564,4,53706882418309511070783,124312986432718552220797,119060772932518133417109,85105898440832870347845,20,1728001,6,168384,192007,224013,32020,96031,96041,1152018,5,111296,128007,192017,64030,64041,1152036,5,111296,128007,192021,64030,64041,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,2432006,6,178496,128021,384022,768030,64033,192039,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,153612,6,6464,115207,25609,12821,38422,38440,2256050,7,110592,672007,136012,232017,288023,144038,264041,3008033,7,137152,896007,512013,192021,384023,192038,352041,224003,7,6656,8007,24020,64022,8038,8039,32041,133,1,95,142,2,71,97,206,1,97,8832038,7,249792,2496007,1024012,640021,576022,960039,576041,150,1,94,384026,4,3904,192007,128009,64017,145,2,71,93,21,1557983239,7990170065,6616084949,2626294231,972710374,5635568103,753136478,11834811241,5680288670,1328551015,9816712297,712426790,11853710697,5226284519,2310940137,539686758,3675555743,3568703401,1570928614,441682473,634391145,1,157545792,44,24577152,3,3904,128009,64021,5,420255950,357688469,139505247,17057000,123343785,24578304,3,3904,128009,64017,2,259865809,130625246,24576065,3,3904,128009,64021,6,1806103815,52845577,693341454,34639253,401476503,545537384,24576066,3,3904,128009,64017,7,444080967,764581325,727852881,497004629,566274777,277771686,36204777,24577154,3,3904,128009,64013,5,653139399,59751049,332234893,678233047,31370472,110593155,6,168384,192007,224013,32020,96031,96041,3,226237255,41979789,206335337,110594308,6,168384,192007,224013,32020,96031,96041,6,111600583,279144462,143253589,225611297,40418598,37685735,73728068,5,111296,128007,192021,64030,64041,7,298471559,681680333,611170321,613731989,179906141,13537894,111005865,73728067,5,111296,128007,192017,64030,64041,7,148468928,306793671,63833868,25277012,106850073,153303839,59680617,73730309,5,111296,128007,192017,64030,64041,3,378259847,51035657,200649759,8192070,4,1856,64007,64009,64023,4,58864839,31819405,304876370,8097638,796672071,7,1095872,2160017,112020,112038,352039,1632040,1184041,5,171013517,101031316,196158230,6046759,33053097,8328,1,89,7,1226543116,1344880013,166373972,247145502,129475943,46557352,112438441,192512260,7,137152,896007,512013,192021,384023,192038,352041,7,676309575,65533713,267087252,377630105,230969245,451387743,97686056,8325,2,71,89,7,308669005,398500689,481257045,50014038,36053990,40047015,84788265,3907584073,7,2676288,1792012,5632017,18816023,2112038,3648039,3264041,2,34846174,122290921,3907584264,7,2676288,1792012,5632017,18816023,2112038,3648039,3264041,7,393566349,633922065,621469973,338972703,101635233,110041126,7919847,144384261,7,110592,672007,136012,232017,288023,144038,264041,7,163382087,997655692,1029380045,112768785,495623839,92283175,196850857,24576266,3,3904,128009,64013,7,526753741,372374225,145192469,99068375,53859046,141341352,53546921,24576267,3,3904,128009,64017,3,853523282,24215399,145795369,8716,1,89,6,42309713,152736727,288279006,15681894,91636392,172349865,24578061,3,3904,128009,64017,7,155938944,171366285,22881877,189147863,658301273,285091489,136017705,24577036,3,3904,128009,64021,7,160056448,626226247,367287948,659874324,995289305,160335974,85129705,632833038,7,418368,1696013,560021,816023,864038,912040,1584041,6,561259399,46295754,67181324,59443093,50660631,3618470,10255,2,71,93,3,394049543,3598542,261901663,24577040,3,3904,128009,64013,7,148918976,402911559,12416844,179005717,116191961,19264422,19219305,3907584525,7,2676288,1792012,5632017,18816023,2112038,3648039,3264041,5,68138503,67234327,12366750,5578598,18477801,1638478,2,2752,12823,7,5268295,407474381,599536209,552596373,324414303,28128742,59806569,147457165,7,237248,192007,832009,128013,192021,384023,192038,1,84170665,8327,1,93,7,113540812,82892621,25961876,136621463,5270310,28114792,52101865,144388621,7,110592,672007,136012,232017,288023,144038,264041,3,315692949,417931166,187763945,110599182,6,168384,192007,224013,32020,96031,96041,3,155546583,25406246,178850344,8192141,4,1856,64007,64009,64023,7,40748487,839614604,752708301,8027412,269628761,145624742,24277097,10254,1,93,6,370527879,20549129,291726414,36089493,118348247,23972966,1638479,3,2752,12807,12823,3,40153610,67404254,68722534,8192268,4,1856,64007,64009,64023,7,588851527,289500433,18468117,405817369,264236253,100505254,173337065,14337027,7,6656,8007,24020,64022,8038,8039,32041,2,314410583,58012326,24578065,3,3904,128009,64013,7,223573511,249937865,1054980877,604874641,1038777045,111403809,60626598,12812,2,71,89,4,59427473,131542935,215596446,174421097,632832529,7,418368,1696013,560021,816023,864038,912040,1584041,1,169933791,632832274,7,418368,1696013,560021,816023,864038,912040,1584041,4,152870791,10011366,77328679,55892777,10245,1,94,2,192944850,53534440,565249029,7,249792,2496007,1024012,640021,576022,960039,576041,4,316548807,11830097,91018130,47217320,10259,1,97,3,82228513,3360614,17263847,0,0,8,3374453417,8284869726,825160809,3711563110,12186544041,3379419241,1722272169,1461029416,3,97578881,232765250,634154304,6,4719720,5521896809,1253705192,2861815710,3517159848,2817022569,2,363493314,460114112,4,11593052649,11338290665,50444713,718060137,3,522850113,116914307,100341250,7,5464789479,1668719081,171025766,4674188776,3647903209,1374345640,1191410216,3,331146369,125407618,130998720,9,4609065447,3341857641,5448827998,9148118185,2750637542,696296936,6066629032,4317788712,967293545,2,14250817,97427840,19,4006187486,1153946086,410456551,15089951209,691745577,2798302293,2007360661,1190937877,1981764966,938440039,2589689193,9090827742,315704807,6477862377,17647187870,6960584614,26013276127,1365039529,3111778857,0,15,12831764961,7396602342,12807459430,928129894,7953961874,6329725863,7968347049,1478771816,994145446,21783639208,5524547031,4760929766,655935910,607828521,34916969,2,642139393,298353858,12,4518740437,6701929576,295277929,6497482216,15114753641,10949244830,4097927081,1435072489,395651494,7283501608,2682165801,2039011945,3,99389185,79266498,264464192,8,15556305374,31464412254,462390615,2781464478,14143358889,3975825960,2532985385,2863749737,3,16818883,21626050,131293952,21,4401734101,1922032086,21489308135,832053926,315093673,3749327646,617845863,4591883605,8565544286,363267430,1924068713,12806313438,440215015,3733898729,6539306913,2071230886,232679847,1896073640,13830569,1138444841,2762295913,0,12,8075964905,3521934430,4812055657,594589153,5191218662,9150420894,8325719974,10799171497,5115705768,563235305,8813931048,7303690857,2,248309505,223556226,4,8714213278,4498749353,90458664,2368166505,3,40787075,7788930,96555968,20,6020542933,44848112094,2437390815,16939786727,8463438313,2063786837,2202919774,7209935774,774403175,4807820393,242107741,2574660959,1532298600,11134875113,1735055270,5733730215,16156350377,4091516902,554457575,3157772905,0,10,5941899751,13670158825,933130918,1156928998,535709159,4517836649,1936697257,838867366,1475398185,3986942569,2,7397442,315348928,14,291721702,4364444135,69849960,5268222871,1820370078,4211106977,3019240616,1073186153,1015748510,2945558439,4426586536,5864372776,2171681321,1073486441,2,122618689,443103680]
private theorem ok_37 : checkLeafNats false 21658 G_72 L_37 = true := by decide +kernel
private def L_38 : List Nat := [1000000,975,0,270960,8,11418948492022476028959,107508513843001526572129,100349429215577915827246,143710513063220132074636,92499309260787058525285,70953444511986198582610,1799905445244127237761,85409001109800500909123,20,107521,6,10432,12813,7709,7711,2597,5160,5376018,7,508736,832017,192025,192029,384030,128037,256040,5376036,7,508736,832021,384025,192030,192031,128037,256040,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,2432006,6,178496,128021,384022,768030,64033,192039,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,153612,6,5696,76807,102409,12821,38430,38431,14592050,7,744128,960012,1216017,3264023,704037,384038,1792040,14592033,7,704192,1472013,1216016,3264023,704037,384038,1792040,11520003,7,367168,512013,960020,1344022,832037,768039,512040,133,1,95,142,2,71,97,206,1,97,11904038,7,430016,768012,1216021,1344030,128037,1152039,1216040,150,1,94,180,2,71,89,244,1,89,22,3273089054,727347239,969412648,2822029799,328987486,90047335,919065448,1616184421,7121532254,882550119,574178664,2030192040,2274190813,2412385759,6215980517,4199126503,1180845983,475420581,566642663,938690919,284043624,184076712,1,83090240,46,24577152,3,3904,128009,64021,3,447118985,171502293,135792025,24578304,3,3904,128009,64017,7,40512064,113415687,378648209,53028372,449540247,235026142,204928360,24576065,3,3904,128009,64021,6,843368007,594022153,237244942,165866645,703818201,653732639,24576066,3,3904,128009,64017,7,115453632,157640340,28546198,47515422,16804641,203046,69129383,24577154,3,3904,128009,64013,6,55713159,194042509,68123150,650841879,18315293,246137896,6882435,6,10432,12813,7709,7711,2597,5160,5,143660573,29813854,310523807,16085415,94307176,6883588,6,10432,12813,7709,7711,2597,5160,6,133746133,97108441,341332766,213484063,275187489,5258599,344064068,7,508736,832021,384025,192030,192031,128037,256040,7,50842368,534861895,117809868,37371092,402322391,164671269,11960550,344064067,7,508736,832017,192025,192029,384030,128037,256040,7,151606848,511470023,997909,223286551,269188829,103083045,77414886,344066309,7,508736,832017,192025,192029,384030,128037,256040,3,156654471,51738000,40965652,8192070,4,1856,64007,64009,64023,2,156772874,61977126,9830471,6,11328,12809,25617,25625,25629,12839,5,28428749,18192530,208495583,64121895,20325672,8328,1,89,7,116439296,22705549,80936085,178742941,125064734,120239589,74634407,933888260,7,704192,1472013,1216016,3264023,704037,384038,1792040,5,92610368,434175629,41828372,7359078,28682535,8325,2,71,89,6,141097728,544769799,195241484,296330260,336259745,1334311,5554176073,7,3580992,1856012,7232017,30912023,3264037,2304038,5760039,2,194032983,24714853,5554176264,7,3580992,1856012,7232017,30912023,3264037,2304038,5760039,7,94078976,92185415,203595337,57285516,21949012,95284694,124698207,933888261,7,744128,960012,1216017,3264023,704037,384038,1792040,5,101416192,12655628,550712287,419691877,111367847,24576266,3,3904,128009,64013,4,517477703,588168457,159899415,417924957,24576267,3,3904,128009,64017,1,38192743,8716,1,89,5,249785687,48610713,306297694,83987877,65958311,24578061,3,3904,128009,64017,6,55236160,1152084105,341581709,303141845,215428375,382916318,24577036,3,3904,128009,64021,7,237679232,322216012,303362514,226515924,742584023,481063,246700456,5554177038,7,2742336,12608013,7232016,30912023,3264037,2304038,5760039,5,106329799,38044941,175854990,148663839,15319592,10255,2,71,93,4,218190357,59731671,304489694,111578984,24577040,3,3904,128009,64013,7,218419584,211579719,138445708,155067924,75408921,97970207,14010085,5554176525,7,3580992,1856012,7232017,30912023,3264037,2304038,5760039,3,113891159,100373278,50703911,1638478,2,2752,12823,7,75889472,5816647,114851212,74642644,109813209,16079199,45766949,147457165,7,243008,192007,832009,128016,64021,384023,192038,4,14626261,3913823,84262311,91227624,8327,1,93,5,29254737,10295954,66315230,2176743,5330152,933892621,7,744128,960012,1216017,3264023,704037,384038,1792040,6,169394325,507548569,464409182,98837919,28853479,19582760,6888462,6,10432,12813,7709,7711,2597,5160,3,63444295,238887241,178144535,8192141,4,1856,64007,64009,64023,7,142678016,24248903,150074000,578924626,84056789,91951959,94629798,10254,1,93,6,1101120,95331783,67572297,14027788,78162390,1228646,1638479,3,2752,12807,12823,2,13204554,971622,8192268,4,1856,64007,64009,64023,6,294608785,558912087,268376157,150595358,48018789,301576744,737281027,7,367168,512013,960020,1344022,832037,768039,512040,5,9560457,152209554,91050839,39017757,1855719,24578065,3,3904,128009,64013,7,45574144,1376363783,597893321,66227596,450932368,311337431,818583453,12812,2,71,89,5,138862615,209112541,345047518,38693029,1466279,5554176529,7,2742336,12608013,7232016,30912023,3264037,2304038,5760039,2,2869133,101880735,933889039,7,704192,1472013,1216016,3264023,704037,384038,1792040,4,549171018,143551637,182992606,122514088,10245,1,94,6,3848704,173473479,456688393,93294673,193348193,83874086,761857029,7,430016,768012,1216021,1344030,128037,1152039,1216040,6,407321415,357157833,77462481,17263698,288673438,248881697,10244,1,95,3,48036365,171484825,28581608,737284626,7,367168,512013,960020,1344022,832037,768039,512040,1,22519271,737280531,7,367168,512013,960020,1344022,832037,768039,512040,2,75581727,11076455,0,0,10,634458791,4266943582,386487783,3143661159,2253338472,6417213342,885479335,10338318248,995572072,3807124008,3,331032512,293808769,131646082,3,13278053847,2355324895,7086270440,6,10659587,50753344,21577860,22384897,213775109,138315586,5,10223055511,15765841367,3823409064,4767586280,3310582312,4,194928707,210122884,99351041,119491970,4,8936994263,228861864,1938798568,1023724072,4,43956483,303248384,558659588,164932870,4,15598920279,1113466343,2867365735,7397021672,3,216202247,84800576,563142020,14,3080499687,3346572631,2541421925,2139055463,7429129689,21632312798,424560217,274675303,14871340958,4275783591,11704162216,6419085279,5185116136,3581712936,3,1745667,85349824,215079556,15,21514220119,10397598311,412283496,2681480039,5360206760,4096083287,2671400286,3730883944,2456307159,7976658393,21911189406,837212135,257427559,364660840,299555303,4,122344003,42026820,71183617,369697861,12,3283804775,2159797599,100992360,5879883231,624076257,1911346663,20415465049,3980559975,249472926,12796929960,6186108895,2757351976,6,101598531,473152,59536321,20116101,66595714,88870406,11,1629713512,12678247902,11416794593,423687656,4624766567,38194784158,8783370151,9662166952,508611047,1645517288,664635944,2,311074560,213156994,18,11905073630,421798375,2084840039,24028959390,1700070167,781886375,194286673,460100702,1027630184,68072791,12433081815,11092309470,3397006823,2959152616,1603131294,12633614248,1851079144,4426521128,2,73823616,153521925,15,8862606431,4646213081,18280322526,8082322917,4585670119,1505961448,12727658334,11986130855,25697695656,15270361064,235583845,1990981991,6607792488,38025703,766048744,5,4023747,48603072,489756036,65186434,517795142,3,3858593255,10556762014,1221810728,4,301988352,168898180,32968065,97346949,14,7526446175,25855336,1111000537,1561695710,7611688415,3682063847,2228414055,1382004328,6831568807,16482658216,2405595110,10165786600,3766352232,1979529704,4,73108231,202853763,317164098,611004294,3,1973106151,11930281896,1665026600,4,36291527,182469184,13724929,106572293,10,298771303,19844342686,1253692903,960051047,4321367967,7968716712,6491711455,3660957800,188619239,1502394920,2,260975936,250345542]
private theorem ok_38 : checkLeafNats false 21658 G_70 L_38 = true := by decide +kernel
private def L_39 : List Nat := [1000000,0,0,593226,0,16,230401,7,22272,40013,1616,4822,14437,9640,19241,1843236,7,178752,25616,294421,38422,115237,76840,153641,384108,3,3904,128009,64021,384090,7,2752,51209,51220,76823,115233,19240,96041,384073,3,3904,128009,64013,288009,7,4224,48009,64013,16016,48022,24040,120041,1280050,7,76992,32020,224023,160037,64039,32040,544041,512033,6,21056,64013,64016,64023,64037,128041,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,3840014,7,12992,128021,1216022,960033,64039,192040,1024041,206,1,97,9984038,7,324416,1088021,1024022,192036,1152037,1024039,2560041,1152044,7,19776,192009,128016,128021,192022,96040,480041,1024022,7,15296,64020,64022,64037,128039,192040,448041,10752067,7,86208,1280013,1088020,768023,1344036,768039,384040,25,6914060301,1923883026,2112663589,10401787943,13104984105,20094612071,1362932560,16086229845,2081342294,3289199464,29849154601,12120274084,5963572500,5815239958,6289159460,6723749221,9676903783,13081892325,9683600871,10730391017,1957959973,1615698277,1559583208,20902537705,1408391720,0,38,24577152,3,3904,128009,64021,6,531712213,34006039,598334437,963037095,889706728,2439120681,24578304,7,2752,51209,51220,76823,115233,19240,96041,5,82433280,2339481289,361182861,414985441,679837416,24576065,7,2752,51209,51220,76823,115233,19240,96041,2,207658578,24564519,24577153,3,3904,128009,64013,2,2137782990,372178839,14746754,7,22272,40013,1616,4822,14437,9640,19241,4,125026944,182607591,96137768,564517865,14747907,7,22272,40013,1616,4822,14437,9640,19241,6,159863373,759548114,16780580,685888677,899371815,690876137,117964867,7,178752,25616,294421,38422,115237,76840,153641,3,222760078,387209192,847735209,491520066,7,783552,992020,544023,480037,704039,672040,3104041,4,194164178,225609239,62924712,268006505,491522308,7,783552,992020,544023,480037,704039,672040,3104041,5,492630857,1139435917,136428580,1355594791,1872454633,61440133,6,13632,64021,352023,32039,96040,32041,7,36062144,776927241,14340629,78977238,498825697,671041128,681432681,32768259,6,21056,64013,64016,64023,64037,128041,7,113465344,1027676749,176761552,536161559,208037733,236953576,1375336873,294912132,7,130752,320016,224021,672023,288037,960040,1920041,7,767385744,3052638100,1494018005,444132887,1233367141,664886184,1658186729,1277952261,7,757056,1216020,8192023,960036,768037,1792039,4480041,7,49193792,231514128,187317268,11811735,176272101,18599336,369034281,81920260,7,76992,32020,224023,160037,64039,32040,544041,5,368068818,673461605,408424743,108806632,954215465,24576262,3,3904,128009,64013,4,1168429074,184305815,296054821,769842600,24576263,7,2752,51209,51220,76823,115233,19240,96041,5,132430804,1429243108,347818853,1229931496,4611010153,61440520,6,13632,64021,352023,32039,96040,32041,2,684488421,128526632,24578057,7,2752,51209,51220,76823,115233,19240,96041,4,551239296,503341781,1879926679,2291106793,24577032,3,3904,128009,64021,7,385777728,3837388169,1631598413,341427796,1502287127,210039396,1232408809,491521034,6,182592,1024013,640016,2496023,576036,192037,7,16469568,675730509,226999952,115247319,318226853,834903528,913092393,73730059,7,20352,272013,56020,168023,72037,240040,480041,6,330630665,1782700750,180750113,81639975,849584552,2243185129,24577036,3,3904,128009,64013,7,48666240,1257978772,538164054,1826084,1072168293,339286183,2245390953,1277952521,7,757056,1216020,8192023,960036,768037,1792039,4480041,4,126027237,655161191,215484456,890676585,1638474,2,2752,12823,5,561313865,154609038,50514583,60447012,15354407,2015373,7,4365,7698,724,10583,997,423,3496,3,81019045,378377575,1811592873,81924617,7,76992,32020,224023,160037,64039,32040,544041,2,358202960,116666725,14752778,7,22272,40013,1616,4822,14437,9640,19241,3,94224777,234890637,647454103,73728137,7,34752,384009,64013,64016,384023,96040,480041,6,169721805,2730917710,117748304,360466134,1085466405,1160077225,2017290,7,4365,7698,724,10583,997,423,3496,5,267447053,24038181,710530151,328584872,2482772073,65536075,7,120896,64013,64016,320023,64037,128040,512041,2,343186725,162056616,73728264,7,34752,384009,64013,64016,384023,96040,480041,6,1258981394,196495895,602468069,269034727,945371496,1993401641,245761026,6,76608,128013,320020,768022,192036,384037,3,53915924,268389398,783855141,24578062,3,3904,128009,64013,5,932746185,769965645,209492366,288762583,169262824,294916616,7,130752,320016,224021,672023,288037,960040,1920041,3,278272039,113457000,1548388713,32769035,6,21056,64013,64016,64023,64037,128041,7,90748736,1520114057,66612309,247467798,678003751,257861608,3456017129,638977028,7,324416,1088021,1024022,192036,1152037,1024039,2560041,7,97597184,2991496265,42705997,839674192,518007063,803663272,3420841833,73729039,7,19776,192009,128016,128021,192022,96040,480041,1,244901032,73728130,7,20352,272013,56020,168023,72037,240040,480041,7,93867520,1561299213,501172046,517755474,438052631,435508647,138372136,4,683290239017,6778118891881,61627829680617,605297652374121,0,11,10083595113,29484737431,26992485287,47765476393,52795614633,15953778985,45644736873,17681951207,12827269608,65143843305,3817761320,0,7,7800882345,41385686487,11977328105,15527569895,100640492009,2649684520,50916420201,0,12,19116049317,37870584744,14459188695,21563192807,7941941545,10226096487,8689240425,3183602151,10785315304,3773000169,912210472,78227585577,0,13,73139630679,31529243239,21259711080,5966033815,20651443112,21035898217,26352989655,10777449959,22908859881,15987689577,1083173161,11329804775,46926387689,0,17,111181414999,8929632871,148266218089,6502540137,15173944231,39825536168,2383410537,29227935191,15286642151,4805490152,43190744553,9919559976,7640549733,17698032103,7737043432,71156001257,2877037097,0,18,8752382568,26575532901,102855527,14264685417,40009790376,8626377767,14593385513,8296776869,4234683863,4964582887,7545849320,18446050793,15532820837,28908030311,47922964841,11762452968,12788648488,75030313513,0,19,14144373349,38500917863,101688001129,53582029714,67345073047,2456130469,14114804775,31902823592,672355671,8244909415,38772471145,21122512357,20770182631,89768125929,14926739944,13149403625,19523230248,74369788457,47482595945,0,19,3552948839,15324091239,25887662953,5131154318,4910461845,1418900496,11964552229,2208826535,25931580887,55176132071,20580820456,159083800041,7382624551,8597776741,36129679720,52013398377,23921560041,10374765096,19191188009,0,16,2563199017,22826791784,2507314025,5835346983,11966190889,3108918631,7453455831,39761728999,129927091689,8819784037,13293783399,34514643304,55037241705,23308335592,26525026856,121372490281,0,18,11842380647,4660986728,1645900693,4227523621,9864660119,14318589095,13950964904,935327017,3483997525,31392179671,38273996263,77023557097,18702219237,21094050149,19699652968,6634842601,5481671208,32512440873,0,21,6563853207,10254640274,19305055397,11285664935,10587587752,2358666537,7218738519,7248315863,16925017575,5374637544,570844649,56916264,22291552613,10465741159,12095560040,22148823401,9205475815,295627240,56165321193,12933859881,29685004905,0,11,7959720535,33207300711,90173448809,73578890151,101940192169,1516135848,88819697769,27811023336,2352642600,62284053033,59973618281,0,18,15821607781,8748958568,5236929429,31345898391,10522154130,6901691687,9993725225,19139499479,8574313959,22297077865,3581065512,18836437289,19945916773,9360505191,8602737000,3200473575,29184158184,92807379497,0,18,15057523301,5330518632,16187134823,1673503653,36421247911,20149777320,3032290345,624428375,17050961257,15580517847,4028065253,18222458343,19392906728,2586257703,1940228455,11271305577,12579695081,906930728,0,18,5118989157,16031531879,79919805289,1183634344,2189976617,6195205266,953885991,4916856168,9982412247,15250359783,1848686056,45052028393,5806721319,28812331305,2537875813,15048280423,5931522408,15419783721,0]
private theorem ok_39 : checkLeafNats false 21658 G_83 L_39 = true := by decide +kernel
private def L_40 : List Nat := [1000000,0,0,198538,7,120606767237759687846912,76409926180681905929470,2286544628959085020198,121052002615864505226342,96809393125703518375486,99221237068375368189073,1820021566374332425333,18,142081,7,13632,9607,22733,660,7717,3880,1002,28416018,7,2707776,1920007,4928017,64021,1536037,768040,192042,9472036,7,902592,640007,64017,1600021,512037,256040,64042,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,5376044,7,17728,896009,64016,704021,1536022,768040,960042,358665,7,15367,64905,63693,7828,93718,46888,58602,448050,7,17664,64017,24021,24023,56037,16040,48042,113818,7,2247,19721,17681,3924,31254,15656,19562,2150433,7,81984,243213,166416,115223,268837,76840,230442,3840003,6,76608,128013,320020,768022,192036,384037,133,2,71,105,142,2,71,97,206,1,97,1075238,7,17472,70417,140821,172822,134437,115239,96042,535190,7,151879,75985,15253,14501,44839,52072,2154,7680114,6,230976,896017,256021,2496023,576036,192037,22,2234261541,197697575,2824536519,543138661,1436250983,2086306666,7376221096,1103819876,432944421,747537703,806106410,7180744104,10470561194,3270747621,1405662695,640600360,1348815146,345655653,774044007,749414760,1621916136,2754177514,2,92096768,242296193,43,24577152,3,3904,128009,64021,5,510675989,50658071,87269989,301106792,64631466,24578304,3,3904,128009,64017,4,288146193,529974098,53539735,51131944,24576065,3,3904,128009,64021,6,218865159,428671497,437249038,90847573,195360680,113019370,24576066,3,3904,128009,64017,7,86068608,131697737,288736781,338653585,78610518,145283236,286710058,24577154,3,3904,128009,64013,6,141407561,102290509,348048910,221922519,74017832,15336745,9094275,7,13632,9607,22733,660,7717,3880,1002,4,86712658,41873878,31925156,54170341,9095428,7,13632,9607,22733,660,7717,3880,1002,4,2269568,267526478,271085206,301202657,606208068,7,902592,640007,64017,1600021,512037,256040,64042,7,114151488,318032141,17555924,366526615,66721381,353157288,240476010,1818624067,7,2707776,1920007,4928017,64021,1536037,768040,192042,7,134155456,143419853,40035348,279476375,123177509,290388648,148342634,1818626309,7,2707776,1920007,4928017,64021,1536037,768040,192042,6,581166983,180637198,145473301,312726049,47988711,10030888,737280070,7,905024,256009,1024017,1088020,3072023,192036,1152039,3,149366343,54860813,86675877,258048135,6,48192,64017,320021,1440023,96039,384040,7,144291584,156049481,30417105,24483860,82557463,19772452,12236264,137625860,7,81984,243213,166416,115223,268837,76840,230442,5,29479249,124234196,117704406,290222629,74386216,688128133,7,191808,320017,736021,288023,672037,2880040,1920042,7,64388992,192182663,119642125,155055636,455415781,139633384,14415146,491520263,6,230976,896017,256021,2496023,576036,192037,7,114364800,68629585,60883925,93011670,86439524,76910053,90417768,28672261,7,17664,64017,24021,24023,56037,16040,48042,7,96423616,64334093,244526932,283193366,162249444,213399397,234006952,24576264,3,3904,128009,64013,7,25955200,165190153,402637901,73844949,595814935,214515240,304790890,737280073,7,934976,256009,896016,832021,3072023,192036,1152039,2,17032903,76896229,24576266,3,3904,128009,64017,2,125662821,77628647,258048523,6,48192,64017,320021,1440023,96039,384040,5,29098705,190941271,171852005,13961831,98583016,24578060,3,3904,128009,64017,7,192335040,27974033,218157269,1007801751,138998757,707798760,527585770,24577035,3,3904,128009,64021,7,321480384,107196297,300024973,553847185,563468823,73032488,253580970,491521037,6,182592,1024013,640016,2496023,576036,192037,6,37579273,26624138,21475537,7046625,12755816,121268202,172034062,7,10368,368013,344020,72023,168037,720040,480042,4,301931143,53245717,18428519,192883112,24577039,3,3904,128009,64013,7,116689216,589809479,9342865,227063892,59156951,333773797,33758312,491520524,6,230976,896017,256021,2496023,576036,192037,5,204871063,20057765,47119463,3464168,23302058,1638477,2,2752,12823,7,100792320,52619273,13504656,58597844,56839511,68657895,27933224,73728134,6,192,128013,128020,384023,96040,96041,2,130669970,63464165,28676620,7,17664,64017,24021,24023,56037,16040,48042,5,344880021,196741093,90807015,190657768,78554282,9100301,7,13632,9607,22733,660,7717,3880,1002,4,182761802,8589537,145942952,37494762,86016140,7,30272,448009,16013,32020,288023,192040,240042,7,57170944,218062736,135712853,99709847,73327076,304136485,48607914,73730061,6,192,128013,128020,384023,96040,96041,7,7388032,90024265,124992461,130534997,156054487,66523364,187482858,172032078,7,291456,16013,88020,456023,168037,528040,576042,2,88152935,125525802,86016267,7,30272,448009,16013,32020,288023,192040,240042,6,276435025,225369364,114055639,170469733,270295080,178279530,245761027,6,76608,128013,320020,768022,192036,384037,3,114319569,147183269,76230954,24578064,3,3904,128009,64013,7,233487552,20704969,383881997,296597141,164948823,83733352,273607978,688132619,7,191808,320017,736021,288023,672037,2880040,1920042,4,166475537,117879511,131666725,56772968,491520265,6,182592,1024013,640016,2496023,576036,192037,1,105282469,137626638,7,81984,243213,166416,115223,268837,76840,230442,4,52570961,222982503,278342056,483675242,68813829,7,17472,70417,140821,172822,134437,115239,96042,5,310852361,21945489,159887841,260086184,344122410,172032131,7,10368,368013,344020,72023,168037,720040,480042,5,281787725,126923090,138727510,26182756,21818407,368640081,7,279616,1664009,256021,2304022,384033,1344040,960042,2,25584273,57461719,10244,2,71,105,5,20222928,75847125,252647073,80006308,79789482,0,0,6,6749856869,5485000167,8877319656,512772456,8148842858,2861742634,4,71750530,106676803,10219136,753822212,5,374252901,680642023,2840597992,456386922,2300541482,3,351179075,123375360,1401809281,6,1616012650,13752407511,1824691687,1634040168,261777770,59615722,2,465941509,163875715,6,2875250135,4377224679,788515112,263518696,1028332010,559958570,2,1038399429,352524544,7,2751533655,3074942423,5987595751,4557674792,1146837349,4576602602,360933930,3,1000314181,51600578,2357181825,13,420261925,1473823185,396014437,324379733,1366983781,2705622165,3079394666,2960123301,549144869,1231784232,2043205989,1304000874,531880490,4,245964485,112294531,53023104,68869572,10,14711853645,975369105,3652826020,4762412136,3788440938,4030232023,495298922,2294426090,1548225064,1697852074,4,642705861,38285763,6811841,217511750,10,19166396901,6834496679,104179050,13189924311,8568550887,6608700904,1689549159,6709352808,1117997546,1567533608,5,294795269,101047682,55012672,748593921,342859590,8,17388625,4988580965,9905845735,1626600936,329738600,6220138,1679415786,1541659178,4,345750082,8583107,179749632,616483844,15,5265191373,1217110480,16306954725,307663912,1391543402,635090280,8104830378,3536143848,1035110698,4228413797,4703652199,9775065448,2744445290,2623269354,187607592,4,75408834,48140032,465006465,2284934,13,5543600613,8756949591,2239349861,819827815,16225678807,6387254759,1377932776,1556429096,9427183973,2725099879,675830120,1062336999,3039353386,3,365472389,109388737,166341956,7,6858756581,6524986855,1415879013,603179367,891038056,154401256,31939242,3,267408066,356753025,48581572,18,247718349,770781648,237687254,12046488036,5875909093,9531978346,676438887,805114965,4296901733,1472894101,6640452778,1030911402,3895911912,2246006890,48175399,5408323941,1702603112,6306089514,0,12,6751134181,2677015400,371098711,2164536421,2975147114,2032895143,1385216360,603269482,1268992490,827812392,1262967337,679127722,2,211396738,347488321,13,134087141,923152874,21151068759,3276997479,1660892053,5740139434,1614902613,4481013096,1480873448,8319415785,27470181,3347298794,1732999722,4,90194050,198356096,862498689,83546246]
private theorem ok_40 : checkLeafNats false 21658 G_85 L_40 = true := by decide +kernel
private def L_41 : List Nat := [1000000,0,0,127503,8,27288772651246144631900,144147884959850836874384,106448968551478144844935,149351432016387365057650,58451690214970265974447,23180819501001276847259,56519980498212329534525,99377127998655825585414,22,2304001,7,220992,192007,368013,8020,24023,120037,48040,18432018,7,1755072,1536007,64012,3136017,192023,960037,384040,4608036,7,439488,384007,32012,752021,48023,240037,96040,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,768050,7,21312,240007,16012,112017,192023,144024,48037,384026,4,3904,192007,128009,64017,768033,7,21312,240007,112013,16016,192023,144024,48037,3840003,6,76608,128013,320020,768022,192036,384037,377861,7,21511,21965,25040,56662,20965,38824,9258,142,2,71,97,206,1,97,3840038,6,46656,512012,320021,768022,192036,384037,123414,7,30471,5068,13777,3030,3941,8743,12200,6912067,7,114112,128009,448013,576020,384023,960036,576042,2304017,7,7104,960007,304013,232020,696023,24037,240040,1920012,7,97984,768007,896009,64012,128021,384022,192040,128120,4,1856,64007,64009,64023,96010,6,6208,24007,32009,16017,24022,24024,20,2018791461,9879699911,149754316,1323758037,4761321959,620774225,5030208421,1650639972,2193990757,644162853,849081703,602465642,1433130468,4724467173,4579534314,1130973477,614439208,1096436074,266901992,717887978,2,122836096,15094721,46,24577152,3,3904,128009,64021,5,409498382,45853776,314319701,384374039,111448680,24578304,3,3904,128009,64017,4,342031249,283158999,16575652,18477418,24576065,3,3904,128009,64021,7,739665543,467453449,251143952,139118289,131990293,154325143,173263208,24576066,3,3904,128009,64017,7,559586439,353019465,382989261,667713361,278040789,132981783,488924888,24577154,3,3904,128009,64013,7,737589319,468177993,127025036,341857485,42165134,601416215,9564328,147457155,7,220992,192007,368013,8020,24023,120037,48040,4,118199879,30714769,104134565,31812842,147458308,7,220992,192007,368013,8020,24023,120037,48040,6,159436999,45345680,43407765,227853144,50194725,158138282,294912068,7,439488,384007,32012,752021,48023,240037,96040,7,161331904,53762631,134060941,52871316,295456215,91564581,11706408,1179648067,7,1755072,1536007,64012,3136017,192023,960037,384040,7,52172871,319504397,574057168,936143185,328758999,801726360,256280104,1179650309,7,1755072,1536007,64012,3136017,192023,960037,384040,5,455590023,25181193,256371214,14334741,38141992,737280070,7,905024,256009,1024017,1088020,3072023,192036,1152039,4,204155399,111121037,124026446,2103018,129024135,6,25536,32012,128021,720023,48039,192040,7,166080256,12837009,171376020,20307031,62468964,158626277,23269098,49152260,7,21312,240007,112013,16016,192023,144024,48037,6,352198023,141289289,31307853,336682642,134501527,2432104,294912133,7,61632,1920007,160012,304021,1392023,48037,480040,7,354810380,311347472,229671252,286582678,101304101,12857256,38966890,491520263,6,242496,256012,640017,2496023,576036,192037,7,452928397,522108241,552924693,280074518,111017636,103498341,173426728,49152261,7,21312,240007,16012,112017,192023,144024,48037,7,773697037,725763665,656327061,72615190,228601189,2607079,37031656,24576264,3,3904,128009,64013,7,113071367,218696201,342076045,219737617,33283285,369068119,113737432,737280073,7,934976,256009,896016,832021,3072023,192036,1152039,2,91249671,33978213,24576266,3,3904,128009,64017,2,813873298,217389541,129024523,6,25536,32012,128021,720023,48039,192040,5,449892759,207188581,108281447,24485096,27063338,24578060,3,3904,128009,64017,7,188601536,627170759,312955533,283143381,726498519,188348324,229245160,24577035,3,3904,128009,64021,7,235995008,433033799,159756877,391376849,502964759,148809560,103189285,491521037,6,182592,1024013,640016,2496023,576036,192037,3,1404039,333383882,3236629,147458062,7,7104,960007,304013,232020,696023,24037,240040,3,101972039,33804181,1381079,24577039,3,3904,128009,64013,7,53932429,979221012,1040985557,110327447,196070373,16499048,34080938,491520524,6,242496,256012,640017,2496023,576036,192037,4,453430871,155984165,81382567,13641002,1638477,2,2752,12823,7,268804039,541452432,597492753,34307860,362745111,373002200,184628330,172032134,6,7872,352013,256020,960023,192040,96042,5,32438285,315073618,24524580,27898661,6347818,49156620,7,21312,240007,16012,112017,192023,144024,48037,5,275605141,140701079,104075621,101346024,20974634,147463181,7,220992,192007,368013,8020,24023,120037,48040,4,359374855,65159369,190211786,174054231,8192140,4,1856,64007,64009,64023,7,46740096,607895751,103548880,26005973,445064599,360088024,3301541,172034061,6,7872,352013,256020,960023,192040,96042,5,100588679,214741385,174008394,3928471,30351144,1638478,3,2752,12807,12823,2,179413255,34365900,8192267,4,1856,64007,64009,64023,7,20745728,551864455,265510737,135819476,451743831,75133605,97092904,245761027,6,76608,128013,320020,768022,192036,384037,3,2563348,57545893,21041706,24578064,3,3904,128009,64013,7,711711500,931291792,810561300,192257687,19912228,169119525,244266,294916619,7,61632,1920007,160012,304021,1392023,48037,480040,4,178071441,241277527,73375781,14608170,491520265,6,182592,1024013,640016,2496023,576036,192037,2,74652046,221924,49153038,7,21312,240007,112013,16016,192023,144024,48037,3,126967815,114373770,3235221,245761029,6,46656,512012,320021,768022,192036,384037,3,427734343,84204945,153301985,24577041,4,3904,192007,128009,64021,3,16146961,31481367,58306021,147456131,7,7104,960007,304013,232020,696023,24037,240040,5,202788999,17456333,35640721,69361877,8938136,10258,1,97,1,49687140,491520083,6,242496,256012,640017,2496023,576036,192037,2,46450257,35893989,245760276,6,76608,128013,320020,768022,192036,384037,1,36350669,129024085,6,25536,32012,128021,720023,48039,192040,1,52707754,0,0,6,914874981,3588141674,4104619109,1553777770,1536263652,178148839,5,157240642,86391424,204915651,62462145,476275844,2,4714955370,6926546277,4,387828928,87588421,266873862,136664068,1,30843164119,6,518824194,17015683,4139847,122938689,83070853,111622,6,9199482327,222828010,1025545770,849295656,110217514,56199530,3,477503810,154175552,59032259,5,4498092522,5999470039,3275978212,969541930,295057765,4,162805122,2238720,23210051,101926401,18,2517229605,646750250,137707989,3733484007,6864478826,1106436906,4363756389,740263013,3834811541,5995881770,1141294436,2040587685,1437328874,5252884010,29133157,4084320616,45984231,1145924074,4,244243010,60344775,193030917,98066886,14,20739310025,8659300810,3730715093,573833688,9066484193,16801882697,27855757906,4397204321,2197181290,22138905490,6481564580,2264610263,27183400,1700522666,5,517601986,11766787,84489799,217964870,209395460,14,11078291925,4722287077,3993674666,912205141,448357733,96621928,16403297751,1337038311,5153719786,356878634,1258805605,2688551272,1702275434,18430634,6,253026178,256138624,19352257,65936517,46043014,363134532,5,6967980517,1706570833,4148245994,690472,709990698,4,98104578,281155840,115211717,365746052,13,49287632,947286485,2935779812,6906143205,6033371626,47231658,2062037802,1588397413,1775179111,1871885797,1569764842,3206625637,3562232168,5,154265666,159931328,82258503,11597057,921222,12,1126822378,983208554,1806636113,2068612183,7042360421,288179306,4021150890,3180611031,2280486372,1040205287,2258573610,5880146277,3,478938114,68185217,479483588,4,7964922341,3732522474,556927272,28166442,4,210703170,188543040,134785669,418043396,14,4976337361,5951853028,14815375845,174019047,10570596842,48726887,3559887973,737420394,1799734442,8727905765,898427173,301127976,2269317418,2389743973,3,84897923,17606529,22256517,9,159891921,5305991653,4867486186,4029879397,1499342117,448481576,371988778,3627678053,710203754,2,316420096,24872131,9,6189101525,2738737624,7741342181,2968486473,1329808426,2832221544,1655580138,1389324645,1908672874,5,343297792,18430595,86383489,7904581,232325252]
private theorem ok_41 : checkLeafNats false 21658 G_86 L_41 = true := by decide +kernel
private def L_42 : List Nat := [1000000,0,0,266648,6,5232479097368740447346,73384672336780944524422,49028086537794575156500,122687833619964411036779,54189301589238833249842,120022740316036489960562,19,37632001,7,3558336,5696013,320016,576022,3072037,384038,960041,501778,7,46912,7692,79377,7702,40997,5158,12841,150564,7,14016,1036,26389,2326,12325,1574,3881,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1075244,7,15168,38407,25616,198421,134422,76840,96041,2150409,7,32064,76807,320013,89616,268822,153640,192041,10240050,7,408384,960012,448017,1344023,1856037,896040,768041,3584026,7,66752,128007,64012,448017,448022,256040,320041,30720033,7,1085376,2240013,3776016,4032023,5568037,2688040,2304041,32256003,7,752448,1664013,2624020,5184022,4032037,1536039,1920040,133,1,95,2005262,7,350983,7948,56917,447574,362919,253096,225641,206,1,97,6451238,7,116544,742412,550421,1036822,806437,307239,384040,2302998,7,588,119249,598,456165,422,396455,416297,9984120,7,277184,1408009,256016,192021,3648023,768040,960041,1152067,7,11904,107213,54420,273629,72037,206439,182440,21,10521547207,1016893901,668578254,2746266088,554271593,255656873,1390490711,27206759,2120737896,654144791,1240982886,4498974121,3482777061,1031677414,995284455,1201486181,1911093607,381249896,551594472,2575780329,115653161,2,46969344,10430337,44,24577152,3,3904,128009,64021,5,95950990,266714768,232577749,233434711,17381161,24578304,3,3904,128009,64017,3,230321681,313556436,26733737,24576065,3,3904,128009,64021,6,683488078,176534037,217092887,72214438,144809959,313933481,24576066,3,3904,128009,64017,7,87033613,813901776,1007603857,240333079,69257573,23962279,177483560,24577154,3,3904,128009,64013,6,159196173,56522640,446550615,53053733,7289318,77417641,2408449155,7,3558336,5696013,320016,576022,3072037,384038,960041,2,127122637,43217190,2408450308,7,3558336,5696013,320016,576022,3072037,384038,960041,7,10528768,2961229,75671760,301695574,174364327,35744424,71698537,9633860,7,14016,1036,26389,2326,12325,1574,3881,7,102303872,141643597,77215824,564155415,215571493,68714984,206501801,32112707,7,46912,7692,79377,7702,40997,5158,12841,7,952481484,1071541773,25154645,391488599,295252453,137914600,171654441,32114949,7,46912,7692,79377,7702,40997,5158,12841,6,8825735,95014222,75247445,260793959,228421608,261425961,258048070,6,321216,320017,416020,1152023,480039,96040,4,91339405,1715664,9891813,21022374,25600135,6,1792,16012,32021,152023,32038,8039,7,115958080,18920140,79451796,3517079,290919201,86063080,85652073,1966080260,7,1085376,2240013,3776016,4032023,5568037,2688040,2304041,7,289850637,152762193,127544533,110109463,94130597,10567078,27939239,2408448133,7,270528,1280012,4736021,6528023,5952037,1920038,4800041,6,836454540,1005667981,30028757,103894486,336076901,108646630,458752263,7,262592,64012,576017,2752023,448037,512039,640040,7,105293760,68367692,5559312,20450455,188534561,199959525,39855078,655360261,7,408384,960012,448017,1344023,1856037,896040,768041,7,703392076,1003007949,27249237,51520673,516072293,128593510,1493545,24576264,3,3904,128009,64013,7,6977417,141204620,229926093,29098005,479781591,23762728,109165417,10321993,6,13248,14096,10261,46103,19239,3880,1,86873829,24576266,3,3904,128009,64017,3,136920583,362726,19951271,25600523,6,1792,16012,32021,152023,32038,8039,4,371435351,94631461,96958822,12325287,24578060,3,3904,128009,64017,7,620095052,944076685,725472469,781664343,546075745,52991464,217639081,24577035,3,3904,128009,64021,7,537158092,2034812308,1497057237,580696151,224108005,136887720,116351849,1376257037,7,528192,3392013,1856016,8256023,1344037,1536039,1920040,5,10814919,4717392,7718869,87254501,49790184,3489794062,7,333504,4352013,128016,13056029,9024037,384038,7488041,5,114664007,118572428,137350421,50400741,62023337,24577039,3,3904,128009,64013,7,1252438092,1544117069,2850640,233967639,193077605,236199144,234763817,458752524,7,262592,64012,576017,2752023,448037,512039,640040,5,19679633,451534359,117135205,47567143,42371241,1638477,2,2752,12823,7,27523465,37457164,649641172,578375637,115627351,43775079,32194472,8326,1,93,1,12851750,655364620,7,408384,960012,448017,1344023,1856037,896040,768041,5,234632469,13523607,196802149,136325735,99427433,2408455181,7,3558336,5696013,320016,576022,3072037,384038,960041,6,11411532,139347477,111900247,11679333,43655719,60576169,638976140,7,277184,1408009,256016,192021,3648023,768040,960041,7,808761484,749984269,81678677,77278614,307357413,83470184,35417193,10253,1,93,5,40663185,41941396,67824741,4596134,33722983,638976267,7,277184,1408009,256016,192021,3648023,768040,960041,6,14721036,260629969,359713687,327904165,32194727,121982377,2064385027,7,752448,1664013,2624020,5184022,4032037,1536039,1920040,3,29335525,70767526,7188711,24578064,3,3904,128009,64013,7,165582336,520266829,222947797,362978007,122707877,146872872,206341865,2408452619,7,270528,1280012,4736021,6528023,5952037,1920038,4800041,3,168683857,100505687,132513381,1376256528,7,528192,3392013,1856016,8256023,1344037,1536039,1920040,2,54297934,15643984,1376256265,7,528192,3392013,1856016,8256023,1344037,1536039,1920040,2,61514509,38239270,1966081038,7,1085376,2240013,3776016,4032023,5568037,2688040,2304041,5,114947207,305290764,17124949,47413288,71143337,412877829,7,116544,742412,550421,1036822,806437,307239,384040,3,146074343,141671912,192156841,2064384273,7,752448,1664013,2624020,5184022,4032037,1536039,1920040,1,54816616,68813842,7,15168,38407,25616,198421,134422,76840,96041,2,66150289,17051241,3489792131,7,333504,4352013,128016,13056029,9024037,384038,7488041,6,55757261,3994772,1482069,146109526,83524645,81556775,9634949,7,14016,1036,26389,2326,12325,1574,3881,3,181797255,6111573,92153255,0,0,9,8492233829,1901417574,230970855,8224442725,999233896,6927829353,1192778152,2845542825,64125415,2,496550208,86570434,4,3286271463,1478850024,1118927336,1055636008,4,97437443,433772288,163777986,640272772,6,3333292517,15695242711,6802392551,689677800,164698473,411417063,3,499623235,99937285,411831364,7,2526286439,6491022807,6438073831,2708563432,969673128,546879977,654158377,4,396615171,197912261,312807873,250694340,8,6448448983,16933406183,14403900904,8140150249,3616106857,251623848,100932072,948713961,3,9676672,971295617,793020612,18,3109937637,3442217449,2635551845,1033131111,1451463785,551220501,1194390821,629749030,223864105,1256453480,16827863,6165009895,3781507429,389146984,927299945,791751080,193542631,95504937,2,286843395,83128644,14,1294512597,2380579304,637104936,1794818919,4079506341,266834855,800777321,878503269,545228265,3899124072,1989122409,1445710376,3519535657,1837423209,2,709672067,450812996,12,19792044517,3678900710,2608620135,2726503781,1436144998,6050403799,8537269735,1531282921,1556318565,3688360294,1447340521,968301096,5,201670403,34000064,201946306,139846789,252594884,8,569766993,4116157541,110089319,8001967271,9068832231,1568904680,100792681,17308073,4,199855555,172669184,520719490,478128132,15,3840426469,2911986150,1139229544,15320151,292947049,436327720,6879745381,10157458903,5551224295,9088837989,3492845926,3265415527,4932856169,617384425,1359125032,2,110301568,70774018,11,2881171941,5235045477,1077093479,1403135081,17145538007,11277780455,646845928,7767206245,888805737,2302769576,1517337001,3,456320131,321939458,123426309,2,6413989351,3584763368,3,165274560,620203970,457637508,18,2203410900,14658646501,954995176,972690279,546665573,2253792358,165082407,19531095,7052166615,227919334,9026848231,5771815269,458324326,3441658215,1404557736,1732286889,119675368,261958121,1,295628613,12,6263292393,929932369,597197925,702276713,4818724327,5631309288,2365970789,1763481961,2512255464,893962729,2946398760,2950638121,2,67473664,271600644,14,5345087952,520847959,678216551,4685370277,3274568615,1686361429,281159014,2304263529,11381642727,756766185,218786152,263690665,682191336,353864297,3,36704192,135346885,579847364]
private theorem ok_42 : checkLeafNats false 21658 G_87 L_42 = true := by decide +kernel
private def L_43 : List Nat := [1000000,0,0,52366,4,62416990024826121802922,115615223983761629693058,102061582381086784144451,3641086676135940408468,19,10752001,7,1028544,768007,1600013,64020,576037,192038,192042,5376018,7,502848,384007,64012,928017,288037,96038,96042,3584036,7,336192,256007,64012,576021,192037,64038,64042,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384073,3,3904,128009,64013,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,1504050,7,58944,96007,112012,224017,176037,80040,336042,384026,4,3904,192007,128009,64017,18048033,7,852672,1152007,1984013,320021,2112037,960040,4032042,15360003,7,401088,128013,1472020,3264022,1344037,384040,768041,133,1,95,142,2,71,97,206,1,97,6451238,7,116544,742412,550421,1036822,806437,307239,384040,150,1,94,48120,4,1088,16009,8017,24042,4224067,6,105152,448009,128013,576020,192039,576041,22,1701478437,49283113,5309055447,4926177767,2901697002,3307442981,61960998,6205059945,8201360489,1161033573,782366821,1617185128,1115310441,1340316010,632154537,3946449322,2214713831,2754865641,7336298986,556767784,13202246250,8134552234,1,143597888,41,24577152,3,3904,128009,64021,3,29044262,307052647,1116866154,24578304,3,3904,128009,64017,3,30591241,228364817,60680082,24576065,3,3904,128009,64021,7,17655047,198746569,156790540,256568405,366902358,98148518,516991530,24576066,3,3904,128009,64017,7,102589440,64608903,47813005,452693841,152890789,140243176,249395050,24577154,3,3904,128009,64013,5,63025353,39165645,8575462,4393705,516948970,688130307,7,1028544,768007,1600013,64020,576037,192038,192042,6,68429961,56747661,69782414,31072033,70453608,143671337,229376067,7,336192,256007,64012,576021,192037,64038,64042,7,173940096,50136329,2563213,115517140,37878182,97965609,589531050,344064068,7,502848,384007,64012,928017,288037,96038,96042,7,157914368,3915597,180184081,135245413,35055080,40760937,546081130,344066309,7,502848,384007,64012,928017,288037,96038,96042,6,664763655,325839886,48516117,326661665,65360678,59100135,540672070,7,679488,384009,896017,704020,2112023,768039,192041,6,241369543,79783757,21179237,179343910,122597481,4116458,25600135,6,1792,16012,32021,152023,32038,8039,7,150983808,98389132,242932500,60781217,110671654,188585833,160741354,1155072259,7,852672,1152007,1984013,320021,2112037,960040,4032042,5,431891975,149374417,1453204,10495397,146614886,688128133,7,77376,1536007,1600012,352017,480037,1056038,3744042,7,29183296,161648969,78309329,65462228,30488678,147035305,325915178,1966080263,7,1176768,1600012,3136017,9408023,192037,1152040,2304041,7,131804352,173311244,23943637,152037014,57779361,173422053,27643816,96256261,7,58944,96007,112012,224017,176037,80040,336042,7,76126976,58578193,58034580,413864413,285901349,100942377,93658346,24576264,3,3904,128009,64013,7,95888896,93903177,71199825,456424221,52741928,79452905,133922794,278528073,7,350528,384009,704021,576023,512029,256039,192041,3,335563271,101037862,39422377,24576266,3,3904,128009,64017,4,640249042,285272535,168410664,82102313,25600523,6,1792,16012,32021,152023,32038,8039,5,24744529,369446807,141220774,4133031,165971561,24578060,3,3904,128009,64017,6,446820873,1882178124,1713165325,156048486,230424297,856275562,24577035,3,3904,128009,64021,7,61670601,1883693836,2249741453,699701585,5440296,139404329,821065386,67585037,7,45376,48009,128013,208023,16040,112041,160042,6,352937223,124181009,120769879,120639198,2601189,33122342,172034062,7,14016,384007,40017,496020,120037,264038,936042,3,968452423,289684199,69423402,24577039,3,3904,128009,64013,7,122728576,256558029,74330005,143205669,22230824,14591145,149369898,1966080524,7,1176768,1600012,3136017,9408023,192037,1152040,2304041,4,78707537,33643863,120119653,13739241,1638477,2,2752,12823,7,105062784,188077129,49949452,47529621,14007016,73645673,209148778,8326,1,93,5,19915793,126880852,15112663,44706597,118559272,96260620,7,58944,96007,112012,224017,176037,80040,336042,3,156503909,491476775,1276171626,688135181,7,1028544,768007,1600013,64020,576037,192038,192042,1,476351946,3072140,4,1088,16009,8017,24042,7,67559488,106206087,92784525,191340693,86499365,31228136,350367466,10253,1,93,6,61840775,339077129,148534225,216235346,105984678,544080426,3072267,4,1088,16009,8017,24042,6,470674823,568286161,96382740,175706533,113693990,510541738,983041028,7,401088,128013,1472020,3264022,1344037,384040,768041,3,319235538,36510056,50896361,24578064,3,3904,128009,64013,7,270314688,29937545,288132685,237288469,135071912,35034601,465943274,688132619,7,77376,1536007,1600012,352017,480037,1056038,3744042,4,198213969,64818775,133059301,15856169,67584265,7,45376,48009,128013,208023,16040,112041,160042,2,34255077,85649129,412877829,7,116544,742412,550421,1036822,806437,307239,384040,2,318698569,60479889,983040273,7,401088,128013,1472020,3264022,1344037,384040,768041,2,21502632,43881,24577042,4,3904,192007,128009,64021,1,40825766,172032132,7,14016,384007,40017,496020,120037,264038,936042,4,293895239,137253709,35509862,24852329,229377157,7,336192,256007,64012,576021,192037,64038,64042,2,705592711,30850790,0,0,8,7843787433,5631534182,3396809833,781392295,15439415786,1298041385,5109140010,51911522986,3,8317569,26209858,365709312,8,37028456,1245287526,1449757030,2214177256,2315405801,841144937,9244711530,7816116906,2,158012737,428838912,8,964981862,6074222055,750704105,19225322986,967367081,269941225,936880618,9396021930,2,238716353,107881795,7,4610384361,3684304359,548166057,3525360042,5830965738,328796778,32714054314,3,9791809,35993986,503234048,10,13361930839,11087929962,1339245865,5927069159,1046672872,755771815,1878661544,752515497,517229161,10917898922,1,327369410,23,126517285,440348710,382472233,24044126669,632390100,7825936869,10017071594,9315017509,6698566505,2745767013,750322790,1767158890,3585021222,4493411625,2517390634,368675173,889952614,3225258346,766343592,5573188010,4714138089,1817176617,17122204266,1,152272003,14,3374146026,4821471825,6426268244,1025901160,3138851433,1819091817,12775793576,10196517801,21973927018,3119015207,1530075559,1031346601,2680019561,18153343658,1,355236547,13,5144916457,25344504298,863855398,1812186473,6943712727,5147994022,2983225702,677071207,10086455722,640125417,455150058,8787577450,2468338346,3,248669953,8054850,298901184,12,4656763365,20435186249,1674748521,46640382570,1819161681,5524210782,760108133,1983886822,5968205287,1171352104,2592557674,13116418730,1,93847681,15,8029331925,14838718949,305963494,1479287273,15554241002,5335823466,4094708071,5496162666,1286728102,4940159402,272234984,749689321,2357447146,679328361,11972631146,3,102943873,8742656,36688067,14,7457640934,961376874,19279049367,5059609701,376673382,8965514711,5732943335,507205541,9523997029,1746852264,815536616,1383565802,122157610,707799657,2,183842817,158480707,8,5750506090,1129010662,47294825,2901019047,541206953,202512873,341387816,854162025,3,36188993,33661314,215877507,19,2220270028,9619857873,32607330774,10763481573,8790258150,2872742375,4936766054,2334864169,1649705770,7399232614,2135508071,3794318441,2023887978,10129131433,26786056106,4057012326,6363384165,1085966760,6915901930,2,52852929,10626690,10,393081321,2740421098,1463899241,312477160,1413990757,454572390,896555430,25524649,1428941290,331618922,2,27966850,371212672,14,11004223975,17028829673,25881285098,32261730903,528061287,632828777,8574317482,60987750,2999638439,2035296681,9080248746,19491052010,3168086633,25944787626,1,73343426]
private theorem ok_43 : checkLeafNats false 21658 G_89 L_43 = true := by decide +kernel
private def L_44 : List Nat := [1000000,0,16966,95014,4,119655856054068668580953,31801344946453846508598,70933675304282841719893,118697002167323783644241,22,928001,6,88512,80007,144013,16023,48037,16038,2784018,7,260544,240007,32012,464017,48023,144037,48038,2784036,7,260544,240007,32012,464021,48023,144037,48038,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,6144050,7,240192,1536007,448012,448017,1344023,576037,384040,384026,4,3904,192007,128009,64017,2048033,7,73408,512007,192013,192016,448023,192037,128040,18048003,7,641472,1152007,1664013,320016,2112037,960040,4992042,67589,7,19015,1485,7118,3792,8102,3689,5226,142,2,71,97,206,1,97,21312038,7,570432,5184007,1280012,1664021,2016037,2496039,1824040,150,1,94,128120,4,1856,64007,64009,64023,4224067,6,105152,448009,128013,576020,192039,576041,768012,6,39232,448007,320009,64021,128033,64038,145,2,71,93,8192006,7,691008,2816007,128012,160037,1440039,224040,608042,21,64352293,2036490700,899678677,7620694503,131248934,3759891306,312603690,622781541,524833897,724591909,4854937061,1562086,4635219433,8909415914,4582201257,479709541,1658693992,2116000167,172026281,780450281,8498018858,2,4148224,172967553,47,24577152,3,3904,128009,64021,5,93555719,263876873,121552334,419276629,170311398,24578304,3,3904,128009,64017,4,241825289,373139153,392164562,289877463,24576065,3,3904,128009,64021,6,592234695,535182857,143126414,182505557,352077143,168591334,24576066,3,3904,128009,64017,7,114992839,159902349,676441424,998109329,127083109,138325672,23908714,24577154,3,3904,128009,64013,6,828962567,633101257,66827085,118427346,1085695383,13674214,59393155,6,88512,80007,144013,16023,48037,16038,1,86252198,59394308,6,88512,80007,144013,16023,48037,16038,6,301464007,54902030,49053030,98599975,69315817,40699882,178176068,7,260544,240007,32012,464021,48023,144037,48038,7,614952583,296099785,119043533,874399504,766610257,591509463,21300838,178176067,7,260544,240007,32012,464017,48023,144037,48038,7,145031296,533247239,18610125,41160533,629142615,51951141,90718056,178178309,7,260544,240007,32012,464017,48023,144037,48038,5,468502663,362552201,494523914,68004117,36727526,540672070,7,679488,384009,896017,704020,2112023,768039,192041,6,298103687,141217421,11688037,78496806,148841129,16691242,25600135,6,1792,16012,32021,152023,32038,8039,7,186826752,50771271,153716497,4834197,52379109,69334310,20007722,131072260,7,73408,512007,192013,192016,448023,192037,128040,7,472934407,193157385,48858508,69188240,506449490,7259046,134070698,712704133,7,49344,4800007,640012,928021,3744023,96037,960038,7,151750599,179416332,556977808,239010452,123505701,55568424,461139946,1966080263,7,1176768,1600012,3136017,9408023,192037,1152040,2304041,7,15668935,170187404,825432784,795830481,172851877,107752614,101070442,393216261,7,240192,1536007,448012,448017,1344023,576037,384040,7,268305735,238834509,491104848,339601041,375056997,5490984,633167082,24576264,3,3904,128009,64013,7,84444487,176037833,88007756,101979728,889685586,467335703,44483368,108134473,7,141888,76809,102416,140821,422423,153639,38441,2,151605349,2577321,24576266,3,3904,128009,64017,1,20500584,25600523,6,1792,16012,32021,152023,32038,8039,4,113306342,30218919,100209961,147914410,24578060,3,3904,128009,64017,7,4326983,223439497,1203177421,852755345,1498353493,367746775,68785446,24577035,3,3904,128009,64021,7,246758528,495672647,56709833,151745100,227340628,994698647,203968488,1966081037,7,1116864,3520013,1984016,9408023,192037,1152040,2304041,5,30525191,15458769,227465559,8793829,97796712,10254,2,71,93,4,299088775,88725461,44985751,19379238,24577039,3,3904,128009,64013,7,140059904,1113214983,343024528,90386068,122152422,166347241,229026666,1966080524,7,1176768,1600012,3136017,9408023,192037,1152040,2304041,3,126410519,33330405,38945002,1638477,2,2752,12823,7,62564295,91311820,742252560,686727953,6631781,3567400,49503210,8326,1,93,2,85148178,119114474,393220620,7,240192,1536007,448012,448017,1344023,576037,384040,6,276493397,380218903,73333477,107325414,65944935,128266985,59399181,6,88512,80007,144013,16023,48037,16038,2,395803850,30208213,8192140,4,1856,64007,64009,64023,7,474795975,387946252,437867600,126336788,339281559,48100901,148779368,10253,1,93,5,321899975,480039561,50393034,332859543,75990438,8192267,4,1856,64007,64009,64023,6,441620999,284393041,101161748,667626135,204383205,79814310,1155073027,7,641472,1152007,1664013,320016,2112037,960040,4992042,6,317224199,77700169,138695757,30882962,50731686,142958122,24578064,3,3904,128009,64013,7,499342535,939349580,1291625613,173635024,138982,50766889,18092522,712708619,7,49344,4800007,640012,928021,3744023,96037,960038,3,1102520023,97871141,582843306,1966080528,7,1116864,3520013,1984016,9408023,192037,1152040,2304041,3,59351246,56620006,44419113,1966080265,7,1116864,3520013,1984016,9408023,192037,1152040,2304041,4,14359063,136460837,97591078,12986665,131073038,7,73408,512007,192013,192016,448023,192037,128040,2,69806988,31487893,1363969029,7,570432,5184007,1280012,1664021,2016037,2496039,1824040,3,237316297,33865126,9699626,1155072273,7,641472,1152007,1664013,320016,2112037,960040,4992042,3,302022729,43908328,95386090,24577042,4,3904,192007,128009,64021,5,183682567,172284894,60448165,1942630,36027562,8323,2,71,93,5,127531092,35240279,28448093,56278821,25293865,1966080083,7,1176768,1600012,3136017,9408023,192037,1152040,2304041,2,169066007,65525290,10260,1,97,1,105105512,178177157,7,260544,240007,32012,464021,48023,144037,48038,2,248424199,51971281,8192085,4,1856,64007,64009,64023,1,132609287,0,0,9,19512476133,5486236329,188671078,5071643946,1599419878,2797704681,4797741418,1717017002,15365212842,3,19261954,134687937,249668035,5,9420568023,3540448742,1782949354,594119078,374233641,2,198792128,557607681,5,7046062565,3392988010,40615900631,1346250217,277399974,1,215614976,6,1078630,8298255831,4271580649,1147509161,2457254442,16749525674,3,50431170,232143169,474148483,9,1899168230,291688937,3124920810,4258611817,1378116265,662160871,1753470441,2496587242,158271846,2,336283842,666305091,20,696697293,3025474004,2631016919,20741181925,10784477670,2828726885,4488680038,11203580581,3561501542,4652643241,6564475942,1489020005,9017771110,2489570666,43802195415,18731197918,3099788774,316262824,1440709098,2099874410,2,2069953,79180547,13,1685537237,34500354642,31954051671,9720935016,8020599402,2855555946,23071097770,3593577832,4439168486,1641089446,2574563753,4947196330,2762037866,2,159553920,60157699,11,3091833301,25735959017,5296874153,2166703462,466834793,22168049111,701928935,2810807785,3917002218,4404619622,808479143,2,115531072,332391425,14,10386199006,5241082341,17164390890,279336037,3661702629,6955099622,2194408937,50214741482,12106278821,72305002,576203174,161417768,378378793,34238892714,2,196855424,131951809,17,1342550480,6481023445,6246744550,26771063273,35346649578,1405481769,7321236330,1098937701,93742439,503018857,10113549797,1110250982,2042136486,1186208102,135072166,2615675369,3227892394,1,193302273,13,5819187685,604160486,217728102,1189196905,22970021335,3667592677,6459880937,21926467050,5216946533,15514765674,2092079528,1743309418,15101893290,2,166922368,50832195,4,1581336038,6496183785,12252231146,1457174438,1,155341696,19,9134363093,14373446117,3401568743,4608152358,7405687593,2186515303,2662216615,982819941,2207241318,717870185,1022100773,11090769385,1810315621,5097261416,13734009194,405797288,4582566314,3820931560,2208586346,0,8,1995117029,1592365542,10611061226,459228458,14785844695,8098113000,3033175529,3455398,2,101555394,194946433,11,2956083669,1487184361,14289719895,1569580373,1217160550,1480305001,262121894,97864103,6914701866,1021418090,10374175402,3,20870914,173087937,88762563]
private theorem ok_44 : checkLeafNats false 21658 G_90 L_44 = true := by decide +kernel
private def L_45 : List Nat := [1000000,0,0,164965,9,51974817900282833654864,65442419106023232666745,149367581473420799593556,140512794523343626816653,72997603548830747379180,75462908635312865449222,118698293993371949122727,87124244913142909420770,45100575711138494246300,22,1920001,7,185088,248013,8016,72022,120037,48038,48039,16256018,7,1521984,960007,320012,2688017,896037,320038,128039,24384036,7,2281536,1440007,448012,4096021,1344037,480038,192039,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,6400006,6,326464,1088012,1952022,608036,96037,640038,1200044,7,832,200009,112012,224021,336022,24038,144039,9600009,7,155072,1600009,512013,192016,2688022,192038,1152039,19200050,7,758976,2816012,1280017,576023,576036,2112037,1920039,10112033,7,483392,32013,1056016,288036,1216037,1088039,192040,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,142,2,71,97,206,1,97,3840038,6,46656,512012,320021,768022,192036,384037,150,1,94,9600026,7,15296,1600009,1088012,1408017,2688022,192038,1152039,1152120,6,28096,128009,192012,64021,192039,192040,70656067,7,549696,3712013,5440020,1152033,12096036,5760038,2688040,1696081,7,18112,72020,152023,152037,160038,112039,304040,960012,7,35008,320009,128012,96021,384022,96038,96039,23,3043250213,7906783702,4756374181,3695477526,4095554337,1121411877,180151125,1283724135,3837604774,859284561,1854538853,6378308950,653628774,104248743,1895196133,3289397153,4862965863,1647343909,394713382,470759720,2299730279,148822439,213248552,1,103022464,45,24577152,3,3904,128009,64021,6,355030286,14713232,375321941,141403814,116100967,84324584,24578304,3,3904,128009,64017,1,166727208,24576065,3,3904,128009,64021,4,811532490,308719317,198732454,198253671,24576066,3,3904,128009,64017,7,117552256,256177799,336511121,123965334,194361060,37580773,211721639,24577154,3,3904,128009,64013,6,311909453,51972560,53636773,28574438,240278567,149721256,122881155,7,185088,248013,8016,72022,120037,48038,48039,4,99088,50266405,44635558,36815911,122882308,7,185088,248013,8016,72022,120037,48038,48039,6,319402887,193003669,98693662,92615905,11443109,33766438,1560576068,7,2281536,1440007,448012,4096021,1344037,480038,192039,7,160596608,126591053,16105044,25392087,80426847,25492452,212052581,1040384067,7,1521984,960007,320012,2688017,896037,320038,128039,7,182431232,112353229,9686804,11542038,278845669,1309734,13753383,1040386309,7,1521984,960007,320012,2688017,896037,320038,128039,5,308707271,75613966,22368277,107376097,107129895,73728070,6,28096,128009,192012,64021,192039,192040,2,19651143,41787879,339148871,7,403008,396812,742417,230436,307237,192038,844840,3,105028173,91072097,29550118,90931336,7,1728,83212,121621,499223,19236,134438,19240,7,148692608,55696333,64151889,41561951,107512228,77040933,116860646,647168260,7,483392,32013,1056016,288036,1216037,1088039,192040,6,151387021,43265940,84742501,25308582,85925799,180185512,98304133,7,6336,256012,160021,96023,96037,192038,192039,7,77559424,148169036,147534033,21394198,500889247,47020324,20534309,491520264,6,242496,256012,640017,2496023,576036,192037,7,119016256,40637841,102342613,19730967,5033508,49875429,19598054,1228800261,7,758976,2816012,1280017,576023,576036,2112037,1920039,7,106990720,76468821,52811614,304102943,114557988,264317285,131179878,24576265,3,3904,128009,64013,7,15239872,200317517,106385681,648447767,18128100,65481125,4002214,24576266,3,3904,128009,64017,3,337387985,93615508,125898789,90931723,7,1728,83212,121621,499223,19236,134438,19240,5,262520663,199099614,151041637,14890726,117712168,24578060,3,3904,128009,64017,7,217324928,304379145,136550412,159583445,726560407,136194342,134295591,24577035,3,3904,128009,64021,7,311078720,179575052,162911889,402063639,95091684,170148133,179791911,4358145037,7,2154944,8064016,5952023,4288036,7232037,4096039,10240040,6,41314001,110885975,4194084,26955493,20956135,20122088,32770062,6,10432,32020,32023,32037,64038,64039,3,26114503,20340501,18642471,24577039,3,3904,128009,64013,7,194141824,314783756,74188437,332291158,24603940,30664805,74181991,491520524,6,242496,256012,640017,2496023,576036,192037,4,27229580,64335447,54904420,91671781,1638477,2,2752,12823,7,96653952,11998166,31543646,76829919,139289761,143114725,28882534,108544135,7,18112,72020,152023,152037,160038,112039,304040,4,57513166,119085285,8670374,55312424,1228804620,7,758976,2816012,1280017,576023,576036,2112037,1920039,4,291369621,20111063,168980389,110687270,122887181,7,185088,248013,8016,72022,120037,48038,48039,5,608071242,61821781,66749025,7087908,112961575,73728140,6,28096,128009,192012,64021,192039,192040,7,84667328,36908876,168247381,261957207,44200932,174527013,5301415,108546061,7,18112,72020,152023,152037,160038,112039,304040,5,94428437,26753111,60999654,82409319,119811368,2457600078,7,4114368,4864012,928021,7008023,2400037,1728038,5568039,4,22740935,250855306,36012172,4907111,73728267,6,28096,128009,192012,64021,192039,192040,6,422429201,123501399,225920677,90813862,137797095,70994344,245761027,6,76608,128013,320020,768022,192036,384037,5,23547082,67823249,24164510,20835814,34919911,24578064,3,3904,128009,64013,7,243310272,43544908,292261333,56918551,140320741,1665254,44024167,98308619,7,6336,256012,160021,96023,96037,192038,192039,4,164825873,82471575,43591326,167110181,4358144273,7,2154944,8064016,5952023,4288036,7232037,4096039,10240040,3,34140261,37368998,9965160,647169038,7,483392,32013,1056016,288036,1216037,1088039,192040,2,74068807,99700554,245761029,6,46656,512012,320021,768022,192036,384037,5,310562375,100789585,56352214,86180065,8221286,245760274,6,76608,128013,320020,768022,192036,384037,2,50670308,21817127,76801043,7,832,200009,112012,224021,336022,24038,144039,3,78355365,66376230,57725543,131079180,7,163392,144012,112017,544022,736033,112036,352039,2,14394709,28681701,10260,2,71,97,1,64883812,491520085,6,242496,256012,640017,2496023,576036,192037,2,56081425,46497637,0,0,5,3726152805,1845679206,111228837,354437543,263326248,4,160148417,77601666,41407043,225716804,4,1018847912,678799463,637344040,1301535143,4,258320129,342873346,465616901,159817859,5,2247948385,209819942,62724392,2902821221,3793242664,4,418403846,23964224,202499009,13341570,7,7702382056,925845607,526289190,1866406247,958867879,980040168,1250064936,6,45828870,195518210,191593413,65759555,21613319,400433412,10,1256260712,1157641700,7975695848,508049510,393123943,748226854,431442216,2633873767,471812519,875420136,3,272281413,251243656,1461739332,15,1408586533,921273190,6292550568,3180041253,92427304,4555461781,10237392038,3732833633,21525989,2637227934,3398039909,2274089318,1808058727,784382375,1614318120,3,173788993,237353669,374121480,13,13537497569,2354152037,3377357732,5366883237,961664085,61887844,8239297893,694941031,1380624481,305043556,1334560869,426584487,1266416168,2,1216376454,596840904,10,5402543461,874190182,970466664,4995519959,55633382,3822470632,2501023847,4158622054,2271070567,2080123432,5,244903046,116558016,280144577,294629957,204685895,9,980824741,413951057,1823687781,1046295912,4661917797,2063722599,34052390,80943527,4391320104,3,77269441,343931202,76958211,10,8839369189,4205662885,4002968933,2692495271,2237896804,289749093,3982510183,675297638,2477152615,695245223,4,68999680,202866689,317055749,468783560,9,7507129000,1920598821,2703058021,10918577623,2745161832,408279334,7267637605,1201248615,2477590951,7,402014534,55057281,64349378,65067971,10607303,392876296,270032132,5,9727866337,667715048,845133925,243312933,2055645736,3,414423938,134989448,8603844,15,8123851222,2468622815,5800042981,920457702,10367648422,6450742053,396362854,444568935,2009200033,4006676389,281688166,24095014,5582895461,2349074791,2193619367,4,24320513,102158275,12754119,143175812,9,3127739473,2440701029,362653160,3658139557,2577176679,862742885,2214062439,1039727015,3893963304,5,33785536,4670017,41536578,391648389,194995332,12,2041397732,4285207208,880325541,1880429589,3415897439,1379648870,1450423655,4589410401,484174183,2525657511,980359656,6896286248,5,64409474,460873989,55418371,115407047,132037252]
private theorem ok_45 : checkLeafNats false 21658 G_91 L_45 = true := by decide +kernel
private def L_46 : List Nat := [1000000,0,0,243845,2,37024677163781509407759,92931453633490866805921,18,41472001,7,4049088,6208013,64020,2112037,960038,576039,960040,15104018,7,1456576,2592017,704037,320038,192039,480040,160041,23552036,7,2290368,3776021,1056037,480038,288039,832040,352041,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,50432006,7,3754304,1568017,12160033,4224036,5376038,8160040,1248041,7040044,6,111936,1312021,2848033,320038,1376039,544040,9600009,7,155072,1600009,512013,192016,2688022,192038,1152039,41088050,7,2051392,4064017,2112036,2304037,4672039,3552040,4960041,6400033,7,299584,128013,640016,192023,192036,704037,640039,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,16640014,7,87744,192017,576022,9536033,704038,1536039,2688040,206,1,97,40960038,7,1347904,1728021,2432033,4032036,1408038,7424040,2688041,10086422,7,10176,1184017,742433,204836,1177638,1427240,633641,192120,4,6976,64009,32039,32041,22,674541604,1178943525,582652772,3833631844,1782436965,3369985128,156705897,1693697320,672871721,7437350241,11444958565,3184793000,10454750693,7616809063,7775049832,10875066473,2289207588,1594493222,891767141,2283170150,6952724839,2440612265,1,76136896,43,24577152,3,3904,128009,64021,6,45709001,219550869,206321958,299839847,452430632,629404905,24578304,3,3904,128009,64017,5,818739217,520508501,620057885,49012646,325797415,24576065,3,3904,128009,64021,5,202041865,235915541,104873441,4180006,14463337,24576066,3,3904,128009,64017,4,270615505,226075041,405024228,287883432,24577154,3,3904,128009,64013,5,909229902,479586647,378007780,160297445,96629415,2654209155,7,4049088,6208013,64020,2112037,960038,576039,960040,2,518451681,174086953,2654210308,7,4049088,6208013,64020,2112037,960038,576039,960040,7,292449549,523631761,611594453,83368607,209450340,231946341,188205736,1507328068,7,2290368,3776021,1056037,480038,288039,832040,352041,7,87983696,212768913,153781461,91341270,98772581,286900198,238102183,966656067,7,1456576,2592017,704037,320038,192039,480040,160041,7,206552973,317804817,291357909,70249559,171206693,223554214,234973479,966658309,7,1456576,2592017,704037,320038,192039,480040,160041,4,44071058,1120460769,416234343,37415976,12288070,4,6976,64009,32039,32041,2,56095113,50419111,373555271,7,428992,204809,1164820,230433,268836,76838,1152041,2,10534161,9872484,69632136,6,12224,64016,160023,64038,32039,192041,7,101365888,302232585,54706576,25923029,158184086,30608548,19014887,409600260,7,299584,128013,640016,192023,192036,704037,640039,6,647859465,226451789,45234126,367684189,42676580,14236902,904396933,7,344384,832021,172837,1363238,1760039,1420840,2412841,7,23466368,287536209,212943828,118417814,464731621,442128422,259041639,2850816264,7,1536064,3968017,10944023,3648036,960037,1024039,2560041,7,125825088,65965649,13000213,12002390,28248164,7980261,29920294,2629632261,7,2051392,4064017,2112036,2304037,4672039,3552040,4960041,7,478062221,679492049,1050338389,188618134,341601508,633601253,257254054,24576265,3,3904,128009,64013,3,420119241,447097446,467484263,24576266,3,3904,128009,64017,3,18399296,353641865,282600336,69632523,6,12224,64016,160023,64038,32039,192041,5,77008465,197603045,133288934,90855207,270388329,24578060,3,3904,128009,64017,6,170117376,1789423497,802945109,1007415517,99691302,241779687,24577035,3,3904,128009,64021,7,1928864201,1937665357,2083521041,1875425557,920279581,291408164,349430439,491521037,6,182592,1024013,640016,2496023,576036,192037,4,38578833,118509714,188658849,14404452,3735554062,7,1161408,1216017,1600020,4800029,3648037,6528038,7488039,6,49550929,522920417,32097318,220237031,134316392,72457897,24577039,3,3904,128009,64013,7,249758033,609280980,148864725,317587237,127739558,154896807,396532904,2850816524,7,1536064,3968017,10944023,3648036,960037,1024039,2560041,5,379396302,217716965,29929703,76499112,180928809,1638477,2,2752,12823,7,402163280,524498193,172427605,102224406,61402468,206948005,125030246,8327,1,93,2,18992869,73313257,2629636620,7,2051392,4064017,2112036,2304037,4672039,3552040,4960041,4,19451301,58217702,229582504,309614185,2654215181,7,4049088,6208013,64020,2112037,960038,576039,960040,4,571323977,20790502,238791143,40895977,12288140,4,6976,64009,32039,32041,7,47895936,184586704,267843797,95022486,349516389,13137190,96867303,10253,1,93,6,186735177,33444173,57165390,78262628,124867302,106716841,2899968078,7,5555392,224017,2112037,960038,8128039,1440040,8032041,2,79096488,106992809,12288267,4,6976,64009,32039,32041,6,437213201,49943828,111916631,285124773,129048486,108192359,245761027,6,76608,128013,320020,768022,192036,384037,5,60563665,5572068,500341413,475991848,133926057,24578064,3,3904,128009,64013,7,504855497,88459729,990989460,1898286549,342933334,440320998,475524199,904401419,7,344384,832021,172837,1363238,1760039,1420840,2412841,3,103456337,131276261,578086,491520528,6,182592,1024013,640016,2496023,576036,192037,1,5743847,409601038,7,299584,128013,640016,192023,192036,704037,640039,5,89868561,9329638,22418727,197934824,128960361,645531653,7,10176,1184017,742433,204836,1177638,1427240,633641,2,23505101,175676068,2621441029,7,1347904,1728021,2432033,4032036,1408038,7424040,2688041,6,1651979721,311174357,291546854,192971879,117367208,142231401,245760273,6,76608,128013,320020,768022,192036,384037,2,27472996,22892903,3735552131,7,1161408,1216017,1600020,4800029,3648037,6528038,7488039,6,120865664,859837389,44158869,275828705,234390436,175695847,0,0,12,1379529829,5540263014,8310457448,1473947113,2425772136,499759400,1227249961,155060581,2362247527,3089688936,1494383081,1103972969,1,53221120,7,3412690025,448919649,2828282153,100395430,2537138600,6031485417,8921664105,1,196558593,5,262657129,295688616,2854070761,1303894568,11561491049,1,144101505,12,24865206889,5978674085,19814459496,9194289257,1879808294,676833576,974801193,1988965,6355769704,4257806760,4192745961,9719290473,1,297132161,12,1878762088,47282844265,2373850217,1912690790,6210500712,1642531110,889583911,2041911653,10264254888,3627653608,6742505961,6741121641,2,395675265,251324672,15,1300784231,1682969705,6080579685,3934009446,1592911975,12281141352,9755961449,2036046118,1016727849,199010662,10106931560,4795935144,2220210728,437348905,3890616937,2,285652417,266112384,18,47173161576,1607107473,5546259364,754680743,1467581542,1855702121,2575717735,680854888,242247140,5135317094,19433113705,896878884,671599016,366520807,10045528553,19318114856,16549722665,8960068201,1,19643713,17,842892196,8912917413,692052904,1861739557,2456912999,1222522209,11874768361,5329729633,182306920,284789032,1674987879,11918322024,688826729,555723175,3846011304,1116838313,1504553449,1,290552577,9,2774097,600130664,7149368489,857954405,2010613864,4595038313,285464870,307185961,6421359144,1,778876864,17,201241702,2117780585,4682646695,12527364193,2759059560,959502441,294009129,1388956006,3364366695,11173218664,7083649385,674564518,816064936,379615719,1957902888,2355665449,1649060457,1,119152833,16,565396581,1380054118,5732549736,3531965545,582092897,3006326889,4563691817,10539608421,551504230,2004715879,2388334952,7096742,7701879273,3659516456,9405037097,9836231273,0,10,445401190,488192104,5435922537,260315493,2209905000,2120685992,798509481,5944719912,9116555817,2635795049,1,616628352,16,2147422822,1157157985,4596237416,2312688745,16287332449,1790015592,5514758501,1641896295,5929711976,4318632297,876603815,556890536,272492969,5601761832,12038269481,7477049961,0,13,544564072,1956050023,2072183976,786052265,3185645033,4943018081,168147236,178727208,3307735337,1856424295,9328671080,471656870,412891624,2,37780481,47923776,18,17306067553,5394018918,1332433828,6789882789,6197687208,14368883625,876930406,822392168,47523301,2432284769,600123684,953239845,377407847,3025099176,999995817,972429800,6720043560,549624425,0]
private theorem ok_46 : checkLeafNats false 21658 G_93 L_46 = true := by decide +kernel
private def L_47 : List Nat := [1000000,0,12720,231784,2,20133923538530433533028,102164287442907956298822,17,1105921,7,104384,32016,111396,13477,147878,118439,73641,10368018,7,979392,1904017,160021,528037,240038,144039,240040,10368036,7,979392,176017,1888021,528037,240038,144039,240040,384108,3,3904,128009,64021,384090,3,3904,128009,64017,828489,7,183881,109712,310866,41367,8548,14630,36521,8960006,7,656192,64021,1408030,1920033,704036,640038,1024040,7040044,6,111936,1312021,2848033,320038,1376039,544040,4224009,7,134336,320009,192021,576033,192038,448039,704041,19200050,7,632256,4096017,2816021,576023,576036,2112037,1920039,18368003,7,572224,1168017,1856036,1152037,1216038,432040,2608041,73472005,7,86464,5984016,3072036,640037,10880038,4832040,4000041,2816014,7,18496,32017,1664033,128038,256039,480040,32041,206,1,97,640038,5,16192,64021,128030,64036,64040,150,1,94,4800120,7,94016,1600009,448017,544021,1056023,96038,576039,23,883417125,2101674024,710950953,514466853,2901042276,1035265127,1554957416,3285042281,290428069,1299113320,4580365673,5001356773,1657161831,6173321320,557541668,769038631,1017563493,250050918,761731431,676932008,653072809,4228565481,892050025,1,80875008,41,24577152,3,3904,128009,64021,5,174284046,611726997,91620070,150991463,43698153,24578304,3,3904,128009,64017,4,478032337,364011986,32546455,128915175,24576065,3,3904,128009,64021,6,455289225,275929610,169569877,214012006,151040999,105787560,24576066,3,3904,128009,64017,7,91387200,345579601,161355541,232908068,13583589,193183783,204725993,53019778,7,183881,109712,310866,41367,8548,14630,36521,5,138686857,24885198,594377623,249490727,238421481,70780035,7,104384,32016,111396,13477,147878,118439,73641,4,9650903,68386021,91260326,137403177,70781188,7,104384,32016,111396,13477,147878,118439,73641,6,203982293,34630103,198954209,49732069,144134630,208559656,663552068,7,979392,176017,1888021,528037,240038,144039,240040,7,153959488,606544,22403541,15872804,180342885,137561255,568297,663552067,7,979392,1904017,160021,528037,240038,144039,240040,7,179170176,110236752,272504594,137832535,206531621,3618342,111781415,663554309,7,979392,1904017,160021,528037,240038,144039,240040,2,8300006,120097000,307200070,7,94016,1600009,448017,544021,1056023,96038,576039,2,21021159,47310184,122880071,6,133184,256009,320017,384023,192036,192038,2,11451428,56227049,62324872,7,32721,118037,382295,24990,30945,9252,86246,7,115753472,49272273,68567957,78375972,36484133,83748838,98787177,2048000260,7,1454528,3328016,576023,1728036,3136037,768038,3968039,7,122568270,51136080,700684178,465858583,80862180,102077990,278005801,258834565,7,582481,971797,462743,188005,495206,443367,129640,7,164773632,71505297,385473886,10329444,122202405,70482662,200136809,491520264,6,230976,896017,256021,2496023,576036,192037,7,112888512,29688073,73070033,71246677,91689815,31587236,69732902,1228800261,7,632256,4096017,2816021,576023,576036,2112037,1920039,7,107721600,21684944,104106645,251619681,484613797,100489766,286606953,53018889,7,183881,109712,310866,41367,8548,14630,36521,7,1168000,107124624,805946194,18828373,161015767,23032614,41346791,62325258,7,32721,118037,382295,24990,30945,9252,86246,6,40006993,328320407,72369953,830628,130183397,27671846,24578059,3,3904,128009,64017,7,181520960,232824144,1472844818,915585109,825846231,202159782,1885991,24577034,3,3904,128009,64021,7,310984256,425697809,508822423,114769188,91961765,114259366,139067175,37889036,7,8064,88016,88018,160023,96036,56038,56039,3,139613409,9584100,16399337,401410061,7,127552,64017,960018,320023,512037,832038,832039,4,734637258,3615703,15807654,214520488,53019662,7,183881,109712,310866,41367,8548,14630,36521,7,249287360,102963729,264458261,152892446,136714789,11721062,30597479,491520523,6,230976,896017,256021,2496023,576036,192037,5,95073109,269804055,55332001,37793188,299543717,1638476,2,2752,12823,7,102640768,77271697,92098005,178450135,50938788,33831077,80056550,26509447,7,2761,144,74450,218775,20708,65062,59049,4,3004113,79056677,16522279,29335721,1228804619,7,632256,4096017,2816021,576023,576036,2112037,1920039,4,269881237,26460645,102579046,3616808,70786060,7,104384,32016,111396,13477,147878,118439,73641,2,35458407,10679912,307200139,7,94016,1600009,448017,544021,1056023,96038,576039,7,42058560,70100496,184012117,158442519,302046373,19497254,71652839,26511372,7,2761,144,74450,218775,20708,65062,59049,6,184937033,136184334,3966293,54761879,70731046,52689319,2457600077,7,3895488,4864017,5792021,7008023,2400037,1728038,5568039,3,5430997,67986529,81218024,307200266,7,94016,1600009,448017,544021,1056023,96038,576039,6,359292241,267787991,206015397,117488550,109680231,87014824,1175553027,7,572224,1168017,1856036,1152037,1216038,432040,2608041,5,242076234,64667281,78208983,25434150,57827816,53020687,7,183881,109712,310866,41367,8548,14630,36521,7,215561408,138998032,301118741,222410789,162415910,109218727,105782121,258839050,7,582481,971797,462743,188005,495206,443367,129640,5,154017745,229032791,36224478,150968869,11255014,37888527,7,8064,88016,88018,160023,96036,56038,56039,3,30446734,5256806,6120041,2048001037,7,1454528,3328016,576023,1728036,3136037,768038,3968039,4,463173450,9774485,236797335,93382824,10245,1,94,2,168664266,191872993,40961029,5,16192,64021,128030,64036,64040,6,191202634,126305041,352563617,47206054,122968231,87629864,1175552272,7,572224,1168017,1856036,1152037,1216038,432040,2608041,2,28070756,86661993,0,0,7,9893459045,8520856678,2156069993,7495357911,1186359718,122735015,2893781544,2,148203840,155769281,6,8755578327,2469288041,3033778536,4039129512,2256861736,2291313257,1,380953472,10,1991439462,1774150999,18842940887,79730789,5630511209,2610207080,3996174761,626051559,3102124584,5271571049,0,8,305829224,11879339479,289376359,248318246,1510406440,139471208,1953516072,1668143721,1,536985217,12,8792322647,2021168228,1291351141,673084518,8277693911,2602969190,1910614119,717080870,1058363688,2890942821,8392776104,5489306153,1,966188673,17,1462006871,1949213798,417277284,2932774245,941319529,2044290519,2545358949,1400273190,3168794981,2795903334,3646667112,144460199,1418832296,2240694697,2205071912,2762730025,1274542697,2,78532288,289416449,20,4870287953,25614291538,3262849637,132981350,13036106345,5001540516,5930652585,1398412391,331040101,718841192,3980350951,7083034088,1724938341,3952961638,6139545705,738359718,893258151,1773881769,4023138856,6289455721,1,450923969,9,3436611681,5062277225,804419941,6156781926,3598592360,765413798,451701161,3092503080,1880619625,1,193636800,13,5141963369,3552351333,99128424,10346141153,1543903141,963373156,1154419045,258742632,14428583,646175145,10729959,1415199272,2272574057,1,512982208,14,552735305,7765234273,4699862103,311346536,3321464279,1559315941,3462063592,4207847782,5232425320,1250126246,857606567,511375785,3832306216,2436663913,2,170843456,24988225,15,561910865,5273318497,8720004197,1919304806,821048663,20077086167,14838797793,916776420,74311782,6403316069,257620326,3703814504,205404582,1222379945,2747791912,1,231006337,8,8421397065,1739948649,460355044,861726823,1683831141,1190373800,1117760040,2321754729,1,359691392,17,2198585941,1286718359,2153685927,2134893669,646468710,479868245,1964242391,926890081,6596663653,3339684198,6629370216,64989606,1277237671,421120425,244029927,3686246952,1110301225,2,27417600,207545409,16,818041513,2875475025,3696243813,111150182,384398441,908895713,842106340,1162048997,2153276904,295786599,1344055653,1181411686,403184038,2337556905,746211816,3682380328,1,167217216,20,27590652489,209855399,460370856,339002468,2373752149,2780284262,2474870120,3466479073,8095189093,988559462,546465897,608393509,390547813,550848872,117795177,590707110,1640724904,74181033,4675840552,37165673,1,243263616]
private theorem ok_47 : checkLeafNats false 21658 G_94 L_47 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ (11335 : ℚ) / 100000)
    (heA4 : ((edgesOf false).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf false).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf false).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (hG : ∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hExcl : True) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_48.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-390, 1000, -1000, 2000, -1000, 1000, -2000⟩ G_48 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨1205, -1000, 1000, -1000, -2000, -3000, -1000⟩ G_61 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-1515, 3000, 1000, 1000, 2000, 0, 1000⟩ G_63 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_30 ok_30)
        (fun _ hG0 hG => split_step ⟨2060, -1000, -3000, -3000, -2000, -2000, -3000⟩ G_66 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_67 hG0 hG L_31 ok_31)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_68 hG0 hG L_32 ok_32)))
      (fun _ hG0 hG => split_step ⟨-2430, 3000, 3000, 2000, 2000, 2000, 3000⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-60, 1000, 0, 0, -2000, 0, 1000⟩ G_69 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨1020, -1000, 0, 0, -3000, -1000, -2000⟩ G_71 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_33 ok_33)
            (fun _ hG0 hG => split_step ⟨-1345, 2000, -1000, 0, 2000, 3000, 1000⟩ G_74 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_75 hG0 hG L_34 ok_34)
              (fun _ hG0 hG => split_step ⟨-280, 2000, 0, -1000, 0, 0, -1000⟩ G_76 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_77 hG0 hG L_35 ok_35)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_78 hG0 hG L_36 ok_36))))
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_72 hG0 hG L_37 ok_37))
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_70 hG0 hG L_38 ok_38)))
    (fun _ hG0 hG => split_step ⟨-1145, 2000, 0, -1000, 2000, 2000, 2000⟩ G_62 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨150, 0, 1000, -2000, 1000, -1000, 1000⟩ G_79 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨500, 0, -1000, 0, -1000, -1000, -1000⟩ G_81 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_83 hG0 hG L_39 ok_39)
          (fun _ hG0 hG => split_step ⟨715, 0, -1000, 1000, -2000, -1000, -3000⟩ G_84 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_85 hG0 hG L_40 ok_40)
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_86 hG0 hG L_41 ok_41)))
        (fun _ hG0 hG => split_step ⟨1105, 0, 0, -1000, -3000, -3000, 0⟩ G_82 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_87 hG0 hG L_42 ok_42)
          (fun _ hG0 hG => split_step ⟨-25, 0, 1000, 0, 0, 0, -1000⟩ G_88 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_89 hG0 hG L_43 ok_43)
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_90 hG0 hG L_44 ok_44))))
      (fun _ hG0 hG => split_step ⟨-2360, 2000, 3000, 3000, 2000, 2000, 3000⟩ G_80 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_91 hG0 hG L_45 ok_45)
        (fun _ hG0 hG => split_step ⟨-1235, 3000, 1000, 0, 2000, 0, 0⟩ G_92 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_93 hG0 hG L_46 ok_46)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_94 hG0 hG L_47 ok_47))))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
