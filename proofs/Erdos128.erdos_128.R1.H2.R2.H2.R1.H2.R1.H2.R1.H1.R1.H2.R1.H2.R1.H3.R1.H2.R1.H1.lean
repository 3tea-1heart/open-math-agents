import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, -1000, 0⟩, ⟨500, -1000, 0, -1000, 0, -1000, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨1095, 1000, -2000, -2000, -1000, -3000, 0⟩, ⟨1880, -1000, -1000, -4000, -2000, -2000, -2000⟩, ⟨-1445, 3000, 1000, 3000, 1000, -1000, 0⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 0 ∧ 0 ≤ N - 2 * c 0 - 2 * c 2 - 2 * a 0 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ 219 * N + 200 * c 0 - 400 * c 1 - 400 * c 2 - 200 * c 3 - 600 * a 0 ∧ 0 ≤ 47 * N - 25 * c 0 - 25 * c 1 - 100 * c 2 - 50 * c 3 - 50 * a 0 - 50 * a 1 ∧ 0 ≤ -289 * N + 600 * c 0 + 200 * c 1 + 600 * c 2 + 200 * c 3 - 200 * a 0))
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

private def G_1 : List V7 := initFacets
private def G_3 : List V7 := G_1 ++ [⟨-375, 1000, 2000, -1000, 2000, -2000, -2000⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨-375, 1000, 2000, -1000, 2000, -2000, -2000⟩]
private def G_5 : List V7 := G_3 ++ [⟨840, 0, 0, -1000, -3000, -1000, -1000⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨840, 0, 0, -1000, -3000, -1000, -1000⟩]
private def G_7 : List V7 := G_5 ++ [⟨1105, 0, -2000, -3000, 0, -1000, 0⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨1105, 0, -2000, -3000, 0, -1000, 0⟩]
private def G_9 : List V7 := G_7 ++ [⟨0, 1000, -1000, 0, 0, 0, 0⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨0, 1000, -1000, 0, 0, 0, 0⟩]
private def G_11 : List V7 := G_8 ++ [⟨-120, 1000, 0, 0, 0, -1000, 0⟩]
private def G_12 : List V7 := G_8 ++ [negV7 ⟨-120, 1000, 0, 0, 0, -1000, 0⟩]
private def G_13 : List V7 := G_6 ++ [⟨135, 2000, -2000, -1000, 0, 0, 1000⟩]
private def G_14 : List V7 := G_6 ++ [negV7 ⟨135, 2000, -2000, -1000, 0, 0, 1000⟩]
private def G_15 : List V7 := G_4 ++ [⟨-35, 0, 1000, 0, -1000, 0, 0⟩]
private def G_16 : List V7 := G_4 ++ [negV7 ⟨-35, 0, 1000, 0, -1000, 0, 0⟩]
private def G_17 : List V7 := G_15 ++ [⟨-2205, 4000, 2000, 1000, 2000, 3000, 3000⟩]
private def G_18 : List V7 := G_15 ++ [negV7 ⟨-2205, 4000, 2000, 1000, 2000, 3000, 3000⟩]
private def G_19 : List V7 := G_17 ++ [⟨-435, 2000, -1000, 2000, 0, -1000, -1000⟩]
private def G_20 : List V7 := G_17 ++ [negV7 ⟨-435, 2000, -1000, 2000, 0, -1000, -1000⟩]
private def G_21 : List V7 := G_20 ++ [⟨2010, 0, -4000, -2000, -3000, -1000, -3000⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨2010, 0, -4000, -2000, -3000, -1000, -3000⟩]
private def G_23 : List V7 := G_18 ++ [⟨990, 1000, -2000, -1000, -2000, -3000, 0⟩]
private def G_24 : List V7 := G_18 ++ [negV7 ⟨990, 1000, -2000, -1000, -2000, -3000, 0⟩]
private def G_25 : List V7 := G_23 ++ [⟨-1330, 2000, 2000, 3000, -1000, 0, 1000⟩]
private def G_26 : List V7 := G_23 ++ [negV7 ⟨-1330, 2000, 2000, 3000, -1000, 0, 1000⟩]
private def G_27 : List V7 := G_16 ++ [⟨-2200, 2000, 3000, 2000, 3000, 2000, 2000⟩]
private def G_28 : List V7 := G_16 ++ [negV7 ⟨-2200, 2000, 3000, 2000, 3000, 2000, 2000⟩]

private def L_0 : List Nat := [1000000,0,0,0,0,22,1152042,7,23104,384018,32022,352024,128025,96038,288040,1574476,7,39872,467224,921625,160035,25637,217638,12839,691225,7,10304,115213,76818,25622,51224,102425,76838,163,2,88,94,3174481,7,168768,512013,1049624,1548825,512030,89636,230437,149,1,95,1740898,7,105664,1049624,601625,512030,115236,76837,358440,1459270,7,5696,499224,652825,140830,38437,204839,179240,3392050,7,192064,672018,448024,800030,96036,288037,896040,5760038,7,10688,384018,2112024,448030,192037,896039,640040,147,1,94,192005,5,6976,32022,64024,32025,96031,192003,5,6976,32022,64024,32025,96030,192006,7,8128,16022,32024,16025,16030,32039,16040,230410,7,12992,76818,44822,32024,64025,19238,57640,3456009,7,177088,576013,384018,704022,1408024,1088025,384038,197,3,88,89,95,4096017,7,393408,576013,384024,320025,576030,192031,128037,10112049,7,535104,1600013,192018,3328024,1600030,256036,768037,9523284,7,595648,64013,3993625,652835,217636,960037,358439,210020,7,13632,99864,81945,2595,25637,7718,12839,256012,6,15936,32022,32024,64025,32035,32038,25,1690787840,2480308237,8120090642,323010596,839270437,1070911526,3273060392,2724721490,21225489240,4447105886,3162244249,9193727140,10142266905,9503069727,23382287966,7322375779,4907808357,10875631208,1361266982,234682663,977492264,2077710694,921815399,1551677800,2847160742,0,37,203161856,7,168768,512013,1049624,1548825,512030,89636,230437,7,262289792,460300184,194541337,329623774,495936799,147702886,101281575,217088065,7,192064,672018,448024,800030,96036,288037,896040,7,184377216,26029069,780434322,275205785,285384222,52092389,18519782,13435010,7,13632,99864,81945,2595,25637,7718,12839,6,201361216,646592402,60928542,44089124,252403687,269631784,100762627,7,39872,467224,921625,160035,25637,217638,12839,7,278038400,388070029,835634008,1293971097,267184158,117240996,196343269,73728260,7,23104,384018,32022,352024,128025,96038,288040,7,172147200,1307148306,467268888,388759140,163259685,67999846,1222112872,73732101,7,23104,384018,32022,352024,128025,96038,288040,6,487712896,623563090,438434468,214440677,57224230,684834152,44237062,7,10304,115213,76818,25622,51224,102425,76838,7,47197120,1200642829,1650883416,98750553,355967908,77292517,130699686,44238855,7,10304,115213,76818,25622,51224,102425,76838,7,433409920,1271129304,1376183390,278679716,56819109,56274278,587133928,100761672,7,39872,467224,921625,160035,25637,217638,12839,5,658449048,1040825305,193479333,466572326,531417896,44240905,7,10304,115213,76818,25622,51224,102425,76838,7,447827776,983198413,1179601048,401677721,37922334,223589540,367637605,111411458,7,105664,1049624,601625,512030,115236,76837,358440,7,239847744,180827021,25007890,38892630,255304280,35305510,169989159,647168129,7,535104,1600013,192018,3328024,1600030,256036,768037,7,238199872,345623570,291969302,535014168,151264793,846609950,143226408,100763658,7,39872,467224,921625,160035,25637,217638,12839,4,286796608,468731806,57144356,27020005,2785280139,7,1696704,3328013,13952024,11968025,5952036,1920037,6144038,2,422497944,187563879,2785280268,7,1696704,3328013,13952024,11968025,5952036,1920037,6144038,5,11074646,35070360,316542361,293540894,58331295,47514124,7,18752,102424,192025,128037,25638,12839,51240,7,146425792,115532557,367971154,562662744,564530270,21141028,24318117,2785280077,7,1696704,3328013,13952024,11968025,5952036,1920037,6144038,3,143616664,31962329,132267815,111411717,7,105664,1049624,601625,512030,115236,76837,358440,4,950978200,688059545,102383526,221021927,47513678,7,18752,102424,192025,128037,25638,12839,51240,5,134191384,76919257,84671395,75013989,111026982,47513743,7,18752,102424,192025,128037,25638,12839,51240,4,43032141,112413977,137520484,67964261,647168519,7,535104,1600013,192018,3328024,1600030,256036,768037,1,287104680,73729040,7,23104,384018,32022,352024,128025,96038,288040,7,266703488,979895949,252540118,1204733784,602840345,446837278,556745247,609484864,7,595648,64013,3993625,652835,217636,960037,358439,7,172518784,148150157,414829330,237494424,469032671,10908645,68507302,203162121,7,168768,512013,1049624,1548825,512030,89636,230437,6,482624472,1526045849,377301279,183115811,20266789,146253862,100763793,7,39872,467224,921625,160035,25637,217638,12839,6,225919104,361072536,401201881,47507108,291185957,60822568,100761746,7,39872,467224,921625,160035,25637,217638,12839,4,17925133,1834649,477439590,153909543,13435402,7,13632,99864,81945,2595,25637,7718,12839,1,553498856,73728083,7,23104,384018,32022,352024,128025,96038,288040,4,986075032,911329113,183559462,518214056,44236948,7,10304,115213,76818,25622,51224,102425,76838,6,377035341,725666776,1110303321,102069604,75143141,362033958,1015808149,7,151488,2816013,9344024,6336025,2816030,1088036,1664037,4,729856601,49801316,2643557,107810790,1015808525,7,151488,2816013,9344024,6336025,2816030,1088036,1664037,7,86378368,1217733528,260308825,678061598,217627941,52103719,373691432,1015808270,7,151488,2816013,9344024,6336025,2816030,1088036,1664037,6,936992728,497808537,345051678,30387876,275567333,8295272,22282763,7,6208,117784,84505,112670,38436,25637,61480,7,121205632,506156557,759454168,1101986393,74907875,229133925,104608934,22282511,7,6208,117784,84505,112670,38436,25637,61480,6,445494168,434348057,161261534,204024741,26920679,586191720,22282325,7,6208,117784,84505,112670,38436,25637,61480,3,429993497,48368356,13803238,609485315,7,595648,64013,3993625,652835,217636,960037,358439,2,26378073,100792670,286724362,7,558144,128013,320018,1472024,128025,192036,704038,2,559578840,5106536,8,350061265503768,421506957841945,19108627306021,5389832758822,284935989085736,408056119346777,30768812734053,68266759419494,0,17,93605913,35126433305,3770983973,42158368294,15916467751,10910070312,8384046693,55693043302,34192574055,2206066590,2641099109,1525762406,2215356775,3366885736,9585355174,12791597479,28192475688,0,10,59536164376,34777761305,45129946662,96442877480,2091968099,6325839461,13894313574,3004549479,6396242342,65298078248,0,15,10830255512,40051697049,3249882533,44303631896,78718019097,29372675622,29330445863,1600685669,53973620328,56752550,4641986983,1922472360,8943634919,3506043368,1990957608,0,12,1177044389,14096815641,556897829,12910106150,17066989095,5704263269,21305476710,15787136615,15836718696,2312268199,11285256616,3728267751,0,17,10321917081,6336624037,2493842856,75993302552,89718978073,12674696741,50777798182,3008304679,85848602152,7989134947,11529782886,41245759080,3832752486,7565740454,23340501416,3334355432,29154617896,0,13,50709046808,28803384857,18182497829,19684226599,59125384744,16895055461,11132839527,5714876008,2474232165,2764990823,3766188454,2346961384,55503637032,0,14,4793234265,57831417374,1536706084,8714831397,32713627174,18708624985,3558368869,4921738854,5394433640,3027990501,2217142503,1264838948,20338100520,699267495,0,14,787604901,18391987742,39311726111,2843096612,2699589158,11879638567,47346091615,3494893157,16453600870,2783811493,29767391144,1135773992,3756009959,2162207272,0,14,2174166437,45006804504,4297233957,2083595814,21983278631,51561780776,13655987811,4999063141,5981161062,5978270054,1284929896,8502208934,3264403944,43274349096,0,15,23179219800,27640174104,1390630430,6090647076,11050059301,605074982,3955398239,6380803685,5051872870,33349711774,13881968616,1837349157,6505986405,5772278182,3223189927,0,14,1130333016,5008131496,24536307225,12280915493,13088728614,7483209255,18969704025,20782962277,15802758759,15624378280,5958248421,56749807592,4347324645,122792293,0,13,195416089,2845206040,31087867417,1691440677,29651633703,5458151006,1375274597,31729157735,10806601320,6280857896,2707122535,21042477480,4387985895,0,17,43990275609,2355775006,2075182628,12680816166,11173189160,9617786457,19258271327,4101768805,14258558566,40910071400,4144261478,741517671,475703656,4937103782,12154972584,1825073639,23947651624,0,17,168214552,147382297,3199935321,1255998885,3258336793,44325066270,7059658277,15682594342,21101078105,4767938149,16941991526,828524838,13352044840,2479683942,4208736678,2957797863,4816947752,0,19,615551848,34249528857,47035221535,1023850019,11517199909,22826231334,28160132697,27737769571,19059172965,13445654118,404506536,932075493,4724033511,4101232869,1634683111,2026076517,9520302438,9952270758,3322980775,0]
private theorem ok_0 : checkLeafNats true 21578 G_9 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,0,0,2,120347443195620651852865,97057380635354764235832,23,691242,7,10304,115217,76818,25622,51224,102425,76838,185676,7,4928,60824,102425,6437,38438,19239,16040,3328025,7,67392,256018,448025,1152030,64036,640038,896040,163,2,88,94,1740881,7,105664,179224,601625,512030,115236,76837,512040,149,1,95,2560098,7,134464,448017,832024,1280025,384030,64036,192037,190790,7,11217,52312,95449,9502,1572,4837,31783,8640050,7,448832,896017,672018,1632030,608036,480037,448039,190758,7,11217,52312,89,9502,1572,4837,31783,147,1,94,192005,7,8128,16022,32024,16025,16030,32039,80040,192003,5,6976,32022,64024,32025,96030,4224006,7,168256,192017,320022,448024,512025,192030,768039,3584010,7,172992,384017,256018,1536022,832025,320036,256038,230409,7,12992,76818,44822,32024,64025,19238,57640,1459269,7,5696,499224,652825,140830,38437,204839,550440,1228817,7,122176,12825,358430,179231,64036,25638,281640,2976049,7,163264,224017,336018,592030,80036,240037,1040040,7628884,7,491584,3008025,230431,38436,921637,358438,537639,148580,7,9664,71192,57369,18469,6694,10791,1576,1344012,7,87872,64022,224024,256025,288038,192039,192040,6400034,7,607808,1056017,800024,608025,832030,224037,128039,26,1504219136,1998893073,3222519826,1366474788,1232355365,1095315494,414105639,6347211865,2671043678,913704037,1211315303,9333732516,2380854693,9517102503,21922137631,4927919652,10105013798,7571437157,3217897382,15518427048,952436712,2163304741,4108364070,5111286055,519043431,4778518950,2,75805952,157615873,37,111411456,7,105664,179224,601625,512030,115236,76837,512040,7,235843456,575850840,167678809,137516062,43554533,176941223,71195240,552960065,7,448832,896017,672018,1632030,608036,480037,448039,7,164712064,276497681,12293273,343643870,7931812,85789542,195216999,9502850,7,9664,71192,57369,18469,6694,10791,1576,7,189332928,129659217,231564376,125574820,8380325,77020134,151173671,11879427,7,4928,60824,102425,6437,38438,19239,16040,7,415266624,391105809,219087064,1621859545,24272612,523913445,141736486,44237060,7,10304,115217,76818,25622,51224,102425,76838,7,88905024,377296977,793891166,419878308,85440101,274222502,169971495,44240901,7,10304,115217,76818,25622,51224,102425,76838,7,428533184,422351569,627275608,338151652,178507685,34980710,328713063,212992262,7,67392,256018,448025,1152030,64036,640038,896040,4,477004434,52139237,135205926,715397672,212994055,7,67392,256018,448025,1152030,64036,640038,896040,7,327276352,839626769,173406168,568753433,597756510,122507045,49874599,11878472,7,4928,60824,102425,6437,38438,19239,16040,7,97229440,1183220248,1501595033,206301156,448831589,653208230,393733159,212996105,7,67392,256018,448025,1152030,64036,640038,896040,3,407006144,1101142040,66094372,163840258,7,134464,448017,832024,1280025,384030,64036,192037,7,236163584,103552913,234761246,7168228,37724965,68452262,322687783,190464129,7,163264,224017,336018,592030,80036,240037,1040040,7,233631424,338323985,411546969,492706270,78178276,5963046,616853544,11880458,7,4928,60824,102425,6437,38438,19239,16040,5,300888192,441994385,875411928,718983198,42734052,11272331,7,7744,27672,27161,28196,3109,20518,26664,2,55389671,207369768,11272460,7,7744,27672,27161,28196,3109,20518,26664,3,136927518,121324327,134357480,18227724,7,6784,48024,73625,8036,44837,9638,14439,7,120271936,110708305,213208472,562362009,1046285470,259064676,2509542,11272269,7,7744,27672,27161,28196,3109,20518,26664,1,193116775,163840517,7,134464,448017,832024,1280025,384030,64036,192037,5,710573144,985660953,28832869,91692006,205388775,18227278,7,6784,48024,73625,8036,44837,9638,14439,6,1017300120,664643806,162447845,230293990,37698919,54469224,18227343,7,6784,48024,73625,8036,44837,9638,14439,6,302954649,151614686,260461151,90924197,169569318,9786791,44237840,7,10304,115217,76818,25622,51224,102425,76838,7,409442688,282000018,76232152,357051737,951657118,273745572,1592768552,488243264,7,491584,3008025,230431,38436,921637,358438,537639,7,189298560,768111186,88767577,111115493,95309542,206096999,290321704,111411721,7,105664,179224,601625,512030,115236,76837,512040,5,1465599577,158994981,190006758,279423527,792857064,11880593,7,4928,60824,102425,6437,38438,19239,16040,5,70057792,687340313,350291870,197825317,142107814,11878546,7,4928,60824,102425,6437,38438,19239,16040,3,28860433,347565734,62772903,9503242,7,9664,71192,57369,18469,6694,10791,1576,2,47951129,33767,44236883,7,10304,115217,76818,25622,51224,102425,76838,6,331974737,1136423000,1035836377,396045860,368551398,115303783,212992148,7,67392,256018,448025,1152030,64036,640038,896040,4,512942169,24246629,315044710,39255400,22282389,7,6208,117784,84505,112670,38436,25637,112680,5,375302617,63827806,37032100,71003494,4235368,22282765,7,6208,117784,84505,112670,38436,25637,112680,7,82807360,563658193,1082042328,1001533209,200403806,227549605,119229415,22282510,7,6208,117784,84505,112670,38436,25637,112680,4,193286233,155651621,4255399,286474408,163840523,7,27712,384017,256024,960025,512030,192036,256037,7,124843200,140031576,423899993,552284126,229377573,47182439,424052200,163840271,7,27712,384017,256024,960025,512030,192036,256037,6,268044248,898454681,84839908,215856101,78345254,66538343,163840085,7,27712,384017,256024,960025,512030,192036,256037,6,560394386,407863320,588358809,27223204,32327910,166628200,488243715,7,491584,3008025,230431,38436,921637,358438,537639,2,42080217,877344232,18845962,7,36928,32018,83224,6425,12836,44838,12840,1,372678808,212996374,7,67392,256018,448025,1152030,64036,640038,896040,7,114878528,179746584,790979038,565717092,76765029,43125606,1204691752,1,159656148489817,0,7,35373438553,3692910181,66906826342,19525404263,1236097319,5385144742,1633802663,2,36632064,707873281,11,30209549849,6910981669,5972301350,1645565479,11401778777,9174222437,33602979431,63466530408,5450864999,6607448488,1264904680,2,1001599680,334409921,15,23765386776,71036401177,11845752359,32981939801,27737405030,3291399784,3117299621,6124799910,1993038117,2960836904,146020709,2354223527,17668475304,6002137575,14799731240,1,7644096,11,11868095577,22123902488,3549373977,20035663398,9167287847,8098317925,8858818150,9438991975,4785919909,151869800,2273728999,0,13,8050501029,31710299672,30494799385,6036444709,26969597478,2948105830,25485731431,77392844392,10508548007,8206735656,205785446,5931116966,9622845928,1,1225739968,14,36224103960,61865313817,9398109733,14621873703,9147868761,4149790309,7109449318,5455967848,3003304232,268171621,1598392678,4965816742,3812538792,9951365672,2,845150528,134719105,14,2575709733,8558192166,66041185881,10849265247,22179411557,30721775206,18422736488,2270603173,3506538789,4841228711,3929377192,7151745511,38374013416,51498256936,1,2477056,16,663844261,4548662821,6086608423,4931610152,48958764633,15284921957,30219814502,17811990119,34860177000,1015478632,2599676326,1719290279,2139806120,1480206823,3939551720,14708451880,1,53564609,11,793273765,220403224,1057670693,1812182622,4273923685,8343971430,28785051240,1827858790,9036052902,1440365032,15355394600,1,283301120,16,27363898905,13959079460,3728725541,5633582630,18540897832,49578530393,16899810916,15682528869,13233268326,5185848935,8123468069,4366838055,2936641893,366930278,5949393318,1323571623,1,525210113,15,103232933,22574687768,66286151193,11981510181,25829090855,27296560680,4151952997,5446076006,40710149735,27196327528,15777515816,6797433191,1902348711,25059670440,4877842919,0,15,31945279000,98800625177,11713398309,10873726503,35896391257,2115061348,8853821029,6059243110,9146926695,22340990888,5076785446,1106618727,2101008807,502454760,11750205992,1,87334017,16,1351390629,15568320024,60795282969,57308709,9037796902,7604381223,14368020057,4314326628,6756456038,29845587880,215931175,3985180968,1485547878,4578105766,3608041959,30885415464,0,15,1972327847,5587080741,9160300070,23530468903,40515655257,4983965279,10952406629,21041555046,64074258024,6947940263,3367524710,5496924520,5405338022,18229451176,15546812968,1,274164992,18,37986829849,642926111,7624050213,15399470630,9272206887,16038266408,18908321369,15878837861,22196205158,11332699751,5939041896,10418471,1784232232,1565518181,7977707878,1080981863,9499797926,9297545704,1,96281665]
private theorem ok_1 : checkLeafNats true 21578 G_10 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,0,4,81692430241448400569364,118398229510205202025479,76998887866339783412765,102963125013836646630456,22,11904042,7,194368,2240017,896022,1024025,128030,1280038,384039,844876,7,21184,243224,499225,12829,89635,12837,115238,2496025,7,53184,128022,224025,736030,608031,448038,320039,163,2,88,94,1100881,7,69184,89624,396825,281630,192031,76837,140839,149,1,95,3200098,7,165696,672017,800024,1696025,384030,288037,64039,198,2,89,93,4800050,7,261696,672017,96025,1184030,288037,64039,800040,166,1,93,147,1,94,192003,5,6976,32022,64024,32025,96030,384010,6,19904,64017,64022,128025,64030,64038,1248009,7,78912,464022,32025,16030,176031,64038,224039,197,3,88,89,95,115217,5,11712,25630,38431,12839,6440,6272049,7,334784,768017,64024,640030,2880031,384037,1088039,377684,7,23744,169625,16029,12830,28835,38437,22440,112740,7,7104,46104,48665,12829,5155,12837,2598,256012,6,15936,32022,32024,64025,32035,32038,35846,7,1216,6422,8985,15389,3870,1315,2600,192005,5,6976,32022,64024,32025,96031,26,1211285504,3144769561,5851082782,785563683,336887845,484270118,2210500648,119247960,872375391,2089735270,760632423,1900516773,260982184,4729370142,1817077285,3607033445,825087845,4021323683,1166788517,2383198120,3685783525,270973159,1668057510,8241486247,13541116328,914799080,2,81333632,62459521,35,70451456,7,69184,89624,396825,281630,192031,76837,140839,7,202185472,904562454,12545560,632503641,310515165,268273381,43014310,307200065,7,261696,672017,96025,1184030,288037,64039,800040,7,151466112,263037654,36041688,31477209,417682270,80214495,23312935,7209090,7,7104,46104,48665,12829,5155,12837,2598,7,210984384,145002257,184861465,479324126,52539363,37063206,391701736,54068227,7,21184,243224,499225,12829,89635,12837,115238,7,378784640,177696977,159822424,283145305,217732005,26909031,590278632,761856260,7,194368,2240017,896022,1024025,128030,1280038,384039,7,79413184,380380305,190411865,466610014,261433062,238555367,1099381032,761860101,7,194368,2240017,896022,1024025,128030,1280038,384039,7,463359616,423676881,967026841,822913438,505064677,163995175,179215272,159744262,7,53184,128022,224025,736030,608031,448038,320039,7,46992320,812770902,128155993,1065110622,430745189,414446758,888652711,159746055,7,53184,128022,224025,736030,608031,448038,320039,7,450822272,301223825,839880024,1415386137,510527069,1570023134,551061925,54067272,7,21184,243224,499225,12829,89635,12837,115238,6,1238775192,1535629849,146437987,194757285,553560678,796037992,159748105,7,53184,128022,224025,736030,608031,448038,320039,7,551912704,266656280,654362073,915490974,96140127,457714917,297020583,204800258,7,165696,672017,800024,1696025,384030,288037,64039,7,159543424,717401942,590361113,517570269,92840990,119039973,53643816,401408129,7,334784,768017,64024,640030,2880031,384037,1088039,7,233857600,127982353,420150297,275698461,586703710,19660326,17444072,54069258,7,21184,243224,499225,12829,89635,12837,115238,3,313753344,272900049,55882853,81920523,7,28096,32017,96024,416025,128029,224037,64038,7,98798656,138792281,895921694,63449251,55235109,351295591,124457448,204800517,7,165696,672017,800024,1696025,384030,288037,64039,5,386184726,1361313944,938546969,343901469,573627112,81920076,7,28096,32017,96024,416025,128029,224037,64038,7,43217664,389647960,11314393,46175325,11788062,285308319,111530341,81920141,7,28096,32017,96024,416025,128029,224037,64038,6,822382040,225263193,32391517,509903646,5178277,453962408,401408519,7,334784,768017,64024,640030,2880031,384037,1088039,1,258043294,761857038,7,194368,2240017,896022,1024025,128030,1280038,384039,7,292791296,1944230929,704246296,3723418073,4404174047,308792741,781008679,24166464,7,23744,169625,16029,12830,28835,38437,22440,7,171877312,14209238,25253209,398475678,533175647,85062758,163837735,70451721,7,69184,89624,396825,281630,192031,76837,140839,6,554904088,1540791129,566364575,280939939,62580005,76564519,54069391,7,21184,243224,499225,12829,89635,12837,115238,6,109150336,543065496,1310617881,327584669,751230494,309880229,54067344,7,21184,243224,499225,12829,89635,12837,115238,5,240064280,376042713,43722973,241917279,577171942,7209482,7,7104,46104,48665,12829,5155,12837,2598,4,180759192,244909529,845217757,54754408,761856081,7,194368,2240017,896022,1024025,128030,1280038,384039,5,417176657,897507993,222794918,128638759,533781992,159744146,7,53184,128022,224025,736030,608031,448038,320039,6,501581145,203136478,679226975,175492774,557111079,405741736,35225747,7,12736,128024,134425,166430,38431,70437,83239,5,366454806,414360089,280942175,22343590,324831911,35226132,7,12736,128024,134425,166430,38431,70437,83239,7,13342912,608680529,792848536,1666848985,1427301917,44735966,328350565,35225868,7,12736,128024,134425,166430,38431,70437,83239,6,89777944,97769630,9559907,122844069,47065382,54459367,307200533,7,47808,1056017,2208025,832030,624037,272039,400040,7,641355096,1831012953,1580949278,1057574367,391935523,401443941,336597287,307200269,7,47808,1056017,2208025,832030,624037,272039,400040,5,1051419352,1009207449,99111709,171559075,901166440,307200083,7,47808,1056017,2208025,832030,624037,272039,400040,7,84950720,181575062,75278552,448234270,185500831,21307107,346286823,24166915,7,23744,169625,16029,12830,28835,38437,22440,3,68875288,196335774,699236063,110593033,7,46528,416022,160024,608025,96031,96035,384039,2,42870873,111945373,457117962,7,909248,384017,947224,102435,102437,1062438,524839,3,86564438,107051224,44642525,0,0,8,5607896478,6351332888,47648900633,70229030489,19106395747,26542929510,1170065639,408631528,4,550608642,224977152,767614081,31247811,13,272823719,3301537304,20302165529,12499957286,4545041959,41071707688,31077987929,16151279199,20553365093,13082658664,1567246567,6213355752,1398110568,3,508212354,834480576,429905091,12,26084562328,41769723416,34163602969,9705960989,3679970846,1046812249,9969149544,9799047080,78536710120,263633253,6418655591,3534031336,3,425656834,1041817408,154686337,10,6232896936,23856735768,92004550169,31006094877,60968154713,17370895971,4392937062,19312756328,1974462374,3752110503,1,93927552,9,220984741,16278603176,30852142616,26758526489,22331049510,46866843176,8906667621,2186991207,1550031206,3,6453632,434935233,201924803,11,3328980391,26347922968,73398916633,85062202909,9121162782,26375693864,22065071705,213710437,20944328296,3550275815,7994947816,3,493947458,594808704,324865219,12,14811833763,50656805,12939613735,18237859368,28600043097,75374532191,12993754726,19723261543,10680706918,27770443623,23317235683,11063568936,2,71521346,495017539,8,3582121368,39459603998,7152879143,6711264857,5288048227,1565603747,20687468456,2850380199,2,1406465,3580611,11,9805555112,13153080856,48078358041,105367045661,2570827304,766125670,8894060135,9541973991,2428680423,720894184,3468933544,3,100727682,417159169,243579843,16,10677319062,10010232222,36581570072,88616093209,15091377701,10838640167,29057852968,69135562329,6188770917,2376062567,96154662504,35433785191,20033415070,5116684263,13482395880,30142503272,1,322140224,12,34628527512,2131629477,18254329382,58440820264,25650964057,18715559523,6640719461,16578705320,5984499686,40273680360,4093893095,955324904,2,302707394,180401089,11,3656091032,2007913893,7720625688,53452760601,25894245917,6011782687,42716628569,17286059622,22181668711,5728434087,5077821928,2,171389440,269895427,13,1490728357,9602753960,53065455128,49866827289,515839526,10759300648,19592296025,13198231133,2040555109,33974208479,752593127,5709080999,4205505000,2,482416960,302068611,18,14506173528,1364157848,3543774623,3714004389,3078112792,38227973657,21538899486,4837434919,28037797465,48001463903,341022309,1466062439,29731637085,3508340574,7770589151,146008422,1897585063,791247335,3,340187330,37202817,238433347,14,7622862238,21168555545,2101167654,256640551,6010299944,12016502361,2774632037,18721388136,10312923038,1013369063,2579544296,923621736,9959434663,17789221288,4,221517442,136995904,129697729,106978435]
private theorem ok_2 : checkLeafNats true 21578 G_11 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,0,0,3,94969331016851456574568,16885169063787385426961,58551530775478537346055,22,9600042,7,153152,1792017,832022,768025,64034,960038,384039,481356,7,11968,143384,284185,56355,2596,5157,61478,2496025,7,53184,128022,224025,736030,608031,448038,320039,163,2,88,94,69201,7,4416,23065,16670,7711,5797,8359,4520,149,1,95,2432098,7,119616,672017,32024,1312025,288037,64039,384040,198,2,89,93,33344050,7,1694912,4144017,7600030,1120034,1472036,2064037,112038,166,1,93,147,1,94,220165,7,8896,25625,15389,56351,15395,2597,66600,1152003,7,42944,64017,64022,128025,64029,384030,256040,1536006,7,49728,256022,320025,640029,64030,64031,64034,2400010,7,110464,344017,824022,576025,248034,120038,288039,1248009,7,78912,464022,32025,16030,176031,64038,224039,137669,7,448,59225,8029,6431,8035,12837,57640,460817,6,46016,96030,160031,6434,6436,51239,5376049,7,312192,144017,2048030,528035,600037,904039,712040,1484884,7,91328,633625,38429,12831,44834,83235,160037,2764900,7,172864,1203224,1190425,204829,204835,38436,281637,256012,6,15936,32022,32024,64025,32035,32038,26,1100627968,5622591512,4104503326,1364320290,1808060452,614174757,473874470,12548674654,4864697445,9836889190,34883139097,25496524318,2223486503,37191681576,2384959397,23688554408,2222741672,2429217064,1909954917,2266036582,204556647,7975389544,1299556774,9605622183,6076479912,507087335,2,224493568,109560705,38,4423936,7,4416,23065,16670,7711,5797,8359,4520,7,253880768,381542488,467736665,46586850,128204003,24100261,111381094,2134016065,7,1694912,4144017,7600030,1120034,1472036,2064037,112038,7,110012480,91684113,65059414,101677145,224438941,405684446,12583138,176947330,7,172864,1203224,1190425,204829,204835,38436,281637,7,184953728,104742673,287483993,292617245,541442526,199434149,21024102,30802947,7,11968,143384,284185,56355,2596,5157,61478,7,439117952,1160042329,1023897566,17209188,225982373,279121126,235479847,614400260,7,153152,1792017,832022,768025,64034,960038,384039,7,95672704,319987729,563585886,436587044,116431909,357978342,138570088,614404101,7,153152,1792017,832022,768025,64034,960038,384039,7,365790528,1445270429,716109086,718166948,175710629,61597542,660578920,159744262,7,53184,128022,224025,736030,608031,448038,320039,7,37679936,146397144,1440418142,957096991,316556069,517063334,1069704039,159746055,7,53184,128022,224025,736030,608031,448038,320039,7,433012544,451614169,2899222621,469788382,1049804900,12430885,1829114856,30801992,7,11968,143384,284185,56355,2596,5157,61478,7,141825088,438784152,1242633369,457862179,271966564,94488230,186935527,159748105,7,53184,128022,224025,736030,608031,448038,320039,7,519635776,149638813,1232040542,833525796,673354213,380045094,2628956392,155648258,7,119616,672017,32024,1312025,288037,64039,384040,7,171788032,102663825,376372950,730144984,409425177,275484514,103784102,344064129,7,312192,144017,2048030,528035,600037,904039,712040,7,270180544,297219985,176085977,419838494,4196770,18087141,28992103,30803978,7,11968,143384,284185,56355,2596,5157,61478,3,266824320,107336989,77441895,58327179,7,42944,81944,140825,89636,46117,107558,66599,2,24221791,150622376,58327308,7,42944,81944,140825,89636,46117,107558,66599,2,1423902,281906408,58982924,7,20032,128024,268825,51229,51235,38436,128037,7,164613248,44164945,170396697,496861982,148648420,20220069,26160488,58327117,7,42944,81944,140825,89636,46117,107558,66599,2,239166297,165336605,155648517,7,119616,672017,32024,1312025,288037,64039,384040,5,511867032,628398489,390391773,67522468,224911270,58982478,7,20032,128024,268825,51229,51235,38436,128037,7,9297728,493712664,373630174,48175204,104160293,176285478,83747943,58982543,7,20032,128024,268825,51229,51235,38436,128037,6,175793368,250564441,186699293,129072740,1936805,207024038,344064519,7,312192,144017,2048030,528035,600037,904039,712040,2,33231646,45376676,614401040,7,153152,1792017,832022,768025,64034,960038,384039,7,416739840,255686873,709231006,517377695,42144548,136131813,198433703,95027264,7,91328,633625,38429,12831,44834,83235,160037,7,136200448,369795352,786273246,182576163,136098789,3797927,182531560,4424201,7,4416,23065,16670,7711,5797,8359,4520,5,1537215001,255070819,230574309,218567910,527000744,30804113,7,11968,143384,284185,56355,2596,5157,61478,5,293657181,107210782,44191332,172230437,274043686,30802066,7,11968,143384,284185,56355,2596,5157,61478,6,19612672,642819288,1012879385,29761119,166633189,256632678,176947722,7,172864,1203224,1190425,204829,204835,38436,281637,4,55033112,222588569,952429405,24847141,614400083,7,153152,1792017,832022,768025,64034,960038,384039,6,267621265,491254552,1144084249,645364253,137691620,224638118,159744148,7,53184,128022,224025,736030,608031,448038,320039,6,425785561,46012254,48605023,73853669,136458662,239642215,76800149,7,27264,48017,264025,256030,192037,176039,200040,6,513558233,207130910,7151519,39595814,128571687,97589224,76800525,7,27264,48017,264025,256030,192037,176039,200040,6,1067251032,987976601,2058841117,519643486,280942308,184374373,76800270,7,27264,48017,264025,256030,192037,176039,200040,5,32830045,80095262,381863199,143123237,312466472,2457600523,7,377536,7552017,15936025,6144030,1600036,4608037,1024039,7,100813248,1133379225,950079134,253096419,404190885,113670950,597603880,2457600271,7,377536,7552017,15936025,6144030,1600036,4608037,1024039,4,13111512,561795929,99482653,219999461,2457600085,7,377536,7552017,15936025,6144030,1600036,4608037,1024039,7,51732544,117265297,427970009,117386398,88641638,224229607,55802792,95027715,7,91328,633625,38429,12831,44834,83235,160037,2,170512286,832794719,98305033,7,48192,64022,448025,64031,128038,192039,320040,3,863394137,342379293,79785189,457117962,7,909248,384017,947224,102435,102437,1062438,524839,1,87048488,0,0,14,33733269017,3264345637,3542398503,54394541657,1867212387,6169212517,30885832294,9226053534,15166207976,3934771431,1103370599,1331071398,382540264,1592523304,2,90786178,669720640,10,16001791526,14728885861,23487055464,3209475942,1546733480,29045864415,385284325,1228474725,2918627750,3278580200,2,245715712,700795841,11,14431180328,23575819869,1299818086,10292856741,5662111654,16011540454,2183846245,230287783,2443643304,4502862311,4892678632,1,757205760,10,7431611993,2156742245,9030194790,4399335271,8765114277,3038046118,626932006,3191634280,4083878310,7084505511,1,583193728,13,20316456486,11534464551,7354320485,8207312486,12678288999,27797595752,1835616102,5171378023,3009886439,3538729254,614058343,455969128,2518333862,2,30316992,983483457,8,3580438041,4581721637,7437358695,4564625383,442550629,6544574824,1189546406,613292520,2,434732032,1377761537,17,5382755877,84852282969,27272119903,27536221795,23901431397,28263032422,35647456872,3942549350,31783360359,8547989414,5167134691,33732282344,15641585891,7727560936,2722199909,68139368,15995755048,0,13,2958906910,6983411231,82080511577,54971463263,10467784293,20450248294,19751183975,7094883944,4409272229,4261996519,2555902312,7541864871,1923037672,0,11,20293371481,11963999839,5608666725,17224296038,2414552679,34581821032,9804724200,1251731687,3043989736,250296680,3485165990,1,644942337,15,40950150681,1840715301,11158746662,12649551399,80384980569,23145539173,40200193638,2220398438,14339569511,10801444766,6924277990,4972128487,7865211237,3914402150,831383911,1,96156544,11,1012667813,2939389480,19822536281,2072282719,8087918181,26541860456,431053029,269842790,2045958566,5980481959,170732008,0,13,24836957785,2208097891,9475917413,17015866982,13680375400,9085978471,1396762535,777123811,6352451560,885827811,1050388774,747370791,947812709,0,16,868832677,21133288985,17051694681,10462115421,312637029,4035008104,19275003807,1771476899,4678989733,854865832,19362478056,1429727592,1051699622,5339171239,2294467047,3885558248,1,683001920,16,1467131422,20947969567,54063396441,15543801439,4386154083,13595784805,20234446438,25565779560,9268172638,6468012005,2388195686,1326127464,3067709862,2008902055,2026383847,858835432,2,21105986,411333185,17,36467951129,18307683871,7092835878,45857289817,10802251363,16087967333,18885662310,18280330856,9787443039,749877477,248318246,3128027493,6559099238,8164669800,5956639142,7365700007,977402343,2,97423810,150810816]
private theorem ok_3 : checkLeafNats true 21578 G_12 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,0,4,88948850030367240930312,60525479447551032968245,69146062736096036439331,86564799882597154997340,22,384042,3,3904,128009,64017,4352076,7,59584,1536009,1280024,2496025,640035,64036,128037,384025,3,3904,128009,64013,163,2,88,94,8704081,7,485568,1536013,1920024,3264025,320036,384037,512038,149,1,95,3840098,7,238528,256017,1152024,704025,320036,384038,128039,6732870,7,33856,1510424,2176025,512035,12837,729638,844839,77664050,7,3605952,9440013,12784017,3072036,5184037,2928038,6960039,166,1,93,147,1,94,1152005,7,37824,256014,224022,288024,320031,32035,96038,384003,7,10304,48013,48017,112022,32024,64025,48038,2176006,7,89536,352022,96024,64029,160035,224038,256039,3072010,7,132544,1088009,192013,448017,384022,576025,192039,384009,6,17856,128009,64013,64022,128024,64025,197,3,88,89,95,107328017,7,10475712,18208013,416017,1056035,1440037,5952038,288039,104448049,7,5289024,21248013,5440017,24384024,1344036,7488037,3456038,1088084,7,67392,96014,352025,32031,32035,128037,64039,1346660,7,86464,619544,527385,84515,153637,2598,38439,576012,6,30784,192009,32022,64024,128025,96035,25,3058335744,11120521230,10277744658,6028169246,2605236260,2746757157,3292827686,4299801432,6614618979,5607646052,14065464209,26377122898,299451492,12858050085,3912680998,22609876519,1680533093,8673777255,311052515,1028786468,201103653,1971681638,4613368167,1783486886,2889497063,3,172853312,29755585,15690818,38,557056256,7,485568,1536013,1920024,3264025,320036,384037,512038,6,346953984,26408600,298658015,86105317,154367654,186294759,4970496065,7,3605952,9440013,12784017,3072036,5184037,2928038,6960039,7,216684288,449444237,478956305,261516822,478275928,591099545,145583654,86179970,7,86464,619544,527385,84515,153637,2598,38439,7,229230784,395410701,297081361,35341091,93368613,178679654,260128743,278529027,7,59584,1536009,1280024,2496025,640035,64036,128037,7,343536960,211240141,1246057230,76395556,97112357,444612198,242362023,24576260,3,3904,128009,64017,7,127061248,448023305,1077298898,273682136,1512449309,707163486,987604068,24580101,3,3904,128009,64017,7,580501120,396346253,317760337,972467096,641182813,250375523,835629412,24576262,3,3904,128009,64013,7,33149248,612485321,1533533645,1565490200,92864931,466169828,46072999,24578055,3,3904,128009,64013,7,562227328,28292173,514017105,459847640,47965405,141992869,242606950,278528072,7,59584,1536009,1280024,2496025,640035,64036,128037,6,914940184,984036121,232147235,299565860,30634021,54836967,24580105,3,3904,128009,64013,7,548373312,673437705,1490053965,519846926,2159057368,138266276,565988133,245760258,7,238528,256017,1152024,704025,320036,384038,128039,7,323034496,117873097,136987358,784240927,49790372,77247525,198415463,6684672129,7,5289024,21248013,5440017,24384024,1344036,7488037,3456038,7,308635520,221323597,38834137,1027070622,43458212,129246885,47511271,278530058,7,59584,1536009,1280024,2496025,640035,64036,128037,2,350421248,199560717,31948939,7,14656,99209,6413,144014,124824,86436,9637,1,211706278,31949068,7,14656,99209,6413,144014,124824,86436,9637,1,231562278,109773324,7,39616,268824,448025,76835,51236,256037,38439,7,67582912,589337037,118801489,480187032,56506915,97046757,24789094,31948877,7,14656,99209,6413,144014,124824,86436,9637,2,51681510,115802663,245760517,7,238528,256017,1152024,704025,320036,384038,128039,4,1779999704,1323489561,124240485,450772967,109772878,7,39616,268824,448025,76835,51236,256037,38439,7,21694400,123652497,193912472,96361625,77597220,33384998,18462887,109772943,7,39616,268824,448025,76835,51236,256037,38439,4,161898713,68035492,88565285,59964903,4970496528,7,3605952,9440013,12784017,3072036,5184037,2928038,6960039,1,103945766,6684672519,7,5289024,21248013,5440017,24384024,1344036,7488037,3456038,2,312495972,254838182,24577040,3,3904,128009,64017,7,450694784,882693005,1135321038,90230168,141256356,36702501,390452262,69632064,7,67392,96014,352025,32031,32035,128037,64039,7,211997120,783833293,801799448,266282915,25550565,171266086,20878055,557056521,7,485568,1536013,1920024,3264025,320036,384037,512038,3,2277174681,254533155,290692773,278530193,7,59584,1536009,1280024,2496025,640035,64036,128037,6,250458432,1065467017,191539801,134989092,475091877,47140519,278528146,7,59584,1536009,1280024,2496025,640035,64036,128037,6,282438601,288118168,736321945,110901923,137032933,73826919,86180362,7,86464,619544,527385,84515,153637,2598,38439,5,788543064,18292772,37589925,1441958,365626535,24576083,3,3904,128009,64017,6,391128137,574887512,876728921,85471139,195730660,97762919,24576148,3,3904,128009,64013,6,451113485,451409038,1307246232,1176350809,269944740,47605797,2785280149,7,540864,8448013,20352024,11968025,3392036,3200037,2816038,5,128379734,866477080,1294421529,4794846,90318183,2785280525,7,540864,8448013,20352024,11968025,3392036,3200037,2816038,6,169452754,934541144,848650909,356262814,110905635,80088229,2785280270,7,540864,8448013,20352024,11968025,3392036,3200037,2816038,6,414971800,265470814,21075940,179909221,78491622,64594215,6324224523,7,2191168,3136017,3904024,13888036,1088037,12160038,3328039,6,344303885,510208281,366105631,331762979,310505957,2338599,6324224271,7,2191168,3136017,3904024,13888036,1088037,12160038,3328039,6,332585752,257161433,76037540,57335909,338545638,161444647,6324224085,7,2191168,3136017,3904024,13888036,1088037,12160038,3328039,7,20032128,215569869,277214286,567039000,652142169,42092644,12778213,24577033,5,3904,128009,64013,192024,192025,1,65153637,638980362,7,1077952,5504009,384013,448017,2496024,192036,576037,2,386511000,76386855,0,0,12,29347603993,6824891941,9809102375,30136157785,14122153573,20094441063,3896178918,3650197798,893966693,1407281510,7537899879,1347250663,3,135574016,481388291,420403138,9,59994633752,22270756388,37105120807,7419733593,16101189221,1135253733,1046300966,1231886695,672881127,4,868424000,241744961,164932163,230151746,12,1873442215,99461215768,100494743065,3612808740,52323972647,26140071513,17940784743,2890668263,1411049765,14190886,729352549,10540915175,2,3349249,497127362,11,5938165157,1465816600,1974814233,1542768164,188692007,6517458521,1696687716,5182060133,1336051941,2784504038,1347336550,2,704171395,209618946,12,7080731237,101241533976,11933890073,21976417828,39946085927,7295661669,1698752740,1472964838,332917029,2036259175,2045696423,2450237927,2,684581635,208966722,14,132032927256,36514985497,22100268581,8454907430,78976628263,2592503395,3202569829,3999262949,2267343142,158509413,2636040550,989833575,1478896039,10343922151,2,78921921,108881730,4,135374372,7553906214,64822589017,2861766949,3,395651009,679367811,220244162,14,10290463576,4770858405,35981723166,955893284,356726309,72584238681,14126241375,18232149603,10214458981,6057813927,1590040549,753866980,1145424103,2262792550,1,524764289,13,14613316773,5133301157,85108176408,2480154148,2830820901,16356066854,77944047143,9317582435,1953470692,2968516838,307399015,9274956199,12387588583,2,577922304,449101314,11,7147415064,15090935334,56776513113,5706114661,6596429414,20930045543,6595639524,8595851557,1742948646,2230307173,6437783910,1,684687490,14,2617418648,57999119897,2680096291,9455265317,17608275545,5145015907,4912113253,4873938534,12170962919,1091139812,1953450213,11840051430,20339045,899201447,1,240265665,12,18829231640,3867194915,5109581349,21064152614,15712794151,19003377241,19314361955,1599198822,584141028,566495461,356981093,197679462,1,187103491,15,397128293,93053826584,137887381017,1967543843,28540790308,25477645863,52710745689,19887306340,577660517,23136958055,3329530086,425470244,425007397,3477707111,138443175,4,451029120,525472833,333459459,133178626,16,15461638745,4952986213,29086376857,658416806,1447466151,23449400862,1382573604,5819541029,12621170214,13524489767,72858125913,10664003172,14195041893,5787158758,2285168871,2028153124,4,432652992,22070401,346233603,235094978,18,5314765413,2436268903,7107986343,9004103078,41561466393,38646961695,738240035,4850779685,5233010214,43366843993,13061518947,5845325413,6937397222,5397133287,4335667430,3675207911,2022054181,824207717,2,671108417,321048642]
private theorem ok_4 : checkLeafNats true 21578 G_13 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,0,6,98167879843369900143629,112894968494009658432556,128463999000281715323972,62669879879299619220553,90410007836202134193342,149366760150833273932837,22,384042,3,3904,128009,64017,184396,7,1984,38409,64010,79385,23075,2597,15399,384025,3,3904,128009,64013,163,2,88,94,45312081,7,2869184,3968013,12352025,1600036,1152037,3456038,3200039,149,1,95,416098,7,24512,48010,32017,80024,64025,32036,48038,198,2,89,93,99072050,7,4462656,7600013,15872017,6960034,3936036,4032037,6144038,166,1,93,147,1,94,6144005,7,241984,1568022,160024,1088025,1056035,864038,768039,6336003,7,179904,592013,848017,1968022,960025,816038,192039,6912006,7,195648,1408010,1664022,320029,576034,320035,960038,768010,7,30528,256009,32013,128017,128022,192025,32034,1536009,7,81728,448009,64013,64017,384022,192025,192039,6144069,7,18752,544022,1184024,3136025,1056035,864038,768039,27340817,7,2667456,4601613,102417,57634,268835,345637,1536038,107328049,7,5808192,13504013,10400017,1632035,7104037,4320038,9312039,6016084,7,369728,64010,2496025,192034,384035,640037,64038,588900,7,36288,64010,217624,204825,38435,64037,12838,185612,7,9536,51209,25610,16022,32025,28835,6439,24,3362086912,829972489,1896644625,802865176,2238292004,3356504102,414187559,8291086930,4816388708,1838478179,503096164,3473326951,10784769122,1774687332,13593437287,1618859429,6440711705,7715657317,6340122597,48863398,1467832487,535701732,1308203303,1900013927,4,409264960,6496193,99677314,29669059,39,2899968256,7,2869184,3968013,12352025,1600036,1152037,3456038,3200039,7,301016576,782116170,207973145,192734243,12169253,384162534,77440295,6340608065,7,4462656,7600013,15872017,6960034,3936036,4032037,6144038,7,211937600,160904982,828091224,167969945,1010501022,35801444,85106215,37683330,7,36288,64010,217624,204825,38435,64037,12838,7,253493952,82503562,257031697,53480982,119609890,11996261,282703782,11797507,7,1984,38409,64010,79385,23075,2597,15399,7,616880640,14595405,53813585,1711036953,64589474,355532197,139322918,24576260,3,3904,128009,64017,7,77995136,768220553,333573773,558677201,233323298,280120356,174712485,24580101,3,3904,128009,64017,7,535621248,1393480266,171905233,204880802,316830372,196169061,3591270,24576262,3,3904,128009,64013,7,67927488,693235273,765767885,300083153,274240996,137985061,589639591,24578055,3,3904,128009,64013,7,538621440,664489482,496811409,395077656,158578660,83288741,565679846,11796552,7,1984,38409,64010,79385,23075,2597,15399,7,151426176,1434777802,1119970201,79697315,115221540,227342117,210668903,24580105,3,3904,128009,64013,7,660281472,831750413,1468681304,315012324,299494373,155768550,11422503,26624258,7,24512,48010,32017,80024,64025,32036,48038,7,283470720,254221322,286966614,183775768,196801762,38628389,126382182,6868992129,7,5808192,13504013,10400017,1632035,7104037,4320038,9312039,7,299966208,210568717,579886033,77118742,699483801,147046050,179271590,11798538,7,1984,38409,64010,79385,23075,2597,15399,6,386771776,296479697,289949602,20249315,514438885,294156263,294912139,7,151744,1536009,640010,448025,576036,256037,384039,2,59484901,295939878,294912268,7,151744,1536009,640010,448025,576036,256037,384039,2,37510371,36942502,24576524,4,8128,64010,64025,64037,7,219414733,305195217,330360153,275107422,179446436,218707302,126013287,294912077,7,151744,1536009,640010,448025,576036,256037,384039,1,15349541,26624517,7,24512,48010,32017,80024,64025,32036,48038,4,657642008,778052889,437736989,62985059,24576078,4,8128,64010,64025,64037,7,56930944,367746264,543778846,46006116,116119013,55011430,116761639,24576143,4,8128,64010,64025,64037,4,198174617,247319901,27403746,114735843,6340608528,7,4462656,7600013,15872017,6960034,3936036,4032037,6144038,2,344361438,108694439,6868992519,7,5808192,13504013,10400017,1632035,7104037,4320038,9312039,2,165860324,359093222,24577040,3,3904,128009,64017,7,534880000,291030413,243944913,643644441,335693348,394648934,71141671,385024064,7,369728,64010,2496025,192034,384035,640037,64038,7,228029440,318248973,207037457,194334806,198874659,109352486,196906983,2899968521,7,2869184,3968013,12352025,1600036,1152037,3456038,3200039,5,404434392,2433937433,311996067,195858725,48723302,11798673,7,1984,38409,64010,79385,23075,2597,15399,4,1512037449,636032281,39095844,15919975,11796626,7,1984,38409,64010,79385,23075,2597,15399,4,5522880,298164809,58894858,492787045,37683722,7,36288,64010,217624,204825,38435,64037,12838,3,820645789,1568421,4347174,24576083,3,3904,128009,64017,6,10734729,121459338,614869201,1020545176,1417171993,381401508,24576148,3,3904,128009,64013,5,938108553,629209241,3155619,160381220,454644839,2899968149,7,1286848,256013,2624025,3392036,1536037,4608038,6784039,4,201187928,376970009,175622630,63391783,2899968525,7,1286848,256013,2624025,3392036,1536037,4608038,6784039,3,502145688,1553091165,141365476,2899968270,7,1286848,256013,2624025,3392036,1536037,4608038,6784039,3,24345310,100430179,129371815,4255744523,7,1256896,4512010,2624017,1120034,9024036,544037,8960038,6,87674137,559452062,482085727,225289509,45701286,48610599,4255744271,7,1256896,4512010,2624017,1120034,9024036,544037,8960038,4,83149720,354457241,95110308,134125285,4255744085,7,1256896,4512010,2624017,1120034,9024036,544037,8960038,7,38237376,542728521,750270218,873193241,802153375,242238886,180006503,385024515,7,369728,64010,2496025,192034,384035,640037,64038,3,800081567,41828581,129541095,9217033,7,2752,40009,8017,16022,8024,64025,24039,4,360716633,125485859,131440613,189551206,24580362,7,43456,152009,16017,72024,24035,24036,24039,2,266463256,14770214,0,0,8,37774120473,50609096281,7362311779,252250340,10829015270,6697228582,2788899239,3605146087,3,397477378,183660931,566608836,13,16160142873,429332004,30391051865,27145979493,36901709414,2379261543,4480472999,9406420967,940775652,6318856421,15104239846,2214144294,2900044263,3,172822658,777438468,969135301,17,1923139096,24389760537,18933249629,6808221285,11728332390,11004827557,13551077348,1202854051,2352474339,1111316773,897755430,2249181479,1808484709,1212311910,5627513191,645740966,2558278119,2,790074562,2422019,9,4565714341,308278820,15697434201,5544351333,91928805,7625091302,1983662374,127879463,1416645031,1,843712644,12,859234918,480015205,7559345573,771757669,3213518439,2569107363,666609892,7827818726,609614055,671570214,414517607,223881703,4,782183873,40651714,667069124,822928389,9,27784979993,5176985125,3678328421,2771510887,2262591716,377477349,5348526311,6668323110,5803342247,4,1142724034,267157635,131281220,464571205,11,8721376803,60919256665,16799508067,339306086,15751231079,150734823,3279571175,1802242340,12642597,3628300646,9283303847,4,144380546,184549251,40511620,716817413,12,436897189,11175192094,405632546,107386405,119173494361,29585118819,15184303717,17545131623,1222748388,792021222,551430375,2248980839,3,170874115,88974532,30016645,9,4401001893,2801169957,9686988387,23668131431,838584548,8714057959,809056615,155961766,503540199,2,688634626,425316485,12,27420435993,16420345383,95161263705,21039388259,21426513511,4567275748,10576738535,7783643429,1415731494,92637542,1116293479,8416803239,3,732685059,182696836,40583685,11,3024045477,44933985817,249083429,5855729191,59033495129,17912145507,6493808229,7152068198,4275283559,7124588774,1566046503,1,581154371,12,8906749465,18195945049,11045983837,4720428643,6922274663,2402613159,2898450599,2485221605,6812010726,551094567,3891730790,10885560743,1,87777476,14,4594541989,27779769881,28063843929,39829694045,5120669286,1055180709,3609581541,1850697955,3211634918,896375078,2329159975,1996335462,447449447,1010350567,3,598040002,111083651,258706052,15,1097782117,2418546086,27381143070,2247411235,73719101017,2682275427,5349828196,8876746341,24481945191,1384863654,787290340,10395551974,2241403239,3200100774,304159207,4,251776322,308383747,84014404,256073349,17,396567397,5202691494,38739494425,18327950879,5448742435,14694602278,37286712921,13480867427,4532577893,1680291683,4305156069,468572388,6671816934,410585381,3378743591,1203071399,3844348391,2,553993859,443415940]
private theorem ok_5 : checkLeafNats true 21578 G_14 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,0,0,22,2944042,7,73152,296018,736024,280035,272037,72038,424040,979276,7,26432,73624,147231,16035,38437,236838,172839,4249625,7,75328,704013,140835,12836,217637,716838,153640,163,2,88,94,256081,7,12096,32013,128024,128025,32030,96031,32036,149,1,95,102498,6,5696,51224,38425,25629,25630,12836,198,2,89,93,2944050,7,148288,256013,128024,1152029,384030,256036,192040,166,1,93,147,1,94,588805,6,22848,204824,25625,384031,38437,25639,8195,7,320,2584,1049,541,3614,1055,549,230406,7,8384,76829,51230,25631,12835,12837,25639,476810,6,33024,46435,72037,4838,1639,56040,160009,6,10048,16013,32024,16031,16037,32038,197,3,88,89,95,384017,7,35904,48013,64024,32025,48030,80031,16036,256049,6,12096,32013,128024,32030,96031,32036,230484,6,12864,25624,12825,128031,25636,38439,230500,6,12864,140824,12825,128031,25636,38439,1958412,7,126784,12824,25631,300835,134437,339238,115239,28,43208704,924409869,6525538328,4182138905,2108817438,6855634975,2489974820,1021014861,1500017490,5316309848,1571095716,2432267813,1627010598,472401512,71792485,4147152806,726566824,5246134246,4682958823,200345827,418478308,1252772070,1739569445,423479653,878930278,6050871718,602847719,1535457832,0,40,16384256,7,12096,32013,128024,128025,32030,96031,32036,7,190916096,332311576,263863257,31110557,40292254,323042271,30930600,188416065,7,148288,256013,128024,1152029,384030,256036,192040,7,149886528,159833485,547750872,266926937,370445278,302657951,91995172,14745730,6,12864,140824,12825,128031,25636,38439,7,106308800,339685197,36584089,799954077,41494243,121891236,92856293,62669827,7,26432,73624,147231,16035,38437,236838,172839,7,229295488,366544013,473766552,331223577,230497758,133527071,221311332,188416260,7,73152,296018,736024,280035,272037,72038,424040,4,262019865,237635550,137442213,771091944,188420101,7,73152,296018,736024,280035,272037,72038,424040,5,271659968,82995277,214735704,171939673,425661668,271974662,7,75328,704013,140835,12836,217637,716838,153640,3,568769229,608342232,265494248,271976455,7,75328,704013,140835,12836,217637,716838,153640,7,378498048,1856902424,779838297,2966685,1556775839,29827811,594084580,62668872,7,26432,73624,147231,16035,38437,236838,172839,4,14235555,161418214,112387559,154312936,271978505,7,75328,704013,140835,12836,217637,716838,153640,7,302114176,883189400,1226167769,548747293,1718977695,503702692,581314982,6553858,6,5696,51224,38425,25629,25630,12836,7,182366592,421190680,455404697,183680221,716421727,160587495,86715112,16384129,6,12096,32013,128024,32030,96031,32036,7,156902208,414923096,288734425,125857245,585071198,109904863,30235301,62670858,7,26432,73624,147231,16035,38437,236838,172839,3,258795520,94404557,57258392,65536139,7,39872,64013,192024,32031,160036,224038,64039,4,137450200,11571737,649651807,44284005,65536268,7,39872,64013,192024,32031,160036,224038,64039,4,34330072,292066654,15670367,188924965,62259724,7,8896,441624,6429,697631,6435,192036,153639,7,162916928,320455245,679483800,44265177,242404510,226638175,310847396,65536077,7,39872,64013,192024,32031,160036,224038,64039,3,512513053,4978847,16772837,6554117,6,5696,51224,38425,25629,25630,12836,5,557146008,69770909,68253795,15516645,470654887,62259278,7,8896,441624,6429,697631,6435,192036,153639,5,223907480,198032473,107539359,114376356,116985638,62259343,7,8896,441624,6429,697631,6435,192036,153639,6,378131864,296085087,188861731,38038948,159667879,179924776,188416528,7,148288,256013,128024,1152029,384030,256036,192040,1,5412197,16384519,6,12096,32013,128024,32030,96031,32036,3,33272862,91352869,201858408,188417040,7,73152,296018,736024,280035,272037,72038,424040,7,268810112,1213449944,753030297,1385399007,66709859,351595364,494993830,14745664,6,12864,25624,12825,128031,25636,38439,7,117472256,612495448,190795673,1413464735,181054308,106118053,63729318,16384521,7,12096,32013,128024,128025,32030,96031,32036,4,491275993,14425951,154953894,89704231,62670993,7,26432,73624,147231,16035,38437,236838,172839,7,91897280,128938189,1328582872,1687142367,454236516,141817766,697242407,62668946,7,26432,73624,147231,16035,38437,236838,172839,4,117697699,104643237,275368422,48992616,14746122,6,12864,140824,12825,128031,25636,38439,5,46393368,422720477,59469797,49945255,71663272,188416083,7,73152,296018,736024,280035,272037,72038,424040,6,99113432,13784733,969571,68591269,118939431,254445992,271974548,7,75328,704013,140835,12836,217637,716838,153640,6,635458317,1632067544,793826457,778573535,309608548,332654630,12288149,7,192,24013,160024,80025,24030,104031,40036,6,9167629,682798808,503827865,291300574,8374431,188630820,12288525,7,192,24013,160024,80025,24030,104031,40036,7,97627200,1226504984,738048153,970974301,170815518,923667871,384962084,12288270,7,192,24013,160024,80025,24030,104031,40036,5,365593368,114289817,666846687,63208164,438577126,3932683,7,576,20504,17945,15389,15390,10271,12836,7,140436416,277842957,954886232,733354329,1195538719,219614372,98862630,3932431,7,576,20504,17945,15389,15390,10271,12836,4,23089247,41576291,85528551,238591656,3932245,7,576,20504,17945,15389,15390,10271,12836,3,17478872,338078809,122918568,14746115,6,12864,25624,12825,128031,25636,38439,3,128778200,266872543,17591013,802817033,7,262592,1664013,5120024,5056025,192036,640037,2304038,2,132833119,66740519,188420362,7,364544,312018,736024,136035,48037,792038,248040,1,255264728,188420369,7,73152,296018,736024,280035,272037,72038,424040,5,100189568,858482392,105507422,1012385759,62712420,0,0,14,12250367512,8191108643,2099906086,17461306919,5837395551,5101598307,3164034920,493013221,5897124071,3242088680,938252645,1001691494,6929451495,456198696,0,12,5148489240,10646459941,4613428775,12529059368,16716150632,2538227941,989038823,3465062758,3467569512,7652379046,2441976295,4678847016,0,17,24959108632,1654814233,12357502501,16779093542,19326318119,11356382760,25993893725,8967731043,10520754021,12535887719,1055791331,4873832677,3185142117,2655807847,6073530790,5229730279,452287016,0,14,17997887000,3506112029,7588537891,4149835301,20344567335,5483451944,635578597,4706539751,731167077,804030822,3848845672,1466575272,7998540263,2925443624,0,14,8385725976,831272477,2883642917,2448082471,16101844520,3126929253,659282147,137222373,2442856679,3163355368,335964517,11468626342,3996588456,1548085736,0,13,10801038872,30102079005,137725477,11210552871,9484015193,16384296797,11388028775,848689379,3181496549,210045160,4798695784,214890918,9501469159,0,12,3427246951,19349026328,13041100318,26267317791,17284388392,20300686943,8339028195,4002433253,3259914597,9184528807,934185448,8410446376,0,10,12087109144,10434487839,7106442787,5009122855,22002206310,65652963,196188453,337582440,6411569574,54155816,0,18,13026297368,57139373597,3203139107,459195941,7609701927,11041453608,16249443942,2209888101,658077923,622868711,2895939816,2788546854,775182695,253913448,23127488934,3439426023,4991900136,1365518888,0,14,14158194200,17250334247,15088178777,9072682853,4500027240,4948531109,3578104035,1268213989,3702388966,3035674981,7543208358,4410984871,6750931431,1423723048,0,10,2871637528,4574836261,10178577958,13520295464,515610853,3388160232,164288869,14599715238,1002056103,7952202152,0,13,6371087901,7661860387,1509938725,1679844903,2273572451,12803253863,800401640,422123877,1655613798,5566929319,10225080744,1651431911,862337576,0,18,20329530904,1640834595,5184128549,9504708134,22269904423,9737836072,2826708582,2256807779,4745631711,3768740071,1595988200,2130901350,1956243815,3191142760,4370119078,7237372391,3894594024,3431442984,0,18,9392612894,2829514275,1144862245,2311226920,12314564185,1713596006,16723081053,5164754792,687298792,419645733,2044668262,372353383,3515165032,3814439334,2493929895,166648295,852974056,5273901608,0,20,732930917,11354367519,234571299,4245857829,6158083623,3898828328,800810597,1064515493,9964013543,1396779235,1933461734,3697440999,1907189992,146090341,2767829352,14548466086,1094416807,6319241640,4192045543,3437230632,0]
private theorem ok_6 : checkLeafNats true 21578 G_19 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,0,0,22,49856042,7,1228096,1856020,8608024,2656036,2400037,3520038,5184041,7628876,6,224448,192035,166437,1664038,1190439,294440,25856025,7,441024,4368013,272034,288036,960037,4736038,640041,163,2,88,94,3328081,7,166464,128013,896024,704025,1280030,1088036,1152040,149,1,95,70498,6,3904,41624,38430,9636,12839,3240,1862,6,280,285,734,95,487,104,1024050,6,51264,64020,320029,128030,64031,128036,166,1,93,147,1,94,89605,6,4032,6424,6429,6430,12831,12840,281603,6,11456,76824,153630,12837,12839,12840,1036806,7,36928,358429,166430,64034,38437,70439,70440,25856010,7,1736768,176013,816034,864036,2880037,1280038,1920041,2803209,7,177216,243213,70420,364824,230437,556838,115240,197,3,88,89,95,640017,7,60352,64013,64024,128030,64031,64036,64040,256049,6,12096,32013,128024,32030,96031,32036,128084,7,6976,12829,6430,44831,25636,19239,19240,84580,7,4416,24344,28189,5150,29476,6439,33320,3814412,6,247744,588835,256037,652838,217639,12840,27,2662481951,260509731,1247764516,691503145,1816150878,2167481193,136037652,1500149016,1081582885,10153072158,1855297062,11818362717,2377201511,1894774632,638502885,560097443,1652308132,1919551655,3031128294,1017379109,523909416,1010960681,702302569,797460902,968260007,5452990888,2325043625,0,40,212992256,7,166464,128013,896024,704025,1280030,1088036,1152040,7,174635136,306908888,189013789,333766366,445675551,28622759,20308904,65536065,6,51264,64020,320029,128030,64031,128036,7,108869504,393176349,271596446,24098466,91524068,86478181,30052071,5406850,7,4416,24344,28189,5150,29476,6439,33320,7,158247296,99015705,178186461,102401118,195991778,23499941,83804200,488244227,6,224448,192035,166437,1664038,1190439,294440,7,280942400,464098189,703847768,277296158,401079711,226794404,82836456,3190784260,7,1228096,1856020,8608024,2656036,2400037,3520038,5184041,4,68708829,736400862,143944421,126976039,3190788101,7,1228096,1856020,8608024,2656036,2400037,3520038,5184041,6,243118208,182236109,67536162,28770915,169383782,64925288,1654784262,7,441024,4368013,272034,288036,960037,4736038,640041,6,627913229,951668248,151805017,270534436,84345574,81434472,1654786055,7,441024,4368013,272034,288036,960037,4736038,640041,7,346451456,22461652,817368664,206257821,576584478,432925343,465812388,488243272,6,224448,192035,166437,1664038,1190439,294440,4,183324760,146179683,64395748,206625703,1654788105,7,441024,4368013,272034,288036,960037,4736038,640041,7,385062528,164066189,455821016,69826777,900922724,81403366,780481064,4505858,6,3904,41624,38430,9636,12839,3240,7,136820864,90042776,361612957,140585950,45478884,29903973,8561513,16384129,6,12096,32013,128024,32030,96031,32036,7,192134016,39359181,231172312,503032734,27020453,25407336,1725993,488245258,6,224448,192035,166437,1664038,1190439,294440,1,282185856,5898379,6,3904,10264,2585,17956,20518,5160,2,86943519,255613160,5898508,6,3904,10264,2585,17956,20518,5160,4,23537949,440901790,87774501,25916841,819724,4,64,6429,6436,6440,7,142350656,266165325,893705560,15988313,545479582,337961887,367842148,5898317,6,3904,10264,2585,17956,20518,5160,3,401521117,242769118,156585127,4506117,6,3904,41624,38430,9636,12839,3240,5,301706264,188108893,251799975,45910056,27149033,819278,4,64,6429,6436,6440,5,21117592,24192419,226087268,31208678,275819240,819343,4,64,6429,6436,6440,4,212452376,364265501,74977315,137073444,65536528,6,51264,64020,320029,128030,64031,128036,1,136035,16384519,6,12096,32013,128024,32030,96031,32036,4,135328472,93353694,8617573,77428969,3190785040,7,1228096,1856020,8608024,2656036,2400037,3520038,5184041,7,223414272,385351757,1103876184,1011755615,327047332,529239078,73610601,8192064,7,6976,12829,6430,44831,25636,19239,19240,7,127645568,117551903,25886242,76406691,52581,184855590,60400679,212992521,7,166464,128013,896024,704025,1280030,1088036,1152040,3,192775076,158895911,461412520,488245393,6,224448,192035,166437,1664038,1190439,294440,7,72001920,13996109,234060312,122507677,72764323,766482212,492482024,488243346,6,224448,192035,166437,1664038,1190439,294440,6,22370978,257939747,13064997,79284646,310058215,86394344,5407242,7,4416,24344,28189,5150,29476,6439,33320,4,48145880,114343133,174587687,131625577,3190784083,7,1228096,1856020,8608024,2656036,2400037,3520038,5184041,5,164950680,181421604,68918629,177973287,27080361,1654784148,7,441024,4368013,272034,288036,960037,4736038,640041,6,216288653,212336024,285148889,258592740,269571110,88605928,819349,5,64,6424,6430,6436,6440,6,3670989,346722456,300395801,72800734,54884452,791781,819725,5,64,6424,6430,6436,6440,7,101845248,797010136,826779997,669020446,627572004,182539687,348287144,819470,5,64,6424,6430,6436,6440,5,292508312,168740319,256687268,162024934,285121832,13517323,7,1728,64024,35229,102430,60836,22439,32040,7,189072448,175634253,385855704,33221597,424575396,1301990,377498088,13517071,7,1728,64024,35229,102430,60836,22439,32040,4,45553053,39610595,93773284,191534247,13516885,7,1728,64024,35229,102430,60836,22439,32040,3,223614541,520306009,109720484,8192515,7,6976,12829,6430,44831,25636,19239,19240,2,44819685,12832104,802817033,7,262592,1664013,5120024,5056025,192036,640037,2304038,2,16602461,148970535,4112388362,7,7904576,2496020,13888024,192035,2560036,18944038,3456041,1,316812824,3190788369,7,1228096,1856020,8608024,2656036,2400037,3520038,5184041,4,85616320,1061883416,286481442,345365604,0,0,13,863344163,14819304999,1407497769,5195150947,3193554534,6493391079,686246181,2564516136,1179773225,740604261,2281507239,12260256231,2416941544,0,13,3164657176,9190778405,19135157799,16953099817,1660548707,8161826406,18786216,1048831976,762267945,3208513958,6225242601,2099927592,2588834409,0,18,8794699288,2268476965,24352519718,11691259431,1270494761,13494708071,21222774633,2686584745,2611124191,3901143332,2325993766,747034981,221878631,1983240553,9973922214,3089369575,1527142888,2149530153,0,14,9593628184,8689645095,1168868905,3871753827,4204299881,7746217951,1708885992,446560488,785668389,478177574,9029928,2492148070,6415436263,1900370408,0,12,7789966872,15418279463,6935406121,2226247267,9494984296,6743693606,2487064873,512719209,15786510758,2779007465,400788008,1573517929,0,14,16236283416,25007113757,5953599015,1578092393,2226636713,6449846248,556165349,1958689061,3043105064,809408871,4346804646,4922247655,1564285417,2386885225,0,14,2668537375,15803242020,19792496217,3432306663,118626537,2557102372,2215196967,1577720165,2615634278,1990867367,2264828328,6250646056,2297797161,1258474089,0,11,395769373,4638406174,1833973279,87840741,1115605221,1050978535,1880533285,11057023398,1100167656,1918806568,466909801,0,13,9510635032,44077254173,1749923429,21087762022,85419624,192260005,5668239334,759265573,1263823142,26313656742,2734184935,1599253032,2270079593,0,20,25342055960,24553674276,6480680485,4619015719,2196899369,3783722600,4334303134,6980286373,11883067622,3560065316,314009894,3509483815,1653627237,1071458665,1307617702,6937532839,1589619113,3029195239,9914921,1694374505,0,13,9019221528,1562965541,118511142,109708840,7560193577,14942975592,367868133,6747855142,129960232,682453350,10452933030,1331358183,1113111016,0,13,2551494179,2226202152,2256209449,1150355366,564451559,1143929125,1789806886,14874921,543111525,1440237926,6473808359,3213740584,277936745,0,18,14253463064,769725987,4767512102,12452591143,2237150760,2006730281,4578797470,992807143,1768995049,3457337639,1520867624,1045317929,939227494,6429886886,467204520,5421488615,5161884137,955751017,0,17,5430335006,681293351,2972923433,8090310233,1193809509,10627171942,6354409064,7578699687,6426224553,2286532584,2232715557,3445848359,3337816422,7209879974,7169468840,1030994472,739879529,0,19,1596797801,3038324259,536614437,16029224,6435350376,106198949,2503690215,690276579,2677926116,6626490598,3089205479,3421325544,13020227879,1814206760,1764223273,528230757,7230220710,212572647,13431302632,0]
private theorem ok_7 : checkLeafNats true 21578 G_21 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,0,0,22,4096042,7,61504,768017,64034,64035,64036,192037,768038,7628876,6,224448,192035,166437,1664038,1190439,294440,12096025,7,189504,1688013,320020,312034,48036,480037,2496038,163,2,88,94,49792081,7,3323712,384017,7296030,2624036,832037,64039,8064041,149,1,95,6656098,7,328256,2112017,288030,64034,32036,864039,1248041,1281606,7,32337,358365,321054,30245,266087,36136,67177,11520050,7,476352,1088017,1088020,2688029,960034,768036,1152041,166,1,93,147,1,94,7168005,7,315072,192020,960029,128030,576031,1152040,128041,73600003,7,2554432,11904017,25728030,3520037,1984039,7744040,4992041,1036806,7,36928,358429,166430,64034,38437,70439,70440,4096010,7,250048,256017,192034,192035,192036,576037,256038,9952009,7,625984,944020,304024,768037,2464038,688040,304041,1280069,7,5696,112017,80029,64030,112039,192040,176041,896017,7,86208,48013,64020,32030,96031,16034,64041,1443889,7,63168,148497,232980,130584,207395,61476,322601,2905684,7,166464,384029,256034,166435,121636,249639,473641,4006500,7,246976,1235224,896029,345635,262436,390439,550441,3814412,6,247744,588835,256037,652838,217639,12840,28,852426752,4666556440,4142927897,9796771869,2235682851,3884556324,3316604969,425272141,794661721,1105384293,816186466,1348953189,432542824,1062467109,3412449127,4561536872,3917768616,1945679845,1203058852,3734538406,2273454247,741611689,243554597,1665829222,10692417958,1622854055,2272098728,1317222825,0,41,3186688256,7,3323712,384017,7296030,2624036,832037,64039,8064041,7,270440448,1278672669,99202979,149513252,19623398,49012327,300889513,737280065,7,476352,1088017,1088020,2688029,960034,768036,1152041,7,108763648,57531025,319709405,423350430,16909028,247618471,92083241,256409730,7,246976,1235224,896029,345635,262436,390439,550441,7,223026688,558423645,259420126,29455586,38376612,53609895,76371753,488244227,6,224448,192035,166437,1664038,1190439,294440,7,387389312,606919245,488750744,947081309,63524195,132784932,345436265,262144260,7,61504,768017,64034,64035,64036,192037,768038,4,86551373,183605521,191698850,20469285,262148101,7,61504,768017,64034,64035,64036,192037,768038,4,209866880,155408344,213878758,210329512,774144262,7,189504,1688013,320020,312034,48036,480037,2496038,6,364776461,885949458,761370008,183297380,28999142,522648681,774146055,7,189504,1688013,320020,312034,48036,480037,2496038,7,454695680,160215444,320169048,1558398173,541095716,171260710,265948521,488243272,6,224448,192035,166437,1664038,1190439,294440,7,60898304,749673496,277233443,181601444,134521126,308072999,55125353,774148105,7,189504,1688013,320020,312034,48036,480037,2496038,7,511148800,165590925,958237976,557707229,458411614,374306532,656662185,425984258,7,328256,2112017,288030,64034,32036,864039,1248041,7,156119296,593104797,33289758,50415394,48434212,146309607,69124201,92405889,7,63168,148497,232980,130584,207395,61476,322601,7,260401152,282773905,232895901,393205790,30227751,3541224,173245353,488245258,6,224448,192035,166437,1664038,1190439,294440,3,249886016,15630309,3209000,876544139,7,598336,1344024,38435,2073636,3251238,166439,307241,1,144758440,876544268,7,598336,1344024,38435,2073636,3251238,166439,307241,2,183152222,119234021,64102924,7,15424,94424,307229,132835,147236,48039,174441,7,111484224,392217421,570937105,129932702,28450403,141982948,242021481,876544077,7,598336,1344024,38435,2073636,3251238,166439,307241,1,542187741,425984517,7,328256,2112017,288030,64034,32036,864039,1248041,3,199340376,276985181,186508135,64102478,7,15424,94424,307229,132835,147236,48039,174441,6,8561684,534311384,197764703,233831843,139552612,49400873,64102543,7,15424,94424,307229,132835,147236,48039,174441,4,7982680,219732253,146111012,75567079,737280528,7,476352,1088017,1088020,2688029,960034,768036,1152041,2,34644127,34623011,92406279,7,63168,148497,232980,130584,207395,61476,322601,4,281203096,153185629,18361758,132429860,262145040,7,61504,768017,64034,64035,64036,192037,768038,7,156783296,288877133,1105871825,217043555,500839142,167044328,609093033,185958464,7,166464,384029,256034,166435,121636,249639,473641,7,105417152,66688610,54831395,222079206,39674663,176992296,70013289,3186688521,7,3323712,384017,7296030,2624036,832037,64039,8064041,5,180129443,241490662,394565415,74551912,432631529,488245393,6,224448,192035,166437,1664038,1190439,294440,7,58634880,820711133,220987618,359729508,338149478,26317351,404511017,488243346,6,224448,192035,166437,1664038,1190439,294440,4,66683544,103949411,358577894,312286311,256410122,7,246976,1235224,896029,345635,262436,390439,550441,3,251945304,239059997,362299751,262144083,7,61504,768017,64034,64035,64036,192037,768038,5,724121752,799152477,330322020,154404837,139526183,774144148,7,189504,1688013,320020,312034,48036,480037,2496038,4,74579533,229996836,676121702,36679081,385024149,7,81216,832017,320020,576024,384035,448036,1600041,3,252597017,111276894,132884073,385024525,7,81216,832017,320020,576024,384035,448036,1600041,7,583711313,114174488,1147503901,691423198,150735460,338509863,473661097,385024270,7,81216,832017,320020,576024,384035,448036,1600041,5,229117528,149329955,16332900,130722406,76769641,19612171,7,88657,5981,10654,32034,20004,18023,72681,7,220910720,133241489,661919071,19587170,46263716,7704165,270803814,19611919,7,88657,5981,10654,32034,20004,18023,72681,4,56837155,164483364,29451621,139388199,19611733,7,88657,5981,10654,32034,20004,18023,72681,5,29104845,241986468,141028197,172420006,236657513,185958915,7,166464,384029,256034,166435,121636,249639,473641,2,200400478,3119331,657818633,7,330944,1529624,384036,1280037,1900838,32039,1337641,4,261908061,46929118,3239141,152153959,720900362,7,1333568,1152017,192020,1216024,192035,256036,3968038,3,83074776,22922589,48935976,262148369,7,61504,768017,64034,64035,64036,192037,768038,6,169817408,302333341,315193572,150308262,211323559,182521321,12288,1,95,1,55897176,0,0,12,12189750823,11304630174,1348540645,6373492967,7448602857,2570713381,2338416997,2559695270,4239071655,2185812392,14809315815,1369770537,0,17,1438549528,8044807716,4759885349,11822159399,2560825188,3631335271,16035018729,5151353059,5823699173,8644733158,1030027495,96610600,1951078758,3336444265,81013160,3944155623,3872062057,0,15,25739081240,492197411,10067342886,10157020711,12515321693,32102864743,2383841572,458909993,1725495653,2021071207,447031657,3900602790,4695189929,527706599,3383569001,0,13,4014491173,12427130407,3168737247,777570281,675989733,4010166503,2573048040,4063221993,1673709861,593496358,414755175,8048785895,1332918889,0,14,15116031512,11853133348,8890709541,7630403111,4447414185,4922296297,2310617382,2511632680,1124718889,1447024999,1004796265,22902708646,10625440167,194660969,0,11,6658614808,26737395229,5947352615,30167758685,5112613097,1704126757,1300003111,1717758311,2614794662,4316928487,4557638249,0,16,20067722776,663238173,6092772969,9990723494,5896964325,9521662184,2943629604,2287327527,4467091813,5313083750,1836685671,6414932329,11865438631,2104199655,642374121,6799612521,0,15,10554615326,518452770,3026122277,1546598629,664692966,1179322600,3880429801,1392859429,238037351,878487913,7940749734,1768368551,4102076840,3385817513,2284308969,0,15,53563880989,2415662622,4206229028,3510146662,624261097,176462052,563792101,4857518313,1592957220,2148510055,1256200552,3343903081,16223320486,2255706535,7929735785,0,16,21298808344,10326230564,2186577445,379262953,380672228,14610127078,5072369895,65595684,2855520551,2592766309,2809084264,5640755623,2115914215,5444102633,724634153,5156387433,0,11,11445138980,3948860965,2256705764,4199475431,1371420965,2567035174,491792745,9378748838,7912040935,4046899688,9107233257,0,13,4486051363,2258138661,561531108,2011093225,1758996772,3846351142,465422693,1985374566,2022988135,3071511015,2065566185,915782185,2216594025,0,17,15789377048,619992611,1521268261,24098965031,9286182749,1632495463,9923938206,7273506729,8043661543,416012581,1672362278,4794329383,162953513,11770730918,4675991977,8310921703,118880873,0,18,1244091239,190232094,683959843,3867358757,50699855709,6981494759,268962021,5577980137,6270949671,828967270,2104084839,489220456,2924214633,6027184550,769030567,5067606441,1498884585,6201916009,0,17,3729737251,505620004,236439078,3378726757,10488047591,1313126627,1204156644,6488631526,1144473833,780990756,8031021350,14510439,278612329,18155649446,7492016551,44091881,365623849,0]
private theorem ok_8 : checkLeafNats true 21578 G_22 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,0,0,1,95597884911297622117391,22,3801642,6,97472,1875224,160036,275237,192039,563240,678476,7,15552,217624,377625,140835,12837,12838,57641,2470425,7,61504,873631,160037,147238,211239,16040,313641,163,2,88,94,460881,6,25536,179224,320025,204831,64036,76839,149,1,95,102498,6,5696,51224,38425,25629,25630,12836,198,2,89,93,1561650,6,85696,512029,268830,204836,89639,12840,166,1,93,147,1,94,230405,7,8768,83224,38425,6429,134431,6435,12837,8195,7,320,2584,1049,541,3614,1055,549,246406,7,8704,67225,108829,36830,22435,9637,1640,7603210,6,521792,1510424,64036,870437,76839,985640,1177609,7,80064,153624,166425,140831,102437,294438,128039,197,3,88,89,95,115217,6,11712,6424,32025,32031,6436,19239,460849,6,25536,179224,89625,204831,64036,76839,76884,7,3648,22424,44825,9629,35231,9635,12836,76900,7,3648,60824,44825,9629,35231,9635,12836,135692,7,8512,16664,26905,30755,8997,8998,6441,26,2289094680,6719496217,2088083487,1291989027,1003155492,22762370589,22337881631,1263801892,21081761318,2614654503,6224934440,173684318,7367353958,7467198056,2077423523,18582296543,13398902758,962480356,769517797,3856009448,1463265573,1813014823,2388097320,2569066918,1097292199,5300427177,0,38,29491456,6,25536,179224,320025,204831,64036,76839,7,196559424,531990936,430477593,583113247,95634019,49513252,242952934,99942465,6,85696,512029,268830,204836,89639,12840,7,123847872,196016600,386899545,511023774,271694495,81001700,244975782,4915330,7,3648,60824,44825,9629,35231,9635,12836,7,125360896,130565661,235607071,80902755,66595365,78267879,8846248,43418627,7,15552,217624,377625,140835,12837,12838,57641,7,329795456,868305240,922231449,1250569055,312383140,293952358,278594023,243302660,6,97472,1875224,160036,275237,192039,563240,5,318284824,132128420,56345509,262136231,231652264,243306501,6,97472,1875224,160036,275237,192039,563240,7,260260928,1492668952,469277849,1098637215,209909987,302636644,198278054,158105862,7,61504,873631,160037,147238,211239,16040,313641,3,101131416,210971111,188064105,158107655,7,61504,873631,160037,147238,211239,16040,313641,7,393809344,1471111960,1382632665,58378333,1862669471,756478052,210826023,43417672,7,15552,217624,377625,140835,12837,12838,57641,7,44404736,677037080,439095641,306633443,231492132,12743973,608191462,158109705,7,61504,873631,160037,147238,211239,16040,313641,7,297660864,2087336664,2696347417,738510621,1387273759,539275107,572731684,6553858,6,5696,51224,38425,25629,25630,12836,7,167941568,214545112,1193388697,629256029,55224607,242393635,120795300,29491329,6,25536,179224,89625,204831,64036,76839,7,171712192,263654488,396169561,563810525,131896926,162468703,93291301,43419658,7,15552,217624,377625,140835,12837,12838,57641,3,260215424,1187487133,106205220,9830539,6,6336,25624,12825,12831,25636,38438,3,107305945,383431263,7242853,9830668,6,6336,25624,12825,12831,25636,38438,3,34261081,168254885,121094247,3277324,7,64,32024,25625,6429,32031,6435,12836,7,181412352,403584728,15964249,540831838,413031199,314562724,116487335,9830477,6,6336,25624,12825,12831,25636,38438,2,453323485,32549477,6554117,6,5696,51224,38425,25629,25630,12836,4,296266072,14396441,88288989,19485221,3276878,7,64,32024,25625,6429,32031,6435,12836,6,569071512,170764121,684145951,46540964,165751270,113182057,3276943,7,64,32024,25625,6429,32031,6435,12836,6,602861976,183268249,15979293,116830819,188562788,125379944,99942928,6,85696,512029,268830,204836,89639,12840,2,37423391,293783207,29491719,6,25536,179224,89625,204831,64036,76839,6,682861144,227983197,118006948,119085093,212906599,147086888,243303440,6,97472,1875224,160036,275237,192039,563240,7,388830656,1066530648,1321616793,505473757,1126610079,541784676,161231782,4915264,7,3648,22424,44825,9629,35231,9635,12836,7,94321024,503714393,635918877,448541727,36164453,94537190,13864680,29491721,6,25536,179224,320025,204831,64036,76839,3,99375711,35612133,166529318,43419793,7,15552,217624,377625,140835,12837,12838,57641,5,947153048,2424086745,1034656991,182354979,508792804,43417746,7,15552,217624,377625,140835,12837,12838,57641,6,702046360,446536291,40865381,73925862,172180199,144450216,4915722,7,3648,60824,44825,9629,35231,9635,12836,3,274270296,349890013,48967141,243302483,6,97472,1875224,160036,275237,192039,563240,7,66616000,182304792,656065945,801810333,12428323,584166692,235575205,158105748,7,61504,873631,160037,147238,211239,16040,313641,7,15642368,1670469976,1961708953,1985133727,305958564,619335463,487964841,14745749,6,2112,166424,140825,140831,51236,38439,4,469394200,694157337,171125988,328223591,14746125,6,2112,166424,140825,140831,51236,38439,7,69131776,1430946136,1868425305,1395632541,52720222,1198878623,435613988,14745870,6,2112,166424,140825,140831,51236,38439,5,230952344,409865823,60141667,117473252,180405414,3932683,7,576,20504,17945,15389,15390,10271,12836,7,134822976,730387608,1417865753,497647389,1532583455,263933220,436871206,3932431,7,576,20504,17945,15389,15390,10271,12836,3,9286424,75461283,196402596,3932245,7,576,20504,17945,15389,15390,10271,12836,6,439191704,139157209,18405085,293917534,127419684,80278821,4915715,7,3648,22424,44825,9629,35231,9635,12836,1,66565159,224461833,7,101184,1049624,2060825,89637,819238,512039,38441,3,271599257,319140445,39207400,0,0,9,7762372131,13576152675,10148144742,4964066919,12435842983,319687013,4739090919,803514920,267360809,1,405814784,14,43434919449,344163876,1695086120,31794729,1420998233,73997215327,12441815007,1852332259,519403749,173148392,2607384937,2245130727,3369650665,516889128,1,579693888,12,33494836760,4861589029,2462152233,228451944,2611586665,13613512547,6739359589,1461999848,1613523301,2444986793,5212547559,10355423721,0,14,27793311256,21533177369,9743787560,690312745,14378464867,3585390182,7739958887,5757859433,1124808679,977324325,2250164585,14720784871,2715535848,2603829865,0,16,41478002200,6379611685,13338625576,7375537705,21456254553,5412558431,25997805159,4254893925,395704548,1621977320,1110943977,102385957,2380110119,1196456296,5126351273,399506025,1,30858048,12,23559988761,47478228509,1810224680,6819378791,333293411,864655587,494090533,2008791400,438634857,14087858663,3372567017,1272019561,1,191081408,19,16420595239,71653107289,35786712678,38972868199,27075524457,57079721,7768827875,4572559587,3320424677,1385838823,2549676324,6265948457,1593182565,951232871,1242859880,1996958057,1534126568,1120881192,380172841,1,127186176,13,1370617369,1505531429,9442395687,4360312360,14628058723,12074288742,17857365609,693061609,47470821,1043302631,353970469,3788397032,3471829481,1,319970368,14,22686680600,10458314269,788227620,10359510567,16105817640,5483071079,17138984807,1048328165,15316064231,1611294952,5499275497,79399271,790596137,2481244777,1,154609600,14,2960942616,987936292,3968259625,26652178009,8520410981,9738364775,3003803559,9698318313,1853102307,1244440808,4381272421,7205259623,9010518503,2243656168,1,140103680,9,1230448163,940889640,6524749353,1621838052,3524213031,2677512551,5888514473,1926007273,372673129,0,11,3693872676,220542565,321931173,2467457319,166709545,395127141,649255271,816081256,10490411495,5813926376,6678321705,0,18,21217953304,6011438629,10495333927,7499875881,23377028697,13525702239,10883335782,32758322791,3239384931,4614084583,342522084,1456888101,4122786087,79989093,1238157672,10854963687,3258026473,2669587049,0,15,2639119901,1253103141,108062247,4895147560,23401948767,6395459173,900687462,3184535143,4805257183,2077190115,1388910823,1841297701,8165737,2973383209,2481105513,1,328388608,20,193254948,344462885,4474119719,3057624616,8274560553,39730443865,3664263013,1792768228,248142056,3020019945,1644718373,4120951079,361818469,2984110439,526133608,342624681,4989463015,94697960,5335759337,4788980329,1,132402112]
private theorem ok_9 : checkLeafNats true 21578 G_25 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,0,0,0,22,3801642,6,97472,1875224,160036,275237,192039,563240,665676,7,13632,204824,371225,128035,38436,25637,102438,2201625,7,56128,627225,89631,25637,550438,435239,128040,6758435,7,29888,2227224,1267225,934436,486437,1177639,1126441,460881,6,25536,179224,320025,204831,64036,76839,149,1,95,67682,7,4160,27672,16921,15908,4133,1063,11305,44102,7,64,18456,25113,1059,2596,5672,7721,7603250,7,448832,1011224,1600036,217637,652839,563240,1267241,44070,7,64,18456,3097,1059,2596,5672,7721,20428819,7,51136,7718425,2444836,972837,4659239,1152040,3404841,81925,7,3648,5144,17945,7711,23078,5159,15401,337923,7,15808,30744,84505,33316,35877,51239,56361,3660806,7,158656,960024,780825,51235,64037,588840,627241,7603210,6,521792,1510424,64036,870437,76839,985640,3507209,7,242752,243224,627225,256037,1088038,460839,140841,197,3,88,89,95,115217,6,11712,6424,32025,32031,6436,19239,460849,6,25536,179224,89625,204831,64036,76839,768084,7,38208,217624,435225,281631,115235,140836,38441,768100,7,38208,601624,435225,281631,115235,140836,38441,399372,7,24512,46104,79385,87075,12836,30757,56358,25,4530003993,809984035,620257316,2743779366,2516362787,123893284,3991758374,552412711,7455622696,5689013859,1332819556,2325079654,2741089895,5456688744,2339768287,7556851686,2021239011,515303656,650647845,3001256230,1021921576,3940755753,1762830758,1813887399,2373765672,0,38,29491456,6,25536,179224,320025,204831,64036,76839,7,196862208,265971032,345456473,493332319,14598372,297014566,20340073,486604865,7,448832,1011224,1600036,217637,652839,563240,1267241,7,121821504,222488921,341544991,125896292,80341861,32837928,156224489,49152130,7,38208,601624,435225,281631,115235,140836,38441,7,137901632,311626969,104021219,45306661,222328422,101825576,135639849,42599427,7,13632,204824,371225,128035,38436,25637,102438,7,315204736,956659864,1867766873,934484959,417925924,755258982,692297767,243302660,6,97472,1875224,160036,275237,192039,563240,6,162168792,242675364,81713509,58059559,202433384,10080489,243306501,6,97472,1875224,160036,275237,192039,563240,7,271241728,148424024,377096409,519553375,521601636,813844582,210545385,140902662,7,56128,627225,89631,25637,550438,435239,128040,5,213165784,44405145,44926884,24933925,257672807,140904455,7,56128,627225,89631,25637,550438,435239,128040,7,400852992,1588445464,986633177,1745240031,792725156,481356902,242150567,42598472,7,13632,204824,371225,128035,38436,25637,102438,6,1697305560,1095761113,262288099,124988388,311628646,210578344,140906505,7,56128,627225,89631,25637,550438,435239,128040,7,345271680,1211108504,2542742105,489272291,774158692,929365542,619588073,4325634,7,4160,27672,16921,15908,4133,1063,11305,7,167720704,363446936,483091929,88287651,98001508,104573672,139105513,29491329,6,25536,179224,89625,204831,64036,76839,7,193502528,169549848,64557273,38412516,115924069,10871270,12470247,42600458,7,13632,204824,371225,128035,38436,25637,102438,3,306802048,255569055,117553572,9830539,6,6336,25624,12825,12831,25636,38438,2,179248537,177416681,9830668,6,6336,25624,12825,12831,25636,38438,3,144024741,53782375,76092393,24576524,7,1344,236824,185625,204831,57635,102436,19241,7,177521344,128548504,402087001,517186404,108740069,408962599,133143209,9830477,6,6336,25624,12825,12831,25636,38438,3,273898392,124158248,304417129,4325893,7,4160,27672,16921,15908,4133,1063,11305,2,195467928,49920617,24576078,7,1344,236824,185625,204831,57635,102436,19241,5,161596376,217240665,807671903,376580262,36212841,24576143,7,1344,236824,185625,204831,57635,102436,19241,5,941505880,66134051,336072996,110422248,106676073,486605328,7,448832,1011224,1600036,217637,652839,563240,1267241,3,264487577,3667876,358075431,29491719,6,25536,179224,89625,204831,64036,76839,4,99059544,215540900,192944229,50080679,243303440,6,97472,1875224,160036,275237,192039,563240,7,394075520,741957080,847005721,792918175,515050660,386593702,366091879,49152064,7,38208,217624,435225,281631,115235,140836,38441,7,106331712,125881176,368156953,154499171,121694630,60621800,149982121,29491721,6,25536,179224,320025,204831,64036,76839,2,515203481,351554406,42600593,7,13632,204824,371225,128035,38436,25637,102438,6,37647296,897095897,261892067,692825764,343736678,420497513,42598546,7,13632,204824,371225,128035,38436,25637,102438,5,117867544,447547161,204194531,866965222,234269673,49152522,7,38208,601624,435225,281631,115235,140836,38441,2,427715224,15393384,243302483,6,97472,1875224,160036,275237,192039,563240,7,76610816,1350665816,583324633,378633892,159642789,310939176,197428905,140902548,7,56128,627225,89631,25637,550438,435239,128040,6,1282826264,1703549401,1298947167,529878628,824305382,738719911,14745749,6,2112,166424,140825,140831,51236,38439,5,325596312,557523161,217020644,291835303,115137641,14746125,6,2112,166424,140825,140831,51236,38439,7,102807296,1343689880,954471065,309483683,731472868,24206182,494919401,14745870,6,2112,166424,140825,140831,51236,38439,5,238586264,168112281,292766047,246071654,39828137,432538123,7,129728,998424,1267225,1856036,179237,256039,1126441,7,146087616,1314541976,1491170265,1561844127,154074851,476439780,809598694,432537871,7,129728,998424,1267225,1856036,179237,256039,1126441,3,82517156,128097704,87416105,432537685,7,129728,998424,1267225,1856036,179237,256039,1126441,6,264334040,568086553,241537188,132085989,113495655,135310313,49152515,7,38208,217624,435225,281631,115235,140836,38441,1,44280167,288359433,7,128064,1356824,2675225,38436,128037,1126438,665639,3,300132185,11644904,28664873,0,0,19,11725911576,34207267,17299957288,11022100067,31048537702,25790817895,6089139817,695482598,3038054693,6318475559,7658047784,846870825,2731600229,1696098664,27881781670,20667591081,19832302055,1407691240,578267625,0,15,58474808856,15343187493,35971614248,771057193,22019102310,6454982247,4845508201,22142793702,3098667301,1205565737,310266213,63896746406,14631201193,712591847,6039169576,0,14,51446437400,25219810841,9406060069,15595910696,6579422820,3280983657,1377847588,7727233318,519592293,477878632,13077825959,3127126568,4909644329,5184490089,0,14,11857192473,1699898920,2878019113,4659541603,4106634852,14618527335,4668941928,7972940070,3838966055,2995173734,1113655720,2218797481,12278663655,422480360,0,12,28240422424,9045939749,14678464040,10106656359,758068841,4718901542,698526053,1488722280,9766910374,1420642792,2504333864,737946153,0,15,43697776152,3693532708,24850097704,1674065449,11574552167,2241947241,546212067,2985183524,5922085157,280537447,2072074600,2081454505,20801370599,3275364840,3342740008,0,15,3068470808,22039946788,577996325,29755348569,23819855455,18473223782,19672102503,1713985767,14090758436,2270087465,308423013,3736189288,2619935145,739437032,1767950888,0,15,23189194279,8271525416,22225667625,64792163,49224816230,11205346921,1028315429,3749083432,236075367,755362152,1248102761,21705521574,4878735848,8695044649,483052137,0,12,7206589976,9251939876,2427029032,10312328745,28038764121,13429810790,2039469672,2041174310,1006537001,87157093,2463676838,3237517929,0,18,17969792536,13887407641,16392926756,2282214949,35883378265,10548106852,290126056,315902244,1261054246,16362121511,2750884197,13179611495,4838070633,1052920232,399829479,11351386601,1288620584,4500998761,0,11,676922904,27307873817,495085093,11025073703,32349533785,2570278499,1792869993,6571243815,142477669,6233258343,1671334505,0,11,393287208,16677246553,4492211817,77883685,1298213222,1380235624,258337192,2860071337,12027673063,4749064680,3037170281,0,17,7719069208,2711680549,11758163494,1615906343,20093806169,29042706023,5116081768,316339817,151357733,5101660454,2339047719,2558187817,1620609384,5740177831,6993619431,2360298024,3043203625,0,20,8688215576,15434749476,6007461413,9751029287,3280709160,13754345001,13867116121,16031401574,12365317735,1558931687,4067072292,5373126949,3675646248,4064184617,1264634213,1483790696,1176406377,13517879718,1928722920,2693900841,0,18,2338919961,1448527397,1106937384,9398081113,3267941987,639309414,2967688809,956471526,3057699109,7560575271,1446742373,6431467879,592685416,454076838,3021429160,2564364775,725158376,439089769,0]
private theorem ok_10 : checkLeafNats true 21578 G_26 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,0,3,31418858321360160891938,82760236857202743100425,84429589109342934027338,23,4646442,7,94784,1273624,563229,563235,787236,723237,268839,665676,7,13632,204824,371225,128035,38436,25637,102438,899225,7,19648,276825,56034,4836,16037,252838,195239,10931235,7,25024,3801629,1664030,896036,780837,1075239,1408040,972881,6,61376,396825,243231,115236,102439,89640,149,1,95,716898,7,42432,115225,332829,25630,140836,51237,102440,198,2,89,93,10470450,7,570176,3404829,1740830,89634,1395236,25637,627239,166,1,93,147,1,94,793605,7,32192,12825,217631,64034,64035,51237,140840,179203,5,7872,25629,64030,12837,12840,512006,7,13632,19225,115229,147234,6435,44837,115240,9292810,7,595136,64024,985629,985635,1113636,1740837,153639,440329,7,30912,12825,33311,40997,110118,35879,15400,793669,7,3776,249625,76831,57634,57635,6437,166440,486417,6,49984,115225,121631,25636,76839,6440,122929,7,7616,3613,25375,3619,15908,16935,12584,1177684,7,56896,473625,140831,179234,179235,166436,243240,19300,7,1088,2904,7705,4189,4195,3236,3560,399372,7,24512,46104,79385,87075,12836,30757,56358,153668,7,15296,7704,84505,28189,28195,12836,17960,24,2374234136,1935806489,8692445213,324853795,2457321508,2016460837,51381835289,18048980509,8618145310,23725159971,17587344932,14635849314,220837476,594454117,12436526950,3361581218,2434341028,1744414949,496609572,1238378789,7675513126,1988999528,2126735783,1295616487,3,28057664,278599937,15321346,40,62259456,6,61376,396825,243231,115236,102439,89640,7,262369856,90183640,282404569,39532829,285247331,45660068,6720741,670105665,7,570176,3404829,1740830,89634,1395236,25637,627239,7,89075008,601957593,630809821,415695454,3685346,68108708,156802405,1228930,7,1088,2904,7705,4189,4195,3236,3560,7,88511872,1105038296,971843865,388400990,179585378,132659555,67085221,42599427,7,13632,204824,371225,128035,38436,25637,102438,7,331114368,506585881,367844767,320230051,148837412,188519014,261586216,297369860,7,94784,1273624,563229,563235,787236,723237,268839,2,161403749,144385383,297373701,7,94784,1273624,563229,563235,787236,723237,268839,6,248260864,1048590809,529458590,443683683,27596710,344417448,57549062,7,19648,276825,56034,4836,16037,252838,195239,5,105151903,297929956,891688486,570505447,146247720,57550855,7,19648,276825,56034,4836,16037,252838,195239,7,395003264,2359816984,1032560537,1617239774,787689442,613385188,617775720,42598472,7,13632,204824,371225,128035,38436,25637,102438,7,42849664,1184458328,2070728601,892101027,586938596,280015526,151540008,57552905,7,19648,276825,56034,4836,16037,252838,195239,7,402259968,228190553,646774367,609972258,487607908,598913894,916625832,45875458,7,42432,115225,332829,25630,140836,51237,102440,6,184823232,371278616,514745501,285334498,20390884,20558373,7864449,7,7616,3613,25375,3619,15908,16935,12584,7,209395584,242934488,870798877,204119908,144234085,55053926,125898471,42600458,7,13632,204824,371225,128035,38436,25637,102438,5,192745344,1965337,811972317,528568862,116627429,78643339,7,52928,76824,64025,25635,204836,294438,38440,2,222018847,65235496,78643468,7,52928,76824,64025,25635,204836,294438,38440,3,38307545,35866847,107650341,18842124,7,1728,57625,3231,57634,57635,64036,99240,7,220490496,134310808,504907166,281333988,169945765,84985383,58333992,78643277,7,52928,76824,64025,25635,204836,294438,38440,2,102889497,545975517,45875717,7,42432,115225,332829,25630,140836,51237,102440,3,227936344,3874141,70790309,18841678,7,1728,57625,3231,57634,57635,64036,99240,6,543862303,65561507,98373540,510253734,84300903,90274472,18841743,7,1728,57625,3231,57634,57635,64036,99240,4,440903640,323999203,430016228,7074149,670106128,7,570176,3404829,1740830,89634,1395236,25637,627239,3,371905497,56552223,266307687,7864839,7,7616,3613,25375,3619,15908,16935,12584,4,220435096,248891293,55047908,93247973,297370640,7,94784,1273624,563229,563235,787236,723237,268839,5,368095808,300908451,692082854,483811367,519110632,75366464,7,56896,473625,140831,179234,179235,166436,243240,7,45915264,137761176,381589529,971453661,10695646,6463332,65698597,62259721,6,61376,396825,243231,115236,102439,89640,5,551373529,39083487,155649251,334250342,172031592,42600593,7,13632,204824,371225,128035,38436,25637,102438,6,54691136,454919512,88527901,135868452,87856741,54553383,42598546,7,13632,204824,371225,128035,38436,25637,102438,3,254156834,56755620,151710182,1229322,7,1088,2904,7705,4189,4195,3236,3560,4,42466777,292352861,13848613,24365160,297369683,7,94784,1273624,563229,563235,787236,723237,268839,3,1998233048,76614884,247244069,57548948,7,19648,276825,56034,4836,16037,252838,195239,6,767355545,308335588,29779045,9183206,161533287,181346088,15564949,6,5696,19225,60831,44836,12839,41640,6,1005858905,92207582,178724639,90818276,255700647,43492264,15565325,6,5696,19225,60831,44836,12839,41640,7,33236672,642134360,911623385,1942356829,464582239,525965412,156556840,15565070,6,5696,19225,60831,44836,12839,41640,5,202362783,115708899,59540068,9348327,181796392,45875723,6,10944,115225,230429,128030,140836,51240,7,170184704,703627481,764055711,265767203,172206948,28411878,161386216,45875471,6,10944,115225,230429,128030,140836,51240,3,124806877,7427363,89014564,45875285,6,10944,115225,230429,128030,140836,51240,6,458369624,567005529,263868644,26975845,171864358,66140648,75366915,7,56896,473625,140831,179234,179235,166436,243240,2,476701913,185094887,87163913,7,43328,350745,56356,97317,340518,71719,135720,3,440001305,208791709,19894755,297373969,7,94784,1273624,563229,563235,787236,723237,268839,5,29390104,175428765,215688547,486709348,85319589,297370710,7,94784,1273624,563229,563235,787236,723237,268839,6,24296192,839728409,780178397,428200030,324444514,500542180,0,0,12,17090238051,3865146981,23637853798,6589478504,2750695268,1737177316,3599456488,5182396709,3018094949,1240742247,12196469223,1382681128,2,314200640,21843138,8,4588602969,45179885151,15000241768,1191856355,906144036,6660413798,2370062695,12945960,2,1221166272,114921410,16,39945262617,7883851304,14299145827,25327613540,10589980261,1915639399,26502035299,803850212,4418783461,3969665318,3618421031,255764776,1202010472,7988984230,30680373671,2303048104,1,58168129,11,6314407462,7529313891,3115321251,1559799975,268507365,1159960808,524880164,5666281765,6137092391,5698734438,7003363815,1,175438593,12,5159527973,709260840,401897060,7944853095,3967551333,1914148711,4564293799,5470079204,206682341,8929847590,21404008,3592599976,2,581791232,224205698,8,11001595427,10174318182,4535957347,3518216421,1012955428,2242885925,1020877094,5928700391,2,751993792,267667650,15,12258211364,32216495705,27612575334,7210899300,38639834982,4364621671,1786083555,2957920485,1931434215,890706152,9573513508,7248693606,1676806503,1538226600,2179152424,1,132611712,14,3399783975,16055055961,209524324,8006583910,4137834088,1355478948,6837733348,5343906021,1394194664,5925804325,3678148903,1487632742,1153149288,6013856167,1,811271040,16,6385665571,17242539609,9765381733,47625684582,11635304039,4601038440,13763155815,6660560869,144730280,1440467172,4248045797,6515984614,1237842152,818497828,143845736,4059732456,2,885586112,61281282,16,5194753576,1471919705,9078912611,5080311397,1109403238,20601694055,2606249893,5479270373,2414848228,2267064615,3961604392,4121241957,5544741223,1001642344,6543407528,624814632,1,198798594,13,14890505759,2774062627,4792845863,43765335641,8327366248,4633704676,2782914789,6520596774,8374389031,5987715431,1911597416,103975334,2349509095,1,502373697,10,8916534809,6239999587,1645943011,4240009448,1116420388,869804326,702359847,284932453,1732094311,6249122279,2,33262209,93299394,16,2407147045,15851083358,1994397284,21020104295,5122107235,9849468903,2323765475,111384869,12270967078,4702406951,489933096,627353957,13139061159,4187126184,8819190247,4009781736,1,225962561,14,8086861351,2273105497,1931163237,15619614310,4979943016,5772077029,615975139,806856936,1465977124,1267513637,6668523814,473004392,6649874854,2242169256,2,132590016,279990081,13,20404573721,1602520615,23893415513,11403347555,2048317029,7246526056,240625892,3382565096,213817636,8509602086,290355495,5022267751,482154920,2,124882305,170665026]
private theorem ok_11 : checkLeafNats true 21578 G_24 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,0,3,64814603213087281562655,112304664561624782789700,47837978893827229099101,21,19456042,7,302272,1152020,7296024,832034,1984035,2368036,2496037,1120076,7,16576,224009,48024,336035,96036,224037,416039,384025,3,3904,128009,64013,2880035,7,1728,256013,160020,1152024,96031,96037,768038,19712081,7,1189312,2944013,640025,384036,512037,1472038,3776039,149,1,95,8243298,7,538048,2995224,358434,793636,537637,1881638,960039,8518,7,3096,4057,738,867,229,2214,295,9216050,7,505792,832020,704024,128034,704035,1024036,2176038,396838,7,64,147224,32034,38435,6437,102438,6439,147,1,94,96005,7,3776,25624,51231,6435,9637,3238,9639,640003,6,28992,64013,128024,64031,64037,192038,79366,7,3264,7704,5154,14115,8997,24358,8999,19456010,7,1191104,384020,2432024,1088034,1472035,1600036,3264037,665609,7,35136,115209,89613,115214,192024,12835,51237,288069,7,704,54424,108831,25635,38437,12838,86439,3840017,6,369984,512013,128020,384031,192038,192039,576084,7,31424,32014,32025,32031,64034,32035,128039,1587300,7,93504,588824,128034,153635,25637,12838,422439,13440012,7,746816,3584009,128024,3136035,256036,1344037,1856039,27,3136585728,7746457618,7236419608,2142998564,961810469,532291622,15344640856,9048347490,1372255508,2606740772,3810493733,19268498969,10387015204,5148067365,2779649574,3899926502,2093566114,3564800164,4330363045,3675429031,313075940,12233717990,644933925,1086400869,1955604838,1909389734,18409101735,1,187020480,36,1261568256,7,1189312,2944013,640025,384036,512037,1472038,3776039,7,385077888,932072856,136538457,184937763,5211684,35443429,332905062,589824065,7,505792,832020,704024,128034,704035,1024036,2176038,7,265628224,387463181,375886552,28161316,295397541,306638694,20321255,101580930,7,93504,588824,128034,153635,25637,12838,422439,7,220858560,150959640,376184473,19097890,64643684,43209701,553435558,71681027,7,16576,224009,48024,336035,96036,224037,416039,7,292174400,1372916681,877188813,1383760344,255186724,518813797,1515983719,1245184260,7,302272,1152020,7296024,832034,1984035,2368036,2496037,4,649998857,483748564,204475103,181736676,1245188101,7,302272,1152020,7296024,832034,1984035,2368036,2496037,6,449067008,455195017,1521702808,589619426,563907941,1101711847,24576262,3,3904,128009,64013,5,1167728393,1344938061,1586411352,26710499,317963172,24578055,3,3904,128009,64013,7,644878208,127893325,1606267608,450878564,83767269,956557862,131122663,71680072,7,16576,224009,48024,336035,96036,224037,416039,7,27593472,672620553,1539121944,149112994,229595108,163722661,624544743,24580105,3,3904,128009,64013,7,532675200,1726607561,1075713101,131257177,155795490,50599715,478528871,527565058,7,538048,2995224,358434,793636,537637,1881638,960039,7,322631232,510730450,838938712,261791074,296101987,146767461,109835750,98304129,6,62784,128013,320020,192024,192035,384039,7,280243968,828169874,668225944,60133410,75878820,102271909,659793446,71682058,7,16576,224009,48024,336035,96036,224037,416039,7,315453312,262485842,1109330264,22384034,67045092,194380197,354254566,129024139,7,57792,784009,112013,320024,112035,304036,272039,4,100696159,153711075,171686694,84912999,129024268,7,57792,784009,112013,320024,112035,304036,272039,3,1848419,226636774,6915175,129024524,7,34496,56020,88024,392035,176036,168038,520039,7,124707072,135127053,250798734,553237528,8089188,68978085,171055206,129024077,7,57792,784009,112013,320024,112035,304036,272039,3,56148056,843504102,140881831,527565317,7,538048,2995224,358434,793636,537637,1881638,960039,6,855575384,534951449,254650275,121990500,32972133,219040934,129024078,7,34496,56020,88024,392035,176036,168038,520039,4,304691725,207752287,199372196,326657894,129024143,7,34496,56020,88024,392035,176036,168038,520039,6,302618898,863292184,437691107,345947428,80604773,264015718,98304519,6,62784,128013,320020,192024,192035,384039,3,486883736,236151972,398419878,1245185040,7,302272,1152020,7296024,832034,1984035,2368036,2496037,7,500629696,969207373,2656104472,1415631262,470529444,215054373,570589927,36864064,7,31424,32014,32025,32031,64034,32035,128039,7,155192640,511424393,358826962,1004799775,37300194,45056228,107689061,1261568521,7,1189312,2944013,640025,384036,512037,1472038,3776039,3,272349529,179561379,827728871,71682193,7,16576,224009,48024,336035,96036,224037,416039,7,126696448,1332284494,1983282968,975105762,168688355,197280868,90485479,1245184082,7,302272,1152020,7296024,832034,1984035,2368036,2496037,7,43773632,25356301,1764802840,628774180,511694949,449439910,422349415,24576147,3,3904,128009,64013,6,710759241,295069901,424327256,173073124,23688165,475656871,688128148,7,116032,896013,1344020,1472024,448035,256036,3200039,7,768245592,1239104217,106525794,7029667,162863332,157428454,186841703,688128525,7,116032,896013,1344020,1472024,448035,256036,3200039,7,948227352,48096098,432990499,3216292,2134245,229014886,12597991,688128270,7,116032,896013,1344020,1472024,448035,256036,3200039,4,482208408,772600543,62055012,361217766,22938123,5,9408,25624,51236,89638,12839,6,414007821,538839694,466380959,191945187,13308324,571056871,22937871,5,9408,25624,51236,89638,12839,4,531134872,120405988,435583846,136346215,22937684,5,9408,25624,51236,89638,12839,7,254275224,976000025,621980383,34659554,151613475,99417124,340940710,36864515,7,31424,32014,32025,32031,64034,32035,128039,2,425560095,70759399,638980362,7,1104832,3968009,512013,64020,3648024,576035,768036,1,33114840,1245188369,7,302272,1152020,7296024,832034,1984035,2368036,2496037,4,8174912,1013810136,830169058,258848228,0,0,10,23661561379,18425706020,9997129253,60566054438,3932793060,6047746277,9695152358,6056093927,13163452710,5949012263,2,1324414464,1168360641,13,38660326948,15388321317,42977957414,44240029287,3122780387,4464257252,17403152615,5779470628,5988800805,14942746918,489847141,2022631782,4477061607,3,817956864,248664642,1177151041,12,22367008281,13943416357,2498668071,26040420324,2837838053,16305666278,4127979813,13377554727,355215717,11874589030,34697525670,13495978407,2,27139904,1026179265,12,30096447001,15275542051,1684276837,16386742246,8316229861,19717515494,7968667879,4850157861,3373582631,13491509606,780044647,17230227879,2,634403584,1419285825,13,14023107427,12669711206,41327048228,40771044901,25919882790,6073513572,2962446565,378869990,10400487655,3862870308,13675690277,7755118949,9313257830,2,1487242112,1526802689,13,28442256920,12506043939,11034637860,67812824614,9991312999,2873530596,9361637,1419974887,2951018788,2006358309,4575398247,25369414054,17447147943,2,463184512,757928514,11,2525189272,4574586392,26331158052,6141802022,22826505817,10295838311,618551271,1443481827,4736317671,3252046116,12170463719,1,1202220290,14,7703094424,7617492504,17990526499,202819108,52299163174,26783217241,10149570151,3875047652,8378116325,28273576166,7182670055,4424870181,49724803494,9193601511,1,484139778,14,113704121880,44032316963,43181180452,14999631397,169206662694,10134780132,23899863270,1192024295,5855131940,5531048229,16608422182,150268261,841472358,37736516006,1,795978690,11,14433215334,178374169,4983227935,17510716966,9437963877,7405078756,5927905509,1735190820,4270655845,10781296998,29841013158,1,239230018,15,4440535896,3137065828,10567730719,9027536420,14702917159,6503204441,75647440483,25552123493,37937731174,112750229095,18889554147,20580153574,26987395303,2134497639,3910212007,0,13,87741977,49436853791,4209370663,22713431641,12389422691,1654814309,7351674851,3209672678,13509105894,10679589095,1231726884,259148134,8522357095,1,90068096,14,1169212953,6385423909,19297572391,198194788,27027486310,15321012195,2909010149,2687273190,797255973,1532307813,1653332326,13623155110,237750695,244009447,2,192673344,203327873,15,11198505574,2030592870,9844229272,4212549144,14248654371,7653180964,13271283237,12432397862,663557721,16733870310,2079500580,1513310501,176433509,6416427366,12145629671,1,462454018,17,6244987736,5851456358,131773977,3272586788,6137628198,25818035811,4007257703,2641569763,18361165798,9483561187,7017335012,16957098215,3905534244,834234725,4746017126,4236937575,18017401319,1,161587394]
private theorem ok_12 : checkLeafNats true 21578 G_27 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,0,5,64153596130910967579718,68807955243539793173628,23549977654694681472161,66070783621215325045778,98506502965465512078405,22,3046442,7,77504,960024,179235,396836,268837,89638,371239,1536076,7,20032,384009,128014,512024,832025,256035,64036,384025,3,3904,128009,64013,27776035,7,56896,4032013,13248024,512036,896037,8960038,1216039,2304081,7,113472,384013,1024024,1088025,704031,256036,192038,149,1,95,3993698,7,268864,1612824,780825,51235,448036,76837,1024038,665670,7,1984,204824,371225,128035,38436,25637,230438,12544050,7,735168,896013,2304024,896035,1920036,4032038,1088039,665638,7,1984,204824,38425,128035,38436,25637,230438,2464019,7,3904,368013,80025,48036,64037,800038,144039,86405,7,3328,32024,14425,49631,3235,4837,1638,640003,6,28992,64013,128024,64031,64037,192038,1996806,7,87616,230424,396825,435235,64036,153637,716838,54410,7,3584,3224,6435,6436,9637,3238,1639,665609,7,35136,115209,89613,115214,192024,12835,51237,197,3,88,89,95,1152017,7,110016,192013,128024,64025,160031,32036,96038,153684,7,7616,51224,89625,64031,25635,25636,12838,153700,7,7616,128024,89625,64031,25635,25636,12838,2816012,7,154816,832009,64014,320024,576025,512035,64037,1056049,7,50816,192013,496024,296031,16035,120036,104038,25,1342332928,12737007625,3490693133,3785633816,2444922916,44142629,6563971110,15218250317,3905528664,2835964761,3981038435,2278019940,4209345382,25410585496,12136723353,10858705830,1082111526,3075589734,2440911076,1296296167,523987236,2076580133,2235259174,431794533,2482612583,3,62020352,48409153,37497282,38,147456256,7,113472,384013,1024024,1088025,704031,256036,192038,7,242190336,79753357,471094222,572165208,79483363,99305253,148784166,802816065,7,735168,896013,2304024,896035,1920036,4032038,1088039,7,256012224,343753357,25352142,77627992,127733599,132199717,108500710,9830530,7,7616,128024,89625,64031,25635,25636,12838,7,117817280,449917897,218830797,483371032,155875491,86475556,810518758,98305027,7,20032,384009,128014,512024,832025,256035,64036,7,181491840,892244685,1169181326,1611362840,1287928921,182869476,414948390,194969860,7,77504,960024,179235,396836,268837,89638,371239,4,126571673,138714591,322657574,1285304039,194973701,7,77504,960024,179235,396836,268837,89638,371239,7,395890240,2036208792,787217817,1110557091,68779300,377327781,609671718,24576262,3,3904,128009,64013,4,686259149,538714776,158393188,577459367,24578055,3,3904,128009,64013,7,465587584,200883725,1895173134,2297406360,74365273,636738276,1046172838,98304072,7,20032,384009,128014,512024,832025,256035,64036,3,793859160,576328153,118035108,24580105,3,3904,128009,64013,7,303209152,6564365,2724117838,71086040,477068579,242764324,180547366,255590658,7,268864,1612824,780825,51235,448036,76837,1024038,7,298684288,327906190,284476761,439466339,160389668,216012005,149753190,67584129,7,50816,192013,496024,296031,16035,120036,104038,7,181336832,237190797,676427096,3856281,181622308,203588965,557096998,98306058,7,20032,384009,128014,512024,832025,256035,64036,5,312164288,1424806350,3173220,211544101,307994406,42598539,7,19008,89609,12813,217614,192024,12835,128036,2,112601113,508736159,42598668,7,19008,89609,12813,217614,192024,12835,128036,3,71807205,459566630,86942823,1229324,7,64,12824,9625,11231,3235,4836,1638,7,147258176,177976781,726011534,762594968,65279391,31695205,84249638,42598477,7,19008,89609,12813,217614,192024,12835,128036,5,470649048,169822489,56958627,7650788,584892070,255590917,7,268864,1612824,780825,51235,448036,76837,1024038,5,724107608,1018973977,249354083,177562212,26625062,1228878,7,64,12824,9625,11231,3235,4836,1638,3,74933133,109767193,438524063,1228943,7,64,12824,9625,11231,3235,4836,1638,6,670885784,1958495,165271587,523663524,77278566,174292967,802816528,7,735168,896013,2304024,896035,1920036,4032038,1088039,1,46360269,67584519,7,50816,192013,496024,296031,16035,120036,104038,3,350420888,178320996,381801831,194970640,7,77504,960024,179235,396836,268837,89638,371239,7,396013568,1225695309,3781871118,4180416984,1070757156,203735589,2373986470,9830464,7,7616,51224,89625,64031,25635,25636,12838,7,189236288,301082061,25615886,153341219,18378148,6963109,250186854,147456521,7,113472,384013,1024024,1088025,704031,256036,192038,1,32442335,98306193,7,20032,384009,128014,512024,832025,256035,64036,7,144399552,788670089,429922382,1491493784,688067875,683648292,426573094,9830922,7,7616,128024,89625,64031,25635,25636,12838,5,369582232,184957924,29581221,382611430,130691431,194969682,7,77504,960024,179235,396836,268837,89638,371239,7,298435661,2214323278,2613738328,251249881,902398372,387637221,1804713894,24576147,3,3904,128009,64013,7,799150413,2478523598,2956491224,584330649,858452772,127367653,1183198566,36864148,7,1728,96013,448024,224025,272031,112036,48038,6,1190750808,539047449,86170659,369438052,9174437,3270566,36864525,7,1728,96013,448024,224025,272031,112036,48038,7,115010176,821319576,822353881,701562079,125912291,200871588,259851494,36864270,7,1728,96013,448024,224025,272031,112036,48038,4,31593368,182752473,532982495,50017187,9830923,6,3648,25624,12825,12831,25636,38438,6,170141197,579132942,1115980888,824044633,2019535903,554211300,9830671,6,3648,25624,12825,12831,25636,38438,4,113898648,132458271,36494308,454011558,9830484,6,3648,25624,12825,12831,25636,38438,5,607528152,636348761,12861727,136069091,525699814,516100362,7,896448,3136009,448013,3008024,448035,640036,64039,1,16524775,194973969,7,77504,960024,179235,396836,268837,89638,371239,2,164678691,781059172,98304149,7,20032,384009,128014,512024,832025,256035,64036,2,1452799769,354031267,0,0,10,13317166627,16778413604,3617875495,5585081955,20946232932,10107001060,14082222310,4247808292,14498027814,854837543,2,505013187,1812480836,14,65468544537,90056227,26558903844,6169036326,14209476135,29402920537,20177020515,15131248228,1626540324,1303300390,16172362023,1269184870,9779759527,2751924711,4,867382979,432120068,199965377,94276738,12,32872216088,74908046873,9768298020,3729520165,2762720806,21205632601,24869406308,1597094117,562104551,560101668,23604812198,3756882343,2,520358020,219603842,14,1381266968,21430756895,2671404579,3855308324,2627466851,5173622372,14122952294,13319432166,1667025124,1344211173,9063893222,3122997541,2028329318,10526943654,1,1968903492,11,29132559908,13637006885,18738730534,8665568807,4739823204,19132802663,2940590308,6663641318,51607847,12027836774,1659894183,2,543080259,2142752068,15,8968237927,25699157528,20138718755,10072217124,80526136870,17495098969,10445547107,12391392868,2196404197,3725498596,18966757,1092729124,17565620518,5785106727,2467879399,2,195288771,966411266,10,39499925016,40291489311,42758133284,56532932134,3296376409,2219345893,10019555620,24750180646,14985640358,8074512871,1,390625089,14,36145284632,11134613027,7090333220,27579147814,33285527079,1900488291,47855844,1355573477,10947098854,2584672549,7310797095,26150042022,16343943591,10503764455,0,14,72849745432,16399443491,21442078244,108869768742,29536982567,5538469479,929450213,2004961572,207698213,9054542118,7263770919,5671270,60051519910,11523987879,0,12,7560872807,43891783193,30006265375,17098319395,15846376997,9941337638,37342688857,7724988006,2498431204,4831160612,1329944934,10582460838,3,236388419,319147329,303298,16,14671573848,18241467238,33657566745,385725983,12688545316,6173664806,14750414375,15242143321,9074734691,3494914020,4733519847,5968857316,3146520871,2969663846,550685094,9312123303,2,113359361,1087158978,13,13609120615,3225179046,16051070495,9839445539,3736344100,6031996454,7000745511,37049767513,16177423971,12036142694,6080809190,1334905124,5178829095,2,144062081,29344706,12,4073968472,37129602584,59197822489,19219326500,5376992806,19503375961,12103984740,14911346278,6696102118,1901463844,87001446,4229466534,2,141671939,42132292,19,353878883,1984615271,33749374489,9687463459,7698859556,1147663910,25726531161,4444005987,10992895588,9598522982,5214230119,856426725,2065049892,474147109,1459489062,5846489383,249239910,3891132775,384506278,0,15,11189957479,1631385113,17400682015,1553356323,6111012388,16811537959,1561175641,18829608550,4340254694,5027207396,1889560868,620345638,3172989223,6030633382,5897435623,3,57403392,541018881,150077826]
private theorem ok_13 : checkLeafNats true 21578 G_28 L_13 = true := by decide +kernel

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
  have hG0 : G_1.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-375, 1000, 2000, -1000, 2000, -2000, -2000⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨840, 0, 0, -1000, -3000, -1000, -1000⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨1105, 0, -2000, -3000, 0, -1000, 0⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨0, 1000, -1000, 0, 0, 0, 0⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_0 ok_0)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_10 hG0 hG L_1 ok_1))
        (fun _ hG0 hG => split_step ⟨-120, 1000, 0, 0, 0, -1000, 0⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_2 ok_2)
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_12 hG0 hG L_3 ok_3)))
      (fun _ hG0 hG => split_step ⟨135, 2000, -2000, -1000, 0, 0, 1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_4 ok_4)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_14 hG0 hG L_5 ok_5)))
    (fun _ hG0 hG => split_step ⟨-35, 0, 1000, 0, -1000, 0, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-2205, 4000, 2000, 1000, 2000, 3000, 3000⟩ G_15 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-435, 2000, -1000, 2000, 0, -1000, -1000⟩ G_17 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_6 ok_6)
          (fun _ hG0 hG => split_step ⟨2010, 0, -4000, -2000, -3000, -1000, -3000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_7 ok_7)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_8 ok_8)))
        (fun _ hG0 hG => split_step ⟨990, 1000, -2000, -1000, -2000, -3000, 0⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-1330, 2000, 2000, 3000, -1000, 0, 1000⟩ G_23 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_25 hG0 hG L_9 ok_9)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_26 hG0 hG L_10 ok_10))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_24 hG0 hG L_11 ok_11)))
      (fun _ hG0 hG => split_step ⟨-2200, 2000, 3000, 2000, 3000, 2000, 2000⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_27 hG0 hG L_12 ok_12)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_28 hG0 hG L_13 ok_13)))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
