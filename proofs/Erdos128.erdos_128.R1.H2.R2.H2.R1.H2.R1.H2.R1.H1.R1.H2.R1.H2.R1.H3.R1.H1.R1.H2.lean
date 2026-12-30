import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       ¬ (0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 0 + 2 * a 1))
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
      ¬ (0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5) →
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    refine ⟨by linarith only [h0], by linarith only [h1]⟩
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

private def G_3 : List V7 := initFacets
private def G_5 : List V7 := G_3 ++ [⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨500, -1000, -1000, 0, 0, 0, -1000⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩]
private def G_45 : List V7 := G_8 ++ [⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_46 : List V7 := G_8 ++ [negV7 ⟨500, 0, -1000, 0, 0, -1000, -1000⟩]
private def G_47 : List V7 := G_45 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_48 : List V7 := G_45 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_49 : List V7 := G_48 ++ [⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]
private def G_50 : List V7 := G_48 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩]
private def G_51 : List V7 := G_49 ++ [⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_52 : List V7 := G_49 ++ [negV7 ⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_53 : List V7 := G_52 ++ [⟨295, 1000, 0, 0, -2000, -1000, 0⟩]
private def G_54 : List V7 := G_52 ++ [negV7 ⟨295, 1000, 0, 0, -2000, -1000, 0⟩]
private def G_55 : List V7 := G_50 ++ [⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]
private def G_56 : List V7 := G_50 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩]
private def G_57 : List V7 := G_6 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_58 : List V7 := G_6 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_59 : List V7 := G_58 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_60 : List V7 := G_58 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]

private def L_19 : List Nat := [1000000,0,174394,0,5,82605168065182889366587,63672952455576108940328,129742174718400602377472,103465157839177310340163,77595580012563396578354,24,384025,3,3904,128009,64013,384042,3,3904,128009,64017,768076,6,10688,256009,64012,192025,192027,192033,3072003,7,68928,64013,256020,960025,576028,1152030,384033,178,1,96,163,1,94,134,1,92,197,4,89,91,94,97,384034,3,32704,64008,64017,192081,6,7232,32008,32013,32023,32024,64025,64005,3,2496,32008,32033,768068,6,68288,128008,64012,192025,192027,192033,192010,6,3648,96009,16017,16020,48025,48028,144009,7,8512,56009,16013,24024,24025,24030,24033,768084,6,3904,128009,64013,192025,384027,192028,384017,3,32704,64008,64013,32012,5,1024,16009,8027,8028,8033,516,4,64,155,156,161,153649,6,4544,12808,25613,12820,38424,38427,141,1,97,768098,6,31296,64012,64017,192023,192025,192030,217,2,89,95,25712,2,2752,12823,96002,5,10752,8017,8020,24025,24028,24,4914663449,6270455841,2222289431,6272860697,8608252447,9709482593,2408370843,140550859,10214560478,9429385951,1752896289,641594201,5395457115,19934520795,9306338782,1528825313,2698356249,9948194393,10004293211,18309375585,3194582751,11347363553,9056561054,4209969185,0,49,49152256,6,31296,64012,64017,192023,192025,192030,7,68605952,351512840,194899988,374570841,320289756,355759774,771572705,12288257,6,7232,32008,32013,32023,32024,64025,6,631864712,284399499,1060554447,1184911129,465554012,514834017,9830530,6,4544,12808,25613,12820,38424,38427,7,85896384,690133960,15121484,180026833,313425305,56002139,51513308,8707,1,91,7,117591808,185144009,23297485,161007963,161921372,307713823,225253920,49152068,6,10688,256009,64012,192025,192027,192033,5,512878857,113954701,578949083,420377820,133424033,49153029,6,10688,256009,64012,192025,192027,192033,7,324200512,101393481,240583117,285615703,63234905,49200734,281459488,12294,1,95,7,159049664,278279561,168416588,37381393,112335897,74646619,99966556,24577031,3,3904,128009,64017,7,101835584,93861512,39105361,494255826,301158487,302572825,117724830,8456,2,89,95,7,88175296,964417289,152861452,308597911,416639449,1125536283,684032673,24576265,3,3904,128009,64017,5,116249229,156776281,560118235,110429020,480141793,24580360,3,3904,128009,64013,4,2011796619,179407631,625579799,457044318,8258,1,96,4,80564041,98898253,232388313,263948956,8192138,3,1856,64009,64023,4,7721357,58368594,144642076,110878113,8192259,3,1856,64009,64023,6,58179648,291818440,9007948,237694681,43686235,97602913,2048135,5,1024,16009,8027,8031,8032,1,39577817,8331,1,95,5,191536657,443754258,18157716,797614487,54203417,8268,1,91,7,332007369,9281805,124910679,99781464,274430555,247269599,299872864,8333,1,91,5,37455948,96558993,9346775,150906265,114079707,49152065,6,3904,128009,64013,192025,384027,192028,3,392880025,207606428,239464161,24577099,3,3904,128009,64017,2,534139786,88725137,24576078,3,3904,128009,64017,2,125026971,20774556,24580367,3,3904,128009,64017,7,86344512,268004553,42030284,341919249,295057113,194553307,183689824,8711,1,96,3,153078797,308132313,136345055,8708,4,89,91,94,97,1,396892955,98304128,7,68288,128008,64012,384024,192025,576027,192033,7,52259776,180613897,76479628,60785815,246310873,186118171,50200800,688272,6,4811,4183,3032,1817,606,609,4,104402760,302635097,53121435,220887713,9217,4,89,91,94,97,5,60295616,40896841,107040781,472231195,30498076,49153089,6,68288,128008,64012,192025,192027,192033,4,109233673,175714265,221049115,115580193,24580353,3,32704,64008,64013,7,69022528,519040393,257227032,499512923,328631900,795426335,123229409,49154191,6,10688,256009,64012,192025,192027,192033,6,682784713,12971729,330693977,16613403,201254940,111116640,10385,2,89,95,4,8454413,841466649,149542299,308400289,49152146,6,10688,256009,64012,192025,192027,192033,3,127058061,476161371,232371164,24578187,3,3904,128009,64013,2,320375833,899423777,688646,6,4811,4183,3032,1817,606,609,3,249547016,201846555,67970590,10246,2,89,95,6,63853440,100474696,219767889,142947355,354008220,651858655,9218,1,94,5,54726464,107663752,52823441,113853276,184267552,24577090,3,32704,64008,64017,3,128498637,82966482,364248793,688396,6,4811,4183,3032,1817,606,609,4,4835848,268169995,151239579,193165470,36866195,7,70592,64009,32013,96023,192025,96027,96032,2,2473738,7954961,1638547,2,2752,12823,7,98896704,260093193,66362317,133998353,234512727,391195163,137282847,6151187,5,10752,8017,8020,24025,24028,3,286683353,246701787,208184476,49153043,6,31296,64012,64017,192023,192025,192030,6,131142028,526354447,528756569,401412123,8233244,815842593,9236,1,97,2,325994378,18660953,12307,1,96,7,63327552,303727497,56777101,318063128,83027289,48870363,107901601,34965,4,64,155,156,161,4,6556297,27604941,68686107,90714524,8342,1,97,4,96035977,315751577,340730459,401868257,15383,1,97,5,116180169,95314250,523353433,90126299,478807649,8192070,3,1856,64009,64023,5,192673993,84912010,20919001,100993307,49055324,32772357,7,20288,384009,64013,64025,128027,64028,128032,1,97301003,0,0,12,7752139417,23782916763,31656436385,18474586907,27512837721,52167345755,44885673564,68942775905,4425520859,165005025,32711382817,36943059041,2,82378752,635744321,8,4833677913,1970446945,13869045337,12724377179,47214966367,16732153569,3409569761,5070604385,1,196230912,6,7641326433,5142669019,9402795740,28363400993,1686439903,10896336993,2,130017986,52058881,13,6731678297,57844315,6971646561,25145180833,37292307147,1995285214,28983162457,44323997275,17671509596,39476037217,500913884,8412882657,28775745633,3,5942274,3421699,110573248,15,8973402657,47225111243,24335364825,4299989723,31579992801,3953784283,1381840473,9997096539,8272238174,4367578721,23890147035,15947560670,28892153569,10876786465,13124704353,2,11316674,95348096,9,8380826457,6375826273,55599253081,32686683739,25039382111,36445103713,11338786523,4703385313,8902731873,2,201759296,744484289,8,3496575691,2249917211,38849467863,6097802843,17278891615,49021937249,2760881889,12611971169,4,126955522,26362883,124177152,236385153,7,1786921569,3286496089,13118187097,48457987675,42183935585,20061173473,29212235873,1,240004929,8,1162523481,10447881057,9080825433,45792732767,31738078817,21710378721,15937329121,24724277345,1,421670529,11,23261901409,12253614807,7459267289,5781721822,4989822553,595478107,2643359324,16684594785,16355469025,6378141473,437426273,2,87427651,348234624,8,563163993,1774470235,7078032985,5385205339,4129048156,3179656924,16060471009,147331039,3,170145280,250835457,179074372,8,43439461081,865461087,24254915873,6329427545,376940129,7784601307,5170096095,21929113569,2,577050561,165968964,17,16775533067,713138715,3755606625,6443315865,8120808139,891994831,6850962142,9049817953,6222865372,5613172185,10406626905,46822848091,25510631131,32785680094,15552571105,5839636257,13086115873,3,130510210,5771072,259217921,16,747233313,20612420185,6445744735,2293731937,1712157473,5671490393,7451469337,1280517721,25903724123,15251134047,38770787937,8498255579,18778355489,22030858145,8391038943,6195202145,3,222780354,174527553,4786948,15,29983670859,22102319705,2696966747,21065310817,38001975961,78717059739,38517912225,4020089945,2746831963,2582701153,17048634975,6807942753,19615303391,8103581471,8432732129,2,68837442,721725121]
private theorem ok_19 : checkLeafNats true 21578 G_47 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,0,4,109987054644186233082957,32388286188767476294848,27492618761446429242375,123395783941859046831243,24,768025,5,10688,256009,64016,192031,192035,384042,3,3904,128009,64017,384076,3,3904,128009,64021,192003,6,6976,32022,32024,32026,32034,96035,384050,5,3904,128009,64017,192027,192035,163,2,88,99,134,1,92,197,1,90,320034,5,27712,64017,32026,32027,32035,51281,6,2752,12823,12825,12826,12831,12835,133,3,90,92,95,576066,7,50112,32012,80017,48023,240025,48026,96035,1920068,6,169152,64012,256021,192026,192027,192035,576010,6,16192,320009,64017,96025,96028,96035,96009,6,6976,32022,16025,16026,48031,16034,1152084,7,10688,256009,64016,192025,576027,192028,192035,1280017,6,122304,64016,128026,128027,320031,448035,384012,5,3904,128009,64021,192028,192031,64004,3,6976,32022,32027,1329,6,64,280,154,411,543,547,240100,6,10752,8012,8021,48024,24026,72027,244,1,91,768020,7,10688,256009,64016,384027,384028,192031,192035,147,1,99,26,1286823960,2958348313,4511297562,1572773919,1129500707,8094560858,5347951199,849035874,15867655128,4383364122,12494583193,3107313111,3535422947,10127115802,4802508315,5875795484,11930859039,8649909795,11544987226,6556190299,7814907547,528709276,2572912415,1312188386,4489598947,1107388643,0,51,4096256,5,2368,16017,16023,16025,16026,7,95432576,156315660,217688208,517189462,166631768,498943003,386203363,3277057,6,2752,12823,12825,12826,12831,12835,7,74008448,366758352,353810839,754059096,1043929884,362746911,528901347,82050,6,64,280,154,411,543,547,7,234317056,33554444,11933008,67060375,259784922,129894556,205624739,8707,1,91,7,73104576,129026319,153910743,188697176,349283483,490594527,530258723,24576068,3,3904,128009,64021,6,466655497,80210513,670963099,448955615,141106146,345040803,24577029,3,3904,128009,64021,7,281577856,780815823,260149200,668894423,420412764,651913119,280989859,12294,1,95,7,57878720,266894734,153799195,96468444,83643999,300422754,418953443,24577031,3,3904,128009,64017,4,349407104,291126352,920386583,679714460,8456,2,89,95,7,25354752,472727561,90009872,404468247,101784280,54874457,137119643,24576265,3,3904,128009,64017,4,144761609,161166678,233995935,263940643,49156360,5,10688,256009,64016,192031,192035,2,363165080,347751331,24576066,5,3904,128009,64017,192027,192035,7,223392140,135773072,43752787,182677270,16721562,204304027,470502627,8192138,3,1856,64009,64023,5,19766873,325118810,33304539,281809247,305723491,8192259,3,1856,64009,64023,3,88209304,2125082,94276131,8459,1,95,5,286454287,75606936,203017755,664417183,712560611,9830535,6,5696,102409,12817,76827,38431,38435,4,42946137,118839707,81753375,180022819,8332,1,95,6,429929097,372769674,512021841,733971483,499216732,198383587,8269,1,91,7,52120896,11762385,84121366,517833240,760692891,161533727,1055656483,8334,1,91,5,131576585,38210186,6365141,168455835,141631074,73728065,7,10688,256009,64016,192025,576027,192028,192035,7,60284992,277514377,51064528,82000600,96002267,31815772,193489247,24577100,3,3904,128009,64017,4,101781449,88736671,223878498,412972515,24576079,3,3904,128009,64017,4,939179401,906727195,121535138,886855395,24580368,3,3904,128009,64017,2,372445275,185732511,24576519,5,3904,128009,64017,192027,192035,2,125060635,219003491,15360128,6,10752,8012,8021,48024,24026,72027,7,123117696,97651793,181246035,5520855,55215704,138199778,220341667,1966225,7,192,12823,5144,2585,7706,7711,7715,5,287099343,196266712,93330139,14863138,160214627,122881089,6,169152,64012,256021,192026,192027,192035,3,90673109,92629270,296762202,81924353,6,122304,64016,128026,128027,320031,448035,1,18945434,24578192,3,3904,128009,64021,2,154084681,419483355,81922178,6,122304,64016,128026,128027,320031,448035,4,14229142,43345816,439982818,357929635,10386,2,89,95,2,396100635,72698399,24576147,3,3904,128009,64021,4,540710478,462444757,15773145,69016607,49154188,5,10688,256009,64016,192031,192035,6,123305808,737135129,1003444122,8284891,1735911519,381628963,1966598,7,192,12823,5144,2585,7706,7711,7715,3,5631253,83766104,321974746,10246,2,89,95,7,195330752,398230924,427697872,31467478,38840600,129650969,104984483,9218,2,88,99,2,115032600,90141465,20481090,5,27712,64017,32026,32027,32035,3,150029526,182866650,86772387,49152148,5,10688,256009,64016,192031,192035,3,213252377,5806882,111062819,1966349,7,192,12823,5144,2585,7706,7711,7715,1,89489752,36864085,6,16192,320009,64017,96025,96028,96035,2,42134873,273777762,9226,1,98,5,632295626,168465361,230423579,63214242,232292387,8273,3,91,98,99,7,116982848,234296471,53249752,149632410,104308191,50502306,296318243,8714,3,91,98,99,7,205440,417447246,495988823,201091737,542768346,202995355,209306275,8462,3,91,98,99,3,206631193,139319195,125416610,8464,1,98,4,579130633,375449873,50247836,133996387,8192070,3,1856,64009,64023,5,64142934,48709336,158174810,162603679,476240547,8278,1,98,5,331680138,105416529,243588251,1854239,84544546,24578071,3,3904,128009,64021,7,186260800,622594505,8181326,1671495379,53664471,124251545,255935836,15360535,6,10752,8012,8021,48024,24026,72027,4,619124426,45967509,7237275,33630242,73728517,7,10688,256009,64016,192025,576027,192028,192035,1,128455199,16384261,6,10048,192009,64023,64025,64027,64035,1,227361571,0,0,8,1473594783,21787891106,1310135835,682104354,25914750943,10221538,74907006947,22774806755,2,495705472,130919041,8,5149774943,19931108767,5907629474,960730714,883263203,500819935,24871950306,2614208739,2,358877186,240640449,12,4626920543,18990527894,2751428002,12758619739,8789448290,16614024923,30571603679,3016955871,779679715,17516009634,6661511331,4511975651,2,604814784,333057473,13,8244548249,640173027,589448287,2109089113,20427699618,876152351,3298629155,6115915362,20318963679,19223230434,78237714403,2361972898,39714937059,2,80851842,38512384,11,20169531999,42060280479,1750377571,1058571679,13788288418,18656650659,6075270745,6539560543,20972664803,450873506,7903459555,4,222998658,1213443,12292096,20744193,4,2501723555,33555785695,26144925667,16262154467,3,137551746,205331200,18581441,10,23833142691,2473821721,2176259674,33506911,16030975651,902825691,924989151,10650326754,2496440290,12817164515,4,665254594,177402435,318946880,187564353,9,27768963679,8328544930,7270004057,152106395,1178822050,12634453794,12146321378,51629340643,28761708771,2,61080962,39991361,10,2260062815,12753552793,7769195930,15359890847,8698123811,12564227673,4474685023,1912891106,2999896034,7937104099,1,60236481,10,29812556383,10115941782,10051524003,24637654563,10502297177,18709370459,3963328479,5561219042,463800482,25654634723,4,249765826,71415683,21543616,84345217,7,4832928351,12708430946,5071848867,1064134179,2700797666,6308485090,2583701475,2,82791552,74620865,6,22557214111,7454172578,11644994979,28737857119,34810857439,12312439011,3,24364034,76667072,53489665,17,754750424,8020608095,2146448601,11319309530,4673144219,2919826847,4462593442,12143269283,13241468451,1367381594,2989037210,6558881435,14923454115,8211154911,25088448482,23496247267,29915052259,3,546815170,57702339,165741825,14,3361743455,12679951011,1758770582,4346459551,5255255579,297547299,12516779609,13445437023,2610120290,4094785250,10568984543,45445580770,14786176995,7848450211,1,585582274,15,32935723615,3494687825,7169938527,2788766818,5082342499,10112505241,1619695011,8222422563,24082380511,18304681698,10409711391,4428093218,5970757602,6735034339,7089379555,2,166330370,29559488]
private theorem ok_20 : checkLeafNats true 21578 G_51 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,0,4,57518857132809282335746,143082122002551491576869,85413917957698382818325,97883864835024658240567,24,5760025,7,71616,832013,256016,768022,768031,768034,384036,960042,7,16448,128017,128022,96031,128034,32035,64036,1920076,7,25792,128016,192021,256022,256034,256035,128036,768003,7,15936,32013,32020,96022,192025,96028,288030,1056050,7,6528,16017,160020,216027,216028,216033,48036,163,1,94,134,1,92,197,1,90,384034,3,32704,64008,64017,512081,6,23232,64013,128023,128025,64026,64030,1280005,7,7232,64013,640022,320026,512027,192030,128031,384066,4,32704,64008,64017,192025,384068,3,32704,64008,64021,2880010,7,117312,320017,128020,768022,672025,96034,384036,144009,7,9216,8013,8016,48022,24026,48031,48034,1056084,7,6528,160016,16021,216027,216028,216033,48036,384017,3,32704,64008,64013,3328012,7,115776,64016,1664022,896027,192031,576035,384036,64004,3,6976,32022,32027,640049,5,27712,64013,192027,192030,128031,998420,7,24384,89613,51216,345627,499228,153631,76836,1280098,6,58304,64012,192026,192030,384033,256034,96002,5,10752,8017,8020,24025,24028,844818,7,24384,89613,51220,76825,345628,268833,76836,22,842907670,2538356770,2884887382,5507838818,2538026018,3172836446,2685441119,2141295898,2564052255,832423203,1725175190,1795470745,2187507107,1664251300,1499747929,15835215459,7929337631,11167160098,3172968350,3333502948,265709666,1189238948,2,49905152,259456001,50,81920256,6,58304,64012,192026,192030,384033,256034,7,393289864,194819469,347522705,1124895450,48219547,321173276,521788644,32768257,6,23232,64013,128023,128025,64026,64030,7,1535476168,18094285,337168977,583428758,1387845210,361651999,783285860,40960130,5,27712,64013,192027,192030,128031,7,151136640,33198920,101644812,316345812,312055193,297280666,368980572,8707,1,91,7,1161918216,53478604,105703121,39908699,936406815,187791714,151246308,122880068,7,25792,128016,192021,256022,256034,256035,128036,7,217800072,29817741,28274577,210698903,64607835,550676259,203564708,122881029,7,25792,128016,192021,256022,256034,256035,128036,7,2203252168,28973964,438369808,61502998,169698329,2012068574,1281173220,12294,1,95,7,236686720,62674184,173783693,292851025,370944475,243682847,313871010,61441031,7,16448,128017,128022,96031,128034,32035,64036,6,1797874440,1070404939,210159382,1199382170,920296926,1153021540,8456,2,89,95,7,300299720,116315020,85882896,369265625,642164059,346825244,110297060,61440265,7,16448,128017,128022,96031,128034,32035,64036,4,59322257,157782230,176555934,60899423,368644360,7,71616,832013,256016,768022,768031,768034,384036,5,179093451,366304598,487669465,610864350,663228191,67584066,7,6528,16017,160020,216027,216028,216033,48036,7,545898248,146752077,63244369,314613078,496793314,80690147,193921572,81920138,7,39104,64016,384023,192031,256034,64035,128036,4,410827915,16663449,226836442,48618332,81920259,7,39104,64016,384023,192031,256034,64035,128036,4,82805835,16959514,35050524,129963614,8459,1,95,3,16720269,195427807,352159521,319488135,6,326592,256017,64020,960027,1536031,768036,1,23636892,8332,1,95,7,14134784,116757576,97203468,277680655,215270875,380041825,82300900,8269,1,91,7,1511873672,57957648,236748118,431586847,216755874,120859299,221626724,8334,1,91,4,25229147,186359455,179199905,18213282,67584065,7,6528,160016,16021,216027,216028,216033,48036,7,103319752,30717265,150117078,111377243,115219999,37435619,81611940,61441100,7,16448,128017,128022,96031,128034,32035,64036,3,82680921,12868513,86203812,61440079,7,16448,128017,128022,96031,128034,32035,64036,3,211665433,53005090,174825123,61444368,7,16448,128017,128022,96031,128034,32035,64036,5,205657236,629557211,200168412,294840609,313946532,8708,1,90,1,151398371,81920128,6,58304,64012,192026,384027,192030,256035,7,101857664,16451660,247399567,69539350,16182873,116219676,43497444,6144145,7,64,8013,40023,24026,16030,8031,8034,3,20733465,81281114,193552542,24577089,3,32704,64008,64021,4,197855382,106613403,62085084,42967775,24580353,3,32704,64008,64013,1,149025179,122882192,7,25792,128016,192021,256022,256034,256035,128036,6,424117963,271245593,342287835,216879900,383181281,234564580,24578178,3,32704,64008,64013,1,67033945,10386,2,89,95,4,15944651,483264921,300766043,32234719,122880147,7,25792,128016,192021,256022,256034,256035,128036,4,381711958,60241241,57953946,295800927,368642188,7,71616,832013,256016,768022,768031,768034,384036,3,476597593,298276186,984983391,6144518,7,64,8013,40023,24026,16030,8031,8034,5,48328787,44613082,14803099,5777180,396779166,10246,2,89,95,7,146704896,96300496,126002906,57513499,160806172,601254943,169185507,24577090,3,32704,64008,64017,3,37111062,74582809,110173790,6144269,7,64,8013,40023,24026,16030,8031,8034,1,153426394,9226,1,98,5,23851660,330886161,98986338,148344291,27448164,8273,1,97,7,1135163848,170897228,247259472,27811542,322293343,200814434,112282020,8714,1,97,7,217711944,135666317,197293584,13688662,273838234,671015777,168699170,8462,1,97,4,65607767,122991449,25319963,110628899,8464,1,98,7,1470848,248128209,138654869,387297494,192060255,411289250,132414884,81920070,7,39104,64016,384023,192031,256034,64035,128036,6,229398614,43547353,53291290,59973470,242389727,1776098,8276,1,98,3,64056908,559763471,38810843,9222,3,90,95,98,1,59234658,368640277,7,71616,832013,256016,768022,768031,768034,384036,1,613552543,9219,1,99,4,196772057,201174300,827089315,108212772,8336,1,99,7,137335624,297380430,150306581,352220822,385516578,54904163,48469924,9302,1,99,2,42964249,142639708,8279,1,99,2,139308245,33902235,0,0,7,5259297503,7825003875,27998426530,29300491875,2969003620,11053516767,14205454563,2,109659586,337432707,9,2681758559,2296231327,6093870499,1936532900,2337470042,7828063835,4413970015,5380081251,2882897887,2,770811713,108841731,13,711283235,7276110562,1462473444,48660866454,9191622233,1838900831,3519903330,2533027,20515735330,17059829667,120641444,4379367396,4311005282,2,278761154,399258243,11,1488835679,2683241817,3837670809,9863173535,3965719969,3405600162,2654893476,2300683868,38052976227,7981729380,30623484131,2,65664706,3135747,10,829064217,13020763551,66483618,808752729,5990557274,14206096991,1763849827,1335170978,1052071906,7731300579,2,407718081,78005891,1,26020628447,3,47338240,286000194,143220097,12,11569001878,11623622041,3320759897,1625052762,16032515683,14910752482,5158713059,4082083807,4490164194,9495115747,3062884579,584550628,3,332665024,386299970,242011457,4,6615348633,14199584355,1154729699,10695592163,4,127025344,10907394,151649089,57858179,11,4826555414,340091993,15423403417,1903994266,5422396835,10696373986,8099264479,1986914276,1516542050,1573316772,6069115108,3,32497154,178216961,214041731,7,9724437218,10790471062,4425807449,18588796507,6564890339,2955048862,12634281951,2,179784832,428773570,4,745264209,2241611355,24974263907,439183588,4,38499712,167921026,566046337,65183043,12,19955884771,11376665439,952612118,831419798,292779422,19171890591,8951023193,15606277727,5071247075,40812578783,6926485476,6841501860,4,68439040,20642306,303723777,14397443,15,2262192854,7390098142,12284228559,3740668953,4953408921,1414243740,703878561,167122522,8056051291,5363463775,13436548707,3995612956,2019911582,5422114783,600623074,3,111788032,174370690,83221121,18,11897652195,2155824153,9028461727,1093473507,4101731734,6854768031,2256840100,4068013657,5415659099,4486063711,18311173731,8498284132,4563568354,786216867,2350434212,7511693282,8253462500,3738744996,3,310254658,72208577,7712387,17,7043736290,4054012881,5295428702,16867427478,1603708182,4780295574,3532690841,13965747618,860632484,710641247,6610859619,2308744868,8880379619,6841300959,3845584868,6664702179,7170894052,1,53310274]
private theorem ok_21 : checkLeafNats true 21578 G_53 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,0,0,2,84448100258829599196180,83640672565763589022746,25,384025,3,3904,128009,64013,384042,3,3904,128009,64017,384076,3,3904,128009,64021,4224003,7,176064,160017,544020,960022,1056025,96028,576036,7986,6,265,3218,276,2011,2012,2017,480035,7,9792,32017,32020,48022,48031,48034,96036,134,1,92,768069,5,10944,192009,64016,64021,192036,2112034,7,196032,320017,32020,96027,96028,96033,96036,1248081,6,61248,160013,208016,288033,336034,144036,3328005,7,112704,192016,1664022,1024027,576031,64035,512036,704066,6,67008,96017,320025,32028,64033,32036,2112068,7,196032,32016,320021,96027,96028,96033,96036,192010,6,3648,96009,16017,16020,48025,48028,192009,4,12352,176009,16013,48036,85332,7,14217,3213,7824,9625,30939,21340,11745,1408017,6,129728,256013,64027,64028,64033,64036,768012,6,10688,256009,64016,384028,192031,192035,64004,3,6976,32022,32027,41649,6,2624,1613,3220,9627,11231,4836,416100,5,28736,16012,96027,112035,48036,384020,5,3904,128009,64013,192027,192028,416098,5,28736,16012,96033,112034,48036,384018,5,3904,128009,64013,192028,192033,96002,5,10752,8017,8020,24025,24028,25,3389722646,3244245028,12052206166,3807707876,384942882,402338646,3857134431,10019492889,5483865119,3194082403,148554852,68027804,55621025,132973988,3827447387,3949614684,2176579167,8951502435,136558180,4568508191,7872141090,7214659363,2479400740,4239890595,122038564,0,50,26624256,5,28736,16012,96033,112034,48036,7,106008960,116428112,33082774,351023132,62919967,48798371,126714532,79872257,6,61248,160013,208016,288033,336034,144036,7,177833664,301585673,232593616,810379804,705969695,134599011,162754532,2662530,6,2624,1613,3220,9627,11231,4836,7,187007552,612894601,188383309,605092559,496015193,502761308,252809764,8707,1,91,7,11099136,88760273,332199451,248833308,749235487,376360481,244967140,24576068,3,3904,128009,64021,4,23498957,358802139,166961500,254144287,24577029,3,3904,128009,64021,7,236148224,586071437,399814481,212513307,648516380,175998497,175762788,12294,1,95,6,292621824,723404111,61204636,257477089,322401890,100119908,24577031,3,3904,128009,64017,7,290564224,174402573,178735824,19081435,287341212,258197857,44983588,8456,2,89,95,7,173311376,436693721,897543067,968721820,846410146,343269091,132170660,24576265,3,3904,128009,64017,2,216662418,179450716,24580360,3,3904,128009,64013,3,1372074719,132191522,181742180,507970,6,265,3218,276,2011,2012,2017,5,47880209,68815764,38621398,225376025,54692068,49152138,7,10688,256009,64016,192027,192031,192033,192034,4,475313867,188012057,143140251,64420900,49152259,7,10688,256009,64016,192027,192031,192033,192034,6,305711691,24605972,116697307,312624988,292352927,109433956,8459,1,95,3,21199385,491734305,183834340,24576135,4,10688,256009,64020,192027,1,46112601,8332,1,95,7,2757120,638761417,368931665,589515099,26683228,26957535,56325025,8269,1,91,7,164893952,92544013,645308943,16754459,98031135,37290786,130908388,8334,1,91,3,96556443,152953311,163922849,5455937,7,14217,3213,7824,9625,30939,21340,11745,5,69181269,33759894,173676123,45559644,12490723,24577100,3,3904,128009,64017,2,226375498,39872348,24576079,3,3904,128009,64017,2,41586569,189863777,24580368,3,3904,128009,64017,6,181054537,202242125,309303186,611609243,272651932,44493217,26624128,5,28736,16012,96027,112035,48036,7,121248640,48541325,320911823,253208790,114769305,41625180,36330660,212992145,7,84928,448016,320027,1344031,960033,704034,640036,4,43651853,107146710,48163481,166208036,49153025,5,10944,192009,64016,64021,192036,5,16201932,38567569,256813468,35453602,75224100,90116353,6,129728,256013,64027,64028,64033,64036,4,30803355,268470172,102544931,145452260,24578192,3,3904,128009,64021,6,737736585,119144013,112433561,777030043,145004828,218277089,90114178,6,129728,256013,64027,64028,64033,64036,1,13614948,10386,2,89,95,3,243050585,100802779,142711903,24576147,3,3904,128009,64021,2,383963286,351036825,24578188,3,3904,128009,64013,5,267425357,72069904,291850777,268297311,186203428,212992518,7,84928,448016,320027,1344031,960033,704034,640036,6,9583499,10193101,27955156,56566364,26604447,106929252,10246,2,89,95,6,253025280,18039053,122344014,79517142,145715935,37558628,30721026,7,9792,32017,32020,48022,48031,48034,96036,1,221392476,135169090,7,196032,320017,32020,96027,96028,96033,96036,4,36513553,35361620,52120284,16390308,24576148,3,3904,128009,64013,3,118404624,395481817,119072164,212992269,7,84928,448016,320027,1344031,960033,704034,640036,2,4518733,147388964,9226,1,98,3,392537425,149103074,61753891,8273,1,97,7,171854336,33973900,151020048,264920859,46008353,202064098,132294884,8714,1,97,7,25539904,155265744,280803929,210021595,179021727,446642465,171961252,8462,1,97,6,167893977,114555611,66283423,20189985,28117026,31808548,8464,1,98,5,470520969,64056970,16648913,197361564,466597730,49152070,7,10688,256009,64016,192027,192031,192033,192034,6,180137742,132109462,71230491,32333407,25644579,21999140,8277,1,98,4,276462033,4391707,29541980,36016481,32769030,7,8256,128009,64016,192031,256034,64035,128036,2,21964187,15344611,24576278,3,3904,128009,64013,5,253472338,265326934,108713177,350709279,3324002,9219,1,99,6,222569609,416286158,196455765,119717147,79736860,605361315,8279,1,99,2,142791114,111626009,9304,1,99,3,358453145,352856476,469766371,0,0,9,5696668569,3153618020,2970461529,11535128153,3091547739,14253889123,5346395867,9219348707,777599204,1,3770240,7,4735808593,10431841699,4459923033,6555424347,4484544612,800258212,1103542564,2,40151489,47341120,13,455398180,1072063587,2924844132,36942521750,16941483609,9131103839,267044571,11649660641,11081746148,8990410531,10413320159,7460485217,1608153315,1,46674625,16,1838293837,1861956447,1799705508,2649699364,6054966617,1864578457,5858219423,1192162722,5752374876,11778455139,3881506404,9948870372,3000227618,6156679140,34338674915,874526948,0,13,4500910937,423736159,7000974361,1987683409,2480538916,6111966623,422409634,8409507419,6681351775,1420117988,796911716,5380372644,1019754723,1,180749825,3,3975959373,7657046879,3130345444,2,243634113,344526720,10,1516888909,3387646809,983294820,142697497,11358352790,2935084633,5919823460,3062318811,1464920031,2573941028,2,295355585,284474496,9,6428370329,944817569,536643163,4489995868,5768021604,20428199651,5309912804,920897636,21512685795,1,99382721,16,3355288397,3288863574,3557507940,3731956758,680309851,2599830627,7551579417,3174258073,556656027,8940455327,7989925602,11182376740,4521764831,592922724,1430603938,8406132899,1,207237569,8,1207018577,13946906006,1678444121,2992342619,20816943071,735946724,7522986211,3731044644,2,227239169,240289600,6,3819349073,4404303451,1023071839,20076557923,2661947108,5401307299,2,266592193,141776320,9,1145971533,4112479062,25738957663,4664476516,12823061919,480085732,10449114916,5904574431,9226053859,2,130380929,131198720,16,2505409252,2069562139,3652445081,2222052433,605590869,2107946329,4559865238,11233568355,967608027,3564377820,3623565028,6892537628,10817992484,223238111,4813850851,350787876,2,84586753,19925120,18,1797485590,4459353113,3099776342,2860938646,10939024803,6241666649,5663131227,8544372319,9976792675,6018221668,10632726244,7008655139,84911908,4490729439,4432115682,18342762594,1156290722,10065569955,2,29903425,178704832,17,975725412,1141773393,1687270486,1174414428,3486119190,3256956249,9662129561,395244964,875738716,2120296035,2816235108,5990188763,7143986915,1427392289,9275668447,2489079779,7226153187,1,287822337]
private theorem ok_22 : checkLeafNats true 21578 G_54 L_22 = true := by decide +kernel
private def L_23 : List Nat := [1000000,0,0,0,2,123437901608657450128570,124942284026869656011913,25,768025,6,10688,256009,64020,192025,192031,192034,384042,3,3904,128009,64017,64076,6,1024,16009,16025,8028,8034,24035,896003,7,22208,64020,128022,256025,64028,320030,64034,73394,7,20553,8337,3924,11735,11740,24993,24994,163,1,94,134,1,92,197,4,89,94,98,99,1920034,6,169152,64012,256017,192030,192033,192034,51281,6,2752,12823,25625,12830,12831,12834,192005,6,6976,32022,32025,64030,96034,64035,3072066,7,265152,64012,256017,1344025,192028,384030,384033,1536068,7,138432,192012,128023,448025,128030,576034,320035,192010,6,3648,96009,16017,16020,48025,48028,18004,7,4489,8215,4505,6364,801,7138,2659,384017,7,36032,32020,32023,96025,32030,64031,128034,32012,5,1024,16009,8028,8034,8035,516,4,64,156,162,163,51249,5,2752,12823,12830,12831,12834,512100,7,21824,64012,128023,64025,128030,192034,192035,96009,6,6976,32022,32025,16030,48031,16035,149,1,98,768098,6,31296,64012,64017,192023,192025,192030,96002,5,10752,8017,8020,24025,24028,576018,7,10688,256009,64020,96025,192028,288033,192034,24,3007205401,3632345118,2655551519,12045476447,3163403350,124585118,8643237027,1135633695,2753541526,2204226975,548251097,12653090270,6592292441,11159496286,13902657119,17825244770,8626275939,4739319583,12623488926,12962797474,14943311842,2190481507,16627194018,19151669411,0,52,49152256,6,31296,64012,64017,192023,192025,192030,7,125187392,8658761,118312652,7450001,208786582,77934041,137438300,3277057,6,2752,12823,25625,12830,12831,12834,7,243443072,87385612,395170383,125581719,374336985,238917150,692697890,3276930,5,2752,12823,12830,12831,12834,7,153250752,394841810,536999382,552536345,603308638,707525345,522885922,8707,3,97,98,99,7,71559040,130743249,172726103,236673758,441491423,533231137,329480802,4096068,6,1024,16009,16025,8028,8034,24035,7,1642791049,92663700,763782551,209853401,33296095,516578913,926546018,4097029,6,1024,16009,16025,8028,8034,24035,7,323812032,747220873,257009228,463424468,679952983,566345249,751834018,12294,1,95,7,337212160,119785161,812838154,81680217,96576028,904402849,385362530,24577031,3,3904,128009,64017,5,337646976,109703124,94845975,137407582,213503778,8456,2,89,95,6,223998793,2763725514,1587415833,1157519073,2026164898,495800419,24576265,3,3904,128009,64017,2,271065737,86216977,49156360,6,10688,256009,64020,192025,192031,192034,5,62843985,91398870,776604505,1443525726,2287154271,4694082,7,20553,8337,3924,11735,11740,24993,24994,7,59732288,391289801,60217804,10942225,6578393,12915932,15415518,8192138,3,1856,64009,64023,1,6419806,8192259,3,1856,64009,64023,6,70994070,209323417,416404638,486205855,204139810,10203171,8459,1,95,2,809350937,641325729,8192135,5,1856,64009,64023,64028,64031,2,128057689,344634082,8332,1,95,4,9698897,544991839,388676833,669206051,8269,3,97,98,99,7,82439232,134030537,61688140,20250385,442895255,280020706,103327203,1146945,7,4489,8215,4505,6364,801,7138,2659,7,1972096,235590281,56530572,175356305,29376150,80285151,690788770,24577100,3,3904,128009,64017,3,2117649,161068441,648381921,24576078,3,3904,128009,64017,4,404686729,183384529,138797657,287573151,24580367,3,3904,128009,64017,5,326250057,23374609,309223698,243715807,593813793,4694535,7,20553,8337,3924,11735,11740,24993,24994,1,22203993,8708,4,89,94,98,99,2,218144281,135618723,32768128,7,21824,64012,128023,64025,128030,192034,192035,7,110736256,410393746,147356636,208282078,243125025,244365026,68616931,1966224,7,192,12823,10265,12830,7711,7714,5155,2,152060441,22947938,9217,4,89,94,98,99,4,107058393,71937758,374724130,207847139,98305089,7,138432,192012,128023,448025,128030,576034,320035,1,167074518,24580353,7,36032,32020,32023,96025,32030,64031,128034,3,46797846,16737183,305043235,4098191,6,1024,16009,16025,8028,8034,24035,2,192659161,36842207,10385,2,89,95,3,692321497,399627295,1065687138,4096146,6,1024,16009,16025,8028,8034,24035,4,19643913,283044249,121426207,506477154,49154188,6,10688,256009,64020,192025,192031,192034,2,249981922,15907427,1966598,7,192,12823,10265,12830,7711,7714,5155,6,241017295,74396953,614445918,52912545,362461986,219504547,10246,2,89,95,5,344317001,384553873,56045215,151239585,338557987,9218,1,94,2,105149209,2364771,122881090,6,169152,64012,256017,192030,192033,192034,2,14155926,160748958,49152147,6,10688,256009,64020,192025,192031,192034,1,241827801,1966349,7,192,12823,10265,12830,7711,7714,5155,4,40119769,290552158,217798690,505774499,8714,1,97,7,92023872,478158295,696403289,177328158,67319519,534573154,47032739,8468,1,97,5,80250265,226996767,461212065,110673954,477238627,49152533,6,31296,64012,64017,192023,192025,192030,4,139365260,76565526,132969180,17675170,8272,1,97,7,39453440,19984084,458696471,460893273,174842012,341153182,440608034,24580117,3,3904,128009,64017,4,161126016,1583459338,332368791,642923746,49152278,6,10688,256009,64020,192025,192031,192034,5,7786073,202982943,24517025,666604642,279465827,8192070,3,1856,64009,64023,5,133982102,295072153,291088158,332381535,343700898,1147397,7,4489,8215,4505,6364,801,7138,2659,1,64499921,1028357,4,1024,16009,8033,8034,3,253250713,26186657,336888290,9303,1,99,2,88008140,306662627,8335,1,99,6,199493833,1327046602,581032793,61929441,1150229730,173124387,9219,1,99,6,95203465,94334289,40748503,378629977,42827102,194365923,8280,1,99,1,52560908,4,100946930525785,1397416490591,62840058000994,49539211617891,0,13,48697086553,12470182495,2414822486,7333930457,13717321311,6113121890,14966589027,32449767391,6076819426,14207428579,480114787,42352015523,27426896099,0,12,31767208534,6036719011,26507916889,31802058335,82036934242,37370574435,14393563043,27113658335,53099808738,52127385762,43512572067,16751380707,0,12,29464752735,15151137443,6342259798,17493665049,35039774102,4137477529,12961306201,1698621219,1570101217,37357635554,75708578,15650400419,2,123161856,24697217,12,1938088534,25424982617,35507581535,32614396515,10788296089,1793054114,1213343139,3596330591,16638482019,656529377,17667315874,13520152739,1,4914561,14,3809526559,7589524895,1346348449,284505561,19462870617,14185154143,83207231074,25185437283,2724153247,47175329762,11200464867,434255971,53493581986,2276567267,1,27308929,8,46448219737,72538945119,81981306466,28069684835,39914973151,42855159778,8614172834,26135431395,0,9,565502937,2166982239,15639361122,6852941411,21123114913,34990479266,40815130786,40370514083,25439869155,2,136234624,63815425,9,3654505561,7942731353,533087838,50546378335,18322225058,33188886495,173602915,735205538,9276672227,1,3712513,11,62723428959,27466048099,5509956697,4278613398,22428513689,6857840034,40571922015,7101011555,48631293922,6132308067,4286245091,1,1095809,13,4646253657,2430162326,730388063,30516008545,36101408354,7115691937,6470502306,13068093407,43421628386,33548699747,22059219106,76119873699,57283094755,2,248957568,188515841,12,6912045663,10187973283,425407449,958256222,3351320153,1636677212,50089711202,42912560739,35556546530,37195585698,35642849443,17249675491,0,11,36676391519,8740639331,320529814,20764558937,635373150,9633060451,1345648546,1987201123,13810477218,7888296099,6140655843,1,36860417,18,7317099939,4257404377,1714578910,2927928799,31427212889,23832933982,39879927391,68727785058,48579892835,10441717662,10486425505,23364929442,16365377503,29875116002,8386566115,44170893474,44456732835,22583740643,1,40509697,16,26492293721,29208785503,10139656867,1388307542,5297239199,1815049689,392476249,16152094306,20811155043,6344931103,15642683298,3024099298,13740480611,34978478242,30800783523,7903766755,0,15,334561878,18130465375,6915109849,7899284574,3710535062,3659310489,2362803615,10690545247,27509376611,16585144290,40294877155,15680383075,8644815010,61336074403,41953392867,0]
private theorem ok_23 : checkLeafNats true 21578 G_55 L_23 = true := by decide +kernel
private def L_24 : List Nat := [1000000,0,0,0,4,95392990739879376755805,107111992671358610070630,79507753764053808264235,117790315617344967515239,23,48025,6,1024,16009,8025,16031,8034,8035,384042,3,3904,128009,64017,384076,3,3904,128009,64021,192003,5,6976,32022,64024,32025,96035,384050,5,3904,128009,64017,192027,192035,163,2,88,99,3974,5,265,3210,268,2018,2019,197,3,88,89,98,128034,2,11968,64015,51281,7,2752,12823,12824,25625,12831,12834,12835,192005,5,6976,32022,64024,32025,96034,240066,7,21504,16012,16017,24024,96025,24033,48035,128068,2,11968,64019,384010,4,10688,256009,64012,192035,96009,5,6976,32022,16024,32025,48031,384084,5,3904,128009,64021,192027,192035,153617,7,15552,12823,12824,25625,38431,38434,38435,384012,4,10688,256009,64012,192034,15364,4,1856,2569,2572,7714,256100,4,11968,64019,64024,64027,149,1,98,240098,7,10752,8012,8017,72024,48025,72033,24035,147,1,99,26,2266038295,8774860824,4240863257,1388171295,5505069090,5835456547,10055041631,11562652258,1922745442,7940719832,1231816098,1959683543,7695427032,5507646943,7890462179,4360332824,5779740185,1207277087,28960744995,16348710489,4160525915,9983403615,6730225250,1077024739,10871285923,9255856355,1,25843648,50,15360256,7,10752,8012,8017,72024,48025,72033,24035,7,160605120,108090065,358387539,81251992,40826137,6796769,82475619,3277057,7,2752,12823,12824,25625,12831,12834,12835,7,225266816,174247372,408785880,220145753,231472353,595891298,176493731,3276930,6,2752,12823,12824,12831,12834,12835,7,211480896,998053071,16802006,77596824,548237721,97309986,200103075,8707,1,91,7,66513664,651990991,104883864,341608859,328307359,141778337,612158627,24576068,3,3904,128009,64021,7,42763840,786250121,1207509,395727193,1168810971,203306591,141371042,24577029,3,3904,128009,64021,7,397425344,39678857,48692044,18685401,869838107,358035361,287172323,12294,1,95,7,1962688,450239945,239112849,270254423,190784792,242631391,1346694754,24577031,3,3904,128009,64017,7,388591232,184800329,197032140,78399958,438109017,66304417,596617186,8456,2,89,95,7,42036544,393786057,372827349,421485529,455874079,707832609,758053666,24576265,3,3904,128009,64017,2,85098193,491787935,3076360,6,1024,16009,8025,16031,8034,8035,3,35509775,783267544,570684195,24576066,5,3904,128009,64017,192027,192035,4,57044608,348178377,26565016,299616163,8192138,3,1856,64009,64023,4,246831128,448178521,272672418,5972835,8192259,3,1856,64009,64023,5,111996367,15844439,106432088,97119202,18083,8459,1,95,5,77247313,321913499,807410015,73488418,1279467491,9830535,6,5696,102409,12817,76827,38431,38435,4,54395735,397272,230758623,203069346,8332,1,95,7,20087040,628789001,274510988,266714833,528624598,497476379,625351521,8269,1,91,7,82348992,86963340,68260369,357700951,203423384,550120290,186308067,8334,1,91,5,75352906,219104089,118474523,387328479,13376865,24576065,5,3904,128009,64021,192027,192035,4,43075328,220339721,27512213,44211288,24577100,3,3904,128009,64017,4,6020113,3266395,83126623,1384037921,24576079,3,3904,128009,64017,2,1094284425,235024355,24580368,3,3904,128009,64017,1,103839697,24576519,5,3904,128009,64017,192027,192035,4,1231192,65754457,286341407,629635107,16384128,4,11968,64019,64024,64027,7,112515264,29524364,310705935,131637334,597080,146144609,294451746,1966225,7,192,12823,12824,10265,7711,7714,7715,4,100031575,106204312,139392665,186252515,9217,3,88,89,98,4,26198486,153096153,221599714,138730403,8193089,2,11968,64019,4,94678102,298043608,9972313,650462882,24578192,3,3904,128009,64021,3,100997514,281738837,559095583,9832578,7,15552,12823,12824,25625,38431,38434,38435,1,59713695,10386,2,89,95,1,204117719,3074188,6,1024,16009,8025,16031,8034,8035,4,557647896,1260901785,920858591,836073698,1966598,7,192,12823,12824,10265,7711,7714,7715,3,423294680,103374361,395317218,10246,2,89,95,7,140473088,189530897,326248725,169987670,23840024,765398431,676157730,9218,2,88,99,3,37160662,181048281,44566242,8193090,2,11968,64015,5,8392022,518343576,189924569,483026978,214120675,3072147,6,1024,16009,8025,16031,8034,8035,4,52630871,357946777,752230559,388990371,1966349,7,192,12823,12824,10265,7711,7714,7715,3,258642776,18236703,123429858,8714,1,97,7,55401600,356977112,937448985,638529627,216610143,404853986,58730979,8462,1,97,4,309684170,207858969,149863195,193652063,15360532,7,10752,8012,8017,72024,48025,72033,24035,2,274798289,115873635,8273,1,97,7,50178944,248965199,651293267,315176855,68306200,188047842,663078435,24580116,3,3904,128009,64017,6,191455360,287772745,153707852,197763160,374497371,438196194,3072277,6,1024,16009,8025,16031,8034,8035,5,146117644,4532179,107307928,119443609,487464994,8192070,3,1856,64009,64023,6,146354518,131858008,142679449,505684895,224497442,281255843,16384261,6,10048,192009,64023,64025,64027,64035,3,338946655,70042210,186226403,24576517,5,3904,128009,64021,192027,192035,4,30088984,98519327,142621346,17900643,1028357,4,1024,16009,8027,8035,3,150783129,120427554,76460707,24578070,3,3904,128009,64021,7,184567744,63036108,1020694607,30243347,138678551,83163800,402668953,16384534,4,11968,64019,64024,64027,5,78087689,108114069,42317270,25005657,70235042,0,0,10,13246845592,7868281506,1462932131,8717616216,24746829145,43801544287,2262148831,14765119455,2300155873,6412003299,2,301754433,494827138,6,51233489503,12845019800,17501156953,53302867554,8414058463,55619160035,3,39929216,236489089,313051458,13,33222857311,12886135448,197575768,4941612127,13538047382,8080545241,978687451,60065371,8439846619,4109121503,17563957217,35214534626,29693638627,3,205317696,694015745,115223554,12,18547221151,24626632025,3148375577,2597676635,34136225375,14271813218,863684577,15403501538,6182930403,29714245794,2362661027,22531102947,1,54753792,14,4129436255,9420427935,2506327135,12479268185,7265777055,2301605336,3415684632,3916453403,11796850265,32604227167,30270920290,24784267235,3353458851,8565373155,2,33284608,66959554,6,1317959001,23751099993,28074620511,28563916386,45267085279,33274189795,2,164945473,437752130,9,4007486882,14191154713,21494290009,26079995487,22941554274,6438119135,13486794719,15357655010,8263190690,4,223341312,58807235,401221505,58849602,9,8862929503,8995619466,11516646745,16987121241,46045427295,45077165666,6852429791,6243674083,36737669282,3,53167680,77919681,56251650,4,59446551135,29426435481,5391947298,17496004578,1,50857216,14,11026276959,254825878,1630123423,22937150882,24074139043,4351088089,10179020323,4213499481,22203119195,26625324642,22833919967,59606743010,2131630051,17540700387,3,174372291,342609409,574091074,10,1524212319,2291139225,2276090961,2325714467,8813332063,13580580450,6215526370,15389550563,2642491555,15408756963,0,7,3811660383,2095465887,5301839394,14283265634,12170205151,2201266338,2609191075,2,8052608,205831554,15,4482454614,12634944923,3380663768,16472761880,23659460121,43449136674,49378735651,21699999321,30660638303,87172990562,3110647395,21682120671,22832420834,76606384290,40039930083,1,238838721,11,14715773535,1098764953,6626772313,4235335065,7994017369,29908842079,15275026399,3235887074,8726812643,19937667234,2201188515,1,940673,14,9731981919,1748350033,16126608483,3320444249,118625691,11320063394,2071152163,3601458777,11489023583,5770835554,17688266719,22011705314,2251360227,17842284771,2,53754881,127209538]
private theorem ok_24 : checkLeafNats true 21578 G_56 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,0,721516,270504,4,87479540040485701411924,88497102200562201324686,95945911870041358052490,103836830906864132351131,22,96002,5,10752,8017,8020,24025,24028,512003,7,26048,192011,320015,64020,128025,128028,256032,51205,7,3648,12811,12815,12820,25627,25628,51232,134,1,92,15369,4,1856,2569,2580,7712,384042,3,3904,128009,64017,230476,7,5696,102409,12817,38425,76827,38428,76832,384012,6,10688,256009,64020,192027,192028,192032,96024,5,2368,80009,16013,48023,48028,205,1,96,4057,7,265,141,2834,407,1625,1243,1632,3981,6,265,3218,276,2011,2012,4000,4025,5,265,3218,276,2011,2016,384025,3,3904,128009,64013,51249,6,3648,12811,12815,12820,25627,25632,128034,2,11968,64015,128035,4,3904,64011,128015,64032,128017,2,11968,64011,128113,5,5696,64011,64015,64023,64032,244,1,91,64098,5,4416,48015,16023,16025,16032,384068,6,43968,64015,64025,128027,64028,128032,25,4723478543,8771571732,4739850267,12535492636,31683993632,35955982927,3135619665,1768383065,46609764956,42667905632,555025229,4787278676,7320372057,5029208928,8789746769,5031765081,18499331163,869377116,18827064416,1391101207,6966236636,6870910432,17698584155,14622500444,12259432032,1,237451456,35,24577088,5,3904,128009,64017,192027,192032,1,64485657,261120,6,265,3218,276,2011,2012,4000,4,301129737,251169435,49225180,1041503968,8192257,3,1856,64009,64023,4,312090701,307150809,177474204,292034464,8705,1,91,7,67104192,493513611,216391122,308232596,15858135,810157147,1123527712,8192130,3,1856,64009,64023,6,46464128,425931,353733393,266172306,336922007,154054169,12295170,6,3648,96009,16017,16020,48025,48028,3,94103385,538186011,349476064,8192067,3,1856,64009,64023,4,452158025,827264017,813576153,1344444384,8192515,5,5696,64011,64015,64023,64032,6,1239819211,537949647,135634457,1372267035,148714588,1722678944,256003,7,265,141,2834,407,1625,1243,1632,5,999357837,854647897,3494692635,275862684,1510940576,258051,5,265,3218,276,2011,2016,4,413981069,357956057,1299935131,1367052576,990211,4,1856,2569,2580,7712,3,184409049,204523356,305257056,8324,1,91,5,453174729,293511569,208440601,324093339,117295900,4096261,6,4416,32011,16015,16023,16025,16032,7,345603200,527485773,547187023,1637191570,1629846491,1870775452,1798439584,24577093,6,43968,64015,64025,128027,64028,128032,3,240806545,111954780,203382240,8194182,2,11968,64011,7,88416832,1457639563,3104653263,115403737,531553563,544273180,1811797600,4098183,6,4416,32011,16015,16023,16025,16032,4,17940813,415171993,408659291,298838816,24578184,7,19776,192011,256015,64025,128027,64028,320032,1,282406048,12290185,5,22592,64009,32013,96023,96028,7,24472512,201950665,5384333,154608017,429331287,70021145,411336288,985226,6,1856,2569,2580,7707,7708,7712,2,44574745,350227484,49154187,6,86464,128009,64013,384023,192025,192028,7,51701568,292612169,440168141,230169177,702249627,902393756,724557024,6148364,5,10752,8017,8020,24025,24028,3,196773391,75306260,38525408,6151179,5,10752,8017,8020,24025,24028,4,621288335,392188497,111135449,172643680,24576140,6,43968,64015,64025,128027,64028,128032,2,38463825,16004384,8196365,2,11968,64015,7,231023232,696197131,459490127,36320985,409342683,516349852,1721921504,14745742,7,5696,102409,12817,38425,76827,38428,76832,7,29188288,746642185,195811661,109786513,281528473,238738204,490310560,14746703,7,5696,102409,12817,38425,76827,38428,76832,5,1688623817,213819213,300314009,938999707,1361631580,14746640,7,5696,102409,12817,38425,76827,38428,76832,7,252733888,109781833,961948811,1907916047,663507863,356643547,918101728,14747793,7,5696,102409,12817,38425,76827,38428,76832,3,192112973,73962905,444400220,12288274,6,3648,96009,16017,16020,48025,48028,5,1180099915,847730063,135007641,145678876,114421088,983187,4,1856,2569,2580,7712,1,110440473,24576276,3,3904,128009,64013,5,13047817,323925393,26308818,238277724,282139360,24577109,3,3904,128009,64017,5,914963985,8723033,470091995,91246044,1564136480,24580367,3,3904,128009,64013,5,285681920,116664265,832119437,148513691,409198044,24580369,3,3904,128009,64017,7,180192704,390457993,30658893,38845521,72793371,1287061532,569168928,32768531,7,26048,192011,320015,64020,128025,128028,256032,3,201633753,14173788,45822304,3,3615189349984,74968898045664,122332824545056,0,14,21133840985,79247422048,466703183,39359804252,19901821792,18496091296,4352562459,24491681371,22898665052,14576973408,84426847964,55771744028,103667283744,40379336736,1,102051585,19,2441539616,6417035851,20712665684,9978294873,15530050140,3334730336,57838592731,39964783452,28132877275,6609302624,5105865881,36268013147,1266533984,17574643419,91783952092,46050301664,47612655388,3253827360,13283649568,0,20,3096740429,3543597664,18088178395,2912535260,73961477081,126719468507,6104327132,39659545568,4263326801,3008517401,5758137627,2405865049,23978149468,29299508832,12800018139,11085854428,97307240160,10410489628,40193775392,56887183392,0,15,2599481937,26496283225,51383661152,873129041,3506467929,9438815323,6747665500,29741454492,96269178016,1876935963,23010088539,38512096860,47833790048,10394355484,81812997920,1,93746370,19,482783836,19966780000,25623261901,18049364697,76386591451,319456077,8194089820,29076116320,6724932569,3958424539,849536601,33802319451,22573078108,32594294368,3305510619,17291523804,16195200736,16929720092,45004273440,1,157515202,10,1915748960,30223925979,5185012448,18447131740,37471732892,19246957728,11708519708,7385237084,47145416411,40292292380,2,142810307,69943489,14,7093690971,26613637724,35740570208,748565325,12494619483,5008540512,22189245532,61147927708,54004343968,30238127705,9979008603,23440787163,38842472160,71441549084,1,358072257,11,35053306464,19085824987,4715873372,4664915040,14850020505,17342633116,3732604187,16922121947,27034367712,18589886240,37187356704,0,20,9318359641,10458575451,119094882912,14239195981,17792484185,4185969499,41585480544,4151596113,39148729436,17693865115,72708895900,6183490720,2553173276,6692312665,18816001627,14294120028,5974447712,48911750880,44960188188,21974038304,1,437974147,16,71418102491,14553613133,24079614812,1786291040,74269991899,5110330457,45946414233,8868431004,13059912864,7699436825,492246299,4779243099,42836452956,30499071584,45786986208,30225815324,1,334652803,8,1245967181,7834051665,2215547993,13539411104,16450086491,5743535708,11770041952,3498194651,0,21,628363291,14431625248,66915918425,46526190176,42023121628,20773163853,36155773785,38180033371,67955340128,72905262041,22790886363,105620960220,151052899483,1299768476,182403212763,64197842400,28531578457,66836616795,30788744800,143539717856,3353483040,1,273617537,18,5370892896,1189106509,44987012057,78020457435,12631356497,13080978521,12034704475,287269980,4783240288,4285551897,15392659036,34750928480,3907233499,16345401052,69041829600,3507865372,44068120352,46299998240,1,126362049,18,73223475808,10465202893,34301506267,862237517,18550780764,37634282336,10281620569,62054737052,2109080857,2125624603,18354156828,27042702937,7332001376,3735901915,106228164316,41291216608,81910482716,128960100128,1,476269889,23,2538221577,6461349916,143356645961,107596542539,31484924505,82591220315,56804692572,30876820064,29033116753,22818833497,37617857627,5775070300,59386078304,12855084185,5949474395,16492594780,36485359200,16568383195,25979434716,78151735008,5330802460,43311376160,55936735264,0]
private theorem ok_25 : checkLeafNats true 21578 G_46 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,0,941625,413068,0,20,1280001,7,174912,192020,64024,64025,448026,64029,128031,384002,7,44096,128008,384015,64020,192025,192030,192031,48003,6,1024,16008,24015,8020,24025,24031,25604,5,3392,12808,12815,12830,12831,64005,3,2496,32008,32031,7046,7,5192,1035,11599,852,3545,7070,7071,320009,7,26304,64020,96024,96025,32029,64030,128031,512042,7,8384,448015,128020,192024,192025,384030,192031,128012,4,11968,64015,64030,64031,896025,6,32576,64011,128020,192029,192030,192031,128017,2,11968,64011,128068,4,11968,64015,64026,64030,96098,5,4416,48015,16023,16024,32025,320049,7,11968,128011,32020,32023,64024,64027,32031,48050,5,1024,16008,24015,8020,24030,128034,2,11968,64015,256076,6,11968,64015,64024,64025,128030,64031,197,1,90,102410,7,6464,115215,25620,12824,64025,76830,64031,217,1,93,27,2225598464,11327184911,7410724884,6204784665,1321111581,11798646814,1109643295,23152701967,13960925716,1124979224,73343169049,12789465630,41098465823,57191727823,12127732436,19768300251,82659648222,5486769437,2039461343,3706394136,5494691358,4175128095,15794042527,17761646299,30783411933,18841474783,7313987422,0,40,10368,1,94,6,121055296,115501007,51629140,275970328,226116763,871816350,9281,2,88,94,2,147338137,464103967,8706,1,91,5,344403403,28317460,76180505,73578781,254427615,10242,1,94,7,8077952,1435497288,432777035,303584665,633012890,113932379,324135517,10371,1,93,4,375585623,963497497,1065912478,205334623,20480132,7,12864,96015,32020,64023,96024,96029,192030,5,46120139,25421719,4325977,41422813,380386847,6560772,7,6464,115215,25620,12824,64025,76830,64031,2,163617369,48127071,20480069,7,12864,96015,32020,64023,96024,96029,192030,5,6647368,86629515,826198927,148893593,363404382,10245,1,93,6,49486912,23851208,1421215567,32637012,740501655,87310174,8326,1,91,2,747576591,164989149,8196359,2,11968,64011,7,429180480,26965576,649846735,557055640,498191513,399894171,523149534,8193095,4,11968,64015,64026,64030,4,351513431,99913818,40418971,479166175,6145096,5,4416,48015,16023,16024,32025,1,12449241,6144265,5,4416,48015,16023,16024,32025,7,373005824,1717573896,3633984847,468281048,26805850,1843708510,906367967,8194185,4,11968,64015,64026,64030,4,327949768,900489163,1197600911,1329214046,32772362,7,8384,448015,128020,192024,192025,384030,192031,6,235759104,445117384,2707993103,204777940,2100934814,206023903,32769099,7,8384,448015,128020,192024,192025,384030,192031,6,2145851727,522930712,260053081,577634781,767263070,181152159,57344268,6,32576,64011,128020,192029,192030,192031,5,41422792,982951627,1833224591,346951513,704471838,16384141,6,11968,64015,64024,64025,128030,64031,2,204295005,308954782,16386186,6,11968,64015,64024,64025,128030,64031,3,292516631,56848473,310712606,16384078,6,11968,64015,64024,64025,128030,64031,4,12719880,464947211,580818137,304131294,16385103,6,11968,64015,64024,64025,128030,64031,6,491457216,35733896,437642895,496921940,358267677,450123358,20480144,7,11968,128011,32020,32023,64024,64027,32031,4,596158024,19704911,36602586,368749983,3072080,5,1024,16008,24015,8020,24030,7,369088064,662818760,1925682443,301174159,411842137,410885146,61963423,32770193,7,64576,64015,128020,64024,64025,384030,64031,2,211427083,58859737,3072529,5,1024,16008,24015,8020,24030,5,1233999375,339103380,749621401,410914461,672787551,8194192,2,11968,64011,2,139200665,228080602,4096263,3,2496,32008,32029,2,208960395,429470223,4096071,3,2496,32008,32030,7,81830080,1325438408,1266408527,662719252,1647138137,981555358,1185242015,8463,1,93,7,67082624,1284593160,557805775,755833876,609293144,185386011,1682776863,8274,1,91,3,150445847,374761950,367690719,57348367,6,32576,64011,128020,192029,192030,192031,7,391006080,2748733707,189345753,925962906,499368477,2011001502,776769695,32769041,7,8384,448015,128020,192024,192025,384030,192031,6,110669184,635773320,1979667727,115018196,52654615,782870046,16384137,6,11968,64015,64024,64026,64027,64030,4,231869007,178311705,195955358,706305759,8330,2,88,94,3,38929177,95445341,112662495,1640595,5,3392,12808,12815,12830,12831,2,104197598,86637407,9218,2,88,94,4,124024395,15262743,387129754,6906843,8192275,2,11968,64015,5,184405963,515115860,168241693,128433566,200108255,8192147,4,11968,64015,64027,64031,1,105552031,40960145,5,46912,192020,256024,64027,512030,1,5332953,11,14580613898271,181424097567455,890467062838238,145537394169113,238729629230367,66994305275481,677017895503454,455084791805535,499737541523358,980060415825823,274538095462367,0,5,22114334,1332380638,27796071391,27157771806,29285345182,0,15,111214875144,2421699102,27362656799,96530150091,21510685401,19516065239,9021228574,11484173855,19057546843,25306498653,11559147166,41757210271,26831394526,27105245023,13553440671,0,21,2684133407,83652981256,80809374219,176413151759,66467635742,64995451423,111851434699,53483979471,24611357401,85970367198,57552102366,21110764511,81555330519,26481530329,49232553439,34955982366,52663076383,40570730074,17440835163,9596028510,94310053599,0,11,2956603417,16041750559,103056192030,3276636875,27270800335,24225973215,10270512415,10896713175,1004799519,1566422619,20737680990,0,17,6160355358,3942621215,181916627467,19322208793,11230237214,12213031455,20795433675,611091166,38597878495,17381237726,37814826455,16005482009,57356019231,6532990554,32609261279,30423447391,2893445022,0,15,1972949023,29553144345,80954364619,16586330841,129011520222,52306485983,18362950942,68874069463,13923801,69531153887,97019422,29168866909,13261469343,52706178910,43421427615,0,16,613396511,45708497433,2815758875,7041634847,12570510027,51643147215,61621527513,41538659295,14970664413,31252719070,34682922526,9022268959,16592488025,26265151071,3858994846,4962662237,0,11,15513371161,44914840094,18509087705,28549461463,15092213209,16553121247,19062396446,31661606431,3019322974,16827893343,52355823327,0,16,895926297,40144622105,18749571615,23664026315,21520544475,117365523166,185466377167,1096311775,7491966239,43650242007,6112478681,61706954207,14760490526,13731010079,16069723739,34147776414,0,21,4950024217,19378311705,35198677534,3437404703,23631192779,22502544093,28770226911,149974098895,144411059162,42941146075,48001050071,7731201497,55732250079,66392716830,29744313887,18801808987,64479291034,37511419547,17668405086,29603542942,9926330271,0,18,10953285657,6393573407,2267365896,47230874137,13702017562,8241742366,65936077343,8375718622,379822474191,181398139870,23318775255,16273978847,3140535833,4408841758,36611892767,1289799257,146466399,26207176606,0,15,509415449,38017053209,8745722399,69005730507,1953821402,135263351518,38043828959,22373143838,85119088087,16258942425,1721005661,12790085214,20760954527,93898589919,4083103582,0,21,12392189977,754196510,12526743583,13949223432,72607179279,608551449,55190262302,35128369695,7039103963,10782749662,27985486815,21724935454,49202116055,31516009949,59286271455,22417049113,8930350622,34076087839,6094919257,11577624154,31277528669,0,18,99508249,7231402015,44311380495,76888777241,36730937887,20963365579,909316825,17024230367,2303083806,2848118047,3090748887,30056445470,39568985,2095547997,1720530527,2606552734,18337728219,39332054750,0,16,27331613195,124531868185,13329039903,8424620747,31498122199,38157226975,46044570910,33277691354,70265091547,48797054489,60538930718,104330253918,39015872159,9649604317,92629075679,79430215582,0]
private theorem ok_26 : checkLeafNats true 21578 G_57 L_26 = true := by decide +kernel
private def L_27 : List Nat := [100000,17806,99580,254134,0,20,256001,7,35904,192011,128024,64026,64029,64031,128032,256002,7,35904,192011,128024,64026,64029,192031,256032,128003,7,3904,192011,128024,64026,64029,128031,192032,16004,6,2432,16011,16023,8024,8026,24032,128005,6,5696,128011,64023,64024,64026,128032,128006,7,5696,128011,64023,64024,64026,64031,192032,128009,5,11968,64011,64024,64029,64032,128042,7,5696,128011,64023,128024,64029,64031,192032,128025,6,5696,128011,64023,64024,64029,128032,128017,2,11968,64011,25668,4,2752,12823,12826,12832,256081,5,11968,64011,64026,64029,64031,256098,7,11968,64011,128024,64026,64029,192031,128032,128049,5,5696,128011,64023,64024,64032,128050,6,5696,128011,64023,64024,64031,128032,128034,5,11968,64011,64024,64031,64032,128076,7,7488,64011,128023,64024,64026,64029,192032,197,1,90,217,1,93,64012,7,6592,96011,96023,64024,32026,32029,160032,20,3648294912,12804415499,6654431256,11350470685,5525819423,195870752,2058552023,5932679896,14544544477,2516947679,9349415648,2013545944,1134892512,5641819674,447809053,722458144,660227738,5227517597,2607195807,7907055264,0,39,8194176,7,1216,128011,192023,64024,64026,64029,256032,3,15420823,10133784,31349088,8193089,7,1216,128011,192023,128024,64026,64029,256032,6,155684823,46186008,21033562,76431837,46457951,186472096,8192514,6,1216,128011,192023,64024,64026,192032,4,3008919,3417176,13025370,8866592,8194050,7,1216,128011,192023,64024,64026,64029,256032,5,50252032,24405783,3728474,44602013,6881631,10371,1,93,6,1502982411,759992279,381243992,414416986,642458717,1110277856,8192132,6,7488,64011,128023,64024,64029,128032,3,39737035,20785949,4432735,8192069,6,7488,64011,128023,64024,64029,128032,4,14960587,10875672,4544861,12232351,10245,1,93,4,10268567,43029786,2909149,12959328,8192134,6,1216,128011,192023,64024,64026,192032,4,34354391,35538968,8285341,58909152,8196359,2,11968,64011,6,206156736,194965067,34036247,42131672,4332442,52599391,1639495,4,2752,12823,12826,12832,6,96309963,58463575,14295064,4492570,18065245,34600927,16384264,7,11968,64011,128024,64026,64029,192031,128032,6,175003328,129162251,49528983,110549658,80811167,78383328,1640584,4,2752,12823,12826,12832,4,132049547,4348634,19766175,18680992,8196361,7,5696,128011,64023,128024,64029,64031,192032,6,254022848,66406936,225121050,232339997,481026399,112124448,8193098,7,5696,128011,64023,128024,64029,64031,192032,6,33889111,124295256,74241178,141499485,278228319,227170656,8192267,7,5696,128011,64023,128024,64029,64031,192032,6,2292544,68295639,222578904,154558173,171689503,343919456,8192268,6,5696,128011,64023,64024,64029,128032,6,110976320,210208971,73409431,63329176,59342298,116610784,8192141,7,7488,64011,128023,64024,64026,64029,192032,4,23011840,22928088,63766749,93000671,8194185,7,7488,64011,128023,64024,64026,64029,192032,5,325132032,158752728,52678557,303466719,150622368,8192078,7,7488,64011,128023,64024,64026,64029,192032,6,44491351,43992472,48840666,29083613,45180639,56897696,8193103,7,7488,64011,128023,64024,64026,64029,192032,6,50491415,172198232,163246298,115976285,115159263,400154656,8192144,5,5696,128011,64023,64024,64032,4,17279115,25498519,29940184,49743840,8192080,6,5696,128011,64023,64024,64031,128032,4,77634507,42533208,24697053,88613215,8192529,6,5696,128011,64023,64024,64031,128032,3,101248664,115084317,88333728,8194192,2,11968,64011,5,91648384,185870283,14784151,61952856,67902816,16384263,5,11968,64011,64026,64029,64031,4,156883339,25839383,65663002,50837152,8192071,5,7488,64011,128023,64026,128032,5,433920,106008779,35891671,14620701,22705695,8463,1,93,4,475575563,319318743,162496154,66183581,8196367,6,5696,128011,64023,64024,64029,128032,7,141355584,871745931,408935511,408354520,226559770,248454301,1155117664,8193041,7,5696,128011,64023,128024,64029,64031,192032,1,633112,8192136,6,7488,64011,128023,64024,64026,128032,4,14491479,7501272,6550042,26726559,8192137,7,1216,128011,192023,128024,64026,64029,256032,3,144409112,86043551,275634848,8193026,7,1216,128011,192023,128024,64026,64029,256032,2,15942976,41474842,8192274,5,11968,64011,64024,64031,64032,5,50878080,250581131,59957016,48052893,138509088,4096146,6,6592,96011,96023,64024,32026,128032,6,100833344,81394059,11494040,4802842,45213789,37828768,4096145,6,6592,96011,96023,64024,32029,128032,3,3973274,52073309,13512544,8275,1,95,3,9078283,105583962,10182752,8708,1,95,5,54493760,67671499,80392346,129576543,11668256,8454,1,95,3,74015960,82874847,53820128,14,89185079697440,171338385683147,91097530966746,47224002286304,22650936456663,75304332105178,111681429444061,54153722570207,10785380632093,19486397097503,425623889440,35624033544029,72531661690720,11264712607711,0,12,3685146647,6649802776,3233706013,20091601611,3636069082,2591552983,542651930,630154781,659224096,4924753565,3613005471,1511348064,0,18,7768961047,9862483992,1839292442,1003446301,9506181152,3593548491,1282061015,1717036503,573429274,6473426461,10134201887,3168605850,500491933,3580082013,4770608991,5362612064,6882887647,9751570400,0,16,1864179723,2354061335,2212249629,1805762592,3893859031,4952855258,2187756253,3593790175,348988888,2110285274,2721781215,1088796184,1862882848,151582365,7504098975,3642230751,0,14,9866780695,8476413976,1068441626,11219410973,9144414240,6973637323,250766872,1073600154,8063215261,1014531743,896272221,4510152544,3675924447,1196931040,0,15,3931725848,2358358045,707788832,302383819,2085061336,136344285,6521701848,1784866266,3815282144,10309469722,467871261,5591774751,5864466077,13508437664,5229660127,0,16,5757296663,4489924634,370954272,11484299979,212312791,46869852893,820327898,36595167,1192703514,155670047,16012832,160892570,1057052317,19811956573,884832095,1209694175,0,15,726741003,1328001047,1846575128,7923064858,4957429791,1712476888,2613961434,768266976,1880851930,1462838749,1711953437,1123632671,2506630813,448411487,1918924640,0,12,4360474647,5976703000,849661978,4708425757,1997692960,13965542091,1001666079,325682720,7324726941,1821574815,3660003168,2052470751,0,15,21282983947,17302601751,14956224538,7590793248,3249992395,10409415383,3745735386,3148834264,7595206112,4602570264,3128661530,16162768415,4754241184,4254832480,13007394783,0,18,4483710987,4162924567,1407889432,10165882906,11079421983,136179744,470594251,2481001176,10274136794,2487468767,410232279,4389688797,709735965,618505760,4982793882,8919443103,1149708125,6250817503,0,22,5417824279,9417289752,4414734362,3167682591,6384087072,7271228119,437560026,5074879200,1982838231,3136312794,5292000733,4227282399,1789617688,6425331229,14330844703,3616257568,3737036442,916895392,5274642271,4285470560,7371175903,18448078816,0,13,5580365847,4302426138,13640078027,1058030298,45858263773,20051415,1000355288,1320437274,1036420640,6914582173,127882911,18853951325,1469056991,0,14,2739613707,1290272791,2858864666,5822714583,23954136,40768218,1022984925,9407558368,1247217119,434091544,1985316381,1517995677,778090144,81852253,0,17,1470275607,2002190360,7732248602,6285443101,4823183391,1450783447,225805016,4189602522,3052372703,156198360,361649626,995386909,717456927,1074304669,833623711,1265035101,800069600,0,16,9437642763,10167877658,3588194333,10097905695,7163777754,1879360221,5278130911,740365024,363951576,1403270621,755852824,297379354,3093579295,5343434399,2893682527,357357600,0]
private theorem ok_27 : checkLeafNats true 21578 G_59 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,0,0,4,98112600001285805444108,48846131245773755470876,60033812129602431874049,100757324803022516176061,21,2304001,7,302784,64013,256020,192022,192024,768026,192029,96002,5,10752,8017,8020,24025,24028,61443,7,192,5137,12820,7702,15385,23066,7708,64004,3,6976,32022,32027,133,2,71,90,134,1,92,128009,5,6976,32007,32022,32024,64029,896042,7,15296,192017,128018,128022,128024,128029,256030,153,2,71,93,384017,3,32704,64008,64013,1024068,7,90304,64012,64025,256026,128027,64028,128030,768081,5,32704,64008,64013,192025,192032,153698,6,4544,12808,12812,25617,38425,38432,1536050,7,20928,64017,256020,288027,288028,192030,288031,384034,3,32704,64008,64017,768076,7,22208,64012,128022,128024,64026,128029,320030,197,1,90,217,1,93,128012,5,6976,32007,32022,32024,64030,1152010,7,60864,256017,64020,384022,192025,192029,384030,220,1,94,27,1353007121,5454458904,562683933,1401471006,22193328600,11641373,1365160478,309056273,415257368,9217696541,6342128468,3865748561,5472945240,3080602715,997721181,4376073366,11134514457,8747173150,67683741,2273011102,3980236247,793515481,2329224730,1899025948,19869861405,2993505885,28200146526,0,43,10368,1,94,6,104321046,279799448,293384794,518651227,375211420,124744734,9281,2,88,94,2,178933263,78289694,8706,1,91,6,510149384,680553995,100747545,316346971,300381662,27596127,10242,1,94,6,301354248,1486826251,562252433,8191894,138542043,1244825566,10371,1,93,3,171211094,250458712,460168606,49152132,7,31296,64017,64020,192023,192024,192029,384030,4,162428365,453172694,253520472,99768989,49152069,7,31296,64017,64020,192023,192024,192029,384030,6,7833479,333990859,308933583,101380180,503468054,617352414,10245,1,93,3,96388427,183103703,108175517,8326,1,91,3,168606859,453135255,5065439,24580359,3,32704,64008,64013,5,78644109,75354454,220995736,201966106,160112861,65537095,7,90304,64012,64025,256026,128027,64028,128030,6,22577805,388595862,963156312,174032218,73250141,377985502,9830664,6,4544,12808,12812,25617,38425,38432,7,71955008,911550727,56637196,102913617,572187993,166605598,366227935,65538184,7,90304,64012,64025,256026,128027,64028,128030,4,34165771,57776854,71343450,265013342,57348361,7,15296,192017,128018,128022,128024,128029,256030,7,187062144,15562696,70468492,146936465,529352472,223446876,333831134,57345098,7,15296,192017,128018,128022,128024,128029,256030,5,683781071,119375441,600069464,357506521,650051998,57344267,7,15296,192017,128018,128022,128024,128029,256030,2,295651599,24586847,8460,2,71,93,6,312371592,185462605,218752401,58812695,274682008,825269278,49154185,7,22208,64012,128022,128024,64026,128029,320030,4,50761293,326432856,87470618,566651165,49152077,7,22208,64012,128022,128024,64026,128029,320030,5,423566151,30295446,175266776,1023773019,815610974,49153102,7,22208,64012,128022,128024,64026,128029,320030,4,458149400,16989721,44801946,346377053,9830543,6,4544,12808,25613,12820,38424,38427,7,141941056,224036360,1127629778,763112344,83839451,555200732,517430559,98304079,7,20928,64017,256020,288027,288028,192030,288031,5,489457807,87969304,342403609,157741277,315532447,98304528,7,20928,64017,256020,288027,288028,192030,288031,5,98625035,179857741,180102036,170609496,427663070,24578191,3,32704,64008,64013,2,96117017,207391134,49152263,5,32704,64008,64013,192025,192032,5,186957199,121890513,55858900,68265241,117024925,65536071,6,27712,64013,192025,384027,192028,128030,7,86687680,160533064,820107149,574397201,823001561,796054043,556953820,8462,1,93,7,86356672,186605133,17453201,223912726,695511256,365708889,854529758,12558,2,71,93,7,894667271,1417678664,44388621,130492369,382215382,471565912,1108394525,57345040,7,15296,192017,128018,128022,128024,128029,256030,5,541336263,746126475,74438733,83952598,634630808,81920136,6,58304,64012,256024,192026,384027,64030,7,52109248,309018183,541078152,54184141,517606287,143952791,164372824,8329,2,88,94,6,15346568,68705548,270045009,80453913,67863452,157050910,9218,2,88,94,7,239562624,455516487,9919821,366183954,419245724,1329894302,739275295,81920145,7,58304,640007,64012,256024,192026,384027,64030,2,298506646,141856478,40960144,5,46912,192020,256024,64027,512030,4,33770125,55715738,150516893,303339422,8274,1,95,6,672582415,123136657,573290456,265732825,578885661,731217118,8708,1,95,7,282896320,139074892,237812369,178092822,240661912,156636889,810575966,8709,1,96,7,175974592,92969229,292533583,607235282,370785944,317899035,149775583,8338,1,96,3,20749783,469640413,166422239,8467,1,96,4,27556244,101181527,19533208,143300253,8275,1,91,5,224707403,55255319,291882264,100511261,64521310,147458196,7,302784,64013,256020,192022,192024,768026,192029,2,24644248,26542302,8270,1,94,6,12648640,25473425,118026516,496583254,519472153,237197213,8717,1,90,2,105434774,635626328,2,15068206732702,85791832151966,0,6,4877734749,54323598749,18260133401,2066851358,56356566878,18944235422,2,137026176,703361409,10,19708211678,129348350936,1967449368,7438759318,41201911192,47878641054,5542090265,79679698462,2054800985,18284730078,4,149224128,348708994,229976259,75338433,13,4627546966,14100239198,1331594328,3605148766,24321086870,11564660185,4635620888,33124402713,2298967641,28027631390,3448072029,22673201054,13238138783,3,163882688,190462210,297946563,8,10304775256,1845286294,1799562654,7316608536,536954393,58978076190,23601940062,30424000414,2,132453826,91998211,11,23847621341,16068035294,11370763352,5231678870,9776543129,2890642845,27677480350,4055901720,26642359838,3562448542,9189406429,3,373161282,33626243,225675329,10,2512765790,14634087838,5070022169,17546528286,20411172442,471361178,16038917790,3052984157,19280582494,9206495134,2,227473664,240544705,12,56400311000,51973096854,7375422872,16373675421,2974864921,19194828314,1033676318,4430169694,12513199773,38104237726,23259019038,34445887390,4,146330752,195300290,15426243,337108865,9,5294957662,2879772054,9696298392,22330906137,7803987485,3655460382,3299518046,6088771421,41023154014,2,156219714,331072771,9,4124066590,3194004886,1818768793,11848791454,9495082521,1978230302,13796345438,19593676445,8327104414,3,17494912,262110211,242163969,9,36100666333,1057944664,1673962590,5169255582,16547960222,20171486745,775726681,21087753818,21845178270,4,461288576,38716098,125659587,200436289,12,1248596766,26841076702,34707801176,21286069656,7023654302,11319576089,29455685150,14891939418,1789519451,14631183966,10564654749,31347345054,3,322989504,109663490,113087105,14,690492125,4083422045,18290148312,500495448,154768478,43379127454,3775431962,7104300318,7969506782,2904225304,16095958553,20051437086,29461403230,26873603741,3,222143232,137798979,116558465,14,15901377238,6429098712,15029990105,35208635101,1319457629,415819038,15140791706,57136530970,70833587741,23429547550,30471726686,306403165,23668795230,5328598944,1,157185985,13,9012187866,3640152797,12147036958,20862497886,6707787030,1970398489,2592949661,5544236447,407721496,11103827550,3283424925,16924989149,8110389086,1,81002243,18,4087279638,2712928733,2793698134,13231158110,3185595357,10903528534,11760194972,3032188317,10221983134,5961889183,1956529688,12885169689,11230340634,34071934494,29933115034,25110873758,2550282078,34644256670,1,211833985]
private theorem ok_28 : checkLeafNats true 21578 G_60 L_28 = true := by decide +kernel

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
    (hExcl : ¬ (0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ z0 z1 z2 z3 z4 z5)) :
    (21578 : ℚ) / 100000 ≤
      ((edgesOf true).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_3.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, -1000, 0, 0, 0, -1000⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun he0 hG0 hG => split_step ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun he1 hG0 hG => False.elim (hExcl ⟨he0, he1⟩))
      (fun _ hG0 hG => split_step ⟨500, 0, -1000, 0, 0, -1000, -1000⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_45 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_19 ok_19)
          (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 1000, 0⟩ G_48 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ G_49 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_51 hG0 hG L_20 ok_20)
              (fun _ hG0 hG => split_step ⟨295, 1000, 0, 0, -2000, -1000, 0⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_53 hG0 hG L_21 ok_21)
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_54 hG0 hG L_22 ok_22)))
            (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 1000, 0⟩ G_50 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_55 hG0 hG L_23 ok_23)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_56 hG0 hG L_24 ok_24))))
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_46 hG0 hG L_25 ok_25)))
    (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_57 hG0 hG L_26 ok_26)
      (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_58 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_59 hG0 hG L_27 ok_27)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_60 hG0 hG L_28 ok_28)))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
    hExtra.1 hExtra.2
    Helpers.prove_subtree
