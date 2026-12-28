import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_Proof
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
  baseFacets ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩, ⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩, ⟨500, -1000, -1000, 0, 0, 0, -1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩]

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
       (0 ≤ -N + 2 * c 1 + 2 * c 3 + 2 * a 0 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 1 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 0 + 2 * a 1))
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
      · rw [hhp_iff]; dsimp only; linarith only [hi4]
      · rw [hhp_iff]; dsimp only; linarith only [hi5]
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (19 leaves) and Proof of `OMA.solution` -/

private def G_7 : List V7 := initFacets
private def G_9 : List V7 := G_7 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_11 : List V7 := G_10 ++ [⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨500, -1000, -1000, 0, 0, -1000, 0⟩]
private def G_13 : List V7 := G_11 ++ [⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_14 : List V7 := G_11 ++ [negV7 ⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_15 : List V7 := G_13 ++ [⟨935, 1000, -1000, -1000, -2000, -3000, -1000⟩]
private def G_16 : List V7 := G_13 ++ [negV7 ⟨935, 1000, -1000, -1000, -2000, -3000, -1000⟩]
private def G_17 : List V7 := G_15 ++ [⟨-2590, 3000, 3000, 3000, 4000, 1000, 1000⟩]
private def G_18 : List V7 := G_15 ++ [negV7 ⟨-2590, 3000, 3000, 3000, 4000, 1000, 1000⟩]
private def G_19 : List V7 := G_14 ++ [⟨1095, 0, -1000, -1000, -3000, -1000, -1000⟩]
private def G_20 : List V7 := G_14 ++ [negV7 ⟨1095, 0, -1000, -1000, -3000, -1000, -1000⟩]
private def G_21 : List V7 := G_19 ++ [⟨-125, 2000, -1000, 0, 1000, -2000, 0⟩]
private def G_22 : List V7 := G_19 ++ [negV7 ⟨-125, 2000, -1000, 0, 1000, -2000, 0⟩]
private def G_23 : List V7 := G_21 ++ [⟨955, -1000, 1000, -2000, -1000, -2000, -2000⟩]
private def G_24 : List V7 := G_21 ++ [negV7 ⟨955, -1000, 1000, -2000, -1000, -2000, -2000⟩]
private def G_25 : List V7 := G_24 ++ [⟨-2050, 3000, 3000, 1000, 2000, 2000, 2000⟩]
private def G_26 : List V7 := G_24 ++ [negV7 ⟨-2050, 3000, 3000, 1000, 2000, 2000, 2000⟩]
private def G_27 : List V7 := G_25 ++ [⟨1085, 1000, -2000, -2000, -1000, -1000, -2000⟩]
private def G_28 : List V7 := G_25 ++ [negV7 ⟨1085, 1000, -2000, -2000, -1000, -1000, -2000⟩]
private def G_29 : List V7 := G_22 ++ [⟨2150, -1000, -1000, -4000, -2000, -3000, -3000⟩]
private def G_30 : List V7 := G_22 ++ [negV7 ⟨2150, -1000, -1000, -4000, -2000, -3000, -3000⟩]
private def G_31 : List V7 := G_30 ++ [⟨-240, 0, 0, 1000, 0, 0, 0⟩]
private def G_32 : List V7 := G_30 ++ [negV7 ⟨-240, 0, 0, 1000, 0, 0, 0⟩]
private def G_33 : List V7 := G_32 ++ [⟨155, 1000, -2000, 0, 0, -1000, 2000⟩]
private def G_34 : List V7 := G_32 ++ [negV7 ⟨155, 1000, -2000, 0, 0, -1000, 2000⟩]
private def G_35 : List V7 := G_33 ++ [⟨-1955, 3000, 3000, 1000, 0, 3000, 3000⟩]
private def G_36 : List V7 := G_33 ++ [negV7 ⟨-1955, 3000, 3000, 1000, 0, 3000, 3000⟩]
private def G_37 : List V7 := G_34 ++ [⟨-2045, 3000, 3000, 1000, 2000, 2000, 2000⟩]
private def G_38 : List V7 := G_34 ++ [negV7 ⟨-2045, 3000, 3000, 1000, 2000, 2000, 2000⟩]
private def G_39 : List V7 := G_20 ++ [⟨-100, 2000, -1000, 0, 0, -2000, 2000⟩]
private def G_40 : List V7 := G_20 ++ [negV7 ⟨-100, 2000, -1000, 0, 0, -2000, 2000⟩]
private def G_41 : List V7 := G_40 ++ [⟨1115, 1000, -1000, -2000, -1000, -3000, -1000⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨1115, 1000, -1000, -2000, -1000, -3000, -1000⟩]
private def G_43 : List V7 := G_12 ++ [⟨500, -1000, 0, -1000, 0, -1000, 0⟩]
private def G_44 : List V7 := G_12 ++ [negV7 ⟨500, -1000, 0, -1000, 0, -1000, 0⟩]

private def L_0 : List Nat := [1000000,0,365916,135021,5,100722969218949739525269,90781763480116904543279,105313293560271129756788,129644593570546395360499,129795151756753817781446,25,384025,3,3904,128009,64013,384042,3,3904,128009,64017,197,5,91,93,94,95,96,128076,7,2112,32009,32010,32027,32029,32031,32032,1920003,7,68928,64013,256020,384029,576030,960031,384032,3974,6,265,3218,276,2011,3999,2016,198,1,95,163,1,94,4018,5,265,3218,276,2011,2015,512098,7,23232,64017,128023,64024,128029,64030,192031,640005,6,27712,64013,192027,192030,192031,320032,320017,5,27712,64013,32027,32030,32031,708,6,64,88,219,157,287,160,384084,5,3904,128009,64013,192027,192031,384010,4,10688,256009,64020,192031,128009,5,10048,32009,32029,32030,32032,384012,6,10688,256009,64020,192027,192031,192032,1380,6,64,408,539,157,287,160,1920034,6,169152,256017,64020,192027,192030,192031,1920036,7,169152,256017,64020,1152027,192030,192031,960032,15364,6,1856,2569,2580,7707,7711,7712,141,1,96,25712,2,2752,12823,768040,5,70976,448009,64020,192024,192027,15362,4,1856,2569,2580,7711,20,3128909856,8482906698,24708289111,80247046751,125409260128,23076717211,46126936799,122717934304,12378350423,11714405213,14464341088,7219492315,5475014112,1147450911,12391974432,9998898909,10512996063,15906281184,7476176733,958900063,2,47071680,110043265,52,32768256,7,23232,64017,128023,64024,128029,64030,192031,4,333753815,96714590,277224031,82186208,4096257,6,2368,16013,16023,16024,16029,32031,7,162538880,250001865,107038541,36368337,318219995,1116397535,479661024,24577026,3,3904,128009,64017,3,98621632,117916183,73790232,122880131,6,63168,320013,128020,384024,576027,192030,6,105863232,493973641,169212109,91648401,221778455,594379614,8708,1,91,7,67355328,286028361,152540045,105320145,8470616,386550427,56105440,10245,1,93,5,116720000,279106377,421172107,468365595,151873248,24578054,3,3904,128009,64013,1,655883227,8193031,7,2112,32009,32010,32027,32029,32031,32032,7,379227008,324642505,2080606162,719128,1241216475,1297637919,367706720,8192072,7,2112,32009,32010,32027,32029,32031,32032,5,1566014665,272425165,521102482,1433140251,1820470367,254019,5,265,3218,276,2011,2015,6,9514560,589031371,136831447,103392859,51835678,255436640,24576265,3,3904,128009,64013,4,555131661,427000667,93510173,610163039,8192138,3,1856,64009,64023,4,1134973970,168550555,778266207,163703904,8192260,3,1856,64009,64023,7,22184512,142805965,257837912,471066267,614041245,296636447,272516128,24580363,3,3904,128009,64017,7,107325056,142913165,76591128,267925531,325306909,702987231,485116256,24577100,3,3904,128009,64017,4,483523465,583363665,521815963,114658911,24576077,3,3904,128009,64017,4,18601161,156909201,119122715,375659616,24576130,4,10688,256009,64020,192027,2,25278431,91402592,49153094,5,70976,448009,64020,192024,192027,1,57337745,8270,1,91,7,30352832,304354953,58791821,245371799,330264987,610774879,226826464,8335,1,91,3,250415247,1054097,117612692,8336,3,91,93,94,4,472039179,24677143,70610782,187436639,8462,3,91,93,94,1,373577291,24576065,5,3904,128009,64013,192027,192031,5,205301449,133012301,992605,76160799,109197088,254466,5,265,3218,276,2011,2015,4,264130507,50290381,117158811,21693279,42049,6,64,88,219,157,287,160,5,37531337,239412178,740016539,226341791,403102688,82048,6,64,408,539,157,287,160,3,285258331,31594653,26650143,122884352,6,169152,256017,64020,192027,192030,192031,7,171979136,588441034,23219288,358407325,136895390,295482911,786270688,24576145,3,3904,128009,64013,3,42317773,248471389,120035999,20482179,5,27712,64013,32027,32030,32031,3,61842449,725093023,186422432,122881091,6,169152,256017,64020,192027,192030,192031,3,465763291,451553631,185945632,9219,1,94,3,161280461,71684509,103575839,24580370,3,3904,128009,64013,7,75486976,454689611,547585871,464406939,368778974,536094047,837046304,122880518,6,63168,320013,128020,384024,576027,192030,5,435525131,590267599,92011611,50474911,1283808,8192069,3,1856,64009,64023,5,353732553,297310097,135441874,142477595,249165663,8194187,7,2112,32009,32010,32027,32029,32031,32032,6,524200329,185839821,616009115,433308061,566018719,592490080,8712,5,91,93,94,95,96,4,6929559,208507611,470642719,94830048,24576519,5,3904,128009,64013,192027,192031,3,136763533,18332372,80893663,20484353,5,27712,64013,32027,32030,32031,6,86957248,303916105,205368139,76453519,77269207,433765464,24576070,4,10688,256009,64020,192027,3,996433,385482267,523816543,32769104,7,23232,64017,128023,64024,128029,64030,192031,1,248905055,8339,1,93,2,550088472,335380637,10388,1,93,6,608127689,249944525,808370395,708055325,356790303,256914656,12290197,5,22592,64009,32013,96023,96031,4,133344077,266678875,12597533,190441375,990229,4,1856,2569,2580,7711,3,41404429,171488658,277455071,1638549,2,2752,12823,6,68477568,588232457,31259224,355427931,346680991,177736672,32769045,7,23232,64017,128023,64024,128029,64030,192031,6,14038592,313895896,110174491,202718557,106800094,135713823,258069,5,265,3218,276,2011,2015,6,10801472,127600969,111956561,271509272,76048862,3400544,206869,7,265,141,2834,407,1243,1245,3231,2,327862985,62375057,9225,1,96,3,48703562,96230299,295914461,8342,1,96,2,163616411,315368672,9303,1,95,3,102821261,4645330,40587231,15384,1,96,3,637729801,277193245,286663392,5,103923505456863,34714976311135,227076994418655,390565592999904,47277200287776,0,13,54033760861,22834258528,1200055389,40913908893,93489087963,57148306911,46324119261,59859855071,138874296032,114458388319,75419092832,86821599200,33394309152,2,106242944,50101570,9,40760947293,4615787103,18571932256,27243517403,53399668445,25422517984,48891287391,3168499552,2739619872,1,157999552,7,11260429149,1525191520,16000025695,18337826335,39355733855,33829558112,12452935712,1,383150784,16,36904051293,53276287583,57117979232,23704650395,12480381643,6262579924,15459668948,19033528027,40298747613,24805189343,35600910048,9455183709,37109057375,7290648416,3768555487,1290041312,2,79855232,70646209,16,5052223519,22385087071,13296558688,12306821975,5504152413,1495143263,8514433888,5916034523,18141238751,49321281245,15558182624,28699015005,65026205535,31004829536,29780985824,2817034272,2,105797632,115029505,7,20596769632,90150454747,3402192351,5505664543,13689267935,96628209376,25916745565,1,100316032,14,25774559840,30032577227,4994028383,10693874528,9850332111,28925277659,23608284893,5218637535,24383715040,30466271069,21926721375,17047832416,21714839520,11204646944,1,172790017,10,63998947936,2845254495,3679417184,33822663839,2991719899,7298328285,17095861983,21248177888,1775810399,4435482656,0,13,40605856352,25717285531,10203726687,30800429920,38140904607,29901805019,10608068317,2983237343,65352427232,5985474400,8347584479,13696264160,23242156064,1,83042177,10,736322144,45394145995,3079729887,7538250592,18767476191,7844066847,8933160669,11208279776,1173333983,2803042336,1,106241409,9,28236714592,2019046481,24767157727,8211781151,28353353437,1745598176,14710855517,35112322911,27065665503,2,65602368,84962050,11,89917846240,26466292573,69868835999,679191840,13681174237,44887164767,34624972703,12302751648,39053649887,20784383968,13019559968,1,192551680,13,23146938976,56313627339,7181431515,4946907999,6022701920,11206624207,9499599828,750011867,24691770847,5755754203,16218334942,12917630688,9041557407,2,24497858,32678465,15,1030479903,5496168480,4596060768,18614411997,9725530973,13933695840,44891350175,8012522971,4471830047,24664553181,14496339679,14134548192,13599696733,4335343455,16417777696,2,202141760,71333251,12,42481336927,21149147744,53073466011,31943930527,1672897184,5980021841,31184499807,7821849696,19923944991,16444237533,20882417376,30782814047,3,133739264,19850820,105999426]
private theorem ok_0 : checkLeafNats true 21578 G_9 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,0,0,6,90433433863085444099105,33886885474183257945211,42669677908143090564180,33131249846096690101274,36039236000473795648708,62677761101642074211608,21,768025,5,10688,256009,64020,192029,192034,384042,3,3904,128009,64017,197,4,88,93,95,98,384076,3,3904,128009,64021,192003,6,6976,32022,64024,32029,32031,96033,1766406,7,34752,217617,51221,307222,576031,499234,76835,198,1,95,163,2,88,97,768050,6,33344,128017,128033,128034,64035,64036,435298,7,24768,64017,76824,102429,128031,25633,38436,768005,7,23616,64021,128022,256024,64029,128033,320034,544017,7,54592,32020,32024,112029,64033,160034,16036,768084,6,33344,128021,128033,128034,64035,64036,336010,7,15296,40009,56017,96022,120029,72031,24035,61449,7,3776,10249,2580,15382,15384,23069,7714,80012,7,3008,24009,8021,16022,16024,16034,8035,8192100,7,397248,384017,1152021,2688024,1792034,320035,704036,544034,7,51008,96017,32024,32031,32033,48034,16036,24576036,7,1921344,2176017,2432021,11136024,11520034,2496035,576036,147,1,97,149,1,98,22,841924608,1784582153,278290454,11548487704,1526067229,13478903841,439427106,16470495832,16628458083,12700320413,5570196132,8819733592,9451521122,7969633688,10449741213,1952146852,21425448481,17214047779,24075774051,2895919267,7531731108,1572714723,6,33945152,18718337,121936514,22267331,21910852,754456773,43,27853056,7,24768,64017,76824,102429,128031,25633,38436,7,176818752,487312522,335351441,167681877,158368982,603450593,703781538,55705857,7,53824,64021,153624,320029,307233,115234,76836,7,250125056,337870678,642595992,42080989,291354399,11918241,623543714,24577026,3,3904,128009,64017,7,513787392,274396500,650481560,1406706589,1146991841,490693666,350002724,262144131,7,201664,544020,1344024,736029,1632034,160035,352036,7,215698816,412327254,1114723544,260359583,1031878305,27873890,283474595,262144516,7,14656,128017,384021,896024,1280034,448035,576036,7,74448768,1546401112,263012765,871889761,446858466,290372643,117308452,10245,1,93,5,819711128,967210717,727751903,1216968290,40224996,49154054,5,10688,256009,64020,192029,192034,7,438765376,739091601,162906066,82259672,409437469,149358113,356525988,24577031,3,3904,128009,64021,7,435475648,1145730314,944300696,1573436573,1263526050,165065059,203874980,24576072,3,3904,128009,64021,7,149086784,157419017,356248149,741611864,784832994,215824675,145071588,49152067,6,33344,128017,128033,128034,64035,64036,7,98425152,93209105,434074450,14968856,328630625,71824866,18943652,49152265,5,10688,256009,64020,192029,192034,3,382997590,736791256,921573985,32768138,6,18112,128009,128024,128029,64035,64036,4,69200216,37226077,151216223,551787746,32768260,6,18112,128009,128024,128029,64035,64036,3,205995096,377207841,42816674,24580363,3,3904,128009,64017,5,504627473,109950100,95080417,436125795,110719140,24576076,3,3904,128009,64017,7,29761664,158031305,250712593,71240406,89244312,978601629,466329695,262144077,7,14656,128017,384021,896024,1280034,448035,576036,7,71772544,276473496,196967197,8478303,276215841,424078434,213799268,262144142,7,14656,128017,384021,896024,1280034,448035,576036,5,215468746,35151057,41286943,146737955,14196516,278528143,7,104512,192020,1280024,1216029,384033,960034,640036,4,101762525,114186399,76344737,87775204,278528269,7,104512,192020,1280024,1216029,384033,960034,640036,4,157060120,208316893,309551202,1223780,278528517,7,104512,192020,1280024,1216029,384033,960034,640036,6,376759377,651256600,724887583,100661473,452622050,194053796,49152065,6,33344,128021,128033,128034,64035,64036,7,104745728,176258705,363675538,182936,225408225,586577570,14321380,49152514,6,33344,128017,128033,128034,64035,64036,2,68683298,60418276,27853889,7,41664,64021,25624,38431,12833,38434,12836,2,38238294,170170648,524288128,7,397248,384017,1152021,2688024,1792034,320035,704036,7,118643904,384105289,239016074,97576401,75749016,405107425,30168420,34820352,7,51008,96017,32024,32031,32033,48034,16036,2,152567000,193288226,49152144,5,10688,256009,64020,192029,192034,4,197474456,1174549021,164569759,3622244,34818179,7,54592,32020,32024,112029,64033,160034,16036,2,239715229,226243359,34817091,7,51008,96017,32024,32031,32033,48034,16036,4,583812248,420223261,303917471,456135201,49156369,5,10688,256009,64020,192029,192034,6,73744977,358424212,1695195544,1525804898,365454627,252768100,32768069,6,18112,128009,128024,128029,64035,64036,2,41762712,754740191,24578187,3,3904,128009,64021,2,116629981,127462243,49152519,6,33344,128021,128033,128034,64035,64036,2,704825565,512579746,131072070,7,137536,96020,960024,672029,288034,480035,32036,4,300449752,198894498,47429923,129703588,8338,1,93,5,555406104,382346975,256043361,894227874,92935588,540672079,7,101952,1024017,1024029,1280031,1152033,448035,1216036,7,104518336,143315157,325569624,226038941,330188703,112212450,3601764,24578067,3,3904,128009,64021,7,244600640,119811849,167831121,448294104,62148127,215407329,81559588,540672522,7,101952,1024017,1024029,1280031,1152033,448035,1216036,6,455454680,1285332765,589294175,214269217,1529568418,337615780,540672270,7,101952,1024017,1024029,1280031,1152033,448035,1216036,1,83366948,8465,1,93,7,60019200,1952368713,224999506,1640957405,860210274,176761699,110976612,49153030,6,10688,256009,64020,384024,192029,192034,4,1383957,102835160,60342563,32113572,27853332,7,24768,64017,76824,102429,128031,25633,38436,6,681257546,227785681,104653208,105182303,94544547,47351012,24580116,3,3904,128009,64017,7,240636224,560266697,64507537,605579928,365799391,384741153,322654564,24578068,5,3904,128009,64017,192029,192031,4,404908952,349257437,18443809,47056292,0,0,7,18580694365,5122655768,9348179489,11230684706,52693899106,1218025315,4257487012,3,193756994,100296899,189440069,11,149923165,3265570200,10973509151,315606561,45594412893,10126919519,55377373026,4723132260,128518116,32687913058,18805676194,2,360538946,116504197,9,20287500952,5046642200,3433440803,23225550685,9395660643,3733907300,6557755359,13782493347,3862141220,2,314815683,397690308,10,2595120479,78370211,3801421220,8111625759,1964238371,3172161060,10918737763,2076055524,21335504994,8863242402,3,104440129,253162306,214651716,11,17208227224,9992889759,8422999585,5433808419,30525429597,8467322719,82750990178,6245373922,65619777634,35158841506,4224792740,4,36357825,1029498626,119651651,301798981,5,11595515423,8732341796,14735857501,78247364450,13270677666,3,14918977,3742147,578104708,9,10878096733,35253056930,3579012642,5278320164,6339336029,82833422175,25986525026,1444812644,6239627426,6,35210368,289607617,496226242,145366851,185387332,483213317,11,47345149277,3944605092,10112337439,23344088610,2152637987,3102766628,4074465117,40170063714,9928709987,7042164898,3845752996,4,443795777,305212226,6980675,168567684,9,25340691869,12776842658,9101071903,7257237026,1779099172,9289140061,17860626274,6134454115,9720952994,4,430694593,41883139,21329860,83144261,7,704828760,18738107798,3749144088,20035659293,15179769695,8326784867,2891380834,5,146815680,303214466,37940547,90090116,508082373,8,3192018008,2430567837,1348552216,9428325919,1919542819,22339704674,1954809699,200304804,3,750372609,526423426,318185925,9,762451364,20371818013,9280423455,996251171,7203087908,20296152925,1136576351,16139212642,19184371810,3,475287041,28056514,345493957,16,2425181533,1136068004,7357117976,21398668829,7499695647,17180309025,45972973090,9226610212,20278810461,60847163234,6553134948,16782637026,7944980452,27951044706,58367727778,10412341412,3,163866561,386207362,222402053,15,1171100760,6907807069,5136037215,1027753316,2995262872,812651940,12349142561,9566242338,2023925283,22722365277,13699868515,12769531874,6519678948,11900659874,1951127716,2,353065538,61136453,15,7204033622,15262704738,2225878372,23608456609,2484581796,5221930525,22628156961,6386894370,2718934563,2158024228,24177121122,714831715,5536278498,30746372194,11346020516,4,50089216,615806146,316165508,433130053]
private theorem ok_1 : checkLeafNats true 21578 G_17 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,0,0,4,12182973365557762057261,74813482772951667786809,62601791945378823541770,94409571059338043612186,23,512025,7,12352,32020,64024,224029,96034,32035,32036,3072042,7,45504,128012,512017,384024,768029,192035,192036,197,4,88,93,95,98,3072076,7,45504,128012,512021,384024,768029,192035,192036,2176003,7,80192,64021,832024,384029,384031,1280033,128036,12672006,7,331584,256012,1216017,4800031,3648034,384035,768036,198,1,95,163,2,88,97,7296050,7,234432,832017,256020,1728027,384032,1728033,384035,1280098,7,59712,64017,384024,256029,320031,384032,64033,544005,7,16832,64021,208024,48029,144033,224034,32036,1536017,7,149824,64020,128023,128024,320029,256033,448034,1024084,7,32576,192021,192023,64027,256033,128034,64035,2112010,7,118848,32012,352017,896029,544031,128035,256036,4352009,7,332224,64020,1152024,1856029,128033,320034,512036,64012,7,3264,8021,16024,8029,8034,8035,8036,256100,4,11968,64019,64024,64027,128034,2,11968,64015,128068,2,11968,64019,5376036,7,405312,64012,256017,1344024,2496027,960034,576036,147,1,97,149,1,98,640081,7,31424,192019,128023,128024,256029,256033,64034,22,3765207064,7362777121,440590372,24043873249,5953934436,13440853144,2598192418,855971300,2715190808,25584256541,4722714145,19950335522,4628444708,13862451037,8597108575,14593124193,20068616034,15096145764,1035769825,4444067938,8562829476,2174654692,2,201728256,37340801,46,81920256,7,59712,64017,384024,256029,320031,384032,64033,7,214165184,1226282698,180199505,95706776,39050656,430134177,454067426,40960257,7,31424,192019,128023,128024,256029,256033,64034,7,261475392,131467404,51113877,222590808,10297821,261676384,9922721,196609026,7,45504,128012,512017,384024,768029,192035,192036,7,380840000,273918354,448876760,1265594139,1203830557,1284891681,563550242,32768131,6,21824,64020,128023,128024,64029,192034,7,174840960,50464023,664880344,15264797,864402081,223398946,144155939,8708,1,91,7,166396352,259835476,149077400,265045083,439010845,93571233,16689826,10245,1,93,4,271226133,431950872,368556381,808100322,32770054,7,12352,32020,64024,224029,96034,32035,32036,6,330547904,404197713,164647127,11359903,1049044704,266937570,196609031,7,45504,128012,512021,384024,768029,192035,192036,7,336204928,645081810,337741083,1149908445,127809634,78353635,21941412,196608072,7,45504,128012,512021,384024,768029,192035,192036,7,174633984,107027541,148362971,296720669,222028962,126379939,96511588,466944067,7,234432,832017,256020,1728027,384032,1728033,384035,7,51743360,937867090,264527768,667532381,90030114,111629667,5317476,32768265,7,12352,32020,64024,224029,96034,32035,32036,4,569063192,633895841,391163042,254564,90112138,6,43584,64012,320023,384024,576029,192035,6,31508693,275087384,404608349,168212575,479494626,74094116,90112260,6,43584,64012,320023,384024,576029,192035,5,113066008,227482653,389151777,18402402,24872804,196612363,7,45504,128012,512017,384024,768029,192035,192036,2,494386385,252904099,196608076,7,45504,128012,512017,384024,768029,192035,192036,6,87572940,52733585,342700311,683355549,451149343,45526947,8269,1,91,7,47178816,593273368,210536411,423415837,33204833,283027810,211079331,8334,1,91,6,105331084,118494353,56851607,274480216,110957215,203322531,40960143,7,3008,64019,256023,256024,192029,192033,128034,5,154922391,35421528,318765405,153069727,87509985,40960269,7,3008,64019,256023,256024,192029,192033,128034,3,135068184,234135837,565491938,40960517,7,3008,64019,256023,256024,192029,192033,128034,6,235571919,481009111,951827480,744047391,509999585,8355554,65536065,7,32576,192021,192023,64027,256033,128034,64035,5,392668495,67851615,37177377,439731362,4633379,466944514,7,234432,832017,256020,1728027,384032,1728033,384035,2,285761181,339393442,8193089,2,11968,64019,3,75729880,435558434,99366116,16384128,4,11968,64019,64024,64027,7,26746112,36492376,356766685,10768993,527157026,11992291,12031268,8196352,2,11968,64015,1,133677346,32768144,7,12352,32020,64024,224029,96034,32035,32036,2,942974109,3894180,98306179,7,149824,64020,128023,128024,320029,256033,448034,3,214436445,460982303,7375972,8193091,2,11968,64015,5,586069080,579952351,408339425,88076962,41062628,32772369,7,12352,32020,64024,224029,96034,32035,32036,4,249523284,7085847,940371672,767200866,32770194,7,12352,32020,64024,224029,96034,32035,32036,1,331090072,32768518,6,21824,64020,128023,128024,64029,192034,6,87519441,361216791,4670936,17307931,37263903,160285283,90112069,6,43584,64012,320023,384024,576029,192035,5,685980760,79174813,1020810719,149053538,72366180,196610187,7,45504,128012,512021,384024,768029,192035,192036,3,185680405,346368024,73228067,65536519,7,32576,192021,192023,64027,256033,128034,64035,4,9473368,218385885,229569314,10275748,98308353,7,149824,64020,128023,128024,320029,256033,448034,2,178050850,60453668,73728070,7,74944,64020,512024,64027,384029,128034,256035,4,250801688,1585691,19300061,119623395,8339,1,93,5,293305815,234630808,10450783,78399201,774213922,8271,1,96,5,63843287,157203544,344345499,264496477,720946911,196610068,7,45504,128012,512021,384024,768029,192035,192036,7,134684992,142156242,202185495,315373656,73645725,196999520,387900001,8714,1,96,7,73117632,156068437,116082072,1012193691,861201053,688890657,240390434,8462,1,96,3,116464088,46408287,19949091,8465,1,93,7,88183744,181641938,86587867,1630173661,450302690,349827939,104379684,81920533,7,59712,64017,384024,256029,320031,384032,64033,5,340897418,356692817,143157656,53404003,38446116,196612117,7,45504,128012,512017,384024,768029,192035,192036,7,137788864,209810834,67505240,334690971,560761949,77300192,116394915,270338069,7,63936,384012,704017,3008029,1600031,128035,256036,1,112986456,196608278,7,45504,128012,512017,384024,768029,192035,192036,1,449181665,0,0,8,867943524,2386933077,12779136349,8715236888,13078243167,5450712930,23022733156,5711145060,3,52930178,229758080,178500993,13,985355352,8421578077,9812194840,12586849821,22533125663,8742213156,35214845789,7950296927,66899588962,38831483042,1922193571,3274012836,2866452708,0,10,13720974872,32494659101,121566755,10436445732,32282117981,25949742946,14802777955,16417314783,9987037348,3375839524,2,210390976,368066241,13,697369941,3555530079,342906340,2480436765,8316356127,18888402781,45147146082,11943876451,5642786660,5980927967,5466306658,28467280034,210385060,3,22953922,66071171,240575552,9,3784431076,18961827357,1308997151,3216631331,5298054692,29617743709,40287188834,36273768546,125438114,4,163165314,230659459,436586944,244282817,6,1063380452,8958871071,39169124189,51442354018,6486808419,18254756002,2,1167808,64095105,10,490136920,12174980445,5745468952,20137264667,45211620893,6230644258,6038509405,43905075039,1199187810,331852068,4,82658690,200196995,574528960,87891841,12,64283989,23398995293,1414825444,12940944925,2823050783,1633019427,1016448548,23611361117,15947548514,15696811875,6320559972,5605373922,4,30761218,188988739,238782656,67916417,8,3033867807,1318995489,9477297699,25705424733,9393301346,21916219236,5719509154,9285589156,3,65538946,342581891,306889472,9,17190597597,9862370840,13831243293,5097637407,1650804577,6346696671,4398323810,6011586660,1876580644,4,390489730,4230659,119830336,92736321,8,19576344,47531202077,6525380132,71493674845,47181317986,11354007395,275195871,3227986020,3,119284738,55413568,66411649,11,14085527069,9788245535,2914252323,19906611037,35015493471,30058305378,1894618980,17899153378,1562859618,6772459620,547645667,1,57762496,17,2044245092,3752834328,1036092701,913249572,2245105124,4809057816,13159659037,13449582113,45699802658,22863054685,70519441250,6743320420,60777166818,2046523363,32083937378,60948301986,603900132,1,298119298,14,3028018468,3058435556,21857818141,9717810722,3325634083,2940151332,17092155229,30217295714,7493994339,4371683172,538703839,124090338,2143815651,445667428,2,198435650,170386371,16,15963341922,2552149092,8451126424,2272458020,3599046116,6521857560,58943071773,1173124642,7004644899,3439912484,20813244253,17428789090,9345759075,11102091108,85305315,8587745380,2,434897346,213870016]
private theorem ok_2 : checkLeafNats true 21578 G_18 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,0,0,9,125103981271009448338514,59546966938337709204796,37316389090365440164936,19589698018885405869277,59941325357654239960069,1807541289280145239296,77862169536510010901973,134132177670064795427890,87407771519397714089014,21,768025,5,10688,256009,64020,192029,192034,384042,3,3904,128009,64017,294469,7,3136,32021,6423,12829,6433,57634,38435,384076,3,3904,128009,64021,588803,7,26432,38417,89622,38429,25631,179233,51235,384006,5,3904,128009,64017,192031,192034,198,1,95,2432035,7,4672,320017,192020,64027,64033,320034,320035,384050,5,3904,128009,64017,192027,192033,1824098,6,88896,160012,112017,192029,576032,144035,3840005,7,156608,64009,128021,576022,576024,1536034,192035,368017,7,36224,24020,32023,64029,32033,104034,8035,153610,5,5696,102409,12817,38431,38433,1024009,6,58944,640009,64020,64029,192034,128035,384012,4,10688,256009,64012,192034,288100,7,13696,8012,16021,56024,88027,8034,8035,1216034,7,110912,224017,128027,32031,96033,32034,32035,384036,7,25152,96009,32012,32017,96024,96027,192034,147,1,97,149,1,98,12228,7,1152,1621,987,991,352,674,355,25,588664832,3361583126,7978176536,71774239,8904044577,7782154274,2697433123,3130921563,4929761889,13235077730,2427789923,4708848416,4473201748,1207665750,11005715554,246711651,12588995992,4618147357,3361707552,3194922721,2267932387,7903258466,8391849827,3453470687,768309283,3,159377920,269405185,28408706,46,116736256,6,88896,160012,112017,192029,576032,144035,7,243590144,132008521,330548236,168314449,324212630,104970592,135923811,75366657,7,69568,64021,307223,320029,307233,115234,76835,7,244534208,98600273,617086294,699495195,1733151,154218785,140290979,24577026,3,3904,128009,64017,7,415672128,31532881,453755860,779792155,395584865,623864162,176338915,32768131,6,21824,64020,128023,128024,64029,192034,7,237980928,358914895,141706068,6471959,65797281,192788322,22483107,8708,1,91,7,66905152,2104396,851266066,629710807,291583256,146026082,20583907,10245,1,93,5,172524562,259905686,220348184,2014223581,1337119138,49154054,5,10688,256009,64020,192029,192034,7,289134464,476903306,2479569615,653136534,1001641947,110822879,82287203,24577031,3,3904,128009,64021,7,386596608,839349961,95757589,880696859,573335837,1390706018,302809635,24576072,3,3904,128009,64021,7,147504704,478789449,252109013,297577815,654400216,1315032738,12328739,24576067,5,3904,128009,64017,192027,192033,7,67680064,687861833,368282001,82858527,55544096,316860833,13412387,49152265,5,10688,256009,64020,192029,192034,6,233427158,757534173,105616415,85641057,552180642,122212835,8192138,3,1856,64009,64023,7,1426496,99350807,11528859,589405021,58485535,454566050,68489827,8192260,3,1856,64009,64023,3,83278548,148213282,1706659,24580363,3,3904,128009,64017,6,303478601,290020881,123384018,57797851,481878816,210325409,8268,1,91,7,104265024,166110345,146581140,148114775,61865816,464280162,68865635,8333,1,91,2,159036379,77409826,72089742,7,15424,64020,486423,76824,166429,192034,102435,5,100855767,266277279,112170209,51784034,48194915,72089868,7,15424,64020,486423,76824,166429,192034,102435,4,99229783,32323800,81850594,3393955,72090117,7,15424,64020,486423,76824,166429,192034,102435,6,325900815,129294039,29722207,214476769,145780386,146378851,24576065,5,3904,128009,64021,192027,192033,6,33412032,130018057,118277900,281021137,69615320,88812131,24576514,5,3904,128009,64017,192027,192033,4,11540372,586609309,232796513,523353634,779329,7,1152,1621,987,991,352,674,355,3,237874902,190870109,836408546,18432128,7,13696,8012,16021,56024,88027,8034,8035,7,42734976,13020873,30715980,523271055,39019926,180873570,7504547,77828352,7,110912,224017,128027,32031,96033,32034,32035,2,48826569,1002175906,49152143,5,10688,256009,64020,192029,192034,3,153446616,389950749,103659427,23554179,7,36224,24020,32023,64029,32033,104034,8035,2,225459167,31688803,77825091,7,110912,224017,128027,32031,96033,32034,32035,4,229298454,61134367,274837729,302947747,49156368,5,10688,256009,64020,192029,192034,6,125188177,24817170,450655636,334173911,1119782872,1444796386,32768518,6,21824,64020,128023,128024,64029,192034,3,197777297,280653527,132719771,8192069,3,1856,64009,64023,6,323050767,233299864,167616539,777225823,157779938,30832099,24578187,3,3904,128009,64021,2,235531978,386528925,24576519,5,3904,128009,64021,192027,192033,5,17601428,28622237,63170913,44594594,863971,23556353,7,36224,24020,32023,64029,32033,104034,8035,5,1187985,40204758,142449496,403419874,26867043,24576070,4,10688,256009,64020,192027,3,77321233,123376471,142240728,8337,1,93,6,52418261,34524827,306471197,46410079,1047246818,37570467,8270,1,96,7,54373312,141624341,498267479,6641112,440752799,936048354,84339427,24578066,3,3904,128009,64021,7,186527104,578882313,754348751,255571291,231220511,213170720,143353954,8714,1,96,6,670522391,151047195,271793757,423504351,389730914,167312099,8461,1,96,4,63161687,120432027,43794653,35940191,8464,1,93,7,65065984,1278716873,89171861,477756699,501502941,230376928,8995490,49153030,6,10688,256009,64020,384024,192029,192034,2,20637211,66444895,116736531,6,88896,160012,112017,192029,576032,144035,4,317854345,451452554,312627985,182894943,24580115,3,3904,128009,64017,7,112885696,692013577,496670545,258549467,137569119,600564640,511534690,24578067,5,3904,128009,64017,192029,192031,2,75031515,69868066,24577108,3,3904,128009,64017,4,342571849,215965595,105212127,211162592,18842625,7,3136,32021,6423,12829,6433,57634,38435,2,101453078,163990307,0,0,3,10584363683,31704541023,13590001826,4,66254208,192408195,124356356,582575685,10,2289632355,7352427682,3225154973,20286346783,1717524003,51372152671,10839521121,27634116450,5539477602,3625126050,4,27917504,555465860,367778753,277625030,7,6967928279,30477493794,23196604125,583808863,31731259232,42164385634,8469289122,6,186906887,74600576,811222532,208260161,277214018,662429638,12,7108990045,33766044834,1229960605,2255066530,9335567901,4100003359,449771041,18424227682,117434339,7506516130,5052270755,796899,5,284434179,462286977,9121410,35219846,680089477,10,19307872861,15907361890,4323206551,19171599901,3909068322,336131811,8106309469,17648244578,6002313379,10455267,5,59450951,13775936,530069123,231749510,1582673285,4,655984162,24316344162,1469605731,1824848035,2,265331841,561900866,5,1012917346,8318740001,10728871773,49285662559,5113710435,7,34201032,361858439,330078848,231687364,528700481,559877510,370378565,10,19147543133,12572382557,742770019,437986711,2997499293,426968546,3648640541,6479062559,2957444962,712280035,3,201304193,121631042,2301317957,8,36911834525,16530412962,2717500962,3231188829,22797170529,11873769314,28563196066,6216915107,2,55964870,594672645,10,2700334173,7631455650,14337762781,2586318365,3705218593,305477347,3592431587,1019291683,10577385634,2421991587,7,108136968,85040839,305310144,376795907,102577732,1100577153,572677894,1,7306831393,3,181380739,1085814273,302031618,6,29419312669,241628899,48956639069,25802364770,9409017699,14841178275,2,1093377,46567365,16,7110260119,1273148827,6142621149,28137444834,7586653667,19703166493,11499661021,43599492957,66357065570,231577443,30002075618,9151359074,6576998499,54715373730,31684397219,2037774563,4,74252808,22134471,692966659,266394561,12,12965515933,1521062998,2581620059,112563549,239527319,8061941471,678057698,5770659555,18613471069,81422175,4141234143,9190500514,1,145685443,13,4619067997,3261952669,4313728093,43468686434,359609443,10903803297,1152509473,1931466467,18992125922,32880019490,996218915,6759708770,8900184227,4,45294215,232256,1216766211,205977286]
private theorem ok_3 : checkLeafNats true 21578 G_16 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,0,6,121502542713101779280938,77572845840133693406227,12476961163663338686033,1831580832668862223376,34334903565170443742331,47394923844839189757171,23,99737,7,14736,14868,5206,4824,15325,9891,165,3840042,7,68544,320017,128020,192022,192024,576034,384035,197,1,90,2560076,7,37568,448021,128022,128024,320029,64034,256035,576003,7,15936,32017,32020,96022,192026,192033,96034,9216006,7,165568,576017,2560022,3776031,960033,384036,1024037,198,1,95,163,2,88,97,832050,6,31168,64017,96020,64026,96027,96036,512098,7,23232,64017,128023,128026,64031,64033,128034,3840005,7,77504,192017,896022,1536026,64031,576033,512037,1920017,6,140736,256016,320020,192026,192027,192033,640068,5,59712,64021,64026,64027,64031,416010,7,23872,64022,16029,48031,96033,112034,64035,1280009,7,69568,96016,96020,352022,352024,416029,64035,16224012,7,739008,32017,1552021,3552022,2160035,48036,1200037,1920100,6,83136,64017,128021,384024,192026,576027,1664034,6,140864,320017,64020,320026,64027,64036,1920036,7,136384,320017,64021,64022,384026,320031,448037,147,1,97,640049,5,19008,128020,128023,192026,64037,51281,5,2752,12823,12826,12829,12833,352020,6,26176,16016,80022,48026,64036,48037,25,167780352,427663383,2348769304,2222133274,1347469345,740962340,1152557093,49984528,3038589976,542499941,1140356452,3503904151,13197407706,1138644449,1646302693,2055288355,6304863780,8290104986,4124579684,5525673829,3463202917,1207482596,1998358820,580221221,2102557029,3,72458752,27827905,125354498,46,32768256,7,23232,64017,128023,128026,64031,64033,128034,7,216607936,46515409,95587922,169586454,629461274,139070308,172767717,3277057,5,2752,12823,12826,12829,12833,7,213930816,185155217,3880531,127672598,628376026,126271524,163350757,245761026,7,68544,320017,128020,192022,192024,576034,384035,7,342605312,125532880,84519314,34125271,1417905562,2688615393,961499749,40960131,5,19008,128020,128023,192026,64037,7,148857920,218228372,273251928,515271514,185080543,144386916,72839141,8708,1,91,7,94682752,198345232,967704338,86202711,365873560,269531611,19280547,10245,1,93,5,31539734,288584474,399079197,267095649,171744805,6383622,7,14736,14868,5206,4824,15325,9891,165,7,432800832,279031766,1782187736,157185119,317132961,291100194,635285348,163841031,7,37568,448021,128022,128024,320029,64034,256035,7,296584832,85163792,304475607,159261976,207568733,145586399,81941411,163840072,7,37568,448021,128022,128024,320029,64034,256035,7,25176000,177307536,176298776,592753307,133787295,453306530,193721315,53248067,6,31168,64017,96020,64026,96027,96036,7,124457472,112983824,56815574,15010593,10009251,17474788,69430437,6381833,7,14736,14868,5206,4824,15325,9891,165,2,504972632,892768929,475136138,7,234432,64021,2560023,1344029,1344034,768035,384037,2,272175642,57650017,475136260,7,234432,64021,2560023,1344029,1344034,768035,384037,3,68559322,81215967,281575777,245764363,7,68544,320017,128020,192022,192024,576034,384035,5,259763224,485232349,396431393,781784612,445097637,245761100,7,68544,320017,128020,192022,192024,576034,384035,3,143750552,1104079266,126651364,237568130,7,219456,256020,896023,192029,192034,640035,320037,2,110196385,51971045,253953094,7,475328,128020,832024,448029,768034,448035,384037,3,163834840,42116383,86537508,8269,1,91,7,57012864,410776530,273960855,72322456,121145825,20488676,56203237,8334,1,91,6,62483671,492460056,197949853,232981217,179625764,24345509,10051727,7,6420,62167,32984,35802,29597,36385,6629,7,162586001,29082391,11901976,460174170,236656797,241127071,98057889,10051853,7,6420,62167,32984,35802,29597,36385,6629,2,249477533,111354597,10052101,7,6420,62167,32984,35802,29597,36385,6629,7,17880640,454143511,271068696,80216282,98339357,484240543,286528481,159744065,6,103488,224016,128021,192026,288027,288036,7,38256576,28927440,455171926,508643674,68839071,121074724,289031973,53248514,6,31168,64017,96020,64026,96027,96036,3,618446173,363321057,56292709,122880128,6,83136,64017,128021,384024,192026,576027,7,37190528,102073361,131700950,732637727,68630051,6681380,297773285,6381712,7,14736,14868,5206,4824,15325,9891,165,3,1084064605,41879777,98899173,122882179,6,140736,256016,320020,192026,192027,192033,4,71413526,1794776,7600413,255184034,106497091,6,140864,320017,64020,320026,64027,64036,4,121786390,197677656,47843679,425921697,6385937,7,14736,14868,5206,4824,15325,9891,165,5,152520279,627113880,238138077,343402977,596505509,40960518,5,19008,128020,128023,192026,64037,5,948790808,93562399,369063393,120269538,224165092,475136069,7,234432,64021,2560023,1344029,1344034,768035,384037,1,210189855,163842187,7,37568,448021,128022,128024,320029,64034,256035,5,44984640,61611093,230505627,204957090,114361445,237568070,7,219456,256020,896023,192029,192034,640035,320037,1,48145893,8338,1,93,4,804746074,279445729,221330084,239139685,262144079,7,13376,192017,1536023,576031,832033,512034,128036,7,34185920,67522896,312383192,321561243,383173151,321522721,5823973,163842067,7,37568,448021,128022,128024,320029,64034,256035,3,276020800,46366552,16845668,262144522,7,13376,192017,1536023,576031,832033,512034,128036,6,530783191,1125934042,88560989,240085217,115303972,140699365,262144270,7,13376,192017,1536023,576031,832033,512034,128036,4,92753757,299958050,138308196,926373,8465,1,93,7,14432768,569526288,1127740754,156759702,72839384,636708258,167063523,163840148,7,37568,448021,128022,128024,320029,64034,256035,6,148370896,9996248,307161755,12974303,122819235,29977701,9226,1,98,5,516579158,797351256,913895458,371695011,376594532,245760277,7,68544,320017,128020,192022,192024,576034,384035,5,588436566,659116632,106490714,238708381,60111135,8459,1,98,7,71706560,150088849,423999062,287753816,115529567,559513570,71855139,8278,1,98,3,157642520,76827492,75378917,294912275,7,421696,192021,128023,640024,1088029,2112034,512037,1,3731736,122880531,6,83136,64017,128021,384024,192026,576027,4,64418774,132088088,1393571,14698533,0,0,3,4610860450,4685493796,3730233189,4,604544,293829955,594009729,1358534530,7,29641323928,173610405,33080690205,26416676,2389677725,5969287007,316651685,5,35279680,76911492,975203331,80353857,142507458,12,4983121181,18876208534,8739186210,3384768036,5291931173,40751429282,7989339997,17793103714,5433501540,26997098341,7658850405,5909879141,3,74975808,573123265,114718658,13,4522395037,7822030242,4968289700,4714202533,1068189213,6458877471,6749001250,6430291807,4768495461,891914213,984332389,9247508642,10428860579,3,17973376,153009860,925650498,12,19701118370,494028196,14260430365,26446894626,495040035,7312582180,2162529949,15363675997,2976753761,4177860770,6309169315,1141438821,5,17588032,208731140,131806149,162088515,128017154,7,5758801314,3280684452,2092938781,1133880863,7666739045,32800630754,687806626,3,3473860,1009960515,30389890,9,675206245,16679654806,2116224548,8418436645,19769448093,1673062237,9589430111,18424960866,2851449189,3,290498688,293265668,184715075,10,4443514269,16169092514,2216600996,5701264805,4876256799,1080702500,786429477,22634600285,1992083299,9877108901,3,41256260,32240001,919981378,10,3480458648,9992517021,9597175327,1793549860,6635370339,2041546596,2258478949,1211476133,534841637,2326481253,3,170362820,795475459,48130753,11,33099322774,4215047576,25320232477,682075685,17542776482,6685796191,17288611682,14885427044,1492314209,6440515749,1391204709,3,68689472,74285189,539870594,4,5912811039,12795279197,55871333,1250109797,1,1167845186,8,19054482973,1133991460,4413875749,23773603679,4626225249,676358306,7504128165,1830709541,2,230696644,1559425,11,15390590360,9923106209,4401022372,1043973656,22408599069,19851450205,3669571429,3851225055,10460432354,2894293089,1726019746,5,123764096,152900996,29710083,64817601,353041346,13,2095842710,7892792728,6692738465,1089279397,9634797085,993293857,500200996,5060020061,4489340895,14087436258,5551749218,5360904356,107407717,3,310323012,43115523,5820930,15,1858999461,7747237274,11478779293,6978954655,2274252196,15811065373,33953316,193386021,7024113503,4750497634,10575042404,6086625377,97155172,2545064037,3375327397,4,27144256,131650628,47271745,712111170]
private theorem ok_4 : checkLeafNats true 21578 G_23 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,0,2,87925721510982651347998,110730819805628166753329,24,1280025,6,20928,192013,64022,64024,192029,128035,9152042,7,172992,672020,1536024,1024034,1088035,512037,480039,197,1,90,2585676,7,48448,179216,473622,268824,307235,115237,550438,480003,6,11968,96020,64022,144026,80031,32037,384006,6,8512,64022,64026,64031,64033,64039,198,1,95,163,2,88,97,1024050,5,44608,128020,192024,64026,192036,112098,6,6208,8020,24024,48027,8034,24037,192005,6,2112,32013,32022,32024,96026,32039,1920017,6,169152,256013,64020,192026,192027,192033,928068,7,91584,16016,16022,192026,96031,112038,48039,1868810,7,122048,51220,153622,307235,12836,256037,25639,2560009,6,160448,192013,704022,704024,832029,128035,278412,7,10368,40016,56022,46424,38435,9638,27239,384100,7,19392,89624,51226,89627,12831,25638,12839,13474,7,1216,1620,4184,2271,996,357,359,38436,7,2496,4493,2576,15384,7706,3867,9639,147,1,97,480049,6,14016,64013,64020,96024,48026,144027,1536081,7,66624,256013,256020,384026,192027,192037,384038,4992020,7,311616,608013,512016,960026,192027,192036,1248039,768004,7,88512,32013,64016,64022,64024,192026,160039,27,1031274496,1787752470,15392792,8659570719,368742435,908111909,1851805735,6679221069,543503203,2372309861,10652676967,2347611160,1587606563,5846271014,13979391130,3841668502,9293780386,7072171556,435545637,11088234149,25904869,10678904804,2947926116,18805950631,2407758052,2619328741,935393767,1,173424320,48,7168256,6,6208,8020,24024,48027,8034,24037,7,214295104,318927947,676900880,1238420566,2002724760,771847588,64405669,98304257,7,66624,256013,256020,384026,192027,192037,384038,7,207300992,1204157323,509498902,1128870424,1650642202,575873571,791976484,585729026,7,172992,672020,1536024,1024034,1088035,512037,480039,7,160000512,2960173197,237590936,3976505562,557016411,399729508,1418741671,30720131,6,14016,64013,64020,96024,48026,144027,7,183987072,474198221,740449304,515345183,313781988,141722598,32515303,8708,1,91,7,204657984,157853645,205091156,221478744,79653083,30920995,95134823,10245,1,93,4,814955853,429954717,168069091,412284710,81922054,6,20928,192013,64022,64024,192029,128035,7,415911232,1602706827,1084250326,2780214040,248829338,1166293092,105290341,165479431,7,48448,179216,473622,268824,307235,115237,550438,7,147519488,161681496,318727578,391807707,1019708127,402926499,96929767,165478472,7,48448,179216,473622,268824,307235,115237,550438,6,251503446,391309592,111699811,37278821,563994598,293773543,65536067,5,44608,128020,192024,64026,192036,7,125568192,737992523,740489558,409246360,512582875,158175909,257399207,81920265,6,20928,192013,64022,64024,192029,128035,3,367991446,152622950,100229287,155648138,7,63424,704020,128024,320029,64034,256035,1088038,2,451859866,74147169,155648260,7,63424,704020,128024,320029,64034,256035,1088038,2,28584474,121370981,585732363,7,172992,672020,1536024,1024034,1088035,512037,480039,4,163881549,390448084,627817501,816796004,585729100,7,172992,672020,1536024,1024034,1088035,512037,480039,5,365176024,429912802,312810213,15982118,238954407,466944130,7,341568,512013,1472020,768024,1344027,1536035,1536038,2,170528075,28862374,31130694,7,53056,25613,51220,166424,12829,89635,76838,2,145734808,129347047,8269,1,91,6,517780493,733937880,409315421,89333220,9440998,233600551,8334,1,91,5,58777042,623223000,1183778269,143479012,412655655,8921231,7,102923,17876,60760,5661,6500,9765,44646,5,124376088,462953754,224259167,80138726,67409447,8921357,7,102923,17876,60760,5661,6500,9765,44646,3,189366040,26196132,72444454,8921605,7,102923,17876,60760,5661,6500,9765,44646,6,1005282584,12907613,1434431073,212376932,41271013,578647782,2687041,7,1728,5136,6683,4639,3108,1062,551,5,364599062,72240344,601912410,233567526,358269735,65536514,5,44608,128020,192024,64026,192036,1,44390685,24576128,7,19392,89624,51226,89627,12831,25638,12839,5,201441613,58330838,504945370,69380132,117116199,59394176,7,91584,16016,16022,192026,96031,112038,48039,4,239674454,188145829,155510694,350060327,81920144,6,20928,192013,64022,64024,192029,128035,5,45578829,51193240,701496861,40929827,218317734,122882179,6,169152,256013,64020,192026,192027,192033,3,430870422,7109400,334912357,861251,7,1216,1620,4184,2271,996,357,359,1,25055653,81924369,6,20928,192013,64022,64024,192029,128035,4,170941835,688398669,1691215704,396709348,30720518,6,14016,64013,64020,96024,48026,144027,4,1031732504,221507937,304222500,86719781,155648069,7,63424,704020,128024,320029,64034,256035,1088038,2,87426968,74839525,165480587,7,48448,179216,473622,268824,307235,115237,550438,4,96785232,657934050,25305316,187533991,466944070,7,341568,512013,1472020,768024,1344027,1536035,1536038,1,26093144,8338,1,93,5,387388621,19489624,593829531,29276006,69226791,7954511,7,23700,3736,51419,2978,5220,21861,15590,6,250388811,438672152,191580762,221414173,831280609,414713318,165480467,7,48448,179216,473622,268824,307235,115237,550438,7,359264448,435636112,557916568,785620511,467089634,168568164,247885415,7954954,7,23700,3736,51419,2978,5220,21861,15590,7,1249793163,58817808,401299992,270912351,75510308,153929893,363695078,7954702,7,23700,3736,51419,2978,5220,21861,15590,3,380897304,248197860,137660582,8465,1,93,7,21827392,414067600,370794198,552598808,230749539,46570340,134642725,165478548,7,48448,179216,473622,268824,307235,115237,550438,3,233895744,228720397,63306405,9226,1,98,5,1866518360,1764964258,513746275,687342565,861470119,585728277,7,172992,672020,1536024,1024034,1088035,512037,480039,6,696786774,937786136,152499363,233109669,644663526,288809255,8459,1,98,7,63296064,143198029,102268112,458237462,667805144,4148451,283448999,8278,1,98,2,173569572,215244966,9303,1,98,1,8027943,311296275,7,422848,448020,1408024,1088029,704034,384035,1024038,3,116970454,63707224,3533541,24576531,7,19392,89624,51226,89627,12831,25638,12839,3,42999653,2720550,35153639,0,0,11,3814688152,36831327645,2565158309,4830737944,20183520797,3595322915,396314149,2247760229,4932503911,12349458854,1563998631,1,77614400,6,10256553496,8195548707,8326084133,28479366695,6788880743,16457808359,1,827813504,11,11724338584,10614805923,2906781093,17601693213,36621490013,751876390,6463699301,7202609510,4071405927,2180585894,2176817639,2,284481280,391336449,12,50643101094,923428381,3138606626,2147776035,3432203813,15948609062,11747834018,1789053093,2773608615,4465654119,40539044262,13189061031,1,288458496,14,64172610978,986457507,6373385638,46888035864,58561992226,14331680291,36593210917,13554787879,17972107110,6628980965,8726817125,2429024615,8532744614,1694747111,1,331015488,10,8978941350,2892285464,9256879650,6004446757,8354317863,144869213,1827575782,523458917,5289273703,265111975,0,12,22103905686,4916266532,1913656870,6245148511,11052164965,7978035046,16553031527,10193279138,11047905447,4020029671,1340442916,5435447783,1,358702721,11,27753878941,3820647842,5054698918,838149656,417228326,3724154407,855128291,64805222,2993850727,8972056998,279394791,1,242277760,17,525169510,899859862,6026495384,20215825821,4155876774,14626162200,4083799578,21809018399,2540951078,15845713447,15620138845,5680760999,1588713702,2161764709,1252551015,3429362087,1519323623,1,135458432,10,18403497366,17117705624,14822704664,2401821,929265187,1529374373,6251714407,4618180902,8129804710,2845108647,2,366984064,518946881,13,22783321510,21882832408,11182384676,20506199589,33111328294,6439298915,544528679,8481102181,10755766630,4604758375,9259661734,5170039207,3793226215,1,164798209,10,12080645528,11863270822,2938795555,8284055079,3258964130,2000369829,10938980519,4193741031,304224615,8917404070,2,8777088,556240577,16,1323193766,2550437405,1709303330,6634296867,6834964005,8590861862,526632613,25089664861,6715791203,3845969893,10495199399,865945827,963238181,1255078247,4460378534,1982245351,2,18747264,346333313,17,11204543190,30641145240,41725334945,3677607332,2973132312,6280898083,27922855461,3110581798,8511252007,6917514918,19765593955,10302584933,1645205671,9111107877,813582631,1090718053,4678937063,1,388869313,17,6432375718,2809550232,182564260,7141270950,11813340696,15573431837,5423404579,319358501,8216217443,17751308134,15843809127,4280506469,12119484583,164767971,2812864742,1908312295,7810652582,0]
private theorem ok_5 : checkLeafNats true 21578 G_27 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,0,2,60820199849980637056051,109186270150459096302710,23,896025,4,16704,128013,128035,64039,9344042,7,167232,1344017,384024,256034,1280035,128037,384039,197,1,90,21632076,7,547264,5568022,448024,2304035,192037,5696038,896039,5760003,7,179136,320017,512020,768022,1728026,960033,384037,134,2,71,95,198,1,95,163,2,88,97,832050,6,31168,64017,96020,64026,96027,96036,2560098,7,139456,512017,128026,832027,320037,128038,256039,133,2,71,90,1920017,6,169152,256013,64020,192026,192027,192033,64068,6,6144,8022,8026,8027,8031,8038,2595850,7,168384,25617,56340,245782,430115,38436,337957,2688009,6,181824,160013,448022,448024,384035,416039,2240012,7,74304,128016,832022,192024,544027,384035,96038,128100,7,6144,8022,32024,8026,40027,8031,8038,1664034,6,140864,320017,64020,320026,64027,64036,128036,5,6976,32007,32022,32024,64027,147,1,97,480049,6,14016,64013,64020,96024,48026,144027,19281,5,1408,3227,1633,1636,4839,64004,3,6976,32022,32027,28,432824320,1138708497,8042254362,1753612319,1190707234,1777537060,3713019941,4601860581,17140617933,1163227876,710255441,4049564504,1262474274,1275429923,1118102565,1252340817,551564388,4083672482,985564580,3808167460,384198181,1887360677,6191949478,1048008421,28725786463,4972980067,1280284899,1257363748,0,46,163840256,7,139456,512017,128026,832027,320037,128038,256039,7,226903808,475801035,451865942,695314328,576408090,9813339,339677412,1229057,5,1408,3227,1633,1636,4839,7,250159616,503136459,361055254,661759128,712992218,149088865,426620004,598017026,7,167232,1344017,384024,256034,1280035,128037,384039,7,69926976,3385961927,1117794957,161595352,3318159130,925081563,548318820,30720131,6,14016,64013,64020,96024,48026,144027,7,220547136,16403403,621323606,787903000,62021978,348440740,149057253,8708,1,91,7,149591296,248895181,533307992,22201186,117441763,84064612,1272422,10245,1,93,6,267027661,761605134,673211549,432035,84401956,80233062,57346054,4,16704,128013,128035,64039,7,441240896,653150667,107730961,1455755992,140812186,294108964,148206117,1384449031,7,547264,5568022,448024,2304035,192037,5696038,896039,7,246975616,237365718,162737048,82228835,79944740,55409317,678338598,1384448072,7,547264,5568022,448024,2304035,192037,5696038,896039,6,61539917,582613656,208601442,222968483,166466404,413489510,53248067,6,31168,64017,96020,64026,96027,96036,7,106579840,775271435,190778326,125848152,472864538,192223844,20646181,57344265,4,16704,128013,128035,64039,5,111790038,236814625,6605156,40843493,55505447,182272138,7,70976,896020,32024,96034,384035,1392038,160039,2,175061914,283881249,182272260,7,70976,896020,32024,96034,384035,1392038,160039,3,83206038,79628440,316083041,598020363,7,167232,1344017,384024,256034,1280035,128037,384039,6,371430989,55066066,588254936,303554781,182898467,1227614692,598017100,7,167232,1344017,384024,256034,1280035,128037,384039,3,1136157730,59061413,112499366,466944130,7,341568,512013,1472020,768024,1344027,1536035,1536038,4,29922509,64374692,138130278,30859943,129025094,7,219456,104013,224020,672024,384035,336038,24039,2,701189080,268821412,8269,1,91,7,9815552,531462157,741267224,325644571,250092386,209100516,68900135,8334,1,91,6,50183693,303465234,795203416,202407773,96258723,331373476,49152143,5,6336,64017,64020,384027,192039,4,6297814,433992410,20257894,40153191,49152269,5,6336,64017,64020,384027,192039,2,30353995,39552036,49152517,5,6336,64017,64020,384027,192039,6,661920088,741208090,30198687,440597665,417422948,75160295,126976065,7,81216,224016,64022,352027,192031,160036,64038,7,89631248,639752982,212880344,80256923,546679199,122632931,252547046,53248514,6,31168,64017,96020,64026,96027,96036,3,99306829,22450724,256433191,8192128,7,6144,8022,32024,8026,40027,8031,8038,7,5150080,18886801,245064664,1257142874,385905059,315726628,34845926,4098176,6,6144,8022,8026,8027,8031,8038,4,256038550,10953249,100577316,143960933,57344144,4,16704,128013,128035,64039,5,149006541,343941213,44112739,10939878,227465703,122882179,6,169152,256013,64020,192026,192027,192033,3,139222,78245925,53173543,106497091,6,140864,320017,64020,320026,64027,64036,1,260044453,57348369,4,16704,128013,128035,64039,5,52309511,1362760459,990899352,8437467,260079332,30720518,6,14016,64013,64020,96024,48026,144027,3,349966232,51422948,11307749,182272069,7,70976,896020,32024,96034,384035,1392038,160039,4,227483224,197684831,264419425,1107556,1384450187,7,547264,5568022,448024,2304035,192037,5696038,896039,5,185005440,114445784,201205722,36489757,121450341,466944070,7,341568,512013,1472020,768024,1344027,1536035,1536038,1,38265316,8338,1,93,3,80252557,65293924,282374630,401408079,7,81856,1152017,1152027,1088036,128037,320038,1280039,7,41646720,78999569,736189082,338125723,267265250,43048548,80224039,1384450067,7,547264,5568022,448024,2304035,192037,5696038,896039,5,182486464,145233176,1000298335,213422627,320218342,401408522,7,81856,1152017,1152027,1088036,128037,320038,1280039,7,12947584,327148696,315173978,360745243,355002340,5787749,321871527,401408270,7,81856,1152017,1152027,1088036,128037,320038,1280039,1,115094564,8465,1,93,7,51819648,62448199,430100235,1168395662,613282392,80689435,282819171,1384448148,7,547264,5568022,448024,2304035,192037,5696038,896039,4,98001300,162210852,3235237,37364967,9226,1,98,5,351650001,644841368,1135676130,818893603,86444645,598016277,7,167232,1344017,384024,256034,1280035,128037,384039,4,825521686,1001845080,236810789,140520295,8459,1,98,7,56235712,146628886,663024344,397924378,385798303,137686691,5997605,9302,1,98,2,35127640,137966372,8192531,7,6144,8022,32024,8026,40027,8031,8038,4,98326102,15364835,62594789,39418854,0,0,8,9795786147,6371349925,5638985126,7806031271,200546533,1904847140,7737207206,1615243687,1,139207424,11,3064693607,213484632,9896306086,43607004696,5283599907,21846410788,18497087013,1226397860,4137920739,1621895460,1624660455,2,140281793,366977920,14,5312693656,35974702499,6552049188,12937954853,8868751333,5980932196,10935097510,1954085091,11160070374,711526631,1887988004,4018628901,1522985317,3907553702,1,546454849,14,46743393702,2196809251,1138337316,10954118693,1869239846,4809001060,1422792931,5284837606,1346296039,1256696100,2546506021,1815009575,47540582,36222859686,0,14,2327569496,3007272354,1989764515,4014814630,5779490215,64227079714,16393664035,9753040420,2291988005,6226979043,6323341541,11104692454,1710844262,3005626855,1,438549120,7,1913951079,1853228120,17379378712,3502908964,9817921061,3107608869,161929703,1,91501248,11,1864778916,2970707350,3210683814,13002237464,17670641188,14079653543,2461386979,3578505508,2175326566,4192631206,1750604263,2,33872385,130025408,10,12962067864,16153056674,5542622628,14680098214,4312847896,792294949,477313253,1969023207,545536295,18745727398,0,11,2232316773,1245799271,8405759399,53585585688,18374870564,2612553955,2115889382,4134934759,882719012,269297957,2426534310,0,11,276435687,34370925974,10530301350,405706279,14471571559,8227584227,3427465446,3838961956,85592357,5522700583,4789442982,1,17978369,9,1819985317,9610917286,1209730471,35187652120,19298031140,11557508645,5109815269,753006949,8876525990,1,354308161,10,8401671015,7270815142,9582245400,18131830307,4968261859,5298530533,2213292390,5235722662,498612647,1476893159,2,321107905,127923904,17,2023662439,11738031512,191481252,6554510758,274822567,1524352547,2008303140,10248136229,6603781670,1509144676,2624112803,2130815203,601397478,2018756839,4250597669,4334061990,2366188007,1,162138817,16,1307505763,120484965,26502437,12034966936,1130943908,21007996327,3849090584,3954595363,3090912804,7253517861,4698105382,2639992997,1314056419,2065434917,8585275815,287799783,2,360131841,12623872,18,3306164967,928023399,1861305624,2817136022,9641248165,7192700326,7458756120,20296259105,4702197284,3895707173,2351216167,35963611233,1921120359,736065763,327428326,4904524069,1956436263,3888867750,1,37194689]
private theorem ok_6 : checkLeafNats true 21578 G_28 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,0,6,114648532455007276653652,90685075897586434047097,1794717077565342239979,81345546184531194754101,82153465702153256485993,140405330589900185506902,24,1280025,6,20928,192013,64022,64024,192029,128035,742442,7,17472,153624,140834,89635,38436,12837,76838,197,1,90,14208076,7,208704,2496021,512022,896024,1792029,1536035,128037,166403,7,7744,12824,32026,6431,25633,12837,25638,153606,7,2112,64022,12824,38427,38431,12836,12838,198,1,95,163,2,88,97,38450,5,1856,6423,6424,6436,6438,435298,7,27584,89623,153624,25626,12833,38436,64037,352005,7,2368,32016,112022,48024,80026,128027,64038,352017,7,31424,48013,16023,32026,32027,32033,16038,40970,5,2752,2591,7715,5157,2598,2560009,6,160448,192013,704022,704024,832029,128035,2176012,7,69312,128016,64021,704022,192024,512027,384035,1280100,6,59712,64021,320024,64026,384027,64031,140834,6,14272,57624,6433,19236,6437,12838,2240036,7,126656,32016,768022,608024,1536027,96035,256038,147,1,97,416049,7,14272,64013,64023,96024,16026,112027,64038,1920081,6,92352,256013,64016,576023,384026,192037,5696020,7,286784,608016,1792022,3072027,288035,512036,768038,64004,3,6976,32022,32027,2496084,6,103488,224016,128021,192026,288027,288036,26,2313158680,2034794529,550797348,2492600357,2630288087,7765848934,11130230168,5737285029,11137734111,6355146264,3070604826,3667760673,5669189156,3645826597,28238186145,6967342948,10243983332,1911421029,7817898150,811796708,2251679973,2625779942,1303275812,8534087974,289220965,253999526,0,48,27853056,7,27584,89623,153624,25626,12833,38436,64037,7,199346496,135429899,205004368,517530454,930160088,271536863,307526372,122880257,6,92352,256013,64016,576023,384026,192037,7,225023744,591986838,12788312,210624794,601754971,61320671,149659105,47514626,7,17472,153624,140834,89635,38436,12837,76838,7,339068160,1435181515,247669783,257699738,1088641819,188817061,520684198,26624131,7,14272,64013,64023,96024,16026,112027,64038,7,97824512,531574808,115117595,196165023,57632547,70082148,119426918,8708,1,91,7,145266880,213178891,562897623,13561816,66942939,136453859,392344486,10245,1,93,5,102480587,219308877,209249872,181561370,47850011,81922054,6,20928,192013,64022,64024,192029,128035,7,466755520,10453517,740619351,952436952,344888346,163452961,349515492,909313031,7,208704,2496021,512022,896024,1792029,1536035,128037,7,216949632,17207437,742271379,89392663,31789464,584046301,259866083,909312072,7,208704,2496021,512022,896024,1792029,1536035,128037,6,252501333,495194648,26012955,183528354,240567843,118968100,2457667,5,1856,6423,6424,6436,6438,7,185287936,221694157,35948311,21821595,63066657,45725988,87087462,81920265,6,20928,192013,64022,64024,192029,128035,2,106422296,337077286,327680138,7,134592,64021,2176023,384024,960029,192034,768035,5,267397451,425073434,8044193,5204324,49984678,327680260,7,134592,64021,2176023,384024,960029,192034,768035,3,9722904,54550309,125754534,47517963,7,17472,153624,140834,89635,38436,12837,76838,5,13953229,162470043,16363555,358603940,94888230,303104130,7,229312,384013,1472023,576024,640027,1152035,320038,1,43498404,40961094,6,70336,32013,96023,224024,32029,128035,2,214639192,100136164,8268,1,91,7,31058048,355470029,325808654,177931416,264164443,136027618,71042787,8333,1,91,5,33056525,1181064600,211189277,113451171,394359268,1056910,7,2315,1677,6871,3800,2394,289,741,7,34896320,676870411,137710101,70598806,179759384,118333284,139130981,1057036,7,2315,1677,6871,3800,2394,289,741,3,39230874,146124059,114728861,1057285,7,2315,1677,6871,3800,2394,289,741,6,185548307,602019096,380680858,479946139,110752228,300919845,159744065,6,103488,224016,128021,192026,288027,288036,6,45464981,337374294,288049304,219065242,48261215,196394148,2458114,5,1856,6423,6424,6436,6438,4,757681867,20792219,305428829,91144420,81920128,6,59712,64021,320024,64026,384027,64031,6,5593856,331614539,283321557,45931350,10595939,101039396,40962176,5,59712,64021,64026,64027,64031,2,4296677,303111462,81920143,6,20928,192013,64022,64024,192029,128035,5,514763019,785902680,25352346,260979547,891633117,22530179,7,31424,48013,16023,32026,32027,32033,16038,2,139397925,160439654,9012291,6,14272,57624,6433,19236,6437,12838,3,376311450,4343647,144809125,81924368,6,20928,192013,64022,64024,192029,128035,3,163233293,139831256,34236187,26624518,7,14272,64013,64023,96024,16026,112027,64038,3,707977368,315357604,190878950,327680069,7,134592,64021,2176023,384024,960029,192034,768035,5,194838744,144139098,415481567,17900517,48390758,909314187,7,208704,2496021,512022,896024,1792029,1536035,128037,6,119771008,68088149,205728279,143274776,90482404,41129317,303104070,7,229312,384013,1472023,576024,640027,1152035,320038,3,353220504,77488932,10347493,8337,1,93,5,168535181,120440782,333782619,53028003,33370340,54067278,7,10048,281623,128024,76833,89636,76837,12838,7,11923776,366626315,72811351,503830040,338205466,126826148,59994789,909314066,7,208704,2496021,512022,896024,1792029,1536035,128037,5,210900416,75411999,118287777,72131234,87194340,54067722,7,10048,281623,128024,76833,89636,76837,12838,6,30310608,30118421,739619610,322848795,191156061,90718500,54067469,7,10048,281623,128024,76833,89636,76837,12838,1,152551012,8464,1,93,7,23078592,455190221,14981077,160075928,262829467,338807970,232247395,909312147,7,208704,2496021,512022,896024,1792029,1536035,128037,2,66511895,8372131,9226,1,98,5,90462741,620526872,980098338,198930019,92691620,47513876,7,17472,153624,140834,89635,38436,12837,76838,3,94297752,35001251,334307046,8459,1,98,7,90723072,71400909,142137302,265129624,349972323,25203940,176804581,8277,1,98,2,50150629,61307878,9302,1,98,2,653724184,317899044,81920530,6,59712,64021,320024,64026,384027,64031,2,104165538,17960229,47513687,7,17472,153624,140834,89635,38436,12837,76838,5,37927384,31956189,738470690,115166244,23451813,10240,1,95,4,277339672,5934435,211223332,30209381,0,0,11,250692965,13118764445,18161939874,886117797,7700518429,988211173,944605413,2053548262,155183396,583616869,6752401830,3,3274816,94306689,151726402,4,7557633571,5301315109,511239718,1004062947,5,294279616,153744067,37306372,44974273,721518274,13,4206978402,7107368344,6577755674,35914946077,7885657637,10615907878,30094214818,2382644900,17189750621,9659729763,3748046820,8270047205,2346641638,3,260231552,183386181,777333121,11,10193053085,5119595940,1793295901,1699452451,7089374757,12628825638,20166649699,300173284,1336080546,2901113125,3249166758,3,124634692,440097793,41350978,9,14864119325,26028013090,996537892,12541782179,821164198,1840425189,3083290918,3026332005,932161958,3,76298435,1713989,802820289,7,4189062692,66577957,6338348582,2732115805,2870691683,2960889828,2116614374,2,5818627,823298113,9,11693741478,9977251352,8413017627,26870822429,7389361700,23589574495,16280098661,2319177955,1298827556,4,97665216,153536581,41648580,951110466,9,956118429,6398379426,3251115544,465053219,1282553380,27383412262,22228342627,9957411110,8463980966,2,63161732,52569922,11,8163276189,36942579224,5186704923,26177058340,12242015782,2596394851,1164236645,505997158,1820444900,3114903844,1454356902,3,114789957,49126212,122768065,7,23142131224,22298146333,1836070565,3178878821,2310174950,1173399844,12491209126,3,105783360,18716549,220818564,7,21159597602,7460337188,6887892517,5812553890,9536030885,4350134565,6008359334,2,351642373,299992642,7,8823162392,1890051619,9261196836,2042103645,7240599715,3619469540,874154406,4,4323333,14845828,689493761,118245634,16,181117797,1746646436,5291312664,7899448861,3341199012,4118931173,23084656477,150533987,10234509158,458668004,7883421859,1337702566,792013027,870672677,1027934566,1804192166,2,95097797,161159812,16,5937399192,4665251236,5322544664,590800415,7392863779,1353451044,13226026533,8809596765,14222653282,11995547491,4934985573,571308262,6048295205,350565,6171593062,431188390,3,66092741,180443716,433063554,15,20126258589,2024273314,14319912477,4348155427,1788278308,23307576870,5604329181,4266985315,7516346212,15882405734,46454947,2079951012,2882783460,9613408550,11271993766,3,100131461,81916740,417037697]
private theorem ok_7 : checkLeafNats true 21578 G_26 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,0,9,146222260636384245255207,44544680535592604204120,32949920573367344567315,35863903500255243584894,7931140008706210020602,116510506342109591829612,51229611921479494317515,149399813670937673587755,33455026493281633715334,25,18816025,7,338112,2624013,128020,384022,2304029,1920035,384036,6272042,7,116544,704017,128020,128022,768034,640035,128036,197,1,90,6272076,7,102208,1088021,128022,512029,256034,640035,128036,1024003,5,43712,64017,192031,448033,128036,307206,6,6464,12817,51222,115231,38433,25637,198,1,95,163,2,88,97,2764850,7,73024,320017,870423,268831,960033,153635,179237,512098,7,23232,64017,128023,128026,64031,64033,128034,768005,5,12608,64020,128022,384026,64037,1920017,6,169152,256013,64020,192026,192027,192033,640068,5,59712,64021,64026,64027,64031,416010,7,23872,64022,16029,48031,96033,112034,64035,3763209,7,269376,64013,140820,422422,652829,230435,422436,227340,7,10432,4112,18965,31766,30755,6180,12837,1920100,6,83136,64017,128021,384024,192026,576027,320034,5,27712,64017,32026,32027,32033,7680036,7,585408,512017,64021,1152024,1536026,768027,960037,147,1,97,480049,6,14016,64013,64020,96024,48026,144027,51281,5,2752,12823,12826,12829,12833,345620,7,21056,32016,51223,76831,76833,19235,51237,614404,6,77504,12821,51222,76826,76831,64037,234,1,98,24,1704775697,145539094,6582296,1892089887,6729920545,1332551717,2059805413,1493132120,1386279889,1671324767,2030167137,4900725861,3133199767,8215066072,1493394917,33149302495,4385945439,13515966309,1097631713,12311693283,2548684899,398838052,810428709,2560149861,3,26840448,52080193,188460290,49,32768256,7,23232,64017,128023,128026,64031,64033,128034,7,185330624,967500111,298653392,50328022,407909791,42680737,185602917,3277057,5,2752,12823,12826,12829,12833,7,192361216,443974541,148401876,622086552,1405723423,13907556,269654245,401409026,7,116544,704017,128020,128022,768034,640035,128036,7,252724032,710845965,214687256,1155592474,851137307,1087417505,388369253,30720131,6,14016,64013,64020,96024,48026,144027,7,186288576,135081423,186225873,466512216,372349725,170411167,746570401,8708,1,91,7,73685696,960794763,494477647,180531607,364443672,190337251,151044005,10245,1,93,6,496438603,414756826,1196945693,2789281,7405668,224982501,1204226054,7,338112,2624013,128020,384022,2304029,1920035,384036,7,286109504,1067134863,795331419,278950175,398537697,194522083,75676965,401409031,7,102208,1088021,128022,512029,256034,640035,128036,7,298965504,474290827,276845522,600153175,25163939,10412964,4562853,401408072,7,102208,1088021,128022,512029,256034,640035,128036,7,35801408,167162195,475038619,133687135,183426850,231844835,4473380,176947267,7,73024,320017,870423,268831,960033,153635,179237,7,83380544,59291729,187104662,25373471,603965921,90871075,105785701,1204224265,7,338112,2624013,128020,384022,2304029,1920035,384036,3,236833825,112745316,45487141,401408138,7,161472,64021,2944023,768029,384034,960035,192036,5,105095898,107087389,337491745,101309988,857253,401408260,7,161472,64021,2944023,768029,384034,960035,192036,3,234663457,21459172,5845349,401412363,7,116544,704017,128020,128022,768034,640035,128036,6,571875607,86660701,375562015,1089288673,492267554,578191077,401409100,7,116544,704017,128020,128022,768034,640035,128036,5,89816733,157296223,543109089,1403584226,39528933,2260993094,7,3871808,1088020,8192023,6528024,6912035,2304036,320037,2,108090338,66326821,8269,1,91,7,59904896,855438987,131611153,62283863,20945048,107336287,64509157,8334,1,91,5,348152791,116549467,134427869,311030562,8049701,3317903,7,5323,2516,25943,1432,8922,5345,3940,5,95077071,123522904,283104475,316523679,203464161,3318029,7,5323,2516,25943,1432,8922,5345,3940,4,126822744,387157853,26266596,70472229,3318277,7,5323,2516,25943,1432,8922,5345,3940,6,26815255,139674648,394071130,98869787,228464671,279427489,884736065,7,307136,1856016,4352023,4800031,1344033,768035,896037,7,18776512,4052241,378228895,94476002,91143843,49684004,84716901,176947714,7,73024,320017,870423,268831,960033,153635,179237,3,479525533,35909857,83767525,122880128,6,83136,64017,128021,384024,192026,576027,7,24709376,281984664,284178079,322664225,100664611,31965412,140746085,40962176,5,59712,64021,64026,64027,64031,5,23051926,163490783,252733409,47325027,30594917,20484352,5,27712,64017,32026,32027,32033,1,3812709,1204224144,7,338112,2624013,128020,384022,2304029,1920035,384036,3,6653272,115112669,99093668,122882179,6,169152,256013,64020,192026,192027,192033,2,217553375,43213921,20481091,5,27712,64017,32026,32027,32033,3,130965535,54686369,16843044,1204228369,7,338112,2624013,128020,384022,2304029,1920035,384036,4,818388875,140215252,291463192,77202981,30720518,6,14016,64013,64020,96024,48026,144027,5,1071102799,296586455,28478296,34863771,191226401,401408069,7,161472,64021,2944023,768029,384034,960035,192036,5,109785238,143383640,574026335,92153316,27928037,401410187,7,102208,1088021,128022,512029,256034,640035,128036,7,28593728,77893584,386723734,888140379,159068639,211086370,97761315,1818624070,7,1472704,768013,1600020,10624023,5760035,1152036,1216037,3,180359375,327432791,158678104,8338,1,93,6,616795339,157509655,121984859,435141917,20625313,81029989,8271,3,91,97,98,7,24465792,23101968,74338837,413865879,96213723,307306719,19381412,401410067,7,102208,1088021,128022,512029,256034,640035,128036,5,242853952,121672785,289535895,180043297,8422308,8714,3,91,97,98,7,46933248,736743639,671525466,520092189,279909279,349598113,148932069,8462,3,91,97,98,1,214751266,8465,1,93,7,64525248,126405517,190931541,336222615,47502751,244649699,39851365,401408148,7,102208,1088021,128022,512029,256034,640035,128036,2,136507235,70049381,9226,1,98,5,58168405,274421085,176022431,1599336226,70802725,401408277,7,116544,704017,128020,128022,768034,640035,128036,4,63954271,160007841,144106914,86851427,8459,1,98,7,1307008,305614737,13629781,704009302,195056026,45133983,675390690,8278,1,98,2,442505047,149633185,9303,1,98,1,239257701,122880531,6,83136,64017,128021,384024,192026,576027,3,134553762,2470372,15926053,9217,1,90,5,16523158,161478813,15404063,13772132,24549733,39322712,6,77504,12821,51222,76826,76831,64037,1,83227941,0,0,6,6079657378,37566011231,3280910181,2459687076,4524370148,740256036,4,214684736,132675970,998052355,69402244,7,10845398877,132675423,1225775076,2563885157,11005999268,15621404837,1332881701,4,300198273,274015045,261730438,1069943876,10,7076877731,8701199780,14000838306,75070506850,50079295458,1741662309,4510886052,4299188452,4071479525,1616443684,3,3861504,216690181,300563591,9,3714704738,18162534239,4305590115,1857648613,302839908,8743082085,526760099,50202789,635742501,3,317661638,32484674,1002251011,6,2985358754,1228039715,3529377509,148326563,30765058212,1403267237,5,198853569,637514758,112560386,419678979,1107775108,3,2887272293,3575093218,912492837,3,292120769,397774152,116571909,10,8191215005,7611524516,41326135135,8466638689,21234550626,3437881188,1823795172,2167318628,1840806181,874080613,5,318122496,178676295,583988230,81288771,652813380,6,31048935261,3926787941,1636087909,1963391140,4203489445,113006885,4,175931009,44259589,28781186,29223684,7,17605141917,3274770148,28698589023,786671461,9285650532,570837093,8955521186,5,139186629,355995334,33643714,195826883,570909892,6,2778756516,8811157343,14667052898,3095189605,104184036,3054762277,5,104580928,70383749,149618247,846852294,212460035,5,8337024866,2860787556,4624512991,2298349668,3438147685,4,394233989,40619463,588384067,186908420,6,815851236,56141666,13495359458,7025682404,464156773,6076893346,4,198370049,108586693,12564871,383298498,12,3044775320,6035563941,3226461668,19146269,4942104100,12376749917,11402954594,12008589156,859494373,6038845540,4989626469,504027300,4,259322753,494870982,83873858,107004867,14,133772259,1481954712,1112983011,4118787615,234358307,13677455071,30864901986,200341471,22154110945,18903869538,819746916,7455328357,17120745634,702978341,4,101081925,31441607,69859586,151269572,14,663749981,574113251,2308154917,556906212,51565393759,20561221474,7732250467,9392600933,1801922532,5309941860,4393769061,1863555235,3000080548,457054501,4,129055879,881423878,641363459,278749252]
private theorem ok_8 : checkLeafNats true 21578 G_29 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,0,0,8,50848594585406272816573,35664746106653707197846,1813965374404947911756,97619316988347359007760,1776232667462189063616,33520956939554079167521,110846473186711397516299,93582710170196959247550,20,16512025,7,293184,2560013,64016,1152029,1920035,384036,192037,688042,7,12992,88017,8020,48034,80035,16036,8037,197,1,90,1100876,7,18496,192021,64029,12834,128035,25636,12837,512003,7,19136,48017,64022,96026,176033,16036,16037,134,2,71,95,163,2,88,97,198,1,95,1216050,7,27072,160017,32020,544027,480033,128035,32037,133,2,71,90,568332,7,14784,192007,10256,79381,15382,76835,15396,147,1,97,240100,6,10752,8012,8021,48024,24026,72027,1216084,7,29248,128016,544027,256031,224033,128035,32037,28416009,7,2054336,2304013,64020,1280022,3072035,3456036,1088037,6912010,7,405056,320017,512022,960031,960033,1536035,512037,1920017,6,169152,256013,64020,192026,192027,192033,480049,6,14016,64013,64020,96024,48026,144027,320034,5,27712,64017,32026,32027,32033,234,1,98,25,4362256,2441064470,2321195039,302895137,318586916,281964581,1673609700,10267685601,1471853349,678990687,1794245476,907420624,4386739233,2452579414,660378725,3589969315,18072069542,184653348,4012557978,3511457444,7631234783,10329073377,751797988,3260151525,303528165,2,17367168,226389505,40,61440256,7,55104,8012,152017,48026,288027,48031,120037,7,164100544,891281351,3347085,81911056,344123099,731954975,25947811,81920257,7,74432,160013,32016,64026,384027,64033,160037,7,159224640,1065566343,55737484,3692943,64716691,572197786,169522335,44033026,7,12992,88017,8020,48034,80035,16036,8037,7,351232192,1869765707,19647697,113605915,219289567,202993251,171299494,30720131,6,14016,64013,64020,96024,48026,144027,5,210005952,395416015,489425814,51066145,29059493,8708,1,91,7,17993280,828597643,113498703,73583316,547572952,369090779,584210214,10245,1,93,7,105431744,25418381,1279965006,391745752,195091227,102260771,2890981,70452230,7,18496,192021,64029,12834,128035,25636,12837,7,293082752,35154445,183410254,315029659,67763810,88194595,121074596,1056770055,7,293184,2560013,64016,1152029,1920035,384036,192037,7,191273152,464542797,1732130703,715383387,152179233,3111012,62595237,70451272,7,18496,192021,64029,12834,128035,25636,12837,6,246109077,81827480,386138971,372196899,165445028,403437734,9225,1,98,4,40805516,527367640,137013531,737477602,8266,3,91,97,98,7,58072512,209516172,86719952,77501592,44198426,601376859,146019365,70453259,7,18496,192021,64029,12834,128035,25636,12837,6,240128960,31890637,180854737,492596699,273749985,75200358,1056768140,7,293184,2560013,64016,1152029,1920035,384036,192037,5,416238413,255952475,309240733,136433380,78267942,77824067,7,27072,160017,32020,544027,480033,128035,32037,7,76897472,47500877,51726288,551443425,5489763,46990692,4066661,44032077,7,12992,88017,8020,48034,80035,16036,8037,5,55483537,84107803,266055071,634327842,81899363,62259269,7,22976,64020,51224,435227,345629,243234,102435,6,199394774,213177112,25164954,147048411,177318687,231707233,62259337,7,22976,64020,51224,435227,345629,243234,102435,4,728292235,165925594,124883163,120966817,155649095,6,266048,128020,832024,384027,448029,448035,4,130780561,197887640,272803675,164062943,98304517,6,5952,256013,64020,384024,768027,192037,7,7150528,152654599,161892683,41686863,4082392,396158623,53536292,31129671,6,22976,64020,51224,192027,102429,102435,5,132185159,46644369,43739860,252390491,34726627,30720519,6,14016,64013,64020,96024,48026,144027,3,744420815,178668443,119574561,31129730,6,22976,64020,51224,192027,102429,102435,1,77480993,8334,1,91,5,185466897,216584475,123153311,80062563,93324710,8271,1,91,7,103132672,96885127,856246923,246201359,18123992,30874970,424104475,70453392,7,18496,192021,64029,12834,128035,25636,12837,7,55485120,54116688,747337819,447500895,58996961,249824995,190991398,70451345,7,18496,192021,64029,12834,128035,25636,12837,1,50614628,8464,1,98,7,18176192,100751180,417393169,224333599,322499811,45238564,64034405,8713,3,91,97,98,6,150998800,603151322,647414107,211506143,453285345,642693222,15360128,6,10752,8012,8021,48024,24026,72027,7,38450432,52689230,201609046,234536095,34353697,3817698,140741604,44036368,7,12992,88017,8020,48034,80035,16036,8037,4,1050622299,4869215,1088415713,357284451,77824065,7,29248,128016,544027,256031,224033,128035,32037,7,25272000,16779340,153948688,121222038,69703899,92955231,28224931,8466,1,93,7,54431744,53439565,138544600,826400219,565630813,73174243,166857830,98304138,6,5952,256013,64020,384024,768027,192037,6,224427224,260555802,177428635,497295841,8663652,474275942,98304271,6,5952,256013,64020,384024,768027,192037,2,12150605,4195428,1056772370,7,293184,2560013,64016,1152029,1920035,384036,192037,4,107293645,67324820,131244566,154123748,122882179,6,169152,256013,64020,192026,192027,192033,2,53238744,344297247,10243,1,97,3,124572632,105261407,407600038,9219,2,88,97,3,22370724,15869285,77609702,40961107,6,59712,320007,64021,64026,64027,64031,1,2456035,3281158,5,5184,12827,12829,12833,12835,1,6313249,0,0,13,1953510118,83596326,288716117,782034271,28529075622,6382945816,4424988195,1075406372,11826742950,1013245670,1182210147,13403105382,2944145636,3,86482242,221617027,1846655428,7,601880088,11256993315,1707722468,3987351524,5504124902,516638948,4543834534,3,41850117,293838850,757961990,16,1443144804,1855550755,31732712806,15333905814,15364879779,4038579747,1638090276,15345190438,8368264923,11371951837,21799810790,2935400415,6771439590,5754812515,4753017060,90894195110,3,590285376,486630147,138571457,13,2659582806,176993621,3659388251,9118979494,15289574950,3581269667,19221997279,3026126564,14598571750,1234548707,23219992550,2066651236,1900730597,4,480682432,415366081,477212166,647060036,12,8074093348,2053076067,967394404,11174835302,18280191398,1145796120,5559989795,4138260004,12813379110,2746144484,2280904678,1532659939,4,73072195,274018305,488187718,242717188,5,2229716708,3799549670,7565125731,36784253030,14154017190,3,320464898,614262656,846942145,13,676357467,6304531814,10243622305,6911735524,44682450662,10126399327,12917819238,983939044,26747123686,591464548,4027586787,11559885030,57128384934,4,193405189,87682049,391555206,343756164,6,215221539,15836132774,881514008,2276632292,15264646886,400726115,3,174965186,59106945,829096196,14,12816335702,1454089057,9041454118,741528676,12138329499,4635887014,10611386079,11914524390,1695438819,11000010726,9647253604,10176903270,512600292,3045542117,4,652890242,623626112,33657606,779510148,4,645400099,13662074982,992323812,15664073126,3,217612608,496267393,11373572,9,6750983715,36539274790,1892984548,8129914598,2570950628,2378168419,1557870692,14711314662,45204957606,3,670260032,413316998,127341572,8,10505549533,5187102435,5818984164,147245028,6938482787,26872826086,7762245926,4345203110,5,114051392,29266371,585778049,407899334,862946436,13,7750505444,441832740,2686371224,3049063843,7803946525,305329700,1319966245,58418916,13538146022,2520086628,6009759974,7007930662,45582813606,5,21880903,281502848,46065219,155698625,152848582,14,5432460383,1580135522,5720175903,2018375009,2520049187,23935518431,468952802,3473970915,32183293670,10512709606,291608739,3756497123,10954918118,50930141606,2,180041221,75742722,15,261386726,5368533988,3148108899,474281060,9383748710,16741737889,2679965091,17839629734,3040691741,472872483,35206026982,8477837283,610269156,2049980516,1125705958,5,366162688,8469635,490308033,345391750,214705732]
private theorem ok_9 : checkLeafNats true 21578 G_31 L_9 = true := by decide +kernel
private def L_10 : List Nat := [100000000,0,0,0,4,127818177517271564469490,131748807484118332656653,42412667937354987330739,55251303691975264695318,23,22272025,7,378048,3968013,704020,1920035,384036,192037,1152040,688042,7,12992,88017,8020,48034,80035,16036,8037,480049,6,14016,64013,64020,96024,48026,144027,197,1,90,147,1,97,76876,3,2752,12838,12840,198,1,95,1920017,6,169152,256013,64020,192026,192027,192033,512003,7,19136,48017,64022,96026,176033,16036,16037,1664006,7,32448,128017,128022,256031,192033,704038,64039,640098,7,37568,96017,16024,16026,192027,48031,80037,163,2,88,97,1280081,7,74432,160013,32016,64026,384027,64033,160037,4992005,7,82752,128013,512020,192022,1536026,192036,2304038,5196810,6,333888,384017,716835,422436,179237,665639,320034,5,27712,64017,32026,32027,32033,155904009,7,11356224,11776013,1216020,16128035,23424036,4032037,3840039,6272012,7,312384,128016,192022,960035,192036,2176038,192040,230468,6,21952,38426,38427,38431,12838,12840,217,1,93,6404,2,832,3238,20352020,7,1207872,1856013,704020,6144027,960035,9216038,1536039,518484,7,19264,48016,182427,28831,3238,38439,3240,27,14813982720,419335831570,96421326877,119815417889,57457819684,267460132901,7373180967,145542001485,128770138981,100808283160,189322818595,880586650706,423453713501,6770300004,678125258212,345766606311,22670559076,137615190115,386908350631,74114398435,375827577060,559069280486,269594028263,153095502116,96431536424,379116144998,153637845480,1,2746211008,42,40960256,7,37568,96017,16024,16026,192027,48031,80037,7,24246515712,31423981135,6667703835,15639437407,43531907745,4963824548,24560733414,81920257,7,74432,160013,32016,64026,384027,64033,160037,7,20070675584,25564394381,103418312911,37352489366,42775197530,40325040539,6000164327,4915330,3,2752,12838,12840,7,9088239168,3982469197,5775411920,28496861659,18307466595,14441150501,2632869159,44033027,7,12992,88017,8020,48034,80035,16036,8037,7,29394173632,36251851661,8812211224,80017183515,4188491619,6011115556,507585765,4917252,3,2752,12838,12840,7,27463579456,23978612112,30097198427,33588210527,107856881314,22352523043,1670914980,30720133,6,14016,64013,64020,96024,48026,144027,7,19876709824,4278659793,68357703128,19695016027,58411973153,9946637350,11716557415,319488069,6,141504,448017,640020,1728027,192033,384039,7,7632841792,16871320653,8891451729,24005173143,2057184346,16556834788,24290648167,1425410054,7,378048,3968013,704020,1920035,384036,192037,1152040,7,25279509184,33453748625,90075826967,45736143007,26095835491,47906483750,682846119,8455,1,98,7,2339917888,17810859985,130491863768,51640292507,42139636515,4583823717,42626585831,8712,1,91,7,8065460416,16132421901,4967574161,32720030551,12463304856,8741735011,14471973734,10249,1,93,5,16626110935,8724428763,14287539229,4510879395,3815220776,1425408266,7,378048,3968013,704020,1920035,384036,192037,1152040,6,61873765515,22323652244,87440344344,4428563931,48269148385,18855037990,4916235,3,2752,12838,12840,7,21001107392,12839813133,5971941904,33176199003,41213112482,3445250659,9836807204,44032268,7,12992,88017,8020,48034,80035,16036,8037,7,47819388685,52931302801,45338862682,42274286875,11608594081,462390885,24605042855,647168141,7,252096,128013,832020,4864023,960035,192036,1152040,6,46104041611,5298722832,15490700762,56396662241,6511935460,12023847782,12067337,7,16331,13005,8404,75863,27672,39002,4645,7,1743095808,8153148811,8012455504,16924081431,4196457624,54626379231,607023013,647168073,7,252096,128013,832020,4864023,960035,192036,1152040,7,34849792,51634246223,5893796503,30762602520,25096236127,41147786273,25815899942,540672525,7,6592,704017,3712023,960031,960033,128037,384039,7,1304451712,17052733835,37659982871,52502860248,46160945885,42729531295,6573245927,319488515,6,141504,448017,640020,1728027,192033,384039,3,7415986253,6786611803,15924775009,8270,1,91,7,3000678720,62994057613,16867975185,28419099287,8110267288,12990234021,58597893094,1056768131,7,775488,512013,1472020,3840023,3648027,3840035,768036,2,20130650779,17619384861,8463,1,93,7,3310273664,27118369485,52720824272,59653660567,33885087779,21823290852,1687409767,8336,1,91,3,39035310417,7923444631,52271990747,540672081,7,6592,704017,3712023,960031,960033,128037,384039,7,4551521472,2170794768,63738529623,20330057114,5215455201,13498324325,117359113574,12066961,7,16331,13005,8404,75863,27672,39002,4645,6,1199704856,6301309018,25977596635,12229201505,6380505188,536469221,29491328,7,21952,115224,38426,153627,38431,12838,12840,7,2227109120,5126366488,26425268570,4231234276,14050537126,1395272359,6698954024,2777092363,7,4368192,4096013,1024016,8448023,9024035,2112039,576040,1,2596314785,118784267,7,147136,32013,512023,448029,160035,128039,128040,1,1496357784,33177665,7,19264,48016,182427,28831,3238,38439,3240,5,42157118168,4946374175,23454460646,17362342823,18714545320,425985094,7,722496,256020,1344023,1216024,320027,1344035,448036,1,13063691928,14746689,6,21952,38426,38427,38431,12838,12840,5,15761252621,3537775651,3989429860,10835269350,6503315176,1425410194,7,378048,3968013,704020,1920035,384036,192037,1152040,3,18780914509,37067437853,5142869736,4916303,3,2752,12838,12840,7,4114861312,5387199441,48684378455,11835671587,5476502500,17412525670,5319315048,30720518,6,14016,64013,64020,96024,48026,144027,4,47404047055,11458178836,12380567256,18698261851,411795,2,832,3238,2,9895198627,180678054,1056768070,7,775488,512013,1472020,3840023,3648027,3840035,768036,4,5339356177,11463906907,15803752354,45410083,20481093,5,27712,64017,32026,32027,32033,4,14239332065,5214070436,7826433637,6805086375,122882181,6,169152,256013,64020,192026,192027,192033,2,8573396708,8325446693,9300,1,98,2,10714173339,45090216482,8277,1,98,2,6862235473,10391756451,44033106,7,12992,88017,8020,48034,80035,16036,8037,2,10291851170,6538472424,44032086,7,12992,88017,8020,48034,80035,16036,8037,2,4198008283,952733799,0,0,9,558411982952,543438026918,876016208102,116365314340,367307774248,16824441191,163143014760,3284536158632,344450124264,1,5904922048,9,490256417633,365814743910,16469541969,2761869063714,57855784677,333415192296,350837679974,1142520038,69800167716,3,11659563201,58296266306,6747652160,12,2487135557030,358701532631,828578412071,1693628507869,896139589349,413298939879,350790137832,364950632613,354968479911,1287136381158,279775525156,120900098600,3,8333978753,38095761923,32677339010,11,239802479457,119455331172,234548991528,119190578916,30970894053,1376560101096,68753037156,388367124456,58541951205,584111610280,553120918056,2,1984896129,2118445954,11,274684765284,191075616291,471795492388,180474959399,594741933608,21156488936,211262736548,127971916069,255162403174,324538800551,17542330792,3,163829889,6762672899,13393719042,7,1137590474264,720288630504,833256392551,289620953383,76868770151,1056066238888,325399108136,3,65593369731,1301885954,25168887808,15,424786137956,253744477283,527250917032,1837893355229,15214597858,1317574109284,68588017891,2134745389286,357249591527,234966014244,864332278054,22119393576,207568632168,559816845736,384537193000,3,17840041345,4935211266,63973346560,10,176925127975,70927847,342217950744,753497636,92194805286,252566095588,1439403501288,86980471080,121305536870,205825292840,3,124968961,6366840387,19152225730,8,5858976613,82947315227,1828548495074,83375273829,678817507175,274364131176,203904354404,129423202663,2,13967991361,20061556992,12,81682715495,121465242597,890861819365,38301415589,30727047395,357771057384,828299716902,110773770535,3532323112,145015941477,575856609704,178372708904,2,21487877057,4666992258,10,517924168792,226002322978,546587031077,70762014247,166347638503,252310210536,6851844261,152447359336,708851526054,46878128616,2,14753161409,57594748163,9,192107202216,243549214436,742509659880,116027058013,287047980903,8148342883,1238729464102,132060506407,258491791720,4,38346468417,56249456643,19444350466,18292334272,16,235972821732,86954263373,169883054949,260995073446,260665300516,78209775143,424851375844,277697210087,3265480675,198109366248,264282429540,105141901541,157345757478,874585684390,525923080615,56865163688,2,6023196099,13816592642,15,298676577000,53335606567,52426126632,30484772328,14048433700,521678546470,486415636191,62264010468,165434111717,174250383079,420167682147,368629848168,52978538856,1871165135270,38002088423,3,5760072259,9949783810,2701584896,18,39714276197,315818496995,490002707732,181388920088,124524533028,112357275047,15418791396,111920764451,67892352739,133122156264,396062902369,364433365093,445987350692,95162058982,27528431911,1012114532776,73348692455,47947475496,0]
private theorem ok_10 : checkLeafNats true 21578 G_35 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,0,7,149366295299606893313074,41247804563422471128222,33305528369970384258532,149390332451355158856813,50899270847413915567146,92016250981492474946727,57576116999622360898658,23,16512025,7,293184,2560013,64016,1152029,1920035,384036,192037,4736042,6,82752,704017,128023,640035,128036,128037,1104049,7,42816,192013,104023,288024,160027,24035,80040,197,1,90,147,1,97,15744076,7,259136,2752021,128023,768029,1920035,384036,256037,198,1,95,2688017,6,249664,288013,160016,64023,32037,192040,2624003,6,126272,704022,96026,96031,256037,320040,864006,7,18752,48017,96022,144031,304038,48039,32040,672098,6,33344,112017,96021,128023,64037,48040,4608035,7,6336,448017,224021,96031,480036,192037,768040,1344081,6,75328,32013,192016,256023,128037,96040,1920005,7,46528,128016,128021,192022,192036,512038,256040,5196810,6,333888,384017,716835,422436,179237,665639,5376034,6,484928,896017,320021,128023,64037,384040,77952009,7,5650752,6496013,608017,8064035,11712036,2016037,1920039,220172,7,10176,5136,7701,7702,38435,7716,64038,5376068,5,484928,1216021,128023,64037,384040,1536100,6,67776,192021,64023,384024,320027,64040,1344050,7,47808,96017,256023,128027,96035,96039,160040,217,1,93,921684,7,33216,76816,38421,12823,294427,76839,12840,23,424615972,2382544933,421126184,1068749861,1227838951,837449192,4413802020,1056175781,813405924,7942657892,714479463,701781864,4831827938,1209239655,7613544552,6779631780,6280956071,5642389672,4785440996,3558684903,532515048,3024980264,4798978406,2,110826560,27829377,42,43008256,6,33344,112017,96021,128023,64037,48040,7,254514944,137925272,226372827,114290463,629719398,108864167,51492840,86016257,6,75328,32013,192016,256023,128037,96040,7,218832960,100796941,599348374,268610392,114899866,606115739,98999080,1007616130,7,259136,2752021,128023,768029,1920035,384036,256037,7,65168064,32337680,158755349,253509591,141312611,9325476,45276773,303105027,6,82752,704017,128023,640035,128036,128037,7,379755968,128129808,865700443,898688605,139727843,37627175,487392936,1007618052,7,259136,2752021,128023,768029,1920035,384036,256037,7,280494848,102092437,294564379,286964637,589081250,9720165,124085927,70656133,7,42816,192013,104023,288024,160027,24035,80040,7,191979520,204509073,199640411,19335647,189928614,26484967,89022504,86016069,7,47808,96017,256023,128027,96035,96039,160040,7,86241216,116488269,46423523,24851236,226147878,59440359,122282024,1056770054,7,293184,2560013,64016,1152029,1920035,384036,192037,6,354405504,328643089,763962843,615544226,9297699,65931111,8455,1,98,7,38897088,382981841,302578840,176924571,72656546,262410659,147691943,8712,1,91,7,107582528,165324877,85084881,114107671,366483160,207935581,84053475,10249,1,93,6,223593933,388599517,78630241,33933028,186917798,58551399,1056768266,7,293184,2560013,64016,1152029,1920035,384036,192037,4,33322125,88549475,235761252,421552744,1007617035,7,259136,2752021,128023,768029,1920035,384036,256037,4,212595264,4115021,60505508,68628581,303104268,6,82752,704017,128023,640035,128036,128037,7,1098112,105021069,187268251,119887075,3302758,186950759,256786920,335872141,7,125632,64021,2688023,384029,960035,192036,128037,5,264684816,247734746,170540577,13898597,109767080,61440521,6,7744,64016,448023,96036,32037,96040,7,234883991,429228696,232178778,13994847,18057637,275844967,37811752,335872073,7,125632,64021,2688023,384029,960035,192036,128037,6,76800081,342408664,414588319,114240610,135818790,116255143,1138688525,7,69568,1216017,7488023,1600031,512037,1216039,640040,6,97293072,215232218,592525403,140567589,66690151,107813992,86016515,7,47808,96017,256023,128027,96035,96039,160040,4,130448845,35802459,352261533,17019880,8270,1,91,7,37428672,430810128,183155671,220314328,289968163,15630438,490692072,61440270,6,7744,64016,448023,96036,32037,96040,2,243947677,56160616,70656131,7,54528,96013,328023,144024,80027,288035,40040,1,91882205,8463,1,93,7,50180096,283257997,273882576,455018967,483611739,267212067,230401636,8336,1,91,5,153009175,365563099,749620706,130102179,145005032,1138688081,7,69568,1216017,7488023,1600031,512037,1216039,640040,7,57580672,204939160,186850330,653177883,401937439,122727781,74327912,61440145,6,7744,64016,448023,96036,32037,96040,6,480574874,38406491,24643743,52906982,26659687,35587688,98304128,6,67776,192021,64023,384024,320027,64040,6,88362010,33376733,34069473,129451556,34000486,5911976,58982465,7,33216,76816,38421,12823,294427,76839,12840,5,163683349,77914079,20474210,30893990,63060839,663553094,7,1126848,448013,128017,2112023,2688024,2112035,384036,1,239996248,344065089,5,484928,1216021,128023,64037,384040,2,90970084,69862887,1056770194,7,293184,2560013,64016,1152029,1920035,384036,192037,3,166250459,461504797,34266600,1056768147,7,293184,2560013,64016,1152029,1920035,384036,192037,2,496757597,83255716,1007617103,7,259136,2752021,128023,768029,1920035,384036,256037,5,39101504,19636880,607788055,212323683,117878756,1007616084,7,259136,2752021,128023,768029,1920035,384036,256037,5,37801109,73249951,20518051,337156902,1877287,70656518,7,42816,192013,104023,288024,160027,24035,80040,5,182221457,1982808,539867547,251602466,188044968,411797,2,832,3238,1,13823527,70656070,7,54528,96013,328023,144024,80027,288035,40040,3,154458200,34853659,29622632,344065093,6,484928,896017,320021,128023,64037,384040,3,204612068,114259621,133773799,172034181,6,249664,288013,160016,64023,32037,192040,4,82204066,21407396,101305509,21350439,9229,1,98,5,19980817,441936920,974494306,13020899,31567719,303104086,6,82752,704017,128023,640035,128036,128037,6,30080145,556124827,908356194,6341667,103169703,11856808,335872264,7,125632,64021,2688023,384029,960035,192036,128037,2,6751911,80590760,0,0,10,2296116643,20789237599,29915617126,5062584167,2521368743,7329798372,2346784999,960321828,1240914278,3823090216,2,487603202,114307073,5,997156580,5247813476,4588861285,2286667940,5447477475,1,529153152,12,1638282789,9819559645,1542645477,12404742309,5301418150,9659435175,4485966051,12287645924,11744643302,1366370600,1709353383,379513319,5,134877571,173488260,469525186,311251457,342445509,13,384951845,2575824423,9896953572,4282504933,2137143015,1296058211,3041642340,1452570856,737437991,1663519016,8600193382,1059707368,4994394664,4,160146112,934504642,107738689,18394181,11,6982170148,2352244451,702818020,15063869286,16654141602,7018326179,28528085156,691898597,400316775,6674919,428755496,4,56728963,530398084,66951616,168196225,5,1729333095,6293297318,4111825128,2742991143,1066916392,4,852164868,34721600,488318978,96535301,13,1306895204,772482467,835729125,42263418719,4867319652,1046894437,341591911,3055876323,3391756518,4903074023,26394396966,1369913639,3616307752,2,328266755,315185216,7,4202890980,4278666981,397854949,620587239,6712314214,2794592744,3982944808,3,64472708,163772674,10590981,13,859845477,2094470696,11596891874,1216222947,12235900771,1376495460,6218643301,5494052711,3253282984,1374468325,762058984,232352036,2480793894,3,176994179,546881600,25782981,10,1609963037,1948247781,19581675362,1356728488,3585857830,898070823,2443446568,3694041446,1174518120,785029672,4,136508675,176274434,511716609,180596869,10,1828263463,5665765092,2953946853,4050851559,650864483,12574046052,16164460706,1200441509,4523399400,6868396455,5,234696707,388532612,519728390,147122496,167371717,7,3284710947,4298192423,2187298653,16626542755,3608680680,7247046950,158398952,6,73767171,641269956,459400326,190378688,26732673,138091461,11,269947751,4610717533,6110103396,1439991653,6689294500,36571364,141916455,6078736680,2846329192,2098121192,345860648,6,3356675,244390726,31756672,177127170,100484225,16481413,16,1071375845,42919652,3430201186,4532488037,1526007655,7511799970,3265775783,8579471528,2040588515,1002957028,1775192293,587225319,403929447,1094199656,260819431,3504339432,3,73257606,75904960,61591429,13,182413028,141916004,11509532518,730282152,562387173,4741826792,326822183,2863585576,7526615398,119146855,3353172328,1381980647,4764326440,3,113015171,245103110,174073217]
private theorem ok_11 : checkLeafNats true 21578 G_36 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,0,4,149392446730932075873383,75925953819439994123308,69829712433098122118152,10754511444311802887171,23,17280025,7,312896,2624013,128022,1536029,1920035,384036,128037,25984042,6,496448,3776017,3584035,256036,896037,384039,624049,6,28032,32013,56020,144027,120033,72039,158021,7,5453,40863,66017,21220,32422,13351,32424,147,1,97,10624076,7,261824,2688022,384029,960035,192036,128037,2752040,198,1,95,1664017,6,152768,256013,128027,128031,256033,64039,1024003,5,43712,64017,192031,448033,128036,112646,7,1856,7697,5142,28191,23073,5155,46118,896098,7,53696,16015,128017,256027,96031,112037,16039,163,2,88,97,1344081,7,77248,256013,352027,192031,160037,32039,32040,1792005,7,50368,96013,256031,416033,160036,896038,128039,6912010,7,405056,320017,512022,960031,960033,1536035,512037,128034,2,11968,64015,28416009,7,2054336,2304013,64020,1280022,3072035,3456036,1088037,2329612,7,111168,51213,268822,384035,76836,704038,192040,1056100,7,57024,48017,176027,240031,80038,128039,80040,1408050,6,34496,192017,128023,448027,576033,128035,1408020,7,74304,128013,512027,192031,320033,192035,512038,192084,6,5056,32013,64027,80031,16035,16040,6404,2,832,3238,25,5654372365,6081818639,859758614,9408426015,670122019,1805213732,1684865061,14459798482,1859204199,203589027,21746124321,118228518,19659896543,1105532644,766949220,602486947,7609665700,9485969576,489523428,78571751,394733863,5732960614,504293735,13858572711,1481222631,3,23474176,122336705,177198530,45,57344256,7,53696,16015,128017,256027,96031,112037,16039,7,216348160,245570895,236748123,473865057,103461029,741142310,27052967,86016257,7,77248,256013,352027,192031,160037,32039,32040,7,240510016,123713944,45680923,1109589281,2795556,876570790,135706663,679936130,7,261824,2688022,384029,960035,192036,128037,2752040,7,51373696,288314829,203263703,594903583,338531811,38828133,311140392,1662977027,6,496448,3776017,3584035,256036,896037,384039,7,246285120,643829837,518289748,855521751,452860005,3754933926,70401511,679938052,7,261824,2688022,384029,960035,192036,128037,2752040,7,329626240,890070939,259636637,1110397087,464379490,113322659,38984676,39936133,6,28032,32013,56020,144027,120033,72039,7,241158656,286727825,356701407,850789089,74678372,508924838,84769063,90112069,6,34496,192017,128023,448027,576033,128035,7,48172864,433778779,323034013,852550945,213810211,129824100,54697062,1105922054,7,312896,2624013,128022,1536029,1920035,384036,128037,7,341669120,1284493327,556469851,735953057,84534435,172279654,126249895,8455,1,98,7,10063360,273604303,634932568,420614491,547806751,577006563,186770533,8712,1,91,7,49270016,44077903,272507220,377072535,641829153,11309861,208472487,10249,1,93,6,272223309,838970845,22612707,544943142,66832679,187169576,1105920266,7,312896,2624013,128022,1536029,1920035,384036,128037,6,1702797,50381974,308482589,383207969,178230243,342051046,679937035,7,261824,2688022,384029,960035,192036,128037,2752040,6,283180736,323785805,167239439,147116389,882607014,94974119,1662976268,6,496448,3776017,3584035,256036,896037,384039,5,82648785,215185430,478105176,5000287,105083493,65208461,7,29632,435223,92189,184355,35877,30759,23080,4,1005403617,300170534,176408743,59158568,41779721,7,11584,32013,121623,134427,134433,51237,76839,6,140565007,90277467,500815071,661850017,281164647,164187688,65208393,7,29632,435223,92189,184355,35877,30759,23080,4,129310168,42390495,221150881,253901158,11870733,7,27857,46743,88289,4770,4515,741,42984,7,8165120,110554445,981477275,183982237,273907041,269490789,1079452006,90112515,6,34496,192017,128023,448027,576033,128035,2,256891613,103788897,8270,1,91,7,57450944,254227661,454712987,636338337,147054435,260646182,105535719,41779470,7,11584,32013,121623,134427,134433,51237,76839,2,40113117,59225895,434176131,7,358976,256013,448020,1536023,832027,1536035,256039,2,206351389,211812776,8463,1,93,7,116099456,299395483,1486622749,319328799,113080225,231435875,1021481958,8336,1,91,4,362159249,101933595,11343527,245296360,11870289,7,27857,46743,88289,4770,4515,741,42984,7,56079168,828965079,45986205,776199327,219149153,273320356,173498406,41779345,7,11584,32013,121623,134427,134433,51237,76839,2,97294239,126198568,67584128,7,57024,48017,176027,240031,80038,128039,80040,7,72820032,97885133,438372566,279365599,14950500,3839397,73920808,884740363,7,1393088,1216013,1664023,3264033,3648035,64037,1728040,2,29428001,10242727,12288065,6,5056,32013,64027,80031,16035,16040,7,19654144,365635675,456795037,1039190175,290669091,105692324,106195366,1056769094,6,1979456,832017,1472023,3264035,448037,1920039,2,141743889,98139816,647169089,7,1001024,448013,2880031,192036,1408038,320039,1408040,4,12063629,252416225,136846948,15132198,1105920146,7,312896,2624013,128022,1536029,1920035,384036,128037,3,84659789,370575773,160804647,679937103,7,261824,2688022,384029,960035,192036,128037,2752040,5,30248384,176401231,351472215,191789926,113795879,679936083,7,261824,2688022,384029,960035,192036,128037,2752040,3,204880611,69659492,121024232,39936518,6,28032,32013,56020,144027,120033,72039,4,1025445967,83722075,11437983,308769697,434176070,7,358976,256013,448020,1536023,832027,1536035,256039,4,127355025,96744802,8318631,209051368,8193093,2,11968,64015,3,237498326,96594209,108609125,106498181,6,152768,256013,128027,128031,256033,64039,3,7923606,39446879,97437285,9229,1,98,6,474608593,12961240,703573538,23733027,10729703,26543400,8276,1,98,2,12228561,101698082,1662976085,6,496448,3776017,3584035,256036,896037,384039,3,421597794,17689507,50828136,9302,1,98,1,28358627,1105924367,7,312896,2624013,128022,1536029,1920035,384036,128037,4,96107597,111460763,1328644001,564854183,1662980359,6,496448,3776017,3584035,256036,896037,384039,5,96347345,1168978971,2227168545,564682019,244719784,106500353,6,152768,256013,128027,128031,256033,64039,2,2504419,68590631,0,0,9,3775681957,5690574693,2437916900,1799207141,2037561575,4671220070,1252063592,33170545064,313944616,3,114200704,126678337,144003011,11,1139299427,15611176801,7838500961,10642999459,92014759,1661156,5795096807,1649838376,775801191,2237327720,702847464,2,281388867,556874626,14,1762423655,7073068125,13124634006,6804358563,1215714724,858105698,28496062568,7933753512,2793593059,4610021607,575695205,3606182248,1971722727,9399564840,1,762382913,13,18023662433,13337126312,1419752932,10738718566,923649895,14604744680,1715099751,993331365,3647133864,2558060773,332589287,3319077160,15550552616,1,102022722,10,2323088483,2422236260,2802525602,328746405,5456741800,24884771,10587408547,4850714788,1043261671,4367759784,1,116054786,5,855414179,967346021,695453797,1250613477,8290568616,3,198267265,842248323,57825474,11,915940199,3588040549,11885164644,14214105251,1536714981,678152488,11895945576,8828344743,833735143,5759453672,2368916008,1,636526656,13,465929061,1870214567,571721445,1214461795,1847404519,1991280867,2192460005,66992359,5678745896,407304550,131885415,3574950312,3083278888,1,111332547,6,5898266023,6074750821,316610535,8921958500,1796626661,4142729574,2,418875331,196000834,6,11397334422,128936229,3771668838,696719719,2485615079,4304714280,1,659109634,11,5228177255,2711799775,18183944168,982128740,10071279779,2846583015,43231589,23610431910,27765160,287386087,2357918248,2,47931265,531883523,14,64578659,490882472,37402933089,5222971237,1356879848,10375604324,27342690467,748189927,262527271,3861403944,2951166311,6378248552,622418407,3837512232,4,55019392,529641089,882786691,171647938,19,143733607,9260618710,844977124,29661046177,6124909991,543737316,3030554340,1220966242,2920802147,931526501,35991844838,25157716070,921024739,556124389,1183709415,198719845,7611681191,909879783,581093928,2,67379969,368726018,16,879838312,3673289891,12427404705,4226094503,5265090403,264300389,25090123745,8618616807,797120674,7667185827,213051619,176916711,3658791272,40822061478,78334375,1658915304,2,55145536,80329667,16,803410786,37110629,223417447,5522748838,4959688420,901449829,2543917219,427407527,655227109,239782119,4944124136,40503590,142145832,2047400294,16131492264,12990708264,2,101887424,195261570]
private theorem ok_12 : checkLeafNats true 21578 G_37 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,0,4,120909507870833997825085,7120978029905764869197,148746154338751340350568,26267316733720548125714,22,16512025,7,293184,2560013,64016,1152029,1920035,384036,192037,25984042,6,496448,3776017,3584035,256036,896037,384039,4992049,6,204096,704013,448017,1152027,960033,576039,197,1,90,147,1,97,15590476,7,245952,332816,2598421,2150435,153636,537637,230439,198,1,95,2944017,6,272192,384013,128026,256027,512033,64039,2560003,7,119872,64017,512026,320031,192033,128037,512040,1280006,7,23872,64017,384031,192033,64035,512038,64040,1152098,7,68288,176017,16026,336027,112031,144037,16039,575907,7,64657,39258,102623,163297,12901,85799,51496,1280081,7,74432,160013,32016,64026,384027,64033,160037,832005,6,23232,32016,224026,288038,32039,128040,3328010,7,205632,64017,704031,192033,768035,256037,256040,320034,5,27712,64017,32026,32027,32033,58368009,7,4234304,4736013,2432022,6336035,7104036,2240037,192040,220172,7,10176,5136,7701,7702,38435,7716,64038,640068,5,59712,64021,64026,64027,64031,624100,6,30336,32017,40021,144027,120031,72039,1408050,6,34496,192017,128023,448027,576033,128035,704020,6,38592,32016,256027,256033,96035,256038,24,3749564447,1790668837,2340372520,3000873826,11219559391,1154577378,10781959144,3057546597,10403349983,923444709,3302049256,320444068,2082572130,286648164,21690213,15473653608,4300249059,510433253,3660118116,9860397219,231188709,3023554792,323889447,593050087,2,2263232,112427201,40,73728256,7,68288,176017,16026,336027,112031,144037,16039,7,89312064,2194918287,789776784,6309847,63849368,455420511,222100899,81920257,7,74432,160013,32016,64026,384027,64033,160037,7,234925376,62113880,70311130,52427931,625798689,705120998,48047015,997785730,7,245952,332816,2598421,2150435,153636,537637,230439,7,69009152,53590544,227684951,163457245,477245535,160194145,281496291,1662977027,6,496448,3776017,3584035,256036,896037,384039,7,335471168,262998157,34117841,518507479,508288794,374807453,22833063,997787652,7,245952,332816,2598421,2150435,153636,537637,230439,7,274376896,79971792,427963095,656512351,943907490,112343523,582561766,319488133,6,204096,704013,448017,1152027,960033,576039,7,229744000,212991311,461507739,282404831,41487651,39282534,343572648,90112069,6,34496,192017,128023,448027,576033,128035,7,28911488,145913997,58961041,127836065,96241443,48496164,61612070,1056770054,7,293184,2560013,64016,1152029,1920035,384036,192037,7,288924288,148087949,1681056015,43731544,201986266,898594907,81997285,8455,1,98,7,18318976,505150225,238320344,263328095,367851554,310404451,16745701,8712,1,91,7,68202560,649470091,621706895,2636311,100754019,107921254,137551783,10249,1,93,5,65951701,945848541,121963299,671754022,118383911,1056768266,7,293184,2560013,64016,1152029,1920035,384036,192037,3,47567003,91978407,583718824,997786635,7,245952,332816,2598421,2150435,153636,537637,230439,6,245195008,19615693,75464145,29416087,353432157,42433127,1662976268,6,496448,3776017,3584035,256036,896037,384039,4,414588187,984193249,276817507,200935528,802816141,7,337856,192021,5632023,1152029,2304035,448037,384039,6,153223440,84988698,218698011,893067809,177972262,107035175,122880521,7,26432,64013,704023,192026,384033,64037,192039,6,410778271,194316001,122499237,198767142,116411559,8247144,802816073,7,337856,192021,5632023,1152029,2304035,448037,384039,7,339149583,88239574,310794271,31367393,21381667,13546213,78579816,8717,3,91,97,98,6,123473424,297439066,776741083,42428639,265939745,176707429,90112515,6,34496,192017,128023,448027,576033,128035,2,52335693,136139489,8270,1,91,7,57440192,524030093,815841807,98293915,72376419,131558822,1812967,122880270,7,26432,64013,704023,192026,384033,64037,192039,2,7839453,33412711,8463,1,93,7,79997568,339265739,408733136,567339927,289001379,19877029,54752871,8336,1,91,6,326863831,356035675,464547490,2710435,8622439,37436648,8273,3,91,97,98,7,16417280,1487500431,515428048,178737173,217895639,80891352,19655142,122880145,7,26432,64013,704023,192026,384033,64037,192039,5,253046623,302296801,11881638,155810855,21427944,39936128,6,30336,32017,40021,144027,120031,72039,7,35874816,346091030,19843160,46459034,152778079,90993190,45524776,36044865,7,13248,64016,51223,179227,140831,89633,51235,6,241506709,322642847,186669026,84139363,11209060,207291558,1056769094,6,1979456,832017,1472023,3264035,448037,1920039,5,63741585,54613147,110283679,171793570,40782759,40961089,5,59712,64021,64026,64027,64031,4,31908253,4220196,29144615,204569640,1056770194,7,293184,2560013,64016,1152029,1920035,384036,192037,3,88746445,514990429,417454945,1056768147,7,293184,2560013,64016,1152029,1920035,384036,192037,1,248981735,997786703,7,245952,332816,2598421,2150435,153636,537637,230439,7,11474112,42973072,29556888,228483098,555735067,318278050,30009511,997785684,7,245952,332816,2598421,2150435,153636,537637,230439,1,202738275,319488518,6,204096,704013,448017,1152027,960033,576039,4,248242767,315313041,805833691,28207464,217088070,7,169408,352013,224017,768023,416027,768035,128039,1,44919271,20481093,5,27712,64017,32026,32027,32033,4,135473439,91824227,128664741,199125352,188418181,6,272192,384013,128026,256027,512033,64039,2,415932063,129152485,9229,1,98,5,200399771,7596317,38071458,66990755,6183783,8277,1,98,2,241455586,103530536,1662977106,6,496448,3776017,3584035,256036,896037,384039,5,817134235,419794271,414516129,401376866,183938659,0,0,14,7731140447,1591711590,13607331688,313321445,31047026854,14876919976,3244816613,11628775654,3370686695,2881054952,2844838311,720861671,7505492456,5140347432,2,267328066,15719297,12,2371855459,818992869,36869207903,4305098597,8950519654,6554654567,1709578215,6949935266,370108643,698222824,950999399,1839249960,3,920912707,170718016,70096257,9,29238232930,36722771935,22125348834,2421229734,2147367140,2281437413,22183065830,5242763496,4083599848,2,152076418,40570755,13,6414926696,16188524008,4569990884,418596581,679212903,3682502504,708913123,165349479,184924264,14518155427,910268645,100903271,15499061800,3,84949122,41995651,6238529,11,2555937896,28943161053,2297358055,6215128808,7039498079,5299951587,5309216931,6595799207,1250961637,305944807,1265318245,3,26201282,219193859,60787136,7,6286673757,914171751,9562720104,7372142559,9370822822,2123241703,9916738088,2,219103939,285727553,10,8357553895,21812381535,4146431844,13222840165,48751114086,3458303848,537163747,923420775,834263397,4553271719,3,272964930,349604864,33962497,12,1263215975,3182687971,4688955108,215643877,13976274781,2467727207,2768328808,12341627043,2164566245,3298957670,215046631,478009896,3,46549635,4631744,81049473,10,31706031842,1173751527,2732488424,14011664229,29851178854,7133034599,1841207525,3275802982,3601025447,304470504,3,39253443,193436096,257579457,13,2288931688,584439272,4771088101,7751669602,97769317,4548456,5617117288,1967126755,2406164711,1158445413,8894187942,1868302823,1419344424,2,67231234,114629633,9,2971359075,5963138919,156264296,587560935,2216036451,1971542119,2358503586,384759973,132856167,3,37407042,561578499,274416640,12,5128398564,1692686053,485324519,6943995748,5052557157,481240935,2865579880,3658311783,2910259429,142817511,1748093350,9012410920,3,610125763,308874176,103298881,15,5128480484,9571714790,9912575837,5577291623,4278581096,2137933791,16664209382,4747774055,11726448744,1008441571,36637029,3248425320,1364052455,1255098856,486234664,1,70359296,18,4187952487,1703621992,25738253794,4438939359,4961699560,10277353314,7611369315,2402236260,335570789,736216936,4810291298,10864048290,17893120168,2601060579,1214576871,1905252584,58771751,1150196135,1,56235904,13,5168923490,1473360867,834868323,11725432296,8006330083,23492324,6429361895,20236375910,1769609063,4074891112,802859239,1514514919,9196808744,3,95250434,82612160,37905921]
private theorem ok_13 : checkLeafNats true 21578 G_38 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,0,10,75867806423512556553251,75189817945656560082158,34693579398031612102132,1788928103431538592961,110880808707965201312864,1841414389609427590215,108418971866188478465066,69761258189409612895287,1813425894727730822338,1820892942077119558749,24,384025,3,3904,128009,64013,384042,3,3904,128009,64017,3840069,7,5184,416016,224021,672022,672024,96029,576035,384076,3,3904,128009,64021,3328003,7,154688,192020,1152022,64029,512033,576034,512035,134,2,71,95,198,1,95,7680035,7,13248,320017,896020,1344022,1344024,192034,1152035,9792050,7,290112,480007,1024017,1120020,2304027,480035,768036,4352098,7,309824,160012,288017,288023,1216034,672035,96036,1344005,7,4032,624007,160016,64021,240022,240024,192035,2448017,7,231744,168007,376013,16020,72027,168035,24036,2448068,7,229248,168007,32012,392021,72027,168035,24036,9792084,7,369984,480007,608016,512021,2304027,480035,768036,672010,6,36928,80009,32020,192022,192034,48036,153609,6,9152,25609,12813,38422,38424,38429,384012,4,3904,192007,128009,64021,5760100,7,270528,192007,64012,448021,1344024,1536027,192035,9792034,7,914112,672007,64012,1696017,288027,672035,96036,5760036,7,270528,3072007,64012,448021,1344024,1536027,192035,147,1,97,1152049,7,40128,38407,179213,102420,268824,307227,38435,9792020,7,369984,5376007,608016,512021,2304027,480035,768036,217,1,93,24,1718779904,4631162890,164507665,149143574,3293921307,2742788131,1596739620,2391749085,953418211,2901152356,219779856,1670353698,2074870564,29019087771,1231385507,2411758947,120259940,3767805346,1979975076,2003088863,7139698401,15914817250,1496172708,480672036,4,43373952,3673345,70968386,309075459,51,278528256,7,309824,160012,288017,288023,1216034,672035,96036,7,222115136,415030407,117763024,346171800,620388251,491251359,86546465,278528257,7,329792,160013,32016,288023,1216029,672035,96036,7,272623104,31974412,388258710,844419035,107657697,80374307,5649188,24577026,3,3904,128009,64017,7,431750592,405615303,974680333,311474966,268521179,156400801,400697635,73728131,7,40128,38407,179213,102420,268824,307227,38435,7,231464832,177504263,149071692,207458705,465251163,407066209,12349027,8708,1,91,7,28164032,128180109,74758484,278485399,52179608,62170461,212535457,10245,1,93,5,1451977,20858509,1087988942,480745819,296092445,24578054,3,3904,128009,64013,7,438855040,286646919,34397708,560730385,318433051,147072353,55248740,24577031,3,3904,128009,64021,7,373189504,177169543,309573705,28997002,188318615,612886299,16686500,24576072,3,3904,128009,64021,7,12414976,772263881,253590602,118273554,37442008,916609179,212669026,626688067,7,290112,480007,1024017,1120020,2304027,480035,768036,7,153161600,124519053,135514459,113234145,588661538,202550371,120805092,24576265,3,3904,128009,64013,3,27006230,217884961,113202019,8192138,3,1856,64009,64023,6,139568007,135337421,182176406,313805275,359893731,5270244,24580363,3,3904,128009,64017,5,369160007,21394833,179027796,1568311707,501283812,24577100,3,3904,128009,64017,2,388854104,33639651,24576077,3,3904,128009,64017,3,321323089,130802015,782368738,49153094,5,70976,448009,64020,192024,192027,2,67274577,44882392,8270,1,91,7,66449856,35558535,145763529,345084173,121952977,193312536,113142171,8335,1,91,6,157642513,197149140,16084951,29447064,434738395,106950499,40960144,6,11072,64013,192023,128024,64029,64035,7,8757888,57074640,213163030,253917336,528475,232018271,102272419,40960270,6,11072,64013,192023,128024,64029,64035,1,82261091,40960517,6,11072,64013,192023,128024,64029,64035,5,77370700,110965649,51133855,243334883,35024612,626688065,7,369984,480007,608016,512021,2304027,480035,768036,7,48051456,122929802,74157392,667411926,843841819,345688607,35895075,626688514,7,290112,480007,1024017,1120020,2304027,480035,768036,3,101012429,91032989,36764579,156673089,7,229248,168007,32012,392021,72027,168035,24036,2,22494797,21214294,368640128,7,270528,192007,64012,448021,1344024,1536027,192035,7,79813696,122167756,3243089,485114518,341546267,70554401,134341411,156674176,7,229248,168007,32012,392021,72027,168035,24036,3,29652945,139339355,93108516,626692352,7,914112,672007,64012,1696017,288027,672035,96036,5,7945223,7205905,235822870,53548443,53713124,24576145,3,3904,128009,64013,3,184946701,241179662,714942429,156674179,7,231744,168007,376013,16020,72027,168035,24036,5,25415573,200583254,185679389,26636706,180567843,626689091,7,914112,672007,64012,1696017,288027,672035,96036,4,398788182,11777885,65656483,48963428,24580370,3,3904,128009,64013,6,228746311,210886093,217905234,171864788,838556952,1332985883,24578188,3,3904,128009,64013,1,42329563,73728518,7,40128,38407,179213,102420,268824,307227,38435,4,251419153,210815963,122696995,15499684,8192069,3,1856,64009,64023,6,149723921,65941848,151983451,21158754,279024355,96036644,24578187,3,3904,128009,64021,5,56689152,107882512,954156827,283501151,54682148,156676353,7,231744,168007,376013,16020,72027,168035,24036,4,134910279,220582166,50965400,21718563,8339,1,93,4,6425289,73918613,619550363,332024925,417792080,7,72384,512017,128020,1728023,768034,768035,576036,7,90680128,185282768,19400216,127835675,172611231,17494561,185033251,24578068,3,3904,128009,64021,5,287287488,1057424202,143325078,178807579,60007588,417792522,7,72384,512017,128020,1728023,768034,768035,576036,4,68443157,224904091,315030435,87221732,417792271,7,72384,512017,128020,1728023,768034,768035,576036,1,61375331,8466,1,93,7,52395776,610041481,311340237,350609742,523361238,211891869,9285924,24577030,4,3904,128009,64013,192024,3,126761499,11870435,25766884,24576149,3,3904,128009,64021,4,277199753,10809741,588827790,323817954,9226,1,98,5,90854481,1282882520,119227483,327931170,507182308,8459,1,98,6,639326921,297277841,685167378,307161238,418514776,473744802,8278,1,98,4,319126037,117909858,71671651,134362980,10263,2,71,95,2,73500561,10661348,368640532,7,270528,192007,64012,448021,1344024,1536027,192035,3,468202954,3454225,1865176,8192260,3,1856,64009,64023,2,15452387,4954916,172034178,6,233152,1472009,192013,128020,576027,192036,1,5028067,0,0,5,14824803,2001044898,10692736739,12871129251,2179422436,4,42332932,59838081,2095217730,889496387,6,5101643298,6369715748,2409916131,26470369123,3002333411,851785956,4,714524865,254367618,833255109,319743622,8,31587394968,11296691741,10355435042,5275948765,7756977891,10514999459,2785958115,4669958372,6,495321927,506642820,502607808,80947592,249474114,199387779,10,8125076125,1337156962,12444804507,10249049501,1244706212,210196004,2660501213,6422955747,201795428,1254889700,3,163453953,3323273858,180611846,11,2560012899,53537412258,15953642907,19454367138,5301126564,26154415645,5662336546,1255335460,14616950493,6298179427,5143677156,5,234857536,239252616,1945989634,787504261,134534534,3,3967919651,5718246948,2529110179,4,160444231,106053696,64228744,703494661,4,424395608,1805415779,7927113251,641709604,3,154088644,1188061123,351755846,8,4419069277,952886627,6950888855,5060695458,1551504931,1550059044,12957996770,696494244,3,143934279,215523785,1840777602,7,143471971,17584666013,10980169123,2366236187,1354245668,3317328036,469788900,6,57748103,194633668,72460233,504853634,416362117,90393478,9,178226018,3541628310,4116624804,4466066915,6933984797,1149347364,6082176739,1679653027,4498696419,5,204216772,125322120,7341441,991744514,7586115,5,24442409635,4740105571,3549885851,1781536164,1460618788,6,158110983,181895364,39762816,96012681,1582790466,19377989,8,4662322531,642561435,305571236,965965348,10541029085,123893475,5150922596,1048410340,2,373372674,374289926,9,2511450973,4906472605,3015767451,8049882531,2485335460,13680645661,292120285,19506386781,1825884388,6,149610375,81162884,148602752,1029340994,19909125,150925062,9,4726317667,18842690722,4885669275,1078097316,2740905505,2344351267,1809561124,829437667,3748698276,6,200128775,116684804,113050560,68919881,5651010,198655750,11,2952507874,1497424728,2752045922,16074896795,11045463459,7642076580,8470652445,959280676,24097031901,1165580131,32733412,5,65114436,135185032,102433025,597835586,327034755]
private theorem ok_14 : checkLeafNats true 21578 G_39 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,0,6,1834923806444461329437,12922752772402082530721,127344944618372385295445,39877788224684622689532,39799782404810671457285,115167162042842570261549,24,384025,3,3904,128009,64013,384042,3,3904,128009,64017,2611269,7,21696,166416,224021,403222,38429,364835,134436,384076,3,3904,128009,64021,3328003,7,154688,192020,1152022,64029,512033,576034,512035,768006,7,7872,32012,32017,288022,96031,96035,96037,198,1,95,6528035,7,38208,608017,560020,1008022,96034,912035,336036,13824050,7,399168,1600017,448020,2112023,2112033,576035,1344037,416098,6,28736,32017,48023,48031,112034,48035,2784005,6,66752,224016,1056022,400035,352036,368037,11136017,7,1070528,1728013,128020,192022,832035,64036,320037,3456084,7,97728,352016,112021,528023,528031,144035,336037,1152010,7,52928,320009,256022,64031,256033,384034,64037,336009,7,22656,72009,8013,8020,72022,72029,24036,998412,7,26048,313609,12816,83221,230422,76836,134437,11136034,6,1064768,1984017,192022,832035,64036,320037,11136068,7,1070528,128012,1728021,192022,832035,64036,320037,5568036,7,380352,352012,112021,528022,432035,1104036,1344037,147,1,97,11136049,7,473664,1024013,832020,1536023,768035,1344036,1152037,1113620,6,62656,83216,153622,108835,51236,256037,217,1,93,2816081,7,213056,32013,96023,1024029,96033,480035,96037,24,458215424,4109910033,3138842646,1991413789,4427288609,812015652,2654490661,2453897813,5130760791,23547843231,26350436,1926579045,651584401,31084970911,852808727,45380644,5282071970,31617643999,1961027044,5317183332,5902604453,1563748580,906475749,26601764,4,100587584,41819969,56446594,101932483,49,26624256,6,28736,32017,48023,48031,112034,48035,7,213613696,231900748,75986256,226642902,393969761,79337700,197791909,180224257,7,213056,32013,96023,1024029,96033,480035,96037,7,1579264201,559673868,640922896,1670116696,617164571,2606708961,237119589,24577026,3,3904,128009,64017,7,418224832,741138125,35327502,3165590,346559779,111312100,212907301,712704131,7,473664,1024013,832020,1536023,768035,1344036,1152037,7,213643968,309867853,401426001,382566742,494963679,54305572,178560293,8708,1,91,7,17887040,321394829,193088977,499859991,87351331,109073444,146255461,10245,1,93,6,233448845,492336398,116205723,1205595421,157305892,246201317,24578054,3,3904,128009,64013,7,286171776,538924689,1066617304,294337819,667312799,604243425,455858853,24577031,3,3904,128009,64021,7,303059904,459236046,249619873,744934754,31727267,206070052,486818981,24576072,3,3904,128009,64021,6,313634057,319268117,8428315,99601442,124417892,353835365,884736067,7,399168,1600017,448020,2112023,2112033,576035,1344037,7,613543822,1694608658,246136727,303896920,736465503,164994978,39897701,24576265,3,3904,128009,64013,2,17840662,426790945,8192138,3,1856,64009,64023,5,135937869,371210958,37852193,410166627,87378533,24580363,3,3904,128009,64017,5,201414417,223671521,479937954,361319651,857524901,24576076,3,3904,128009,64017,3,39306079,731745762,16660515,63898694,6,98752,512009,64017,153623,115236,76837,3,256096923,321295650,24176548,8269,1,91,7,110331008,193882189,15245585,142785175,427280920,185990307,45992997,8334,1,91,6,216654866,31602519,4120925,89511330,406244,1630821,417792143,7,149568,320013,128020,2112023,576029,576035,384036,5,29276881,167910550,15390625,231829603,56186020,417792269,7,149568,320013,128020,2112023,576029,576035,384036,2,35615949,10829732,417792517,7,149568,320013,128020,2112023,576029,576035,384036,6,131308177,295736278,74701217,256106467,31215332,3309669,221184065,7,97728,352016,112021,528023,528031,144035,336037,7,294322318,79549398,612271384,375364255,481477153,87116772,388801957,884736514,7,399168,1600017,448020,2112023,2112033,576035,1344037,2,228817437,60918051,712705089,7,1070528,128012,1728021,192022,832035,64036,320037,3,22080150,30785316,51883493,712704128,7,554048,832012,512021,3072027,256035,832036,128037,7,47632320,119560202,125388113,406138198,198037848,225604515,253294309,712708352,6,1064768,1984017,192022,832035,64036,320037,3,166269078,14033635,25376741,712706179,7,1070528,1728013,128020,192022,832035,64036,320037,4,68130518,315818207,83578082,79472803,712705091,6,1064768,1984017,192022,832035,64036,320037,2,105232287,62621539,24580368,3,3904,128009,64013,6,181542477,310727636,39252183,113013155,451908900,469017253,24578193,3,3904,128009,64013,3,570061853,83303779,96432676,712704518,7,473664,1024013,832020,1536023,768035,1344036,1152037,3,313125777,110006755,167608677,8192069,3,1856,64009,64023,6,84032076,87529553,201476959,292847779,74086372,126736101,24578187,3,3904,128009,64021,6,84382144,85297865,80831818,56533329,11770326,71086053,712708353,7,1070528,1728013,128020,192022,832035,64036,320037,6,31793297,1497108,178318358,90376929,68468388,65797221,8338,1,93,5,36946062,108129883,497772637,29941092,171603493,19718223,7,11537,106967,37343,69665,64674,12067,14821,7,81667520,294408012,1017870990,106725142,142203480,498925603,209661989,24578067,3,3904,128009,64021,4,264656192,347864866,26866212,179565541,19718666,7,11537,106967,37343,69665,64674,12067,14821,6,54622295,430544349,53722529,31144546,316650915,133550309,19718414,7,11537,106967,37343,69665,64674,12067,14821,3,120039899,17599522,90836259,8464,1,93,7,70286912,617024009,69993996,302773840,9714518,20876900,62261989,319489030,7,112064,1888009,128013,288020,192023,768036,96037,2,221318683,193100642,24576148,3,3904,128009,64021,4,152176074,127752270,374512983,35915167,9226,1,98,5,622888010,73493324,161582801,562941218,109732069,8459,1,98,7,745248457,450829585,77330578,93211990,127437857,149551522,145788580,8277,1,98,5,12192923,236566367,443327714,36488931,145223717,49154070,7,7872,32012,32017,288022,96031,96035,96037,3,97857169,22857814,68508453,8192260,3,1856,64009,64023,4,167862422,25001249,21872739,6402277,24576279,3,3904,128009,64017,4,254615634,332906262,114203485,46991460,63901971,6,98752,512009,64017,153623,115236,76837,2,223526818,4061732,712704531,7,554048,832012,512021,3072027,256035,832036,128037,3,148000202,60349604,58800933,0,0,8,1144259940,7850309014,1834874274,6889809765,5690005605,11771254947,1936402724,2175949093,2,824065985,22167618,6,1033811364,13872301923,68171748,874420388,10755766499,7120656613,1,881621376,9,8564344162,10990269846,3880498596,914957795,9815131869,26549819107,1033156452,4976519331,1554966820,3,187978756,377904965,306273474,15,524890977,1402467478,1632564578,10159459,8973063575,19251484061,5625603492,5195765475,2477041508,5440870245,799426532,1031039076,24646838434,559757539,638810341,2,924413761,109731843,9,7207817827,22512473506,4267579235,4340160356,448431973,2966857700,387856484,1161324772,1850853605,3,212680773,873187520,805104833,3,5118576485,752355300,16794118307,5,18952325,259292288,402133761,26629762,194252291,8,6760293541,5120607581,762643812,8445175197,50963371871,460249060,4478298340,376809765,5,223663621,191899264,573217281,82444866,271229315,4,628729181,4385633698,9017886115,3109857445,2,225071936,285689091,10,12766131030,15826023837,4376303009,6209787299,2674103716,4924446557,2942797796,2520746084,349677797,406694181,3,472350912,49499266,148736963,6,2370392930,1563297124,7644755810,4339021795,1693964517,133302564,4,85438404,62868677,637063169,61347970,4,3997271908,1577621604,474249445,469309733,5,304250949,557877056,41115521,29812866,10018051,8,401229156,4972393891,698934692,10991486818,5288147106,86669539,2616805604,1379526949,4,284270469,288118272,68941057,10853571,12,233018198,2481881953,735056740,1461056419,1258210721,1961772453,1894340323,15431894877,7628412772,194513124,732047589,591870244,4,17865605,145402624,346310081,127877443,13,20198436,137409637,1527854429,4554995108,8310109605,697964259,8439076706,1049188324,7391008930,2249345189,3012491492,3499903205,1007835429,3,60944836,95182720,146596995,14,1214612562,3033728146,9384346785,1611105558,4548617565,25726285217,17664411042,2906273187,693757796,1285621857,2584569957,412702884,1001457893,838900005,3,623600321,18611970,51530947]
private theorem ok_15 : checkLeafNats true 21578 G_41 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,0,8,133306117050696573371443,105864566428480395785340,1809488130777272075274,16527434823041992606768,1778204628116100458034,39573001796719856885051,90675341398435138200641,80305161718629097931920,22,384025,3,3904,128009,64013,384042,3,3904,128009,64017,11136069,7,97088,768016,928021,1632022,1504035,544036,64037,384076,3,3904,128009,64021,9216003,7,506816,448017,1664022,320031,2624033,384035,640037,134,2,71,95,198,1,95,11136035,7,72128,1088017,928020,1632022,1504035,544036,64037,384050,5,3904,128009,64017,192027,192033,416098,6,28736,32017,48023,48031,112034,48035,9216005,7,86208,4416007,640016,736021,1440022,1248035,480036,640017,6,60608,32007,96013,32027,32033,32035,768084,6,10688,256009,64016,384027,192031,192033,153610,5,5696,102409,12817,38431,38433,9984009,7,691008,3648009,832013,64016,1152022,384036,576037,384012,4,3904,192007,128009,64021,3916900,7,191808,76807,294412,179221,1152027,76835,268836,2560034,7,238144,128007,448017,128027,64031,64033,128035,3916836,7,191808,2035207,294412,179221,1152027,76835,268836,147,1,97,19584049,7,819264,384007,1792013,2368020,5760027,384035,1344036,768020,7,10688,384007,256009,64016,384027,192031,192033,27,734146577,12136470,7478988833,1770057763,1076224037,8764772961,2654732900,1247658597,1579254565,23978833,4972905302,1029268321,1900520291,5076575126,1106388005,1830421586,5873726561,66401380,2607121700,8242861474,319837604,8482940385,2557196003,3742349029,1324255075,126138660,601360677,0,47,26624256,6,28736,32017,48023,48031,112034,48035,7,160119424,436150599,16544720,111273691,247077599,216686689,120408867,106496257,6,117824,64016,192023,448029,192033,192035,7,186539520,724528711,161759952,281848219,416248031,339480289,113017124,24577026,3,3904,128009,64017,7,346726400,15465031,495505677,118638289,64487963,28798111,13171171,1253376131,7,819264,384007,1792013,2368020,5760027,384035,1344036,7,226985920,170787212,180227345,174862038,368829793,54325539,104430309,8708,1,91,6,114614221,344605778,110844692,532121111,150337051,68883300,10245,1,93,6,209742029,198187664,266580315,279207709,24532449,25116963,24578054,3,3904,128009,64013,7,279374912,115034951,30657613,927820367,155879003,15533283,1921572,24577031,3,3904,128009,64021,7,301856896,13459977,144892045,60764817,215373847,115502363,98007780,24576072,3,3904,128009,64021,7,35970240,135735689,373777,104666519,268478683,28531103,35329313,24576067,5,3904,128009,64017,192027,192033,7,41773312,19283729,150138589,50041823,855571297,20343587,20031845,24576265,3,3904,128009,64013,2,23637709,344361569,8192138,3,1856,64009,64023,7,847104,205929741,3465684,147908887,218756635,10372129,207958883,24580363,3,3904,128009,64017,5,486607113,106793745,997973083,144706271,647483169,24576076,3,3904,128009,64017,3,72045137,21752475,348011810,34407494,6,51008,332809,38417,25620,153627,38436,3,81386769,337057499,11546020,8269,1,91,7,104632768,386392135,230266256,187123668,185258331,163969699,12817636,8334,1,91,4,1318025,271309649,272048475,33294754,285081743,7,104256,358413,12820,1651223,268835,192036,153637,5,140535751,356497,190078742,336189985,263171043,285081869,7,104256,358413,12820,1651223,268835,192036,153637,1,31925220,285082117,7,104256,358413,12820,1651223,268835,192036,153637,5,147905553,70505046,13666719,191031137,139434403,49152065,6,10688,256009,64016,384027,192031,192033,7,1200960,46454599,2845393,157430998,331875999,139133537,43272483,24576514,5,3904,128009,64017,192027,192033,3,56260759,177916317,581502817,40961089,6,60608,32007,96021,32027,32031,32035,5,25589191,34366683,148697889,9068323,36486308,250675328,7,191808,76807,294412,179221,1152027,76835,268836,7,50325568,37052621,117204560,291393558,105094243,3013988,45677541,40962176,6,60608,32007,96021,32027,32031,32035,5,122124625,35280283,137537055,57318690,30739171,163844352,7,238144,128007,448017,128027,64031,64033,128035,4,239159367,17319195,57400607,25756065,24576144,3,3904,128009,64013,6,304559885,15382670,153720987,216380637,196940387,31055653,40962179,6,60608,32007,96013,32027,32033,32035,3,102549279,26183777,39596643,712705027,7,72128,1088017,928020,1632022,1504035,544036,64037,4,58014038,125521245,122239969,8689061,24580369,3,3904,128009,64013,6,10557127,56326989,334539796,341256731,83462945,214433188,1253376518,7,819264,384007,1792013,2368020,5760027,384035,1344036,5,242193617,52422367,281836961,22661154,4208867,8192069,3,1856,64009,64023,7,64278336,10119751,8688080,223655896,117625307,194992479,61098851,24578187,3,3904,128009,64021,6,19181632,229988297,44296080,460937563,216461215,239089441,40964353,6,60608,32007,96013,32027,32033,32035,2,45941078,42647972,8338,1,93,5,114693198,109776597,16016854,9915359,13934949,8271,3,91,97,98,7,134799424,122782608,169010517,178346839,202452568,45690915,34980261,24578067,3,3904,128009,64021,4,219378752,242844620,200833885,8439839,8714,3,91,97,98,6,168214158,114036885,221054299,147903517,205950563,20774821,8462,3,91,97,98,4,142014427,5288927,116601122,64161699,8465,1,93,7,47541248,768737801,11569997,232654160,188425883,120999453,79951585,21505030,6,7232,136009,8013,24020,24027,48036,1,28057764,24576148,3,3904,128009,64021,4,617106889,34483920,102278423,153512859,9226,1,98,5,251302345,309731611,40094495,139097633,450294050,8459,1,98,6,645238985,564583569,55056406,272896671,41599265,119205090,8277,1,98,2,416611297,26439394,8192260,3,1856,64009,64023,4,48275149,5470685,41974371,7412069,17203475,6,20288,102409,12821,76823,57634,19236,3,134643018,584662,1498660,0,0,5,23827045,6299087781,5743277462,4550293221,5069973477,5,123697728,63784129,158923010,38731331,369811844,8,2331939681,478856035,5651523293,2428585695,10835634015,4234520738,214214949,658741605,3,123210048,598426883,279531077,11,2110181989,4311917221,1532552546,996705637,12501206422,11453466331,27338589917,3739662051,16127330146,7555356642,7419738275,4,272938502,131277827,552587527,139900228,14,1992991333,1319297698,17298379617,3027592101,439002469,12800439709,185128357,10152163039,6903371489,9265518309,2769037151,6903273572,5569022114,171313445,4,17177414,21366915,44365829,525376132,11,2606424741,240898853,3133395803,66356675745,264623461,8891745691,16331249058,1480185251,820434341,6369064673,412034789,5,2049600,9761665,510965058,187347715,219636613,1,632342373,5,229728384,99636358,316275907,337179205,41876292,10,3816665953,594641765,1727939621,2313733533,6166779611,28677576543,5768697956,2869192805,707778787,2654583013,6,428903616,314172417,213060162,43389635,260806981,22795652,5,878257501,832882021,9782924706,8357517029,2497923045,2,118439813,94103687,10,2247119333,4921725541,9581527894,1319142245,2290635937,9611396507,4503381405,647767781,1412229217,2506569829,2,265479555,22988421,6,2891580822,2356360923,6861027043,917325669,332515493,43587941,5,120686976,65667905,779277957,77393927,327891524,2,494770276,8443512994,5,143896769,57306182,333909571,163721221,636856516,5,663290469,8388862885,2268280549,2402027620,4893952162,6,39635265,88363526,61259778,338040579,115249927,108660740,7,2504639077,5399987365,34244323,2122499813,2315274340,2710743205,175732964,6,31257793,12885126,231410114,43649539,122830471,14880516,9,14226081,4994401762,249898715,6829180639,5909858141,321595237,1265276900,5921728610,20149840034,3,133978048,72607041,18684034,11,260481489,1869296099,1820856805,3173913684,64353366,90862692,43626923169,2402264479,7259227554,1561622245,3337963620,6,12285696,27910465,47510086,32498819,299701317,146873284]
private theorem ok_16 : checkLeafNats true 21578 G_42 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,0,2,117415003639227233229948,117246657837267781872721,23,768025,5,10688,256009,64020,192029,192034,384042,3,3904,128009,64017,197,5,93,94,95,97,98,48076,6,1024,16009,8029,16031,16033,8034,768003,7,22208,64020,128022,192029,256030,256031,64034,384006,5,3904,128009,64017,192031,192034,198,1,95,163,1,94,384050,5,3904,128009,64017,192032,192034,1280098,7,59712,64017,256029,384030,320031,384032,320033,192005,7,6976,32022,32029,64030,32031,64033,96034,1280017,6,122304,64020,320029,128030,128032,448034,384010,4,10688,256009,64020,192031,768009,7,50112,64020,256022,320029,128030,256033,64034,153612,6,5696,102409,12817,38431,38433,76834,51300,6,2752,12823,12830,12831,25633,12834,768034,6,69184,128017,64023,64030,64031,64034,768004,6,99904,128009,64017,192031,192033,384034,15362,4,1856,2569,2580,7711,384018,6,10688,256009,64020,192031,192032,192034,242,1,96,128084,5,1856,64009,64023,64031,64034,149,1,98,27,124116992,2730696722,1044008982,8480948253,2036351006,4717080609,8025296930,12513661513,19562275410,4715463265,12051374690,11980805073,285942868,2159297822,790631713,3145266583,103310813,10515494749,12188010334,2857019231,9986983777,8618534818,3626092511,14863783905,11201988641,7540361250,10066471010,1,28471552,50,81920256,7,59712,64017,256029,384030,320031,384032,320033,7,112218432,362703241,166471958,59289821,300237343,7360801,484079138,3277057,6,2752,12823,25629,12830,12831,12834,7,222477504,42262034,10522071,383638557,316535390,468277727,706744994,24577026,3,3904,128009,64017,7,255480768,164934420,771826845,273278110,465891807,345230688,965928354,32768131,7,21824,64020,128023,64029,128030,128033,192034,7,196796928,874794514,84514774,158536605,497522334,733592927,462745314,8708,3,96,97,98,7,78446720,239446217,230668753,173206932,568447895,33158751,533874402,10245,1,93,4,154889681,505116957,161143263,688144353,49154054,5,10688,256009,64020,192029,192034,7,274902656,256933961,618756433,304388831,670389344,322582241,1119367522,3073031,6,1024,16009,8029,16031,16033,8034,7,343769216,1303528521,331454481,62345298,232505943,1278844064,1243916066,3072072,6,1024,16009,8029,16031,16033,8034,5,1694729097,62998749,1407666336,534804257,1578174690,24576067,5,3904,128009,64017,192032,192034,7,76989568,148524105,189784722,14103,5984541,155409183,321754018,49152265,5,10688,256009,64020,192029,192034,5,53402582,1080075101,820496414,530472033,525293858,8192138,3,1856,64009,64023,3,13006110,25078497,349232930,8192260,3,1856,64009,64023,4,371512669,551701470,28923487,529664098,24580363,3,3904,128009,64017,7,21591168,1657762313,270756369,803155927,12333917,80389343,323982688,6144130,5,2368,80009,16017,48023,48034,2,43070431,8199970,984134,4,1856,2569,2580,7713,2,13829151,359598112,8268,3,96,97,98,7,22342720,101124233,281114706,460558231,12085021,400861473,463842274,8333,3,96,97,98,3,13956689,84412959,13006112,1966222,7,192,12823,10269,12830,2591,5153,7714,5,115842775,95083293,114728222,249668575,142928994,1966348,7,192,12823,10269,12830,2591,5153,7714,4,172465111,366411358,142193567,430499425,1966597,7,192,12823,10269,12830,2591,5153,7714,6,507202703,470494999,128220510,479129311,72493793,447740066,8192065,5,1856,64009,64023,64031,64034,7,61630400,101245449,60529105,228005650,119199965,31634974,249577439,9831489,7,15552,12823,25629,12830,64031,51233,38434,5,113527126,78286685,8122654,234907041,784406946,3276928,6,2752,12823,12830,12831,25633,12834,7,166909504,116396497,155225106,131984349,28679710,37494367,174974944,9832576,7,15552,12823,25629,12830,64031,51233,38434,1,37575261,49156352,6,69184,128017,64023,64030,64031,64034,3,5439186,125388630,60675746,49152143,5,10688,256009,64020,192029,192034,1,311609505,81922179,6,122304,64020,320029,128030,128032,448034,1,469840989,49156368,5,10688,256009,64020,192029,192034,5,539582740,185027735,105797534,185747169,1252378658,32768518,7,21824,64020,128023,64029,128030,128033,192034,6,361097359,173165137,106561951,121451552,754868001,344094114,8192069,3,1856,64009,64023,5,296616598,59176861,165248606,194391839,11936482,3074187,6,1024,16009,8029,16031,16033,8034,4,1078202397,209321247,134355233,1193077346,8192519,5,1856,64009,64023,64031,64034,1,82784669,81924353,6,122304,64020,320029,128030,128032,448034,4,43799249,321648850,82739926,658715425,6144070,5,2368,80009,16017,48023,48034,3,14103,172796829,373452129,10385,1,93,4,1103940381,241449822,330167265,1110066466,8714,1,96,7,115259648,432965719,847856285,80701022,426325663,213546145,431622242,8461,1,96,5,205671241,6721887,538434336,322739745,255170146,8270,1,96,7,44471488,287461783,92759453,182529694,234741855,47199905,18071074,9298,1,97,5,22638601,203456593,438578589,534629983,285286177,8331,1,97,7,28659968,317133449,37919121,4663831,713316639,929066465,420628066,9220,1,97,5,74630225,103697750,218006237,140671455,277849825,8275,1,97,1,377159689,12288532,7,6976,32022,32029,64030,32031,64033,96034,1,204858209,8464,1,93,7,54168960,1648018057,722532503,7756829,690711583,295510945,264638178,8725,1,94,1,41738141,40960150,6,59712,64017,256029,64030,64032,320033,1,27031,81920534,7,59712,64017,256029,384030,320031,384032,320033,3,314244895,315278177,18933346,24580118,3,3904,128009,64017,7,197304640,94981583,209357908,524855575,286588894,956031583,163940386,24578070,5,3904,128009,64017,192029,192031,4,22523017,11139601,232375967,283668513,0,0,12,41329791581,4014433693,1380697949,25815869279,57984923489,25852188514,12378658783,36675962849,49436899298,42005264481,56146024546,296638626,0,12,6511317590,21655975009,25778197654,3756774806,15630833053,55216977313,24098711389,44241500001,17581270882,3935328161,32576690273,35671001250,0,9,26468877718,4124853661,27778312029,10021238623,8040630239,9651353568,6087071713,19665746018,45672577186,2,358563521,71266432,14,54618681949,10243068513,11321680482,9903850913,7703446946,38171719519,63903270753,19126687586,14868338655,44456433633,37165901794,23638055009,55987890274,11284211874,1,60059072,14,10007126,8001516129,8455005661,31022778205,8280856414,16663648095,14742550369,81176639330,7870044066,2872920033,2270742498,4728865,13648103521,64700414114,1,41681280,8,57498953565,107978352482,6581909408,14111094751,950990817,530286625,16370452577,9715382370,0,15,12386764182,371230114,2807993821,6474573661,55927187295,10650716001,50921985890,24007374752,33811445666,9290373087,7861061601,12052207586,25118218337,24038799458,43410970786,2,160664385,93831488,7,113791581,13633725597,23263917921,13111748514,43713337313,37802661858,15955908705,0,11,22095987293,51085750881,13885965730,2347628381,22975952735,86047639394,17073280927,12256765858,31835756513,47511271522,37724080290,0,13,1272722525,23188718998,50107381599,33222428512,31943825249,2205849442,2735531936,19765630882,16483706847,28766664674,31283583009,48711845985,53711325282,2,187472257,153690176,8,19716444769,2777028066,10821027680,3237193570,2426226655,31586199521,16556963937,18194757794,2,7233,41676800,11,749864349,34550937437,9319315295,62769162082,18614851487,23024752546,31280834527,29388896225,18818799586,25117939745,28813514914,1,8192,18,1778091421,12354401697,8472401374,6137311,31405746013,16007722846,19701188447,53699635041,75982305122,3183622046,6053558175,17560754082,16242329567,39365711841,49490794466,22597294177,70964525154,82872477858,1,47869504,12,17549853853,365151714,8702654301,23941039969,29711488866,5093656543,34953877473,11487795170,6318544929,15949510753,22909249634,41335752866,1,18330304,11,3943895649,665011613,16149079455,27659523935,52814059361,10532603871,14601426914,26535254049,54111676513,81591236706,663283874,0]
private theorem ok_17 : checkLeafNats true 21578 G_43 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,0,9,123253254026109232669726,118976311555502640430201,42622057347239964671066,1825009291526821022760,149414933522390641662989,1819133796041124826369,31007277798306413083897,126070467287692263120003,71102975466191964857344,23,384025,3,3904,128009,64013,384042,3,3904,128009,64017,197,1,90,768076,5,10688,256009,64016,192031,192033,576003,7,15936,32013,32020,96022,96029,192030,192031,134,2,71,95,198,1,95,163,1,94,178,2,71,96,640098,5,27712,64017,192026,192032,128034,133,2,71,90,320017,5,27712,64013,32027,32030,32031,66132,7,11719,14217,3213,7824,21339,21343,11744,384010,4,10688,256009,64020,192031,153609,5,5696,102409,12813,38426,38430,768012,6,10688,384007,256009,64016,192031,192033,1920034,6,169152,256017,64020,192027,192030,192031,1280068,6,122304,64016,128026,128027,320031,192033,64004,3,6976,32022,32027,15362,4,1856,2569,2580,7711,384018,6,3904,192007,128009,64013,192031,192032,242,1,96,66068,7,44743,14217,3213,7824,21339,21343,11744,22,299225088,3504046093,2176450582,245764122,2064908317,5607292958,5042012192,478516054,3731084126,6954775394,960668754,455615906,3622663837,7339132575,6994007712,5628016349,5691840224,112383713,2128947039,1250228126,2280191968,17736443873,6,49836928,31807937,185956098,145712707,4648004,11752197,49,40960256,5,27712,64017,192026,192032,128034,7,96096448,193080903,386995853,190692753,390462746,221235035,515809823,40960257,5,27712,64013,192026,128029,192032,7,99026112,508274823,120844813,2108713103,677477136,225090906,15715231,24577026,3,3904,128009,64017,7,213441856,622031565,567940943,73466006,235066330,263304987,600885663,122880131,6,63168,320013,128020,576027,576030,384033,7,173103296,562440013,168707153,214838813,682594334,957684895,97733024,8708,1,91,7,588507143,451106123,15387412,580970007,55353371,378158366,22262560,10245,1,93,5,59832596,202891222,350618141,91117150,238827874,24578054,3,3904,128009,64013,7,129351680,652569549,849216593,477724566,139972442,1142388187,1252046239,49153031,5,10688,256009,64016,192031,192033,7,244250368,655316231,447526669,179632340,645512474,98534559,707022752,49152072,5,10688,256009,64016,192031,192033,5,106425673,72911633,79188626,55672091,49203040,8259,2,71,96,7,88021248,117809351,82959945,222358477,79613777,52209439,132067744,24576265,3,3904,128009,64013,4,293501005,41178070,255921306,22818270,8192138,3,1856,64009,64023,2,232667275,289556894,8192260,3,1856,64009,64023,2,109815838,70809375,24580363,3,3904,128009,64017,7,53405120,465980551,426088073,236382541,168263121,123879963,890947936,24576076,3,3904,128009,64017,2,91041631,82456610,24576130,4,10688,256009,64020,192027,3,16412743,193159819,162982363,984134,4,1856,2569,2580,7713,3,38854609,235487515,55717472,8269,1,91,7,29978048,82372615,64576657,329186452,316594330,477009755,313690785,8334,1,91,4,42669201,19133979,165955872,8329122,6144143,7,64,8013,40023,16026,8029,24030,8033,6,12208918,105106138,86971547,156209630,434321375,157797217,6144269,7,64,8013,40023,16026,8029,24030,8033,3,27496155,176756574,147051169,6144517,7,64,8013,40023,16026,8029,24030,8033,5,116064982,218029275,176280222,34002335,238213601,4227137,7,11719,14217,3213,7824,21339,21343,11744,7,45392128,184997769,92401613,56057936,15967003,220091167,156690144,81921089,6,122304,64016,128026,128027,320031,192033,5,211264715,38506704,252669974,958554,28627873,40960128,5,27712,64017,192026,192027,128033,7,145885120,159802887,53258441,76215949,44269841,179857119,222112416,81922176,6,122304,64016,128026,128027,320031,192033,1,33435606,122884352,6,169152,256017,64020,192027,192030,192031,3,57066065,237733970,256846431,20482179,5,27712,64013,32027,32030,32031,2,34363294,128672802,122881091,6,169152,256017,64020,192027,192030,192031,3,107643798,88314269,20691550,24580368,3,3904,128009,64013,6,55767687,439169419,106702797,310717460,530456158,684954273,24578193,3,3904,128009,64013,2,157982861,301805409,122880518,6,63168,320013,128020,576027,576030,384033,5,705077835,912059087,4219547,238998815,418516576,8192069,3,1856,64009,64023,3,38544523,227706070,23544094,49154187,5,10688,256009,64016,192031,192033,6,270144647,992799113,419827725,761929563,775286943,712805728,20484353,5,27712,64013,32027,32030,32031,5,118531975,65339723,34151451,105546782,168736545,24576070,4,10688,256009,64020,192027,5,288396169,167800018,38866656,475497825,27284642,10386,1,93,5,267576269,134273808,91486747,24015261,147429983,8714,1,96,7,19441728,485102347,390153742,356281626,46764315,260934623,512478432,8462,1,96,3,35218203,93348125,72290720,8271,1,96,7,47257600,389563081,24091405,17198160,495201498,231659419,351657824,9299,1,97,2,332097631,384392289,8331,1,97,7,22210304,94773703,905812489,65621328,76700698,667447327,303253345,9220,1,97,5,21174921,74279502,148883229,205557727,312748897,8276,1,97,4,43659095,26491418,120051739,136663006,8725,2,71,90,1,147210721,8464,1,93,7,46711104,624085769,363096400,617625495,3190043,311448543,39758881,8459,1,98,7,15290496,806965193,352538961,3554199,258473563,547349727,392203169,9226,1,98,3,111276433,18382239,207883298,8278,1,98,5,26447559,84514001,40485654,81921183,139998881,0,0,7,18753426845,616433058,1347864415,13322081,29422507999,12653889505,21882816609,2,208407364,318574981,5,11186390433,10704467809,12744161249,7561762786,23534299234,3,494167234,375433539,456140677,9,22858425750,8932660642,35632825823,4546647901,11311724383,58656609,29896435554,34056308641,24891316194,3,269322306,514581380,273467589,8,54908002,2114606493,3387090783,9987102561,13866985439,36052416481,1309669473,12663842914,3,138927683,270512261,76635846,10,3020522786,678978967,3589191069,2009482655,3706893983,28082939745,9306064802,4962920415,8003110881,10352756834,3,240066946,155206147,591673797,2,1028986589,97345669089,4,1291123138,250211139,441580805,20642822,7,19910342369,23268284255,17016039265,10082260834,1628485599,41180678113,8023566433,7,109766407,40576704,68096769,235853128,176760963,223151300,323657478,6,2068497819,7244760797,15229118177,14024120161,2913257441,433051681,3,40081664,97180546,246904643,12,4641628769,12577440354,14434952097,13006050714,6955677085,2676999583,712263390,3074299617,4963493791,54347225057,13644326882,9632774178,2,82087490,113672582,9,4377457505,5130453921,266142685,3333186653,3036259614,3350910685,25972373217,4563199839,16726431584,6,2906503,87019201,170769480,246864516,161181893,401341574,6,859481186,5603526365,1467246305,12205246433,2170349601,13138589858,4,61834432,463382402,137859587,24850564,8,14841053921,2314344158,1595983585,26047510365,4392417119,8492148639,76904945633,13257476066,4,177045192,578165635,35565124,47375621,11,13399917270,3968512861,1085444958,1342047074,225055901,8803186075,8721118622,1305183967,19215415137,6738216865,9652393951,4,172974727,24406720,180035656,157858243,15,6212813537,1102521185,11364091042,2218935775,1507104411,2362082975,8019744478,7994136287,13692847841,1055147869,1296865121,28707530594,10453895071,22664370145,2172323874,4,3651976,212766018,313964867,63914053,12,3020743137,1615892962,9694687841,29403538590,2468570402,4583331227,30403106207,5319571103,2772907741,42529941217,12736345951,37266782177,3,31658883,76731013,366139654]
private theorem ok_18 : checkLeafNats true 21578 G_44 L_18 = true := by decide +kernel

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
  have hG0 : G_7.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_0 ok_0)
    (fun _ hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, -1000, 0⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ G_11 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨935, 1000, -1000, -1000, -2000, -3000, -1000⟩ G_13 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-2590, 3000, 3000, 3000, 4000, 1000, 1000⟩ G_15 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_1 ok_1)
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_18 hG0 hG L_2 ok_2))
          (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_16 hG0 hG L_3 ok_3))
        (fun _ hG0 hG => split_step ⟨1095, 0, -1000, -1000, -3000, -1000, -1000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-125, 2000, -1000, 0, 1000, -2000, 0⟩ G_19 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨955, -1000, 1000, -2000, -1000, -2000, -2000⟩ G_21 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_4 ok_4)
              (fun _ hG0 hG => split_step ⟨-2050, 3000, 3000, 1000, 2000, 2000, 2000⟩ G_24 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => split_step ⟨1085, 1000, -2000, -2000, -1000, -1000, -2000⟩ G_25 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_27 hG0 hG L_5 ok_5)
                  (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_28 hG0 hG L_6 ok_6))
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_26 hG0 hG L_7 ok_7)))
            (fun _ hG0 hG => split_step ⟨2150, -1000, -1000, -4000, -2000, -3000, -3000⟩ G_22 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_29 hG0 hG L_8 ok_8)
              (fun _ hG0 hG => split_step ⟨-240, 0, 0, 1000, 0, 0, 0⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_9 ok_9)
                (fun _ hG0 hG => split_step ⟨155, 1000, -2000, 0, 0, -1000, 2000⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => split_step ⟨-1955, 3000, 3000, 1000, 0, 3000, 3000⟩ G_33 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_35 hG0 hG L_10 ok_10)
                    (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_36 hG0 hG L_11 ok_11))
                  (fun _ hG0 hG => split_step ⟨-2045, 3000, 3000, 1000, 2000, 2000, 2000⟩ G_34 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_12 ok_12)
                    (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_38 hG0 hG L_13 ok_13))))))
          (fun _ hG0 hG => split_step ⟨-100, 2000, -1000, 0, 0, -2000, 2000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_14 ok_14)
            (fun _ hG0 hG => split_step ⟨1115, 1000, -1000, -2000, -1000, -3000, -1000⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_15 ok_15)
              (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_16 ok_16)))))
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, -1000, 0⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_43 hG0 hG L_17 ok_17)
        (fun _ hG0 hG => checkLeafNats_sound true 21578 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_44 hG0 hG L_18 ok_18)))

end Helpers
end Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
