import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H3_Proof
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
  baseFacets ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, 0⟩, ⟨500, -1000, 0, 0, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, 0, -1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩, ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩, ⟨-500, 0, 0, 1000, 0, 1000, 1000⟩]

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
             0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * a 1 + 2 * a 2)
    (hExcl_int : let N : ℤ := Fintype.card V
                 let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
                 let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
                 ¬ (0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 - 2 * a 2))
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
      ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 0, 1000, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩ z0 z1 z2 z3 z4 z5) →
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
  have hExcl_z : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 0, 1000, 1000, 1000, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3, h4⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    rw [hhp_iff] at h4; dsimp only at h4
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4]⟩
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (11 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_3 : List V7 := G_1 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_4 : List V7 := G_1 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_5 : List V7 := G_4 ++ [⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_6 : List V7 := G_4 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_7 : List V7 := G_6 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩]
private def G_8 : List V7 := G_6 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩]
private def G_9 : List V7 := G_8 ++ [⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩]
private def G_10 : List V7 := G_8 ++ [negV7 ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩]
private def G_11 : List V7 := G_9 ++ [⟨1380, -1000, 0, -1000, -3000, -2000, -1000⟩]
private def G_12 : List V7 := G_9 ++ [negV7 ⟨1380, -1000, 0, -1000, -3000, -2000, -1000⟩]
private def G_13 : List V7 := G_11 ++ [⟨-1025, 3000, 1000, 0, 0, 0, 2000⟩]
private def G_14 : List V7 := G_11 ++ [negV7 ⟨-1025, 3000, 1000, 0, 0, 0, 2000⟩]
private def G_15 : List V7 := G_12 ++ [⟨-785, 1000, -2000, 1000, 0, 2000, -2000⟩]
private def G_16 : List V7 := G_12 ++ [negV7 ⟨-785, 1000, -2000, 1000, 0, 2000, -2000⟩]
private def G_17 : List V7 := G_15 ++ [⟨-2325, 3000, 3000, 3000, 0, 2000, 2000⟩]
private def G_18 : List V7 := G_15 ++ [negV7 ⟨-2325, 3000, 3000, 3000, 0, 2000, 2000⟩]
private def G_19 : List V7 := G_18 ++ [⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_20 : List V7 := G_18 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_21 : List V7 := G_20 ++ [⟨1195, 0, 0, -2000, -3000, -1000, -1000⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨1195, 0, 0, -2000, -3000, -1000, -1000⟩]

private def L_0 : List Nat := [1000000,1147761,762809,307622,0,21,128001,5,11968,64004,64019,64035,64037,128018,2,11968,64015,128036,2,11968,64019,128073,7,5696,64004,128019,64023,128035,64036,128037,128108,6,5696,128019,64023,64035,64036,64037,128090,7,5696,64015,64019,64023,64035,64036,64037,128011,5,3904,64015,128019,128035,64037,64003,3,2496,32008,32035,2604,7,192,1295,5139,1303,2595,1316,2597,64006,3,2496,32008,32036,128038,4,3904,64015,128019,64035,128004,5,11968,64004,64019,64036,64037,128009,4,11968,64019,64035,64037,128012,4,11968,64019,64036,64037,32122,7,832,32015,64019,32023,48035,16036,32037,128033,6,10688,64008,128019,64023,128035,64037,128014,6,3904,64015,128019,64035,64036,64037,48082,7,2432,16004,16015,16023,8035,16036,8037,128105,5,5696,128019,64023,128035,64037,206,1,100,203,1,99,20,26589679616,67905802255,127100723219,12591624215,73089966115,18197262372,120457023763,45334364439,94544478499,12225728804,49230061861,36016894487,20953195043,27505508900,13057356755,54920008663,115112207331,1154586083,3261072869,148252899,0,49,8193152,6,5696,128019,64023,64035,64036,64037,4,8087244499,495820055,47216740,724707109,8194304,7,5696,64015,64019,64023,64035,64036,64037,6,606469188,1882177807,284282135,886966691,217313316,387313957,8192065,6,5696,128019,64023,64035,64036,64037,5,825733568,6911946899,853402967,1224599843,810570597,8194305,7,5696,64004,128019,64023,128035,64036,128037,6,26492032,1341838159,2187923671,4902435235,1547781604,3687407461,8192066,7,5696,64015,64019,64023,64035,64036,64037,5,2227510784,1330656772,1601164495,2709525411,825714917,8193154,7,5696,64004,128019,64023,128035,64036,128037,6,1763859904,2742349956,5163639439,757635235,317868068,1118288997,8193155,2,11968,64019,3,1136788296,3288910611,488458021,8193156,5,11968,64004,64019,64035,64037,5,418717060,144682771,193129623,214354532,374382245,8194309,5,11968,64004,64019,64035,64037,5,840162884,729857672,74617635,573925348,17102181,8192261,6,10688,64008,128019,64023,128035,64037,3,78838340,164344520,71918163,8192069,2,11968,64019,5,661512512,608150664,1731100947,135287383,1335286883,8192068,2,11968,64015,6,892988608,612196872,712213519,562398307,59337380,307636325,164099,6,192,2575,3859,1303,2595,1317,3,115773192,585358799,176290916,8194307,2,11968,64015,4,294121736,1147774351,1213479315,275204517,1638662,2,2752,12823,4,411063172,230597071,92239267,431129765,1640710,5,2752,12804,12823,12836,12837,4,153078679,19208675,303668772,134841317,8199174,5,11968,64004,64019,64036,64037,4,302426820,191784723,24461271,107973348,8193030,7,5696,64004,128019,64023,64035,64036,64037,5,589295360,176136132,323545875,362898135,76136356,8193031,6,5696,128019,64023,64035,64036,64037,3,411864000,169139667,729252579,3072072,7,2432,16004,16015,16023,8035,16036,8037,4,354726212,52852567,162549859,429243685,8193160,7,5696,128004,128019,64023,128035,64036,128037,4,47424644,516067,250628004,391568613,4096073,7,5696,32015,96019,64023,64035,32036,64037,5,1038915919,87459287,171628259,367381220,657996005,8193034,7,5696,64004,128019,64023,128035,64036,128037,4,739002560,2383483539,192939223,730656037,8193027,4,3904,64015,128019,64035,4,1147581248,831309128,958871507,333206563,2048256,7,832,32015,64019,32023,48035,16036,32037,3,102798611,1051298211,110794020,2048075,7,832,32015,64019,32023,48035,16036,32037,4,460709071,330847447,266466851,118125349,8192268,5,5696,64015,64019,64023,64035,3,185760900,225381455,81047191,8192077,5,5696,64015,64019,64023,64035,6,71130816,1079088132,1121263887,526805795,257639780,825012965,8192270,5,11968,64004,64019,64035,64037,6,82747456,488071375,587991315,556386519,682329315,373733476,8192271,7,5696,64015,64019,64023,64035,64036,64037,5,886929924,2331619663,135120599,72887203,316325477,8199177,4,11968,64019,64035,64037,4,12603407,451574355,374427235,77147172,1638480,2,2752,12823,5,4083059731,1113425367,1984209827,718181092,1453384741,8199184,5,11968,64004,64019,64035,64037,6,545061135,2283008915,1065207831,1703890275,797603620,1194267685,8193040,6,5696,64004,128019,64023,128035,64037,3,299685267,465870307,11347173,4096263,7,5696,32015,96019,64023,64035,32036,64037,4,663012179,348042583,77989411,297198244,163921,7,192,1295,5139,1303,2595,1316,2597,7,857629632,269867012,376993992,398469971,81653335,306389731,348092901,4103180,3,2496,32008,32036,2,653069967,211636133,4097028,3,2496,32008,32035,6,1159651328,1993179204,821880584,799262611,297120420,799696421,8192078,5,11968,64004,64019,64036,64037,6,25688128,78980879,1190043731,15532759,185591203,34566884,164113,6,192,1295,5139,1303,3875,2597,4,311015432,76150163,254975395,240884389,8193165,6,5696,64004,128019,64023,128035,64037,4,543899908,275361871,1439140,208719909,8192274,2,11968,64015,5,213232463,41513879,351969955,33709860,216824997,8193043,6,10688,64008,128019,64023,128035,64037,5,158961231,1465817299,172141591,255653668,352739237,2048276,6,4416,16015,32019,16023,16035,16037,2,460981188,171002083,8193033,5,5696,128019,64023,128035,64037,6,90302400,474587844,1087427343,57007959,686290467,640897189,8192257,5,5696,128019,64023,128035,64037,2,2210004740,393053541,16386324,7,37696,64004,64015,64019,64023,64036,128037,2,850562019,684286309,8193044,2,11968,64019,5,1524647748,947673608,974021091,402720612,1796649317,8193163,5,5696,128019,64023,128035,64037,3,95439447,265998051,91670116,12,159639796482085,40397248934181,17021720232911,317424955773925,1419945423680723,77860844729573,413947081545175,37183469536739,134828534707684,164658557486565,41448150685988,45873890957605,0,15,45525934115,18299707428,40810881061,17423778063,19484983587,44265656612,8212689189,59253256739,1697935908,48366851023,41282757603,56938378213,417169618131,110995059927,102109770980,0,10,43079430179,30594629924,27669344805,256303559631,89573622743,148547851235,117742277604,8293127141,167400375507,2918745559,0,13,24484618255,34835521559,27383271460,20195561509,53148057864,8415351077,95856501263,23805284883,21675168997,1751578071,2603735267,12799154404,8524667172,0,11,25708408868,28380582167,919261477,86874767887,15144968739,20518478799,470926845139,60787111140,7036876247,5818688996,5753542885,0,12,56671248419,10307219492,8046563365,16525127951,8764002596,97469264847,88939258852,198374036691,20821177572,60838397157,7928993252,8039971045,0,14,26223366163,11023597603,12370423845,20359794952,12361277711,73200792079,134011707923,39454642725,16585851859,5055464407,42207413475,15791092964,9542510051,12001347876,0,6,9734291479,23892099108,70528135459,8230249443,648594903,1339352549,0,16,56276815887,16371929111,13179289635,22714957860,23258918949,67984101651,19719237911,14193778980,3625308687,208071979539,12842111951,12155261911,4317447141,26960467171,29212959973,14788691429,0,14,4071301135,5257850903,3805683747,16573620260,80891973903,79261135139,29665321252,5302399959,9515811812,21983945943,13136311523,15353779685,499460388,17102039333,0,13,32330489891,25085874440,43178213651,24676069668,699884047,168544293395,26212406227,34190451685,2805659095,23731541475,2306201060,17158158563,2698582373,0,14,2291470344,10198249491,4834324515,3017134116,688611365,33815556360,27344367909,22593655304,41000526351,22266356687,13038785491,2363732964,23345923299,4937418199,0,14,42007216163,24180760613,116218855688,4220166415,117567725859,25576948005,17663329239,3152040933,22866171095,20318401764,34219926757,4746741220,6906964195,3699067172,0,7,49461805331,77329355279,7707906579,21328475091,9706210277,27281134821,14325582117,0,14,24473493512,86252662799,35103064328,61979517199,65248588296,63737889295,311077376531,4355306447,11711681491,9733010404,32993395685,23122139364,4230691045,4102756645,0,16,18322219027,5257900303,7559893284,14403334437,30840799752,5483016723,10228233167,10884408279,1500001253,13908788435,8310723799,58327200995,3451471319,5552838883,9783527653,1485949220,0]
private theorem ok_0 : checkLeafNats false 21658 G_3 L_0 = true := by decide +kernel
private def L_1 : List Nat := [100000,22294,42341,28487,0,19,128001,2,11968,64011,128018,2,11968,64015,128036,2,11968,64019,201,4,68,98,99,102,236,3,98,101,102,64090,7,2432,16015,16023,8028,32035,8037,24038,139,3,96,99,102,64003,3,2496,32008,32035,48044,7,1984,32019,8028,8032,8034,16035,24038,64006,5,2496,32008,32035,32037,32038,166,3,96,101,102,256009,6,11968,64011,64032,64034,64035,128038,250,1,92,64033,3,2496,32008,32034,142,4,96,99,101,166,233,1,98,206,3,99,101,102,203,1,99,128004,4,11968,64011,64037,64038,25,3296964619,1754464279,1732116512,1271816227,1257840678,1175449888,1600463142,1385124363,4881666595,5768000038,6255354583,869307106,6780388067,7307191014,2635949007,1001870295,3370718179,3373917655,9636607459,665069030,1023997728,3246933798,976242720,509057058,1615312933,0,39,9344,3,98,101,102,7,86869003,86498451,89322263,105074786,95918115,49431525,63563558,4098304,7,2432,16015,16023,8028,32035,8037,24038,5,185103627,148016527,145228375,100726179,140042406,8257,3,98,101,102,6,13281216,99249419,30565263,59927699,22516389,69628326,10497,4,68,98,99,102,4,243819659,216810839,228253539,154546150,4096066,7,2432,16015,16023,8028,32035,8037,24038,7,30442240,95287051,102571475,29138263,30565536,31113890,66939747,9346,4,68,98,99,102,6,340446219,178265943,138463392,99569506,134130851,160185318,8193155,2,11968,64019,5,30586696,70396555,9471759,19039397,73537254,8193156,2,11968,64011,6,150604683,88785107,29141911,804258,7381605,21286054,8194309,2,11968,64011,6,151424203,29418191,48478743,16985632,39404323,2565542,4096261,3,2496,32008,32034,3,2957832,69134863,41956966,8192069,2,11968,64019,7,7033152,140962827,121387279,21784855,68362146,24910819,4477413,8192068,2,11968,64015,7,11678656,322436235,33656527,4216659,109129692,130408675,44597286,4096259,3,2496,32008,32028,6,1563904,80069771,1647447,224162,9521445,25804326,8194307,2,11968,64015,1,8448776,1638662,2,2752,12823,4,3542340,28557000,14082255,30681431,1640710,5,2752,12804,12823,12835,12838,4,8939151,8769623,34463779,59089958,8199174,4,11968,64011,64037,64038,3,5578948,64630152,23032715,9222,4,68,98,101,102,7,66624531,46255895,29362396,46668706,125593827,74850085,98502758,9223,3,98,101,102,7,4411200,222068619,196635535,172929747,34269463,89160546,602597,3072072,7,2432,16004,16015,16023,24035,8037,16038,7,51072,25966607,83862675,73316439,395356,14477797,16678502,9352,4,132,98,99,102,5,855620,35700747,98895503,50837847,40142502,3276873,5,2752,12823,12828,12834,12838,2,855648,33373411,9226,4,68,98,99,102,7,16292352,420953935,268947219,1844572,156623075,122866277,195815654,9219,3,96,101,102,6,4658560,79812427,79812431,223425427,156688535,19573280,8448,1,92,7,5157248,100629071,44299740,6604448,10002659,70595173,34584614,8459,2,68,92,6,7350208,14038020,78719627,12986255,25810259,37778787,8192268,2,11968,64011,5,85566475,244970579,104983319,173895715,70701478,4096269,7,2432,16015,16023,8028,32035,8037,24038,5,86407819,61001871,23190743,2080992,17477926,8199182,2,11968,64011,6,81689359,194554195,28223575,16254684,54754467,8000550,9230,2,68,98,7,196939851,53271571,69861847,45944290,291032035,70496293,228653030,4103179,5,2496,32008,32035,32037,32038,1,22758310,4097028,3,2496,32008,32035,7,388032,333015,17277276,51170,79544355,57990629,43128166,8192271,2,11968,64015,5,44544392,18362255,5198163,13182496,124670755,4097040,3,2496,32008,32034,5,106127503,156190291,92174359,4883621,54280358,9225,1,98,6,247070411,191666323,177598039,8426018,171395171,138299814,8449,1,98,4,103911439,112640979,6379868,56314595,16386321,5,37696,64011,64015,64023,64038,6,105960459,47757903,84436563,46574039,5373536,9122214,8193041,2,11968,64019,7,6648128,20539087,54940183,24511068,214204515,12324197,137457190,9362,1,98,1,3668515,5,33441379882214,44883898607078,81081198749923,143063562361062,43598995962278,0,6,5825438691,1891661271,9713726947,426223078,8623910,1394456614,0,10,1309516067,5738034127,5624337379,5528045015,9172747747,393242406,822851616,8176732195,3230021670,2044147878,0,12,6166045387,4379538147,7222121443,739435494,8280339683,1107817702,4560311767,2803127779,4482787110,1496299552,2334738470,558835941,0,12,242106403,251650086,4296675619,14470152931,14199456486,1953743846,938554592,2637886691,1455510999,1914467808,4741928419,1398769702,0,11,1131680719,234562534,1733858531,2501178598,3903575511,1012520416,5751518691,2192217574,5486839843,2095147046,371546470,0,24,63049760,13271078,1078960416,901861899,6633079499,2102260439,3478876896,804922086,1076327392,1372922850,4047160294,16883397843,3505448151,3983144156,2038519010,16094545123,6780663014,1985750487,4367455714,419464677,3309245926,905893660,2203564070,912939430,0,14,1409966624,19838542539,11320406743,330773216,12405486307,16301380326,1072534479,820143078,1090323683,3291002086,4103734743,4969285094,18869090467,2977294758,0,16,15069222,4005888715,7940297440,31326847715,2108334822,2160161743,368583639,13359916003,14402622688,14243128547,976995558,645641687,3872982496,20006364963,4538583078,2853337510,0,10,585768998,9509868235,2572772067,11139810255,1467352032,278476247,3150448096,130344992,1447524390,19793709219,0,21,1669201939,3381338147,1056100390,67440915,1912586767,1156301331,7919727315,110056156,2443035360,895365859,310690533,3348349911,318378981,8330716134,1208874195,2834330839,584598758,3849950684,7899748131,1737094950,2684131750,0,13,4514218504,4650410531,5381866187,3132781519,3187405795,126583782,1273840864,692966871,612963808,1290532643,1615812646,2094385381,1577953702,0,12,331903011,2721415910,4148302819,7294264294,6444639462,2591925719,2878055904,6258738659,5100877286,2749392931,128624867,3294705893,0,18,399400983,524910630,1125146912,2058813984,4380529355,4727669459,5095731936,641913570,2015695840,1578607587,3081258199,8653890787,2898015462,3176715740,1352955362,2402661861,3261601830,7732721891,0,10,257794336,2161824038,4405281288,46764768,19262485219,5317260006,3825742799,4051059936,8353301987,3440716005,0,17,1225064486,768094496,4291928587,434356768,3463598795,2222097120,2998977254,5292205007,3183068119,27075555,4094120934,513987808,106194150,2937447904,1669383974,582207651,1917319526,0]
private theorem ok_1 : checkLeafNats false 21658 G_5 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,0,178346,6771,9,89527381683889542528010,132965018097640480482636,95577481394166960811065,82371017761273772745732,8810733810737887526001,103950442596713472509174,86361098093070475142262,97493132532223230770231,149374439140947786929317,19,32001,5,2368,8008,8022,8034,8039,384018,3,32704,64008,64017,384036,3,32704,64008,64021,32073,5,256,8009,8022,8034,8039,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,71,99,64003,3,2496,32008,32035,384044,4,3904,192007,128009,64021,64006,3,2496,32008,32036,153638,6,832,25608,25612,12821,38422,38438,192004,5,15936,32012,32021,96022,96039,32009,6,256,16007,8009,8022,8034,8039,46476,7,34759,19401,3916,7765,11734,11556,23271,142,2,71,100,233,1,98,206,1,100,203,1,99,768114,5,31296,64012,64017,192023,192038,21,4971864524,1576899025,19129487843,749011430,10456719847,3295093271,9088021091,26362081895,2610934748,6724871191,55132865571,14599095383,64201749603,5127124311,2531927399,439743972,5458666982,1445349159,6114891943,877730022,1928223143,2,760448,183232897,40,24577152,3,3904,128009,64021,4,449776137,19337550,363945365,328712999,24578304,3,3904,128009,64017,4,369655431,526782673,1099881315,51558375,24576065,3,3904,128009,64021,5,112744967,272976841,210875530,244131541,583776871,2050305,5,256,8009,8022,8034,8039,3,555652551,469353609,153834535,24576066,3,3904,128009,64017,7,335867847,75352777,1296827088,1230406353,135423126,268933862,1076080935,2049154,5,256,8009,8022,8034,8039,5,575987463,444327817,232589666,365076003,1053770535,24577155,3,32704,64008,64021,4,131051535,837785811,161282340,197223783,2049156,5,2368,8008,8022,8034,8039,3,111790926,14299861,318689831,2050309,5,2368,8008,8022,8034,8039,3,90221839,8205139,300996711,4096261,3,2496,32008,32034,6,926800,234588947,16275669,33803490,229727011,52527847,24576069,3,32704,64008,64021,7,237688135,1181070608,1169183889,35677532,187478307,186892902,166201191,24576068,3,32704,64008,64017,7,153100032,5875207,44775880,61299281,56068054,249871398,14636007,4096259,3,2496,32008,32028,7,294804232,10040012,292361680,340016081,389513110,222291682,140526566,1638662,2,2752,12823,7,118511047,103256329,120553360,113384913,283976674,126570403,219053799,12295174,5,15936,32012,32021,96022,96039,4,31896083,9361942,85798947,431700647,73729030,6,73152,64012,256021,192036,192038,384039,7,355568775,104582729,100314188,482819472,530187345,309349270,338489319,24577031,3,3904,128009,64021,7,594496263,449948232,1001828112,1200712081,151403029,305267874,149410279,18432072,6,19008,32012,32017,48036,48038,96039,7,279991623,115494985,341172944,246427345,234964310,109629286,158956391,2663560,7,3264,3216,1622,3235,4836,6438,16039,2,241547875,25229223,8192073,4,1856,64007,64009,64023,4,53991175,2073807,3915473,95757399,2049034,5,256,8009,8022,8034,8039,7,222634624,281058823,518925960,448941324,42884945,127254948,139531943,9831427,6,832,25608,25612,12821,38422,38438,1,332653479,8448,1,92,6,198122247,466357065,337695760,277281617,173202581,247376471,8267,1,92,4,104646668,80437391,74192081,267185495,49152268,5,31296,64012,64017,192023,192038,7,446086481,1418242643,100340693,389880598,16561508,115021734,939032935,49152077,5,31296,64012,64017,192023,192038,3,326895063,257946979,255359655,1638478,2,2752,12823,7,57073856,71604743,337085832,137093260,59684181,171616022,35050151,2055182,5,2368,8008,8022,8034,8039,5,116286407,71997385,5195932,31320354,49067303,19661838,7,13376,12808,25616,38423,38434,76838,38439,5,153052679,265920330,98627029,4676388,215856231,8192263,4,1856,64007,64009,64023,5,122659528,807822607,743952723,47265622,500667111,4103180,3,2496,32008,32036,3,37837971,16361636,110722727,4097028,3,2496,32008,32035,5,364301895,31499292,29834658,176037475,154405607,24576271,3,32704,64008,64017,2,8442119,1382247,4097040,3,2496,32008,32034,2,22195861,76977060,9225,1,98,5,314111367,51703561,370449550,148012962,72840803,8449,1,98,5,201592775,561379017,100890658,357000547,463548519,985361,5,1856,7687,2569,2572,7719,3,169393607,19400278,139730471,24577041,3,32704,64008,64021,3,441028295,4145097,433683043,9355,1,98,1,155362663,2048274,6,256,16007,8009,8022,8034,8039,1,32135772,3,21336008962535,334555047015,7335171639079,0,10,63447908815,77760995811,44842750439,38126957155,5772784739,21414696420,4149135143,17548433635,21125777636,32937605351,4,6830402,150631683,82307844,251443457,5,10703106659,17380975715,32883975975,2354911459,28696193511,4,714544261,102748422,178002948,23892993,9,23929086415,21949198803,22881571286,11114426852,15731786215,2009817639,2018075751,2866841047,3092474343,2,202839558,204144324,6,2098684519,302421031,13833575,3896674087,4966447331,8334633191,4,17266626,100604806,30852100,164816001,17,48562090451,3106525655,4739813858,14243389923,15191572967,23734026855,14568764067,1073935139,11799196711,874869841,11185239132,752841827,5151192547,8965555687,587835172,864962727,18299845095,2,84370372,243973761,19,8732217808,5375427029,52929647075,5768630756,25261113871,17477521939,14714884630,16400769699,1378759446,10660336591,45077513255,2153858134,46820525159,10186499427,10220881255,10151486870,19864283364,40921516263,13614922215,2,77832832,34916996,15,465711564,1751798223,6454071763,14840222180,4623118823,6705828451,30324589159,32478057379,329778257,1603430183,23184918695,46035257571,6199392484,12867762407,4014344679,3,128480901,260868,178367873,16,15278674383,4824433110,15072895459,6909796836,11781935772,207049511,1065083996,6055613539,7115879,15465993427,13659051492,5111358951,14106576679,4223908067,20843469028,20782135527,2,67351623,108788996,15,20166328803,3970265572,1412330007,25131577955,14931128935,300561191,33768895447,629142631,5821846743,4568205091,11357624483,18595698855,32146188515,24580958439,16871074279,3,24177411,25273222,337567169,18,9600934350,1377472976,9056068054,47287706083,2285310436,33871077987,9921491559,7607362599,2082956387,59229284,626418899,6532887765,2652379303,370915555,1799973092,22775363815,5063809316,2709703079,2,45891079,76426886,14,19548570056,24920969683,8751849942,52505194979,4749194151,16780673999,5493605475,1083241575,4185871575,4266833380,4266239783,11571591335,9895803108,753736103,4,154903299,196061638,145303620,68945153,6,27233219043,14688391655,9591093031,12047960231,29248829667,28659271911,2,83649798,406624193,16,36032278991,12371956179,10745205206,6396101092,14448714214,14576628199,445149711,7752221475,7516734422,5151700067,4246746215,10152817875,5967361238,2545964391,4941469092,16052803815,4,13462728,124549056,42654468,39607425,9,2968445384,31840027091,21742952931,4331434535,930353943,3466708071,20657575123,11004847335,3852396711,2,10404485,113753030,13,20511977955,6093656550,6762303975,4855943719,4280537692,19962823651,355128359,9146733794,521561447,1117758946,12850406887,7917336348,10233592035,3,13556871,47527620,41801345]
private theorem ok_2 : checkLeafNats false 21658 G_7 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,14052,14738,0,6,92104370190412494842891,123835466823563521082644,68815612375389794518188,149353183606200272538716,86367439165107268729896,120298402539934727586960,22,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,1152073,5,22336,192013,256034,128035,128042,1152108,5,22336,192021,256034,128035,128042,3456090,6,78528,64017,256020,768028,384035,384042,139,2,71,99,768003,5,14144,128008,64020,192022,192038,13824044,7,418752,512016,1280021,384034,2880039,1344041,192042,153638,6,832,25608,25612,12821,38422,38438,153604,5,14912,12808,12821,38422,38440,3456009,6,93504,640013,64020,192035,576039,384041,250,1,92,64033,3,2496,32008,32034,448014,6,832,32012,160022,32035,64039,32042,233,1,98,206,3,99,103,104,96006,6,1664,8008,16012,48022,24038,24040,203,1,99,768080,7,88512,32013,56020,216023,24038,144040,48042,25712,2,2752,12823,768097,5,31296,64013,64016,192023,192038,19,5901521359,10291458531,12805448167,650015210,5528633895,6030562023,13497271271,7682773994,1236493539,4648482025,1626260714,425424215,1290179945,1820485091,2192287207,1566852585,4150986985,6273108456,625642154,1,85129728,41,73729152,5,22336,192021,256034,128035,128042,6,70537232,264703891,167346773,167052823,250448552,69034665,221186304,6,78528,64017,256020,768028,384035,384042,4,52400651,194757719,709706723,16567913,73728065,5,22336,192021,256034,128035,128042,5,67982480,899484563,165392168,175267881,127168170,73730305,5,22336,192013,256034,128035,128042,6,234071239,34736075,267264655,319400599,140851112,58533609,221184066,6,78528,64017,256020,768028,384035,384042,7,663127304,175729421,692188816,1207404753,173112599,11577510,216196136,73729154,5,22336,192013,256034,128035,128042,5,6772491,334790605,803273751,261245795,53807849,24577155,3,32704,64008,64021,4,53670479,267669843,147998679,3825194,24577156,3,32704,64008,64013,4,184105483,48833677,163887639,39098472,24578309,3,32704,64008,64013,5,332385739,8504912,330062931,105904471,311093160,4096261,3,2496,32008,32034,6,82752775,484591304,148917835,34866964,34040227,28183142,24576069,3,32704,64008,64021,7,193372360,64994829,618083152,617334289,241210135,140760294,98128169,24576068,3,32704,64008,64017,7,100057216,276199496,26127184,38123093,127142118,69392232,61200105,4096259,3,2496,32008,32028,7,1256936011,415882383,110293652,29033942,181866659,267169062,470781991,24578307,3,32704,64008,64017,5,45398535,320315343,913269651,402810536,15438570,1638662,2,2752,12823,7,407012615,310200332,502330957,71685136,25730326,8030050,797542,9837574,5,14912,12808,12821,38422,38440,2,94089256,6951658,49153030,7,44544,32016,104021,24023,216038,144040,48042,6,249745167,11626004,138460502,184586595,10557800,58997354,73729031,5,22336,192021,256034,128035,128042,7,131921160,106741324,1101271764,887182869,1151934502,395451304,442010665,32768072,7,30528,64017,16020,16023,144038,96040,32042,6,159944776,147083915,204292239,42639075,131549542,38839400,73729033,5,22336,192013,256034,128035,128042,7,2713779211,1293073676,193417293,16909268,336120086,346821416,164617897,9831427,6,832,25608,25612,12821,38422,38438,3,57992083,43094423,40608104,8448,1,92,7,393277005,557387281,873631957,404315095,424055398,244584297,103848170,8266,1,92,2,104238743,121238506,49152267,5,31296,64012,64017,192023,192038,7,576485388,520122256,381454996,70287639,452391976,5795945,101399210,24576268,3,32704,64008,64013,4,549152803,189507879,54475113,80994410,221184269,6,78528,64017,256020,768028,384035,384042,3,119532429,346487523,31640681,1638478,2,2752,12823,7,22126796,231557264,306858641,191332435,273936358,182784808,70061417,24583182,3,32704,64008,64013,6,115911431,169764879,415021971,65928727,207954727,111207082,49153038,5,31296,64013,64016,192023,192038,7,393159496,339920717,16203349,335885719,267690470,74586793,235256298,638976263,7,373952,64021,2688023,1600028,1728034,896041,512042,5,335352584,593773903,99961427,124823575,291011688,49153028,5,14144,128008,64020,192022,192038,4,272678475,124281812,169121943,26665001,24576271,3,32704,64008,64017,3,14405987,54635817,17116586,4097040,3,2496,32008,32034,4,12808659,33814549,263347111,80716458,9233,1,98,6,9605639,266200205,5851536,11467554,176937635,76269545,8449,1,98,6,6781709,553907534,227811031,622886051,94539689,119056106,30722322,7,56896,88008,16017,24020,72023,72040,48041,3,13126096,187622819,993897,24577042,3,32704,64008,64021,5,308691595,84351124,7861847,125050344,51847977,8275,1,103,2,201633891,65329706,28672084,6,832,32012,160022,32035,64039,32042,1,42702122,6145039,6,1664,8008,16012,48022,24038,24040,4,234713223,92920464,25359955,10615593,28673045,6,832,32012,160022,32035,64039,32042,1,76340457,0,0,6,16481543639,10867443171,4567340522,3114404071,8272734441,1120578218,4,24058241,206352384,17711042,429525699,10,473764951,22328681943,23148180963,574961127,13695935978,15310850275,8397666537,12824197354,626207210,1180932778,3,44819969,205906114,464466435,9,25160086999,35927328227,8797136359,34692155619,9444124905,3288955114,641776105,1393068650,89365162,4,38316993,250824192,181846786,24345411,8,10515748311,3695912419,1174124007,1883915754,564771049,824912106,2752342506,296213162,1,192609792,10,2045289578,240342371,7880902103,19500500451,3859564771,5398792426,2731088362,11774569,72084074,458267306,3,310962176,43521218,303065795,14,10862641615,28984377832,41255767,25491342291,13779534823,8356111338,2794263575,10730321367,10369246696,685229545,3837175274,10569742563,14689949930,757127658,4,26337601,158933444,94903941,45246658,16,27444376015,18684625363,16248320471,15560086483,6348104663,5322044391,5124674538,327828778,23651476963,3898381801,34463144163,2326206697,2729216234,5065620009,1825065578,318917290,2,41443713,237154309,16,3495256554,8529945559,3109151708,3831489507,287929321,9815245802,321385763,13590853079,15635035623,6607472106,3322328874,4510451939,4909672681,8104970474,2784213545,2530560618,4,42853313,47395008,33756677,84272259,10,18948963,1746318807,17358656995,9098970599,537060841,547112426,26345269475,2134444265,653863466,220388010,2,9849344,31503173,19,7911477719,17800966887,595731415,5281493987,7194239975,3582076010,7363769559,752633127,9274734039,14587209191,4215309802,11838482659,6991853801,997492970,4516194792,485427689,645450345,212269674,52927146,1,70806720,13,10921382351,13739574754,13373732323,10747299305,15023719914,35530561763,25484302569,18777565418,4053576168,2552355306,2558573161,1310607978,5334895274,1,127257216,5,1165256163,1259742698,7831161059,314198505,936331946,3,301408128,365815813,25395331,20,8975585743,12050452947,11509645800,44522136295,3773531091,17525474279,760939815,1154790698,11431568860,4866029027,9985189351,7233738217,8794531306,12582263011,18609469673,20995307754,5597424104,426826282,5032970858,2472020650,2,50439812,242883904,11,4450214888,823383018,2942821463,8282879447,13521749475,891413993,4517795306,19993467107,3992213737,3328739562,2622740970,2,37321282,1588099,14,633672810,5687342551,1557243356,10605905383,2206881257,4448851434,30134188259,13766330601,6839048426,10847881704,205715945,1349028330,1097513577,1672198826,2,99872768,13190402]
private theorem ok_3 : checkLeafNats false 21658 G_13 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,32949,9549,11,1831228367384960707624,98926880864249214715035,80738906904257034947661,1800674560238187625523,134096660072079307126114,99318159886306149717038,104704602724517770225023,28221127323994095142304,97800511433700074169377,120307754904798701907220,99132275862092569009394,19,2112001,7,190272,192007,224013,32020,96022,288040,192042,128018,2,11968,64015,128036,2,11968,64019,204873,7,3904,12813,12814,38434,64035,38440,12841,32108,3,64,16010,16014,2176090,7,35008,256010,192017,384028,640035,384040,128041,139,2,71,99,768003,7,27072,64012,64017,192022,192035,192040,192042,1728044,6,53184,32016,224021,96035,288039,192041,192038,7,2496,64012,16021,48022,48035,48040,48042,51204,4,5184,12819,12822,12840,716809,7,21952,102413,25622,76835,64039,89641,12842,250,1,92,1248033,6,97728,32016,32021,144023,48041,240042,142,4,71,99,103,104,233,1,98,206,3,99,103,104,2304006,7,57408,704012,32021,1056022,672035,1056040,480042,203,1,99,16,2627486161,14712889831,81654737,12777489379,2611373031,1153029607,135230953,31192872,13023660264,3249211625,6748571882,7745755624,4563589610,2912524841,1438308906,437975658,4,14096256,11312833,63513090,126846147,37,2049152,3,64,16010,16014,5,29597262,330062805,43755683,277187688,142592489,139266304,7,35008,256010,192017,384028,640035,384040,128041,5,110748753,191101076,874452963,148910952,174117929,2048065,3,64,16010,16014,4,337351893,317893539,314587944,169748137,13109505,7,3904,12813,12814,38434,64035,38440,12841,6,133122516,224362199,91563683,145250856,126391465,157781674,139264066,7,35008,256010,192017,384028,640035,384040,128041,7,147907584,154729612,682484815,68275351,192946019,654488808,383268138,13108354,7,3904,12813,12814,38434,64035,38440,12841,5,779622423,668676131,466783080,150100201,91773866,8193155,2,11968,64019,5,74709831,37873871,158353363,269554536,18280298,135169156,7,190272,192007,224013,32020,96022,288040,192042,5,65549076,41367447,93511907,139186024,87521386,135170309,7,190272,192007,224013,32020,96022,288040,192042,5,20562197,51931351,230546728,38950889,98916330,79872261,6,97728,32016,32021,144023,48041,240042,6,267101455,162650006,59792099,243954023,622885928,312498602,8192069,2,11968,64019,7,129529280,67337741,177104,289618519,54902888,92280937,140858986,8192068,2,11968,64015,7,119048896,235174479,100705109,14824214,93942376,87970345,82520554,53248259,6,47808,160012,96017,96023,32041,160042,7,73790208,45072717,149533201,350318294,82406499,191333544,330290282,8194307,2,11968,64015,5,175417159,31800975,437801363,213103591,513299048,1638662,2,2752,12823,7,20150272,107978061,376985807,243204624,197028182,16258088,109831849,3283974,4,5184,12819,12822,12840,2,64235496,11198058,98305030,7,99648,128012,320021,192023,576035,576040,192042,7,10541824,110228049,7490196,136922582,244638307,261879080,109599786,2049031,3,64,16010,16014,7,225454848,166241292,218365972,455413335,188352104,68099113,268377450,16384072,7,17088,32012,32017,32023,96035,96040,32042,7,30557696,11244557,2048849,72367766,227039523,308899752,243892266,13108233,7,3904,12813,12814,38434,64035,38440,12841,7,88395776,668720076,82039252,781352406,1155373864,268322473,737029482,12289027,7,2496,64012,16021,48022,48035,48040,48042,2,45957461,18982695,8448,1,92,7,46381376,559869196,65654357,108237847,810634530,461877288,18052201,8266,1,92,1,31436712,9216267,7,6336,32012,8017,48023,48035,24040,24042,7,50384960,214567820,634429583,268223696,237679575,346993256,15415722,135168268,7,190272,192007,224013,32020,96022,288040,192042,4,385222947,353862823,292422632,87681833,139264269,7,35008,256010,192017,384028,640035,384040,128041,4,57892815,46266723,47702505,31052970,1638478,2,2752,12823,7,55203840,80243655,102806220,228633359,80737168,175453079,53597096,135175182,7,190272,192007,224013,32020,96022,288040,192042,6,47984903,134948940,241775635,88598951,200041256,67971241,73729038,7,67776,64016,64021,384023,384035,192040,192042,7,29864832,15715661,52733012,106672599,260121571,227310760,113171242,245760263,7,115392,64021,640023,1088028,704034,512040,384041,6,61689543,959101007,338068883,30677911,511166440,189474986,49153028,7,27072,64012,64017,192022,192035,192040,192042,6,68026639,64354452,123465751,121958376,50313257,140968170,8192271,2,11968,64015,1,11953319,79873040,6,97728,32016,32021,144023,48041,240042,3,52342179,387707303,259507048,9233,1,98,7,1842944,214600973,91476432,198860386,129097767,17080744,83230441,8449,1,98,5,331495182,130916759,705850723,336388840,212402665,958466322,7,1827648,448012,1600017,768023,4992040,1920041,2112042,3,220733155,20988265,3950954,8193042,2,11968,64019,5,31090507,96609236,49189864,31928553,69126506,0,0,10,119456234,9356678122,4908144087,4952864227,21057234408,4118513897,12042332648,6075468329,415869482,2462153322,5,116664196,537757445,308474371,477973190,110684295,5,9374995927,34979911139,15231612392,9869969635,4053268713,4,166391237,693701121,155418691,297284359,7,9812002263,48223700451,6976300520,15089973475,4772337897,1585441321,4418370090,6,94463556,193707717,16673992,152249345,534164099,57496839,6,19139540456,3392267753,19078007016,1634420969,2436979176,483211882,6,68237765,78373448,145056257,88935554,186394243,278627782,10,2169746793,2465256919,37140305379,13981615592,6405232105,3850885352,2180372968,14831565289,8218712617,2867313194,4,112355077,190620488,185193472,31544518,13,11495080403,23913570792,1296564714,2644702185,4728108266,8462144938,640534755,10288187624,7317403881,596277736,626178538,4460866090,69311082,5,12009417,203206536,26918976,222623555,87368518,13,5504074199,2929557991,27412026343,3309565207,29725345251,6062527977,3157583338,53319276771,18898311400,10311870697,5824743914,6764653097,1356565034,2,142266058,1691906,12,735491159,13106885731,11259766231,3982411228,9362904547,11238626791,472574179,647280872,11608316137,2346744361,600545834,101210730,5,3872074,300981829,236137345,5667458,189744582,11,2133611991,16042931683,3791353320,32542050531,21383616744,3831990505,3501586922,4598082089,81140266,200600169,695233130,3,43187146,72984066,178343430,13,5290164707,1413522403,8257598696,457479528,2967987671,1971365352,868595177,1703266537,18286496232,7198075370,2637244968,239327785,1286371946,8,9017610,56224196,56057280,73497025,66914946,173434883,96427654,50196551,12,11757384170,9033844072,6936925655,28305049059,13002192360,8235099625,35720796387,25482221800,28247623913,2427763176,10810751529,1861474921,6,22474697,78829060,136207488,252384706,125843651,52237447,5,18221581795,738429155,1121503464,1672821289,767674986,5,136856778,221165889,500206018,162628227,60999878,14,2307551722,13719270378,27993986282,10437059944,12920600023,24668362211,6708581864,5520074217,13931006179,10646849769,20449606120,13144390122,2640890409,5734128170,5,65627145,5008840,150853250,59136707,111951942,11,1461503063,617583720,2743354839,20894299619,5950342632,20349798627,8495892712,11579730153,614902249,1048836713,311024298,4,55175876,165818757,14597058,7277255,12,1961411050,2787111785,2285557207,14692972003,7513933288,5411993065,1548699880,2987333865,8262289896,304863722,16329321,508639850,4,140237381,317610881,44107522,448090627]
private theorem ok_4 : checkLeafNats false 21658 G_14 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,44722,109071,4,132992210874928340829207,94778423775184010921112,149394635714278649994292,68535352279539902846098,18,128001,2,11968,64011,128018,2,11968,64015,128036,2,11968,64019,4736073,6,88512,832013,512022,128040,128041,640043,14208108,7,271296,128016,2240021,1536022,384040,384041,1920043,14208090,7,271296,2240017,128020,1536022,384040,384041,1920043,139,2,71,99,4704003,7,232896,1584007,368013,416020,432022,672041,144042,230444,5,4928,89607,38421,25622,25643,1152038,6,60096,384007,64017,128021,192039,192041,230409,5,4928,89607,38413,25622,25643,8064122,6,66624,1408007,768017,1408023,576042,896043,179233,6,11072,51207,89611,12816,51223,12842,142,4,71,99,103,104,206,3,99,103,104,480006,7,23616,64017,96019,32021,192022,48040,48041,203,1,99,233,1,98,22,668360711,599973929,3886256589,1786622417,27425931751,6095606249,3656438251,3917275879,2685068010,2085036905,8765797327,1543373780,14732559331,111797226,2263503977,302216426,118400362,2196727274,3399055529,3069131241,1325193770,186952298,0,36,909313152,7,271296,128016,2240021,1536022,384040,384041,1920043,4,88955219,327452821,228787799,128023080,909314304,7,271296,2240017,128020,1536022,384040,384041,1920043,5,339114127,2381585,475902563,362399912,9136809,909312065,7,271296,128016,2240021,1536022,384040,384041,1920043,6,236704519,125418192,28471830,365518759,695081960,130269163,303106305,6,88512,832013,512022,128040,128041,640043,5,473335239,242347341,346903895,281878248,47361451,909312066,7,271296,2240017,128020,1536022,384040,384041,1920043,7,154774400,241783175,73257293,209585873,134891031,38976234,36471467,303105154,6,88512,832013,512022,128040,128041,640043,4,92766925,551346327,14356712,129673387,8193155,2,11968,64019,5,67157959,568011667,7808551,290194984,12706538,8193156,2,11968,64011,5,83359047,233743371,21166543,5834580,60474135,8194309,2,11968,64011,5,102795143,65787595,4443024,56678696,61609705,11469061,6,11072,51207,89611,12816,51223,12842,7,31812480,41087751,729621643,500897935,436667219,132003222,77963431,8192069,2,11968,64019,7,74151424,454275591,404075787,65346701,2314705,475017047,136685736,8192068,2,11968,64015,7,109727360,723642439,471478987,26071121,228768279,99426024,121646761,131072259,6,146112,832007,576015,640023,64041,128042,7,330103309,489305935,536083860,575280917,246610198,54195369,54658602,8194307,2,11968,64015,6,683329223,112975059,18567719,618011560,73813481,101768810,1638662,2,2752,12823,7,353530119,542954125,226298129,233233685,130147670,4786025,9364202,3283974,4,5184,12819,12822,12840,1,3584746,181863430,7,238272,102416,371221,192023,307240,307241,115243,6,153289607,107409,135041511,425234472,36028586,1652587,909313031,7,271296,128016,2240021,1536022,384040,384041,1920043,7,716216839,136956561,1632239380,1438979221,181405143,466459810,16376234,181862472,7,238272,371217,102420,192023,307240,307241,115243,7,626284107,63902605,140823889,137708565,29926167,60348136,25737642,303105033,6,88512,832013,512022,128040,128041,640043,7,14401984,655164615,890720653,982396049,2642646931,146280982,174883880,73729027,6,60096,384007,64017,128021,192039,192041,1,12411335,516096256,6,66624,1408007,768017,1408023,576042,896043,7,308231943,425691085,821407761,918843477,377949463,133508584,186142571,36864266,6,40384,64015,32017,192023,32041,32042,7,149445447,367005005,488470993,520979989,317157847,277557800,122781353,8192267,2,11968,64011,6,15892753,558363683,380066215,380481320,180330,64183595,909312268,7,271296,2240017,128020,1536022,384040,384041,1920043,6,109554247,670777163,114262996,62428131,116705705,1887018,1638477,2,2752,12823,7,76435648,36790285,183834382,103934929,70744087,9113961,3284010,8199181,2,11968,64011,5,102999573,152017255,485060968,63831722,59962923,110593037,7,101184,192011,224013,128016,576023,96041,96042,7,631845191,90455755,58958868,9098709,211892119,64709352,107362921,4915463,4,3264,25607,25623,12843,6,1078173511,65616011,301592911,513182999,524104488,242733801,30727178,7,23616,64017,96019,32021,192022,48040,48041,1,22029608,301057028,7,232896,1584007,368013,416020,432022,672041,144042,5,26196679,441505291,184776151,37911785,9019946,11469838,6,11072,51207,89611,12816,51223,12842,6,240433991,57516949,117133655,420250151,385739048,52461995,9231,1,98,6,157865479,382281421,50439888,151585558,116769571,103930731,8449,1,98,4,47876365,202231779,141176040,152248939,8193040,2,11968,64019,6,93047943,252595019,13385037,140429332,99873943,272864099,30721041,7,23616,64017,96019,32021,192022,48040,48041,4,427039367,74240423,141511784,134221547,0,0,12,2587476456,8690742120,23252362191,3015820247,3923026921,621196585,5132531159,4791429352,3806587435,686152298,2965846699,3114494699,1,746167168,11,2340913642,1191011409,850510952,1186137195,2792433111,14457386472,5670671851,2039962155,532523627,2563766955,2071313131,4,152868161,55254466,426555712,327629059,9,1323311591,3495711208,187339242,5482431208,1839145705,2634081256,3253523752,416586411,4838304491,3,337302465,136505282,58822208,4,770594282,1577085482,3119647275,702212843,4,252199425,101276034,124473984,73890371,11,1105773035,752391018,4967183313,2989810769,229676503,148085224,414448107,1032440362,1937492523,507927145,5018802923,3,83591297,22764482,114143808,17,6829081047,31600304617,5085418199,933274647,2787365987,4362962024,3211891945,64947689,14274758888,1818847466,660654570,1347025449,3841452586,3480746601,735484522,2101877419,967555819,2,278699585,164896002,16,24632033743,68453446120,16171221482,4573852647,2398553066,2114819113,269001834,102446378,1818666409,96826856,8049391849,5690919147,7198779881,4028185128,2290559595,993278699,2,38936258,98152451,15,38161048040,8670245354,628839273,1080452138,1715262571,717964631,836138346,25489040872,5858932202,10104407531,1140439273,450550314,1421531755,1098091179,1350953707,4,127726657,236790850,150726400,161330563,13,24581968335,10727117288,6476821226,7247184744,545514347,23960400847,679806231,76649770,5755676119,1737939179,1287330344,1725958763,752904939,1,95347651,18,2430050773,19664462311,19286508008,4188738025,3495834647,1025447016,257860715,19612038355,6049436905,734819627,2612524375,1463858664,3551385065,10322327019,9166797352,1562270249,3589745194,86158059,4,42290177,120929794,5950400,60244035,7,2256421609,5487764968,2775057897,15461693992,5709257258,4827154987,6222985963,3,103252353,183198530,161906051,2,439996904,1123875433,2,65062208,253913027,19,5129175501,638132688,10880037334,10828149225,249749994,32577155816,20680319722,78664681,7602938858,890909777,4599043368,16897443303,21278688744,287389162,7708485099,2230618344,2150959657,510163562,3754511083,1,228350146,9,2137543145,1111224810,712995882,2179269739,5941290455,11838846440,3180811753,761932459,1011354347,1,203218498,15,4715360721,1604592103,3238867434,2783912427,540992233,1421259626,331764840,2861655383,300897643,6179780072,6364857835,803363368,1605483050,5322873387,1706732267,4,173701121,201219906,129995904,96116611]
private theorem ok_5 : checkLeafNats false 21658 G_17 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,69360,8275,0,19,512001,6,50752,32016,32034,96035,32043,128044,1305618,6,123072,44812,198417,19242,57643,134444,2611236,6,244416,51212,473621,38442,115243,268844,768073,5,10688,256009,64016,192035,192044,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,3,99,103,108,8704003,6,626752,64017,3008035,384042,1152043,1344044,384044,5,3904,128009,64021,192039,192044,592006,6,33792,80012,224022,56040,56041,16043,2979878,7,164544,279052,217621,299542,99881,184362,253483,32009,6,256,8009,8022,8034,8039,16044,106380,7,49353,10060,13909,41686,23079,11560,53228,250,1,92,128033,6,10304,12816,6421,6434,19242,76844,142,4,99,167,104,108,206,3,99,103,104,203,1,99,233,1,98,23,4638978083,1338888235,5097820780,5930267308,1106567979,99460139,1691350097,8516428899,873997418,7978603628,370128227,5264119203,1878713772,2676140203,3893258472,934033896,71776745,4980103659,3435444778,4686559852,1670593194,14899883,1818081964,0,38,24577152,3,3904,128009,64021,4,119138633,361552085,98427496,560837164,24578304,3,3904,128009,64017,3,305916881,955026851,219802344,24576065,3,3904,128009,64021,3,374935049,141291304,164368428,49154305,5,10688,256009,64016,192035,192044,2,287418697,764479212,24576066,3,3904,128009,64017,7,1086648272,1270317393,904424354,61550435,363174888,16547370,309042283,49153154,5,10688,256009,64016,192035,192044,4,616033225,40034711,221664355,653946156,167117955,6,244416,51212,473621,38442,115243,268844,5,292976917,87417047,33862506,51124843,515507884,32769156,6,50752,32016,32034,96035,32043,128044,4,65031505,143090979,461522600,334019052,32770309,6,50752,32016,32034,96035,32043,128044,3,36784872,16539881,161008812,8192261,6,10304,12816,6421,6434,19242,76844,7,78266448,225583249,319818710,112964777,27627178,64197803,285536428,167116869,6,244416,51212,473621,38442,115243,268844,7,136139648,19158096,148536534,269884258,40136809,8313578,345829932,83558468,6,123072,44812,198417,19242,57643,134444,7,562696464,623133201,34765653,40159399,64790570,100854443,258214828,81920259,5,95936,256012,64028,192042,768044,7,101100672,97116561,535190742,100270889,60545514,117043755,321684204,83560707,6,123072,44812,198417,19242,57643,134444,4,145813449,104202663,160399272,104403884,1638662,2,2752,12823,7,172393488,292557841,191729173,425570710,361274594,97358698,533436780,116743174,7,186432,16012,160021,432022,432040,48043,48044,5,34448657,127317347,18966503,121252008,239098540,12289030,7,15168,19209,6416,25621,19223,19240,19241,7,21888000,131702345,6897232,200588758,206117160,29105897,24335532,24577031,3,3904,128009,64021,7,315061196,1610400592,1492496529,24102556,176823463,89713130,321201004,7168072,6,9408,16017,16023,16035,16040,8041,7,229739273,350308432,262469585,278796054,81720488,67606889,43340652,24576073,5,3904,128009,64021,192028,192044,6,8152533,279294871,307876007,17236842,30132459,141567340,49153034,5,10688,256009,64016,192035,192044,7,1394457232,1765654993,436435861,174880039,85167018,205154539,250183916,190710787,7,164544,279052,217621,299542,99881,184362,253483,4,103974229,48588135,350996712,17747947,8448,1,92,7,282882313,653276492,318359952,183224401,689535266,252695336,145846828,794624267,6,874176,1152017,4288023,640041,704042,192043,7,428935824,438211729,21773525,494806167,322879592,57193769,76883243,794624076,6,874176,1152017,4288023,640041,704042,192043,4,30064913,78730088,119751146,514310956,32768269,6,50752,32016,32034,96035,32043,128044,2,49427043,44582439,24576270,3,3904,128009,64017,4,21244881,57961571,16360935,606558572,1638479,2,2752,12823,7,73540876,714139728,655200785,40183272,4511337,11305003,133646252,32775183,6,50752,32016,32034,96035,32043,128044,4,4312144,33547349,84670248,6508331,53249039,7,50752,32016,128023,320034,96041,32043,96044,6,64755351,22315623,24419432,45307946,3089899,119116588,24576263,5,3904,128009,64021,192028,192044,7,21452300,67710736,187580305,275470999,288178856,231774699,426162924,37895179,6,33792,80012,224022,56040,56041,16043,1,58694631,557057028,6,626752,64017,3008035,384042,1152043,1344044,7,391427536,332194769,359839778,64559011,237157415,178956010,1000991788,8193040,6,10304,12816,6421,6434,19242,76844,5,125127817,127674837,100907159,647812135,268768104,9225,1,98,4,534909326,50050018,312964899,750430956,8449,1,98,3,367085065,378608867,112584492,167117841,6,244416,51212,473621,38442,115243,268844,5,14999502,65093399,86324322,571000867,423958764,37889042,6,33792,80012,224022,56040,56041,16043,3,70468963,247932263,61507500,3,27708895276,58349645572332,107265202322220,0,15,20271526499,417068113,6979908707,1378063468,7523755479,29219920099,10143815911,7829457128,38536169708,2647464426,20386281964,1311062568,23133542956,3475049132,2442791659,0,14,2320397356,5879108689,2119009384,2122650988,16751396311,4067710440,13297641699,22952401448,16187628074,3734493804,5228952234,6970960556,1788504811,1125743340,0,11,606442540,4420689,10644608492,9609398444,985889000,3494926889,240130602,6351014508,1626884778,1227287212,4442303211,0,9,6732015080,1152349676,23028713699,39685953772,850590248,775133866,9458334380,913402603,25438628652,0,16,6389600855,6448042600,12611458092,4291929169,2854835299,904975467,3122341292,4931077603,23207762152,8772503786,3183114730,22187571692,2008148520,12213324332,3155573356,4941388524,0,20,882476067,3450307688,695223401,541578346,700998764,6639514979,1640465879,4078147050,16336590316,3890399018,6004963559,3644565736,3940063467,10752395755,2807224875,4460788332,1162586796,3773111019,1588554476,5793458988,0,18,2816864841,2651042391,50935022179,3431244392,31987094124,37714887587,10104202152,34760623020,1046967658,1410614743,5237893288,22401538275,7154006248,24377604584,798394859,3289709036,29569665580,1794587244,0,16,16819769955,5460251692,1966912611,7627908200,5017183573,351647082,3145303403,3631908204,10815808983,12277516520,19718097132,7275809322,43159464492,2231372396,214248106,2190732011,0,17,43429245539,4319540305,1263477864,957318250,2025137259,1042064874,40245035,11982399660,21299030243,12301420776,39040444652,10815810088,9800837674,50446141996,1973680748,1297054378,3995003564,0,18,4917842505,6245913187,9968079468,1111896974,5581869987,4251313196,5507827029,7896135015,5885842794,223298923,24968435052,8378176983,607431143,1830210088,1059293738,6597573163,3028814444,1817283307,0,14,8338182956,844297297,552961388,5049157079,11551876588,35296938536,35376400938,6315760171,11660888684,6229301930,2232720043,5825444524,6274517739,4015725292,0,8,17469180131,1051949288,8548522536,11105110570,5679565420,2578479786,6610586284,1276201707,0,16,6635885347,21775459,1465779307,1776301539,9583499052,3417708776,3697715434,4269537767,1101392363,3302287852,5851937322,2556303916,844176042,159845035,6336158380,6610483947,0,16,2138600236,6728651875,556868712,3104736618,3334903147,473863532,2468529623,5394261482,9562732771,1406401001,3393534442,19031153192,8066292266,23314733612,6297762476,2301532907,0,18,362148458,8747348903,1730466855,2860979281,5334459491,4448695404,910587356,3660568044,8360785692,9416419555,15240685799,13794179304,3457403115,3947194855,1037388329,4366219818,2141927980,811121324,0]
private theorem ok_6 : checkLeafNats false 21658 G_19 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,0,0,92066,2,14074444396114670423126,90506914938425115198585,19,1152001,5,108096,64007,192013,64023,64043,1152018,5,108096,64007,192017,64023,64043,1152036,5,108096,64007,192021,64023,64043,2176073,7,26432,192013,128018,512034,512035,384040,128045,512108,6,7616,32021,128034,96040,128044,32045,2176090,7,26432,192017,128018,512028,512035,384040,128045,139,2,71,99,4352003,6,279872,192013,256020,832035,192042,576043,1254444,7,32192,115207,51216,89621,25623,51242,179245,432006,6,22848,16017,40020,168041,48043,168045,4352038,6,279872,256012,192021,192042,576043,832044,9216004,7,942528,448013,64016,1728040,1536041,768043,2112045,5760009,7,91584,576007,1088013,320020,192034,192042,768045,250,1,92,38433,5,2496,6407,6423,19234,6443,580238,7,42257,191587,36712,63785,80811,99692,172717,580302,7,21137,240867,163432,31913,40427,194924,86381,203,1,99,233,1,98,24,505073706,3205583331,1570357738,16048132588,252388138,4379263787,3861009451,1492517932,552621137,899507287,119555177,258057514,4742313259,5242938851,798836202,10139420140,1271212195,3856898219,3844855980,514243114,341269097,1179536043,643021547,1546504941,0,36,32769152,6,7616,32021,128034,96040,128044,32045,5,24611093,45686935,360604008,150433964,68552749,139266304,7,26432,192017,128018,512028,512035,384040,128045,6,164616721,164819412,59067479,434151971,186815784,25488233,32768065,6,7616,32021,128034,96040,128044,32045,6,25712398,189736405,171497175,259843624,5839596,122105005,139266305,7,26432,192013,128018,512034,512035,384040,128045,5,287495559,105570765,553511255,282712232,131031021,139264066,7,26432,192017,128018,512028,512035,384040,128045,7,151459200,235651527,59227341,116425620,444716759,26131114,171110443,139265154,7,26432,192013,128018,512034,512035,384040,128045,4,167377037,75062871,26884002,406084643,73729155,5,108096,64007,192021,64023,64043,4,128765205,171677975,127709480,125674667,73729156,5,108096,64007,192013,64023,64043,4,51950407,12553101,32828887,104446507,73730309,5,108096,64007,192013,64023,64043,5,84678608,82854741,213649751,158786280,62036653,2457861,5,2496,6407,6423,19234,6443,7,79729088,17705425,123893524,44157847,1285097,36231274,290070059,73728069,5,108096,64007,192021,64023,64043,7,75355520,92019469,28839444,145901847,15881194,79196203,130129773,73728068,5,108096,64007,192017,64023,64043,7,253489863,498982220,532017296,498467156,35012887,45160042,102028331,516096259,6,590784,2752007,768017,2752023,576042,448043,7,126459280,783990932,245885653,417957801,148074922,219252587,569632429,73730307,5,108096,64007,192017,64023,64043,6,93958672,28621013,423863063,220449832,160849643,59069357,1638662,2,2752,12823,7,94508044,314958096,318399508,44626519,26930922,2049067,115176301,45057030,7,56768,96021,32023,96034,128040,64041,32044,5,2599377,70426708,65284579,145222824,113657899,32769031,6,7616,32021,128034,96040,128044,32045,7,748229511,999782092,1193907408,1102197908,727509655,93245290,72824685,15360072,6,18624,16017,16020,48028,48040,24041,7,21846668,107911888,179314900,149233303,13241896,30761321,62982827,49152073,7,17472,32020,256023,128028,128034,32040,96045,1,205758743,139265034,7,26432,192013,128018,512034,512035,384040,128045,7,2063251207,66513548,1094404500,1030333269,585732759,562847784,273325545,8448,1,92,7,241040844,700187666,369322004,823591317,668827991,50510506,182197421,8267,1,92,2,153864808,35134508,794624268,6,874176,1152017,4288023,640041,704042,192043,7,416477388,408200208,308250324,354851351,392256808,26575722,71598315,73728269,5,108096,64007,192013,64023,64043,6,39631377,422123427,77655848,22099819,194808428,60529389,139264270,7,26432,192017,128018,512028,512035,384040,128045,5,37187655,56774673,321217123,13355370,92778603,1638479,2,2752,12823,7,519966988,509588048,432154132,51423831,7004137,5233450,56350699,73735183,5,108096,64007,192013,64023,64043,5,7261774,38047779,60017576,25263468,1591213,2383873039,7,2193216,6208013,2752016,12864023,1920041,2112042,576043,2,15270039,28428904,49152263,7,17472,32020,256023,128028,128034,32040,96045,6,279488007,71089297,163760404,357242839,249513192,275703787,27655180,6,22848,16017,40020,168041,48043,168045,1,10873197,278529028,6,279872,192013,256020,832035,192042,576043,4,141653389,62214228,425723927,88556139,2458640,5,2496,6407,6423,19234,6443,5,139532053,46812631,77059880,10995500,104679853,9225,1,98,4,82142989,11893911,154484194,420420387,8449,1,98,5,191218509,310410574,135903587,71701352,140416621,73729041,5,108096,64007,192021,64023,64043,6,71271629,174867924,157171927,122492643,15493928,41027627,27649042,6,22848,16017,40020,168041,48043,168045,3,11944653,75204494,164831149,0,0,14,2041295339,9664046551,2322474474,2366186988,16259438819,5362338024,4531284204,8240777453,1908447785,2732972652,1201080941,25594538,2125912748,2648156907,1,308512384,11,1871541329,2109588567,1287468136,1732199533,12422149591,30449833448,6154401258,2941123113,221469226,2183342827,671693549,2,631024321,78818624,11,557167725,1785726314,5186627031,4845815272,5723211242,8477345259,1595123939,4709018152,134560429,4831963883,733653741,2,21772801,184795072,5,264738154,7650149847,579814888,610355754,777583339,2,63959873,201275136,12,1646687313,3358393431,2941641832,2420364771,5192426984,4025619948,1115669997,13847080,10097375788,1563241005,1821055723,1931373421,0,18,3741266381,8990556631,1429926699,4299330664,392119403,888882285,1650787671,9380988375,2742593002,10267642088,195668521,2972510762,654289578,1229933227,126749357,4807654123,2038733548,2358979309,1,53559169,20,10315694568,5586764266,4849427304,24250159980,2182399016,443638865,1216873578,2105930861,1325032938,7841486315,19730630883,9575827688,17649363180,2597366315,1488394797,131553962,3609905835,4488481515,708074220,6374832877,2,688037249,202086592,18,2866909672,316097388,517887057,182547560,3036075304,2892322154,1256080747,885446103,21453669864,8750319082,7184341219,4924631276,2289060077,475286058,2086738475,1628703341,3749866219,3091409644,1,176873536,11,12574773713,4247556587,2821493867,1693263319,2923845099,34996353251,13336955112,5010274541,329267752,129165994,1385548525,2,129603265,340236224,21,209916712,1052275816,54625385,4267783511,2759222634,726287723,398833005,7961523688,4713104874,4780439020,12322920675,11860408872,7879903786,4312308267,1571539565,727906986,901618348,4912892651,13030288108,504355565,4749789997,1,91630144,13,1280107629,1285195115,11421205975,10153698792,1914492393,7353542123,1638148333,6951885352,108382761,9654278700,2665106091,8543783659,476723949,2,58155137,55427584,5,1000732119,3159991784,785283624,2258418219,1799400171,2,245346561,436849600,18,821150161,658452951,27193833,2236789226,5994418667,739046187,405447530,1630139244,734688109,88675409,1003144279,222475368,1329911147,7327729111,259716586,3958498795,2823469739,6283737835,1,1905792,16,21144657,90641495,3809817704,240825453,1571378538,2004981099,10575349207,6035023336,1188222442,6146328043,6369695976,6417435179,1696193196,599419565,3755756267,1483172589,0,17,2234168407,3085595747,1558004840,1687848045,7339717996,708589015,4603233768,1944757741,28735342819,12724336872,12381542637,1742232104,7532640812,4310981165,2205358828,1164188460,1653341037,1,133408576]
private theorem ok_7 : checkLeafNats false 21658 G_21 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,0,114824,2,14212963689749447296079,129096884328679841252577,19,1152001,5,108096,64007,192013,64023,64043,1152018,5,108096,64007,192017,64023,64043,1152036,5,108096,64007,192021,64023,64043,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,71,99,2096003,7,122816,120013,160020,312022,120042,152043,104045,384044,4,3904,192007,128009,64021,6016006,7,377024,704012,2240022,896040,320043,896044,448045,4352038,6,279872,256012,192021,192042,576043,832044,1152004,6,118976,32007,96021,256022,288040,32043,384009,4,3904,192007,128009,64013,768012,6,10048,384007,320009,64021,192022,192040,250,1,92,38433,5,2496,6407,6423,19234,6443,142,4,135,99,104,108,206,4,71,99,104,108,203,1,99,20,477884461,7079895505,15202759139,9443131882,603816810,5468087213,489989162,2951304296,190063723,6704637229,3355301293,1547871722,11580266285,2475854056,2804861482,111860268,2030516781,566217451,439007980,9331157805,1,141742144,38,24577152,3,3904,128009,64021,5,171572871,221867662,228735829,435755991,113877096,24578304,3,3904,128009,64017,6,500808839,103627665,520664978,407344215,640446563,148066733,24576065,3,3904,128009,64021,5,609139783,287156873,117988750,112255509,479428072,24578305,3,3904,128009,64013,6,353579463,222756489,19241357,313439250,453155735,161536488,24576066,3,3904,128009,64017,7,149151616,691919303,87007177,151136717,137292753,113824534,419145448,24577154,3,3904,128009,64013,2,125787415,683586466,73729155,5,108096,64007,192021,64023,64043,3,224934023,92453333,254157352,73729156,5,108096,64007,192013,64023,64043,2,178026759,128382253,73730309,5,108096,64007,192013,64023,64043,6,32043280,71886613,256155368,20202923,7658156,76980461,2457861,5,2496,6407,6423,19234,6443,7,536704711,481327500,476090893,8095505,94786582,110388648,23966955,73728069,5,108096,64007,192021,64023,64043,7,89499136,101441095,152269901,27045137,459380567,98792043,23312365,73728068,5,108096,64007,192017,64023,64043,7,595468551,119795081,933077772,908629773,122084821,85272727,6251432,516096259,6,590784,2752007,768017,2752023,576042,448043,7,124677888,330660487,91438285,63386000,201423894,47882986,309973613,73730307,5,108096,64007,192017,64023,64043,3,31528533,423904872,27957356,1638662,2,2752,12823,7,79091977,104098189,474827792,360505745,98770966,7982952,65270445,73735174,6,118976,32007,96021,256022,288040,32043,2,135398983,24140904,49153030,5,64192,128009,160021,96040,96045,3,22859299,34729707,29702061,24577031,3,3904,128009,64021,7,180985671,19577737,1404901900,1611550413,162885585,205872599,56603050,98304072,6,131264,256009,64012,192017,192040,192045,7,8447104,152522061,57163988,213702103,132577640,9161386,124233451,8192073,4,1856,64007,64009,64023,5,36474837,86969879,131652712,7326188,52481133,24577034,3,3904,128009,64013,7,826737415,1190534092,1126178125,88994897,70845463,734086696,190703979,278529027,6,279872,256012,192021,192042,576043,832044,5,50487623,73815893,26059095,5662626,27611434,8448,1,92,7,388659209,708303116,356758928,134189716,272473111,25760988,28470954,8267,1,92,2,214023063,147251560,122880268,7,140864,16009,96012,128017,528023,96042,144045,6,899327815,94861132,565634640,586277457,188668759,433855912,122880077,7,140864,16009,96012,128017,528023,96042,144045,2,165948935,291645229,73728270,5,108096,64007,192013,64023,64043,2,140843847,515921571,24576271,3,3904,128009,64017,3,115963463,51448419,158468397,1638480,2,2752,12823,7,312565511,78130633,657763084,604677709,63218000,65571863,54309352,73735184,5,108096,64007,192013,64023,64043,4,146088,10143147,218517164,9057453,294913040,7,307392,448013,448016,1152023,192034,192042,384045,7,231175111,274388362,43562573,11143697,102799253,88547414,306431144,8192263,4,1856,64007,64009,64023,7,1145022023,195311116,187127245,87777233,261581015,388706408,192114989,385031180,7,377024,704012,2240022,896040,320043,896044,448045,2,22023445,49834604,134145028,7,122816,120013,160020,312022,120042,152043,104045,6,158763335,80865033,163730317,37034258,158432791,117541992,2458641,5,2496,6407,6423,19234,6443,5,76846535,18027918,7789077,183478487,923240,9225,1,98,4,211317069,18140174,79598242,183089955,8449,1,98,2,241105485,66261475,73729042,5,108096,64007,192021,64023,64043,6,365594311,50132877,333220626,77958484,215617699,266592424,0,0,14,7782085073,3088097768,5145661931,21562950125,3395556461,5439030613,601093482,10669704663,1176565224,12565992940,11462711533,9033321005,1075698348,1168026413,1,226180544,10,9730187752,9195590125,2025079889,5963478120,3406759021,21528929751,8785466856,659810858,6632417837,1726167917,2,331786113,288094464,13,6083404241,444875242,12447949291,9342018029,320107607,178914413,1852040663,3220363816,202639914,11210750507,9218656812,1075087917,6173821805,2,41071745,266309632,5,7687594476,5043225964,347675178,12068117036,1212709611,2,121382721,43541312,15,6434496995,3904979432,2043769323,5038899692,9217860077,1452950570,3202012241,95155287,1727235176,1519789527,429172188,1693537770,13922638381,173394669,12238695213,1,131396800,22,209764397,72484823500,80500732365,22829289943,2098176490,250601965,778347307,4256785197,528311127,27457909677,642110504,1771349073,1702282347,1438872684,736744557,2237166952,3418125800,1273476909,3429575210,3914168877,3543128811,1851701996,1,99954624,15,10498695628,4221198826,7830581739,33982730732,2713129901,243217516,2565670058,8047659170,27649718435,5475817699,4163553514,24294885612,5666662637,3709663786,8334392109,2,216362689,83112320,14,1650737621,22409478632,7404265963,9587061228,3158987820,2134664273,2354484333,9047127404,10703771100,494474723,4116941037,7091325480,9654192684,116878059,1,235049344,19,43270189,22755414476,12080284113,10715591127,61198324200,18885243371,2832134957,526271338,1392120941,3774805421,14364599784,2689926634,1607771627,1853921507,38300215848,7586363946,1649900077,943827693,2816539501,0,23,16810037717,23756882390,48784138728,3107156460,4952392296,17669841708,24178840428,6804190096,25251066773,4382786455,3286860840,558564397,10724537429,5075273045,3245991254,2794743146,2683082092,6567163308,1249850839,15056804392,33155684908,1350437611,2024536812,1,131962560,12,17731158508,12232520173,6899405608,6257022061,23360983,7101195752,1293457645,2639497768,234478122,6663191084,4701682411,329767789,2,56177025,303188288,7,1860583915,718307820,4898021869,14511797736,121149667,8677177581,2686339624,2,240044673,26957568,20,7713374673,4713988586,2614333933,6935970600,13121205035,6535078701,3255395153,18854929259,4665361260,1559151660,7856714861,10771530920,1834845547,2069390807,4598576941,2979473962,1532394028,4721560299,8985823980,3447917357,1,197173952,9,4181074389,16897716712,1403818475,8080225644,5235733975,6266497576,2710800938,497310443,322644845,2,1747137,110249984,17,19845784035,13369430504,1698836971,6640509421,1672749994,889861201,4140733549,2921297260,2839414231,3305965020,6251165933,811170347,13346912812,4969019949,120093419,1178585836,4145253165,1,238585728]
private theorem ok_8 : checkLeafNats false 21658 G_22 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,62745,37641,9,6118787820695236615205,68791745423497330339177,68210654850589649761379,103115263945576263238975,67600471141859786548383,1827435653141121783061,13521994820089739789677,52219240282179068019758,62015791435436519576708,21,128001,2,11968,64011,128018,2,11968,64015,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,71,99,288003,6,13248,96007,32013,32020,48039,48041,384044,4,3904,192007,128009,64021,10368006,7,669888,384007,256017,640020,7104039,2496041,1728042,144038,6,7872,48007,8012,8021,24039,24041,384009,4,3904,192007,128009,64013,576012,6,22592,64009,32021,96035,288039,96042,250,1,92,1408033,7,77248,960007,128013,64016,384023,320034,192041,518414,7,1728,12812,22417,153635,374439,38441,86442,206,3,99,103,104,203,1,99,233,1,98,384026,4,3904,192007,128009,64017,1408050,6,87232,960007,64017,384023,320028,192041,20,2187579847,6063923663,5516308956,10196468195,9974133223,6552420841,1340924625,4628513507,6583047138,4032840935,1733711139,6276584931,5059372841,411207850,1204582633,1598494954,1704569319,116115945,2192620010,721218153,1,49770752,40,24577152,3,3904,128009,64021,3,132650663,310933480,29975658,24578304,3,3904,128009,64017,6,299360967,29582799,169824145,566747351,185549404,829161251,24576065,3,3904,128009,64021,6,154940681,450698773,192663959,127801767,22457192,146751146,24578305,3,3904,128009,64013,4,336275143,115720205,136340503,20227626,24576066,3,3904,128009,64017,7,111484864,856047499,448680337,284824725,26815335,63056873,128183722,24577154,3,3904,128009,64013,5,148696455,403491159,110943522,695665699,161596010,8193155,2,11968,64019,2,272555795,213387368,8193156,2,11968,64011,3,203150155,73889065,36319210,8194309,2,11968,64011,5,88805831,85970059,62797527,88370665,95537258,90112261,7,77248,960007,128013,64016,384023,320034,192041,7,135642375,7647757,932139215,285993616,110374615,91179433,45260906,8192069,2,11968,64019,7,102525248,274363719,59869901,70981008,180211223,209659042,5393577,8192068,2,11968,64015,7,67529536,167864647,232504909,1046480915,211297812,162797271,189639004,90112259,6,87232,960007,64017,384023,320028,192041,7,61499277,1468422671,553267664,257606932,222165666,346617255,134108521,8194307,2,11968,64015,4,168140871,287327847,446328936,24455594,1638662,2,2752,12823,6,8491648,138430473,302031888,359188308,429511591,32941482,663559174,7,1134528,64016,448021,192035,4032039,1344041,1728042,2,57547049,63530,12289030,7,15168,19209,6416,25621,19223,19240,19241,7,99774535,77956747,185045903,202545939,38484775,22161257,61714154,24577031,3,3904,128009,64021,7,233784832,539031751,166526737,16494804,327140887,684381346,20830698,12288072,7,15168,19209,25617,6420,19223,19240,19241,7,19228032,539608011,39626129,75017173,110079964,53838115,78697641,114688073,7,28224,128007,128021,128023,960028,384034,192042,3,3736405,10947624,33167209,24577034,3,3904,128009,64013,7,182817152,505483399,30295436,540022991,834713619,221430231,33159658,9217027,6,7872,48007,8012,8021,24039,24041,5,170734215,11770901,26199447,149584743,1398826,8448,1,92,7,239666185,658313233,783544085,130705303,619276898,88132329,139530154,90112267,6,87232,256007,64017,384023,320028,192041,7,57310848,136569228,634259027,163753236,384056087,132335529,181929834,90112076,6,87232,256007,64017,384023,320028,192041,1,18452905,8192269,2,11968,64011,6,30437897,76243338,157199516,390580643,327770023,92139562,24576270,3,3904,128009,64017,5,590775111,136137291,503309987,104226601,94640938,1638479,2,2752,12823,7,80328512,32999057,108659413,230598108,54564387,45726121,80344490,8199183,2,11968,64011,6,33270921,38062794,361692951,508316135,62723752,110043434,90113039,7,77248,256007,128013,64016,384023,320034,192041,7,199149959,336662795,117422351,7496915,56940439,114857193,21083114,114688263,7,28224,128007,128021,128023,960028,384034,192042,6,1053459847,469512591,477763799,45941800,334100969,188716202,663559179,7,669888,384007,256017,640020,7104039,2496041,1728042,1,41960917,18433028,6,13248,96007,32013,32020,48039,48041,6,340004935,84854993,8773204,223141783,198953507,40029290,90113040,7,77248,960007,128013,64016,384023,320034,192041,3,18399317,415787751,176601128,9225,1,98,3,593797282,127195875,100089578,8449,1,98,6,100513929,216832078,312422562,472483491,198051879,128432298,8193041,2,11968,64019,5,7437383,158240331,137274196,3343203,14775593,663553042,7,669888,384007,256017,640020,7104039,2496041,1728042,2,48407655,38930410,13273363,7,16192,28169,34573,1296,23063,26921,7722,3,69006023,25323305,3998826,24576276,3,3904,128009,64013,5,178849999,226476055,40616296,63123753,61178986,0,0,9,113902031,4571066857,3385237994,9136936407,3610334697,10811660519,2059761896,603789546,2230122985,2,531034752,348142977,9,3823641687,13465298391,10258462179,18560857576,4853392873,12758677731,5019080938,794827242,141564522,5,14710658,741751043,32277252,208300613,38624646,9,3232477673,5665223146,10623878627,5398099432,3622335977,16707078371,576485610,185133545,770308714,3,232663106,278624579,5617796,3,4204176872,3196885226,1515547114,6,537351,360026240,21627076,94933893,66854406,775931073,9,865898965,1651618281,5987193322,2134291543,12744574423,20343948771,9316742632,14411598056,852261482,4,146560008,45439808,517473603,96774853,17,10758816203,34859536851,5018030551,5370995177,12591030762,27183620811,1974260436,6738588375,345174762,11727238377,1068320023,4071912937,4222825962,1581435050,4952627434,370858601,1872460394,2,19876039,12550016,14,22048440791,55281934823,26365112808,7077933987,34279920615,5698397271,93472231,41216895203,16964413672,1118247145,300771562,12944243177,1186986602,354491050,2,38735491,13768453,12,7579304425,6774206954,8997675939,1010021354,8138401239,1153484264,4768191977,4252501801,10201663715,2992658666,837147114,1479768682,7,19990984,41116096,157682563,54569796,10023877,23733510,95770177,8,846852707,2972210647,2788972008,207418857,39018920163,5812291818,2112940521,310704746,2,166341571,100582852,16,3253645776,1120186837,19345392103,9872409065,6353355242,1114112809,3522020323,5145556201,2849396003,3803731287,1161479529,6503265768,1594811881,5205014755,4563429866,1029503594,4,101966023,1470592,109342659,6640261,8,23604535785,442425834,707359831,3238602089,318875113,6093052131,6027684330,895326826,6,244348552,22568386,5472640,28226499,278110404,42117766,1,5676402915,7,27591624,13332871,131701184,63818627,88717316,15059846,867738433,17,9160438231,46483902953,4564312554,10207797971,5781865192,1236624169,7315387607,3537757417,97002858,5400167895,1910785513,694408682,55302314,4491147491,5856348650,2386823721,4888107625,3,11170688,34576516,43661894,9,6658355689,481567722,3923428713,11131573731,8989341161,227730922,29050816739,628230633,2046466666,3,2781319,142702020,78703557,12,19309720035,400286185,1171006570,2874963303,9695675863,2454853096,5502584298,11509274787,1113307363,27590838760,959769128,62642794,6,48869704,26330439,33298624,305277571,89021253,71196998]
private theorem ok_9 : checkLeafNats false 21658 G_16 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,507826,0,8,10021180383379058904091,135933361680040752891489,66301870890470565053581,77835612841059236789395,68178309358470556046616,73916751604283604018235,75900064824267264967689,77503058910087171550219,20,768001,6,68288,192006,128008,64016,192035,192036,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,6,10688,192006,256009,64016,192035,192036,384090,3,3904,128009,64017,384108,3,3904,128009,64021,139,3,94,99,100,64003,3,2496,32008,32035,384044,5,3904,128009,64021,192030,192036,768006,5,14144,128008,64012,192022,192033,192038,5,2496,96008,32012,32021,96035,384004,4,32704,192006,64008,64021,16009,4,256,8009,8022,8036,384012,6,3904,192006,128009,64021,192030,192036,4090,5,265,3210,268,2019,2020,142,1,94,512082,7,23232,64006,64017,128023,128033,64035,64036,203,1,99,198,1,97,384076,4,3904,192006,128009,64021,24,11211853859,4847656996,26841735569,15471477142,17149583774,8512639395,1686401444,5008466462,812880420,49604166415,2131362595,48847631312,18009236433,42241680339,2264228830,5785965649,37060084835,34781369444,16569341347,10441119140,1432917921,15425661027,4425144420,27851843812,0,41,24577152,3,3904,128009,64021,1,678320841,24578304,3,3904,128009,64017,4,242368838,248119249,1005135139,67410532,24576065,3,3904,128009,64021,6,458593094,181165897,306868874,101146517,109754135,427424676,49154305,6,10688,192006,256009,64016,192035,192036,5,868903302,939009481,35802001,686042339,1590557732,24576066,3,3904,128009,64017,7,223665856,927619270,766332104,425889041,341895447,878405219,1153921060,49153154,6,10688,192006,256009,64016,192035,192036,5,1020624646,647835721,256391639,142472099,590157476,24577155,3,32704,64008,64021,4,413307014,420382671,384886419,71719447,49154308,6,68288,192006,128008,64016,192035,192036,3,23433798,65866583,67968865,24576260,5,32704,64008,64021,192035,192036,3,225701958,43487639,11692388,24576068,3,32704,64008,64021,7,131976960,31924753,216958483,16753431,303984545,654721635,590698404,24576069,3,32704,64008,64017,7,169019264,16930566,387262600,61807249,162280854,64098401,163609571,123139,5,128,328,652,995,996,5,293257158,561348367,505063059,96145110,202255012,24578307,3,32704,64008,64017,5,307961160,82384015,141792147,74683553,593457507,1638662,2,2752,12823,7,8848320,326513670,139179855,31682001,205133527,412464099,371725668,1640710,3,2752,12806,12823,3,112158101,210064030,44838692,24583174,4,32704,192006,64008,64021,6,271549574,32599306,3876684,86336657,67720343,2061092,49153030,5,31296,64016,64021,192023,192033,7,114432000,227049158,146551497,1029072,34398177,168071075,341240484,24577031,3,3904,128009,64021,7,115056256,623178822,576623560,233173196,348105045,353182113,1058747492,32768072,7,23232,64006,64017,128023,128033,64035,64036,7,57765568,507536070,132997064,207816144,323852951,369546595,367234340,24576073,4,10688,256009,64012,192036,6,286150214,897736,708852047,339584723,172395553,244052452,49153034,6,10688,192006,256009,64016,192035,192036,7,249180352,588813192,368096337,328534549,133738014,618916643,145758884,12289027,5,2496,96008,32012,32021,96035,6,339424646,2577104,717791827,330892119,332736675,410585764,254208,5,265,3210,268,2019,2020,2,149033443,1560100,254027,5,265,3210,268,2019,2020,7,705506505,178841552,213469521,88433685,271446807,279354211,696807268,6144268,5,3392,32008,16012,48023,48035,6,680251014,104632527,710063059,248707543,123550497,225961956,6144077,5,3392,32008,16012,48023,48035,3,84690511,174584017,394764323,49152270,6,68288,192006,128008,64016,192035,192036,2,113982991,16565651,1031177,4,256,8009,8022,8036,1,58453958,1638479,2,2752,12823,7,83301068,90908755,208909845,309661854,104348257,66503907,685414884,49159183,6,68288,192006,128008,64016,192035,192036,5,2231052,176007951,196346835,18747991,35789921,6145039,5,3392,32008,16016,48023,48035,7,505810246,240661257,174349648,196385809,95962517,36070302,226424868,24576080,5,3904,128009,64021,192030,192036,2,23681877,135214238,4097029,3,2496,32008,32035,6,145149638,107638665,37232401,59376407,720370211,878355428,24576078,4,32704,192006,64008,64021,4,58492038,271452559,225498451,103508580,6145165,5,3392,32008,16016,48023,48035,4,228986630,8073303,95969827,107700708,985361,5,1856,7686,2569,2572,7716,2,118627102,236717988,983313,4,1856,2569,2572,7716,3,175829958,245243081,265220260,24577041,3,32704,64008,64021,4,294520342,25891422,689943011,430184228,8722,1,100,1,65437516,8339,1,100,2,9198734,296222563,12303,1,100,4,46587334,104963663,4633121,26528995,0,0,11,24669262230,8471695774,48318071204,52066767396,1488814679,9757217764,15127291107,53715371236,23142462883,1890248158,8488474531,2,57965888,4016577,4,22972629603,7658652771,11442406871,21295535587,4,364225026,693249920,138228801,694041987,10,34078622244,26749882979,1112810391,50594839,267871331,9555301604,5841778135,4426126819,15842740324,32885696740,3,646855298,170582656,230271873,5,619114910,31806821604,13631493591,9812969699,15874021604,1,56403586,17,287760401,67382370697,18203226513,1064321430,33232699811,82410946980,15689900631,7015466065,2647819350,29582685283,19352806500,7592642007,33700283875,17719477732,20791830755,63394478308,34656741668,2,84835970,226683969,18,21508313480,34896630159,7215169939,10621305238,9077727649,35635167651,28991320612,12859703895,43766907491,6366630819,22492779492,51493201124,14690461027,444761494,9233749463,2397566883,14054721636,81609357540,1,847455874,12,35029557667,22973440420,7932531287,25484620387,37321974691,83375846628,2396370276,29909054947,20545402340,2250332260,4846610659,59582359780,2,52807172,654608258,14,64527102345,8731451793,5539598750,36430578084,8721773129,29010305956,7100531683,1030452451,1582478756,412653015,2467239395,13915436964,1672534115,12792318180,4,62552516,21482821,117357633,155143107,18,29585375631,2544996757,5131104662,33863852446,30775996835,3472085516,63206183443,12419597071,28132901651,4699759395,44606047183,63645549523,3372262369,16164541668,2375742806,8095258078,20018100132,21001857252,1,49798724,14,4009427342,12652560790,11877921187,11225412195,1584395215,13105730532,2781852755,7545414871,45398189284,10211747236,790001123,1709705124,9213724899,63071594724,3,45167750,210237698,180535811,11,15391949199,2717049238,20104712611,1787798052,34074206819,34939941860,4661818596,5730497956,12359681495,26368968611,34578610404,4,179908999,694779970,71055680,12170305,6,85958046115,25099563428,29474423395,29218195683,76557158628,10288097572,1,58675072,15,4961554824,1738563984,19993444755,19912515990,47216091555,3166220708,11198976599,4621967971,35931595427,2294158116,2422363094,50174288868,7218263268,12586215524,4945463524,2,781686018,137634688,14,221274511,24645697943,3125862817,48279974307,7196746148,26914468388,6044811939,30925796324,2950354007,4819248599,4400530915,10716362852,56279079140,17754454308,3,321767490,47615553,41440259,22,1911541795,23430168974,6912274833,24122286486,50974232995,8056078756,8024425033,10222494289,21468881502,9195176547,3194016356,8015250211,6808425443,4643828830,18643510372,130757988,43796301220,11290883998,22297847713,4634671011,2736392292,28230482148,3,119558660,475194818,37617537]
private theorem ok_10 : checkLeafNats false 21658 G_2 L_10 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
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
    (hExcl : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 0, 1000, 1000, 1000, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩ z0 z1 z2 z3 z4 z5)) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun he0 hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_1 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_3 hG0 hG L_0 ok_0)
      (fun he1 hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_5 hG0 hG L_1 ok_1)
        (fun he2 hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_7 hG0 hG L_2 ok_2)
          (fun he3 hG0 hG => split_step ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨1380, -1000, 0, -1000, -3000, -2000, -1000⟩ G_9 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨-1025, 3000, 1000, 0, 0, 0, 2000⟩ G_11 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_3 ok_3)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_14 hG0 hG L_4 ok_4))
              (fun _ hG0 hG => split_step ⟨-785, 1000, -2000, 1000, 0, 2000, -2000⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => split_step ⟨-2325, 3000, 3000, 3000, 0, 2000, 2000⟩ G_15 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_5 ok_5)
                  (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, 0⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_6 ok_6)
                    (fun _ hG0 hG => split_step ⟨1195, 0, 0, -2000, -3000, -1000, -1000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
                      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_7 ok_7)
                      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_8 ok_8))))
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_16 hG0 hG L_9 ok_9)))
            (fun he4 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3, he4⟩))))))
    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_2 hG0 hG L_10 ok_10)

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H3_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H3_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
