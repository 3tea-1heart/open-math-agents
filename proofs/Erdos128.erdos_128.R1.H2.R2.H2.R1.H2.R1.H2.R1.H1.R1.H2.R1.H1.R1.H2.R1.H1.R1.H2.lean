import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩]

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
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       ¬ (0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2))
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
      ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ z0 z1 z2 z3 z4 z5) →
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
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · subst hg; rw [hhp_iff]; dsimp only; linarith only [hIncl]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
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

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_3 : List V7 := G_2 ++ [⟨500, -1000, -1000, 0, 0, 0, 0⟩]
private def G_4 : List V7 := G_2 ++ [negV7 ⟨500, -1000, -1000, 0, 0, 0, 0⟩]
private def G_5 : List V7 := G_3 ++ [⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_7 : List V7 := G_6 ++ [⟨500, 0, -1000, -1000, -1000, 0, -1000⟩]
private def G_9 : List V7 := G_7 ++ [⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_11 : List V7 := G_10 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_13 : List V7 := G_12 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_14 : List V7 := G_12 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_15 : List V7 := G_14 ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_16 : List V7 := G_14 ++ [negV7 ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_17 : List V7 := G_16 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_19 : List V7 := G_18 ++ [⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_20 : List V7 := G_18 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_21 : List V7 := G_20 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_23 : List V7 := G_22 ++ [⟨500, 0, -1000, -1000, 0, -1000, 0⟩]
private def G_24 : List V7 := G_22 ++ [negV7 ⟨500, 0, -1000, -1000, 0, -1000, 0⟩]
private def G_63 : List V7 := G_4 ++ [⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_64 : List V7 := G_4 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_65 : List V7 := G_64 ++ [⟨500, 0, -1000, -1000, -1000, 0, -1000⟩]
private def G_66 : List V7 := G_64 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩]
private def G_67 : List V7 := G_66 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_68 : List V7 := G_66 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_69 : List V7 := G_67 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_70 : List V7 := G_67 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_71 : List V7 := G_68 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_72 : List V7 := G_68 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_73 : List V7 := G_72 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_74 : List V7 := G_72 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]

private def L_0 : List Nat := [1000000,1000000,974853,0,9,149417783655044268612633,1771759332631582217358,17053134451084676398399,1771770150164752184350,50716435802335892127133,74561248066444107932823,61273127636225214244226,1771779555908094792962,2067062158602702568714,14,128001,2,11968,64011,128018,2,11968,64015,51236,6,3648,25611,12812,12824,12825,12826,384073,3,3904,128009,64013,768108,6,10688,256009,64012,192024,192025,192026,384090,3,3904,128009,64017,384044,6,31296,64012,64017,192023,192024,384026,384009,6,31296,64017,64020,192023,192024,384026,32026,5,2368,16017,16023,16024,32026,128033,6,5696,64011,64015,64023,64024,64026,384076,5,10688,192004,256009,64012,192026,133,2,68,90,141,1,90,256096,5,33856,64004,64009,64023,64024,19,10176040977,1631264792,4154097690,14490534153,33231950097,25802608920,22112522522,112968268,24652833361,46916788826,13372920466,3219231505,7402992408,29414170,11461719121,21842551896,46484771930,6345602584,22381455002,3,92559104,67767425,73829250,28,49153152,6,10688,256009,64012,192024,192025,192026,3,282997976,260817049,283926298,24578304,3,3904,128009,64017,7,58127744,65635273,648048913,1377945938,90667415,1629972441,1543740634,49152065,6,10688,256009,64012,192024,192025,192026,7,461424256,481186820,684185673,71910221,166747096,59091609,311823706,24578305,3,3904,128009,64013,7,461940416,721949252,793347785,56088525,248322136,357873433,787659162,24576066,3,3904,128009,64017,6,113004736,331939268,63738569,16043404,835573201,534432088,24577154,3,3904,128009,64013,2,212283730,240995928,3277955,6,3648,25611,12812,12824,12825,12826,2,258506372,170493338,8193156,2,11968,64011,2,113483268,3390295,8194309,2,11968,64011,7,45102144,9186948,23597452,583483343,233164049,23654425,552846170,3276869,6,3648,25611,12812,12824,12825,12826,7,97663232,191711364,230229001,26979341,983330895,105780696,229579738,8192068,2,11968,64015,7,138477504,254035460,1781764495,6538708,307074007,424987032,68710746,8194307,2,11968,64015,7,135408000,53539908,11645708,1666599887,103403089,429381655,362688792,24576070,4,3904,192004,128009,64017,7,90672000,278779332,32079113,70980749,47618705,47012249,436038106,24578311,4,3904,192004,128009,64017,7,43293760,567951172,120215433,45638733,3922257,129262873,763052506,24578312,4,3904,192004,128009,64013,7,83297664,416721355,104775692,131808599,233864408,107255257,255966490,49152072,7,10688,384004,256009,64012,192024,192025,192026,7,111046016,103285380,18541769,76269645,217283096,187597977,263489626,8192261,6,5696,64011,64015,64023,64024,64026,7,52432256,33725572,30626249,93130445,313822680,307831129,24411610,24576265,3,3904,128009,64017,6,27300612,107959435,1561678415,20818260,1141400664,16881178,8193162,6,5696,64011,64015,64023,64024,64026,1,11576090,8192259,5,5696,128015,64023,64024,64026,3,101507076,173322136,167521434,12289163,6,22592,64009,32017,96023,96024,96026,2,36635282,94237658,621580,6,1088,4804,1609,3217,4824,4826,2,13414596,118470089,1638540,2,2752,12823,2,32928708,2610322,2457739,6,3008,6409,12817,38423,19224,38426,2,68958168,67385242,8196108,5,5696,128015,64023,64024,64026,2,278064472,21103833,167947,6,64,1295,1297,2583,2584,3866,2,599382159,69597137,9357,1,90,4,151187593,4700426,44396049,1214808,8192132,5,5696,64011,64015,64023,64026,2,10541208,220262746,9,16350289944,158057538384152,782611558097178,273389017252440,213799401689690,157285609690202,185444279977496,918298439480858,753274837382810,0,8,12835094808,11311157848,8245174874,459138136,28027106394,1377412568,2156328410,10226628121,6,46387907,15666880,87021316,220239749,59204038,875861058,10,9571734104,7060742746,40868033368,9619067738,588088601,30370883032,29932008984,102013564441,119002580506,39977789018,6,68693248,539352708,145653319,1480302213,44795014,430794178,13,5005295889,14327214360,25598144794,603533972,4259943192,553440026,100999959503,14631101527,22651712600,1500054617,49051006042,14579819992,2449171930,4,454630660,359932999,71286470,457940226,10,8724504,121552922,15871004952,3405230362,10852020824,55685978,26645242970,459138328,11604039193,879584794,6,46387907,15666880,87021316,220239749,59204038,875861058,13,3086037018,7711199505,21840920858,40992297688,34405360472,882463578,62578025434,3030488154,14194828760,26105570778,39884535320,105017513497,125597300250,4,751542724,314524039,946056773,1395061378,14,15803617306,17516863761,29405679896,12355698970,12297658968,9014530650,148271960,6303318874,11852047448,34132763738,9095877785,410260761,2688677336,7291610649,6,3035272,18310851,298756804,230407111,55634693,1281707330,13,155672,305999898,10064535832,1433174616,5636895576,757965658,9860035546,12855419994,224879896,3736857,5648799192,5561558490,26270045721,5,41299264,88369735,588465989,61669062,842315650,13,2100760593,90107928,18936844561,16997736728,1227985178,25969762897,3197395538,4168868440,11027042968,600134417,3206292561,14149854296,28755506266,5,12816840,105067712,55098564,53898886,612686658,10,6643720465,16543093016,9339007258,8466588248,1425785690,20083549274,5525005592,24193656345,586405402,5346490010,6,16174787,58008384,471478789,3749121,28179078,922467842,12,4785721617,12189720856,6532223578,2439144216,49979327448,3040007256,12697863258,238765337,422552858,12200797656,4653250010,10147530264,4,85762624,5532740,144461639,77701894,13,4374778124,22862864666,1487843986,1739686680,50813023183,5438325722,5714981975,10889491544,44177835098,6007420376,6335444505,5089461786,3276613210,4,408533956,336942151,68324166,789146434,10,1150074906,8829059352,1615131418,7519826776,9807160282,9062397018,3736857,31918843417,13428250,6810461786,5,41299264,88369735,588465989,61669062,842315650,12,13594607642,374558988,13467885841,22822838552,8513138970,3493540698,7409759320,28170572890,2856797465,2279912920,798586330,10745353753,6,21344192,162891908,259427719,146342789,16300550,1324844290,15,2100760593,502542362,18936844561,16997736728,2476888346,25969762897,3197395538,8294306392,1871479386,600134417,3900560152,4643250970,3206292561,13924975704,24112256090,5,12816840,105067712,55098564,53898886,612686658,16,4045455369,427085834,1314603025,2379853848,32453517583,15103652122,7174824521,17994052184,3174380241,4951135000,783668057,39940420698,9115538712,4385461530,6539519513,17449944602,7,43132611,36263744,256937092,70030087,13897217,8016326,1331987586]
private theorem ok_0 : checkLeafNats false 21658 G_1 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,29242,0,4,1839943012021509112897,1789571977271595134042,104778388639078993157132,30401121098560895034481,15,128001,5,11968,64006,64019,64027,64028,128018,2,11968,64015,128036,2,11968,64019,128073,6,2112,32006,32009,32014,32027,32028,384108,3,3904,128009,64021,384090,3,3904,128009,64017,15362,4,1856,2569,2572,7707,128004,3,11968,64006,64019,192012,6,15936,96006,32012,32021,96022,96028,768010,7,77632,128009,64012,128017,384022,192024,192028,64009,3,6976,32022,32028,192044,5,15936,32012,32021,96022,96028,2930,7,73,2250,145,216,1433,2459,1244,2938,6,73,2250,145,216,1051,1244,131,1,91,24,1566134272,5094461450,2878394380,2780573717,499683350,269484056,4233285660,16558289286,28666384787,37884989846,19269792345,19479798363,11099038478,702567185,2089026332,7556453461,10436666454,2723976403,4649981269,3359606104,3594007897,41425241496,31715177881,16796665436,3,8155904,638017,202302786,27,24578304,3,3904,128009,64017,3,346979846,204478422,617146652,24576065,3,3904,128009,64021,7,224185152,519875270,1487052558,2075826707,66963221,18401494,552174236,8194305,6,2112,32006,32009,32014,32027,32028,6,82973120,353816966,9908105,30843153,273199768,516506844,24576066,3,3904,128009,64017,6,222419136,2062919375,38910163,57328088,381193945,74515995,8193154,6,2112,32006,32009,32014,32027,32028,7,166053824,254149830,321781641,159400593,21890901,15942230,407004888,8193155,2,11968,64019,6,563864271,667944019,957681046,903663513,549045339,475689436,8193156,5,11968,64006,64019,64027,64028,2,19536465,175904982,8194309,5,11968,64006,64019,64027,64028,3,56256457,216598363,95823260,8192069,2,11968,64019,7,208305088,109238353,262466261,32475864,35494873,516434779,520021468,8192068,2,11968,64015,7,269318976,98859590,366133071,1048903635,97961625,116572379,73385052,8194307,2,11968,64015,7,117155392,189277254,524401039,1060718803,264939161,367884955,745185500,8454,1,92,5,25928384,181899785,105146193,137805653,394620252,8327,1,92,7,201473792,176519622,132193617,232016216,92321561,417241307,456935836,12289160,7,2112,32009,32014,32024,96025,128027,64028,7,115553408,49221318,112168017,272232403,92179352,527434521,172580059,8265,1,89,7,148723712,295888646,121475406,441569875,519358489,101638747,225990236,8330,1,89,7,19371072,223495374,55102035,1058753814,1074691737,543566939,393273628,8331,4,70,89,91,92,7,1747008,47210502,77187087,100523411,47256086,60295003,95254364,10505,4,70,89,91,92,1,38052764,180490,7,73,2250,145,216,1433,2459,1244,1,206832476,180296,7,73,2250,145,216,1433,2459,1244,7,25429824,204212366,458512465,299809880,47649433,838756955,17334684,180480,6,73,2250,145,216,1051,1244,3,496690698,462290129,861817755,180295,6,73,2250,145,216,1051,1244,6,116322560,648063686,1182467086,888443859,164920213,1111107100,4096268,3,6976,32022,32028,4,9885514,26892049,10199254,75248860,12288076,6,15936,96006,32012,32021,96022,96028,7,72033472,786757254,46389644,881122323,26319704,2745305,234462492,8192269,5,11968,64006,64019,64027,64028,1,33182742,985358,5,1856,7686,2569,2572,7708,6,443179782,90056202,143880657,11765398,159771033,294387868,983310,4,1856,2569,2572,7708,6,137808524,15103381,233631766,288534488,499351259,304713372,10,673192284188,35850891190678,944272818774,298379041575516,34400091022428,440638346122646,82030442718617,648157740909980,157028566140636,112827178825500,0,9,3265909334,39797092956,14989710102,24105812892,28208731222,1608140117,9014887772,24731055512,13562365468,3,639915331,13500736,1388594306,8,17791443529,32773243798,23243494742,36329608540,34756060566,67709842841,382289436,15993259804,3,221480259,408881792,47762305,13,65965244828,6112064073,5412807254,29487587932,4531098265,69006348955,20519510806,7792833627,9821099100,4233405782,34505045404,51884045852,96419657435,3,489109635,1080931201,15128258,19,8068603926,1072349212,15608557974,3943842204,31197299273,16443511387,29102879381,57493131929,69122204315,14879757078,42006619036,684234069,10143221078,15244973404,17850410392,35323856281,19818116636,42363995740,14951036635,3,400114240,33835649,1239210306,17,11715567638,19501650326,27101606473,10618421834,1159357009,980472411,107440321179,30781707356,56946631900,24503756118,6596060568,34208302489,30136890779,23000610332,28530431580,77313820379,34506483420,2,283059648,224579778,14,11837648918,14043804054,110146761116,9537159772,116744846,45625098907,34549912534,1026757723,2062611548,50846069974,36968912281,16921642395,69184484892,39784572635,2,583756035,1143355329,7,20479230358,13051564636,8987222806,1395213084,1004901785,10156705499,16974178076,3,78061187,174929793,84143874,25,12047290378,2372259857,329326614,17268322331,13579370524,6536274321,31678382665,7985287771,14803624540,36795941523,2499363480,8456487702,57160717206,3878745169,45853955158,6362674264,5084148827,27136357468,6213571931,5865911644,23556146584,14265042459,16615134748,22181709403,26717173532,1,42468289,17,995098652,10489229718,10465931673,271131036,9935622729,3400811082,6501298779,1912083082,5601149585,7157728214,1066996828,58546034073,33885037979,10429531675,23359223385,43432040028,3677144860,2,3310723,60878144,15,29322871196,858526299,30576353884,15316062875,6031397654,28937655254,863007835,1275487324,25147069654,1365464409,34380793241,41883551131,7658509852,3962291931,22332401372,3,389607299,503292417,30967810,22,24253837334,15588347929,10936684572,31872770441,28127740298,86469849494,73468539292,1799889482,28252078681,9803137678,26332996245,21441418006,16376828697,96062694300,4234773590,66599613532,33311008092,61828003224,40018740633,3603330585,50788513308,5978760793,2,625724163,64074177,13,7660802454,20813156764,5385617993,7598150235,4132676245,15860492,4612883222,3560665884,3481597014,9242342748,2300360086,3671283419,16919422748,2,174039937,78034818,14,1019940886,43473846684,752865865,28033385430,2439099478,3932259419,16854758492,2046293340,13118129560,34036065689,19475203483,23088170524,4065777244,4659926747,4,302906819,880512,730279745,7624002,14,5854323094,15638077852,7896924745,1309241941,32798155356,7518933651,37467546265,10622304923,159499025,18981888790,2583282774,3589907548,1399063960,5512005211,3,231602179,480119681,46075266,18,2394960284,15844803145,5205570139,6156690012,8457405075,856355477,20015239835,463069964,10651518038,813880411,17361867868,7191061852,14444447128,33395754393,23088215451,18435663452,13471205083,23896975068,3,60890563,572474817,47697602]
private theorem ok_1 : checkLeafNats false 21658 G_5 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,166338,1115291,0,0,19,128001,2,11968,64011,128018,4,11968,64011,64026,64030,128036,5,11968,64011,64024,64025,64030,768108,6,10688,256009,64016,192024,192025,192030,128090,5,2112,32009,32018,32026,32030,384073,3,3904,128009,64013,768006,7,10688,256009,64016,192024,576025,768027,576030,384044,6,31296,64013,64016,192023,192024,384030,32009,5,2368,16013,16023,16024,32030,15372,4,1856,2569,2576,7710,128082,7,2112,32009,32018,64025,32026,64027,32030,128033,5,5696,128011,64023,64024,64030,131,1,91,174,2,88,94,768014,7,10688,256009,64016,192024,192025,384027,576030,384065,5,3904,128009,64013,192025,192027,166,4,88,89,91,94,242,1,90,244,1,89,28,977899520,29926178825,17057992720,39022866456,948129817,25489199131,28562047006,47894426187,30935061069,431440473,44192920158,68544525006,143972618971,57531781966,42297140056,45440955225,14234227547,79171769182,1892267024,11648820247,31858603032,5639595034,117029508568,30051870232,140775429662,118748014174,15273727707,4168525534,0,37,49153152,6,10688,256009,64016,192024,192025,192030,6,93270029,1947115598,518589584,4182221143,3575863576,4868282078,8194304,5,2112,32009,32018,32026,32030,7,419249344,3548747017,1345704334,3863266840,3701484249,3028979547,2676206558,49152065,6,10688,256009,64016,192024,192025,192030,1,2336921502,24578305,3,3904,128009,64013,6,902711689,1827487821,414639570,1239941591,121069912,1788890078,24577154,3,3904,128009,64013,6,1250166859,1291563853,1274637847,821260184,542137691,2196671326,8193155,2,11968,64011,7,150902656,388598091,841654413,308848208,309385623,991560344,1156591966,8194308,2,11968,64011,7,109534016,260255435,339240845,451907856,738132377,2060542747,728112030,8192068,5,11968,64011,64024,64025,64030,3,794972440,73667033,262443550,8192067,4,11968,64011,64026,64030,3,60708505,426810203,952652766,8194309,4,11968,64011,64026,64030,4,15035152,468135831,79909977,1278928222,2457670,6,3008,6409,12813,38423,19224,38430,1,1164112862,2055174,5,2368,16013,16023,16024,32030,6,763457483,301877456,471577687,1841530904,692181849,885652574,8192071,7,2112,32009,32018,64025,32026,64027,32030,2,840953298,4092379,8328,1,89,7,159295616,1590452425,1191220944,2068831826,1631482649,2046836635,1686508126,8192260,5,5696,128011,64023,64024,64030,4,151311497,193861453,447794962,140534238,8192133,6,5696,128011,64023,64024,64025,128030,6,58875787,625957133,1193724823,268451800,451331035,1065481694,8265,1,90,1,14156248,8456,1,90,6,157747278,178535696,2107570391,2527925208,1216021017,2898092510,24576074,6,31296,64013,64016,192023,192024,384030,4,533856841,423043661,570446350,22312215,8192267,5,2112,32009,32018,32026,32030,6,2503598091,6872784,1243115671,788870936,563498713,2982221662,8716,1,89,4,2149297997,4958451351,2359928795,3841217694,2048077,3,4032,16018,16025,6,1126968715,1540645399,2504115608,2159811161,1124780187,2720893022,1638478,2,2752,12823,1,617146456,8199182,2,11968,64011,5,507943049,229676823,442696857,357245466,1036421662,24577037,5,3904,128009,64013,192025,192027,4,753651661,350258510,731337232,1154224155,9231,2,88,94,7,645041152,1577286089,3020349837,1624660560,4452816151,4958149976,7436648094,24577040,3,3904,128009,64013,7,596100096,5659572171,431650829,269598231,1638574681,2860888218,6324926046,2457868,6,3008,6409,12813,38423,19224,38430,3,2027437259,829228439,884509019,990220,4,1856,2569,2576,7710,4,226745938,3180439,225050522,808126619,49153036,6,10688,256009,64016,192024,192025,192030,7,581099008,5349821067,1370157453,7420344345,3104533466,2051811483,3535975262,9219,1,91,7,244830464,3465674891,332038800,1363857874,1289447831,768508697,2382881374,49159176,7,10688,256009,64016,192024,576025,768027,576030,5,843247947,1378414231,3430895832,1931747545,3043345886,8194312,7,2112,32009,32018,64025,32026,64027,32030,7,1188673353,1138010765,554955536,290589906,705102297,3213370203,1238533278,49153160,7,10688,256009,64016,192024,576025,384027,192030,1,963957464,9221,4,88,89,91,94,7,105123904,6346801355,2066237970,1309276439,2066191641,3178907163,3351440990,2048273,5,2368,16013,16023,16024,32030,7,91190080,311893257,69826071,2673368216,1549410841,175511130,2830528926,2048082,4,4032,16018,16024,16030,4,190389065,567033998,1132757016,9453150,3,42457278448798,1185814953854494,1390921684633502,0,9,35622265417,165268263512,184190886494,10011022168,109488636766,52147463320,134710162903,252611896798,50737997336,0,11,7606104649,83683258968,18325369688,28009747294,36818248856,68428625054,3209471447,68126062040,65568081374,27253691928,5110638302,0,20,70202827337,108317921880,86788035161,158888538,120188883547,32124224094,21917070167,96034538328,108827112286,48126768024,157014135966,83408291287,92666582553,106683401755,16721102425,68953654875,104238073438,34871056030,15594776283,79076615902,0,16,26312450078,8187261513,7998480983,49088373336,137961026142,58485527373,159179551576,228314485598,173161845655,2971087888,103457334302,28878374040,30630946263,204391626264,228716619294,57839523417,0,15,59574981193,121162482264,37887095386,50450551390,7454987085,15998542679,2716910424,35410068318,2328757143,63311058392,3809941016,11460126297,83974448734,1896867547,19993822942,0,8,133562843981,205535097687,97126163288,337449202526,102197908952,5222692315,102494782942,6602827288,0,15,70551532105,6663184984,41688179422,2764702541,45934179150,38741173080,35453604702,13346817047,18962908312,26427000280,30051870232,30959478363,41867564638,46398158558,6773016478,0,20,19252658206,37694321225,150913368666,256617149144,11747046221,15033787216,250535416663,70410060632,230628246366,84121949083,22191547415,137353860249,200631661726,253405685207,455962097112,535357662686,72773482008,193546032667,419498391070,159246972830,0,13,89112916553,890012248,50534589261,47090733911,80683651928,86872060766,58396546520,22266496475,31676937752,26327098971,92361774686,26821605022,83945158366,0,16,4089676375,38418670285,299621806808,8442262352,19729728344,25381524313,14365700958,63145853851,33266050072,97271723038,34349561303,189592421848,31676937752,29839910430,153532937886,75221993182,0,20,58069701193,75624165975,48600674904,53765816921,40076374618,89603904094,96023552855,9495954266,59344118622,114792661915,5181465753,43429008542,59864790487,71448221144,185955821022,394622488,9178076697,79108646426,47322465822,49533765339,0,12,52082741848,84073828953,139696300638,16527143757,74478281624,107589268951,234996131288,339062941150,103610209816,254422079006,31961015902,210541291422,0,15,14166954569,3092931408,157843542872,77961192281,4196184926,17489220494,153925575575,53022954520,106507392030,172859643351,216810005976,316953183710,103610209816,204274939422,91200141214,0,18,11605901342,84719735369,149887320664,20205339225,463862842075,24985813854,5992187032,30747026903,134261949915,177357518361,138409960986,297777219099,49770620505,214487197275,23357662874,205982471838,45269456603,311953712862,0,27,14982164489,476983309,119971856,20115542039,10651627544,5203992602,25513828382,72470680142,51135148626,66665874010,17205781083,39283446477,16110818125,640189264,89383965527,44715336537,179067368286,62362137625,18548798490,74385155099,5992187032,22462014942,20767082009,106130589275,113784739422,156064544475,25856075486,0]
private theorem ok_2 : checkLeafNats false 21658 G_9 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,560589,0,4,149363074413067814810679,149362501469842304226418,76860193345936436544874,93372049789553561836979,18,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192025,192029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,134,4,70,89,91,93,153609,5,9152,25609,12813,38422,38431,1920033,7,83264,320008,64016,192027,192029,576030,384031,131,1,91,174,1,93,142,2,70,93,193,2,70,94,166,3,89,91,93,242,1,90,244,1,89,210,2,70,90,15440,4,1856,2569,2580,7705,23,1165062158,2944421917,151408671,9243640206,1601073744,1903161942,27555148377,13496115805,5484245599,9593951054,16481612630,10452521817,3080655761,4565877654,14957667231,14258975837,31825364381,2939893215,49922844253,1194825375,7131289437,17406838623,9263761311,1,49912512,41,49153152,5,10688,256009,64016,192025,192029,7,43662272,773125318,420462089,22197777,1312433881,92926749,567736351,24578304,3,3904,128009,64017,7,320661760,81540617,38693456,59304278,1171531801,582065883,708862621,49152065,5,10688,256009,64016,192025,192029,5,208692358,329266633,23276494,707566873,636342685,24578305,3,3904,128009,64013,6,250472262,97505417,48733777,253216274,108962265,585919135,24576066,3,3904,128009,64017,5,438735113,371356561,22597975,310114201,602718941,24577154,3,3904,128009,64013,2,482589005,101887135,24577155,3,32704,64008,64013,6,237470664,595203659,31662285,785041,129683998,56705119,24578308,3,32704,64008,64013,7,81638784,200946953,33063309,95726800,3192342,1237699993,491897819,49152068,5,68288,128008,64016,192025,192029,2,1449805,236202642,24576067,3,32704,64008,64017,5,209720264,395593871,119546774,112918233,62103967,24578309,3,32704,64008,64017,7,40542976,71259720,189297869,68109396,421025238,1441554841,364417755,19660870,7,22208,102409,12817,76823,38425,38429,76831,3,230149007,355486489,6076125,9837574,5,9152,25609,12813,38422,38431,5,144402571,423554134,671247001,357441245,377043167,8327,1,89,7,107516928,492842758,124820744,67146445,292043604,842958937,141908831,122880260,7,83264,320008,64016,192027,192029,576030,384031,6,206559243,69949327,10998804,132517462,222081819,210283039,98304133,7,35392,256008,64017,384022,960025,192029,384031,7,191293581,68362577,126700884,22736918,214457883,314343837,146717855,8455,1,90,7,103457728,434212233,122820561,53920406,905939097,488133851,359262045,14745861,6,9536,51208,12817,76826,38429,38431,4,302630281,10577357,354031963,571320989,24576264,3,3904,128009,64017,3,231658130,73425373,132810079,8713,1,89,3,690791122,198972950,200353375,983114,4,1856,2569,2580,7705,6,299068358,1794313,8346577,698648601,302458843,268874205,24583179,3,32704,64008,64013,5,284513289,187245837,145440018,751516061,62167518,9226,2,70,94,6,205346953,150927633,293247063,1055376537,671237533,42157535,9228,1,93,4,486623366,779372041,81394961,288668889,24577037,3,3904,128009,64013,7,187293824,1815004619,409705421,779848017,265897366,1175105753,132719323,19661065,7,22208,102409,12817,76823,38425,38429,76831,6,544997519,6159767,420975385,259786779,371494109,307420191,1973257,7,1856,23046,2569,2576,7705,15389,7711,1,45152415,49153033,5,10688,256009,64016,192025,192029,7,401596992,700289288,411205965,164768852,181500825,33478366,188452639,9219,1,91,5,405876168,368982733,431011281,945936537,19301914,10503,2,70,90,5,114131462,238897550,145928982,132369113,175077087,3556487,7,10694,11401,8208,31001,10714,17115,13917,2,118684825,989678301,9221,3,89,91,93,7,37409280,97765768,736667787,11381200,471300822,928170585,446445919,9830670,5,9152,25609,12813,38422,38431,1,539470237,98308617,7,35392,256008,64017,384022,960025,192029,384031,2,560006863,316114907,9830543,5,9152,25609,12813,38422,38431,5,135548553,600948558,204102615,119502297,81361631,9227,1,94,7,34616192,12390153,244420813,91319569,124430043,442004893,142725342,1843472,6,1088,1609,3213,9629,4830,9631,6,451264774,57686985,125733261,69862164,662887001,172264415,24576131,7,2496,96006,96008,32013,32020,96025,96031,3,7761216,183255517,190137759,24580106,7,2496,96006,96008,32013,32020,96025,96031,7,148092224,370034569,129647505,1298597145,627157787,31369437,13337439,9832720,5,9152,25609,12813,38422,38431,3,930257,27501522,33759380,8273,1,93,6,102808009,33750417,8603991,472372761,741013085,459457695,0,0,6,12929057353,49833394777,40543838813,28634371545,1233634905,4550825951,0,8,11235836639,7660889119,2547573841,3795301465,1081910365,6933755295,57599956441,37677549149,2,23228801,328371138,18,55708963229,11912839753,2228765261,5049573966,18207413134,16595149785,1180890193,23771415645,752120927,974517405,2349212957,456504727,15390234079,9582593627,6453167839,2559051613,25668405087,10247366623,0,8,5703352733,6632923741,7203672991,465609821,7497721311,27541042781,4006032991,2442823517,1,85261952,18,32458236489,6006538841,34737005149,8167490143,3304600413,20260160415,3525944401,1317856406,952321302,5683512605,11127252374,4439754205,15287416409,15767787101,9801782879,13568984799,14064465759,970233759,1,23602626,10,367321673,18009363421,2438460497,1779610713,17141360029,6245135833,3665294941,3385943647,18267154269,2626136031,2,28805955,88971265,12,5583622557,26475672137,42208449117,36910588889,768971807,21046563933,13407057369,1938724441,78504638045,3749762655,34837469021,10606720991,2,138092099,8343232,15,2055659913,9303642697,15341699673,8580260573,20115825375,50902979549,68371543193,11101005085,7106680281,22424749658,59206567517,12084352606,12735592159,18499557215,2168629215,1,386757698,16,21672915529,17134662222,17894253151,10203140941,60399489949,1164305311,330736721,6600066137,14730896477,9244628118,3888428447,15494624861,2529314461,6793647837,11139327837,17627006943,1,47445249,13,6263550557,17038570207,4271498062,6718624861,55699301529,22941172893,9288000918,3441489367,21224891869,18039084637,9311368927,29350647647,6567397343,2,57734785,111886978,12,4500177309,27372221001,24039686745,1738371677,8670061407,1459663773,356668497,19232454105,13069882969,11965650525,11688986335,10780235615,3,160666243,19625857,197957186,9,13680943689,37633643101,14073279327,7781118877,6682899929,5049312857,98460837469,53950392157,4112422879,2,140898945,21786818,9,19225170505,32491483741,10846696285,1224316061,15746823581,2162656671,2777462361,1046206047,982173533,2,169094211,70405568,15,48230167055,11142922783,21137744607,21244576605,15866254287,8716305494,1451308439,31582422429,19576382879,12887995993,137520322141,42679330399,10192783067,27639404253,31904106207,2,485670083,78758272,25,10348126217,4484050957,1781260306,1151938587,14929440797,2290946591,26662515277,12528607826,2077901399,29462590045,11215360606,407008080,10424664921,26610594653,11564311390,6599844756,16482690077,4904547423,12411245846,17741874777,17963398751,1273566878,33242031835,33633060575,2049267615,2,81170755,334964098]
private theorem ok_3 : checkLeafNats false 21658 G_11 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,646196,0,7,149373644641276952829047,69462799659034250868008,30433006531233838056694,55710062149591904935005,1815445724410088725555,149379263181454819540044,149375656695801867838486,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192025,192029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1536006,7,35392,256008,64017,384022,192025,192029,384031,30764,6,1856,2569,2576,7705,15389,7712,19209,5,1088,1609,3213,4829,4832,128033,5,2496,32008,32029,64030,32032,131,1,91,174,1,93,142,3,93,95,96,64065,4,2368,16013,16023,16031,166,3,89,91,93,244,1,89,768082,5,31296,64017,64020,192023,192031,15440,4,1856,2569,2580,7705,15370,4,1856,2569,2580,7709,384017,6,2496,96008,32013,32020,96025,96032,22,8977698845,10793390601,3412559,17413919321,9475072605,5479527008,1285845904,10386187158,19488555936,953635929,9661576285,6477383062,9452721568,5040920025,187188701,2458089049,1221621341,5207570016,1825453917,4625540960,6104508383,9273792480,1,17853824,41,49153152,5,10688,256009,64016,192025,192029,5,94388881,1562710745,280552029,65366239,616033696,24578304,3,3904,128009,64017,7,69843977,1933297808,1977099345,458009622,1040496345,1339812509,56048352,49152065,5,10688,256009,64016,192025,192029,6,34491977,17797073,908375513,473396189,85274975,317489376,24578305,3,3904,128009,64013,4,58667977,211872850,196620631,456013984,24576066,3,3904,128009,64017,6,4190857,272044369,820696791,213635929,124851741,141509407,24577154,3,3904,128009,64013,3,391697613,13955284,326389600,24577155,3,32704,64008,64013,4,4492480,373098760,323162127,304744663,24578308,3,32704,64008,64013,7,86934272,268773768,24781456,137240150,903150297,58960413,166381727,49152068,5,68288,128008,64016,192025,192029,3,155253963,104560407,282585565,24576067,3,32704,64008,64017,7,12957120,230696264,19812177,12100372,55056534,288750941,91611487,24578309,3,32704,64008,64017,7,8317824,93235400,1180995595,110994641,40281879,1161865241,831916443,4096070,5,3904,16009,32023,16029,16032,2,319910095,422737497,1235974,5,1088,1609,3213,4829,4832,5,100098454,265862937,658540125,32525663,327768544,49152071,5,31296,64017,64020,192023,192031,4,56720205,270771730,83278935,10719006,8328,1,89,7,161120000,146453577,19550608,181838105,307086621,306386975,407832928,8192260,5,2496,32008,32029,64030,32032,6,171299533,277028818,100891924,127985559,278796699,237311837,8192133,5,2496,32008,64025,32029,32032,2,644191759,18145748,2744584,7,264,4561,20695,7835,8605,5086,4319,7,186133001,810655760,892883281,208274073,15469661,305435871,130949408,12288261,7,4544,56008,32017,48023,72029,48030,24032,2,47440857,418742173,24576265,3,3904,128009,64017,5,38842769,224797588,314587158,49619037,36731295,8714,1,89,3,365395401,38839441,39767831,983115,4,1856,2569,2580,7705,5,558846856,16789463,373745369,134371421,267692383,24583180,3,32704,64008,64013,6,236582669,152368910,25970832,62637591,292271197,40531616,4097035,4,2368,16013,16023,16031,6,973006729,34442385,291242777,763756509,54138015,388026400,9229,1,93,4,437085129,375848921,570743133,232597920,24577038,3,3904,128009,64013,7,264065408,752209672,124348625,180278612,403804823,195151775,10486560,4096266,5,3904,16009,32023,16029,16032,5,51995208,199061195,547408783,38257495,30390496,49153034,5,10688,256009,64016,192025,192029,7,494894144,439731080,411898125,298280020,562136477,143404574,401237856,9219,1,91,6,410294536,175632973,138495953,130206039,483607065,36036640,49154312,5,31296,64017,64020,192023,192031,6,199690185,435036302,309702553,790534877,198988639,316040992,32769160,6,21824,64016,128023,64025,64029,128031,2,122940377,268292381,9221,3,89,91,93,7,34814464,377887048,143965648,191143382,350495705,304198685,630466592,8196618,5,2496,32008,64025,32029,32032,4,139870799,249252948,12283030,206220893,1228943,5,1088,1609,3213,4829,4832,3,254662729,607036942,11519008,9228,1,94,7,132608,139724424,16776845,52071247,198850455,108237854,151780447,8464,3,93,94,96,6,12699465,450302542,151352025,158122461,205271967,412547488,8273,1,93,4,646740297,19823182,25303449,561435677,8274,1,89,2,56233937,50509725,12307,1,93,5,723533641,48554830,1198668377,1239165661,507437152,24576131,6,2496,96008,32013,32020,96025,96032,4,7064896,661006475,130401117,233503456,24580107,6,2496,96008,32013,32020,96025,96032,7,107985344,75685256,100097553,668300695,157305561,328853341,242086047,2,190634567009885,78959191304029,0,7,35146887769,20298449501,40331277785,21107893725,5289588313,15202870877,105957216,4,198873921,43370048,150691202,43372483,10,10884309591,5847798813,5917381719,19512534487,18383971805,3914294873,2714687071,21071992669,12068259680,4954933216,3,96238401,24884800,799171714,9,20980707869,4579447383,12472231197,9358886301,452925017,2641102432,19079964512,4113659872,12344916000,4,224612033,121754880,420202626,193447107,7,5923168857,6672467415,9689372121,288867805,17222944605,5528725344,1429538784,1,46352192,11,40620659289,14335898205,65726943968,9605608605,22590739869,3802142169,23910131293,25029949024,18629121888,672737184,17472477152,4,576568897,136708544,189824322,186703555,9,3326194205,682414624,7736423392,12495926365,15103022233,26291971488,5495174617,10303158109,21489911647,5,382649601,23440964,11479429,309832066,250025667,10,4941333085,1412739936,7581471833,6446756957,9761711520,6021203417,19539604957,17978349149,7073453917,16083732319,4,564948801,15353413,66524738,268141443,16,19679466057,10023203415,54040760921,417915485,146956896,6045320285,45383251097,47482602656,17859560733,7913596320,2280109527,20948719065,40414000733,1665398623,14220183392,2201954272,3,352580545,356658050,44311683,11,12461269533,5730296409,62239584,174711840,1706828893,18510239136,10169480669,24882853465,35284624989,3173365599,6382209056,3,650926337,207605314,232083587,10,2100470301,8576304217,23866856601,14480540957,8836527392,4361102807,22439024093,1162012510,32364664672,2638346272,3,119738113,320328962,835878339,13,15183401501,18344784457,45081338457,30954140381,1099871200,2918016087,13871809821,4636280224,28855891545,16528287325,11126408928,25743284063,3490342880,3,713059585,91767428,17127043,6,7745938013,2547848032,1170269213,7738455641,33232815709,3995437088,4,110317249,100164998,44663618,248270019,8,14196138569,32954106717,4046394461,2556667357,15902307929,14793717344,14999123808,1834821600,4,428490753,5149248,48336386,778429955,12,105253392925,36728295968,10985333469,5511844689,15901111264,10857530454,20625368349,7979525536,54048048733,9646618208,21200164703,13486413792,4,479799361,37300164,323871170,930021443,24,5419831305,4859449357,1086484496,201748497,6115295261,375726110,14255317536,37228298834,39278936665,55475139293,624137037,2992313172,1944732511,2223576095,380617760,9082930452,35163661597,2732729630,803259871,5977740893,1155716702,29725488991,24959084512,15862028320,4,779745409,64986884,16218309,118717699]
private theorem ok_4 : checkLeafNats false 21658 G_13 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,187752,133182,314762,4,120297307399425945828425,123171216450335932415028,8325178961990819310607,125238584852398717477968,20,128001,2,11968,64011,128018,2,11968,64015,128036,4,11968,64011,64025,64029,128108,5,2112,32009,32014,32025,32029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,128006,4,11968,64015,64029,64033,128044,6,2112,64007,32009,32014,32025,32029,384009,4,3904,192007,128009,64013,153612,7,5696,153607,102409,12817,38425,38429,76833,128033,4,5696,128011,64023,64029,256003,7,5696,192011,64015,64020,128023,256029,128033,174,1,93,384014,6,3904,192007,128009,64017,192029,192033,128038,6,5696,64011,64015,64023,128029,64033,51314,7,1856,12811,12815,12820,51223,51229,25633,244,1,89,15440,4,1856,2569,2580,7705,197,1,97,133,2,71,97,19,1223737377,15926821319,5126091209,20646683085,8202469857,17686688465,29751231197,29705220833,5308031833,3550417761,1293906849,27578180559,9089090519,2057995229,13246342231,21599491543,26893301217,35062429277,19668903521,2,19780672,25424385,43,8193152,5,2112,32009,32014,32025,32029,5,1565720455,873068361,1031831321,766756701,375506209,24578304,3,3904,128009,64017,5,28360064,3039252363,1144461713,269530135,1877967709,8192065,5,2112,32009,32014,32025,32029,6,802429511,925781129,615033806,483025492,130465495,488348313,24578305,3,3904,128009,64013,7,162816960,1681673675,209002253,36708881,1500669015,550660637,155672865,24576066,3,3904,128009,64017,4,137191113,91762961,318460439,375315933,8193155,2,11968,64011,5,650387143,227133967,116860825,277407325,287518241,8194308,2,11968,64011,7,117887680,340078473,201756109,246385873,81568919,377136601,145564769,8192068,4,11968,64011,64025,64029,5,446592839,76647371,867993687,428383453,439974753,8192067,2,11968,64015,7,60028288,1198361099,837341071,37347988,1843412823,287881885,353765345,8194309,2,11968,64015,7,62562880,1389550023,1553306510,450797073,459879828,230090135,749576345,8192070,4,1856,64007,64009,64023,2,253870685,17793953,24583174,4,3904,192007,128009,64013,2,191986375,29157533,24576071,6,31296,64017,64020,192023,192029,192033,4,583256587,31489879,1230822109,352276385,8328,1,89,7,87645760,85522825,217994193,535426263,211807001,477931357,669889953,8192260,4,5696,128011,64023,64029,7,75839168,329912647,1162001547,295759633,432959769,1458234205,628148833,8325,2,71,89,5,251191047,420321355,91232269,137510228,685652445,3276873,7,1856,12811,12815,12820,51223,51229,25633,2,16516317,274733729,3277064,7,1856,12811,12815,12820,51223,51229,25633,7,45129536,1602088843,679334097,1051870167,308025241,637736477,1087315425,8192261,5,5696,64011,64015,64023,64029,4,297122123,349006479,106314900,873624477,24576266,3,3904,128009,64017,2,724621897,1744047385,8715,1,89,5,383092487,474067727,227307993,74745949,475001313,983116,4,1856,2569,2580,7705,3,265163911,149912146,129197213,1638477,2,2752,12823,7,77041472,247747401,218336077,168730004,1262808343,1079040093,613208993,8199181,2,11968,64011,5,1587718983,37615177,15621849,201233693,496872353,24577036,6,31296,64013,64020,192023,192029,192033,4,241659849,71893265,357184530,386047649,24577038,3,3904,128009,64013,4,1135695751,672664983,1150636381,939103393,8192267,4,1856,64007,64009,64023,4,836548043,865118351,602415575,8868893,8193035,5,2112,32009,32014,32025,32029,7,259737152,769236491,827163663,76130132,1061036119,509995933,325142753,16385027,7,5696,192011,64015,64020,128023,256029,128033,4,8969671,132696729,127285917,496575521,24578312,6,31296,64017,64020,192023,192029,192033,6,780061703,167817293,128935054,524995031,1528932957,1104704033,8193029,6,5696,64011,64015,64023,128029,64033,3,194894471,370263945,362442766,24576271,4,3904,192007,128009,64013,6,138072135,534652937,133030222,71045209,208733661,566273633,12811,2,71,89,4,373612815,428472215,267669597,284865825,24576144,4,3904,192007,128009,64013,5,110349831,341422985,232141901,596317070,385561505,4916237,7,2496,38411,12813,12820,76823,76829,38433,5,158193095,22898765,356404887,125335325,104346529,8273,1,93,4,22846281,448372697,390637213,298982433,12289170,6,22592,96007,64009,32013,96023,96029,2,411879453,288132833,8196627,5,5696,64011,64015,64023,64029,3,1141622855,515779479,911887901,3277331,7,1856,12811,12815,12820,51223,51229,25633,4,187521355,206078543,1862374295,1269142433,8192530,5,5696,64011,64015,64023,64029,1,370809821,24577042,5,31296,64013,64020,192023,384029,1,463695179,8192147,4,1856,64007,64009,64023,7,68862400,1371050631,804179214,2817787218,871788057,1710031389,858116385,24578067,3,3904,128009,64017,6,173508224,54291917,543643919,1053996631,1516877785,562706017,4,200947977392605,11311091049949,141380553418333,161496616699741,0,9,36964102729,29822902871,22917087837,20309746529,8957338525,518976417,48350414297,103614940641,37706860125,2,180620290,17269952,8,46732669533,11685610209,46396629857,16125740125,44895622429,65240893277,157608523617,8323885153,2,261560002,32379584,7,623469409,12208661463,318387169,1370182941,5414929697,62537323991,37387519581,2,135837442,186192192,8,10594468317,17415242209,2126304353,42568173017,20650300897,47869412957,27642787677,7364491105,0,9,773186135,65588793949,36826378849,648368993,82681332641,29308245079,14046999645,34102548061,61795317601,2,111173122,198230784,19,5302480925,7635918881,10187551188,44420964823,13592592861,80958112459,193632060111,132439741143,154815828705,10205057885,32376869839,39659303892,176655414231,152992023517,43447747681,41248097751,10448012769,30107797089,6356911969,0,18,5201805321,50366136786,140888392151,47563026913,18536546889,31606551117,41610207828,65846510167,53144257117,27594957661,34187518817,42197328801,23325377625,11365274909,6677374241,103040951777,18850526809,21029054045,1,199238466,13,1756135457,9381728727,9338380897,24351323041,16643585113,9023607901,11871950301,16538052065,6017431129,58665981537,17089541981,65663567713,6026197089,2,94739906,20329411,14,2465784393,42131874397,25887425121,1142014817,14900482977,24763278423,18298848349,20689896733,10499543,46717167065,141413066205,44975867361,39066371933,55554803553,1,294661762,16,142133543371,58941936079,2460897748,33594790359,23783977437,13732340193,4765180619,60198978255,12224398039,39876465377,1233331021,79151154135,3382441053,11921659165,13727815261,15791929185,1,149792450,18,614429,122262925775,46287352276,56957878743,140932833757,29811315169,7650935641,90759009231,115281925079,74182587357,151387812833,4809352279,1276179553,2373891361,29793261149,4612806493,8195577697,23039010913,2,165133312,57679809,10,59070050763,36072313437,37913437021,26319291233,5738521761,7387432221,9899775265,41876628957,21634852321,1703458913,2,113553474,28907200,21,15364677661,827240481,60747547083,35304706511,25002230225,65560891863,26294276577,5420999265,86315512523,204576973519,98649739991,15093924701,57013338977,101580436439,6133699863,16506955037,23613629729,21472802269,2445637213,70669411937,5605730401,1,185023618,12,90959135179,574288340,7946523229,48258339553,14145172313,2153726877,3527631823,38690604001,6360524381,12144510561,29324568417,21407361121,1,5720514,15,60762894795,117454225871,109605990871,40206590433,2522849865,31216317017,41503257181,4741088097,18374042593,4275369049,3312920025,8148964829,40607262177,23864448605,50839553633,1,87730307]
private theorem ok_5 : checkLeafNats false 21658 G_15 L_5 = true := by decide +kernel
private def L_6 : List Nat := [100000,0,66050,0,8,149377755089124184298635,89112777131664997401849,75728351576103410206046,69803376084082854446479,149355418454396496082099,84299945068982437987614,1815012815243634744374,149373929285294792399912,17,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192032,192034,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768006,6,20416,64008,64017,384022,192025,192032,30764,5,1856,2569,2576,7709,7714,192009,6,8384,16009,48013,16020,48029,48034,30732,6,1856,15366,2569,2576,7709,7714,19203,6,2312,7499,717,3220,4829,4832,174,1,93,142,2,70,93,128038,4,2496,32008,32029,32032,76914,6,1216,6408,12820,38423,19229,19232,244,1,89,15440,4,1856,2569,2580,7705,24,779382813,218222624,267386914,1075143062,117039625,237261391,485339734,1468600921,1104278114,803652320,551478105,503460704,197411793,136479769,168064087,445654109,698926176,18003357,327640537,1599378912,834655837,859223904,484112418,29276322,2,4975872,6757441,39,49153152,5,10688,256009,64016,192032,192034,6,17813318,79158153,5590417,75062297,37719584,94536802,24578304,3,3904,128009,64017,7,34671296,4213769,28362065,14551959,137433753,147824669,16792864,49152065,5,10688,256009,64016,192032,192034,7,2766016,37509769,9631376,16885142,21662809,11413536,40610274,24578305,3,3904,128009,64013,7,1260864,8525641,19764813,10710100,6327063,37965657,17378082,24576066,3,3904,128009,64017,4,17989713,8845725,28606496,23984866,24577154,3,3904,128009,64013,4,42094797,8475598,5352087,20223010,24577155,3,32704,64008,64013,3,63138248,12508953,9534688,24578308,3,32704,64008,64013,7,11187968,42361867,59069263,191888,14341974,89432729,16608096,49152068,5,68288,128008,64016,192025,192029,4,4156043,2500941,10764823,4166370,24576067,3,32704,64008,64017,6,35185480,16851531,26025743,10357206,22835097,4150946,24578309,3,32704,64008,64017,7,14392640,33703560,6113483,11535248,9871958,15082457,5945184,6144070,7,4608,24009,8013,8020,48023,24029,24034,4,2071112,27076239,4958361,5040992,12295174,6,8384,16009,48013,16020,48029,48034,2,16153817,39668514,49152071,6,36416,64009,64017,128020,192025,192032,2,4628555,10138836,8328,1,89,7,7118720,24030150,58851528,9555789,16138900,26832790,50584800,24576260,5,10688,128008,128013,192023,192029,7,1874432,18078665,33149261,3911761,7098006,42857245,4048032,8192133,4,2496,32008,32025,32034,3,5852237,26430045,15749026,4915273,6,1216,6408,12820,38423,19229,19232,1,5968793,4915464,6,1216,6408,12820,38423,19229,19232,7,7987520,87379342,18619281,16649879,32078041,33872669,21736992,6144261,5,3392,32008,16020,48023,48029,3,9452305,4114845,25308704,8714,1,89,1,3928157,983115,4,1856,2569,2580,7705,5,12800134,9385174,10418393,33394400,20814434,1638476,2,2752,12823,6,4242955,3771663,2230676,5625751,30366745,16698208,24583180,3,32704,64008,64013,6,23045961,44073421,19624846,4488151,48549021,13416992,12289035,6,8384,16009,48013,16020,48025,48032,6,39483657,26678609,87852311,21642397,58320352,40516386,24577037,3,3904,128009,64013,7,23814592,136078347,101713295,40102806,133657,4846176,22583138,6144266,7,4608,24009,8013,8020,48023,24029,24034,4,1091656,29002251,92908175,13618594,49153034,5,10688,256009,64016,192032,192034,7,39218496,86725192,23525005,31190484,65167639,7471581,800160,1229827,6,2312,7499,717,3220,4829,4832,3,22178504,22948567,5282400,49154312,6,36416,64009,64017,128020,192025,192032,7,1840320,19794825,7113041,5709716,31073430,4660701,14764194,1967240,5,1856,2569,2576,7705,7712,3,2251417,24655648,43043554,8193029,4,2496,32008,32029,32032,5,5911432,55151051,6322269,17560992,16010850,12288270,6,8384,16009,48013,16020,48029,48034,2,600848,260630,8196618,4,2496,32008,32025,32034,1,38149007,12288143,6,8384,16009,48013,16020,48029,48034,3,58913417,31624343,3640098,492556,6,64,648,2573,3863,1949,1952,4,17430927,563537,13676886,31639074,8272,1,93,4,32176713,17292185,54271645,10596770,1228931,6,2312,7499,717,3220,4825,4834,5,51694283,12499661,5568148,4533398,17418137,1232907,6,2312,7499,717,3220,4825,4834,7,20325248,32580431,29121233,3188695,38823193,47652576,23022946,0,0,6,735736802,764408989,3173131737,315737568,537699933,42919776,4,8374850,32708163,20189764,82309701,11,228413853,72913442,1180996578,298849369,1935889881,1568380384,499738205,759662176,451946082,106653536,69122082,4,2167618,15376710,42238785,184959045,12,282755485,2735055581,526263010,5892629469,705506,130712861,2898601373,2338887138,864433760,1015711586,236693536,53827746,4,1305730,3351681,40266307,11312260,8,182034845,465806050,3029890521,583132642,1148343901,1894684509,378439520,1100245026,3,4554951,42647617,9471428,15,367202722,80405021,998896215,41112160,3041264349,102327136,3524395997,31650897,200705108,2787034272,198050,1471026653,537491037,656754528,1204803618,4,1489921,32196675,16833924,208939333,12,35148322,2932433625,3794866914,8979289,848581597,1989067746,40924253,1502074329,1587967581,2133428061,543127394,1346066466,5,14129858,7729414,3847105,14448387,9531908,12,739045789,401154653,1140753113,1921102562,645391200,4811662306,1097856157,246990112,479524320,3674740317,2867976032,908523682,4,60454018,6939910,177287,9149124,15,2996072861,318767520,2449994313,410325585,2732839506,540865111,2812133986,503837538,596997088,314545245,3487634594,1135904226,1203848797,3090999138,1785186466,3,7504384,19088769,8537476,16,83787805,18326045,604168738,243094089,572498514,982438621,1247691490,2169128029,175404178,310740381,574412249,28956128,4728817245,739407712,746637344,33138722,3,52853442,18610691,16343364,10,2046735074,415171417,576611168,21934993,132096994,708629657,1463035040,1856398809,4909246045,103245986,3,46698562,20615302,204163,8,2285138521,8728900317,533136281,3762734045,3262363037,5027108445,928589410,19744802,4,59072706,12691079,3027715,58345797,8,1143644573,76644957,1868100322,150221917,1306027165,1840293469,579122784,1182754848,4,5069127,14672001,9220675,7019076,13,152019357,6895743709,937829090,526558048,934548445,2098693280,867141021,322971097,1477989856,3127547485,207320674,859047776,320038946,4,52641218,3225415,14241731,12585156,10,13651317469,3182531298,8918877149,1505993698,1537778848,4496831901,1230857689,6803568221,1764669280,1850341410,3,36595906,11823110,37758467,23,646262793,344129549,402915342,31584279,974577693,102563874,962245024,918229579,3192115799,348619357,8615690973,577119053,31798096,1362953056,1825158033,2000544660,760411152,1559528473,986125408,1370789280,1487783385,3234948701,1624086562,4,36030146,15873862,28136579,10186885]
private theorem ok_6 : checkLeafNats false 21658 G_17 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,10499,486851,0,4,118007929550750511672376,118153666034091227495488,115720641371632477060126,117121477028758621695041,24,128001,2,11968,64011,1024018,7,85824,384007,64020,128023,192033,128034,320035,768036,6,58304,256007,64016,320025,192029,128034,768108,5,10688,256009,64016,192025,192029,768090,5,10688,256009,64020,192033,192035,384073,3,3904,128009,64013,144006,7,10752,48007,8013,8016,48029,24034,72035,768044,6,10688,384007,256009,64016,192025,192029,384009,4,3904,192007,128009,64013,384012,5,10688,384007,256009,64016,192035,131,2,71,98,174,1,93,384014,6,3904,192007,128009,64013,192029,192035,166,4,71,89,93,98,242,3,89,97,98,244,1,89,15440,4,1856,2569,2580,7705,19265,5,1088,1609,3213,4825,4834,15428,4,1856,2569,2576,7715,768026,6,10688,384007,256009,64020,192033,192035,150,2,71,99,214,1,99,96097,6,448,16011,16016,32023,16033,32034,96033,7,448,48007,16011,16016,32023,16033,32034,22,9755807773,822210595,24779600333,3660108242,5174854100,54911050199,62495166941,47294329315,15991210589,11208360547,9400128225,22644900697,9999741789,1501594905,1938076957,39940851159,5301749217,32940594659,55328941661,36111980385,9375086691,468183267,2,83930432,6523073,47,49153152,5,10688,256009,64016,192025,192029,6,1293081863,925555657,1003963161,312216989,368773665,26778147,49154304,5,10688,256009,64020,192033,192035,7,403645376,28378121,36590736,331207383,530549017,540301917,457702945,49152065,5,10688,256009,64016,192025,192029,3,577891465,673636189,51777249,24578305,3,3904,128009,64013,5,35358281,4977042,176715415,281493913,32144161,49152066,5,10688,256009,64020,192033,192035,5,118085577,73968599,689376093,35219169,415569059,24577154,3,3904,128009,64013,2,439310409,48362775,8193155,2,11968,64011,7,54799744,164454535,354886861,32715412,619164253,6169442,455889763,8194308,2,11968,64011,7,125843584,308310215,197953609,37361488,209962073,328876125,88063011,49152068,6,58304,256007,64016,320025,192029,128034,3,195755415,63210145,20563235,65536067,7,85824,384007,64020,128023,192033,128034,320035,4,432735047,9721687,80460129,40351971,65538309,7,85824,384007,64020,128023,192033,128034,320035,6,1615013191,870106697,181920781,474953166,191794909,561701283,24576070,5,3904,128009,64013,192025,192033,3,210092489,109053273,93215649,24583174,4,3904,192007,128009,64013,1,751534919,7372871,7,8768,6409,6420,19223,19233,19234,38435,2,201940321,429281315,8328,1,89,7,172992320,190399879,792491851,357862797,57883860,768374681,447846691,6144260,7,448,48007,16011,16016,32023,16033,32034,5,369137095,470852683,116029581,27245652,581778595,8325,2,71,89,7,1215849355,129049997,13012880,402891991,713182877,345333409,70156002,8265,3,89,97,98,3,346946967,176793245,2691683,8456,3,89,97,98,7,137166656,153138185,214743184,308778452,1414938201,113467554,364634787,8453,4,71,89,97,98,7,12568960,1526076747,553628759,1242958045,537577697,457773858,156048995,8714,1,89,6,215371015,1319186315,184233687,688040093,241646049,629121763,983115,4,1856,2569,2580,7705,5,442478151,980776971,460356695,121309145,349398237,1638476,2,2752,12823,4,279756615,84299273,46130401,302650787,8199180,2,11968,64011,5,27058889,216747534,536734615,846374173,582939171,1229835,5,1088,1609,3213,4825,4834,7,79232768,1174725703,1244520201,17515920,620256537,633556509,250881251,24577037,3,3904,128009,64013,7,10842560,1650159303,1555970059,152365652,430705303,658604834,381551971,24576266,5,3904,128009,64013,192025,192033,7,1224030023,123387147,90354196,146482583,723734681,383658274,111516259,49153034,5,10688,256009,64016,192025,192029,7,295133952,213500743,934713611,3940816,73939860,391725977,246676387,9219,2,71,98,6,518997895,1660191435,1596034775,532310749,180968225,814787299,7375112,7,8768,6409,6420,19223,19233,19234,38435,3,46367943,553501405,419627235,1967240,6,1856,2569,2576,15385,7709,7714,2,743818525,778555683,9221,4,71,89,93,98,4,961173447,196539273,225911437,759007246,24576270,4,3904,192007,128009,64013,3,46109769,389568663,182719715,12810,2,71,89,5,527320331,674253911,2943517,293329825,911904739,24576143,4,3904,192007,128009,64013,3,9731149,41448142,201166800,6145036,6,448,16011,16016,32023,16033,32034,5,698173515,141100301,387463127,207589341,254604131,8272,1,93,3,36342537,2776782,603690521,8465,1,97,4,197354903,113823897,697326301,586976419,8274,1,97,2,94963607,13615331,1229959,5,1088,1609,3213,4825,4834,5,1044979659,30942484,134814359,142001245,212837539,6144275,6,448,16011,16016,32023,16033,32034,3,463667979,274450263,246717857,24578314,5,10688,192007,256009,64020,192025,2,8851799,288268067,6144532,6,448,16011,16016,32023,16033,32034,2,79702025,8015715,983125,4,1856,2569,2576,7713,2,45226759,339328974,8726,2,71,99,2,1196425,41724370,12823,2,71,99,2,125340169,171931794,24578068,3,3904,128009,64013,5,1017326343,741149129,255307533,907331602,558985753,2,204358789101411,161405970823395,0,13,21089788489,34533077591,59726328413,12093387619,8878470039,4277470109,7030166681,28152976857,18836874723,28891014749,16119293539,33349207901,10430494947,1,71802946,12,8284222045,11620053603,64331855319,1807717849,42881373661,52950242787,19975825245,48113157985,49213638499,24582547553,52166174819,39310293219,1,32922432,4,3610178595,12436166105,22934427107,19164624477,0,7,8491237859,28198077021,981726051,28234917027,55431788125,26718709597,3517335779,1,89111168,13,4963791331,7024009801,44521878103,62458446429,38047830627,1068610717,18967119319,13433066973,32975169377,27842258787,20522297441,50486683747,17561753827,1,28046144,19,11922751523,22986883531,8060850644,14418850263,51319710173,3583177185,101589467851,7855428311,99613532893,7477338967,28902232931,3104052247,13364814877,5783729185,1599034403,13089002973,34278819677,77085919075,21744023651,0,19,54545314265,3856134729,2780844621,5029057106,58406523479,80277889629,28857635427,6091936589,10663854947,26984113042,13169271703,11512882333,852469027,21077657053,8231433699,21555709529,1338685025,6913570657,7014422371,0,16,66242892253,12190306889,54053655137,34211431011,5339419491,16829440919,3665364003,9341781273,9855907287,80408110553,101920986589,11833030237,40687335011,7882008413,7104800867,4024481955,1,112662464,16,33269580361,2764472925,40992219875,21234344855,2806514973,5755925975,24733361625,24024630749,34980292067,57004885597,24320054883,6735923041,14462359395,2064103521,13038684323,14411319523,1,88119874,18,8189505565,53984317901,12725797332,20479472099,94381417163,2232386256,131227820759,287338738397,31702582093,69090997091,11915985812,16333902877,1780770083,29002397143,9836570073,42127439325,65742706529,18948953954,0,13,1075576867,264134599115,30040334807,119254061533,17638773341,121672385251,15516046627,64013403609,29291869789,60630799971,21380495201,78672770915,5086771299,2,159706496,31430402,5,69787955805,4217909859,1269654371,9404724259,31696057949,1,5441728,18,101049340363,1036902868,68922655191,73097482717,25344029153,41629970915,74178929355,100269458141,35450450787,4268745763,5658285337,9583998237,10959062487,37832246749,2023343585,67648137053,31880353635,21213837411,0,15,186681663947,40809591255,90300781021,47761428963,6218523229,9272869591,69108282083,11643540313,6314763101,25491092637,10094376227,26984158681,67164997213,24658081379,4166572129,1,247912450,10,40200016471,18767967069,17895539555,5713974173,5632869283,51290838179,43530557017,13078791773,16010942049,24627836771,1,99435587]
private theorem ok_7 : checkLeafNats false 21658 G_19 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,106088,180994,126061,8,32557746273955521698968,66896846523529309504749,27503062589644338152565,59842131292063916074235,103390686313681443454035,123016869084361814553685,1795905400043054109820,1795979762101291412600,20,128001,2,11968,64011,128018,2,11968,64015,128036,4,11968,64011,64025,64029,128108,5,2112,32009,32014,32025,32029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,19206,7,1088,1609,3217,4825,9629,4834,9636,128044,7,2112,32009,32014,32025,32029,64033,64036,768009,6,10688,256009,64020,192033,192035,384036,153612,7,5696,102409,12817,38425,38429,76833,153636,256003,5,3904,128011,64015,64029,64034,174,1,93,384014,5,3904,128009,64017,192029,192036,256038,6,3904,128011,64015,128025,192029,64034,256114,5,7488,64015,128023,64029,64034,15440,4,1856,2569,2580,7705,19282,5,1088,1609,3217,4825,4834,244,1,89,133,1,100,112106,7,4928,32009,32023,48029,16033,40034,8035,20,7330222116,34495308375,19008045661,55784907364,18418311897,1646510941,6363714461,3335603153,384488409,856290274,6867211364,25481389529,8995133021,2779969122,9714898532,8798713697,1753716580,1563248738,1812211812,19443337508,2,175845760,331794049,46,8193152,5,2112,32009,32014,32025,32029,6,968056137,1340540761,289133725,355288737,329184163,808936292,24578304,3,3904,128009,64017,7,167118784,1211734415,420371225,629274845,170505570,142146787,77931236,8192065,5,2112,32009,32014,32025,32029,7,7390400,961519561,20536653,351547090,480667993,887855137,1345855652,24578305,3,3904,128009,64013,7,38757440,1083846091,112564433,221649428,808340953,126582819,975912740,24576066,3,3904,128009,64017,4,176758289,63412119,488484313,53439389,24577154,3,3904,128009,64013,3,361076873,282810510,503033571,8193155,2,11968,64011,6,351737739,545097103,679138327,382377821,70285985,1227316388,8194308,2,11968,64011,7,129153216,104805641,100909709,137270356,78725785,428135329,204908260,8192068,4,11968,64011,64025,64029,5,99799063,205070425,96271261,59781410,610584932,8192067,2,11968,64015,7,10023936,726498699,654134735,906817945,640324829,286818978,486864611,8194309,2,11968,64015,7,177727552,613174219,89639694,34739476,242492185,19420386,372330148,49152070,6,10688,256009,64020,384025,192033,192035,3,131581085,123739297,142390883,49159174,6,10688,256009,64020,192033,192035,384036,3,16566801,37016925,84582948,1228871,5,1088,1609,3217,4825,4834,4,4626061,140725842,78018461,179947874,8328,1,89,7,115778048,5570505,41545681,232289047,8978141,196421538,108323299,8192260,4,5696,128011,64023,64029,7,33689280,165612879,921799769,691934109,364193378,187824099,282625700,8325,3,89,97,100,2,190302999,238762845,16384073,5,7488,64015,128023,64029,64034,1,15577565,16384264,5,7488,64015,128023,64029,64034,7,42108928,268043979,390556431,517528535,104117725,249067362,132194915,8192261,5,5696,64011,64015,64023,64029,5,600140559,208102679,190771805,49065569,115098084,8714,1,89,5,303260239,71202199,290126425,263493794,97656676,983115,4,1856,2569,2580,7705,3,66907473,223899993,168472989,1638476,2,2752,12823,6,94316672,154333195,283995983,249773591,104336674,194318884,8199180,2,11968,64011,4,231367369,101534617,193691171,533886180,1229835,5,1088,1609,3213,4825,4834,4,304948361,163627933,155705249,212366628,24577037,3,3904,128009,64013,6,60665856,757285209,859453921,581391394,67972067,525568100,49152266,6,10688,256009,64020,384025,192033,192035,6,321474187,920213263,510718999,89812637,40742370,651198308,8193034,5,2112,32009,32014,32025,32029,7,160418176,284330701,266374609,1183938393,1707271457,935522018,1055093348,16385027,5,3904,128011,64015,64029,64034,6,171965387,116392975,297506711,14082525,11634402,131284772,1231112,5,1088,1609,3217,4825,4834,7,8154688,394007561,23474577,557217881,623589341,330961185,722167332,4097160,5,4032,16014,32025,16029,16034,2,67601689,178632221,16385029,6,3904,128011,64015,128025,192029,64034,6,313534665,96139225,38408925,82351201,123475811,477230628,49152270,6,10688,256009,64020,192033,192035,384036,5,4052945,174531417,211927517,13258722,112867876,12810,3,89,97,100,2,82186831,6564450,9228,3,89,98,99,5,164047625,237512279,7516441,380094749,53063715,8271,1,93,3,6020105,269806681,318932573,8464,1,99,4,260509321,2201373,123963043,43770212,49152145,6,10688,256009,64020,192033,192035,384036,4,155874761,150934158,15855065,230180452,6145170,7,10944,32009,8014,32023,24029,8034,16035,5,213369101,73694478,193694749,90684642,82053668,990226,4,1856,2569,2580,7709,1,312878564,7169042,7,4928,32009,32023,48029,16033,40034,8035,2,274526429,40593186,16384530,5,7488,64015,128023,64029,64034,6,2380864,158002185,32689997,590792151,382887513,298362274,49152146,6,10688,256009,64020,384025,192033,192035,4,47587712,555201289,43702734,263034969,8196626,5,5696,64011,64015,64023,64029,4,11112081,791029401,579132769,179393508,9235,1,100,2,50864721,171773348,24578066,3,3904,128009,64017,7,78978112,311904457,666154969,564258845,91143202,16794531,414396836,4,172149760263645,26988358559325,81813923694429,267246312327012,0,8,40842486359,4621566813,31548270041,12808902109,6593447396,18414360153,28931728989,37326027044,2,129876994,1145430275,5,4778070877,19774264221,4040336484,302761252,3464796002,1,967181761,8,31341659609,12633359837,7398962777,26879981409,56043591524,17558997092,31113345252,82260789540,4,54120516,129574528,196878019,317762305,5,14687740509,9045968345,20205876825,18744956509,23316100957,0,7,26577080921,2951721821,21074507044,34269693412,7087904345,1106552674,33222862692,4,121168384,75363714,334220483,709283009,11,37674795748,4223939417,2761532497,17457083485,5463225954,13802805085,15442073442,16615073635,36621936484,7317711012,8015218980,3,45764,319902592,150884417,13,11978113609,26999140946,12582773341,3794760541,49830802393,35523830877,22898353625,22430975460,14407243364,9728087901,46817343332,4325390433,13593639204,2,13120965,44191490,12,30120596057,31939359460,1031521117,24117597156,17074422877,13243885017,10285852132,9915819613,8878143074,16674580321,3469224100,9324890404,4,11500101,35988800,55186306,513015619,12,7136821981,44458013661,24199582807,30352815197,1039905890,18119296100,14852261337,6789690845,3996182114,2670421604,4814767969,298400036,3,25364992,509863299,837941313,14,546807837,21920838231,1841500761,7971156573,40751972,348378199,8694871133,7010894999,2001839268,13808993572,5078648285,782595677,16172914529,2197235876,3,17568132,802906499,728071425,15,7914422873,9445409743,7373956049,51589399517,55390340068,21257544996,28943529433,51933914589,4786280025,11980748637,19223058273,10765137762,119977551716,17137727652,47212108068,2,355214144,639406787,9,139919389,4153623127,29910168541,2238485476,12001576029,6108759325,17170875876,1136478050,1326962980,2,142337282,377140099,12,4498452509,10290176599,251257443,47586669277,34156450781,3573245009,31558808676,3311658457,7007614563,12856571747,11211368292,27760208036,4,23636804,50015616,1142684419,700963329,14,33493946967,16150749785,15761158749,1095635801,48514311140,1556403281,7751652445,3750233373,1853728036,24340223453,3349001827,11682371425,6946432866,19934189860,4,71243846,9940676,594513603,398286721,11,40664142425,2916950877,76683690980,10548012125,6571296221,28141483492,13301331545,5728630365,10035296098,2482833571,9335372068,3,23852679,150981506,697501379]
private theorem ok_8 : checkLeafNats false 21658 G_21 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,36745,16848,0,6,106489631229698703539238,1800357328376117482653,107080647617388678231115,8345264187372558402879,115717687011032668144727,1800429703307677117572,22,128001,2,11968,64011,448018,7,37824,64020,128023,96029,32034,64035,192037,48036,6,4224,8011,8016,16023,16029,16037,768108,5,10688,256009,64016,192025,192029,768090,5,10688,256009,64020,192036,192037,30726,6,1856,2569,2576,7709,7714,15397,768044,7,10688,256009,64016,192025,192029,384035,384037,384009,5,3904,128009,64013,192035,192037,384073,3,3904,128009,64013,384012,5,10688,256009,64016,192035,384037,131,3,98,99,101,174,1,93,384014,5,3904,128009,64013,192029,192037,384038,7,7488,128011,32016,160023,256029,96034,160037,448114,7,11072,32020,288023,160029,128034,32035,96037,244,1,89,15364,4,1856,2569,2576,7717,250,1,100,128097,7,1856,25611,12816,51223,12829,38434,12835,128033,4,5696,128011,64023,64029,150,1,101,180,3,89,99,101,21,8297189405,25877434967,30653211229,24518566501,180073188,1942053725,552650013,8502556121,10128086493,16173852130,3645822436,19609781859,7722272356,21528184421,23689246563,41731512165,10206062755,16648870053,8324872420,11185150245,13565946213,1,29918208,46,49153152,5,10688,256009,64016,192025,192029,6,823013577,1652198489,576158557,1205652643,630603492,1720313381,49154304,5,10688,256009,64020,192036,192037,7,186596800,32532688,342112471,504845277,351587042,702083619,658945701,49152065,5,10688,256009,64016,192025,192029,5,508952649,223616025,591761437,12810212,213109413,24578305,3,3904,128009,64013,2,76593618,460677667,49152066,5,10688,256009,64020,192036,192037,5,86261705,404837593,304059101,95369378,678581796,24577154,3,3904,128009,64013,5,87450199,83229913,58327779,75504548,17687845,8193155,2,11968,64011,7,67597120,753623179,227557965,181007572,978141399,1116214365,70033250,8194308,2,11968,64011,6,93205961,138517197,137254990,167152989,140530210,691739621,3072068,6,4224,8011,8016,16023,16029,16037,4,96037271,108060569,297454813,73565477,28672067,7,37824,64020,128023,96029,32034,64035,192037,4,90922713,89889949,123156579,408636325,49152069,7,10688,256009,64020,384025,384035,192036,192037,4,37825175,40703581,34900707,158042661,24583173,5,3904,128009,64013,192035,192037,2,264515043,57330661,1966150,7,1856,2569,2580,7705,7714,7716,7717,3,108498317,76009826,76157861,8327,1,89,7,102597760,902231371,325744148,668868633,179157277,302304354,64793253,8192260,4,5696,128011,64023,64029,7,113128384,1225802187,42077968,387033367,125383005,22251042,596048037,8328,3,89,99,101,7,73090880,412816,64132957,96106594,568634339,513161828,567641189,28672073,7,11072,32020,288023,160029,128034,32035,96037,2,254439383,73975325,28672263,7,11072,32020,288023,160029,128034,32035,96037,7,91469952,278317899,222364048,319178260,3267033,48255842,157522725,28672264,7,11072,32020,288023,160029,128034,256035,320037,7,33399040,573808779,92262036,798189143,1085074973,353657954,277389541,8714,1,89,5,241104658,204413719,133544217,297411938,279747621,983115,4,1856,2569,2580,7705,2,191260835,293066149,1638476,2,2752,12823,7,79622272,232058633,52982356,158768537,129644957,151268706,228548387,8199180,2,11968,64011,6,38350281,501727118,810075737,722713693,70707171,520904997,1229835,5,1088,1609,3213,4825,4834,4,84458697,97281234,16017507,39900004,24577037,3,3904,128009,64013,7,161289856,500325323,312917645,171811604,354273239,44157987,1026920613,49152266,7,10688,256009,64020,384025,384035,192036,192037,5,1762439691,919837847,431468253,382550244,1108820197,49153034,5,10688,256009,64016,192025,192029,7,275518656,1217880075,129774733,60726996,166278615,184082841,142527715,9219,3,98,99,101,7,450368,218229579,191655191,162589977,236724445,175167779,555957413,1968391,7,1856,2569,2580,7705,7714,7716,7717,4,19576142,314297369,411446941,171555237,1967239,6,1856,2569,2576,15385,7709,7714,4,371219033,359309725,25058339,11851813,24577032,7,7488,128011,32016,160023,256029,96034,160037,7,97357248,183456265,35299853,94732240,213908313,666394083,674134117,24576270,5,3904,128009,64013,192035,192037,4,75015753,278903822,212826649,279916581,12810,3,89,99,101,2,37964130,222751525,8193036,7,1856,25611,12816,51223,12829,38434,12835,6,887904523,908180,166176151,52359523,245466980,163955173,24576143,5,3904,128009,64013,192035,192037,1,485133006,8448,1,100,7,120923136,1029437513,98165904,1261993881,469733853,27086050,28019493,8272,1,100,3,73264541,258789156,725841893,8192273,2,11968,64011,4,57753117,166431971,492442404,154217189,8722,1,101,2,28103949,152374546,12819,1,101,3,483854409,453121166,812461221,8196628,4,5696,128011,64023,64029,2,56294157,161819171,8192532,7,1856,25611,12816,51223,12829,38434,12835,1,226540489,24578068,3,3904,128009,64013,5,159423625,556904018,526905177,971893539,686151077,10248,1,101,4,929469129,367344345,539879843,1358991909,8725,1,98,2,32115170,104880933,1229958,5,1088,1609,3213,4825,4834,3,208972555,108441175,143552994,0,0,10,29774312025,15160042077,21408752228,24874829401,59125397085,34601576036,12963419749,35741906781,26892560228,5783546213,1,48995969,9,5246730852,164054617,29805045348,6519764829,9725466468,8066447205,348248229,38239058212,27875813669,1,28503298,12,11665601124,9465373405,20043515353,27584497117,1314395737,12573509213,19684304484,3164718693,27700623203,52896442213,3160828196,12347353445,3,32190466,50136835,5468993,9,1840853593,30894351961,55266965085,22636332644,33867577181,8480016229,8048888100,1579923749,9056450917,0,12,778842711,10100851289,32195101277,16617554532,13424571997,21703329381,9194960739,8002709348,44242556773,17801845028,38712936741,34593585509,2,3880322,13109953,12,31247004363,18253054693,5734441821,36962165655,2117956637,38568183269,5188089442,1880950372,4906321757,47665141605,1132218597,13108521317,1,73407171,15,17711260253,21305070180,13298307997,3714336217,24552764901,13247837785,6502065757,11849274979,23807530596,46279763557,9257502557,11595491170,1276647269,17829148901,21831145829,1,214479747,15,20125020761,2742395492,37750047461,6853240093,11721795037,59000157669,39699433049,25619248738,26971567716,22760719973,17375197027,5897193316,67191543653,4290570405,22825326949,2,8612738,105988033,15,33126269527,23048835677,191222372,19494957981,20387431906,32911185381,15256602201,5014328925,14379816548,23552202341,953341789,12334319458,9908143973,42059765925,22314895717,3,67114178,29920067,70378497,13,68927419101,4724273997,1108927312,12391920925,10288170461,808334820,7364855269,29662537317,17711204195,21170739044,38662621029,7953209509,5836822820,2,4290179,71788801,16,18339840601,17224335972,43881181,152094053093,10282681252,32108987869,110451512805,30850541145,7621576292,2740631389,8634074978,8318252900,114010732389,34482108581,9233283365,44379425125,2,22731651,281693313,7,35446825572,1071817573,24304494053,12842165853,2646672996,18630473565,1888938149,2,166971907,213162369,16,12298388068,11638928080,7975506649,92751282909,129249989349,18142455257,28727727581,57988945381,17307407973,119363421,5777303394,45697402724,94683604837,12318308517,2496309540,16072939877,3,29029955,13337540,236724289,13,32616469092,59148149477,12007748445,6916367383,2427446557,7930029529,20380235229,56154195429,9532155481,2625308260,28445091683,95633762149,28378298725,2,68414019,130262273,11,11496219225,15340286564,29076333725,31799789021,42375685721,9735603805,34434786916,9356797541,2800331044,13286906149,7309773157,2,13112644,61073029]
private theorem ok_9 : checkLeafNats false 21658 G_23 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,0,0,9,37565388768779107675416,83011242952338747761988,40978063618538932847918,69676918800464854650100,70387748244218720914611,63433038469334330033374,120585970120472171857052,149351089050511280307379,80105634244206974968853,19,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192025,192029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768006,7,20416,64008,64017,384022,384025,192029,192034,768044,6,10688,384007,256009,64016,192025,192029,384009,4,3904,192007,128009,64013,768012,7,10688,384006,384007,256009,64016,192025,192029,384003,6,2496,96008,32013,32020,96029,96034,174,1,93,142,2,70,93,128038,5,2496,32008,32025,64029,32034,768114,6,19264,64008,64017,384023,192029,192034,244,1,89,64004,3,6976,32022,32025,250,1,100,233,1,101,23,623939609,9374859293,4768289241,2675634653,2725052898,6032937506,8629924388,8815231575,5886992985,10927022685,9657021410,9664230372,1181770839,1736741977,5247374429,5200082402,3482858980,4793366105,7399208541,7055455844,7580591965,5259601764,2650360165,0,45,49153152,5,10688,256009,64016,192025,192029,5,571169543,937189385,105860366,1171679385,537458909,24578304,3,3904,128009,64017,7,552778056,153361549,823105872,815437073,215602071,406640413,100684962,49152065,5,10688,256009,64016,192025,192029,6,725416583,832463113,487876825,43931869,31925092,17962661,24578305,3,3904,128009,64013,4,491609863,188778509,108000855,487506841,24576066,3,3904,128009,64017,4,470068497,357358937,545732445,37011682,24577154,3,3904,128009,64013,2,40832455,434835365,24577155,3,32704,64008,64013,6,12468423,234101960,408225611,134059663,246993047,114718813,24578308,3,32704,64008,64013,6,222838150,154721159,103137291,149506701,131844246,28064857,49152068,5,68288,128008,64016,192025,192029,6,48703625,1591950,480914713,511145565,63220194,119350501,24576067,3,32704,64008,64017,7,17576320,506948936,57459216,44676374,170783193,407585693,77704290,24578309,3,32704,64008,64017,5,272337991,146323150,618761494,627730521,54844445,8192070,4,1856,64007,64009,64023,2,28625159,144434905,24583174,4,3904,192007,128009,64013,4,227334,350363271,70388745,22910937,1228871,5,1088,1609,3217,4825,4834,5,275275659,236818703,20143060,27382998,69250786,8328,1,89,7,376876422,432113352,285817165,494889680,568007121,471775511,247969122,4096260,3,2496,32008,32037,7,108501824,339423048,15288461,6328337,100436822,353816345,209712546,8325,2,71,89,5,91726215,28322057,251339993,17823453,185753893,49152073,6,19264,64008,64017,384023,192029,192034,2,7414479,37629783,49152264,6,19264,64008,64017,384023,192029,192034,7,58123520,122369414,417335112,49157264,228569876,158981273,97442530,4096261,3,2496,32008,32036,7,80303808,489093256,7876237,195060177,145723543,170656669,259739106,8714,1,89,6,141151686,267111247,54918353,180733465,36097437,251606370,983115,4,1856,2569,2580,7705,3,93090823,132490713,197641821,1638476,2,2752,12823,7,81321600,69483591,29727112,37168461,103396497,72308889,73707109,24583180,3,32704,64008,64013,7,134365382,217642318,263960528,191311057,577581849,401273309,72988066,1229835,5,1088,1609,3213,4825,4834,3,30433927,122079689,60173284,24577037,3,3904,128009,64013,7,123882880,228402182,488334600,62413009,179115220,155074009,95241186,8192266,4,1856,64007,64009,64023,6,305360840,552587147,689901455,19236695,184690969,11084514,49153034,5,10688,256009,64016,192025,192029,7,250824000,716810119,298680392,103954193,27180436,171712791,310077986,24577027,6,2496,96008,32013,32020,96029,96034,3,106707527,159781771,303038935,1231112,5,1088,1609,3217,4825,4834,4,203429065,286465038,293594137,304676509,1967240,6,1856,2569,2576,15385,7709,7714,3,268208921,525678237,2773669,8193029,5,2496,32008,32025,64029,32034,5,383734855,67751245,19077006,180868566,307745753,24576270,4,3904,192007,128009,64013,4,60205769,11158030,203237785,328045981,12810,2,71,89,3,17916875,48307983,72964642,12289036,6,3392,32008,16016,48023,48034,48037,6,123656839,13074760,186375887,3381911,139343897,143063517,24576143,4,3904,192007,128009,64013,2,155917582,36773541,8448,1,100,7,673115081,740099600,740973329,905031833,893565021,37602082,528322980,8272,1,100,4,39120582,54121673,489657753,52291933,24576273,3,32704,64008,64013,4,125943302,187689863,147166345,144071889,9222,1,101,2,250712457,301527950,8449,1,101,4,39035463,150109897,173800461,74518309,9360,1,101,1,254276167,49153042,7,20416,64008,64017,384022,384025,192029,192034,3,30928071,48791698,41702117,24576274,3,32704,64008,64017,2,543748041,10519510,1229959,5,1088,1609,3213,4825,4834,1,104469474,0,0,7,2811310500,8436040281,5789725783,41070843481,67108873821,8125621860,40301246053,2,100579584,655829889,2,49765332580,2415044900,5,304731586,158845891,180470340,39165249,210791109,11,23434260957,2823131677,6943990361,37642003165,5083489245,1139168345,8984897113,51043669597,4224837220,759200036,6045714789,4,8364230,189255683,220743617,10786565,7,4961898909,2357662813,32346199641,86335833693,14779668068,38226745181,619219236,2,158241921,49639621,14,1637708185,5368943005,7859749337,7795814877,21046252121,3087393373,2560811748,738169687,9413030749,55231194009,14327829405,8324302425,17768052317,4973762917,2,104783424,280159877,14,1585639887,588292580,2739499535,29594194461,5813588569,11192378063,13132051165,10037314525,2157888601,15288350109,7832294820,2394768985,36470928989,9091421794,4,108704706,65715779,29535104,246550081,9,6608167325,6521401809,5016331109,2507457501,9109521497,996254813,2920949021,10915403353,4646700637,4,120082370,28425284,226295681,171647685,14,3586228644,13563548125,3387859545,6256890468,8044815197,4574094425,1628554397,13606708509,3920139741,14462920281,1644549725,23034656354,10310481508,147753125,4,39611971,94653760,76632071,117028353,17,706203673,48263197,9347613085,3782361561,1564508637,39359955545,7452709469,31742808804,1064838103,2859664473,1446523997,9209603229,2613749143,9098958306,13429872217,10703537757,22961563236,4,6601416,172608643,324951169,617657541,8,9290080733,12576342501,9975022429,10714879129,10542044317,6928217373,3497006690,9941657957,3,115413250,104448515,32220292,12,5640688023,191881698,9663242781,49349702233,32639132381,40796128221,1951143013,47719906,27630642777,36295583325,31443355236,6585202530,5,167340034,260610435,369005952,322387585,25017925,5,26155868761,141133213,12532098649,13223253597,1029904221,4,183066115,166912320,109845249,357621637,16,476828069,7627399631,14565655001,1516843492,20982342173,32228332121,4181131997,15348257629,29274657757,3126101081,4470715492,346940893,6050260569,703424093,17488270948,1646020450,4,237526402,280574403,257331840,78938945,12,806306263,15838212697,8235127503,7666705111,68929553117,974480100,17759265751,54410695645,3489736093,26287240797,2006365796,10632169061,4,186640002,69014531,71834368,452178113,14,3591246308,56987845209,12995293796,762504029,1423111257,341628005,1115837597,5691024669,10967881181,22108907097,1994057309,30792656484,4695353509,4260051237,2,259187138,114718400]
private theorem ok_10 : checkLeafNats false 21658 G_24 L_10 = true := by decide +kernel
private def L_30 : List Nat := [1000000,0,5634,0,2,11364080563555992781935,91614949916750191641671,17,64001,4,6976,32004,32022,32028,384002,6,41664,64004,64006,64017,64022,128024,64009,3,6976,32022,32028,768010,7,77632,128009,64012,128017,384022,192024,192028,64012,3,6976,32022,32027,32017,7,1472,16004,16006,16015,16019,16022,32028,128018,2,11968,64015,192026,5,15936,32012,32017,96022,96028,384108,3,3904,128009,64021,32073,3,64,16014,16018,384100,4,3904,192004,128009,64021,384090,3,3904,128009,64017,192044,5,15936,32012,32021,96022,96028,384074,5,3904,192006,128009,64017,192024,25633,7,1984,12804,6415,6419,12822,6424,19228,128036,2,11968,64019,128004,3,11968,64006,64019,25,11570196490,1066242060,1821270038,154517528,2560905243,4130365468,23071564042,53383446,6325645592,654381452,2013204891,3037471377,3331826449,6505612050,985457430,3870704604,5215982678,9718486230,7790830808,14282421595,11328779612,5179409816,3962181144,8037426844,3744167708,1,21062656,35,8320,1,91,7,181399808,613010758,221145484,722804366,473518099,48982362,309731228,24577152,3,3904,128009,64021,5,231273161,591452694,680461208,574525723,115022940,24578304,3,3904,128009,64017,2,248868169,312951505,8257,1,91,4,86578698,30405324,332470737,279987608,10498,2,70,90,2,396782486,73344028,8259,2,68,91,1,43099419,8260,1,90,7,209227456,58810895,85543249,139429330,31206486,99358744,43362908,24576133,3,3904,128009,64021,2,36946072,277317020,24576070,3,3904,128009,64021,7,126726016,676655108,1145103238,245325391,1750338131,275198422,860169820,2050310,3,64,16014,16018,5,105902528,94147846,677032650,470539538,88981909,24576071,4,3904,192004,128009,64021,2,5909019,1991772,2050311,4,64,16004,16014,16018,1,66084438,8192072,2,11968,64015,7,115186560,1666249028,384344017,380781461,1372080086,936341147,1131622108,8194313,2,11968,64015,7,74876736,292540356,160180422,508452047,909712019,144424214,546621660,4097160,4,6976,32004,32022,32028,2,11081174,45986779,12288074,5,15936,32012,32017,96022,96028,7,2486144,15528972,146823953,337018194,351770968,210449818,136010396,8192075,2,11968,64019,7,237950656,146436486,102260044,16963151,6590485,99165974,210473436,4098315,4,6976,32004,32022,32028,1,69692508,8193161,2,11968,64019,5,367226564,246338383,534917971,34709275,265583324,4097162,3,6976,32022,32028,2,25399766,49009755,8268,2,70,90,2,145275606,110760668,2048136,7,1472,16004,16006,16015,16019,16022,32028,1,122496668,2050317,7,1472,16004,16006,16015,16019,16022,32028,1,22247894,8450,1,90,7,24452736,971222212,218377807,336635794,165713686,421836568,75622556,8192137,5,3904,64006,64015,128019,64028,2,66626838,17420060,24576270,3,3904,128009,64017,1,5713814,24576079,3,3904,128009,64017,6,130784384,763525124,196134790,498397201,928370707,1174837660,2049167,3,64,16014,16018,7,150228672,183199822,466381842,31923798,211744024,454855515,245014748,8449,1,92,6,216418436,176380559,183792786,200885784,151551450,329292124,8336,1,92,7,227187328,93755401,17115276,106359889,58554390,140751192,95991452,8451,2,68,92,4,6915724,2988305,323297238,378125852,10497,2,70,92,2,3025481,18106454,8335,2,70,92,4,39549828,13311753,1206232,29556380,8332,3,68,70,92,2,10286348,6841807,4097168,5,64,16014,16018,16024,16028,1,1849115,6,91684004131222,73984961966684,173784480154518,308821626827932,89343117632924,7613613864476,0,14,95711510,20165288220,11921801801,27165462,26177029084,9163330646,11684029532,17696503000,2438509912,11838604635,9759274396,26723948059,19981587996,40202122971,1,12348929,13,20528476566,11029479836,14935851593,8515158614,2590085724,57918059164,10458878742,11609322396,9322869841,25478464854,50114889116,390325784,41519400732,2,212710976,110406785,17,13162258710,38209909019,4215849545,1730081425,85918732956,476168982,2096878360,86597096348,10567099355,2629891163,19022849180,20364895574,2972058968,39893530012,318920216,15083824667,10208728860,1,736805696,13,31739908376,15636173084,10899870281,3716842070,22644896984,4060181723,25455858908,1800762710,18289735003,15406171544,2540357018,28383397403,13768348,1,327760001,18,7650156566,48513200406,4265599259,27378311753,3655180888,34220561039,2353291921,55511192214,2095362712,7951086486,7999202385,5743555676,1069823318,23925298584,3426367000,3326363163,10991760924,17135453852,1,45505601,17,13307940886,1787355164,26409091338,52654133660,15140020822,36499563100,6224294678,5631357720,5701550876,13655675864,5334533201,1070498904,5000508508,18660357528,15351416218,2389431832,68788540956,1,742811584,12,19074412810,28871524630,108097816,22065860892,1514836374,14390112841,305644444,5415928918,13051319510,1823085784,5446849942,13917882140,1,51227648,24,960139276,253653011,273424405,1112944664,12900159753,8341508369,542880024,3323773211,4056805772,27275579798,16135647643,25573900700,3192111694,24151945810,1147654810,7160181713,668468309,997323864,763790428,624161944,2608215381,15637910876,433649050,371545628,1,171099904,16,536043542,3782045961,29706744074,2603819286,1748902172,477106569,7784292758,17017766473,7495705366,705999644,548959192,1886098524,817558870,1199875608,2340472348,13304768219,0,16,1719402518,26894582026,17798398232,3857674524,23961772444,17968038556,1442333590,28416234396,572077270,15493645528,1132864854,5805290843,9873626520,5200971164,1826645531,28671542812,2,429671040,69232577,16,87519498506,46192476572,12188906057,26225705617,6956970642,71790813852,8990331670,6664262424,8049992790,8271192,15749879132,83450660251,7718798872,27786884635,37182494427,32165922588,1,488485312,19,217157654,4741873929,27125256458,638783768,4970361116,6527869334,17268974153,1771835990,6336676444,3722130204,909636568,6358627414,6193542486,553420124,2603820442,1309345304,2701145628,12748551899,3390101276,0,17,10265473046,36994953482,7816552728,34144801052,47923200604,10216419990,17691153174,11235246876,7464285144,1823753297,14606406872,1417098648,1769534874,40827970972,3268396571,30137390620,16607938267,1,698188352,17,1141243926,26894582026,1625583894,17798398232,378175771,34399637916,17692832412,7085675414,3136623515,29419316124,15493645528,5805290843,1371395420,11252848024,1826645531,35251734044,35931804,2,429671040,69232577,23,190976012,5395111953,7937175576,3710128156,5916795148,3995607311,30414950678,14816674076,8164143500,54439424398,9962553750,41932857938,11340505688,1429943054,2492793621,13533651734,9942889368,2829227089,308766038,6311236952,21945939292,9323619740,632124952,2,135833984,57699329]
private theorem ok_30 : checkLeafNats false 21658 G_63 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,0,462852,0,4,1773716830184346272862,102933713232266764965093,149400889482961430168599,147552863605021263637578,21,384001,3,32704,64008,64013,384002,6,41664,64004,64006,64017,64022,128024,76809,6,4544,12808,25613,12820,38427,38429,64012,3,6976,32022,32027,192017,5,2496,96008,32013,32020,96027,384018,3,32704,64008,64017,1946,5,128,328,660,987,989,768108,6,10688,192004,256009,64016,192027,192029,384073,3,3904,128009,64013,768100,6,10688,576004,256009,64016,192027,192029,384090,3,3904,128009,64017,384033,5,10688,128008,128013,192023,192029,768036,6,68288,192004,128008,64016,192027,192029,134,3,68,70,93,768076,7,10688,192004,384006,256009,64016,192027,192029,242,1,90,174,1,93,142,2,70,93,25680,3,2752,12806,12823,384065,4,3904,192004,128009,64013,166,2,68,93,25,3878547465,1624137746,27354722578,19672035613,13849735570,16467714454,23313895837,1187492374,2696426064,9789547090,8738906708,11623559771,10956284637,2045354829,18649142096,24527745873,6766945112,2395898715,878343190,6323012637,20223960157,4625777812,3860137112,7355516312,18482406941,0,39,8320,1,91,7,750288388,95060488,1105219984,1477874897,456738775,445775640,2090226459,49153152,6,10688,192004,256009,64016,192027,192029,5,635509124,29942033,406948370,134687316,499221398,24578304,3,3904,128009,64017,7,3024996294,1017944456,727245905,2057433560,1138567834,2539967259,218418397,8257,1,91,5,400577993,227094541,430177614,24273304,326905757,8322,2,68,91,7,84936004,1011646086,266319432,905016592,880476817,31228052,713034776,10498,2,70,90,4,657265035,28200973,235243856,291235926,8259,1,90,5,121314889,17486936,350380762,108589979,265120733,49152132,6,10688,192004,256009,64016,192027,192029,6,13827780,609586827,201690765,199541716,8443864,901980061,49152069,6,10688,192004,256009,64016,192027,192029,6,1206791364,89153798,313014921,267356945,762305435,482715357,24578309,3,3904,128009,64013,6,43058496,235355272,1024277197,484019860,144801304,1202724059,24578310,4,3904,192004,128009,64013,3,89281485,29947419,119301661,24576071,3,32704,64008,64017,5,65069316,53993352,206927691,40327183,310254038,24578312,3,32704,64008,64017,7,559116164,309292550,863137039,72892240,24218516,345169046,309434008,24577159,3,32704,64008,64013,7,8480196,494737416,219964493,455808784,385616785,365326231,68321240,122953,5,128,328,660,987,989,3,158100311,63930587,97974237,49152074,6,68288,192004,128008,64016,192027,192029,1,98126930,24578314,3,32704,64008,64013,6,279833284,578874118,19502281,420134990,145128219,150529437,49153160,6,68288,192004,128008,64016,192027,192029,4,326089871,1909012,93446230,38568413,24576266,5,10688,128008,128013,192023,192029,6,113858374,379512141,857542543,897778832,703730001,71858907,12288135,5,2496,96008,32013,32020,96027,1,244251035,8450,1,90,7,353413572,205856518,154807241,92800141,877910608,978056017,3648347,4096136,3,2496,32008,32027,1,308651357,24576267,3,3904,128009,64017,5,818209099,115656333,69302614,350710875,881373,24577164,3,3904,128009,64013,3,158222221,21589591,829139995,24576077,6,31296,64013,64020,192023,192027,192029,5,245287108,187929544,44742607,98868630,61828573,4922381,6,4544,12808,25613,12820,38427,38429,6,102061320,1344541899,492135695,285180055,363421787,574433821,6144264,5,3392,32008,16020,48023,48029,2,362177362,131822555,24577166,5,10688,128008,128013,192023,192029,1,338457106,4915471,6,4544,12808,25613,12820,38427,38429,2,112219537,47721693,1638480,3,2752,12806,12823,4,470253828,57265288,633296399,247729245,1638481,2,2752,12823,1,181135689,24583185,3,32704,64008,64013,5,648294276,32592137,353171534,472610267,198502109,8274,1,93,6,18782406,337458185,540982349,119488272,730605851,368057437,12292112,5,2496,96008,32013,32020,96027,6,973285060,22951750,645627087,52753041,971885467,767622685,24577040,4,3904,192004,128009,64013,1,376532891,12292,1,93,6,851058244,675363792,834991249,421215256,873805595,77562845,15360,2,70,93,2,301712210,362127517,9235,1,93,7,761615620,82580998,205514384,533159633,676162712,798768603,284723741,24577044,3,3904,128009,64013,7,416477384,2389038096,2377674321,402973908,217447446,180780571,414047005,4,934004600861,46141706961629,331400957011677,123453711112029,0,4,19518644765,4900188763,1566032925,32573298395,1,20780096,11,6562136477,60146754139,49958306525,572609617,17372242,7803724890,11441022045,4681651346,3691189403,36355118747,58568341213,2,364743361,30874240,19,12489805851,4143079837,11821359698,19742884439,9908220507,10025505373,216707927,12202333021,22599898139,1175376925,3894703194,23134667922,18337903768,42923754779,17428084184,21519623643,15015929368,2429928989,39810754267,1,99896704,7,49773175067,4750713245,1807217940,10811594013,1442465309,27065599707,22848444253,1,67999616,18,26348519698,15859351965,58495951442,8036086360,1329803866,73129005659,38871196253,6799426381,504259416,469455953,14644544594,11826685021,23550862490,28139033755,35594020507,27979867805,14121993947,27895801565,2,133978305,28112320,8,3923345821,511320658,10320245339,19850552141,26257089373,2511287325,39636722843,26283681307,2,66523521,31760256,12,52278092189,44295885403,23752979037,18870694733,4253999958,8298877787,3795412118,72959325339,19948127517,6086383131,10388235805,908744349,2,145856449,124744320,17,19622093082,2619543837,10522513938,41611530842,12778414683,26030113373,40106222290,21177385812,25134138203,12982993757,81905173458,7352243288,90760610971,23404487965,1453331869,40251930331,9195980637,2,3321986,116608384,17,2658582802,27969184157,13814633050,6502601309,14876725965,6803137236,21913551693,38085866331,27731895133,96342176923,14079354134,13502711069,2448889239,25556628891,26524063451,4906866397,17026676573,2,21171969,210942272,9,11169906971,10616533595,17725764445,379770002,41915495581,203556125,22175770013,6240015899,4344702619,2,125590401,190163072,16,20432196183,19480646235,51375493725,53209588434,8606262097,7356310363,11966120797,22435750866,14244025492,24927061143,81147929755,34637219101,18360526237,19761006107,5830960669,46238783195,1,36501379,14,31912964509,3014365777,10062139997,24673178445,14926213979,3433337938,4150879325,6898361490,67977200795,25304593693,2110801307,8414987805,542193306,3919984477,2,70860225,161553216,12,10732937629,25607549531,24384328285,5412426573,34526872413,10006144152,42533655707,4251424020,26557130013,25243272605,30729250331,13171623453,2,129112257,133865920,24,49393213707,12524921104,1030185236,5180743960,25299996955,52566946191,18643796379,20907635101,49656992271,3278537238,17427235355,6156337999,26358350683,1913967569,36083282904,45203616797,315393105,4530500695,8452789338,48039421021,9073563030,2602575389,37286594203,40964437723,1,100350401,26,19255988233,4705275921,3918106647,1618296856,3463471131,181195043211,10367623572,73547092381,18244620824,12092977737,3284169297,71633224283,12179542621,20184236884,30351512407,14569431898,35142120285,3770475540,2389070929,11610010708,11638580504,23142397211,31522243869,388564507,45693412893,4160190109,2,16597250,39172480]
private theorem ok_31 : checkLeafNats false 21658 G_65 L_31 = true := by decide +kernel
private def L_32 : List Nat := [100000,0,0,0,0,20,128001,2,11968,64011,160002,7,21248,16004,56015,8020,16022,40024,24031,64009,7,1792,8007,32011,16020,24022,24024,48027,145,2,71,93,128018,2,11968,64015,896026,7,32576,448007,64015,128020,192027,192030,192031,256108,5,11968,64011,64024,128027,64031,512073,6,8384,448011,128020,192024,384027,192031,96100,6,4416,48019,16023,16024,32029,32031,896090,6,32576,64015,128020,192027,192030,192031,128036,2,11968,64019,64006,3,2496,32008,32031,64010,3,6976,32022,32030,64012,3,6976,32022,32027,128044,5,6976,32007,32022,32024,64027,209,1,93,64004,4,6976,32004,32022,32027,64052,3,2496,32008,32027,242,2,68,94,64082,6,2752,12804,12815,6420,19223,19231,27,1429389320,508100623,1174335515,1803669535,679567623,380346647,519524632,1681678619,1725301203,2019332619,364712463,658191069,1459565279,530818004,5084881883,1273492446,379008216,5746230494,30639387,78550301,506512671,299222422,235058648,798660062,307996187,2085795359,348567455,0,36,8320,1,91,7,23089920,64952463,10464212,19993686,59756251,30623326,104321055,16385152,5,11968,64011,64024,128027,64031,6,5195976,4974228,21180631,46797464,10078302,80104223,57346304,6,32576,64015,128020,192027,192030,192031,7,15749056,135699780,19070927,11072596,118644054,92785819,33165855,8257,1,91,5,65258707,43086807,17841432,28600667,2153119,8322,2,68,91,7,15564224,18132175,12121363,16156503,46821531,45248350,41147295,4098306,6,2752,12804,12815,6420,19223,19231,3,5765967,29424539,38278366,16384131,5,11968,64011,64024,128027,64031,6,14004352,26677959,119494803,18643796,55286806,87622813,16384068,5,11968,64011,64024,128027,64031,5,76245128,34926351,96373011,34649366,80938335,32770308,6,8384,448011,128020,192024,384027,192031,7,1939520,103631883,98154895,1595283,10159703,143131,31676253,16386309,5,11968,64011,64024,128029,64031,2,14398294,39213403,8192070,2,11968,64015,5,12112975,93660243,20367574,35288792,2609374,8194311,2,11968,64015,7,5067072,112089867,24283727,97374611,54571291,1242397,101601311,8193158,2,11968,64011,2,52220822,9705051,57344072,7,32576,448007,64015,128020,192027,192030,192031,2,39562715,30157534,8192073,2,11968,64019,4,33843464,51890703,65303387,798559,8194313,2,11968,64011,3,71484630,62217435,13287582,8193159,2,11968,64019,7,24707783,52408712,67552591,32254100,9000215,5923352,125395743,16384265,5,5696,64007,128011,64023,64024,6,1935424,181519691,191946707,18905688,66046621,127678111,8326,2,71,93,3,226172367,112806493,29682078,8450,2,68,94,7,8396288,67011855,58396051,76971286,36141528,76971293,14898143,4096135,3,2496,32008,32027,6,8574212,33072968,186416011,86899923,8200279,4077725,57344074,6,32576,64015,128020,192027,192030,192031,6,152042383,40325587,5761558,38044123,40856670,34250655,32769162,6,8384,448011,128020,192024,384027,192031,5,31496075,52251160,97610715,26605725,47741855,8192075,4,11968,64011,64027,64030,4,3855812,23523411,46886103,32473055,4103179,7,1792,8007,32011,16020,24022,24024,48027,7,11922176,13629191,124798283,66668947,6200148,3223510,16852701,4096263,3,2496,32008,32030,6,46182087,9434068,33021656,65030235,43513949,1580830,10508,1,93,1,14398301,9357,2,88,93,1,48035800,8334,1,93,7,9078528,68571396,30218259,6081172,37803286,26655960,50481823,8453,2,88,93,7,7325760,23300164,129406991,59761939,10911831,66619677,22483551,8192143,5,6976,32007,32022,32024,64027,5,5696975,1350484,5831579,16156509,44159390,8272,1,94,4,42877455,6077779,18615451,18622430,8448,1,94,7,11915648,3010756,25927375,61683091,53778775,9208984,60840415,32768145,6,8384,448011,128020,192024,384027,192031,2,6889944,65045531,4096274,7,1792,8007,32011,16020,24022,24024,48027,3,19861912,29752798,11051679,8192083,5,6976,32007,32022,32024,64027,2,31310043,62274462,2,23461549520603,35858112693983,0,8,191382811,264230303,4236654043,3295737371,1333335771,2617108191,3117848479,2674636767,0,9,8095155163,2590426078,4037125087,600077787,637912797,2732660574,1479206814,1992767391,1526413279,0,16,1417085471,2742346463,5444645839,8282260435,1936540630,239014879,2630530259,1618375896,2127680731,93926811,1773516254,368739807,121677336,1376306718,1298016094,2652145567,0,11,118866207,4354610398,3110024415,1334670744,2709894555,799426072,3718112795,659015198,1942160927,1884387038,716974047,0,13,851465174,8339665883,2676478942,4968535007,561951967,239322395,1144817051,33916382,2401855197,426854111,3017844574,2147108767,1011775455,0,17,5892629007,740594207,7034544863,680985551,277763027,1936540630,2025649115,1975063519,3273077971,1424110875,4629779867,2844116382,52270616,1643378203,6238566107,368740191,524130207,0,15,14308537051,4963341023,2117973278,8422389142,13704971675,17659647390,2166634008,2749888027,1248986655,6457251547,17665414878,917321439,1859483487,6767986590,850167775,0,20,3269869839,28072891102,13363172303,1545106399,1571103955,2338653399,1687413983,1421645083,216405463,594212315,8154478047,1061664280,6284195355,5097911838,4418188831,5302916827,7552263902,11978569630,794240927,4687255519,0,16,3534905819,6052131547,368546526,6909944783,849499099,121631711,3713909974,11974010078,1969165718,1924720024,4347332063,3953366555,242365982,894727711,2246354847,3425851359,0,18,14034023131,14197138142,10071393231,1918923731,2356077779,3061994719,2299266331,1034016151,3106182552,2226570651,653055391,3028579864,15774213659,5324056095,12190508763,7521732319,5407147934,3561150431,0,23,102805531,3104026899,2785075479,6620127519,2533290712,868434651,4085289695,642016207,5892887511,3343451096,9643942879,4239017171,3058402587,2396636446,172893471,5213291931,3748066718,3668149719,9552672283,1573422623,12424451803,5078390686,4526471071,0,17,91541531,1637863704,658379734,5951706072,15209755611,420996062,5343839199,3053634771,2145510683,5531735446,7720813982,3504313823,3336001051,344487647,4477097886,130508703,645339103,0,15,1883877851,8095142622,5418603471,3359724507,10098701278,8357323743,4925412571,3569001758,351270367,1911260696,4965262875,6581585630,1515386718,1100117855,5335746463,0,18,160862235,2707341595,3543404831,7369781963,17661403870,840127199,6959309775,4373193683,3542426582,3740140511,3476358367,1032975643,1198142878,332342751,3150116382,2174305823,4926490334,10229565342,0,19,48906271,2814472478,3635028255,5207302878,8367342543,932795347,3957380056,8395097055,784270552,4226610395,817075487,1948333464,7111124446,281884127,374449688,2005210651,1954252319,910116571,4402522015,0]
private theorem ok_32 : checkLeafNats false 21658 G_69 L_32 = true := by decide +kernel
private def L_33 : List Nat := [100000,0,0,0,8,5028971984093140681784,28261289263047608614219,116805657655717373013016,21768046769432417178761,3173708012345151233092,1780904385671374093338,21177733270521726835743,3026491446243784723513,22,384001,3,32704,64008,64013,96002,5,10752,8017,8020,24024,24028,16009,4,256,8009,8022,8031,145,2,70,95,384018,3,32704,64008,64017,1920026,7,90432,256017,64020,960022,576027,576030,384031,384108,3,3904,128009,64021,384073,3,3904,128009,64013,384100,4,3904,192004,128009,64021,384090,3,3904,128009,64017,384036,3,32704,64008,64021,134,1,92,64010,3,6976,32022,32030,64012,3,6976,32022,32027,1920044,7,90432,64016,256021,960022,576027,576030,384031,209,1,93,384004,4,32704,192006,64008,64021,244,2,68,91,64052,3,2496,32008,32027,242,2,68,94,384082,4,3904,192004,128009,64017,384076,4,3904,192006,128009,64021,19,491290910,1228325278,1392624214,561754712,572871259,183939928,338854808,218031190,732914782,229713051,2492269790,18879894,424834459,1974871452,278611480,818669083,1892095708,1061660382,623839070,3,2609664,3028929,759618,40,8320,1,91,7,23869577,170613642,14323920,25260372,16316054,26181336,55643743,24577152,3,3904,128009,64021,6,11110601,25678030,613462,48614488,30290459,11163996,24578304,3,3904,128009,64017,7,9026445,110513678,53071121,4408149,17476118,9980056,18004255,8257,1,91,6,59529860,8771206,1632905,752977,64766299,12706716,8322,2,68,91,7,31747076,50652172,48629648,52010388,29299798,4749848,1098463,24578306,4,3904,192004,128009,64017,2,924822,4871256,24576131,3,3904,128009,64021,3,2162441,3609885,3873182,24576068,3,3904,128009,64021,7,7067204,46703878,67223692,64999504,57610708,20495254,18725151,24578308,3,3904,128009,64013,7,44835076,32539078,22942733,7902677,20722390,22447640,52272159,24578309,4,3904,192004,128009,64013,1,59421846,24576070,3,32704,64008,64017,6,5432524,931983,47983187,34757014,2229787,7290654,24578311,3,32704,64008,64017,7,9798848,10780676,7263945,16477004,4672981,4358743,2126424,24577158,3,32704,64008,64013,2,15188239,7308760,122880072,7,90432,256017,64020,960022,576027,576030,384031,3,7072278,9143515,9850014,24576073,3,32704,64008,64021,3,784659,12698326,9696796,24578313,3,32704,64008,64013,5,15201228,40338511,12028179,18764310,45614107,24577159,3,32704,64008,64021,7,31434948,2853000,9486797,12628881,3524693,36185494,11115928,49152265,5,32704,64008,64013,192024,192031,7,4328006,26135372,64537805,1023892,18000731,25368477,41970335,8326,2,70,95,6,5401668,58878091,23427087,23756504,29077341,42496223,8450,2,68,94,7,11936320,10808260,24181894,19438792,2900432,2958741,9930646,4096135,3,2496,32008,32027,2,9182107,5833566,24576074,3,3904,128009,64017,7,36260612,8487878,60493516,26249485,24472916,15315478,26370271,24577162,3,3904,128009,64013,3,17513677,40538139,34330205,8192075,5,10048,32009,32027,32030,32031,2,23786441,9393816,1031179,4,256,8009,8022,8031,5,64996745,19071574,73304,11635995,28755420,9830663,6,4544,12808,12812,25617,38424,38431,7,7805574,6015375,224660,939928,27521883,3126685,24020319,10508,1,93,2,43196765,16695838,9357,2,88,93,4,15506500,34383448,29453595,2333085,8334,1,93,7,23907844,28807241,20021324,11713485,22216337,24359000,40718876,8453,2,88,93,7,85230340,12333001,71202378,5455893,5917591,1960344,10558747,122880143,7,90432,64016,256021,960022,576027,576030,384031,5,24044043,1715803,15206493,8188574,11908383,8272,1,94,5,25604932,9162441,35380490,7611089,5003422,8448,1,94,7,18538884,24795337,78411340,50071309,3559189,12365079,11863768,1024145,4,256,8009,8022,8031,3,5860955,13203614,12540191,24576146,3,3904,128009,64013,3,42534742,28660120,15929051,1024275,4,256,8009,8022,8031,3,7035286,508312,35128350,122880084,7,90432,64016,256021,960022,576027,576030,384031,3,10820310,20368600,4923739,12811,1,95,7,14176256,13347277,29030738,18454295,2399768,20531227,39867103,8341,1,95,1,13436504,15362,1,92,4,12458249,4058826,10129691,15594908,0,0,7,3261104731,1002534296,442959384,2499737115,1850738395,360711900,2720171934,1,12052739,6,33645147,235648094,2534286875,1412757214,540575582,1581684638,3,30377091,8636417,25473666,19,53281371,63058526,686998168,481841944,1109001051,1617965918,13099990,910984280,320644310,644277655,1579918751,3142092251,1855641115,2261792286,1407379163,1143813854,97433311,1975080798,230393758,2,31455683,41277826,12,352121118,3262677595,686298518,2147648920,1525581211,2174780894,758154776,3737773595,837187100,1241708251,3539420892,141686622,1,4965380,7,957120795,1247052062,1432372190,690295963,2157053467,495535837,1173436126,3,4066628,4489217,26610882,13,784675419,2173469400,548025182,1653916630,211408086,1105184150,301962648,1775240607,727713304,2566821403,585455135,235730651,965887708,2,30757507,3756161,9,2424193627,5213009302,872461720,3390207387,5513266590,5724734879,360707608,627664411,968464286,5,29163715,9703685,17937222,7118593,23052738,16,960557339,5664858715,594731614,67339096,3412399003,1008210909,54277214,1093194904,383747293,1042990486,376509848,3265500571,1617766108,59967197,734492446,857278303,3,29931203,25557440,23259649,13,556466462,3817415259,1314149598,6121481624,5996574107,594970015,1420518936,4932838939,699594270,1699731163,1356269278,2159503198,369989535,3,58521731,2912772,22485761,14,971698454,8176812635,1019843224,2567135966,150983768,65783006,290121111,272254360,804398491,533632415,1892976155,140264988,1937798876,1230436062,2,47594755,24105281,17,871235864,1022325019,656446038,2352562779,5641046,51651419,558031771,1040683992,554570840,807887966,2917840278,2240427419,3352053150,254694939,90834460,1255286623,386426782,3,47720963,24682816,24935105,14,2846396696,323408606,371204958,1945465814,1757500379,1168438488,1123693851,3121915286,846505371,6556231070,2462770591,1390745115,698005214,3341629342,3,4146311,42353603,8620738,12,2925044315,758276702,1105298136,1129755486,616666262,372102424,60646806,1165272475,393045406,1809683995,329586205,449037855,3,63178755,11994945,3658754,17,842957083,1003856475,17658520,1971655390,95355672,1608614870,2454616,668746907,1456559318,901477782,1990292894,1922307487,146318875,479897118,508487388,2308585374,14083999,2,32293443,7524486,18,1512239382,1649119518,508555864,4234228443,921858840,516387867,12969048,211952854,2763003288,2907997595,306824607,1989567966,640378395,377280030,504358431,3984799451,369375070,524887967,2,49040323,4285637]
private theorem ok_33 : checkLeafNats false 21658 G_70 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,0,0,3,76997394743031412708410,39495322790897618207774,71017766509103863311376,19,384001,3,32704,64008,64013,384002,6,50496,96008,32017,32020,96024,96031,384009,7,10944,96007,64013,64020,96022,96024,192027,145,2,71,93,384018,3,32704,64008,64017,1280108,6,59712,64013,320024,576027,64030,256031,76873,6,1728,17933,10260,15384,30747,15391,51300,7,2752,12823,12824,12826,12827,25630,12831,128090,6,3264,12817,25620,25624,51227,25631,256036,6,23488,96008,64024,96027,32030,32031,64006,3,2496,32008,32031,192010,6,15936,32017,32020,96022,96024,96027,128044,5,6976,32007,32022,32024,64027,133,1,94,640082,6,27712,64017,192026,128029,64030,128031,142,2,71,95,206,1,95,384026,7,10944,96007,64017,64020,96022,96024,192027,178,2,71,90,23,2110799885,2089566230,1194405915,7432658974,5782417439,8845345246,2594357727,12460732959,2844140365,2106995540,9299157847,11051471704,2109412440,2607645790,862045279,7611905307,7584777503,1064945047,3432453528,4613920159,12039271967,139667163,13620688605,1,3651392,42,8320,1,91,7,171267136,590539473,110468884,803537879,1388843672,1043870939,856491103,81921152,6,59712,64013,320024,576027,64030,256031,4,1056952843,81504150,538146904,372354782,8194304,6,3264,12817,25620,25624,51227,25631,7,90160832,917132497,114772372,1431526296,95531994,1261087899,102073759,8257,1,91,5,302123592,241853517,337719055,467923222,856113307,8322,3,90,91,94,7,117484352,88179473,95135764,34592214,314798491,466200350,10046047,40962306,6,27712,64017,192026,128029,64030,128031,6,363929227,65704591,1998036,6767895,307695448,62737371,81920131,6,59712,64013,320024,576027,64030,256031,3,462423309,252506966,533407259,81920068,6,59712,64013,320024,576027,64030,256031,7,176463488,479160520,355815383,49040536,296608539,713470110,1030491807,4917508,6,1728,17933,10260,15384,30747,15391,7,124798336,587067661,1115811927,492250904,763119771,517841182,261659743,24576069,3,32704,64008,64017,4,205567368,101853195,107850383,803208279,24578310,3,32704,64008,64017,7,123241856,343828359,166793421,7179089,60497175,48910939,1245080606,24577157,3,32704,64008,64013,4,142626824,73686743,140818264,691327326,24576071,7,10944,96007,64017,64020,96022,96024,192027,1,89906895,16384072,6,23488,96008,64024,96027,32030,32031,3,642400087,23778136,344788574,24578312,3,32704,64008,64013,7,3026240,397088647,445538893,40235924,576297306,1153633630,36376799,16385158,6,23488,96008,64024,96027,32030,32031,4,190666447,142767640,1044955,208627295,49152264,6,10688,192007,128008,128013,192023,192024,7,19725184,71316365,99204502,465597784,839727195,66375454,245974623,8325,2,71,93,3,82994765,66535508,99205912,8450,1,90,7,112807616,322026952,65913556,53178010,141278747,65184798,193679647,4096134,3,2496,32008,32027,3,173988760,137653595,82649823,8192073,6,3264,12817,25620,25624,51227,25631,1,413607647,32768074,6,34368,64007,128020,64023,192024,384027,3,23445784,12210011,1024031,24583178,7,10944,96007,64013,64020,96022,96024,192027,5,113661575,1542083851,255885782,111891419,236687582,8454,2,71,90,2,297470360,171490143,10507,1,93,2,68419928,22704283,8332,1,93,2,154896600,75624987,32768141,6,34368,64007,128020,64023,192024,384027,4,326691415,595377944,330770077,822506782,12295181,6,15936,32017,32020,96022,96024,96027,3,392311704,421608219,25050718,12813,2,71,90,5,1306655887,335932182,1266882904,1181502171,1187579614,8717,1,90,5,237521352,776521547,108768593,1544214,80456798,8194061,6,3264,12817,25620,25624,51227,25631,6,328042432,1938769287,561421451,250246417,958616410,954466654,8192078,5,6976,32007,32022,32024,64027,3,26060056,63206235,50740831,1638479,2,2752,12823,5,47580567,171918936,155677467,93854686,157798495,1638480,3,2752,12807,12823,6,124468493,41179924,116432726,3801432,202275931,18692127,24583183,3,32704,64008,64013,6,2115114703,594076568,414808986,1461126619,637844766,2864927,10255,1,93,5,156414016,171131975,277416717,92370202,401655454,9231,2,88,93,7,75286336,548660679,543418184,717740429,29301204,226973911,243363738,10256,2,71,93,6,123469455,879471185,491318678,927554648,1524868187,98684127,49153040,6,10688,192007,128008,128013,192023,192024,6,962836559,452883217,1036874262,1345984024,1386106203,451015647,4103170,3,2496,32008,32031,7,63483520,483979089,26805655,594559448,697693915,46723806,391368863,3276881,7,2752,12823,12824,12826,12827,25630,12831,1,43224926,12818,1,94,3,123230740,99000983,111517787,7,29411115459995,103153680332312,335660690290203,30028269872670,237187093329627,39651178755806,263590182459103,0,10,776581976,5518447902,6083466776,24713164315,12166931997,22922499615,16556762843,26142271197,43540281054,2264229791,0,11,26054468059,12023038488,20985848667,8007885912,33383265371,5000610911,6149264855,35343943135,6611125787,29647636187,32018155487,0,15,911028696,1955418648,16863355419,2092630868,20343944024,32040293211,27849380823,21731292127,320160856,5838492763,2950759700,26054612510,4915091103,1359452063,444270559,2,119232321,58032578,11,10110972443,775845279,884307415,18432415258,10238129691,7708218910,22410294815,38288631451,38569297630,20639311775,972077023,0,11,20858216923,9078936408,16823354327,5026972639,2446906459,7937189147,879723806,8858461592,5653464543,1599960991,18093397983,1,729348737,14,1228718552,2502206285,12420526936,14850044763,47234409431,82817373151,12824573022,178451736,7661794715,6795048478,42399524383,10971748062,21405923039,23411529695,1,489557313,16,4666572827,46392558424,24554890075,13873591135,8271836254,28713571866,61953398299,5835347485,43399951902,21891520031,14071445147,23854065371,10311493342,2682685151,9882220447,4539504607,1,1143469313,20,2978709528,3696206687,3402544084,39919322071,1175802964,10703963224,6458008667,13680612632,7206372635,10937755095,781870558,11581412891,40436893214,4525635103,26801682075,9053054683,2266044127,5739267935,25724573598,7095175071,2,316400449,187395906,12,1247141915,25581888344,28259386203,23453377375,49231173083,11352688152,20279719453,22112667166,37184321055,24575399647,7803139999,9731921887,2,869830273,298508802,13,4183249439,11496837855,56531674071,44032103384,1956840731,2427278807,6173324767,16005096989,12855522846,30323484315,25175328478,451471199,4518684575,2,352552384,401858433,14,58499099,16703812059,1260299096,4372562779,11615875935,9154749528,11108529243,61723935,4336989599,12771161559,12161660443,18429011486,12095788575,1346934751,1,262217090,10,37862818648,23626113883,12032037727,7314183639,21049533976,41524463131,15802668574,16626251483,17971418847,580786079,2,965581505,181960898,16,15435284952,17135964635,1074180575,2856571615,13518095192,24212366424,14254761051,11122578718,11908859167,7757858263,21179967000,46653826587,24255206943,1319831195,2989041371,17033262815,1,280604098,12,31086440984,1828184916,15459562328,21016183643,3719037791,11040457694,29790266455,6401082648,2417919384,16747587031,6161688090,11168810719,2,123259905,85143234,18,295264280,371729103,4467241816,23769957215,32703370205,146093114334,11851646040,2173920347,32223335707,1593107870,22824474071,77665981982,37426267679,37323802331,74053474014,13078267743,85233420190,12558239711,0]
private theorem ok_34 : checkLeafNats false 21658 G_71 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,0,0,5,1771774347716790310008,26945397294508739849315,60091926580123997131801,29898317498981316215878,109331906150625723493381,15,128001,2,11968,64011,64002,3,6976,32022,32026,384009,5,3904,128009,64013,192031,192032,128018,2,11968,64015,768108,6,10688,256009,64012,192024,192027,192030,384073,3,3904,128009,64013,384090,3,3904,128009,64017,1280036,6,110912,192012,320024,192027,448030,128031,134,3,90,94,96,64012,3,6976,32022,32027,128044,6,6976,32022,32024,64027,32031,32032,384026,5,3904,128009,64017,192031,192032,133,1,94,210,3,90,93,96,142,1,96,23,3206397974,11554726479,918282840,2830099035,3070866014,1097740895,644555542,2727617307,9890542366,8238453592,9667523422,3673224286,6531314966,20409689495,20158297502,5055993247,4333086232,16330090011,10958112286,6287627808,3587688155,23500818142,17015494688,0,38,8320,1,91,7,124562304,431955017,434194380,112278036,91501848,332906266,57514910,49153152,6,10688,256009,64012,192024,192027,192030,5,95230166,504307864,268126939,328162974,248745695,24578304,3,3904,128009,64017,7,508531017,513685260,288631565,434608465,852195096,442469599,201374304,8257,1,91,6,55211209,27891160,287570458,291701787,15905437,133463134,8322,3,90,91,94,7,468759947,761730828,552097677,29330065,293991318,134678808,239626845,49152067,6,10688,256009,64012,192024,192027,192030,6,197771136,778942729,46330828,31791249,223468054,596938334,24578307,3,3904,128009,64013,7,683942860,876260237,757673112,212464283,417441437,1254067166,443371487,8192068,2,11968,64015,7,207097036,24482193,18737492,219038295,419690520,809822750,472997087,8194309,2,11968,64015,7,1071947532,902717709,138354577,48675800,383650334,22625951,106641376,81920070,6,110912,192012,320024,192027,448030,128031,5,79886743,409482840,472701915,91960093,673087582,8194310,2,11968,64011,7,457252300,673855565,841822031,321066007,18035160,107368542,39302623,16384262,4,11968,64011,64024,64031,7,316889036,317289549,176544856,232669275,28577566,87229663,127134688,122880132,6,68928,64017,256020,384027,576030,576031,7,428765451,136452300,137155917,49276052,100698648,179962074,63114463,8450,1,90,7,48010441,751177804,756095629,151092369,49946390,254571224,98475551,20480133,5,10304,64012,64027,96030,96031,3,250381718,154769176,41964511,24576071,3,3904,128009,64017,4,307242065,125347986,156258200,381037659,24577159,3,3904,128009,64013,6,85770317,462746834,68246551,402928664,662460379,38836253,24576072,4,10688,256009,64012,192031,4,45761302,29173336,48011227,66109536,24583176,5,3904,128009,64013,192031,192032,7,223903244,254891277,72915796,60190488,98535451,324658143,266900192,9830661,6,5184,12812,38415,12817,38424,38431,3,41457229,99058840,29047259,9353,2,88,93,2,191700440,112453851,8330,1,93,1,23154590,8459,2,88,93,3,16123535,15472664,248501150,24576140,4,10688,256009,64012,192031,7,19882880,21621836,2285073,263260119,451354136,992453150,59953823,24583180,7,25152,96009,32017,32020,96024,96031,192032,3,290966552,66407323,388865438,9835020,6,5184,12812,38415,12817,38424,38431,5,691989007,516844632,785791515,330170462,317930783,8716,1,90,7,495295244,211511245,156782161,1355985234,1035462040,1211738,1287544542,24577036,4,3904,128009,64017,192024,3,75879757,290170136,893040475,24578060,3,3904,128009,64017,5,2432406220,1617013197,537176788,722392598,707926943,8192077,6,6976,32022,32024,64027,32031,32032,1,13613912,12808,1,95,4,116407053,169640530,47050456,178425691,15362,3,90,94,96,7,31466761,169866124,91398100,309469336,94789978,375562333,287467552,1638478,2,2752,12823,5,119988362,115301260,85688664,122816282,2741470,8199182,2,11968,64011,5,133059273,887418636,555084118,206909336,814908381,10254,1,93,5,538617737,129261516,248986637,320176031,52317408,9230,2,88,93,6,14219840,41342601,112204877,279573524,113815320,126081631,12302,1,95,4,279363277,75425044,125974551,76870872,49152075,7,2368,320009,128012,192023,192024,192026,576030,1,171005086,4,101961534198360,136286231347803,43750605968920,68260985898523,0,9,1983746648,14730207835,4990588190,17177810456,47182681627,4605945373,33961326110,28968568539,60769425118,1,269909120,7,2367201880,42256282203,1950651473,23152292952,23194346587,8549778976,3458357151,1,326042944,17,844648475,7391064657,21669900882,25929540184,23617847954,4033405720,3665978203,4274103456,14974027223,21131683355,947541533,14223955486,24886814427,44997703389,13178132190,60844123872,1168119775,2,208841600,6768321,12,18451821144,6733468251,3112743704,971838545,5209793618,332313883,1001215382,14972069275,8780858904,29168940571,10810234398,19635693275,3,237203072,7322561,93334722,13,18332898385,24345707608,7705109595,18782192736,25306719387,3597690264,12679775770,123581983,41741436448,30989981339,73947465440,4210210783,1737988128,2,274431360,87018625,11,12446106203,3204379469,9481454558,2748015771,25416984,3270772120,4689946014,10821998304,5980780447,9329342431,5295536160,2,128475904,39769089,13,8954884699,222659405,25216475992,3918189403,7017431901,20606047390,6653142488,18946057752,30624376347,45143201310,510486047,11064436445,46346458846,2,408588736,42525441,16,6476046936,14496449115,2459083544,12392002392,3722593115,1096660056,3689350290,4361012507,2081719767,5935236568,13011453470,5254817434,907462368,4336138077,15648954270,5597050783,2,104277504,90058178,11,6737707611,8991876177,1426764891,11299792152,644748571,6323271064,13247997466,15788008990,1803453984,30229530267,23400433374,3,122406592,41896897,105583746,13,12897985115,2687259478,1680741211,5837259736,4331619608,13399274902,7131272600,16469857691,11397838366,324912671,6540613342,10454218655,4243216351,2,3499200,123201026,14,22532350555,8897626968,9095406744,401736987,3489961246,747079128,4118357528,5490017819,7077271194,18351771,21293897438,9066288864,5600040797,15817017247,2,286131072,68391169,10,10225754712,1978934104,4455879761,15560721499,2493617435,2439153111,3729143323,8551212575,433645277,1858488031,3,164550720,30495937,128783042,14,698732568,19978609243,4803351384,13110895710,1939674392,9652921630,9922717078,5440791960,844826139,1898264095,2487932635,13955372766,14796154592,5727533023,3,34244995,168856064,133831938,18,3505472344,3483378526,14426575712,640377819,814855250,3290215514,9242461275,6963401880,3792258328,4890920219,5256664470,11654088091,959645087,4476675611,2388317728,18085721754,5977741022,10510010271,2,6900608,24555841,17,13699400283,15363068573,18626560798,10195653464,20060668766,11188044767,609588315,11170698334,5705966872,13324580379,13721544346,75183773,7362750171,15592552157,37752969119,5605783456,2933589984,2,164536640,112385092]
private theorem ok_35 : checkLeafNats false 21658 G_73 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,0,0,0,3,1771785392200700859560,13435787364269393495080,112284826352581885060114,16,64001,3,6976,32022,32032,64002,3,6976,32022,32026,128009,7,5952,64015,64018,192022,64024,128027,128032,128018,2,11968,64015,64108,6,1024,16009,16024,24027,8028,8030,16073,4,256,8009,8022,8032,384090,3,3904,128009,64017,256036,7,22208,64012,128022,64024,64027,64030,128032,134,1,92,64026,7,1984,64015,32018,64022,32024,64027,32032,133,1,94,384082,5,3904,128009,64017,192028,192032,32076,5,1024,16009,8027,8028,8030,242,1,90,64012,3,6976,32022,32027,128010,6,10048,64015,64018,64022,64024,64027,23,5522350102,238120984,5943320603,1123533388,16064807503,37582746200,35238621787,8181498462,30587925135,222835478,1865540376,3597862046,12956403098,56555779484,20362339742,7822927384,21833983515,2128864798,35203954208,1709721308,29426390750,560830176,19731486624,0,36,8320,1,91,7,112008128,171176585,312307788,241031256,62405979,54932766,400477216,4097152,6,1024,16009,16024,24027,8028,8030,4,39248137,1012362136,820628891,96737696,24578304,3,3904,128009,64017,4,459091145,22600010,271236955,1090440926,8257,1,91,6,557239113,219535884,154922129,144069658,395128027,730514078,8322,3,91,92,96,7,116402496,75922764,245541649,138537810,425614232,734366174,111303328,4096067,6,1024,16009,16024,24027,8028,8030,7,234619328,45647441,889339986,705177558,213392987,671526686,177785760,1026307,4,256,8009,8022,8032,7,150152832,449833804,3256725718,644999704,1108722267,759883038,3174861472,8192068,2,11968,64015,7,50119744,2034975631,1940479702,1472133336,1186126363,892793438,1364507744,8194309,2,11968,64015,7,111256192,34868364,207012239,312556433,242611928,494843932,254433120,16384070,7,22208,64012,128022,64024,64027,64030,128032,7,840000,41871497,1144380246,345626008,810062555,612409310,855506400,4098310,3,6976,32022,32032,7,116871104,1420166479,504675606,714627160,394414235,434925470,64987488,8192262,6,7872,64015,128022,64024,64027,128032,5,651172105,233710156,89468248,12909342,563023584,8192132,5,7872,64015,128022,64027,128032,6,338100809,175667606,40416472,270421083,422049182,765600224,8450,1,90,7,2358912,2490106831,2024220626,217589078,2157915544,2057658587,226888160,1638533,5,832,12812,38422,12827,38432,5,93851858,819791254,254366168,390150363,574589408,24576071,3,3904,128009,64017,6,2280669393,418486738,4129371670,2781045976,3035347099,3693725792,1025159,4,256,8009,8022,8032,4,692445193,303352790,418865368,665580443,8192072,7,10048,64015,64018,64022,64024,128027,64032,5,137290314,9357452,75712721,458603286,332325656,8199176,7,5952,64015,64018,192022,64024,128027,128032,7,49904576,761044751,141213138,1374646358,55160728,45355675,73721952,2048261,6,1472,32015,16022,16024,16027,16032,4,878112150,192514072,1118314459,744140256,12288265,7,2112,32009,32018,64024,32028,32030,96032,4,29090255,20885592,39161307,48105312,8192138,7,10048,64015,64018,64022,64024,128027,64032,5,1633345878,103681624,761433371,767643038,1198363296,8199178,6,10048,64015,64018,64022,64024,64027,2,938448667,495139678,2052618,6,1472,32015,16022,16024,16027,16032,4,69271439,1029080214,133261656,168587934,8714,1,90,7,304386112,2382337487,408686226,5588087958,2546736920,4234436123,4700046688,24577034,4,3904,128009,64017,192024,3,541845464,200248539,533115552,24578058,3,3904,128009,64017,7,146061120,1177824649,1512162700,412175121,1702789400,315367642,2586286366,8192075,6,7872,64015,128022,64024,128027,64032,1,202558747,2052616,6,448,32015,48022,16024,32027,48032,3,307200905,44916758,480363163,2048140,6,448,32015,48022,16024,32027,48032,2,135850904,296282587,10246,1,94,2,242688,544521361,15362,1,92,5,177289353,1161239946,43664348,640880670,18554976,4096077,3,6976,32022,32027,1,33385368,8334,1,96,5,460124561,719575506,1026690328,1297378075,936546400,8463,1,96,7,41492480,54111500,29775697,1086468310,816599067,280398238,951220320,8712,1,96,6,364910400,548674511,226203857,2578689814,989345755,1037011360,5,379809198273944,193231416567195,11888528938523,118074950817312,182239745824480,0,7,3534107800,24270017947,5832992160,4229494296,43082946075,6180894240,55997978331,0,13,5927486232,169971275158,19422496152,88390321563,15887218078,146202015136,37814519320,151255016987,50016007710,125002098395,68729169630,37255026400,2313590688,1,430366592,18,29818847817,39170392664,65021325915,76883780694,4144682072,4261180507,3499648094,10130986080,67208729750,11463591067,110315107486,54709388448,35217155478,136277271960,11538134427,49346991520,82431362592,8828319387,1,36889793,10,30086456472,74012013974,102674576798,240897152416,17505670680,56465327643,6946788896,14708864731,50779248352,148015835168,3,5108289,21075008,89993858,16,11963458121,223928918,66400465496,119062389339,2012279889,277808870806,576140584352,15921088024,63935063579,22753510940,31895381534,65439061536,10197546715,107166668510,98462750432,286562830368,0,15,914931736,6464954968,78493057999,322150642646,218782409696,17226859608,23673857115,203543262614,125954844056,76401690011,459709904288,11616605723,124667012640,116300240608,235475654688,1,185459520,11,4603892504,7324759128,62299927960,160335197595,4699645344,27964319256,43915011614,101188085280,20106147550,86701225696,49224947744,1,255432768,13,10740159072,2062377752,37452293083,966276177,22457594968,39553570198,102290519451,123005011358,12050253336,39295632924,54313551582,13676341150,69849229216,2,88655360,160740098,14,8426701385,1511318107,1809556064,5444260952,18286359643,20683502744,29716591771,34103907739,9560323486,21072172448,6282417688,9343723034,15871694363,16855234268,1,168698560,18,19082691352,22477919183,77127848918,136612279259,60197569504,7237571665,403330134,29708776536,46139495579,56259220886,6814045592,51636811163,90540463520,3197130264,16446182939,20486923995,15416104864,19875244064,1,22649985,14,14611083849,20962091608,15468638875,13032940497,23422276696,6836368475,63770985622,3095688344,75412411550,110258120086,116444161435,129227539872,37940762136,1755760348,1,16109697,15,30575649366,1003393624,23147364960,388285088,516117275,11537347537,11758412891,44009510043,22585812374,35937580448,9617495576,33737004571,48183477792,6279448283,2491373472,1,72214528,17,4979699739,53051892687,4863321048,97374438368,94752855126,61444949083,24283092062,121324694,7983830171,185878201750,77706188184,140716139931,203196466592,50182936091,26306627102,23354152480,39185528539,1,90667904,18,1675956248,23167767128,13987803739,39626728030,914637585,85115241430,5010580561,19628332120,7693939803,34526672027,38255924630,21423687064,77694793118,178449909152,4696938012,50512283356,45389788896,109957675040,2,100553409,250103552,19,32798,15152595544,94528315995,29473350299,51777299222,885039904,9665426400,39283262558,56382944408,46903473310,166643983774,48242611616,10022778392,14791255580,35173086750,25966646816,113423894236,86892410592,53733386144,2,185715521,511097600]
private theorem ok_36 : checkLeafNats false 21658 G_74 L_36 = true := by decide +kernel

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
    (hExcl : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ z0 z1 z2 z3 z4 z5)) :
    (21658 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_1 hG0 hG L_0 ok_0)
    (fun he0 hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, 0, 0⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun he1 hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 0⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_5 hG0 hG L_1 ok_1)
        (fun he2 hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_2 ok_2)
            (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_3 ok_3)
              (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_4 ok_4)
                (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_5 ok_5)
                  (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_6 ok_6)
                    (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
                      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_7 ok_7)
                      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
                        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_8 ok_8)
                        (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, 0, -1000, 0⟩ G_22 z0 z1 z2 z3 z4 z5 hG0 hG
                          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_9 ok_9)
                          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_24 hG0 hG L_10 ok_10)))))))))
          (fun he3 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3⟩))))
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_63 hG0 hG L_30 ok_30)
        (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_31 ok_31)
          (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_66 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_67 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_69 hG0 hG L_32 ok_32)
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_70 hG0 hG L_33 ok_33))
            (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_68 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_71 hG0 hG L_34 ok_34)
              (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_72 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_35 ok_35)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_74 hG0 hG L_36 ok_36)))))))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
