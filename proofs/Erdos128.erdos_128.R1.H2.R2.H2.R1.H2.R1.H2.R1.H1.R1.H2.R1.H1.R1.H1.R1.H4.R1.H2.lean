import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_Proof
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
  baseFacets ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, 0⟩, ⟨500, -1000, 0, 0, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, 0, -1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩, ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩, ⟨-500, 0, 0, 1000, 0, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩, ⟨-500, 0, 0, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩, ⟨-95, 0, 0, 0, 1000, 0, 0⟩, ⟨-375, 0, -2000, 1000, 0, 1000, -1000⟩, ⟨-500, 1000, 0, 0, 0, 1000, 0⟩, ⟨140, 0, 0, 0, -1000, 0, 0⟩, ⟨160, 0, 0, -1000, 1000, 0, 0⟩]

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
       (0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ -19 * N + 200 * c 3 ∧ 0 ≤ -3 * N - 16 * c 1 + 8 * c 2 + 8 * a 1 - 8 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 ∧ 0 ≤ 7 * N - 50 * c 3 ∧ 0 ≤ 4 * N - 25 * c 2 + 25 * c 3))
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17, hi18, hi19, hi20⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · rw [hhp_iff]; dsimp only; linarith only [hi13]
      · rw [hhp_iff]; dsimp only; linarith only [hi14]
      · rw [hhp_iff]; dsimp only; linarith only [hi15]
      · rw [hhp_iff]; dsimp only; linarith only [hi16]
      · rw [hhp_iff]; dsimp only; linarith only [hi17]
      · rw [hhp_iff]; dsimp only; linarith only [hi18]
      · rw [hhp_iff]; dsimp only; linarith only [hi19]
      · rw [hhp_iff]; dsimp only; linarith only [hi20]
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (10 leaves) and Proof of `OMA.solution` -/

private def G_36 : List V7 := initFacets
private def G_67 : List V7 := G_36 ++ [⟨-2520, 3000, 2000, 3000, 2000, 2000, 2000⟩]
private def G_68 : List V7 := G_36 ++ [negV7 ⟨-2520, 3000, 2000, 3000, 2000, 2000, 2000⟩]
private def G_69 : List V7 := G_67 ++ [⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_70 : List V7 := G_67 ++ [negV7 ⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_71 : List V7 := G_70 ++ [⟨1530, 0, 1000, -2000, -2000, -3000, 0⟩]
private def G_72 : List V7 := G_70 ++ [negV7 ⟨1530, 0, 1000, -2000, -2000, -3000, 0⟩]
private def G_73 : List V7 := G_71 ++ [⟨1370, 0, 1000, -2000, -3000, -2000, -1000⟩]
private def G_74 : List V7 := G_71 ++ [negV7 ⟨1370, 0, 1000, -2000, -3000, -2000, -1000⟩]
private def G_75 : List V7 := G_72 ++ [⟨-2300, 3000, 3000, 2000, 0, 3000, 2000⟩]
private def G_76 : List V7 := G_72 ++ [negV7 ⟨-2300, 3000, 3000, 2000, 0, 3000, 2000⟩]
private def G_77 : List V7 := G_68 ++ [⟨-2700, 3000, 2000, 2000, 2000, 4000, 2000⟩]
private def G_78 : List V7 := G_68 ++ [negV7 ⟨-2700, 3000, 2000, 2000, 2000, 4000, 2000⟩]
private def G_79 : List V7 := G_77 ++ [⟨1755, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_80 : List V7 := G_77 ++ [negV7 ⟨1755, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_81 : List V7 := G_80 ++ [⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_82 : List V7 := G_80 ++ [negV7 ⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_83 : List V7 := G_78 ++ [⟨-215, 2000, 1000, -1000, -1000, 0, 0⟩]
private def G_84 : List V7 := G_78 ++ [negV7 ⟨-215, 2000, 1000, -1000, -1000, 0, 0⟩]

private def L_32 : List Nat := [1000000,0,0,23162,2,97285677874225311124596,112821631061501123996698,20,128036,2,11968,64019,1536038,7,81984,128017,576019,64021,192022,192042,192045,320003,7,17856,64011,32020,32022,32040,32042,64045,288073,7,3648,56013,8016,24022,72044,48046,24047,2304108,7,32064,128016,320021,192022,576044,384046,192047,128001,2,11968,64011,203,1,99,206,3,99,107,111,2304090,7,42048,256017,64020,192022,576044,384046,192047,2304076,7,20928,256016,64021,960022,576044,768046,960047,384009,5,9792,64013,64040,128044,64047,172806,7,10176,17617,6421,48022,4842,24043,48045,51726,7,2001,16918,547,2538,14955,9004,13999,139,3,99,104,111,48018,5,4224,8017,8040,8041,8047,384044,5,9792,64021,64040,128044,64047,384050,7,24384,64017,96019,96023,160040,64041,64047,64033,5,4416,32011,16019,16023,16040,256122,7,2176,24017,8021,72023,24042,88044,8046,174,3,104,107,111,21,4094612206,1829696362,6109893731,4941763693,2085954836,4467848490,415946030,1989969263,546522595,10911360490,3634976237,379155950,8986543599,1271830760,20816304367,6120217130,9541847597,4536064683,8094182060,16550951599,18246294319,1,16315008,36,147456064,7,42048,256017,64020,192022,576044,384046,192047,6,132468736,47131472,13528661,330381975,381794024,397274540,18433025,7,3648,56013,8016,24022,72044,48046,24047,7,388668237,562804432,1127945681,1542286675,398061591,33100652,345301295,147457026,7,32064,128016,320021,192022,576044,384046,192047,7,137899456,246895312,987694612,733185111,75381930,1014503084,93025838,98305027,7,81984,128017,576019,64021,192022,192042,192045,6,173439893,418953111,127500264,58533482,287160300,432038767,20481028,7,17856,64011,32020,32022,32040,32042,64045,5,156826835,270922135,230531368,197423597,237578223,16384261,7,2176,24017,8021,72023,24042,88044,8046,7,1527085838,864112977,416276437,806985559,165938029,64870702,134366383,8193030,2,11968,64019,3,130959755,93732244,9468375,4097031,5,4416,32011,16019,16023,16040,6,127429973,117642986,115260011,274259564,103362670,594249263,8192072,2,11968,64019,7,406356173,255043025,254860181,199300695,52384425,14260846,260986735,8193156,2,11968,64011,4,392444299,426270679,502634216,166054383,3072068,5,4224,8017,8040,8041,8047,7,564860045,397265233,829647763,99820522,398906220,347066605,182120431,24576073,7,24384,64017,96019,96023,160040,64041,64047,1,194064239,288768266,7,341952,368017,16021,1584023,528042,480045,96046,6,63466496,152377233,103457941,148924055,202370915,294171501,1638471,4,2752,12823,12840,12847,3,14566613,43137064,4843050,3074307,5,4224,8017,8040,8041,8047,4,463642147,192470699,189412525,656962863,327938,3,192,2583,2604,6,847211467,50074900,279361943,442965098,36625582,908495343,327755,3,192,2583,2604,6,84341205,60554711,147423146,94319916,48043118,790839151,1638476,2,2752,12823,7,393533069,384296209,369542229,57227095,414373352,194505385,176491823,1638669,2,2752,12823,7,64464640,328395405,23284432,144832599,38161000,74368556,580738799,73730317,6,131136,64013,64020,192023,192046,384047,2,87702120,206584298,20480270,7,448,32013,32016,64023,64040,64044,32046,3,2832916,325606444,155256814,18434318,7,3648,56013,8016,24022,72044,48046,24047,2,414066263,236436719,21504079,6,27456,40017,16020,24041,48045,48046,7,120559949,229575252,285150805,239977175,174445481,46863022,156939951,18432272,7,3648,56013,8016,24022,72044,48046,24047,3,92731531,350369485,91750767,20481035,7,448,32013,32016,64023,64040,64044,32046,4,625854605,1163600,60738595,616897644,147456078,7,32064,128016,320021,192022,576044,384046,192047,3,392891221,244293483,318473583,147457157,7,32064,128016,320021,192022,576044,384046,192047,4,441037845,32358231,117757674,597208303,147458309,7,42048,256017,64020,192022,576044,384046,192047,5,321825745,600350627,180239082,256198444,1347089007,147456273,7,42048,256017,64020,192022,576044,384046,192047,6,1171467147,129471081,145921898,36147757,259734830,30689711,4096264,5,4416,32011,16019,16023,16040,7,84096512,80806288,20770580,111134294,406577960,573517545,650357999,24576259,7,24384,64017,96019,96023,160040,64041,64047,7,337726861,770860372,811253973,56060567,354728808,415412778,932205551,8192274,2,11968,64011,5,676057187,163299754,11031403,290643308,358869487,21505037,6,27456,16016,40021,24041,48045,48046,6,223100814,6622165,171510251,82856428,72582766,567734127,28673043,5,35648,96013,32041,64045,64046,4,40673706,163730603,431378348,612725935,8199180,2,11968,64011,4,64631253,112569067,64391597,186595374,49153036,7,47232,104013,80016,216023,120041,72042,24046,6,361147531,76965460,130626025,57326698,77348013,140031983,2,26450716666799,347940884253679,0,15,3925631850,32166777711,3631838506,25065211183,10108261717,1109345646,1101960686,2921372206,7434177130,3327519405,3784809134,3197147823,39377185581,1346231151,25951706031,2,361999104,559437441,12,269112431,19928167919,13482351274,23368985260,26008824494,90244807343,23105694508,19852462894,29622688559,14536985518,55429270447,68564511727,1,19874368,9,1381610351,3556721839,12316894679,740715180,4015086254,9361246895,11411401518,362584943,1373891502,1,359663104,8,4357608751,7988803031,5567609514,23214619311,13318179630,9536084783,2597850030,11630623663,2,86761152,271278081,16,25005270127,2465653935,26237990371,27201833192,11149355242,35969260,11823999658,34706455212,19360762542,82542185135,60610202412,30545054510,160979467055,61852003183,5821021102,40423426991,0,18,2993501039,1492022378,1457620079,2284778794,2543019349,2550584686,4133111255,7274391022,3824440815,13833906410,1334159918,21296462383,11760200303,1864977069,2284907182,19239041711,6904982317,13455014702,1,214016256,20,2906600149,1620136815,5749367919,24208577751,3515786602,5691766125,24017651159,8713033194,2385786351,924428523,5384591596,14918953198,18201733674,71419738671,6177139370,9871063724,16122067631,6335146734,6745402157,1541540718,0,16,8102610031,684684629,5637223767,15969699306,3766293997,11078858222,3357177327,3267111594,8624466604,867875502,222939823,17269975788,15634877230,54542957359,6109866926,19234331567,1,75111872,19,4118872938,14624429167,4992910551,8768652586,17945564463,1607927127,1509459308,26289591767,19705628136,24794514922,48848958959,6727039528,25445882410,4148570668,109615565359,4658264748,113003182,828369708,23433390895,0,19,7312213,178991978,3011580949,12250678504,4721112419,2413847916,1897231726,18623915375,25763530159,16080790999,5618443754,7832638957,7532841514,7227525677,6529133228,18706127535,27379149615,296971182,4332534703,1,94173248,13,6319174378,2698151023,3155850538,2681046319,16201729495,5494838762,21391644141,10974812778,6336334506,27343522479,23549709102,2029771631,10108656558,1,277888448,6,21954931370,2277305005,86192646831,2388614062,4053527471,62736858095,1,5089601,20,34628293354,3855405935,2254771498,708793643,1643877677,4154623319,3944940904,4434519407,1548654039,16638031338,23942694382,16516879855,16387819747,14937446954,213371438,63434295855,29781924463,7078316714,24165780143,16251448110,1,115569472,17,2457219818,1834447722,840320042,1049334894,10428974295,10663064815,694080814,1469601128,12195730903,26490377706,1395033581,64041854447,33586068010,85114341935,14124272303,21174827887,14150380527,0,17,4395873391,932386083,9547785580,3831698798,145896815,7019165162,12699575790,14757026019,10239711790,315755178,4904909484,317135534,23989529263,12664601324,12780686124,59244194607,1889176495,2,8508928,4503745]
private theorem ok_32 : checkLeafNats false 21658 G_69 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,44281,51875,6,118411317641914217448563,149346121994748252662920,53444684741931707931692,3739386680321564998684,74113671629445863097479,149406848385907325918259,20,48036,4,4224,8007,8021,8041,112038,7,6656,16007,8012,8021,8022,16042,24045,134403,7,7488,19207,12813,12820,9622,19242,28845,528073,7,6336,104013,8016,72022,48044,96046,24049,14976108,7,251712,1408016,448021,3840043,1536046,384048,768049,48001,4,4224,8007,8013,8041,203,2,70,111,206,2,70,107,2112090,7,33216,256017,64020,288022,192044,384046,96049,1152009,6,23872,224013,32020,96022,128042,160049,345606,7,20928,12812,22417,96022,9642,48043,96045,142,3,70,71,107,139,3,70,71,111,48018,4,4224,8007,8017,8041,2304044,6,60608,64016,256021,192022,256042,320049,7296004,7,696768,1344006,64012,640021,768022,1152045,192048,1920050,7,141888,832007,64012,128017,576023,256041,192042,384033,7,24384,166407,51213,38416,115223,51241,38442,2880122,7,42304,160017,64020,480023,512042,288046,352049,174,2,71,107,22,1137659946,9576956295,8233681295,15476240791,2703933869,10956620266,12690289131,7943700973,2724225521,296751825,577876751,1997357930,11491009488,16488256468,2115322862,9908605937,4701308010,4806124653,5226014186,11409857130,439433898,260340589,1,140604416,35,135168064,7,33216,256017,64020,288022,192044,384046,96049,7,139882496,116771085,310967889,209599593,90870957,65541614,88100336,33793025,7,6336,104013,8016,72022,48044,96046,24049,7,963236039,1039139660,1018629901,106791313,308154327,437563113,72153200,958465026,7,251712,1408016,448021,3840043,1536046,384048,768049,7,510642631,837832076,948563984,1102790420,552155479,620689833,112820778,7169027,7,6656,16007,8012,8021,8022,16042,24045,6,24909511,73555219,260132375,54683946,295234989,62018353,8602628,7,7488,19207,12813,12820,9622,19242,28845,3,11485067,9395597,89336343,184320261,7,42304,160017,64020,480023,512042,288046,352049,7,854850316,565187213,168794069,459001303,58613289,220422766,68075057,3073030,4,4224,8007,8021,8041,5,68808198,95484877,54276948,8652142,802993,24577031,7,24384,166407,51213,38416,115223,51241,38442,6,31307724,30321617,214958058,4769771,449559277,176389489,3072072,4,4224,8007,8021,8041,7,89808064,557164683,21421841,308040659,214903063,299163116,1441905,3073156,4,4224,8007,8013,8041,5,92629965,165697300,299707287,245644527,17905777,3072068,4,4224,8007,8017,8041,7,680935303,490513,649614676,714544277,299716521,59812394,202953261,32768265,7,37312,16012,32017,144023,80041,48042,16046,7,50168320,388088390,148040716,166617109,193505431,388616681,289648,3074307,4,4224,8007,8017,8041,6,30515526,86849419,10841485,90218967,268290861,246149425,368640258,7,231872,192020,1920023,256042,384046,960047,896049,5,348022215,146284235,610244751,332748759,391932717,368640074,7,231872,192020,1920023,256042,384046,960047,896049,3,14413830,4550637,16678833,1638475,2,2752,12823,7,576442444,479607053,20849296,50990359,46568298,73031084,20971438,1638668,2,2752,12823,7,61181568,132657607,286863757,56476113,3187946,174874092,14043757,20646156,7,32832,7693,28180,58903,56365,48686,25648,2,61408327,205004461,64512269,7,10368,88013,64016,168023,24046,384047,72049,4,316607238,160910285,492546799,103371569,33794317,7,6336,104013,8016,72022,48044,96046,24049,5,245373063,239820107,646576983,152060333,35139632,21504078,6,27456,40017,16020,24041,48045,48046,7,24783047,206101645,89625236,21730135,742777705,114635050,195399089,64513167,7,10368,88013,64016,168023,24046,384047,72049,3,252893998,108885039,118298865,33792272,7,6336,104013,8016,72022,48044,96046,24049,3,229570118,168083213,33840622,64513034,7,10368,88013,64016,168023,24046,384047,72049,6,73889670,229256845,76088656,249097238,94167213,146223663,958464077,7,251712,1408016,448021,3840043,1536046,384048,768049,5,155920533,184441771,117001389,146468078,146434033,958465157,7,251712,1408016,448021,3840043,1536046,384048,768049,4,81973333,245218027,75365485,231543985,135170309,7,33216,256017,64020,288022,192044,384046,96049,6,72210695,52515341,307637972,352848663,238914095,6803569,135168273,7,33216,256017,64020,288022,192044,384046,96049,6,293681158,22983751,232424470,180789610,57873963,37023021,24576264,7,24384,166407,51213,38416,115223,51241,38442,7,43146752,357384903,116443339,27988052,575726697,80403053,2643120,122880259,7,141888,832007,64012,128017,576023,256041,192042,7,91596032,416523335,131485773,273553684,354437994,295214699,534108141,3072274,4,4224,8007,8013,8041,5,651173830,251879594,3093995,117457644,80116529,21505036,6,27456,16016,40021,24041,48045,48046,6,61765510,11310353,4055082,14770092,32018286,11547313,28673043,5,35648,96013,32041,64045,64046,2,342489003,163942061,3079179,4,4224,8007,8013,8041,6,16694421,110362327,636650,134197101,97145646,159182961,49153035,7,47232,104013,80016,216023,120041,72042,24046,4,537529547,287313615,84707415,60111725,0,0,14,7347970474,3687178708,2659636077,2540856431,1148265841,1917105646,1979647471,48466606,1220807345,5551389549,4209982321,2607786926,5462780847,3819129777,2,470065409,288659394,5,1409125041,7577869165,9749580718,4420979633,1237130353,3,229355137,458243328,120165891,12,21621690861,1115722606,1009804529,1524917617,1171101165,5078439406,9535026673,4432923313,9664326509,4517223342,2623769519,533118065,4,44427652,78393665,59933507,277009154,9,4956512682,4829160942,622814705,613972657,1328696045,854387565,1605536622,3013663601,1071274929,5,5993668,226500609,85883840,72662147,50042818,16,3619340695,21214683626,1215259370,4232848109,1542427439,6821802858,7720571991,1793565998,2078889454,2781215409,14089825135,1246731182,31154011055,1789361073,4266830833,1932713073,3,293107009,104648899,30465474,13,4966248855,10148475306,14290006445,28223922669,6918915053,2933900589,1594955244,4269590001,495192749,3249527726,643210161,4801088497,230386801,3,43934400,143117955,137339714,14,9079980461,2130473457,8404525805,1497813745,9300960110,5466956785,639391021,823285230,8144610801,3175422832,2783542129,1336466350,7291771823,105868337,3,174866565,342552064,87270979,12,3194495470,2003739630,107185201,332584238,1787942257,895841770,11745908206,315280045,2177329901,2294360945,2673757105,231427185,4,126342913,34238976,38027011,28073410,15,7742980561,10876469719,1069277678,1700873047,2282939343,2295047274,1340503281,833275178,19153556951,12439426543,6578689521,1530362543,13137484654,4135926641,782892145,2,149833089,49447683,19,249754007,6307271150,5711983406,8096904046,978805617,1308410862,1090004017,336655466,231912559,4226713067,3614819820,10330076654,3925124593,4532738670,6626413293,1957862253,2038528881,406834096,279403633,3,269045124,129737857,5805187,8,1239679402,3908989358,3568390957,6648456685,9879726957,1178151793,11196996526,8605584305,2,53485763,308635266,3,611736429,81992689,1031507057,5,4574788,40027649,280535232,150739139,24700610,17,2820379025,18419044845,4741145292,6925714154,11752501995,3549688685,3149853553,5827118125,721626161,3146323373,3134469614,4365624817,409451373,1977777007,6256151470,6268636081,565857393,2,64992773,182444354,10,5460754862,8899068887,1948189806,4933846487,5251171821,660535985,3804240749,1147960177,467123118,371395505,3,49389829,11751553,124374722,16,1590117166,2467177265,4344779626,875836458,2977391726,7951934575,1916843377,9437144558,1875125745,866515631,1166994097,7889095403,2415725294,2954181486,2397678449,1170860977,3,33674117,37186497,82544323]
private theorem ok_33 : checkLeafNats false 21658 G_73 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,115824,31015,8,62613236700757783407680,149371515223917662035022,71312085755576541912199,94520256541599770631174,88893006538462113875082,108867738152673986817093,79197986222115146220703,113263889356300864541948,21,128036,2,11968,64019,112038,7,6656,16007,8012,8021,8022,16042,24045,192003,6,12864,48007,8013,8020,24022,24049,896073,7,8896,166413,25616,102422,153644,153646,25648,7296108,7,97344,640016,448021,1536043,768044,768046,384048,128001,2,11968,64011,203,2,70,111,206,2,70,107,13440090,7,204864,1600017,256020,1536022,2304044,2304046,384048,384009,4,9792,64007,64013,128044,3264026,7,47424,320017,128020,192022,576042,480044,480048,1856006,7,108224,160006,256012,576022,64043,288045,96049,142,3,70,71,107,29195,7,4614,11143,1613,84,214,17708,4849,128018,2,11968,64015,384044,4,9792,64007,64021,128044,7296004,7,696768,1344006,64012,640021,768022,1152045,192048,1152050,7,88256,576007,64012,64017,384023,64042,64049,1152033,7,78272,576007,128013,128016,384023,64042,64049,3520122,7,17344,64020,576023,960042,256044,416046,576048,174,2,71,107,22,14874497419,2346185111,25980961229,25159545297,22066450901,1257116119,10739507690,15262446059,1634628305,6421508913,7296689201,535655511,1225925908,7874143537,7717541354,10786289,6114114221,1326946992,2881678001,6715042609,4409506669,2982075313,1,1073600,36,860160064,7,204864,1600017,256020,1536022,2304044,2304046,384048,7,849322829,1477667855,496975761,866304405,146039383,58239405,108760494,57345025,7,8896,166413,25616,102422,153644,153646,25648,7,337929740,2556627983,988989072,188510164,211835607,14843820,59757680,466945026,7,97344,640016,448021,1536043,768044,768046,384048,7,876630091,1090845261,1166342097,1201716373,386034263,228526506,121223408,7169027,7,6656,16007,8012,8021,8022,16042,24045,5,40909831,15433548,181325719,302461677,19704432,12289028,6,12864,48007,8013,8020,24022,24049,2,92323661,167091479,225280261,7,17344,64020,576023,960042,256044,416046,576048,7,970551430,133655309,379357841,748330901,1090772055,9254572,409853359,8193030,2,11968,64019,4,59509325,67255188,33806551,5390256,73729031,7,78272,576007,128013,128016,384023,64042,64049,5,71355399,75838988,42049877,49290603,61448045,8192072,2,11968,64019,7,326312007,146949389,774643600,658885585,336161303,102351146,48915117,8193156,2,11968,64011,4,65103499,195162068,143512919,3973489,8192068,2,11968,64015,7,1638579855,737905616,118211281,87635477,9292183,174449386,68985648,73728265,6,88256,64012,64017,384023,64042,64049,7,272412806,525414476,360127693,121504405,389681431,106357421,190384,8194307,2,11968,64015,6,152646350,164702357,18369196,352561453,173773742,74801520,327938,3,192,2583,2604,6,471950727,449548047,354135959,218425709,136901808,173077361,73728266,6,78272,128013,128016,384023,64042,64049,2,142334535,26402511,327755,3,192,2583,2604,3,3122635,66299757,9343792,1638476,2,2752,12823,7,498153996,517113101,49289173,64864023,185234538,40380653,103502000,1638669,2,2752,12823,7,166944327,325826189,366565904,466196177,3233430,21171306,119302700,20646157,7,32832,7693,28180,58903,56365,48686,25648,2,22220742,260555821,20275470,7,1152,17613,27216,48023,4846,163247,28848,3,129723462,1038,183737772,57346318,7,8896,166413,25616,102422,153644,153646,25648,6,202896263,931533387,145880269,75330576,290752855,140011631,638976079,7,826944,1184017,512020,288023,1728045,1344046,96049,7,289397191,411193293,168699537,52636245,254796375,61659178,403334445,20276368,7,1152,17613,27216,48023,4846,163247,28848,2,128083438,43110384,57344273,7,8896,166413,25616,102422,153644,153646,25648,4,194046534,791117,265662318,67388912,20276235,7,1152,17613,27216,48023,4846,163247,28848,4,287038989,78944976,484367788,218604463,466944078,7,97344,640016,448021,1536043,768044,768046,384048,6,25187148,83033813,152185899,83162413,52945966,79636464,466945157,7,97344,640016,448021,1536043,768044,768046,384048,2,229001813,96644272,860162309,7,204864,1600017,256020,1536022,2304044,2304046,384048,6,353366982,31494481,355620692,275200364,89703854,34124657,860160274,7,204864,1600017,256020,1536022,2304044,2304046,384048,6,38224134,445494791,51353805,59773332,376181292,149639409,73728264,7,78272,576007,128013,128016,384023,64042,64049,7,566864331,11912396,184249936,300037137,18146774,11677802,240715949,73728259,7,88256,576007,64012,64017,384023,64042,64049,7,988556935,289434124,724507341,275479249,178438742,236937002,293942253,8192275,2,11968,64011,4,426962502,244621127,91609258,153588075,212993037,7,277312,160016,384021,96023,576045,448046,32049,6,118262214,68649806,15068181,16762925,11027502,10484912,1277953044,7,1610688,4288013,64020,576023,3456045,2688046,192049,2,125473323,203933228,8199180,2,11968,64011,5,113386133,14669527,167085293,32496814,115090160,73729036,6,78272,128013,128016,384023,64042,64049,5,20469894,100617751,27462637,70967664,153778481,0,0,12,9550442967,1565970925,6729056753,1218147151,354903511,805090794,29562353,1045224110,5107374959,139647857,3283692462,364993649,2,516622593,103382658,2,8899505070,2113448880,3,234851139,230349892,183430786,3,37338636781,5431391726,54889585,6,96755139,550945665,16509060,30514565,6771840,464201346,5,1469306352,2058562221,63196078,1492560880,92458033,7,2379718,74027779,439388801,25559044,43202757,175187328,43680647,14,2743091607,2119455146,3943862734,465273687,2097025898,1239614574,1724503153,2830837015,1974105390,2029364588,3994408430,3750270449,392764336,192773169,2,384581122,103416199,15,19331142060,805581230,5629190603,45173158381,816787953,12647420653,50885488,826807406,242631793,9557112279,4451370477,406149997,5826321265,785263534,474475569,4,200398337,83347588,36005317,178590919,17,5950661036,7465206190,4079350253,1870062064,450777904,1733342061,7616836462,1012171733,1530233901,13056828656,5846959473,8766498288,598596272,904510193,4162890541,282147633,773815214,2,280857027,318626948,14,1498145201,5192696302,876069678,10966129,509805869,6526318,493811056,1281463767,10753521134,346072560,2199460653,3770174254,1707387824,284310641,5,69086787,323858689,48509444,6951554,94518279,14,1756934604,8653410769,30154686935,956756458,52249223660,7341446487,2181813740,12985050605,4144473584,609634992,12107987761,395324270,238967729,4640824305,6,20448006,458623875,157728196,120875333,96295040,407963655,13,14343737773,741343665,301650798,1096745840,2697995181,1006552109,372548654,332014705,2429232622,3943384560,4645346093,2098592625,359238705,7,86548678,85744067,330321537,85535620,3112069,56833856,70229063,11,3814998444,3000844718,12237828593,6506468589,9712965101,1551882925,5614144302,2811341677,1995606897,10950482862,4074146736,4,133892099,86142213,169020096,283271362,4,1197520366,553936368,112011949,68357040,5,100336771,183562244,208878853,72255552,279416071,17,6330556842,639705515,8160199115,36814373357,20454109681,5815149291,3656401677,7812817773,2857251885,210093166,901477489,1152910765,3047118295,2043325105,472345329,9547549549,7354035057,3,129304579,129093185,38365959,9,183288238,11031896557,4634870743,7405618647,4387149293,913126897,6363364205,134667184,7244849,4,150976451,291851905,27364480,42884354,17,206045610,19729047983,19490456014,7338443244,1370829294,10569970476,5238477614,13461377900,2716533674,1461826670,9160004908,15603844588,3774129646,9900407468,27853142828,2281782192,3786222577,3,154179142,418947841,237185792]
private theorem ok_34 : checkLeafNats false 21658 G_74 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,0,59359,65671,2,1835647435434708593764,95225605569719767712917,20,128036,2,11968,64019,2048038,7,133312,320006,704007,256012,192021,192045,256048,6144003,7,449856,960006,2112007,256013,448020,576045,768048,1536073,4,34752,256013,64020,192049,512108,3,14912,64021,64049,128001,2,11968,64011,2457675,7,15168,614406,102413,140820,614444,307248,115249,96334,7,65350,30919,12044,4117,6893,12080,17009,1536090,4,34752,256017,64020,192049,384009,4,9792,64007,64013,128044,384026,4,9792,64007,64017,128044,2048006,7,133312,1344006,704007,256012,192021,192045,256048,96270,7,65350,79047,12044,4117,6893,12080,17009,768011,7,5568,192006,288007,32013,32020,288044,96048,128018,2,11968,64015,384044,4,9792,64007,64021,128044,512004,5,49472,192006,64007,64021,64045,2304050,7,186816,1152007,128012,192015,128017,768023,192048,768033,7,58944,384007,64011,64013,64016,256023,64048,2304122,7,26304,64007,128012,192017,768023,1088044,192048,25,166731782,3592687623,14997070215,6722060685,2724774292,10995339671,9702687149,17657946567,8217469389,6513250797,5779591664,24494191313,8950899440,33222820623,8196887341,5998572336,10163561325,10913747953,4792935472,1600943188,6519182640,1016640877,1652639216,7240854317,3350608752,0,35,98304064,4,34752,256017,64020,192049,7,242112199,2118621387,877163916,44422669,392497297,494350871,129886064,98305025,4,34752,256013,64020,192049,7,146871168,372592962,12753158,426745799,34710028,634943823,209461357,32769026,3,14912,64021,64049,7,225598336,787665799,211224845,399343887,38908629,307485527,52447728,131073027,7,133312,320006,704007,256012,192021,192045,256048,4,495207943,78800919,261328877,36867185,393217028,7,449856,960006,2112007,256013,448020,576045,768048,3,311058443,5790285,100895639,147456261,7,26304,64007,128012,192017,768023,1088044,192048,7,288720770,302186705,572327700,814555157,136525271,20694380,119643054,8193030,2,11968,64019,5,234355846,142919117,32155348,79248535,6421488,49153031,7,58944,384007,64011,64013,64016,256023,64048,4,180396039,121070476,139672813,43633329,8192072,2,11968,64019,7,321224455,788861388,887560973,9407377,297583767,40170796,5220400,8193156,2,11968,64011,3,76975309,35635860,43432496,8192068,2,11968,64015,7,698820103,854752716,826965709,86318292,339033367,289433069,63390320,147456265,6,186816,128012,192015,128017,768023,192048,7,52250368,561284166,46092433,233909781,446710551,165217837,19239216,8194307,2,11968,64015,4,124684743,80375251,76885719,445159725,327938,3,192,2583,2604,6,428942727,119313227,441584015,36635092,293908567,456659117,49152266,6,58944,64011,64013,64016,256023,64048,2,141645190,8572528,327755,3,192,2583,2604,5,23071505,233478167,1557613,21646958,33867057,1638476,2,2752,12823,7,116397190,664509196,497444621,160067792,61724460,17316270,52912,1638669,2,2752,12823,7,429083911,506103181,384273105,308005717,98217175,34923632,27684273,13519117,7,17856,96002,22417,12820,9623,38445,28846,2,90837958,136001035,29491470,7,3264,12807,51213,38416,153623,217644,38448,5,63291462,654480071,123441741,5313680,91734193,98306318,4,34752,256013,64020,192049,6,165487238,91993351,42760017,71000468,715824855,146421356,258048079,7,333504,480017,224020,128023,736045,544046,32048,7,84665927,95937677,562818451,313400212,191677207,22525293,11031856,29492368,7,3264,12807,51213,38416,153623,217644,38448,1,212695473,98304273,4,34752,256013,64020,192049,7,753600774,201919632,33437585,99555669,480008279,413538796,131608496,29492235,7,3264,12807,51213,38416,153623,217644,38448,6,141683526,117710087,1302177675,64491092,56264429,44497776,32768078,3,14912,64021,64049,6,293700871,78508620,110584533,128351831,330403053,168052721,32769157,3,14912,64021,64049,4,712375239,446943767,510313389,350336049,98306309,4,34752,256017,64020,192049,4,104940230,156303447,448699565,310179889,98304274,4,34752,256017,64020,192049,6,658012934,556954951,296910733,195883668,484515052,143005936,49152264,7,58944,384007,64011,64013,64016,256023,64048,7,318399174,341837580,305445517,71353232,270474135,51765165,82336432,147456259,7,186816,1152007,128012,192015,128017,768023,192048,7,187105222,527893511,53986700,886146836,809767573,82929196,148776880,8192275,2,11968,64011,6,376078214,870003783,55147601,212301549,117508592,56085105,258049037,7,338496,192016,448021,128023,736045,544046,32048,5,58055750,43284,27803095,102489837,7669296,8199180,2,11968,64011,4,120843847,34717580,40646163,122787245,49153036,6,58944,64011,64013,64016,256023,64048,3,52391051,20535117,62713431,0,0,11,8825704880,987062733,7857062384,5655220973,706700400,7922173421,14055265777,1938860912,1108786224,3102121009,3038760049,1,161125376,6,2877674477,24192648663,5070284270,4052863793,262212464,2790055025,1,608720768,10,557756848,5278011852,19073024493,5278057453,2178647024,20528743917,4471592433,7856614253,52358192,3689761905,2,146128769,222224896,4,2700702128,3427263469,422966769,147823664,2,89547073,168622912,18,120643980,3479785879,37224567213,4605825456,15277040077,9418469872,39371530737,3514028784,360059661,4614050669,5993051223,7613416727,1335661869,717006128,1699010032,52345883437,4496403312,12561706097,1,401119232,16,1478123916,827224465,299254192,7822250417,10634019279,26688422381,4636852720,115938093,13322359789,795321456,5181842925,3840060269,5089823600,47795248,1345162289,1567100017,2,207912961,146326080,17,1153999253,13210710445,484209072,12400775628,7574913489,9045082608,1224708593,4080923505,1609770065,2010846320,4382905645,4459959601,10017622829,16979585841,3965381488,1590848560,8566996017,1,113162689,16,6286115245,5288731120,1506537969,1082458903,1756013425,1633997905,2657829998,5857506605,2498225457,135095767,2823198189,3188307438,3457611249,1246841649,1858780016,273411121,1,103532673,14,495915437,4803006896,10071511505,1939956208,435778416,250135409,1357874263,371766381,768816432,621680087,3581900273,73714477,1022364720,582761585,1,51745281,19,62480561,2537968013,31609232,2589643181,210948528,1529258445,7007998416,4358984176,4965036784,388535085,925180785,377066545,36582704,789214702,1130350064,3606492657,3924618093,1696340848,839736177,2,265468865,55786560,12,7041634737,25105990125,3704836592,16282764269,871060464,122799575,8063546861,9458857454,573052401,21170629485,6366124912,2438986865,2,218802241,1842496,5,4534969837,2181327665,1365179245,418606128,570997873,2,637619265,13437248,17,38310064,10842443953,4510810509,1834443184,5569520049,11191280077,163094993,41090666989,5434737136,6430167789,1315308400,508232561,3841234413,2669942257,7826840369,13166685037,3817679728,0,11,1440588208,1281544625,9303745005,5244285424,585404913,785953520,811234391,3210606062,5674154801,8741247853,92519280,1,130845569,19,5495259185,950727088,9630433740,13734953429,12076806637,3916771824,326365964,13460157229,1189327664,7796474673,176022609,682570864,859596081,5216110039,1342961136,346606385,9272814445,2603789168,3540409457,1,5394752]
private theorem ok_35 : checkLeafNats false 21658 G_75 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,0,69732,68153,4,149409776432136317105154,5902109439685429832785,75080470187453537877176,92126838228388023420026,21,1024036,3,95936,192021,64049,1024038,4,66112,64021,512043,192049,12288003,7,962496,3072006,3072007,512013,320020,1536048,576049,1536073,6,23232,192006,256013,64016,384044,192046,1536108,6,23232,192006,64016,256021,384044,192046,1536001,4,145344,224013,32016,96049,382155,7,94854,28749,18772,31339,109868,15022,39984,206,2,70,107,512090,5,11072,64006,64017,128044,64046,1536076,6,23232,960006,64016,256021,384044,192046,384009,4,9792,64007,64013,128044,384026,4,9792,64007,64017,128044,1024006,5,66112,512006,64021,512043,192049,142,3,70,71,107,768011,7,5568,192006,288007,32013,32020,288044,96048,1536018,4,145344,32012,224017,96049,384044,4,9792,64007,64021,128044,1024004,4,95936,512006,192021,64049,9216050,7,748992,4608007,544012,736017,3072023,768048,96049,9216033,7,709056,4608007,992013,800016,3072023,768048,96049,2304122,7,26304,64007,128012,192017,768023,1088044,192048,23,7476498566,2613538992,3537264817,1324392844,7727309204,12056351127,12554469805,3546915248,22016414189,3287605937,8000942897,6466835308,809726832,9760220017,308425837,2608739441,2385712428,950338864,2414106096,12868606764,12024916785,1662282608,3330067505,1,70631232,36,32768064,5,11072,64006,64017,128044,64046,7,1919197890,840245644,11877265,640633748,123671788,346878128,349845105,98305025,6,23232,192006,256013,64016,384044,192046,7,532793602,306593926,333895884,1047292304,966261969,95363308,279580593,98305026,6,23232,192006,64016,256021,384044,192046,7,59027842,1408389260,1428095821,57356948,381568919,226585452,210628337,65537027,4,66112,64021,512043,192049,4,291668487,205804375,286682349,4063985,786433028,7,962496,3072006,3072007,512013,320020,1536048,576049,3,205603661,352724951,260942060,147456261,7,26304,64007,128012,192017,768023,1088044,192048,7,1411838530,596019532,154375053,146679185,11996140,146831342,179176176,65537030,3,95936,192021,64049,6,27070790,154864397,51752532,168948887,145704748,63351281,589825031,7,709056,4608007,992013,800016,3072023,768048,96049,4,89727180,27822485,112568300,191179245,65536072,3,95936,192021,64049,7,102608320,178590786,38988998,19387149,113700432,68753517,3665646,98305156,4,145344,224013,32016,96049,6,6681485,75562644,141882519,233167404,53210096,112052593,98304068,4,145344,32012,224017,96049,7,19126658,331593478,167451847,51861584,663722196,884737685,164763185,589824073,7,748992,4608007,544012,736017,3072023,768048,96049,3,23599761,76207534,113018161,589824266,6,748992,544012,736017,3072023,768048,96049,7,978807874,249988492,83085965,190006097,281685677,131441392,4280561,98306307,4,145344,32012,224017,96049,4,246421,243311447,314292589,69634737,327938,3,192,2583,2604,7,262382338,18181580,156598161,305687,176857773,140493422,260121713,589824267,6,709056,992013,800016,3072023,768048,96049,1,57122097,327756,3,192,2583,2604,6,104859783,2005644,82237589,183254295,83827180,23095405,1638477,2,2752,12823,7,283558534,616720076,584374605,88960917,186055703,295557612,41547056,1638670,2,2752,12823,7,291089026,233533766,53324877,493725968,442566673,363045932,100846704,13519118,7,17856,96002,22417,12820,9623,38445,28846,1,93049329,29491471,7,3264,12807,51213,38416,153623,217644,38448,3,291392006,17241428,28716590,98306319,6,23232,192006,256013,64016,384044,192046,5,363280642,26891782,117150349,103515854,174237719,117964880,6,154176,204817,89620,307245,307246,38449,7,268723522,101251532,174042064,221405204,172370541,61696368,95366577,29492369,7,3264,12807,51213,38416,153623,217644,38448,2,261154135,398022892,98304274,6,23232,192006,256013,64016,384044,192046,6,144505478,106525773,32764820,137702487,10968560,47085105,29492236,7,3264,12807,51213,38416,153623,217644,38448,6,63851526,370432461,11491342,350343084,20013486,67255216,98304079,6,23232,192006,64016,256021,384044,192046,6,170756482,39218823,54680341,271413591,734549932,606999853,98305157,6,23232,192006,64016,256021,384044,192046,4,229625429,182950807,659502956,120969709,32770309,5,11072,64006,64017,128044,64046,3,1042083142,8859694,162572080,32768275,5,11072,64006,64017,128044,64046,3,21718791,272747789,654550892,589824264,7,709056,4608007,992013,800016,3072023,768048,96049,7,358087756,456910349,46304273,320100716,298718637,14177584,183233137,589824259,7,748992,4608007,544012,736017,3072023,768048,96049,7,78461389,697359248,770806993,1669969388,611994797,138305712,178094705,98304276,4,145344,224013,32016,96049,5,51788934,90366033,129260395,268111852,22781104,258049038,7,338496,192016,448021,128023,736045,544046,32048,4,257699782,2955655,78057325,17684273,98311181,4,145344,224013,32016,96049,2,143058391,123930029,589825037,6,709056,992013,800016,3072023,768048,96049,3,171700423,16616981,187095,0,0,13,4921737613,11594330540,11761074608,17608954289,5757518320,2069771735,108946925,1387883248,4706753325,4077439793,3711036272,565517360,3077340273,2,249526529,254031426,6,1993966000,2341983725,16765842926,4898601772,1041247281,3774684273,2,293559489,31927680,9,1477448173,1629500270,6601442775,3701495280,6840449905,267025326,193072048,398130225,3660004465,4,18067779,100334721,152956034,168698176,6,2320888209,7312941488,1567136497,685910896,1645800305,500350001,4,46320515,204124417,248721346,123078912,18,10435178892,12206612881,3482239383,832885168,1893528368,225981265,4021261396,14273356887,1615283312,3356509297,6573565292,4446668272,21561453292,39392848684,25798654765,8568404782,3871345520,1320815534,0,15,1076609424,2967826837,96704713132,39976411565,10000781744,372023793,1065894704,59241265,289687022,519255536,17839360813,2532428592,878930800,13601102705,1275006065,4,109372291,218335169,34858114,69798208,14,5809357227,2714591664,7065993681,5601137137,4052321073,1020023854,3285030189,698848624,5901112689,6463968727,5681285933,1006508848,690318129,1474923440,2,183752195,166889730,13,1181426096,1131143664,3314316081,641283181,4203578669,6125471191,4726359534,3539699184,10865974061,1937619822,861674352,4255845233,222289009,4,49548483,145948929,85382786,90722496,19,3524948372,25341903276,1657168302,4038857136,12255175121,153019153,4391003217,10946610285,2863539313,2530903216,3219375403,503440685,114218288,22996978412,4332174124,2345958192,3435567982,985615278,1291254832,1,146127744,16,5048557969,3158712749,2903531952,258613681,2895675852,985830188,1830782065,807929196,6338196951,5240395246,2217174512,9628277484,5407165229,2466950001,356699057,1082784817,3,205428995,59471169,51742656,12,27709034924,15687106990,4797157808,3780662743,14214116846,485500400,3483462509,786529136,7766018929,539118510,1785232433,3040615537,2,126339139,62919298,6,244433713,233931889,874931696,2151213868,1607801905,415042673,3,508752579,95604930,24724160,16,11652608428,4840292781,8430416304,2435072464,42658042349,15935836656,1118262029,247542896,609555927,42234514220,32415021869,13124807533,4820802416,809196592,530762801,1205505137,1,29981441,10,1697128876,5990400430,608650733,3951425006,659437040,8222479857,3073104688,8050518897,1470204846,85691505,3,60053443,53843137,105806912,20,46483595436,1917874352,12356022673,11138285973,3330883991,66834141612,225722801,12561568876,657585262,2803221616,776721710,19511059820,713352560,9666663916,5123548654,10264742635,44161489708,21865966384,6750972784,1144859697,2,85195521,311563840]
private theorem ok_36 : checkLeafNats false 21658 G_76 L_36 = true := by decide +kernel
private def L_37 : List Nat := [1000000,7713,154000,65850,6,120148793679838172988541,78496126237617888117800,149364230266245152173072,142408011594605227572368,95272922602983806098547,23170006005316195925120,19,2048036,7,186432,32012,320021,96023,224041,32042,160046,12864038,7,832704,1280012,608021,1824042,2112045,1536046,480047,4288003,7,264256,288013,512020,608042,704045,512046,160047,3200073,7,37696,576013,128020,256023,768044,384047,128048,9600108,7,178752,128016,1088021,768023,2304044,1152047,384048,6144001,7,564288,928013,64020,288023,672041,96042,480046,203,1,99,206,2,70,107,9600090,7,118848,1472017,512020,768023,2304044,1152047,384048,2496009,7,69312,352013,16020,192040,768044,96046,48048,7680006,7,525504,192006,256012,1216017,1152045,2496046,1920047,1024014,6,5952,320006,64017,512043,128044,192046,2560011,6,13248,128020,704035,192042,512044,384046,3072018,7,278208,16012,544017,144023,336041,48042,240046,1248044,7,30912,32012,200021,96040,384044,48046,24048,8832050,7,702144,448012,832017,3648023,192040,1152042,1728046,8832033,7,672192,1024013,640016,3648023,192040,1152042,1728046,18816122,7,161472,448012,1408017,5952023,1728042,6720044,384047,2560046,7,3264,192012,64021,192042,704043,512044,384046,21,6256263572,9392300439,6743126446,29303569,4564300586,3272708910,7608075244,4000482346,4370396206,392598609,15656023,6413268266,2693526830,4181173738,11173381612,10410170922,8891378349,2865011376,7079398190,1409760112,20331439,2,29962752,27661633,34,614400064,7,118848,1472017,512020,768023,2304044,1152047,384048,7,116212544,204085324,253328401,538513239,337269160,76065449,38712688,204801025,7,37696,576013,128020,256023,768044,384047,128048,7,1227613392,1464055313,186263893,126760279,261252713,325136302,16088432,614401026,7,178752,128016,1088021,768023,2304044,1152047,384048,7,225126912,52722380,198816404,756443671,172137386,236153452,516566958,823297027,7,832704,1280012,608021,1824042,2112045,1536046,480047,4,31154389,237930071,144190317,159321390,274433028,7,264256,288013,512020,608042,704045,512046,160047,3,160811789,447195735,808813,1204224261,7,161472,448012,1408017,5952023,1728042,6720044,384047,7,69276160,137197393,204814933,509052311,397968300,236618671,86027504,131073030,7,186432,32012,320021,96023,224041,32042,160046,4,124965901,43091220,72147671,8742179,565249031,7,672192,1024013,640016,3648023,192040,1152042,1728046,5,87239308,75647573,70247511,36537517,22934384,131072072,7,186432,32012,320021,96023,224041,32042,160046,7,67340992,145497296,269526868,351029864,538934189,9922543,2683696,393217156,7,564288,928013,64020,288023,672041,96042,480046,3,117726804,58570090,96414958,196608068,7,278208,16012,544017,144023,336041,48042,240046,7,604457165,1632565135,566138517,115538666,635960492,439229101,18023342,1204224265,7,1357632,448012,1408017,5952023,2688041,1728042,384047,7,47928448,173042513,215920725,413957655,305317485,16889966,35278320,196610307,7,278208,16012,544017,144023,336041,48042,240046,5,144683861,40941527,133357101,164314479,124057968,327938,3,192,2583,2604,6,628694287,27442196,542570327,133016489,306366381,133484142,327754,3,192,2583,2604,2,45107223,68394670,1638475,2,2752,12823,7,96663820,632156756,639264277,186592215,3374378,6587564,62620782,1638668,2,2752,12823,7,31209984,316860550,252501968,269825620,95981098,366819628,68994670,1032194316,7,1595712,448017,1888020,5376023,2112045,1920047,1632048,1,136079661,246029,7,461,590,80,1175,808,812,239,4,138157581,564160108,25824815,59732400,204802317,7,37696,576013,128020,256023,768044,384047,128048,5,192870534,113086029,56297236,397035223,68084013,1032192078,7,1196736,2240017,1376020,2688023,2496045,1536047,96048,7,5436160,265609421,260755150,149389073,32652439,306033833,9171498,204800271,7,37696,576013,128020,256023,768044,384047,128048,3,83349958,86202061,116563107,246794,7,461,590,80,1175,808,812,239,4,338715853,10477582,363585580,65549359,614400077,7,178752,128016,1088021,768023,2304044,1152047,384048,6,160580181,331160983,85373483,359241132,125791087,133611376,614401157,7,178752,128016,1088021,768023,2304044,1152047,384048,4,235535189,86459181,168941871,129922992,614402309,7,118848,1472017,512020,768023,2304044,1152047,384048,5,142364305,219113172,421739991,93430442,725185581,614400272,7,118848,1472017,512020,768023,2304044,1152047,384048,6,185924749,880900259,342452908,331531758,32269743,73451312,565248264,7,672192,1024013,640016,3648023,192040,1152042,1728046,7,59129472,12859469,100305109,90289047,2689322,150058797,46519854,565248259,7,702144,448012,832017,3648023,192040,1152042,1728046,7,106562112,188901261,280392529,86354455,211889194,111683053,348997934,393216273,7,564288,928013,64020,288023,672041,96042,480046,6,127002449,1831060,159582627,82658154,170946988,165914990,1032193036,7,1341504,448016,1312021,2688023,2496045,1536047,96048,3,70291275,104083607,132452269,258049042,7,294144,784013,232020,672023,624045,384047,24048,6,25376460,61314197,14496023,2229227,134756013,17059632,42598481,7,68544,44806,32012,102445,96046,89647,44848,4,206641879,325908012,72623407,68838576,204801152,7,37696,576013,128020,256023,768044,384047,128048,2,50871309,400882839,0,0,15,301359953,1136710509,3162842414,2314909143,1803486699,520259052,1680926192,1295673581,5218986222,31201962,10587855599,3535330158,1847479152,3676851183,3173100528,5,17333376,181846466,7476483,395030340,15235845,6,5841847767,2897414830,164858544,3633519470,8067931054,1021451248,4,81817409,387847298,158881027,81884933,8,12600808943,1193842160,1935002285,2222332590,1270012781,14025104238,1357945774,171686895,5,320132992,35878721,73586306,21237507,194515781,4,1424990634,844649968,359844528,589356015,5,95778560,61436737,186828418,168864772,33632069,18,714183063,2927453038,688342062,2510632017,7151555754,2963358999,6690223587,5414491626,205248746,8871188717,1768438314,556689966,2380589740,16596482861,13285129006,695954287,12641029038,9533680559,2,139976194,164892612,18,3209326988,571134353,2354807210,3573400302,551596887,5186323309,36463728,1626445102,1305228781,12648445423,2477247021,4652403310,2965244589,4319324846,1181514415,1050446575,13598911342,506670063,4,94157696,147084417,40431234,79433093,14,13645218223,469508910,4833706863,518104174,3895932387,8603407852,11576899055,4240656623,12437654187,2510178990,5410392813,23294577453,8709380974,366615408,1,190710337,12,764519505,8818288087,7244940783,2152457712,11288582381,137529903,1770158767,9995901741,1662806831,5220359022,1034419118,1879153648,5,126687616,29665602,52334595,65114180,52301637,19,1064722839,2263990698,81552145,1836811054,2619417455,443245649,5592581230,252171437,1607013870,5609797103,398809322,8079939821,2178795759,3979512492,1035029166,957549231,11226360621,2222152560,2749729710,3,28061120,203240705,44149763,17,1871335850,33633071,572408682,1875436527,650564716,919483504,4313949676,14338602479,5773018608,399874736,11639323373,17045642029,7685364590,4386474863,1898019696,876088239,333634544,5,291426368,116575681,70590786,71423811,49875077,14,1012879791,2037879530,391050538,8915338733,1456900714,529164970,2104613549,8141392558,1095678829,17362762606,5806263214,720239599,543812592,261524528,4,151159232,255259137,104364546,3217989,4,268286637,8496220973,568343406,601922478,4,71657024,283299201,16342275,193511300,14,1958028010,74110250,4496647639,8167421419,5640599020,2354226672,653719790,3524065965,7415384750,2906909421,6254009133,13405776750,7243127726,478202799,3,162313986,298741956,71692613,9,2549773399,87823850,5835560429,736524976,2402143085,1426160494,815672176,2109131694,957983728,5,162377344,134772866,32428419,18523524,128178053,15,5657514,14335407087,8580621420,19606140267,14064297452,6975600111,1164244464,7344806572,4885629614,9129253551,179645104,17313200880,7803198253,1030388591,1663003566,4,173962497,9818690,53847875,202269125]
private theorem ok_37 : checkLeafNats false 21658 G_79 L_37 = true := by decide +kernel
private def L_38 : List Nat := [1000000,67219,0,115164,0,19,160036,6,15552,24021,16023,16046,8048,16049,1344038,7,89152,160017,224021,224046,32047,192048,160049,2688003,7,192704,128013,320020,448046,64047,384048,320049,640073,7,7232,128013,64018,64023,192044,64047,64049,3456108,7,61248,128016,320021,384023,1152044,384047,384049,960001,7,90816,160013,16020,96023,96046,48048,96049,203,1,99,174798,7,18577,26467,52908,31854,53039,5296,66097,1408090,7,19008,192017,256018,128023,384044,128047,128049,1152009,7,31296,166413,12820,38423,38440,422444,76846,2688006,6,210112,384017,896046,704047,192048,832049,2688014,7,4928,512017,64021,960044,1024046,832047,320049,2560011,6,13248,128020,704035,192042,512044,384046,960018,7,90816,160017,16020,96023,96046,48048,96049,5760044,7,140736,128017,1024021,192023,192040,2112044,384046,1104050,7,85248,160017,56021,456023,24040,144042,216046,8832033,7,672192,1024013,640016,3648023,192040,1152042,1728046,2352122,7,17664,232017,56021,744023,216042,840044,48047,311854,7,13521,35477,65898,123308,40942,24623,90865,24,3879292974,668086320,10914112364,446800750,7602226032,11161199473,1436935189,2053411886,447673391,174683217,335353130,6943765808,8858580273,6326306159,4796937708,7515215342,19873510896,12713108977,5560150574,26397620785,5515692720,10077268782,9613032240,6951721904,0,33,90112064,7,19008,192017,256018,128023,384044,128047,128049,6,48779776,14154128,36924887,113369514,1197052396,335084975,40961025,7,7232,128013,64018,64023,192044,64047,64049,7,194099392,131899021,69898512,1359363863,654905454,55743792,93133361,221185026,7,61248,128016,320021,384023,1152044,384047,384049,6,232062528,278546957,496839892,861047255,176859246,338015024,86017027,7,89152,160017,224021,224046,32047,192048,160049,5,229979541,661480343,833231596,99745711,1109662577,172033028,7,192704,128013,320020,448046,64047,384048,320049,7,2069248,115593360,699847447,114330792,34591850,28819692,391040686,150528261,7,17664,232017,56021,744023,216042,840044,48047,7,105574720,350966737,408159637,1077051735,687816428,152321839,387799793,10241030,6,15552,24021,16023,16046,8048,16049,4,156236813,35881876,109472663,2539569,565249031,7,672192,1024013,640016,3648023,192040,1152042,1728046,6,174831893,379336471,463117868,1449710,234760816,682455153,10240072,6,15552,24021,16023,16046,8048,16049,6,428733517,13314324,403559959,195241134,107105136,915052017,61441156,7,90816,160013,16020,96023,96046,48048,96049,4,227450083,67836268,103022703,416978545,61440068,7,90816,160017,16020,96023,96046,48048,96049,7,90681280,270618189,93474705,366863767,561765550,60958576,394134513,184320265,7,224832,320017,64021,1056023,96046,288048,96049,7,73538688,46164621,28179536,5752035,145683946,193190256,1198383025,61442307,7,90816,160017,16020,96023,96046,48048,96049,5,77236437,7231959,1047207212,196068078,244896816,327938,3,192,2583,2604,5,163613201,98941716,326871918,227966576,229709681,327754,3,192,2583,2604,4,585540887,195401964,65788656,810139953,1638475,2,2752,12823,7,84831872,123721677,112206160,141520611,305436906,184620012,361076401,1638668,2,2752,12823,7,12455040,321773200,422973524,811222871,554401900,212425390,145072625,18434316,7,30336,8013,72018,8020,96023,24047,96049,3,78327086,175314864,953072561,13959437,7,27533,15056,68567,31336,65324,9455,4656,2,69556396,117324975,40962317,7,7232,128013,64018,64023,192044,64047,64049,3,284185239,44138862,434965425,516096078,7,654528,704017,896020,1344023,768047,576048,2496049,7,9811200,186088976,209744980,669043223,56774639,109029552,285001905,40960271,7,7232,128013,64018,64023,192044,64047,64049,3,110130388,73640430,59744561,13960202,7,27533,15056,68567,31336,65324,9455,4656,5,623085581,385348131,674620396,98899054,67100847,221184077,7,61248,128016,320021,384023,1152044,384047,384049,1,52247406,221185157,7,61248,128016,320021,384023,1152044,384047,384049,6,645769493,387841303,2056717932,153760302,408729520,1941170737,90114309,7,19008,192017,256018,128023,384044,128047,128049,6,35012416,17724621,64493140,28222312,167260778,951079665,90112272,7,19008,192017,256018,128023,384044,128047,128049,7,54833408,264928077,288886548,609742295,505927086,501193776,1311450801,565248264,7,672192,1024013,640016,3648023,192040,1152042,1728046,7,146186240,234130256,14376149,11408343,309536232,625865322,2128175665,70656259,7,85248,160017,56021,456023,24040,144042,216046,7,64158208,1155891341,58428500,302576407,1744406186,316574191,3966470001,61440273,7,90816,160013,16020,96023,96046,48048,96049,5,977101,9566868,870020195,89189486,293000880,516097036,7,694464,640016,448021,1344023,768047,576048,2496049,2,424836844,187001455,516097042,7,625728,1984013,256020,1344023,768047,576048,2496049,5,10288533,515226796,36247470,191627248,951733745,614481,4,1088,1646,1647,3249,4,154924247,918762092,77329456,478871281,2,2649787407345,42020218592369,0,14,15655641966,10531480688,13252195441,6923908437,31863952748,13508810096,44153156977,5796427247,180978506540,75039144752,289167911729,12536802224,36915182513,8925072433,0,13,10535031921,1441039831,3632362988,5436777968,19865114097,26213833386,87353830065,45964540716,3461634864,14908558254,6145321903,10123041841,101630151793,0,14,150287472,5568656497,105288824300,21989676528,37653067249,21666110129,175611394860,72437160752,129051011889,21405199278,8012164015,13126872049,8346958896,20242066545,0,14,2041722224,10910659953,29785744855,132343092716,67517507056,170443478513,220901178156,176117988144,530477783857,2890906543,7376690160,20455545904,160999562289,252354362481,0,15,2921317489,1080964462,16109098353,13408404974,24658793968,31889090033,4485511728,79100586,20164283052,16398248622,4588808880,5949237937,21859420972,11307125678,21415701425,0,21,1167967088,5617521521,2469200977,1596015703,284091568,154941531313,4072125742,1536210284,40017442161,19940607447,65335002604,1270556144,10487842289,2811455726,58525276972,28000459567,14216031024,1379384113,10195917742,8034720752,2214947889,0,18,8377443180,15618376560,31566742385,254628912,31032665137,34932012,5175375191,10252559722,10893706606,35379451351,25753822702,30149130476,10907028142,7011146415,7675341489,6625413934,7047920433,2174864368,0,18,1748247409,1555665966,12860646508,916083824,12632081521,4173391152,9470862679,5581735383,66980103660,33287800304,93452310001,17637370540,9345821360,35066010289,16195034030,16838699951,8286596017,389749744,0,20,1768767537,27832234860,1800569712,29292114801,5685101488,893563948,3075429486,3514996010,14267385137,31290316247,12641699306,19382498798,42525644273,20000119024,2607741169,1845828270,14096939822,365595440,853011376,8403508273,0,23,3308970033,78005102,8468570993,5216060462,3926230124,1082496112,1152742513,39437948204,1060222293,46121264492,2318562671,21846169047,134657514,17941657068,2748986864,9908414705,16912394796,4788902576,37199903409,7341296432,3682991023,1815305200,27107060849,0,14,4479316846,4371158122,8047289457,3561485616,29015102935,40554079726,13358582321,11078568624,46974347953,74991127340,26294590382,26686462896,2304965680,56314735729,0,9,17333267121,20172516144,37120494385,2154822574,10804390832,6490786737,16504740912,66108439601,90515995761,0,21,950076268,15185347440,15829672817,7019529264,6128514097,1738888273,1178723626,1857729879,27644409303,55027398124,16611567086,18927830512,24816362993,1320020529,9162734254,24665406128,39307148079,18535418798,3543833585,7846165552,94542031921,0,12,5652054897,12275475376,4598068270,67824883159,101479683564,26446489070,40841287152,88505755121,6207761073,10112060208,3227900912,6053198897,0,20,11404661617,2033607792,18355238001,6352381104,373069102,957662549,14518085079,46506649068,11378370030,19345217008,45613680113,9075739306,7039838894,27257735857,96661273388,11003935535,52657384240,129274788657,15823059952,38716083185,0]
private theorem ok_38 : checkLeafNats false 21658 G_81 L_38 = true := by decide +kernel
private def L_39 : List Nat := [1000000,17514,177107,96703,4,50913897625742342411283,149367081589737040159820,79596842909358879652931,87537683035066596377677,20,960036,7,90624,16012,136021,96023,48045,96046,24048,8064038,7,551232,1120012,304021,480045,1344046,192047,912048,384003,7,27456,19206,12813,41620,19245,57646,48048,691273,6,2496,153602,89613,51220,153644,76847,3456108,6,32448,768002,128012,320021,768044,384047,640001,7,59584,96013,16020,64023,32045,64046,16048,203,2,70,113,206,2,70,107,691290,6,1344,153602,140817,25620,153644,76847,3456076,7,32448,768002,1728006,128012,320021,768044,384047,384009,4,9792,64007,64013,128044,7680006,7,525504,192006,256012,1216017,1152045,2496046,1920047,1024014,6,5952,320006,64017,512043,128044,192046,163979,7,27462,10637,10068,24426,48236,21358,4463,3840018,7,354624,704017,32020,384023,192045,384046,96048,384044,4,9792,64007,64021,128044,1408050,7,112448,64007,64012,128017,576023,192042,256046,4224033,7,317376,192007,512013,320016,1728023,576042,768046,18816122,7,161472,448012,1408017,5952023,1728042,6720044,384047,2560046,7,3264,192012,64021,192042,704043,512044,384046,22,3477946414,12083220656,7175836052,9318023575,12508279214,3655795121,9739694832,263734062,10189841200,5302219824,222807121,1716032596,1550365809,6765442352,15787374,13207991788,715262638,2567199408,1739205421,9750821678,1871563633,273238959,1,99279488,35,44236864,6,1344,153602,140817,25620,153644,76847,7,581313154,1642709131,698260556,161933009,190814295,334514730,224880044,44237825,6,2496,153602,89613,51220,153644,76847,7,107571392,1271974658,79775181,1251745935,224443477,163587690,272342382,221185026,6,32448,768002,128012,320021,768044,384047,7,428918338,353902093,1130694479,1063875796,1370674005,67684138,119245612,516097027,7,551232,1120012,304021,480045,1344046,192047,912048,5,23497036,67675925,198472407,222456557,159102766,24577028,7,27456,19206,12813,41620,19245,57646,48048,4,23821,415105367,9198576,111256369,1204224261,7,161472,448012,1408017,5952023,1728042,6720044,384047,7,753717766,521833164,409291661,143257237,908506711,578958252,113071856,61441030,7,90624,16012,136021,96023,48045,96046,24048,4,143576461,35746516,89237783,12917742,270337031,7,317376,192007,512013,320016,1728023,576042,768046,4,139769100,47279637,108663661,19836078,61440072,7,90624,16012,136021,96023,48045,96046,24048,7,60225986,565239116,872086285,44706705,271077335,97586026,184227694,40961156,7,59584,96013,16020,64023,32045,64046,16048,5,50918669,87239316,155760750,33384112,245045297,245760068,7,354624,704017,32020,384023,192045,384046,96048,7,570611906,457816076,405659792,475453396,70638250,294169197,326191534,90112073,7,112448,64007,64012,128017,576023,192042,256046,2,14774446,102392304,491520266,7,599104,192012,704017,2816023,128045,256046,704048,7,32797312,179010705,139872149,456900887,473120300,617782061,1462062,245762307,7,354624,704017,32020,384023,192045,384046,96048,5,137616518,22014929,163718637,222946094,32362032,327938,3,192,2583,2604,6,26292806,695120655,27477012,436329879,308261485,206842798,327755,3,192,2583,2604,5,7818124,270037,177650839,27189998,24598512,1638476,2,2752,12823,7,378455874,212023628,429132880,459212817,7423020,31178991,132421041,1638669,2,2752,12823,7,552276941,307257553,264838677,185443415,1044394,529704620,79556208,1640717,3,2752,12806,12823,6,194086982,79219471,685140,212564397,123505134,3113200,49152270,6,4416,64013,64016,192023,192044,192049,3,151775494,570310188,79866415,44239118,6,2496,153602,89613,51220,153644,76847,6,47468482,206074502,234580109,688988567,122778092,265330798,20889679,7,24384,9606,44817,25620,57623,48045,28847,7,251268939,121635340,380197453,83813265,199999319,80072234,114427373,44237072,6,2496,153602,89613,51220,153644,76847,4,570846086,33198541,92809584,132175473,49153035,6,4416,64013,64016,192023,192044,192049,7,48753350,387460877,101693326,3710993,33475690,79681324,112284591,221184078,6,32448,768002,128012,320021,768044,384047,6,36920966,25187018,27569292,273962135,687035308,333929069,221185157,6,32448,768002,128012,320021,768044,384047,2,10412300,351589333,44239109,6,1344,153602,140817,25620,153644,76847,6,854431878,215027084,17009425,313503319,351424365,352200494,44237073,6,1344,153602,140817,25620,153644,76847,6,253785293,857233234,18669847,78770799,41599984,376841777,270336264,7,317376,192007,512013,320016,1728023,576042,768046,7,58727872,42127565,31200145,31596311,410855469,247659822,5967536,90112259,7,112448,64007,64012,128017,576023,192042,256046,7,746160013,826549969,724390485,64140588,38353453,103400366,137311664,40960274,7,59584,96013,16020,64023,32045,64046,16048,5,114175046,151442833,9968939,367055596,103150320,393217037,7,506304,192002,128016,512021,960023,960045,576047,6,35680011,28655373,66611799,88548781,19121774,15903472,26215443,7,29376,12802,76813,25620,64023,64045,38447,3,4622805,219930349,67885230,122880082,6,189504,672006,32012,224021,192045,96046,4,96717578,88979605,71641196,69914095,44237952,6,2496,153602,89613,51220,153644,76847,2,313444439,31937776,0,0,17,4228993425,17596391854,3431317936,560509777,2143994967,84100205,2235937904,3877090605,412599598,4919387607,2335722224,1690499887,682744624,3962424238,4352252848,1335827439,258501680,1,251784705,7,6796412375,12283160045,449420080,3863694189,2745510766,10479905710,3609086896,3,209907650,288559105,274153344,10,2279441390,1084081453,8417056237,3289785838,18288798508,1127177007,9877482350,9755569070,4517084080,789879856,3,217606595,35961537,78920640,3,739533232,436810864,3872466391,3,146702211,138437954,314100353,17,10453848460,22555775383,19494887853,4636225968,995550064,4108731473,1046389844,8420598871,10866984046,185803950,3720766960,14156434156,13472434988,858032943,18799733617,1498856369,40983535,1,116182723,16,10464092556,11177615788,267977582,727487569,5023769707,5881439533,2178581806,3255584112,2003523053,8435262958,2508674544,7023323948,10112568174,10012548014,4680534960,532933680,3,99030147,37466946,130167104,15,15824495023,7317865262,1099522927,79705200,5375718575,130155823,4118164951,3939116528,8423299824,9913264941,2264599344,4977707886,273771504,2748042225,49884208,2,36145538,74338752,13,1657053613,2003849646,1115767889,360809582,784065840,8491840983,6189082095,1236440560,344840942,6634511149,3089546031,4048325486,354171824,4,47683139,50820802,21914561,6694720,16,5223883153,6923239851,17826804141,1526718895,3551355312,3367654161,360485719,892781649,5934646382,3763017175,5104657902,7100652333,2745559854,1110383600,167304240,3401645105,2,180628418,92456384,16,2423280017,13089489323,8255685038,798867888,6467023533,232871020,1015571567,328303959,5823309271,28637083116,17398826479,5989505773,3089636144,769653613,3082349487,6010342513,4,321868483,59857730,104275585,304056128,10,164450735,9948251118,19538023917,3017418222,3316778480,8081177453,16701406062,3063130992,11144706990,7757937584,2,164660035,399931522,4,1079153774,4246485870,76270510,36158512,3,201296963,495716162,142633152,17,1909043630,2837570327,632337261,13190202350,8023081968,3331445844,619054382,866768176,6286235117,2783012336,3494808364,4469140271,16569064302,7787010928,10885372846,7880846256,649059376,1,106731200,8,1312535856,2586019287,16340342253,4966000112,6091655980,7493765997,11424189294,1075375024,4,94908227,14238338,83406721,217158528,19,9023496364,2144883089,23396127147,7042540331,7903433580,3303031663,24757296,4620756076,52340015,18618824172,12682089967,19322018539,43155938028,2821507822,765946669,467614639,1614797744,405134321,3791629425,3,131555202,83461761,50952960]
private theorem ok_39 : checkLeafNats false 21658 G_82 L_39 = true := by decide +kernel
private def L_40 : List Nat := [1000000,0,32077,65734,2,149380620394505845161026,32538158600276094061706,22,13440036,7,1263168,128016,2240021,192023,576042,1344045,768047,1024038,7,63424,80017,128021,144042,80043,192045,96046,4096003,7,258112,256013,384020,320035,576042,768045,384046,896073,5,10176,192013,128023,256035,128048,1792108,6,28992,192016,256023,192035,320043,256048,13440001,7,1263168,2240013,128016,192023,576042,1344045,768047,203,1,99,206,2,70,107,2688090,6,36288,320017,128020,384023,768035,384048,304076,7,5824,72006,24016,32023,104035,40045,72048,864009,6,25024,128013,32040,304044,32046,16047,112014,7,704,24006,8017,16035,48043,24046,8048,2560011,6,13248,128020,704035,192042,512044,384046,4480018,6,427712,704017,64023,192042,448045,256047,5184044,7,154944,208016,352021,1104040,192046,96047,912048,6912004,7,722752,1088006,192016,512043,1408045,448046,512048,128006,7,9024,32006,8017,8042,40043,32045,16046,26880033,7,2063808,2240013,3968016,5952023,4416042,1344045,3648047,56698,7,8017,10775,11426,3432,4650,940,6512,38446,5,448,6442,6443,6446,6448,233,1,98,238,1,107,23,3458121770,2701312045,147591569,22737539479,3079840170,21221188013,4118262634,9359102829,6609085295,415122513,2956137578,6751626351,3523327277,6126380399,6383040751,350550570,214391466,2756942509,28048931629,4079610733,1094302638,1941244848,8522800,1,430490624,36,172032064,6,36288,320017,128020,384023,768035,384048,7,679440336,960533457,280232277,589594839,180361258,31659372,110313391,57345025,5,10176,192013,128023,256035,128048,7,224323712,51026513,58283668,357085783,332488685,288362031,84230256,114689026,6,28992,192016,256023,192035,320043,256048,7,283237760,203242125,114635664,482504023,273196394,463456621,304329711,65537027,7,63424,80017,128021,144042,80043,192045,96046,5,45191125,235044951,131465002,503857645,54000239,262145028,7,258112,256013,384020,320035,576042,768045,384046,5,183643213,58999886,274556759,1274728,75969194,3621125,7,8017,10775,11426,3432,4650,940,6512,7,765175312,718534225,410836754,717096471,221288874,442624621,574672176,860161030,7,1263168,128016,2240021,192023,576042,1344045,768047,5,107301325,227857943,461210467,55905709,115675183,1720321031,7,2063808,2240013,3968016,5952023,4416042,1344045,3648047,5,62557141,131524119,41208234,338343277,114489968,860160072,7,1263168,128016,2240021,192023,576042,1344045,768047,7,57714688,270605133,121764049,19982295,144714090,110676397,99526766,860161156,7,1263168,2240013,128016,192023,576042,1344045,768047,5,9650957,155356067,55622250,163897581,209839791,286720068,6,427712,704017,64023,192042,448045,256047,7,124917376,13206672,43412308,279601303,147050026,139389741,279237678,430080073,7,558144,688017,560021,1488023,1104042,336045,912047,2,41458794,75364973,147456266,7,170816,192017,896023,64035,256042,64043,256045,7,399636752,512098769,181086357,387678231,16990570,236576685,29657711,286722307,6,427712,704017,64023,192042,448045,256047,6,67374992,42986517,251736173,2611630,92372847,139489520,40960258,6,12352,64017,160023,256034,32047,96048,5,213256785,380252503,157361130,604105261,206051055,1638475,2,2752,12823,7,108367360,3440913,22859861,281968727,115225962,162178924,94643630,1638668,2,2752,12823,7,395165072,150561105,319108244,75245911,374397804,33652847,34684464,1640716,3,2752,12806,12823,3,187575750,1721898,273533357,8461,1,98,1,521553635,57346317,5,10176,192013,128023,256035,128048,3,173128909,232266711,39265775,81920078,7,92736,128006,192017,384023,320035,64043,256045,7,173964358,191516304,20972433,209451156,171779799,21703018,165956717,9359,1,98,1,593042519,9232,1,98,6,176126797,450369934,472420963,76008,302609260,289521070,114688077,6,28992,192016,256023,192035,320043,256048,5,31138574,112671061,21939607,86215979,154855408,114689157,6,28992,192016,256023,192035,320043,256048,3,300807895,7375983,376771440,172034309,6,36288,320017,128020,384023,768035,384048,4,764221446,421066263,117047405,23057584,172032273,6,36288,320017,128020,384023,768035,384048,6,1173836038,403838413,591727466,109151213,92890734,254072943,1720320264,7,2063808,2240013,3968016,5952023,4416042,1344045,3648047,7,97934784,27932688,70159573,70836183,540957165,163251887,129997168,430080259,7,558144,688017,560021,1488023,1104042,336045,912047,7,108486272,285972742,87486672,246644180,350037610,305816045,127618735,860160274,7,1263168,2240013,128016,192023,576042,1344045,768047,6,192103302,373769187,210180330,135798700,25897518,58514031,45876236,7,53568,64016,204823,64035,166443,179245,25648,5,28574613,61327146,82133293,15473454,714288,61441043,7,67776,96006,128013,32016,288023,288035,192045,5,2550805,2886251,318453613,25475246,93225136,442368082,7,722752,1088006,192016,512043,1408045,448046,512048,4,241187223,17607083,42969645,96852144,8193044,7,9024,32006,8017,8042,40043,32045,16046,2,28197987,121841072,860161155,7,1263168,128016,2240021,192023,576042,1344045,768047,4,24438485,84050606,24838127,97365552,860161045,7,1263168,2240013,128016,192023,576042,1344045,768047,2,74383594,63878256,0,0,16,4374180266,14230991277,802476906,1357914991,1488610799,1094120944,2286835946,2627545325,7646095599,2754505391,10149415664,2453293934,11561151343,114547568,4901932015,3753425968,1,161492672,7,27933742551,1420597935,283712176,6624050029,3568663406,1942924206,1931721647,2,276831233,53333312,12,1665823597,21272035,775879338,3473214125,3239209646,4828322479,3387656880,9199983469,11636575087,4689910703,1622367216,6684396592,1,117337920,7,638748144,542456490,2187958957,1088166574,4349934256,8982850416,3714174000,2,130228865,247592768,16,34027213207,6361027434,7022130029,1248068975,26554308055,28677932515,2015262954,23380797677,5911705840,1090947754,4837755565,56142510,1816976047,19505314669,6724049775,1954347951,1,124541761,18,2496901527,236708271,1949267056,336078320,3951180013,3851802862,1148467439,2399799978,9741081261,4037884590,4289010351,2361645744,8922504045,2168740718,12398840687,3925138351,1165765615,2367282224,1,22537409,15,702108759,5444088944,12223919575,3647161839,1753524906,3878623918,1328278191,3207256752,6330440493,9334254446,9387703151,10355383152,6854269935,7422163952,1147153456,0,18,7299711407,951583850,458057072,5030999511,6973072875,413125290,295471789,5426768559,1105472176,1084107629,2466364270,9286433647,7714671472,2346986414,578198448,1996921839,1630243824,5688028208,0,18,604012586,542814634,366105008,735126634,5285213293,5876020335,1385448560,3913405741,5011244503,11617945069,2041820655,3352038058,11371416236,8224570029,1061276334,304421741,3292060527,3103177711,1,140314433,19,5253136813,7094210991,4820358512,4482348503,5018637795,10063485165,613157546,4267432622,2323430063,4433308336,3090717421,2025368429,13219101550,9093356400,320695214,3414657967,353319919,2031049712,5247614000,2,32417217,129956096,14,22154924439,11669860778,15481034199,1037899245,5354932906,12095179437,1117776558,10432719535,304265904,18346511213,20222892911,4319308719,1168554991,3182558256,2,91966657,238684288,11,728331747,4178527728,3160791722,2715101867,9654422189,4880579248,6353992557,375704430,1386744687,683056047,3818286128,2,213572801,154727872,16,2735452586,34562479,5569114989,12784948144,379774000,3087082967,12925946090,3267922157,13898881709,4571224750,8455142063,4998523757,16241216366,5870328687,2465426350,4072651695,2,80675841,277894208,13,1494963053,1744888877,881927255,2872882647,2282841578,4024718829,2049520,3352623791,7497894765,9522039663,500980654,666184687,3492314160,2,865601,315349056,18,460423594,490754915,8412205975,1615787043,6758606295,18763400675,5512545771,4430833133,14954227939,618949290,686820011,926710445,5538396846,5024291504,736217967,927300528,11910128,5240056880,2,21139201,68224640]
private theorem ok_40 : checkLeafNats false 21658 G_83 L_40 = true := by decide +kernel
private def L_41 : List Nat := [1000000,0,153991,564,2,98409422351107986271362,1830897211395568360494,22,10176036,7,939456,352012,1888021,384045,192046,288047,576048,4096038,7,268096,320012,192021,576042,320043,768045,384046,614403,7,47168,128006,38435,64042,25645,51246,76848,384073,3,3904,128009,64013,384108,3,3904,128009,64021,848001,7,83584,96013,16016,32045,16046,24047,48048,203,1,99,206,2,70,107,384090,3,3904,128009,64017,384076,4,3904,192006,128009,64021,864009,6,25024,128013,32040,304044,32046,16047,128006,7,9024,32006,8017,8042,40043,32045,16046,1024014,6,5952,320006,64017,512043,128044,192046,1408011,6,5952,64017,512035,192040,128044,192046,5088018,7,474048,272012,752017,192045,96046,144047,288048,432044,7,11264,8012,72021,16040,152044,16046,8047,1920004,6,189504,672006,32012,224021,192045,96046,3360050,7,286656,448012,16017,648023,432042,408047,168048,672033,7,55424,104016,128023,56040,48042,64047,56048,384122,7,2624,25609,12812,25617,115223,38442,115244,2560046,7,3264,192012,64021,192042,704043,512044,384046,39785,7,3917,12878,11479,872,3114,12076,1456,26,4946817066,2033664045,461643823,1081339952,34474082694,30824247693,24960680337,29934338453,8644665770,1166115245,4307702191,4899295856,70095664,2104992621,1244804142,284157034,1120416879,2278225261,1994335725,442514090,4519676589,1419909807,2046048944,2408536877,671341360,276482990,0,37,24576064,3,3904,128009,64017,7,195262144,303633361,5913813,457800471,136298669,7089071,140647728,24577025,3,3904,128009,64013,7,349483273,1689939084,1367118349,536840914,38052567,197904045,360650159,24577026,3,3904,128009,64021,7,273560320,254287814,16657937,409775765,18691434,74958829,118109935,262145027,7,268096,320012,192021,576042,320043,768045,384046,6,83856725,70208535,35598442,214456875,413706349,81080175,39322628,7,47168,128006,38435,64042,25645,51246,76848,6,41387718,6964429,219324439,220072867,101064620,322217456,24576261,7,2624,25609,12812,25617,115223,38442,115244,7,41750208,397643206,180895825,430451669,758455063,454062307,707504492,651265030,7,939456,352012,1888021,384045,192046,288047,576048,5,177844934,31231501,29328023,34428003,150492976,43009031,7,55424,104016,128023,56040,48042,64047,56048,4,63542677,63561899,49827565,12204015,651264072,7,939456,352012,1888021,384045,192046,288047,576048,7,137377600,342789766,104328589,54053968,170821288,138816938,80121133,54273156,7,83584,96013,16016,32045,16046,24047,48048,3,63819409,18961367,174478572,325632068,7,474048,272012,752017,192045,96046,144047,288048,7,110323008,240893772,71154064,309880424,728185068,607286573,46473199,215040073,7,286656,448012,16017,648023,432042,408047,168048,4,81988503,9468138,204742125,220285872,2457866,6,2816,1609,3217,14423,4842,4845,7,478650310,462583692,216130768,561339799,103552106,370877101,95604464,325634307,7,474048,272012,752017,192045,96046,144047,288048,6,165453126,34766605,24967822,394850476,81519598,47343663,327938,3,192,2583,2604,6,178817937,373642711,156446634,582619885,165473583,37955312,327755,3,192,2583,2604,3,57785559,16344429,88356271,1638476,2,2752,12823,7,79738112,141640582,121658065,255930709,230360151,75951338,80390700,1638669,2,2752,12823,7,64686720,211982736,319912786,56336023,35822442,298888876,12541999,1640717,3,2752,12806,12823,3,325263110,5226541,105366959,2539790,7,3917,12878,11479,872,3114,12076,1456,3,25225933,153900707,136094508,24578318,3,3904,128009,64013,4,151766406,64153293,142711895,68223472,9830479,6,10816,12809,25617,38423,38435,38445,7,17473408,502113549,135167569,32301010,166797335,37529901,74947375,2540688,7,3917,12878,11479,872,3114,12076,1456,2,476884119,282900835,24576273,3,3904,128009,64013,3,155229581,75471191,349751020,2540555,7,3917,12878,11479,872,3114,12076,1456,5,516627398,959356622,30165603,34275694,290299440,24576078,3,3904,128009,64021,3,92502677,27536151,8971055,24577157,3,3904,128009,64021,2,392800215,174000108,24578309,3,3904,128009,64017,5,1007013382,251238295,268255459,798763947,325720304,24576274,3,3904,128009,64017,5,278727366,90414378,21566766,259697391,200740848,43008264,7,55424,104016,128023,56040,48042,64047,56048,7,33127296,439658886,236487562,88773392,5374930,43795370,221991151,215040259,7,286656,448012,16017,648023,432042,408047,168048,7,487623622,880056652,466779789,185175568,76089559,84622255,539401840,54272275,7,83584,96013,16016,32045,16046,24047,48048,6,53176582,74042263,94163306,177286891,193163629,105041840,4916237,6,5696,6409,6416,19223,19243,19245,6,361689606,49914957,64281687,46036140,31997551,178042416,6554644,6,7104,38409,12813,12823,25645,12848,4,218882603,373343277,28814446,57204399,122880083,6,189504,672006,32012,224021,192045,96046,1,158360919,8193045,7,9024,32006,8017,8042,40043,32045,16046,2,99687596,10470382,122881173,6,189504,672006,32012,224021,192045,96046,2,6927658,132717739,0,0,14,12186055082,9517867437,931619759,1115354199,10640594391,3459954154,12396328427,10892383725,3438438634,16334301936,747326319,2765245296,6913547184,641940528,0,5,32320521687,2902055596,245799599,6625090415,5016181679,2,241533248,699067201,12,6131184048,409142384,4204234224,4843461294,2893396655,9553173230,11408960365,4608088942,11032378223,6094216111,163306480,4405529648,2,6489664,38595585,6,685234862,505686703,1011874542,3149929199,537152367,3749714992,2,165142784,258730881,15,20100669859,24457765290,14128154071,101571139043,56353409259,506468589,7112861936,1058146986,15715818155,17985641132,4341041838,11378596591,36376779565,8891661168,2597493808,1,368669825,17,9265578410,25235706285,2423357871,1156206,10519291248,819783917,3171445421,2100546222,3788266159,2684385968,3358067439,253131630,13343439727,2626145136,4463692719,873581488,3929943088,1,149319616,16,3573084589,476619376,9242354608,7002506711,10096899567,8692237808,416164522,5719104171,4389665518,18548935407,6163458800,9313794861,16048212784,10306079598,8368114543,8758741999,1,62803072,19,5604786602,631271851,13524398509,1183867310,621015471,613688173,530367594,1843639408,4852999639,8029595115,3158103533,13721359856,8346511595,3702377135,624704239,9651870448,12896254765,6044695407,524811183,2,22691136,160242497,22,5836079728,1392149290,2835268528,3658626129,2291680343,323683437,4908827759,5298136426,4459873648,5739472362,3362629101,902129134,5217752559,56579348715,27378628848,545471146,5834255021,5554125487,1131420336,4846701291,1991969584,1131498351,0,18,4866650538,3274052011,1330401709,3391492526,16394379947,828687280,984188015,5771195863,1058092522,2913539563,2910849264,3902180012,20067302125,10173782767,2354998061,3254434670,1988819823,1215253487,2,65644032,76139969,16,8691679639,10966925731,2599903658,17413439915,6911366615,1565502125,951007918,3910417071,17865804653,1007143790,8352955247,3166014320,5961604015,21478383,4569570288,1097985072,2,336199168,53573569,5,3256833495,1422891235,953989997,4152183663,6107118640,2,324935168,328321473,16,2153501098,21031350699,3455107501,1148425008,3182154864,15262656747,7893010669,7361997487,2041543406,7739132656,15198772078,311921519,13462092656,4643732398,1673546735,4072291312,1,151027201,11,7304835491,155509872,2266125805,6883882480,272485039,6723590895,12076571501,3211217775,4883524464,2401790960,2975546416,2,106258816,90687745,17,19216028067,32445399467,6372106670,747987854,1249838000,101364843,28077995491,2516907500,16220346605,3705153776,22542510764,13320563435,7333415660,3106024175,10870606637,235871086,2335009712,2,157139008,202104065]
private theorem ok_41 : checkLeafNats false 21658 G_84 L_41 = true := by decide +kernel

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
  have hG0 : G_36.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-2520, 3000, 2000, 3000, 2000, 2000, 2000⟩ G_36 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, 0, -1000, 0⟩ G_67 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_69 hG0 hG L_32 ok_32)
      (fun _ hG0 hG => split_step ⟨1530, 0, 1000, -2000, -2000, -3000, 0⟩ G_70 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨1370, 0, 1000, -2000, -3000, -2000, -1000⟩ G_71 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_33 ok_33)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_74 hG0 hG L_34 ok_34))
        (fun _ hG0 hG => split_step ⟨-2300, 3000, 3000, 2000, 0, 3000, 2000⟩ G_72 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_75 hG0 hG L_35 ok_35)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_76 hG0 hG L_36 ok_36))))
    (fun _ hG0 hG => split_step ⟨-2700, 3000, 2000, 2000, 2000, 4000, 2000⟩ G_68 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨1755, -1000, 1000, -2000, -2000, -3000, 0⟩ G_77 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_79 hG0 hG L_37 ok_37)
        (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, 0, -1000, 0⟩ G_80 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_81 hG0 hG L_38 ok_38)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_82 hG0 hG L_39 ok_39)))
      (fun _ hG0 hG => split_step ⟨-215, 2000, 1000, -1000, -1000, 0, 0⟩ G_78 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_83 hG0 hG L_40 ok_40)
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_84 hG0 hG L_41 ok_41)))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
