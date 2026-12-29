import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_Proof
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
  baseFacets ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, -1000⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, 0⟩, ⟨500, -1000, 0, 0, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, 0, 0, -1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 1000⟩, ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩, ⟨-500, 0, 0, 1000, 0, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩, ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩, ⟨-500, 0, 0, 1000, 1000, 1000, 0⟩, ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩, ⟨500, -1000, -1000, 0, -1000, 0, -1000⟩, ⟨-95, 0, 0, 0, 1000, 0, 0⟩, ⟨-375, 0, -2000, 1000, 0, 1000, -1000⟩, ⟨-500, 1000, 0, 0, 0, 1000, 0⟩, ⟨140, 0, 0, 0, -1000, 0, 0⟩, ⟨-160, 0, 0, 1000, -1000, 0, 0⟩]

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
       (0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ -N + 2 * c 2 + 2 * c 3 + 2 * a 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3 - 2 * a 2 ∧ 0 ≤ -19 * N + 200 * c 3 ∧ 0 ≤ -3 * N - 16 * c 1 + 8 * c 2 + 8 * a 1 - 8 * a 2 ∧ 0 ≤ -N + 2 * c 0 + 2 * a 1 ∧ 0 ≤ 7 * N - 50 * c 3 ∧ 0 ≤ -4 * N + 25 * c 2 - 25 * c 3))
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (16 leaves) and Proof of `OMA.solution` -/

private def G_35 : List V7 := initFacets
private def G_37 : List V7 := G_35 ++ [⟨-720, 1000, 3000, 1000, 0, 0, 1000⟩]
private def G_38 : List V7 := G_35 ++ [negV7 ⟨-720, 1000, 3000, 1000, 0, 0, 1000⟩]
private def G_39 : List V7 := G_37 ++ [⟨970, -1000, -1000, -1000, -1000, -1000, -1000⟩]
private def G_40 : List V7 := G_37 ++ [negV7 ⟨970, -1000, -1000, -1000, -1000, -1000, -1000⟩]
private def G_41 : List V7 := G_40 ++ [⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_43 : List V7 := G_42 ++ [⟨-235, 0, 0, 0, 0, 1000, 0⟩]
private def G_44 : List V7 := G_42 ++ [negV7 ⟨-235, 0, 0, 0, 0, 1000, 0⟩]
private def G_45 : List V7 := G_43 ++ [⟨-810, 2000, -1000, 1000, -2000, 1000, -1000⟩]
private def G_46 : List V7 := G_43 ++ [negV7 ⟨-810, 2000, -1000, 1000, -2000, 1000, -1000⟩]
private def G_47 : List V7 := G_45 ++ [⟨210, 1000, 1000, -2000, 0, 0, 1000⟩]
private def G_48 : List V7 := G_45 ++ [negV7 ⟨210, 1000, 1000, -2000, 0, 0, 1000⟩]
private def G_49 : List V7 := G_38 ++ [⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_50 : List V7 := G_38 ++ [negV7 ⟨500, 0, 0, -1000, 0, -1000, 0⟩]
private def G_51 : List V7 := G_49 ++ [⟨960, -1000, -1000, -1000, -1000, -1000, -1000⟩]
private def G_52 : List V7 := G_49 ++ [negV7 ⟨960, -1000, -1000, -1000, -1000, -1000, -1000⟩]
private def G_53 : List V7 := G_52 ++ [⟨965, -1000, 0, -1000, -1000, -1000, -3000⟩]
private def G_54 : List V7 := G_52 ++ [negV7 ⟨965, -1000, 0, -1000, -1000, -1000, -3000⟩]
private def G_55 : List V7 := G_53 ++ [⟨-2350, 3000, 1000, 3000, 3000, 1000, 3000⟩]
private def G_56 : List V7 := G_53 ++ [negV7 ⟨-2350, 3000, 1000, 3000, 3000, 1000, 3000⟩]
private def G_57 : List V7 := G_55 ++ [⟨-425, 1000, 0, 1000, 1000, -1000, -2000⟩]
private def G_58 : List V7 := G_55 ++ [negV7 ⟨-425, 1000, 0, 1000, 1000, -1000, -2000⟩]
private def G_59 : List V7 := G_50 ++ [⟨-2195, 2000, 2000, 2000, 2000, 3000, 2000⟩]
private def G_60 : List V7 := G_50 ++ [negV7 ⟨-2195, 2000, 2000, 2000, 2000, 3000, 2000⟩]
private def G_61 : List V7 := G_59 ++ [⟨220, 0, 1000, 0, 0, -1000, 0⟩]
private def G_62 : List V7 := G_59 ++ [negV7 ⟨220, 0, 1000, 0, 0, -1000, 0⟩]
private def G_63 : List V7 := G_61 ++ [⟨-2430, 3000, 3000, 2000, 1000, 3000, 2000⟩]
private def G_64 : List V7 := G_61 ++ [negV7 ⟨-2430, 3000, 3000, 2000, 1000, 3000, 2000⟩]
private def G_65 : List V7 := G_64 ++ [⟨1015, -1000, 0, -3000, -1000, 1000, -3000⟩]
private def G_66 : List V7 := G_64 ++ [negV7 ⟨1015, -1000, 0, -3000, -1000, 1000, -3000⟩]

private def L_16 : List Nat := [1000000,0,176977,60556,9,75375470453437568697413,47253621559767321722274,65943812238292644054266,129595959444570025045333,71131531397754619157910,123304558188481260698710,39510079109118260917642,149381923358588478313654,74067873386042833728776,19,192036,4,17856,32021,32041,32047,28838,7,1536,9606,1612,4821,8041,4842,8047,288003,6,17856,96006,32013,80041,48042,80047,192073,5,4032,8013,8016,72035,24046,192108,5,4032,8016,8021,72043,24046,192001,4,17856,32013,32041,32047,203,1,99,1024090,5,15296,192017,192035,192043,128046,384009,6,13248,96006,32013,32016,96045,96047,28806,7,1536,24006,1612,4821,8041,4842,8047,12814,4,192,6406,6443,6447,12811,3,192,6435,6447,192018,4,17856,32017,32041,32047,256044,5,7872,64006,64021,64045,64047,192004,5,17856,96006,32021,32041,32047,1920050,7,166848,64012,128017,576023,256041,192042,832047,238,1,107,384033,7,29376,51213,38416,115223,51241,38442,166447,256012,5,7872,192006,64021,64045,64047,20,2114252842,324555153,7685874068,6795841961,418124203,6506742190,3753042666,393888623,4866929642,1612137453,1478886507,2786346218,1402075369,12475214063,7513950826,4758858349,1534360237,2039089838,697387887,7793761263,3,10327936,209546561,9780354,36,65536064,5,15296,192017,192035,192043,128046,7,161296640,74904012,34182033,647857751,155605802,207783789,58571183,12289025,5,4032,8013,8016,72035,24046,7,233581568,421744395,206422161,907525161,28089453,157489134,583442735,12289026,5,4032,8016,8021,72043,24046,7,159312768,1144087883,560175377,1648541395,611657193,425534125,293807086,1844227,7,1536,9606,1612,4821,8041,4842,8047,6,67320262,60740556,45067221,61428203,2588142,153836207,18433028,6,17856,96006,32013,80041,48042,80047,5,168610061,70580564,290446231,21968867,14715437,49152261,5,8256,64012,64017,192042,192046,7,99033728,103083596,2325653,358019223,247122859,19671789,171555630,12289030,4,17856,32021,32041,32047,5,150472653,120076052,34415767,1080233,14095789,12288071,4,17856,32021,32041,32047,7,100794752,69503440,7150359,17303715,73330857,49989738,54275243,12289156,4,17856,32013,32041,32047,4,119119115,244767785,79897389,303322351,12288068,4,17856,32017,32041,32047,7,76161088,257389382,99865547,1185224339,279889172,24351593,99443818,24576264,6,27456,32017,128023,64041,32042,32043,7,34112832,59660422,146470668,130273557,705329321,141226670,11226159,12290307,4,17856,32017,32041,32047,7,6018752,71346827,320498515,200548777,26185261,236562478,147184879,122880258,7,85824,128012,32021,384023,96042,384045,288046,3,312039887,401898729,128661807,122880073,7,85824,128012,32021,384023,96042,384045,288046,5,131276614,142876751,187234135,318233321,338262383,1638474,2,2752,12823,7,81176576,177945926,63290380,115392981,176607593,66615022,2986607,1638667,2,2752,12823,7,52537536,117950278,89526605,40756177,144774315,61894509,350966639,1640715,3,2752,12806,12823,3,142760717,12346285,88419758,49152268,5,8256,64013,64016,192042,192046,4,75575366,283163405,16446883,165027310,32768077,7,35392,128006,64017,128023,64035,128041,64043,7,27733120,627343814,118451405,53545744,561367593,95269866,272187119,49153166,5,8256,64013,64016,192042,192046,3,391480867,15122861,47507118,12288271,5,4032,8013,8016,72035,24046,3,44287764,233047,80671405,12289155,4,17856,32021,32041,32047,4,76540486,191157139,255264297,178869487,12289040,4,17856,32013,32041,32047,3,113805452,46351893,157426923,12288076,5,4032,8016,8021,72043,24046,5,11121877,7978071,282430251,301890030,102673647,12289157,5,4032,8016,8021,72043,24046,3,188473941,516463979,126155630,147457034,7,137664,256013,256016,768023,192035,384041,192042,5,32114572,4154001,219791849,10081962,16142191,12290311,4,17856,32013,32041,32047,7,44005120,252381574,46513676,80021205,79539049,217903147,331902574,24576263,7,29376,51213,38416,115223,51241,38442,166447,6,227802310,206750539,70764628,595589353,242730666,707243567,49153033,5,8256,64013,64016,192042,192046,6,12454800,108424917,133037034,191380459,157662445,317861486,12295178,4,17856,32013,32041,32047,5,43686928,36806099,14415017,750190,198647023,24577035,6,26304,16016,16021,192041,144043,48046,7,260576070,285395403,130364108,28767569,276455273,84442858,25842223,65538309,5,15296,192017,192035,192043,128046,6,1192568006,239269777,317043415,267086377,50642154,438257707,65536273,5,15296,192017,192035,192043,128046,5,120660486,604257419,454292259,291360745,896850799,12295179,5,17856,96006,32021,32041,32047,3,21543245,52995671,12586861,24576082,6,27456,32017,128023,64041,32042,32043,2,206035287,439282669,122880259,7,166848,64012,128017,576023,256041,192042,832047,7,43771200,724180998,1113401547,394449676,8262037,282404266,3470701,0,0,13,6183362979,21638504877,567697838,11835245295,1609675882,10509682135,3612796395,4206533229,385821295,20769450,6459824815,649521901,7797443567,3,308140931,77928770,1384229252,3,24605734359,1461783214,7329463279,4,39563973,13306566,958411073,345374850,6,8943805923,337205865,3818662575,13217434350,12060297967,12589100015,6,77010624,71371397,33426246,643667459,658524545,291164292,5,466923946,4043182509,5451396590,1151204270,8963619823,5,131489856,130076805,344223943,43064130,14686596,15,22255808919,32228671915,26794103213,4883968814,11089216611,2442957934,14215603565,16493794775,22709061091,27161904621,1245895338,12993440493,2360691438,1678179182,19798715375,6,60808576,91456069,137704454,47597187,296580033,406647682,13,1217376657,8190517655,15812469167,2502046767,2539025642,2015869166,6000556649,14245464682,33748912751,2550807214,9252436655,877362030,26242431983,3,29363205,90250950,397208003,12,21761266091,5063311790,997851567,19947938607,283456751,3606594859,1565124073,19058870507,49772567151,3858635435,379632365,10069019631,2,44488517,335894978,16,3367924119,11242267050,14091874733,16904233391,4751086443,952845667,211244394,6174799331,2054948331,7129192683,11623819502,10221349485,896613038,691694255,20253256429,3634871022,3,152738312,69875525,466882499,22,5366260119,3432948138,5400224465,905892567,10054996718,6983492397,3004834667,781055022,7381136493,9000031343,30068663511,5353088279,6251754799,19776284137,30791903853,9765456494,43287308911,4701620909,4106877807,2526391214,12721437615,22664195055,1,333584069,11,22533280151,8754659754,18912338351,6019024363,629623022,8164133482,26296453743,2252384942,4387990191,2546100974,12674223087,4,170982151,85975366,389616323,114408065,10,7943471531,1998594477,415626711,1063826923,36210203241,4230552170,56115817071,10951776943,1708358382,21564734447,5,93246592,39594821,164212615,33056454,114151681,5,5061415341,3849062638,3288898159,2743757742,900557807,5,267021696,105449669,297986307,400382657,139050882,11,1664172451,15319245551,3104465967,291317207,1965574761,16207546986,43667880559,523418286,12137314991,3842403054,22408268783,3,168420294,46974531,83488900,9,13393727917,5545984751,4085499351,16623753833,3360291434,11701738095,4232592046,2267978478,5288090607,3,103928965,42684550,5522242,21,4559663149,13798302122,23640342955,1280291562,14519157549,490132503,5475271723,589825123,8533525738,3122529578,12870341975,8378819947,93697389,2849217130,25855445613,673290922,11144710831,29300366061,4420569839,17277049711,11456293807,3,140996551,22708931,1190625793]
private theorem ok_16 : checkLeafNats false 21658 G_39 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,26447,0,0,0,20,128036,2,11968,64019,64038,6,3968,8021,8022,8041,16042,24048,448003,7,22208,64011,32020,96022,32040,128041,32042,192073,5,4032,8013,8016,72035,24046,192108,5,4032,8016,8021,72043,24046,128001,2,11968,64011,203,1,99,206,3,99,107,112,2432090,7,10816,576020,384023,1344043,384045,64046,768048,4992009,7,99264,320013,128020,1152022,1344040,768046,192048,192006,7,10816,8020,56022,56041,16042,64043,72048,2176014,7,4928,64020,768022,128042,832043,320045,896048,32395,7,7307,340,8598,3043,3690,7661,6384,2176018,7,209216,256020,192023,512042,64043,192045,1408048,7212,6,192,1557,1046,552,2093,1584,384004,6,35904,32021,96022,32041,64047,96048,896050,7,75072,32020,320023,288040,224042,32045,640048,238,1,107,64033,5,4416,32011,16019,16023,16040,1216012,7,35136,64021,448022,256043,160045,128046,320048,23,3418791971,6143525731,12196529002,162141037,36166689648,5189178403,2211284244,10099402026,5357790509,8462259503,3625956656,3630941603,20104915176,6819600622,47689263344,56306637360,3893967530,3011177135,5454715627,8218950511,2066951088,9691945967,73315433456,0,35,155648064,7,10816,576020,384023,1344043,384045,64046,768048,5,764999509,2757463,516019693,412654510,474385327,12289025,5,4032,8013,8016,72035,24046,7,948123216,1317025044,376797973,943758423,818754472,868346794,1594732080,12289026,5,4032,8016,8021,72043,24046,7,3083260491,77984269,1209624084,1407774933,1178250263,1152941933,2272260336,4097027,6,3968,8021,8022,8041,16042,24048,6,243005972,857587925,314082134,1030477355,158853549,1120037808,28673028,7,22208,64011,32020,96022,32040,128041,32042,7,39147136,231888779,7829716,1407700392,1077583209,303178798,1230647856,34816261,7,9152,32020,160023,64042,144043,160045,176048,7,131405312,34293072,508320916,879672407,1521722923,14853485,373548078,8193030,2,11968,64019,4,231005389,150502356,380193891,94242671,4097031,5,4416,32011,16019,16023,16040,2,435480213,5359895,8192072,2,11968,64019,6,918822411,43116116,1528681065,380095530,1310432493,1766658032,8193156,2,11968,64011,2,355806251,742811760,139264068,7,209216,256020,192023,512042,64043,192045,1408048,5,328565643,339692180,820972393,943031085,425863855,49152265,7,53184,64020,320023,64041,128042,128043,192048,7,638325971,491865364,148006165,454433879,288677737,27508714,743935472,139266307,7,209216,256020,192023,512042,64043,192045,1408048,3,716595019,6539542,16234211,155648258,7,119872,64021,768023,256043,768045,128046,320048,5,18395604,1089548521,548189418,652167981,2029125360,155648074,7,119872,64021,768023,256043,768045,128046,320048,4,3164181,55354474,155440939,4899437,1638475,2,2752,12823,6,1295659027,640691988,107406869,85618070,110305581,301899054,1638668,2,2752,12823,7,314775888,344495316,413997141,197520854,35612394,406204141,815010160,49152269,5,8256,64013,64016,192042,192046,2,84262125,268254703,16384078,6,14144,64020,64023,64041,128043,64048,7,149687184,226672084,273417237,157128918,135455658,20244269,317096367,49153167,5,8256,64013,64016,192042,192046,1,290431533,12288272,5,4032,8013,8016,72035,24046,4,84246996,653988653,797103471,993101680,8193155,2,11968,64019,6,910286615,181638122,423935595,999797805,334668783,2180280176,8193041,2,11968,64011,4,9009365,708130795,49608173,759679792,12288077,5,4032,8016,8021,72043,24046,1,248672235,12289157,5,4032,8016,8021,72043,24046,6,25239575,160432490,1574488107,137526125,64665455,460218928,24577035,7,23616,51213,38416,115223,51241,38442,25647,4,34812884,451739561,170997354,540999600,8194312,2,11968,64011,3,3045520,352146454,85170987,4096264,5,4416,32011,16019,16023,16040,7,70588352,10698765,123859792,10225303,510170851,245087913,30187118,49153034,5,8256,64013,64016,192042,192046,7,437568,387852237,55063188,261181027,61177577,92464174,1030848176,8199179,2,11968,64011,3,64290410,121231659,130440557,6145036,4,7488,16021,16041,32047,4,106349140,380064163,379065066,444679663,155650309,7,10816,576020,384023,1344043,384045,64046,768048,5,373209251,1128656298,1924453739,549999597,4380894256,155648274,7,10816,576020,384023,1344043,384045,64046,768048,3,2156887371,674067028,561897257,49152083,7,53184,64020,320023,64041,128042,128043,192048,2,311222959,140155440,57344259,7,75072,32020,320023,288040,224042,32045,640048,5,1760381515,593346531,772062890,68553837,1264284528,3,391078193666736,337132058618736,1541177834282032,0,16,22519166000,84702549,1121097066,19109397872,13067453871,24376595927,5601532143,7551163054,165587053291,24469945069,44716354288,2760887149,1931373422,25136143215,6685772656,65380002800,0,13,6611034992,2491458864,13832525271,34027410928,21465914026,43334974125,51246127791,68622863024,49555983213,109663312751,105370762096,72989985775,205111151600,0,16,1844028906,10385966575,5591713264,9592777386,4328667819,68199918253,75711658671,41824045744,52006284013,4020124399,111247411952,73508170605,137666567023,183891839856,71566871535,196781734896,0,14,599085,9831273834,15977923949,2388628847,46166390128,16628159959,84820695723,15779056304,10082085611,26880338669,50314189551,188457097968,13304335213,39105170288,0,20,27062408547,11302557034,4249826669,14954747247,13214332272,16952583658,42420479469,17577145839,33003886064,7340939499,6920538794,70970108587,14184327853,62552861360,161089899245,115042044655,303505722096,35258616685,50256247664,57488149424,0,20,1671013674,4741559639,1877411287,10168067562,2182436333,16667051504,5695998191,2096343722,45982530221,56088488623,36554992304,50646571757,18329475823,36144696048,61826067309,121072569199,206006422384,61024521199,229442735088,46182939696,0,18,9817694957,10507789168,951022634,27173872688,2224620845,9286956375,2825778538,1533212074,22957778351,280253911,12118669549,15369271536,19668052522,22836075117,7284058797,17490311856,11886238447,972114864,0,20,23650268016,6384051498,13867590960,3151373653,12452521323,15795692909,1471038831,53814154730,8869139949,46633256431,135431554544,8750348970,59061762733,23626635951,44795579056,12027050731,120505060080,19066821485,63706135407,54227770224,0,18,9418084400,16237322986,9242682095,6754689898,56349873008,716158250,4628272432,121660781,302228951,12345882095,27610802733,71917390442,47134112365,61462071920,45466618541,60648229552,4861737838,18053974960,0,23,413274154,5503440170,20196504877,4464379223,6838199659,29276329325,1107346799,19183842672,9693865431,24261518826,23901214187,20316636653,51296065008,5014219312,9083783851,8759573165,6442551982,7789599408,18971679469,3747572589,52718615408,1683147695,60211612656,0,16,52445049578,6559933679,10849396010,11082442032,3650499949,10264687983,752477655,3198687472,25764948586,68268259952,23659346602,12986157741,73404332720,20600244971,42232765165,1293069165,0,6,20260664176,41196021997,1851890288,11670669994,54456412848,22036134895,0,19,64188756714,20860318576,12599620656,5719020823,537675050,14053762413,20926911855,17662145968,7928325603,4278773994,2507922032,17292815018,55493413552,18396150509,28406045423,6177831790,6875204463,4786383791,16567761904,0,17,10379040106,7883347309,19490731376,37758551530,13088364011,25986221551,39146628592,17431964331,10075183789,10931010222,18940656304,21827304173,28027235181,45705173871,83867896688,42187348975,61564943344,0,20,8428614506,3944481648,5375345709,11862656363,3152856429,3764639087,3276465520,989263338,1034114539,17744348653,6184920559,3439970531,18095622762,14762281645,39042542256,6545890030,5356481263,4684233581,3291929519,37795040176,0]
private theorem ok_17 : checkLeafNats false 21658 G_41 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,74026,0,2,94503685499320405115958,1818716807985731929119,21,128036,2,11968,64019,2688038,7,157248,448007,64017,768019,448041,576042,384051,128108,6,3136,16016,16023,16047,16050,16051,1344003,7,60864,352007,192013,128020,352041,288042,192051,78219,7,30086,27079,10573,9066,2989,2993,4594,3046444,7,97856,832007,243216,486419,153646,345650,230451,2944090,7,62912,288017,288020,128046,576047,288050,192051,203,2,70,112,17664073,7,322752,4160013,512020,768046,3456047,1728050,1152051,492846,7,3776,156807,16016,32019,80042,44850,83251,166510,7,192,8016,8023,32042,20847,14450,33651,48001,4,4224,8007,8013,8041,1344006,7,78912,320007,32013,96020,320041,384042,480051,2688004,7,265536,384007,64013,64016,384041,192042,576051,384122,5,9024,16017,16020,96023,48050,96082,4,7488,16017,16041,32047,48018,4,4224,8007,8017,8041,3648078,7,3008,448020,480042,576047,928049,288050,1120051,23040014,7,29376,7296007,1856013,2048020,5376042,2112050,8832051,307209,6,8896,76807,64013,51245,12850,25651,384033,7,24384,166407,51213,38416,115223,51241,38442,21,3606729095,8964845975,8114909613,2296463825,6758597098,555872751,747282930,4356588019,2699678415,5792387946,1415529424,10309489623,3782759405,6545499242,8517285098,3927569650,3258156522,3729405426,682617450,526150314,10538162,1,22604224,38,188416064,7,62912,288017,288020,128046,576047,288050,192051,7,151582784,551204615,144442701,325722129,992776105,135159982,181788659,1130497025,7,322752,4160013,512020,768046,3456047,1728050,1152051,7,150849600,230033287,141027789,8537681,463479191,96342446,74755122,3072066,4,4224,8007,8017,8041,7,78432448,605154695,31402832,69068947,729395433,16895214,41212915,8193027,6,3136,16016,16023,16047,16050,16051,7,259773760,963297991,104541197,217913235,2112010153,843685101,146012910,8193028,3,10048,64019,64047,7,32030912,13042381,72527956,160842903,33847405,328754480,47108659,6144069,4,7488,16017,16041,32047,7,16864391,157260749,117673616,13397841,884544809,21590698,632973997,8192070,2,11968,64019,7,172941517,34316305,899242643,584252649,133716138,361819565,225536750,8193031,2,11968,64019,5,291577734,3013447,42584971,94858324,87185325,172033032,7,157248,448007,64017,768019,448041,576042,384051,4,451406739,64740247,140239593,16692147,6145033,4,7488,16013,16041,32047,5,799222151,4706729,265820586,161776817,260602035,3073034,4,4224,8007,8013,8041,2,33815891,14887027,499712259,7,401472,448007,64017,2176023,576045,960046,576050,3,30533895,776060431,471962409,24576267,5,9024,16017,16020,96023,48050,7,623399952,431070737,220021908,1623835817,382057582,481380402,284073203,499712076,7,401472,448007,64017,2176023,576045,960046,576050,2,196889543,2847475,8192264,7,9408,51207,12817,12819,38423,12841,12842,7,83528960,465812487,107552397,223687700,402128681,112501866,11983923,24576077,5,9024,16017,16020,96023,48050,2,288747607,231331186,4096073,5,6528,8020,24023,8047,8051,1,10664238,3072270,4,4224,8007,8013,8041,7,158655942,102704013,294022545,31023337,21887598,239556335,94396595,3074312,4,4224,8007,8017,8041,7,20684096,36077264,130955475,164474281,30863790,147295090,254697331,19663119,6,8896,76807,64013,51245,12850,25651,3,4101319,232678475,211986481,98304272,5,13248,320013,128016,384023,192050,4,358926701,215353582,284910063,312714225,24576262,7,24384,166407,51213,38416,115223,51241,38442,7,23517696,156301446,635991495,112229709,188026004,436056041,241079338,1130498320,7,322752,4160013,512020,768046,3456047,1728050,1152051,4,412562567,681782923,460971031,304684201,24577041,7,24384,166407,51213,38416,115223,51241,38442,4,52719623,217583887,368852883,138526194,3074310,4,4224,8007,8013,8041,6,29324103,71947088,529824531,192698026,254509038,336467507,3079186,4,4224,8007,8013,8041,4,346578775,300412393,62741298,139908275,1351955,7,1536,1617,7703,2601,2922,367,1011,7,642738054,117459728,503615569,1614353683,21718420,511353513,69958446,6146323,4,7488,16017,16041,32047,4,418943725,387001135,42989617,63544883,1638482,2,2752,12823,7,59483200,28365201,231885331,172041385,77833838,56888626,73565363,1638660,2,2752,12823,7,539107015,292505549,102326864,108538385,242053033,33555758,99893363,3073154,4,4224,8007,8013,8041,2,421187659,8494889,188416276,7,62912,288017,288020,128046,576047,288050,192051,5,450242246,189601675,162168340,200965226,184475245,6145157,4,7488,16013,16041,32047,1,23150830,86017026,7,60864,352007,192013,128020,352041,288042,192051,4,127621579,182752407,110602861,32149807,8192080,6,3136,16016,16023,16047,16050,16051,6,41694675,340658071,76451630,37811121,224598706,203269107,8193163,6,3136,16016,16023,16047,16050,16051,4,252765335,157163822,183682098,511896755,24577042,7,23616,51213,38416,115223,51241,38442,25647,7,2198080,90616077,275954644,659753513,141599150,87351474,133359155,98305036,5,13248,320013,128016,384023,192050,7,22276352,335665735,283959437,10243216,193906153,16135274,181772339,0,0,15,10659447759,7798019566,2966181359,8488347123,9846278761,4273056690,2082909107,8059427825,13097409522,8810818547,9854135410,17179896947,2762833074,4158299315,3961695475,1,631753345,12,12277347415,1784640626,2625414615,619607538,679242414,4443077551,16406211567,6914481138,6870047857,1822162035,3551202482,205454515,2,238177024,587589569,13,18002997747,16782611699,2215806446,4205381106,2493959086,12292684719,6988438449,2722159538,677010355,4688399343,4062297266,2588449971,2526235891,2,8972672,371496257,8,644707799,4393903598,643992174,3061808111,2403691506,295001266,4588334259,1326480627,2,77212032,547434945,17,2881151383,10234528242,9484964845,139805934,17071637746,20043716077,31447893487,3535672817,4669564402,31890381421,2730912429,8951184047,2447993778,5009210291,5124312177,4110159026,9717628083,1,12678529,14,10702733719,1073250738,8770232809,11378918351,2838492138,13720284015,5400288115,2408414127,1421188017,2871372722,1582549939,3057081330,2651286706,833608883,2,69332416,443722881,16,4386791858,5656859059,13850686195,7029556210,18258179059,4812879319,188249582,5109979758,2883902130,9809460079,1621588850,8645692335,1497090995,6985489391,28410043377,6270090353,2,133444672,111099777,20,338513970,17421726191,8080544242,1112413042,8107987951,4009026674,2222224877,934282734,54370772463,10295707122,5022112431,6636792687,3117091699,536157102,20110261169,1130519474,1498035,46424632433,4665601139,922115250,1,515095681,15,1804042666,2144342514,5715431923,3144246002,20055426034,9736910062,1198322931,8772457943,1087849965,12327658991,5403150962,3919051379,4202130095,5938436978,1325001649,2,85747648,534780609,18,1060741617,2014925298,5012063185,8133829618,707327027,3030082675,3656926449,13824201971,2784503091,4917126615,3286730222,14108411375,1308519022,1232222899,7377279859,4061166514,1083165874,2406321395,1,367575489,12,7077253554,146248818,262007666,11382078383,4495666098,1677491123,16965229551,6951295985,1452735474,3050306673,3406384306,3096669427,2,419536704,72866177,7,1517266413,1796150767,7263321006,970390447,14793288625,313310191,184638643,1,282216768,15,6846341587,1032684403,3849532401,552883310,17024067031,11622065645,3756385775,7119510386,4050533235,11734789039,3208170418,5652822963,1196858351,3077667826,9149615219,0,9,88514994,9553937367,11157734871,3772966377,5301704170,701999790,439352178,3092245363,3825003442,0,16,25126990834,4619474033,38106350,12704789746,4999689459,3830658542,21811115503,1112638962,4574651891,23906269869,21388614319,4352093106,4968197103,189349042,6378835123,2297507059,1,486992961]
private theorem ok_18 : checkLeafNats false 21658 G_47 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,329552,0,4,11174357995024398445648,15293431283069355107474,66923926504149729643623,72215382901966151664810,22,48036,4,4224,8007,8021,8041,115238,7,5184,38406,32007,6412,19221,32041,19242,192108,5,4032,8016,8021,72043,24046,576003,6,30912,192006,160007,64013,160041,96042,194955,7,77702,68167,27853,19818,5937,14706,2995,6528044,7,174528,1152006,2112007,320016,896021,384046,576050,544090,7,12608,96006,16013,80017,32046,96047,48050,218059,7,100742,20173,8298,29359,36657,14706,18355,896073,7,17216,128006,192013,64043,64046,128047,64050,174,2,71,107,238,1,107,48001,4,4224,8007,8013,8041,115206,7,5184,96006,32007,6412,19221,32041,19242,48004,5,4224,24006,8007,8021,8041,4864122,7,124224,368017,848023,128046,208047,528050,176051,96082,4,7488,16017,16041,32047,48018,4,4224,8007,8017,8041,206,2,70,107,142,3,70,71,107,816009,7,20736,144006,264007,160013,16016,48046,72050,3456033,6,272448,896007,448016,896041,192046,576051,11776105,7,207296,832013,1280016,1024046,1664047,832050,1408051,21,946593843,916947334,9990062471,419500487,5943734735,5598122474,3639882226,598242099,1582150479,1516159981,1093710830,3602449393,6284665971,751863282,5135964786,4682357363,262191795,573328302,2667113394,3181849523,12204543091,1,60728960,39,34816064,7,12608,96006,16013,80017,32046,96047,48050,7,827153607,134479628,1466754320,1326196177,1249030697,294889646,299075379,57345025,7,17216,128006,192013,64043,64046,128047,64050,7,185635456,43104838,229707277,329349905,389067177,4779754,402195182,3072066,4,4224,8007,8017,8041,7,192605126,478186247,590574733,468934289,552282837,648597737,47053614,12289027,5,4032,8016,8021,72043,24046,7,116480518,877534535,1112503245,1206653265,1404367893,1275460649,61895722,6145028,4,7488,16021,16041,32047,7,1521478,214940109,301620241,26620245,95981289,63901806,292498673,6144069,4,7488,16017,16041,32047,7,207434246,261604301,272190224,236211281,416299241,79825642,81637614,3072070,4,4224,8007,8021,8041,7,117916615,400865932,437001165,199563920,256624343,44994542,80550323,3073031,4,4224,8007,8021,8041,5,651553670,22745159,46467595,92464814,263936627,7373832,7,5184,38406,32007,6412,19221,32041,19242,3,77422406,827600147,154091625,6145033,4,7488,16013,16041,32047,3,429697991,699584275,383846449,3073034,4,4224,8007,8013,8041,1,382351571,1277952259,7,1000512,1088012,128017,2688023,3840046,1344050,1536051,1,755986703,311296267,7,124224,368017,848023,128046,208047,528050,176051,7,446802502,549926732,247788877,84786193,321041837,155042222,800630831,1277952076,7,1000512,1088012,128017,2688023,3840046,1344050,1536051,2,237479943,377971049,98304264,7,116544,448007,192012,64017,192023,256041,192051,7,81979072,183334022,922658055,96836685,66245009,839820969,158387313,311296077,7,124224,368017,848023,128046,208047,528050,176051,3,80821830,167763119,104785650,73728073,5,120384,128017,320041,192046,256047,2,5318190,119168177,3072270,4,4224,8007,8013,8041,4,604545478,755527439,55720273,127342515,3074312,4,4224,8007,8017,8041,4,397728518,101608655,44225107,42282601,52226319,7,20736,144006,264007,160013,16016,48046,72050,3,133525191,29767598,233621105,753664272,7,207296,832013,1280016,1024046,1664047,832050,1408051,5,927888326,124318189,156392238,80966449,186697139,221184262,6,272448,896007,448016,896041,192046,576051,5,1068630534,435713295,312310377,18418090,288446259,57346320,7,17216,128006,192013,64043,64046,128047,64050,6,262597387,98549072,193809491,147173673,205614254,191503667,221185041,6,272448,896007,448016,896041,192046,576051,2,41654668,49855154,3074310,4,4224,8007,8013,8041,6,68342662,207517255,19714832,1441920083,461829038,990634481,3079186,4,4224,8007,8013,8041,6,157511436,380531151,29644307,25025559,253992873,30315182,122880275,7,138048,64012,128017,576023,256041,192042,128047,7,8695680,66870599,359295825,445893205,249290839,126685097,56006387,6146323,4,7488,16017,16041,32047,3,559257158,46986319,25236979,1638482,2,2752,12823,7,44639751,429177420,209162893,34463824,130896878,30490738,47006707,1638660,2,2752,12823,7,350714182,456951879,447471949,100193617,372253717,368008105,81066670,3073154,4,4224,8007,8013,8041,2,4917190,231600331,34816276,7,12608,96006,16013,80017,32046,96047,48050,5,1365293126,104588239,56738705,12839981,440159347,6145157,4,7488,16013,16041,32047,2,124627118,123711411,36865026,6,30912,192006,160007,64013,160041,96042,2,96482798,193447795,12288080,5,4032,8016,8021,72043,24046,7,225915718,108139916,11807437,106537301,289688110,126751087,129231154,12289163,5,4032,8016,8021,72043,24046,3,26120469,355534510,89432498,98305042,7,106944,64013,192016,192023,256041,320047,192051,6,1104488518,26528535,95988009,69020398,109518447,189856883,3072277,4,4224,8007,8017,8041,4,86793798,109981486,140240623,161700530,753665036,7,207296,832013,1280016,1024046,1664047,832050,1408051,7,204093447,241087824,40532691,54139349,169875177,17404270,79684147,0,0,14,41186763151,6298173875,25600414159,3030266345,737153523,3913818931,12440417267,20630770926,2135964270,15131646895,467950513,4496735154,13409922034,2671299763,2,105473601,311021698,8,2057032815,123987058,7137641966,2312035250,26956545007,6307367922,1253096626,556788915,3,938387267,117460673,90678274,12,38765777331,1694823922,9774179827,2089692078,9685076911,3567344562,2301180851,10861194223,1452104690,4409072627,3005832370,8982838515,2,626114,7570176,8,440725934,27354075571,280978670,2837465710,2296003186,10292255665,1472183279,3033861363,2,140766466,9347200,20,28888338828,6963761553,106332385705,4519977386,14839247313,5813256690,1660359441,303457074,24382866419,10786903125,445351022,2639684851,10677355890,11066848751,2545613423,873314930,21063363187,405064558,512056238,3118541746,0,14,5077586354,326324691,4645966833,425665902,3490633198,798262771,3718896243,2843859886,13540404145,1252805554,725220275,7905795058,3215076339,2100616370,1,123389379,11,6603207086,13545243055,2190541271,162383219,12688710254,2775452527,5589998510,2389171123,5827582961,18025147379,3002989747,1,351961985,21,12373246353,65405690285,17788481971,311779826,219796270,826536818,10465563759,4808565874,37334250737,15513203954,1793377646,4281828847,25566193137,12893932142,2823981682,2455837614,6269832114,8694807475,2745277427,11077647539,4324019443,1,364309122,17,23370609041,20179423661,49139392943,10013462962,20296389043,3330699758,346264306,371676142,6753309777,4366267479,23739704791,2941717106,859708334,363740143,18584218611,8371670195,999804147,2,114188162,12446144,15,28218847631,18980340147,3297317323,3406782957,5794623982,14715396593,478577646,946811891,19333653715,14507066609,3925730798,8320931311,2206057970,2257427378,1021062067,3,42460929,109514946,1913728,12,12122562995,7876387827,331125875,6869882354,2436697006,917736367,12757318577,196275122,11729026031,2069306354,216779954,2632441075,3,385937155,499354881,136252736,5,7147989934,9455946671,9431698353,9087273971,663620787,3,14124545,137780738,252920640,15,11644903853,5323514286,7161487827,3270578995,4433638385,13267477491,623834222,10417980910,401360371,4332628911,8705641394,14939102191,3832826866,3838680051,6276488306,2,182248449,101745346,9,16906469806,666866670,7360037999,579397106,3520396210,5262248883,1186741231,50834418,1746258931,2,74370753,82835202,18,9192665485,25494491537,3892674986,49184002479,11376214449,13563609522,3442483694,2146513710,5197055087,5455799410,5527979374,9650877938,4991560302,15688456815,1327307438,8966024179,1040583858,859172019,3,103643459,321052930,34841408]
private theorem ok_19 : checkLeafNats false 21658 G_48 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,203071,0,2,116798985499662658618639,149373684641120541273096,20,3379236,7,293568,460807,89612,588821,76823,153642,192050,1996838,7,90816,537606,384007,217612,332821,460842,192050,896108,5,21952,64021,256043,128046,128049,204803,6,12864,64006,51207,38442,38448,25650,139,3,70,71,112,384044,4,9792,64007,64021,128044,1280090,7,26176,192006,192017,192043,192045,64046,192047,203,2,70,112,22473,7,512,6406,3244,3246,9648,3249,1650,174,2,71,107,7681,5,704,1287,1324,2608,1330,1996806,7,90816,1536006,384007,217612,332821,460842,192050,9984004,7,881472,4608006,1152007,320012,1664021,384042,576050,768122,5,8256,64012,64017,192042,192046,96082,4,7488,16017,16041,32047,225298,7,19648,30727,7692,35857,5143,10282,12850,206,2,70,107,142,3,70,71,107,38409,5,832,6407,25644,12848,6450,1612833,7,113984,832007,128021,345623,38446,947248,243250,23,2560950287,66170922,2381816199,26831335823,5923385751,870961581,3346407879,283308492,28115501553,735400434,921514795,2453177137,5431894993,19599086547,9979327466,19240281068,3609761130,6116607466,1949797037,4799126192,2494347954,6517574509,3479149426,0,37,81920064,7,26176,192006,192017,192043,192045,64046,192047,7,207060032,830173775,21381909,264471383,204987946,644860205,274070066,1434625,7,512,6406,3244,3246,9648,3249,1650,7,240076096,120319303,26695820,226363601,739653033,316152493,142200686,14417986,7,19648,30727,7692,35857,5143,10282,12850,7,153441350,310307975,460527377,720747029,650219754,1107916268,715688242,57345027,5,21952,64021,256043,128046,128049,7,147845760,1370067591,394068108,416318677,2136007785,568248685,114438318,6145028,4,7488,16021,16041,32047,7,48521856,798429446,14124629,274479722,147348205,121436782,131661746,6144069,4,7488,16017,16041,32047,7,52434048,424646086,537631145,346452973,90111470,1010321521,80901042,216268870,7,293568,460807,89612,588821,76823,153642,192050,7,91182784,186377365,11280087,149705962,15229869,519874033,133839858,216269831,7,293568,460807,89612,588821,76823,153642,192050,6,238626054,21721745,142674410,861113837,54808687,376806194,127796232,7,90816,537606,384007,217612,332821,460842,192050,4,574381651,126540759,9850410,78505586,721929,7,960,1030,558,2607,4144,561,1586,3,313667207,9464723,185514539,122880259,7,85824,128012,32021,384023,96042,384045,288046,5,105230663,658742735,35340951,62493354,75521266,49152266,5,8256,64012,64017,192042,192046,7,46735680,382914261,329320362,244317996,475635246,562800751,110393074,122880075,7,85824,128012,32021,384023,96042,384045,288046,2,10099882,78099570,67584264,7,77376,432007,64012,64017,336023,144042,48050,7,65527616,1068505990,1204223827,141225898,595362221,14019121,172129650,49152076,5,8256,64012,64017,192042,192046,2,437435857,75466543,1081344073,7,1806912,320012,1664017,1920023,1536046,4608047,960050,2,151946771,99568561,491789,5,704,1287,1324,2608,1330,4,42921671,79163212,19377681,5905390,14420232,7,19648,30727,7692,35857,5143,10282,12850,3,118734023,92815564,206289809,73728270,6,18112,704007,64021,192046,704048,64050,2,100835694,76214513,2459918,5,832,6407,25644,12848,6450,2,80845255,411625009,73728271,6,18112,128007,64021,192046,704048,64050,6,310304646,1021716589,20325422,447725743,744023473,252275442,103219462,7,113984,832007,128021,345623,38446,947248,243250,7,133244615,158869009,303767466,531989292,46635821,443199089,354575794,1435919,7,512,6406,3244,3246,9648,3249,1650,6,153665159,64699535,36055639,272106925,81600494,302241458,103220240,7,113984,832007,128021,345623,38446,947248,243250,2,129250700,23980885,493830,5,704,1287,1324,2608,1330,6,11092806,252743111,314882444,234478671,338792046,86876402,498705,5,704,1287,1324,2608,1330,3,127065735,2893580,123706515,122880274,7,138048,64012,128017,576023,256041,192042,128047,7,3327936,436561799,258459980,123781077,347720855,364438954,322350066,6146322,4,7488,16017,16041,32047,3,72147526,134140689,244325422,1638481,2,2752,12823,7,60838784,199012113,650511827,8898839,383198381,1348142,169337138,1638660,2,2752,12823,7,9410048,89628870,169297237,363166122,702255084,207122222,291982450,81920275,7,26176,192006,192017,192043,192045,64046,192047,5,781262854,230863210,366452333,90429297,245542898,722053,7,960,1030,558,2607,4144,561,1586,2,310143405,124857266,13108226,6,12864,64006,51207,38442,38448,25650,6,143741975,32573802,1006899245,195288175,260659376,410240498,57344079,5,21952,64021,256043,128046,128049,6,402746054,20378316,124378705,437231083,83305197,553095150,57345162,5,21952,64021,256043,128046,128049,2,188852654,368686833,73729035,6,18112,128007,64021,192046,704048,64050,6,35552518,293013255,82504140,343052499,142708373,12475054,103220241,7,113984,25607,128021,345623,38446,947248,243250,5,40572486,19285004,23084587,28984750,422391855,0,0,16,4035273133,20868694506,18468332018,1409250093,24256127951,14040310762,12660884466,5303686253,7859934679,14263530994,440703658,15495547629,10172435310,5167053679,1959771057,55227419633,1,99876096,7,14806974893,6441362541,591198898,22354836333,30767418223,7181384623,39932496879,2,625015361,340286336,9,7673837041,684587690,5388102322,18324806509,38152854383,4862917550,1260006321,25932143599,3906600114,1,309824,5,6176721773,1304460146,801352623,2343627759,3619982449,2,365037761,40851648,19,3249017228,1455620497,3785380266,8360104370,9368617745,1031304273,3255456875,4974683245,10700133741,19392850605,23474514670,17687657326,14893878127,7776627570,4650228654,1633762223,32497171439,17885699057,10773593074,1,164040833,20,20316451306,3332686322,9338885354,21367903473,15847585010,2956162519,12256540141,6267057647,23234590192,1430701554,5779860138,5591800498,14133975918,12386847599,25102793585,6048066418,9993104305,15012535279,31006530673,3907861682,1,43283200,16,2838831537,5117813226,8218514666,14602527986,31778719213,11017225714,2599525038,5555260269,22400883566,168273955697,19439078258,10907356082,56175713265,49354939505,64477887602,6163033266,1,111812288,18,6083236241,3642319277,22733251057,45846815985,2161550831,5177288177,3138790898,2245237421,881212078,3685812911,2179496625,2378541933,24723557231,2877381489,5316795250,1263987695,16281173106,3112119474,1,100423041,15,995922347,5852447149,3792613807,3138523569,2882339921,4135904362,2333873259,3630697134,4096404143,21041937261,25897003887,11240684401,10623437682,4694166450,10159971314,2,48192577,5442560,16,2226364815,15197057425,4211433969,1656472817,3853039085,80815599,834398894,5395036849,3631274861,2079566702,9714772847,4067375986,995556274,8812842097,14929230962,1868364978,1,78310592,14,19583914413,4480246258,10025280983,5967844849,179219114,4171782834,17668938605,13179513711,9434766193,1476807538,3043199918,9883863983,3783142383,2583604402,2,5580097,93782528,8,1235330546,2378357421,167365298,5233077101,10206161778,1097681839,4105833393,1969687730,2,234525121,118604864,20,5427892714,23527334385,15234007538,1732911921,1067271146,1480926194,5450007794,3305653613,9609700721,20554905069,9497347570,537418354,992537258,1526356845,8746707822,1473346417,1217739694,6882089905,26480393199,348687538,1,10990977,13,2091323890,2301359086,3689137262,3469837423,6457304554,12802438637,6070457842,2015460013,491182766,2925546162,3635686258,5124324335,2701810866,0,17,4211884458,9832583595,794698161,292533009,4331205421,1541506129,303609069,5539558893,1979282926,7651785325,3107732141,768105134,5722716907,5499091693,11831151343,5361376175,2929208303,2,126065089,66335552]
private theorem ok_20 : checkLeafNats false 21658 G_46 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,165736,23000,7,36343158652552460066256,143260890966567709361373,1825793208274126863388,60020009070239722554537,59377009918866879763481,83033278235887416591420,111008456730290555362430,24,48001,4,4224,8007,8013,8041,480003,7,23232,16007,64013,96015,96022,112041,48042,384004,6,32704,128006,64021,64022,64041,64049,10246,6,448,1286,1292,3862,3881,1323,384009,4,9792,64007,64013,128044,192108,5,4032,8016,8021,72043,24046,192076,6,4032,96006,8016,8021,72043,24046,3072012,6,40512,320012,128021,1536022,192043,576046,25690,6,448,7686,2572,5135,7725,7727,2944122,7,45632,320012,256015,384023,128042,832045,448047,203,2,70,112,53899,7,12102,10119,4173,207,8534,6186,8365,142,3,70,71,107,174,2,71,107,16038,7,704,1607,1612,1621,3222,4841,1642,1024073,7,17856,128006,192013,192043,128045,64046,128047,1920050,7,146112,704007,64012,384015,576023,128041,192042,48036,4,4224,8007,8021,8041,128018,2,11968,64015,384033,7,24384,166407,51213,38416,115223,51241,38442,384044,4,9792,64007,64021,128044,768105,5,8256,64013,64016,192042,192046,238,1,107,206,2,70,107,19,2067071018,26467139974,7980220807,3105177997,5859381674,10205254061,22623949233,6777946571,2577150422,1046835946,718861035,3268731629,2850874794,2924792429,2138708650,1151052460,16990091953,8564128625,6614908017,1,15134912,45,188416256,7,45632,320012,256015,384023,128042,832045,448047,7,78385152,8312518,306796236,572323305,790826,419914411,441216686,12289152,5,4032,8016,8021,72043,24046,3,436700501,23205227,57024305,122880257,7,85824,128012,32021,384023,96042,384045,288046,5,189995014,275054791,664353001,117067434,189598961,12289025,5,4032,8016,8021,72043,24046,7,248619264,160289095,263177676,7016341,203996265,275698477,542319281,2459905,7,1856,7686,2572,5135,7725,6446,7727,1,234664241,188416066,7,45632,320012,256015,384023,128042,832045,448047,1,403353069,122880067,7,85824,128012,32021,384023,96042,384045,288046,5,36753158,95976007,158777001,97982442,228905777,49153027,5,8256,64013,64016,192042,192046,7,14091072,372351622,213357453,114037077,547592813,169600814,158352943,122880260,7,138432,64012,384015,576023,128041,192042,256047,7,29715840,212529228,69849424,133917335,559391849,1249130,86299371,6145156,4,7488,16021,16041,32047,1,64277617,3073157,4,4224,8007,8013,8041,5,636418891,10908951,31271338,80566576,11922737,24577158,7,24384,166407,51213,38416,115223,51241,38442,2,41352298,105090801,24577159,7,23616,51213,38416,115223,51241,38442,25647,3,38863018,72613424,95034993,3074312,4,4224,8007,8013,8041,4,416641926,103907605,92156140,127681710,24576264,7,24384,166407,51213,38416,115223,51241,38442,7,20176704,146938252,181163536,422452438,641253481,210291946,928836593,3072265,4,4224,8007,8013,8041,4,224466246,52953095,194584874,312181553,1638666,3,2752,12807,12823,1,74728365,24578315,5,40256,128015,64041,64046,128047,2,26406506,417281201,1638667,2,2752,12823,7,19001152,384543686,67838157,113961168,37738134,94475693,223337713,1638476,2,2752,12823,7,59266048,20155974,592900555,196456396,61616981,1991852,87595441,3073034,4,4224,8007,8021,8041,4,103741894,720386507,13568426,86595437,24583179,6,32704,128006,64021,64022,64041,64049,3,139651718,99406122,22410673,24576077,5,40256,128015,64041,64046,128047,1,275510891,6145035,4,7488,16021,16041,32047,7,66621696,50143302,109777677,74966487,109084201,99203437,31493297,65537038,7,17856,128006,192013,192043,128045,64046,128047,7,658853958,49332935,3691781835,1232088204,330767317,154022678,60869164,122880271,7,146112,704007,64012,384015,576023,128041,192042,7,70703168,648817542,732417863,135635213,417512745,286656234,655631473,65536272,7,17856,128006,192013,192043,128045,64046,128047,2,94551309,97778861,1025039,7,704,1607,1612,1621,3222,4841,1642,5,381066899,176320085,36572715,454267439,717406641,65537169,7,17856,128006,192013,192043,128045,64046,128047,5,78242071,67594478,789874543,383763696,932516721,3073167,4,4224,8007,8021,8041,2,60571306,91175857,8194319,2,11968,64015,4,417912902,297654995,5303957,321656235,2457678,7,1856,7686,2572,5135,7725,6446,7727,1,56434609,65538322,7,17856,128006,192013,192043,128045,64046,128047,3,238235725,339810669,49349360,1638481,6,448,7686,2572,5135,7725,7727,7,1236396166,1034415756,378256077,158987600,2756451497,1636979117,19245294,1638675,6,448,7686,2572,5135,7725,7727,2,355348743,898062667,1640704,6,448,7686,2572,5135,7725,7727,5,1122956230,174068650,231101421,269375536,64819633,8192069,2,11968,64015,7,95569280,372472775,98460237,455358163,515082601,14648106,135264813,8192084,3,10048,64015,64047,7,46811968,74869702,301349133,206075087,60647575,20918057,72623150,8192277,2,11968,64015,1,24622726,3072072,4,4224,8007,8021,8041,7,51432128,343551878,182242317,217584981,41429609,185011370,109493166,24576073,6,32704,128006,64021,64022,64041,64049,1,162799793,12288082,5,4032,8016,8021,72043,24046,4,1608171,156095278,337185199,230850673,3073046,4,4224,8007,8013,8041,2,522177643,524430449,24577047,7,24384,166407,51213,38416,115223,51241,38442,3,12216723,2127061,51697963,3079180,4,4224,8007,8013,8041,6,121329670,67270343,5574859,225934739,155500329,115929713,0,0,11,6657192362,10000282029,31376040433,10993595759,298343021,2299693681,4484459178,25478408881,7811984111,2194201519,26751716465,1,306614465,9,141462186,19222932141,3200555695,20001999537,33326177135,23313795953,50985876463,48500452337,58467310705,4,125698370,86489027,186383936,234028996,10,7108333999,17035227889,3444218481,2218212013,4345158383,8304921453,26031967087,2848574383,13322673135,7010442225,3,44189314,163431747,260210241,2,23118156205,13336943473,4,193176837,55582147,607701377,57875716,15,10926248362,37870252459,43423330735,101455344049,23865381677,15237121005,126245485,5603637933,639036078,18661669551,714189489,49825885039,33066249199,42360736753,24605310001,3,50256771,669228288,257599556,15,7280452299,915051882,6519391600,16082884079,11369625073,6808128171,5858134705,12885957359,9280281329,1136454509,2185370478,26331495279,3479513969,3744983983,592489457,2,108255555,94537156,11,23970759085,897827246,61851378095,69851197873,19320852977,2989675754,114357183729,616772970,513481387,23235369839,17648282737,4,35118534,84873666,1194223680,28493572,16,6742868397,1779828078,336655727,5017195991,3968850541,532843178,988240559,8742025904,14692260529,843541230,14246255343,4473555823,1325022065,11956194289,18878663729,1384217713,4,23944258,95251011,138692865,78335940,18,3823841687,1964667306,23075586477,34798285231,55872647601,19809927665,23738839857,2779722797,56775894257,1427289450,3474421101,6660672109,47948683889,10566748843,2726746799,16667007665,4129139567,20442090480,3,582321728,136532673,203358212,14,560976279,9593663914,7085838765,30382997937,2280137585,2528245103,5384551089,15226747631,1273588589,3101195119,2532789167,5642615793,23628143665,4414700657,4,100588933,102399299,273191873,61247108,11,38663668141,3972445553,17858733553,1188711082,934128305,35787803375,13620292337,14889573229,2007214959,27070720943,2631904239,5,12330502,1366277,193159875,116051265,385604292,4,20387027823,4687887343,249973745,157064305,3,53866821,136624833,464199044,18,5068501418,7666373035,3470844335,7914222065,13098808019,6137766634,35277927153,3016521069,6211082929,14103390957,10902182638,14090853103,2006498158,17260886895,9027095409,4172635054,15192665007,6896843759,3,220439234,29108099,67425604,11,3441836461,23365772529,13294659057,293915242,4957301361,2155801262,5756881583,7258102449,8364882799,4330048495,16697043953,2,196297218,102896388,17,735949205,7066079658,2997141931,10730795437,2608132589,257544687,10170745837,4843926765,3141552749,4897712811,1768929966,529504943,10619378411,6036675311,18473839345,2821385073,41854249969,3,143676933,253572417,133959492]
private theorem ok_21 : checkLeafNats false 21658 G_44 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,127113,325834,347386,2,1813812847578736983085,149387219620782740946040,21,48001,4,4544,8013,8041,8048,896003,7,62144,128013,64035,192041,192045,192046,192047,2048004,6,210752,192016,320035,320043,128046,1024047,2048006,6,165824,64016,448035,448043,384046,1024047,384009,4,11584,128009,64013,192048,238,1,107,768076,6,10688,256009,64016,192035,192043,384047,384108,3,3904,128009,64021,3214,5,64,1635,1643,1647,1648,3246,3,64,1643,1648,512090,7,8128,192009,192023,192035,192045,128046,384047,203,1,99,384073,3,3904,128009,64013,768105,7,4288,80009,64013,96016,144023,48042,144045,128038,5,9408,16021,16042,16046,32047,48036,4,4544,8021,8041,8048,25650,6,2624,12823,6445,6446,6447,6448,512114,7,38976,64009,320023,64035,64045,128046,128047,3211,3,64,1635,1648,25618,7,2624,6423,6435,6441,12845,6446,19247,25702,3,1216,12841,12843,22,13715955747,123703342,22854848560,12593873763,9292886891,1126880111,27753669488,7359837550,26847552879,39565162729,8326732013,54972016880,23408769643,19698322095,82763950829,10449230574,1369258861,8000174958,32969657199,11987290992,4567157678,5213117359,1,477504960,36,2048256,6,512,8009,8023,8042,8045,16047,7,1641856,580957901,291387344,101241687,642435689,1612339819,3235961839,9216,1,107,1,445770027,32770304,7,8128,192009,192023,192035,192045,128046,384047,7,357762304,98293584,288908629,81148823,957741731,642818602,1228934509,73728257,6,51904,128009,64021,384023,384045,192047,5,172621965,527902167,412629411,513085485,348695022,24577025,3,3904,128009,64021,7,326130432,311865877,517944535,213961514,701427437,2131968175,1404416048,16386305,6,12096,64009,64023,64035,64045,128047,2,350092910,1162473199,2048066,6,512,8009,8023,8042,8045,16047,5,1003011863,139202795,2018948909,699316590,1711208175,73728067,6,51904,128009,64021,384023,384045,192047,2,491219479,125707947,49153027,7,4288,80009,64013,96016,144023,48042,144045,5,62433933,315972174,1619670563,719336495,1530832880,32768260,7,38976,64009,320023,64035,64045,128046,128047,7,53251456,504211721,4442829,66392149,244611351,694152809,9865898,32770308,7,38976,64009,320023,320035,64045,128046,384047,3,10321902,162669295,354085168,1638469,4,3264,12841,12845,12847,3,492150059,326551023,616516912,4916358,7,6208,10253,7696,23063,10281,7722,33328,3,407428077,484045359,180238512,3073159,4,4544,8013,8041,8048,7,214911232,405866125,246416,1453377385,1053399469,273660206,221807600,3079176,4,4544,8013,8041,8048,2,335725099,144826864,1638470,6,2624,12823,6445,6446,6447,6448,3,278255267,2821614,148870127,1638473,4,2752,12823,12835,12847,3,283753379,250248813,8975086,1638472,2,2752,12823,7,89366912,1322957,82375445,57801559,543302377,7947498,398468079,3074314,4,4544,8013,8041,8048,7,123589056,54883085,1169703849,455374381,209548142,928372463,1440305264,1640715,4,3264,12841,12845,12847,3,255890711,310138669,425871343,3073164,4,4544,8021,8041,8048,6,206248969,357041997,511163669,767531927,1600795949,478818350,1638668,6,2624,12823,6445,6446,6447,6448,7,343447501,6676821,267940503,168986669,568992622,1471458927,82014128,1638667,3,3264,12823,12848,2,608423339,551939565,131073165,6,210752,192016,320035,320043,128046,1024047,2,203783661,294760111,1638669,7,2624,6423,6435,6441,12845,6446,19247,3,90111587,195461227,485647727,3073035,4,4544,8021,8041,8048,7,702214861,33416912,1124253027,2059428457,729032493,26573038,1112971503,8193036,5,9408,16021,16042,16046,32047,7,171439680,131147605,4650263,996155629,717010990,2398943855,51445936,24577038,3,3904,128009,64013,7,117300736,1051074957,287647184,2440295127,786543977,262977391,1676723440,24577167,3,3904,128009,64013,3,1232499885,548407342,2207304943,24576272,3,3904,128009,64013,1,689717731,24576273,4,11584,128009,64013,192048,1,91072047,1638674,2,2752,12823,7,18973248,147949769,213914701,55695125,37707373,258528495,153483184,24578323,3,3904,128009,64013,1,874356067,16384078,6,12096,64009,64023,64035,64045,128047,1,323795631,12289042,4,11072,64009,32021,96041,2,118285485,158590574,24577044,4,11584,128009,64013,192048,1,279031403,5,22004782081518,181768983280367,309642880715631,201731153972143,596016385756143,0,16,19083973487,16319533,8769451054,21763687471,22055667053,5328733550,2117510635,76174219491,72463370480,115137436271,32455752558,170512341871,9700019056,6220680110,51974044656,20264283184,1,470423041,7,37381141975,18303264237,9157319343,42536844141,12784847726,12416408431,211823664,0,14,123573102,26310447983,3119019054,26156217711,15339787735,19943155179,6186857966,27482970349,28719024751,8139381485,21303495533,28990114670,56378780527,13975305200,0,16,11114272215,33421317611,36864394733,19253229038,38658389487,14126082286,20162869935,19596290795,124567145197,45081197294,123723340527,32223460205,23236467566,110302694255,6124276654,65205369839,1,10209089,19,11782103087,4538037099,189571950,12280849264,2531197998,129987632,14293992815,41241028075,54611445229,14821389806,45691992291,774408429,41964419312,14205364911,88518490861,41070164718,30030527341,28899572590,76232895343,1,52856512,16,5902504558,21829919599,3586552878,2956248430,23417832815,3835282903,24223778283,10936338667,52178303216,1464490607,993966766,9070615277,14206630766,677890928,38322977776,9675385904,0,19,322785327,11805406061,13772395374,34430341999,4049671213,10706650158,35175826479,19705165291,15391917551,61989438960,48054655211,7211002477,4502457006,45161970351,88355814123,12263779184,404868014,19887508400,42408897584,2,102027072,495388417,18,1205429101,24495903598,10172384111,16129389613,12635276334,69287658543,10016421335,26189321707,42538362350,32731433581,6242323055,22443322030,69520673455,86888245995,73107118832,24634067822,35282095024,25399839792,1,1282605888,21,2986893359,29264184174,5401088880,37637719086,39079228463,35534529584,21294220653,85465130478,156875192547,125868386539,68587174125,216189049072,152753052269,57115388589,9324628655,82202430187,23101926254,132534815599,157672688496,67502255022,167955590063,0,20,3032679277,5713372014,4551652207,21863253037,24748454958,72708482095,4589544919,27996489195,6349694447,6363736301,15846119664,33314876013,78344813166,12277938862,70194789039,65821752043,58172152560,82204875630,17987431344,31231032368,1,1385406848,20,200331310,16867107694,11444392815,1194058798,13361849391,10164172247,18309187051,21673829869,72570448109,2550552816,43367901805,43071113838,64965126767,9933613742,32480819887,32566713069,10615851759,2765413294,2164616112,84400811056,1,332672192,16,664450095,3510936942,23503951215,58124989931,58877515245,34075735534,152594339311,66164345072,23181249133,123956054763,54496926445,33266846446,114651048687,16085724078,56774519727,86978399280,0,17,57006977647,12359562091,15247065966,17746773039,10329728471,41817359851,31892760045,1262225643,85637286125,69390498413,55558036078,80670415471,33489189551,50578713325,14196275950,5784693678,95231974448,2,243508288,15277057,19,2340343854,6865654638,10099004782,29813384683,75636667885,17204643310,9713534447,58023700715,73128880365,40476264687,25045695150,57725921967,25256291051,67170429677,81331272431,5099150189,32731695982,3255851887,67886890032,0,20,284787565,13566698350,41214428015,10893484912,57066541,2419971118,23980934192,30247941487,1452873198,46276827363,22460213483,30060853488,30672837227,18168846957,56852851310,56168532591,14508051119,18307697518,47951477680,32361888752,1,245082304]
private theorem ok_22 : checkLeafNats false 21658 G_51 L_22 = true := by decide +kernel
private def L_23 : List Nat := [1000000,50364,145186,303263,0,21,4864001,7,457408,1056013,32045,352046,768047,128049,160051,3840003,7,276928,736013,480045,928046,768047,128050,96051,2048004,6,210752,192016,320035,320043,128046,1024047,2048006,6,165824,64016,448035,448043,384046,1024047,64009,7,2112,8013,8016,8035,32045,8046,32047,238,1,107,206,3,99,107,111,512014,7,7104,64016,192035,192043,256045,128046,512047,1920108,7,30656,640014,192021,384043,384045,384047,128050,576076,7,11072,256014,192035,192043,96045,384047,32050,64044,7,2112,8016,8021,8043,32045,8046,32047,203,1,99,140890,7,4928,19235,19243,57645,6446,57647,19250,243322,7,7104,44843,83245,6446,38447,19250,25651,102506,5,13888,25635,38443,12845,12851,1920073,7,30656,192013,640014,384035,384045,384047,128050,45094,7,3392,5141,2603,1581,9262,6191,1587,864036,7,82752,16016,112021,48041,48046,96047,48049,480050,7,50368,16013,120045,88046,168047,8050,96051,96011,7,1152,8013,8016,24035,48045,24046,48047,134500,5,9792,12816,22421,9641,19250,24,9267322923,5744910381,950833198,3268808751,5040762930,2317517682,3180266542,3716666415,15763903853,54330734,17299232111,6811093229,6620891375,3501550315,13658217202,4834138867,8699751278,14538996591,6752746352,4078394287,1227819953,851287218,935591091,2150776051,0,40,15565056,7,7104,44843,83245,6446,38447,19250,25651,6,129423680,38034640,832883499,2191650669,183832114,257335859,122881152,7,30656,640014,192021,384043,384045,384047,128050,1,523098411,9013504,7,4928,19235,19243,57645,6446,57647,19250,7,116692992,1285656717,114918800,1881898089,3034620651,146737262,3374291887,172032257,7,125888,256014,192021,768023,1152045,576047,128050,7,17170240,348577101,54390997,557997166,634525871,186423090,331249331,122881025,7,30656,640014,192021,384043,384045,384047,128050,7,258514880,196327949,774142997,1379977133,2321385007,564884018,241132659,12290305,5,10688,64014,96045,96047,32050,2,434669805,562651887,15564866,7,7104,44843,83245,6446,38447,19250,25651,2,79231597,380323119,172033154,7,25536,128013,512016,192035,768045,192050,192051,1,65694386,6151170,7,1152,8013,8016,24035,48045,24046,48047,2,12848493,17722222,172033027,7,25536,128013,512016,192035,768045,192050,192051,5,27866000,491481891,202948203,1003200301,1059791727,85197060,7,117824,25635,38443,12845,51246,153650,217651,5,77770560,114782093,359627113,533780783,158122483,81922308,7,121536,32013,160045,96046,256047,256050,32051,2,306959275,48014382,40960069,7,84672,64013,160045,32046,352047,32050,64051,1,24391411,311296070,7,614464,288013,672045,96046,1536047,256049,928051,5,775669547,36887341,54004590,596589423,115478899,1638471,2,2752,12823,6,105400576,70486989,122830544,230930733,200751663,16952179,81920072,7,140608,96013,480045,288046,768047,128050,96051,4,228512653,433153071,162604274,113524147,30720073,7,50368,16013,120045,88046,168047,8050,96051,4,512874221,247623790,300849199,49790514,311297160,7,457408,1056013,32045,352046,768047,128049,160051,7,234243008,270967949,306871723,137254893,15958190,40755505,124630515,21505161,7,28416,56013,8016,24041,24046,48049,24051,5,72218221,173236462,66639983,111341234,20332723,311303175,7,457408,1056013,32045,352046,768047,128049,160051,4,98189742,476402799,4569586,69630323,8602762,5,9792,22413,12816,9641,19250,3,47522285,99613422,173583218,40962315,7,84672,64013,160045,32046,352047,32050,64051,4,557027501,200105838,298862383,175174706,311296267,7,614464,288013,672045,96046,1536047,256049,928051,3,354274667,526720687,412211,311298316,7,457408,1056013,32045,352046,768047,128049,160051,3,2290576555,1105620079,2188275,55296076,7,82752,16016,112021,48041,48046,96047,48049,5,422470507,27907053,418726702,1195597679,552585011,131072077,6,210752,192016,320035,320043,128046,1024047,1,15164975,311296269,7,457408,1056013,32045,352046,768047,128049,160051,4,843050413,326533678,986565231,58237682,21504268,7,28416,56013,8016,24041,24046,48049,24051,6,1862846989,790055469,387398062,1840849007,218687410,519453555,8270,1,111,3,11542125,87176815,1322098,55297035,7,82752,16016,112021,48041,48046,96047,48049,6,1074033741,188492909,237089006,297409775,28884273,227524339,55297167,7,82752,16016,112021,48041,48046,96047,48049,7,164816704,649827405,1170884757,2865103277,909052654,3022917679,1073149362,122881040,7,30656,192013,640014,384035,384045,384047,128050,6,195278656,1075061261,83061077,384696494,1081438383,523001971,122881169,7,30656,192013,640014,384035,384045,384047,128050,1,219957677,122880274,7,30656,192013,640014,384035,384045,384047,128050,2,80844461,336527282,1638675,2,2752,12823,6,207418445,489018896,744302637,153634030,1332697263,72535985,8602643,5,9792,12816,22421,9641,19250,4,67277995,523542573,310839406,182049330,12288080,5,10688,64014,96045,96047,32050,3,55780269,12392622,168291887,49154323,7,86464,48013,80014,144023,96045,240047,112050,2,130471982,231681650,9011281,7,4928,19235,19243,57645,6446,57647,19250,6,71098688,814268203,1096083693,828058607,546965234,416775667,6145044,7,1152,8013,8016,24035,48045,24046,48047,3,59212717,331224047,29394866,13,8788853420910,109977894028143,1994679846254,76897054197998,292948388326127,200779607972717,78880984320878,547725682547567,50693628349298,41412248427438,376913388534703,735062743206895,197541170215922,0,18,41137006,14158668845,2525078575,8546513970,16705828205,9119442286,33222325615,391136626,1065396466,17178909422,25669622515,22728321901,1097235310,16809470834,17913609199,29550762995,1106869426,9910025459,0,9,3267601454,30195235693,19370638190,24268802930,7403621235,5006240691,20583701491,7443705010,178121907,0,17,18475819885,17945600879,10733405042,8980943919,11239746159,969390827,433605358,8474192627,20385352557,7212034926,17327131506,4382591859,15100349359,14326750131,2080951474,1362492595,5334338803,0,19,12649472878,11387843439,2324722610,17627087917,10106946606,32189495533,5700778222,10848008434,64241109739,66695375597,126167931631,27176553202,16934107891,807537517,4950748014,42421136239,13305920430,3715927027,6505549043,0,18,27025121325,5771919406,29049799533,3893523310,18537657203,9037087790,2674873391,2336208242,38664149613,14569978478,27855284971,27384380143,17053756275,13741783987,23050755059,9857252530,4723952819,3180018931,0,16,2405523502,6929806189,23336629103,7581672306,12286198829,1933206574,9046832175,1133856110,11227657711,27098790125,17095522546,217611123,8916429743,3463170993,6423292851,6083955955,0,13,1870693230,4563907443,9674826799,11075208558,3039188338,27124075374,19899521903,18933959537,486947763,25115589615,37635124209,1292168370,3128364275,0,19,5326009197,8918471534,29916205935,16737932146,26907481135,36934851181,3077823090,18480700139,17555708659,7166778222,22076222321,5185604466,15543983023,7809911730,17349798835,15829564402,14672948211,19758824627,3392093427,0,15,45006259053,9181852526,45966988143,16809673586,240333683,8066806830,4355441711,35228293741,21900610162,7107496683,27261999985,8983788467,31263157235,8264142003,3441511667,0,19,25696342893,6292628334,46352778095,9255486322,730530862,21607003183,20210021741,6480549358,14846192237,17020607090,20480396011,12743510771,5356956526,7375137651,6399089587,13051218931,8426773618,1831140531,2146446579,0,18,4668896110,6016071021,11727385967,2825745778,26378864111,14833715823,11260807917,17072261871,3418913523,20506028910,2249853811,6433549230,10796542895,8873593778,3901950899,1286544562,8459197619,1834609907,0,13,2476229679,14652548461,51568797039,68870855403,13447133934,20592679667,38194699119,24432970609,11322178479,5608663985,8750898161,703253682,2956725427,0,15,10580128622,11362206575,8853038125,12375852397,6475003247,3242628466,8685861742,9082628979,725187502,269032370,5812411315,17618451441,705465458,7255481523,632614131,0,16,487591982,3678393198,60021117807,1241203570,2237031471,25294792045,25211602414,10209961455,2498804333,4877482606,21131291503,5042846578,4741168047,14326707,3951553714,8332233907,0,21,1126326318,4030477163,30664594285,3430445934,24931066735,21252215666,8080208942,168481839,4769555951,46583638255,66286094957,19428666099,27392670573,4767726446,22024674161,5291891634,8176081843,32665570291,2275761330,16311930035,3134049523,0]
private theorem ok_23 : checkLeafNats false 21658 G_57 L_23 = true := by decide +kernel
private def L_24 : List Nat := [1000000,275874,726559,893736,0,19,128001,2,11968,64011,768003,7,54976,192011,64013,96045,160046,96047,32050,5248004,7,558656,512021,320041,192046,1088047,64050,512051,13056006,7,1117888,256021,2112043,2368046,3648047,320050,960051,1216009,7,48832,144013,336045,48046,160047,128049,144051,238,1,107,972878,7,7744,422443,89645,25646,153647,76850,140851,704014,7,17856,32021,192043,256045,128046,320047,96051,512108,7,8384,128021,64023,128045,32048,32050,64051,2624076,7,65728,576021,384023,736045,320047,352050,704051,66507,7,4749,1488,8106,10989,2736,5810,9075,194650,7,7232,23083,84525,10286,61487,30770,7731,121722,7,3136,9642,19243,41645,32047,16049,19250,8832073,7,172608,704013,896016,1152023,2304045,768050,1152051,128038,5,9408,16021,16042,16046,32047,2176050,7,215104,192011,704045,512046,896047,640049,448050,1088018,7,117184,192011,432045,240046,624047,96049,176050,35954,7,3008,2602,1325,1326,3887,7729,9010,864036,7,82752,16016,112021,48041,48046,96047,48049,20,1133744174,6671061043,1802597227,11657458541,8740655987,3604300846,10355815789,9844495727,4216506995,2116475566,7175338671,6817016562,10018757486,19628804975,2616675185,25166105459,2119633843,29527673843,1659599987,406371506,0,37,7782656,7,3136,9642,19243,41645,32047,16049,19250,6,55221248,45765205,11524586,331957035,1297828269,856900271,32769152,7,8384,128021,64023,128045,32048,32050,64051,3,817227691,806255151,220215539,12454144,7,7232,23083,84525,10286,61487,30770,7731,5,464369216,121348685,338898192,833607083,39304051,45063168,7,17856,32021,192043,256045,128046,320047,96051,1,338265519,335872257,7,246464,448021,2048023,2176045,832047,128050,256051,4,211664269,187704814,1308890991,113121458,32769025,7,8384,128021,64023,128045,32048,32050,64051,7,301787136,100529037,278638485,286758231,410331885,340824431,226258737,167938305,7,147264,128021,960023,1184045,800047,224050,448051,2,265191469,114330670,180231169,7,133312,384021,192043,960045,128046,1024047,448051,3,14742829,3622254,578662703,155655170,7,46912,224013,928045,480046,384047,64049,224051,1,157843117,1155073027,7,161088,1024013,3136016,2304023,768042,5184045,960050,2,548624301,87306355,2294020,7,3008,2602,1325,1326,3887,7729,9010,6,754240,50319629,19766480,265197143,452548143,179831857,8602756,5,9792,12816,22421,9641,19250,6,4553933,130104298,95951661,14412206,371119665,233591026,34818308,7,51264,32011,72045,40046,104047,16049,120050,3,2280302,84223154,475967667,835591172,7,1117888,256021,2112043,2368046,3648047,320050,960051,2,157471214,395988975,139264069,7,281664,512011,608045,96046,1120047,256049,288050,6,17921152,260333133,370562133,166037166,282004273,137918451,1392710,7,2624,3211,4525,1326,7727,7089,3890,5,646989995,583498285,324420527,166772785,394473650,1638471,2,2752,12823,7,10994560,277915305,130974250,480041005,1135315759,83859185,48899058,69632072,7,117184,192011,432045,240046,624047,96049,176050,5,397840781,555143533,224794990,1227956335,59219250,139264073,7,215104,192011,704045,512046,896047,640049,448050,1,75918767,8193160,2,11968,64011,6,293992256,363323789,121405101,189170030,272619249,364581618,294913161,7,381632,704013,768041,192042,128046,960049,64050,1,259870253,8199175,2,11968,64011,3,4502861,313829551,151396915,139266314,7,281664,512011,608045,96046,1120047,256049,288050,4,452179245,228455534,449684399,100215730,1392906,7,2624,3211,4525,1326,7727,7089,3890,1,36670130,8194315,2,11968,64011,3,1485614059,1780524079,171197617,55296075,7,82752,16016,112021,48041,48046,96047,48049,6,363571307,260670445,500417838,1125541295,829962609,392162994,335872076,7,558656,512021,320041,192046,1088047,64050,512051,2,75367982,345135663,8192268,2,11968,64011,5,39850347,1241298541,473478318,831830511,434986418,294912267,7,381632,704013,768041,192042,128046,960049,64050,3,3785912331,8776625,321781235,55297034,7,82752,16016,112021,48041,48046,96047,48049,6,29880960,2032290891,995740201,11276650,681910061,96970930,55297165,7,82752,16016,112021,48041,48046,96047,48049,7,339584256,613481003,823703533,191276590,1016967727,114955058,263155123,565249038,7,172608,704013,896016,1152023,2304045,768050,1152051,6,185498880,700521741,4086571177,1171914285,354419759,704900145,565248271,7,172608,704013,896016,1152023,2304045,768050,1152051,5,97456269,844068269,223509358,293120306,646359859,565250320,7,172608,704013,896016,1152023,2304045,768050,1152051,3,233024941,987304559,9799539,77824273,7,48832,144013,336045,48046,160047,128049,144051,5,323461549,29363438,883518511,21062514,106614835,167936078,7,147264,128021,960023,1184045,800047,224050,448051,3,406767469,101061870,238374767,12451922,7,7232,23083,84525,10286,61487,30770,7731,5,628079979,248554094,636792687,158502769,517823986,16,2322445336621,55405699119,12839668675438,47107623888237,191471628253935,558589134191469,250975673580398,943291984591727,62939274259313,180458311764850,57321588423598,383868240894895,60262003317683,702795486911471,9749552901105,136726174911474,0,17,1116554093,32630117421,34640901167,16065779054,29867062639,5885033134,5697399531,13348055794,18916125553,35557006195,8325516209,17466510259,3687631857,21104675827,5665979506,4147207347,8948538611,0,9,16437216110,2733548589,11788665903,14533612909,5507589486,9905666926,2329611123,169319345,979049650,0,14,35013325677,3138364270,57386595183,4002944045,8339830127,4480841202,11389889197,1115757425,9280170867,5926226863,5420010417,17981123569,1938791538,1946672371,0,18,2711687215,3921806190,7302063149,3612869999,35370756843,18089855725,4406110958,51700755183,11002247922,6470519666,53070728051,8564689838,1865661362,8136866739,40624167923,3051363506,7012637875,3756596467,0,19,14896005165,9555894319,11357709165,11864904558,20631680365,9212106095,30477359851,6231276269,15155866351,21645929202,98974451,5721963378,11489688435,11531750319,2175032242,27193031667,8440061043,5457165490,12428745907,0,16,1234842355,21351846765,11689030515,9724171311,1157985646,10243431021,2570697389,6255778478,12984208241,57537076083,22006700975,8724769713,20252732339,19160067057,69786774515,10464894131,0,20,5426528302,15977411309,40235156525,5147022382,60261356591,4789859694,7342552431,65372771823,8142183090,42145102571,8571931378,34078862067,27534785391,6593821615,27103865777,5384244146,404392945,3012340850,4069645490,15084911859,0,20,2700070963,22529524589,2027967342,57481114479,11215356786,9165017971,11659625517,4298245167,9288263027,15133645421,1207630510,10988583599,10184071915,5711158126,19930868595,1451760562,7784930227,26798414835,3718909043,2848287922,0,18,12017640269,26863416173,8189879150,71855051631,8291730290,47825716269,879682606,40543884335,15136081390,36524496367,13801899506,24042396269,12289764075,38335302387,2805861230,522075059,1683942514,6882299123,0,18,28115510125,10986677102,17153413999,10837787506,8291619887,15499863405,7994426734,29807520365,28856253101,12075838126,26751515311,7460408043,7853804466,1383287731,18340604915,7304363122,4434263155,7386680498,0,21,8520228910,250778355,3349476205,8589210478,7503455087,6526117229,156411246,168723823,8515360239,7078716915,4782049902,25780251247,8127629999,8951290603,18091506418,12518865778,293985198,3827702705,46734023664,9161915507,5093276850,0,18,1315143725,389034030,19722056563,6623880239,42824172909,71742403951,12091681389,125670226667,44496038638,95774546671,4570184558,5036936049,30759668655,5596834737,3708603315,20141698035,8679816306,8418766002,0,21,34684973,8797581358,13053722671,21425320691,3606938445,4144665454,11706454895,5425005615,5501502829,6564832750,50814068207,16170322542,6414097071,18604120818,12645751666,8836123507,3002809265,29418433523,7961005170,5444549747,10023808178,0,14,1462112301,4327326446,61314655087,5938066477,16956655090,2548026030,10317884141,5191727858,9310894962,7895989107,14002600879,7247723442,9128188914,368606386,0,16,9085530862,39201432429,36339204975,12972172147,2560619566,7305073711,11659969901,7547038317,1461107571,6099106735,2405596082,1239890867,878205939,16538258547,4082748594,14098111667,0]
private theorem ok_24 : checkLeafNats false 21658 G_58 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,205874,373209,1000000,0,19,128001,2,11968,64011,896003,7,62144,128013,64035,192041,192045,192046,192047,1920004,7,188608,256013,192041,768043,64046,960047,64050,1024006,6,81472,64013,128035,320043,192046,512047,640009,6,25792,64013,128035,128045,128047,64050,238,1,107,206,3,99,107,111,35214,7,704,14435,14443,8045,4846,25647,3250,51308,7,1088,6423,19243,6445,12847,28848,9650,256076,6,3392,64013,192043,64045,192047,64048,203,1,99,51290,6,1472,12835,12842,25645,51247,25648,16122,7,384,3223,3242,1643,6445,8047,3248,64106,6,8768,6423,6442,19243,12845,6448,256073,6,3392,64013,64043,64045,64047,64048,64036,7,5952,19241,19243,12847,6448,6449,6450,793638,7,57792,115241,243243,128046,153647,76849,12850,1024050,7,101568,64011,448023,384045,320046,448047,64049,25618,7,2624,6423,6435,6441,12845,6446,19247,25,18963685411,5032308779,3562446894,22653812783,10183876656,2194440242,41910285155,2069812075,52745212783,4454536050,48641320432,10317875433,15018911978,26667358443,1834379502,6621784686,21924637298,9322797741,626072242,31011429101,126502918895,3977337709,13923130226,4995386289,2010692722,0,35,1024256,7,384,3223,3242,1643,6445,8047,3248,5,149902720,92501581,489804267,2347430831,79512241,3277952,7,1088,6423,19243,6445,12847,28848,9650,4,396059627,142452525,368696815,351712560,3279104,6,1472,12835,12842,25645,51247,25648,6,318300672,1050588877,2855803883,365226029,672411054,157936370,2259968,7,704,14435,14443,8045,4846,25647,3250,2,96241262,138547567,3277057,7,2496,19223,6443,19245,12847,9648,3250,5,345142669,705918359,430849197,465805550,326266415,3277825,7,1088,6423,19243,6445,12847,28848,9650,6,309724096,139557335,52546089,1103646059,2302995439,386938545,40967169,7,25792,64013,128035,320043,128045,448047,64050,2,47774894,265288111,1024066,7,384,3223,3242,1643,6445,8047,3248,3,228626413,306832238,3009235695,61447170,7,16192,64013,288035,288045,160046,288047,64050,1,49551534,3073027,6,384,8013,8043,8045,16048,8049,2,282837027,323342642,3277060,5,3904,25623,12835,12842,25647,1,68940718,65543172,6,81472,64013,128035,320043,192046,512047,2,147362478,368583983,1638469,4,3264,12841,12845,12847,3,114691927,340182383,362483634,32768070,7,61888,64011,192023,128045,64046,192047,64049,6,83654272,312615530,437655147,308309741,1424130160,48411761,1638471,2,2752,12823,1,80453487,1638472,7,2624,6423,6435,6441,12845,6446,19247,5,34622477,59816941,217123118,415793327,259411890,65536073,7,101568,64011,448023,384045,320046,448047,64049,4,410705111,314898669,131768878,1311203119,8193160,2,11968,64011,7,259236224,1569127715,1847560681,212751146,1845619629,2460023919,1570129136,106497161,7,138048,256013,64023,256041,64042,64046,320049,5,294326541,61134435,476755374,485193263,241740722,8199175,2,11968,64011,1,90231535,1640714,4,3264,12841,12845,12847,4,734456685,114461614,847594095,532019248,32768266,7,61888,64011,192023,128045,64046,192047,64049,3,17026775,367744363,193621678,8194315,2,11968,64011,6,783120215,1114420395,552975213,703928174,1991544303,121654256,4096075,7,5952,19241,19243,12847,6448,6449,6450,6,557023255,683231531,128381613,254873710,1380469231,317991857,8192268,2,11968,64011,4,449568045,525663470,709492655,1035536816,106496267,7,138048,256013,64023,256041,64042,64046,320049,6,2297292171,488401549,987663277,317738350,1365141999,40223666,8269,1,111,1,5070578,4097034,7,5952,19241,19243,12847,6448,6449,6450,6,1402677325,1324035351,1134647277,1034749422,3463059119,13196913,4097166,7,5952,19241,19243,12847,6448,6449,6450,7,381549184,37952589,377607595,1103476653,503281774,713723375,1386567344,16385167,6,3392,64013,64043,64045,64047,64048,2,265381165,632340463,16385040,6,3392,64013,64043,64045,64047,64048,6,191611776,1957947531,1685268119,272065001,1258365679,262191409,16384273,6,3392,64013,64043,64045,64047,64048,2,53384238,1588667759,16386322,6,3392,64013,64043,64045,64047,64048,2,2819141283,18687597,204880,4,192,1645,1647,1648,3,430455661,389756462,127971823,3276879,6,1472,12835,12842,25645,51247,25648,5,1236516247,99456171,2086128941,536514287,2485882864,8,3473835107182,433939830577389,202284762220782,1053065666452335,5628466297714,4461687761838,408904273574831,600791086717935,0,15,11034489709,13431423854,25475778007,71798687211,15448217827,16643246317,39025548013,39222401774,26006096623,16034384750,21344574322,5719792559,1465858993,5999393777,18287766578,0,10,24773124846,15319152109,41432676589,16304921261,99083147951,48754113262,18217163629,27105762225,29386652658,3527580850,0,15,9126630126,24587682669,45523518319,21925692887,10432734699,44783962339,4212284014,10147740334,28072475501,35359206254,15933414255,53597645743,1436068785,6402493425,5117324338,0,19,13536351086,3353679319,6818817515,19269252589,26095773923,75926886637,6347528430,10739673327,68127005295,26697894574,30001253099,80048024301,19149683438,196120185583,64319146736,23614548846,2281409392,41705507760,52843179056,0,22,5379895342,59474079791,22493533005,34434319213,15606993774,119494067055,109697295843,125378996459,122750568685,29759420654,134867347696,590314159,5333056235,14386092782,173870590703,15687903984,28122970989,4319419247,2079394674,13175876527,13934283698,31673522,0,15,1371676718,67217621743,24587682669,21925692887,10432734699,44783962339,39492569327,13110266542,8790100719,28072475501,31237323630,43239279535,448560050,9161645042,5117324338,0,21,1868161070,32269357103,24658576237,10960155502,61589145047,59813217773,82210883055,9244158179,16423180528,31101749870,35792390891,99794647789,20701989614,81494072047,42407848688,304470893,66646760305,41977625521,3529817010,34341903345,11360320562,0,18,520515630,9751868269,37494965103,3240310253,18820167907,9216149741,728119534,40443562731,24313391855,31034280689,14300371698,5441280878,11129772913,6909672366,6075902895,218389426,22006922224,2972974258,0,19,15971779405,81683817325,21903700846,49392493423,60735096301,111153871075,111668791531,47390435570,14071876331,62630820594,20142394221,8270261102,30315785071,60131171185,22655568817,3690240946,17833012209,31234608114,1678638258,0,18,11268391789,34384819055,18820167907,2772245101,7204793005,40443562731,1747184366,29379566319,31034280689,14300371698,582183791,6814243697,1282489202,5963271086,291150769,21028908016,978017265,2972974258,0,18,6692881262,21268588011,36622935534,136448288239,63741810160,53479012590,187520608495,20013812334,28510857901,13181131501,7531006702,94816062191,14316673776,63333542765,239698881392,20709768049,8156802031,126559960112,0,15,373690413,34157299179,90631673325,107184317935,72462919152,12723006062,10800814766,114376948459,115840117485,27283684078,182567627503,52814953329,23446293425,15028403183,1948195826,0,20,58474542,3631550511,2424353645,5653279598,21268588011,17548432877,105698473455,63741810160,16856082670,141708781807,46825233006,48456440493,24379697901,79128255215,14316673776,24720456557,162827594608,37662538672,53342837744,126559960112,0,14,9585697645,40269423471,3108599278,5315769839,9028070061,10133318318,12047968943,51376225005,37945138029,50303142768,328731569,28936866800,10258140208,4082900146,0,19,31991792483,6277665643,22393901933,9552397166,10607293295,5696717682,52534789613,784127474,43298375913,117624760557,61284800750,186637900015,9822861934,71658556015,18723765101,4922121073,15747959729,23809752049,7320833202,0]
private theorem ok_25 : checkLeafNats false 21658 G_56 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,239575,537100,934684,0,22,128001,2,11968,64011,1024003,7,73536,448011,64023,128045,192046,64047,64049,2112004,7,222528,208016,160021,240045,192046,816047,240049,4224006,7,356544,160016,448021,672045,960046,1440047,672049,1408009,7,48448,192013,192016,768045,192046,640047,64049,4224078,7,33216,64016,1024021,1536045,384046,576047,1536049,281614,7,5568,38416,51221,217645,89646,204847,76849,704046,7,8512,32016,160021,416045,192046,288047,64049,1408108,7,25536,128014,320021,384045,128047,256048,128049,704076,7,19648,192014,128021,224045,192047,32048,192049,4224044,7,139584,448016,832021,2304045,576046,1920047,192049,1920075,6,4032,128013,128016,192042,384045,384049,5210,7,192,1047,554,555,2093,2095,1073,2682,7,64,791,426,427,941,943,177,64106,6,8768,6423,6442,19243,12845,6448,1664073,7,34624,192013,384014,384045,128047,256048,128049,128038,5,9408,16021,16042,16046,32047,384050,7,35776,64011,64019,192023,192045,128046,192047,409618,7,44224,64011,140823,179245,115246,243247,38449,22514,7,1856,11223,3242,1645,1646,4847,1649,128036,2,11968,64019,384048,7,41792,128011,128019,192023,192045,64046,192047,24,6405799952,3855007789,2952859694,6878437425,13455639376,26741265261,2433241966,2408518511,7383905137,2204132373,15152407597,10937705518,24779867183,8158446641,2190820693,5325544045,7548893809,17282698094,35945155439,1569688494,10256870319,9307089841,4243561455,6985931761,0,38,164096,7,64,791,426,427,941,943,177,6,91891712,246468245,133209815,123981482,215624365,292490545,90113152,7,25536,128014,320021,384045,128047,256048,128049,3,173977104,403204949,440730287,329984,7,192,1047,554,555,2093,2095,1073,5,227391104,1180712910,48965461,734011181,408212593,18029568,7,5568,38416,51221,217645,89646,204847,76849,2,39449582,142241073,57344257,6,43072,64021,256023,384045,192047,128048,5,710885707,455345623,565308845,254975790,966511727,90113025,7,25536,128014,320021,384045,128047,256048,128049,6,275031424,232207317,371506327,316138346,353284525,766793711,207105,4,192,1645,1647,1648,1,92585393,33799169,7,21504,104016,80021,384045,96046,408047,120049,3,101496365,155808047,36360049,135175170,7,31296,224013,224016,1248045,576046,864047,192049,2,90664715,10208653,516097027,7,80064,512013,1088016,1152023,384042,2112045,960048,3,195649901,43200110,178940785,1433860,7,1856,11223,3242,1645,1646,4847,1649,6,9737152,35597837,49307856,188881901,283621167,48791088,131074308,7,193728,64011,960023,384045,320046,448047,448049,1,116208561,270343172,7,356544,160016,448021,672045,960046,1440047,672049,4,22953515,170874093,82675054,177888943,24576069,7,41792,128011,128019,192023,192045,64046,192047,6,63308992,264113237,179033962,265433197,305481647,173807729,1638470,2,2752,12823,5,291811415,69724203,508579117,133505262,416210543,90112071,7,162752,64013,576023,128045,320047,64048,192049,2,47759277,16479022,26214472,7,44224,64011,140823,179245,115246,243247,38449,4,125050445,193528238,213614895,200464113,24576073,7,35776,64011,64019,192023,192045,128046,192047,3,188586583,124173934,116912239,8193160,2,11968,64011,7,337767616,279372557,73422224,78110227,490702423,68155242,74321069,12289161,6,13376,128011,80019,48023,48045,16046,4,392187885,260351534,529710319,113715505,8199174,2,11968,64011,4,125516237,130354960,63528878,37650799,3073162,4,3584,8013,8041,16048,1,293891055,131074315,7,265536,448011,576023,640045,192046,1088047,64049,5,273364439,171869805,204806766,117750703,72322097,24576267,7,41792,128011,128019,192023,192045,64046,192047,1,29828593,8192076,2,11968,64019,7,42655168,154524365,530468499,353684695,648032362,23704493,1465693359,8192269,2,11968,64011,6,243501591,382579691,755102061,419661678,1041526575,117225649,12288268,6,13376,128011,80019,48023,48045,16046,5,2033681227,139844055,13267374,533521071,110399601,8270,1,111,1,42208302,8193035,2,11968,64019,6,52216128,712872333,604190633,295390570,635925229,1522317231,8193167,2,11968,64019,5,342764992,165230995,101875029,42955735,38523946,106497040,7,34624,192013,384014,384045,128047,256048,128049,6,250650304,493929357,115615637,1989580457,588336109,810192943,106496273,7,34624,192013,384014,384045,128047,256048,128049,5,197066061,731777005,84167918,522107119,95097137,106498322,7,34624,192013,384014,384045,128047,256048,128049,1,178911117,90112275,7,48448,192013,192016,768045,192046,640047,64049,2,130563629,8095025,122881044,6,4032,128013,128016,192042,384045,384049,1,260695025,204880,4,192,1645,1647,1648,3,36604055,206692462,442436271,122880277,6,4032,128013,128016,192042,384045,384049,1,198879661,327764,7,192,1047,554,555,2093,2095,1073,5,240304576,9378957,354777815,151683565,92408049,19,13510968217645,2049103589422,52999218049902,74847390491503,16503111091245,43056232682542,222979328463919,51668491515245,45199194846705,97598860405425,605798308043629,387608228236142,1104643900742511,353435296177009,134682263419822,635729526651823,791364681100271,501635661237233,72085016271985,0,16,774123569,3935413069,56083063661,21662597998,23975514991,21686649713,17394893745,8781358445,7613945198,1328141803,19233127021,1061399217,5288418030,756046766,4379589553,358030449,0,14,6267577198,5320196975,2284348273,22136550318,1678771247,607544689,33573451223,1682626033,73527057005,64798902894,76693576303,22036146801,10328705711,24749874030,0,15,30117974893,6178718574,19860951919,19147010929,3601466733,4260935022,3168122225,16623838679,42973043309,37590174318,39971555951,706898545,107711214,1987439345,2359376879,0,21,91480109,6129033263,6371820271,13174297453,6609974126,6251168625,23210738606,13365052461,6194582577,29257291119,16018531819,10309204655,48014719723,562555758,7161023343,823327600,14009277297,6445292462,3548007345,6794099697,6120012913,0,17,6370718446,3578958701,15105450862,1250091887,9757418541,17449186775,21669823981,19449591278,15173740017,15408736877,12121049773,8262580910,29095430831,31944264427,3814910897,3476159473,123800689,0,17,5124456493,4266967087,15195071214,1724257101,18458657645,15636226927,11384750961,12177896493,5710895,3118191665,17765262574,4296254955,7414561390,1595882158,11815844721,3224066993,3103255665,0,18,277020718,21328647021,6435996526,33233397101,12106622318,13804316015,8311166321,38572381655,24815388142,6437922287,14734408301,84150606447,11141962414,15414885039,2015562417,11970628331,3527789297,13776636785,0,20,286126123,1896079407,2014511153,5477802859,3669742446,10444506135,25788974123,22045803565,32805704751,2590188593,10797450606,8093623665,727872983,2667235949,12506602155,1289198317,10677105,523074478,2555935663,4173388913,0,18,113053307595,90541540055,3413996397,4847821678,14731936623,32729789357,21173101613,8061666353,1808405745,7165584750,48127317463,21121082862,58629354991,49953335917,4049369713,4211767981,3700198063,368724657,0,18,3666223983,1026307115,10998805549,3405460526,16447456303,6838498353,5825967467,1736893805,5240665454,3086185841,2301909681,6513818349,21597404015,1066453872,2119744430,3297881007,27725994991,3289803889,0,17,668246065,769483597,1649988461,12746396526,1790882673,8346985517,706057263,2583541103,8457024881,7347619287,11788917357,293083758,2433768113,2700126955,1931463598,18937916335,5136182321,0,14,19975349069,13383680877,10593293359,37526816109,11133998446,21998003567,14504932823,8788305393,803343021,4133591726,14746573487,32174086891,17881566062,13231901553,0,19,4305477677,6538539055,7083492173,6998938478,2924184622,11455157613,8009651567,9427826033,18719462871,14544369131,3882932845,16174914158,7642573485,13013719727,2985286321,6678690673,641711025,1893956592,1903500401,0,16,2216751150,10565268335,841389105,18299077997,7450301806,13265667441,5905417687,13789693421,210527726,3937416687,5462648305,16181201518,21696354989,9348577969,13957528433,7666568305,0,18,987759342,7153333069,2999206765,3318170481,19598763053,10016289838,8145499185,8587204055,6123087342,16310168173,11191978609,62921391,15646116587,49768528623,2761186158,1360305007,4744256369,7973559217,0]
private theorem ok_26 : checkLeafNats false 21658 G_54 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,0,184733,117455,4,69396984366918161876000,149368676970166595126364,66096710235548098524442,69286845207631715730439,21,48036,4,4224,8007,8021,8041,288038,6,19392,16007,16012,32021,16041,48046,288003,6,19392,16007,32013,16020,16041,48046,1152108,5,30656,128006,192021,128045,128050,48001,4,4224,8007,8013,8041,3456075,7,4544,512006,384013,192020,512045,576046,512050,1152090,5,30656,128006,192017,128045,128050,192009,6,5184,48006,48007,16013,16016,48045,1152073,5,30656,128006,192013,128045,128050,288006,7,19392,144006,16007,16012,32021,16041,48046,139406,7,97926,56071,7756,20053,28269,23278,14642,144011,7,1152,48006,24007,8013,8016,48045,24046,48018,4,4224,8007,8017,8041,256044,5,5952,64006,64007,64021,64045,48004,5,4224,24006,8007,8021,8041,3264050,7,266304,1248007,64012,160017,1440023,192045,480046,3456110,7,4544,512006,192012,384021,512045,576046,512050,2496033,7,165312,1056007,352013,256016,1056023,288046,192047,256012,5,5952,192006,64007,64021,64045,8448105,7,119232,512013,896016,1344023,1536045,1344047,192050,8448122,7,119232,896012,512017,1344023,1536045,1344047,192050,22,14630240647,1615335820,21576692111,2947129751,914579885,6761292206,1363308999,4091642353,3077456655,3468239657,8347951921,4721079150,1827505104,2632086484,12003226605,12714279920,7217202286,11041133934,13840972654,16386431857,13082082222,20964072369,1,78337984,37,73728064,5,30656,128006,192017,128045,128050,7,1048114060,778746061,42551445,253351703,351839661,44003182,130006705,73729025,5,30656,128006,192013,128045,128050,7,1176028045,1165711953,1110612629,292947415,115669417,461295406,691125297,73729026,5,30656,128006,192021,128045,128050,7,27524294,1076769293,960502737,1264527509,457212333,1056316590,1616503281,18433027,6,19392,16007,32013,16020,16041,48046,2,260255755,205796823,540672260,7,119232,896012,512017,1344023,1536045,1344047,192050,7,907650316,640796813,14655253,255003031,113294633,89096239,87997234,3073029,4,4224,8007,8021,8041,6,37187078,91015499,66538893,156584148,54987031,80220016,3072070,4,4224,8007,8021,8041,7,193479751,593427020,633625549,4092304,671288169,306391277,23942638,3073155,4,4224,8007,8013,8041,2,271794059,56129965,3072067,4,4224,8007,8017,8041,7,275198663,861784076,907555725,34555793,496078505,40092141,75581422,380928263,7,455616,128012,416017,2592023,672046,384047,192048,7,319198790,396870092,128990157,133956816,237329751,125810089,7646128,3074312,4,4224,8007,8017,8041,4,176414598,21913991,91762252,704956691,89088258,7,60864,64012,40021,312023,384045,192049,72050,4,394669903,11470551,32924974,229815345,89088073,7,60864,64012,40021,312023,384045,192049,72050,4,10652943,340257193,121954414,144597489,1638474,2,2752,12823,7,96301894,595335500,392942989,121967184,76868141,88148081,40910770,1638667,2,2752,12823,7,72860999,423248140,602949261,32740437,132727913,11928237,7964849,106498315,5,165056,192017,192041,320048,576049,2,130515053,29542830,540672268,7,119232,512013,896016,1344023,1536045,1344047,192050,6,532664134,213328205,94392848,338997549,121423025,169738418,5324877,5,6336,16017,16041,12848,6449,7,85492422,200109959,129031820,402760525,68461713,382811177,43227246,540673166,7,119232,512013,896016,1344023,1536045,1344047,192050,3,170447917,55088,49896882,73728271,5,30656,128006,192013,128045,128050,5,204331526,206342411,63245076,73393965,193757681,3073160,4,4224,8007,8021,8041,4,22992902,169695495,70183884,459167699,3073040,4,4224,8007,8013,8041,4,343481095,94735820,53073301,24811570,73728076,5,30656,128006,192021,128045,128050,6,380923654,70540684,228053525,40778413,254889009,120173106,73729156,5,30656,128006,192021,128045,128050,4,25150796,218559955,258371825,318556850,126977034,7,128576,288013,192016,864023,224046,128047,64048,3,30308102,64279503,32454766,3074310,4,4224,8007,8013,8041,4,133044300,303934229,291253809,154616690,159744262,7,165312,1056007,352013,256016,1056023,288046,192047,7,558789446,906176395,107893836,90792596,252570605,363672686,236657777,540673033,7,119232,512013,896016,1344023,1536045,1344047,192050,5,9252679,269748939,238152019,94662441,87014513,3079178,4,4224,8007,8013,8041,3,123552326,263802259,138663913,31949835,6,38592,12812,70421,96041,76848,38449,6,188862342,105042443,468116,125265769,128436142,226263345,73730308,5,30656,128006,192017,128045,128050,5,548276678,498058321,209639639,94521710,147449138,73728273,5,30656,128006,192017,128045,128050,5,372102150,1495279883,77969296,152894867,91012398,3079179,5,4224,24006,8007,8021,8041,3,201175494,2667309,18031857,380928082,7,455616,128012,416017,2592023,672046,384047,192048,1,194745623,208896264,7,266304,1248007,64012,160017,1440023,192045,480046,7,219365702,287084679,431804748,727919181,187338449,240283113,14842289,18433043,7,19392,144006,16007,16012,32021,16041,48046,2,76071879,1986414,3072084,5,4224,24006,8007,8021,8041,2,148378438,9139373,0,0,13,24600535469,4744991150,8491479511,6192452073,2708390679,1099801385,2526417897,1270318065,1314481454,4262868439,7967083374,627330161,9629568178,1,328908865,8,2906395053,25857111511,6868223474,154675825,6348639085,5050772338,3453864881,1300884658,2,326087938,156361155,10,6958850542,201868146,829347287,19118234217,3363539821,6237588338,4303522734,5593377713,3657714802,2881391794,3,125379136,699397121,7032067,6,9823347117,5874561454,4217463218,6273235821,163290162,76025010,3,134846656,42908994,248687489,18,11639198099,352149911,8730206702,8731276077,3512283950,15746040814,6900253777,9055630423,9499604082,1344468333,9555224045,5523592686,6772209138,9399491437,6731979633,10801994610,2027690929,2053872818,2,211817792,310563331,15,12401156495,1383334321,11878048233,2842165742,9655952075,4363956969,244265774,1234011250,8676160750,2927781362,9875245673,1982622578,10069769134,16468458417,1490824370,3,83025792,15376834,127085889,16,2262098349,6763045298,7476224882,13197444051,16085050350,9142252529,4069278935,5636642263,5335098862,17803131505,406092654,2150898544,7350995826,4797823921,2445782066,14225030257,2,199170306,268108035,15,40607781293,11764806062,5216788914,1651250034,231355442,3603961070,218269143,3980793325,1113868910,14432348786,12098472813,10009615216,2038176689,2165214258,4413348978,3,9314048,66345794,946177153,19,8388968843,21424701869,11889815982,255582679,336786129,895976215,849892205,6084363122,1635222573,6927021140,2490807383,1413915950,3140236782,2342321005,12206267246,1825414002,596634542,3771362224,1399049266,0,18,29486440877,4755964334,5497627055,8538730928,10946220503,9602278130,4942938921,1246377171,32537007337,5210318065,1553659186,8614065645,3183142385,19097589234,2646846317,15842160,2674125745,929659826,3,342924096,38995522,849894657,12,3921879441,35706888621,7676957102,7225332146,671843825,7684269554,1589647985,16287353709,4417698674,1368755121,2196552754,1289809074,3,212908800,84137666,26716993,6,295817970,5724841457,5002861169,1614187374,1111386992,2747120690,2,123322112,338120706,20,6468059532,14241919379,24871319,8147366317,5706535342,6400700850,345514478,272290508,12945171182,3200455789,28182848723,2846061801,1589200174,3889874416,5914843753,8462715762,1812036526,1210698673,3103767602,143682738,0,9,4149141905,18408137133,1664111730,6662157783,1309715054,10001591149,1407085426,2772212657,1707822258,2,83191552,331519361,20,6295396749,23552496020,35778941353,20900520365,7040410031,12590474029,9375380274,10875257714,10087330861,996652142,27860243757,5191071022,4422972722,2986388077,1137908334,2570701681,1836874610,72412080,3442240498,723618994,3,390029824,73448705,16450947]
private theorem ok_27 : checkLeafNats false 21658 G_63 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,9495,142995,90474,2,75384188152690702861414,75821636111250665948282,19,896036,5,86464,64012,128041,64049,128051,5696038,6,410048,608012,448041,768046,32048,512051,1843203,6,124224,294413,89617,38441,307246,38450,107593,7,2624,25606,12813,25645,15408,10289,5171,32108,7,576,3206,12843,3245,3248,9649,3251,1612801,6,150464,256013,115241,12849,89650,25651,768075,7,3136,204806,64013,12843,204845,89646,102448,6528090,7,122304,1536006,512012,704017,1536045,768048,384049,576009,7,20672,192006,64013,192045,32049,32050,64051,5696006,7,410048,2848006,608012,448041,768046,32048,512051,2176014,7,17984,1536006,448017,256043,448045,64046,640051,1344011,7,20288,512006,96013,512045,192046,64050,96051,3072018,5,283968,64012,448017,192041,192050,576044,6,19904,160006,64012,160045,64049,128051,896004,6,86464,448006,64012,128041,64049,128051,12224050,7,1047616,1216012,3936023,2176045,1280046,1664050,96051,238,1,107,24448033,7,2057664,4288013,8960023,3264045,1920046,2496050,3200051,576012,6,19904,448006,64012,160045,64049,128051,22,2435215406,35328050,14100668806,3753103757,12844384685,10874233262,3532943794,2408755635,12652708846,6491604055,3784608365,3927788142,3149322994,98622320,5678750578,1147390835,2088205233,255785906,1329060787,876108850,2493762611,2813942963,1,29536768,35,417792064,7,122304,1536006,512012,704017,1536045,768048,384049,7,88690880,34039245,373687121,848286935,479027433,451258347,293945069,6882305,7,2624,25606,12813,25645,15408,10289,5171,7,230580800,50031686,184884108,103672657,145754281,457158129,7686642,2049026,7,576,3206,12843,3245,3248,9649,3251,7,712106950,1899547276,1508539725,302786345,121525872,72507889,45675827,364545027,6,410048,608012,448041,768046,32048,512051,2,470641,19376115,117965828,6,124224,294413,89617,38441,307246,38450,5,64326,140644173,44905456,171039601,349316658,45056261,7,12544,72012,24017,136023,216045,32046,40048,7,45259072,1521050634,345404813,472110807,91278893,24284785,20421875,57345030,5,86464,64012,128041,64049,128051,5,161122765,59418797,39781104,59735025,256295730,57344071,5,86464,64012,128041,64049,128051,7,128616832,251982086,354736845,267959057,142802475,49918958,234814707,103220356,6,150464,256013,115241,12849,89650,25651,4,408894573,194747184,113004785,87945714,196608068,5,283968,64012,448017,192041,192050,7,145147136,209159366,53396428,292778665,202587438,99534641,142459827,135168264,7,165696,32012,128017,960023,96045,288046,96048,7,20568512,353549318,690120330,489007913,70412656,322911409,180656307,196610307,5,283968,64012,448017,192041,192050,4,481495110,274451799,50754928,292495603,153600258,7,95168,208012,416023,784045,224048,544049,80051,3,425668678,376571799,28798514,153600073,7,95168,208012,416023,784045,224048,544049,80051,3,396755415,108249262,347623154,1638474,2,2752,12823,7,80349056,325203206,117394124,73950993,82880489,167116657,224518003,1638667,2,2752,12823,7,1399659530,567531597,17501905,70560535,6888109,27100654,27012208,106498315,5,165056,192017,192041,320048,576049,4,37038278,36293261,45659181,95602802,1417216268,7,460736,3072013,4736023,6336045,192046,1920048,2240051,4,794731334,186574605,323560173,103704498,5324877,5,6336,16017,16041,12848,6449,7,19864896,277000394,230684109,19388177,230918807,57886829,91869425,1417217166,7,460736,3072013,4736023,6336045,192046,1920048,2240051,4,41575686,556839469,414607920,489592305,6881551,7,2624,25606,12813,25645,15408,10289,5171,4,207515821,258651376,73778225,251012210,57345155,5,86464,64012,128041,64049,128051,2,2120242,48407859,103220240,6,150464,256013,115241,12849,89650,25651,6,106884678,106616458,113956108,8159767,44824432,49941875,2048076,7,576,3206,12843,3245,3248,9649,3251,6,37739338,378600791,225711149,64035632,445654705,210207795,2049157,7,576,3206,12843,3245,3248,9649,3251,3,37510317,165308209,273922675,103221511,6,150464,256013,115241,12849,89650,25651,4,75794310,120528589,20487728,116747379,1564672263,7,2057664,4288013,8960023,3264045,1920046,2496050,3200051,6,258162250,69131020,283901327,123795543,342117225,76964593,1417217033,7,460736,3072013,4736023,6336045,192046,1920048,2240051,7,216960774,100303308,234152397,269856233,107404526,55187826,310265715,103226378,6,150464,256013,115241,12849,89650,25651,5,45722054,6326797,86925552,74893041,13866098,401409035,6,500416,576012,1152041,1344048,1024049,704051,3,90644848,319880242,19986995,417794309,7,122304,1536006,512012,704017,1536045,768048,384049,6,1178068230,181640332,680255915,75281197,55376622,268381747,417792273,7,122304,1536006,512012,704017,1536045,768048,384049,6,620546758,339952077,277975149,344653488,300066737,822477554,57351179,6,86464,448006,64012,128041,64049,128051,4,10291021,31495277,127989104,104300273,135168082,7,165696,32012,128017,960023,96045,288046,96048,3,146546285,397141808,436872242,782336259,7,1047616,1216012,3936023,2176045,1280046,1664050,96051,7,111879488,221584262,22052493,489493455,200889513,237502638,340640369,1,15402160738733,0,15,1817022861,23846961581,30814048688,17964396978,8559186608,3675980659,3968878039,8806652782,1393351536,4986932082,13259979635,10873072691,5988400243,2806033586,1992842483,1,54488513,8,17409201623,2621433328,11921886061,3991448432,35376176,2695957553,694504626,5949656307,2,171762944,256880449,12,240034925,2835781079,1974605298,12807908205,587078510,1496308657,1034185776,2662734897,3647994930,2550963314,8730197170,648035571,2,119934400,276601281,8,4541555117,1335226798,25416112,694239666,2343852912,5622393905,2675088562,1086500083,2,314972352,123844417,19,38921937321,38241681835,1284543155,2000905072,13830906989,242226286,7742440560,20383729133,40168957424,15459325426,63375112941,14987922158,1300499309,19626011504,41774533489,466152366,1293966384,7428799537,3518016755,1,289370496,19,3646103949,5498233264,21597626802,1234711344,875127602,2900689779,3405509614,497583191,2730919383,8490867565,3010091888,16775904113,237861747,1204837294,396868530,5378595889,4182682802,3478154419,157453555,1,117700160,12,10538840494,14852846003,1205814066,10278069719,181188082,7005313901,10434935664,1692699566,929856435,1324612656,2444901427,10967960755,1,158453504,18,8968778125,12363723181,7703949742,3213275568,8691491504,3643224941,2196046705,4255482739,1919830896,7302728562,108493683,5588503600,8649923633,2015722547,1469381745,1583742066,1095908467,1639582963,0,22,2793779250,3017122189,2948731281,58786431401,36944621997,3979948877,4089697136,9083294579,2943161453,123790449,22163817943,7836932717,5872155250,14318922482,3058277230,8182893426,7221156784,6777285554,2847640499,1966914611,9872067698,1789132019,0,18,8479785357,13829480855,12873515437,6616818094,1865073074,9992471191,3702604465,1670116205,520926064,8458040816,8584541681,4123989491,14107732845,13838941040,10970614641,21256162162,2840116273,1469111539,2,332561856,46201921,12,35066933677,2013516206,1895563696,573571507,9601250775,22711081837,2816469873,1517595697,1860336691,5562404018,1695607987,487955699,1,217848704,6,11274203565,9140012503,4768508781,5043411824,1313459248,75643953,1,291019008,17,3312062861,42389479853,8849699246,5381755312,8628531635,9746191021,3593351986,113485298,17762872173,7545002864,210647982,731388850,1710668848,3504643123,1600863410,1663818931,1539144947,1,61413633,10,18959847853,4785349038,1976201648,1841919474,8953334637,3237919793,272444467,5683395698,5018225842,1768193267,1,101355328,20,800026670,8526782889,10195448235,24012300717,25595351726,7259697965,7392990062,2478294000,6196159597,78169203,6769063383,8004232685,2905466352,5642693485,1820617585,814033838,432217011,124124338,490560691,2639432947,2,224094528,29615553]
private theorem ok_28 : checkLeafNats false 21658 G_65 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,2212,308324,100598,2,75528090757159769392224,148450065272850319856863,19,128036,4,11712,24021,8041,8050,1152038,6,78912,64012,136021,24041,192046,24050,652803,6,46656,89613,6417,115246,19250,19251,1254473,6,22208,192013,384044,179248,76849,25651,998508,6,15936,25612,140821,307244,153648,76849,3072001,5,283968,448013,64016,192041,192050,393803,7,52934,38733,75692,52973,51182,57392,13939,960090,6,17856,64012,64017,288044,96048,96051,768009,5,19392,112013,16016,336044,48050,1152006,7,78912,576006,64012,136021,24041,192046,24050,142,3,70,71,107,98315,6,14541,2769,48236,16942,2546,1587,3072018,5,283968,64012,448017,192041,192050,384044,4,9792,64007,64021,128044,128004,5,11712,64006,24021,8041,8050,528050,7,40704,80012,8017,120023,24045,120047,96050,238,1,107,528033,7,40704,8013,80016,120023,24045,120047,96050,384012,5,9792,192006,64007,64021,128044,23,3481673774,19619890,171860019,1343541677,5340467630,1301037806,9841287959,521130866,6007927731,4315751534,1261425779,2474194391,6517295725,4992871022,5269420786,5769886451,1495239475,2924936050,5319076785,990780403,2485062704,2350181426,8834690163,1,56985792,34,61440064,6,17856,64012,64017,288044,96048,96051,7,142278464,75147147,299262545,1269616215,44481961,51857518,282007983,80282625,6,22208,192013,384044,179248,76849,25651,7,259533056,160492230,129109516,103503313,396501161,239617649,93901298,63898626,6,15936,25612,140821,307244,153648,76849,7,212554688,196919878,124188748,492120149,44800876,6810670,121284850,73729027,6,78912,64012,136021,24041,192046,24050,4,829428627,154927255,184812273,26026482,41780228,6,46656,89613,6417,115246,19250,19251,7,333588237,30036817,386366121,29793069,134853681,126130674,75618675,98304261,7,21696,176012,80017,240023,336045,192047,48048,7,9435072,391246348,564893968,131868695,274541293,1398126,485274099,8193030,4,11712,24021,8041,8050,5,19631366,327254349,28152496,137385202,106593139,8192071,4,11712,24021,8041,8050,7,148581696,66831750,267621387,24966929,304021868,264572334,46840370,196609156,5,283968,448013,64016,192041,192050,3,126071469,52343666,67965299,196608068,5,283968,64012,448017,192041,192050,7,136132544,114440006,72954321,106235669,58049324,247274542,55942642,380928264,7,455616,128012,416017,2592023,672046,384047,192048,7,284456518,182049228,2976717,466653390,514125225,9641643,77817715,196610307,5,283968,64012,448017,192041,192050,5,65693331,398257623,60344430,41785648,108837810,491520258,7,299712,512012,320021,1344023,2496045,576048,1536049,4,174823366,129570839,126445353,56889586,491520073,7,299712,512012,320021,1344023,2496045,576048,1536049,6,27965894,59965836,379238807,52269742,289752562,62030003,1638474,2,2752,12823,7,47449792,407380806,177437447,97783116,195057365,329091817,4531249,1638667,2,2752,12823,7,74394880,6472582,90409292,21975888,244129260,190164654,278689201,401410315,6,641984,384012,768041,896048,1728049,576051,1,14181360,98304268,7,21696,80013,176016,240023,336045,192047,48048,2,149308422,204279149,30720077,6,38208,32012,32017,96041,48048,48051,7,50587264,132397965,253215822,9087959,45031405,60254318,78214257,98305166,7,21696,80013,176016,240023,336045,192047,48048,5,12930573,321607277,82866352,204163185,141374771,80281871,6,22208,192013,384044,179248,76849,25651,3,134243789,70952813,11798643,8193155,4,11712,24021,8041,8050,6,462972230,98950732,85022423,114358638,25006194,58009843,196609040,5,283968,448013,64016,192041,192050,5,31104838,237067530,63209548,206763861,58160689,63897676,6,15936,25612,140821,307244,153648,76849,4,117355349,333590231,7699440,242542769,196610311,5,283968,448013,64016,192041,192050,6,83828364,212091475,98654039,85261737,19715182,59393778,33792263,7,40704,8013,80016,120023,24045,120047,96050,5,105517771,5276183,170266416,206032433,51286130,98305033,7,21696,80013,176016,240023,336045,192047,48048,5,318221254,147828493,194072336,21617901,81125614,196615178,5,283968,448013,64016,192041,192050,5,98792141,21123415,163411437,67790320,35795250,31949835,6,38592,12812,70421,96041,76848,38449,5,152277069,17625837,87268337,29800434,60615923,61442309,6,17856,64012,64017,288044,96048,96051,5,1228760582,446550101,665268587,237802476,233965998,61440273,6,17856,64012,64017,288044,96048,96051,6,839766470,273284173,337040237,188066864,661902386,136862515,8199179,5,11712,64006,24021,8041,8050,2,87622541,53791920,380928082,7,455616,128012,416017,2592023,672046,384047,192048,4,300932055,17647408,120230002,74440819,33792259,7,40704,80012,8017,120023,24045,120047,96050,7,64154880,389644742,443706119,125421968,96465173,26522029,142622382,0,0,15,212181422,4716618163,4768101168,229012531,3648263539,1274246615,8410404336,11006662129,5823200051,980814705,1980361651,1641233456,60025907,1922894961,534711474,0,8,7980951024,7875042157,3077831537,5335391091,2401180595,817929264,3322207283,7554497779,1,265576705,14,10743878061,21242893783,3564086766,3377920622,14261140333,5681019760,3850505073,2852465582,849537970,2707250225,1881320499,4860619954,2208021683,374873331,1,75735105,12,1233924525,6086341042,1300350423,185955824,2773760881,298568622,5142059954,2983304115,3072912435,1779342449,2254679218,403897523,1,199988992,18,3122479501,21367485101,1819407154,2074104627,8982975345,4898530669,22925297133,2391873006,11674641904,5857740275,3546659693,6794414960,6635228017,1721473970,1651710899,929942577,3455102003,2363165874,2,464510272,24306945,19,8148910477,5115466160,10665374130,7630484144,228217650,5480915763,1912038253,1861331699,4950432621,12815633264,19434044273,93952883,2518981550,4216773554,566094771,5312625712,7500713009,236317747,714329331,1,126921409,12,2457485742,5554442672,640164915,484926961,13947710317,17193089904,7927040883,1008204720,1002462131,2005191728,193899571,29551729,1,98875201,17,6128775601,674628019,3153040048,2359448429,2372015472,6998365677,8160019952,5338004333,7640300400,14163991409,2642656115,1626827699,2682276912,8669658161,7925824625,1514802355,662367475,1,7068609,23,734519341,2980868146,1902792755,7683527053,4447400365,18504569523,6975947629,603075438,10245186416,5879247730,505635885,3220997234,583534061,2090083825,3749870189,11553395,3912415981,7601896242,1107233712,2774920114,3338689650,497011827,407022835,1,81150337,19,141996429,7529378217,13896970673,1732321779,6590071447,6850351895,9935057773,1954833751,1699239383,9010497005,10627705713,1395702642,3599391603,894831538,2875399091,4574719024,13135490097,4485278833,1482427571,1,311416512,12,25964384685,4583027120,5067383219,2117368563,22064827245,5328587632,5611187057,1677200243,1575115696,766974898,1828883507,3800149170,1,110422273,12,3421250413,1291350899,3490432471,3167177581,4432145264,6557088627,173059120,5073607731,392010865,932830386,7424138419,2163862771,1,506131904,15,9014636973,2869510574,4908315056,7055884723,447349616,399127411,1164899379,2288424434,6391823213,7501732720,1089649521,8115334003,4989189042,3151117360,23325747,1,102256321,7,508531507,2512688627,8660671090,5030779757,219610033,5267381426,311643379,2,99244864,46421057,20,22919631245,3627942289,26418770347,12217983404,5005816241,3482546995,4493820781,1455657838,403510387,721081837,166918963,3135818605,316156784,1539885939,368630705,2706828210,726875184,1365408883,1030077618,714468595,2,148419776,53748225]
private theorem ok_29 : checkLeafNats false 21658 G_66 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,0,208427,69873,10,51313718799258454910129,105811411436927978966323,1789820798924541582497,50363301577847908385920,72056364294615817307496,75690749547301187513450,52411872538967924209043,75650884871777790510143,75592409656556127306801,75584448805471508284508,19,48036,4,4224,8007,8021,8041,288038,6,19392,16007,16012,32021,16041,48046,288003,6,19392,16007,32013,16020,16041,48046,2688073,6,30528,384002,320013,128020,768044,384048,2688108,6,30528,384002,128012,320021,768044,384048,48001,4,4224,8007,8013,8041,262347,7,774,16845,26644,59564,813,30192,50545,896090,5,8256,128002,192017,256044,128048,384009,4,9792,64007,64013,128044,288006,7,19392,144006,16007,16012,32021,16041,48046,33038,7,16518,1991,1868,3669,14572,5422,241,33035,6,1991,3661,1876,14572,5422,241,48018,4,4224,8007,8017,8041,384044,4,9792,64007,64021,128044,48004,5,4224,24006,8007,8021,8041,3264050,7,266304,1248007,64012,160017,1440023,192045,480046,22766,6,778,2060,1493,5036,2544,4465,1088033,7,72128,416007,160013,128016,480023,64045,160046,384012,5,9792,192006,64007,64021,128044,18,5772222641,13384532367,7328174484,2737037719,5036827053,28394869169,5514179015,2610049483,518234576,1661108695,1322598889,17793343985,1357779949,16991089713,20149175409,5217621361,22352075377,4520262510,4,28106688,20302977,13732482,52949827,35,57344064,5,8256,128002,192017,256044,128048,7,104474688,920241226,104719053,40976017,436617687,8373609,83076209,172033025,6,30528,384002,320013,128020,768044,384048,7,102104512,414826370,202966278,932133259,1870116879,623075477,66478185,172033026,6,30528,384002,128012,320021,768044,384048,7,152163456,298471298,704571846,665921223,196101260,180493008,591167913,18433027,6,19392,16007,16012,32021,16041,48046,5,271291974,63008327,46408204,366695507,34706455,18433028,6,19392,16007,32013,16020,16041,48046,3,69841798,10372043,48266711,45056261,7,12544,72012,24017,136023,216045,32046,40048,7,185037378,1570375178,325024013,201999440,216667473,53814551,57132333,3073030,4,4224,8007,8021,8041,4,146702598,436036875,28720020,15019245,3072071,4,4224,8007,8021,8041,7,117518016,332023947,10509005,28747408,482524713,216487085,42002097,3073156,4,4224,8007,8013,8041,5,448043275,48187348,70555799,150149741,19008113,3072068,4,4224,8007,8017,8041,7,125268800,102460870,295844935,17378573,53304080,443477161,67280174,135168264,7,165696,32012,128017,960023,96045,288046,96048,7,182825346,271058630,174299399,226902796,40200656,40501077,558499369,3074307,4,4224,8007,8017,8041,5,373356678,141341127,50616717,26798864,244773233,14745858,7,6336,76802,22412,3217,48023,67245,9648,4,31424583,297173583,308160215,90674281,14745673,7,6336,76802,22412,3217,48023,67245,9648,3,315092167,215448271,389341481,1638474,2,2752,12823,7,31448064,440570310,209684876,169080720,258064343,138828205,51027761,1638667,2,2752,12823,7,474149830,165679303,316474508,411421264,357020436,95334892,39594542,135168268,7,27648,136013,280016,408023,648045,96046,120048,1,12433133,18432077,6,22464,32006,48017,32023,48041,32048,7,30582400,30204098,181233990,758167435,89470092,80215056,41393047,135169166,7,27648,136013,280016,408023,648045,96046,120048,3,498119703,366038125,68006192,172032271,6,30528,384002,320013,128020,768044,384048,5,648714374,334796941,176613143,335906669,45577136,3073155,4,4224,8007,8021,8041,4,48432007,62675148,3951823,120164567,3073040,4,4224,8007,8013,8041,4,9600202,156746636,102018325,12730903,172032076,6,30528,384002,128012,320021,768044,384048,5,255804053,713012332,16833453,118164720,30838513,172033157,6,30528,384002,128012,320021,768044,384048,3,119918037,435423703,9668525,135169034,7,135744,320013,224016,960023,96045,288046,96048,5,172529990,270180039,79557387,279722195,182836201,3074311,4,4224,8007,8013,8041,7,8730752,350252358,501734794,20318357,17609239,187171881,185796081,69632263,7,72128,416007,160013,128016,480023,64045,160046,6,182180482,354809095,182952651,9908301,54610896,44016173,135169033,7,27648,136013,280016,408023,648045,96046,120048,5,660539974,226682317,516580110,218493997,55284208,3079178,4,4224,8007,8013,8041,2,127700751,59437545,43009035,6,48192,96002,32012,80021,144041,96048,5,362746507,27721748,231619287,45095017,14414385,57346309,5,8256,128002,192017,256044,128048,6,1341344774,33884300,361959887,108691345,1357937559,683178481,57344273,5,8256,128002,192017,256044,128048,5,567801478,1158570439,1101314699,137209680,220053425,3079179,5,4224,24006,8007,8021,8041,3,33093574,136360173,83899953,135168082,7,165696,32012,128017,960023,96045,288046,96048,5,7363526,103869588,404125527,156445805,172723313,208896259,7,266304,1248007,64012,160017,1440023,192045,480046,7,43612288,65886338,1219690891,398579404,57970901,112654167,6817005,0,0,12,4689617325,50586227147,1959400369,8345281773,10224227671,28493169,3770047085,6380866353,4259773297,198450224,2740640817,2492324977,3,788987265,45289860,333852354,6,10331234733,40800777687,19791525357,2831570416,13266662897,6307363697,3,125588101,164228484,377472518,8,6055870961,3688883671,35595437549,15398233584,2109123437,10946644849,179715120,3225222257,6,241884743,117753921,157934468,43411458,23804163,466656390,4,11008872855,30531944877,23890665905,3623859696,3,244093829,599251393,200319235,18,55013425548,7091888529,72973078935,24975847853,28183634353,287187441,72975299223,84300866221,21999571761,3449934832,55559280,2546476397,46336624087,52184417773,6413346288,31141451249,306645805,5330762608,2,80291077,998091138,15,7715004589,5175460236,22949441935,11695567255,9478029741,14193779121,15945044427,31289156073,8851296750,726045681,12545885425,5200500077,767276525,9106064881,8478997105,4,79558277,104956232,268769092,18337990,11,10385928595,19068051863,811078487,19893954029,1669719536,232728049,5704235629,5510523760,15245962097,3584412721,4629101681,2,1424957186,458671110,16,6448922801,48514150795,866316692,137925015,2782421425,297284401,1592054637,246105137,947975281,5191357741,11487114733,4227548656,7352035949,9222036273,670071664,4186516529,3,117846533,271805511,124061570,19,7362494637,6932439440,1604518317,5279351217,28582146511,1087238609,6737060561,6425297649,278631191,8163730289,36087284695,21550687213,54563885,40828654807,14236788077,2364749271,12411374189,1571142704,363035761,3,278993025,10715458,96599558,17,4293329069,4246151345,68829999499,4361183636,14991540631,27110867373,37971493297,2196980173,3135873517,3827315185,29035893485,20382631153,1478030807,5548324333,2168448496,11230131697,25054927469,5,89126665,167139080,108181249,288429636,259271491,7,42779525527,19742384557,34783584689,9108730353,1103406573,772138480,12359865841,5,80812360,174513025,342246722,215957955,685148934,4,165070295,2469385709,4014840689,2488990833,5,314088773,71553601,449241666,5693571,92130694,15,34383147437,5981438384,9779548593,21102641611,14052647379,17492685297,4417786575,25867551473,8547242831,7485776881,797963373,1716151601,19823416813,3806062065,7100205933,3,13416199,326588097,77703812,9,32045740461,4250939824,10208727473,786003313,3843585495,3775116781,5422659057,8171129649,82623344,4,135984201,4340679,111091905,128217412,20,73119215789,6415294641,2576417165,1329299856,55510450601,17870913965,2747830768,12442288625,14564434673,9273860909,2916483888,2590274417,5671666583,16252597357,5422339415,1066452336,7217620464,5621500525,6281993070,5607377776,2,185022663,71563971]
private theorem ok_30 : checkLeafNats false 21658 G_62 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,22208,310919,164417,7,75585997866611033293937,124110577789895604418065,75622187830744103460149,48004697522099426630684,106875009229625409717655,75580487153346840413202,55358382396340518509665,19,1104036,6,100608,16016,184021,144041,24046,72048,883238,6,60864,44812,102421,38441,153646,19248,883203,6,60864,102413,44820,38441,153646,19248,384073,3,3904,128009,64013,384108,3,3904,128009,64021,1104001,6,100608,184013,16016,144041,24046,72048,203,2,70,111,384090,3,3904,128009,64017,4416009,6,119232,736013,64016,1632044,96046,288048,883206,7,60864,441606,44812,102421,38441,153646,19248,220814,7,192,110406,11212,25621,100844,38446,4848,220811,6,192,25613,11220,100844,38446,4848,368018,5,34368,56017,48041,8046,24048,4416044,6,119232,64016,736021,1632044,96046,288048,1104004,7,100608,552006,16016,184021,144041,24046,72048,1408050,7,129216,48012,16017,560023,144045,256046,208048,238,1,107,1488033,7,110208,176013,200016,528023,192046,216047,264048,4416012,7,119232,2208006,64016,736021,1632044,96046,288048,24,4119183406,4974023049,17100734860,8274477453,7401193873,41824403881,37266583981,10024579502,635863854,115974993,189576279,1548661871,170374445,873182510,18093127127,18411718125,8237393390,11148905067,3704978160,727030637,2306825070,2022079344,2363693999,2397629424,0,36,24576064,3,3904,128009,64017,7,105038912,13744265,139213452,32700693,166132908,51859758,163986415,24577025,3,3904,128009,64013,7,751328002,690275270,3694222283,1310683276,135660820,164606057,59239024,24577026,3,3904,128009,64021,7,232652032,199594114,717820230,103056588,194265621,244622697,211725680,56525827,6,60864,44812,102421,38441,153646,19248,5,83910854,142314956,165775957,100795223,7714350,56525828,6,60864,102413,44820,38441,153646,19248,6,9229515,229077773,29982736,53137879,222461097,174249967,36864261,7,6208,32009,64012,32017,96023,96045,96047,7,56752768,218284866,606735689,191388108,24253013,114237527,71610217,70657030,6,100608,16016,184021,144041,24046,72048,6,78204683,239803853,143517908,25666199,3558637,2350128,70656071,6,100608,16016,184021,144041,24046,72048,7,114471680,142394310,193331277,123511825,297703529,38481710,9173488,70657156,6,100608,184013,16016,144041,24046,72048,5,35815627,37288663,189554857,51065198,307089328,23552068,5,34368,56017,48041,8046,24048,7,138575488,270537030,46038733,92908500,307662377,73518702,46553456,24576264,6,28224,16017,16020,192023,48043,48046,7,12718976,69524802,167744262,48005897,138611404,105664848,348907625,23554307,5,34368,56017,48041,8046,24048,6,114999302,241400976,66820947,74106453,291570030,154845680,983298,6,448,3842,1289,1292,3863,3885,3,253750615,100773422,103818992,983113,6,448,3842,1289,1292,3863,3885,5,411866502,547194583,306555689,185587182,208218480,1638474,2,2752,12823,7,62836608,81288514,232520838,34825229,142530261,38637677,28013616,1638667,2,2752,12823,7,43014400,690930434,345612422,40610380,91097620,122408873,75704427,1640715,3,2752,12806,12823,2,199933805,146498094,36864268,7,6208,32009,32013,64016,96023,96045,96047,3,655869766,2598349,130818415,12288077,4,11072,64009,32017,96041,7,29971840,262282626,124587206,70926221,32531796,256071145,3211248,36865166,7,6208,32009,32013,64016,96023,96045,96047,2,238392791,413380781,24576271,3,3904,128009,64013,5,471173574,114159437,385072151,185020077,254175279,70657155,6,100608,16016,184021,144041,24046,72048,4,388795539,175042665,59639918,172742128,70657040,6,100608,184013,16016,144041,24046,72048,4,169052300,120090709,62049751,265646443,24576076,3,3904,128009,64021,4,236508373,17564631,28273579,156856493,24577157,3,3904,128009,64021,2,100144533,244742103,24577034,6,24768,32013,32016,96023,96041,96047,3,40118150,52809390,23151664,70658311,6,100608,184013,16016,144041,24046,72048,7,25451840,369504134,51766608,113699285,129425259,126321388,206760366,95232263,7,110208,176013,200016,528023,192046,216047,264048,4,90208582,95288909,357870167,185731184,36865033,7,6208,32009,32013,64016,96023,96045,96047,5,668843910,623672398,185530455,82181101,324496111,70663178,6,100608,184013,16016,144041,24046,72048,3,26109139,66638805,103507625,12289035,4,11072,64009,32021,96041,5,18157579,25403664,231813673,76734318,43627184,24578309,3,3904,128009,64017,6,917592902,253828812,463253713,1168542743,49160683,582918062,24576273,3,3904,128009,64017,4,671862918,424502605,367545936,322619696,70663179,7,100608,552006,16016,184021,144041,24046,72048,2,27651543,677929,24576082,6,28224,16017,16020,192023,48043,48046,6,45316422,40272212,366739351,105269421,147303022,49226416,90112259,7,129216,48012,16017,560023,144045,256046,208048,7,55878016,546539654,115039564,216199380,297704919,33047465,23761968,0,0,13,3938267537,1875980695,19852399021,8764531118,2442163054,4851013079,392959465,1616942576,10066319984,2414709614,478456750,3097836464,4335221808,2,23871552,368673793,4,521822638,31793575383,1677043182,2588072813,4,100352896,238563458,13641475,616605764,6,946652014,8965068269,3202697965,4616670061,9768991664,130911280,6,75005056,4093378,133863109,12024518,274641025,323899075,6,35991703981,4002419118,9763063277,615517037,334592944,1093270576,7,101420352,77210882,24498949,259012870,48885121,151650563,4129092,20,15175631241,6605095308,20309389713,58709201303,17576403369,48801018287,2341749549,7711716142,6207173713,2936894551,18599851115,7336526957,67496867287,22847956459,62569629165,31124432366,21389834989,1452813040,2458647341,1975831470,1,766489284,10,10313765265,17920000430,2263495726,98169904,4538594542,14581205614,2094066288,1542880174,8674413488,508095536,4,133893184,179596097,45283459,122556932,9,5568111022,2178614638,8213730775,29479471728,16708328173,10843044717,1683934126,1478740912,11474103344,1,1894595,12,518607022,41042088365,4459614638,14729691567,865420141,1503179630,17720792557,7530055150,5830728301,9175534447,14022609840,4456995888,6,19160258,15882565,57590982,276780545,250174979,204912900,21,9139175820,14583116181,34126098860,26810409389,15399784878,14781166359,646103889,8111514542,8432596013,9072014420,4668220528,15611344237,3440768366,20113155563,4177688045,13009536496,853490413,26070625007,5195864877,6127750064,6273825840,0,12,8270799255,47666729389,15792923054,678945518,661644334,4615554288,2299176277,12189201901,10301868654,4776229741,11543698352,3786222640,5,40185221,78403398,195122369,18698371,167928772,12,9185415575,9875067307,26116452781,17317179822,3769607661,11838948847,2703481454,1152223981,6458403693,1732565934,11989773232,1690426416,4,104085760,105216070,194051139,196103236,5,5783392685,4192429549,1874209710,2721565616,2185796656,5,15578240,49047170,115163078,33258625,163771908,13,25325355437,24380133806,4061782448,4103467758,7632291056,1519908333,3999376879,11542665838,433175152,7218776941,1345067950,12004453296,1194003504,2,72653186,21462469,13,45856485805,10612715950,3278283502,2196509742,13044081904,3257570775,2695611885,7412049390,9291336302,3444107888,14293523309,8192560048,1617566768,4,67715392,6577666,72446081,32490819,20,2831368237,40789684621,13249528209,39900561815,24006529451,37318255021,14325330350,4182340461,1112126318,461525871,1115493677,885859694,8514541015,37948769773,28146157039,4785891950,19525577327,4455578352,24527805229,9922649008,2,119863680,19698374]
private theorem ok_31 : checkLeafNats false 21658 G_60 L_31 = true := by decide +kernel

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
  have hG0 : G_35.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-720, 1000, 3000, 1000, 0, 0, 1000⟩ G_35 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨970, -1000, -1000, -1000, -1000, -1000, -1000⟩ G_37 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_16 ok_16)
      (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, 0, -1000, 0⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_17 ok_17)
        (fun _ hG0 hG => split_step ⟨-235, 0, 0, 0, 0, 1000, 0⟩ G_42 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-810, 2000, -1000, 1000, -2000, 1000, -1000⟩ G_43 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨210, 1000, 1000, -2000, 0, 0, 1000⟩ G_45 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_18 ok_18)
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_48 hG0 hG L_19 ok_19))
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_46 hG0 hG L_20 ok_20))
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_44 hG0 hG L_21 ok_21))))
    (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, 0, -1000, 0⟩ G_38 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨960, -1000, -1000, -1000, -1000, -1000, -1000⟩ G_49 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_51 hG0 hG L_22 ok_22)
        (fun _ hG0 hG => split_step ⟨965, -1000, 0, -1000, -1000, -1000, -3000⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-2350, 3000, 1000, 3000, 3000, 1000, 3000⟩ G_53 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨-425, 1000, 0, 1000, 1000, -1000, -2000⟩ G_55 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_57 hG0 hG L_23 ok_23)
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_58 hG0 hG L_24 ok_24))
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_56 hG0 hG L_25 ok_25))
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_54 hG0 hG L_26 ok_26)))
      (fun _ hG0 hG => split_step ⟨-2195, 2000, 2000, 2000, 2000, 3000, 2000⟩ G_50 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨220, 0, 1000, 0, 0, -1000, 0⟩ G_59 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨-2430, 3000, 3000, 2000, 1000, 3000, 2000⟩ G_61 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_63 hG0 hG L_27 ok_27)
            (fun _ hG0 hG => split_step ⟨1015, -1000, 0, -3000, -1000, 1000, -3000⟩ G_64 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_28 ok_28)
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_66 hG0 hG L_29 ok_29)))
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_62 hG0 hG L_30 ok_30))
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_60 hG0 hG L_31 ok_31)))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
