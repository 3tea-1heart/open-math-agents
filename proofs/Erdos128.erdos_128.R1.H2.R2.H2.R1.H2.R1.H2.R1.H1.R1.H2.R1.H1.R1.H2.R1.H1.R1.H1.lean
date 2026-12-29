import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_Proof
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
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨500, -1000, -1000, 0, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩, ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩]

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
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1))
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (19 leaves) and Proof of `OMA.solution` -/

private def G_26 : List V7 := initFacets
private def G_27 : List V7 := G_26 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_28 : List V7 := G_26 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_29 : List V7 := G_27 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_30 : List V7 := G_27 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_31 : List V7 := G_29 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_33 : List V7 := G_32 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_34 : List V7 := G_32 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_35 : List V7 := G_34 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_36 : List V7 := G_34 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_37 : List V7 := G_36 ++ [⟨2095, -2000, -1000, -2000, -3000, -3000, -2000⟩]
private def G_38 : List V7 := G_36 ++ [negV7 ⟨2095, -2000, -1000, -2000, -3000, -3000, -2000⟩]
private def G_39 : List V7 := G_38 ++ [⟨500, -1000, 0, 0, 0, -1000, -1000⟩]
private def G_40 : List V7 := G_38 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, -1000⟩]
private def G_41 : List V7 := G_40 ++ [⟨1130, -1000, 1000, -1000, -3000, -2000, 0⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨1130, -1000, 1000, -1000, -3000, -2000, 0⟩]
private def G_43 : List V7 := G_42 ++ [⟨-2270, 3000, 3000, 2000, 1000, 2000, 3000⟩]
private def G_44 : List V7 := G_42 ++ [negV7 ⟨-2270, 3000, 3000, 2000, 1000, 2000, 3000⟩]
private def G_45 : List V7 := G_30 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_46 : List V7 := G_30 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_47 : List V7 := G_46 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_48 : List V7 := G_46 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_49 : List V7 := G_48 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_50 : List V7 := G_48 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_51 : List V7 := G_50 ++ [⟨1445, -1000, 1000, -2000, -3000, -3000, 0⟩]
private def G_52 : List V7 := G_50 ++ [negV7 ⟨1445, -1000, 1000, -2000, -3000, -3000, 0⟩]
private def G_53 : List V7 := G_52 ++ [⟨1240, -1000, 1000, -1000, -2000, -3000, -1000⟩]
private def G_54 : List V7 := G_52 ++ [negV7 ⟨1240, -1000, 1000, -1000, -2000, -3000, -1000⟩]
private def G_55 : List V7 := G_28 ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_56 : List V7 := G_28 ++ [negV7 ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_57 : List V7 := G_56 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_58 : List V7 := G_56 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_59 : List V7 := G_57 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_60 : List V7 := G_57 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_61 : List V7 := G_58 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_62 : List V7 := G_58 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]

private def L_11 : List Nat := [1000000,0,0,0,0,19,768001,5,68288,128008,64016,192027,192033,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,5,10688,256009,64016,192027,192033,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,89,91,95,128009,5,6976,32007,32022,32024,64033,64010,3,6976,32022,32032,512012,7,41664,64007,64021,64022,64025,192031,192033,64050,3,2496,32008,32032,64033,7,448,24007,8016,24023,8024,24027,8033,131,1,91,142,1,95,384100,5,3904,128009,64021,192025,192027,233,2,88,97,384026,4,3904,192007,128009,64017,242,3,89,91,96,768020,7,20416,192007,64008,64017,384022,576025,192033,21,7351476681,1363481051,17418994143,7821427296,5027885857,8396203030,2257658904,576726112,6427690200,6689744225,39309862297,35722679707,19698304415,13520025113,6801106459,6588626465,9320191585,12571309787,24423487200,12458170336,13718394849,0,42,24577152,3,3904,128009,64021,5,1138472659,532517909,375544735,925459872,1206687841,24576065,3,3904,128009,64021,7,218068167,173638288,222391057,635718230,1090225497,134430687,392163617,49154305,5,10688,256009,64016,192027,192033,4,258241688,262263001,180371035,1208949217,24576066,3,3904,128009,64017,7,98910407,95084936,965390096,1323515985,349786390,482538267,114767009,49153154,5,10688,256009,64016,192027,192033,7,1172474695,794920457,78472337,573748056,1392516889,1424298715,726269665,24577155,3,32704,64008,64021,7,362041224,20839504,37630419,69672725,640760406,264644441,423292443,49153156,5,68288,128008,64016,192027,192033,1,512557089,49154309,5,68288,128008,64016,192027,192033,1,129882011,24576069,3,32704,64008,64021,7,208184327,154945800,777172304,575363665,634598103,275508827,329433313,24576068,3,32704,64008,64017,7,98857024,630588296,93797200,66493845,289690199,202840344,277522529,24578307,3,32704,64008,64017,3,91791567,602073427,532344095,8199174,5,6976,32007,32022,32024,64033,7,65474368,190073095,188326920,13271248,85535062,58248920,49347227,8327,1,89,7,44938496,464222216,161554828,110150928,482789782,588150361,466830433,8264,1,89,1,340096608,24578311,5,3904,128009,64017,192025,192027,2,87008984,127954145,4096261,7,448,24007,8016,24023,8024,24027,8033,1,34776545,8323,2,71,89,2,220443680,408732833,8265,3,89,91,96,1,287600352,8455,3,89,91,96,7,617692872,466562384,263789649,588795929,669500635,654916255,308756833,4096259,3,2496,32008,32032,5,28868241,435077977,599714587,531739232,802264289,49152266,5,10688,256009,64016,192027,192033,4,67967497,101216401,45899161,246270363,24576267,3,3904,128009,64017,4,9918983,27444616,307602139,636118497,8716,1,89,7,530322376,730027088,504206033,175246423,280028891,76323808,884155297,1638477,2,2752,12823,4,366285769,77448657,245320025,153504411,49159181,5,68288,128008,64016,192027,192033,7,96281984,128037001,400035788,18795025,76566424,354777817,42291808,9229,4,88,89,91,97,6,335287112,22130768,266927638,193723416,64263963,160821409,10253,3,89,91,97,7,393254472,188796240,18615569,368679702,137434265,163476187,51155937,4096132,3,2496,32008,32033,4,87650647,87086744,645815387,189461409,8448,1,96,7,660114569,228428236,741108432,927192273,125322776,892156057,267308635,4096268,6,5184,8007,8021,8023,24032,24033,3,487703311,554688155,335319969,32775180,7,41664,64007,64021,64022,64025,192031,192033,3,295711951,310341083,221491425,24577036,3,3904,128009,64021,7,1695628,2064524175,2747967504,2099641937,113331096,153088473,121821857,12812,2,71,89,4,212674888,334363535,22283033,33377307,9220,1,91,5,21773328,80123475,46233750,158440665,561823195,9222,2,88,97,7,17644032,48726025,31666769,68369624,50668121,367909275,381369697,15367,3,89,91,95,6,98332751,104694870,529602265,91749147,134668895,103180193,24577159,5,3904,128009,64021,192025,192027,4,42374479,236798035,141175446,84556513,8193166,5,6976,32007,32022,32024,64033,4,63443091,35914773,41043999,82877600,9231,3,89,91,95,7,141905544,307841743,3416593,371001879,75829145,638414299,406310177,8464,4,88,89,91,97,2,15459163,17746145,8192273,5,6976,32007,32022,32024,64033,2,85954841,122530976,8338,2,88,97,4,3252947,31540511,235467488,113544737,4,95990732908065,1422736414305,309457420293857,375717750216801,0,9,1179361825,14413423579,7983740256,6168536545,11349693985,34071996123,7383262945,7240136736,24247457825,0,9,397734817,19724473440,7228753302,17847854616,2047465439,1589188576,24310753249,111675424,26411288609,0,18,2212429856,5384188448,26329387593,18017702488,24237851233,76778746523,3664749600,2043786321,15671567457,3666670944,5040616928,3733075480,26675541537,22646261337,15175333467,30168921696,42327565921,9436923871,0,15,13402620489,207344223,14952579681,1353315361,8695649621,5398177120,17338783073,13755925915,134133272,3546945056,7347472351,49079035872,5606156257,21546506272,22077130785,0,16,2444636705,22745539145,33752597472,522429536,10548909153,1428645080,6457193816,10922145174,283604449,14171133464,6996919839,26643957281,7842420321,13797918432,5460555743,16316778464,0,18,2282357208,16789586401,43919843848,31901946387,8476378145,48802485464,44810446043,78481368289,7230563734,20281734552,31905080736,8154060257,11905844760,20087539227,5122229793,79525762785,9152137183,2892904416,0,9,14741185121,5781345313,306943329,646227352,8387773857,1067402975,19765303009,5634988000,995813408,0,17,4301066825,1235534431,3359589409,11908752595,2749412568,852596053,2267239768,5594846561,37406950811,22812775840,6440863256,10597594713,1712645728,40730052320,7623477215,7418841057,40461371425,0,14,5122789857,783798857,19042386912,8186950689,18156340448,5035414872,15293441377,66901398,3076318624,8273421913,5889660635,15327311840,25482749921,15314200609,0,15,481685537,12816486867,26256052705,10208330259,23799337761,8244458464,305165408,571950177,7132542168,27271685339,17804154262,14936876641,20967057120,22715631329,12545386464,0,13,10752992033,2394244177,6572913755,458499296,16425424288,597014040,9201542745,6223943259,23748937435,3220346592,7079974879,28528179169,18321975329,0,12,305811489,1959571936,4997104673,1476240792,3917575584,4169582112,19442816545,25214228187,12052526816,555550687,20203079649,5618038816,0,18,1073369558,13874242017,15652397601,19555652385,12434338779,16650970080,29330912467,5966689496,14205515105,13495801238,8406943128,4535739803,1759741344,1205171736,21739808353,4611327712,32566519777,724477984,0,20,437862427,38044422683,3284099657,14549488224,887358235,4892820384,36358030287,15483990,17544438873,21933601883,8884593761,5277103643,20640470560,4587116121,3288573531,32659543775,8382769119,42605369312,42137737185,41063331873,0,20,1394978849,11135263305,2526450271,25947382368,18202088225,17793516495,12175070171,3151213664,255743073,21137769688,11410138520,12130977179,543884824,14262064729,18060429024,8506808033,10026706911,7908890592,18935318497,1755658273,0]
private theorem ok_11 : checkLeafNats false 21658 G_31 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,0,3,31386486109666136075386,83785737787720591262897,44382901855174675518532,23,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,93,95,97,896044,7,41664,64021,64022,192030,128031,64033,256034,384009,6,15936,32013,32020,96022,96030,96034,64010,3,6976,32022,32032,30732,6,1856,2569,2576,7709,15391,7714,64050,3,2496,32008,32032,64033,3,2496,32008,32030,131,1,91,142,1,95,233,1,94,768020,7,20416,64008,64017,384022,384025,192029,192034,166,1,97,242,3,89,91,96,25712,2,2752,12823,244,1,89,209,1,93,225,3,93,94,97,21,222138910,2106155606,983245410,2552705758,866386774,17748706210,192885723,17553101791,6437798934,6490481886,9745159575,8927733145,20510418331,3790235230,2630002274,3340031714,4122888159,13398595554,3540043809,3131783265,3010263138,1,16799680,53,24577152,3,3904,128009,64021,6,281370633,144949514,47662997,671978457,40948959,261518946,24578304,3,3904,128009,64017,5,309298001,280753561,696711579,289148125,314448543,24576065,3,3904,128009,64021,5,40006857,104284821,419726617,242257951,458541858,24578305,3,3904,128009,64013,3,399857931,400530703,688534749,24576066,3,3904,128009,64017,7,6116800,512700490,641132815,129206933,50862551,16445851,92587234,24577154,3,3904,128009,64013,3,496257565,623702494,253376226,24577155,3,32704,64008,64021,3,9510208,336897928,137203163,24577156,3,32704,64008,64013,4,26422408,676170827,358470167,4015008,24578309,3,32704,64008,64013,4,147829515,14549840,124050013,169074270,24576069,3,32704,64008,64021,7,84240128,532833035,97918605,169564945,286840153,55731035,99206430,24576068,3,32704,64008,64017,7,75711872,7272200,211532877,107742865,5071254,131595229,255224865,24578307,3,32704,64008,64017,5,229465544,37753043,204956950,274414745,59872738,98304070,7,93248,256009,64020,384023,192030,192032,384034,2,46723215,54554786,24583174,6,15936,32013,32020,96022,96030,96034,3,234212243,76436001,366174946,24576071,5,3904,128009,64017,192025,192027,2,16867485,59739102,8328,1,89,7,151101632,34432201,49793933,109050901,82864477,76945759,22023138,8265,1,89,2,52967625,63708825,24578312,5,3904,128009,64017,192025,192027,1,40821273,4096261,3,2496,32008,32030,6,58324554,49218383,131547733,116964503,175336155,40942434,8192131,4,2496,32008,32025,32034,4,61194703,30482391,13959193,147856285,8266,3,89,91,96,1,12032477,8456,3,89,91,96,7,129159424,335762890,329589006,53998868,300959830,144380761,90376219,4096259,3,2496,32008,32032,6,112704527,47661009,161637209,312393755,85666208,73394017,24576267,3,3904,128009,64013,4,239913359,137175507,57023833,23651873,24576268,3,3904,128009,64017,6,991683595,45955408,29904275,129852310,195777497,243222875,8717,1,89,6,51364809,10621521,12395481,79347741,210085791,133423714,1638478,2,2752,12823,6,17265804,366535375,162929747,173808985,11789983,90287649,24583182,3,32704,64008,64013,7,70029888,723206154,160685006,21390101,535615257,578353755,121556447,9230,3,93,94,97,5,95157461,40466590,52255647,188510624,232859810,8327,1,93,2,356335631,169537506,10254,1,93,6,194915913,3609101,24345358,37109149,43182686,258987810,24576132,6,2496,96008,32013,32020,96029,96034,2,20527055,212208859,8448,1,96,7,126716096,841794313,586900300,173374928,99643479,410289497,159056546,98304269,7,93248,256009,64020,384023,192030,192032,384034,4,27217288,304316811,606365775,56178338,24577037,3,3904,128009,64021,7,386921088,911839560,20427213,280557076,194387607,103668000,41956001,8196621,4,2496,32008,32025,32034,4,765214795,674045903,43324180,468389981,9220,1,91,7,248387016,29057677,47328593,180898903,3512985,101157661,101877986,9222,1,94,7,1972352,342994441,270878093,11401873,106318171,55724511,21218,15368,3,93,95,97,3,80032213,133359961,22084386,49153160,6,10688,256009,64016,384025,192027,192033,2,5103253,81878687,9231,3,93,95,97,6,47637643,116309839,64911318,33958233,17370333,75655778,8336,1,94,5,116331531,18823444,130487574,8057499,74204894,24577041,3,3904,128009,64013,7,195759296,303686923,622287439,145317782,361737113,480790875,282799266,9219,1,97,7,8618944,140046088,84178187,71613135,63643547,5791582,233730143,8721,1,93,3,8705164,29528991,5431393,24576271,3,32704,64008,64017,7,40139594,78489038,11187029,78244502,73241246,199821983,40239330,24576274,6,15936,32013,32020,96022,96030,96034,6,109877642,228364,20766421,20278041,220338207,162780514,8449,1,94,7,14275968,523542281,216490829,44259156,67833494,79558750,163500642,8275,1,95,3,107908681,171606094,7321890,15360,1,95,3,198594889,284426766,319148322,24576148,6,15936,32013,32020,96022,96030,96034,3,101717769,60801373,202860386,8725,1,97,1,118343138,9238,1,95,1,71325218,0,0,10,11107729993,899404384,4282615125,5084616030,2388079970,12896491097,96396894,14379013728,9133156255,3117463458,2,127156864,142636353,7,3288711776,1453864017,1564267616,18068854368,4553910175,19162937376,4972771362,1,547708929,8,9288552994,1632088649,586699358,9884869602,8068449686,337638818,3489760994,5664884638,2,306497600,68621249,11,13550174793,10358252128,1595109986,25809531554,1074111829,720663902,1156085090,3947591257,2024310368,1814939616,5952718818,1,489962433,9,19660276320,2832769634,4849521745,7930733664,1193497753,3833177369,1427428960,7032289120,13096761376,1,134001344,9,10253091422,8177807968,18092286946,157541590,1937622301,3294147993,7286457760,3154384736,3973920670,2,229065024,284243457,6,6503780958,7542805465,5651891170,2471048802,2052847584,9144854626,2,603144705,372896450,13,9700844105,18192405066,1197171295,5710226016,4487734165,137724949,1366336862,15309522334,1758758489,7718753885,3134908256,11100194658,3094607775,2,142547905,121051394,7,11133788761,15380546142,1163847262,404694942,4688041952,4590807072,35276962,2,122775488,476785281,10,9166111445,22668440290,636007513,3510985942,4836656478,8785417821,2421196384,14136129439,209070112,3235109026,2,317241344,146120257,15,19137589833,9770074713,7591395934,8561677263,1391563857,3791693145,6578701666,12005693017,10153748062,513332832,3824948834,4484425567,3344303968,12066351138,4850354338,2,103781376,311417985,4,546234974,10675639714,1968465757,6942492574,3,21925952,409107905,205452354,14,415511113,7495295577,25284891359,881242909,17252729807,22361433314,6787683678,7330022806,3543115169,1537353305,2546673250,920942432,5494445983,6361143458,1,536460800,14,12287828488,9526538767,19201417750,53634167503,16932356822,33603748815,2004804573,1192236258,3165472157,1233466850,8343774818,7632484066,11152402400,15704332386,3,213390464,294400833,202441538,16,6700421721,2609197661,16656003678,19234284495,2272465888,1499354082,2041603413,8438265312,20293891673,14514292320,12175746658,434038621,9606076319,142526496,3056228385,3509565538,2,166355008,33473409]
private theorem ok_12 : checkLeafNats false 21658 G_33 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,0,3,1815629225873828627609,8955353403981512287384,24053697435054839667762,21,768001,5,68288,128008,64016,192034,192035,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,5,10688,256009,64016,192034,192035,384108,3,3904,128009,64021,384090,3,3904,128009,64017,96006,6,1664,8008,16012,48022,24025,24034,320044,7,11712,64021,32030,64031,32032,32033,96035,128009,4,6976,32022,32030,32035,64010,3,6976,32022,32032,30732,6,1856,2569,2576,7705,15391,7715,64050,3,2496,32008,32032,64033,3,2496,32008,32030,131,3,97,98,99,142,1,95,233,1,94,768020,6,20416,64008,64017,384022,576025,192035,166,1,97,1152114,7,19264,64008,64017,384023,192032,192033,192034,244,1,89,64004,3,6976,32022,32025,20,1573068822,10538467862,725766690,16559940195,9436574606,775553936,22628021145,1374659554,5213914147,1153913942,12279579862,89703830,5269394846,4169963102,3126724191,3173328483,5380724707,4743137442,10571204771,6412380387,1,50549312,47,24577152,3,3904,128009,64021,6,396572489,385767114,517590229,1106728409,161762527,636191139,24578304,3,3904,128009,64017,5,9878601,305423761,109794656,1032187810,1010736547,24576065,3,3904,128009,64021,6,19993865,333985994,179104149,5052889,381808863,381482019,49154305,5,10688,256009,64016,192034,192035,5,257569039,296089303,180873049,339289250,863747491,24576066,3,3904,128009,64017,7,320018376,1143467856,1079885329,243098073,394950559,156156450,207697187,49153154,5,10688,256009,64016,192034,192035,5,24282003,813152665,579650078,445739682,886435747,24577155,3,32704,64008,64021,6,18378240,500188552,46235605,87966487,1614432,115976994,49153156,5,68288,128008,64016,192034,192035,4,26894095,101050134,688921890,674005539,49154309,5,68288,128008,64016,192034,192035,2,10786771,205611235,24576069,3,32704,64008,64021,7,100537856,216700744,96320272,305397207,65131225,515385314,467434723,24576068,3,32704,64008,64017,7,68965696,254887816,5448465,256109399,70908569,459780066,606070691,24578307,3,32704,64008,64017,6,276293898,257164,291776341,364185,79497631,332459875,24576070,6,22592,64009,32021,96023,96032,96035,1,94335695,8199174,4,6976,32022,32030,32035,3,102072396,132822031,645200211,1228871,5,1088,1609,3217,4825,4834,3,45482255,280083155,23805273,1967239,6,1856,2569,2576,7705,15394,7715,2,171089506,172759459,8328,1,89,7,115579008,268600648,68004044,52698709,310749142,183175641,311875810,8265,1,89,2,114954649,44229214,4096261,3,2496,32008,32030,4,80483347,18583829,31018009,95367456,24576131,6,2496,96008,32012,32021,96025,96035,2,66472384,35817488,73728074,7,19264,64008,64017,384023,192032,192033,192034,2,369489442,151030819,73728264,7,19264,64008,64017,384023,192032,192033,192034,7,74046665,865819280,907427217,141442905,212142175,16807330,130864995,4096259,3,2496,32008,32032,4,332338767,87711126,284668066,30350819,49152267,5,10688,256009,64016,192034,192035,1,201607586,24576268,3,3904,128009,64017,1,110864418,8717,1,89,6,56444488,553740559,173757203,37280918,145662105,51428066,1638478,2,2752,12823,7,19003328,127999953,563779923,219443225,136961119,138325024,28342627,49159182,5,68288,128008,64016,192034,192035,7,96259264,30682504,67442956,251336085,123696153,227654303,119806498,12289038,6,3392,32008,16016,48023,48030,48034,4,92603797,224327577,56285598,383155040,8327,3,89,98,99,4,20655375,271380313,184415200,85071075,10254,3,89,98,99,7,17415360,169679432,50335440,104829273,319258720,265992866,101624803,8448,1,96,7,112881928,487681804,867945616,483366929,282333335,13499289,220685154,24576269,6,22592,64009,32021,96023,96032,96035,1,557319375,24577037,3,3904,128009,64021,7,234373184,1354687688,181470417,318999639,532970526,743128738,534100387,24580621,6,2496,96008,32012,32021,96025,96035,5,313736392,560500303,305816089,809652002,833133987,9220,3,97,98,99,7,52889472,684852744,184599116,154027477,440524951,313200665,18052898,9222,1,94,6,35982656,498913161,70384526,199587798,931859490,1138798371,6145039,6,1664,8008,16012,48022,24025,24034,3,113153481,189385689,39199840,8336,1,94,4,126736223,16228064,201112930,423194787,49153041,5,10688,256009,64016,192034,192035,7,184374720,797139016,392224209,133700117,500581590,499483097,112768226,9219,1,97,6,107857928,393104,468130326,25009433,299270690,309151459,24576271,3,32704,64008,64017,3,99246485,56315614,175082911,8192274,4,6976,32022,32030,32035,4,64502540,176570709,53652319,30234915,15370,3,97,98,99,1,31649250,8449,1,94,7,9802176,30977864,52967824,63206745,118324702,305531234,249416227,8192147,4,6976,32022,32030,32035,3,338140553,113891726,55257763,8276,1,96,6,135184649,361898378,46938129,264061401,94250976,59599715,0,0,14,11087368777,1621090912,6712988770,9489614243,8381367897,24087844448,13166811039,6330943395,1711486944,17047721954,26110359587,31204227234,72750672035,42319309027,1,188464449,7,3667296864,10621400160,117794211,25965405792,3007371235,12209231904,4597106915,1,32335554,9,4072338019,2237277135,12623128163,4850083746,2256418723,10926700511,5066717218,7948159139,23959124195,2,137231233,210362818,10,9688568393,16516825696,2278409817,20419896928,17317767075,2469214175,7877302240,1671010339,11549075619,6090201315,1,92581954,12,5814088281,1390162530,4799926883,11041092704,4182791651,18451600990,1280939618,591353763,5284698080,11078744098,13819426851,206588067,2,129368834,104671808,16,1357615641,6768333347,7314666080,17813304271,500937686,10146960351,6838260947,6697997721,13552616931,35341067874,25910314595,964851680,10348431394,14335195298,52031547555,38248581347,2,154047425,78426562,11,4837954121,1164968544,19270603362,23876493923,1421645407,11046926243,4406167520,23726532579,31288715426,87120234659,51089668323,1,254507906,13,4336300625,35078865506,43633033827,5167002272,1095676889,907588643,133829728,1652274595,13535626841,1544037984,12622436320,14359865507,20314216675,2,57057218,117979072,11,19158864478,826667939,6146458575,5183120482,27910247843,1509251042,6914861027,108587040,32388229282,55162267811,16878057699,2,62621761,160744578,15,980906521,1955811875,3074277986,8419877849,3698512931,390071377,2198000736,32408716499,15952299225,10694862435,24638892000,26808809442,40048330723,6611245219,7603648739,2,535618,75829440,17,22064022051,2752815689,1577763417,6544491102,1748685408,9850167961,12955878351,4150903843,19159000409,4399646051,1630807458,9112188505,1505597024,14268659299,8295983011,19817621666,27448064163,2,66737601,87840768,7,12964729440,25285711458,1829344867,25092503586,11112642595,25807403170,28536785059,1,149663234,12,17790116835,40481890,41608602841,92073006307,7606199637,1967256921,14603150937,10775262816,13469996643,10296047584,8467458018,11918882787,1,79567553,16,38309052936,18084196879,12586652182,8414028322,3339862819,27149808591,15962514390,26934367202,941372630,3035092323,2178033241,1544353378,5216851555,5146646496,11310876643,822790306,1,123734465,16,94585379,3866026590,3576427104,8259797987,2043573344,3336971475,26794652889,51339302115,6383285589,15958869593,14289671776,6651525026,3268696096,5666015266,9879554210,12314171555,2,124626049,1703874]
private theorem ok_13 : checkLeafNats false 21658 G_35 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,0,10,64638290942123687525630,40666951033224349402480,16354895599937895674958,58247889860571938473472,91391814157903008416918,1817310698562911638683,69213066601126536752232,1788448145414414188111,57737876190504680629353,54646497318633500279912,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768006,6,20416,64008,64017,384022,192025,192035,1280044,6,38976,192021,192030,256031,64032,128036,960009,6,27456,128013,32020,192030,192031,96036,64010,3,6976,32022,32032,64050,3,2496,32008,32032,64033,3,2496,32008,32030,131,2,71,98,142,1,95,233,1,94,3840020,7,50624,128008,320017,1920022,2496025,576029,384036,166,2,71,99,307314,7,6848,51208,12817,76823,76832,38434,38435,230,1,99,209,1,93,25712,2,2752,12823,21,428970457,568709603,3422646806,3426910750,5683487264,439804516,1981428435,13422916566,117883870,16753038304,14169310178,775709667,299988182,3082314974,3244795286,6058153369,1016260190,1215133284,809977700,3567646692,28395812,0,46,24577152,3,3904,128009,64021,6,147606153,349966922,317708757,693132057,70502175,140426916,24578304,3,3904,128009,64017,5,95094801,245447378,110855828,53542998,92613666,24576065,3,3904,128009,64021,6,445021257,42425418,95645141,284925081,223749087,169543844,24578305,3,3904,128009,64013,5,429847755,354766991,594372061,103583584,13569508,24576066,3,3904,128009,64017,7,123867008,168199304,122803213,241707153,211654807,168167385,81439460,24577154,3,3904,128009,64013,5,156368846,59626777,347547485,331005406,113842404,24577155,3,32704,64008,64013,5,12138824,444118667,407304919,33768733,67479268,24578308,3,32704,64008,64013,4,5392077,237067798,100943710,11538916,24576068,3,32704,64008,64021,7,99423168,130635272,237418445,40291345,124564439,56653085,122668003,24576067,3,32704,64008,64017,7,70305216,369034440,5805840,69412116,53571934,40642207,94145571,24578309,3,32704,64008,64017,6,16034959,126580051,67274454,492007065,212032095,105191140,61447174,6,27456,128013,32020,192030,192031,96036,4,49890837,108883423,5644704,105690468,1228871,5,1088,1609,3217,4829,4835,5,129818763,44363668,149358742,42914974,74505954,1967239,5,1856,2569,2576,7709,7714,4,83245579,20072852,41830429,58084066,8328,1,89,7,118369728,458252296,59061069,38654613,234442781,258761439,279469090,8265,1,89,3,84625225,25685145,7935837,1231112,5,1088,1609,3217,4829,4835,3,134102741,12705433,51319327,4096260,3,2496,32008,32030,6,345275464,190552463,296502999,58571549,14712930,37745187,122880133,6,1728,384008,64012,64021,576025,192036,7,93742856,111106133,73062937,268345245,146257502,152804256,64209892,19661064,7,6848,51208,12817,76823,76832,38434,38435,7,83274951,26121736,806354444,784451853,71030353,53503830,84996834,4096261,3,2496,32008,32032,7,1368064,893561992,96039181,1590100,568156767,284286176,494822498,24576266,3,3904,128009,64013,5,9317065,371087705,44434141,240537568,5934308,24576267,3,3904,128009,64017,4,94174856,94692879,232842262,196717794,8716,1,89,5,107619089,124744029,113216991,53391778,114817827,1638477,2,2752,12823,7,4240320,104101000,25232716,145015951,150932630,306085721,94011299,24583181,3,32704,64008,64013,7,68632320,214047049,208334156,225642581,288298909,131443040,144610018,12289037,6,3392,32008,16016,48023,48030,48034,6,124142215,35197260,86775635,78138847,186655456,96873380,8327,1,93,4,342480271,1638553,153099040,48393380,10253,1,93,6,94735883,11100048,181794259,27142550,12963225,59047396,8448,1,96,7,588096329,837241292,352187728,330092756,720144729,317146910,29648098,245760268,7,168256,896009,64021,1152023,192030,576032,384036,6,587277000,621075599,40939286,91628761,57736157,4558500,24577036,3,3904,128009,64021,7,227134272,606780296,155610960,490024084,247152471,102994078,94490147,122884620,6,1728,384008,64012,64021,576025,192036,5,30307531,25749391,92890582,395378589,104169762,9219,2,71,98,6,56394056,148852171,100069007,290505879,63899805,113717794,9222,1,94,6,413920905,24926993,49475033,221629213,117653472,161311203,49153038,6,20416,64008,64017,384022,192025,192035,3,83378326,38525853,13083556,8335,1,94,2,88094166,22520798,24577040,3,3904,128009,64013,7,161555392,602184712,159527697,362096982,63287712,16154786,58821475,9221,2,71,99,6,16804168,493668051,272540822,18053465,361232925,86361572,8720,1,93,2,219365001,40263129,24576270,3,32704,64008,64017,2,145408905,1348054,61440273,6,27456,128013,32020,192030,192031,96036,1,11847317,8449,1,94,6,277164361,246090957,269861390,141257430,187977374,97255140,122880530,6,1728,384008,64013,64020,576029,192036,3,66613269,21134495,15410916,8723,2,71,99,1,16912740,8276,1,95,1,137640030,0,0,9,214266457,10350216096,9094157664,5375964761,12285888096,3788686947,1897682847,6843070432,674920612,4,231007744,282178945,590756674,118490435,4,10315854432,685729188,10491872864,1979078688,6,959646596,257344005,299169858,97245123,258488710,396928391,8,16130397088,5171611225,13450425950,12531627616,8423020446,1836017568,11044900,40077604,5,97592968,38600841,237441922,198892803,385795911,5,4988514912,3058529881,9108670048,552765408,966826212,3,224262084,60350784,107569090,11,6908449369,917652633,214521188,13165639065,11155109470,1879226205,5808764768,3613448094,124078048,1026697252,84228388,6,34038664,148283460,135827717,457023810,134343939,214744454,11,6135562717,11414508249,6809432804,1840477156,1072047325,1905927577,2683241892,9008113502,1177298784,7144970142,279283876,3,27078464,255735299,202584007,6,3032601113,5055103957,191386841,10453796256,6036748256,564082916,3,188717764,860680134,753395399,10,6113735241,1969951321,4369044569,592266336,3322357156,17337964125,11850467168,17660372895,3691730976,715299108,5,47549768,145731849,350600517,67714630,224188487,8,3473880032,12453176736,3507557855,1064654430,12553872995,2735900704,8676010019,513370404,4,48991044,346326145,48243586,83930374,14,8913195599,1489986148,1064399520,211944356,997561440,4268864799,1700369814,1184720292,18978788957,4069607008,17306982303,268388320,2757740579,983071012,2,3584964,141390469,9,12904731225,6339576416,3301524438,4054762841,17704650329,5730235998,24735565408,369997412,5699372894,5,25090565,864541377,7657346,319041027,1178162183,1,1865986649,4,36041156,399985985,45359426,132399107,13,388436580,13923787487,12940972960,16745380,311096670,4535879071,4012762713,13208557149,12635170398,1888884320,11029714784,4971255711,1989842852,4,74189896,580235201,170381123,757447303,11,11711189711,6274417622,20231541725,2265359332,9642923236,1370945113,3150313056,2089367140,3698071392,682006500,91506980,4,105456640,206723778,204791875,22275335,13,5568443360,2183218404,800671076,10781664736,28062713433,10821285470,14334031456,4815480671,891381600,5617514399,4902991779,3536062496,2239809764,4,253714817,205025090,97810054,228775943]
private theorem ok_14 : checkLeafNats false 21658 G_37 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,0,12,149379107815399447350560,93488988560241293689982,56846258935311672329570,46301133126010308801777,76020238300535985325438,1807875287388705355185,94594049323806489201665,23373892750285746183222,79069265895750389711929,149347991277083226598584,87272022914979673062448,108736720295362230213691,21,2496003,7,60096,128017,32020,1440022,288032,480036,1152037,2496038,7,5952,544012,256021,1440022,288032,480036,1152037,128036,2,11968,64019,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768001,7,71616,64013,32019,160022,64029,32036,160037,142,1,95,384009,5,3904,128009,64013,192031,192037,1280006,7,49728,64012,320015,192019,640022,256025,128036,384044,5,3904,128009,64021,192031,192037,128018,2,11968,64015,145,3,93,95,101,244,1,89,768012,7,10688,256009,64016,192025,192029,768031,384037,384026,5,3904,128009,64017,192031,192037,1664033,7,103232,128021,576022,256030,192032,192036,960037,180,3,89,95,101,233,1,94,250,1,96,1280070,7,39744,64017,384022,448025,64029,256031,256036,24,860692512,1058086948,1633162016,1417814879,830141284,2843931606,3480036318,54636180447,8049529824,4568654821,20763096095,4579034207,2172515428,7987487955,1374586208,780240278,10354828704,6087562660,3871008356,15508330469,3881367589,1322486052,13392001317,21721581925,0,45,24577024,3,3904,128009,64021,7,283956032,75689228,282951636,139262806,665253593,77281951,236814501,24577025,3,3904,128009,64013,7,222881600,283931020,343010323,258552212,395259990,141854361,187263461,24576066,3,3904,128009,64017,7,927652172,669328333,155353617,500933654,385199257,106640868,547419429,8192067,2,11968,64015,7,61654720,11266252,998749203,309765268,41134041,68051935,35814884,8192068,2,11968,64019,7,95854720,236126797,265727887,5276497,26798294,208888025,8450660,114688261,7,87232,320012,192015,576022,512032,192036,960037,7,34842368,256712913,978657107,292155924,749445334,238689060,599450853,8454,1,96,7,715272905,825619020,348160528,350409492,715262041,394966174,16275365,262145031,7,235712,192016,64025,64029,896030,640036,1152037,5,486768009,233860620,345877270,249606041,227963237,8328,1,89,7,73986637,1281035536,1474402385,145970326,150288025,192360804,147093925,196608264,7,156096,256012,160017,96025,672032,480036,864037,7,446173132,366311696,318051092,322312470,168526432,59707876,147747813,9225,1,94,4,206150797,85247182,36051165,229060318,106496260,7,103232,128021,576022,256030,192032,192036,960037,7,379538508,415207885,74647121,562734291,424214806,182046493,47349476,15360074,6,18112,8009,40017,24025,24029,24036,7,160450893,453961939,206998292,222161110,6283929,214820,63651557,8325,3,89,95,101,6,1165504,119567564,4733525,137838174,56949732,136274661,24576075,3,3904,128009,64021,6,785981193,262145358,240441685,399168025,866359007,758875685,24577158,3,3904,128009,64021,1,180732885,24576140,3,3904,128009,64021,2,323314825,524360665,24578315,3,3904,128009,64013,5,276198345,178543193,501439325,729702047,569318117,24576073,4,10688,256009,64012,192037,4,73574223,23725337,341581151,150074853,24576256,4,10688,256009,64012,192037,5,766495247,480890454,437633753,140252708,676142245,26214471,7,46016,128025,38429,25630,115232,12836,64037,7,21249101,444903951,166435476,317983637,114624989,60187556,210710821,12800,3,89,95,101,4,13503567,98711190,263898141,172356773,159745027,7,60096,128017,32020,1440022,288032,480036,1152037,7,24181583,68054548,96598037,333184726,269305309,91525540,537908773,49153155,7,71616,64013,32019,160022,64029,32036,160037,5,54091409,90189145,81407133,184104992,80997925,8704,1,89,6,443893071,309734806,474984153,38897565,194107492,30291493,8194309,2,11968,64015,4,4322960,180416789,549266198,500794905,159744525,7,60096,128017,32020,1440022,288032,480036,1152037,2,99010398,2836837,159751182,7,60096,128017,32020,1440022,288032,480036,1152037,2,73564132,87859237,262144271,7,235712,192016,64025,64029,896030,640036,1152037,1,23725711,24578310,3,3904,128009,64017,4,71740177,342464212,150436772,5653733,196608078,7,156096,256012,160017,96025,672032,480036,864037,5,122490511,5065945,29559581,43506404,44095461,24576272,3,3904,128009,64017,5,83613396,370389270,81741982,75586784,65120485,10247,1,93,7,408766601,206892684,46879056,77023828,111761113,1297316,132933861,24576145,3,3904,128009,64013,1,529914697,24577154,3,3904,128009,64013,3,115483673,318944413,291679973,49159175,7,71616,64013,32019,160022,64029,32036,160037,4,41269184,151911253,46919069,83491999,8192274,2,11968,64015,2,309046857,18305502,49152275,7,71616,64013,32019,160022,64029,32036,160037,2,131261408,38820452,122881162,6,147776,64009,192013,64016,384029,192036,2,17830432,4817956,8193157,2,11968,64019,4,133627926,39858073,54239517,116462431,159745029,7,5952,544012,256021,1440022,288032,480036,1152037,2,29706713,198110821,81927176,7,49728,64012,320015,192019,640022,256025,128036,2,32629973,5131615,12295,1,101,5,17584064,103520844,111183061,302264352,24411748,8724,1,101,2,15821388,107407317,8459,1,94,5,498013961,201687693,10662030,30082142,120266213,0,0,8,8354357924,5758498144,916096356,6607652261,11585070693,137537508,11112757221,1663404068,6,93559040,777294145,118477762,26001859,567250052,58636037,2,1144280164,22559667808,5,120251584,734414594,104985923,334993733,217776518,11,344715872,5307962725,4137457246,27467077221,2289964900,1300998048,8697632735,4105443301,770660384,1990129700,393824549,6,40950784,67475585,262244802,615900483,665108036,33771078,2,1836455269,1978218469,5,48619719,302930049,432831492,2235653,88721286,14,541880921,10601538144,3006350169,5863216281,4310475940,1793435033,552314272,3694454180,8126641573,18971510366,891860836,15804057509,190875620,4105132325,2,213763393,160594501,12,5076271710,886219609,455414692,2736235734,14411613413,2476541348,8892470877,18743330398,11997185637,6271821726,14080362469,1022613797,4,10698056,309326274,705654467,4622149,9,11718255204,872424229,2613818276,1286632537,2805024352,26453493349,863090596,3815954399,25486702565,3,616041859,11410565,311617478,11,8202040229,1000023129,1212732773,21925295705,8602621536,5654521444,16685561765,6779844581,9855715360,3430443044,539597092,4,1305095,3521097,16565504,174186886,13,14157292125,8844485220,2101543589,15783252773,19805216,2748675296,22467941,17111143840,6855140958,784963172,1380177764,1609062436,3122428197,3,213450177,470800259,177644934,12,11915764633,353650005,9757570405,11928659359,192013913,2094704222,1506915940,4329777124,11442378725,2218203168,23500494885,2517694757,7,35422855,21236554,15724032,52233355,18067073,116869955,105776774,9,22808269385,7997801829,5213083229,7039493726,21180630624,12201072229,22232446949,3038562340,2649057573,7,29642184,53193098,12791169,467230274,748481219,633124484,123786053,5,12272330149,1695819358,1686484836,130660388,519919909,4,82766858,473830017,451496835,126703108,14,9875690262,26723820517,8000173087,6202660054,68496172261,5231392093,31254128031,16048100773,15280309854,1030633060,8378992612,33363294181,9979779365,5770963301,6,93851080,86864842,267716353,798329027,156541892,193638085,11,17705435941,6143095766,1678148701,733303908,2826208665,4319643236,1896929184,446965732,1706104805,2310658085,802765093,4,63654977,363240898,303184963,653329732,10,7695757917,793072228,320873566,9398343007,4702221669,14284432985,15884396128,5849294751,4140406752,7342942181,6,2665865,232779968,161715586,292104707,138447684,3452677]
private theorem ok_15 : checkLeafNats false 21658 G_39 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,0,6,58769776967624711333035,118358197949061167885389,102142235132017921825901,139136705130888094073954,42094810832388361118972,1834970425226315359370,23,1152003,7,4672,384007,256008,128020,192022,192030,192036,768038,5,8256,576007,64012,64021,192036,384001,3,32704,64008,64013,1152108,7,14656,192021,128030,128032,128036,128037,128038,384036,3,32704,64008,64021,142,2,71,101,153609,7,4032,19207,6413,6420,28822,38430,9638,3456090,7,49728,320017,128020,768032,384036,384037,384038,3456073,7,49728,320013,128020,768030,384036,384037,384038,233,1,94,64006,3,2496,32008,32037,206,1,101,384018,3,32704,64008,64017,145,2,71,93,209,1,93,250,1,96,180,2,71,89,64050,3,2496,32008,32032,244,1,89,1024044,7,20672,128007,192021,192022,64030,192032,64038,960067,7,6464,128008,32013,96020,96022,96030,192036,25648,3,2752,12807,12823,64004,3,6976,32022,32025,18,10320187847,15070302693,4829635535,4593927136,11861136357,8229049760,1492653541,1618384473,8627455582,1320629856,11056813669,2437891686,208172896,543958884,1964595045,960214950,1015474534,340580774,3,39274368,770881,1461314,46,73729024,7,14656,192021,128030,128032,128036,128037,128038,7,330284672,459877704,189214735,154356565,730338903,179019357,15172390,221185025,7,49728,320013,128020,768030,384036,384037,384038,6,198670592,519088264,265566349,744833103,380726615,98042790,8450,1,96,7,133017216,48105809,302362069,113985693,16396830,287880101,22951782,24576067,3,32704,64008,64017,7,64734272,473866504,119075853,19013909,263256215,109003549,41363622,221184068,7,49728,320017,128020,768032,384036,384037,384038,7,113076032,424472840,58113933,173079057,310067478,160430494,52411302,61441029,7,28736,224008,64013,32016,192023,288030,96036,7,32024832,394083784,133820685,73690836,90395225,210577950,30810534,61440262,6,33728,224008,32017,192023,288032,96036,7,677642192,788080145,173174677,371939030,68503389,10784165,6799462,4096263,3,2496,32008,32030,7,32965696,200530120,149104525,15657621,70103389,22116708,187194597,24576071,3,32704,64008,64021,7,55407808,400706376,229341328,221813076,410669399,58242208,31293220,8326,1,89,7,177753920,496674312,139956177,102848537,373356701,68584868,295168869,4096264,3,2496,32008,32032,7,846979272,42896273,265022036,62242069,226484759,225121118,128383588,24576265,3,32704,64008,64017,5,3737490,122194838,282458334,431589029,1000422,8328,2,71,89,3,353703623,26947102,55632420,9226,1,94,5,169990285,84164368,66397341,8097950,12542372,4097035,3,2496,32008,32030,4,371038535,119362645,431262885,15215142,73728076,7,14656,192021,128030,128032,128036,128037,128038,5,240611605,225248793,50049824,438695205,284826214,73728141,7,14656,192021,128030,128032,128036,128037,128038,4,283946325,316955289,268969374,44516006,65536142,7,20672,128007,192021,192022,64030,192032,64038,5,28454933,197575193,121579166,95818405,61977958,262144256,7,183744,128021,960023,384030,1152032,128036,448038,4,424566600,543710671,164926621,292836,262144074,7,183744,128021,960023,384030,1152032,128036,448038,1,123697351,4096079,3,6976,32022,32025,1,51276902,8705,1,93,5,21441557,161327833,92651744,12532901,9152550,221184144,7,49728,320013,128020,768030,384036,384037,384038,3,663359773,168202974,53417894,221185156,7,49728,320013,128020,768030,384036,384037,384038,1,265444830,221186316,7,49728,320013,128020,768030,384036,384037,384038,5,487537095,142745551,397701913,405763357,33810150,221184273,7,49728,320013,128020,768030,384036,384037,384038,2,134351584,298013541,9830546,7,4032,19207,6413,6420,28822,38430,9638,2,298769374,16761190,589825171,7,706368,1024013,256016,192023,1536029,1152036,192038,2,152023133,29725406,1638469,2,2752,12823,7,11018432,65198481,16784725,251466774,386774937,53941284,51843941,8704,1,89,6,44849804,123330319,41724819,65156377,26299616,197707684,12800,2,71,89,3,311399751,144890383,274329245,8724,2,71,89,2,5447503,75837213,1638475,3,2752,12807,12823,2,63712608,16797477,24583173,3,32704,64008,64013,7,2539072,122519688,277589905,342028309,170636311,289541984,87685990,10245,1,93,5,358885323,177024527,593426323,129490782,45544420,10251,2,71,93,3,2134741,201136534,142267941,196608083,7,231616,512017,64023,256025,256029,384036,64038,7,8938240,155444551,137199240,156566413,36293652,170974688,41874596,73729027,7,4672,384007,256008,128020,192022,192030,192036,5,228964616,266439435,402655631,264851671,32955236,49153032,5,8256,576007,64012,64021,192036,5,17342991,262216406,231982233,25533605,7381798,24578312,3,32704,64008,64017,6,107067975,539561427,397580566,334955225,113272165,53029670,24577160,3,32704,64008,64021,1,107697735,221186306,7,49728,320017,128020,768032,384036,384037,384038,5,783660879,21326740,649911901,251972768,56808740,8277,1,101,2,91141856,6741222,8460,1,94,7,91187084,108295821,21864212,237774365,573695838,231669605,132106854,4103174,3,2496,32008,32037,1,90836487,8278,1,96,3,377208089,707115552,319494949,0,0,9,14404040281,1163216480,2360141412,1730414438,21379606437,759191588,9603463205,2051217701,2776054054,4,143201024,115307075,558312705,95060482,5,3542942816,15545571168,9253013536,12397819941,142444837,3,380745347,448838212,82041605,5,20508698206,7645316958,28432201765,2977368102,1460607270,6,85973056,149629763,178958913,414016580,98546309,185049218,7,352048224,12962551385,11135010398,4148561760,18270853157,1196112166,401316197,4,161086915,55560641,28184005,72549122,12,2998416352,857724000,6913877477,6856644190,93374053,12898482014,10573657952,231012196,1407129508,7931447333,82855974,326482214,4,150235011,94689089,136362757,381899458,13,2740724179,15543251417,9632977625,18901078749,448640285,2445128998,326227353,2398258782,1784960861,2371205030,21611943973,3956598822,1362229542,3,57532032,186087492,168297477,15,7587393996,10351456723,19298632153,3729031951,2555499471,11463943129,672036326,4680693341,5885118304,5268277093,2544211814,3267651486,175605668,2949474213,1229776934,3,517084099,6908417,220227460,13,291578342,41265165917,22165194336,2106209892,2877069152,20550387557,3577653150,5605582758,12874184736,12002146341,758626342,145201444,988088613,4,276074179,20418433,76097540,148010949,10,16489251552,1863922528,7983593054,858117732,9264297824,2575673188,14262495077,1016121252,273062180,556701989,4,342694339,37569601,197509380,62889538,13,6192230885,842420710,16032089049,5113721829,1656378464,1648387302,4610106717,640472549,271005273,5279274592,2827957862,21724370789,721131942,2,43329,245280964,14,5682812505,1698526813,15160067678,25841579616,2415691366,5879924574,2663728997,4819273574,4320483230,1572353958,5322074144,12137621541,9961208101,3970890022,5,414495232,209841155,23066113,475400004,130514693,5,2448954974,702498404,13050668894,3374495584,1555609636,2,292879809,259766082,16,24322175432,11037618643,1707860441,3670663891,5344330525,2605802592,14762304733,886404445,8403572185,1147598430,11298047584,3922786150,4608968614,613062688,6324803942,462756262,3,45113600,346172676,9962181,7,132248550,16466130526,4442412646,2065065821,4963162144,1401776165,1540589862,5,128970752,23578307,230758337,179463172,5456066,11,14317020761,12309923422,12670424672,14685767520,9700272032,4260972453,2806777888,7172954149,2005559334,1103464742,8697784677,5,85721219,61960449,30819524,103196549,85892162]
private theorem ok_16 : checkLeafNats false 21658 G_41 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,0,4,149349149187426842514499,93977743328460629132423,8633971252991130969226,92265749556259128802373,22,384003,6,11712,96007,32013,32020,48022,48038,384038,6,11712,96007,32012,32021,48022,48038,128001,2,11968,64011,46188,6,704,7701,5142,5150,5152,5159,128036,2,11968,64019,142,2,71,101,691209,7,11712,345607,64013,25620,76822,153630,76839,691290,6,11712,64017,25620,76822,153632,76839,691273,6,11712,64013,25620,76822,153630,76839,233,1,94,288006,6,13248,16012,16017,168022,96025,24038,206,1,101,128018,2,11968,64015,145,2,71,93,209,1,93,180,2,71,89,2048050,6,108224,1152007,128017,576023,256032,192038,46124,7,704,23047,7701,5142,5150,5152,5159,64010,3,6976,32022,32032,2048033,7,88256,1152007,256013,128016,576023,256030,192038,64004,3,6976,32022,32025,691226,7,11712,345607,64017,25620,76822,153632,76839,21,893677606,2945913297,291791316,11133149654,8710910432,3753431525,9063731942,6033011494,7075685334,8711668702,15997203424,2405856550,1896682903,2539697568,842749534,149116512,5179823717,2347599712,16082790,4363597734,7502246,1,66789120,44,2950144,6,704,7701,5142,5150,5152,5159,7,304004487,932517132,942550672,1788628883,1516574740,688528279,201625767,44237825,6,11712,64013,25620,76822,153630,76839,7,115384320,1316709319,212284492,275737748,567434198,1024451545,202132838,8450,1,96,7,118235847,1060882380,503666960,331918676,324645470,2418853,114708455,8192067,2,11968,64015,7,575580039,585137932,584922381,97384916,412327577,263664670,118954470,44236868,6,11712,64017,25620,76822,153632,76839,7,218592455,629075404,473928080,512469460,308330262,449650013,8210086,131073029,7,88256,128007,256013,128016,576023,256030,192038,7,16372160,189513095,132550668,198777747,20571861,506148054,728350365,131072262,6,108224,128007,128017,576023,256032,192038,7,17272327,594035085,669083025,723348053,246791830,57596829,73173991,131072263,7,88256,1152007,256013,128016,576023,256030,192038,7,86523724,250110863,254403728,227396436,160489430,135321497,82971750,8192071,2,11968,64019,7,93408384,567368327,284654029,38776724,438048921,274765984,110152806,8326,1,89,7,136407744,98673040,1071988947,455121812,170251421,144436517,109782630,131072264,6,108224,1152007,128017,576023,256032,192038,7,1337660295,393846604,335341453,107711060,32113110,803836125,384330534,8192265,2,11968,64015,4,283860438,277252830,22300389,112976807,8328,2,71,89,2,86039239,122319845,9226,1,94,7,11641216,591187783,297261261,121769426,120849558,628844894,401460519,131073035,7,88256,1152007,256013,128016,576023,256030,192038,5,51225735,54945996,110709717,154619173,2544678,2949196,6,704,7701,5142,5150,5152,5159,6,690175751,318647701,47733081,144242142,77541792,291573031,2949261,6,704,7701,5142,5150,5152,5159,4,51022037,589748377,53249886,49419047,2949262,7,704,23047,7701,5142,5150,5152,5159,2,141462613,36209575,123136,6,64,967,663,350,352,359,6,558606087,653256911,207523990,235152281,557280797,99000038,122954,6,64,967,663,350,352,359,2,191406791,12917158,8705,1,93,3,127320800,14171749,141331687,44236943,6,11712,64013,25620,76822,153630,76839,3,122026583,60604889,404347614,44237956,6,11712,64013,25620,76822,153630,76839,2,22028423,612757661,44239116,6,11712,64013,25620,76822,153630,76839,4,946707335,622283095,497597021,38889246,44237072,6,11712,64013,25620,76822,153630,76839,6,7187533,19549520,149982102,584665246,480738277,75911526,258049169,7,326208,512013,128016,48022,768029,336038,288039,4,19313815,158880413,40082272,21302438,8274,1,89,2,33849753,3310822,1638469,2,2752,12823,7,227875340,153437136,177560788,85931862,171749337,16495910,5543335,8704,1,89,6,279318727,14904588,342120335,396151385,290480421,188004518,12800,2,71,89,3,268550215,533739869,9661606,8199173,2,11968,64011,7,277952199,205399052,81727893,140670935,323390494,207744480,38141734,10245,1,93,6,862481607,110016268,61602965,105044119,621166813,20631975,10251,2,71,93,4,144512199,95826965,577574742,182767463,507904081,7,651968,1216017,448025,1088029,128037,640038,512039,7,195320199,652954187,67345548,65319185,89092822,82358361,85668774,24577027,6,11712,96007,32013,32020,48022,48038,7,5542848,580710087,9130957,49243157,357505629,11966432,126544806,24577032,6,11712,96007,32012,32021,48022,48038,5,104257479,1486224,121273747,352246038,294218585,8194312,2,11968,64015,6,490404039,97787541,107466454,234806553,226389349,51087207,8193160,2,11968,64019,3,19942355,26583894,62827161,44239106,6,11712,64017,25620,76822,153632,76839,5,394223186,34731156,394973149,165904352,51625638,44237075,6,11712,64017,25620,76822,153632,76839,3,320996359,582760655,164901222,8276,1,96,5,192665,124627549,159928416,69735270,160210983,258050325,7,326208,512013,128016,48022,768029,336038,288039,1,96064797,8193155,2,11968,64011,2,235257885,18585120,8323,2,71,93,3,375139911,416343,41742238,0,0,6,832935014,3015898457,780936551,4587218535,3823966119,1168636391,2,57571201,486606080,7,7236940896,2458338905,145929830,898107232,1008998246,4279461920,8912709671,3,716900481,137728640,102222082,8,9562362329,668910054,84804825,21724534361,549930854,4445841440,3472001063,1790597607,2,167359491,109444417,6,4844082521,1790760537,13018216288,30783520,3598223399,960096743,3,72687491,274929857,249342080,10,2733777376,2804572646,525038560,3260913056,10982995550,7784314469,7182346078,14866847584,1097520998,407136743,3,258300739,165361857,134269248,17,33270591955,4569960921,1327485414,21871964889,1313518549,1173218262,1367659549,10515789030,4289717597,1359652247,7412573597,1585296806,23215507037,861300773,7057217575,1871341926,55646630,2,20476163,211169985,13,33335026131,33900782041,4543119845,696804121,5962363942,3380896926,6013933145,3550684773,552904551,3404015525,853587878,4194006951,4711843872,2,457893761,121622594,10,6294770144,19030787673,6750254694,248383334,8499754855,2376148894,10841778208,7819982887,980572583,1159850471,1,93129282,9,8579949007,9254912473,1512260953,2723219040,4399781728,2353256294,52410278,5173348263,2696337446,2,213990465,264621440,20,142954534,12573757910,9018151397,4690977254,662606607,626807761,4882506725,687662118,314492198,1462297945,1983755613,2929600089,779794016,7728674405,1556248167,12977981280,270591910,5595846688,4934822246,276203942,1,101716416,12,11372909030,14432142553,1055954269,346170854,5561579102,2615543398,7181694816,558331750,7019542439,12029007904,4415088679,7708277223,2,279631107,116422658,4,2801641310,4825225056,3156494182,5527791518,3,324685699,177765697,224962112,19,35316335055,7441203667,32989409750,15179026905,16372822502,3792847571,2317411033,10184930077,4767130598,4653003801,2057507936,3251594589,9806542233,409798118,7338526310,12902008672,263354214,851245478,2588121575,2,184525059,98864706,13,9832620499,6657450470,5156303897,701375582,1907078630,4974114393,2783819622,734635936,84522918,3815000096,1968527398,3641567271,150694375,3,279768835,84474944,97811266,13,3821744597,7358247398,10763006942,2193818720,12405884505,14807184990,5114705511,16773912416,42485670,6092478496,3178747942,2265524263,1149376999,3,118215811,138685696,72410306]
private theorem ok_17 : checkLeafNats false 21658 G_43 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,23085,6,90666808378367670273205,132967841589701707107456,78245071983440151272520,89990603079098377178152,71318587907931468825739,85414801742639148925955,22,5184003,7,190272,256013,448020,912022,96030,432038,384039,10368038,7,337728,1088012,896021,1824022,192032,864038,768039,2688001,6,255168,256013,64016,192022,384029,192039,384108,3,3904,128009,64021,448036,5,42048,64021,32022,64025,32039,142,2,71,101,384009,4,3904,192007,128009,64013,384090,3,3904,128009,64017,384073,3,3904,128009,64013,233,1,94,288006,6,13248,16012,16017,168022,96025,24038,206,1,101,1792018,6,163904,320017,128022,192025,64029,128039,145,2,71,93,180,2,71,89,1024050,5,71872,64017,192025,320032,192039,384044,4,3904,192007,128009,64021,64010,3,6976,32022,32032,2048033,6,146624,64016,192025,192029,640030,384039,64004,3,6976,32022,32025,16012,5,256,8007,8009,8022,8025,384026,4,3904,192007,128009,64017,24,687431718,1895710759,9845404134,4873052775,904233767,3525805094,8002032722,4626879582,4327625824,3405423717,4433380455,10078110873,2828285222,1479431774,3360753248,7273657957,8379250278,548509287,5564413792,3615000487,1622665248,3967711270,2394065253,1224493478,0,44,24577024,3,3904,128009,64021,7,339398343,1761099917,1880793169,1828778581,884526297,375837918,84113703,24577025,3,3904,128009,64013,7,178655552,1131470663,174089165,212613201,148149142,832465945,205691238,8450,1,96,7,187470855,523459017,886242188,568176208,112427857,501365981,838974752,114688067,6,163904,320017,128022,192025,64029,128039,7,84375552,74604236,26217553,251845533,117770206,20964262,164400615,24576068,3,3904,128009,64017,7,114464320,168911244,22022864,651253526,259436317,120614182,73674151,786433029,7,688448,448016,1344025,2368029,4480030,1024038,640039,5,212536967,32822601,69085326,74869017,146950245,393216262,7,351296,192017,1088025,768029,2240032,512038,320039,7,88698240,56487693,126162257,232945046,33158110,54681253,37576166,131072263,6,146624,64016,192025,192029,640030,384039,7,107699008,281892935,90589709,1667665,115049049,195737184,47459814,28672071,5,42048,64021,32022,64025,32039,7,67196672,220091911,69468237,11556497,326760797,112348254,31033703,8326,1,89,7,143262976,390406669,1586677583,244358288,205621913,80009950,152088934,65536264,5,71872,64017,192025,320032,192039,7,94926592,145035793,548347990,386671769,663152861,160268646,425436455,114688265,6,163904,320017,128022,192025,64029,128039,2,83571399,579374793,8328,2,71,89,2,262455269,17682471,9226,1,94,5,191745543,101685385,457434253,45099414,289619934,131073035,6,146624,64016,192025,192029,640030,384039,4,250955271,50489676,219471765,145006553,24576076,3,3904,128009,64021,6,580773127,540566409,129488981,300513945,5625374,131663072,24576141,3,3904,128009,64021,4,82517895,77742281,240490517,250936985,3072256,7,1024,24007,16009,16025,8029,8030,16032,6,799697359,122447702,326125017,524906333,107645797,240777319,3072074,7,1024,24007,16009,16025,8029,8030,16032,4,273673735,3765973,11459673,46416037,8705,1,93,1,75170720,24576142,3,3904,128009,64013,1,416310366,24577156,3,3904,128009,64013,1,353433181,24578316,3,3904,128009,64013,5,1048693575,519393737,361660633,569562781,125590622,24576271,3,3904,128009,64013,3,207293918,50826848,31843046,861328,7,1024,1289,1293,656,3869,997,998,3,78698205,23308390,80099751,8273,1,89,1,23483872,6553669,6,11072,38425,19229,12830,32032,6439,7,99088000,7918092,23496913,45547030,32079709,39709542,20702567,8704,1,89,6,102943820,2958293,495054297,162930789,126876774,124673511,12800,2,71,89,2,9308633,561503965,172039173,6,255168,256013,64016,192022,384029,192039,6,6281607,92197513,167671562,7204245,293334233,19261664,10245,1,93,7,30517760,138979143,39051213,54807504,26253017,135484704,60125351,10251,2,71,93,4,329944839,189734281,272354190,118471317,344064080,7,410944,512009,832017,576025,960029,384037,384038,7,28684608,229974727,196379085,48559887,310792729,16459614,36022054,331777027,7,190272,256013,448020,912022,96030,432038,384039,7,143943820,67476244,165605525,215259158,784563741,9967782,269287207,663553032,7,337728,1088012,896021,1824022,192032,864038,768039,5,356351367,58075669,204269654,252142489,94335845,114690312,6,163904,320017,128022,192025,64029,128039,6,415549703,160681813,88734550,91266014,310358565,79352103,28673160,5,42048,64021,32022,64025,32039,1,268385945,24578306,3,3904,128009,64017,5,55770897,113502804,783046877,377952608,14946023,24576274,3,3904,128009,64017,6,144485969,144118489,188375005,278882981,3545894,422543335,8275,1,96,3,36663321,293421981,140396261,8323,2,71,93,4,79656785,91795357,18298848,130322215,172034311,6,255168,256013,64016,192022,384029,192039,5,9060495,64567641,211391709,719133157,354455655,393216084,7,351296,192017,1088025,768029,2240032,512038,320039,1,15247463,34406485,7,41536,51209,38416,25621,153625,38437,38438,1,173323289,0,0,8,74982745,2972776037,379577959,1178195805,3590256678,454707239,4670949735,926538215,2,52887552,243431809,8,1334285913,13043271264,3517699686,2003449447,8308664160,16793393189,22669350,397162983,3,1086196672,45308674,18854721,8,3071513061,361825625,20295738969,10730067550,9684743776,10276567072,4086364197,2357156327,4,97888128,62041667,111702465,205487876,9,1566925285,15250707801,7453263449,16508843616,2610820711,8280688477,3845838880,5118330917,886102375,3,78633152,62822721,209700484,8,1151345113,13528732133,789431377,18696541790,5523461728,6075696997,5463357286,2854599143,2,63466496,563521,15,42406867421,582115814,11739550183,7408599897,206345297,1206518880,1064125541,5136094567,2440611225,5627332007,24689313373,1475372646,3291711079,4034857319,1128638951,4,96188293,285222912,31000321,253932868,12,2701042137,6144201191,3050067296,6184371559,22978438745,12234421856,301332071,3082901349,11379324830,29481220005,1956649318,719563239,2,53587584,473884868,11,20876849637,1608365415,34165352025,408110685,5474338406,2111764317,15612151648,460875685,392357799,1358006310,2482620903,3,272790528,116709506,128355457,17,4453306833,1497776601,665289191,8405017369,1733833511,1675052113,4898976864,3547042919,5084800601,9416013415,17415546720,2489972582,1587308454,7564486688,6028998693,7004125543,6102125031,1,150424193,17,749760998,1103848230,773514023,1227510865,980112485,1865516390,217253223,16036750937,2373318237,1146267238,256308839,8614299488,4574308389,12007462,7491983717,16904599911,4984674791,2,126230272,113315140,11,1297864025,5182891609,14787241575,3889735517,15910074206,5630998368,1264605086,6412458016,6162172263,2088114599,14983817703,3,40148803,179568129,8476100,6,6897677918,658228838,3669395293,9535416160,22035240997,1079982567,3,10585282,200929729,263286468,18,34427341,4757680598,5943185885,8147173861,1048978205,2996790055,4599063577,2286285861,31171665,1565738077,4884932005,10620409433,7270458973,2171184742,20825941607,6511908704,14597237095,17098656231,3,10987522,67799169,71394756,14,6703101273,9320547751,5673428569,3595126368,2532525670,26608830055,12697057117,322709350,2771658599,11443873701,567900070,3434883104,4854274407,7355140583,3,96320512,40148419,50909569,12,2178916829,1325449694,9891475941,2781090912,13443077266,1093145959,1556678233,26871105118,4501817181,1707157536,3410552871,5679831527,3,58270848,57396866,269060100]
private theorem ok_18 : checkLeafNats false 21658 G_44 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,0,0,18,192001,6,18496,32008,32024,32027,32032,64033,131,1,91,516,4,64,153,159,160,133,1,96,134,3,90,95,96,142,1,95,384026,4,3904,192007,128009,64017,128009,5,6976,32007,32022,32024,64033,48073,6,1024,16009,8024,8027,8032,16033,384108,3,3904,128009,64021,1920012,7,169152,192007,64012,256021,768031,192032,768033,178,2,71,90,384018,3,32704,64008,64017,384036,3,32704,64008,64021,242,1,90,384090,3,3904,128009,64017,384044,4,3904,192007,128009,64021,233,2,88,97,22,3424325654,19604857307,20164125151,2893107681,11316933206,1269531224,261792534,1529246497,18047185871,1585763291,6787765336,11753415777,2086438230,11122062745,7248831904,4801857051,1946957344,3860653791,4063397601,8946661345,2174232608,13787932705,0,48,24577152,3,3904,128009,64021,4,98572554,427679445,312055704,511493857,24578304,3,3904,128009,64017,4,107205649,123808664,211433375,223131937,8192257,4,1856,64007,64009,64023,5,171108488,613158799,2171991,183210843,612970849,8705,1,89,7,111253504,357522505,68796817,67451797,442108567,94463128,317622369,24577025,3,3904,128009,64021,7,290210240,712169799,496594129,475998616,173437849,205188955,522315617,12801,2,71,89,3,917000079,55961368,222682203,9346,2,88,97,6,316487759,155798801,495016408,108616859,77700447,724860577,8192131,4,1856,64007,64009,64023,3,151915656,53251859,19629528,8707,1,90,7,99532672,155812361,181527308,165947473,198388887,590556248,166888090,24577027,4,3904,128009,64017,192024,1,498680161,24578051,3,3904,128009,64017,7,193756480,612492295,160134037,644687191,432338072,611497568,216439329,12803,2,71,90,3,239740872,706078547,38054944,9220,2,88,97,7,75420864,35247624,390938005,237679576,41994777,102603355,747058016,8199172,5,6976,32007,32022,32024,64033,7,57086080,164185735,173238732,62508049,39268823,39609376,480544353,1638469,2,2752,12823,4,270260617,362502410,37962065,401015770,24576070,5,3904,128009,64021,192026,192032,4,45450252,433599251,30417685,170521761,24577159,5,3904,128009,64021,192026,192032,4,94207948,41360533,52445791,424750177,24577160,3,32704,64008,64021,5,80504915,132011989,14204824,224963103,591632032,12295173,6,18496,32008,32024,32027,32032,64033,7,71857344,221555208,147058444,40098961,209707288,370233049,352570655,12289161,6,18496,32008,32024,32027,32032,64033,1,50837336,24576073,3,32704,64008,64017,7,89510528,237228167,225629448,448453143,185073624,437634912,127567969,4096137,3,2496,32008,32033,4,265340559,416379096,363445211,280861601,8266,1,90,4,169675352,34874906,48188059,71247329,3072267,6,1024,16009,8024,8027,8032,16033,3,212046095,16682641,209918049,3074316,6,1024,16009,8024,8027,8032,16033,5,1193169,329752472,87622810,398827419,470655905,3073165,6,1024,16009,8024,8027,8032,16033,7,115001152,420018119,18782805,383001624,652060441,439074011,837265441,8192270,5,6976,32007,32022,32024,64033,1,119125585,8455,1,90,6,117593856,162102920,134983756,8236945,84551128,33122842,8456,2,71,90,7,116231680,213925128,103112401,93768406,20678747,182826976,164303649,12811,1,96,4,129808407,218904280,168499995,603884192,8327,1,89,7,95354304,48747911,337666511,2339349,58062935,117145307,417756832,24578312,3,32704,64008,64017,3,24482005,105673375,50429984,24576079,3,32704,64008,64021,7,68347456,472806535,91293201,623186839,217928152,403102363,371226593,4096271,4,2496,32008,32024,32033,4,226608536,17598361,74553632,379355489,10255,1,96,7,80848320,103139016,252960341,301270744,1065055,646764448,616858145,24576077,3,3904,128009,64017,7,149745408,194359559,610593809,799740696,297943707,58834655,924934049,8454,4,88,89,91,97,1,53445280,8718,1,96,4,137285065,76816661,113922847,289015072,8328,2,71,89,1,32585048,9221,4,88,89,91,97,6,158944647,856200,330016143,313074843,49651872,309599137,8192068,4,1856,64007,64009,64023,3,5626952,186426259,479378784,24576076,3,3904,128009,64021,7,53723136,751196359,844690505,1010764,48579541,508812633,755160288,10245,3,89,91,97,7,22921856,196120967,74394508,21102545,21405975,717354848,512351329,8336,3,89,91,97,2,220835727,377581217,8193168,5,1856,64009,64023,64027,64032,1,4392536,15367,3,90,95,96,1,160660490,73728145,7,68928,192007,256012,64017,192025,576032,384033,6,179633673,241441169,150747288,533305371,8423967,265133089,9233,3,90,95,96,1,15308297,5,419550507041,1952375862049,32010747106721,277425868895777,331277739280481,0,8,11355718241,810218459,5234046293,30462379352,28937135457,9182295584,3651758047,18189150177,0,6,9004577873,16092140632,24040051809,29664658968,14291379873,15681198047,0,14,11274773065,2245542488,14905258593,120599409303,2732049175,10481664792,9776501845,4880376920,17423283553,1479910871,36325029336,41877005848,27425539745,35459155935,0,12,9901478473,16958419553,46702011018,6232298136,3602629720,31620011105,546030933,227272216,1563297306,27424146977,5685536735,6973954145,0,15,13445710305,11379020361,368550538,7462769441,37401265103,53763154904,6741705816,7634400353,11478484309,27960575512,267240986,3056657947,28178916897,5713704609,9042065375,0,18,2886250963,20569084424,14692971027,30344155672,62222168609,4452631329,116563444691,36818375648,18203378904,6077543643,6054864344,22033364504,13464147488,25964643873,1902368481,8118605791,97466337,47907289121,0,11,33092137569,5753087064,3238204513,2177779103,2065679777,2945017368,60770985499,23387956767,22678320673,14519084767,65218496225,0,15,11265241673,26382815897,41189840088,1998628181,23232197976,17823872352,23019804001,30381073816,24056055328,24727844385,1954375257,18881439393,12655642337,12748781535,10939713505,0,12,5699937231,7570216017,45112820952,1561732440,12713600353,6281758102,9413469601,41394382367,20225750560,2661582369,4066936539,36292360225,0,15,1603272737,3124842963,11206255064,5855658464,19839893985,16315179539,8432722904,26253767649,18552690008,8821933409,11229459862,37607392800,7411455521,16143624161,8479107105,0,16,1613087305,11579765336,33380561546,11579277978,12389147425,76568839119,15560897624,10059293793,8274199958,34082031009,237610520,13625464347,3850532506,8437335777,167589855,36501280801,0,7,5100527649,285639457,15344469400,7732700696,3146892831,3940255265,36089128929,0,17,118951969,41828569551,5523608024,24372658657,9723974419,26753405729,8735663064,1764299872,17396720856,13970277729,9931421078,17054823967,2743432923,2998941664,27678025697,35621963809,35389524065,0,16,10322735131,13116469723,17359102537,5599617617,13955945249,20643472474,15246021723,17721177185,5144245595,7560283674,25854600731,2711459360,2899044001,2503493343,60275549921,3934533599,0,16,18605978081,9626010401,92539073747,10612122840,83771651296,1389028693,12280743256,8310715737,5976995168,48928494945,22071350680,13165278751,51201771040,6281758687,76067760160,133161506849,0]
private theorem ok_19 : checkLeafNats false 21658 G_45 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,0,3,99049765578403993404653,1802840658812761230390,1803886636053082709040,19,768001,5,68288,128008,64020,192030,192032,131,1,91,516,4,64,153,159,160,133,1,96,134,3,93,95,97,142,1,95,384108,3,3904,128009,64021,192050,5,2496,96008,32012,32017,96030,384018,3,32704,64008,64017,384036,3,32704,64008,64021,512009,6,22208,64020,128022,192030,64032,128034,768073,5,10688,256009,64020,192030,192032,384090,3,3904,128009,64017,256026,5,9664,64017,64022,64030,64034,896044,7,41664,64021,64022,192030,128031,64033,256034,233,1,94,166,1,97,128052,4,2496,32008,32025,32034,242,1,90,22,1244434464,3784704543,2270921289,860414545,12486926930,6241981024,9354515042,12170634207,1691038814,1036862815,4803409248,4425844066,4416538006,4223677854,141878751,4832401248,9688721312,12267280290,2660911074,5472847904,18183870498,5893654626,1,69366400,45,24577152,3,3904,128009,64021,4,188089365,481469081,636983326,497702050,24578304,3,3904,128009,64017,4,169829322,674582609,1156711902,23005025,24576257,6,22592,64009,32017,96023,96030,96034,5,897758223,352483031,252219867,532149088,87430049,8705,1,89,7,34339264,35547464,67087441,44834005,349877085,327172318,81480802,24577025,3,3904,128009,64021,7,214607616,100598732,252799252,165902170,1099969435,568303581,698059938,8196609,4,2496,32008,32025,32034,3,705477327,45501725,379557344,9346,1,94,6,501414098,55085780,169741341,753244638,302984800,560602530,24576131,6,22592,64009,32017,96023,96030,96034,6,74645130,8560780,2291409,154201305,375040032,138522849,8707,1,90,7,29152128,166483720,367935377,268472405,66490967,346192989,180367009,9219,3,90,94,95,2,128874133,82301538,24578051,3,3904,128009,64017,7,26888,1735461844,1750774741,79019485,284847902,86766176,181205154,12292611,5,2496,96008,32012,32017,96030,5,761262739,116315671,472833502,283302304,291201314,9220,1,94,7,663682313,83338700,307718420,521359061,441618267,376871773,150648160,32775172,6,22208,64020,128022,192030,64032,128034,2,79358559,144220514,1638469,2,2752,12823,6,135334025,63720401,352796953,577371,225397344,447361249,49159173,5,68288,128008,64020,192030,192032,7,74837760,221215433,72922508,52754708,256584154,203132702,62819426,49153158,5,68288,128008,64020,192030,192032,4,157339983,192833629,20385246,251637728,24576070,3,32704,64008,64017,7,488780040,247038225,627716820,637378517,213972119,43102810,419980894,32768134,7,4288,128008,64020,128029,64030,64032,128034,2,95451423,245546592,49152263,5,10688,256009,64020,192030,192032,5,605718025,169078549,60467673,224095326,11155104,49154312,5,10688,256009,64020,192030,192032,6,1162467087,159290455,739691165,600050974,552726432,155256674,49153161,5,10688,256009,64020,192030,192032,3,87945047,126478557,24324770,8458,1,90,7,72995392,331629833,256891532,261094996,383392928,525855841,151754210,12288267,5,2496,96008,32012,32017,96030,7,79081352,9776396,496159700,713798549,413473563,171047006,17922143,12807,1,96,5,93440729,78343517,522160606,423244896,31957090,8330,1,89,7,114954432,138122313,65736593,82905493,152804762,75463519,180642336,24578315,3,32704,64008,64017,6,163424136,98068943,232270615,171102558,322726240,116669922,24576076,3,32704,64008,64021,7,137917568,211202824,189930580,194549655,88937114,150541534,218845408,4096268,3,2496,32008,32030,2,104484633,373446494,10252,1,96,5,395037384,154584019,16511895,162219168,10273314,24576073,3,3904,128009,64017,7,396653832,120128204,808968660,692593301,53328470,113531037,15983074,8461,3,90,94,96,1,57550304,8192139,4,2496,32008,32025,32034,5,382215887,7455383,203677598,331867040,122562402,9221,3,90,94,96,6,70424844,91581711,164034321,33962591,307049696,193519074,24576072,3,3904,128009,64021,7,530153801,395734548,554782677,447292953,303581087,562171936,307667106,10245,1,93,4,90181265,36285785,14139741,133295266,8270,3,90,93,95,2,86207709,314927710,8334,1,93,1,56297295,32768143,7,27712,64017,128025,64029,64031,192032,128034,2,117356767,193734048,9231,3,93,95,97,5,162065481,145432657,332540575,277156000,15099746,49153040,5,10688,256009,64020,192030,192032,7,162862336,282805000,1323328911,92758677,353536086,192956576,198625250,9227,1,97,5,28477385,63818833,102489305,556281504,134199458,32772624,7,4288,128008,64020,128029,64030,64032,128034,2,261532897,443888930,12817,1,91,1,328882334,32768274,6,22208,64020,128022,192030,64032,128034,1,848930,0,0,8,21928116830,49115628190,20310877534,3843011938,32425561,11406243743,23514728352,4893984674,2,128806017,848337088,5,2381497425,599836575,35699627936,31007348768,5273536610,0,13,2297242205,9835029086,2370315020,14560838626,133837913,1070986336,1859208418,20999370201,2095957918,11416283040,1581037665,5482100834,1880320162,1,291202882,11,1742307913,8888177246,4296254114,1624921429,1327826402,7587018334,11217467294,3529095074,7403042783,12445575200,2356168802,1,42930178,14,10042675785,28085441098,4222476887,4843721310,660918882,16640520862,9612030626,9549522001,2033026135,10431939678,1611281762,753207202,10826418146,6321080418,1,70179393,14,2303603490,12945695695,27896329184,8554103778,1392293215,20349531616,3063444962,409061024,2156246752,6296827806,9222592415,1285789600,3176151073,10657466466,2,230253313,137922752,9,5649597073,26272524,33359889378,5719082585,3496306402,38884747166,27354724256,454887391,1800853602,0,19,773849122,19179590217,8610169437,17247597150,3385758498,5086709026,11131839838,758510944,9395856857,1635477081,9193309789,14731458402,2961430431,38297544608,8007428064,1344628706,43166083104,12819224610,18540718242,0,10,19162505817,37419332190,1158296657,2105312610,14131177054,1151997536,8850761632,15225952288,5468227618,5561669794,2,141217665,259945152,16,4483433033,1015087705,1788617309,15327289950,5528818658,1819239774,6605166169,939124318,721688418,35344615328,6948157346,353097697,22852405280,17386469410,212899937,10483771554,1,104843457,16,11589104222,1226420887,3198861977,4404503319,10548675535,19627017305,1956852832,18183788002,26628568670,298825567,2838054753,16014612382,3161012128,13107328930,2473199584,12528191650,3,101140097,285158592,181678722,5,15678554718,7976777054,1152919454,7173547938,4673026081,1,376258240,12,3492160094,15671966,27638285408,3222512990,1196012898,6465140313,6761039458,2963486623,19261441954,12113655776,26013775905,8277743778,3,143109825,117141184,112418690,20,5075907087,22025531936,1231921954,50833208271,10766959571,1101874135,7150920673,5267805271,671495262,21002949858,876783009,4764669538,3070805723,6620100511,42334112,3644016607,5404645409,12073998370,15859894369,18293819490,2,209358848,81223170,17,8370905673,13362725465,21640536670,28956447968,1202992478,2548430178,5331015257,6409139810,21827135390,16970487711,24077014944,661075874,8829757408,6194341920,27964373025,14185842722,4705425570,2,83738112,223810946]
private theorem ok_20 : checkLeafNats false 21658 G_47 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,0,2,1809610890079772740752,101972744525364822588554,20,192001,6,18496,32008,32030,32032,32034,32035,131,3,97,98,99,516,4,64,153,159,160,133,1,96,1920006,7,68928,256012,64017,384031,576032,192033,384034,142,1,95,384108,3,3904,128009,64021,768012,7,51904,128009,64021,96025,288031,96032,192035,192050,5,2496,96008,32012,32017,96030,384018,3,32704,64008,64017,384036,3,32704,64008,64021,128009,4,6976,32022,32030,32035,48073,6,1024,16009,8030,8032,8034,8035,384090,3,3904,128009,64017,1920026,7,63168,128012,320017,384030,384031,192033,576035,1920044,7,63168,128012,320021,384030,384031,192033,576035,233,1,94,166,1,97,384052,6,2496,96008,32012,32021,96025,96035,153,1,99,21,30396447,9730650655,3888296529,3848151650,5563970335,336233248,3424412451,5753513058,1168803157,1178686814,1301456223,1592403296,1170315166,7732205471,12190726048,14296369059,7087540193,13444843491,3968170017,78800995,6868773027,1,89354496,46,24577152,3,3904,128009,64021,3,309481301,19398361,454529438,24578304,3,3904,128009,64017,4,112626313,636243089,961169886,127018594,9830657,6,7616,25609,25612,38423,38430,38435,6,310284424,654253583,278512471,446128928,32091554,13232035,8705,1,89,6,53142668,456156047,254975507,295922647,223161305,533136994,24577025,3,3904,128009,64021,7,221397696,992478984,453779153,386025495,77595870,206339938,143116195,24580609,6,2496,96008,32012,32021,96025,96035,3,375866767,237809824,421041059,9346,1,94,5,107516041,82685450,133626129,45393247,509576611,9830531,6,7616,25609,25612,38423,38430,38435,5,159489493,212016217,175520222,213967904,19817954,16384515,6,2496,32017,96023,32030,64033,32034,7,76266560,101705736,231262417,148155991,36091486,7714466,36520611,24577027,5,3904,128009,64017,192030,192033,5,125562901,60065049,76674142,169625440,86496739,24578051,3,3904,128009,64017,7,199246272,106292808,88488213,201752343,53264222,163686688,202729187,12292611,5,2496,96008,32012,32017,96030,5,969575699,205566359,275150366,138711840,179159843,9220,1,94,7,124428288,746883529,306247897,1060002078,630641568,616624674,479777123,1638469,2,2752,12823,7,53871040,199027720,46914124,66381205,141132185,54011999,111131618,12295173,6,18496,32008,32030,32032,32034,32035,7,10431936,227963404,222577941,27041303,221776670,12411681,381696098,12289158,6,18496,32008,32030,32032,32034,32035,3,23609888,188524834,14353699,24576070,3,32704,64008,64017,7,142151168,384745736,123497809,59616853,97021337,8202592,238242595,19660934,7,6848,51208,12817,76823,76832,38434,115235,2,18114274,131914531,16384071,6,2496,32017,96023,32030,64033,32034,2,190026385,160759006,3072264,6,1024,16009,8030,8032,8034,8035,5,504301321,329473118,186326047,110674080,341145058,3074313,6,1024,16009,8030,8032,8034,8035,5,643093199,780661783,711209440,6371426,485570595,3073162,6,1024,16009,8030,8032,8034,8035,6,32842825,317693962,59000151,597426393,775774942,209729059,16384267,6,2496,32017,96023,32030,64033,32034,7,107612096,9756873,177616588,28747989,81629407,18238944,319106531,12288268,5,2496,96008,32012,32017,96030,7,80339264,379516104,10439953,59068374,224631582,283266721,267056930,12808,1,96,4,241712969,8871065,141824542,183474144,8331,1,89,7,147761216,164714632,51950604,5263573,149818393,30265374,366993058,24578316,3,32704,64008,64017,2,38675669,129136921,24576077,3,32704,64008,64021,7,174854080,266072712,135854103,63498526,57799904,159952098,200374307,4096269,3,2496,32008,32030,5,65780425,187188126,111451872,70398626,20700643,10253,1,96,5,251781775,37881747,26620183,56275481,48269984,24576074,3,3904,128009,64017,7,134172032,384981128,195268241,25314902,12847008,80751330,55608099,19661070,7,6848,51208,12821,76823,115230,38432,76834,2,61817632,83627107,24576140,6,2496,96008,32012,32021,96025,96035,7,373184,205664776,76328273,118599637,146398998,217894112,196764194,19661829,7,6848,51208,12821,76823,115230,38432,76834,7,5752832,75336968,55291660,132940561,190752537,84184863,683348579,24576073,3,3904,128009,64021,7,32584384,684088265,335694613,823434649,353563807,341039840,750523939,10245,3,89,98,99,6,106290185,90887370,78838929,277062041,32608864,526645219,1228879,5,1088,1609,3217,4825,4834,5,280194899,254978078,142912672,63712737,344659426,8335,3,89,98,99,4,297457423,2854688,65756065,200080611,49153167,7,49472,128009,192023,64030,256032,256034,64035,2,74080672,117072802,24576144,7,19008,32012,32017,144025,48031,144032,96035,3,64407817,64512479,102457123,122881040,7,68928,256012,64017,384031,576032,192033,384034,3,144226207,62260960,355456803,3073041,6,1024,16009,8030,8032,8034,8035,7,102931200,952033736,703437260,376663569,672723222,938919648,239299043,9228,1,97,5,153281359,228128211,68772439,343366624,90116898,12818,3,97,98,99,2,505515870,46439394,12305,1,99,3,31320716,436718927,357596115,12307,1,97,2,2902860,372897491,0,0,12,67159728734,1811554969,30040916638,27239625699,1215317073,10912810082,3643942229,15841523038,32798349216,29636065187,25780324515,5463537891,2,217175680,114974977,6,252101603,2172740689,2288653731,20294666144,6581921763,28275546144,1,57724865,11,15660315230,25208885898,1657377548,8821699811,10614208094,6492567459,17349961696,16397203427,5237323810,3423504546,15997503715,2,65241920,290137601,7,8251384414,3475850581,15000065443,11084301918,637151134,10964744355,604346595,1,190476097,12,27488830026,26538607242,20507636382,5775275089,231625822,3850142819,8563717726,11759781474,3368359843,3172644835,396593184,15522085026,1,9555328,17,2492056096,8380990051,25391985615,31192433619,57176212448,1902978147,30962934995,3364734302,11548460515,7506314846,12171064930,12279838307,1681061790,5760862112,15934634018,8807180451,25722431715,2,60837824,94338177,10,32338043490,5152064268,725099477,2472313945,4103189603,1762809758,16195303331,8199550947,4781991970,14798686435,1,53223169,12,19496829513,11381154393,6367306338,3854579029,11077355106,7057631134,33193863072,10278254499,14065801184,27413616611,21577263136,16890996963,1,342888193,11,32555258462,10774205026,1881395874,1192404318,4489131427,11720009630,5938878367,23704164256,1603246115,16683956323,4900071651,1,179675648,10,9916011171,16311223507,23807026400,1811215710,5798151523,13481952862,16786392992,6530860963,26652874723,3001010403,2,171379072,58005761,17,37263680094,3468325514,1628705431,19941077657,13908841239,15844078563,2575971409,2164950103,3533252003,27841721950,5747476382,25372985251,8448522274,8815663203,18565310626,30558378147,5537880291,2,220433088,79938433,3,5438797406,23227807646,30677718947,0,14,3766379102,14905213593,8871535262,24919507936,5553079392,13058507987,8948819294,4441703843,21541369763,8816478176,1875744738,36370966499,6390278243,8699902115,2,145721024,58107585,17,12859830799,1347240727,57394463695,30009828307,15160595424,13331493982,13970814163,20427044064,4928017826,3116021663,1155659683,10154334179,11695110177,14733076515,13711374498,23612496035,4187572451,2,128157952,139747713,15,7054705225,1981575769,33265017438,29622629587,7577736419,1163924821,2818258272,4013135203,21096732249,10117998174,9149765536,7771920290,8122681251,4449732707,5278849187,1,130741952]
private theorem ok_21 : checkLeafNats false 21658 G_49 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,0,0,11,126655428510113941472468,1815326617398005763352,16514934531134314050684,5353554567960942683198,1793312975630355217653,55785366502078798136357,37889266945700722165174,36818839192735668710459,2619653419364712346664,122499170462290425357398,11216496088222953207257,23,768001,5,68288,128008,64020,192030,192032,131,2,71,98,2112004,7,245568,32012,32017,96031,576032,672035,192036,133,1,96,384006,6,15936,32012,32017,96022,96032,96035,142,1,95,384108,3,3904,128009,64021,192050,5,2496,96008,32012,32017,96030,384018,3,32704,64008,64017,384036,3,32704,64008,64021,4864009,7,144832,640007,320020,1024022,1728030,192032,256036,768073,5,10688,256009,64020,192030,192032,384090,3,3904,128009,64017,8832026,7,173376,1728007,128012,1856017,2304030,1536031,384036,8832044,7,190656,1728007,512012,1088021,2304030,1536031,384036,233,1,94,166,2,71,99,180,2,71,89,768114,6,10688,128008,128017,192023,192030,192035,230,1,99,1344120,7,50624,64009,160012,96017,288023,576030,96036,448012,7,26688,64009,32021,32022,96031,32032,32036,1536097,7,25664,320008,128021,192023,192029,576030,384034,21,1524699151,171896864,4530680273,1622119008,13879698063,10456351709,23562167263,16277623779,1311990877,6300337246,411374868,497530141,3175052640,3847284192,4706412002,1552189277,3110778722,3652306848,2557098018,2442299427,39778468,3,31028288,14152513,79660802,51,24577152,3,3904,128009,64021,4,150258453,380488921,387295326,46593252,24578304,3,3904,128009,64017,5,115164617,376763409,49534231,602594846,185436258,86016257,7,50624,64009,160012,96017,288023,576030,96036,6,401670536,1004369615,290389015,182215070,276061920,28151458,8705,1,89,7,37666185,32685964,40823381,338853341,249751520,142150050,10934115,24577025,3,3904,128009,64021,7,264233856,110065927,431501384,128561553,153432916,309161879,77949090,12801,2,71,89,3,387115727,43978592,59146978,9346,1,94,3,4026132,221832350,39270112,86016131,7,50624,64009,160012,96017,288023,576030,96036,7,192975559,301227528,91003852,120183827,93547541,144812055,333893086,49152515,6,10688,128008,128017,192023,192030,192035,4,137830287,457893331,268338583,59313507,122881027,7,63168,192007,128012,320017,1344030,384031,576035,2,83570005,111972633,24578051,3,3904,128009,64017,7,178774400,483909010,363199445,162580567,438147869,109256414,43161955,12292611,5,2496,96008,32012,32017,96030,5,521386131,27661141,173481625,171571296,35775139,9220,1,94,6,117986889,121206937,30122205,256526942,58586208,113761954,1638469,2,2752,12823,7,47654976,46032392,149700364,67964821,60471837,108511456,130720226,49159173,5,68288,128008,64020,192030,192032,7,37246592,203787977,260973324,658129,218289497,298786526,23229731,24576070,3,32704,64008,64017,7,26978880,1189995079,365660172,286080466,646817687,225781342,721595618,8326,2,71,93,6,59504583,74105743,9865684,106041117,90831328,9980900,49152263,5,10688,256009,64020,192030,192032,5,574250121,185585233,366162199,15061277,150156382,49154312,5,10688,256009,64020,192030,192032,6,115696455,122799176,714876431,16254995,412592791,882764192,49153161,5,10688,256009,64020,192030,192032,4,330453143,20730653,50803486,33373604,49152266,6,10688,128008,128017,192023,192030,192035,7,105993288,263511820,668561684,665054293,233502486,144685598,152419747,12288267,5,2496,96008,32012,32017,96030,7,94559744,736001224,135963346,93785878,153014238,713657056,92178594,12807,1,96,3,197136073,85402654,182871648,8330,1,89,7,143929408,114746568,69723660,21077780,54224086,234504733,241213474,24578315,3,32704,64008,64017,3,20735241,41711189,90514777,24576076,3,32704,64008,64021,7,131301568,615578440,196822868,44464087,6895325,247148190,49516195,4096268,3,2496,32008,32030,5,16818580,118899165,4251294,36619232,2516836,10252,1,96,4,218696222,91646879,439460384,803492,24576073,3,3904,128009,64017,7,124923776,421543879,381605841,155300052,291157975,73806366,120332834,98304269,7,25664,320008,128021,192023,192029,576030,384034,3,152277263,62715735,132690848,8331,2,71,89,6,26736652,36064079,47093393,6578391,178842137,1351972,98305029,7,25664,320008,128021,192023,192029,576030,384034,5,139046087,29580364,232730895,49440787,3970647,24576072,3,3904,128009,64021,7,32495104,278201993,179544010,363795029,166945241,265228192,154270244,10245,1,93,6,163651143,9044687,44482644,14493661,117655776,3258084,1228878,5,1088,1609,3217,4825,4834,6,266426639,59999508,77979741,228674654,538299488,58024098,8334,1,93,5,78355783,82365012,231628510,170226848,3975972,43008143,7,27328,16008,48012,64017,144025,240032,48036,2,39583369,138462367,49153040,5,10688,256009,64020,192030,192032,7,155817344,382149447,543651976,214342993,17230041,117736415,38151587,9227,2,71,99,3,5957066,10443541,33820324,8721,1,98,3,51959055,2591633,175800471,24583178,6,15936,32012,32017,96022,96032,96035,3,32307221,18652895,716068,9222,2,71,98,6,43588239,22935764,262093149,16477726,229782880,27077090,8456,1,94,7,30217088,751453065,305293458,331988694,892005790,688315360,98729764,8722,1,96,6,161272393,15216725,12076057,442396958,222235296,57357859,8723,2,71,93,1,61897365,311296274,7,144832,640007,320020,1024022,1728030,192032,256036,1,22258596,12816,2,71,93,2,55956320,41687716,8340,1,96,2,23947039,31234016,49152085,6,10688,128008,128017,192023,192030,192035,1,32763473,24577039,6,15936,32012,32017,96022,96032,96035,2,117429599,22737636,9238,1,95,1,1366884,0,0,5,6014403166,33400971934,864326752,16322331998,854812900,5,9360963,385896384,112651268,271390149,277093766,2,19795919454,1111877664,4,49814535,28736133,118099654,845447042,5,62202340,7382086302,5133374558,4231996512,20591154654,7,152974976,79825160,43814532,183032901,374786118,110408201,429856906,6,4418531998,3287541209,17630103134,894523300,3112978464,428005604,6,228975232,26476487,641338438,17425353,39717506,82720906,6,7572468318,7506715742,6201034206,12781991518,8833275742,486557924,4,36101504,668911622,260505353,867055106,11,1087525337,209469917,26044498464,1512264672,8165725408,2943833442,5171279257,2074572256,12119443294,1413785504,339511460,4,98477256,141895172,99051973,357196874,14,3605725653,11484557918,4915077775,13389865941,6667723748,13758043607,1237444068,12917057438,6041081759,22691575712,4555143136,1281673252,205306020,386074852,3,13796231,137489477,1061612362,9,6948803166,2302518622,5089207648,4516812249,12744689241,7742977629,510097311,11626002336,2459650080,3,211868805,836410950,307306186,2,1094309344,18399094688,4,9854920,368383046,159311618,315815690,9,1871122912,2697679331,5208138334,12006520281,3508803038,1351255902,6999828382,439883808,315181220,5,82976640,9553032,188035649,179634245,270792966,7,37495763550,6866887319,13509644958,15979369566,29574145120,35147535966,566794144,4,72057347,281237632,243348933,1559744518,3,3508507230,13893068382,6142715806,3,201598405,194318406,25609609,15,18386514399,36119167456,329728612,53821760158,31360848672,5552833631,17652737120,3161654756,5214606937,6677964382,1017247332,695388004,4917233568,3451926436,1082357924,6,24372608,194180040,53670209,129714181,301857798,287415306,5,8876753566,46060625,645534814,4375770718,1775479012,6,153615872,135949701,548393286,89466825,144617858,10972362,12,10640532062,3581174372,757011102,8280778080,9638422105,5075560030,2291295844,20314802080,2818926500,12268943392,2479740964,575117540,5,74606784,203483201,321742278,101488009,65596226]
private theorem ok_22 : checkLeafNats false 21658 G_51 L_22 = true := by decide +kernel
private def L_23 : List Nat := [1000000,0,0,0,8,142955008419371356832907,18917532788015396753066,45082947853572728997137,24136202629112653727203,1802114952666176873649,70417988480192617178269,1805824252503625202851,8435457864672061395989,18,192001,7,17856,16007,16020,32030,64032,16036,16037,4864003,7,132288,1152007,576020,384022,192030,832032,512036,516,4,64,153,159,160,133,1,96,896006,7,50496,64012,64017,64025,256031,320032,64036,142,1,95,384108,3,3904,128009,64021,768050,6,29376,192007,64012,64017,192036,192037,128018,2,11968,64015,128036,2,11968,64019,3328009,7,80704,128007,192020,1024022,1088030,64032,256037,768073,5,10688,256009,64020,192030,192032,384090,3,3904,128009,64017,2176026,6,35264,320007,448017,512030,512031,128037,6528044,7,117312,960007,256012,832021,1536030,1536031,384037,233,1,94,7296038,7,154176,1728007,1024012,448021,576022,960032,768036,180,2,71,89,19,704929828,4711162316,362463701,3051119071,4955156964,3104637728,619103012,8034894801,4077646802,14454596574,1542214743,7718012128,252163428,584054239,42296800,4098123236,4275656288,459937636,682416420,2,70228224,63263937,42,24577152,3,3904,128009,64021,4,91310154,310527509,86831519,46862245,24578304,3,3904,128009,64017,5,740760977,177713431,101643101,682021982,36343844,2949377,7,1472,6409,5132,2577,7703,15390,3877,6,1165852751,252954519,57466141,397623584,282982244,303039205,8705,1,89,6,57516615,126227087,56150483,230607257,259751968,80314724,24577025,3,3904,128009,64021,7,185834887,1895861460,1746945493,108880158,41450144,452200996,527562085,12801,2,71,89,4,168555983,287891101,36087776,4553700,9346,1,94,3,31305545,7030482,572040734,2949251,7,1472,6409,5132,2577,7703,15390,3877,7,53468544,96422097,127068949,120655069,341863582,66662948,100359077,188416515,7,120256,128012,256017,768023,64030,320036,128037,3,82543559,27982102,152214500,172033027,7,138304,128009,384012,256017,1536030,576031,192036,3,103467349,266667609,25506014,24578051,3,3904,128009,64017,7,177356736,261955541,344666909,540849758,534773728,15337508,52473381,49156611,6,29376,192007,64012,64017,192036,192037,6,99712076,419384787,123117525,179734809,232762592,61236133,9220,1,94,7,42514304,943221705,118629396,233044310,607231198,645040800,52973413,1638469,2,2752,12823,7,123064320,34471303,62292428,63147793,61200407,156406624,25433508,12295173,7,17856,16007,16020,32030,64032,16036,16037,6,24027271,105977866,51203660,53674645,180428062,13652197,8192070,2,11968,64015,7,89582464,192582279,281352524,862579411,441238676,453470302,9448804,8326,2,71,93,4,24608079,27408721,370862496,10428964,49152263,5,10688,256009,64020,192030,192032,6,724811081,216832533,630898718,342092575,155807840,251353380,49154312,5,10688,256009,64020,192030,192032,6,243312711,679454031,49731796,497168157,62346848,319383333,49153161,5,10688,256009,64020,192030,192032,2,134370583,187719389,188416266,7,120256,128012,256017,768023,64030,320036,128037,7,128757568,179384135,139997324,13409301,13889047,259434464,20763172,49152267,6,29376,192007,64012,64017,192036,192037,7,93299712,830253831,19932108,108612817,482795607,847105824,273483172,12807,1,96,2,338306846,98509472,8330,1,89,7,170746816,11390087,37627916,201582929,372736157,432214816,138707364,8194315,2,11968,64015,2,25506965,49239520,8192076,2,11968,64019,7,184222592,318986567,125217940,88668958,255195488,129841572,83690021,3277068,6,2624,12807,12830,12832,12836,12837,6,71363209,48926026,21046037,20383385,105952672,70912356,10252,1,96,2,73589407,105837792,24576073,3,3904,128009,64017,7,133920768,191231239,11443596,138003092,83530720,162212900,130269093,18432269,7,12608,16021,64029,80030,32032,48036,32037,4,93194767,83551261,173153824,10622884,8331,2,71,89,6,119680463,36838295,207938713,29586141,97523680,82938277,18433029,7,12608,16021,64029,80030,32032,48036,32037,4,43320140,11065169,41801687,91517337,24576072,3,3904,128009,64021,7,440468233,59298188,246198165,443252825,114677021,308814368,90471461,10245,1,93,4,50881685,11577950,66001248,5874341,344064078,7,339904,512009,832017,960025,1344029,768031,384036,7,3662464,2707273,150500628,137337431,85683614,470199328,83892388,8334,1,93,5,56468743,39249437,47404830,635620,15544933,147456143,7,75072,64012,256017,672025,288031,864032,192037,4,100616201,118433502,242843871,78463200,57345039,7,50496,64012,64017,64025,256031,320032,64036,4,54274846,163108703,23817248,8137573,49153040,5,10688,256009,64020,192030,192032,7,131925248,407452492,1431112911,71300821,23202966,1234269920,25007653,466945035,7,154176,1728007,1024012,448021,576022,960032,768036,4,55674206,4891551,161826336,68160165,21504529,7,4096,56009,32020,48029,24031,72032,48036,4,57324943,25041105,143680157,21226148,311297030,7,132288,1152007,576020,384022,192030,832032,512036,3,253588445,5197408,7486884,0,0,4,28608635486,13437473438,24898049630,394447141,6,215360640,149184066,240566851,88484100,135491781,446188161,6,3444585111,705947230,272467556,13478041504,16098175008,1465280805,3,194170374,509780546,343756292,5,2663145957,20313694814,2260948580,2430613342,4382525408,5,306265152,125104710,18919619,48785029,434564865,4,11769250398,56803415646,363542437,10269247520,6,320826048,170770434,96267075,38750788,51621189,31743809,7,1095894368,6748468702,9057105502,2864342878,7513839524,5050992676,750852389,3,222020800,368842181,494556481,19,3352449056,2517926351,27784294880,1314038244,8376214287,275657504,2315633444,173913045,1276027871,2589680613,594691173,3840652576,454673701,1670624612,2447619488,1493206495,2834724896,11921176612,488896805,1,114633926,12,7223058901,7702536671,1387602405,11433206366,2075226917,22502437845,4949005413,25515005854,13425002464,4847335396,15166036000,6080805,2,68686594,342436356,9,16602112606,627594009,1106961757,29525344,17848112729,4797179492,6722340896,272119844,16853349,6,15194630,233658114,53507523,160044868,33519429,172767105,6,13524681310,1891771492,9923708510,5162616670,21131843488,410011941,5,65875712,158822150,64115523,65169028,43568449,13,11026833871,5306806737,21333295584,16247239321,3210376159,294684249,6717491038,5658998688,131123109,1091303392,9903368224,2568067108,183580965,5,2553600,78142982,150643586,28089539,195066948,11,19563463136,14027326046,141927191,5275186144,4765397989,1410925653,7983006816,3357205977,637396453,7966418980,2598045989,6,52325127,336726272,821983046,13445123,110272004,358752965,3,11547625374,5178087328,1988446244,4,35152514,25690051,214566149,60644097,15,19584512463,29533712864,1281614309,3928777502,5966365472,2652594980,3431568335,1780089829,17491367008,1001817573,3797341790,9294436256,15652550624,13680031780,2479495461,5,15642055,740736710,134514946,145744260,325457093,14,876945871,7139348960,587944741,11501241295,1893712977,5999596638,2049356901,3493918048,6981527006,5734340446,178132836,112646052,4493801504,395155749,5,200971968,11801859,111698628,116514309,212594241,14,7424303584,1164878308,3905307225,576090912,32558032096,145565022,886961509,7394018905,16398132830,10067642270,8862181280,1905678244,858163173,4277901348,3,239396672,170267910,2989508]
private theorem ok_23 : checkLeafNats false 21658 G_53 L_23 = true := by decide +kernel
private def L_24 : List Nat := [1000000,0,42601,0,9,149371805303759067053148,35787577300638968241401,1814636652971894383893,59445553244314073824430,65448197378078780560480,78322038361900546311531,28274455200300162608495,115662707066634689397778,118690783341671753354256,18,3840001,7,359872,896007,192020,512029,704030,960032,128036,4864003,7,132288,1152007,576020,384022,192030,832032,512036,516,4,64,153,159,160,133,1,96,460806,7,29376,64012,25617,38422,38431,153632,38437,142,1,95,384108,3,3904,128009,64021,7296050,7,302016,4032007,256012,640017,2304023,192030,576036,128018,2,11968,64015,128036,2,11968,64019,768009,6,10688,384007,256009,64020,192030,192032,768073,5,10688,256009,64020,192030,192032,384090,3,3904,128009,64017,384026,4,3904,192007,128009,64017,384044,4,3904,192007,128009,64021,233,1,94,7296038,7,154176,1728007,1024012,448021,576022,960032,768036,180,2,71,89,21,914907173,1291653593,212709861,3462623840,6593954775,895771613,1850618846,7518426085,2694886494,3592504416,6472656101,4082804183,365393373,12290770526,20947674720,1531176804,1852634981,4503271333,10444613600,3356538912,58972453,1,79245504,44,24577152,3,3904,128009,64021,3,68111049,167328778,66465045,24578304,3,3904,128009,64017,5,388580497,370128663,162419357,61752094,100907429,8192257,4,1856,64007,64009,64023,7,1546135951,106229907,79055573,257693271,160466909,478968478,22284452,8705,1,89,6,13144327,46696460,406540303,356353369,426036704,79404133,24577025,3,3904,128009,64021,7,216090816,1231809807,490099219,312586199,228901149,399463902,16445412,12801,2,71,89,5,160502159,184798877,27109152,23966372,5214309,9346,1,94,6,285735687,313058121,55976145,38622738,52211677,60235614,8192131,4,1856,64007,64009,64023,7,51214784,527802257,481865557,100206615,563036701,394627486,39999332,466944515,7,302016,384007,256012,640017,2304023,192030,576036,4,201507852,182175191,12591902,128629029,172033027,7,138304,128009,384012,256017,1536030,576031,192036,2,327123609,4346021,24578051,3,3904,128009,64017,7,92410112,122301639,148793941,80079965,552786590,397319903,563014688,466948611,7,302016,4032007,256012,640017,2304023,192030,576036,4,103791175,185155285,71714910,536971104,9220,1,94,6,674399945,184876242,1018137758,24545567,964927072,62383397,1638469,2,2752,12823,7,95684160,243945551,6305489,100411221,145193501,70791646,26665700,245767173,7,359872,896007,192020,512029,704030,960032,128036,5,11324551,134211721,115578186,82179289,104048478,8192070,2,11968,64015,7,96758848,74456007,1160009935,742555667,726663390,290316063,35542948,8326,2,71,93,6,21804111,56977425,63373593,33433437,463576544,5528101,49152263,5,10688,256009,64020,192030,192032,5,821089225,194666517,459100958,11731616,208592357,49154312,5,10688,256009,64020,192030,192032,6,1416316551,76741769,87978641,201697433,1039075997,30013920,49153161,5,10688,256009,64020,192030,192032,3,299484119,317011038,94640288,466944266,7,302016,384007,256012,640017,2304023,192030,576036,7,118050688,3888076,334313167,378560467,95715230,68874527,74251429,466944267,7,302016,4032007,256012,640017,2304023,192030,576036,7,101258240,464760711,48041999,51284436,477045015,879584544,147872740,12807,1,96,3,90939145,326583198,98454752,8330,1,89,7,185384832,274883219,165650644,261936477,12402590,286226848,104520997,8194315,2,11968,64015,4,52348935,2020949,66925343,114712992,8192076,2,11968,64019,7,158108672,320520455,37564692,91561693,148836638,266209312,70368932,24576268,6,16192,224007,96019,128029,128030,32036,7,20269824,133849999,5721169,59889365,227673629,182968287,20112549,10252,1,96,3,32508255,342631328,26217125,24576073,3,3904,128009,64017,7,145353536,412426311,351528788,20295574,177499998,75371488,53938788,24576269,6,16192,32007,96019,128029,128030,32036,4,88731983,82115037,171333344,43680228,8331,2,71,89,7,35121479,548695119,100433813,229651351,14338585,250457440,23608612,24577029,6,16192,32007,96019,128029,128030,32036,4,242385223,161424908,57012245,105861591,8192068,4,1856,64007,64009,64023,3,184472775,46067658,175754014,24576072,3,3904,128009,64021,6,740450311,940038665,340905045,705828953,457267102,1004286432,10245,1,93,6,183198343,114257673,88535114,86224917,64422745,89408926,1228878,6,1472,1609,3217,3225,3229,1637,7,13081024,28383239,137188756,76636253,155404190,511671776,49144356,8334,1,93,4,321761103,16891159,14824669,8336549,24577166,6,33728,32009,128029,64030,64032,32037,3,33176775,152399,33880855,8335,4,71,89,93,95,2,409658633,65042847,29492239,7,29376,64012,25617,38422,38431,153632,38437,2,111848073,54595551,49153040,5,10688,256009,64020,192030,192032,7,135357312,301452423,445456204,523907279,355515217,70844761,1351594912,466945035,7,154176,1728007,1024012,448021,576022,960032,768036,2,186782087,57527505,49152529,6,25024,64020,128029,64030,64032,128037,3,25798615,56034141,31622885,311297030,7,132288,1152007,576020,384022,192030,832032,512036,6,15716871,48619351,483945181,94091422,135343584,5611684,0,0,6,14815465952,5306831454,958100133,1612141664,52279424606,3580147616,5,289621633,477963138,10725251,1067110020,456421381,2,14493046688,8234428448,4,356802816,344420546,230259012,476239878,5,3957601751,2122081758,4047681374,3656161125,2751252512,5,131600192,65694983,80999299,166126213,118846982,5,2343932389,7699657310,5211239070,56058996318,4057176096,4,74103424,221253826,899584644,623296709,9,7047688798,3318502046,3562673246,241681509,23603865054,41803163104,470427230,7708473189,3099351072,5,427091264,63392129,95939714,151459587,331340613,19,850849824,6588092879,4078608855,30137844185,21361213925,71975717,46622524384,148735197,1351529701,10290419037,4043048286,20787647840,12331816549,26904577888,4089845663,26416813984,27992958944,1394812964,2289875301,1,62030342,14,5517963733,25002148320,40203457118,3698172517,21170025429,9835863,18864510368,11666920921,2985469534,4332627870,36834203552,3811805093,50891896864,12881958949,3,54056512,151987714,70716038,7,9838126553,12854560349,2391926373,2259019621,2862905248,6715553701,1938827301,5,80902337,329866434,84780804,219863429,353477318,4,4188558821,5056243294,1254438496,1013954592,4,44220098,163531139,328152772,93492101,15,4573090252,711975391,15905612256,6865732069,2097849100,645284821,5048956247,1601922405,6652265888,395839077,4734617502,17835149216,749778853,2403420127,754104352,3,92894536,10105985,194332934,10,22362886624,46649803744,7388726366,10907829536,5639316965,25471555166,811538021,362866533,4006913952,6780610597,6,146750464,340156737,163940674,547093059,61146245,428662214,2,2737198565,3770722206,3,207240641,9694914,38651142,15,2961873,1662165471,25622151648,12882452965,16641905438,30121448224,1663439653,22805005408,1952613605,71193949,6900536926,15124686752,1534457824,7240402981,970189157,4,65513160,167435713,72314243,306617798,7,301416921,11260420576,2742548062,1097160613,7806691360,4128040997,275462501,4,175636608,248169729,1074115,5263172,12,26604982752,1922040293,12832461406,20006966496,1391502688,4448716254,6723987033,1602037341,20483728990,402691933,6155569184,6527236133,4,82804544,143353730,207536067,96313925]
private theorem ok_24 : checkLeafNats false 21658 G_54 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,0,0,8485,8,114016120429381362443268,1815509313628816069705,1787264884904176438605,149359307288598786354215,58242999922837858106455,58863400795883860202776,46232332067082754720831,112097695776559352673315,18,64001,3,6976,32022,32031,131,1,91,15364,5,1856,7687,2569,2572,7712,256006,5,8256,64012,64022,64027,64032,128009,6,2112,96007,32009,32018,32030,32032,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384044,4,3904,192007,128009,64021,128073,6,2112,32007,32009,32018,32030,32032,480050,7,14016,144007,64012,64017,96024,48027,144031,128036,2,11968,64019,128018,2,11968,64015,96010,6,6208,24007,32009,16017,24022,24024,384012,5,10688,384007,256009,64012,192032,384026,4,3904,192007,128009,64017,233,1,94,133,2,71,96,197,1,96,25,2800766988,3519496209,704831507,433700886,1416962072,4269236256,11513528789,5587173848,3197866577,2544325206,620937819,37929745,3436954389,5152764703,3130426144,3053311061,3045381208,3735778648,2049426783,7893792096,4170806680,7876965918,17829517216,9627719647,595081248,3,24316416,34842113,49570178,42,24577152,3,3904,128009,64021,2,116983774,418115104,24578304,3,3904,128009,64017,2,388349777,502742942,24576257,5,10688,192007,256009,64012,192031,7,2313024,472017681,763327827,68810328,92051611,788952415,140778016,254465,6,1991,265,3210,268,2015,2016,5,19335756,931260879,366919955,18868440,280867424,24577025,3,3904,128009,64021,7,242455680,373223303,494044241,139066517,70053720,291881307,366026975,258561,6,3975,265,3210,268,2015,2016,3,189606991,60216470,72820383,9346,1,94,5,214713223,473812297,75058142,187545503,34753760,24576067,5,10688,192007,256009,64012,192031,7,12563584,758241415,655166345,51835857,89650770,743725206,244541024,8707,1,95,7,160205440,627547591,1042604361,329724369,437376341,354945631,73872416,9219,1,94,7,502621767,558078354,164426901,113617366,11624920,224796254,325768416,8199171,6,2112,96007,32009,32018,32030,32032,4,31542087,88326991,18543953,369485910,254084,6,1991,265,3210,268,2015,2016,7,144094976,60222601,403791249,314194773,33980950,72978456,32973664,9216260,7,2944,8009,16012,32017,48024,48031,24032,7,115593472,17961365,241390998,116065688,146600859,220724062,351000544,16391172,5,8256,64012,64022,64027,64032,1,327475594,4097157,3,6976,32022,32031,4,36905871,242316753,230775766,234465888,4098310,3,6976,32022,32031,2,11625750,98766176,8193159,5,10048,32009,32027,32031,32032,1,34758358,8192069,2,11968,64015,7,163235264,399088903,192193996,38023185,146124952,87715486,490728991,40960262,6,27712,192007,64021,192027,128030,192031,5,65228881,201251736,9014939,3149022,204980640,30720264,7,14016,144007,64012,64017,96024,48027,144031,7,47617216,1184107783,552870796,97592017,592936091,681480095,770610848,8192265,6,2112,32007,32009,32018,32030,32032,7,95961152,126003273,108593100,49493777,95833110,175078744,122087008,8194312,2,11968,64015,3,509914826,143193366,8752992,24576135,6,3904,192007,128009,64017,192031,192032,7,13131264,339139527,294985289,78145233,57285397,74328991,333765792,8193162,6,2112,32007,32009,32018,32030,32032,7,87396928,124299463,320932241,271903701,85469464,196513695,182700320,8194315,6,2112,32007,32009,32018,32030,32032,7,541837831,136104073,193817233,974710034,274653461,293152479,580959776,8192070,2,11968,64019,7,197698240,343664199,14612105,278776209,214653653,380353119,108133920,24576074,3,3904,128009,64017,7,150702528,126616007,770334225,90198866,172652888,207274203,326885727,8460,1,95,5,53212362,1049932,103217365,524048543,122427232,8333,1,95,6,300442823,29657289,422697290,309549073,448272222,666872159,24576075,3,3904,128009,64021,6,2629946887,1171763657,2003205898,606717077,1344977823,1266645792,36864078,7,41408,64009,96012,32021,96024,96031,192032,6,51600081,712287190,21997339,103488350,617940511,122609632,8193160,2,11968,64019,4,58904455,366109834,14227281,236900438,8192271,2,11968,64015,3,194454934,297547422,429600352,254088,6,3975,265,3210,268,2015,2016,6,216968583,746826127,147452819,1178955798,1326538399,360596064,984208,4,1856,2569,2572,7710,1,63863262,6151184,6,6208,24007,32009,16017,24022,24024,1,75012949,30724624,7,14016,144007,64012,64017,96024,48027,144031,2,846107347,364541471,9216528,7,2944,8009,16012,32017,48024,48031,24032,6,410424268,90711631,4418835,117417750,163961688,633587360,24577041,5,3904,192007,128009,64017,192024,4,49582165,51769630,88753823,43257760,24576144,5,10688,192007,256009,64012,192031,7,4748032,297395847,37948049,573250067,18854424,498393183,203507616,18432071,7,19264,32009,16012,80017,48024,48031,96032,6,48026951,453102863,141896083,408035670,147025752,360858975,24578064,3,3904,128009,64017,7,182004608,586642503,1167789129,239202257,380400661,29079960,691151263,0,0,14,28925800926,45415338590,15341941344,2915648149,14075425439,64694280864,15441159518,10298328416,14564636062,39437841823,13260683166,52294895520,11233855456,675112992,4,337402307,352929668,430963009,85988354,6,13454455390,36348867231,2168287904,15287887263,9835611552,4878657440,3,567281795,58466500,380151877,7,617525854,16411611744,8057123596,3570988117,15219991958,23382668704,16456112032,2,239490436,124127298,5,6647898718,6597309654,4035552598,4798707094,13587048352,2,249877699,604491393,9,7902446048,38351393354,468394590,33575273098,14723490462,15123948639,7512946070,12310980511,6670284704,6,241985987,2912198,63735108,389682945,32092674,1040805125,19,8950944216,9811386974,21018341984,10336101024,22919680787,654947103,10854687699,29914272726,8282522707,8474616918,3730949214,10658198623,825652320,17203873174,31066432920,24776340896,32517629471,5555333022,1261316128,1,279730116,11,31742894538,4428288661,4711174806,56734485,4573267038,359658654,60814198166,7301940638,8409802144,14647568286,13240977440,1,23103491,11,1807659477,48806965854,12610937482,5903721109,38302663328,7206556768,48866645,33863202198,27261367710,9995560862,2019084255,3,135122945,240457474,728372101,8,3649647050,9310941662,13806342752,6565139103,5053244831,10185803680,11955955680,3225593888,3,55209028,13816066,74197317,17,4892828108,6421197272,22868689482,16107885150,32543453846,64158778014,47746552480,4105642774,3222004512,212337758,2474165344,8976610520,3901191519,29703407006,4633024031,18271561630,29085476768,2,173942980,332053189,10,7628415582,2679464543,14060143242,28201333406,30487313,48145941462,8108930144,25824019862,8980518303,34599770016,3,664209796,368115393,543612994,5,3419419296,13026346399,11796817822,1923106719,10569045920,2,217481540,22476738,17,9440043480,33020191200,1271272030,54751945312,4157166230,17044341523,3284722773,20826510552,13874205919,176821599,38929760,866547231,16265942942,2075989920,1528764383,268330976,4251658272,1,602547140,12,14248079830,20872929759,542208480,4324016908,3602645777,3171128086,28861834198,1701483608,8494331094,11204310422,6492726680,4795799456,5,334601411,1595911,78869828,7499585,5185730,15,25378021854,13496136159,4148216394,26353803914,38639375008,4776658016,3541267669,2632312158,2066175382,10252433310,12305143711,26417084320,11215103967,8063956960,3116398624,2,17889091,445078533]
private theorem ok_25 : checkLeafNats false 21658 G_55 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,0,0,0,0,19,641,7,64,88,155,95,96,225,162,131,1,91,15364,4,1856,2569,2572,7713,3974,5,265,3210,268,2011,2017,128009,6,6976,32022,32024,32032,32033,64034,384108,3,3904,128009,64021,384090,3,3904,128009,64017,48073,6,1024,16009,8024,8027,8033,16034,102450,7,3648,12812,12815,12819,25627,25631,25632,256044,5,9664,64021,64022,64032,64034,128036,2,11968,64019,128018,2,11968,64015,115210,6,9152,25609,12817,38422,19224,19232,192012,5,15936,32012,32021,96022,96034,384026,6,15936,32012,32017,96022,96032,96034,233,2,88,98,186,1,96,133,1,97,4082,5,265,3210,268,2011,2015,22,11240976406,12191474262,13361377947,14711931553,4067676950,109786193,22054683859,4264998230,4260554081,3267835234,10958075286,16476902816,6241355288,5009319455,8135054881,20340246050,6586251232,19828475874,1336432672,1791629346,28441102434,4963383458,0,40,24577152,3,3904,128009,64021,4,352129610,483590037,385551256,944682018,24578304,3,3904,128009,64017,4,826526090,594936977,1280572760,1784676962,24576257,7,25152,96009,32012,32021,96031,96032,96034,5,1082762191,613907862,116651675,919977823,275318049,254465,5,265,3210,268,2015,2017,7,10095936,372703625,136252364,401737169,529349855,453185953,15773730,24577025,3,3904,128009,64021,7,428772288,681795722,467586577,65090325,85318360,475711327,124002080,61444609,7,20928,256012,64021,288031,288032,576033,192034,3,447496719,165484566,39888992,9346,2,88,98,6,118345802,16691345,122854230,534862424,91847008,1250319650,24576067,7,25152,96009,32012,32021,96031,96032,96034,6,205292812,231250575,4961233,1349481686,116889313,24932642,8707,1,95,7,343171584,588706697,656698641,912793813,223487126,202118688,1508129314,9219,2,88,98,7,62054528,117693641,168804108,264822869,1213016859,563195167,119355041,8199171,6,6976,32022,32024,32032,32033,64034,7,400553161,596678540,71924245,699251350,64821336,36607520,588086242,254084,5,265,3210,268,2015,2017,7,97076736,235055953,247115411,92400731,299597471,7887456,314806433,254212,5,265,3210,268,2011,2015,7,125107968,229733713,275253013,230985238,152600411,2595424,186157857,42117,7,64,88,155,95,96,225,162,2,233248731,24008543,43270,7,64,88,155,95,96,225,162,2,491513814,90066401,8192069,2,11968,64015,7,179298368,41000472,218658907,83943263,241236064,552760225,20763234,6553863,7,3648,12812,12815,12819,25627,25631,25632,7,395763855,129676115,433606230,223958811,743918495,25198752,273728481,3072264,6,1024,16009,8024,8027,8033,16034,6,99519104,198416393,101123409,244497110,171363160,189439392,24576137,5,3904,128009,64017,192031,192033,1,171657567,3073162,6,1024,16009,8024,8027,8033,16034,7,58808704,125033417,133508113,184567829,481810262,380246625,47953890,3074315,6,1024,16009,8024,8027,8033,16034,7,44647680,237735689,5435601,100218715,314626655,626043745,11987362,8192070,2,11968,64019,7,145742528,780959119,469472019,507279256,231523871,414037089,500115234,24576074,3,3904,128009,64017,7,57247360,5843724,265961297,1147104923,213022367,611978912,245332641,8460,1,95,4,263447381,268102104,554033567,824846562,8333,1,95,6,68598540,217175889,435998936,417868383,301578272,461112162,24576075,3,3904,128009,64021,7,34089984,1113095823,828253845,358612886,242446816,867396001,1150450658,40960133,6,27712,64017,192031,192032,384033,128034,3,329467862,116510104,313302690,24576078,7,704,256009,128012,64021,192027,192031,192033,6,17277711,231327123,232412566,67456607,34258464,13593953,8193159,2,11968,64019,7,42855360,143270156,279680337,384629974,95607003,206973408,889152033,8192271,2,11968,64015,7,7952704,617603978,2069772,45820309,515989334,10912283,176656033,61440135,7,20928,256012,64021,288031,288032,576033,192034,3,619828888,217855455,594048802,24577156,7,704,256009,128012,64021,192027,192031,192033,6,156532809,39410442,66586581,46619286,13582552,49360994,24576272,6,10688,256009,64012,192027,192031,192033,2,10420883,30603350,14746769,6,24896,102409,12821,38424,38431,38432,2,179859477,89288920,6558225,7,3648,12812,12815,12819,25627,25631,25632,3,1116551379,336354518,11989217,254481,5,265,3210,268,2011,2015,5,156977097,207829578,108935317,478411423,64077857,24576145,7,25152,96009,32012,32021,96031,96032,96034,4,371675795,78112598,713451295,447676321,12808,1,97,2,386659862,189269282,8722,1,97,3,145642249,84797147,646585119,24578065,3,3904,128009,64017,7,440454976,61045321,500022988,434701909,303215451,232821279,230593825,1,61220823361698,0,9,89210454690,4196705621,12289426776,604898658,40218805656,8757151135,74605929890,23595570721,22230702178,0,8,13059887704,28195136152,3672048721,15095919714,20474086808,23382332831,91482928546,2277152482,0,16,27377971785,3871269464,9961976458,10308805717,2542527574,10874119266,3322856792,9435432342,6803813787,46644954648,34963932703,14395233825,48257738274,13712692962,31688701922,17746663586,0,11,17278472777,12848464482,106325676682,50442003106,7126181205,3679712607,4779378018,6451799446,4782155288,12796208674,43189123042,0,16,51720802,117085840010,55299150488,1199203096,20115383074,4661363793,2629346392,8644441429,14109451618,13106562454,12555400609,15250769439,6007457314,9078593503,15714789346,28234401890,0,19,20836303458,45120533144,32921474003,6935753686,18060764128,2873640022,7455003746,13024699615,8961496288,466163032,40617354655,4253037986,49334957592,62162077218,162313954,51617716191,15024293857,11184797728,32895133729,0,6,69975573910,23947019682,49206953506,15718434784,3532625890,46648326306,0,15,12054815320,41739674250,26819719832,76998156962,1323135778,7787861,25325905249,23065236834,7874868630,38529570200,32158311841,7043303456,2260203617,13126858850,76751280290,0,12,60666720927,7258817312,2630931797,3418174808,17436947810,9981900191,7265183138,30015907361,15421847074,1771694112,17961797730,38047512738,0,20,10620637784,18569863832,47639536290,5735748576,1050035288,25273029843,67075847382,5642028256,8039617887,7879177570,6063396246,1006601624,22227301791,9096295842,6750823970,7881975776,4849588256,3556005921,3059492898,25792002210,0,16,810226249,3308647010,52377830040,60372669090,3339125841,15199974486,6482474075,26213414242,36671374742,2082149787,13927613976,55692465698,19293775579,24867809250,4064163872,97952671906,0,10,21604442722,3734184607,17802225046,8371275160,2424317344,14574802338,21134239256,45297309218,23645636322,2357925986,0,19,14366032472,56570479202,17162416789,19073651352,3111469855,9621725986,951288915,16362628320,9496180056,23847388514,1277715862,4215346584,25019794848,3453376024,1352246818,8955267040,6275610594,4842911776,10285611042,0,20,42285949513,682984081,26568942235,4249838353,8798585816,5415457873,4581831771,6819357793,2323125654,28553594271,4050544032,2582734360,18734794267,18541143583,19492644386,15453628127,11066410720,8357037794,83399112674,3874277410,0,20,4823781962,21161226850,43088482954,11594773718,5551289560,1967211861,414954838,17856615777,5232133526,5557626264,6505866776,437298719,1679455776,26504709666,4240266978,25651730400,27367446498,1223309344,39097788514,666060962,0]
private theorem ok_26 : checkLeafNats false 21658 G_59 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,0,0,0,6,1791662490832439516294,65922357863152724554796,108256142158809287242934,84646707900523496162336,66274864461980555422768,91432802189095207050305,21,64001,7,6016,8018,8027,8030,8031,8032,24033,131,1,91,15364,4,1856,2569,2572,7713,384006,5,3904,128009,64017,192033,192034,128009,6,2112,32009,32018,32030,64032,96033,384108,3,3904,128009,64021,384090,3,3904,128009,64017,128073,5,2112,32009,32018,32030,32033,256050,5,11968,64015,64031,64032,64034,384044,5,3904,128009,64021,192032,192033,128036,2,11968,64019,128018,2,11968,64015,1536010,7,112192,512009,64017,384022,192027,384032,192034,384012,5,10688,256009,64012,192032,384033,186,1,96,133,1,97,384114,5,3904,128009,64017,192031,192034,166,1,98,233,1,94,384026,5,3904,128009,64017,192032,192033,4020,6,265,3210,268,2015,2016,4001,25,1732108305,1451040790,4485154,16479490639,348529233,9483366998,4911432283,2774340256,2216981263,4036453137,205329489,11369948251,4445312095,3976963169,919082338,4622034334,14889006496,147752353,8498251486,926447520,10847385570,607115296,9472223266,24591210594,7744149666,0,51,24577152,3,3904,128009,64021,5,84449353,241600661,167563870,196638047,3016289,24578304,3,3904,128009,64017,4,64893833,638479569,684343454,40274783,24576257,6,10688,256009,64012,192031,192032,192033,5,708628879,120844374,242900255,163204577,276688354,254465,5,265,3210,268,2015,2017,7,456053513,208638732,159432977,98251227,400300767,581128225,306486690,24577025,3,3904,128009,64021,7,271223168,583937999,218470353,91998811,165749023,340508320,211137889,258561,6,265,3210,268,2015,2016,4001,4,451761103,73747350,248444447,78219424,9346,1,94,3,176728905,136920470,57301662,24576067,6,10688,256009,64012,192031,192032,192033,3,94670860,214487958,80012896,8707,1,95,7,53051840,1240542858,37320140,85714261,200445211,878239775,268693473,9219,1,94,5,30157705,130017425,111186578,308604126,10974751,8199171,6,2112,32009,32018,32030,64032,96033,3,42749388,72675349,30540512,254084,5,265,3210,268,2015,2017,7,156020224,325815370,40261841,142010962,304394527,4287969,97618914,24576260,5,3904,128009,64017,192031,192034,7,66331072,322156937,138272977,41242453,41078559,637269473,506400226,4097157,7,6016,8018,8027,8030,8031,8032,24033,2,160051606,10392481,4098310,7,6016,8018,8027,8030,8031,8032,24033,2,25523477,579617,8192069,2,11968,64015,7,138859648,341690641,52520021,480512415,235839392,416247201,111698402,16384263,5,11968,64015,64031,64032,64034,7,54033472,200523537,607439571,516582875,282082079,227720032,630199137,8192264,5,2112,32009,32018,32030,32033,4,323819401,513743242,27379921,170339616,24576137,5,3904,128009,64017,192031,192033,2,21407569,56180641,8193162,5,2112,32009,32018,32030,32033,5,31526225,113023250,183535071,62932704,320558561,8194315,5,2112,32009,32018,32030,32033,6,609272649,766092426,329286929,774494047,596933600,1926207137,8192070,2,11968,64019,7,173578752,328467023,85382737,109798043,310504351,151273888,272177569,24576074,3,3904,128009,64017,7,123823040,398399561,274195025,551388379,196151903,285031200,766504097,8460,1,95,6,79814665,344209226,71706005,221043359,104701985,147726050,8333,1,95,7,103406464,26058953,196639308,97605713,104747355,182872286,361584159,24576075,3,3904,128009,64021,6,1262983497,1734808394,198405781,1040673183,1231516704,2801855777,254087,6,265,3210,268,2015,2016,4001,7,58658560,124312780,29174993,180816278,219273627,64189472,411960225,24577156,6,10688,256009,64012,192031,192033,192034,2,61809226,89940566,9830670,7,5696,102409,12817,38427,76831,76833,38434,1,111341473,12288073,6,3904,128009,64017,96031,96033,96034,7,15424128,54347986,191716886,109376731,219726494,15707552,243673313,984207,4,1856,2569,2572,7710,3,95585557,232103710,158316767,16388623,5,11968,64015,64031,64032,64034,3,490838604,514367007,386371233,24576527,5,3904,128009,64017,192031,192034,4,355682761,344350090,316942433,358585378,24576143,6,10688,256009,64012,192031,192032,192033,7,74378432,124682705,120370645,336785046,116647451,53442208,146976865,12808,1,97,3,315795721,214462495,78678625,8720,1,97,4,105963465,2034581,14606687,126165345,24578063,3,3904,128009,64017,7,123669760,271824081,240485397,168790366,922333791,44927264,35330082,8193041,5,2112,32009,32018,32030,32033,7,234477632,291524113,171574875,338902239,574284960,797099489,108363682,9223,1,98,4,37560905,249965898,419985,258576214,6144081,7,3648,96009,16012,16017,48031,48032,96033,1,10325472,6146305,7,3648,96009,16012,16017,48031,48032,96033,2,51447505,129224287,24577042,5,3904,128009,64017,192033,192034,1,99853577,24576275,5,3904,128009,64021,192027,192031,4,92034706,185660187,152991775,87761441,9221,1,91,7,43576640,8196753,174263122,82461727,133634720,256157153,34111650,15373,1,91,2,20739537,48566358,24576077,5,3904,128009,64017,192031,192034,4,208709841,292748958,16129504,26860450,12820,1,91,2,55584670,75765919,40960262,7,27712,64021,192027,128030,192031,192032,192033,4,371969750,15775387,114379359,18863586,8459,1,94,7,23737344,831278537,380000786,460582494,440121311,409451488,996278817,9832723,7,5696,102409,12817,38427,76831,76833,38434,2,3412305,23477601,24580625,6,3904,128009,64017,192031,192032,384033,2,36931029,346197536,0,0,9,1296056905,42160497246,13882286751,2332279889,10740839774,15384503711,17760581024,2059634590,10898343841,3,230612544,2740097,258198722,4,3787392081,3167516063,1953822689,20687620193,3,990102144,44077825,264157954,7,28915188318,7413170783,32558088842,4986098444,62661717,18460145057,3421337697,3,262969152,1140801,93711106,5,7768330847,6065853792,8850487201,108160991,9751504993,3,62322304,145648577,134157058,8,4885516874,36643127967,29691937440,7405327441,3132609888,23769863585,2322950114,6830557281,3,392312256,11338435,318930882,16,27291865694,4102111903,594313888,7017976591,512090902,3023590497,4126135522,3607979350,3620095326,581981535,9449309590,3434251681,27546654433,21676726177,1471883233,4976048290,2,175037952,83277377,7,16925827678,17026007711,8154231904,4300305750,7840499102,26496448414,25569548193,2,313102656,48924481,9,17763861065,11477889631,2890609759,14401017185,41673962902,1158104480,9930958750,8196892639,3078133857,2,95267776,20764674,7,471011913,16182280798,535491167,7441052319,2274891167,12370249120,20482299809,4,265248128,42124419,23809025,147523522,16,23607226974,3592331921,1138684694,7176467414,4824839382,2323227873,1160734043,677008735,842917218,6445696415,15499457952,3991700897,106833822,2386155425,3162605601,26543859810,2,331537472,64833732,10,26792481353,11804766814,916144735,12851647114,28789027798,9797535126,20311479713,6408046495,29105018785,3108079649,4,85731776,62121795,407921281,127287234,6,9882206793,22716375647,15069733514,1978758560,11328853918,3366430623,2,314517185,174538882,14,28928021065,8856470110,17682735774,25392591521,798356246,149935200,1180595542,4597130590,10264724895,8492316064,36765025697,27536922529,6816065569,4921514082,4,69771072,23516420,192809793,72222402,17,1224114761,1187492448,4448277282,36181185494,535200738,1541805137,946545758,5576279135,2947703904,20801746134,13833901471,9351488928,13567632801,1840711074,8106465249,16071346210,2302834786,3,250384640,142169793,133496066,12,10498421321,448729674,1407713887,1481536138,5078839969,649557088,3343635807,4878255457,10165712287,9510630816,2079885215,2885814177,3,23650821,168157761,212551874]
private theorem ok_27 : checkLeafNats false 21658 G_60 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,0,0,0,16,64001,3,6976,32022,32031,131,1,91,64004,3,6976,32022,32025,134,1,92,128009,5,6976,32007,32022,32024,64034,384108,3,3904,128009,64021,384090,3,3904,128009,64017,128073,5,2112,32009,32014,32027,32034,480050,7,14016,144007,64012,64017,96024,48027,144031,128036,2,11968,64019,128018,2,11968,64015,64010,3,6976,32022,32033,192012,5,15936,32012,32021,96022,96034,233,2,88,98,250,1,97,384026,4,3904,192007,128009,64017,22,4807135265,9385026008,7347466847,1967919713,949498466,2541368225,2539217880,2929390678,3500983394,6722700501,988599637,14896018786,9418364312,9525585307,23410079132,700970399,8328517151,1235416610,2568078945,12598048481,40888027106,16754993250,0,41,24577152,3,3904,128009,64021,4,659193685,44086486,632559265,1049122402,24578304,3,3904,128009,64017,4,84187921,800755355,573673057,581994402,122880257,7,169152,192007,64012,256021,192031,768033,768034,6,778608591,272446294,136370075,828136799,306533985,31583458,8705,1,89,7,131603520,299213575,4690517,33706331,456300956,673217567,685277410,24577025,3,3904,128009,64021,7,285770624,675649223,296389193,26618325,601931611,340402652,652804130,12801,2,71,89,3,1094362070,591868959,140398625,12295169,5,15936,32012,32021,96022,96034,2,26357073,7985947,9346,2,88,98,3,72033366,128466145,294575714,122880067,7,169152,192007,64012,256021,192031,768033,768034,4,504366858,87991441,1287762582,80586849,8707,1,95,7,421285440,194765321,831196561,1121934293,1555675222,64167832,1506427810,9219,2,88,98,7,21291840,187723335,120406485,293830169,1386873371,116579807,662136098,8199171,5,6976,32007,32022,32024,64034,7,2326528,138328649,630291660,186290574,1326366806,206769881,401506594,8324,1,89,7,26983168,462601799,165320201,213097297,40373333,212396118,739121561,8452,3,89,91,97,7,75710400,277527303,39815889,225600857,164339739,468937436,309321442,4097157,3,6976,32022,32031,2,25606614,101764770,4098310,3,6976,32022,32031,3,49079512,103196955,564519711,8192069,2,11968,64015,7,142581248,316773127,40099473,223497237,26983448,489167451,250589791,6144262,6,4032,32007,16014,16024,16027,32031,3,49384406,286279265,285419298,30720263,7,14016,144007,64012,64017,96024,48027,144031,7,30329984,27742087,131413263,45091032,524781659,634427039,206570082,8192264,5,2112,32009,32014,32027,32034,3,136145169,216488283,504534050,8194311,2,11968,64015,6,260040330,57078156,87483285,513088982,112872921,14807138,8193161,5,2112,32009,32014,32027,32034,7,210135360,102340103,97755788,118106321,399008344,166152351,275481826,8194314,5,2112,32009,32014,32027,32034,4,99877833,345996312,73675675,476873122,8192070,2,11968,64019,7,142699392,230521607,122834965,291735702,56610520,131559451,156594271,24576073,3,3904,128009,64017,7,115230976,448511623,102525969,641550937,655768923,103700956,231680482,8459,1,95,5,938332883,297464856,8942047,245926817,1095188834,8332,1,95,6,64242567,519416467,289265238,1333410719,1057715361,618822882,24576074,3,3904,128009,64021,6,68762880,411955527,103523731,312857238,877462489,20664795,8268,3,89,91,97,2,106731355,58814943,8325,4,71,89,91,98,5,102645334,70031320,157318495,109905441,249979042,8193159,2,11968,64019,7,264582791,215495887,5802961,66225749,210604758,543850777,391306971,8192269,2,11968,64015,4,76127626,59281173,202410134,205554146,8327,2,71,89,3,136792920,281262817,396239906,12289156,7,2112,32009,32014,32024,96025,32027,32028,2,222845141,82219170,8258,1,97,5,742350281,345751754,295655441,42734489,1165463839,8448,1,97,7,47511040,119756295,320145740,345700309,747922902,77449241,10801570,4096270,3,6976,32022,32031,3,55864970,1875729,323580828,4096078,3,6976,32022,32025,2,20567835,151302818,9221,1,91,4,249124111,151120729,7669211,58986908,9229,1,92,4,718599631,86735446,354873183,194145122,12288079,7,2112,32009,32014,32024,96025,32027,32028,1,81371670,2,461790008608162,78363357776034,0,8,3742893397,181301626262,207042725279,85081261473,13609182626,16900208354,34767087714,27769809058,0,7,5760926306,16150832470,260109727,7524562466,27202856930,35928205409,39148189794,0,17,42593296969,10870452834,37702369947,675152977,28427187414,36548134113,34835285334,38522750303,23483405720,2144601503,16925382050,12103550488,18032064034,21644175329,77186959330,16740784225,4365801570,0,13,17059684937,1044660833,34308133537,30596301730,8492062037,4562924950,10471679391,10367198744,2049140258,3550250593,36160517730,15366305762,55639566434,0,14,22919860809,330875681,22309180194,3720573858,16269603809,4891100241,7710057558,9369068769,700970399,16130147938,28457527265,85329229794,6816950369,1293748386,0,19,18652160467,4129243606,8261284513,7051080479,71659541455,63552447443,53634773974,65301087199,18285356002,29558224083,130262918358,114625062111,1348920673,4830217631,6241064353,2886538978,12424324898,73429059554,2155628641,0,7,1777992290,34045629846,14261778146,56448485343,5077633121,12898527330,11154552994,0,16,884203554,5042385378,3056972361,4589044310,15935492898,22543147938,25022301153,382399585,66116728214,32502302104,39180846498,60654913249,3768813345,1034815457,22528419938,29704042658,0,19,15234773595,871113311,6282080866,3126280863,10836218657,392295505,10220229846,7298438488,5737948513,16490759522,30675748246,31376721311,56150926753,4250678808,2344506914,12644353634,12658714331,10042177633,38930950242,0,18,25751581139,14564880866,29442335519,14554252065,3975570210,3056972751,25919009750,23196984289,5508183251,65151677654,26688439519,23988843745,468088162,700970399,57019344289,4950328738,4029023841,14718482530,0,16,101026181794,3832533985,993457233,11824247899,564208737,25581966550,6580987234,38773466518,9381721496,42225436063,50884605345,29781312930,2594666008,22562125531,3615573729,20949837921,0,13,879264344,26873074274,3549098914,16717759894,5301532056,17418728863,41207584161,15238403608,28299675170,3732981467,9964627682,21594765282,485443681,0,18,4633551327,31131947618,4691055393,43729302306,6345307087,32434844630,33808966623,21937902803,844350687,24051434721,9568793954,45689570710,52730279327,47383848353,929855202,10750101471,14629828578,14069659745,0,20,1290055702,20774322761,12723876438,8349717089,32027988943,12712866769,7270093787,28700427350,23852258393,21574833371,9567167896,700970393,69624153499,10369267100,9204250145,3294160418,33725470433,23495886562,29782952034,10907584674,0,20,21331219017,6924870230,6715708194,35965326305,48854097,13818373218,2896164063,5725304216,52545447323,80084522399,13246662049,27526120984,15801648671,38756714018,11600299745,2747205410,79383554015,31627843553,65162917858,18626267234,0]
private theorem ok_28 : checkLeafNats false 21658 G_61 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,0,0,0,13,19614887041582986798112,32725086629337168397527,1782874313469247056988,20085369373751747007550,82525508392422733706323,94111360708289551424580,93520776666206204716089,87669774555419554761824,71067955473037893041214,80982719275385200178202,142522213545280763733095,81622160673145266125896,89002335888098941867097,19,64001,3,6976,32022,32031,131,1,91,128004,3,11968,64006,64019,134,2,70,98,137,3,70,71,94,384108,3,3904,128009,64021,384090,3,3904,128009,64017,201,2,70,94,640050,6,27712,192007,64017,192031,128033,192034,384044,4,3904,192007,128009,64021,128036,2,11968,64019,128018,2,11968,64015,64010,3,6976,32022,32033,384012,5,3904,192006,192007,128009,64021,250,1,97,384026,4,3904,192007,128009,64017,166,1,98,242,3,89,91,97,384082,5,3904,128009,64017,192025,192027,25,8410435606,377597985,3475210657,4083126729,8188248529,6898745814,2275041761,14244983266,3650499148,38990680655,13250282070,1122689676,112255761,22876062625,17159369691,23836238818,2791474257,6978110689,344519906,6763656534,10887619990,14989874590,6384142305,13634521058,7670347938,0,47,24577152,3,3904,128009,64021,5,376644231,517387657,142680074,123504533,323106457,24578304,3,3904,128009,64017,3,199774982,670788562,28646815,2048257,6,1024,16007,16009,8025,8031,8033,6,454164047,146045459,586868822,78046553,342304351,74869218,8705,1,89,7,47683200,261264774,228891081,154500049,230910425,319624031,267652898,24577025,3,3904,128009,64021,7,169340416,715629958,812854215,34249617,304449170,834771103,761924514,12801,2,71,89,4,155793287,91771729,525783766,499151071,24583169,5,3904,192006,192007,128009,64021,3,2409158,6953745,98579030,9346,1,94,3,95980359,53510102,260323935,2048067,6,1024,16007,16009,8025,8031,8033,5,425351,14320716,518637839,149629395,44604249,8707,1,95,7,12548992,162324044,150172495,9667281,119878366,784690463,465464034,9219,1,94,7,19830912,7647302,237436041,14020305,200347,73989534,277116831,15363,3,70,71,94,3,195794055,43364885,54531865,8324,1,89,7,117281088,224588550,270334545,462623577,279737374,214249247,231379170,8452,3,89,91,97,7,57344000,195423814,66729095,6610956,40192783,90902483,274187938,4097157,3,6976,32022,32031,2,75085447,68147158,4098310,3,6976,32022,32031,4,48447622,113379273,2069330,123134422,8192069,2,11968,64015,7,132560000,33909894,158592711,454227919,123191635,165570015,42341154,40960262,6,27712,192007,64021,192027,128030,192031,7,135555398,50073287,148715855,244872595,194719574,110257951,176384354,40960263,6,27712,192007,64017,192031,128033,192034,7,46059904,246901190,30968519,305898831,459586643,533078555,154320607,8456,2,70,94,4,129410246,162490705,10195794,152130783,8194311,2,11968,64015,4,122137555,23252181,301897494,217149593,8329,2,70,95,1,595311318,9354,2,70,94,5,228683974,339446535,783781769,51557974,484394591,10507,2,70,94,4,503473286,650408711,15610449,217995225,8192070,2,11968,64019,7,72945280,905010694,277498951,472202767,587339038,321584223,432194530,24576074,3,3904,128009,64017,7,102959616,233168582,486444807,372956945,174263702,764605787,40603358,8460,1,95,3,109713365,76509471,175316961,8333,1,95,7,119104832,8695249,546906898,470114265,78698078,103695519,558380962,24576075,3,3904,128009,64021,6,743236039,430565321,307041294,138899029,277314966,697757913,8269,3,89,91,97,6,323873103,33768785,333235926,56908699,27779681,21654050,8325,3,70,71,95,2,22864977,196519775,8193159,2,11968,64019,3,62539731,636533142,132411487,8327,2,71,89,7,30195072,199516551,62757516,10730321,77881433,308449759,43784802,24577156,5,3904,128009,64021,192025,192027,2,71917077,291658966,24576073,5,3904,128009,64017,192025,192027,7,3969280,91708166,7736455,361243854,400760530,103506143,144518946,8258,1,97,6,74703559,234503369,189962122,95982549,28424089,388215967,8448,1,97,7,58965248,598126342,538478540,273527699,502932062,395669727,16212450,4096270,3,6976,32022,32031,1,66922847,8192078,3,11968,64006,64019,1,39712086,9221,1,91,7,309156806,487028295,82890575,163293203,262350870,321022171,148158175,24576079,5,3904,128009,64021,192025,192027,2,31137423,454097,9232,2,70,94,7,136579200,539705542,852568775,416585548,76398677,654895707,499659743,9223,1,98,2,266894791,253418265,8459,1,94,6,27720966,98781895,1010849609,115809426,1471565270,1089466463,8465,3,70,71,94,2,7805063,46174357,24576082,4,3904,192007,128009,64021,2,89433479,7525401,8463,3,89,91,94,1,313797919,0,0,11,3096383894,823452113,11683713609,7757513310,2611385297,34363872223,1984218193,2908841313,39529039254,68753917343,35253290975,2,208053888,24604673,4,3103322697,7989097057,5082510742,23145067935,4,313434882,793403712,185750019,263810049,10,1760899477,26686841417,40094503519,451793505,991389017,4998665625,30373479839,2515474335,21822191583,2449250401,4,2920962,119988292,24401792,131633347,6,3134706079,5646647765,3447136841,11654849119,28934473119,32018278367,2,230679104,19607685,10,3345650081,5922877909,6978351711,7132939222,3554088022,533955935,10200724886,16783721889,11376334431,24785328098,5,29501954,12480900,807985728,2735877,263922049,17,8905470417,16138473942,497070559,9534476873,214217494,5412909855,4066948047,28092892118,20941222873,502023263,21626045654,2309256546,31168898457,3965716059,25699653215,685971042,2144159646,4,26461570,67141380,125185859,70539201,7,1324208734,21310558815,2384335766,24923489183,25943598422,5174314393,27700659615,2,1275084866,22640131,5,6254924383,7533552287,2358174809,23457813910,10559100505,4,215512706,9371840,54395462,328064961,7,3041239647,6950892505,39709238687,1543624097,433846174,1280878495,8273995743,5,627937282,1532679,22113480,33786944,42198726,11,1667269022,16442421718,611168841,5220401746,898372182,3571884641,19078619798,975291733,8771081558,8558499225,1935980511,4,162013570,12487616,84440841,15965962,7,30671749705,62615978966,1590433174,4107097697,2513704863,22237956063,23876929505,4,8613323,9135884,215740800,214281859,7,9121993174,12045271625,519164490,14542107807,38246966678,23689598367,1590728289,4,132220932,78136256,75617731,380646081,11,36837515734,28663923273,11799692054,7349224223,18063623126,15177143263,1187923030,2355799390,26953758105,9936561567,3239413343,4,47779266,159975744,225840323,28268545,18,1452351905,9341002193,1145962966,15999853026,14396170849,16105681871,121217770454,11738100703,130315358,23971267679,342017121,926835858,14812939425,67083629974,127172277663,6002455969,13601854882,48926439391,3,66925826,122559939,153073281,15,7869600159,3016696273,9910854102,1763377737,7414633054,8501936735,4829754005,7533298593,7720973398,167990625,4089943446,9368634785,2048902753,6400591583,1950345183,4,56186114,132352448,91500609,17932170]
private theorem ok_29 : checkLeafNats false 21658 G_62 L_29 = true := by decide +kernel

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
  have hG0 : G_26.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_27 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_11 ok_11)
        (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_33 hG0 hG L_12 ok_12)
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_34 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_35 hG0 hG L_13 ok_13)
            (fun _ hG0 hG => split_step ⟨2095, -2000, -1000, -2000, -3000, -3000, -2000⟩ G_36 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_14 ok_14)
              (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, -1000⟩ G_38 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_15 ok_15)
                (fun _ hG0 hG => split_step ⟨1130, -1000, 1000, -1000, -3000, -2000, 0⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_16 ok_16)
                  (fun _ hG0 hG => split_step ⟨-2270, 3000, 3000, 2000, 1000, 2000, 3000⟩ G_42 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_43 hG0 hG L_17 ok_17)
                    (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_44 hG0 hG L_18 ok_18))))))))
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_19 ok_19)
        (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_46 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_20 ok_20)
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_48 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_49 hG0 hG L_21 ok_21)
            (fun _ hG0 hG => split_step ⟨1445, -1000, 1000, -2000, -3000, -3000, 0⟩ G_50 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_51 hG0 hG L_22 ok_22)
              (fun _ hG0 hG => split_step ⟨1240, -1000, 1000, -1000, -2000, -3000, -1000⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_53 hG0 hG L_23 ok_23)
                (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_54 hG0 hG L_24 ok_24)))))))
    (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩ G_28 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_55 hG0 hG L_25 ok_25)
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_56 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_57 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_59 hG0 hG L_26 ok_26)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_60 hG0 hG L_27 ok_27))
        (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_58 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_61 hG0 hG L_28 ok_28)
          (fun _ hG0 hG => checkLeafNats_sound false 21658 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_62 hG0 hG L_29 ok_29))))

end Helpers
end Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_Proof

open Erdos128_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
