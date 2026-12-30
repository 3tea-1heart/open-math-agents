import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

-- Single-tree maximum growth. Hartke and Higgins, 1999, give the eventual
-- doubling of the maximum excess for nonpaths. For paths use slope zero.
-- A vertex of degree d gives a clique of size d in the first iterate.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree →
    ∃ a : ℝ, 0 ≤ a ∧ (∀ v, (G.degree v : ℝ) ≤ 2*a+3) ∧
      ∃ N : ℕ, ∀ k ≥ N,
        let n := lineSeq ⟨V,G⟩
        let X := lineStep^[k] ⟨V,G⟩
        2 * (n (k+1) : ℝ) ≤ (2 + 2^k*a) * n k ∧
        (∀ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) ≤ 2 + 2^k*a) ∧
        (0 < a → ∃ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) = 2 + 2^k*a)

-- Propagate unit mass from a single vertex of positive excess by
-- averaging its weight across each edge. h is weighted mean normalized
-- excess. C can bound half the Laplacian of normalized excess above.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      let X := lineStep^[t] ⟨V,G⟩
      ∀ v : X.1, ∀ a : ℝ, 0 < a →
      (Nat.card (X.2.neighborSet v) : ℝ) = 2 + 2^t*a →
      ∃ M h : ℕ → ℝ, M t = 1 ∧ h t = a ∧
        ∀ j ≥ t, M j ≤ (lineSeq ⟨V,G⟩ j : ℝ) ∧
          2 * M (j+1) = (2 + 2^j*h j) * M j ∧
          (h j - h (j+1)) * (2 + 2^j*h j) ≤ C

-- Residual degree problem with matching eventual maximum degrees.
-- Only multiplicities in the stated high-degree interval are needed.
def H3 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) →
    let n := lineSeq ⟨V,G⟩
    let S := 2 * (n 1 : ℤ) - n 0
    let Q := 2 * (n 2 : ℤ) - S
    let R := 2 * (n 3 : ℤ) + S
    0 < S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q →
    ∀ a : ℝ, 0 < a →
    (∃ N : ℕ, ∀ k ≥ N,
      let X := lineStep^[k] ⟨V,G⟩
      let Y := lineStep^[k] ⟨W,J⟩
      (∀ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) ≤ 2 + 2^k*a) ∧
      (∃ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) = 2 + 2^k*a) ∧
      (∀ w : Y.1, (Nat.card (Y.2.neighborSet w) : ℝ) ≤ 2 + 2^k*a) ∧
      (∃ w : Y.1, (Nat.card (Y.2.neighborSet w) : ℝ) = 2 + 2^k*a)) →
    ∀ d : ℕ, 4 ≤ d → (d : ℝ) ≤ 2*a+3 →
      (univ.filter fun v => G.degree v = d).card =
      (univ.filter fun w => J.degree w = d).card

set_option maxHeartbeats 1200000 in
-- A late weighted trajectory stays above each fixed c < a.
-- Its mass cannot outgrow total order.
lemma compare_rates {n : ℕ → ℕ} {a b C : ℝ} {N : ℕ}
    (hb : 0 ≤ b) (hC : 0 ≤ C)
    (upper : ∀ j ≥ N, 2 * (n (j+1) : ℝ) ≤ (2 + 2^j*b) * n j)
    (seed : 0 < a → ∀ t ≥ N,
      ∃ M h : ℕ → ℝ, M t = 1 ∧ h t = a ∧
        ∀ j ≥ t, M j ≤ (n j : ℝ) ∧ 2 * M (j+1) = (2 + 2^j*h j) * M j ∧
          (h j - h (j+1)) * (2 + 2^j*h j) ≤ C) : a ≤ b := by
  by_contra! hba
  obtain ⟨c,hbc,hca⟩ := exists_between hba
  have hc : 0 < c := hb.trans_lt hbc
  let D := 2*C/c
  have hD : 0 ≤ D := by unfold D; positivity
  have dc : D*c = 2*C := div_mul_cancel₀ _ hc.ne'
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (D/(a-c)) (by norm_num : (1:ℝ) < 2)
  let t := max N i
  have ht : N ≤ t := le_max_left _ _
  have hi' : D < (2:ℝ)^t * (a-c) := by
    apply (div_lt_iff₀ (sub_pos.mpr hca)).mp
    exact hi.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  obtain ⟨M,h,init,start,step⟩ := seed (hc.trans hca) t ht
  have barrier (j : ℕ) (hj : t ≤ j) :
      D ≤ 2^j * (h j - c) ∧ 0 < M j := by
    induction j, hj using Nat.le_induction with
    | base => rw [init,start]; exact ⟨hi'.le,zero_lt_one⟩
    | succ j hj ih =>
      obtain ⟨_,em,eh⟩ := step j hj
      have p : (0:ℝ) < 2^j := by positivity
      have ch : c ≤ h j := sub_nonneg.mp
        (nonneg_of_mul_nonneg_right (hD.trans ih.1) p)
      have hpos := hc.trans_le ch
      constructor
      · rw [pow_succ]
        by_cases e : h j ≤ h (j+1)
        · nlinarith [mul_nonneg p.le (sub_nonneg.mpr e), ih.1]
        have tmp := mul_le_mul_of_nonneg_left
          (show 2^j*c ≤ 2 + 2^j*h j by nlinarith) (sub_nonneg.mpr (le_of_not_ge e))
        have loss : 2 * (2:ℝ)^j * (h j - h (j+1)) ≤ D := by
          apply le_of_mul_le_mul_right _ hc
          linarith only [tmp,eh,dc]
        linarith only [ih.1,loss]
      · have pos : 0 < (2 + 2^j*h j) * M j :=
          mul_pos (by positivity) ih.2
        linarith only [em,pos]
  let r := (2+c)/(2+b)
  have hr : 1 < r := (one_lt_div (by linarith : 0 < 2+b)).mpr (by linarith)
  have hr0 := zero_lt_one.trans hr
  have rb : r*(2+b) = 2+c := div_mul_cancel₀ _ (by linarith)
  have domination (u : ℕ) : r^u * (n (t+u) : ℝ) ≤ (n t : ℝ) * M (t+u) := by
    induction u with
    | zero => simp [init]
    | succ u ih =>
      let j := t + u
      have hj : t ≤ j := Nat.le_add_right _ _
      have p : (0:ℝ) < 2^j := by positivity
      have hz := barrier j hj
      have ch : c ≤ h j := sub_nonneg.mp (nonneg_of_mul_nonneg_right (hD.trans hz.1) p)
      have fac : r*(2+2^j*b) ≤ 2+2^j*h j := by
        have one : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
        have e : r*(2+b)*2^j = (2+c)*2^j := congrArg (fun z : ℝ => z * 2^j) rb
        linarith only [e, mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr hr.le),
          mul_le_mul_of_nonneg_left ch p.le]
      change r^(u+1) * (n (j+1) : ℝ) ≤ (n t : ℝ) * M (j+1)
      apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
      calc
        _ = r^(u+1) * (2 * (n (j+1) : ℝ)) := by ring
        _ ≤ r^(u+1) * ((2+2^j*b) * n j) :=
          mul_le_mul_of_nonneg_left (upper j (ht.trans hj)) (by positivity)
        _ = (r*(2+2^j*b)) * (r^u * (n j : ℝ)) := by ring
        _ ≤ (2+2^j*h j) * ((n t : ℝ) * M j) :=
          mul_le_mul fac ih (by positivity) (by have := hc.trans_le ch; positivity)
        _ = 2 * ((n t : ℝ) * M (j+1)) := by
          rw [mul_left_comm, ← (step j hj).2.1]; ring
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (n t : ℝ) hr
  have hj : t ≤ t+u := Nat.le_add_right _ _
  have pos := (barrier _ hj).2
  exact (not_lt_of_ge (domination u))
    ((mul_lt_mul_of_pos_right hu pos).trans_le
      (mul_le_mul_of_nonneg_left (step _ hj).1 (by positivity)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.lean
-- Credit: @Deldor14. The following private counting lemmas from the
-- parent reduction convert the first three orders to degree moments.
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem lineDeg {u v : V} (h : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u,v),h⟩ : ℤ) =
      ((G.degree u : ℤ)-1) + ((G.degree v : ℤ)-1) := by
  let e : G.edgeSet := ⟨s(u,v),h⟩
  let T := G.lineGraph.neighborFinset e
  have ht : (T.image Subtype.val) = (G.incidenceFinset u ∪ G.incidenceFinset v).erase s(u,v) := by
    ext z
    rw [mem_image,mem_erase,mem_union,G.incidenceFinset_eq_filter,G.incidenceFinset_eq_filter,
      mem_filter,mem_filter,mem_edgeFinset]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨ne,t,ht,htw⟩ := lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e w).mp hw)
      refine ⟨fun eq => ne (Subtype.ext eq.symm),?_⟩
      rcases Sym2.mem_iff.mp ht with rfl|rfl
      · exact Or.inl ⟨w.property,htw⟩
      · exact Or.inr ⟨w.property,htw⟩
    · rintro ⟨ne,⟨he,hu⟩|⟨he,hv⟩⟩
      · exact ⟨⟨z,he⟩,(G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            u,Sym2.mem_iff.mpr (.inl rfl),hu⟩),rfl⟩
      · exact ⟨⟨z,he⟩,(G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            v,Sym2.mem_iff.mpr (.inr rfl),hv⟩),rfl⟩
  have hi : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
    ext z
    rw [mem_inter,mem_singleton,G.incidenceFinset_eq_filter,G.incidenceFinset_eq_filter,
      mem_filter,mem_filter,mem_edgeFinset]
    exact ⟨fun hh => (Sym2.mem_and_mem_iff h.ne).mp ⟨hh.1.2,hh.2.2⟩,
      by rintro rfl; exact ⟨⟨h,Sym2.mem_iff.mpr (.inl rfl)⟩,⟨h,Sym2.mem_iff.mpr (.inr rfl)⟩⟩⟩
  have hc := card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hi,card_singleton,G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree] at hc
  have hm : s(u,v) ∈ G.incidenceFinset u ∪ G.incidenceFinset v :=
    mem_union_left _ ((G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr h))
  have eq := congrArg Finset.card ht
  rw [card_image_of_injective _ Subtype.val_injective,card_erase_of_mem hm] at eq
  change (T.card : ℤ) = _
  have := card_pos.mpr ⟨_,hm⟩
  omega

private theorem edgeSum (g : G.edgeSet → ℤ) (f : V → V → ℤ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u,v),a⟩ = f u v + f v u) :
    ∑ e, g e = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  let p := fun d : G.Dart => f d.fst d.snd
  let q := fun d : G.Dart => (⟨d.edge,d.edge_mem⟩ : G.edgeSet)
  trans ∑ d, p d
  · rw [← sum_fiberwise univ q p]
    apply sum_congr rfl
    rintro ⟨⟨u,v⟩,ha⟩ _
    let d : G.Dart := ⟨(u,v),ha⟩
    have hh : univ.filter (fun t => q t = q d) = {d,d.symm} := by
      simpa only [q,Subtype.mk.injEq] using d.edge_fiber
    change g ⟨s(u,v),ha⟩ = ∑ t ∈ univ.filter (fun t => q t = q d), p t
    rw [hh,sum_pair d.symm_ne.symm]
    exact h u v ha
  · rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    apply sum_congr rfl
    intro u _
    rw [G.dart_fst_fiber,sum_image (G.dartOfNeighborSet_injective u).injOn,
      sum_subtype (G.neighborFinset u) (fun v => G.mem_neighborFinset u v)]
    rfl

omit [DecidableEq V] in
private theorem handshake :
    (∑ u, (G.degree u : ℤ)) = 2 * (Nat.card G.edgeSet : ℤ) := by
  rw [Nat.card_eq_fintype_card,card_edgeSet]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem two :
    2 * (Nat.card G.lineGraph.edgeSet : ℤ) =
      ∑ u, (G.degree u : ℤ) * (G.degree u - 1 : ℤ) := by
  rw [← handshake G.lineGraph]
  rw [edgeSum G _ (fun u _ => (G.degree u : ℤ)-1) (fun _ _ h => lineDeg G h)]
  simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]


private theorem square_sum :
    (∑ v, (G.degree v : ℤ)^2) =
    2 * (lineSeq ⟨V,G⟩ 2 : ℤ) + 2 * (lineSeq ⟨V,G⟩ 1 : ℤ) := by
  change _ = 2 * (Nat.card G.lineGraph.edgeSet : ℤ) + 2 * Nat.card G.edgeSet
  rw [two G, ← handshake G, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  ring
end

section
variable {V : Type} (G : SimpleGraph V)

private theorem propagate (hc : G.Connected) (P : V → Prop) (u : V) (hu : P u)
    (step : ∀ a b, P a → G.Adj a b → P b) (v) : P v := by
  have t := (reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
  induction t with
  | refl => exact hu
  | tail _ h ih => exact step _ _ ih h

variable [Fintype V] [DecidableRel G.Adj]

private theorem positive [Nontrivial V] (hc : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w,hw⟩ := exists_ne v
  apply (G.degree_pos_iff_exists_adj v).mpr
  by_contra hn
  exact hw (propagate G hc (· = v) v rfl (by rintro _ y rfl h; exact (hn ⟨y,h⟩).elim) w)

end

-- The first three orders recover the remaining three multiplicities
-- once the high-degree fibres are known.
lemma low_degrees {V W : Type} [Fintype V] [Fintype W] (f : V → ℕ) (g : W → ℕ)
    (pf : ∀ v, 0 < f v) (pg : ∀ w, 0 < g w)
    (hc : Fintype.card V = Fintype.card W)
    (h1 : (∑ v, (f v : ℤ)) = ∑ w, (g w : ℤ))
    (h2 : (∑ v, (f v : ℤ)^2) = ∑ w, (g w : ℤ)^2)
    (hi : ∀ k : ℕ, 4 ≤ k →
      (univ.filter fun v => f v = k).card = (univ.filter fun w => g w = k).card) :
    ∃ e : V ≃ W, ∀ v, f v = g (e v) := by
  classical
  let small : Finset ℕ := {1, 2, 3}
  let s := small ∪ (univ.image f ∪ univ.image g)
  let a : ℕ → ℤ := fun k => ((univ.filter fun v => f v = k).card : ℤ) -
    ((univ.filter fun w => g w = k).card : ℤ)
  have out (k : ℕ) (hk : k ∉ small) : a k = 0 := by
    by_cases hz : k = 0
    · subst k
      have hf : ∀ v, f v ≠ 0 := fun v => (pf v).ne'
      have hg : ∀ w, g w ≠ 0 := fun w => (pg w).ne'
      simp [a, hf, hg]
    · have h : 4 ≤ k := by simp [small] at hk; omega
      simp [a, hi k h]
  have sf : ∀ v ∈ univ, f v ∈ s := fun v hv =>
    mem_union_right _ (mem_union_left _ (mem_image_of_mem f hv))
  have sg : ∀ w ∈ univ, g w ∈ s := fun w hw =>
    mem_union_right _ (mem_union_right _ (mem_image_of_mem g hw))
  have moment (w : ℕ → ℤ) (he : (∑ v, w (f v)) = ∑ u, w (g u)) :
      (∑ k ∈ small, a k * w k) = 0 := by
    calc
      _ = ∑ k ∈ s, a k * w k := sum_subset subset_union_left
        (fun k _ hk => by rw [out k hk, zero_mul])
      _ = 0 := by
        rw [← sum_fiberwise_of_maps_to' (g := f) sf w,
            ← sum_fiberwise_of_maps_to' (g := g) sg w] at he
        simp only [sum_const, nsmul_eq_mul] at he
        simp only [a, sub_mul, sum_sub_distrib, he, sub_self]
  have h0 := moment (fun _ => 1) (by simp [hc])
  have m1 := moment (fun k => (k : ℤ)) h1
  have m2 := moment (fun k => (k : ℤ)^2) h2
  norm_num [small, sum_insert] at h0 m1 m2
  have allz (k : ℕ) : a k = 0 := by
    by_cases hk : k ∈ small
    · simp [small] at hk
      rcases hk with rfl | rfl | rfl <;> linarith only [h0, m1, m2]
    · exact out k hk
  have eqc (k : ℕ) : Fintype.card {v // f v = k} = Fintype.card {w // g w = k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hz := allz k
    dsimp [a] at hz
    exact_mod_cast (sub_eq_zero.mp hz)
  let E (k : ℕ) := Fintype.equivOfCardEq (eqc k)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  intro v
  exact (E (f v) ⟨v, rfl⟩).property.symm

theorem main : H1 → H2 → H3 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2.H1 := by
  intro growth mass high V W _ _ _ _ G J _ _ hg hj eq _ _ _ _ gap
  classical
  obtain ⟨a,ha,da,i,ga⟩ := growth V G hg
  obtain ⟨b,hb,db,j,gb⟩ := growth W J hj
  obtain ⟨C,hC,seedG⟩ := mass V G hg
  obtain ⟨D,hD,seedJ⟩ := mass W J hj
  let N := max i j
  have left (k : ℕ) (hk : N ≤ k) := ga k ((le_max_left i j).trans hk)
  have right (k : ℕ) (hk : N ≤ k) := gb k ((le_max_right i j).trans hk)
  have hab : a ≤ b := by
    apply compare_rates (n := lineSeq ⟨V,G⟩) (N := N) hb hC
    · intro k hk
      rw [eq (k+1), eq k]
      exact (right k hk).1
    · intro hp t ht
      obtain ⟨v,hv⟩ := (left t ht).2.2 hp
      exact seedG t v a hp hv
  have hba : b ≤ a := by
    apply compare_rates (n := lineSeq ⟨W,J⟩) (N := N) ha hD
    · intro k hk
      rw [← eq (k+1), ← eq k]
      exact (left k hk).1
    · intro hp t ht
      obtain ⟨w,hw⟩ := (right t ht).2.2 hp
      exact seedJ t w b hp hw
  have same := le_antisymm hba hab
  subst b
  refine low_degrees (fun v => G.degree v) (fun w => J.degree w)
    (positive G hg.connected) (positive J hj.connected) ?_ ?_ ?_ ?_
  · have e : Nat.card V = Nat.card W := eq 0
    simpa only [Nat.card_eq_fintype_card] using e
  · rw [handshake G, handshake J]
    have e : Nat.card G.edgeSet = Nat.card J.edgeSet := eq 1
    rw [e]
  · rw [square_sum G, square_sum J, eq 2, eq 1]
  · intro d hd
    by_cases live : (d : ℝ) ≤ 2*a+3
    · have hp : 0 < a := by
        have : (4:ℝ) ≤ d := by exact_mod_cast hd
        linarith
      refine high V W G J hg hj eq gap a hp ?_ d hd live
      refine ⟨N,fun k hk => ?_⟩
      exact ⟨(left k hk).2.1,(left k hk).2.2 hp,(right k hk).2.1,(right k hk).2.2 hp⟩
    · have u : ∀ v, G.degree v ≠ d := fun v e => live (e ▸ da v)
      have w : ∀ v, J.degree v ≠ d := fun v e => live (e ▸ db v)
      simp [u,w]

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1
