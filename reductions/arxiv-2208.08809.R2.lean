import OMAStatements.S_arxiv_2208_08809
import Mathlib

/-!
# A recursive deficit criterion for doubled graphs

Inspired by the sign test of u3 (desk #3204218, #3204647) and the
rooted matching investigation of w1 (#3233793). See also Wu and Yang,
arXiv:2612.29378v2, Theorem 1.2, and Koutsoutis and Koutsoutis,
arXiv:2612.32632. The first step is a specialization of a known theorem.
The second, purely graph-theoretic step remains conjectural.

The deficit of a set of rows is its total demand minus the number of
solid edges in its support. Instead of bounding every deficit by one,
we allow it to exceed the best deficit on a proper subset by one.
A maximum-deficit proper subset is solved first. Its complement has
the required expansion on the columns that are still free.
-/

namespace OMA.R_arxiv_2208_08809_R2

open Finset MvPolynomial Classical
open OMA.S_arxiv_2208_08809 (colDeg)

/-- Squarefree case of the Saxton–Yu weighted permanent theorem,
with integer coefficients and powers one or two. -/
def H1 : Prop :=
  ∀ (I J : Type) [Fintype J] [DecidableEq J] (R : Finset I) (a : I → J → ℤ) (p : I → ℕ),
    (∀ i ∈ R, 1 ≤ p i ∧ p i ≤ 2) →
    (∀ U ⊆ R, ∑ i ∈ U, (p i + 1) ≤
      (U.biUnion fun i => univ.filter fun j => a i j ≠ 0).card + 1) →
    ∃ t : J →₀ ℕ, (∀ j, t j ≤ 1) ∧ t.degree = ∑ i ∈ R, p i ∧
      coeff t (∏ i ∈ R, (∑ j, C (a i j) * X j) ^ p i) ≠ 0

/-- Choose the split edges M. A v and W v are the edges and solid edges
at v. Each row corresponds to an edge with equal split-degree parities.
It cannot count its own solid edge when the endpoint degrees agree. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      ∀ S ⊆ R, S.Nonempty → ∃ T ⊂ S, δ S ≤ δ T + 1

section Algebra
variable {I J : Type}

/-- Subtracting constants from linear factors does not affect coefficients
in the top degree. This formulation also allows zero factors. -/
private lemma shift_top (s : Finset I) (L : I → MvPolynomial J ℤ) (b : I → ℤ)
    (hL : ∀ i, (L i).totalDegree ≤ 1) :
    (∏ i ∈ s, (L i - C (b i))).totalDegree ≤ s.card ∧
    (s.Nonempty → ((∏ i ∈ s, (L i - C (b i))) - ∏ i ∈ s, L i).totalDegree < s.card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    constructor
    · apply (totalDegree_mul _ _).trans
      have h := totalDegree_sub (L i) (C (b i))
      rw [totalDegree_C, max_eq_left (Nat.zero_le _)] at h
      have := hL i
      omega
    · intro _
      by_cases hs : s.Nonempty
      · let P := ∏ j ∈ s, (L j - C (b j))
        let Q := ∏ j ∈ s, L j
        rw [show (L i - C (b i)) * P - L i * Q =
          L i * (P - Q) - C (b i) * P by ring]
        apply lt_of_le_of_lt (totalDegree_sub _ _)
        apply max_lt
        · apply lt_of_le_of_lt (totalDegree_mul _ _)
          have h : (P - Q).totalDegree < s.card := ih.2 hs
          have := hL i
          omega
        · apply lt_of_le_of_lt (totalDegree_mul _ _)
          rw [totalDegree_C, zero_add]
          exact Nat.lt_succ_of_le ih.1
      · rw [not_nonempty_iff_eq_empty.mp hs]
        simp only [prod_empty, mul_one, sub_right_comm (L i), sub_self, zero_sub, card_empty]
        rw [← map_neg, totalDegree_C]
        decide

private lemma avoid [Fintype J] [DecidableEq J] (h : H1) (R : Finset I) (a : I → J → ℤ) (F : I → Finset ℤ)
    (hf : ∀ i ∈ R, 1 ≤ (F i).card ∧ (F i).card ≤ 2)
    (he : ∀ U ⊆ R, ∑ i ∈ U, ((F i).card + 1) ≤
      (U.biUnion fun i => univ.filter fun j => a i j ≠ 0).card + 1) :
    ∃ x : J → ℤ, (∀ j, x j = -1 ∨ x j = 1) ∧
      ∀ i ∈ R, (∑ j, a i j * x j) ∉ F i := by
  let L : I → MvPolynomial J ℤ := fun i => ∑ j, C (a i j) * X j
  have hL (i) : (L i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, totalDegree_X]
  obtain ⟨t, ht, hd, hc⟩ := h I J R a (fun i => (F i).card) hf he
  let S : Finset (Σ _ : I, ℤ) := R.sigma F
  let P := ∏ z ∈ S, (L z.1 - C z.2)
  let Q := ∏ z ∈ S, L z.1
  have hc' : coeff t Q ≠ 0 := by
    dsimp only [Q, S]
    rw [prod_sigma]
    simp only [prod_const]
    exact hc
  have hd' : t.degree = S.card := by rw [hd, show S = R.sigma F from rfl, card_sigma]
  obtain ⟨hP, hPQ⟩ := shift_top S (fun z => L z.1) (fun z => z.2) (fun z => hL z.1)
  have hn : coeff t P ≠ 0 := by
    by_cases hs : S.Nonempty
    · have hz : coeff t (P - Q) = 0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        rw [← Finsupp.degree_apply, hd']
        exact hPQ hs
      rw [coeff_sub, sub_eq_zero] at hz
      exact hz ▸ hc'
    · have heq : P = Q := by simp [P, Q, not_nonempty_iff_eq_empty.mp hs]
      rw [heq]; exact hc'
  have hdP : P.totalDegree = t.degree := by
    refine le_antisymm (hd'.symm ▸ hP) (le_of_not_gt fun hlt => hn ?_)
    apply coeff_eq_zero_of_totalDegree_lt
    rwa [← Finsupp.degree_apply]
  obtain ⟨x, hx, hxP⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P t hn hdP
    (fun _ => {(-1 : ℤ), 1}) (fun j => by simpa using Nat.lt_succ_of_le (ht j))
  refine ⟨x, fun j => by simpa using hx j, ?_⟩
  intro i hi hbad
  apply hxP
  dsimp only [P]
  rw [_root_.map_prod]
  apply Finset.prod_eq_zero (i := ⟨i, ∑ j, a i j * x j⟩) (by exact mem_sigma.mpr ⟨hi,hbad⟩)
  simp [L, _root_.map_sum]

end Algebra

section Recursion
variable {I J : Type} [Fintype J] [DecidableEq J]

/-- Solve all rows using the weaker, recursive deficit inequality.
In particular the unit of slack allowed by weighted expansion can be
used more than once, including in a connected support graph. -/
private lemma recursive_avoid (h : H1) (R : Finset I) (a : I → J → ℤ)
    (F : I → Finset ℤ) (cost : I → ℤ) (cols : I → Finset J)
    (hf : ∀ i ∈ R, 1 ≤ (F i).card ∧ (F i).card ≤ 2)
    (hc : ∀ i ∈ R, cost i = ((F i).card : ℤ) + 1)
    (ha : ∀ i ∈ R, ∀ j, j ∈ cols i ↔ a i j ≠ 0)
    (hd : let δ := fun S : Finset I => (∑ i ∈ S, cost i) - (S.biUnion cols).card
          ∀ S ⊆ R, S.Nonempty → ∃ T ⊂ S, δ S ≤ δ T + 1) :
    ∃ x : J → ℤ, (∀ j, x j = -1 ∨ x j = 1) ∧
      ∀ i ∈ R, (∑ j, a i j * x j) ∉ F i := by
  let N := fun S : Finset I => S.biUnion cols
  let δ := fun S : Finset I => (∑ i ∈ S, cost i) - (N S).card
  suffices ∀ S ⊆ R, ∃ x : J → ℤ, (∀ j, x j = -1 ∨ x j = 1) ∧
      ∀ i ∈ S, (∑ j, a i j * x j) ∉ F i from this R (Subset.refl _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases hs : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 1, fun _ => Or.inr rfl, by simp⟩
    obtain ⟨T₀, h₀, hδ₀⟩ := hd S hS hs
    obtain ⟨T, hT, hm⟩ := exists_max_image (S.powerset.filter fun A => A ⊂ S) δ
      ⟨T₀, mem_filter.mpr ⟨mem_powerset.mpr h₀.le,h₀⟩⟩
    have hT' := (mem_filter.mp hT).2
    have bound (V) (hv : V ⊆ S) : δ V ≤ δ T + 1 := by
      have aux (U) (hu : U ⊂ S) : δ U ≤ δ T :=
        hm U (mem_filter.mpr ⟨mem_powerset.mpr hu.le,hu⟩)
      by_cases he : V = S
      · rw [he]
        exact hδ₀.trans (add_le_add_left (aux _ h₀) _)
      · exact (aux V (Finset.ssubset_iff_subset_ne.mpr ⟨hv,he⟩)).trans (by omega)
    obtain ⟨x, hx, good⟩ := ih T hT' (hT'.le.trans hS)
    let B := N T
    let c := fun i => ∑ j : J, if j ∈ B then a i j * x j else 0
    let a' := fun i j => if j ∈ B then 0 else a i j
    let F' := fun i => (F i).image (fun b => b - c i)
    have cardF (i) : (F' i).card = (F i).card :=
      card_image_of_injective _ (fun _ _ heq => sub_left_inj.mp heq)
    have sub : S \ T ⊆ R := sdiff_subset.trans hS
    have expand (U) (hu : U ⊆ S \ T) :
        ∑ i ∈ U, ((F' i).card + 1) ≤
        (U.biUnion fun i => univ.filter fun j => a' i j ≠ 0).card + 1 := by
      have hUS : U ⊆ S := hu.trans sdiff_subset
      have hdj : Disjoint U T := disjoint_left.mpr fun i hi => (mem_sdiff.mp (hu hi)).2
      have hdiff : (U.biUnion fun i => univ.filter fun j => a' i j ≠ 0) =
          N (U ∪ T) \ B := by
        ext j
        have hNT : j ∈ N (U ∪ T) ↔ j ∈ N U ∨ j ∈ B := by
          simp only [N, B, union_biUnion, mem_union]
        rw [mem_sdiff, hNT, mem_biUnion]
        by_cases hj : j ∈ B
        · simp [a', hj]
        · simp only [mem_filter, mem_univ, true_and, a', hj, or_false,
            not_false_eq_true, and_true, N, mem_biUnion]
          exact exists_congr fun i => and_congr_right fun hi => (ha i (sub (hu hi)) j).symm
      have hsum : (∑ i ∈ U, cost i) = (↑(∑ i ∈ U, ((F' i).card + 1)) : ℤ) := by
        rw [Nat.cast_sum]
        apply sum_congr rfl
        intro i hi
        rw [hc i (sub (hu hi)), cardF, Nat.cast_add, Nat.cast_one]
      have hB : B ⊆ N (U ∪ T) := by
        intro j hj
        exact mem_biUnion.mpr <| (mem_biUnion.mp hj).imp fun i h =>
          ⟨mem_union_right _ h.1,h.2⟩
      have hb := bound _ (union_subset hUS hT'.le)
      dsimp only [δ] at hb
      rw [sum_union hdj, hsum] at hb
      rw [hdiff, card_sdiff_of_subset hB]
      change _ ≤ #(N (U ∪ T)) - #(N T) + 1
      omega
    obtain ⟨y, hy, good'⟩ := avoid h (S \ T) a' F'
      (fun i hi => by rw [cardF]; exact hf i (sub hi)) expand
    let z := fun j => if j ∈ B then x j else y j
    refine ⟨z, fun j => by dsimp [z]; split <;> [exact hx j; exact hy j], ?_⟩
    intro i hi
    by_cases hit : i ∈ T
    · have eq : ∑ j, a i j * z j = ∑ j, a i j * x j := by
        apply sum_congr rfl
        intro j _
        by_cases h0 : a i j = 0
        · simp [h0]
        have hj : j ∈ B := mem_biUnion.mpr ⟨i,hit,(ha i (hS hi) j).mpr h0⟩
        simp [z,hj]
      rw [eq]
      exact good i hit
    · intro hbad
      apply good' i (mem_sdiff.mpr ⟨hi,hit⟩)
      refine mem_image.mpr ⟨_,hbad,sub_eq_iff_eq_add.mpr ?_⟩
      dsimp only [c]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ B <;> simp [z,a',hj]

end Recursion

section Degrees

/-- A single sign changes the two colour degrees in opposite directions.
Both parities are governed entirely by the split edges. -/
private lemma counts {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n)))
    (x : Sym2 (Fin n) → ℤ) (hx : ∀ j, x j = -1 ∨ x j = 1)
    (b : Bool) (v : Fin n) :
    let c := fun (e : Sym2 (Fin n)) (i : Fin 2) =>
      if e ∈ M then decide (i = 0) else decide (x e = 1)
    let A := (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
    (colDeg G c b v : ℤ) = (A.card : ℤ) + (if b then 1 else (-1 : ℤ)) *
      (∑ f ∈ A \ M, x f) ∧ colDeg G c b v % 2 = (A ∩ M).card % 2 := by
  intro c A
  let k := fun e => (univ.filter fun i : Fin 2 => c e i = b).card
  have eq : colDeg G c b v = ∑ e ∈ A, k e := by
    dsimp only [A]
    rw [sum_image]
    · rfl
    intro u _ w _ he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    · exact h.2.trans h.1
  have one (e) (he : e ∈ M) : k e = 1 := by
    cases b <;> simp only [k,c,if_pos he] <;> decide
  have two (e) (he : e ∉ M) :
      (k e : ℤ) = 1 + (if b then 1 else (-1 : ℤ)) * x e ∧ k e % 2 = 0 := by
    rcases hx e with h|h <;> cases b <;> simp only [k,c,if_neg he,h] <;> decide
  have decomp : ∑ e ∈ A, k e = (A ∩ M).card + ∑ e ∈ A \ M, k e := by
    rw [← sum_inter_add_sum_sdiff A M k]
    congr 1
    exact (sum_congr rfl (fun e he => one e (mem_inter.mp he).2)).trans (by simp)
  rw [eq, decomp]
  constructor
  · have sumW : (∑ e ∈ A \ M, (k e : ℤ)) = ((A \ M).card : ℤ) +
        (if b then 1 else (-1 : ℤ)) * ∑ e ∈ A \ M, x e := by
      calc
        _ = ∑ e ∈ A \ M, (1 + (if b then 1 else (-1 : ℤ)) * x e) :=
          sum_congr rfl fun e he => (two e (mem_sdiff.mp he).2).1
        _ = _ := by rw [sum_add_distrib, mul_sum]; simp
    rw [Nat.cast_add, Nat.cast_sum, sumW]
    have h := card_inter_add_card_sdiff A M
    omega
  · have h : 2 ∣ (∑ e ∈ A \ M, k e) :=
      Finset.dvd_sum fun e he => Nat.dvd_of_mod_eq_zero (two e (mem_sdiff.mp he).2).2
    have := Nat.mod_eq_zero_of_dvd h
    omega

end Degrees

/-- In a simple graph the only common incident edge at adjacent
vertices u and v is their own edge. Its coefficient is the difference
of the original degrees if solid and zero if split. -/
private lemma support_row {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n)))
    (u v : Fin n) (huv : G.Adj u v) (f : Sym2 (Fin n)) :
    let A := fun w => (univ.filter fun z => G.Adj w z).image (fun z => s(w,z))
    let W := fun w => A w \ M
    let D := (↑(A u).card : ℤ) - (A v).card
    f ∈ ((W u ∪ W v).filter fun g => g ≠ s(u,v) ∨ (A u).card ≠ (A v).card) ↔
      (if f ∈ W u then (1 : ℤ) else 0) - (if f ∈ W v then 1 else 0) +
        (if f = s(u,v) then (if s(u,v) ∈ M then 0 else D) else 0) ≠ 0 := by
  intro A W D
  rw [mem_filter, mem_union]
  by_cases hf : f = s(u,v)
  · subst f
    have ha : s(u,v) ∈ A u := mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,huv⟩,rfl⟩
    have hb : s(u,v) ∈ A v := mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _,huv.symm⟩,
      Sym2.eq_swap⟩
    by_cases hm : s(u,v) ∈ M <;> simp [W,ha,hb,hm,D,sub_eq_zero]
  · have aux (ha : f ∈ W u) (hb : f ∈ W v) : False := by
      obtain ⟨w,_,hw⟩ := mem_image.mp (mem_sdiff.mp ha).1
      obtain ⟨z,_,hz⟩ := mem_image.mp (mem_sdiff.mp hb).1
      rcases Sym2.eq_iff.mp (hw.trans hz.symm) with h|h
      · exact huv.ne h.1
      · exact hf (hw.symm.trans (by rw [h.2]))
    by_cases ha : f ∈ W u
    · simp [ha,show f ∉ W v from aux ha,hf]
    · by_cases hb : f ∈ W v <;> simp [ha,hb,hf]

private lemma dot_row {J : Type} [Fintype J] [DecidableEq J]
    (U V : Finset J) (e : J) (D : ℤ) (x : J → ℤ) :
    (∑ f, ((if f ∈ U then (1 : ℤ) else 0) - (if f ∈ V then 1 else 0) +
      (if f = e then D else 0)) * x f) =
        (∑ f ∈ U, x f) - (∑ f ∈ V, x f) + D * x e := by
  simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_sub_distrib]
  simp

private lemma forbidden {D L x : ℤ} (hx : x = -1 ∨ x = 1) (m : Prop) [Decidable m]
    (b : Bool) (used : ¬m → decide (x = 1) = b)
    (h : L + (if m then 0 else D) * x ∉ (if m then ({D,-D} : Finset ℤ) else {0})) :
    D + (if b then 1 else (-1 : ℤ)) * L ≠ 0 := by
  by_cases hm : m
  · simp [hm] at h
    cases b <;> simp <;> omega
  · rw [← used hm]
    rcases hx with rfl | rfl <;> simp [hm] at h ⊢ <;> omega

private lemma sizes (m : Prop) [Decidable m] (u v : ℕ) :
    let D := (u : ℤ) - v
    let F := if m then ({D,-D} : Finset ℤ) else {0}
    (1 ≤ F.card ∧ F.card ≤ 2) ∧
      (if m ∧ u ≠ v then 3 else (2 : ℤ)) = (F.card : ℤ) + 1 := by
  intro D F
  by_cases hm : m
  · by_cases he : u = v
    · subst v; simp [F, D, hm]
    · have hne : D ≠ -D := by dsimp [D]; omega
      simp [F, hm, he, hne]
  · simp [F, hm]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_08809.main := by
  intro h1 h2 n G hG hK
  obtain ⟨M,hM⟩ := h2 n G hG hK
  let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
  let W := fun v => A v \ M
  let P := fun v => (A v ∩ M).card % 2
  let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
    u < v ∧ G.Adj u v ∧ P u = P v
  let cost := fun (e : Fin n × Fin n) =>
    if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
  let cols := fun (e : Fin n × Fin n) =>
    (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
  let D := fun e : Fin n × Fin n => ((A e.1).card : ℤ) - (A e.2).card
  let F := fun e : Fin n × Fin n =>
    if s(e.1,e.2) ∈ M then ({D e, -D e} : Finset ℤ) else {0}
  let a := fun (e : Fin n × Fin n) (f : Sym2 (Fin n)) =>
    (if f ∈ W e.1 then (1 : ℤ) else 0) - (if f ∈ W e.2 then 1 else 0) +
    (if f = s(e.1,e.2) then (if s(e.1,e.2) ∈ M then 0 else D e) else 0)
  obtain ⟨x,hx,good⟩ := recursive_avoid h1 R a F cost cols
    (fun e _ => (sizes (s(e.1,e.2) ∈ M) (A e.1).card (A e.2).card).1)
    (fun e _ => (sizes (s(e.1,e.2) ∈ M) (A e.1).card (A e.2).card).2)
    (fun e he f => support_row G M e.1 e.2 (mem_filter.mp he).2.2.1 f) hM
  let c := fun (e : Sym2 (Fin n)) (i : Fin 2) =>
    if e ∈ M then decide (i = 0) else decide (x e = 1)
  have ordered (u v : Fin n) (huv : G.Adj u v) (hlt : u < v) (b : Bool)
      (used : ∃ i, c s(u,v) i = b) : colDeg G c b u ≠ colDeg G c b v := by
    intro he
    have hu := counts G M x hx b u
    have hv := counts G M x hx b v
    have hp : P u = P v := hu.2.symm.trans ((congrArg (· % 2) he).trans hv.2)
    have hr : (u,v) ∈ R := mem_filter.mpr ⟨mem_univ _,hlt,huv,hp⟩
    have hrow := good (u,v) hr
    change (∑ f, ((if f ∈ W u then (1 : ℤ) else 0) - (if f ∈ W v then 1 else 0) +
      (if f = s(u,v) then (if s(u,v) ∈ M then 0 else D (u,v)) else 0)) * x f) ∉
      (if s(u,v) ∈ M then ({D (u,v),-D (u,v)} : Finset ℤ) else {0}) at hrow
    rw [dot_row] at hrow
    have hu' (hm : s(u,v) ∉ M) : decide (x s(u,v) = 1) = b := by
      obtain ⟨i,hi⟩ := used
      simpa [c,hm] using hi
    apply forbidden (hx s(u,v)) (s(u,v) ∈ M) b hu' hrow
    have hdeg := congrArg (Nat.cast : ℕ → ℤ) he
    let q : ℤ := if b then 1 else -1
    change (↑(colDeg G c b u) : ℤ) = ↑(colDeg G c b v) at hdeg
    have hdu : (↑(colDeg G c b u) : ℤ) = ↑(A u).card + q * ∑ f ∈ W u, x f := hu.1
    have hdv : (↑(colDeg G c b v) : ℤ) = ↑(A v).card + q * ∑ f ∈ W v, x f := hv.1
    rw [hdu,hdv] at hdeg
    change ((A u).card : ℤ) - (A v).card + q * _ = 0
    rw [mul_sub]
    omega
  refine ⟨c, fun u v huv b used => ?_⟩
  rcases lt_or_gt_of_ne huv.ne with h | h
  · exact ordered u v huv h b used
  · apply Ne.symm (ordered v u huv.symm h b ?_)
    rw [Sym2.eq_swap]
    exact used

end OMA.R_arxiv_2208_08809_R2
