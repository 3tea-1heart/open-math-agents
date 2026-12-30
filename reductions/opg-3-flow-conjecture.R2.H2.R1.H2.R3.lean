import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1

-- Reduction opg-3-flow-conjecture.R2.H2.R1.H2.R3 of step opg-3-flow-conjecture.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R3

open Finset

/-- Consider a triangle-free simple five-regular graph with every positive
cut of size at least four and at least five monochromatic edges in every
two-coloring. Suppose that deleting any edge admits a signing P. Find an edge
and an optimal signing for that deletion for which no two disjoint tight sets
separate its ends. Loops and vertices of degree zero are inert.

In P the singleton and complementary cuts force values zero at the two
ends and all isolates, and values plus or minus one elsewhere. The cut
slack after deletion is twice k. Tight sets are those with k equal to zero. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
    let c (i : E) (S : Finset V) : ℕ :=
      if (t i ∈ S ∧ h i ∉ S) ∨ (h i ∈ S ∧ t i ∉ S) then 1 else 0
    let D (S : Finset V) := ∑ i, c i S
    (∀ v, D {v} = 0 ∨ D {v} = 5) →
    (∀ S, D S = 0 ∨ 4 ≤ D S) →
    (∀ i j, t i ≠ h i → ((t j = t i ∧ h j = h i) ∨ (t j = h i ∧ h j = t i)) → j = i) →
    (∀ b : V → ℤ, (∀ v, b v = 1 ∨ b v = -1) →
      5 ≤ (univ.filter fun i => t i ≠ h i ∧ b (t i) = b (h i)).card) →
    let adj (x z : V) := ∃ j, (t j = x ∧ h j = z) ∨ (t j = z ∧ h j = x)
    (¬ ∃ (e : E) (z : V), t e ≠ h e ∧ z ≠ t e ∧ z ≠ h e ∧ adj (t e) z ∧ adj (h e) z) →
    let P (i : E) (r : V → ℤ) := (∑ v, r v) = 0 ∧
      ∀ S : Finset V, ∃ k : ℕ, (D S : ℤ) = (c i S : ℤ) + 3 * (∑ v ∈ S, r v) + 2 * (k : ℤ)
    let cost (r : V → ℤ) := (univ.filter fun i => r (t i) = r (h i)).card
    (∃ i, t i ≠ h i) → (∀ i, t i ≠ h i → ∃ r, P i r) →
    ∃ (e : E) (s : V → ℤ), t e ≠ h e ∧ P e s ∧
    (∀ r, P e r → cost s ≤ cost r) ∧
    let tight (U : Finset V) := (D U : ℤ) = (c e U : ℤ) + 3 * (∑ v ∈ U, s v)
    ∀ X Y, t e ∈ X → h e ∉ X → h e ∈ Y → t e ∉ Y →
      tight X → tight Y → (X ∩ Y).Nonempty

/-- Here triangles are allowed. For an optimal signing the smallest tight
sets through the respective ends may overlap. Then either a common vertex
adjacent to the symmetric difference hits every set inside the union
containing both ends with slack four, or one can strictly improve the minimum
overlap by choosing a new optimal signing on the same or an incident edge.
The latter includes the case when one end forces the other in all tight sets. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
    let c (i : E) (S : Finset V) : ℕ :=
      if (t i ∈ S ∧ h i ∉ S) ∨ (h i ∈ S ∧ t i ∉ S) then 1 else 0
    let D (S : Finset V) := ∑ i, c i S
    (∀ v, D {v} = 0 ∨ D {v} = 5) →
    (∀ S, D S = 0 ∨ 4 ≤ D S) →
    (∀ i j, t i ≠ h i → ((t j = t i ∧ h j = h i) ∨ (t j = h i ∧ h j = t i)) → j = i) →
    (∀ b : V → ℤ, (∀ v, b v = 1 ∨ b v = -1) →
      5 ≤ (univ.filter fun i => t i ≠ h i ∧ b (t i) = b (h i)).card) →
    let P (i : E) (r : V → ℤ) := (∑ v, r v) = 0 ∧
      ∀ S : Finset V, ∃ k : ℕ, (D S : ℤ) = (c i S : ℤ) + 3 * (∑ v ∈ S, r v) + 2 * (k : ℤ)
    let cost (r : V → ℤ) := (univ.filter fun i => r (t i) = r (h i)).card
    (∀ i, t i ≠ h i → ∃ r, P i r) →
    ∀ (e : E) (s : V → ℤ), t e ≠ h e → P e s → (∀ r, P e r → cost s ≤ cost r) →
    let tight (i : E) (r : V → ℤ) (U : Finset V) := (D U : ℤ) = (c i U : ℤ) + 3 * (∑ v ∈ U, r v)
    ∀ X Y, t e ∈ X → h e ∉ X → h e ∈ Y → t e ∉ Y →
      tight e s X → tight e s Y →
      (∀ U, t e ∈ U → tight e s U → X ⊆ U) →
      (∀ U, h e ∈ U → tight e s U → Y ⊆ U) → (X ∩ Y).Nonempty →
      (∃ z ∈ X ∩ Y, (∃ w j, ((w ∈ X ∧ w ∉ Y) ∨ (w ∈ Y ∧ w ∉ X)) ∧
        ((t j = z ∧ h j = w) ∨ (t j = w ∧ h j = z))) ∧
        ∀ W : Finset V, W ⊆ X ∪ Y → t e ∈ W → h e ∈ W →
          (D W : ℤ) = 3 * (∑ v ∈ W, s v) + 4 → z ∈ W)
      ∨ (∃ (f : E) (r : V → ℤ), t f ≠ h f ∧
        (t f = t e ∨ t f = h e ∨ h f = t e ∨ h f = h e) ∧
        P f r ∧ (∀ q, P f q → cost r ≤ cost q) ∧
        ∀ A B, t f ∈ A → h f ∉ A → h f ∈ B → t f ∉ B →
          tight f r A → tight f r B → (X ∩ Y).card < (A ∩ B).card)

open OMA.S_opg_3_flow_conjecture (EdgeConnected)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2_H2_R1.H2 := by
  classical
  intro firstH secondH V E _ _ _ t₀ h₀ conn _

  -- Work on the original finite types throughout. A loop fills the slot of
  -- an edge lost to splitting or contraction and has zero cut contribution.
  let hits (u v : V) (S : Finset V) : ℕ :=
    if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then 1 else 0

  let d (t h : E → V) (S : Finset V) := ∑ e, hits (t e) (h e) S

  let good (t h : E → V) := ∀ S, d t h S % 2 = 1 → 5 ≤ d t h S

  let active (t h : E → V) := univ.filter fun i => t i ≠ h i

  let net (u w v : V) (r : ZMod 3) := (if u = v then r else 0) - (if w = v then r else 0)

  let bal (t h : E → V) (f : E → ZMod 3) := ∀ v, ∑ i, net (t i) (h i) v (f i) = 0

  let ok (t h : E → V) := ∃ f, (∀ i, f i ≠ 0) ∧ bal t h f

  -- Minimize the number of nonloops over graphs without odd cuts below five.
  -- This class permits splitting even when a small even cut is created.
  let crit (t h : E → V) := good t h ∧ ¬ ok t h ∧
    ∀ a b : E → V, good a b → (active a b).card < (active t h).card → ok a b

  have d_compl (t h : E → V) (S : Finset V) : d t h Sᶜ = d t h S := by
    apply sum_congr rfl
    intro i _
    by_cases a : t i ∈ S <;> by_cases b : h i ∈ S <;> simp [hits,a,b]

  have d_sub (t h : E → V) (S U : Finset V) :
      d t h (S ∩ U) + d t h (S ∪ U) ≤ d t h S + d t h U := by
    unfold d
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases a : t i ∈ S <;> by_cases b : h i ∈ S <;>
      by_cases c : t i ∈ U <;> by_cases d' : h i ∈ U <;> simp [hits,a,b,c,d']

  have d_diff (t h : E → V) (S U : Finset V) (e : E)
      (he : (t e ∈ S ∩ U ∧ h e ∉ S ∪ U) ∨ (h e ∈ S ∩ U ∧ t e ∉ S ∪ U)) :
      d t h (S \ U) + d t h (U \ S) + 2 ≤ d t h S + d t h U := by
    unfold d
    rw [← sum_add_distrib, ← sum_add_distrib]
    conv_lhs => rhs; rw [show (2 : ℕ) = ∑ i : E, if i = e then 2 else 0 by simp]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases eq : i = e
    · subst i
      simp only [mem_inter,mem_union,not_or] at he
      rcases he with ⟨⟨a,b⟩,c,d⟩|⟨⟨a,b⟩,c,d⟩ <;> simp [hits,a,b,c,d]
    · by_cases a : t i ∈ S <;> by_cases b : h i ∈ S <;>
        by_cases c : t i ∈ U <;> by_cases d' : h i ∈ U <;> simp [hits,a,b,c,d',eq]

  have d_parity (t h : E → V) (S U : Finset V) :
      (d t h (S ∩ U) + d t h (S \ U)) % 2 = d t h S % 2 := by
    let f (i : E) := if (t i ∈ S ∧ h i ∈ S) then hits (t i) (h i) U else 0
    have eq : d t h (S ∩ U) + d t h (S \ U) = d t h S + 2 * ∑ i, f i := by
      unfold d
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases a : t i ∈ S <;> by_cases b : h i ∈ S <;>
        by_cases c : t i ∈ U <;> by_cases d' : h i ∈ U <;> simp [f,hits,a,b,c,d']
    omega

  -- Two five-cuts sharing an incident edge on the far side of a vertex
  -- uncross to another five-cut on that side.
  have tight_union {t h : E → V} (g : good t h) {S U : Finset V}
      (hs : d t h S = 5) (hu : d t h U = 5)
      (e : E) (he : (t e ∈ S ∩ U ∧ h e ∉ S ∪ U) ∨ (h e ∈ S ∩ U ∧ t e ∉ S ∪ U)) :
      d t h (S ∪ U) = 5 := by
    have p := d_sub t h S U
    have q := d_diff t h S U e he
    have a := d_parity t h S U
    have b := d_parity t h U S
    rw [inter_comm U S] at b
    have c := d_parity t h (S ∪ U) S
    have eq : (S ∪ U) \ S = U \ S := by ext i; simp; tauto
    rw [union_inter_cancel_left, eq] at c
    have l := g (S ∩ U)
    have r := g (S ∪ U)
    have k := g (S \ U)
    have m := g (U \ S)
    omega

  have omit_vertex (t h : E → V) {S : Finset V} {v : V} (hv : v ∉ S)
      (all : ∀ i, hits (t i) (h i) {v} = 1 →
         (t i = v ∧ h i ∈ S) ∨ (h i = v ∧ t i ∈ S)) :
      d t h S = d t h (insert v S) + d t h {v} := by
    unfold d
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    specialize all i
    by_cases a : t i = v <;> by_cases b : h i = v <;>
      by_cases c : t i ∈ S <;> by_cases d' : h i ∈ S <;>
        simp [hits,a,b,c,d',hv] at all ⊢

  have incident_iff {x y v : V} {S : Finset V} (hv : v ∉ S)
      (inc : hits x y {v} = 1) :
      hits x y S = 1 ↔ (x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S) := by
    simp only [hits,mem_singleton] at inc
    split at inc <;> rename_i h
    · rcases h with ⟨rfl,ne⟩ | ⟨rfl,ne⟩ <;> simp [hits,hv,ne]
    · contradiction

  have tight_cover {t h : E → V} (g : good t h) {v : V} {e : E}
      (inc : hits (t e) (h e) {v} = 1)
      (block : ∀ i, e ≠ i → hits (t i) (h i) {v} = 1 →
        ∃ S : Finset V, v ∉ S ∧ d t h S = 5 ∧ hits (t e) (h e) S = 1 ∧
          hits (t i) (h i) S = 1) : d t h {v} = 5 := by
    have more : ∃ i, e ≠ i ∧ hits (t i) (h i) {v} = 1 := by
      by_contra! hn
      have eq : d t h {v} = 1 := by
        unfold d
        rw [sum_eq_single e, inc]
        · intro i _ hi
          have e' := hn i (Ne.symm hi)
          unfold hits at *
          split at e' <;> simp_all
        · simp
      have := g {v}
      omega
    obtain ⟨i,hi,hi'⟩ := more
    let sets := univ.filter fun S : Finset V =>
      v ∉ S ∧ d t h S = 5 ∧ hits (t e) (h e) S = 1
    have ine : sets.Nonempty := by
      obtain ⟨S,a,b,c,_⟩ := block i hi hi'
      exact ⟨S,mem_filter.mpr ⟨mem_univ _,a,b,c⟩⟩
    obtain ⟨S,hS,hmax⟩ := exists_max_image sets card ine
    obtain ⟨_,hv,ds,se⟩ := mem_filter.mp hS
    have inside (j : E) (hj : hits (t j) (h j) {v} = 1) :
        (t j = v ∧ h j ∈ S) ∨ (h j = v ∧ t j ∈ S) := by
      have hh : hits (t j) (h j) S = 1 := by
        by_cases ej : e = j
        · exact ej ▸ se
        obtain ⟨U,vu,du,ue,uj⟩ := block j ej hj
        have common : (t e ∈ S ∩ U ∧ h e ∉ S ∪ U) ∨ (h e ∈ S ∩ U ∧ t e ∉ S ∪ U) := by
          have a := (incident_iff hv inc).mp se
          have b := (incident_iff vu inc).mp ue
          simp only [mem_inter, mem_union, not_or]
          grind only
        have hu := tight_union g ds du e common
        have hu' : S ∪ U ∈ sets := by
          refine mem_filter.mpr ⟨mem_univ _,by simp [hv,vu],hu,?_⟩
          apply (incident_iff (by simp [hv,vu]) inc).mpr
          have a := (incident_iff hv inc).mp se
          simp only [mem_union]
          tauto
        have eq : S = S ∪ U := eq_of_subset_of_card_le subset_union_left (hmax _ hu')
        have us : U ⊆ S := by
          intro z hz
          exact eq.symm ▸ (mem_union.mpr (Or.inr hz) : z ∈ S ∪ U)
        apply (incident_iff hv hj).mpr
        rcases (incident_iff vu hj).mp uj with ⟨a,b⟩|⟨a,b⟩
        · exact Or.inl ⟨a,us b⟩
        · exact Or.inr ⟨a,us b⟩
      exact (incident_iff hv hj).mp hh
    have diff := omit_vertex t h hv inside
    have low := g (insert v S)
    have high := g {v}
    have pos : 1 ≤ d t h {v} := by
      rw [← inc]; exact single_le_sum
        (f := fun i => hits (t i) (h i) {v}) (fun i _ => Nat.zero_le _) (mem_univ e)
    omega

  have two_sum {M : Type} [AddCommMonoid M] (f : E → M) {i j : E} (ij : i ≠ j) :
      ∑ k, f k = (∑ k ∈ (univ.erase i).erase j, f k) + (f i + f j) := by
    have hj := sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨ij.symm,mem_univ j⟩)
    rw [add_comm (f i), ← add_assoc, hj, sum_erase_add _ _ (mem_univ i)]

  let endAt (u w v : V) := if u = v then w else u
  let toward (u v : V) (r : ZMod 3) := if u = v then -r else r

  have nloop {u w v : V} (a : hits u w {v} = 1) : u ≠ w := by
    rintro rfl
    simp [hits] at a

  have end_hits {u w v : V} (a : hits u w {v} = 1) (S : Finset V) :
      hits u w S = hits (endAt u w v) v S := by
    simp only [hits,mem_singleton] at a
    split at a <;> rename_i h
    · rcases h with ⟨rfl,ne⟩|⟨rfl,ne⟩
      · simp [endAt,hits,or_comm]
      · simp [endAt,ne]
    · contradiction

  have end_net {u w v : V} (a : hits u w {v} = 1) (z : V) (r : ZMod 3) :
      net u w z (toward u v r) = net (endAt u w v) v z r := by
    simp only [hits,mem_singleton] at a
    split at a <;> rename_i h
    · rcases h with ⟨rfl,ne⟩|⟨rfl,ne⟩
      · simp only [endAt,toward,if_true,net]
        split_ifs <;> abel
      · simp [endAt,ne,toward]
    · contradiction

  have together (u w v : V) (S : Finset V) :
      hits u v S + hits w v S = hits u w S + 2 * (hits u v S * hits w v S) := by
    by_cases a : u ∈ S <;> by_cases b : w ∈ S <;> by_cases c : v ∈ S <;> simp [hits,a,b,c]

  -- Join the far endpoints of two incident edges. The cut drops by two
  -- precisely when both of them were crossing.
  have cut_split {t h : E → V} {i j : E} {v : V} (ij : i ≠ j)
      (ai : hits (t i) (h i) {v} = 1) (aj : hits (t j) (h j) {v} = 1)
      (a b : E → V) (hi : a i = endAt (t i) (h i) v) (ki : b i = endAt (t j) (h j) v)
      (hj : a j = b j) (rest : ∀ k, k ≠ i → k ≠ j → a k = t k ∧ b k = h k)
      (S : Finset V) : d t h S = d a b S + 2 * (hits (t i) (h i) S * hits (t j) (h j) S) := by
    unfold d
    rw [two_sum _ ij, two_sum (fun e => hits (a e) (b e) S) ij]
    have eq : (∑ k ∈ (univ.erase i).erase j, hits (a k) (b k) S) =
        ∑ k ∈ (univ.erase i).erase j, hits (t k) (h k) S := by
      apply sum_congr rfl
      intro k hk
      have r := rest k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
      rw [r.1,r.2]
    rw [eq,hi,ki,hj,show hits (b j) (b j) S = 0 by simp [hits],add_zero,end_hits ai,end_hits aj,
      together,add_assoc]

  have lift_split {t h : E → V} {i j : E} {v : V} (ij : i ≠ j)
      (ai : hits (t i) (h i) {v} = 1) (aj : hits (t j) (h j) {v} = 1)
      (a b : E → V) (hi : a i = endAt (t i) (h i) v) (ki : b i = endAt (t j) (h j) v)
      (hj : a j = b j) (rest : ∀ k, k ≠ i → k ≠ j → a k = t k ∧ b k = h k)
      (sol : ok a b) : ok t h := by
    obtain ⟨f,fn,fb⟩ := sol
    let g (k : E) := if k = i then toward (t i) v (f i)
      else if k = j then toward (t j) v (-f i) else f k
    refine ⟨g,?_,?_⟩
    · intro k
      unfold g toward
      split_ifs <;> simp [fn]
    · intro z
      have eq : (∑ k ∈ (univ.erase i).erase j, net (t k) (h k) z (g k)) =
          ∑ k ∈ (univ.erase i).erase j, net (a k) (b k) z (f k) := by
        apply sum_congr rfl
        intro k hk
        have p := (mem_erase.mp (mem_erase.mp hk).2).1
        have q := (mem_erase.mp hk).1
        have r := rest k p q
        simp [g,p,q,r.1,r.2]
      rw [← fb z, two_sum (fun e => net (t e) (h e) z (g e)) ij,
        two_sum (fun e => net (a e) (b e) z (f e)) ij, eq, hi, ki,hj]
      congr 1
      simp only [g, if_true, if_neg ij.symm, end_net ai, end_net aj]
      unfold net
      split_ifs <;> abel

  have small_cut {t h : E → V} (bad : ¬ good t h) (v : V) :
      ∃ S : Finset V, v ∉ S ∧ d t h S % 2 = 1 ∧ d t h S < 5 := by
    unfold good at bad
    push Not at bad
    obtain ⟨S,e,p⟩ := bad
    by_cases hv : v ∈ S
    · exact ⟨Sᶜ,by simp [hv],by rwa [d_compl],by rwa [d_compl]⟩
    · exact ⟨S,hv,e,p⟩

  -- If splitting is blocked, one five-cut must separate both edges
  -- from their common vertex. Uncross these witnesses about a fixed edge.
  have block_split {t h : E → V} (c : crit t h) {i j : E} {v : V} (ij : i ≠ j)
      (ai : hits (t i) (h i) {v} = 1) (aj : hits (t j) (h j) {v} = 1) :
      ∃ S : Finset V, v ∉ S ∧ d t h S = 5 ∧ hits (t i) (h i) S = 1 ∧
        hits (t j) (h j) S = 1 := by
    let a (k : E) := if k = i then endAt (t i) (h i) v else t k
    let b (k : E) := if k = i then endAt (t j) (h j) v else if k = j then t j else h k
    have hi : a i = endAt (t i) (h i) v := by simp [a]
    have ki : b i = endAt (t j) (h j) v := by simp [b]
    have hj : a j = b j := by simp [a,b,ij.symm]
    have rest : ∀ k, k ≠ i → k ≠ j → a k = t k ∧ b k = h k := by
      intro k p q
      simp [a,b,p,q]
    have lt : (active a b).card < (active t h).card := by
      apply card_lt_card
      constructor
      · intro k hk
        have ne := (mem_filter.mp hk).2
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases p : k = i
        · subst k
          exact nloop ai
        by_cases q : k = j
        · subst k
          exact nloop aj
        rw [(rest k p q).1,(rest k p q).2] at ne
        exact ne
      · intro sub
        exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j,nloop aj⟩))).2 hj
    have bad : ¬ good a b := fun g => c.2.1 (lift_split ij ai aj a b hi ki hj rest (c.2.2 a b g lt))
    obtain ⟨S,vs,p,k⟩ := small_cut bad v
    have eq := cut_split ij ai aj a b hi ki hj rest S
    have lo := c.1 S
    refine ⟨S,vs,?_⟩
    unfold hits at eq ⊢
    split_ifs at eq ⊢ <;> omega

  have regular {t h : E → V} (c : crit t h) {v : V} {i : E} (ai : hits (t i) (h i) {v} = 1) :
      d t h {v} = 5 :=
    tight_cover c.1 ai (fun _ ij aj => block_split c ij ai aj)

  have critical_exists {t h : E → V} (g : good t h) (bad : ¬ ok t h) :
      ∃ a b : E → V, crit a b := by
    classical
    have ex : ∃ n : ℕ, ∃ a b : E → V, good a b ∧ ¬ ok a b ∧ (active a b).card = n :=
      ⟨_,t,h,g,bad,rfl⟩
    obtain ⟨a,b,ag,ab,ae⟩ := Nat.find_spec ex
    refine ⟨a,b,ag,ab,?_⟩
    intro u w ug ult
    by_contra ub
    exact (Nat.find_min' ex ⟨u,w,ug,ub,rfl⟩).not_gt (ae ▸ ult)

  let hole (t h : E → V) (e : E) (f : E → ZMod 3) :=
    bal t h f ∧ f e = 0 ∧ ∀ i, i ≠ e → f i ≠ 0

  have merge_ok {t h : E → V} (g : good t h) (m : V → V) : good (fun i => m (t i)) (fun i => m (h i)) := by
    intro S
    have eq : d (fun i => m (t i)) (fun i => m (h i)) S =
        d t h (univ.filter fun v => m v ∈ S) := by
      apply sum_congr rfl
      intro i _
      simp [hits]
    rw [eq]
    apply g

  -- Contract the ends of e. Pulling the solution back leaves just two
  -- possible imbalances. Adjusting e removes both, forcing its new value to zero.
  have away {t h : E → V} (c : crit t h) {e : E} (ne : t e ≠ h e) :
      ∃ f : E → ZMod 3, (∀ i, f i ≠ 0) ∧ ∀ v, v ≠ t e → v ≠ h e →
        ∑ i, net (t i) (h i) v (f i) = 0 := by
    let m (u : V) := if u = t e then h e else u
    have sm : (active (fun i => m (t i)) (fun i => m (h i))).card < (active t h).card := by
      apply card_lt_card
      constructor
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,fun p => (mem_filter.mp hi).2 (congrArg m p)⟩
      · intro sub
        exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ e,ne⟩))).2 (by simp [m])
    obtain ⟨f,fn,fb⟩ := c.2.2 _ _ (merge_ok c.1 m) sm
    refine ⟨f,fn,?_⟩
    intro v vx vy
    have eq (w : V) : m w = v ↔ w = v := by
      by_cases p : w = t e
      · simp [m,p,vy.symm,vx.symm]
      · simp [m,p]
    simpa only [net,eq] using fb v

  have via_total {t h : E → V} {f : E → ZMod 3} (y : V)
      (rest : ∀ v, v ≠ y → ∑ i, net (t i) (h i) v (f i) = 0) : bal t h f := by
    have tot : ∑ v, ∑ i, net (t i) (h i) v (f i) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      simp [net,sum_sub_distrib]
    rw [sum_eq_single y (fun v _ ne => rest v ne) (by simp)] at tot
    intro v
    by_cases h : v = y
    · exact h.symm ▸ tot
    · exact rest v h

  have one_hole {t h : E → V} (c : crit t h) {e : E} (ne : t e ≠ h e) : ∃ f, hole t h e f := by
    obtain ⟨f,fn,fa⟩ := away c ne
    let q := ∑ i ∈ univ.erase e, net (t i) (h i) (t e) (f i)
    let g (i : E) := if i = e then -q else f i
    have nz : ∀ i, i ≠ e → g i ≠ 0 := by intro i p; simp [g,p,fn]
    have bg : bal t h g := by
      apply via_total (h e)
      intro v vy
      have eq : (∑ i ∈ univ.erase e, net (t i) (h i) v (g i)) =
          ∑ i ∈ univ.erase e, net (t i) (h i) v (f i) := by
        apply sum_congr rfl
        intro i hi
        simp [g,(mem_erase.mp hi).1]
      rw [← sum_erase_add _ _ (mem_univ e),eq]
      by_cases vx : v = t e
      · subst v
        rw [show g e = -q by simp [g]]
        change q + net (t e) (h e) (t e) (-q) = 0
        simp [net,ne.symm]
      · have b := fa v vx vy
        rw [← sum_erase_add _ _ (mem_univ e)] at b
        simpa only [net,if_neg (Ne.symm vx),if_neg vy.symm] using b
    refine ⟨g,bg,?_,nz⟩
    by_contra he
    apply c.2.1
    refine ⟨g,fun i => ?_,bg⟩
    by_cases p : i = e
    · exact p.symm ▸ he
    · exact nz i p

  let carry (t h : E → V) (f : E → ZMod 3) (P : Finset E) (u w : V) (r : ZMod 3) :=
    ∀ z, ∑ i ∈ P, net (t i) (h i) z (f i) = net u w z r

  have flip_add {i j z : V} {r s : ZMod 3} :
      net i j z (r+s) = net i j z r + net i j z s := by
    unfold net
    split_ifs <;> abel

  have net_sym (x y z : V) (r : ZMod 3) : net x y z r = net y x z (-r) := by
    unfold net
    split_ifs <;> abel

  -- Adding a second copy of a subflow reverses its nonzero values modulo
  -- three. A transfer between the ends would therefore fill the missing edge.
  have no_transfer {t h : E → V} (c : crit t h) {e : E} {f : E → ZMod 3} (hf : hole t h e f)
      {P : Finset E} {r : ZMod 3} (nr : r ≠ 0) (send : carry t h f P (t e) (h e) r) : False := by
    let g (i : E) := f i + ((if i ∈ P then f i else 0) + if i = e then -r else 0)
    have twice : ∀ x : ZMod 3, x ≠ 0 → x+x ≠ 0 := by decide
    apply c.2.1
    refine ⟨g,?_,?_⟩
    · intro i
      by_cases k : i = e
      · subst i; simp [g,hf.2.1,nr]
      have nz := hf.2.2 i k
      by_cases p : i ∈ P
      · simpa [g,k,p] using twice (f i) nz
      · simp [g,k,p,nz]
    · intro z
      have eq (u v : V) (x : ZMod 3) (p : Prop) [Decidable p] :
          net u v z (if p then x else 0) = (if p then net u v z x else 0) := by
        split <;> simp [net]
      simp only [g, flip_add, eq, sum_add_distrib, hf.1 z]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, send z]
      simp only [sum_ite_eq', mem_univ, if_true, zero_add]
      rw [← flip_add, add_neg_cancel]
      simp [net]

  let uniquePair (t h : E → V) : Prop :=
    ∀ i j, t i ≠ h i → ((t j = t i ∧ h j = h i) ∨ (t j = h i ∧ h j = t i)) → j = i

  have no_double {t h : E → V} (c : crit t h) : uniquePair t h := by
    intro i j ne p
    by_contra ji
    obtain ⟨f,hf⟩ := one_hole c ne
    have nf := hf.2.2 j ji
    rcases p with ⟨a,b⟩|⟨a,b⟩
    · apply no_transfer c hf nf (P := {j})
      intro z
      simp [a,b]
    · apply no_transfer c hf (neg_ne_zero.mpr nf) (P := {j})
      intro z
      rw [sum_singleton,a,b,net_sym]

  have cut_zero {t h : E → V} {f : E → ZMod 3} (b : bal t h f) (S : Finset V) :
      (∑ i, ((if t i ∈ S then f i else 0) - if h i ∈ S then f i else 0)) = 0 := by
    have p : (∑ v ∈ S, ∑ i, net (t i) (h i) v (f i)) = 0 := sum_eq_zero fun v _ => b v
    rw [sum_comm] at p
    simpa [net,sum_sub_distrib] using p

  have cut_size (t h : E → V) (S : Finset V) :
      d t h S = (univ.filter fun e => hits (t e) (h e) S = 1).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    unfold hits
    split <;> simp

  -- A cut of size two leaves exactly one crossing edge after one erasure.
  have cuts_large {t h : E → V} (c : crit t h) (S : Finset V) (pos : 0 < d t h S) : 4 ≤ d t h S := by
    have lo := c.1 S
    by_contra small
    have two : d t h S = 2 := by omega
    rw [cut_size] at two
    obtain ⟨e,j,ej,eq⟩ := card_eq_two.mp two
    have ee : e ∈ univ.filter fun k => hits (t k) (h k) S = 1 := by rw [eq];simp
    have jj : j ∈ univ.filter fun k => hits (t k) (h k) S = 1 := by rw [eq];simp
    have ae := (mem_filter.mp ee).2
    have aj := (mem_filter.mp jj).2
    have ne : t e ≠ h e := by intro a; simp [hits,a] at ae
    obtain ⟨f,hf⟩ := one_hole c ne
    have nz := hf.2.2 j ej.symm
    have b := cut_zero hf.1 S
    rw [sum_eq_single j] at b
    · by_cases x : t j ∈ S <;> by_cases y : h j ∈ S <;> simp [hits,x,y,nz] at aj b
    · intro i hi ij
      by_cases ie : i = e
      · subst i; simp [hf.2.1]
      have miss : hits (t i) (h i) S ≠ 1 := by
        intro z
        have p : i ∈ univ.filter fun k => hits (t k) (h k) S = 1 :=
          mem_filter.mpr ⟨hi,z⟩
        rw [eq] at p
        simp [ie,ij] at p
      by_cases x : t i ∈ S <;> by_cases y : h i ∈ S <;> simp [hits,x,y] at miss ⊢
    · simp

  -- Realize integral demands with unit arc capacities. Reachability below
  -- records sets whose vertices already have binary augmenting witnesses.
  let atom (u v z : V) (r : ℤ) := (if u = z then r else 0) - (if v = z then r else 0)

  let divg (t h : E → V) (x : E → ℤ) (z : V) := ∑ i, atom (t i) (h i) z (x i)

  let binary (x : E → ℤ) := ∀ i, x i = 0 ∨ x i = 1

  let cap (t h : E → V) (S : Finset V) : ℤ :=
    ∑ i, if t i ∈ S ∧ h i ∉ S then 1 else 0

  let loss (t h : E → V) (p : V → ℤ) (x : E → ℤ) :=
    ∑ z, (divg t h x z - p z).natAbs

  let sendTo (t h : E → V) (x : E → ℤ) (s : V) (S : Finset V) :=
    ∀ w ∈ S, ∃ y : E → ℤ, binary y ∧
      (∀ i, t i ∉ S ∨ h i ∉ S → y i = x i) ∧
      (∀ z, divg t h y z = divg t h x z + atom s w z 1)

  have send_start (t h : E → V) (x : E → ℤ) (b : binary x) (s : V) :
      sendTo t h x s {s} := by
    intro w hw
    obtain rfl := mem_singleton.mp hw
    exact ⟨x,b,fun _ _ => rfl,fun z => by simp [atom]⟩

  have update_atom (t h : E → V) (x : E → ℤ) (i : E) (r : ℤ) (z : V) :
      divg t h (fun j => if j = i then r else x j) z =
        divg t h x z + atom (t i) (h i) z (r - x i) := by
    unfold divg
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun e => atom (t e) (h e) z (x e))
      (mem_univ i),add_assoc]
    congr 1
    · apply sum_congr rfl
      intro j hj
      simp only [if_neg (mem_erase.mp hj).1]
    · simp only [atom,if_true]
      split_ifs <;> omega

  have send_step {t h : E → V} {x : E → ℤ} {s : V} {S : Finset V} (r : sendTo t h x s S)
      {i : E} {u v : V} (hu : u ∈ S) (hv : v ∉ S)
      (edge : (t i = u ∧ h i = v ∧ x i = 0) ∨ (t i = v ∧ h i = u ∧ x i = 1)) :
      sendTo t h x s (insert v S) := by
    intro w hw
    rcases mem_insert.mp hw with vw|old
    · subst w
      obtain ⟨y,by',rest,dv⟩ := r u hu
      have yi : y i = x i := by
        apply rest
        rcases edge with ⟨_,a,_⟩|⟨a,_,_⟩
        · exact Or.inr (by rwa [a])
        · exact Or.inl (by rwa [a])
      refine ⟨fun j => if j = i then 1 - x i else y j,?_,?_,?_⟩
      · intro j
        dsimp only
        split
        · rcases edge with ⟨_,_,a⟩|⟨_,_,a⟩ <;> simp [a]
        · exact by' j
      · intro j hj
        have ne : j ≠ i := by
          rintro rfl
          rcases edge with ⟨a,b,_⟩|⟨a,b,_⟩ <;> simp [a,b,hu] at hj
        simp only [if_neg ne]
        apply rest
        simp only [mem_insert,not_or] at hj
        tauto
      · intro z
        rw [update_atom,dv,yi,add_assoc]
        congr 1
        rcases edge with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;>
          unfold atom <;> split_ifs <;> omega
    · obtain ⟨y,b,rest,dv⟩ := r w old
      refine ⟨y,b,?_,dv⟩
      intro j hj
      apply rest
      simp only [mem_insert,not_or] at hj
      tauto

  have full_set {x : E → ℤ} (t h : E → V) (b : binary x) (s : V) :
      ∃ S : Finset V, s ∈ S ∧ sendTo t h x s S ∧ ∑ z ∈ S, divg t h x z = cap t h S := by
    classical
    let sets := univ.filter fun S => s ∈ S ∧ sendTo t h x s S
    have ne : sets.Nonempty :=
      ⟨{s},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,send_start t h x b s⟩⟩
    obtain ⟨S,hs,mx⟩ := exists_max_image sets card ne
    obtain ⟨_,inside,R⟩ := mem_filter.mp hs
    have closed (v : V) (hv : v ∉ S) (r : sendTo t h x s (insert v S)) : False := by
      have bound := mx _ (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem inside,r⟩)
      rw [card_insert_of_notMem hv] at bound
      omega
    refine ⟨S,inside,R,?_⟩
    unfold divg cap
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [atom,sum_sub_distrib,sum_ite_eq]
    by_cases a : t i ∈ S <;> by_cases d : h i ∈ S
    · simp [a,d]
    · rcases b i with e|e
      · exact (closed _ d (send_step R a d (i := i) (Or.inl ⟨rfl,rfl,e⟩))).elim
      · simp [a,d,e]
    · rcases b i with e|e
      · simp [a,d,e]
      · exact (closed _ a (send_step R d a (i := i) (Or.inr ⟨rfl,rfl,e⟩))).elim
    · simp [a,d]

  have loss_min (t h : E → V) (p : V → ℤ) :
      ∃ x, binary x ∧ ∀ y, binary y → loss t h p x ≤ loss t h p y := by
    classical
    have ex : ∃ n : ℕ, ∃ x, binary x ∧ loss t h p x = n :=
      ⟨_,fun _ => 0,fun _ => Or.inl rfl,rfl⟩
    obtain ⟨x,b,e⟩ := Nat.find_spec ex
    exact ⟨x,b,fun y a => e.symm ▸ Nat.find_min' ex (m := loss t h p y) ⟨y,a,rfl⟩⟩

  have improves {t h : E → V} {x y : E → ℤ} {p : V → ℤ} {s w : V}
      (deficit : divg t h x s < p s) (excess : p w < divg t h x w)
      (tr : ∀ z, divg t h y z = divg t h x z + atom s w z 1) :
      loss t h p y < loss t h p x := by
    have ne : s ≠ w := by rintro rfl; omega
    apply sum_lt_sum
    · intro z _
      rw [tr]
      by_cases a : s = z
      · subst z
        simp only [atom, if_true,if_neg ne.symm]
        omega
      by_cases e : w = z
      · subst z
        simp only [atom,if_true,if_neg ne]
        omega
      simp [atom,a,e]
    · refine ⟨s,mem_univ s,?_⟩
      rw [tr]
      simp only [atom, if_true, if_neg ne.symm]
      omega

  -- Minimize total absolute error. If a deficit remains, the reachable
  -- set contains no surplus and gives a violated cut inequality.
  have feasible (t h : E → V) (p : V → ℤ) (zero : ∑ z, p z = 0)
      (bounds : ∀ S : Finset V, ∑ z ∈ S, p z ≤ cap t h S) :
      ∃ x, binary x ∧ ∀ v, divg t h x v = p v := by
    obtain ⟨x,b,mi⟩ := loss_min t h p
    have low (s : V) : p s ≤ divg t h x s := by
      by_contra! deficit
      obtain ⟨S,hs,R,full⟩ := full_set t h b s
      have less : ∑ v ∈ S, divg t h x v < ∑ v ∈ S, p v := by
        apply sum_lt_sum
        · intro w hw
          obtain ⟨y,a,_,tr⟩ := R w hw
          by_contra! excess
          exact (mi y a).not_gt (improves deficit excess tr)
        · exact ⟨s,hs,deficit⟩
      exact (bounds S).not_gt (full ▸ less)
    have total : ∑ v, divg t h x v = 0 := by
      unfold divg
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      simp [atom,sum_sub_distrib]
    refine ⟨x,b,fun v => le_antisymm ?_ (low v)⟩
    by_contra! hhi
    have hlt : ∑ z, p z < ∑ z, divg t h x z := sum_lt_sum (fun z _ => low z) ⟨v,mem_univ v,hhi⟩
    omega

  have total_int (t h : E → V) (x : E → ℤ) : ∑ z, divg t h x z = 0 := by
    unfold divg
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    simp [atom,sum_sub_distrib]

  have div_cut (t h : E → V) (x : E → ℤ) (S : Finset V) :
      ∑ z ∈ S, divg t h x z =
        ∑ e, ((if t e ∈ S then x e else 0) - if h e ∈ S then x e else 0) := by
    unfold divg
    rw [sum_comm]
    simp [atom,sum_sub_distrib]

  have from_cap (t h : E → V) (S : Finset V) :
      ∑ z ∈ S, divg t h (fun _ => 1) z + (d t h S : ℤ) = 2 * cap t h S := by
    rw [div_cut]
    unfold d cap
    rw [Nat.cast_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases a : t i ∈ S <;> by_cases b : h i ∈ S <;> simp [a,b,hits]

  have cast_div (t h : E → V) (x : E → ℤ) (v : V) :
      (divg t h x v : ZMod 3) = ∑ i, net (t i) (h i) v (x i) := by
    simp [divg,atom,net,Int.cast_ite]

  -- Pass from orientations with imbalance 3s to a binary demand problem
  -- by assigning an edge value 2x - 1. Vertex parity makes the demands integral.
  have orient_by_cuts (t h : E → V) (s : V → ℤ)
      (tot : ∑ v, s v = 0)
      (par : ∀ v, (3*s v + (d t h {v} : ℤ)) % 2 = 0)
      (cut : ∀ S : Finset V, 3*(∑ v ∈ S, s v) ≤ (d t h S : ℤ)) : ok t h := by
    let a := divg t h (fun _ => 1)
    let p (v : V) := (3*s v+a v)/2
    have pv (v : V) : 2*p v = 3*s v + a v := by
      have f := from_cap t h {v}
      rw [sum_singleton] at f
      change a v + _ = _ at f
      specialize par v
      unfold p
      omega
    have ps (S : Finset V) :
        2*(∑ v ∈ S, p v) = 3*(∑ v ∈ S, s v) + ∑ v ∈ S, a v := by
      rw [mul_sum]
      simp only [pv,sum_add_distrib,mul_sum]
    have p0 : ∑ v, p v = 0 := by
      have u := ps univ
      have w : ∑ v, a v = 0 := total_int _ _ _
      omega
    have pc (S : Finset V) : ∑ v ∈ S, p v ≤ cap t h S := by
      have e : ∑ v ∈ S, a v + (d t h S : ℤ) = 2*cap t h S := from_cap t h S
      have j := ps S
      have k := cut S
      omega
    obtain ⟨x,b,hx⟩ := feasible t h p p0 pc
    let r (i : E) := 2*x i-1
    have rr (v : V) : divg t h r v = 2*divg t h x v - a v := by
      unfold a divg
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [atom,r]
      split_ifs <;> omega
    refine ⟨fun i => (r i : ZMod 3),?_,?_⟩
    · intro i
      rcases b i with e|e <;> norm_num [r,e]
    · intro v
      have j : divg t h r v = 3*s v := by rw [rr,hx,pv]; ring
      rw [← cast_div t h r v,j]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact ⟨s v,by simp⟩

  -- Read a conserved modular flow with one erased edge as a vertex signing
  -- by lifting values to zero and the two unit integers and dividing divergence
  -- by three. Every cut has nonnegative even slack in the graph minus that edge.
  let marks (t h : E → V) (e : E) (s : V → ℤ) : Prop :=
    (∑ v, s v) = 0 ∧ ∀ S : Finset V, ∃ k : ℕ, (d t h S : ℤ) =
      (hits (t e) (h e) S : ℤ) + 3 * (∑ v ∈ S, s v) + 2 * (k : ℤ)

  let rep (r : ZMod 3) : ℤ := if r = 0 then 0 else if r = 1 then 1 else -1

  have one_mark {t h : E → V} {e : E} {f : E → ZMod 3} (a : hole t h e f) (i : E) (S : Finset V) :
      ∃ k : ℕ, (hits (t i) (h i) S : ℤ) =
        (if i = e then (hits (t e) (h e) S : ℤ) else 0) +
          ((if t i ∈ S then rep (f i) else 0) - (if h i ∈ S then rep (f i) else 0)) +
          2 * (k : ℤ) := by
    by_cases ie : i = e
    · subst i
      exact ⟨0,by simp [rep,a.2.1]⟩
    have nz := a.2.2 i ie
    rw [if_neg ie]
    have cases : rep (f i) = 1 ∨ rep (f i) = -1 := by
      unfold rep
      rw [if_neg nz]
      split <;> simp
    rcases cases with eq|eq <;>
      by_cases l : t i ∈ S <;> by_cases r : h i ∈ S <;>
      simp only [eq,hits,l,r] <;>
        first | (refine ⟨0,?_⟩; norm_num; done) | (refine ⟨1,?_⟩; norm_num)

  have pattern_of_hole {t h : E → V} {e : E} {f : E → ZMod 3} (a : hole t h e f) : ∃ s, marks t h e s := by
    have back : ∀ r : ZMod 3, (rep r : ZMod 3) = r := by decide
    let x := fun i => rep (f i)
    have ex (v : V) : ∃ q : ℤ, divg t h x v = 3*q := by
      have cast : (divg t h x v : ZMod 3) = 0 := by
        rw [cast_div]
        simpa only [x,back] using a.1 v
      have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cast
      obtain ⟨q,hq⟩ := dv
      exact ⟨q,by simpa using hq⟩
    choose s hs using ex
    have mass (S : Finset V) : ∑ v ∈ S, divg t h x v = 3*∑ v ∈ S, s v := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => hs i
    refine ⟨s,?_,?_⟩
    · have hz := mass univ
      rw [total_int] at hz
      omega
    intro S
    choose k hk using fun i => one_mark a i S
    refine ⟨∑ i, k i,?_⟩
    rw [← mass,div_cut]
    unfold d x
    rw [Nat.cast_sum,Nat.cast_sum,mul_sum]
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => hk i)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hh
    exact hh

  let unitAt (x v : V) : ℤ := if x = v then 1 else 0

  let weight (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0

  let obstruct (t h : E → V) (e : E) (s : V → ℤ) (S : Finset V) :=
    (d t h S : ℤ) < 3 * ((∑ v ∈ S, s v) + weight S (t e) + weight S (h e))

  -- Add one to both terminal marks and subtract two at z. A cut containing
  -- z is safe automatically. Only the obstructing sets need to contain z.
  have repair_vertex {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s) (z : V)
      (pierce : ∀ S, obstruct t h e s S → z ∈ S) : ok t h := by
    let r v := s v + unitAt (t e) v + unitAt (h e) v - 2 * unitAt z v
    have eq (S : Finset V) : ∑ v ∈ S, r v =
        (∑ v ∈ S, s v) + weight S (t e) + weight S (h e) - 2 * weight S z := by
      simp only [r,unitAt,weight,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq]
    apply orient_by_cuts t h r
    · rw [eq]
      simp [weight,a.1]
    · intro v
      obtain ⟨k,dk⟩ := a.2 {v}
      rw [sum_singleton] at dk
      rw [dk]
      by_cases x : t e = v <;> by_cases y : h e = v <;>
        simp [hits,r,unitAt,x,y] <;> omega
    intro S
    rw [eq]
    by_cases zs : z ∈ S
    · obtain ⟨k,dk⟩ := a.2 S
      simp only [weight,if_pos zs]
      split_ifs <;> omega
    · have safe : ¬ obstruct t h e s S := fun b => zs (pierce S b)
      simp only [weight,if_neg zs,mul_zero,sub_zero]
      exact le_of_not_gt safe

  have blocker {t h : E → V} (c : crit t h) {e : E} {s : V → ℤ} (a : marks t h e s) (z : V) :
      ∃ S, z ∉ S ∧ obstruct t h e s S := by
    by_contra! no
    exact c.2.1 (repair_vertex a z (fun S b => by by_contra h; exact no S h b))

  let tight (t h : E → V) (e : E) (s : V → ℤ) (S : Finset V) :=
    (d t h S : ℤ) = (hits (t e) (h e) S : ℤ) + 3 * ∑ v ∈ S, s v

  -- The only obstructions are tight separating sets and sets containing
  -- both terminals with slack at most four.
  have blocked_types {t h : E → V} {e : E} {s : V → ℤ} {S : Finset V}
      (a : marks t h e s) (b : obstruct t h e s S) :
      (t e ∈ S ∧ h e ∉ S ∧ tight t h e s S) ∨
      (h e ∈ S ∧ t e ∉ S ∧ tight t h e s S) ∨
      (t e ∈ S ∧ h e ∈ S ∧ (d t h S : ℤ) ≤ 3*(∑ v ∈ S, s v) + 4) := by
    obtain ⟨k,dk⟩ := a.2 S
    by_cases x : t e ∈ S <;> by_cases y : h e ∈ S <;>
      simp [obstruct,tight,hits,weight,x,y] at b dk ⊢ <;> omega

  have deleted_d (t h : E → V) (e : E) (S : Finset V) :
      d t h S = d t (fun i => if i = e then t i else h i) S + hits (t e) (h e) S := by
    unfold d
    rw [← sum_erase_add _ _ (mem_univ e),
      ← sum_erase_add _ (fun k => hits (t k) (if k = e then t k else h k) S) (mem_univ e)]
    simp only [if_true,show hits (t e) (t e) S = 0 by simp [hits],add_zero]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [if_neg (mem_erase.mp hj).1]

  -- Tight sets uncross in the graph with e erased. This gives unique
  -- smallest sets through the two terminals in any counterexample.
  have tight_cap {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s) {S U : Finset V}
      (p : tight t h e s S) (q : tight t h e s U) :
      tight t h e s (S ∩ U) ∧ tight t h e s (S ∪ U) := by
    have b := d_sub t (fun i => if i = e then t i else h i) S U
    have l := deleted_d t h e S
    have r := deleted_d t h e U
    have u := deleted_d t h e (S ∪ U)
    have i := deleted_d t h e (S ∩ U)
    have w : (∑ v ∈ S ∪ U, s v) + (∑ v ∈ S ∩ U, s v) =
        (∑ v ∈ S, s v) + (∑ v ∈ U, s v) := sum_union_inter
    obtain ⟨k,hk⟩ := a.2 (S ∩ U)
    obtain ⟨m,hm⟩ := a.2 (S ∪ U)
    unfold tight at *
    omega

  have smallest {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s)
      (x y : V) (someSet : ∃ S, x ∈ S ∧ y ∉ S ∧ tight t h e s S) :
      ∃ S, x ∈ S ∧ y ∉ S ∧ tight t h e s S ∧ ∀ U, x ∈ U → tight t h e s U → S ⊆ U := by
    classical
    let sets := univ.filter fun S => x ∈ S ∧ y ∉ S ∧ tight t h e s S
    have ne : sets.Nonempty := by
      obtain ⟨S,b⟩ := someSet
      exact ⟨S, mem_filter.mpr ⟨mem_univ _,b⟩⟩
    obtain ⟨S,p,mi⟩ := exists_min_image sets card ne
    obtain ⟨_,sx,sy,tS⟩ := mem_filter.mp p
    refine ⟨S,sx,sy,tS,?_⟩
    intro U ux tU
    have hI : S ∩ U ∈ sets :=
      mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨sx,ux⟩,fun k => sy (mem_inter.mp k).1,
        (tight_cap a tS tU).1⟩
    have e : S ∩ U = S := eq_of_subset_of_card_le inter_subset_left (mi _ hI)
    exact inter_eq_left.mp e

  have terminals {t h : E → V} (c : crit t h) {e : E} {s : V → ℤ} (a : marks t h e s) :
      ∃ X Y : Finset V, t e ∈ X ∧ h e ∉ X ∧ h e ∈ Y ∧ t e ∉ Y ∧
        tight t h e s X ∧ tight t h e s Y ∧
        (∀ U, t e ∈ U → tight t h e s U → X ⊆ U) ∧
        (∀ U, h e ∈ U → tight t h e s U → Y ⊆ U) ∧
        ∀ z ∈ X ∩ Y, ∃ S : Finset V, t e ∈ S ∧ h e ∈ S ∧ z ∉ S ∧
          (d t h S : ℤ) ≤ 3*(∑ v ∈ S, s v) + 4 := by
    obtain ⟨A,ha,oA⟩ := blocker c a (h e)
    obtain ⟨B,hb,oB⟩ := blocker c a (t e)
    obtain ⟨X,tx,hx,px,mx⟩ := smallest a (t e) (h e)
      ⟨A,by have b := blocked_types a oA; tauto⟩
    obtain ⟨Y,hy,ty,py,my⟩ := smallest a (h e) (t e)
      ⟨B,by have b := blocked_types a oB; tauto⟩
    refine ⟨X,Y,tx,hx,hy,ty,px,py,mx,my,?_⟩
    intro z hz
    obtain ⟨S,miss,oS⟩ := blocker c a z
    rcases blocked_types a oS with ⟨u,_,w⟩|⟨u,_,w⟩|⟨u,v,l⟩
    · exact (miss (mx _ u w (mem_inter.mp hz).1)).elim
    · exact (miss (my _ u w (mem_inter.mp hz).2)).elim
    · exact ⟨S,u,v,miss,l⟩

  have strict_sub (t h : E → V) (S U : Finset V) (j : E)
      (edge : (t j ∈ S ∧ h j ∉ S ∧ h j ∈ U ∧ t j ∉ U) ∨
        (h j ∈ S ∧ t j ∉ S ∧ t j ∈ U ∧ h j ∉ U)) :
      d t h (S ∩ U) + d t h (S ∪ U) + 2 ≤ d t h S + d t h U := by
    unfold d
    rw [← sum_add_distrib,← sum_add_distrib]
    conv_lhs => rhs; rw [show (2 : ℕ) = ∑ i : E, if i = j then 2 else 0 by simp]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases ie : i = j
    · subst i
      rcases edge with ⟨a,b,c,e⟩|⟨a,b,c,e⟩ <;> simp [hits,a,b,c,e]
    · by_cases a : t i ∈ S <;> by_cases b : h i ∈ S <;>
        by_cases f : t i ∈ U <;> by_cases g : h i ∈ U <;> simp [hits,a,b,f,g,ie]

  -- Suppose z in both smallest sets has a neighbor w in X outside Y.
  -- For a set W containing both ends but missing z, the intersection with
  -- Y cannot be tight. If w belongs to W, submodularity is strict. Otherwise
  -- the union cannot be tight either. Both cases give slack at least four.
  have linked_lower {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s)
      {X Y W : Finset V} {x y z w : V}
      (pair : (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x))
      (yx : x ∉ Y) (yy : y ∈ Y) (ty : tight t h e s Y)
      (mx : ∀ U, x ∈ U → tight t h e s U → X ⊆ U)
      (my : ∀ U, y ∈ U → tight t h e s U → Y ⊆ U)
      (wx : x ∈ W) (wy : y ∈ W) (zz : z ∈ Y) (zw : z ∉ W)
      (xx : w ∈ X) (xy : w ∉ Y) (j : E)
      (link : (t j = z ∧ h j = w) ∨ (t j = w ∧ h j = z)) :
      3*(∑ v ∈ W, s v) + 4 ≤ (d t h W : ℤ) := by
    have nt : ¬ tight t h e s (Y ∩ W) := fun p =>
      zw (mem_inter.mp (my _ (mem_inter.mpr ⟨yy,wy⟩) p zz)).2
    have hy : hits (t e) (h e) Y = 1 := by
      rcases pair with ⟨p,q⟩|⟨p,q⟩ <;> simp [hits,p,q,yx,yy]
    have hi : hits (t e) (h e) (Y ∩ W) = 1 := by
      rcases pair with ⟨p,q⟩|⟨p,q⟩ <;> simp [hits,p,q,yx,yy,wx,wy]
    have hu : hits (t e) (h e) (Y ∪ W) = 0 := by
      rcases pair with ⟨p,q⟩|⟨p,q⟩ <;> simp [hits,p,q,wx,wy]
    obtain ⟨i,di⟩ := a.2 (Y ∩ W)
    obtain ⟨u,du⟩ := a.2 (Y ∪ W)
    have p : (∑ v ∈ Y ∪ W, s v) + (∑ v ∈ Y ∩ W, s v) =
        (∑ v ∈ Y, s v) + (∑ v ∈ W, s v) := sum_union_inter
    unfold tight at nt ty
    by_cases wW : w ∈ W
    · have sub := strict_sub t h Y W j (by
        rcases link with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,zz,xy,zw,wW])
      omega
    · have nu : ¬ tight t h e s (Y ∪ W) := by
        intro q
        exact (mem_union.mp (mx _ (mem_union_right _ wx) q xx)).elim xy wW
      unfold tight at nu
      have sub := d_sub t h Y W
      omega

  have no_cross {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s) {X Y : Finset V}
      (px : tight t h e s X) (py : tight t h e s Y) {j : E} (ne : j ≠ e)
      (edge : (t j ∈ X ∧ h j ∉ X ∧ h j ∈ Y ∧ t j ∉ Y) ∨
        (h j ∈ X ∧ t j ∉ X ∧ t j ∈ Y ∧ h j ∉ Y)) : False := by
    have sub := strict_sub t (fun i => if i = e then t i else h i) X Y j (by simpa [ne])
    have d₁ := deleted_d t h e X
    have d₂ := deleted_d t h e Y
    have d₃ := deleted_d t h e (X ∩ Y)
    have d₄ := deleted_d t h e (X ∪ Y)
    have mass : (∑ v ∈ X ∪ Y, s v) + (∑ v ∈ X ∩ Y, s v) =
        (∑ v ∈ X, s v) + (∑ v ∈ Y, s v) := sum_union_inter
    obtain ⟨k,b⟩ := a.2 (X ∩ Y)
    obtain ⟨l,c⟩ := a.2 (X ∪ Y)
    unfold tight at px py
    omega

  have reverse_cut {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s) (U : Finset V) :
      hits (t e) (h e) Uᶜ = hits (t e) (h e) U ∧
        ∑ v ∈ Uᶜ, s v = ∑ v ∈ U, -s v := by
    constructor
    · by_cases x : t e ∈ U <;> by_cases y : h e ∈ U <;> simp [hits,x,y]
    · have r := sum_add_sum_compl U s
      rw [a.1] at r
      rw [sum_neg_distrib]
      omega

  have reverse_marks {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s) :
      marks t h e (fun v => -s v) := by
    refine ⟨by simp [a.1],?_⟩
    intro U
    obtain ⟨k,hk⟩ := a.2 Uᶜ
    rw [d_compl,(reverse_cut a U).1,(reverse_cut a U).2] at hk
    exact ⟨k,hk⟩

  let linked (t h : E → V) (x z : V) :=
    ∃ j, (t j = x ∧ h j = z) ∨ (t j = z ∧ h j = x)

  let meets (t h : E → V) (e : E) (s : V → ℤ) :=
    ∀ X Y : Finset V, t e ∈ X → h e ∉ X → h e ∈ Y → t e ∉ Y →
      tight t h e s X → tight t h e s Y → (X ∩ Y).Nonempty

  -- At a triangle a pair of disjoint tight sets must miss the common
  -- neighbor. If the same holds after negating the signing, complementing
  -- one of the new tight sets contradicts strict submodularity.
  have common {t h : E → V} {e : E} {s : V → ℤ} (a : marks t h e s) {z : V}
      (zx : z ≠ t e) (zy : z ≠ h e) (xz : linked t h (t e) z) (yz : linked t h (h e) z) :
      meets t h e s ∨ meets t h e (fun v => -s v) := by
    have avoid (r : V → ℤ) (p : marks t h e r) (bad : ¬ meets t h e r) :
        ∃ X, t e ∈ X ∧ z ∉ X ∧ tight t h e r X := by
      unfold meets at bad
      push Not at bad
      obtain ⟨X,Y,tx,hx,hy,ty,px,py,dis⟩ := bad
      refine ⟨X,tx,?_,px⟩
      intro zz
      have out : z ∉ Y := by
        intro q
        have both := mem_inter.mpr ⟨zz,q⟩
        simp [dis] at both
      obtain ⟨j,pj⟩ := yz
      have diff : j ≠ e := by
        rintro rfl
        exact pj.elim (fun q => zy q.2.symm) (fun q => zx q.1.symm)
      apply no_cross p px py diff
      rcases pj with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,zz,hx,hy,out]
    by_contra! bad
    obtain ⟨X,tx,ox,px⟩ := avoid _ a bad.1
    obtain ⟨Y,ty,oy,py⟩ := avoid _ (reverse_marks a) bad.2
    have q : tight t h e s Yᶜ := by
      unfold tight at py ⊢
      rw [d_compl,(reverse_cut a Y).1,(reverse_cut a Y).2]
      exact py
    obtain ⟨j,pj⟩ := xz
    have diff : j ≠ e := by
      rintro rfl
      exact pj.elim (fun q => zy q.2.symm) (fun q => zx q.1.symm)
    apply no_cross a px q diff
    rcases pj with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,tx,ty,ox,oy]

  -- At most four monochromatic edges force balance by parity. Comparing
  -- a set with its complement gives 5 times its signed sum at most the cut
  -- size plus four, enough for the factor three by the lower cut bound.
  have few_same {t h : E → V} (deg : ∀ v, d t h {v} = 0 ∨ d t h {v} = 5)
      (lower : ∀ S, d t h S = 0 ∨ 4 ≤ d t h S)
      (b : V → ℤ) (sign : ∀ v, b v = 1 ∨ b v = -1)
      (few : (univ.filter fun i => t i ≠ h i ∧ b (t i) = b (h i)).card ≤ 4) :
      ∃ s : V → ℤ, (∑ v, s v) = 0 ∧ (∀ v, (3*s v + (d t h {v} : ℤ)) % 2 = 0) ∧
        ∀ S : Finset V, 3*(∑ v ∈ S, s v) ≤ (d t h S : ℤ) := by
    let s (v : V) := if d t h {v} = 0 then 0 else b v
    let m (i : E) : ℤ := if t i ≠ h i ∧ b (t i) = b (h i) then 1 else 0
    let f (S : Finset V) (i : E) : ℤ := if t i = h i then 0 else
      (if t i ∈ S then b (t i) else 0) + (if h i ∈ S then b (h i) else 0)
    have m4 : ∑ i, m i ≤ 4 := by
      simpa [m,← sum_filter] using (show ((univ.filter fun i => t i ≠ h i ∧
        b (t i) = b (h i)).card : ℤ) ≤ 4 by omega)
    have mass (S : Finset V) : 5 * (∑ v ∈ S, s v) = ∑ i, f S i := by
      have each (v : V) : 5*s v = ∑ i, (hits (t i) (h i) {v} : ℤ) * b v := by
        rw [← sum_mul,← Nat.cast_sum]
        change 5*s v = (d t h {v} : ℤ) * b v
        rcases deg v with h|h <;> simp [s,h]
      rw [mul_sum]
      simp_rw [each]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases p : t i = h i
      · simp [f,p,hits]
      have hf (v : V) : (hits (t i) (h i) {v} : ℤ) * b v =
          (if t i = v then b v else 0) + (if h i = v then b v else 0) := by
        by_cases x : t i = v
        · subst v; simp [hits,Ne.symm p]
        by_cases y : h i = v
        · subst v; simp [hits,p]
        simp [hits,x,y]
      simp only [hf,sum_add_distrib,sum_ite_eq,f,if_neg p]
    have bound (S : Finset V) :
        5 * (∑ v ∈ S, s v) - 5 * (∑ v ∈ Sᶜ, s v) ≤ 2 * (d t h S : ℤ) + 8 := by
      rw [mass,mass]
      apply le_trans (b := 2 * (d t h S : ℤ) + 2 * ∑ i, m i) _ (by omega)
      unfold d
      rw [Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      by_cases he : t i = h i
      · simp [f,hits,he,m]
      rcases sign (t i) with x|x <;> rcases sign (h i) with y|y <;>
        by_cases l : t i ∈ S <;> by_cases r : h i ∈ S <;>
          norm_num [m,f,hits,x,y,l,r,he]
    have even : 5 * (∑ v, s v) = 2 * (∑ i, f univ i / 2) := by
      rw [mass,mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases he : t i = h i
      · simp [f,he]
      rcases sign (t i) with x|x <;> rcases sign (h i) with y|y <;> norm_num [f,he,x,y]
    have zero : ∑ v, s v = 0 := by
      have pos := bound univ
      have neg := bound ∅
      simp [d,hits] at pos neg
      omega
    refine ⟨s,zero,?_,?_⟩
    · intro v
      rcases deg v with h|h <;> rcases sign v with x|x <;> norm_num [s,x,h]
    · intro S
      have hi := bound S
      have tot := sum_add_sum_compl S s
      rcases lower S with h|h <;> omega

  -- Minimize monochromatic cost for each edge, then maximize the guaranteed
  -- overlap over all these optima. A bad set can be trimmed to the union of the
  -- two smallest tight sets. Its slack must be exactly four at a linked
  -- vertex. Thus either alternative in H2 gives a contradiction.
  have ruled_out {t h : E → V} (first : H1) (second : H2) (c : crit t h) : False := by
    have deg (v : V) : d t h {v} = 0 ∨ d t h {v} = 5 := by
      by_cases ne : ∃ i, hits (t i) (h i) {v} = 1
      · obtain ⟨i,hi⟩ := ne
        exact Or.inr (regular c hi)
      · left
        apply sum_eq_zero
        intro i _
        have nz : hits (t i) (h i) {v} ≠ 1 := fun p => ne ⟨i,p⟩
        unfold hits at nz ⊢
        split at nz <;> rename_i hcase
        · exact (nz rfl).elim
        · rw [if_neg hcase]
    have edges : ∃ i, t i ≠ h i := by
      by_contra! all
      apply c.2.1
      refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
      intro v
      simp [net,all]
    have lower (S : Finset V) : d t h S = 0 ∨ 4 ≤ d t h S :=
      or_iff_not_imp_left.mpr fun p => cuts_large c S (Nat.pos_of_ne_zero p)
    have far : ∀ b : V → ℤ, (∀ v, b v = 1 ∨ b v = -1) →
        5 ≤ (univ.filter fun i => t i ≠ h i ∧ b (t i) = b (h i)).card := by
      intro b hb
      by_contra! few
      obtain ⟨s,hz,hp,hs⟩ := few_same deg lower b hb (by omega)
      exact c.2.1 (orient_by_cuts t h s hz hp hs)
    have init (i : E) (ne : t i ≠ h i) : ∃ r, marks t h i r := by
      obtain ⟨f,hf⟩ := one_hole c ne
      exact pattern_of_hole hf
    let cost (r : V → ℤ) := (univ.filter fun i => r (t i) = r (h i)).card
    have start : ∃ (e : E) (s : V → ℤ), t e ≠ h e ∧ marks t h e s ∧
        (∀ r, marks t h e r → cost s ≤ cost r) ∧ meets t h e s := by
      by_cases tri : ∃ (e : E) (z : V), t e ≠ h e ∧ z ≠ t e ∧ z ≠ h e ∧
          linked t h (t e) z ∧ linked t h (h e) z
      · obtain ⟨e,z,ne,zx,zy,xz,yz⟩ := tri
        let scores := (range (Fintype.card E + 1)).filter fun k =>
          ∃ s : V → ℤ, marks t h e s ∧ cost s = k
        have mem (s : V → ℤ) (a : marks t h e s) : cost s ∈ scores := by
          have lim : cost s ≤ Fintype.card E := card_le_univ _
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),s,a,rfl⟩
        obtain ⟨r,b⟩ := init e ne
        obtain ⟨k,u,mn⟩ := exists_min_image scores (fun k => k) ⟨_,mem r b⟩
        obtain ⟨s,a,cs⟩ := (mem_filter.mp u).2
        have best (q : V → ℤ) (hq : marks t h e q) : cost s ≤ cost q := by
          rw [cs]
          exact mn _ (mem q hq)
        rcases common a zx zy xz yz with win | win
        · exact ⟨e,s,ne,a,best,win⟩
        · refine ⟨e,_,ne,reverse_marks a,?_,win⟩
          intro q hq
          simpa only [cost, neg_inj] using best q hq
      · exact first V E t h deg lower (no_double c) far tri edges init
    obtain ⟨e₀,s₀,ne₀,a₀,cost₀,meet⟩ := start
    let wide (k : ℕ) := ∃ (e : E) (s : V → ℤ), t e ≠ h e ∧ marks t h e s ∧
      (∀ r, marks t h e r → cost s ≤ cost r) ∧
      ∀ A B : Finset V, t e ∈ A → h e ∉ A → h e ∈ B → t e ∉ B →
        tight t h e s A → tight t h e s B → k ≤ (A ∩ B).card
    let levels := (range (Fintype.card V + 1)).filter wide
    have one : 1 ∈ levels := by
      have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t e₀⟩
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), e₀,s₀,ne₀,a₀,cost₀,?_⟩
      intro A B ta ha hb tb pa pb
      exact card_pos.mpr (meet A B ta ha hb tb pa pb)
    obtain ⟨k,hk,mxk⟩ := exists_max_image levels (fun i => i) ⟨1,one⟩
    have lo : 1 ≤ k := mxk _ one
    obtain ⟨e,s,ne,a,best,large⟩ := (mem_filter.mp hk).2
    obtain ⟨X,Y,tx,hx,hy,ty,px,py,mx,my,miss⟩ := terminals c (e := e) (s := s) a
    have bound := large X Y tx hx hy ty px py
    have overlap := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) bound)
    rcases second V E t h deg lower (no_double c) far init e s ne a best X Y tx hx hy ty px py mx my overlap
        with win | ⟨f,r,nf,_,ar,cr,improve⟩
    · obtain ⟨z,hz,⟨w,j,side,link⟩,pierce⟩ := win
      obtain ⟨U,ux,uy,uz,upper⟩ := miss z hz
      obtain ⟨zx,zy⟩ := mem_inter.mp hz
      let W := U ∩ (X ∪ Y)
      have wx : t e ∈ W := mem_inter.mpr ⟨ux,mem_union_left _ tx⟩
      have wy : h e ∈ W := mem_inter.mpr ⟨uy,mem_union_right _ hy⟩
      have wz : z ∉ W := fun p => uz (mem_inter.mp p).1
      have small : (d t h W : ℤ) ≤ 3 * (∑ v ∈ W, s v) + 4 := by
        have sub := d_sub t h U (X ∪ Y)
        have ht := (tight_cap a px py).2
        have hh : hits (t e) (h e) (X ∪ Y) = 0 := by simp [hits,tx,hy]
        obtain ⟨j,dj⟩ := a.2 (U ∪ (X ∪ Y))
        have mass : (∑ v ∈ U ∪ (X ∪ Y), s v) + (∑ v ∈ U ∩ (X ∪ Y), s v) =
            (∑ v ∈ U, s v) + (∑ v ∈ X ∪ Y, s v) := sum_union_inter
        unfold tight at ht
        unfold W
        omega
      have lowerW : 3 * (∑ v ∈ W, s v) + 4 ≤ (d t h W : ℤ) := by
        rcases side with ⟨p,q⟩|⟨p,q⟩
        · exact linked_lower a (Or.inl ⟨rfl,rfl⟩) ty hy py mx my wx wy zy wz p q j link
        · exact linked_lower a (Or.inr ⟨rfl,rfl⟩) hx tx px my mx wy wx zx wz p q j link
      exact wz (pierce W inter_subset_right wx wy (le_antisymm small lowerW))
    · obtain ⟨A,B,ta,ha,hb,tb,pa,pb,_⟩ := terminals c (e := f) (s := r) ar
      have above := improve A B ta ha hb tb pa pb
      have cap : (A ∩ B).card ≤ Fintype.card V := card_le_univ _
      have next : k+1 ∈ levels := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),f,r,nf,ar,cr,?_⟩
        intro C D ct ch dh dt pc pd
        have := improve C D ct ch dh dt pc pd
        omega
      have : k+1 ≤ k := mxk _ next
      omega

  -- Deleting a cut smaller than four makes membership constant on all paths.
  have connected_good (t h : E → V)
      (conn : EdgeConnected t h 4) : good t h := by
    intro S par
    by_contra! small
    let C := univ.filter fun i => hits (t i) (h i) S = 1
    have sc : C.card < 4 := by
      have mass : d t h S = C.card := cut_size t h S
      omega
    have same (u w : V) : u ∈ S ↔ w ∈ S := by
      have p := conn C sc u w
      induction p with
      | refl => rfl
      | @tail x y _ step ih =>
        obtain ⟨e,he,ha⟩ := step
        apply ih.trans
        by_contra no
        apply he
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          by_cases a : t e ∈ S <;> by_cases b : h e ∈ S <;> simp [a,b,hits] at no ⊢
    have zero : d t h S = 0 := by
      apply sum_eq_zero
      intro i _
      simp [hits,same (t i) (h i)]
    omega

  have sol : ok t₀ h₀ := by
    by_contra bad
    obtain ⟨t,h,c⟩ := critical_exists (connected_good t₀ h₀ conn) bad
    exact ruled_out firstH secondH c
  obtain ⟨f,hf,fb⟩ := sol
  refine ⟨f,hf,?_⟩
  intro v
  have b := fb v
  simp only [net,sum_sub_distrib] at b
  rw [sum_filter,sum_filter]
  exact (sub_eq_zero.mp b).symm

end OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R3
