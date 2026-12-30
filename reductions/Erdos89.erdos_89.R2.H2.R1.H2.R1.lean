import OMAReductions.R_Erdos89_erdos_89_R2_H2_R1
import Mathlib

/-!
# Cuts in graphs of equal distances

Fix any collection of ordered pairs, with no symmetry requirement.
For each distance r, split its graph along cuts crossed by at most
k + w(r) pairs, counting both directions. The cut bound below charges
each split once. It works even if the parts are extremely unbalanced.

When the number of distances is less than one eighth the number of
blocks, at most a quarter of the square of the point count can be lost.
This holds after arbitrary deletions and for every allocation of a further
one eighth of the point count among the cut thresholds. Every surviving
pair belongs to an induced graph at its own distance in which ALL proper
nonempty cuts exceed the assigned threshold. H2 asks for the geometric
packing estimate under this additional condition. H1 is proved here.
-/

open Finset EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R2_H2_R1_H2_R1

/-- The total number of arcs in a graph with a cheap cut in each
induced subgraph containing an arc. Both orientations count. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (E : Finset (V × V)) (t : ℕ) (S : Finset V),
    (∀ U ⊆ S, (E ∩ U.offDiag).Nonempty →
      ∃ X ⊂ U, X.Nonempty ∧
        ((E ∩ U.offDiag).filter fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X)).card ≤ t) →
    (E ∩ S.offDiag).card ≤ t * (S.card - 1)

theorem cut_bound : H1 := by
  intro V inst E t S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro cuts
    rcases (E ∩ S.offDiag).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨X,hX,hne,hcross⟩ := cuts S Subset.rfl h
    have sub : X ⊆ S := hX.1
    have rest : S \ X ⊂ S := sdiff_ssubset sub hne
    have left := ih X hX (fun U hU => cuts U (hU.trans sub))
    have right := ih _ rest (fun U hU => cuts U (hU.trans rest.1))
    let C := (E ∩ S.offDiag).filter fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X)
    have cover : E ∩ S.offDiag ⊆ (E ∩ X.offDiag) ∪ (E ∩ (S \ X).offDiag) ∪ C := by
      intro e he
      obtain ⟨heE,hs⟩ := mem_inter.mp he
      obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hs
      by_cases hc : e.1 ∈ X ↔ e.2 ∈ X
      · apply mem_union_left
        by_cases hx : e.1 ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨heE,mem_offDiag.mpr ⟨hx,hc.mp hx,hab⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨heE,mem_offDiag.mpr
            ⟨mem_sdiff.mpr ⟨ha,hx⟩,mem_sdiff.mpr ⟨hb,mt hc.mpr hx⟩,hab⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,hc⟩)
    have eq : X.card - 1 + ((S \ X).card - 1) + 1 = S.card - 1 := by
      have := card_sdiff_add_card_eq_card sub
      have := card_lt_card hX
      have := card_pos.mpr hne
      omega
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_union_le _ C
      _ ≤ t * (X.card - 1) + t * ((S \ X).card - 1) + t :=
        Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add left right)) hcross
      _ = t * (S.card - 1) := by rw [← eq, mul_add, mul_add, mul_one]

/-- Packing in the case where large cut connectivity persists after
arbitrary restrictions of the ordered pairs. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ) (F : Finset (Finset ℝ²)), 0 < k →
  let S := F.biUnion id
  let d := fun e : ℝ² × ℝ² => dist e.1 e.2
  (F : Set (Finset ℝ²)).PairwiseDisjoint id →
  (∀ T ∈ F, #T = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p 0+b*p 1=c) →
  (#S : ℝ) ≤ Real.exp ((k : ℝ)^2) →
  (∀ G : Finset (Finset ℝ²), #G ≤ k →
    (∀ T ∈ G, T ⊆ S ∧ (Collinear ℝ (T : Set ℝ²) ∨ Cospherical (T : Set ℝ²))) →
    2* #(G.biUnion id) < #S) →
  (∀ G : Finset (Finset ℝ²), #G ≤ k →
    (∀ T ∈ G, T ⊆ S ∧ ∃ u v w : ℝ², ∀ x ∈ T, ∃ t : ℝ,
      ∀ i, x i = u i + v i*t + w i*t^2) →
    2* #(G.biUnion id) < #S) →
  (∀ T ∈ F, ∀ p ∈ T,
    let G := F.erase T
    ∀ B ⊆ G.biUnion id, #(G.biUnion id) ≤ 2* #B →
    k* #B < ∑ U ∈ G, ∑ x ∈ U.filter (· ∈ B),
      let s := (B.filter fun y => dist p y = dist p x).card
      let t := ((B \ U).filter fun y => dist p y = dist p x).card
      t*(t-1)/(s-2)) →
  (let W := fun x y : ℝ² => S.filter fun p => dist p y = dist p x
    ∀ G : ℝ² → Finset ℝ², (∀ x ∈ S, G x ⊆ S.erase x) →
      (∀ r ∈ S.offDiag, (∑ x ∈ S, ((G x).filter fun y => r ∈ (W x y).offDiag).card) ≤ k^2) →
      ∀ H : ℝ² → Finset ℝ², (∀ x ∈ S, H x ⊆ S.erase x \ G x) →
        (∀ x ∈ S, ∃ J : Finset (Finset ℝ²), #J ≤ k ∧ H x ⊆ J.biUnion id ∧
          ∀ T ∈ J, Collinear ℝ (insert x (T : Set ℝ²))) →
        2*k* #S^2 < ∑ x ∈ S, ∑ y ∈ (S.erase x \ G x) \ H x, if k < (W x y).card then (W x y).card else 0) →
  (let z := fun p : ℝ² => Complex.mk (p 0) (p 1)
    let E := S.offDiag
    let f := fun e t : ℝ² × ℝ² => (z t.2-z t.1)/(z e.2-z e.1)
    ∀ A : Finset ℂ, #A ≤ k → k* #S^3 <
      ∑ e ∈ E, (E.filter fun t => d t = d e ∧ f e t ∉ A).card) →
  (∀ E ⊆ S.offDiag, ∀ w : ℝ → ℕ, 8 * (∑ r ∈ distanceSet S, w r) ≤ #S →
      ∃ B ⊆ E, 4 * #B ≤ #S ^ 2 ∧
        ∀ e ∈ E \ B, ∃ U ⊆ S, e ∈ U.offDiag ∧
          ∀ X ⊂ U, X.Nonempty →
          k+w (d e) <
            (((E.filter fun a => d a = d e) ∩ U.offDiag).filter
              fun a => ¬ (a.1 ∈ X ↔ a.2 ∈ X)).card) →
  #F ≤ C * (distinctDistances S+1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R2_H2_R1.H2 := by
  classical
  rintro bound ⟨C,pack⟩
  refine ⟨max C 8, ?_⟩
  intro k F hk hd blocks size spread curves pins bisectors rotations
  let S := F.biUnion id
  by_cases small : F.card ≤ 8 * (distinctDistances S + 1)
  · exact small.trans (Nat.mul_le_mul_right _ (le_max_right C 8))
  refine (pack k F hk hd blocks size spread curves pins bisectors rotations ?_).trans
    (Nat.mul_le_mul_right _ (le_max_left C 8))
  have hs : S.card = F.card * k := by
    dsimp [S]
    rw [card_biUnion hd]
    calc
      _ = ∑ _T ∈ F, k := sum_congr rfl fun T hT => (blocks T hT).1
      _ = _ := by simp
  have few : 8 * (distanceSet S).card * k ≤ S.card := by
    rw [hs]
    apply Nat.mul_le_mul_right
    unfold distinctDistances at small
    omega
  intro E he w hw
  let d := fun e : ℝ² × ℝ² => dist e.1 e.2
  let good := fun e : ℝ² × ℝ² => ∃ U ⊆ S, e ∈ U.offDiag ∧
    ∀ X ⊂ U, X.Nonempty → k + w (d e) <
      (((E.filter fun a => d a = d e) ∩ U.offDiag).filter
        fun a => ¬ (a.1 ∈ X ↔ a.2 ∈ X)).card
  let B := E.filter fun e => ¬ good e
  have sub : B ⊆ E := filter_subset ..
  refine ⟨B, sub, ?_, ?_⟩
  · have fiber (r : ℝ) :
        (B.filter fun e => d e = r).card ≤ (k + w r) * (S.card - 1) := by
      let A := B.filter fun e => d e = r
      have ha : A ⊆ S.offDiag := (filter_subset _ _).trans (sub.trans he)
      change A.card ≤ _
      rw [← inter_eq_left.mpr ha]
      apply bound
      intro U hu hU
      obtain ⟨e,hmem⟩ := hU
      obtain ⟨hae,heu⟩ := mem_inter.mp hmem
      obtain ⟨heb,heq⟩ := mem_filter.mp hae
      have bad : ¬ good e := (mem_filter.mp heb).2
      by_contra hcut
      apply bad
      refine ⟨U,hu,heu,?_⟩
      intro X hX hn
      rw [heq]
      refine (lt_of_not_ge (fun hc => hcut ⟨X,hX,hn,hc⟩)).trans_le (card_le_card ?_)
      intro a h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨h3,h4⟩ := mem_inter.mp h1
      obtain ⟨h5,h6⟩ := mem_filter.mp h3
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨sub h5,h6⟩,h4⟩,h2⟩
    have maps : Set.MapsTo d (B : Set (ℝ² × ℝ²)) (distanceSet S : Set ℝ) := by
      intro e h
      exact mem_image.mpr ⟨e,he (sub h),rfl⟩
    have budget : 4 * ((distanceSet S).card * k + ∑ r ∈ distanceSet S, w r) ≤ S.card := by
      change 8 * (∑ r ∈ distanceSet S, w r) ≤ S.card at hw
      rw [mul_assoc] at few
      omega
    calc
      4 * B.card = 4 * ∑ r ∈ distanceSet S, (B.filter fun e => d e = r).card :=
        congrArg (4 * ·) (card_eq_sum_card_fiberwise maps)
      _ ≤ 4 * ∑ r ∈ distanceSet S, (k + w r) * (S.card - 1) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun r _ => fiber r)
      _ = 4 * ((distanceSet S).card * k + ∑ r ∈ distanceSet S, w r) * (S.card - 1) := by
        rw [← sum_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_assoc]
      _ ≤ S.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul budget (Nat.sub_le _ _)
  · intro e h
    obtain ⟨heE,hn⟩ := mem_sdiff.mp h
    exact (show good e from by
      by_contra hbad
      exact hn (mem_filter.mpr ⟨heE,hbad⟩))

end OMA.R_Erdos89_erdos_89_R2_H2_R1_H2_R1
