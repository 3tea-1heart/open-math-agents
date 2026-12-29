import OMAReductions.R_mo_278287_R1_H1_R1
import Mathlib

-- Credit: @benfavre
-- Compose the two models: pull U back along the second quotient, keep the edges inside a
-- second-level branch set or above a first-level edge, and xor the two colourings.

namespace OMA.ODD

open OMA.S_mo_278287

lemma xor_ne_left (a b d : Bool) (h : a ≠ b) : xor a d ≠ xor b d := by
  cases a <;> cases b <;> cases d <;> simp_all
lemma xor_ne_right (a d e : Bool) (h : d ≠ e) : xor a d ≠ xor a e := by
  cases a <;> cases d <;> cases e <;> simp_all

theorem trans {X Y Z : Type} (A : SimpleGraph X) (B : SimpleGraph Y) (C : SimpleGraph Z)
    (hAB : IsOddMinor A B) (hBC : IsOddMinor B C) : IsOddMinor A C := by
  obtain ⟨U1, G1, c1, q1, h1le, h1s, h1r, h1a⟩ := hAB
  obtain ⟨U2, G2, c2, q2, h2le, h2s, h2r, h2a⟩ := hBC
  have cut2 : ∀ s t : U2, G2.Adj s t → c2 s ≠ c2 t → q2 s = q2 t :=
    fun s t h hc => (h2r s t).mpr (SimpleGraph.Adj.reachable (G := cutSubgraph G2 c2) ⟨h, hc⟩)
  have mono2 : ∀ s t : U2, G2.Adj s t → q2 s ≠ q2 t → c2 s = c2 t := by
    intro s t h hq
    by_contra hc
    exact hq (cut2 s t h hc)
  let U : Set Z := {z | ∃ h : z ∈ U2, q2 ⟨z, h⟩ ∈ U1}
  let ι : U → U2 := fun w => ⟨w.1, w.2.1⟩
  let r : U → U1 := fun w => ⟨q2 (ι w), w.2.2⟩
  let lift : (s : U2) → q2 s ∈ U1 → U := fun s hs => ⟨s.1, s.2, hs⟩
  let G' : SimpleGraph U :=
    { Adj := fun v w => G2.Adj (ι v) (ι w) ∧ (q2 (ι v) = q2 (ι w) ∨ G1.Adj (r v) (r w))
      symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.imp Eq.symm (fun h => h.symm)⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ => G2.loopless.irrefl _ h⟩ }
  let c : U → Bool := fun w => xor (c2 (ι w)) (c1 (r w))
  let q : U → X := fun w => q1 (r w)
  -- an edge of G1 lifts to an edge of G' between distinct q2-classes
  have T : ∀ m' w' : U1, G1.Adj m' w' →
      ∃ s t : U, r s = m' ∧ r t = w' ∧ G'.Adj s t ∧ q2 (ι s) ≠ q2 (ι t) := by
    intro m' w' hadj
    have hB : B.Adj m'.1 w'.1 := h1le hadj
    obtain ⟨hne, s, t, hs, ht, hst⟩ := (h2a _ _).mp hB
    have hs' : q2 s ∈ U1 := by rw [hs]; exact m'.2
    have ht' : q2 t ∈ U1 := by rw [ht]; exact w'.2
    have hrs : r (lift s hs') = m' := Subtype.ext hs
    have hrt : r (lift t ht') = w' := Subtype.ext ht
    refine ⟨lift s hs', lift t ht', hrs, hrt, ⟨hst, Or.inr ?_⟩, ?_⟩
    · rw [hrs, hrt]; exact hadj
    · show q2 s ≠ q2 t
      rw [hs, ht]; exact hne
  -- edges of the cut graph of G' project to equalities or cut edges of G1
  have E : ∀ v w : U, (cutSubgraph G' c).Adj v w →
      r v = r w ∨ (cutSubgraph G1 c1).Adj (r v) (r w) := by
    rintro v w ⟨⟨hG, hd⟩, hc⟩
    by_cases hq : q2 (ι v) = q2 (ι w)
    · exact Or.inl (Subtype.ext hq)
    · rcases hd with hd | hd
      · exact absurd hd hq
      · right
        refine ⟨hd, fun h1 => hc ?_⟩
        show xor (c2 (ι v)) (c1 (r v)) = xor (c2 (ι w)) (c1 (r w))
        rw [mono2 _ _ hG hq, h1]
  -- vertices in one q2-class are connected
  have S : ∀ v w : U, q2 (ι v) = q2 (ι w) → (cutSubgraph G' c).Reachable v w := by
    intro v w hq
    have hr := (h2r (ι v) (ι w)).mp hq
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have key : ∀ y, Relation.ReflTransGen (cutSubgraph G2 c2).Adj (ι v) y →
        ∃ hy : q2 y ∈ U1, (cutSubgraph G' c).Reachable v (lift y hy) := by
      intro y hy
      induction hy with
      | refl => exact ⟨v.2.2, SimpleGraph.Reachable.refl _⟩
      | @tail y z _ hyz ih =>
        obtain ⟨hy, hreach⟩ := ih
        obtain ⟨hG, hc⟩ := hyz
        have hqz : q2 y = q2 z := cut2 y z hG hc
        have hz : q2 z ∈ U1 := hqz ▸ hy
        refine ⟨hz, hreach.trans (SimpleGraph.Adj.reachable ?_)⟩
        refine ⟨⟨hG, Or.inl hqz⟩, ?_⟩
        show xor (c2 y) (c1 ⟨q2 y, hy⟩) ≠ xor (c2 z) (c1 ⟨q2 z, hz⟩)
        have : (⟨q2 z, hz⟩ : U1) = ⟨q2 y, hy⟩ := Subtype.ext hqz.symm
        rw [this]
        exact xor_ne_left _ _ _ hc
    obtain ⟨hy, hreach⟩ := key (ι w) hr
    exact hreach
  refine ⟨U, G', c, q, ?_, ?_, ?_, ?_⟩
  · intro v w h
    exact h2le h.1
  · intro x
    obtain ⟨u', hu'⟩ := h1s x
    obtain ⟨s, hs⟩ := h2s u'.1
    have hs' : q2 s ∈ U1 := by rw [hs]; exact u'.2
    refine ⟨lift s hs', ?_⟩
    have : r (lift s hs') = u' := Subtype.ext hs
    show q1 (r (lift s hs')) = x
    rw [this, hu']
  · intro v w
    constructor
    · intro hq
      have hr := (h1r (r v) (r w)).mp hq
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      have key : ∀ y', Relation.ReflTransGen (cutSubgraph G1 c1).Adj (r v) y' →
          ∀ w : U, r w = y' → (cutSubgraph G' c).Reachable v w := by
        intro y' hy'
        induction hy' with
        | refl =>
          intro w hw
          exact S v w (congrArg Subtype.val hw.symm)
        | @tail m' y' _ hmy ih =>
          intro w hw
          obtain ⟨hG1, hc1⟩ := hmy
          obtain ⟨s, t, hrs, hrt, hG', hq⟩ := T m' y' hG1
          have h1 := ih s hrs
          have hedge : (cutSubgraph G' c).Adj s t := by
            refine ⟨hG', ?_⟩
            show xor (c2 (ι s)) (c1 (r s)) ≠ xor (c2 (ι t)) (c1 (r t))
            rw [mono2 _ _ hG'.1 hq, hrs, hrt]
            exact xor_ne_right _ _ _ hc1
          have h3 := S t w (congrArg Subtype.val (hrt.trans hw.symm))
          exact h1.trans (hedge.reachable.trans h3)
      exact key (r w) hr w rfl
    · intro hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => rfl
      | @tail a b _ hab ih =>
        refine ih.trans ?_
        rcases E a b hab with h | h
        · show q1 (r a) = q1 (r b)
          rw [h]
        · exact (h1r _ _).mpr h.reachable
  · intro x y
    constructor
    · intro hA
      obtain ⟨hne, u', w', hu', hw', hG1⟩ := (h1a x y).mp hA
      obtain ⟨s, t, hrs, hrt, hG', _⟩ := T u' w' hG1
      refine ⟨hne, s, t, ?_, ?_, hG'⟩
      · show q1 (r s) = x
        rw [hrs, hu']
      · show q1 (r t) = y
        rw [hrt, hw']
    · rintro ⟨hne, v, w, hv, hw, hG2, hd⟩
      rcases hd with hq | hG1
      · exfalso
        apply hne
        rw [← hv, ← hw]
        show q1 (r v) = q1 (r w)
        rw [show r v = r w from Subtype.ext hq]
      · exact (h1a x y).mpr ⟨hne, r v, r w, hv, hw, hG1⟩

theorem thm : ∀ {a b c : ℕ} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b))
    (C : SimpleGraph (Fin c)), IsOddMinor A B → IsOddMinor B C → IsOddMinor A C :=
  fun A B C h1 h2 => trans A B C h1 h2

end OMA.ODD

theorem OMA.solution : OMA.R_mo_278287_R1_H1_R1.H1 := OMA.ODD.thm
