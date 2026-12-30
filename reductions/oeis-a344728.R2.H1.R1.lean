import OMAReductions.R_oeis_a344728_R2

-- Credit: @vika527
-- Source: https://oeis.org/A344728
/-!
For orientation invariance in type D, normalize the spine one arrow at a time.
Once every spine arrow points the same way, only four orientations of the
two fork arrows remain. The Euler form ignores all other indices.
-/

namespace OMA.R_oeis_a344728_R2_H1_R1

open TypeDTilting.Cross

private theorem intervals_card_congr {f : ℕ} {o p : ℕ → Bool}
    (agree : ∀ i < f + 2, o i = p i) :
    Nat.card (LinearIntervals (f := f) o) = Nat.card (LinearIntervals (f := f) p) := by
  have euler : eul (f := f) o = eul p := by
    have matrix : D f o = D f p := by
      funext i j
      have fork := agree f (by omega)
      have last := agree (f + 1) (by omega)
      simp only [D, TypeDTilting.Axis.entry, TypeDTilting.Axis.isolated,
        TypeDTilting.Axis.edgeSign, TypeDTilting.Axis.alpha, fork, last,
        agree i.val i.isLt, agree j.val j.isLt]
      rfl
    funext x y
    unfold eul form
    rw [matrix]
  let tilt : ActualTilt (f := f) o ≃ ActualTilt p :=
    Equiv.subtypeEquivRight fun M => by simp only [isTilt, euler]
  have below (M N : ActualTilt (f := f) o) :
      tiltBelow o M N ↔ tiltBelow p (tilt M) (tilt N) := by
    change generated o M.val ⊆ generated o N.val ↔
      generated p M.val ⊆ generated p N.val
    simp only [generated, euler]
  have linear (M N : ActualTilt (f := f) o) :
      linearTilt o M N ↔ linearTilt p (tilt M) (tilt N) := by
    constructor
    · rintro ⟨order, chain⟩
      refine ⟨(below M N).mp order, ?_⟩
      intro X hX Y hY
      obtain ⟨X, rfl⟩ := tilt.surjective X
      obtain ⟨Y, rfl⟩ := tilt.surjective Y
      exact (chain X ⟨(below M X).mpr hX.1, (below X N).mpr hX.2⟩
        Y ⟨(below M Y).mpr hY.1, (below Y N).mpr hY.2⟩).imp
        (below X Y).mp (below Y X).mp
    · rintro ⟨order, chain⟩
      refine ⟨(below M N).mpr order, ?_⟩
      intro X hX Y hY
      exact (chain (tilt X) ⟨(below M X).mp hX.1, (below X N).mp hX.2⟩
        (tilt Y) ⟨(below M Y).mp hY.1, (below Y N).mp hY.2⟩).imp
        (below X Y).mpr (below Y X).mpr
  exact Nat.card_congr (Equiv.subtypeEquiv (tilt.prodCongr tilt) fun pair =>
    linear pair.1 pair.2)

/-- With all earlier spine arrows normalized, setting the next one preserves the count. -/
def H1 : Prop :=
  ∀ (f : ℕ), 0 < f → ∀ (o : ℕ → Bool) (i : ℕ), i < f →
    (∀ j < i, o j = true) → o i = false →
    Nat.card (LinearIntervals (f := f) o) =
      Nat.card (LinearIntervals (f := f) (Function.update o i true))

/-- Compare the four fork orientations after the spine has been normalized. -/
def H2 : Prop :=
  ∀ (f : ℕ), 0 < f → ∀ b c : Bool,
    Nat.card (LinearIntervals (f := f)
      (fun i => if i = f then b else if i = f + 1 then c else true)) =
      Nat.card (LinearIntervals (f := f) (fun _ => true))

theorem main : H1 → H2 → OMA.R_oeis_a344728_R2.H1 := by
  intro spine fork f hf o p
  have normalize (q : ℕ → Bool) :
      Nat.card (LinearIntervals (f := f) q) =
        Nat.card (LinearIntervals (f := f) (fun _ => true)) := by
    let cut (n : ℕ) (i : ℕ) := if i < n then true else q i
    have counts (n : ℕ) (hn : n ≤ f) :
        Nat.card (LinearIntervals (f := f) q) =
          Nat.card (LinearIntervals (f := f) (cut n)) := by
      induction n with
      | zero => simp only [cut, Nat.not_lt_zero, if_false]
      | succ n ih =>
        have step : cut (n + 1) = Function.update (cut n) n true := by
          funext i
          by_cases hi : i = n
          · subst i
            simp [cut]
          · rw [Function.update_of_ne hi]
            have bounds : i < n + 1 ↔ i < n := by omega
            simp only [cut, bounds]
        rw [step]
        refine (ih (by omega)).trans ?_
        cases h : cut n n with
        | false =>
          exact spine f hf (cut n) n (by omega) (fun j hj => by simp [cut, hj]) h
        | true =>
          rw [← h, Function.update_eq_self]
    let canonical (i : ℕ) := if i = f then q f else if i = f + 1 then q (f + 1) else true
    have same : Nat.card (LinearIntervals (f := f) (cut f)) =
        Nat.card (LinearIntervals (f := f) canonical) := by
      apply intervals_card_congr
      intro i hi
      rcases lt_or_ge i f with small | large
      · simp [cut, canonical, small, show i ≠ f by omega, show i ≠ f + 1 by omega]
      · have atFork : i = f ∨ i = f + 1 := by omega
        rcases atFork with rfl | rfl
        · simp [cut, canonical]
        · simp [cut, canonical]
    exact (counts f le_rfl).trans (same.trans (fork f hf (q f) (q (f + 1))))
  exact (normalize o).trans (normalize p).symm

end OMA.R_oeis_a344728_R2_H1_R1
