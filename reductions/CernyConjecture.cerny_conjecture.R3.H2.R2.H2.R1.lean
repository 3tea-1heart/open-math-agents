import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2
import Mathlib

-- Credit: @bigdegenenergy
-- Small quotient strategy inspired by Rodaro and Venturi, arXiv 2612.02285,
-- Proposition 7.1. In a smallest counterexample, first reset a quotient,
-- then combine rank bounds with internal pair counting to exclude all
-- fibers of size at most six. Excluding sparse invariant graphs also
-- constrains simple systems, where the only smaller quotient has one state.
namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1

open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R3
open OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2

-- The cubic bound is sufficient for all small quotients.
def H1 : Prop :=
  ∀ (A I : Type) [Fintype I], Fintype.card I ≤ 6 →
    ∀ M : DFA A I, M.IsSynchronizing →
    ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card I+1).choose 3

-- Only systems with a common identified pair for all proper quotients remain.
-- Each fiber has size at least seven. Even simple systems are restricted:
-- every nonempty invariant graph must have more than 3(n-1)/2 edges.
-- Every distinct pair must reach a pair needing more than n steps to merge.
-- Moreover we can drive either endpoint to any prescribed state and still
-- keep the pair distinct after any one prescribed admissible transition.
def H2 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
  ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
  let n := Fintype.card Q
  let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
  (∀ S, 1 < S.card → ∃ f, A f ∧ g (S.image f) < g S) →
  (∀ L : Finset Q, L.Nonempty → (∀ f, A f → ∀ x ∈ L, f x ∈ L) → L = univ) →
  (∀ S, g S < 2^n) →
  (∀ f, A f → let r := (univ.image f).card
              5 ≤ r ∧ (n-1)^2+n+1 < 2^(r-1)*(n-r+3)) →
  let C (m : ℕ) := if m ≤ 6 then (m+1).choose 3 else (m-1)^2
  ∀ q : Q,
  let M : DFA {f // A f} Q := ⟨fun x a => a.val x,q,∅⟩
  let e := M.evalFrom
  ((∀ x y, x ≠ y → ∃ w, n < g {e x w,e y w}) ∧
  (∀ x y z, x ≠ y → ∀ f, A f → ∃ w, e x w = z ∧ f (e y w) ≠ f z) ∧
  (∀ E : Finset (Finset Q), E.Nonempty → (∀ P ∈ E, P.card = 2) →
    (∀ f, A f → ∀ P ∈ E, 1 < (P.image f).card → P.image f ∈ E) →
    3*(n-1) < 2*E.card) ∧
  (∃ x y : Q, x ≠ y ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (p : Q → I),
    Function.Surjective p → Fintype.card I < n →
    (∀ f, A f → ∀ a b, p a = p b → p (f a) = p (f b)) →
    let m := Fintype.card I
    let F := fun i => univ.filter (fun a => p a = i)
    let d := (univ.biUnion fun i => (F i).powersetCard 2).card
    p x = p y ∧ ∀ i, 7 ≤ (F i).card ∧ ∀ j, 1 ≤ j → j ≤ (F i).card →
      (n-1)^2+n+2 < 2^((F i).card-j)*(C m+(m-1)+(n-(F i).card)+2)+(j-1)*d+j)) →
  g univ ≤ (n-1)^2

-- A violation with all smaller transitive systems bounded forces the
-- pair, edge and quotient restrictions used in the preceding step.
def H3 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
  ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
  let n := Fintype.card Q
  let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
  (∀ S, 1 < S.card → ∃ f, A f ∧ g (S.image f) < g S) →
  (∀ L : Finset Q, L.Nonempty → (∀ f, A f → ∀ x ∈ L, f x ∈ L) → L = univ) →
  (n-1)^2 < g univ →
  let C (m : ℕ) := if m ≤ 6 then (m+1).choose 3 else (m-1)^2
  (∀ (I : Type) [Fintype I], Fintype.card I < n →
    ∀ B : DFA {f // A f} I, B.IsSynchronizing → (∀ a b, ∃ w, B.evalFrom a w = b) →
    ∃ w, B.IsSynchronizingWord w ∧ w.length ≤ C (Fintype.card I)) →
  ∀ q : Q,
  let M : DFA {f // A f} Q := ⟨fun x a => a.val x,q,∅⟩
  let e := M.evalFrom
  (∀ x y, x ≠ y → ∃ w, n < g {e x w,e y w}) ∧
  (∀ x y z, x ≠ y → ∀ f, A f → ∃ w, e x w = z ∧ f (e y w) ≠ f z) ∧
  (∀ E : Finset (Finset Q), E.Nonempty → (∀ P ∈ E, P.card = 2) →
    (∀ f, A f → ∀ P ∈ E, 1 < (P.image f).card → P.image f ∈ E) →
    3*(n-1) < 2*E.card) ∧
  (∃ x y : Q, x ≠ y ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (p : Q → I),
    Function.Surjective p → Fintype.card I < n →
    (∀ f, A f → ∀ a b, p a = p b → p (f a) = p (f b)) →
    let m := Fintype.card I
    let F := fun i => univ.filter (fun a => p a = i)
    let d := (univ.biUnion fun i => (F i).powersetCard 2).card
    p x = p y ∧ ∀ i, 7 ≤ (F i).card ∧ ∀ j, 1 ≤ j → j ≤ (F i).card →
      (n-1)^2+n+2 < 2^((F i).card-j)*(C m+(m-1)+(n-(F i).card)+2)+(j-1)*d+j)

-- Retain the transition inequalities in the parent distance construction.
theorem distances_with_letters {Q α : Type} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hs : M.IsSynchronizing) :
    ∃ h : Finset Q → ℕ,
      (∀ S, h S = 0 ↔ S.card ≤ 1) ∧ Monotone h ∧ (∀ a, ∀ S, h S ≤ h (S.image (fun q => M.step q a)) + 1) ∧
      (∀ S, 1 < S.card → ∃ f : Q → Q,
        (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) ∧
      ∃ w, M.IsSynchronizingWord w ∧ w.length = h Finset.univ := by
  classical
  let im (S : Finset Q) (w : List α) := S.image (fun q => M.evalFrom q w)
  have nilIm (S : Finset Q) : im S [] = S := by simp [im]
  have consIm (S : Finset Q) (a : α) (w : List α) :
      im S (a :: w) = im (S.image (fun q => M.step q a)) w := by
    simp [im, Finset.image_image, Function.comp_def, DFA.evalFrom_cons]
  have small (w : List α) : (im Finset.univ w).card ≤ 1 ↔ M.IsSynchronizingWord w := by
    constructor
    · intro b
      refine ⟨M.evalFrom M.start w, fun q => Finset.card_le_one.mp b _ ?_ _ ?_⟩ <;>
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rintro ⟨p, hp⟩
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hp q).trans (hp r).symm
  have ex (S : Finset Q) : ∃ k, ∃ w : List α, w.length = k ∧ (im S w).card ≤ 1 := by
    obtain ⟨w, hw⟩ := hs
    refine ⟨_, w, rfl, le_trans (Finset.card_le_card ?_) ((small w).2 hw)⟩
    exact Finset.image_subset_image (Finset.subset_univ S)
  let h (S : Finset Q) := Nat.find (ex S)
  have witness (S : Finset Q) :
      ∃ w : List α, w.length = h S ∧ (im S w).card ≤ 1 := Nat.find_spec (ex S)
  have minimal (S : Finset Q) (w : List α) (b : (im S w).card ≤ 1) :
      h S ≤ w.length := Nat.find_min' (ex S) ⟨w, rfl, b⟩
  have admiss (a : α) (S : Finset Q) : h S ≤ h (S.image (fun q => M.step q a)) + 1 := by
    obtain ⟨w, hw, hc⟩ := witness (S.image (fun q => M.step q a))
    simpa [hw] using minimal S (a :: w) (by rwa [consIm])
  refine ⟨h, ?_, ?_, admiss, ?_, ?_⟩
  · intro S
    constructor
    · intro hS
      obtain ⟨w, hw, hc⟩ := witness S
      have : w = [] := List.length_eq_zero_iff.mp (hw.trans hS)
      simpa [this, nilIm] using hc
    · intro hS
      simpa using minimal S [] (by simpa [nilIm] using hS)
  · intro S T sub
    obtain ⟨w, hw, hc⟩ := witness T
    rw [← hw]
    exact minimal S w ((Finset.card_le_card (Finset.image_subset_image sub)).trans hc)
  · intro S hS
    obtain ⟨w, hw, hc⟩ := witness S
    cases w with
    | nil => simp [nilIm] at hc; omega
    | cons a w =>
      refine ⟨_, admiss a, ?_⟩
      rw [consIm] at hc
      have hmin := minimal _ w hc
      simp at hw
      omega
  · obtain ⟨w, hw, hc⟩ := witness Finset.univ
    exact ⟨w, (small w).1 hc, hw⟩

-- The induction only descends to smaller quotients. Their transition
-- maps come from admissible maps, so strong connectivity descends too.
lemma inductive_bound (small : H1) (core : H2) (structureStep : H3) (n : ℕ)
    (Q : Type) [Fintype Q] [DecidableEq Q] (eq : Fintype.card Q = n)
    (hn : 7 ≤ Fintype.card Q)
    (g : Finset Q → ℕ) (zero : ∀ S, g S = 0 ↔ S.card ≤ 1) (mono : Monotone g)
    (down : ∀ S, 1 < S.card → ∃ f : Q → Q, (∀ T, g T ≤ g (T.image f) + 1) ∧ g (S.image f) < g S)
    (strong : ∀ L : Finset Q, L.Nonempty →
      (∀ f : Q → Q, (∀ T, g T ≤ g (T.image f) + 1) → ∀ x ∈ L, f x ∈ L) → L = univ) : g univ ≤ (Fintype.card Q - 1)^2 := by
  classical
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    by_contra! bad
    let q := Classical.arbitrary Q
    apply (not_le.mpr bad)
    refine core Q hn g zero mono down strong (height_range g zero down)
      (rank_obstruction g hn zero down (not_le.mpr bad)) q
      (structureStep Q hn g zero mono down strong bad ?_ q)
    intro K inst lt M sync trans
    by_cases tiny : Fintype.card K ≤ 6
    · simp only [if_pos tiny]
      exact small _ K tiny M sync
    obtain ⟨h,hz,hm,ha,hd,w,hw,hl⟩ := distances_with_letters M sync
    refine ⟨w,hw,?_⟩
    simp only [hl,if_neg tiny]
    apply ih (Fintype.card K) (by omega) K rfl (by omega) h hz hm hd
    intro L hL closed
    obtain ⟨x,hx⟩ := hL
    apply eq_univ_of_forall
    intro y
    obtain ⟨v,rfl⟩ := trans x y
    exact closed_eval M L (fun a => closed _ (ha a)) v hx

theorem main : H1 → H2 → H3 → OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2.H2 := by
  intro small core structureStep Q inst dec hn g zero mono _ down _ strong
  exact inductive_bound small core structureStep _ Q rfl hn g zero mono down strong

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1
