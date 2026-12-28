import OMAStatements.S_sse_decidable
import Mathlib

-- Reduction sse-decidable.R1
-- Credit: @TheBeems
-- Bound both matrix sizes and both factor sums on the positive side.
-- On the negative side require only local invariance and separation.
-- The two uniform checks act on lists, retaining malformed inputs.

namespace OMA.R_sse_decidable_R1
open OMA.S_sse_decidable Relation

private theorem searchNat {α : Type} [Primcodable α] (P : α → ℕ → Prop)
    (h : ComputablePred (fun p : α × ℕ => P p.1 p.2)) :
    REPred (fun a => ∃ n, P a n) := by
  classical
  have q : Partrec (fun x => Nat.rfind fun n => Part.some (decide (P x n))) :=
    Partrec.rfind h.decide.partrec
  apply q.dom_re.of_eq
  intro x
  erw [Nat.rfind_dom]
  simp [Part.mem_some_iff]

private theorem boundedPath {β : Type} (r : β → β → Prop) (E : ℕ → β → β → Prop)
    (mono : ∀ k l, k ≤ l → E k ≤ E l)
    (cover : ∀ x y, r x y ↔ ∃ k, E k x y) (x y : β) :
    ReflTransGen r x y ↔ ∃ k, ReflTransGen (E k) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,.refl⟩
    | tail _ e ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := (cover _ _).mp e
      exact ⟨max k l, (ReflTransGen.mono (mono k _ (le_max_left k l)) _ _ hk).tail
        (mono l _ (le_max_right k l) _ _ hl)⟩
  · rintro ⟨k,hk⟩
    have inc : E k ≤ r := fun a b h => (cover a b).mpr ⟨k,h⟩
    exact ReflTransGen.mono inc _ _ hk

def H1 : Prop :=
  let E := fun (k : ℕ) (X Y : Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ) =>
    ∃ (R : Matrix (Fin X.1) (Fin Y.1) ℕ) (S : Matrix (Fin Y.1) (Fin X.1) ℕ),
      X.2 = R * S ∧ Y.2 = S * R ∧
      X.1 + Y.1 + (∑ i, ∑ j, R i j) + (∑ i, ∑ j, S i j) ≤ k
  ComputablePred fun p : (List (List ℕ) × List (List ℕ)) × ℕ =>
    WellFormed p.1.1 ∧ WellFormed p.1.2 ∧
    ReflTransGen (E p.2) (toMat p.1.1) (toMat p.1.2)

def H2 : Prop :=
  ∃ F : ℕ → (Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ) → Bool,
    (∀ i X Y, ElemStep X Y → F i X = F i Y) ∧
    (∀ L K, WellFormed L → WellFormed K →
      ¬ ReflTransGen ElemStep (toMat L) (toMat K) → ∃ i, F i (toMat L) ≠ F i (toMat K)) ∧
    ComputablePred fun p : (List (List ℕ) × List (List ℕ)) × ℕ =>
      ¬ WellFormed p.1.1 ∨ ¬ WellFormed p.1.2 ∨ F p.2 (toMat p.1.1) ≠ F p.2 (toMat p.1.2)

theorem main : H1 → H2 → type_of% @OMA.S_sse_decidable.main := by
  classical
  rintro pos ⟨F,step,sep,neg⟩
  let E := fun (k : ℕ) (X Y : Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ) =>
    ∃ (R : Matrix (Fin X.1) (Fin Y.1) ℕ) (S : Matrix (Fin Y.1) (Fin X.1) ℕ),
      X.2 = R * S ∧ Y.2 = S * R ∧
      X.1 + Y.1 + (∑ i, ∑ j, R i j) + (∑ i, ∑ j, S i j) ≤ k
  have mono : ∀ k l, k ≤ l → E k ≤ E l := by
    rintro k l h X Y ⟨R,S,r,s,c⟩
    exact ⟨R,S,r,s,c.trans h⟩
  have cover : ∀ X Y, ElemStep X Y ↔ ∃ k, E k X Y := by
    intro X Y
    constructor
    · rintro ⟨R,S,r,s⟩
      exact ⟨_,R,S,r,s,le_rfl⟩
    · rintro ⟨_,R,S,r,s,_⟩
      exact ⟨R,S,r,s⟩
  have stable (i : ℕ) {X Y} (h : ReflTransGen ElemStep X Y) : F i X = F i Y := by
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (step i _ _ e)
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  constructor
  · let P := fun (p : List (List ℕ) × List (List ℕ)) (k : ℕ) =>
      WellFormed p.1 ∧ WellFormed p.2 ∧ ReflTransGen (E k) (toMat p.1) (toMat p.2)
    apply (searchNat P pos).of_eq
    intro p
    constructor
    · rintro ⟨k,h,g,t⟩
      exact ⟨h,g,(boundedPath ElemStep E mono cover _ _).mpr ⟨k,t⟩⟩
    · rintro ⟨h,g,t⟩
      obtain ⟨k,v⟩ := (boundedPath ElemStep E mono cover _ _).mp t
      exact ⟨k,h,g,v⟩
  · let Q := fun (p : List (List ℕ) × List (List ℕ)) (i : ℕ) =>
      ¬ WellFormed p.1 ∨ ¬ WellFormed p.2 ∨ F i (toMat p.1) ≠ F i (toMat p.2)
    apply (searchNat Q neg).of_eq
    intro p
    constructor
    · rintro ⟨i,h | h | h⟩ ⟨a,b,t⟩
      · exact h a
      · exact h b
      · exact h (stable i t)
    · intro h
      by_cases a : WellFormed p.1
      · by_cases b : WellFormed p.2
        · obtain ⟨i,hi⟩ := sep _ _ a b (fun t => h ⟨a,b,t⟩)
          exact ⟨i,Or.inr (Or.inr hi)⟩
        · exact ⟨0,Or.inr (Or.inl b)⟩
      · exact ⟨0,Or.inl a⟩

end OMA.R_sse_decidable_R1
