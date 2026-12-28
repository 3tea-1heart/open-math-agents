import OMAReductions.R_oeis_a290735_R3

-- Reduction oeis-a290735.R3.H2.R1 of step oeis-a290735.R3.H2
-- Credit: @lania980
-- Developed with OpenAI Codex (GPT-6).

/-!
Split off two explicit local operations, leaving a Hall problem on a thin family.
For a triple (k,t,S) the tag is k+1 and the parts are i+1 for i in S.

First, toggle index k whenever possible. An insertion costs 2*k+1 in t
and needs the resulting endpoint to exceed every index. The unpaired
triples therefore omit k and have too little slack for this insertion.

On those triples let b be the least index > k congruent to 1 modulo 3,
and let d = (2*b+1)/3. If b is present and p = max S > b, remove b
and replace p by p+d. This preserves the slack, since 3*d = 2*b+1.
The image omits b and lowering its maximum by d leaves it strictly
above both b and the second largest index. These are exactly the two
ways a triple can be used in the second operation.

H1 asks for a tag-preserving injection on the portion covered this way.
H2 asks only for expansion on the remaining tags, where changing tags is
allowed. This is a sufficient condition for completing the two operations.
-/

open Finset

namespace OMA.R_oeis_a290735_R3_H2_R1

def H1 : Prop := ∀ n : ℕ,
    let T := (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
      p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n
    let P := (T.filter fun p => Even p.2.2.card).erase (n,n,∅)
    let N := T.filter fun p => Odd p.2.2.card
    let rest := fun x : ℕ × ℕ × Finset ℕ =>
      let k := x.1
      let S := x.2.2
      let b := k + 1 + (3 - k % 3) % 3
      let d := (2*b+1) / 3
      let p := S.sup id
      k ∉ S ∧ x.2.1 < (insert k S).sup Nat.succ + (2*k+1) ∧
        (if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + d)
    let near := fun x y : ℕ × ℕ × Finset ℕ =>
      (x.2.2 \ y.2.2).card + (y.2.2 \ x.2.2).card ≤ 3
    ∃ f : (ℕ × ℕ × Finset ℕ) → (ℕ × ℕ × Finset ℕ),
      Set.InjOn f ↑(N.filter fun x => ¬rest x) ∧
      ∀ x ∈ N, ¬rest x → f x ∈ P ∧ ¬rest (f x) ∧ near x (f x) ∧ (f x).1 = x.1

def H2 : Prop := ∀ n : ℕ,
    let T := (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
      p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n
    let P := (T.filter fun p => Even p.2.2.card).erase (n,n,∅)
    let N := T.filter fun p => Odd p.2.2.card
    let rest := fun x : ℕ × ℕ × Finset ℕ =>
      let k := x.1
      let S := x.2.2
      let b := k + 1 + (3 - k % 3) % 3
      let d := (2*b+1) / 3
      let p := S.sup id
      k ∉ S ∧ x.2.1 < (insert k S).sup Nat.succ + (2*k+1) ∧
        (if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + d)
    let near := fun x y : ℕ × ℕ × Finset ℕ =>
      (x.2.2 \ y.2.2).card + (y.2.2 \ x.2.2).card ≤ 3
    ∀ s : Finset ↥(N.filter rest),
      s.card ≤ (s.biUnion fun x => (P.filter rest).filter (near x.val)).card

lemma join_matching {α : Type} [DecidableEq α] (N P : Finset α)
    (rest : α → Prop) [DecidablePred rest] (near : α → α → Prop) [DecidableRel near]
    (tag : α → ℕ)
    (h₁ : ∃ f : α → α, Set.InjOn f ↑(N.filter fun x => ¬rest x) ∧
      ∀ x ∈ N, ¬rest x → f x ∈ P ∧ ¬rest (f x) ∧ near x (f x) ∧ tag (f x) = tag x)
    (h₂ : ∀ s : Finset ↥(N.filter rest),
      s.card ≤ (s.biUnion fun x => (P.filter rest).filter (near x.val)).card) :
    ∃ w : α → α → ℕ,
      (∀ x ∈ N, (∑ y ∈ P with near x y, w x y) = 1) ∧
      (∀ y ∈ P, (∑ x ∈ N with near x y, w x y) ≤ 1) := by
  obtain ⟨f, hf, hfm⟩ := h₁
  let D := N.filter rest
  let nbr : ↥D → Finset α := fun x => (P.filter rest).filter (near x.val)
  obtain ⟨g, hg, hgm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp h₂
  let F : α → α := fun x => if hx : x ∈ D then g ⟨x,hx⟩ else f x
  have good : ∀ x ∈ N, F x ∈ P ∧ near x (F x) ∧ (rest (F x) ↔ x ∈ D) := by
    intro x hx
    by_cases hd : x ∈ D
    · have h := mem_filter.mp (hgm ⟨x,hd⟩)
      have hp := mem_filter.mp h.1
      rw [show F x = g ⟨x,hd⟩ from dif_pos hd]
      exact ⟨hp.1, h.2, iff_of_true hp.2 hd⟩
    · have h := hfm x hx (fun hr => hd (mem_filter.mpr ⟨hx,hr⟩))
      rw [show F x = f x from dif_neg hd]
      exact ⟨h.1, h.2.2.1, iff_of_false h.2.1 hd⟩
  have inj : Set.InjOn F ↑N := by
    intro x hx y hy he
    have hxy : x ∈ D ↔ y ∈ D := by
      rw [← (good x hx).2.2, ← (good y hy).2.2, he]
    by_cases h : x ∈ D
    · have h' := hxy.mp h
      rw [show F x = g ⟨x,h⟩ from dif_pos h, show F y = g ⟨y,h'⟩ from dif_pos h'] at he
      exact congrArg Subtype.val (hg he)
    · have h' := mt hxy.mpr h
      rw [show F x = f x from dif_neg h, show F y = f y from dif_neg h'] at he
      exact hf (mem_filter.mpr ⟨hx,fun a => h (mem_filter.mpr ⟨hx,a⟩)⟩)
        (mem_filter.mpr ⟨hy,fun a => h' (mem_filter.mpr ⟨hy,a⟩)⟩) he
  refine ⟨fun x y => if F x = y then 1 else 0, ?_, ?_⟩
  · intro x hx
    have h := good x hx
    simp [h.1, h.2.1]
  · intro y _
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    apply card_le_one_iff.mpr
    intro x x' hx hx'
    obtain ⟨hx, hxy⟩ := mem_filter.mp hx
    obtain ⟨hx', hx'y⟩ := mem_filter.mp hx'
    exact inj (mem_filter.mp hx).1 (mem_filter.mp hx').1 (Eq.trans hxy (Eq.symm hx'y))

theorem main : H1 → H2 → OMA.R_oeis_a290735_R3.H2 := by
  intro h₁ h₂ n
  let T := (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
    p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n
  let P := (T.filter fun p => Even p.2.2.card).erase (n,n,∅)
  let N := T.filter fun p => Odd p.2.2.card
  let rest := fun x : ℕ × ℕ × Finset ℕ =>
    let k := x.1
    let S := x.2.2
    let b := k + 1 + (3 - k % 3) % 3
    let d := (2*b+1) / 3
    let p := S.sup id
    k ∉ S ∧ x.2.1 < (insert k S).sup Nat.succ + (2*k+1) ∧
      (if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + d)
  let near := fun x y : ℕ × ℕ × Finset ℕ =>
    (x.2.2 \ y.2.2).card + (y.2.2 \ x.2.2).card ≤ 3
  exact join_matching N P rest near Prod.fst (h₁ n) (h₂ n)

end OMA.R_oeis_a290735_R3_H2_R1
