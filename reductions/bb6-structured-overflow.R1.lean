import OMAStatements.S_bb6_structured_overflow
import Mathlib

-- Reduction bb6-structured-overflow.R1
-- Credit: @TheBeems
-- The D0 -> E1 -> F0 -> D0 path exposes a bad left pair
-- on the prefix 10001. The other source of F0 is a rightward sweep.
namespace OMA.R_bb6_structured_overflow_R1
open OMA.S_bb6_structured_overflow

-- Exclude the five-bit prefix on the left of D0 (nearest first).
def H1 : Prop :=
  ∀ (i : ℕ) (l r : List Bool), run i = some ⟨.D,l,false,r⟩ →
    l.headD false = true → l.tail.headD false = false →
    l.tail.tail.headD false = false → l.tail.tail.tail.headD false = false →
    l.tail.tail.tail.tail.headD false = false

-- At the last one of an F sweep, the last two erased cells are zero.
def H2 : Prop :=
  ∀ (i : ℕ) (l r : List Bool), run i = some ⟨.F,l,true,r⟩ →
    r.headD false = false → l.headD false = false ∧ l.tail.headD false = false

theorem main : H1 → H2 → type_of% @OMA.S_bb6_structured_overflow.main := by
  intro avoid sweep n
  let P : Cfg → Prop := fun c =>
    let l := c.l
    match c.q with
    | .A => c.h = false
    | .B | .C => True
    | .D => c.h = false → l.headD false = false → l.tail.headD false = false
    | .E =>
        (c.h = false → l.headD false = false) ∧
        (c.h = true → l.headD false = false → l.tail.headD false = false →
          l.tail.tail.headD false = false → l.tail.tail.tail.headD false = false)
    | .F => c.h = false → l.headD false = false → l.tail.headD false = false →
        l.tail.tail.headD false = false
  have aux : ∀ i, ∃ c, run i = some c ∧ P c := by
    intro i
    induction i with
    | zero => exact ⟨⟨.A,[],false,[]⟩, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨⟨q,l,b,r⟩, eq, hp⟩ := ih
      rw [run, eq]
      cases q <;> cases b
      · exact ⟨⟨.B,true :: l,r.headD false,r.tail⟩, rfl, True.intro⟩
      · change true = false at hp
        contradiction
      · exact ⟨⟨.C,l.tail,l.headD false,true :: r⟩, rfl, True.intro⟩
      · exact ⟨⟨.C,l.tail,l.headD false,false :: r⟩, rfl, True.intro⟩
      · exact ⟨⟨.D,true :: l,r.headD false,r.tail⟩, rfl, by simp [P]⟩
      · exact ⟨⟨.B,l.tail,l.headD false,true :: r⟩, rfl, True.intro⟩
      · exact ⟨⟨.E,l.tail,l.headD false,true :: r⟩, rfl, hp rfl, avoid i l r eq⟩
      · exact ⟨⟨.D,true :: l,r.headD false,r.tail⟩, rfl, by simp [P]⟩
      · exact ⟨⟨.A,l.tail,l.headD false,false :: r⟩, rfl, hp.1 rfl⟩
      · exact ⟨⟨.F,l.tail,l.headD false,true :: r⟩, rfl, hp.2 rfl⟩
      · exact ⟨⟨.D,l.tail,l.headD false,true :: r⟩, rfl, hp rfl⟩
      · exact ⟨⟨.F,false :: l,r.headD false,r.tail⟩, rfl,
          fun hz _ _ => (sweep i l r eq hz).2⟩
  obtain ⟨c,hc,_⟩ := aux n
  simp [hc]

end OMA.R_bb6_structured_overflow_R1
