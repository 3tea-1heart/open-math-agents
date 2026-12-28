import Mathlib.Init

namespace OMA.S_mo_69726

/-- A sieve on an object `U` in a preorder `(Obj, le)` is a downward-closed family of objects
mapping to `U`. -/
structure Sieve (Obj : Type) (le : Obj → Obj → Prop) (U : Obj) where
  mem : Obj → Prop
  le_obj : ∀ {V : Obj}, mem V → le V U
  downward : ∀ {V W : Obj}, le W V → mem V → mem W

/-- The maximal sieve on `U`, consisting of all objects below `U`. -/
def maxSieve {Obj : Type} {le : Obj → Obj → Prop}
    (trans : ∀ {a b c}, le a b → le b c → le a c) (U : Obj) : Sieve Obj le U where
  mem V := le V U
  le_obj h := h
  downward hWV hVU := trans hWV hVU

/-- Pullback of a sieve `S` on `U` along `le V U`. -/
def pullbackSieve {Obj : Type} {le : Obj → Obj → Prop}
    (trans : ∀ {a b c : Obj}, le a b → le b c → le a c)
    {U V : Obj} (S : Sieve Obj le U) (_hVU : le V U) : Sieve Obj le V where
  mem W := le W V ∧ S.mem W
  le_obj h := h.1
  downward hXW h := ⟨trans hXW h.1, S.downward hXW h.2⟩

/-- Axioms of a Grothendieck topology on a preorder `(Obj, le)` (Deligne, SGA 4½, Arcata,
Sections 1–2): maximality, stability under pullback, and transitivity. -/
structure GrothendieckTopology (Obj : Type) (le : Obj → Obj → Prop)
    (refl : ∀ a, le a a) (trans : ∀ {a b c : Obj}, le a b → le b c → le a c) where
  covers : (U : Obj) → Sieve Obj le U → Prop
  maximal : ∀ U : Obj, covers U ⟨fun V => le V U, fun h => h, fun hWV hVU => trans hWV hVU⟩
  stability : ∀ {U V : Obj} (S : Sieve Obj le U) (hVU : le V U),
    covers U S → covers V (pullbackSieve (Obj := Obj) (le := le) trans S hVU)
  transitivity : ∀ {U : Obj} (S R : Sieve Obj le U),
    covers U S →
    (∀ (V : Obj) (hVU : le V U), S.mem V →
      covers V (pullbackSieve (Obj := Obj) (le := le) trans R hVU)) →
    covers U R

/-- Existence of the discrete and indiscrete Grothendieck topologies on any preorder, and
upward-closure of covering sieves in any Grothendieck topology. -/
theorem main :
    ∀ (Obj : Type) (le : Obj → Obj → Prop)
      (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c),
      (∃ T : GrothendieckTopology Obj le refl trans,
        ∀ (U : Obj) (S : Sieve Obj le U), T.covers U S ↔ S.mem U) ∧
      (∃ T : GrothendieckTopology Obj le refl trans,
        ∀ (U : Obj) (S : Sieve Obj le U), T.covers U S ↔ ∀ V, le V U → S.mem V) ∧
      (∀ (T : GrothendieckTopology Obj le refl trans) {U : Obj} (S R : Sieve Obj le U),
        T.covers U S → (∀ V, S.mem V → R.mem V) → T.covers U R) := by
  sorry

end OMA.S_mo_69726
