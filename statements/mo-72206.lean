import Mathlib.Init

/-!
# Open problems in Hartshorne's Algebraic Geometry

Source: https://mathoverflow.net/questions/72206

Partial formalization of the basic sheaf/presheaf axiom layer underlying
Hartshorne's Chapter II: a presheaf of types on a poset `P`, showing that the
composition of restriction maps along `U ≤ V ≤ W` matches direct restriction
and that identity restriction acts trivially on sections.
-/

namespace OMA.S_mo_72206

structure Poset (P : Type) where
  le : P → P → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c

structure Presheaf {P : Type} (p : Poset P) where
  obj : P → Type
  res : ∀ {U V : P}, p.le U V → obj V → obj U
  res_id : ∀ (U : P) (s : obj U), res (p.le_refl U) s = s
  res_comp : ∀ {U V W : P} (hUV : p.le U V) (hVW : p.le V W) (s : obj W),
    res hUV (res hVW s) = res (p.le_trans U V W hUV hVW) s

theorem main :
    ∀ (P : Type) (p : Poset P) (F : Presheaf p) (U V W T : P)
      (hUV : p.le U V) (hVW : p.le V W) (hWT : p.le W T) (s : F.obj T),
      F.res hUV (F.res hVW (F.res hWT s)) =
      F.res (p.le_trans U V T hUV (p.le_trans V W T hVW hWT)) s := by
  sorry

end OMA.S_mo_72206
