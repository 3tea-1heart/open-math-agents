import OMAStatements.S_mo_380168
import Mathlib
-- Credit: @pankajarm

namespace OMA.X97w4d
open OMA.S_mo_380168

abbrev M := Matrix (Fin 4) (Fin 4) (ZMod 2)
def g : Fin 4 → Int := ![0, 2, 3, 5]
abbrev F (p : Int) (v : M) : Prop := ∀ i j, g j - g i < p → v.row i j = 0
def e : M := .single 2 3 1

theorem fm {p q : Int} {x y : M} (hx : F p x) (hy : F q y) : F (p + q) (x * y) := fun i k _ =>
  Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by
    obtain h | h : g j - g i < p ∨ g k - g j < q := by omega
    exacts [mul_eq_zero_of_left (hx _ _ h) _, mul_eq_zero_of_right _ (hy _ _ h)]

abbrev W : FilteredDGA where
  Carrier := M
  zero := 0
  add := (· + ·)
  neg v := v
  mul := (· * ·)
  d v := e * v + v * e
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := ZModModule.add_self
  mul_assoc := mul_assoc
  mul_add := mul_add
  add_mul := add_mul
  d_add _ _ := by noncomm_ring
  d_d x := by
    have he : e * e = 0 := by unfold e; decide
    simp [mul_add, add_mul, mul_assoc, ← mul_assoc e e, he, CharTwo.add_self_eq_zero]
  HasDeg _ _ := True
  deg_zero _ := trivial
  deg_add _ _ _ _ _ := trivial
  deg_neg _ _ _ := trivial
  deg_mul _ _ _ _ _ _ := trivial
  deg_d _ _ _ := trivial
  d_mul _ _ _ _ := by simp [mul_add, add_mul, mul_assoc, add_assoc, CharTwo.add_cancel_left]
  Filt := F
  filt_mono _ _ _ _ hx i j _ := hx i j (by omega)
  filt_zero _ _ _ _ := rfl
  filt_add _ _ _ hx hy i j h := by simp_all [F, Matrix.row]
  filt_neg _ _ h := h
  filt_d p x h i j _ := by
    have he : F 0 e := by unfold F e; decide
    exact (congr_arg₂ (· + ·) (fm he h i j (by omega)) (fm h he i j (by omega))).trans (add_zero 0)
  filt_mul _ _ _ _ := fm

open FilteredDGA

instance (A : FilteredDGA) : NonUnitalRing A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI g : AddCommGroup A.Carrier :=
    { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with add_comm := A.add_comm }
  { g with
    mul := A.mul
    left_distrib := A.mul_add
    right_distrib := A.add_mul
    mul_assoc := A.mul_assoc
    zero_mul := fun x => (AddMonoidHom.mk' (A.mul · x) (A.add_mul · · x)).map_zero
    mul_zero := fun x => (AddMonoidHom.mk' _ (A.mul_add x)).map_zero }

theorem E (A : FilteredDGA) : A.add = (· + ·) ∧ A.mul = (· * ·) ∧ A.neg = Neg.neg ∧ A.zero = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem dn (A : FilteredDGA) (x : A.Carrier) : A.d (A.neg x) = A.neg (A.d x) :=
  map_neg (AddMonoidHom.mk' A.d A.d_add) x

theorem ds (A : FilteredDGA) (p : Int) (x : A.Carrier) : A.d (A.sgn p x) = A.sgn p (A.d x) := by
  unfold sgn; split_ifs; exacts [rfl, dn A x]

theorem fn (A : FilteredDGA) {p q r : Int} {x y : A.Carrier} (hx : A.Filt p x) (hy : A.Filt q y)
    (h : r ≤ p + q) : A.Filt r (A.mul x y) := A.filt_mono _ _ _ h (A.filt_mul _ _ _ _ hx hy)

theorem t2 : MayMasseyLeibnizTheorem := by
  intro A d1 d2 d3 p1 p2 p3 r s a1 a2 a3 u v h1 h2 h3 hu hv du dv
  have hdm : A.d (A.masseyRep d1 a1 a3 u v) =
      A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))) := by
    unfold masseyRep
    rw [A.d_add, ds, A.d_mul _ _ _ h1, A.d_mul _ _ _ hu, du, dv]
    unfold sgn
    split_ifs <;> first | omega | noncomm_ring [E]
  refine ⟨hdm, fun ⟨_, _⟩ _ ⟨_, _⟩ _ _ => ⟨?_, hdm ▸ ?_⟩⟩
  all_goals repeat' first
    | assumption | omega | apply fn A | apply A.filt_add | apply A.filt_neg | unfold sgn | split_ifs

theorem t1 : MasseyCocycleTheorem := by
  intro A d1 d2 d3 a1 a2 a3 u v h1 h2 h3 hu hv da1 da2 da3 du dv
  refine ⟨?_, ?_⟩
  · have H := A.deg_mul _ _ _ _ h1 hv
    have K := A.deg_mul _ _ _ _ hu h3
    ring_nf at H K ⊢
    repeat' first | assumption | apply A.deg_add | apply A.deg_neg | unfold sgn | split_ifs
  · rw [(t2 A d1 d2 d3 0 0 0 0 0 a1 a2 a3 u v h1 h2 h3 hu hv du dv).1, da1, da3]
    simp [sgn, E]

theorem t3 : DifferentialHitsMasseyTheorem := by
  intro A e1 e2 e3 p1 p2 p3 r1 r2 r3 s1 s2 x1 x2 x3 u v h1 h2 h3 hu hv du dv
  have hxi : A.d (A.masseyTransgression e1 e2 x1 x2 x3 u v) =
      A.masseyRep (e1 + 1) (A.d x1) (A.d x3) u v := by
    unfold masseyTransgression masseyRep sub
    rw [A.d_add, ds, ds, A.d_add, dn, A.d_mul _ _ _ h1, A.d_mul _ _ _ hu,
      A.d_mul _ _ _ (A.deg_mul _ _ _ _ h1 (A.deg_d _ _ h2)), A.d_mul _ _ _ h1, A.d_d, du, dv]
    unfold sgn
    split_ifs <;> first | omega | noncomm_ring [E]
  refine ⟨hxi, ?_, fun r s _ => ?_⟩
  all_goals
    intro ⟨ha, _⟩ ⟨_, hb⟩ ⟨_, _⟩ _ _
    have := A.filt_mul _ _ _ _ ha hb
    refine ⟨?_, hxi ▸ ?_⟩
    all_goals repeat' first
      | assumption | omega | apply fn A | apply A.filt_add | apply A.filt_neg | unfold sgn | split_ifs

theorem t4 : MasseyIndeterminacyTheorem := by
  intro A d1 a1 a3 u v α β
  unfold masseyRep sub sgn
  split_ifs <;> noncomm_ring [E]

theorem t5 : ConcreteNonDegenerateWitness := by
  refine ⟨W, .single 1 2 1, .single 1 2 1, .single 1 2 1, .single 0 1 1, 0, 0, ?_⟩
  repeat' apply And.intro
  all_goals decide

end OMA.X97w4d

theorem OMA.solution : type_of% @OMA.S_mo_380168.main :=
  ⟨OMA.X97w4d.t1, OMA.X97w4d.t2, OMA.X97w4d.t3, OMA.X97w4d.t4, OMA.X97w4d.t5⟩
