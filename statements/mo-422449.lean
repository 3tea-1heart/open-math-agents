import Mathlib

/-!
# Phantom maps in chromatic homotopy theory

Source: https://mathoverflow.net/questions/422449
Credit: @SirMacke

The source asks: let `T(n)` be the telescope of a `v_n`-self map of a type `n` spectrum. Are there
non-trivial phantom maps in `T(n)`-local spectra, in `K(n)`-local spectra? (For rational spectra,
the case `n = 0`, it is well known that there are none.)

`main` states the affirmative answer to both questions, for every prime `p` and every height
`n ≥ 1`.

Conventions.
* Phantom. The source does not say which test objects are meant. Here a map `f : X ⟶ Y` of the local
  category is phantom if `A ⟶ X ⟶ Y` is null for every compact object `A` of the local category,
  the usual notion in a compactly generated triangulated category. For rational spectra this is
  the classical notion. The variant which tests on (localizations of) all finite spectra is a
  different, more restrictive condition on `f` and is not what is stated here.
* Spectra are sequential spectra of pointed spaces, with structure maps `X_n ⟶ Ω X_(n+1)`. The
  stable homotopy category is the localization at the maps inducing bijections on all stable
  homotopy groups. Finite spectra are its compact objects.
* Mathlib has no Morava K-theory. `K(n)` is characterized by its multiplicative cohomology theory:
  coefficient ring `𝔽_p[v, v⁻¹]` with `|v| = 2(p^n - 1)`, and a complex orientation with `p`-series
  `[p](x) = v x^(p^n)`; `K(0) = Hℚ`.
* A spectrum is `E`-local if it receives only null maps from the `E`-acyclic spectra.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_422449

/-! ### Pointed spaces, loops and reduced suspension -/

/-- A pointed topological space. -/
structure PSp : Type 1 where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

instance (X : PSp) : TopologicalSpace X.carrier := X.top

/-- A pointed continuous map. -/
structure PMap (X Y : PSp) : Type where
  map : C(X.carrier, Y.carrier)
  map_pt : map X.pt = Y.pt

instance : Category PSp where
  Hom := PMap
  id X := ⟨ContinuousMap.id _, rfl⟩
  comp f g := ⟨g.map.comp f.map, by simp [f.map_pt, g.map_pt]⟩

/-- The loop space `ΩX`, with the compact-open topology, pointed by the constant loop. -/
def loop : PSp ⥤ PSp where
  obj X := ⟨{γ : C(unitInterval, X.carrier) // γ 0 = X.pt ∧ γ 1 = X.pt},
    ⟨ContinuousMap.const _ X.pt, rfl, rfl⟩⟩
  map {X Y} f := ⟨⟨fun γ => ⟨(PMap.map f).comp γ.1,
      by simp [γ.2.1, f.map_pt], by simp [γ.2.2, f.map_pt]⟩,
      Continuous.subtype_mk
        ((ContinuousMap.continuous_postcomp (PMap.map f)).comp continuous_subtype_val) _⟩,
      Subtype.ext (ContinuousMap.ext fun _ => f.map_pt)⟩
  map_id X := rfl
  map_comp f g := rfl

/-- The points of `X × [0,1]` which are collapsed in the reduced suspension. -/
def SuspBase (X : PSp) (z : X.carrier × unitInterval) : Prop :=
  z.1 = X.pt ∨ z.2 = 0 ∨ z.2 = 1

/-- Collapse `SuspBase X` to a point. -/
def suspSetoid (X : PSp) : Setoid (X.carrier × unitInterval) where
  r a b := a = b ∨ (SuspBase X a ∧ SuspBase X b)
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩, by
    rintro a b c (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1, h'.2⟩⟩

/-- The reduced suspension `ΣX = X × [0,1] / (X × {0,1} ∪ {pt} × [0,1])`. -/
def susp (X : PSp) : PSp := ⟨Quotient (suspSetoid X), Quotient.mk (suspSetoid X) (X.pt, 0)⟩

/-- The unit `X ⟶ ΩΣX`, `x ↦ (t ↦ [x,t])`. -/
def suspUnit (X : PSp) : X ⟶ loop.obj (susp X) :=
  ⟨⟨fun x => ⟨⟨fun s => Quotient.mk (suspSetoid X) (x, s),
      continuous_quotient_mk'.comp (Continuous.prodMk_right x)⟩,
      Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩),
      Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)⟩,
    Continuous.subtype_mk (ContinuousMap.curry
      ⟨fun z : X.carrier × unitInterval => Quotient.mk (suspSetoid X) z,
        continuous_quotient_mk'⟩).continuous _⟩,
    Subtype.ext (ContinuousMap.ext fun _ =>
      Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))⟩

/-- The reduced suspension of a pointed map. -/
def suspMap {X Y : PSp} (f : X ⟶ Y) : susp X ⟶ susp Y :=
  ⟨⟨Quotient.map' (s₁ := suspSetoid X) (s₂ := suspSetoid Y)
      (fun z => (PMap.map f z.1, z.2)) (by
        have key : ∀ z, SuspBase X z → SuspBase Y (PMap.map f z.1, z.2) := by
          rintro z (h | h)
          · exact Or.inl (by simp [h, f.map_pt])
          · exact Or.inr h
        rintro a b (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr ⟨key _ h.1, key _ h.2⟩),
      Continuous.quotient_map' (by fun_prop) _⟩,
    Quotient.sound (Or.inr ⟨Or.inl f.map_pt, Or.inl rfl⟩)⟩

/-- The reduced suspension functor. -/
def suspF : PSp ⥤ PSp where
  obj := susp
  map := suspMap
  map_id X := by
    have ext : ∀ {A B : PSp} (a b : PMap A B), (∀ x, a.map x = b.map x) → a = b := by
      rintro A B ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := ContinuousMap.ext h
      rfl
    refine ext _ _ fun x => ?_
    induction x using Quotient.inductionOn
    rfl
  map_comp f g := by
    have ext : ∀ {A B : PSp} (a b : PMap A B), (∀ x, a.map x = b.map x) → a = b := by
      rintro A B ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := ContinuousMap.ext h
      rfl
    refine ext _ _ fun x => ?_
    induction x using Quotient.inductionOn
    rfl

/-! ### Sequential spectra and the stable homotopy category -/

/-- A sequential (pre)spectrum: pointed spaces `X n` with pointed maps `X n ⟶ Ω X (n+1)`. -/
structure Spec : Type 1 where
  X : ℕ → PSp
  str : ∀ n, X n ⟶ loop.obj (X (n + 1))

/-- A map of spectra: levelwise maps strictly compatible with the structure maps. -/
structure SpecHom (A B : Spec) : Type where
  app : ∀ n, A.X n ⟶ B.X n
  comm : ∀ n, app n ≫ B.str n = A.str n ≫ loop.map (app (n + 1))

instance : Category Spec where
  Hom := SpecHom
  id A := ⟨fun n => 𝟙 _, fun n => by simp⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n, fun n => by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc, loop.map_comp]⟩

/-- `loopN m X = Ω^m X`. -/
def loopN : ℕ → (PSp ⥤ PSp)
  | 0 => 𝟭 _
  | m + 1 => loop ⋙ loopN m

/-- `Ω^m X_n → Ω^(m+1) X_(n+1)`, the stabilization map. -/
def stab (A : Spec) (m n : ℕ) (x : ((loopN m).obj (A.X n)).carrier) :
    ((loopN (m + 1)).obj (A.X (n + 1))).carrier :=
  PMap.map ((loopN m).map (A.str n)) x

/-- Two points of `Ω^m X_n` with the same class in the stable homotopy group
`π_(m-n) X = colim_k π_0 Ω^(m+k) X_(n+k)`. -/
inductive StEq (A : Spec) : ∀ m n : ℕ, ((loopN m).obj (A.X n)).carrier →
    ((loopN m).obj (A.X n)).carrier → Prop
  | joined {m n x y} : Joined x y → StEq A m n x y
  | step {m n x y} : StEq A (m + 1) (n + 1) (stab A m n x) (stab A m n y) → StEq A m n x y

/-- The class of `y ∈ Ω^m Y_n` in stable homotopy is in the image of `f`. -/
inductive InIm {A B : Spec} (f : A ⟶ B) : ∀ m n : ℕ, ((loopN m).obj (B.X n)).carrier → Prop
  | here {m n y} (x : ((loopN m).obj (A.X n)).carrier) :
      StEq B m n (PMap.map ((loopN m).map (SpecHom.app f n)) x) y → InIm f m n y
  | step {m n y} : InIm f (m + 1) (n + 1) (stab B m n y) → InIm f m n y

/-- Stable equivalences: the maps inducing bijections on all stable homotopy groups. -/
def stableEq : MorphismProperty Spec := fun A B f =>
  (∀ m n x y, StEq B m n (PMap.map ((loopN m).map (SpecHom.app f n)) x)
      (PMap.map ((loopN m).map (SpecHom.app f n)) y) → StEq A m n x y) ∧
    ∀ m n y, InIm f m n y

/-- The stable homotopy category. -/
abbrev SHC := stableEq.Localization

/-- The localization functor from spectra to the stable homotopy category. -/
abbrev Q : Spec ⥤ SHC := stableEq.Q

/-- The shift `(ΣX)_n = X_(n+1)`, a model of the suspension. -/
def sh : Spec ⥤ Spec where
  obj A := ⟨fun n => A.X (n + 1), fun n => A.str (n + 1)⟩
  map f := ⟨fun n => SpecHom.app f (n + 1), fun n => SpecHom.comm f (n + 1)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The suspension functor on the stable homotopy category, induced by the shift of spectra. -/
noncomputable def shS : SHC ⥤ SHC :=
  Localization.Construction.lift (sh ⋙ Q) (by
    intro A B f hf
    have shift : ∀ {C : Spec} {m n x y}, StEq (sh.obj C) m n x y → StEq C m (n + 1) x y := by
      intro C m n x y h
      induction h with
      | joined h => exact .joined h
      | step _ ih => exact .step ih
    have unshift : ∀ {C : Spec} {m n x y}, StEq C m n x y → ∀ k (e : n = k + 1),
        StEq (sh.obj C) m k (show ((loopN m).obj (C.X (k + 1))).carrier from e ▸ x)
          (show ((loopN m).obj (C.X (k + 1))).carrier from e ▸ y) := by
      intro C m n x y h
      induction h with
      | joined h => rintro k rfl; exact .joined h
      | step _ ih => rintro k rfl; exact .step (ih _ rfl)
    have unshiftIm : ∀ {m n y}, InIm f m n y → ∀ k (e : n = k + 1),
        InIm (sh.map f) m k (show ((loopN m).obj (B.X (k + 1))).carrier from e ▸ y) := by
      intro m n y h
      induction h with
      | here x h => rintro k rfl; exact .here x (unshift h _ rfl)
      | step _ ih => rintro k rfl; exact .step (ih _ rfl)
    exact Localization.inverts Q stableEq _
      ⟨fun m n x y e => unshift (hf.1 m (n + 1) x y (shift e)) _ rfl,
        fun m n y => unshiftIm (hf.2 m (n + 1) y) _ rfl⟩)

/-- Levelwise loops, a model of the desuspension `Σ⁻¹`. -/
def om (A : Spec) : Spec := ⟨fun n => loop.obj (A.X n), fun n => loop.map (A.str n)⟩

/-- `Σ^n K` for a natural number `n`. -/
def shN : ℕ → Spec → Spec
  | 0, K => K
  | n + 1, K => sh.obj (shN n K)

/-- `Σ^(-n) K` for a natural number `n`. -/
def omN : ℕ → Spec → Spec
  | 0, K => K
  | n + 1, K => om (omN n K)

/-- `Σ^a K` for an integer `a`. -/
def shZ (K : Spec) : ℤ → Spec
  | Int.ofNat a => shN a K
  | Int.negSucc a => omN (a + 1) K

/-- The canonical equivalence `A ⟶ Σ Σ⁻¹ A`, given by the structure maps of `A`. -/
def toShOm (A : Spec) : A ⟶ sh.obj (om A) := ⟨fun n => A.str n, fun _ => rfl⟩

/-- The canonical equivalence `Σ^(a+1) K ⟶ Σ (Σ^a K)`. -/
def nu (K : Spec) : ∀ a : ℤ, shZ K (a + 1) ⟶ sh.obj (shZ K a)
  | Int.ofNat a => 𝟙 (sh.obj (shN a K))
  | Int.negSucc 0 => toShOm K
  | Int.negSucc (a + 1) => toShOm (omN (a + 1) K)

/-! ### Suspension spectra and cohomology of spaces -/

/-- The `n`-fold reduced suspension. -/
def suspN : ℕ → (PSp ⥤ PSp)
  | 0 => 𝟭 _
  | n + 1 => suspF ⋙ suspN n

/-- The structure maps `Σ^n X ⟶ Ω Σ^(n+1) X`. -/
def suspNStr : ∀ (n : ℕ) (X : PSp), (suspN n).obj X ⟶ loop.obj ((suspN (n + 1)).obj X)
  | 0, X => suspUnit X
  | n + 1, X => suspNStr n (susp X)

/-- The suspension spectrum functor `Σ^∞`. By construction `sh (Σ^∞ Z) = Σ^∞ (ΣZ)`. -/
def sInf : PSp ⥤ Spec where
  obj X := ⟨fun n => (suspN n).obj X, fun n => suspNStr n X⟩
  map {X Y} f := ⟨fun n => (suspN n).map f, fun n => by
    induction n generalizing X Y with
    | zero => rfl
    | succ n ih => exact ih (suspMap f)⟩
  map_id X := by
    have ext : ∀ {A B : Spec} (a b : SpecHom A B), (∀ n, a.app n = b.app n) → a = b := by
      rintro A B ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := funext h
      rfl
    exact ext _ _ fun n => (suspN n).map_id X
  map_comp f g := by
    have ext : ∀ {A B : Spec} (a b : SpecHom A B), (∀ n, a.app n = b.app n) → a = b := by
      rintro A B ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := funext h
      rfl
    exact ext _ _ fun n => (suspN n).map_comp f g

/-- `X₊`: the space `X` with a disjoint base point. -/
def plus (X : TopCat.{0}) : PSp := ⟨X ⊕ PUnit, Sum.inr PUnit.unit⟩

/-- `f₊ : X₊ ⟶ Y₊`. -/
def plusMap {X Y : TopCat.{0}} (f : C(X, Y)) : plus X ⟶ plus Y :=
  ⟨⟨Sum.map f id, f.continuous.sumMap continuous_id⟩, rfl⟩

/-- Unreduced cohomology `K^a(X) = [Σ^∞ X₊, Σ^a K]`. -/
def Coh (K : Spec) (a : ℤ) (X : TopCat.{0}) : Type 1 :=
  Q.obj (sInf.obj (plus X)) ⟶ Q.obj (shZ K a)

/-- Pullback of cohomology classes. -/
noncomputable def pull {K : Spec} {a : ℤ} {X Y : TopCat.{0}} (f : C(X, Y)) (x : Coh K a Y) :
    Coh K a X :=
  Q.map (sInf.map (plusMap f)) ≫ x

/-- The parametrization `[0,1] → S¹`, `t ↦ exp(2πit)`. -/
noncomputable def ex (t : unitInterval) : Circle := Circle.exp (2 * Real.pi * t)

/-- The collapse map `X × S¹ → Σ(X₊)`, `(x, exp(2πit)) ↦ [x, t]`: choose any `t` with
`exp(2πit) = z`; the only ambiguity is `t = 0, 1`, which gives the base point. -/
noncomputable def collapseFun (X : TopCat.{0}) (z : X × Circle) : (susp (plus X)).carrier :=
  Quotient.mk (suspSetoid (plus X)) (Sum.inl z.1, Classical.epsilon fun t => ex t = z.2)

/-- `collapseFun`, extended to `(X × S¹)₊`. -/
noncomputable def collapse (X : TopCat.{0}) : plus (TopCat.of (X × Circle)) ⟶ susp (plus X) :=
  ⟨⟨Sum.elim (collapseFun X) fun _ => (susp (plus X)).pt,
    by
    have ex_cont : Continuous ex := by unfold ex; fun_prop
    have ex_surj : Function.Surjective ex := by
      intro z
      obtain ⟨r, hr⟩ := Circle.exp_surjective z
      have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
      refine ⟨⟨Int.fract (r / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      rw [← hr]
      refine Circle.exp_eq_exp.2 ⟨-⌊r / (2 * Real.pi)⌋, ?_⟩
      simp only [Int.fract]
      push_cast
      field_simp
      ring
    have ex_inj : ∀ {s t : unitInterval}, ex s = ex t →
        s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
      intro s t h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
      have e : (s : ℝ) = t + m := by
        have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (t + m) := by linarith
        exact mul_left_cancel₀ h2.ne' this
      have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
      have hm1 : m ≤ 1 := by
        have : (m : ℝ) ≤ 1 := by linarith
        exact_mod_cast this
      have hm2 : -1 ≤ m := by
        have : (-1 : ℝ) ≤ m := by linarith
        exact_mod_cast this
      obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      · push_cast at e
        exact Or.inr ⟨Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith)),
          Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))⟩
      · exact Or.inl (Subtype.ext (by simpa using e))
      · push_cast at e
        exact Or.inr ⟨Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith)),
          Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith))⟩
    have key : Continuous (collapseFun X) := by
      have hp : IsProperMap (Prod.map (id : X → X) ex) :=
        isProperMap_id.prodMap ex_cont.isProperMap
      have hq : Topology.IsQuotientMap (Prod.map (id : X → X) ex) :=
        hp.isClosedMap.isQuotientMap hp.continuous (Function.surjective_id.prodMap ex_surj)
      rw [hq.continuous_iff]
      have : collapseFun X ∘ Prod.map (id : X → X) ex = fun z : X × unitInterval =>
          Quotient.mk (suspSetoid (plus X)) ((Sum.inl z.1 : X ⊕ PUnit), z.2) := by
        funext z
        refine Quotient.sound ?_
        rcases ex_inj (Classical.epsilon_spec (p := fun t => ex t = ex z.2) ⟨z.2, rfl⟩) with h | h
        · exact Or.inl (Prod.ext rfl h)
        · exact Or.inr ⟨Or.inr h.1, Or.inr h.2⟩
      rw [this]
      exact continuous_quotient_mk'.comp
        ((continuous_inl.comp continuous_fst).prodMk continuous_snd)
    exact key.sumElim continuous_const⟩, rfl⟩

/-- `x' ∈ K^(a+1)(X × S¹)` is the suspension of `x ∈ K^a(X)`. -/
def IsSusp {K : Spec} {a : ℤ} {X : TopCat.{0}} (x : Coh K a X)
    (x' : Coh K (a + 1) (TopCat.of (X × Circle))) : Prop :=
  x' ≫ Q.map (nu K a) = Q.map (sInf.map (collapse X)) ≫ shS.map x

/-- A multiplicative structure on the cohomology theory `K^*` on spaces: a natural structure of
associative unital graded ring on `K^*(X)`, compatible with suspension. Commutativity is not part
of it, since `K(n)` is not commutative at `p = 2`. The addition is the usual one, because it is
natural and compatible with suspension (Eckmann-Hilton). -/
class MultStr (K : Spec) where
  grp : ∀ (a : ℤ) (X : TopCat.{0}), AddCommGroup (Coh K a X)
  mul : ∀ {a b : ℤ} {X : TopCat.{0}}, Coh K a X → Coh K b X → Coh K (a + b) X
  one : ∀ X : TopCat.{0}, Coh K 0 X
  add_mul : ∀ {a b : ℤ} {X : TopCat.{0}} (x y : Coh K a X) (z : Coh K b X),
    mul (x + y) z = mul x z + mul y z
  mul_add : ∀ {a b : ℤ} {X : TopCat.{0}} (x : Coh K a X) (y z : Coh K b X),
    mul x (y + z) = mul x y + mul x z
  mul_assoc : ∀ {a b c : ℤ} {X : TopCat.{0}} (x : Coh K a X) (y : Coh K b X) (z : Coh K c X),
    (⟨_, mul (mul x y) z⟩ : Σ i, Coh K i X) = ⟨_, mul x (mul y z)⟩
  one_mul : ∀ {a : ℤ} {X : TopCat.{0}} (x : Coh K a X),
    (⟨_, mul (one X) x⟩ : Σ i, Coh K i X) = ⟨_, x⟩
  mul_one : ∀ {a : ℤ} {X : TopCat.{0}} (x : Coh K a X),
    (⟨_, mul x (one X)⟩ : Σ i, Coh K i X) = ⟨_, x⟩
  pull_add : ∀ {a : ℤ} {X Y : TopCat.{0}} (f : C(X, Y)) (x y : Coh K a Y),
    pull f (x + y) = pull f x + pull f y
  pull_mul : ∀ {a b : ℤ} {X Y : TopCat.{0}} (f : C(X, Y)) (x : Coh K a Y) (y : Coh K b Y),
    pull f (mul x y) = mul (pull f x) (pull f y)
  pull_one : ∀ {X Y : TopCat.{0}} (f : C(X, Y)), pull f (one Y) = one X
  susp_add : ∀ {a : ℤ} {X : TopCat.{0}} (x y : Coh K a X)
    (x' y' : Coh K (a + 1) (TopCat.of (X × Circle))),
    IsSusp x x' → IsSusp y y' → IsSusp (x + y) (x' + y')
  susp_mul : ∀ {a b : ℤ} {X : TopCat.{0}} (x : Coh K a X) (y : Coh K b X)
    (y' : Coh K (b + 1) (TopCat.of (X × Circle))), IsSusp y y' →
      IsSusp (mul x y) ((add_assoc a b 1).symm ▸
        mul (pull (⟨Prod.fst, continuous_fst⟩ : C(X × Circle, X)) x) y')

instance (K : Spec) [S : MultStr K] (a : ℤ) (X : TopCat.{0}) :
    AddCommGroup (Coh K a X) := S.grp a X

/-- Powers of a cohomology class. -/
def MultStr.pow {K : Spec} (S : MultStr K) {a : ℤ} {X : TopCat.{0}} (x : Coh K a X) :
    ℕ → Σ i, Coh K i X
  | 0 => ⟨0, S.one X⟩
  | k + 1 => ⟨_, S.mul (S.pow x k).2 x⟩

/-- The one-point space. -/
abbrev point : TopCat.{0} := TopCat.of PUnit

/-- `K` is an Eilenberg-MacLane spectrum `HR`: a multiplicative theory with coefficient ring `R`
concentrated in degree `0`. -/
def IsEM (R : Type) [Ring R] (K : Spec) : Prop :=
  ∃ (S : MultStr K) (e : R ≃+ Coh K 0 point),
    e 1 = S.one point ∧ (∀ r s, (e (r * s) : Coh K 0 point) = S.mul (e r) (e s)) ∧
      ∀ a : ℤ, a ≠ 0 → Subsingleton (Coh K a point)

/-! ### Infinite complex projective space and Morava K-theory -/

/-- Non-zero complex polynomials, with the topology of uniform convergence on the closed unit disc:
the non-zero vectors of an infinite dimensional normed space. -/
def NZ : Type := {f : Polynomial ℂ // f ≠ 0}

/-- A polynomial as a continuous function on the closed unit disc. -/
noncomputable def NZ.toFun (f : NZ) : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
  f.1.toContinuousMapOn (Metric.closedBall (0 : ℂ) 1)

noncomputable instance : TopologicalSpace NZ := TopologicalSpace.induced NZ.toFun inferInstance

/-- Two non-zero polynomials span the same line. -/
def cpSetoid : Setoid NZ where
  r f g := ∃ c : ℂ, c ≠ 0 ∧ g.1 = Polynomial.C c * f.1
  iseqv := ⟨fun f => ⟨1, one_ne_zero, by simp⟩, by
    rintro f g ⟨c, hc, h⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [h, ← _root_.mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1,
      _root_.one_mul], by
    rintro f g k ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    exact ⟨d * c, mul_ne_zero hd hc, by rw [h', h, Polynomial.C_mul, _root_.mul_assoc]⟩⟩

/-- `CP^∞`, the projective space of the space of complex polynomials. -/
noncomputable def CPinf : TopCat.{0} := TopCat.of (Quotient cpSetoid)

/-- `CP^1 ⊆ CP^∞`: the lines spanned by polynomials of degree at most one. -/
noncomputable def CPone : TopCat.{0} :=
  TopCat.of {q : Quotient cpSetoid // ∃ f : NZ, f.1.natDegree ≤ 1 ∧ Quotient.mk cpSetoid f = q}

/-- The inclusion `CP^1 ⊆ CP^∞`. -/
noncomputable def inclOne : C(CPone, CPinf) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The base point (the line of constant polynomials) of `CP^∞`. -/
noncomputable def basePt : C(point, CPinf) :=
  ⟨fun _ => Quotient.mk cpSetoid ⟨1, one_ne_zero⟩, continuous_const⟩

/-- The `k`-th power map of the H-space `CP^∞` (multiplication of polynomials). It classifies the
`k`-th tensor power of the tautological line bundle. -/
noncomputable def powMap (k : ℕ) : C(CPinf, CPinf) :=
  ⟨Quotient.map' (s₁ := cpSetoid) (s₂ := cpSetoid)
      (fun f : NZ => (⟨f.1 ^ k, pow_ne_zero k f.2⟩ : NZ)) (by
        rintro f g ⟨c, hc, h⟩
        exact ⟨c ^ k, pow_ne_zero k hc, by
          show g.1 ^ k = _
          rw [h, mul_pow, Polynomial.C_pow]⟩),
    Continuous.quotient_map' (by
      refine continuous_induced_rng.2 ?_
      have : (NZ.toFun ∘ fun f : NZ => (⟨f.1 ^ k, pow_ne_zero k f.2⟩ : NZ)) =
          fun f => NZ.toFun f ^ k := by
        funext f
        ext z
        exact Polynomial.eval_pow k
      rw [this]
      exact continuous_induced_dom.pow k) _⟩

/-- `K` is the Morava K-theory spectrum `K(n)` at the prime `p`. For `n = 0` it is `Hℚ`. For
`n ≥ 1` it is a multiplicative cohomology theory with coefficient ring `𝔽_p[v, v⁻¹]`,
`|v| = 2(p^n - 1)` (cohomological degree `-2(p^n - 1)`), and a complex orientation `x` whose
`p`-series is `[p](x) = v x^(p^n)`. -/
def IsMoravaK (p : ℕ) : ℕ → Spec → Prop
  | 0, K => IsEM ℚ K
  | n + 1, K => ∃ S : MultStr K,
      Nat.card (Coh K 0 point) = p ∧
      (∀ a : ℤ, ¬ (2 * ((p : ℤ) ^ (n + 1) - 1) ∣ a) → Subsingleton (Coh K a point)) ∧
      ∃ (v : Coh K (-(2 * ((p : ℤ) ^ (n + 1) - 1))) point)
        (w : Coh K (2 * ((p : ℤ) ^ (n + 1) - 1)) point),
        (⟨_, S.mul v w⟩ : Σ i, Coh K i point) = ⟨0, S.one point⟩ ∧
        (⟨_, S.mul w v⟩ : Σ i, Coh K i point) = ⟨0, S.one point⟩ ∧
        ∃ x : Coh K 2 CPinf,
          pull basePt x = 0 ∧ pull inclOne x ≠ 0 ∧
          (⟨2, pull (powMap p) x⟩ : Σ i, Coh K i CPinf) =
            ⟨_, S.mul (pull (ContinuousMap.const CPinf PUnit.unit : C(CPinf, point)) v)
              (S.pow x (p ^ (n + 1))).2⟩

/-! ### Null maps, compact objects, phantom maps -/

/-- A map is null if it factors through a zero object. -/
def IsNull {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (_ : IsZero Z) (a : X ⟶ Z) (b : Z ⟶ Y), a ≫ b = f

/-- An object `A` of an additive category is compact if every map from `A` to a coproduct factors
through a finite subcoproduct. -/
def IsCpt {C : Type 1} [Category.{1} C] (A : C) : Prop :=
  ∀ (I : Type) (X : I → C) (c : Cofan X) (_ : IsColimit c) (f : A ⟶ c.pt),
    ∃ (s : Finset I) (c' : Cofan fun i : s => X i) (hc' : IsColimit c') (g : A ⟶ c'.pt),
      g ≫ Cofan.IsColimit.desc hc' (fun i : s => c.inj i) = f

/-- A map is phantom if its composite with every map from a compact object is null. -/
def IsPhantom {C : Type 1} [Category.{1} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ (A : C), IsCpt A → ∀ g : A ⟶ X, IsNull (g ≫ f)

/-! ### Local categories -/

/-- `Y` is local for a class of acyclic objects if every map from an acyclic object to `Y` is
null. -/
def LocalFor (acyclic : SHC → Prop) : ObjectProperty SHC := fun Y =>
  ∀ A, acyclic A → ∀ f : A ⟶ Y, IsNull f

/-- `K^*(A) = 0`. For a Morava K-theory this is equivalent to `K_*(A) = 0`, as
`K^*(A) = Hom_{K_*}(K_* A, K_*)`. -/
def Acyclic (K : Spec) (A : SHC) : Prop :=
  ∀ (a : ℤ) (f : A ⟶ Q.obj (shZ K a)), IsNull f

/-- `Σ^d` on the stable homotopy category. -/
noncomputable def shD : ℕ → (SHC ⥤ SHC)
  | 0 => 𝟭 _
  | d + 1 => shD d ⋙ shS

/-- `Σ^(md) F`. -/
noncomputable def iterObj (d : ℕ) (F : SHC) : ℕ → SHC
  | 0 => F
  | m + 1 => (shD d).obj (iterObj d F m)

/-- The iterate `v^m : Σ^(md) F ⟶ F` of a self map `v : Σ^d F ⟶ F`. -/
noncomputable def iterMap {d : ℕ} {F : SHC} (v : (shD d).obj F ⟶ F) : ∀ m, iterObj d F m ⟶ F
  | 0 => 𝟙 F
  | m + 1 => (shD d).map (iterMap v m) ≫ v

/-- `F` is a finite `p`-local spectrum of type `n` (`n ≥ 1`) and `v : Σ^d F ⟶ F`, `d ≥ 1`, is a
`v_n`-self map. Finite spectra are the compact objects of the stable homotopy category. A finite
spectrum of type `n ≥ 1` is torsion, so it is `p`-local iff its mod `q` cohomology vanishes for
all primes `q ≠ p`. -/
structure IsVnSelfMap (p n d : ℕ) (F : SHC) (v : (shD d).obj F ⟶ F) : Prop where
  finite : IsCpt F
  plocal : ∀ q : ℕ, q.Prime → q ≠ p → ∀ H, IsEM (ZMod q) H → Acyclic H F
  type_lt : ∀ m < n, ∀ K, IsMoravaK p m K → Acyclic K F
  type_eq : ∀ K, IsMoravaK p n K → ¬ Acyclic K F
  pos : 1 ≤ d
  iso : ∀ K, IsMoravaK p n K → ∀ a : ℤ,
    Function.Bijective fun f : F ⟶ Q.obj (shZ K a) => v ≫ f
  nilp : ∀ m, m ≠ n → ∀ K, IsMoravaK p m K →
    ∃ N, ∀ (a : ℤ) (f : F ⟶ Q.obj (shZ K a)), IsNull (iterMap v N ≫ f)

/-- `A` is acyclic for the telescope of `v`: every map from `F` to a shift of `A` is killed by a
power of `v`. That is `T_*(A) = 0` for the telescope `T = v⁻¹ DF` of the dual self map of the
Spanier-Whitehead dual `DF`, again a finite spectrum of type `n` with a `v_n`-self map; the class of
`T(n)`-acyclic spectra does not depend on the choice of the type `n` spectrum or self map. -/
def TelAcyclic {d : ℕ} {F : SHC} (v : (shD d).obj F ⟶ F) (A : SHC) : Prop :=
  ∀ B : Spec, Nonempty (A ≅ Q.obj B) → ∀ (a : ℤ) (f : F ⟶ Q.obj (shZ B a)),
    ∃ m, IsNull (iterMap v m ≫ f)

/-- The full subcategory `P` of the stable homotopy category has a non-zero phantom map. -/
def HasPhantom (P : ObjectProperty SHC) : Prop :=
  ∃ (X Y : P.FullSubcategory) (f : X ⟶ Y), IsPhantom f ∧ ¬ IsNull f

theorem main : ∀ (p n : ℕ), p.Prime → 1 ≤ n →
    (∀ (d : ℕ) (F : SHC) (v : (shD d).obj F ⟶ F), IsVnSelfMap p n d F v →
      HasPhantom (LocalFor (TelAcyclic v))) ∧
    (∀ K : Spec, IsMoravaK p n K → HasPhantom (LocalFor (Acyclic K))) := by
  sorry

end OMA.S_mo_422449
