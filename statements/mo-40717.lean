import Mathlib

/-!
# A Question about a theorem in Toën's notes "Lectures on dg-categories"

Source: https://mathoverflow.net/questions/40717
Credit: @SirMacke

Proposition 11 (page 52) of Toën's notes: if `X = U ∪ V` with `U`, `V` Zariski open, the square of
dg-categories with corners `L(X)`, `L(U)`, `L(V)`, `L(U ∩ V)` and restriction dg-functors is homotopy
cartesian in the model category of dg-categories. The notes state it for perfect complexes. The
question asks for it for bounded quasi-coherent complexes, and that case is stated here.

Conventions.
* In the notes `L(O_X)` is `Int(C(O_X))`: the dg-category of fibrant and cofibrant objects of the
  category of unbounded complexes of `O_X`-modules, where equivalences are the quasi-isomorphisms
  and cofibrations are the monomorphisms. Every object is cofibrant, and the fibrant objects are the
  K-injective complexes with injective terms. `LbQcoh X` is the full sub-dg-category of `L(O_X)` of
  complexes with bounded and quasi-coherent cohomology sheaves.
* A square of dg-categories is homotopy cartesian when the dg-functor from its upper left corner to
  the homotopy fibre product is a quasi-equivalence. Every dg-category is fibrant, so the homotopy
  fibre product of `F : A → C` and `G : B → C` has the usual explicit model: objects are triples
  `(a, b, φ)` with `φ : F a → G b` closed of degree 0 and invertible in `H⁰(C)`.
* Restricting from `X` to `U ∩ V` through `U` or through `V` gives canonically isomorphic, not equal,
  modules in Mathlib, so the square commutes up to the canonical isomorphism `resResIso`.
* The linear structure over the base ring `k` plays no part in being a quasi-equivalence, so the
  complexes of morphisms are complexes of abelian groups.
* `main` also asserts `RestrictionPreserves`, the fact which makes the restriction dg-functors
  between the categories `L^b_qcoh` well defined.
* Composition is written in diagrammatic order, as in Mathlib.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_40717

universe u v w v' w'

/-- A dg-category (cohomological grading). `Hom x y n` is the degree `n` part of the complex of
morphisms and `comp h f g` is the bilinear composition "first `f`, then `g`". -/
structure DGCat where
  Obj : Type w
  Hom : Obj → Obj → ℤ → Type v
  [grp : ∀ x y n, AddCommGroup (Hom x y n)]
  d : ∀ {x y : Obj} (n m : ℤ), n + 1 = m → (Hom x y n →+ Hom x y m)
  id : ∀ x : Obj, Hom x x 0
  comp : ∀ {x y z : Obj} {p q n : ℤ}, p + q = n → (Hom x y p →+ Hom y z q →+ Hom x z n)
  id_comp : ∀ {x y : Obj} {n : ℤ} (h : 0 + n = n) (f : Hom x y n), comp h (id x) f = f
  comp_id : ∀ {x y : Obj} {n : ℤ} (h : n + 0 = n) (f : Hom x y n), comp h f (id y) = f
  assoc : ∀ {x y z t : Obj} {p q r pq qr n : ℤ} (h₁ : p + q = pq) (h₂ : q + r = qr)
    (h₃ : pq + r = n) (h₄ : p + qr = n) (f : Hom x y p) (g : Hom y z q) (k : Hom z t r),
    comp h₃ (comp h₁ f g) k = comp h₄ f (comp h₂ g k)
  d_d : ∀ {x y : Obj} (n m l : ℤ) (h : n + 1 = m) (h' : m + 1 = l) (f : Hom x y n),
    d m l h' (d n m h f) = 0
  d_id : ∀ x : Obj, d 0 1 (zero_add 1) (id x) = 0
  d_comp : ∀ {x y z : Obj} {p q n p' q' n' : ℤ} (h : p + q = n) (hn : n + 1 = n')
    (hp : p + 1 = p') (hq : q + 1 = q') (h₁ : p + q' = n') (h₂ : p' + q = n')
    (f : Hom x y p) (g : Hom y z q),
    d n n' hn (comp h f g) = comp h₁ f (d q q' hq g) + q.negOnePow • comp h₂ (d p p' hp f) g

instance (A : DGCat.{v, w}) (x y : A.Obj) (n : ℤ) : AddCommGroup (A.Hom x y n) := A.grp x y n

/-- A dg-functor. -/
structure DGFunctor (A : DGCat.{v, w}) (B : DGCat.{v', w'}) where
  obj : A.Obj → B.Obj
  map : ∀ {x y : A.Obj} (n : ℤ), A.Hom x y n →+ B.Hom (obj x) (obj y) n
  map_d : ∀ {x y : A.Obj} (n m : ℤ) (h : n + 1 = m) (f : A.Hom x y n),
    map m (A.d n m h f) = B.d n m h (map n f)
  map_id : ∀ x : A.Obj, map 0 (A.id x) = B.id (obj x)
  map_comp : ∀ {x y z : A.Obj} {p q n : ℤ} (h : p + q = n) (f : A.Hom x y p) (g : A.Hom y z q),
    map n (A.comp h f g) = B.comp h (map p f) (map q g)

/-- A degree 0 morphism which is closed and becomes invertible in the category `H⁰(A)`. -/
def DGCat.IsHoIso (A : DGCat.{v, w}) {x y : A.Obj} (f : A.Hom x y 0) : Prop :=
  A.d 0 1 (zero_add 1) f = 0 ∧ ∃ g : A.Hom y x 0, A.d 0 1 (zero_add 1) g = 0 ∧
    (∃ s : A.Hom x x (-1), A.d (-1) 0 (by omega) s = A.comp (add_zero 0) f g - A.id x) ∧
    (∃ t : A.Hom y y (-1), A.d (-1) 0 (by omega) t = A.comp (add_zero 0) g f - A.id y)

/-- A quasi-equivalence: the maps on complexes of morphisms are quasi-isomorphisms (injective and
surjective on the cohomology in each degree `n`), and the functor on `H⁰` is essentially
surjective. -/
def DGFunctor.IsQuasiEquiv {A : DGCat.{v, w}} {B : DGCat.{v', w'}} (F : DGFunctor A B) : Prop :=
  (∀ (x y : A.Obj) (n : ℤ),
    (∀ f : A.Hom x y n, A.d n (n + 1) rfl f = 0 →
      (∃ g : B.Hom (F.obj x) (F.obj y) (n - 1), B.d (n - 1) n (by omega) g = F.map n f) →
      ∃ g : A.Hom x y (n - 1), A.d (n - 1) n (by omega) g = f) ∧
    (∀ g : B.Hom (F.obj x) (F.obj y) n, B.d n (n + 1) rfl g = 0 →
      ∃ f : A.Hom x y n, A.d n (n + 1) rfl f = 0 ∧
        ∃ k : B.Hom (F.obj x) (F.obj y) (n - 1), B.d (n - 1) n (by omega) k = F.map n f - g)) ∧
  (∀ y : B.Obj, ∃ (x : A.Obj) (f : B.Hom (F.obj x) y 0), B.IsHoIso f)

section HoPullback

variable {A B C : DGCat.{v, w}}

/-- Objects of the homotopy fibre product of `F : A → C` and `G : B → C`: a homotopy invertible
closed morphism `F a → G b`. -/
structure HoPullbackObj (F : DGFunctor A C) (G : DGFunctor B C) where
  fst : A.Obj
  snd : B.Obj
  glue : C.Hom (F.obj fst) (G.obj snd) 0
  isHoIso : C.IsHoIso glue

/-- The homotopy fibre product of `F : A → C` and `G : B → C`. A morphism of degree `n` from
`(a, b, φ)` to `(a', b', φ')` is a triple `(u, v, h)` of degrees `n`, `n`, `n - 1`, with
`h : F a → G b'`, and `d (u, v, h) = (d u, d v, - d h + G v ∘ φ - φ' ∘ F u)`. -/
abbrev hoPullback (F : DGFunctor A C) (G : DGFunctor B C) : DGCat.{v, max v w} where
  Obj := HoPullbackObj F G
  Hom x y n := A.Hom x.fst y.fst n × B.Hom x.snd y.snd n ×
    C.Hom (F.obj x.fst) (G.obj y.snd) (n - 1)
  d {x y} n m h :=
    { toFun := fun f => (A.d n m h f.1, B.d n m h f.2.1,
        - C.d (n - 1) (m - 1) (by omega) f.2.2 +
          (C.comp (by omega) x.glue (G.map n f.2.1) - C.comp (by omega) (F.map n f.1) y.glue))
      map_zero' := by simp
      map_add' := fun f g => by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        simp only [Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]
        abel }
  id x := (A.id x.fst, B.id x.snd, 0)
  comp {x y z} p q n h := AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g =>
      (A.comp h f.1 g.1, B.comp h f.2.1 g.2.1,
        C.comp (by omega) (F.map p f.1) g.2.2 +
          q.negOnePow • C.comp (by omega) f.2.2 (G.map q g.2.1)))
      (fun g g' => by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
        abel))
      (fun f f' => by
        ext g
        · simp
        · simp
        · simp only [AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add, map_add,
            AddMonoidHom.add_apply, smul_add]
          abel)
  id_comp {x y n} h f := by
    refine Prod.ext (A.id_comp _ _) (Prod.ext (B.id_comp _ _) ?_)
    simp [F.map_id, C.id_comp]
  comp_id {x y n} h f := by
    refine Prod.ext (A.comp_id _ _) (Prod.ext (B.comp_id _ _) ?_)
    simp [G.map_id, C.comp_id]
  assoc {x y z t p q r pq qr n} h₁ h₂ h₃ h₄ f g k := by
    refine Prod.ext (A.assoc _ _ _ _ _ _ _) (Prod.ext (B.assoc _ _ _ _ _ _ _) ?_)
    have e₁ := C.assoc (n := n - 1) (by omega) (by omega : q + (r - 1) = qr - 1) (by omega)
      (by omega) (F.map p f.1) (F.map q g.1) k.2.2
    have e₂ := C.assoc (n := n - 1) (by omega : p + (q - 1) = pq - 1)
      (by omega : (q - 1) + r = qr - 1) (by omega) (by omega) (F.map p f.1) g.2.2 (G.map r k.2.1)
    have e₃ := C.assoc (n := n - 1) (by omega : (p - 1) + q = pq - 1) h₂ (by omega)
      (by omega) f.2.2 (G.map q g.2.1) (G.map r k.2.1)
    have hs : qr.negOnePow = r.negOnePow * q.negOnePow := by
      rw [← h₂, Int.negOnePow_add, mul_comm]
    simp only [AddMonoidHom.mk'_apply, F.map_comp, G.map_comp, map_add, AddMonoidHom.add_apply,
      Units.smul_def, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, e₁, e₂, e₃, hs, smul_add,
      mul_smul]
    abel
  d_d {x y} n m l h h' f := by
    refine Prod.ext (A.d_d _ _ _ _ _ _) (Prod.ext (B.d_d _ _ _ _ _ _) ?_)
    have e₁ := C.d_comp (n := m - 1) (n' := l - 1) (by omega) (by omega) (zero_add 1) h
      (by omega) (by omega) x.glue (G.map n f.2.1)
    have e₂ := C.d_comp (n := m - 1) (n' := l - 1) (by omega) (by omega) h (zero_add 1)
      (by omega) (by omega) (F.map n f.1) y.glue
    simp only [x.isHoIso.1, y.isHoIso.1, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero,
      zero_add, Int.negOnePow_zero, one_smul] at e₁ e₂
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_neg, map_sub, C.d_d, F.map_d,
      G.map_d, e₁, e₂, Prod.snd_zero]
    abel
  d_id x := by
    refine Prod.ext (A.d_id _) (Prod.ext (B.d_id _) ?_)
    simp [F.map_id, G.map_id, C.id_comp, C.comp_id]
  d_comp {x y z p q n p' q' n'} h hn hp hq h₁ h₂ f g := by
    refine Prod.ext (A.d_comp _ _ _ _ _ _ _ _) (Prod.ext (B.d_comp _ _ _ _ _ _ _ _) ?_)
    have a₁ := C.d_comp (n := n - 1) (n' := n' - 1) (by omega) (by omega) hp
      (by omega : (q - 1) + 1 = q' - 1) (by omega) (by omega) (F.map p f.1) g.2.2
    have a₂ := C.d_comp (n := n - 1) (n' := n' - 1) (by omega) (by omega)
      (by omega : (p - 1) + 1 = p' - 1) hq (by omega) (by omega) f.2.2 (G.map q g.2.1)
    have b₁ := C.assoc (n := n' - 1) (by omega : 0 + p = p' - 1) h (by omega) (by omega)
      x.glue (G.map p f.2.1) (G.map q g.2.1)
    have b₂ := C.assoc (n := n' - 1) h (by omega : q + 0 = q' - 1) (by omega) (by omega)
      (F.map p f.1) (F.map q g.1) z.glue
    have b₃ := C.assoc (n := n' - 1) (by omega : p + 0 = p' - 1) (by omega : 0 + q = q' - 1)
      (by omega) (by omega) (F.map p f.1) y.glue (G.map q g.2.1)
    have s₁ : (q - 1).negOnePow = - q.negOnePow := Int.negOnePow_sub q 1 |>.trans (by simp)
    have s₂ : q'.negOnePow = - q.negOnePow := by rw [← hq, Int.negOnePow_succ]
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F.map_comp,
      G.map_comp, F.map_d, G.map_d, map_add, map_neg, map_sub, AddMonoidHom.add_apply,
      AddMonoidHom.neg_apply, AddMonoidHom.sub_apply, Units.smul_def, map_zsmul,
      Prod.snd_add, Prod.smul_snd] at a₁ a₂ b₁ b₂ b₃ ⊢
    rw [a₁, a₂, b₁, b₂, b₃, s₁, s₂]
    rcases Int.units_eq_one_or q.negOnePow with hu | hu <;> rw [hu] <;>
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg, smul_add, smul_sub,
        smul_neg] <;> abel

/-- Composition of dg-functors. -/
abbrev DGFunctor.comp (F : DGFunctor A B) (G : DGFunctor B C) : DGFunctor A C where
  obj x := G.obj (F.obj x)
  map n := (G.map n).comp (F.map n)
  map_d n m h f := by simp [F.map_d, G.map_d]
  map_id x := by simp [F.map_id, G.map_id]
  map_comp h f g := by simp [F.map_comp, G.map_comp]

/-- A closed degree 0 natural isomorphism between dg-functors. -/
structure DGNatIso (F G : DGFunctor A B) where
  hom : ∀ x, B.Hom (F.obj x) (G.obj x) 0
  inv : ∀ x, B.Hom (G.obj x) (F.obj x) 0
  d_hom : ∀ x, B.d 0 1 (zero_add 1) (hom x) = 0
  d_inv : ∀ x, B.d 0 1 (zero_add 1) (inv x) = 0
  hom_inv : ∀ x, B.comp (add_zero 0) (hom x) (inv x) = B.id _
  inv_hom : ∀ x, B.comp (add_zero 0) (inv x) (hom x) = B.id _
  naturality : ∀ {x y : A.Obj} (n : ℤ) (h : 0 + n = n) (h' : n + 0 = n) (f : A.Hom x y n),
    B.comp h (hom x) (G.map n f) = B.comp h' (F.map n f) (hom y)

variable {D : DGCat.{v, w}}

/-- The dg-functor from `D` to the homotopy fibre product given by a square of dg-functors which
commutes up to the natural isomorphism `θ`. -/
def toHoPullback (P : DGFunctor D A) (Q : DGFunctor D B) (F : DGFunctor A C) (G : DGFunctor B C)
    (θ : DGNatIso (P.comp F) (Q.comp G)) : DGFunctor D (hoPullback F G) where
  obj x := ⟨P.obj x, Q.obj x, θ.hom x, θ.d_hom x, θ.inv x, θ.d_inv x,
    ⟨0, by rw [map_zero]; exact (sub_eq_zero.2 (θ.hom_inv x)).symm⟩,
    ⟨0, by rw [map_zero]; exact (sub_eq_zero.2 (θ.inv_hom x)).symm⟩⟩
  map n :=
    { toFun := fun f => (P.map n f, Q.map n f, 0)
      map_zero' := Prod.ext (map_zero _) (Prod.ext (map_zero _) rfl)
      map_add' := fun f g => Prod.ext (map_add (P.map n) f g)
        (Prod.ext (map_add (Q.map n) f g) (add_zero _).symm) }
  map_d {x y} n m h f := by
    refine Prod.ext (P.map_d _ _ _ _) (Prod.ext (Q.map_d _ _ _ _) ?_)
    have e : ∀ (k : ℤ) (_ : n = k) (h₁ : 0 + n = k) (h₂ : n + 0 = k),
        C.comp h₁ (θ.hom x) (G.map n (Q.map n f)) = C.comp h₂ (F.map n (P.map n f)) (θ.hom y) := by
      rintro _ rfl h₁ h₂
      exact θ.naturality n h₁ h₂ f
    have e' := e (m - 1) (by omega) (by omega) (by omega)
    change (0 : C.Hom (F.obj (P.obj x)) (G.obj (Q.obj y)) (m - 1)) =
      - C.d (n - 1) (m - 1) (by omega) (0 : C.Hom (F.obj (P.obj x)) (G.obj (Q.obj y)) (n - 1)) +
        (C.comp (x := F.obj (P.obj x)) (y := G.obj (Q.obj x)) (n := m - 1) (by omega)
            (θ.hom x) (G.map n (Q.map n f)) -
          C.comp (y := F.obj (P.obj y)) (z := G.obj (Q.obj y)) (n := m - 1) (by omega)
            (F.map n (P.map n f)) (θ.hom y))
    rw [map_zero, neg_zero, zero_add]
    exact (sub_eq_zero.2 e').symm
  map_id x := Prod.ext (P.map_id _) (Prod.ext (Q.map_id _) rfl)
  map_comp {x y z p q n} h f g := by
    refine Prod.ext (P.map_comp _ _ _) (Prod.ext (Q.map_comp _ _ _) ?_)
    change (0 : C.Hom (F.obj (P.obj x)) (G.obj (Q.obj z)) (n - 1)) =
      C.comp (n := n - 1) (by omega) (F.map p (P.map p f))
          (0 : C.Hom (F.obj (P.obj y)) (G.obj (Q.obj z)) (q - 1)) +
        q.negOnePow • C.comp (n := n - 1) (by omega)
          (0 : C.Hom (F.obj (P.obj x)) (G.obj (Q.obj y)) (p - 1)) (G.map q (Q.map q g))
    rw [map_zero, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero]

/-- A square of dg-categories, commuting up to the natural isomorphism `θ`, is homotopy
cartesian. -/
def IsHomotopyCartesian (P : DGFunctor D A) (Q : DGFunctor D B) (F : DGFunctor A C)
    (G : DGFunctor B C) (θ : DGNatIso (P.comp F) (Q.comp G)) : Prop :=
  (toHoPullback P Q F G θ).IsQuasiEquiv

end HoPullback

section Complexes

open CochainComplex HomComplex

/-- The dg-category of cochain complexes in `𝒜` that satisfy `S`, a full sub-dg-category of the
dg-category of all complexes; morphisms are Mathlib's `CochainComplex.HomComplex.Cochain`. -/
noncomputable abbrev complexDG (𝒜 : Type w) [Category.{v} 𝒜] [Preadditive 𝒜]
    (S : CochainComplex 𝒜 ℤ → Prop) : DGCat.{v, max v w} where
  Obj := { K : CochainComplex 𝒜 ℤ // S K }
  Hom K L n := Cochain K.1 L.1 n
  d n m _ := AddMonoidHom.mk' (δ n m) (fun f g => δ_add n m f g)
  id K := Cochain.ofHom (𝟙 K.1)
  comp h := AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g => f.comp g h)
    (fun g g' => Cochain.comp_add f g g' h)) (fun f f' => by
      ext1 g; exact Cochain.add_comp f f' g h)
  id_comp h f := Cochain.id_comp f
  comp_id h f := Cochain.comp_id f
  assoc h₁ h₂ h₃ h₄ f g k := Cochain.comp_assoc f g k h₁ h₂ (by omega)
  d_d n m l h h' f := δ_δ n m l f
  d_id K := δ_ofHom _
  d_comp h hn hp hq h₁ h₂ f g := δ_comp f g h _ _ _ hn hp hq

variable {𝒜 ℬ : Type w} [Category.{v} 𝒜] [Category.{v} ℬ] [Preadditive 𝒜] [Preadditive ℬ]

/-- The dg-functor induced by an additive functor `Φ` that sends complexes satisfying `S` to
complexes satisfying `T`. -/
noncomputable abbrev complexDGMap (Φ : 𝒜 ⥤ ℬ) [Φ.Additive] (S : CochainComplex 𝒜 ℤ → Prop)
    (T : CochainComplex ℬ ℤ → Prop)
    (h : ∀ K, S K → T ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    DGFunctor (complexDG 𝒜 S) (complexDG ℬ T) where
  obj K := ⟨(Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1, h K.1 K.2⟩
  map n :=
    { toFun := fun f => Cochain.map f Φ
      map_zero' := Cochain.map_zero _ _ _ Φ
      map_add' := fun f g => Cochain.map_add f g Φ }
  map_d n m h f := (δ_map (n := n) m f Φ).symm
  map_id K := (Cochain.map_ofHom _ _ (𝟙 K.1) Φ).trans
    (congrArg Cochain.ofHom (CategoryTheory.Functor.map_id _ K.1))
  map_comp h f g := Cochain.map_comp _ f g h Φ

/-- The dg natural isomorphism induced by a natural isomorphism `α : Φ₁ ⋙ Φ₂ ≅ Ψ₁ ⋙ Ψ₂` of
additive functors. -/
noncomputable def complexDGNatIso {𝒜 ℬ₁ ℬ₂ 𝒞 : Type w} [Category.{v} 𝒜] [Category.{v} ℬ₁]
    [Category.{v} ℬ₂] [Category.{v} 𝒞] [Preadditive 𝒜] [Preadditive ℬ₁] [Preadditive ℬ₂]
    [Preadditive 𝒞] {Φ₁ : 𝒜 ⥤ ℬ₁} {Φ₂ : ℬ₁ ⥤ 𝒞} {Ψ₁ : 𝒜 ⥤ ℬ₂} {Ψ₂ : ℬ₂ ⥤ 𝒞}
    [Φ₁.Additive] [Φ₂.Additive] [Ψ₁.Additive] [Ψ₂.Additive] (α : Φ₁ ⋙ Φ₂ ≅ Ψ₁ ⋙ Ψ₂)
    {S : CochainComplex 𝒜 ℤ → Prop} {T₁ : CochainComplex ℬ₁ ℤ → Prop}
    {T₂ : CochainComplex ℬ₂ ℤ → Prop} {R : CochainComplex 𝒞 ℤ → Prop} (h₁ h₂ h₃ h₄) :
    DGNatIso ((complexDGMap Φ₁ S T₁ h₁).comp (complexDGMap Φ₂ T₁ R h₂))
      ((complexDGMap Ψ₁ S T₂ h₃).comp (complexDGMap Ψ₂ T₂ R h₄)) where
  hom K := Cochain.ofHom ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app K.1)
  inv K := Cochain.ofHom ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app K.1)
  d_hom K := δ_ofHom _
  d_inv K := δ_ofHom _
  hom_inv K := (Cochain.ofHom_comp _ _).symm.trans (congrArg Cochain.ofHom (by
    ext p; exact α.hom_inv_id_app (K.1.X p)))
  inv_hom K := (Cochain.ofHom_comp _ _).symm.trans (congrArg Cochain.ofHom (by
    ext p; exact α.inv_hom_id_app (K.1.X p)))
  naturality {K L} n h h' f := by
    have key : ∀ (Φ Ψ : 𝒜 ⥤ 𝒞) [Φ.Additive] [Ψ.Additive] (β : Φ ⟶ Ψ) (f : Cochain K.1 L.1 n),
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K.1)).comp
          (f.map Ψ) h = (f.map Φ).comp
          (Cochain.ofHom ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app L.1)) h' := by
      intro Φ Ψ _ _ β f
      ext p q hpq
      rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
        Cochain.ofHom_v]
      exact (β.naturality (f.v p q hpq)).symm
    exact key (Φ₁ ⋙ Φ₂) (Ψ₁ ⋙ Ψ₂) α.hom f

end Complexes

/-- The complexes of `O_X`-modules in `L^b_qcoh(X)`: those that are fibrant in the injective model
structure (injective terms and K-injective) and whose cohomology sheaves are quasi-coherent and
vanish outside a bounded range of degrees. -/
def IsLbQcoh (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) : Prop :=
  (∀ n, Injective (K.X n)) ∧ K.IsKInjective ∧
    (∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.homology n)) ∧
    ∃ a b : ℤ, ∀ n, n < a ∨ b < n → IsZero (K.homology n)

/-- The dg-category `L^b_qcoh(X)`, a full sub-dg-category of the dg-category of complexes of
`O_X`-modules. -/
noncomputable abbrev LbQcoh (X : Scheme.{u}) : DGCat := complexDG X.Modules (IsLbQcoh X)

instance {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).Additive where
  map_add := rfl

/-- Restriction to open subschemes sends `L^b_qcoh` to `L^b_qcoh`: this is what makes the four
restriction dg-functors of the square well defined. -/
def RestrictionPreserves : Prop :=
  ∀ (X Y : Scheme.{u}) (j : Y ⟶ X) [IsOpenImmersion j] (K : CochainComplex X.Modules ℤ),
    IsLbQcoh X K → IsLbQcoh Y
      (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)

/-- Restriction along an open immersion, as a dg-functor `L^b_qcoh(X) → L^b_qcoh(Y)`. -/
noncomputable def resDG (h : RestrictionPreserves.{u}) {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] : DGFunctor (LbQcoh X) (LbQcoh Y) :=
  complexDGMap (Scheme.Modules.restrictFunctor j) (IsLbQcoh X) (IsLbQcoh Y) (h X Y j)

/-- The canonical isomorphism `(M|_U)|_{U ∩ V} ≅ (M|_V)|_{U ∩ V}`. -/
noncomputable def resResIso (X : Scheme.{u}) (U V : X.Opens) :
    Scheme.Modules.restrictFunctor U.ι ⋙
        Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≅
      Scheme.Modules.restrictFunctor V.ι ⋙
        Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) :=
  (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
    Scheme.Modules.restrictFunctorCongr (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]) ≪≫
    Scheme.Modules.restrictFunctorComp _ _

/-- Proposition 11 of Toën's notes for bounded quasi-coherent complexes: for `X = U ∪ V` the square
formed by `L^b_qcoh` of `X`, `U`, `V` and `U ∩ V` is homotopy cartesian. -/
theorem main : ∃ h : RestrictionPreserves.{u}, ∀ (X : Scheme.{u}) (U V : X.Opens), U ⊔ V = ⊤ →
    IsHomotopyCartesian (resDG h U.ι) (resDG h V.ι)
      (resDG h (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (resDG h (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))
      (complexDGNatIso (resResIso X U V) (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)) := by
  sorry

end OMA.S_mo_40717
