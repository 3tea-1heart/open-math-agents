import Mathlib

/-!
# What is the status of the cobordism hypothesis?

Source: https://mathoverflow.net/questions/442101
Credit: @SirMacke

The source states the hypothesis itself (Baez-Dolan 1995; J. Lurie, *On the classification of topological field
theories*, arXiv:0905.0465, Theorem 1.2.16): for a symmetric monoidal (weak) `n`-category `C`, evaluation at the point
`Z ↦ Z(*)` is a bijection between isomorphism classes of framed extended `C`-valued field theories of dimension `n`
(symmetric monoidal functors from the framed bordism `n`-category to `C`) and isomorphism classes of fully dualizable
objects of `C`. `main` below is that sentence. The source also asks whether the proof claimed by D. Grady and D. Pavlov
(arXiv:2111.01095) is complete; that is a question about a text, not a proposition, and is not formalized. A proof of `main`
would settle whether the hypothesis holds.

Mathlib has none of the notions, so all are defined here, with no abstract field or placeholder predicate.

* Homotopical multisimplicial model. `Idx n = (Fin_* × (Δᵒᵖ)ⁿ) × Δᵒᵖ`; a functor `Idx n ⥤ Type` is a functor from
  `Fin_* × (Δᵒᵖ)ⁿ` to simplicial sets. A symmetric monoidal weak `n`-category is (`IsSymMonNCat`) an injectively fibrant
  such functor which is a special Γ-object, satisfies the Segal conditions, is globular (essentially constant), is complete
  (Barwick's complete `n`-fold Segal spaces; Lurie, Section 2.1) and whose spaces of `n`-morphisms with fixed
  boundary are homotopically discrete (so it is an `(n,n)`-category and not only an `(∞,n)`-category). Every
  symmetric monoidal `(∞,n)`-category has an injectively fibrant model, so fibrancy loses nothing; it makes derived
  mapping spaces strict, so isomorphism classes of functors `B → C` are simplicial homotopy classes of maps.
* Framed bordisms (`Bord n`): the functor `PBord_n^fr` of D. Calaque and C. Scheimbauer, *A note on the (∞,n)-category
  of cobordisms*, arXiv:1509.08906 (section on `Bord_n`, with the framings and the Γ-object structure defined there), in
  the variant where `M` is closed and proper over the box but need not be bounded in the `ℝ^∞` direction; they show that it
  is levelwise equivalent. The completion of `PBord_n^fr` is not needed, since the targets are already complete.
* Full dualizability: Lurie, Section 2.3. Objects have duals and `k`-morphisms, `1 ≤ k < n`, have left and right
  adjoints, hereditarily; an object is regarded as a 1-morphism of the delooping `BC`, whose adjoints are the duals.
-/

namespace OMA.S_mo_442101

open CategoryTheory Opposite Simplicial

universe u w

/-! ### The index category -/

/-- Finite pointed sets `⟨p⟩ = {*, 1, …, p}` (the category `Γᵒᵖ`). -/
structure FinPt where
  /-- the number of points other than the base point -/
  card : ℕ

/-- Pointed maps `⟨p⟩ → ⟨q⟩`, written as partial maps (`none` is the base point). -/
instance : Category.{0} FinPt where
  Hom p q := Fin p.card → Option (Fin q.card)
  id _ := fun i => some i
  comp f g := fun i => (f i).bind g
  id_comp _ := by funext i; rfl
  comp_id f := by funext i; cases f i <;> rfl
  assoc f g h := by funext i; change ((f i).bind g).bind h = (f i).bind fun j => (g j).bind h; rw [Option.bind_assoc]

/-- `Fin_* × (Δⁿ)ᵒᵖ`. -/
abbrev Lev (n : ℕ) := FinPt × (Fin n → SimplexCategory)ᵒᵖ

/-- `(Fin_* × (Δⁿ)ᵒᵖ) × Δᵒᵖ`; the last factor is the space direction. -/
abbrev Idx (n : ℕ) := Lev n × SimplexCategoryᵒᵖ

/-- The index `(⟨p⟩, [m₁], …, [mₙ])`. -/
def lev {n : ℕ} (p : ℕ) (m : Fin n → ℕ) : Lev n := (⟨p⟩, op fun i => ⦋m i⦌)

/-! ### Homotopies -/

/-- Simplicial homotopy (one step) between two maps `F ⟶ C` of diagrams of simplicial sets; `π` is the space direction.
A homotopy is a natural map `F × Δ[1] ⟶ C`, written out. -/
def Htpic {D : Type w} [Category.{0} D] (π : D ⥤ SimplexCategoryᵒᵖ) {F C : D ⥤ Type u} (f g : F ⟶ C) : Prop :=
  ∃ H : ∀ j : D, F.obj j → ((π.obj j).unop ⟶ ⦋1⦌) → C.obj j,
    (∀ (j j' : D) (a : j ⟶ j') (x : F.obj j) (t : (π.obj j).unop ⟶ ⦋1⦌),
      H j' (F.map a x) ((π.map a).unop ≫ t) = C.map a (H j x t)) ∧
    ∀ (j : D) (x : F.obj j),
      H j x (SimplexCategory.const _ ⦋1⦌ 0) = f.app j x ∧ H j x (SimplexCategory.const _ ⦋1⦌ 1) = g.app j x

/-- Weak homotopy equivalences of simplicial sets: `f : X ⟶ Y` induces a bijection on homotopy classes of maps into every
Kan complex. (Homotopy of maps into a Kan complex is an equivalence relation.) -/
def IsWeakEquiv {X Y : SimplexCategoryᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ K : SSet.{u}, SSet.KanComplex K →
    (∀ h : X ⟶ K, ∃ g : Y ⟶ K, Htpic (𝟭 _) (f ≫ g) h) ∧
    (∀ g g' : Y ⟶ K, Htpic (𝟭 _) (f ≫ g) (f ≫ g') → Htpic (𝟭 _) g g')

/-! ### Symmetric monoidal weak `n`-categories -/

/-- Injective fibrancy: extension along every monomorphism that is a weak equivalence at each `(⟨p⟩, [m₁], …, [mₙ])`. -/
def IsInjFibrant {n : ℕ} (C : Idx n ⥤ Type u) : Prop :=
  ∀ (X Y : Idx n ⥤ Type u) (i : X ⟶ Y), (∀ j, Function.Injective (i.app j)) →
    (∀ j : Lev n, IsWeakEquiv (Functor.whiskerLeft (CategoryTheory.Prod.sectR j SimplexCategoryᵒᵖ) i)) →
    ∀ f : X ⟶ C, ∃ g : Y ⟶ C, i ≫ g = f

/-- The ambient functor for all the cells below: at `((⟨q⟩, [m₁], …, [mₙ]), [l])` it consists of a pointed map
`⟨p⟩ → ⟨q⟩` and of functions `[mᵢ] → ℕ`. The representable functor of `(⟨p⟩, [k₁], …, [kₙ])` is the subfunctor `cell p k`
of monotone functions with values in `{0, …, kᵢ}`. -/
def Amb (n p : ℕ) : Idx n ⥤ Type where
  obj j := (Fin p → Option (Fin j.1.1.card)) × (∀ i : Fin n, Fin ((j.1.2.unop i).len + 1) → ℕ)
  map a := ↾fun x => (fun i => (x.1 i).bind a.1.1, fun i t => x.2 i ((a.1.2.unop i).toOrderHom t))
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ rfl
    funext i
    change (x.1 i).bind some = x.1 i
    simp
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ rfl
    funext i
    change (x.1 i).bind (fun y => (a.1.1 y).bind b.1.1) = ((x.1 i).bind a.1.1).bind b.1.1
    rw [Option.bind_assoc]

/-- The representable cell of `(⟨p⟩, [k₁], …, [kₙ])`. -/
def cell {n : ℕ} (p : ℕ) (k : Fin n → ℕ) : Subfunctor (Amb n p) where
  obj j := {x | ∀ i, Monotone (x.2 i) ∧ ∀ t, x.2 i t ≤ k i}
  map a x hx i := ⟨fun _ _ h => (hx i).1 ((a.1.2.unop i).toOrderHom.monotone h), fun _ => (hx i).2 _⟩

/-- As `cell p k`, with the `i`-th factor replaced by the nerve of the contractible groupoid with objects `0`, `1`
(all functions with values in `{0, 1}`). -/
def isoCell {n : ℕ} (p : ℕ) (k : Fin n → ℕ) (i : Fin n) : Subfunctor (Amb n p) where
  obj j := {x | (∀ i', i' ≠ i → Monotone (x.2 i') ∧ ∀ t, x.2 i' t ≤ k i') ∧ ∀ t, x.2 i t ≤ 1}
  map a x hx := ⟨fun i' hi => ⟨fun _ _ h => (hx.1 i' hi).1 ((a.1.2.unop i').toOrderHom.monotone h),
    fun _ => (hx.1 i' hi).2 _⟩, fun _ => hx.2 _⟩

/-- Cells whose pointed map `⟨p⟩ → ⟨q⟩` is nontrivial on at most one element: the union of the `p` inert
inclusions of the cells of `⟨1⟩`. -/
def wedge (n p : ℕ) : Subfunctor (Amb n p) where
  obj j := {x | ∀ i i', x.1 i ≠ none → x.1 i' ≠ none → i = i'}
  map a x hx i i' h h' := hx i i' (fun e => h (by change (x.1 i).bind _ = none; rw [e]; rfl))
    (fun e => h' (by change (x.1 i').bind _ = none; rw [e]; rfl))

/-- The spine in direction `i`: cells whose `i`-th component lies in some edge `{c, c + 1}`. -/
def spine (n p : ℕ) (i : Fin n) : Subfunctor (Amb n p) where
  obj j := {x | ∃ c : ℕ, ∀ t, x.2 i t = c ∨ x.2 i t = c + 1}
  map a x hx := hx.imp fun _ h _ => h _

/-- Cells whose components in the directions satisfying `S` are constant at the vertex `0`. -/
def vertex (n p : ℕ) (S : Fin n → Prop) : Subfunctor (Amb n p) where
  obj j := {x | ∀ i, S i → ∀ t, x.2 i t = 0}
  map a x hx i hi _ := hx i hi _

/-- The boundary of the cell `([1], …, [1])`: some component misses a vertex. -/
def bdry (n p : ℕ) : Subfunctor (Amb n p) where
  obj j := {x | ∃ i : Fin n, ∃ c : ℕ, c ≤ 1 ∧ ∀ t, x.2 i t ≠ c}
  map a x hx := by
    obtain ⟨i, c, hc, h⟩ := hx
    exact ⟨i, c, hc, fun _ => h _⟩

/-- The product of `F` with the space-direction simplicial set of all functions `[l] → ℕ`. -/
def Cyl {n : ℕ} (F : Idx n ⥤ Type) : Idx n ⥤ Type where
  obj j := F.obj j × (Fin (j.2.unop.len + 1) → ℕ)
  map a := ↾fun x => (F.map a x.1, fun t => x.2 (a.2.unop.toOrderHom t))
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ rfl
    change F.map (𝟙 j) x.1 = x.1
    simp
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ rfl
    change F.map (a ≫ b) x.1 = F.map b (F.map a x.1)
    rw [Functor.map_comp]; rfl

/-- `B × Δ[m]`. -/
def prism {n : ℕ} {F : Idx n ⥤ Type} (B : Subfunctor F) (m : ℕ) : Subfunctor (Cyl F) where
  obj j := {x | x.1 ∈ B.obj j ∧ Monotone x.2 ∧ ∀ t, x.2 t ≤ m}
  map a x hx := ⟨B.map a hx.1, fun _ _ h => hx.2.1 (a.2.unop.toOrderHom.monotone h), fun _ => hx.2.2 _⟩

/-- `(A ∩ B) × Δ[m] ∪ B × ∂Δ[m]`. -/
def pprod {n : ℕ} {F : Idx n ⥤ Type} (A B : Subfunctor F) (m : ℕ) : Subfunctor (Cyl F) where
  obj j := {x | x ∈ (prism B m).obj j ∧ (x.1 ∈ A.obj j ∨ ∃ c : ℕ, c ≤ m ∧ ∀ t, x.2 t ≠ c)}
  map a x hx := ⟨(prism B m).map a hx.1,
    hx.2.imp (fun h => A.map a h) fun ⟨c, hc, h⟩ => ⟨c, hc, fun _ => h _⟩⟩

/-- Every map `(A ∩ B) × Δ[m] ∪ B × ∂Δ[m] ⟶ C` extends to `B × Δ[m]`. For fixed `A`, `B` and all `m` this says that the
restriction `Map(B, C) → Map(A ∩ B, C)` of mapping spaces is a trivial Kan fibration; for all `m ≥ 2`, and `C`
injectively fibrant, that its homotopy fibres are homotopically discrete (or empty). -/
def Extends {n : ℕ} {F : Idx n ⥤ Type} (A B : Subfunctor F) (m : ℕ) (C : Idx n ⥤ Type u) : Prop :=
  ∀ φ : (pprod A B m).toFunctor ⋙ uliftFunctor.{u, 0} ⟶ C,
    ∃ ψ : (prism B m).toFunctor ⋙ uliftFunctor.{u, 0} ⟶ C,
      ∀ (j : Idx n) (x : (Cyl F).obj j) (hx : x ∈ (pprod A B m).obj j),
        ψ.app j (ULift.up ⟨x, hx.1⟩) = φ.app j (ULift.up ⟨x, hx⟩)

/-- Symmetric monoidal weak `n`-categories. -/
structure IsSymMonNCat {n : ℕ} (C : Idx n ⥤ Type u) : Prop where
  /-- mapping spaces into `C` are derived -/
  fibrant : IsInjFibrant C
  /-- `C(⟨0⟩, -)` is contractible -/
  unit : ∀ (k : Fin n → ℕ) (m : ℕ), Extends ⊥ (cell 0 k) m C
  /-- `C(⟨p⟩, -) ≃ C(⟨1⟩, -)ᵖ` -/
  special : ∀ (p : ℕ) (k : Fin n → ℕ) (m : ℕ), Extends (wedge n p) (cell p k) m C
  /-- the Segal condition in each direction -/
  segal : ∀ (p : ℕ) (k : Fin n → ℕ) (i : Fin n) (m : ℕ), Extends (spine n p i) (cell p k) m C
  /-- if `kᵢ = 0` then `C(⟨p⟩, k₁, …, kₙ) ≃ C(⟨p⟩, k₁, …, kᵢ, 0, …, 0)` -/
  globular : ∀ (p : ℕ) (k : Fin n → ℕ) (i : Fin n), k i = 0 → ∀ m : ℕ,
    Extends (vertex n p (fun i' => i < i')) (cell p k) m C
  /-- Rezk completeness of `C(⟨p⟩, k₁, …, kᵢ₋₁, •, 0, …, 0)` -/
  complete : ∀ (p : ℕ) (k : Fin n → ℕ) (i : Fin n), (∀ i', i < i' → k i' = 0) → ∀ m : ℕ,
    Extends (vertex n p (fun i' => i' = i)) (isoCell p k i) m C
  /-- spaces of `n`-morphisms with fixed boundary are discrete: there are no nontrivial higher morphisms -/
  truncated : ∀ m : ℕ, 2 ≤ m → Extends (bdry n 1) (cell 1 fun _ => 1) m C

/-- Objects of the underlying `n`-category: the points of `C(⟨1⟩, [0], …, [0])`. -/
abbrev Ob {n : ℕ} (C : Idx n ⥤ Type u) : Type u := C.obj (lev 1 fun _ => 0, op ⦋0⦌)

/-- Two objects are isomorphic: by completeness, they are joined by an edge of the space of objects. -/
def ObIso {n : ℕ} (C : Idx n ⥤ Type u) (x y : Ob C) : Prop :=
  ∃ e : C.obj (lev 1 fun _ => 0, op ⦋1⦌),
    C.map ((𝟙 _, (SimplexCategory.δ (1 : Fin 2)).op) : (lev 1 fun _ => 0, op ⦋1⦌) ⟶ (lev 1 fun _ => 0, op ⦋0⦌)) e = x ∧
    C.map ((𝟙 _, (SimplexCategory.δ (0 : Fin 2)).op) : (lev 1 fun _ => 0, op ⦋1⦌) ⟶ (lev 1 fun _ => 0, op ⦋0⦌)) e = y

/-! ### Fully dualizable objects -/

open Classical in
/-- The simplicial circle `Δᵒᵖ → Fin_*`, `[m] ↦ ⟨m⟩`: for `θ : [m'] → [m]` the gap `{j, j+1}` of `[m]` goes to the
gap `{j', j'+1}` of `[m']` with `θ j' ≤ j < j + 1 ≤ θ (j' + 1)`, if there is one, and to the base point otherwise. -/
noncomputable def circle {m' m : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) : (⟨m⟩ : FinPt) ⟶ ⟨m'⟩ := fun (j : Fin m) =>
  if h : ∃ j' : Fin m', θ.toOrderHom j'.castSucc ≤ j.castSucc ∧ j.succ ≤ θ.toOrderHom j'.succ then some h.choose else none

/-- The index of the delooping `BC`, an `(n+1)`-fold simplicial space: `BC(m₀, m₁, …, mₙ) = C(⟨m₀⟩, m₁, …, mₙ)`. -/
def deloop {n : ℕ} (m : Fin (n + 1) → ℕ) : Idx n := (lev (m 0) fun i => m i.succ, op ⦋0⦌)

/-- The multidegree `(1, …, 1, p, q, 0, …, 0)` with `p` in direction `k` (directions are numbered from `0`).
Points of `BC` in multidegree `shape k 1 0` are the `k`-morphisms of `C` (objects for `k = 0`),
those in multidegree `shape k 1 1` the `(k+1)`-morphisms. -/
def shape {n : ℕ} (k p q : ℕ) (i : Fin (n + 1)) : ℕ :=
  if (i : ℕ) < k then 1 else if (i : ℕ) = k then p else if (i : ℕ) = k + 1 then q else 0

/-- The points of `BC` in multidegree `shape k p q`. -/
abbrev Pts {n : ℕ} (C : Idx n ⥤ Type u) (k p q : ℕ) : Type u := C.obj (deloop (n := n) (shape k p q))

/-- The bisimplicial operators in the directions `k`, `k + 1`. -/
noncomputable def act {n : ℕ} (C : Idx n ⥤ Type u) {k p q p' q' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) (φ : ⦋q'⦌ ⟶ ⦋q⦌) :
    Pts C k p q → Pts C k p' q' :=
  let op' : ∀ i : Fin (n + 1), (⦋shape k p' q' i⦌ ⟶ ⦋shape k p q i⦌) := fun i => by
    unfold shape
    split_ifs
    exacts [𝟙 _, θ, φ, 𝟙 _]
  C.map (((circle (op' 0), Quiver.Hom.op fun i : Fin n => op' i.succ), 𝟙 _) :
    deloop (n := n) (shape k p q) ⟶ deloop (shape k p' q'))

section
variable {n : ℕ} (C : Idx n ⥤ Type u) {k p q : ℕ}

/-- faces in direction `k` -/
noncomputable def dh (i : Fin (p + 2)) : Pts C k (p + 1) q → Pts C k p q := act C (SimplexCategory.δ i) (𝟙 _)
/-- faces in direction `k + 1` -/
noncomputable def dv (i : Fin (q + 2)) : Pts C k p (q + 1) → Pts C k p q := act C (𝟙 _) (SimplexCategory.δ i)
/-- degeneracies in direction `k` -/
noncomputable def sh (i : Fin (p + 1)) : Pts C k p q → Pts C k (p + 1) q := act C (SimplexCategory.σ i) (𝟙 _)
/-- degeneracies in direction `k + 1` -/
noncomputable def sv (i : Fin (q + 1)) : Pts C k p q → Pts C k p (q + 1) := act C (𝟙 _) (SimplexCategory.σ i)

/-- `w` is a 2-cell `r ⇒ s` between 1-cells with common source and target: its two sides are identities. -/
def IsTwoCell (w : Pts C k 1 1) (r s : Pts C k 1 0) : Prop :=
  dv C 1 w = r ∧ dv C 0 w = s ∧ dh C 1 w = sv C 0 (dh C 1 r) ∧ dh C 0 w = sv C 0 (dh C 0 r)

/-- The vertical composite of `a : r ⇒ s` and `b : s ⇒ r` is the identity of `r`
(in the homotopy category of 2-cells with fixed boundary). -/
def CompIsId (a b : Pts C k 1 1) (r : Pts C k 1 0) : Prop :=
  ∃ γ : Pts C k 1 2, dv C 2 γ = a ∧ dv C 0 γ = b ∧ dv C 1 γ = sv C 0 r ∧
    dh C 1 γ = sv C 0 (sv C 0 (dh C 1 r)) ∧ dh C 0 γ = sv C 0 (sv C 0 (dh C 0 r))

/-- `f : x → y` is left adjoint to `g : y → x` with unit `η : id_x ⇒ g ∘ f` and counit `ε : f ∘ g ⇒ id_y`, in the
directions `k`, `k + 1` of `BC`. `σ`, `τ` exhibit the composites `g ∘ f` and `f ∘ g`; `ω`, `ω'` exhibit `f ∘ g ∘ f` and
`g ∘ f ∘ g`; `α`, `β` (and `α'`, `β'`) are the whiskered 2-cells of the two triangle identities. -/
def IsAdj (f g : Pts C k 1 0) (η ε : Pts C k 1 1) : Prop :=
  dh C 1 g = dh C 0 f ∧ dh C 0 g = dh C 1 f ∧
  ∃ σ τ : Pts C k 2 0,
    (dh C 2 σ = f ∧ dh C 0 σ = g) ∧ (dh C 2 τ = g ∧ dh C 0 τ = f) ∧
    IsTwoCell C η (sh C 0 (dh C 1 f)) (dh C 1 σ) ∧
    IsTwoCell C ε (dh C 1 τ) (sh C 0 (dh C 0 f)) ∧
    (∃ (ω : Pts C k 3 0) (α β : Pts C k 2 1),
      dh C 3 ω = σ ∧ dh C 0 ω = τ ∧
      (dh C 2 α = η ∧ dh C 0 α = sv C 0 f ∧ dv C 1 α = sh C 0 f ∧ dv C 0 α = dh C 1 ω) ∧
      (dh C 2 β = sv C 0 f ∧ dh C 0 β = ε ∧ dv C 1 β = dh C 2 ω ∧ dv C 0 β = sh C 1 f) ∧
      CompIsId C (dh C 1 α) (dh C 1 β) f) ∧
    (∃ (ω' : Pts C k 3 0) (α' β' : Pts C k 2 1),
      dh C 3 ω' = τ ∧ dh C 0 ω' = σ ∧
      (dh C 2 α' = sv C 0 g ∧ dh C 0 α' = η ∧ dv C 1 α' = sh C 1 g ∧ dv C 0 α' = dh C 2 ω') ∧
      (dh C 2 β' = ε ∧ dh C 0 β' = sv C 0 g ∧ dv C 1 β' = dh C 1 ω' ∧ dv C 0 β' = sh C 0 g) ∧
      CompIsId C (dh C 1 α') (dh C 1 β') g)

/-- `X` is fully dualizable: it belongs to a class `P` of cells in which every object has a left and a right dual and
every `k`-morphism with `1 ≤ k < n` has a left and a right adjoint, with units and counits again in `P`. (The largest such
class is the class of cells of `C^fd`.) -/
def FullyDualizable (X : Ob C) : Prop :=
  ∃ P : Set (Σ j : Idx n, C.obj j), ⟨_, X⟩ ∈ P ∧
    ∀ k < n, ∀ f : Pts C k 1 0, ⟨_, f⟩ ∈ P →
      (∃ (g : Pts C k 1 0) (η ε : Pts C k 1 1), ⟨_, g⟩ ∈ P ∧ ⟨_, η⟩ ∈ P ∧ ⟨_, ε⟩ ∈ P ∧ IsAdj C f g η ε) ∧
      (∃ (g : Pts C k 1 0) (η ε : Pts C k 1 1), ⟨_, g⟩ ∈ P ∧ ⟨_, η⟩ ∈ P ∧ ⟨_, ε⟩ ∈ P ∧ IsAdj C g f η ε)

end

/-! ### The framed bordism category -/

/-- The extended simplex `{s ∈ ℝ^{l+1} | ∑ s = 1}`. -/
abbrev Splx (l : SimplexCategory) := {s : Fin (l.len + 1) → ℝ // ∑ i, s i = 1}

/-- The affine map of extended simplices induced by `θ : [l'] → [l]`: `(θ s)_j = ∑_{θ i = j} s_i`. -/
noncomputable def push {l' l : SimplexCategory} (θ : l' ⟶ l) (s : Splx l') : Splx l :=
  ⟨fun j => ∑ i with θ.toOrderHom i = j, s.1 i, by
    exact (Finset.sum_fiberwise Finset.univ (fun i => θ.toOrderHom i) s.1).trans s.2⟩

/-- The ambient space `ℝ^∞ × ℝⁿ`. -/
abbrev Pt (n : ℕ) := (ℕ → ℝ) × (Fin n → ℝ)

/-- Raw data of an `l`-simplex of `PBord_n^fr⟨p⟩` in multidegree `k`: for `1 ≤ i ≤ n` a family over the simplex of
intervals `I^i_0 ≤ … ≤ I^i_{kᵢ}`, `I^i_j = [a i j, b i j]`, and subsets `M q` (`q = 1, …, p`) of
`ℝ^∞ × B(I) × simplex`, where `B(I) = ∏ᵢ (a i 0, b i kᵢ)`. A point `(x, s, F)` of `M q` carries its frame
`F = (F₁, …, Fₙ)`, so `M q` is the graph of the framing. -/
structure Raw (n p : ℕ) (k : Fin n → SimplexCategory) (l : SimplexCategory) where
  /-- left endpoints -/
  a : ∀ i, Fin ((k i).len + 1) → Splx l → ℝ
  /-- right endpoints -/
  b : ∀ i, Fin ((k i).len + 1) → Splx l → ℝ
  /-- the framed submanifolds -/
  M : Fin p → Set (Pt n × Splx l × (Fin n → Pt n))
  mono_a : ∀ i s, Monotone fun j => a i j s
  mono_b : ∀ i s, Monotone fun j => b i j s
  lt : ∀ i j s, a i j s < b i j s
  box : ∀ q x, x ∈ M q → ∀ i, a i 0 x.2.1 < x.1.2 i ∧ x.1.2 i < b i (Fin.last _) x.2.1

/-- The structure maps: `Fin_*` acts by disjoint unions and by forgetting components, `Δⁿ` by omitting or repeating
intervals and restricting to the new box, `Δ` by pullback of families. -/
noncomputable def RawBord (n : ℕ) : Idx n ⥤ Type where
  obj j := Raw n j.1.1.card j.1.2.unop j.2.unop
  map {j j'} g := ↾fun R =>
    { a := fun i t s => R.a i ((g.1.2.unop i).toOrderHom t) (push g.2.unop s)
      b := fun i t s => R.b i ((g.1.2.unop i).toOrderHom t) (push g.2.unop s)
      M := fun q => {x | (∃ q', g.1.1 q' = some q ∧ (x.1, push g.2.unop x.2.1, x.2.2) ∈ R.M q') ∧
        ∀ i, R.a i ((g.1.2.unop i).toOrderHom 0) (push g.2.unop x.2.1) < x.1.2 i ∧
          x.1.2 i < R.b i ((g.1.2.unop i).toOrderHom (Fin.last _)) (push g.2.unop x.2.1)}
      mono_a := fun i s _ _ h => R.mono_a i _ ((g.1.2.unop i).toOrderHom.monotone h)
      mono_b := fun i s _ _ h => R.mono_b i _ ((g.1.2.unop i).toOrderHom.monotone h)
      lt := fun i _ s => R.lt i _ _
      box := fun q x hx => hx.2 }
  map_id j := by
    have hext : ∀ {R R' : Raw n j.1.1.card j.1.2.unop j.2.unop}, R.a = R'.a → R.b = R'.b → R.M = R'.M → R = R' := by
      rintro ⟨⟩ ⟨⟩ ha hb hM; cases ha; cases hb; cases hM; rfl
    have hp : ∀ s : Splx j.2.unop, push (𝟙 j.2.unop) s = s := fun s => by
      apply Subtype.ext; funext t
      change ∑ i with i = t, s.1 i = s.1 t
      rw [Finset.filter_eq' Finset.univ t, if_pos (Finset.mem_univ t), Finset.sum_singleton]
    apply ConcreteCategory.hom_ext
    intro R
    refine hext ?_ ?_ ?_
    · funext i t s; exact congrArg (R.a i t) (hp s)
    · funext i t s; exact congrArg (R.b i t) (hp s)
    · funext q; ext x
      change ((∃ q', some q' = some q ∧ (x.1, push (𝟙 j.2.unop) x.2.1, x.2.2) ∈ R.M q') ∧
        ∀ i, R.a i 0 (push (𝟙 j.2.unop) x.2.1) < x.1.2 i ∧
          x.1.2 i < R.b i (Fin.last _) (push (𝟙 j.2.unop) x.2.1)) ↔ x ∈ R.M q
      rw [hp]
      constructor
      · rintro ⟨⟨q', h, hx⟩, -⟩; cases h; exact hx
      · intro hx; exact ⟨⟨q, rfl, hx⟩, R.box q x hx⟩
  map_comp {j j' j''} g h := by
    have hext : ∀ {R R' : Raw n j''.1.1.card j''.1.2.unop j''.2.unop}, R.a = R'.a → R.b = R'.b → R.M = R'.M → R = R' := by
      rintro ⟨⟩ ⟨⟩ ha hb hM; cases ha; cases hb; cases hM; rfl
    have hp : ∀ s : Splx j''.2.unop, push (h.2.unop ≫ g.2.unop) s = push g.2.unop (push h.2.unop s) := fun s => by
      apply Subtype.ext; funext t
      change ∑ i with g.2.unop.toOrderHom (h.2.unop.toOrderHom i) = t, s.1 i =
        ∑ r with g.2.unop.toOrderHom r = t, ∑ i with h.2.unop.toOrderHom i = r, s.1 i
      rw [Finset.sum_sigma']
      refine Finset.sum_bij' (fun i _ => ⟨h.2.unop.toOrderHom i, i⟩) (fun x _ => x.2) ?_ ?_ ?_ ?_ ?_ <;>
        simp +contextual
    apply ConcreteCategory.hom_ext
    intro R
    refine hext ?_ ?_ ?_
    · funext i t s; exact congrArg (R.a i _) (hp s)
    · funext i t s; exact congrArg (R.b i _) (hp s)
    · funext q; ext x
      change ((∃ q', (g.1.1 q').bind h.1.1 = some q ∧ (x.1, push (h.2.unop ≫ g.2.unop) x.2.1, x.2.2) ∈ R.M q') ∧
        ∀ i, R.a i ((g.1.2.unop i).toOrderHom ((h.1.2.unop i).toOrderHom 0)) (push (h.2.unop ≫ g.2.unop) x.2.1) < x.1.2 i ∧
          x.1.2 i < R.b i ((g.1.2.unop i).toOrderHom ((h.1.2.unop i).toOrderHom (Fin.last _)))
            (push (h.2.unop ≫ g.2.unop) x.2.1)) ↔
        ((∃ r, h.1.1 r = some q ∧ ((∃ q', g.1.1 q' = some r ∧
            (x.1, push g.2.unop (push h.2.unop x.2.1), x.2.2) ∈ R.M q') ∧
          ∀ i, R.a i ((g.1.2.unop i).toOrderHom 0) (push g.2.unop (push h.2.unop x.2.1)) < x.1.2 i ∧
            x.1.2 i < R.b i ((g.1.2.unop i).toOrderHom (Fin.last _)) (push g.2.unop (push h.2.unop x.2.1)))) ∧
          ∀ i, R.a i ((g.1.2.unop i).toOrderHom ((h.1.2.unop i).toOrderHom 0))
              (push g.2.unop (push h.2.unop x.2.1)) < x.1.2 i ∧
            x.1.2 i < R.b i ((g.1.2.unop i).toOrderHom ((h.1.2.unop i).toOrderHom (Fin.last _)))
              (push g.2.unop (push h.2.unop x.2.1)))
      rw [hp]
      constructor
      · rintro ⟨⟨q', h1, hx⟩, hb⟩
        obtain ⟨r, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
        exact ⟨⟨r, h3, ⟨q', h2, hx⟩, fun i =>
          ⟨lt_of_le_of_lt (R.mono_a i _ ((g.1.2.unop i).toOrderHom.monotone (Fin.zero_le _))) (hb i).1,
            lt_of_lt_of_le (hb i).2 (R.mono_b i _ ((g.1.2.unop i).toOrderHom.monotone (Fin.le_last _)))⟩⟩, hb⟩
      · rintro ⟨⟨r, h3, ⟨q', h2, hx⟩, -⟩, hb⟩
        exact ⟨⟨q', Option.bind_eq_some_iff.2 ⟨r, h2, h3⟩, hx⟩, hb⟩

/-- `ℝᴺ × ℝⁿ`, a finite-dimensional stage of the ambient space. -/
abbrev Stage (N n : ℕ) := (Fin N → ℝ) × (Fin n → ℝ)

/-- The inclusion `ℝᴺ × ℝⁿ ⊆ ℝ^∞ × ℝⁿ`. -/
noncomputable def incl {N n : ℕ} (e : Stage N n) : Pt n := (fun c => if h : c < N then e.1 ⟨c, h⟩ else 0, e.2)

/-- `M ⊆ ℝᴺ × ℝⁿ × simplex` (with frames) is a smooth family of framed `n`-dimensional submanifolds: near each of its
points `M` is the zero set of a smooth `g` with values in `ℝᴺ` whose derivative along the fibre `ℝᴺ × ℝⁿ` is surjective (so
the projection to the simplex is a submersion with `n`-dimensional fibres), and the frame is a smooth function `φ`
whose value at the point is a basis of the kernel of that derivative, the vertical tangent space. -/
def IsFramedFamily (N : ℕ) {n : ℕ} {l : SimplexCategory} (M : Set (Pt n × Splx l × (Fin n → Pt n))) : Prop :=
  (∀ x ∈ M, ∃ (e : Stage N n) (G : Fin n → Stage N n), x.1 = incl e ∧ x.2.2 = fun i => incl (G i)) ∧
  ∀ (e : Stage N n) (s : Splx l) (G : Fin n → Stage N n), (incl e, s, fun i => incl (G i)) ∈ M →
    ∃ (U : Set (Stage N n × (Fin (l.len + 1) → ℝ))) (g : Stage N n × (Fin (l.len + 1) → ℝ) → (Fin N → ℝ))
      (φ : Stage N n × (Fin (l.len + 1) → ℝ) → (Fin n → Stage N n)),
      IsOpen U ∧ (e, s.1) ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ ContDiffOn ℝ (⊤ : ℕ∞) φ U ∧
      (∀ (e' : Stage N n) (s' : Splx l) (G' : Fin n → Stage N n), (e', s'.1) ∈ U →
        ((incl e', s', fun i => incl (G' i)) ∈ M ↔ g (e', s'.1) = 0 ∧ G' = φ (e', s'.1))) ∧
      Function.Surjective (fderiv ℝ (fun e' => g (e', s.1)) e) ∧
      (∀ i, fderiv ℝ (fun e' => g (e', s.1)) e (G i) = 0) ∧ LinearIndependent ℝ G

/-- The conditions defining `PBord_n^fr⟨p⟩` (Calaque-Scheimbauer, the definition of the `l`-simplices of
`PBord_n^{(X,E),V}` for a point `X`, and of the Γ-object `PBord_n⟨-⟩`). -/
structure IsBordism {n p : ℕ} {k : Fin n → SimplexCategory} {l : SimplexCategory} (R : Raw n p k l) : Prop where
  /-- the endpoints of the intervals vary smoothly -/
  smooth_a : ∀ i j, ∃ A : (Fin (l.len + 1) → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) A ∧ ∀ s : Splx l, A s.1 = R.a i j s
  smooth_b : ∀ i j, ∃ B : (Fin (l.len + 1) → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) B ∧ ∀ s : Splx l, B s.1 = R.b i j s
  /-- the components are disjoint -/
  disjoint : ∀ q q', q ≠ q' → ∀ x s F F', (x, s, F) ∈ R.M q → (x, s, F') ∉ R.M q'
  /-- the `M q` are smooth families of framed `n`-manifolds in some `ℝᴺ × ℝⁿ`, proper over the box -/
  family : ∃ N : ℕ, ∀ q, IsFramedFamily N (R.M q) ∧
    ∀ K : Set ((Fin n → ℝ) × Splx l), IsCompact K →
      (∀ y ∈ K, ∀ i, R.a i 0 y.2 < y.1 i ∧ y.1 i < R.b i (Fin.last _) y.2) →
      IsCompact (Set.ofPred fun y : Stage N n × Splx l => (y.1.2, y.2) ∈ K ∧ ∃ F, (incl y.1, y.2, F) ∈ R.M q)
  /-- at the points of `M` over `I^i_j` the projection to the coordinates `i, …, n` is a submersion on the fibre -/
  submersive : ∀ q x, x ∈ R.M q → ∀ i j, R.a i j x.2.1 ≤ x.1.2 i → x.1.2 i ≤ R.b i j x.2.1 →
    ∀ w : Fin n → ℝ, ∃ c : Fin n → ℝ, ∀ i', i ≤ i' → ∑ r, c r * (x.2.2 r).2 i' = w i'

/-- The framed bordism `n`-category (before completion). The conditions `IsBordism` are stable under the structure maps;
to have this by construction we ask for them after every structure map (the identity included). -/
noncomputable def BordSub (n : ℕ) : Subfunctor (RawBord n) where
  obj j := {R | ∀ (j' : Idx n) (g : j ⟶ j'), IsBordism ((RawBord n).map g R)}
  map g R hR j' g' := by
    have h := hR j' (g ≫ g')
    rw [Functor.map_comp] at h
    exact h

/-- The framed bordism `n`-category `Cob_n^fr(n)`. -/
noncomputable abbrev Bord (n : ℕ) : Idx n ⥤ Type := (BordSub n).toFunctor

/-- The point: `{0} × (0,1)ⁿ` with its standard framing, all intervals being `(0,1)`. -/
noncomputable def ptRaw (n : ℕ) : (RawBord n).obj (lev 1 fun _ => 0, op ⦋0⦌) where
  a _ _ _ := 0
  b _ _ _ := 1
  M _ := {x | x.1.1 = 0 ∧ (∀ i, 0 < x.1.2 i ∧ x.1.2 i < 1) ∧ x.2.2 = fun i => (0, Pi.single i 1)}
  mono_a _ _ _ _ _ := le_rfl
  mono_b _ _ _ _ _ := le_rfl
  lt _ _ _ := one_pos
  box _ _ hx := hx.2.1

/-- The object `*` of the framed bordism category. -/
noncomputable def pt (n : ℕ) : (Bord n).obj (lev 1 fun _ => 0, op ⦋0⦌) :=
  ⟨ptRaw n, by
    intro j' g
    have hM : ∀ q (x : Pt n × Splx j'.2.unop × (Fin n → Pt n)), x ∈ ((RawBord n).map g (ptRaw n)).M q ↔
        (∃ q', g.1.1 q' = some q) ∧ x.1.1 = 0 ∧ (∀ i, 0 < x.1.2 i ∧ x.1.2 i < 1) ∧
          x.2.2 = fun i => (0, Pi.single i 1) := by
      intro q x
      constructor
      · rintro ⟨⟨q', h, hx⟩, -⟩; exact ⟨⟨q', h⟩, hx⟩
      · rintro ⟨⟨q', h⟩, hx⟩; exact ⟨⟨q', h, hx⟩, hx.2.1⟩
    have hi : ∀ e : Stage 0 n, incl e = ((0 : ℕ → ℝ), e.2) := fun e => by
      refine Prod.ext ?_ rfl
      funext c; simp [incl]
    refine ⟨fun _ _ => ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩, fun _ _ => ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩,
      ?_, ⟨0, fun q => ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
    · rintro q q' hq x s F F' h h'
      obtain ⟨r, hr⟩ := ((hM _ _).1 h).1
      obtain ⟨r', hr'⟩ := ((hM _ _).1 h').1
      have : r = r' := Subsingleton.elim (α := Fin 1) r r'
      subst this
      exact hq (Option.some.inj (hr.symm.trans hr'))
    · intro x hx
      obtain ⟨-, h0, -, hF⟩ := (hM _ _).1 hx
      refine ⟨(0, x.1.2), fun i => (0, Pi.single i 1), ?_, ?_⟩
      · rw [hi]; exact Prod.ext h0 rfl
      · rw [hF]; funext i; rw [hi]
    · intro e s G hx
      obtain ⟨hq, -, hb, hF⟩ := (hM _ _).1 hx
      have key : ∀ G' : Fin n → Stage 0 n, ((fun i => incl (G' i)) = fun i => ((0 : ℕ → ℝ), Pi.single i (1 : ℝ))) ↔
          G' = fun i => (0, Pi.single i 1) := by
        intro G'
        constructor
        · intro h; funext i
          have := congrFun h i
          simp only [hi] at this
          exact Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.1 this).2
        · rintro rfl; funext i; rw [hi]
      have hG := (key G).1 hF
      refine ⟨{y | ∀ i, 0 < y.1.2 i ∧ y.1.2 i < 1}, fun _ => 0, fun _ i => (0, Pi.single i 1), ?_, hb, contDiffOn_const,
        contDiffOn_const, ?_, fun y => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _, ?_⟩
      · have : (Set.ofPred fun y : Stage 0 n × (Fin (j'.2.unop.len + 1) → ℝ) => ∀ i, 0 < y.1.2 i ∧ y.1.2 i < 1) =
            ⋂ i, {y | 0 < y.1.2 i ∧ y.1.2 i < 1} := by ext; simp
        rw [this]
        refine isOpen_iInter_of_finite fun i => ?_
        have hc : Continuous fun y : Stage 0 n × (Fin (j'.2.unop.len + 1) → ℝ) => y.1.2 i := by fun_prop
        exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      · intro e' s' G' he'
        rw [hM]
        simp only [hi, true_and]
        constructor
        · rintro ⟨-, -, h⟩; exact (key G').1 (by simpa only [hi] using h)
        · intro h; exact ⟨hq, he', by simpa only [hi] using (key G').2 h⟩
      · rw [hG]
        have h1 : LinearIndependent ℝ (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) :=
          Pi.linearIndependent_single_one (Fin n) ℝ
        exact LinearIndependent.of_comp (LinearMap.snd ℝ (Fin 0 → ℝ) (Fin n → ℝ)) h1
    · intro K hK hbox
      by_cases hq : ∃ q', g.1.1 q' = some q
      · have : (Set.ofPred fun y : Stage 0 n × Splx j'.2.unop => (y.1.2, y.2) ∈ K ∧
            ∃ F, (incl y.1, y.2, F) ∈ ((RawBord n).map g (ptRaw n)).M q) = (fun z => ((0, z.1), z.2)) '' K := by
          ext y
          constructor
          · rintro ⟨hy, -⟩
            exact ⟨_, hy, Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
          · rintro ⟨z, hz, rfl⟩
            exact ⟨hz, _, (hM _ _).2 ⟨hq, by simp [hi], hbox z hz, rfl⟩⟩
        rw [this]
        exact hK.image (by fun_prop)
      · have : (Set.ofPred fun y : Stage 0 n × Splx j'.2.unop => (y.1.2, y.2) ∈ K ∧
            ∃ F, (incl y.1, y.2, F) ∈ ((RawBord n).map g (ptRaw n)).M q) = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨-, F, hF⟩
          exact hq ((hM _ _).1 hF).1
        rw [this]
        exact isCompact_empty
    · intro q x hx i j _ _ w
      obtain ⟨-, -, -, hF⟩ := (hM _ _).1 hx
      refine ⟨w, fun i' _ => ?_⟩
      rw [hF]
      simp [Pi.single_apply]⟩

/-! ### Field theories and the statement -/

/-- Framed extended `C`-valued field theories of dimension `n`: symmetric monoidal functors `Cob_n^fr(n) → C`. -/
abbrev TFT {n : ℕ} (C : Idx n ⥤ Type u) := Bord n ⋙ uliftFunctor.{u, 0} ⟶ C

/-- Isomorphism classes of field theories. -/
abbrev TFTClasses {n : ℕ} (C : Idx n ⥤ Type u) :=
  Quot (Htpic (CategoryTheory.Prod.snd (Lev n) SimplexCategoryᵒᵖ) : TFT C → TFT C → Prop)

/-- Isomorphism classes of objects. -/
abbrev ObClasses {n : ℕ} (C : Idx n ⥤ Type u) := Quot (ObIso C)

/-- Evaluation at the point, `Z ↦ Z(*)`, on isomorphism classes. -/
noncomputable def evalPt {n : ℕ} (C : Idx n ⥤ Type u) : TFTClasses C → ObClasses C :=
  Quot.map (fun Z => Z.app _ (ULift.up (pt n))) (by
    rintro Z Z' ⟨H, hnat, hends⟩
    let j0 : Idx n := (lev 1 fun _ => 0, op ⦋0⦌)
    let j1 : Idx n := (lev 1 fun _ => 0, op ⦋1⦌)
    let s : j0 ⟶ j1 := (𝟙 _, (SimplexCategory.σ (0 : Fin 1)).op)
    let F := Bord n ⋙ uliftFunctor.{u, 0}
    let x : F.obj j0 := ULift.up (pt n)
    have aux : ∀ c : Fin 2, ∀ d : j1 ⟶ j0, d = (𝟙 _, (SimplexCategory.δ c).op) → F.map d (F.map s x) = x := by
      rintro c d rfl
      have hs : s ≫ ((𝟙 _, (SimplexCategory.δ c).op) : j1 ⟶ j0) = 𝟙 j0 := by
        refine Prod.ext (Category.comp_id _) ?_
        change (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.δ c).op = 𝟙 _
        rw [← op_comp]
        have : SimplexCategory.δ c ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [this]; rfl
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hs, F.map_id]
      rfl
    refine ⟨H j1 (F.map s x) (𝟙 _), ?_, ?_⟩
    · rw [← hnat, aux 1 _ rfl]
      refine Eq.trans (congrArg (H j0 x) ?_) (hends j0 x).1
      ext t; fin_cases t; rfl
    · rw [← hnat, aux 0 _ rfl]
      refine Eq.trans (congrArg (H j0 x) ?_) (hends j0 x).2
      ext t; fin_cases t; rfl)

/-- **The cobordism hypothesis** (Baez-Dolan; Lurie, Theorem 1.2.16), as stated in the source: for every symmetric
monoidal weak `n`-category `C`, evaluation at the point is a bijection from isomorphism classes of framed extended
`C`-valued field theories of dimension `n` onto isomorphism classes of fully dualizable objects of `C`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ C : Idx n ⥤ Type u, IsSymMonNCat C →
    Set.BijOn (evalPt C) Set.univ {c | ∃ X : Ob C, FullyDualizable C X ∧ c = Quot.mk _ X} := by
  sorry

end OMA.S_mo_442101
