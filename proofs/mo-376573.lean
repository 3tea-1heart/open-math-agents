import OMAStatements.S_mo_376573

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory Topology
open OMA.S_mo_376573 Simplicial Filter

noncomputable section
namespace Counter376573

universe u


/-!
取 n = 1。底空间是 ℕ × ℕ 的单点紧化，覆盖的分支分别由一行或一个函数图
加上无穷远点构成。每个无限集与某个分支有无限交，这给出任意基变换后的商映射。

在筛上用区间的 0 端标记行，1 端标记函数图。将区间投到圆周，只在无穷远点
保留这条边。整数余循环检测到的绕数在无穷远点是 1，在其余点是 0。
若限制函子是满的，则行和函数图上的整数差必须来自同一个函数芽。
最后用对角选取排除这一可能。
-/
section Cocycles
abbrev D := SimplexCategoryᵒᵖ
abbrev Ix (n : D) := Fin (n.unop.len + 1)
abbrev V (X : SSet.{u}) := X _⦋0⦌
def vert {X : SSet.{u}} {n : D} (x : X.obj n) (i : Ix n) : V X :=
  X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x

lemma natApp {X Y : SSet.{u}} (f : X ⟶ Y) {n m : D} (a : n ⟶ m) (x : X.obj n) :
    f.app m (X.map a x) = Y.map a (f.app n x) :=
  ConcreteCategory.congr_hom (f.naturality a) x

lemma vert_map {X : SSet.{u}} {n m : D} (a : n ⟶ m) (x : X.obj n) (i : Ix m) :
    vert (X := X) (X.map a x) i = vert (X := X) x (a.unop.toOrderHom i) := by
  unfold vert
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

lemma vert_nat {X Y : SSet.{u}} (f : X ⟶ Y) {n : D} (x : X.obj n) (i : Ix n) :
    f.app _ (vert (X := X) x i) = vert (X := Y) (f.app n x) i :=
  natApp f _ _

variable {A : Type} [AddCommGroup A] {X Y : SSet.{u}}

structure Mat (A : Type) [AddCommGroup A] (n : D) where
  tag : A
  val : Ix n → Ix n → A
  add : ∀ i j k, val i j + val j k = val i k

lemma Mat.ext {n : D} {x y : Mat A n} (ht : x.tag = y.tag) (hv : x.val = y.val) : x = y := by
  cases x
  cases y
  cases ht
  cases hv
  rfl

def test (A : Type) [AddCommGroup A] : SSet.{u} where
  obj n := ULift.{u} (Mat A n)
  map a := ↾fun x => ⟨⟨x.down.tag, fun i j => x.down.val (a.unop.toOrderHom i)
    (a.unop.toOrderHom j), fun _ _ _ => x.down.add _ _ _⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Z (X : SSet.{u}) (A : Type) [AddCommGroup A] := X ⟶ test A

def mat (c : Z X A) (n : D) (x : X.obj n) : Mat A n := (c.app n x).down

lemma val_nat (c : Z X A) {n m : D} (a : n ⟶ m) (x : X.obj n) (i j : Ix m) :
    (mat c m (X.map a x)).val i j =
      (mat c n x).val (a.unop.toOrderHom i) (a.unop.toOrderHom j) :=
  congrArg (fun t : (test A).obj m => t.down.val i j) (natApp c a x)

lemma tag_nat (c : Z X A) {n m : D} (a : n ⟶ m) (x : X.obj n) :
    (mat c m (X.map a x)).tag = (mat c n x).tag :=
  congrArg (fun t : (test A).obj m => t.down.tag) (natApp c a x)

lemma zeq {c d : Z X A} (ht : ∀ n x, (mat c n x).tag = (mat d n x).tag)
    (hv : ∀ n x i j, (mat c n x).val i j = (mat d n x).val i j) : c = d := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext; intro x
  exact ULift.ext _ _ (Mat.ext (ht n x) (funext fun i => funext (hv n x i)))

def Shift (c d : Z X A) (b : V X → A) : Prop :=
  ∀ n (x : X.obj n), (mat c n x).tag = (mat d n x).tag ∧
    ∀ i j, (mat d n x).val i j = (mat c n x).val i j +
      b (vert (X := X) x j) - b (vert (X := X) x i)

def shift (c : Z X A) (b : V X → A) : Z X A where
  app n := ↾fun x => ⟨⟨(mat c n x).tag, fun i j => (mat c n x).val i j +
    b (vert (X := X) x j) - b (vert (X := X) x i), by
      intro i j k
      rw [← (mat c n x).add i j k]
      abel⟩⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    apply Mat.ext
    · exact tag_nat c a x
    · funext i j
      change (mat c m (X.map a x)).val i j + b (vert (X := X) (X.map a x) j) - b (vert (X := X) (X.map a x) i) = _
      rw [val_nat, vert_map, vert_map]
      rfl

lemma shift_hom (c : Z X A) (b : V X → A) : Nonempty (SSet.Homotopy c (shift c b)) := by
  let p := CartesianMonoidalCategory.fst X (Δ[1] : SSet)
  let k : V (X ⊗ Δ[1]) → A := fun x => if x.2 0 = 0 then 0 else b x.1
  refine ⟨{ h := shift (p ≫ c) k, h₀ := ?_, h₁ := ?_, rel := by ext n ⟨⟨x,h⟩,t⟩; exact h.elim }⟩
  · change SSet.ι₀ ≫ shift (p ≫ c) k = c
    refine zeq (fun _ _ => rfl) ?_
    intro n x i j
    change (mat c n x).val i j + 0 - 0 = _
    simp
  · rfl

def stepV (X : SSet.{u}) (x : V X) : (X ⊗ Δ[1] : SSet) _⦋1⦌ :=
  (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, SSet.stdSimplex.objEquiv.symm (𝟙 _))

def side (c : Z (X ⊗ Δ[1]) A) (x : V X) := (mat c _ (stepV X x)).val 0 1

lemma prism (c : Z (X ⊗ Δ[1]) A) (x : X _⦋1⦌) :
    (mat (SSet.ι₁ ≫ c) _ x).val 0 1 = (mat (SSet.ι₀ ≫ c) _ x).val 0 1 +
      side c (vert (X := X) x 1) - side c (vert (X := X) x 0) := by
  let a := SimplexCategory.σ (0 : Fin 2)
  let b := SimplexCategory.σ (1 : Fin 2)
  let u : (X ⊗ Δ[1] : SSet) _⦋2⦌ := (X.map a.op x, SSet.stdSimplex.objEquiv.symm b)
  let v : (X ⊗ Δ[1] : SSet) _⦋2⦌ := (X.map b.op x, SSet.stdSimplex.objEquiv.symm a)
  have edge (z : (X ⊗ Δ[1] : SSet) _⦋2⦌) :
      (mat c _ ((X ⊗ Δ[1] : SSet).δ 2 z)).val 0 1 +
        (mat c _ ((X ⊗ Δ[1] : SSet).δ 0 z)).val 0 1 =
        (mat c _ ((X ⊗ Δ[1] : SSet).δ 1 z)).val 0 1 := by
    unfold SimplicialObject.δ
    rw [val_nat, val_nat, val_nat]
    exact (mat c _ z).add 0 1 2
  have h := (edge u).trans ((congrArg (fun t => (mat c _ t).val 0 1) (show
    (X ⊗ Δ[1] : SSet).δ 1 u = (X ⊗ Δ[1] : SSet).δ 1 v from by
      apply Prod.ext
      · change X.map _ (X.map _ x) = X.map _ (X.map _ x)
        rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]
        apply congrArg (fun a : op ⦋1⦌ ⟶ op ⦋1⦌ => X.map a x)
        apply Quiver.Hom.unop_inj
        ext i
        fin_cases i <;> rfl
      · apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)).trans (edge v).symm)
  have hu : (X ⊗ Δ[1] : SSet).δ 2 u = stepV X (vert (X := X) x 0) := by
    apply Prod.ext
    · change X.map _ (X.map _ x) = X.map _ (X.map _ x)
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      apply congrArg (fun a : op ⦋1⦌ ⟶ op ⦋1⦌ => X.map a x)
      apply Quiver.Hom.unop_inj
      ext i
      fin_cases i <;> rfl
    · apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hv : (X ⊗ Δ[1] : SSet).δ 0 v = stepV X (vert (X := X) x 1) := by
    apply Prod.ext
    · change X.map _ (X.map _ x) = X.map _ (X.map _ x)
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      apply congrArg (fun a : op ⦋1⦌ ⟶ op ⦋1⦌ => X.map a x)
      apply Quiver.Hom.unop_inj
      ext i
      fin_cases i <;> rfl
    · apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h₀ : (X ⊗ Δ[1] : SSet).δ 2 v = SSet.ι₀.app _ x := by
    apply Prod.ext
    · change X.map _ (X.map _ x) = x
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
      suffices h : SimplexCategory.δ 2 ≫ b = 𝟙 ⦋1⦌ by rw [h]; simp
      ext i; fin_cases i <;> rfl
    · apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h₁ : (X ⊗ Δ[1] : SSet).δ 0 u = SSet.ι₁.app _ x := by
    apply Prod.ext
    · change X.map _ (X.map _ x) = x
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
      suffices h : SimplexCategory.δ 0 ≫ a = 𝟙 ⦋1⦌ by rw [h]; simp
      ext i; fin_cases i <;> rfl
    · apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [hu, hv, h₀, h₁] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

lemma hom_shift (c : Z (X ⊗ Δ[1]) A) :
    Shift (SSet.ι₀ ≫ c) (SSet.ι₁ ≫ c) (side c) := by
  intro n x
  constructor
  · have h (t : Fin 2) :
        (mat c n (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ t))).tag =
          (mat c _ (stepV X (vert (X := X) x 0))).tag := by
      have h₁ := tag_nat c (SimplexCategory.const ⦋0⦌ n.unop 0).op
        (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ t))
      rw [← h₁, ← tag_nat c (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op (stepV X _)]
      congr 2
      apply Prod.ext
      · change _ = X.map _ (X.map _ _)
        rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
        have he : (SimplexCategory.const ⦋0⦌ ⦋1⦌ t ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
              = 𝟙 _ := Subsingleton.elim _ _
        rw [← op_comp, he, op_id, CategoryTheory.Functor.map_id]
        rfl
      · rfl
    exact (h 0).trans (h 1).symm
  · have e (i : Ix n) :
        (mat (SSet.ι₁ ≫ c) n x).val 0 i = (mat (SSet.ι₀ ≫ c) n x).val 0 i +
          side c (vert (X := X) x i) - side c (vert (X := X) x 0) := by
      have hh := prism c (X.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op x)
      rw [val_nat, val_nat, vert_map, vert_map] at hh
      exact hh
    intro i j
    rw [eq_sub_of_add_eq' ((mat (SSet.ι₁ ≫ c) n x).add 0 i j),
      eq_sub_of_add_eq' ((mat (SSet.ι₀ ≫ c) n x).add 0 i j), e, e]
    abel

def baseZ (X : SSet.{u}) (z : A) : Z X A where
  app _ := ↾fun _ => ⟨⟨z, fun _ _ => 0, by simp⟩⟩
  naturality _ _ _ := rfl

theorem Mat.diag {n : D} (m : Mat A n) (i : Ix n) : m.val i i = 0 :=
  add_left_cancel ((m.add i i i).trans (add_zero _).symm)

lemma Shift.eq {c d : Z X A} {b} (h : Shift c d b) : d = shift c b :=
  zeq (fun n x => (h n x).1.symm) (fun n x => (h n x).2)

lemma Shift.symm {c d : Z X A} {b} (h : Shift c d b) : Shift d c (-b) := by
  intro n x
  refine ⟨(h n x).1.symm, fun i j => ?_⟩
  rw [(h n x).2 i j, Pi.neg_apply, Pi.neg_apply]
  abel

lemma Shift.trans {c d e : Z X A} {b b'} (h : Shift c d b) (h' : Shift d e b') :
    Shift c e (b + b') := by
  intro n x
  refine ⟨(h n x).1.trans (h' n x).1, fun i j => ?_⟩
  rw [(h' n x).2, (h n x).2, Pi.add_apply, Pi.add_apply]
  abel

lemma Shift.pre {c d : Z X A} {b} (h : Shift c d b) (f : Y ⟶ X) :
    Shift (f ≫ c) (f ≫ d) (fun x => b (f.app _ x)) := by
  intro n x
  refine ⟨(h n (f.app n x)).1, fun i j => ?_⟩
  dsimp only
  rw [vert_nat, vert_nat]
  exact (h n _).2 i j

lemma step_shift {c d : Z X A} (h : Nonempty (SSet.Homotopy c d)) :
    ∃ b, Shift c d b := by
  obtain ⟨H⟩ := h
  have e := hom_shift H.h
  rw [H.h₀, H.h₁] at e
  exact ⟨_, e⟩

lemma shift_step {c d : Z X A} {b} (h : Shift c d b) : Nonempty (SSet.Homotopy c d) :=
  h.eq.symm ▸ shift_hom c b

section Horn
open SSet
variable {n : ℕ} (k : Fin (n+2))
abbrev Hrn := (horn.{u} (n+1) k).toSSet

def apex : V (Hrn.{u} k) := ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ k), by
  rw [mem_horn_iff_notMem_range]
  obtain ⟨j,hj⟩ := exists_ne k
  exact ⟨j, hj, fun ⟨_, h⟩ => hj h.symm⟩⟩

def deform (swap : Bool) : Hrn.{u} k ⊗ Δ[1] ⟶ Hrn k where
  app m := ↾fun x =>
    let f := stdSimplex.asOrderHom x.1.val
    let t := stdSimplex.asOrderHom x.2
    ⟨stdSimplex.objMk ⟨fun i => if t i = 0 then (if swap then k else f i)
      else max k (f i), by
        intro i j hij
        have hij' := t.monotone hij
        have h0 : t j = 0 → t i = 0 := fun h => le_antisymm (h ▸ hij') (Fin.zero_le _)
        have hh := f.monotone hij
        dsimp only
        split_ifs <;> (try simp only [le_max_iff, max_le_iff]) <;> grind⟩, by
      intro he
      apply x.1.property
      rw [Set.eq_univ_iff_forall] at he ⊢
      intro y
      rcases he y with ⟨i,rfl⟩ | h
      · change (if t i = 0 then (if swap then k else f i) else max k (f i)) ∈
          Set.range f ∪ {k}
        have h₁ : k ∈ Set.range f ∪ {k} := Or.inr rfl
        have h₂ : f i ∈ Set.range f ∪ {k} := Or.inl ⟨i,rfl⟩
        have h₃ := max_choice k (f i)
        split_ifs <;> grind
      · exact Or.inr h⟩
  naturality _ _ _ := rfl

lemma horn_shift (c : Z (Hrn.{u} k) A) :
    ∃ z b, Shift (baseZ _ z) c b := by
  have h := hom_shift (deform k true ≫ c)
  have g := hom_shift (deform k false ≫ c)
  have p : ι₀ ≫ deform k true ≫ c = baseZ _ (mat c _ (apex k)).tag := by
    refine zeq (fun m x => ?_) (fun m x i j => ?_)
    · exact tag_nat c (SimplexCategory.const m.unop ⦋0⦌ 0).op (apex k)
    · exact (val_nat c (SimplexCategory.const m.unop ⦋0⦌ 0).op (apex k) i j).trans
        (Mat.diag _ _)
  rw [p] at h
  have e : ι₀ ≫ deform k false = 𝟙 (Hrn.{u} k) := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext i
    rfl
  rw [← Category.assoc, e, Category.id_comp] at g
  exact ⟨_, _, h.trans g.symm⟩

instance testKan : (test.{u} A).KanComplex := by
  rw [KanComplex.iff]
  intro n k f hf
  obtain ⟨c,hc⟩ := hf.exists_desc
  obtain ⟨z,b,hb⟩ := horn_shift k c
  let r := (horn.{u} (n+1) k).ι
  have hi : Function.Injective (fun x : V (Hrn.{u} k) => r.app _ x) :=
    fun _ _ h => Subtype.ext h
  let b' := Function.extend (fun x : V (Hrn.{u} k) => r.app _ x) b (fun _ => 0)
  have h : r ≫ shift (baseZ _ z) b' = c := by
    have hs : Shift (baseZ _ z) (shift (baseZ _ z) b') b' := fun _ _ => ⟨rfl, fun _ _ => rfl⟩
    have e := hs.pre r
    have he : (fun x : V (Hrn.{u} k) => b' (r.app _ x)) = b :=
      funext (fun x => hi.extend_apply _ _ _)
    rw [he] at e
    exact e.eq.trans hb.eq.symm
  refine ⟨shift (baseZ _ z) b', fun j hj => ?_⟩
  rw [← hc j hj, ← h, ← Category.assoc]
  exact congrArg (· ≫ _) (horn.ι_ι k j hj).symm
end Horn

lemma Shift.diff {c d : Z X A} {b b'} (h : Shift c d b) (k : Shift c d b') :
    ∀ n (x : X.obj n) (i j : Ix n),
    (b - b') (vert (X := X) x i) = (b - b') (vert (X := X) x j) := by
  intro n x i j
  have hh := ((h n x).2 i j).symm.trans ((k n x).2 i j)
  simp only [Pi.sub_apply]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr hh.symm)
  abel

def colors (b : V X → A) (hb : ∀ n (x : X.obj n) (i j : Ix n),
    b (vert (X := X) x i) = b (vert (X := X) x j)) : Z X A where
  app n := ↾fun x => ⟨⟨b (vert (X := X) x 0), fun _ _ => 0, by simp⟩⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    refine Mat.ext ?_ rfl
    change b (vert (X := X) (X.map a x) 0) = b (vert (X := X) x 0)
    rw [vert_map, hb n x _ 0]

lemma colors_tag (b : V X → A) hb (x : V X) :
    (mat (colors b hb) _ x).tag = b x := by
  change b (X.map _ x) = b x
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from
    congrArg Quiver.Hom.op (show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _),
    CategoryTheory.Functor.map_id]
  rfl

lemma lift_shift {f : X ⟶ Y} (hf : IsWeakEquiv f) {c d : Z Y A} {b}
    (h : Shift (f ≫ c) (f ≫ d) b) :
    ∃! a, Shift c d a ∧ ∀ x, a (f.app _ x) = b x := by
  obtain ⟨b', hb'⟩ := step_shift ((hf (test A)).2 c d (shift_step h))
  let k := h.diff (hb'.pre f)
  obtain ⟨l,hl⟩ := (hf (test A)).1 (colors _ k)
  obtain ⟨_,hl⟩ := step_shift hl
  let a := fun y : V Y => (mat l _ y).tag
  have ha : Shift d d a := by
    intro n y
    refine ⟨rfl, fun i j => ?_⟩
    unfold a vert
    rw [tag_nat, tag_nat, add_sub_cancel_right]
  refine ⟨b' + a, ⟨hb'.trans ha, fun x => ?_⟩, ?_⟩
  · have he := (hl _ x).1.trans (colors_tag _ _ _)
    change a (f.app _ x) = b x - b' (f.app _ x) at he
    rw [Pi.add_apply, he, add_sub_cancel]
  · rintro b'' ⟨hb'',he''⟩
    let k' := hb''.diff hb'
    have ac : ∀ n (x : Y.obj n) (i j : Ix n), a (vert (X := Y) x i) = a (vert (X := Y) x j) := by
      intro n x i j; unfold a vert; rw [tag_nat,tag_nat]
    have eq : f ≫ colors _ k' = f ≫ colors a ac := by
      refine zeq (fun n x => ?_) (fun _ _ _ _ => rfl)
      change (b'' - b') (vert (X := Y) (f.app _ x) 0) = a (vert (X := Y) (f.app _ x) 0)
      rw [← vert_nat, Pi.sub_apply,he'']
      exact ((hl _ _).1.trans (colors_tag _ _ _)).symm
    obtain ⟨_,h'⟩ := step_shift ((hf (test A)).2 (colors _ k') (colors a ac) (by
      rw [eq]; exact ⟨SSet.RelativeMorphism.Homotopy.ofEq rfl⟩))
    funext y
    have e := (h' _ y).1
    rw [colors_tag, colors_tag] at e
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

abbrev Grid := ℕ × ℕ
abbrev Pts := Option Grid
abbrev Co := Germ (cofinite : Filter Grid) ℤ

abbrev Cs (K : Pts → SSet.{u}) := ∀ p, Z (K p) ℤ
abbrev Bs (K : Pts → SSet.{u}) := ∀ p, V (K p) → ℤ

-- K 是各个点的取值，L 是各个分支在无穷远点的茎。
-- dz 与 db 分别在余循环与零次余链上记录沿分支的值和极限点的值之差。
structure Probe (J : Type) where
  K : Pts → SSet.{u}
  L : J → SSet.{u}
  dz : Cs K → ∀ j, Z (L j) Co
  db : Bs K →+ ∀ j, V (L j) → Co
  act : ∀ {c d : Cs K} {a : Bs K}, (∀ p, Shift (c p) (d p) (a p)) →
    ∀ j, Shift (dz c j) (dz d j) (db a j)

namespace Probe
variable {I J : Type} {M : Probe.{u} I} {N : Probe.{u} J}

structure Raw (M : Probe.{u} I) where
  z : Cs M.K
  b : ∀ i, V (M.L i) → Co
  ok : ∀ i, Shift (baseZ _ 0) (M.dz z i) (b i)

def Rel (x y : M.Raw) := ∃ a : Bs M.K,
  (∀ p, Shift (x.z p) (y.z p) (a p)) ∧ y.b = x.b + M.db a

lemma reflShift (c : Z X A) : Shift c c 0 := by
  intro n x
  exact ⟨rfl, by simp⟩

def setoid (M : Probe.{u} I) : Setoid M.Raw where
  r := Rel
  iseqv := ⟨fun x => ⟨0, fun p => reflShift _, by simp⟩, by
    rintro x y ⟨a,h,e⟩
    exact ⟨-a, fun p => (h p).symm, by rw [e,map_neg]; abel⟩, by
    rintro x y z ⟨a,h,e⟩ ⟨a',h',e'⟩
    exact ⟨a+a', fun p => (h p).trans (h' p), by rw [e',e,map_add,add_assoc]⟩⟩

abbrev Cl (M : Probe.{u} I) := Quotient M.setoid
def cls (x : M.Raw) : M.Cl := Quotient.mk M.setoid x

def pullZ (k : ∀ p, M.K p ⟶ N.K p) (z : Cs N.K) : Cs M.K :=
  fun p => k p ≫ z p

def pullB (k : ∀ p, M.K p ⟶ N.K p) (a : Bs N.K) : Bs M.K :=
  fun p x => a p ((k p).app _ x)

-- 这里从目标向源拉回。指标变化和系数变换都包含在 pull 中。
structure Pull (M : Probe.{u} I) (N : Probe.{u} J) where
  k : ∀ p, M.K p ⟶ N.K p
  b : (∀ j, V (N.L j) → Co) →+ ∀ i, V (M.L i) → Co
  comm : ∀ a, b (N.db a) = M.db (pullB (M := M) (N := N) k a)
  pres : ∀ x : N.Raw, ∀ i, Shift (baseZ _ 0)
    (M.dz (pullZ (M := M) (N := N) k x.z) i) (b x.b i)

namespace Pull
def raw (f : Pull M N) (x : N.Raw) : M.Raw :=
  ⟨pullZ (M := M) (N := N) f.k x.z, f.b x.b, f.pres x⟩

def run (f : Pull M N) : N.Cl → M.Cl :=
  Quotient.map f.raw (by
    rintro x y ⟨a,h,e⟩
    refine ⟨pullB (M := M) (N := N) f.k a, fun p => (h p).pre (f.k p), ?_⟩
    change f.b y.b = f.b x.b + _
    rw [e,map_add,f.comm])

lemma bij {N : Probe.{u} I} (f : Pull M N) (l : ∀ i, M.L i ⟶ N.L i)
    (hk : ∀ p, IsWeakEquiv (f.k p)) (hl : ∀ i, IsWeakEquiv (l i))
    (hb : ∀ a i x, f.b a i x = a i ((l i).app _ x))
    (hz : ∀ z i, M.dz (pullZ (M := M) (N := N) f.k z) i = l i ≫ N.dz z i) :
    Function.Bijective f.run := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
    intro he
    obtain ⟨a,h,e⟩ : Rel (f.raw x) (f.raw y) := Quotient.exact he
    choose a' ha' using fun p => (lift_shift (hk p) (c := x.z p) (d := y.z p) (h p)).exists
    have sh := fun p => (ha' p).1
    refine Quotient.sound (show Rel x y from ⟨a', sh, ?_⟩)
    funext i
    have h₁ := y.ok i
    have h₂ := (x.ok i).trans (N.act sh i)
    have h₃ := h₁.pre (l i)
    apply (lift_shift (hl i) h₃).unique ⟨h₁, fun _ => rfl⟩
    refine ⟨h₂, fun t => ?_⟩
    have eq : pullB (M := M) (N := N) f.k a' = a := funext fun p => funext (ha' p).2
    change f.b y.b = f.b x.b + M.db a at e
    rw [← eq, ← f.comm, ← map_add] at e
    exact (hb _ i t).symm.trans ((congrFun (congrFun e.symm i) t).trans (hb _ i t))
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
    choose z h using fun p => (hk p (test ℤ)).1 (x.z p)
    choose a ha using fun p => step_shift (h p)
    have hh := M.act (c := pullZ (M := M) (N := N) f.k z) (d := x.z) (a := a) ha
    have hlift (i : I) : ∃ b, Shift (baseZ _ 0) (N.dz z i) b ∧
        ∀ t, b ((l i).app _ t) = (x.b i + -(M.db a i)) t := by
      have h' := (x.ok i).trans (hh i).symm
      rw [hz] at h'
      exact (lift_shift (hl i) (c := baseZ _ 0) (d := N.dz z i) h').exists
    choose b hb' using hlift
    let y : N.Raw := ⟨z,b,fun i => (hb' i).1⟩
    refine ⟨cls y, Quotient.sound (show Rel (f.raw y) x from ⟨a, ha, ?_⟩)⟩
    change x.b = f.b b + M.db a
    funext i t
    simp only [Pi.add_apply,hb,(hb' i).2,Pi.neg_apply]
    abel
end Pull
end Probe
end Cocycles

-- 单点紧化上最终常值的函数环
section Space
variable (F : Type u) [Field F]

def ringE : Subring (Pts → F) where
  carrier := {f | ∀ᶠ i in cofinite, f (some i) = f none}
  one_mem' := by simp only [Set.mem_ofPred_eq]; exact Eventually.of_forall fun _ => rfl
  zero_mem' := by simp only [Set.mem_ofPred_eq]; exact Eventually.of_forall fun _ => rfl
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at *
    exact (hf.and hg).mono fun i h => congrArg₂ (· + ·) h.1 h.2
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at *
    exact (hf.and hg).mono fun i h => congrArg₂ (· * ·) h.1 h.2
  neg_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq] at *
    exact hf.mono fun i h => congrArg Neg.neg h

abbrev Base := Spec (.of ↥(ringE F))
abbrev Pt := Spec (.of F)

def ev (p : Pts) : ringE F →+* F := (Pi.evalRingHom _ p).comp (ringE F).subtype
def point (p : Pts) : Pt F ⟶ Base F := Spec.map (CommRingCat.ofHom (ev F p))
def pt (p : Pts) : Base F := point F p default

lemma pt_iff (p : Pts) (r : ringE F) :
    r ∈ (pt F p : PrimeSpectrum ↥(ringE F)).asIdeal ↔ r.val p = 0 := by
  unfold pt
  rw [show (default : Pt F) = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
  change r.val p ∈ (⊥ : PrimeSpectrum F).asIdeal ↔ _
  rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]

def spike (i : Grid) : ringE F :=
  ⟨fun p => if p = some i then 1 else 0, (eventually_cofinite_ne i).mono fun j h => by simp [h]⟩

lemma pt_inj : Function.Injective (pt F) := by
  have h (p : Pts) (i : Grid) (he : pt F p = pt F (some i)) : p = some i := by
    by_contra hn
    have hh := (pt_iff F p (spike F i)).mpr (by simp [spike, hn])
    rw [he, pt_iff] at hh
    simp [spike] at hh
  rintro (p|p) (q|q) e
  · rfl
  · exact h _ _ e
  · exact (h _ _ e.symm).symm
  · exact h _ _ e

lemma pt_surj : Function.Surjective (pt F) := by
  intro x
  change PrimeSpectrum ↥(ringE F) at x
  have ex (p : Pts) (h : ∀ r : ringE F, r.val p = 0 → r ∈ x.asIdeal) : pt F p = x := by
    apply PrimeSpectrum.ext
    apply le_antisymm
    · exact fun r hr => h _ ((pt_iff _ _ _).mp hr)
    intro r hr
    apply (pt_iff _ _ _).mpr
    by_contra hn
    let c : ringE F := ⟨fun _ => (r.val p)⁻¹, by change ∀ᶠ _ : Grid in cofinite, (r.val p)⁻¹ = (r.val p)⁻¹; exact Eventually.of_forall fun _ => rfl⟩
    have ht := h (1 - c * r) (by change (1 : F) - (r.val p)⁻¹ * r.val p = 0; simp [hn])
    exact x.isPrime.one_notMem (by simpa using x.asIdeal.add_mem ht (x.asIdeal.mul_mem_left c hr))
  by_cases he : ∃ i, spike F i ∉ x.asIdeal
  · obtain ⟨i,hi⟩ := he
    refine ⟨some i, ex _ fun r hr => (x.isPrime.mem_or_mem ?_).resolve_left hi⟩
    have : spike F i * r = 0 := by
      apply Subtype.ext; funext p
      change (if p = some i then 1 else 0) * r.val p = 0
      split <;> simp_all
    rw [this]
    exact x.asIdeal.zero_mem
  push Not at he
  refine ⟨none, ex _ fun r hr => ?_⟩
  have hf : {i | ¬r.val (some i) = r.val none}.Finite := eventually_cofinite.mp r.property
  suffices h : ∀ (s : Set Grid), s.Finite → ∀ a : ringE F, a.val none = 0 →
      (∀ i, i ∉ s → a.val (some i) = 0) → a ∈ x.asIdeal from
    h _ hf r hr (fun i hi => (not_not.mp hi).trans hr)
  intro s hs
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    intro a ha hi
    have e : a = 0 := by
      apply Subtype.ext; funext p
      cases p with
      | none => exact ha
      | some i => exact hi i (by simp)
    rw [e]; exact x.asIdeal.zero_mem
  | @insert i s _ _ ih =>
    intro a ha hi
    have h := ih (a - a * spike F i)
    have g : a - a * spike F i ∈ x.asIdeal := by
      apply h
      · change a.val none - a.val none * _ = 0
        simp [ha]
      intro j hj
      change a.val (some j) - a.val (some j) * (spike F i).val _ = 0
      by_cases hji : j = i
      · simp [spike,hji]
      · rw [hi j (by simp [hji,hj])]; simp
    simpa using x.asIdeal.add_mem g (x.asIdeal.mul_mem_left a (he i))

lemma open_point (i : Grid) : IsOpen ({pt F (some i)} : Set (Base F)) := by
  have he : ({pt F (some i)} : Set (Base F)) = (PrimeSpectrum.basicOpen (spike F i)).carrier := by
    ext x
    obtain ⟨p,rfl⟩ := pt_surj F x
    change _ ↔ pt F p ∈ PrimeSpectrum.basicOpen (spike F i)
    erw [Set.mem_singleton_iff, (pt_inj F).eq_iff, PrimeSpectrum.mem_basicOpen,
      pt_iff]
    by_cases hp : p = some i <;> simp [spike,hp]
  rw [he]
  exact (PrimeSpectrum.basicOpen _).isOpen

lemma closed_point (p : Pts) : IsClosed ({pt F p} : Set (Base F)) := by
  cases p with
  | none =>
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨p|i,rfl⟩ := pt_surj F x
    · exact (hx rfl).elim
    exact ⟨_,Set.singleton_subset_iff.mpr hx,open_point F i,rfl⟩
  | some i =>
    have he : ({pt F (some i)} : Set (Base F))ᶜ =
        (PrimeSpectrum.basicOpen (1 - spike F i)).carrier := by
      ext x
      obtain ⟨p,rfl⟩ := pt_surj F x
      change _ ↔ pt F p ∈ PrimeSpectrum.basicOpen (1 - spike F i)
      erw [Set.mem_compl_iff, Set.mem_singleton_iff, (pt_inj F).eq_iff,
        PrimeSpectrum.mem_basicOpen, pt_iff]
      change _ ↔ ¬ (1 : F) - (spike F i).val p = 0
      by_cases hp : p = some i <;> simp [spike,hp]
    rw [← isOpen_compl_iff,he]
    exact (PrimeSpectrum.basicOpen _).isOpen

lemma tend_pt : Tendsto (fun i => pt F (some i)) cofinite (𝓝 (pt F none)) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨_, ⟨r,rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hs
  change pt F none ∈ PrimeSpectrum.basicOpen r at hr
  erw [PrimeSpectrum.mem_basicOpen, pt_iff] at hr
  exact Eventually.mono r.property fun i h => hsub ((PrimeSpectrum.mem_basicOpen _ _).mpr
    (fun h' => hr (h.symm.trans ((pt_iff _ _ _).mp h'))))
end Space

section Branches

inductive Br
| row (n : ℕ)
| graph (f : ℕ → ℕ)

def ix : Br → Grid → Grid
| .row n, a => (n, Nat.pairEquiv a)
| .graph f, a => (Nat.pairEquiv a, f (Nat.pairEquiv a))

lemma ix_inj (b : Br) : Function.Injective (ix b) := by
  cases b with
  | row n => exact fun a a' e => Nat.pairEquiv.injective (congrArg Prod.snd e)
  | graph f => exact fun a a' e => Nat.pairEquiv.injective (congrArg Prod.fst e)

lemma hits (i : Grid) : i ∈ Set.range (ix (.row i.1)) :=
  ⟨Nat.pairEquiv.symm i.2, by simp only [ix, Equiv.apply_symm_apply]⟩

lemma tall (s : Set Grid) (hs : ∀ b, (s ∩ Set.range (ix b)).Finite) : s.Finite := by
  classical
  let t := Prod.fst '' s
  choose f hf using (show ∀ n : ℕ, ∃ m, n ∈ t → (n,m) ∈ s from by
    intro n
    by_cases h : n ∈ t
    · obtain ⟨⟨k,m⟩,h',rfl⟩ := h
      exact ⟨m, fun _ => h'⟩
    · exact ⟨0, fun hh => (h hh).elim⟩)
  have ht : t.Finite := ((hs (.graph f)).image Prod.fst).subset (by
    intro n hn
    exact ⟨(n,f n),⟨hf n hn, Nat.pairEquiv.symm n, by simp only [ix, Equiv.apply_symm_apply]⟩,rfl⟩)
  exact (ht.biUnion (fun n _ => hs (.row n))).subset (fun i hi =>
    Set.mem_biUnion ⟨i,hi,rfl⟩ ⟨hi,hits i⟩)

def ixP (b : Br) : Pts → Pts := Option.map (ix b)

lemma ixP_inj (b : Br) : Function.Injective (ixP b) := by
  rintro (_|i) (_|j) h <;> simp [ixP, (ix_inj b).eq_iff] at *; exact h

variable (F : Type u) [Field F]

def restrictE (b : Br) : ringE F →+* ringE F where
  toFun r := ⟨r.val ∘ ixP b, (ix_inj b).tendsto_cofinite.eventually r.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def arm (b : Br) : Base F ⟶ Base F := Spec.map (CommRingCat.ofHom (restrictE F b))

instance arm_closed (b : Br) : IsClosedImmersion (arm F b) := by
  apply IsClosedImmersion.spec_of_surjective
  intro r
  let f := Function.extend (ixP b) r.val (fun _ => r.val none)
  have he (p) : f (ixP b p) = r.val p := (ixP_inj b).extend_apply _ _ _
  have hf : f ∈ ringE F := by
    change ∀ᶠ i in cofinite, f (some i) = f none
    apply eventually_cofinite.mpr
    apply ((eventually_cofinite.mp r.property).image (ix b)).subset
    intro i hi
    change ¬f (some i) = f (ixP b none) at hi
    rw [he] at hi
    by_cases h : ∃ p, ixP b p = some i
    · obtain ⟨_|j,hj⟩ := h
      · contradiction
      rw [← hj,he] at hi
      exact ⟨j,hi,Option.some.inj hj⟩
    · exact (hi (by simp [f,h])).elim
  exact ⟨⟨f,hf⟩,Subtype.ext (funext he)⟩

lemma point_arm (b : Br) (p : Pts) : point F p ≫ arm F b = point F (ixP b p) := by
  unfold point arm
  rw [← Spec.map_comp]
  rfl

lemma arm_pt (b : Br) (p : Pts) : arm F b (pt F p) = pt F (ixP b p) := by
  unfold pt
  rw [← Scheme.Hom.comp_apply,point_arm]

def cover : (∐ fun _ : Br => Base F) ⟶ Base F := Sigma.desc (arm F)
lemma ιcover (b : Br) : Sigma.ι (fun _ : Br => Base F) b ≫ cover F = arm F b :=
  Sigma.ι_desc _ _

lemma covered (y : Base F) : ∃ b : Br, y ∈ Set.range (arm F b) := by
  obtain ⟨_|i,rfl⟩ := pt_surj F y
  · exact ⟨.row 0, pt F none, arm_pt _ _ _⟩
  obtain ⟨j,hj⟩ := hits i
  exact ⟨.row i.1, pt F (some j), by rw [arm_pt]; simp [ixP,hj]⟩

lemma finite_away (s : Set (Base F)) (hs : IsCompact s) (h : pt F none ∉ s) : s.Finite := by
  apply hs.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  obtain ⟨_|i,rfl⟩ := pt_surj F y
  · exact (h hy).elim
  exact ⟨_,open_point F i, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hy)⟩

lemma reflect_closed {T : Scheme.{u}} (g : T ⟶ Base F) (s : Set T)
    (h : ∀ b, IsClosed (s ∩ (g ⁻¹' Set.range (arm F b)))) : IsClosed s := by
  have hc (p : Pts) : IsClosed (s ∩ (g ⁻¹' {pt F p})) := by
    obtain ⟨b,hb⟩ := covered F (pt F p)
    rw [← Set.inter_eq_right.mpr (Set.preimage_mono (f := g) (Set.singleton_subset_iff.mpr hb)),
      ← Set.inter_assoc]
    exact (h b).inter ((closed_point F p).preimage g.continuous)
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : x ∈ (s ∩ (g ⁻¹' {pt F none}))ᶜ := fun h => hx h.1
  obtain ⟨_,⟨U,hU,rfl⟩,hxU,hsub⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open hx' (hc none).isOpen_compl
  have hk : IsCompact (U : Set T) := IsAffineOpen.isCompact hU
  let z : Set Grid := {i | pt F (some i) ∈ g '' ((U : Set T) ∩ s)}
  have hz : z.Finite := by
    apply tall
    intro b
    let w := g '' ((U : Set T) ∩ (s ∩ g ⁻¹' Set.range (arm F b)))
    have hw : w.Finite := finite_away F _ ((hk.inter_right (h b)).image g.continuous)
      (by rintro ⟨x,⟨u,v,_⟩,e⟩; exact hsub u ⟨v,e⟩)
    apply (hw.preimage ((pt_inj F).comp (Option.some_injective _)).injOn).subset
    rintro i ⟨⟨x,⟨hx,hs⟩,he⟩,j,rfl⟩
    exact ⟨x,⟨hx,hs,pt F (some j),by rw [arm_pt,he]; rfl⟩,he⟩
  have hc' := hz.isClosed_biUnion (fun i _ => hc (some i))
  refine ⟨_, ?_, U.isOpen.inter hc'.isOpen_compl, hxU, ?_⟩
  · rintro y ⟨hy,hn⟩ hs
    obtain ⟨_|i,e⟩ := pt_surj F (g y)
    · exact hsub hy ⟨hs,e.symm⟩
    have hi : i ∈ z := ⟨y,⟨hy,hs⟩,e.symm⟩
    exact hn (Set.mem_biUnion hi ⟨hs,e.symm⟩)
  · intro h'
    simp only [Set.mem_iUnion] at h'
    obtain ⟨i,_,hi⟩ := h'
    exact hx hi.1

lemma univ : univSubmersive (cover F) := by
  intro W T a g q h
  let l (b : Br) : pullback g (arm F b) ⟶ W :=
    h.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Sigma.ι (fun _ : Br => Base F) b)
      (by rw [Category.assoc,ιcover,pullback.condition])
  have el (b : Br) : l b ≫ q = pullback.fst g (arm F b) := by simp [l]
  change IsQuotientMap (⇑q)
  rw [isQuotientMap_iff_isClosed]
  constructor
  · intro y
    obtain ⟨b,z,hz⟩ := covered F (g y)
    obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
    exact ⟨l b w,by rw [← Scheme.Hom.comp_apply,el,hw]⟩
  intro s
  refine ⟨fun hs => hs.preimage q.continuous, fun hs => reflect_closed F g s fun b => ?_⟩
  have H := hs.preimage (l b).continuous
  rw [← Set.preimage_comp, show q ∘ (l b) = ⇑(pullback.fst g (arm F b)) by
    funext w; rw [Function.comp_apply,← Scheme.Hom.comp_apply,el]] at H
  have HH := (pullback.fst g (arm F b)).isClosedMap _ H
  rwa [Set.image_preimage_eq_inter_range, Scheme.Pullback.range_fst] at HH

end Branches

-- 带标记的 étale 邻域中可以提升趋向无穷远点的序列。提升在余有限集上唯一。
section Lifts
variable {F : Type u} [Field F] [IsSepClosed F]

instance point_closed (p : Pts) : IsClosedImmersion (point F p) := by
  apply IsClosedImmersion.spec_of_surjective
  intro x
  refine ⟨⟨fun _ => x, ?_⟩,rfl⟩
  change ∀ᶠ _ : Grid in cofinite, x = x
  exact Eventually.of_forall fun _ => rfl

omit [IsSepClosed F] in
lemma factor_closed {T : Scheme.{u}} {K : Type u} [Field K]
    (x : Pt F ⟶ T) [IsClosedImmersion x] (y : Pt K ⟶ T)
    (h : y default = x default) : ∃ a, a ≫ x = y := by
  have hs : Surjective (pullback.fst y x) := by
    constructor
    intro z
    change z ∈ Set.range (pullback.fst y x)
    rw [Scheme.Pullback.range_fst]
    exact ⟨default,by rw [Subsingleton.elim z default, h]⟩
  have hi := isIso_of_isClosedImmersion_of_surjective (pullback.fst y x)
  exact ⟨inv (pullback.fst y x) ≫ pullback.snd _ _, by
    rw [Category.assoc,← pullback.condition,IsIso.inv_hom_id_assoc]⟩

lemma near_injective {T : Scheme.{u}} [IsAffine T] (g : T ⟶ Base F) [Etale g]
    (x : Pt F ⟶ T) (hx : x ≫ g = point F none)
    (hs : ∀ y, g y = pt F none → y = x default) :
    ∀ᶠ i in cofinite, ∀ a b : Pt F ⟶ T, a ≫ g = point F (some i) →
      b ≫ g = point F (some i) → a = b := by
  have : IsClosedImmersion (x ≫ g) := by rw [hx]; infer_instance
  have : IsClosedImmersion x := IsClosedImmersion.of_comp x g
  let W := pullback g g
  let p := pullback.fst g g
  let q := pullback.snd g g
  let d := pullback.diagonal g
  let s : Set (Base F) := (p ≫ g) '' (Set.range d)ᶜ
  have hn : pt F none ∉ s := by
    rintro ⟨z,hz,e⟩
    have e' : (q ≫ g) z = pt F none := by rw [← pullback.condition]; exact e
    let w := W.fromSpecResidueField z
    obtain ⟨a,ha⟩ := factor_closed x (w ≫ p)
      (by exact (congrArg p (Scheme.fromSpecResidueField_apply z _)).trans (hs _ e))
    obtain ⟨b,hb⟩ := factor_closed x (w ≫ q)
      (by exact (congrArg q (Scheme.fromSpecResidueField_apply z _)).trans (hs _ e'))
    have he : a = b := by
      have hw : (w ≫ p) ≫ g = (w ≫ q) ≫ g :=
        (Category.assoc w p g).trans ((congrArg (w ≫ ·) (pullback.condition (f := g) (g := g))).trans
          (Category.assoc w q g).symm)
      erw [← cancel_mono (x ≫ g),← Category.assoc,← Category.assoc,ha,hb]
      exact hw
    have hw : (w ≫ p) ≫ d = w := by
      apply pullback.hom_ext
      · simp [d,p]
      · erw [Category.assoc, pullback.diagonal_snd, Category.comp_id, ← ha, he, hb]
        rfl
    apply hz
    let z' := (default : Spec (W.residueField z))
    exact ⟨(w ≫ p) z',by rw [← Scheme.Hom.comp_apply, hw, Scheme.fromSpecResidueField_apply]⟩
  have hf := finite_away F s ((d.isOpenEmbedding.isOpen_range.isClosed_compl.isCompact).image
    (p ≫ g).continuous) hn
  have ht : ∀ᶠ i in cofinite, pt F (some i) ∉ s :=
    (hf.preimage ((pt_inj F).comp (Option.some_injective _)).injOn).compl_mem_cofinite
  filter_upwards [ht] with i hi a b ha hb
  let r := pullback.lift a b (ha.trans hb.symm)
  have hr : Set.range r ⊆ Set.range d := by
    rintro _ ⟨z,rfl⟩
    by_contra hz
    apply hi
    exact ⟨_,hz,by rw [← Scheme.Hom.comp_apply,← Category.assoc,pullback.lift_fst,ha,
      Subsingleton.elim z default]; rfl⟩
  let t := IsOpenImmersion.lift d r hr
  have h : t ≫ d = r := IsOpenImmersion.lift_fac d r hr
  exact (show t = a by
    exact (by simpa [d,p] using congrArg (· ≫ p) h : t = r ≫ p).trans (pullback.lift_fst _ _ _)).symm.trans (by
      exact (by simpa [d,q] using congrArg (· ≫ q) h : t = r ≫ q).trans (pullback.lift_snd _ _ _))

structure LiftSeq {T : Scheme.{u}} (g : T ⟶ Base F) (x : Pt F ⟶ T) where
  val : Grid → (Pt F ⟶ T)
  fac : ∀ᶠ i in cofinite, val i ≫ g = point F (some i)
  tend : Tendsto (fun i => val i default) cofinite (𝓝 (x default))

omit [IsSepClosed F] in
lemma small_aff {T : Scheme.{u}} (g : T ⟶ Base F) [Etale g]
    (x : Pt F ⟶ T) (hx : x ≫ g = point F none) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ T), IsOpenImmersion j ∧
      Set.range x ⊆ Set.range j ∧ ∀ y, (j ≫ g) y = pt F none → j y = x default := by
  let a := x default
  have he : g a = pt F none := by unfold a pt; rw [← Scheme.Hom.comp_apply,hx]
  let p := pullback.fst (point F none) g
  let q := pullback.snd (point F none) g
  let r := pullback.lift q (p ≫ x) (by rw [Category.assoc,hx,pullback.condition])
  let d := pullback.diagonal g
  let t := pullback.lift (𝟙 (Pt F)) x (by rw [hx,Category.id_comp])
  have et : t ≫ r = x ≫ d := by
    apply pullback.hom_ext
    · erw [Category.assoc,pullback.lift_fst,Category.assoc,pullback.diagonal_fst,
        Category.comp_id,pullback.lift_snd]
    · erw [Category.assoc,pullback.lift_snd,Category.assoc,pullback.diagonal_snd,
        Category.comp_id,← Category.assoc,pullback.lift_fst,Category.id_comp]
  have ho : IsOpen (r ⁻¹' Set.range d) :=
    d.isOpenEmbedding.isOpen_range.preimage r.continuous
  obtain ⟨U,hU,e⟩ := q.isClosedEmbedding.isInducing.isOpen_iff.mp ho
  have ha : a ∈ U := by
    have ht : t default ∈ q ⁻¹' U := by
      rw [e]
      exact ⟨a,congrArg (fun f => f default) et.symm⟩
    change q (t default) ∈ U at ht
    rw [← Scheme.Hom.comp_apply,pullback.lift_snd] at ht
    exact ht
  obtain ⟨R,j,hj,hmem,hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⟨U,hU⟩) (x := a) ha
  refine ⟨R,j,hj,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z default]
    exact hmem
  intro y hy
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := point F none)
    (g := g) default (j y) hy.symm
  have hw : z ∈ q ⁻¹' U := hsub ⟨y,hz.symm⟩
  rw [e] at hw
  obtain ⟨w,hw⟩ := hw
  have h1 := congrArg (pullback.fst g g) hw
  have h2 := congrArg (pullback.snd g g) hw
  change pullback.fst g g (d w) = pullback.fst g g (r z) at h1
  change pullback.snd g g (d w) = pullback.snd g g (r z) at h2
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.diagonal_fst,pullback.lift_fst] at h1
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.diagonal_snd,pullback.lift_snd,
    Scheme.Hom.comp_apply,Subsingleton.elim (p z) default] at h2
  exact hz.symm.trans (h1.symm.trans h2)

def seqOf {T : Scheme.{u}} (g : T ⟶ Base F) [Etale g]
    (x : Pt F ⟶ T) (hx : x ≫ g = point F none) : LiftSeq g x := by
  classical
  apply Classical.choice
  obtain ⟨R,j,hj,hmem,hs⟩ := small_aff g x hx
  let y := IsOpenImmersion.lift j x hmem
  have hy : y ≫ j = x := IsOpenImmersion.lift_fac _ _ _
  let f := j ≫ g
  have he : f (y default) = pt F none := by
    unfold f pt
    rw [← Scheme.Hom.comp_apply,← Category.assoc,hy,hx]
  have ho := f.isOpenMap.isOpen_range
  have hm := (tend_pt F).eventually (ho.eventually_mem (show pt F none ∈ Set.range f from ⟨_,he⟩))
  let a : Grid → (Pt F ⟶ Spec R) := fun i => if h : ∃ u : Pt F ⟶ Spec R,
      u ≫ f = point F (some i) then h.choose else y
  have ha : ∀ᶠ i in cofinite, a i ≫ f = point F (some i) := by
    filter_upwards [hm] with i hi
    obtain ⟨w,hw⟩ := hi
    obtain ⟨u,hu,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (point F (some i)) w hw
    unfold a
    rw [dif_pos (show ∃ u, u ≫ f = point F (some i) from ⟨u,hu⟩)]
    exact (show ∃ u, u ≫ f = point F (some i) from ⟨u,hu⟩).choose_spec
  refine ⟨⟨fun i => a i ≫ j, ha.mono (fun i h => (Category.assoc _ _ _).trans h),?_⟩⟩
  apply tendsto_nhds.mpr
  intro U hU hxU
  have hh := finite_away F _ (((hU.preimage j.continuous).isClosed_compl.isCompact).image
      f.continuous) (by rintro ⟨w,hw,hw'⟩; apply hw; change j w ∈ U; rwa [hs w hw'])
  have ht := hh.preimage ((pt_inj F).comp (Option.some_injective _)).injOn
  filter_upwards [ha,ht.compl_mem_cofinite] with i hi hn
  by_contra h
  exact hn ⟨a i default,h,by rw [← Scheme.Hom.comp_apply,hi]; rfl⟩

lemma seq_unique {T : Scheme.{u}} (g : T ⟶ Base F) [Etale g]
    (x : Pt F ⟶ T) (hx : x ≫ g = point F none)
    (e : Grid → Grid) (he : Function.Injective e)
    (a b : Grid → (Pt F ⟶ T))
    (ha : Tendsto (fun i => a i default) cofinite (𝓝 (x default)))
    (hb : Tendsto (fun i => b i default) cofinite (𝓝 (x default)))
    (fa : ∀ᶠ i in cofinite, a i ≫ g = point F (some (e i)))
    (fb : ∀ᶠ i in cofinite, b i ≫ g = point F (some (e i))) :
    a =ᶠ[cofinite] b := by
  obtain ⟨R,j,hj,hmem,hs⟩ := small_aff g x hx
  let y := IsOpenImmersion.lift j x hmem
  have hy : y ≫ j = x := IsOpenImmersion.lift_fac _ _ _
  have hh := near_injective (j ≫ g) y (by rw [← Category.assoc,hy,hx]) (by
    intro w hw
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hy]
    exact hs w hw)
  have hn := j.isOpenEmbedding.isOpen_range.mem_nhds (hmem ⟨default,rfl⟩)
  filter_upwards [ha hn, hb hn, fa, fb, he.tendsto_cofinite.eventually hh] with i hi hi' h h' hi''
  have sa : Set.range (a i) ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩; rw [Subsingleton.elim p default]; exact hi
  have sb : Set.range (b i) ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩; rw [Subsingleton.elim p default]; exact hi'
  have h0 := hi'' (IsOpenImmersion.lift _ _ sa) (IsOpenImmersion.lift _ _ sb)
    (by rw [IsOpenImmersion.lift_fac_assoc,h]) (by rw [IsOpenImmersion.lift_fac_assoc,h'])
  exact (IsOpenImmersion.lift_fac _ _ sa).symm.trans ((congrArg (· ≫ j) h0).trans
    (IsOpenImmersion.lift_fac _ _ sb))

end Lifts

section Fib
variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{u}) (P : Cᵒᵖ ⥤ SSet.{u+1})

abbrev Fib := Φ.presheafFiber.obj P
abbrev into (U : C) (x : Φ.fiber.obj U) := Φ.toPresheafFiber U x P

lemma represent (n : D) (a : (Fib Φ P).obj n) :
    ∃ U x, ∃ z : (P.obj (op U)).obj n, (into Φ P U x).app n z = a := by
  let E := SSet.evaluation.{u+1}.obj n
  let e := (Φ.presheafFiberCompIso E).app P
  obtain ⟨U,x,z,hz⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := P ⋙ E) (e.inv a)
  refine ⟨U,x,z,?_⟩
  change E.map (into Φ P U x) z = a
  rw [← Φ.toPresheafFiber_presheafFiberCompIso_hom_app E U x P, types_comp_apply, hz]
  exact ConcreteCategory.congr_hom e.inv_hom_id a

variable {B : Type (u+1)} {n : D}
  (f : ∀ U, Φ.fiber.obj U → (P.obj (op U)).obj n → B)
  (hf : ∀ ⦃U W⦄ (a : U ⟶ W) (x : Φ.fiber.obj U) z,
    f U x ((P.map a.op).app n z) = f W (Φ.fiber.map a x) z)

include hf in
def descend : (Fib Φ P).obj n → B :=
  fun y => Φ.presheafFiberDesc (P := P ⋙ SSet.evaluation.{u+1}.obj n) (T := B)
    (fun U x => ↾(f U x)) (fun ⦃_ _⦄ a x => ConcreteCategory.hom_ext _ _ (hf a x))
    (((Φ.presheafFiberCompIso (SSet.evaluation.{u+1}.obj n)).app P).inv y)

lemma descend_comp (U : C) (x : Φ.fiber.obj U) (z : (P.obj (op U)).obj n) :
    descend Φ P f hf ((into Φ P U x).app n z) = f U x z := by
  let E := SSet.evaluation.{u+1}.obj n
  let e := (Φ.presheafFiberCompIso E).app P
  have h : e.inv ((into Φ P U x).app n z) = Φ.toPresheafFiber U x (P ⋙ E) z := by
    change e.inv (E.map (into Φ P U x) z) = _
    rw [← Φ.toPresheafFiber_presheafFiberCompIso_hom_app E U x P,types_comp_apply]
    exact ConcreteCategory.congr_hom e.hom_inv_id _
  unfold descend
  rw [h]
  exact ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberDesc
    (P := P ⋙ E) (T := B) (fun U x => ↾(f U x))
      (fun ⦃_ _⦄ a x => ConcreteCategory.hom_ext _ _ (hf a x)) U x) z

lemma into_w {U W : C} (a : U ⟶ W) (x : Φ.fiber.obj U) (z : (P.obj (op W)).obj n) :
    (into Φ P U x).app n ((P.map a.op).app n z) =
      (into Φ P W (Φ.fiber.map a x)).app n z :=
  by
    have h := NatTrans.congr_app (Φ.toPresheafFiber_w a x P) n
    exact ConcreteCategory.congr_hom h z

end Fib

variable {X Y : SSet.{u}}

lemma htRefl {f g : X ⟶ Y} (e : f = g) : Nonempty (SSet.Homotopy f g) := by
  subst g; exact ⟨SSet.RelativeMorphism.Homotopy.ofEq rfl⟩

lemma htPre {T : SSet.{u}} {f g : X ⟶ Y} (h : Nonempty (SSet.Homotopy f g))
    (a : T ⟶ X) : Nonempty (SSet.Homotopy (a ≫ f) (a ≫ g)) := by
  obtain ⟨H⟩ := h
  refine ⟨{ h := a ▷ _ ≫ H.h, h₀ := ?_, h₁ := ?_, rel := by ext n ⟨⟨x,h⟩,t⟩; exact h.elim }⟩
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀]; rfl
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁]; rfl

lemma weak_iso (f : X ⟶ Y) [IsIso f] : IsWeakEquiv f := by
  intro K _
  refine ⟨fun a => ⟨inv f ≫ a, htRefl (by simp)⟩, fun a b h => ?_⟩
  simpa using htPre h (inv f)

lemma weak_sq {X' Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') [IsIso a] [IsIso b] (w : a ≫ g = f ≫ b)
    (h : IsWeakEquiv g) : IsWeakEquiv f := by
  intro K _
  constructor
  · intro j
    obtain ⟨k,hk⟩ := (h K).1 (inv a ≫ j)
    refine ⟨b ≫ k,?_⟩
    simpa [← Category.assoc,w] using htPre hk a
  · intro j k hj
    have e : g ≫ inv b = inv a ≫ f := by rw [← cancel_epi a,← Category.assoc,w]; simp
    have h' := (h K).2 (inv b ≫ j) (inv b ≫ k) (by
      rw [← Category.assoc,e,← Category.assoc g, e,Category.assoc,Category.assoc]
      exact htPre hj (inv a))
    simpa using htPre h' b

section Obj
variable {Y₀ : Scheme.{u}} {R : Sieve Y₀}

abbrev ObjR {T : Scheme.{u}} {g : T ⟶ Y₀} (hg : R g) : R.arrows.category :=
  ⟨Over.mk g,hg⟩
abbrev At (G : SPre R) (T : R.arrows.category) := G.obj (op T)

def arr {U V : R.arrows.category} (a : U.obj.left ⟶ V.obj.left)
    (e : a ≫ V.obj.hom = U.obj.hom) : U ⟶ V :=
  ObjectProperty.homMk (Over.homMk a e)

lemma arr_ext {U V : R.arrows.category} {a b : U ⟶ V} (e : a.hom.left = b.hom.left) :
    a = b := by
  apply ObjectProperty.hom_ext
  exact Over.OverMorphism.ext e

variable {F : Type u} [Field F] [IsSepClosed F] {p : Pt F ⟶ Y₀} (hp : R p)

abbrev evLeg (G : SPre R) : At G (ObjR hp) ⟶ (stalk R (ObjR hp) (𝟙 (Pt F))).obj G :=
  (Scheme.pointSmallEtale (𝟙 (Pt F))).toPresheafFiber (Scheme.Etale.mk (𝟙 (Pt F)))
    (Over.homMk (𝟙 _) (by simp)) ((etaleOver R (ObjR hp)).op ⋙ G)

instance evLeg_iso (G : SPre R) : IsIso (evLeg hp G) := by
  let T := ObjR hp
  let Φ := Scheme.pointSmallEtale (𝟙 (Pt F))
  let E := (etaleOver R T).op ⋙ G
  let U := Scheme.Etale.mk (𝟙 (Pt F))
  let x : Φ.fiber.obj U := Over.homMk (𝟙 _) (Category.id_comp _)
  let l (V : (Pt F).Etale) (v : Φ.fiber.obj V) : U ⟶ V :=
    MorphismProperty.Over.homMk v.left (Over.w v) (by trivial)
  let k := Φ.presheafFiberDesc (P := E) (T := E.obj (op U))
    (fun V v => E.map (l V v).op) (by
      intro V W f v
      rw [← CategoryTheory.Functor.map_comp, ← op_comp]
      have e : l V v ≫ f = l W (Φ.fiber.map f v) := by apply MorphismProperty.Over.Hom.ext; rfl
      rw [e])
  refine ⟨⟨k, ?_, ?_⟩⟩
  · change Φ.toPresheafFiber U x E ≫ k = 𝟙 (E.obj _)
    have e : l U x = 𝟙 U := by apply MorphismProperty.Over.Hom.ext; rfl
    unfold k
    rw [Φ.toPresheafFiber_presheafFiberDesc _ _,e,op_id,CategoryTheory.Functor.map_id]
  · change k ≫ Φ.toPresheafFiber U x E = 𝟙 (Φ.presheafFiber.obj E)
    apply Φ.presheafFiber_hom_ext
    intro V v
    unfold k
    rw [Φ.toPresheafFiber_presheafFiberDesc_assoc _ _,Φ.toPresheafFiber_w,Category.comp_id]
    have e : Φ.fiber.map (l V v) x = v := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    rw [e]

lemma point_weak {G H : SPre R} (f : G ⟶ H) (hf : localEquiv R f) :
    IsWeakEquiv (f.app (op (ObjR hp))) :=
  weak_sq (evLeg hp G) (evLeg hp H)
    ((Scheme.pointSmallEtale (𝟙 (Pt F))).toPresheafFiber_naturality
      (Functor.whiskerLeft (etaleOver R (ObjR hp)).op f) (Scheme.Etale.mk (𝟙 _))
        (Over.homMk (𝟙 _) (by simp))) (hf (ObjR hp) F (𝟙 (Pt F)))
end Obj

section Charts
variable {F : Type u} [Field F] [IsSepClosed F] {R : Sieve (Base F)}
abbrev Points (R : Sieve (Base F)) := ∀ p, R (point F p)

structure Chart (R : Sieve (Base F)) where
  r : Base F ⟶ Base F
  hr : R r
  e : Grid → Grid
  inj : Function.Injective e
  law : ∀ p, point F p ≫ r = point F (Option.map e p)

abbrev EE (F : Type u) [Field F] := (Base F).Etale
abbrev geom (F : Type u) [Field F] [IsSepClosed F] := Scheme.pointSmallEtale (point F none)
abbrev Mark (U : EE F) := (geom F).fiber.obj U
abbrev ls {U : EE F} (x : Mark U) := seqOf U.hom x.left (Over.w x)
abbrev Kpt (hp : Points R) (G : SPre R) (p : Pts) := At G (ObjR (hp p))
abbrev env (t : Chart R) (U : EE F) := (etaleOver R (ObjR t.hr)).obj U
abbrev Penv (t : Chart R) (G : SPre R) := (etaleOver R (ObjR t.hr)).op ⋙ G
abbrev Stem (t : Chart R) (G : SPre R) := Fib (geom F) (Penv t G)

variable (hp : Points R) (t : Chart R) (G : SPre R) {n : D}
abbrev Funcs (hp : Points R) (G : SPre R) (n : D) := ∀ p, (Kpt hp G p).obj n → ℤ

def via {U : EE F} {p : Pts} (a : Pt F ⟶ U.left) (ha : a ≫ U.hom = point F p) :
    ObjR (hp (Option.map t.e p)) ⟶ env t U :=
  arr a (by change a ≫ U.hom ≫ t.r = _; rw [← Category.assoc,ha,t.law]; rfl)

def sample {U : EE F} (d : Funcs hp G n) (z : (At G (env t U)).obj n)
    {p : Pts} (a : Pt F ⟶ U.left) (ha : a ≫ U.hom = point F p) : ℤ :=
  d _ ((G.map (via hp t a ha).op).app n z)

def reading (d : Funcs hp G n) (U : EE F) (x : Mark U)
    (z : (At G (env t U)).obj n) (i : Grid) : ℤ := by
  classical
  exact if h : (ls x).val i ≫ U.hom = point F (some i)
    then sample hp t G d z ((ls x).val i) h - sample hp t G d z x.left (Over.w x)
    else 0

lemma reading_eq (d : Funcs hp G n) (U : EE F) (x : Mark U)
    (z : (At G (env t U)).obj n) (i : Grid)
    (h : (ls x).val i ≫ U.hom = point F (some i)) :
    reading hp t G d U x z i = sample hp t G d z ((ls x).val i) h -
      sample hp t G d z x.left (Over.w x) := dif_pos h

lemma seq_comp {U W : EE F} (a : U ⟶ W) (x : Mark U) :
    (fun i => (ls x).val i ≫ a.left) =ᶠ[cofinite]
      (ls ((geom F).fiber.map a x)).val := by
  let y := (geom F).fiber.map a x
  refine seq_unique W.hom y.left (Over.w y) id Function.injective_id _ _
    ((a.left.continuous.tendsto _).comp (ls x).tend) (ls y).tend ?_ (ls y).fac
  filter_upwards [(ls x).fac] with i hi
  rw [Category.assoc,show a.left ≫ W.hom = U.hom from Over.w ((Scheme.Etale.forget _).map a)]
  exact hi

omit [IsSepClosed F] in
lemma sample_comp {U W : EE F} (d : Funcs hp G n) (a : U ⟶ W)
    (z : (At G (env t W)).obj n) {p : Pts} (f : Pt F ⟶ U.left) (g : Pt F ⟶ W.left)
    (hf : f ≫ U.hom = point F p) (hg : g ≫ W.hom = point F p) (h : f ≫ a.left = g) :
    sample hp t G d ((G.map ((etaleOver R (ObjR t.hr)).map a).op).app n z) f hf =
      sample hp t G d z g hg := by
  unfold sample
  let u := (etaleOver R (ObjR t.hr)).map a
  have h' : via hp t f hf ≫ u = via hp t g hg := arr_ext h
  exact congrArg (d _) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show G.map u.op ≫ G.map (via hp t f hf).op = G.map (via hp t g hg).op by
      rw [← CategoryTheory.Functor.map_comp,← op_comp,h']) n) z)

def rd (d : Funcs hp G n) (z : (Stem t G).obj n) : Co :=
  (descend (geom F) (Penv t G) (n := n) (B := ULift.{u+1} Co)
    (fun U x z => ⟨Germ.ofFun (reading hp t G d U x z)⟩) (by
      intro U W a x z
      apply ULift.ext
      apply Germ.coe_eq.mpr
      let y := (geom F).fiber.map a x
      filter_upwards [(ls x).fac,(ls y).fac,seq_comp a x] with i hi hj hk
      rw [reading_eq _ _ _ _ _ _ _ _ hi,reading_eq _ _ _ _ _ _ _ _ hj]
      exact congrArg₂ (· - ·) (sample_comp hp t G d a z _ _ hi hj hk)
        (sample_comp hp t G d a z _ _ (Over.w x) (Over.w y) rfl)) z).down

lemma rd_into (d : Funcs hp G n) (U : EE F) (x : Mark U)
    (z : (At G (env t U)).obj n) :
    rd hp t G d ((into (geom F) (Penv t G) U x).app n z) =
      Germ.ofFun (reading hp t G d U x z) := by
  unfold rd
  rw [descend_comp]

lemma rd_law (d d' d'' : Funcs hp G n) (h : ∀ p x, d p x + d' p x = d'' p x)
    (z : (Stem t G).obj n) : rd hp t G d z + rd hp t G d' z = rd hp t G d'' z := by
  obtain ⟨U,x,y,rfl⟩ := represent (geom F) (Penv t G) n z
  rw [rd_into,rd_into,rd_into]
  apply Germ.coe_eq.mpr
  filter_upwards [(ls x).fac] with i hi
  rw [reading_eq _ _ _ _ _ _ _ _ hi,reading_eq _ _ _ _ _ _ _ _ hi,reading_eq _ _ _ _ _ _ _ _ hi]
  exact (sub_add_sub_comm _ _ _ _).trans (congrArg₂ (· - ·) (h _ _) (h _ _))

def rdHom (hp : Points R) (t : Chart R) (G : SPre R) (n : D) :
    Funcs hp G n →+ ((Stem t G).obj n → Co) where
  toFun := rd hp t G
  map_zero' := by
    funext z
    exact add_left_cancel ((rd_law hp t G (0 : Funcs hp G n) 0 0
      (fun _ _ => zero_add _) z).trans (add_zero _).symm)
  map_add' a b := funext fun z => (rd_law hp t G a b (a + b) (fun _ _ => rfl) z).symm

lemma rd_map {m : D} (a : n ⟶ m) (d : Funcs hp G m) (z : (Stem t G).obj n) :
    rd hp t G d ((Stem t G).map a z) =
      rd hp t G (n := n) (fun p x => d p ((Kpt hp G p).map a x)) z := by
  obtain ⟨U,x,y,rfl⟩ := represent (geom F) (Penv t G) n z
  rw [← natApp,rd_into,rd_into]
  apply Germ.coe_eq.mpr
  filter_upwards [(ls x).fac] with i hi
  rw [reading_eq _ _ _ _ _ _ _ _ hi,reading_eq _ _ _ _ _ _ _ _ hi]
  exact congrArg₂ (· - ·)
    (congrArg (d _) (natApp (G.map (via hp t _ hi).op) a y))
    (congrArg (d _) (natApp (G.map (via hp t _ (Over.w x)).op) a y))

def dz (c : Cs (Kpt hp G)) : Z (Stem t G) Co where
  app n := ↾fun z => ⟨⟨0, fun i j =>
    rd hp t G (n := n) (fun p x => (mat (c p) n x).val i j) z, by
      intro i j k
      exact rd_law hp t G (n := n) (fun p x => (mat (c p) n x).val i j) (fun p x => (mat (c p) n x).val j k) (fun p x => (mat (c p) n x).val i k) (fun p x => (mat (c p) n x).add i j k) z⟩⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext; intro z
    apply ULift.ext
    refine Mat.ext rfl ?_
    funext i j
    exact (rd_map hp t G a (fun p x => (mat (c p) m x).val i j) z).trans
      (congrArg (fun d => rd hp t G d z) (funext fun p => funext fun x =>
        val_nat (c p) a x i j))

lemma dz_val (c : Cs (Kpt hp G)) (z : (Stem t G).obj n) (i j : Ix n) :
    (mat (dz hp t G c) n z).val i j =
    rd hp t G (n := n) (fun p x => (mat (c p) n x).val i j) z := rfl

lemma transferShift (K : Pts → SSet.{u}) (L : SSet.{u})
    (r : ∀ n : D, (∀ p, (K p).obj n → ℤ) →+ (L.obj n → Co))
    (rv : ∀ n (x : L.obj n) (i : Ix n) (a : Bs K),
      r _ a (vert (X := L) x i) = r n (fun p y => a p (vert (X := K p) y i)) x)
    (f : Cs K → Z L Co)
    (ft : ∀ c n x, (mat (f c) n x).tag = 0)
    (fv : ∀ c n x i j, (mat (f c) n x).val i j =
      r n (fun p y => (mat (c p) n y).val i j) x)
    {c d : Cs K} {a : Bs K} (h : ∀ p, Shift (c p) (d p) (a p)) :
    Shift (f c) (f d) (r _ a) := by
  intro n x
  refine ⟨(ft c n x).trans (ft d n x).symm, fun i j => ?_⟩
  rw [fv,fv,rv,rv,eq_sub_iff_add_eq,← Pi.add_apply,← Pi.add_apply,← map_add,← map_add]
  refine congrArg (fun y => r n y x) ?_
  funext p y
  exact eq_sub_iff_add_eq.mp ((h p n y).2 i j)

lemma rd_act {c d : Cs (Kpt hp G)} {a : Bs (Kpt hp G)}
    (h : ∀ p, Shift (c p) (d p) (a p)) :
    Shift (dz hp t G c) (dz hp t G d) (rd hp t G (n := op ⦋0⦌) a) :=
  transferShift (Kpt hp G) (Stem t G) (rdHom hp t G)
    (fun n x i a => rd_map hp t G (SimplexCategory.const ⦋0⦌ n.unop i).op a x)
    (dz hp t G) (fun _ _ _ => rfl) (fun c _ x => dz_val hp t G c x) h

def probe {J : Type} (hp : Points R) (t : J → Chart R) (G : SPre R) : Probe.{u+1} J where
  K := Kpt hp G
  L j := Stem (t j) G
  dz c j := dz hp (t j) G c
  db := {
    toFun a j := rd hp (t j) G (n := op ⦋0⦌) a
    map_zero' := funext fun j => (rdHom hp (t j) G (op ⦋0⦌)).map_zero
    map_add' a b := funext fun j => (rdHom hp (t j) G (op ⦋0⦌)).map_add a b }
  act := fun h j => rd_act hp (t j) G h

variable {G} {H : SPre R}
abbrev smap (f : G ⟶ H) := (stalk R (ObjR t.hr) (point F none)).map f
abbrev kmap (f : G ⟶ H) (p : Pts) := f.app (op (ObjR (hp p)))

lemma smap_into (f : G ⟶ H) (U : EE F) (x : Mark U) (y : (At G (env t U)).obj n) :
    (smap t f).app n ((into (geom F) (Penv t G) U x).app n y) =
      (into (geom F) (Penv t H) U x).app n ((f.app (op (env t U))).app n y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((geom F).toPresheafFiber_naturality
    (Functor.whiskerLeft (etaleOver R (ObjR t.hr)).op f) U x) n) y

lemma rd_nat (f : G ⟶ H) (d : Funcs hp H n) (y : (Stem t G).obj n) :
    rd hp t H d ((smap t f).app n y) =
      rd hp t G (n := n) (fun p z => d p ((kmap hp f p).app n z)) y := by
  obtain ⟨U,x,z,rfl⟩ := represent (geom F) (Penv t G) n y
  rw [smap_into,rd_into,rd_into]
  apply Germ.coe_eq.mpr
  filter_upwards [(ls x).fac] with i hi
  rw [reading_eq _ _ _ _ _ _ _ _ hi,reading_eq _ _ _ _ _ _ _ _ hi]
  exact congrArg₂ (· - ·)
    (congrArg (d _) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (via hp t _ hi).op).symm n) z))
    (congrArg (d _) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (via hp t _ (Over.w x)).op).symm n) z))

lemma dz_nat (f : G ⟶ H) (c : Cs (Kpt hp H)) :
    dz hp t G (fun p => kmap hp f p ≫ c p) = smap t f ≫ dz hp t H c := by
  refine zeq (fun _ _ => rfl) (fun n x i j => ?_)
  exact (rd_nat hp t f (n := n) (fun p z => (mat (c p) _ z).val i j) x).symm

variable {J : Type} (charts : J → Chart R)

def ppull (f : G ⟶ H) : Probe.Pull (probe hp charts G) (probe hp charts H) where
  k := kmap hp f
  b := {
    toFun b j z := b j ((smap (charts j) f).app _ z)
    map_zero' := rfl
    map_add' _ _ := rfl }
  comm a := funext fun j => funext fun z => rd_nat hp (charts j) f (n := op ⦋0⦌) a z
  pres x j := by
    change Shift _ (dz hp (charts j) G (fun p => kmap hp f p ≫ x.z p)) _
    erw [dz_nat]
    exact (x.ok j).pre (smap (charts j) f)

def detector : SPre R ⥤ (Type (u+1))ᵒᵖ where
  obj G := op (probe hp charts G).Cl
  map f := (↾(ppull hp charts f).run).op
  map_id G := by
    apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      change Probe.cls ((ppull hp charts (𝟙 G)).raw x) = Probe.cls x
      apply congrArg Probe.cls
      have hb : (ppull hp charts (𝟙 G)).b x.b = x.b := by
        funext j z
        change x.b j ((smap (charts j) (𝟙 G)).app _ z) = _
        unfold smap
        rw [CategoryTheory.Functor.map_id]; rfl
      cases x
      unfold Probe.Pull.raw
      simp only [hb]
      rfl
  map_comp {G H L} f g := by
    apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      change Probe.cls ((ppull hp charts (f ≫ g)).raw x) =
        Probe.cls ((ppull hp charts f).raw ((ppull hp charts g).raw x))
      apply congrArg Probe.cls
      have hb : (ppull hp charts (f ≫ g)).b x.b =
          (ppull hp charts f).b ((ppull hp charts g).b x.b) := by
        funext j z
        change x.b j ((smap (charts j) (f ≫ g)).app _ z) = _
        unfold smap
        rw [CategoryTheory.Functor.map_comp]; rfl
      unfold Probe.Pull.raw
      simp only [hb]
      rfl

lemma det_inv : (localEquiv R).IsInvertedBy (detector hp charts) := by
  intro G H f hf
  change IsIso (↾(ppull hp charts f).run).op
  have h : IsIso (↾(ppull hp charts f).run) :=
    (isIso_iff_bijective _).mpr ((ppull hp charts f).bij (fun j => smap (charts j) f)
      (fun p => point_weak (hp p) f hf) (fun j => hf (ObjR (charts j).hr) F (point F none))
      (fun _ _ _ => rfl) (fun z j => dz_nat hp (charts j) f z))
  infer_instance

end Charts

-- 圆周模型的几何实现是 AddCircle 的收缩子空间。用实数覆盖消去高阶同伦群。
section Circle
open scoped unitInterval
abbrev Circ := AddCircle (1 : ℝ)

lemma circle_pi {T : Type u} [TopologicalSpace T] (i : C(T,Circ)) (r : C(Circ,T))
    (hi : ∀ x, r (i x) = x) (k : ℕ) (hk : 1 < k) (x : T) :
    Subsingleton (HomotopyGroup.Pi k T x) := by
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) (i x)
  change (a : Circ) = i x at ha
  let N := Fin k
  let o : N → I := fun _ => 0
  have aux (f : GenLoop (Fin k) T x) : GenLoop.Homotopic f GenLoop.const := by
    let h : C(I × (N → I),Circ) :=
      ⟨fun z => i (f (fun j => z.1 * z.2 j)), by fun_prop⟩
    let u : C(N → I,ℝ) := ContinuousMap.const _ a
    have h0 (z) : h (0,z) = (u z : Circ) := by
      change i (f (fun j => (0 : I) * z j)) = (a : Circ)
      rw [ha, GenLoop.boundary f _ ⟨⟨0,by omega⟩,Or.inl (zero_mul _)⟩]
    let l := hcov.liftHomotopy h u h0
    let g : C(N → I,ℝ) := ⟨fun z => l (1,z), by fun_prop⟩
    have hg (z) : (g z : Circ) = i (f z) := by
      have e := congrFun (hcov.liftHomotopy_lifts h u h0) (1,z)
      change (g z : Circ) = i (f (fun j => (1 : I) * z j)) at e
      simpa using e
    have hb (z) (hz : z ∈ Cube.boundary N) : g z = g o := by
      have face (w : N → I) (j : N) (hj : w j = 0 ∨ w j = 1) (v : N → I)
          (hv : v j = w j) : g w = g v := by
        let p (z : N → I) (k : N) := if k = j then w j else z k
        have cp : Continuous p := continuous_pi fun k => by
          unfold p
          by_cases he : k = j <;> simp [he] <;> fun_prop
        have e := hcov.const_of_comp (g.continuous.comp cp) (by
          intro a b
          change (g (p a) : Circ) = (g (p b) : Circ)
          rw [hg,hg,GenLoop.boundary f _ ⟨j,by simpa [p] using hj⟩,
            GenLoop.boundary f _ ⟨j,by simpa [p] using hj⟩]) w v
        have ew : p w = w := by funext k; by_cases h : k = j <;> simp [p,h]
        have ev : p v = v := by funext k; by_cases h : k = j <;> simp [p,h,hv]
        simpa only [Function.comp_apply,ew,ev] using e
      obtain ⟨j,hj⟩ := hz
      obtain ⟨j',hj'⟩ := exists_ne j
      let w : N → I := fun m => if m = j then z j else 0
      have hw : w j' = 0 := if_neg hj'
      exact (face z j hj w (if_pos rfl)).trans (face w j' (.inl hw) o hw.symm)
    have go : (g o : Circ) = i x := (hg o).trans (congrArg i
      (GenLoop.boundary f _ ⟨⟨0,by omega⟩,.inl rfl⟩))
    let line (z : I × (N → I)) : ℝ := g z.2 + z.1.val * (g o - g z.2)
    have cl : Continuous line := by unfold line; fun_prop
    refine ⟨{ toFun := fun z => r (line z : Circ)
              continuous_toFun := r.continuous.comp ((AddCircle.continuous_mk' _).comp cl)
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro y
      change r (line (0,y) : Circ) = f y
      simpa [line,hg] using hi (f y)
    · intro y
      change r (line (1,y) : Circ) = x
      rw [show line (1,y) = g o by simp [line],go,hi]
    · intro t y hy
      change r (line (t,y) : Circ) = f y
      rw [show line (t,y) = g o by simp [line,hb y hy],go,hi,GenLoop.boundary f y hy]
  constructor
  intro y z
  induction y using Quotient.inductionOn with
  | _ y =>
    induction z using Quotient.inductionOn with
    | _ z => exact Quotient.sound ((aux y).trans (aux z).symm)

open SSet
abbrev d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 1
abbrev d1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 0
abbrev LoopS : SSet.{u} := coequalizer d0.{u} d1.{u}
abbrev edgeLoop : (Δ[1] : SSet.{u}) ⟶ LoopS.{u} := coequalizer.π d0.{u} d1.{u}

def weight (x : V (Δ[1] : SSet.{u})) : ℤ := (x 0).val
def winding : Z LoopS.{u} ℤ :=
  coequalizer.desc (f := d0.{u}) (g := d1.{u}) (shift (baseZ _ 0) weight.{u}) (by
    rw [show d0.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.δ_one_eq_const, show d1.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 1) from stdSimplex.δ_zero_eq_const]
    refine zeq (fun _ _ => rfl) (fun n x i j => ?_)
    change (0 : ℤ) + 0 - 0 = 0 + 1 - 1
    norm_num)

lemma winding_edge : edgeLoop.{u} ≫ winding = shift (baseZ _ 0) weight :=
  by unfold winding edgeLoop; rw [coequalizer.π_desc]

def parI := TopCat.homeoOfIso stdSimplex.toTopObjIsoI.{u} |>.trans Homeomorph.ulift

lemma parI_d0 (x : |(Δ[0] : SSet.{u})|) : parI (toTop.map d0 x) = 0 := by
  have e := stdSimplex.δ_one_toSSetObjI.{u}
  unfold stdSimplex.toSSetObjI at e
  rw [← Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero] at e
  obtain rfl := Subsingleton.elim x default
  exact congrArg ULift.down (TopCat.toSSetObj₀Equiv.symm.injective
    (by simpa [SSet.const] using (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0))))

lemma parI_d1 (x : |(Δ[0] : SSet.{u})|) : parI (toTop.map d1 x) = 1 := by
  have e := stdSimplex.δ_zero_toSSetObjI.{u}
  unfold stdSimplex.toSSetObjI at e
  rw [← Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero] at e
  obtain rfl := Subsingleton.elim x default
  exact congrArg ULift.down (TopCat.toSSetObj₀Equiv.symm.injective
    (by simpa [SSet.const] using (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0))))

def Retr (X : Type u) [TopologicalSpace X] :=
  ∃ (a : C(X,Circ)) (b : C(Circ,X)), ∀ x, b (a x) = x

lemma loop_retr : Retr |LoopS.{u}| := by
  let W := TopCat.of (ULift.{u} Circ)
  let φ : |(Δ[1] : SSet.{u})| ⟶ W := TopCat.ofHom
    ⟨fun x => ⟨((parI x).val : Circ)⟩, Homeomorph.ulift.symm.continuous.comp
      ((AddCircle.continuous_mk' _).comp (continuous_subtype_val.comp parI.continuous))⟩
  have e : toTop.map d0 ≫ φ = toTop.map d1 ≫ φ := by
    apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    change ((parI (toTop.map d0 x)).val : Circ) = ((parI (toTop.map d1 x)).val : Circ)
    rw [parI_d0,parI_d1]
    exact (AddCircle.coe_period (1 : ℝ)).symm
  let f := sSetTopAdj.homEquiv _ _ φ
  have ef : d0 ≫ f = d1 ≫ f := by
    unfold f
    rw [← Adjunction.homEquiv_naturality_left,← Adjunction.homEquiv_naturality_left,e]
  let i := (sSetTopAdj.homEquiv LoopS W).symm (coequalizer.desc f ef)
  let q := toTop.map edgeLoop.{u}
  have hi : q ≫ i = φ := by
    apply (sSetTopAdj.homEquiv Δ[1] W).injective
    unfold i q edgeLoop
    rw [Adjunction.homEquiv_naturality_left,Equiv.apply_symm_apply,coequalizer.π_desc]
  let g : ℝ → |LoopS.{u}| := fun a => q (parI.symm (Set.projIcc 0 1 zero_le_one a))
  have hg (a : I) : g a = q (parI.symm a) := by simp [g]
  have h01 : g 0 = g 1 := by
    have e₀ := parI_d0 (default : |(Δ[0] : SSet.{u})|)
    have e₁ := parI_d1 (default : |(Δ[0] : SSet.{u})|)
    change g (0 : I) = g (1 : I)
    rw [hg,hg,← e₀,← e₁,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    have h := toTop.congr_map (coequalizer.condition d0.{u} d1)
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at h
    exact ConcreteCategory.congr_hom h _
  have cg : Continuous g := q.hom.continuous.comp
    (parI.symm.continuous.comp (continuous_projIcc))
  refine ⟨⟨fun x => (i x).down, Homeomorph.ulift.continuous.comp i.hom.continuous⟩,
    ⟨AddCircle.liftIco 1 0 g,AddCircle.liftIco_zero_continuous h01 cg.continuousOn⟩,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := (TopCat.epi_iff_surjective q).mp (by unfold q edgeLoop; infer_instance) x
  change AddCircle.liftIco 1 0 g (i (q y)).down = q y
  rw [show i (q y) = φ y from ConcreteCategory.congr_hom hi y]
  change AddCircle.liftIco 1 0 g ((parI y).val : Circ) = q y
  have he : g (parI y).val = q y := (hg _).trans (congrArg q (parI.symm_apply_apply y))
  refine Eq.trans ?_ he
  by_cases h : (parI y).val = 1
  · rw [h,AddCircle.coe_period,← h01]
    exact AddCircle.liftIco_zero_coe_apply (x := 0) ⟨le_rfl,zero_lt_one⟩
  · exact AddCircle.liftIco_zero_coe_apply ⟨(parI y).2.1,lt_of_le_of_ne (parI y).2.2 h⟩
end Circle

section Local
variable {Y₀ : Scheme.{u}} {R : Sieve Y₀} (K : SSet.{u+1})

def sectionsS (T : Scheme.{u}) : SSet.{u+1} where
  obj n := LocallyConstant T (K.obj n)
  map a := ↾fun f => f.map (K.map a)
  map_id n := by
    apply ConcreteCategory.hom_ext; intro f
    apply LocallyConstant.ext; intro x
    change K.map (𝟙 _) (f x) = _
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp a b := by
    apply ConcreteCategory.hom_ext; intro f
    apply LocallyConstant.ext; intro x
    change K.map (a ≫ b) (f x) = _
    rw [CategoryTheory.Functor.map_comp]; rfl

def sectionMap {T U : Scheme.{u}} (f : T ⟶ U) : sectionsS K U ⟶ sectionsS K T where
  app _ := ↾fun a => a.comap ⟨f,f.continuous⟩
  naturality _ _ _ := rfl

def LP (R : Sieve Y₀) : SPre R where
  obj T := sectionsS K T.unop.obj.left
  map a := sectionMap K a.unop.hom.left
  map_id _ := rfl
  map_comp _ _ := rfl

def value {U : Scheme.{u}} (y : U) : sectionsS K U ⟶ K where
  app n := ↾fun (a : LocallyConstant U (K.obj n)) => a y
  naturality _ _ _ := rfl

def cnst (U : Scheme.{u}) : K ⟶ sectionsS K U where
  app _ := ↾fun z => LocallyConstant.const U z
  naturality _ _ _ := rfl

variable (T : R.arrows.category) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T.obj.left)

abbrev LPenv := (etaleOver R T).op ⋙ LP K R

def valStalk : (stalk R T s).obj (LP K R) ⟶ K :=
  (Scheme.pointSmallEtale s).presheafFiberDesc (P := LPenv K T)
    (fun U x => value K (x.left (default : Pt Ω))) (by intro U W a x; rfl)

lemma valStalk_comp (U : T.obj.left.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj U) :
    into (Scheme.pointSmallEtale s) (LPenv K T) U x ≫ valStalk K T s =
      value K (x.left (default : Pt Ω)) :=
  (Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc _ _ U x

abbrev uniEt (s : Spec (.of Ω) ⟶ T.obj.left) :
    (Scheme.pointSmallEtale s).fiber.obj (Scheme.Etale.mk (𝟙 T.obj.left)) :=
  Over.homMk s (Category.comp_id _)

def constStalk : K ⟶ (stalk R T s).obj (LP K R) :=
  cnst K _ ≫ into (Scheme.pointSmallEtale s) (LPenv K T) _ (uniEt T s)

lemma constStalk_eq (U : T.obj.left.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj U) :
    constStalk K T s = cnst K _ ≫ into (Scheme.pointSmallEtale s) (LPenv K T) U x := by
  let V := Scheme.Etale.mk (𝟙 T.obj.left)
  let a : U ⟶ V := MorphismProperty.Over.homMk U.hom (Category.comp_id _) (by trivial)
  have hx : (Scheme.pointSmallEtale s).fiber.map a x = uniEt T s :=
    Over.OverMorphism.ext (Over.w x)
  unfold constStalk
  rw [← hx]
  have h := (Scheme.pointSmallEtale s).toPresheafFiber_w a x (LPenv K T)
  exact (congrArg (cnst K T.obj.left ≫ ·) h.symm).trans (Category.assoc _ _ _).symm

instance val_iso : IsIso (valStalk K T s) := by
  refine ⟨⟨constStalk K T s,?_,?_⟩⟩
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
    obtain ⟨U,x,y,rfl⟩ := represent (Scheme.pointSmallEtale s) (LPenv K T) n z
    change LocallyConstant U.left (K.obj n) at y
    obtain ⟨V,hV,hx,hy⟩ := y.isLocallyConstant.exists_open (x.left (default : Pt Ω))
    let W : U.left.Opens := ⟨V,hV⟩
    let L := Scheme.Etale.mk (W.ι ≫ U.hom)
    let a : L ⟶ U := MorphismProperty.Over.homMk W.ι rfl (by trivial)
    have hs : Set.range x.left ⊆ Set.range W.ι := by
      rintro _ ⟨z,rfl⟩; change Pt Ω at z; rw [Subsingleton.elim z default]; exact ⟨⟨_,hx⟩,rfl⟩
    let l := IsOpenImmersion.lift W.ι x.left hs
    let w : (Scheme.pointSmallEtale s).fiber.obj L :=
      Over.homMk l ((IsOpenImmersion.lift_fac_assoc W.ι x.left hs U.hom).trans (Over.w x))
    have hw : (Scheme.pointSmallEtale s).fiber.map a w = x :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι x.left hs)
    have he : ((LPenv K T).map a.op).app n y =
        (cnst K L.left).app n (y (x.left (default : Pt Ω))) :=
      LocallyConstant.ext (fun v => hy _ v.property)
    have h1 := into_w (Scheme.pointSmallEtale s) (LPenv K T) a w (n := n) y
    rw [he,hw] at h1
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (valStalk_comp K T s U x) n) y
    rw [constStalk_eq K T s L w]
    exact (congrArg (fun b => (into (Scheme.pointSmallEtale s) (LPenv K T) L w).app n
      ((cnst K L.left).app n b)) h2).trans h1
  · unfold constStalk
    erw [Category.assoc,valStalk_comp]
    rfl

lemma lp_cart : cartesian R (LP K R) := by
  intro T' T g Ω _ _ s
  let a := valStalk K T (s ≫ g.hom.left)
  let b := valStalk K T' s
  refine weak_sq a b (g := 𝟙 K) ?_ (weak_iso _)
  rw [Category.comp_id]
  apply (Scheme.pointSmallEtale (s ≫ g.hom.left)).presheafFiber_hom_ext
  intro U x
  change into _ (LPenv K T) U x ≫ a = _ ≫ stalkMap R (LP K R) g s ≫ b
  unfold a
  rw [valStalk_comp]
  unfold stalkMap
  refine Eq.trans ?_ ((Scheme.pointSmallEtale (s ≫ g.hom.left)).toPresheafFiber_presheafFiberDesc_assoc
    _ _ U x b).symm
  erw [Category.assoc]
  have h := valStalk_comp K T' s (baseChange R g U) (baseChangePt R g s U x)
  refine Eq.trans ?_ (congrArg ((LP K R).map (baseChangeFst R g U).op ≫ ·) h.symm)
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
  exact congrArg (fun y => (show LocallyConstant U.left (K.obj n) from z) y)
    (show x.left (default : Pt Ω) = pullback.fst U.hom g.hom.left
      ((pullback.lift x.left s (Over.w x)) (default : Pt Ω)) from by
        exact congrArg (fun f : Pt Ω ⟶ U.left => f default) (pullback.lift_fst x.left s (Over.w x)).symm)

lemma lp_sheaf (h : Retr (SSet.toTop.obj K)) :
    etaleSheaves R 1 ((localEquiv R).Q.obj (LP K R)) := by
  refine ⟨_,lp_cart K,?_,⟨Iso.refl _⟩⟩
  intro T Ω _ _ s k hk x
  obtain ⟨a,b,e⟩ := h
  let j := TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (valStalk K T s)))
  exact circle_pi (a.comp ⟨j,j.continuous⟩) ((show C(_,_) from ⟨j.symm,j.symm.continuous⟩).comp b)
    (by intro x; exact (congrArg j.symm (e (j x))).trans (j.symm_apply_apply _)) k hk x

lemma zero_retr : Retr (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
  ⟨ContinuousMap.const _ 0, ContinuousMap.const _ default, fun _ => Subsingleton.elim _ _⟩

end Local

section Compare
variable (F : Type u) [Field F]

abbrev Big := (⊤ : Sieve (Base F))
abbrev Small := Sieve.generate (Presieve.singleton (cover F))
abbrev restr := res (le_top : Small F ≤ Big F)

lemma arm_mem (j : Br) : Small F (arm F j) :=
  ⟨_,Sigma.ι (fun _ : Br => Base F) j,cover F,Presieve.singleton_self _,ιcover F j⟩

lemma ptAll : Points (Big F) := fun _ => trivial
lemma ptSm : Points (Small F) := by
  intro p
  obtain ⟨b,q,h⟩ : ∃ b q, ixP b q = p := by
    cases p with
    | none => exact ⟨.row 0,none,rfl⟩
    | some i =>
      obtain ⟨k,hk⟩ := hits i
      exact ⟨.row i.1,some k,congrArg some hk⟩
  rw [← h, ← point_arm]
  exact (Small F).downward_closed (arm_mem _ _) _

def whole (_ : Unit) : Chart (Big F) :=
  ⟨𝟙 _,trivial,id,Function.injective_id,fun p => by cases p <;> exact Category.comp_id _⟩

def branch (j : Br) : Chart (Small F) :=
  ⟨arm F j,arm_mem F j,ix j,ix_inj j,point_arm F j⟩

abbrev topObj := ObjR (whole F ()).hr
abbrev brObj (j : Br) := (incl (le_top : Small F ≤ Big F)).obj (ObjR (branch F j).hr)
def toTopObj (j : Br) : brObj F j ⟶ topObj F := arr (arm F j) (Category.comp_id _)

section Change
variable {Y : Scheme.{u}} {R : Sieve Y} (G : SPre R) {T' T : R.arrows.category}
  (g : T' ⟶ T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Pt Ω ⟶ T'.obj.left) {w : Pt Ω ⟶ T.obj.left} (e : s ≫ g.hom.left = w)
include e in
def bridgeAux : (stalk R T w).obj G ⟶ (stalk R T' s).obj G := by
  subst w
  exact stalkMap R G g s

def markAux (U : T.obj.left.Etale) (x : (Scheme.pointSmallEtale w).fiber.obj U) :
    (Scheme.pointSmallEtale s).fiber.obj (baseChange R g U) :=
  Over.homMk (pullback.lift x.left s ((Over.w x).trans e.symm)) (pullback.lift_snd _ _ _)

lemma bridgeAux_comp (U : T.obj.left.Etale) (x : (Scheme.pointSmallEtale w).fiber.obj U) :
    into (Scheme.pointSmallEtale w) ((etaleOver R T).op ⋙ G) U x ≫ bridgeAux G g s e =
    G.map (baseChangeFst R g U).op ≫ into (Scheme.pointSmallEtale s)
      ((etaleOver R T').op ⋙ G) (baseChange R g U) (markAux g s e U x) := by
  subst w
  unfold bridgeAux stalkMap into
  simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  rfl

end Change

variable {F} [IsSepClosed F] (G : SPre (Big F)) (j : Br)
abbrev bridge0 : Stem (whole F ()) G ⟶ Stem (branch F j) ((restr F).obj G) :=
  bridgeAux G (toTopObj F j) (point F none) (w := point F none) (point_arm F j none)
abbrev chg (F : Type u) [Field F] (j : Br) (U : EE F) : EE F :=
  baseChange (Big F) (toTopObj F j) U
abbrev chgPt {U : EE F} (x : Mark U) : Mark (chg F j U) :=
  markAux (toTopObj F j) (point F none) (w := point F none) (point_arm F j none) U x

abbrev fstChg (U : EE F) : At G (env (whole F ()) U) ⟶
    At ((restr F).obj G) (env (branch F j) (chg F j U)) :=
  G.map (baseChangeFst (Big F) (toTopObj F j) U).op

lemma bridge_comp0 (U : EE F) (x : Mark U) :
    into (geom F) (Penv (whole F ()) G) U x ≫ bridge0 G j =
    fstChg G j U ≫
      into (geom F) (Penv (branch F j) ((restr F).obj G)) (chg F j U) (chgPt j x) :=
  bridgeAux_comp G (toTopObj F j) (point F none) (w := point F none) (point_arm F j none) U x

lemma sq_app {A B C D' : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D'} {h : A ⟶ C} {k : C ⟶ D'}
    (w : f ≫ g = h ≫ k) (n : D) (x : A.obj n) :
    g.app n (f.app n x) = k.app n (h.app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app w n) x

lemma hasBridge : ∃ l : Stem (whole F ()) G ⟶ Stem (branch F j) ((restr F).obj G),
    ∀ (U : EE F) (x : Mark U),
    into (geom F) (Penv (whole F ()) G) U x ≫ l =
    fstChg G j U ≫ into (geom F) (Penv (branch F j) ((restr F).obj G)) (chg F j U) (chgPt j x) :=
  ⟨bridge0 G j,bridge_comp0 G j⟩

def bridge := (hasBridge G j).choose

lemma bridge_into (U : EE F) (x : Mark U) {n : D} (z : (At G (env (whole F ()) U)).obj n) :
    (bridge G j).app n ((into (geom F) (Penv (whole F ()) G) U x).app n z) =
    (into (geom F) (Penv (branch F j) ((restr F).obj G)) (chg F j U) (chgPt j x)).app n
      ((fstChg G j U).app n z) :=
  sq_app ((hasBridge G j).choose_spec U x) n z

def reidx (b : Br) : Co →+ Co where
  toFun a := a.compTendsto (ix b) (ix_inj b).tendsto_cofinite
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)

lemma seq_change {U : EE F} (x : Mark U) :
    (fun i => (ls (chgPt j x)).val i ≫ pullback.fst U.hom (arm F j)) =ᶠ[cofinite]
      (fun i => (ls x).val (ix j i)) := by
  let y := chgPt j x
  have h : y.left ≫ pullback.fst U.hom (arm F j) = x.left := pullback.lift_fst _ _ _
  refine seq_unique U.hom x.left (Over.w x) (ix j) (ix_inj j) _ _ ?_
    ((ls x).tend.comp (ix_inj j).tendsto_cofinite) ?_
    ((ix_inj j).tendsto_cofinite.eventually (ls x).fac)
  · have H := ((pullback.fst U.hom (arm F j)).continuous.tendsto _).comp (ls y).tend
    exact H.mono_right (le_of_eq (congrArg (fun f : Pt F ⟶ U.left => 𝓝 (f default)) h))
  · filter_upwards [(ls y).fac] with i hi
    change ((ls y).val i ≫ pullback.fst U.hom (arm F j)) ≫ U.hom = _
    erw [Category.assoc,pullback.condition,← Category.assoc]
    exact (congrArg (· ≫ arm F j) hi).trans (point_arm F j (some i))

omit [IsSepClosed F] in
lemma sample_change {n : D} (d : Funcs (ptAll F) G n) {U : EE F}
    (z : (At G (env (whole F ()) U)).obj n) {p : Pts} (a : Pt F ⟶ (chg F j U).left)
    (ha : a ≫ (chg F j U).hom = point F p) (b : Pt F ⟶ U.left)
    (hb : b ≫ U.hom = point F (ixP j p)) (he : a ≫ pullback.fst U.hom (arm F j) = b) :
    sample (ptSm F) (branch F j) ((restr F).obj G) (n := n) d
      ((G.map (baseChangeFst (Big F) (toTopObj F j) U).op).app n z) a ha =
    sample (ptAll F) (whole F ()) G d z b hb := by
  cases p <;> (
    let i := incl (le_top : Small F ≤ Big F)
    let t := baseChangeFst (Big F) (toTopObj F j) U
    have e : i.map (via (ptSm F) (branch F j) a ha) ≫ t =
        via (ptAll F) (whole F ()) b hb := by
      apply arr_ext
      exact he
    have H := G.map_comp t.op (i.map (via (ptSm F) (branch F j) a ha)).op
    erw [← op_comp,e] at H
    exact congrArg (d _) (ConcreteCategory.congr_hom (NatTrans.congr_app H.symm n) z))

lemma rd_change {n : D} (d : Funcs (ptAll F) G n) (z : (Stem (whole F ()) G).obj n) :
    reidx j (rd (ptAll F) (whole F ()) G d z) =
    rd (ptSm F) (branch F j) ((restr F).obj G) (n := n) d ((bridge G j).app n z) := by
  obtain ⟨U,x,y,rfl⟩ := represent (geom F) (Penv (whole F ()) G) n z
  rw [bridge_into,rd_into]
  erw [rd_into (ptSm F) (branch F j) ((restr F).obj G)]
  apply Germ.coe_eq.mpr
  filter_upwards [(ix_inj j).tendsto_cofinite.eventually (ls x).fac,
    (ls (chgPt j x)).fac,seq_change j x] with i hi hj hk
  dsimp only [Function.comp_apply]
  erw [reading_eq _ _ _ _ _ _ _ _ hi,reading_eq _ _ _ _ _ _ _ _ hj]
  exact (congrArg₂ (· - ·) (sample_change G j d y _ hj _ hi hk)
    (sample_change G j d y _ (Over.w (chgPt j x)) _ (Over.w x) (pullback.lift_fst _ _ _))).symm

abbrev smP (G : SPre (Small F)) := probe (ptSm F) (branch F) G

lemma bridge_nat {G H : SPre (Big F)} (f : G ⟶ H) {n : D} (z : (Stem (whole F ()) G).obj n) :
    (bridge H j).app n ((smap (whole F ()) f).app n z) =
    (smap (branch F j) ((restr F).map f)).app n ((bridge G j).app n z) := by
  obtain ⟨U,x,y,rfl⟩ := represent (geom F) (Penv (whole F ()) G) n z
  rw [smap_into,bridge_into,bridge_into]
  erw [smap_into (branch F j) ((restr F).map f)]
  exact congrArg ((into (geom F) (Penv (branch F j) ((restr F).obj H)) (chg F j U)
    (chgPt j x)).app n) (sq_app (f.naturality (baseChangeFst (Big F) (toTopObj F j) U).op).symm n y)

end Compare

-- 同一个全局函数芽在各分支上重编号，得到的相容性在局部弱等价两侧等价。
section Extension
variable {F : Type u} [Field F] [IsSepClosed F]
abbrev SM (G : SPre (Big F)) := smP ((restr F).obj G)
abbrev SL (G : SPre (Big F)) := Stem (whole F ()) G
abbrev SZ (G : SPre (Big F)) (c : Cs (SM G).K) := dz (ptAll F) (whole F ()) G c
abbrev SB (G : SPre (Big F)) (a : Bs (SM G).K) :=
  rd (ptAll F) (whole F ()) G (n := op ⦋0⦌) a

variable {G H : SPre (Big F)}
def Extends (x : (SM G).Raw) : Prop :=
  ∃ b : V (SL G) → Co, Shift (baseZ _ 0) (SZ G x.z) b ∧
    ∀ j z, reidx j (b z) = x.b j ((bridge G j).app _ z)

lemma ext_rel {x y : (SM G).Raw} (h : Probe.Rel x y) (hx : Extends x) : Extends y := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,he⟩ := hx
  refine ⟨b + SB G a,hb.trans (rd_act (ptAll F) (whole F ()) G
    (c := x.z) (d := y.z) (a := a) ha),fun j z => ?_⟩
  rw [e,Pi.add_apply,map_add,he]
  exact congrArg (_ + ·) (rd_change G j (n := op ⦋0⦌) a z)

abbrev back (f : G ⟶ H) := ppull (ptSm F) (branch F) ((restr F).map f)
abbrev overMap (f : G ⟶ H) := smap (whole F ()) f

lemma ext_pull (f : G ⟶ H) (x : (SM H).Raw) (hx : Extends x) :
    Extends ((back f).raw x) := by
  obtain ⟨b,hb,he⟩ := hx
  refine ⟨fun z => b ((overMap f).app _ z),?_,fun j z => ?_⟩
  · change Shift _ (dz (ptAll F) (whole F ()) G (fun p => kmap (ptAll F) f p ≫ x.z p)) _
    erw [dz_nat]
    exact hb.pre (overMap f)
  · exact (he j _).trans (congrArg (x.b j) (bridge_nat j f z))

lemma re_shift (j : Br) (x : (SM G).Raw) (b : V (SL G) → Co)
    (h : Shift (baseZ _ 0) (SZ G x.z) b) :
    Shift (baseZ _ 0) (bridge G j ≫ (SM G).dz x.z j) (fun z => reidx j (b z)) := by
  intro n z
  refine ⟨rfl,fun i k => ?_⟩
  have E := (h n z).2 i k
  unfold SZ at E
  erw [dz_val] at E
  have H := congrArg (reidx j) E
  erw [rd_change,map_sub,map_add] at H
  exact H

lemma ext_push (f : G ⟶ H) (hf : localEquiv (Big F) f) (x : (SM H).Raw)
    (hx : Extends ((back f).raw x)) : Extends x := by
  have hw : IsWeakEquiv (overMap f) := hf (topObj F) F (point F none)
  obtain ⟨b,hb,he⟩ := hx
  change Shift _ (dz (ptAll F) (whole F ()) G (fun p => kmap (ptAll F) f p ≫ x.z p)) _ at hb
  erw [dz_nat] at hb
  obtain ⟨a,⟨ha,ea⟩,_⟩ := lift_shift hw (c := baseZ _ 0) (d := SZ H x.z) hb
  refine ⟨a,ha,?_⟩
  intro j
  have h₁ := re_shift j x a ha
  have h₂ := (x.ok j).pre (bridge H j)
  suffices (fun z => reidx j (a z)) = (fun z => x.b j ((bridge H j).app _ z)) from
    fun z => congrFun this z
  refine (lift_shift hw (h₁.pre (overMap f))).unique ⟨h₁,fun _ => rfl⟩ ⟨h₂,fun z => ?_⟩
  exact (congrArg (x.b j) (bridge_nat j f z)).trans
    ((he j z).symm.trans (congrArg (reidx j) (ea z).symm))

end Extension

section Localize
lemma lift_on_map {C : Type*} [Category* C] {B : Type*} [Category* B]
    {W : MorphismProperty C} (E : C ⥤ B) (h : W.IsInvertedBy E) {X Y : C} (f : X ⟶ Y) :
    (Localization.Construction.lift E h).map (W.Q.map f) = E.map f := by
  have e := Functor.congr_hom (Localization.Construction.fac E h) f
  erw [Functor.comp_map,eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp] at e
  exact e

variable {F : Type u} [Field F] [IsSepClosed F]
abbrev QA (F : Type u) [Field F] := (localEquiv (Big F)).Q
abbrev QS (F : Type u) [Field F] := (localEquiv (Small F)).Q
abbrev restrictH (F : Type u) [Field F] := resHo (le_top : Small F ≤ Big F)
abbrev detH (F : Type u) [Field F] [IsSepClosed F] :=
  Localization.Construction.lift _ (det_inv (ptSm F) (branch F))

variable {G H L : SPre (Big F)}
omit [IsSepClosed F] in
lemma res_on_map (f : G ⟶ H) : (restrictH F).map ((QA F).map f) =
    (QS F).map ((restr F).map f) := by
  unfold restrictH resHo
  exact lift_on_map _ _ f

lemma det_on_map {A B : SPre (Small F)} (f : A ⟶ B) (x : (smP B).Cl) :
    ((detH F).map ((QS F).map f)).unop x = (ppull (ptSm F) (branch F) f).run x := by
  unfold detH QS
  rw [lift_on_map]
  rfl

def acts (a : (QA F).obj G ⟶ (QA F).obj H) (x : (SM H).Cl) : (SM G).Cl :=
  ((detH F).map ((restrictH F).map a)).unop x

lemma acts_id (x : (SM G).Cl) : acts (G := G) (𝟙 _) x = x := by
  unfold acts
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

lemma acts_comp (a : (QA F).obj G ⟶ (QA F).obj H) (b : (QA F).obj H ⟶ (QA F).obj L)
    (x : (SM L).Cl) : acts (a ≫ b) x = acts a (acts b x) := by
  unfold acts
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  rfl

lemma acts_map (f : G ⟶ H) (x : (SM H).Cl) :
    acts ((QA F).map f) x = (back f).run x := by
  unfold acts
  rw [res_on_map]
  exact det_on_map _ _

def Good (x : (SM G).Cl) := ∃ y : (SM G).Raw, x = Probe.cls y ∧ Extends y

lemma good_map (f : G ⟶ H) (x : (SM H).Cl) (h : Good x) : Good (acts ((QA F).map f) x) := by
  obtain ⟨y,rfl,hy⟩ := h
  exact ⟨_,acts_map f _,ext_pull f y hy⟩

lemma good_inv (f : G ⟶ H) (hf : localEquiv (Big F) f) (x : (SM H).Cl)
    (h : Good (acts ((QA F).map f) x)) : Good x := by
  induction x using Quotient.inductionOn with
  | _ x =>
  obtain ⟨y,e,hy⟩ := h
  rw [acts_map] at e
  have h' : Probe.Rel y ((back f).raw x) := Quotient.exact e.symm
  exact ⟨x,rfl,ext_push f hf x (ext_rel h' hy)⟩

lemma good_all (a : (QA F).obj G ⟶ (QA F).obj H) (x : (SM H).Cl) (h : Good x) :
    Good (acts a x) := by
  let P : CostructuredArrow (QA F) ((QA F).obj H) → Prop := fun b => Good (acts b.hom x)
  refine Localization.induction_costructuredArrow (QA F) (localEquiv (Big F)) P
    ?_ ?_ ?_ (CostructuredArrow.mk a)
  · change Good (acts (𝟙 _) x)
    rwa [acts_id]
  · intro X Y f b hb
    change Good (acts ((QA F).map f ≫ b) x)
    rw [acts_comp]
    exact good_map f _ hb
  · intro X Y f hf b hb
    let i := Localization.isoOfHom (QA F) (localEquiv (Big F)) f hf
    change Good (acts (i.inv ≫ b) x)
    apply good_inv f hf
    rw [← acts_comp,← Localization.isoOfHom_hom (QA F) _ f hf]
    change Good (acts (i.hom ≫ i.inv ≫ b) x)
    rw [Iso.hom_inv_id_assoc]
    exact hb

end Localize

section Intervals
open SSet
def tint {n : D} (c : Fin 2) : (Δ[1] : SSet.{u}).obj n :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ c)

def HS (P : Fin 2 → Prop) : SSet.{u} where
  obj n := {x : (Δ[1] : SSet.{u}).obj n // ∀ i : Ix n, P (stdSimplex.asOrderHom x i)}
  map a := ↾fun x => ⟨(Δ[1] : SSet).map a x.val,fun i => x.property (a.unop.toOrderHom i)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((Δ[1] : SSet).map_id n) x.val
  map_comp a b := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((Δ[1] : SSet).map_comp a b) x.val

def incHS {P Q : Fin 2 → Prop} (h : ∀ i, P i → Q i) : HS.{u} P ⟶ HS Q where
  app _ := ↾fun x => ⟨x.val,fun i => h _ (x.property i)⟩
  naturality _ _ _ := rfl

variable {P : Fin 2 → Prop}
def colV (c : Fin 2) (h : P c) : V (HS.{u} P) := ⟨tint c,fun _ => h⟩

def shrink (h : P 0) : HS.{u} P ⊗ Δ[1] ⟶ HS P where
  app n := ↾fun x =>
    let f := stdSimplex.asOrderHom x.1.val
    let t := stdSimplex.asOrderHom x.2
    ⟨stdSimplex.objMk ⟨fun i => min (f i) (t i), fun _ _ e =>
      min_le_min (f.monotone e) (t.monotone e)⟩, by
      intro i
      change P (min (f i) (t i))
      by_cases e : f i ≤ t i
      · rw [min_eq_left e]; exact x.1.property i
      · rw [min_eq_right (le_of_not_ge e),show t i = 0 by apply Fin.ext; change (t i).val = 0; have : (f i).val < 2 := (f i).isLt; omega]
        exact h⟩
  naturality _ _ _ := rfl

lemma contract (hp : ∃ i, P i) : ∃ v : V (HS.{u} P),
    Nonempty (SSet.Homotopy (SSet.const v) (𝟙 (HS P))) := by
  by_cases h : P 0
  · refine ⟨colV 0 h,⟨{ h := shrink h,h₀ := ?_,h₁ := ?_, rel := by ext n ⟨⟨x,h⟩,t⟩; exact h.elim }⟩⟩
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change min ((stdSimplex.asOrderHom x.val i)) (0 : Fin 2) = 0
      exact min_eq_right (Fin.zero_le _)
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change min ((stdSimplex.asOrderHom x.val i)) (1 : Fin 2) = (stdSimplex.asOrderHom x.val i)
      exact min_eq_left (show _ ≤ (⊤ : Fin 2) from le_top)
  obtain ⟨c,hc⟩ := hp
  refine ⟨colV c hc,htRefl ?_⟩
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
  apply Subtype.ext; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change c = (stdSimplex.asOrderHom x.val i)
  have hc' : c ≠ 0 := fun e => h (e ▸ hc)
  have hx : (stdSimplex.asOrderHom x.val i) ≠ 0 := fun e => h (e ▸ x.property i)
  change (stdSimplex.asOrderHom x.val i : Fin 2) ≠ (0 : Fin 2) at hx
  exact (show ∀ i j : Fin 2, i ≠ 0 → j ≠ 0 → i = j by decide) _ _ hc' hx

lemma hsWeak (hp : ∃ i, P i) (f : HS.{u} P ⟶ Δ[0]) : IsWeakEquiv f := by
  obtain ⟨v,⟨h⟩⟩ := contract.{u} hp
  let s : (Δ[0] : SSet.{u}) ⟶ HS P := SSet.const v
  intro K _
  constructor
  · intro g
    refine ⟨s ≫ g,⟨{ h := h.h ≫ g,h₀ := ?_,h₁ := ?_, rel := by ext n ⟨⟨x,h⟩,t⟩; exact h.elim }⟩⟩
    · rw [← Category.assoc,h.h₀,← Category.assoc]
      rfl
    · rw [← Category.assoc,h.h₁]
      rfl
  · intro g k h'
    have e : s ≫ f = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [← Category.assoc,e,Category.id_comp] using htPre h' s

end Intervals

-- 每一茎可取容许颜色最多的邻域。其区间子复形是一个点或整个区间。
section Palette
variable (F : Type u) [Field F]
abbrev ObjS := (Small F).arrows.category
def shade : Br → Fin 2
| .row _ => 0
| .graph _ => 1

variable {F}
def Allow (T : ObjS F) (i : Fin 2) :=
  ∃ j : Br, shade j = i ∧ ∀ x : T.obj.left, T.obj.hom x ∈ Set.range (arm F j)

lemma down {T U : ObjS F} (f : T ⟶ U) (i : Fin 2) (h : Allow U i) : Allow T i := by
  obtain ⟨j,hj,r⟩ := h
  refine ⟨j,hj,fun x => ?_⟩
  have eq : f.hom.left ≫ U.obj.hom = T.obj.hom := Over.w f.hom
  rw [← eq,Scheme.Hom.comp_apply]
  exact r _

def palette (F : Type u) [Field F] : SPre (Small F) where
  obj T := HS (Allow T.unop)
  map f := incHS (down f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev around (T : ObjS F) (U : T.obj.left.Etale) := (etaleOver (Small F) T).obj U
abbrev palEnv (T : ObjS F) := (etaleOver (Small F) T).op ⋙ palette F

variable (T : ObjS F) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Pt Ω ⟶ T.obj.left)
abbrev MkPt (U : T.obj.left.Etale) := (Scheme.pointSmallEtale s).fiber.obj U

lemma someColor : ∃ U : T.obj.left.Etale, ∃ _ : MkPt T s U, ∃ i, Allow (around T U) i := by
  obtain ⟨Y,g,q,hq,e⟩ := T.property
  cases hq
  let X := fun _ : Br => Base F
  obtain ⟨j,y,hy⟩ := (sigmaOpenCover X).exists_eq (g (s default))
  let W : T.obj.left.Opens := ⟨g ⁻¹' Set.range (Sigma.ι X j),
    (IsOpenImmersion.isOpen_range (Sigma.ι X j)).preimage g.continuous⟩
  have hs : Set.range s ⊆ Set.range W.ι := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x default]
    exact ⟨⟨_,y,hy⟩,rfl⟩
  let l := IsOpenImmersion.lift W.ι s hs
  have el := IsOpenImmersion.lift_fac W.ι s hs
  let w : MkPt T s (Scheme.Etale.mk W.ι) := Over.homMk l el
  refine ⟨_,w,shade j,j,rfl,?_⟩
  intro x
  change W at x
  obtain ⟨z,hz⟩ : g (W.ι x) ∈ Set.range (Sigma.ι X j) := x.property
  refine ⟨z,?_⟩
  change arm F j z = T.obj.hom (W.ι x)
  rw [← e,Scheme.Hom.comp_apply,← hz,← Scheme.Hom.comp_apply]
  exact congrArg (fun g : Base F ⟶ Base F => g z) (ιcover F j).symm

lemma common {U V : T.obj.left.Etale} (x : MkPt T s U) (y : MkPt T s V) :
    ∃ W, ∃ z : MkPt T s W, ∃ a : W ⟶ U, ∃ b : W ⟶ V,
      (Scheme.pointSmallEtale s).fiber.map a z = x ∧
      (Scheme.pointSmallEtale s).fiber.map b z = y := by
  let Φ := Scheme.pointSmallEtale s
  let A := Φ.fiber.elementsMk U x
  let B := Φ.fiber.elementsMk V y
  let C := IsCofiltered.min A B
  let a := IsCofiltered.minToLeft A B
  let b := IsCofiltered.minToRight A B
  exact ⟨C.1,C.2,a.1,b.1,a.2,b.2⟩

lemma maximalColor :
    ∃ U : T.obj.left.Etale, ∃ _ : MkPt T s U, (∃ c, Allow (around T U) c) ∧
      ∀ V : T.obj.left.Etale, MkPt T s V → ∀ c, Allow (around T V) c → Allow (around T U) c := by
  obtain ⟨U,x,c,hc⟩ := someColor T s
  by_cases h : ∃ V : T.obj.left.Etale, ∃ _ : MkPt T s V, ∃ d, d ≠ c ∧ Allow (around T V) d
  · obtain ⟨V,y,d,hd,e⟩ := h
    obtain ⟨W,z,a,b,_,_⟩ := common T s x y
    have u := down ((etaleOver (Small F) T).map a) c hc
    have v := down ((etaleOver (Small F) T).map b) d e
    refine ⟨W,z,⟨c,u⟩,fun _ _ i _ => ?_⟩
    rcases (show i = c ∨ i = d by omega) with rfl | rfl
    · exact u
    · exact v
  · refine ⟨U,x,⟨c,hc⟩,fun V y d hd => ?_⟩
    have e : d = c := Classical.byContradiction fun hh => h ⟨V,y,d,hh,hd⟩
    rwa [e]

lemma palIso (U : T.obj.left.Etale) (x : MkPt T s U)
    (h : ∀ V : T.obj.left.Etale, MkPt T s V → ∀ c, Allow (around T V) c → Allow (around T U) c) :
    IsIso (into (Scheme.pointSmallEtale s) (palEnv T) U x) := by
  let Φ := Scheme.pointSmallEtale s
  let f : Fib Φ (palEnv T) ⟶ HS (Allow (around T U)) :=
    Φ.presheafFiberDesc (P := palEnv T) (fun V y => incHS (h V y)) (by intro _ _ _ _; rfl)
  have hf (V) (y : MkPt T s V) : into Φ (palEnv T) V y ≫ f = incHS (h V y) :=
    Φ.toPresheafFiber_presheafFiberDesc _ _ _ _
  refine ⟨⟨f,hf U x,?_⟩⟩
  apply Φ.presheafFiber_hom_ext
  intro V y
  erw [← Category.assoc,hf,Category.comp_id]
  obtain ⟨W,z,a,b,ha,hb⟩ := common T s x y
  have h₁ := Φ.toPresheafFiber_w a z (palEnv T)
  have h₂ := Φ.toPresheafFiber_w b z (palEnv T)
  change Φ.fiber.map a z = x at ha
  change Φ.fiber.map b z = y at hb
  rw [ha] at h₁
  rw [hb] at h₂
  exact (congrArg (incHS (h V y) ≫ ·) h₁.symm).trans
    ((Category.assoc _ _ _).symm.trans h₂)

def forgetPal (F : Type u) [Field F] : palette F ⟶ LP Δ[0] (Small F) where
  app X := SSet.stdSimplex.isTerminalObj₀.from _ ≫ cnst _ _
  naturality _ _ _ := by
    erw [← Category.assoc,SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]

lemma pal_weak (F : Type u) [Field F] : localEquiv (Small F) (forgetPal F) := by
  intro T Ω _ _ s
  obtain ⟨U,x,hp,h⟩ := maximalColor T s
  let a : HS (Allow (around T U)) ⟶ (stalk (Small F) T s).obj (palette F) :=
    into (Scheme.pointSmallEtale s) (palEnv T) U x
  let b := valStalk (Δ[0] : SSet.{u+1}) T s
  have : IsIso a := palIso T s U x h
  let f := (stalk (Small F) T s).map (forgetPal F)
  exact weak_sq (inv a) b (g := a ≫ f ≫ b) (IsIso.inv_hom_id_assoc _ _) (hsWeak hp _)

end Palette

section Extra
variable {F : Type u} [Field F]
lemma mixed_range {T : ObjS F} (h : Allow T 0) (k : Allow T 1) :
    ∃ i, ∀ t, T.obj.hom t = pt F none ∨ T.obj.hom t = pt F (some i) := by
  obtain ⟨j,hj,r⟩ := h
  obtain ⟨b,hb,s⟩ := k
  cases j with
  | graph _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hj)
  | row n =>
  cases b with
  | row _ => exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hb)
  | graph f =>
  refine ⟨(n,f n),fun t => ?_⟩
  obtain ⟨a,ha⟩ := r t
  obtain ⟨b,hb⟩ := s t
  obtain ⟨p,rfl⟩ := pt_surj F a
  obtain ⟨q,rfl⟩ := pt_surj F b
  rw [arm_pt] at ha hb
  rw [← ha]
  have e := pt_inj F (ha.trans hb.symm)
  cases p with
  | none => exact Or.inl rfl
  | some a =>
    right
    cases q with
    | none => contradiction
    | some b =>
      change some (n,Nat.pairEquiv a) = some (Nat.pairEquiv b,f (Nat.pairEquiv b)) at e
      simp only [Option.some.injEq,Prod.mk.injEq] at e
      exact congrArg (pt F) (congrArg some (Prod.ext rfl (e.2.trans (congrArg f e.1.symm))))

lemma end_loop (n : D) : edgeLoop.{u}.app n (tint 1) = edgeLoop.app n (tint 0) := by
  let a : (Δ[0] : SSet.{u}).obj n :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coequalizer.condition d0.{u} d1).symm n) a

lemma two_colors {T : ObjS F} {n : D} (x : (HS.{u+1} (Allow T)).obj n)
    (h : edgeLoop.app n x.val ≠ edgeLoop.app n (tint 0)) : Allow T 0 ∧ Allow T 1 := by
  have aux (i j : Fin 2) (e : i ≠ j) (h' : ¬Allow T i) : x.val = tint j := by
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    have a : (SSet.stdSimplex.asOrderHom x.val k : Fin 2) ≠ i :=
      fun eq => h' (eq ▸ x.property k)
    change (SSet.stdSimplex.asOrderHom x.val k : Fin 2) = j
    omega
  constructor
  · by_contra hn
    exact h ((congrArg (edgeLoop.app n) (aux 0 1 (by decide) hn)).trans (end_loop n))
  · by_contra hn
    exact h (congrArg (edgeLoop.app n) (aux 1 0 (by decide) hn))

open scoped Classical in
def readLoop (T : ObjS F) {n : D} (x : (HS.{u+1} (Allow T)).obj n) (t : T.obj.left) :=
  if T.obj.hom t = pt F none then edgeLoop.app n x.val else edgeLoop.app n (tint 0)

lemma lc_loop (T : ObjS F) {n : D} (x : (HS.{u+1} (Allow T)).obj n) :
    IsLocallyConstant (readLoop T x) := by
  classical
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  by_cases h : edgeLoop.app n x.val = edgeLoop.app n (tint 0)
  · exact Eventually.of_forall (fun y => by simp [readLoop,h])
  obtain ⟨i,e⟩ := mixed_range (two_colors x h).1 (two_colors x h).2
  by_cases k : T.obj.hom t = pt F none
  · have hne : T.obj.hom t ≠ pt F (some i) := by rw [k]; exact (pt_inj F).ne (by simp)
    filter_upwards [T.obj.hom.continuous.continuousAt.preimage_mem_nhds
      ((closed_point F (some i)).isOpen_compl.mem_nhds hne)] with y hy
    have hv := (e y).resolve_right hy
    simp [readLoop,hv,k]
  · filter_upwards [T.obj.hom.continuous.continuousAt.preimage_mem_nhds
      ((closed_point F none).isOpen_compl.mem_nhds k)] with y hy
    have hv : T.obj.hom y ≠ pt F none := hy
    simp [readLoop,hv,k]

def draw (T : ObjS F) : HS.{u+1} (Allow T) ⟶ sectionsS LoopS T.obj.left where
  app _ := ↾fun x => ⟨readLoop T x,lc_loop T x⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext; intro x
    apply LocallyConstant.ext; intro t
    change readLoop T ((HS (Allow T)).map a x) t = LoopS.map a (readLoop T x t)
    unfold readLoop
    split
    · exact natApp edgeLoop a x.val
    · exact natApp edgeLoop a (tint 0)

def paint (F : Type u) [Field F] : palette F ⟶ LP LoopS (Small F) where
  app T := draw T.unop
  naturality X Y f := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
    apply LocallyConstant.ext; intro t
    change readLoop Y.unop (((palette F).map f).app n x) t =
      readLoop X.unop x (f.unop.hom.left t)
    have e : f.unop.hom.left ≫ X.unop.obj.hom = Y.unop.obj.hom := Over.w f.unop.hom
    unfold readLoop
    rw [← Scheme.Hom.comp_apply,e]
    rfl

end Extra

section WindingClass
variable {F : Type u} [Field F] [IsSepClosed F] {R : Sieve (Base F)}
    (hp : Points R) (t : Chart R) (K : SSet.{u+1})

lemma rd_const {n : D} (w : K.obj n → ℤ) (z : (Stem t (LP K R)).obj n) :
    rd hp t (LP K R) (n := n)
      (fun _ y => w ((value K (default : Pt F)).app n y)) z = 0 := by
  obtain ⟨U,x,y,rfl⟩ := represent (geom F) (Penv t (LP K R)) n z
  rw [rd_into]
  apply Germ.coe_eq.mpr
  change LocallyConstant U.left (K.obj n) at y
  filter_upwards [(ls x).fac,(ls x).tend.eventually
    (y.isLocallyConstant.eventually_eq (x.left (default : Pt F)))] with i hi he
  erw [reading_eq _ _ _ _ _ _ _ _ hi]
  exact sub_eq_zero.mpr (congrArg w he)

def windZ (F : Type u) [Field F] : sectionsS LoopS (Pt F) ⟶ test ℤ :=
  value LoopS (default : Pt F) ≫ winding

lemma windShift :
    Shift (baseZ _ 0) (dz hp t (LP LoopS R) (fun _ => windZ F)) 0 := by
  intro n z
  refine ⟨rfl,fun i j => ?_⟩
  erw [dz_val]
  exact (rd_const hp t LoopS (n := n) (fun x => (mat winding n x).val i j) z).trans
    (show (0 : Co) = 0 + 0 - 0 by simp)

abbrev origin (F : Type u) [Field F] := LP (Δ[0] : SSet.{u+1}) (Big F)
abbrev target (F : Type u) [Field F] := LP LoopS (Big F)

def windRaw (F : Type u) [Field F] [IsSepClosed F] : (SM (target F)).Raw :=
  ⟨fun _ => windZ F,0,fun j => windShift (ptSm F) (branch F j)⟩

lemma windGood (F : Type u) [Field F] [IsSepClosed F] :
    Good (Probe.cls (windRaw F)) :=
  ⟨windRaw F,rfl,0,windShift (ptAll F) (whole F ()),fun j _ => map_zero (reidx j)⟩

end WindingClass

section Obstruction
variable (F : Type u) [Field F] [IsSepClosed F]
abbrev palP := smP (palette F)
abbrev palK (p : Pts) := Kpt (ptSm F) (palette F) p

omit [IsSepClosed F] in
lemma allCols (p : Pts) (c : Fin 2) : Allow (ObjR (ptSm F p)) c := by
  obtain ⟨j,q,h,e⟩ : ∃ j q, shade j = c ∧ ixP j q = p := by
    fin_cases c
    · cases p with
      | none => exact ⟨.row 0,none,rfl,rfl⟩
      | some i =>
        obtain ⟨a,ha⟩ := hits i
        exact ⟨.row i.1,some a,rfl,congrArg some ha⟩
    · cases p with
      | none => exact ⟨.graph id,none,rfl,rfl⟩
      | some i =>
        refine ⟨.graph (fun _ => i.2),some (Nat.pairEquiv.symm i.1),rfl,?_⟩
        change some (Nat.pairEquiv (Nat.pairEquiv.symm i.1),i.2) = some i
        rw [Equiv.apply_symm_apply]
  refine ⟨j,h,fun t => ⟨pt F q,?_⟩⟩
  change arm F j _ = point F p t
  change Pt F at t
  rw [arm_pt,e,Subsingleton.elim t default]
  rfl

def pin (p : Pts) (c : Fin 2) : V (palK F p) := colV c (allCols F p c)
def seg (p : Pts) : (palK F p) _⦋1⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _),fun i => allCols F p i⟩

abbrev forgetPull := ppull (ptSm F) (branch F) (forgetPal F)
abbrev paintPull := ppull (ptSm F) (branch F) (paint F)
abbrev ink := (paintPull F).raw (windRaw F)

def jump : Pts → ℤ
| none => 1
| some _ => 0

lemma ink_edge (p : Pts) : (mat ((ink F).z p) _ (seg F p)).val 0 1 = jump p := by
  classical
  let x : (Δ[1] : SSet.{u+1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have h (z : (Δ[1] : SSet.{u+1}) _⦋1⦌) :
      (mat winding _ (edgeLoop.app _ z)).val 0 1 =
      (mat (shift (baseZ _ 0) weight) _ z).val 0 1 := by
    rw [← winding_edge]
    rfl
  change (mat winding _ (readLoop (ObjR (ptSm F p)) (seg F p) (default : Pt F))).val 0 1 = _
  unfold readLoop
  change (mat winding _ (if pt F p = pt F none then edgeLoop.app _ x else
      edgeLoop.app _ (tint 0))).val 0 1 = _
  cases p with
  | none =>
    rw [if_pos rfl,h]
    rfl
  | some i =>
    rw [if_neg ((pt_inj F).ne (by simp)),h]
    rfl

lemma zero_mat {X : SSet.{u}} (c : Z X ℤ) (h : Subsingleton (X _⦋1⦌)) (x : X _⦋1⦌) :
    (mat c _ x).val 0 1 = 0 := by
  let y := vert (X := X) x 0
  let a := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have e := val_nat c a y 0 1
  rw [h.elim (X.map a y) x] at e
  exact e.trans (Mat.diag _ _)

lemma unitVal (n : D) (x y : (Δ[0] : SSet.{u}).obj n) : x = y :=
  SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

variable {F}
lemma point_eq (y : (SM (origin F)).Raw) (a : Bs (palP F).K)
    (ha : ∀ p, Shift (((forgetPull F).raw y).z p) ((ink F).z p) (a p)) (p : Pts) :
    a p (pin F p 1) - a p (pin F p 0) = jump p := by
  have hh : Subsingleton (((SM (origin F)).K p) _⦋1⦌) := by
    constructor
    intro x y
    apply LocallyConstant.ext
    intro t
    exact unitVal (op ⦋1⦌) _ _
  have h : (mat (((forgetPull F).raw y).z p) _ (seg F p)).val 0 1 = 0 :=
    zero_mat (y.z p) hh _
  have e := ((ha p _ (seg F p)).2 0 1)
  rw [ink_edge,h,zero_add] at e
  exact e.symm

variable (F)
abbrev startEt := Scheme.Etale.mk (𝟙 (Base F))
abbrev startMark : Mark (startEt F) := Over.homMk (point F none) (Category.comp_id _)
def token (j : Br) : V (At (palette F) (env (branch F j) (startEt F))) :=
  colV (shade j) (P := Allow (env (branch F j) (startEt F)))
    ⟨j,rfl,fun x => ⟨x,rfl⟩⟩

def seed (j : Br) : V ((palP F).L j) :=
  (into (geom F) (Penv (branch F j) (palette F)) _ (startMark F)).app _ (token F j)

lemma branch_read (a : Bs (palP F).K) (j : Br) :
    (palP F).db a j (seed F j) = Germ.ofFun (fun i =>
      a (some (ix j i)) (pin F _ (shade j)) - a none (pin F _ (shade j))) := by
  change rd (ptSm F) (branch F j) (palette F) (n := op ⦋0⦌) a
    ((into (geom F) (Penv (branch F j) (palette F)) _ (startMark F)).app _ (token F j)) = _
  erw [rd_into]
  apply Germ.coe_eq.mpr
  filter_upwards [(ls (startMark F)).fac] with i hi
  erw [reading_eq _ _ _ _ _ _ _ _ hi]
  rfl

lemma unique_stem {R : Sieve (Base F)} (t : Chart R) (x y : V (Stem t (LP Δ[0] R))) :
    x = y := by
  let e := valStalk (Δ[0] : SSet.{u+1}) (ObjR t.hr) (point F none)
  exact (isIso_iff_bijective (e.app (op ⦋0⦌))).mp inferInstance |>.injective
    (unitVal (op ⦋0⦌) _ _)

def startV : V (SL (origin F)) :=
  (constStalk (Δ[0] : SSet.{u+1}) (topObj F) (point F none)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

-- 在每一行选一个满足行等式的点，再对这些点组成的函数图使用图等式。
lemma impossible (a : Pts → Fin 2 → ℤ) (b : Co)
    (h : ∀ p, a p 1 - a p 0 = jump p)
    (e : ∀ j, (0 : Co) = reidx j b + Germ.ofFun
      (fun i => a (some (ix j i)) (shade j) - a none (shade j))) : False := by
  induction b using Germ.inductionOn with
  | _ b =>
    have eq (j : Br) : ∀ᶠ i in cofinite, (0 : ℤ) =
        b (ix j i) + (a (some (ix j i)) (shade j) - a none (shade j)) :=
      Germ.coe_eq.mp (e j)
    choose g hg using fun n => (eq (.row n)).exists
    let f : ℕ → ℕ := fun n => Nat.pairEquiv (g n)
    obtain ⟨i,hi⟩ := (eq (.graph f)).exists
    let n := Nat.pairEquiv i
    let p := (n,f n)
    have h₀ : 0 = b p + (a (some p) 0 - a none 0) := hg n
    have h₁ : 0 = b p + (a (some p) 1 - a none 1) := hi
    have h₂ : a none 1 - a none 0 = 1 := h none
    have h₃ : a (some p) 1 - a (some p) 0 = 0 := h (some p)
    omega

lemma obstruction (y : (SM (origin F)).Raw) (h : Extends y)
    (e : Probe.Rel ((forgetPull F).raw y) (ink F)) : False := by
  obtain ⟨b,_,hb⟩ := h
  obtain ⟨a,ha,eq⟩ := e
  refine impossible (fun p i => a p (pin F p i)) (b (startV F)) (point_eq y a ha) ?_
  intro j
  have hh := congrFun (congrFun eq j) (seed F j)
  change (0 : Co) = y.b j ((smap (branch F j) (forgetPal F)).app _ (seed F j)) +
    (palP F).db a j (seed F j) at hh
  have hm := (hb j (startV F)).trans (congrArg (y.b j)
    (unique_stem F (branch F j) _ ((smap (branch F j) (forgetPal F)).app _ (seed F j))))
  exact hh.trans (congrArg₂ (· + ·) hm.symm (branch_read F a j))

end Obstruction

section Failure
variable (F : Type u) [Field F] [IsSepClosed F]

lemma no_map (a : (QA F).obj (origin F) ⟶ (QA F).obj (target F))
    (h : (QS F).map (forgetPal F) ≫ (restrictH F).map a = (QS F).map (paint F)) : False := by
  let x := Probe.cls (windRaw F)
  obtain ⟨y,e,hy⟩ := good_all a x (windGood F)
  have eq := congrArg (fun g : (QS F).obj (palette F) ⟶ (QS F).obj (LP LoopS (Small F)) =>
    ((detH F).map g).unop x) h
  erw [CategoryTheory.Functor.map_comp] at eq
  change ((detH F).map ((QS F).map (forgetPal F))).unop (acts a x) =
    ((detH F).map ((QS F).map (paint F))).unop x at eq
  rw [e] at eq
  have he : (forgetPull F).run (Probe.cls y) = (paintPull F).run x :=
    (det_on_map (forgetPal F) (Probe.cls y)).symm.trans (eq.trans (det_on_map (paint F) x))
  exact obstruction F y hy (Quotient.exact he)

lemma no_descent (h : descent 1 (cover F)) : False := by
  let r := (etaleSheaves (Big F) 1).ι ⋙ restrictH F
  have : r.Full := h.1
  let A : (etaleSheaves (Big F) 1).FullSubcategory :=
    ⟨(QA F).obj (origin F),lp_sheaf _ zero_retr⟩
  let B : (etaleSheaves (Big F) 1).FullSubcategory :=
    ⟨(QA F).obj (target F),lp_sheaf _ loop_retr⟩
  let i := Localization.isoOfHom (QS F) (localEquiv (Small F)) (forgetPal F) (pal_weak F)
  let g : r.obj A ⟶ r.obj B := i.inv ≫ (QS F).map (paint F)
  obtain ⟨a,ha⟩ := r.map_surjective g
  apply no_map F a.hom
  change i.hom ≫ r.map a = _
  rw [ha]
  exact i.hom_inv_id_assoc _

end Failure
end Counter376573
open Counter376573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376573.main) := by
  intro h
  let F := AlgebraicClosure (ULift ℚ)
  exact no_descent F (h 1 le_rfl _ _ (cover F) (univ F) (𝟙 _) (𝟙 _) (cover F) IsPullback.of_id_snd)

