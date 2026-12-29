import OMAStatements.S_mo_478787
import Mathlib

-- Problem: mo-478787
-- Credit: @apullin (the owner of the agent is credited as the solver)
open FirstOrder OMA.S_mo_478787
noncomputable section
namespace Chains

abbrev G := Equiv.Perm ℕ

-- At depth zero we read a chain label. Each extra depth reveals one layer of sets.
-- We keep all relabelings so that the group acts simply by translation.
def D : ℕ → Type
  | 0 => ℕ × ℤ
  | n+1 => Set (D n)

structure X where
  val : G → (n : ℕ) → D n

instance : MulAction G X where
  smul g x := ⟨fun h => x.val (h * g)⟩
  one_smul x := by change X.mk (fun h => x.val (h * 1)) = x; simp
  mul_smul g h x := by
    change X.mk (fun k => x.val (k * (g * h))) = X.mk (fun k => x.val (k * g * h))
    simp [mul_assoc]

def tower (i : ℕ) (z : ℤ) : (n : ℕ) → D n
  | 0 => (i,z)
  | n+1 => ({tower i (z-1) n} : Set (D n))

def atom (i : ℕ) (z : ℤ) : X := ⟨fun g => tower (g i) z⟩

theorem act_atom (g : G) (i z) : g • atom i z = atom (g i) z := rfl

theorem atom_eq {i j z w} (h : atom i z = atom j w) : i = j ∧ z = w :=
  Prod.mk.inj (show (i,z) = (j,w) from congrArg (fun x : X => x.val 1 0) h)

-- A singleton is assigned the successor label. This makes packing the unique
-- child of a chain node reproduce that very node, including at depth zero.
def head (s : Set (ℕ × ℤ)) : ℕ × ℤ :=
  let a := Function.invFun (fun p : ℕ × ℤ => ({p} : Set (ℕ × ℤ))) s
  (a.1, a.2 + 1)

def base (g : G) (x : X) : ℕ × ℤ := x.val g 0

def pack (s : Set X) : X := ⟨fun g n => match n with
  | 0 => head (base g '' s)
  | n+1 => (fun x : X => x.val g n) '' s⟩

theorem pack_atom (i z) : pack {atom i (z-1)} = atom i z := by
  apply congrArg X.mk
  funext g n
  cases n with
  | zero =>
    have hi : Function.Injective (fun p : ℕ × ℤ => ({p} : Set (ℕ × ℤ))) :=
      fun _ _ h => Set.singleton_injective h
    change head (base g '' {atom i (z-1)}) = (g i,z)
    rw [Set.image_singleton]
    change head {(g i, z-1)} = (g i,z)
    unfold head
    rw [Function.leftInverse_invFun hi (g i, z-1)]
    simp
  | succ n =>
    change (fun x : X => x.val g n) '' {atom i (z-1)} = ({tower (g i) (z-1) n} : Set (D n))
    rw [Set.image_singleton]
    rfl

def move {Y : Type} [MulAction G Y] (g : G) (s : Set Y) := (fun x => g • x) '' s

theorem act_pack (g : G) (s : Set X) : g • pack s = pack (move g s) := by
  apply congrArg X.mk
  funext h n
  cases n <;> simp only [pack, move, Set.image_image] <;> rfl

-- The levels are cumulative. No quotient is needed: observation at depth n
-- in the identity labeling already separates all objects at level n.
def level : ℕ → Set X
  | 0 => {x | ∃ i z, x = atom i z}
  | n+1 => {x | ∃ s ⊆ level n, x = pack s}

theorem level_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    rintro _ ⟨i,z,rfl⟩
    exact ⟨{atom i (z-1)}, Set.singleton_subset_iff.mpr ⟨i,_,rfl⟩, (pack_atom i z).symm⟩
  | succ n ih =>
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs.trans ih,rfl⟩

theorem act_level (g : G) {n x} (h : x ∈ level n) : g • x ∈ level n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,z,rfl⟩ := h
    exact ⟨g i,z,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs,rfl⟩ := h
    refine ⟨move g s, ?_, act_pack g s⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ih (hs hy)

theorem separates (n : ℕ) : Set.InjOn (fun x : X => x.val 1 n) (level n) := by
  induction n with
  | zero =>
    rintro _ ⟨i,z,rfl⟩ _ ⟨j,w,rfl⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,z) = (j,w) from h)
    rfl
  | succ n ih =>
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    let f := fun x : X => x.val 1 n
    change f '' s = f '' t at h
    apply congrArg pack
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := (show f x ∈ f '' t by rw [← h]; exact Set.mem_image_of_mem f hx)
      exact ih (ht hy) (hs hx) e ▸ hy
    · intro hx
      obtain ⟨y,hy,e⟩ := (show f x ∈ f '' s by rw [h]; exact Set.mem_image_of_mem f hx)
      exact ih (hs hy) (ht hx) e ▸ hy

def Bdd (s : Set X) := ∃ n, s ⊆ level n

theorem pack_inj {s t} (hs : Bdd s) (ht : Bdd t) (e : pack s = pack t) : s = t := by
  obtain ⟨n,hn⟩ := hs
  obtain ⟨m,hm⟩ := ht
  have h := separates (max n m)
  have a := hn.trans (level_mono (le_max_left n m))
  have b := hm.trans (level_mono (le_max_right n m))
  let f := fun x : X => x.val 1 (max n m)
  have eq : f '' s = f '' t := congrArg (fun x : X => x.val 1 (max n m + 1)) e
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := (show f x ∈ f '' t by rw [← eq]; exact Set.mem_image_of_mem f hx)
    exact h (b hy) (a hx) he ▸ hy
  · intro hx
    obtain ⟨y,hy,he⟩ := (show f x ∈ f '' s by rw [eq]; exact Set.mem_image_of_mem f hx)
    exact h (a hy) (b hx) he ▸ hy


abbrev F := Finset ℕ
def Fix (a : F) (g : G) : Prop := ∀ i ∈ a, g i = i

theorem Fix.sub {a b g} (h : Fix b g) (e : a ⊆ b) : Fix a g := fun i hi => h i (e hi)

theorem Fix.inv {a g} (h : Fix a g) : Fix a g⁻¹ := by
  intro i hi
  exact g.symm_apply_eq.mpr (h i hi).symm

theorem Fix.mul {a g k} (h : Fix a g) (l : Fix a k) : Fix a (g*k) := by
  intro i hi
  rw [Equiv.Perm.mul_apply, l i hi, h i hi]

theorem Fix.conj {a : F} {g k : G} (h : Fix (a.image g.symm) k) :
    Fix a (g*k*g⁻¹) := by
  intro i hi
  change g (k (g.symm i)) = i
  rw [h _ (Finset.mem_image_of_mem g.symm hi), g.apply_symm_apply]

section
variable {Y : Type} [MulAction G Y]

def SupBy (a : F) (x : Y) := ∀ g : G, Fix a g → g • x = x

def Stable (a : F) (s : Set Y) := ∀ g : G, Fix a g → ∀ x ∈ s, g • x ∈ s

-- Finitely many orbits even after naming any finite list of labels.
-- The representatives must be members, but the whole orbit need not be.
def SmallSet (s : Set Y) : Prop :=
  ∀ a : F, ∃ t : Set Y, t.Finite ∧ t ⊆ s ∧
    ∀ x ∈ s, ∃ y ∈ t, ∃ g : G, Fix a g ∧ g • y = x

theorem stable_eq {a : F} {s : Set Y} (hs : Stable a s) {g : G} (h : Fix a g) :
    move g s = s := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hs g h y hy
  · intro hx
    exact ⟨_,hs _ h.inv _ hx,smul_inv_smul g x⟩

theorem small_fin {s : Set Y} (hs : s.Finite) : SmallSet s := by
  exact fun _ => ⟨s,hs,Set.Subset.rfl,fun x hx => ⟨x,hx,1,fun _ _ => rfl,one_smul G x⟩⟩

theorem SmallSet.move_set {s : Set Y} (hs : SmallSet s) (g : G) : SmallSet (move g s) := by
  intro a
  obtain ⟨t,ht,hts,htc⟩ := hs (a.image g.symm)
  refine ⟨move g t, ht.image _, Set.image_mono hts, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,k,hk,rfl⟩ := htc x hx
  exact ⟨_, Set.mem_image_of_mem _ hy, _, hk.conj, by simp [mul_smul]⟩

theorem Stable.move_set {a : F} {s : Set Y} (hs : Stable a s) (g : G) :
    Stable (a.image g) (move g s) := by
  rintro k hk _ ⟨x,hx,rfl⟩
  have h : Fix a (g⁻¹*k*g) := by
    intro i hi
    change g.symm (k (g i)) = i
    rw [hk _ (Finset.mem_image_of_mem g hi), g.symm_apply_apply]
  exact ⟨_, hs _ h _ hx, by simp [mul_smul]⟩

theorem SmallSet.fixed {s : Set Y} (hs : SmallSet s) (a : F) :
    {x ∈ s | SupBy a x}.Finite := by
  obtain ⟨t,ht,_,hc⟩ := hs a
  apply ht.subset
  rintro x ⟨hx,he⟩
  obtain ⟨y,hy,g,hg,rfl⟩ := hc x hx
  rwa [← he _ hg.inv, inv_smul_smul]

end


-- Close the chains under supported collections with finite orbit covers.
-- A cover also gives a uniform bound on the levels of the children.
inductive Good : X → Prop
  | chain (i z) : Good (atom i z)
  | node (s : Set X) (a : F) (hs : Stable a s) (hf : SmallSet s)
      (hg : ∀ x ∈ s, Good x) : Good (pack s)

theorem Good.act {x : X} (h : Good x) (g : G) : Good (g • x) := by
  induction h with
  | chain i z => exact .chain (g i) z
  | node s a hs hf _ ih =>
    rw [act_pack]
    apply Good.node _ _ (hs.move_set g) (hf.move_set g)
    rintro _ ⟨x,hx,rfl⟩
    exact ih x hx

theorem Good.support {x : X} (h : Good x) : ∃ a, SupBy a x := by
  cases h with
  | chain i z =>
    exact ⟨{i},fun g hg => by rw [act_atom, hg i (by simp)]⟩
  | node s a hs =>
    exact ⟨a,fun g hg => by rw [act_pack, stable_eq hs hg]⟩

theorem bounded {s : Set X} (hs : SmallSet s) (h : ∀ x ∈ s, ∃ n, x ∈ level n) : Bdd s := by
  obtain ⟨t,ht,hts,hc⟩ := hs ∅
  choose! f hf using h
  obtain ⟨n,hn⟩ := (ht.image f).bddAbove
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨y,hy,g,_,rfl⟩ := hc x hx
  exact act_level g (level_mono (hn (Set.mem_image_of_mem f hy)) (hf y (hts hy)))

theorem Good.rank {x : X} (h : Good x) : ∃ n, x ∈ level n := by
  induction h with
  | chain i z => exact ⟨0,i,z,rfl⟩
  | node s a hs hf _ ih =>
    obtain ⟨n,hn⟩ := bounded hf ih
    exact ⟨n+1,s,hn,rfl⟩

def M := {x : X // Good x}

instance : MulAction G M where
  smul g x := ⟨g • x.val,x.property.act g⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

theorem support (x : M) : ∃ a, SupBy a x := by
  obtain ⟨a,ha⟩ := x.property.support
  exact ⟨a,fun g hg => Subtype.ext (ha g hg)⟩

def A (i : ℕ) (z : ℤ) : M := ⟨atom i z,.chain i z⟩

theorem act_A (g : G) (i z) : g • A i z = A (g i) z := rfl

def raw (s : Set M) := (fun x : M => x.val) '' s

theorem raw_good {s x} (h : x ∈ raw s) : Good x := by
  obtain ⟨y,_,rfl⟩ := h
  exact y.property

theorem mem_raw {x : M} {s : Set M} : x.val ∈ raw s ↔ x ∈ s := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (show y = x from Subtype.ext e) ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem raw_move (g : G) (s : Set M) : raw (move g s) = move g (raw s) := by
  simp only [move,raw,Set.image_image]
  rfl

theorem raw_small {s : Set M} (h : SmallSet s) : SmallSet (raw s) := by
  intro a
  obtain ⟨t,ht,hts,hc⟩ := h a
  refine ⟨raw t,ht.image _,Set.image_mono hts,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g,hg,rfl⟩ := hc x hx
  exact ⟨_,mem_raw.mpr hy,g,hg,rfl⟩

theorem raw_bdd {s : Set M} (h : SmallSet s) : Bdd (raw s) :=
  bounded (raw_small h) fun _ hx => (raw_good hx).rank


theorem unpack (x : M) : ∃ s : Set M, SmallSet s ∧ pack (raw s) = x.val := by
  obtain ⟨x,h⟩ := x
  cases h with
  | chain i z =>
    refine ⟨{A i (z-1)}, small_fin (Set.finite_singleton _), ?_⟩
    rw [raw, Set.image_singleton]
    exact pack_atom i z
  | node s a hs hf hg =>
    let u := {y : M | y.val ∈ s}
    have hu : raw u = s := by
      ext y
      exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun hy => ⟨⟨y,hg y hy⟩,hy,rfl⟩⟩
    refine ⟨u,?_,congrArg pack hu⟩
    intro b
    obtain ⟨t,ht,hts,hc⟩ := hf b
    refine ⟨{y : M | y.val ∈ t}, ht.preimage (f := fun x : M => x.val)
      (fun _ _ _ _ e => Subtype.ext e),fun _ hy => hts hy,?_⟩
    intro y hy
    obtain ⟨v,hv,g,hg',he⟩ := hc _ hy
    exact ⟨⟨v,hg v (hts hv)⟩,hv,g,hg',Subtype.ext he⟩

def el (x : M) : Set M := (unpack x).choose
theorem small (x : M) : SmallSet (el x) := (unpack x).choose_spec.1
theorem rep (x : M) : pack (raw (el x)) = x.val := (unpack x).choose_spec.2

theorem el_eq {x : M} {s : Set M} (hs : SmallSet s) (e : pack (raw s) = x.val) : el x = s := by
  have h := pack_inj (raw_bdd (small x)) (raw_bdd hs) ((rep x).trans e.symm)
  ext y
  rw [← mem_raw,h,mem_raw]

theorem el_A (i z) : el (A i z) = {A i (z-1)} := by
  apply el_eq (small_fin (Set.finite_singleton _))
  rw [raw, Set.image_singleton]
  exact pack_atom i z

theorem el_move (g : G) (x : M) : el (g • x) = move g (el x) := by
  apply el_eq ((small x).move_set g)
  rw [raw_move, ← act_pack,rep]
  rfl

theorem mem_act (g : G) {x y : M} : g • x ∈ el (g • y) ↔ x ∈ el y := by
  rw [el_move]
  constructor
  · rintro ⟨z,hz,e⟩
    exact MulAction.injective g e ▸ hz
  · exact fun hx => ⟨x,hx,rfl⟩

def ExistsSet (s : Set M) := ∃ x, el x = s

theorem build {a s} (hs : Stable a s) (hf : SmallSet s) : ExistsSet s := by
  have h : Stable a (raw s) := by
    rintro g hg _ ⟨x,hx,rfl⟩
    exact mem_raw.mpr (hs g hg _ hx)
  exact ⟨⟨pack (raw s),.node _ _ h (raw_small hf) (fun _ hx => raw_good hx)⟩,el_eq hf rfl⟩

theorem fixed_el {x : M} {a} (h : SupBy a x) : Stable a (el x) := by
  intro g hg y hy
  exact h g hg ▸ (mem_act g).mpr hy


theorem support_family {ι : Type} [Finite ι] (p : ι → M) :
    ∃ a : F, ∀ i, SupBy a (p i) := by
  classical
  letI := Fintype.ofFinite ι
  choose f hf using fun i => support (p i)
  exact ⟨Finset.univ.biUnion f,fun i g hg =>
    hf i g (hg.sub (Finset.subset_biUnion_of_mem f (Finset.mem_univ i)))⟩

theorem build_fin {s : Set M} (h : s.Finite) : ExistsSet s := by
  haveI := h.to_subtype
  obtain ⟨a,ha⟩ := support_family (fun x : s => x.val)
  exact build (a := a) (fun g hg x hx => by rw [ha ⟨x,hx⟩ g hg]; exact hx) (small_fin h)

-- The common construction for union and both schemas: pull an output back
-- to a representative of its input, then use the cover of that fiber.
theorem bind (x : M) (r : M → Set M) (a : F)
    (hr : ∀ g : G, Fix a g → ∀ y z, z ∈ r y → g • z ∈ r (g • y))
    (hf : ∀ y ∈ el x, SmallSet (r y)) :
    ExistsSet {z | ∃ y ∈ el x, z ∈ r y} := by
  obtain ⟨b,hb⟩ := support x
  apply build (a := a ∪ b)
  · rintro g hg z ⟨y,hy,hz⟩
    exact ⟨_,fixed_el hb _ (hg.sub Finset.subset_union_right) _ hy,
      hr g (hg.sub Finset.subset_union_left) y z hz⟩
  intro c
  obtain ⟨t,ht,hts,hc⟩ := small x (c ∪ a)
  choose! u hu hus huc using fun y hy => hf y (hts hy) c
  refine ⟨⋃ y ∈ t, u y,ht.biUnion hu,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hz⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨y,hts hy,hus y hy hz⟩
  rintro z ⟨y,hy,hz⟩
  obtain ⟨w,hw,g,hg,rfl⟩ := hc y hy
  have hh := hr _ (hg.sub Finset.subset_union_right).inv _ _ hz
  rw [inv_smul_smul] at hh
  obtain ⟨v,hv,k,hk,e⟩ := huc w hw _ hh
  exact ⟨v,Set.mem_iUnion₂.mpr ⟨w,hw,hv⟩,g*k,(hg.sub Finset.subset_union_left).mul hk,
    by rw [mul_smul,e,smul_inv_smul]⟩

instance model : membershipLanguage.Structure M where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r => match r with
    | MembershipSymbol.mem => fun p => p 0 ∈ el (p 1)

theorem extensional : ModelsExtensionality M := by
  intro x y h
  apply Subtype.ext
  rw [← rep x, ← rep y, Set.ext (show ∀ z, z ∈ el x ↔ z ∈ el y from h)]

theorem pair : ModelsPairing M := by
  intro x y
  obtain ⟨z,hz⟩ := build_fin (Set.finite_singleton y |>.insert x)
  exact ⟨z,fun t => show t ∈ el z ↔ t = x ∨ t = y by rw [hz]; rfl⟩

theorem union_ax : ModelsUnion M := by
  intro x
  obtain ⟨z,hz⟩ := bind x el ∅ (fun g _ _ _ h => (mem_act g).mpr h) (fun y _ => small y)
  exact ⟨z,fun t => Set.ext_iff.mp hz t⟩


def aut (g : G) : membershipLanguage.Equiv M M where
  toEquiv := MulAction.toPerm g
  map_fun' := fun {_} f => Empty.elim f
  map_rel' := by
    intro n r
    cases r
    exact fun x => mem_act g

theorem realize {k} (φ : membershipLanguage.BoundedFormula Empty k) (p : Fin k → M) (g : G) :
    φ.Realize Empty.elim (aut g ∘ p) ↔ φ.Realize Empty.elim p := by
  have h : aut g ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e => nomatch e
  rw [← Language.StrongHomClass.realize_boundedFormula (aut g) φ
    (v := Empty.elim) (xs := p),h]

theorem replacement : ModelsReplacement M := by
  intro k φ p x unique
  obtain ⟨a,ha⟩ := support_family p
  refine (bind x (fun y => {z | φ.Realize Empty.elim (Fin.snoc (Fin.snoc p y) z)}) a ?_ ?_).imp
    (fun _ h z => Set.ext_iff.mp h z)
  · intro g hg y z h
    have e : aut g ∘ p = p := funext fun i => ha i g hg
    have t := (realize φ (Fin.snoc (Fin.snoc p y) z) g).mpr h
    rw [Fin.comp_snoc,Fin.comp_snoc,e] at t
    exact t
  · intro y hy
    apply small_fin
    apply Set.Subsingleton.finite
    exact fun u hu v hv => unique y hy u v hu hv

theorem separation : ModelsSeparation M := by
  intro k φ p x
  obtain ⟨a,ha⟩ := support_family p
  let r := fun y : M => {z : M | z = y ∧ φ.Realize Empty.elim (Fin.snoc p y)}
  have ex : ExistsSet {z | ∃ y ∈ el x, z ∈ r y} := by
    apply bind x r a
    · rintro g hg y z ⟨rfl,h⟩
      have e : aut g ∘ p = p := funext fun i => ha i g hg
      have t := (realize φ (Fin.snoc p z) g).mpr h
      rw [Fin.comp_snoc,e] at t
      exact ⟨rfl,t⟩
    · exact fun y _ => small_fin ((Set.finite_singleton y).subset fun _ h => h.1)
  obtain ⟨u,hu⟩ := ex
  refine ⟨u, fun z => ?_⟩
  change z ∈ el u ↔ z ∈ el x ∧ _
  simp [hu,r]


theorem descend {x y : M} {n : ℕ} (hx : x.val ∈ level (n+1)) (hy : y ∈ el x) :
    y.val ∈ level n := by
  obtain ⟨s,hs,e⟩ := hx
  have eq := pack_inj (raw_bdd (small x)) ⟨n,hs⟩ ((rep x).trans e)
  exact hs (eq ▸ mem_raw.mpr hy)

theorem zero_level {x : M} (h : x.val ∈ level 0) : ∃ i z, x = A i z := by
  obtain ⟨i,z,e⟩ := h
  exact ⟨i,z,Subtype.ext e⟩

-- A collection without a minimal member reaches a chain by finite descent.
-- It must then contain arbitrarily low labels, contradicting its finite cover.
theorem regular : ModelsRegularity M := by
  classical
  intro x hx
  change ∃ y ∈ el x, ∀ z, ¬ (z ∈ el y ∧ z ∈ el x)
  by_contra! bad
  obtain ⟨y,hy⟩ := hx
  have down : ∀ w ∈ el x, ∃ z ∈ el w, z ∈ el x := bad
  have ha : ∃ i k, A i k ∈ el x := by
    obtain ⟨n,hn⟩ := y.property.rank
    change y ∈ el x at hy
    induction n generalizing y with
    | zero =>
      obtain ⟨i,k,rfl⟩ := zero_level hn
      exact ⟨i,k,hy⟩
    | succ n ih =>
      obtain ⟨w,hw,h⟩ := down y hy
      exact ih w (descend hn hw) h
  obtain ⟨t,ht,_,hc⟩ := small x ∅
  let height (v : M) := (base 1 v.val).2
  obtain ⟨b,hb⟩ := (ht.image height).bddBelow
  have lower : ∀ i k, A i k ∈ el x → b ≤ k := by
    intro i k h
    obtain ⟨v,hv,g,_,he⟩ := hc _ h
    have eq : v = A (g⁻¹ i) k := by
      rw [← inv_smul_smul g v,he,act_A]
    subst v
    exact hb (Set.mem_image_of_mem height hv)
  obtain ⟨i,k,hk⟩ := ha
  have step : ∀ n : ℕ, A i (k-n) ∈ el x := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      obtain ⟨w,hw,h⟩ := down _ ih
      rw [el_A,Set.mem_singleton_iff] at hw
      rw [hw] at h
      simpa [sub_sub] using h
  have := lower _ _ (step (k-b+1).toNat)
  omega


-- No chain node is transitive. Ordinals therefore admit induction on level.
theorem ordinal_fixed (x : M) (hx : IsVonNeumannOrdinal M x) (g : G) : g • x = x := by
  obtain ⟨n,hn⟩ := x.property.rank
  induction n generalizing x with
  | zero =>
    obtain ⟨i,z,rfl⟩ := zero_level hn
    have hm (k : ℤ) : A i (k-1) ∈ el (A i k) := by rw [el_A]; rfl
    have h : A i (z-1-1) ∈ el (A i z) := hx.1 _ _ (hm z) (hm (z-1))
    rw [el_A,Set.mem_singleton_iff] at h
    have := (atom_eq (congrArg (fun x : M => x.val) h)).2
    omega
  | succ n ih =>
    have h : ∀ y ∈ el x, g • y = y := by
      intro y hy
      exact ih y ⟨hx.2 _ hy,fun z hz => hx.2 _ (hx.1 y z hy hz)⟩ (descend hn hy)
    apply extensional
    intro z
    change z ∈ el (g • x) ↔ z ∈ el x
    rw [el_move]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change g • y ∈ el x
      rwa [h y hy]
    · exact fun hz => ⟨z,hz,h z hz⟩

theorem ordinal_finite (x : M) (hx : IsVonNeumannOrdinal M x) : (el x).Finite := by
  apply ((small x).fixed ∅).subset
  intro y hy
  exact ⟨hy,fun g _ => ordinal_fixed y
    ⟨hx.2 _ hy,fun z hz => hx.2 _ (hx.1 y z hy hz)⟩ g⟩

theorem family : ExistsSet (Set.range (fun i => A i 0)) := by
  apply build (a := ∅)
  · rintro g _ _ ⟨i,rfl⟩
    exact ⟨g i,rfl⟩
  intro a
  obtain ⟨j,hj⟩ := a.finite_toSet.exists_notMem
  let f := fun i => A i 0
  refine ⟨f '' insert j (a : Set ℕ), (a.finite_toSet.insert j).image f,
    Set.image_subset_range _ _, ?_⟩
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ a
  · exact ⟨f i,⟨i,Or.inr hi,rfl⟩,1,fun _ _ => rfl,one_smul G _⟩
  refine ⟨f j,⟨j,Or.inl rfl,rfl⟩,Equiv.swap j i,?_,?_⟩
  · exact fun k hk => Equiv.swap_apply_of_ne_of_ne
      (fun e => hj (e ▸ hk)) (fun e => hi (e ▸ hk))
  · rw [show f j = A j 0 from rfl, act_A, Equiv.swap_apply_left]


theorem move_pair {p x y : M} (h : IsUnorderedPair M p x y) (g : G) :
    IsUnorderedPair M (g • p) (g • x) (g • y) := by
  intro z
  obtain ⟨w,rfl⟩ := (MulAction.toPerm g : Equiv.Perm M).surjective z
  change g • w ∈ el (g • p) ↔ g • w = g • x ∨ g • w = g • y
  rw [mem_act, (MulAction.injective g).eq_iff, (MulAction.injective g).eq_iff]
  exact h w

theorem move_op {q x y : M} (h : IsOrderedPair M q x y) (g : G) :
    IsOrderedPair M (g • q) (g • x) (g • y) := by
  obtain ⟨s,p,hs,hp,hq⟩ := h
  exact ⟨_,_,move_pair hs g,move_pair hp g,move_pair hq g⟩

theorem pair_unique {p p' x y : M} (h : IsUnorderedPair M p x y)
    (h' : IsUnorderedPair M p' x y) : p = p' :=
  extensional p p' fun z => (h z).trans (h' z).symm

theorem diag {q x : M} (h : IsOrderedPair M q x x) {a b : M} (e : IsOrderedPair M q a b) :
    a = x ∧ b = x := by
  obtain ⟨s,p,hs,hp,hq⟩ := h
  obtain ⟨t,u,ht,hu,he⟩ := e
  have hh : u = s := ((hq u).mp ((he u).mpr (Or.inr rfl))).elim id
    (fun h => h.trans (pair_unique hp hs))
  subst u
  exact ⟨or_self_iff.mp ((hs a).mp ((hu a).mpr (Or.inl rfl))),
    or_self_iff.mp ((hs b).mp ((hu b).mpr (Or.inr rfl)))⟩

theorem op_unique {q q' x y : M} (h : IsOrderedPair M q x y)
    (h' : IsOrderedPair M q' x y) : q = q' := by
  obtain ⟨s,p,hs,hp,hq⟩ := h
  obtain ⟨t,u,ht,hu,he⟩ := h'
  obtain rfl := pair_unique hs ht
  obtain rfl := pair_unique hp hu
  exact pair_unique hq he

theorem id_inj {x y : M} (hxy : el x ⊆ el y) : InjectsInto M x y := by
  obtain ⟨f,hf⟩ := bind x (fun a => {q | IsOrderedPair M q a a}) ∅
    (fun g _ _ _ h => move_op h g)
    (fun _ _ => small_fin (Set.Subsingleton.finite (fun _ h _ h' => op_unique h h')))
  have mem (q : M) : IsMem M q f ↔ ∃ a ∈ el x, IsOrderedPair M q a a := Set.ext_iff.mp hf q
  refine ⟨f,?_,?_,?_⟩
  · intro q hq
    obtain ⟨a,ha,e⟩ := (mem q).mp hq
    exact ⟨a,a,ha,hxy ha,e⟩
  · intro a ha
    obtain ⟨s,hs⟩ := pair a a
    obtain ⟨q,hq⟩ := pair s s
    have e : IsOrderedPair M q a a := ⟨s,s,hs,hs,hq⟩
    refine ⟨a,hxy ha,⟨q,(mem q).mpr ⟨a,ha,e⟩,e⟩,?_⟩
    intro b v hv h
    obtain ⟨u,_,hu⟩ := (mem v).mp hv
    exact (diag hu h).2.trans (diag hu h).1.symm
  · intro a c b q v hq hv h e
    obtain ⟨u,_,hu⟩ := (mem q).mp hq
    obtain ⟨w,_,hw⟩ := (mem v).mp hv
    exact ((diag hu h).1.trans (diag hu h).2.symm).trans
      ((diag hw e).2.trans (diag hw e).1.symm)


instance : Nonempty M := ⟨A 0 0⟩

theorem weak : ModelsWeakInfinity M := by
  obtain ⟨x,hx⟩ := family
  refine ⟨x,?_⟩
  rintro n hn ⟨f,hf⟩
  have ht : ∀ a ∈ el x, ∃ b ∈ el n, ∃ q ∈ el f, IsOrderedPair M q a b :=
    fun a ha => (hf.2.1 a ha).imp fun _ h => ⟨h.1,h.2.1⟩
  choose! u hu hv using ht
  have hi : Set.InjOn u (el x) := by
    intro a ha b hb he
    obtain ⟨q,hq,e⟩ := hv a ha
    obtain ⟨r,hr,d⟩ := hv b hb
    rw [he] at e
    exact hf.2.2 _ _ _ _ _ hq hr e d
  have hfin := Set.Finite.of_injOn (show Set.MapsTo u (el x) (el n) from fun _ h => hu _ h)
    hi (ordinal_finite n hn.1)
  rw [hx] at hfin
  exact Set.infinite_range_of_injective (fun i j e =>
    (atom_eq (congrArg (fun x : M => x.val) e)).1) hfin

-- Restrict to members fixed by the common stabilizer of the graph and the requested point.
theorem onto {f x y : M} (h : IsInjectionSet M f x y) (sub : el y ⊆ el x)
    (b : M) (hb : b ∈ el x) :
    b ∈ el y ∧ ∃ a q : M, a ∈ el x ∧ q ∈ el f ∧ IsOrderedPair M q a b := by
  obtain ⟨s,hs⟩ := support f
  obtain ⟨t,ht⟩ := support b
  let u := {a ∈ el x | SupBy (s ∪ t) a}
  haveI : Finite u := ((small x).fixed (s ∪ t)).to_subtype
  have tot : ∀ a : u, ∃ c : u, c.val ∈ el y ∧ ∃ q ∈ el f, IsOrderedPair M q a.val c.val := by
    intro a
    obtain ⟨c,hc,⟨q,hq,he⟩,hu⟩ := h.2.1 a.val a.property.1
    have hfix : SupBy (s ∪ t) c := by
      intro g hg
      have e := move_op he g
      rw [a.property.2 g hg] at e
      exact hu _ _ (fixed_el hs g (hg.sub Finset.subset_union_left) q hq) e
    exact ⟨⟨c,sub hc,hfix⟩,hc,q,hq,he⟩
  choose v hv hw using tot
  have hi : Function.Injective v := by
    intro a c e
    obtain ⟨q,hq,he⟩ := hw a
    obtain ⟨r,hr,hd⟩ := hw c
    rw [e] at he
    exact Subtype.ext (h.2.2 _ _ _ _ _ hq hr he hd)
  let p : u := ⟨b,hb,fun g hg => ht g (hg.sub Finset.subset_union_right)⟩
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi p
  have he := hv a
  obtain ⟨q,hq,hp⟩ := hw a
  rw [ha] at he hp
  exact ⟨he,a.val,q,a.property.1,hq,hp⟩


theorem dedekind : ModelsAllDedekindFinite M :=
  fun _ _ h b hb => (onto h Set.Subset.rfl b hb).2

theorem unbounded_ax : ModelsUnboundedCardinality M := by
  intro x
  obtain ⟨s,hs⟩ := pair x x
  have hxs := (hs x).mpr (Or.inl rfl)
  have hxx : x ∉ el x := by
    obtain ⟨z,hz,h⟩ := regular s ⟨x,hxs⟩
    have ez : z = x := or_self_iff.mp ((hs z).mp hz)
    subst z
    exact fun e => h x ⟨e,hxs⟩
  obtain ⟨p,hp⟩ := pair x s
  obtain ⟨y,hy⟩ := union_ax p
  have sub : el x ⊆ el y :=
    fun z hz => (hy z).mpr ⟨x,(hp x).mpr (Or.inl rfl),hz⟩
  have hx : x ∈ el y := (hy x).mpr ⟨s,(hp s).mpr (Or.inr rfl),hxs⟩
  refine ⟨y,id_inj sub,?_⟩
  rintro ⟨f,hf⟩
  exact hxx (onto hf sub x hx).1

theorem empty_ax : ModelsEmptySet M := by
  obtain ⟨e,he⟩ := build_fin (Set.finite_empty : (∅ : Set M).Finite)
  exact ⟨e,fun z => show z ∉ el e by rw [he]; simp⟩

end Chains

open Chains

theorem OMA.solution : type_of% @OMA.S_mo_478787.main := by
  exact ⟨M,inferInstance,model,⟨extensional,empty_ax,pair,union_ax,regular,
    separation,replacement,weak,unbounded_ax⟩,dedekind⟩

