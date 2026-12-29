import OMAStatements.S_mo_515303

namespace ChainModel
open FirstOrder OMA.S_mo_515303 ZFSet Classical
noncomputable section
abbrev Z := ZFSet.{0}

-- Use separate tags for the integer chain and for the sets built over it.
def atom (i : ℤ) : Z := pair ∅ (Ordinal.toZFSet (Encodable.encode i : ℕ))
def node (s : Z) : Z := pair {∅} s

lemma atom_inj : Function.Injective atom := fun _ _ h =>
  Encodable.encode_injective (Nat.cast_injective (Ordinal.toZFSet_injective (pair_inj.mp h).2))

lemma node_ne_atom (a : Z) (i : ℤ) : node a ≠ atom i := fun h => by
  simpa using ZFSet.ext_iff.mp (pair_inj.mp h).1 ∅

-- A singleton whose element is a chain point is already the next chain point.
def pack (s : Z) : Z := if h : ∃ i, s = {atom i} then atom (h.choose + 1) else node s

lemma pack_single (i : ℤ) : pack {atom i} = atom (i + 1) := by
  have h : ∃ j, ({atom i} : Z) = {atom j} := ⟨i, rfl⟩
  rw [pack, dif_pos h, ← atom_inj (singleton_injective h.choose_spec)]

lemma pack_eq_atom {s : Z} {i : ℤ} : pack s = atom i ↔ s = {atom (i - 1)} := by
  refine ⟨fun h => ?_, fun h => by rw [h, pack_single, sub_add_cancel]⟩
  by_cases hs : ∃ j, s = {atom j}
  · obtain ⟨j, rfl⟩ := hs
    rw [pack_single] at h
    simp [← atom_inj h]
  · rw [pack, dif_neg hs] at h
    exact (node_ne_atom s i h).elim

lemma pack_node {s : Z} (h : ∀ i, pack s ≠ atom i) : pack s = node s := by
  rw [pack, dif_neg]
  exact fun ⟨i, e⟩ => h (i+1) (e ▸ pack_single i)

lemma pack_inj : Function.Injective pack := by
  intro a b e
  by_cases h : ∃ i, pack a = atom i
  · obtain ⟨i, h⟩ := h
    rw [pack_eq_atom.mp h, pack_eq_atom.mp (e.symm.trans h)]
  rw [not_exists] at h
  have h' : ∀ i, pack b ≠ atom i := e ▸ h
  exact (pair_inj.mp <| (pack_node h).symm.trans <| e.trans <| pack_node h').2

def kids (x : Z) : Z := Function.invFun pack x
@[simp] lemma kids_pack (s : Z) : kids (pack s) = s := Function.leftInverse_invFun pack_inj s
@[simp] lemma kids_atom (i : ℤ) : kids (atom i) = {atom (i - 1)} := by
  rw [← pack_eq_atom.mpr (Eq.refl {atom (i - 1)}), kids_pack]

instance {n F} : Definable n F := allZFSetDefinable _

lemma img_congr {f g : Z → Z} {a : Z} (h : ∀ x ∈ a, f x = g x) : image f a = image g a :=
  SetLike.coe_injective (by simpa using Set.image_congr h)

def layer (D : Z) : ℕ → Z
  | 0 => D
  | n + 1 => layer D n ∪ image pack (layer D n).powerset

lemma layer_step (D : Z) (n : ℕ) : layer D n ⊆ layer D (n+1) := fun _ hx =>
  mem_union.mpr (.inl hx)

lemma pack_layer {D s : Z} {n : ℕ} (h : s ⊆ layer D n) : pack s ∈ layer D (n+1) :=
  mem_union.mpr (.inr (mem_image.mpr ⟨s, mem_powerset.mpr h, rfl⟩))

lemma layer_ind {D : Z} {P : ℕ → Z → Prop} (hD : ∀ x ∈ D, P 0 x) (hU : ∀ n x, P n x → P (n+1) x)
    (hP : ∀ n s, s ⊆ layer D n → (∀ y ∈ layer D n, P n y) → P (n+1) (pack s)) :
    ∀ n x, x ∈ layer D n → P n x := by
  intro n
  induction n with
  | zero => exact hD
  | succ n ih =>
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hU n x (ih x hx)
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact hP n s (mem_powerset.mp hs) ih

-- The middle floor contains every finite ordinal code; the upper tower collects them.
def tower (D : Z) : Z := iUnion (layer D)
def seeds : Z := range atom
def floor : Z := tower seeds
abbrev room : Z := tower floor
abbrev U : Type := Shrink.{0} ({x : Z // x ∈ room})

lemma mem_tower {D x : Z} : x ∈ tower D ↔ ∃ n, x ∈ layer D n := mem_iUnion

lemma tower_ind {D : Z} {P : Z → Prop} (hD : ∀ x ∈ D, P x)
    (hP : ∀ s : Z, (∀ y ∈ s, P y) → P (pack s)) : ∀ x ∈ tower D, P x := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_tower.mp hx
  exact layer_ind (P := fun _ => P) hD (fun _ _ => id) (fun _ s hs ih => hP s fun y hy => ih y (hs hy)) n x hn

lemma room_ind {P : Z → Prop} (hA : ∀ i, P (atom i)) (hP : ∀ s, (∀ y ∈ s, P y) → P (pack s)) :
    ∀ x ∈ room, P x :=
  tower_ind (tower_ind (fun x hx => by obtain ⟨i,rfl⟩ := mem_range.mp hx; exact hA i) hP) hP

lemma rep : ∀ x ∈ room, pack (kids x) = x :=
  room_ind (fun i => pack_eq_atom.mpr (kids_atom i)) fun _ _ => by rw [kids_pack]

lemma layer_down {D : Z} (hD : ∀ x ∈ D, kids x ⊆ D) : ∀ n x, x ∈ layer D n → kids x ⊆ layer D n :=
  layer_ind hD (fun n _ h => h.trans (layer_step D n)) fun n s hs _ => by
    rw [kids_pack]; exact hs.trans (layer_step D n)

lemma tower_down {D : Z} (hD : ∀ x ∈ D, kids x ⊆ D) : ∀ x ∈ tower D, kids x ⊆ tower D := by
  intro x hx y hy
  obtain ⟨n,hn⟩ := mem_tower.mp hx
  exact mem_tower.mpr ⟨n,layer_down hD n x hn hy⟩

lemma down_floor : ∀ x ∈ floor, kids x ⊆ floor := by
  refine tower_down fun x hx y hy => ?_
  obtain ⟨i,rfl⟩ := mem_range.mp hx
  rw [kids_atom, mem_singleton] at hy
  subst hy
  exact mem_range_self _

lemma down_room : ∀ x ∈ room, kids x ⊆ room := tower_down down_floor

lemma rank_node {s y : Z} (hy : y ∈ s) : y.rank < (node s).rank :=
  (rank_lt_of_mem hy).trans <| (rank_lt_of_mem (x := {{∅}, s}) (by simp)).trans <|
    rank_lt_of_mem (by simp [node, pair])

-- Extend integer translation recursively, stopping at the tagged chain points.
def shift (k : ℤ) (x : Z) : Z :=
  if h : ∃ i, x = atom i then atom (h.choose + k)
  else pack (image (fun y => if _ : y.rank < x.rank then shift k y else y) (kids x))
termination_by x.rank

@[simp] lemma shift_atom (k i : ℤ) : shift k (atom i) = atom (i + k) := by
  have h : ∃ j, atom i = atom j := ⟨i,rfl⟩
  rw [shift, dif_pos h, ← atom_inj h.choose_spec]

lemma shift_pack (k : ℤ) (s : Z) : shift k (pack s) = pack (image (shift k) s) := by
  by_cases h : ∃ i, pack s = atom i
  · obtain ⟨i,h⟩ := h
    have e : image (shift k) {atom (i - 1)} = {atom (i + k - 1)} := by
      ext; simp [eq_comm, sub_add_eq_add_sub]
    rw [h, pack_eq_atom.mp h, e, shift_atom]
    exact (pack_eq_atom.mpr rfl).symm
  · rw [shift, dif_neg h, kids_pack]
    congr 1
    refine img_congr fun y hy => dif_pos ?_
    rw [pack_node (not_exists.mp h)]
    exact rank_node hy

lemma shift_mem_tower (k : ℤ) {D : Z} (hD : ∀ x ∈ D, shift k x ∈ D) :
    ∀ x ∈ tower D, shift k x ∈ tower D := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_tower.mp hx
  refine mem_tower.mpr ⟨n, layer_ind (P := fun n x => shift k x ∈ layer D n) hD
    (fun n _ h => layer_step D n h) (fun n s hs ih => ?_) n x hn⟩
  rw [shift_pack]
  refine pack_layer fun y hy => ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact ih z (hs hz)

lemma shift_mem (k : ℤ) {x : Z} (hx : x ∈ room) : shift k x ∈ room :=
  shift_mem_tower k (shift_mem_tower k fun a ha => by
    obtain ⟨i,rfl⟩ := mem_range.mp ha
    rw [shift_atom]; exact mem_range_self _) x hx

lemma shift_inv (k : ℤ) : ∀ x ∈ room, shift (-k) (shift k x) = x := by
  refine room_ind (fun i => by simp) fun s hs => ?_
  rw [shift_pack, shift_pack]
  congr 1
  ext a
  simp only [mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨c,hc,e⟩ => (hs c hc).symm.trans e ▸ hc, fun h => ⟨a,h,hs a h⟩⟩

def val (x : U) : Z := ((equivShrink _).symm x).val
lemma val_mem (x : U) : val x ∈ room := ((equivShrink _).symm x).property
def make (x : Z) (h : x ∈ room) : U := equivShrink _ ⟨x,h⟩
@[simp] lemma val_make (x : Z) (h : x ∈ room) : val (make x h) = x := by simp [val, make]
lemma val_inj : Function.Injective val := fun _ _ h => (equivShrink _).symm.injective (Subtype.ext h)
lemma surj {y : Z} (h : y ∈ room) : ∃ a : U, val a = y := ⟨_, val_make y h⟩

instance graphU : membershipLanguage.Structure U where
  RelMap | .adj => fun v => val (v 0) ∈ kids (val (v 1))

lemma mem_model {a x : U} : x ∈ members a ↔ val x ∈ kids (val a) := Iff.rfl

lemma sub_model (a b : U) : members a ⊆ members b ↔ kids (val a) ⊆ kids (val b) := by
  refine ⟨fun h z hz => ?_, fun h x => @h (val x)⟩
  obtain ⟨c,rfl⟩ := surj (down_room _ (val_mem a) hz)
  exact @h c hz

lemma exists_members (n : ℕ) (p : U → Prop) (hp : ∀ z, p z → val z ∈ layer floor n) :
    ∃ a : U, ∀ z : U, z ∈ members a ↔ p z := by
  have hs : (layer floor n).sep (fun y => ∃ z, val z = y ∧ p z) ⊆ layer floor n :=
    fun _ h => (mem_sep.mp h).1
  refine ⟨make _ (mem_tower.mpr ⟨n+1,pack_layer hs⟩), fun z => ?_⟩
  rw [mem_model, val_make, kids_pack, mem_sep]
  exact ⟨fun ⟨_,w,e,h⟩ => val_inj e ▸ h, fun h => ⟨hp _ h,z,rfl,h⟩⟩

def bag : ℕ → Z
  | 0 => ∅
  | n+1 => insert (pack (bag n)) (bag n)

lemma bag_layer (n : ℕ) : bag n ⊆ layer seeds n := by
  induction n with
  | zero => simp [bag]
  | succ n ih =>
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact pack_layer ih
    · exact layer_step seeds n (ih hz)

lemma infinityU : ∃ i e : U, (∀ z : U, z ∉ members e) ∧ e ∈ members i ∧
    ∀ x ∈ members i, ∃ s ∈ members i, ∀ z : U, z ∈ members s ↔ z ∈ members x ∨ z = x := by
  have hb (n : ℕ) : pack (bag n) ∈ floor := mem_tower.mpr ⟨n+1,pack_layer (bag_layer n)⟩
  obtain ⟨i,hi⟩ := exists_members 0 (fun z => ∃ n, pack (bag n) = val z) fun _ ⟨n,e⟩ => e ▸ hb n
  let num (n : ℕ) := make (pack (bag n)) (mem_tower.mpr ⟨0,hb n⟩)
  have hv (n : ℕ) : val (num n) = pack (bag n) := val_make _ _
  refine ⟨i, num 0, fun z => by simp [mem_model,hv,bag], (hi _).mpr ⟨0,(hv 0).symm⟩, fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := (hi x).mp hx
  refine ⟨num (n+1), (hi _).mpr ⟨n+1,(hv _).symm⟩, fun z => ?_⟩
  simp only [mem_model,hv,← hn,kids_pack,bag,mem_insert_iff]
  rw [hn,val_inj.eq_iff,or_comm]

def Reach (z x : Z) : Prop := Relation.TransGen (fun y b : Z => y ∈ kids b) z x

lemma reach_closed {z x s : Z} (h : Reach z x)
    (hx : kids x ⊆ s) (hs : ∀ y ∈ s, kids y ⊆ s) : z ∈ s := by
  induction h with
  | single e => exact hx e
  | tail _ e ih => exact ih (hs _ (hx e))

lemma tcU (x : U) : ∃ t : U, IsTransitiveClosure x t ∧
    ∀ z : U, z ∈ members t ↔ Reach (val z) (val x) := by
  obtain ⟨n,hn⟩ := mem_tower.mp (val_mem x)
  obtain ⟨t,ht⟩ := exists_members n (fun z => Reach (val z) (val x))
    fun _ h => reach_closed h (layer_down down_floor n _ hn) (layer_down down_floor n)
  refine ⟨t, ⟨fun y hy z hz => (ht z).mpr (.head (mem_model.mp hz) ((ht y).mp hy)),
    fun y hy => (ht y).mpr (.single hy), fun u hu hxu z hz =>
    mem_model.mpr (reach_closed ((ht z).mp hz) ((sub_model x u).mp hxu) fun y hy => ?_)⟩, ht⟩
  obtain ⟨a,rfl⟩ := surj (down_room _ (val_mem u) hy)
  exact (sub_model a u).mp (hu a hy)

lemma in_tc {z x : U} : InTransitiveClosure z x ↔ Reach (val z) (val x) := by
  obtain ⟨t,ht,h⟩ := tcU x
  exact ⟨fun ⟨_,hu,hzu⟩ => (h z).mp (hu.2.2 t ht.1 ht.2.1 hzu), fun hz => ⟨t,ht,(h z).mpr hz⟩⟩

def One (x : Z) : Prop := ∃ y : Z, kids x = {y}

lemma single_model (x : U) : SingletonSet x ↔ One (val x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨val y, ?_⟩
    ext z
    rw [mem_singleton]
    refine ⟨fun hz => ?_, fun e => e ▸ mem_model.mp hy⟩
    obtain ⟨d,rfl⟩ := surj (down_room _ (val_mem x) hz)
    rw [h d hz]
  · rintro ⟨y,hy⟩
    obtain ⟨d,rfl⟩ := surj (y := y) (down_room _ (val_mem x) (by simp [hy]))
    exact ⟨d, by simp [mem_model,hy], fun z hz => val_inj (by simpa [mem_model,hy] using hz)⟩

lemma hered_atom : ∀ x ∈ room, One x → (∀ z, Reach z x → One z) → ∃ i, x = atom i := by
  refine room_ind (fun i _ _ => ⟨i,rfl⟩) fun s ih ⟨y,hy⟩ h => ?_
  rw [kids_pack] at hy
  subst hy
  have e : Reach y (pack {y}) := .single (by simp)
  obtain ⟨i,rfl⟩ := ih y (by simp) (h _ e) fun z hz => h z (hz.trans e)
  exact ⟨i+1, pack_single i⟩

lemma atom_reach {x z : Z} (h : Reach z x) : ∀ i, x = atom i → ∃ j, z = atom j ∧ j < i := by
  induction h with
  | single e =>
    rintro i rfl
    exact ⟨i-1, by simpa using e, by omega⟩
  | tail _ e ih =>
    rintro i rfl
    obtain ⟨j,hj,hlt⟩ := ih (i-1) (by simpa using e)
    exact ⟨j,hj,by omega⟩

lemma ahs_atom {x : U} {i : ℤ} (hx : val x = atom i) : AHS x := by
  have one (y : U) (j : ℤ) (h : val y = atom j) : SingletonSet y :=
    (single_model y).mpr (h ▸ ⟨_, kids_atom j⟩)
  refine ⟨one x i hx, fun y hy => ?_⟩
  obtain ⟨j,hj,_⟩ := atom_reach (in_tc.mp hy) i hx
  refine ⟨one y j hj, fun hy' => ?_⟩
  obtain ⟨k,hk,hlt⟩ := atom_reach (in_tc.mp hy') j hj
  exact hlt.ne (atom_inj (hk.symm.trans hj))

lemma only_atoms {x : U} (hx : AHS x) : ∃ i, val x = atom i :=
  hered_atom _ (val_mem x) ((single_model x).mp hx.1) fun z hz => by
    obtain ⟨a,rfl⟩ := surj (reach_closed hz (down_room _ (val_mem x)) down_room)
    exact (single_model a).mp (hx.2 a (in_tc.mpr hz)).1

lemma shift_rel (k : ℤ) {x y : Z} (hx : x ∈ room) (hy : y ∈ room) :
    shift k y ∈ kids (shift k x) ↔ y ∈ kids x := by
  conv_lhs => rw [← rep x hx, shift_pack, kids_pack, mem_image]
  refine ⟨fun ⟨z,hz,e⟩ => ?_, fun h => ⟨y,h,rfl⟩⟩
  have := congrArg (shift (-k)) e
  rw [shift_inv k _ (down_room _ hx hz), shift_inv k y hy] at this
  exact this ▸ hz

def aut (k : ℤ) : U ≃[membershipLanguage] U where
  toFun x := make (shift k (val x)) (shift_mem k (val_mem x))
  invFun x := make (shift (-k) (val x)) (shift_mem (-k) (val_mem x))
  left_inv x := val_inj (by simp [shift_inv k _ (val_mem x)])
  right_inv x := val_inj (by simpa using shift_inv (-k) _ (val_mem x))
  map_rel'
  | .adj, v => show val (make _ _) ∈ kids (val (make _ _)) ↔ val (v 0) ∈ kids (val (v 1)) by
      simpa using shift_rel k (val_mem (v 1)) (val_mem (v 0))

lemma schemaU : @ModelsSchema U graphU := by
  intro φ x hx y hy
  obtain ⟨i,hi⟩ := only_atoms hx
  have hxy : aut (-1) x = y := val_inj <| by
    change val (make _ _) = val y
    rw [val_make,hi,shift_atom]
    exact (show val y = atom (i-1) by simpa [mem_model,hi] using hy).symm
  simpa [Function.comp_def,hxy] using
    (Language.StrongHomClass.realize_formula (aut (-1)) φ (v := fun _ => x)).symm

lemma baseU : @ModelsBase U graphU := by
  refine ⟨fun a b h => val_inj ?_, ?_, fun a b => ?_, fun a => ?_, fun a => ?_, infinityU,
    fun n φ p a => ?_, fun x => (tcU x).imp fun _ => And.left,
    _, ahs_atom (val_make (atom 0) (mem_tower.mpr ⟨0, mem_tower.mpr ⟨0, mem_range_self _⟩⟩))⟩
  · rw [← rep _ (val_mem a), ← rep _ (val_mem b),
      ((sub_model a b).mp fun _ => (h _).mp).antisymm ((sub_model b a).mp fun _ => (h _).mpr)]
  · obtain ⟨e,he⟩ := exists_members 0 (fun _ => False) fun _ h => h.elim
    exact ⟨e,fun z => (he z).mp⟩
  · obtain ⟨m,hm⟩ := mem_tower.mp (val_mem a)
    obtain ⟨n,hn⟩ := mem_tower.mp (val_mem b)
    have mono := monotone_nat_of_le_succ (layer_step floor)
    refine exists_members (max m n) _ ?_
    rintro z (rfl | rfl)
    exacts [mono (le_max_left m n) hm, mono (le_max_right m n) hn]
  · obtain ⟨n,hn⟩ := mem_tower.mp (val_mem a)
    exact exists_members n _ fun _ ⟨_,hy,hz⟩ =>
      layer_down down_floor n _ (layer_down down_floor n _ hn (mem_model.mp hy)) (mem_model.mp hz)
  · obtain ⟨n,hn⟩ := mem_tower.mp (val_mem a)
    refine exists_members (n+1) _ fun z hz => ?_
    rw [← rep _ (val_mem z)]
    exact pack_layer (((sub_model z a).mp hz).trans (layer_down down_floor n _ hn))
  · obtain ⟨m,hm⟩ := mem_tower.mp (val_mem a)
    exact exists_members m _ fun _ hx => layer_down down_floor m _ hm (mem_model.mp hx.1)

end
end ChainModel

theorem OMA.solution : type_of% @OMA.S_mo_515303.main := by
  exact ⟨fun _ => ⟨ChainModel.U,ChainModel.graphU,ChainModel.baseU,ChainModel.schemaU⟩,
    fun ⟨M, s, h, _⟩ => ⟨M, s, h⟩⟩
