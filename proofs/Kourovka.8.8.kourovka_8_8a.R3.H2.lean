import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R3
import Mathlib

/-
Adapted from Nilradical v2.0.0, Kourovka 21.80 (including 21.79),
https://github.com/alunik/kourovka-lean/tree/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem2180
Based on the labelled line of Hyde, Lodha, Navas and Rivas and the
encoding methods of Le Roux and Mann, and Belk, Hyde and Matucci.
Ported to the OMA Mathlib revision and reorganized for Kourovka 8.8a.
-/

-- Chart
section
namespace K2180.Recursion
open Set
noncomputable section
abbrev Line := ℝ ≃o ℝ
structure Chart where
  fn : ℝ → ℝ
  sign : StrictMono fn ∨ StrictAnti fn
  cont : Continuous fn
instance : CoeFun Chart (fun _ => ℝ → ℝ) := ⟨Chart.fn⟩
namespace Chart
end Chart
end
end K2180.Recursion
end

-- Interval
section
namespace K2180.Recursion
open Set
noncomputable section
variable {α β : Type*}
namespace Chart
def interval (a b : ℝ) (h : a < b) : Chart where
  fn x := (a + b + (b-a) * (orderIsoIooNegOneOne ℝ x : ℝ)) / 2
  sign := .inl (by
    intro x y hxy
    have h₁ : (orderIsoIooNegOneOne ℝ x : ℝ) < (orderIsoIooNegOneOne ℝ y : ℝ) :=
      (orderIsoIooNegOneOne ℝ).strictMono hxy
    exact div_lt_div_of_pos_right (add_lt_add_right
      (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) _) (by norm_num))
  cont := by
    have h₁ : Continuous (fun x => (orderIsoIooNegOneOne ℝ x : ℝ)) :=
      continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous
    fun_prop
theorem interval_mem (a b : ℝ) (h : a < b) (x : ℝ) :
    interval a b h x ∈ Ioo a b := by
  let y := orderIsoIooNegOneOne ℝ x
  change (a+b+(b-a)*(y:ℝ))/2 ∈ Ioo a b
  have hl := mul_lt_mul_of_pos_left y.property.1 (sub_pos.mpr h)
  have hu := mul_lt_mul_of_pos_left y.property.2 (sub_pos.mpr h)
  constructor <;> linarith
end Chart
end
end K2180.Recursion
end

-- Enlargement
section
namespace K2180.Recursion
open Set
noncomputable section
structure Enlargement where
  π : ℝ → ℝ
  mono : Monotone π
  onto : Function.Surjective π
  maps : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  proj : ∀ {f g}, maps f g → ∀ x, π (g x) = f (π x)
  comp : ∀ {f f' g g'}, maps f f' → maps g g' → maps (f ∘ g) (f' ∘ g')
  unique : ∀ {f g g'}, maps f g → maps f g' → g = g'
end
end K2180.Recursion
end

-- Cover
section
namespace K2180
open Recursion Set
noncomputable section
structure Cover extends Enlargement where
  unit : maps id id
  germ : ∀ {f g f' g' : ℝ → ℝ}, maps f f' → maps g g' →
    ∀ U : Set ℝ, IsOpen U → EqOn f g U → EqOn f' g' (π ⁻¹' U)
  shifts : ∀ n : ℤ, maps (fun x => x + (n : ℝ) / 2) (fun x => x + (n : ℝ) / 2)
  flips : ∀ n : ℤ, maps (fun x => (n : ℝ) / 2 - x) (fun x => (n : ℝ) / 2 - x)
  inverse : ∀ {f g : Line}, maps f g → maps f.symm g.symm
end
end K2180
end

-- Register
section
namespace K2180
open Recursion Set
structure Register where
  charts : Set Chart
  lines : Set Line
  small : charts.Countable
  few : lines.Countable
def Register.Lifted (G : Register) (L : Cover) :=
  (∀ c ∈ G.charts, ∃ d : Chart, L.maps c d) ∧ (∀ f ∈ G.lines, ∃ g : Line, L.maps f g)
end K2180
end

-- K2180.TransportCuts
section
namespace K2180.Transport
def GapMatch (f g : ℝ ≃o ℝ) (a b c d : ℝ) : Prop :=
  ∃ F : Set.Icc a b ≃o Set.Icc c d, ∀ x : Set.Icc a b,
    ∃ y : Set.Icc a b, f x = (y : ℝ) ∧ g (F x) = (F y : ℝ)
end K2180.Transport
end

-- K2180.Inflation
section
noncomputable section
namespace K2180.Inflation
open Set
variable {G : Type} [Group G]
abbrev Act (G X : Type) [Group G] [LinearOrder X] := G →* (X ≃o X)
theorem act_mul {X : Type} [LinearOrder X] (ρ : Act G X) (g h : G) (x : X) :
    ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl
@[simp] theorem act_one {X : Type} [LinearOrder X] (ρ : Act G X) (x : X) :
    ρ 1 x = x := by rw [map_one]; rfl
variable {X : Type} [LinearOrder X]
def restrictAct (ρ : Act G X) (S : Set X) (hs : ∀ g x, x ∈ S → ρ g x ∈ S) :
    Act G S := MonoidHom.mk' (fun g => {
      toFun x := ⟨ρ g x, hs g _ x.2⟩
      invFun x := ⟨ρ g⁻¹ x, hs g⁻¹ _ x.2⟩
      left_inv x := Subtype.ext (by change ρ g⁻¹ (ρ g x) = _; rw [← act_mul, inv_mul_cancel,act_one])
      right_inv x := Subtype.ext (by change ρ g (ρ g⁻¹ x) = _; rw [← act_mul, mul_inv_cancel,act_one])
      map_rel_iff' := fun {a b} => (ρ g).le_iff_le
    } : G → S ≃o S) (by
      intro a b
      ext x
      exact act_mul ρ a b x)
structure Alphabet (G : Type) [Group G] where
  D : Type
  lin : LinearOrder D
  ct : Countable D
  act : Act G D
  lo : D
  mid : D
  hi : D
  lo_le : ∀ x, lo ≤ x
  le_hi : ∀ x, x ≤ hi
  lo_lt : lo < mid
  lt_hi : mid < hi
  fix_lo : ∀ g, act g lo = lo
  fix_hi : ∀ g, act g hi = hi
  fix_mid : ∀ g, act g mid = mid
  moves : ∀ g : G, g ≠ 1 → (∃ x, x < act g x) ∧ (∃ x, act g x < x)
  gap : ∀ g : G, ∀ a b, (∀ n : ℤ, act (g ^ n) a ≤ b) →
    ∃ z, a ≤ z ∧ z ≤ b ∧ act g z = z
instance (a : Alphabet G) : LinearOrder a.D := a.lin
instance (a : Alphabet G) : Countable a.D := a.ct
namespace Cuts
variable [LinearOrder G] [MulLeftMono G]
abbrev Letters (G : Type) := G ⊕ₗ Gᵒᵈ
abbrev Cut (G : Type) [LinearOrder G] := LowerSet (Letters G)
def raw (g : G) : Letters G ≃o Letters G :=
  (OrderIso.mulLeft g).sumLexCongr (OrderIso.mulLeft g).dual
def action : Act G (Cut G) :=
  MonoidHom.mk' (fun g => LowerSet.map (raw g)) (by
    intro a b
    ext s x
    change x ∈ LowerSet.map (raw (a*b)) s ↔ x ∈ LowerSet.map (raw a) (LowerSet.map (raw b) s)
    simp only [LowerSet.mem_map]
    suffices (raw (a*b)).symm x = (raw b).symm ((raw a).symm x) by rw [this]
    apply (raw (a*b)).injective
    rw [OrderIso.apply_symm_apply]
    have aux (y : Letters G) : raw (a*b) y = raw a (raw b y) := by
      obtain ⟨y,rfl⟩ := toLex.surjective y
      cases y with
      | inl v => exact congrArg (fun z : G => toLex (Sum.inl z)) (mul_assoc a b v)
      | inr v => exact congrArg (fun z : G => toLex (Sum.inr (OrderDual.toDual z))) (mul_assoc a b (OrderDual.ofDual v))
    rw [aux,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply])
def l (a : G) : Cut G := LowerSet.Iic (toLex (Sum.inl a))
def r (a : G) : Cut G := LowerSet.Iic (toLex (Sum.inr (OrderDual.toDual a)))
theorem act_l (g a : G) : action g (l a) = l (g*a) :=
  LowerSet.map_Iic (raw g) _
theorem act_r (g a : G) : action g (r a) = r (g*a) :=
  LowerSet.map_Iic (raw g) _
theorem left_strict (a b : G) (h : a < b) : l a < l b :=
  LowerSet.Iic_strictMono (Letters G) (Sum.Lex.inl h)
theorem right_strict (a b : G) (h : a < b) : r b < r a :=
  LowerSet.Iic_strictMono (Letters G) (Sum.Lex.inr (show OrderDual.toDual b < OrderDual.toDual a from h))
def center : Cut G := ⨆ g : G, l g
theorem center_lo : ⊥ < center (G := G) :=
  (show ⊥ < l (1:G) from LowerSet.bot_lt_Iic).trans_le (le_iSup l 1)
theorem center_hi : center (G := G) < ⊤ := by
  let p := (toLex (Sum.inr (OrderDual.toDual (1:G))) : Letters G)
  apply lt_of_le_of_lt (b := LowerSet.Iio p)
  · refine iSup_le (fun a => ?_)
    exact LowerSet.Iic_le.mpr (show toLex (Sum.inl a) < p from Sum.Lex.inl_lt_inr _ _)
  · apply lt_top_iff_ne_top.mpr
    intro h
    have : p ∈ LowerSet.Iio p := h.symm ▸ (show p ∈ (⊤ : Cut G) from trivial)
    exact lt_irrefl p this
theorem fix_center (g : G) : action g center = center := by
  rw [center, OrderIso.map_iSup]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [act_l]
    exact le_iSup l _
  · refine iSup_le fun a => le_iSup_of_le (g⁻¹*a) ?_
    rw [act_l, mul_inv_cancel_left]
def peak (g : G) (a : Cut G) : Cut G := ⨆ n : ℤ, action (g ^ n) a
theorem fix_peak (g : G) (a : Cut G) : action g (peak g a) = peak g a := by
  rw [peak,OrderIso.map_iSup]
  apply le_antisymm
  · refine iSup_le fun n => le_iSup_of_le (n+1) ?_
    rw [← act_mul, zpow_add, zpow_one, (Commute.self_zpow g n).eq]
  · refine iSup_le fun n => le_iSup_of_le (n-1) ?_
    rw [← act_mul, (Commute.self_zpow g (n-1)).eq, ← zpow_add_one, sub_add_cancel]
def step : G ⊕ G → Cut G → Cut G
  | .inl g => action g
  | .inr g => peak g
def seed : Fin 3 ⊕ Bool → Cut G
  | .inl i => ![⊥,center,⊤] i
  | .inr b => if b then l 1 else r 1
def digits (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] : Set (Cut G) :=
  Set.range (fun p : List (G ⊕ G) × (Fin 3 ⊕ Bool) => p.1.foldr step (seed p.2))
theorem closed (i : G ⊕ G) {a : Cut G} (h : a ∈ digits G) : step i a ∈ digits G := by
  obtain ⟨⟨s,z⟩,rfl⟩ := h
  exact ⟨(i::s,z),rfl⟩
theorem acts (g : G) (a : Cut G) (h : a ∈ digits G) : action g a ∈ digits G :=
  closed (.inl g) h
def alphabet (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] [Countable G] :
    Alphabet G where
  D := digits G
  lin := inferInstance
  ct := (Set.countable_range _).to_subtype
  act := restrictAct action (digits G) acts
  lo := ⟨⊥, (show ⊥ ∈ digits G from ⟨([], .inl 0), rfl⟩)⟩
  mid := ⟨center, (show center ∈ digits G from ⟨([], .inl 1), rfl⟩)⟩
  hi := ⟨⊤, (show ⊤ ∈ digits G from ⟨([], .inl 2), rfl⟩)⟩
  lo_le _ := bot_le (α := Cut G)
  le_hi _ := le_top (α := Cut G)
  lo_lt := center_lo
  lt_hi := center_hi
  fix_lo g := Subtype.ext (map_bot (action g))
  fix_hi g := Subtype.ext (map_top (action g))
  fix_mid g := Subtype.ext (fix_center g)
  moves g hg := by
    have hl : l (1:G) ∈ digits G := ⟨([], .inr true),rfl⟩
    have hr : r (1:G) ∈ digits G := ⟨([], .inr false),rfl⟩
    have ha : action g (l 1) = l g := by rw [act_l, mul_one]
    have hb : action g (r 1) = r g := by rw [act_r, mul_one]
    rcases lt_or_gt_of_ne hg with h | h
    · refine ⟨⟨⟨_,hr⟩,?_⟩,⟨⟨_,hl⟩,?_⟩⟩
      · change r 1 < action g (r 1)
        rw [hb]; exact right_strict _ _ h
      · change action g (l 1) < l 1
        rw [ha]; exact left_strict _ _ h
    · refine ⟨⟨⟨_,hl⟩,?_⟩,⟨⟨_,hr⟩,?_⟩⟩
      · change l 1 < action g (l 1)
        rw [ha]; exact left_strict _ _ h
      · change action g (r 1) < r 1
        rw [hb]; exact right_strict _ _ h
  gap g a b h := by
    refine ⟨⟨peak g a,closed (.inr g) a.2⟩, ?_, (show peak g a ≤ b.val from iSup_le fun n => h n), Subtype.ext (fix_peak g a)⟩
    change a.val ≤ peak g a
    exact le_iSup_of_le (0:ℤ) (by simp)
end Cuts
end K2180.Inflation
end
end

-- K2180.InflationSheets
section
noncomputable section
namespace K2180.Inflation
open Set Function
open scoped Classical
abbrev Perm := Equiv.Perm ℝ
def Signed (f : ℝ → ℝ) := StrictMono f ∨ StrictAnti f
def Grid (f : ℝ → ℝ) : Prop :=
  ∃ n : ℤ, (∀ x : ℝ, f x = x + n / 2) ∨ (∀ x : ℝ, f x = -x + n / 2)
lemma unsigned {f : ℝ → ℝ} (a : StrictMono f) (b : StrictAnti f) : False :=
  (a (show (0:ℝ) < 1 by norm_num)).asymm (b (by norm_num))
lemma Grid.mul {f g : Perm} (a : Grid f) (b : Grid g) : Grid (f * g : Perm) := by
  obtain ⟨i,hi|hi⟩ := a <;> obtain ⟨j,hj|hj⟩ := b
  · refine ⟨i+j,.inl fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
  · refine ⟨i+j,.inr fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
  · refine ⟨i-j,.inr fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
  · refine ⟨i-j,.inl fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
lemma Grid.inv {f : Perm} (h : Grid f) : Grid (f⁻¹ : Perm) := by
  obtain ⟨i,hi|hi⟩ := h
  · refine ⟨-i,.inl fun x => f.injective ?_⟩
    change f (f.symm x) = _
    rw [Equiv.apply_symm_apply,hi]; push_cast; ring
  · refine ⟨i,.inr fun x => f.injective ?_⟩
    change f (f.symm x) = _
    rw [Equiv.apply_symm_apply,hi]; ring
lemma grid_id : Grid (id : ℝ → ℝ) := ⟨0,.inl fun _ => by simp⟩
def SignedGroup (G : Subgroup Perm) : Prop := ∀ g : G, Signed g.val
namespace Sheets
variable {G : Subgroup Perm}
abbrev pos (g : G) : Prop := StrictMono g.val
abbrev neg (g : G) : Prop := StrictAnti g.val
def rev (g : G) : Bool := if pos g then false else true
theorem rev_pos {g : G} (h : pos g) : rev g = false := if_pos h
theorem rev_neg {g : G} (h : neg g) : rev g = true :=
  if_neg (fun a => unsigned a h)
theorem pos_rev {g : G} : rev g = false ↔ pos g := by
  unfold rev
  split <;> simp_all
@[simp] theorem rev_one : rev (1:G) = false := rev_pos (show StrictMono id from strictMono_id)
theorem rev_mul (s : SignedGroup G) (a b : G) : rev (a*b) = (rev a ^^ rev b) := by
  rcases s a with ha | ha <;> rcases s b with hb | hb
  · rw [rev_pos (show pos (a*b) from ha.comp hb),rev_pos ha,rev_pos hb]; rfl
  · rw [rev_neg (show neg (a*b) from ha.comp_strictAnti hb),rev_pos ha,rev_neg hb]; rfl
  · rw [rev_neg (show neg (a*b) from ha.comp_strictMono hb),rev_neg ha,rev_pos hb]; rfl
  · rw [rev_pos (show pos (a*b) from ha.comp hb),rev_neg ha,rev_neg hb]; rfl
abbrev Head := ℝ × Bool
def move (g : G) (p : Head) : Head := (g.val p.1, rev g ^^ p.2)
theorem move_one (p : Head) : move (1:G) p = p := by
  unfold move; rw [rev_one]; cases p with | mk a b => cases b <;> rfl
theorem move_mul (s : SignedGroup G) (g h : G) (p : Head) :
    move (g*h) p = move g (move h p) := by
  unfold move
  rw [rev_mul s]
  congr 1
  cases rev g <;> cases rev h <;> cases p.2 <;> rfl
theorem grid_free (s : SignedGroup G) {g h : G} {p : Head}
    (a : Grid g.val) (b : Grid h.val) (e : move g p = move h p) : g = h := by
  have eq := congrArg Prod.fst e
  have es := congrArg Prod.snd e
  change g.val p.1 = h.val p.1 at eq
  change (rev g ^^ p.2) = (rev h ^^ p.2) at es
  have v : rev g = rev h := by
    cases eg : rev g <;> cases eh : rev h <;> cases eb : p.2 <;> simp_all only [Bool.xor_false,
      Bool.xor_true,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false]
  obtain ⟨i,hi|hi⟩ := a <;> obtain ⟨j,hj|hj⟩ := b
  · apply Subtype.ext; ext x; rw [hi,hj] at eq ⊢; linarith
  · have hg : pos g := fun x y hxy => by rw [hi,hi]; linarith
    have hh : neg h := fun x y hxy => by rw [hj,hj]; linarith
    rw [rev_pos hg,rev_neg hh] at v; contradiction
  · have hg : neg g := fun x y hxy => by rw [hi,hi]; linarith
    have hh : pos h := fun x y hxy => by rw [hj,hj]; linarith
    rw [rev_neg hg,rev_pos hh] at v; contradiction
  · apply Subtype.ext; ext x; rw [hi,hj] at eq ⊢; linarith
def gridSub (G : Subgroup Perm) : Subgroup G where
  carrier := {g | Grid g.val}
  one_mem' := grid_id
  mul_mem' {a b} ha hb := Grid.mul (f := a.val) (g := b.val) ha hb
  inv_mem' {a} h := Grid.inv (f := a.val) h
variable (H : Subgroup G)
def orbit (p : Head) : Set Head := Set.range (fun g : H => move g.val p)
theorem orbit_nonempty (p : Head) : (orbit H p).Nonempty :=
  Set.range_nonempty _
theorem orbit_eq (s : SignedGroup G) {g : G} (hg : g ∈ H) (p : Head) :
    orbit H (move g p) = orbit H p := by
  ext x; constructor
  · rintro ⟨h,rfl⟩
    exact ⟨⟨h.val*g,H.mul_mem h.2 hg⟩,move_mul s _ _ _⟩
  · rintro ⟨h,rfl⟩
    refine ⟨⟨h.val*g⁻¹,H.mul_mem h.2 (H.inv_mem hg)⟩,?_⟩
    change move (h.val*g⁻¹) (move g p) = _
    rw [← move_mul s,inv_mul_cancel_right]
def root (p : Head) := Classical.choose (orbit_nonempty H p)
theorem root_eq (s : SignedGroup G) {g : G} (hg : g ∈ H) (p : Head) :
    root H (move g p) = root H p := by
  unfold root
  exact congrArg (fun S : {S : Set Head // S.Nonempty} => Classical.choose S.2)
    (show (⟨orbit H (move g p),orbit_nonempty H _⟩ : {S : Set Head // S.Nonempty}) =
      ⟨orbit H p,orbit_nonempty H _⟩ from Subtype.ext (orbit_eq H s hg p))
def pick (p : Head) : G :=
  ((Classical.choose (show ∃ g : H, move g.val p = root H p from
    Classical.choose_spec (orbit_nonempty H p))).val)⁻¹
theorem pick_mem (p : Head) : pick H p ∈ H := H.inv_mem (Subtype.property _)
theorem pick_eq (s : SignedGroup G) (p : Head) : move (pick H p) (root H p) = p := by
  let t : H := Classical.choose (show ∃ g : H, move g.val p = root H p from
    Classical.choose_spec (orbit_nonempty H p))
  have ht : move t.val p = root H p :=
    Classical.choose_spec (show ∃ g : H, move g.val p = root H p from
      Classical.choose_spec (orbit_nonempty H p))
  change move t.val⁻¹ (root H p) = p
  rw [← ht,← move_mul s,inv_mul_cancel,move_one]
def rawBase (G : Subgroup Perm) (p : Head) := root (⊤ : Subgroup G) p
theorem raw_eq (s : SignedGroup G) (g : G) (p : Head) :
    rawBase G (move g p) = rawBase G p := root_eq ⊤ s (Subgroup.mem_top _) p
def origin (G : Subgroup Perm) (p : Head) := rawBase G (root (gridSub G) p)
theorem origin_raw (s : SignedGroup G) (p : Head) : origin G p = rawBase G p := by
  have h := raw_eq s (pick (gridSub G) p) (root (gridSub G) p)
  rw [pick_eq _ s] at h
  exact h.symm
theorem origin_eq (s : SignedGroup G) (g : G) (p : Head) :
    origin G (move g p) = origin G p := by rw [origin_raw s,origin_raw s,raw_eq s]
def path (G : Subgroup Perm) (p : Head) : G :=
  pick (gridSub G) p * pick (⊤ : Subgroup G) (root (gridSub G) p)
theorem path_eq (s : SignedGroup G) (p : Head) :
    move (path G p) (origin G p) = p := by
  unfold path origin rawBase
  rw [move_mul s,pick_eq _ s,pick_eq _ s]
theorem path_grid (s : SignedGroup G) {j : G} (hj : Grid j.val) (p : Head) :
    path G (move j p) = j * path G p := by
  have hm : j ∈ gridSub G := hj
  have sameRoot := root_eq (gridSub G) s hm p
  have hh : pick (gridSub G) (move j p) = j * pick (gridSub G) p := by
    apply grid_free s (p := root (gridSub G) p)
    · exact pick_mem (gridSub G) _
    · exact (gridSub G).mul_mem hm (pick_mem (gridSub G) _)
    · rw [move_mul s,pick_eq _ s]
      exact (congrArg (move (pick (gridSub G) (move j p))) sameRoot.symm).trans
        (pick_eq (gridSub G) s _)
  unfold path
  rw [hh,sameRoot,mul_assoc]
def loop (g : G) (p : Head) : G := (path G (move g p))⁻¹ * g * path G p
theorem loop_mul (s : SignedGroup G) (g h : G) (p : Head) :
    loop (g*h) p = loop g (move h p) * loop h p := by
  unfold loop
  rw [move_mul s]
  group
theorem loop_fix (s : SignedGroup G) (g : G) (p : Head) :
    move (loop g p) (origin G p) = origin G p := by
  unfold loop
  rw [move_mul s, path_eq s, move_mul s]
  have h : move ((path G (move g p))⁻¹) (move g p) = origin G (move g p) := by
    calc
      _ = move ((path G (move g p))⁻¹) (move (path G (move g p)) (origin G (move g p))) :=
        congrArg (move ((path G (move g p))⁻¹)) (path_eq s _).symm
      _ = _ := by rw [←move_mul s,inv_mul_cancel,move_one]
  exact h.trans (origin_eq s _ _)
theorem loop_grid (s : SignedGroup G) (j : G) (hj : Grid j.val) (p : Head) :
    loop j p = 1 := by unfold loop; rw [path_grid s hj]; group
end Sheets
end K2180.Inflation
end
end

-- K2180.InflationVivid
section
namespace K2180.Inflation
open Set
structure Vivid {X : Type} [LinearOrder X] (f : X ≃o X) : Prop where
  sides : ∀ (x : X) (c : Ordering),
    (∃ a : X, a < x ∧ cmp (f a) a = c) ∧ (∃ b : X, x < b ∧ cmp (f b) b = c)
  mixed : ∀ (x y : X), (∀ n : ℤ, (f ^ n) x < y) →
    (∃ w ∈ Icc x y, f w ≠ w) → ∀ c : Ordering,
      ∃ z : X, x < z ∧ z < y ∧ cmp (f z) z = c
  solid : ∀ x : X, f x = x →
    ∃ a b : X, a < x ∧ x < b ∧ ∀ z ∈ Ioo a b, f z = z
end K2180.Inflation
end

-- K2180.InflationStreams
section
noncomputable section
namespace K2180.Inflation
open Set
variable {X : Type} [LinearOrder X]
def Rich (f : X ≃o X) : Prop :=
  ∀ x y : X, (∀ n : ℤ, (f ^ n) x < y) → ∀ c : Ordering,
    ∃ z : X, x < z ∧ z < y ∧ cmp (f z) z = c
def Flanked (f : X ≃o X) : Prop :=
  ∀ x : X, (∃ a, a < x ∧ f a = a) ∧ (∃ b, x < b ∧ f b = b)
namespace Alphabet
variable {G : Type} [Group G] (A : Alphabet G)
abbrev Stream :=
  {x : Lex (ℕ → A.D) // ∃ n : ℕ, ∀ i : ℕ, n ≤ i → ofLex x i = A.mid}
abbrev atD (x : A.Stream) (i : ℕ) : A.D := ofLex x.val i
theorem lex {x y : A.Stream} :
    x < y ↔ ∃ k : ℕ, (∀ i : ℕ, i < k → A.atD x i = A.atD y i) ∧
        A.atD x k < A.atD y k := Iff.rfl
def fromFn (t : Σ n : ℕ, Fin n → A.D) : A.Stream :=
  ⟨toLex fun i => if hi : i < t.1 then t.2 ⟨i,hi⟩ else A.mid,
    t.1, fun _ hi => dif_neg (not_lt.mpr hi)⟩
theorem stream_countable : Countable A.Stream := by
  refine Function.Surjective.countable (f := A.fromFn) ?_
  intro x
  obtain ⟨n,hn⟩ := x.2
  refine ⟨⟨n,fun i => A.atD x i⟩,Subtype.ext (ofLex.injective ?_)⟩
  funext i
  change (if _ : i < n then A.atD x i else A.mid) = A.atD x i
  split
  · rfl
  · exact (hn _ (by omega)).symm
def const : A.Stream := ⟨toLex fun _ => A.mid,0, fun _ _ => rfl⟩
def send (g : G) (x : A.Stream) : A.Stream :=
  ⟨toLex fun i => A.act g (A.atD x i), by
    obtain ⟨n,hn⟩ := x.2
    refine ⟨n,fun i hi => ?_⟩
    change A.act g (ofLex x.val i) = _
    rw [hn _ hi, A.fix_mid]⟩
@[simp] theorem at_send (g : G) (x : A.Stream) (i : ℕ) :
    A.atD (A.send g x) i = A.act g (A.atD x i) := rfl
theorem send_one (x : A.Stream) : A.send 1 x = x := by
  exact Subtype.ext (ofLex.injective (funext fun i => act_one A.act (A.atD x i)))
theorem send_mul (g h : G) (x : A.Stream) :
    A.send (g*h) x = A.send g (A.send h x) :=
  Subtype.ext (ofLex.injective (funext fun i => act_mul A.act g h (A.atD x i)))
theorem send_strict (g : G) : StrictMono (A.send g) := by
  intro x y h
  obtain ⟨k,hk,lt⟩ := (A.lex).mp h
  refine (A.lex).mpr ⟨k, ?_, (A.act g).strictMono lt⟩
  intro i hi
  rw [at_send, at_send,hk _ hi]
def diag : Act G A.Stream :=
  MonoidHom.mk' (fun g => {
    toFun := A.send g
    invFun := A.send g⁻¹
    left_inv x := by rw [← send_mul, inv_mul_cancel,send_one]
    right_inv x := by rw [← send_mul, mul_inv_cancel,send_one]
    map_rel_iff' := (A.send_strict g).le_iff_le
  } : G → A.Stream ≃o A.Stream) (by
    intro a b
    apply OrderIso.ext
    exact funext (A.send_mul a b))
theorem at_diag (g : G) (x : A.Stream) (i : ℕ) :
    A.atD (A.diag g x) i = A.act g (A.atD x i) := rfl
theorem at_pow (g : G) (x : A.Stream) (n : ℤ) (i : ℕ) :
    A.atD ((A.diag g ^ n) x) i = A.act (g ^ n) (A.atD x i) := by
  rw [← map_zpow,at_diag]
theorem before {x y : A.Stream} (h : x < y) {k : ℕ}
    (hp : ∀ i, i < k → A.atD x i = A.atD y i) : A.atD x k ≤ A.atD y k := by
  obtain ⟨j,hj,lt⟩ := (A.lex).mp h
  rcases lt_trichotomy j k with H|H|H
  · exact ((hp _ H).not_lt lt).elim
  · subst j; exact lt.le
  · exact (hj _ H).le
theorem force {x y : A.Stream} {k : ℕ}
    (hp : ∀ i, i < k → A.atD x i ≤ A.atD y i) (lt : A.atD x k < A.atD y k) : x < y := by
  by_contra! h
  rcases h.eq_or_lt with e|h
  · subst y; exact lt.false
  obtain ⟨j,hj,hlt⟩ := (A.lex).mp h
  rcases lt_trichotomy j k with H|H|H
  · exact hlt.not_ge (hp _ H)
  · subst j; exact lt.asymm hlt
  · exact (hj _ H).symm.not_lt lt
theorem between (x y : A.Stream) (g : G) (h : ∀ n : ℤ, (A.diag g ^ n) x < y)
    (d : A.D) : ∃ z, x < z ∧ z < y ∧ cmp (A.diag g z) z = cmp (A.act g d) d := by
  have lt : x < y := by simpa using h 0
  obtain ⟨k,pre,hk⟩ := A.lex.mp lt
  have all : ∀ i : ℕ, i ≤ k → ∀ n : ℤ, A.act (g ^ n) (A.atD x i) ≤ A.atD y i ∧
      (i < k → A.act (g ^ n) (A.atD x i) = A.atD x i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have bound (n : ℤ) : A.act (g ^ n) (A.atD x i) ≤ A.atD y i := by
        rw [← at_pow]
        apply A.before (h n)
        intro j hj
        rw [at_pow, (ih j hj (by omega) n).2 (by omega),pre _ (by omega)]
      intro n
      refine ⟨bound n, fun hik => le_antisymm ((bound n).trans_eq (pre i hik).symm) ?_⟩
      have l := (bound (-n)).trans_eq (pre i hik).symm
      have w := (A.act (g ^ n)).monotone l
      rw [← act_mul, ← zpow_add, add_neg_cancel, zpow_zero,act_one] at w
      exact w
  obtain ⟨c,lc,cr,fc⟩ := A.gap g (A.atD x k) (A.atD y k) (fun n => (all k le_rfl n).1)
  obtain ⟨u,hu⟩ := x.2
  obtain ⟨v,hv⟩ := y.2
  let m := k+u+v+1
  have km : k < m := by unfold m; omega
  have xu : A.atD x m = A.mid := hu m (by unfold m; omega)
  have yv : A.atD y m = A.mid := hv m (by unfold m; omega)
  let b := if A.atD x k = c then A.hi else A.lo
  let z : A.Stream :=
    ⟨toLex fun i => if i < k then A.atD x i else if i = k then c else
      if i ≤ m then b else if i = m+1 then d else A.mid,
      m+2,fun i hi => by
        simp only [ofLex_toLex]
        simp [show ¬ i < k by omega,show i ≠ k by omega,show ¬i ≤ m by omega,show i ≠ m+1 by omega]⟩
  have zpre (i : ℕ) (hi : i < k) : A.atD z i = A.atD x i := by simp [z,atD,hi]
  have zk : A.atD z k = c := by simp [z,atD]
  have zb (i : ℕ) (hi : k < i) (hm : i ≤ m) : A.atD z i = b := by
    simp [z,atD,hi.not_gt,hi.ne',hm]
  have zd : A.atD z (m+1) = d := by
    simp [z,atD,show ¬m+1 < k by omega,show m+1 ≠ k by omega]
  refine ⟨z,?_,?_,?_⟩
  · rcases lc.eq_or_lt with q|q
    · apply A.force (k := m)
      · intro i hi
        rcases lt_trichotomy i k with w|w|w
        · exact (zpre _ w).symm.le
        · subst i; exact (lc.trans_eq zk.symm)
        · rw [zb i w hi.le, show b = A.hi by simp [b,q]]
          exact A.le_hi _
      · rw [xu,zb m km le_rfl,show b = A.hi by simp [b,q]]
        exact A.lt_hi
    · exact A.lex.mpr ⟨k,fun i hi => (zpre _ hi).symm,q.trans_eq zk.symm⟩
  · rcases cr.eq_or_lt with q|q
    · have qq : A.atD x k ≠ c := (hk.trans_eq q.symm).ne
      apply A.force (k := m)
      · intro i hi
        rcases lt_trichotomy i k with w|w|w
        · exact ((zpre _ w).trans (pre _ w)).le
        · subst i; exact (zk.trans q).le
        · rw [zb i w hi.le, show b = A.lo from if_neg qq]
          exact A.lo_le _
      · rw [yv,zb m km le_rfl,show b = A.lo from if_neg qq]
        exact A.lo_lt
    · exact A.lex.mpr ⟨k,fun i hi => (zpre _ hi).trans (pre _ hi),zk.trans_lt q⟩
  · have bf : A.act g b = b := by unfold b; split <;> [exact A.fix_hi g; exact A.fix_lo g]
    have beforeEq (i : ℕ) (hi : i < m+1) : A.atD (A.diag g z) i = A.atD z i := by
      rw [at_diag]
      rcases lt_trichotomy i k with h'|h'|h'
      · rw [zpre _ h']
        simpa using (all i h'.le 1).2 h'
      · subst i; rw [zk,fc]
      · rw [zb i h' (by omega),bf]
    rcases lt_trichotomy (A.act g d) d with h'|h'|h'
    · rw [(cmp_eq_lt_iff _ _).mpr h',cmp_eq_lt_iff]
      exact A.lex.mpr ⟨m+1,beforeEq,by rw [at_diag,zd]; exact h'⟩
    · rw [(cmp_eq_eq_iff _ _).mpr h',cmp_eq_eq_iff]
      refine Subtype.ext (ofLex.injective (funext fun i => ?_))
      change A.atD (A.diag g z) i = A.atD z i
      rcases lt_trichotomy i (m+1) with w|w|w
      · exact beforeEq _ w
      · subst i; rw [at_diag,zd,h']
      · have zm : A.atD z i = A.mid := by
          simp [z,atD,show ¬i < k by omega,show i ≠ k by omega,show ¬ i ≤ m by omega,w.ne']
        rw [at_diag,zm,A.fix_mid]
    · rw [(cmp_eq_gt_iff _ _).mpr h',cmp_eq_gt_iff]
      exact A.lex.mpr ⟨m+1,fun i h => (beforeEq i h).symm,by rw [at_diag,zd]; exact h'⟩
theorem rich (g : G) (hg : g ≠ 1) : Rich (A.diag g) := by
  intro x y h c
  obtain ⟨⟨p,hp⟩,⟨n,hn⟩⟩ := A.moves g hg
  cases c with
  | lt => simpa only [(cmp_eq_lt_iff _ _).mpr hn] using A.between x y g h n
  | eq => simpa only [A.fix_mid,cmp_self_eq_eq] using A.between x y g h A.mid
  | gt => simpa only [(cmp_eq_gt_iff _ _).mpr hp] using A.between x y g h p
def pad (d : A.D) (n : ℕ) : A.Stream :=
  ⟨toLex fun i => if i ≤ n then d else A.mid, n+1, fun i hi => if_neg (by omega)⟩
theorem pad_at (d : A.D) (n i : ℕ) (hi : i ≤ n) : A.atD (A.pad d n) i = d := if_pos hi
theorem pad_fix (d : A.D) (g : G) (h : A.act g d = d) (n : ℕ) :
    A.diag g (A.pad d n) = A.pad d n := by
  refine Subtype.ext (ofLex.injective (funext fun i => ?_))
  change A.act g (if i ≤ n then d else A.mid) = if i ≤ n then d else A.mid
  split <;> [exact h; exact A.fix_mid g]
theorem flanked (g : G) : Flanked (A.diag g) := by
  intro x
  obtain ⟨n,hn⟩ := x.2
  have hh : A.atD x n = A.mid := hn _ le_rfl
  refine ⟨⟨A.pad A.lo n,?_,A.pad_fix _ _ (A.fix_lo g) _⟩,
    ⟨A.pad A.hi n,?_,A.pad_fix _ _ (A.fix_hi g) _⟩⟩
  · exact A.force (k := n) (fun i hi => by rw [pad_at _ _ _ _ hi.le]; exact A.lo_le _)
      (by rw [pad_at _ _ _ _ le_rfl,hh]; exact A.lo_lt)
  · exact A.force (k := n) (fun i hi => by rw [pad_at _ _ _ _ hi.le]; exact A.le_hi _)
      (by rw [pad_at _ _ _ _ le_rfl,hh]; exact A.lt_hi)
theorem dense : DenselyOrdered A.Stream := by
  constructor
  intro x y h
  obtain ⟨z,l,r,_⟩ := A.between x y 1 (by simpa using h) A.mid
  exact ⟨z,l,r⟩
end Alphabet
end K2180.Inflation
end
end

-- K2180.InflationGerm
section
noncomputable section
namespace K2180.Inflation
open Filter Set Topology
variable {G : Type} [Group G]
structure PositiveFiber (ρ : Act G ℝ) (p : ℝ) where
  X : Type
  lin : LinearOrder X
  ct : Countable X
  dense : DenselyOrdered X
  inhabited : Nonempty X
  act : Act G X
  kernel : ∀ g : G, (ρ g =ᶠ[𝓝 p] id) → act g = 1
  rich : ∀ g : G, ¬ (ρ g =ᶠ[𝓝 p] id) → Rich (act g)
  sides : ∀ g : G, Flanked (act g)
instance {ρ : Act G ℝ} {p : ℝ} (a : PositiveFiber ρ p) : LinearOrder a.X := a.lin
instance {ρ : Act G ℝ} {p : ℝ} (a : PositiveFiber ρ p) : Countable a.X := a.ct
instance {ρ : Act G ℝ} {p : ℝ} (a : PositiveFiber ρ p) : DenselyOrdered a.X := a.dense
instance {ρ : Act G ℝ} {p : ℝ} (a : PositiveFiber ρ p) : Nonempty a.X := a.inhabited
namespace Positive
variable (ρ : Act G ℝ) (p : ℝ)
variable (hp : ∀ g : G, ρ g p = p)
def kernel : Subgroup G where
  carrier := {g | ρ g =ᶠ[𝓝 p] id}
  one_mem' := Eventually.of_forall fun _ => act_one ρ _
  mul_mem' {a b} ha hb := by
    change ρ a =ᶠ[𝓝 p] id at ha
    change ρ b =ᶠ[𝓝 p] id at hb
    change ρ (a*b) =ᶠ[𝓝 p] id
    filter_upwards [ha,hb] with x hx hy
    change ρ (a*b) x = x
    rw [act_mul,hy]
    exact hx
  inv_mem' {a} ha := by
    change ρ a =ᶠ[𝓝 p] id at ha
    change ρ a⁻¹ =ᶠ[𝓝 p] id
    filter_upwards [ha] with x hx
    change ρ a⁻¹ x = x
    calc
      _ = ρ a⁻¹ (ρ a x) := congrArg (ρ a⁻¹) hx.symm
      _ = x := by rw [← act_mul,inv_mul_cancel,act_one]
include hp in
theorem normal : (kernel ρ p).Normal := by
  constructor
  intro h hh g
  have he : ρ h =ᶠ[𝓝 p] id := hh
  have ht : Tendsto (ρ g⁻¹) (𝓝 p) (𝓝 p) := by
    simpa only [hp] using (ρ g⁻¹).continuous.tendsto p
  change ρ (g*h*g⁻¹) =ᶠ[𝓝 p] id
  filter_upwards [ht.eventually he] with x hx
  change ρ h (ρ g⁻¹ x) = ρ g⁻¹ x at hx
  change ρ (g*h*g⁻¹) x = x
  rw [act_mul, act_mul,hx,← act_mul,mul_inv_cancel,act_one]
theorem same {a b : G} :
    a⁻¹*b ∈ kernel ρ p ↔ ρ a =ᶠ[𝓝 p] ρ b := by
  change (ρ (a⁻¹*b) =ᶠ[𝓝 p] id) ↔ _
  constructor
  · intro h
    filter_upwards [h] with x hx
    calc
      ρ a x = ρ a (ρ (a⁻¹*b) x) := congrArg (ρ a) hx.symm
      _ = ρ b x := by rw [← act_mul,mul_inv_cancel_left]
  · intro h
    filter_upwards [h] with x hx
    change ρ (a⁻¹*b) x = x
    rw [act_mul,← hx,← act_mul,inv_mul_cancel,act_one]
theorem probe (a b : G) :
    ∃ u : Ultrafilter ℝ, (u : Filter ℝ) ≤ 𝓝 p ∧
      (ρ a =ᶠ[(u : Filter ℝ)] ρ b → ρ a =ᶠ[𝓝 p] ρ b) := by
  by_cases h : ρ a =ᶠ[𝓝 p] ρ b
  · obtain ⟨u,hu⟩ := Ultrafilter.exists_le (𝓝 p)
    exact ⟨u,hu,fun _ => h⟩
  · by_contra! bad
    apply h
    change {x | ρ a x = ρ b x} ∈ 𝓝 p
    rw [← le_principal_iff,le_iff_ultrafilter]
    intro u hu
    exact le_principal_iff.mpr (bad u hu).1
abbrev Vector (U : ℕ → Ultrafilter ℝ) := Lex ((i : ℕ) → Germ (U i : Filter ℝ) ℝ)
def compareAt (U : ℕ → Ultrafilter ℝ) (g : G) : Vector U :=
  toLex fun _ => Germ.ofFun (ρ g)
theorem compare_left (U : ℕ → Ultrafilter ℝ) (a b c : G)
    (h : compareAt ρ U a < compareAt ρ U b) :
    compareAt ρ U (c*a) < compareAt ρ U (c*b) := by
  obtain ⟨n,hn,lt⟩ := h
  refine ⟨n, fun i hi => ?_, ?_⟩
  · exact Germ.coe_eq.mpr ((Germ.coe_eq.mp (hn i hi)).mono
      (fun x hx => by rw [act_mul,act_mul,hx]))
  · exact Germ.coe_lt.mpr ((Germ.coe_lt.mp lt).mono
      (fun x hx => by rw [act_mul,act_mul]; exact (ρ c).strictMono hx))
variable [Countable G]
theorem separating : ∃ U : ℕ → Ultrafilter ℝ, ∀ a b : G,
    compareAt ρ U a = compareAt ρ U b ↔ ρ a =ᶠ[𝓝 p] ρ b := by
  obtain ⟨d,hd⟩ := exists_surjective_nat (G × G)
  choose U hU hD using fun n => probe ρ p (d n).1 (d n).2
  refine ⟨U,fun a b => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨n,hn⟩ := hd (a,b)
    have t := hD n
    rw [hn] at t
    exact t (Germ.coe_eq.mp (congrFun (congrArg ofLex h) n))
  · exact ofLex.injective (funext fun i => Germ.coe_eq.mpr (h.filter_mono (hU i)))
theorem left_order [N : (kernel ρ p).Normal] :
    ∃ _ : LinearOrder (G ⧸ kernel ρ p), MulLeftMono (G ⧸ kernel ρ p) := by
  obtain ⟨U,hU⟩ := separating ρ p
  let q := QuotientGroup.mk' (kernel ρ p)
  have onto : Function.Surjective q := QuotientGroup.mk_surjective
  choose s hs using (show Function.Surjective q from QuotientGroup.mk_surjective)
  have eq (a b : G) : q a = q b ↔ compareAt ρ U a = compareAt ρ U b := by
    rw [hU,← same]
    exact QuotientGroup.eq
  let f := fun y => compareAt ρ U (s y)
  have fi : Function.Injective f := by
    intro x y h
    exact (hs x).symm.trans (((eq _ _).mpr h).trans (hs y))
  have hfg (g : G) : f (q g) = compareAt ρ U g := (eq _ _).mp (hs _)
  letI := LinearOrder.lift' f fi
  refine ⟨inferInstance,⟨?_⟩⟩
  intro a b c h
  rcases h.eq_or_lt with he | hl
  · rw [he]
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  obtain ⟨c,rfl⟩ := onto c
  change f (q b) < f (q c) at hl
  rw [hfg,hfg] at hl
  apply le_of_lt
  change f (q a * q b) < f (q a * q c)
  rw [← map_mul,← map_mul,hfg,hfg]
  exact compare_left ρ U _ _ _ hl
include hp in
theorem fiber : Nonempty (PositiveFiber ρ p) := by
  letI := normal ρ p hp
  obtain ⟨lin,ml⟩ := left_order ρ p
  letI := lin
  letI := ml
  let q := QuotientGroup.mk' (kernel ρ p)
  letI : Countable (G ⧸ kernel ρ p) := Function.Surjective.countable (f := q) QuotientGroup.mk_surjective
  let A := Cuts.alphabet (G ⧸ kernel ρ p)
  refine ⟨⟨A.Stream,inferInstance,A.stream_countable,A.dense,⟨A.const⟩,A.diag.comp q,
    fun g hg => ?_, fun g hg => A.rich _ ?_,fun g => A.flanked _⟩⟩
  · have he : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [MonoidHom.comp_apply, he, map_one]
  · exact fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
end Positive
end K2180.Inflation
end
end

-- K2180.InflationTint
section
noncomputable section
namespace K2180.Inflation
open Filter Set Topology
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
theorem cmp_mono {u : X → Y} (h : StrictMono u) (x y : X) :
    cmp (u x) (u y) = cmp x y := by
  rcases lt_trichotomy x y with a|a|a
  · exact ((cmp_eq_lt_iff _ _).mpr (h a)).trans ((cmp_eq_lt_iff _ _).mpr a).symm
  · rw [a]; simp
  · exact ((cmp_eq_gt_iff _ _).mpr (h a)).trans ((cmp_eq_gt_iff _ _).mpr a).symm
theorem fixed_zpow {f : X ≃o X} {x : X} (h : f x = x) (n : ℤ) :
    (f ^ n) x = x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i ih => rw [zpow_add,zpow_one]; exact (congrArg (f ^ (i:ℤ)) h).trans ih
  | pred i ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one]
    have hi : f⁻¹ x = x := by
      apply f.injective
      exact (f.apply_symm_apply x).trans h.symm
    exact (congrArg (f ^ (-(i:ℤ))) hi).trans ih
theorem orbit_interior {f : X ≃o X} {x y : X}
    (h : ∀ n : ℤ, (f ^ n) x ≤ y) (k : ∃ n : ℤ, (f ^ n) x = y) :
    f x = x ∧ x = y := by
  obtain ⟨n,rfl⟩ := k
  have a := h (n+1)
  have b := h (n-1)
  rw [zpow_add,zpow_one] at a
  rw [sub_eq_add_neg,zpow_add,zpow_neg_one] at b
  have ha : f x ≤ x := (f ^ n).le_iff_le.mp a
  have hb : f.symm x ≤ x := (f ^ n).le_iff_le.mp b
  have hf : f x = x := le_antisymm ha (f.symm_apply_le.mp hb)
  exact ⟨hf,(fixed_zpow hf n).symm⟩
theorem Rich.sides {f : X ≃o X} (r : Rich f) (s : Flanked f)
    (x : X) (c : Ordering) :
    (∃ a, a < x ∧ cmp (f a) a = c) ∧ (∃ b, x < b ∧ cmp (f b) b = c) := by
  obtain ⟨⟨a,l,ha⟩,⟨b,h,hb⟩⟩ := s x
  obtain ⟨d,u,hd⟩ := (s b).2
  obtain ⟨i,_,hi,H⟩ := r a x (fun n => (fixed_zpow ha n).trans_lt l) c
  obtain ⟨j,hj,_,K⟩ := r b d (fun n => (fixed_zpow hb n).trans_lt u) c
  exact ⟨⟨i,hi,H⟩,⟨j,h.trans hj,K⟩⟩
instance ctLex {T : Type} [Countable T] : Countable (Lex T) := ofLex.injective.countable
namespace Tint
variable (e : X ×ₗ ℚ ≃o ℚ)
def pt (x : X) (r : ℚ) := e (toLex (x,r))
theorem all (t : ℚ) : ∃ x r, t = pt e x r :=
  ⟨(ofLex (e.symm t)).1,(ofLex (e.symm t)).2,(e.apply_symm_apply t).symm⟩
theorem lt {x y : X} {r s : ℚ} :
    pt e x r < pt e y s ↔ x < y ∨ x = y ∧ r < s := by
  rw [pt,pt,e.lt_iff_lt,Prod.Lex.toLex_lt_toLex]
theorem left {x y : X} {r s : ℚ} (a : pt e x r ≤ pt e y s) : x ≤ y :=
  Prod.Lex.monotone_fst _ _ (e.le_iff_le.mp a)
theorem mono (r : ℚ) : StrictMono (fun x => pt e x r) :=
  fun _ _ h => (lt e).mpr (.inl h)
variable {G : Type} [Group G] (ρ : Act G X)
def direct (g : G) (t : ℚ) :=
  pt e (ρ g (ofLex (e.symm t)).1) (ofLex (e.symm t)).2
theorem direct_pt (g : G) (x : X) (r : ℚ) :
    direct e ρ g (pt e x r) = pt e (ρ g x) r := by
  unfold direct pt
  rw [OrderIso.symm_apply_apply]; rfl
theorem direct_mul (g h : G) (t : ℚ) :
    direct e ρ (g*h) t = direct e ρ g (direct e ρ h t) := by
  obtain ⟨x,r,rfl⟩ := all e t
  rw [direct_pt,direct_pt,direct_pt,act_mul]
theorem direct_one (t : ℚ) : direct e ρ 1 t = t := by
  obtain ⟨x,r,rfl⟩ := all e t
  rw [direct_pt,act_one]
theorem strict (g : G) : StrictMono (direct e ρ g) := by
  intro t u
  obtain ⟨x,r,rfl⟩ := all e t
  obtain ⟨y,s,rfl⟩ := all e u
  rw [direct_pt,direct_pt,lt,lt,(ρ g).lt_iff_lt,(ρ g).injective.eq_iff]
  exact id
def act : Act G ℚ :=
  MonoidHom.mk' (fun g => {
    toFun := direct e ρ g
    invFun := direct e ρ g⁻¹
    left_inv x := by rw [← direct_mul,inv_mul_cancel,direct_one]
    right_inv x := by rw [← direct_mul,mul_inv_cancel,direct_one]
    map_rel_iff' := (strict e ρ g).le_iff_le
  } : G → ℚ ≃o ℚ) (fun g h => OrderIso.ext (funext (direct_mul e ρ g h)))
theorem at_pt (g : G) (x : X) (r : ℚ) :
    act e ρ g (pt e x r) = pt e (ρ g x) r := direct_pt e ρ g x r
theorem at_cmp (g : G) (x : X) (r : ℚ) :
    cmp (act e ρ g (pt e x r)) (pt e x r) = cmp (ρ g x) x := by
  rw [at_pt]
  exact cmp_mono (mono e r) _ _
theorem vivid (g : G) (h : Rich (ρ g)) (s : Flanked (ρ g)) : Vivid (act e ρ g) := by
  constructor
  · intro t c
    obtain ⟨x,r,rfl⟩ := all e t
    obtain ⟨⟨a,ha,u⟩,⟨b,hb,v⟩⟩ := h.sides s x c
    exact ⟨⟨pt e a r,mono e r ha,(at_cmp e ρ g a r).trans u⟩,
      ⟨pt e b r,mono e r hb,(at_cmp e ρ g b r).trans v⟩⟩
  · intro t u htu hw c
    obtain ⟨x,r,rfl⟩ := all e t
    obtain ⟨y,z,rfl⟩ := all e u
    obtain ⟨w,⟨l,k⟩,hw⟩ := hw
    obtain ⟨v,b,rfl⟩ := all e w
    have hn (n : ℤ) : (ρ g ^ n) x ≤ y := by
      have a := htu n
      rw [← map_zpow,at_pt,map_zpow] at a
      exact left e a.le
    have hs (n : ℤ) : (ρ g ^ n) x < y := by
      apply lt_of_le_of_ne (hn n)
      intro he
      obtain ⟨hf,rfl⟩ := orbit_interior hn ⟨n,he⟩
      have a : x = v := le_antisymm (left e l) (left e k)
      subst v
      exact hw (by rw [at_pt,hf])
    obtain ⟨a,ha,ka,ea⟩ := h x y hs c
    exact ⟨pt e a r, (lt e).mpr (.inl ha), (lt e).mpr (.inl ka),
      (at_cmp e ρ g a r).trans ea⟩
  · intro t ht
    obtain ⟨x,r,rfl⟩ := all e t
    rw [at_pt] at ht
    have hf := (mono e r).injective ht
    obtain ⟨a,ha⟩ := exists_lt r
    obtain ⟨b,hb⟩ := exists_gt r
    refine ⟨pt e x a,pt e x b,(lt e).mpr (.inr ⟨rfl,ha⟩),(lt e).mpr (.inr ⟨rfl,hb⟩),?_⟩
    intro w hw
    obtain ⟨y,u,rfl⟩ := all e w
    have hh : x = y := le_antisymm (left e hw.1.le) (left e hw.2.le)
    subst y
    rw [at_pt,hf]
end Tint
structure Tinted {G : Type} [Group G] (ρ : Act G ℝ) (p : ℝ) where
  act : Act G ℚ
  kernel : ∀ g : G, (ρ g =ᶠ[𝓝 p] id) → act g = 1
  vivid : ∀ g : G, ¬ (ρ g =ᶠ[𝓝 p] id) → Vivid (act g)
theorem tinted {G : Type} [Group G] [Countable G] (ρ : Act G ℝ) (p : ℝ)
    (hp : ∀ g : G, ρ g p = p) : Nonempty (Tinted ρ p) := by
  obtain ⟨F⟩ := Positive.fiber ρ p hp
  obtain ⟨e⟩ := Order.iso_of_countable_dense (F.X ×ₗ ℚ) ℚ
  refine ⟨⟨Tint.act e F.act,fun g hg => ?_,fun g hg =>
    Tint.vivid e F.act g (F.rich g hg) (F.sides g)⟩⟩
  apply OrderIso.ext; funext t
  obtain ⟨x,r,rfl⟩ := Tint.all e t
  rw [Tint.at_pt,F.kernel g hg]; rfl
end K2180.Inflation
end
end

-- K2180.InflationCocycle
section
noncomputable section
namespace K2180.Inflation
open Sheets Filter Topology Set
open scoped Classical
variable {G : Subgroup Perm}
theorem Signed.cont {f : Perm} (s : Signed f) : Continuous f := by
  rcases s with a|a
  · exact a.monotone.continuous_of_surjective f.surjective
  · have hm : Monotone (fun t => -f t) := fun _ _ k => neg_le_neg (a.antitone k)
    have hu := hm.continuous_of_surjective (fun x => ⟨f.symm (-x),by simp⟩)
    simpa only [neg_neg] using (show Continuous (fun t => - - f t) from hu.neg)
def LocalId (g : G) (p : ℝ) := g.val =ᶠ[𝓝 p] id
namespace Sheets
theorem mul_val (g h : G) (x : ℝ) : (g * h).val x = g.val (h.val x) := rfl
theorem inv_val (g : G) (x : ℝ) : (g⁻¹).val x = g.val.symm x := rfl
theorem one_val (x : ℝ) : (1:G).val x = x := rfl
theorem fix_pos {g : G} {p : Head} (h : move g p = p) : pos g := by
  have b : (rev g ^^ p.2) = p.2 := congrArg Prod.snd h
  apply pos_rev.mp
  cases eg : rev g <;> cases ep : p.2 <;> simp_all
theorem local_move (s : SignedGroup G) {g : G} {p : Head}
    (h : LocalId g p.1) : move g p = p := by
  have hh : g.val =ᶠ[𝓝 p.1] id := h
  have hf : g.val p.1 = p.1 := hh.eq_of_nhds
  have hp : pos g := by
    rcases s g with a|a
    · exact a
    obtain ⟨b,pb,hb⟩ := (eventually_mem_set.mpr
      (show Ioi p.1 ∈ 𝓝[>] p.1 from self_mem_nhdsWithin) |>.and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    have b' := a (show p.1 < b from pb)
    exact False.elim ((show p.1 < b from pb).asymm (by simpa only [hf,hb,id_eq] using b'))
  unfold move
  rw [hf,rev_pos hp]; simp
variable (s : SignedGroup G)
def stab (p : Head) : Subgroup G where
  carrier := {g | move g p = p}
  one_mem' := move_one p
  mul_mem' {a b} ha hb := by
    change move b p = p at hb
    change move (a*b) p = p
    rw [move_mul s,hb]
    exact ha
  inv_mem' {a} ha := by
    change move a p = p at ha
    calc
      move a⁻¹ p = move a⁻¹ (move a p) := congrArg _ ha.symm
      _ = p := by rw [← move_mul s,inv_mul_cancel,move_one]
def realAct (p : Head) : Act (stab s p) ℝ :=
  MonoidHom.mk' (fun a => {
    toEquiv := a.val.val
    map_rel_iff' := (fix_pos (g := a.val) (p := p) a.property).le_iff_le
  } : stab s p → ℝ ≃o ℝ) (fun _ _ => OrderIso.ext (funext fun _ => rfl))
theorem realAct_fix (p : Head) (a : stab s p) : realAct s p a p.1 = p.1 :=
  congrArg Prod.fst (show move a.val p = p from a.property)
variable [Countable G]
def fiber (p : Head) : Tinted (realAct s p) p.1 :=
  Classical.choice (tinted _ _ (realAct_fix s p))
def run (p : Head) (g : G) : ℚ ≃o ℚ :=
  if h : g ∈ stab s p then (fiber s p).act ⟨g,h⟩ else 1
theorem run_at {p : Head} {g : G} (h : move g p = p) :
    run s p g = (fiber s p).act ⟨g,h⟩ :=
  dif_pos (show g ∈ stab s p from h)
theorem run_mul {p : Head} {a b : G} (ha : move a p = p) (hb : move b p = p) :
    run s p (a*b) = run s p a * run s p b := by
  have hab : move (a*b) p = p := by rw [move_mul s,hb,ha]
  rw [run_at s hab,run_at s ha,run_at s hb]
  exact map_mul (fiber s p).act (⟨a,ha⟩ : stab s p) ⟨b,hb⟩
theorem run_one (p : Head) : run s p 1 = 1 := by
  rw [run_at s (move_one p)]
  exact map_one (fiber s p).act
theorem run_id {p : Head} {g : G} (hg : LocalId g p.1) :
    run s p g = 1 := by
  have h := local_move s (p := p) hg
  rw [run_at s h]
  exact (fiber s p).kernel ⟨g,h⟩ hg
theorem run_vivid {p : Head} {g : G} (hg : ¬ LocalId g p.1)
    (hp : move g p = p) : Vivid (run s p g) := by
  rw [run_at s hp]
  exact (fiber s p).vivid ⟨g,hp⟩ hg
include s in
theorem conjugate_id (a g : G) (x : ℝ) :
    LocalId (a⁻¹*g*a) x ↔ LocalId g (a.val x) := by
  unfold LocalId
  constructor
  · intro h
    have ht : Tendsto (a⁻¹).val (𝓝 (a.val x)) (𝓝 x) := by
      simpa only [inv_val,Equiv.symm_apply_apply] using
        (Signed.cont (f := (a⁻¹).val) (s _)).tendsto (a.val x)
    filter_upwards [ht.eventually h] with z hz
    simp only [mul_val,inv_val,Equiv.apply_symm_apply,id_eq] at hz
    exact a.val.symm.injective hz
  · intro h
    filter_upwards [((Signed.cont (f := a.val) (s _)).tendsto x).eventually h] with z hz
    simp only [id_eq] at hz
    simp only [mul_val,inv_val,hz,Equiv.symm_apply_apply,id_eq]
include s in
theorem loop_id {g : G} {p : Head} (h : move g p = p) :
    LocalId (loop g p) (origin G p).1 ↔ LocalId g p.1 := by
  have he : (path G p).val (origin G p).1 = p.1 := congrArg Prod.fst (path_eq s p)
  unfold loop
  rw [h,conjugate_id s,he]
end Sheets
structure Cocycle (G : Subgroup Perm) where
  u : G → Head → ℚ ≃o ℚ
  unit : ∀ p, u 1 p = 1
  prod : ∀ g h p, u (g*h) p = u g (move h p) * u h p
  local_id : ∀ {g : G} {p : Head}, LocalId g p.1 → u g p = 1
  grid : ∀ {j : G}, Grid j.val → ∀ p, u j p = 1
def Cocycle.Full (C : Cocycle G) :=
  ∀ (g : G) (p : Head), move g p = p → ¬ LocalId g p.1 → Vivid (C.u g p)
def plain (G : Subgroup Perm) : Cocycle G where
  u _ _ := 1
  unit _ := rfl
  prod _ _ _ := (mul_one _).symm
  local_id _ := rfl
  grid _ _ := rfl
variable [Countable G] (s : SignedGroup G)
def colored : Cocycle G where
  u g p := run s (origin G p) (loop g p)
  unit p := by
    have h : loop (1:G) p = 1 := by unfold loop; rw [move_one,mul_one,inv_mul_cancel]
    rw [h,run_one]
  prod g h p := by
    have k := loop_fix s g (move h p)
    rw [origin_eq s] at k
    rw [origin_eq s,loop_mul s,run_mul s k (loop_fix s h p)]
  local_id {g p} h := run_id s ((loop_id s (local_move s h)).mpr h)
  grid {j} h p := by rw [loop_grid s j h,run_one]
theorem full : (colored s).Full := by
  intro g p hp hg
  exact run_vivid s (fun h => hg ((loop_id s hp).mp h)) (loop_fix s g p)
end K2180.Inflation
end
end

-- K2180.InflationReal
section
noncomputable section
namespace K2180.Inflation
open Set Function
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
def Hits (f : X → ℝ) : Prop := ∀ a b : ℝ, a < b → ∃ x, a < f x ∧ f x < b
structure Chart (X : Type) [LinearOrder X] where
  e : X → ℝ
  strict : StrictMono e
  hits : Hits e
theorem rat_hits : Hits ((↑) : ℚ → ℝ) := by
  intro a b h
  exact exists_rat_btwn h
theorem chart_exists (X : Type) [LinearOrder X] [Countable X] [DenselyOrdered X]
    [NoMinOrder X] [NoMaxOrder X] [Nonempty X] : Nonempty (Chart X) := by
  obtain ⟨i⟩ := Order.iso_of_countable_dense X ℚ
  refine ⟨⟨fun x => i x,fun x y h => by dsimp; exact_mod_cast i.strictMono h,?_⟩⟩
  intro a b hab
  obtain ⟨q,hq⟩ := rat_hits a b hab
  exact ⟨i.symm q,by simpa using hq⟩
theorem Hits.dense {f : X → ℝ} (h : Hits f) : DenseRange f := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨s,l,r⟩ := h x (x+ε) (by linarith)
  exact ⟨f s,⟨s,rfl⟩,by rw [Real.dist_eq,abs_of_neg (by linarith : x-f s < 0)]; linarith⟩
theorem Hits.cont {f : ℝ → ℝ} (h : Hits f) (m : Monotone f) : Continuous f := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  rw [and_comm]
  constructor
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    change f x < a at hx
    obtain ⟨y,l,r⟩ := h _ _ hx
    exact ⟨Iio y, fun t ht => (m (show t ≤ y from le_of_lt ht)).trans_lt r,
      isOpen_Iio,lt_of_not_ge (fun e => l.not_ge (m e))⟩
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    change a < f x at hx
    obtain ⟨y,l,r⟩ := h _ _ hx
    exact ⟨Ioi y,fun t ht => l.trans_le (m (show y ≤ t from le_of_lt ht)),
      isOpen_Ioi,lt_of_not_ge (fun e => r.not_ge (m e))⟩
theorem Hits.onto {f : ℝ → ℝ} (h : Hits f) (m : Monotone f) : Surjective f := by
  intro a
  obtain ⟨x,_,l⟩ := h (a-1) a (by linarith)
  obtain ⟨y,r,_⟩ := h a (a+1) (by linarith)
  have xy : x ≤ y := le_of_not_gt fun bad => (l.trans r).not_ge (m bad.le)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc xy (h.cont m).continuousOn
    (show a ∈ Icc (f x) (f y) from ⟨l.le,r.le⟩)
  exact ⟨z,hz⟩
namespace Chart
variable (C : Chart X)
theorem ext {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (C.e x) = g (C.e x)) : f = g :=
  C.hits.dense.equalizer hf hg (funext h)
theorem local_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {U : Set ℝ} (ho : IsOpen U) (h : ∀ x, C.e x ∈ U → f (C.e x) = g (C.e x)) :
    EqOn f g U := by
  intro t ht
  by_contra bad
  have he : IsOpen {z | f z ≠ g z} := (isClosed_eq hf hg).isOpen_compl
  obtain ⟨_,⟨hx,hne⟩,x,rfl⟩ := mem_closure_iff.1 (C.hits.dense t) _ (ho.inter he) ⟨ht,bad⟩
  exact hne (h x hx)
variable (f : X → ℝ)
def lower (u : ℝ) := f '' {x | C.e x ≤ u}
def fill (u : ℝ) : ℝ := sSup (C.lower f u)
theorem lower_ne (u : ℝ) : (C.lower f u).Nonempty := by
  obtain ⟨x,_,r⟩ := C.hits (u-1) u (by linarith)
  exact ⟨f x,x,r.le,rfl⟩
theorem lower_bdd (hf : Monotone f) (u : ℝ) : BddAbove (C.lower f u) := by
  obtain ⟨x,l,_⟩ := C.hits u (u+1) (by linarith)
  refine ⟨f x,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hf (C.strict.le_iff_le.mp (le_trans hy l.le))
theorem fill_mono (hf : Monotone f) : Monotone (C.fill f) := by
  intro u v huv
  apply csSup_le (C.lower_ne f u)
  rintro _ ⟨x,hx,rfl⟩
  exact le_csSup (C.lower_bdd f hf v) ⟨x,le_trans hx huv,rfl⟩
theorem fill_sample (hf : Monotone f) (x : X) : C.fill f (C.e x) = f x := by
  apply le_antisymm
  · apply csSup_le (C.lower_ne f _)
    rintro _ ⟨y,hy,rfl⟩
    exact hf (C.strict.le_iff_le.mp hy)
  · exact le_csSup (C.lower_bdd f hf _) ⟨x,le_refl (C.e x),rfl⟩
theorem fill_hits (hf : Monotone f) (hd : Hits f) : Hits (C.fill f) := by
  intro a b hab
  obtain ⟨x,hx⟩ := hd a b hab
  exact ⟨C.e x,by rwa [C.fill_sample f hf]⟩
theorem fill_strict (hf : StrictMono f) : StrictMono (C.fill f) := by
  intro a b hab
  obtain ⟨x,l,r⟩ := C.hits _ _ hab
  obtain ⟨y,l',r'⟩ := C.hits _ _ r
  have hs : C.fill f (C.e x) < C.fill f (C.e y) := by
    rw [C.fill_sample f hf.monotone,C.fill_sample f hf.monotone]
    exact hf (C.strict.lt_iff_lt.mp l')
  exact lt_of_le_of_lt (C.fill_mono f hf.monotone l.le)
    (hs.trans_le (C.fill_mono f hf.monotone r'.le))
def complete (hf : StrictMono f) (hd : Hits f) : ℝ ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ (C.fill_strict f hf))
    ((C.fill_hits f hf.monotone hd).onto (C.fill_mono f hf.monotone))
theorem complete_sample (hf : StrictMono f) (hd : Hits f) (x : X) :
    C.complete f hf hd (C.e x) = f x := C.fill_sample f hf.monotone x
theorem collapse (hf : Monotone f) (hd : Hits f) :
    Monotone (C.fill f) ∧ Surjective (C.fill f) ∧ Continuous (C.fill f) :=
  let hit := C.fill_hits f hf hd
  let mono := C.fill_mono f hf
  ⟨mono, hit.onto mono, hit.cont mono⟩
theorem lift_exists (u : X ≃ X) (hu : StrictMono u ∨ StrictAnti u) :
    ∃ v : Equiv.Perm ℝ, (StrictMono v ∨ StrictAnti v) ∧ Continuous v ∧
    ∀ x, v (C.e x) = C.e (u x) := by
  rcases hu with hp|hn
  · let g := fun x => C.e (u x)
    have hm : StrictMono g := C.strict.comp hp
    have hd : Hits g := by
      intro a b hab
      obtain ⟨t,ht⟩ := C.hits _ _ hab
      exact ⟨u.symm t,by simpa [g] using ht⟩
    exact ⟨(C.complete g hm hd).toEquiv,Or.inl (C.complete g hm hd).strictMono,
      (C.complete g hm hd).continuous,C.complete_sample g hm hd⟩
  · let g := fun x => -C.e (u x)
    have hm : StrictMono g := fun _ _ h => neg_lt_neg (C.strict (hn h))
    have hd : Hits g := by
      intro a b hab
      obtain ⟨t,l,r⟩ := C.hits _ _ (neg_lt_neg hab)
      exact ⟨u.symm t,by simp only [g, Equiv.apply_symm_apply]; constructor <;> linarith⟩
    let F := C.complete g hm hd
    let v : Equiv.Perm ℝ := F.toEquiv.trans (Equiv.neg ℝ)
    refine ⟨v,Or.inr (show StrictAnti (fun x => -F x) from
      fun _ _ h => neg_lt_neg (F.strictMono h)),F.continuous.neg,fun x => ?_⟩
    change -C.complete g hm hd (C.e x) = _
    rw [complete_sample]; exact neg_neg _
end Chart
end K2180.Inflation
end
end

-- K2180.InflationCloud
section
noncomputable section
namespace K2180.Inflation
open Sheets Set Topology Filter
open scoped Classical
variable {G : Subgroup Perm}
def Boundary (g : G) (x : ℝ) := g.val x = x ∧ ¬ LocalId g x
structure Cloud (G : Subgroup Perm) where
  E : Set ℝ
  ct : Countable E
  hits : Hits (fun x : E => x.val)
  stable : ∀ (g : G) {x}, x ∈ E → g.val x ∈ E
  samples : ∀ (g : G) {x a b : ℝ}, a < x → x < b → Boundary g x →
    ∃ y ∈ E, a < y ∧ y < b ∧ Boundary g y
instance (a : Cloud G) : Countable a.E := a.ct
namespace Cloud
def pick (g : G) (a b : ℚ) : ℝ :=
  if h : ∃ x : ℝ, ↑a < x ∧ x < ↑b ∧ Boundary g x then h.choose else 0
theorem pick_mem {g : G} {a b : ℚ} {x : ℝ}
    (ha : ↑a < x) (hb : x < ↑b) (hx : Boundary g x) :
    ↑a < pick g a b ∧ pick g a b < ↑b ∧ Boundary g (pick g a b) := by
  have h : ∃ x : ℝ, ↑a < x ∧ x < ↑b ∧ Boundary g x := ⟨x,ha,hb,hx⟩
  rw [pick,dif_pos h]
  exact h.choose_spec
theorem exists_cloud (G : Subgroup Perm) [Countable G] (S : Set ℝ) (hS : S.Countable) :
    ∃ A : Cloud G, S ⊆ A.E := by
  let J : Set ℝ := S ∪ range ((↑) : ℚ → ℝ) ∪ range (fun t : G × ℚ × ℚ => pick t.1 t.2.1 t.2.2)
  have hJ : J.Countable := (hS.union (countable_range _)).union (countable_range _)
  letI : Countable J := hJ.to_subtype
  let E := range (fun t : G × J => t.1.val t.2.val)
  have inside (x : ℝ) (hx : x ∈ J) : x ∈ E := ⟨(1,⟨x,hx⟩),rfl⟩
  refine ⟨⟨E,(countable_range _).to_subtype,?_,?_,?_⟩, fun x hx =>
    inside x (.inl (.inl hx))⟩
  · intro a b hab
    obtain ⟨x,hx⟩ := rat_hits a b hab
    exact ⟨⟨_,inside _ (.inl (.inr ⟨x,rfl⟩))⟩,hx⟩
  · rintro g _ ⟨⟨h,x⟩,rfl⟩
    exact ⟨(g*h,x),rfl⟩
  · intro g x a b ha hb hx
    obtain ⟨r,lr,ur⟩ := exists_rat_btwn ha
    obtain ⟨t,lt,ut⟩ := exists_rat_btwn hb
    obtain ⟨l,u,h⟩ := pick_mem ur lt hx
    exact ⟨_,inside _ (.inr ⟨(g,r,t),rfl⟩),lr.trans l,u.trans ut,h⟩
theorem within (A : Cloud G) {a b x : ℝ} (ha : a ∈ A.E) (hb : b ∈ A.E)
    (hx : x ∈ Icc a b) {g : G} (h : Boundary g x) :
    ∃ y ∈ A.E, y ∈ Icc a b ∧ Boundary g y := by
  rcases hx.1.eq_or_lt with k | l
  · exact ⟨x,k ▸ ha,hx,h⟩
  rcases hx.2.eq_or_lt with k | u
  · exact ⟨x,k.symm ▸ hb,hx,h⟩
  obtain ⟨y,hy,ly,uy,by'⟩ := A.samples g l u h
  exact ⟨y,hy,⟨ly.le,uy.le⟩,by'⟩
end Cloud
theorem boundary_between (s : SignedGroup G) {g : G} {a b : ℝ}
    (hf : ∃ z ∈ Icc a b, g.val z = z) (hm : ∃ w ∈ Icc a b, g.val w ≠ w) :
    ∃ x ∈ Icc a b, Boundary g x := by
  by_contra! bad
  let T := {x : ℝ | g.val x = x}
  have hc : IsClosed T := isClosed_eq (Signed.cont (s g)) continuous_id
  have hi (x : ℝ) (hx : x ∈ Icc a b) (ht : x ∈ T) : x ∈ interior T := by
    rw [mem_interior_iff_mem_nhds]
    exact show LocalId g x from by_contra fun k => bad _ hx ⟨ht,k⟩
  obtain ⟨z,hz,kz⟩ := hf
  obtain ⟨w,hw,kw⟩ := hm
  have cover : Icc a b ⊆ interior T ∪ Tᶜ := by
    intro x hx
    by_cases ht : x ∈ T
    · exact .inl (hi x hx ht)
    · exact .inr ht
  obtain ⟨x,_,ix,nx⟩ := isPreconnected_Icc (a := a) (b := b)
    (interior T) (Tᶜ) isOpen_interior hc.isOpen_compl cover
    ⟨z,hz,hi z hz kz⟩ ⟨w,hw,kw⟩
  exact nx (interior_subset ix)
theorem fixed_between {g : G} (hg : pos g) {a b : ℝ}
    (h : ∀ n : ℤ, (g ^ n).val a ≤ b) : ∃ x ∈ Icc a b, g.val x = x := by
  let S := range (fun n : ℤ => (g ^ n).val a)
  let e : ℝ ≃o ℝ := { toEquiv := g.val, map_rel_iff' := hg.le_iff_le }
  have hn : S.Nonempty := range_nonempty _
  have hb : b ∈ upperBounds S := by rintro _ ⟨n,rfl⟩; exact h n
  have hs : IsLUB S (sSup S) := isLUB_csSup hn ⟨b,hb⟩
  refine ⟨sSup S,⟨hs.1 (show a ∈ S from ⟨0,by dsimp; rw [zpow_zero]; rfl⟩),hs.2 hb⟩,?_⟩
  have he : e '' S = S := by
    ext x; constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      refine ⟨1+n,?_⟩
      change (g^(1+n)).val a = g.val ((g^n).val a)
      rw [zpow_add,zpow_one,mul_val]
    · rintro ⟨n,rfl⟩
      refine ⟨(g^(n-1)).val a,⟨n-1,rfl⟩,?_⟩
      change g.val ((g^(n-1)).val a) = _
      have e' : g * g ^ (n-1) = g^n := by
        calc
          _ = g ^ (1:ℤ) * g ^ (n-1) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add,show 1+(n-1) = n by omega]
      rw [← mul_val,e']
  have h' : IsLUB (e '' S) (e (sSup S)) := e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact hs)
  rw [he] at h'
  exact h'.unique hs
theorem Cloud.gap (A : Cloud G) (s : SignedGroup G) {g : G} (hg : pos g)
    {a b : ℝ} (ha : a ∈ A.E) (hb : b ∈ A.E)
    (h : ∀ n : ℤ, (g ^ n).val a ≤ b) (m : ∃ w ∈ Icc a b, g.val w ≠ w) :
    ∃ z ∈ A.E, z ∈ Icc a b ∧ Boundary g z := by
  obtain ⟨x,hx,bx⟩ := boundary_between s (fixed_between hg h) m
  exact A.within ha hb hx bx
end K2180.Inflation
end
end

-- K2180.InflationChain
section
noncomputable section
namespace K2180.Inflation
open Sheets
def twist : Bool → ℚ → ℚ
  | false, t => t
  | true, t => -t
theorem twist_twice (b : Bool) (r : ℚ) : twist b (twist b r) = r := by
  cases b <;> simp [twist]
variable {G : Subgroup Perm}
namespace Cocycle
variable (C : Cocycle G)
def step (g : G) (p : Head) (t : ℚ) :=
  twist (move g p).2 (C.u g p (twist p.2 t))
theorem step_one (p : Head) (t : ℚ) : C.step 1 p t = t := by
  rw [step,move_one,C.unit]
  exact twist_twice _ _
theorem step_mul (s : SignedGroup G) (g h : G) (p : Head) (t : ℚ) :
    C.step (g*h) p t = C.step g (move h p) (C.step h p t) := by
  unfold step
  rw [move_mul s,C.prod,twist_twice]; rfl
theorem step_mono {g : G} (hg : pos g) (p : Head) : StrictMono (C.step g p) := by
  intro x y h
  unfold step move
  rw [rev_pos hg]
  cases p.2
  · exact (C.u _ _).strictMono h
  · exact neg_lt_neg ((C.u _ _).strictMono (neg_lt_neg h))
theorem step_anti {g : G} (hg : neg g) (p : Head) : StrictAnti (C.step g p) := by
  intro x y h
  unfold step move
  rw [rev_neg hg]
  cases p.2
  · exact neg_lt_neg ((C.u _ _).strictMono h)
  · exact (C.u _ _).strictMono (neg_lt_neg h)
theorem step_eq (s : SignedGroup G) {g : G} {p : Head} (h : LocalId g p.1) (t : ℚ) :
    C.step g p t = t := by
  unfold step
  rw [local_move s h,C.local_id h]
  exact twist_twice _ _
end Cocycle
namespace Cloud
variable (A : Cloud G)
abbrev Spot := A.E ×ₗ (Bool ×ₗ ℚ)
def pt (x : A.E) (b : Bool) (t : ℚ) : A.Spot := toLex (x,toLex (b,t))
def base (p : A.Spot) : A.E := (ofLex p).1
def side (p : A.Spot) : Bool := (ofLex (ofLex p).2).1
def tail (p : A.Spot) : ℚ := (ofLex (ofLex p).2).2
def down (p : A.Spot) : ℝ := (A.base p).val
theorem decom (p : A.Spot) : ∃ x b t, p = A.pt x b t := ⟨A.base p,A.side p,A.tail p,rfl⟩
theorem down_pt (x : A.E) (b : Bool) (t : ℚ) : A.down (A.pt x b t) = x.val := rfl
theorem lt_iff {x y : A.E} {a b : Bool} {t u : ℚ} :
    A.pt x a t < A.pt y b u ↔ x.val < y.val ∨ x = y ∧ (a < b ∨ a = b ∧ t < u) := by
  simp only [pt,Prod.Lex.toLex_lt_toLex]
  rfl
theorem under {x y : A.E} (h : x.val < y.val) {a b : Bool} {t u : ℚ} :
    A.pt x a t < A.pt y b u := A.lt_iff.mpr (.inl h)
theorem lower (x : A.E) (t u : ℚ) : A.pt x false t < A.pt x true u :=
  A.lt_iff.mpr (.inr ⟨rfl,.inl (by decide)⟩)
theorem strict (x : A.E) (a : Bool) : StrictMono (A.pt x a) :=
  fun _ _ h => A.lt_iff.mpr (.inr ⟨rfl,.inr ⟨rfl,h⟩⟩)
theorem down_mono : Monotone A.down := by
  intro p q h
  exact Prod.Lex.monotone_fst p q h
theorem down_hits : Hits A.down := by
  intro a b h
  obtain ⟨x,hx⟩ := A.hits a b h
  exact ⟨A.pt x false 0,hx⟩
instance inhabited : Nonempty A.Spot := by
  obtain ⟨x,_⟩ := A.hits 0 1 zero_lt_one
  exact ⟨A.pt x false 0⟩
def transport (g : G) (x : A.E) : A.E := ⟨g.val x.val,A.stable g x.2⟩
variable (C : Cocycle G)
def send (g : G) (p : A.Spot) : A.Spot :=
  A.pt (A.transport g (A.base p)) (rev g ^^ A.side p)
    (C.step g (A.down p,A.side p) (A.tail p))
theorem send_pt (g : G) (x : A.E) (b : Bool) (t : ℚ) :
    A.send C g (A.pt x b t) =
      A.pt (A.transport g x) (rev g ^^ b) (C.step g (x.val,b) t) := rfl
theorem send_down (g : G) (p : A.Spot) : A.down (A.send C g p) = g.val (A.down p) := rfl
theorem send_one (p : A.Spot) : A.send C 1 p = p := by
  obtain ⟨x,b,t,rfl⟩ := A.decom p
  rw [send_pt,C.step_one,rev_one]
  cases b <;> rfl
theorem send_mul (s : SignedGroup G) (g h : G) (p : A.Spot) :
    A.send C (g*h) p = A.send C g (A.send C h p) := by
  obtain ⟨x,b,t,rfl⟩ := A.decom p
  rw [send_pt,send_pt,send_pt,C.step_mul s,rev_mul s]
  have he : ((rev g ^^ rev h) ^^ b) = (rev g ^^ (rev h ^^ b)) := by
    cases rev g <;> cases rev h <;> cases b <;> rfl
  rw [he]
  rfl
theorem send_mono {g : G} (hg : pos g) : StrictMono (A.send C g) := by
  intro p q h
  obtain ⟨x,a,t,rfl⟩ := A.decom p
  obtain ⟨y,b,u,rfl⟩ := A.decom q
  rw [send_pt,send_pt,rev_pos hg]
  simp only [Bool.false_xor]
  rcases A.lt_iff.mp h with l|⟨rfl,l|⟨rfl,l⟩⟩
  · exact A.under (hg l)
  · exact A.lt_iff.mpr (.inr ⟨rfl,.inl l⟩)
  · exact A.strict _ _ (C.step_mono hg _ l)
theorem send_anti {g : G} (hg : neg g) : StrictAnti (A.send C g) := by
  intro p q h
  obtain ⟨x,a,t,rfl⟩ := A.decom p
  obtain ⟨y,b,u,rfl⟩ := A.decom q
  rw [send_pt,send_pt,rev_neg hg]
  rcases A.lt_iff.mp h with l|⟨rfl,l|⟨rfl,l⟩⟩
  · exact A.under (hg l)
  · have h' : (true ^^ b) < (true ^^ a) := by cases a <;> cases b <;> simp_all
    exact A.lt_iff.mpr (.inr ⟨rfl,.inl h'⟩)
  · exact A.strict _ _ (C.step_anti hg _ l)
theorem send_local (s : SignedGroup G) {g : G} {p : A.Spot} (h : LocalId g (A.down p)) :
    A.send C g p = p := by
  obtain ⟨x,b,t,rfl⟩ := A.decom p
  have hu : LocalId g (x.val,b).1 := h
  have he := local_move s (p := (x.val,b)) hu
  have hx : A.transport g x = x := Subtype.ext (congrArg Prod.fst he)
  have hb : (rev g ^^ b) = b := congrArg Prod.snd he
  rw [send_pt,hx,hb,C.step_eq s hu]
def perm (s : SignedGroup G) (g : G) : Equiv.Perm A.Spot where
  toFun := A.send C g
  invFun := A.send C g⁻¹
  left_inv p := by rw [← send_mul _ _ s,inv_mul_cancel,send_one]
  right_inv p := by rw [← send_mul _ _ s,mul_inv_cancel,send_one]
theorem signed (s : SignedGroup G) (g : G) :
    StrictMono (A.perm C s g) ∨ StrictAnti (A.perm C s g) :=
  (s g).imp (A.send_mono C) (A.send_anti C)
def inc (s : SignedGroup G) {g : G} (hg : pos g) : A.Spot ≃o A.Spot where
  toEquiv := A.perm C s g
  map_rel_iff' := (A.send_mono C hg).le_iff_le
theorem inc_send (s : SignedGroup G) {g : G} (hg : pos g) (t : A.Spot) :
    A.inc C s hg t = A.send C g t := rfl
end Cloud
end K2180.Inflation
end
end

-- K2180.InflationHalves
section
noncomputable section
namespace K2180.Inflation
open Sheets Set
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
theorem advance (f : X ≃o X) (m n : ℤ) (x : X) : (f ^ (m+n)) x = (f ^ m) ((f ^ n) x) := by
  rw [zpow_add]; rfl
theorem follow {f : X ≃o X} {g : Y ≃o Y} {i : X → Y} (h : ∀ t, g (i t) = i (f t))
    (n : ℤ) (t : X) : (g ^ n) (i t) = i ((f ^ n) t) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero]; rfl
  | succ k ih => rw [add_comm,advance,advance,zpow_one,zpow_one,ih,h]
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm,advance,advance,zpow_neg_one,zpow_neg_one,ih]
    apply g.injective
    rw [h]
    exact (g.apply_symm_apply _).trans (congrArg i (f.apply_symm_apply _)).symm
namespace Mirror
def inv (f : ℚ ≃o ℚ) : ℚ ≃o ℚ where
  toFun t := -f (-t)
  invFun t := -f.symm (-t)
  left_inv := fun x => by simp
  right_inv := fun x => by simp
  map_rel_iff' := by intro a b; simp
theorem inv_apply (f : ℚ ≃o ℚ) (t : ℚ) : inv f t = -f (-t) := rfl
theorem inv_pow (f : ℚ ≃o ℚ) (n : ℤ) (t : ℚ) : (inv f ^ n) t = -((f ^ n) (-t)) :=
  ((congrArg (inv f ^ n) (neg_neg t)).symm).trans
    (follow (f := f) (g := inv f) (i := fun t => -t) (fun z => by simp [inv_apply]) n (-t))
theorem color {f : ℚ ≃o ℚ} {t : ℚ} {c : Ordering} (h : cmp (f t) t = c.swap) :
    cmp (inv f (-t)) (-t) = c := by
  rw [inv_apply,neg_neg]
  cases c
  · exact (cmp_eq_lt_iff _ _).mpr (neg_lt_neg ((cmp_eq_gt_iff _ _).mp h))
  · exact (cmp_eq_eq_iff _ _).mpr (congrArg Neg.neg ((cmp_eq_eq_iff _ _).mp h))
  · exact (cmp_eq_gt_iff _ _).mpr (neg_lt_neg ((cmp_eq_lt_iff _ _).mp h))
theorem vivid {f : ℚ ≃o ℚ} (m : Vivid f) : Vivid (inv f) := by
  constructor
  · intro t c
    obtain ⟨⟨x,l,hx⟩,⟨y,r,hy⟩⟩ := m.sides (-t) c.swap
    exact ⟨⟨-y,by linarith,color hy⟩,⟨-x,by linarith,color hx⟩⟩
  · intro a b h k c
    obtain ⟨w,⟨u,v⟩,hw⟩ := k
    have hl (n : ℤ) : (f ^ n) (-b) < -a := by
      have t := h (-n)
      rw [inv_pow,zpow_neg] at t
      apply (f ^ n).lt_symm_apply.mp
      change -b < (f ^ n)⁻¹ (-a)
      linarith
    have hm : f (-w) ≠ -w := fun e => hw (by rw [inv_apply,e,neg_neg])
    obtain ⟨x,l,r,hx⟩ := m.mixed _ _ hl ⟨-w,⟨neg_le_neg v,neg_le_neg u⟩,hm⟩ c.swap
    exact ⟨-x,by linarith,by linarith,color hx⟩
  · intro t ht
    rw [inv_apply] at ht
    obtain ⟨a,b,l,r,e⟩ := m.solid (-t) (by linarith)
    refine ⟨-b,-a,by linarith,by linarith,?_⟩
    rintro x ⟨hx,hy⟩
    rw [inv_apply,e (-x) ⟨by linarith,by linarith⟩,neg_neg]
end Mirror
namespace Cloud
variable {G : Subgroup Perm} (A : Cloud G) (C : Cocycle G) (s : SignedGroup G)
variable {g : G} (hg : pos g)
def half (x : A.E) (b : Bool) : ℚ ≃o ℚ :=
  if b then Mirror.inv (C.u g (x.val,b)) else C.u g (x.val,b)
theorem half_apply {x : A.E} (hx : g.val x.val = x.val) (b : Bool) (t : ℚ) :
    A.inc C s hg (A.pt x b t) = A.pt x b (A.half C (g := g) x b t) := by
  have e : A.transport g x = x := Subtype.ext hx
  rw [inc_send,send_pt,e,rev_pos hg]
  unfold Cocycle.step move half
  rw [rev_pos hg]
  cases b <;> rfl
include hg in
theorem half_vivid (hC : C.Full) {x : A.E} (hx : Boundary g x.val) (b : Bool) :
    Vivid (A.half C (g := g) x b) := by
  have he : move g (x.val,b) = (x.val,b) := by
    unfold move; rw [rev_pos hg,hx.1]; cases b <;> rfl
  have hv := hC g _ he hx.2
  cases b
  · exact hv
  · exact Mirror.vivid hv
theorem half_convex {x : A.E} {b : Bool} {t u : ℚ} {z : A.Spot}
    (h : z ∈ Icc (A.pt x b t) (A.pt x b u)) :
    ∃ r ∈ Icc t u, z = A.pt x b r := by
  obtain ⟨y,a,r,rfl⟩ := A.decom z
  have e : x = y := Subtype.ext (le_antisymm (A.down_mono h.1) (A.down_mono h.2))
  subst y
  have l : b ≤ a := Prod.Lex.monotone_fst (toLex (b,t)) (toLex (a,r))
    (by simpa [pt,Prod.Lex.toLex_le_toLex] using h.1)
  have k : a ≤ b := Prod.Lex.monotone_fst (toLex (a,r)) (toLex (b,u))
    (by simpa [pt,Prod.Lex.toLex_le_toLex] using h.2)
  have e' := le_antisymm l k
  subst a
  exact ⟨r,⟨(A.strict x b).le_iff_le.mp h.1,(A.strict x b).le_iff_le.mp h.2⟩,rfl⟩
theorem half_color {x : A.E} (hx : g.val x.val = x.val) (b : Bool) (t : ℚ) :
    cmp (A.inc C s hg (A.pt x b t)) (A.pt x b t) =
      cmp (A.half C (g := g) x b t) t := by
  rw [A.half_apply C s hg hx]
  exact cmp_mono (A.strict _ _) _ _
theorem half_sides (hC : C.Full) {x : A.E} (hx : Boundary g x.val) (b : Bool)
    (t : ℚ) (c : Ordering) :
    (∃ r < t, cmp (A.inc C s hg (A.pt x b r)) (A.pt x b r) = c) ∧
    (∃ r > t, cmp (A.inc C s hg (A.pt x b r)) (A.pt x b r) = c) := by
  simp only [A.half_color C s hg hx.1]
  exact (A.half_vivid C hg hC hx b).sides t c
theorem half_solid (hC : C.Full) {x : A.E} (hx : g.val x.val = x.val) (b : Bool)
    {t : ℚ} (h : A.inc C s hg (A.pt x b t) = A.pt x b t) :
    ∃ a d, a < A.pt x b t ∧ A.pt x b t < d ∧
        ∀ z ∈ Ioo a d, A.inc C s hg z = z := by
  by_cases idg : LocalId g x.val
  · obtain ⟨r,hr⟩ := exists_lt t
    obtain ⟨u,hu⟩ := exists_gt t
    refine ⟨A.pt x b r,A.pt x b u,A.strict x b hr,A.strict x b hu,?_⟩
    intro z hz
    obtain ⟨v,_,rfl⟩ := A.half_convex (Ioo_subset_Icc_self hz)
    exact A.send_local C s idg
  · rw [A.half_apply C s hg hx] at h
    have hv := A.half_vivid C hg hC (x := x) ⟨hx,idg⟩ b
    obtain ⟨r,u,lr,lu,k⟩ := hv.solid _ ((A.strict _ _).injective h)
    refine ⟨A.pt x b r,A.pt x b u,A.strict x b lr,A.strict x b lu,?_⟩
    intro z hz
    obtain ⟨v,_,rfl⟩ := A.half_convex (Ioo_subset_Icc_self hz)
    rw [A.half_apply C s hg hx,k v ⟨(A.strict x b).lt_iff_lt.mp hz.1,
      (A.strict x b).lt_iff_lt.mp hz.2⟩]
theorem half_mixed (hC : C.Full) {x : A.E} (hx : g.val x.val = x.val)
    (b : Bool) {t u : ℚ}
    (h : ∀ n : ℤ, (A.inc C s hg ^ n) (A.pt x b t) < A.pt x b u)
    (m : ∃ w ∈ Icc (A.pt x b t) (A.pt x b u), A.inc C s hg w ≠ w)
    (c : Ordering) :
    ∃ z, A.pt x b t < z ∧ z < A.pt x b u ∧ cmp (A.inc C s hg z) z = c := by
  obtain ⟨w,hw,hw'⟩ := m
  obtain ⟨r,hr,rfl⟩ := A.half_convex hw
  have e := A.half_apply C s hg hx b
  have hb : Boundary g x.val := ⟨hx,fun hh => hw' (A.send_local C s hh)⟩
  have hv := A.half_vivid C hg hC hb b
  have a (n : ℤ) : (A.half C (g := g) x b ^ n) t < u := by
    apply (A.strict x b).lt_iff_lt.mp
    rw [← follow e]
    exact h n
  have k : A.half C (g := g) x b r ≠ r := fun q => hw' (by rw [e,q])
  obtain ⟨z,l,d,hz⟩ := hv.mixed _ _ a ⟨r,hr,k⟩ c
  exact ⟨A.pt x b z,A.strict x b l,A.strict x b d,(A.half_color C s hg hx b z).trans hz⟩
end Cloud
end K2180.Inflation
end
end

-- K2180.InflationColors
section
noncomputable section
namespace K2180.Inflation
open Sheets Set
structure Pattern {X : Type} [LinearOrder X] (f : X ≃o X) : Prop where
  mixed : ∀ (x y : X), (∀ n : ℤ, (f ^ n) x < y) →
    (∃ w ∈ Icc x y, f w ≠ w) → ∀ c : Ordering,
      ∃ z : X, x < z ∧ z < y ∧ cmp (f z) z = c
  solid : ∀ x : X, f x = x →
    ∃ a b : X, a < x ∧ x < b ∧ ∀ z ∈ Ioo a b, f z = z
namespace Cloud
variable {G : Subgroup Perm} (A : Cloud G) (C : Cocycle G) (s : SignedGroup G)
variable {g : G} (hg : pos g)
theorem inc_power (p : A.Spot) (n : ℤ) :
    (A.inc C s hg ^ n) p = A.send C (g ^ n) p := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero,A.send_one]; rfl
  | succ k ih =>
    rw [add_comm,advance,zpow_add,zpow_one,zpow_one,A.send_mul C s,ih]
    rfl
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm,advance,zpow_add,zpow_neg_one,zpow_neg_one,
      A.send_mul C s,ih]
    rfl
theorem inc_down (p : A.Spot) : A.down (A.inc C s hg p) = g.val (A.down p) := rfl
theorem separated {p q : A.Spot} (l : ∀ n : ℤ, (A.inc C s hg ^ n) p < q) (n : ℤ) :
    (g ^ n).val (A.down p) ≤ A.down q := by
  have e := A.down_mono (l n).le
  rw [A.inc_power C s hg,A.send_down] at e
  exact e
theorem boundary_sample {p q : A.Spot}
    (l : ∀ n : ℤ, (A.inc C s hg ^ n) p < q)
    (m : ∃ w ∈ Icc p q, A.inc C s hg w ≠ w) :
    ∃ z : A.E, z.val ∈ Icc (A.down p) (A.down q) ∧ Boundary g z.val := by
  obtain ⟨w,⟨a,b⟩,hw⟩ := m
  have h : A.down w ∈ Icc (A.down p) (A.down q) := ⟨A.down_mono a,A.down_mono b⟩
  by_cases he : g.val (A.down w) = A.down w
  · exact ⟨A.base w,h,he,fun k => hw (A.send_local C s k)⟩
  obtain ⟨z,hz,kz,bz⟩ := A.gap s hg (A.base p).property (A.base q).property
    (A.separated C s hg l) ⟨_,h,he⟩
  exact ⟨⟨z,hz⟩,kz,bz⟩
theorem across (hC : C.Full) {x y z : A.E} (hxy : x.val < y.val)
    (hz : z.val ∈ Icc x.val y.val) (bz : Boundary g z.val)
    (a b : Bool) (t u : ℚ) (c : Ordering) :
    ∃ w, A.pt x a t < w ∧ w < A.pt y b u ∧ cmp (A.inc C s hg w) w = c := by
  rcases hz.1.eq_or_lt with ex|lx
  · have e : x = z := Subtype.ext ex
    subst z
    obtain ⟨r,l,k⟩ := (A.half_sides C s hg hC bz a t c).2
    exact ⟨_,A.strict _ _ l,A.under hxy,k⟩
  rcases hz.2.eq_or_lt with ey|ly
  · have e : z = y := Subtype.ext ey
    subst z
    obtain ⟨r,l,k⟩ := (A.half_sides C s hg hC bz b u c).1
    exact ⟨_,A.under hxy,A.strict _ _ l,k⟩
  obtain ⟨r,_,k⟩ := (A.half_sides C s hg hC bz false 0 c).1
  exact ⟨_,A.under lx,A.under ly,k⟩
theorem pattern (hC : C.Full) : Pattern (A.inc C s hg) := by
  constructor
  · intro p q l m c
    obtain ⟨x,a,t,rfl⟩ := A.decom p
    obtain ⟨y,b,u,rfl⟩ := A.decom q
    obtain ⟨z,kz,bz⟩ := A.boundary_sample C s hg l m
    change z.val ∈ Icc x.val y.val at kz
    have h := l 0
    rw [zpow_zero] at h
    rcases A.lt_iff.mp h with hxy|⟨rfl,ab⟩
    · exact A.across C s hg hC hxy kz bz a b t u c
    have ex : z = x := Subtype.ext (le_antisymm kz.2 kz.1)
    subst z
    rcases ab with ab|⟨rfl,_⟩
    · obtain ⟨r,d,k⟩ := (A.half_sides C s hg hC bz a t c).2
      exact ⟨_,A.strict _ _ d,A.lt_iff.mpr (.inr ⟨rfl,.inl ab⟩),k⟩
    exact A.half_mixed C s hg hC bz.1 a l m c
  · intro p hp
    obtain ⟨x,a,t,rfl⟩ := A.decom p
    have hx : g.val x.val = x.val := congrArg A.down hp
    exact A.half_solid C s hg hC hx a hp
end Cloud
end K2180.Inflation
end
end

-- K2180.InflationNormalize
section
noncomputable section
namespace K2180.Inflation
open Set
structure Shifts where
  T : ℤ → ℝ ≃o ℝ
  unit : ∀ x, T 0 x = x
  prod : ∀ n m x, T (n+m) x = T n (T m x)
  π : ℝ → ℝ
  mono : Monotone π
  proj : ∀ n x, π (T n x) = π x + n / 2
namespace Shifts
variable (D : Shifts)
theorem below {x y : ℝ} (h : D.π x < D.π y) : x < y :=
  lt_of_not_ge fun k => h.not_ge (D.mono k)
theorem strict (x : ℝ) : StrictMono fun n => D.T n x := by
  intro m n h
  apply D.below
  rw [D.proj,D.proj]
  have e : (m:ℝ) < n := by exact_mod_cast h
  linarith
theorem pos : 0 < D.T 1 0 := by
  simpa only [D.unit] using D.strict 0 (show (0 : ℤ) < 1 by decide)
theorem partition (x : ℝ) : ∃ n : ℤ, D.T n 0 ≤ x ∧ x < D.T (n+1) 0 := by
  let n := ⌊2 * (D.π x - D.π 0)⌋
  have h₁ : (n:ℝ) ≤ 2 * (D.π x - D.π 0) := Int.floor_le _
  have h₂ : 2 * (D.π x - D.π 0) < (n:ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_or_gt (D.T n 0) x with a | a
  · refine ⟨n,a,D.below ?_⟩
    rw [D.proj]; push_cast; linarith
  · refine ⟨n-1,(D.below ?_).le,by rw [sub_add_cancel]; exact a⟩
    rw [D.proj]; push_cast; linarith
abbrev Cell := Set.Ico (0:ℝ) (D.T 1 0)
abbrev Labels := ℤ ×ₗ D.Cell
def place (i : D.Labels) : ℝ := D.T (ofLex i).1 (ofLex i).2.val
def value (i : D.Labels) : ℝ :=
  ((ofLex i).1 : ℝ) / 2 + ((ofLex i).2.val / D.T 1 0) / 2
theorem place_onto : Function.Surjective D.place := by
  intro x
  obtain ⟨n,l,r⟩ := D.partition x
  have h : (D.T n).symm x ∈ Ico 0 (D.T 1 0) := by
    rw [D.prod] at r
    exact ⟨(D.T n).le_symm_apply.mpr l,(D.T n).symm_apply_lt.mpr r⟩
  exact ⟨toLex (n,⟨_,h⟩),(D.T n).apply_symm_apply x⟩
theorem place_strict : StrictMono D.place := by
  intro a b h
  rcases Prod.Lex.lt_iff.mp h with h | ⟨e,h⟩
  · have m : (ofLex a).1 + 1 ≤ (ofLex b).1 := h
    have r := (D.T (ofLex a).1).strictMono (ofLex a).2.property.2
    rw [← D.prod] at r
    exact r.trans_le (((D.strict 0).monotone m).trans
      ((D.T (ofLex b).1).monotone (ofLex b).2.property.1))
  · unfold place
    rw [e]
    exact (D.T _).strictMono h
theorem value_strict : StrictMono D.value := by
  intro a b h
  rcases Prod.Lex.lt_iff.mp h with h | ⟨e,h⟩
  · have m : (ofLex a).1 + 1 ≤ (ofLex b).1 := h
    have e : ((ofLex a).1 : ℝ) + 1 ≤ (ofLex b).1 := by exact_mod_cast m
    have l := div_nonneg (ofLex b).2.property.1 D.pos.le
    have r := (div_lt_one D.pos).mpr (ofLex a).2.property.2
    unfold value
    linarith
  · unfold value
    rw [e]
    exact add_lt_add_right (div_lt_div_of_pos_right (div_lt_div_of_pos_right (show (ofLex a).2.val < (ofLex b).2.val from h) D.pos)
      (by norm_num)) _
theorem value_onto : Function.Surjective D.value := by
  intro x
  let n := ⌊2*x⌋
  have l : (n:ℝ) ≤ 2*x := Int.floor_le _
  have r : 2*x < (n:ℝ)+1 := Int.lt_floor_add_one _
  have h : (2*x-n)*D.T 1 0 ∈ Ico 0 (D.T 1 0) := by
    exact ⟨mul_nonneg (sub_nonneg.mpr l) D.pos.le,
      mul_lt_of_lt_one_left D.pos (by linarith)⟩
  refine ⟨toLex (n,⟨_,h⟩),?_⟩
  change (n:ℝ)/2+((2*x-n)*D.T 1 0/D.T 1 0)/2=x
  rw [mul_div_cancel_right₀ _ D.pos.ne']; ring
def src : D.Labels ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ D.place_strict) D.place_onto
def dst : D.Labels ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ D.value_strict) D.value_onto
def coord : ℝ ≃o ℝ := D.src.symm.trans D.dst
theorem coord_at (i : D.Labels) : D.coord (D.place i) = D.value i := by
  change D.dst (D.src.symm (D.src i)) = D.dst i
  rw [OrderIso.symm_apply_apply]
theorem coord_shift (n : ℤ) (x : ℝ) : D.coord (D.T n x) = D.coord x + n/2 := by
  obtain ⟨i,rfl⟩ := D.place_onto x
  let j : D.Labels := toLex (n + (ofLex i).1, (ofLex i).2)
  have h : D.T n (D.place i) = D.place j := (D.prod _ _ _).symm
  rw [h,D.coord_at,D.coord_at]
  change ((↑(n + (ofLex i).1) : ℝ)/2 + ((ofLex i).2.val / D.T 1 0) / 2) = _
  unfold value
  push_cast; ring
theorem normalize (R : ℝ → ℝ) (ha : StrictAnti R) (hr : ∀ x, R (R x) = x)
    (hc : ∀ n x, R (D.T n x) = D.T (-n) (R x)) :
    ∃ H : ℝ ≃o ℝ, (∀ n x, H (D.T n x) = H x + n / 2) ∧ (∀ x, H (R x) = -H x) := by
  let u := fun x => (D.coord x - D.coord (R x)) / 2
  have hs : StrictMono u := by
    intro x y h
    have l := D.coord.strictMono h
    have r := D.coord.strictMono (ha h)
    unfold u; linarith
  have hv (n : ℤ) (x : ℝ) : u (D.T n x) = u x + n/2 := by
    unfold u
    rw [hc,D.coord_shift,D.coord_shift]
    push_cast; ring
  have hk (x : ℝ) : u (R x) = -u x := by
    unfold u; rw [hr]; ring
  have hc' : Continuous R := by
    have hm : Monotone (fun t => -R t) := fun _ _ h => neg_le_neg (ha.antitone h)
    have hu := hm.continuous_of_surjective (fun x => ⟨R (-x),by simp [hr]⟩)
    simpa only [neg_neg] using (show Continuous (fun t => - - R t) from hu.neg)
  have hu : Continuous u := (D.coord.continuous.sub
    (D.coord.continuous.comp hc')).div_const _
  have onto : Function.Surjective u := by
    intro x
    let n := ⌊2*(x-u 0)⌋
    have l : (n:ℝ) ≤ 2*(x-u 0) := Int.floor_le _
    have r : 2*(x-u 0) < (n:ℝ)+1 := Int.lt_floor_add_one _
    have h : x ∈ Icc (u (D.T n 0)) (u (D.T (n+1) 0)) := by
      rw [hv,hv]
      push_cast; constructor <;> linarith
    exact intermediate_value_univ _ _ hu h
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ hs) onto,hv,hk⟩
end Shifts
end K2180.Inflation
end
end

-- K2180.InflationLift
section
noncomputable section
namespace K2180.Inflation
open Sheets Set Function
def shift (n : ℤ) : Perm where
  toFun x := x + n/2
  invFun x := x - n/2
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _
def flip (n : ℤ) : Perm where
  toFun x := n/2 - x
  invFun x := n/2 - x
  left_inv x := sub_sub_cancel _ x
  right_inv x := sub_sub_cancel _ x
theorem shift_val (n : ℤ) (x : ℝ) : shift n x = x + n/2 := rfl
theorem flip_val (n : ℤ) (x : ℝ) : flip n x = n/2 - x := rfl
def AllGrid (G : Subgroup Perm) : Prop := ∀ n, shift n ∈ G ∧ flip n ∈ G
variable {G : Subgroup Perm}
structure Realization (A : Cloud G) (C : Cocycle G) where
  chart : Chart A.Spot
  π : ℝ → ℝ
  mono : Monotone π
  onto : Surjective π
  down : ∀ t, π (chart.e t) = A.down t
  lift : G →* Perm
  signed : ∀ g, Signed (lift g)
  sample : ∀ g t, lift g (chart.e t) = chart.e (A.send C g t)
namespace Realization
variable {A : Cloud G} {C : Cocycle G} (L : Realization A C)
theorem realize (A : Cloud G) (C : Cocycle G) (s : SignedGroup G) (D : Chart A.Spot) :
    ∃ L : Realization A C, L.chart = D := by
  choose f hf hcont hx using fun g : G => D.lift_exists (A.perm C s g) (A.signed C s g)
  have eval (g : G) (t : A.Spot) : f g (D.e t) = D.e (A.send C g t) := hx g t
  have mul (g h : G) : f (g*h) = f g * f h := by
    have h' : (⇑(f (g*h))) = f g ∘ f h := by
      apply D.ext (hcont _) ((hcont g).comp (hcont h))
      intro t
      rw [Function.comp_apply,eval,eval,eval,A.send_mul C s]
    exact Equiv.ext (congrFun h')
  obtain ⟨hm,ho,_⟩ := D.collapse A.down A.down_mono A.down_hits
  exact ⟨⟨D,D.fill A.down,hm,ho,D.fill_sample _ A.down_mono,MonoidHom.mk' f mul,hf,eval⟩,rfl⟩
theorem cont : Continuous L.π := L.mono.continuous_of_surjective L.onto
theorem continuous (g : G) : Continuous (L.lift g) := Signed.cont (L.signed g)
theorem proj (s : SignedGroup G) (g : G) (x : ℝ) : L.π (L.lift g x) = g.val (L.π x) := by
  have h : L.π ∘ L.lift g = g.val ∘ L.π := by
    apply L.chart.ext (L.cont.comp (L.continuous g)) ((Signed.cont (s g)).comp L.cont)
    intro t
    rw [Function.comp_apply,Function.comp_apply,L.sample,L.down,L.down,A.send_down]
  exact congrFun h x
theorem mono_lift {g : G} (h : pos g) : StrictMono (L.lift g) := by
  rcases L.signed g with hm|ha
  · exact hm
  obtain ⟨t,_⟩ := L.chart.hits 0 1 zero_lt_one
  obtain ⟨u,k⟩ := exists_gt t
  have bad := ha (L.chart.strict k)
  rw [L.sample,L.sample] at bad
  exact False.elim ((L.chart.strict (A.send_mono C h k)).asymm bad)
theorem anti_lift {g : G} (h : neg g) : StrictAnti (L.lift g) := by
  rcases L.signed g with hm|ha
  · obtain ⟨t,_⟩ := L.chart.hits 0 1 zero_lt_one
    obtain ⟨u,k⟩ := exists_gt t
    have bad := hm (L.chart.strict k)
    rw [L.sample,L.sample] at bad
    exact False.elim (bad.asymm (L.chart.strict (A.send_anti C h k)))
  exact ha
theorem lift_mul (a b : G) (x : ℝ) : L.lift (a*b) x = L.lift a (L.lift b x) := by
  rw [map_mul]; rfl
theorem lift_inv (a : G) (x : ℝ) : L.lift a⁻¹ x = (L.lift a).symm x := by
  rw [map_inv]; rfl
theorem lift_one (x : ℝ) : L.lift 1 x = x := by rw [map_one]; rfl
theorem lift_germ (s : SignedGroup G) {g h : G} {U : Set ℝ} (ho : IsOpen U)
    (e : EqOn g.val h.val U) : EqOn (L.lift g) (L.lift h) (L.π ⁻¹' U) := by
  apply L.chart.local_eq (L.continuous g) (L.continuous h) (ho.preimage L.cont)
  intro t ht
  rw [mem_preimage,L.down] at ht
  have m : LocalId (h⁻¹*g) (A.down t) := by
    unfold LocalId
    filter_upwards [ho.mem_nhds ht] with y hy
    rw [mul_val,inv_val,e hy,Equiv.symm_apply_apply]; rfl
  have v := L.sample (h⁻¹*g) t
  rw [A.send_local C s m,L.lift_mul,L.lift_inv] at v
  exact (L.lift h).symm_apply_eq.mp v
variable (j : AllGrid G)
def tr (n : ℤ) : G := ⟨shift n,(j n).1⟩
def rv (n : ℤ) : G := ⟨flip n,(j n).2⟩
theorem tr_apply (n : ℤ) (x : ℝ) : (tr j n).val x = x + n/2 := rfl
theorem rv_apply (n : ℤ) (x : ℝ) : (rv j n).val x = n/2 - x := rfl
theorem tr_pos (n : ℤ) : pos (tr j n) := by
  intro x y h
  rw [tr_apply,tr_apply]; linarith
theorem rv_neg (n : ℤ) : neg (rv j n) := by
  intro x y h
  rw [rv_apply,rv_apply]; linarith
theorem tr_add (n m : ℤ) : tr j (n+m) = tr j n * tr j m := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,tr_apply,tr_apply,tr_apply]; push_cast; ring
theorem tr_zero : tr j 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [tr_apply,one_val]; simp
theorem rv_rv : rv j 0 * rv j 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,rv_apply,rv_apply,one_val]; ring
theorem rv_tr (n : ℤ) : rv j 0 * tr j n = tr j (-n) * rv j 0 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,mul_val,rv_apply,tr_apply,tr_apply,rv_apply]; push_cast; ring
theorem rv_trivial (n : ℤ) : rv j n = tr j n * rv j 0 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,rv_apply,tr_apply,rv_apply]; push_cast; ring
def shifts (s : SignedGroup G) : Shifts where
  T n := {toEquiv := L.lift (tr j n),map_rel_iff' := (L.mono_lift (tr_pos j n)).le_iff_le}
  unit x := by
    change L.lift (tr j 0) x = x
    rw [tr_zero,L.lift_one]
  prod n m x := by
    change L.lift (tr j (n+m)) x = L.lift (tr j n) (L.lift (tr j m) x)
    rw [tr_add,L.lift_mul]
  π := L.π
  mono := L.mono
  proj n x := L.proj s (tr j n) x
structure Normalized : Prop where
  translations : ∀ n x, L.lift (tr j n) x = x + n/2
  reflections : ∀ n x, L.lift (rv j n) x = n/2 - x
include L in
theorem normalize (s : SignedGroup G) : ∃ M : Realization A C, M.Normalized j := by
  obtain ⟨H,ht,hr⟩ := (L.shifts j s).normalize (L.lift (rv j 0)) (L.anti_lift (rv_neg j 0))
    (fun x => by rw [← L.lift_mul,rv_rv,L.lift_one]) (fun n x => by
      change L.lift (rv j 0) (L.lift (tr j n) x) = L.lift (tr j (-n)) (L.lift (rv j 0) x)
      rw [← L.lift_mul,rv_tr,L.lift_mul])
  have tt (n : ℤ) (x : ℝ) : H (L.lift (tr j n) x) = H x + n/2 := ht n x
  have hit : Hits (H ∘ L.chart.e) := by
    intro a b hab
    obtain ⟨t,l,r⟩ := L.chart.hits _ _ (H.symm.strictMono hab)
    exact ⟨t,H.symm_apply_lt.mp l,H.lt_symm_apply.mp r⟩
  let D : Chart A.Spot := ⟨H ∘ L.chart.e,H.strictMono.comp L.chart.strict,hit⟩
  obtain ⟨M,hM⟩ := realize A C s D
  have he (t : A.Spot) : M.chart.e t = H (L.chart.e t) := by rw [hM]; rfl
  refine ⟨M,⟨?_,?_⟩⟩
  · intro n
    have h : ⇑(M.lift (tr j n)) = (fun x : ℝ => x+n/2) := by
      apply M.chart.ext (M.continuous _) (continuous_id.add continuous_const)
      intro t
      change M.lift (tr j n) (M.chart.e t) = M.chart.e t + n/2
      rw [M.sample,he,he,← L.sample,tt]
    exact congrFun h
  · intro n
    have h : ⇑(M.lift (rv j n)) = (fun x : ℝ => n/2-x) := by
      apply M.chart.ext (M.continuous _) (continuous_const.sub continuous_id)
      intro t
      change M.lift (rv j n) (M.chart.e t) = n/2 - M.chart.e t
      rw [M.sample,he,he,← L.sample,rv_trivial,L.lift_mul,tt,hr]
      ring
    exact congrFun h
theorem normalized_exists (A : Cloud G) (C : Cocycle G) (s : SignedGroup G)
    (j : AllGrid G) : ∃ M : Realization A C, M.Normalized j := by
  obtain ⟨D⟩ := chart_exists A.Spot
  obtain ⟨M,_⟩ := realize A C s D
  exact M.normalize j s
end Realization
end K2180.Inflation
end
end

-- K2180.InflationArrows
section
noncomputable section
namespace K2180.Inflation
open Set Filter Topology Function Sheets
open scoped Classical
variable {G : Subgroup Perm} {A : Cloud G} {C : Cocycle G}
def Admits (G : Subgroup Perm) (f : ℝ → ℝ) : Prop :=
  ∀ p, ∃ g : G, f =ᶠ[𝓝 p] g.val
namespace Realization
variable (L : Realization A C)
def Maps (f h : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, ∃ g : G, f =ᶠ[𝓝 p] g.val ∧ ∀ x : ℝ, L.π x = p → h x = L.lift g x
theorem global (g : G) : L.Maps g.val (L.lift g) :=
  fun _ => ⟨g,.refl _ _,fun _ _ => rfl⟩
theorem gluing {f : ℝ → ℝ} (h : Admits G f) : ∃ k, L.Maps f k := by
  choose g hg using h
  refine ⟨fun x => L.lift (g (L.π x)) x,fun p => ⟨g p,hg p,?_⟩⟩
  intro x hx; dsimp; rw [hx]
variable {L} {f g h k : ℝ → ℝ} (s : SignedGroup G)
theorem Maps.proj (s : SignedGroup G) (m : L.Maps f h) (x : ℝ) :
    L.π (h x) = f (L.π x) := by
  obtain ⟨a,e,v⟩ := m (L.π x)
  rw [v x rfl,L.proj s,e.eq_of_nhds]
theorem Maps.comp (s : SignedGroup G) (m : L.Maps f h) (n : L.Maps g k) :
    L.Maps (f ∘ g) (h ∘ k) := by
  intro p
  obtain ⟨b,u,v⟩ := n p
  obtain ⟨a,w,z⟩ := m (b.val p)
  refine ⟨a*b,?_,?_⟩
  · filter_upwards [u,((Signed.cont (s b)).tendsto p).eventually w] with t et ew
    rw [comp_apply,et,ew,mul_val]
  · intro x hx
    have hπ : L.π (k x) = b.val p := by rw [n.proj s,hx,u.eq_of_nhds]
    rw [comp_apply,z _ hπ,v _ hx,L.lift_mul]
theorem Maps.germ (s : SignedGroup G) (m : L.Maps f h) (n : L.Maps g k) {U : Set ℝ}
    (ho : IsOpen U) (he : EqOn f g U) : EqOn h k (L.π ⁻¹' U) := by
  intro x hx
  obtain ⟨a,u,v⟩ := m (L.π x)
  obtain ⟨b,w,z⟩ := n (L.π x)
  have h' : f =ᶠ[𝓝 (L.π x)] g := Filter.mem_of_superset (ho.mem_nhds (show L.π x ∈ U from hx))
    (fun _ ht => he ht)
  obtain ⟨V,sub,hv,mem⟩ := mem_nhds_iff.mp (u.symm.trans (h'.trans w))
  rw [v _ rfl,z _ rfl]
  exact L.lift_germ s (g := a) (h := b) hv (fun _ ht => sub ht) (show x ∈ L.π ⁻¹' V from mem)
theorem Maps.unique (s : SignedGroup G) (m : L.Maps f h) (n : L.Maps f k) : h = k :=
  funext fun x => m.germ s n isOpen_univ (fun _ _ => rfl) (show x ∈ L.π ⁻¹' univ from trivial)
theorem Maps.inverse (s : SignedGroup G) {u v : ℝ ≃o ℝ} (m : L.Maps u v) :
    L.Maps u.symm v.symm := by
  intro p
  obtain ⟨a,e,z⟩ := m (u.symm p)
  refine ⟨a⁻¹,?_,?_⟩
  · filter_upwards [(u.symm.continuous.tendsto p).eventually e] with t et
    apply a.val.injective
    rw [inv_val,Equiv.apply_symm_apply,← et,OrderIso.apply_symm_apply]
  · intro x hx
    have hv : L.π (v.symm x) = u.symm p := by
      apply u.injective
      rw [← m.proj s,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply,hx]
    have eq := z _ hv
    rw [OrderIso.apply_symm_apply] at eq
    rw [L.lift_inv,Equiv.eq_symm_apply]
    exact eq.symm
theorem Maps.cont (s : SignedGroup G) (m : L.Maps f h) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a,e,_⟩ := m (L.π x)
  obtain ⟨V,sub,hv,mem⟩ := mem_nhds_iff.mp e
  have he := m.germ s (L.global a) hv (fun _ ht => sub ht)
  have h' : h =ᶠ[𝓝 x] L.lift a := Filter.mem_of_superset ((hv.preimage L.cont).mem_nhds
    (show x ∈ L.π ⁻¹' V from mem)) (fun _ hx => he hx)
  exact (L.continuous a).continuousAt.congr h'.symm
theorem germ_increase {a : G} {p : ℝ} (s : SignedGroup G) (u : f =ᶠ[𝓝 p] a.val)
    (hf : StrictMono f) : pos a := by
  rcases s a with v|v
  · exact v
  have h : ∀ᶠ z in 𝓝[>] p, p < z := self_mem_nhdsWithin
  obtain ⟨z,hz,ez⟩ := (h.and (u.filter_mono nhdsWithin_le_nhds)).exists
  have hl := hf hz
  rw [u.eq_of_nhds,ez] at hl
  exact False.elim (hl.asymm (v hz))
theorem germ_decrease {a : G} {p : ℝ} (s : SignedGroup G) (u : f =ᶠ[𝓝 p] a.val)
    (hf : StrictAnti f) : neg a := by
  rcases s a with v|v
  · have h : ∀ᶠ z in 𝓝[>] p, p < z := self_mem_nhdsWithin
    obtain ⟨z,hz,ez⟩ := (h.and (u.filter_mono nhdsWithin_le_nhds)).exists
    have hl := hf hz
    rw [u.eq_of_nhds,ez] at hl
    exact False.elim (hl.asymm (v hz))
  exact v
theorem Maps.sign (s : SignedGroup G) (m : L.Maps f h) (a : Signed f) : Signed h := by
  rcases a with v|v
  · left; intro x y l
    rcases (L.mono l.le).eq_or_lt with e|k
    · obtain ⟨r,u,b⟩ := m (L.π y)
      rw [b _ e,b _ rfl]
      exact L.mono_lift (germ_increase s u v) l
    · have h' := v k
      rw [← m.proj s,← m.proj s] at h'
      exact lt_of_not_ge fun t => h'.not_ge (L.mono t)
  · right; intro x y l
    rcases (L.mono l.le).eq_or_lt with e|k
    · obtain ⟨r,u,b⟩ := m (L.π y)
      rw [b _ e,b _ rfl]
      exact L.anti_lift (germ_decrease s u v) l
    · have h' := v k
      rw [← m.proj s,← m.proj s] at h'
      exact lt_of_not_ge fun t => h'.not_ge (L.mono t)
variable (L) {j : AllGrid G}
def cover (s : SignedGroup G) (N : L.Normalized j) : Cover where
  π := L.π
  mono := L.mono
  onto := L.onto
  maps := L.Maps
  proj := fun m => Maps.proj s m
  comp := fun m n => Maps.comp s m n
  unique := fun m n => Maps.unique s m n
  unit := by
    intro p
    exact ⟨1,Eventually.of_forall (fun _ => rfl),fun x _ => (L.lift_one x).symm⟩
  germ := fun m n _ h e => Maps.germ s m n h e
  shifts n := fun _ => ⟨tr j n,Eventually.of_forall (fun _ => rfl),
    fun x _ => (N.translations n x).symm⟩
  flips n := fun _ => ⟨rv j n,Eventually.of_forall (fun _ => rfl),
    fun x _ => (N.reflections n x).symm⟩
  inverse := fun m => Maps.inverse s m
theorem chart_lift (s : SignedGroup G) {c : Recursion.Chart} (h : Admits G c) :
    ∃ d : Recursion.Chart, L.Maps c d := by
  obtain ⟨k,m⟩ := L.gluing h
  exact ⟨⟨k,m.sign s c.sign,m.cont s⟩,m⟩
def line (u : ℝ ≃o ℝ) (h : u.toEquiv ∈ G) : ℝ ≃o ℝ where
  toEquiv := L.lift ⟨u.toEquiv,h⟩
  map_rel_iff' := (L.mono_lift (g := ⟨u.toEquiv,h⟩) u.strictMono).le_iff_le
theorem line_lift (u : ℝ ≃o ℝ) (h : u.toEquiv ∈ G) : L.Maps u (L.line u h) :=
  L.global ⟨u.toEquiv,h⟩
end Realization
end K2180.Inflation
end
end

-- K2180.InflationRegister
section
noncomputable section
namespace K2180.Inflation
open Set Filter Topology Function Sheets
open scoped Classical
theorem Signed.inv {a : Perm} (h : Signed a) : Signed (a⁻¹ : Perm) := by
  rcases h with m | m
  · left; intro x y k
    apply m.lt_iff_lt.mp
    change a (a.symm x) < a (a.symm y)
    simpa using k
  · right; intro x y k
    apply m.lt_iff_gt.mp
    change a (a.symm x) < a (a.symm y)
    simpa using k
theorem Signed.mul {a b : Perm} (h : Signed a) (k : Signed b) : Signed (a*b : Perm) := by
  rcases h with f|f <;> rcases k with g|g
  · exact .inl (f.comp g)
  · exact .inr (f.comp_strictAnti g)
  · exact .inr (f.comp_strictMono g)
  · exact .inl (f.comp g)
theorem signed_closure {S : Set Perm} (hS : ∀ a ∈ S, Signed a) :
    SignedGroup (Subgroup.closure S) := by
  intro g
  exact Subgroup.closure_induction (p := fun a : Perm => fun _ => Signed a)
    hS (.inl strictMono_id) (fun _ _ _ _ ha hb => Signed.mul ha hb)
    (fun _ _ ha => Signed.inv ha) g.property
theorem countable_closure {S : Set Perm} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  let T := S ∪ Inv.inv '' S
  have hT : T.Countable := hS.union (hS.image _)
  letI : Countable T := hT.to_subtype
  have inv (t : T) : t.val⁻¹ ∈ T := by
    rcases t with ⟨t,ht | ⟨u,hu,rfl⟩⟩
    · exact Or.inr ⟨t,ht,rfl⟩
    · exact Or.inl (show (u⁻¹)⁻¹ ∈ S from by rwa [inv_inv])
  let w := fun (l : List T) => (l.map Subtype.val).prod
  have app (l r : List T) : w (l++r) = w l * w r := by simp [w]
  have rev (l : List T) : ∃ r, w r = (w l)⁻¹ := by
    induction l with
    | nil => exact ⟨[],by simp [w]⟩
    | cons a l ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨r++[⟨_,inv a⟩],?_⟩
      rw [app,hr]
      simp [w]
  have h : (Subgroup.closure S : Set Perm) ⊆ range w := by
    intro a ha
    refine Subgroup.closure_induction (p := fun a _ => a ∈ range w) ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact ⟨[⟨x,.inl hx⟩],by simp [w]⟩
    · exact ⟨[],rfl⟩
    · rintro _ _ _ _ ⟨l,rfl⟩ ⟨r,rfl⟩
      exact ⟨l++r,app l r⟩
    · rintro _ _ ⟨l,rfl⟩
      exact rev l
  exact ((countable_range w).mono h).to_subtype
theorem increasing_extension (f : ℝ → ℝ) (hf : StrictMono f) (hc : Continuous f) (n : ℕ) :
    ∃ g : Perm, StrictMono g ∧ EqOn f g (Ioo (-(n:ℝ)) n) := by
  let u := fun x : ℝ => f x + min (x+n) 0 + max (x-n) 0
  have hm : StrictMono u := by
    intro x y h
    have e := min_le_min (show x+n ≤ y+n by linarith) (le_refl (0:ℝ))
    have q := max_le_max (show x-n ≤ y-n by linarith) (le_refl (0:ℝ))
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (hf h) e) q
  have hu : Continuous u := by unfold u; fun_prop
  have onto : Surjective u := by
    intro y
    let x := min (y-f 0-n) 0
    let z := max (y-f 0+n) 0
    have h : y ∈ Icc (u x) (u z) := by
      have hn : (0:ℝ) ≤ n := by positivity
      have hx : x ≤ 0 := min_le_right _ _
      have hz : 0 ≤ z := le_max_right _ _
      have ex : x ≤ y - f 0 - n := min_le_left _ _
      have ez : y - f 0 + n ≤ z := le_max_left _ _
      unfold u
      rw [max_eq_right (show x-n ≤ 0 by linarith),min_eq_right (show 0 ≤ z+n by linarith)]
      constructor
      · linarith [hf.monotone hx,min_le_left (x+(n:ℝ)) 0]
      · linarith [hf.monotone hz,le_max_left (z-(n:ℝ)) 0]
    exact intermediate_value_univ _ _ hu h
  let e := StrictMono.orderIsoOfSurjective u hm onto
  refine ⟨e.toEquiv,hm,?_⟩
  intro x hx
  change f x = u x
  simp [u,min_eq_right (show 0 ≤ x+n by linarith [hx.1]),
    max_eq_right (show x-n ≤ 0 by linarith [hx.2])]
theorem chart_extension (c : Recursion.Chart) (n : ℕ) :
    ∃ g : Perm, Signed g ∧ EqOn c g (Ioo (-(n:ℝ)) n) := by
  rcases c.sign with hm | ha
  · obtain ⟨g,hg,k⟩ := increasing_extension c hm c.cont n
    exact ⟨g,.inl hg,k⟩
  · obtain ⟨g,hg,k⟩ := increasing_extension (fun x => -c x)
      (fun _ _ h => neg_lt_neg (ha h)) c.cont.neg n
    refine ⟨g.trans (Equiv.neg ℝ),.inr (fun _ _ h => neg_lt_neg (hg h)),?_⟩
    intro t ht
    change c t = -g t
    rw [← k ht,neg_neg]
structure Registry (R : Register) (G : Subgroup Perm) : Prop where
  signed : SignedGroup G
  grid : AllGrid G
  admits : ∀ c ∈ R.charts, Admits G c
  contains : ∀ f ∈ R.lines, f.toEquiv ∈ G
theorem registry (R : Register) :
    ∃ G : Subgroup Perm, Countable G ∧ Registry R G := by
  letI : Countable R.charts := R.small.to_subtype
  letI : Countable R.lines := R.few.to_subtype
  choose d hd he using fun i : R.charts × ℕ => chart_extension i.1.val i.2
  let f := fun i : R.lines => i.val.toEquiv
  let S := (range shift ∪ range flip) ∪ (range d ∪ range f)
  have hS : S.Countable := ((countable_range _).union (countable_range _)).union
    ((countable_range _).union (countable_range _))
  refine ⟨Subgroup.closure S,countable_closure hS,⟨signed_closure ?_,?_,?_,?_⟩⟩
  · rintro _ ((⟨n,rfl⟩|⟨n,rfl⟩)|(⟨i,rfl⟩|⟨i,rfl⟩))
    · exact .inl (by intro x y h; rw [shift_val,shift_val]; linarith)
    · exact .inr (by intro x y h; rw [flip_val,flip_val]; linarith)
    · exact hd i
    · exact .inl i.val.strictMono
  · intro n
    exact ⟨Subgroup.subset_closure (.inl (.inl ⟨n,rfl⟩)),
      Subgroup.subset_closure (.inl (.inr ⟨n,rfl⟩))⟩
  · intro c hc p
    obtain ⟨n,hn⟩ := exists_nat_gt |p|
    obtain ⟨l,r⟩ := abs_lt.mp hn
    let i : R.charts × ℕ := (⟨c,hc⟩,n)
    refine ⟨⟨d i,Subgroup.subset_closure (.inr (.inl ⟨i,rfl⟩))⟩,?_⟩
    filter_upwards [Ioo_mem_nhds l r] with x hx
    exact he i hx
  · intro u hu
    exact Subgroup.subset_closure (.inr (.inr ⟨⟨u,hu⟩,rfl⟩))
theorem interval_strict {a b : ℝ} (h : a < b) :
    StrictMono (Recursion.Chart.interval a b h).fn := by
  intro x y hxy
  have h₁ : (orderIsoIooNegOneOne ℝ x : ℝ) < (orderIsoIooNegOneOne ℝ y : ℝ) :=
    (orderIsoIooNegOneOne ℝ).strictMono hxy
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) (a+b)) (by norm_num : (0:ℝ) < 2)
variable {G : Subgroup Perm} {R : Register} {A : Cloud G} {C : Cocycle G}
theorem Registry.lifted (B : Registry R G) (L : Realization A C)
    (N : L.Normalized B.grid) : R.Lifted (L.cover B.signed N) :=
  ⟨fun c h => L.chart_lift B.signed (B.admits c h),
   fun f h => ⟨_,L.line_lift f (B.contains f h)⟩⟩
theorem Realization.root (L : Realization A C) (x : ℝ) (hx : x ∈ A.E) :
    ∃ c : Recursion.Chart, StrictMono c.fn ∧ ∀ t, L.π (c t) = x := by
  let i : A.E := ⟨x,hx⟩
  let a := L.chart.e (A.pt i false 0)
  let b := L.chart.e (A.pt i true 0)
  have h : a < b := L.chart.strict (A.lower i 0 0)
  have ha : L.π a = x := L.down _
  have hb : L.π b = x := L.down _
  refine ⟨Recursion.Chart.interval a b h,interval_strict h,fun t => ?_⟩
  obtain ⟨l,r⟩ := Recursion.Chart.interval_mem a b h t
  exact le_antisymm ((L.mono r.le).trans_eq hb) (ha.symm.trans_le (L.mono l.le))
end K2180.Inflation
end
end

-- K2180.InflationDisplay
section
noncomputable section
namespace K2180.Inflation
open Sheets Set Filter Topology
structure Display (f : ℝ ≃o ℝ) where
  X : Type
  lin : LinearOrder X
  ct : Countable X
  chart : Chart X
  F : X ≃o X
  pattern : Pattern F
  commute : ∀ z, f (chart.e z) = chart.e (F z)
instance {f : ℝ ≃o ℝ} (a : Display f) : LinearOrder a.X := a.lin
instance {f : ℝ ≃o ℝ} (a : Display f) : Countable a.X := a.ct
def Shade (f : ℝ ≃o ℝ) (x : ℝ) (c : Ordering) : Prop :=
  ∀ᶠ y in 𝓝 x, cmp (f y) y = c
structure Admissible (f : ℝ ≃o ℝ) (x : ℝ) : Prop where
  fixed : f x = x
  left : ∀ y < x, ∀ c, ∃ t ∈ Ioo y x, Shade f t c
  right : ∀ y > x, ∀ c, ∃ t ∈ Ioo x y, Shade f t c
namespace Display
variable {f : ℝ ≃o ℝ} (D : Display f)
theorem shade (z : D.X) : Shade f (D.chart.e z) (cmp (D.F z) z) := by
  rcases lt_trichotomy (D.F z) z with l|e|r
  · rw [(cmp_eq_lt_iff _ _).mpr l]
    have h : f (D.chart.e z) < D.chart.e z := by
      rw [D.commute]; exact D.chart.strict l
    have ho : IsOpen {t : ℝ | f t < t} := isOpen_lt f.continuous continuous_id
    exact Filter.mem_of_superset (ho.mem_nhds h) <| fun _ hx => (cmp_eq_lt_iff _ _).mpr hx
  · rw [(cmp_eq_eq_iff _ _).mpr e]
    obtain ⟨a,b,ha,hb,he⟩ := D.pattern.solid z e
    have k : EqOn f id (Ioo (D.chart.e a) (D.chart.e b)) := by
      apply D.chart.local_eq f.continuous continuous_id isOpen_Ioo
      intro t ht
      rw [D.commute,he t ⟨D.chart.strict.lt_iff_lt.mp ht.1,D.chart.strict.lt_iff_lt.mp ht.2⟩]
      rfl
    exact Filter.mem_of_superset (Ioo_mem_nhds (D.chart.strict ha) (D.chart.strict hb)) <|
      fun _ hx => (cmp_eq_eq_iff _ _).mpr (k hx)
  · rw [(cmp_eq_gt_iff _ _).mpr r]
    have h : D.chart.e z < f (D.chart.e z) := by
      rw [D.commute]; exact D.chart.strict r
    have ho : IsOpen {t : ℝ | t < f t} := isOpen_lt continuous_id f.continuous
    exact Filter.mem_of_superset (ho.mem_nhds h) <| fun _ hx => (cmp_eq_gt_iff _ _).mpr hx
theorem sample {a b t : ℝ} {c : Ordering} (ht : t ∈ Ioo a b) (h : Shade f t c) :
    ∃ x : D.X, D.chart.e x ∈ Ioo a b ∧ cmp (D.F x) x = c := by
  obtain ⟨U,hs,ho,hu⟩ := mem_nhds_iff.mp h
  obtain ⟨_,⟨hv,hx⟩,x,rfl⟩ := mem_closure_iff.1 (D.chart.hits.dense t) _
    (ho.inter isOpen_Ioo) ⟨hu,ht⟩
  have he : cmp (f (D.chart.e x)) (D.chart.e x) = c := hs hv
  rw [D.commute,cmp_mono D.chart.strict] at he
  exact ⟨x,hx,he⟩
end Display
theorem cut_of_sides {f : ℝ ≃o ℝ} {x : ℝ}
    (l : ∀ y < x, ∀ c, ∃ t ∈ Ioo y x, Shade f t c)
    (r : ∀ y > x, ∀ c, ∃ t ∈ Ioo x y, Shade f t c) : Admissible f x := by
  refine ⟨?_,l,r⟩
  rcases lt_trichotomy (f x) x with a|a|a
  · obtain ⟨t,⟨u,v⟩,k⟩ := l (f x) a .eq
    have he := Filter.Eventually.self_of_nhds (show ∀ᶠ y in 𝓝 t, cmp (f y) y = .eq from k)
    have h : f t = t := (cmp_eq_eq_iff _ _).mp he
    have e := f.strictMono v
    rw [h] at e
    exact False.elim (u.asymm e)
  · exact a
  · obtain ⟨t,⟨u,v⟩,k⟩ := r (f x) a .eq
    have he := Filter.Eventually.self_of_nhds (show ∀ᶠ y in 𝓝 t, cmp (f y) y = .eq from k)
    have h : f t = t := (cmp_eq_eq_iff _ _).mp he
    have e := f.strictMono u
    rw [h] at e
    exact False.elim (v.asymm e)
namespace Realization
variable {G : Subgroup Perm} {A : Cloud G} {C : Cocycle G}
variable (L : Realization A C) (s : SignedGroup G) (hC : C.Full)
variable (f : ℝ ≃o ℝ) (m : f.toEquiv ∈ G)
def display : Display (L.line f m) where
  X := A.Spot
  lin := inferInstance
  ct := inferInstance
  chart := L.chart
  F := A.inc C s (g := ⟨f.toEquiv,m⟩) f.strictMono
  pattern := A.pattern C s (g := ⟨f.toEquiv,m⟩) f.strictMono hC
  commute t := L.sample _ t
def coord (x : A.E) (b : Bool) (t : ℚ) := L.chart.e (A.pt x b t)
def seam (x : A.E) := sSup (range (L.coord x false))
theorem coord_strict (x : A.E) (b : Bool) : StrictMono (L.coord x b) :=
  L.chart.strict.comp (A.strict x b)
theorem at_seam (x : A.E) (t u : ℚ) :
    L.coord x false t < L.seam x ∧ L.seam x < L.coord x true u := by
  have bound (v : ℚ) : L.coord x true v ∈ upperBounds (range (L.coord x false)) := by
    rintro _ ⟨q,rfl⟩
    exact (L.chart.strict (A.lower x q v)).le
  obtain ⟨t',ht⟩ := exists_gt t
  obtain ⟨u',hu⟩ := exists_lt u
  exact ⟨(L.coord_strict x _ ht).trans_le (le_csSup ⟨_,bound u⟩ ⟨t',rfl⟩),
    (csSup_le (range_nonempty _) (bound u')).trans_lt (L.coord_strict x _ hu)⟩
theorem seam_val (x : A.E) : L.π (L.seam x) = x.val := by
  obtain ⟨a,b⟩ := L.at_seam x 0 0
  have l : L.π (L.coord x false 0) = x.val := L.down _
  have r : L.π (L.coord x true 0) = x.val := L.down _
  exact le_antisymm ((L.mono b.le).trans_eq r) (l.symm.trans_le (L.mono a.le))
theorem coord_left (x : A.E) {a : ℝ} (ha : a < L.seam x) :
    ∃ q, a < L.coord x false q := by
  by_contra! bad
  exact ha.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨q,rfl⟩; exact bad q))
theorem coord_right (x : A.E) {b : ℝ} (hb : L.seam x < b) :
    ∃ q, L.coord x true q < b := by
  obtain ⟨z,hz,kz⟩ := L.chart.hits _ _ hb
  obtain ⟨y,a,t,rfl⟩ := A.decom z
  have le : x.val ≤ y.val := by
    have k := L.mono hz.le
    rw [L.seam_val,L.down,A.down_pt] at k
    exact k
  rcases le.eq_or_lt with h | h
  · have e : x = y := Subtype.ext h
    subst y
    cases a
    · exact False.elim (hz.asymm (L.at_seam x t 0).1)
    · exact ⟨t,kz⟩
  exact ⟨0,(L.chart.strict (A.under h)).trans kz⟩
include s hC in
theorem admissible (x : A.E) (h : Boundary (⟨f.toEquiv,m⟩ : G) x.val) :
    Admissible (L.line f m) (L.seam x) := by
  have hv := A.half_sides C s (g := ⟨f.toEquiv,m⟩) f.strictMono hC h
  apply cut_of_sides
  · intro y hy c
    obtain ⟨t,ht⟩ := L.coord_left x hy
    obtain ⟨r,lr,hr⟩ := (hv false t c).2
    refine ⟨L.coord x false r,⟨ht.trans (L.coord_strict x _ lr),(L.at_seam x r 0).1⟩,?_⟩
    rw [← hr]
    exact (L.display s hC f m).shade (A.pt x false r)
  · intro y hy c
    obtain ⟨t,ht⟩ := L.coord_right x hy
    obtain ⟨r,lr,hr⟩ := (hv true t c).1
    refine ⟨L.coord x true r,⟨(L.at_seam x 0 r).2,(L.coord_strict x _ lr).trans ht⟩,?_⟩
    rw [← hr]
    exact (L.display s hC f m).shade (A.pt x true r)
end Realization
theorem guard_boundary {G : Subgroup Perm} (s : SignedGroup G) (A : Cloud G)
    {g : G} {a b : ℝ} (l : ∃ y ∈ Ioo a b, g.val y < y)
    (r : ∃ y ∈ Ioo a b, y < g.val y) :
    ∃ x : A.E, x.val ∈ Ioo a b ∧ Boundary g x.val := by
  obtain ⟨u,⟨lu,ru⟩,hu⟩ := l
  obtain ⟨v,⟨lv,rv⟩,hv⟩ := r
  have hu' : u ∈ Icc (min u v) (max u v) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hv' : v ∈ Icc (min u v) (max u v) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hc : Continuous (fun t => g.val t - t) := (Signed.cont (s g)).sub continuous_id
  obtain ⟨z,hz,ez⟩ := isPreconnected_Icc.intermediate_value hu' hv' hc.continuousOn
    (show (0:ℝ) ∈ Icc (g.val u-u) (g.val v-v) from ⟨by linarith,by linarith⟩)
  obtain ⟨x,⟨hx,hy⟩,bx⟩ := boundary_between s (g := g) ⟨z,hz,sub_eq_zero.mp ez⟩
    ⟨u,hu',hu.ne⟩
  obtain ⟨y,hy,ly,ry,by'⟩ := A.samples g ((lt_min lu lv).trans_le hx)
    (hy.trans_lt (max_lt ru rv)) bx
  exact ⟨⟨y,hy⟩,⟨ly,ry⟩,by'⟩
def Guards (L : Cover) (f g : ℝ ≃o ℝ) : Prop :=
  ∀ a b : ℝ, (∃ y ∈ Ioo a b, f y < y) → (∃ y ∈ Ioo a b, y < f y) →
    ∃ x, L.π x ∈ Ioo a b ∧ Admissible g x
end K2180.Inflation
end
end

-- K2180.InflationClosed
section
noncomputable section
namespace K2180.Inflation
open Set Function
structure Mesh (a b : ℝ) (X : Type) [LinearOrder X] where
  ordered : a < b
  e : X → Icc a b
  mono : StrictMono e
  hits : ∀ x y : Icc a b, x < y → ∃ t, x < e t ∧ e t < y
namespace Mesh
variable {X Y : Type} [LinearOrder X] [LinearOrder Y] {a b c d : ℝ}
variable (P : Mesh a b X) (Q : Mesh c d X)
theorem test {T : Type} [LinearOrder T] {f g : Icc a b → T} (hf : StrictMono f)
    (hg : StrictMono g) (ho : Surjective f) (h : ∀ t, f (P.e t) = g (P.e t)) : f = g := by
  funext x
  obtain ⟨y,hy⟩ := ho (g x)
  rcases lt_trichotomy x y with l|e|r
  · obtain ⟨t,u,v⟩ := P.hits x y l
    have hv := hf v
    rw [h,hy] at hv
    exact False.elim ((hg u).asymm hv)
  · exact (congrArg f e).trans hy
  · obtain ⟨t,u,v⟩ := P.hits y x r
    have hu := hf u
    rw [hy,h] at hu
    exact False.elim (hu.asymm (hg v))
def lower (x : Icc a b) : Set ℝ := insert c ((fun t => (Q.e t).val) '' {t | P.e t ≤ x})
theorem nonempty (x : Icc a b) : (P.lower Q x).Nonempty := ⟨c,Or.inl rfl⟩
theorem upper (x : Icc a b) : d ∈ upperBounds (P.lower Q x) := by
  rintro t (rfl|⟨u,_,rfl⟩)
  · exact Q.ordered.le
  · exact (Q.e u).property.2
def fill (x : Icc a b) : Icc c d :=
  ⟨sSup (P.lower Q x), le_csSup ⟨d,P.upper Q x⟩ (Or.inl rfl),
    csSup_le (P.nonempty Q x) (P.upper Q x)⟩
theorem fill_mono : Monotone (P.fill Q) := by
  intro x y h
  apply csSup_le (P.nonempty Q x)
  rintro t ht
  apply le_csSup (show BddAbove (P.lower Q y) from ⟨_,P.upper Q y⟩)
  rcases ht with rfl|⟨u,hu,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u,le_trans hu h,rfl⟩
theorem fill_at (t : X) : P.fill Q (P.e t) = Q.e t := by
  apply Subtype.ext
  apply le_antisymm
  · apply csSup_le (P.nonempty Q _)
    rintro _ (rfl|⟨u,hu,rfl⟩)
    · exact (Q.e t).property.1
    · exact Q.mono.monotone (P.mono.le_iff_le.mp hu)
  · exact le_csSup ⟨d,P.upper Q _⟩ (Or.inr ⟨t,le_refl (P.e t),rfl⟩)
theorem fill_strict : StrictMono (P.fill Q) := by
  intro x y h
  obtain ⟨t,l,r⟩ := P.hits x y h
  obtain ⟨u,tu,uy⟩ := P.hits _ _ r
  have k : P.fill Q (P.e t) < P.fill Q (P.e u) := by
    rw [fill_at,fill_at]
    exact Q.mono (P.mono.lt_iff_lt.mp tu)
  exact (P.fill_mono Q l.le).trans_lt (k.trans_le (P.fill_mono Q uy.le))
theorem back (x : Icc a b) : Q.fill P (P.fill Q x) = x := by
  have h : id = Q.fill P ∘ P.fill Q := by
    apply P.test strictMono_id ((Q.fill_strict P).comp (P.fill_strict Q)) surjective_id
    intro t
    rw [comp_apply,fill_at,fill_at]
    rfl
  exact (congrFun h x).symm
def extend : Icc a b ≃o Icc c d where
  toFun := P.fill Q
  invFun := Q.fill P
  left_inv := P.back Q
  right_inv := Q.back P
  map_rel_iff' := (P.fill_strict Q).le_iff_le
theorem extend_at (t : X) : P.extend Q (P.e t) = Q.e t := P.fill_at Q t
def reindex (e : Y ≃o X) : Mesh a b Y where
  ordered := P.ordered
  e := P.e ∘ e
  mono := P.mono.comp e.strictMono
  hits x y h := by
    obtain ⟨t,ht⟩ := P.hits x y h
    exact ⟨e.symm t,by simpa using ht⟩
end Mesh
end K2180.Inflation
end
end

-- K2180.Colored
section
namespace K2180.Inflation.Colored
open Order
noncomputable section
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
structure Rich (c : X → Ordering) : Prop where
  lower : ∀ x k, ∃ a, a < x ∧ c a = k
  upper : ∀ x k, ∃ a, x < a ∧ c a = k
  between : ∀ x y, x < y → ∀ k, ∃ a, x < a ∧ a < y ∧ c a = k
variable {c : X → Ordering} {d : Y → Ordering}
lemma squeeze [Nonempty X] (h : Rich c) (l r : Finset X)
    (e : ∀ x ∈ l, ∀ y ∈ r, x < y) (k : Ordering) :
    ∃ z, c z = k ∧ (∀ x ∈ l, x < z) ∧ ∀ y ∈ r, z < y := by
  by_cases hl : l.Nonempty
  · by_cases hr : r.Nonempty
    · obtain ⟨a,u,v,w⟩ := h.between _ _ (e _ (l.max'_mem hl) _ (r.min'_mem hr)) k
      exact ⟨a,w,fun x hx => (l.le_max' x hx).trans_lt u,
        fun y hy => v.trans_le (r.min'_le y hy)⟩
    obtain ⟨a,u,w⟩ := h.upper (l.max' hl) k
    exact ⟨a,w,fun x hx => (l.le_max' x hx).trans_lt u,fun y hy => (hr ⟨y,hy⟩).elim⟩
  by_cases hr : r.Nonempty
  · obtain ⟨a,v,w⟩ := h.lower (r.min' hr) k
    exact ⟨a,w,fun x hx => (hl ⟨x,hx⟩).elim,fun y hy => v.trans_le (r.min'_le y hy)⟩
  obtain ⟨a,_,w⟩ := h.lower (Classical.arbitrary X) k
  exact ⟨a,w,fun x hx => (hl ⟨x,hx⟩).elim,fun y hy => (hr ⟨y,hy⟩).elim⟩
abbrev Part (c : X → Ordering) (d : Y → Ordering) :=
  {f : PartialIso X Y // ∀ p ∈ f.val, c p.1 = d p.2}
def blank (c : X → Ordering) (d : Y → Ordering) : Part c d :=
  ⟨⟨∅,fun p hp => (Finset.notMem_empty p hp).elim⟩, fun p hp => (Finset.notMem_empty p hp).elim⟩
lemma across [Nonempty Y] (h : Rich d) (f : Part c d) (x : X) :
    ∃ y, c x = d y ∧ ∀ p ∈ f.val.val, cmp p.1 x = cmp p.2 y := by
  by_cases hb : ∃ b, (x,b) ∈ f.val.val
  · obtain ⟨b,t⟩ := hb
    exact ⟨b,f.property _ t,fun p hp => f.val.property _ hp _ t⟩
  let l := {p ∈ f.val.val | p.fst < x}.image Prod.snd
  let r := {p ∈ f.val.val | x < p.fst}.image Prod.snd
  have e : ∀ a ∈ l, ∀ b ∈ r, a < b := by
    intro a ha b hbb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hbb
    obtain ⟨p₁,p₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨q₁,q₂⟩ := Finset.mem_filter.mp hq
    exact (lt_iff_lt_of_cmp_eq_cmp (f.val.property _ p₁ _ q₁)).mp (p₂.trans q₂)
  obtain ⟨y,ey,ly,yr⟩ := squeeze h l r e (c x)
  refine ⟨y,ey.symm,?_⟩
  rintro ⟨a,b⟩ hp
  have ne : a ≠ x := fun he => hb ⟨b,he ▸ hp⟩
  rcases lt_or_gt_of_ne ne with ha|ha
  · have hk : b < y := ly b (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨hp,ha⟩,rfl⟩)
    rw [← cmp_eq_lt_iff] at ha hk
    exact ha.trans hk.symm
  · have hk : y < b := yr b (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨hp,ha⟩,rfl⟩)
    rw [← cmp_eq_gt_iff] at ha hk
    exact ha.trans hk.symm
def forth [Nonempty Y] (c : X → Ordering) (h : Rich d) (x : X) : Cofinal (Part c d) where
  carrier := {f | ∃ y, (x,y) ∈ f.val.val}
  isCofinal f := by
    obtain ⟨y,e,eq⟩ := across h f x
    refine ⟨⟨⟨insert (x,y) f.val.val,?_⟩,?_⟩,⟨y,Finset.mem_insert_self _ _⟩,Finset.subset_insert _ _⟩
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl|a <;> rcases Finset.mem_insert.mp hq with rfl|b
      · simp
      · rw [cmp_eq_cmp_symm]; exact eq _ b
      · exact eq _ a
      · exact f.val.property _ a _ b
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|a
      · exact e
      exact f.property _ a
def swap (f : Part c d) : Part d c := by
  refine ⟨f.val.comm,?_⟩
  intro p hp
  change p ∈ f.val.val.image (Equiv.prodComm _ _) at hp
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hp
  exact (f.property _ h).symm
lemma swap_mem (f : Part c d) (x : X) (y : Y) :
    (y,x) ∈ (swap f).val.val ↔ (x,y) ∈ f.val.val := by
  change (y,x) ∈ f.val.val.image (Equiv.prodComm _ _) ↔ _
  rw [← Finset.mem_coe, Finset.coe_image, Equiv.image_eq_preimage_symm]
  rfl
def back [Nonempty X] (h : Rich c) (d : Y → Ordering) (y : Y) : Cofinal (Part c d) where
  carrier := {f | ∃ x, (x,y) ∈ f.val.val}
  isCofinal f := by
    obtain ⟨g,⟨x,hx⟩,he⟩ := (forth d h y).isCofinal (swap f)
    refine ⟨swap g,⟨x,(swap_mem g _ _).mpr hx⟩,?_⟩
    change f.val.val ⊆ (swap g).val.val
    change (swap f).val.val ⊆ g.val.val at he
    rintro ⟨a,b⟩ hmem
    exact (swap_mem g _ _).mpr (he ((swap_mem f _ _).mpr hmem))
theorem iso [Countable X] [Countable Y] [Nonempty X] [Nonempty Y] (h : Rich c) (k : Rich d) :
    ∃ e : X ≃o Y, ∀ x, c x = d (e x) := by
  cases nonempty_encodable X
  cases nonempty_encodable Y
  let R : X ⊕ Y → Cofinal (Part c d) := Sum.elim (forth c k) (back h d)
  let I := idealOfCofinals (blank c d) R
  have H (x : X) : ∃ y, ∃ f ∈ I, (x,y) ∈ f.val.val := by
    obtain ⟨f,⟨y,hf⟩,hi⟩ := cofinal_meets_idealOfCofinals (blank c d) R (Sum.inl x)
    exact ⟨y,f,hi,hf⟩
  have K (y : Y) : ∃ x, ∃ f ∈ I, (x,y) ∈ f.val.val := by
    obtain ⟨f,⟨x,hf⟩,hi⟩ := cofinal_meets_idealOfCofinals (blank c d) R (Sum.inr y)
    exact ⟨x,f,hi,hf⟩
  choose a ha using H
  choose b hb using K
  refine ⟨OrderIso.ofCmpEqCmp a b ?_,?_⟩
  · intro x y
    obtain ⟨f,hf,px⟩ := ha x
    obtain ⟨g,hg,py⟩ := hb y
    obtain ⟨m,_,u,v⟩ := I.directed _ hf _ hg
    change f.val.val ⊆ m.val.val at u
    change g.val.val ⊆ m.val.val at v
    exact m.val.property _ (u px) _ (v py)
  · intro x
    obtain ⟨f,_,px⟩ := ha x
    exact f.property _ px
end
end K2180.Inflation.Colored
end

-- K2180.Orbitals
section
namespace K2180.Inflation.Blocks
open Set
noncomputable section
variable {X : Type} [LinearOrder X] (f : X ≃o X)
def paint (x : X) := cmp (f x) x
def Span (x y : X) := (∃ m : ℤ, (f^m) x ≤ y) ∧ (∃ n : ℤ, y ≤ (f^n) x)
def Still (x y : X) := ∀ z ∈ uIcc x y, f z = z
def Same (x y : X) := Span f x y ∨ Still f x y
theorem step (m n : ℤ) (x : X) : (f^(m+n)) x = (f^m) ((f^n) x) := by
  rw [zpow_add]; rfl
theorem reverse (m : ℤ) (x : X) : (f^(-m)) ((f^m) x) = x := by
  rw [← step,neg_add_cancel,zpow_zero]; rfl
theorem commute (m : ℤ) (x : X) : f ((f^m) x) = (f^m) (f x) := by
  have e := step f 1 m x
  rw [add_comm,step,zpow_one] at e
  exact e.symm
theorem stay {x : X} (h : f x = x) (n : ℤ) : (f^n) x = x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i ih => rw [step,zpow_one,h,ih]
  | pred i ih =>
    rw [sub_eq_add_neg,step,zpow_neg_one]
    have he : f⁻¹ x = x := f.injective ((f.apply_symm_apply x).trans h.symm)
    rwa [he]
variable {f} {x y z : X}
theorem Span.refl (f : X ≃o X) (x : X) : Span f x x :=
  ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
theorem Span.symm (h : Span f x y) : Span f y x := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  exact ⟨⟨-n,((f^(-n)).monotone b).trans_eq (reverse f _ _)⟩,
    ⟨-m,(reverse f m x).symm.trans_le ((f^(-m)).monotone a)⟩⟩
theorem Span.trans (h : Span f x y) (k : Span f y z) : Span f x z := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  obtain ⟨⟨i,c⟩,⟨j,d⟩⟩ := k
  exact ⟨⟨i+m,by rw [step]; exact ((f^i).monotone a).trans c⟩,
    ⟨j+n,by rw [step]; exact d.trans ((f^j).monotone b)⟩⟩
theorem Span.fixed (h : Span f x y) (e : f x = x) : x = y := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  rw [stay f e] at a b
  exact le_antisymm a b
theorem Span.step_up (h : Span f x y) (e : x < f x) : y < f y := by
  by_contra! hn
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  have all (i : ℤ) (hi : m ≤ i) : (f^i) x ≤ y := by
    have t : ∀ j : ℕ, (f^(m+(j:ℤ))) x ≤ y := by
      intro j
      induction j with
      | zero => simpa using a
      | succ n ih =>
        rw [Nat.cast_succ,← add_assoc,add_comm _ 1,step,zpow_one]
        exact (f.monotone ih).trans hn
    simpa only [show m+((i-m).toNat : ℤ) = i by omega] using t (i-m).toNat
  have mono : StrictMono (fun i : ℤ => (f^i) x) := by
    apply strictMono_int_of_lt_succ
    intro i
    rw [step,zpow_one]
    exact (f^i).strictMono e
  exact (mono (show n < max m n + 1 by omega)).not_ge
    ((all (max m n + 1) (by omega)).trans b)
theorem Span.step_down (h : Span f x y) (e : f x < x) : f y < y := by
  rcases lt_trichotomy (f y) y with k|k|k
  · exact k
  · exact (e.ne (by rwa [← h.symm.fixed k])).elim
  · exact (e.asymm (h.symm.step_up k)).elim
theorem Still.left (h : Still f x y) : f x = x := h _ left_mem_uIcc
theorem Still.right (h : Still f x y) : f y = y := h _ right_mem_uIcc
theorem Same.refl (f : X ≃o X) (x : X) : Same f x x := Or.inl (Span.refl _ _)
theorem Same.symm (h : Same f x y) : Same f y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  exact Or.inr (fun z hz => h z (by rwa [uIcc_comm]))
theorem Same.trans (h : Same f x y) (k : Same f y z) : Same f x z := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · rw [← h.symm.fixed k.left]
    exact Or.inr k
  · rw [← k.fixed h.right]
    exact Or.inr h
  · right
    intro t ht
    rcases mem_uIcc.mp ht with ⟨a,b⟩|⟨a,b⟩ <;> rcases le_total t y with u|u
    · exact h _ (mem_uIcc.mpr (.inl ⟨a,u⟩))
    · exact k _ (mem_uIcc.mpr (.inl ⟨u,b⟩))
    · exact k _ (mem_uIcc.mpr (.inr ⟨a,u⟩))
    · exact h _ (mem_uIcc.mpr (.inr ⟨u,b⟩))
theorem Same.color (h : Same f x y) : paint f x = paint f y := by
  unfold paint
  rcases h with h|h
  · rcases lt_trichotomy (f x) x with a|a|a
    · have b := h.step_down a
      rw [← cmp_eq_lt_iff] at a b
      exact a.trans b.symm
    · rw [h.fixed a]
    · have b := h.step_up a
      rw [← cmp_eq_gt_iff] at a b
      exact a.trans b.symm
  rw [h.left,h.right,cmp_self_eq_eq,cmp_self_eq_eq]
theorem Same.convex (h : Same f x z) (a : x ≤ y) (b : y ≤ z) : Same f x y := by
  rcases h with ⟨_,⟨n,d⟩⟩|h
  · exact .inl ⟨⟨0,by simpa using a⟩,⟨n,b.trans d⟩⟩
  right
  intro t ht
  rw [uIcc_of_le a] at ht
  exact h t (by rw [uIcc_of_le (a.trans b)]; exact ⟨ht.1,ht.2.trans b⟩)
theorem Same.power (f : X ≃o X) (x : X) (n : ℤ) : Same f x ((f^n) x) :=
  Or.inl ⟨⟨n,le_rfl⟩,⟨n,le_rfl⟩⟩
def block (f : X ≃o X) (x : X) := {y | Same f x y}
def pick (S : {s : Set X // s.Nonempty}) : X := S.property.choose
def rep (f : X ≃o X) (x : X) : X := pick ⟨block f x,x,Same.refl f x⟩
theorem rep_eq (f : X ≃o X) (x : X) : Same f x (rep f x) :=
  Classical.choose_spec (show (block f x).Nonempty from ⟨x,Same.refl f x⟩)
theorem same_rep (h : Same f x y) : rep f x = rep f y := by
  have e : block f x = block f y := Set.ext fun t => ⟨h.symm.trans,h.trans⟩
  exact congrArg pick (Subtype.ext e : (⟨block f x,x,Same.refl f x⟩ : {s : Set X // s.Nonempty}) = ⟨block f y,y,Same.refl f y⟩)
theorem rep_iff : rep f x = rep f y ↔ Same f x y := by
  refine ⟨fun e => ?_,same_rep⟩
  have k := rep_eq f x
  rw [e] at k
  exact k.trans (rep_eq f y).symm
theorem ordered (a : x < y) (h : ¬ Same f x y) {u v : X}
    (p : Same f x u) (q : Same f y v) : u < v := by
  have b : u < y := lt_of_not_ge fun e => h (p.convex a.le e)
  exact lt_of_not_ge fun e => h (p.trans ((q.symm.convex e b.le).symm.trans q.symm))
abbrev Index (f : X ≃o X) := range (rep f)
def idx (f : X ≃o X) (x : X) : Index f := ⟨rep f x,x,rfl⟩
def tone (f : X ≃o X) (i : Index f) := paint f i.val
theorem idx_val (i : Index f) : idx f i.val = i := by
  obtain ⟨x,hx⟩ := i.property
  apply Subtype.ext
  change rep f i.val = _
  rw [← hx]
  exact same_rep (rep_eq f x).symm
theorem idx_same (f : X ≃o X) (x y : X) : idx f x = idx f y ↔ Same f x y :=
  Subtype.ext_iff.trans rep_iff
theorem tone_idx (f : X ≃o X) (x : X) : tone f (idx f x) = paint f x :=
  (rep_eq f x).color.symm
theorem idx_mono (f : X ≃o X) : Monotone (idx f) := by
  intro a b h
  by_cases he : Same f a b
  · exact ((idx_same _ _ _).mpr he).le
  have hlt := h.lt_of_ne (fun e => he (e ▸ Same.refl f a))
  exact (ordered hlt he (rep_eq f a) (rep_eq f b)).le
theorem between (h : Vivid f) {i j : Index f} (u : i < j) (c : Ordering) :
    ∃ k : Index f, i ≤ k ∧ k ≤ j ∧ tone f k = c := by
  have t : i.val < j.val := u
  have hn : ¬ Same f i.val j.val := by
    rw [← idx_same,idx_val,idx_val]
    exact u.ne
  have hp : ∀ n : ℤ, (f^n) i.val < j.val :=
    fun n => ordered t hn (Same.power _ _ n) (Same.refl _ _)
  have moved : ∃ w ∈ Icc i.val j.val, f w ≠ w := by
    by_contra! e
    apply hn
    right
    unfold Still
    rw [uIcc_of_le t.le]
    exact e
  obtain ⟨z,a,b,e⟩ := h.mixed _ _ hp moved c
  refine ⟨idx f z,?_,?_,(tone_idx _ _).trans e⟩
  · simpa only [idx_val] using idx_mono f a.le
  · simpa only [idx_val] using idx_mono f b.le
theorem fresh (a b : Ordering) : ∃ c : Ordering, a ≠ c ∧ b ≠ c := by
  cases a <;> cases b <;> decide
theorem middle (h : Vivid f) {i j : Index f} (u : i < j) :
    ∃ k : Index f, i < k ∧ k < j := by
  obtain ⟨c,a,b⟩ := fresh (tone f i) (tone f j)
  obtain ⟨k,v,w,t⟩ := between h u c
  exact ⟨k,v.lt_of_ne (fun e => a (e.symm ▸ t)),w.lt_of_ne (fun e => b (e ▸ t))⟩
theorem rich (h : Vivid f) : Colored.Rich (tone f) where
  lower i k := by
    obtain ⟨c,a,_⟩ := fresh (tone f i) k
    obtain ⟨x,hx,e⟩ := (h.sides i.val c).1
    have he : tone f (idx f x) = c := (tone_idx f x).trans e
    have lo : idx f x ≤ i := by simpa only [idx_val] using idx_mono f hx.le
    have lt := lo.lt_of_ne (fun e => a (e ▸ he))
    obtain ⟨y,hy,t⟩ := (h.sides x k).1
    exact ⟨idx f y,(idx_mono f hy.le).trans_lt lt,(tone_idx _ _).trans t⟩
  upper i k := by
    obtain ⟨c,a,_⟩ := fresh (tone f i) k
    obtain ⟨x,hx,e⟩ := (h.sides i.val c).2
    have he : tone f (idx f x) = c := (tone_idx f x).trans e
    have hi : i ≤ idx f x := by simpa only [idx_val] using idx_mono f hx.le
    have lt := hi.lt_of_ne (fun e => a (e.symm ▸ he))
    obtain ⟨y,hy,t⟩ := (h.sides x k).2
    exact ⟨idx f y,lt.trans_le (idx_mono f hy.le),(tone_idx _ _).trans t⟩
  between i j u k := by
    obtain ⟨p,a,b⟩ := middle h u
    obtain ⟨q,v,w⟩ := middle h b
    obtain ⟨z,d,e,t⟩ := between h v k
    exact ⟨z,a.trans_le d,e.trans_lt w,t⟩
end
end K2180.Inflation.Blocks
end

-- K2180.Fundamental
section
namespace K2180.Inflation.Blocks
open Set
noncomputable section
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {f : X ≃o X} {g : Y ≃o Y} {x : X} {y : Y}
lemma ico_iso [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
    {x' : X} {y' : Y} (hx : x < x') (hy : y < y') :
    Nonempty (Ico x x' ≃o Ico y y') := by
  haveI : Nonempty (Ioo x x') := (show (Ioo x x').Nonempty from exists_between hx).to_subtype
  haveI : Nonempty (Ioo y y') := (show (Ioo y y').Nonempty from exists_between hy).to_subtype
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := Ioo x x') (β := Ioo y y')
  let a : Ico x x' → Ico y y' := fun z =>
    if h : x < z.val then
      let t := e ⟨z.val,h,z.property.2⟩
      ⟨t.val,t.property.1.le,t.property.2⟩
    else ⟨y,le_rfl,hy⟩
  have ha : StrictMono a := by
    intro u v h
    have hv := u.property.1.trans_lt (show u.val < v.val from h)
    simp only [a,dif_pos hv]
    by_cases hu : x < u.val
    · rw [dif_pos hu]
      exact e.strictMono (show (⟨u.val,hu,u.property.2⟩ : Ioo x x') <
        ⟨v.val,hv,v.property.2⟩ from h)
    · rw [dif_neg hu]
      exact (e ⟨v.val,hv,v.property.2⟩).property.1
  refine ⟨StrictMono.orderIsoOfSurjective a ha ?_⟩
  rintro ⟨z,hz,kz⟩
  rcases hz.eq_or_lt with rfl|h
  · exact ⟨⟨x,le_rfl,hx⟩,by simp [a]⟩
  obtain ⟨⟨w,hw,kw⟩,he⟩ := e.surjective ⟨z,h,kz⟩
  refine ⟨⟨w,hw.le,kw⟩,Subtype.ext ?_⟩
  simpa only [a,dif_pos hw] using congrArg Subtype.val he
theorem orbit_mono (h : x < f x) : StrictMono (fun i : ℤ => (f^i) x) := by
  apply strictMono_int_of_lt_succ
  intro i
  rw [step,zpow_one]
  exact (f^i).strictMono h
theorem coordinates (h : x < f x) (full : ∀ z, Span f x z) (z : X) :
    ∃ i : ℤ, ∃ u : Ico x (f x), (f^i) u.val = z := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := full z
  have mn : m ≤ n := (orbit_mono h).le_iff_le.mp (a.trans b)
  let F := (Finset.Icc m n).filter (fun i => (f^i) x ≤ z)
  have he : F.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,mn⟩,a⟩⟩
  let i := F.max' he
  obtain ⟨mi,hi⟩ := Finset.mem_filter.mp (F.max'_mem he)
  have lo : (f^i) x ≤ z := hi
  have up : z < (f^(i+1)) x := by
    by_contra! hx
    have k : i + 1 ≤ n := (orbit_mono h).le_iff_le.mp (hx.trans b)
    have t : m ≤ i := (Finset.mem_Icc.mp mi).1
    have r : i+1 ≤ i := F.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,k⟩,hx⟩)
    omega
  rw [step,zpow_one] at up
  exact ⟨i,⟨(f^i).symm z,(f^i).le_symm_apply.mpr lo,(f^i).symm_apply_lt.mpr up⟩,
    (f^i).apply_symm_apply z⟩
lemma cmp_levels (h : x < f x) (i j : ℤ) (hi : i < j) (a b : Ico x (f x)) :
    (f^i) a.val < (f^j) b.val := by
  have l : (f^(i+1)) x ≤ (f^j) x := (orbit_mono h).monotone (by omega)
  rw [step,zpow_one] at l
  exact ((f^i).strictMono a.property.2).trans_le (l.trans ((f^j).monotone b.property.1))
theorem move_up [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
    (hx : x < f x) (hy : y < g y)
    (p : ∀ z, Span f x z) (q : ∀ z, Span g y z) :
    ∃ e : X ≃o Y, ∀ a, e (f a) = g (e a) := by
  obtain ⟨u⟩ := ico_iso hx hy
  choose n t e using coordinates hx p
  let F (a : X) := (g^n a) (u (t a)).val
  have formula (i : ℤ) (b : Ico x (f x)) : F ((f^i) b.val) = (g^i) (u b).val := by
    let a := (f^i) b.val
    have eq : (f^n a) (t a).val = (f^i) b.val := e a
    have hn : n a = i := by
      rcases lt_trichotomy (n a) i with h|h|h
      · exact ((cmp_levels hx _ _ h (t a) b).ne eq).elim
      · exact h
      · exact ((cmp_levels hx _ _ h b (t a)).ne eq.symm).elim
    rw [hn] at eq
    have ht : t a = b := Subtype.ext ((f^i).injective eq)
    change (g^n a) (u (t a)).val = _
    rw [hn,ht]
  have mono : StrictMono F := by
    intro a b hab
    have hh : (f^n a) (t a).val < (f^n b) (t b).val := by rwa [e,e]
    rcases lt_trichotomy (n a) (n b) with h|h|h
    · exact cmp_levels hy _ _ h (u (t a)) (u (t b))
    · rw [h] at hh
      unfold F
      rw [h]
      exact (g^n b).strictMono (u.strictMono (show t a < t b from (f^n b).lt_iff_lt.mp hh))
    · exact ((cmp_levels hx _ _ h (t b) (t a)).asymm hh).elim
  have onto : Function.Surjective F := by
    intro b
    obtain ⟨i,v,hv⟩ := coordinates hy q b
    obtain ⟨z,rfl⟩ := u.surjective v
    exact ⟨_,(formula i z).trans hv⟩
  refine ⟨StrictMono.orderIsoOfSurjective F mono onto,?_⟩
  intro a
  change F (f a) = g (F a)
  obtain ⟨i,b,rfl⟩ := coordinates hx p a
  rw [formula]
  have ep (z : X) : f ((f^i) z) = (f^(1+i)) z := by rw [step,zpow_one]
  rw [ep,formula,step,zpow_one]
end
end K2180.Inflation.Blocks
end

-- K2180.Conjugacy
section
namespace K2180.Inflation
open Set
noncomputable section
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {f : X ≃o X} {g : Y ≃o Y} {x : X} {y : Y}
namespace Blocks
def run (f : X ≃o X) (x : X) : block f x ≃o block f x where
  toFun u := ⟨f u.val,Same.trans u.property (by simpa using Same.power f u.val 1)⟩
  invFun v := ⟨f.symm v.val,Same.trans v.property (by have t := Same.power f v.val (-1); rw [zpow_neg_one] at t; exact t)⟩
  left_inv u := Subtype.ext (f.symm_apply_apply _)
  right_inv v := Subtype.ext (f.apply_symm_apply _)
  map_rel_iff' := f.le_iff_le
def seed (f : X ≃o X) (x : X) : block f x := ⟨x,Same.refl _ _⟩
lemma run_pow (x : X) (z : block f x) (n : ℤ) :
    ((run f x ^ n) z).val = (f^n) z.val := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm,step,step,zpow_one,zpow_one]
    exact congrArg f ih
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,step,step,zpow_neg_one,zpow_neg_one]
    exact congrArg f.symm ih
lemma full_block (h : f x ≠ x) (z : block f x) : Span (run f x) (seed f x) z := by
  rcases (show Same f x z.val from z.property) with ⟨⟨m,a⟩,⟨n,b⟩⟩|k
  · refine ⟨⟨m,?_⟩,⟨n,?_⟩⟩
    · change ((run f x ^ m) (seed f x)).val ≤ z.val
      rw [run_pow]; exact a
    · change z.val ≤ ((run f x ^ n) (seed f x)).val
      rw [run_pow]; exact b
  exact (h k.left).elim
lemma inverse_span {y : X} (h : Span f x y) : Span f⁻¹ x y := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  exact ⟨⟨-m,by simpa only [inv_zpow,zpow_neg,inv_inv] using a⟩,
    ⟨-n,by simpa only [inv_zpow,zpow_neg,inv_inv] using b⟩⟩
instance dense [DenselyOrdered X] : DenselyOrdered (block f x) := by
  constructor
  intro a b h
  obtain ⟨z,u,v⟩ := exists_between (show a.val < b.val from h)
  have t : Same f x a.val := a.property
  exact ⟨⟨z,t.trans ((t.symm.trans b.property).convex u.le v.le)⟩,u,v⟩
lemma fixed_all (h : f x = x) (z : block f x) : run f x z = z := by
  apply Subtype.ext
  change f z.val = z.val
  rcases (show Same f x z.val from z.property) with t|t
  · rwa [← t.fixed h]
  exact t.right
lemma interior [DenselyOrdered X] (hf : Vivid f) (h : f x = x) (z : block f x) :
    ∃ a b : block f x, a < z ∧ z < b := by
  have hz : f z.val = z.val := congrArg Subtype.val (fixed_all h z)
  obtain ⟨a,b,l,r,hz'⟩ := hf.solid z.val hz
  obtain ⟨u,hu,lu⟩ := exists_between l
  obtain ⟨v,hv,rv⟩ := exists_between r
  have h₀ : Same f x z.val := z.property
  have h₁ : Same f z.val u := by
    right
    intro w hw
    rw [uIcc_of_ge lu.le] at hw
    exact hz' _ ⟨hu.trans_le hw.1,hw.2.trans_lt r⟩
  have h₂ : Same f z.val v := by
    right
    intro w hw
    rw [uIcc_of_le hv.le] at hw
    exact hz' _ ⟨l.trans_le hw.1,hw.2.trans_lt rv⟩
  exact ⟨⟨u,h₀.trans h₁⟩,⟨v,h₀.trans h₂⟩,lu,hv⟩
lemma ends [DenselyOrdered X] (hf : Vivid f) (h : f x = x) :
    NoMinOrder (block f x) ∧ NoMaxOrder (block f x) := by
  constructor
  · constructor
    intro z
    obtain ⟨u,_,a,_⟩ := interior hf h z
    exact ⟨u,a⟩
  · constructor
    intro z
    obtain ⟨_,v,_,b⟩ := interior hf h z
    exact ⟨v,b⟩
variable [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
theorem match_block (hf : Vivid f) (hg : Vivid g) (e : paint f x = paint g y) :
    ∃ E : block f x ≃o block g y, ∀ u, E (run f x u) = run g y (E u) := by
  unfold paint at e
  rcases lt_trichotomy (f x) x with h|h|h
  · have k : g y < y := (lt_iff_lt_of_cmp_eq_cmp e).mp h
    have a : seed f x < (run f x)⁻¹ (seed f x) := f.lt_symm_apply.mpr h
    have b : seed g y < (run g y)⁻¹ (seed g y) := g.lt_symm_apply.mpr k
    obtain ⟨E,H⟩ := move_up a b (fun z => inverse_span (full_block h.ne z))
      (fun z => inverse_span (full_block k.ne z))
    refine ⟨E,fun u => ?_⟩
    have eq := H (run f x u)
    change E ((run f x).symm _) = (run g y).symm _ at eq
    rw [OrderIso.symm_apply_apply] at eq
    simpa only [OrderIso.apply_symm_apply] using (congrArg (run g y) eq).symm
  · have k : g y = y := by rw [← cmp_eq_eq_iff,← e,cmp_eq_eq_iff]; exact h
    obtain ⟨l₁,r₁⟩ := ends hf h
    obtain ⟨l₂,r₂⟩ := ends hg k
    haveI : Nonempty (block f x) := ⟨seed _ _⟩
    haveI : Nonempty (block g y) := ⟨seed _ _⟩
    obtain ⟨E⟩ := Order.iso_of_countable_dense (α := block f x) (β := block g y)
    exact ⟨E,fun u => by rw [fixed_all h,fixed_all k]⟩
  · have k : y < g y := by rw [← cmp_eq_gt_iff,← e,cmp_eq_gt_iff]; exact h
    exact move_up (show seed f x < run f x (seed f x) from h)
      (show seed g y < run g y (seed g y) from k) (full_block h.ne') (full_block k.ne')
end Blocks
open Blocks
variable [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
  [NoMinOrder X] [NoMaxOrder X] [NoMinOrder Y] [NoMaxOrder Y] [Nonempty X] [Nonempty Y]
theorem conjugacy (hf : Vivid f) (hg : Vivid g) :
    ∃ e : X ≃o Y, ∀ x, e (f x) = g (e x) := by
  haveI : Nonempty (Index f) := ⟨idx f (Classical.arbitrary _)⟩
  haveI : Nonempty (Index g) := ⟨idx g (Classical.arbitrary _)⟩
  obtain ⟨e,he⟩ := Colored.iso (Blocks.rich hf) (Blocks.rich hg)
  choose E H using fun i : Index f => match_block hf hg (x := i.val) (y := (e i).val) (he i)
  let F (a : X) := (E (idx f a) ⟨a,(rep_eq f a).symm⟩).val
  have mem (i : Index f) (u : block f i.val) : idx f u.val = i :=
    ((idx_same f _ _).mpr (Same.symm u.property)).trans (idx_val i)
  have formula (i : Index f) (u : block f i.val) : F u.val = (E i u).val := by
    have pr (a : X) (j : Index f) (hj : idx f a = j) (h : Same f j.val a) :
        F a = (E j ⟨a,h⟩).val := by
      subst j
      rfl
    exact pr _ _ (mem i u) u.property
  have mono : StrictMono F := by
    intro a b hab
    rcases (idx_mono f hab.le).eq_or_lt with h|h
    · let u : block f (idx f b).val := ⟨a,by rw [← h]; exact (rep_eq f a).symm⟩
      let v : block f (idx f b).val := ⟨b,(rep_eq f b).symm⟩
      have k : (E (idx f b) u).val < (E (idx f b) v).val :=
        (E (idx f b)).strictMono (show u < v from hab)
      exact (formula _ u).trans_lt (k.trans_eq (formula _ v).symm)
    have t := e.strictMono h
    have hn : ¬ Same g (e (idx f a)).val (e (idx f b)).val := by
      rw [← idx_same,idx_val,idx_val]; exact t.ne
    exact ordered (show (e (idx f a)).val < (e (idx f b)).val from t) hn
      (E (idx f a) ⟨a,(rep_eq f a).symm⟩).property
      (E (idx f b) ⟨b,(rep_eq f b).symm⟩).property
  have onto : Function.Surjective F := by
    intro b
    obtain ⟨i,hi⟩ := e.surjective (idx g b)
    let v : block g (e i).val := ⟨b,by rw [hi]; exact (rep_eq g b).symm⟩
    obtain ⟨u,hu⟩ := (E i).surjective v
    exact ⟨u.val,(formula i u).trans (congrArg Subtype.val hu)⟩
  refine ⟨StrictMono.orderIsoOfSurjective F mono onto,?_⟩
  intro a
  let i := idx f a
  let u : block f i.val := ⟨a,(rep_eq f a).symm⟩
  exact (formula i (run f _ u)).trans (congrArg Subtype.val (H i u))
end
end K2180.Inflation
end

-- K2180.InflationGap
section
noncomputable section
namespace K2180.Inflation
open Set Function
variable {f g : ℝ ≃o ℝ} {a b c d : ℝ}
def clip (ha : Admissible f a) (hb : Admissible f b) : Icc a b ≃o Icc a b where
  toFun x := ⟨f x,by
    constructor
    · exact ha.fixed.symm.trans_le (f.monotone x.property.1)
    · exact (f.monotone x.property.2).trans_eq hb.fixed⟩
  invFun x := ⟨f.symm x,⟨f.le_symm_apply.mpr (ha.fixed.trans_le x.property.1),
    f.symm_apply_le.mpr (x.property.2.trans_eq hb.fixed.symm)⟩⟩
  left_inv x := Subtype.ext (f.symm_apply_apply _)
  right_inv x := Subtype.ext (f.apply_symm_apply _)
  map_rel_iff' := f.le_iff_le
namespace Display
variable (D : Display f)
def inner (a b : ℝ) : Set D.X := {x | D.chart.e x ∈ Ioo a b}
theorem icc {x y z : D.X} (hx : x ∈ D.inner a b) (hy : y ∈ D.inner a b)
    (hz : z ∈ Icc x y) : z ∈ D.inner a b :=
  ⟨hx.1.trans_le (D.chart.strict.monotone hz.1),
   (D.chart.strict.monotone hz.2).trans_lt hy.2⟩
instance inner_dense (a b : ℝ) : DenselyOrdered (D.inner a b) where
  dense x y h := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ (D.chart.strict (show x.val < y.val from h))
    have u := D.chart.strict.lt_iff_lt.mp l
    have v := D.chart.strict.lt_iff_lt.mp r
    exact ⟨⟨z,D.icc x.property y.property ⟨u.le,v.le⟩⟩,u,v⟩
instance inner_top (a b : ℝ) : NoMaxOrder (D.inner a b) where
  exists_gt x := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ x.property.2
    exact ⟨⟨z,x.property.1.trans l,r⟩,D.chart.strict.lt_iff_lt.mp l⟩
instance inner_bot (a b : ℝ) : NoMinOrder (D.inner a b) where
  exists_lt x := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ x.property.1
    exact ⟨⟨z,l,r.trans x.property.2⟩,D.chart.strict.lt_iff_lt.mp r⟩
theorem inhabited (h : a < b) : Nonempty (D.inner a b) := by
  obtain ⟨z,l,r⟩ := D.chart.hits _ _ h
  exact ⟨⟨z,l,r⟩⟩
def mesh (h : a < b) : Mesh a b (D.inner a b) where
  ordered := h
  e z := ⟨D.chart.e z.val,Ioo_subset_Icc_self z.property⟩
  mono := fun x y h => D.chart.strict (show x.val < y.val from h)
  hits x y h := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ (show x.val < y.val from h)
    exact ⟨⟨z,x.property.1.trans_lt l,r.trans_le y.property.2⟩,l,r⟩
variable (ha : Admissible f a) (hb : Admissible f b)
def restricted : D.inner a b ≃o D.inner a b where
  toFun x := ⟨D.F x.val,by
    change D.chart.e (D.F x.val) ∈ Ioo a b
    rw [← D.commute]
    exact ⟨ha.fixed.symm.trans_lt (f.strictMono x.property.1),
      (f.strictMono x.property.2).trans_eq hb.fixed⟩⟩
  invFun x := ⟨D.F.symm x.val,by
    constructor
    · apply f.lt_iff_lt.mp
      rw [ha.fixed,D.commute,OrderIso.apply_symm_apply]
      exact x.property.1
    · apply f.lt_iff_lt.mp
      rw [hb.fixed,D.commute,OrderIso.apply_symm_apply]
      exact x.property.2⟩
  left_inv x := Subtype.ext (D.F.symm_apply_apply _)
  right_inv x := Subtype.ext (D.F.apply_symm_apply _)
  map_rel_iff' := D.F.le_iff_le
theorem restricted_at (x : D.inner a b) :
    (D.restricted ha hb x).val = D.F x.val := rfl
theorem mesh_act (h : a < b) (x : D.inner a b) :
    clip ha hb ((D.mesh h).e x) = (D.mesh h).e (D.restricted ha hb x) :=
  Subtype.ext (D.commute x.val)
theorem restricted_color (x : D.inner a b) :
    cmp (D.restricted ha hb x) x = cmp (D.F x.val) x.val :=
  (cmp_mono (u := fun t : D.inner a b => t.val)
    (fun _ _ h => h) (D.restricted ha hb x) x).symm
theorem vivid : Vivid (D.restricted ha hb) := by
  constructor
  · intro x c
    obtain ⟨t,ht,st⟩ := ha.right _ x.property.1 c
    obtain ⟨u,hu,su⟩ := hb.left _ x.property.2 c
    obtain ⟨p,⟨l,r⟩,cp⟩ := D.sample ht st
    obtain ⟨q,⟨v,w⟩,cq⟩ := D.sample hu su
    let z : D.inner a b := ⟨p,l,r.trans x.property.2⟩
    let y : D.inner a b := ⟨q,x.property.1.trans v,w⟩
    exact ⟨⟨z,D.chart.strict.lt_iff_lt.mp r,(D.restricted_color ha hb z).trans cp⟩,
      ⟨y,D.chart.strict.lt_iff_lt.mp v,(D.restricted_color ha hb y).trans cq⟩⟩
  · intro x y h w c
    obtain ⟨t,ht,mt⟩ := w
    have step (n : ℤ) : (D.F ^ n) x.val < y.val := by
      rw [follow (i := fun x : D.inner a b => x.val) (g := D.F)
        (f := D.restricted ha hb) (fun _ => rfl) n x]
      exact h n
    have k : D.F t.val ≠ t.val := fun he => mt (Subtype.ext he)
    obtain ⟨u,l,r,e⟩ := D.pattern.mixed _ _ step ⟨t.val,⟨ht.1,ht.2⟩,k⟩ c
    let z : D.inner a b := ⟨u,D.icc x.property y.property ⟨l.le,r.le⟩⟩
    exact ⟨z,l,r,(D.restricted_color ha hb z).trans e⟩
  · intro x h
    obtain ⟨u,v,l,r,e⟩ := D.pattern.solid x.val (congrArg Subtype.val h)
    obtain ⟨p,lp,rp⟩ := D.chart.hits _ _ (max_lt x.property.1 (D.chart.strict l))
    obtain ⟨q,lq,rq⟩ := D.chart.hits _ _ (lt_min x.property.2 (D.chart.strict r))
    obtain ⟨ap,up⟩ := max_lt_iff.mp lp
    obtain ⟨qb,qv⟩ := lt_min_iff.mp rq
    let s : D.inner a b := ⟨p,ap,rp.trans x.property.2⟩
    let t : D.inner a b := ⟨q,x.property.1.trans lq,qb⟩
    refine ⟨s,t,D.chart.strict.lt_iff_lt.mp rp,D.chart.strict.lt_iff_lt.mp lq,?_⟩
    intro z hz
    apply Subtype.ext
    exact e z.val ⟨(D.chart.strict.lt_iff_lt.mp up).trans hz.1,
      lt_trans (show z.val < q from hz.2) (D.chart.strict.lt_iff_lt.mp qv)⟩
end Display
theorem gap_match (D : Display f) (E : Display g) (h : a < b) (k : c < d)
    (ha : Admissible f a) (hb : Admissible f b)
    (hc : Admissible g c) (hd : Admissible g d) : Transport.GapMatch f g a b c d := by
  haveI := D.inhabited h
  haveI := E.inhabited k
  obtain ⟨e,he⟩ := conjugacy (D.vivid ha hb) (E.vivid hc hd)
  let P := D.mesh h
  let Q := (E.mesh k).reindex e
  let F := P.extend Q
  have hit (t : D.inner a b) : F ((D.mesh h).e t) = (E.mesh k).e (e t) := P.extend_at Q t
  have H : clip hc hd ∘ F = F ∘ clip ha hb := by
    apply P.test ((clip hc hd).strictMono.comp F.strictMono)
      (F.strictMono.comp (clip ha hb).strictMono) ((clip hc hd).surjective.comp F.surjective)
    intro t
    change clip hc hd (F ((D.mesh h).e t)) = F (clip ha hb ((D.mesh h).e t))
    rw [hit,D.mesh_act ha hb,hit,E.mesh_act hc hd,he]
  exact ⟨F,fun x => ⟨clip ha hb x,rfl,congrArg Subtype.val (congrFun H x)⟩⟩
end K2180.Inflation
end
end

namespace K2180.Inflation
open Set OMA.R_Kourovka_8_8_kourovka_8_8a_R3
theorem cut_iff {f : ℝ ≃o ℝ} {x : ℝ} : x ∈ (cuts f).choose ↔ Admissible f x := by
  rw [(cuts f).choose_spec]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.fixed,h.left,h.right⟩⟩
end K2180.Inflation
open K2180 K2180.Inflation Set OMA.R_Kourovka_8_8_kourovka_8_8a_R3
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H2 := by
  classical
  refine ⟨{f | Nonempty (Display f)},?_,?_⟩
  · rintro f ⟨D⟩ g ⟨E⟩ a ha b hb c hc d hd l r
    exact gap_match D E l r (cut_iff.mp ha) (cut_iff.mp hb) (cut_iff.mp hc) (cut_iff.mp hd)
  intro C hC hc T ht x
  let c : C → Recursion.Chart := fun i => ⟨i.val,(hc i i.property).1,(hc i i.property).2⟩
  letI : Countable C := hC.to_subtype
  let R : Register := ⟨range c,T,countable_range _,ht⟩
  obtain ⟨G,hG,B⟩ := registry R
  letI := hG
  obtain ⟨A,hx⟩ := Cloud.exists_cloud G {x} (countable_singleton x)
  obtain ⟨L,N⟩ := Realization.normalized_exists A (colored B.signed) B.signed B.grid
  let P := L.cover B.signed N
  refine ⟨P.π,P.maps,((covers C).choose_spec _ _).mpr ?_,?_,?_⟩
  · refine ⟨P.mono,P.onto,fun _ _ => P.proj,fun _ _ _ _ => P.comp,
      fun _ _ _ => P.unique,P.unit,fun _ _ _ _ => P.germ,P.shifts,P.flips,
      fun f g => P.inverse (f := f) (g := g),?_⟩
    intro f hf
    obtain ⟨d,hd⟩ := (B.lifted L N).1 (c ⟨f,hf⟩) (mem_range_self _)
    exact ⟨d.fn,d.sign,d.cont,hd⟩
  · obtain ⟨u,m,e⟩ := L.root x (hx rfl)
    exact ⟨u.fn,m,u.cont,e⟩
  intro f hf
  have m := B.contains f hf
  refine ⟨L.line f m,⟨L.display B.signed (full B.signed) f m⟩,L.line_lift f m,?_⟩
  intro a b l r
  obtain ⟨y,hy,by'⟩ := guard_boundary B.signed A (g := ⟨f.toEquiv,m⟩) (a := a) (b := b) l r
  refine ⟨L.seam y,?_,cut_iff.mpr (L.admissible B.signed (full B.signed) f m y by')⟩
  change L.π (L.seam y) ∈ Ioo a b
  rw [L.seam_val]; exact hy
