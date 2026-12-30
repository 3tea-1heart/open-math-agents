import OMAStatements.S_mo_396784
import Mathlib

open Filter Set Cardinal TopologicalSpace
open scoped Filter

namespace OMA.M396784

open OMA.S_mo_396784

/- 采用 Gitik–Shelah 定理的可数稠密情形。截面论证参照
    D. H. Fremlin, Measure Theory, 547C–547F。
    下文直接处理滤子，用极大函数族作对角化。 -/

variable {X Y : Type} {F : Filter X}

/-- 模掉滤子的零集后，每个正集都包含一个基本正集。 -/
structure Base (F : Filter X) where
  B : ℕ → X → Prop
  pos : ∀ i, ∃ᶠ x in F, B i x
  dense : ∀ p : X → Prop, (∃ᶠ x in F, p x) → ∃ i, ∀ᶠ x in F, B i x → p x

namespace Base

theorem restrict (D : Base F) {s : Set X} (hs : ∃ᶠ x in F, x ∈ s) :
    Nonempty (Base (F ⊓ 𝓟 s)) := by
  let I := {i : ℕ // ∀ᶠ x in F, D.B i x → x ∈ s}
  obtain ⟨i, hi⟩ := D.dense _ hs
  let : Nonempty I := ⟨⟨i, hi⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  refine ⟨⟨fun n => D.B (e n).1, ?_, ?_⟩⟩
  · intro n
    apply frequently_inf_principal.mpr
    exact ((D.pos _).and_eventually (e n).2).mono fun x h => ⟨h.2 h.1, h.1⟩
  · intro p hp
    obtain ⟨j, hj⟩ := D.dense _ (frequently_inf_principal.mp hp)
    obtain ⟨n, hn⟩ := he ⟨j, hj.mono fun _ h a => (h a).1⟩
    refine ⟨n, ?_⟩
    rw [hn]
    exact (hj.mono fun _ h a => (h a).2).filter_mono inf_le_left

variable [CountableInterFilter F]

/-- 在每个基本正集上，取包含它的最小逆像（模零）。
    对每个能见证差集为正的基本集只需选一次。 -/
theorem envelope (D : Base F) (r : X → Y) (i : ℕ) :
    ∃ q : Y → Prop, (∀ᶠ x in F, D.B i x → q (r x)) ∧
      ∀ p : Y → Prop, (∀ᶠ x in F, D.B i x → p (r x)) →
        ∀ᶠ x in F, q (r x) → p (r x) := by
  classical
  let bad (j : ℕ) := ∃ p : Y → Prop, (∀ᶠ x in F, D.B i x → p (r x)) ∧
    (∀ᶠ x in F, D.B j x → ¬ p (r x))
  have hw (j : Subtype bad) := j.property
  change ∀ j : Subtype bad, ∃ p : Y → Prop, (∀ᶠ x in F, D.B i x → p (r x)) ∧
    (∀ᶠ x in F, D.B j.1 x → ¬ p (r x)) at hw
  choose p hp hn using hw
  let q (y : Y) := ∀ j, p j y
  refine ⟨q, ?_, ?_⟩
  · exact (eventually_countable_forall.mpr hp).mono fun x h hx j => h j hx
  · intro a ha
    by_contra h
    obtain ⟨j, hj⟩ := D.dense _ (not_eventually.mp h)
    let k : Subtype bad := ⟨j, a, ha, hj.mono fun x h' hx hax => h' hx (fun _ => hax)⟩
    obtain ⟨x, hx, hx', hx''⟩ := ((D.pos j).and_eventually (hj.and (hn k))).exists
    exact hx' hx fun hq => (hx'' hx (hq k)).elim

theorem project (D : Base F) (r : X → Y) : Nonempty (Base (map r F)) := by
  choose q hq hm using D.envelope r
  refine ⟨⟨q, ?_, ?_⟩⟩
  · intro i
    exact frequently_map.mpr ((D.pos i).mp (hq i))
  · intro p hp
    obtain ⟨i, hi⟩ := D.dense _ (frequently_map.mp hp)
    exact ⟨i, eventually_map.mpr (hm i p hi)⟩

/-- 从可数并为正推出某一项为正。 -/
theorem pick {ι : Type} [Countable ι] {p : ι → X → Prop} (hp : ∃ᶠ x in F, ∃ n, p n x) :
    ∃ n, ∃ᶠ x in F, p n x := by
  by_contra! h
  apply hp
  have he : ∀ n, ∀ᶠ x in F, ¬ p n x := by
    simpa only [not_frequently] using h
  exact (eventually_countable_forall.mpr he).mono fun _ hx ⟨n, hn⟩ => hx n hn

/-- 基本集之间只要求模零包含，但避开目标集时要求逐点不交。 -/
def Thin (D : Base F) (p : X → Prop) : Prop :=
  ∀ i, ∃ j, (∀ᶠ x in F, D.B j x → D.B i x) ∧ ∀ x, D.B j x → ¬ p x

def Small (D : Base F) (p : X → Prop) : Prop :=
  ∃ u : ℕ → X → Prop, (∀ n, D.Thin (u n)) ∧ (∀ x, p x → ∃ n, u n x)

omit [CountableInterFilter F] in
theorem Thin.small {D : Base F} {p : X → Prop} (hp : D.Thin p) : D.Small p :=
  ⟨fun _ => p, fun _ => hp, fun _ h => ⟨0, h⟩⟩

omit [CountableInterFilter F] in
theorem Small.mono {D : Base F} {p q : X → Prop} (hp : D.Small p)
    (h : ∀ x, q x → p x) : D.Small q := by
  obtain ⟨u, hu, hc⟩ := hp
  exact ⟨u, hu, fun x hx => hc x (h x hx)⟩

theorem not_small (D : Base F) {p : X → Prop} (hp : ∃ᶠ x in F, p x) : ¬ D.Small p := by
  rintro ⟨u, hu, hc⟩
  obtain ⟨n, hn⟩ := pick (p := u) (hp.mono hc)
  obtain ⟨i, hi⟩ := D.dense _ hn
  obtain ⟨j, hj, h⟩ := hu n i
  obtain ⟨x, hx, hji, hiu⟩ := ((D.pos j).and_eventually (hj.and hi)).exists
  exact h x hx (hiu (hji hx))

/-- 截面交换。若各行都是第一纲的，则正列组成第一纲集。 -/
theorem sections (D : Base F) (p : X → X → Prop) (hp : ∀ a, D.Small (p a)) :
    D.Small (fun x => ∃ᶠ a in F, p a x) := by
  classical
  unfold Small at hp
  choose u hu hc using hp
  let v (n k : ℕ) (x : X) := ∀ᶠ a in F, D.B k a → u a n x
  refine ⟨fun m => v m.unpair.1 m.unpair.2, ?_, ?_⟩
  · intro m i
    let n := m.unpair.1
    let k := m.unpair.2
    have h : ∃ᶠ a in F, ∃ j, D.B k a ∧ (∀ᶠ x in F, D.B j x → D.B i x) ∧
        ∀ x, D.B j x → ¬ u a n x := by
      refine (D.pos k).mono fun a ha => ?_
      obtain ⟨j, hj⟩ := hu a n i
      exact ⟨j, ha, hj⟩
    obtain ⟨j, hj⟩ := pick (p := fun j a => D.B k a ∧
      (∀ᶠ x in F, D.B j x → D.B i x) ∧ ∀ x, D.B j x → ¬ u a n x) h
    refine ⟨j, hj.exists.choose_spec.2.1, ?_⟩
    intro x hx hv
    obtain ⟨a, ⟨ha, _, hax⟩, hav⟩ := (hj.and_eventually hv).exists
    exact hax x hx (hav ha)
  · intro x hx
    obtain ⟨n, hn⟩ := pick (p := fun n a => u a n x) (hx.mono fun a ha => hc a x ha)
    obtain ⟨k, hk⟩ := D.dense _ hn
    refine ⟨Nat.pair n k, ?_⟩
    simpa only [Nat.unpair_pair] using (show v n k x from hk)

end Base

namespace Base

variable [CountableInterFilter F]

/-- 在这个集合上，每个基本集所决定的位都与函数的实际取值相符。 -/
def Good (D : Base F) (e : X ↪ CantorSpace) (f : X → X) (x : X) : Prop :=
  ∀ (i n : ℕ) (b : Bool), D.B i x →
    (∀ᶠ y in F, D.B i y → e (f y) n = b) → e (f x) n = b

theorem good_mem (D : Base F) (e : X ↪ CantorSpace) (f : X → X) :
    ∀ᶠ x in F, D.Good e f x := by
  unfold Good
  refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun n =>
    eventually_countable_forall.mpr fun b => ?_
  by_cases h : ∀ᶠ y in F, D.B i y → e (f y) n = b
  · exact h.mono fun _ hy hi _ => hy hi
  · exact Eventually.of_forall fun _ _ hy => (h hy).elim

theorem agreement (D : Base F) (e : X ↪ CantorSpace) {f g : X → X}
    (hfg : ∀ᶠ x in F, f x ≠ g x) :
    D.Thin (fun x => D.Good e f x ∧ D.Good e g x ∧ f x = g x) := by
  intro i
  let p (t : ℕ × Bool × Bool) (x : X) :=
    D.B i x ∧ e (f x) t.1 = t.2.1 ∧ e (g x) t.1 = t.2.2 ∧ t.2.1 ≠ t.2.2
  have h : ∃ᶠ x in F, ∃ t, p t x := by
    refine ((D.pos i).and_eventually hfg).mono fun x hx => ?_
    have hd : ∃ n, e (f x) n ≠ e (g x) n := by
      by_contra! hn
      exact hx.2 (e.injective (funext hn))
    obtain ⟨n, hn⟩ := hd
    exact ⟨(n, e (f x) n, e (g x) n), hx.1, rfl, rfl, hn⟩
  obtain ⟨t, ht⟩ := pick (p := p) h
  obtain ⟨j, hj⟩ := D.dense _ ht
  refine ⟨j, hj.mono fun _ h' a => (h' a).1, ?_⟩
  rintro x hx ⟨hf, hg, he⟩
  have h₁ := hf j t.1 t.2.1 hx (hj.mono fun _ h' a => (h' a).2.1)
  have h₂ := hg j t.1 t.2.2 hx (hj.mono fun _ h' a => (h' a).2.2.1)
  rw [he] at h₁
  exact ht.exists.choose_spec.2.2.2 (h₁.symm.trans h₂)

variable [LinearOrder X]

/-- 若所有尾段都属于滤子，可以把定义域和值域同时截到某个初段，
    而仍然保留一个非第一纲集。 -/
theorem cut (D : Base F) (e : X ↪ CantorSpace)
    (tail : ∀ z : X, ∀ᶠ x in F, z < x) (f : X → X) :
    ∃ b : X, ¬D.Small (fun x => x < b ∧ f x < b ∧ D.Good e f x) := by
  by_contra! h
  have hr := D.sections (fun b x => x < b ∧ f x < b ∧ D.Good e f x) h
  have hp := ((D.pos 0).and_eventually (D.good_mem e f)).mono fun _ h' => h'.2
  refine D.not_small hp (hr.mono fun x hx => ?_)
  exact ((D.pos 0).and_eventually ((tail x).and (tail (f x)))).mono
    fun _ h' => ⟨h'.2.1, h'.2.2, hx⟩

variable [CardinalInterFilter F #X]

/-- 两次交换截面。如果每个函数都在同一有界方块内留下非第一纲的图，
    就不能用整个 X 来编号两两几乎处处不同的函数。 -/
theorem no_family (D : Base F) (e : X ↪ CantorSpace)
    (tail : ∀ z : X, ∀ᶠ x in F, z < x)
    (init : ∀ z : X, #(Iio z) < #X)
    (b : X) (f : X → X → X)
    (hne : ∀ i j, i ≠ j → ∀ᶠ x in F, f i x ≠ f j x)
    (hbig : ∀ i, ¬ D.Small (fun x => x < b ∧ f i x < b ∧ D.Good e (f i) x)) :
    False := by
  let P (i j x : X) := i ≠ j ∧ D.Good e (f i) x ∧ D.Good e (f j) x ∧ f i x = f j x
  have hP (i j : X) : D.Small (P i j) := by
    by_cases h : i = j
    · have ht : D.Thin (P i j) := fun k =>
        ⟨k, Eventually.of_forall fun _ a => a, fun _ _ hp => hp.1 h⟩
      exact ht.small
    · exact (D.agreement e (hne i j h)).small.mono fun _ hp => hp.2
  have hs := D.sections (fun i x => ∃ᶠ j in F, P i j x) (fun i => D.sections (P i) (hP i))
  let Q (x : X) := ∃ᶠ i in F, ∃ᶠ j in F, P i j x
  have avoid (x : X) (hx : ¬Q x) (y : X) : ∀ᶠ i in F, ¬ (D.Good e (f i) x ∧ f i x = y) := by
    by_contra h
    have ha : ∃ᶠ i in F, D.Good e (f i) x ∧ f i x = y := h
    apply hx
    refine ha.mono fun i hi => ?_
    exact (ha.and_eventually (tail i)).mono fun j hj =>
      ⟨ne_of_lt hj.2, hi.1, hj.1.1, hi.2.trans hj.1.2.symm⟩
  have row (x : X) : ∀ᶠ i in F, f i x < b → D.Good e (f i) x → Q x := by
    by_cases hx : Q x
    · exact Eventually.of_forall fun _ _ _ => hx
    have ha : ∀ᶠ i in F, ∀ y : Iio b, ¬ (D.Good e (f i) x ∧ f i x = y.1) :=
      (eventually_cardinal_forall (init b)).mpr fun y => avoid x hx y.1
    exact ha.mono fun i hi hlt hg => (hi ⟨f i x, hlt⟩ ⟨hg, rfl⟩).elim
  have hall : ∀ᶠ i in F, ∀ x : Iio b, f i x < b → D.Good e (f i) x → Q x :=
    (eventually_cardinal_forall (init b)).mpr fun x => row x.1
  obtain ⟨i, _, hi⟩ := ((D.pos 0).and_eventually hall).exists
  exact hbig i (hs.mono fun x hx => hi ⟨x, hx.1⟩ hx.2.1 hx.2.2)

end Base

/-- 对几乎处处不同这一关系取极大族。 -/
theorem maximal_family (F : Filter X) :
    ∃ M : Set (X → X), M.Pairwise (fun f g => ∀ᶠ x in F, f x ≠ g x) ∧
      ∀ g : X → X, (∀ f ∈ M, ∀ᶠ x in F, g x ≠ f x) → g ∈ M := by
  let R (f g : X → X) := ∀ᶠ x in F, f x ≠ g x
  have chains : ∀ c ⊆ {s : Set (X → X) | s.Pairwise R}, IsChain (· ⊆ ·) c →
      ∃ u ∈ {s : Set (X → X) | s.Pairwise R}, ∀ s ∈ c, s ⊆ u := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩
    intro f hf g hg hfg
    obtain ⟨s, hs, hfs⟩ := mem_sUnion.mp hf
    obtain ⟨t, ht, hgt⟩ := mem_sUnion.mp hg
    obtain ⟨u, hu, hsu, htu⟩ := hchain.directedOn s hs t ht
    have hpair : u.Pairwise R := hc hu
    exact hpair (hsu hfs) (htu hgt) hfg
  obtain ⟨M, hM, hm⟩ := zorn_subset _ chains
  change M.Pairwise R at hM
  refine ⟨M, hM, ?_⟩
  intro g hg
  have hi : (insert g M).Pairwise R :=
    hM.insert fun f hf _ => ⟨hg f hf, (hg f hf).mono fun _ h => Ne.symm h⟩
  exact hm hi (subset_insert _ _) (mem_insert _ _)

/-- 每个函数选取一个截断位置。在 x 处，截断位置小于 x 的函数
    不可能取遍全部值，因此可以避开它们构造一个新函数。 -/
theorem diagonal [LinearOrder X] [CountableInterFilter F] [CardinalInterFilter F #X]
    (D : Base F) (e : X ↪ CantorSpace) (tail : ∀ z : X, ∀ᶠ x in F, z < x)
    (init : ∀ z : X, #(Iio z) < #X) : False := by
  classical
  obtain ⟨M, hM, hm⟩ := maximal_family F
  choose b hb using D.cut e tail
  have miss (x : X) : ∃ y : X, ∀ f ∈ M, b f < x → y ≠ f x := by
    by_contra! h
    choose f hf hlt heq using h
    refine D.no_family e tail init x f ?_ ?_
    · intro i j hij
      apply hM (hf i) (hf j)
      intro h'
      exact hij ((heq i).trans ((congrFun h' x).trans (heq j).symm))
    · intro i hs
      exact hb (f i) (hs.mono fun _ hx =>
        ⟨hx.1.trans (hlt i), hx.2.1.trans (hlt i), hx.2.2⟩)
  choose g hg using miss
  have hnew (f) (hf : f ∈ M) : ∀ᶠ x in F, g x ≠ f x :=
    (tail (b f)).mono fun x hx => hg x f hf hx
  have hself := hnew g (hm g hnew)
  obtain ⟨x, _, hx⟩ := ((D.pos 0).and_eventually hself).exists
  exact hx rfl

theorem well_ordered [CountableInterFilter F] [CardinalInterFilter F #X]
    (D : Base F) (e : X ↪ CantorSpace) (sing : ∀ a : X, ∀ᶠ y in F, y ≠ a) : False := by
  obtain ⟨ordX, wfX, hord⟩ := Cardinal.exists_ord_eq_type_lt X
  have init (a : X) : #(Iio a) < #X := Cardinal.mk_Iio_lt a hord
  have tail (a : X) : ∀ᶠ y in F, a < y := by
    have hi : ∀ᶠ y in F, ∀ z : Iio a, y ≠ z.val :=
      (eventually_cardinal_forall (init a)).mpr fun z => sing z.val
    exact (hi.and (sing a)).mono fun y hy =>
      lt_of_not_ge fun h => hy.1 ⟨y, lt_of_le_of_ne h hy.2⟩ rfl
  exact diagonal D e tail init

/-- 取使交集首次不属于滤子的最小基数，限制到交集的补集，
    再把点映到一个不包含它的集合。所得滤子在初段上完备。 -/
theorem no_free [CountableInterFilter F] (D : Base F) (e : X ↪ CantorSpace)
    (free : ∀ x : X, {x}ᶜ ∈ F) : False := by
  classical
  let S : Set (Set (Set X)) := {s | (∀ a ∈ s, a ∈ F) ∧ ⋂₀ s ∉ F}
  let T : Set (Set X) := range (fun x : X => {x}ᶜ)
  have ht : T ∈ S := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact free x
    · intro h
      obtain ⟨x, _, hx⟩ := ((D.pos 0).and_eventually (eventually_mem_set.mpr h)).exists
      exact (mem_sInter.mp hx {x}ᶜ ⟨x, rfl⟩) rfl
  let A := Function.argminOn (fun s : Set (Set X) => #s) S ⟨T, ht⟩
  have hA : (∀ a ∈ A, a ∈ F) ∧ ⋂₀ A ∉ F :=
    Function.argminOn_mem (fun s : Set (Set X) => #s) S ⟨T, ht⟩
  have hmin (s : Set (Set X)) (hs : s ∈ S) : #A ≤ #s :=
    le_of_not_gt (Function.not_lt_argminOn (fun t : Set (Set X) => #t) S hs)
  have hcard : #A ≤ #X := (hmin T ht).trans (Cardinal.mk_range_le)
  obtain ⟨emb⟩ := hcard
  have : CardinalInterFilter F #A := by
    constructor
    intro s hs h
    by_contra hn
    exact hs.not_ge (hmin s ⟨h, hn⟩)
  let U := (⋂₀ A)ᶜ
  have hu : ∃ᶠ x in F, x ∈ U := by
    intro h
    exact hA.2 (h.mono fun _ hx => of_not_not hx)
  have hout (x : X) (hx : x ∈ U) : ∃ a : A, x ∉ a.val := by
    by_contra! h
    exact hx (mem_sInter.mpr fun a ha => h ⟨a, ha⟩)
  obtain ⟨x₀, hx₀⟩ := hu.exists
  obtain ⟨a₀, _⟩ := hout x₀ hx₀
  have hr (x : X) : ∃ a : A, x ∈ U → x ∉ a.val := by
    by_cases hx : x ∈ U
    · obtain ⟨a, ha⟩ := hout x hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a₀, fun h => (hx h).elim⟩
  choose r hr' using hr
  let G := map r (F ⊓ 𝓟 U)
  obtain ⟨D'⟩ := D.restrict hu
  obtain ⟨E⟩ := D'.project r
  have sing (a : A) : ∀ᶠ y in G, y ≠ a := by
    refine eventually_map.mpr (eventually_inf_principal.mpr ?_)
    filter_upwards [hA.1 a a.property] with x hx hU he
    apply hr' x hU
    rwa [he]
  exact well_ordered E (emb.trans e) sing

section Cantor

variable {L : Filter CantorSpace}

/-- 极大性保证任何可添加的集合都已属于滤子。 -/
theorem extend_mem
    (hm : ∀ G : Filter CantorSpace, G ≤ L → IsNowhereMeagerFilter G → G = L)
    (p : CantorSpace → Prop)
    (hp : ∀ s ∈ L, ∀ U : Set CantorSpace, IsOpen U → U.Nonempty →
      ¬ IsMeagre {x | x ∈ s ∧ p x ∧ x ∈ U}) : ∀ᶠ x in L, p x := by
  let V := {x | p x}
  have h : IsNowhereMeagerFilter (L ⊓ 𝓟 V) := by
    intro t ht U ho hu hme
    apply hp _ (mem_inf_principal.mp ht) U ho hu
    refine IsMeagre.mono ?_ hme
    intro x hx
    exact And.intro (hx.1 hx.2.1) hx.2.2
  rw [← hm _ inf_le_left h]
  exact eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx)

theorem avoid_meagre (hl : IsNowhereMeagerFilter L)
    (hm : ∀ G : Filter CantorSpace, G ≤ L → IsNowhereMeagerFilter G → G = L)
    {A : Set CantorSpace} (ha : IsMeagre A) : Aᶜ ∈ L := by
  classical
  apply extend_mem hm (fun x => x ∉ A)
  intro s hs U ho hu hme
  apply hl s hs U ho hu
  apply (hme.union ha).mono
  intro x hx
  by_cases h : x ∈ A
  · exact Or.inr h
  · exact Or.inl ⟨hx.1, h, hx.2⟩

theorem meagre_point (x : CantorSpace) : IsMeagre ({x} : Set CantorSpace) := by
  apply IsNowhereDense.isMeagre
  rw [isClosed_singleton.isNowhereDense_iff]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  subst y
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.mp isOpen_interior x hy
  obtain ⟨n, hn⟩ := I.exists_notMem
  let z : CantorSpace := Function.update x n (!(x n))
  have hz : z ∈ (I : Set ℕ).pi u := by
    intro i hi
    have hne : i ≠ n := fun h => hn (h ▸ hi)
    dsimp only [z]
    rw [Function.update_of_ne hne]
    exact (hu i hi).2
  have he : z = x := Set.mem_singleton_iff.mp (interior_subset (hs hz))
  have h := congrFun he n
  simp [z] at h

theorem cantor_base (hl : IsNowhereMeagerFilter L)
    (hm : ∀ G : Filter CantorSpace, G ≤ L → IsNowhereMeagerFilter G → G = L) :
    Nonempty (Base L) := by
  classical
  have find (U : Set CantorSpace) (ho : IsOpen U) (hu : U.Nonempty) :
      ∃ V : countableBasis CantorSpace, V.val ⊆ U := by
    obtain ⟨x, hx⟩ := hu
    obtain ⟨v, hv, _, hsub⟩ :=
      (isBasis_countableBasis CantorSpace).exists_subset_of_mem_open hx ho
    exact ⟨⟨v, hv⟩, hsub⟩
  obtain ⟨V, _⟩ := find univ isOpen_univ univ_nonempty
  let : Nonempty (countableBasis CantorSpace) := ⟨V⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat (countableBasis CantorSpace)
  refine ⟨⟨fun n x => x ∈ (b n).val, ?_, ?_⟩⟩
  · intro n h
    apply hl _ h _ (isOpen_of_mem_countableBasis (b n).2)
      (nonempty_of_mem_countableBasis (b n).2)
    exact IsMeagre.empty.mono fun x hx => (hx.1 hx.2).elim
  · intro p hp
    by_contra h
    apply hp
    apply extend_mem hm (fun x => ¬p x)
    intro s hs U ho hu hme
    obtain ⟨v, hv⟩ := find U ho hu
    obtain ⟨n, hn⟩ := hb v
    apply h
    refine ⟨n, ?_⟩
    rw [hn]
    filter_upwards [hs, avoid_meagre hl hm hme] with x hx hnot hvx
    exact of_not_not fun hnp => hnot ⟨hx, hnp, hv hvx⟩

end Cantor

end OMA.M396784

open OMA.M396784 in
theorem OMA.solution : type_of% @OMA.S_mo_396784.main := by
  intro F hF hm hc
  obtain ⟨D⟩ := cantor_base hF hm
  exact no_free D (Function.Embedding.refl _) fun x => avoid_meagre hF hm (meagre_point x)
