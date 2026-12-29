import OMAStatements.S_mo_296422

/-!
从两个生成元的自由群出发，逐次取商。每个有限阶段保留一个指定的非单位元，
并保持无挠性和具有有限球的双曲道路距离。极限只需要保留无挠性及该非单位元。

* `Walls.induction` 对轴上的平移给出缩短原理。固定起点，以极大子群组织归纳。
  投影和缩短的思路参见 Clay–Mangahas, Hyperbolic quotients of projection
  complexes (arXiv:2005.14232)。这里直接证明所需的群论与距离估计。
* `Axes.quotient` 给每条轴加捷径，用四边形提升证明商群双曲。
  `Axes.torsion` 对有限阶元素取共轭类的最短提升，再用轴的分离性排除它。
* `Pattern.build` 用各不相同的长度标记长幂段。`Pattern.match_two` 从两个
  相邻标记辨认周期的位置，借助陪集的交性质确定整条轴。
* `push` 给出单次取商，`tower` 取递增核的并，`Seed` 验证初始条件。
-/

namespace Towers

variable {G I : Type} [Group G] [MulAction G I]

/-- 各条轴上的投影距离，以及绕轴平移的子群。 -/
structure Walls (G I : Type) [Group G] [MulAction G I] where
  C : ℤ
  L : ℤ
  pos : 0 < C
  big : 1000*C ≤ L
  S : I → Set G
  R : I → Subgroup G
  D : I → G → G → ℤ
  rank : I → ℕ
  pt : ∀ A, (S A).Nonempty
  act : ∀ g A x, g*x ∈ S (g • A) ↔ x ∈ S A
  conj : ∀ g A x, g*x*g⁻¹ ∈ R (g • A) ↔ x ∈ R A
  fix : ∀ A r, r ∈ R A → r • A = A
  equi : ∀ g A x y, D (g • A) (g*x) (g*y) = D A x y
  sym : ∀ A x y, D A x y = D A y x
  zero : ∀ A x, D A x x = 0
  tri : ∀ A x y z, D A x z ≤ D A x y + D A y z
  jump : ∀ A r, r ∈ R A → r ≠ 1 → L ≤ D A 1 r
  narrow : ∀ {A B}, A ≠ B → ∀ {x y}, x ∈ S B → y ∈ S B → D A x y ≤ C
  turn : ∀ {A B}, A ≠ B → ∀ {x a b}, a ∈ S A → b ∈ S B →
    C < D A x b → D B x a ≤ C
  closer : ∀ {A B}, A ≠ B → ∀ {b}, b ∈ S B → C < D A 1 b → rank A < rank B

namespace Walls

variable (w : Walls G I)

def ker : Subgroup G := Subgroup.closure {r | ∃ A, r ∈ w.R A}

lemma sub {A : I} : w.R A ≤ w.ker :=
  fun _ h => Subgroup.subset_closure ⟨A,h⟩

instance normal : w.ker.Normal := by
  constructor
  intro x hx g
  induction hx using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨A,hA⟩ := h
    exact w.sub ((w.conj g A x).mpr hA)
  | one => simp
  | mul x y _ _ hx hy =>
    simpa [mul_assoc] using w.ker.mul_mem hx hy
  | inv x _ hx => simpa [mul_assoc] using w.ker.inv_mem hx

def fresh (H : Subgroup G) (A : I) : Prop := ¬w.R A ≤ H

def layer (H : Subgroup G) (A : I) : Prop :=
  w.fresh H A ∧ ∀ B, w.fresh H B → B ≠ A →
    ∀ a ∈ w.S A, ∃ h ∈ H, w.D B h a ≤ 5*w.C

lemma fresh_act {H : Subgroup G} {g : G} (hg : g ∈ H) {A : I}
    (ha : w.fresh H A) : w.fresh H (g • A) := by
  intro h
  apply ha
  intro x hx
  have h1 := h ((w.conj g A x).mpr hx)
  simpa [mul_assoc] using H.mul_mem (H.inv_mem hg) (H.mul_mem h1 hg)

lemma layer_act {H : Subgroup G} {g : G} (hg : g ∈ H) {A : I}
    (ha : w.layer H A) : w.layer H (g • A) := by
  refine ⟨w.fresh_act hg ha.1, ?_⟩
  intro B hb hne a h
  have hh : g⁻¹ * a ∈ w.S A := (w.act g A _).mp (by simpa)
  obtain ⟨x,hx,hd⟩ := ha.2 (g⁻¹ • B) (w.fresh_act (H.inv_mem hg) hb)
    (fun e => hne (by rw [← e, smul_inv_smul])) _ hh
  refine ⟨_, H.mul_mem hg hx, ?_⟩
  rw [← w.equi g] at hd
  simpa using hd

def next (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {g | g ∈ H ∨ ∃ A, w.layer H A ∧ g ∈ w.R A}

lemma le_next (H : Subgroup G) : H ≤ w.next H :=
  fun _ h => Subgroup.subset_closure (Or.inl h)

lemma included {H : Subgroup G} {A : I} (ha : w.layer H A) : w.R A ≤ w.next H :=
  fun _ h => Subgroup.subset_closure (Or.inr ⟨A,ha,h⟩)

lemma old {H : Subgroup G} {A : I} (ha : w.fresh (w.next H) A) : w.fresh H A :=
  fun h => ha (h.trans (w.le_next H))

lemma small {H : Subgroup G} {A : I} (ha : w.fresh (w.next H) A)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) : w.D A x y ≤ 2*w.C := by
  by_contra! h
  apply ha
  apply w.included
  refine ⟨w.old ha, ?_⟩
  intro B _ hn a hA
  obtain ⟨b,hb⟩ := w.pt B
  have hp := w.pos
  by_cases he : w.C < w.D A x b
  · exact ⟨x,hx,(w.turn (Ne.symm hn) hA hb he).trans (by omega)⟩
  · have := w.tri A x b y
    rw [w.sym A b y] at this
    exact ⟨y,hy,(w.turn (Ne.symm hn) hA hb (x := y) (by omega)).trans (by omega)⟩

/-- 已约化的分解以新增轴上的非平凡平移开头，或落在原子群中。 -/
inductive Word (H : Subgroup G) : G → Option I → Prop
  | base {h} : h ∈ H → Word H h none
  | step {A r h i} : w.layer H A → r ∈ w.R A → r ≠ 1 →
      Word H h i → i ≠ some A → Word H (r*h) (some A)

variable {w} {H : Subgroup G}

lemma Word.left {x g : G} {i : Option I} (h : w.Word H x i) (hg : g ∈ H) :
    w.Word H (g*x) (i.map (g • ·)) := by
  induction h with
  | base hx => exact .base (H.mul_mem hg hx)
  | @step A r x i ha hr hn _ hd ih =>
    have hn' : g*r*g⁻¹ ≠ 1 := fun e => hn (by
      simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) e)
    have hd' : i.map (g • ·) ≠ some (g • A) := by
      cases i with
      | none => simp
      | some B =>
        intro e
        exact hd (congrArg some (MulAction.injective g (Option.some.inj e)))
    simpa [mul_assoc] using Word.step (w.layer_act hg ha) ((w.conj g A r).mpr hr) hn' ih hd'

lemma Word.pre {x r : G} {i : Option I} (h : w.Word H x i)
    (hr : r ∈ H ∨ ∃ A, w.layer H A ∧ r ∈ w.R A) :
    ∃ j, w.Word H (r*x) j := by
  rcases hr with hr|⟨A,ha,hr⟩
  · exact ⟨_, h.left hr⟩
  by_cases he : r = 1
  · rw [he, one_mul]
    exact ⟨_,h⟩
  by_cases hd : i = some A
  · subst i
    cases h with
    | @step _ s y j _ hs _ hw hj =>
      rw [← mul_assoc]
      by_cases h1 : r*s = 1
      · rw [h1, one_mul]
        exact ⟨_, hw⟩
      exact ⟨_, Word.step ha ((w.R A).mul_mem hr hs) h1 hw hj⟩
  exact ⟨_, Word.step ha hr he h hd⟩

lemma word {x : G} (h : x ∈ w.next H) : ∃ i, w.Word H x i := by
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨none, .base H.one_mem⟩
  | mul_left r hr x _ ih =>
    obtain ⟨_,h⟩ := ih
    exact h.pre hr
  | inv_mul_cancel r hr x _ ih =>
    obtain ⟨_,h⟩ := ih
    apply h.pre
    rcases hr with hr|⟨A,ha,hr⟩
    · exact Or.inl (H.inv_mem hr)
    · exact Or.inr ⟨A,ha,(w.R A).inv_mem hr⟩

def bounded (w : Walls G I) (H : Subgroup G) :=
  ∀ A, w.fresh H A → ∀ x ∈ H, w.D A 1 x ≤ 100*w.C

lemma touch {A B : I} (h : w.bounded H) (hA : w.fresh H A) (hB : w.layer H B)
    (hn : A ≠ B) {b : G} (hb : b ∈ w.S B) : w.D A 1 b ≤ 105*w.C := by
  obtain ⟨x,hx,h1⟩ := hB.2 A hA hn b hb
  have := w.tri A 1 x b
  have := h A hA x hx
  omega

lemma Word.long {x : G} {i} (hw : w.Word H x i) (h : w.bounded H) :
    ∀ A, w.layer H A → i ≠ some A → w.D A 1 x ≤ 110*w.C := by
  have hp := w.pos
  induction hw with
  | base hx =>
    intro A hA _
    have := h A hA.1 _ hx
    omega
  | @step B r y j hB hr hn _ hd ih =>
    intro A hA he
    have hne : B ≠ A := fun e => he (congrArg some e)
    obtain ⟨a,ha⟩ := w.pt A
    obtain ⟨b,hb⟩ := w.pt B
    have hh := ih B hB hd
    have hu := w.equi r B 1 y
    rw [w.fix B r hr, mul_one] at hu
    have hv := w.jump B r hr hn
    have hl := w.big
    have ht := w.tri B 1 (r*y) r
    rw [w.sym B (r*y) r] at ht
    have hq := touch h hB.1 hA hne ha
    have hu' := w.tri B 1 a (r*y)
    rw [w.sym B a (r*y)] at hu'
    have hc := w.turn hne hb ha (x := r*y) (by omega)
    have hg := touch h hA.1 hB hne.symm hb
    have hh' := w.tri A 1 b (r*y)
    rw [w.sym A b (r*y)] at hh'
    omega

lemma head_jump {x r : G} {i} {A : I} (hw : w.Word H x i) (h : w.bounded H)
    (ha : w.layer H A) (hr : r ∈ w.R A) (hn : r ≠ 1) (hd : i ≠ some A) :
    w.L - 110*w.C ≤ w.D A 1 (r*x) := by
  have := hw.long h A ha hd
  have := w.jump A r hr hn
  have he := w.equi r A 1 x
  rw [w.fix A r hr, mul_one] at he
  have ht := w.tri A 1 (r*x) r
  rw [w.sym A (r*x) r] at ht
  omega

lemma stay {x : G} {i} (hw : w.Word H x i) (h : w.bounded H) :
    ∀ B, w.fresh (w.next H) B → ∀ y, (∃ z ∈ H, w.D B y z ≤ 10*w.C) →
      (∀ A, i = some A → w.D A 1 y ≤ 110*w.C) → w.D B y x ≤ 100*w.C := by
  have hp := w.pos
  induction hw with
  | @base x hx =>
    rintro B hB y ⟨z,hz,hy⟩ hf
    have := w.small hB hz hx
    have := w.tri B y z x
    omega
  | @step A r x j ha hr hn hw hd ih =>
    rintro B hB y ⟨z,hz,hy⟩ hf
    have he : B ≠ A := fun e => hB (e.symm ▸ w.included ha)
    obtain ⟨a,hA⟩ := w.pt A
    obtain ⟨b,hb⟩ := w.pt B
    by_cases hc : w.C < w.D A (r*x) b
    · have h1 := w.turn he.symm hA hb hc
      obtain ⟨t,ht,ht'⟩ := ha.2 B (w.old hB) he a hA
      have := w.small hB hz ht
      have := w.tri B y z t
      have := w.tri B y t a
      have hu := w.tri B y a (r*x)
      rw [w.sym B a (r*x)] at hu
      omega
    · have := head_jump hw h ha hr hn hd
      have := w.big
      have hfy := hf A rfl
      have := w.tri A 1 y b
      have hg := w.tri A 1 b (r*x)
      rw [w.sym A b (r*x)] at hg
      have hya := w.turn he.symm hA hb (x := y) (by omega)
      have hr' := (w.R A).inv_mem hr
      have hA' := (w.act r⁻¹ A a).mpr hA
      rw [w.fix A _ hr'] at hA'
      have hB' := w.fresh_act ((w.next H).inv_mem (w.included ha hr)) hB
      have he' : r⁻¹ • B ≠ A := fun e => hB' (e.symm ▸ w.included ha)
      obtain ⟨t,ht,ht'⟩ := ha.2 _ (w.old hB') he' _ hA'
      have hi := w.tri (r⁻¹ • B) (r⁻¹*y) (r⁻¹*a) t
      rw [w.equi,w.sym _ (r⁻¹*a) t] at hi
      have hnew : ∀ T, j = some T → w.D T 1 (r⁻¹*y) ≤ 110*w.C := by
        intro T hT
        have hl : w.layer H T := by
          subst j
          cases hw with
          | step hh _ _ _ _ => exact hh
        have hn' : T ≠ A := fun e => hd (hT.trans (congrArg some e))
        obtain ⟨u,hu⟩ := w.pt T
        have hru := w.equi r A 1 (r⁻¹*y)
        rw [w.fix A _ hr, mul_one, mul_inv_cancel_left] at hru
        have := w.jump _ _ hr hn
        have := w.tri A 1 y r
        rw [w.sym A y r] at this
        have := touch h ha.1 hl hn'.symm hu
        have hu' := w.tri A 1 u (r⁻¹*y)
        rw [w.sym A u (r⁻¹*y)] at hu'
        have hnear := w.turn hn'.symm hA hu (x := r⁻¹*y) (by omega)
        have := touch h hl.1 ha hn' hA
        have ht2 := w.tri T 1 a (r⁻¹*y)
        rw [w.sym T a (r⁻¹*y)] at ht2
        omega
      have hh := ih _ hB' (r⁻¹*y) ⟨t,ht,by omega⟩ hnew
      rw [← w.equi r] at hh
      simpa using hh

/-- 在单位元处使用的缩短原理。只需控制一次左乘，故可直接对层取极大值。 -/
theorem induction (w : Walls G I) {Q : G → Prop} (one : Q 1)
    (step : ∀ A r x, r ∈ w.R A → r ≠ 1 → w.L - 110*w.C ≤ w.D A 1 (r*x) →
      Q x → Q (r*x)) {x : G} (hx : x ∈ w.ker) : Q x := by
  have hp := w.pos
  let good : Set (Subgroup G) := {K | w.bounded K ∧ ∀ y ∈ K, Q y}
  have h0 : (⊥ : Subgroup G) ∈ good := by
    constructor
    · intro A _ y hy
      rw [Subgroup.mem_bot.mp hy, w.zero]
      omega
    · intro y hy
      rwa [Subgroup.mem_bot.mp hy]
  have hsup : ∀ c ⊆ good, IsChain (· ≤ ·) c → ∀ K ∈ c, ∃ ub ∈ good, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch K hk
    refine ⟨sSup c, ⟨?_, ?_⟩, fun _ h => le_sSup h⟩
    · intro A ha y hy
      obtain ⟨T,ht,hy'⟩ := (Subgroup.mem_sSup_of_directedOn
        (show c.Nonempty from ⟨K,hk⟩) hch.directedOn).mp hy
      exact (hc ht).1 A (fun he => ha (he.trans (le_sSup ht))) _ hy'
    · intro y hy
      obtain ⟨T,ht,hy'⟩ := (Subgroup.mem_sSup_of_directedOn
        (show c.Nonempty from ⟨K,hk⟩) hch.directedOn).mp hy
      exact (hc ht).2 _ hy'
  obtain ⟨K,_,hK,hmax⟩ := zorn_le_nonempty₀ good hsup ⊥ h0
  have hn : w.next K ∈ good := by
    constructor
    · intro B hb y hy
      obtain ⟨_,h⟩ := word hy
      exact stay h hK.1 B hb 1 ⟨1,K.one_mem,by rw [w.zero]; omega⟩ (by
        intro T _
        rw [w.zero]
        omega)
    · intro y hy
      obtain ⟨_,h⟩ := word hy
      clear hy
      induction h with
      | base hh => exact hK.2 _ hh
      | step ha hr hne hw hd ih =>
        exact step _ _ _ hr hne (head_jump hw hK.1 ha hr hne hd) ih
  have hle := hmax hn (w.le_next K)
  apply hK.2 x
  suffices w.ker ≤ K from this hx
  rw [ker,Subgroup.closure_le]
  rintro y ⟨A,hy⟩
  by_contra h
  have hex : ∃ n, ∃ B, w.rank B = n ∧ w.fresh K B :=
    ⟨_, A, rfl, fun he => h (he hy)⟩
  classical
  obtain ⟨B,hB,hf⟩ := Nat.find_spec hex
  apply hf
  apply le_trans _ hle
  apply w.included
  refine ⟨hf, ?_⟩
  intro T ht he b hb
  refine ⟨1,K.one_mem,?_⟩
  have hh := Nat.find_min' hex ⟨T,rfl,ht⟩
  by_contra! hu
  have := w.closer he hb (by omega)
  omega

theorem large {x : G} (hx : x ∈ w.ker) (hne : x ≠ 1) :
    ∃ A, w.L - 110*w.C ≤ w.D A 1 x :=
  w.induction (Q := fun y => y ≠ 1 → ∃ A, w.L - 110*w.C ≤ w.D A 1 y)
    (fun h => (h rfl).elim) (fun A _ _ _ _ h _ _ => ⟨A,h⟩) hx hne

end Walls

/-- 左不变的整数值道路距离。 -/
structure Road (G : Type) [Group G] where
  d : G → G → ℤ
  pos : ∀ a b, 0 ≤ d a b
  zero : ∀ a, d a a = 0
  sep : ∀ {a b}, d a b = 0 → a = b
  sym : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  left : ∀ g a b, d (g*a) (g*b) = d a b
  seg : ∀ a b k, 0 ≤ k → k ≤ d a b → ∃ c, d a c = k ∧ d c b = d a b - k

namespace Road
variable (m : Road G)

lemma move (g a b : G) : m.d (g*a) b = m.d a (g⁻¹*b) := by
  rw [← m.left g a, mul_inv_cancel_left]

lemma geod (a b : G) : ∃ f : ℤ → G, f 0 = a ∧ f (m.d a b) = b ∧
    ∀ i j, 0 ≤ i → i ≤ j → j ≤ m.d a b → m.d (f i) (f j) = j - i := by
  by_cases h : m.d a b = 0
  · have := m.sep h
    subst b
    exact ⟨fun _ => a,rfl,rfl,by intro i j hi hij hj; rw [m.zero]; omega⟩
  have ht := m.pos a b
  obtain ⟨c,hc,hd⟩ := m.seg a b 1 (by omega) (by omega)
  obtain ⟨f,hf,he,hh⟩ := geod c b
  refine ⟨fun i => if i = 0 then a else f (i-1), by simp, ?_, ?_⟩
  · simpa [h,hd] using he
  intro i j hi hij hj
  dsimp
  split_ifs with h1 h2 h2
  · rw [m.zero]; omega
  · have hu := hh 0 (j-1) (by omega) (by omega) (by omega)
    have hv := hh (j-1) (m.d c b) (by omega) (by omega) (by omega)
    rw [hf] at hu
    rw [he] at hv
    have := m.tri a c (f (j-1))
    have := m.tri a (f (j-1)) b
    omega
  · omega
  · rw [hh _ _ (by omega) (by omega) (by omega)]
    omega
termination_by (m.d a b).toNat
decreasing_by omega

def hyp (δ : ℤ) := ∀ a b c e, m.d a c + m.d b e ≤
  max (m.d a b + m.d c e) (m.d a e + m.d b c) + δ

def proper := ∀ r : ℤ, {x | m.d 1 x ≤ r}.Finite

lemma proper_of_finite (hs : {x | m.d 1 x ≤ 1}.Finite) : m.proper := by
  suffices ∀ n : ℕ, {x | m.d 1 x ≤ (n:ℤ)}.Finite by
    intro r
    exact (this r.toNat).subset fun x (hx : m.d 1 x ≤ r) => by
      show m.d 1 x ≤ _
      omega
  intro n
  induction n with
  | zero =>
    apply (Set.finite_singleton 1).subset
    intro x hx
    change m.d 1 x ≤ _ at hx
    exact (m.sep (le_antisymm (by simpa using hx) (m.pos _ _))).symm
  | succ n ih =>
    apply (ih.image2 (· * ·) hs).subset
    intro x hx
    change m.d 1 x ≤ _ at hx
    have := m.pos 1 x
    obtain ⟨y,hy,hz⟩ := m.seg 1 x (min n (m.d 1 x)) (by omega) (by omega)
    refine ⟨y,show m.d 1 y ≤ n by omega, y⁻¹*x, ?_, mul_inv_cancel_left ..⟩
    change m.d 1 (y⁻¹*x) ≤ 1
    rw [← m.left y, mul_one, mul_inv_cancel_left]
    omega

end Road

structure Space (G : Type) [Group G] extends Road G where
  δ : ℤ
  hp : 0 < δ
  four : toRoad.hyp δ
  fin : toRoad.proper

namespace Walls
variable (w : Walls G I) (e : Road G)
variable {B : Type} [Group B] (q : G →* B) (m : Road B)

/-- 将商群中四边形的四条边同时提升。 -/
lemma quad {δ : ℤ} (he : e.hyp δ)
    (bend : ∀ A r, r ∈ w.R A → ∀ x y, 200*w.C < w.D A x y → e.d x (r*y) ≤ e.d x y)
    (hq : ∀ x ∈ w.ker, q x = 1) (short : ∀ x y, m.d (q x) (q y) ≤ e.d x y)
    {k} (hk : k ∈ w.ker) :
    ∀ a b c, m.d 1 (q b) + m.d (q a) (q c) ≤
      max (e.d 1 a + e.d b c) (e.d a b + e.d c k) + δ := by
  refine w.induction (Q := fun x => ∀ a b c, m.d 1 (q b) + m.d (q a) (q c) ≤
      max (e.d 1 a + e.d b c) (e.d a b + e.d c x) + δ) ?_ ?_ hk
  · intro a b c
    have := short 1 b
    rw [map_one] at this
    have := short a c
    have := he 1 a b c
    rw [e.sym c 1]
    omega
  intro A r x hr _ hd ih a b c
  have hq' (v : G) : q (r⁻¹*v) = q v := by simp [hq r (w.sub hr)]
  have hb := bend A _ ((w.R A).inv_mem hr)
  by_cases h1 : 200*w.C < w.D A 1 a
  · have hh := ih (r⁻¹*a) (r⁻¹*b) (r⁻¹*c)
    rw [hq',hq',hq',e.left,e.left,← e.left r (r⁻¹*c),mul_inv_cancel_left] at hh
    have := hb _ _ h1
    omega
  by_cases h2 : 200*w.C < w.D A a b
  · have hh := ih a (r⁻¹*b) (r⁻¹*c)
    rw [hq',hq',e.left,← e.left r (r⁻¹*c),mul_inv_cancel_left] at hh
    have := hb _ _ h2
    omega
  by_cases h3 : 200*w.C < w.D A b c
  · have hh := ih a b (r⁻¹*c)
    rw [hq',← e.left r (r⁻¹*c),mul_inv_cancel_left] at hh
    have := hb _ _ h3
    omega
  have := w.tri A 1 a b
  have := w.tri A 1 b c
  have := w.tri A 1 c (r*x)
  have := w.pos
  have := w.big
  have ht := hb c (r*x) (by omega)
  rw [inv_mul_cancel_left] at ht
  have := ih a b c
  omega

end Walls

/-- 整数区间上的首次穿越。 -/
lemma cross {P : ℤ → Prop} {a b : ℤ} (h : a ≤ b) (ha : ¬P a) (hb : P b) :
    ∃ i, a ≤ i ∧ i < b ∧ ¬P i ∧ P (i+1) := by
  by_cases he : a = b
  · exact (ha (he.symm ▸ hb)).elim
  by_cases hc : P (a+1)
  · exact ⟨a,le_rfl,by omega,ha,hc⟩
  obtain ⟨i,hi,hb',hn,hp⟩ := cross (by omega : a+1 ≤ b) hc hb
  exact ⟨i,by omega,hb',hn,hp⟩
termination_by (b-a).toNat
decreasing_by omega

lemma first {P : ℤ → Prop} {a b : ℤ} (h : a ≤ b) (hb : P b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ P i ∧ ∀ j, a ≤ j → j < i → ¬P j := by
  by_cases ha : P a
  · exact ⟨a,le_rfl,h,ha,by intros; omega⟩
  obtain ⟨i,hi,hb',hp,hn⟩ := first (P := P) (a := a+1) (b := b)
    (by by_contra! he; exact ha ((show b = a by omega) ▸ hb)) hb
  refine ⟨i,by omega,hb',hp,?_⟩
  intro j hj hj'
  by_cases e : j = a
  · rwa [e]
  exact hn j (by omega) hj'
termination_by (b-a).toNat
decreasing_by
  have : a ≠ b := fun e => ha (e.symm ▸ hb)
  omega

namespace Space
variable (s : Space G)

def coord (a b x : G) := (s.d a x + s.d a b - s.d b x) / 2

lemma range (a b x : G) : 0 ≤ s.coord a b x ∧ s.coord a b x ≤ s.d a b := by
  have := s.tri a b x
  have := s.tri b a x
  rw [s.sym b a] at this
  unfold coord
  omega

lemma middle {a b z u v : G} (hz : s.d a z + s.d b z = s.d a b)
    (hu : s.coord a b u + 3*s.δ < s.d a z)
    (hv : s.d a z + 3*s.δ < s.coord a b v) :
    s.d u z + s.d z v ≤ s.d u v + 4*s.δ := by
  have hp := s.hp
  have h2 := s.four a u v b
  rw [s.sym u b, s.sym v b] at h2
  have h5 := s.four a z b u
  have h6 := s.four a z b v
  rw [s.sym z b,s.sym z u] at h5
  rw [s.sym z b] at h6
  unfold coord at *
  omega

def Shortcut (e : Road G) :=
  (∀ x y, s.d x y ≤ 100*s.δ → e.d x y ≤ 1) ∧
  (∀ x y z, e.d x y ≤ 1 → s.d x z + s.d z y ≤ s.d x y + 4*s.δ → e.d x z ≤ 3)

variable {s} {e : Road G}

lemma Shortcut.along (h : s.Shortcut e) (x y : G) :
    100*s.δ * e.d x y ≤ s.d x y + 100*s.δ := by
  have := s.hp
  by_cases hc : s.d x y ≤ 100*s.δ
  · have := mul_le_mul_of_nonneg_left (h.1 x y hc) (by omega : 0 ≤ 100*s.δ)
    have := s.pos x y
    omega
  obtain ⟨z,hz,hz'⟩ := s.seg x y (100*s.δ) (by omega) (by omega)
  have hi := h.along z y
  have ht := mul_le_mul_of_nonneg_left ((e.tri x z y).trans
    (add_le_add_left (h.1 x z hz.le) _)) (by omega : 0 ≤ 100*s.δ)
  rw [mul_add,mul_one] at ht
  omega
termination_by (s.d x y).toNat
decreasing_by have := s.pos z y; omega

lemma Shortcut.near (h : s.Shortcut e) {a b : G} (f : ℤ → G)
    (hf : ∀ i j, 0 ≤ i → i ≤ j → j ≤ s.d a b → s.d (f i) (f j) = j-i)
    (ha : f 0 = a) (hb : f (s.d a b) = b)
    {u v : G} (he : e.d u v ≤ 1)
    (hu : s.coord a b u + 3*s.δ < s.coord a b v - 3*s.δ - 1)
    {k} (h1 : s.coord a b u ≤ k) (h2 : k ≤ s.coord a b v) : e.d u (f k) ≤ 4 := by
  have hp := s.hp
  have hr := s.range a b u
  have hr' := s.range a b v
  let t := min (s.coord a b v - 3*s.δ - 1) (max (s.coord a b u + 3*s.δ + 1) k)
  have ht : 0 ≤ t ∧ t ≤ s.d a b ∧ s.coord a b u + 3*s.δ < t ∧ t + 3*s.δ < s.coord a b v ∧
      t - k ≤ 100*s.δ ∧ k - t ≤ 100*s.δ := by unfold t; omega
  have h3 := hf 0 t le_rfl ht.1 ht.2.1
  have h4 := hf t (s.d a b) ht.1 ht.2.1 le_rfl
  rw [ha,sub_zero] at h3
  rw [hb,s.sym _ b] at h4
  have hm := s.middle (a := a) (b := b) (z := f t) (u := u) (v := v)
    (by omega) (by omega) (by omega)
  have h5 := h.2 u v _ he hm
  have h6 : s.d (f t) (f k) ≤ 100*s.δ := by
    rcases le_total t k with htk|htk
    · rw [hf _ _ ht.1 htk (by omega)]; omega
    · rw [s.sym, hf _ _ (by omega) htk ht.2.1]; omega
  have := h.1 _ _ h6
  have := e.tri u (f t) (f k)
  omega

lemma drift {f : ℤ → G} {l r : ℤ} (h : l ≤ r)
    (h1 : ∀ i j, l ≤ i → i ≤ j → j ≤ r → j ≤ i+2 → e.d (f i) (f j) ≤ 1) :
    2*e.d (f l) (f r) ≤ r-l+1 := by
  by_cases hc : r ≤ l+2
  · by_cases he : r = l
    · rw [he,e.zero]; omega
    have := h1 l r le_rfl h le_rfl hc
    omega
  have := drift (by omega : l+2 ≤ r)
    (fun i j hi => h1 i j (by omega))
  have := h1 l (l+2) le_rfl (by omega) (by omega) le_rfl
  have := e.tri (f l) (f (l+2)) (f r)
  omega
termination_by (r-l).toNat
decreasing_by omega

lemma Shortcut.follow (h : s.Shortcut e) {a b : G} (f g : ℤ → G)
    (hf : ∀ i j, 0 ≤ i → i ≤ j → j ≤ s.d a b → s.d (f i) (f j) = j-i)
    (ha : f 0 = a) (hb : f (s.d a b) = b)
    (hg : ∀ i j, 0 ≤ i → i ≤ j → j ≤ e.d a b → e.d (g i) (g j) = j-i)
    (ga : g 0 = a) (gb : g (e.d a b) = b)
    (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ e.d a b) :
    e.d (g k) (f (s.coord a b (g k))) ≤ 60 := by
  let t := fun i => s.coord a b (g i)
  let P := fun i => e.d (g i) (f (t i)) ≤ 5
  have hp := s.hp
  by_cases h0 : P k
  · unfold P t at h0
    omega
  have hL : P 0 := by
    unfold P t coord
    rw [ga,s.zero,s.sym b a,zero_add,sub_self]
    simp [ha,e.zero]
  have hR : P (e.d a b) := by
    unfold P t coord
    rw [gb,s.zero,show (s.d a b+s.d a b-0)/2 = s.d a b by omega,hb,e.zero]
    omega
  obtain ⟨v,hv,hv',hvl,hvq⟩ := first (P := fun i => P (-i)) (a := -k) (b := 0)
    (by omega) (by simpa)
  obtain ⟨r,hr,hr',hrr,hrq⟩ := first hk' hR
  let l := -v
  have hl : 0 ≤ l ∧ l < k := by
    change P l at hvl
    have : l ≠ k := fun he => h0 (he ▸ hvl)
    unfold l at *
    omega
  have hrk : k < r := lt_of_le_of_ne hr (fun he => h0 (he.symm ▸ hrr))
  have bad : ∀ i, l < i → i < r → ¬P i := by
    intro i hi hi'
    rcases le_total k i with hki|hki
    · exact hrq i hki hi'
    simpa using hvq (-i) (by omega) (by unfold l at hi; omega)
  have bound : ∀ i j, l ≤ i → i ≤ r → l ≤ j → j ≤ r → e.d (g i) (g j) ≤ 1 →
      t j - t i ≤ 10*s.δ := by
    intro i j hi hi' hj hj' hd
    have hdiff : i-j ≤ 1 ∧ j-i ≤ 1 := by
      rcases le_total i j with hij|hij
      · rw [hg _ _ (by omega) hij (by omega)] at hd; omega
      rw [e.sym, hg _ _ (by omega) hij (by omega)] at hd; omega
    by_contra! hu
    have hc : t i + 3*s.δ < t j - 3*s.δ - 1 := by omega
    have hh : t i ≤ t j := by omega
    have hi1 := h.near f hf ha hb hd hc le_rfl hh
    have hj1 := h.near f hf ha hb hd hc hh le_rfl
    have := e.tri (g j) (g i) (f (t j))
    rw [e.sym (g j) (g i)] at this
    have pi : P i := hi1.trans (by decide)
    have pj : P j := by unfold P; omega
    have hn : i ≠ j := by intro he; subst j; omega
    by_cases hbi : l < i ∧ i < r
    · exact bad i hbi.1 hbi.2 pi
    exact bad j (by omega) (by omega) pj
  have bd : ∀ i, l ≤ i → i < r → t (i+1) - t i ≤ 10*s.δ ∧ t i - t (i+1) ≤ 10*s.δ := by
    intro i hi hi'
    have he : e.d (g i) (g (i+1)) ≤ 1 := by rw [hg _ _ (by omega) (by omega) (by omega)]; omega
    exact ⟨bound _ _ hi (by omega) (by omega) (by omega) he,
      bound _ _ (by omega) (by omega) hi (by omega) (by rw [e.sym]; exact he)⟩
  have block : ∀ i j, l ≤ i → i ≤ j → j ≤ r → j ≤ i+2 → e.d (f (t i)) (f (t j)) ≤ 1 := by
    intro i j hi hij hj hij'
    have hdiff : t i - t j ≤ 100*s.δ ∧ t j - t i ≤ 100*s.δ := by
      by_cases he : i = j
      · subst i; omega
      have := bd i hi (by omega)
      by_cases h1 : j = i+1
      · subst j; omega
      have := bd (i+1) (by omega) (by omega)
      rw [show j = i+1+1 by omega]
      omega
    apply h.1
    have ti := s.range a b (g i)
    change 0 ≤ t i ∧ t i ≤ s.d a b at ti
    have tj := s.range a b (g j)
    change 0 ≤ t j ∧ t j ≤ s.d a b at tj
    rcases le_total (t i) (t j) with ht|ht
    · rw [hf _ _ ti.1 ht tj.2]; omega
    rw [s.sym,hf _ _ tj.1 ht ti.2]; omega
  have hd := drift (e := e) (f := fun i => f (t i)) (by omega : l ≤ r) block
  change e.d (g l) (f (t l)) ≤ 5 at hvl
  change e.d (g r) (f (t r)) ≤ 5 at hrr
  have h1 := e.tri (g l) (f (t l)) (g r)
  have h2 := e.tri (f (t l)) (f (t r)) (g r)
  rw [e.sym (f (t r)) (g r)] at h2
  rw [hg _ _ hl.1 (by omega) hr'] at h1
  have h3 := drift (e := e) (f := fun i => f (t i)) hl.2.le
    (fun i j hi hij hj => block i j hi hij (by omega))
  have h4 := e.tri (g k) (g l) (f (t k))
  rw [e.sym (g k) (g l),hg _ _ hl.1 hl.2.le hk'] at h4
  have := e.tri (g l) (f (t l)) (f (t k))
  change e.d (g k) (f (t k)) ≤ 60
  omega

lemma Shortcut.approx (h : s.Shortcut e) {a b z : G}
    (hz : s.d a z + s.d z b ≤ s.d a b + 40*s.δ) :
    e.d a z + e.d z b ≤ e.d a b + 130 := by
  have hp := s.hp
  let k := min (s.d a z) (s.d a b)
  have hr : 0 ≤ k ∧ k ≤ s.d a b := ⟨le_min (s.pos a z) (s.pos a b),min_le_right ..⟩
  obtain ⟨f,ha,hb,hf⟩ := s.geod a b
  obtain ⟨g,ga,gb,hg⟩ := e.geod a b
  have h0 := hf 0 k le_rfl hr.1 hr.2
  have h1 := hf k _ hr.1 hr.2 le_rfl
  rw [ha,sub_zero] at h0
  rw [hb] at h1
  have hs := s.four a z b (f k)
  rw [s.sym b (f k), s.sym a (f k)] at hs
  rw [s.sym a (f k)] at h0
  have := s.pos z b
  have hz' := h.1 z (f k) (by unfold k at *; omega)
  suffices ∃ i, 0 ≤ i ∧ i ≤ e.d a b ∧ e.d (g i) (f k) ≤ 61 by
    obtain ⟨i,hi,hi',hd⟩ := this
    have h2 := hg 0 i le_rfl hi hi'
    have h3 := hg i _ hi hi' le_rfl
    rw [ga] at h2
    rw [gb] at h3
    have ht := e.tri a (g i) z
    have ht' := e.tri z (g i) b
    have hu := e.tri (g i) (f k) z
    rw [e.sym (f k) z] at hu
    rw [e.sym z (g i)] at ht'
    omega
  have he := e.pos a b
  by_cases hk : k = 0
  · exact ⟨0,le_rfl,he,by rw [hk,ga,ha,e.zero]; omega⟩
  have hn : ¬ k ≤ s.coord a b (g 0) := by
    unfold coord
    rw [ga,s.zero,s.sym b a]
    omega
  have hy : k ≤ s.coord a b (g (e.d a b)) := by
    unfold coord
    rw [gb,s.zero]
    omega
  obtain ⟨i,hi,hj,hi',hj'⟩ := cross (P := fun i => k ≤ s.coord a b (g i)) he hn hy
  refine ⟨i,hi,hj.le,?_⟩
  by_cases hc : s.coord a b (g i) + 3*s.δ < s.coord a b (g (i+1)) - 3*s.δ - 1
  · exact (h.near f hf ha hb (by rw [hg i (i+1) hi (by omega) (by omega)]; omega)
      hc (by omega) hj').trans (by decide)
  have h2 := h.follow f g hf ha hb hg ga gb i hi hj.le
  have h3 := hf (s.coord a b (g i)) k (s.range ..).1 (by omega) hr.2
  have := h.1 _ _ (show s.d (f (s.coord a b (g i))) (f k) ≤ 100*s.δ by omega)
  have := e.tri (g i) (f (s.coord a b (g i))) (f k)
  omega

lemma Shortcut.hyp (h : s.Shortcut e) : e.hyp 260 := by
  intro a b c u
  have hp := s.hp
  obtain ⟨z,hz,hz'⟩ := s.seg a c _ (s.range a c b).1 (s.range a c b).2
  have ht := s.four a b c z
  rw [s.sym c z, s.sym b c] at ht
  have hu := s.four a u c z
  rw [s.sym c z,s.sym u c] at hu
  unfold coord at hz hz'
  have h1 := h.approx (a := a) (z := z) (b := b) (by rw [s.sym z b]; omega)
  have h2 := h.approx (a := b) (z := z) (b := c) (by rw [s.sym b c]; omega)
  have := e.tri a z c
  have := e.tri b z u
  rw [e.sym z b] at h1
  by_cases hc : s.d a z + s.d z u ≤ s.d a u + 40*s.δ
  · have := h.approx hc
    omega
  · rw [s.sym z u] at hc
    have h3 := h.approx (a := c) (z := z) (b := u) (by rw [s.sym c z,s.sym z u]; omega)
    rw [e.sym c z] at h3
    omega
end Space

namespace Road

variable (E : G → G → Prop)
inductive Walk : ℕ → G → G → Prop
  | nil (x) : Walk 0 x x
  | cons {n x y z} : E x y → Walk n y z → Walk (n+1) x z

variable {E}

omit [Group G] in
lemma Walk.join {a b c : G} {i j} (h : Walk E i a b) (k : Walk E j b c) :
    Walk E (j+i) a c := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h (ih k)

lemma Walk.dist {a b : G} {i} {m : Road G} (h : Walk E i a b)
    (he : ∀ x y, E x y → m.d x y ≤ 1) : m.d a b ≤ i := by
  induction h with
  | nil a => simp [m.zero]
  | @cons n x y z h _ ih =>
    have := m.tri x y z
    have := he _ _ h
    omega

omit [Group G] in
lemma Walk.rev {a b : G} {i} (h : Walk E i a b) (hs : ∀ x y, E x y → E y x) :
    Walk E i b a := by
  induction h with
  | nil a => exact .nil _
  | @cons n x y z h _ ih =>
    rw [Nat.add_comm]
    exact ih.join (.cons (hs _ _ h) (.nil _))

omit [Group G] in
lemma Walk.split {a b : G} {i} (h : Walk E i a b) (k : ℕ) (hk : k ≤ i) :
    ∃ c, Walk E k a c ∧ Walk E (i-k) c b := by
  induction h generalizing k with
  | nil x =>
    obtain rfl : k = 0 := by omega
    exact ⟨_,.nil _,.nil _⟩
  | @cons n x y z h hw ih =>
    cases k with
    | zero => exact ⟨_,.nil _,.cons h hw⟩
    | succ k =>
      obtain ⟨c,h1,h2⟩ := ih k (by omega)
      exact ⟨c,.cons h h1,by simpa using h2⟩

lemma paths (m : Road G) (he : ∀ x y, m.d x y ≤ 1 → E x y) (x y : G) :
    Walk E (m.d x y).toNat x y := by
  have := m.pos x y
  by_cases h : m.d x y = 0
  · rw [h,m.sep h]
    exact .nil _
  obtain ⟨z,hz,hz'⟩ := m.seg x y 1 (by omega) (by omega)
  rw [show (m.d x y).toNat = (m.d z y).toNat + 1 by omega]
  exact .cons (he _ _ hz.le) (paths m he z y)
termination_by (m.d x y).toNat
decreasing_by omega

lemma build (E : G → G → Prop) (hs : ∀ x y, E x y → E y x)
    (hl : ∀ g x y, E x y → E (g*x) (g*y))
    (hc : ∀ x y, ∃ i, Walk E i x y) :
    ∃ m : Road G, (∀ x y, E x y → m.d x y ≤ 1) ∧
      (∀ x y, m.d x y ≤ 1 → x = y ∨ E x y) := by
  classical
  let d := fun x y => (Nat.find (hc x y) : ℤ)
  have w (x y) : Walk E (d x y).toNat x y := by simpa [d] using Nat.find_spec (hc x y)
  have le {x y i} (h : Walk E i x y) : d x y ≤ i := by
    unfold d
    exact_mod_cast Nat.find_min' (hc x y) h
  have pos (x y) : 0 ≤ d x y := Int.natCast_nonneg _
  have tr (x y z) : d x z ≤ d x y + d y z := by
    have := le ((w x y).join (w y z))
    have := pos x y
    have := pos y z
    omega
  have act {n x y} (g : G) (h : Walk E n x y) : Walk E n (g*x) (g*y) := by
    induction h with
    | nil => exact .nil _
    | cons h _ ih => exact .cons (hl _ _ _ h) ih
  have left (g x y) : d (g*x) (g*y) = d x y := by
    have h := act g⁻¹ (w (g*x) (g*y))
    rw [inv_mul_cancel_left,inv_mul_cancel_left] at h
    have := le h
    have := le (act g (w x y))
    have := pos x y
    have := pos (g*x) (g*y)
    omega
  have seg (x y k) (hp : 0 ≤ k) (hk : k ≤ d x y) :
      ∃ z, d x z = k ∧ d z y = d x y - k := by
    obtain ⟨z,h1,h2⟩ := (w x y).split k.toNat (by omega)
    have := le h1
    have := le h2
    have := tr x z y
    exact ⟨z,by omega,by omega⟩
  have sep {x y} (h : d x y = 0) : x = y := by
    have h' := w x y
    rw [h,Int.toNat_zero] at h'
    cases h'
    rfl
  have sym (x y) : d x y = d y x := by
    have := le ((w x y).rev hs)
    have := le ((w y x).rev hs)
    have := pos x y
    have := pos y x
    omega
  have zero (x) : d x x = 0 := by
    have := le (Walk.nil (E := E) x)
    have := pos x x
    omega
  refine ⟨⟨d,pos,zero,@sep,sym,tr,left,seg⟩,?_,?_⟩
  · intro x y h
    exact le (Walk.cons h (.nil _))
  · intro x y h
    change d x y ≤ 1 at h
    by_cases hz : d x y = 0
    · exact Or.inl (sep hz)
    have := pos x y
    have hw := w x y
    rw [show (d x y).toNat = 0+1 by omega] at hw
    cases hw with
    | cons he ht => cases ht; exact Or.inr he

variable {B : Type} [Group B] (q : G →* B)

lemma image (m : Road G) (sur : Function.Surjective q) :
    ∃ p : Road B, (∀ x y, p.d (q x) (q y) ≤ m.d x y) ∧
      (∀ x y, ∃ z, q z = y ∧ m.d x z = p.d (q x) y) := by
  let R : B → B → Prop := fun b c => ∃ x y, q x = b ∧ q y = c ∧ m.d x y ≤ 1
  have lift {n x y} (h : Walk (fun a b => m.d a b ≤ 1) n x y) : Walk R n (q x) (q y) := by
    induction h with
    | nil => exact .nil _
    | cons he _ ih => exact .cons ⟨_,_,rfl,rfl,he⟩ ih
  have hc (x y : B) : ∃ i, Walk R i x y := by
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    exact ⟨_,lift (m.paths (fun _ _ h => h) a b)⟩
  have hs : ∀ x y, R x y → R y x := by
    rintro _ _ ⟨a,b,rfl,rfl,h⟩
    exact ⟨b,a,rfl,rfl,by rwa [m.sym]⟩
  have hl : ∀ g x y, R x y → R (g*x) (g*y) := by
    rintro g _ _ ⟨a,b,rfl,rfl,h⟩
    obtain ⟨u,rfl⟩ := sur g
    exact ⟨u*a,u*b,map_mul ..,map_mul ..,by rwa [m.left]⟩
  obtain ⟨p,hp,hp'⟩ := build R hs hl hc
  have hle (x y) : p.d (q x) (q y) ≤ m.d x y := by
    have := (lift (m.paths (fun _ _ h => h) x y)).dist hp
    have := m.pos x y
    omega
  refine ⟨p,hle,?_⟩
  have back {n a b} (h : Walk (fun x y => p.d x y ≤ 1) n a b) :
      ∀ x, q x = a → ∃ y, q y = b ∧ m.d x y ≤ n := by
    induction h with
    | nil =>
      intro x hx
      exact ⟨_,hx,by rw [m.zero]; simp⟩
    | @cons n a b c he _ ih =>
      intro x hx
      have hu : R a b := by
        rcases hp' a b he with he|he
        · subst b; exact ⟨x,x,hx,hx,by rw [m.zero]; omega⟩
        exact he
      obtain ⟨u,v,hu,hv,hd⟩ := hu
      let t := x*u⁻¹*v
      have ht : q t = b := by simp [t,hx,hu,hv]
      obtain ⟨y,hy,h⟩ := ih t ht
      have hz := m.left (x*u⁻¹) u v
      rw [inv_mul_cancel_right] at hz
      have h1 : m.d x t ≤ 1 := hz.le.trans hd
      exact ⟨y,hy,by have := m.tri x t y; omega⟩
  intro x b
  obtain ⟨y,hy,h⟩ := back (p.paths (fun _ _ h => h) (q x) b) x rfl
  have hh := hle x y
  rw [hy] at hh
  have := p.pos (q x) b
  exact ⟨y,hy,by omega⟩

end Road

lemma imin {α : Type} (f : α → ℤ) (s : Set α) (hs : s.Nonempty)
    (hf : ∀ a, 0 ≤ f a) : ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  obtain ⟨a,ha⟩ := hs
  have he : ∃ n : ℕ, ∃ b ∈ s, (f b).toNat = n := ⟨_,a,ha,rfl⟩
  obtain ⟨b,hb,hbn⟩ := Nat.find_spec he
  refine ⟨b,hb,fun c hc => ?_⟩
  have := Nat.find_min' he ⟨c,hc,rfl⟩
  have := hf c
  omega

namespace Space
variable (s : Space G)

def closest (A : Set G) (x p : G) := p ∈ A ∧ ∀ a ∈ A, s.d x p ≤ s.d x a
def convex (A : Set G) := ∀ x ∈ A, ∀ y ∈ A, ∀ z,
    s.d x z + s.d z y ≤ s.d x y + 4*s.δ → ∃ w ∈ A, s.d z w ≤ 10*s.δ

lemma gate {A : Set G} (hc : s.convex A) {x p a} (h : s.closest A x p) (ha : a ∈ A) :
    s.d x p + s.d p a ≤ s.d x a + 25*s.δ := by
  have hp := s.hp
  by_contra! hn
  have := s.tri x p a
  have ht := s.tri x a p
  rw [s.sym a p] at ht
  obtain ⟨z,hz,hz'⟩ := s.seg p a (12*s.δ) (by omega) (by omega)
  obtain ⟨w,hw,hzw⟩ := hc p h.1 a ha z (by omega)
  have hg := s.four p x a z
  rw [s.sym p x,s.sym a z] at hg
  have := s.tri x z w
  have := h.2 w hw
  omega

lemma link {A : Set G} (hc : s.convex A) {x p y q}
    (h : s.closest A x p) (k : s.closest A y q) (hd : 30*s.δ < s.d p q) :
    s.d x p + s.d p y ≤ s.d x y + 26*s.δ ∧
    s.d x p + s.d p q + s.d y q ≤ s.d x y + 51*s.δ := by
  have hp := s.hp
  have h1 := s.gate hc h k.1
  have h2 := s.gate hc k h.1
  rw [s.sym q p, s.sym y p] at h2
  have hf := s.four x y q p
  rw [s.sym q p,s.sym y p] at hf
  constructor <;> omega

end Space

structure Axes (G I : Type) [Group G] [MulAction G I] (s : Space G) where
  S : I → Set G
  R : I → Subgroup G
  pt : ∀ A, (S A).Nonempty
  act : ∀ g A x, g*x ∈ S (g • A) ↔ x ∈ S A
  conj : ∀ g A x, g*x*g⁻¹ ∈ R (g • A) ↔ x ∈ R A
  fix : ∀ A r, r ∈ R A → r • A = A
  cv : ∀ A, s.convex (S A)
  sep : ∀ {A B}, A ≠ B → ∀ {x y p q}, x ∈ S B → y ∈ S B →
    s.closest (S A) x p → s.closest (S A) y q → s.d p q ≤ 1000*s.δ
  compact : ∃ M, ∀ A, ∀ x ∈ S A, ∀ y ∈ S A, ∃ r ∈ R A, s.d x (r*y) ≤ M
  L : ℤ
  big : 100000000*s.δ ≤ L
  jump : ∀ A r, r ∈ R A → r ≠ 1 → ∀ p ∈ S A, L ≤ s.d p (r*p)

namespace Axes
variable {s : Space G} (u : Axes G I s)

noncomputable def origin (A : I) : G := Classical.choose (imin (s.d 1) (u.S A) (u.pt A) (s.pos 1))
noncomputable def p (A : I) (x : G) := x * u.origin (x⁻¹ • A)

lemma pc (A : I) (x : G) : s.closest (u.S A) x (u.p A x) := by
  have ho : s.closest (u.S (x⁻¹ • A)) 1 (u.origin (x⁻¹ • A)) :=
    Classical.choose_spec (imin (s.d 1) _ (u.pt _) (s.pos 1))
  constructor
  · simpa [p] using (u.act x _ _).mpr ho.1
  · intro y hy
    have h := ho.2 (x⁻¹*y) (by simpa using (u.act x⁻¹ A y).mpr hy)
    rw [← s.left x, ← s.left x 1 (x⁻¹*y), mul_one,mul_inv_cancel_left] at h
    exact h

lemma eqv (g : G) (A : I) (x : G) : u.p (g • A) (g*x) = g*u.p A x := by
  simp [p,mul_smul,mul_assoc]

lemma closer {A B : I} (hne : A ≠ B) {x b : G} (hb : b ∈ u.S B)
    (hd : 10000*s.δ < s.d (u.p A x) (u.p A b)) :
    s.d x (u.p A x) < s.d x (u.p B x) := by
  have := s.hp
  have := u.sep hne hb (u.pc B x).1 (u.pc A b) (u.pc A _)
  have := s.tri (u.p A x) (u.p A (u.p B x)) (u.p A b)
  rw [s.sym (u.p A (u.p B x))] at this
  have := (s.link (u.cv A) (u.pc A x) (u.pc A (u.p B x)) (by omega)).2
  have := s.pos (u.p B x) (u.p A (u.p B x))
  omega

noncomputable def walls : Walls G I where
  C := 10000*s.δ
  L := u.L
  pos := by have := s.hp; omega
  big := by have := u.big; have := s.hp; omega
  S := u.S
  R := u.R
  D := fun A x y => s.d (u.p A x) (u.p A y)
  rank := fun A => (s.d 1 (u.p A 1)).toNat
  pt := u.pt
  act := u.act
  conj := u.conj
  fix := u.fix
  equi := by intro g A x y; rw [u.eqv,u.eqv,s.left]
  sym := fun _ _ _ => s.sym ..
  zero := fun _ _ => s.zero _
  tri := fun _ _ _ _ => s.tri ..
  jump := by
    intro A r hr hn
    have h := u.eqv r A 1
    rw [u.fix A _ hr,mul_one] at h
    rw [h]
    exact u.jump _ _ hr hn _ (u.pc A 1).1
  narrow := by
    intro A B h x y hx hy
    have := u.sep h hx hy (u.pc A x) (u.pc A y)
    have := s.hp
    omega
  turn := by
    intro A B h x a b ha hb hd
    exact le_of_not_gt fun hu => (u.closer h hb hd).not_ge (u.closer h.symm ha hu).le
  closer := by
    intro A B h b hb hd
    have := u.closer h hb hd
    have := s.pos 1 (u.p A 1)
    omega

def edge (x y : G) := s.d x y ≤ 100*s.δ ∨ ∃ A, x ∈ u.S A ∧ y ∈ u.S A

lemma electrify : ∃ e : Road G, ∀ x y, e.d x y ≤ 1 ↔ u.edge x y := by
  have h0 := s.hp
  have hs (x y) : u.edge x y → u.edge y x := by
    rintro (h|⟨A,h,k⟩)
    · exact Or.inl (by rwa [s.sym])
    exact Or.inr ⟨_,k,h⟩
  have hl (g x y) : u.edge x y → u.edge (g*x) (g*y) := by
    rintro (h|⟨A,h,k⟩)
    · exact Or.inl (by rwa [s.left])
    exact Or.inr ⟨g • A,(u.act ..).mpr h,(u.act ..).mpr k⟩
  obtain ⟨e,h,k⟩ := Road.build u.edge hs hl
    (fun x y => ⟨_,s.toRoad.paths (fun _ _ h => Or.inl (by omega)) x y⟩)
  refine ⟨e,fun x y => ⟨fun he => ?_,h x y⟩⟩
  rcases k x y he with rfl|hy
  · exact Or.inl (by rw [s.zero]; omega)
  exact hy

variable {u} {e : Road G}
lemma shortcut (he : ∀ x y, e.d x y ≤ 1 ↔ u.edge x y) : s.Shortcut e := by
  refine ⟨fun x y h => (he ..).mpr (.inl h),?_⟩
  intro x y z h hd
  have := s.hp
  rcases (he ..).mp h with h|⟨A,h,k⟩
  · have := s.pos z y
    by_cases ht : s.d x z ≤ 100*s.δ
    · exact ((he ..).mpr (.inl ht)).trans (by decide)
    have hu := (he z y).mpr (.inl (by omega))
    rw [e.sym] at hu
    have := (he x y).mpr (.inl h)
    have := e.tri x y z
    omega
  obtain ⟨v,hv,hh⟩ := u.cv A x h y k z hd
  have := (he x v).mpr (.inr ⟨A,h,hv⟩)
  have := (he v z).mpr (.inl (by rw [s.sym]; omega))
  have := e.tri x v z
  omega

lemma bend (he : ∀ x y, e.d x y ≤ 1 ↔ u.edge x y)
    (A : I) (r : G) (hr : r ∈ u.R A) (x y : G)
    (hd : 2000000*s.δ < s.d (u.p A x) (u.p A y)) : e.d x (r*y) ≤ e.d x y := by
  have hp := s.hp
  have ha := shortcut he
  have left (a b : G) (hh : 30*s.δ < s.d (u.p A a) (u.p A b)) :
      e.d a (u.p A a) ≤ e.d a b + 130 := by
    have hh' := (s.link (u.cv A) (u.pc A a) (u.pc A b) hh).1
    have := ha.approx (a := a) (b := b) (z := u.p A a) (by omega)
    have := e.pos (u.p A a) b
    omega
  by_contra! hn
  obtain ⟨f,hx,hy,hf⟩ := e.geod x y
  have heq (i : ℤ) (hi : 0 ≤ i) (hj : i ≤ e.d x y) :
      e.d x (f i) = i ∧ e.d y (f i) = e.d x y - i := by
    have h1 := hf 0 i le_rfl hi hj
    have h2 := hf i _ hi hj le_rfl
    rw [hx,sub_zero] at h1
    rw [hy,e.sym] at h2
    exact ⟨h1,h2⟩
  have step (i : ℤ) (hi : 0 ≤ i) (hj : i < e.d x y) :
      s.d (u.p A (f i)) (u.p A (f (i+1))) ≤ 1000*s.δ := by
    have h1 := hf i (i+1) hi (by omega) (by omega)
    rcases (he (f i) (f (i+1))).mp (by omega) with h|⟨B,h,k⟩
    · by_contra! hu
      have := (s.link (u.cv A) (u.pc A (f i)) (u.pc A (f (i+1))) (by omega)).2
      have := s.pos (f i) (u.p A (f i))
      have := s.pos (f (i+1)) (u.p A (f (i+1)))
      omega
    by_cases hab : A = B
    · subst B
      have hv := (u.act r A _).mpr k
      rw [u.fix A r hr] at hv
      have := (he _ _).mpr (Or.inr ⟨A,h,hv⟩)
      have := (heq i hi hj.le).1
      have := (heq (i+1) (by omega) (by omega)).2
      have ht := e.tri x (f i) (r*y)
      have hu := e.tri (f i) (r*f (i+1)) (r*y)
      rw [e.left,e.sym (f (i+1)) y] at hu
      omega
    exact u.sep hab h k (u.pc ..) (u.pc ..)
  have hn' := e.pos x y
  have hl := left x y (by omega)
  have hyx := left y x (by rw [s.sym]; omega)
  rw [e.sym y x] at hyx
  let l := max 0 (e.d x (u.p A x) - 131)
  let t := min (e.d x y) (e.d x y - e.d y (u.p A y) + 131)
  have hl' : 0 ≤ l ∧ l ≤ e.d x y := by unfold l; omega
  have ht' : 0 ≤ t ∧ t ≤ e.d x y := by unfold t; omega
  have ht : t ≤ l+263 := by
    have := (he _ _).mpr (Or.inr ⟨A,(u.pc A x).1,(u.pc A y).1⟩)
    have h1 := e.tri x (u.p A x) y
    have h2 := e.tri (u.p A x) (u.p A y) y
    rw [e.sym (u.p A y) y] at h2
    unfold l t
    omega
  have hmin := heq l hl'.1 hl'.2
  have hxl : s.d (u.p A x) (u.p A (f l)) ≤ 30*s.δ := by
    by_cases h0 : l = 0
    · rw [h0,hx,s.zero]; omega
    by_contra! hu
    have := left _ _ hu
    unfold l at *
    omega
  have hyr : s.d (u.p A y) (u.p A (f (max l t))) ≤ 30*s.δ := by
    have hr' := heq (max l t) (by omega) (by omega)
    by_cases h0 : max l t = e.d x y
    · rw [h0,hy,s.zero]; omega
    by_contra! hu
    have := left _ _ hu
    unfold t at *
    omega
  have grow (n : ℕ) (hn : l + n ≤ e.d x y) :
      s.d (u.p A (f l)) (u.p A (f (l+n))) ≤ n * (1000*s.δ) := by
    induction n with
    | zero => simp [s.zero]
    | succ n ih =>
      have := ih (by omega)
      have := step (l+n) (by omega) (by omega)
      have := s.tri (u.p A (f l)) (u.p A (f (l+n))) (u.p A (f (l+n+1)))
      rw [Nat.cast_succ,← add_assoc,add_mul,one_mul]
      omega
  have hg := grow (max l t-l).toNat (by omega)
  rw [show l + ((max l t-l).toNat : ℤ) = max l t by omega] at hg
  have := mul_le_mul_of_nonneg_right (by omega : ((max l t-l).toNat : ℤ) ≤ 263)
    (by omega : 0 ≤ 1000*s.δ)
  have := s.tri (u.p A x) (u.p A (f l)) (u.p A y)
  have hz := s.tri (u.p A (f l)) (u.p A (f (max l t))) (u.p A y)
  rw [s.sym] at hyr
  omega

variable (u)
lemma quotient : Nonempty (Space (G ⧸ u.walls.ker)) := by
  let q := QuotientGroup.mk' u.walls.ker
  have sur := QuotientGroup.mk'_surjective u.walls.ker
  obtain ⟨e,he⟩ := u.electrify
  obtain ⟨m,hm,lift⟩ := Road.image q e sur
  have hq (x : G) (hx : x ∈ u.walls.ker) : q x = 1 := QuotientGroup.eq_one_iff .. |>.mpr hx
  have hyp : m.hyp 260 := by
    have hh {k : G} := u.walls.quad (k := k) e q m (shortcut he).hyp (fun A r hr x y h =>
      bend he A r hr x y (by change 200 * (10000*s.δ) < s.d (u.p A x) (u.p A y) at h; omega)) hq hm
    suffices ∀ a b c, m.d 1 b + m.d a c ≤
        max (m.d 1 a + m.d b c) (m.d a b + m.d 1 c) + 260 by
      intro a b c d
      have h := this (a⁻¹*b) (a⁻¹*c) (a⁻¹*d)
      simp only [m.left] at h
      rw [← m.move a 1,← m.move a 1,← m.move a 1,mul_one] at h
      simpa [add_comm] using h
    intro a b c
    obtain ⟨x,hx,ex⟩ := lift 1 a
    obtain ⟨y,hy,ey⟩ := lift x b
    obtain ⟨z,hz,ez⟩ := lift y c
    obtain ⟨k,hk,ek⟩ := lift z 1
    have hk' : k ∈ u.walls.ker := (QuotientGroup.eq_one_iff ..).mp hk
    have h := hh hk' x y z
    rw [hx,hy,hz,ex,ey,ez,ek,map_one,hx,hy,hz,m.sym c 1] at h
    exact h
  refine ⟨⟨m,260,by decide,hyp,m.proper_of_finite ?_⟩⟩
  obtain ⟨M,hM⟩ := u.compact
  apply ((s.fin (max (100*s.δ) M)).image q).subset
  intro a ha
  obtain ⟨x,hx,hd⟩ := lift 1 a
  rw [map_one] at hd
  rcases (he 1 x).mp (hd.le.trans ha) with h|⟨A,h,k⟩
  · exact ⟨x,le_max_of_le_left h,hx⟩
  obtain ⟨r,hr,hh⟩ := hM A 1 h x k
  exact ⟨r*x,le_max_of_le_right hh,by rw [map_mul,hq r (u.walls.sub hr),one_mul,hx]⟩
end Axes

def FreeOfTorsion (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1

namespace Space
variable (s : Space G)
lemma growth {g : G} (hm : ∀ x, s.d 1 g ≤ s.d x (g*x)) (n : ℕ) :
    s.d 1 (g^n) + s.d 1 g ≤ s.d 1 (g^(n+1)) + 20*s.δ := by
  have hp := s.hp
  have hi (a b : G) : s.d (a*b) a = s.d 1 b := by
    rw [s.sym,← s.left a 1 b,mul_one]
  by_cases h : s.d 1 g ≤ 10*s.δ
  · have ht := s.tri 1 (g^(n+1)) (g^n)
    rw [pow_succ,hi] at ht
    rw [pow_succ]
    omega
  obtain ⟨z,hz,hz'⟩ := s.seg 1 g (2*s.δ) (by omega) (by omega)
  have hf := s.four z 1 (g*z) g
  rw [s.sym z 1,hi] at hf
  have := hm z
  have hv : 2*s.d 1 g ≤ s.d 1 (g*g) + 2*s.δ := by
    have hg := s.four 1 g (g*z) (g*g)
    rw [s.left,s.sym g (g*z),hi,s.sym g (g*g),hi] at hg
    omega
  suffices ∀ k : ℕ, s.d 1 (g^k) + s.d 1 g ≤ s.d 1 (g^(k+1)) + 3*s.δ by
    have := this n
    omega
  intro k
  induction k with
  | zero => simp only [Nat.zero_add,pow_zero,pow_one,s.zero]; omega
  | succ k ih =>
    have ht := s.four 1 (g^k) (g^(k+1)) (g^(k+2))
    have h2 : s.d (g^k) (g^(k+2)) = s.d 1 (g*g) := by
      rw [pow_add,pow_two,s.sym,hi]
    have h3 : s.d (g^(k+1)) (g^(k+2)) = s.d 1 g := by
      rw [pow_succ _ (k+1),s.sym,hi]
    have h4 : s.d (g^k) (g^(k+1)) = s.d 1 g := by rw [pow_succ,s.sym,hi]
    rw [h2,h3,h4] at ht
    change s.d 1 (g^(k+1)) + s.d 1 g ≤ s.d 1 (g^(k+2)) + 3*s.δ
    omega

lemma shift (x y g : G) :
    s.d x (g*x) + s.d 1 y ≤ s.d 1 x + s.d x y +
      max (s.d 1 g) (s.d y (g*y)) + s.δ := by
  have h := s.four 1 x y (g*x)
  rw [s.sym x (g*x)] at h
  have hu := s.tri y (g*y) (g*x)
  rw [s.left,s.sym y x] at hu
  have hv := s.tri 1 g (g*x)
  have hw : s.d g (g*x) = s.d 1 x := by rw [← s.left g 1 x,mul_one]
  rw [hw] at hv
  rw [s.sym x (g*x)]
  omega
end Space

namespace Axes
variable {s : Space G} (u : Axes G I s)

lemma protect {x} (h : x ∈ u.walls.ker) (hne : x ≠ 1) : 90000000*s.δ ≤ s.d 1 x := by
  obtain ⟨A,ha⟩ := Walls.large h hne
  change u.L - 110*(10000*s.δ) ≤ s.d (u.p A 1) (u.p A x) at ha
  have := u.big
  have := s.hp
  have := (s.link (u.cv A) (u.pc A 1) (u.pc A x) (by omega)).2
  have := s.pos 1 (u.p A 1)
  have := s.pos x (u.p A x)
  omega

lemma torsion (tf : FreeOfTorsion G) (full : ∀ g A, g • A = A → g ∈ u.R A)
    (wrap : ∀ A, ∀ x ∈ u.S A, ∀ y ∈ u.S A, ∃ r ∈ u.R A, 5*s.d x (r*y) ≤ 3*u.L) :
    FreeOfTorsion (G ⧸ u.walls.ker) := by
  let q := QuotientGroup.mk' u.walls.ker
  intro b n hn hb
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective u.walls.ker b
  let T : Set G := {g | ∃ v, q g = v⁻¹*b*v}
  have ht : T.Nonempty := ⟨a,1,by simpa [q] using ha⟩
  obtain ⟨g,⟨v,hv⟩,hg⟩ := imin (s.d 1) T ht (s.pos 1)
  have qb : q (g^n) = 1 := by
    rw [map_pow,hv,show v⁻¹*b*v = v⁻¹*b*(v⁻¹)⁻¹ by simp,conj_pow,hb]
    simp
  by_cases he : g^n = 1
  · have := tf _ _ hn he
    rw [this,map_one] at hv
    simpa [mul_assoc] using congrArg (fun x => v*x*v⁻¹) hv.symm
  have hk : g^n ∈ u.walls.ker := (QuotientGroup.eq_one_iff ..).mp qb
  obtain ⟨A,hA⟩ := Walls.large hk he
  let y := g^n
  let P := u.p A 1
  let Q := u.p A y
  change u.L - 110*(10000*s.δ) ≤ s.d P Q at hA
  have hp := s.hp
  have hl := u.big
  have hm (x r : G) (hr : r ∈ u.walls.ker) : s.d 1 g ≤ s.d x (r*(g*x)) := by
    have hq : q r = 1 := (QuotientGroup.eq_one_iff ..).mpr hr
    have hh := hg (x⁻¹*(r*(g*x))) ⟨v*q x,by simp [hq,hv,mul_assoc]⟩
    rwa [← s.left x 1 (x⁻¹*(r*(g*x))),mul_one,mul_inv_cancel_left] at hh
  have hmin (x : G) : s.d 1 g ≤ s.d x (g*x) := by simpa using hm x 1 (Subgroup.one_mem _)
  have hP : s.closest (u.S A) 1 P := u.pc ..
  have hQ : s.closest (u.S A) y Q := u.pc ..
  have ht := (s.link (u.cv A) hP hQ (by omega)).2
  have hy : s.d y (g*y) = s.d 1 g := by
    have hh : g*y = y*g := (pow_succ' g n).symm.trans (pow_succ g n)
    rw [hh,← s.left y 1 g,mul_one]
  have hgP : s.d P (g*P) ≤ s.d 1 g + 52*s.δ := by
    have hh := s.shift P y g
    rw [hy] at hh
    have hu := s.tri P Q y
    rw [s.sym Q y] at hu
    omega
  have hgQ : s.d Q (g*Q) ≤ s.d 1 g + 52*s.δ := by
    have hh := s.shift Q y g
    rw [hy,s.sym Q y] at hh
    have := s.tri 1 P Q
    omega
  let U := u.p A (g*P)
  let V := u.p A (g*Q)
  have hU : s.closest (u.S A) (g*P) U := u.pc ..
  have hV : s.closest (u.S A) (g*Q) V := u.pc ..
  have h1 : 5*s.d P U ≤ 3*u.L + 400*s.δ := by
    obtain ⟨r,hr,hr'⟩ := wrap A P hP.1 U hU.1
    have := hm P r (u.walls.sub hr)
    have hu := s.gate (u.cv A) hU hP.1
    rw [s.sym U P,s.sym (g*P) P] at hu
    have hv' := s.tri P (r*U) (r*(g*P))
    rw [s.left,s.sym U] at hv'
    omega
  have h2 : s.d P Q ≤ s.d P V + 200*s.δ := by
    have h1' : s.d 1 y + s.d 1 g ≤ s.d 1 (g*y) + 20*s.δ := by
      unfold y
      rw [← pow_succ']
      exact s.growth hmin _
    have h2' := s.tri 1 (g*Q) (g*y)
    rw [s.left,s.sym Q y] at h2'
    have := s.tri 1 P (g*Q)
    have h3 := s.tri P V (g*Q)
    rw [s.sym V] at h3
    have h4 := hV.2 _ hQ.1
    rw [s.sym (g*Q) Q] at h4
    omega
  by_cases hfix : g • A = A
  · have hh : q g = 1 := (QuotientGroup.eq_one_iff ..).mpr (u.walls.sub (full _ _ hfix))
    rw [hh] at hv
    simpa [mul_assoc] using congrArg (fun x => v*x*v⁻¹) hv.symm
  have hh : s.d U V ≤ 1000*s.δ := u.sep (Ne.symm hfix) ((u.act g A _).mpr hP.1)
    ((u.act g A _).mpr hQ.1) hU hV
  have := s.tri P U V
  omega
end Axes

lemma FreeOfTorsion.inj {a : G} (tf : FreeOfTorsion G) (ha : a ≠ 1) :
    Function.Injective (fun i : ℕ => a^i) := by
  apply injective_pow_iff_not_isOfFinOrder.mpr
  intro he
  exact (ha (tf _ _ (orderOf_pos_iff.mpr he) (pow_orderOf_eq_one a)))

namespace Space
variable (s : Space G)

def base (z : G) : Space G where
  d x y := s.d (x*z) (y*z)
  pos _ _ := s.pos ..
  zero _ := s.zero _
  sep h := mul_right_cancel (s.sep h)
  sym _ _ := s.sym ..
  tri _ _ _ := s.tri ..
  left g x y := by simp only [mul_assoc,s.left]
  seg x y k hk hk' := by
    obtain ⟨v,hv,hw⟩ := s.seg _ _ k hk hk'
    exact ⟨v*z⁻¹,by simpa using hv,by simpa using hw⟩
  δ := s.δ
  hp := s.hp
  four _ _ _ _ := s.four ..
  fin := by
    intro r
    apply ((s.fin r).image (fun x => z*x*z⁻¹)).subset
    intro x hx
    change s.d (1*z) (x*z) ≤ r at hx
    refine ⟨z⁻¹*(x*z),?_,by simp⟩
    change s.d 1 (z⁻¹*(x*z)) ≤ r
    rw [← s.left z 1,mul_one,mul_inv_cancel_left]; simpa using hx

def fast (a : G) := 1000*s.δ < s.d 1 a ∧ 2*s.d 1 a ≤ s.d 1 (a*a) + 20*s.δ

lemma parallel {t u z : G} (hc : t*u = u*t)
    (ht : 10000*s.δ < s.d 1 t) (hu : s.d 1 u ≤ s.d 1 t)
    (hz : s.d 1 z = s.d 1 t / 2) (hz' : s.d z t = s.d 1 t - s.d 1 z)
    (hh : s.d 1 t ≤ s.d z (u*z)) : s.fast u := by
  have hp := s.hp
  have he : s.d t (u*t) = s.d 1 u := by rw [← hc,← s.left t 1 u,mul_one]
  have he' : s.d u (u*t) = s.d 1 t := by rw [← s.left u 1 t,mul_one]
  have hu' : s.d u (u*z) = s.d 1 z := by rw [← s.left u 1 z,mul_one]
  have h1 := s.four 1 z t (u*z)
  rw [s.sym t (u*z)] at h1
  have h2 := s.four u 1 (u*t) (u*z)
  rw [he',s.sym u 1,s.left,hu',s.sym t z] at h2
  have h3 := s.four u t (u*t) (u*z)
  rw [he',s.left,hu',he,s.sym t z,s.sym t (u*z)] at h3
  have h4 : s.d u t + s.d 1 (u*t) ≤ 2*s.d 1 t + s.δ := by
    have h := s.four 1 u (u*t) t
    rw [s.sym (u*t) t,he,he'] at h
    omega
  have h5 := s.tri u 1 t
  rw [s.sym u 1] at h5
  have h6 := s.tri 1 u (u*t)
  rw [he'] at h6
  have h7 := s.four u 1 t u⁻¹
  have h8 := s.four u⁻¹ 1 t u
  have hu1 : s.d 1 u⁻¹ = s.d 1 u := by rw [← s.left u 1 u⁻¹,mul_one,mul_inv_cancel,s.sym]
  have hu2 : s.d u u⁻¹ = s.d 1 (u*u) := by rw [← s.left u u u⁻¹,mul_inv_cancel,s.sym]
  have ht1 : s.d t u⁻¹ = s.d 1 (u*t) := by rw [← s.left u t u⁻¹,mul_inv_cancel,s.sym]
  rw [hu1,hu2,ht1,s.sym u 1] at h7
  rw [s.sym u⁻¹ t,ht1,s.sym u⁻¹ 1,hu1,s.sym t u,s.sym u⁻¹ u,hu2] at h8
  unfold fast
  constructor <;> omega

include s in
lemma axial (tf : FreeOfTorsion G) {a : G} (ha : a ≠ 1) :
    ∃ (s' : Space G) (n : ℕ), s'.fast (a^n) := by
  classical
  let B := {x | s.d 1 x ≤ 10000*s.δ}
  let : Fintype B := (s.fin _).fintype
  let J := Fin (Fintype.card B + 1)
  let D := fun (x : G) (i : J) => s.d x (a^i.val*x)
  have mx (x : G) : ∃ i : J, ∀ j, D x j ≤ D x i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (D x) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose f hf using mx
  obtain ⟨x,_,hx⟩ := imin (fun x => D x (f x)) Set.univ Set.univ_nonempty (fun _ => s.pos ..)
  have hb : 10000*s.δ < D x (f x) := by
    by_contra! h
    have hmem (i : J) : x⁻¹*(a^i.val*x) ∈ B := by
      change s.d 1 _ ≤ _
      rw [← s.left x,mul_one,mul_inv_cancel_left]
      exact (hf x i).trans h
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : J => (⟨_,hmem i⟩ : B)) (by simp [J])
    exact hij (Fin.ext (tf.inj ha (mul_right_cancel (mul_left_cancel (congrArg Subtype.val he)))))
  let t := a^(f x).val
  have ht : (s.base x).d 1 t = D x (f x) := by simp [base,t,D]
  obtain ⟨z,hz,hz'⟩ := (s.base x).seg 1 t ((s.base x).d 1 t/2)
    (by have := s.hp; omega) (by have := s.hp; omega)
  let i := f (z*x)
  refine ⟨s.base x,i.val,(s.base x).parallel (t := t) (z := z)
    (pow_mul_comm _ _ _) (by rw [ht]; exact hb) ?_ hz (by rw [hz]; exact hz') ?_⟩
  · rw [ht]
    simpa [base,D] using hf x i
  · rw [ht]
    simpa [base,D,i,mul_assoc] using hx (z*x) (Set.mem_univ _)
end Space

namespace Space
variable (s : Space G)
def enlarge (K : ℤ) (h : s.δ ≤ K) : Space G where
  toRoad := s.toRoad
  δ := K
  hp := s.hp.trans_le h
  four a b c d := (s.four a b c d).trans (by omega)
  fin := s.fin

/-- 相邻两步的抵消量一致有界的折线。 -/
structure Rail (p : ℤ → G) (B E : ℤ) : Prop where
  low : s.δ ≤ E
  high : 30*E ≤ B
  step : ∀ i, B ≤ s.d (p i) (p (i+1)) ∧ s.d (p i) (p (i+1)) ≤ 2*B
  turn : ∀ i, s.d (p i) (p (i+1)) + s.d (p (i+1)) (p (i+2)) ≤ s.d (p i) (p (i+2)) + E

namespace Rail
variable {s : Space G} {p : ℤ → G} {B E : ℤ} (h : s.Rail p B E)
include h

lemma start {i j : ℤ} (hij : i < j) :
    s.d (p i) (p (i+1)) + s.d (p (i+1)) (p j) ≤ s.d (p i) (p j) + E + s.δ := by
  have := h.low
  have := h.high
  have := s.hp
  by_cases he : j = i+1
  · subst j; rw [s.zero]; omega
  have ih := start (i := i+1) (j := j) (by omega)
  rw [show i+1+1 = i+2 by omega] at ih
  have := (h.step (i+1)).1
  rw [show i+1+1 = i+2 by omega] at this
  have := h.turn i
  have := s.four (p i) (p (i+1)) (p (i+2)) (p j)
  omega
termination_by (j-i).toNat
decreasing_by omega

lemma reverse : s.Rail (fun i => p (-i)) B E := by
  refine ⟨h.low,h.high,?_,?_⟩
  · intro i
    rw [s.sym]
    simpa [show -(i+1)+1 = -i by omega] using h.step (-(i+1))
  intro i
  rw [s.sym (p (-i)) _,s.sym (p (-(i+1))) (p (-(i+2))),s.sym (p (-i)),add_comm]
  simpa only [show -(i+2)+1 = -(i+1) by omega,show -(i+2)+2 = -i by omega] using h.turn (-(i+2))

lemma stop {i j : ℤ} (hij : i < j) :
    s.d (p i) (p (j-1)) + s.d (p (j-1)) (p j) ≤ s.d (p i) (p j) + E + s.δ := by
  have hh := h.reverse.start (i := -j) (j := -i) (by omega)
  rw [neg_neg,neg_neg,show -(-j+1) = j-1 by omega, s.sym (p j) _,s.sym _ (p i),
    s.sym (p j) (p i),add_comm] at hh
  exact hh

lemma line {i j k : ℤ} (hi : i ≤ j) (hk : j ≤ k) :
    s.d (p i) (p j) + s.d (p j) (p k) ≤ s.d (p i) (p k) + 5*E := by
  have := h.low
  have := h.high
  have := s.hp
  rcases hi.eq_or_lt with rfl|hi
  · rw [s.zero]; omega
  rcases hk.eq_or_lt with rfl|hk
  · rw [s.zero]; omega
  have hh := h.stop (show i < j+1 by omega)
  rw [add_sub_cancel_right] at hh
  have := h.start hk
  have := (h.step j).1
  have := s.four (p i) (p j) (p (j+1)) (p k)
  omega

lemma lower {i j : ℤ} (hi : i ≤ j) :
    (j-i)*(B-2*E) ≤ s.d (p i) (p j) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [sub_self,zero_mul,s.zero]
  have ih := lower (show i+1 ≤ j by omega)
  rw [show j-(i+1) = j-i-1 by omega,sub_mul,one_mul] at ih
  have := h.start hi
  have := h.low
  have := (h.step i).1
  omega
termination_by (j-i).toNat
decreasing_by omega

lemma upper {i j : ℤ} (hi : i ≤ j) :
    s.d (p i) (p j) ≤ (j-i)*(2*B) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [sub_self,zero_mul,s.zero]
  have ih := upper (show i+1 ≤ j by omega)
  rw [show j-(i+1) = j-i-1 by omega,sub_mul,one_mul] at ih
  have := s.tri (p i) (p (i+1)) (p j)
  have := (h.step i).2
  omega
termination_by (j-i).toNat
decreasing_by omega
end Rail
end Space

namespace Space
variable {s : Space G} {p : ℤ → G} {B E : ℤ}

lemma Rail.translate (h : s.Rail p B E) (g : G) : s.Rail (fun i => g*p i) B E := by
  refine ⟨h.low,h.high,fun i => ?_,fun i => ?_⟩
  · simp only [s.left]; exact h.step i
  · simp only [s.left]; exact h.turn i

lemma Rail.size (h : s.Rail p B E) : s.δ ≤ B := by
  have := h.low
  have := h.high
  have := s.hp
  omega

lemma Rail.cv (h : s.Rail p B E) : (s.enlarge B h.size).convex (Set.range p) := by
  have hp := s.hp
  have := h.low
  have := h.high
  suffices ∀ i j, i ≤ j → ∀ z, s.d (p i) z + s.d z (p j) ≤ s.d (p i) (p j) + 4*B →
      ∃ w ∈ Set.range p, s.d z w ≤ 10*B by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ z hz
    rcases le_total i j with hij|hij
    · exact this _ _ hij _ hz
    exact this _ _ hij _ (by rw [s.sym (p j),s.sym z (p i),s.sym (p j) (p i),add_comm]; exact hz)
  intro i j hij z hz
  by_cases he : s.d (p i) (p j) ≤ s.d (p i) z
  · exact ⟨_,⟨j,rfl⟩,by omega⟩
  have hi : ¬s.d (p i) z < s.d (p i) (p i) := by rw [s.zero]; exact (s.pos ..).not_gt
  obtain ⟨k,hk,hk',h1,h2⟩ := cross (P := fun k => s.d (p i) z < s.d (p i) (p k)) hij hi
    (lt_of_not_ge he)
  have := h.line hk hk'.le
  have := (h.step k).2
  have := s.tri (p i) (p k) (p (k+1))
  have hg := s.four (p i) z (p j) (p k)
  rw [s.sym (p j) (p k)] at hg
  exact ⟨_,⟨k,rfl⟩,by omega⟩

lemma thick {A : Set G} (hc : s.convex A) {x y z} (hx : x ∈ A) (hy : y ∈ A)
    {r} (hr : s.d x z + s.d z y ≤ s.d x y + r) :
    ∃ w ∈ A, 2*s.d z w ≤ r + 50*s.δ := by
  obtain ⟨w,hw,h⟩ := imin (s.d z) A ⟨x,hx⟩ (s.pos z)
  have h1 := s.gate hc ⟨hw,h⟩ hx
  have h2 := s.gate hc ⟨hw,h⟩ hy
  have := s.tri x w y
  rw [s.sym z x,s.sym w x] at h1
  exact ⟨w,hw,by omega⟩

def axis (a g : G) : Set G := Set.range (fun n : ℤ => g*a^n)

lemma fast.rail {a : G} (h : s.fast a) (g : G) :
    s.Rail (fun i : ℤ => g*a^i) (s.d 1 a) (20*s.δ) := by
  apply Rail.translate
  have := h.1
  have := s.hp
  have hh (i j : ℤ) : s.d (a^i) (a^(i+j)) = s.d 1 (a^j) := by
    rw [zpow_add,← s.left (a^i) 1 (a^j),mul_one]
  refine ⟨by omega,by omega,fun i => ?_,fun i => ?_⟩
  · rw [hh,zpow_one]; omega
  · rw [show i+2 = i+1+1 by omega,hh (i+1),hh i,add_assoc,hh i,zpow_one]
    simpa [sq,two_mul] using h.2

lemma fast.ne {a : G} (h : s.fast a) : a ≠ 1 := by
  have h0 := h.1
  have := s.hp
  intro he
  rw [he,s.zero] at h0
  omega

lemma fast.far {a : G} (h : s.fast a) (n : ℤ) : |n| ≤ s.d 1 (a^n) := by
  have hr := h.rail 1
  have := h.1
  have := s.hp
  rcases le_total 0 n with hn|hn
  · have hh := hr.lower hn
    simp only [sub_zero,one_mul,zpow_zero] at hh
    have := mul_le_mul_of_nonneg_left (show 1 ≤ s.d 1 a - 2*(20*s.δ) by omega) hn
    rw [abs_of_nonneg hn]
    omega
  · have hh := hr.lower hn
    simp only [zero_sub,one_mul,zpow_zero] at hh
    rw [s.sym]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ s.d 1 a - 2*(20*s.δ) by omega)
      (show 0 ≤ -n by omega)
    rw [abs_of_nonpos hn]
    omega

/-- 整条轴的两个远点在同一另一条轴附近，则中间的点也靠近该轴。 -/
lemma tube {A : Set G} (hc : s.convex A) {x y p q z} (hx : x ∈ A) (hy : y ∈ A)
    (h1 : s.d p x ≤ s.d p z - 10*s.δ) (h2 : s.d q y ≤ s.d q z - 10*s.δ)
    (h3 : s.d p z + s.d z q ≤ s.d p q + s.δ) :
    ∃ w ∈ A, s.d z w ≤ 30*s.δ := by
  have hp := s.hp
  have ht := s.four p x q z
  rw [s.sym q z] at h2
  rw [s.sym q z, s.sym x z] at ht
  have hu := s.four q y x z
  rw [s.sym x z,s.sym q z,s.sym y z] at hu
  rw [s.sym x q] at ht
  rw [s.sym y x] at hu
  have hz : s.d x z + s.d z y ≤ s.d x y + 5*s.δ := by
    rw [s.sym x z]
    have := s.pos z x
    have := s.pos z y
    omega
  obtain ⟨w,hw,hh⟩ := thick hc hx hy hz
  exact ⟨w,hw,by omega⟩
end Space

def stabil (a : G) : Subgroup G where
  carrier := {x | ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ SemiconjBy x (a^i) (a^j)}
  one_mem' := ⟨1,1,by decide,by decide,by simp [SemiconjBy]⟩
  mul_mem' := by
    rintro x y ⟨i,j,hi,hj,h⟩ ⟨k,l,hk,hl,g⟩
    refine ⟨k*i,j*l,mul_ne_zero hk hi,mul_ne_zero hj hl,?_⟩
    have h1 := h.zpow_right l
    have h2 := g.zpow_right i
    rw [← zpow_mul,← zpow_mul,mul_comm i l] at h1
    rw [← zpow_mul,← zpow_mul] at h2
    exact h1.mul_left h2
  inv_mem' := by
    rintro x ⟨i,j,hi,hj,h⟩
    exact ⟨j,i,hj,hi,h.inv_symm_left⟩

lemma stabil_mem (a : G) : a ∈ stabil a :=
  ⟨1,1,by decide,by decide,by simp [SemiconjBy]⟩

namespace Space
variable {s : Space G} {a : G} (h : s.fast a)

lemma fast.dense (h : s.fast a) {x : G} (hx : x ∈ stabil a) :
    ∃ k : ℤ, s.d x (a^k) ≤ 30*s.d 1 a := by
  obtain ⟨i,j,hi,_,he⟩ := hx
  let B := s.d 1 a
  have hp : 0 < B := (s.hp.trans_le (h.rail 1).size)
  let n := s.d 1 x + 20*B
  have hn : 0 < n := by have := s.pos 1 x; unfold n; omega
  let m := |i| *n
  have hm : n ≤ m := by
    have := mul_le_mul_of_nonneg_right (by have := abs_pos.mpr hi; omega : 1 ≤ |i|) hn.le
    unfold m
    omega
  have key (t : ℤ) (ht : t = m ∨ t = -m) :
      ∃ y ∈ axis a 1, s.d (x*a^t) y ≤ s.d (x*a^t) x - 10*B := by
    have hex : ∃ k : ℤ, t = i*k := by
      unfold m at ht
      rcases le_total 0 i with hi'|hi'
      · rw [abs_of_nonneg hi'] at ht
        rcases ht with rfl|rfl
        · exact ⟨n,rfl⟩
        exact ⟨-n,by rw [mul_neg]⟩
      rw [abs_of_nonpos hi',neg_mul,neg_neg] at ht
      rcases ht with rfl|rfl
      · exact ⟨-n,by rw [mul_neg]⟩
      exact ⟨n,rfl⟩
    obtain ⟨k,hk⟩ := hex
    have hh : x*a^t = a^(j*k)*x := by rw [hk,zpow_mul,zpow_mul]; exact he.zpow_right k
    have hh' : s.d (x*a^t) (a^(j*k)) = s.d 1 x := by
      rw [hh,s.sym,← s.left (a^(j*k)) 1 x,mul_one]
    have hg : s.d (x*a^t) x = s.d 1 (a^t) := by rw [s.sym,← s.left x 1 (a^t),mul_one]
    refine ⟨a^(j*k),⟨j*k,one_mul _⟩,?_⟩
    have := h.far t
    have ht' : |t| = m := by
      rcases ht with ht|ht
      · rw [ht,abs_of_nonneg (by omega)]
      rw [ht,abs_neg,abs_of_nonneg (by omega)]
    unfold n at hm
    omega
  obtain ⟨u,hu,hu'⟩ := key (-m) (.inr rfl)
  obtain ⟨v,hv,hv'⟩ := key m (.inl rfl)
  have hh := (h.rail x).line (i := -m) (j := 0) (k := m) (by omega) (by omega)
  rw [zpow_zero,mul_one] at hh
  have h1 : s.d (x*a^(-m)) x + s.d x (x*a^m) ≤ s.d (x*a^(-m)) (x*a^m) + B := by
    have := h.1
    unfold B
    omega
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := tube (h.rail 1).cv hu hv hu' hv' h1
  simp only [one_mul] at hk
  exact ⟨k,hk⟩

lemma fast.power (h : s.fast a) (tf : FreeOfTorsion G) {x : G} (hx : x ∈ stabil a)
    (hne : x ≠ 1) : ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ, k ≠ 0 ∧ x^n = a^k := by
  choose f hf using fun i : ℕ => h.dense ((stabil a).pow_mem hx i)
  let B := {g | s.d 1 g ≤ 30*s.d 1 a}
  let : Finite B := (s.fin _).to_subtype
  have hmem (i) : (a^f i)⁻¹*x^i ∈ B := by
    change s.d 1 _ ≤ _
    rw [← s.left (a^f i) 1 _,mul_one,mul_inv_cancel_left,s.sym]
    exact hf i
  let F : ℕ → B := fun i => ⟨_,hmem i⟩
  obtain ⟨u,v,hne',he⟩ := Finite.exists_ne_map_eq_of_infinite F
  obtain ⟨i,j,hij,hf'⟩ : ∃ i j, i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne hne' with hc|hc
    · exact ⟨u,v,hc,he⟩
    exact ⟨v,u,hc,he.symm⟩
  have h1 : (a^f i)⁻¹*x^i = (a^f j)⁻¹*x^j := congrArg Subtype.val hf'
  have h2 : x^(j-i) = a^(f j-f i) := by
    rw [zpow_sub]
    apply mul_right_cancel (b := x^i)
    rw [← pow_add,Nat.sub_add_cancel hij.le,mul_assoc,h1,mul_inv_cancel_left]
  refine ⟨j-i,by omega,f j-f i,?_,h2⟩
  intro h0
  rw [h0,zpow_zero] at h2
  exact hne (tf x (j-i) (by omega) h2)

lemma fast.mal (h : s.fast a) (tf : FreeOfTorsion G) {x y g : G}
    (hx : x ∈ stabil a) (hy : y ∈ stabil a) (hn : x ≠ 1) (hg : g*x = y*g) :
    g ∈ stabil a := by
  have hn' : y ≠ 1 := by
    intro e
    rw [e,one_mul] at hg
    exact hn (mul_left_cancel (hg.trans (mul_one g).symm))
  obtain ⟨i,hi,j,hj,he⟩ := h.power tf hx hn
  obtain ⟨k,hk,l,hl,hf⟩ := h.power tf hy hn'
  have hh := SemiconjBy.pow_right (show SemiconjBy g x y from hg) (i*k)
  rw [pow_mul,he,mul_comm i k,pow_mul,hf] at hh
  refine ⟨j*k,l*i,mul_ne_zero hj (by omega),mul_ne_zero hl (by omega),?_⟩
  rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  exact hh
end Space

lemma center_comm (tf : FreeOfTorsion G) [Subgroup.FiniteIndex (Subgroup.center G)]
    (x y : G) : x*y = y*x := by
  let f := MonoidHom.transferCenterPow G
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro g hg
    have hh : g ^ (Subgroup.center G).index = 1 := congrArg Subtype.val hg
    exact tf _ _ (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)) hh
  apply hinj
  rw [map_mul,map_mul]; exact Subtype.ext ((Subgroup.mem_center_iff.mp (f y).property) _)

namespace Space
variable {s : Space G} {a : G}

lemma fast.central (h : s.fast a) (tf : FreeOfTorsion G)
    {x y : G} (hx : x ∈ stabil a) (hy : y ∈ stabil a) : x*y = y*x := by
  classical
  have comm (g : G) (hg : g ∈ stabil a) : ∃ i : ℤ, i ≠ 0 ∧ Commute (a^i) g := by
    by_cases he : g = 1
    · exact ⟨1,by decide,by simp [he]⟩
    obtain ⟨n,_,i,hi,hh⟩ := h.power tf hg he
    exact ⟨i,hi,by rw [← hh]; exact (Commute.refl g).pow_left n⟩
  obtain ⟨i,hi,hix⟩ := comm x hx
  obtain ⟨j,hj,hjy⟩ := comm y hy
  let k := i*j
  have hk : k ≠ 0 := mul_ne_zero hi hj
  let C := Subgroup.centralizer ({a^k} : Set G)
  have hx' : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr
    (by unfold k; rw [zpow_mul]; exact (hix.zpow_left j).eq.symm)
  have hy' : y ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr
    (by unfold k; rw [mul_comm i j,zpow_mul]; exact (hjy.zpow_left i).eq.symm)
  have hs (g : C) : g.val ∈ stabil a :=
    ⟨k,k,hk,hk,(Subgroup.mem_centralizer_singleton_iff.mp g.property)⟩
  let U := C ⧸ Subgroup.center C
  choose f hf using (QuotientGroup.mk'_surjective (Subgroup.center C))
  choose n hn using fun g : U => h.dense ((stabil a).inv_mem (hs (f g)))
  let F := fun g : U => (f g).val * a^(n g)
  let B := {g | s.d 1 g ≤ 30*s.d 1 a}
  have hb (g : U) : F g ∈ B := by
    have hh := hn g
    rw [← s.left (f g).val,mul_inv_cancel] at hh
    exact hh
  let D := Set.Ico (0:ℤ) |k|
  have hd (g : U) : n g % k ∈ D :=
    ⟨Int.emod_nonneg _ hk,Int.emod_lt_abs _ hk⟩
  have : Finite B := (s.fin _).to_subtype
  have : Finite D := (Set.finite_Ico ..).to_subtype
  let P : U → B × D := fun g => (⟨_,hb g⟩,⟨_,hd g⟩)
  have hf' : Function.Injective P := by
    intro u v he
    have hh : (f u).val * a^(n u) = (f v).val * a^(n v) :=
      congrArg (fun p : B × D => p.1.val) he
    have hr : n u % k = n v % k := congrArg (fun p : B × D => p.2.val) he
    have hw : (f u).val⁻¹ * (f v).val = (a^k)^(n u / k - n v / k) := by
      rw [← zpow_mul,show k*(n u/k - n v/k) = n u - n v by
        rw [mul_sub]; have := Int.emod_add_mul_ediv (n u) k
        have := Int.emod_add_mul_ediv (n v) k
        omega,zpow_sub]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hh,mul_inv_cancel_right]
    rw [← hf u,← hf v]
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_center_iff.mpr
    intro z
    apply Subtype.ext
    change z.val * ((f u).val⁻¹*(f v).val) = ((f u).val⁻¹*(f v).val) * z.val
    rw [hw]
    exact ((show Commute (a^k) z.val from
      (Subgroup.mem_centralizer_singleton_iff.mp z.property).symm).zpow_left _).symm.eq
  have : (Subgroup.center C).FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_injective P hf')
  have htf : FreeOfTorsion C := fun g n hn hg => Subtype.ext
    (tf g.val n hn (congrArg Subtype.val hg))
  exact congrArg Subtype.val (center_comm htf (⟨x,hx'⟩ : C) ⟨y,hy'⟩)
end Space

def cos (H : Subgroup G) (g : G) : Set G := {x | g⁻¹*x ∈ H}

lemma own (H : Subgroup G) (g : G) : g ∈ cos H g := by
  show g⁻¹*g ∈ H
  simp

lemma cos_eq {H : Subgroup G} {g x : G} (hx : x ∈ cos H g) :
    cos H x = cos H g := by
  change g⁻¹*x ∈ H at hx
  ext y
  change x⁻¹*y ∈ H ↔ g⁻¹*y ∈ H
  constructor
  · intro h
    simpa [mul_assoc] using H.mul_mem hx h
  · intro h
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hx) h

lemma cos_act {H : Subgroup G} (g x y : G) :
    g*y ∈ cos H (g*x) ↔ y ∈ cos H x := by
  simp [cos,mul_assoc]

def Mal (H : Subgroup G) :=
  ∀ {x y g}, x ∈ H → y ∈ H → x ≠ 1 → g*x = y*g → g ∈ H

namespace Space
variable {s : Space G} {H : Subgroup G}

lemma fast.cos_cv {a : G} (ha : s.fast a) (g : G) :
    (s.enlarge (100*s.d 1 a) (by have := ha.1; have := s.hp; omega)).convex (cos (stabil a) g) := by
  intro x hx y hy z hz
  change s.d x z + s.d z y ≤ s.d x y + 4*(100*s.d 1 a) at hz
  obtain ⟨i,hi⟩ := ha.dense (x := g⁻¹*x) hx
  obtain ⟨j,hj⟩ := ha.dense (x := g⁻¹*y) hy
  rw [← s.left g, mul_inv_cancel_left] at hi hj
  have := s.tri (g*a^i) x z
  have := s.tri z y (g*a^j)
  have := s.tri x (g*a^i) y
  have := s.tri (g*a^i) (g*a^j) y
  have hi' := s.sym (g*a^i) x
  have hj' := s.sym (g*a^j) y
  have := ha.1
  have := s.hp
  have h : s.d (g*a^i) z + s.d z (g*a^j) ≤ s.d (g*a^i) (g*a^j) + 520*s.d 1 a := by omega
  obtain ⟨w,⟨k,hk⟩,hw⟩ := thick (ha.rail g).cv ⟨i,rfl⟩ ⟨j,rfl⟩ h
  change g*a^k = w at hk
  change 2*s.d z w ≤ 520*s.d 1 a + 50*s.d 1 a at hw
  refine ⟨w,?_,show s.d z w ≤ 10*(100*s.d 1 a) by omega⟩
  rw [← hk]
  change g⁻¹*(g*a^k) ∈ stabil a
  rw [inv_mul_cancel_left]
  exact (stabil a).zpow_mem (stabil_mem a) k

variable (s H)
noncomputable def pick (A : Set G) (x : G) (ha : A.Nonempty) : G :=
  Classical.choose (imin (s.d x) A ha (s.pos x))

noncomputable def proj (g x : G) : G := s.pick (cos H g) x ⟨_,own H g⟩

lemma pr (g x : G) : s.closest (cos H g) x (s.proj H g x) :=
  Classical.choose_spec (imin (s.d x) (cos H g) ⟨_,own H g⟩ (s.pos x))

noncomputable def D (g x y : G) := s.d (s.proj H g x) (s.proj H g y)

lemma same {a b : G} (h : cos H a = cos H b) (x : G) : s.proj H a x = s.proj H b x := by
  unfold proj
  congr 1

variable {s H}
lemma bounded_cos (s : Space G) (hm : Mal H) (R : ℤ) :
    ∃ T, ∀ g h, cos H g ≠ cos H h → ∀ x ∈ cos H g, ∀ y ∈ cos H g,
      ∀ u ∈ cos H h, ∀ v ∈ cos H h, s.d x u ≤ R → s.d y v ≤ R → s.d x y ≤ T := by
  let S := {z : G | z ∈ H ∧ ∃ u v : G, u ∉ H ∧ s.d 1 u ≤ R ∧
    s.d 1 v ≤ R ∧ u⁻¹*z*v ∈ H}
  have hs : S.Finite := by
    have key (u v : G) : {z : G | z ∈ H ∧ u ∉ H ∧ u⁻¹*z*v ∈ H}.Subsingleton := by
      rintro x ⟨hx,hu,hx'⟩ y ⟨hy,_,hy'⟩
      by_contra hne
      have he : u * ((u⁻¹*x*v) * (u⁻¹*y*v)⁻¹) = x*y⁻¹*u := by group
      apply hu
      apply hm (H.mul_mem hx' (H.inv_mem hy')) (H.mul_mem hx (H.inv_mem hy)) _ he
      intro e
      rw [e,mul_one] at he
      exact hne (mul_inv_eq_one.mp (mul_right_cancel (he.symm.trans (one_mul u).symm)))
    apply ((s.fin R).biUnion fun u _ => (s.fin R).biUnion fun v _ => (key u v).finite).subset
    rintro z ⟨hz,u,v,hu,hu',hv,h⟩
    exact Set.mem_biUnion hu' (Set.mem_biUnion hv ⟨hz,hu,h⟩)
  obtain ⟨T,hT⟩ := (hs.image (s.d 1)).bddAbove
  refine ⟨T,?_⟩
  intro g h hn x hx y hy u hu v hv h1 h2
  have hx' : x⁻¹*y ∈ H := show y ∈ cos H x from (cos_eq hx).symm ▸ hy
  have hu' : u⁻¹*v ∈ H := show v ∈ cos H u from (cos_eq hu).symm ▸ hv
  have h3 : x⁻¹*u ∉ H := by
    intro hxu
    exact hn ((cos_eq hx).symm.trans ((cos_eq (show u ∈ cos H x from hxu)).symm.trans (cos_eq hu)))
  have h4 : x⁻¹*y ∈ S := by
    refine ⟨hx',x⁻¹*u,y⁻¹*v,h3,?_,?_,?_⟩
    · rwa [← s.left x, mul_one,mul_inv_cancel_left]
    · rwa [← s.left y, mul_one,mul_inv_cancel_left]
    · simpa [mul_assoc] using hu'
  have ht := hT (Set.mem_image_of_mem _ h4)
  change s.d 1 (x⁻¹*y) ≤ T at ht
  rwa [← s.left x,mul_one,mul_inv_cancel_left] at ht
end Space

/-- 单个交换子群的不同左陪集之间有一致有界的投影。 -/
structure Frame (G : Type) [Group G] (H : Subgroup G) (s : Space G) where
  T : ℤ
  big : 1000*s.δ ≤ T
  mal : Mal H
  cv : ∀ g, s.convex (cos H g)
  small : ∀ {g b}, cos H g ≠ cos H b → ∀ {x y}, x ∈ cos H b → y ∈ cos H b →
    s.D H g x y ≤ T

namespace Frame
variable {s : Space G} {H : Subgroup G}

lemma make (hm : Mal H) (cv : ∀ g, s.convex (cos H g)) (M : ℤ) :
    ∃ F : Frame G H s, M ≤ F.T := by
  obtain ⟨t,ht⟩ := s.bounded_cos hm (100*s.δ)
  let T := max M (max t (1000*s.δ))
  have hp := s.hp
  refine ⟨⟨T,by unfold T; omega,hm,cv,?_⟩,show M ≤ T from le_max_left ..⟩
  intro g b h x y hx hy
  have h1 := s.pr H g x
  have h2 := s.pr H g y
  unfold Space.D
  by_contra! he
  have h3 := (s.link (cv g) h1 h2 (by unfold T at he; omega)).2
  have hg := s.tri (s.proj H g x) (s.proj H g y) y
  have hf := s.tri x (s.proj H g x) (s.proj H g y)
  rw [s.sym (s.proj H g y) y] at hg
  have h4 : s.d x (s.proj H g x) + s.d (s.proj H g x) y ≤ s.d x y + 51*s.δ := by omega
  have h5 : s.d x (s.proj H g y) + s.d (s.proj H g y) y ≤ s.d x y + 51*s.δ := by
    rw [s.sym _ y]; omega
  obtain ⟨a,ha,ha'⟩ := Space.thick (cv b) hx hy h4
  obtain ⟨c,hc,hc'⟩ := Space.thick (cv b) hx hy h5
  have := ht _ _ h _ h1.1 _ h2.1 a ha c hc (by omega) (by omega)
  unfold T at he
  omega

lemma lip (F : Frame G H s) (g x y : G) : s.D H g x y ≤ s.d x y + 100*s.δ := by
  unfold Space.D
  have := s.hp
  have := s.pos x y
  by_contra! h
  have := (s.link (F.cv g) (s.pr H g x) (s.pr H g y) (by omega)).2
  have := s.pos x (s.proj H g x)
  have := s.pos y (s.proj H g y)
  omega

lemma contract (F : Frame G H s) (g x y : G)
    (h : s.d x y ≤ s.d x (s.proj H g x)) : s.D H g x y ≤ F.T := by
  have := F.big
  have := s.hp
  unfold Space.D
  by_contra! he
  have := (s.link (F.cv g) (s.pr H g x) (s.pr H g y) (by omega)).2
  have := s.pos y (s.proj H g y)
  omega

lemma self (s : Space G) (H : Subgroup G) {g x : G} (hx : x ∈ cos H g) :
    s.proj H g x = x := by
  symm
  apply s.sep
  exact le_antisymm (((s.pr H g x).2 _ hx).trans (s.zero x).le) (s.pos ..)

structure Blocks (F : Frame G H s) (p : ℤ → G) (B : ℤ) : Prop where
  big : 1000000*F.T ≤ B
  size : ∀ i, B ≤ s.d (p i) (p (i+1)) ∧ 100*s.d (p i) (p (i+1)) ≤ 101*B
  dist : ∀ i, ∃ v ∈ cos H (p i), s.d (p (i+1)) v ≤ F.T
  diff : ∀ i, cos H (p i) ≠ cos H (p (i+1))

namespace Blocks
variable {F : Frame G H s} {p : ℤ → G} {B : ℤ} (h : F.Blocks p B)
include h

lemma shift (g : G) : F.Blocks (fun i => g*p i) B := by
  refine ⟨h.big,fun i => by simp only [s.left]; exact h.size _,?_,?_⟩
  · intro i
    obtain ⟨v,hv,hd⟩ := h.dist i
    exact ⟨g*v,(cos_act ..).mpr hv,by rwa [s.left]⟩
  intro i hh
  have he : g*p (i+1) ∈ cos H (g*p i) := hh.symm ▸ own ..
  exact h.diff i (cos_eq ((cos_act ..).mp he)).symm

lemma rail : s.Rail p B (10*F.T) := by
  have := F.big
  have := h.big
  have := s.hp
  refine ⟨by omega,by omega,fun i => by have := h.size i; omega,?_⟩
  intro i
  obtain ⟨v,hv,hd⟩ := h.dist (i+1)
  rw [show i+1+1 = i+2 by omega] at hd
  obtain ⟨u,hu,hb⟩ := h.dist i
  let a := p i
  let b := p (i+1)
  let c := p (i+2)
  let t := s.proj H b a
  have h1 : s.d t (s.proj H b u) ≤ F.T := F.small (h.diff i).symm (own ..) hu
  have h2 : s.d u (s.proj H b u) ≤ s.d u b := (s.pr H b u).2 b (own ..)
  change s.d b u ≤ F.T at hb
  change s.d c v ≤ F.T at hd
  rw [s.sym u b] at h2
  have := s.tri b u (s.proj H b u)
  have ht := s.tri t (s.proj H b u) b
  rw [s.sym (s.proj H b u) b] at ht
  have hg : s.d a t + s.d t v ≤ s.d a v + 25*s.δ := s.gate (F.cv b) (s.pr H b a) hv
  have h3 := s.tri a t b
  have h4 := s.tri b t v
  rw [s.sym b t] at h4
  have h5 := s.tri b v c
  rw [s.sym v c] at h5
  have := s.tri a c v
  change s.d a b + s.d b c ≤ s.d a c + 10*F.T
  omega

lemma unique {i j : ℤ} (hl : i < j) : cos H (p i) ≠ cos H (p j) := by
  intro he
  have := h.big
  have := F.big
  have := s.hp
  have hn : i+1 < j := by
    by_contra! hc
    exact h.diff i (by rwa [show i+1 = j by omega])
  have hy : p j ∈ cos H (p i) := he.symm ▸ own ..
  have bound (k) (hk : i ≤ k) (hk' : k ≤ j) :
      s.d (p k) (s.proj H (p i) (p k)) ≤ 60*F.T := by
    obtain ⟨w,hw,hh⟩ := Space.thick (F.cv (p i)) (own ..) hy (h.rail.line hk hk')
    have := (s.pr H (p i) (p k)).2 _ hw
    omega
  have ha := bound (i+1) (by omega) hn.le
  have hb := bound (i+1+1) (by omega) (by omega)
  obtain ⟨v,hv,hv'⟩ := h.dist (i+1)
  have hu := F.small (h.diff i) (own ..) hv
  have hh := F.lip (p i) v (p (i+1+1))
  unfold Space.D at hu hh
  rw [s.sym v] at hh
  have := h.size (i+1)
  let P := s.proj H (p i)
  have ht := s.tri (P (p (i+1))) (P v) (P (p (i+1+1)))
  have ht' := s.tri (p (i+1)) (P (p (i+1))) (p (i+1+1))
  have hh' := s.tri (P (p (i+1))) (P (p (i+1+1))) (p (i+1+1))
  rw [s.sym (P (p (i+1+1))) (p (i+1+1))] at hh'
  unfold P at *
  omega

lemma skip (g : G) {i j : ℤ} (hi : i ≤ j)
    (hn : ∀ k, i ≤ k → k < j → cos H g ≠ cos H (p k)) :
    s.D H g (p i) (p j) ≤ (j-i)*(4*F.T) := by
  rcases hi.eq_or_lt with he|hi
  · rw [he, Space.D,s.zero,sub_self,zero_mul]
  have hi' := skip g (by omega : i+1 ≤ j) (fun k hk => hn k (by omega))
  rw [show j-(i+1) = j-i-1 by omega,sub_mul,one_mul] at hi'
  obtain ⟨a,ha,hd⟩ := h.dist i
  have hs := F.small (hn i le_rfl hi) (own ..) ha
  have hl := F.lip g a (p (i+1))
  rw [s.sym a] at hl
  have := F.big
  have := s.hp
  have := s.tri (s.proj H g (p i)) (s.proj H g a) (s.proj H g (p (i+1)))
  have := s.tri (s.proj H g (p i)) (s.proj H g (p (i+1))) (s.proj H g (p j))
  unfold Space.D at *
  omega
termination_by (j-i).toNat
decreasing_by omega

lemma endpts {i j k : ℤ} (hk : i ≤ k) (hk' : k < j) (hd : j-i ≤ 2000) :
    s.d (s.proj H (p k) (p i)) (p k) ≤ 9000*F.T ∧
    s.d (s.proj H (p k) (p j)) (p (k+1)) ≤ 9000*F.T := by
  have h1 := h.skip (p k) hk (fun t _ ht => (h.unique ht).symm)
  have h2 := h.skip (p k) (by omega : k+1 ≤ j) (fun t ht _ => h.unique (by omega))
  have := F.big
  have := s.hp
  have := mul_le_mul_of_nonneg_right (show k-i ≤ 2000 by omega) (show 0 ≤ 4*F.T by omega)
  have := mul_le_mul_of_nonneg_right (show j-(k+1) ≤ 2000 by omega) (show 0 ≤ 4*F.T by omega)
  obtain ⟨v,hv,hh⟩ := h.dist k
  have := (s.pr H (p k) (p (k+1))).2 v hv
  unfold Space.D at h1 h2
  rw [self s H (own ..)] at h1
  have ht := s.tri (p (k+1)) (s.proj H (p k) (p (k+1))) (s.proj H (p k) (p j))
  rw [s.sym (p (k+1)) (s.proj H (p k) (p j))] at ht
  constructor <;> omega

lemma readLen {i j k : ℤ} (hk : i ≤ k) (hk' : k < j) (hd : j-i ≤ 2000)
    {x y} (hx : s.D H (p k) (p i) x ≤ F.T) (hy : s.D H (p k) (p j) y ≤ F.T) :
    s.D H (p k) x y - 20000*F.T ≤ s.d (p k) (p (k+1)) ∧
    s.d (p k) (p (k+1)) ≤ s.D H (p k) x y + 20000*F.T := by
  have := F.big
  have := s.hp
  obtain ⟨a,b⟩ := h.endpts hk hk' hd
  unfold Space.D at *
  have h1 := s.tri (s.proj H (p k) x) (s.proj H (p k) (p i)) (p k)
  have h2 := s.tri (s.proj H (p k) y) (s.proj H (p k) (p j)) (p (k+1))
  rw [s.sym] at hx hy
  let u := s.proj H (p k) x
  let v := s.proj H (p k) y
  have := s.tri u (p k) v
  have := s.tri (p k) (p (k+1)) v
  have := s.tri (p k) u (p (k+1))
  have := s.tri u v (p (k+1))
  have := s.sym u (p k)
  have := s.sym v (p (k+1))
  unfold u v at *
  constructor <;> omega

lemma locate {i j} (hl : i ≤ j) (hd : j-i ≤ 2000) (g : G)
    (hu : 10000*F.T < s.D H g (p i) (p j)) :
    ∃ k, i ≤ k ∧ k < j ∧ cos H g = cos H (p k) ∧
      s.D H g (p i) (p j) - 20000*F.T ≤ s.d (p k) (p (k+1)) ∧
      s.d (p k) (p (k+1)) ≤ s.D H g (p i) (p j) + 20000*F.T := by
  have := F.big
  have := s.hp
  by_cases he : ∃ k, i ≤ k ∧ k < j ∧ cos H g = cos H (p k)
  · obtain ⟨k,hk,hk',hk''⟩ := he
    refine ⟨k,hk,hk',hk'',?_⟩
    unfold Space.D
    rw [s.same H hk'',s.same H hk'']
    apply h.readLen hk hk' hd <;> unfold Space.D <;> rw [s.zero] <;> omega
  have := h.skip g hl (fun k h1 h2 he' => he ⟨k,h1,h2,he'⟩)
  have := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*F.T by omega)
  omega

/-- 比较两条轨道。若一段的两个端点都靠近另一条轨道，则中部每个长幂段
在另一条轨道上都有相同的陪集，且对应段的长度误差至多为 40000 T。 -/
lemma aligned {q : ℤ → G} (hq : F.Blocks q B)
    {i j r t : ℤ} (hij : j-i = 400) (hr : s.d (p i) (q r) ≤ 100*B)
    (ht : s.d (p j) (q t) ≤ 100*B) {k : ℤ} (hk : 190 ≤ k-i) (hk' : k-i ≤ 210) :
    ∃ l, min r t ≤ l ∧ l < max r t ∧ max r t - min r t ≤ 2000 ∧
      cos H (p k) = cos H (q l) ∧
      s.d (p k) (p (k+1)) - 40000*F.T ≤ s.d (q l) (q (l+1)) ∧
      s.d (q l) (q (l+1)) ≤ s.d (p k) (p (k+1)) + 40000*F.T := by
  have := F.big
  have := h.big
  have := s.hp
  have hi := h.rail.lower (by omega : i ≤ k)
  have hj := h.rail.lower (by omega : k+1 ≤ j)
  have := mul_le_mul_of_nonneg_right hk (show 0 ≤ B - 2*(10*F.T) by omega)
  have := mul_le_mul_of_nonneg_right (show 180 ≤ j-(k+1) by omega)
    (show 0 ≤ B - 2*(10*F.T) by omega)
  obtain ⟨h1,h2⟩ := h.endpts (by omega : i ≤ k) (by omega : k < j) (by omega)
  have hu := s.tri (p i) (s.proj H (p k) (p i)) (p k)
  have hv := s.tri (p j) (s.proj H (p k) (p j)) (p (k+1))
  rw [s.sym (p j) (p (k+1))] at hv
  have hs := h.readLen (by omega : i ≤ k) (by omega : k < j) (by omega)
    (F.contract (p k) (p i) (q r) (by omega)) (F.contract (p k) (p j) (q t) (by omega))
  have hq1 := h.rail.upper (by omega : i ≤ j)
  rw [hij] at hq1
  have := s.tri (q r) (p i) (q t)
  rw [s.sym (q r) (p i)] at this
  have := s.tri (p i) (p j) (q t)
  have hqt : s.d (q (min r t)) (q (max r t)) ≤ 1000*B := by
    have hz : s.d (q r) (q t) ≤ 1000*B := by omega
    rcases le_total r t with hh|hh
    · rwa [min_eq_left hh,max_eq_right hh]
    rwa [min_eq_right hh,max_eq_left hh,s.sym]
  have hmn : min r t ≤ max r t := by omega
  have hl := hq.rail.lower hmn
  have hd : max r t - min r t ≤ 2000 := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_right hc.le (show 0 ≤ B - 2*(10*F.T) by omega)
    omega
  have he : s.D H (p k) (q (min r t)) (q (max r t)) = s.D H (p k) (q r) (q t) := by
    rcases le_total r t with hh|hh
    · rw [min_eq_left hh,max_eq_right hh]
    rw [min_eq_right hh,max_eq_left hh,Space.D,s.sym]; rfl
  have := h.size k
  obtain ⟨l,hl1,hl2,hl3,hl4,hl5⟩ := hq.locate hmn hd (p k) (by omega)
  exact ⟨l,hl1,hl2,hd,hl3,by omega,by omega⟩
end Blocks
end Frame

-- 周期长度远大于区分两条轨道所需的步数。以下只作整数估计，无需展开周期词。
def period : ℤ := 1000000000

lemma running (w : ℤ → G) : ∃ p : ℤ → G, p 0 = 1 ∧ ∀ i, p (i+1) = p i * w i := by
  let p := fun i : ℤ => Int.inductionOn' (motive := fun _ => G) i 0 1
    (fun k _ x => x * w k) (fun k _ x => x * (w (k-1))⁻¹)
  refine ⟨p,Int.inductionOn'_self,?_⟩
  intro i
  by_cases hi : 0 ≤ i
  · exact Int.inductionOn'_add_one hi
  · have h : p (i+1-1) = p (i+1) * (w (i+1-1))⁻¹ := Int.inductionOn'_sub_one (by omega)
    rw [add_sub_cancel_right] at h
    rw [h,inv_mul_cancel_right]

lemma extendInt {P : ℤ → Prop} (h0 : P 0) (hn : ∀ i, P i ↔ P (i+1)) (i : ℤ) : P i := by
  induction i with
  | zero => exact h0
  | succ n ih => exact (hn _).mp ih
  | pred n ih => exact (hn _).mpr (by simpa)

structure Pattern {H : Subgroup G} {s : Space G} (F : Frame G H s) (p : ℤ → G)
    (B : ℤ) : Prop extends F.Blocks p B where
  zero : p 0 = 1
  per : ∀ i, p (i+period) = p period * p i
  code : ∀ i j, s.d (p i) (p (i+1)) - 40000*F.T ≤ s.d (p j) (p (j+1)) →
    s.d (p j) (p (j+1)) ≤ s.d (p i) (p (i+1)) + 40000*F.T → i % period = j % period

namespace Pattern
variable {H : Subgroup G} {s : Space G} {F : Frame G H s} {p : ℤ → G} {B : ℤ}
    (h : Pattern F p B)
include h

lemma move (i n : ℤ) : p (i+period*n) = (p period)^n * p i := by
  apply extendInt (P := fun n => p (i+period*n) = (p period)^n * p i) _ _ n
  · simp
  · intro k
    rw [mul_add,mul_one,← add_assoc,h.per,zpow_add,zpow_one]
    rw [((Commute.refl (p period)).zpow_left k).eq, mul_assoc, mul_right_inj]

lemma match_two {g b : G} {i j m n : ℤ} (hij : j-i = 400)
    (hi : s.d (g*p i) (b*p m) ≤ 100*B) (hj : s.d (g*p j) (b*p n) ≤ 100*B) :
    g⁻¹*b ∈ Subgroup.zpowers (p period) := by
  have a := h.toBlocks.shift g
  have c := h.toBlocks.shift b
  obtain ⟨u,h1,h2,h3,h4,h5,h6⟩ := a.aligned c hij hi hj (k := i+200) (by omega) (by omega)
  obtain ⟨v,k1,k2,_,k4,k5,k6⟩ := a.aligned c hij hi hj (k := i+201) (by omega) (by omega)
  simp only [s.left] at h5 h6 k5 k6
  have eu := h.code _ _ h5 h6
  have ev := h.code _ _ k5 k6
  let l := u / period - (i+200) / period
  have el : u = i+200+period*l ∧ v = i+201+period*l := by
    unfold l period at *
    omega
  rw [el.1,h.move,← mul_assoc b] at h4
  rw [el.2,h.move,← mul_assoc b] at k4
  let r := b * p period^l
  suffices g = r by
    refine ⟨-l,?_⟩
    simp only [this,zpow_neg]
    unfold r
    simp [mul_assoc]
  let z := r⁻¹*g
  let x := p (i+200)
  let y := p (i+201)
  have hx : x⁻¹*z*x ∈ H := by
    have hh : g*x ∈ cos H (r*x) := h4 ▸ own ..
    change (r*x)⁻¹*(g*x) ∈ H at hh
    simpa [z,mul_assoc] using hh
  have hy : y⁻¹*z*y ∈ H := by
    have hh : g*y ∈ cos H (r*y) := k4 ▸ own ..
    change (r*y)⁻¹*(g*y) ∈ H at hh
    simpa [z,mul_assoc] using hh
  by_contra he
  have hn : y⁻¹*z*y ≠ 1 := by
    intro h'
    have hh := congrArg (fun w => y*w*y⁻¹) h'
    have hh' : z = 1 := by simpa [mul_assoc] using hh
    exact he (inv_mul_eq_one.mp hh').symm
  have he' : x⁻¹*y ∈ H := F.mal hy hx hn (by group)
  apply h.diff (i+200)
  rw [show i+200+1 = i+201 by omega]
  exact (cos_eq (show y ∈ cos H x from he')).symm

lemma separated {g b : G} (hd : g⁻¹*b ∉ Subgroup.zpowers (p period))
    {x y X Y : G} (hx : x ∈ Set.range (fun i => b*p i))
    (hy : y ∈ Set.range (fun i => b*p i))
    (hX : s.closest (Set.range (fun i => g*p i)) x X)
    (hY : s.closest (Set.range (fun i => g*p i)) y Y) : s.d X Y ≤ 1000*B := by
  have := F.big
  have := h.big
  have := s.hp
  have hr := (h.toBlocks.shift g).rail
  have hs := (h.toBlocks.shift b).rail
  let t := s.enlarge B hr.size
  by_contra! hn
  have hu : s.d x X + s.d X Y + s.d y Y ≤ s.d x y + 51*B :=
    (t.link hr.cv hX hY (show 30*B < s.d X Y by omega)).2
  have near (z : G) (hz : s.d X z + s.d z Y ≤ s.d X Y + 50*F.T) :
      ∃ n, s.d z (b*p n) ≤ 100*B := by
    have ht := s.tri z Y y
    rw [s.sym Y y] at ht
    have := s.tri x X z
    have hh : s.d x z + s.d z y ≤ s.d x y + 52*B := by omega
    obtain ⟨w,⟨n,hn'⟩,hw⟩ := Space.thick (s := t) hs.cv hx hy hh
    change 2*s.d z w ≤ 52*B + 50*B at hw
    change b*p n = w at hn'
    exact ⟨n,by rw [hn']; omega⟩
  obtain ⟨i,hi⟩ := hX.1
  obtain ⟨j,hj⟩ := hY.1
  change g*p i = X at hi
  change g*p j = Y at hj
  subst X Y
  have key : ∀ k l, k ≤ l → 1000*B < s.d (g*p k) (g*p l) →
      (∀ z, s.d (g*p k) z + s.d z (g*p l) ≤ s.d (g*p k) (g*p l) + 50*F.T →
        ∃ n, s.d z (b*p n) ≤ 100*B) → False := by
    intro k l hkl hl hm
    have hh := hr.upper hkl
    have hl' : k+400 ≤ l := by
      by_contra! h0
      have := mul_le_mul_of_nonneg_right (show l-k ≤ 400 by omega) (show 0 ≤ 2*B by omega)
      omega
    obtain ⟨m,hm'⟩ := hm (g*p k) (by rw [s.zero]; omega)
    obtain ⟨n,hn'⟩ := hm (g*p (k+400)) (by
      have := hr.line (by omega : k ≤ k+400) hl'
      omega)
    exact hd (h.match_two (by omega : k+400-k = 400) hm' hn')
  rcases le_total i j with hij|hij
  · exact key _ _ hij hn near
  rw [s.sym] at hn
  exact key _ _ hij hn fun z hz => near _ (by
    rw [s.sym (g*p i) z,s.sym z (g*p j),add_comm,s.sym (g*p i) (g*p j)]; exact hz)

lemma top_bound {i j : ℤ} (hi : i ≤ j) :
    100*s.d (p i) (p j) ≤ (j-i)*(101*B) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [sub_self,zero_mul,s.zero,mul_zero]
  have ih := top_bound (show i+1 ≤ j by omega)
  rw [show j-(i+1) = j-i-1 by omega,sub_mul,one_mul] at ih
  have := s.tri (p i) (p (i+1)) (p j)
  have := (h.size i).2
  omega
termination_by (j-i).toNat
decreasing_by omega

end Pattern

namespace Pattern
variable {H : Subgroup G} {s : Space G} {F : Frame G H s} {p : ℤ → G} {B : ℤ}
    (h : Pattern F p B)
include h

lemma far (i n : ℤ) (hn : n ≠ 0) :
    900000000*B ≤ s.d (p i) (p (i+period*n)) := by
  have := F.big
  have := h.big
  have := s.hp
  have he := h.toBlocks.rail
  unfold period
  rcases lt_or_gt_of_ne hn with h1|h1
  · rw [s.sym]
    have := he.lower (by omega : i+1000000000*n ≤ i)
    have := mul_le_mul_of_nonneg_right (show 1000000000 ≤ i-(i+1000000000*n) by omega)
      (show 0 ≤ B-2*(10*F.T) by omega)
    omega
  have := he.lower (by omega : i ≤ i+1000000000*n)
  have := mul_le_mul_of_nonneg_right (show 1000000000 ≤ i+1000000000*n-i by omega)
    (show 0 ≤ B-2*(10*F.T) by omega)
  omega

lemma close (i j : ℤ) : ∃ n : ℤ, s.d (p i) (p (j+period*n)) ≤ 540000000*B := by
  have := F.big
  have := h.big
  have := s.hp
  let n := (i-j+500000000) / period
  have h1 : i-500000000 ≤ j+period*n ∧ j+period*n ≤ i+500000000 := by unfold n period; omega
  refine ⟨n,?_⟩
  rcases le_total i (j+period*n) with hl|hl
  · have := h.top_bound hl
    have := mul_le_mul_of_nonneg_right (show j+period*n-i ≤ 500000000 by omega)
      (show 0 ≤ 101*B by omega)
    omega
  rw [s.sym]
  have := h.top_bound hl
  have := mul_le_mul_of_nonneg_right (show i-(j+period*n) ≤ 500000000 by omega)
    (show 0 ≤ 101*B by omega)
  omega

lemma factor (tf : FreeOfTorsion G) :
    ∃ (K : Subgroup G) (_ : K.Normal), p period ∈ K ∧
      Nonempty (Space (G ⧸ K)) ∧ FreeOfTorsion (G ⧸ K) ∧
      ∀ x ∈ K, x ≠ 1 → B ≤ s.d 1 x := by
  let Z := Subgroup.zpowers (p period)
  let q : G → G ⧸ Z := QuotientGroup.mk
  let S : (G ⧸ Z) → Set G := fun A => {x | ∃ g i, q g = A ∧ g*p i = x}
  have sur (A : G ⧸ Z) : ∃ g, q g = A := QuotientGroup.mk_surjective A
  have hs (g) : S (q g) = Set.range (fun i => g*p i) := by
    ext x
    constructor
    · rintro ⟨b,i,hb,rfl⟩
      obtain ⟨n,hn⟩ := QuotientGroup.eq.mp hb.symm
      exact ⟨i+period*n,by simpa [h.move,mul_assoc] using congrArg (fun z => g*(z*p i)) hn⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g,i,rfl,rfl⟩
  let R := fun A : G ⧸ Z => MulAction.stabilizer G A
  have stab (g r) : r ∈ R (q g) ↔ ∃ n : ℤ, (p period)^n = g⁻¹*(r*g) := by
    change q (r*g) = q g ↔ g⁻¹*(r*g) ∈ Z
    rw [eq_comm]
    exact QuotientGroup.eq
  have pt (A) : (S A).Nonempty := by
    obtain ⟨g,rfl⟩ := sur A
    exact ⟨_,g,0,rfl,rfl⟩
  have wrap (A) : ∀ x ∈ S A, ∀ y ∈ S A, ∃ r ∈ R A, s.d x (r*y) ≤ 540000000*B := by
    obtain ⟨g,rfl⟩ := sur A
    rw [hs]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨n,hn⟩ := h.close i j
    refine ⟨g*(p period)^n*g⁻¹,(stab ..).mpr ⟨n,by group⟩,?_⟩
    rw [h.move] at hn
    simp only [mul_assoc,inv_mul_cancel_left,s.left]
    exact hn
  let t := s.enlarge B h.toBlocks.rail.size
  have hb : 0 < B := t.hp
  let u : Axes G (G ⧸ Z) t := {
    S := S, R := R, pt := pt
    act := by
      intro r A x
      obtain ⟨g,rfl⟩ := sur A
      change r*x ∈ S (q (r*g)) ↔ x ∈ S (q g)
      simp [hs, mul_assoc]
    conj := by
      intro r A x
      change (r*x*r⁻¹) • (r • A) = r • A ↔ x • A = A
      simp [mul_smul]
    fix := fun _ _ he => he
    cv := by
      intro A
      obtain ⟨g,rfl⟩ := sur A
      rw [hs]
      exact (h.toBlocks.shift g).rail.cv
    sep := by
      intro A C hc x y v w hx hy hv hw
      obtain ⟨g,rfl⟩ := sur A
      obtain ⟨b,rfl⟩ := sur C
      rw [hs] at hx hy hv hw
      exact h.separated (fun he => hc (QuotientGroup.eq.mpr he)) hx hy hv hw
    compact := ⟨_,wrap⟩
    L := 900000000*B
    big := by change 100000000*B ≤ _; omega
    jump := by
      intro A r hr hn
      obtain ⟨g,rfl⟩ := sur A
      obtain ⟨n,he⟩ := (stab g r).mp hr
      have hne : n ≠ 0 := by
        intro e
        rw [e,zpow_zero] at he
        exact hn (mul_right_cancel ((inv_mul_eq_one.mp he.symm).symm.trans (one_mul g).symm))
      rw [hs]
      rintro _ ⟨i,rfl⟩
      have ht := h.far i n hne
      rw [h.move,he] at ht
      change 900000000*B ≤ s.d (g*p i) (r*(g*p i))
      rw [← s.left g] at ht; simpa [mul_assoc] using ht
  }
  refine ⟨u.walls.ker,inferInstance,u.walls.sub (A := q 1) ((stab ..).mpr ⟨1,by simp⟩),
    u.quotient,u.torsion tf (fun _ _ he => he) ?_,?_⟩
  · intro A x hx y hy
    obtain ⟨r,hr,hd⟩ := wrap A x hx y hy
    exact ⟨r,hr,show 5*s.d x (r*y) ≤ 3*(900000000*B) by omega⟩
  · intro x hx hn
    have hh : 90000000*B ≤ s.d 1 x := u.protect hx hn
    omega
end Pattern

namespace Space
variable {s : Space G} {a : G}

lemma lengths (ha : s.fast a) (r : ℤ) (hr : 0 ≤ r) :
    ∃ n : ℕ, r ≤ s.d 1 (a^n) ∧ s.d 1 (a^n) ≤ r + s.d 1 a := by
  classical
  have he : ∃ n : ℕ, r ≤ s.d 1 (a^n) := by
    refine ⟨r.toNat,?_⟩
    have := ha.far (r.toNat : ℤ)
    rw [zpow_natCast,abs_of_nonneg (Int.natCast_nonneg _)] at this
    omega
  refine ⟨_,Nat.find_spec he,?_⟩
  have := s.pos 1 a
  cases h : Nat.find he with
  | zero => rw [pow_zero,s.zero]; omega
  | succ n =>
    have hh : ¬ r ≤ s.d 1 (a^n) := Nat.find_min he (by omega)
    rw [pow_succ]
    have ht := s.tri 1 (a^n) (a^n*a)
    have hv : s.d (a^n) (a^n*a) = s.d 1 a := by rw [← s.left (a^n) 1 a,mul_one]
    omega
end Space

namespace Pattern
variable {s : Space G} {H : Subgroup G} (F : Frame G H s)

lemma build {a : G} (ha : a ∈ H) (ha' : s.d 1 a ≤ F.T)
    (hpow : ∀ r : ℤ, 0 ≤ r → ∃ n : ℕ, r ≤ s.d 1 (a^n) ∧ s.d 1 (a^n) ≤ r + s.d 1 a)
    {U : Subgroup G} (hu : a ∈ U)
    {b c g : G} (hb : b ∉ H) (hc : c ∉ H)
    (hb' : s.d 1 b ≤ F.T) (hc' : s.d 1 c ≤ F.T)
    (hbU : b ∈ U) (hcU : c*g⁻¹ ∈ U) :
    ∃ (p : ℤ → G) (B : ℤ), Pattern F p B ∧ F.T < B ∧ p period*g⁻¹ ∈ U := by
  have := s.hp
  have := F.big
  let B := 100000000000000000*F.T
  let height := fun i : ℤ => B + (i%period)* (100000*F.T) + F.T
  have range (i : ℤ) : B + F.T ≤ height i ∧ 100*(height i + 2*F.T) ≤ 101*B := by
    have := mul_nonneg (show 0 ≤ i % period by unfold period; omega)
      (show 0 ≤ 100000*F.T by omega)
    have := mul_le_mul_of_nonneg_right (show i % period ≤ 1000000000 by unfold period; omega)
      (show 0 ≤ 100000*F.T by omega)
    unfold height B
    omega
  choose n hn using fun i => hpow (height i) (by have := range i; unfold B at *; omega)
  let sep := fun i : ℤ => if i % period = period-1 then c else b
  let w := fun i : ℤ => a^(n (i % period)) * sep i
  have hp (i) : w (i+period) = w i := by simp [w,sep]
  obtain ⟨p,h0,hs⟩ := running w
  have hr (i) : p (i+period) = p period*p i := by
    apply extendInt (P := fun i => p (i+period) = p period*p i) _ _ i
    · simp [h0]
    intro k
    rw [show k+1+period = k+period+1 by omega,hs,hs,hp,← mul_assoc (p period) (p k) (w k),mul_left_inj]
  let v := fun i : ℤ => p i * a^(n (i % period))
  have hv (i : ℤ) : p (i+1) = v i * sep i := by rw [hs]; simp [w,v,mul_assoc]
  have hv' (i) : s.d (p (i+1)) (v i) ≤ F.T := by
    rw [hv,s.sym,show s.d (v i) (v i * sep i) = s.d 1 (sep i) by rw [← s.left (v i) 1 (sep i),mul_one]]
    unfold sep
    split <;> assumption
  have hgap (i) : height i - F.T ≤ s.d (p i) (p (i+1)) ∧
      s.d (p i) (p (i+1)) ≤ height i + 2*F.T := by
    obtain ⟨hi,hj⟩ := hn (i%period)
    have he : height (i%period) = height i := by simp [height]
    rw [he,← s.left (p i) 1 (a^_),mul_one] at hi hj
    have := hv' i
    have := s.tri (p i) (p (i+1)) (v i)
    have hh := s.tri (p i) (v i) (p (i+1))
    rw [s.sym (v i)] at hh
    unfold v at *
    omega
  let rec mem (i : ℤ) (hi : 0 ≤ i) (hi' : i < period) : p i ∈ U := by
    by_cases he : i = 0
    · rw [he,h0]; exact U.one_mem
    have ih := mem (i-1) (by omega) (by omega)
    have hh : sep (i-1) = b := by
      unfold sep period
      unfold period at hi'
      rw [if_neg (by omega)]
    have hh' := hv (i-1)
    rw [sub_add_cancel,hh] at hh'
    rw [hh']
    exact U.mul_mem (U.mul_mem ih (U.pow_mem hu _)) hbU
  termination_by i.toNat
  decreasing_by omega
  refine ⟨p,B,⟨⟨?_,?_,?_,?_⟩,h0,hr,?_⟩,by unfold B; omega,?_⟩
  · unfold B; omega
  · intro i
    have := hgap i
    have := range i
    constructor <;> omega
  · intro i
    refine ⟨v i,?_,hv' i⟩
    change (p i)⁻¹*(p i * a^(n (i%period))) ∈ H
    rw [inv_mul_cancel_left]
    exact H.pow_mem ha _
  · intro i he
    have hh : p (i+1) ∈ cos H (p i) := he.symm ▸ own ..
    change (p i)⁻¹ * p (i+1) ∈ H at hh
    rw [hs,inv_mul_cancel_left] at hh
    have hi := (H.mul_mem_cancel_left (H.pow_mem ha (n (i%period)))).mp hh
    unfold sep at hi
    split at hi <;> contradiction
  · intro i j h1 h2
    have := hgap i
    have := hgap j
    unfold height at *
    by_contra he
    rcases lt_or_gt_of_ne he with he|he
    · have hh := mul_le_mul_of_nonneg_right (show i%period+1 ≤ j%period by omega)
        (show 0 ≤ 100000*F.T by omega)
      rw [add_mul,one_mul] at hh
      omega
    have hh := mul_le_mul_of_nonneg_right (show j%period+1 ≤ i%period by omega)
      (show 0 ≤ 100000*F.T by omega)
    rw [add_mul,one_mul] at hh
    omega
  · have hh := hv (period-1)
    have he : sep (period-1) = c := by unfold sep period; rw [if_pos (by omega)]
    rw [sub_add_cancel,he] at hh
    rw [hh,mul_assoc]
    exact U.mul_mem (U.mul_mem (mem _ (by unfold period; omega) (by omega))
      (U.pow_mem hu _)) hcU
end Pattern

/-- 加入一条关系，使指定元素落在非交换对子群的像中，同时保护一个非单位元。 -/
lemma push (s : Space G) (tf : FreeOfTorsion G) (U : Subgroup G)
    {x y : G} (hx : x ∈ U) (hy : y ∈ U) (hxy : x*y ≠ y*x)
    (g d : G) (hd : d ≠ 1) :
    ∃ (K : Subgroup G) (_ : K.Normal), Nonempty (Space (G ⧸ K)) ∧
      FreeOfTorsion (G ⧸ K) ∧ d ∉ K ∧ ∃ z ∈ U, z*g⁻¹ ∈ K := by
  have hx' : x ≠ 1 := fun e => hxy (by simp [e])
  obtain ⟨t,n,h⟩ := s.axial tf hx'
  let a := x^n
  let H := stabil a
  have hm : Mal H := by intro u v r; exact h.mal tf
  have he : ∃ b ∈ U, b ∉ H := by
    by_contra! hn
    exact hxy (h.central tf (hn x hx) (hn y hy))
  obtain ⟨b,hb,hb'⟩ := he
  have he' : ∃ c, c ∉ H ∧ c*g⁻¹ ∈ U := by
    by_cases hg : g ∈ H
    · exact ⟨b*g,fun h' => hb' ((H.mul_mem_cancel_right hg).mp h'), by simpa⟩
    exact ⟨g,hg,by simp⟩
  obtain ⟨c,hc,hc'⟩ := he'
  let w := t.enlarge (100*t.d 1 a) (by have := h.1; have := t.hp; unfold a; omega)
  have hc1 : ∀ z, w.convex (cos H z) := h.cos_cv
  obtain ⟨F,hF⟩ := Frame.make hm hc1 (max (max (t.d 1 a) (t.d 1 d)) (max (t.d 1 b) (t.d 1 c)))
  obtain ⟨p,B,hp,hB,hu⟩ := Pattern.build F (stabil_mem a) (by
    change t.d 1 a ≤ _; omega) (Space.lengths (s := t) h) (U.pow_mem hx n) hb' hc
    (by change t.d 1 b ≤ _; omega) (by change t.d 1 c ≤ _; omega) hb hc'
  obtain ⟨K,hK,hp',ht,hq,hs⟩ := hp.factor tf
  refine ⟨K,hK,ht,hq,fun h' => ?_,g*(p period)⁻¹,?_,?_⟩
  · have hi : B ≤ t.d 1 d := hs d h' hd
    omega
  · simpa using U.inv_mem hu
  · exact hK.conj_mem _ (K.inv_mem hp') g

def Stage {A : Type} [Group A] (d : A) (N : Subgroup A) : Prop :=
  ∃ (G : Type) (_ : Group G) (q : A →* G), q.ker = N ∧
    Nonempty (Space G) ∧ FreeOfTorsion G ∧ q d ≠ 1

namespace Stage
variable {A : Type} [Group A] {d : A} {N : Subgroup A}

lemma normal (hn : Stage d N) : N.Normal := by
  obtain ⟨G,i,q,rfl,_⟩ := hn
  infer_instance

lemma avoids (hn : Stage d N) : d ∉ N := by
  obtain ⟨G,i,q,rfl,_,_,h⟩ := hn
  exact h

lemma root (hn : Stage d N) (x : A) (n : ℕ) (h : 0 < n) (hx : x^n ∈ N) : x ∈ N := by
  obtain ⟨G,i,q,rfl,_,tf,_⟩ := hn
  exact tf _ n h ((map_pow q x n).symm.trans hx)

def hit (N : Subgroup A) (x y z : A) :=
  (x*y)⁻¹*(y*x) ∈ N ∨ ∃ v ∈ Subgroup.closure ({x,y} : Set A), v*z⁻¹ ∈ N

lemma step (hn : Stage d N) (x y z : A) : ∃ M, Stage d M ∧ N ≤ M ∧ hit M x y z := by
  by_cases he : (x*y)⁻¹*(y*x) ∈ N
  · exact ⟨N,hn,le_rfl,Or.inl he⟩
  obtain ⟨G,inst,q,rfl,⟨s⟩,tf,hd⟩ := hn
  have hne : q x * q y ≠ q y * q x := by
    intro e
    apply he
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,e,inv_mul_cancel]
  let U := Subgroup.closure ({x,y} : Set A)
  have hx : x ∈ U := Subgroup.subset_closure (by simp)
  have hy : y ∈ U := Subgroup.subset_closure (by simp)
  obtain ⟨K,hK,hs,ht,hk,v,⟨w,hw,rfl⟩,hv⟩ := push s tf (U.map q)
    (Subgroup.mem_map_of_mem q hx) (Subgroup.mem_map_of_mem q hy) hne (q z) (q d) hd
  let u := (QuotientGroup.mk' K).comp q
  have eq (x : A) : x ∈ u.ker ↔ q x ∈ K := QuotientGroup.eq_one_iff ..
  refine ⟨_,⟨G ⧸ K,inferInstance,u,rfl,hs,ht,fun h => hk ((eq d).mp h)⟩,
    ?_,Or.inr ⟨w,hw,(eq _).mpr (by rwa [map_mul,map_inv])⟩⟩
  intro r hr
  exact (eq _).mpr (by rw [MonoidHom.mem_ker.mp hr]; exact K.one_mem)

end Stage

/-- 枚举三元组。若前两个元素不交换，就把第三个元素送入它们生成的子群。 -/
lemma tower {A : Type} [Group A] [Countable A] (s : Space A) (tf : FreeOfTorsion A)
    (a b : A) (hne : a*b ≠ b*a) : type_of% @OMA.S_mo_296422.main := by
  let d := (a*b)⁻¹*(b*a)
  have hd : d ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  obtain ⟨e,he⟩ := exists_surjective_nat (A × A × A)
  let U := {K : Subgroup A // Stage d K}
  let u0 : U := ⟨(MonoidHom.id A).ker,A,inferInstance,MonoidHom.id A,rfl,⟨s⟩,tf,hd⟩
  have next (i : ℕ) (K : U) : ∃ M : U, K.val ≤ M.val ∧
      Stage.hit M.val (e i).1 (e i).2.1 (e i).2.2 := by
    obtain ⟨M,h,h1,h2⟩ := K.property.step (e i).1 (e i).2.1 (e i).2.2
    exact ⟨⟨M,h⟩,h1,h2⟩
  choose f hf using next
  let p : ℕ → U := Nat.rec u0 f
  let N (i : ℕ) := (p i).val
  have hs : ∀ i, Stage d (N i) := fun i => (p i).property
  have hm : Monotone N := monotone_nat_of_le_succ fun i => (hf i (p i)).1
  have : ∀ i, (N i).Normal := fun i => (hs i).normal
  let L := iSup N
  let q := QuotientGroup.mk' L
  have mem {x} : x ∈ L ↔ ∃ i, x ∈ N i := Subgroup.mem_iSup_of_directed hm.directed_le
  have non : q a*q b ≠ q b*q a := by
    intro h
    have hh : d ∈ L := QuotientGroup.eq.mp (show q (a*b) = q (b*a) by rw [map_mul,map_mul,h])
    obtain ⟨i,hi⟩ := mem.mp hh
    exact (hs i).avoids hi
  have htf : FreeOfTorsion (A ⧸ L) := by
    intro x n hn hx
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective L x
    have hy : y^n ∈ L := (QuotientGroup.eq_one_iff ..).mp ((map_pow q y n).trans hx)
    obtain ⟨i,hi⟩ := mem.mp hy
    exact (QuotientGroup.eq_one_iff ..).mpr (mem.mpr ⟨i,(hs i).root y n hn hi⟩)
  refine ⟨A ⧸ L,inferInstance,?_,fun h => non (h _ _),?_⟩
  · have hc : q a ≠ 1 := fun h => non (by simp [h])
    exact Infinite.of_injective _ (htf.inj hc)
  intro H ht u hu v hv
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L u
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective L v
  by_contra hn
  apply ht
  apply top_unique
  intro w _
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective L w
  obtain ⟨i,hi⟩ := he (x,y,z)
  have hh := (hf i (p i)).2
  rw [hi] at hh
  change Stage.hit (N (i+1)) x y z at hh
  rcases hh with hh|⟨t,ht',hh⟩
  · have hq : q (x*y) = q (y*x) := QuotientGroup.eq.mpr (mem.mpr ⟨i+1,hh⟩)
    rw [map_mul,map_mul] at hq
    exact (hn hq).elim
  · have hsub : Subgroup.closure ({x,y} : Set A) ≤ H.comap q := by
      rw [Subgroup.closure_le,Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hu,hv⟩
    have hq : q (t*z⁻¹) = 1 := (QuotientGroup.eq_one_iff ..).mpr (mem.mpr ⟨i+1,hh⟩)
    rw [map_mul,map_inv,mul_inv_eq_one] at hq
    exact hq ▸ (show q t ∈ H from hsub ht')

namespace Seed
open FreeGroup

abbrev A := FreeGroup Bool
abbrev W := List (Bool × Bool)

lemma len {x : W} (hx : IsReduced x) : FreeGroup.norm (mk x) = x.length := by
  rw [FreeGroup.norm,toWord_mk,hx.reduce_eq]

lemma common (x y : W) (hx : IsReduced x) (hy : IsReduced y) :
    ∃ n : ℕ, n ≤ x.length ∧ n ≤ y.length ∧ x.take n = y.take n ∧
      FreeGroup.norm ((mk x)⁻¹*mk y) + 2*n = x.length + y.length := by
  induction x generalizing y with
  | nil =>
    exact ⟨0,by simp,by simp,by simp,by
      change FreeGroup.norm ((1 : A)⁻¹*mk y) + 2*0 = 0 + y.length
      simp [len hy]⟩
  | cons a x ih =>
    cases y with
    | nil =>
      exact ⟨0,by simp,by simp,by simp,by
        change FreeGroup.norm ((mk (a::x))⁻¹*1) + 2*0 = (a::x).length + 0
        rw [mul_one,FreeGroup.norm_inv_eq,len hx]⟩
    | cons b y =>
      by_cases hab : a = b
      · subst b
        obtain ⟨n,hn,hm,he,h⟩ := ih y (List.IsChain.tail hx) (List.IsChain.tail hy)
        refine ⟨n+1,by simpa,by simpa,by simp [he],?_⟩
        rw [show mk (a::x) = mk [a]*mk x by rw [mul_mk]; rfl,
          show mk (a::y) = mk [a]*mk y by rw [mul_mk]; rfl,
          mul_inv_rev,mul_assoc,inv_mul_cancel_left,List.length_cons,List.length_cons]
        omega
      · have ht : IsReduced (invRev (a::x)) := by
          rw [isReduced_iff_reduce_eq,reduce_invRev,hx.reduce_eq]
        rw [invRev_cons] at ht
        have ha : IsReduced (invRev [a] ++ b :: y) := by
          change IsReduced ((a.1,!a.2)::b::y)
          rw [isReduced_cons_cons]
          exact ⟨fun he => by
            have hne : a.2 ≠ b.2 := fun h => hab (Prod.ext he h)
            cases h1 : a.2 <;> cases h2 : b.2 <;> simp_all only [Bool.not_true,Bool.not_false],hy⟩
        have hr := ht.append_overlap ha (by simp [invRev])
        rw [← invRev_cons] at hr
        exact ⟨0,by simp,by simp,by simp,by rw [inv_mk,mul_mk,len hr]; simp⟩

lemma shortWord (x y : A) (n : ℕ) (hx : n ≤ x.toWord.length) (hy : n ≤ y.toWord.length)
    (h : x.toWord.take n = y.toWord.take n) :
    FreeGroup.norm (x⁻¹*y) + 2*n ≤ x.toWord.length + y.toWord.length := by
  have split (z : A) : mk (z.toWord.take n) * mk (z.toWord.drop n) = z := by
    rw [mul_mk,List.take_append_drop,mk_toWord]
  have h1 : x⁻¹*y = (mk (x.toWord.drop n))⁻¹ * mk (y.toWord.drop n) := by
    calc
      _ = (mk (x.toWord.take n)*mk (x.toWord.drop n))⁻¹ *
          (mk (y.toWord.take n)*mk (y.toWord.drop n)) := by rw [split,split]
      _ = _ := by rw [h,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rw [h1]
  have ht := FreeGroup.norm_mul_le (mk (x.toWord.drop n))⁻¹ (mk (y.toWord.drop n))
  rw [norm_inv_eq] at ht
  have h2 := FreeGroup.norm_mk_le (L₁ := x.toWord.drop n)
  have h3 := FreeGroup.norm_mk_le (L₁ := y.toWord.drop n)
  rw [List.length_drop] at h2 h3
  omega

def road : Road A where
  d x y := FreeGroup.norm (x⁻¹*y)
  pos _ _ := Int.natCast_nonneg _
  zero x := by simp
  sep h := inv_mul_eq_one.mp (by simpa using h)
  sym x y := by rw [← FreeGroup.norm_inv_eq (x := x⁻¹*y),mul_inv_rev,inv_inv]
  tri x y z := by
    have := FreeGroup.norm_mul_le (x⁻¹*y) (y⁻¹*z)
    rw [mul_assoc,mul_inv_cancel_left] at this
    omega
  left g x y := by rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  seg x y k h0 hk := by
    let w := (x⁻¹*y).toWord
    let u := mk (w.take k.toNat)
    let v := mk (w.drop k.toNat)
    have h1 : u*v = x⁻¹*y := by unfold u v w; rw [mul_mk,List.take_append_drop,mk_toWord]
    have hx : x⁻¹*(x*u) = u := inv_mul_cancel_left ..
    have hy : (x*u)⁻¹*y = v := by rw [mul_inv_rev,mul_assoc,← h1,inv_mul_cancel_left]
    have h2 : FreeGroup.norm u ≤ (w.take k.toNat).length := FreeGroup.norm_mk_le
    have h3 : FreeGroup.norm v ≤ (w.drop k.toNat).length := FreeGroup.norm_mk_le
    rw [List.length_take] at h2
    rw [List.length_drop] at h3
    have ht := FreeGroup.norm_mul_le u v
    rw [h1] at ht
    change FreeGroup.norm u ≤ min k.toNat (FreeGroup.norm (x⁻¹*y)) at h2
    change FreeGroup.norm v ≤ FreeGroup.norm (x⁻¹*y) - k.toNat at h3
    refine ⟨x*u,?_,?_⟩
    · rw [hx]; omega
    · rw [hy]; omega

lemma tree (x y z : A) : road.d 1 y + road.d x z ≤
    max (road.d 1 x + road.d y z) (road.d 1 z + road.d x y) := by
  obtain ⟨i,hi,hj,he,h⟩ := common x.toWord y.toWord isReduced_toWord isReduced_toWord
  obtain ⟨k,hk,hl,he',h'⟩ := common y.toWord z.toWord isReduced_toWord isReduced_toWord
  rw [mk_toWord,mk_toWord] at h h'
  have hmin : x.toWord.take (min i k) = z.toWord.take (min i k) := by
    have h1 := congrArg (List.take (min i k)) he
    have h2 := congrArg (List.take (min i k)) he'
    simp only [List.take_take] at h1 h2
    have h3 : min (min i k) i = min i k := by omega
    have h4 : min (min i k) k = min i k := by omega
    simp only [h3,h4] at h1 h2
    exact h1.trans h2
  have := shortWord x z (min i k) (by omega) (by omega) hmin
  simp only [road,inv_one,one_mul,FreeGroup.norm] at *
  omega

def space : Space A where
  toRoad := road
  δ := 1
  hp := by decide
  four a b c d := by
    have h := tree (a⁻¹*b) (a⁻¹*c) (a⁻¹*d)
    simp only [road.left] at h
    rw [← road.move a 1,← road.move a 1,← road.move a 1,mul_one] at h
    omega
  fin := by
    apply road.proper_of_finite
    apply ((Set.finite_singleton (1 : A)).union
      (Set.finite_range (fun b : Bool × Bool => mk [b]))).subset
    intro x hx
    change (FreeGroup.norm ((1:A)⁻¹*x) : ℤ) ≤ 1 at hx
    rw [inv_one,one_mul,FreeGroup.norm] at hx
    cases he : x.toWord with
    | nil => exact Or.inl (toWord_eq_nil_iff.mp he)
    | cons a l =>
      rw [he,List.length_cons] at hx
      obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
      exact Or.inr ⟨a,by change mk [a] = x; rw [← he,mk_toWord]⟩

lemma start : type_of% @OMA.S_mo_296422.main := by
  have : Countable A := (toWord_injective (α := Bool)).countable
  refine tower space (fun _ _ hn => (pow_eq_one_iff_left hn.ne').mp) (of false) (of true) ?_
  intro h
  have hh := congrArg toWord h
  rw [toWord_mul,toWord_mul,toWord_of,toWord_of] at hh
  exact (by decide : reduce ([(false,true)] ++ [(true,true)]) ≠
    reduce ([(true,true)] ++ [(false,true)])) hh

end Seed
end Towers

theorem OMA.solution : type_of% @OMA.S_mo_296422.main := Towers.Seed.start
