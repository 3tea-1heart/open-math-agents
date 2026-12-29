import OMAStatements.S_planar_graph_maximum_track_number

open OMA.S_planar_graph_maximum_track_number

namespace TrackWitness

/- Pupyrev 的外平面图。沿外圈编号，中心三角形为 0,4,8，
三个相邻三角形的顶点为 3,7,11。每条边按小端点在前列出。 -/
abbrev X := Fin 12

def arcs : List (X × X) :=
  [(0,4), (0,3), (3,4), (0,1), (1,3), (1,2), (2,3),
   (4,8), (4,7), (7,8), (4,5), (5,7), (5,6), (6,7),
   (0,8), (8,11), (0,11), (8,9), (9,11), (9,10), (10,11)]

def edge (a b : X) : Prop := (a,b) ∈ arcs ∨ (b,a) ∈ arcs

instance (a b : X) : Decidable (edge a b) := by unfold edge; infer_instance

/- 四轨障碍。用 d 表示中心三角形以外的第四种颜色。
同一对轨道间两条边的端点若各自不同，则严格次序完全相同。 -/
structure Four (c : X → Fin 7) (p : X → ℕ) (d : Fin 7) : Prop where
  palette : ∀ a, c a = c 0 ∨ c a = c 4 ∨ c a = c 8 ∨ c a = d
  proper : ∀ a b, edge a b → c a ≠ c b
  sep : ∀ a b, c a = c b → a ≠ b → p a ≠ p b
  mono : ∀ a b x y, edge a x → edge b y →
    c a = c b → c x = c y → p a < p b → p x ≤ p y

namespace Four

variable {c : X → Fin 7} {p : X → ℕ} {d : Fin 7}

lemma step (h : Four c p d) (a b x y : X) (ab : c a = c b) (xy : c x = c y)
    (cert : a ≠ b ∧ x ≠ y ∧ edge a x ∧ edge b y := by decide) :
    p a < p b ↔ p x < p y := by
  obtain ⟨ne, ne', ax, by'⟩ := cert
  have xa : edge x a := Or.symm ax
  have yb : edge y b := Or.symm by'
  exact ⟨fun e => lt_of_le_of_ne (h.mono a b x y ax by' ab xy e) (h.sep x y xy ne'),
         fun e => lt_of_le_of_ne (h.mono x y a b xa yb xy ab e) (h.sep a b ab ne)⟩

lemma absurdOrder (h : Four c p d) (a b : X) (e : c a = c b)
    (cycle : p a < p b ↔ p b < p a) (ne : a ≠ b := by decide) : False := by
  rcases (h.sep a b e ne).lt_or_gt with lt | gt
  · exact lt_asymm lt (cycle.mp lt)
  · exact lt_asymm gt (cycle.mpr gt)

def rot (x : X) : X := x + 4

lemma rotate (h : Four c p d) : Four (c ∘ rot) (p ∘ rot) d := by
  have adj : ∀ a b, edge a b → edge (rot a) (rot b) := by decide
  have inj : Function.Injective rot := fun _ _ e => add_right_cancel e
  refine ⟨?_, fun a b e => h.proper _ _ (adj a b e),
    fun a b e n => h.sep _ _ e (inj.ne n),
    fun a b x y ax by' => h.mono _ _ _ _ (adj a x ax) (adj b y by')⟩
  intro a
  change c (rot a) = c 4 ∨ c (rot a) = c 8 ∨ c (rot a) = c 0 ∨ c (rot a) = d
  rcases h.palette (rot a) with e | e | e | e
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inr e))

/- 若 3 和 7 共用第四轨，则从这对点可以把次序传到另一对点。
下面的结论同时适用于 11 在第四轨、11 与 4 同轨这两种情况。 -/
lemma throughRight (h : Four c p d) (a : c 3 = d) (b : c 7 = d)
    (u v : X) (uv : c u = c v)
    (cert : u ≠ v ∧ edge 0 u ∧ edge 8 u ∧ edge 5 v := by decide) :
    p 3 < p 7 ↔ p u < p v := by
  have ab := a.trans b.symm
  obtain ⟨n, eu, fu, ev⟩ := cert
  rcases h.palette 5 with e | e | e | e
  · exact (h.step 3 7 0 5 ab e.symm).trans
      (h.step 0 5 u v e.symm uv ⟨by decide, n, eu, ev⟩)
  · exact (h.proper 5 4 (by decide) e).elim
  · have last := h.step 8 5 u v e.symm uv ⟨by decide, n, fu, ev⟩
    rcases h.palette 6 with f | f | f | f
    · exact (h.step 3 7 0 6 ab f.symm).trans ((h.step 0 6 8 5 f.symm e.symm).trans last)
    · exact (h.step 3 7 4 6 ab f.symm).trans ((h.step 4 6 8 5 f.symm e.symm).trans last)
    · exact (h.proper 6 5 (by decide) (f.trans e.symm)).elim
    · exact (h.proper 6 7 (by decide) (f.trans b.symm)).elim
  · exact (h.proper 5 7 (by decide) (e.trans b.symm)).elim

lemma throughLeft (h : Four c p d) (a : c 3 = d) (z : c 11 = c 4)
    (u : X) (uv : c u = c 7) (cert : u ≠ 7 ∧ edge u 1 := by decide) :
    p u < p 7 ↔ p 4 < p 11 := by
  have last (v : X) (vv : c 1 = c v) (ev : edge v 9) :
      p 1 < p v ↔ p 4 < p 11 := by
    have n : (1 : X) ≠ v := by
      rintro rfl
      exact (by decide : ¬ edge 1 9) ev
    rcases h.palette 9 with f | f | f | f
    · exact (h.step 1 v 0 9 vv f.symm ⟨n, by decide, by decide, ev⟩).trans
        (h.step 0 9 4 11 f.symm z.symm)
    · exact (h.proper 9 11 (by decide) (f.trans z.symm)).elim
    · exact (h.proper 9 8 (by decide) f).elim
    · have g := a.trans f.symm
      exact (h.step 1 v 3 9 vv g ⟨n, by decide, by decide, ev⟩).trans (h.step 3 9 4 11 g z.symm)
  rcases h.palette 1 with e | e | e | e
  · exact (h.proper 1 0 (by decide) e).elim
  · refine (h.step u 7 1 4 uv e ⟨cert.1, by decide, cert.2, by decide⟩).trans ?_
    have g := e.trans z.symm
    refine Iff.trans ?_ (last 11 g (by decide))
    rcases h.palette 2 with f | f | f | f
    · exact (h.step 1 4 2 0 e f).trans (h.step 2 0 1 11 f g)
    · exact (h.proper 2 1 (by decide) (f.trans e.symm)).elim
    · exact (h.step 1 4 2 8 e f).trans (h.step 2 8 1 11 f g)
    · exact (h.proper 2 3 (by decide) (f.trans a.symm)).elim
  · exact (h.step u 7 1 8 uv e ⟨cert.1, by decide, cert.2, by decide⟩).trans
      (last 8 e (by decide))
  · exact (h.proper 1 3 (by decide) (e.trans a.symm)).elim

lemma mixed (h : Four c p d) (a : c 3 = d) (z : c 11 = c 4) : False := by
  rcases h.palette 7 with b | b | b | b
  · exact h.absurdOrder 0 7 b.symm
      ((h.throughLeft a z 0 b.symm).trans (h.step 4 11 7 0 z.symm b))
  · exact h.proper 7 4 (by decide) b
  · exact h.proper 7 8 (by decide) b
  · exact h.absurdOrder 4 11 z.symm
      ((h.throughLeft a z 3 (a.trans b.symm)).symm.trans (h.throughRight a b 11 4 z))

lemma first (h : Four c p d) : c 3 = c 8 ∨ c 3 = d := by
  rcases h.palette 3 with e | e | e | e
  · exact (h.proper 3 0 (by decide) e).elim
  · exact (h.proper 3 4 (by decide) e).elim
  · exact Or.inl e
  · exact Or.inr e

lemma impossible (h : Four c p d) : False := by
  have h' := h.rotate
  have h'' := h'.rotate
  have second : c 7 = c 0 ∨ c 7 = d := h'.first
  have third : c 11 = c 4 ∨ c 11 = d := h''.first
  rcases h.first with a | a <;> rcases second with b | b <;> rcases third with z | z
  · exact h.absurdOrder 0 7 b.symm ((h.step 0 7 3 8 b.symm a).trans
      ((h.step 3 8 4 11 a z.symm).trans (h.step 4 11 7 0 z.symm b)))
  · exact h''.mixed z b
  · exact h'.mixed b a
  · exact h'.mixed b a
  · exact h.mixed a z
  · exact h''.mixed z b
  · exact h.mixed a z
  · -- 三个点都在第四轨时，三个点都不能居中。
    have h₁ := h.throughRight a b 11 7 (z.trans b.symm)
    have h₂ : p 7 < p 11 ↔ p 3 < p 11 := h'.throughRight b z 11 7 (a.trans z.symm)
    have h₃ : p 11 < p 3 ↔ p 7 < p 3 := h''.throughRight z a 11 7 (b.trans a.symm)
    have n₁ := h.sep 3 7 (a.trans b.symm) (by decide)
    have n₂ := h.sep 7 11 (b.trans z.symm) (by decide)
    have n₃ := h.sep 11 3 (z.trans a.symm) (by decide)
    omega

end Four

/- 从一条边的两个端点引出 11 个公共邻点。每个公共邻点连接到一份
外平面图的全部 12 个顶点。总顶点数为 2 + 11 × 13 = 145。 -/
abbrev I := Fin 11
abbrev V := Fin 2 ⊕ I ⊕ (I × X)
def hub (a : Fin 2) : V := .inl a
def mid (i : I) : V := .inr (.inl i)
def leaf (i : I) (x : X) : V := .inr (.inr (i,x))

inductive Link : V → V → Prop
  | base : Link (hub 0) (hub 1)
  | left (i) : Link (hub 0) (mid i)
  | right (i) : Link (mid i) (hub 1)
  | spoke (i x) : Link (mid i) (leaf i x)
  | inner (i x y) : (x,y) ∈ arcs → Link (leaf i x) (leaf i y)

def G := SimpleGraph.fromRel Link

lemma increasing : ∀ e ∈ arcs, e.1.val < e.2.val := by
  have h : arcs.all (fun e => decide (e.1.val < e.2.val)) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

lemma outer : ∀ e ∈ arcs, ∀ f ∈ arcs,
    ¬ (e.1.val < f.1.val ∧ f.1.val < e.2.val ∧ e.2.val < f.2.val) := by
  have h : arcs.all (fun e => arcs.all (fun f =>
    decide (¬ (e.1.val < f.1.val ∧ f.1.val < e.2.val ∧ e.2.val < f.2.val)))) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/- 书脊顺序为左端点、11 个连续的块、右端点。块内先排公共邻点，
再按外圈顺序排它所连接的副本。由公共邻点向右的边放在第二页。 -/
def spine : V → ℕ
  | .inl a => 144 * a.val
  | .inr (.inl i) => 13 * i.val + 1
  | .inr (.inr (i,x)) => 13 * i.val + 2 + x.val

def page : V → V → Bool
  | .inr (.inl _), _ => true
  | _, _ => false

lemma spine_inj : Function.Injective spine := by
  rintro (a | i | ⟨i,x⟩) (b | j | ⟨j,y⟩) h <;>
    simp only [spine, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h ⊢ <;> try omega
  fin_cases a <;> simp at h <;> omega

lemma forward {a b : V} (e : Link a b) : spine a < spine b := by
  cases e with
  | inner i x y h =>
    have hxy : x.val < y.val := increasing (x,y) h
    simp only [spine, leaf]
    omega
  | _ => simp [spine, hub, mid, leaf] <;> omega

lemma adj {a b : V} (e : Link a b) : G.Adj a b :=
  ⟨fun eq => (forward e).ne (congrArg spine eq), Or.inl e⟩

lemma orient {a b : V} (e : G.Adj a b) (lt : spine a < spine b) : Link a b :=
  e.2.resolve_right (fun r => lt_asymm lt (forward r))

lemma book : HasTwoPageEmbedding G := by
  refine ⟨spine, page, spine_inj, ?_⟩
  intro a b c d ab cd ac cb bd
  have e := orient ab (ac.trans cb)
  have f := orient cd (cb.trans bd)
  cases e <;> cases f <;> simp [spine, page, hub, mid, leaf] at ac cb bd ⊢ <;> try omega
  rename_i i x y ex j u v eu
  have eq : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with k | k | k <;> omega
  apply outer (x,y) ex (u,v) eu
  change x.val < u.val ∧ u.val < y.val ∧ y.val < v.val
  omega

/- 7 轨布局中，11 个公共邻点只能用 5 条轨道。其中必有 3 个点
在同一轨上。取中间的点，它的副本不能使用两个端点的轨道。 -/
lemma triple (t : I → Fin 7) (p : I → ℕ) (u v : Fin 7) (uv : u ≠ v)
    (avoid : ∀ i, t i ≠ u ∧ t i ≠ v)
    (sep : ∀ i j, t i = t j → p i = p j → i = j) :
    ∃ i j k, t i = t j ∧ t j = t k ∧ p i < p j ∧ p j < p k := by
  let s := ({u,v} : Finset (Fin 7))ᶜ
  have hs : s.card = 5 := by simp [s, Finset.card_compl, uv]
  have maps : ∀ i ∈ (Finset.univ : Finset I), t i ∈ s := by
    intro i _
    simp [s, (avoid i).1, (avoid i).2]
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n := 2) maps (by rw [hs, Finset.card_univ, Fintype.card_fin]; decide)
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := Finset.two_lt_card_iff.mp hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  have a := hi.trans hj.symm
  have b := hj.trans hk.symm
  have c := hi.trans hk.symm
  have n₁ : p i ≠ p j := fun e => ij (sep i j a e)
  have n₂ : p j ≠ p k := fun e => jk (sep j k b e)
  have n₃ : p i ≠ p k := fun e => ik (sep i k c e)
  rcases n₁.lt_or_gt with e | e
  · rcases n₂.lt_or_gt with f | f
    · exact ⟨i,j,k,a,b,e,f⟩
    · rcases n₃.lt_or_gt with g | g
      · exact ⟨i,k,j,c,b.symm,g,f⟩
      · exact ⟨k,i,j,c.symm,a,g,e⟩
  · rcases n₃.lt_or_gt with g | g
    · exact ⟨j,i,k,a.symm,c,e,g⟩
    · rcases n₂.lt_or_gt with f | f
      · exact ⟨j,k,i,b,c.symm,f,g⟩
      · exact ⟨k,j,i,b.symm,a.symm,f,e⟩

lemma innerAdj (i : I) (x y : X) (e : edge x y) : G.Adj (leaf i x) (leaf i y) := by
  rcases e with e | e
  · exact adj (.inner i x y e)
  · exact (adj (.inner i y x e)).symm

lemma noSeven : ¬ HasTrackLayout G 7 := by
  rintro ⟨t,p,proper,sep,mono⟩
  have uv := proper _ _ (adj .base)
  have left (i : I) := (adj (.left i)).symm
  have right (i : I) := adj (.right i)
  obtain ⟨i,j,k,a,b,l,r⟩ := triple (fun i => t (mid i)) (fun i => p (mid i))
    _ _ uv (fun i => ⟨proper _ _ (left i), proper _ _ (right i)⟩)
    (fun i j e f => by simpa [mid] using sep _ _ e f)
  have exclude (x : X) (z : Fin 2) (ez : ∀ m, G.Adj (mid m) (hub z)) :
      t (leaf j x) ≠ t (hub z) := by
    intro h
    have le := mono _ _ _ _ (ez i) (adj (.spoke j x)) a h.symm l
    have ge := mono _ _ _ _ (adj (.spoke j x)) (ez k) b h r
    have eq := sep _ _ h (le_antisymm ge le)
    simp [leaf, hub] at eq
  let c := fun x => t (leaf j x)
  have proper' : ∀ x y, edge x y → c x ≠ c y :=
    fun x y e => proper _ _ (innerAdj j x y e)
  let s := ({t (hub 0), t (hub 1), t (mid j)} : Finset (Fin 7))ᶜ
  have h0 := proper _ _ (left j)
  have h1 := proper _ _ (right j)
  have hs : s.card = 4 := by
    simp [s, Finset.card_compl, uv, h0.symm, h1.symm]
  have mem (x : X) : c x ∈ s := by
    simp [s, c, exclude x 0 left, exclude x 1 right, (proper _ _ (adj (.spoke j x))).symm]
  let tri : Finset (Fin 7) := {c 0, c 4, c 8}
  have ht : tri.card = 3 := by
    simp [tri, proper' 0 4 (by decide), proper' 0 8 (by decide), proper' 4 8 (by decide)]
  have sub : tri ⊆ s := by simp [tri, Finset.insert_subset_iff, mem]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp
    (show (s \ tri).card = 1 by rw [Finset.card_sdiff_of_subset sub, hs, ht])
  apply Four.impossible (c := c) (p := fun x => p (leaf j x)) (d := d)
  refine ⟨?_, proper', ?_, ?_⟩
  · intro x
    by_cases e : c x ∈ tri
    · simp only [tri, Finset.mem_insert, Finset.mem_singleton] at e
      exact e.imp_right (fun f => f.imp_right Or.inl)
    · have hx := Finset.mem_sdiff.mpr ⟨mem x, e⟩
      rw [hd, Finset.mem_singleton] at hx
      exact Or.inr (Or.inr (Or.inr hx))
  · intro x y e n f
    exact n (by simpa [leaf] using sep _ _ e f)
  · intro w x y z wy xz
    exact mono _ _ _ _ (innerAdj j w y wy) (innerAdj j x z xz)

/- 外平面图的一个五轨布局，按轨列出如下。
   [7,9,0,2], [6,4,1], [5,8,3], [11], [10]。
   逐条检查 21 条边及边对，含第二条边反向的情形。 -/
def shade : X → Fin 5 := ![0,1,0,2,1,2,1,0,2,0,4,3]
def rank : X → Fin 4 := ![2,2,3,2,1,0,0,0,1,1,0,0]

lemma distinct : ∀ x y, (shade x).val = (shade y).val →
    (rank x).val = (rank y).val → x = y := by decide

lemma colored : ∀ e ∈ arcs, (shade e.1).val ≠ (shade e.2).val := by
  have h : arcs.all (fun e => decide ((shade e.1).val ≠ (shade e.2).val)) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

abbrev consistent (x y u v : X) : Prop :=
  (shade x).val = (shade u).val → (shade y).val = (shade v).val →
    ((rank x).val < (rank u).val → (rank y).val ≤ (rank v).val) ∧
    ((rank y).val < (rank v).val → (rank x).val ≤ (rank u).val)

lemma localOrder : ∀ e ∈ arcs, ∀ f ∈ arcs,
    consistent e.1 e.2 f.1 f.2 ∧ consistent e.1 e.2 f.2 f.1 := by
  have h : arcs.all (fun e => arcs.all (fun f =>
    decide (consistent e.1 e.2 f.1 f.2 ∧ consistent e.1 e.2 f.2 f.1))) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/- 前五轨依副本编号依次拼接。第六轨放公共邻点，最后两轨各放一个端点。 -/
def code : V → ℕ
  | .inl a => 6 + a.val
  | .inr (.inl _) => 5
  | .inr (.inr (_,x)) => (shade x).val

def place : V → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i.val
  | .inr (.inr (i,x)) => 4 * i.val + (rank x).val

lemma bounded (a : V) : code a < 8 := by
  rcases a with a | i | ⟨i,x⟩ <;> simp only [code] <;> omega

lemma separate (a b : V) (h : code a = code b) (e : place a = place b) : a = b := by
  rcases a with a | i | ⟨i,x⟩ <;> rcases b with b | j | ⟨j,y⟩ <;>
    simp only [code, place, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h e ⊢ <;>
    try omega
  have ij : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with k | k | k <;> omega
  exact ⟨ij, congrArg Fin.val (distinct x y h (by omega))⟩

lemma properLink {a b : V} (e : Link a b) : code a ≠ code b := by
  cases e with
  | inner i x y h => exact colored (x,y) h
  | _ => simp [code, hub, mid, leaf] <;> omega

def good (a b c d : V) : Prop :=
  code a = code c → code b = code d →
    (place a < place c → place b ≤ place d) ∧ (place b < place d → place a ≤ place c)

lemma goodCopy (i j : I) (x y u v : X) (h : consistent x y u v) :
    good (leaf i x) (leaf i y) (leaf j u) (leaf j v) := by
  intro a b
  have ht := h a b
  simp only [place, leaf]
  rcases lt_trichotomy i.val j.val with e | e | e <;> omega

lemma goodLink {a b c d : V} (e : Link a b) (f : Link c d) :
    good a b c d ∧ good a b d c := by
  cases e <;> cases f
  case inner.inner i x y ex j u v eu =>
    obtain ⟨h,k⟩ := localOrder (x,y) ex (u,v) eu
    exact ⟨goodCopy i j x y u v h, goodCopy i j x y v u k⟩
  all_goals simp [good, code, place, hub, mid, leaf] <;> omega

lemma eight : HasTrackLayout G 8 := by
  refine ⟨fun a => ⟨code a, bounded a⟩, place, ?_, ?_, ?_⟩
  · intro a b e he
    have h : code a = code b := congrArg Fin.val he
    rcases e.2 with f | f
    · exact properLink f h
    · exact properLink f h.symm
  · intro a b e
    exact separate a b (congrArg Fin.val e)
  · intro a b c d e f h k
    have ac : code a = code c := congrArg Fin.val h
    have bd : code b = code d := congrArg Fin.val k
    rcases e.2 with e | e <;> rcases f.2 with f | f
    · exact ((goodLink e f).1 ac bd).1
    · exact ((goodLink e f).2 ac bd).1
    · exact ((goodLink e f).2 bd ac).2
    · exact ((goodLink e f).1 bd ac).2

lemma least : IsLeast {k : ℕ | HasTrackLayout G k} 8 := by
  refine ⟨eight, ?_⟩
  rintro k ⟨t,p,proper,sep,mono⟩
  by_contra! lt
  have le : k ≤ 7 := by omega
  apply noSeven
  refine ⟨Fin.castLE le ∘ t, p, ?_, ?_, ?_⟩
  · exact fun a b e => (Fin.castLE_injective le).ne (proper a b e)
  · exact fun a b e => sep a b (Fin.castLE_injective le e)
  · exact fun a b c d e f h k' =>
      mono a b c d e f (Fin.castLE_injective le h) (Fin.castLE_injective le k')

end TrackWitness

theorem OMA.solution : type_of% @OMA.S_planar_graph_maximum_track_number.main := by
  exact ⟨TrackWitness.V, TrackWitness.G, inferInstance, TrackWitness.book, TrackWitness.least⟩
