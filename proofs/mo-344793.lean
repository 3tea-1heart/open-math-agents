import OMAStatements.S_mo_344793

namespace OMA.S_mo_344793

-- 三种单顶点图。每收缩一个自环，顶点亏格增加一。
private def single : StableGraph where
  V := Unit
  E := Unit
  hasEdge := ⟨()⟩
  tip := fun _ _ => ()
  weight := fun _ => 4
  stable := by decide
  genus := by decide
  degree := by decide
  parity := by intro s; simp; cases s () <;> decide
  noBridge := by intros; rfl

private def rose : StableGraph where
  V := Unit
  E := Bool
  hasEdge := ⟨false⟩
  tip := fun _ _ => ()
  weight := fun _ => 4
  stable := by decide
  genus := by decide
  degree := by decide
  parity := by intro s; simp; cases s () <;> decide
  noBridge := by intros; rfl

private def triple : StableGraph where
  V := Unit
  E := Fin 3
  hasEdge := ⟨0⟩
  tip := fun _ _ => ()
  weight := fun _ => 4
  stable := by decide
  genus := by decide
  degree := by decide
  parity := by intro s; simp; cases s () <;> decide
  noBridge := by intros; rfl

-- 两个亏格 1 的顶点以两条平行边相连。
private def banana : StableGraph where
  V := Bool
  E := Bool
  hasEdge := ⟨false⟩
  tip := fun _ b => b
  weight := fun _ => 2
  stable := by decide
  genus := by decide
  degree := by decide
  parity := by decide
  noBridge := by decide

-- 把其中一个顶点的亏格改为自环，得到一个三边退化。
private def expanded : StableGraph where
  V := Bool
  E := Option Bool
  hasEdge := ⟨none⟩
  tip := fun i b => match i with | none => false | some _ => b
  weight := fun _ => 2
  stable := by decide
  genus := by decide
  degree := by decide
  parity := by decide
  noBridge := by decide

private def project (X : StableGraph) (e : X.E) (b : Bool) : Contraction X single where
  vertex := fun _ => ()
  keep := fun _ => e
  injective := by intro _ _ _; rfl
  flip := fun _ => b
  incidence := by intros; rfl
  collapse := by intros; rfl
  connected := by
    intro s hs v w _
    exact X.noBridge e s (fun i hi => hs i (fun _ => Ne.symm hi)) v w
  volume := by
    rintro ⟨⟩
    change (∑ v, if () = () then X.weight v else 0) = 4
    simp [X.genus]

-- 删除 e、f 后的连通性。
private def Together (X : StableGraph) (e f : X.E) : Prop :=
  ∀ s : X.V → Bool, (∀ i, i ≠ e → i ≠ f → s (X.tip i false) = s (X.tip i true)) →
    ∀ v w, s v = s w

private def pairOf {α : Type} (e f : α) (b : Bool) : α := if b then f else e

private lemma pairInj {α : Type} {e f : α} (h : e ≠ f) :
    Function.Injective (pairOf e f) := by
  intro a b
  cases a <;> cases b <;> simp [pairOf, h, Ne.symm h]

private def toRose (X : StableGraph) (e f : X.E) (hne : e ≠ f)
    (hc : Together X e f) (a b : Bool) : Contraction X rose where
  vertex := fun _ => ()
  keep := pairOf e f
  injective := pairInj hne
  flip := pairOf a b
  incidence := by intros; rfl
  collapse := by intros; rfl
  connected := by
    intro s hs v w _
    apply hc s _ v w
    intro i hi hj
    apply hs
    rintro (_ | _)
    · exact Ne.symm hi
    · exact Ne.symm hj
  volume := by
    rintro ⟨⟩
    change (∑ v, if () = () then X.weight v else 0) = 4
    simp [X.genus]

-- 两条割边的每一侧权都为 2，因而收缩后两端亏格恰为 1。
private lemma cutVolume (X : StableGraph) (e f : X.E) (hne : e ≠ f) (s : X.V → Bool)
    (hs : ∀ i, i ≠ e → i ≠ f → s (X.tip i false) = s (X.tip i true))
    (he : s (X.tip e false) ≠ s (X.tip e true))
    (hf : s (X.tip f false) ≠ s (X.tip f true)) :
    ∀ b : Bool, (∑ v, if s v = b then X.weight v else 0) = 2 := by
  classical
  have hcut : (Finset.univ.filter fun i => s (X.tip i false) ≠ s (X.tip i true)) =
      ({e, f} : Finset X.E) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h : i = e
    · simp [h, he]
    by_cases k : i = f
    · simp [k, hf]
    simp [h, k, hs i h k]
  have hp := X.parity s
  rw [hcut, Finset.card_pair hne] at hp
  let mass (b : Bool) := ∑ v, if s v = b then X.weight v else 0
  change mass true % 2 = 2 % 2 at hp
  have pos : ∀ b, 0 < mass b := by
    intro b
    have hit : ∀ x y b : Bool, x ≠ y → x = b ∨ y = b := by decide
    have hex : ∃ v, s v = b := by
      rcases hit _ _ b he with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨v, hv⟩ := hex
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨v, Finset.mem_univ _, by simp [hv, X.stable v]⟩
  have total : mass true + mass false = 4 := by
    unfold mass
    rw [← Finset.sum_add_distrib, ← X.genus]
    apply Finset.sum_congr rfl
    intro v _
    cases s v <;> simp
  have ht := pos true
  have hf' := pos false
  intro b
  change mass b = 2
  cases b <;> omega

private lemma splitPair (X : StableGraph) (e f : X.E) (hne : e ≠ f)
    (hc : ¬ Together X e f) :
    ∃ u : Contraction X banana, u.keep false = e ∧ u.keep true = f := by
  unfold Together at hc
  push Not at hc
  obtain ⟨s, hs, x, y, hxy⟩ := hc
  have he : s (X.tip e false) ≠ s (X.tip e true) := by
    intro h
    apply hxy
    apply X.noBridge f s _ x y
    intro i hi
    by_cases k : i = e
    · rwa [k]
    exact hs i k hi
  have hf : s (X.tip f false) ≠ s (X.tip f true) := by
    intro h
    apply hxy
    apply X.noBridge e s _ x y
    intro i hi
    by_cases k : i = f
    · rwa [k]
    exact hs i hi k
  refine ⟨{
    vertex := s
    keep := pairOf e f
    injective := pairInj hne
    flip := fun i => s (X.tip (pairOf e f i) false)
    incidence := ?_
    collapse := ?_
    connected := ?_
    volume := cutVolume X e f hne s hs he hf
  }, rfl, rfl⟩
  · have orient : ∀ (t : Bool → Bool), t false ≠ t true → ∀ b : Bool,
        t (b ^^ t false) = b := by decide
    intro i b
    apply orient (fun a => s (X.tip (pairOf e f i) a)) _ b
    cases i
    · exact he
    · exact hf
  · intro i hi
    exact hs i (Ne.symm (hi false)) (Ne.symm (hi true))
  · intro t ht v w hvw
    have outside : ∀ i, i ≠ e → i ≠ f → t (X.tip i false) = t (X.tip i true) := by
      intro i hi hj
      apply ht
      rintro (_ | _)
      · exact Ne.symm hi
      · exact Ne.symm hj
    by_cases h : t (X.tip e false) = t (X.tip e true)
    · apply X.noBridge f t _ v w
      intro i hi
      by_cases k : i = e
      · rwa [k]
      exact outside i k hi
    -- 两个非恒定着色同时跨过 e，异或后至多跨过 f。
    have same : (t v ^^ s v) = (t w ^^ s w) := by
      apply X.noBridge f (fun z => t z ^^ s z) _ v w
      intro i hi
      by_cases k : i = e
      · rw [k]
        have aux : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) := by decide
        exact aux _ _ _ _ h he
      rw [hs i k hi, outside i k hi]
    rw [hvw] at same
    have cancel : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b := by decide
    exact cancel _ _ _ same

private def shrinkLoop : Contraction expanded banana where
  vertex := fun v => v
  keep := fun i => some i
  injective := fun _ _ h => Option.some.inj h
  flip := fun _ => false
  incidence := by intro i b; cases b <;> rfl
  collapse := by
    intro e he
    cases e with
    | none => rfl
    | some i => exact (he i rfl).elim
  connected := by intro s _ v w h; exact congrArg s h
  volume := by decide

private lemma loopPair (i : Bool) : Together expanded (some i) none := by
  intro s hs v w
  have ht : s false = s true :=
    hs (some (!i)) (by change some (!i) ≠ some i; cases i <;> decide)
      (by change some (!i) ≠ (none : Option Bool); simp)
  cases v <;> cases w
  · rfl
  · exact ht
  · exact ht.symm
  · rfl

section
variable {G : Type} [Group G] (c : ∀ {X Y : StableGraph}, Contraction X Y → G)
variable (hc : ∀ {X Y Z : StableGraph} (f : Contraction X Y) (g : Contraction Y Z)
    (h : Contraction X Z), h.vertex = g.vertex ∘ f.vertex →
    h.keep = f.keep ∘ g.keep → (∀ i, h.flip i = (g.flip i ^^ f.flip (g.keep i))) →
    c h = c f * c g)
include hc

private lemma compProject {X Y : StableGraph} (u : Contraction X Y) (i : Y.E) (b : Bool) :
    c (project X (u.keep i) (b ^^ u.flip i)) = c u * c (project Y i b) :=
  hc u (project Y i b) _ rfl rfl (fun _ => rfl)

-- 在三自环图上比较 (0,1)、(0,2)、(1,2) 三次收缩。
-- 前两次有共同的第一条边，左乘因子相等。第三次即可消去这一因子。
private lemma roseEq :
    c (project rose false false) = c (project rose true false) := by
  have factor : ∀ i j : Fin 3, i ≠ j → ∃ a : G,
      c (project triple i false) = a * c (project rose false false) ∧
      c (project triple j false) = a * c (project rose true false) := by
    intro i j h
    let u := toRose triple i j h (by intro _ _ _ _; rfl) false false
    exact ⟨c u, compProject c hc u false false, compProject c hc u true false⟩
  obtain ⟨a, ha, ha'⟩ := factor 0 1 (by decide)
  obtain ⟨b, hb, hb'⟩ := factor 0 2 (by decide)
  obtain ⟨d, hd, hd'⟩ := factor 1 2 (by decide)
  have hab : a = b := mul_right_cancel (ha.symm.trans hb)
  subst b
  exact mul_left_cancel (hd.symm.trans (ha'.trans (hb'.symm.trans hd')))

private lemma togetherEq (X : StableGraph) (e f : X.E) (hne : e ≠ f)
    (h : Together X e f) (a b : Bool) :
    c (project X e a) = c (project X f b) := by
  let u := toRose X e f hne h a b
  have hl := compProject c hc u false false
  have hr := compProject c hc u true false
  rw [Bool.false_xor, roseEq c hc] at hl
  rw [Bool.false_xor] at hr
  exact hl.trans hr.symm

-- 先在三边图中分别与自环比较，再下降到平行边图。
private lemma bananaEq (a b : Bool) :
    c (project banana false a) = c (project banana true b) := by
  have aux (i : Bool) (d : Bool) :
      c shrinkLoop * c (project banana i d) = c (project expanded none false) := by
    refine (compProject c hc shrinkLoop i d).symm.trans ?_
    exact togetherEq c hc expanded (some i) none (by change some i ≠ (none : Option Bool); simp)
      (loopPair i) (d ^^ false) false
  exact mul_left_cancel ((aux false a).trans (aux true b).symm)

private lemma distinctEq (X : StableGraph) (e f : X.E) (hne : e ≠ f) (a b : Bool) :
    c (project X e a) = c (project X f b) := by
  by_cases h : Together X e f
  · exact togetherEq c hc X e f hne h a b
  obtain ⟨u, he, hf⟩ := splitPair X e f hne h
  have hl := compProject c hc u false (a ^^ u.flip false)
  have hr := compProject c hc u true (b ^^ u.flip true)
  have twice : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := by decide
  rw [he, twice, bananaEq c hc _ (b ^^ u.flip true)] at hl
  rw [hf, twice] at hr
  exact hl.trans hr.symm

-- 单边图的半边交换也由双自环图中的比较消去。
private lemma projectEq (X : StableGraph) (e f : X.E) (a b : Bool) :
    c (project X e a) = c (project X f b) := by
  by_cases h : e = f
  · subst f
    have hs : c (project single () a) = c (project single () b) := by
      have aux (d : Bool) :
          c (project rose false false) * c (project single () d) =
            c (project rose true false) := by
        refine (compProject c hc (project rose false false) () d).symm.trans ?_
        exact distinctEq c hc rose false true Bool.false_ne_true (d ^^ false) false
      exact mul_left_cancel ((aux a).trans (aux b).symm)
    have hl := compProject c hc (project X e false) () a
    have hr := compProject c hc (project X e false) () b
    rw [hs] at hl
    simpa only [project, Bool.xor_false] using hl.trans hr.symm
  exact distinctEq c hc X e f h a b

end
end OMA.S_mo_344793

open OMA.S_mo_344793

theorem OMA.solution : type_of% @OMA.S_mo_344793.main := by
  intro G inst c hc
  let edge (X : StableGraph) := Classical.choice X.hasEdge
  refine ⟨fun X => c (project X (edge X) false), ?_⟩
  intro X Y u
  apply eq_mul_inv_iff_mul_eq.mpr
  exact (compProject c hc u (edge Y) false).symm.trans (projectEq c hc X _ _ _ _)
