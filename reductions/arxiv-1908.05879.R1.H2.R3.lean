import OMAReductions.R_arxiv_1908_05879_R1

/-!
# Multiset dimension of trees, reduction to tied arms at a vertex

The two open statements below are about rooted pieces of the ambient tree.
A piece contains the path from its root to every member. ED means that equal
levels are separated. An active marking has ED and marks a deepest vertex.

The smaller-piece hypotheses in both statements are supplied by strong
induction on the number of vertices of the piece. A fork has two different
directions attaining the height. At height k+1 the cut c-b removes a tall arm
rooted at b, leaving another tall arm on the c side. For every such cut and
every pair of active markings within the joint budget, the b arm must tie
some other arm in both its last two level counts. The cases differ according
to whether the c side of some cut still has a fork of the same height.

The proof includes the one-sided estimate, the path and height-one cases,
the two-bin obstruction, and the central-edge argument for odd diameter.

Source: Hafidh et al., arXiv:1908.05879, Conjecture 2. Statement by @faddat.
Uses the tree lemmas in R1 by @dynamicwebpaige. Mathematical ideas from the
rooted transfer of @Ho2ru, the distance-bin and parity discussions by
@Cameron-Lyons, @mariebks, @mattk7, @zhoubobby and @BeiningWu, and earlier
work by q1, v2, u2, x3, a135508 and o2. No enumerations are used.
-/
-- uses note #3109861
-- uses note #2594900
-- uses note #2932750
-- uses note #2932664
-- uses note #2901595

namespace OMA.R_arxiv_1908_05879_R1_H2_R3
open SimpleGraph Finset OMA.R_arxiv_1908_05879_R1 OMA.S_arxiv_1908_05879
variable {V : Type} {G : SimpleGraph V} {c b x y z : V} {S W U : Finset V} {h : ℕ}

/-! ### Geometry of an oriented edge -/
lemma step (T : G.IsTree) (e : G.Adj c b) (x : V) :
    G.dist x c + 1 = G.dist x b ∨ G.dist x b + 1 = G.dist x c := by
  classical
  obtain ⟨p,hp,lp⟩ := T.connected.exists_path_of_dist x c
  obtain ⟨q,hq,lq⟩ := T.connected.exists_path_of_dist x b
  by_cases h : b ∈ p.support
  · right
    have he := T.isAcyclic.path_concat hq hp e.symm h
    rw [he, Walk.length_concat] at lp
    omega
  · left
    have he := (T.existsUnique_path x b).unique (hp.concat h e) hq
    rw [← he, Walk.length_concat] at lq
    omega

lemma across (T : G.IsTree) (e : G.Adj c b)
    (hx : G.dist c x + 1 = G.dist b x) (hy : G.dist b y + 1 = G.dist c y) :
    G.dist x y = G.dist c x + 1 + G.dist b y := by
  have hc := T.connected
  rw [SimpleGraph.dist_comm (u:=c) (v:=x), SimpleGraph.dist_comm (u:=b) (v:=x)] at hx
  rw [SimpleGraph.dist_comm (u:=c) (v:=x)]
  induction n : G.dist b y generalizing y with
  | zero =>
    have := (hc.dist_eq_zero_iff).mp n
    subst y
    omega
  | succ k ih =>
    obtain ⟨p,ep,hp⟩ := exists_adj_dist_eq_pred T n
    have cp : G.dist c p = k+1 := by
      have le := hc.dist_triangle (u := c) (v := p) (w := y)
      have ge := hc.dist_triangle (u := c) (v := b) (w := p)
      rw [dist_eq_one_iff_adj.mpr ep] at le
      rw [dist_eq_one_iff_adj.mpr e] at ge
      omega
    have xp := ih (y := p) (by omega) hp
    rcases step T ep x with he | he
    · omega
    have yp : ∃ q, G.Adj q p ∧ G.dist x q < G.dist x p ∧ G.dist c q < G.dist c y := by
      cases k with
      | zero =>
        have := hc.dist_eq_zero_iff.mp hp
        subst p
        exact ⟨c,e,by omega,by rw [dist_self]; omega⟩
      | succ i =>
        obtain ⟨q,eq,hq⟩ := exists_adj_dist_eq_pred T hp
        have le := hc.dist_triangle (u := c) (v := b) (w := q)
        have ge := hc.dist_triangle (u := x) (v := b) (w := q)
        rw [dist_eq_one_iff_adj.mpr e] at le
        exact ⟨q,eq,by omega,by omega⟩
    obtain ⟨q,eq,qx,qc⟩ := yp
    have := unique_adj_dist_lt T eq.symm ep qx (by omega)
    subst q
    omega

lemma dirs (T : G.IsTree) (e : G.Adj c b) (x : V) :
    G.dist c x + 1 = G.dist b x ∨ G.dist b x + 1 = G.dist c x := by
  rw [SimpleGraph.dist_comm (u:=c) (v:=x), SimpleGraph.dist_comm (u:=b) (v:=x)]
  exact step T e x

lemma par (T : G.IsTree) (x y z : V) :
    (G.dist x y + G.dist y z) % 2 = G.dist x z % 2 := by
  induction n : G.dist x y generalizing y with
  | zero =>
    have := T.connected.dist_eq_zero_iff.mp n
    subst y
    simp
  | succ k ih =>
    obtain ⟨p,ep,hp⟩ := exists_adj_dist_eq_pred T n
    have := ih p hp
    rcases dirs T ep z with he|he <;> omega

lemma atDist (T : G.IsTree) (x y : V) {i : ℕ} (hi : i ≤ G.dist x y) :
    ∃ z, G.dist x z = i ∧ G.dist x z + G.dist z y = G.dist x y := by
  obtain ⟨p,hp,lp⟩ := T.connected.exists_path_of_dist x y
  refine ⟨p.getVert i, ?_⟩
  rw [dist_eq_length_of_isPath T _ (hp.take i), dist_eq_length_of_isPath T _ (hp.drop i),
    Walk.take_length, Walk.drop_length, lp, inf_eq_left.mpr hi]
  omega

@[simp] lemma inSide : x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) ↔ x ∈ S ∧ (G.dist c x + 1 = G.dist b x) := by
  exact mem_filter

lemma center (e : G.Adj c b) : (G.dist c c + 1 = G.dist b c) := by
  simp [dist_eq_one_iff_adj.mpr e.symm]

lemma join (T : G.IsTree) (e : G.Adj c b) (S : Finset V) :
    Disjoint (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) ∧
    (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S).card + (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S).card = S.card ∧
    ∀ x ∈ S, x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) ∨ x ∈ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) := by
  classical
  have d : Disjoint (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) := by
    simp only [Finset.disjoint_left,inSide]
    rintro x ⟨_,h⟩ ⟨_,k⟩
    omega
  have l : ∀ x ∈ S, x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) ∨ x ∈ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) := by
    intro x hx
    simpa [hx] using dirs T e x
  refine ⟨d,?_,l⟩
  rw [← card_union_of_disjoint d]
  exact congrArg card (by ext x; simp [ ← and_or_left, dirs T e x])

/-! ### Restricting and combining equal-level markings -/
lemma restrictG (T : G.IsTree) (e : G.Adj c b) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  ∀ (_ : Ground S c) (_ : b ∈ S),
    Ground (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c ∧ Ground (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b := by
  intro Ground s hb
  constructor
  · refine ⟨inSide.mpr ⟨s.1,center e⟩, ?_⟩
    intro x hx y hy
    obtain ⟨xm,n⟩ := inSide.mp hx
    refine inSide.mpr ⟨s.2 x xm y hy, ?_⟩
    have := T.connected.dist_triangle (u:=b) (v:=y) (w:=x)
    rcases dirs T e y with k|k <;> omega
  · refine ⟨inSide.mpr ⟨hb,center e.symm⟩, ?_⟩
    intro x hx y hy
    obtain ⟨xm,n⟩ := inSide.mp hx
    have := T.connected.dist_triangle (u:=c) (v:=y) (w:=x)
    have ny : G.dist b y + 1 = G.dist c y := by
      rcases dirs T e y with k|k <;> omega
    exact inSide.mpr ⟨s.2 x xm y (by omega),ny⟩

lemma eq_far (T : G.IsTree) (e : G.Adj c b)
    (hx : (G.dist c x + 1 = G.dist b x)) (hy : (G.dist c y + 1 = G.dist b y)) (he : G.dist c x = G.dist c y)
    (hw : ∀ w ∈ W, (G.dist b w + 1 = G.dist c w)) :
    W.val.map (G.dist x) = W.val.map (G.dist y) := by
  refine Multiset.map_congr rfl fun w h => ?_
  rw [across T e hx (hw w h),across T e hy (hw w h),he]

lemma restrictF (T : G.IsTree) (e : G.Adj c b) :
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Feas := fun (S : Finset V) (c : V) =>
    ∃ W ⊆ S, ED S c W
  ∀ (_ : Feas S c),
    Feas (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c ∧ Feas (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b := by
  intro ED Feas f
  classical
  obtain ⟨W,sw,ed⟩ := f
  have j := join T e W
  have de : W.val = (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W).val + (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val := by
    change W.val = ((Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W).disjUnion _ j.1).val
    congr 1
    ext x
    simp only [mem_disjUnion,inSide,← and_or_left,dirs T e x,and_true]
  constructor
  · refine ⟨(Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W),fun x h => inSide.mpr ⟨sw (inSide.mp h).1,(inSide.mp h).2⟩,?_⟩
    intro x hx y hy he hh
    obtain ⟨xm,n⟩ := inSide.mp hx
    obtain ⟨ym,m⟩ := inSide.mp hy
    apply ed x xm y ym he
    rw [de,Multiset.map_add,Multiset.map_add,hh,
      eq_far T e n m he (W:=(Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W)) (fun w hw => (inSide.mp hw).2)]
  · refine ⟨(Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W),fun x h => inSide.mpr ⟨sw (inSide.mp h).1,(inSide.mp h).2⟩,?_⟩
    intro x hx y hy he hh
    obtain ⟨xm,n⟩ := inSide.mp hx
    obtain ⟨ym,m⟩ := inSide.mp hy
    apply ed x xm y ym (by omega)
    rw [de,Multiset.map_add,Multiset.map_add,hh,
      eq_far T e.symm n m he (W:=(Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W)) (fun w hw => (inSide.mp hw).2)]

lemma combine (T : G.IsTree) (e : G.Adj c b) (d : Disjoint W U)
    (w : W ⊆ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S)) (u : U ⊆ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S)) :
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  ∀ (_ : ED (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c W) (_ : ED (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b U)
    (_ : ∀ x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S), ∀ y ∈ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S), G.dist c x = G.dist c y →
      (W.disjUnion U d).val.map (G.dist x) ≠ (W.disjUnion U d).val.map (G.dist y)),
    ED S c (W.disjUnion U d) := by
  intro ED ew eu cross
  intro x hx y hy he hh
  have j := (join T e S).2.2
  rcases j x hx with X|X <;> rcases j y hy with Y|Y
  · apply ew x X y Y he
    change (W.val + U.val).map _ = (W.val + U.val).map _ at hh
    rw [Multiset.map_add,Multiset.map_add,eq_far T e (inSide.mp X).2 (inSide.mp Y).2 he
      (W:=U) (fun a h => (inSide.mp (u h)).2)] at hh
    exact add_right_cancel hh
  · exact False.elim (cross x X y Y he hh)
  · exact False.elim (cross y Y x X he.symm hh.symm)
  · have he' : G.dist b x = G.dist b y := by
      have a := (inSide.mp X).2
      have l := (inSide.mp Y).2
      omega
    apply eu x X y Y he'
    change (W.val + U.val).map _ = (W.val + U.val).map _ at hh
    rw [Multiset.map_add,Multiset.map_add,eq_far T e.symm (inSide.mp X).2 (inSide.mp Y).2 he'
      (W:=W) (fun a h => (inSide.mp (w h)).2)] at hh
    exact add_left_cancel hh

/-- At either of the two highest bins a test misses exactly the marks in its own arm. -/
lemma bin (T : G.IsTree) (e : G.Adj c b) (nx : (G.dist b x + 1 = G.dist c x))
    (H : ∀ w ∈ W, G.dist c w ≤ h) {i : ℕ} (hi : h ≤ i+1) :
    (W.val.map (G.dist x)).count (G.dist c x+i) +
      ((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val.map (G.dist c)).count i = (W.val.map (G.dist c)).count i := by
  classical
  have J := join T e W
  have de : W.val = (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W).val + (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val := by
    change W.val = ((Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W).disjUnion _ J.1).val
    congr 1
    ext a
    simp only [mem_disjUnion,inSide,← and_or_left,dirs T e a,and_true]
  have z0 : ((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val.map (G.dist x)).count (G.dist c x+i) = 0 := by
    rw [Multiset.count_eq_zero]
    intro mem
    obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp mem
    obtain ⟨wm,nw⟩ := inSide.mp hw
    have l := T.connected.dist_triangle (u:=x) (v:=b) (w:=w)
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at l
    have := H w wm
    omega
  have ze : ((Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W).val.map (G.dist x)).count (G.dist c x+i) =
      ((Finset.filter (fun v => G.dist c v + 1 = G.dist b v) W).val.map (G.dist c)).count i := by
    rw [Multiset.count_map,Multiset.count_map]
    congr 1
    apply Multiset.filter_congr
    intro w hw
    rw [across T e.symm nx (inSide.mp hw).2]
    omega
  rw [de,Multiset.map_add,Multiset.map_add,Multiset.count_add,Multiset.count_add,z0,ze,add_zero]

lemma launch (T : G.IsTree) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  ∀ (_ : Ground S c) (_ : x ∈ S) (_ : 1 ≤ G.dist c x),
    ∃ b ∈ S, G.Adj c b ∧ (G.dist b x + 1 = G.dist c x) := by
  intro Ground s hx pos
  obtain ⟨b,hb,eq⟩ := atDist T c x pos
  exact ⟨b,s.2 x hx b eq,dist_eq_one_iff_adj.mp hb,by omega⟩

lemma injective_small (T : G.IsTree) :
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  ∀ (_ : Height S c h) (_ : S.card ≤ h+1)
    (_ : ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S),
    Set.InjOn (G.dist c) ↑S ∧ S.card = h+1 := by
  intro Height H n conv
  classical
  obtain ⟨v,hv,dv⟩ := H.2
  have sub : range (h+1) ⊆ S.image (G.dist c) := by
    intro i hi
    obtain ⟨y,hy,hh⟩ := atDist T c v (i:=i) (by simp at hi; omega)
    exact mem_image.mpr ⟨y,conv v hv y hh,hy⟩
  have h1 := card_le_card sub
  rw [card_range] at h1
  have h2 := card_image_le (f := G.dist c) (s := S)
  exact ⟨card_image_iff.mp (by omega), by omega⟩

lemma far_eq {z' : ℕ} (_T : G.IsTree) (hx : ∃ a ∈ W, G.dist x a = h)
    (hy : ∀ a ∈ W, G.dist y a ≤ z') (eq : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    h ≤ z' := by
  obtain ⟨a,ma,da⟩ := hx
  have m : h ∈ W.val.map (G.dist x) := Multiset.mem_map.mpr ⟨a,ma,da⟩
  rw [eq] at m
  obtain ⟨b,mb,db⟩ := Multiset.mem_map.mp m
  exact db ▸ hy b mb

lemma depth_eq (T : G.IsTree) (H : ∀ a ∈ W, G.dist c a ≤ h)
    (hx : ∃ a ∈ W, G.dist x a = G.dist c x + h)
    (hy : ∃ a ∈ W, G.dist y a = G.dist c y + h)
    (eq : W.val.map (G.dist x) = W.val.map (G.dist y)) : G.dist c x = G.dist c y := by
  have bound : ∀ v a, a ∈ W → G.dist v a ≤ G.dist c v + h := by
    intro v a ha
    have l := T.connected.dist_triangle (u:=v) (v:=c) (w:=a)
    rw [SimpleGraph.dist_comm (u:=v) (v:=c)] at l
    have := H a ha
    omega
  have a := far_eq T hx (bound y) eq
  have b := far_eq T hy (bound x) eq.symm
  omega

/-- Opposite parity of the tests precludes equality for an odd number of marks. -/
lemma odd_sep (T : G.IsTree) (odd : W.card % 2 = 1)
    (p : G.dist x y % 2 = 1) (he : W.val.map (G.dist x) = W.val.map (G.dist y)) : False := by
  have m := congrArg (Multiset.map (fun i : ℕ => i % 2)) he
  simp only [Multiset.map_map, Function.comp_def] at m
  let a := fun w => G.dist x w % 2
  let b := fun w => G.dist y w % 2
  have l : (W.val.map (fun w => a w + b w)).sum = W.card := by
    have eq : W.val.map (fun w => a w + b w) = W.val.map (fun _ => 1) := by
      refine Multiset.map_congr rfl fun w _ => ?_
      have := par T x y w
      unfold a b
      omega
    rw [eq,Multiset.map_const']
    simp
  change W.val.map a = W.val.map b at m
  rw [Multiset.sum_map_add,m] at l
  omega

/-! ### Low height and a uniquely tallest direction -/
lemma short (T : G.IsTree) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Feas := fun (S : Finset V) (c : V) =>
    ∃ W ⊆ S, ED S c W
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  ∀ (_ : Ground S c) (_ : Height S c h)
    (_ : Feas S c) (_ : h = 1),
    ∃ W ⊆ S, c ∉ W ∧ Resolves S W ∧ (∃ x ∈ W, G.dist c x = h) ∧
      W.card + 2*h ≤ S.card + 1 ∧ W.card = 1 := by
  intro Ground Height ED Feas Resolves s H f h1
  classical
  subst h
  obtain ⟨W,sw,ed⟩ := f
  obtain ⟨u,mu,du⟩ := H.2
  have sing : ∀ x ∈ S, x ≠ c → G.dist c x = 1 := by
    intro x mx ne
    have := H.1 x mx
    have := T.connected.pos_dist_of_ne (Ne.symm ne)
    omega
  have leaf : ∀ x ∈ S, x ≠ c → ∀ y ∈ S, y ≠ c → x ≠ y → G.dist x y = 2 := by
    intro x mx nx y my ny ne
    have l := sing x mx nx
    have r := sing y my ny
    have := T.connected.pos_dist_of_ne ne
    rcases dirs T (dist_eq_one_iff_adj.mp l) y with d|d <;> omega
  have d : ∀ x ∈ S, x ≠ c → ∀ y ∈ S, y ≠ c → x ≠ y → (x ∈ W ↔ y ∈ W) → False := by
    intro x mx nx y my ny ne iff
    apply ne
    apply ed x mx y my ((sing x mx nx).trans (sing y my ny).symm)
    by_cases m : x ∈ W
    · have my' := iff.mp m
      let U := (W.erase x).erase y
      have eq : W.val = x ::ₘ y ::ₘ U.val := by
        have l := Multiset.cons_erase (show x ∈ W.val from m)
        have r := Multiset.cons_erase (show y ∈ (W.erase x).val from mem_erase.mpr ⟨ne.symm,my'⟩)
        change x ::ₘ (W.erase x).val = W.val at l
        change y ::ₘ U.val = (W.erase x).val at r
        rw [← l,← r]
      have tail : U.val.map (G.dist x) = U.val.map (G.dist y) := by
        refine Multiset.map_congr rfl fun z hz => ?_
        obtain ⟨yn,zn⟩ := mem_erase.mp hz
        obtain ⟨xn,zm⟩ := mem_erase.mp zn
        by_cases zc : z = c
        · subst z
          rw [SimpleGraph.dist_comm (u:=x), SimpleGraph.dist_comm (u:=y),sing x mx nx,sing y my ny]
        rw [leaf x mx nx z (sw zm) zc xn.symm,leaf y my ny z (sw zm) zc yn.symm]
      rw [eq,Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,
        SimpleGraph.dist_self,SimpleGraph.dist_self,SimpleGraph.dist_comm (u:=x) (v:=y),tail,Multiset.cons_swap]
    · refine Multiset.map_congr rfl fun z hz => ?_
      have xn : x ≠ z := fun h => m (h.symm ▸ (show z ∈ W from hz))
      have yn : y ≠ z := fun h => m (iff.mpr (h.symm ▸ (show z ∈ W from hz)))
      by_cases zc : z = c
      · subst z
        rw [SimpleGraph.dist_comm (u:=x),SimpleGraph.dist_comm (u:=y),sing x mx nx,sing y my ny]
      rw [leaf x mx nx z (sw hz) zc xn,leaf y my ny z (sw hz) zc yn]
  have nu : u ≠ c := by rintro rfl; simp at du
  have cn := s.1
  have size : 2 ≤ S.card := by
    have := card_le_card (show ({u,c} : Finset V) ⊆ S by intro z mz; simp at mz; rcases mz with rfl|rfl <;> assumption)
    simpa [nu] using this
  refine ⟨{u},singleton_subset_iff.mpr mu,by simp [nu.symm],?_,⟨u,by simp,du⟩,by rw [card_singleton];omega,card_singleton _⟩
  intro x mx y my he
  simp only [singleton_val,Multiset.map_singleton,Multiset.singleton_inj] at he
  by_contra ne
  have dx := T.connected.dist_eq_zero_iff (u:=x) (v:=u)
  have dy := T.connected.dist_eq_zero_iff (u:=y) (v:=u)
  have xu : x ≠ u := by grind
  have yu : y ≠ u := by grind
  have xc : x ≠ c := by
    rintro rfl
    have ny : y ≠ x := Ne.symm ne
    have := leaf y my ny u mu nu yu
    omega
  have yc : y ≠ c := by
    rintro rfl
    have := leaf x mx ne u mu nu xu
    omega
  have p := d x mx xc y my yc ne
  have q := d x mx xc u mu nu xu
  have r := d y my yc u mu nu yu
  tauto

lemma height_some (G : SimpleGraph V) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  ∀ (_ : Ground S c),
    ∃ k, Height S c k := by
  intro Ground Height s
  obtain ⟨x,mx,hx⟩ := exists_max_image S (G.dist c) ⟨c,s.1⟩
  exact ⟨_,hx,x,mx,rfl⟩

lemma low_rest (T : G.IsTree) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Cheap := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ c ∉ W ∧ ED S c W ∧ (∃ x ∈ W, G.dist c x = h) ∧
      W.card + h ≤ S.card ∧ (h + 1 < S.card → W.card + h < S.card)
  ∀ (_ : Ground S c) (_ : Height S c h)
    (_ : 0 < h → ∃ W, Cheap S c h W),
    ∃ W ⊆ S, c ∉ W ∧ ED S c W ∧ W.card < S.card ∧
      (1 < S.card → W.card + 1 < S.card) := by
  intro Ground Height ED Cheap s H sparse
  by_cases m : S.card ≤ h+1
  · obtain ⟨i,siz⟩ := injective_small T H m s.2
    exact ⟨∅,empty_subset _,notMem_empty _,fun _ x _ y e _ => i x y e,by rw [card_empty];omega,by rw [card_empty];omega⟩
  have pos : 0 < h := by
    by_contra! eq
    have sub : S ⊆ {c} := by
      intro a ma
      have l := H.1 a ma
      exact mem_singleton.mpr (T.connected.dist_eq_zero_iff.mp (show G.dist c a = 0 by omega)).symm
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨W,w,n,e,_,_,r⟩ := sparse pos
  exact ⟨W,w,n,e,by have := r (by omega);omega,by have := r (by omega);omega⟩

lemma side_budget {k : ℕ} (T : G.IsTree) (e : G.Adj c b) :
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Cheap := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ c ∉ W ∧ ED S c W ∧ (∃ x ∈ W, G.dist c x = h) ∧
      W.card + h ≤ S.card ∧ (h + 1 < S.card → W.card + h < S.card)
  ∀ (_ : Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k)
    (_ : Cheap (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k U) (_ : W ⊆ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S)) (_ : c ∉ W)
    (_ : ED (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c W)
    (_ : W.card < (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S).card)
    (_ : 1 < (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S).card → W.card + 1 < (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S).card)
    (_ : ∀ x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S), G.dist c x ≤ k),
    ∃ A, Cheap S c (k+1) A := by
  intro Height ED Cheap high u w n ew size bonus low
  obtain ⟨su,_,eu,⟨a,ma,da⟩,cu,bu⟩ := u
  have j := join T e S
  have d := j.1.mono w su
  let A := W.disjUnion U d
  have aa : a ∈ A := mem_disjUnion.mpr (.inr ma)
  have ad := (inSide.mp (su ma)).2
  have sb : A ⊆ S := by
    intro z hz
    rcases mem_disjUnion.mp hz with z|z
    · exact (inSide.mp (w z)).1
    · exact (inSide.mp (su z)).1
  have ca : c ∉ A := by
    intro m
    rcases mem_disjUnion.mp m with l|l
    · exact n l
    have := (inSide.mp (su l)).2
    simp at this
  have card : A.card = W.card + U.card := card_disjUnion _ _ _
  have js := j.2.1
  refine ⟨A,sb,ca,combine T e d w su ew eu ?_,⟨a,aa,by omega⟩,by omega,by omega⟩
  intro x hx y hy he eq
  have far := across T e (inSide.mp hx).2 ad
  have bound : ∀ z ∈ A, G.dist y z ≤ G.dist c x + k := by
    intro z hz
    rcases mem_disjUnion.mp hz with m|m
    · have l := T.connected.dist_triangle (u:=y) (v:=c) (w:=z)
      rw [SimpleGraph.dist_comm (u:=y) (v:=c)] at l
      have := low z (w m)
      omega
    · have l := T.connected.dist_triangle (u:=y) (v:=b) (w:=z)
      rw [SimpleGraph.dist_comm (u:=y) (v:=b)] at l
      have r := (inSide.mp hy).2
      have ztop := high.1 z (su m)
      omega
  have := far_eq T ⟨a,aa,far⟩ bound eq
  omega

/-! ### Two tall directions and the necessary tie -/
lemma cheap_pair (T : G.IsTree) {k : ℕ} :
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Good := fun (S : Finset V) (c : V) (h : ℕ) =>
    ∃ W ⊆ S, c ∉ W ∧ Resolves S W ∧ (∃ x ∈ W, G.dist c x = h) ∧ W.card + 2*h ≤ S.card + 1
  let Cut := fun (S : Finset V) (c b : V) (k : ℕ) =>
    b ∈ S ∧ G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k
  let Active := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ ED S c W ∧ ∃ x ∈ W, G.dist c x = h
  ∀ (_ : Height S c (k+1)) (_ : Cut S c b k)
    (_ : Active (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) W)
    (_ : Active (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k U)
    (_ : c ∉ W) (_ : W.card + U.card + 2*(k+1) ≤ S.card + 1) (d : Disjoint W U)
    (_ : ED S c (W.disjUnion U d)),
    Good S c (k+1) := by
  intro Height ED Resolves Good Cut Active H cut w u n budget d ed
  obtain ⟨_,e,_,_⟩ := cut
  obtain ⟨sw,_,a,ma,da⟩ := w
  obtain ⟨su,_,v,mv,dv⟩ := u
  let A := W.disjUnion U d
  have j := join T e S
  have sb : A ⊆ S := by
    intro z hz
    rcases mem_disjUnion.mp hz with z|z
    · exact (inSide.mp (sw z)).1
    · exact (inSide.mp (su z)).1
  have ca : c ∉ A := by
    intro m
    rcases mem_disjUnion.mp m with l|l
    · exact n l
    have := (inSide.mp (su l)).2
    simp at this
  have card : A.card = W.card + U.card := card_disjUnion _ _ _
  have js := j.2.1
  have fa : ∀ x ∈ S, ∃ z ∈ A, G.dist x z = G.dist c x + (k+1) := by
    intro x hx
    rcases j.2.2 x hx with l|l
    · refine ⟨v,mem_disjUnion.mpr (.inr mv),?_⟩
      rw [across T e (inSide.mp l).2 (inSide.mp (su mv)).2]
      omega
    · have t := (inSide.mp l).2
      refine ⟨a,mem_disjUnion.mpr (.inl ma),?_⟩
      rw [across T e.symm t (inSide.mp (sw ma)).2]
      omega
  refine ⟨A,sb,ca,?_,⟨a,mem_disjUnion.mpr (.inl ma),da⟩,by omega⟩
  intro x hx y hy he
  exact ed x hx y hy (depth_eq T (fun w hw => H.1 w (sb hw)) (fa x hx) (fa y hy) he) he

/-- The budget here is joint. A saving in either piece can be spent in the other. -/
lemma must_tie [DecidableEq V] (T : G.IsTree) {k : ℕ} :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Good := fun (S : Finset V) (c : V) (h : ℕ) =>
    ∃ W ⊆ S, c ∉ W ∧ Resolves S W ∧ (∃ x ∈ W, G.dist c x = h) ∧ W.card + 2*h ≤ S.card + 1
  let Cut := fun (S : Finset V) (c b : V) (k : ℕ) =>
    b ∈ S ∧ G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k
  let layers := fun (W : Finset V) (c b : V) (k : ℕ) =>
    (((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val.map (G.dist c)).count (k+1),
     ((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val.map (G.dist c)).count k)
  let Active := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ ED S c W ∧ ∃ x ∈ W, G.dist c x = h
  let Tied := fun (S : Finset V) (c : V) (k : ℕ) =>
    ∀ b, Cut S c b k →
      ∀ W U, Active (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) W → Active (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k U →
      c ∉ W → W.card + U.card + 2*(k+1) ≤ S.card + 1 →
      ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
         layers (W ∪ U) c a k = layers (W ∪ U) c b k
  ∀ (_ : Ground S c)
    (_ : Height S c (k+1)) (_ : ¬ Good S c (k+1)),
    Tied S c k := by
  intro Ground Height ED Resolves Good Cut layers Active Tied s H fail
  intro b cut W U w u n budget
  by_contra no
  have e := cut.2.1
  have d := (join T e S).1.mono w.1 u.1
  apply fail
  apply cheap_pair T H cut w u n budget d
  apply combine T e d w.1 u.1 w.2.1 u.2.1
  intro x hx y hy ex he
  obtain ⟨xm,xn⟩ := inSide.mp hx
  have yn := (inSide.mp hy).2
  have p := yn
  obtain ⟨a,ma,ea,xa⟩ := launch T s xm (by omega)
  have ne : a ≠ b := by
    rintro rfl
    omega
  have high : ∀ z ∈ W ∪ U, G.dist c z ≤ k+1 := by
    intro z mz
    apply H.1
    rcases mem_union.mp mz with m|m
    · exact (inSide.mp (w.1 m)).1
    · exact (inSide.mp (u.1 m)).1
  have un : W.disjUnion U d = W ∪ U := by ext; simp
  rw [un] at he
  have both : ∀ i, k+1 ≤ i+1 →
      ((Finset.filter (fun v => G.dist a v + 1 = G.dist c v) (W ∪ U)).val.map (G.dist c)).count i =
      ((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) (W ∪ U)).val.map (G.dist c)).count i := by
    intro i hi
    have l := bin T ea xa high hi
    rw [ex,he] at l
    exact add_left_cancel (l.trans (bin T e yn high hi).symm)
  exact no ⟨a,ma,ea,ne,Prod.ext (both _ (by omega)) (both _ (by omega))⟩

lemma width (T : G.IsTree) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  ∀ (_ : Ground S c) (_ : Height S c h),
    h+1 ≤ S.card := by
  intro Ground Height s H
  by_cases m : S.card ≤ h+1
  · exact (injective_small T H m s.2).2.ge
  omega

lemma path_fork (T : G.IsTree) {k : ℕ} :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Good := fun (S : Finset V) (c : V) (h : ℕ) =>
    ∃ W ⊆ S, c ∉ W ∧ Resolves S W ∧ (∃ x ∈ W, G.dist c x = h) ∧ W.card + 2*h ≤ S.card + 1
  let Cut := fun (S : Finset V) (c b : V) (k : ℕ) =>
    b ∈ S ∧ G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k
  ∀ (_ : Ground S c)
    (_ : Cut S c b k) (_ : S.card ≤ 2*(k+1)+1),
    Good S c (k+1) := by
  intro Ground Height Resolves Good Cut s cut small
  classical
  obtain ⟨mb,e,hc,hb⟩ := cut
  obtain ⟨sc,sb⟩ := restrictG T e s mb
  have l := width T sc hc
  have r := width T sb hb
  have j := join T e S
  have card := j.2.1
  obtain ⟨ic,cl⟩ := injective_small T hc (by omega) sc.2
  obtain ⟨ib,cr⟩ := injective_small T hb (by omega) sb.2
  obtain ⟨u,mu,du⟩ := hb.2
  have un := (inSide.mp mu).2
  have uc : G.dist c u = k+1 := by omega
  have inside : ∀ x ∈ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S), G.dist b x + G.dist u x = k := by
    intro x hx
    obtain ⟨z,dz,lz⟩ := atDist T b u (i:=G.dist b x) ((hb.1 x hx).trans_eq du.symm)
    have hzx := ib (sb.2 u mu z lz) hx dz
    change z = x at hzx
    subst z
    rw [SimpleGraph.dist_comm (u:=u)]
    omega
  have outside : ∀ x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S), G.dist u x = k+1+G.dist c x := by
    intro x hx
    rw [across T e.symm un (inSide.mp hx).2,du]
  have nc : c ≠ u := by rintro rfl; simp at uc
  refine ⟨{u},singleton_subset_iff.mpr (inSide.mp mu).1,by simp [nc],?_,
    ⟨u,by simp,uc⟩,by rw [card_singleton];omega⟩
  intro x mx y my he
  simp only [singleton_val,Multiset.map_singleton,Multiset.singleton_inj] at he
  rw [SimpleGraph.dist_comm (u:=x),SimpleGraph.dist_comm (u:=y)] at he
  rcases j.2.2 x mx with X|X <;> rcases j.2.2 y my with Y|Y
  · exact ic X Y (by rw [outside x X,outside y Y] at he;omega)
  · have := outside x X
    have := inside y Y
    omega
  · have := inside x X
    have := outside y Y
    omega
  · have := inside x X
    have := inside y Y
    exact ib X Y (by omega)

/-! ### The remaining rooted problems

In H1 and H2, g expresses closure under geodesics to the root, ht specifies
the height, f is ED feasibility, l is the one-sided sparse marking, r is the
desired fork conclusion, j detects a fork and p records the two counts.
-/

/-- Exactly two directions attain the height. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let side := fun (A : Finset V) a b => A.filter fun x => d a x + 1 = d b x
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y + d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a h => (∀ x ∈ A, d a x ≤ h) ∧ ∃ x ∈ A, d a x = h
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → W.val.map (d x) = W.val.map (d y) → x = y
  let f := fun A a => ∃ W ⊆ A, ed A a W
  let l := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ a ∉ W ∧ ed A a W ∧ (∃ x ∈ W, d a x = h) ∧
    W.card+h ≤ A.card ∧ (h+1 < A.card → W.card+h < A.card)
  let active := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ ed A a W ∧ ∃ x ∈ W, d a x = h
  let r := fun (A : Finset V) a h => ∃ W ⊆ A, a ∉ W ∧
    (∀ x ∈ A, ∀ y ∈ A, W.val.map (d x) = W.val.map (d y) → x = y) ∧
    (∃ x ∈ W, d a x = h) ∧ W.card+2*h ≤ A.card+1
  let cut := fun (A : Finset V) a b i =>
    b ∈ A ∧ G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i
  let j := fun A a i => ∃ b, cut A a b i
  let p := fun W b =>
    let m := (side W b c).val.map (d c)
    (m.count (k+1),m.count k)
  G.IsTree ∧ g S c ∧ ht S c (k+1) ∧ f S c ∧
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) → f A a →
    (∃ W, l A a (i+1) W) ∧ (j A a i → r A a (i+1))) ∧
  0 < k ∧ 2*(k+1)+1 < S.card ∧ j S c k ∧
  (∀ b, cut S c b k → ∀ W U, active (side S c b) c (k+1) W → active (side S b c) b k U →
    c ∉ W → W.card+U.card+2*(k+1) ≤ S.card+1 →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧ p (W ∪ U) a = p (W ∪ U) b) →
  ¬ (∃ b, cut S c b k ∧ j (side S c b) c k) → r S c (k+1)

/-- At least three directions attain the height. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let side := fun (A : Finset V) a b => A.filter fun x => d a x + 1 = d b x
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y + d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a h => (∀ x ∈ A, d a x ≤ h) ∧ ∃ x ∈ A, d a x = h
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → W.val.map (d x) = W.val.map (d y) → x = y
  let f := fun A a => ∃ W ⊆ A, ed A a W
  let l := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ a ∉ W ∧ ed A a W ∧ (∃ x ∈ W, d a x = h) ∧
    W.card+h ≤ A.card ∧ (h+1 < A.card → W.card+h < A.card)
  let active := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ ed A a W ∧ ∃ x ∈ W, d a x = h
  let r := fun (A : Finset V) a h => ∃ W ⊆ A, a ∉ W ∧
    (∀ x ∈ A, ∀ y ∈ A, W.val.map (d x) = W.val.map (d y) → x = y) ∧
    (∃ x ∈ W, d a x = h) ∧ W.card+2*h ≤ A.card+1
  let cut := fun (A : Finset V) a b i =>
    b ∈ A ∧ G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i
  let j := fun A a i => ∃ b, cut A a b i
  let p := fun W b =>
    let m := (side W b c).val.map (d c)
    (m.count (k+1),m.count k)
  G.IsTree ∧ g S c ∧ ht S c (k+1) ∧ f S c ∧
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) → f A a →
    (∃ W, l A a (i+1) W) ∧ (j A a i → r A a (i+1))) ∧
  0 < k ∧ 2*(k+1)+1 < S.card ∧ j S c k ∧
  (∀ b, cut S c b k → ∀ W U, active (side S c b) c (k+1) W → active (side S b c) b k U →
    c ∉ W → W.card+U.card+2*(k+1) ≤ S.card+1 →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧ p (W ∪ U) a = p (W ∪ U) b) →
  (∃ b, cut S c b k ∧ j (side S c b) c k) → r S c (k+1)

lemma fork_good (one : H1) (two : H2) (T : G.IsTree) {k : ℕ} :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Feas := fun (S : Finset V) (c : V) =>
    ∃ W ⊆ S, ED S c W
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Cheap := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ c ∉ W ∧ ED S c W ∧ (∃ x ∈ W, G.dist c x = h) ∧
      W.card + h ≤ S.card ∧ (h + 1 < S.card → W.card + h < S.card)
  let Good := fun (S : Finset V) (c : V) (h : ℕ) =>
    ∃ W ⊆ S, c ∉ W ∧ Resolves S W ∧ (∃ x ∈ W, G.dist c x = h) ∧ W.card + 2*h ≤ S.card + 1
  let Cut := fun (S : Finset V) (c b : V) (k : ℕ) =>
    b ∈ S ∧ G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k
  let Fork := fun (S : Finset V) (c : V) (k : ℕ) =>
    ∃ b, Cut S c b k
  let Active := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ ED S c W ∧ ∃ x ∈ W, G.dist c x = h
  let Smaller := fun (S : Finset V) =>
    ∀ (A : Finset V), A.card < S.card → ∀ (v : V) (h : ℕ), Ground A v →
      Height A v (h+1) → Feas A v →
      (∃ W, Cheap A v (h+1) W) ∧ (Fork A v h → Good A v (h+1))
  ∀ (_ : Ground S c) (_ : Height S c (k+1)) (_ : Feas S c)
    (_ : Smaller S) (_ : Fork S c k),
    Good S c (k+1) := by
  intro Ground Height ED Feas Resolves Cheap Good Cut Fork Active Smaller s H f ih fork
  classical
  let layers := fun (W : Finset V) (c b : V) (k : ℕ) =>
    (((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val.map (G.dist c)).count (k+1),
     ((Finset.filter (fun v => G.dist b v + 1 = G.dist c v) W).val.map (G.dist c)).count k)
  let Tied := fun (S : Finset V) (c : V) (k : ℕ) =>
    ∀ b, Cut S c b k →
      ∀ W U, Active (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) W → Active (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k U →
      c ∉ W → W.card + U.card + 2*(k+1) ≤ S.card + 1 →
      ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
         layers (W ∪ U) c a k = layers (W ∪ U) c b k
  let Residual := fun (S : Finset V) (c : V) (k : ℕ) =>
    G.IsTree ∧ Ground S c ∧ Height S c (k+1) ∧ Feas S c ∧ Smaller S ∧
    0 < k ∧ 2*(k+1)+1 < S.card ∧ Fork S c k ∧ Tied S c k
  let Many := fun (S : Finset V) (c : V) (k : ℕ) =>
    ∃ b, Cut S c b k ∧ Fork (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c k
  by_cases z : k = 0
  · obtain ⟨W,w,n,r,a,l,_⟩ := short T s H f (by omega)
    exact ⟨W,w,n,r,a,l⟩
  by_cases l : S.card ≤ 2*(k+1)+1
  · obtain ⟨b,cut⟩ := fork
    exact path_fork T s cut l
  by_contra fail
  have a : Residual S c k :=
    ⟨T,s,H,f,ih,by omega,by omega,fork,must_tie T s H fail⟩
  exact fail (if m : Many S c k then two V G S c k a m else one V G S c k a m)

/-- Simultaneous induction for the one-sided estimate and the fork estimate. -/
lemma rooted (one : H1) (two : H2) (T : G.IsTree) (S : Finset V) (c : V) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Feas := fun (S : Finset V) (c : V) =>
    ∃ W ⊆ S, ED S c W
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Cheap := fun (S : Finset V) (c : V) (h : ℕ) (W : Finset V) =>
    W ⊆ S ∧ c ∉ W ∧ ED S c W ∧ (∃ x ∈ W, G.dist c x = h) ∧
      W.card + h ≤ S.card ∧ (h + 1 < S.card → W.card + h < S.card)
  let Good := fun (S : Finset V) (c : V) (h : ℕ) =>
    ∃ W ⊆ S, c ∉ W ∧ Resolves S W ∧ (∃ x ∈ W, G.dist c x = h) ∧ W.card + 2*h ≤ S.card + 1
  let Cut := fun (S : Finset V) (c b : V) (k : ℕ) =>
    b ∈ S ∧ G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k
  let Fork := fun (S : Finset V) (c : V) (k : ℕ) =>
    ∃ b, Cut S c b k
  ∀ (k : ℕ)
    (_ : Ground S c) (_ : Height S c (k+1)) (_ : Feas S c),
    (∃ W, Cheap S c (k+1) W) ∧ (Fork S c k → Good S c (k+1)) := by
  intro Ground Height ED Feas Resolves Cheap Good Cut Fork k s H f
  classical
  induction S using (measure (fun A : Finset V => A.card)).wf.induction generalizing c k with
  | _ S ih =>
    have recu : ∀ A : Finset V, A.card < S.card → ∀ v k, Ground A v → Height A v (k+1) →
        Feas A v → (∃ W, Cheap A v (k+1) W) ∧ (Fork A v k → Good A v (k+1)) :=
      fun A sub => ih A sub
    have fg := fork_good one two T s H f recu
    refine ⟨?_,fg⟩
    by_cases z : k = 0
    · obtain ⟨W,w,n,r,a,l,m⟩ := short T s H f (by omega)
      exact ⟨W,w,n,fun x hx y hy _ => r x hx y hy,a,by omega,by omega⟩
    obtain ⟨v,mv,dv⟩ := H.2
    obtain ⟨b,mb,e,bv⟩ := launch T s mv (by omega)
    obtain ⟨sc,sb⟩ := restrictG T e s mb
    obtain ⟨fc,fb⟩ := restrictF T e f
    have high : Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k := by
      refine ⟨?_,v,inSide.mpr ⟨mv,bv⟩,by omega⟩
      intro y my
      obtain ⟨ym,n⟩ := inSide.mp my
      have := H.1 y ym
      omega
    obtain ⟨l,L⟩ := height_some G sc
    have ll : l ≤ k+1 := by
      obtain ⟨x,mx,dx⟩ := L.2
      exact dx ▸ H.1 x (inSide.mp mx).1
    by_cases big : l = k+1
    · subst l
      obtain ⟨W,w,n,r,a,m⟩ := fg ⟨b,mb,e,L,high⟩
      exact ⟨W,w,n,fun x hx y hy _ => r x hx y hy,a,by omega,by omega⟩
    have jc := (join T e S).2.1
    have cc := width T sc L
    have cb := width T sb high
    have smallL := low_rest T sc L (by
      intro p
      cases l with
      | zero => omega
      | succ i => exact (recu _ (by omega) c i sc L fc).1)
    obtain ⟨W,w,n,ew,cw,bw⟩ := smallL
    have smallR : ∃ U, Cheap (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k U := by
      cases k with
      | zero => omega
      | succ i => exact (recu _ (by omega) b i sb high fb).1
    obtain ⟨U,u⟩ := smallR
    exact side_budget T e high u w n ew cw bw (fun y my => (L.1 y my).trans (by omega))

/-! ### The two sides of a central edge -/
lemma compare_odd (T : G.IsTree) (e : G.Adj c b) :
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  ∀ (_ : Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c h) (_ : Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b h)
    (_ : W ⊆ S) (_ : ∃ a ∈ W, (G.dist b a + 1 = G.dist c a) ∧ G.dist b a = h)
    (_ : x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S))
    (_ : W.val.map (G.dist x) = W.val.map (G.dist y)),
    G.dist c x + h + 1 ≤ G.dist y c + h + 1 ∧ G.dist c x + h + 1 ≤ G.dist y b + h + 1 := by
  intro Height hc hb w z mx eq
  obtain ⟨a,ma,n,da⟩ := z
  have far : ∃ z ∈ W, G.dist x z = G.dist c x + h + 1 := by
    exact ⟨a,ma,by rw [across T e (inSide.mp mx).2 n,da];omega⟩
  have l : ∀ z ∈ W, G.dist c z ≤ h+1 ∧ G.dist b z ≤ h+1 := by
    intro v mv
    rcases (join T e S).2.2 v (w mv) with q|q
    · have d := (inSide.mp q).2
      have := hc.1 v q
      omega
    · have d := (inSide.mp q).2
      have := hb.1 v q
      omega
  constructor
  · apply far_eq T far _ eq
    intro v mv
    have := (l v mv).1
    have := T.connected.dist_triangle (u:=y) (v:=c) (w:=v)
    omega
  · apply far_eq T far _ eq
    intro v mv
    have := (l v mv).2
    have := T.connected.dist_triangle (u:=y) (v:=b) (w:=v)
    omega

lemma odd_glue (T : G.IsTree) (e : G.Adj c b) :
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  ∀ (_ : Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c h) (_ : Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b h)
    (_ : W ⊆ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S)) (_ : U ⊆ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S))
    (_ : ED (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c W) (_ : ED (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b U)
    (_ : ∃ x ∈ W, G.dist c x = h) (_ : ∃ x ∈ U, G.dist b x = h)
    (_ : (W.card + U.card) % 2 = 1)
    (_ : W.card + U.card + 2*h ≤ S.card),
    ∃ A, Resolves S A ∧ A.card + 2*h ≤ S.card := by
  intro Height ED Resolves hc hb sw su ew eu pw pu odd size
  obtain ⟨a,ma,da⟩ := pw
  obtain ⟨v,mv,dv⟩ := pu
  have d := (join T e S).1.mono sw su
  let A := W.disjUnion U d
  have sub : A ⊆ S := by
    intro x mx
    rcases mem_disjUnion.mp mx with m|m
    · exact (inSide.mp (sw m)).1
    · exact (inSide.mp (su m)).1
  have lft := fun {x y : V} (mx : x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S))
      (eq : A.val.map (G.dist x) = A.val.map (G.dist y)) =>
    compare_odd T e hc hb sub ⟨v,mem_disjUnion.mpr (.inr mv),(inSide.mp (su mv)).2,dv⟩ mx eq
  have rgt := fun {x y : V} (mx : x ∈ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S))
      (eq : A.val.map (G.dist x) = A.val.map (G.dist y)) =>
    compare_odd T e.symm hb hc sub ⟨a,mem_disjUnion.mpr (.inl ma),(inSide.mp (sw ma)).2,da⟩ mx eq
  have ac : A.card = W.card + U.card := card_disjUnion _ _ _
  have sep : ∀ x ∈ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S), ∀ y ∈ (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S),
      A.val.map (G.dist x) ≠ A.val.map (G.dist y) := by
    intro x hx y hy he
    have l := (lft hx he).2
    have r := (rgt hy he.symm).2
    rw [SimpleGraph.dist_comm (u:=y) (v:=b)] at l
    rw [SimpleGraph.dist_comm (u:=x) (v:=c)] at r
    apply odd_sep T (W:=A) (by omega) _ he
    rw [across T e (inSide.mp hx).2 (inSide.mp hy).2]
    omega
  have ed := combine T e d sw su ew eu (fun x hx y hy _ => sep x hx y hy)
  refine ⟨A,?_,by omega⟩
  intro x mx y my he
  apply ed x mx y my _ he
  rcases (join T e S).2.2 x mx with X|X <;> rcases (join T e S).2.2 y my with Y|Y
  · have l := (lft X he).1
    have r := (lft Y he.symm).1
    rw [SimpleGraph.dist_comm (u:=y) (v:=c)] at l
    rw [SimpleGraph.dist_comm (u:=x) (v:=c)] at r
    omega
  · exact False.elim (sep x X y Y he)
  · exact False.elim (sep y Y x X he.symm)
  · have l := (rgt X he).1
    have r := (rgt Y he.symm).1
    rw [SimpleGraph.dist_comm (u:=y) (v:=b)] at l
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at r
    have p := (inSide.mp X).2
    have q := (inSide.mp Y).2
    omega

lemma odd_bound (one : H1) (two : H2) (T : G.IsTree) (e : G.Adj c b) :
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Feas := fun (S : Finset V) (c : V) =>
    ∃ W ⊆ S, ED S c W
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  ∀ (_ : Ground S c) (_ : b ∈ S) (_ : Feas S c) (_ : 0 < h)
    (_ : Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c h) (_ : Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b h)
    (_ : 2*h+2 < S.card),
    ∃ A, Resolves S A ∧ A.card + 2*h ≤ S.card := by
  intro Ground Height ED Feas Resolves s mb f pos hc hb big
  cases h with
  | zero => omega
  | succ k =>
    obtain ⟨sc,sb⟩ := restrictG T e s mb
    obtain ⟨fc,fb⟩ := restrictF T e f
    obtain ⟨W,sw,nw,ew,pw,cw,bw⟩ := (rooted one two T _ _ k sc hc fc).1
    obtain ⟨U,su,_,eu,pu,cu,bu⟩ := (rooted one two T _ _ k sb hb fb).1
    have cl := (join T e S).2.1
    by_cases p : (W.card + U.card) % 2 = 1
    · exact odd_glue T e hc hb sw su ew eu pw pu p (by omega)
    have sub : W.cons c nw ⊆ (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) := by
      intro x hx
      rcases mem_cons.mp hx with rfl|r
      · exact sc.1
      · exact sw r
    have ed : ED (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (W.cons c nw) := by
      intro x hx y hy he hh
      apply ew x hx y hy he
      change (c ::ₘ W.val).map _ = (c ::ₘ W.val).map _ at hh
      rw [Multiset.map_cons,Multiset.map_cons,SimpleGraph.dist_comm (u:=x) (v:=c),
        SimpleGraph.dist_comm (u:=y) (v:=c),he] at hh
      exact (Multiset.cons_inj_right _).mp hh
    obtain ⟨a,ma,da⟩ := pw
    have size : (W.cons c nw).card = W.card+1 := card_cons nw
    exact odd_glue T e hc hb sub su ed eu ⟨a,mem_cons.mpr (.inr ma),da⟩ pu (by omega) (by omega)

/-! ### Getting the cut from a diameter and assembling the result -/
lemma central [Fintype V] (T : G.IsTree) (du : G.dist x y = G.diam) {r t : ℕ}
    (sum : G.diam = r+1+t) :
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  ∃ c b, G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) univ) c r ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) univ) b t := by
  intro Height
  have : Nonempty V := ⟨x⟩
  obtain ⟨p,hp,lp⟩ := T.connected.exists_path_of_dist x y
  let c := p.getVert r
  let b := p.getVert (r+1)
  have e : G.Adj c b := p.adj_getVert_succ (by omega)
  have dx : G.dist c x = r := by
    rw [SimpleGraph.dist_comm]
    unfold c
    rw [dist_eq_length_of_isPath T _ (hp.take r),Walk.take_length,inf_eq_left.mpr (by omega)]
  have dy : G.dist b y = t := by
    unfold b
    rw [dist_eq_length_of_isPath T _ (hp.drop (r+1)),Walk.drop_length]
    omega
  have nx : (G.dist c x + 1 = G.dist b x) := by
    rw [SimpleGraph.dist_comm (u:=b) (v:=x),dx]
    unfold b
    rw [dist_eq_length_of_isPath T _ (hp.take (r+1)),Walk.take_length,inf_eq_left.mpr (by omega)]
  have ny : (G.dist b y + 1 = G.dist c y) := by
    rw [dy]
    unfold c
    rw [dist_eq_length_of_isPath T _ (hp.drop r),Walk.drop_length]
    omega
  have d := (G.connected_iff_ediam_ne_top).mp T.connected
  refine ⟨c,b,e,⟨?_,x,inSide.mpr ⟨mem_univ _,nx⟩,dx⟩,⟨?_,y,inSide.mpr ⟨mem_univ _,ny⟩,dy⟩⟩
  · intro v mv
    have := G.dist_le_diam d (u:=v) (v:=y)
    rw [across T e (inSide.mp mv).2 ny] at this
    omega
  · intro v mv
    have := G.dist_le_diam d (u:=x) (v:=v)
    rw [across T e nx (inSide.mp mv).2] at this
    omega

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1.H2 := by
  intro one two V inst G T _ f
  classical
  let Ground := fun (S : Finset V) (c : V) =>
    c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  let Height := fun (S : Finset V) (c : V) (h : ℕ) =>
    (∀ x ∈ S, G.dist c x ≤ h) ∧ ∃ x ∈ S, G.dist c x = h
  let ED := fun (S : Finset V) (c : V) (W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Feas := fun (S : Finset V) (c : V) =>
    ∃ W ⊆ S, ED S c W
  let Resolves := fun (S W : Finset V) =>
    ∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y
  let Cut := fun (S : Finset V) (c b : V) (k : ℕ) =>
    b ∈ S ∧ G.Adj c b ∧ Height (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c (k+1) ∧ Height (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b k
  have : Nonempty V := T.connected.nonempty
  obtain ⟨R,er⟩ := f
  obtain ⟨x,y,du⟩ := G.exists_dist_eq_diam
  have d := (G.connected_iff_ediam_ne_top).mp T.connected
  have path : Height univ x G.diam :=
    ⟨fun v _ => G.dist_le_diam d,y,mem_univ _,du⟩
  have s : ∀ u, Ground univ u := fun u => ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  have f : ∀ u, Feas univ u := by
    intro u
    exact ⟨R,subset_univ _,fun v _ w _ _ eq => by by_contra ne; exact er v w ne eq⟩
  have cv : (univ : Finset V).card = Fintype.card V := card_univ
  have lift : ∀ A, Resolves univ A → IsMResolving G A := by
    intro A a v w ne eq
    exact ne (a v (mem_univ _) w (mem_univ _) eq)
  by_cases n : (univ : Finset V).card ≤ G.diam + 1
  · obtain ⟨i,m⟩ := injective_small T path n (s x).2
    refine ⟨{x},?_,by rw [card_singleton];omega⟩
    intro v w ne eq
    simp only [singleton_val,Multiset.map_singleton,Multiset.singleton_inj] at eq
    rw [SimpleGraph.dist_comm (u:=v),SimpleGraph.dist_comm (u:=w)] at eq
    exact ne (i (mem_univ _) (mem_univ _) eq)
  by_cases tiny : G.diam ≤ 1
  · exact ⟨R,er,by have := card_le_univ R;omega⟩
  rcases Nat.even_or_odd G.diam with ⟨r,hr⟩|⟨r,hr⟩
  · obtain ⟨c,b,e,hc,hb⟩ := central T du (r:=r) (t:=r-1) (by omega)
    have hi : Height univ c r := by
      obtain ⟨v,mv,dv⟩ := hc.2
      refine ⟨?_,v,mem_univ _,dv⟩
      intro z mz
      rcases (join T e univ).2.2 z mz with M|M
      · exact hc.1 z M
      have l := hb.1 z M
      have a := (inSide.mp M).2
      omega
    have eq : r-1+1 = r := by omega
    have hh : Height univ c (r-1+1) := by rwa [eq]
    have cut : Cut univ c b (r-1) := ⟨mem_univ _,e,by rwa [eq],hb⟩
    obtain ⟨W,_,_,res,_,size⟩ := (rooted one two T _ _ _ (s c) hh (f c)).2 ⟨b,cut⟩
    exact ⟨W,lift _ res,by omega⟩
  · obtain ⟨c,b,e,hc,hb⟩ := central T du (r:=r) (t:=r) (by omega)
    obtain ⟨W,res,size⟩ := odd_bound one two T e (s c) (mem_univ _) (f c)
      (h:=r) (by omega) hc hb (by omega)
    exact ⟨W,lift _ res,by omega⟩

end OMA.R_arxiv_1908_05879_R1_H2_R3
