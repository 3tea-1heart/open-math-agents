import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2
import Mathlib

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R2.H4.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R2.H4
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R2.lean
-- Credit: @denstu473 for the incidence model and third-point argument.
-- The residual graph on points 11 through 16 is a triangular prism.
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2_H4_R1
open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem third_point {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) ∧
      Triple M p q r := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
    have size : S.card = 3 := base.2.2.2.2.1 b
    have extra : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! h
      have sub : S ⊆ {p, q} := by
        intro r hr
        by_cases rp : r = p
        · simp [rp]
        · simp [h r hr rp]
      have le := card_le_card sub
      simp [size, ne] at le
    obtain ⟨r, hr, rp, rq⟩ := extra
    have hit := (mem_filter.mp hr).2
    have apart (s : Fin 19) (rs : r ≠ s) (hs : T M b (.inl s) = true) :
        Disjoint (D r) (D s) := by
      apply disjoint_left.mpr
      intro a ar as'
      have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hit hs
        ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
      cases eq
    exact ⟨r, rp, rq, apart p rp hp, apart q rq hq, b, hp, hq, hit⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim

private abbrev V := Fin 19
private def Adj (p q : V) := p ≠ q ∧ Disjoint (D p) (D q)
private instance (p q : V) : Decidable (Adj p q) := by unfold Adj; infer_instance

private lemma uniqueThird {M : Model} (base : Base M) {p q x y : V}
    (ne : p ≠ q) (xp : x ≠ p) (xq : x ≠ q) (yp : y ≠ p) (yq : y ≠ q)
    (u : Triple M p q x) (v : Triple M p q y) : x = y := by
  obtain ⟨b,hp,hq,hx⟩ := u
  obtain ⟨c,kp,kq,hy⟩ := v
  have eq := join_eq base (fun h => ne (Sum.inl.inj h)) hp hq kp kq
  have bc := Sum.inl.inj (Sum.inr.inj eq)
  subst c
  let S := univ.filter fun t : V => T M b (.inl t) = true
  have size : S.card = 3 := base.2.2.2.2.1 b
  have sub : ({p,q,x} : Finset V) ⊆ S := by simp [insert_subset_iff,S,hp,hq,hx]
  have all := eq_of_subset_of_card_le sub (by simp [size,ne,Ne.symm xp,Ne.symm xq])
  have h : y ∈ S := mem_filter.mpr ⟨mem_univ _,hy⟩
  rw [← all] at h
  exact (show y = x by simpa [yp,yq] using h).symm

private lemma turn {M : Model} {p q r : V} (h : Triple M p q r) : Triple M p r q := by
  obtain ⟨b,x,y,z⟩ := h
  exact ⟨b,x,z,y⟩

private lemma flipT {M : Model} {p q r : V} (h : Triple M p q r) : Triple M q p r := by
  obtain ⟨b,x,y,z⟩ := h
  exact ⟨b,y,x,z⟩

private def X : Finset V := {8,9,10}
private def Y : Finset V := {11,12,13,14,15,16}

-- At each double point the three joins to X have distinct partners.
-- The two known triples remove four other neighbors. Exactly three remain.
private lemma forceX {M : Model} (base : Base M) (leaf : Leaf M)
    (d a b c f z : V) (u : Triple M d a b) (v : Triple M d c f)
    (hd : 2 ≤ d.val ∧ d.val < 8)
    (ha : ∀ x ∈ X, Adj d x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ f)
    (ok : (Adj d a ∧ Adj d b ∧ a ≠ b) ∧ (Adj d c ∧ Adj d f ∧ c ≠ f))
    (cap : let R := univ.filter fun r => Adj d r ∧ r ∉ X ∧
          (r.val < 2 ∨ 8 ≤ r.val) ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ f
           z ∈ R ∧ R.card = 3) :
    ∃ x ∈ X, Triple M z d x := by
  let R := univ.filter fun r => Adj d r ∧ r ∉ X ∧
          (r.val < 2 ∨ 8 ≤ r.val) ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ f
  have hit (x : V) (hx : x ∈ X) : ∃ r ∈ R, Triple M d x r := by
    obtain ⟨⟨dx,dj⟩,xa,xb,xc,xf⟩ := ha x hx
    obtain ⟨r,rd,rx,dr,xr,t⟩ := third_point base dx dj
    have nx : r ∉ X := fun hr => (show ∀ i ∈ X, ∀ j ∈ X,
        ¬Disjoint (D i) (D j) by decide) r hr x hx xr
    have far : r.val < 2 ∨ 8 ≤ r.val := by
      obtain ⟨l,ld,lx,lr⟩ := t
      have xx : 8 ≤ x.val ∧ x.val < 11 :=
        (show ∀ i ∈ X, 8 ≤ i.val ∧ i.val < 11 by decide) x hx
      by_contra! h
      rcases lt_or_gt_of_ne rd with hlt|hlt
      · have bad := leaf.2.2.2 l x r d xx.1 xx.2 h.1 hlt hd.2 lx lr
        simp [ld] at bad
      · have bad := leaf.2.2.2 l x d r xx.1 xx.2 hd.1 hlt h.2 lx ld
        simp [lr] at bad
    have avoid (j k : V) (w : Triple M d j k) (o : Adj d j ∧ Adj d k ∧ j ≠ k)
        (xk : x ≠ k) : r ≠ j := by
      rintro rfl
      exact xk (uniqueThird base o.1.1 dx.symm rx.symm o.2.1.1.symm o.2.2.symm (turn t) w)
    obtain ⟨⟨da,db,ab⟩,⟨dc,df,cf⟩⟩ := ok
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,⟨rd.symm,dr.symm⟩,nx,far,
      avoid a b u ⟨da,db,ab⟩ xb,avoid b a (turn u) ⟨db,da,ab.symm⟩ xa,
      avoid c f v ⟨dc,df,cf⟩ xf,avoid f c (turn v) ⟨df,dc,cf.symm⟩ xc⟩,t⟩
  choose! g hg tg using hit
  have inj : Set.InjOn g ↑X := by
    intro x hx y hy eq
    have t := turn (tg x hx)
    rw [eq] at t
    have gy := (mem_filter.mp (hg y hy)).2
    exact uniqueThird base gy.1.1 (ha x hx).1.1.symm (fun e => gy.2.1 (e ▸ hx))
      (ha y hy).1.1.symm (fun e => gy.2.1 (e ▸ hy)) t (turn (tg y hy))
  have cover : X.image g = R := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hg) ?_
    rw [card_image_of_injOn inj, show R.card = 3 from cap.2]; decide
  obtain ⟨x,hx,eq⟩ := mem_image.mp (show z ∈ X.image g from cover.symm ▸ cap.1)
  exact ⟨x,hx,eq ▸ flipT (turn (tg x hx))⟩

private def Linked (M : Model) (z d : V) := ∃ x ∈ X, Triple M z d x

private lemma coverX {M : Model} (base : Base M) (z a b c : V)
    (ha : Linked M z a) (hb : Linked M z b) (hc : Linked M z c)
    (ok : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      z ∉ X ∧ a ∉ X ∧ b ∉ X ∧ c ∉ X) :
    ∀ x ∈ X, Triple M z x a ∨ Triple M z x b ∨ Triple M z x c := by
  obtain ⟨i,hi,ti⟩ := ha
  obtain ⟨j,hj,tj⟩ := hb
  obtain ⟨k,hk,tk⟩ := hc
  obtain ⟨za,zb,zc,ab,ac,bc,nz,na,nb,nc⟩ := ok
  have diff (u v x y : V) (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v)
      (nu : u ∉ X) (nv : v ∉ X) (hx : x ∈ X)
      (t : Triple M z u x) (w : Triple M z v y) : x ≠ y := by
    rintro rfl
    exact uv (uniqueThird base (p := z) (q := x) (x := u) (y := v) (fun h => nz (h.symm ▸ hx)) zu.symm
      (fun h => nu (h.symm ▸ hx)) zv.symm (fun h => nv (h.symm ▸ hx)) (turn t) (turn w))
  have ij := diff a b i j ab za zb na nb hi ti tj
  have ik := diff a c i k ac za zc na nc hi ti tk
  have jk := diff b c j k bc zb zc nb nc hj tj tk
  have eq : ({i,j,k} : Finset V) = X := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,hi,hj,hk]) (by simp [ij,ik,jk,show X.card = 3 by decide])
  intro x hx
  rw [← eq] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact Or.inl (turn ti)
  · exact Or.inr (Or.inl (turn tj))
  · exact Or.inr (Or.inr (turn tk))

private lemma options {M : Model} (base : Base M) (z a b c : V)
    (ha : Linked M z a) (hb : Linked M z b) (hc : Linked M z c)
    (ok : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      z ∉ X ∧ a ∉ X ∧ b ∉ X ∧ c ∉ X)
    (y w l i j k : V) (fixed : Triple M y w l)
    (good : Adj z y ∧ y ∉ X ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ w ∧ l ≠ y ∧ l ≠ w ∧ z ≠ l)
    (other : V) (t0 : Triple M z other 0) (chk : z ≠ other ∧ z ≠ 0 ∧ other ≠ 0 ∧ y ≠ 0)
    (table : ∀ r : V, (Adj z r ∧ Adj y r ∧ r ∉ X ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧
      r ≠ w ∧ r ≠ other) → r = i ∨ r = j ∨ r = k) :
    Triple M z y i ∨ Triple M z y j ∨ Triple M z y k := by
  obtain ⟨⟨zy,dj⟩,ny,ya,yb,yc,yw,ly,lw,zl⟩ := good
  obtain ⟨r,rz,ry,dr,dy,t⟩ := third_point base zy dj
  have nr : r ∉ X := by
    intro hr
    have ban (u : V) (uz : z ≠ u) (nu : u ∉ X) (yu : y ≠ u) (h : Triple M z r u) : False :=
      yu (uniqueThird base rz.symm zy.symm ry.symm uz.symm (fun e => nu (e.symm ▸ hr)) (turn t) h)
    rcases coverX base z a b c ha hb hc ok r hr with h|h|h
    · exact ban a ok.1 ok.2.2.2.2.2.2.2.1 ya h
    · exact ban b ok.2.1 ok.2.2.2.2.2.2.2.2.1 yb h
    · exact ban c ok.2.2.1 ok.2.2.2.2.2.2.2.2.2 yc h
  obtain ⟨za,zb,zc,_,_,_,nz,na,nb,nc⟩ := ok
  have ban (u : V) (h : Linked M z u) (zu : z ≠ u) (yu : y ≠ u) (nu : u ∉ X) : r ≠ u := by
    obtain ⟨x,hx,tx⟩ := h
    rintro rfl
    exact ny ((uniqueThird base zu zy.symm yu (fun e => nz (e ▸ hx))
      (fun e => nu (e ▸ hx)) (turn t) tx).symm ▸ hx)
  have rw' : r ≠ w := by
    rintro rfl
    exact zl (uniqueThird base yw zy rz.symm ly lw (turn (flipT t)) fixed)
  have diff : r ≠ other := by
    rintro rfl
    exact chk.2.2.2 (uniqueThird base chk.1 zy.symm ry.symm chk.2.1.symm chk.2.2.1.symm (turn t) t0)
  rcases table r ⟨⟨rz.symm,dr.symm⟩,⟨ry.symm,dy.symm⟩,nr,ban a ha za ya na,
      ban b hb zb yb nb,ban c hc zc yc nc,rw',diff⟩ with rfl|rfl|rfl
  · exact Or.inl t
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr t)
private def Match0 (M : Model) (z : V) : Prop :=
  Triple M z 11 16 ∧ Triple M z 14 15 ∧ Triple M z 12 13
private def Match1 (M : Model) (z : V) : Prop :=
  Triple M z 13 15 ∧ Triple M z 11 14 ∧ Triple M z 12 16
private def Match2 (M : Model) (z : V) : Prop :=
  Triple M z 12 14 ∧ Triple M z 11 15 ∧ Triple M z 13 16

private lemma swapLast {M : Model} {z x y : V} : Triple M z x y ↔ Triple M z y x :=
  ⟨turn,turn⟩

private lemma classify {M : Model} (base : Base M) (z : V) (hz : z = 17 ∨ z = 18)
    (v11 : Triple M z 11 16 ∨ Triple M z 11 15 ∨ Triple M z 11 14)
    (v12 : Triple M z 12 14 ∨ Triple M z 12 16 ∨ Triple M z 12 13)
    (v13 : Triple M z 13 15 ∨ Triple M z 13 16 ∨ Triple M z 12 13)
    (v14 : Triple M z 12 14 ∨ Triple M z 11 14 ∨ Triple M z 14 15)
    (v15 : Triple M z 13 15 ∨ Triple M z 11 15 ∨ Triple M z 14 15)
    (v16 : Triple M z 11 16 ∨ Triple M z 13 16 ∨ Triple M z 12 16)
    : Match0 M z ∨ Match1 M z ∨ Match2 M z ∨
      (Triple M z 11 16 ∧ Triple M z 13 15 ∧ Triple M z 12 14) := by
  unfold Match0 Match1 Match2
  have n111615 : Triple M z 11 16 → Triple M z 11 15 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 11) (x := 16) (y := 15)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n111614 : Triple M z 11 16 → Triple M z 11 14 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 11) (x := 16) (y := 14)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n111514 : Triple M z 11 15 → Triple M z 11 14 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 11) (x := 15) (y := 14)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n121416 : Triple M z 12 14 → Triple M z 12 16 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 12) (x := 14) (y := 16)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n121413 : Triple M z 12 14 → Triple M z 12 13 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 12) (x := 14) (y := 13)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n121613 : Triple M z 12 16 → Triple M z 12 13 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 12) (x := 16) (y := 13)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n131516 : Triple M z 13 15 → Triple M z 13 16 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 13) (x := 15) (y := 16)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u v
    contradiction
  have n131512 : Triple M z 13 15 → Triple M z 12 13 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 13) (x := 15) (y := 12)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u (turn v)
    contradiction
  have n131612 : Triple M z 13 16 → Triple M z 12 13 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 13) (x := 16) (y := 12)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) u (turn v)
    contradiction
  have n141211 : Triple M z 12 14 → Triple M z 11 14 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 14) (x := 12) (y := 11)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  have n141215 : Triple M z 12 14 → Triple M z 14 15 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 14) (x := 12) (y := 15)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) v
    contradiction
  have n141115 : Triple M z 11 14 → Triple M z 14 15 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 14) (x := 11) (y := 15)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) v
    contradiction
  have n151311 : Triple M z 13 15 → Triple M z 11 15 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 15) (x := 13) (y := 11)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  have n151314 : Triple M z 13 15 → Triple M z 14 15 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 15) (x := 13) (y := 14)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  have n151114 : Triple M z 11 15 → Triple M z 14 15 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 15) (x := 11) (y := 14)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  have n161113 : Triple M z 11 16 → Triple M z 13 16 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 16) (x := 11) (y := 13)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  have n161112 : Triple M z 11 16 → Triple M z 12 16 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 16) (x := 11) (y := 12)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  have n161312 : Triple M z 13 16 → Triple M z 12 16 → False := by
    intro u v
    have eq := uniqueThird base (p := z) (q := 16) (x := 13) (y := 12)
      (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (by rcases hz with rfl|rfl <;> decide) (by decide) (turn u) (turn v)
    contradiction
  grind only
def H1 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ Triple M 3 6 14 ∧ Triple M 3 4 16 ∧
    Match0 M 17 ∧ (Match1 M 18 ∨ Match2 M 18)

def H2 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ Triple M 3 6 14 ∧ Triple M 3 4 16 ∧
    Match1 M 17 ∧ (Match0 M 18 ∨ Match2 M 18)

def H3 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ Triple M 3 6 14 ∧ Triple M 3 4 16 ∧
    Match2 M 17 ∧ (Match0 M 18 ∨ Match1 M 18)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2.H4 := by
  intro h1 h2 h3
  change ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ Triple M 3 6 14 ∧ Triple M 3 4 16
  rintro ⟨M, base, leaf, pk, u1, u2, u3, u4, u5⟩
  have orig : Triple M 0 17 18 := by
    refine ⟨0, ?_, ?_, ?_⟩ <;> rw [base.2.2.2.2.2.2.2.2.2.2.1] <;> decide
  have u0 : Triple M 2 5 15 := by
    refine ⟨4, ?_, ?_, ?_⟩ <;> rw [leaf.1] <;> decide
  have u6 : Triple M 1 11 13 := by
    refine ⟨1, ?_, ?_, ?_⟩ <;> rw [base.2.2.2.2.2.2.2.2.2.2.2.1] <;> decide
  have u7 : Triple M 1 12 15 := by
    refine ⟨2, ?_, ?_, ?_⟩ <;> rw [base.2.2.2.2.2.2.2.2.2.2.2.2.1] <;> decide
  have u8 : Triple M 1 14 16 := by
    refine ⟨3, ?_, ?_, ?_⟩ <;> rw [base.2.2.2.2.2.2.2.2.2.2.2.2.2.1] <;> decide
  have t3 := forceX base leaf 3 6 14 4 16 17 u4 u5
    (by decide) (by decide) (by decide) (by decide)
  have t5 := forceX base leaf 5 2 15 6 11 17 (flipT u0) u2
    (by decide) (by decide) (by decide) (by decide)
  have t7 := forceX base leaf 7 2 13 4 12 17 (flipT u1) (flipT u3)
    (by decide) (by decide) (by decide) (by decide)
  have o17 := options base 17 3 5 7 t3 t5 t7 (by decide)
  have v17_11 := o17 11 13 1 16 15 14 (turn (flipT u6)) (by decide) 18 (turn (flipT orig)) (by decide) (by decide)
  have v17_12 := o17 12 15 1 14 16 13 (turn (flipT u7)) (by decide) 18 (turn (flipT orig)) (by decide) (by decide)
  have v17_13 := o17 13 11 1 15 16 12 (flipT (turn (flipT u6))) (by decide) 18 (turn (flipT orig)) (by decide) (by decide)
  rw [swapLast (z := 17) (x := 13) (y := 12)] at v17_13
  have v17_14 := o17 14 16 1 12 11 15 (turn (flipT u8)) (by decide) 18 (turn (flipT orig)) (by decide) (by decide)
  rw [swapLast (z := 17) (x := 14) (y := 12), swapLast (z := 17) (x := 14) (y := 11)] at v17_14
  have v17_15 := o17 15 12 1 13 11 14 (flipT (turn (flipT u7))) (by decide) 18 (turn (flipT orig)) (by decide) (by decide)
  rw [swapLast (z := 17) (x := 15) (y := 13), swapLast (z := 17) (x := 15) (y := 11), swapLast (z := 17) (x := 15) (y := 14)] at v17_15
  have v17_16 := o17 16 14 1 11 13 12 (flipT (turn (flipT u8))) (by decide) 18 (turn (flipT orig)) (by decide) (by decide)
  rw [swapLast (z := 17) (x := 16) (y := 11), swapLast (z := 17) (x := 16) (y := 13), swapLast (z := 17) (x := 16) (y := 12)] at v17_16
  have m17 := classify base 17 (by decide) v17_11 v17_12 v17_13 v17_14 v17_15 v17_16
  have t2 := forceX base leaf 2 5 15 7 13 18 u0 u1
    (by decide) (by decide) (by decide) (by decide)
  have t4 := forceX base leaf 4 7 12 3 16 18 u3 (flipT u5)
    (by decide) (by decide) (by decide) (by decide)
  have t6 := forceX base leaf 6 5 11 3 14 18 (flipT u2) (flipT u4)
    (by decide) (by decide) (by decide) (by decide)
  have o18 := options base 18 2 4 6 t2 t4 t6 (by decide)
  have v18_11 := o18 11 13 1 16 15 14 (turn (flipT u6)) (by decide) 17 (flipT (turn (flipT orig))) (by decide) (by decide)
  have v18_12 := o18 12 15 1 14 16 13 (turn (flipT u7)) (by decide) 17 (flipT (turn (flipT orig))) (by decide) (by decide)
  have v18_13 := o18 13 11 1 15 16 12 (flipT (turn (flipT u6))) (by decide) 17 (flipT (turn (flipT orig))) (by decide) (by decide)
  rw [swapLast (z := 18) (x := 13) (y := 12)] at v18_13
  have v18_14 := o18 14 16 1 12 11 15 (turn (flipT u8)) (by decide) 17 (flipT (turn (flipT orig))) (by decide) (by decide)
  rw [swapLast (z := 18) (x := 14) (y := 12), swapLast (z := 18) (x := 14) (y := 11)] at v18_14
  have v18_15 := o18 15 12 1 13 11 14 (flipT (turn (flipT u7))) (by decide) 17 (flipT (turn (flipT orig))) (by decide) (by decide)
  rw [swapLast (z := 18) (x := 15) (y := 13), swapLast (z := 18) (x := 15) (y := 11), swapLast (z := 18) (x := 15) (y := 14)] at v18_15
  have v18_16 := o18 16 14 1 11 13 12 (flipT (turn (flipT u8))) (by decide) 17 (flipT (turn (flipT orig))) (by decide) (by decide)
  rw [swapLast (z := 18) (x := 16) (y := 11), swapLast (z := 18) (x := 16) (y := 13), swapLast (z := 18) (x := 16) (y := 12)] at v18_16
  have m18 := classify base 18 (by decide) v18_11 v18_12 v18_13 v18_14 v18_15 v18_16
  have n0 : Triple M 17 11 16 → Triple M 18 11 16 → False := by
    intro u v
    have eq := uniqueThird base (p := 11) (q := 16) (x := 17) (y := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (turn (flipT u)) (turn (flipT v))
    contradiction
  have n1 : Triple M 17 13 15 → Triple M 18 13 15 → False := by
    intro u v
    have eq := uniqueThird base (p := 13) (q := 15) (x := 17) (y := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (turn (flipT u)) (turn (flipT v))
    contradiction
  have n2 : Triple M 17 12 14 → Triple M 18 12 14 → False := by
    intro u v
    have eq := uniqueThird base (p := 12) (q := 14) (x := 17) (y := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (turn (flipT u)) (turn (flipT v))
    contradiction
  have ban0 (u : Match0 M 17) (v : Match1 M 18 ∨ Match2 M 18) : False :=
    h1 ⟨M,base,leaf,pk,u1,u2,u3,u4,u5,u,v⟩
  have ban1 (u : Match1 M 17) (v : Match0 M 18 ∨ Match2 M 18) : False :=
    h2 ⟨M,base,leaf,pk,u1,u2,u3,u4,u5,u,v⟩
  have ban2 (u : Match2 M 17) (v : Match0 M 18 ∨ Match1 M 18) : False :=
    h3 ⟨M,base,leaf,pk,u1,u2,u3,u4,u5,u,v⟩
  clear * - m17 m18 n0 n1 n2 ban0 ban1 ban2
  unfold Match0 Match1 Match2 at *
  grind only

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2_H4_R1
