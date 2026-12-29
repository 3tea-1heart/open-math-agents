import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
The cyclic size identities force at least one of the triples starting
at i and i-1 to cover a half with the larger anchor neighborhood.
The class counts and the unique distance-three pair exclude
orders below 26, or below 36 if only one of the two triples covers.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n:= Fintype.card V
  let e:= G.edgeSet.ncard
  let h:=n/2
  let N:= G.neighborSet
  let d x:=(N x).ncard
  let t:=∑ x,d x^2
  let E (S : Set V):= (G.induce S).edgeSet.ncard
  let a:=d u
  let b:=d v
  let R:= Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬G.Colorable 4→
  11240*t+931*n^3<14163*n*e→
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y→c x+1=c y∨c y+1=c x)→
  (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→
  10*n*e<6*t+n^3→3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
  G.Adj u v→a≤b→n<2*(a+b)→93*n<500*a→
  (∀ x y,G.Adj x y→d x+d y≤a+b)→8*(a+b)<5*n→
  3*n^2<500*E R→250*E R<11*n^2→
  (∃ x y,G.Adj x y∧2*(d x+d y)<n)→
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard)→
  (∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a)→
  ∀ c : R→Fin 7, let s i:= Nat.card {x : R // c x=i}
  let p i:= s i+s (i+2)+s (i+4)
  Function.Surjective c→
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x)→
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2)→
  E R=(∑ i,s i*s (i+1))→
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1))→
  (∑ i,s i)=R.ncard→
  (∀ x : V,∃ i,∀ y : R,G.Adj x y.1→c y=i∨c y=i+2∨c y=i+4)→
  (∀ i,a+p i<h)→
  (∀ i (x y : R),c x=i+1→c y=i+3→
    2*(((N x.1∪N y.1)\R).ncard+p i)<n)→
  (∀ (x : R) a,a=u∨a=v→
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n)→
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(h) : ℚ)≤∑ x,w x→
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
  (∀ j,b+s j+s (j+2)<h)→
  ∀ i,let T : Set V:= {x | ∃ h : x∈R,c ⟨x,h⟩=i∨c ⟨x,h⟩=i+3}
  (∀ j,j≠i→b+s j+s (j+3)<h)→
  (a+b+(∑ j,s j)=n)→h≤b+T.ncard→
  n^2*T.ncard<50*E (N v∪T)*(h-b)→
  (∀ B,B⊆R→G.IsIndepSet B→h≤b+B.ncard→n^2*B.ncard<50*E (N v∪B)*(h-b))→
  h≤b+p (i+3)→
  (h≤b+p i∧h≤b+p (i-1))→
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n:= Fintype.card V
  let e:= G.edgeSet.ncard
  let h:=n/2
  let N:= G.neighborSet
  let d x:=(N x).ncard
  let t:=∑ x,d x^2
  let E (S : Set V):= (G.induce S).edgeSet.ncard
  let a:=d u
  let b:=d v
  let R:= Set.univ \ (N u∪N v)
  G.CliqueFree 3→36≤n→197*n^2<2000*e→9*e≤n^2→¬G.Colorable 4→
  11240*t+931*n^3<14163*n*e→
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y→c x+1=c y∨c y+1=c x)→
  (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→
  10*n*e<6*t+n^3→3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
  G.Adj u v→a≤b→n<2*(a+b)→93*n<500*a→
  (∀ x y,G.Adj x y→d x+d y≤a+b)→8*(a+b)<5*n→
  3*n^2<500*E R→250*E R<11*n^2→
  (∃ x y,G.Adj x y∧2*(d x+d y)<n)→
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard)→
  (∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a)→
  ∀ c : R→Fin 7, let s i:= Nat.card {x : R // c x=i}
  let p i:= s i+s (i+2)+s (i+4)
  Function.Surjective c→
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x)→
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2)→
  E R=(∑ i,s i*s (i+1))→
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1))→
  (∑ i,s i)=R.ncard→
  (∀ x : V,∃ i,∀ y : R,G.Adj x y.1→c y=i∨c y=i+2∨c y=i+4)→
  (∀ i,a+p i<h)→
  (∀ i (x y : R),c x=i+1→c y=i+3→
    2*(((N x.1∪N y.1)\R).ncard+p i)<n)→
  (∀ (x : R) a,a=u∨a=v→
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n)→
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(h) : ℚ)≤∑ x,w x→
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
  (∀ j,b+s j+s (j+2)<h)→
  ∀ i,let T : Set V:= {x | ∃ h : x∈R,c ⟨x,h⟩=i∨c ⟨x,h⟩=i+3}
  (∀ j,j≠i→b+s j+s (j+3)<h)→
  (a+b+(∑ j,s j)=n)→h≤b+T.ncard→
  n^2*T.ncard<50*E (N v∪T)*(h-b)→
  (∀ B,B⊆R→G.IsIndepSet B→h≤b+B.ncard→n^2*B.ncard<50*E (N v∪B)*(h-b))→
  h≤b+p (i+3)→
  ((h≤b+p i∧b+p (i-1)<h)∨(b+p i<h∧h≤b+p (i-1)))→
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section Arithmetic
private lemma cycleTotal (s : Fin 7 → ℕ) (i : Fin 7) :
    (∑ j,s j)=s i+s (i+1)+s (i+2)+s (i+3)+s (i+4)+s (i+5)+s (i+6) := by
  have shift := Equiv.sum_comp (Equiv.addLeft i) s
  rw [← shift]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change s (i+0)+(s (i+1)+(s (i+2)+(s (i+3)+(s (i+4)+(s (i+5)+s (i+6)))))) = _
  simp only [add_zero, add_assoc]

set_option maxHeartbeats 1500000 in
private lemma orderBounds (n a b : ℕ) (s : Fin 7 → ℕ)
    (hn : 12≤n) (hb : 200*b<69*n) (hlo : 93*n<500*a)
    (hhi : 8*(a+b)<5*n) (hheavy : n<2*(a+b))
    (htotal : a+b+(∑ j,s j)=n) (hpos : ∀ j, 0<s j)
    (ha : ∀ j,a+(s j+s (j+2)+s (j+4))<n/2)
    (hd : ∀ j,b+s j+s (j+2)<n/2)
    (hr : ∀ j,j≠0→b+s j+s (j+3)<n/2)
    (hcover : n/2≤b+s 0+s 3) :
    26≤n ∧ ((b+(s 0+s 2+s 4)<n/2 ∨ b+(s 6+s 1+s 3)<n/2) → 36≤n) := by
  rw [cycleTotal s 0] at htotal
  simp only [zero_add] at htotal
  have apos := hpos 0
  have bpos := hpos 1
  have cpos := hpos 2
  have dpos := hpos 3
  have epos := hpos 4
  have fpos := hpos 5
  have gpos := hpos 6
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have ha3 := ha 3
  have ha4 := ha 4
  have ha5 := ha 5
  have ha6 := ha 6
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hd3 := hd 3
  have hd4 := hd 4
  have hd5 := hd 5
  have hd6 := hd 6
  have hr1 := hr 1 (by decide)
  have hr2 := hr 2 (by decide)
  have hr3 := hr 3 (by decide)
  have hr4 := hr 4 (by decide)
  have hr5 := hr 5 (by decide)
  have hr6 := hr 6 (by decide)
  change a+(s 0+s 2+s 4)<n/2 at ha0
  change a+(s 1+s 3+s 5)<n/2 at ha1
  change a+(s 2+s 4+s 6)<n/2 at ha2
  change a+(s 3+s 5+s 0)<n/2 at ha3
  change a+(s 4+s 6+s 1)<n/2 at ha4
  change a+(s 5+s 0+s 2)<n/2 at ha5
  change a+(s 6+s 1+s 3)<n/2 at ha6
  change b+s 0+s 2<n/2 at hd0
  change b+s 1+s 3<n/2 at hd1
  change b+s 2+s 4<n/2 at hd2
  change b+s 3+s 5<n/2 at hd3
  change b+s 4+s 6<n/2 at hd4
  change b+s 1+s 4<n/2 at hr1
  change b+s 2+s 5<n/2 at hr2
  change b+s 3+s 6<n/2 at hr3
  change b+s 5+s 0<n/2 at hd5
  change b+s 6+s 1<n/2 at hd6
  change b+s 4+s 0<n/2 at hr4
  change b+s 5+s 1<n/2 at hr5
  change b+s 6+s 2<n/2 at hr6
  clear hpos ha hd hr
  have hn26 : 26≤n := by
    by_contra! h
    interval_cases n <;> omega
  refine ⟨hn26, ?_⟩
  intro hshort
  by_contra! h
  rcases hshort with hleft | hright <;> interval_cases n <;> omega

end Arithmetic

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hboth honeCover V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hu' pair_cap root_cap cut hd2
    i hone hlargest hcover hfloor htriples hcanonical hextra
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let s (j : Fin 7) := Nat.card {x : R // c x = j}
  let a := (N u).ncard
  let b := (N v).ncard
  let p (j : Fin 7) := s j+s (j+2)+s (j+4)
  have hdis : Disjoint (N u) (N v) :=
    Set.disjoint_left.mpr fun x hx hy =>
      G.isIndepSet_neighborSet_of_triangleFree htf x hx.symm hy.symm huv.ne huv
  have htotal : a+b+(∑ j,s j)=n := by
    have h := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq hdis] at h
    change (∑ j,s j)=R.ncard at hsize
    rw [hsize]
    have hR : R = (N u ∪ N v)ᶜ := (Set.compl_eq_univ_sdiff _).symm
    rw [hR]
    exact h.trans Nat.card_eq_fintype_card
  let C (j : Fin 7) : Set R := {x | c x=j}
  have himage : Subtype.val '' (C i ∪ C (i+3)) =
      {x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+3} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨x,hx⟩,hc,rfl⟩
  have hT : ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+3}).ncard =
      s i+s (i+3) := by
    have hne : i ≠ i+3 := (by decide : ∀ j : Fin 7,j≠j+3) i
    have hC : Disjoint (C i) (C (i+3)) :=
      Set.disjoint_left.mpr fun _ hx hy => hne (hx.symm.trans hy)
    rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_union_eq hC]
    rfl
  change n/2 ≤ b+({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+3}).ncard at hcover
  have hcoverSet := hcover
  rw [hT] at hcover
  have hpos (j : Fin 7) : 0<s j := by
    obtain ⟨x,hx⟩ := surj j
    exact Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩,inferInstance⟩
  have ia : ∀ j : Fin 7,
      (j+3)+2=j+5 ∧ (j+3)+4=j ∧ j-1=j+6 ∧
        (j-1)+2=j+1 ∧ (j-1)+4=j+3 := by decide
  obtain ⟨h5,h0,h6,h1,h3⟩ := ia i
  have hcount : p (i+3)+p i+p (i-1)=(∑ j,s j)+s i+s (i+3) := by
    rw [cycleTotal s i]
    simp only [p]
    rw [h5,h0,h1,h3,h6]
    omega
  have ha : a+p (i+3)<n/2 := hu' _
  have one : n/2≤b+p i ∨ n/2≤b+p (i-1) := by
    omega
  let f (j : Fin 7) := s (i+j)
  have hfTotal : a+b+(∑ j,f j)=n := by
    rw [show (∑ j,f j)=(∑ j,s j) from Equiv.sum_comp (Equiv.addLeft i) s]
    exact htotal
  have hfPos (j : Fin 7) : 0<f j := hpos _
  have hfCover : n/2≤b+f 0+f 3 := by
    simpa only [f, add_zero, Nat.add_assoc] using hcover
  have hfA (j : Fin 7) : a+(f j+f (j+2)+f (j+4))<n/2 := by
    simpa only [f, p, add_assoc] using hu' (i+j)
  have hfTwo (j : Fin 7) : b+f j+f (j+2)<n/2 := by
    simpa only [f, add_assoc] using hd2 (i+j)
  have hfThree (j : Fin 7) (hj : j≠0) : b+f j+f (j+3)<n/2 := by
    have hj' : i+j≠i := by
      intro h
      exact hj (add_left_cancel (h.trans (add_zero i).symm))
    simpa only [f, add_assoc] using hone (i+j) hj'
  have hb : 200*b<69*n := hdeg v
  obtain ⟨hn26, hn36⟩ := orderBounds n a b f hn hb hdu hsum hheavy hfTotal hfPos hfA hfTwo hfThree hfCover
  by_cases both : n/2≤b+p i ∧ n/2≤b+p (i-1)
  · exact hboth V G u v htf hn26 helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple (hc4 hn26)
      c surj hc obs he hrdeg hsize hprofile hu' pair_cap root_cap cut hd2
      i hone htotal hcoverSet hfloor htriples hcanonical both
  · have hshort : b+p i<n/2 ∨ b+p (i-1)<n/2 := by
      by_contra! h
      exact both h
    have hfShort : b+(f 0+f 2+f 4)<n/2 ∨ b+(f 6+f 1+f 3)<n/2 := by
      dsimp only [p] at hshort
      rw [h1,h3,h6] at hshort
      simpa only [f, add_zero] using hshort
    have hsingle : (n/2≤b+p i ∧ b+p (i-1)<n/2) ∨ (b+p i<n/2 ∧ n/2≤b+p (i-1)) := by
      rcases one with hi | hj
      · exact Or.inl ⟨hi,lt_of_not_ge fun hj => both ⟨hi,hj⟩⟩
      · exact Or.inr ⟨lt_of_not_ge fun hi => both ⟨hi,hj⟩,hj⟩
    exact honeCover V G u v htf (hn36 hfShort) helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple (hc4 hn26)
      c surj hc obs he hrdeg hsize hprofile hu' pair_cap root_cap cut hd2
      i hone htotal hcoverSet hfloor htriples hcanonical hsingle

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
