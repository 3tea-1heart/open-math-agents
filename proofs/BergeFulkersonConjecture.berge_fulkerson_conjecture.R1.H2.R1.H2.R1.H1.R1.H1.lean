import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H1
open SimpleGraph BergeFulkersonConjecture

variable {V : Type} {G : SimpleGraph V} {S : Set V} {a b c : V}

structure Arm (G : SimpleGraph V) (S : Set V) (a : V) where
  p : V
  pin : p ∈ S
  out : a ∉ S
  R : V → V → Prop
  sub : ∀ {x y}, R x y → G.Adj x y
  rev : ∀ {x y}, R x y → R y x
  one : ∀ x ∈ S, ∃! y, R x y
  away : ∀ x y, x ∉ S → (R x y ↔ x = a ∧ y = p)

lemma Arm.exit (A : Arm G S a) : G.Adj a A.p :=
  A.sub ((A.away a A.p A.out).mpr ⟨rfl, rfl⟩)

structure Trio (G : SimpleGraph V) (S : Set V) (a b c : V) where
  A : Arm G S a
  B : Arm G S b
  C : Arm G S c
  ab : a = b → A.p ≠ B.p
  ac : a = c → A.p ≠ C.p
  bc : b = c → B.p ≠ C.p
  covers : ∀ x y, x ∈ S → G.Adj x y → A.R x y ∨ B.R x y ∨ C.R x y
  big : ∃ x ∈ S, ∃ y ∈ S, x ≠ y

def Trio.flip (T : Trio G S a b c) : Trio G S a c b :=
  ⟨T.A, T.C, T.B, T.ac, T.ab, fun h => (T.bc h.symm).symm,
    fun x y hx h => (T.covers x y hx h).imp_right Or.symm, T.big⟩

def Trio.rot (T : Trio G S a b c) : Trio G S b c a :=
  ⟨T.B, T.C, T.A, T.bc, fun h => (T.ab h.symm).symm, fun h => (T.ac h.symm).symm,
    fun x y hx h => by have := T.covers x y hx h; tauto, T.big⟩

lemma Trio.cut (T : Trio G S a b c) {x y : V} (hx : x ∉ S) (hy : y ∈ S)
    (h : G.Adj x y) :
    (x = a ∧ y = T.A.p) ∨ (x = b ∧ y = T.B.p) ∨ (x = c ∧ y = T.C.p) := by
  rcases T.covers y x hy h.symm with e | e | e
  · exact .inl ((T.A.away x y hx).mp (T.A.rev e))
  · exact .inr (.inl ((T.B.away x y hx).mp (T.B.rev e)))
  · exact .inr (.inr ((T.C.away x y hx).mp (T.C.rev e)))

lemma nbr [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d : IsCubic G)
    (x : V) : ∃ y z w, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      ∀ t, G.Adj x t ↔ t = y ∨ t = z ∨ t = w := by
  obtain ⟨y,z,w,h₁,h₂,h₃,h⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans (d x))
  refine ⟨y,z,w,h₁,h₂,h₃,fun t => ?_⟩
  rw [← G.mem_neighborFinset, h]
  simp

lemma other [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d : IsCubic G)
    {x y : V} (h : G.Adj x y) :
    ∃ z w, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ ∀ t, G.Adj x t ↔ t = y ∨ t = z ∨ t = w := by
  obtain ⟨u,v,w,hu,hv,hw,hn⟩ := nbr d x
  rcases (hn y).mp h with rfl | rfl | rfl
  · exact ⟨v,w,hu,hv,hw,hn⟩
  · exact ⟨u,w,hu.symm,hw,hv,fun t => by rw [hn]; tauto⟩
  · exact ⟨u,v,hv.symm,hw.symm,hu,fun t => by rw [hn]; tauto⟩

lemma lastNbr [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d : IsCubic G)
    {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z) (ne : y ≠ z) :
    ∃ w, G.Adj x w ∧ y ≠ w ∧ z ≠ w ∧ ∀ t, G.Adj x t → t = y ∨ t = z ∨ t = w := by
  obtain ⟨u,v,hu,hv,h,hn⟩ := other d hy
  rcases (hn z).mp hz with he | rfl | rfl
  · exact (ne he.symm).elim
  · exact ⟨v,(hn v).mpr (by tauto),hv,h,fun t => (hn t).mp⟩
  · exact ⟨u,(hn u).mpr (by tauto),hu,h.symm,fun t ht => by have := (hn t).mp ht; tauto⟩

def pair (x y u v : V) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)

lemma pair.rev {x y u v : V} (h : pair x y u v) : pair x y v u := by
  unfold pair at *
  tauto

lemma pair.sub {x y u v : V} (e : G.Adj x y) (h : pair x y u v) : G.Adj u v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact e.symm

def startArm {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : G.Adj y z)
    (xa : G.Adj x a) (ha : a ∉ S) (hs : ∀ t, t ∈ S ↔ t = x ∨ t = y ∨ t = z) :
    Arm G S a where
  p := x
  pin := (hs x).mpr (.inl rfl)
  out := ha
  R u v := pair x a u v ∨ pair y z u v
  sub h := h.elim (pair.sub xa) (pair.sub yz)
  rev h := h.imp pair.rev pair.rev
  one u hu := by
    rw [hs] at hu ha
    have h := yz.ne
    rcases hu with rfl | rfl | rfl
    · exact ⟨a, Or.inl (Or.inl ⟨rfl,rfl⟩), by unfold pair; grind⟩
    · exact ⟨z, Or.inr (Or.inl ⟨rfl,rfl⟩), by unfold pair; grind⟩
    · exact ⟨y, Or.inr (Or.inr ⟨rfl,rfl⟩), by unfold pair; grind⟩
  away u v hu := by rw [hs] at hu; unfold pair; tauto

lemma start [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d : IsCubic G)
    {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) :
    ∃ S a b c, Nonempty (Trio G S a b c) := by
  obtain ⟨a,xa,ya,za,nx⟩ := lastNbr d xy zx.symm yz.ne
  obtain ⟨b,yb,zb,xb,ny⟩ := lastNbr d yz xy.symm zx.ne
  obtain ⟨c,zc,xc,yc,nz⟩ := lastNbr d zx yz.symm xy.ne
  let S : Set V := {t | t = x ∨ t = y ∨ t = z}
  have ha : a ∉ S := by simp [S,xa.ne.symm,ya.symm,za.symm]
  have hb : b ∉ S := by simp [S,xb.symm,yb.ne.symm,zb.symm]
  have hc : c ∉ S := by simp [S,xc.symm,yc.symm,zc.ne.symm]
  let A := startArm xy.ne zx.ne.symm yz xa ha (fun _ => Iff.rfl)
  let B := startArm yz.ne xy.ne.symm zx yb hb (fun _ => by simp only [S,Set.mem_ofPred_eq]; tauto)
  let C := startArm zx.ne yz.ne.symm xy zc hc (fun _ => by simp only [S,Set.mem_ofPred_eq]; tauto)
  refine ⟨S,a,b,c,⟨⟨A,B,C,fun _ => xy.ne,fun _ => zx.ne.symm,fun _ => yz.ne,?_,
    x,Or.inl rfl,y,Or.inr (Or.inl rfl),xy.ne⟩⟩⟩
  intro u v hu h
  simp only [A,B,C,startArm,pair]
  rcases hu with rfl | rfl | rfl
  · rcases nx v h with rfl | rfl | rfl <;> simp
  · rcases ny v h with rfl | rfl | rfl <;> simp
  · rcases nz v h with rfl | rfl | rfl <;> simp

def growSet (S : Set V) (a b : V) : Set V := {x | x ∈ S ∨ x = a ∨ x = b}

-- When two exits meet at a, extend each of their matchings across b.
def reroute (A : Arm G S a) {u : V} (ab : a ≠ b) (hb : b ∉ S)
    (hu : u ∉ growSet S a b) (e : G.Adj b u) : Arm G (growSet S a b) u where
  p := b
  pin := Or.inr (Or.inr rfl)
  out := hu
  R x y := A.R x y ∨ pair b u x y
  sub h := h.elim A.sub (pair.sub e)
  rev h := h.imp A.rev pair.rev
  one x hx := by
    change ¬ (u ∈ S ∨ u = a ∨ u = b) at hu
    rcases hx with hx | rfl | rfl
    · obtain ⟨y,hy,uniq⟩ := A.one x hx
      exact ⟨y, .inl hy, fun v h => h.elim (uniq v) (by unfold pair; grind)⟩
    · refine ⟨A.p,.inl ((A.away _ _ A.out).mpr ⟨rfl,rfl⟩),fun y h => ?_⟩
      dsimp only at h
      rw [A.away _ _ A.out] at h
      unfold pair at h
      grind
    · refine ⟨u,.inr (.inl ⟨rfl,rfl⟩),fun y h => ?_⟩
      dsimp only at h
      rw [A.away _ _ hb] at h
      unfold pair at h
      grind
  away x y hx := by
    change ¬ (x ∈ S ∨ x = a ∨ x = b) at hx
    rw [A.away _ _ (fun h => hx (.inl h))]
    unfold pair
    tauto

-- The third matching keeps its exit and pairs a with b.
def keep (C : Arm G S c) (ha : a ∉ S) (hb : b ∉ S)
    (hc : c ∉ growSet S a b) (e : G.Adj a b) : Arm G (growSet S a b) c where
  p := C.p
  pin := Or.inl C.pin
  out := hc
  R x y := C.R x y ∨ pair a b x y
  sub h := h.elim C.sub (pair.sub e)
  rev h := h.imp C.rev pair.rev
  one x hx := by
    change ¬ (c ∈ S ∨ c = a ∨ c = b) at hc
    have := e.ne
    rcases hx with hx | rfl | rfl
    · obtain ⟨y,hy,uniq⟩ := C.one x hx
      exact ⟨y, .inl hy, fun v h => h.elim (uniq v) (by unfold pair; grind)⟩
    · refine ⟨b,.inr (.inl ⟨rfl,rfl⟩),fun y h => ?_⟩
      dsimp only at h
      rw [C.away _ _ ha] at h
      unfold pair at h
      grind
    · refine ⟨a,.inr (.inr ⟨rfl,rfl⟩),fun y h => ?_⟩
      dsimp only at h
      rw [C.away _ _ hb] at h
      unfold pair at h
      grind
  away x y hx := by
    change ¬ (x ∈ S ∨ x = a ∨ x = b) at hx
    rw [C.away _ _ (fun h => hx (.inl h))]
    unfold pair
    tauto

lemma stays {D : Set V} {x y : V} (h : G.Reachable x y)
    (hx : x ∈ D) (step : ∀ u v, u ∈ D → G.Adj u v → v ∈ D) : y ∈ D := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ h ih => exact step _ _ ih h

lemma noSingleExit (br : G.IsBridgeless) (D : Set V) {x y : V}
    (hx : x ∈ D) (hy : y ∉ D) (e : G.Adj x y)
    (only : ∀ u v, u ∈ D → G.Adj u v → v ∉ D → u = x ∧ v = y) : False := by
  have r : (G.deleteEdges {s(x,y)}).Reachable x y :=
    Classical.byContradiction fun h => br s(x,y) e (isBridge_iff.mpr h)
  apply hy
  refine stays r hx ?_
  intro u v hu h
  obtain ⟨h₁,h₂⟩ := deleteEdges_adj.mp h
  by_contra hv
  obtain ⟨rfl,rfl⟩ := only u v hu h₁ hv
  exact h₂ rfl

lemma grow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d : IsCubic G) (br : G.IsBridgeless) (T : Trio G S a a c) (ne : a ≠ c) :
    ∃ D : Set V, S ⊂ D ∧ ∃ i j k, Nonempty (Trio G D i j k) := by
  have ha := T.A.out
  obtain ⟨b,ab,n₁,n₂,na⟩ := lastNbr d T.A.exit T.B.exit (T.ab rfl)
  have hb : b ∉ S := by
    intro h
    rcases T.cut ha h ab with h | h | h
    · exact n₁ h.2.symm
    · exact n₂ h.2.symm
    · exact ne h.1
  obtain ⟨u,v,au,av,uv,nb⟩ := other d ab.symm
  have bu : G.Adj b u := (nb u).mpr (.inr (.inl rfl))
  have bv : G.Adj b v := (nb v).mpr (.inr (.inr rfl))
  have outside : ∀ x, G.Adj b x → x ≠ T.C.p → x ∉ S := by
    intro x e h hx
    rcases T.cut hb hx e with t | t | t
    · exact ab.ne t.1.symm
    · exact ab.ne t.1.symm
    · exact h t.2
  have bc : b ≠ c := by
    intro h
    have bp : G.Adj b T.C.p := by rw [h]; exact T.C.exit
    have ap : a ≠ T.C.p := fun he => ha (he.symm ▸ T.C.pin)
    obtain ⟨w,bw,aw,pw,nw⟩ := lastNbr d ab.symm bp ap
    have wo := outside w bw pw.symm
    refine noSingleExit br (growSet S a b) (.inr (.inr rfl)) ?_ bw ?_
    · exact fun t => t.elim wo (fun r => r.elim aw.symm bw.ne.symm)
    intro x y hx e hy
    change ¬ (y ∈ S ∨ y = a ∨ y = b) at hy
    have yo : y ∉ S := fun hh => hy (.inl hh)
    rcases hx with hx | rfl | rfl
    · have cut := T.cut yo hx e.symm
      grind
    · have := na y e
      have := T.A.pin
      have := T.B.pin
      grind
    · have := nw y e
      have := T.C.pin
      grind
  have out : ∀ x, G.Adj b x → x ≠ a → x ∉ growSet S a b := by
    intro x e h hx
    rcases hx with hx | hx | hx
    · have cut := T.cut hb hx e
      have := ab.ne
      grind
    · exact h hx
    · exact e.ne hx.symm
  have co : c ∉ growSet S a b := fun h => h.elim T.C.out (fun r => r.elim ne.symm bc.symm)
  let A := reroute T.A ab.ne hb (out u bu au.symm) bu
  let B := reroute T.B ab.ne hb (out v bv av.symm) bv
  let C := keep T.C ha hb co ab
  have bp : b ≠ T.C.p := fun he => hb (he.symm ▸ T.C.pin)
  refine ⟨growSet S a b, ⟨fun _ h => .inl h, fun h => ha (h (.inr (.inl rfl)))⟩,
    u,v,c,⟨⟨A,B,C,fun h => (uv h).elim,fun _ => bp,fun _ => bp,?_,
      a,.inr (.inl rfl),b,.inr (.inr rfl),ab.ne⟩⟩⟩
  intro x y hx e
  rcases hx with hx | rfl | rfl
  · rcases T.covers x y hx e with h | h | h
    · exact .inl (.inl h)
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
  · rcases na y e with rfl | rfl | rfl
    · exact .inl (.inl ((T.A.away _ _ ha).mpr ⟨rfl,rfl⟩))
    · exact .inr (.inl (.inl ((T.B.away _ _ ha).mpr ⟨rfl,rfl⟩)))
    · exact .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  · rcases (nb y).mp e with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    · exact .inl (.inr (.inl ⟨rfl,rfl⟩))
    · exact .inr (.inl (.inr (.inl ⟨rfl,rfl⟩)))

def Arm.sg (A : Arm G S a) : G.Subgraph where
  verts := Set.univ
  Adj := A.R
  adj_sub := A.sub
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ => A.rev⟩

lemma complete [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d : IsCubic G) (conn : G.Connected) (T : Trio G S a a a) :
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  have all : ∀ x : V, x ∈ S ∨ x = a := by
    intro x
    refine stays (D := {v | v ∈ S ∨ v = a}) (conn.preconnected a x) (Or.inr rfl) ?_
    intro u v hu h
    change v ∈ S ∨ v = a
    by_cases hv : v ∈ S
    · exact Or.inl hv
    rcases hu with hu | rfl
    · have cut := T.cut hv hu h.symm
      tauto
    · obtain ⟨w,hw,aw,bw,nw⟩ := lastNbr d T.A.exit T.B.exit (T.ab rfl)
      have eq := nw T.C.p T.C.exit
      have ne₁ := T.ac rfl
      have ne₂ := T.bc rfl
      have hp := T.A.pin
      have hq := T.B.pin
      have hr := T.C.pin
      have ev := nw v h
      grind
  have pm : ∀ A : Arm G S a, A.sg.IsPerfectMatching := by
    intro A
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    intro x _
    rcases all x with hx | rfl
    · exact A.one x hx
    · exact ⟨A.p,(A.away _ _ A.out).mpr ⟨rfl,rfl⟩,
        fun y h => ((A.away _ _ A.out).mp h).2⟩
  let M : Fin 5 → G.Subgraph := ![T.A.sg,T.B.sg,T.C.sg,T.A.sg,T.B.sg]
  refine ⟨M,?_,?_⟩
  · intro i
    fin_cases i
    · exact pm T.A
    · exact pm T.B
    · exact pm T.C
    · exact pm T.A
    · exact pm T.B
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have h : G.Adj x y := he
    rcases all x with hx | rfl
    · rcases T.covers x y hx h with e | e | e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
    · have hy := (all y).resolve_right h.ne.symm
      rcases T.covers y _ hy h.symm with e | e | e
      · exact ⟨0,T.A.rev e⟩
      · exact ⟨1,T.B.rev e⟩
      · exact ⟨2,T.C.rev e⟩

lemma pkg (T : Trio G S a b c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ (S : Set V) (p q : Fin 3 → V) (R : Fin 3 → V → V → Prop),
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i x y, R i x y → G.Adj x y) ∧ (∀ i x y, R i x y → R i y x) ∧
      (∀ i x, x ∈ S → ∃! y, R i x y) ∧
      (∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)) ∧
      (∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y) := by
  refine ⟨S, ![T.A.p,T.B.p,T.C.p], ![a,b,c], ![T.A.R,T.B.R,T.C.R],
    T.big,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ab,ac,bc,ab.symm,ac.symm,bc.symm]
  · intro i
    fin_cases i
    · exact T.A.pin
    · exact T.B.pin
    · exact T.C.pin
  · intro i
    fin_cases i
    · exact T.A.out
    · exact T.B.out
    · exact T.C.out
  · intro i x y
    fin_cases i
    · exact T.A.sub
    · exact T.B.sub
    · exact T.C.sub
  · intro i x y
    fin_cases i
    · exact T.A.rev
    · exact T.B.rev
    · exact T.C.rev
  · intro i
    fin_cases i
    · exact T.A.one
    · exact T.B.one
    · exact T.C.one
  · intro i
    fin_cases i
    · exact T.A.away
    · exact T.B.away
    · exact T.C.away
  · intro x y hx e
    rcases T.covers x y hx e with r | r | r
    · exact ⟨0,r⟩
    · exact ⟨1,r⟩
    · exact ⟨2,r⟩

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H1

open OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ conn d br tri
  obtain ⟨x,y,z,xy,yz,zx⟩ := tri
  obtain ⟨D,i,j,k,hD⟩ := start d xy yz zx
  let F := Finset.univ.filter fun S : Set V => ∃ a b c, Nonempty (Trio G S a b c)
  have hd : D ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,k,hD⟩
  obtain ⟨S,hs,maxS⟩ := Finset.exists_max_image F Set.ncard ⟨D,hd⟩
  obtain ⟨a,b,c,⟨T⟩⟩ := (Finset.mem_filter.mp hs).2
  have same : ∀ u v, Trio G S u u v → u = v := by
    intro u v R
    by_contra ne
    obtain ⟨D,lt,t⟩ := grow d br R ne
    exact (Set.ncard_lt_ncard lt (Set.toFinite D)).not_ge
      (maxS D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩))
  by_cases ab : a = b
  · subst b
    have := same _ _ T
    subst c
    exact .inl (complete d conn T)
  by_cases ac : a = c
  · subst c
    exact (ab (same _ _ T.flip)).elim
  by_cases bc : b = c
  · subst c
    exact (ab (same _ _ T.rot).symm).elim
  exact .inr (pkg T ab ac bc)
