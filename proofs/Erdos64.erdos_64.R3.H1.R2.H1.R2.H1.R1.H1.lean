import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H1_R1
import Mathlib
/-
This step covers at most ten vertices only. A triangle-free simple graph
of minimum degree at least three in this range has a cycle of length
four or eight. The extra connectivity and path hypotheses are consistent
with these assumptions. The hypotheses do not contradict each other.
Erdos Problem 64 stays open.
This text was written by an AI model (GPT-6.3 Astra).
-/

namespace TenBranches

open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Goal (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem square {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : Goal G := by
  refine ⟨2, a, .cons ab (.cons bc (.cons cd (.cons da .nil))), le_rfl, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, (by decide : 3 ≤ 4)⟩
  rw [Walk.isPath_def]
  change [b,c,d,a].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  have := ab.ne
  have := bc.ne
  have := cd.ne
  have := da.ne
  grind (splits := 70) only

def Free (G : SimpleGraph V) : Prop :=
  ∀ a b, G.Adj a b → ¬ ∃ x, G.Adj a x ∧ G.Adj b x

theorem separate (h : ¬ Goal G) {r x y a b : V}
    (rx : G.Adj r x) (ry : G.Adj r y) (xy : x ≠ y)
    (xa : G.Adj x a) (yb : G.Adj y b) (ar : a ≠ r) : a ≠ b := by
  rintro rfl
  exact h (square rx xa yb.symm ry.symm (Ne.symm ar) xy)

theorem outside (t : Free G) {r x a : V} (rx : G.Adj r x)
    (xa : G.Adj x a) : ¬ G.Adj r a :=
  fun ra => t r x rx ⟨a, ra, xa⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem extra (d : 3 ≤ G.minDegree) (x a b : V) :
    ∃ c, G.Adj x c ∧ c ≠ a ∧ c ≠ b := by
  classical
  have hc : ( {a,b} : Finset V).card < (G.neighborFinset x).card :=
    lt_of_lt_of_le (Nat.lt_succ_of_le Finset.card_le_two) (d.trans (G.minDegree_le_degree x))
  obtain ⟨c, hc, h⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨c, (G.mem_neighborFinset x c).mp hc, by simpa using h⟩

theorem pair (d : 3 ≤ G.minDegree) (x r : V) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ r ∧ b ≠ r ∧ a ≠ b := by
  obtain ⟨a, ha, ar, _⟩ := extra d x r r
  obtain ⟨b, hb, br, ba⟩ := extra d x r a
  exact ⟨a,b,ha,hb,ar,br,ba.symm⟩

theorem three (d : 3 ≤ G.minDegree) (r : V) :
    ∃ x y z, G.Adj r x ∧ G.Adj r y ∧ G.Adj r z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,y,hx,hy,_,_,xy⟩ := pair d r r
  obtain ⟨z,hz,zx,zy⟩ := extra d r x y
  exact ⟨x,y,z,hx,hy,hz,xy,zx.symm,zy.symm⟩

theorem near (n : Fintype.card V ≤ 10) (d : 3 ≤ G.minDegree)
    (t : Free G) (h : ¬ Goal G) (r w : V) (rw : r ≠ w) (nw : ¬ G.Adj r w) :
    ∃ v, G.Adj r v ∧ G.Adj v w := by
  obtain ⟨x,y,z,rx,ry,rz,xy,xz,yz⟩ := three d r
  obtain ⟨a,b,xa,xb,ar,br,ab⟩ := pair d x r
  obtain ⟨c,e,yc,ye,cr,er,ce⟩ := pair d y r
  obtain ⟨f,g,zf,zg,fr,gr,fg⟩ := pair d z r
  have := rx.ne
  have := ry.ne
  have := rz.ne
  have := outside t rx xa
  have := outside t rx xb
  have := outside t ry yc
  have := outside t ry ye
  have := outside t rz zf
  have := outside t rz zg
  have := separate h rx ry xy xa yc ar
  have := separate h rx ry xy xa ye ar
  have := separate h rx ry xy xb yc br
  have := separate h rx ry xy xb ye br
  have := separate h rx rz xz xa zf ar
  have := separate h rx rz xz xa zg ar
  have := separate h rx rz xz xb zf br
  have := separate h rx rz xz xb zg br
  have := separate h ry rz yz yc zf cr
  have := separate h ry rz yz yc zg cr
  have := separate h ry rz yz ye zf er
  have := separate h ry rz yz ye zg er
  by_contra hn
  have nx : ¬ G.Adj x w := fun hw => hn ⟨x,rx,hw⟩
  have ny : ¬ G.Adj y w := fun hw => hn ⟨y,ry,hw⟩
  have nz : ¬ G.Adj z w := fun hw => hn ⟨z,rz,hw⟩
  have hl : [r,x,y,z,a,b,c,e,f,g,w].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind (splits := 70) only
  exact (by decide : ¬ 11 ≤ 10) (hl.length_le_card.trans n)

theorem octagon (n : Fintype.card V ≤ 10) (d : 3 ≤ G.minDegree)
    (t : Free G) (r : V) : Goal G := by
  by_contra h
  obtain ⟨x,y,z,rx,ry,rz,xy,xz,yz⟩ := three d r
  obtain ⟨a,b,xa,xb,ar,br,ab⟩ := pair d x r
  have ra := outside t rx xa
  have rb := outside t rx xb
  have ya : ¬ G.Adj y a := fun e => separate h rx ry xy xa e ar rfl
  have zb : ¬ G.Adj z b := fun e => separate h rx rz xz xb e br rfl
  obtain ⟨u,yu,ua⟩ := near n d t h y a (by grind only) ya
  obtain ⟨v,zv,vb⟩ := near n d t h z b (by grind only) zb
  have ru := outside t ry yu
  have rv := outside t rz zv
  have xu := outside t xa ua.symm
  have xv := outside t xb vb.symm
  have ur : u ≠ r := fun e => ra (e ▸ ua)
  have vr : v ≠ r := fun e => rb (e ▸ vb)
  have := separate h ry rz yz yu zv ur
  have := separate h rx ry xy xa yu ar
  have := separate h rx ry xy xb yu br
  have := separate h rx rz xz xa zv ar
  have := separate h rx rz xz xb zv br
  have := rx.ne
  have := ry.ne
  have := rz.ne
  apply h
  refine ⟨3,r,.cons ry (.cons yu (.cons ua (.cons xa.symm (.cons xb
    (.cons vb.symm (.cons zv.symm (.cons rz.symm .nil))))))), by decide, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, (by decide : 3 ≤ 8)⟩
  rw [Walk.isPath_def]
  change [y,u,a,x,b,v,z,r].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind (splits := 70) only

end TenBranches

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H1_R1.H1 := by
  intro V G _ _ n d _ t _ _
  rcases isEmpty_or_nonempty V with he | hr
  · have h := G.minDegree_of_subsingleton
    omega
  · exact TenBranches.octagon n d t (Classical.choice hr)
