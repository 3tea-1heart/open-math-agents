import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
-- Credit: @ThatServerGuy

/-!
Transfer a marked book along its central edges and count contacts on each side.
-/

/- Moving a book from one link to the links of its two shared vertices. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- At x, the edge yz and two nonadjacent tips a,b form two triangles. -/
structure Book61 (J : SimpleGraph (Fin n)) (x y z a b : Fin n) : Prop where
  xy : J.Adj x y
  xz : J.Adj x z
  xa : J.Adj x a
  xb : J.Adj x b
  yz : J.Adj y z
  ya : J.Adj y a
  yb : J.Adj y b
  za : J.Adj z a
  zb : J.Adj z b
  ne : a ≠ b
  tips : ¬ J.Adj a b

/-- Rooted finite test. In a nine-link we apply this only when j has
graph degree eight. Its link degree in either test is exactly four. -/
def BookSlots61 (J : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k a b, Book61 J i j k a b →
    ((univ.filter (J.Adj i)).filter (J.Adj j)).card = 4 →
    ((univ.filter (J.Adj i)).card = 9 → (univ.filter (J.Adj j)).card = 8) →
    let V : Finset (Fin n) := {j,k,a,b}
    let W := (univ.filter (J.Adj i)) \ V
    (∀ r ∈ V, (W.filter (J.Adj r)).card ≤ 1) ∧
    ((univ.filter (J.Adj i)).card = 9 →
      ∃ l : Fin n → Prop, ∀ u ∈ W, ∀ v ∈ W, J.Adj u v → (l u ↔ ¬ l v))

variable {J : SimpleGraph (Fin n)} {x y z a b : Fin n}

lemma Book61.atY (h : Book61 J x y z a b) : Book61 J y x z a b :=
  ⟨h.xy.symm,h.yz,h.ya,h.yb,h.xz,h.xa,h.xb,h.za,h.zb,h.ne,h.tips⟩

lemma Book61.atZ (h : Book61 J x y z a b) : Book61 J z x y a b :=
  ⟨h.xz.symm,h.yz.symm,h.za,h.zb,h.xy,h.xa,h.xb,h.ya,h.yb,h.ne,h.tips⟩

lemma Book61.four (h : Book61 J x y z a b) : ({y,z,a,b} : Finset _).card = 4 := by
  simp [h.yz.ne,h.ya.ne,h.yb.ne,h.za.ne,h.zb.ne,h.ne]

private def BookArm61 (J : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (i : Fin n) :=
  (∀ r ∈ Q, i ≠ r → J.Adj i r) ∧
  (∀ r ∈ Q, i ≠ r → ∀ u ∉ Q, ∀ v ∉ Q,
    J.Adj i u → J.Adj r u → J.Adj i v → J.Adj r v → u = v) ∧
  (let U := (univ.filter (J.Adj i)) \ Q
   U.card = 4 ∨ ∃ l : Fin n → Prop, ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → (l a ↔ ¬ l b))

private lemma Book61.arm (h : Book61 J x y z a b) (slots : BookSlots61 J)
    (d : ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4)
    (q : (univ.filter (J.Adj x)).card = 8 ∨ (univ.filter (J.Adj x)).card = 9)
    (low : (univ.filter (J.Adj x)).card = 9 → (univ.filter (J.Adj y)).card = 8) :
    BookArm61 J {x,y,z,a,b} x := by
  let V : Finset (Fin n) := {y,z,a,b}
  let P := univ.filter (J.Adj x)
  have sub : V ⊆ P := by
    intro r hr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [V,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact h.xy
    · exact h.xz
    · exact h.xa
    exact h.xb
  obtain ⟨few,shape⟩ := slots _ _ _ _ _ h d low
  refine ⟨?_,?_,?_⟩
  · intro r hr xr
    exact (mem_filter.mp (sub ((mem_insert.mp hr).resolve_left xr.symm))).2
  · intro r hr xr u hu v hv xu ru xv rv
    have i : r ∈ V := (mem_insert.mp hr).resolve_left xr.symm
    have m (w) (hw : w ∉ insert x V) (xw : J.Adj x w) (rw' : J.Adj r w) :
        w ∈ (P \ V).filter (J.Adj r) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,xw⟩,
        fun e => hw (mem_insert_of_mem e)⟩,rw'⟩
    exact card_le_one.mp (few r i) _ (m u hu xu ru) _ (m v hv xv rv)
  have eq : P \ insert x V = P \ V := by
    ext u
    by_cases ux : u = x
    · subst u
      simp [P]
    simp [ux]
  change (P \ insert x V).card = 4 ∨
    ∃ l : Fin n → Prop, ∀ u ∈ P \ insert x V, ∀ v ∈ P \ insert x V, J.Adj u v → (l u ↔ ¬ l v)
  rw [eq]
  rcases q with q|q
  · left
    have size : P.card = 8 := q
    rw [card_sdiff_of_subset sub,size,h.four]
  exact .inr (shape q)

/-- The shared slots have the same degree after moving the root. In a
nine-link the new slot is the original degree-eight root. -/
theorem bookGlue61 (J : SimpleGraph (Fin n)) (x y z a b : Fin n)
    (low : (univ.filter (J.Adj x)).card = 8) (h : Book61 J x y z a b)
    (dy : ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4)
    (dz : ((univ.filter (J.Adj x)).filter (J.Adj z)).card = 4)
    (degrees : ∀ i j, J.Adj i j →
      (univ.filter (J.Adj i)).card = 8 ∨ (univ.filter (J.Adj i)).card = 9)
    (slots : BookSlots61 J) :
    ∃ T Q : Finset (Fin n), T.card = 3 ∧ Q.card = 5 ∧
    T ⊆ Q ∧ (∀ i ∈ T, ∀ j ∈ Q, i ≠ j → J.Adj i j) ∧
    (∀ i ∈ Q, ∀ j ∈ Q, J.Adj i j → i ∈ T ∨ j ∈ T) ∧
    (∀ i ∈ T, ∀ j ∈ Q, i ≠ j → ∀ u ∉ Q, ∀ v ∉ Q,
      J.Adj i u → J.Adj j u → J.Adj i v → J.Adj j v → u = v) ∧
    (∀ i ∈ T, let U := (univ.filter (J.Adj i)) \ Q
      U.card = 4 ∨ ∃ l : Fin n → Prop, ∀ u ∈ U, ∀ v ∈ U, J.Adj u v → (l u ↔ ¬ l v)) := by
  let T : Finset (Fin n) := {x,y,z}
  let Q : Finset (Fin n) := {x,y,z,a,b}
  have flip (i) :
      (univ.filter (J.Adj i)).filter (J.Adj x) = (univ.filter (J.Adj x)).filter (J.Adj i) := by
    ext r
    simp [and_comm]
  have ay := h.atY.arm slots (by rw [flip]; exact dy) (degrees _ _ h.xy.symm) (fun _ => low)
  have az := h.atZ.arm slots (by rw [flip]; exact dz) (degrees _ _ h.xz.symm) (fun _ => low)
  have eqy : ({y,x,z,a,b} : Finset _) = Q := by ext r; simp [Q]; tauto
  have eqz : ({z,x,y,a,b} : Finset _) = Q := by ext r; simp [Q]; tauto
  rw [eqy] at ay
  rw [eqz] at az
  have arm (i) (hi : i ∈ T) : BookArm61 J Q i := by
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact h.arm slots dy (.inl low) (by omega)
    · exact ay
    exact az
  have sub : T ⊆ Q := by
    intro i hi
    simp only [T,mem_insert,mem_singleton] at hi
    simp only [Q,mem_insert,mem_singleton]
    tauto
  have ends (i) (hi : i ∈ Q) (ni : i ∉ T) : i = a ∨ i = b := by
    simp only [Q,T,mem_insert,mem_singleton] at hi ni
    tauto
  refine ⟨T,Q,?_,?_,sub,fun i hi => (arm i hi).1,?_,
    fun i hi => (arm i hi).2.1,fun i hi => (arm i hi).2.2⟩
  · simp [T,h.xy.ne,h.xz.ne,h.yz.ne]
  · unfold Q
    rw [card_insert_of_notMem (show x ∉ ({y,z,a,b} : Finset _) by
      simp [h.xy.ne,h.xz.ne,h.xa.ne,h.xb.ne]),h.four]
  intro i hi j hj ij
  by_contra! notT
  rcases ends i hi notT.1 with rfl|rfl <;> rcases ends j hj notT.2 with rfl|rfl
  · exact J.irrefl ij
  · exact h.tips ij
  · exact h.tips ij.symm
  exact J.irrefl ij

/-- The rich-link test must supply a book with both shared vertices of
link degree four. This requirement is used once for each change of root. -/
def RichBook61 (J : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∃ y z a b, Book61 J x y z a b ∧
    ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4 ∧
    ((univ.filter (J.Adj x)).filter (J.Adj z)).card = 4
end Assignment61

open SimpleGraph Finset Assignment61
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro n J _V P q M high data range facts nf bk rich slots
  obtain ⟨v,low,y,z,a,b,h,dy,dz⟩ := rich
  obtain ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,tips⟩ := h
  have obj : Book61 J v y z a b := ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,tips⟩
  refine bookGlue61 J v y z a b low obj dy dz ?_ ?_
  · intro i j ij
    have lb := (data.2 i ⟨j,mem_filter.mpr ⟨mem_univ _,ij⟩⟩).1
    rcases range i with small | big
    · exact Or.inl (le_antisymm small lb)
    · exact Or.inr big.1
  · intro i j k u w c
    exact slots i j k u w ⟨c.xy,c.xz,c.xa,c.xb,c.yz,c.ya,c.yb,c.za,c.zb,c.ne,c.tips⟩
