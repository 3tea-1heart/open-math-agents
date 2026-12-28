import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3

-- Credit: @LiamQuatrevaux
-- Perfect matching lift, after Broersma and Hoede (1999).
-- We need only a spanning tree of the contraction. Combining the two
-- distance parities gives the required orientation without choosing paths.

open SimpleGraph

namespace OMA.PairLiftH4

lemma span {V W : Type} (T : SimpleGraph V) (tree : T.IsTree) (r : V → W)
    (onto : Function.Surjective r) :
    ∃ S : SimpleGraph W, S.IsTree ∧ ∀ i j, S.Adj i j →
      ∃ x y, T.Adj x y ∧ r x = i ∧ r y = j := by
  let Q : SimpleGraph W := {
    Adj := fun i j => i ≠ j ∧ ∃ x y, T.Adj x y ∧ r x = i ∧ r y = j
    symm := ⟨by
      rintro i j ⟨ne,x,y,h,hx,hy⟩
      exact ⟨ne.symm,y,x,h.symm,hy,hx⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  have : Nonempty W := tree.connected.nonempty.map r
  have conn : Q.Connected := by
    constructor
    intro i j
    obtain ⟨a,rfl⟩ := onto i
    obtain ⟨b,rfl⟩ := onto j
    have walk : Relation.ReflTransGen T.Adj a b :=
      (reachable_iff_reflTransGen a b).mp (tree.connected.preconnected a b)
    induction walk with
    | refl => exact .rfl
    | @tail x y _ e ih =>
      by_cases he : r x = r y
      · rwa [← he]
      · have edge : Q.Adj (r x) (r y) := ⟨he,x,y,e,rfl,rfl⟩
        exact ih.trans edge.reachable
  obtain ⟨S,le,st⟩ := conn.exists_isTree_le
  exact ⟨S,st,fun i j e => (show Q.Adj i j from le e).2⟩

lemma odd_width (n d : ℕ) (hd : 1 ≤ d) (bound : d ≤ 2*n-1) (odd : d%2 = 1) :
    ∃ k : ℕ, k < n ∧ Nat.dist (2*k) (2*n-1-2*k) = d := by
  unfold Nat.dist
  by_cases h : (2*n-1-d)%4 = 0
  · exact ⟨(2*n-1-d)/4, by omega, by omega⟩
  · exact ⟨(2*n-1+d)/4, by omega, by omega⟩

end OMA.PairLiftH4

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3.H1 := by
  classical
  intro V _ _ T _ tree matchData
  rcases matchData with ⟨P, inv, adj⟩
  intro spider no123 noSpider ih m
  obtain ⟨o⟩ := tree.connected.nonempty
  let W := {x : V // T.dist o x % 2 = 0}
  have flip (x : V) : T.dist o x % 2 ≠ T.dist o (P x) % 2 := by
    have := tree.dist_eq_dist_add_one_of_adj o (adj x)
    omega
  let r : V → W := fun x => if h : T.dist o x % 2 = 0 then ⟨x,h⟩
    else ⟨P x,by have := flip x; omega⟩
  have rep (w : W) : r w.val = w := by
    simp [r,w.property]
  have same (x : V) : r (P x) = r x := by
    have := flip x
    apply Subtype.ext
    unfold r
    split <;> split <;> simp only [inv x] <;> omega
  let back : W × Bool → V := fun w => if w.2 then P w.1.val else w.1.val
  have proj (w : W) (b : Bool) : r (back (w,b)) = w := by
    cases b <;> simp [back,same,rep]
  have two (x : V) : x = (r x).val ∨ x = P (r x).val := by
    unfold r
    split <;> simp [inv x]
  have bij : Function.Bijective back := by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ e
      have eq := congrArg r e
      rw [proj,proj] at eq
      subst j
      have ne := (adj i.val).ne
      cases b <;> cases c
      · rfl
      · exact False.elim (ne e)
      · exact False.elim (ne e.symm)
      · rfl
    · intro x
      rcases two x with e|e
      · exact ⟨(r x,false),e.symm⟩
      · exact ⟨(r x,true),e.symm⟩
  have card := Fintype.card_congr (Equiv.ofBijective back bij)
  rw [Fintype.card_prod,Fintype.card_bool] at card
  have tm : m + 1 = Fintype.card V := tree.card_edgeFinset
  obtain ⟨S,st,liftEdge⟩ := OMA.PairLiftH4.span T tree r (fun w => ⟨w.val,rep w⟩)
  let _ : DecidableRel S.Adj := Classical.decRel _
  obtain ⟨g,gi,gb,gc⟩ := ih S st (by omega)
  let n := Fintype.card W
  have sm : S.edgeFinset.card + 1 = n := st.card_edgeFinset
  have size : m = 2*n-1 := by unfold n; omega
  have rangeG (w : W) : g w < n := by have := gb w; omega
  have onto : ∀ k < n, ∃ w, g w = k := by
    let b : W → Fin n := fun w => ⟨g w,rangeG w⟩
    have hb : Function.Bijective b := (Fintype.bijective_iff_injective_and_card b).mpr
      ⟨fun _ _ e => gi (congrArg Fin.val e), by rw [Fintype.card_fin]⟩
    intro k hk
    obtain ⟨w,e⟩ := hb.2 ⟨k,hk⟩
    exact ⟨w,congrArg Fin.val e⟩
  let side := fun x => T.dist o x % 2 = S.dist (r o) (r x) % 2
  have opposite (x : V) : side (P x) ↔ ¬ side x := by
    unfold side
    rw [same]
    have := flip x
    omega
  let f := fun x => if side x then 2*g (r x) else m-2*g (r x)
  have limit (x : V) : 2*g (r x) ≤ m := by have := rangeG (r x); omega
  have complement (x : V) : f x + f (P x) = m := by
    unfold f
    have := limit x
    have := opposite x
    split <;> split <;> rw [same] <;> first | tauto | omega
  refine ⟨f,?_,?_,?_⟩
  · intro x y eq
    have hx := limit x
    have hy := limit y
    have rr : r x = r y := by
      apply gi
      unfold f at eq
      split at eq <;> split at eq <;> omega
    have diff (z : V) : f z ≠ f (P z) := by have := complement z; omega
    have ey := two y
    rw [← rr] at ey
    rcases two x with ex|ex <;> rcases ey with ey|ey
    · exact ex.trans ey.symm
    · exact False.elim (diff x (by rw [eq,ex]; exact congrArg f ey))
    · exact False.elim (diff y (by rw [← eq,ey]; exact congrArg f ex))
    · exact ex.trans ey.symm
  · intro x
    unfold f
    split <;> have := limit x <;> omega
  · intro d hd
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hd
    by_cases even : d%2 = 0
    · obtain ⟨i,j,e,w⟩ := gc (d/2) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      obtain ⟨x,y,xy,rx,ry⟩ := liftEdge i j e
      have align : side x ↔ side y := by
        unfold side
        rw [rx,ry]
        have := tree.dist_eq_dist_add_one_of_adj o xy
        have := st.dist_eq_dist_add_one_of_adj (r o) e
        omega
      refine ⟨x,y,xy,?_⟩
      have hx := rangeG i
      have hy := rangeG j
      unfold f
      unfold Nat.dist at w ⊢
      split <;> split <;> rw [rx,ry] <;> omega
    · obtain ⟨k,hk,w⟩ := OMA.PairLiftH4.odd_width n d lo (by omega) (by omega)
      obtain ⟨i,e⟩ := onto k hk
      refine ⟨i.val,P i.val,adj i.val,?_⟩
      unfold f
      have := opposite i.val
      split <;> split <;> rw [same,rep,e] <;>
        first | (rw [size]; exact w) | (rw [size]; exact (Nat.dist_comm _ _).trans w) | tauto
