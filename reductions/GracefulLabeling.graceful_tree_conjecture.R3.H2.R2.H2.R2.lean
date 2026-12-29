import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R2 of step GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R2

open SimpleGraph

/- A reduction by pruning and reordering.

All calls of the two hypotheses are on strictly smaller trees already
known to be graceful. H1 is a gluing problem with a zero at the same
vertex of each individual branch. H2 is a leaf problem at a branching
vertex with a second available bunch of leaves.

The proof first prunes to a marked leaf. Without a separate bunch, the
endpoint argument follows a chain, peeling side leaves as it goes.
At the first remaining branch vertex, it handles repeated branches and
the interval join directly. A separate bunch lets us switch to a
leaf right at a branching vertex. Here a single cut works for a whole
block of new leaves. For the exceptional two-bunch core we give a
direct three-bunch construction.

The single-leaf gap idea is attributed to E. Pegg, Jr. in
https://mathworld.wolfram.com/GracefulTreeConjecture.html .
The shape of the obstructions was suggested by the discussion of
van Bussel in Luiz, Campos and Richter, Some families of 0-rotatable
graceful caterpillars, IC-17-12 (2017). No classification of such obstructions is assumed. -/

/- Seek an endpoint only on an already graceful tree at a vertex from which
each edge starts a path of length three, with no separate bunch of leaves
next to a branch vertex. Every individual rooted branch already admits a
zero at the common vertex. The proof handles repeated copies and the
case where a whole branch fits into a single interval at a suitable cut. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
  let A := S.Adj
  let m := S.edgeFinset.card
  let n := Fintype.card W
  let G (f : W → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ m) ∧
    ∀ d ∈ Finset.Icc 1 m, ∃ x y, A x y ∧ Nat.dist (f x) (f y) = d
  S.IsTree → (∃ g, G g) → ∀ p,
  let branch (B : Finset W) := B.card < n ∧ (S.induce (↑B : Set W)).IsTree ∧
    (∀ a b, a ∈ B → b ∈ B → A p a → A p b → a = b) ∧
    ∀ a ∈ B, a ≠ p → ∀ b, A a b → b ∈ B
  (∃ a b, A p a ∧ A p b ∧ a ≠ b) →
  (∀ a, A p a → ∃ b c, A a b ∧ b ≠ p ∧ A b c ∧ c ≠ a) →
  (¬ ∃ z q a b w, A z q ∧ A z w ∧ w ≠ q ∧ A q a ∧ A q b ∧
    a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ (∀ y, A z y → y ≠ q → ∀ t, A y t → t = z) ∧
    z ≠ p ∧ ¬ A z p) →
  (¬ ∃ (B : Finset W) (h : p ∈ B) (k : ℕ) (φ : ℕ → ↥B → W),
    2 ≤ k ∧ branch B ∧ n = k * (B.card - 1) + 1 ∧ (∀ i < k, φ i ⟨p,h⟩ = p) ∧
    (∀ i < k, ∀ a b : ↥B, A a b → A (φ i a) (φ i b)) ∧ ∀ v, ∃ i < k, ∃ x, φ i x = v) →
  (∀ (B : Finset W) (h : p ∈ B), branch B →
    let e := (S.induce (↑B : Set W)).edgeFinset.card
    ∃ f : ↥B → ℕ, f ⟨p,h⟩ = 0 ∧ Function.Injective f ∧ (∀ x, f x ≤ e) ∧
      ∀ d ∈ Finset.Icc 1 e, ∃ x y : ↥B, A x y ∧ Nat.dist (f x) (f y) = d) →
  (¬ ∃ (D : Finset W) (t : W) (c : ℕ) (f : W → ℕ),
    let k := D.card
    p ∉ D ∧ t ∈ D ∧ A p t ∧ 0 < c ∧ k ∣ c + f t ∧ f p = 0 ∧ c+k ≤ m+1 ∧
    (∀ x ∈ D, f x < k) ∧ (∀ x ∉ D, f x + k ≤ m) ∧
    (∀ x y, (x ∈ D ↔ y ∈ D) → f x = f y → x = y) ∧
    (∀ d, 1 ≤ d → d < k → ∃ x ∈ D, ∃ y ∈ D, A x y ∧ Nat.dist (f x) (f y) = d) ∧
    (∀ d, 1 ≤ d → d+k ≤ m → ∃ x ∉ D, ∃ y ∉ D, A x y ∧ f x+d = f y ∧
      ((f x < c ∧ c ≤ f y) ↔ ¬ (k ∣ d ∧ d < c + f t)))) →
  ∃ g : W → ℕ, g p = 0 ∧ G g

/- When there is another such bunch, allow an interior cut in the old
order, or a two-bunch core which will be handled by a direct construction. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
    S.IsTree → (∃ g : W → ℕ, Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    ∀ r p, S.Adj r p → (∀ y, S.Adj r y → y = p) →
    (∃ a b, S.Adj p a ∧ S.Adj p b ∧ a ≠ b ∧ a ≠ r ∧ b ≠ r) →
    (∃ z q a b w, S.Adj z q ∧ S.Adj z w ∧ w ≠ q ∧
        S.Adj q a ∧ S.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, S.Adj z y → y ≠ q → ∀ t, S.Adj y t → t = z) ∧
        z ≠ r ∧ ¬ S.Adj z r) →
    (∃ (g : W → ℕ) (c D : ℕ), Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
        (∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) ∧
        c ≤ S.edgeFinset.card + 1 ∧ 1 ≤ D ∧ D ≤ S.edgeFinset.card + 1 ∧
        (g r + D = c ∨ g r + 1 = c + D) ∧
        ∀ x y, S.Adj x y →
          ((g x < c ∧ c ≤ g y ∨ g y < c ∧ c ≤ g x) ↔ D ≤ Nat.dist (g x) (g y))) ∨
      ∃ (u v : W) (A B : Finset W), S.Adj p u ∧ S.Adj p v ∧
        (∀ x ∈ A, S.Adj u x) ∧ (∀ x ∈ B, S.Adj v x) ∧
        (∀ x, x = p ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B) ∧
        Fintype.card W = A.card + B.card + 4 ∧ 0 < A.card ∧ 0 < B.card

/-- Insert one whole branch D. Write k for its size and L for the
joining width. The widths k, 2k, ... below L stay on one side of the
cut, and every other width of the complement increases by k. This
includes alpha labeling of the complement as the special case L = k. -/
lemma join_at {W : Type} [Fintype W] [DecidableEq W]
    {S : SimpleGraph W} [DecidableRel S.Adj] (p : W)
    (parts : ∃ (D : Finset W) (t : W) (c : ℕ) (f : W → ℕ),
        p ∉ D ∧ t ∈ D ∧ S.Adj p t ∧ 0 < c ∧ D.card ∣ c + f t ∧ f p = 0 ∧
        c + D.card ≤ S.edgeFinset.card + 1 ∧
        (∀ x ∈ D, f x < D.card) ∧ (∀ x ∉ D, f x + D.card ≤ S.edgeFinset.card) ∧
        (∀ x y, (x ∈ D ↔ y ∈ D) → f x = f y → x = y) ∧
        (∀ d, 1 ≤ d → d < D.card → ∃ x ∈ D, ∃ y ∈ D,
          S.Adj x y ∧ Nat.dist (f x) (f y) = d) ∧
        (∀ d, 1 ≤ d → d + D.card ≤ S.edgeFinset.card → ∃ x ∉ D, ∃ y ∉ D,
          S.Adj x y ∧ f x + d = f y ∧
          ((f x < c ∧ c ≤ f y) ↔ ¬ (D.card ∣ d ∧ d < c + f t)))) :
    ∃ g : W → ℕ, g p = 0 ∧ Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d := by
  obtain ⟨D,t,c,f,hp,ht,pt,hc,eq,fp,span,inside,outside,inj,low,high⟩ := parts
  let g (x : W) := if x ∈ D then c + f x else if f x < c then f x else f x + D.card
  have gp : g p = 0 := by simp [g,hp,fp,hc]
  refine ⟨g,gp,?_,?_,?_⟩
  · intro x y h
    by_cases hx : x ∈ D
    · have bx := inside x hx
      by_cases hy : y ∈ D
      · exact inj x y (iff_of_true hx hy) (by simpa [g,hx,hy] using h)
      · simp only [g,if_pos hx,if_neg hy] at h
        split at h <;> omega
    · by_cases hy : y ∈ D
      · have bound := inside y hy
        simp only [g,if_neg hx,if_pos hy] at h
        split at h <;> omega
      · apply inj x y (iff_of_false hx hy)
        simp only [g,if_neg hx,if_neg hy] at h
        split_ifs at h <;> omega
  · intro x
    by_cases hx : x ∈ D
    · have small := inside x hx
      simp only [g,if_pos hx]
      omega
    · have bound := outside x hx
      simp only [g,if_neg hx]
      split <;> omega
  · intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    have hk : 0 < D.card := Finset.card_pos.mpr ⟨t,ht⟩
    have bound := inside t ht
    have hl : D.card ≤ c + f t := Nat.le_of_dvd (by omega) eq
    by_cases small : d < D.card
    · obtain ⟨x,hx,y,hy,hxy,width⟩ := low d lo small
      refine ⟨x,y,hxy,?_⟩
      simp only [g,if_pos hx,if_pos hy]
      unfold Nat.dist at *
      omega
    by_cases same : d = c + f t
    · exact ⟨p,t,pt,by rw [gp]; simp [g,ht,Nat.dist,same]⟩
    by_cases fixed : D.card ∣ d ∧ d < c + f t
    · have step := Nat.le_of_dvd (show 0 < c + f t - d by omega)
        (Nat.dvd_sub eq fixed.1)
      obtain ⟨x,hx,y,hy,hxy,width,place⟩ := high d lo (by omega)
      have nc : ¬ (f x < c ∧ c ≤ f y) := fun h => place.mp h fixed
      refine ⟨x,y,hxy,?_⟩
      simp only [g,if_neg hx,if_neg hy]
      unfold Nat.dist
      split_ifs <;> omega
    · have dk : d ≠ D.card := by
        intro h
        exact fixed ⟨h ▸ dvd_refl _,by omega⟩
      obtain ⟨x,hx,y,hy,hxy,width,place⟩ := high (d-D.card) (by omega) (by omega)
      have yes : ¬ (D.card ∣ d - D.card ∧ d - D.card < c + f t) := by
        rintro ⟨dv,lt⟩
        have dd : D.card ∣ d := by
          have h := dvd_add dv (dvd_refl D.card)
          rwa [Nat.sub_add_cancel (by omega : D.card ≤ d)] at h
        have gt : c + f t < d := by
          by_contra h
          exact fixed ⟨dd,by omega⟩
        have gap := Nat.le_of_dvd (show 0 < d - (c + f t) by omega) (Nat.dvd_sub dd eq)
        omega
      obtain ⟨xc,cy⟩ := place.mpr yes
      refine ⟨x,y,hxy,?_⟩
      simp only [g,if_neg hx,if_neg hy,if_pos xc,if_neg (not_lt.mpr cy)]
      unfold Nat.dist
      omega

/-- After deleting every leaf at p, either p is a leaf or every edge
from p starts a path of length three. Otherwise a second bunch was present. -/
lemma deep_at {V : Type} [DecidableEq V] {T : SimpleGraph V} {r p : V}
    (rp : T.Adj r p) (leaf : ∀ y z, T.Adj r y → T.Adj r z → y = z)
    (none : ¬ (∃ z q a b w, T.Adj z q ∧ T.Adj z w ∧ w ≠ q ∧
        T.Adj q a ∧ T.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, T.Adj z y → y ≠ q → ∀ t, T.Adj y t → t = z) ∧
        z ≠ r ∧ ¬ T.Adj z r))
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ T.Adj x p ∧ ∀ y, T.Adj x y → y = p)
    (q : ((↑L : Set V)ᶜ : Set V)) (eq : q.val = p)
    (many : ∃ a b, (T.induce (↑L : Set V)ᶜ).Adj q a ∧ (T.induce (↑L : Set V)ᶜ).Adj q b ∧ a ≠ b) :
    ∀ a, (T.induce (↑L : Set V)ᶜ).Adj q a → ∃ b c, (T.induce (↑L : Set V)ᶜ).Adj a b ∧ b ≠ q ∧ (T.induce (↑L : Set V)ᶜ).Adj b c ∧ c ≠ a := by
  obtain ⟨a,b,ha,hb,ne⟩ := many
  have hr := (mem r).mpr ⟨rp,fun y h => leaf _ _ h rp⟩
  have extra (x : ((↑L : Set V)ᶜ : Set V)) (hx : T.Adj p x) :
      ∃ t, T.Adj x t ∧ t ≠ p := by
    by_contra! h
    exact x.property ((mem _).mpr ⟨hx.symm,h⟩)
  intro z hz
  have pz : T.Adj p z := eq ▸ (show T.Adj q z from hz)
  have zr : z.val ≠ r := fun e => z.property (show z.val ∈ L from e.symm ▸ hr)
  have far : ¬ T.Adj z r := fun h => pz.ne (leaf z p h.symm rp).symm
  obtain ⟨w,zw,wp⟩ := extra z pz
  have other : ∃ x : ((↑L : Set V)ᶜ : Set V), T.Adj p x ∧ x ≠ z := by
    by_cases e : a = z
    · exact ⟨b,eq ▸ (show T.Adj q b from hb),by rw [← e]; exact ne.symm⟩
    · exact ⟨a,eq ▸ (show T.Adj q a from ha),e⟩
  obtain ⟨x,hx,xz⟩ := other
  have xr : x.val ≠ r := fun e => x.property (show x.val ∈ L from e.symm ▸ hr)
  by_contra fail
  apply none
  refine ⟨z,p,r,x,w,pz.symm,zw,wp,rp.symm,hx,xr.symm,zr.symm,
    fun e => xz (Subtype.ext e),?_,zr,far⟩
  intro y zy yp t yt
  by_contra tz
  have my : y ∉ L := fun h => pz.ne (((mem y).mp h).2 z zy.symm).symm
  have mt : t ∉ L := fun h => yp (((mem t).mp h).2 y yt.symm)
  exact fail ⟨⟨y,my⟩,⟨t,mt⟩,zy,fun h => yp ((congrArg Subtype.val h).trans eq),yt,
    fun h => tz (congrArg Subtype.val h)⟩

/-- Deleting any collection of leaves leaves a tree if a vertex remains. -/
lemma prune_tree {V : Type} {T : SimpleGraph V} (tree : T.IsTree)
    (S : Set V) (hne : S.Nonempty)
    (leaf : ∀ x ∉ S, ∀ y z, T.Adj x y → T.Adj x z → y = z) :
    (T.induce S).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨?_, hne.to_subtype⟩, tree.isAcyclic.induce S⟩
  intro u v
  have aux : ∀ w, Relation.ReflTransGen T.Adj u.val w →
      (∃ hw : w ∈ S, (T.induce S).Reachable u ⟨w, hw⟩) ∨
      (w ∉ S ∧ ∃ x : S, (T.induce S).Reachable u x ∧ T.Adj w x) := by
    intro w h
    induction h with
    | refl => exact Or.inl ⟨u.property, Reachable.refl _⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨hy,reach⟩ | ⟨hy,x,reach,hyx⟩
      · by_cases hz : z ∈ S
        · have e : (T.induce S).Adj ⟨y,hy⟩ ⟨z,hz⟩ := hyz
          exact Or.inl ⟨hz,reach.trans e.reachable⟩
        · exact Or.inr ⟨hz,⟨y,hy⟩,reach,hyz.symm⟩
      · have eq := leaf y hy z x hyz hyx
        subst z
        exact Or.inl ⟨x.property,reach⟩
  have h := (reachable_iff_reflTransGen _ _).mp (tree.connected.preconnected u v)
  rcases aux v h with ⟨_,reach⟩ | ⟨hv,_⟩
  · exact reach
  · exact (hv v.property).elim

/-- A peripheral branch vertex is a leaf of the internal tree.
Deleting all its leaf neighbours makes it a leaf of the smaller tree. -/
lemma find_bundle {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree)
    (arms : ∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ (L : Finset V) (r : ((↑L : Set V)ᶜ : Set V)), L.Nonempty ∧
      (∀ x ∈ L, T.Adj x r) ∧ (∀ x ∈ L, ∀ y, T.Adj x y → y = r.val) ∧
      (T.induce (↑L : Set V)ᶜ).IsTree ∧
      ∃! y, (T.induce (↑L : Set V)ᶜ).Adj r y := by
  classical
  obtain ⟨v,a,b,_,a',_,_,hva,hvb,_,haa,_,_,ha,_,_,hab,_⟩ := arms
  let S : Set V := {x | ∃ y z, T.Adj x y ∧ T.Adj x z ∧ y ≠ z}
  have hv : v ∈ S := ⟨a,b,hva,hvb,hab⟩
  have ha' : a ∈ S := ⟨a',v,haa,hva.symm,ha⟩
  have leaf : ∀ x ∉ S, ∀ y z, T.Adj x y → T.Adj x z → y = z := by
    intro x hx y z hxy hxz
    exact of_not_not (fun ne => hx ⟨y,z,hxy,hxz,ne⟩)
  have core := prune_tree tree S ⟨v,hv⟩ leaf
  let _ : Nontrivial S := ⟨⟨⟨v,hv⟩,⟨a,ha'⟩,fun he => hva.ne (congrArg Subtype.val he)⟩⟩
  obtain ⟨r,hr⟩ := core.exists_vert_degree_one_of_nontrivial
  rw [← card_neighborFinset_eq_degree] at hr
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hr
  have one (x : S) : T.Adj r x ↔ x = p := by
    change (T.induce S).Adj r x ↔ _
    rw [← mem_neighborFinset, hp, Finset.mem_singleton]
  let L := Finset.univ.filter (fun x => T.Adj r x ∧ x ∉ S)
  have mem (x : V) : x ∈ L ↔ T.Adj r x ∧ x ∉ S := by simp [L]
  have keep (z : S) : z.val ∉ L := fun h => ((mem _).mp h).2 z.property
  have many : L.Nonempty := by
    by_contra hempty
    have forced (x : V) (h : T.Adj r x) : x = p.val := by
      by_cases hx : x ∈ S
      · exact congrArg Subtype.val ((one ⟨x,hx⟩).mp h)
      · exact (hempty ⟨x,(mem x).mpr ⟨h,hx⟩⟩).elim
    obtain ⟨y,z,hy,hz,ne⟩ := r.property
    exact ne ((forced y hy).trans (forced z hz).symm)
  refine ⟨L,⟨r,keep r⟩,many,fun x hx => ((mem x).mp hx).1.symm,?_,?_,?_⟩
  · intro x hx y hy
    exact leaf x ((mem x).mp hx).2 y r hy ((mem x).mp hx).1.symm
  · apply prune_tree tree _ ⟨r,keep r⟩
    intro x hx
    have h : x ∈ L := of_not_not hx
    exact leaf x ((mem x).mp h).2
  · refine ⟨⟨p,keep p⟩,(one p).mpr rfl,?_⟩
    intro y hy
    have h : T.Adj r y.val := hy
    have ys : y.val ∈ S := by
      by_contra he
      exact y.property ((mem _).mpr ⟨h,he⟩)
    have eq : y.val = p.val := congrArg (fun z : S => z.val) ((one ⟨y,ys⟩).mp h)
    exact Subtype.ext eq

/-- A pendant bunch away from the attachment vertex survives when we put
the deleted leaves back. It also avoids each of the restored leaves. -/
lemma lift_bunch {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (L : Finset V) (r : ((↑L : Set V)ᶜ : Set V))
    (leaf : ∀ x ∈ L, ∀ y, T.Adj x y → y = r.val) (s : V) (boundary : s = r.val ∨ s ∈ L)
    (alt : ∃ z q a b w, (T.induce (↑L : Set V)ᶜ).Adj z q ∧ (T.induce (↑L : Set V)ᶜ).Adj z w ∧ w ≠ q ∧
        (T.induce (↑L : Set V)ᶜ).Adj q a ∧ (T.induce (↑L : Set V)ᶜ).Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, (T.induce (↑L : Set V)ᶜ).Adj z y → y ≠ q → ∀ t, (T.induce (↑L : Set V)ᶜ).Adj y t → t = z) ∧
        z ≠ r ∧ ¬ (T.induce (↑L : Set V)ᶜ).Adj z r) :
    ∃ z q a b w, T.Adj z q ∧ T.Adj z w ∧ w ≠ q ∧
        T.Adj q a ∧ T.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, T.Adj z y → y ≠ q → ∀ t, T.Adj y t → t = z) ∧
        z ≠ s ∧ ¬ T.Adj z s := by
  obtain ⟨z,q,a,b,w,zq,zw,wq,qa,qb,ab,az,bz,only,zr,far⟩ := alt
  have ne : z.val ≠ r.val := fun h => zr (Subtype.ext h)
  have keep (y : V) (h : T.Adj z y) : y ∉ L := fun hy => ne (leaf y hy z h.symm)
  refine ⟨z,q,a,b,w,zq,zw,fun e => wq (Subtype.ext e),qa,qb,
    fun e => ab (Subtype.ext e),fun e => az (Subtype.ext e),fun e => bz (Subtype.ext e),?_,?_,?_⟩
  · intro y hzy hyq t hyt
    have ht : t ∉ L := by
      intro mem
      have e : y = r.val := leaf t mem y hyt.symm
      exact far (show T.Adj z r by rwa [← e])
    exact congrArg Subtype.val (only ⟨y,keep y hzy⟩ hzy
      (fun e => hyq (congrArg Subtype.val e)) ⟨t,ht⟩ hyt)
  · rcases boundary with h | h
    · exact h.symm ▸ ne
    · exact fun e => z.property (show z.val ∈ L from e.symm ▸ h)
  · intro h
    rcases boundary with hs | hs
    · exact far (show T.Adj z r by rwa [← hs])
    · exact keep s h hs

lemma prune_size {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (L : Finset V) (pos : L.Nonempty)
    (smaller : (T.induce (↑L : Set V)ᶜ).IsTree) :
    Fintype.card ((↑L : Set V)ᶜ : Set V) < Fintype.card V ∧
    T.edgeFinset.card = (T.induce (↑L : Set V)ᶜ).edgeFinset.card + L.card := by
  have h := Fintype.card_compl_set (↑L : Set V)
  have hc : Fintype.card (↑L : Set V) = L.card := Fintype.card_coe L
  rw [hc] at h
  have he := tree.card_edgeFinset
  have hf := smaller.card_edgeFinset
  have hp := Finset.card_pos.mpr pos
  constructor <;> omega

/-- If the attachment has label zero on the smaller tree, restore *all*
its leaf neighbours and put the new zero at any specified one of them. -/
lemma shift_bunch {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (x : V) (L : Finset V) (hx : x ∈ L)
    (p : ((↑L : Set V)ᶜ : Set V)) (adj : ∀ v ∈ L, T.Adj v p)
    (m : ℕ) (g : ((↑L : Set V)ᶜ : Set V) → ℕ) (atp : g p = 0)
    (gi : Function.Injective g) (gb : ∀ y, g y ≤ m)
    (gc : ∀ d ∈ Finset.Icc 1 m, ∃ y z, (T.induce (↑L : Set V)ᶜ).Adj y z ∧ Nat.dist (g y) (g z) = d) :
    ∃ f : V → ℕ, f x = 0 ∧ Function.Injective f ∧ (∀ v, f v ≤ m + L.card) ∧
      ∀ d ∈ Finset.Icc 1 (m + L.card), ∃ y z, T.Adj y z ∧ Nat.dist (f y) (f z) = d := by
  let i : Fin L.card := ⟨0,Finset.card_pos.mpr ⟨x,hx⟩⟩
  let e := L.equivFin.trans (Equiv.swap (L.equivFin ⟨x,hx⟩) i)
  have ex : e ⟨x,hx⟩ = i := Equiv.swap_apply_left _ _
  let f (y : V) := if h : y ∈ L then (e ⟨y,h⟩).val else m + L.card - g ⟨y,h⟩
  have old (y : ((↑L : Set V)ᶜ : Set V)) : f y = m + L.card - g y :=
    dif_neg (show y.val ∉ L from y.property)
  have new (y : L) : f y = (e y).val := dif_pos y.property
  have sep (y : L) (z : ((↑L : Set V)ᶜ : Set V)) : f y ≠ f z := by
    rw [new,old]
    have h := (e y).isLt
    have h' := gb z
    omega
  refine ⟨f,?_,?_,?_,?_⟩
  · rw [new ⟨x,hx⟩,ex]
  · intro y z eq
    by_cases hy : y ∈ L
    · by_cases hz : z ∈ L
      · rw [new ⟨y,hy⟩, new ⟨z,hz⟩] at eq
        exact congrArg Subtype.val (e.injective (Fin.ext eq))
      · exact (sep ⟨y,hy⟩ ⟨z,hz⟩ eq).elim
    · by_cases hz : z ∈ L
      · exact (sep ⟨z,hz⟩ ⟨y,hy⟩ eq.symm).elim
      · rw [old ⟨y,hy⟩,old ⟨z,hz⟩] at eq
        have h := gb ⟨y,hy⟩
        have h' := gb ⟨z,hz⟩
        have he : g ⟨y,hy⟩ = g ⟨z,hz⟩ := by omega
        exact congrArg Subtype.val (gi he)
  · intro v
    by_cases hv : v ∈ L
    · rw [new ⟨v,hv⟩]
      have h := (e ⟨v,hv⟩).isLt
      omega
    · rw [old ⟨v,hv⟩]
      omega
  · intro d hd
    obtain ⟨dl,du⟩ := Finset.mem_Icc.mp hd
    by_cases h : d ≤ m
    · obtain ⟨y,z,hyz,he⟩ := gc d (Finset.mem_Icc.mpr ⟨dl,h⟩)
      refine ⟨y,z,hyz,?_⟩
      rw [old y,old z]
      have h₁ := gb y
      have h₂ := gb z
      unfold Nat.dist at *
      omega
    · let j : Fin L.card := ⟨m + L.card - d,by omega⟩
      obtain ⟨y,hy⟩ := e.surjective j
      refine ⟨y,p,adj y y.property,?_⟩
      rw [new y,old p,atp,hy]
      change Nat.dist (m + L.card - d) (m + L.card - 0) = d
      unfold Nat.dist
      omega

/-- A table with one row per vertex and both columns covered is the graph
of a bijection. This lets us specify labels by sets of rows. -/
lemma by_rows_with {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (tree : T.IsTree) (m : ℕ) (count : Fintype.card V = m + 1)
    (s : Finset (V × ℕ)) (size : s.card ≤ m + 1)
    (vertices : ∀ x, ∃ i, (x,i) ∈ s) (labels : ∀ i ≤ m, ∃ x, (x,i) ∈ s)
    (widths : ∀ d, 1 ≤ d → d ≤ m →
      ∃ x y i j, T.Adj x y ∧ (x,i) ∈ s ∧ (y,j) ∈ s ∧ Nat.dist i j = d) :
    ∃ f : V → ℕ, (∀ x i, (x,i) ∈ s → f x = i) ∧ Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  have fst : s.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := vertices x
    exact Finset.mem_image.mpr ⟨(x,i),hi,rfl⟩
  have snd : s.image Prod.snd = Finset.Icc 0 m := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,hx⟩ := labels i (Finset.mem_Icc.mp hi).2
      exact Finset.mem_image.mpr ⟨(x,i),hx,rfl⟩
    · rw [Nat.card_Icc, Nat.sub_zero]
      exact Finset.card_image_le.trans size
  have h₁ : Set.InjOn Prod.fst (↑s : Set (V × ℕ)) := by
    apply Finset.card_image_iff.mp
    exact le_antisymm Finset.card_image_le (by rw [fst, Finset.card_univ, count]; exact size)
  have h₂ : Set.InjOn Prod.snd (↑s : Set (V × ℕ)) := by
    apply Finset.card_image_iff.mp
    exact le_antisymm Finset.card_image_le (by rw [snd, Nat.card_Icc, Nat.sub_zero]; exact size)
  choose f hf using vertices
  have realize (x i) (h : (x,i) ∈ s) : f x = i :=
    congrArg Prod.snd (h₁ (hf x) h rfl)
  have eq : T.edgeFinset.card = m := by
    have hc := tree.card_edgeFinset
    omega
  rw [eq]
  refine ⟨f,realize,fun x y h => congrArg Prod.fst (h₂ (hf x) (hf y) h),?_,?_⟩
  · intro x
    have h : f x ∈ s.image Prod.snd := Finset.mem_image.mpr ⟨(x,f x),hf x,rfl⟩
    rw [snd] at h
    exact (Finset.mem_Icc.mp h).2
  · intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    obtain ⟨x,y,i,j,hxy,hx,hy,he⟩ := widths d lo hi
    exact ⟨x,y,hxy,by rwa [realize x i hx, realize y j hy]⟩

/-- Between consecutive multiples of n, take the offset from the one
whose index has the same parity as k-1. -/
lemma block_center (n k w : ℕ) (hn : 0 < n) (hk : 0 < k) (lo : 1 ≤ w) (hi : w ≤ k*n) :
    (∃ j, j < k ∧ w = (j+1)*n) ∨
    ∃ t d, t < k ∧ (t+1)%2 = k%2 ∧ 1 ≤ d ∧ d < n ∧
      (w = t*n+d ∨ w+d = t*n) := by
  let a := w / n
  let b := w % n
  have hb : b < n := Nat.mod_lt _ hn
  have hw : a*n+b = w := by
    unfold a b
    rw [Nat.mul_comm,Nat.div_add_mod]
  have ha : a ≤ k := Nat.le_of_mul_le_mul_right (by omega : a*n ≤ k*n) hn
  by_cases zero : b = 0
  · have ap : a ≠ 0 := by
      intro h
      rw [h,zero,Nat.zero_mul] at hw
      omega
    left
    exact ⟨a-1,by omega,by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ap)]; omega⟩
  have alt : a < k := Nat.lt_of_mul_lt_mul_right (by omega : a*n < k*n)
  right
  by_cases he : (a+1)%2 = k%2
  · exact ⟨a,b,alt,he,by omega,hb,Or.inl hw.symm⟩
  · refine ⟨a+1,n-b,by omega,by omega,by omega,by omega,Or.inr ?_⟩
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Matching copies on either side reverse the signed difference.
Their two widths hit both offsets at the required multiple of n. -/
lemma mirror_width (n k w t d x y : ℕ) (ht : t < k)
    (par : (t+1)%2 = k%2) (hx : x < n) (hy : y < n)
    (hd : Nat.dist x y = d) (hw : w = t*n+d ∨ w+d = t*n) :
    ∃ i, i < k ∧ Nat.dist ((i+1)*n-x) ((k-i)*n-y) = w := by
  let i := (k+t-1)/2
  let j := k-i-1
  have hi : i < k := by unfold i; omega
  have hj : j < k := by unfold j; omega
  have hij : i+1 = j+1+t := by unfold j i; omega
  have e : (i+1)*n = (j+1)*n+t*n := by rw [hij,Nat.add_mul]
  have ei : k-i = j+1 := by unfold j; omega
  have ej : k-j = i+1 := by unfold j; omega
  have mn : n ≤ (j+1)*n := by rw [Nat.add_mul,Nat.one_mul]; omega
  unfold Nat.dist at hd
  by_cases h : w+x = t*n+y
  · refine ⟨i,hi,?_⟩
    rw [ei]
    unfold Nat.dist
    omega
  · refine ⟨j,hj,?_⟩
    rw [ej]
    unfold Nat.dist
    omega

lemma one_slot (n k d : ℕ) (hn : 0 < n) (hd : 1 ≤ d) (hi : d ≤ k*n) :
    ∃ i x, i < k ∧ x < n ∧ d = (i+1)*n-x := by
  let i := (d-1)/n
  have lt : i < k := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  have h : i*n+(d-1)%n = d-1 := by unfold i; rw [Nat.mul_comm,Nat.div_add_mod]
  have m := Nat.mod_lt (d-1) hn
  refine ⟨i,(i+1)*n-d,lt,?_,?_⟩ <;> rw [Nat.add_mul,Nat.one_mul] <;> omega

/-- For k copies of a rooted, zero-labelled branch, use opposite block
orders on its two colors. Connector widths are the multiples of n. -/
lemma repeated_at {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (p : V)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (count : Fintype.card V = k*n + 1)
    (arm : ℕ → ℕ → V) (color : ℕ → Bool) (root : color 0 = true)
    (cover : ∀ v, v = p ∨ ∃ i x, i < k ∧ x < n ∧ arm i x = v)
    (attach : ∀ i < k, T.Adj p (arm i 0))
    (inside : ∀ d, 1 ≤ d → d < n → ∃ x y, x < n ∧ y < n ∧ color x = true ∧
      color y = false ∧ Nat.dist x y = d ∧ ∀ i < k, T.Adj (arm i x) (arm i y)) :
    ∃ f : V → ℕ, f p = 0 ∧ Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  let rank (i x : ℕ) := (if color x then i+1 else k-i)*n-x
  let tab := (Finset.range k ×ˢ Finset.range n).image
    (fun a => (arm a.1 a.2, rank a.1 a.2))
  let s := insert (p,0) tab
  have first : (p,0) ∈ s := Finset.mem_insert_self _ _
  have row (i x : ℕ) (hi : i < k) (hx : x < n) : (arm i x,rank i x) ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,x),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hx⟩,rfl⟩)
  have size : s.card ≤ k*n + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_range,Finset.card_range])
  have vertices (v : V) : ∃ d, (v,d) ∈ s := by
    rcases cover v with rfl | ⟨i,x,hi,hx,rfl⟩
    · exact ⟨0,first⟩
    · exact ⟨_,row i x hi hx⟩
  have labels (d : ℕ) (hd : d ≤ k*n) : ∃ v, (v,d) ∈ s := by
    by_cases e : d = 0
    · exact ⟨p,by rwa [e]⟩
    obtain ⟨i,x,hi,hx,eq⟩ := one_slot n k d hn (by omega) hd
    cases h : color x with
    | true =>
      refine ⟨arm i x,?_⟩
      simpa only [eq,rank,h,if_true] using row i x hi hx
    | false =>
      refine ⟨arm (k-1-i) x,?_⟩
      have a : k-(k-1-i) = i+1 := by omega
      simpa only [eq,rank,h,Bool.false_eq_true,if_false,a] using row (k-1-i) x (by omega) hx
  have widths (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ k*n) :
      ∃ x y i j, T.Adj x y ∧ (x,i) ∈ s ∧ (y,j) ∈ s ∧ Nat.dist i j = d := by
    rcases block_center n k d hn hk lo hi with ⟨j,hj,he⟩ | ⟨t,w,ht,par,wl,wu,he⟩
    · exact ⟨p,arm j 0,0,rank j 0,attach j hj,first,row j 0 hj hn,by simp [rank,root,he,Nat.dist]⟩
    · obtain ⟨x,y,hx,hy,cx,cy,dist,adj⟩ := inside w wl wu
      obtain ⟨j,hj,ok⟩ := mirror_width n k d t w x y ht par hx hy dist he
      exact ⟨arm j x,arm j y,_,_,adj j hj,row j x hj hx,row j y hj hy,by simpa [rank,cx,cy] using ok⟩
  obtain ⟨f,rows,fi,fb,fc⟩ := by_rows_with T tree _ count s size vertices labels widths
  exact ⟨f,rows p 0 first,fi,fb,fc⟩

/- Transport a zero at the temporary leaf of a single branch to the
center of a tree of equal copies. The temporary leaf itself is not copied. -/
set_option maxHeartbeats 650000 in
lemma expand_copies {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {T : SimpleGraph V} [DecidableRel T.Adj] (tree : T.IsTree) (p : V)
    {S : SimpleGraph U} [DecidableRel S.Adj] (st : S.IsTree) (r : U)
    (leaf : ∀ a b, S.Adj r a → S.Adj r b → a = b)
    (k : ℕ) (hk : 2 ≤ k) (lt : Fintype.card U < Fintype.card V)
    (count : Fintype.card V = k * (Fintype.card U - 1) + 1)
    (φ : ℕ → U → V) (atp : ∀ i < k, φ i r = p)
    (edges : ∀ i < k, ∀ a b, S.Adj a b → T.Adj (φ i a) (φ i b))
    (all : ∀ v, ∃ i < k, ∃ x, φ i x = v)
    (zero : ∃ g : U → ℕ, g r = 0 ∧ Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) :
    ∃ f : V → ℕ, f p = 0 ∧ Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  obtain ⟨g,gr,gi,gb,gc⟩ := zero
  let n := S.edgeFinset.card
  have size : Fintype.card U = n+1 := st.card_edgeFinset.symm
  rw [size,Nat.add_sub_cancel] at count
  have pos : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,Nat.mul_zero] at count
    omega
  let G : U → Fin (n+1) := fun x => ⟨g x,Nat.lt_succ_of_le (gb x)⟩
  have bij : Function.Bijective G := (Fintype.bijective_iff_injective_and_card G).mpr
    ⟨fun x y h => gi (congrArg Fin.val h),by rwa [Fintype.card_fin]⟩
  let e := Equiv.ofBijective G bij
  let b (x : ℕ) := e.symm ⟨n-x,by omega⟩
  have val (x : ℕ) : g (b x) = n-x :=
    congrArg Fin.val (e.apply_symm_apply ⟨n-x,by omega⟩)
  have inv (v : U) : b (n-g v) = v := by
    apply gi
    rw [val,Nat.sub_sub_self (gb v)]
  have high : S.Adj r (b 0) := by
    obtain ⟨x,y,hxy,h⟩ := gc n (Finset.mem_Icc.mpr ⟨pos,le_rfl⟩)
    have hx : g x ≤ n := gb x
    have hy : g y ≤ n := gb y
    have hb := val 0
    unfold Nat.dist at h
    have cases : (x = r ∧ y = b 0) ∨ (y = r ∧ x = b 0) := by
      by_cases h0 : g x = 0
      · exact Or.inl ⟨gi (by omega),gi (by omega)⟩
      · exact Or.inr ⟨gi (by omega),gi (by omega)⟩
    rcases cases with ⟨rfl,ey⟩ | ⟨rfl,ex⟩
    · exact ey ▸ hxy
    · exact ex ▸ hxy.symm
  obtain ⟨color⟩ := st.isAcyclic.colorable_two
  let side (x : ℕ) := decide (color (b x) = color (b 0))
  let arm (i x : ℕ) := φ i (b x)
  refine repeated_at tree p n k pos (by omega) count arm side (by simp [side]) ?_ ?_ ?_
  · intro v
    obtain ⟨i,hi,x,rfl⟩ := all v
    by_cases h : x = r
    · exact Or.inl (by rw [h,atp i hi])
    · have ne : g x ≠ g r := gi.ne h
      exact Or.inr ⟨i,n-g x,hi,by omega,by unfold arm; rw [inv]⟩
  · intro i hi
    have h := edges i hi _ _ high
    rwa [atp i hi] at h
  · intro d lo hi
    obtain ⟨x,y,hxy,h⟩ := gc d (Finset.mem_Icc.mpr ⟨lo,le_of_lt hi⟩)
    have neq : ∀ u v, S.Adj u v → Nat.dist (g u) (g v) = d → u ≠ r := by
      rintro u v huv hd rfl
      have ev := leaf v _ huv high
      rw [ev,val,gr] at hd
      unfold Nat.dist at hd
      omega
    have make (u v : U) (uv : S.Adj u v) (hd : Nat.dist (g u) (g v) = d)
        (cu : color u = color (b 0)) : ∃ i j, i < n ∧ j < n ∧ side i = true ∧
        side j = false ∧ Nat.dist i j = d ∧ ∀ a < k, T.Adj (arm a i) (arm a j) := by
      have hu := gi.ne (neq u v uv hd)
      have hv := gi.ne (neq v u uv.symm ((Nat.dist_comm _ _).trans hd))
      have cv : color v ≠ color (b 0) := fun e => color.valid uv (cu.trans e.symm)
      refine ⟨n-g u,n-g v,by omega,by omega,by simp [side,inv,cu],
        by simp [side,inv,cv],?_,?_⟩
      · have ub : g u ≤ n := gb u
        have vb : g v ≤ n := gb v
        unfold Nat.dist at *
        omega
      · intro a ha
        simp only [arm,inv]
        exact edges a ha _ _ uv
    by_cases h0 : color x = color (b 0)
    · exact make x y hxy h h0
    · apply make y x hxy.symm ((Nat.dist_comm _ _).trans h)
      have := color.valid hxy
      omega

lemma branch_bunch {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (B : Finset V) (p : ↥B)
    (closed : ∀ a ∈ B, a ≠ p.val → ∀ b, T.Adj a b → b ∈ B)
    (alt : ∃ z q a b w, (T.induce (↑B : Set V)).Adj z q ∧ (T.induce (↑B : Set V)).Adj z w ∧ w ≠ q ∧
        (T.induce (↑B : Set V)).Adj q a ∧ (T.induce (↑B : Set V)).Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, (T.induce (↑B : Set V)).Adj z y → y ≠ q → ∀ t, (T.induce (↑B : Set V)).Adj y t → t = z) ∧
        z ≠ p ∧ ¬ (T.induce (↑B : Set V)).Adj z p) :
    ∃ z q a b w, T.Adj z q ∧ T.Adj z w ∧ w ≠ q ∧
        T.Adj q a ∧ T.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, T.Adj z y → y ≠ q → ∀ t, T.Adj y t → t = z) ∧
        z ≠ p.val ∧ ¬ T.Adj z p.val := by
  obtain ⟨z,q,a,b,w,zq,zw,wq,qa,qb,ab,az,bz,one,zp,far⟩ := alt
  have ne : z.val ≠ p.val := fun h => zp (Subtype.ext h)
  have hfar : ¬ T.Adj z p := far
  refine ⟨z,q,a,b,w,zq,zw,fun e => wq (Subtype.ext e),qa,qb,fun e => ab (Subtype.ext e),
    fun e => az (Subtype.ext e),fun e => bz (Subtype.ext e),?_,ne,hfar⟩
  intro y zy yq t yt
  have hy := closed z z.property ne y zy
  have yp : y ≠ p.val := fun e => hfar (by rwa [← e])
  have ht := closed y hy yp t yt
  exact congrArg Subtype.val (one ⟨y,hy⟩ zy
    (fun e => yq (congrArg Subtype.val e)) ⟨t,ht⟩ yt)

/-- H1 propagates across arbitrary chains with side leaves, using the
smaller-tree assumption for the successively pruned trees. -/
lemma end_of_chain (bare : H1) (n : ℕ) (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < n →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d)
    {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (tree : T.IsTree) (small : Fintype.card V < n) (r : V)
    (leaf : ∀ y z, T.Adj r y → T.Adj r z → y = z)
    (none : ¬ (∃ z q a b w, T.Adj z q ∧ T.Adj z w ∧ w ≠ q ∧
        T.Adj q a ∧ T.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, T.Adj z y → y ≠ q → ∀ t, T.Adj y t → t = z) ∧
        z ≠ r ∧ ¬ T.Adj z r)) :
    ∃ g : V → ℕ, g r = 0 ∧ Function.Injective g ∧ (∀ x, g x ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d := by
  induction n generalizing V with
  | zero => omega
  | succ n rec =>
    have known := ih T tree small
    by_cases has : ∃ p, T.Adj r p
    · obtain ⟨p,rp⟩ := has
      classical
      let L := Finset.univ.filter (fun x => T.Adj x p ∧ ∀ y, T.Adj x y → y = p)
      have mem (x : V) : x ∈ L ↔ T.Adj x p ∧ ∀ y, T.Adj x y → y = p := by
        simp [L]
      have hr : r ∈ L := (mem r).mpr ⟨rp,fun y h => leaf _ _ h rp⟩
      have hp : p ∉ L := fun h => ((mem _).mp h).1.ne rfl
      let q : ((↑L : Set V)ᶜ : Set V) := ⟨p,hp⟩
      let S := (T.induce (↑L : Set V)ᶜ)
      have cut : S.IsTree := by
        apply prune_tree tree _ ⟨p,hp⟩
        intro x hx y z hy hz
        have one := ((mem x).mp (of_not_not hx)).2
        exact (one y hy).trans (one z hz).symm
      obtain ⟨lt,eq⟩ := prune_size tree L ⟨r,hr⟩ cut
      have pendant : ∀ x ∈ L, ∀ y, T.Adj x y → y = q.val := fun x h => ((mem x).mp h).2
      have absent : ¬ (∃ z u a b w, S.Adj z u ∧ S.Adj z w ∧ w ≠ u ∧
        S.Adj u a ∧ S.Adj u b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, S.Adj z y → y ≠ u → ∀ t, S.Adj y t → t = z) ∧
        z ≠ q ∧ ¬ S.Adj z q) :=
        fun h => none (lift_bunch L q pendant r (Or.inr hr) h)
      have ih' : ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < n →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d := by
        intro W _ _ G _ t h
        exact ih G t (by omega)
      have zero : ∃ g : ((↑L : Set V)ᶜ : Set V) → ℕ, g q = 0 ∧ Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d := by
        by_cases many : ∃ a b, S.Adj q a ∧ S.Adj q b ∧ a ≠ b
        · have each : ∀ (B : Finset ((↑L : Set V)ᶜ : Set V)) (h : q ∈ B), B.card < Fintype.card ((↑L : Set V)ᶜ : Set V) →
        (S.induce (↑B : Set ((↑L : Set V)ᶜ : Set V))).IsTree →
        (∀ a b, a ∈ B → b ∈ B → S.Adj q a → S.Adj q b → a = b) →
        (∀ a ∈ B, a ≠ q → ∀ b, S.Adj a b → b ∈ B) →
        ∃ f : ↥B → ℕ, f ⟨q,h⟩ = 0 ∧ Function.Injective f ∧
          (∀ x, f x ≤ (S.induce (↑B : Set ((↑L : Set V)ᶜ : Set V))).edgeFinset.card) ∧
          ∀ d ∈ Finset.Icc 1 (S.induce (↑B : Set ((↑L : Set V)ᶜ : Set V))).edgeFinset.card,
            ∃ x y : ↥B, S.Adj x y ∧ Nat.dist (f x) (f y) = d := by
            intro B hq ltB st tip closed
            let v : ↥B := ⟨q,hq⟩
            let R := S.induce (↑B : Set ((↑L : Set V)ᶜ : Set V))
            have lt' : Fintype.card ↥B < Fintype.card ((↑L : Set V)ᶜ : Set V) := by
              rwa [Fintype.card_coe]
            have one : ∀ a b, R.Adj v a → R.Adj v b → a = b :=
              fun a b x y => Subtype.ext (tip a b a.property b.property x y)
            exact rec ih' R st (by change Fintype.card ↥B < n; omega) v one
              (fun h => absent (branch_bunch (T := S) B v closed h))
          by_cases rep : ∃ (B : Finset ((↑L : Set V)ᶜ : Set V)) (h : q ∈ B) (k : ℕ) (φ : ℕ → ↥B → ((↑L : Set V)ᶜ : Set V)),
        2 ≤ k ∧ B.card < Fintype.card ((↑L : Set V)ᶜ : Set V) ∧ Fintype.card ((↑L : Set V)ᶜ : Set V) = k * (B.card - 1) + 1 ∧
        (S.induce (↑B : Set ((↑L : Set V)ᶜ : Set V))).IsTree ∧
        (∀ a b, a ∈ B → b ∈ B → S.Adj q a → S.Adj q b → a = b) ∧
        (∀ a ∈ B, a ≠ q → ∀ b, S.Adj a b → b ∈ B) ∧
        (∀ i < k, φ i ⟨q,h⟩ = q) ∧
        (∀ i < k, ∀ a b : ↥B, S.Adj a b → S.Adj (φ i a) (φ i b)) ∧
        ∀ v, ∃ i < k, ∃ x, φ i x = v
          · obtain ⟨B,hq,k,φ,hk,ltB,count,st,tip,closed,atp,edges,all⟩ := rep
            let v : ↥B := ⟨q,hq⟩
            let R := S.induce (↑B : Set ((↑L : Set V)ᶜ : Set V))
            have lt' : Fintype.card ↥B < Fintype.card ((↑L : Set V)ᶜ : Set V) := by
              rwa [Fintype.card_coe]
            have one : ∀ a b, R.Adj v a → R.Adj v b → a = b :=
              fun a b x y => Subtype.ext (tip a b a.property b.property x y)
            have z := each B hq ltB st tip closed
            have hc : Fintype.card ((↑L : Set V)ᶜ : Set V) = k * (Fintype.card ↥B - 1) + 1 :=
              by rwa [Fintype.card_coe]
            exact expand_copies (S := R) cut q st v one k hk lt' hc φ atp edges all z
          · by_cases parts : ∃ (D : Finset ((↑L : Set V)ᶜ : Set V)) (t : ((↑L : Set V)ᶜ : Set V)) (c : ℕ) (f : ((↑L : Set V)ᶜ : Set V) → ℕ),
        q ∉ D ∧ t ∈ D ∧ S.Adj q t ∧ 0 < c ∧ D.card ∣ c + f t ∧ f q = 0 ∧
        c + D.card ≤ S.edgeFinset.card + 1 ∧
        (∀ x ∈ D, f x < D.card) ∧ (∀ x ∉ D, f x + D.card ≤ S.edgeFinset.card) ∧
        (∀ x y, (x ∈ D ↔ y ∈ D) → f x = f y → x = y) ∧
        (∀ d, 1 ≤ d → d < D.card → ∃ x ∈ D, ∃ y ∈ D,
          S.Adj x y ∧ Nat.dist (f x) (f y) = d) ∧
        (∀ d, 1 ≤ d → d + D.card ≤ S.edgeFinset.card → ∃ x ∉ D, ∃ y ∉ D,
          S.Adj x y ∧ f x + d = f y ∧
          ((f x < c ∧ c ≤ f y) ↔ ¬ (D.card ∣ d ∧ d < c + f t)))
            · exact join_at (S := S) q parts
            · exact bare S cut (ih' S cut (by omega)) q many
                (deep_at rp leaf none L mem q rfl many) absent
                (by
                  rintro ⟨B,hq,k,φ,hk,⟨ltB,st,tip,closed⟩,count,atp,edges,all⟩
                  exact rep ⟨B,hq,k,φ,hk,ltB,count,st,tip,closed,atp,edges,all⟩)
                (fun B hq h => each B hq h.1 h.2.1 h.2.2.1 h.2.2.2) parts
        · exact rec ih' S cut (by omega) q
            (fun y z hy hz => of_not_not (fun h => many ⟨y,z,hy,hz,h⟩)) absent
      obtain ⟨g,gp,gi,gb,gc⟩ := zero
      rw [eq]
      exact shift_bunch r L hr q (fun x h => ((mem x).mp h).1) _ g gp gi gb gc
    · have only : ∀ x, Relation.ReflTransGen T.Adj r x → x = r := by
        intro x h
        induction h with
        | refl => rfl
        | tail _ hxy e => exact (has ⟨_,e ▸ hxy⟩).elim
      have one : Fintype.card V = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨r,fun x => only _ ((reachable_iff_reflTransGen _ _).mp
          (tree.connected.preconnected r x))⟩
      obtain ⟨g,gi,gb,gc⟩ := known
      have h := gb r
      have eq := tree.card_edgeFinset
      exact ⟨g,by omega,gi,gb,gc⟩
/-- Increasing all labels from c onwards by k stretches precisely the crossing edges. -/
lemma gap_width (x y c k D : ℕ)
    (cross : (x < c ∧ c ≤ y ∨ y < c ∧ c ≤ x) ↔ D ≤ Nat.dist x y) :
    Nat.dist (if x < c then x else x + k) (if y < c then y else y + k) =
      if Nat.dist x y < D then Nat.dist x y else Nat.dist x y + k := by
  unfold Nat.dist at *
  split_ifs <;> omega

/-- A threshold cut with an appropriate parent supports *any* number of
new leaves. The labels they occupy are consecutive, and so are the new widths. -/
lemma insert_block {V : Type} [DecidableEq V] (T : SimpleGraph V)
    (L : Finset V) (r : ((↑L : Set V)ᶜ : Set V)) (attach : ∀ x ∈ L, T.Adj x r)
    (m c D : ℕ) (hc : c ≤ m + 1) (hd : 1 ≤ D) (ht : D ≤ m + 1)
    (g : ((↑L : Set V)ᶜ : Set V) → ℕ) (hi : Function.Injective g) (hb : ∀ x, g x ≤ m)
    (cover : ∀ d ∈ Finset.Icc 1 m, ∃ x y, (T.induce ((↑L : Set V)ᶜ : Set V)).Adj x y ∧
      Nat.dist (g x) (g y) = d)
    (side : g r + D = c ∨ g r + 1 = c + D)
    (threshold : ∀ x y, (T.induce ((↑L : Set V)ᶜ : Set V)).Adj x y →
      ((g x < c ∧ c ≤ g y ∨ g y < c ∧ c ≤ g x) ↔ D ≤ Nat.dist (g x) (g y))) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m + L.card) ∧
      ∀ d ∈ Finset.Icc 1 (m + L.card), ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  let e := L.equivFin
  let shift (i : ℕ) := if i < c then i else i + L.card
  let f (v : V) := if h : v ∈ L then c + (e ⟨v, h⟩).val else shift (g ⟨v, h⟩)
  have old (v : ((↑L : Set V)ᶜ : Set V)) : f v = shift (g v) := by
    exact dif_neg (show v.val ∉ L from v.property)
  have fresh (v : L) : f v = c + (e v).val := by
    exact dif_pos v.property
  have separate (x : L) (y : ((↑L : Set V)ᶜ : Set V)) : f x ≠ f y := by
    rw [fresh, old]
    have h := (e x).isLt
    unfold shift
    split <;> omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · rw [fresh ⟨x,hx⟩, fresh ⟨y,hy⟩] at h
        exact congrArg Subtype.val (e.injective (Fin.ext (Nat.add_left_cancel h)))
      · exact (separate ⟨x,hx⟩ ⟨y,hy⟩ h).elim
    · by_cases hy : y ∈ L
      · exact (separate ⟨y,hy⟩ ⟨x,hx⟩ h.symm).elim
      · rw [old ⟨x,hx⟩, old ⟨y,hy⟩] at h
        have hs : Function.Injective shift := by
          intro a b hab
          unfold shift at hab
          split_ifs at hab <;> omega
        exact congrArg Subtype.val (hi (hs h))
  · intro x
    by_cases hx : x ∈ L
    · rw [fresh ⟨x,hx⟩]
      have h := (e ⟨x,hx⟩).isLt
      omega
    · rw [old ⟨x,hx⟩]
      have h := hb ⟨x,hx⟩
      unfold shift
      split <;> omega
  · intro d h
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp h
    by_cases small : d < D
    · obtain ⟨x,y,hxy,eq⟩ := cover d (Finset.mem_Icc.mpr ⟨hlo,by omega⟩)
      refine ⟨x,y,hxy,?_⟩
      rw [old x, old y]
      unfold shift
      rw [gap_width _ _ _ _ D (threshold x y hxy), eq, if_pos small]
    by_cases large : D + L.card ≤ d
    · obtain ⟨x,y,hxy,eq⟩ := cover (d - L.card) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      refine ⟨x,y,hxy,?_⟩
      rw [old x, old y]
      unfold shift
      rw [gap_width _ _ _ _ D (threshold x y hxy), eq, if_neg (by omega)]
      omega
    let i : Fin L.card := ⟨if g r < c then d - D else D + L.card - 1 - d, by
      split <;> omega⟩
    let x := e.symm i
    have ex : e x = i := e.apply_symm_apply i
    refine ⟨x, r, attach x x.property, ?_⟩
    rw [fresh x, old r, ex]
    unfold shift i Nat.dist
    simp only
    split_ifs <;> omega

lemma pair_slots {V : Type} [DecidableEq V] (A : Finset V) (P : Finset ℕ)
    (size : P.card = A.card) :
    ∃ s : Finset (V × ℕ), s.card ≤ A.card ∧
      (∀ x ∈ A, ∃ i, (x,i) ∈ s) ∧ ∀ i ∈ P, ∃ x ∈ A, (x,i) ∈ s := by
  let e := Finset.equivOfCardEq size
  refine ⟨P.attach.image (fun i => ((e i).val,i.val)),?_,?_,?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_attach,size])
  · intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i, Finset.mem_image.mpr ⟨i, P.mem_attach i, by simp [hi]⟩⟩
  · intro i hi
    exact ⟨e ⟨i,hi⟩,(e ⟨i,hi⟩).property,
      Finset.mem_image.mpr ⟨⟨i,hi⟩,P.mem_attach _,rfl⟩⟩

/-- A numerical certificate for a center with three bunches of pendant edges. -/
lemma fan_slots {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (o u v r : V) (A B C : Finset V)
    (ou : T.Adj o u) (ov : T.Adj o v) (orr : T.Adj o r)
    (ha : ∀ x ∈ A, T.Adj u x) (hb : ∀ x ∈ B, T.Adj v x) (hk : ∀ x ∈ C, T.Adj r x)
    (all : ∀ x, x = o ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (count : Fintype.card V = A.card + B.card + C.card + 4)
    (m O U W R : ℕ) (P Q Z : Finset ℕ) (total : m = A.card + B.card + C.card + 3)
    (pa : P.card = A.card) (qb : Q.card = B.card) (zk : Z.card = C.card)
    (labels : ∀ i ≤ m, i = O ∨ i = U ∨ i = W ∨ i = R ∨ i ∈ P ∨ i ∈ Q ∨ i ∈ Z)
    (widths : ∀ d, 1 ≤ d → d ≤ m →
      Nat.dist O U = d ∨ Nat.dist O W = d ∨ Nat.dist O R = d ∨
      (∃ i ∈ P, Nat.dist U i = d) ∨ (∃ i ∈ Q, Nat.dist W i = d) ∨
      (∃ i ∈ Z, Nat.dist R i = d)) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  obtain ⟨a,sa,va,la⟩ := pair_slots A P pa
  obtain ⟨b,sb,vb,lb⟩ := pair_slots B Q qb
  obtain ⟨k,sk,vk,lk⟩ := pair_slots C Z zk
  let s := insert (o,O) (insert (u,U) (insert (v,W) (insert (r,R) (a ∪ b ∪ k))))
  have belongs (x : V) (i : ℕ) (h : (x,i) ∈ a ∨ (x,i) ∈ b ∨ (x,i) ∈ k) :
      (x,i) ∈ s := by
    simp only [s,Finset.mem_insert,Finset.mem_union]
    tauto
  have ho : (o,O) ∈ s := by simp [s]
  have hu : (u,U) ∈ s := by simp [s]
  have hv : (v,W) ∈ s := by simp [s]
  have hr : (r,R) ∈ s := by simp [s]
  suffices outcome : ∃ f : V → ℕ, (∀ x i, (x,i) ∈ s → f x = i) ∧
      Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d by
    obtain ⟨f,_,ok⟩ := outcome
    exact ⟨f,ok⟩
  refine by_rows_with T tree m (by omega) s ?_ ?_ ?_ ?_
  · have hab := Finset.card_union_le a b
    have habk := Finset.card_union_le (a ∪ b) k
    have h₁ := Finset.card_insert_le (r,R) (a ∪ b ∪ k)
    have h₂ := Finset.card_insert_le (v,W) (insert (r,R) (a ∪ b ∪ k))
    have h₃ := Finset.card_insert_le (u,U) (insert (v,W) (insert (r,R) (a ∪ b ∪ k)))
    have h₄ := Finset.card_insert_le (o,O) (insert (u,U) (insert (v,W) (insert (r,R) (a ∪ b ∪ k))))
    unfold s
    omega
  · intro x
    rcases all x with h | h | h | h | h | h | h
    · exact h.symm ▸ (show ∃ i, (o,i) ∈ s from ⟨O,ho⟩)
    · exact h.symm ▸ (show ∃ i, (u,i) ∈ s from ⟨U,hu⟩)
    · exact h.symm ▸ (show ∃ i, (v,i) ∈ s from ⟨W,hv⟩)
    · exact h.symm ▸ (show ∃ i, (r,i) ∈ s from ⟨R,hr⟩)
    · obtain ⟨i,hi⟩ := va x h
      exact ⟨i,belongs x i (.inl hi)⟩
    · obtain ⟨i,hi⟩ := vb x h
      exact ⟨i,belongs x i (.inr (.inl hi))⟩
    · obtain ⟨i,hi⟩ := vk x h
      exact ⟨i,belongs x i (.inr (.inr hi))⟩
  · intro i hi
    rcases labels i hi with h | h | h | h | h | h | h
    · exact ⟨o,by rwa [h]⟩
    · exact ⟨u,by rwa [h]⟩
    · exact ⟨v,by rwa [h]⟩
    · exact ⟨r,by rwa [h]⟩
    · obtain ⟨x,_,hx⟩ := la i h
      exact ⟨x,belongs x i (.inl hx)⟩
    · obtain ⟨x,_,hx⟩ := lb i h
      exact ⟨x,belongs x i (.inr (.inl hx))⟩
    · obtain ⟨x,_,hx⟩ := lk i h
      exact ⟨x,belongs x i (.inr (.inr hx))⟩
  · intro d h1 h2
    rcases widths d h1 h2 with h | h | h | ⟨i,hp,h⟩ | ⟨i,hq,h⟩ | ⟨i,hz,h⟩
    · exact ⟨o,u,O,U,ou,ho,hu,h⟩
    · exact ⟨o,v,O,W,ov,ho,hv,h⟩
    · exact ⟨o,r,O,R,orr,ho,hr,h⟩
    · obtain ⟨x,hx,e⟩ := la i hp
      exact ⟨u,x,U,i,ha x hx,hu,belongs x i (.inl e),h⟩
    · obtain ⟨x,hx,e⟩ := lb i hq
      exact ⟨v,x,W,i,hb x hx,hv,belongs x i (.inr (.inl e)),h⟩
    · obtain ⟨x,hx,e⟩ := lk i hz
      exact ⟨r,x,R,i,hk x hx,hr,belongs x i (.inr (.inr e)),h⟩

lemma fan_two {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (o u v r : V) (A B C : Finset V)
    (ou : T.Adj o u) (ov : T.Adj o v) (orr : T.Adj o r)
    (ha : ∀ x ∈ A, T.Adj u x) (hb : ∀ x ∈ B, T.Adj v x) (hk : ∀ x ∈ C, T.Adj r x)
    (all : ∀ x, x = o ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (count : Fintype.card V = A.card + B.card + C.card + 4)
    (twoA : A.card = 2) (twoB : B.card = 2) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  refine fan_slots tree o u v r A B C ou ov orr ha hb hk all count
    (7 + C.card) 7 1 3 0 {4,6} {2,5} (Finset.Icc 8 (7 + C.card))
    (by omega) (by rw [twoA]; decide) (by rw [twoB]; decide) (by rw [Nat.card_Icc]; omega) ?_ ?_
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
    omega
  · intro d lo hi
    by_cases h : d ≤ 7
    · interval_cases d
      · exact .inr (.inr (.inr (.inr (.inl ⟨2,by decide,by decide⟩))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨5,by decide,by decide⟩))))
      · exact .inr (.inr (.inr (.inl ⟨4,by decide,by decide⟩)))
      · exact .inr (.inl (by decide))
      · exact .inr (.inr (.inr (.inl ⟨6,by decide,by decide⟩)))
      · exact .inl (by decide)
      · exact .inr (.inr (.inl (by decide)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨d,Finset.mem_Icc.mpr ⟨by omega,hi⟩,
        by unfold Nat.dist; omega⟩))))

/- For the two like-parity bundles of sizes a ≥ b choose s = 1 if odd,
s = 2 if even. Put the hubs at 0, m - s, s. In the middle interval
the two groups of widths are obtained by reflection and by translation. -/
set_option maxHeartbeats 800000 in
lemma fan_ordered {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (o u v r : V) (A B C : Finset V)
    (ou : T.Adj o u) (ov : T.Adj o v) (orr : T.Adj o r)
    (ha : ∀ x ∈ A, T.Adj u x) (hb : ∀ x ∈ B, T.Adj v x) (hk : ∀ x ∈ C, T.Adj r x)
    (all : ∀ x, x = o ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (count : Fintype.card V = A.card + B.card + C.card + 4)
    (ap : 0 < A.card) (bp : 0 < B.card) (kp : 0 < C.card)
    (ba : B.card ≤ A.card) (par : A.card % 2 = B.card % 2) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  by_cases h : A.card = 2
  · exact fan_two tree o u v r A B C ou ov orr ha hb hk all count h (by omega)
  let a := A.card
  let b := B.card
  let k := C.card
  let m := a + b + k + 3
  let s := 2 - a % 2
  let l := (a + 4 - s) / 2
  let p := (b + s) / 2
  have hs : 1 ≤ s := by unfold s; omega
  have hl : s < l := by unfold l s a; omega
  have hp : s ≤ p ∧ p ≤ b := by unfold p s b a; omega
  have center : 2*l + b + k = m - s + 1 := by unfold l m s a; omega
  have split : 2*p = b+s := by unfold p s a b; omega
  have mpos : 0 < m := by unfold m; omega
  have rel : m = A.card + B.card + C.card + 3 := rfl
  have b0 : b = B.card := rfl
  have k0 : k = C.card := rfl
  let P := (Finset.Icc 1 (l-1)).erase s ∪ (Finset.Icc (l+b+k) (m-1)).erase (m-s)
  let Q := Finset.Icc l (l+p-1) ∪ Finset.Icc (l+p+k) (l+b+k-1)
  let Z := Finset.Icc (l+p) (l+p+k-1)
  refine fan_slots tree o u v r A B C ou ov orr ha hb hk all count
    m m 0 (m-s) s P Q Z rel ?_ ?_ ?_ ?_ ?_
  · unfold P
    rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Nat.card_Icc, Nat.card_Icc]
    · omega
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_erase,Finset.mem_Icc]
      omega
  · unfold Q
    rw [Finset.card_union_of_disjoint, Nat.card_Icc, Nat.card_Icc]
    · omega
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_Icc]
      omega
  · unfold Z
    rw [Nat.card_Icc]
    omega
  · intro i hi
    simp only [P,Q,Z,Finset.mem_union,Finset.mem_erase,Finset.mem_Icc]
    omega
  · intro d lo hi
    by_cases out : d < l ∨ l+b+k ≤ d
    · by_cases de : d = m
      · left; unfold Nat.dist; omega
      by_cases ds : d = s
      · right; left; unfold Nat.dist; omega
      by_cases dw : d = m-s
      · right; right; left; unfold Nat.dist; omega
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨d,?_,by unfold Nat.dist; omega⟩)))
      simp only [P,Finset.mem_union,Finset.mem_erase,Finset.mem_Icc]
      omega
    · by_cases mid : l+p ≤ d+s ∧ d+s < l+p+k
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d+s,?_,by unfold Nat.dist; omega⟩))))
        exact Finset.mem_Icc.mpr ⟨mid.1,by omega⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m-s-d,?_,by unfold Nat.dist; omega⟩))))
        simp only [Q,Finset.mem_union,Finset.mem_Icc]
        omega

lemma fan_parity {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (o u v r : V) (A B C : Finset V)
    (ou : T.Adj o u) (ov : T.Adj o v) (orr : T.Adj o r)
    (ha : ∀ x ∈ A, T.Adj u x) (hb : ∀ x ∈ B, T.Adj v x) (hk : ∀ x ∈ C, T.Adj r x)
    (all : ∀ x, x = o ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (count : Fintype.card V = A.card + B.card + C.card + 4)
    (ap : 0 < A.card) (bp : 0 < B.card) (kp : 0 < C.card)
    (par : A.card % 2 = B.card % 2) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  rcases le_total B.card A.card with h | h
  · exact fan_ordered tree o u v r A B C ou ov orr ha hb hk all count ap bp kp h par
  · exact fan_ordered tree o v u r B A C ov ou orr hb ha hk
      (fun x => by have hx := all x; tauto) (by omega) bp ap kp h par.symm

/-- Gracefulness for any three nonempty bunches of leaves one edge from a center. -/
lemma three_fans {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree) (o u v r : V) (A B C : Finset V)
    (ou : T.Adj o u) (ov : T.Adj o v) (orr : T.Adj o r)
    (ha : ∀ x ∈ A, T.Adj u x) (hb : ∀ x ∈ B, T.Adj v x) (hk : ∀ x ∈ C, T.Adj r x)
    (all : ∀ x, x = o ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (count : Fintype.card V = A.card + B.card + C.card + 4)
    (ap : 0 < A.card) (bp : 0 < B.card) (kp : 0 < C.card) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  by_cases h : A.card % 2 = B.card % 2
  · exact fan_parity tree o u v r A B C ou ov orr ha hb hk all count ap bp kp h
  by_cases h' : A.card % 2 = C.card % 2
  · exact fan_parity tree o u r v A C B ou orr ov ha hk hb
      (fun x => by have hx := all x; tauto) (by omega) ap kp bp h'
  · exact fan_parity tree o v r u B C A ov orr ou hb hk ha
      (fun x => by have hx := all x; tauto) (by omega) bp kp ap (by omega)

lemma zero_cut {W : Type} [Fintype W] [DecidableEq W]
    {S : SimpleGraph W} [DecidableRel S.Adj] (r : W)
    (zero : ∃ g : W → ℕ, g r = 0 ∧ Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) :
    ∃ (g : W → ℕ) (c D : ℕ), Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
        (∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) ∧
        c ≤ S.edgeFinset.card + 1 ∧ 1 ≤ D ∧ D ≤ S.edgeFinset.card + 1 ∧
        (g r + D = c ∨ g r + 1 = c + D) ∧
        ∀ x y, S.Adj x y →
          ((g x < c ∧ c ≤ g y ∨ g y < c ∧ c ≤ g x) ↔ D ≤ Nat.dist (g x) (g y)) := by
  obtain ⟨g,gr,gi,gb,gc⟩ := zero
  refine ⟨g, S.edgeFinset.card + 1, S.edgeFinset.card + 1, gi, gb, gc,
    le_rfl, by omega, le_rfl, Or.inl (by rw [gr,zero_add]), ?_⟩
  intro x y _
  have hx := gb x
  have hy := gb y
  unfold Nat.dist
  omega

lemma restore_cut {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree)
    (L : Finset V) (r : ((↑L : Set V)ᶜ : Set V))
    (pos : L.Nonempty) (attach : ∀ x ∈ L, T.Adj x r)
    (cut : (T.induce (↑L : Set V)ᶜ).IsTree)
    (good : ∃ (g : ((↑L : Set V)ᶜ : Set V) → ℕ) (c D : ℕ), Function.Injective g ∧ (∀ x, g x ≤ (T.induce (↑L : Set V)ᶜ).edgeFinset.card) ∧
        (∀ d ∈ Finset.Icc 1 (T.induce (↑L : Set V)ᶜ).edgeFinset.card, ∃ x y, (T.induce (↑L : Set V)ᶜ).Adj x y ∧ Nat.dist (g x) (g y) = d) ∧
        c ≤ (T.induce (↑L : Set V)ᶜ).edgeFinset.card + 1 ∧ 1 ≤ D ∧ D ≤ (T.induce (↑L : Set V)ᶜ).edgeFinset.card + 1 ∧
        (g r + D = c ∨ g r + 1 = c + D) ∧
        ∀ x y, (T.induce (↑L : Set V)ᶜ).Adj x y →
          ((g x < c ∧ c ≤ g y ∨ g y < c ∧ c ≤ g x) ↔ D ≤ Nat.dist (g x) (g y))) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  obtain ⟨g,c,D,gi,gb,gc,hc,hd,ht,side,threshold⟩ := good
  rw [(prune_size tree L pos cut).2]
  exact insert_block T L r attach _ c D hc hd ht g gi gb gc side threshold

lemma restore_fans {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (tree : T.IsTree)
    (L : Finset V) (r : ((↑L : Set V)ᶜ : Set V))
    (pos : L.Nonempty) (attach : ∀ x ∈ L, T.Adj x r)
    (cut : (T.induce (↑L : Set V)ᶜ).IsTree)
    (p : ((↑L : Set V)ᶜ : Set V)) (rp : T.Adj r p)
    (witness : ∃ (u v : ((↑L : Set V)ᶜ : Set V)) (A B : Finset ((↑L : Set V)ᶜ : Set V)), (T.induce (↑L : Set V)ᶜ).Adj p u ∧ (T.induce (↑L : Set V)ᶜ).Adj p v ∧
        (∀ x ∈ A, (T.induce (↑L : Set V)ᶜ).Adj u x) ∧ (∀ x ∈ B, (T.induce (↑L : Set V)ᶜ).Adj v x) ∧
        (∀ x, x = p ∨ x = u ∨ x = v ∨ x = r ∨ x ∈ A ∨ x ∈ B) ∧
        Fintype.card ((↑L : Set V)ᶜ : Set V) = A.card + B.card + 4 ∧ 0 < A.card ∧ 0 < B.card) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  obtain ⟨u,v,A,B,ou,ov,ha,hb,all,card,ap,bp⟩ := witness
  let e : ((↑L : Set V)ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  refine three_fans tree p u v r (A.map e) (B.map e) L ou ov rp.symm ?_ ?_
    (fun x h => (attach x h).symm) ?_ ?_ (by rwa [Finset.card_map])
      (by rwa [Finset.card_map]) (Finset.card_pos.mpr pos)
  · intro x h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    exact ha z hz
  · intro x h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    exact hb z hz
  · intro x
    by_cases h : x ∈ L
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rcases all ⟨x,h⟩ with eq | eq | eq | eq | ma | mb
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inl (congrArg Subtype.val eq))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val eq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val eq))))
    · have mem : x ∈ A.map e := Finset.mem_map.mpr ⟨⟨x,h⟩,ma,rfl⟩
      tauto
    · have mem : x ∈ B.map e := Finset.mem_map.mpr ⟨⟨x,h⟩,mb,rfl⟩
      tauto
  · rw [Finset.card_map,Finset.card_map]
    have t := tree.card_edgeFinset
    have s := cut.card_edgeFinset
    have ecard := (prune_size tree L pos cut).2
    omega

/-- Prune at a bunch whose attachment lies next to a branching vertex.
This gives the distinguished leaf in both local questions. -/
lemma at_branch (bare : H1) (rich : H2) {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (tree : T.IsTree)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ x, g x ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d)
    (alt : ∃ z q a b w, T.Adj z q ∧ T.Adj z w ∧ w ≠ q ∧
        T.Adj q a ∧ T.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, T.Adj z y → y ≠ q → ∀ t, T.Adj y t → t = z)) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  obtain ⟨z,q,a,b,w,zq,zw,wq,qa,qb,ab,az,bz,only⟩ := alt
  let L := (T.neighborFinset z).erase q
  have mem (x : V) : x ∈ L ↔ x ≠ q ∧ T.Adj z x := by
    simp only [L,Finset.mem_erase,mem_neighborFinset]
  have pos : L.Nonempty := ⟨w,(mem w).mpr ⟨wq,zw⟩⟩
  have avoid : z ∉ L := fun h => ((mem _).mp h).2.ne rfl
  have stay (x : V) (qx : T.Adj q x) : x ∉ L := by
    intro h
    obtain ⟨ne,hx⟩ := (mem x).mp h
    exact zq.ne (only x hx ne q qx.symm).symm
  have keep : q ∉ L := fun h => ((mem q).mp h).1 rfl
  let r : ((↑L : Set V)ᶜ : Set V) := ⟨z,avoid⟩
  let p : ((↑L : Set V)ᶜ : Set V) := ⟨q,keep⟩
  let S := (T.induce (↑L : Set V)ᶜ)
  have attach : ∀ x ∈ L, T.Adj x r := fun x h => ((mem _).mp h).2.symm
  have cut : S.IsTree := by
    apply prune_tree tree _ ⟨z,avoid⟩
    intro x h y t hxy hxt
    obtain ⟨ne,hx⟩ := (mem x).mp (of_not_not h)
    exact (only x hx ne y hxy).trans (only x hx ne t hxt).symm
  have leaf (y) (hy : S.Adj r y) : y = p := by
    apply Subtype.ext
    by_contra h
    exact y.property ((mem _).mpr ⟨h,hy⟩)
  have fork : ∃ a b, S.Adj p a ∧ S.Adj p b ∧ a ≠ b ∧ a ≠ r ∧ b ≠ r :=
    ⟨⟨a,stay a qa⟩,⟨b,stay b qb⟩,qa,qb,fun e => ab (congrArg Subtype.val e),
      fun e => az (congrArg Subtype.val e),fun e => bz (congrArg Subtype.val e)⟩
  have known := ih S cut (prune_size tree L pos cut).1
  by_cases other : ∃ z q a b w, S.Adj z q ∧ S.Adj z w ∧ w ≠ q ∧
        S.Adj q a ∧ S.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, S.Adj z y → y ≠ q → ∀ t, S.Adj y t → t = z) ∧
        z ≠ r ∧ ¬ S.Adj z r
  · rcases rich S cut known r p zq leaf fork other with good | fans
    · exact restore_cut tree L r pos attach cut good
    · exact restore_fans tree L r pos attach cut p zq fans
  · have zero := end_of_chain bare (Fintype.card V) ih S cut (prune_size tree L pos cut).1 r
      (fun y t hy ht => (leaf y hy).trans (leaf t ht).symm) other
    exact restore_cut tree L r pos attach cut (zero_cut (S := S) r zero)

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2.H2 := by
  intro bare rich V _ _ T _ tree arms _ ih
  obtain ⟨L,r,pos,attach,pendant,cut,p,_,only⟩ := find_bundle tree arms
  let S := (T.induce (↑L : Set V)ᶜ)
  by_cases other : ∃ z q a b w, S.Adj z q ∧ S.Adj z w ∧ w ≠ q ∧
        S.Adj q a ∧ S.Adj q b ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        (∀ y, S.Adj z y → y ≠ q → ∀ t, S.Adj y t → t = z) ∧
        z ≠ r ∧ ¬ S.Adj z r
  · obtain ⟨z,q,a,b,w,zq,zw,wq,qa,qb,ab,az,bz,one,_⟩ :=
      lift_bunch L r pendant r (Or.inl rfl) other
    exact at_branch bare rich tree ih ⟨z,q,a,b,w,zq,zw,wq,qa,qb,ab,az,bz,one⟩
  · have zero := end_of_chain bare (Fintype.card V) ih S cut (prune_size tree L pos cut).1 r
      (fun y z hy hz => (only y hy).trans (only z hz).symm) other
    exact restore_cut tree L r pos attach cut (zero_cut (S := S) r zero)

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R2
