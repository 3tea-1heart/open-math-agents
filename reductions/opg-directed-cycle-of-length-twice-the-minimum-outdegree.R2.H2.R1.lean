import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2

/-!
# Rooted contractions for long directed paths

Assign disjoint sets of vertices to roots. An arc between two roots can be
realized by a path entering the second set and ending at its root. Different
arcs into one root may share vertices freely, since a simple path enters
that set at most once. Thus any smaller oriented graph of the required
outdegree obtained this way suffices.

A contraction of just two vertices has a useful consequence. For every
arc v → w some predecessor of v must be adjacent to w. In the absence of
a directed triangle, every in-neighborhood consequently has minimum
internal indegree at least one, and has at least four vertices.
-/

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

variable {V W : Type}

/-- The part following the initial root lies entirely in the destination fiber. -/
private def Routes (G : Digraph V) (D : Digraph W) (r : W → V) (f : V → W) : Prop :=
  (∀ x, f (r x) = x) ∧
  ∀ x y, D.Adj x y → ∃ l : List V,
    (r x :: (l ++ [r y])).IsChain G.Adj ∧ (l ++ [r y]).Nodup ∧
      ∀ v ∈ l ++ [r y], f v = y

theorem expand {G : Digraph V} {D : Digraph W} {r : W → V} {f : V → W}
    (model : Routes G D r f) {n : ℕ} (p : Fin (n+1) → W) (inj : Function.Injective p)
    (arc : ∀ i : Fin n, D.Adj (p i.castSucc) (p i.succ)) :
    ∃ a : List V, n ≤ a.length ∧ (a ++ [r (p (Fin.last n))]).Nodup ∧
      (a ++ [r (p (Fin.last n))]).IsChain G.Adj ∧
      ∀ v ∈ a ++ [r (p (Fin.last n))], ∃ i, f v = p i := by
  induction n with
  | zero =>
    refine ⟨[], le_rfl, by simp, by simp, ?_⟩
    intro v hv
    simp only [List.nil_append, List.mem_singleton] at hv
    exact ⟨Fin.last 0, hv ▸ model.1 _⟩
  | succ n ih =>
    let q (i : Fin (n+1)) := p i.castSucc
    have qa (i : Fin n) : D.Adj (q i.castSucc) (q i.succ) := by
      simpa only [q, Fin.castSucc_succ] using arc i.castSucc
    obtain ⟨a, len, nd, ch, used⟩ := ih q (inj.comp (Fin.castSucc_injective _)) qa
    have endArc : D.Adj (q (Fin.last n)) (p (Fin.last (n+1))) := by
      simpa only [q, Fin.succ_last] using arc (Fin.last n)
    obtain ⟨b, cb, nb, fb⟩ := model.2 _ _ endArc
    let L := a ++ [r (q (Fin.last n))]
    let R := b ++ [r (p (Fin.last (n+1)))]
    have dis : ∀ x ∈ L, ∀ y ∈ R, x ≠ y := by
      rintro x hx y hy rfl
      obtain ⟨i, hi⟩ := used _ hx
      exact (Fin.castSucc_lt_last i).ne (inj (hi.symm.trans (fb _ hy)))
    refine ⟨L ++ b, by simp [L]; omega, ?_⟩
    rw [List.append_assoc]
    refine ⟨List.nodup_append.mpr ⟨nd, nb, dis⟩, ch.append_overlap
      (l₃ := R) cb (by simp), ?_⟩
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨i, hi⟩ := used v h
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last _, fb v h⟩

theorem lift_path {G : Digraph V} {D : Digraph W} {r : W → V} {f : V → W}
    (model : Routes G D r f) {n : ℕ} (h : HasDirectedPathOfLength D n) :
    HasDirectedPathOfLength G n := by
  obtain ⟨p, inj, arc⟩ := h
  obtain ⟨a, len, nd, ch, -⟩ := expand model p inj arc
  let L := a ++ [r (p (Fin.last n))]
  have hl : n+1 ≤ L.length := by simp [L, len]
  refine ⟨fun i => L[i.val]'(lt_of_lt_of_le i.isLt hl), ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp hij)
  · intro i
    exact List.isChain_iff_getElem.mp ch i.val (lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) hl)

/-- No smaller family of disjoint rooted sets supports an oriented
outregular graph of the same degree. -/
private def Rigid [Fintype V] (G : Digraph V) (k : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (D : Digraph U) [DecidableRel D.Adj],
    Fintype.card U < Fintype.card V → IsOriented D → (∀ x, outdegree D x = k) →
    ∀ (r : U → V) (f : V → U), ¬ Routes G D r f

/-- Redirect every arc entering v to w. A predecessor already adjacent
to w is the only possible obstruction to this operation. -/
theorem predecessor [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hor : IsOriented G) (reg : ∀ x, outdegree G x = k) (rig : Rigid G k)
    (v w : V) (vw : G.Adj v w) :
    ∃ u, G.Adj u v ∧ (G.Adj u w ∨ G.Adj w u) := by
  classical
  by_contra bad
  have sep (u : V) (hu : G.Adj u v) : ¬ G.Adj u w ∧ ¬ G.Adj w u :=
    ⟨fun h => bad ⟨u, hu, Or.inl h⟩, fun h => bad ⟨u, hu, Or.inr h⟩⟩
  have wv : w ≠ v := by
    rintro rfl
    exact hor _ _ vw vw
  let U := {x : V // x ≠ v}
  let : Nonempty U := ⟨⟨w, wv⟩⟩
  let f (z : V) : U := if h : z = v then ⟨w, wv⟩ else ⟨z, h⟩
  have fixed (x : U) : f x.val = x := by simp [f, x.property]
  have image_arc (z : V) (y : U) (h : f z = y) :
      z = y.val ∨ (z = v ∧ y.val = w) := by
    subst y
    by_cases hz : z = v <;> simp [f, hz]
  let D : Digraph U := ⟨fun x y => ∃ z, G.Adj x.val z ∧ f z = y⟩
  have ori : IsOriented D := by
    rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    rcases image_arc a y ea with e | ⟨e, ey⟩ <;>
      rcases image_arc b x eb with d | ⟨d, ex⟩ <;> subst a <;> subst b
    · exact hor _ _ ha hb
    · exact (sep _ hb).2 (ex ▸ ha)
    · exact (sep _ ha).2 (ey ▸ hb)
    · exact hor v w vw (ex ▸ ha)
  have regular (x : U) : outdegree D x = k := by
    rw [← reg x.val]
    symm
    apply Finset.card_nbij f
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, (Finset.mem_filter.mp hz).2, rfl⟩
    · intro a ha b hb e
      have ax := (Finset.mem_filter.mp ha).2
      have bx := (Finset.mem_filter.mp hb).2
      by_cases av : a = v
      · by_cases bv : b = v
        · exact av.trans bv.symm
        have bw : b = w := by simpa [f, av, bv] using congrArg Subtype.val e.symm
        exact ((sep _ (av ▸ ax)).1 (bw ▸ bx)).elim
      · by_cases bv : b = v
        · have aw : a = w := by simpa [f, av, bv] using congrArg Subtype.val e
          exact ((sep _ (bv ▸ bx)).1 (aw ▸ ax)).elim
        simpa [f, av, bv] using congrArg Subtype.val e
    · intro y hy
      obtain ⟨z, hz, e⟩ := (Finset.mem_filter.mp hy).2
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, e⟩
  have smaller : Fintype.card U < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective (fun x : U => x.val)
      Subtype.val_injective (fun h => by obtain ⟨x, hx⟩ := h v; exact x.property hx)
  apply rig U D smaller ori regular (fun x => x.val) f
  refine ⟨fixed, ?_⟩
  rintro x y ⟨z, hz, h⟩
  rcases image_arc z y h with e | ⟨e, ey⟩
  · subst z
    exact ⟨[], by simpa using hz, by simp, by simp [fixed]⟩
  · subst z
    refine ⟨[v], ?_, by simp [Ne.symm y.property], ?_⟩
    · simp [hz, ey, vw]
    · simp [h, fixed]

/-- The reachable set of any vertex is itself a model with singleton
fibers on the retained vertices. -/
theorem strong [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hor : IsOriented G) (reg : ∀ x, outdegree G x = k) (rig : Rigid G k)
    (a b : V) : Relation.ReflTransGen G.Adj a b := by
  classical
  by_contra hb
  let U := {v : V // Relation.ReflTransGen G.Adj a v}
  let : Nonempty U := ⟨⟨a, .refl⟩⟩
  let f (v : V) : U := if h : Relation.ReflTransGen G.Adj a v then ⟨v,h⟩ else ⟨a, .refl⟩
  have fixed (x : U) : f x.val = x := by simp [f, x.property]
  let D : Digraph U := ⟨fun x y => G.Adj x.val y.val⟩
  have smaller : Fintype.card U < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective (fun x : U => x.val)
      Subtype.val_injective (fun h => by obtain ⟨x, hx⟩ := h b; exact hb (hx ▸ x.property))
  have regular (x : U) : outdegree D x = k := by
    rw [← reg x.val]
    apply Finset.card_nbij (fun z : U => z.val)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · exact Subtype.val_injective.injOn
    · intro z hz
      have e := (Finset.mem_filter.mp hz).2
      exact ⟨⟨z, x.property.tail e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩, rfl⟩
  apply rig U D smaller (fun x y => hor x.val y.val) regular (fun x => x.val) f
  refine ⟨fixed, ?_⟩
  intro x y h
  exact ⟨[], by simpa using (show G.Adj x.val y.val from h), by simp, by simp [fixed]⟩

/-- Four successive predecessors inside the in-neighborhood are distinct:
a repetition would give a loop, a reverse arc, or a triangle. -/
theorem four_in [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : 0 < k) (hor : IsOriented G) (reg : ∀ x, outdegree G x = k)
    (rig : Rigid G k) (free : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (w : V) : 4 ≤ (Finset.univ.filter fun v => G.Adj v w).card := by
  classical
  have next (u : V) (hu : G.Adj u w) : ∃ t, G.Adj t u ∧ G.Adj t w := by
    obtain ⟨t, h, ht⟩ := predecessor G k hor reg rig u w hu
    exact ⟨t, h, ht.resolve_right (free t u w h hu)⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < outdegree G w from (reg w).symm ▸ hk)
  obtain ⟨a, ha, -⟩ := predecessor G k hor reg rig w y (Finset.mem_filter.mp hy).2
  obtain ⟨b, ba, hb⟩ := next a ha
  obtain ⟨c, cb, hc⟩ := next b hb
  obtain ⟨d, dc, hd⟩ := next c hc
  have ab : a ≠ b := by rintro rfl; exact hor _ _ ba ba
  have ac : a ≠ c := by rintro rfl; exact hor _ _ ba cb
  have ad : a ≠ d := by rintro rfl; exact free _ _ _ cb ba dc
  have bc : b ≠ c := by rintro rfl; exact hor _ _ cb cb
  have bd : b ≠ d := by rintro rfl; exact hor _ _ dc cb
  have cd : c ≠ d := by rintro rfl; exact hor _ _ dc dc
  have sub : ({a,b,c,d} : Finset V) ⊆ Finset.univ.filter (fun v => G.Adj v w) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd]
  simpa [ab, ac, ad, bc, bd, cd] using Finset.card_le_card sub

/-- Triangle-free here refers only to directed triangles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    4 ≤ k → IsOriented G → (∀ x, outdegree G x = k) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    (∀ (U : Type) [Fintype U] [Nonempty U] (D : Digraph U) [DecidableRel D.Adj],
      Fintype.card U < Fintype.card V → IsOriented D → (∀ u, outdegree D u = k) →
      ∀ (r : U → V) (f : V → U), ¬ ((∀ x, f (r x) = x) ∧
        ∀ x y, D.Adj x y → ∃ l : List V,
          (r x :: (l ++ [r y])).IsChain G.Adj ∧ (l ++ [r y]).Nodup ∧
            ∀ v ∈ l ++ [r y], f v = y)) →
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
    (∀ x y, G.Adj x y → ∃ u, G.Adj u x ∧ G.Adj u y) →
    (∀ y, 4 ≤ (Finset.univ.filter fun x => G.Adj x y).card) →
    HasDirectedPathOfLength G (2*k)

/-- The case with a directed triangle and the predecessor obstruction
at every arc. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    1 ≤ k → IsOriented G → (∀ x, outdegree G x = k) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    (∀ (U : Type) [Fintype U] [Nonempty U] (D : Digraph U) [DecidableRel D.Adj],
      Fintype.card U < Fintype.card V → IsOriented D → (∀ u, outdegree D u = k) →
      ∀ (r : U → V) (f : V → U), ¬ ((∀ x, f (r x) = x) ∧
        ∀ x y, D.Adj x y → ∃ l : List V,
          (r x :: (l ++ [r y])).IsChain G.Adj ∧ (l ++ [r y]).Nodup ∧
            ∀ v ∈ l ++ [r y], f v = y)) →
    (∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) →
    (∀ x y, G.Adj x y → ∃ u, G.Adj u x ∧ (G.Adj u y ∨ G.Adj y u)) →
    HasDirectedPathOfLength G (2*k)

theorem regular_case (h1 : H1) (h2 : H2) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = n → IsOriented G → (∀ x, outdegree G x = k) →
      HasDirectedPathOfLength G (2*k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ size hor reg
    by_cases rig : Rigid G k
    · have sc := strong G k hor reg rig
      have pred := predecessor G k hor reg rig
      by_cases tri : ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
      · exact h2 V G k hk hor reg sc rig tri pred
      have free : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x :=
        fun x y z a b c => tri ⟨x,y,z,a,b,c⟩
      have low := four_in G k hk hor reg rig free
      have h4 : 4 ≤ k := by
        have hsum : Fintype.card V * 4 ≤ Fintype.card V * k := by
          calc
            _ = ∑ _y : V, 4 := by simp
            _ ≤ ∑ y : V, (Finset.univ.filter fun x => G.Adj x y).card :=
              Finset.sum_le_sum (fun y _ => low y)
            _ = ∑ x : V, outdegree G x := by
              simp only [outdegree, Finset.card_filter]
              exact Finset.sum_comm
            _ = _ := by simp [reg]
        exact Nat.le_of_mul_le_mul_left hsum Fintype.card_pos
      refine h1 V G k h4 hor reg sc rig free ?_ low
      intro x y h
      obtain ⟨u, a, b⟩ := pred x y h
      exact ⟨u, a, b.resolve_right (free u x y a h)⟩
    · unfold Rigid at rig
      push Not at rig
      obtain ⟨U, fu, nu, D, dec, lt, ori, rd, r, f, routes⟩ := rig
      exact lift_path routes (ih _ (lt.trans_eq size) U D rfl ori rd)

theorem main : H1 → H2 → OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2.H2 := by
  classical
  intro h1 h2 V _ _ G _ k hor deg gap
  obtain ⟨v, hv⟩ := gap
  have hk : 0 < k := by omega
  choose A sub count using fun x =>
    Finset.exists_subset_card_eq (s := Finset.univ.filter (G.Adj x)) (deg x)
  let D : Digraph V := ⟨fun x y => y ∈ A x⟩
  have incl {x y} (h : D.Adj x y) : G.Adj x y := (Finset.mem_filter.mp (sub x h)).2
  have ori : IsOriented D := fun x y h g => hor x y (incl h) (incl g)
  have reg (x : V) : outdegree D x = k := by
    rw [← count x]
    unfold outdegree
    congr 1
    ext y
    simp [D]
  obtain ⟨p, inj, edges⟩ := regular_case h1 h2 k hk _ V D rfl ori reg
  exact ⟨p, inj, fun i => incl (edges i)⟩

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2_H2_R1
