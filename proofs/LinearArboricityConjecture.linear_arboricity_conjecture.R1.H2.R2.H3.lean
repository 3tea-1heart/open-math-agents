import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2
import Mathlib

/-!
Every finite 6-regular graph decomposes into four linear forests.

This is the case of degree six of a theorem of Enomoto and Peroche (The linear arboricity of some
regular graphs, 1984).  Independent proof.

1. Colour the edges of a longest trail alternately, remove them and repeat.  A longest trail in a
   graph with even degrees is closed and uses every edge of its component.  So the graph splits
   into two graphs whose degrees agree up to 2, and in each component at most one vertex has the
   larger degree in a given colour.
2. From degree six this gives two graphs of maximum degree three, apart from at most one vertex of
   degree four in each component.  Each of them decomposes into two linear forests, by induction
   on the number of edges: one missing edge is put back and may move, never returning to a vertex
   that it has visited.
-/

namespace OMA.SixRegularLinearForests
open LinearArboricityConjecture SimpleGraph

variable {V : Type} [Fintype V]

/-- The number of neighbours. -/
noncomputable def d (F : SimpleGraph V) (x : V) : ℕ := (F.neighborSet x).ncard

/-- `G` is the edge-disjoint union of the linear forests `A` and `B`. -/
def Dec (G A B : SimpleGraph V) : Prop :=
  IsLinearForest A ∧ IsLinearForest B ∧ (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧
    ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Dec.symm {G A B : SimpleGraph V} (h : Dec G A B) : Dec G B A :=
  ⟨h.2.1, h.1, fun x y b a => h.2.2.1 x y a b, fun x y => (h.2.2.2 x y).trans or_comm⟩

theorem d_mono {F K : SimpleGraph V} (h : F ≤ K) (x : V) : d F x ≤ d K x :=
  Set.ncard_le_ncard (fun _ hy => h hy) (Set.toFinite _)

theorem d_congr {F K : SimpleGraph V} {x : V} (h : ∀ y, F.Adj x y ↔ K.Adj x y) : d F x = d K x :=
  congrArg Set.ncard (Set.ext h)

theorem d_pos {F : SimpleGraph V} {x y : V} (h : F.Adj x y) : 1 ≤ d F x :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨y, h⟩

theorem exists_adj {F : SimpleGraph V} {x : V} (h : 1 ≤ d F x) : ∃ y, F.Adj x y :=
  (Set.ncard_pos (Set.toFinite _)).1 h

theorem eq_of_d_le_one {F : SimpleGraph V} {x a b : V} (h : d F x ≤ 1) (ha : F.Adj x a)
    (hb : F.Adj x b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).1 h a ha b hb

theorem eq_of_d_le_two {F : SimpleGraph V} {x s a b : V} (h : d F x ≤ 2) (hs : F.Adj x s)
    (ha : F.Adj x a) (hb : F.Adj x b) (sa : a ≠ s) (sb : b ≠ s) : a = b := by
  classical
  by_contra ab
  have : ({s, a, b} : Set V).ncard ≤ d F x :=
    Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨s, a, b, sa.symm, sb.symm, ab, rfl⟩] at this
  omega

theorem edge_iff {a b x y : V} (ab : a ≠ b) :
    (edge a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [edge_adj]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab
    · exact ab.symm

theorem d_sup_le (F : SimpleGraph V) {a b : V} (ab : a ≠ b) (x : V) :
    d (F ⊔ edge a b) x ≤ d F x + 1 := by
  by_cases xa : x = a
  · subst xa
    refine (Set.ncard_le_ncard (t := insert b (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact Or.inl h.2
      · exact absurd h.1 ab
  · refine (Set.ncard_le_ncard (t := insert a (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact absurd h.1 xa
      · exact Or.inl h.2

theorem d_sup_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F ⊔ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sup_adj, edge_iff ab]
  tauto

theorem d_sdiff_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F \ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sdiff_adj, edge_iff ab]
  tauto

theorem d_sdiff_left {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) a + 1 = d F a := by
  have e : (F \ edge a b).neighborSet a = F.neighborSet a \ {b} := by
    ext y
    change (F \ edge a b).Adj a y ↔ F.Adj a y ∧ ¬ y = b
    rw [sdiff_adj, edge_iff h.ne]
    have := h.ne
    tauto
  unfold d
  rw [e]
  exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)

theorem edge_swap (a b : V) : edge a b = edge b a := by
  ext x y
  rw [edge_adj, edge_adj]
  tauto

theorem d_sdiff_right {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) b + 1 = d F b := by
  rw [edge_swap]
  exact d_sdiff_left h.symm

theorem Dec.d_add {G A B : SimpleGraph V} (h : Dec G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2.2.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.2.2.1 x)

theorem lf_anti {F K : SimpleGraph V} (h : F ≤ K) (hK : IsLinearForest K) : IsLinearForest F :=
  ⟨hK.1.anti h, fun v => (d_mono h v).trans (hK.2 v)⟩

theorem lf_sup {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (hF : IsLinearForest F)
    (ha : d F a ≤ 1) (hb : d F b ≤ 1) (hr : ¬ F.Reachable a b) :
    IsLinearForest (F ⊔ edge a b) := by
  refine ⟨hF.1.sup_edge_of_not_reachable hr, fun x => ?_⟩
  change d (F ⊔ edge a b) x ≤ 2
  by_cases xa : x = a
  · subst xa
    have := d_sup_le F ab x
    omega
  by_cases xb : x = b
  · subst xb
    have := d_sup_le F ab x
    omega
  rw [d_sup_of_ne F ab xa xb]
  exact hF.2 x

theorem reach_pos {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : F.Reachable a b) :
    1 ≤ d F a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl ab
  | cons h _ => exact d_pos h

/-- Put the missing edge into the first forest. -/
theorem Dec.put {G A B : SimpleGraph V} {a b : V} (h : Dec (G \ edge a b) A B) (ab : G.Adj a b)
    (hA : IsLinearForest (A ⊔ edge a b)) : Dec G (A ⊔ edge a b) B := by
  refine ⟨hA, h.2.1, ?_, ?_⟩
  · intro x y hx hy
    rcases hx with hx | hx
    · exact h.2.2.1 x y hx hy
    · exact ((h.2.2.2 x y).2 (Or.inr hy)).2 hx
  · intro x y
    have := h.2.2.2 x y
    rw [sdiff_adj] at this
    rw [sup_adj]
    have g : (edge a b).Adj x y → G.Adj x y := by
      rw [edge_iff ab.ne]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ab
      · exact ab.symm
    tauto

/-- Take an edge out of the first forest. -/
theorem Dec.take {G A B : SimpleGraph V} {a b : V} (h : Dec G A B) (ab : A.Adj a b) :
    Dec (G \ edge a b) (A \ edge a b) B := by
  refine ⟨lf_anti sdiff_le h.1, h.2.1, fun x y hx => h.2.2.1 x y hx.1, fun x y => ?_⟩
  have := h.2.2.2 x y
  rw [sdiff_adj, sdiff_adj]
  have g : (edge a b).Adj x y → ¬ B.Adj x y := by
    rw [edge_iff ab.ne]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.2.2.1 _ _ ab
    · exact h.2.2.1 _ _ ab.symm
  tauto

/-- Two paths that leave `w` without using its neighbour `s` and stop at vertices with one
neighbour stop at the same vertex. -/
theorem ends_aux {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {w v : V} (p : F.Walk w v) :
    ∀ {x s : V} (q : F.Walk w x), p.IsPath → q.IsPath → F.Adj w s → s ∉ p.support →
      s ∉ q.support → d F v ≤ 1 → d F x ≤ 1 → v = x := by
  induction p with
  | nil =>
    intro x s q _ _ ws _ sq hv _
    cases q with
    | nil => rfl
    | cons h q =>
      refine absurd ?_ sq
      rw [eq_of_d_le_one hv ws h]
      simp
  | cons h p ih =>
    intro x s q hp hq ws sp sq hv hx
    cases q with
    | nil =>
      refine absurd ?_ sp
      rw [eq_of_d_le_one hx ws h]
      simp
    | cons h' q =>
      rw [Walk.cons_isPath_iff] at hp hq
      rw [Walk.support_cons, List.mem_cons, not_or] at sp sq
      have e := eq_of_d_le_two (two _) ws h h'
        (fun e => sp.2 (e ▸ p.start_mem_support)) (fun e => sq.2 (e ▸ q.start_mem_support))
      subst e
      exact ih q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-- A component of a linear forest does not have three ends. -/
theorem ends {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {u v x : V} (hu : d F u ≤ 1)
    (hv : d F v ≤ 1) (hx : d F x ≤ 1) (uv : u ≠ v) (ux : u ≠ x) (rv : F.Reachable u v)
    (rx : F.Reachable u x) : v = x := by
  obtain ⟨p, hp⟩ := rv.exists_isPath
  obtain ⟨q, hq⟩ := rx.exists_isPath
  cases p with
  | nil => exact absurd rfl uv
  | cons h p =>
    cases q with
    | nil => exact absurd rfl ux
    | cons h' q =>
      have e := eq_of_d_le_one hu h h'
      subst e
      rw [Walk.cons_isPath_iff] at hp hq
      exact ends_aux two p q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

theorem exists_adj_ne {F : SimpleGraph V} {x : V} (h : 2 ≤ d F x) (z : V) :
    ∃ y, F.Adj x y ∧ y ≠ z :=
  Set.exists_ne_of_one_lt_ncard h z

/-- Both forests join `v` to `u`: move an edge at `u` to make room. -/
theorem joined (G : SimpleGraph V) {A B : SimpleGraph V} {v u x : V} (vu : G.Adj v u)
    (D : Dec (G \ edge v u) A B) (jA : A.Reachable v u) (jB : B.Reachable v u)
    (Av : d A v = 1) (Au : d A u = 1) (Bv : d B v = 1) (Bu : d B u = 1) (ux : A.Adj u x)
    (tx : d G x ≤ 3) : ∃ A' B', Dec G A' B' := by
  have ne := vu.ne
  have uxne := ux.ne
  have Gux : (G \ edge v u).Adj u x := (D.2.2.2 u x).2 (Or.inl ux)
  have xv : x ≠ v := by
    rintro rfl
    exact Gux.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
  have T := D.take ux
  rw [sdiff_right_comm] at T
  have ru := d_sdiff_left ux
  have rv := d_mono (sdiff_le : A \ edge u x ≤ A) v
  have hA : IsLinearForest (A \ edge u x ⊔ edge v u) := by
    refine lf_sup ne T.1 (by omega) (by omega) fun r => ?_
    have := reach_pos ne.symm r.symm
    omega
  have vu' : (G \ edge u x).Adj v u := by
    refine ⟨vu, fun h => ?_⟩
    rcases (edge_iff uxne).1 h with h | h
    · exact ne h.1
    · exact xv h.1.symm
  have P := T.put vu' hA
  have Ax : ¬ d A x ≤ 1 := fun h =>
    xv (ends D.1.2 (by omega) (by omega) h ne.symm uxne jA.symm ux.reachable).symm
  have sx := D.d_add x
  have gx := d_mono (sdiff_le : G \ edge v u ≤ G) x
  have hB : IsLinearForest (B ⊔ edge u x) :=
    lf_sup uxne D.2.1 (by omega) (by omega) fun r =>
      xv (ends D.2.1.2 (by omega) (by omega) (by omega) ne.symm uxne jB.symm r).symm
  exact ⟨_, _, P.symm.put Gux.1 hB⟩

/-- Put the missing edge `vu` back.  `S` is the set of vertices already visited.  One vertex `z`
may have degree four if it has been visited already and is not an end of the missing edge. -/
theorem fill (G : SimpleGraph V) (z : V) (R : V → Prop) (cl : ∀ x y, R x → G.Adj x y → R y)
    (three' : ∀ x, R x → x ≠ z → d G x ≤ 3) (n : ℕ) :
    ∀ (S : Set V) (v u : V) (A B : SimpleGraph V), Sᶜ.ncard = n → R v →
      (d G z ≤ 3 ∨ (z ∈ S ∧ v ≠ z)) → G.Adj v u → v ∈ S → u ∉ S →
      Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      ∃ A' B', Dec G A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v u A B hn Rv hz vu vS uS D inv
  have ne := vu.ne
  have Ru := cl v u Rv vu
  have tv : d G v ≤ 3 := by
    by_cases h : v = z
    · rcases hz with hz | hz
      · exact h ▸ hz
      · exact absurd h hz.2
    · exact three' v Rv h
  have tu : d G u ≤ 3 := by
    by_cases h : u = z
    · rcases hz with hz | hz
      · exact h ▸ hz
      · exact absurd (h ▸ hz.1) uS
    · exact three' u Ru h
  -- the main case, stated for both orders of the two colours
  have key : ∀ A B : SimpleGraph V, Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      2 ≤ d A u → 2 ≤ d B v → ∃ A' B', Dec G A' B' := by
    intro A B D inv hu hv
    have su := D.d_add u
    have sv := D.d_add v
    have gu := d_sdiff_right vu
    have gv := d_sdiff_left vu
    obtain ⟨a, ua, az⟩ := exists_adj_ne hu z
    have uane := ua.ne
    have Gua : (G \ edge v u).Adj u a := (D.2.2.2 u a).2 (Or.inl ua)
    have av : a ≠ v := by
      rintro rfl
      exact Gua.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
    have T := D.take ua
    rw [sdiff_right_comm] at T
    have ru := d_sdiff_left ua
    have rv := d_mono (sdiff_le : A \ edge u a ≤ A) v
    have hA : IsLinearForest (A \ edge u a ⊔ edge v u) := by
      refine lf_sup ne T.1 (by omega) (by omega) fun r => ?_
      have := reach_pos ne r
      omega
    have vu' : (G \ edge u a).Adj v u := by
      refine ⟨vu, fun h => ?_⟩
      rcases (edge_iff uane).1 h with h | h
      · exact ne h.1
      · exact av h.1.symm
    have P := T.put vu' hA
    by_cases ha : d B a ≤ 1
    · have hB : IsLinearForest (B ⊔ edge u a) := by
        refine lf_sup uane D.2.1 (by omega) ha fun r => ?_
        have := reach_pos uane r
        omega
      exact ⟨_, _, P.symm.put Gua.1 hB⟩
    · have sa := D.d_add a
      have ga := d_mono (sdiff_le : G \ edge v u ≤ G) a
      have ta := three' a (cl u a Ru Gua.1) az
      have aS : a ∉ S := fun h => by
        have := (inv a h av u uS).1 ua.symm
        omega
      refine ih _ ?_ (insert u S) u a _ B rfl Ru ?_ Gua.1 (Set.mem_insert _ _) ?_ P ?_
      · rw [← hn]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine ⟨Set.compl_subset_compl.2 (Set.subset_insert _ _), fun h => ?_⟩
        exact h uS (Set.mem_insert _ _)
      · rcases hz with hz | hz
        · exact Or.inl hz
        · exact Or.inr ⟨Or.inr hz.1, fun h => uS (h ▸ hz.1)⟩
      · rintro (h | h)
        · exact uane h.symm
        · exact aS h
      · intro x hx xu y hy
        have yu : y ≠ u := fun h => hy (Or.inl h)
        have yS : y ∉ S := fun h => hy (Or.inr h)
        have xS : x ∈ S := hx.resolve_left xu
        by_cases xv : x = v
        · subst xv
          refine ⟨fun h => ?_, fun _ => hv⟩
          exfalso
          rcases h with h | h
          · have := d_pos h.1
            omega
          · rcases (edge_iff ne).1 h with h | h
            · exact yu h.2
            · exact xu h.1
        · refine ⟨fun h => ?_, (inv x xS xv y yS).2⟩
          have xa : x ≠ a := fun h => aS (h ▸ xS)
          rw [d_sup_of_ne _ ne xv xu, d_sdiff_of_ne _ uane xu xa]
          rcases h with h | h
          · exact (inv x xS xv y yS).1 h.1
          · rcases (edge_iff ne).1 h with h | h
            · exact absurd h.1 xv
            · exact absurd h.1 xu
  have su := D.d_add u
  have sv := D.d_add v
  have gu := d_sdiff_right vu
  have gv := d_sdiff_left vu
  by_cases c1 : 2 ≤ d A u ∧ 2 ≤ d B v
  · exact key A B D inv c1.1 c1.2
  by_cases c2 : 2 ≤ d B u ∧ 2 ≤ d A v
  · exact key B A D.symm (fun x hx xv y hy => (inv x hx xv y hy).symm) c2.1 c2.2
  by_cases rA : d A v ≤ 1 ∧ d A u ≤ 1 ∧ ¬ A.Reachable v u
  · exact ⟨_, _, D.put vu (lf_sup ne D.1 rA.1 rA.2.1 rA.2.2)⟩
  by_cases rB : d B v ≤ 1 ∧ d B u ≤ 1 ∧ ¬ B.Reachable v u
  · exact ⟨_, _, D.symm.put vu (lf_sup ne D.2.1 rB.1 rB.2.1 rB.2.2)⟩
  -- both colours join `v` to `u`
  have pA : A.Reachable v u → 1 ≤ d A v ∧ 1 ≤ d A u :=
    fun r => ⟨reach_pos ne r, reach_pos ne.symm r.symm⟩
  have pB : B.Reachable v u → 1 ≤ d B v ∧ 1 ≤ d B u :=
    fun r => ⟨reach_pos ne r, reach_pos ne.symm r.symm⟩
  have all : A.Reachable v u ∧ B.Reachable v u ∧ d A v = 1 ∧ d A u = 1 ∧ d B v = 1 ∧
      d B u = 1 := by
    by_cases a : A.Reachable v u <;> by_cases b : B.Reachable v u
    · have := pA a
      have := pB b
      exact ⟨a, b, by omega, by omega, by omega, by omega⟩
    · have := pA a
      exfalso
      simp only [b, not_false_eq_true, and_true] at rB
      omega
    · have := pB b
      exfalso
      simp only [a, not_false_eq_true, and_true] at rA
      omega
    · exfalso
      simp only [a, b, not_false_eq_true, and_true] at rA rB
      omega
  obtain ⟨jA, jB, Av, Au, Bv, Bu⟩ := all
  obtain ⟨x, ux⟩ := exists_adj (show 1 ≤ d A u by omega)
  by_cases xz : x = z
  · obtain ⟨y, uy⟩ := exists_adj (show 1 ≤ d B u by omega)
    have yz : y ≠ z := by
      rintro rfl
      subst xz
      exact D.2.2.1 _ _ ux uy
    have Guy := ((D.2.2.2 u y).2 (Or.inr uy)).1
    exact joined G vu D.symm jB jA Bv Bu Av Au uy (three' y (cl u y Ru Guy) yz)
  · have Gux := ((D.2.2.2 u x).2 (Or.inl ux)).1
    exact joined G vu D jA jB Av Au Bv Bu ux (three' x (cl u x Ru Gux) xz)

/-- Maximum degree three, but for at most one vertex of degree four in each component. -/
def Near (F : SimpleGraph V) : Prop :=
  (∀ x, d F x ≤ 4) ∧ ∀ x y, F.Reachable x y → d F x = 4 → d F y = 4 → x = y

theorem reach_avoid {B : SimpleGraph V} {w a b z : V} (wa : w ≠ a) (p : B.Walk b z) :
    w ∉ p.support → (B \ edge w a).Reachable b z := by
  induction p with
  | nil => intro _; exact Reachable.refl _
  | @cons b c z h q ih =>
    intro hw
    rw [Walk.support_cons, List.mem_cons, not_or] at hw
    have cw : w ≠ c := fun e => hw.2 (e ▸ q.start_mem_support)
    have k : (B \ edge w a).Adj b c := by
      refine ⟨h, fun e => ?_⟩
      rcases (edge_iff wa).1 e with e | e
      · exact hw.1 e.1.symm
      · exact cw e.2.symm
    exact k.reachable.trans (ih hw.2)

/-- If `w` is joined to `z` in a forest, then removing one edge at `w` separates them. -/
theorem separate {B : SimpleGraph V} (hB : B.IsAcyclic) {w z : V} (wz : w ≠ z)
    (r : B.Reachable w z) : ∃ a, B.Adj w a ∧ ¬ (B \ edge w a).Reachable z w := by
  obtain ⟨p, hp⟩ := r.exists_isPath
  cases p with
  | nil => exact absurd rfl wz
  | @cons _ a _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    refine ⟨a, h, fun c => ?_⟩
    have r2 := reach_avoid h.ne q hp.2
    have e : B \ edge w a ⊔ edge w a = B := by
      ext x y
      rw [sup_adj, sdiff_adj]
      have : (edge w a).Adj x y → B.Adj x y := by
        rw [edge_iff h.ne]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h
        · exact h.symm
      tauto
    have t := (isAcyclic_sup_fromEdgeSet_iff (G := B \ edge w a) (u := w) (v := a)).1
      (e.symm ▸ hB)
    rcases t.2 (r2.trans c).symm with k | k
    · exact h.ne k
    · exact k.2 ((edge_iff h.ne).2 (Or.inl ⟨rfl, rfl⟩))

/-- Put back an edge at a vertex `z` of degree four. -/
theorem start (G : SimpleGraph V) {z w : V} (three : ∀ x, G.Reachable z x → x ≠ z → d G x ≤ 3)
    (zw : G.Adj z w) {A B : SimpleGraph V} (D : Dec (G \ edge z w) A B) (Az : 2 ≤ d A z)
    (Bz : d B z = 1) : ∃ A' B', Dec G A' B' := by
  have ne := zw.ne
  have sw := D.d_add w
  have gw := d_sdiff_right zw
  have tw := three w zw.reachable ne.symm
  by_cases c : d B w ≤ 1 ∧ ¬ B.Reachable z w
  · exact ⟨_, _, D.symm.put zw (lf_sup ne D.2.1 (by omega) c.1 c.2)⟩
  have ex : ∃ a, B.Adj w a ∧ ¬ (B \ edge w a).Reachable z w := by
    by_cases r : B.Reachable z w
    · exact separate D.2.1.1 ne.symm r.symm
    · have : 1 ≤ d B w := by
        by_contra h
        exact c ⟨by omega, r⟩
      obtain ⟨a, ha⟩ := exists_adj this
      exact ⟨a, ha, fun h => r (h.mono sdiff_le)⟩
  obtain ⟨a, wa, sep⟩ := ex
  have Gwa : (G \ edge z w).Adj w a := (D.2.2.2 w a).2 (Or.inr wa)
  have az : a ≠ z := by
    rintro rfl
    exact Gwa.2 ((edge_iff ne).2 (Or.inr ⟨rfl, rfl⟩))
  have wane := wa.ne
  have T := D.symm.take wa
  rw [sdiff_right_comm] at T
  have rw' := d_sdiff_left wa
  have rz : d (B \ edge w a) z = d B z := d_sdiff_of_ne B wane ne az.symm
  have b2 := D.2.1.2 w
  change d B w ≤ 2 at b2
  have hB : IsLinearForest (B \ edge w a ⊔ edge z w) :=
    lf_sup ne T.1 (by omega) (by omega) sep
  have zw' : (G \ edge w a).Adj z w := by
    refine ⟨zw, fun h => ?_⟩
    rcases (edge_iff wane).1 h with h | h
    · exact ne h.1
    · exact az h.1.symm
  have P := T.put zw' hB
  refine fill G z (G.Reachable z) (fun x y hx h => hx.trans h.reachable) three _ {z, w} w a _ A
    rfl zw.reachable (Or.inr ⟨Or.inl rfl, ne.symm⟩) Gwa.1 (Or.inr rfl) ?_ P ?_
  · rintro (h | h)
    · exact az h
    · exact wane h.symm
  · rintro x (hx | hx) xw y hy
    · subst hx
      refine ⟨fun _ => ?_, fun _ => Az⟩
      have q : ((B \ edge w a ⊔ edge x w) \ edge x w) = B \ edge w a := by
        ext s t
        rw [sdiff_adj, sup_adj]
        have : (B \ edge w a).Adj s t → ¬ (edge x w).Adj s t := by
          intro h k
          exact ((D.2.2.2 s t).2 (Or.inr h.1)).2 k
        tauto
      have m : (B \ edge w a ⊔ edge x w).Adj x w := Or.inr ((edge_iff ne).2 (Or.inl ⟨rfl, rfl⟩))
      have := d_sdiff_left m
      rw [q] at this
      omega
    · exact absurd hx xw

theorem near_two (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → Near G →
    ∃ A B, Dec G A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn near
  -- removing any edge
  have step : ∀ v u, G.Adj v u → ∃ A B, Dec (G \ edge v u) A B := by
    intro v u vu
    have le : G \ edge v u ≤ G := sdiff_le
    have lt : G \ edge v u < G := lt_of_le_of_ne le fun e => by
      have : (G \ edge v u).Adj v u := e.symm ▸ vu
      exact this.2 ((edge_iff vu.ne).2 (Or.inl ⟨rfl, rfl⟩))
    refine ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _))
      (G \ edge v u) rfl ⟨fun x => (d_mono le x).trans (near.1 x), fun x y r hx hy => ?_⟩
    have := d_mono le x
    have := d_mono le y
    have := near.1 x
    have := near.1 y
    exact near.2 x y (r.mono le) (by omega) (by omega)
  by_cases h4 : ∃ z, d G z = 4
  · obtain ⟨z, hz⟩ := h4
    obtain ⟨w, zw⟩ := exists_adj (show 1 ≤ d G z by omega)
    obtain ⟨A, B, D⟩ := step z w zw
    have three : ∀ x, G.Reachable z x → x ≠ z → d G x ≤ 3 := by
      intro x r xz
      have := near.1 x
      by_contra h
      exact xz (near.2 z x r hz (by omega)).symm
    have s := D.d_add z
    have g := d_sdiff_left zw
    have a2 := D.1.2 z
    have b2 := D.2.1.2 z
    change d A z ≤ 2 at a2
    change d B z ≤ 2 at b2
    by_cases c : 2 ≤ d A z
    · exact start G three zw D c (by omega)
    · exact start G three zw D.symm (by omega) (by omega)
  · have three : ∀ x, d G x ≤ 3 := by
      intro x
      have := near.1 x
      by_contra h
      exact h4 ⟨x, by omega⟩
    by_cases h : ∃ v u, G.Adj v u
    · obtain ⟨v, u, vu⟩ := h
      obtain ⟨A, B, D⟩ := step v u vu
      refine fill G v (fun _ => True) (fun _ _ _ _ => trivial) (fun x _ _ => three x) _ {v} v u
        A B rfl trivial (Or.inl (three v)) vu rfl vu.ne.symm D ?_
      intro x hx xv
      exact absurd hx xv
    · have hb : IsLinearForest (⊥ : SimpleGraph V) := isLinearForest_bot
      refine ⟨⊥, ⊥, hb, hb, fun _ _ h => h.elim, fun x y => ?_⟩
      simp only [bot_adj, or_self, iff_false]
      exact fun a => h ⟨x, y, a⟩

/-! ### Splitting a graph with even degrees -/

/-- Colour the edges of a walk alternately. -/
noncomputable def alt {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → SimpleGraph V × SimpleGraph V
  | _, _, .nil => (⊥, ⊥)
  | _, _, .cons (u := u) (v := w) _ p => (edge u w ⊔ (alt p).2, (alt p).1)

theorem alt_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x y : V) :
    ((alt p).1.Adj x y ∨ (alt p).2.Adj x y) ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons, ← ih, Sym2.eq_iff, ← edge_iff h.ne]
    simp only [alt, sup_adj]
    tauto

theorem alt_disj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    ∀ x y, (alt p).1.Adj x y → ¬ (alt p).2.Adj x y := by
  induction p with
  | nil => intro x y h; exact h.elim
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    intro x y h1 h2
    simp only [alt, sup_adj] at h1 h2
    rcases h1 with h1 | h1
    · refine hp.2 ?_
      have k := (alt_adj p x y).1 (Or.inl h2)
      rwa [Sym2.eq_iff.2 ((edge_iff h.ne).1 h1)] at k
    · exact ih hp.1 x y h2 h1

open Classical in
theorem d_new (K : SimpleGraph V) {a b : V} (ab : a ≠ b) (h : ¬ K.Adj a b) (x : V) :
    (d (edge a b ⊔ K) x : ℤ) = d K x + (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  have q : (edge a b ⊔ K) \ edge a b = K := by
    ext s t
    rw [sdiff_adj, sup_adj]
    have : K.Adj s t → ¬ (edge a b).Adj s t := by
      rw [edge_iff ab]
      rintro k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h k
      · exact h k.symm
    tauto
  have m : (edge a b ⊔ K).Adj a b := Or.inl ((edge_iff ab).2 (Or.inl ⟨rfl, rfl⟩))
  have l := d_sdiff_left m
  have r := d_sdiff_right m
  rw [q] at l r
  by_cases xa : x = a
  · subst xa
    rw [if_pos rfl, if_neg ab]
    omega
  by_cases xb : x = b
  · subst xb
    rw [if_neg xa, if_pos rfl]
    omega
  have o := d_sdiff_of_ne (edge a b ⊔ K) ab xa xb
  rw [q] at o
  rw [if_neg xa, if_neg xb]
  omega

open Classical in
theorem alt_count {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    (d (alt p).1 x : ℤ) - d (alt p).2 x =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) * (-1) ^ p.length := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    have i := ih hp.1
    have n := d_new (alt p).2 h.ne (fun k => hp.2 ((alt_adj p _ _).1 (Or.inr k))) x
    simp only [alt, Walk.length_cons, pow_succ]
    rw [n]
    linarith

/-- An edge-disjoint union, nothing more. -/
def Par (G A B : SimpleGraph V) : Prop :=
  (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧ ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Par.d_add {G A B : SimpleGraph V} (h : Par G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.1 x)

/-- A longest trail in a graph with even degrees is closed and uses every edge that it meets. -/
theorem long_trail (G : SimpleGraph V) (ev : ∀ x, Even (d G x)) (ne : ∃ v u, G.Adj v u) :
    ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ p.edges ≠ [] ∧
      ∀ x ∈ p.support, ∀ y, G.Adj x y → s(x, y) ∈ p.edges := by
  classical
  let N : Set ℕ := {n | ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n}
  have bd : BddAbove N := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro _ ⟨u, v, p, hp, rfl⟩
    exact hp.length_le_card_edgeFinset
  obtain ⟨a, b, ab⟩ := ne
  have one : 1 ∈ N := ⟨a, b, .cons ab .nil, by simp [Walk.isTrail_cons], rfl⟩
  obtain ⟨u, v, p, hp, hl⟩ := Nat.sSup_mem ⟨1, one⟩ bd
  have pos : 1 ≤ p.length := hl ▸ le_csSup bd one
  have mx : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length ≤ p.length :=
    fun q hq => hl ▸ le_csSup bd ⟨_, _, q, hq, rfl⟩
  -- a trail of this length uses every edge at its first vertex
  have full : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length = p.length →
      ∀ y, G.Adj s y → s(s, y) ∈ q.edges := by
    intro s t q hq hql y sy
    by_contra h
    have := mx (.cons sy.symm q) ((Walk.isTrail_cons _ _).2 ⟨hq, by rwa [Sym2.eq_swap]⟩)
    rw [Walk.length_cons] at this
    omega
  have uv : u = v := by
    by_contra uv
    have c := alt_count p hp u
    rw [if_pos rfl, if_neg uv] at c
    have s : d (alt p).1 u + d (alt p).2 u = d G u := by
      have e : G.neighborSet u = (alt p).1.neighborSet u ∪ (alt p).2.neighborSet u := by
        ext y
        refine Iff.trans ⟨fun h => full p hp rfl y h, fun h => p.adj_of_mem_edges h⟩
          (alt_adj p u y).symm
      unfold d
      rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
      exact Set.disjoint_left.2 (alt_disj p hp u)
    obtain ⟨k, hk⟩ := ev u
    omega
  subst uv
  refine ⟨u, p, hp, ?_, ?_⟩
  · intro h
    have := p.length_edges
    rw [h] at this
    simp at this
    omega
  · intro x hx y xy
    have := full (p.rotate x hx) (hp.rotate hx) (p.length_rotate x hx) y xy
    exact (p.rotate_edges x hx).mem_iff.1 this

theorem reach_stay {G K : SimpleGraph V} (S : Set V) (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S))
    (gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y) {x y : V} (p : G.Walk x y) :
    (x ∈ S ↔ y ∈ S) ∧ (x ∉ S → K.Reachable x y) := by
  induction p with
  | nil => exact ⟨Iff.rfl, fun _ => Reachable.refl _⟩
  | cons h p ih =>
    have c := cl _ _ h
    exact ⟨c.trans ih.1, fun hx => (gk _ _ hx h).reachable.trans (ih.2 fun k => hx (c.2 k))⟩

theorem split (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ x, Even (d G x)) →
    ∃ A B, Par G A B ∧ (∀ x, d A x ≤ d B x + 2 ∧ d B x ≤ d A x + 2) ∧
      (∀ x y, G.Reachable x y → d B x < d A x → d B y < d A y → x = y) ∧
      (∀ x y, G.Reachable x y → d A x < d B x → d A y < d B y → x = y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn ev
  by_cases ne : ∃ v u, G.Adj v u
  swap
  · refine ⟨⊥, ⊥, ⟨fun _ _ h => h.elim, fun x y => ?_⟩, fun x => ⟨by omega, by omega⟩,
      fun x y _ h => absurd h (lt_irrefl _), fun x y _ h => absurd h (lt_irrefl _)⟩
    simp only [bot_adj, or_self, iff_false]
    exact fun a => ne ⟨x, y, a⟩
  obtain ⟨u, p, hp, pne, all⟩ := long_trail G ev ne
  obtain ⟨P, hP⟩ : ∃ P, P = (alt p).1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (alt p).2 := ⟨_, rfl⟩
  have PQ : ∀ x y, (P.Adj x y ∨ Q.Adj x y) ↔ s(x, y) ∈ p.edges := by
    subst hP hQ; exact alt_adj p
  have dis : ∀ x y, P.Adj x y → ¬ Q.Adj x y := by
    subst hP hQ; exact alt_disj p hp
  have cu : d Q u ≤ d P u ∧ d P u ≤ d Q u + 2 := by
    have c := alt_count p hp u
    rw [← hP, ← hQ, if_pos rfl] at c
    rcases neg_one_pow_eq_or ℤ p.length with e | e <;> rw [e] at c <;> omega
  have co : ∀ x, x ≠ u → d P x = d Q x := by
    intro x xu
    have c := alt_count p hp x
    rw [← hP, ← hQ, if_neg xu] at c
    omega
  let S : Set V := {x | x ∈ p.support}
  have cl' : ∀ x y, G.Adj x y → x ∈ S → y ∈ S :=
    fun x y h hx => p.snd_mem_support_of_mem_edges (all x hx y h)
  have cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => ⟨cl' x y h, cl' y x h.symm⟩
  have sup : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → x ∈ S :=
    fun x y h => p.fst_mem_support_of_mem_edges ((PQ x y).1 h)
  have leG : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → G.Adj x y :=
    fun x y h => p.adj_of_mem_edges ((PQ x y).1 h)
  let K := G \ (P ⊔ Q)
  have KS : ∀ x y, K.Adj x y → x ∉ S := fun x y h hx => h.2 ((PQ x y).2 (all x hx y h.1))
  have gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y := fun x y hx h => ⟨h, fun k => hx (sup x y k)⟩
  have lt : K < G := by
    refine lt_of_le_of_ne sdiff_le fun e => ?_
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ pne
    induction f using Sym2.ind with
    | _ x y =>
      have k : K.Adj x y := e.symm ▸ p.adj_of_mem_edges hf
      exact k.2 ((PQ x y).2 hf)
  have evK : ∀ x, Even (d K x) := by
    intro x
    by_cases hx : x ∈ S
    · have : d K x = 0 := by
        by_contra h
        obtain ⟨y, hy⟩ := exists_adj (Nat.one_le_iff_ne_zero.2 h)
        exact KS x y hy hx
      rw [this]
      exact Even.zero
    · have e : d K x = d G x := d_congr fun y => ⟨fun h => h.1, gk x y hx⟩
      rw [e]
      exact ev x
  obtain ⟨A, B, par, bal, iA, iB⟩ :=
    ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _)) K rfl evK
  have AS : ∀ x y, A.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inl h))
  have BS : ∀ x y, B.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inr h))
  have dAi : ∀ x ∈ S, d (P ⊔ A) x = d P x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => AS x y k hx, Or.inl⟩
  have dBi : ∀ x ∈ S, d (Q ⊔ B) x = d Q x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => BS x y k hx, Or.inl⟩
  have dAo : ∀ x ∉ S, d (P ⊔ A) x = d A x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inl k)), Or.inr⟩
  have dBo : ∀ x ∉ S, d (Q ⊔ B) x = d B x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inr k)), Or.inr⟩
  refine ⟨P ⊔ A, Q ⊔ B, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x y (h | h) (k | k)
    · exact dis x y h k
    · exact BS x y k (sup x y (Or.inl h))
    · exact AS x y h (sup x y (Or.inr k))
    · exact par.1 x y h k
  · intro x y
    have k1 := par.2 x y
    have k2 := leG x y
    have k3 : K.Adj x y ↔ G.Adj x y ∧ ¬ (P.Adj x y ∨ Q.Adj x y) := Iff.rfl
    rw [sup_adj, sup_adj]
    tauto
  · intro x
    by_cases hx : x ∈ S
    · rw [dAi x hx, dBi x hx]
      by_cases xu : x = u
      · subst xu
        omega
      · have := co x xu
        omega
    · rw [dAo x hx, dBo x hx]
      exact bal x
  · rintro x y ⟨q⟩ h1 h2
    have r := reach_stay S cl gk q
    by_cases hx : x ∈ S
    · have hy := r.1.1 hx
      rw [dAi x hx, dBi x hx] at h1
      rw [dAi y hy, dBi y hy] at h2
      have xu : x = u := by
        by_contra e
        have := co x e
        omega
      have yu : y = u := by
        by_contra e
        have := co y e
        omega
      exact xu.trans yu.symm
    · have hy : y ∉ S := fun k => hx (r.1.2 k)
      rw [dAo x hx, dBo x hx] at h1
      rw [dAo y hy, dBo y hy] at h2
      exact iA x y (r.2 hx) h1 h2
  · rintro x y ⟨q⟩ h1 h2
    have r := reach_stay S cl gk q
    by_cases hx : x ∈ S
    · exfalso
      rw [dAi x hx, dBi x hx] at h1
      by_cases xu : x = u
      · subst xu
        omega
      · have := co x xu
        omega
    · have hy : y ∉ S := fun k => hx (r.1.2 k)
      rw [dAo x hx, dBo x hx] at h1
      rw [dAo y hy, dBo y hy] at h2
      exact iB x y (r.2 hx) h1 h2

end OMA.SixRegularLinearForests

open OMA.SixRegularLinearForests in
theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2.H3 := by
  intro V _ G six
  have six' : ∀ x, d G x = 6 := six
  obtain ⟨A, B, par, bal, iA, iB⟩ := split _ G rfl fun x => by
    rw [six' x]
    decide
  have leA : A ≤ G := fun x y h => (par.2 x y).2 (Or.inl h)
  have leB : B ≤ G := fun x y h => (par.2 x y).2 (Or.inr h)
  have deg : ∀ x, d A x + d B x = 6 := fun x => (par.d_add x).trans (six' x)
  have nA : Near A := by
    refine ⟨fun x => ?_, fun x y r hx hy => iA x y (r.mono leA) ?_ ?_⟩
    · have := bal x
      have := deg x
      omega
    · have := deg x
      omega
    · have := deg y
      omega
  have nB : Near B := by
    refine ⟨fun x => ?_, fun x y r hx hy => iB x y (r.mono leB) ?_ ?_⟩
    · have := bal x
      have := deg x
      omega
    · have := deg x
      omega
    · have := deg y
      omega
  obtain ⟨A₁, A₂, a1, a2, ad, au⟩ := near_two _ A rfl nA
  obtain ⟨B₁, B₂, b1, b2, bd, bu⟩ := near_two _ B rfl nB
  refine ⟨![A₁, A₂, B₁, B₂], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨a1, fun x y h => leA ((au x y).2 (Or.inl h))⟩
    · exact ⟨a2, fun x y h => leA ((au x y).2 (Or.inr h))⟩
    · exact ⟨b1, fun x y h => leB ((bu x y).2 (Or.inl h))⟩
    · exact ⟨b2, fun x y h => leB ((bu x y).2 (Or.inr h))⟩
  · intro x y
    have pd := par.1 x y
    have ad' := ad x y
    have bd' := bd x y
    have au' := au x y
    have bu' := bu x y
    rw [par.2 x y, au', bu']
    rw [au', bu'] at pd
    constructor
    · rintro ((h | h) | (h | h))
      · have n1 : ¬ A₂.Adj x y := by tauto
        have n2 : ¬ B₁.Adj x y := by tauto
        have n3 : ¬ B₂.Adj x y := by tauto
        refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi n1
        · exact absurd hi n2
        · exact absurd hi n3
      · have n1 : ¬ A₁.Adj x y := by tauto
        have n2 : ¬ B₁.Adj x y := by tauto
        have n3 : ¬ B₂.Adj x y := by tauto
        refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · rfl
        · exact absurd hi n2
        · exact absurd hi n3
      · have n1 : ¬ A₁.Adj x y := by tauto
        have n2 : ¬ A₂.Adj x y := by tauto
        have n3 : ¬ B₂.Adj x y := by tauto
        refine ⟨2, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · exact absurd hi n2
        · rfl
        · exact absurd hi n3
      · have n1 : ¬ A₁.Adj x y := by tauto
        have n2 : ¬ A₂.Adj x y := by tauto
        have n3 : ¬ B₁.Adj x y := by tauto
        refine ⟨3, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · exact absurd hi n2
        · exact absurd hi n3
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
