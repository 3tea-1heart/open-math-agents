import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2
import Mathlib

/-!
Every finite cubic graph decomposes into two linear forests.

The theorem is due to Akiyama, Exoo and Harary (Covering and packing in graphs III and IV,
1980 and 1981).  This is an independent proof.

Induct on the number of edges and put one missing edge `vu` back into a decomposition `A`, `B`.
If neither colour can take the edge, then either both colours join `v` to `u` by a path, and
moving one edge at `u` to the other colour makes room, or `u` has two `A`-edges and `v` has two
`B`-edges.  In the second case colour `vu` with `A` and uncolour an `A`-edge `ua`: either `ua` can
now take colour `B`, or `ua` is the new missing edge.  The missing edge never comes back to a
vertex that it has visited, so the process stops.
-/

namespace OMA.CubicLinearForests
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
  exact Set.ncard_diff_singleton_add_one h (Set.toFinite _)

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

/-- Put the missing edge `vu` back.  `S` is the set of vertices already visited. -/
theorem fill (G : SimpleGraph V) (three : ∀ x, d G x ≤ 3) (n : ℕ) :
    ∀ (S : Set V) (v u : V) (A B : SimpleGraph V), Sᶜ.ncard = n → G.Adj v u → v ∈ S → u ∉ S →
      Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      ∃ A' B', Dec G A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v u A B hn vu vS uS D inv
  have ne := vu.ne
  -- the main case, stated for both orders of the two colours
  have key : ∀ A B : SimpleGraph V, Dec (G \ edge v u) A B →
      (∀ x ∈ S, x ≠ v → ∀ y ∉ S, (A.Adj x y → 2 ≤ d A x) ∧ (B.Adj x y → 2 ≤ d B x)) →
      2 ≤ d A u → 2 ≤ d B v → ∃ A' B', Dec G A' B' := by
    intro A B D inv hu hv
    have su := D.d_add u
    have sv := D.d_add v
    have gu := d_sdiff_right vu
    have gv := d_sdiff_left vu
    have tu := three u
    have tv := three v
    obtain ⟨a, ua⟩ := exists_adj (show 1 ≤ d A u by omega)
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
      have ta := three a
      have aS : a ∉ S := fun h => by
        have := (inv a h av u uS).1 ua.symm
        omega
      refine ih _ ?_ (insert u S) u a _ B rfl Gua.1 (Set.mem_insert _ _) ?_ P ?_
      · rw [← hn]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine ⟨Set.compl_subset_compl.2 (Set.subset_insert _ _), fun h => ?_⟩
        exact h uS (Set.mem_insert _ _)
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
  have tu := three u
  have tv := three v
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
  have tx := three x
  have hB : IsLinearForest (B ⊔ edge u x) :=
    lf_sup uxne D.2.1 (by omega) (by omega) fun r =>
      xv (ends D.2.1.2 (by omega) (by omega) (by omega) ne.symm uxne jB.symm r).symm
  exact ⟨_, _, P.symm.put Gux.1 hB⟩

theorem decompose (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ x, d G x ≤ 3) →
    ∃ A B, Dec G A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn three
  by_cases h : ∃ v u, G.Adj v u
  · obtain ⟨v, u, vu⟩ := h
    have le : G \ edge v u ≤ G := sdiff_le
    have lt : G \ edge v u < G := lt_of_le_of_ne le fun e => by
      have : (G \ edge v u).Adj v u := e.symm ▸ vu
      exact this.2 ((edge_iff vu.ne).2 (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨A, B, D⟩ := ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _))
      (G \ edge v u) rfl fun x => (d_mono le x).trans (three x)
    refine fill G three _ {v} v u A B rfl vu rfl vu.ne.symm D ?_
    intro x hx xv
    exact absurd hx xv
  · have hb : IsLinearForest (⊥ : SimpleGraph V) := isLinearForest_bot
    refine ⟨⊥, ⊥, hb, hb, fun _ _ h => h.elim, fun x y => ?_⟩
    simp only [bot_adj, or_self, iff_false]
    exact fun a => h ⟨x, y, a⟩

end OMA.CubicLinearForests

open OMA.CubicLinearForests in
theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2.H1 := by
  intro V _ G cubic
  obtain ⟨A, B, hA, hB, dis, un⟩ := decompose _ G rfl fun x => (cubic x).le
  refine ⟨![A, B], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hA, fun x y h => (un x y).2 (Or.inl h)⟩
    · exact ⟨hB, fun x y h => (un x y).2 (Or.inr h)⟩
  · intro x y
    rw [un x y]
    constructor
    · rintro (h | h)
      · refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi (dis x y h)
      · refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd h (dis x y hi)
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
