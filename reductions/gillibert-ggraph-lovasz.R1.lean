import OMAStatements.S_gillibert_ggraph_lovasz

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}


theorem point_eq (s : S) (x y : G) :
    (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x = (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := by
  rw [Sigma.mk.inj_iff, heq_eq_eq, eq_self, true_and, Quotient.eq,
    QuotientGroup.rightRel_apply]

theorem covers (v : Vertex G S) : ∃ x : G, (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) v.1 x = v := by
  obtain ⟨s,c⟩ := v
  obtain ⟨x,rfl⟩ := Quotient.exists_rep c
  exact ⟨x,rfl⟩

theorem adj_point (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x) ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t x) :=
  ⟨h,x,rfl,rfl⟩

theorem finite_vertex [Finite G] : Finite (Vertex G S) := by
  unfold Vertex Cycles
  infer_instance

theorem single_tag (h : (gGraph G S).Connected) [Subsingleton S] :
    Subsingleton (Vertex G S) := by
  have hb : gGraph G S = ⊥ := by
    ext a b
    exact iff_of_false (fun e => e.1 (Subsingleton.elim _ _)) (by simp)
  rw [hb] at h
  exact SimpleGraph.preconnected_bot_iff_subsingleton.mp h.preconnected

theorem two_tags (s t : S) (hne : s ≠ t) (all : ∀ a : S, a = s ∨ a = t) :
    (gGraph G S).IsBipartiteWith {v | v.1 = s} {v | v.1 = t} where
  disjoint := Set.disjoint_left.mpr fun _ hs ht => hne (Eq.trans (Eq.symm hs) ht)
  mem_of_adj := by
    intro v w h
    rcases all v.1 with a|a <;> rcases all w.1 with b|b
    · exact (h.1 (a.trans b.symm)).elim
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · exact (h.1 (a.trans b.symm)).elim

/-- Turn an ordering into the exact endpoint-dependent witness requested by the site. -/
theorem path_of_order {V : Type} [DecidableEq V] {Γ : SimpleGraph V}
    (l : List V) (hne : l ≠ []) (chain : l.IsChain Γ.Adj)
    (distinct : l.Nodup) (span : ∀ v, v ∈ l) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  refine ⟨_,_,SimpleGraph.Walk.ofSupport l hne chain,?_⟩
  intro v
  rw [SimpleGraph.Walk.support_ofSupport]
  exact List.nodup_iff_count_eq_one.mp distinct v (span v)

end Gillibert
end

section
/- A common (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) gives a clique having as many vertices as there are tags.
Every translate of that clique hits every tag exactly once. Counting those
incidences over the automorphism group makes the class sizes equal. -/

open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert.General

variable {G : Type} [Group G] [Finite G] {S : Set G}

omit [Finite G] in
theorem point_tags_injective (f : gGraph G S ≃g gGraph G S) (x : G) :
    Function.Injective (fun s : S => (f ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x)).1) := by
  intro s t h
  by_contra hne
  exact ((f.map_adj_iff.mpr (adj_point s t x hne)).1 h)

theorem one_per_tag (f : gGraph G S ≃g gGraph G S) (x : G) (s : S) :
    ∃! y : Cycles (s : G), ∃ t : S, f ⟨s,y⟩ = (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t x := by
  have inj := point_tags_injective f.symm x
  obtain ⟨t, h⟩ := Finite.surjective_of_injective inj s
  change (f.symm ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t x)).1 = s at h
  subst s
  refine ⟨(f.symm ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t x)).2, ⟨t, f.apply_symm_apply _⟩, ?_⟩
  rintro y ⟨u, hu⟩
  have eq : f.symm ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) u x) = ⟨(f.symm ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t x)).1,y⟩ := by
    rw [← hu, f.symm_apply_apply]
  have e := congrArg Sigma.fst eq
  have ut : u = t := inj e
  subst u
  exact sigma_mk_injective (β := fun s : S => Cycles (s : G)) eq.symm

private theorem orbit_sum {V : Type} {Γ : SimpleGraph V} [Fintype (Γ ≃g Γ)]
    (vt : IsVertexTransitive Γ) (w : V → ℕ) (u v : V) :
    ∑ f : Γ ≃g Γ, w (f u) = ∑ f : Γ ≃g Γ, w (f v) := by
  obtain ⟨g, rfl⟩ := vt u v
  exact (Equiv.sum_comp (Equiv.mulRight g) (fun f : Γ ≃g Γ => w (f u))).symm

theorem equal_classes (vt : IsVertexTransitive (gGraph G S)) (s t : S) :
    Nat.card (Cycles (s : G)) = Nat.card (Cycles (t : G)) := by
  classical
  let A := gGraph G S ≃g gGraph G S
  have : Finite A := DFunLike.finite _
  let _ : Fintype A := Fintype.ofFinite A
  let w := fun v : Vertex G S => if ∃ u, v = (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) u 1 then 1 else 0
  let k := ∑ f : A, w (f ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s 1))
  have hk (r : S) : Nat.card (Cycles (r : G)) * k = Fintype.card A := by
    let _ : Fintype (Cycles (r : G)) := Fintype.ofFinite _
    calc
      _ = ∑ y : Cycles (r : G), k := by simp [Nat.card_eq_fintype_card]
      _ = ∑ y : Cycles (r : G), ∑ f : A, w (f ⟨r,y⟩) := by
        exact Finset.sum_congr rfl fun y _ => orbit_sum vt w _ _
      _ = ∑ f : A, ∑ y : Cycles (r : G), w (f ⟨r,y⟩) := Finset.sum_comm
      _ = ∑ _ : A, 1 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        obtain ⟨y, hp, hu⟩ := one_per_tag f 1 r
        rw [Finset.sum_eq_single y]
        · exact if_pos hp
        · intro z _ hzy
          exact if_neg fun hz => hzy (hu z hz)
        · simp
      _ = _ := by simp
  have pos : 0 < k := by
    by_contra! h
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    exact Fintype.card_ne_zero (α := A) (by simpa [hz] using (hk s).symm)
  exact Nat.eq_of_mul_eq_mul_right pos ((hk s).trans (hk t).symm)

omit [Finite G] in
theorem classes_mul_order (x : G) : Nat.card (Cycles x) * orderOf x = Nat.card G := by
  let H := Subgroup.zpowers x
  have e : Cycles x ≃ (G ⧸ H) := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  rw [Nat.card_congr e, ← Subgroup.index_eq_card, ← Nat.card_zpowers]
  exact H.index_mul_card

theorem equal_orders (vt : IsVertexTransitive (gGraph G S)) (s t : S) :
    orderOf (s : G) = orderOf (t : G) := by
  have : Nonempty (Cycles (s : G)) := ⟨Quotient.mk _ 1⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Cycles (s : G)))
  rw [classes_mul_order, equal_classes vt s t, classes_mul_order]




end Gillibert.General
end

section
open OMA.S_gillibert_ggraph_lovasz
open scoped Pointwise Classical
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

theorem point_rep_iff (v : Vertex G S) (x : G) :
    (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) v.1 x = v ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,c⟩ := v
  exact ⟨fun h => sigma_mk_injective (β := fun s : S => Cycles (s : G)) h,
    fun h => congrArg (Sigma.mk s) h⟩

theorem mem_of_connected (hc : (gGraph G S).Connected)
    (U : Set G) (hone : (1 : G) ∈ U)
    (mul : ∀ s : S, ∀ h ∈ Subgroup.zpowers (s : G), ∀ x ∈ U, h * x ∈ U)
    (x : G) : x ∈ U := by
  obtain ⟨a,c⟩ := hc.nonempty.some
  have move {v : Vertex G S} {y z : G} (hy : (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) v.1 y = v)
      (hz : (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) v.1 z = v) (hu : y ∈ U) : z ∈ U := by
    have hh := (point_eq _ _ _).mp (hy.trans hz.symm)
    simpa using mul v.1 _ hh y hu
  have aux (v : Vertex G S) (h : (gGraph G S).Reachable ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) a 1) v) :
      ∀ y, (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) v.1 y = v → y ∈ U := by
    rw [SimpleGraph.reachable_eq_reflTransGen] at h
    induction h with
    | refl => exact fun y hy => move (v := (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) a 1) (y := 1) rfl hy hone
    | @tail u v _ he ih =>
      obtain ⟨_,g,gu,gv⟩ := he
      exact fun y hy => move ((point_rep_iff v g).mpr gv) hy
        (ih g ((point_rep_iff u g).mpr gu))
  exact aux ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) a x) (hc.preconnected _ _) x rfl

theorem generates (hc : (gGraph G S).Connected) : Subgroup.closure S = ⊤ := by
  apply top_unique
  intro x _
  refine mem_of_connected hc (Subgroup.closure S) (Subgroup.one_mem _) ?_ x
  intro s h hh y hy
  exact Subgroup.mul_mem _ ((Subgroup.zpowers_le.mpr (Subgroup.subset_closure s.2)) hh) hy

theorem adj_iff_product (s t : S) (x y : G) :
    (gGraph G S).Adj ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x) ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) := by
  constructor
  · rintro ⟨hne,g,hg,hg'⟩
    have a := (point_rep_iff ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x) g).mpr hg
    have b := (point_rep_iff ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t y) g).mpr hg'
    refine ⟨hne, y * g⁻¹, (point_eq t g y).mp b, g * x⁻¹, (point_eq s x g).mp a.symm, ?_⟩
    group
  · rintro ⟨hne,b,hb,a,ha,e⟩
    refine ⟨hne, a*x, (point_rep_iff ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x) _).mp ?_, (point_rep_iff ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t y) _).mp ?_⟩
    · exact ((point_eq s x (a*x)).mpr (by simpa using ha)).symm
    · apply (point_eq t (a*x) y).mpr
      rw [mul_inv_rev, ← mul_assoc, ← e, mul_inv_cancel_right]
      exact hb

theorem path_of_complete_layers [Finite G] [Nontrivial S]
    (vt : IsVertexTransitive (gGraph G S))
    (cross : ∀ v w : Vertex G S, v.1 ≠ w.1 → (gGraph G S).Adj v w) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let a := Classical.arbitrary S
  let n := Nat.card (Cycles (a : G))
  let k := Nat.card S
  have tags : 1 < k := Finite.one_lt_card
  have : Nonempty (Cycles (a : G)) := ⟨Quotient.mk _ 1⟩
  have pos : 0 < n := Nat.card_pos
  let e : S ≃ Fin k := Finite.equivFin _
  let f (s : S) : Fin n ≃ Cycles (s : G) :=
    (finCongr (General.equal_classes vt a s)).trans (Finite.equivFin _).symm
  let enum : Fin (n*k) ≃ Vertex G S :=
    finProdFinEquiv.symm.trans <| (Equiv.prodComm _ _).trans <|
      (Equiv.prodCongr e.symm (Equiv.refl _)).trans <|
      (Equiv.sigmaEquivProd _ _).symm.trans <| Equiv.sigmaCongrRight f
  refine path_of_order (List.ofFn enum) ?_ ?_ (List.nodup_ofFn.mpr enum.injective)
    (fun v => List.mem_ofFn.mpr (enum.surjective v))
  · intro h
    have := congrArg List.length h
    simp [Nat.ne_of_gt pos, Nat.ne_of_gt (show 0 < k by omega)] at this
  · apply List.isChain_ofFn.mpr
    intro i hi
    apply cross
    intro same
    have h : i % k = (i+1) % k := congrArg Fin.val (e.symm.injective same)
    have h' : (0 : ℕ) ≡ 1 [MOD k] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) (by exact h)
    change 0 % k = 1 % k at h'
    rw [Nat.zero_mod, Nat.mod_eq_of_lt tags] at h'
    contradiction

theorem path_of_products [Finite G] [Nontrivial S] (vt : IsVertexTransitive (gGraph G S))
    (prod : ∀ s t : S, s ≠ t →
       (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) = Set.univ) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_complete_layers vt
  intro v w h
  obtain ⟨x,hx⟩ := covers v
  obtain ⟨y,hy⟩ := covers w
  have he := (adj_iff_product v.1 w.1 x y).mpr ⟨h,by rw [prod _ _ h.symm]; trivial⟩
  rwa [hx,hy] at he

theorem path_of_two_permuting [Finite G] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (s t : S) (hne : s ≠ t)
    (all : ∀ a : S, a = s ∨ a = t)
    (perm : (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) =
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let P := (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)
  have full : P = Set.univ := by
    apply Set.eq_univ_of_forall
    apply mem_of_connected hc P
    · exact ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩
    · intro u h hh x hx
      rcases all u with rfl | rfl
      · obtain ⟨a,ha,b,hb,rfl⟩ := hx
        exact ⟨h*a,Subgroup.mul_mem _ hh ha,b,hb,mul_assoc _ _ _⟩
      · unfold P at hx ⊢
        rw [← perm] at hx ⊢
        obtain ⟨a,ha,b,hb,rfl⟩ := hx
        exact ⟨h*a,Subgroup.mul_mem _ hh ha,b,hb,mul_assoc _ _ _⟩
  have : Nontrivial S := ⟨s,t,hne⟩
  apply path_of_products vt
  intro u v huv
  rcases all u with h|h <;> rcases all v with k|k <;> rw [h,k]
  · exact (huv (h.trans k.symm)).elim
  · exact full
  · exact perm.trans full
  · exact (huv (h.trans k.symm)).elim

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V}

theorem longest [Finite V] (hc : Γ.Connected) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain Γ.Adj ∧
      ∀ p : List V, p.Nodup → p.IsChain Γ.Adj → p.length ≤ l.length := by
  let _ := Fintype.ofFinite V
  let lengths : Set ℕ := {n | ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ l.length = n}
  obtain ⟨x⟩ := hc.nonempty
  have one : 1 ∈ lengths := ⟨[x], by simp⟩
  have bdd : BddAbove lengths := by
    refine ⟨Fintype.card V,?_⟩
    rintro n ⟨p,hp,_,rfl⟩
    exact hp.length_le_card
  obtain ⟨l,hl,c,e⟩ := Nat.sSup_mem (Set.nonempty_of_mem one) bdd
  refine ⟨l,?_,hl,c,?_⟩
  · intro hn
    have := le_csSup bdd one
    simp [hn] at e
    omega
  · intro p hp cp
    rw [e]
    exact le_csSup bdd ⟨p,hp,cp,rfl⟩

theorem interior [Finite V] {l : List V} (nd : l.Nodup) (chain : l.IsChain Γ.Adj)
    (maxi : ∀ p : List V, p.Nodup → p.IsChain Γ.Adj → p.length ≤ l.length)
    {u v : V} (hu : u ∈ l) (hv : v ∉ l) (h : Γ.Adj u v) :
    3 ≤ (Γ.neighborSet u).ncard := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hu
  rcases List.eq_nil_or_concat p with rfl | ⟨p',a,hp⟩
  · have := maxi (v :: u :: q) (List.nodup_cons.mpr ⟨hv, nd⟩)
      (List.isChain_cons_cons.mpr ⟨h.symm, chain⟩)
    simp at this
  cases q with
  | nil =>
    have nd' : ((p ++ [u]) ++ [v]).Nodup := by
      exact List.nodup_append.mpr ⟨nd, by simp, fun x hx y hy => by
        obtain rfl := List.mem_singleton.mp hy
        exact fun e => hv (e ▸ hx)⟩
    have c' : ((p ++ [u]) ++ [v]).IsChain Γ.Adj := by
      apply List.IsChain.append chain (by simp)
      simpa using h
    have := maxi _ nd' c'
    simp at this
  | cons b q =>
    rw [hp, List.concat_eq_append, List.append_assoc, List.singleton_append] at chain nd hv
    have c := chain.right_of_append
    have ha := c.rel.symm
    have hb := c.of_cons.rel
    have hab : a ≠ b := by
      have := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      exact fun he => this (by simp [he])
    have hv' : v ∉ ({a,b} : Set V) := by
      intro hx
      rcases hx with e|e
      · exact hv (by simp [e])
      · have : v = b := e
        exact hv (by simp [this])
    have sub : insert v {a,b} ⊆ Γ.neighborSet u := by
      intro x hx
      rcases hx with e|(e|e)
      · exact e.symm ▸ h
      · exact e.symm ▸ ha
      · have : x = b := e
        exact this.symm ▸ hb
    have bd := Set.ncard_mono sub
    rwa [Set.ncard_insert_of_notMem hv', Set.ncard_pair hab] at bd

theorem path_of_degree_le_two [Finite V] [DecidableEq V] (hc : Γ.Connected)
    (bound : ∀ u, (Γ.neighborSet u).ncard ≤ 2) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,ne,nd,c,maxi⟩ := longest hc
  apply path_of_order l ne c nd
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  intro v
  have h := hc.preconnected x v
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hx
  | @tail a b _ hab ih =>
    by_contra hb
    have lo := interior nd c maxi ih hb hab
    have hi := bound a
    omega

variable {G : Type} [Group G] {S : Set G}

theorem path_of_low_vertex [Finite V] [DecidableEq V] (hc : Γ.Connected)
    (vt : IsVertexTransitive Γ) (u : V) (low : (Γ.neighborSet u).ncard ≤ 2) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  apply path_of_degree_le_two hc
  intro v
  obtain ⟨φ, rfl⟩ := vt u v
  rwa [← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]

theorem path_of_two_involutions [Finite G] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (all : ∀ u : S, u = s ∨ u = t)
    (low : orderOf (s : G) ≤ 2) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  apply path_of_low_vertex hc vt ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s 1)
  have incl : (gGraph G S).neighborSet ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s 1) ⊆
      ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t) '' (Subgroup.zpowers (s : G) : Set G) := by
    rintro v ⟨hne,g,hg,hv⟩
    have h1 : g ∈ Subgroup.zpowers (s : G) := by
      have h := (Core.point_rep_iff ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s 1) g).mpr hg
      simpa using (point_eq s 1 g).mp h.symm
    rcases all v.1 with h|h
    · exact (hne h.symm).elim
    · exact ⟨g,h1,h ▸ (Core.point_rep_iff v g).mpr hv⟩
  apply (Set.ncard_mono incl).trans
  refine le_trans (Set.ncard_image_le (by exact Set.toFinite _)) ?_
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_zpowers (s : G)).trans_le low



end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

namespace Gillibert.Two

private theorem pair_chain {V : Type} {Γ : SimpleGraph V} (a b : ℕ → V)
    (pairs : ∀ i, Γ.Adj (a i) (b i)) {l : List ℕ}
    (steps : l.IsChain (fun i j => Γ.Adj (b i) (a j))) :
    (l.flatMap (fun i => [a i, b i])).IsChain Γ.Adj := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      List.isChain_cons_cons]
    refine ⟨pairs i, ?_⟩
    cases l with
    | nil => simp
    | cons j l => exact List.isChain_cons_cons.mpr ⟨steps.rel, ih steps.of_cons⟩

theorem path_of_pairs {V : Type} [DecidableEq V] {Γ : SimpleGraph V}
    (a b : ℕ → V) (n : ℕ)
    (pairs : ∀ i, Γ.Adj (a i) (b i))
    (steps : ∀ i, i+1 < n → Γ.Adj (b i) (a (i+1)))
    (ha : Function.Injective (fun i : Fin n => a i))
    (hb : Function.Injective (fun i : Fin n => b i))
    (disj : ∀ i j, a i ≠ b j)
    (all : ∀ v, ∃ i : Fin n, v = a i ∨ v = b i) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let f := fun i : ℕ => [a i, b i]
  let l := (List.range n).flatMap f
  have span (v : V) : v ∈ l := by
    obtain ⟨i, hv⟩ := all v
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr i.isLt, by simpa [f] using hv⟩
  refine path_of_order l (List.ne_nil_of_mem (span (a 0))) ?_ ?_ span
  · apply pair_chain a b pairs
    exact (List.isChain_range _ n).mpr fun i hi => steps i (by omega)
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [f, disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ha' : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (ha (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have hb' : b i ≠ b j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (hb (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    apply List.disjoint_left.mpr
    intro x hx
    change x ∈ [a i,b i] at hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      simp [f, ha', disj]
    · have he := List.mem_singleton.mp hx
      subst x
      simp [f, hb', (disj j i).symm]

variable {G : Type} [Group G] {S : Set G}



open Classical in
theorem path_of_rungs (s t : S) (hne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (n : ℕ) (f : ℕ → G)
    (hs : Function.Bijective (fun i : Fin n => (fun (u : S) (z : G) => (Quotient.mk _ z : Cycles (u : G))) s (f i)))
    (ht : Function.Bijective (fun i : Fin n => (fun (u : S) (z : G) => (Quotient.mk _ z : Cycles (u : G))) t (f i)))
    (link : ∀ i, i+1 < n → (gGraph G S).Adj ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t (f i)) ((fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s (f (i+1)))) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_pairs (fun i => (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s (f i)) (fun i => (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) t (f i)) n
    (fun i => adj_point _ _ _ hne) link
  · exact fun _ _ h => hs.1 (sigma_mk_injective (β := fun u : S => Cycles (u : G)) h)
  · exact fun _ _ h => ht.1 (sigma_mk_injective (β := fun u : S => Cycles (u : G)) h)
  · exact fun _ _ h => hne (congrArg Sigma.fst h)
  · rintro ⟨u,c⟩
    rcases all u with h|h <;> subst u
    · obtain ⟨i, h⟩ := hs.2 c
      exact ⟨i, Or.inl (congrArg (fun c => (⟨s,c⟩ : Vertex G S)) h.symm)⟩
    · obtain ⟨i, h⟩ := ht.2 c
      exact ⟨i, Or.inr (congrArg (fun c => (⟨t,c⟩ : Vertex G S)) h.symm)⟩

end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Pointwise Classical
namespace Gillibert.Two

private theorem orbit_injective {V : Type} [Finite V] {f : ℕ → V}
    (surj : Function.Surjective f)
    (step : ∀ i j k, f i = f j → f (i+k) = f (j+k))
    {i j : ℕ} (hij : i < j) (hj : j < Nat.card V) : f i ≠ f j := by
  intro h
  have aux (m : ℕ) : ∃ k : Fin j, f k = f m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < j
      · exact ⟨⟨m,hm⟩,rfl⟩
      · obtain ⟨k,hk⟩ := ih (i + (m - j)) (by omega)
        exact ⟨k,hk.trans (by simpa [Nat.add_sub_of_le (Nat.le_of_not_lt hm)] using step i j (m-j) h)⟩
  let _ := Fintype.ofFinite V
  have le : Fintype.card V ≤ Fintype.card (Fin j) := by
    apply Fintype.card_le_of_surjective (fun k : Fin j => f k)
    intro v
    obtain ⟨m, rfl⟩ := surj v
    exact aux m
  rw [Fintype.card_fin] at le
  exact hj.not_ge (by rwa [Nat.card_eq_fintype_card])

theorem orbit_bijective {V : Type} [Finite V] (f : ℕ → V)
    (surj : Function.Surjective f)
    (step : ∀ i j k, f i = f j → f (i+k) = f (j+k))
    {n : ℕ} (card : n = Nat.card V) :
    Function.Bijective (fun i : Fin n => f i) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,(Nat.card_fin n).trans card⟩
  intro i j h
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (orbit_injective surj step hij (j.isLt.trans_eq card) h).elim
  · exact Fin.ext hij
  · exact (orbit_injective surj step hij (i.isLt.trans_eq card) h.symm).elim

variable {G : Type} [Group G] {S : Set G}

theorem rung_bijective [Finite G] (s : S) (h : G)
    (cover : ∀ x : G, ∃ i : ℕ, (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s (h^i) = (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) s x)
    {n : ℕ} (card : n = Nat.card (Cycles (s : G))) :
    Function.Bijective (fun i : Fin n => (fun (u : S) (z : G) => (Quotient.mk _ z : Cycles (u : G))) s (h^i.val)) := by
  apply orbit_bijective (fun i : ℕ => (fun (u : S) (z : G) => (Quotient.mk _ z : Cycles (u : G))) s (h^i)) _ _ card
  · intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,sigma_mk_injective (β := fun u : S => Cycles (u : G)) hi⟩
  · intro i j k hij
    change Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers (s : G))) (h^i) =
      Quotient.mk _ (h^j) at hij
    change Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers (s : G))) (h^(i+k)) =
      Quotient.mk _ (h^(j+k))
    rw [Quotient.eq, QuotientGroup.rightRel_apply, pow_add, pow_add, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel_right]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact hij)

theorem path_of_cyclic [Finite G] (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (hne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (h : G) (step : h ∈ (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G))
    (cover : ∀ u : S, ∀ x : G, ∃ i : ℕ, (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) u (h^i) = (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) u x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_rungs s t hne all (Nat.card (Cycles (s : G))) (fun i => h ^ i)
    (rung_bijective s h (cover s) rfl)
    (rung_bijective t h (cover t) (General.equal_classes vt s t))
  intro i _
  exact (Core.adj_iff_product _ _ _ _).mpr ⟨hne.symm,
    by rwa [pow_succ', mul_inv_cancel_right]⟩


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1

/-- An Euler trail construction when the tags outnumber the points per coset by at least two to one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    S.Nonempty → 1 ∉ S → (gGraph G S).Connected →
    (∀ s : S, 2 * orderOf (s : G) ≤ Nat.card S) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Paths from a common abelian complement or a normal series generated by tag stabilizers. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) [Nontrivial S],
    (gGraph G S).Connected →
    ((∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ s : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (s : G)) ∨
     (∃ (n : ℕ) (D : ℕ → Subgroup G), D 0 = ⊤ ∧ D n = ⊥ ∧
      ∀ i < n, D (i+1) ≤ D i ∧ ⁅D i,D i⁆ ≤ D (i+1) ∧
        D i = Subgroup.normalClosure {z : G | z ∈ D i ∧ ∃ a : S, z ∈ Subgroup.zpowers (a:G)} ∧
        ∀ s t : S, Nat.card ↥(D i ⊓ Subgroup.zpowers (s:G)) =
          Nat.card ↥(D i ⊓ Subgroup.zpowers (t:G)))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- The outstanding two-layer case. The cyclic subgroups do not permute
and there is no alternating orbit through all the cosets. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (s t : S),
    s ≠ t → (∀ a : S, a = s ∨ a = t) →
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Subgroup.closure S = ⊤ → 2 < orderOf (s : G) →
    orderOf (s : G) = orderOf (t : G) →
    (∀ v, 3 ≤ ((gGraph G S).neighborSet v).ncard) →
    (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) ≠
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) →
    (¬ ∃ h ∈ (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G),
      ∀ u : S, ∀ x : G, ∃ i : ℕ, x * (h^i)⁻¹ ∈ Subgroup.zpowers (u : G)) →
    (¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ s : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (s : G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Sparse systems with three or more layers of equal-sized cyclic subgroups. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    3 ≤ Nat.card S → Nat.card S < 2 * r →
    (∀ s : S, orderOf (s : G) = r) → Subgroup.closure S = ⊤ →
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ v, 3 ≤ ((gGraph G S).neighborSet v).ncard) →
    (¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ s : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (s : G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_gillibert_ggraph_lovasz.main := by
  intro many blocks two more G grp fin S hs hc vt
  rcases subsingleton_or_nontrivial S with sub|nt
  · have := single_tag hc
    let u := (fun (u : S) (z : G) => (⟨u, Quotient.mk _ z⟩ : Vertex G S)) (⟨hs.choose,hs.choose_spec⟩ : S) (1 : G)
    refine ⟨u,u,.nil,?_⟩
    intro w
    rw [Subsingleton.elim w u]
    simp
  have := finite_vertex (S := S)
  obtain ⟨s,t,ne⟩ := nt.exists_pair_ne
  have gen := Core.generates hc
  by_cases low : ∃ v, ((gGraph G S).neighborSet v).ncard ≤ 2
  · obtain ⟨v,hv⟩ := low
    exact Two.path_of_low_vertex hc vt v hv
  push Not at low
  by_cases comp : ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)
  · exact blocks G S hc (.inl comp)
  by_cases tower : ∃ (n : ℕ) (D : ℕ → Subgroup G), D 0 = ⊤ ∧ D n = ⊥ ∧
      ∀ i < n, D (i+1) ≤ D i ∧ ⁅D i,D i⁆ ≤ D (i+1) ∧
        D i = Subgroup.normalClosure {z : G | z ∈ D i ∧ ∃ a : S, z ∈ Subgroup.zpowers (a:G)} ∧
        ∀ s t : S, Nat.card ↥(D i ⊓ Subgroup.zpowers (s:G)) =
          Nat.card ↥(D i ⊓ Subgroup.zpowers (t:G))
  · exact blocks G S hc (.inr tower)
  by_cases all : ∀ a : S, a = s ∨ a = t
  · by_cases small : orderOf (s : G) ≤ 2
    · exact Two.path_of_two_involutions hc vt s t all small
    by_cases perm : (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
        (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)
    · exact Core.path_of_two_permuting hc vt s t ne all perm.symm
    by_cases cyc : ∃ h ∈ (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G),
        ∀ u : S, ∀ x : G, ∃ i : ℕ, x * (h^i)⁻¹ ∈ Subgroup.zpowers (u : G)
    · obtain ⟨h,hh,cover⟩ := cyc
      apply Two.path_of_cyclic vt s t ne all h hh
      intro u x
      obtain ⟨i,hi⟩ := cover u x
      exact ⟨i,(point_eq _ _ _).mpr hi⟩
    exact two G S s t ne all hc vt gen (lt_of_not_ge small)
      (General.equal_orders vt s t) low perm cyc comp
  have k : 3 ≤ Nat.card S := by
    push Not at all
    obtain ⟨u,us,ut⟩ := all
    have := Set.ncard_le_card ({u,s,t} : Set S)
    simpa [Set.ncard_insert_of_notMem,us,ut,ne] using this
  have eq := fun u : S => General.equal_orders vt u s
  by_cases sparse : Nat.card S < 2 * orderOf (s : G)
  · exact more G S _ k sparse eq gen hc vt low comp
  have h1 : (1 : G) ∉ S := by
    intro h
    have same := General.equal_orders vt s (⟨1,h⟩ : S)
    have es : orderOf (s : G) = 1 := same.trans orderOf_one
    have et := (eq t).trans es
    exact ne (Subtype.ext ((orderOf_eq_one_iff.mp es).trans (orderOf_eq_one_iff.mp et).symm))
  exact many G S hs h1 hc fun u => by rw [eq u]; exact le_of_not_gt sparse

end OMA.R_gillibert_ggraph_lovasz_R1
end
