import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- Cyclic layers and p-group reductions inspired by Maghsoudi, Marušič, Miraftab,
https://arxiv.org/abs/2611.13415v1. -/
/- Directed Cayley circuits after D. Witte, JCTB 40 (1986), 107–112,
and D. Witte Morris https://arxiv.org/abs/1103.5293v3. -/
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_pt _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := pt_covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {C X : Set G} {H J : Subgroup G} {l w : List G}

/-- A list of representatives for distinct left cosets of H in X. -/
structure Rows (X : Set G) (H : Subgroup G) (l : List G) : Prop where
  separate : l.Pairwise (fun x y => x⁻¹*y ∉ H)
  inside : ∀ x ∈ l, x ∈ X
  cover : ∀ x ∈ X, ∃ y ∈ l, y⁻¹*x ∈ H

theorem Rows.nodup (r : Rows X H l) : l.Nodup := by
  apply r.separate.imp
  intro x y he e
  apply he
  simp [e]

theorem Rows.mem (r : Rows X ⊥ l) (x : G) : x ∈ l ↔ x ∈ X := by
  refine ⟨r.inside x,fun hx => ?_⟩
  obtain ⟨y,hy,h⟩ := r.cover x hx
  rwa [← inv_mul_eq_one.mp (Subgroup.mem_bot.mp h)]

/-- Concatenation of the translates of l by successive entries in w. -/
def repeatRows (l w : List G) : List G := w.flatMap (fun x => l.map (· * x))

theorem mem_repeatRows {x : G} :
    x ∈ repeatRows l w ↔ ∃ z ∈ w, ∃ y ∈ l, y*z = x := by
  simp [repeatRows]

theorem Rows.repeatRows (r : Rows X H l) (s : Rows (H : Set G) J w)
    (jk : J ≤ H) (stable : ∀ x ∈ X, ∀ h ∈ H, x*h ∈ X) :
    Rows X J (Two.repeatRows l w) where
  separate := by
    refine List.pairwise_flatMap.mpr ⟨?_,s.separate.imp_of_mem ?_⟩
    · intro z hz
      have zh : z ∈ H := s.inside _ hz
      apply List.pairwise_map.mpr
      refine r.separate.imp ?_
      intro x y h e
      apply h
      simpa [mul_assoc] using H.mul_mem (H.mul_mem zh (jk e)) (H.inv_mem zh)
    · intro a b ha hb h x hx y hy he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have ah : a ∈ H := s.inside _ ha
      have bh : b ∈ H := s.inside _ hb
      have e : u⁻¹*v ∈ H := by
        simpa [mul_assoc] using H.mul_mem (H.mul_mem ah (jk he)) (H.inv_mem bh)
      have eq : u = v := by
        let : Std.Symm (fun x y : G => x⁻¹*y ∉ H) :=
          ⟨fun _ _ h t => h (by simpa using H.inv_mem t)⟩
        by_contra ne
        exact r.separate.forall hu hv ne e
      subst v
      exact h (by simpa [mul_assoc] using he)
  inside := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := mem_repeatRows.mp hx
    exact stable y (r.inside y hy) z (s.inside z hz)
  cover := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := r.cover x hx
    obtain ⟨z,hz,hzy⟩ := s.cover _ hyx
    exact ⟨y*z,mem_repeatRows.mpr ⟨z,hz,y,hy,rfl⟩,by simpa [mul_assoc] using hzy⟩

theorem repeat_head {a u : G} (ha : l.head? = some a) (hu : w.head? = some u) :
    (repeatRows l w).head? = some (a*u) := by
  cases w with
  | nil => simp at hu
  | cons z zs =>
    simp at hu
    subst z
    rw [repeatRows,List.flatMap_cons,List.head?_append,List.head?_map,ha]
    rfl

theorem repeat_last {b v : G} (hb : l.getLast? = some b) (hv : w.getLast? = some v) :
    (repeatRows l w).getLast? = some (b*v) := by
  rw [← List.head?_reverse] at hv
  rw [repeatRows,List.getLast?_flatMap]
  cases h : w.reverse with
  | nil => simp [h] at hv
  | cons z zs =>
    simp [h] at hv
    subst z
    simp [hb]

theorem repeat_chain {R : G → G → Prop}
    (act : ∀ {x y}, R x y → ∀ z, R (x*z) (y*z))
    (chain : l.IsChain R) {a b : G} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (links : ∀ c ∈ C, R b (a*c)) (steps : w.IsChain (Core.Step C)) :
    (repeatRows l w).IsChain R := by
  induction w with
  | nil => simp [repeatRows]
  | cons x w ih =>
    change ((l.map (· * x)) ++ repeatRows l w).IsChain R
    apply List.isChain_append.mpr
    refine ⟨?_,ih steps.of_cons,?_⟩
    · rw [List.isChain_map]
      exact chain.imp (fun {_ _} h => act h x)
    intro p hp q hq
    cases w with
    | nil => simp [repeatRows] at hq
    | cons y w =>
      simp only [List.getLast?_map,hb,Option.map_some,Option.mem_def,Option.some.injEq] at hp
      have h := repeat_head ha (show (y::w).head? = some y from rfl)
      simp only [h,Option.mem_def,Option.some.injEq] at hq
      subst p q
      obtain ⟨c,hc,rfl⟩ := steps.rel
      rw [← mul_assoc]
      exact act (links c hc) x

theorem step_action {x y : G} (h : Core.Step C x y) (z : G) : Core.Step C (x*z) (y*z) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,hc,mul_assoc _ _ _⟩

theorem join_action {S : Set G} {s : S} {x y : G} (h : Core.CanJoin s x y) (z : G) :
    Core.CanJoin s (x*z) (y*z) := by
  obtain ⟨t,ne,e⟩ := h
  refine ⟨t,ne,(Core.adj_product _ _ _ _).mpr ⟨ne.symm,?_⟩⟩
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact ((Core.adj_product _ _ _ _).mp e).2

/-- A directed Cayley path in H can order the translates of a common seed. -/
theorem path_of_seed {S : Set G} [Finite S] [Nontrivial S]
    (s : S) (tr : Core.Transversal S X)
    (stable : ∀ x ∈ X, ∀ h ∈ H, x*h ∈ X) (r : Rows X H l)
    (chain : l.IsChain (Core.CanJoin s))
    {a b : G} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (links : ∀ c ∈ C, Core.CanJoin s b (a*c)) (path : Core.Lists C H) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨w,nd,ch,m⟩ := path
  have rw : Rows (H : Set G) ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (m x).mp,fun x hx => ⟨x,(m x).mpr hx,by simp⟩⟩
    intro x y ne eq
    exact ne (inv_mul_eq_one.mp (Subgroup.mem_bot.mp eq))
  have p := r.repeatRows rw bot_le stable
  exact Core.lift_blocks s tr _ p.nodup (repeat_chain join_action chain ha hb links ch) p.mem

end Gillibert.Two
end

section
open scoped Pointwise Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Set G} {K H J : Subgroup G} {l w : List G}

def CircuitAt (C : Set G) (K H : Subgroup G) (a : G) : Prop :=
  ∃ (l : List G) (b c : G), Rows K H l ∧ l.IsChain (Core.Step C) ∧
    l.head? = some a ∧ l.getLast? = some b ∧ c ∈ C ∧ a⁻¹*(c*b) ∈ H

def Circuit (C : Set G) (K H : Subgroup G) : Prop :=
  ∃ a, CircuitAt C K H a

theorem CircuitAt.lists {a : G} (p : CircuitAt C K ⊥ a) : Core.Lists C K := by
  obtain ⟨l,_,_,r,ch,_⟩ := p
  exact ⟨l,r.nodup,ch,r.mem⟩

theorem Circuit.lists (p : Circuit C K ⊥) : Core.Lists C K := by
  obtain ⟨a,ha⟩ := p
  exact ha.lists

theorem Circuit.mono {D : Set G} (p : Circuit C K H) (sub : C ⊆ D) : Circuit D K H := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  exact ⟨a,l,b,c,r,ch.imp (fun {_ _} ⟨x,hx,e⟩ => ⟨x,sub hx,e⟩),hd,tl,sub hc,h⟩

theorem separate_map {m : G} (hm : m ∈ H)
    (sep : l.Pairwise (fun x y => x⁻¹*y ∉ H)) :
    (l.map (· * m)).Pairwise (fun x y => x⁻¹*y ∉ H) := by
  refine List.pairwise_map.mpr (sep.imp ?_)
  intro x y he e
  apply he
  simpa [mul_assoc] using H.mul_mem (H.mul_mem hm e) (H.inv_mem hm)

theorem Rows.shift (r : Rows K H l) (hk : H ≤ K) {m : G} (hm : m ∈ H) :
    Rows K H (l.map (· * m)) where
  separate := separate_map hm r.separate
  inside := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact K.mul_mem (r.inside y hy) (hk hm)
  cover := by
    intro x hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    exact ⟨y*m,List.mem_map.mpr ⟨y,hy,rfl⟩,by simpa [mul_assoc] using H.mul_mem (H.inv_mem hm) h⟩

theorem CircuitAt.shift (hk : H ≤ K) {a m : G} (p : CircuitAt C K H a) (hm : m ∈ H) :
    CircuitAt C K H (a*m) := by
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ := p
  refine ⟨l.map (· * m),b*m,c,r.shift hk hm,?_,?_,?_,hc,?_⟩
  · rw [List.isChain_map]
    exact ch.imp (fun {_ _} e => step_action e m)
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl
  · simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hm) h) hm

theorem Rows.rotate (r : Rows K H (l ++ w)) (hk : H ≤ K) {m : G} (hm : m ∈ H) :
    Rows K H (w ++ l.map (· * m)) where
  separate := by
    obtain ⟨hl,hw,h⟩ := List.pairwise_append.mp r.separate
    refine List.pairwise_append.mpr ⟨hw,separate_map hm hl,?_⟩
    intro x hx y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    apply h z hz x hx
    simpa [mul_assoc] using H.inv_mem (H.mul_mem e (H.inv_mem hm))
  inside := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact r.inside x (List.mem_append_right _ hx)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact K.mul_mem (r.inside z (List.mem_append_left _ hz)) (hk hm)
  cover := by
    intro x hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    rcases List.mem_append.mp hy with hy|hy
    · exact ⟨y*m,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),
        by simpa [mul_assoc] using H.mul_mem (H.inv_mem hm) h⟩
    · exact ⟨y,List.mem_append_left _ hy,h⟩

/-- Cut a directed circuit of cosets at an arbitrary point. The prefix after
the cut must be translated by the original seam element. -/
theorem Circuit.start (p : Circuit C K H) (hk : H ≤ K) {x : G} (hx : x ∈ K) :
    CircuitAt C K H x := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  obtain ⟨y,hy,e⟩ := r.cover x hx
  suffices q : CircuitAt C K H y by simpa using q.shift hk e
  obtain ⟨u,v,rfl,_⟩ := List.eq_append_cons_of_mem hy
  by_cases hu : u = []
  · subst u
    simp at hd
    subst a
    exact ⟨_,b,c,r,ch,rfl,tl,hc,h⟩
  let m := a⁻¹*(c*b)
  let d := u.getLast hu
  have ud : u.getLast? = some d := List.getLast?_eq_some_getLast hu
  have ua : u.head? = some a := by
    rw [List.head?_append,List.head?_eq_some_head hu] at hd
    rw [List.head?_eq_some_head hu]
    exact hd
  have vb : (y::v).getLast? = some b := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil y v)] at tl
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y v)]
    exact tl
  obtain ⟨p,q,z⟩ := List.isChain_append.mp ch
  obtain ⟨f,hf,ef⟩ := z d ud y rfl
  refine ⟨(y::v) ++ u.map (· * m),d*m,f,r.rotate hk h,?_,?_,?_,hf,?_⟩
  · apply q.append
    · rw [List.isChain_map]
      exact p.imp (fun {_ _} e => step_action e m)
    · intro i hi j hj
      simp only [vb,List.head?_map,ua,Option.map_some,Option.mem_def,Option.some.injEq] at hi hj
      subst i j
      exact ⟨c,hc,mul_inv_cancel_left _ _⟩
  · rw [List.head?_append]; rfl
  · rw [List.getLast?_append,List.getLast?_map,ud]; rfl
  · rw [← mul_assoc f,← ef,inv_mul_cancel_left]
    exact h

end Gillibert.Two

namespace Gillibert.Two

variable {G : Type} [Group G] {C : Set G} {K H J : Subgroup G}

/-- A conjugate of the arc-forcing subgroup, with left multiplication as our arc convention. -/
def arc (C : Set G) (g : G) : Subgroup G :=
  Subgroup.closure {z | ∃ c ∈ C, ∃ d ∈ C, z = g*(c*d⁻¹)*g⁻¹}

theorem arc_mem {g c d : G} (hc : c ∈ C) (hd : d ∈ C) :
    g*(c*d⁻¹)*g⁻¹ ∈ arc C g :=
  Subgroup.subset_closure ⟨c,hc,d,hd,rfl⟩

theorem arc_le {g : G} :
    arc C g ≤ H ↔ ∀ c ∈ C, ∀ d ∈ C, g*(c*d⁻¹)*g⁻¹ ∈ H := by
  refine ⟨fun h _ hc _ hd => h (arc_mem hc hd),fun h => (Subgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨c,hc,d,hd,rfl⟩
  exact h c hc d hd

/-- All connected directed Cayley graphs on this section have a Hamilton circuit. -/
def EveryCircuit (K H : Subgroup G) : Prop :=
  ∀ C : Set G, C.Nonempty → C ⊆ K → K ≤ H ⊔ Subgroup.closure C → Circuit C K H

theorem Circuit.lift (p : Circuit C K H) (hk : H ≤ K) (jk : J ≤ H) {g : G} (hg : g ∈ K)
    (gen : H = J ⊔ arc C g) (solve : EveryCircuit H J) : Circuit C K J := by
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ := p.start hk (K.inv_mem hg)
  rw [inv_inv] at h
  let D := {x | ∃ d ∈ C, x = g*(d*b)}
  have dh : D ⊆ H := by
    rintro _ ⟨d,hdr,rfl⟩
    have le : arc C g ≤ H := gen ▸ le_sup_right
    have w := H.mul_mem (le (arc_mem hdr hc)) h
    simpa [mul_assoc] using w
  have gen' : H ≤ J ⊔ Subgroup.closure D := by
    rw [gen]
    apply sup_le_sup_left
    apply arc_le.mpr
    intro x hx y hy
    have e (u : G) (hu : u ∈ C) : g*(u*b) ∈ Subgroup.closure D :=
      Subgroup.subset_closure ⟨u,hu,rfl⟩
    simpa [mul_assoc] using (Subgroup.closure D).mul_mem (e x hx)
      ((Subgroup.closure D).inv_mem (e y hy))
  obtain ⟨u,w,v,z,s,sw,wh,wt,⟨d,hdr,rfl⟩,endw⟩ := solve D ⟨g*(c*b),c,hc,rfl⟩ dh gen'
  have links : ∀ t ∈ D, Core.Step C b (g⁻¹*t) := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,inv_mul_cancel_left _ _⟩
  refine ⟨g⁻¹*u,repeatRows l w,b*v,d,
    r.repeatRows s jk (fun _ hx _ hy => K.mul_mem hx (hk hy)),
    repeat_chain step_action ch hd tl links sw,repeat_head hd wh,repeat_last tl wt,hdr,?_⟩
  simpa [mul_assoc] using endw

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G V : Type} [Group G] [Group V] {K H : Subgroup G} {C : Set G}

theorem lift_chain (f : G →* V) {a : G} {w : List V}
    (p : (f a::w).IsChain (Core.Step (f '' C))) :
    ∃ l : List G, (a::l).IsChain (Core.Step C) ∧ l.map f = w := by
  induction w generalizing a with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y w ih =>
    obtain ⟨_,⟨c,hc,rfl⟩,e⟩ := p.rel
    rw [← map_mul] at e
    subst y
    obtain ⟨l,ch,m⟩ := ih p.of_cons
    exact ⟨c*a::l,List.isChain_cons_cons.mpr ⟨⟨c,hc,rfl⟩,ch⟩,by rw [List.map_cons,m]⟩

theorem Circuit.comap {f : G →* V}
    (p : Circuit (f '' C) ⊤ ⊥) (sur : Function.Surjective f) :
    Circuit C ⊤ f.ker := by
  obtain ⟨a,w,b,_,r,ch,hd,tl,⟨c,hc,rfl⟩,h⟩ := p
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := sur b
  cases w with
  | nil => simp at hd
  | cons z w =>
    simp at hd
    subst z
    obtain ⟨l,cl,m⟩ := lift_chain f ch
    let u := x::l
    let d := u.getLast (List.cons_ne_nil x l)
    have ud : u.getLast? = some d := List.getLast?_eq_some_getLast _
    have mapu : u.map f = f x::w := by rw [show u = x::l from rfl,List.map_cons,m]
    have fd : f d = f y := by
      rw [← mapu,List.getLast?_map,ud] at tl
      exact Option.some.inj tl
    refine ⟨x,u,d,c,?_,cl,rfl,ud,hc,?_⟩
    · have nd := r.nodup
      rw [← mapu] at nd
      refine ⟨?_,fun _ _ => Subgroup.mem_top _,?_⟩
      · change List.Pairwise (· ≠ ·) (u.map f) at nd
        refine (List.pairwise_map.mp nd).imp ?_
        intro a b ne e
        apply ne
        exact inv_mul_eq_one.mp (by simpa using MonoidHom.mem_ker.mp e)
      · intro a _
        have hm : f a ∈ u.map f := by
          rw [mapu,r.mem]
          exact Subgroup.mem_top _
        obtain ⟨b,hb,e⟩ := List.mem_map.mp hm
        exact ⟨b,hb,MonoidHom.mem_ker.mpr (by simp [e])⟩
    · apply MonoidHom.mem_ker.mpr
      simpa [fd] using Subgroup.mem_bot.mp h

theorem EveryCircuit.comap {f : G →* V}
    (p : EveryCircuit (⊤ : Subgroup V) ⊥) (sur : Function.Surjective f) :
    EveryCircuit ⊤ f.ker := by
  intro C ne _ gen
  apply Circuit.comap _ sur
  refine p _ (ne.image f) (fun _ _ => Subgroup.mem_top _) ?_
  rw [bot_sup_eq]
  let L := Subgroup.closure (f '' C)
  have le : f.ker ⊔ Subgroup.closure C ≤ L.comap f := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro x hx
      change f x ∈ L
      rw [MonoidHom.mem_ker.mp hx]
      exact L.one_mem
    · intro x hx
      exact Subgroup.subset_closure (show f x ∈ f '' C from ⟨x,hx,rfl⟩)
  intro x _
  obtain ⟨y,rfl⟩ := sur x
  exact le (gen (Subgroup.mem_top y))

theorem Circuit.subgroup {D : Set K} (p : Circuit D ⊤ (H.subgroupOf K))
    (sub : ∀ x ∈ D, (x:G) ∈ C) : Circuit C K H := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  refine ⟨a,l.map K.subtype,b,c,?_,?_,?_,?_,sub c hc,h⟩
  · refine ⟨List.pairwise_map.mpr r.separate,?_,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.2
    · intro x hx
      obtain ⟨y,hy,e⟩ := r.cover ⟨x,hx⟩ (Subgroup.mem_top _)
      exact ⟨y,List.mem_map.mpr ⟨y,hy,rfl⟩,e⟩
  · rw [List.isChain_map]
    refine ch.imp ?_
    rintro x y ⟨d,hdr,rfl⟩
    exact ⟨d,sub d hdr,rfl⟩
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

theorem EveryCircuit.subgroup (p : EveryCircuit ⊤ (H.subgroupOf K)) (hk : H ≤ K) :
    EveryCircuit K H := by
  intro C ne sub gen
  let D := K.subtype ⁻¹' C
  have ne' : D.Nonempty := by
    obtain ⟨c,hc⟩ := ne
    exact ⟨⟨c,sub hc⟩,hc⟩
  let U := H.subgroupOf K ⊔ Subgroup.closure D
  have ku : K ≤ U.map K.subtype := by
    refine gen.trans (sup_le ?_ ((Subgroup.closure_le _).mpr ?_))
    · intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,hk hx⟩,(show H.subgroupOf K ≤ U from le_sup_left) hx,rfl⟩
    · intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,sub hx⟩,(show Subgroup.closure D ≤ U from le_sup_right)
        (Subgroup.subset_closure hx),rfl⟩
  have ut : ⊤ ≤ U := by
    intro x _
    obtain ⟨y,hy,h⟩ := Subgroup.mem_map.mp (ku x.2)
    exact (show y = x from Subtype.ext h) ▸ hy
  exact (p D ne' (fun _ _ => Subgroup.mem_top _) ut).subgroup (fun _ hx => hx)

theorem EveryCircuit.section (hk : H ≤ K) [(H.subgroupOf K).Normal]
    (p : EveryCircuit (⊤ : Subgroup (K ⧸ H.subgroupOf K)) ⊥) :
    EveryCircuit K H := by
  have h := p.comap (QuotientGroup.mk'_surjective (H.subgroupOf K))
  rw [QuotientGroup.ker_mk'] at h
  exact h.subgroup hk

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {K H : Subgroup G} {C : Set G}

/-- A generator of a finite cyclic group spells out a directed circuit. -/
theorem circuit_of_generator [Finite G] {c : G} (hc : c ∈ C)
    (gen : ∀ x : G, x ∈ Subgroup.zpowers c) : Circuit C ⊤ ⊥ := by
  let n := orderOf c - 1
  have hn : n + 1 = orderOf c := Nat.sub_add_cancel (orderOf_pos c)
  let l := (List.range (n+1)).map (c ^ ·)
  refine ⟨1,l,c^n,c,?_,?_,?_,?_,hc,?_⟩
  · refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_),
      fun _ _ => Subgroup.mem_top _,?_⟩
    · intro i j hi hj lt e
      rw [List.mem_range,hn] at hi hj
      exact lt.ne (pow_injOn_Iio_orderOf (x := c) hi hj (inv_mul_eq_one.mp (Subgroup.mem_bot.mp e)))
    · intro x _
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (gen x))
      exact ⟨x,List.mem_map.mpr ⟨i,List.mem_range.mpr (hn.symm ▸ Finset.mem_range.mp hi),e⟩,
        by simp⟩
  · unfold l
    rw [List.isChain_map]
    exact (List.isChain_range _ _).mpr (fun i _ => ⟨c,hc,pow_succ' _ _⟩)
  · simp [l,List.head?_range]
  · simp [l,List.getLast?_range]
  · rw [← pow_succ',hn,pow_orderOf_eq_one]
    simp

theorem quotient_generated [H.Normal] (gen : ⊤ ≤ Subgroup.closure C) {c : G}
    (incl : ∀ x ∈ C, (QuotientGroup.mk' H) x ∈ Subgroup.zpowers ((QuotientGroup.mk' H) c)) :
    ∀ x : G ⧸ H, x ∈ Subgroup.zpowers ((QuotientGroup.mk' H) c) := by
  let f := QuotientGroup.mk' H
  have le : Subgroup.closure C ≤ (Subgroup.zpowers (f c)).comap f :=
    (Subgroup.closure_le _).mpr (fun x hx => incl x hx)
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
  exact le (gen (Subgroup.mem_top y))

/-- If every arc has the same image, the quotient is cyclic. -/
theorem circuit_normal [Finite G] [H.Normal] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C) (le : arc C 1 ≤ H) : Circuit C ⊤ H := by
  obtain ⟨c,hc⟩ := ne
  let f := QuotientGroup.mk' H
  have incl (x : G) (hx : x ∈ C) : f x ∈ Subgroup.zpowers (f c) := by
    have d : x*c⁻¹ ∈ H := by simpa using arc_le.mp le x hx c hc
    have e : f x = f c := mul_inv_eq_one.mp (by rw [← map_inv,← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr d)
    rw [e]
    exact Subgroup.mem_zpowers _
  have p := circuit_of_generator (C := f '' C) (show f c ∈ f '' C from ⟨c,hc,rfl⟩)
    (quotient_generated gen incl)
  have q := p.comap (QuotientGroup.mk'_surjective H)
  rwa [QuotientGroup.ker_mk'] at q

variable {p : ℕ} [Fact p.Prime] [Finite G]

theorem indicator_hom (gp : IsPGroup p G) (gen : ⊤ ≤ Subgroup.closure C)
    (c : G) (essential : Subgroup.closure (C \ {c}) ≠ ⊤) :
    ∃ f : G →* Multiplicative (ZMod p),
      f c = Multiplicative.ofAdd 1 ∧ ∀ x ∈ C, x ≠ c → f x = 1 := by
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left essential
  have : Group.IsNilpotent G := gp.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  let q := QuotientGroup.mk' M
  have others (x : G) (hx : x ∈ C) (ne : x ≠ c) : x ∈ M :=
    le (Subgroup.subset_closure (show x ∈ C \ {c} from ⟨hx,ne⟩))
  have outside : c ∉ M := by
    intro inside
    apply co.1
    apply top_unique
    refine gen.trans ((Subgroup.closure_le _).mpr ?_)
    intro x hx
    by_cases ne : x = c
    · exact ne.symm ▸ inside
    · exact others x hx ne
  have non : q c ≠ 1 := fun e => outside ((QuotientGroup.eq_one_iff _).mp e)
  have oth (x : G) (hx : x ∈ C) (ne : x ≠ c) : q x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (others x hx ne)
  have all : ∀ x : G ⧸ M, x ∈ Subgroup.zpowers (q c) := by
    apply quotient_generated gen
    intro x hx
    by_cases h : x = c
    · subst x
      exact Subgroup.mem_zpowers _
    · change q x ∈ Subgroup.zpowers (q c)
      rw [oth x hx h]
      exact Subgroup.one_mem _
  have dvd : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf (q c) := by
    change addOrderOf (1 : ZMod p) ∣ orderOf (q c)
    rw [ZMod.addOrderOf_one]
    exact (gp.to_quotient M).dvd_orderOf non
  let f := monoidHomOfForallMemZpowers all dvd
  exact ⟨f.comp q,monoidHomOfForallMemZpowers_apply_gen all dvd,
    fun x hx ne => by simp [oth x hx ne]⟩

/-- A minimal generating family of a p-group admits a common nontrivial image
in a cyclic group of order p. In particular its arc subgroup is proper. -/
theorem proper_arc (gp : IsPGroup p G) (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (ess : ∀ c ∈ C, Subgroup.closure (C \ {c}) ≠ ⊤) :
    arc C 1 < ⊤ := by
  let _ := Fintype.ofFinite C
  have h (c : C) := indicator_hom gp gen c (ess c c.2)
  choose f fc fo using h
  let g := ∏ c : C, f c
  have hg (x : G) (hx : x ∈ C) : g x = Multiplicative.ofAdd 1 := by
    unfold g
    rw [MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem (⟨x,hx⟩ : C) (Finset.mem_univ _)]
    · exact fc ⟨x,hx⟩
    · intro y _ hne
      exact fo y x hx (fun e => hne (Subtype.ext e.symm))
  have le : arc C 1 ≤ g.ker := by
    refine arc_le.mpr ?_
    intro x hx y hy
    apply MonoidHom.mem_ker.mpr
    simp [hg x hx,hg y hy]
  refine lt_top_iff_ne_top.mpr ?_
  intro htop
  obtain ⟨c,hc⟩ := ne
  have h1 := MonoidHom.mem_ker.mp (le (show c ∈ arc C 1 from htop ▸ Subgroup.mem_top c))
  have bad : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective ((hg c hc).symm.trans h1)
  exact one_ne_zero bad

end Gillibert.Two
end

section
/-!
The lifting argument follows D. Witte Morris, "2-generated Cayley digraphs on
nilpotent groups have hamiltonian paths", arXiv:1103.5293v3, Lemmas 2.3 and
2.5 and Proposition 3.1. Our cycles multiply on the left. To obtain the
prime-power step we choose a Sylow subgroup inside the larger normalizer.
-/

open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K H : Subgroup G} {C : Set G}

theorem sylow_outside (strict : H < K) :
    ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G) (x : G), x ∈ P ∧ x ∈ K ∧ x ∉ H := by
  have ne : (H.subgroupOf K).index ≠ 1 :=
    fun e => strict.not_ge (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp e))
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p K := Classical.choice inferInstance
  have bad : ¬ (Q : Subgroup K) ≤ H.subgroupOf K :=
    fun le => Q.not_dvd_index (dvd.trans (Subgroup.index_dvd_of_le le))
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp bad
  obtain ⟨P,hP⟩ := (Q.isPGroup'.map K.subtype).exists_le_sylow
  exact ⟨p,hp,P,x,hP (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩),x.2,he⟩

omit [Finite G] in
theorem section_pgroup {p : ℕ} {P : Subgroup G} [P.Normal] (gp : IsPGroup p P)
    (hk : H ≤ K) [(H.subgroupOf K).Normal] (le : K ≤ H ⊔ P) :
    IsPGroup p (K ⧸ H.subgroupOf K) := by
  let f := QuotientGroup.mk' (H.subgroupOf K)
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf K) x
  obtain ⟨h,hh,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp (le y.2)
  have zk : z ∈ K := (K.mul_mem_cancel_left (hk hh)).mp (by rw [e]; exact y.2)
  let t : K := ⟨z,zk⟩
  let u : K := ⟨h,hk hh⟩
  have m : y = u*t := Subtype.ext e.symm
  have fu : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hh
  obtain ⟨n,hn⟩ := gp ⟨z,hz⟩
  have ht : t^(p^n) = 1 := Subtype.ext (congrArg P.subtype hn)
  refine ⟨n,?_⟩
  change f y ^ (p^n) = 1
  rw [m,map_mul,fu,one_mul,← map_pow,ht,map_one]

/-- Every generator of H can be taken from an arc subgroup contained in H. -/
def FromArcs (C : Set G) (H : Subgroup G) : Prop :=
  ∀ L : Subgroup G, (∀ g : G, arc C g ≤ H → arc C g ≤ L) → H ≤ L

omit [Finite G] in
theorem FromArcs.sup (h : FromArcs C H) (g : G) : FromArcs C (H ⊔ arc C g) := by
  intro L hL
  exact sup_le (h L (fun x hx => hL x (hx.trans le_sup_left))) (hL g le_sup_right)

theorem FromArcs.outside (h : FromArcs C H) {x : G}
    (outside : x ∉ Subgroup.normalizer (H : Set G)) :
    ∃ g : G, arc C g ≤ H ∧ ¬ arc C (x*g) ≤ H := by
  by_contra! hbad
  have le : H ≤ H.comap (MulAut.conj x).toMonoidHom := by
    refine h _ (fun g hg => arc_le.mpr ?_)
    intro c hc d hd
    change x * (g*(c*d⁻¹)*g⁻¹) * x⁻¹ ∈ H
    simpa [mul_assoc] using arc_le.mp (hbad g hg) c hc d hd
  let f : H → H := fun y => ⟨x*y*x⁻¹,le y.2⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))
  apply outside
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  refine ⟨fun hy => le hy,fun hy => ?_⟩
  obtain ⟨z,e⟩ := Finite.surjective_of_injective inj ⟨_,hy⟩
  have zy : (z:G) = y := mul_left_cancel (mul_right_cancel (congrArg Subtype.val e))
  exact zy ▸ z.2

theorem FromArcs.extend [Group.IsNilpotent G] (h : FromArcs C H) (hn : ¬H.Normal) :
    ∃ (g : G) (K : Subgroup G), H < K ∧ K = H ⊔ arc C g ∧
      ∃ (_ : (H.subgroupOf K).Normal) (p : ℕ), p.Prime ∧ IsPGroup p (K ⧸ H.subgroupOf K) := by
  let N := Subgroup.normalizer (H : Set G)
  have n : N < ⊤ := lt_top_iff_ne_top.mpr (fun e => hn (Subgroup.normalizer_eq_top_iff.mp e))
  obtain ⟨p,hp,P,x,hx,hnn,out⟩ :=
    sylow_outside (Group.normalizerCondition_of_isNilpotent N n)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,bad⟩ := h.outside out
  let K := H ⊔ arc C (x*g)
  have hk : H < K := lt_of_le_of_ne le_sup_left (fun e => bad (e.symm ▸ le_sup_right))
  have kn : K ≤ N := by
    refine sup_le Subgroup.le_normalizer (arc_le.mpr ?_)
    intro c hc d hd
    have mem : g*(c*d⁻¹)*g⁻¹ ∈ N := Subgroup.le_normalizer (arc_le.mp hg c hc d hd)
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hnn _).mp mem
  have norm : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer kn
  refine ⟨x*g,K,hk,rfl,norm,p,hp,section_pgroup P.isPGroup' hk.le ?_⟩
  let U := H ⊔ (P : Subgroup G)
  have pu : (P : Subgroup G) ≤ U := le_sup_right
  have hu : H ≤ U := le_sup_left
  refine sup_le hu (arc_le.mpr ?_)
  intro c hc d hd
  have u := U.mul_mem (U.mul_mem (pu hx) (hu (arc_le.mp hg c hc d hd))) (U.inv_mem (pu hx))
  simpa [mul_assoc] using u

theorem section_card_lt (hk : H ≤ K) (ne : H ≠ ⊥) :
    Nat.card (K ⧸ H.subgroupOf K) < Nat.card G := by
  have pos : 1 < Nat.card (H.subgroupOf K) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv]
    have lt := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr (bot_lt_iff_ne_bot.mpr ne))
    simpa [← Nat.card_coe_set_eq] using lt
  have bound : Nat.card K ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card
  apply lt_of_lt_of_le _ bound
  rw [← Subgroup.index_eq_card,← (H.subgroupOf K).card_mul_index]
  exact lt_mul_of_one_lt_left (by rw [Subgroup.index_eq_card]; exact Nat.card_pos) pos

end Gillibert.Two
end

section
/-!
Directed Hamilton circuits in p-groups, after D. Witte, JCTB 40 (1986),
107–112, via D. Witte Morris, arXiv:1103.5293v3, Proposition 3.1 and Remark.
-/

open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K H : Subgroup G} {C : Set G}

def SmallPGroups (n : ℕ) : Prop :=
  ∀ (V : Type) [Group V] [Finite V], Nat.card V < n →
    ∀ p : ℕ, p.Prime → IsPGroup p V → EveryCircuit (⊤ : Subgroup V) ⊥

theorem circuit_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C) (ind : SmallPGroups (Nat.card G)) :
    Circuit C ⊤ (arc C 1) := by
  by_contra fail
  let Bad := fun H : Subgroup G => arc C 1 ≤ H ∧ FromArcs C H ∧ ¬ Circuit C ⊤ H
  have b : Bad (arc C 1) := ⟨le_rfl,fun _ h => h 1 le_rfl,fail⟩
  obtain ⟨H,_,⟨le,fr,f⟩,max⟩ := Finite.exists_le_maximal (p := Bad) b
  have nn : ¬ H.Normal := fun _ => f (circuit_normal ne gen le)
  obtain ⟨g,K,lt,e,norm,p,hp,gp⟩ := fr.extend nn
  have cyc : Circuit C ⊤ K := by
    by_contra bad
    exact lt.not_ge (max (y := K) ⟨le.trans lt.le,e.symm ▸ fr.sup g,bad⟩ lt.le)
  have nb : H ≠ ⊥ := fun h => nn (h.symm ▸ Subgroup.normal_bot)
  have small := section_card_lt lt.le nb
  exact f (cyc.lift le_top lt.le (Subgroup.mem_top g) e
    (EveryCircuit.section lt.le (ind _ small p hp gp)))

theorem p_circuit_step {p : ℕ} (hp : p.Prime) (gp : IsPGroup p G)
    (ind : SmallPGroups (Nat.card G)) : EveryCircuit (⊤ : Subgroup G) ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := gp.isNilpotent
  intro C ne _ gen
  rw [bot_sup_eq] at gen
  rcases subsingleton_or_nontrivial G with sub|non
  · obtain ⟨c,hc⟩ := ne
    exact circuit_of_generator hc (fun x => by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _)
  let family := {D : Set G | D ⊆ C ∧ ⊤ ≤ Subgroup.closure D}
  obtain ⟨D,⟨dc,dg⟩,min⟩ := (Set.toFinite family).exists_minimal
    (show family.Nonempty from ⟨C,Set.Subset.rfl,gen⟩)
  have dn : D.Nonempty := by
    by_contra! h
    rw [h,Subgroup.closure_empty] at dg
    exact top_ne_bot (le_antisymm dg bot_le)
  have ess (d : G) (hd : d ∈ D) : Subgroup.closure (D \ {d}) ≠ ⊤ := by
    intro e
    have le := min (y := D \ {d}) ⟨Set.sdiff_subset.trans dc,e.ge⟩ Set.sdiff_subset
    exact (le hd).2 rfl
  have strict := proper_arc gp dn dg ess
  have lt : Nat.card (arc D 1) < Nat.card G := by
    have h := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr strict)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at h
    exact lt_of_lt_of_eq (show Nat.card (arc D 1) < Nat.card (⊤ : Subgroup G) from h) Subgroup.card_top
  have all : EveryCircuit (arc D 1) ⊥ := by
    have t := ind _ lt p hp (gp.to_subgroup (arc D 1))
    have e : (⊥ : Subgroup G).subgroupOf (arc D 1) = ⊥ :=
      Subgroup.subgroupOf_eq_bot.mpr disjoint_bot_left
    exact EveryCircuit.subgroup (by rw [e]; exact t) bot_le
  have path := circuit_arc dn dg ind
  exact (path.lift le_top bot_le (Subgroup.mem_top 1) (bot_sup_eq _).symm all).mono dc

theorem smaller_p_circuits (n : ℕ) : SmallPGroups n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ lt p hp gp
    exact p_circuit_step hp gp (ih _ lt)

/-- Every nonempty generating set of a finite p-group gives a directed tour. -/
theorem p_circuits {p : ℕ} (hp : p.Prime) (gp : IsPGroup p G) :
    EveryCircuit (⊤ : Subgroup G) ⊥ :=
  p_circuit_step hp gp (smaller_p_circuits _)


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G}

theorem p_subgroup_circuits {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) :
    EveryCircuit K ⊥ := by
  have e : (⊥ : Subgroup G).subgroupOf K = ⊥ :=
    Subgroup.subgroupOf_eq_bot.mpr disjoint_bot_left
  exact EveryCircuit.subgroup (by rw [e]; exact p_circuits hp gp) bot_le

theorem path_of_p_transversal [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Core.Transversal S K) (s : S)
    {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let C := Core.moves s K
  obtain ⟨t,nt⟩ := exists_ne s
  have ne : C.Nonempty :=
    ⟨1,K.one_mem,t,nt.symm,1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩
  have sub : C ⊆ K := fun _ h => h.1
  have gen : K ≤ ⊥ ⊔ Subgroup.closure C := by
    rw [bot_sup_eq]
    exact Core.moves_generate hc tr s _ ((Subgroup.closure_le _).mpr sub) Subgroup.subset_closure
  obtain ⟨l,nd,ch,m⟩ := (p_subgroup_circuits hp gp C ne sub gen).lists
  exact Core.lift_blocks s tr l nd (ch.imp (fun {_ _} e => Core.move_joins _ e)) m

theorem transversal_of_card
    (card : ∀ s : S, Nat.card K = Nat.card (Cycles (s:G)))
    (disj : ∀ s : S, Disjoint K (Subgroup.zpowers (s:G))) :
    Core.Transversal S K := by
  have uniq (s : S) {x y : G} (hx : x ∈ K) (hy : y ∈ K)
      (e : point s x = point s y) : x = y := by
    have d : y*x⁻¹ ∈ K ⊓ Subgroup.zpowers (s:G) :=
      ⟨K.mul_mem hy (K.inv_mem hx),(pt_eq s _ _).mp e⟩
    rw [disjoint_iff.mp (disj s),Subgroup.mem_bot] at d
    exact (mul_inv_eq_one.mp d).symm
  refine ⟨?_,uniq⟩
  intro s x
  let f : K → Cycles (s:G) := fun y => Quotient.mk _ y.1
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (uniq s a.2 b.2 (congrArg (fun z => (⟨s,z⟩ : Vertex G S)) e))
  obtain ⟨a,ha⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,card s⟩).2 (Quotient.mk _ x)
  exact ⟨a,a.2,congrArg (fun z => (⟨s,z⟩ : Vertex G S)) ha⟩

/-- Prime-power size of each layer suffices when it is coprime to the tag order. -/
theorem path_of_prime_power_classes [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S)) (s : S)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n)
    (cop : ¬ p ∣ orderOf (s:G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have dvd : p^n ∣ Nat.card G := by
    rw [← General.classes_mul_order (s:G),card]
    exact dvd_mul_right _ _
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime p dvd
  refine path_of_p_transversal hc (transversal_of_card ?_ ?_) s hp (IsPGroup.of_card hK)
  · intro t
    rw [hK,← General.equal_classes vt s t,card]
  · intro t
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hK,Nat.card_zpowers,← General.equal_orders vt s t]
    exact (hp.coprime_iff_not_dvd.mpr cop).pow_left _


end Gillibert.Two
end

section
/-! # A path reserving a transition for each point

Marking a step with a group element certifies that both endpoints lie in
that point clique. Further vertices through a marked point can be inserted
without losing any of the marks. A single such path covering all marks
therefore suffices.
-/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

abbrev Row (S : Set G) := Vertex G S × Option G

def Link (a b : Row S) : Prop :=
  (gGraph G S).Adj a.1 b.1 ∧ ∀ z, a.2 = some z →
    point a.1.1 z = a.1 ∧ point b.1.1 z = b.1

def Last (l : List (Row S)) : Prop := ∀ a, l.getLast? = some a → a.2 = none

def Mark (l : List (Row S)) (x : G) : Prop := ∃ a ∈ l, a.2 = some x

theorem Last.tail {a : Row S} {l : List (Row S)} (h : Last (a::l)) : Last l := by
  intro b e
  apply h
  cases l
  · simp at e
  simpa using e

theorem Last.add {a : Row S} {l : List (Row S)} (ne : l ≠ []) (h : Last l) :
    Last (a::l) := by
  intro b e
  apply h
  cases l
  · contradiction
  simpa using e

theorem Mark.cons {a : Row S} {l : List (Row S)} {x : G} (h : Mark l x) :
    Mark (a::l) x := by
  obtain ⟨b,hb,e⟩ := h
  exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

theorem mark_cons {a : Row S} {l : List (Row S)} {x : G} :
    Mark (a::l) x ↔ a.2 = some x ∨ Mark l x := by
  simp [Mark]

theorem through {u v : Vertex G S} {z : G} (hu : point u.1 z = u)
    (hv : point v.1 z = v) (ne : u ≠ v) : (gGraph G S).Adj u v := by
  have tag : u.1 ≠ v.1 := fun e => ne (hu.symm.trans (by rw [e,hv]))
  exact hu ▸ hv ▸ adj_pt _ _ z tag

theorem extend (l : List (Row S)) (nd : (l.map Prod.fst).Nodup) (chain : l.IsChain Link)
    (last : Last l) {z : G} (mark : Mark l z)
    (v : Vertex G S) (hv : point v.1 z = v) (out : v ∉ l.map Prod.fst) :
    ∃ r : List (Row S), (r.map Prod.fst).Nodup ∧ r.IsChain Link ∧ Last r ∧
      (∀ w, w ∈ r.map Prod.fst ↔ w = v ∨ w ∈ l.map Prod.fst) ∧
      (∀ x, Mark l x → Mark r x) ∧ r.head? = l.head? := by
  induction l with
  | nil => simp [Mark] at mark
  | cons a l ih =>
    rw [List.map_cons,List.mem_cons,not_or] at out
    rw [List.map_cons,List.nodup_cons] at nd
    rcases mark_cons.mp mark with label|later
    · cases l with
      | nil =>
        have e := last a rfl
        simp [e] at label
      | cons b l =>
        let c : Row S := (v,some z)
        obtain ⟨ha,hb⟩ := chain.rel.2 z label
        have va : v ≠ a.1 := out.1
        have vb : v ≠ b.1 := fun e => out.2 (by simp [e])
        refine ⟨a::c::b::l,?_,?_,last.tail.add (by simp) |>.add (by simp),?_,?_,rfl⟩
        · rw [List.map_cons,List.map_cons,List.nodup_cons,List.nodup_cons]
          exact ⟨fun h => (List.mem_cons.mp h).elim va.symm nd.1,out.2,nd.2⟩
        · refine List.isChain_cons_cons.mpr ⟨⟨through ha hv va.symm,?_⟩,
            List.isChain_cons_cons.mpr ⟨⟨through hv hb vb,?_⟩,chain.of_cons⟩⟩
          · intro u e
            rw [Option.some.inj (e.symm.trans label)]
            exact ⟨ha,hv⟩
          intro u e
          rw [← Option.some.inj (show some z = some u from e)]
          exact ⟨hv,hb⟩
        · intro w
          simp only [List.map_cons,List.mem_cons,c]
          tauto
        intro x m
        exact mark_cons.mpr ((mark_cons.mp m).imp_right Mark.cons)
    obtain ⟨r,n,c,f,m,p,h⟩ := ih nd.2 chain.of_cons last.tail later out.2
    have ne : r ≠ [] := by
      intro e
      have := (m v).mpr (Or.inl rfl)
      simp [e] at this
    refine ⟨a::r,?_,?_,f.add ne,?_,?_,rfl⟩
    · rw [List.map_cons,List.nodup_cons,m]
      exact ⟨not_or.mpr ⟨Ne.symm out.1,nd.1⟩,n⟩
    · rw [List.isChain_cons]
      rw [List.isChain_cons] at chain
      rw [h];exact ⟨chain.1,c⟩
    · intro w
      rw [List.map_cons,List.map_cons,List.mem_cons,m,List.mem_cons]
      tauto
    intro x h
    exact mark_cons.mpr ((mark_cons.mp h).imp_right (p x))

theorem finish_touch [Finite G] [Nonempty S] (l : List (Row S)) (nd : (l.map Prod.fst).Nodup)
    (chain : l.IsChain Link) (last : Last l) (all : ∀ v : Vertex G S, ∃ x, Mark l x ∧ point v.1 x = v) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let Good := fun M : Set (Vertex G S) => ∃ r : List (Row S), (r.map Prod.fst).Nodup ∧
    r.IsChain Link ∧ Last r ∧ (∀ v : Vertex G S, ∃ x, Mark r x ∧ point v.1 x = v) ∧ (∀ v, v ∈ M ↔ v ∈ r.map Prod.fst)
  have init : Good {v | v ∈ l.map Prod.fst} := ⟨l,nd,chain,last,all,fun _ => Iff.rfl⟩
  let _ := finite_vertex (S := S)
  obtain ⟨M,_,⟨r,n,c,f,a,m⟩,max⟩ := Finite.exists_le_maximal (p := Good) init
  refine path_of_order (r.map Prod.fst) ?_ ?_ n ?_
  · obtain ⟨_,⟨b,hb,_⟩,_⟩ := a (point (Classical.arbitrary S) 1)
    exact fun h => List.not_mem_nil (h ▸ List.mem_map_of_mem hb : b.1 ∈ ([] : List (Vertex G S)))
  · rw [List.isChain_map]
    exact c.imp (fun {_ _} h => h.1)
  intro v
  by_contra miss
  obtain ⟨z,mz,hv⟩ := a v
  obtain ⟨w,d,c',l',mem,marks,_⟩ := extend r n c f mz v hv miss
  have bigger : Good (insert v M) := by
    refine ⟨w,d,c',l',?_,?_⟩
    · intro u
      obtain ⟨x,mx,hx⟩ := a u
      exact ⟨x,marks x mx,hx⟩
    intro u
    rw [Set.mem_insert_iff,mem,m]
  exact miss ((m v).mp (max bigger (Set.subset_insert _ _) (Set.mem_insert _ _)))

theorem finish [Finite G] (l : List (Row S)) (nd : (l.map Prod.fst).Nodup)
    (chain : l.IsChain Link) (last : Last l) (all : ∀ x, Mark l x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨r,_,_⟩ := all 1
  have : Nonempty S := ⟨r.1.1⟩
  apply finish_touch l nd chain last
  intro v
  obtain ⟨x,hx⟩ := pt_covers v
  exact ⟨x,all x,hx⟩


end
end Gillibert.General.Stencil
end

section
/-! # Moving along the left cosets of a complement -/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {s : S}

def Usable (K : Subgroup G) (s : S) : Prop := (Subgroup.zpowers (s:G)).IsComplement' K

theorem Usable.split (ok : Usable K s) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s:G), ∃ k ∈ K, h*k = x := by
  obtain ⟨⟨h,k⟩,e⟩ := (Subgroup.isComplement_iff_bijective _ _).mp ok |>.2 x
  exact ⟨h,h.2,k,k.2,e⟩

theorem rel {u v : G} (h : point s u = point s v) (x : G) :
    point s (u*x) = point s (v*x) := by
  rw [pt_eq] at h ⊢
  simpa [mul_assoc] using h

theorem Usable.inj (ok : Usable K s) {k l : G} (hk : k ∈ K) (hl : l ∈ K)
    (e : point s k = point s l) : k = l := by
  have cmp : (Subgroup.zpowers (s:G)).IsComplement' K := ok
  have h : l * k⁻¹ ∈ (⊥ : Subgroup G) :=
    cmp.disjoint.le_bot ⟨(pt_eq _ _ _).mp e,K.mul_mem hl (K.inv_mem hk)⟩
  exact (mul_inv_eq_one.mp (Subgroup.mem_bot.mp h)).symm

theorem Usable.fixed (ok : Usable K s) (u : G) {k l : G} (hk : k ∈ K) (hl : l ∈ K)
    (e : point s (u*k) = point s (u*l)) : k = l := by
  obtain ⟨h,hh,t,ht,rfl⟩ := ok.split u
  have f : point s t = point s (h*t) := (pt_eq _ _ _).mpr (by simpa)
  exact mul_left_cancel (ok.inj (K.mul_mem ht hk) (K.mul_mem ht hl)
    ((rel f k).trans (e.trans (rel f l).symm)))

theorem Usable.next (ok : Usable K s) (x : G) (z : G ⧸ K) :
    ∃ u : G, (u:G ⧸ K) = z ∧ point s x = point s u := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep z
  obtain ⟨h,hh,k,hk,e⟩ := ok.split x
  obtain ⟨j,hj,l,hl,d⟩ := ok.split g
  refine ⟨j*k,?_,(pt_eq _ _ _).mpr ?_⟩
  · apply QuotientGroup.eq.mpr
    rw [← d,mul_inv_rev, mul_assoc,inv_mul_cancel_left]
    exact K.mul_mem (K.inv_mem hk) hl
  rw [← e,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (Subgroup.zpowers (s:G)).mul_mem hj ((Subgroup.zpowers _).inv_mem hh)


end
end Gillibert.General.Stencil
end

section
/-! # Transition elements still generate after shifting the exit row -/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {a : S} {E : Set S}

def Leads (a : S) (E : Set S) : Prop :=
  ∀ M : Subgroup G, (a:G) ∈ M → (∀ t ∈ E, (t:G) ∈ M) → M = ⊤

def Jump (K : Subgroup G) (a : S) (E : Set S) (y : G) : Set G :=
  {z | z ∈ K ∧ ∃ t ∈ E,
    z*y⁻¹ ∈ (Subgroup.zpowers (a:G) : Set G) * (Subgroup.zpowers (t:G) : Set G)}

theorem steps {x y z : G} (h : Core.Step (Jump K a E y) x z) (out : a ∉ E) :
    ∃ t ∈ E, (gGraph G S).Adj (point t (y*x)) (point a z) := by
  obtain ⟨d,⟨_,t,ht,m⟩,rfl⟩ := h
  refine ⟨t,ht,(Core.adj_product _ _ _ _).mpr ⟨fun e => out (e ▸ ht),?_⟩⟩
  rwa [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

theorem jumps (y : G) {t : S} (ht : t ∈ E) (ok : Usable K t) :
    ∃ k ∈ Jump K a E y, ∀ d ∈ K,
      d ∈ (Subgroup.zpowers (a:G) : Set G) * (Subgroup.zpowers (t:G) : Set G) →
        d*k ∈ Jump K a E y := by
  obtain ⟨h,hh,k,hk,e⟩ := ok.split y
  have inv := (Subgroup.zpowers (t:G)).inv_mem hh
  refine ⟨k,⟨hk,t,ht,1,Subgroup.one_mem _,h⁻¹,inv,?_⟩,?_⟩
  · rw [← e,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]; exact one_mul _
  rintro d hd ⟨u,hu,v,hv,rfl⟩
  exact ⟨K.mul_mem hd hk,t,ht,u,hu,v*h⁻¹,(Subgroup.zpowers (t:G)).mul_mem hv inv,
    by rw [← e,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_assoc]⟩

theorem jump_generate [Finite G] (y : G) (lead : Leads a E) (start : Usable K a)
    (ok : ∀ t ∈ E, Usable K t) : K ≤ Subgroup.closure (Jump K a E y) := by
  let H := Subgroup.closure (Jump K a E y)
  let A := Subgroup.zpowers (a:G)
  have incl (t : S) (ht : t ∈ E) {d : G} (hd : d ∈ K)
      (hm : d ∈ (A : Set G) * (Subgroup.zpowers (t:G) : Set G)) : d ∈ H := by
    obtain ⟨k,hk,h⟩ := jumps (a := a) y ht (ok t ht)
    simpa using H.mul_mem (Subgroup.subset_closure (h d hd hm))
      (H.inv_mem (Subgroup.subset_closure hk))
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  let M : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g*x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => Core.inverse_closed ha }
  have top : M = ⊤ := by
    apply lead
    · rintro x ⟨r,hr,l,hl,rfl⟩
      exact ⟨a*r,A.mul_mem (Subgroup.mem_zpowers _) hr,l,hl,mul_assoc _ _ _⟩
    rintro t ht x ⟨r,hr,l,hl,rfl⟩
    let T := Subgroup.zpowers (t:G)
    obtain ⟨v,hv,k,hk,eq⟩ := (ok t ht).split r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl t ht (K.inv_mem hk)
      exact ⟨r⁻¹,A.inv_mem hr,v,hv,by rw [← eq]; group⟩
    obtain ⟨u,hu,j,hj,ej⟩ := start.split ((t:G)*v)
    have memj : j ∈ H := by
      apply incl t ht hj
      exact ⟨u⁻¹,A.inv_mem hu,(t:G)*v,T.mul_mem (Subgroup.mem_zpowers _) hv,
        by rw [← ej]; exact inv_mul_cancel_left _ _⟩
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = (t:G) * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  have keep : x ∈ M := top.symm ▸ Subgroup.mem_top x
  have here : x ∈ U := by simpa using (show x * 1 ∈ U from keep _ base)
  obtain ⟨r,hr,k,h,e⟩ := here
  have sub : H ≤ K := (Subgroup.closure_le _).mpr (fun _ hx => hx.1)
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact start.inj (sub h) hx same ▸ h


end
end Gillibert.General.Stencil
end

section
/-! # Blocks providing one transition in each specified coset -/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

def Pool (a : S) (L : List S) (E : Set S) : Set S :=
  {s | s = a ∨ s ∈ L ∨ s ∈ E}

structure Block (a b : S) (x y k : G) (M : Set S) (R : Set G)
    (q : S → G) (l : List (Row S)) : Prop where
  nd : (l.map Prod.fst).Nodup
  ch : l.IsChain Link
  inside : ∀ v ∈ l.map Prod.fst, ∃ t ∈ M, point t (q t * k) = v
  hd : l.head? = some (point a (x*k),some (x*k))
  tl : l.getLast? = some (point b (y*k),none)
  marks : ∀ r ∈ R, Mark l (r*k)

def Design (a : S) (x y : G) (M E : Set S) (R : Set G) (q : S → G) : Prop :=
  ∀ k : G, ∀ b ∈ E, ∃ l : List (Row S), Block a b x y k M R q l

theorem single (a : S) (x : G) {E : Set S} (out : a ∉ E) :
    Design a x x (Pool a [] E) E {x} (fun _ => x) := by
  intro k b hb
  have ab : a ≠ b := fun e => out (e ▸ hb)
  have ne : point a (x*k) ≠ point b (x*k) := fun e => ab (congrArg Sigma.fst e)
  refine ⟨[(point a (x*k),some (x*k)), (point b (x*k),none)], ?_, ?_,?_,rfl,rfl,?_⟩
  · simp [ne]
  · exact List.isChain_cons_cons.mpr ⟨⟨adj_pt a b _ ab,fun _ e => by
      cases e; exact ⟨rfl,rfl⟩⟩,List.isChain_singleton _⟩
  · intro v hv
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨a,Or.inl rfl,rfl⟩
    exact ⟨b,Or.inr (Or.inr hb),rfl⟩
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  exact mark_cons.mpr (Or.inl rfl)

theorem Design.add {a t : S} {x u y : G} {L : List S} {E : Set S} {R : Set G} {q : S → G}
    (tail : Design t u y (Pool t L E) E R q)
    (out : a ∉ Pool t L E) (same : point t x = point t u) :
    Design a x y (Pool a (t::L) E) E (insert x R) (fun s => if s = a then x else q s) := by
  intro k b hb
  obtain ⟨l,d⟩ := tail k b hb
  have ne : a ≠ t := fun e => out (Or.inl e)
  have link : Link (point a (x*k),some (x*k)) (point t (u*k),some (u*k)) := by
    refine ⟨?_,fun z e => ?_⟩
    · change (gGraph G S).Adj _ (point t (u*k))
      rw [← rel same k]
      exact adj_pt a t _ ne
    cases e
    exact ⟨rfl,rel same k⟩
  refine ⟨(point a (x*k),some (x*k))::l,?_,?_,?_,rfl,?_,?_⟩
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,d.nd⟩
    intro h
    obtain ⟨s,hs,e⟩ := d.inside _ h
    have sa : s = a := congrArg Sigma.fst e
    exact out (sa ▸ hs)
  · rw [List.isChain_cons,d.hd]
    refine ⟨?_,d.ch⟩
    rintro z hz
    exact (Option.some.inj hz) ▸ link
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hw
    · exact ⟨a,Or.inl rfl,by simp⟩
    obtain ⟨s,hs,e⟩ := d.inside _ hw
    have sa : s ≠ a := fun e => out (e ▸ hs)
    refine ⟨s,?_,by simpa [sa] using e⟩
    simp only [Pool,Set.mem_ofPred_eq,List.mem_cons] at hs ⊢
    tauto
  · have h := d.tl
    cases l with
    | nil => simp at h
    | cons => exact h
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|h
  · exact mark_cons.mpr (Or.inl rfl)
  exact (d.marks r h).cons

theorem weave (a : S) (x : G) (L : List S) (levels : List (G ⧸ K)) {E : Set S}
    (nd : L.Nodup) (out : a ∉ E) (off : a ∉ L)
    (ok : ∀ t ∈ L, t ∉ E ∧ Usable K t) (len : levels.length ≤ L.length) :
    ∃ (y : G) (R : Set G) (q : S → G), x ∈ R ∧
      (∀ z ∈ levels, ∃ r ∈ R, (r : G ⧸ K) = z) ∧ Design a x y (Pool a L E) E R q := by
  induction L generalizing a x levels with
  | nil =>
    have e : levels = [] := by simpa using len
    exact ⟨x,{x},_,Set.mem_singleton _,by simp [e],single a x out⟩
  | cons t L ih =>
    obtain ⟨z,w,wl,covered⟩ : ∃ (z : G ⧸ K) (w : List (G ⧸ K)), w.length ≤ L.length ∧
        ∀ v ∈ levels, v = z ∨ v ∈ w := by
      cases levels with
      | nil => exact ⟨(x:G ⧸ K),[],by simp,by simp⟩
      | cons u v => exact ⟨u,v,by simpa using len,fun _ h => List.mem_cons.mp h⟩
    obtain ⟨n,o⟩ := List.nodup_cons.mp nd
    obtain ⟨te,tu⟩ := ok t (List.mem_cons_self ..)
    obtain ⟨u,uz,same⟩ := tu.next x z
    obtain ⟨y,R,q,ur,rest,d⟩ := ih t u w o te n
      (fun s hs => ok s (List.mem_cons_of_mem _ hs)) wl
    have away : a ∉ Pool t L E := by
      rintro (e|h|h)
      · exact off (List.mem_cons.mpr (Or.inl e))
      · exact off (List.mem_cons_of_mem _ h)
      exact out h
    refine ⟨y,insert x R,_,Set.mem_insert _ _,?_,d.add away same⟩
    intro v hv
    rcases covered v hv with e|h
    · exact ⟨u,Set.mem_insert_of_mem _ ur,uz.trans e.symm⟩
    obtain ⟨r,hr,rv⟩ := rest v h
    exact ⟨r,Set.mem_insert_of_mem _ hr,rv⟩


end
end Gillibert.General.Stencil
end

section
/-! # Concatenating the reserved blocks along a directed Cayley path -/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {a : S} {E M : Set S}
  {R : Set G} {q : S → G} {y : G}

theorem Last.append {l r : List (Row S)} (hl : Last l) (hr : Last r) : Last (l ++ r) := by
  intro b e
  rw [List.getLast?_append] at e
  cases h : r.getLast? with
  | none => rw [h] at e; exact hl b e
  | some t => rw [h] at e; exact hr b (h.trans e)

theorem Block.last {b : S} {k x : G} {l : List (Row S)} (d : Block a b x y k M R q l) :
    Last l := by
  intro c e
  rw [d.tl] at e
  exact Option.some.inj e ▸ rfl

theorem mark_append {l r : List (Row S)} {x : G} :
    Mark (l++r) x ↔ Mark l x ∨ Mark r x := by
  simp [Mark,or_and_right,exists_or]

theorem expand (ok : ∀ s ∈ M, Usable K s) (out : a ∉ E) (ne : E.Nonempty)
    (scheme : Design a 1 y M E R q) (x : G) (l : List G)
    (nd : (x::l).Nodup) (ch : (x::l).IsChain (Core.Step (Jump K a E y)))
    (inside : ∀ k ∈ x::l, k ∈ K) :
    ∃ p : List (Row S), (p.map Prod.fst).Nodup ∧ p.IsChain Link ∧ Last p ∧
      (∀ v ∈ p.map Prod.fst, ∃ k ∈ x::l, ∃ t ∈ M, point t (q t * k) = v) ∧
      (∀ k ∈ x::l, ∀ r ∈ R, Mark p (r*k)) ∧ p.head? = some (point a x, some x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := ne
    obtain ⟨p,d⟩ := scheme x b hb
    refine ⟨p,d.nd,d.ch,d.last,fun v hv => ⟨x,by simp,d.inside v hv⟩,?_,by simpa using d.hd⟩
    intro k hk
    rw [List.mem_singleton.mp hk]; exact d.marks
  | cons z l ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨b,hb,edge⟩ := steps ch.rel out
    obtain ⟨p,d⟩ := scheme x b hb
    obtain ⟨w,n,c,f,m,r,h⟩ := ih z tail ch.of_cons (fun k hk =>
      inside _ (List.mem_cons_of_mem _ hk))
    refine ⟨p++w,?_,d.ch.append c ?_,d.last.append f,?_,?_,?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨d.nd,n,?_⟩
      intro u hu v hv e
      obtain ⟨s,hs,rfl⟩ := d.inside _ hu
      obtain ⟨k,hk,t,_,rfl⟩ := m _ hv
      have st : s = t := congrArg Sigma.fst e
      subst t
      have xk := (ok _ hs).fixed _ (inside _ (List.mem_cons_self ..))
        (inside _ (List.mem_cons_of_mem _ hk)) e
      exact miss (xk.symm ▸ hk)
    · intro u hu v hv
      simp only [d.tl,h,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact ⟨edge,fun _ e => nomatch e⟩
    · intro v hv
      rw [List.map_append,List.mem_append] at hv
      rcases hv with a|b
      · exact ⟨x,by simp,d.inside v a⟩
      obtain ⟨k,hk,w⟩ := m _ b
      exact ⟨k,List.mem_cons_of_mem _ hk,w⟩
    · intro k hk t ht
      apply mark_append.mpr
      rcases List.mem_cons.mp hk with rfl|e
      · exact Or.inl (d.marks _ ht)
      exact Or.inr (r k e t ht)
    rw [List.head?_append,d.hd,one_mul]; rfl


end
end Gillibert.General.Stencil
end

section
/-! # A complement for just the active tags suffices

Use a start tag and a set of possible exit tags generating the group. In
addition, use one intermediate tag per nontrivial left coset of the
complement. No condition is imposed on the unused tags.
-/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {K : Subgroup G} {a : S} {E : Set S}

def Orderable (K : Subgroup G) : Prop :=
  ∀ C : Set G, C.Nonempty → C ⊆ K → K ≤ Subgroup.closure C → Core.Lists C K

theorem Orderable.of_p {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) : Orderable K := by
  intro C ne sub gen
  exact (Two.p_subgroup_circuits hp gp C ne sub (by rw [bot_sup_eq];exact gen)).lists

theorem Orderable.of_comm (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) : Orderable K := by
  intro C _ sub gen
  apply Core.lists_of_chain K C sub
  intro H h
  have bad : ¬C ⊆ H := fun s => h.not_ge (gen.trans ((Subgroup.closure_le _).mpr s))
  obtain ⟨c,hc,out⟩ := Set.not_subset.mp bad
  refine ⟨c,hc,out,Subgroup.mem_normalizer_iff.mpr ?_⟩
  intro y
  constructor
  · intro hy
    rw [comm c (sub hc) y (h.le hy),mul_inv_cancel_right]
    exact hy
  intro hy
  have hyk : y ∈ K := by
    have := K.mul_mem (K.mul_mem (K.inv_mem (sub hc)) (h.le hy)) (sub hc)
    simpa [mul_assoc] using this
  rwa [comm c (sub hc) y hyk,mul_inv_cancel_right] at hy

theorem path (ord : Orderable K) (lead : Leads a E) (ne : E.Nonempty)
    (out : a ∉ E) (start : Usable K a) (ok : ∀ t ∈ E, Usable K t)
    (L : List S) (nd : L.Nodup) (off : a ∉ L)
    (keys : ∀ t ∈ L, t ∉ E ∧ Usable K t) (len : K.index - 1 ≤ L.length) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite (G ⧸ K)
  let origin : G ⧸ K := ((1:G) : G ⧸ K)
  let levels := (Finset.univ.erase origin).toList
  have small : levels.length ≤ L.length := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at len
    simpa [levels,Finset.card_erase_of_mem] using len
  obtain ⟨y,R,q,one,covered,scheme⟩ := weave a 1 L levels nd out off keys small
  have jn : (Jump K a E y).Nonempty := by
    obtain ⟨t,ht⟩ := ne
    obtain ⟨k,hk,_⟩ := jumps (a := a) y ht (ok t ht)
    exact ⟨k,hk⟩
  obtain ⟨l,n,c,m⟩ := ord _ jn (fun _ hx => hx.1) (jump_generate y lead start ok)
  have usable : ∀ t ∈ Pool a L E, Usable K t := by
    rintro t (rfl|h|h)
    · exact start
    · exact (keys t h).2
    exact ok t h
  cases l with
  | nil => exact (List.not_mem_nil ((m 1).mpr K.one_mem)).elim
  | cons x l =>
    obtain ⟨w,d,e,f,_,marks,_⟩ := expand usable out ne scheme x l n c (fun k => (m k).mp)
    apply finish w d e f
    intro g
    obtain ⟨r,hr,rg⟩ : ∃ r ∈ R, (r : G ⧸ K) = (g : G ⧸ K) := by
      by_cases h : (g : G ⧸ K) = origin
      · exact ⟨1,one,h.symm⟩
      exact covered _ (by simpa [levels] using h)
    simpa using marks _ ((m _).mpr (QuotientGroup.eq.mp rg)) r hr

theorem active (ord : Orderable K) (lead : Leads a E) (ne : E.Nonempty)
    (out : a ∉ E) (start : Usable K a) (ok : ∀ t ∈ E, Usable K t)
    (enough : K.index - 1 ≤ {t : S | t ≠ a ∧ t ∉ E ∧ Usable K t}.ncard) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let C := {t : S | t ≠ a ∧ t ∉ E ∧ Usable K t}
  let _ := Fintype.ofFinite C
  let T := C.toFinset
  have key (s : S) : s ∈ T.toList ↔ s ≠ a ∧ s ∉ E ∧ Usable K s := by simp [T,C]
  refine path ord lead ne out start ok T.toList (Finset.nodup_toList _)
    (fun h => ((key _).mp h).1 rfl) (fun s h => ((key _).mp h).2) ?_
  simpa [T,C] using enough


end
end Gillibert.General.Stencil
end

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def shift (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
/- A parity exchange on a square factor.  A perfect matching between
the squares can be joined to a choice of one pairing inside each square
so as to give connected support. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {A : Type}

structure Swap (f : A → A) : Prop where
  inv : Function.Involutive f
  ne : ∀ x, f x ≠ x

def Locks (a b : A → A) (s : A → Bool) : Prop := ∀ x, s (a x) = s x ∧ s (b x) = s x
def choosePair (a b : A → A) (s : A → Bool) (x : A) := if s x then a x else b x

variable {a b c : A → A}

theorem swap_of_locks (ha : Swap a) (hb : Swap b) {s : A → Bool} (hs : Locks a b s) :
    Swap (choosePair a b s) := by
  constructor
  · intro x
    cases t : s x <;> simp [choosePair,t,(hs x).1,(hs x).2,hb.inv x,ha.inv x]
  · intro x
    unfold choosePair
    split
    · exact ha.ne x
    · exact hb.ne x

def square (a b : A → A) (x : A) : Finset A := {x,a x,b x,a (b x)}

theorem square_closed (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    (x z : A) : (a z ∈ square a b x ↔ z ∈ square a b x) ∧
                  (b z ∈ square a b x ↔ z ∈ square a b x) := by
  have h : ∀ w ∈ square a b x, a w ∈ square a b x ∧ b w ∈ square a b x := by
    intro w hw
    simp only [square,mem_insert,mem_singleton] at hw ⊢
    rcases hw with rfl|rfl|rfl|rfl <;>
      simp [ha.inv _,hb.inv _,← comm _]
  constructor
  · exact ⟨fun hz => ha.inv z ▸ (h _ hz).1,fun hz => (h _ hz).1⟩
  · exact ⟨fun hz => hb.inv z ▸ (h _ hz).2,fun hz => (h _ hz).2⟩

def toggle (a b : A → A) (s : A → Bool) (x z : A) : Bool :=
  if z ∈ square a b x then !(s z) else s z

theorem locks_toggle (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    {s : A → Bool} (hs : Locks a b s) (x : A) : Locks a b (toggle a b s x) := by
  intro z
  simp [toggle,(square_closed ha hb comm x z).1,(square_closed ha hb comm x z).2,
    (hs z).1,(hs z).2]

theorem square_distinct (ha : Swap a) (hb : Swap b) (diff : ∀ x, a x ≠ b x) (x : A) :
    x ≠ a x ∧ x ≠ b x ∧ x ≠ a (b x) ∧ a x ≠ b x ∧ a x ≠ a (b x) ∧ b x ≠ a (b x) := by
  refine ⟨(ha.ne _).symm,(hb.ne _).symm,?_,diff x,?_,(ha.ne _).symm⟩
  · intro h
    exact diff x ((congrArg a h).trans (ha.inv _))
  · exact fun h => hb.ne x (ha.inv.injective h).symm

variable [Fintype A]

theorem sum_swap (hc : Swap c) {g : A → Bit} (h : ∀ x, g (c x) = g x) :
    ∑ x, g x = 0 := by
  exact sum_ninvolution c (fun x => by rw [h]; exact bit_add _)
    (fun x _ => hc.ne x) (fun _ => mem_univ _) hc.inv

theorem square_sum (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    (g : A → Bit) (gc : ∀ z, g (c z) = g z)
    (gm : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z) :
    g x + (g (a x) + (g (b x) + g (a (b x)))) = 0 := by
  let Q := square a b x
  let g' := fun z => if z ∈ Q then 0 else g z
  have hpair : ∀ z, g' (choosePair a b s z) = g' z := by
    intro z
    have iff : choosePair a b s z ∈ Q ↔ z ∈ Q := by
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1
      · exact (square_closed ha hb comm x z).2
    by_cases hz : z ∈ Q
    · simp [g',hz,iff]
    · simp [g',hz,iff,gm z hz]
  have hsum : ∑ z ∈ Q, g z = 0 := by
    calc
      _ = ∑ z ∈ Q, (g z + g' z) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [g',hz]
      _ = ∑ z, (g z + g' z) := by
        apply Finset.sum_subset (subset_univ _)
        intro z _ hz
        simpa [g',hz] using bit_add (g z)
      _ = 0 := by rw [sum_add_distrib,sum_swap hc gc,sum_swap (swap_of_locks ha hb hs) hpair,zero_add]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := square_distinct ha hb diff x
  simpa [Q,square,h1,h2,h3,h4,h5,h6] using hsum

def Obs (c m : A → A) : Finset (A → Bit) :=
  univ.filter (fun f => (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z)

@[simp] theorem mem_obs {m : A → A} {f : A → Bit} :
    f ∈ Obs c m ↔ (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z := by
  simp [Obs]

theorem obs_decrease (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    {f : A → Bit} (hf : f ∈ Obs c (choosePair a b s)) (ne : f (a x) ≠ f (b x)) :
    Obs c (choosePair a b (toggle a b s x)) ⊂ Obs c (choosePair a b s) := by
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  let t := toggle a b s x
  have tx : t x = !(s x) := by simp [t,toggle,square]
  constructor
  · intro g hg
    obtain ⟨gc,gm⟩ := mem_obs.mp hg
    have hout : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z := by
      intro z hz
      simpa [choosePair,toggle,hz] using gm z
    let w := fun z => if f z = f x then g z else 0
    have wc : ∀ z, w (c z) = w z := fun z => by simp [w,fc,gc]
    have wm : ∀ z, z ∉ square a b x → w (choosePair a b s z) = w z := by
      intro z hz
      simp [w,fm,hout z hz]
    have eq := square_sum ha hb hc comm diff hs x w wc wm
    have wx := fm x
    have wa := fm (a x)
    have wb := fm (b x)
    have gx := gm x
    have ga := gm (a x)
    have gb := gm (b x)
    have ht := locks_toggle ha hb comm hs x
    change g (choosePair a b t x) = _ at gx
    change g (choosePair a b t (a x)) = _ at ga
    change g (choosePair a b t (b x)) = _ at gb
    have ht' : Locks a b t := ht
    have all : g (a x) = g x ∧ g (b x) = g x ∧ g (a (b x)) = g x := by
      cases h : s x
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_false, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (a x) ≠ f x := wx ▸ ne
        simp only [w,wa,wx,hn,if_false,if_true,zero_add,add_zero] at eq
        have he : g (b x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨gx,he,gb.trans he⟩
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_true, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (b x) ≠ f x := wx ▸ ne.symm
        simp only [w,wb,wx,hn,if_false,if_true,add_zero] at eq
        have he : g (a x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨he,gx,ga.trans he⟩
    have const : ∀ z ∈ square a b x, g z = g x := by
      intro z hz
      simp only [square,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h|h <;> rw [h]
      · exact all.1
      · exact all.2.1
      · exact all.2.2
    refine mem_obs.mpr ⟨gc,?_⟩
    intro z
    by_cases hz : z ∈ square a b x
    · apply Eq.trans _ (const z hz).symm
      apply const
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1.mpr hz
      · exact (square_closed ha hb comm x z).2.mpr hz
    · exact hout z hz
  · intro hin
    have ht := (mem_obs.mp (hin hf)).2 x
    change f (choosePair a b t x) = _ at ht
    have hx := fm x
    cases e : s x <;> simp [choosePair,tx,e] at ht hx <;> exact ne (by rw [ht,hx])

theorem square_linked (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    (joint : ∀ f : A → Bit, (∀ z, f (c z) = f z) → (∀ z, f (a z) = f z) →
      (∀ z, f (b z) = f z) → ∀ x y, f x = f y) :
    ∃ s : A → Bool, Locks a b s ∧ ∀ f ∈ Obs c (choosePair a b s), ∀ x y, f x = f y := by
  let T := {s : A → Bool // Locks a b s}
  have : Nonempty T := ⟨⟨fun _ => true,fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨s,hs⟩ := Finite.exists_min (fun s : T => (Obs c (choosePair a b s.val)).card)
  refine ⟨s.val,s.property,?_⟩
  intro f hf
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  have same : ∀ x, f (a x) = f (b x) := by
    intro x
    by_contra hn
    have lt := card_lt_card (obs_decrease ha hb hc comm diff s.property x hf hn)
    exact lt.not_ge (hs ⟨_,locks_toggle ha hb comm s.property x⟩)
  apply joint f fc
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z

end
end Gillibert.Clique
end

section
/- An Euler trail argument on edge *labels*.  Repeated endpoints, loops
and parallel edges are all allowed and use no multigraph library. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A}

def Step (l r : E → A) (e : E) (x y : A) : Prop :=
  (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

def Touch (l r : E → A) (e : E) (x : A) : Prop := l e = x ∨ r e = x

inductive Trace (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trace l r x x []
  | cons {x y z : A} {e : E} {s : List E} :
      Step l r e x y → Trace l r y z s → Trace l r x z (e :: s)

variable {x y z : A} {e : E} {s t : List E}

theorem Step.left (h : Step l r e x y) : Touch l r e x :=
  h.elim (fun a => .inl a.1) (fun b => .inr b.1)

theorem Step.right (h : Step l r e x y) : Touch l r e y :=
  h.elim (fun a => .inr a.2) (fun b => .inl b.2)

theorem Trace.append (h : Trace l r x y s) (h' : Trace l r y z t) :
    Trace l r x z (s ++ t) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Trace.split (p : A) (h : Trace l r x y s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ a b : List E, s = a ++ b ∧ Trace l r x p a ∧ Trace l r p y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · have hxy : p = x ∨ p = y := by unfold Step at hu; unfold Touch at hp; grind
      rcases hxy with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.cons hu h⟩
      · exact ⟨[e],_,rfl,.cons hu (.nil _),h⟩
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.rotate (p : A) (h : Trace l r x x s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ t, Trace l r p p t ∧ s.Perm t := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split p he hp
  exact ⟨b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.boundary [DecidableEq E] (h : Trace l r x y s) (hn : s.Nodup) (f : A → Bit) :
    ∑ e ∈ s.toFinset, (f (l e) + f (r e)) = f x + f y := by
  induction h with
  | nil => simp [bit_add]
  | @cons x y z e s he _ ih =>
    obtain ⟨he',hs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he'),ih hs]
    have hxy : f (l e) + f (r e) = f x + f y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [hxy,add_assoc,← add_assoc (f y),bit_add,zero_add]

theorem Trace.chain {R : E → E → Prop}
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → R i j)
    (h : Trace l r x y s) (hn : s.Nodup) : s.IsChain R := by
  induction h with
  | nil => simp
  | @cons x y z e s he hs ih =>
    obtain ⟨he',hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | nil => simp
    | cons i t =>
      have hi : Touch l r i y := by cases hs with | cons a _ => exact a.left
      exact List.isChain_cons_cons.mpr ⟨adj y e i he.right hi
        (fun h => he' (List.mem_cons.mpr (.inl h))),ih hn'⟩

variable [Fintype E] [Nonempty E]

/-- Every connected even collection of indexed edges can be exhausted by one trail. -/
theorem euler (h : Linked l r) (b : Balanced l r) :
    ∃ x s, Trace l r x x s ∧ s.Nodup ∧ ∀ e, e ∈ s := by
  let T := {s : Finset E // ∃ x y t, Trace l r x y t ∧ t.Nodup ∧ t.toFinset = s}
  let e₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l e₀,l e₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,hs,hn,hse⟩ := u.property
  have maximal : ∀ {p q t}, Trace l r p q t → t.Nodup → t.toFinset.card ≤ s.toFinset.card :=
    fun {p q t} ht nt => by rw [hse]; exact hu ⟨_,p,q,t,ht,nt,rfl⟩
  have start : ∀ {p q t}, Trace l r p q t → s.Perm t →
      ∀ e, Touch l r e p → e ∈ s := by
    intro p q t ht perm e he
    by_contra hn'
    have hnt : e ∉ t := fun h' => hn' (perm.mem_iff.mpr h')
    obtain ⟨a,ha⟩ : ∃ a, Step l r e a p := by
      rcases he with he|he
      · exact ⟨r e,.inr ⟨rfl,he⟩⟩
      · exact ⟨l e,.inl ⟨rfl,he⟩⟩
    have nd := perm.nodup_iff.mp hn
    have le := maximal (.cons ha ht) (List.nodup_cons.mpr ⟨hnt,nd⟩)
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnt,nd⟩),
        List.toFinset_card_of_nodup hn,List.length_cons,perm.length_eq] at le
    omega
  have hx : ∀ e, Touch l r e x → e ∈ s := start hs (.refl s)
  have heq : y = x := by
    by_contra ne
    let f : A → Bit := fun p => if p = x then 1 else 0
    have hf := b f
    have red : ∑ e ∈ s.toFinset, (f (l e) + f (r e)) =
        ∑ e, (f (l e) + f (r e)) := by
      apply Finset.sum_subset (subset_univ _)
      intro e _ hn'
      have hn'' : e ∉ s := fun he => hn' (List.mem_toFinset.mpr he)
      have hl : l e ≠ x := fun a => hn'' (hx e (.inl a))
      have hr : r e ≠ x := fun a => hn'' (hx e (.inr a))
      simp [f,hl,hr]
    have bz := (hs.boundary hn f).symm.trans (red.trans hf)
    simp [f,ne] at bz
  subst y
  let used (a : A) := ∃ i ∈ s, Touch l r i a
  have all_inc : ∀ a, used a → ∀ e, Touch l r e a → e ∈ s := by
    rintro a ⟨i,hi,ha⟩
    obtain ⟨t,ht,pt⟩ := hs.rotate a hi ha
    exact start ht pt
  have used_some : ∃ a, used a := by
    have le := maximal (Trace.cons (.inl ⟨rfl,rfl⟩ : Step l r e₀ (l e₀) (r e₀))
      (.nil _)) (by simp)
    have pos : 0 < s.toFinset.card := by simpa using le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨_,i,List.mem_toFinset.mp hi,.inl rfl⟩
  let f : A → Bit := fun a => if used a then 1 else 0
  have hconstant : ∀ x y, f x = f y := by
    apply h f
    intro i
    have he : used (l i) ↔ used (r i) := by
      constructor
      · intro hl
        exact ⟨i,all_inc _ hl i (.inl rfl),.inr rfl⟩
      · intro hr
        exact ⟨i,all_inc _ hr i (.inr rfl),.inl rfl⟩
    simp [f,he]
  refine ⟨x,s,hs,hn,?_⟩
  intro i
  obtain ⟨a,ha⟩ := used_some
  have hli : used (l i) := by
    by_contra hn'
    have eq := hconstant a (l i)
    simp [f,ha,hn'] at eq
  exact all_inc _ hli i (.inl rfl)

theorem path_of_incidence [Finite A] [Nonempty A] [DecidableEq E]
    (H : E → A → Prop) (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,r,hl,hr,he⟩ := representatives H hn hb
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} [Fintype E] [Fintype A]

def Pairs (J : E → A → Prop) : Prop :=
  ∀ e x, J e x → ∃ y, y ≠ x ∧ ∀ z, J e z ↔ z = x ∨ z = y

def EvenAt (J : E → A → Prop) : Prop :=
  ∀ x, ∑ e, (if J e x then (1 : Bit) else 0) = 0

def LinksAll (J : E → A → Prop) : Prop :=
  ∀ f : A → Bit, (∀ e x y, J e x → J e y → f x = f y) → ∀ x y, f x = f y

lemma two_sum {I : Type} [Fintype I] (p : I → Prop) (x y : I) (h : y ≠ x)
    (hp : ∀ i, p i ↔ i = x ∨ i = y) (f : I → Bit) :
    ∑ i, (if p i then f i else 0) = f x + f y := by
  calc
    _ = ∑ i ∈ ({x,y} : Finset I), (if p i then f i else 0) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i _ hi
      have h' : ¬ p i := fun e => hi (by simpa using (hp i).mp e)
      exact if_neg h'
    _ = _ := by simp [hp,h.symm]

theorem path_of_even [Nonempty E] [DecidableEq E] (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  have pick : ∀ e, ∃ x y, H e x ∧ H e y ∧
      (∀ f : A → Bit, (∑ z, if J e z then f z else 0) = f x + f y) ∧
      ∀ z, J e z → z = x ∨ z = y := by
    intro e
    by_cases h : ∃ z, J e z
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hne,hxy⟩ := pair e x hx
      exact ⟨x,y,hj e x hx,hj e y ((hxy _).mpr (.inr rfl)),two_sum _ x y hne hxy,
        fun z => (hxy z).mp⟩
    · push Not at h
      obtain ⟨x,hx⟩ := hn e
      exact ⟨x,x,hx,hx,fun f => by simp [h,bit_add],fun z hz => (h z hz).elim⟩
  choose l r he using pick
  have hl : Linked l r := by
    intro f hf
    apply linked f
    intro e x y hx hy
    rcases (he e).2.2.2 x hx with rfl|rfl <;>
      rcases (he e).2.2.2 y hy with rfl|rfl <;> simp [hf]
  have hr : Balanced l r := by
    intro f
    calc
      _ = ∑ e, ∑ z, if J e z then f z else 0 := by
        exact Finset.sum_congr rfl fun e _ => ((he e).2.2.1 f).symm
      _ = 0 := by
        rw [sum_comm]
        apply Finset.sum_eq_zero
        intro z _
        simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2.1
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem point_step (s : S) (x : G) : point s x = point s (s * x) := by
  rw [pt_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem point_pair [Finite G] (s : S) (hs : orderOf (s : G) = 2)
    (x z : G) (hz : point s x = point s z) : z = x ∨ z = s * x := by
  have hh := (pt_eq s x z).mp hz
  obtain ⟨i,hi⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hh)
  rw [← pow_mod_orderOf,hs] at hi
  have aux : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have he := (congrArg (· * x) hi).symm
  rw [inv_mul_cancel_right] at he
  rcases aux with h|h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

def byTag (s : S) (x : G) := (s : G) * x

theorem swap_tag (s : S) (hs : orderOf (s : G) = 2) : Swap (byTag s) := by
  constructor
  · intro x
    have hh := pow_orderOf_eq_one (s : G)
    rw [hs,pow_two] at hh
    simp [byTag,← mul_assoc,hh]
  · intro x he
    have h : (s : G) = 1 := mul_right_cancel (he.trans (one_mul x).symm)
    have h' := orderOf_eq_one_iff.mpr h
    omega

variable [Finite G]

theorem tags_observe (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2)
    (same : ∀ x, a (byTag (a x) x) = a x)
    (x : G) :
    ∃ y, y ≠ x ∧ ∀ z, (point (a x) x = point (a z) z ∨ point (a x) x = point (b z) z) ↔
      z = x ∨ z = y := by
  refine ⟨byTag (a x) x,(swap_tag _ (ha x)).ne x,?_⟩
  intro z
  constructor
  · rintro (h|h)
    · have he : a x = a z := congrArg Sigma.fst h
      rw [← he] at h
      exact point_pair _ (ha x) x z h
    · have he : a x = b z := congrArg Sigma.fst h
      rw [← he] at h
      rcases point_pair _ (ha x) x z h with rfl|rfl
      · exact (ne _ he.symm).elim
      · exact (ne _ (he.symm.trans (same x).symm)).elim
  · rintro (rfl|rfl)
    · exact .inl rfl
    · left
      rw [same]
      exact point_step _ _

/-- Two pointwise distinct labels per point yield a tour if both choices
give involutions on points and their joint orbit is all of G. -/
theorem path_of_pairings (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2) (hb : ∀ x, orderOf (b x : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (joint : ∀ f : G → Bit, (∀ x, f (byTag (a x) x) = f x) →
      (∀ x, f (byTag (b x) x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  refine path_of_even hit J pt_covers ?_ ?_ ?_ ?_ _ hit_adj
  · intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  · intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne ha sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) hb sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  · intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  · intro f hf
    apply joint f
    · intro x
      apply hf (point (a x) x) _ x _ (.inl rfl)
      exact .inl (by rw [sa]; exact point_step _ _)
    · intro x
      apply hf (point (b x) x) _ x _ (.inr rfl)
      exact .inr (by rw [sb]; exact point_step _ _)

theorem path_of_square_system (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : orderOf (a : G) = 2) (hb : orderOf (b : G) = 2) (hc : orderOf (c : G) = 2)
    (comm : Commute (a : G) (b : G))
    (joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
       (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have com : Function.Commute (byTag a) (byTag b) := by
    intro x
    simp only [byTag,← mul_assoc,comm.eq]
  have diff : ∀ x, byTag a x ≠ byTag b x := fun _ h => ab (Subtype.ext (mul_right_cancel h))
  obtain ⟨s,hs,obs⟩ := square_linked (swap_tag a ha) (swap_tag b hb) (swap_tag c hc)
    com diff joint
  let m := fun x => if s x then a else b
  refine path_of_pairings (fun _ => c) m ?_ (fun _ => hc) ?_ (fun _ => rfl) ?_ ?_
  · intro x
    unfold m
    split <;> assumption
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]
  · intro f fc fm
    apply obs f
    refine mem_obs.mpr ⟨fc,?_⟩
    intro x
    cases t : s x <;> simpa [choosePair,m,t] using fm x

omit [Finite G] in
theorem coloring_constant (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (f : G → Bit) (keep : ∀ s : S, ∀ x, f (byTag s x) = f x) :
    ∀ x y, f x = f y := by
  let K : Subgroup G :=
    { carrier := {g | ∀ x, f (g*x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc,ha _,hb _]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹*x)).symm }
  have eq := generated_by hs hc K (fun a ha => keep ⟨a,ha⟩)
  intro x y
  have h : x*y⁻¹ ∈ K := eq.ge (Subgroup.mem_top _)
  simpa using h y

/-- Three distinct involutions with a commuting pair. -/
theorem square_tags (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (orders : ∀ s : S, orderOf (s : G) = 2)
    (comm : Commute (a : G) (b : G)) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_square_system a b c ab ac bc (orders a) (orders b) (orders c) comm
  intro f fc fa fb
  apply coloring_constant (S := S) ⟨(a : G),a.property⟩ hc f
  intro s
  rcases all s with h|h|h <;> rw [h] <;> assumption


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

section
variable {E A : Type} [Finite E] (H : E → A → Prop) (Γ : SimpleGraph E)
  (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j)

def twoHere (U : Set E) (x y : A) :=
  ∃ e ∈ U, ∀ z, H e z ↔ z = x ∨ z = y

include adj in
theorem point_order (x : A) (l : List A) (U : Set E)
    (nd : (x::l).Nodup) (chain : (x::l).IsChain (twoHere H U))
    (cover : ∀ e ∈ U, ∃ z ∈ x::l, H e z) :
    ∃ w : List E, w.Nodup ∧ w.IsChain Γ.Adj ∧ (∀ e, e ∈ w ↔ e ∈ U) ∧
      ∀ e ∈ w.head?, H e x := by
  induction l generalizing x U with
  | nil =>
    let w := U.toFinite.toFinset.toList
    have mem (e : E) : e ∈ w ↔ e ∈ U := by simp [w]
    have atx (e : E) (he : e ∈ w) : H e x := by
      obtain ⟨z,hz,h⟩ := cover e ((mem e).mp he)
      simpa using List.mem_singleton.mp hz ▸ h
    have wn : w.Nodup := Finset.nodup_toList _
    refine ⟨w,wn,?_,mem,fun e he => atx e (List.mem_of_mem_head? he)⟩
    exact (show w.Pairwise (· ≠ ·) from wn).isChain.imp_of_mem_imp
      (fun a b ha hb => adj x a b (atx a ha) (atx b hb))
  | cons y l ih =>
    obtain ⟨e,he,h⟩ := chain.rel
    let B := {u | u ∈ U ∧ H u x}
    let D := {u | u ∈ U ∧ ¬H u x}
    let p := (B.toFinite.toFinset.erase e).toList ++ [e]
    have ep : e ∈ B := ⟨he,(h x).mpr (.inl rfl)⟩
    have pn : p.Nodup := by
      simp [p,List.nodup_append,Finset.nodup_toList]
      exact fun _ h _ => h
    have pm (i : E) : i ∈ p ↔ i ∈ B := by
      by_cases ie : i = e
      · simp [ie,p,ep]
      · simp [p,ie]
    have pt : p.getLast? = some e := by simp [p]
    have pc : p.IsChain Γ.Adj := (show p.Pairwise (· ≠ ·) from pn).isChain.imp_of_mem_imp
      (fun a b ha hb => adj x a b ((pm a).mp ha).2 ((pm b).mp hb).2)
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    have ch : (y::l).IsChain (twoHere H D) := by
      apply chain.of_cons.imp_of_mem_imp
      rintro a b ha hb ⟨i,hi,ihit⟩
      refine ⟨i,⟨hi,?_⟩,ihit⟩
      intro hx
      rcases (ihit x).mp hx with rfl|rfl <;> contradiction
    have cv (i : E) (hi : i ∈ D) : ∃ z ∈ y::l, H i z := by
      obtain ⟨z,hz,k⟩ := cover i hi.1
      exact ⟨z,(List.mem_cons.mp hz).resolve_left (fun f => hi.2 (f ▸ k)),k⟩
    obtain ⟨q,qn,qc,qm,qh⟩ := ih y D nt ch cv
    refine ⟨p++q,List.nodup_append.mpr ⟨pn,qn,?_⟩,pc.append qc ?_,?_,?_⟩
    · rintro a ha b hb rfl
      exact ((qm a).mp hb).2 ((pm a).mp ha).2
    · intro a ha b hb
      simp only [pt,Option.mem_def,Option.some.injEq] at ha
      subst a
      apply adj y e b ((h y).mpr (.inr rfl)) (qh _ hb)
      exact fun eq => ((qm b).mp (List.mem_of_mem_head? hb)).2 (eq ▸ ep.2)
    · intro i
      rw [List.mem_append,pm,qm]
      simp only [B,D,Set.mem_ofPred_eq]
      tauto
    · intro i hi
      have pn' : p ≠ [] := List.ne_nil_of_mem ((pm e).mpr ep)
      have hd : i ∈ p.head? := by
        cases hp : p with
        | nil => exact (pn' hp).elim
        | cons a t => rw [hp] at hi; exact hi
      exact ((pm i).mp (List.mem_of_mem_head? hd)).2

end

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- A Hamilton path in the underlying Cayley graph lifts through the
order-two labels. Any extra tagged cosets can be inserted at their
first meeting point. -/
theorem path_of_involution_lists (T : Set G) (sub : T ⊆ S)
    (ord : ∀ t ∈ T, orderOf t = 2) (path : Core.Lists T Set.univ) (hs : S.Nonempty) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (G := G) (S := S)
  obtain ⟨l,nd,ch,mem⟩ := path
  have all (x : G) : x ∈ l := (mem x).mpr (Set.mem_univ _)
  cases l with
  | nil => exact (List.not_mem_nil (all 1)).elim
  | cons x l =>
    have st : (x::l).IsChain (twoHere hit (Set.univ : Set (Vertex G S))) := by
      apply ch.imp
      rintro a b ⟨t,ht,rfl⟩
      let s : S := ⟨t,sub ht⟩
      refine ⟨point s a,Set.mem_univ _,?_⟩
      intro z
      change point s z = point s a ↔ z = a ∨ z = (s:G)*a
      constructor
      · exact fun hz => point_pair s (ord _ ht) a z hz.symm
      · rintro (rfl|rfl)
        · rfl
        · exact (point_step s a).symm
    obtain ⟨w,wn,wc,wm,_⟩ := point_order hit (gGraph G S) hit_adj x l Set.univ nd st
      (fun e _ => by obtain ⟨z,hz⟩ := pt_covers e; exact ⟨z,all z,hz⟩)
    have cover (e : Vertex G S) : e ∈ w := (wm e).mpr (Set.mem_univ _)
    obtain ⟨s,h⟩ := hs
    exact path_of_order w (List.ne_nil_of_mem (cover (point ⟨s,h⟩ 1))) wc wn cover


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p : ℕ}

theorem pgroup_of_tags [Group.IsNilpotent G] (hp : p.Prime)
    (gen : Subgroup.closure S = ⊤) (ord : ∀ s ∈ S, orderOf s = p) :
    IsPGroup p G := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  let H := (P : Subgroup G)
  have : H.Normal := inferInstanceAs (P : Subgroup G).Normal
  have cop : p.Coprime (Nat.card (G ⧸ H)) := by
    rw [← Subgroup.index_eq_card]
    exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index
  have incl : S ⊆ H := by
    intro x hx
    have pow : x ^ p = 1 := by rw [← ord x hx]; exact pow_orderOf_eq_one x
    have z : (x : G ⧸ H) ^ p.gcd (Nat.card (G ⧸ H)) = 1 :=
      pow_gcd_eq_one.mpr ⟨by rw [← QuotientGroup.mk_pow,pow];rfl,pow_card_eq_one'⟩
    rw [cop.gcd_eq_one,pow_one] at z
    exact (QuotientGroup.eq_one_iff _).mp z
  have le : ⊤ ≤ H := gen ▸ (Subgroup.closure_le _).mpr incl
  intro x
  obtain ⟨n,h⟩ := P.isPGroup' ⟨x,le (Subgroup.mem_top x)⟩
  exact ⟨n,congrArg Subtype.val h⟩

theorem nilpotent_involutions [Group.IsNilpotent G] (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = 2) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨a,_⟩ := hc.nonempty.some
  have ne : S.Nonempty := ⟨a,a.2⟩
  have all (s : G) (h : s ∈ S) : orderOf s = 2 := ord ⟨s,h⟩
  have pg := pgroup_of_tags Nat.prime_two (Core.generates hc) all
  have cycle := Two.p_circuits Nat.prime_two pg S ne (fun _ _ => Subgroup.mem_top _)
    (by rw [Core.generates hc,sup_top_eq])
  exact path_of_involution_lists S Set.Subset.rfl all cycle.lists ne

theorem p_transversal [Nontrivial S] (hc : (gGraph G S).Connected)
    {K : Subgroup G} (tr : Core.Transversal S K) (hp : p.Prime) (gp : IsPGroup p K) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  exact Two.path_of_p_transversal hc tr (Classical.arbitrary S) hp gp



end
end Gillibert.Clique
end

section
/- A directed version of the maximal-trail argument, allowing multiple edges and loops.
   Labels E have tails l, and the head map is a permutation of the tail map. -/
namespace Gillibert.Core.Directed
open scoped Classical
open Finset
variable {E A : Type} {l r : E → A} {x y z : A} {e : E} {s t : List E}

inductive Trail (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trail l r x x []
  | cons (e : E) {y : A} {s : List E} :
      Trail l r (r e) y s → Trail l r (l e) y (e :: s)

theorem Trail.append (p : Trail l r x y s) (q : Trail l r y z t) :
    Trail l r x z (s ++ t) := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Trail.split (p : Trail l r x y s) (h : e ∈ s) :
    ∃ a b, s = a ++ e::b ∧ Trail l r x (l e) a ∧ Trail l r (r e) y b := by
  induction p with
  | nil => simp at h
  | @cons i y s step ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨[],s,rfl,.nil _,step⟩
    · obtain ⟨a,b,eq,h₁,h₂⟩ := ih hs
      exact ⟨i::a,b,by rw [eq]; rfl,.cons _ h₁,h₂⟩

theorem Trail.boundary [DecidableEq E] (p : Trail l r x y s)
    (nd : s.Nodup) (f : A → ℤ) :
    ∑ e ∈ s.toFinset, (f (l e) - f (r e)) = f x - f y := by
  induction p with
  | nil => simp
  | @cons i y s _ ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),ih hs]
    abel

theorem Trail.first (h : Trail l r x y (e :: s)) : x = l e := by
  cases h
  rfl

theorem Trail.chain (p : Trail l r x y s) :
    s.IsChain (fun i j => r i = l j) := by
  induction p with
  | nil => simp
  | @cons i y s step ih =>
    cases s with
    | nil => simp
    | cons j u =>
      apply List.isChain_cons_cons.mpr
      exact ⟨step.first,ih⟩

theorem euler [Finite E] [Nonempty E] (l r : E → A)
    (balanced : ∃ f : Equiv.Perm E, ∀ e, l (f e) = r e)
    (linked : ∀ U : Set A, (∃ i, r i ∈ U) →
      (∀ i, r i ∈ U → l i ∈ U) → ∀ i, r i ∈ U) :
    ∃ s : List E, s.Nodup ∧ (∀ i, i ∈ s) ∧ s.IsChain (fun i j => r i = l j) := by
  let _ := Fintype.ofFinite E
  let T := {t : Finset E // ∃ x y s, Trail l r x y s ∧ s.Nodup ∧ s.toFinset = t}
  let i₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l i₀,l i₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨t,mt⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,tr,nd,eq⟩ := t.property
  have incoming : ∀ {a b u}, Trail l r a b u → s.Perm u →
      ∀ i, r i = a → i ∈ s := by
    intro a b u p perm i h
    subst a
    by_contra miss
    have nd' := List.nodup_cons.mpr ⟨show i ∉ u from fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩
    have le := mt ⟨_,_,_,_,.cons i p,nd',rfl⟩
    change (i::u).toFinset.card ≤ t.val.card at le
    rw [← eq,List.toFinset_card_of_nodup nd',List.toFinset_card_of_nodup nd,
        List.length_cons,perm.length_eq] at le
    omega
  have closes : x = y := by
    by_contra ne
    let f : A → ℤ := fun a => if a=x then 1 else 0
    have le : ∑ i ∈ s.toFinset, (f (l i) - f (r i)) ≤
        ∑ i, (f (l i) - f (r i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ h
      have hn : r i ≠ x := fun e => h (List.mem_toFinset.mpr (incoming tr (.refl _) i e))
      simp [f,hn]; split <;> decide
    obtain ⟨σ,hσ⟩ := balanced
    have same := Equiv.sum_comp σ (fun i => f (l i))
    simp only [hσ] at same
    rw [tr.boundary nd,Finset.sum_sub_distrib,same,sub_self] at le
    simp [f,Ne.symm ne] at le
  subst y
  let U := {a | ∃ u, Trail l r a a u ∧ s.Perm u}
  have back (i : E) (h : r i ∈ U) : i ∈ s := by
    obtain ⟨u,p,perm⟩ := h
    exact incoming p perm i rfl
  have stable (i : E) (h : r i ∈ U) : l i ∈ U := by
    obtain ⟨a,b,e,p,q⟩ := tr.split (back i h)
    exact ⟨(i::b) ++ a,(Trail.cons i q).append p,by rw [e]; exact List.perm_append_comm⟩
  have seed : ∃ i, r i ∈ U := by
    cases s with
    | nil =>
      have le := mt ⟨_,_,_,[i₀],.cons i₀ (.nil _),by simp,rfl⟩
      change [i₀].toFinset.card ≤ t.val.card at le
      simp [← eq] at le
    | cons i p =>
      obtain ⟨σ,hσ⟩ := balanced
      refine ⟨σ.symm i,?_⟩
      rw [← hσ, σ.apply_symm_apply]
      rw [← tr.first]
      exact ⟨_,tr,.refl _⟩
  exact ⟨s,nd,fun i => back i (linked U seed stable i),tr.chain⟩

end Gillibert.Core.Directed
end

section
namespace Gillibert.Core
open scoped Classical
variable {E T V : Type} {adj : V → V → Prop} {step : E → E → Prop}

/-- Splice a family of paths together in a fixed order. The entry may depend on
the previous block. Only the last vertex is prescribed independently. -/
theorem splice (v : E → T → V) (inj : ∀ i j x y, v i x = v j y → i = j)
    (last : T) (ok : T → Prop)
    (block : ∀ i t, ok t → ∃ w : List V, w.Nodup ∧ w.IsChain adj ∧
      (∀ u, u ∈ w ↔ ∃ x, v i x = u) ∧ w.head? = some (v i t) ∧ w.getLast? = some (v i last))
    (join : ∀ i j, step i j → ∃ t, ok t ∧ adj (v i last) (v j t))
    (i : E) (l : List E) (nd : (i::l).Nodup) (chain : (i::l).IsChain step)
    (t : T) (ht : ok t) :
    ∃ p : List V, p.Nodup ∧ p.IsChain adj ∧ (∀ u, u ∈ p ↔ ∃ j ∈ i::l, ∃ x, v j x = u) ∧
      p.head? = some (v i t) := by
  induction l generalizing i t with
  | nil =>
    obtain ⟨p,hp,ch,mem,hd,_⟩ := block i t ht
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons j l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨r,hr,edge⟩ := join i j chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih j tail chain.of_cons r hr
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := block i t ht
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu w hw e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨k,hk,y,rfl⟩ := (qm w).mp hw
      exact notmem ((inj i k s y e).symm ▸ hk)
    · intro u hu w hw
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hw
      subst u w
      exact edge
    · intro u
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨k,hk,w⟩)
        · exact ⟨i,by simp,h⟩
        · exact ⟨k,List.mem_cons_of_mem _ hk,w⟩
      · rintro ⟨k,hk,w⟩
        rcases List.mem_cons.mp hk with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨k,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem order_ending_pair [Finite T] {a b t : T} (ab : a ≠ b) (ta : t ≠ a) (tb : t ≠ b) :
    ∃ w : List T, w.Nodup ∧ (∀ x, x ∈ w) ∧ w.head? = some t ∧ w.getLast? = some b ∧
      w.IsChain (fun x y => x ≠ y ∧ x ≠ b ∧ (y = b → x = a)) := by
  let F := {s : T // s ≠ b}
  let a' : F := ⟨a,ab⟩
  let t' : F := ⟨t,tb⟩
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags (show t' ≠ a' from fun e => ta (congrArg Subtype.val e))
  let p := l.map (fun x : F => x.val)
  have miss : b ∉ p := by
    intro h
    obtain ⟨u,_,e⟩ := List.mem_map.mp h
    exact u.property e
  have phd : p.head? = some t := by unfold p; rw [List.head?_map,hd]; rfl
  have ptl : p.getLast? = some a := by unfold p; rw [List.getLast?_map,tl]; rfl
  refine ⟨p ++ [b],List.nodup_append.mpr ⟨nd.map Subtype.val_injective,by simp,?_⟩,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact fun h => miss (h ▸ hx)
  · intro x
    by_cases h : x = b
    · simp [h]
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨x,h⟩,all _,rfl⟩))
  · rw [List.head?_append,phd]; rfl
  · rw [List.getLast?_append]; rfl
  · apply List.IsChain.append
    · unfold p
      rw [List.isChain_map]
      refine (show List.Pairwise (· ≠ ·) l from nd).isChain.imp ?_
      exact fun {x y} h => ⟨fun e => h (Subtype.ext e),x.property,fun e => (y.property e).elim⟩
    · simp
    · intro x hx y hy
      simp [ptl] at hx
      simp at hy
      subst x y
      exact ⟨ab,ab,fun _ => rfl⟩

/-- Each row contains a clique and a final vertex linked to a specified
exit a. An Eulerian order on rows suffices if each next clique admits an entry. -/
theorem exceptional [Finite T] [Nonempty E] [DecidableEq V] (Γ : SimpleGraph V)
    (v : E → T → V) (inj : ∀ i j x y, v i x = v j y → i = j ∧ x = y)
    (cover : ∀ u, ∃ i x, v i x = u) (a b : T) (ab : a ≠ b)
    (third : ∃ t, t ≠ a ∧ t ≠ b)
    (clique : ∀ i x y, x ≠ b → y ≠ b → x ≠ y → Γ.Adj (v i x) (v i y))
    (exit : ∀ i, Γ.Adj (v i a) (v i b))
    (join : ∀ i j, step i j → ∃ t, t ≠ a ∧ t ≠ b ∧ Γ.Adj (v i b) (v j t))
    (ord : ∃ l : List E, l.Nodup ∧ (∀ i, i ∈ l) ∧ l.IsChain step) :
    ∃ (u w : V) (p : Γ.Walk u w), p.IsHamiltonian := by
  let ok (t : T) := t ≠ a ∧ t ≠ b
  have block (i : E) (t : T) (ht : ok t) :
      ∃ w : List V, w.Nodup ∧ w.IsChain Γ.Adj ∧ (∀ u, u ∈ w ↔ ∃ x, v i x = u) ∧
        w.head? = some (v i t) ∧ w.getLast? = some (v i b) := by
    obtain ⟨l,nd,all,hd,tl,ch⟩ := order_ending_pair ab ht.1 ht.2
    refine ⟨l.map (v i),nd.map (fun x y e => (inj i i x y e).2),?_,?_,?_,?_⟩
    · rw [List.isChain_map]
      apply ch.imp
      rintro x y ⟨xy,xb,link⟩
      by_cases h : y = b
      · rw [link h,h]
        exact exit i
      exact clique _ _ _ xb h xy
    · simp [all]
    · rw [List.head?_map,hd]; rfl
    · rw [List.getLast?_map,tl]; rfl
  obtain ⟨t,ta,tb⟩ := third
  obtain ⟨_|⟨i,l⟩,nd,all,ch⟩ := ord
  · exact (List.not_mem_nil (all (Classical.arbitrary E))).elim
  obtain ⟨p,pd,pc,pm,ph⟩ := splice (step := step) v (fun _ _ _ _ h => (inj _ _ _ _ h).1)
    b ok block (fun i j h => by
      obtain ⟨s,sa,sb,adj⟩ := join i j h
      exact ⟨s,⟨sa,sb⟩,adj⟩) i l nd ch t ⟨ta,tb⟩
  refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
  intro u
  obtain ⟨j,x,h⟩ := cover u
  exact (pm u).mpr ⟨j,all _,x,h⟩

end Gillibert.Core
end

section
namespace Gillibert.Core
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {b : S}
    {I Q : Type}

/-- Normality of the exceptional cyclic subgroup makes its right-coset
partition invariant under left translations. -/
theorem point_left (norm : (Subgroup.zpowers (b : G)).Normal)
    {x y : G} (h : point b x = point b y) (z : G) : point b (z*x) = point b (z*y) := by
  apply (pt_eq _ _ _).mpr
  rw [mul_inv_rev,← mul_assoc, mul_assoc z y]
  exact norm.conj_mem _ ((pt_eq _ _ _).mp h) z

theorem point_shift (norm : (Subgroup.zpowers (b : G)).Normal)
    {x y z : G} (h : point b (z*x) = point b (z*y)) : point b x = point b y := by
  simpa using point_left norm h z⁻¹

/-- Each action i has exactly one arc out of each coset of the exceptional
tag b. The actions generate K modulo b, so these arcs have an Euler circuit. -/
theorem action_order [Finite G] [Finite Q] [Finite I] [Nonempty Q] [Nonempty I]
    (norm : (Subgroup.zpowers (b : G)).Normal) (bk : Subgroup.zpowers (b : G) ≤ K)
    (p : Q → G) (pk : ∀ q, p q ∈ K) (cov : ∀ x ∈ K, ∃ q, point b (p q) = point b x)
    (uniq : Function.Injective (fun q => point b (p q)))
    (d : I → G) (dk : ∀ i, d i ∈ K)
    (gen : ∀ L : Subgroup G, Subgroup.zpowers (b : G) ≤ L → (∀ i, d i ∈ L) → K ≤ L) :
    ∃ l : List (I × Q), l.Nodup ∧ (∀ i, i ∈ l) ∧
      l.IsChain (fun i j => point b (d i.1 * p i.2) = point b (p j.2)) := by
  let src (i : I × Q) := point b (p i.2)
  let dst (i : I × Q) := point b (d i.1 * p i.2)
  apply Directed.euler src dst
  · choose shift hshift using fun i : I => fun q : Q => cov _ (K.mul_mem (dk i) (pk q))
    let σ := fun e : I × Q => (e.1,shift e.1 e.2)
    have inj : Function.Injective σ := by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      have e : i = j := congrArg Prod.fst h
      subst j
      have eq : shift i u = shift i v := congrArg Prod.snd h
      have same := (hshift i u).symm.trans ((congrArg (fun q => point b (p q)) eq).trans (hshift i v))
      exact congrArg (Prod.mk i) (uniq (point_shift norm same))
    exact ⟨Equiv.ofBijective σ ⟨inj,Finite.surjective_of_injective inj⟩,
      fun i => hshift i.1 i.2⟩
  intro U start back i
  obtain ⟨j,hj⟩ := start
  let W := {x : G | x ∈ K ∧ point b x ∈ U}
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ W, g*x ∈ W}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : K ≤ L := by
    apply gen
    · intro a ha x hx
      have e : point b x = point b (a*x) := (pt_eq _ _ _).mpr
        (by rwa [mul_inv_cancel_right])
      exact ⟨K.mul_mem (bk ha) hx.1,e ▸ hx.2⟩
    · intro a
      apply L.inv_mem_iff.mp
      intro x hx
      have inK := K.mul_mem (K.inv_mem (dk a)) hx.1
      obtain ⟨q,hq⟩ := cov _ inK
      have eq : dst (a,q) = point b x := by simpa [dst] using point_left norm hq (d a)
      have := back (a,q) (eq.symm ▸ hx.2)
      exact ⟨inK,hq ▸ (show point b (p q) ∈ U from this)⟩
  have act : d i.1 * p i.2 * (p j.2)⁻¹ ∈ L :=
    le (K.mul_mem (K.mul_mem (dk _) (pk _)) (K.inv_mem (pk _)))
  have hz : p j.2 ∈ W := ⟨pk _,back j hj⟩
  have h : (d i.1 * p i.2 * (p j.2)⁻¹) * p j.2 ∈ W := act _ hz
  rw [inv_mul_cancel_right] at h
  exact h.2

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {a b : S}

/-- All layers except b are indexed by K, and b itself belongs to K. -/
structure Except (b : S) (K : Subgroup G) : Prop where
  inside : (b : G) ∈ K
  cover (s : S) : s ≠ b → ∀ x : G, ∃ k ∈ K, point s k = point s x
  unique (s : S) : s ≠ b → ∀ x ∈ K, ∀ y ∈ K, point s x = point s y → x = y

theorem Except.decomp (tr : Except b K) (ab : a ≠ b) (x : G) :
    ∃ c ∈ Subgroup.zpowers (a : G), ∃ k ∈ K, c*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover _ ab x
  exact ⟨x*k⁻¹,(pt_eq _ _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

theorem Except.split (tr : Except b K) (ab : a ≠ b)
    {c d k l : G} (hc : c ∈ Subgroup.zpowers (a : G))
    (hd : d ∈ Subgroup.zpowers (a : G)) (hk : k ∈ K) (hl : l ∈ K)
    (e : c*k = d*l) : c = d ∧ k = l := by
  have eq : k = l := tr.unique a ab k hk l hl (by
    calc
      point a k = point a (c*k) := (pt_eq _ _ _).mpr (by rwa [mul_inv_cancel_right])
      _ = point a (d*l) := by rw [e]
      _ = point a l := ((pt_eq _ _ _).mpr (by rwa [mul_inv_cancel_right])).symm)
  subst l
  exact ⟨mul_right_cancel e,rfl⟩

/-- Traversal with one exceptional tag. For each c in the group of the exit
tag a, the move d(c) is made by exiting to b, then entering the next clique
through some tag other than a,b. -/
theorem one_tag [Finite G] (vt : IsVertexTransitive (gGraph G S))
    (ab : a ≠ b) (tr : Except b K) (norm : (Subgroup.zpowers (b : G)).Normal)
    (d : Subgroup.zpowers (a : G) → G) (dk : ∀ i, d i ∈ K)
    (edge : ∀ i, ∃ t : S, t ≠ a ∧ t ≠ b ∧ d i * (i : G)⁻¹ ∈ Subgroup.zpowers (t : G))
    (gen : ∀ L : Subgroup G, Subgroup.zpowers (b : G) ≤ L → (∀ i, d i ∈ L) → K ≤ L) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  have bk : B ≤ K := Subgroup.zpowers_le.mpr tr.inside
  have eq : Nat.card A = Nat.card B := by
    unfold A B
    rw [Nat.card_zpowers,Nat.card_zpowers,General.equal_orders vt a b]
  obtain ⟨f⟩ := Finite.card_eq.mp eq
  let Q := ↥(point b '' (K : Set G))
  have : Finite (Vertex G S) := finite_vertex
  have : Nonempty Q := ⟨⟨point b 1,1,K.one_mem,rfl⟩⟩
  choose p pk hp using (fun q : Q => q.property)
  have cov (x : G) (hx : x ∈ K) : ∃ q, point b (p q) = point b x :=
    ⟨⟨point b x,x,hx,rfl⟩,hp _⟩
  have uniq : Function.Injective (fun q => point b (p q)) := by
    intro q r e
    exact Subtype.ext ((hp q).symm.trans (e.trans (hp r)))
  let E := A × Q
  let k (i : E) := (f i.1 : G) * p i.2
  have kin (i : E) : k i ∈ K := K.mul_mem (bk (f i.1).2) (pk _)
  have keq (i : E) : point b (p i.2) = point b (k i) :=
    (pt_eq _ _ _).mpr (by unfold k; rw [mul_inv_cancel_right]; exact (f i.1).2)
  have ki : Function.Injective k := by
    intro i j e
    have q : i.2 = j.2 := uniq ((keq i).trans ((congrArg (point b) e).trans (keq j).symm))
    unfold k at e
    rw [q] at e
    exact Prod.ext (f.injective (Subtype.ext (mul_right_cancel e))) q
  have ks (x : G) (hx : x ∈ K) : ∃ i, k i = x := by
    obtain ⟨q,hq⟩ := cov x hx
    let l : B := ⟨x*(p q)⁻¹,(pt_eq _ _ _).mp hq⟩
    refine ⟨(f.symm l,q),?_⟩
    change (f (f.symm l) : G) * p q = x
    rw [f.apply_symm_apply]
    exact inv_mul_cancel_right _ _
  let u (i : E) := (i.1 : G) * p i.2
  have ui {i j : E} (h : point b (u i) = point b (u j)) : i = j := by
    have diff : (i.1 : G)⁻¹ * u j * (p i.2)⁻¹ ∈ B := by
      have hh := (pt_eq _ _ _).mp (point_left norm h (i.1 : G)⁻¹)
      simpa [u] using hh
    have inn : (i.1 : G)⁻¹ * u j ∈ K := (K.mul_mem_cancel_right (K.inv_mem (pk _))).mp (bk diff)
    have it := tr.split ab i.1.2 j.1.2 inn (pk j.2)
      (show (i.1 : G) * ((i.1 : G)⁻¹ * u j) = (j.1 : G)*p j.2 from mul_inv_cancel_left _ _)
    have eq1 : i.1 = j.1 := Subtype.ext it.1
    unfold u at h
    rw [eq1] at h
    exact Prod.ext eq1 (uniq (point_shift norm h))
  let v (i : E) (s : S) := point s (if s = b then u i else k i)
  have vb (i : E) : v i b = point b (u i) := by simp [v]
  have vo (i : E) (s : S) (h : s ≠ b) : v i s = point s (k i) := by simp [v,h]
  have ord := action_order norm bk p pk cov uniq d dk gen
  obtain ⟨t,ta,tb,_⟩ := edge 1
  refine exceptional (gGraph G S) v ?_ ?_ a b ab ⟨t,ta,tb⟩ ?_ ?_ ?_ ord
  · intro i j s r e
    have eq' : s = r := congrArg Sigma.fst e
    subst r
    refine ⟨?_,rfl⟩
    by_cases h : s = b
    · subst s; rw [vb,vb] at e; exact ui e
    rw [vo i s h,vo j s h] at e
    exact ki (tr.unique _ h _ (kin i) _ (kin j) e)
  · intro w
    obtain ⟨x,hx⟩ := pt_covers w
    by_cases h : w.1 = b
    · obtain ⟨c,hc,y,hy,rfl⟩ := tr.decomp ab x
      obtain ⟨q,hq⟩ := cov y hy
      refine ⟨(⟨c,hc⟩,q),b,?_⟩
      rw [vb]
      rw [h] at hx
      exact (point_left norm hq c).trans hx
    obtain ⟨y,hy,ey⟩ := tr.cover w.1 h x
    obtain ⟨i,rfl⟩ := ks y hy
    exact ⟨i,w.1,(vo i _ h).trans (ey.trans hx)⟩
  · intro i s r sb rb sr
    rw [vo _ _ sb,vo _ _ rb]
    exact adj_pt _ _ _ sr
  · intro i
    rw [vo _ _ ab,vb]
    have hb : point b (u i) = point b ((i.1 : G)*k i) := point_left norm (keq i) _
    have ha : point a (k i) = point a ((i.1 : G)*k i) :=
      (pt_eq _ _ _).mpr (by rw [mul_inv_cancel_right]; exact i.1.2)
    rw [hb,ha]
    exact adj_pt _ _ _ ab
  · intro i j ij
    obtain ⟨r,ra,rb,m⟩ := edge i.1
    refine ⟨r,ra,rb,?_⟩
    rw [vb,vo _ _ rb]
    have adj := adj_pt b r (k j) rb.symm
    let z := (i.1 : G)*(d i.1)⁻¹*k j
    have hz : point b (u i) = point b z := by
      have := point_left norm (ij.trans (keq j)) ((i.1 : G)*(d i.1)⁻¹)
      simpa [mul_assoc,u,z] using this
    have hr : point r z = point r (k j) := by
      apply (pt_eq _ _ _).mpr
      convert m using 1
      unfold z; group
    rw [hz,← hr]
    exact adj_pt _ _ _ rb.symm


end Gillibert.Core
end

section
namespace Gillibert.Abelian
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
variable {G C : Type} [Group G] [Group C] {S : Set G} {p : ℕ} [Fact p.Prime]

theorem prime_generator {x y : G} (order : orderOf x = p) (h : y ∈ Subgroup.zpowers x)
    (hy : y ≠ 1) : Subgroup.zpowers y = Subgroup.zpowers x := by
  have pow : y^p = 1 := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← order,pow_orderOf_eq_one,one_zpow]
  have finite : Finite (Subgroup.zpowers x) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers,order]; exact Nat.Prime.ne_zero (Fact.out))
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h) (by
    rw [Nat.card_zpowers,Nat.card_zpowers,order,orderOf_eq_prime pow hy])

/-- A nonzero value of a prime-order character identifies the cyclic subgroup
bijectively with the whole target of the character. -/
theorem char_rep (c : Nat.card C = p) (φ : G →* C) {s : S}
    (order : orderOf (s : G) = p) (nz : φ s ≠ 1) :
    (∀ x : G, ∃ k ∈ φ.ker, point s k = point s x) ∧
    (∀ x ∈ φ.ker, ∀ y ∈ φ.ker, point s x = point s y → x = y) := by
  have disjoint {z : G} (hz : z ∈ Subgroup.zpowers (s : G)) (hk : z ∈ φ.ker) : z = 1 := by
    by_contra ne
    have le : Subgroup.zpowers (s : G) ≤ φ.ker :=
      (prime_generator order hz ne) ▸ Subgroup.zpowers_le.mpr hk
    exact nz (le (Subgroup.mem_zpowers _))
  constructor
  · intro x
    have hx : φ x ∈ Subgroup.zpowers (φ s) := by rw [zpowers_eq_top_of_prime_card c nz]; trivial
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨((s:G)^j)⁻¹*x,?_,(pt_eq s _ _).mpr ?_⟩
    · rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hj,inv_mul_cancel]
    · rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
      exact Subgroup.zpow_mem_zpowers _ _
  · intro x hx y hy eq
    exact (mul_inv_eq_one.mp (disjoint ((pt_eq _ _ _).mp eq)
      (φ.ker.mul_mem hy (φ.ker.inv_mem hx)))).symm

theorem char_move (c : Nat.card C = p) (φ : G →* C) {s : S}
    (nz : φ s ≠ 1) (u : G) : ∃ t ∈ Subgroup.zpowers (s : G), t*u ∈ φ.ker := by
  have hx : (φ u)⁻¹ ∈ Subgroup.zpowers (φ s) := by rw [zpowers_eq_top_of_prime_card c nz]; trivial
  obtain ⟨i,h⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact ⟨(s:G)^i,Subgroup.zpow_mem_zpowers _ _,by rw [MonoidHom.mem_ker,map_mul,map_zpow,h,inv_mul_cancel]⟩

end Gillibert.Abelian
end

section
/- Choosing a hyperplane which contains at most one label. -/
namespace Gillibert.Abelian
open scoped Classical
open Finset Module
variable {T V F : Type} [Fintype T] [Field F] [Fintype F] [AddCommGroup V] [Module F V]

/- At each index where g is nonzero at most one member of the pencil vanishes. -/
omit [Fintype T] in
theorem sum_pencil (u : T → V) (f g : V →ₗ[F] F) (s : Finset T)
    (h : ∀ i ∈ s, g (u i) ≠ 0) :
    ∑ c : F, (s.filter fun i => (f+c • g) (u i) = 0).card ≤ s.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ s, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.card_filter]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at ea eb
      exact mul_right_cancel₀ (h i hi) (add_left_cancel (ea.trans eb.symm))
    _ = _ := by simp

theorem dual_avoids_two (F : Type) [Field F] [Module F V] {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : V →ₗ[F] F, g x ≠ 0 ∧ g y ≠ 0 := by
  obtain ⟨f,fx⟩ := Projective.exists_dual_ne_zero F hx
  obtain ⟨g,gy⟩ := Projective.exists_dual_ne_zero F hy
  by_cases fy : f y = 0
  · by_cases gx : g x = 0
    · exact ⟨f+g, by simp [gx,fx], by simp [fy,gy]⟩
    exact ⟨g,gx,gy⟩
  exact ⟨f,fx,fy⟩

theorem one_zero (F : Type) [Field F] [Fintype F] [Module F V] [Finite V]
    (u : T → V) (nz : ∀ i, u i ≠ 0) (small : Fintype.card T < 2 * Fintype.card F) :
    ∃ f : V →ₗ[F] F, ∀ i j, f (u i) = 0 → f (u j) = 0 → i = j := by
  let Z (f : V →ₗ[F] F) := univ.filter (fun i => f (u i) = 0)
  have : Finite (V →ₗ[F] F) := DFunLike.finite _
  obtain ⟨f,hf⟩ := Finite.exists_min (fun f => (Z f).card)
  refine ⟨f,?_⟩
  intro i j fi fj
  by_contra ne
  obtain ⟨g,gi,gj⟩ := dual_avoids_two F (nz i) (nz j)
  let s := univ.filter (fun i => g (u i) ≠ 0)
  have both : 2 ≤ ((Z f) ∩ s).card := by
    have le : ({i,j} : Finset T) ⊆ Z f ∩ s := by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · simp [Z,s,fi,gi]
      · simp [Z,s,fj,gj]
    simpa [ne] using Finset.card_le_card le
  have bound (c : F) : 2 ≤ (s.filter (fun i => (f+c • g) (u i) = 0)).card := by
    have eq : Z (f+c • g) \ s = Z f \ s := by
      ext i
      by_cases hg : g (u i) = 0 <;> simp [Z,s,hg]
    have eq' : Z (f+c • g) ∩ s = s.filter (fun i => (f+c • g) (u i) = 0) := by
      ext i; simp [Z,and_comm]
    have s₁ := Finset.card_inter_add_card_sdiff (Z f) s
    have s₂ := Finset.card_inter_add_card_sdiff (Z (f+c • g)) s
    rw [eq,eq'] at s₂
    have fm := hf (f+c • g)
    omega
  have le := (Finset.sum_le_sum (s := univ) (fun c _ => bound c)).trans
    ((sum_pencil u f g s (fun _ hi => (Finset.mem_filter.mp hi).2)).trans (Finset.card_le_univ s))
  exact small.not_ge (by simpa [Nat.mul_comm] using le)

/-- If no hyperplane avoids all labels, a chosen exceptional label b can
be extended by at most |T| - |F| labels to span all labels. -/
theorem small_spanning (u : T → V) (f : V →ₗ[F] F)
    (forced : ∀ g : V →ₗ[F] F, ∃ t, g (u t) = 0) (a b : T)
    (fb : f (u b) = 0) (nz : ∀ i, u i ≠ 0) (only : ∀ i, i ≠ b → f (u i) ≠ 0)
    (ab : a ≠ b) :
    ∃ X : Set T, a ∈ X ∧ b ∉ X ∧ X.ncard + Fintype.card F ≤ Nat.card T ∧
      ∀ t, u t ∈ Submodule.span F (insert (u b) (u '' X)) := by
  let P (X : Set T) := u b ∉ Submodule.span F (u '' X)
  have init : P {a} := by
    unfold P
    rw [Set.image_singleton]
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrArg f hc
    rw [map_smul,smul_eq_mul,fb] at this
    have cz := (mul_eq_zero.mp this).resolve_right (only a ab)
    exact nz b (hc.symm.trans (by simp [cz]))
  obtain ⟨X,hax,hx,hm⟩ := Finite.exists_le_maximal (p := P) init
  have nb : b ∉ X := fun e => hx (Submodule.subset_span ⟨b,e,rfl⟩)
  obtain ⟨g,gb,gv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show u b ∉ Submodule.span F (u '' X) from hx) inferInstance
  have zero (i) (hi : i ∈ X) : g (u i) = 0 := by
    have h : g (u i) ∈ (Submodule.span F (u '' X)).map g :=
      ⟨u i, Submodule.subset_span ⟨i,hi,rfl⟩,rfl⟩
    rw [gv] at h
    exact h
  choose t ht using fun c : F => forced (f + c • g)
  have nonzero (c : F) : g (u (t c)) ≠ 0 := by
    intro eq
    by_cases h : t c = b
    · exact gb (h ▸ eq)
    exact only _ h (by simpa [eq] using ht c)
  have outside (c : F) : t c ∈ Xᶜ := fun h => nonzero c (zero _ h)
  have inj : Function.Injective t := by
    intro i j h
    have e := ht i
    rw [h] at e
    have ee := e.trans (ht j).symm
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at ee
    exact mul_right_cancel₀ (nonzero j) (add_left_cancel ee)
  have le := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := Xᶜ) t
    (fun c _ => outside c) inj.injOn
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
  refine ⟨X,hax (Set.mem_singleton _),nb,(Nat.add_le_add_left le _).trans_eq
    (Set.ncard_add_ncard_compl X),?_⟩
  intro y
  let L := Submodule.span F (insert (u b) (u '' X))
  have sub : Submodule.span F (u '' X) ≤ L := Submodule.span_mono (Set.subset_insert _ _)
  by_cases yx : y ∈ X
  · exact sub (Submodule.subset_span ⟨y,yx,rfl⟩)
  have bad : ¬ P (insert y X) := fun h => yx (hm h (Set.subset_insert _ _) (Set.mem_insert _ _))
  have inSpan : u b ∈ Submodule.span F (insert (u y) (u '' X)) := by
    rw [← Set.image_insert_eq]; exact not_not.mp bad
  obtain ⟨c,z,hz,e⟩ := Submodule.mem_span_insert.mp inSpan
  have cn : c ≠ 0 := by
    intro h
    simp [h] at e
    exact hx (e.symm ▸ hz)
  have hb : u b ∈ L := Submodule.subset_span (Set.mem_insert _ _)
  rw [e] at hb
  have := L.smul_mem c⁻¹ (L.sub_mem hb (sub hz))
  simpa [cn] using this

end Gillibert.Abelian
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p : ℕ} [Fact p.Prime]

abbrev CharEval (G : Type) [Group G] (p : ℕ) :=
  (G →* Multiplicative (ZMod p)) → ZMod p

def evaluate (p : ℕ) (x : G) : CharEval G p :=
  fun χ => (χ x).toAdd

def dualCharacter (f : CharEval G p →ₗ[ZMod p] ZMod p) :
    G →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (f (evaluate p x))
  map_one' := by
    have h : evaluate p (1:G) = 0 := by ext; simp [evaluate]
    rw [h,map_zero];rfl
  map_mul' x y := by
    have h : evaluate p (x*y) = evaluate p x + evaluate p y := by ext; simp [evaluate]
    rw [h,map_add];rfl

variable [Finite G]

theorem detect (gp : IsPGroup p G) {M : Subgroup G} (co : IsCoatom M)
    {x : G} (out : x ∉ M) :
    ∃ χ : G →* Multiplicative (ZMod p), χ x ≠ 1 ∧ ∀ y ∈ M, χ y = 1 := by
  let C := insert x (M : Set G)
  have gen : ⊤ ≤ Subgroup.closure C := by
    have lt : M < Subgroup.closure C := by
      refine lt_iff_le_not_ge.mpr ⟨(fun _ hy => Subgroup.subset_closure (Set.mem_insert_of_mem _ hy)),?_⟩
      exact fun le => out (le (Subgroup.subset_closure (Set.mem_insert _ _)))
    rw [co.2 _ lt]
  have ess : Subgroup.closure (C \ {x}) ≠ ⊤ := by
    have le : Subgroup.closure (C \ {x}) ≤ M := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro y ⟨hy,hne⟩
      exact (Set.mem_insert_iff.mp hy).resolve_left hne
    exact fun h => co.1 (top_unique (h ▸ le))
  obtain ⟨χ,hx,h⟩ := Two.indicator_hom gp gen x ess
  refine ⟨χ,?_,fun y hy => h y (Set.mem_insert_of_mem _ hy) (fun e => out (e ▸ hy))⟩
  rw [hx]
  exact fun e => one_ne_zero (Multiplicative.ofAdd.injective e)

theorem eval_ne (gp : IsPGroup p G) {x : G} (out : x ∉ frattini G) :
    evaluate p x ≠ 0 := by
  have bad : ¬∀ M : Subgroup G, IsCoatom M → x ∈ M := by
    intro h
    apply out
    simp_rw [frattini,Order.radical,Subgroup.mem_iInf]
    exact h
  push Not at bad
  obtain ⟨M,co,ex⟩ := bad
  obtain ⟨χ,h,_⟩ := detect gp co ex
  exact fun e => h (Multiplicative.toAdd.injective (congrFun e χ))

theorem eval_spans (gp : IsPGroup p G) (gen : Subgroup.closure S = ⊤) (b : S) (X : Set S)
    (span : ∀ s : S, evaluate p (s : G) ∈ Submodule.span (ZMod p)
      (insert (evaluate p (b : G)) ((fun t : S => evaluate p (t : G)) '' X))) :
    ∀ L : Subgroup G, (b : G) ∈ L → (∀ t ∈ X, (t : G) ∈ L) → L = ⊤ := by
  intro L hb sub
  by_contra fail
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left fail
  have bad : ¬ S ⊆ M := fun incl => co.1 (top_unique (gen ▸ (Subgroup.closure_le _).mpr incl))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp bad
  obtain ⟨χ,nz,z⟩ := detect gp co out
  let K := LinearMap.ker (LinearMap.proj χ : CharEval G p →ₗ[ZMod p] ZMod p)
  have inside (y : G) (hy : y ∈ L) : evaluate p y ∈ K := by
    change (χ y).toAdd = 0
    rw [z y (le hy)];rfl
  have all : Submodule.span (ZMod p)
      (insert (evaluate p (b : G)) ((fun t : S => evaluate p (t : G)) '' X)) ≤ K := by
    refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨inside _ hb,?_⟩)
    rintro _ ⟨t,ht,rfl⟩
    exact inside _ (sub t ht)
  exact nz (Multiplicative.toAdd.injective (all (span ⟨x,hx⟩)))

theorem p_character [Nontrivial S] (hc : (gGraph G S).Connected)
    (gp : IsPGroup p G) (ord : ∀ s : S, orderOf (s : G) = p)
    (φ : G →* Multiplicative (ZMod p)) (nz : ∀ s : S, φ s ≠ 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have card : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)),Nat.card_eq_fintype_card,ZMod.card]
  have tr : Core.Transversal S (φ.ker : Set G) :=
    ⟨fun s => (Abelian.char_rep card φ (s:=s) (ord s) (nz s)).1,
      fun s x y hx hy => (Abelian.char_rep card φ (s:=s) (ord s) (nz s)).2 x hx y hy⟩
  exact p_transversal hc tr Fact.out (gp.to_subgroup _)

/-- A common character exists unless relatively few of the labels generate
the group, or one of the labels is invisible in the Frattini quotient. -/
theorem p_sparse [Nontrivial S] (hc : (gGraph G S).Connected)
    (gp : IsPGroup p G) (ord : ∀ s : S, orderOf (s : G) = p)
    (out : ∀ s : S, (s:G) ∉ frattini G) (small : Nat.card S < 2 * p)
    (large : ∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + p ≤ Nat.card S →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let _ := Fintype.ofFinite S
  let u := fun s : S => evaluate p (s:G)
  have nz : ∀ i, u i ≠ 0 := fun i => eval_ne gp (out i)
  by_cases forced : ∀ f : CharEval G p →ₗ[ZMod p] ZMod p, ∃ t, f (u t) = 0
  · have : Finite (G →* Multiplicative (ZMod p)) := DFunLike.finite _
    obtain ⟨f,hf⟩ := Abelian.one_zero (ZMod p) u nz (by rwa [ZMod.card,← Nat.card_eq_fintype_card])
    obtain ⟨b,fb⟩ := forced f
    have only (t : S) (ne : t ≠ b) : f (u t) ≠ 0 := fun h => ne (hf t b h fb)
    obtain ⟨a,ab⟩ := exists_ne b
    obtain ⟨X,ha,nb,le,span⟩ := Abelian.small_spanning u f forced a b fb nz only ab
    rw [ZMod.card] at le
    exact (large b X ⟨a,ha⟩ nb le (eval_spans gp (Core.generates hc) b X span)).elim
  push Not at forced
  obtain ⟨f,hf⟩ := forced
  exact p_character hc gp ord (dualCharacter f)
    (fun s he => hf s (Multiplicative.ofAdd.injective he))

theorem p_few [Nontrivial S] [Group.IsNilpotent G] (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = p)
    (out : ∀ s : S, (s:G) ∉ frattini G) (small : Nat.card S ≤ p) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have hp := (Fact.out : p.Prime)
  have gp := pgroup_of_tags hp (Core.generates hc) (fun s h => ord ⟨s,h⟩)
  apply p_sparse hc gp ord out (by have := hp.pos; omega)
  intro b X non _ le
  have := (Set.ncard_pos (Set.toFinite X)).mpr non
  omega

theorem p_minimal [Nontrivial S] [Group.IsNilpotent G] (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = p)
    (ess : ∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have gp := pgroup_of_tags (Fact.out : p.Prime) (Core.generates hc) (fun s h => ord ⟨s,h⟩)
  let _ := Fintype.ofFinite S
  have h (s : S) := Two.indicator_hom gp (Core.generates hc).ge s (ess s s.2)
  choose f fc fo using h
  apply p_character hc gp ord (∏ s : S, f s)
  intro x
  rw [MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [fc]
    exact fun e => one_ne_zero (Multiplicative.ofAdd.injective e)
  intro y _ hne
  exact fo y x x.2 (fun e => hne (Subtype.ext e.symm))




end
end Gillibert.Clique
end

section
/-! # A largest support spans the full family -/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert Module
open scoped Classical
noncomputable section

variable {T V F : Type} [Finite T] [Field F] [AddCommGroup V] [Module F V]

def lit (u : T → V) (f : V →ₗ[F] F) : Set T := {t | f (u t) ≠ 0}

theorem lit_spans (u : T → V) (f : V →ₗ[F] F)
    (best : ∀ g : V →ₗ[F] F, (lit u g).ncard ≤ (lit u f).ncard) :
    ∀ t, u t ∈ Submodule.span F (u '' lit u f) := by
  intro t
  by_contra miss
  obtain ⟨g,gt,gv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem miss inferInstance
  have preserve : lit u f ⊆ lit u (f+g) := by
    intro i hi
    have h : g (u i) ∈ (Submodule.span F (u '' lit u f)).map g :=
      ⟨u i,Submodule.subset_span ⟨i,hi,rfl⟩,rfl⟩
    rw [gv,Submodule.mem_bot] at h
    change (f+g) (u i) ≠ 0
    simpa [h] using (show f (u i) ≠ 0 from hi)
  have no : t ∉ lit u f := fun h => miss (Submodule.subset_span ⟨t,h,rfl⟩)
  have zero : f (u t) = 0 := not_not.mp no
  have good : t ∈ lit u (f+g) := by
    change (f+g) (u t) ≠ 0
    simpa [zero] using gt
  exact (Set.ncard_lt_ncard (show lit u f ⊂ lit u (f+g) from
    ⟨preserve,fun e => no (e good)⟩)).not_ge (best _)

theorem bright [Fintype F] [Finite V] (u : T → V) {n : ℕ}
    (small : n < 2 * Fintype.card F) (enough : n ≤ {t | u t ≠ 0}.ncard) :
    ∃ f : V →ₗ[F] F, n ≤ (lit u f).ncard + 1 ∧
      ∀ t, u t ∈ Submodule.span F (u '' lit u f) := by
  obtain ⟨M,sub,size⟩ := Set.exists_subset_card_eq enough
  let _ := Fintype.ofFinite M
  have ms : Fintype.card M < 2 * Fintype.card F := by
    rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  obtain ⟨g,hg⟩ := Abelian.one_zero F (fun t : M => u t) (fun t => sub t.2) ms
  have few : (M \ (M ∩ lit u g)).ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro i ⟨hi,ni⟩ j ⟨hj,nj⟩
    have z (x) (hx : x ∈ M) (no : x ∉ M ∩ lit u g) : g (u x) = 0 :=
      not_not.mp (fun h => no ⟨hx,h⟩)
    exact congrArg Subtype.val (hg ⟨i,hi⟩ ⟨j,hj⟩ (z _ hi ni) (z _ hj nj))
  have : Finite (V →ₗ[F] F) := DFunLike.finite _
  obtain ⟨f,best⟩ := Finite.exists_max (fun f : V →ₗ[F] F => (lit u f).ncard)
  refine ⟨f,?_,lit_spans u f best⟩
  have subs : M ∩ lit u g ⊆ M := Set.inter_subset_left
  have total := Set.ncard_sdiff_add_ncard_of_subset subs
  have upper : (M ∩ lit u g).ncard ≤ (lit u f).ncard :=
    (Set.ncard_le_ncard Set.inter_subset_right).trans (best g)
  omega

theorem basis_in (F : Type) [Field F] [Module F V] [Finite V] (u : T → V) {M : Set T}
    (all : ∀ t, u t ∈ Submodule.span F (u '' M))
    {d : ℕ} (rank : finrank F (Submodule.span F (Set.range u)) ≤ d) (low : d ≤ M.ncard) :
    ∃ B ⊆ M, B.ncard = d ∧ ∀ t, u t ∈ Submodule.span F (u '' B) := by
  let v : M → V := fun t => u t
  obtain ⟨J,a,inj,eq,line⟩ := exists_linearIndependent' F v
  have : Finite J := Finite.of_injective a inj
  let _ := Fintype.ofFinite J
  let key : J → T := fun i => a i
  have sub : Set.range key ⊆ M := by
    rintro _ ⟨i,rfl⟩
    exact (a i).2
  have sm : (Set.range key).ncard ≤ d := by
    rw [Set.ncard_range_of_injective (show Function.Injective key from
      Subtype.val_injective.comp inj),Nat.card_eq_fintype_card,← finrank_span_eq_card line,eq]
    refine le_trans (Submodule.finrank_mono (Submodule.span_mono ?_)) rank
    rintro _ ⟨i,rfl⟩
    exact ⟨i.1,rfl⟩
  obtain ⟨B,hb,bm,sz⟩ := Set.exists_subsuperset_card_eq sub sm low
  refine ⟨B,bm,sz,fun t => ?_⟩
  have ht := all t
  have e : u '' M = Set.range v := by ext; simp [v]
  rw [e,← eq] at ht
  refine Submodule.span_mono ?_ ht
  rintro _ ⟨i,rfl⟩
  exact ⟨key i,hb ⟨i,rfl⟩,rfl⟩



end
end Gillibert.General.Stencil
end

section
/-! # Prime-order systems with spare generators -/
namespace Gillibert.General.Stencil
open OMA.S_gillibert_ggraph_lovasz Gillibert Module
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p : ℕ} [Fact p.Prime]

def tags (S : Set G) (p : ℕ) (s : S) := Clique.evaluate p (s:G)

theorem usable_char (s : S) (ord : orderOf (s:G) = p)
    (φ : G →* Multiplicative (ZMod p)) (nz : φ s ≠ 1) : Usable φ.ker s := by
  have card : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)),Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨cover,unique⟩ := Abelian.char_rep (s := s) card φ ord nz
  apply Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr
  intro x
  obtain ⟨k,hk,e⟩ := cover x
  refine ⟨⟨k,hk⟩,(pt_eq _ _ _).mp e,?_⟩
  intro u hu
  exact Subtype.ext (unique u u.2 k hk (((pt_eq _ _ _).mpr hu).trans e.symm))

variable [Finite G]

theorem rank_bound (S : Set G) {D : Set G} (gen : Subgroup.closure D = ⊤) :
    finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (tags S p))) ≤ D.ncard := by
  let _ := Fintype.ofFinite D
  let v : D → Clique.CharEval G p := tags D p
  let W := Submodule.span (ZMod p) (Set.range v)
  let H : Subgroup G :=
    { carrier := {x | Clique.evaluate p x ∈ W}
      one_mem' := by
        have h : Clique.evaluate p (1:G) = 0 := by ext; simp [Clique.evaluate]
        change Clique.evaluate p (1:G) ∈ W
        exact h.symm ▸ W.zero_mem
      mul_mem' := fun {x y} hx hy => by
        have h : Clique.evaluate p (x*y) = Clique.evaluate p x + Clique.evaluate p y := by
          ext; simp [Clique.evaluate]
        change Clique.evaluate p (x*y) ∈ W
        exact h.symm ▸ W.add_mem hx hy
      inv_mem' := fun {x} hx => by
        have h : Clique.evaluate p x⁻¹ = -Clique.evaluate p x := by ext; simp [Clique.evaluate]
        change Clique.evaluate p x⁻¹ ∈ W
        exact h.symm ▸ W.neg_mem hx }
  have le : Subgroup.closure D ≤ H :=
    (Subgroup.closure_le _).mpr fun x hx => Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  have sub : Submodule.span (ZMod p) (Set.range (tags S p)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact le (gen ▸ Subgroup.mem_top (s:G))
  have : Finite (G →* Multiplicative (ZMod p)) := DFunLike.finite _
  refine (Submodule.finrank_mono sub).trans ?_
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact finrank_range_le_card v

theorem use_basis (hc : (gGraph G S).Connected)
    (gp : IsPGroup p G) (ord : ∀ s : S, orderOf (s:G) = p)
    (f : Clique.CharEval G p →ₗ[ZMod p] ZMod p) {B : Set S}
    (bm : B ⊆ lit (tags S p) f) (two : 2 ≤ B.ncard)
    (span : ∀ t, tags S p t ∈ Submodule.span (ZMod p) (tags S p '' B))
    (many : B.ncard + (p-1) ≤ (lit (tags S p) f).ncard) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨a,ha,b,hb,ab⟩ := (Set.one_lt_ncard (Set.toFinite B)).mp two
  let E := B \ {a}
  let φ := Clique.dualCharacter f
  have usable (s : S) (hs : s ∈ lit (tags S p) f) : Usable φ.ker s :=
    usable_char s (ord s) φ (fun e => hs (Multiplicative.ofAdd.injective e))
  have lead : Leads a E := by
    apply Clique.eval_spans gp (Core.generates hc) a E
    intro t
    refine Submodule.span_mono ?_ (span t)
    rintro _ ⟨s,hs,rfl⟩
    by_cases h : s = a
    · exact Set.mem_insert_iff.mpr (Or.inl (h ▸ rfl))
    exact Set.mem_insert_of_mem _ ⟨s,⟨hs,h⟩,rfl⟩
  refine active (Orderable.of_p (Fact.out : p.Prime) (gp.to_subgroup φ.ker)) lead
    ⟨b,hb,ab.symm⟩ (fun h => h.2 rfl) (usable a (bm ha))
    (fun s hs => usable s (bm hs.1)) ?_
  have cmp : (Subgroup.zpowers (a:G)).IsComplement' φ.ker := usable a (bm ha)
  rw [cmp.index_eq_card,Nat.card_zpowers,ord]
  have sub : lit (tags S p) f \ B ⊆ {t : S | t ≠ a ∧ t ∉ E ∧ Usable φ.ker t} := by
    rintro t ⟨h,n⟩
    exact ⟨fun e => n (e ▸ ha),fun e => n e.1,usable t h⟩
  have total := Set.ncard_sdiff_add_ncard_of_subset bm
  exact le_trans (by omega) (Set.ncard_le_ncard sub)

theorem plentiful (hc : (gGraph G S).Connected)
    (gp : IsPGroup p G) (ord : ∀ s : S, orderOf (s:G) = p)
    {d : ℕ} (two : 2 ≤ d) (low : d < p)
    (rank : finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (tags S p))) ≤ d)
    (extra : d + p ≤ {s : S | (s:G) ∉ frattini G}.ncard) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have enough : d + p ≤ {s | tags S p s ≠ 0}.ncard :=
    extra.trans (Set.ncard_le_ncard (fun _ h => Clique.eval_ne gp h))
  have : Finite (G →* Multiplicative (ZMod p)) := DFunLike.finite _
  obtain ⟨f,big,span⟩ := bright (F := ZMod p) (tags S p) (by rw [ZMod.card];omega) enough
  obtain ⟨B,hb,size,all⟩ := basis_in (ZMod p) (tags S p) span rank (by omega)
  exact use_basis hc gp ord f hb (by omega) all (by omega)

/-- A finite p-group generated by at most d elements. Among the tags at
least d+p are required to lie outside the Frattini subgroup. -/
theorem p_spares (hc : (gGraph G S).Connected)
    (gp : IsPGroup p G) (ord : ∀ s : S, orderOf (s:G) = p)
    {d : ℕ} (two : 2 ≤ d) (low : d < p)
    (D : Set G) (gen : Subgroup.closure D = ⊤) (few : D.ncard ≤ d)
    (extra : d + p ≤ {s : S | (s:G) ∉ frattini G}.ncard) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian :=
  plentiful hc gp ord two low ((rank_bound S gen).trans few) extra


end
end Gillibert.General.Stencil
end

section
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_coset [Fintype G] (s : S) (c : Cycles (s : G)) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) = c).card =
      orderOf (s : G) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Nat.card_zpowers]
  let A := Subgroup.zpowers (s : G)
  let _ := Fintype.ofFinite A
  change _ = Nat.card A
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have h (x : G) : (Quotient.mk _ x : Cycles (s:G)) = Quotient.mk _ z ↔ x*z⁻¹ ∈ A :=
    by rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]
  refine card_bij' (fun x hx => (⟨x*z⁻¹,(h x).mp (mem_filter.mp hx).2⟩ : A))
    (fun a _ => a.val*z) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by rw [mul_inv_cancel_right]; exact a.2)⟩
  · intro x _
    exact inv_mul_cancel_right _ _
  · intro a _
    exact Subtype.ext (mul_inv_cancel_right _ _)

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  let _ := Fintype.ofFinite (Cycles (s : G))
  let p := fun x : G => (Quotient.mk _ x : Cycles (s:G))
  rw [card_filter,← sum_fiberwise _ p]
  calc
    _ = ∑ c : Cycles (s : G), if c ∈ D then orderOf (s : G) else 0 := by
      apply sum_congr rfl
      intro c _
      have h : ∑ x ∈ univ.filter (fun x => p x = c), (if p x ∈ D then 1 else 0) =
          ∑ _x ∈ univ.filter (fun x => p x = c), (if c ∈ D then (1:ℕ) else 0) :=
        sum_congr rfl fun x hx => if_congr (by rw [(mem_filter.mp hx).2]) rfl rfl
      rw [h,sum_const,show (univ.filter fun x => p x = c).card = _ from count_coset s c]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) ≃ Cycles (t : G), ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  let R (c : Cycles (s:G)) (d : Cycles (t:G)) :=
    ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
  have pos := orderOf_pos (s : G)
  have hc : Nat.card (Cycles (s:G)) = Nat.card (Cycles (t:G)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [General.classes_mul_order,eq,General.classes_mul_order]
  suffices ∃ f, Function.Injective f ∧ ∀ x, R x (f x) by
    obtain ⟨f,inj,hf⟩ := this
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩),hf⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro D
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← count_layer s D,eq,← count_layer t]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

theorem layer_permutation [Finite G] (σ : Equiv.Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) (ne : ∀ s, σ s ≠ s) :
    ∃ f : Equiv.Perm (Vertex G S), ∀ v, (f v).1 = σ v.1 ∧ (gGraph G S).Adj v (f v) := by
  choose e he using fun s : S => layer_matching s (σ s) (ord s)
  refine ⟨Equiv.sigmaCongr σ e,?_⟩
  rintro ⟨s,c⟩
  exact ⟨rfl,(ne s).symm,he s c⟩


end Gillibert.Core
end

section
/- An interchangeable class of departures forms a complete bipartite graph
with its set of matched arrivals. Collapse each such class to a node,
then use the vertices of the original graph as arcs of a directed tour. -/
open scoped Classical
namespace Gillibert.Core
variable {V : Type} [Finite V]

theorem stable_iff (f : Equiv.Perm V) (P : V → Prop)
    (step : ∀ v, P (f v) → P v) (v : V) : P v ↔ P (f v) := by
  refine ⟨fun h => ?_,step v⟩
  let g : Subtype P → Subtype P := fun u => ⟨f.symm u.1, step _ (by simpa using u.2)⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.symm.injective
    (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective inj ⟨v,h⟩
  have e : f.symm w = v := congrArg Subtype.val hw
  rw [← e,f.apply_symm_apply]
  exact w.property

theorem switch_path [DecidableEq V] {A : Type} [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let l := fun v => c (f.symm v)
  have link : ∀ U : Set A, (∃ i, c i ∈ U) →
      (∀ i, c i ∈ U → l i ∈ U) → ∀ i, c i ∈ U := by
    rintro U ⟨i,hi⟩ back j
    let P := fun k => c k ∈ U
    refine linked P (stable_iff f P ?_) (fun x y e => by simp [P,e]) i j hi
    intro k hk
    simpa [l] using back (f k) hk
  obtain ⟨s,nd,all,chain⟩ := Directed.euler l c ⟨f,fun v => by simp [l]⟩ link
  refine path_of_order s ?_ (chain.imp ?_) nd all
  · intro e
    simpa [e] using all (Classical.arbitrary V)
  · intro i j h
    simpa using edge i (f.symm j) h


end Gillibert.Core
end

section
/- A cyclic schedule of layers works if all transitions but possibly one
are unions of complete bipartite components. The final arbitrary matching
does not break connectivity. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem square_of_permute {v w u q : Vertex G S} (e : v.1 = u.1) (e' : w.1 = q.1)
    (perm : (Subgroup.zpowers (v.1 : G) : Set G) * (Subgroup.zpowers (w.1 : G) : Set G) =
      (Subgroup.zpowers (w.1 : G) : Set G) * (Subgroup.zpowers (v.1 : G) : Set G))
    (vw : (gGraph G S).Adj v w) (uw : (gGraph G S).Adj u w) (uq : (gGraph G S).Adj u q) :
    (gGraph G S).Adj v q := by
  obtain ⟨ne,x,hvx,hwx⟩ := vw
  obtain ⟨_,y,huy,hwy⟩ := uw
  obtain ⟨_,z,huz,hqz⟩ := uq
  have a : z*y⁻¹ ∈ Subgroup.zpowers (v.1:G) := by
    rw [e]
    exact (pt_eq _ _ _).mp (((pt_rep_iff u _).mpr huy).trans
      ((pt_rep_iff u _).mpr huz).symm)
  have b : y*x⁻¹ ∈ Subgroup.zpowers (w.1:G) := (pt_eq _ _ _).mp
    (((pt_rep_iff w _).mpr hwx).trans ((pt_rep_iff w _).mpr hwy).symm)
  have ab : z*x⁻¹ ∈ (Subgroup.zpowers (q.1:G) : Set G) * (Subgroup.zpowers (v.1:G) : Set G) := by
    rw [← e',← perm]
    exact ⟨_,a,_,b,by group⟩
  have h := (adj_product v.1 q.1 x z).mpr ⟨e' ▸ ne,ab⟩
  rwa [(pt_rep_iff v _).mpr hvx,(pt_rep_iff q _).mpr hqz] at h

theorem ignore_one {T : Type} [Finite T] {σ : Equiv.Perm T}
    (cyc : σ.IsCycleOn Set.univ) (b : T) (P : T → Prop)
    (step : ∀ t, t ≠ b → (P t ↔ P (σ t))) (s t : T) : P s ↔ P t := by
  have all (r : T) : P r ↔ P (σ r) := by
    by_cases h : P b
    · exact stable_iff σ P (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).mpr hx) r
    · apply not_iff_not.mp
      exact stable_iff σ (fun v => ¬P v) (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).not.mpr hx) r
  obtain ⟨n,rfl⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ s) (Set.mem_univ t)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (all _)

theorem at_witness (P : Vertex G S → Prop)
    (same : ∀ x : G, ∀ s t : S, P (point s x) ↔ P (point t x))
    (hc : (gGraph G S).Connected) (v w : Vertex G S) (hv : P v) : P w := by
  have h := hc.preconnected v w
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hv
  | @tail a b _ adj ih =>
    obtain ⟨_,x,ha,hb⟩ := adj
    have e := same x a.1 b.1
    rw [(pt_rep_iff a _).mpr ha,(pt_rep_iff b _).mpr hb] at e
    exact e.mp ih

theorem path_of_schedule [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) (b : S)
    (perm : ∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  obtain ⟨f,hf⟩ := layer_permutation σ (fun s => General.equal_orders vt s (σ s)) ne
  let c (v : Vertex G S) := {w | w.1 = σ v.1 ∧ (gGraph G S).Adj v w}
  have sub (v u w : Vertex G S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    intro q hq
    refine ⟨e.symm ▸ hq.1,square_of_permute e (h.1.trans (by rw [e]; exact hq.1.symm))
      ?_ h.2 k.2 hq.2⟩
    rw [h.1]
    exact perm _ good
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color
  refine at_witness P ?_ hc
  intro x
  apply ignore_one cyc b
  intro s good
  let v := point s x
  let w := point (σ s) x
  let u := f.symm w
  have hw : w ∈ c v := ⟨rfl,adj_pt s (σ s) x (ne s).symm⟩
  have hw' : w ∈ c u := by
    have hu : f u ∈ c u := hf _
    rwa [show f u = w from f.apply_symm_apply w] at hu
  have e : v.1 = u.1 := σ.injective (hw.1.symm.trans hw'.1)
  have eq := Set.Subset.antisymm (sub u v w e.symm (e ▸ good) hw' hw) (sub v u w e good hw hw')
  have := (color v u eq).trans (matchP u)
  rwa [show f u = w from f.apply_symm_apply w] at this

theorem path_of_permute [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (perm : ∀ s t : S, (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact path_of_schedule hc vt σ cyc (Classical.arbitrary _) fun s _ => perm s _

theorem path_of_comm [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (comm : ∀ x y : G, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_permute hc vt
  intro s t
  ext x
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,comm _ _⟩


end Gillibert.Core
end

section
/-!
Directed cyclic layers in the sense of Maghsoudi, Marušič, Miraftab,
arXiv:2611.13415, Lemma 2.4. We work directly on a set with a group action.
The proof below shrinks the group by component potentials after removing
one orbit of arcs at a time.
-/

open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop}

/-- A directed graph with no sources or sinks whose underlying graph is connected. -/
structure Base (R : V → V → Prop) : Prop where
  out (x : V) : ∃ y, R x y
  back (y : V) : ∃ x, R x y
  linked (x y : V) : EqvGen R x y

def Stable (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ (g : G) {x y : V}, R x y → R (g • x) (g • y)

def Follows (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ {x y z : V}, R x y → R x z → ∃ g : G, g • y = z

def Semiregular (G V : Type) [Group G] [MulAction G V] : Prop :=
  ∀ g : G, ∀ x : V, g • x = x → ∀ y : V, g • y = y

structure Layers (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop
    extends Base R where
  stable : Stable G R
  follows : Follows G R

def Deterministic (R : V → V → Prop) : Prop :=
  ∀ {x y z : V}, R x y → R x z → y = z

/-- A spanning directed cycle contained in R, allowing one- and two-vertex cycles. -/
def Tour (R : V → V → Prop) : Prop :=
  ∃ T : V → V → Prop, T ≤ R ∧ Base T ∧ Deterministic T

theorem Tour.mono (h : Tour T) (sub : T ≤ R) : Tour R := by
  obtain ⟨U,ut,base,det⟩ := h
  exact ⟨U,ut.trans sub,base,det⟩

theorem equiv_of_arcs {W : Type} {S : W → W → Prop} (f : V → W)
    (h : ∀ {x y}, R x y → EqvGen S (f x) (f y)) {x y : V} (path : EqvGen R x y) :
    EqvGen S (f x) (f y) := by
  induction path with
  | rel x y e => exact h e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem Stable.walk (h : Stable G R) (g : G) {x y : V} (path : EqvGen R x y) :
    EqvGen R (g • x) (g • y) :=
  equiv_of_arcs (g • ·) (fun {_ _} e => .rel _ _ (h g e)) path

theorem fix_iff (U : V → Prop) (h : ∀ {x y}, R x y → (U x ↔ U y))
    {x y : V} (w : EqvGen R x y) : U x ↔ U y := by
  induction w with
  | rel x y e => exact h e
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- A component stabilizer in a group preserving a relation. -/
def componentGroup (x : V) (h : Stable G R) : Subgroup G where
  carrier := {g | EqvGen R x (g • x)}
  one_mem' := by simpa using EqvGen.refl (r := R) x
  mul_mem' := by
    intro g k hg hk
    simpa [mul_smul] using EqvGen.trans _ _ _ hg (h.walk g hk)
  inv_mem' := by
    intro g hg
    simpa using EqvGen.symm _ _ (h.walk g⁻¹ hg)

theorem component_mem (x : V) (h : Stable G R) {g k : G}
    (eq : EqvGen R (g • x) (k • x)) : g⁻¹*k ∈ componentGroup x h := by
  change EqvGen R x ((g⁻¹*k) • x)
  simpa [mul_smul] using h.walk g⁻¹ eq

/-- Every component of a spanning subgraph with an outgoing arc at each
vertex meets every orbit of the original action. -/
theorem covers_components (h : Layers G R) (sub : T ≤ R) (stable : Stable G T)
    (out : ∀ x, ∃ y, T x y) (x y : V) : ∃ g : G, EqvGen T (g • x) y := by
  let U := fun z : V => ∃ g : G, EqvGen T (g • x) z
  have invariant (z : V) (k : G) : U z ↔ U (k • z) := by
    constructor
    · rintro ⟨g,e⟩
      exact ⟨k*g,by simpa [mul_smul] using stable.walk k e⟩
    · rintro ⟨g,e⟩
      exact ⟨k⁻¹*g,by simpa [mul_smul] using stable.walk k⁻¹ e⟩
  have steps : ∀ {a b : V}, R a b → (U a ↔ U b) := by
    intro a b e
    obtain ⟨c,f⟩ := out a
    obtain ⟨k,rfl⟩ := h.follows (sub a c f) e
    refine Iff.trans ?_ (invariant c k)
    exact ⟨fun ⟨g,t⟩ => ⟨g,.trans _ _ _ t (.rel _ _ f)⟩,
      fun ⟨g,t⟩ => ⟨g,.trans _ _ _ t (.symm _ _ (.rel _ _ f))⟩⟩
  exact (fix_iff U steps (h.linked x y)).mp ⟨1,by simpa using EqvGen.refl (r := T) x⟩

theorem linked_of_component_top (x : V) (h : Stable G R)
    (cover : ∀ y, ∃ g : G, EqvGen R (g • x) y)
    (full : componentGroup x h = ⊤) : ∀ a b, EqvGen R a b := by
  have all (y : V) : EqvGen R x y := by
    obtain ⟨g,t⟩ := cover y
    have hg : g ∈ componentGroup x h := full ▸ Subgroup.mem_top g
    exact .trans _ _ _ hg t
  exact fun a b => .trans _ _ _ (.symm _ _ (all a)) (all b)

end Gillibert.Two.Layer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {P W : Subgroup G} {p : ℕ}

def FixGenerated (W : Subgroup G) (V : Type) [MulAction G V] : Prop :=
  ∀ L : Subgroup G, (∀ g ∈ W, ∀ v : V, g • v = v → g ∈ L) → W ≤ L

theorem Semiregular.mono (h : Semiregular P V) (le : W ≤ P) : Semiregular W V :=
  fun g => h ⟨g,le g.2⟩

theorem semi_bot : Semiregular (⊥ : Subgroup G) V := by
  intro g _ _ v
  rw [Subgroup.smul_def,Subgroup.mem_bot.mp g.2,one_smul]

theorem semi_kernel (h : Semiregular P V) :
    Semiregular (P ⊔ (toPermHom G V).ker : Subgroup G) V := by
  intro g x e y
  rw [Subgroup.smul_def] at e ⊢
  obtain ⟨a,ha,b,hb,m⟩ := Subgroup.mem_sup_of_normal_right.mp g.2
  have trivial (z : V) : b • z = z := Equiv.ext_iff.mp (MonoidHom.mem_ker.mp hb) z
  rw [← m,mul_smul,trivial] at e ⊢
  exact h ⟨a,ha⟩ x e y

theorem power_witness {v : V} (n : ℕ) {g : G}
    (mem : g ∈ W) (fix : g • v = v) (bad : ∃ y : V, g • y ≠ y) (pow : g^(p^n) = 1) :
    ∃ w ∈ W, w • v = v ∧ (∃ y : V, w • y ≠ y) ∧ w^p ∈ (toPermHom G V).ker := by
  induction n generalizing g with
  | zero =>
    simp at pow
    obtain ⟨y,e⟩ := bad
    exact (e (by rw [pow,one_smul])).elim
  | succ n ih =>
    by_cases h : g^p ∈ (toPermHom G V).ker
    · exact ⟨g,mem,fix,bad,h⟩
    have fix' : g^p • v = v := mem_stabilizer_iff.mp ((stabilizer G v).pow_mem fix _)
    have bad' : ∃ y : V, g^p • y ≠ y := by
      by_contra! contra
      exact h (MonoidHom.mem_ker.mpr (Equiv.ext contra))
    rw [pow_succ',pow_mul] at pow
    exact ih (W.pow_mem mem _) fix' bad' pow

theorem central_step [Finite G] [Fact p.Prime] (gp : IsPGroup p P)
    (bad : ¬ Semiregular P V) :
    ∃ n : ℕ, ¬ Semiregular (P.lowerCentralSeries n) V ∧
      Semiregular (P.lowerCentralSeries (n+1)) V := by
  obtain ⟨m,e⟩ := (P.isNilpotent_iff_lowerCentralSeries).mp gp.isNilpotent
  have some : ∃ n, Semiregular (P.lowerCentralSeries n) V :=
    ⟨m,by rw [e]; exact semi_bot⟩
  have nz : Nat.find some ≠ 0 := by
    intro eq
    have h := Nat.find_spec some
    rw [eq,Subgroup.lowerCentralSeries_zero] at h
    exact bad h
  let n := Nat.find some - 1
  have hn : n + 1 = Nat.find some := Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)
  exact ⟨n,Nat.find_min some (show n < Nat.find some by omega),by rw [hn]; exact Nat.find_spec some⟩

theorem closure_powers {D : Subgroup G} [D.Normal] {u : G} (up : u^p ∈ D)
    (comm : ⁅Subgroup.normalClosure {u},Subgroup.normalClosure {u}⁆ ≤ D)
    (w : G) (hw : w ∈ Subgroup.normalClosure {u}) : w^p ∈ D := by
  let q := QuotientGroup.mk' D
  suffices q w ^ p = 1 by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← QuotientGroup.mk'_apply D,map_pow]
    exact this
  change w ∈ Subgroup.closure (Group.conjugatesOfSet {u}) at hw
  induction hw using Subgroup.closure_induction with
  | one => simp
  | mem z hz =>
    obtain ⟨a,ha,e⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp e
    rw [← map_pow,conj_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.Normal.conj_mem inferInstance _ up _)
  | mul x y hx hy ix iy =>
    have c : Commute (q x) (q y) := by
      rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (comm (Subgroup.commutator_mem_commutator hx hy))
    rw [map_mul,c.mul_pow,ix,iy,one_mul]
  | inv x _ ih => rw [map_inv,inv_pow,ih,inv_one]

/-- At the last obstructed step of the lower central series, take the
normal closure of a stabilizer element whose action has order p. -/
theorem exists_section [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (bad : ¬ Semiregular P V) :
    ∃ W D : Subgroup G, W.Normal ∧ W ≤ P ∧ ¬ Semiregular W V ∧ FixGenerated W V ∧
      D ≤ W ∧ Semiregular D V ∧ ⁅W,P⁆ ≤ D ∧ ∀ w ∈ W, w^p ∈ D := by
  obtain ⟨n,fail,ok⟩ := central_step gp bad
  let L := P.lowerCentralSeries n
  let U := P.lowerCentralSeries (n+1) ⊔ (toPermHom G V).ker
  have lp : L ≤ P := P.lowerCentralSeries_le_self n
  unfold Semiregular at fail
  push Not at fail
  obtain ⟨g,v,fix,y,move⟩ := fail
  obtain ⟨m,pow⟩ := gp ⟨g,lp g.2⟩
  obtain ⟨u,hu,uv,⟨z,uz⟩,up⟩ := power_witness (p := p) m g.2
    (show (g:G) • v = v from fix) ⟨y,move⟩ (congrArg P.subtype pow)
  let W := Subgroup.normalClosure {u}
  have uw : u ∈ W := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have wl : W ≤ L := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hu)
  have wp := wl.trans lp
  have cu : ⁅W,P⁆ ≤ U := (Subgroup.commutator_mono wl le_rfl).trans le_sup_left
  refine ⟨W,W ⊓ U,inferInstance,wp,fun h => uz (h ⟨u,uw⟩ v uv z),?_,inf_le_left,
    (semi_kernel ok).mono inf_le_right,le_inf (Subgroup.commutator_le_left _ _) cu,?_⟩
  · intro K k
    unfold W
    apply (Subgroup.closure_le _).mpr
    intro a ha
    have aw : a ∈ W := Subgroup.conjugatesOfSet_subset_normalClosure ha
    obtain ⟨b,hb,e⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp hb
    obtain ⟨x,rfl⟩ := isConj_iff.mp e
    apply k _ aw (x • v)
    simp only [mul_smul,inv_smul_smul,uv]
  · intro w hw
    exact ⟨W.pow_mem hw _,closure_powers
      (show u^p ∈ U from (show (toPermHom G V).ker ≤ U from le_sup_right) up)
      ((Subgroup.commutator_mono le_rfl wp).trans cu) w hw⟩

end Gillibert.Two.Layer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {P W N D : Subgroup G} {p : ℕ}

def Transitive (G V : Type) [Group G] [MulAction G V] : Prop :=
  ∀ x y : V, ∃ g : G, g • x = y

def AtMostTwo (P : Subgroup G) (V : Type) [MulAction G V] : Prop :=
  ∃ x y : V, ∀ z, z ∈ orbit P x ∨ z ∈ orbit P y

theorem Semiregular.card (h : Semiregular N V) (x y : V) :
    (orbit N x).ncard = (orbit N y).ncard := by
  have eq : stabilizer N x = stabilizer N y := by
    ext g
    rw [mem_stabilizer_iff,mem_stabilizer_iff]
    exact ⟨fun e => h g x e y,fun e => h g y e x⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_congr (orbitEquivQuotientStabilizer N x),
    Nat.card_congr (orbitEquivQuotientStabilizer N y),eq]

theorem normal_orbit [h : W.Normal] (g : G) (x : V) :
    (fun z : V => g • z) '' orbit W x = orbit W (g • x) := by
  ext y
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨⟨_,h.conj_mem _ w.2 g⟩,by simp [Subgroup.smul_def,mul_smul]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨⟨_,h.conj_mem' _ w.2 g⟩,rfl⟩,by simp [Subgroup.smul_def,mul_smul]⟩

theorem normal_card [W.Normal] (tr : Transitive G V) (x y : V) :
    (orbit W x).ncard = (orbit W y).ncard := by
  obtain ⟨g,rfl⟩ := tr x y
  rw [← normal_orbit]
  exact (Set.ncard_image_of_injective _ (fun _ _ h => smul_left_cancel g h)).symm

theorem orbit_sub (le : N ≤ W) (x : V) : orbit N x ⊆ orbit W x := by
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨n,le n.2⟩,rfl⟩

/-- N and the W-stabilizer of a vertex together. -/
def fiber (N W : Subgroup G) (x : V) := N ⊔ W ⊓ stabilizer G x

theorem fiber_smul [h : W.Normal] (comm : ⁅W,P⁆ ≤ N)
    (x : V) (g : P) : fiber N W (g • x) ≤ fiber N W x := by
  refine sup_le le_sup_left ?_
  rintro w ⟨hw,fix⟩
  have f : (g:G)⁻¹*w*g ∈ W ⊓ stabilizer G x := by
    refine ⟨h.conj_mem' _ hw _,mem_stabilizer_iff.mpr ?_⟩
    change w • ((g:G) • x) = (g:G) • x at fix
    rw [mul_smul,mul_smul,fix,inv_smul_smul]
  have c := comm (Subgroup.commutator_mem_commutator hw (P.inv_mem g.2))
  have m := (fiber N W x).mul_mem ((show N ≤ fiber N W x from le_sup_left) c)
    ((show W ⊓ stabilizer G x ≤ fiber N W x from le_sup_right) f)
  simpa [commutatorElement_def,mul_assoc] using m

theorem orbit_of_fiber (nw : N ≤ W) (norm : W ≤ Subgroup.normalizer (N : Set G))
    {x : V} (full : W ≤ fiber N W x) : orbit N x = orbit W x := by
  refine Set.Subset.antisymm (orbit_sub nw x) ?_
  rintro _ ⟨w,rfl⟩
  have m : (w:G) ∈ (↑(N ⊔ W ⊓ stabilizer G x) : Set G) := full w.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ (inf_le_left.trans norm)] at m
  obtain ⟨a,ha,b,hb,e⟩ := m
  refine ⟨⟨a,ha⟩,?_⟩
  have bx : b • x = x := hb.2
  change a • x = (w:G) • x
  change a*b = (w:G) at e
  rw [← e,mul_smul,bx]

theorem outside_two {U L : Subgroup G} (h : ¬ W ≤ U) (k : ¬ W ≤ L) :
    ∃ w ∈ W, w ∉ U ∧ w ∉ L := by
  obtain ⟨x,hx,xu⟩ := Set.not_subset.mp h
  obtain ⟨y,hy,yl⟩ := Set.not_subset.mp k
  by_cases xl : x ∈ L
  · by_cases yu : y ∈ U
    · exact ⟨x*y,W.mul_mem hx hy,fun e => xu ((U.mul_mem_cancel_right yu).mp e),
        fun e => yl ((L.mul_mem_cancel_left xl).mp e)⟩
    · exact ⟨y,hy,yu,yl⟩
  · exact ⟨x,hx,xu,xl⟩

theorem prime_step {U : Subgroup G} (hp : p.Prime) {w : G} (out : w ∉ U)
    (pow : w^p ∈ N) (le : N ≤ U) {i : ℕ} (wi : w^i ∈ U) : w^i ∈ N := by
  by_cases dvd : p ∣ i
  · obtain ⟨k,rfl⟩ := dvd
    rw [pow_mul]
    exact N.pow_mem pow _
  have cop := hp.coprime_iff_not_dvd.mpr dvd
  have e : (1:ℤ) = p * p.gcdA i + i * p.gcdB i := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  exfalso
  apply out
  have t := U.mul_mem (U.zpow_mem (le pow) (p.gcdA i)) (U.zpow_mem wi (p.gcdB i))
  rwa [← zpow_natCast w p,← zpow_natCast w i,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one] at t

theorem enlarge_semi [Finite G] (hp : p.Prime) (semi : Semiregular N V)
    (nw : N ≤ W) (norm : W ≤ Subgroup.normalizer (N : Set G))
    {w : G} (hw : w ∈ W) (out : ∀ x : V, w ∉ fiber N W x) (pow : w^p ∈ N) :
    Semiregular (N ⊔ Subgroup.zpowers w : Subgroup G) V := by
  intro g x fix
  have gg : (g:G) ∈ W := (sup_le nw (Subgroup.zpowers_le.mpr hw)) g.2
  have gf : (g:G) ∈ fiber N W x := (show W ⊓ stabilizer G x ≤ fiber N W x from le_sup_right)
    ⟨gg,fix⟩
  have m : (g:G) ∈ (↑(N ⊔ Subgroup.zpowers w) : Set G) := g.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ ((Subgroup.zpowers_le.mpr hw).trans norm)] at m
  obtain ⟨a,ha,b,hb,e⟩ := m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hb)
  have nf : N ≤ fiber N W x := le_sup_left
  rw [← e] at gf
  have wi := ((fiber N W x).mul_mem_cancel_left (nf ha)).mp gf
  have gn : (g:G) ∈ N := e ▸ N.mul_mem ha (prime_step hp (out x) pow nf wi)
  exact semi ⟨g,gn⟩ x fix

/-- In a central elementary abelian section, at most two stabilizer images
of the same size admit a common complement. The preimage N acts
semiregularly and has the same orbits as W. -/
theorem common_subgroup [Finite G] [Finite V] [W.Normal] (hp : p.Prime)
    (tr : Transitive G V) (two : AtMostTwo P V) (wp : W ≤ P)
    (dw : D ≤ W) (sd : Semiregular D V) (comm : ⁅W,P⁆ ≤ D) (pow : ∀ w ∈ W, w^p ∈ D) :
    ∃ N : Subgroup G, N ≤ W ∧ Semiregular N V ∧ ∀ x : V, orbit N x = orbit W x := by
  let Good := fun A : Subgroup G => A ≤ W ∧ Semiregular A V
  have base : Good D := ⟨dw,sd⟩
  obtain ⟨N,dn,⟨nw,sn⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have cn := comm.trans dn
  have norm : W ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mpr ((Subgroup.commutator_mono nw wp).trans cn)
  obtain ⟨x,y,cover⟩ := two
  have one : ∃ v : V, W ≤ fiber N W v := by
    by_contra! h
    obtain ⟨w,hw,hx,hy⟩ := outside_two (h x) (h y)
    have out (z : V) : w ∉ fiber N W z := by
      intro hz
      rcases cover z with ⟨g,rfl⟩ | ⟨g,rfl⟩
      · exact hx (fiber_smul cn x g hz)
      · exact hy (fiber_smul cn y g hz)
    have j : Good (N ⊔ Subgroup.zpowers w) :=
      ⟨sup_le nw (Subgroup.zpowers_le.mpr hw),enlarge_semi hp sn nw norm hw out (dn (pow w hw))⟩
    have le := max j le_sup_left
    exact hx ((show N ≤ fiber N W x from le_sup_left) ((Subgroup.zpowers_le.mp (le_sup_right.trans le))))
  obtain ⟨v,hv⟩ := one
  refine ⟨N,nw,sn,fun z => Set.eq_of_subset_of_ncard_le (orbit_sub nw z) ?_⟩
  rw [sn.card z v,normal_card (W := W) tr z v,orbit_of_fiber nw norm hv]

end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W : Subgroup G} {R : V → V → Prop} {q : V → Y}

structure Projection (W : Subgroup G) (q : V → Y) : Prop where
  onto : Function.Surjective q
  act (g : G) (x : V) : q (g • x) = g • q x
  fibers (x y : V) : q x = q y ↔ x ∈ orbit W y

theorem exists_projection (V : Type) [MulAction G V] (W : Subgroup G) [W.Normal] :
    ∃ (Y : Type) (_ : MulAction G Y) (q : V → Y), Projection W q := by
  let Q := orbitRel.Quotient W V
  let q : V → Q := Quotient.mk _
  have well (g : G) {x y : V} (h : orbitRel W V x y) :
      orbitRel W V (g • x) (g • y) := by
    apply orbitRel_apply.mpr
    rw [← normal_orbit]
    exact ⟨x,orbitRel_apply.mp h,rfl⟩
  let a : MulAction G Q := {
    smul := fun g => Quotient.map (g • ·) (fun _ _ h => well g h)
    one_smul := by
      intro x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep x
      exact congrArg q (one_smul _ v)
    mul_smul := by
      intro g k x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep x
      exact congrArg q (mul_smul g k v) }
  exact ⟨Q,a,q,Quotient.exists_rep,fun _ _ => rfl,fun _ _ => Quotient.eq.trans orbitRel_apply⟩

theorem Projection.card_lt [Finite V] (proj : Projection W q) (bad : ¬ Semiregular W V) :
    Nat.card Y < Nat.card V := by
  have le := Nat.card_le_card_of_surjective q proj.onto
  refine lt_of_le_of_ne le ?_
  intro h
  have bij := (Nat.bijective_iff_surjective_and_card q).mpr ⟨proj.onto,h.symm⟩
  exact bad (fun g _ _ y => bij.1 ((proj.fibers _ _).mpr ⟨g,rfl⟩))

theorem Projection.transitive (proj : Projection W q) (tr : Transitive G V) :
    Transitive G Y := by
  intro x y
  obtain ⟨a,rfl⟩ := proj.onto x
  obtain ⟨b,rfl⟩ := proj.onto y
  obtain ⟨g,rfl⟩ := tr a b
  exact ⟨g,(proj.act _ _).symm⟩

theorem Projection.two (proj : Projection W q) (two : AtMostTwo P V) : AtMostTwo P Y := by
  obtain ⟨a,b,t⟩ := two
  refine ⟨q a,q b,?_⟩
  intro z
  obtain ⟨v,rfl⟩ := proj.onto z
  rcases t v with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact Or.inl ⟨g,(proj.act g _).symm⟩
  · exact Or.inr ⟨g,(proj.act g _).symm⟩

def imageRel (q : V → Y) (R : V → V → Prop) (x y : Y) : Prop :=
  ∃ a b : V, q a = x ∧ q b = y ∧ R a b

theorem Projection.image_stable (proj : Projection W q) (s : Stable G R) :
    Stable G (imageRel q R) := by
  rintro g _ _ ⟨a,b,rfl,rfl,e⟩
  exact ⟨g • a,g • b,proj.act _ _,proj.act _ _,s g e⟩

theorem Projection.quot_eq (proj : Projection W q) (g : W) (x : V) :
    q (g • x) = q x := (proj.fibers _ _).mpr ⟨g,rfl⟩

theorem Projection.preimage_out (proj : Projection W q) (s : Stable G R)
    {a : V} {z : Y} (e : imageRel q R (q a) z) : ∃ b, R a b ∧ q b = z := by
  obtain ⟨b,c,h,rfl,t⟩ := e
  obtain ⟨g,rfl⟩ := (proj.fibers _ _).mp h.symm
  exact ⟨g • c,s g t,proj.quot_eq g c⟩

theorem Projection.preimage_back (proj : Projection W q) (s : Stable G R)
    {b : V} {z : Y} (e : imageRel q R z (q b)) : ∃ a, R a b ∧ q a = z := by
  obtain ⟨a,c,rfl,h,t⟩ := e
  obtain ⟨g,rfl⟩ := (proj.fibers _ _).mp h.symm
  exact ⟨g • a,s g t,proj.quot_eq g a⟩

theorem Projection.image_base (proj : Projection W q) (h : Base R) : Base (imageRel q R) where
  out x := by
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,e⟩ := h.out a
    exact ⟨q b,a,b,rfl,rfl,e⟩
  back y := by
    obtain ⟨b,rfl⟩ := proj.onto y
    obtain ⟨a,e⟩ := h.back b
    exact ⟨q a,a,b,rfl,rfl,e⟩
  linked x y := by
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,rfl⟩ := proj.onto y
    exact equiv_of_arcs q (fun {u v} e => .rel _ _ ⟨u,v,rfl,rfl,e⟩) (h.linked a b)

theorem Projection.image_layers (proj : Projection W q) (s : Stable G R)
    (h : Layers P R) : Layers P (imageRel q R) where
  toBase := proj.image_base h.toBase
  stable := fun g => proj.image_stable s g.1
  follows := by
    intro x y z xy xz
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,e,rfl⟩ := proj.preimage_out s xy
    obtain ⟨c,f,rfl⟩ := proj.preimage_out s xz
    obtain ⟨g,rfl⟩ := h.follows e f
    exact ⟨g,(proj.act g _).symm⟩

end Gillibert.Two.Layer
end

section
open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop} {x y : V}

def SameArc (G : Type) [Group G] [MulAction G V] (x y a b : V) : Prop :=
  ∃ g : G, g • x = a ∧ g • y = b

def eraseOrbit (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) (x y : V) :
    V → V → Prop := fun a b => R a b ∧ ¬ SameArc G x y a b

theorem SameArc.smul (g : G) {a b : V} (t : SameArc G x y a b) :
    SameArc G x y (g • a) (g • b) := by
  obtain ⟨k,rfl,rfl⟩ := t
  exact ⟨g*k,mul_smul _ _ _,mul_smul _ _ _⟩

theorem Semiregular.equal (h : Semiregular G V) {a b : G} {x : V} (e : a • x = b • x)
    (y : V) : a • y = b • y := by
  apply smul_left_cancel a⁻¹
  rw [inv_smul_smul,← mul_smul]
  exact (h _ x (by rw [mul_smul,← e,inv_smul_smul]) y).symm

theorem stable_erase (h : Stable G R) (x y : V) : Stable G (eraseOrbit G R x y) := by
  intro g a b e
  refine ⟨h g e.1,fun t => e.2 ?_⟩
  simpa using t.smul g⁻¹

theorem regular_erase (h : Layers G R) (free : Semiregular G V)
    (hy : R x y) {z : V} (hz : R x z) (ne : y ≠ z) :
    (∀ a, ∃ b, eraseOrbit G R x y a b) ∧ (∀ b, ∃ a, eraseOrbit G R x y a b) := by
  let T := eraseOrbit G R x y
  have stable := stable_erase h.stable x y
  have remain : T x z := by
    refine ⟨hz,?_⟩
    rintro ⟨g,e,f⟩
    exact ne ((free g x e y).symm.trans f)
  constructor
  · intro a
    obtain ⟨b,e⟩ := h.out a
    by_cases t : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := t
      exact ⟨g • z,stable g remain⟩
    · exact ⟨b,e,t⟩
  · intro b
    obtain ⟨a,e⟩ := h.back b
    by_cases t : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := t
      obtain ⟨k,hk⟩ := h.follows hz hy
      exact ⟨g • k • x,stable g (by simpa only [hk] using stable k remain)⟩
    · exact ⟨a,e,t⟩

theorem eq_of_arcs {W : Type} (f : V → W)
    (h : ∀ {a b}, T a b → f a = f b) {a b : V} (e : EqvGen T a b) : f a = f b := by
  induction e with
  | rel x y e => exact h e
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- Descend the coloring by components to a quotient of the acting group. -/
theorem coloring (x : V) (s : Stable G T)
    (cover : ∀ y, ∃ g : G, EqvGen T (g • x) y)
    (M : Subgroup G) [M.Normal] (le : componentGroup x s ≤ M) :
    ∃ f : V → G ⧸ M, (∀ g : G, ∀ v, f (g • v) = (QuotientGroup.mk' M) g * f v) ∧
      ∀ a b, T a b → f a = f b := by
  choose t path using cover
  let q := QuotientGroup.mk' M
  refine ⟨fun y => q (t y),?_,?_⟩
  · intro g v
    rw [← map_mul]
    apply QuotientGroup.eq.mpr
    apply le
    apply component_mem
    exact .trans _ _ _ (path _) (.symm _ _ (by simpa [mul_smul] using s.walk g (path v)))
  · intro a b e
    apply QuotientGroup.eq.mpr
    apply le
    apply component_mem
    exact .trans _ _ _ (path a) (.trans _ _ _ (.rel _ _ e) (.symm _ _ (path b)))

theorem nonzero_jump (h : Base R) (x y : V) (M : Subgroup G) [M.Normal] (ne : M ≠ ⊤)
    (f : V → G ⧸ M) (act : ∀ g : G, ∀ v, f (g • v) = (QuotientGroup.mk' M) g * f v)
    (flat : ∀ a b, eraseOrbit G R x y a b → f a = f b) :
    f y * (f x)⁻¹ ≠ 1 := by
  intro eq
  have e : f y = f x := mul_inv_eq_one.mp eq
  have along : ∀ {a b}, R a b → f a = f b := by
    intro a b t
    by_cases omitE : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := omitE
      rw [act,act,e]
    · exact flat _ _ ⟨t,omitE⟩
  apply ne
  apply top_unique
  intro g _
  have g1 := eq_of_arcs f along (h.linked (g • x) x)
  rw [act] at g1
  exact (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (g1.trans (one_mul _).symm))

variable [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] in
theorem coatom_hom (gp : IsPGroup p G) (M : Subgroup G) [M.Normal] (co : IsCoatom M)
    (d : G ⧸ M) (ne : d ≠ 1) :
    ∃ f : (G ⧸ M) →* Multiplicative (ZMod p), f d = Multiplicative.ofAdd 1 := by
  let q := QuotientGroup.mk' M
  let L := (Subgroup.zpowers d).comap q
  have lt : M < L := by
    apply lt_of_le_of_ne
    · intro x hx
      change q x ∈ Subgroup.zpowers d
      rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact Subgroup.one_mem _
    · intro e
      obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective M d
      have xm : x ∈ M := by
        rw [e]
        change (QuotientGroup.mk' M) x ∈ Subgroup.zpowers d
        rw [hx]
        exact Subgroup.mem_zpowers _
      exact ne (hx.symm.trans ((QuotientGroup.eq_one_iff _).mpr xm))
  have gen : ∀ z, z ∈ Subgroup.zpowers d := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M z
    exact (show x ∈ L by rw [co.2 _ lt]; trivial)
  have dvd : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf d := by
    change addOrderOf (1 : ZMod p) ∣ orderOf d
    rw [ZMod.addOrderOf_one]
    exact (gp.to_quotient M).dvd_orderOf ne
  exact ⟨monoidHomOfForallMemZpowers gen dvd,monoidHomOfForallMemZpowers_apply_gen gen dvd⟩

/-- In a minimal connected system, every removable orbit induces a potential
which increases by one exactly on that orbit. -/
theorem potential (gp : IsPGroup p G) (h : Layers G R) (x y : V)
    (out : ∀ a, ∃ b, eraseOrbit G R x y a b)
    (bad : ¬ ∀ a b, EqvGen (eraseOrbit G R x y) a b) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (f : V → ZMod p),
      (∀ g : G, ∀ v, f (g • v) = Multiplicative.toAdd (χ g) + f v) ∧
      ∀ a b, R a b → f b - f a = if SameArc G x y a b then 1 else 0 := by
  let T := eraseOrbit G R x y
  have s : Stable G T := stable_erase h.stable x y
  have cover := covers_components h (show T ≤ R from fun _ _ e => e.1) s out x
  have proper : componentGroup x s ≠ ⊤ := fun e => bad (linked_of_component_top x s cover e)
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left proper
  have : Group.IsNilpotent G := gp.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  obtain ⟨c,act,flat⟩ := coloring x s cover M le
  have non := nonzero_jump h.toBase x y M co.1 c act flat
  obtain ⟨u,hu⟩ := coatom_hom gp M co _ non
  let χ := u.comp (QuotientGroup.mk' M)
  let f := fun v => Multiplicative.toAdd (u (c v))
  have a (g : G) (v : V) : f (g • v) = Multiplicative.toAdd (χ g) + f v := by
    unfold f
    rw [act,map_mul]
    rfl
  refine ⟨χ,f,a,?_⟩
  intro j k e
  split_ifs with same
  · obtain ⟨g,rfl,rfl⟩ := same
    rw [a,a,add_sub_add_left_eq_sub,sub_eq_add_neg]
    rw [map_mul,map_inv] at hu
    exact congrArg Multiplicative.toAdd hu
  · apply sub_eq_zero.mpr
    exact congrArg (fun z => Multiplicative.toAdd (u z)) (flat j k ⟨e,same⟩).symm

end Gillibert.Two.Layer
end

section
open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop}
    {x y : V} [Finite V] {p : ℕ} [Fact p.Prime]

/-- A potential with unit increment across one layer cannot be constant
on each layer. The sum of its increments around the quotient would be one. -/
theorem jump_not_invariant (h : Layers G R) (x : V)
    (f : V → ZMod p) (inc : ∀ a b, R a b → f b - f a = if a ∈ orbit G x then 1 else 0) :
    ¬ ∀ (g : G) (v : V), f (g • v) = f v := by
  intro inv
  let Q := Set.range (orbit G : V → Set V)
  let q := fun v : V => (⟨orbit G v,v,rfl⟩ : Q)
  have eq (a b : V) : q a = q b ↔ a ∈ orbit G b := by
    exact (Subtype.ext_iff.trans orbit_eq_iff)
  have sur : Function.Surjective q := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  choose r hr using (show ∀ z, ∃ v, q v = z from sur)
  choose u hu using h.out
  let next := fun z : Q => q (u (r z))
  have step (a b : V) (ab : R a b) : next (q a) = q b := by
    obtain ⟨g,e⟩ := mem_orbit_iff.mp ((eq _ _).mp (hr (q a)))
    have t : R (r (q a)) (g • b) := e ▸ h.stable g ab
    obtain ⟨k,d⟩ := h.follows t (hu (r (q a)))
    exact (eq _ _).mpr ⟨k*g,(mul_smul _ _ _).trans d⟩
  have onto : Function.Surjective next := by
    intro z
    obtain ⟨v,rfl⟩ := sur z
    obtain ⟨a,e⟩ := h.back v
    exact ⟨q a,step _ _ e⟩
  let nice := Equiv.ofBijective next ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  let F := fun z : Q => f (r z)
  have fq (v : V) : F (q v) = f v := by
    obtain ⟨g,e⟩ := mem_orbit_iff.mp ((eq _ _).mp (hr (q v)))
    exact (congrArg f e.symm).trans (inv g v)
  have one (z : Q) : F (nice z) - F z = if z = q x then 1 else 0 := by
    obtain ⟨v,rfl⟩ := sur z
    change F (next (q v)) - _ = _
    rw [step _ _ (hu v),fq,fq,inc _ _ (hu v)]
    simp only [eq]
  let _ := Fintype.ofFinite Q
  have bad : (0 : ZMod p) = 1 := by
    calc
      _ = ∑ z : Q, (F (nice z) - F z) := by
        rw [Finset.sum_sub_distrib,nice.sum_comp F,sub_self]
      _ = _ := by simp [one]
  exact zero_ne_one bad

variable [Finite G]

theorem sum_potentials (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V)
    (min : ∀ T : V → V → Prop, T ≤ R → Layers G T → R ≤ T)
    {z : V} (hy : R x y) (hz : R x z) (ne : y ≠ z) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (f : V → ZMod p),
      (∀ g : G, ∀ v, f (g • v) = Multiplicative.toAdd (χ g) + f v) ∧
      ∀ a b, R a b → f b - f a = if a ∈ orbit G x then 1 else 0 := by
  let A := {w : V // R x w}
  let _ := Fintype.ofFinite A
  have reg (w : A) :
      (∀ a, ∃ b, eraseOrbit G R x w a b) ∧ (∀ b, ∃ a, eraseOrbit G R x w a b) := by
    by_cases wy : (w:V) = y
    · exact regular_erase h free w.2 hz (wy ▸ ne)
    · exact regular_erase h free w.2 hy wy
  have bad (w : A) : ¬ ∀ a b, EqvGen (eraseOrbit G R x w) a b := by
    intro linked
    have le := min (eraseOrbit G R x w) (fun _ _ e => e.1)
      ⟨⟨(reg w).1,(reg w).2,linked⟩,stable_erase h.stable x w,
        fun {_ _ _} e d => h.follows e.1 d.1⟩
    exact (le x w w.2).2 ⟨1,one_smul _ _,one_smul _ _⟩
  have p' (w : A) := potential gp h x w (reg w).1 (bad w)
  choose χ f act inc using p'
  refine ⟨∏ w, χ w,fun v => ∑ w, f w v,?_,?_⟩
  · intro g v
    simp only [act,MonoidHom.finsetProd_apply,toAdd_prod,Finset.sum_add_distrib]
  · intro a b e
    rw [← Finset.sum_sub_distrib]
    simp_rw [fun w => inc w a b e]
    split_ifs with m
    · obtain ⟨g,rfl⟩ := mem_orbit_iff.mp m
      have ex : R x (g⁻¹ • b) := by simpa using h.stable g⁻¹ e
      let w : A := ⟨_,ex⟩
      have same : SameArc G x w (g • x) b := ⟨g,rfl,smul_inv_smul _ _⟩
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
      · exact if_pos same
      · intro t _ nt
        apply if_neg
        rintro ⟨k,d,u⟩
        rw [free.equal d t] at u
        exact nt (Subtype.ext ((smul_eq_iff_eq_inv_smul g).mp u))
    · apply Finset.sum_eq_zero
      intro t _
      exact if_neg (fun ⟨g,d,_⟩ => m ⟨g,d⟩)

theorem shrink (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V)
    (min : ∀ T : V → V → Prop, T ≤ R → Layers G T → R ≤ T)
    (bad : ¬ Deterministic R) : ∃ K : Subgroup G, K < ⊤ ∧ Layers K R := by
  unfold Deterministic at bad
  push Not at bad
  obtain ⟨x,y,z,hy,hz,ne⟩ := bad
  obtain ⟨χ,f,act,inc⟩ := sum_potentials gp h free min hy hz ne
  refine ⟨χ.ker,lt_top_iff_ne_top.mpr ?_,h.toBase,fun g => h.stable g.1,?_⟩
  · intro full
    apply jump_not_invariant h x f inc
    intro g v
    have m : χ g = 1 := MonoidHom.mem_ker.mp (full ▸ Subgroup.mem_top g)
    rw [act,m]
    exact zero_add _
  · intro a b c e d
    obtain ⟨g,rfl⟩ := h.follows e d
    have ef : f (g • b) = f b :=
      sub_left_inj.mp ((inc a _ d).trans (inc a b e).symm)
    have m : g ∈ χ.ker := by
      apply MonoidHom.mem_ker.mpr
      apply Multiplicative.toAdd.injective
      rw [act] at ef
      exact add_right_cancel (ef.trans (zero_add _).symm)
    exact ⟨⟨g,m⟩,rfl⟩

/-- Directed cyclic-layer theorem for p-groups. -/
theorem cyclic_layers {G : Type} [Group G] [Finite G] [MulAction G V] {R : V → V → Prop}
    (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V) :
    Tour R := by
  let family := {T : V → V → Prop | T ≤ R ∧ Layers G T}
  obtain ⟨T,⟨sub,ht⟩,min⟩ := (Set.toFinite family).exists_minimal
    (show family.Nonempty from ⟨R,le_rfl,h⟩)
  by_cases det : Deterministic T
  · exact ⟨T,sub,ht.toBase,det⟩
  obtain ⟨K,lt,lay⟩ := shrink gp ht free
    (fun U ut hu => min ⟨ut.trans sub,hu⟩ ut) det
  have fk : Semiregular K V := fun g x e => free g x e
  exact (cyclic_layers (G := K) (R := T) (gp.to_subgroup K) lay fk).mono sub
termination_by Nat.card G
decreasing_by
  have le := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr lt)
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at le
  exact lt_of_lt_of_eq (show Nat.card K < Nat.card (⊤ : Subgroup G) from le) Subgroup.card_top


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W N : Subgroup G} {R : V → V → Prop} {q : V → Y} {T : Y → Y → Prop}
    {p : ℕ}

/-- An invariant spanning relation that meets all W-orbits in every component
is connected when the W-stabilizers generate W. -/
theorem linked_of_generated [Finite G] [Group.IsNilpotent W]
    (s : Stable W R) (gen : FixGenerated W V) (x : V)
    (cover : ∀ y, ∃ g : W, EqvGen R (g • x) y) : ∀ a b, EqvGen R a b := by
  apply linked_of_component_top x s cover
  by_contra ne
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left ne
  have norm : Subgroup.normalizer (M : Set W) = ⊤ :=
    co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top)
  have gen' : W ≤ M.map W.subtype := by
    refine gen _ ?_
    intro g hg v fix
    let u : W := ⟨g,hg⟩
    obtain ⟨k,e⟩ := cover v
    have d : EqvGen R (u • k • x) v := by
      have uv : u • v = v := fix
      simpa only [uv] using s.walk u e
    have m : k⁻¹*(u*k) ∈ M := by
      apply le
      apply component_mem
      rw [mul_smul]
      exact .trans _ _ _ e (.symm _ _ d)
    have kn : k ∈ Subgroup.normalizer (M : Set W) := norm ▸ Subgroup.mem_top k
    have um : u ∈ M := by
      apply (Subgroup.mem_normalizer_iff''.mp kn _).mpr
      rwa [mul_assoc]
    exact Subgroup.mem_map.mpr ⟨u,um,rfl⟩
  apply co.1
  apply top_unique
  intro u _
  obtain ⟨v,hv,e⟩ := Subgroup.mem_map.mp (gen' u.2)
  exact (show v = u from Subtype.ext e) ▸ hv

def restrictRel (q : V → Y) (R : V → V → Prop) (T : Y → Y → Prop) (x y : V) : Prop :=
  R x y ∧ T (q x) (q y)

theorem Projection.restrict_stable (proj : Projection W q) (s : Stable G R) (T : Y → Y → Prop) :
    Stable W (restrictRel q R T) := by
  intro g a b e
  exact ⟨s g e.1,by rw [proj.quot_eq,proj.quot_eq];exact e.2⟩

theorem Projection.restrict_cover (proj : Projection W q) (s : Stable G R)
    (sub : T ≤ imageRel q R) (base : Base T) (x y : V) :
    ∃ g : W, EqvGen (restrictRel q R T) (g • x) y := by
  let L := restrictRel q R T
  have stable := proj.restrict_stable s T
  let U := fun z : Y => ∀ v, q v = z → ∃ g : W, EqvGen L (g • x) v
  have same {v : V} (t : ∃ g : W, EqvGen L (g • x) v) : U (q v) := by
    intro w e
    obtain ⟨k,rfl⟩ := (proj.fibers _ _).mp e
    obtain ⟨g,d⟩ := t
    exact ⟨k*g,by simpa [mul_smul] using stable.walk k d⟩
  have steps : ∀ {a b}, T a b → (U a ↔ U b) := by
    intro a b e
    obtain ⟨i,j,rfl,rfl,r⟩ := sub _ _ e
    have d : EqvGen L i j := .rel _ _ ⟨r,e⟩
    constructor
    · intro hi
      obtain ⟨g,t⟩ := hi i rfl
      exact same ⟨g,.trans _ _ _ t d⟩
    · intro hj
      obtain ⟨g,t⟩ := hj j rfl
      exact same ⟨g,.trans _ _ _ t (.symm _ _ d)⟩
  have start : U (q x) := same ⟨1,by simpa using EqvGen.refl (r := L) x⟩
  exact (fix_iff U steps (base.linked (q x) (q y))).mp start y rfl

theorem Projection.lift_tour [Finite V] [Finite G] [Fact p.Prime] (proj : Projection W q)
    (s : Stable G R) (gp : IsPGroup p W) (gen : FixGenerated W V)
    (nw : N ≤ W) (semi : Semiregular N V) (same : ∀ x : V, orbit N x = orbit W x)
    (tour : Tour (imageRel q R)) : Tour R := by
  obtain ⟨T,sub,base,det⟩ := tour
  have : Group.IsNilpotent W := gp.isNilpotent
  let L := restrictRel q R T
  have h : Layers N L := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro a
      obtain ⟨b,e⟩ := base.out (q a)
      obtain ⟨v,d,rfl⟩ := proj.preimage_out s (sub _ _ e)
      exact ⟨v,d,e⟩
    · intro b
      obtain ⟨a,e⟩ := base.back (q b)
      obtain ⟨u,d,rfl⟩ := proj.preimage_back s (sub _ _ e)
      exact ⟨u,d,e⟩
    · intro a b
      exact linked_of_generated (proj.restrict_stable s T) gen a
        (proj.restrict_cover s sub base a) a b
    · intro g a b e
      exact proj.restrict_stable s T ⟨g,nw g.2⟩ e
    · intro a b c e d
      have m := (proj.fibers _ _).mp (det d.2 e.2)
      rw [← same] at m
      exact mem_orbit_iff.mp m
  exact (cyclic_layers (gp.to_le nw) h semi).mono (fun _ _ e => e.1)

/-- At most two cyclic layers. A normal p-group may have nontrivial
stabilizers, provided its ambient symmetry group is transitive. -/
theorem two_layers {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (tr : Transitive G V) (two : AtMostTwo P V) (s : Stable G R) (h : Layers P R) :
    Tour R := by
  by_cases free : Semiregular P V
  · exact cyclic_layers gp h free
  obtain ⟨W,D,norm,wp,bad,gen,dw,sd,comm,pow⟩ := exists_section gp free
  obtain ⟨N,nw,semi,same⟩ := common_subgroup (Fact.out : p.Prime) tr two wp dw sd comm pow
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have tour := two_layers (V := Y) (R := imageRel q R) gp (proj.transitive tr) (proj.two two)
    (proj.image_stable s) (proj.image_layers s h)
  exact proj.lift_tour s (gp.to_le wp) gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt bad


end Gillibert.Two.Layer
end

section
/-! # A common semiregular subgroup for at most p layers

The two-layer construction extends to p layers because p proper subgroups
cannot cover a group of exponent p. This uses the central sections and
the semiregular lifting method of `Two.Common`.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G : Type} [Group G] [MulAction G V] {P W N D : Subgroup G} {p : ℕ}

def Few (P : Subgroup G) (V : Type) [MulAction G V] (p : ℕ) :=
  ∃ x : Fin p → V, ∀ z, ∃ i, z ∈ orbit P (x i)

theorem one_hit (hp : p.Prime) {U : Subgroup G} {x y : G} (out : x ∉ U)
    (pow : x ^ p ∈ U) (i j : Fin p) (a : y * x ^ (i : ℕ) ∈ U)
    (b : y * x ^ (j : ℕ) ∈ U) : i = j := by
  by_contra ne
  wlog lt : i < j generalizing i j
  · exact this j i b a (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne))
  let d := j.val - i.val
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have small : d < p := (Nat.sub_le _ _).trans_lt j.isLt
  have mem : x ^ d ∈ U := by
    have e : y * x ^ j.val = (y * x ^ i.val) * x ^ d := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (show i.val ≤ j.val from lt.le)]
    rw [e] at b
    exact (U.mul_mem_cancel_left a).mp b
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)
  have e : (1:ℤ) = p * p.gcdA d + d * p.gcdB d := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  apply out
  have t := U.mul_mem (U.zpow_mem pow (p.gcdA d)) (U.zpow_mem mem (p.gcdB d))
  rwa [← zpow_natCast x p,← zpow_natCast x d,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one] at t

theorem outside (hp : p.Prime) (pow : ∀ w ∈ W, w^p ∈ D)
    {I : Type} (U : I → Subgroup G) (bad : ∀ i, ¬ W ≤ U i) (sub : ∀ i, D ≤ U i)
    (S : Finset I) (small : S.card ≤ p) : ∃ w ∈ W, ∀ i ∈ S, w ∉ U i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,W.one_mem,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at small
    obtain ⟨x,hx,out⟩ := ih (by omega)
    obtain ⟨y,hy,yo⟩ := Set.not_subset.mp (bad i)
    by_cases xi : x ∈ U i
    · by_contra! h
      have each (k : Fin p) : ∃ j : ↥S, y*x^k.val ∈ U j.val := by
        obtain ⟨j,hj,hk⟩ := h _ (W.mul_mem hy (W.pow_mem hx k.val))
        rcases Finset.mem_insert.mp hj with rfl|hs
        · exact (yo (((U _).mul_mem_cancel_right ((U _).pow_mem xi _)).mp hk)).elim
        exact ⟨⟨j,hs⟩,hk⟩
      choose f hf using each
      obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
        (by rw [Fintype.card_fin,Fintype.card_coe];omega)
      have v := hf a
      rw [eq] at v
      exact ne (one_hit hp (out _ (f b).property) (sub _ (pow x hx)) a b v (hf b))
    refine ⟨x,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact xi
    exact out j hs

theorem common [Finite G] [Finite V] [W.Normal] (hp : p.Prime)
    (uniform : ∀ x y : V, (orbit W x).ncard = (orbit W y).ncard) (few : Few P V p) (wp : W ≤ P)
    (dw : D ≤ W) (sd : Semiregular D V) (comm : ⁅W,P⁆ ≤ D) (pow : ∀ w ∈ W, w^p ∈ D) :
    ∃ N : Subgroup G, N ≤ W ∧ Semiregular N V ∧ ∀ x : V, orbit N x = orbit W x := by
  let Good := fun A : Subgroup G => A ≤ W ∧ Semiregular A V
  have base : Good D := ⟨dw,sd⟩
  obtain ⟨N,dn,⟨nw,sn⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have cn := comm.trans dn
  have norm : W ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mpr ((Subgroup.commutator_mono nw wp).trans cn)
  obtain ⟨x,cover⟩ := few
  have one : ∃ v : V, W ≤ fiber N W v := by
    by_contra! h
    obtain ⟨w,hw,hx⟩ := outside hp pow (fun i => fiber N W (x i))
      (fun i => h _) (fun _ => dn.trans le_sup_left) Finset.univ (by simp)
    have out (z : V) : w ∉ fiber N W z := by
      obtain ⟨i,g,rfl⟩ := cover z
      exact fun hz => hx i (Finset.mem_univ _) (fiber_smul cn _ g hz)
    have j : Good (N ⊔ Subgroup.zpowers w) :=
      ⟨sup_le nw (Subgroup.zpowers_le.mpr hw),enlarge_semi hp sn nw norm hw out (dn (pow w hw))⟩
    have le := max j le_sup_left
    exact hx ⟨0,hp.pos⟩ (Finset.mem_univ _)
      ((show N ≤ fiber N W _ from le_sup_left) (Subgroup.zpowers_le.mp (le_sup_right.trans le)))
  obtain ⟨v,hv⟩ := one
  refine ⟨N,nw,sn,fun z => Set.eq_of_subset_of_ncard_le (orbit_sub nw z) ?_⟩
  rw [sn.card z v,uniform z v,orbit_of_fiber nw norm hv]


end
end Gillibert.General.ManyPower
end

section
/-! # A common complement containing a prescribed subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p : ℕ} {K : Subgroup G}

theorem powers (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (x : G) : x^p ∈ commutator G := by
  let f : G →* Abelianization G := Abelianization.of
  let H : Subgroup G :=
    { carrier := {g | f g ^ p = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change f a ^ p = 1 at ha
        change f b ^ p = 1 at hb
        change f (a*b) ^ p = 1
        rw [map_mul,mul_pow,ha,hb,one_mul]
      inv_mem' := fun {a} ha => by
        change f a ^ p = 1 at ha
        change f a⁻¹ ^ p = 1
        rw [map_inv,inv_pow,ha,inv_one] }
  have le : Subgroup.closure S ≤ H := by
    refine (Subgroup.closure_le _).mpr ?_
    intro s hs
    change f s ^ p = 1
    rw [← map_pow,← ord ⟨s,hs⟩,pow_orderOf_eq_one,map_one]
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  exact le (gen ▸ Subgroup.mem_top x)

theorem normal (le : commutator G ≤ K) : K.Normal := by
  constructor
  intro x hx g
  have h : g*x*g⁻¹*x⁻¹ ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    simp only [map_mul,map_inv]
    rw [mul_comm (Abelianization.of g),mul_inv_cancel_right,mul_inv_cancel]
  simpa using K.mul_mem (le h) hx

variable [Finite G] [Fact p.Prime]

theorem avoid [Nonempty S] (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (pick : Finset S) (few : pick.card ≤ p) (L : Subgroup G) (derived : commutator G ≤ L)
    (out : ∀ s : S, (s:G) ∉ L)
    (collapse : ∀ s : S, ∃ t ∈ pick, (s:G) ∈ Subgroup.zpowers (t:G) ⊔ L) :
    ∃ K : Subgroup G, L ≤ K ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K := by
  let Good := fun A : Subgroup G => ∀ s : S, (s:G) ∉ A
  obtain ⟨K,lk,hk,max⟩ := Finite.exists_le_maximal (p := Good) out
  have dk := derived.trans lk
  have : K.Normal := normal dk
  let F := fun s : S => Subgroup.zpowers (s:G) ⊔ K
  have full : ∃ s, F s = ⊤ := by
    by_contra! h
    obtain ⟨x,_,miss'⟩ := ManyPower.outside (D := K) (W := ⊤) (Fact.out : p.Prime)
      (fun x _ => dk (powers gen ord x)) F (fun i le => h i (top_unique le))
      (fun _ => le_sup_right) pick few
    have miss (s : S) : x ∉ F s := by
      obtain ⟨t,ht,m⟩ := collapse s
      have sub : F s ≤ F t :=
        sup_le (Subgroup.zpowers_le.mpr ((sup_le_sup_left lk _) m)) le_sup_right
      exact fun e => miss' _ ht (sub e)
    have xk : x ∉ K := fun hx => miss (Classical.arbitrary S)
      (Subgroup.mem_sup_right hx)
    have bad : ¬ Good (Subgroup.zpowers x ⊔ K) := fun ok => xk
      (max ok le_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
    unfold Good at bad
    push Not at bad
    obtain ⟨s,hs⟩ := bad
    obtain ⟨u,hu,k,kk,e⟩ := Subgroup.mem_sup_of_normal_right.mp hs
    let q := QuotientGroup.mk' K
    have ns : q s ≠ 1 := fun e => hk s ((QuotientGroup.eq_one_iff _).mp e)
    have nx : q x ≠ 1 := fun e => xk ((QuotientGroup.eq_one_iff _).mp e)
    have order : orderOf (q x) = p := orderOf_eq_prime
      (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (dk (powers gen ord x))) nx
    have sub : q s ∈ Subgroup.zpowers (q x) := by
      rw [← e,map_mul,show q k = 1 from (QuotientGroup.eq_one_iff _).mpr kk,mul_one]
      rw [← MonoidHom.map_zpowers]
      exact Subgroup.mem_map.mpr ⟨u,hu,rfl⟩
    have sup : q x ∈ Subgroup.zpowers (q s) := by
      rw [Abelian.prime_generator order sub ns]
      exact Subgroup.mem_zpowers _
    rw [← MonoidHom.map_zpowers] at sup
    obtain ⟨v,hv,eq⟩ := Subgroup.mem_map.mp sup
    apply miss s
    exact Subgroup.mem_sup_of_normal_right.mpr ⟨v,hv,v⁻¹*x,
      QuotientGroup.eq.mp eq, mul_inv_cancel_left _ _⟩
  obtain ⟨s,hs⟩ := full
  have dj (t : S) : Disjoint (Subgroup.zpowers (t:G)) K := by
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro u ⟨hu,km⟩
    rw [Subgroup.mem_bot]
    by_contra ne
    have sub := Subgroup.zpowers_le.mpr km
    rw [Abelian.prime_generator (ord t) hu ne] at sub
    exact hk t (sub (Subgroup.mem_zpowers _))
  have ok : (Subgroup.zpowers (s:G)).IsComplement' K := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (dj s) ?_
    ext x
    exact iff_of_true (Subgroup.mem_sup_of_normal_right.mp (show x ∈ F s from hs ▸ Subgroup.mem_top x)) (Set.mem_univ x)
  refine ⟨K,lk,fun t => Subgroup.isComplement'_of_card_mul_and_disjoint ?_ (dj t)⟩
  have size := ok.card_mul_card
  rw [Nat.card_zpowers,ord,← ord s,← Nat.card_zpowers]; exact size

theorem find [Nonempty S] (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (few : Nat.card S ≤ p) (L : Subgroup G) (derived : commutator G ≤ L)
    (out : ∀ s : S, (s:G) ∉ L) :
    ∃ K : Subgroup G, L ≤ K ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K := by
  let _ := Fintype.ofFinite S
  exact avoid gen ord Finset.univ (by rw [Finset.card_univ,← Nat.card_eq_fintype_card]; exact few)
    L derived out (fun s => ⟨s,Finset.mem_univ _,Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩)


end
end Gillibert.General.Beam
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V]
    {H P N : Subgroup G} {R : V → V → Prop} {p n : ℕ}

theorem orbit_card (G : Type) [Group G] [MulAction G V] (x : V) :
    (orbit G x).ncard = (stabilizer G x).index := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (orbitEquivQuotientStabilizer G x),
    Subgroup.index_eq_card]

/-- Every Sylow p subgroup is transitive on each p-power orbit. -/
theorem sylow_orbit [Finite V] [Finite G] [Fact p.Prime] (P : Sylow p G) (x : V)
    (card : (orbit G x).ncard = p^n) : orbit (P : Subgroup G) x = orbit G x := by
  let Q : Subgroup G := P
  have div : (stabilizer G x).index ∣ Q.index * (stabilizer Q x).index := by
    let A := Q ⊓ stabilizer G x
    have e : (stabilizer Q x) = A.subgroupOf Q := by
      ext g
      exact ⟨fun h => ⟨g.2,h⟩,fun h => h.2⟩
    rw [mul_comm,e]
    change (stabilizer G x).index ∣ A.relIndex Q * Q.index
    rw [Subgroup.relIndex_mul_index (show A ≤ Q from inf_le_left)]
    exact Subgroup.index_dvd_of_le inf_le_right
  rw [← orbit_card,← orbit_card,card] at div
  have cop : (p^n).Coprime Q.index :=
    ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨g,rfl⟩
    exact ⟨g.1,rfl⟩
  · rw [card]
    have pos : 0 < (orbit Q x).ncard := by
      rw [← Nat.card_coe_set_eq]
      have : Nonempty (orbit Q x) := ⟨x,mem_orbit_self _⟩
      exact Nat.card_pos
    exact Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_left div)

theorem mapped_orbit (Q : Subgroup H) (x : V) :
    orbit (Q.map H.subtype) x = orbit Q x := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a,ha,e⟩ := Subgroup.mem_map.mp g.2
    exact ⟨⟨a,ha⟩,congrArg (fun z : G => z • x) e⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,Subgroup.mem_map_of_mem H.subtype g.2⟩,rfl⟩

theorem transitive_normalizer [H.Normal] (tr : Transitive G V)
    (orbits : ∀ v : V, orbit P v = orbit H v)
    (frattini : Subgroup.normalizer (P : Set G) ⊔ H = ⊤) :
    Transitive (Subgroup.normalizer (P : Set G)) V := by
  intro x y
  obtain ⟨g,rfl⟩ := tr x y
  obtain ⟨k,hk,h,hh,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ Subgroup.normalizer (P : Set G) ⊔ H by rw [frattini];trivial)
  have m : h • x ∈ orbit P x := by rw [orbits]; exact ⟨⟨h,hh⟩,rfl⟩
  obtain ⟨u,hu⟩ := mem_orbit_iff.mp m
  exact ⟨⟨k*u,(Subgroup.normalizer (P : Set G)).mul_mem hk (Subgroup.le_normalizer u.2)⟩,
    by rw [Subgroup.smul_def,mul_smul,mul_smul];exact congrArg (k • ·) hu⟩

/-- A normal subgroup with one or two cyclic layers of common p-power
size can be replaced by a Sylow subgroup and its transitive normalizer. -/
theorem two_power_orbits [Finite V] [Finite G] [H.Normal] [Fact p.Prime]
    (tr : Transitive G V) (two : AtMostTwo H V) (s : Stable G R) (h : Layers H R)
    (card : ∀ x : V, (orbit H x).ncard = p^n) : Tour R := by
  let Q : Sylow p H := Classical.choice inferInstance
  let P := (Q : Subgroup H).map H.subtype
  let N := Subgroup.normalizer (P : Set G)
  let A := P.subgroupOf N
  have pn : P ≤ N := Subgroup.le_normalizer
  have : A.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (show N ≤ N from le_rfl)
  have gp : IsPGroup p A := (Q.isPGroup'.map H.subtype).comap_subtype
  have same (x : V) : orbit P x = orbit H x :=
    (mapped_orbit (Q : Subgroup H) x).trans (sylow_orbit Q x (card x))
  have an (x : V) : orbit A x = orbit H x := by
    rw [← mapped_orbit A x,Subgroup.map_subgroupOf_eq_of_le pn,same]
  have two' : AtMostTwo A V := by
    obtain ⟨x,y,t⟩ := two
    exact ⟨x,y,fun z => by rw [an,an];exact t z⟩
  have hn : Layers A R := by
    refine ⟨h.toBase,fun g => s g.1.1,?_⟩
    intro x y z e d
    apply mem_orbit_iff.mp
    rw [an]
    exact mem_orbit_iff.mpr (h.follows e d)
  exact two_layers gp (transitive_normalizer tr same Q.normalizer_sup_eq_top) two'
    (fun g => s g.1) hn


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Layer

variable {V G A : Type} [Group G] [MulAction G V] {R : V → V → Prop} {c : V → A}

def Preservers (G : Type) [Group G] [MulAction G V] (c : V → A) : Subgroup G where
  carrier := {g | ∀ x : V, c (g • x) = c x}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul,hg,hh]
  inv_mem' := by
    intro g hg x
    exact (hg (g⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

def TwoColors (c : V → A) : Prop :=
  ∀ x y z, c x ≠ c y → c x ≠ c z → c y = c z

theorem preserves_of_fixed (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    {g : G} {x : V} (fixed : c (g • x) = c x) : g ∈ Preservers G c := by
  let U := fun z => c (g • z) = c z
  have inv : ∀ {a b}, R a b → (U a ↔ U b) := by
    intro a b e
    constructor
    · intro fa
      exact two a (g • b) b (fun d => diff (s g e) (fa.trans d)) (diff e)
    · intro fb
      exact two b (g • a) a (fun d => (diff (s g e)).symm (fb.trans d)) (diff e).symm
  exact fun y => (fix_iff U inv (h.linked x y)).mp fixed

theorem preserves_equal (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    (g : G) {x y : V} (e : c x = c y) : c (g • x) = c (g • y) := by
  by_cases fix : g ∈ Preservers G c
  · exact (fix x).trans (e.trans (fix y).symm)
  have change (z : V) : c z ≠ c (g • z) :=
    fun m => fix (preserves_of_fixed s h diff two m.symm)
  exact two x _ _ (change x) (e ▸ change y)

theorem color_layers {p n : ℕ} [Fact p.Prime] [Finite V] [Finite G]
    (tr : Transitive G V) (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    (x : V) (card : {v | c v = c x}.ncard = p^n) : Tour R := by
  let H := Preservers G c
  have : H.Normal := by
    constructor
    intro k hk g v
    rw [mul_smul,mul_smul]
    exact (preserves_equal s h diff two g (hk (g⁻¹ • v))).trans (by rw [smul_inv_smul])
  have fiber (v : V) : orbit H v = {w | c w = c v} := by
    ext w
    constructor
    · rintro ⟨g,rfl⟩
      exact g.2 v
    · intro e
      obtain ⟨g,rfl⟩ := tr v w
      exact ⟨⟨g,preserves_of_fixed s h diff two e⟩,rfl⟩
  have both : AtMostTwo H V := by
    obtain ⟨y,d⟩ := h.out x
    refine ⟨x,y,fun z => ?_⟩
    rw [fiber,fiber]
    by_cases zx : c z = c x
    · exact Or.inl zx
    · exact Or.inr (two x z y (Ne.symm zx) (diff d))
  refine two_power_orbits (p := p) (n := n) tr both s ⟨h,fun g => s g.1,?_⟩ ?_
  · intro a b d e f
    apply mem_orbit_iff.mp
    rw [fiber]
    exact two a d b (diff f) (diff e)
  · intro v
    rw [normal_card (W := H) tr v x,fiber,card]

theorem graph_base {Γ : SimpleGraph V} (hc : Γ.Connected)
    (out : ∀ x, ∃ y, Γ.Adj x y) : Base Γ.Adj where
  out := out
  back y := by
    obtain ⟨x,h⟩ := out y
    exact ⟨x,h.symm⟩
  linked x y := by
    have h := hc.preconnected x y
    rw [SimpleGraph.reachable_eq_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)

/-- Bipartite vertex-transitive graphs with p-power part size have a
directed tour in their symmetric orientation. -/
theorem bipartite_tour [Finite V] {Γ : SimpleGraph V}
    (hc : Γ.Connected) (vt : IsVertexTransitive Γ)
    (out : ∀ x, ∃ y, Γ.Adj x y)
    (diff : ∀ {a b}, Γ.Adj a b → c a ≠ c b) (two : TwoColors c)
    {p n : ℕ} (hp : p.Prime) (x : V) (card : {v | c v = c x}.ncard = p^n) :
    Tour Γ.Adj := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  exact color_layers (G := Γ ≃g Γ) vt
    (fun g {_ _} e => g.map_adj_iff.mpr e) (graph_base hc out) diff two x card


end Gillibert.Two.Layer
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} [Finite V] {R : V → V → Prop}

theorem Layer.Tour.permutation (tour : Layer.Tour R) (x : V) :
    ∃ f : V → V, (∀ v, R v (f v)) ∧ ∀ v, ∃ i : ℕ, f^[i] x = v := by
  obtain ⟨T,sub,base,det⟩ := tour
  choose f hf using base.out
  have bij : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    intro v
    obtain ⟨a,e⟩ := base.back v
    exact ⟨a,det (hf a) e⟩
  let U := {y : V | ∃ i : ℕ, f^[i] x = y}
  have step (a : V) (ha : a ∈ U) : f a ∈ U := by
    obtain ⟨i,rfl⟩ := ha
    exact ⟨i+1,Function.iterate_succ_apply' f _ x⟩
  let g : U → U := fun z => ⟨f z,step z z.2⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (bij (congrArg Subtype.val e))
  have inv : ∀ {a b}, T a b → (a ∈ U ↔ b ∈ U) := by
    intro a b e
    rw [det e (hf a)]
    refine ⟨step _ ,fun h => ?_⟩
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨f a,h⟩
    exact (show (z:V) = a from bij (congrArg Subtype.val hz)) ▸ z.2
  exact ⟨f,fun v => sub _ _ (hf v),
    fun v => (Layer.fix_iff (· ∈ U) inv (base.linked x v)).mp ⟨0,rfl⟩⟩

theorem Layer.Tour.path [DecidableEq V] {Γ : SimpleGraph V} (tour : Layer.Tour Γ.Adj) (x : V) :
    ∃ (u v : V) (q : Γ.Walk u v), q.IsHamiltonian := by
  obtain ⟨f,arcs,sur⟩ := tour.permutation x
  let e := fun i : ℕ => f^[i] x
  let n := Nat.card V
  have bij := orbit_bijective e sur (fun i j k h => by
    unfold e at *
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,h]) rfl
  let l := (List.range n).map e
  have all (v : V) : v ∈ l := by
    obtain ⟨i,hi⟩ := bij.2 v
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,hi⟩
  refine path_of_order l (List.ne_nil_of_mem (all x)) ?_ ?_ all
  · unfold l
    rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i _
    change Γ.Adj (f^[i] x) (f^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact arcs _
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj eq
    exact congrArg Fin.val (bij.1 (a₁ := ⟨i,List.mem_range.mp hi⟩)
      (a₂ := ⟨j,List.mem_range.mp hj⟩) eq)

variable {G : Type} [Group G] {S : Set G}

theorem path_of_two_power_classes [Finite G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have out (u : Vertex G S) : ∃ v, (gGraph G S).Adj u v := by
    obtain ⟨x,hx⟩ := pt_covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_pt u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_pt u.1 s x (h ▸ ne.symm)⟩
  have two : Layer.TwoColors (fun v : Vertex G S => v.1) := by
    intro x y z hy hz
    rcases all x.1 with e|e
    · exact ((all y.1).resolve_left (fun f => hy (e.trans f.symm))).trans
        ((all z.1).resolve_left (fun f => hz (e.trans f.symm))).symm
    · exact ((all y.1).resolve_right (fun f => hy (e.trans f.symm))).trans
        ((all z.1).resolve_right (fun f => hz (e.trans f.symm))).symm
  have size : {v : Vertex G S | v.1 = (point s 1).1}.ncard = p^n := by
    let A := {v : Vertex G S | v.1 = s}
    let f : Cycles (s:G) → A := fun u => ⟨⟨s,u⟩,rfl⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G)) (congrArg Subtype.val h),?_⟩
      rintro ⟨⟨u,c⟩,h⟩
      change u = s at h
      subst u
      exact ⟨c,rfl⟩
    change A.ncard = p^n
    rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),card]
  exact (Layer.bipartite_tour hc vt out (fun {_ _} h => h.1) two hp (point s 1) size).path
    (point s 1)


end Gillibert.Two
end

section
/-!
Symmetries of bipartite incidence graphs, with a transitive group on
oriented edges starting from either color.
-/

open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V G : Type} [Group G] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

def VT (R : V → V → Prop) : Prop := ∀ a b, ∃ f : R ≃r R, f a = b

def nb (R : V → V → Prop) (x : V) := {y | R x y}

noncomputable def deg (R : V → V → Prop) (x : V) := (nb R x).ncard

noncomputable def overlap (R : V → V → Prop) (x y : V) := (nb R x ∩ nb R y).ncard

structure Incidence (G : Type) [Group G] [MulAction G V] (R : V → V → Prop)
    (c : V → Bool) : Prop where
  base : Base R
  sym : ∀ {a b}, R a b → R b a
  swap : ∀ {a b}, R a b → c b = !(c a)
  stable : Stable G R
  color : ∀ g : G, ∀ a, c (g • a) = c a
  arcs : ∀ {a b x y}, R a b → R x y → c a = c x → ∃ g : G, g • a = x ∧ g • b = y

theorem overlap_self (R : V → V → Prop) (x : V) : overlap R x x = deg R x := by
  simp [overlap,deg]

theorem overlap_comm (R : V → V → Prop) (x y : V) : overlap R x y = overlap R y x := by
  rw [overlap,overlap,Set.inter_comm]

theorem overlap_le [Finite V] (R : V → V → Prop) (x y : V) : overlap R x y ≤ deg R x :=
  Set.ncard_mono Set.inter_subset_left

theorem overlap_map (f : R ≃r R) (x y : V) :
    overlap R (f x) (f y) = overlap R x y := by
  have eq : nb R (f x) ∩ nb R (f y) = f '' (nb R x ∩ nb R y) := by
    ext z
    obtain ⟨a,rfl⟩ := f.surjective z
    constructor
    · exact fun ⟨u,v⟩ => ⟨a,⟨f.map_rel_iff.mp u,f.map_rel_iff.mp v⟩,rfl⟩
    · rintro ⟨b,⟨u,v⟩,e⟩
      have ba := f.injective e
      subst b
      exact ⟨f.map_rel_iff.mpr u,f.map_rel_iff.mpr v⟩
  exact congrArg Set.ncard eq |>.trans (Set.ncard_image_of_injective _ f.injective)

theorem deg_map (f : R ≃r R) (x : V) : deg R (f x) = deg R x := by
  simpa only [overlap_self] using overlap_map f x x

theorem Incidence.act (h : Incidence G R c) (g : G) : ∀ {a b}, R (g • a) (g • b) ↔ R a b :=
  fun {_ _} => ⟨fun e => by simpa using h.stable g⁻¹ e,h.stable g⟩

noncomputable def Incidence.iso (h : Incidence G R c) (g : G) : R ≃r R where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := h.act g

theorem Incidence.orbit_eq (h : Incidence G R c) (x : V) :
    orbit G x = {v | c v = c x} := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    exact h.color _ _
  · intro e
    obtain ⟨y,a⟩ := h.base.out x
    obtain ⟨w,b⟩ := h.base.out v
    obtain ⟨g,r,_⟩ := h.arcs a b (Eq.symm e)
    exact ⟨g,r⟩

theorem Incidence.deg_dvd (h : Incidence G R c) (x : V) : deg R x ∣ Nat.card G := by
  obtain ⟨y,e⟩ := h.base.out x
  have eq : nb R x = orbit (stabilizer G x) y := by
    ext z
    constructor
    · intro t
      obtain ⟨g,a,b⟩ := h.arcs e t rfl
      exact ⟨⟨g,a⟩,b⟩
    · rintro ⟨g,rfl⟩
      have fix : (g:G) • x = x := g.2
      have m := h.stable g.1 e
      rw [fix] at m
      exact m
  rw [deg,eq,orbit_card]
  exact (Subgroup.index_dvd_card _).trans ((stabilizer G x).card_subgroup_dvd_card)

theorem Incidence.layer_dvd (h : Incidence G R c) (x : V) :
    {v | c v = c x}.ncard ∣ Nat.card G := by
  rw [← h.orbit_eq x,orbit_card]
  exact Subgroup.index_dvd_card _

theorem Incidence.deg_eq (h : Incidence G R c) {x y : V} (e : c x = c y) :
    deg R x = deg R y := by
  obtain ⟨g,rfl⟩ := (show y ∈ orbit G x by rw [h.orbit_eq];exact e.symm)
  exact (deg_map (h.iso g) x).symm

theorem Incidence.overlap_color [Finite V] (h : Incidence G R c)
    {x y : V} (pos : 0 < overlap R x y) : c x = c y := by
  obtain ⟨z,hx,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  exact (h.swap (h.sym hx)).trans (h.swap (h.sym hy)).symm

theorem Incidence.deg_pos [Finite V] (h : Incidence G R c) (x : V) : 0 < deg R x :=
  (Set.ncard_pos (Set.toFinite _)).mpr (h.base.out x)

theorem Incidence.overlap_eq [Finite V] (h : Incidence G R c)
    {x y : V} (e : overlap R x y = deg R x) : nb R x = nb R y := by
  have same := h.overlap_color (e.symm ▸ h.deg_pos x)
  have incl : nb R x ∩ nb R y = nb R x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left e.ge
  exact Set.eq_of_subset_of_ncard_le
    (by rw [← incl];exact Set.inter_subset_right) (h.deg_eq same).ge

theorem Incidence.power_tour [Finite V] (h : Incidence G R c) (vt : VT R)
    {p n : ℕ} (hp : p.Prime) (x : V) (size : {v | c v = c x}.ncard = p^n) : Tour R := by
  have : Finite (R ≃r R) := DFunLike.finite _
  have : Fact p.Prime := ⟨hp⟩
  refine color_layers (G := R ≃r R) vt (fun f {_ _} e => f.map_rel_iff.mpr e)
    h.base ?_ ?_ x size
  · intro a b e
    rw [h.swap e]
    cases c a <;> decide
  · intro a b d
    cases c a <;> cases c b <;> cases c d <;> decide

end Gillibert.Two.Product
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G}

namespace Product

/-- Left action by inverse right translations on the coset vertices. -/
instance rightAction : MulAction G (Vertex G S) where
  smul g v := ⟨v.1,Quotient.map (· * g⁻¹) (by
    intro x y he
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp he) v.2⟩
  one_smul := by
    rintro ⟨s,u⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep u
    change point s (x * (1:G)⁻¹) = point s x
    rw [inv_one,mul_one]
  mul_smul := by
    rintro g k ⟨s,u⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep u
    change point s (x * (g*k)⁻¹) = point s (x * k⁻¹ * g⁻¹)
    rw [mul_inv_rev,mul_assoc]



theorem point_right (g : G) (s : S) (x : G) :
    g • point s x = point s (x*g⁻¹) := rfl

theorem right_of_tag {g : G} {a b : Vertex G S} {x y : G}
    (hx : Quotient.mk _ x = a.2) (hy : Quotient.mk _ y = b.2)
    (eq : a.1 = b.1) (move : x * g⁻¹ = y) : g • a = b := by
  have ha := (Core.pt_rep_iff a x).mpr hx
  have hb := (Core.pt_rep_iff b y).mpr hy
  exact (congrArg (g • ·) ha.symm).trans (by rw [point_right,move,eq,hb])

theorem incidence_of_pair (hc : (gGraph G S).Connected)
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    Incidence G (gGraph G S).Adj (fun v => decide (v.1 = s)) := by
  let c := fun v : Vertex G S => decide (v.1 = s)
  have out (u : Vertex G S) : ∃ v, (gGraph G S).Adj u v := by
    obtain ⟨x,hx⟩ := pt_covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_pt u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_pt u.1 s x (h ▸ ne.symm)⟩
  have same (a b : Vertex G S) (e : c a = c b) : a.1 = b.1 := by
    rcases all a.1 with h|h <;> rcases all b.1 with k|k <;> simp [c,h,k,ne.symm] at e ⊢
  have swap {a b : Vertex G S} (e : (gGraph G S).Adj a b) : c b = !(c a) := by
    have d := e.1
    rcases all a.1 with h|h <;> rcases all b.1 with k|k <;> simp [c,h,k,ne.symm] at d ⊢
  refine ⟨Layer.graph_base hc out,fun {_ _} e => e.symm,swap,?_,fun _ _ => rfl,?_⟩
  · rintro g a b ⟨d,x,hx,kx⟩
    have map (v : Vertex G S) (e : Quotient.mk _ x = v.2) :
        g • v = point v.1 (x*g⁻¹) :=
      (congrArg (g • ·) ((Core.pt_rep_iff v x).mpr e).symm).trans (point_right _ _ _)
    rw [map a hx,map b kx]
    exact adj_pt _ _ _ d
  · intro a b v w ab vw col
    change c a = c v at col
    have col' : c b = c w := by rw [swap ab,swap vw,col]
    obtain ⟨_,x,hx,kx⟩ := ab
    obtain ⟨_,y,hy,ky⟩ := vw
    let g := y⁻¹*x
    have move : x*g⁻¹ = y := by simp [g]
    exact ⟨g,right_of_tag hx hy (same a v col) move,right_of_tag kx ky (same b w col') move⟩

theorem vt_of_graph {V : Type} {Γ : SimpleGraph V} (vt : IsVertexTransitive Γ) :
    VT Γ.Adj := by
  intro a b
  obtain ⟨f,h⟩ := vt a b
  exact ⟨⟨f.toEquiv,fun {_ _} => f.map_adj_iff⟩,h⟩

end Product

end Gillibert.Two
end

section
/-!
Run around a doubled cyclic coset in either direction. Starting at
L z, one exits at R z or R (x⁻¹ z). These are the two incident edges
one may omit from the cycle.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G]

def fiber (x z : G) : Cycles x := Quotient.mk _ z

theorem fiber_eq (x z t : G) :
    fiber x z = fiber x t ↔ t*z⁻¹ ∈ Subgroup.zpowers x := by
  rw [fiber,fiber,Quotient.eq,QuotientGroup.rightRel_apply]

theorem fiber_move {x g h : G} (t : G) (eq : fiber x g = fiber x h) :
    fiber x (g*t) = fiber x (h*t) := by
  rw [fiber_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (fiber_eq _ _ _).mp eq

theorem fiber_cancel {x g h t : G} (eq : fiber x (g*t) = fiber x (h*t)) :
    fiber x g = fiber x h := by
  simpa only [mul_inv_cancel_right] using fiber_move t⁻¹ eq

theorem fiber_step (x z : G) : fiber x (x*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem fiber_power (x z : G) (i : ℕ) : fiber x (x^i*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) i

def Segment (Γ : SimpleGraph V) (x y : V) (P : V → Prop) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ l.head? = some x ∧ l.getLast? = some y ∧
    ∀ v, v ∈ l ↔ P v

private theorem indices_segment (a b : ℕ → V) (n : ℕ) (pos : 0 < n)
    (pairs : ∀ i, i < n → Γ.Adj (a i) (b i))
    (steps : ∀ i, i+1 < n → Γ.Adj (b i) (a (i+1)))
    (ha : Function.Injective (fun i : Fin n => a i))
    (hb : Function.Injective (fun i : Fin n => b i))
    (disj : ∀ i j, a i ≠ b j) :
    Segment Γ (a 0) (b (n-1)) (fun v => ∃ i : Fin n, v = a i ∨ v = b i) := by
  let f := fun i : ℕ => [a i, b i]
  let l := (List.range n).flatMap f
  refine ⟨l,?_,?_,?_,?_,?_⟩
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
  · have aux (w : List ℕ) (inside : ∀ i ∈ w, i < n)
        (ch : w.IsChain (fun i j => Γ.Adj (b i) (a j))) :
        (w.flatMap f).IsChain Γ.Adj := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.flatMap_cons]
        change (a i :: b i :: w.flatMap f).IsChain Γ.Adj
        refine List.isChain_cons_cons.mpr ⟨pairs i (inside i (by simp)),?_⟩
        cases w with
        | nil => simp
        | cons j w =>
          exact List.isChain_cons_cons.mpr ⟨ch.rel,
            ih (fun t ht => inside _ (List.mem_cons_of_mem _ ht)) ch.of_cons⟩
    exact aux _ (fun _ => List.mem_range.mp)
      ((List.isChain_range _ n).mpr fun i hi => steps i (by omega))
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ_eq_map]
    rfl
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    rfl
  · intro v
    constructor
    · intro h
      obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp h
      exact ⟨⟨i,List.mem_range.mp hi⟩,by simpa [f] using t⟩
    · rintro ⟨i,h⟩
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [f] using h⟩

def FiberPair (L R : G → V) (x z : G) (v : V) : Prop :=
  ∃ t, fiber x t = fiber x z ∧ (v = L t ∨ v = R t)

variable [Finite G] {K : Subgroup G} {x z : G}

theorem fiber_surj (x z t : G) (e : fiber x t = fiber x z) :
    ∃ i : Fin (orderOf x), x^i.val*z = t := by
  have m := (fiber_eq _ _ _).mp e.symm
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr m)
  exact ⟨⟨j % orderOf x,Nat.mod_lt _ (orderOf_pos _)⟩,by
    simp only [pow_mod_orderOf x j,hj,inv_mul_cancel_right]⟩

omit [Finite G] in
theorem fiber_inside (hx : x ∈ K) (hz : z ∈ K) {t : G} (e : fiber x t = fiber x z) :
    t ∈ K := by
  have m : t*z⁻¹ ∈ K := Subgroup.zpowers_le.mpr hx ((fiber_eq _ _ _).mp e.symm)
  simpa only [inv_mul_cancel_right] using K.mul_mem m hz

theorem fiber_segment {L R : G → V} (left : Set.InjOn L K) (right : Set.InjOn R K)
    (disj : ∀ u v, L u ≠ R v) (hx : x ∈ K) (hz : z ∈ K)
    (d : G) (hd : d ∈ Subgroup.zpowers x)
    (pairs : ∀ u ∈ K, Γ.Adj (L u) (R (d*u)))
    (steps : ∀ u ∈ K, Γ.Adj (R (d*u)) (L (x*u))) :
    Segment Γ (L z) (R (d*(x⁻¹*z))) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem hx _) hz
  have din : d ∈ K := Subgroup.zpowers_le.mpr hx hd
  have inj : Function.Injective (fun i : Fin (orderOf x) => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have ln : Function.Injective (fun i : Fin (orderOf x) => L (a i)) :=
    fun i j e => inj (left (inside _) (inside _) e)
  have rn : Function.Injective (fun i : Fin (orderOf x) => R (d*a i)) :=
    fun i j e => inj (mul_left_cancel (right (K.mul_mem din (inside _)) (K.mul_mem din (inside _)) e))
  have st (i : ℕ) (_ : i+1 < orderOf x) : Γ.Adj (R (d*a i)) (L (a (i+1))) := by
    simpa only [a,pow_succ',mul_assoc] using steps _ (inside i)
  have eq : x^(orderOf x-1) = x⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]
  have sg := indices_segment (fun i => L (a i)) (fun i => R (d*a i)) _ (orderOf_pos x)
    (fun i _ => pairs _ (inside i)) st ln rn (fun _ _ => disj _ _)
  have az : a 0 = z := by simp [a]
  have ae : a (orderOf x - 1) = x⁻¹*z := by unfold a; rw [eq]
  rw [az,ae] at sg
  obtain ⟨l,nd,ch,h,t,m⟩ := sg
  refine ⟨l,nd,ch,h,t,fun v => (m v).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,e|e⟩
    · exact ⟨a i,fiber_power _ _ _,.inl e⟩
    · have e' : fiber x (a i) = fiber x (d*a i) := by
        rw [fiber_eq,mul_inv_cancel_right];exact hd
      exact ⟨d*a i,e'.symm.trans (fiber_power _ _ _),.inr e⟩
  · rintro ⟨u,eu,e|e⟩
    · obtain ⟨i,hi⟩ := fiber_surj _ _ _ eu
      exact ⟨i,.inl (e.trans (congrArg L hi.symm))⟩
    · have e' : fiber x (d⁻¹*u) = fiber x u := by
        symm; rw [fiber_eq,mul_inv_cancel_right];exact (Subgroup.zpowers x).inv_mem hd
      obtain ⟨i,hi⟩ := fiber_surj _ _ _ (e'.trans eu)
      exact ⟨i,.inr (e.trans (congrArg R (show d*a i = u by unfold a; rw [hi,mul_inv_cancel_left]).symm))⟩

end Gillibert.Two
end

section
/-!
Orbit classes of inverse right translations, retaining original tags
even when their images coincide in the quotient group.
-/
open scoped Classical
open MulAction OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {q : G →* H}



abbrev Bundle (S : Set G) (C : Subgroup G) := orbitRel.Quotient C (Vertex G S)
def bundle (C : Subgroup G) : Vertex G S → Bundle S C := Quotient.mk _

theorem bundle_eq (C : Subgroup G) (x y : Vertex G S) :
    bundle C x = bundle C y ↔ ∃ z : C, z • x = y := by
  rw [eq_comm]
  exact Quotient.eq.trans orbitRel_apply

theorem bundle_tag {x y : G} (e : bundle C (point s x) = bundle C (point t y)) :
    s = t := by
  obtain ⟨z,hz⟩ := (bundle_eq _ _ _).mp e
  exact congrArg Sigma.fst hz

theorem bundle_fiber (ker : q.ker = C) (s : S) (x y : G) :
    bundle C (point s x) = bundle C (point s y) ↔
      fiber (q s) (q x) = fiber (q s) (q y) := by
  rw [bundle_eq,fiber_eq]
  constructor
  · rintro ⟨z,hz⟩
    change point s (x*(z:G)⁻¹) = point s y at hz
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp ((pt_eq _ _ _).mp hz)
    have h : q z = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact z.2)
    exact Subgroup.mem_zpowers_iff.mpr ⟨i,by rw [← map_zpow,hi,map_mul,map_inv,
      map_mul,map_inv,h,inv_one,mul_one]⟩
  · intro hm
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hm
    let z := y⁻¹*(s:G)^i*x
    have hz : z ∈ C := by
      rw [← ker]
      apply MonoidHom.mem_ker.mpr
      simp [z,hi,mul_assoc]
    refine ⟨⟨z,hz⟩,?_⟩
    change point s (x*z⁻¹) = point s y
    rw [pt_eq,show y*(x*z⁻¹)⁻¹ = (s:G)^i by unfold z;group]
    exact (Subgroup.zpowers (s:G)).zpow_mem (Subgroup.mem_zpowers _) i

theorem bundle_free [C.Normal] (disj : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (z : C) (v : Vertex G S) (fix : z • v = v) : z = 1 := by
  obtain ⟨x,hx⟩ := pt_covers v
  have st : point v.1 (x * (z:G)⁻¹) = point v.1 x :=
    (congrArg (z • ·) hx).trans (fix.trans hx.symm)
  have he : x * (z:G)⁻¹ * x⁻¹ ∈ Subgroup.zpowers (v.1:G) ⊓ C :=
    ⟨(pt_eq _ _ _).mp st.symm,
      (Subgroup.Normal.conj_mem (inferInstance : C.Normal) _ (C.inv_mem z.2) _)⟩
  rw [disj,Subgroup.mem_bot] at he
  apply Subtype.ext
  simpa [mul_assoc] using congrArg (fun u => (x⁻¹*u*x)⁻¹) he

end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b : G} {q : G →* H}

structure Frame (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s:G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t:G) = Subgroup.zpowers b

theorem Frame.flip (r : Frame s t a b) : Frame t s b a :=
  ⟨r.ne.symm,fun u => (r.all u).symm,r.right,r.left⟩

theorem Frame.rev (r : Frame s t a b) : Frame s t a b⁻¹ :=
  ⟨r.ne,r.all,r.left,by rw [Subgroup.zpowers_inv,r.right]⟩

theorem Frame.generate (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc,Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases r.all ⟨x,hx⟩ with e|e
  · rw [e,← Subgroup.zpowers_le,r.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e,← Subgroup.zpowers_le,r.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Frame.project (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (L : Subgroup H) (ha : q a ∈ L) (hb : q b ∈ L) : L = ⊤ := by
  have eq := r.generate hc (L.comap q) ha hb
  apply top_unique
  intro u _
  obtain ⟨z,rfl⟩ := sur u
  exact (show z ∈ L.comap q by rw [eq];trivial)

theorem Frame.rung [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (comm : q a*q b = q b*q a)
    {n : ℕ} (size : n = Nat.card (Cycles (q s))) :
    Function.Bijective (fun i : Fin n => fiber (q s) ((q a*q b)^i.val)) := by
  let h := q a*q b
  apply orbit_bijective (fun i => fiber (q s) (h^i)) _ _ size
  · let A := Subgroup.zpowers (q s)
    have ea : A = Subgroup.zpowers (q a) := by
      unfold A
      rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,r.left]
    have norm : Subgroup.zpowers h ≤ Subgroup.normalizer (A : Set H) := by
      rw [Subgroup.zpowers_le,ea,Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
      change Subgroup.zpowers (h*q a*h⁻¹) = Subgroup.zpowers (q a)
      rw [show h*q a = q a*h by unfold h;rw [mul_assoc,comm],mul_inv_cancel_right]
    let L := A ⊔ Subgroup.zpowers h
    have la : q a ∈ L := (show A ≤ L from le_sup_left)
      (by rw [ea];exact Subgroup.mem_zpowers _)
    have lh : h ∈ L := (show Subgroup.zpowers h ≤ L from le_sup_right)
      (Subgroup.mem_zpowers _)
    have lb : q b ∈ L := by simpa [h] using L.mul_mem (L.inv_mem la) lh
    have eq := r.project hc sur L la lb
    intro u
    obtain ⟨z,rfl⟩ := Quotient.exists_rep u
    have mem : z ∈ (↑(A ⊔ Subgroup.zpowers h : Subgroup H) : Set H) := by
      change z ∈ L
      rw [eq];trivial
    rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ norm] at mem
    obtain ⟨v,hv,w,hw,e⟩ := mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hw)
    change v*h^i = z at e
    refine ⟨i,?_⟩
    change fiber (q s) (h^i) = fiber (q s) z
    rw [fiber_eq,← e,mul_inv_cancel_right]
    exact hv
  · intro i j k e
    rw [pow_add,pow_add]
    exact fiber_move _ e

theorem order_of_free (ker : q.ker = C) (x : G) (disj : Subgroup.zpowers x ⊓ C = ⊥) :
    orderOf (q x) = orderOf x := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,pow_orderOf_eq_one,map_one])
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subgroup.mem_bot.mp
    rw [← disj]
    exact ⟨(Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _,by
      rw [← ker]
      exact MonoidHom.mem_ker.mpr (by rw [map_pow,pow_orderOf_eq_one])⟩

theorem projected_size [Finite H] (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (eq : orderOf (s:G) = orderOf (t:G)) :
    Nat.card (Cycles (q s)) = Nat.card (Cycles (q t)) := by
  have ord : orderOf (q s) = orderOf (q t) := by
    rw [order_of_free ker _ (free s),order_of_free ker _ (free t),eq]
  apply Nat.eq_of_mul_eq_mul_right (orderOf_pos (q t))
  rw [General.classes_mul_order,← ord,General.classes_mul_order]

end Gillibert.Two
end

section
/-!
A lift of a quotient path through cyclic orbits. Two possible
connections from the last orbit to the first, differing by a
generator, suffice even when neither voltage itself generates.
-/

open scoped Classical
open MulAction
open Gillibert
namespace Gillibert.Two.Layer

variable {V Y G : Type} [Group G] [MulAction G V] {Γ : SimpleGraph V}
    {R : V → V → Prop} {q : V → Y} {a b : V}

def Spanning (q : V → Y) (R : V → V → Prop) (a b : V) : Prop :=
  ∃ l : List Y, l.Nodup ∧ l.IsChain (imageRel q R) ∧
    l.head? = some (q a) ∧ l.getLast? = some (q b) ∧ ∀ x, x ∈ l

theorem lift_chain (stable : Stable G R)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
    (l : List Y) (a : V) (ch : (q a :: l).IsChain (imageRel q R)) :
    ∃ r : List V, r.map q = l ∧ (a :: r).IsChain R := by
  induction l generalizing a with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y l ih =>
    obtain ⟨u,v,hu,hv,e⟩ := (show imageRel q R (q a) y from ch.rel)
    obtain ⟨g,hg⟩ := (fib u a).mp hu
    have eq : q (g • v) = y := ((fib _ _).mpr ⟨g,rfl⟩).symm.trans hv
    have arc : R a (g • v) := hg ▸ stable g e
    obtain ⟨r,m,t⟩ := ih (g • v) (by rw [eq]; exact ch.of_cons)
    exact ⟨g • v :: r,by rw [List.map_cons,eq,m], List.isChain_cons_cons.mpr ⟨arc,t⟩⟩

theorem Spanning.lift (span : Spanning q R a b) (stable : Stable G R)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) :
    ∃ (l : List V) (z : G), (l.map q).Nodup ∧ l.IsChain R ∧
      l.head? = some a ∧ l.getLast? = some (z • b) ∧ ∀ y, y ∈ l.map q := by
  obtain ⟨l,nd,ch,h,t,m⟩ := span
  cases l with
  | nil => simp at h
  | cons y l =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst y
    obtain ⟨r,eq,c⟩ := lift_chain stable fib l a ch
    rw [← eq,← List.map_cons] at nd t m
    let u := (a :: r).getLast (by simp)
    have hu : (a :: r).getLast? = some u := List.getLast?_eq_some_getLast _
    rw [List.getLast?_map,hu,Option.map_some,Option.some.injEq] at t
    obtain ⟨z,hz⟩ := (fib _ _).mp t.symm
    exact ⟨a :: r,z,nd,c,rfl,hu.trans (congrArg some hz.symm),m⟩

def strips (l : List V) (w : List G) : List V := w.flatMap (fun g => l.map (g • ·))

theorem strip_chain {l : List V} (stable : Stable G R)
    (comm : ∀ g h : G, g*h=h*g)
    (hd : l.head? = some a) (tl : l.getLast? = some b)
    (ch : l.IsChain R) {C : Set G} (link : ∀ g ∈ C, R b (g • a))
    {w : List G} (path : w.IsChain (Core.Step C)) :
    (strips l w).IsChain R := by
  induction w with
  | nil => simp [strips]
  | cons g w ih =>
    change ((l.map (g • ·)) ++ strips l w).IsChain R
    apply List.isChain_append.mpr
    refine ⟨?_,ih path.of_cons,?_⟩
    · rw [List.isChain_map];exact ch.imp (fun {_ _} e => stable g e)
    intro x hx y hy
    cases w with
    | nil => simp [strips] at hy
    | cons h w =>
      have he : (strips l (h :: w)).head? = some (h • a) := by
        rw [strips,List.flatMap_cons,List.head?_append,List.head?_map,hd];rfl
      simp only [List.getLast?_map,tl,Option.map_some,Option.mem_def,Option.some.injEq] at hx
      simp only [he,Option.mem_def,Option.some.injEq] at hy
      subst x y
      obtain ⟨c,hc,rfl⟩ := path.rel
      rw [comm c g,mul_smul]
      exact stable _ (link c hc)

theorem strip_lift [DecidableEq V] (stable : Stable G Γ.Adj)
    (comm : ∀ g h : G, g*h=h*g)
    (free : ∀ g : G, ∀ x : V, g • x = x → g = 1)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) {l : List V}
    (nd : (l.map q).Nodup) (span : ∀ y, y ∈ l.map q)
    (ch : l.IsChain Γ.Adj) (hd : l.head? = some a) (tl : l.getLast? = some b)
    {C : Set G} (link : ∀ g ∈ C, Γ.Adj b (g • a)) (path : Core.Lists C Set.univ) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨w,wd,wc,wm⟩ := path
  have all (v : V) : v ∈ strips l w := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (span (q v))
    obtain ⟨g,t⟩ := (fib _ _).mp e
    exact List.mem_flatMap.mpr ⟨g,(wm _).mpr trivial,List.mem_map.mpr ⟨x,hx,t⟩⟩
  refine path_of_order _ (List.ne_nil_of_mem (all a)) (strip_chain stable comm hd tl ch link wc) ?_ all
  apply List.nodup_flatMap.mpr
  refine ⟨fun g _ => (nd.of_map _).map (MulAction.injective g),List.Pairwise.imp ?_ wd⟩
  intro g h ne
  apply List.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp hv
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp hw
  have e : (h⁻¹*g) • x = y := by rw [mul_smul,ex,← ey,inv_smul_smul]
  have eq := (List.nodup_map_iff_inj_on (nd.of_map _)).mp nd x hx y hy
    ((fib _ _).mpr ⟨_,e⟩)
  exact ne (inv_mul_eq_one.mp (free _ _ (e.trans eq.symm))).symm

theorem spanning_lift [Finite G] [DecidableEq V] (stable : Stable G Γ.Adj)
    (comm : ∀ g h : G, g*h=h*g)
    (free : ∀ g : G, ∀ x : V, g • x = x → g = 1)
    (fib : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
    (edges : ∀ J : Subgroup G, (∀ g : G, Γ.Adj b (g • a) → g ∈ J) → J = ⊤)
    (base : Γ.Adj b a) (span : Spanning q Γ.Adj a b) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,z,nd,ch,hd,tl,m⟩ := span.lift stable fib
  let C := {g : G | Γ.Adj (z • b) (g • a)}
  have ze : z ∈ C := stable z base
  apply strip_lift stable comm free fib nd m ch hd tl (C := C) (fun _ e => e)
  change Core.Lists C (⊤ : Subgroup G)
  refine Core.lists_of_chain _ _ (fun _ _ => trivial) ?_
  intro J lt
  have missing : ∃ t ∈ C, t ∉ J := by
    by_contra! no
    apply lt.ne
    apply edges
    intro g e
    have t : z*g ∈ C := by
      change Γ.Adj (z • b) ((z*g) • a)
      rw [mul_smul]
      exact stable z e
    simpa using J.mul_mem (J.inv_mem (no z ze)) (no _ t)
  obtain ⟨t,ct,out⟩ := missing
  refine ⟨t,ct,out,Subgroup.mem_normalizer_iff.mpr (fun k => ?_)⟩
  rw [comm t k,mul_inv_cancel_right]

end Gillibert.Two.Layer
end

section
/-!
A ladder of bipartite layers with two diagonal matchings. Take both
diagonals at each step, walking the next interval in reverse. This
gives a spanning strip through the quotient layers.
-/

open scoped Classical
namespace Gillibert.Two

variable {V Y G : Type} [Group G] {Γ : SimpleGraph V} {q : V → Y}
    {C : Subgroup G} {h c : G} {n : ℕ} {f : Bool → ℕ → G → V}

def zig (h c : G) : ℕ → G
  | 0 => 1
  | n+1 => (h⁻¹ * zig h c n * h)⁻¹ * c

def shift (h : G) (i : ℕ) (u : G) : G := (h^i)⁻¹*u*h^i

theorem shift_next (h c : G) (i n : ℕ) :
    shift h i (zig h c (n+1)) =
      (shift h (i+1) (zig h c n))⁻¹ * shift h i c := by
  rw [zig,shift,shift,shift,pow_succ']
  group

theorem shift_mem [C.Normal] {u : G} (hu : u ∈ C) (h : G) (i : ℕ) :
    shift h i u ∈ C := by
  simpa [shift] using (Subgroup.Normal.conj_mem (inferInstance : C.Normal) u hu (h^i)⁻¹)

theorem zig_mem [C.Normal] (hc : c ∈ C) (h : G) (n : ℕ) : zig h c n ∈ C := by
  induction n with
  | zero => exact C.one_mem
  | succ n ih =>
    rw [zig]
    exact C.mul_mem (C.inv_mem (by simpa [shift] using shift_mem ih h 1)) hc

structure Ladder (Γ : SimpleGraph V) (q : V → Y) (f : Bool → ℕ → G → V)
    (C : Subgroup G) (h c : G) (n : ℕ) : Prop where
  base (i : ℕ) (u : G) : Γ.Adj (f false i u) (f true i u)
  up (i : ℕ) (u : G) : Γ.Adj (f false i u) (f true (i+1) (shift h i c * u))
  down (i : ℕ) (u : G) : Γ.Adj (f false (i+1) u) (f true i u)
  same (b : Bool) (i : ℕ) (u : G) : u ∈ C → q (f b i u) = q (f b i 1)
  separate (b d : Bool) (i j : ℕ) : i ≤ n → j ≤ n →
    q (f b i 1) = q (f d j 1) → b = d ∧ i = j

theorem Ladder.strip [C.Normal] (lad : Ladder Γ q f C h c n) (hc : c ∈ C)
    (k i : ℕ) (le : i+k ≤ n) {u : G} (hu : u ∈ C) :
    ∃ l : List V, l.IsChain Γ.Adj ∧ l.head? = some (f false i u) ∧
      l.getLast? = some (f true i (shift h i (zig h c k) * u)) ∧ (l.map q).Nodup ∧
      ∀ y, y ∈ l.map q ↔ ∃ b j, i ≤ j ∧ j ≤ i+k ∧ y = q (f b j 1) := by
  induction k generalizing i u with
  | zero =>
    have diff : q (f false i 1) ≠ q (f true i 1) :=
      fun e => Bool.false_ne_true (lad.separate _ _ i i le le e).1
    refine ⟨[f false i u,f true i u],by simp [lad.base],rfl,by simp [zig,shift],?_,?_⟩
    · simp [lad.same _ _ _ hu,diff]
    · intro y
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
        lad.same _ _ _ hu]
      constructor
      · rintro (e|e)
        · exact ⟨false,i,le_rfl,le_rfl,e⟩
        · exact ⟨true,i,le_rfl,le_rfl,e⟩
      · rintro ⟨b,j,hj,hk,e⟩
        have : j = i := by omega
        subst j
        cases b with
        | false => exact Or.inl e
        | true => exact Or.inr e
  | succ k ih =>
    let w := shift h i (zig h c (k+1)) * u
    have hw : w ∈ C := C.mul_mem (shift_mem (zig_mem hc _ _) _ _) hu
    obtain ⟨l,ch,hd,tl,nd,span⟩ := ih (i+1) (by omega) hw
    have endpt : shift h (i+1) (zig h c k) * w = shift h i c * u := by
      unfold w
      rw [shift_next]
      group
    rw [endpt] at tl
    have lt : i ≤ n := by omega
    have out (b : Bool) : q (f b i 1) ∉ l.map q := by
      intro hi
      obtain ⟨d,j,hj,hk,e⟩ := (span _).mp hi
      have := (lad.separate _ _ _ _ lt (by omega) e).2
      omega
    have diff : q (f false i 1) ≠ q (f true i 1) :=
      fun e => Bool.false_ne_true (lad.separate _ _ i i lt lt e).1
    refine ⟨f false i u :: (l.reverse ++ [f true i w]),?_,rfl,?_,?_,?_⟩
    · have r : l.reverse.IsChain Γ.Adj := List.isChain_reverse.mpr
        (ch.imp (fun {_ _} a => a.symm))
      change ([f false i u] ++ l.reverse ++ [f true i w]).IsChain Γ.Adj
      rw [List.append_assoc]
      refine List.isChain_append.mpr ⟨by simp,List.isChain_append.mpr ⟨r,by simp,?_⟩,?_⟩
      · simpa [hd] using lad.down i w
      · simpa [List.head?_append,tl] using lad.up i u
    · change ((f false i u :: l.reverse) ++ [f true i w]).getLast? = _
      rw [List.getLast?_append];rfl
    · rw [List.map_cons,List.map_append,List.map_reverse,List.map_singleton,
        lad.same _ _ _ hu,lad.same _ _ _ hw]
      simp [List.nodup_append,nd,diff,out]
      exact fun a ha e => out true (List.mem_map.mpr ⟨a,ha,e⟩)
    · intro y
      rw [List.map_cons,List.map_append,List.map_reverse,List.map_singleton,
        lad.same _ _ _ hu,lad.same _ _ _ hw]
      simp only [List.mem_cons,List.mem_append,List.mem_reverse,List.not_mem_nil,or_false,span]
      constructor
      · rintro (e|⟨b,j,hj,hk,e⟩|e)
        · exact ⟨false,i,le_rfl,by omega,e⟩
        · exact ⟨b,j,by omega,by omega,e⟩
        · exact ⟨true,i,le_rfl,by omega,e⟩
      · rintro ⟨b,j,hj,hk,e⟩
        by_cases eq : j = i
        · subst j
          cases b with
          | false => exact Or.inl e
          | true => exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inl ⟨b,j,by omega,by omega,e⟩)

end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b h c : G} {q : G →* H} {n : ℕ}



def post (s t : S) (h : G) (d : Bool) (i : ℕ) (u : G) : Vertex G S :=
  point (if d then t else s) (h^i*u)

theorem Frame.post_order [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (comm : q a*q b = q b*q a)
    (sizes : ∀ u : S, n+1 = Nat.card (Cycles (q u))) (d : Bool) :
    Function.Bijective (fun i : Fin (n+1) =>
      fiber (q ((if d then t else s) : S)) (q ((a*b)^i.val*1))) := by
  cases d
  · change Function.Bijective (fun i : Fin (n+1) => fiber (q s) (q ((a*b)^i.val*1)))
    simpa only [mul_one,map_pow,map_mul] using
      r.rung hc sur comm (sizes s)
  · change Function.Bijective (fun i : Fin (n+1) => fiber (q t) (q ((a*b)^i.val*1)))
    simpa only [mul_one,map_pow,map_mul,comm] using
      r.flip.rung hc sur comm.symm (sizes t)

theorem Frame.ladder [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (comm : q a*q b = q b*q a) (sizes : ∀ u : S, n+1 = Nat.card (Cycles (q u)))
    (eq : c = (a*b)⁻¹*(b*a)) :
    Ladder (gGraph G S) (bundle C) (post s t (a*b)) C (a*b) c n := by
  refine ⟨fun i u => adj_pt s t _ r.ne,?_,?_,?_,?_⟩
  · intro i u
    change (gGraph G S).Adj (point s ((a*b)^i*u))
      (point t ((a*b)^(i+1)*(shift (a*b) i c*u)))
    rw [Core.adj_product,r.left,r.right]
    refine ⟨r.ne,b,Subgroup.mem_zpowers _,a,Subgroup.mem_zpowers _,?_⟩
    change b*a = (a*b)^(i+1)*(shift (a*b) i c*u)*((a*b)^i*u)⁻¹
    rw [shift,eq,pow_succ']
    group
  · intro i u
    apply SimpleGraph.Adj.symm
    change (gGraph G S).Adj (point t ((a*b)^i*u)) (point s ((a*b)^(i+1)*u))
    rw [Core.adj_product,r.left,r.right,pow_succ',mul_assoc (a*b),mul_inv_cancel_right]
    exact ⟨r.ne.symm,a,Subgroup.mem_zpowers _,b,Subgroup.mem_zpowers _,rfl⟩
  · intro d i u hu
    unfold post
    rw [bundle_fiber ker,mul_one,map_mul,MonoidHom.mem_ker.mp (show u ∈ q.ker by
      rw [ker]; exact hu),mul_one]
  · intro d e i j hi hj he
    have same := bundle_tag he
    have de : d = e := by
      cases d <;> cases e <;> simp [r.ne,r.ne.symm] at same ⊢
    subst e
    unfold post at he
    rw [bundle_fiber ker] at he
    exact ⟨rfl,congrArg Fin.val ((r.post_order hc sur comm sizes d).1
      (a₁ := ⟨i,by omega⟩) (a₂ := ⟨j,by omega⟩) he)⟩

theorem Frame.post_cover [Finite H] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (comm : q a*q b = q b*q a) (sizes : ∀ u : S, n+1 = Nat.card (Cycles (q u)))
    (v : Bundle S C) :
    ∃ d i, 0 ≤ i ∧ i ≤ 0+n ∧ v = bundle C (post s t (a*b) d i 1) := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep v
  obtain ⟨x,hx⟩ := pt_covers w
  have side : ∃ d : Bool, (if d then t else s) = w.1 := by
    rcases r.all w.1 with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  obtain ⟨d,hd⟩ := side
  obtain ⟨i,hi⟩ := (r.post_order hc sur comm sizes d).2
    (fiber (q ((if d then t else s) : S)) (q x))
  refine ⟨d,i,by omega,by omega,?_⟩
  change bundle C w = _
  unfold post
  rw [← hx,← hd,bundle_fiber ker]
  exact hi.symm

end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G} {s t : S}

def HasPath (S : Set G) : Prop :=
  ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian

private theorem rotate_eq {x y : G} (h : x*y=1) : y*x=1 := by
  rw [← inv_eq_of_mul_eq_one_right h, inv_mul_cancel]

theorem Pair.hex_normal (p : Pair s t a b)
    (h : a*b*a*b*a*b=1) :
    (a⁻¹*b)*(a*b⁻¹) = (a*b⁻¹)*(a⁻¹*b) := by
  have ba : (b*a) ^ 3 = 1 := by
    calc
      _ = b * (a*b*a*b*a*b) * b⁻¹ := by rw [pow_succ,pow_two];group
      _ = 1 := by rw [h]; simp
  have inv : ((b*a)⁻¹)^3 = 1 := by rw [inv_pow,ba,inv_one]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := b)
  calc
    _ = b*a := by group
    _ = ((b*a)⁻¹)*((b*a)⁻¹) := by rw [cube_mul inv,inv_inv]
    _ = _ := by
      rw [mul_inv_rev]
      conv_lhs =>
        lhs
        lhs
        rw [← cube_mul p.acube]
      conv_lhs =>
        rhs
        rhs
        rw [← cube_mul p.bcube]
      group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_hex (p : Pair s t a b) (h : a*b*a*b*a*b = 1) : HasPath S :=
  p.trace_short hc vt (Or.inl (p.hex_normal h))

theorem Pair.trace_4 (p : Pair s t a b) (h : a*b*a*b=1) : HasPath S := by
  have hx : b*a*b = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  apply p.right_inv.trace_hex hc vt
  calc
    _ = a*b*(b*a*b)*(b*a*b)*b := by
      rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = a*b*a*b := by rw [hx,mul_assoc (a*b),cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]
    _ = 1 := h

theorem Pair.trace_4a (p : Pair s t a b) (h : a*b*a*b⁻¹=1) : HasPath S := by
  have e : b*a*b⁻¹ = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  have e' : b*a⁻¹*b⁻¹ = a := by
    calc
      _ = (b*a*b⁻¹)⁻¹ := by group
      _ = a := by rw [e,inv_inv]
  have e'' : a = a⁻¹ := by
    calc
      _ = b^3*a*(b^3)⁻¹ := by rw [p.bcube];simp
      _ = b*(b*(b*a*b⁻¹)*b⁻¹)*b⁻¹ := by rw [pow_succ,pow_two];group
      _ = a⁻¹ := by rw [e,e',e]
  apply p.trace_comm hc vt
  calc
    _ = (b*a*b⁻¹)*b := by rw [e,← e'']
    _ = _ := by group

theorem Pair.trace_4b (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.trace_comm hc vt
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev, ← mul_assoc, h]

theorem Pair.trace_mixed (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c : Commute (a*b) b := by
    have d := (Commute.refl (a*b)).pow_right 3
    rw [rel] at d
    simpa only [inv_inv] using d.inv_right
  apply p.trace_comm hc vt
  exact mul_right_cancel (b := b) (by rw [c.eq, ← mul_assoc])

theorem Pair.trace_conj (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b⁻¹ = 1) : HasPath S := by
  have rel : (a*b)^2 = b*a := by
    apply mul_inv_eq_one.mp
    rw [mul_inv_rev]; simpa only [pow_two,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv, show a⁻¹*b⁻¹=(b*a)⁻¹ by group, ← rel]
  exact ((Commute.refl (a*b)).pow_left 2).inv_left

theorem Pair.trace_braid (p : Pair s t a b) (h : a*b*a = b*a*b) : HasPath S := by
  apply p.trace_short hc vt
  right
  calc
    _ = a⁻¹*(b*a*b)*b := by rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = b*a*b := by rw [← h];group;exact h.symm
    _ = _ := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc (b*a⁻¹),mul_assoc b a⁻¹,
        cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]

theorem Pair.trace_opposite (p : Pair s t a b) (h : a*b*a⁻¹*b*a*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_braid hc vt
  apply mul_inv_eq_one.mp
  calc
    _ = (a*b⁻¹) * (a*b*a⁻¹*b*a*b⁻¹) * (a*b⁻¹)⁻¹ := by group
    _ = _ := by rw [h];simp

end
section
variable [Finite G] (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include conn vt

theorem Pair.trace_word4 (p : Pair s t a b) (c d : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (rel : a*b*c*d = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rw [hc,hd] at rel
  · apply p.trace_4 conn vt
    exact rel
  · apply p.trace_4a conn vt
    exact rel
  · apply p.flip.trace_4a conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_4b conn vt
    exact rel

theorem Pair.trace_word6 (p : Pair s t a b) (c d e f : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (rel : a*b*c*d*e*f = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rw [hc,hd,he,hf] at rel
  · apply p.trace_hex conn vt
    exact rel
  · apply p.trace_mixed conn vt
    exact rel
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    exact rel
  · apply p.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_opposite conn vt
    exact rel
  · apply p.flip.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.left_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)



end
end Gillibert.Two
end

section
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {C : Subgroup G}
    {s t : S} {a b h c w : G} {q : G →* H} {n : ℕ}



def Seam (C : Subgroup G) (a b w : G) : Prop :=
  ∀ J : Subgroup G, J < C → w ∈ J →
    ∃ d ∈ C, d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G) ∧ d ∉ J

theorem Frame.seam [Finite G] [IsMulCommutative C] (r : Frame s t a b)
    (hw : w ∈ C) (ok : Seam C a b w) :
    Core.Lists {z : C | (gGraph G S).Adj (point t w) (z • point s 1)} Set.univ := by
  let D := {z : C | (gGraph G S).Adj (point t w) (z • point s 1)}
  change Core.Lists D (⊤ : Subgroup C)
  refine Core.lists_of_chain _ _ (fun _ _ => trivial) ?_
  intro J lt
  have adj (d : G) (hd : d ∈ C)
      (e : d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G)) :
      (⟨(d*w)⁻¹,C.inv_mem (C.mul_mem hd hw)⟩ : C) ∈ D := by
    change (gGraph G S).Adj (point t w) (point s (1*((d*w)⁻¹)⁻¹))
    rw [one_mul,inv_inv,Core.adj_product,r.left,r.right,mul_inv_cancel_right]
    exact ⟨r.ne.symm,e⟩
  let L := J.map C.subtype
  have strict : L < C := by
    refine lt_of_le_of_ne (fun _ ⟨x,_,e⟩ => e ▸ x.2) ?_
    intro eq
    apply lt.ne
    apply top_unique
    intro x _
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp (show (x:G) ∈ L by rw [eq]; exact x.2)
    exact (show y = x from Subtype.ext ey) ▸ hy
  have miss : ∃ z ∈ D, z ∉ J := by
    by_contra! h
    have incl (d : G) (hd : d ∈ C)
        (e : d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G)) : d*w ∈ L := by
      have g : (d*w)⁻¹ ∈ L := Subgroup.mem_map.mpr ⟨_,h _ (adj _ hd e),rfl⟩
      exact L.inv_mem_iff.mp g
    have lw : w ∈ L := by
      simpa using incl 1 C.one_mem ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩
    obtain ⟨u,hu,e,no⟩ := ok L strict lw
    exact no ((L.mul_mem_cancel_right lw).mp (incl u hu e))
  obtain ⟨z,hz,out⟩ := miss
  refine ⟨z,hz,out,Subgroup.mem_normalizer_iff.mpr (fun k => ?_)⟩
  rw [show z*k=k*z from Subtype.ext (setLike_mul_comm z.2 k.2),mul_inv_cancel_right]

theorem Frame.zig_path [Finite G] [Finite H] [C.Normal] [IsMulCommutative C]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective q) (ker : q.ker = C)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (eq : orderOf (s:G) = orderOf (t:G))
    (size : n+1 = Nat.card (Cycles (q s)))
    (cross : c = (a*b)⁻¹*(b*a)) (mem : c ∈ C)
    (ok : Seam C a b (zig (a*b) c n)) : HasPath S := by
  have comm : q a*q b = q b*q a := by
    rw [cross,← ker,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,inv_mul_eq_one] at mem
    exact mem
  have sizes (u : S) : n+1 = Nat.card (Cycles (q u)) := by
    rcases r.all u with h|h
    · exact h ▸ size
    · exact h ▸ size.trans (projected_size ker free eq)
  have lad := r.ladder hc sur ker comm sizes cross
  obtain ⟨l,ch,hd,tl,nd,span⟩ := lad.strip mem n 0 (by omega) C.one_mem
  simp only [post,shift,pow_zero,inv_one,mul_one,one_mul,Bool.false_eq_true,if_false,if_true] at hd tl
  have stable : Layer.Stable C (gGraph G S).Adj :=
    fun z => (Product.incidence_of_pair hc s t r.ne r.all).stable z.1
  exact Layer.strip_lift stable (fun g k => Subtype.ext (setLike_mul_comm g.2 k.2))
    (bundle_free free) (bundle_eq C) nd
    (fun v => (span v).mpr (r.post_cover hc sur ker comm sizes v))
    ch hd tl (fun _ e => e) (r.seam (zig_mem mem _ _) ok)


end Gillibert.Two
end

section
/-!
For a vanishing zigzag voltage, conjugation by h must act either
trivially or by inversion on the cyclic subgroup generated by c.
-/

open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {C : Subgroup G} {h c : G}

def turn (g : G) : MulAut G := MulAut.conj g⁻¹

theorem turn_def (g x : G) : turn g x = g⁻¹*x*g := by simp [turn]

theorem turn_mem [C.Normal] {x : G} (g : G) (hx : x ∈ C) : turn g x ∈ C :=
  (inferInstance : C.Normal).conj_mem _ hx _

theorem turn_mul (g k x : G) : turn (g*k) x = turn k (turn g x) := by
  simp only [turn_def]
  group

theorem map_zig (q : G →* H) (h c : G) (n : ℕ) :
    q (zig h c n) = zig (q h) (q c) n := by
  induction n with
  | zero => simp [zig]
  | succ n ih => simp only [zig,map_mul,map_inv,ih]

theorem zig_turn (h c : G) (n : ℕ) :
    zig h c (n+1) = (turn h (zig h c n))⁻¹ * c := by rw [zig,turn_def]

theorem zig_ratio [C.Normal] [IsMulCommutative C] (hc : c ∈ C) (h : G) (n : ℕ) :
    zig h c (n+1) * (zig h c n)⁻¹ =
      if n%2 = 0 then turn (h^n) c else (turn (h^n) c)⁻¹ := by
  induction n with
  | zero => simp [zig,turn_def]
  | succ n ih =>
    have step : zig h c (n+1+1) * (zig h c (n+1))⁻¹ =
        (turn h (zig h c (n+1) * (zig h c n)⁻¹))⁻¹ := by
      conv_rhs => rw [setLike_mul_comm (zig_mem hc _ _) (C.inv_mem (zig_mem hc _ _))]
      rw [zig_turn h c (n+1),map_mul,map_inv,zig_turn h c n]
      group
    rw [step,ih,pow_succ,turn_mul]
    by_cases e : n%2 = 0
    · rw [if_pos e,if_neg (show (n+1)%2 ≠ 0 by omega)]
    · rw [if_neg e,if_pos (show (n+1)%2 = 0 by omega),map_inv,inv_inv]

theorem zig_reversed (rev : turn h c = c⁻¹) (n : ℕ) : zig h c n = c^n := by
  induction n with
  | zero => simp [zig]
  | succ n ih => rw [zig_turn,ih,map_pow,rev,inv_pow,inv_inv,pow_succ]

theorem zig_vanish [C.Normal] [IsMulCommutative C] (hc : c ∈ C) {n : ℕ}
    (period : turn (h^(n+1)) c = c) (bad : zig h c n = 1) :
    if n%2 = 0 then turn h c = c else turn h c = c⁻¹ ∧ c^n = 1 := by
  have eq := zig_ratio hc h n
  rw [zig_turn,bad,map_one,inv_one,one_mul,mul_one] at eq
  rw [pow_succ,turn_mul] at period
  split_ifs at eq ⊢ with e
  · exact (congrArg (turn h) eq).trans period
  · have inv : turn h c = c⁻¹ := by
      calc
        _ = turn h (turn (h^n) c)⁻¹ := congrArg (turn h) eq
        _ = _ := by rw [map_inv,period]
    exact ⟨inv,(zig_reversed inv n).symm.trans bad⟩

end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {C : Subgroup G} {a b c : G}

def twist (a b : G) : G := (a*b)⁻¹*(b*a)

theorem map_twist (q : G →* H) (a b : G) : q (twist a b) = twist (q a) (q b) := by
  simp only [twist,map_mul,map_inv]

theorem twist_rev [C.Normal] (e : C = Subgroup.zpowers (twist a b)) :
    C = Subgroup.zpowers (twist a b⁻¹) := by
  have eq : twist a b⁻¹ = (MulAut.conj b).toMonoidHom (twist a b)⁻¹ := by
    change twist a b⁻¹ = b*(twist a b)⁻¹*b⁻¹
    rw [twist,twist]
    group
  rw [eq,← MonoidHom.map_zpowers,Subgroup.zpowers_inv,← e]
  exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (Subgroup.le_normalizer_of_normal (Subgroup.mem_top b))).symm

theorem turn_fixed : turn b c = c ↔ Commute b c := by
  rw [turn_def,mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]
  rfl

theorem turn_period [C.Normal] [IsMulCommutative C] {m : ℕ}
    (mem : twist a b ∈ C) (ab : Commute (a^m) b) (ba : Commute (b^m) a) :
    turn ((a*b)^m) (twist a b) = twist a b := by
  let q := QuotientGroup.mk' C
  have comm : Commute (q a) (q b) := by
    have eq : q (twist a b) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    rw [map_twist,twist,inv_mul_eq_one] at eq
    exact eq
  have left : Commute (a^m) (twist a b) := by
    have aa := Commute.refl a |>.pow_left m
    exact (aa.mul_right ab).inv_right.mul_right (ab.mul_right aa)
  have right : Commute (b^m) (twist a b) := by
    have bb := Commute.refl b |>.pow_left m
    exact (ba.mul_right bb).inv_right.mul_right (bb.mul_right ba)
  let d := (a^m*b^m)⁻¹*(a*b)^m
  have hd : d ∈ C := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q d = 1
    unfold d
    rw [map_mul,map_inv,map_mul,map_pow,map_pow,map_pow,map_mul,
      comm.mul_pow,inv_mul_cancel]
  have z : Commute d (twist a b) := setLike_mul_comm hd mem
  rw [show (a*b)^m = a^m*b^m*d by unfold d; group,turn_fixed]
  exact (left.mul_left right).mul_left z

theorem turn_double (fixed : turn (b^2) c = c) : turn (b^2) (turn b c) = turn b c := by
  rw [← turn_mul,show b*b^2 = b^2*b from (Commute.refl b).pow_right 2,turn_mul,fixed]

theorem turn_unit [C.Normal] [IsMulCommutative C] (hc : c ∈ C) {n : ℕ}
    (fixed : turn (b^2) c = c) (ord : c^n = 1) (odd : n%2 ≠ 0)
    (norm : (b*c)^(n+1) = b^(n+1)) : turn b c = c⁻¹ := by
  let k := (n+1)/2
  have eq : n+1 = 2*k := by unfold k;omega
  let d := turn b c * c
  have comm : Commute (b^2) d :=
    (turn_fixed.mp (turn_double fixed)).mul_right (turn_fixed.mp fixed)
  have dk : d^k = 1 := by
    rw [eq,pow_mul,pow_mul,show (b*c)^2=b^2*d by unfold d;rw [turn_def,pow_two,pow_two];group,
      comm.mul_pow] at norm
    exact mul_left_cancel (norm.trans (mul_one _).symm)
  have dn : d^n = 1 := by
    have h : Commute (turn b c) c := setLike_mul_comm (turn_mem _ hc) hc
    unfold d
    rw [h.mul_pow,← map_pow,ord,map_one,mul_one]
  have dm : d^(n+1) = 1 := by rw [eq,mul_comm,pow_mul,dk,one_pow]
  rw [pow_succ,dn,one_mul] at dm
  exact eq_inv_of_mul_eq_one_left dm

end Gillibert.Two
end

section
/-!
The two orientations cannot both give trivial voltage unless the
commutator is central. No primality or coprimality is needed.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {a b c : G}

theorem zig_both [C.Normal] [IsMulCommutative C] {n : ℕ}
    (gen : C = Subgroup.zpowers (twist a b))
    (ab : Commute (a^(n+1)) b) (ba : Commute (b^(n+1)) a)
    (bad : zig (a*b) (twist a b) n = 1)
    (rev : zig (a*b⁻¹) (twist a b⁻¹) n = 1) :
    Commute a (twist a b) ∧ Commute b (twist a b) := by
  let c := twist a b
  let d := twist a b⁻¹
  have hc : c ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  have hd : d ∈ C := by rw [twist_rev gen]; exact Subgroup.mem_zpowers _
  have cd : c ∈ Subgroup.zpowers d := by rw [← show C = Subgroup.zpowers d from twist_rev gen]; exact hc
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp cd
  have base := zig_vanish hc (turn_period hc ab ba) bad
  have bp : Commute ((b⁻¹)^(n+1)) a := by rw [inv_pow]; exact ba.inv_left
  have inv := zig_vanish hd (turn_period hd ab.inv_right bp) rev
  have pp : a*b = (a*b⁻¹)*b^2 := by rw [pow_two];group
  by_cases even : n%2 = 0
  · rw [if_pos even] at base inv
    have e : turn (a*b⁻¹) c = c := by rw [← hi,map_zpow,inv]
    have fixed : turn (b^2) c = c := by
      change turn (a*b) c = c at base
      rwa [pp,turn_mul,e] at base
    have ca : Commute (b^(n+1)) c := by
      have bb := Commute.refl b |>.pow_left (n+1)
      exact (ba.mul_right bb).inv_right.mul_right (bb.mul_right ba)
    have cb : Commute b c := by
      have bn : Commute (b^n) c := by
        have h := (turn_fixed.mp fixed).pow_left (n/2)
        rw [← pow_mul,show 2*(n/2)=n by omega] at h
        exact h
      rw [pow_succ] at ca
      simpa using bn.inv_left.mul_left ca
    exact ⟨by simpa using (turn_fixed.mp base).mul_left cb.inv_left,cb⟩
  · rw [if_neg even] at base inv
    have e : turn (a*b⁻¹) c = c⁻¹ := by rw [← hi,map_zpow,inv.1,inv_zpow]
    have fixed : turn (b^2) c = c := by
      have r : turn (a*b) c = c⁻¹ := base.1
      rwa [pp,turn_mul,e,map_inv,inv_inj] at r
    have norm : (b*c)^(n+1) = b^(n+1) := by
      rw [show b*c = turn a b by rw [turn_def]; unfold c twist;group,← map_pow]
      exact (turn_fixed.mpr ba.symm)
    have ib := turn_unit hc fixed base.2 even norm
    have central : Commute a c := by
      apply turn_fixed.mp
      apply (turn b).injective
      rw [← turn_mul,base.1,ib]
    have cm : c^(n+1) = 1 := by
      have power : (a*c⁻¹)^(n+1) = a^(n+1) := by
        rw [show a*c⁻¹ = turn b a by rw [turn_def]; unfold c twist;group,← map_pow]
        exact (turn_fixed.mpr ab.symm)
      rw [central.inv_right.mul_pow,inv_pow] at power
      exact inv_eq_one.mp (mul_left_cancel (power.trans (mul_one _).symm))
    rw [pow_succ,base.2,one_mul] at cm
    change Commute a c ∧ Commute b c
    rw [cm]
    exact ⟨Commute.one_right _,Commute.one_right _⟩

end Gillibert.Two
end

section
/-!
If the commutator subgroup has a single maximal proper subgroup,
a failure of the construction makes its top quotient central.
-/
open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H Q : Type} [Group G] [Group H] [Group Q] {S : Set G}
    {C : Subgroup G} {s t : S} {a b w : G} {f : G →* H}

theorem trivial_seam (kill : ∀ J : Subgroup G, J < C → J ≤ f.ker)
    (bad : ¬ Seam C a b w) :
    f w = 1 ∧ ∀ d ∈ C, d ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G) →
      f d = 1 := by
  unfold Seam at bad
  push Not at bad
  obtain ⟨J,lt,hw,all⟩ := bad
  exact ⟨MonoidHom.mem_ker.mp (kill _ lt hw),fun d hd h =>
    MonoidHom.mem_ker.mp (kill _ lt (all _ hd h))⟩

theorem Frame.power_falls (r : Frame s t a b) (hc : (gGraph G S).Connected)
    {q : G →* Q} (sur : Function.Surjective q) (comm : q a*q b = q b*q a)
    {m : ℕ} (size : m = Nat.card (Cycles (q s))) :
    q b ^ m ∈ Subgroup.zpowers (q a) := by
  have hn : (Subgroup.zpowers (q a)).Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply r.project hc sur
    · exact Subgroup.le_normalizer (Subgroup.mem_zpowers _)
    · rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
      change Subgroup.zpowers (q b*q a*(q b)⁻¹) = Subgroup.zpowers (q a)
      rw [← comm,mul_inv_cancel_right]
  have eq : Subgroup.zpowers (q s) = Subgroup.zpowers (q a) := by
    rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,r.left]
  rw [size,Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel
    (Subgroup.zpowers (q s))),← Subgroup.index_eq_card,eq]
  exact Subgroup.pow_index_mem _ _

theorem Frame.halted [Finite G] [C.Normal] [IsMulCommutative C]
    (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (free : ∀ u : S, Subgroup.zpowers (u:G) ⊓ C = ⊥)
    (eq : orderOf (s:G) = orderOf (t:G))
    (gen : C = Subgroup.zpowers (twist a b))
    (fsur : Function.Surjective f) (kill : ∀ J : Subgroup G, J < C → J ≤ f.ker)
    (no : ¬ HasPath S) :
    Commute (f a) (f (twist a b)) ∧ Commute (f b) (f (twist a b)) := by
  let q := QuotientGroup.mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  have ker : q.ker = C := QuotientGroup.ker_mk' _
  obtain ⟨n,size⟩ : ∃ n, n+1 = Nat.card (Cycles (q s)) :=
    ⟨_,Nat.sub_add_cancel Nat.card_pos⟩
  have cp : twist a b ∈ C := by rw [gen]; exact Subgroup.mem_zpowers _
  have cm : twist a b⁻¹ ∈ C := by rw [twist_rev gen]; exact Subgroup.mem_zpowers _
  have p := trivial_seam kill (mt (r.zig_path hc sur ker free eq size rfl cp) no)
  have m := trivial_seam kill (mt (r.rev.zig_path hc sur ker free eq size rfl cm) no)
  have comm : q a*q b = q b*q a := by
    have e : q (twist a b) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact cp)
    rwa [map_twist,twist,inv_mul_eq_one] at e
  have z (x : G) (hx : x ∈ Subgroup.zpowers a)
      (y : G) (hy : y ∈ Subgroup.zpowers b) (e : q x = q y) : f x = f y := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact p.2 _ (by rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel])
      ⟨x,hx,y⁻¹,(Subgroup.zpowers b).inv_mem hy,rfl⟩
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (r.power_falls hc sur comm size)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp
    (r.flip.power_falls hc sur comm.symm (size.trans (projected_size ker free eq)))
  have ab : Commute ((f a)^(n+1)) (f b) := by
    have e := z _ ((Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers _) (n+1))
      _ ((Subgroup.zpowers b).zpow_mem (Subgroup.mem_zpowers _) j)
      (by rw [map_pow,map_zpow,hj])
    rw [← map_pow,e,map_zpow]
    exact (Commute.refl _).zpow_left _
  have ba : Commute ((f b)^(n+1)) (f a) := by
    have e := z _ ((Subgroup.zpowers a).zpow_mem (Subgroup.mem_zpowers _) i)
      _ ((Subgroup.zpowers b).pow_mem (Subgroup.mem_zpowers _) (n+1))
      (by rw [map_zpow,map_pow,hi])
    rw [← map_pow,← e,map_zpow]
    exact (Commute.refl _).zpow_left _
  have norm : (Subgroup.zpowers (twist (f a) (f b))).Normal := by
    rw [← map_twist,← MonoidHom.map_zpowers,← gen]
    exact Subgroup.Normal.map inferInstance f fsur
  rw [map_twist]
  refine zig_both (C := Subgroup.zpowers _) rfl ab ba ?_ ?_
  · simpa only [map_zig,map_mul,map_inv,twist] using p.1
  · simpa only [map_zig,map_mul,map_inv,twist] using m.1


end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G}
    {C : Subgroup G} {s t : S} {a b c : G} {f : G →* H} {p n : ℕ}

theorem power_normal [C.Normal] (e : C = Subgroup.zpowers c) (k : ℕ) :
    (Subgroup.zpowers (c^k)).Normal := by
  constructor
  intro u hu g
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hc : MulAut.conj g c ∈ Subgroup.zpowers c := by
    rw [← e]
    exact (inferInstance : C.Normal).conj_mem _ (by rw [e]; exact Subgroup.mem_zpowers _) _
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hc
  change MulAut.conj g ((c^k)^i) ∈ _
  rw [map_zpow,map_pow,← hj,← zpow_natCast (c^j) k,← zpow_mul c j,mul_comm j,zpow_mul c (↑k),zpow_natCast]
  exact ((Subgroup.zpowers (c^k)).zpow_mem ((Subgroup.zpowers (c^k)).zpow_mem
    (Subgroup.mem_zpowers _) j) i)

theorem power_gap [Finite G] (hp : p.Prime) (card : orderOf c = p^n)
    (J : Subgroup G) (lt : J < Subgroup.zpowers c) : J ≤ Subgroup.zpowers (c^p) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (lt.le hu))
  have div : p ∣ i := by
    by_contra no
    have cop : (orderOf c).Coprime i := by
      rw [card];exact (hp.coprime_iff_not_dvd.mpr no).pow_left _
    have le := Nat.le_of_dvd Nat.card_pos (J.orderOf_dvd_natCard hu)
    rw [cop.orderOf_pow] at le
    have strict := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr lt)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at strict
    change Nat.card J < Nat.card (Subgroup.zpowers c) at strict
    rw [Nat.card_zpowers] at strict
    exact strict.not_ge le
  obtain ⟨k,rfl⟩ := div
  rw [pow_mul]
  exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _

theorem Frame.comm_all (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (sur : Function.Surjective f) {u : H} (ha : Commute (f a) u) (hb : Commute (f b) u) (v : H) :
    Commute v u := by
  let L := Subgroup.centralizer ({u} : Set H)
  have eq := r.project hc sur L (Subgroup.mem_centralizer_singleton_iff.mpr ha)
    (Subgroup.mem_centralizer_singleton_iff.mpr hb)
  exact Subgroup.mem_centralizer_singleton_iff.mp (show v ∈ L by rw [eq];trivial)

theorem Frame.comm_mem [C.Normal] (r : Frame s t a b) (hc : (gGraph G S).Connected)
    (mem : twist a b ∈ C) (u v : G) : u*v*u⁻¹*v⁻¹ ∈ C := by
  let q := QuotientGroup.mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  have ab : Commute (q a) (q b) := by
    have e : q (twist a b) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    rw [map_twist,twist,inv_mul_eq_one] at e
    exact e
  have eq := r.comm_all hc sur (r.comm_all hc sur (Commute.refl _) ab.symm (q v)).symm
    (r.comm_all hc sur ab (Commute.refl _) (q v)).symm (q u)
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,eq.eq,mul_inv_cancel_right,mul_inv_cancel]

theorem Frame.cyclic_normal [C.Normal] [IsCyclic C] (r : Frame s t a b)
    (hc : (gGraph G S).Connected) (mem : twist a b ∈ C)
    (incl : ∀ L : Subgroup G, L.Normal → (∀ u v : G, u*v*u⁻¹*v⁻¹ ∈ L) → C ≤ L) :
    C = Subgroup.zpowers (twist a b) := by
  obtain ⟨d,hd⟩ := IsCyclic.exists_generator (α := C)
  have gen : C = Subgroup.zpowers (d:G) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr d.2)
    intro x hx
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hd ⟨x,hx⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨i,by
      simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hi⟩
  have norm : (Subgroup.zpowers (twist a b)).Normal := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (gen ▸ mem)
    rw [← hi]
    have nd : (Subgroup.zpowers (d:G)).Normal := gen ▸ (inferInstance : C.Normal)
    constructor
    intro x hx g
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp
      (nd.conj_mem _ (Subgroup.mem_zpowers _) g)
    change MulAut.conj g (((d:G)^i)^j) ∈ _
    rw [map_zpow,map_zpow,MulAut.conj_apply,← hk,← zpow_mul (d:G) k i,mul_comm k,zpow_mul (d:G) i k]
    exact (Subgroup.zpowers _).zpow_mem ((Subgroup.zpowers _).zpow_mem
      (Subgroup.mem_zpowers _) k) j
  exact le_antisymm (incl _ norm (r.comm_mem hc (Subgroup.mem_zpowers _)))
    (Subgroup.zpowers_le.mpr mem)

end Gillibert.Two
end

section
/-!
For p odd an order-p conjugation on a normal cyclic p-group has
a norm whose kernel has exponent dividing p.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {u b c : G} {p n : ℕ}

theorem turn_fixes [Finite G] [C.Normal] (gen : C = Subgroup.zpowers c)
    (hp : p.Prime) (hb : b^p = 1) (hu : u ∈ C) (ord : u^p = 1) : turn b u = u := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (show u ∈ Subgroup.zpowers c from gen ▸ hu))
  have : (Subgroup.zpowers u).Normal := hj ▸ power_normal gen j
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (turn_mem b (Subgroup.mem_zpowers u)))
  have iter (m : ℕ) : turn (b^m) u = u^(k^m) := by
    induction m with
    | zero => simp [turn_def]
    | succ m ih => rw [pow_succ b,turn_mul,ih,map_pow,← hk,← pow_mul,pow_succ' k]
  have : Fact p.Prime := ⟨hp⟩
  have congr : k^p ≡ k [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.pow_card]
  have e := iter p
  rw [hb,pow_eq_pow_of_modEq congr ord,hk] at e
  simpa [turn_def] using e.symm

def drift (b u : G) (m : ℕ) := (b^m)⁻¹*(b*u)^m

theorem drift_step (b u : G) (m : ℕ) : drift b u (m+1) = turn b (drift b u m)*u := by
  rw [turn_def,drift,drift,pow_succ,pow_succ]
  group

theorem drift_pow [C.Normal] [IsMulCommutative C] (hu : u ∈ C) (b : G) (m k : ℕ) :
    drift b u m ∈ C ∧ drift b (u^k) m = (drift b u m)^k := by
  induction m with
  | zero => simp [drift]
  | succ m ih =>
    have h := turn_mem b ih.1
    have comm : Commute (turn b (drift b u m)) u := setLike_mul_comm h hu
    rw [drift_step,drift_step,ih.2,map_pow,comm.mul_pow]
    exact ⟨C.mul_mem h hu,rfl⟩

theorem drift_central [C.Normal] [IsMulCommutative C] (hu : u ∈ C)
    (fixed : turn b (turn b u*u⁻¹) = turn b u*u⁻¹) (m : ℕ) :
    drift b u m = (turn b u*u⁻¹)^(∑ i ∈ Finset.range m, i) * u^m := by
  let d := turn b u*u⁻¹
  have h : Commute d u := setLike_mul_comm (C.mul_mem (turn_mem b hu) (C.inv_mem hu)) hu
  induction m with
  | zero => simp [drift]
  | succ m ih =>
    have e : (turn b u)^m = d^m*u^m := by rw [← h.mul_pow];simp [d]
    rw [drift_step,ih,map_mul,map_pow,map_pow,fixed,e,Finset.sum_range_succ,pow_add,pow_succ u]
    simp only [d,mul_assoc]

theorem norm_kernel [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (hp : p.Prime) (odd : p ≠ 2)
    (hb : b^p = 1) (hu : u ∈ C) (ord : u^(p^n) = 1)
    (norm : drift b u p = 1) : u^p = 1 := by
  induction n generalizing u with
  | zero => simp at ord; rw [ord,one_pow]
  | succ n ih =>
    rw [pow_succ',pow_mul] at ord
    have sub := ih (C.pow_mem hu p) ord (by rw [(drift_pow hu b p p).2,norm,one_pow])
    let d := turn b u*u⁻¹
    have hd := turn_mem b hu
    have md : d ∈ C := C.mul_mem hd (C.inv_mem hu)
    have dp : d^p = 1 := by
      have h : Commute (turn b u) u⁻¹ := setLike_mul_comm hd (C.inv_mem hu)
      unfold d
      rw [h.mul_pow,← map_pow,turn_fixes gen hp hb (C.pow_mem hu p) sub,inv_pow,mul_inv_cancel]
    have div : p ∣ ∑ i ∈ Finset.range p, i := by
      have pair : p ∣ (∑ i ∈ Finset.range p, i)*2 := by
        rw [Finset.sum_range_id_mul_two]
        exact dvd_mul_right _ _
      exact (hp.dvd_mul.mp pair).resolve_right (fun h => odd ((Nat.prime_dvd_prime_iff_eq
        hp Nat.prime_two).mp h))
    have van : d^(∑ i ∈ Finset.range p, i) = 1 := by
      obtain ⟨k,hk⟩ := div
      rw [hk,pow_mul,dp,one_pow]
    rwa [drift_central hu (turn_fixes gen hp hb md dp),van,one_mul] at norm

end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {a b c u : G} {p n : ℕ}

noncomputable def peak (a : G) (p : ℕ) := a^(orderOf a / p)

omit [Finite G] in
theorem peak_mem (a : G) (p : ℕ) : peak a p ∈ Subgroup.zpowers a :=
  (Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers _) _

theorem peak_order (dvd : p ∣ orderOf a) : orderOf (peak a p) = p :=
  orderOf_pow_orderOf_div (orderOf_pos _).ne' dvd

theorem peak_covers (dvd : p ∣ orderOf a) (hu : u ∈ Subgroup.zpowers a) (ord : u^p = 1) :
    u ∈ Subgroup.zpowers (peak a p) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hu)
  rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one] at ord
  have pos : 0 < p := Nat.pos_of_dvd_of_pos dvd (orderOf_pos _)
  have div : orderOf a / p ∣ i := by
    exact Nat.dvd_of_mul_dvd_mul_right pos (by rwa [Nat.div_mul_cancel dvd])
  obtain ⟨j,rfl⟩ := div
  rw [pow_mul]
  exact (Subgroup.zpowers (peak a p)).pow_mem (Subgroup.mem_zpowers _) _

theorem peak_eq (hu : u ∈ Subgroup.zpowers a) (ord : orderOf u = p) :
    Subgroup.zpowers (peak a p) = Subgroup.zpowers u := by
  have div : p ∣ orderOf a := by
    rw [← ord,← Nat.card_zpowers a]
    exact (Subgroup.zpowers a).orderOf_dvd_natCard hu
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (peak_covers div hu (by rw [← ord,pow_orderOf_eq_one])))
  rw [Nat.card_zpowers,Nat.card_zpowers,peak_order div,ord]

theorem shared_peak (hp : p.Prime) (card : orderOf c = p^n)
    (hit : Subgroup.zpowers a ⊓ Subgroup.zpowers c ≠ ⊥) :
    p ∣ orderOf a ∧ p ∣ orderOf c ∧
      Subgroup.zpowers (peak a p) = Subgroup.zpowers (peak c p) := by
  obtain ⟨u,hu,ne⟩ := Set.not_subset.mp (show ¬ Subgroup.zpowers a ⊓ Subgroup.zpowers c ≤ ⊥
    from fun h => hit (le_bot_iff.mp h))
  have da := (Subgroup.zpowers a).orderOf_dvd_natCard hu.1
  have dc := (Subgroup.zpowers c).orderOf_dvd_natCard hu.2
  rw [Nat.card_zpowers] at da dc
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (dc.trans (dvd_of_eq card))
  have pos : i ≠ 0 := by
    intro e
    rw [e,pow_zero,orderOf_eq_one_iff] at hi
    exact ne (Subgroup.mem_bot.mpr hi)
  have div : p ∣ orderOf u := by rw [hi];exact dvd_pow_self _ pos
  have ma : peak u p ∈ Subgroup.zpowers a :=
    (Subgroup.zpowers a).pow_mem hu.1 _
  have mc : peak u p ∈ Subgroup.zpowers c :=
    (Subgroup.zpowers c).pow_mem hu.2 _
  exact ⟨div.trans da,div.trans dc,(peak_eq ma (peak_order div)).trans
    (peak_eq mc (peak_order div)).symm⟩

theorem shared_disjoint (hp : p.Prime) (card : orderOf c = p^n)
    (hit : Subgroup.zpowers a ⊓ Subgroup.zpowers c ≠ ⊥)
    (disj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    Subgroup.zpowers b ⊓ Subgroup.zpowers c = ⊥ := by
  by_contra hb
  obtain ⟨_,div,xa⟩ := shared_peak hp card hit
  obtain ⟨_,_,xb⟩ := shared_peak hp card hb
  have mem : peak c p ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b := by
    have le (d : G) (e : Subgroup.zpowers (peak d p) = Subgroup.zpowers (peak c p)) :
        peak c p ∈ Subgroup.zpowers d :=
      (Subgroup.zpowers_le.mpr (peak_mem d p)) (by rw [e];exact Subgroup.mem_zpowers _)
    exact ⟨le a xa,le b xb⟩
  rw [disj,Subgroup.mem_bot] at mem
  exact hp.ne_one ((peak_order div).symm.trans (orderOf_eq_one_iff.mpr mem))

end Gillibert.Two
end

section
/-!
For a norm under an automorphism of prime period, prime factors
strictly below the period cannot occur in the kernel of the norm on
a normal cyclic group.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Subgroup G} {a b c u : G} {p q : ℕ}

def Below (p : ℕ) (u : G) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ orderOf u → q ≤ p

theorem cyclic_sub_normal [Finite G] [C.Normal] (gen : C = Subgroup.zpowers c)
    (hu : u ∈ C) : (Subgroup.zpowers u).Normal := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (show u ∈ Subgroup.zpowers c from gen ▸ hu))
  rw [← show c^i=u from e]
  exact power_normal gen i

theorem turn_power [Finite G] [(Subgroup.zpowers u).Normal] (b : G) :
    ∃ k : ℕ, ∀ i : ℕ, turn (b^i) u = u^(k^i) := by
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (turn_mem b (Subgroup.mem_zpowers u)))
  refine ⟨k,fun i => ?_⟩
  induction i with
  | zero => simp [turn_def]
  | succ i ih => rw [pow_succ b,turn_mul,ih,map_pow,← hk,← pow_mul,pow_succ' k]

theorem smaller_fixed [Finite G] [(Subgroup.zpowers u).Normal]
    (hp : p.Prime) (hq : q.Prime) (lt : q < p) (ord : orderOf u=q)
    (pow : b^p = 1) : turn b u = u := by
  obtain ⟨k,h⟩ := turn_power (u := u) b
  have : Fact q.Prime := ⟨hq⟩
  have v : (k : ZMod q)^p = 1 := by
    have e : u^(k^p)=u^1 := by rw [← h,pow,turn_def,inv_one,one_mul,mul_one,pow_one]
    rw [pow_eq_pow_iff_modEq,ord,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at e
    exact e
  have nz : (k : ZMod q) ≠ 0 := by
    intro eq
    rw [eq,zero_pow hp.ne_zero] at v
    exact zero_ne_one v
  have short : (k : ZMod q)^(q-1)=1 := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ,Nat.sub_add_cancel hq.pos,ZMod.pow_card,one_mul]
  have e := (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr v)
  have one : orderOf (k : ZMod q)=1 := by
    refine e.resolve_right ?_
    intro d
    have div := orderOf_dvd_iff_pow_eq_one.mpr short
    rw [d] at div
    have := Nat.le_of_dvd (show 0<q-1 by have := hq.one_lt;omega) div
    omega
  have eq : u^k=u^1 := by
    rw [pow_eq_pow_iff_modEq,ord,← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    exact orderOf_eq_one_iff.mp one
  simpa only [pow_one] using (h 1).trans (by simpa only [pow_one] using eq : u^(k^1)=u^1)

theorem norm_order [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (hp : p.Prime) (pow : b^p=1)
    (mem : u ∈ C) (low : Below p u) (norm : drift b u p=1) :
    ∃ n : ℕ, orderOf u = p^n := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos u).ne' ?_⟩
  intro q hq div
  by_contra ne
  have lt := lt_of_le_of_ne (low q hq div) ne
  let w := peak u q
  have mw : w ∈ C := C.pow_mem mem _
  have : (Subgroup.zpowers w).Normal := cyclic_sub_normal gen mw
  have ow : orderOf w=q := peak_order div
  have fixed := smaller_fixed hp hq lt ow pow
  have dw : drift b w p=1 := by
    unfold w peak
    rw [(drift_pow mem _ _ _).2,norm,one_pow]
  rw [drift,(turn_fixed.mp fixed).mul_pow,inv_mul_cancel_left] at dw
  have d := orderOf_dvd_iff_pow_eq_one.mpr dw
  rw [ow] at d
  exact ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)

theorem below_norm [Finite G] [C.Normal] [IsMulCommutative C]
    (gen : C = Subgroup.zpowers c) (hp : p.Prime) (odd : p ≠ 2) (pow : b^p=1)
    (mem : u ∈ C) (low : Below p u) (norm : drift b u p=1) : u^p=1 := by
  obtain ⟨n,h⟩ := norm_order gen hp pow mem low norm
  exact norm_kernel gen hp odd pow mem (by rw [← h,pow_orderOf_eq_one]) norm

end Gillibert.Two
end

section
/-! # A pair whose commutator generates the derived subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {N L : Subgroup G} {x y c : G} {p q n : ℕ}

def bracket (x y : G) := x*y*x⁻¹*y⁻¹

theorem mem (x y : G) : bracket x y ∈ commutator G := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,bracket]
  simp only [map_mul,map_inv]
  rw [mul_comm (Abelianization.of x),mul_inv_cancel_right,mul_inv_cancel]

theorem maps [L.Normal] (x y : G) :
    bracket x y ∈ L ↔ Commute ((QuotientGroup.mk' L) x) ((QuotientGroup.mk' L) y) := by
  rw [← QuotientGroup.eq_one_iff,bracket]
  let f := QuotientGroup.mk' L
  change f (x*y*x⁻¹*y⁻¹) = 1 ↔ f x * f y = f y * f x
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc _ (f x)⁻¹,← mul_inv_rev,mul_inv_eq_one]

theorem all_commute {T : Type} [Group T] (f : G →* T) (gen : Subgroup.closure S = ⊤)
    (u : T) (h : ∀ s : S, Commute (f s) u) (x : G) : Commute (f x) u := by
  let M := (Subgroup.centralizer ({u} : Set T)).comap f
  have le : Subgroup.closure S ≤ M :=
    (Subgroup.closure_le _).mpr (fun s hs => Subgroup.mem_centralizer_singleton_iff.mpr (h ⟨s,hs⟩))
  exact Subgroup.mem_centralizer_singleton_iff.mp
    (Subgroup.mem_comap.mp (le (gen ▸ Subgroup.mem_top x)))

theorem derived [L.Normal] (gen : Subgroup.closure S = ⊤)
    (pairs : ∀ s t : S, bracket (s:G) (t:G) ∈ L) : commutator G ≤ L := by
  rw [commutator_def,Subgroup.commutator_le]
  intro u _ v _
  let f := QuotientGroup.mk' L
  refine (maps u v).mpr (all_commute f gen (f v) ?_ u)
  intro s
  exact (all_commute f gen (f s) (fun t => (maps _ _).mp (pairs t s)) v).symm

variable [Finite G]

omit [Finite G] in
theorem generator [IsCyclic N] : ∃ c : G, N = Subgroup.zpowers c := by
  obtain ⟨d,hd⟩ := IsCyclic.exists_generator (α := N)
  refine ⟨d,le_antisymm ?_ (Subgroup.zpowers_le.mpr d.2)⟩
  intro x hx
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hd ⟨x,hx⟩)
  exact Subgroup.mem_zpowers_iff.mpr ⟨i,by
    simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hi⟩

theorem pair [IsCyclic (commutator G)] (gen : Subgroup.closure S = ⊤)
    (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (non : commutator G ≠ ⊥) :
    ∃ a t : S, commutator G = Subgroup.zpowers (bracket (a:G) (t:G)) := by
  obtain ⟨c,hc⟩ := generator (N := commutator G)
  have size := card
  rw [hc,Nat.card_zpowers] at size
  have div : q ∣ orderOf c := by
    have h : n ≠ 0 := by
      intro e
      rw [e,pow_zero,orderOf_eq_one_iff] at size
      exact non (by rw [hc,size,Subgroup.zpowers_one_eq_bot])
    rw [size]; exact dvd_pow_self q h
  let L := Subgroup.zpowers (c^q)
  have : L.Normal := power_normal hc _
  by_contra! no
  have all : ∀ a t : S, bracket (a:G) (t:G) ∈ L := by
    intro a t
    have incl := Subgroup.zpowers_le.mpr (mem (a:G) (t:G))
    have strict := lt_of_le_of_ne incl (Ne.symm (no a t))
    rw [hc] at strict
    exact power_gap hq size _ strict (Subgroup.mem_zpowers _)
  have cL := derived gen all (show c ∈ commutator G from hc ▸ Subgroup.mem_zpowers _)
  have bound := Nat.le_of_dvd Nat.card_pos (L.orderOf_dvd_natCard cL)
  change orderOf c ≤ Nat.card (Subgroup.zpowers (c^q)) at bound
  rw [Nat.card_zpowers,orderOf_pow',Nat.gcd_eq_right div] at bound
  swap; · exact hq.ne_zero
  exact (Nat.div_lt_self (orderOf_pos _) hq.one_lt).not_ge bound


end
end Gillibert.General.Beam
end

section
/-! # The commutator is forced by one cyclic move -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {x a b : G} {p j : ℕ}

theorem extract {u : G} (cop : (Nat.card (commutator G)).Coprime p)
    (hu : u ∈ commutator G) (pow : u^p ∈ L) : u ∈ L := by
  have cc := cop.coprime_dvd_left ((commutator G).orderOf_dvd_natCard hu)
  have e : Subgroup.zpowers (u^p) = Subgroup.zpowers u := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)) ?_
    rw [Nat.card_zpowers,Nat.card_zpowers,cc.orderOf_pow]
  exact (Subgroup.zpowers_le.mpr pow) (e ▸ Subgroup.mem_zpowers _)

theorem power_bracket [L.Normal] (cop : (Nat.card (commutator G)).Coprime p)
    (pow : x^p ∈ L) (cx : ∀ u ∈ commutator G, Commute x u)
    (a : G) : bracket a x ∈ L := by
  have co := cx _ (mem a x)
  have eq : bracket a x * x = MulAut.conj a x := by simp [bracket,MulAut.conj_apply]
  apply extract cop (mem a x)
  have h := L.mul_mem ((inferInstance : L.Normal).conj_mem _ pow a) (L.inv_mem pow)
  change MulAut.conj a (x^p)*(x^p)⁻¹ ∈ L at h
  rwa [map_pow,← eq,co.symm.mul_pow,mul_inv_cancel_right] at h

theorem central (cop : (Nat.card (commutator G)).Coprime p)
    (pow : x^p = 1) (cx : ∀ u ∈ commutator G, Commute x u)
    (a : G) : Commute a x := by
  have h := power_bracket (L := ⊥) cop (Subgroup.mem_bot.mpr pow) cx a
  change a*x = x*a
  rw [← mul_inv_eq_one,mul_inv_rev,← mul_assoc]
  exact Subgroup.mem_bot.mp h

theorem grow_power (cop : (Nat.card (commutator G)).Coprime p)
    (gen : commutator G = Subgroup.zpowers (bracket a b))
    (eq : x = a^j * b⁻¹) (pow : x^p ∈ commutator G)
    (cx : ∀ u ∈ commutator G, Commute x u) :
    commutator G = Subgroup.zpowers (x^p) := by
  let L := Subgroup.zpowers (x^p)
  have : L.Normal := cyclic_sub_normal gen pow
  have h := (maps a x).mp (power_bracket (L := L) cop (Subgroup.mem_zpowers _) cx a)
  let f := QuotientGroup.mk' L
  have ca : Commute (f a) (f b) := by
    have e : f a*f x = f x*f a := h
    rw [eq,map_mul,map_pow,map_inv,← mul_assoc,(Commute.refl (f a)).pow_right j |>.eq,
      mul_assoc,mul_assoc] at e
    have c : Commute (f a) (f b)⁻¹ := mul_left_cancel e
    simpa using c.inv_right
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr pow)
  rw [gen]
  exact Subgroup.zpowers_le.mpr ((maps _ _).mpr ca)


end
end Gillibert.General.Beam
end

section
/-! # Comparing order-p conjugations of a cyclic q-group -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} {a b c u : G} {p q n : ℕ}

theorem roots (hp : p.Prime) (hq : q.Prime) {k l : ℕ}
    (eq : (k : ZMod q)^p = 1) (pwr : (l : ZMod q)^p = 1) (ne : (k : ZMod q) ≠ 1) :
    ∃ i : ℕ, (k : ZMod q)^i = (l : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have kz : (k : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at eq
    exact zero_ne_one eq
  have lz : (l : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at pwr
    exact zero_ne_one pwr
  let x := Units.mk0 _ kz
  let y := Units.mk0 _ lz
  have px : x^p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)
  have py : y^p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact pwr)
  have ox : orderOf x = p := orderOf_eq_prime px (fun e => ne (congrArg Units.val e))
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have div : p ∣ orderOf z := ox ▸ orderOf_dvd_of_mem_zpowers (hz x)
  have m : y ∈ Subgroup.zpowers x :=
    (peak_eq (hz x) ox) ▸ peak_covers div (hz y) py
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp m)
  exact ⟨i,by simpa [x,y] using congrArg Units.val e⟩

theorem same [Fact p.Prime] [(Subgroup.zpowers u).Normal] (hq : q.Prime)
    (ord : orderOf u = q) (ap : a^p = 1) (bp : b^p = 1)
    (moved : turn a u ≠ u) : ∃ i : ℕ, turn (a^i) u = turn b u := by
  obtain ⟨k,hk⟩ := turn_power (u := u) a
  obtain ⟨l,hl⟩ := turn_power (u := u) b
  have conv (i j : ℕ) : u^i = u^j ↔ (i : ZMod q) = j := by
    rw [pow_eq_pow_iff_modEq,ord,ZMod.natCast_eq_natCast_iff]
  have kp : (k : ZMod q)^p = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one,← conv,← hk,ap];simp [turn_def]
  have lp : (l : ZMod q)^p = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one,← conv,← hl,bp];simp [turn_def]
  have ne : (k : ZMod q) ≠ 1 := by
    intro e
    rw [← Nat.cast_one,← conv] at e
    apply moved
    simpa [e] using hk 1
  obtain ⟨i,hi⟩ := roots (Fact.out : p.Prime) hq kp lp ne
  exact ⟨i,by rw [hk,← pow_one b,hl,pow_one,conv,Nat.cast_pow,hi]⟩

theorem fixed_peak_coprime [N.Normal] [IsMulCommutative N]
    (hq : q.Prime) (cop : q.Coprime p) (gen : N = Subgroup.zpowers c)
    (card : orderOf c = q^n) (power : a^p ∈ N)
    (fix : turn a (peak c q) = peak c q) : turn a c = c := by
  let u := turn a c * c⁻¹
  have cm : c ∈ N := gen ▸ Subgroup.mem_zpowers _
  have um : u ∈ N := N.mul_mem (turn_mem a cm) (N.inv_mem cm)
  have norm : drift a u p = 1 := by
    have e : a*u = MulAut.conj c a := by
      simp [u,turn_def,MulAut.conj_apply]; group
    have cc : Commute c (a^p) := setLike_mul_comm cm power
    rw [drift,e,← map_pow,MulAut.conj_apply,cc.eq,mul_inv_cancel_right,inv_mul_cancel]
  by_contra no
  have non : u ≠ 1 := fun e => no (mul_inv_eq_one.mp e)
  have div : q ∣ orderOf u := by
    obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow hq).mp
      ((orderOf_dvd_of_mem_zpowers (show u ∈ Subgroup.zpowers c from gen ▸ um)).trans
        (dvd_of_eq card))
    have pos : i ≠ 0 := fun h => non (orderOf_eq_one_iff.mp
      (by rw [ei,h,pow_zero]))
    rw [ei]; exact dvd_pow_self q pos
  let w := peak u q
  have wo : orderOf w = q := peak_order div
  have wm : w ∈ N := N.pow_mem um _
  have wc : w ∈ Subgroup.zpowers (peak c q) := by
    rw [peak_eq (show w ∈ Subgroup.zpowers c from gen ▸ wm) wo]
    exact Subgroup.mem_zpowers _
  have aw : Commute a w := by
    obtain ⟨j,e⟩ := Subgroup.mem_zpowers_iff.mp wc
    rw [← e]
    exact (turn_fixed.mp fix).zpow_right _
  have dw : drift a w p = 1 := by
    unfold w peak
    rw [(drift_pow um _ _ _).2,norm,one_pow]
  rw [drift,aw.mul_pow,inv_mul_cancel_left] at dw
  have qd := orderOf_dvd_iff_pow_eq_one.mpr dw
  rw [wo] at qd
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes cop dvd_rfl qd)

theorem fixed_peak [N.Normal] [IsMulCommutative N]
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (gen : N = Subgroup.zpowers c)
    (card : orderOf c = q^n) (power : a^p ∈ N)
    (fix : turn a (peak c q) = peak c q) : turn a c = c := by
  exact fixed_peak_coprime hq ((Nat.coprime_primes hq hp).mpr ne.symm) gen card power fix



end
end Gillibert.General.Beam
end

section
/-! # An alternating product carrying a generator of the derived subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p q n : ℕ} {a t : S} {c x : G}

structure Seed (a t : S) (x : G) (p : ℕ) : Prop where
  ne : a ≠ t
  force : ¬ Commute (t:G) (a:G)
  prod : x ∈ (Subgroup.zpowers (a:G) : Set G) * (Subgroup.zpowers (t:G) : Set G)
  big : commutator G = Subgroup.zpowers (x^p)

variable [Finite G] [Fact p.Prime] [IsCyclic (commutator G)]

theorem seed (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (hq : q.Prime) (diff : p ≠ q) (card : Nat.card (commutator G) = q^n)
    (non : commutator G ≠ ⊥) : ∃ (a t : S) (x : G), Seed a t x p := by
  obtain ⟨a,t,h⟩ := pair gen hq card non
  have hp := (Fact.out : p.Prime)
  have cop : (Nat.card (commutator G)).Coprime p := by
    rw [card]; exact ((Nat.coprime_primes hq hp).mpr diff.symm).pow_left _
  let c := bracket (a:G) (t:G)
  have nc : ¬ Commute (t:G) (a:G) := by
    intro co
    apply non
    rw [h,bracket,co.symm.eq,mul_inv_cancel_right,mul_inv_cancel,Subgroup.zpowers_one_eq_bot]
  have size : orderOf c = q^n := by rwa [h,Nat.card_zpowers] at card
  have div : q ∣ orderOf c := by
    have pos : n ≠ 0 := by
      intro e
      rw [e,pow_zero,orderOf_eq_one_iff] at size
      exact non (h.trans (by rw [show bracket (a:G) t = 1 from size,Subgroup.zpowers_one_eq_bot]))
    rw [size]; exact dvd_pow_self q pos
  let z := peak c q
  have zm : z ∈ commutator G := (commutator G).pow_mem (mem _ _) _
  have : (Subgroup.zpowers z).Normal := cyclic_sub_normal h zm
  have cp (b : S) : (b:G)^p = 1 := by rw [← ord b,pow_orderOf_eq_one]
  have throughout (y : G) (e : turn y z = z) : ∀ u ∈ commutator G, Commute y u := by
    have fix := fixed_peak hp hq diff h size (powers gen ord y) e
    intro u hu
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (show u ∈ Subgroup.zpowers c from h ▸ hu)
    exact (turn_fixed.mp fix).zpow_right _
  have moved : turn (a:G) z ≠ z :=
    fun e => nc (central cop (cp a) (throughout _ e) t)
  obtain ⟨j,eq⟩ := same hq (peak_order div) (cp a) (cp t) moved
  let x := (a:G)^j * (t:G)⁻¹
  have fix : turn x z = z := by
    rw [show x = _ from rfl,turn_mul,eq,← turn_mul,mul_inv_cancel]
    simp [turn_def,z]
  exact ⟨a,t,x,fun e => nc (e ▸ Commute.refl _),nc,
    ⟨_,Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j,_,
      Subgroup.inv_mem _ (Subgroup.mem_zpowers _),rfl⟩,
    grow_power cop h rfl (powers gen ord x) (throughout _ fix)⟩


end
end Gillibert.General.Beam
end

section
/-! # Directed paths starting from a subgroup containing the commutator -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K H N : Subgroup G} {C : Set G} {x d e : G}

theorem cyclic (hx : x ∈ C) : Lists C (Subgroup.zpowers x) := by
  have empty : Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
  have norm : x ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.normalizer_eq_top]; trivial
  simpa using extend_lists empty hx norm

theorem grow (sub : C ⊆ K) (gen : K ≤ Subgroup.closure C)
    (derived : commutator G ≤ H) (hk : H ≤ K) (row : Lists C H) : Lists C K := by
  let Good := fun A : Subgroup G => A ≤ K ∧ Lists C A
  obtain ⟨A,ha,⟨ak,path⟩,max⟩ := Finite.exists_le_maximal (p := Good) ⟨hk,row⟩
  have : A.Normal := normal (derived.trans ha)
  by_cases eq : A = K
  · exact eq ▸ path
  have no : ¬ C ⊆ A := fun h => eq (le_antisymm ak (gen.trans ((Subgroup.closure_le _).mpr h)))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp no
  have nn : x ∈ Subgroup.normalizer (A : Set G) := by rw [Subgroup.normalizer_eq_top];trivial
  have le := max (y := A ⊔ Subgroup.zpowers x)
    ⟨sup_le ak (Subgroup.zpowers_le.mpr (sub hx)),extend_lists path hx nn⟩ le_sup_left
  exact (out (le (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))).elim

theorem shift [N.Normal] (he : e ∈ C) (hd : d ∈ C)
    (dj : Disjoint (Subgroup.zpowers e) N) (gen : N = Subgroup.zpowers (e⁻¹*d)) :
    Lists C (Subgroup.zpowers e ⊔ N : Subgroup G) := by
  let Z := Subgroup.zpowers e
  let H := Z ⊔ N
  let n := orderOf e - 1
  have hn : n + 1 = orderOf e := Nat.sub_add_cancel (orderOf_pos _)
  let l := (List.range (n+1)).map (fun i => (e^i)*e)
  have row : Rows H N l := by
    refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_),?_,?_⟩
    · intro i j hi hj lt h
      rw [List.mem_range,hn] at hi hj
      have inside (m : ℕ) : e^m*e ∈ Z :=
        Z.mul_mem (Z.pow_mem (Subgroup.mem_zpowers _) _) (Subgroup.mem_zpowers _)
      have z := Z.mul_mem (Z.inv_mem (inside i)) (inside j)
      have eq := inv_mul_eq_one.mp (Subgroup.mem_bot.mp (dj.le_bot ⟨z,h⟩))
      exact lt.ne (pow_injOn_Iio_orderOf (x := e) hi hj (mul_right_cancel eq))
    · intro u hu
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact Subgroup.mem_sup_left (Z.mul_mem (Z.pow_mem (Subgroup.mem_zpowers _) _)
        (Subgroup.mem_zpowers _))
    intro u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (Z.mul_mem hv (Z.inv_mem (Subgroup.mem_zpowers _))))
    refine ⟨v,List.mem_map.mpr ⟨i,?_,by rw [eq,inv_mul_cancel_right]⟩,?_⟩
    · rwa [List.mem_range,hn,← Finset.mem_range]
    simpa
  have chain : l.IsChain (Step C) := by
    rw [show l = _ from rfl, List.isChain_map]
    exact (List.isChain_range _ _).mpr (fun i _ => ⟨e,he,by rw [pow_succ',mul_assoc]⟩)
  have first : l.head? = some e := by simp [l,List.head?_range]
  have last : l.getLast? = some 1 := by
    simp [l,List.getLast?_range]
    rw [← pow_succ,hn,pow_orderOf_eq_one]
  let D : Set G := {e⁻¹*d}
  have inner : Lists D N := gen.symm ▸ cyclic (Set.mem_singleton _)
  obtain ⟨w,nd,ch,m⟩ := inner
  have r : Rows N ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (m x).mp,fun x hx => ⟨x,(m x).mpr hx,by simp⟩⟩
    intro x y ne bad
    exact ne (inv_mul_eq_one.mp (Subgroup.mem_bot.mp bad))
  have p := row.repeatRows r bot_le (fun _ hx _ hy => H.mul_mem hx (Subgroup.mem_sup_right hy))
  have links : ∀ c ∈ D, Step C 1 (e*c) := by
    rintro c hc
    exact ⟨d,hd,by rw [Set.mem_singleton_iff.mp hc,mul_inv_cancel_left,mul_one]⟩
  exact ⟨_,p.nodup,repeat_chain step_action chain first last links ch,p.mem⟩


end
end Gillibert.General.Beam
end

section
/-! # One move or two moves suffice to seed a directed path -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {K : Subgroup G} {S : Set G} {p : ℕ} {a t b : S} {x : G}

theorem trans (ok : ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K) :
    Transversal S K := by
  have h (s : S) (x : G) : ∃! k : K, point s k = point s x := by
    simp_rw [pt_eq]
    exact Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp (ok s) x
  constructor
  · intro s x
    obtain ⟨k,eq,_⟩ := h s x
    exact ⟨k,k.2,eq⟩
  intro s u v hu hv e
  exact congrArg Subtype.val ((h s v).unique
    (show point s (⟨u,hu⟩ : K) = point s v from e)
    (show point s (⟨v,hv⟩ : K) = point s v from rfl))

theorem Seed.inside (h : Seed a t x p) : commutator G ≤ Subgroup.zpowers x := by
  rw [h.big]
  exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _)

theorem power_of_tag (ord : ∀ s : S, orderOf (s:G) = p) {s : S} {u : G}
    (m : u ∈ Subgroup.zpowers (s:G)) : u^p = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers m).trans (dvd_of_eq (ord s)))

variable [Finite G] [Fact p.Prime]

omit [Finite G] in
theorem outside (cop : (Nat.card (commutator G)).Coprime p)
    (ord : ∀ s : S, orderOf (s:G) = p) (b : S) : (b:G) ∉ commutator G := by
  intro hb
  have d := (commutator G).orderOf_dvd_natCard hb
  rw [ord] at d
  exact (Fact.out : p.Prime).ne_one (Nat.eq_one_of_dvd_coprimes cop d dvd_rfl)

omit [Finite G] in
theorem Seed.aligned (h : Seed a t x p) (cop : (Nat.card (commutator G)).Coprime p)
    (ord : ∀ s : S, orderOf (s:G) = p) (bx : (b:G) ∈ Subgroup.zpowers x) :
    ∃ z ∈ Subgroup.zpowers (b:G), commutator G = Subgroup.zpowers (z⁻¹*x) := by
  let f := QuotientGroup.mk' (commutator G)
  have bn : f b ≠ 1 := fun e => outside cop ord b ((QuotientGroup.eq_one_iff _).mp e)
  have bm : f b ∈ Subgroup.zpowers (f x) := by
    rw [← MonoidHom.map_zpowers]
    exact Subgroup.mem_map.mpr ⟨b,bx,rfl⟩
  have xn : f x ≠ 1 := fun e => bn (by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp bm
    rw [← hi,e,one_zpow])
  have xp : x^p ∈ commutator G := h.big ▸ Subgroup.mem_zpowers _
  have o : orderOf (f x) = p := orderOf_eq_prime
    (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr xp) xn
  have m : f x ∈ Subgroup.zpowers (f b) := by
    rw [Abelian.prime_generator o bm bn]
    exact Subgroup.mem_zpowers _
  rw [← MonoidHom.map_zpowers] at m
  obtain ⟨z,hz,e⟩ := Subgroup.mem_map.mp m
  refine ⟨z,hz,le_antisymm ?_ (Subgroup.zpowers_le.mpr (QuotientGroup.eq.mp e))⟩
  have zc : Commute z x := setLike_mul_comm ((Subgroup.zpowers_le.mpr bx) hz)
    (Subgroup.mem_zpowers _)
  have pow : (z⁻¹*x)^p = x^p := by
    rw [zc.inv_left.mul_pow,inv_pow,power_of_tag ord hz,inv_one,one_mul]
  rw [h.big,← pow]
  exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

theorem Seed.start (h : Seed a t x p) (cop : (Nat.card (commutator G)).Coprime p)
    (ord : ∀ s : S, orderOf (s:G) = p) (bx : (b:G) ∈ Subgroup.zpowers x)
    (tr : Transversal S K) (sub : commutator G ≤ K) :
    ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists (moves a K) H := by
  obtain ⟨z,hz,eq⟩ := h.aligned cop ord bx
  have cc (u : G) : Commute u (b:G) :=
    central cop (power_of_tag ord (Subgroup.mem_zpowers (b:G)))
      (fun v hv => setLike_mul_comm bx (h.inside hv)) u
  have ab : a ≠ b := fun e => h.force (e ▸ cc t)
  obtain ⟨r,hr,d,hd,rd⟩ := transversal_mul tr a x
  have dm : d ∈ moves a K := by
    obtain ⟨u,hu,v,hv,uv⟩ := h.prod
    change u*v = x at uv
    exact ⟨hd,t,h.ne,r⁻¹*u,(Subgroup.zpowers (a:G)).mul_mem
      (Subgroup.inv_mem _ hr) hu,v,hv,by change r⁻¹*u*v = d; rw [mul_assoc,uv,← rd,inv_mul_cancel_left]⟩
  let e := r⁻¹*z
  have nz : z⁻¹*x ∈ commutator G := eq ▸ Subgroup.mem_zpowers _
  have relation : e⁻¹*d = z⁻¹*x := by rw [← rd];unfold e;group
  have ek : e ∈ K := by
    rw [← relation] at nz
    simpa using K.inv_mem (K.mul_mem (sub nz) (K.inv_mem hd))
  have em : e ∈ moves a K := ⟨ek,b,ab,_,Subgroup.inv_mem _ hr,_,hz,rfl⟩
  have rz : Commute r⁻¹ z := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← hi]
    exact (cc _).zpow_right i
  have ep : e^p = 1 := by
    unfold e
    rw [rz.mul_pow,inv_pow,power_of_tag ord hr,power_of_tag ord hz,inv_one,one_mul]
  have dj : Disjoint (Subgroup.zpowers e) (commutator G) := by
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro u ⟨m,n⟩
    exact extract cop n (Subgroup.mem_bot.mpr (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers m).trans (orderOf_dvd_iff_pow_eq_one.mpr ep))))
  exact ⟨_,le_sup_right,sup_le (Subgroup.zpowers_le.mpr ek) sub,shift em dm dj
    (by rw [relation,← eq])⟩


end
end Gillibert.General.Beam
end

section
/-! # Prime-order systems with a cyclic derived subgroup of coprime prime-power order -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G} [Nontrivial S]
  {p q : ℕ} {a t : S} {x : G}

theorem extend (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (start : ∃ H : Subgroup G, commutator G ≤ H ∧ H ≤ K ∧ Lists (moves a K) H) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨H,d,hk,r⟩ := start
  have sub : moves a K ⊆ K := fun _ h => h.1
  have gen : K ≤ Subgroup.closure (moves a K) :=
    moves_generate hc tr a _ ((Subgroup.closure_le _).mpr sub) Subgroup.subset_closure
  obtain ⟨l,nd,ch,m⟩ := grow sub gen d hk r
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) m

theorem of_seed [Fact p.Prime] (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s:G) = p) (few : Nat.card S ≤ p)
    (cop : (Nat.card (commutator G)).Coprime p) (h : Seed a t x p) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  by_cases out : ∀ s : S, (s:G) ∉ Subgroup.zpowers x
  · obtain ⟨K,xk,ok⟩ := find (generates hc) ord few _ h.inside out
    have m : x ∈ moves a K := ⟨xk (Subgroup.mem_zpowers _),t,h.ne,h.prod⟩
    exact extend (a := a) hc (trans ok) ⟨_,h.inside,xk,cyclic m⟩
  push Not at out
  obtain ⟨b,hb⟩ := out
  obtain ⟨K,dk,ok⟩ := find (generates hc) ord few _ le_rfl (outside cop ord)
  exact extend hc (trans ok) (h.start cop ord hb (trans ok) dk)

theorem cyclic_prime (hc : (gGraph G S).Connected)
    (hp : p.Prime) (hq : q.Prime) (diff : p ≠ q) (ord : ∀ s : S, orderOf (s:G) = p)
    (few : Nat.card S ≤ p) (cyclic : IsCyclic (commutator G))
    (power : IsPGroup q (commutator G)) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,card⟩ := power.exists_card_eq
  have cop : (Nat.card (commutator G)).Coprime p := by
    rw [card]; exact ((Nat.coprime_primes hq hp).mpr diff.symm).pow_left _
  by_cases ab : commutator G = ⊥
  · obtain ⟨K,_,ok⟩ := find (generates hc) ord few _ le_rfl (outside cop ord)
    have comm := isMulCommutative_iff.mp ((commutator_eq_bot_iff G).mp ab)
    exact path_of_transversal hc (trans ok) (Classical.arbitrary S)
      (fun x _ y _ => comm x y)
  obtain ⟨a,t,x,h⟩ := seed (generates hc) ord hq diff card ab
  exact of_seed hc ord few cop h


end
end Gillibert.General.Beam
end

section
/-! # The obstruction at p+1 labels has rank two -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {p : ℕ} {a b : S} {K : Subgroup G}

def Shield (S : Set G) : Prop :=
  ∃ K : Subgroup G, commutator G ≤ K ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' K

variable [Finite G] [Fact p.Prime]

theorem merge (gen : Subgroup.closure S = ⊤) (ord : ∀ s : S, orderOf (s:G) = p)
    (few : Nat.card S ≤ p+1) (ab : a ≠ b) (derived : commutator G ≤ K)
    (out : ∀ s : S, (s:G) ∉ K) (inside : (b:G) ∈ Subgroup.zpowers (a:G) ⊔ K) :
    ∃ L : Subgroup G, K ≤ L ∧ ∀ s : S, (Subgroup.zpowers (s:G)).IsComplement' L := by
  let _ := Fintype.ofFinite S
  have : Nonempty S := ⟨a⟩
  apply avoid gen ord (Finset.univ.erase b) _ K derived out
  · intro s
    by_cases h : s = b
    · exact ⟨a,by simp [ab],h ▸ inside⟩
    exact ⟨s,by simp [h],Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,← Nat.card_eq_fintype_card]
  omega

structure Pencil (S : Set G) (p : ℕ) : Prop where
  gen : Subgroup.closure S = ⊤
  ord : ∀ s : S, orderOf (s:G) = p
  few : Nat.card S ≤ p+1
  cop : (Nat.card (commutator G)).Coprime p
  bad : ¬ Shield S

theorem Pencil.hit (P : Pencil S p) (ab : a ≠ b) (derived : commutator G ≤ K)
    (inside : (b:G) ∈ Subgroup.zpowers (a:G) ⊔ K) : ∃ s : S, (s:G) ∈ K := by
  by_contra! h
  obtain ⟨L,le,ok⟩ := merge P.gen P.ord P.few ab derived h inside
  exact P.bad ⟨L,derived.trans le,ok⟩

theorem Pencil.separated (P : Pencil S p) (ab : a ≠ b) :
    (b:G) ∉ Subgroup.zpowers (a:G) ⊔ commutator G := by
  intro h
  obtain ⟨s,hs⟩ := P.hit ab le_rfl h
  exact outside P.cop P.ord s hs

omit [Finite G] in
theorem Pencil.disjoint (P : Pencil S p) (a : S) :
    Disjoint (Subgroup.zpowers (a:G)) (commutator G) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  rintro u ⟨hu,un⟩
  rw [Subgroup.mem_bot]
  by_contra ne
  have le := Subgroup.zpowers_le.mpr un
  rw [Abelian.prime_generator (P.ord a) hu ne] at le
  exact outside P.cop P.ord a (le (Subgroup.mem_zpowers _))

omit [Finite G] in
theorem Pencil.flip (P : Pencil S p) {x y : G} (h : x ∈ Subgroup.zpowers y ⊔ commutator G)
    (nz : x ∉ commutator G) : y ∈ Subgroup.zpowers x ⊔ commutator G := by
  let f := QuotientGroup.mk' (commutator G)
  have nx : f x ≠ 1 := fun e => nz ((QuotientGroup.eq_one_iff _).mp e)
  have m : f x ∈ Subgroup.zpowers (f y) := by
    obtain ⟨v,hv,w,hw,e⟩ := Subgroup.mem_sup_of_normal_right.mp h
    rw [← e,map_mul,show f w = 1 from (QuotientGroup.eq_one_iff _).mpr hw,mul_one,
      ← MonoidHom.map_zpowers]
    exact Subgroup.mem_map.mpr ⟨v,hv,rfl⟩
  have ny : f y ≠ 1 := fun e => nx (by
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp m
    rw [← hj,e,one_zpow])
  have oy : orderOf (f y) = p := orderOf_eq_prime (by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (powers P.gen P.ord y)) ny
  have fy : f y ∈ Subgroup.zpowers (f x) := by
    rw [Abelian.prime_generator oy m nx]
    exact Subgroup.mem_zpowers _
  rw [← MonoidHom.map_zpowers] at fy
  obtain ⟨v,hv,e⟩ := Subgroup.mem_map.mp fy
  exact Subgroup.mem_sup_of_normal_right.mpr ⟨v,hv,v⁻¹*y,QuotientGroup.eq.mp e,mul_inv_cancel_left _ _⟩

theorem Pencil.spans (P : Pencil S p) (ab : a ≠ b)
    (derived : commutator G ≤ K) (ak : (a:G) ∈ K) (bk : (b:G) ∈ K) : K = ⊤ := by
  by_contra no
  have bad : ¬ S ⊆ K := fun h => no (top_unique (P.gen ▸ (Subgroup.closure_le _).mpr h))
  obtain ⟨u,hu,uk⟩ := Set.not_subset.mp bad
  let w : S := ⟨u,hu⟩
  have aw : a ≠ w := fun e => uk (show (w:G) ∈ K from e ▸ ak)
  let A := Subgroup.zpowers (a:G)
  have incl : A ≤ K := Subgroup.zpowers_le.mpr ak
  let L := fun z : A => Subgroup.zpowers ((z:G)*u) ⊔ commutator G
  have pick (z : A) : ∃ s : S, (s:G) ∈ L z := by
    apply P.hit aw le_sup_right
    have mem : (z:G)*u ∈ L z := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    have h := (A ⊔ L z).mul_mem (Subgroup.mem_sup_left (A.inv_mem z.2)) (Subgroup.mem_sup_right mem)
    simpa [w] using h
  choose f hf using pick
  have pre (z : A) : (z:G)*u ∈ Subgroup.zpowers (f z:G) ⊔ commutator G :=
    P.flip (hf z) (outside P.cop P.ord _)
  have avoid (z : A) : (f z:G) ∉ K := by
    intro h
    have le : Subgroup.zpowers (f z:G) ⊔ commutator G ≤ K := sup_le (Subgroup.zpowers_le.mpr h) derived
    exact uk ((K.mul_mem_cancel_left (incl z.2)).mp (le (pre z)))
  have inj : Function.Injective f := by
    intro z y e
    let H := Subgroup.zpowers (f z:G) ⊔ commutator G
    have m : (z:G)*(y:G)⁻¹ ∈ H := by
      have hy : (y:G)*u ∈ H := by unfold H;rw [e];exact pre _
      simpa using H.mul_mem (pre z) (H.inv_mem hy)
    have ma := A.mul_mem z.2 (A.inv_mem y.2)
    by_contra ne
    have nz : (z:G)*(y:G)⁻¹ ∉ commutator G := fun h =>
      ne (Subtype.ext (mul_inv_eq_one.mp (Subgroup.mem_bot.mp ((P.disjoint a).le_bot ⟨ma,h⟩))))
    have le : Subgroup.zpowers ((z:G)*(y:G)⁻¹) ⊔ commutator G ≤ K :=
      sup_le (Subgroup.zpowers_le.mpr (incl ma)) derived
    exact avoid z (le (P.flip m nz))
  have sub : Set.range f ⊆ (Set.univ : Set S) \ {a,b} := by
    rintro _ ⟨z,rfl⟩
    refine ⟨Set.mem_univ _,?_⟩
    rintro (e|e)
    · exact avoid z (e ▸ ak)
    have h : f z = b := e
    exact avoid z (h ▸ bk)
  have size := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj,Set.ncard_sdiff' (Set.subset_univ _),Set.ncard_univ,
    Set.ncard_pair ab] at size
  have ca : Nat.card A = p := (Nat.card_zpowers _).trans (P.ord a)
  have := P.few
  have := (Fact.out : p.Prime).pos
  omega


end
end Gillibert.General.Beam
end

section
/-! # A directed path whose exceptional entrances avoid the first row

This is the row extension in Core.Directed with the stronger requirement
that every vertex in the initial subgroup has its prescribed incoming
step, unless it is the first vertex.
-/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G]

def Reach (B : Subgroup G) (r c x y : G) : Prop := y = r*x ∨ (y = c*x ∧ y ∉ B)

theorem marked [Finite G] {K B : Subgroup G} {r c : G}
    (keep : B ≤ Subgroup.zpowers r) (nk : commutator G ≤ B)
    (all : K = Subgroup.zpowers r ⊔ Subgroup.zpowers c) :
    ∃ l : List G, l.Nodup ∧ l.IsChain (Reach B r c) ∧ ∀ x, x ∈ l ↔ x ∈ K := by
  let H := Subgroup.zpowers r
  have : H.Normal := normal (nk.trans keep)
  have hn : c ∈ Subgroup.normalizer (H : Set G) := by rw [Subgroup.normalizer_eq_top];trivial
  have path : Lists {r} H := cyclic (Set.mem_singleton _)
  rw [all]
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Reach B r c) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch.imp (by rintro x y ⟨k,hk,h⟩;exact Or.inl (Set.mem_singleton_iff.mp hk ▸ h)),mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq];rfl)⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact Or.inl (by rw [Set.mem_singleton_iff.mp hk,mul_assoc]))
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      refine Or.inr ⟨by change a*w = c*(b*z); unfold w d; group,?_⟩
      intro aw
      change a*w ∈ B at aw
      have wh : w ∈ H := by simpa using H.mul_mem (H.inv_mem ha) (keep aw)
      exact hw (by simpa using ul _ wh _ u1)
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx


end
end Gillibert.General.Beam
end

section
/-! # Reserving one extra label in the first subgroup -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

structure Plan (S : Set G) where
  K : Subgroup G
  N : Subgroup G
  a : S
  t : S
  b : S
  u : G
  v : G
  y : G
  M : Set S
  R : Set G
  q : S → G
  ab : a ≠ b
  tb : t ≠ b
  ta : t ≠ a
  um : u ∈ Subgroup.zpowers (a:G)
  vm : v ∈ Subgroup.zpowers (t:G)
  dj : Disjoint (Subgroup.zpowers (b:G)) N
  norm : N.Normal
  off : b ∉ M
  ok : ∀ s ∈ M, Usable K s
  blocks : Design a 1 y M {t} R q

namespace Plan
variable (P : Plan S) {k l : G}

def entry (k : G) : Row S :=
  if k ∈ P.N then (point P.b (P.u⁻¹*k),some (P.u⁻¹*k)) else (point P.a k,some k)

def exit (k : G) : Row S := (point P.t (P.y*k),none)

def assigned (k : G) (z : Vertex G S) : Prop :=
  (k ∈ P.N ∧ point P.b (P.u⁻¹*k) = z) ∨ ∃ s ∈ P.M, point s (P.q s * k) = z

def used (k x : G) : Prop :=
  (k ∈ P.N ∧ P.u⁻¹*k = x) ∨ ∃ r ∈ P.R, r*k = x

theorem distinct (hk : k ∈ P.K) (hl : l ∈ P.K) {z : Vertex G S}
    (ka : P.assigned k z) (la : P.assigned l z) : k = l := by
  rcases ka with ⟨kn,rfl⟩|⟨s,hs,rfl⟩
  · rcases la with ⟨ln,e⟩|⟨s,hs,e⟩
    · have h := (pt_eq _ _ _).mp e
      have g : P.u⁻¹*k*(P.u⁻¹*l)⁻¹ ∈ P.N := by
        rw [mul_inv_rev,mul_assoc,← mul_assoc k,← mul_assoc P.u⁻¹]
        exact P.norm.conj_mem _ (P.N.mul_mem kn (P.N.inv_mem ln)) _
      exact mul_left_cancel (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (P.dj.le_bot ⟨h,g⟩)))
    have eq : s = P.b := congrArg Sigma.fst e
    exact (P.off (eq ▸ hs)).elim
  rcases la with ⟨_,e⟩|⟨t,_,e⟩
  · have eq : P.b = s := congrArg Sigma.fst e
    exact (P.off (eq ▸ hs)).elim
  have ts : t = s := congrArg Sigma.fst e
  subst t
  exact (P.ok _ hs).fixed _ hk hl e.symm

theorem back (k : G) : point P.a (P.u⁻¹*k) = point P.a k :=
  (pt_eq _ _ _).mpr (by simpa using P.um)

theorem tile (k : G) :
    ∃ r : List (Row S), (r.map Prod.fst).Nodup ∧ r.IsChain Link ∧
      r.head? = some (P.entry k) ∧ r.getLast? = some (P.exit k) ∧
      (∀ z ∈ r.map Prod.fst, P.assigned k z) ∧ (∀ x, P.used k x → Mark r x) := by
  obtain ⟨l,d⟩ := P.blocks k P.t (Set.mem_singleton _)
  have first : l.head? = some (point P.a k,some k) := by simpa using d.hd
  by_cases kn : k ∈ P.N
  swap
  · refine ⟨l,d.nd,d.ch,by simpa [entry,kn] using first,d.tl,
      (fun z hz => Or.inr (d.inside z hz)),?_⟩
    rintro x (⟨h,_⟩ | ⟨r,hr,rfl⟩)
    · contradiction
    exact d.marks _ hr
  let c : Row S := (point P.b (P.u⁻¹*k),some (P.u⁻¹*k))
  have link : Link c (point P.a k,some k) := by
    refine ⟨?_,fun z e => ?_⟩
    · exact (P.back k) ▸ adj_pt P.b P.a _ P.ab.symm
    cases e
    exact ⟨rfl,P.back k⟩
  refine ⟨c::l,?_,?_,by simp [entry,kn,c],?_,?_,?_⟩
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,d.nd⟩
    intro h
    obtain ⟨s,hs,e⟩ := d.inside _ h
    have sb : s = P.b := congrArg Sigma.fst e
    exact P.off (sb ▸ hs)
  · rw [List.isChain_cons,first]
    exact ⟨fun _ h => (Option.some.inj h) ▸ link,d.ch⟩
  · have h := d.tl
    cases l with
    | nil => simp at first
    | cons => exact h
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|e
    · exact Or.inl ⟨kn,rfl⟩
    exact Or.inr (d.inside _ e)
  rintro x (⟨_,rfl⟩|⟨r,hr,rfl⟩)
  · exact mark_cons.mpr (Or.inl rfl)
  exact (d.marks _ hr).cons

def forward := P.u*P.v*P.y
def side := P.u^2*P.y

theorem join (step : Reach P.N P.forward P.side k l) : Link (P.exit k) (P.entry l) := by
  refine ⟨?_,fun _ e => nomatch e⟩
  rcases step with rfl|⟨rfl,out⟩
  · have h : point P.t (P.u⁻¹*(P.forward*k)) = point P.t (P.y*k) := by
      symm
      rw [pt_eq,forward,mul_assoc P.u,mul_assoc P.u,inv_mul_cancel_left,mul_assoc P.v P.y,
        mul_inv_cancel_right]
      exact P.vm
    change (gGraph G S).Adj (point P.t (P.y*k)) _
    rw [← h,entry]
    split
    · exact adj_pt _ _ _ P.tb
    exact (P.back _) ▸ adj_pt P.t P.a _ P.ta
  rw [entry,if_neg out]
  have h : point P.a (P.y*k) = point P.a (P.side*k) := by
    rw [pt_eq,side,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]
    exact Subgroup.pow_mem _ P.um _
  exact h ▸ adj_pt P.t P.a _ P.ta



end Plan
end
end Gillibert.General.Beam
end

section
/-! # Concatenating the marked tiles -/
namespace Gillibert.General.Beam.Plan
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} (P : Plan S)

theorem chain (x : G) (l : List G) (nd : (x::l).Nodup)
    (ch : (x::l).IsChain (Reach P.N P.forward P.side))
    (inside : ∀ k ∈ x::l, k ∈ P.K) :
    ∃ r : List (Row S), (r.map Prod.fst).Nodup ∧ r.IsChain Link ∧ Last r ∧
      (∀ z ∈ r.map Prod.fst, ∃ k ∈ x::l, P.assigned k z) ∧
      (∀ k ∈ x::l, ∀ y, P.used k y → Mark r y) ∧ r.head? = some (P.entry x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨r,d,c,h,t,i,m⟩ := P.tile x
    refine ⟨r,d,c,?_,fun z hz => ⟨x,by simp,i _ hz⟩,?_,h⟩
    · intro z hz
      rw [t] at hz
      exact Option.some.inj hz ▸ rfl
    intro k hk
    rw [List.mem_singleton.mp hk];exact m
  | cons u l ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨r,d,c,h,t,i,m⟩ := P.tile x
    obtain ⟨w,n,j,f,q,a,g⟩ := ih u tail ch.of_cons
      (fun k hk => inside _ (List.mem_cons_of_mem _ hk))
    refine ⟨r++w,?_,c.append j ?_,Last.append ?_ f,?_,?_,?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨d,n,?_⟩
      intro z hz v hv e
      subst v
      obtain ⟨k,hk,eq⟩ := q _ hv
      have xk := P.distinct (inside x (List.mem_cons_self ..))
        (inside k (List.mem_cons_of_mem _ hk)) (i z hz) eq
      exact miss (xk.symm ▸ hk)
    · intro z hz v hv
      simp only [t,g,Option.mem_def,Option.some.injEq] at hz hv
      subst z v
      exact P.join ch.rel
    · intro z hz
      rw [t] at hz
      exact Option.some.inj hz ▸ rfl
    · intro z hz
      rw [List.map_append,List.mem_append] at hz
      rcases hz with s|s
      · exact ⟨x,by simp,i _ s⟩
      obtain ⟨k,hk,e⟩ := q _ s
      exact ⟨k,List.mem_cons_of_mem _ hk,e⟩
    · intro k hk z hz
      apply mark_append.mpr
      rcases List.mem_cons.mp hk with rfl|e
      · exact Or.inl (m _ hz)
      exact Or.inr (a k e z hz)
    rw [List.head?_append,h];rfl

theorem solve [Finite G] (nk : P.N ≤ P.K) (derived : commutator G ≤ P.N)
    (keep : P.N ≤ Subgroup.zpowers P.forward)
    (all : P.K = Subgroup.zpowers P.forward ⊔ Subgroup.zpowers P.side)
    (meet : ∀ z : Vertex G S, ∃ k ∈ P.K, ∃ y, P.used k y ∧ point z.1 y = z) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨l,d,c,m⟩ := marked keep derived all
  have : Nonempty S := ⟨P.a⟩
  cases l with
  | nil => exact (List.not_mem_nil ((m 1).mpr (nk P.N.one_mem))).elim
  | cons x l =>
    obtain ⟨r,n,j,f,_,a,_⟩ := P.chain x l d c (fun k => (m k).mp)
    apply finish_touch r n j f
    intro z
    obtain ⟨k,hk,y,u,h⟩ := meet z
    exact ⟨y,a k ((m k).mpr hk) y u,h⟩


end
end Gillibert.General.Beam.Plan
end

section
/-! # Prescribing the transitions between the marked levels -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil
open scoped Classical Pointwise
noncomputable section

variable {G V : Type} [Group G] [Group V] {S : Set G} {a t : S}

def product (f : S → G) (L : List S) := (L.reverse.map f).prod

theorem strip (π : G →* V) (w : V) (f : S → G) (x : G) (L : List S)
    (nd : L.Nodup) (at' : a ≠ t) (off : a ∉ L)
    (good : ∀ s ∈ L, s ≠ t ∧ f s ∈ Subgroup.zpowers (s:G) ∧ π (f s) = w) :
    ∃ (R : Set G) (q : S → G), Design a x (product f L * x) (Pool a L {t}) {t} R q ∧
      ∀ i ≤ L.length, ∃ r ∈ R, π r = w^i * π x := by
  induction L generalizing a x with
  | nil =>
    have e : product f [] * x = x := by simp [product]
    rw [e]
    refine ⟨{x},_,single a x at',?_⟩
    intro i hi
    have iz : i = 0 := by simpa using hi
    exact ⟨x,Set.mem_singleton _,by simp [iz]⟩
  | cons s L ih =>
    obtain ⟨st,m,h⟩ := good s (List.mem_cons_self ..)
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨R,q,des,levels⟩ := ih (a := s) (f s*x) d st n
      (fun z hz => good _ (List.mem_cons_of_mem _ hz))
    have same : point s x = point s (f s*x) := (pt_eq _ _ _).mpr (by simpa)
    have away : a ∉ Pool s L {t} := by
      rintro (e|h|h)
      · exact off (List.mem_cons.mpr (Or.inl e))
      · exact off (List.mem_cons_of_mem _ h)
      exact at' h
    have e : product f (s::L)*x = product f L * (f s*x) := by
      simp [product,mul_assoc]
    rw [e]
    refine ⟨insert x R,_,des.add away same,?_⟩
    rintro (_|i) hi
    · exact ⟨x,Set.mem_insert _ _,by simp⟩
    obtain ⟨r,hr,eq⟩ := levels i (by simpa using hi)
    exact ⟨r,Set.mem_insert_of_mem _ hr,by rw [eq,map_mul,h,← mul_assoc,← pow_succ]⟩

theorem map_product (π : G →* V) (w : V) (f : S → G) (L : List S)
    (norm : ∀ s ∈ L, π (f s) = w) : π (product f L) = w^L.length := by
  induction L with
  | nil => simp [product]
  | cons s L ih =>
    have e : product f (s::L) = product f L * f s := by simp [product]
    rw [e,map_mul,ih (fun z hz => norm _ (List.mem_cons_of_mem _ hz)),
      norm _ (List.mem_cons_self ..),List.length_cons,pow_succ]


end
end Gillibert.General.Beam
end

section
/-! # The unreserved level is filled by the extra label -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil
open scoped Classical Pointwise
noncomputable section

variable {G V : Type} [Group G] [Group V] {S : Set G}

theorem Plan.meet (P : Plan S) (levels : ∀ g : G,
    (∃ r ∈ P.R, r⁻¹*g ∈ P.K) ∨ P.u*g ∈ P.K) (ne : P.R.Nonempty)
    (ok : ∀ s : S, s ≠ P.b → Usable P.K s)
    (kn : P.K = Subgroup.zpowers (P.b:G) ⊔ P.N)
    (bc : ∀ x : G, Commute x (P.b:G)) (z : Vertex G S) :
    ∃ k ∈ P.K, ∃ y, P.used k y ∧ point z.1 y = z := by
  obtain ⟨g,hg⟩ := pt_covers z
  have nice : ∀ r ∈ P.R, ∀ x : G, r⁻¹*x ∈ P.K → point z.1 x = z →
      ∃ k ∈ P.K, ∃ y, P.used k y ∧ point z.1 y = z := by
    intro r hr x hx e
    exact ⟨r⁻¹*x,hx,x,Or.inr ⟨r,hr,mul_inv_cancel_left _ _⟩,e⟩
  rcases levels g with ⟨r,hr,m⟩|m
  · exact nice r hr g m hg
  by_cases zb : z.1 = P.b
  swap
  · obtain ⟨r,hr⟩ := ne
    obtain ⟨x,e,h⟩ := (ok _ zb).next g (r : G ⧸ P.K)
    exact nice r hr x (QuotientGroup.eq.mp e.symm) (h.symm.trans hg)
  have : P.N.Normal := P.norm
  rw [kn] at m
  obtain ⟨v,hv,k,hk,e⟩ := Subgroup.mem_sup_of_normal_right.mp m
  have nk : P.N ≤ P.K := by rw [kn];exact le_sup_right
  refine ⟨k,nk hk,P.u⁻¹*k,Or.inl ⟨hk,rfl⟩,Eq.trans ?_ hg⟩
  rw [zb,pt_eq]
  have co : Commute P.u⁻¹ v := by
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hv
    rw [← hj]
    exact (bc _).zpow_right _
  have ge : g = v * (P.u⁻¹*k) := by
    rw [← mul_assoc,← co.eq,mul_assoc,e,inv_mul_cancel_left]
  rwa [ge,mul_inv_cancel_right]

theorem layers [Finite V] (π : G →* V) {K : Subgroup G} (ker : π.ker = K)
    (u : G) (all : ∀ g : G, π g ∈ Subgroup.zpowers (π u)) {m : ℕ}
    (size : orderOf (π u) = m + 2) {R : Set G}
    (marks : ∀ i ≤ m, ∃ r ∈ R, π r = π u ^ i) (g : G) :
    (∃ r ∈ R, r⁻¹*g ∈ K) ∨ u*g ∈ K := by
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (all g))
  rw [Finset.mem_range,size] at hi
  by_cases h : i ≤ m
  · obtain ⟨r,hr,er⟩ := marks i h
    exact Or.inl ⟨r,hr,by rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,er,e,inv_mul_cancel]⟩
  have ix : i+1 = orderOf (π u) := by omega
  right
  rw [← ker,MonoidHom.mem_ker,map_mul,← e,← pow_succ',ix,pow_orderOf_eq_one]


end
end Gillibert.General.Beam
end

section
/-! # Completing a system with one label internal to the complement -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil
open scoped Classical Pointwise
noncomputable section

variable {G V : Type} [Group G] [Finite G] [Group V] [Finite V] {S : Set G}
  {K N : Subgroup G} {a t b : S}

theorem bands [N.Normal]
    (ab : a ≠ b) (tb : t ≠ b) (at' : a ≠ t)
    (dj : Disjoint (Subgroup.zpowers (b:G)) N)
    (ok : ∀ s : S, s ≠ b → Usable K s)
    (kn : K = Subgroup.zpowers (b:G) ⊔ N)
    (bc : ∀ x : G, Commute x (b:G)) (derived : commutator G ≤ N)
    (L : List S) (nd : L.Nodup) (off : ∀ s ∈ L, s ≠ a ∧ s ≠ t ∧ s ≠ b)
    (π : G →* V) (w : V) (ker : π.ker = K) (unit : ∀ g : G, π g ∈ Subgroup.zpowers w)
    (size : orderOf w = L.length + 2)
    (f : S → G) (norm : ∀ s : S, s ≠ b → f s ∈ Subgroup.zpowers (s:G) ∧ π (f s) = w)
    (keep : N ≤ Subgroup.zpowers (f a * f t * product f L))
    (all : K = Subgroup.zpowers (f a * f t * product f L) ⊔ Subgroup.zpowers ((f a)^2 * product f L)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨R,q,des,marks⟩ := strip π w f 1 L nd at' (fun h => (off a h).1 rfl)
    (fun s hs => ⟨(off _ hs).2.1,norm _ (off _ hs).2.2⟩)
  rw [mul_one] at des
  have no : b ∉ Pool a L {t} := by
    rintro (e|h|h)
    · exact ab e.symm
    · exact (off _ h).2.2 rfl
    exact tb.symm h
  let P : Plan S :=
    ⟨K,N,a,t,b,f a,f t,product f L,Pool a L {t},R,q,ab,tb,at'.symm,
      (norm a ab).1,(norm t tb).1,dj,inferInstance,no,
      fun s hs => ok s (fun e => no (e ▸ hs)),des⟩
  have nk : N ≤ K := by rw [kn];exact le_sup_right
  apply P.solve nk derived keep all
  refine P.meet ?_ ?_ ok kn bc
  · have eq := (norm a ab).2
    exact layers π ker (f a) (by rwa [eq]) (by rwa [eq]) (R := R)
      (by simpa [eq] using marks)
  obtain ⟨r,hr,_⟩ := marks 0 (Nat.zero_le _)
  exact ⟨r,hr⟩


end
end Gillibert.General.Beam
end

section
/-! # A common normalization on the p exceptional directions -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p : ℕ} [Fact p.Prime]
    {a b t : S} {K : Subgroup G} {u v : G}

theorem Pencil.cross (P : Pencil S p) (b : S)
    (kn : K = Subgroup.zpowers (b:G) ⊔ commutator G) :
    ∀ s : S, s ≠ b → Usable K s := by
  intro s ne
  have dk : commutator G ≤ K := kn ▸ le_sup_right
  have : K.Normal := normal dk
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro u ⟨hu,km⟩
    rw [Subgroup.mem_bot]
    by_contra nz
    have le := Subgroup.zpowers_le.mpr km
    rw [Abelian.prime_generator (P.ord s) hu nz,kn] at le
    exact P.separated ne.symm (le (Subgroup.mem_zpowers _))
  have bk : (b:G) ∈ K := kn ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have full : Subgroup.zpowers (s:G) ⊔ K = ⊤ :=
    P.spans ne (dk.trans le_sup_right) (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
      (Subgroup.mem_sup_right bk)
  ext x
  exact iff_of_true (Subgroup.mem_sup_of_normal_right.mp (full ▸ Subgroup.mem_top x))
    (Set.mem_univ _)

theorem Pencil.normalize [K.Normal] (P : Pencil S p) (ab : a ≠ b)
    (kn : K = Subgroup.zpowers (b:G) ⊔ commutator G) :
    ∃ (w : G ⧸ K) (f : S → G), orderOf w = p ∧ (∀ g : G, (QuotientGroup.mk' K) g ∈ Subgroup.zpowers w) ∧
      ∀ s : S, s ≠ b → f s ∈ Subgroup.zpowers (s:G) ∧ (QuotientGroup.mk' K) (f s) = w := by
  let π := QuotientGroup.mk' K
  let w := π a
  have wn : w ≠ 1 := fun e => P.separated ab.symm
    (kn ▸ (QuotientGroup.eq_one_iff _).mp e)
  have power : w^p = 1 := by
    change (π a)^p = 1
    rw [← map_pow,← P.ord a,pow_orderOf_eq_one,map_one]
  have ok := P.cross b kn
  have pick (s : S) : ∃ r : G, s ≠ b → r ∈ Subgroup.zpowers (s:G) ∧ π r = w := by
    by_cases h : s = b
    · exact ⟨1,fun e => (e h).elim⟩
    obtain ⟨r,hr,k,hk,e⟩ := (ok _ h).split a
    refine ⟨r,fun _ => ⟨hr,?_⟩⟩
    change π r = π a
    rw [← e,map_mul,show π k = 1 from (QuotientGroup.eq_one_iff _).mpr hk,mul_one]
  choose f hf using pick
  refine ⟨w,f,orderOf_eq_prime power wn,?_,hf⟩
  intro g
  obtain ⟨r,hr,k,hk,e⟩ := (ok _ ab).split g
  change π g ∈ Subgroup.zpowers (π a)
  rw [← e,map_mul,show π k = 1 from (QuotientGroup.eq_one_iff _).mpr hk,mul_one,
    ← MonoidHom.map_zpowers]
  exact Subgroup.mem_map.mpr ⟨r,hr,rfl⟩

omit [Finite G] in
theorem Pencil.regenerate (P : Pencil S p) (m : u ∈ Subgroup.zpowers (a:G)) (ne : u ≠ 1) :
    Subgroup.zpowers u = Subgroup.zpowers (a:G) := Abelian.prime_generator (P.ord a) m ne

theorem Pencil.carry (P : Pencil S p)
    (gen : commutator G = Subgroup.zpowers (bracket (a:G) (t:G)))
    (um : u ∈ Subgroup.zpowers (a:G)) (un : u ≠ 1)
    (vm : v ∈ Subgroup.zpowers (t:G)) (vn : v ≠ 1) :
    commutator G = Subgroup.zpowers (bracket u v) := by
  let L := Subgroup.zpowers (bracket u v)
  have : L.Normal := cyclic_sub_normal gen (mem _ _)
  have co := (maps (L := L) u v).mp (Subgroup.mem_zpowers _)
  have am : (a:G) ∈ Subgroup.zpowers u := by rw [P.regenerate um un];exact Subgroup.mem_zpowers _
  have tm : (t:G) ∈ Subgroup.zpowers v := by rw [P.regenerate vm vn];exact Subgroup.mem_zpowers _
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (mem _ _))
  rw [gen]
  apply Subgroup.zpowers_le.mpr
  apply (maps (L := L) _ _).mpr
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp am
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp tm
  rw [← hi,← hj,map_zpow,map_zpow]
  exact (co.zpow_left i).zpow_right j

omit [Finite G] in
theorem Pencil.different (P : Pencil S p)
    (um : u ∈ Subgroup.zpowers (a:G)) (vm : v ∈ Subgroup.zpowers (t:G)) (vn : v ≠ 1)
    (h : (QuotientGroup.mk' (commutator G)) u = (QuotientGroup.mk' (commutator G)) v) :
    (t:G) ∈ Subgroup.zpowers (a:G) ⊔ commutator G := by
  have vl : v ∈ Subgroup.zpowers (a:G) ⊔ commutator G :=
    Subgroup.mem_sup_of_normal_right.mpr ⟨u,um,u⁻¹*v,QuotientGroup.eq.mp h,mul_inv_cancel_left _ _⟩
  have le := Subgroup.zpowers_le.mpr vl
  rw [P.regenerate vm vn] at le
  exact le (Subgroup.mem_zpowers _)


end
end Gillibert.General.Beam
end

section
/-! # Swapping the two boundary labels chooses the generating orientation -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p q n : ℕ} [Fact p.Prime]
    {a b t : S} {K : Subgroup G} {u v x y : G}

omit [Finite G] in
theorem central_comm [IsMulCommutative (commutator G)]
    (bc : ∀ g : G, Commute g (b:G))
    (kn : K = Subgroup.zpowers (b:G) ⊔ commutator G)
    (kx : x ∈ K) (ky : y ∈ K) : Commute x y := by
  rw [kn] at kx ky
  obtain ⟨r,hr,l,hl,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp kx
  obtain ⟨s,hs,m,hm,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ky
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
  have co : Commute l m := setLike_mul_comm hl hm
  exact ((bc _).symm.zpow_left i).mul_left (((bc l).zpow_right j).mul_right co)

omit [Fact p.Prime] in
theorem Pencil.select (P : Pencil S p) (hq : q.Prime)
    (card : Nat.card (commutator G) = q^n)
    (gen : commutator G = Subgroup.zpowers (x*y⁻¹)) (co : Commute x y) :
    commutator G ≤ Subgroup.zpowers x ∨ commutator G ≤ Subgroup.zpowers y := by
  let c := x*y⁻¹
  have size : orderOf c = q^n := by rwa [gen,Nat.card_zpowers] at card
  by_contra! h
  obtain ⟨no,not⟩ := h
  have div : q ∣ orderOf c := by
    have pos : n ≠ 0 := by
      intro e
      rw [e,pow_zero,orderOf_eq_one_iff] at size
      exact no (by rw [gen,show x*y⁻¹ = 1 from size,Subgroup.zpowers_one_eq_bot];exact bot_le)
    rw [size]; exact dvd_pow_self q pos
  let L := Subgroup.zpowers (c^q)
  have both (z : G) (bad : ¬ commutator G ≤ Subgroup.zpowers z) : z^p ∈ L := by
    have strict : Subgroup.zpowers (z^p) < commutator G := by
      refine lt_iff_le_not_ge.mpr ⟨Subgroup.zpowers_le.mpr (powers P.gen P.ord z),?_⟩
      exact fun le => bad (le.trans (Subgroup.zpowers_le.mpr
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)))
    rw [gen] at strict
    exact power_gap hq size _ strict (Subgroup.mem_zpowers _)
  have inside : c ∈ L := by
    apply extract P.cop (show c ∈ commutator G from gen ▸ Subgroup.mem_zpowers _)
    rw [show c = _ from rfl,co.inv_right.mul_pow,inv_pow]
    exact L.mul_mem (both _ no) (L.inv_mem (both _ not))
  have bound := Nat.le_of_dvd Nat.card_pos (L.orderOf_dvd_natCard inside)
  change orderOf c ≤ Nat.card (Subgroup.zpowers (c^q)) at bound
  rw [Nat.card_zpowers,orderOf_pow',Nat.gcd_eq_right div] at bound
  swap; · exact hq.ne_zero
  exact (Nat.div_lt_self (orderOf_pos _) hq.one_lt).not_ge bound

theorem Pencil.generate (P : Pencil S p) (at' : a ≠ t)
    (kn : K = Subgroup.zpowers (b:G) ⊔ commutator G)
    (um : u ∈ Subgroup.zpowers (a:G))
    (vm : v ∈ Subgroup.zpowers (t:G)) (vn : v ≠ 1)
    (keep : commutator G ≤ Subgroup.zpowers (u*v*y))
    (d : u*v*y ∈ K) (e : u^2*y ∈ K) :
    K = Subgroup.zpowers (u*v*y) ⊔ Subgroup.zpowers (u^2*y) := by
  let H := Subgroup.zpowers (u*v*y) ⊔ Subgroup.zpowers (u^2*y)
  have nk : commutator G ≤ H := keep.trans le_sup_left
  have grow (z : G) (zk : z ∈ K) (zh : z ∈ H) (zn : z ∉ commutator G) : K ≤ H := by
    rw [kn] at zk ⊢
    have le : Subgroup.zpowers z ⊔ commutator G ≤ H := sup_le (Subgroup.zpowers_le.mpr zh) nk
    exact sup_le (Subgroup.zpowers_le.mpr (le (P.flip zk zn))) nk
  refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr d) (Subgroup.zpowers_le.mpr e))
  by_cases dh : u*v*y ∈ commutator G
  swap
  · exact grow _ d (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) dh
  by_cases eh : u^2*y ∈ commutator G
  swap
  · exact grow _ e (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) eh
  let f := QuotientGroup.mk' (commutator G)
  have eq : f (u^2*y) = f (u*v*y) :=
    ((QuotientGroup.eq_one_iff _).mpr eh).trans ((QuotientGroup.eq_one_iff _).mpr dh).symm
  rw [pow_two,map_mul,map_mul,map_mul,map_mul] at eq
  exact (P.separated at' (P.different um vm vn (mul_left_cancel (mul_right_cancel eq)))).elim



end
end Gillibert.General.Beam
end

section
/-! # Filling a full pencil of p+1 directions -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General.Stencil
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p q n : ℕ} [Fact p.Prime]
    {a b t : S} {K : Subgroup G} {u v x y : G}

omit [Fact p.Prime] [Group G] in
theorem spare (size : Nat.card S = p+1) (ab : a ≠ b) (tb : t ≠ b) (at' : a ≠ t) :
    ∃ L : List S, L.Nodup ∧ (∀ s ∈ L, s ≠ a ∧ s ≠ t ∧ s ≠ b) ∧ L.length + 2 = p := by
  let _ := Fintype.ofFinite S
  let U := ((Finset.univ.erase b).erase t).erase a
  refine ⟨U.toList,Finset.nodup_toList _,?_,?_⟩
  · intro s hs
    simpa [U] using hs
  rw [Finset.length_toList]
  have aa : a ∈ (Finset.univ.erase b).erase t := by simp [ab,at']
  have tt : t ∈ Finset.univ.erase b := by simp [tb]
  rw [show U = _ from rfl,Finset.card_erase_of_mem aa,Finset.card_erase_of_mem tt,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,← Nat.card_eq_fintype_card]
  have low : 2 ≤ p := by
    have := Finset.card_pos.mpr (show ((Finset.univ.erase b).erase t).Nonempty from ⟨a,aa⟩)
    rw [Finset.card_erase_of_mem tt,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,← Nat.card_eq_fintype_card] at this
    omega
  omega

theorem Pencil.complete [IsCyclic (commutator G)]
    (P : Pencil S p) (size : Nat.card S = p+1)
    (hq : q.Prime) (card : Nat.card (commutator G) = q^n)
    (ab : a ≠ b) (tb : t ≠ b) (at' : a ≠ t)
    (gen : commutator G = Subgroup.zpowers (bracket (a:G) (t:G)))
    (bc : ∀ g : G, Commute g (b:G)) :
    ∃ (u v : Vertex G S) (path : (gGraph G S).Walk u v), path.IsHamiltonian := by
  let K := Subgroup.zpowers (b:G) ⊔ commutator G
  have kn : K = Subgroup.zpowers (b:G) ⊔ commutator G := rfl
  have : K.Normal := normal (show commutator G ≤ K from le_sup_right)
  let π := QuotientGroup.mk' K
  obtain ⟨w,f,ord,unit,norm⟩ := P.normalize ab kn
  obtain ⟨L,nd,off,len⟩ := spare size ab tb at'
  have nz (s : S) (sb : s ≠ b) : f s ≠ 1 := fun e => (Fact.out : p.Prime).ne_one (by
    rw [← ord,← (norm s sb).2,e,map_one,orderOf_one])
  let y := product f L
  have level : π y = w ^ L.length :=
    map_product π w f L (fun s hs => (norm s (off s hs).2.2).2)
  have both (s r : S) (sb : s ≠ b) (rb : r ≠ b) : f s * f r * y ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (f s*f r*y) = 1
    rw [map_mul,map_mul,level,(norm s sb).2,(norm r rb).2,← pow_two,
      ← pow_add,add_comm,len,← ord,pow_orderOf_eq_one]
  have good (s r : S) (sb : s ≠ b) (rb : r ≠ b) (sr : s ≠ r)
      (rest : ∀ i ∈ L, i ≠ s ∧ i ≠ r ∧ i ≠ b)
      (keep : commutator G ≤ Subgroup.zpowers (f s*f r*y)) :
      ∃ (u v : Vertex G S) (path : (gGraph G S).Walk u v), path.IsHamiltonian := by
    apply bands sb rb sr (P.disjoint b) (P.cross b kn) kn bc le_rfl L nd rest π w
      (QuotientGroup.ker_mk' _) unit (ord.trans len.symm) f norm keep
    exact P.generate sr kn (norm s sb).1 (norm r rb).1 (nz r rb) keep (both _ _ sb rb)
      (by rw [pow_two]; exact both _ _ sb sb)
  have first := both a t ab tb
  have second := both t a tb ab
  have pair : commutator G =
      Subgroup.zpowers ((f a*f t*y)*(f t*f a*y)⁻¹) := by
    rw [show (f a*f t*y)*(f t*f a*y)⁻¹ = bracket (f a) (f t) from by
      unfold bracket;group]
    exact P.carry gen (norm a ab).1 (nz a ab) (norm t tb).1 (nz t tb)
  rcases P.select hq card pair (central_comm bc kn first second) with h|h
  · exact good a t ab tb at' off h
  exact good t a tb ab at'.symm (fun i hi =>
    ⟨(off _ hi).2.1,(off _ hi).1,(off _ hi).2.2⟩) h


end
end Gillibert.General.Beam
end

section
/-! # At most p+1 tags of order p, with cyclic q-power commutator -/
namespace Gillibert.General.Beam
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p q n : ℕ}
    {a t : S} {x : G}

omit [Finite G] in
theorem Seed.fold [Fact p.Prime] (h : Seed a t x p)
    (ord : ∀ s : S, orderOf (s:G) = p) (non : commutator G ≠ ⊥) :
    (t:G) ∈ Subgroup.zpowers (a:G) ⊔ Subgroup.zpowers x := by
  obtain ⟨u,hu,v,hv,e⟩ := h.prod
  change u*v = x at e
  have nz : v ≠ 1 := by
    intro eq
    rw [eq,mul_one] at e
    apply non
    rw [h.big,← e,power_of_tag ord hu,Subgroup.zpowers_one_eq_bot]
  let L := Subgroup.zpowers (a:G) ⊔ Subgroup.zpowers x
  have vm : v ∈ L := by
    have := L.mul_mem (L.inv_mem (Subgroup.mem_sup_left hu))
      (show x ∈ L from Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    simpa [← e] using this
  have sub := Subgroup.zpowers_le.mpr vm
  rw [Abelian.prime_generator (ord t) hv nz] at sub
  exact sub (Subgroup.mem_zpowers _)

theorem one_more [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (hp : p.Prime) (hq : q.Prime) (diff : p ≠ q) (ord : ∀ s : S, orderOf (s:G) = p)
    (few : Nat.card S ≤ p+1) (cyclic : IsCyclic (commutator G))
    (power : IsPGroup q (commutator G)) :
    ∃ (u v : Vertex G S) (path : (gGraph G S).Walk u v), path.IsHamiltonian := by
  by_cases small : Nat.card S ≤ p
  · exact cyclic_prime hc hp hq diff ord small cyclic power
  have size : Nat.card S = p+1 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n,card⟩ := power.exists_card_eq
  have cop : (Nat.card (commutator G)).Coprime p := by
    rw [card];exact ((Nat.coprime_primes hq hp).mpr diff.symm).pow_left _
  by_cases non : commutator G = ⊥
  · have comm := isMulCommutative_iff.mp ((commutator_eq_bot_iff G).mp non)
    exact path_of_comm hc vt comm
  have gen := generates hc
  obtain ⟨s,r,x,h⟩ := seed gen ord hq diff card non
  by_cases out : ∀ b : S, (b:G) ∉ Subgroup.zpowers x
  · obtain ⟨K,xk,ok⟩ := merge gen ord few h.ne h.inside out (h.fold ord non)
    have m : x ∈ moves s K := ⟨xk (Subgroup.mem_zpowers _),r,h.ne,h.prod⟩
    exact extend (a := s) hc (trans ok) ⟨_,h.inside,xk,Beam.cyclic m⟩
  push Not at out
  obtain ⟨b,hb⟩ := out
  by_cases good : Shield S
  · obtain ⟨K,dk,ok⟩ := good
    exact extend hc (trans ok) (h.start cop ord hb (trans ok) dk)
  have P : Pencil S p := ⟨gen,ord,few,cop,good⟩
  have bc (g : G) : Commute g (b:G) :=
    central cop (power_of_tag ord (Subgroup.mem_zpowers (b:G)))
      (fun v hv => setLike_mul_comm hb (h.inside hv)) g
  obtain ⟨a,t,pair⟩ := pair gen hq card non
  have nc : ¬ Commute (t:G) (a:G) := by
    intro co
    apply non
    rw [pair,bracket,co.symm.eq,mul_inv_cancel_right,mul_inv_cancel,Subgroup.zpowers_one_eq_bot]
  have at' : a ≠ t := fun e => nc (e ▸ Commute.refl _)
  have ab : a ≠ b := fun e => nc (e ▸ bc t)
  have tb : t ≠ b := fun e => nc (e ▸ (bc a).symm)
  exact P.complete size hq card ab tb at' pair bc


end
end Gillibert.General.Beam
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.General
open scoped Classical

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro G grp fin S r hc vt ord k arg
  rcases arg with ⟨q,hq,cy,power,hp,diff,few⟩|arg
  · have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact Beam.one_more hc vt hp hq diff ord few cy power
  obtain ⟨prime,gp,d,D,two,low,gen,few,extra⟩ := arg
  have : Fact r.Prime := ⟨prime⟩
  exact Stencil.p_spares hc gp ord two low D gen few extra
end
