import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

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
/-!
Morris, arXiv:1103.5293v3, Theorem 1.1 and Corollary 3.2.
-/

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {C : Set G}

/-- Once the circuit reaches the arc subgroup, a path inside the subgroup
suffices for the last expansion. -/
theorem lists_of_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (solve : ∀ D : Set G, D.Nonempty → D ⊆ arc C 1 → arc C 1 ≤ Subgroup.closure D →
      Core.Lists D (arc C 1)) : Core.Lists C ((⊤ : Subgroup G) : Set G) := by
  let H := arc C 1
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ :=
    (circuit_arc ne gen (smaller_p_circuits _)).start le_top (Subgroup.one_mem _)
  let D := {x | ∃ d ∈ C, x = d*b}
  have dh : D ⊆ H := by
    rintro _ ⟨d,hdr,rfl⟩
    have e : d*c⁻¹ ∈ H := by simpa using arc_mem (g := (1:G)) hdr hc
    simpa [mul_assoc] using H.mul_mem e h
  have gen' : H ≤ Subgroup.closure D := by
    apply arc_le.mpr
    intro x hx y hy
    have e (u : G) (hu : u ∈ C) : u*b ∈ Subgroup.closure D :=
      Subgroup.subset_closure ⟨u,hu,rfl⟩
    simpa [mul_assoc] using (Subgroup.closure D).mul_mem (e x hx)
      ((Subgroup.closure D).inv_mem (e y hy))
  obtain ⟨w,nd,sw,mem⟩ := solve D ⟨c*b,c,hc,rfl⟩ dh gen'
  have links : ∀ t ∈ D, Core.Step C b (1*t) := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,one_mul _⟩
  have s : Rows (H : Set G) ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (mem x).mp,fun x hx => ⟨x,(mem x).mpr hx,by simp⟩⟩
    intro x y e t
    exact e (inv_mul_eq_one.mp (Subgroup.mem_bot.mp t))
  have p := r.repeatRows s bot_le (fun _ _ _ _ => Subgroup.mem_top _)
  exact ⟨_,p.nodup,repeat_chain step_action ch hd tl links sw,p.mem⟩

theorem lists_of_commutative_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (comm : ∀ x ∈ arc C 1, ∀ y ∈ arc C 1, x*y = y*x) :
    Core.Lists C ((⊤ : Subgroup G) : Set G) := by
  refine lists_of_arc ne gen ?_
  intro D _ dh closure
  refine Core.lists_of_chain _ _ dh ?_
  intro J lt
  have bad : ¬ D ⊆ J := fun d => lt.not_ge (closure.trans ((Subgroup.closure_le _).mpr d))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp bad
  refine ⟨x,hx,out,Subgroup.mem_normalizer_iff.mpr ?_⟩
  intro y
  constructor
  · intro hy
    rw [comm x (dh hx) y (lt.le hy),mul_inv_cancel_right]
    exact hy
  · intro hy
    have yg : y ∈ arc C 1 := by
      have z := (arc C 1).mul_mem ((arc C 1).mul_mem ((arc C 1).inv_mem (dh hx)) (lt.le hy)) (dh hx)
      simpa [mul_assoc] using z
    rwa [comm x (dh hx) y yg,mul_inv_cancel_right] at hy

theorem lists_of_two_nilpotent [Group.IsNilpotent G] (x y : G)
    (gen : ⊤ ≤ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    Core.Lists ({x,y} : Set G) ((⊤ : Subgroup G) : Set G) := by
  let C := ({x,y} : Set G)
  have gen' : ⊤ ≤ Subgroup.closure C := by
    refine gen.trans (sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure ?_))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure ?_))) <;> simp [C]
  let Z := Subgroup.zpowers (x*y⁻¹)
  have le : arc C 1 ≤ Z := by
    have xy : x*y⁻¹ ∈ Z := Subgroup.mem_zpowers _
    have yx : y*x⁻¹ ∈ Z := by simpa using Z.inv_mem xy
    apply arc_le.mpr
    intro a ha b hb
    simp [C] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
  exact lists_of_commutative_arc ⟨x,by simp⟩ gen'
    (fun _ hx _ hy => setLike_mul_comm (le hx) (le hy))

omit [Finite G] in
theorem subgroup_lists {D : Set K} (path : Core.Lists D ((⊤ : Subgroup K) : Set K))
    (sub : ∀ x ∈ D, (x:G) ∈ C) : Core.Lists C K := by
  obtain ⟨l,nd,ch,m⟩ := path
  refine ⟨l.map K.subtype,nd.map Subtype.val_injective,?_,?_⟩
  · rw [List.isChain_map]
    refine ch.imp ?_
    rintro x y ⟨d,hdr,rfl⟩
    exact ⟨d,sub d hdr,rfl⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.2
    · intro hx
      exact List.mem_map.mpr ⟨⟨x,hx⟩,(m _).mpr (Subgroup.mem_top _),rfl⟩

theorem two_nilpotent_subgroup [Group.IsNilpotent K] {x y : G}
    (gen : K = Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    (hx : x ∈ C) (hy : y ∈ C) : Core.Lists C K := by
  have xk : x ∈ K := (show Subgroup.zpowers x ≤ K from gen ▸ le_sup_left) (Subgroup.mem_zpowers _)
  have yk : y ∈ K := (show Subgroup.zpowers y ≤ K from gen ▸ le_sup_right) (Subgroup.mem_zpowers _)
  let X : K := ⟨x,xk⟩
  let Y : K := ⟨y,yk⟩
  let L := Subgroup.zpowers X ⊔ Subgroup.zpowers Y
  have kg : L.map K.subtype = K := by
    unfold L
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    exact gen.symm
  have top : ⊤ ≤ L := by
    intro z _
    obtain ⟨u,hu,e⟩ := Subgroup.mem_map.mp (show (z:G) ∈ L.map K.subtype by rw [kg]; exact z.2)
    exact (show u = z from Subtype.ext e) ▸ hu
  refine subgroup_lists (lists_of_two_nilpotent X Y top) ?_
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact hx
  · exact hy


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G}
    {s t : S} {a b : G}

/-- A transversal subgroup in the cubic case needs at most two nonidentity
moves. Nilpotence then suffices by the directed Cayley theorem. -/
theorem path_of_nil_transversal [Group.IsNilpotent K]
    (hc : (gGraph G S).Connected) (tr : Core.Transversal S K)
    (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) (cube : (t:G)^3 = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let C := Core.moves s K
  let B := Subgroup.zpowers (t:G)
  have pick (z : G) (hz : z ∈ B) : ∃ k ∈ C, point s k = point s z := by
    obtain ⟨k,hk,e⟩ := tr.cover s z
    exact ⟨k,⟨hk,t,ne,k*z⁻¹,(pt_eq _ _ _).mp e.symm,z,hz,inv_mul_cancel_right _ _⟩,e⟩
  obtain ⟨x,hx,ex⟩ := pick t (Subgroup.mem_zpowers _)
  obtain ⟨y,hy,ey⟩ := pick (t:G)⁻¹ (B.inv_mem (Subgroup.mem_zpowers _))
  let L := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have lk : L ≤ K := sup_le (Subgroup.zpowers_le.mpr hx.1) (Subgroup.zpowers_le.mpr hy.1)
  have gen : K ≤ L := by
    apply Core.moves_generate hc tr s L lk
    rintro z ⟨zk,u,d,r,hr,w,hw,e⟩
    have et := (all u).resolve_left (fun f => d f.symm)
    subst u
    have eq : point s z = point s w := by
      apply Eq.symm
      rw [pt_eq,← e,mul_inv_cancel_right]
      exact hr
    rcases mem_three cube hw with h|h|h
    · rw [h] at eq
      rw [tr.unique s zk K.one_mem eq]
      exact L.one_mem
    · rw [h] at eq
      rw [tr.unique s zk hx.1 (eq.trans ex.symm)]
      exact (show Subgroup.zpowers x ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
    · rw [h] at eq
      rw [tr.unique s zk hy.1 (eq.trans ey.symm)]
      exact (show Subgroup.zpowers y ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
  have : Nontrivial S := ⟨s,t,ne⟩
  obtain ⟨l,nd,ch,m⟩ := two_nilpotent_subgroup (le_antisymm gen lk) hx hy
  exact Core.lift_blocks s tr l nd (ch.imp (fun {_ _} e => Core.move_joins _ e)) m

theorem Pair.trace_nilpotent (p : Pair s t a b)
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (nilp : Group.IsNilpotent (kernelPair a b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  by_cases inside : a ∈ kernelPair a b
  · have eq : kernelPair a b = ⊤ := p.ambient hc _ inside (by
      simpa using (kernelPair a b).mul_mem inside right_step)
    have : Group.IsNilpotent G := Group.isNilpotent_top.mp (eq ▸ nilp)
    let X := Subgroup.zpowers (a*b⁻¹)
    have xtop : X = ⊤ := by
      by_contra ne
      obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left ne
      have normal : Subgroup.normalizer (M : Set G) = ⊤ :=
        co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top)
      have norm : a ∈ Subgroup.normalizer (M : Set G) := by rw [normal]; trivial
      have y : a⁻¹*b ∈ M := (Subgroup.mem_normalizer_iff.mp norm _).mpr
        (by rw [p.right_conj]; exact M.inv_mem (le (Subgroup.mem_zpowers _)))
      have km : kernelPair a b ≤ M := sup_le le (Subgroup.zpowers_le.mpr y)
      exact co.1 (top_unique (eq ▸ km))
    apply p.trace_comm hc vt
    exact setLike_mul_comm (show a ∈ X by rw [xtop];trivial) (show b ∈ X by rw [xtop];trivial)
  · have cube : (t:G)^3 = 1 := by
      have e : (t:G) ∈ Subgroup.zpowers b := by rw [← p.right]; exact Subgroup.mem_zpowers _
      rcases mem_three p.bcube e with h|h|h
      · rw [h,one_pow]
      · rw [h,p.bcube]
      · rw [h,inv_pow,p.bcube,inv_one]
    exact path_of_nil_transversal hc (p.transversal hc inside) p.ne p.all cube

theorem path_of_cubic_prime_power
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) (order : orderOf (s:G) = 3)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Nontrivial S := ⟨s,t,ne⟩
  by_cases cop : p ∣ orderOf (s:G)
  · rw [order] at cop
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp cop
    have : Fact p.Prime := ⟨hp⟩
    have gp : IsPGroup p G := IsPGroup.of_card (n := n+1)
      (by rw [← General.classes_mul_order (s:G),card,order,pow_succ,ep])
    have cube (r : S) : (r:G)^3 = 1 := by
      rw [← order,General.equal_orders vt s r,pow_orderOf_eq_one]
    have pair : Pair s t s t := ⟨ne,all,rfl,rfl,cube s,cube t⟩
    exact pair.trace_nilpotent hc vt (gp.to_subgroup _).isNilpotent
  · exact path_of_prime_power_classes hc vt s hp card cop


end Gillibert.Two
end

section
/-!
The product of three normal cyclic subgroups has nilpotency class
at most two. We use only that conjugation on any cyclic subgroup
factors through the abelianization of its normalizer.
-/

open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {K : Subgroup G} {x y z : G}

def NormalCycle (K : Subgroup G) (x : G) : Prop :=
  K ≤ Subgroup.normalizer (Subgroup.zpowers x : Set G)

theorem NormalCycle.stable (h : NormalCycle K x) {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    NormalCycle K (g*x*g⁻¹) := by
  let f := (MulAut.conj g).toMonoidHom
  change K ≤ Subgroup.normalizer (Subgroup.zpowers (f x) : Set G)
  rw [← MonoidHom.map_zpowers,← show K.map f = K from Subgroup.mem_normalizer_iff_map_conj_eq.mp hg]
  exact (Subgroup.map_mono h).trans (Subgroup.le_normalizer_map f)

theorem NormalCycle.inv (h : NormalCycle K x) : NormalCycle K x⁻¹ := by
  rw [NormalCycle,Subgroup.zpowers_inv]
  exact h

theorem NormalCycle.comm (h : NormalCycle K x) (u v : K) :
    x ∈ Subgroup.centralizer ({(u:G)*v*(u:G)⁻¹*(v:G)⁻¹} : Set G) := by
  let A := Subgroup.zpowers x
  let f := MulAut.conj (u:G)⁻¹
  let g := MulAut.conj (v:G)⁻¹
  have a : f x ∈ A :=
    (Subgroup.mem_normalizer_iff.mp (h (K.inv_mem u.2)) _).mp (Subgroup.mem_zpowers _)
  have b : g x ∈ A :=
    (Subgroup.mem_normalizer_iff.mp (h (K.inv_mem v.2)) _).mp (Subgroup.mem_zpowers _)
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp a
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp b
  have e : g (f x) = f (g x) := by
    rw [← hi,← hj,map_zpow,map_zpow,← hi,← hj,← zpow_mul,← zpow_mul,mul_comm]
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  rw [← mul_inv_eq_one]
  calc
    _ = ((u:G)*v) * g (f x) * ((u:G)*v)⁻¹ * (((u:G)*v) * f (g x) * ((u:G)*v)⁻¹)⁻¹ := by
      simp only [f,g,MulAut.conj_apply]
      group
    _ = 1 := by rw [e,mul_inv_cancel]

theorem nil_of_normal_cycles (gen : K = Subgroup.zpowers x ⊔
      (Subgroup.zpowers y ⊔ Subgroup.zpowers z))
    (nx : NormalCycle K x) (ny : NormalCycle K y) (nz : NormalCycle K z) :
    Group.IsNilpotent K := by
  refine ⟨2,top_unique ?_⟩
  intro u _
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro v
  rw [Subgroup.upperCentralSeries_one,Subgroup.mem_center_iff]
  intro w
  have le : K ≤ Subgroup.centralizer ({(u:G)*v*(u:G)⁻¹*(v:G)⁻¹} : Set G) := by
    refine gen.le.trans (sup_le (Subgroup.zpowers_le.mpr (nx.comm u v)) ?_)
    exact sup_le (Subgroup.zpowers_le.mpr (ny.comm u v)) (Subgroup.zpowers_le.mpr (nz.comm u v))
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (le w.2))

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
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G] {K : Subgroup G}
    {L R : G → V} {x y z : G}

def Switch (x y z w : G) : Prop := w = y*z ∨ w = y*(x⁻¹*z)

structure DoubleCycle (Γ : SimpleGraph V) (K : Subgroup G) (L R : G → V) (x y : G) : Prop where
  left : Set.InjOn L K
  right : Set.InjOn R K
  disj : ∀ u v, L u ≠ R v
  base : ∀ u ∈ K, Γ.Adj (L u) (R u)
  step : ∀ u ∈ K, Γ.Adj (R u) (L (x*u))
  link : ∀ u ∈ K, Γ.Adj (R u) (L (y*u))
  gen : x ∈ K

theorem DoubleCycle.disjoint (d : DoubleCycle Γ K L R x y) (hz : z ∈ K)
    {w : G} (hw : w ∈ K) {v : V} (a : FiberPair L R x z v) (b : FiberPair L R x w v) :
    fiber x z = fiber x w := by
  obtain ⟨i,hi,e⟩ := a
  obtain ⟨j,hj,f⟩ := b
  have ik := fiber_inside d.gen hz hi
  have jk := fiber_inside d.gen hw hj
  have eq : i = j := by
    rcases e with e|e <;> rcases f with f|f
    · exact d.left ik jk (e.symm.trans f)
    · exact (d.disj _ _ (e.symm.trans f)).elim
    · exact (d.disj _ _ (f.symm.trans e)).elim
    · exact d.right ik jk (e.symm.trans f)
  exact (hi.symm.trans (congrArg (fiber x) eq)).trans hj

variable [Finite G]

theorem DoubleCycle.forward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R (x⁻¹*z)) (FiberPair L R x z) := by
  simpa only [one_mul] using fiber_segment d.left d.right d.disj d.gen hz 1
    ((Subgroup.zpowers x).one_mem) (by simpa using d.base) (by simpa using d.step)

theorem DoubleCycle.backward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R z) (FiberPair L R x z) := by
  have a : ∀ u ∈ K, Γ.Adj (L u) (R (x⁻¹*u)) := by
    intro u hu
    simpa using (d.step _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have b : ∀ u ∈ K, Γ.Adj (R (x⁻¹*u)) (L (x⁻¹*u)) :=
    fun u hu => (d.base _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have h := fiber_segment d.left d.right d.disj (K.inv_mem d.gen) hz x⁻¹
    (Subgroup.mem_zpowers _) a b
  have eq : FiberPair L R x⁻¹ z = FiberPair L R x z := by
    ext v
    simp only [FiberPair,fiber_eq,Subgroup.zpowers_inv]
  simpa only [inv_inv,inv_mul_cancel_left,eq] using h

theorem DoubleCycle.expand (d : DoubleCycle Γ K L R x y) (z : G) (w : List G)
    (inside : ∀ u ∈ z :: w, u ∈ K)
    (nd : ((z :: w).map (fiber x)).Nodup)
    (ch : (z :: w).IsChain (Switch x y)) :
    ∃ a : V, Segment Γ (L z) a (fun v => ∃ u ∈ z :: w, FiberPair L R x u v) := by
  induction w generalizing z with
  | nil =>
    have hz := inside z (by simp)
    exact ⟨_,by simpa using d.forward hz⟩
  | cons u w ih =>
    have hz := inside z (by simp)
    have hw : ∀ t ∈ u :: w, t ∈ K := fun t h => inside t (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨a,r,rn,rc,rh,rt,rm⟩ := ih _ hw nd.2 ch.of_cons
    have link : ∃ b, Γ.Adj b (L u) ∧ Segment Γ (L z) b (FiberPair L R x z) := by
      rcases (show Switch x y z u from ch.rel) with e|e
      · exact ⟨_,e.symm ▸ d.link _ hz,d.backward hz⟩
      · exact ⟨_,e.symm ▸ d.link _ (K.mul_mem (K.inv_mem d.gen) hz),d.forward hz⟩
    obtain ⟨b,e,l,ln,lc,lh,lt,lm⟩ := link
    refine ⟨a,l ++ r,?_,?_,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨ln,rn,?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨t,ht,tf⟩ := (rm i).mp hj
      exact nd.1 (List.mem_map.mpr ⟨t,ht,(d.disjoint hz (hw t ht) ((lm i).mp hi) tf).symm⟩)
    · refine List.isChain_append.mpr ⟨lc,rc,?_⟩
      simpa [lt,rh] using e
    · rw [List.head?_append,lh];rfl
    · rw [List.getLast?_append,rt];rfl
    · intro v
      simp only [List.mem_append,lm,rm,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem DoubleCycle.path [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ v, ∃ t ∈ K, v = L t ∨ v = R t) (w : List G)
    (inside : ∀ u ∈ w, u ∈ K) (nd : (w.map (fiber x)).Nodup)
    (ch : w.IsChain (Switch x y))
    (span : ∀ t ∈ K, fiber x t ∈ w.map (fiber x)) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  cases w with
  | nil => exact (List.not_mem_nil (span 1 K.one_mem)).elim
  | cons z w =>
    obtain ⟨a,l,ld,lc,_,_,lm⟩ := d.expand _ _ inside nd ch
    have all (v : V) : v ∈ l := by
      obtain ⟨t,tk,e⟩ := cover v
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp (span t tk)
      exact (lm v).mpr ⟨u,hu,t,eq.symm,e⟩
    exact path_of_order _ (List.ne_nil_of_mem (all a)) lc ld all


end Gillibert.Two
end

section
/-!
Run through x-rows two at a time. From u or x*u the first row
can always link to y*u. The second row can link to y²*u or
x*(x⁻¹*y)²*u. Thus we can prescribe either of two new moves.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V G : Type} [Group G] {K : Subgroup G} {x y : G}

def paired (x y : G) (l : List G) : List (Cycles x) :=
  l.flatMap (fun u => [fiber x u,fiber x (y*u)])

theorem paired_cons (x y u : G) (l : List G) :
    paired x y (u::l) = fiber x u :: fiber x (y*u) :: paired x y l := rfl

theorem relay {u v : G} {l : List G}
    (chain : (u::l).IsChain (Core.Step {y^2,(x⁻¹*y)^2}))
    (start : v = u ∨ v = x*u) :
    ∃ r : List G, (v::r).IsChain (Switch x y) ∧ (v::r).map (fiber x) = paired x y (u::l) := by
  induction l generalizing u v with
  | nil =>
    refine ⟨[y*u],List.isChain_cons_cons.mpr ⟨?_,by simp⟩,?_⟩
    · rcases start with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [inv_mul_cancel_left])
    · rcases start with rfl|rfl
      · rfl
      · rw [List.map_cons,fiber_step]; rfl
  | cons w l ih =>
    obtain ⟨c,hc,hw⟩ := (show Core.Step {y^2,(x⁻¹*y)^2} u w from chain.rel)
    have link : ∃ t, Switch x y (y*u) t ∧ (t = w ∨ t = x*w) := by
      rcases hc with h|h
      · have : c = y^2 := h
        exact ⟨w,Or.inl (by rw [hw,this,pow_two,mul_assoc]),Or.inl rfl⟩
      · have : c = (x⁻¹*y)^2 := h
        exact ⟨x*w,Or.inr (by rw [hw,this,pow_two];group),Or.inr rfl⟩
    obtain ⟨t,e,ht⟩ := link
    obtain ⟨r,ch,eq⟩ := ih chain.of_cons ht
    refine ⟨y*u :: t :: r,List.isChain_cons_cons.mpr ⟨?_,List.isChain_cons_cons.mpr ⟨e,ch⟩⟩,?_⟩
    · rcases start with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [inv_mul_cancel_left])
    · rw [List.map_cons,List.map_cons,eq,paired_cons]
      rcases start with rfl|rfl
      · rfl
      · rw [fiber_step];rfl

variable [Finite G] {Γ : SimpleGraph V} {L R : G → V}

theorem DoubleCycle.path_by_pairs [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ v, ∃ t ∈ K, v = L t ∨ v = R t) (l : List G)
    (chain : l.IsChain (Core.Step {y^2,(x⁻¹*y)^2}))
    (nd : (paired x y l).Nodup)
    (span : ∀ t, fiber x t ∈ paired x y l ↔ t ∈ K) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  cases l with
  | nil => exact (List.not_mem_nil ((span 1).mpr K.one_mem)).elim
  | cons u l =>
    obtain ⟨r,ch,eq⟩ := relay chain (Or.inl (rfl : u = u))
    rw [← eq] at nd span
    exact d.path cover _ (fun t ht => (span t).mp (List.mem_map.mpr ⟨t,ht,rfl⟩))
      nd ch (fun t => (span t).mpr)

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V G : Type} [Group G] {K N : Subgroup G} {x y : G}

/-- A list of representatives for x-rows in N, with the two paired moves. -/
def Tile (x y : G) (N : Subgroup G) : Prop :=
  ∃ l : List G, l.IsChain (Core.Step {y^2,(x⁻¹*y)^2}) ∧
    (∀ u ∈ l, u ∈ N) ∧ (l.map (fiber x)).Nodup ∧
    ∀ u ∈ N, fiber x u ∈ l.map (fiber x)

theorem Tile.paired (tile : Tile x y N)
    (distinct : ∀ u ∈ N, ∀ v ∈ N, fiber x u ≠ fiber x (y*v))
    (same : ∀ u ∈ N, ∀ v ∈ N, fiber x (y*u) = fiber x (y*v) ↔ fiber x u = fiber x v)
    (cover : ∀ w, w ∈ K ↔ ∃ u ∈ N, fiber x w = fiber x u ∨ fiber x w = fiber x (y*u)) :
    ∃ l : List G, l.IsChain (Core.Step {y^2,(x⁻¹*y)^2}) ∧
      (Two.paired x y l).Nodup ∧ ∀ t, fiber x t ∈ Two.paired x y l ↔ t ∈ K := by
  obtain ⟨l,ch,inside,nd,span⟩ := tile
  refine ⟨l,ch,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun u h => by simp [distinct u (inside u h) u (inside u h)],
      (List.pairwise_map.mp nd).imp_of_mem ?_⟩
    intro u v hu hv ne
    have a := inside _ hu
    have b := inside _ hv
    apply List.disjoint_left.mpr
    intro w hw hw'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw hw'
    rcases hw with rfl|rfl <;> rcases hw' with e|e
    · exact ne e
    · exact distinct _ a _ b e
    · exact distinct _ b _ a e.symm
    · exact ne ((same _ a _ b).mp e)
  intro w
  rw [cover]
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp h
    exact ⟨u,inside u hu,by simpa using e⟩
  · rintro ⟨u,hu,e⟩
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp (span u hu)
    refine List.mem_flatMap.mpr ⟨v,hv,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact e.imp (·.trans eq.symm) (·.trans ((same _ hu _ (inside _ hv)).mpr eq.symm))

theorem tile_of_quotient {H : Type} [Group H] {q : N →* H}
    (sur : Function.Surjective q)
    (ker : ∀ u v : N, q u = q v ↔ fiber x u = fiber x v)
    {r t : N} (hr : (r:G) = y^2) (ht : (t:G) = (x⁻¹*y)^2)
    (path : Core.Lists (q '' ({r,t} : Set N)) Set.univ) : Tile x y N := by
  obtain ⟨l,nd,ch,m⟩ := path
  cases l with
  | nil => exact (List.not_mem_nil ((m 1).mpr trivial)).elim
  | cons u l =>
    obtain ⟨v,rfl⟩ := sur u
    obtain ⟨w,c,e⟩ := lift_chain q ch
    rw [← e,← List.map_cons] at nd m
    refine ⟨(v::w).map N.subtype,?_,?_,?_,?_⟩
    · rw [List.isChain_map]
      refine c.imp ?_
      rintro a b ⟨d,hd,rfl⟩
      refine ⟨d,?_,rfl⟩
      rcases hd with h|h
      · exact Or.inl ((congrArg N.subtype h).trans hr)
      · exact Or.inr ((congrArg N.subtype (show d = t from h)).trans ht)
    · intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      exact b.2
    · rw [List.map_map]
      apply List.pairwise_map.mpr
      exact (List.pairwise_map.mp nd).imp (fun {a b} ne eq => ne ((ker a b).mpr eq))
    · intro a ha
      let z : N := ⟨a,ha⟩
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp ((m (q z)).mpr trivial)
      rw [List.map_map]
      exact List.mem_map.mpr ⟨b,hb,(ker _ _).mp eq⟩

theorem tile_of_normal [Finite G] (gen : N = Subgroup.zpowers (y^2) ⊔
      Subgroup.zpowers ((x⁻¹*y)^2))
    (norm : (x⁻¹*y)^2 ∈ Subgroup.normalizer (Subgroup.zpowers (y^2) : Set G))
    (cx : ((Subgroup.zpowers x).subgroupOf N).Normal) : Tile x y N := by
  let C := (Subgroup.zpowers x).subgroupOf N
  let q := QuotientGroup.mk' C
  have hn : Subgroup.zpowers (y^2) ≤ N := gen ▸ le_sup_left
  have ht : Subgroup.zpowers ((x⁻¹*y)^2) ≤ N := gen ▸ le_sup_right
  let r : N := ⟨y^2,hn (Subgroup.mem_zpowers _)⟩
  let t : N := ⟨(x⁻¹*y)^2,ht (Subgroup.mem_zpowers _)⟩
  refine tile_of_quotient (QuotientGroup.mk'_surjective C) ?_ (r := r) (t := t) rfl rfl ?_
  · intro u v
    rw [eq_comm,← mul_inv_eq_one,← map_inv,← map_mul,fiber_eq]
    exact QuotientGroup.eq_one_iff _
  have rwN : Subgroup.zpowers r = (Subgroup.zpowers (y^2)).subgroupOf N := by
    rw [← Subgroup.map_subtype_inj,Subgroup.map_subgroupOf_eq_of_le hn,
      MonoidHom.map_zpowers]
    rfl
  have hnorm : q t ∈ Subgroup.normalizer (Subgroup.zpowers (q r) : Set (N ⧸ C)) := by
    rw [← MonoidHom.map_zpowers,rwN]
    apply Subgroup.le_normalizer_map
    exact Subgroup.mem_map.mpr ⟨t,Subgroup.le_normalizer_comap N.subtype norm,rfl⟩
  have both : Subgroup.zpowers r ⊔ Subgroup.zpowers t = ⊤ := by
    rw [← Subgroup.map_subtype_inj,Subgroup.map_sup,MonoidHom.map_zpowers,
      MonoidHom.map_zpowers,← MonoidHom.range_eq_map,N.range_subtype]
    exact gen.symm
  let D := q '' ({r,t} : Set N)
  have base : Core.Lists D ((⊥ : Subgroup (N ⧸ C)) : Set (N ⧸ C)) :=
    ⟨[1],by simp,by simp,by simp⟩
  have first : Core.Lists D (Subgroup.zpowers (q r)) := by
    simpa only [bot_sup_eq] using Core.extend_lists base
      (show q r ∈ D from ⟨r,by simp,rfl⟩) (by
       rw [Subgroup.mem_normalizer_iff_map_conj_eq,Subgroup.map_bot])
  have path := Core.extend_lists first (show q t ∈ D from ⟨t,by simp,rfl⟩) hnorm
  rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,← Subgroup.map_sup,both,
    ← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C)] at path
  exact path

end Gillibert.Two
end

section
/-!
The rows can be paired whenever the subgroup generated by y² and
(x⁻¹*y)² is normal, its intersection with ⟨x⟩ is normal, and y is
outside the product. The quotient by this subgroup is dihedral.
-/

open scoped Classical Pointwise
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V G : Type} [Group G] {K N : Subgroup G} {x y : G}

def repeats (x y : G) := Subgroup.zpowers (y^2) ⊔ Subgroup.zpowers ((x⁻¹*y)^2)

theorem split_repeats [Finite G] (gen : K = Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    (rep : N = repeats x y) (ny : y ∈ Subgroup.normalizer (N : Set G)) (w : G) :
    w ∈ K ↔ w ∈ Subgroup.zpowers x ⊔ N ∨ w*y⁻¹ ∈ Subgroup.zpowers x ⊔ N := by
  let B := Subgroup.zpowers x ⊔ N
  have nb : N ≤ B := le_sup_right
  have xb : x ∈ B := (show Subgroup.zpowers x ≤ B from le_sup_left) (Subgroup.mem_zpowers _)
  have xk : x ∈ K := (show Subgroup.zpowers x ≤ K from gen ▸ le_sup_left) (Subgroup.mem_zpowers _)
  have yk : y ∈ K := (show Subgroup.zpowers y ≤ K from gen ▸ le_sup_right) (Subgroup.mem_zpowers _)
  have yn : y^2 ∈ N := (show Subgroup.zpowers (y^2) ≤ N from rep ▸ le_sup_left)
    (Subgroup.mem_zpowers _)
  have zn : (x⁻¹*y)^2 ∈ N := (show Subgroup.zpowers ((x⁻¹*y)^2) ≤ N from rep ▸ le_sup_right)
    (Subgroup.mem_zpowers _)
  have bk : B ≤ K := by
    refine sup_le (Subgroup.zpowers_le.mpr xk) ?_
    rw [rep,repeats]
    exact sup_le (Subgroup.zpowers_le.mpr (K.pow_mem yk _))
      (Subgroup.zpowers_le.mpr (K.pow_mem (K.mul_mem (K.inv_mem xk) yk) _))
  have norm : B ≤ B.comap (MulAut.conj y).toMonoidHom := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      change y*x*y⁻¹ ∈ B
      have e : y*x*y⁻¹ = (x*(x⁻¹*y)^2*(y^2)⁻¹)⁻¹ := by rw [pow_two,pow_two];group
      rw [e]
      exact B.inv_mem (B.mul_mem (B.mul_mem xb (nb zn)) (B.inv_mem (nb yn)))
    · intro u hu
      exact nb ((Subgroup.mem_normalizer_iff.mp ny _).mp hu)
  let U := {z : G | z ∈ B ∨ z*y⁻¹ ∈ B}
  constructor
  · intro hw
    rw [gen] at hw
    refine Core.cover_of_closed (U := U) (Or.inl B.one_mem) ?_ ?_ hw
    · intro u hu v hv
      have ub : u ∈ B := (show Subgroup.zpowers x ≤ B from le_sup_left) hu
      exact Or.imp (B.mul_mem ub) (fun h => by rw [mul_assoc];exact B.mul_mem ub h) hv
    · intro v hv
      rcases hv with h|h
      · exact Or.inr (norm h)
      · have d : y*(v*y⁻¹)*y⁻¹ ∈ B := norm h
        exact Or.inl (by simpa [pow_two,mul_assoc] using B.mul_mem d (nb yn))
  · rintro (h|h)
    · exact bk h
    · simpa using K.mul_mem (bk h) yk

theorem DoubleCycle.path_square [Finite G] [DecidableEq V]
    {Γ : SimpleGraph V} {L R : G → V}
    (d : DoubleCycle Γ K L R x y)
    (cover : ∀ v, ∃ t ∈ K, v = L t ∨ v = R t)
    (gen : K = Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    (rep : N = repeats x y)
    (norm : K ≤ Subgroup.normalizer (N : Set G))
    (cross : K ≤ Subgroup.normalizer (↑(Subgroup.zpowers x ⊓ N : Subgroup G) : Set G))
    (turn : (x⁻¹*y)^2 ∈ Subgroup.normalizer (Subgroup.zpowers (y^2) : Set G))
    (out : y ∉ Subgroup.zpowers x ⊔ N) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let A := Subgroup.zpowers x
  let B := A ⊔ N
  have xk := d.gen
  have yk : y ∈ K := (show Subgroup.zpowers y ≤ K from gen ▸ le_sup_right) (Subgroup.mem_zpowers _)
  have nk : N ≤ K := by
    rw [rep,repeats]
    exact sup_le (Subgroup.zpowers_le.mpr (K.pow_mem yk _))
      (Subgroup.zpowers_le.mpr (K.pow_mem (K.mul_mem (K.inv_mem xk) yk) _))
  have tile := tile_of_normal (x := x) (y := y) rep turn
    (Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mpr (nk.trans cross))
  have distinct (u : G) (hu : u ∈ N) (v : G) (hv : v ∈ N) :
      fiber x u ≠ fiber x (y*v) := by
    intro e
    have mem : y*v*u⁻¹ ∈ A := (fiber_eq _ _ _).mp e
    have nb : N ≤ B := le_sup_right
    have ab : A ≤ B := le_sup_left
    exact out (by simpa using B.mul_mem (B.mul_mem (ab mem) (nb hu)) (B.inv_mem (nb hv)))
  have same (u : G) (hu : u ∈ N) (v : G) (hv : v ∈ N) :
      fiber x (y*u) = fiber x (y*v) ↔ fiber x u = fiber x v := by
    have h := N.mul_mem hv (N.inv_mem hu)
    have h' := (Subgroup.mem_normalizer_iff.mp (norm yk) _).mp h
    have z := Subgroup.mem_normalizer_iff.mp (cross yk) (v*u⁻¹)
    simp only [Subgroup.mem_inf,h,h',and_true] at z
    rw [fiber_eq,fiber_eq,mul_inv_rev,← mul_assoc,mul_assoc y v]
    exact z.symm
  have span (w : G) : w ∈ K ↔ ∃ u ∈ N, fiber x w = fiber x u ∨ fiber x w = fiber x (y*u) := by
    rw [split_repeats gen rep (norm yk)]
    change w ∈ (↑B : Set G) ∨ w*y⁻¹ ∈ (↑B : Set G) ↔ _
    rw [Subgroup.coe_mul_of_left_le_normalizer_right A N (Subgroup.zpowers_le.mpr (norm xk))]
    constructor
    · rintro (⟨a,ha,u,hu,e⟩|⟨a,ha,u,hu,e⟩)
      · refine ⟨u,hu,Or.inl ?_⟩
        rw [eq_comm,fiber_eq,← e,mul_inv_cancel_right]
        exact ha
      · have h : y⁻¹*u*y ∈ N := by
          simpa using (Subgroup.mem_normalizer_iff.mp
            ((Subgroup.normalizer (N : Set G)).inv_mem (norm yk)) _).mp hu
        refine ⟨_,h,Or.inr ?_⟩
        rw [eq_comm,fiber_eq,show w = a*u*y from (eq_mul_inv_iff_mul_eq.mp e).symm]
        rw [show a*u*y*(y*(y⁻¹*u*y))⁻¹ = a by group]
        exact ha
    · rintro ⟨u,hu,e|e⟩
      · exact Or.inl ⟨w*u⁻¹,(fiber_eq _ _ _).mp e.symm,u,hu,inv_mul_cancel_right _ _⟩
      · exact Or.inr ⟨w*(y*u)⁻¹,(fiber_eq _ _ _).mp e.symm,
          y*u*y⁻¹,(Subgroup.mem_normalizer_iff.mp (norm yk) _).mp hu,by group⟩
  obtain ⟨l,ch,nd,sp⟩ := tile.paired distinct same span
  exact d.path_by_pairs cover l ch nd sp

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {K : Subgroup G} {x y : G}

def squareGroup (x y : G) := Subgroup.zpowers (x^2) ⊔ repeats x y

structure SquareData (K : Subgroup G) (x y : G) : Prop where
  gen : K = Subgroup.zpowers x ⊔ Subgroup.zpowers y
  first : NormalCycle K (x^2)
  second : NormalCycle K (y^2)
  third : NormalCycle K ((x⁻¹*y)^2)

theorem power_fork {u : G} (h : u ∈ Subgroup.zpowers x) :
    u ∈ Subgroup.zpowers (x^2) ∨ x⁻¹*u ∈ Subgroup.zpowers (x^2) := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rcases (show i = 2*(i/2) ∨ i = 1+2*(i/2) by omega) with e|e
  · exact Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨i/2,by rw [← zpow_natCast,← zpow_mul];exact congrArg (x ^ ·) e.symm⟩)
  · apply Or.inr
    refine Subgroup.mem_zpowers_iff.mpr ⟨i/2,?_⟩
    rw [← zpow_natCast,← zpow_mul,← zpow_neg_one x,← zpow_add]
    exact congrArg (x ^ ·) (show (↑(2:ℕ) : ℤ)*(i/2) = -1+i by omega)

namespace SquareData

theorem mem_x (h : SquareData K x y) : x ∈ K :=
  h.gen.ge ((show Subgroup.zpowers x ≤ _ from le_sup_left) (Subgroup.mem_zpowers _))

theorem mem_y (h : SquareData K x y) : y ∈ K :=
  h.gen.ge ((show Subgroup.zpowers y ≤ _ from le_sup_right) (Subgroup.mem_zpowers _))

theorem norm (h : SquareData K x y) : K ≤ Subgroup.normalizer (repeats x y : Set G) :=
  (le_inf (show K ≤ _ from h.second) (show K ≤ _ from h.third)).trans
    (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)

theorem normal (h : SquareData K x y) : K ≤ Subgroup.normalizer (squareGroup x y : Set G) :=
  (le_inf (show K ≤ _ from h.first) h.norm).trans
    (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)

theorem cross (h : SquareData K x y) (out : x ∉ squareGroup x y) :
    K ≤ Subgroup.normalizer (↑(Subgroup.zpowers x ⊓ repeats x y : Subgroup G) : Set G) := by
  have eq : Subgroup.zpowers x ⊓ repeats x y =
      Subgroup.zpowers (x^2) ⊓ repeats x y := by
    refine le_antisymm ?_ (inf_le_inf (Subgroup.zpowers_le.mpr
      ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) 2)) le_rfl)
    rintro u ⟨hu,hw⟩
    rcases power_fork hu with even|odd
    · exact ⟨even,hw⟩
    have e : x⁻¹*u ∈ squareGroup x y := (show Subgroup.zpowers (x^2) ≤ _ from le_sup_left) odd
    have w : u ∈ squareGroup x y := (show repeats x y ≤ _ from le_sup_right) hw
    have s := (squareGroup x y).mul_mem w ((squareGroup x y).inv_mem e)
    exact (out (by simpa using s)).elim
  rw [eq]
  exact (le_inf (show K ≤ _ from h.first) h.norm).trans Subgroup.inf_normalizer_le_normalizer_inf

theorem y_fork (h : SquareData K x y) (inside : y ∈ Subgroup.zpowers x ⊔ repeats x y) :
    y ∈ squareGroup x y ∨ x⁻¹*y ∈ squareGroup x y := by
  change y ∈ (↑(Subgroup.zpowers x ⊔ repeats x y : Subgroup G) : Set G) at inside
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (Subgroup.zpowers_le.mpr
    (h.norm h.mem_x))] at inside
  obtain ⟨u,hu,v,hv,e⟩ := inside
  change u*v = y at e
  have a : Subgroup.zpowers (x^2) ≤ squareGroup x y := le_sup_left
  have b : repeats x y ≤ squareGroup x y := le_sup_right
  rcases power_fork hu with even|odd
  · exact Or.inl (e ▸ (squareGroup x y).mul_mem (a even) (b hv))
  · exact Or.inr (by simpa only [mul_assoc,e] using (squareGroup x y).mul_mem (a odd) (b hv))

theorem cube_inside [Finite G] (h : SquareData K x y) {a : G} (ha : a ∈ K)
    (cube : a^3 = 1) : a ∈ Subgroup.zpowers x ⊔ repeats x y := by
  let B := Subgroup.zpowers x ⊔ repeats x y
  have parts (w : G) (hw : w ∈ K) : w ∈ B ∨ w*y⁻¹ ∈ B :=
    (split_repeats h.gen rfl (h.norm h.mem_y) w).mp hw
  rcases parts a ha with t|t
  · exact t
  rcases parts _ (K.mul_mem ha ha) with s|s
  · rw [cube_mul cube] at s
    exact B.inv_mem_iff.mp s
  · have eq : a*a*y⁻¹*(a*y⁻¹)⁻¹ = a := by group
    exact eq ▸ B.mul_mem s (B.inv_mem t)

end SquareData
end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {K : Subgroup G} {x y : G}

theorem SquareData.from_rotation (gen : K = Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    {a : G} (norm : a ∈ Subgroup.normalizer (K : Set G))
    (rot : a*x*a⁻¹ = y*x⁻¹) (rev : a*y*a⁻¹ = x⁻¹)
    (first : NormalCycle K (x^2)) : SquareData K x y := by
  refine ⟨gen,first,?_,?_⟩
  · have eq : a⁻¹*x^2*(a⁻¹)⁻¹ = (y^2)⁻¹ := by
      rw [← conj_pow,← show (a*y*a⁻¹)⁻¹ = x by rw [rev,inv_inv]]
      rw [pow_two,pow_two]
      group
    have d := first.stable ((Subgroup.normalizer (K : Set G)).inv_mem norm)
    rw [eq] at d
    simpa using d.inv
  · have xk : x ∈ K := (show Subgroup.zpowers x ≤ K from gen ▸ le_sup_left) (Subgroup.mem_zpowers _)
    have h : x⁻¹*a ∈ Subgroup.normalizer (K : Set G) :=
      (Subgroup.normalizer (K : Set G)).mul_mem (Subgroup.le_normalizer (K.inv_mem xk)) norm
    have eq : x⁻¹*a*x^2*(x⁻¹*a)⁻¹ = (x⁻¹*y)^2 := by
      rw [← conj_pow,show x⁻¹*a*x*(x⁻¹*a)⁻¹ = x⁻¹*(a*x*a⁻¹)*x by group,rot]
      group
    exact eq ▸ first.stable h

theorem SquareData.collapse (h : SquareData K x y) {a : G}
    (rot : a*x*a⁻¹ = y*x⁻¹) (rev : a*y*a⁻¹ = x⁻¹)
    (hit : x ∈ squareGroup x y ∨ y ∈ squareGroup x y ∨ x⁻¹*y ∈ squareGroup x y) :
    Group.IsNilpotent K := by
  let D := squareGroup x y
  let f := (MulAut.conj a).toMonoidHom
  have fx : f x = y*x⁻¹ := rot
  have fy : f y = x⁻¹ := rev
  have fz : f (x⁻¹*y) = x*y⁻¹*x⁻¹ := by rw [map_mul,map_inv,fx,fy];group
  have cx : x^2 ∈ D := (show Subgroup.zpowers (x^2) ≤ D from le_sup_left) (Subgroup.mem_zpowers _)
  have cy : y^2 ∈ D := (show Subgroup.zpowers (y^2) ≤ D from (show Subgroup.zpowers (y^2) ≤ repeats x y from le_sup_left).trans le_sup_right)
    (Subgroup.mem_zpowers _)
  have cz : (x⁻¹*y)^2 ∈ D := (show Subgroup.zpowers ((x⁻¹*y)^2) ≤ D from
    (show Subgroup.zpowers ((x⁻¹*y)^2) ≤ repeats x y from le_sup_right).trans le_sup_right) (Subgroup.mem_zpowers _)
  have nx := Subgroup.mem_normalizer_iff.mp (h.normal h.mem_x)
  have stay : D ≤ D.comap f := by
    refine sup_le (Subgroup.zpowers_le.mpr ?_) (sup_le (Subgroup.zpowers_le.mpr ?_)
      (Subgroup.zpowers_le.mpr ?_))
    · change f (x^2) ∈ D
      rw [map_pow,fx,show (y*x⁻¹)^2 = x*(x⁻¹*y)^2*x⁻¹ by rw [pow_two,pow_two];group]
      exact (nx _).mp cz
    · change f (y^2) ∈ D
      rw [map_pow,fy,inv_pow]
      exact D.inv_mem cx
    · change f ((x⁻¹*y)^2) ∈ D
      rw [map_pow,fz,conj_pow,inv_pow]
      exact (nx _).mp (D.inv_mem cy)
  have iy : y ∈ D := by
    rcases hit with u|u|u
    · have hfx : f x ∈ D := stay u
      rw [fx] at hfx
      simpa using D.mul_mem hfx u
    · exact u
    · have hfz : f (x⁻¹*y) ∈ D := stay u
      rw [fz] at hfz
      exact D.inv_mem_iff.mp ((nx _).mpr hfz)
  have ix : x ∈ D := D.inv_mem_iff.mp (fy ▸ (show f y ∈ D from stay iy))
  have eq : K = D := by
    apply le_antisymm
    · exact h.gen.le.trans (sup_le (Subgroup.zpowers_le.mpr ix) (Subgroup.zpowers_le.mpr iy))
    · exact sup_le (Subgroup.zpowers_le.mpr (K.pow_mem h.mem_x 2))
        (sup_le (Subgroup.zpowers_le.mpr (K.pow_mem h.mem_y 2))
          (Subgroup.zpowers_le.mpr (K.pow_mem (K.mul_mem (K.inv_mem h.mem_x) h.mem_y) 2)))
  exact nil_of_normal_cycles eq h.first h.second h.third

end Gillibert.Two
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section

abbrev Color := Fin 3
variable {A : Type} [AddCommGroup A] (d : Color → A)

def total := d 0 + d 1 + d 2
def cost (l : List Color) : A := (l.map d).sum

structure Good (l : List Color) : Prop where
  start : l.head? = some 2
  stop : l.getLast? = some 2
  next : l.IsChain (· ≠ ·)

def Spell (m : ℕ) (u : A) :=
  ∃ l : List Color, Good l ∧ l.length + 1 = m ∧ cost d l = u

theorem extend {m : ℕ} {u : A} (h : Spell d m u) :
    Spell d (m+3) (u + total d) := by
  obtain ⟨l,g,e,rfl⟩ := h
  refine ⟨l ++ [0,1,2], ⟨?_,?_,?_⟩, ?_, ?_⟩
  · rw [List.head?_append,g.start]; rfl
  · rw [List.getLast?_append]; rfl
  · apply g.next.append (by decide)
    simp [g.stop]
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp [cost,total,add_assoc]

theorem two (k : ℕ) : Spell d (3*k+2) (k • total d + d 2) := by
  induction k with
  | zero =>
    exact ⟨[2],⟨rfl,rfl,by decide⟩,rfl,by simp [cost]⟩
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [succ_nsmul]; abel

theorem one (k : ℕ) : Spell d (3*(k+2)+1) ((k+2) • total d) := by
  induction k with
  | zero =>
    refine ⟨[2,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
    simp [cost,two_nsmul,total]
    abel
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [show k.succ+2=k+2+1 by omega,succ_nsmul]

def rules (m : ℕ) := m % 3 = 2 ∨ (m % 3 = 1 ∧ 7 ≤ m)

theorem spelling {m : ℕ} (possible : rules m) (zero : m • total d = 0) :
    ∃ (l : List Color), Good l ∧ l.length+1 = m ∧
      (3 • (cost d l + d 0) = d 2 + d 0 - 2 • d 1 ∨
       3 • (cost d l + d 0) = 2 • d 0 - d 1 - d 2) := by
  rcases possible with h | h
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*k+2 := ⟨m/3,by omega⟩
    obtain ⟨l,g,e,r⟩ := two d k
    refine ⟨l,g,e,.inl ?_⟩
    rw [add_smul,mul_smul] at zero
    rw [r,smul_add,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*(k+2)+1 := ⟨m/3-2,by omega⟩
    obtain ⟨l,g,e,r⟩ := one d k
    refine ⟨l,g,e,.inr ?_⟩
    rw [add_smul,mul_smul,one_smul] at zero
    rw [r,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

structure Rotates : Prop where
  spans : ∀ H : AddSubgroup A, (∀ i, d i ∈ H) → H = ⊤
  turn : ∃ f : A →+ A, f (d 0) = d 1 ∧ f (d 1) = d 2 ∧ f (d 2) = d 0

def base : AddSubgroup A := AddSubgroup.closure {d 0 - d 1, d 1 - d 2}
def layer := QuotientAddGroup.mk' (base d)
def width := addOrderOf (layer d (d 0))

theorem kill (x : A) : layer d x = 0 ↔ x ∈ base d :=
  QuotientAddGroup.eq_zero_iff _

theorem equal (i : Color) : layer d (d i) = layer d (d 0) := by
  have f : layer d (d 0) = layer d (d 1) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  have g : layer d (d 1) = layer d (d 2) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  fin_cases i
  · rfl
  · exact f.symm
  · exact (f.trans g).symm

theorem period_sum (h : Rotates d) : width d • total d = 0 := by
  obtain ⟨f,r,s,t⟩ := h.turn
  let g : A →+ A := AddMonoidHom.id A + f + f.comp f
  have g0 : g (d 0) = total d := by simp [g,r,s,total]
  have sub : base d ≤ g.ker := by
    rw [base,AddSubgroup.closure_le]
    intro x hx
    change x ∈ g.ker
    rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl <;>
      rw [AddMonoidHom.mem_ker,map_sub] <;> simp [g,r,s,t] <;> abel
  have mem : width d • d 0 ∈ base d := by
    rw [← kill,map_nsmul,width,addOrderOf_nsmul_eq_zero]
  rw [← g0,← map_nsmul]
  exact sub mem

theorem residue_cost (l : List Color) :
    layer d (cost d l) = l.length • layer d (d 0) := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    rw [show cost d (i::l) = d i + cost d l by simp [cost],
      map_add,equal d i,ih,List.length_cons,succ_nsmul,add_comm]

def Moves (u v x y : A) : Prop := y = x + u ∨ y = x + v

theorem march [Finite A] (N : AddSubgroup A) (u v : A) (hu : u ∈ N) (hv : v ∈ N)
    (gen : ∀ H : AddSubgroup A, u ∈ H → v ∈ H → N ≤ H) :
    ∃ r : List A, r.Nodup ∧ r.IsChain (Moves u v) ∧ ∀ x, x ∈ r ↔ x ∈ N := by
  let K := AddSubgroup.toSubgroup N
  let C := ({Multiplicative.ofAdd u, Multiplicative.ofAdd v} : Set (Multiplicative A))
  have sub : C ⊆ K := by
    rintro x (rfl|rfl)
    · exact hu
    · exact hv
  obtain ⟨l,nd,ch,h⟩ := Core.lists_of_chain K C sub (by
    intro L lt
    have le : ∃ c ∈ C, c ∉ L := by
      by_contra! e
      exact lt.not_ge (show N ≤ AddSubgroup.toSubgroup.symm L from
        gen _ (e (Multiplicative.ofAdd u) (by simp [C])) (e (Multiplicative.ofAdd v) (by simp [C])))
    obtain ⟨c,hc,cn⟩ := le
    exact ⟨c,hc,cn,Subgroup.mem_normalizer_iff.mpr (fun z => by
      rw [mul_comm c z,mul_inv_cancel_right])⟩)
  refine ⟨l.map Multiplicative.toAdd,nd.map Multiplicative.toAdd.injective,?_,?_⟩
  · rw [List.isChain_map]
    apply ch.imp
    rintro x y ⟨c,hc,rfl⟩
    rcases (show c = Multiplicative.ofAdd u ∨ c = Multiplicative.ofAdd v by simpa [C] using hc)
      with rfl | rfl
    · exact .inl (add_comm _ _)
    · exact .inr (add_comm _ _)
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (h z).mp hz
    · intro hx
      exact ⟨Multiplicative.ofAdd x,(h _).mpr hx,rfl⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def offsets : List Color → List A
  | [] => [0]
  | i::l => 0 :: (offsets l).map (d i + ·)

theorem progression (l : List Color) :
    (offsets d l).map (layer d) =
      (List.range (l.length+1)).map fun i : ℕ => i • layer d (d 0) := by
  induction l with
  | nil => simp [offsets]
  | cons i l ih =>
    rw [offsets,List.map_cons,List.map_map,map_zero,List.length_cons,
      List.range_succ_eq_map,List.map_cons,List.map_map,zero_smul]
    have e : layer d ∘ (d i + ·) = (layer d (d 0) + ·) ∘ layer d := by
      ext x
      simp only [Function.comp_apply,map_add,equal d i]
    rw [e,← List.map_map,ih,List.map_map]
    congr 2
    ext x
    simp [succ_nsmul,add_comm]

theorem fresh (l : List Color) (len : l.length+1 = width d) :
    ((offsets d l).map (layer d)).Nodup := by
  rw [progression,len]
  apply List.nodup_range.map_on
  intro i hi j hj eq
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  unfold width at a b
  simpa only [nsmul_inj_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using eq

theorem reach [Finite A] (h : Rotates d) (x : A) :
    ∃ k : ℕ, k < width d ∧ k • layer d (d 0) = layer d x := by
  let L := (AddSubgroup.zmultiples (layer d (d 0))).comap (layer d)
  have gen : L = ⊤ := by
    apply h.spans
    intro i
    change layer d (d i) ∈ AddSubgroup.zmultiples (layer d (d 0))
    rw [equal d i]
    exact AddSubgroup.mem_zmultiples _
  have hx : x ∈ L := by rw [gen]; trivial
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (show layer d x ∈ AddSubgroup.zmultiples (layer d (d 0)) from hx)
  have pos : 0 < (width d : ℤ) := by exact_mod_cast addOrderOf_pos (layer d (d 0))
  have low := Int.emod_nonneg i (ne_of_gt pos)
  have high := Int.emod_lt_of_pos i pos
  refine ⟨(i % width d).toNat,by omega,?_⟩
  rw [← hi,← natCast_zsmul,Int.toNat_of_nonneg low]
  have e : (width d : ℤ) • layer d (d 0) = 0 := by
    rw [natCast_zsmul,width,addOrderOf_nsmul_eq_zero]
  symm
  calc
    i • layer d (d 0) =
      (i % width d + (width d : ℤ) * (i / width d)) • layer d (d 0) := by
        rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]

theorem cover [Finite A] (h : Rotates d) (l : List Color) (len : l.length+1 = width d)
    (x : A) : ∃ t ∈ offsets d l, x - t ∈ base d := by
  obtain ⟨k,hk,e⟩ := reach d h x
  have hx : layer d x ∈ (offsets d l).map (layer d) := by
    rw [progression,len]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,e⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
  exact ⟨t,ht,by rw [← kill,map_sub,et,sub_self]⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem gains {z : A} (triple :
    3 • (z + d 0) = d 2 + d 0 - 2 • d 1 ∨
    3 • (z + d 0) = 2 • d 0 - d 1 - d 2)
    (H : AddSubgroup A) (a : z + d 0 ∈ H) (b : z + d 1 ∈ H) :
    base d ≤ H := by
  have diff : d 0 - d 1 ∈ H := by simpa using H.sub_mem a b
  have m := H.nsmul_mem a 3
  have e : d 1 - d 2 ∈ H := by
    rcases triple with t | t
    · convert H.sub_mem diff m using 1
      rw [t]; abel
    · convert H.sub_mem m (H.nsmul_mem diff 2) using 1
      rw [t]; abel
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact diff
  · exact e

def Guide (l : List Color) (r : List A) : Prop :=
  r.Nodup ∧ r.IsChain (Moves (cost d l + d 0) (cost d l + d 1)) ∧ ∀ x, x ∈ r ↔ x ∈ base d

theorem guides [Finite A] (h : Rotates d) (possible : rules (width d)) :
    ∃ (l : List Color) (r : List A), Good l ∧ l.length+1 = width d ∧ Guide d l r := by
  obtain ⟨l,g,e,t⟩ := spelling d possible (period_sum d h)
  have inBase (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,nd,ch,span⟩ := march (base d) _ _ (inBase 0) (inBase 1) (gains d t)
  exact ⟨l,r,g,e,nd,ch,span⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def Link (a b : Color × A) : Prop := a.1 ≠ b.1 ∧ b.2 = a.2 + d b.1

def part : List Color → Color → A → List (Color × A)
  | [], i, x => [(i,x)]
  | j::l, i, x => (i,x) :: part l j (x+d j)

theorem part_first (l : List Color) (i : Color) (x : A) :
    (part d l i x).head? = some (i,x) := by cases l <;> rfl

theorem part_last (l : List Color) (i : Color) (x : A) :
    (part d l i x).getLast? = some ((i::l).getLast (by simp), x + cost d l) := by
  induction l generalizing i x with
  | nil => simp [part,cost]
  | cons j l ih =>
    rw [part,List.getLast?_cons,ih]
    simp [cost,add_assoc]

theorem part_values (l : List Color) (i : Color) (x : A) :
    (part d l i x).map Prod.snd = (offsets d l).map (x + ·) := by
  induction l generalizing i x with
  | nil => simp [part,offsets]
  | cons j l ih =>
    simp [part,offsets,ih,Function.comp_def,add_assoc]

theorem part_chain (l : List Color) (i : Color) (x : A)
    (ch : (i::l).IsChain (· ≠ ·)) : (part d l i x).IsChain (Link d) := by
  induction l generalizing i x with
  | nil => simp [part]
  | cons j l ih =>
    rw [part]
    apply List.isChain_cons.mpr
    refine ⟨?_,ih _ _ ch.of_cons⟩
    intro w hw
    rw [part_first,Option.mem_def,Option.some.injEq] at hw
    subst w
    exact ⟨ch.rel,rfl⟩

theorem Good.prepend {l : List Color} (g : Good l) {i : Color} (n : i ≠ 2) :
    (i::l).IsChain (· ≠ ·) := by
  apply List.isChain_cons.mpr
  simpa [g.start] using And.intro n g.next

theorem stop {l : List Color} (g : Good l) (i : Color) (x : A) :
    (part d l i x).getLast? = some (2, x + cost d l) := by
  rw [part_last]
  suffices (i::l).getLast (by simp) = 2 by simp [this]
  apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast]
  simp [List.getLast?_cons,g.stop]

def values (l : List Color) (r : List A) : List A :=
  r.flatMap fun x => (offsets d l).map (x+·)

theorem visit {l : List Color} (g : Good l)
    (x : A) (r : List A) (ch : (x::r).IsChain (Moves (cost d l + d 0) (cost d l + d 1)))
    (i : Color) (start : i ≠ 2) :
    ∃ w : List (Color × A), w.head? = some (i,x) ∧
      w.IsChain (Link d) ∧ w.map Prod.snd = values d l (x::r) := by
  induction r generalizing i x with
  | nil =>
    exact ⟨part d l i x,part_first _ _ _ _,part_chain _ _ _ _ (g.prepend start),
      by simp [values,part_values]⟩
  | cons y r ih =>
    obtain ⟨j,n,e⟩ : ∃ j : Color, j ≠ 2 ∧ y = x + (cost d l + d j) := by
      rcases (show Moves _ _ _ _ from ch.rel) with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
    obtain ⟨z,head,tail,eq⟩ := ih _ ch.of_cons j n
    refine ⟨part d l i x ++ z,?_,?_,?_⟩
    · rw [List.head?_append,part_first]; rfl
    · apply (part_chain d _ _ _ (g.prepend start)).append tail
      intro a ha b hb
      rw [stop _ g,Option.mem_def,Option.some.injEq] at ha
      rw [head,Option.mem_def,Option.some.injEq] at hb
      subst a b
      exact ⟨Ne.symm n,e.trans (add_assoc _ _ _).symm⟩
    · rw [List.map_append,part_values,eq]
      rfl

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem no_repeat {l : List Color} {r : List A} (len : l.length+1 = width d)
    (m : Guide d l r) : (values d l r).Nodup := by
  obtain ⟨nd,_,mem⟩ := m
  have n := fresh d l len
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (List.Nodup.of_map _ n).map (fun _ _ h => add_left_cancel h),?_⟩
  apply nd.imp_of_mem
  intro x y hx hy ne
  apply List.disjoint_left.mpr
  intro z a b
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp b
  have t := congrArg (layer d) eq
  have kx := (kill d x).mpr ((mem x).mp hx)
  have ky := (kill d y).mpr ((mem y).mp hy)
  simp only [map_add,kx,ky,zero_add] at t
  have e := List.inj_on_of_nodup_map n hv hu t
  subst v
  exact ne (add_right_cancel eq.symm)

def Trace : Prop :=
  ∃ w : List (Color × A), w.IsChain (Link d) ∧ (w.map Prod.snd).Nodup ∧
    ∀ x : A, x ∈ w.map Prod.snd

theorem following [Finite A] (h : Rotates d) {l : List Color} {r : List A} (g : Good l)
    (len : l.length+1 = width d) (m : Guide d l r) : Trace d := by
  have n := no_repeat d len m
  obtain ⟨_,ch,mem⟩ := m
  cases r with
  | nil => exact (List.not_mem_nil ((mem 0).mpr (base d).zero_mem)).elim
  | cons u r =>
    obtain ⟨w,_,step,eq⟩ := visit d g u r ch 0 (by decide)
    refine ⟨w,step,eq.symm ▸ n,?_⟩
    intro x
    obtain ⟨t,ht,inside⟩ := cover d h l len x
    rw [eq,values,List.mem_flatMap]
    exact ⟨x-t,(mem _).mpr inside,List.mem_map.mpr ⟨t,ht,sub_add_cancel _ _⟩⟩

theorem order [Finite A] (h : Rotates d) (possible : rules (width d)) : Trace d := by
  obtain ⟨_,_,g,len,m⟩ := guides d h possible
  exact following d h g len m


end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem signs (k : ℕ) :
    Spell d (3*(k+3)) ((k+3) • total d + (d 0 - d 2) - d 0) ∧
    Spell d (3*(k+3)) ((k+3) • total d - (d 0 - d 2) - d 0) := by
  induction k with
  | zero =>
    constructor
    · refine ⟨[2,0,1,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
    · refine ⟨[2,1,2,1,2,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
  | succ k h =>
    constructor
    · convert extend d h.1 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel
    · convert extend d h.2 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel

theorem basis (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : d 0 - d 2 ∈ H) :
    base d ≤ H := by
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact f
  · exact (show d 1 - d 2 ∈ H by
      convert H.sub_mem g f using 1; abel)

def small : AddSubgroup A := AddSubgroup.closure {d 0 - d 1,3 • (d 0 - d 2)}

theorem small_le (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : 3 • (d 0 - d 2) ∈ H) :
    small d ≤ H := by
  rw [small,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=3 • (d 0 - d 2) by simpa using hx) with rfl|rfl
  · exact f
  · exact g

theorem residues {t : A} (h : t ∈ base d) :
    t ∈ small d ∨ t - (d 0 - d 2) ∈ small d ∨ t + (d 0 - d 2) ∈ small d := by
  let e := d 0 - d 2
  let M := small d
  have g : 3 • e ∈ M := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let H : AddSubgroup A := {
    carrier := {x | x ∈ M ∨ x-e ∈ M ∨ x+e ∈ M}
    zero_mem' := .inl M.zero_mem
    neg_mem' := by
      rintro x (a|a|a)
      · exact .inl (M.neg_mem a)
      · right; right
        convert M.neg_mem a using 1; abel
      · right; left
        convert M.neg_mem a using 1; abel
    add_mem' := by
      rintro x y (a|a|a) (b|b|b)
      · exact .inl (M.add_mem a b)
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem (M.add_mem a b) g using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.sub_mem (M.add_mem a b) g using 1; abel }
  have le : base d ≤ H :=
    basis d H (.inl (AddSubgroup.subset_closure (Set.mem_insert _ _)))
      (.inr (.inl (show e - e ∈ M by rw [sub_self]; exact M.zero_mem)))
  exact le h

def Able (u : A) := ∀ H : AddSubgroup A, u ∈ H → d 0 - d 1 ∈ H → base d ≤ H

theorem viable {t : A} (h : t ∈ base d) (low : 3 • t = 0) :
    Able d (t + (d 0 - d 2)) ∨ Able d (t - (d 0 - d 2)) := by
  let e := d 0 - d 2
  rcases residues d h with z|z|z
  · left
    intro H a f
    have le : small d ≤ H := small_le d H f (by simpa [smul_add,low] using H.nsmul_mem a 3)
    refine basis d H f ?_
    convert H.sub_mem a (le z) using 1; abel
  · left
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_add,low,e] using H.nsmul_mem a 3
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem a (le z)) using 1
    unfold e; abel
  · right
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_sub,low,e] using H.neg_mem (H.nsmul_mem a 3)
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem (le z) a) using 1
    unfold e; abel

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem at_base (k : ℕ) (e : width d = 3*k) : k • total d ∈ base d := by
  rw [← kill,map_nsmul,total,map_add,map_add,equal d 1,equal d 2]
  have z : (3*k) • layer d (d 0) = 0 := by
    rw [← e,width,addOrderOf_nsmul_eq_zero]
  rw [Nat.mul_comm,mul_smul] at z
  convert z using 1
  abel

theorem from_able [Finite A] (h : Rotates d) {u : A}
    (p : Spell d (width d) (u-d 0)) (gen : Able d u) : Trace d := by
  obtain ⟨l,g,e,price⟩ := p
  have inside (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,n,c,m⟩ := march (base d) _ _ (inside 0) (inside 1) (by
    intro H a b
    apply gen
    · simpa only [price,sub_add_cancel] using a
    · simpa using H.sub_mem a b)
  exact following d h g e (r := r) ⟨n,c,m⟩

theorem long_threes [Finite A] (h : Rotates d) (k : ℕ) (e : width d = 3*(k+3)) :
    Trace d := by
  have t := period_sum d h
  rw [e,mul_smul] at t
  obtain ⟨p,q⟩ := signs d k
  rw [← e] at p q
  exact (viable d (at_base d _ e) t).elim (from_able d h p) (from_able d h q)

theorem trace [Finite A] (h : Rotates d) (ok : width d = 2 ∨ width d = 5 ∨ 7 ≤ width d) :
    Trace d := by
  by_cases r : rules (width d)
  · exact order d h r
  unfold rules at r
  exact long_threes d h (width d / 3 - 3) (by omega)


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

def raw (x y : G) (i : Color) : G := (x^i.val)⁻¹ * (y*x) * x^i.val
def domain (x y : G) : Subgroup G :=
  Subgroup.closure (insert (x^3) (Set.range (raw x y)))
def inner (x y : G) : Subgroup G :=
  Subgroup.closure {x^3, raw x y 0 * (raw x y 1)⁻¹, raw x y 1 * (raw x y 2)⁻¹}

variable (x y : G)

theorem raw_zero : raw x y 0 = y*x := by simp [raw]
theorem cube : x^3 ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert _ _)
theorem inside (i : Color) : raw x y i ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self _))
theorem start : y*x ∈ domain x y := raw_zero x y ▸ inside x y 0

def pivot (i : Color) : domain x y := ⟨_,inside x y i⟩
def root : domain x y := ⟨_,cube x y⟩

theorem domain_sub {H : Subgroup G} (hx : x ∈ H) (hy : y ∈ H) : domain x y ≤ H := by
  rw [domain,Subgroup.closure_le]
  rintro a (rfl|⟨i,rfl⟩)
  · exact H.pow_mem hx 3
  · exact H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hx _)) (H.mul_mem hy hx)) (H.pow_mem hx _)

theorem norm : x⁻¹ ∈ Subgroup.normalizer (domain x y : Set G) := by
  have inv : ∀ a ∈ domain x y, x⁻¹ * a * x ∈ domain x y := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      rcases h with rfl|⟨i,rfl⟩
      · convert cube x y using 1; group
      · fin_cases i
        · convert inside x y 1 using 1; simp [raw,mul_assoc]
        · convert inside x y 2 using 1; simp [raw,pow_two,mul_assoc]
        · have e := (domain x y).mul_mem
            ((domain x y).mul_mem ((domain x y).inv_mem (cube x y)) (start x y)) (cube x y)
          convert e using 1
          simp [raw,pow_succ,mul_assoc]
    | one => simp
    | mul a b _ _ ha hb => simpa [mul_assoc] using (domain x y).mul_mem ha hb
    | inv a _ ha => simpa [mul_assoc] using (domain x y).inv_mem ha
  rw [Subgroup.mem_normalizer_iff,inv_inv]
  intro a
  refine ⟨inv a,fun h => ?_⟩
  have r := inv _ (inv _ h)
  have e := (domain x y).mul_mem ((domain x y).mul_mem (cube x y) r)
    ((domain x y).inv_mem (cube x y))
  convert e using 1
  group

theorem x_norm : x ∈ Subgroup.normalizer (domain x y : Set G) := by
  simpa using (Subgroup.normalizer (domain x y : Set G)).inv_mem (norm x y)

abbrev kernel := (Subgroup.zpowers x).subgroupOf (domain x y)
variable [IsMulCommutative (domain x y)]
abbrev Coord := Additive ((domain x y) ⧸ kernel x y)

def val (z : domain x y) : Coord x y :=
  Additive.ofMul (QuotientGroup.mk' (kernel x y) z)

theorem val_onto : Function.Surjective (val x y) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

theorem val_zero (z : domain x y) : val x y z = 0 ↔ (z:G) ∈ Subgroup.zpowers x :=
  QuotientGroup.eq_one_iff _

theorem val_mul (z t : domain x y) :
    val x y (z*t) = val x y z + val x y t :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' (kernel x y)) z t)

theorem val_inv (z : domain x y) : val x y z⁻¹ = -val x y z :=
  congrArg Additive.ofMul (map_inv (QuotientGroup.mk' (kernel x y)) z)

theorem val_fiber (u v : domain x y) :
    fiber x u.val = fiber x v.val ↔ val x y u = val x y v := by
  rw [fiber_eq]
  change ((v*u⁻¹ : domain x y) : G) ∈ Subgroup.zpowers x ↔ _
  rw [← val_zero x y (v*u⁻¹),val_mul,val_inv,← sub_eq_add_neg,sub_eq_zero,eq_comm]

def dir (i : Color) : Coord x y := val x y (pivot x y i)
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_cube : val x y (root x y) = 0 :=
  (val_zero x y _).mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) 3)

theorem spans (H : AddSubgroup (Coord x y)) (sub : ∀ i, dir x y i ∈ H) : H = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨⟨z,hz⟩,rfl⟩ := val_onto x y t
  have aux (a : G) (ha : a ∈ domain x y) : ∀ k : a ∈ domain x y, val x y ⟨a,k⟩ ∈ H := by
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      intro k
      rcases h with rfl|⟨i,rfl⟩
      · change val x y (root x y) ∈ H
        rw [val_cube]; exact H.zero_mem
      · exact sub i
    | one =>
      intro k
      exact (val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _) |>.symm ▸ H.zero_mem
    | mul a b ha hb ia ib =>
      intro k
      change val x y (⟨a,ha⟩ * ⟨b,hb⟩) ∈ H
      rw [val_mul]; exact H.add_mem (ia ha) (ib hb)
    | inv a ha ia =>
      intro k
      change val x y (⟨a,ha⟩⁻¹) ∈ H
      rw [val_inv]; exact H.neg_mem (ia ha)
  exact aux z hz hz

def rotation : domain x y →* domain x y :=
  ((domain x y).normalizerMonoidHom ⟨x⁻¹,norm x y⟩).toMonoidHom

omit [IsMulCommutative (domain x y)] in
theorem rotated (v : domain x y) :
    (rotation x y v : G) = x⁻¹ * v * x := by
  change x⁻¹ * v.val * (x⁻¹)⁻¹ = _
  rw [inv_inv]

theorem rotation_ok : kernel x y ≤ (kernel x y).comap (rotation x y) := by
  intro v hv
  change (rotation x y v : G) ∈ Subgroup.zpowers x
  rw [rotated]
  exact (Subgroup.zpowers x).mul_mem
    ((Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _)) hv)
    (Subgroup.mem_zpowers _)

def turn : Coord x y →+ Coord x y :=
  MonoidHom.toAdditive (QuotientGroup.map _ _ _ (rotation_ok x y))

theorem turn_val (u : domain x y) :
    turn x y (val x y u) = val x y (rotation x y u) := rfl

theorem turns : turn x y (dir x y 0) = dir x y 1 ∧ turn x y (dir x y 1) = dir x y 2 ∧
    turn x y (dir x y 2) = dir x y 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,mul_assoc]
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,pow_two,mul_assoc]
  · have eq : rotation x y (pivot x y 2) = (root x y)⁻¹ * (pivot x y 0) * root x y := by
      apply Subtype.ext
      rw [rotated]
      simp [pivot,root,raw,pow_succ,mul_assoc]
    rw [dir,turn_val,eq,mul_comm _ (pivot _ _ _),mul_assoc,inv_mul_cancel, mul_one]
    rfl

theorem rotates : Rotates (dir x y) :=
  ⟨spans x y,turn x y,turns x y⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem choices (i j : Color) (ne : i ≠ j) :
    ∃ h : domain x y, (h = 1 ∨ h = (root x y)⁻¹) ∧
      (x^i.val = x * x^j.val * (h : G) ∨ x⁻¹ * x^i.val = x * x^j.val * (h : G)) := by
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inr rfl,.inl (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp)⟩
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inr (by simp; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp [pow_two])⟩
  · exact (ne rfl).elim

variable [IsMulCommutative (domain x y)]

def Place (a : Color × Coord x y) (z : G) : Prop :=
  ∃ u : domain x y, val x y u = a.2 ∧ z = x^a.1.val * (u:G)

theorem occurs (a : Color × Coord x y) : ∃ z, Place x y a z := by
  obtain ⟨w,h⟩ := val_onto x y a.2
  exact ⟨_,w,h,rfl⟩

theorem jump {a b : Color × Coord x y} (step : Link (dir x y) a b)
    {z : G} (p : Place x y a z) : ∃ w, Switch x y z w ∧ Place x y b w := by
  obtain ⟨u,vu,rfl⟩ := p
  obtain ⟨h,kh,e⟩ := choices x y _ _ step.1
  have zero : val x y h = 0 := by
    rcases kh with rfl|rfl
    · exact (val_zero _ _ _).mpr (Subgroup.one_mem _)
    · rw [val_inv,val_cube,neg_zero]
  let v := pivot x y b.1 * h * u
  have hv : val x y v = b.2 := by
    rw [step.2,dir]
    simp only [v,val_mul,zero,add_zero,vu]
    rw [add_comm]
  refine ⟨x^b.1.val * (v:G),?_,v,hv,rfl⟩
  have eq : x^b.1.val * (v:G) = y * ((x * x^b.1.val * (h:G)) * (u:G)) := by
    simp [v,pivot,raw,mul_assoc]
  rw [eq]
  rcases e with e|e
  · exact .inl (by rw [e])
  · exact .inr (by rw [← mul_assoc x⁻¹,e])

theorem same {a b : Color × Coord x y} {z w : G}
    (az : Place x y a z) (bw : Place x y b w) :
    fiber x z = fiber x w ↔ a.2 = b.2 := by
  obtain ⟨u,vu,rfl⟩ := az
  obtain ⟨v,vv,rfl⟩ := bw
  rw [fiber_power,fiber_power,val_fiber,vu,vv]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative Pointwise
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem factors {z : G} (hz : z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    ∃ u : domain x y, fiber x u.val = fiber x z := by
  let X := Subgroup.zpowers x
  let D := domain x y
  have xn : X ≤ Subgroup.normalizer (D : Set G) := Subgroup.zpowers_le.mpr (x_norm _ _)
  let H : Subgroup G := {
    carrier := (X : Set G) * (D : Set G)
    one_mem' := ⟨1,X.one_mem,1,D.one_mem,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn (X.inv_mem hc)) b).mp hb
      rw [inv_inv] at m
      exact ⟨a*c,X.mul_mem ha hc,_,D.mul_mem m hd,by group⟩
    inv_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn ha) _).mp (D.inv_mem hb)
      exact ⟨_,X.inv_mem ha,_,m,by group⟩ }
  have top : X ⊔ Subgroup.zpowers y ≤ H := by
    refine sup_le (fun z hz => ⟨z,hz,1,D.one_mem,mul_one _⟩) (Subgroup.zpowers_le.mpr ?_)
    have m := (Subgroup.mem_normalizer_iff.mp (xn (Subgroup.mem_zpowers x)) _).mp
      (start x y)
    exact ⟨_,X.inv_mem (Subgroup.mem_zpowers x),_,m,by group⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := top hz
  exact ⟨⟨b,hb⟩,(fiber_eq _ _ _).mpr (by simpa using ha)⟩

variable [IsMulCommutative (domain x y)]
abbrev Site := Color × Coord x y

theorem lift_chain (w : List (Site x y)) {a : Site x y} {z : G} (az : Place x y a z)
    (ch : (a::w).IsChain (Link (dir x y))) (nd : ((a::w).map Prod.snd).Nodup) :
    ∃ r : List G, (z::r).IsChain (Switch x y) ∧ ((z::r).map (fiber x)).Nodup ∧
      (∀ u ∈ z::r, ∃ b ∈ a::w, Place x y b u) ∧
      (∀ b ∈ a::w, ∃ u ∈ z::r, Place x y b u) := by
  induction w generalizing a z with
  | nil => exact ⟨[],by simp,by simp,by simpa using az,by simpa using az⟩
  | cons b w ih =>
    obtain ⟨v,e,q⟩ := jump x y ch.rel az
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨r,st,n,belongs,covered⟩ := ih q ch.of_cons nd.2
    refine ⟨v::r,List.isChain_cons_cons.mpr ⟨e,st⟩,?_,?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,n⟩
      intro m
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp m
      obtain ⟨c,hc,cq⟩ := belongs _ hu
      exact nd.1 (List.mem_map.mpr ⟨c,hc,(same x y cq az).mp eq⟩)
    · intro u h
      rcases List.mem_cons.mp h with rfl|hu
      · exact ⟨a,List.mem_cons_self,az⟩
      obtain ⟨c,hc,t⟩ := belongs _ hu
      exact ⟨c,List.mem_cons_of_mem _ hc,t⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|hc
      · exact ⟨z,List.mem_cons_self,az⟩
      obtain ⟨u,hu,t⟩ := covered _ hc
      exact ⟨u,List.mem_cons_of_mem _ hu,t⟩

theorem route_of_trace (t : Trace (dir x y)) :
    ∃ w : List G, (∀ a ∈ w, a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) ∧
      (w.map (fiber x)).Nodup ∧ w.IsChain (Switch x y) ∧
      ∀ a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, fiber x a ∈ w.map (fiber x) := by
  obtain ⟨w,step,n,span⟩ := t
  cases w with
  | nil => exact (List.not_mem_nil (span 0)).elim
  | cons a w =>
    obtain ⟨z,az⟩ := occurs x y a
    obtain ⟨r,ch,nd,bel,all⟩ := lift_chain x y w az step n
    refine ⟨z::r,?_,nd,ch,?_⟩
    · intro u hu
      obtain ⟨b,_,v,_,rfl⟩ := bel _ hu
      let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
      have h : x ∈ K := (Subgroup.zpowers_le.mp le_sup_left)
      exact K.mul_mem (K.pow_mem h _) (domain_sub x y h (Subgroup.zpowers_le.mp le_sup_right) v.2)
    · intro u hu
      obtain ⟨v,hv⟩ := factors x y hu
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp (span (val x y v))
      obtain ⟨r,hr,l,le,rfl⟩ := all _ hb
      exact List.mem_map.mpr ⟨_,hr,by
        rw [fiber_power,← hv,val_fiber,le,eq]⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem core (out : x ∉ domain x y) (u : domain x y)
    (h : (u:G) ∈ Subgroup.zpowers x) : (u:G) ∈ inner x y := by
  obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = (u:G) := by
    rw [← e,← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ domain x y := (domain x y).zpow_mem (cube x y) _
  have j : x ^ (k % 3) ∈ domain x y :=
    ((domain x y).mul_mem_cancel_right i).mp (E.symm ▸ u.2)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := (domain x y).mul_mem (cube x y) ((domain x y).inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  rw [← E]
  exact (inner x y).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _

variable [IsMulCommutative (domain x y)]

theorem in_base (a : domain x y) (h : (a:G) ∈ inner x y) :
    val x y a ∈ base (dir x y) := by
  have aux (b : G) (hb : b ∈ inner x y) :
      ∀ k : b ∈ domain x y, val x y ⟨b,k⟩ ∈ base (dir x y) := by
    induction hb using Subgroup.closure_induction with
    | mem b m =>
      intro k
      rcases (show b = x^3 ∨ b = raw x y 0 * (raw x y 1)⁻¹ ∨
          b = raw x y 1 * (raw x y 2)⁻¹ from m) with rfl|rfl|rfl
      · change val x y (root x y) ∈ _
        rw [val_cube]; exact AddSubgroup.zero_mem _
      · change val x y (pivot x y 0 * (pivot x y 1)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert _ _)
      · change val x y (pivot x y 1 * (pivot x y 2)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    | one =>
      intro k
      rw [(val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _)]
      exact AddSubgroup.zero_mem _
    | mul a b ha hb ia ib =>
      intro k
      have sub : inner x y ≤ domain x y := by
        rw [inner,Subgroup.closure_le]
        rintro t (rfl|rfl|rfl)
        · exact cube x y
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
      change val x y (⟨a,sub ha⟩ * ⟨b,sub hb⟩) ∈ _
      rw [val_mul]
      exact AddSubgroup.add_mem _ (ia _) (ib _)
    | inv a _ ia =>
      intro k
      have ka := (domain x y).inv_mem_iff.mp k
      change val x y (⟨a,ka⟩⁻¹) ∈ _
      rw [val_inv]
      exact AddSubgroup.neg_mem _ (ia _)
  exact aux a h a.2

theorem from_base (out : x ∉ domain x y) (a : domain x y)
    (m : val x y a ∈ base (dir x y)) : (a:G) ∈ inner x y := by
  let L : AddSubgroup (Coord x y) := {
    carrier := {t | ∃ b : domain x y, (b:G) ∈ inner x y ∧ val x y b = t}
    zero_mem' := ⟨1,(inner x y).one_mem,(val_zero x y _).mpr (Subgroup.one_mem _)⟩
    add_mem' := by
      rintro _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
      exact ⟨b*c,(inner x y).mul_mem hb hc,val_mul _ _ _ _⟩
    neg_mem' := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨b⁻¹,(inner x y).inv_mem hb,val_inv _ _ _⟩ }
  have le : base (dir x y) ≤ L := by
    rw [base,AddSubgroup.closure_le]
    intro t h
    rcases (show t = dir x y 0 - dir x y 1 ∨ t = dir x y 1 - dir x y 2 from h) with rfl|rfl
    · exact ⟨pivot x y 0 * (pivot x y 1)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
    · exact ⟨pivot x y 1 * (pivot x y 2)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
  obtain ⟨b,hb,e⟩ := le m
  have inside := core x y out (a*b⁻¹) ((val_zero x y _).mp (by rw [val_mul,val_inv,e,add_neg_cancel]))
  simpa using (inner x y).mul_mem inside hb

theorem measure (out : x ∉ domain x y) (k : ℕ) :
    width (dir x y) ∣ k ↔ (y*x)^k ∈ inner x y := by
  have e : val x y (pivot x y 0 ^ k) = k • dir x y 0 := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]; rfl
  rw [width,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,kill,← e]
  have eq : ((pivot x y 0 ^ k : domain x y) : G) = (y*x)^k := by
    rw [Subgroup.coe_pow]; simp [pivot,raw_zero]
  rw [← eq]
  exact ⟨from_base x y out _,in_base x y _⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G]

def Wide (x y : G) : Prop :=
  y*x ∉ inner x y ∧
  ((y*x)^2 ∈ inner x y ∨ ((y*x)^4 ∉ inner x y ∧ (y*x)^6 ∉ inner x y))

theorem enough (x y : G) [IsMulCommutative (domain x y)] (out : x ∉ domain x y)
    (wide : Wide x y) : Trace (dir x y) := by
  apply trace _ (rotates x y)
  have f := measure x y out
  have pos : 0 < width (dir x y) := addOrderOf_pos _
  have bad : ¬ width (dir x y) ∣ 1 := fun h =>
    wide.1 (by simpa only [pow_one] using (f 1).mp h)
  rcases wide.2 with m|⟨m,n⟩
  · have le := Nat.le_of_dvd (by decide : 0 < 2) ((f 2).mpr m)
    have ne : width (dir x y) ≠ 1 := fun e => bad (e.symm ▸ dvd_refl _)
    omega
  · have a : width (dir x y) ≠ 1 := fun e => bad (by rw [e])
    have b : width (dir x y) ≠ 3 := fun e => n ((f 6).mp (by rw [e];decide))
    have c : width (dir x y) ≠ 4 := fun e => m ((f 4).mp (by rw [e]))
    have d : width (dir x y) ≠ 6 := fun e => n ((f 6).mp (by rw [e]))
    omega

variable {S : Set G} {s t : S} {a b : G}

omit [Finite G] in
theorem present (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b) :
    DoubleCycle (gGraph G S) (kernelPair a b) (point s) (point t) (a*b⁻¹) (a⁻¹*b) ∧
    ∀ v, ∃ z ∈ kernelPair a b, v = point s z ∨ v = point t z := by
  let K := kernelPair a b
  have tr := p.transversal hc out
  have d : DoubleCycle (gGraph G S) K (point s) (point t) (a*b⁻¹) (a⁻¹*b) := by
    refine ⟨fun _ hi _ hj => tr.unique s hi hj,fun _ hi _ hj => tr.unique t hi hj,
      fun _ _ e => p.ne (congrArg Sigma.fst e),fun z _ => adj_pt _ _ _ p.ne,
      ?_,?_,left_step⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
  refine ⟨d,?_⟩
  intro v
  obtain ⟨z,hz⟩ := pt_covers v
  obtain ⟨k,hk,e⟩ := tr.cover v.1 z
  have ev := hz.symm.trans e.symm
  refine ⟨k,hk,?_⟩
  rcases p.all v.1 with h|h
  · exact .inl (h ▸ ev)
  · exact .inr (h ▸ ev)

/-- A Hamilton path from a large cyclic quotient of the abelian part of the transversal. -/
theorem path (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (ab : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)))
    (proper : a*b⁻¹ ∉ domain (a*b⁻¹) (a⁻¹*b))
    (wide : Wide (a*b⁻¹) (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ (enough _ _ proper wide)
  exact d.path all w inside nd ch span


end
end Gillibert.Third
end

section
/-!
A cubic family beyond nilpotent transversal groups. A single
normal cyclic square subgroup of the transversal group suffices.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem Pair.path_of_normal_square (p : Pair s t a b)
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (sq : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers ((a*b⁻¹)^2) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let K := kernelPair a b
  have : K.Normal := p.kernel_normal hc
  have first : NormalCycle K (x^2) := by
    refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr sq)
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change Subgroup.zpowers (x*x^2*x⁻¹) = Subgroup.zpowers (x^2)
    rw [show x*x^2*x⁻¹ = x^2 by group]
  have h : SquareData K x y := SquareData.from_rotation rfl
    (Subgroup.le_normalizer_of_normal (Subgroup.mem_top a)) p.left_conj p.right_conj first
  by_cases nil : Group.IsNilpotent K
  · exact p.trace_nilpotent hc vt nil
  have no := mt (h.collapse p.left_conj p.right_conj) nil
  have out : y ∉ Subgroup.zpowers x ⊔ repeats x y :=
    fun hy => no (Or.inr (h.y_fork hy))
  have outside : a ∉ K := by
    intro ha
    have hb : b ∈ K := by simpa [y] using K.mul_mem ha h.mem_y
    exact out ((Subgroup.zpowers x ⊔ repeats x y : Subgroup G).mul_mem
      ((Subgroup.zpowers x ⊔ repeats x y : Subgroup G).inv_mem (h.cube_inside ha p.acube))
      (h.cube_inside hb p.bcube))
  obtain ⟨d,cover⟩ := Third.present p hc outside
  exact d.path_square cover h.gen rfl h.norm (h.cross (fun hx => no (Or.inl hx)))
    (h.second (K.pow_mem (K.mul_mem (K.inv_mem h.mem_x) h.mem_y) 2)) out


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro G grp fin S hc vt s t ne all _ hs ht h
  have P : Two.Pair s t (s:G) (t:G) :=
    ⟨ne,all,rfl,rfl,by rw [← hs,pow_orderOf_eq_one],by rw [← ht,pow_orderOf_eq_one]⟩
  obtain ⟨a,b,ha,hb,n⟩ := h
  have p : Two.Pair s t a b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact P
    · exact P.right_inv
    · exact P.left_inv
    · exact P.left_inv.right_inv
  exact p.path_of_normal_square hc vt n
end
