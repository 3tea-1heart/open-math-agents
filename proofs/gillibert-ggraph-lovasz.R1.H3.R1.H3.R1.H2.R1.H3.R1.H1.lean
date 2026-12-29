import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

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
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b x y z : G}

private theorem cube_inv {x : G} (h : x^3 = 1) : x⁻¹*x⁻¹ = x := by
  simpa using cube_mul (show (x⁻¹)^3=1 by rw [inv_pow,h,inv_one])

private theorem one_of_inv (cx : x^3=1) (cy : y^3=1) (e : y*x*y⁻¹=x⁻¹) : x=1 := by
  have t : y*x⁻¹*y⁻¹=x := by
    calc
      _ = (y*x*y⁻¹)⁻¹ := by group
      _ = x := by rw [e,inv_inv]
  have eq : x = x⁻¹ := by
    calc
      _ = y^3*x*(y^3)⁻¹ := by rw [cy];simp
      _ = y*(y*(y*x*y⁻¹)*y⁻¹)*y⁻¹ := by rw [pow_succ,pow_two];group
      _ = _ := by rw [e,t,e]
  rw [pow_succ,pow_two, show x*x=1 by exact eq_inv_iff_mul_eq_one.mp eq,one_mul] at cx
  exact cx

private theorem c2 (x y : G) (cy : y^3 = 1) :
    MulAut.conj y (y*x*y⁻¹) = y⁻¹*x*y := by
  change y*(y*x*y⁻¹)*y⁻¹ = _
  rw [← mul_assoc,← mul_assoc,cube_mul cy,mul_assoc,cube_inv cy]

private theorem c3 (x y : G) : MulAut.conj y (y⁻¹*x*y) = x := by
  change y*(y⁻¹*x*y)*y⁻¹ = _
  group

private theorem collapse (cx : x^3 = 1) (cz : z^3 = 1)
    (e : x*y*z=y) (f : y*z*x=z) (g : z*x*y=x) : z=1 := by
  have ex : x*z*x⁻¹=y := by
    calc
      _ = x*(y*z*x)*x⁻¹ := by rw [f]
      _ = x*y*z := by group
      _ = y := e
  have ey : x*y*x⁻¹=z⁻¹ := by
    calc
      _ = z⁻¹*(z*x*y)*x⁻¹ := by group
      _ = _ := by rw [g,mul_inv_cancel_right]
  apply one_of_inv cz (show (x⁻¹)^3=1 by rw [inv_pow,cx,inv_one])
  calc
    _ = x*(x*z*x⁻¹)*x⁻¹ := by rw [inv_inv,← mul_assoc x,← mul_assoc x x,cube_mul cx,mul_assoc _ x⁻¹ x⁻¹,cube_inv cx]
    _ = _ := by rw [ex,ey]

private theorem collapse' (cx : x^3 = 1) (cy : y^3 = 1) (cz : z^3 = 1)
    (e : x*y*x=z) (g : z*x*z=y) : z=1 := by
  have f : x*y⁻¹*x=y := by
    calc
      _ = x*y*x^3*y*x := by rw [cx,mul_one,mul_assoc x y y,cube_mul cy]
      _ = (x*y*x)*x*(x*y*x) := by rw [pow_succ,pow_two];group
      _ = _ := by rw [e,g]
  have a : y*x⁻¹*y=x := by
    calc
      _ = y*x⁻¹*(x*y⁻¹*x) := by rw [f]
      _ = x := by group
  have b : z*z=1 := by
    calc
      _ = x*y*(x*x)*y*x := by rw [← e];group
      _ = x*(y*x⁻¹*y)*x := by rw [cube_mul cx];group
      _ = _ := by rw [a,← pow_two,← pow_succ,cx]
  simpa only [pow_succ,pow_zero,one_mul,b] using cz

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_d (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹*a⁻¹*b⁻¹=1) : HasPath S := by
  let c := MulAut.conj b
  let y := b*a*b⁻¹
  let z := b⁻¹*a*b
  have c0 : c a = y := rfl
  have c1 : c y = z := c2 _ _ p.bcube
  have c2 : c z = a := c3 _ _
  have e : a*y*z=y := by
    apply mul_inv_eq_one.mp
    calc
      _ = a*b*a*(b⁻¹*b⁻¹)*a*(b*b)*a⁻¹*b⁻¹ := by unfold y z;group
      _ = 1 := by rw [cube_inv p.bcube,cube_mul p.bcube,h]
  have f := congrArg c e
  rw [map_mul,map_mul,c0,c1,c2] at f
  have g := congrArg c f
  rw [map_mul,map_mul,c1,c2,c0] at g
  have cz : z^3=1 := by rw [← c1,← c0,← map_pow,← map_pow,p.acube,map_one,map_one]
  have eq := collapse p.acube cz e f g
  have a1 : a=1 := by rw [← c2,eq,map_one]
  exact p.trace_comm hc vt (by simp [a1])

theorem Pair.trace_f (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b*a⁻¹*b⁻¹=1) : HasPath S := by
  let c := MulAut.conj a
  let y := a*b*a⁻¹
  let z := a⁻¹*b*a
  have c0 : c b = y := rfl
  have c1 : c y = z := c2 _ _ p.acube
  have c2 : c z = b := c3 _ _
  have e : b*y*b=z := by
    apply mul_inv_eq_one.mp
    calc
      _ = a⁻¹*(a*b*a*b*a⁻¹*b*a⁻¹*b⁻¹)*a := by unfold y z;group
      _ = 1 := by rw [h];group
  have f := congrArg c e
  rw [map_mul,map_mul,c0,c1,c2] at f
  have g := congrArg c f
  rw [map_mul,map_mul,c1,c2,c0] at g
  have cy : y^3=1 := by rw [← c0,← map_pow,p.bcube,map_one]
  have cz : z^3=1 := by rw [← c1,← map_pow,cy,map_one]
  have eq := collapse' p.bcube cy cz e g
  have b1 : b=1 := by rw [← c2,eq,map_one]
  exact p.trace_comm hc vt (by simp [b1])

theorem Pair.trace_g (p : Pair s t a b) (h : a*b*a*b⁻¹*a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  let y := b*a*b⁻¹
  have cy : y^3=1 := by
    change (MulAut.conj b a)^3=1
    rw [← map_pow,p.acube,map_one]
  have e : y*a*y⁻¹=a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    calc
      _ = a*b*a*b⁻¹*a*b*a⁻¹*b⁻¹ := by unfold y;group
      _ = 1 := h
  have a1 := one_of_inv p.acube cy e
  exact p.trace_comm hc vt (by simp [a1])

theorem Pair.trace_e (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b*a*b⁻¹=1) : HasPath S := by
  let d := a*b
  let e := a⁻¹*b⁻¹
  let c := MulAut.conj a
  have cd : c d=e*d⁻¹ := by simpa [c,d,e,MulAut.conj_apply] using p.right_inv.left_conj
  have ce : c e=d⁻¹ := by simpa [c,d,e,MulAut.conj_apply] using p.right_inv.right_conj
  have f : d^2*(e*d⁻¹*e)=1 := by
    calc
      _ = a*b*a*b*a⁻¹*(b⁻¹*b⁻¹)*(a⁻¹*a⁻¹)*b⁻¹ := by unfold d e; rw [pow_two];group
      _ = 1 := by rw [cube_inv p.acube,cube_inv p.bcube,h]
  have t := congrArg c f
  rw [map_mul,map_one,map_pow,cd,map_mul c _ e,map_mul c e,map_inv,ce,cd,pow_two] at t
  have r : d^2*(e*d⁻¹*e)*d⁻¹*e⁻¹*d⁻¹ = d^2 := by
    calc
      _ = d^2*((e*d⁻¹)*(e*d⁻¹)*(d⁻¹*(e*d⁻¹)⁻¹*d⁻¹)) := by group
      _ = _ := by rw [t,mul_one]
  rw [f] at r
  have eq : e=(d^4)⁻¹ := by
    calc
      _ = (d*(1*d⁻¹*e⁻¹*d⁻¹)*d)⁻¹ := by group
      _ = _ := by rw [r];group
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv]
  change e*d=d*e
  rw [eq]
  exact ((Commute.refl _).pow_left 4).inv_left.eq

end
end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b x y : G}

theorem conjugate_normal [Finite G] (e : y*x*y⁻¹ ∈ Subgroup.zpowers x) :
    y ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers,Subgroup.zpowers_le]
    exact e
  · exact (Subgroup.card_map_of_injective (MulAut.conj y).injective).symm.le

theorem Pair.squares (p : Pair s t a b) (h : (a*b⁻¹)^2*(a⁻¹*b)^2=1) :
    (a⁻¹*b)*(a*b⁻¹)⁻¹*(a⁻¹*b)⁻¹ = (a*b⁻¹)^5 := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let c := MulAut.conj a
  have cx : c x = y*x⁻¹ := p.left_conj
  have cy : c y = x⁻¹ := p.right_conj
  change x^2*y^2 = 1 at h
  have e := congrArg c h
  rw [map_mul,map_one,map_pow,map_pow,cx,cy,inv_pow,mul_inv_eq_one] at e
  change y*x⁻¹*y⁻¹ = x^5
  calc
    _ = (y*x⁻¹)^2*x*(y^2)⁻¹ := by rw [pow_two,pow_two];group
    _ = _ := by rw [e,← eq_inv_of_mul_eq_one_left h];group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_squares (p : Pair s t a b) (h : (a*b⁻¹)^2*(a⁻¹*b)^2=1) : HasPath S := by
  apply p.trace_normal hc vt
  apply conjugate_normal
  have e := congrArg Inv.inv (p.squares h)
  simp only [mul_inv_rev,inv_inv,mul_assoc] at e
  simp only [mul_inv_rev,inv_inv,mul_assoc,e]
  exact (Subgroup.zpowers _).inv_mem ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _)

theorem Pair.trace_72 (p : Pair s t a b)
    (h : a*b*a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_squares hc vt
  simpa only [inv_inv,pow_two,mul_assoc] using h

theorem Pair.trace_sqcomm (p : Pair s t a b) (h : Commute ((a*b)^2) a) : HasPath S := by
  apply p.right_inv.trace_squares hc vt
  rw [inv_inv, show a⁻¹*b⁻¹ = a⁻¹*(a*b)⁻¹*a by group]
  have e : (a⁻¹*(a*b)⁻¹*a)^2 = ((a*b)^2)⁻¹ := by
    calc
      _ = a⁻¹*((a*b)^2)⁻¹*a := by rw [pow_two,pow_two];group
      _ = _ := by rw [mul_assoc,h.inv_left.eq,inv_mul_cancel_left]
  rw [e,mul_inv_cancel]

theorem Pair.trace_a (p : Pair s t a b) (h : a*b*a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^4 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c := (Commute.refl (a*b)).pow_right 4
  rw [rel] at c
  apply p.trace_comm hc vt
  have e := c.inv_right.eq
  rw [inv_inv] at e
  exact mul_right_cancel (b := b) (by rw [e,← mul_assoc])

theorem Pair.trace_b (p : Pair s t a b) (h : a*b*a*b*a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b*a := by
    apply mul_inv_eq_one.mp
    simpa only [pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv,show a⁻¹*b⁻¹=(b*a)⁻¹ by group,← rel]
  exact ((Commute.refl _).pow_left 3).inv_left.eq

theorem Pair.trace_c (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹*a*b⁻¹=1) : HasPath S := by
  have eq : (a*b)^2 = ((a*b⁻¹)^2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [pow_two,mul_assoc] using h)
  have c : Commute ((a*b)^2) (a*b⁻¹) := by rw [eq]; exact ((Commute.refl _).pow_left 2).inv_left
  have d := (Commute.refl (a*b)).pow_left 2
  have cb : Commute ((a*b)^2) b := by
    have e := d.inv_right.mul_right c
    have id : (a*b)⁻¹*(a*b⁻¹) = b := by
      calc
        _ = b⁻¹*b⁻¹ := by group
        _ = _ := by simpa using cube_mul (show (b⁻¹)^3=1 by rw [inv_pow,p.bcube,inv_one])
    rwa [id] at e
  apply p.trace_sqcomm hc vt
  simpa using d.mul_right cb.inv_right

theorem Pair.trace_81 (p : Pair s t a b)
    (h : a*b*a*b⁻¹*a⁻¹*b*a⁻¹*b⁻¹=1) : HasPath S := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  have rel : y⁻¹*x⁻¹*y*x⁻¹*x⁻¹ = 1 := by
    calc
      _ = b⁻¹*a*b*(a⁻¹*a⁻¹)*(b*b)*a⁻¹*b*a⁻¹ := by unfold x y; group
      _ = b⁻¹*(a*b*a*b⁻¹*a⁻¹*b*a⁻¹*b⁻¹)*b := by
        have i : a⁻¹*a⁻¹=a := by simpa using
          (cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]))
        rw [i,cube_mul p.bcube];group
      _ = 1 := by rw [h];group
  have eq : y⁻¹*x*y=(x^2)⁻¹ := by
    have t : y⁻¹*x⁻¹*y=x^2 := by
      apply mul_inv_eq_one.mp
      rw [pow_two,mul_inv_rev x x,← mul_assoc]
      exact rel
    rw [← t];group
  apply p.trace_normal hc vt
  apply (Subgroup.normalizer _).inv_mem_iff.mp
  apply conjugate_normal
  change y⁻¹*x*(y⁻¹)⁻¹ ∈ Subgroup.zpowers x
  rw [inv_inv,eq]
  exact (Subgroup.zpowers x).inv_mem ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _)

end
end Gillibert.Two
end

section
/-!
For the length-eight relation [a,b]² = 1, use x = a b⁻¹ and
y = a⁻¹ b. The three conjugates under a give short relations in x,y.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b x y : G}

structure Oct (x y : G) : Prop where
  xy : y*x = x⁻¹*y⁻¹
  xx : y⁻¹*x^2 = (x^2)⁻¹*y
  yy : x*(y^2)⁻¹ = y^2*x⁻¹

theorem Pair.oct (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹*a*b*a⁻¹*b⁻¹=1) :
    Oct (a*b⁻¹) (a⁻¹*b) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let c := MulAut.conj a
  have cx : c x = y*x⁻¹ := p.left_conj
  have cy : c y = x⁻¹ := p.right_conj
  have r : x*y⁻¹*x * (x*y⁻¹*x) = 1 := by
    have e : x*y⁻¹*x = a*b*a⁻¹*b⁻¹ := by
      unfold x y
      rw [mul_inv_rev,inv_inv]
      have a2 := cube_mul p.acube
      have b2 := cube_mul (show (b⁻¹)^3=1 by rw [inv_pow,p.bcube,inv_one])
      rw [inv_inv] at b2
      calc
        _ = a*(b⁻¹*b⁻¹)*(a*a)*b⁻¹ := by group
        _ = _ := by rw [a2,b2]
    simpa only [e,mul_assoc] using h
  have r' : y^2*x⁻¹*(y^2*x⁻¹)=1 := by
    have t := congrArg c r
    rw [map_mul,map_one,map_mul,map_mul,map_inv,cx,cy,inv_inv] at t
    simpa only [pow_two,mul_assoc,inv_mul_cancel_left] using t
  have r'' : x⁻¹*y⁻¹*(x⁻¹*y⁻¹)=1 := by
    have t := congrArg c r'
    rw [map_mul,map_one,map_mul,map_pow,map_inv,cx,cy] at t
    have k : (x⁻¹)^2*(y*x⁻¹)⁻¹ = x⁻¹*y⁻¹ := by group
    rwa [k] at t
  change Oct x y
  refine ⟨?_,?_,?_⟩
  · have e := inv_eq_of_mul_eq_one_left r''
    simpa only [mul_inv_rev,inv_inv] using e
  · have e : (y⁻¹*x^2)*(y⁻¹*x^2) = 1 := by
      calc
        _ = x⁻¹*(x*y⁻¹*x * (x*y⁻¹*x))*x := by rw [pow_two];group
        _ = 1 := by rw [r]; group
    simpa only [mul_inv_rev,inv_inv] using (inv_eq_of_mul_eq_one_left e).symm
  · simpa only [mul_inv_rev,inv_inv] using inv_eq_of_mul_eq_one_left r'

namespace Oct

theorem x3 (h : Oct x y) : y*x^3 = (x^3)⁻¹*y := by
  calc
    _ = y*x*x^2 := by group
    _ = x⁻¹*(x^2)⁻¹*y := by rw [h.xy,mul_assoc,h.xx,mul_assoc]
    _ = _ := by group

theorem y3 (h : Oct x y) : y^3*x = x*(y^3)⁻¹ := by
  calc
    _ = y^2*(y*x) := by group
    _ = x*(y^2)⁻¹*y⁻¹ := by rw [h.xy,← mul_assoc,← h.yy]
    _ = _ := by group

private theorem skew_cube {z k : G} (e : z*k = k⁻¹*z) :
    (z*k)^3 = z^3*k := by
  have ez : k*z*k=z := by rw [mul_assoc,e,mul_inv_cancel_left]
  calc
    _ = z*(k*z*k)*z*k := by simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    _ = _ := by rw [ez];simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem product (h : Oct x y) : (y*x⁻¹)^3 = y^3*(x^3)⁻¹ := by
  have e : y*x⁻¹*x^3 = (x^3)⁻¹*(y*x⁻¹) := by
    calc
      _ = y*x^3*x⁻¹ := by group
      _ = _ := by rw [h.x3,mul_assoc]
  have z : y*x⁻¹*x^3 = x⁻¹*y⁻¹*x := by rw [← h.xy,pow_succ x 2,pow_two];group
  have yz : x⁻¹*(y^3)⁻¹*x = y^3 := by
    have a : (y^3)⁻¹*x = x*y^3 := by
      apply mul_left_cancel (a := y^3)
      rw [mul_inv_cancel_left,← mul_assoc,h.y3,inv_mul_cancel_right]
    rw [mul_assoc,a,inv_mul_cancel_left]
  apply mul_right_cancel (b := x^3)
  rw [← skew_cube e,z,inv_mul_cancel_right]
  calc
    _ = x⁻¹*(y^3)⁻¹*x := by rw [pow_succ,pow_two,pow_succ,pow_two];group
    _ = _ := yz

theorem square_comm (h : Oct x y) (m : y^2 ∈ Subgroup.zpowers x) : y*x = x*y := by
  have c : Commute x (y^2) := setLike_mul_comm (Subgroup.mem_zpowers _) m
  have eq : x^2 = (y^2)^2 := by
    calc
      _ = (x*(y^2)⁻¹)*x*y^2 := by rw [mul_assoc x _ x,← c.inv_right.eq,← mul_assoc,inv_mul_cancel_right,pow_two]
      _ = _ := by rw [h.yy]; group
  have d : Commute y (x^2) := by rw [eq]; exact (Commute.refl _).pow_right _ |>.pow_right _
  have eq' : y^2 = (x^2)^2 := by
    calc
      _ = x^2*(y⁻¹*x^2)*y := by rw [h.xx,mul_inv_cancel_left,pow_two]
      _ = _ := by rw [d.inv_left.eq,← mul_assoc,inv_mul_cancel_right,pow_two (x^2)]
  have six : x^3 = (x^3)⁻¹ := by
    have same := eq
    rw [eq'] at same
    have e6 : x^6 = 1 := by
      apply mul_right_cancel (b := x^2)
      calc
        _ = ((x^2)^2)^2 := by rw [← pow_add,← pow_mul,← pow_mul]
        _ = _ := by rw [← same,one_mul]
    exact (inv_eq_of_mul_eq_one_left (show x^3*x^3=1 by rw [← pow_add];exact e6)).symm
  have c3 : Commute y (x^3) := by rw [Commute,SemiconjBy,h.x3,← six]
  have comm := c3.mul_right d.inv_right
  simpa only [show x^3*(x^2)⁻¹ = x by group] using comm.eq

private theorem skew_pow {p k : G} (e : p*k = k⁻¹*p) : p^3*k = k⁻¹*p^3 := by
  have f : p*k⁻¹=k*p := by
    apply mul_right_cancel (b := k)
    rw [inv_mul_cancel_right,mul_assoc,e,mul_inv_cancel_left]
  rw [pow_succ,pow_two,mul_assoc,e,mul_assoc p p,← mul_assoc p k⁻¹,f,mul_assoc k p p,← mul_assoc p k,e]
  group

theorem six (h : Oct x y) : x^6 = y^6 := by
  have e : y^3*x^3 = x^3*(y^3)⁻¹ := by
    have d := skew_pow (p := x) (k := (y^3)⁻¹) (by rw [inv_inv,← h.y3])
    rw [inv_inv] at d
    exact d.symm
  have f := skew_pow h.x3
  calc
    _ = x^3*(x^3*(y^3)⁻¹)*y^3 := by group
    _ = y^6 := by rw [← e,f,mul_inv_cancel_left,← pow_add]

theorem cube_collision (h : Oct x y) (m : y^3 ∈ Subgroup.zpowers x) :
    y^3 = 1 ∨ (y*x⁻¹)^3 = 1 := by
  have c : Commute x (y^3) := setLike_mul_comm (Subgroup.mem_zpowers _) m
  have inv : y^3 = (y^3)⁻¹ := mul_left_cancel (c.eq.trans h.y3)
  have f : y^3*y^3 = 1 := (eq_inv_iff_mul_eq_one.mp inv)
  have k : x^3*x^3 = 1 := by rw [← pow_add,h.six];simpa only [← pow_add] using f
  have g : (y^3)^3 = y^3 := by rw [pow_succ,pow_two,f,one_mul]
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp m
  have e : (x^3)^i = y^3 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm, zpow_mul,hi,zpow_natCast,g]
  rw [zpow_eq_zpow_emod i (show (x^3)^(2:ℤ)=1 by simpa [pow_two] using k)] at e
  rcases (show i%2=0 ∨ i%2=1 by omega) with z|z
  · rw [z,zpow_zero] at e
    exact .inl e.symm
  · rw [z,zpow_one] at e
    exact .inr (by rw [h.product,e,mul_inv_cancel])

end Oct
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
namespace Gillibert.Two.Oct

variable {G : Type} [Group G] {x y : G}

def rep (x y : G) : Fin 8 → G := ![1,(y^2)⁻¹,y^2*x,y^2,y⁻¹,y*x⁻¹,y,y^3]
def rx : Fin 8 → Fin 8 := ![0,3,1,2,5,6,4,7]
def ry : Fin 8 → Fin 8 := ![6,4,5,7,0,2,3,1]
def rx' : Fin 8 → Fin 8 := ![0,2,3,1,6,4,5,7]
def ry' : Fin 8 → Fin 8 := ![4,7,5,6,1,2,0,3]

def state (x y : G) (i : Fin 8) := fiber x (rep x y i)

theorem x3fiber (h : Oct x y) (u : G) (m : fiber x (u*x^3) = fiber x u) :
    fiber x (u*y*x^3) = fiber x (u*y) := by
  have inv : fiber x (u*(x^3)⁻¹) = fiber x u := by
    exact (fiber_move (x^3)⁻¹ m).symm.trans (congrArg (fiber x) (by group))
  rw [mul_assoc,h.x3,← mul_assoc]
  exact fiber_move _ inv

theorem two_x (h : Oct x y) : fiber x (y^2*x*x) = fiber x ((y^2)⁻¹) := by
  have a : fiber x (1*x^3) = fiber x 1 := by simpa using fiber_power x 1 3
  have b : fiber x (y^2*x^3) = fiber x (y^2) := by
    simpa only [one_mul,pow_two] using h.x3fiber _ (h.x3fiber _ a)
  have e : fiber x (y^2*x⁻¹) = fiber x ((y^2)⁻¹) := by rw [← h.yy,fiber_step]
  rw [← e]
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc,mul_inv_cancel,mul_one] using fiber_move x⁻¹ b

theorem four_x (h : Oct x y) : fiber x (y⁻¹*x) = fiber x (y*x⁻¹) := by
  have m : fiber x (y⁻¹*x^2) = fiber x y := by
    rw [h.xx]
    symm
    rw [fiber_eq,mul_inv_cancel_right]
    exact (Subgroup.zpowers x).inv_mem ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _)
  simpa only [pow_two,mul_assoc,mul_inv_cancel,mul_one] using fiber_move x⁻¹ m

theorem seven_y (h : Oct x y) : fiber x (y^3*y) = fiber x ((y^2)⁻¹) := by
  calc
    _ = fiber x (y^6*(y^2)⁻¹) := by congr 1; group
    _ = _ := by rw [← h.six,fiber_power]

theorem goX (h : Oct x y) (i : Fin 8) :
    fiber x (rep x y i * x) = state x y (rx i) := by
  fin_cases i
  · change fiber x (1*x) = fiber x 1
    simpa using fiber_step x (1:G)
  · change fiber x ((y^2)⁻¹*x) = fiber x (y^2)
    have z := congrArg (· * x) h.yy
    rw [mul_assoc,inv_mul_cancel_right] at z
    exact (fiber_step x _).symm.trans (congrArg (fiber x) z)
  · exact h.two_x
  · rfl
  · exact h.four_x
  · change fiber x (y*x⁻¹*x) = fiber x y
    rw [inv_mul_cancel_right]
  · change fiber x (y*x) = fiber x y⁻¹
    rw [h.xy]
    symm
    rw [fiber_eq,mul_inv_cancel_right]
    exact (Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _)
  · change fiber x (y^3*x) = fiber x (y^3)
    rw [h.y3,fiber_step]
    have z := fiber_move y⁻¹ h.seven_y
    simpa only [mul_inv_cancel_right,show (y^2)⁻¹*y⁻¹=(y^3)⁻¹ by group] using z.symm

theorem goY (h : Oct x y) (i : Fin 8) :
    fiber x (rep x y i * y) = state x y (ry i) := by
  fin_cases i
  · change fiber x (1*y) = fiber x y
    rw [one_mul]
  · change fiber x ((y^2)⁻¹*y) = fiber x y⁻¹
    rw [pow_two,mul_inv_rev,inv_mul_cancel_right]
  · change fiber x (y^2*x*y) = fiber x (y*x⁻¹)
    rw [pow_two,mul_assoc y y,h.xy,mul_assoc,inv_mul_cancel_right]
  · change fiber x (y^2*y) = fiber x (y^3)
    rw [← pow_succ]
  · change fiber x (y⁻¹*y) = fiber x 1
    rw [inv_mul_cancel]
  · change fiber x (y*x⁻¹*y) = fiber x (y^2*x)
    have z := fiber_move x⁻¹ h.two_x
    rw [mul_inv_cancel_right] at z
    rw [z,← fiber_move y h.four_x]
    have u : x*y=y⁻¹*x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [mul_assoc,h.xy,mul_inv_cancel_left,inv_mul_cancel_right]
    rw [mul_assoc,u,← mul_assoc,pow_two,mul_inv_rev]
  · change fiber x (y*y) = fiber x (y^2)
    rw [pow_two]
  · exact h.seven_y

end Gillibert.Two.Oct
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Oct

variable {G : Type} [Group G] {x y : G}

theorem distinct (h : Oct x y) (ny : y^2 ∉ Subgroup.zpowers x)
    (nc : y^3 ∉ Subgroup.zpowers x) : Function.Injective (state x y) := by
  let clear := fun i : Fin 8 => ∀ j, state x y i = state x y j → i = j
  have move {i : Fin 8} {p : Fin 8 → Fin 8} {z : G}
      (go : ∀ i, fiber x (rep x y i * z) = state x y (p i))
      (inj : Function.Injective p) (e : clear (p i)) : clear i := by
    intro j t
    apply inj
    apply e
    rw [← go,← go]
    exact fiber_move _ t
  have bad (w : G) (eq : state x y 0 = fiber x w) : w ∈ Subgroup.zpowers x := by
    change fiber x 1 = fiber x w at eq
    simpa using (fiber_eq _ _ _).mp eq
  have ix : Function.Injective rx := by
    exact Function.LeftInverse.injective (g := rx') (by decide)
  have iy : Function.Injective ry := by
    exact Function.LeftInverse.injective (g := ry') (by decide)
  have z0 : clear 0 := by
    intro j e
    fin_cases j
    · rfl
    · exact (ny ((Subgroup.zpowers x).inv_mem_iff.mp (bad _ e))).elim
    · have a := (Subgroup.zpowers x).mul_mem (bad _ e)
        ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _))
      change y^2*x*x⁻¹ ∈ _ at a
      rw [mul_inv_cancel_right] at a
      exact (ny a).elim
    · exact (ny (bad _ e)).elim
    · exact (ny ((Subgroup.zpowers x).pow_mem ((Subgroup.zpowers x).inv_mem_iff.mp
        (bad _ e)) 2)).elim
    · have a := (Subgroup.zpowers x).mul_mem (bad _ e) (Subgroup.mem_zpowers _)
      change y*x⁻¹*x ∈ _ at a
      rw [inv_mul_cancel_right] at a
      exact (ny ((Subgroup.zpowers x).pow_mem a 2)).elim
    · exact (ny ((Subgroup.zpowers x).pow_mem (bad _ e) 2)).elim
    · exact (nc (bad _ e)).elim
  have z4 : clear 4 := move h.goY iy z0
  have z1 : clear 1 := move h.goY iy z4
  have z7 : clear 7 := move h.goY iy z1
  have z3 : clear 3 := move h.goY iy z7
  have z6 : clear 6 := move h.goY iy z3
  have z2 : clear 2 := move h.goX ix z1
  have z5 : clear 5 := move h.goX ix z6
  intro i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7

def Action (x y z : G) (p : Fin 8 → Fin 8) : Prop :=
  ∀ i, fiber x (rep x y i*z) = state x y (p i)

theorem identity (x y : G) : Action x y 1 id := by intro i; rw [mul_one];rfl

theorem Action.at_one {z : G} {p : Fin 8 → Fin 8} (h : Action x y z p) :
    fiber x z = state x y (p 0) := by
  have a := h 0
  change fiber x (1*z) = _ at a
  simpa only [one_mul] using a

theorem Action.mul {z t : G} {p q : Fin 8 → Fin 8} (a : Action x y z p)
    (b : Action x y t q) : Action x y (z*t) (q ∘ p) := by
  intro i
  rw [← mul_assoc]
  exact (fiber_move _ (a i)).trans (b _)

theorem Action.inv {z : G} {p : Fin 8 → Fin 8} (a : Action x y z p)
    {q : Fin 8 → Fin 8} (b : Function.RightInverse q p) :
    Action x y z⁻¹ q := by
  intro i
  have e := a (q i)
  rw [b i] at e
  have f := (fiber_move z⁻¹ e).symm
  rw [mul_inv_cancel_right] at f
  exact f

theorem actionX (h : Oct x y) : Action x y x rx := h.goX
theorem actionY (h : Oct x y) : Action x y y ry := h.goY
theorem actionX' (h : Oct x y) : Action x y x⁻¹ rx' := h.actionX.inv (by decide)
theorem actionY' (h : Oct x y) : Action x y y⁻¹ ry' := h.actionY.inv (by decide)

def side (i : Fin 8) : Bool := decide (i.val < 4)

def Parity (x y z : G) : Prop :=
  ∃ p, Action x y z p ∧ ((∀ i, side (p i) = side i) ∨ (∀ i, side (p i) = !side i))

theorem Parity.mul {z t : G} (a : Parity x y z) (b : Parity x y t) :
    Parity x y (z*t) := by
  obtain ⟨p,hp,e|e⟩ := a <;> obtain ⟨q,hq,f|f⟩ := b
  · exact ⟨_,hp.mul hq,.inl (fun i => (f _).trans (e i))⟩
  · exact ⟨_,hp.mul hq,.inr (fun i => by simp [f,e])⟩
  · exact ⟨_,hp.mul hq,.inr (fun i => by simp [f,e])⟩
  · exact ⟨_,hp.mul hq,.inl (fun i => by simp [f,e])⟩

theorem parity (h : Oct x y) {z : G}
    (m : z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) : Parity x y z := by
  have le : Subgroup.zpowers x ⊔ Subgroup.zpowers y ≤ Subgroup.closure ({x,y} : Set G) :=
    sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
  have mem := le m
  clear m
  induction mem using Subgroup.closure_induction_right with
  | one => exact ⟨_,identity _ _,.inl (fun _ => rfl)⟩
  | mul_right z hz w hw ih =>
    apply ih.mul
    rcases (show w=x ∨ w=y from hw) with rfl|rfl
    · exact ⟨_,h.actionX,.inl (by decide)⟩
    · exact ⟨_,h.actionY,.inr (by decide)⟩
  | mul_inv_cancel z hz w hw ih =>
    apply ih.mul
    rcases (show w=x ∨ w=y from hw) with rfl|rfl
    · exact ⟨_,h.actionX',.inl (by decide)⟩
    · exact ⟨_,h.actionY',.inr (by decide)⟩

theorem Parity.cube {z : G} (h : Parity x y z) (hc : z^3 = 1)
    (inj : Function.Injective (state x y)) : ∃ p, Action x y z p ∧ ∀ i, side (p i) = side i := by
  obtain ⟨p,hp,e|e⟩ := h
  · exact ⟨p,hp,e⟩
  have act := (hp.mul hp).mul hp
  rw [← pow_two,← pow_succ,hc] at act
  have q : p (p (p 0)) = 0 := inj (act.at_one.symm.trans (identity _ _).at_one)
  have f := congrArg side q
  rw [e,e,e,Bool.not_not] at f
  exact ((show (!side 0) ≠ side 0 by decide) f).elim

theorem outside {a b : G} (ha : a^3 = 1) (hb : b^3 = 1)
    (h : Oct (a*b⁻¹) (a⁻¹*b))
    (inj : Function.Injective (state (a*b⁻¹) (a⁻¹*b))) : a ∉ kernelPair a b := by
  intro m
  have mb : b ∈ kernelPair a b := by simpa using (kernelPair a b).mul_mem m right_step
  obtain ⟨p,hp,ep⟩ := (h.parity m).cube ha inj
  obtain ⟨q,hq,eq⟩ := (h.parity mb).cube hb inj
  have e := (hp.mul h.actionY).at_one
  rw [mul_inv_cancel_left] at e
  have t := congrArg side (inj (e.symm.trans hq.at_one))
  have ryf : ∀ i, side (ry i) = !side i := by decide
  simp only [Function.comp_apply,ryf,ep,eq] at t
  exact (show (!side 0) ≠ side 0 by decide) t

end Gillibert.Two.Oct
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
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {K : Subgroup G} {x y : G}

def route (x y : G) : List Bool → G → List G
  | [], z => [z]
  | i::l, z => z :: route x y l (if i then y*(x⁻¹*z) else y*z)

theorem route_inside (hx : x ∈ K) (hy : y ∈ K) (l : List Bool) {z : G} (hz : z ∈ K) :
    ∀ u ∈ route x y l z, u ∈ K := by
  induction l generalizing z with
  | nil => simpa [route] using hz
  | cons i l ih =>
    intro u hu
    rcases List.mem_cons.mp hu with e|e
    · exact e.symm ▸ hz
    · apply ih _ u e
      split_ifs
      · exact K.mul_mem hy (K.mul_mem (K.inv_mem hx) hz)
      · exact K.mul_mem hy hz

theorem route_chain (x y : G) (l : List Bool) (z : G) :
    (route x y l z).IsChain (Switch x y) := by
  induction l generalizing z with
  | nil => simp [route]
  | cons i l ih =>
    have e : Switch x y z (if i then y*(x⁻¹*z) else y*z) := by
      unfold Switch
      split_ifs <;> simp
    cases l with
    | nil => exact List.isChain_cons_cons.mpr ⟨e,ih _⟩
    | cons j l => exact List.isChain_cons_cons.mpr ⟨e,ih _⟩

variable [Finite G] {S : Set G} {s t : S} {a b : G}

theorem Pair.path_of_route (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (l : List Bool)
    (nd : ((route (a*b⁻¹) (a⁻¹*b) l 1).map (fiber (a*b⁻¹))).Nodup)
    (span : ∀ t ∈ kernelPair a b,
      fiber (a*b⁻¹) t ∈ (route (a*b⁻¹) (a⁻¹*b) l 1).map (fiber (a*b⁻¹))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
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
  apply d.path _ _ (route_inside left_step right_step l K.one_mem) nd (route_chain _ _ _ _) span
  intro v
  obtain ⟨z,hz⟩ := pt_covers v
  obtain ⟨k,hk,e⟩ := tr.cover v.1 z
  have ev := hz.symm.trans e.symm
  refine ⟨k,hk,?_⟩
  rcases p.all v.1 with h|h
  · exact .inl (h ▸ ev)
  · exact .inr (h ▸ ev)


end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {x y : G}

namespace Oct

def indices : List Bool → (Fin 8 → Fin 8) → List (Fin 8)
  | [], p => [p 0]
  | i::l, p => p 0 :: indices l (if i then (p ∘ rx') ∘ ry else p ∘ ry)

theorem states (h : Oct x y) (l : List Bool) {z : G} {p : Fin 8 → Fin 8}
    (a : Action x y z p) :
    (route x y l z).map (fiber x) = (indices l p).map (state x y) := by
  induction l generalizing z p with
  | nil => simp only [route,indices,List.map_cons,List.map_nil,a.at_one]
  | cons i l ih =>
    rw [route,indices,List.map_cons,List.map_cons,a.at_one]
    cases i
    · exact congrArg (List.cons _) (ih (h.actionY.mul a))
    · exact congrArg (List.cons _) (ih (h.actionY.mul (h.actionX'.mul a)))

def tape := [false,true,false,false,false,false,true]

theorem complete (h : Oct x y) (inj : Function.Injective (state x y)) :
    ((route x y tape 1).map (fiber x)).Nodup ∧
      ∀ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y,
        fiber x t ∈ (route x y tape 1).map (fiber x) := by
  have nd : (indices tape id).Nodup := by decide
  have span : ∀ i, i ∈ indices tape id := by decide
  rw [h.states tape (identity _ _)]
  refine ⟨nd.map inj,fun t m => ?_⟩
  obtain ⟨p,hp,_⟩ := h.parity m
  exact List.mem_map.mpr ⟨p 0,span _,hp.at_one.symm⟩

end Oct

variable [Finite G] {S : Set G} {s t : S} {a b : G}

theorem Pair.trace_commutator (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹*a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  have o := p.oct h
  by_cases ny : (a⁻¹*b)^2 ∈ Subgroup.zpowers (a*b⁻¹)
  · exact p.trace_short hc vt (.inl (o.square_comm ny))
  by_cases nc : (a⁻¹*b)^3 ∈ Subgroup.zpowers (a*b⁻¹)
  · rcases o.cube_collision nc with e|e
    · apply p.left_inv.trace_hex hc vt
      simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using e
    · have eq : (a*b⁻¹)^3 = 1 := by
        apply (MulAut.conj a).injective
        rw [map_pow,map_one]
        change (a*(a*b⁻¹)*a⁻¹)^3 = 1
        rw [p.left_conj,e]
      apply p.right_inv.trace_hex hc vt
      simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using eq
  have inj := o.distinct ny nc
  have out := Oct.outside p.acube p.bcube o inj
  obtain ⟨nd,span⟩ := o.complete inj
  exact p.path_of_route hc out Oct.tape nd span


end Gillibert.Two
end

section
/-!
For (a b a b⁻¹)² = 1, the three b-conjugates of a have cubes and
squares of pairwise products equal to one.  The resulting short
identities will determine the twelve cosets of ⟨a b⟩ in the
nondegenerate case.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {a b x y z : G}

structure Triple (x y z : G) : Prop where
  x3 : x^3 = 1
  y3 : y^3 = 1
  z3 : z^3 = 1
  xy : x*y = y⁻¹*x⁻¹
  yz : y*z = z⁻¹*y⁻¹
  zx : z*x = x⁻¹*z⁻¹

private theorem triple_inv {x : G} (h : x^3 = 1) : x⁻¹*x⁻¹ = x := by
  simpa using cube_mul (show (x⁻¹)^3=1 by rw [inv_pow,h,inv_one])

namespace Triple

private theorem flip {x y : G} (h : x*y = y⁻¹*x⁻¹) : y*x = x⁻¹*y⁻¹ := by
  calc
    _ = x⁻¹*(x*y)*x := by group
    _ = _ := by rw [h];group

theorem long (h : Triple x y z) :
    (x*y*z)^2*(x*y) = x⁻¹*y*z := by
  have yy := cube_mul h.y3
  have ii : x⁻¹*x⁻¹ = x := triple_inv h.x3
  have jj : y⁻¹*y⁻¹ = y := triple_inv h.y3
  have kk : z⁻¹*z⁻¹ = z := triple_inv h.z3
  have xzx : x*z*x = z⁻¹ := by rw [flip h.zx,inv_mul_cancel_right]
  have zyz : z⁻¹*y⁻¹*z⁻¹ = y := by rw [← h.yz,mul_inv_cancel_right]
  calc
    _ = x*(y*z)*(x*y)*z*x*y := by rw [pow_two];simp only [mul_assoc]
    _ = x*z⁻¹*(y⁻¹*y⁻¹)*x⁻¹*z*x*y := by rw [h.yz,h.xy];group
    _ = x⁻¹*(x⁻¹*z⁻¹)*y*x⁻¹*z*x*y := by rw [jj,← mul_assoc,ii]
    _ = x⁻¹*z*(x*y)*x⁻¹*z*x*y := by rw [← h.zx];group
    _ = x⁻¹*z*y⁻¹*(x⁻¹*x⁻¹)*z*x*y := by rw [h.xy];group
    _ = x⁻¹*(z⁻¹*z⁻¹)*y⁻¹*(x*z*x)*y := by rw [ii,kk];group
    _ = x⁻¹*z⁻¹*(z⁻¹*y⁻¹*z⁻¹)*y := by rw [xzx];group
    _ = x⁻¹*(z⁻¹*y⁻¹) := by rw [zyz,mul_assoc _ y y,yy];group
    _ = _ := by rw [← h.yz,mul_assoc]

theorem short (h : Triple x y z) :
    (x*y*z)*x*z⁻¹*x = y⁻¹*z⁻¹ := by
  calc
    _ = (x*y)*(z*x)*z⁻¹*x := by group
    _ = y⁻¹*(x⁻¹*x⁻¹)*(z⁻¹*z⁻¹)*x := by rw [h.xy,h.zx];group
    _ = y⁻¹*(x*z*x) := by
      have ii : x⁻¹*x⁻¹ = x := triple_inv h.x3
      have kk : z⁻¹*z⁻¹ = z := triple_inv h.z3
      rw [ii,kk];group
    _ = _ := by rw [flip h.zx,inv_mul_cancel_right]

end Triple

structure Pentagon (a b : G) : Prop where
  ac : a^3 = 1
  bc : b^3 = 1
  rel : a*b*a*b⁻¹*a*b*a*b⁻¹=1

namespace Pentagon

theorem triple (p : Pentagon a b) : Triple a (b*a*b⁻¹) (b⁻¹*a*b) := by
  let c := MulAut.conj b
  have cy : c (b*a*b⁻¹) = b⁻¹*a*b := by
    change b*(b*a*b⁻¹)*b⁻¹ = _
    rw [← mul_assoc,← mul_assoc,cube_mul p.bc,mul_assoc]
    have eq : b⁻¹*b⁻¹ = b := triple_inv p.bc
    rw [eq]
  have cz : c (b⁻¹*a*b) = a := by
    change b*(b⁻¹*a*b)*b⁻¹ = _
    group
  have cx : c a = b*a*b⁻¹ := rfl
  have e : a*(b*a*b⁻¹) = (b*a*b⁻¹)⁻¹*a⁻¹ := by
    rw [← mul_inv_rev]
    apply eq_inv_of_mul_eq_one_left
    simpa only [mul_assoc] using p.rel
  have f := congrArg c e
  rw [map_mul,cx,cy,map_mul,map_inv,map_inv,cx,cy] at f
  have g := congrArg c f
  rw [map_mul,cy,cz,map_mul,map_inv,map_inv,cy,cz] at g
  have y3 : (b*a*b⁻¹)^3 = 1 := by rw [← cx,← map_pow,p.ac,map_one]
  have z3 : (b⁻¹*a*b)^3 = 1 := by rw [← cy,← map_pow,y3,map_one]
  exact ⟨p.ac,y3,z3,e,f,g⟩

theorem d3 (p : Pentagon a b) : (a*b)^3 = a*(b*a*b⁻¹)*(b⁻¹*a*b) := by
  have eq : b⁻¹*b⁻¹ = b := triple_inv p.bc
  calc
    _ = a*b*a*(b⁻¹*b⁻¹)*a*b := by rw [eq,pow_succ,pow_two];group
    _ = _ := by group

theorem d8 (p : Pentagon a b) : a*(b*a) = b⁻¹*a*(a*b)^8 := by
  have e : (a*b)^2*b = a*(b*a*b⁻¹) := by
    rw [pow_two,mul_assoc _ (a*b) b,mul_assoc a b b,cube_mul p.bc]
    group
  have f : (a*b)^8*b = a*(a*b)^3 := by
    calc
      _ = ((a*b)^3)^2*((a*b)^2*b) := by rw [← mul_assoc,← pow_mul,← pow_add]
      _ = a⁻¹*(b*a*b⁻¹)*(b⁻¹*a*b) := by rw [e,p.d3,p.triple.long]
      _ = _ := by rw [p.d3,← mul_assoc a,← mul_assoc a a,cube_mul p.ac]
  apply mul_right_cancel (b := b)
  rw [mul_assoc (b⁻¹*a),f,← mul_assoc (b⁻¹*a),mul_assoc b⁻¹ a a,cube_mul p.ac,
    pow_succ,pow_two]
  group

theorem invert (p : Pentagon a b) :
    (b*a⁻¹*b*a)*(a*b) = (a*b)^4*(b*a⁻¹*b*a) := by
  calc
    _ = (b*a*b⁻¹)⁻¹*(b⁻¹*a*b)⁻¹ := by
      rw [← mul_assoc, mul_assoc (b*a⁻¹*b) a a,cube_mul p.ac]
      have eq : b⁻¹*b⁻¹ = b := triple_inv p.bc
      rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_inv_rev,mul_inv_rev,inv_inv]
      rw [← mul_assoc,← mul_assoc,← mul_assoc b a⁻¹,mul_assoc _ b⁻¹ b⁻¹,eq]
    _ = (a*(b*a*b⁻¹)*(b⁻¹*a*b))*a*(b⁻¹*a*b)⁻¹*a := p.triple.short.symm
    _ = _ := by
      rw [← p.d3,pow_succ (a*b) 3]
      calc
        _ = (a*b)^3*a*b⁻¹*a⁻¹*b*a := by group
        _ = _ := by rw [← cube_mul p.bc];group

theorem periodic (p : Pentagon a b) :
    a⁻¹*b⁻¹*((a*b)*((a*b⁻¹)*(a*b⁻¹))) = a*b := by
  have e : a*b*(a*b⁻¹)*(a*b) = (a*b⁻¹)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [mul_assoc] using p.rel
  calc
    _ = a⁻¹*b⁻¹*((a*b⁻¹)⁻¹*(a*b)⁻¹*(a*b⁻¹)) := by rw [← e];group
    _ = (a⁻¹*a⁻¹)*b⁻¹*b⁻¹ := by group
    _ = a*b := by
      have i : a⁻¹*a⁻¹ = a := triple_inv p.ac
      have j : b⁻¹*b⁻¹ = b := triple_inv p.bc
      rw [i,mul_assoc,j]

end Pentagon
end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Pentagon

variable {G : Type} [Group G] {a b : G}

abbrev Q (a b : G) := G ⧸ Subgroup.zpowers (a*b)

def q (a b : G) (x : G) : Q a b := QuotientGroup.mk x

def labels (a b : G) : Fin 12 → Q a b :=
  let v := q a b 1
  let s := a • v
  let t := b⁻¹ • v
  let w := b • s
  let r := a⁻¹ • w
  ![v,s,a⁻¹ • v,t,w,b⁻¹ • s,a • t,a⁻¹ • t,r,b⁻¹ • (a • t),b • r,b⁻¹ • r]

def sa : Fin 12 → Fin 12 := ![1,2,0,6,5,8,7,3,4,11,9,10]
def sb : Fin 12 → Fin 12 := ![2,4,3,0,5,1,7,9,10,6,11,8]

private theorem twice {V : Type} [MulAction G V] (ac : a^3 = 1) (u : V) :
    a • a • u = a⁻¹ • u := by rw [← mul_smul,cube_mul ac]

theorem relation {V : Type} [MulAction G V] (p : Pentagon a b) (u : V) :
    a • b • a • b⁻¹ • u = b • a⁻¹ • b⁻¹ • a⁻¹ • u := by
  have eq : a*b*a*b⁻¹ = (a*b*a*b⁻¹)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using p.rel)
  simpa only [mul_inv_rev,inv_inv,mul_smul] using congrArg (· • u) eq

theorem table (p : Pentagon a b) :
    (∀ i, a • labels a b i = labels a b (sa i)) ∧
    (∀ i, b • labels a b i = labels a b (sb i)) := by
  let r := labels a b
  have a0 : a • r 0 = r 1 := rfl
  have i0 : a⁻¹ • r 0 = r 2 := rfl
  have a1 : a • r 1 = r 2 := twice p.ac (r 0)
  have a2 : a • r 2 = r 0 := smul_inv_smul _ _
  have j0 : b⁻¹ • r 0 = r 3 := rfl
  have b3 : b • r 3 = r 0 := smul_inv_smul _ _
  have b0 : b • r 0 = r 2 := by
    apply (MulAction.injective a)
    change a • b • r 0 = a • r 2
    rw [a2,← mul_smul]
    change q a b ((a*b)*1) = q a b 1
    rw [mul_one]
    exact (QuotientGroup.eq.mpr (by simpa using Subgroup.mem_zpowers (a*b))).symm
  have b2 : b • r 2 = r 3 := by rw [← b0,twice p.bc,j0]
  have j2 : b⁻¹ • r 2 = r 0 := inv_smul_eq_iff.mpr b0.symm
  have j3 : b⁻¹ • r 3 = r 2 := inv_smul_eq_iff.mpr b2.symm
  have b1 : b • r 1 = r 4 := rfl
  have j1 : b⁻¹ • r 1 = r 5 := rfl
  have b4 : b • r 4 = r 5 := twice p.bc (r 1)
  have b5 : b • r 5 = r 1 := smul_inv_smul _ _
  have a3 : a • r 3 = r 6 := rfl
  have i3 : a⁻¹ • r 3 = r 7 := rfl
  have a6 : a • r 6 = r 7 := twice p.ac (r 3)
  have a7 : a • r 7 = r 3 := smul_inv_smul _ _
  have a4 : a • r 4 = r 5 := by
    change q a b (a*(b*(a*1))) = q a b (b⁻¹*(a*1))
    rw [mul_one,p.d8]
    exact QuotientGroup.mk_mul_of_mem _ ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _)
  have i4 : a⁻¹ • r 4 = r 8 := rfl
  have a5 : a • r 5 = r 8 := by rw [← a4,twice p.ac,i4]
  have a8 : a • r 8 = r 4 := smul_inv_smul _ _
  have b6 : b • r 6 = r 7 := by
    have e := p.relation (r 0)
    rw [j0,a3,i0,j2,i0,b2] at e
    exact (MulAction.injective a) (e.trans a7.symm)
  have j6 : b⁻¹ • r 6 = r 9 := rfl
  have b7 : b • r 7 = r 9 := by rw [← b6,twice p.bc,j6]
  have b9 : b • r 9 = r 6 := smul_inv_smul _ _
  have b8 : b • r 8 = r 10 := rfl
  have b10 : b • r 10 = r 11 := twice p.bc (r 8)
  have b11 : b • r 11 = r 8 := smul_inv_smul _ _
  have a10 : a • r 10 = r 9 := by
    have e := p.relation (r 1)
    rw [j1,a5,b8,inv_smul_eq_iff.mpr a0.symm,j0,i3,b7] at e
    exact e
  have a9 : a • r 9 = r 11 := by
    have e := p.relation (r 6)
    rw [j6,inv_smul_eq_iff.mpr a3.symm,j3,inv_smul_eq_iff.mpr a1.symm,b1] at e
    apply MulAction.injective b
    apply MulAction.injective a
    change a • b • a • r 9 = a • b • r 11
    rw [e,b11,a8]
  have a11 : a • r 11 = r 10 := by
    rw [← a9,← a10,twice p.ac,inv_smul_smul]
  constructor
  · intro i
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
    · exact a8
    · exact a9
    · exact a10
    · exact a11
  · intro i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
    · exact b8
    · exact b9
    · exact b10
    · exact b11

end Gillibert.Two.Pentagon
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Pentagon

variable {G : Type} [Group G] {a b : G}

theorem distinct (p : Pentagon a b) (na : a ∉ Subgroup.zpowers (a*b))
    (nc : (a*b)^3 ≠ 1) : Function.Injective (labels a b) := by
  let r := labels a b
  obtain ⟨ta,tb⟩ := p.table
  let step := sa ∘ sb
  have move (i : Fin 12) : a • b • r i = r (step i) := by
    unfold r step
    rw [tb,ta];rfl
  have m0 : a • b • r 0 = r 0 := move 0
  let good := fun i : Fin 12 => r i ≠ r 0
  have next (i : Fin 12) (e : good i) : good (step i) := by
    intro t
    exact e (MulAction.injective b (MulAction.injective a (((move i).trans t).trans m0.symm)))
  have g1 : good 1 := by
    intro e
    change q a b (a*1) = q a b 1 at e
    rw [mul_one] at e
    exact na (by simpa using QuotientGroup.eq.mp e.symm)
  have g5 : good 5 := next 1 g1
  have g2 : good 2 := next 5 g5
  have g6 : good 6 := next 2 g2
  have g3 : good 3 := next 6 g6
  have g4 : good 4 := by
    intro e
    have e8 : r 8 = r 0 := by
      exact ((move 4).symm.trans (congrArg (fun u => a • b • u) e)).trans m0
    have eq : r 5 = r 4 :=
      ((ta 4).symm.trans (congrArg (fun u => a • u) (e.trans e8.symm))).trans (ta 8)
    exact g5 (eq.trans e)
  have g8 : good 8 := next 4 g4
  have g9 : good 9 := next 8 g8
  have g7 : good 7 := next 9 g9
  have g11 : good 11 := next 7 g7
  have g10 : good 10 := by
    intro e
    change q a b (b*(a⁻¹*(b*(a*1)))) = q a b 1 at e
    have m : b*a⁻¹*b*a ∈ Subgroup.zpowers (a*b) := by
      simpa only [inv_one,one_mul,mul_one,mul_assoc] using QuotientGroup.eq.mp e.symm
    have c : Commute (b*a⁻¹*b*a) (a*b) := setLike_mul_comm m (Subgroup.mem_zpowers _)
    have d := mul_right_cancel (c.eq.symm.trans p.invert)
    apply nc
    apply mul_right_cancel (b := a*b)
    rw [← pow_succ,one_mul]
    exact d.symm
  let clear := fun i : Fin 12 => ∀ j, r i = r j → i = j
  have base : clear 0 := by
    intro j e
    fin_cases j
    · rfl
    · exact (g1 e.symm).elim
    · exact (g2 e.symm).elim
    · exact (g3 e.symm).elim
    · exact (g4 e.symm).elim
    · exact (g5 e.symm).elim
    · exact (g6 e.symm).elim
    · exact (g7 e.symm).elim
    · exact (g8 e.symm).elim
    · exact (g9 e.symm).elim
    · exact (g10 e.symm).elim
    · exact (g11 e.symm).elim
  have sa' : ∀ i j, sa i = sa j → i = j := by decide
  have sb' : ∀ i j, sb i = sb j → i = j := by decide
  have left (i : Fin 12) (e : clear (sa i)) : clear i := by
    intro j t
    exact sa' i j (e _ (((ta i).symm.trans (congrArg (fun u => a • u) t)).trans (ta j)))
  have right (i : Fin 12) (e : clear (sb i)) : clear i := by
    intro j t
    exact sb' i j (e _ (((tb i).symm.trans (congrArg (fun u => b • u) t)).trans (tb j)))
  have c2 := left 2 base
  have c1 := left 1 c2
  have c3 := right 3 base
  have c5 := right 5 c1
  have c4 := right 4 c5
  have c7 := left 7 c3
  have c6 := left 6 c7
  have c8 := left 8 c4
  have c9 := right 9 c6
  have c10 := left 10 c9
  have c11 := left 11 c10
  intro i
  fin_cases i
  · exact base
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11

theorem onto {S : Set G} {s t : S} (p : Pentagon a b) (pair : Pair s t a b)
    (hc : (gGraph G S).Connected) : Function.Surjective (labels a b) := by
  obtain ⟨ta,tb⟩ := p.table
  let r := labels a b
  have top := pair.ambient hc (Subgroup.closure ({a,b} : Set G))
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
  have m : x ∈ Subgroup.closure ({a,b} : Set G) := by rw [top];trivial
  have e : ∃ i, r i = x • r 0 := by
    induction m using Subgroup.closure_induction_left with
    | one => exact ⟨0,(one_smul _ _).symm⟩
    | mul_left u hu v _ ih =>
      obtain ⟨i,hi⟩ := ih
      rw [mul_smul,← hi]
      rcases (show u = a ∨ u = b from hu) with e|e
      · rw [e];exact ⟨sa i,(ta i).symm⟩
      · rw [e];exact ⟨sb i,(tb i).symm⟩
    | inv_mul_cancel u hu v _ ih =>
      obtain ⟨i,hi⟩ := ih
      rw [mul_smul,← hi]
      rcases (show u = a ∨ u = b from hu) with e|e
      · rw [e,← cube_mul p.ac,mul_smul]
        exact ⟨sa (sa i),by unfold r;rw [ta,ta]⟩
      · rw [e,← cube_mul p.bc,mul_smul]
        exact ⟨sb (sb i),by unfold r;rw [tb,tb]⟩
  obtain ⟨i,hi⟩ := e
  change r i = q a b (x*1) at hi
  rw [mul_one] at hi
  exact ⟨i,hi⟩

end Gillibert.Two.Pentagon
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
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Pentagon

variable {G : Type} [Group G] {a b : G}

def starts : List (Fin 12) := [0,6,11,4]

def seed (a b : G) : List G :=
  [1,a*b⁻¹,(a*b⁻¹)*(a*b⁻¹),(a*b)*((a*b⁻¹)*(a*b⁻¹))]

def picked (a b : G) : Set G := {x | q a b x ∈ starts.map (labels a b)}

theorem seed_map (p : Pentagon a b) :
    (seed a b).map (q a b) = starts.map (labels a b) := by
  obtain ⟨ta,tb⟩ := p.table
  have e0 : q a b 1 = labels a b 0 := rfl
  have e6 : q a b (a*b⁻¹) = labels a b 6 := by
    change q a b (a*b⁻¹) = q a b (a*(b⁻¹*1))
    rw [mul_one]
  have e11 : q a b ((a*b⁻¹)*(a*b⁻¹)) = labels a b 11 := by
    change (a*b⁻¹) • q a b (a*b⁻¹) = _
    rw [mul_smul,e6]
    exact ta 9
  have e4 : q a b ((a*b)*((a*b⁻¹)*(a*b⁻¹))) = labels a b 4 := by
    change (a*b) • q a b ((a*b⁻¹)*(a*b⁻¹)) = _
    rw [mul_smul,e11,tb,ta]
    rfl
  simp only [seed,starts,List.map_cons,List.map_nil,e0,e6,e11,e4]

theorem rows (p : Pentagon a b) (inj : Function.Injective (labels a b)) :
    Rows (picked a b) (Subgroup.zpowers (a*b)) (seed a b) := by
  have nd : ((seed a b).map (q a b)).Nodup := by
    rw [p.seed_map]
    exact (show starts.Nodup by decide).map inj
  constructor
  · have pair : (seed a b).Pairwise (fun i j => q a b i ≠ q a b j) :=
      List.pairwise_map.mp nd
    exact pair.imp (fun {_ _} ne eq => ne (QuotientGroup.eq.mpr eq))
  · intro x hx
    change q a b x ∈ starts.map (labels a b)
    rw [← p.seed_map]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  · intro x hx
    change q a b x ∈ starts.map (labels a b) at hx
    rw [← p.seed_map] at hx
    obtain ⟨z,hz,e⟩ := List.mem_map.mp hx
    exact ⟨z,hz,QuotientGroup.eq.mp e⟩

theorem stable (a b : G) : ∀ x ∈ picked a b, ∀ h ∈ Subgroup.zpowers (a*b), x*h ∈ picked a b := by
  intro x hx h hh
  have e : q a b (x*h) = q a b x := QuotientGroup.mk_mul_of_mem _ hh
  change q a b (x*h) ∈ starts.map (labels a b)
  rw [e];exact hx

def Good (f : Fin 12 → Fin 12) : Prop :=
  (∀ i, i ∈ starts ∨ f i ∈ starts ∨ f (f i) ∈ starts) ∧
  ∀ i, i ∈ starts → f i ∉ starts ∧ f (f i) ∉ starts

theorem trans {S : Set G} (inj : Function.Injective (labels a b))
    (sur : Function.Surjective (labels a b)) (u : S) (c : G)
    (sg : Subgroup.zpowers (u:G) = Subgroup.zpowers c) (hc : c^3 = 1)
    (f : Fin 12 → Fin 12) (table : ∀ i, c • labels a b i = labels a b (f i)) (good : Good f) :
    (∀ x, ∃ k ∈ picked a b, point u k = point u x) ∧
    ∀ x ∈ picked a b, ∀ y ∈ picked a b, point u x = point u y → x = y := by
  have move {x : G} {i : Fin 12} (e : labels a b i = q a b x) :
      labels a b (f i) = q a b (c*x) := by rw [← table,e];rfl
  constructor
  · intro x
    obtain ⟨i,e⟩ := sur (q a b x)
    rcases good.1 i with z|z|z
    · exact ⟨x,List.mem_map.mpr ⟨i,z,e⟩,rfl⟩
    · refine ⟨c*x,List.mem_map.mpr ⟨f i,z,move e⟩,?_⟩
      symm
      rw [pt_eq,sg,mul_inv_cancel_right]
      exact Subgroup.mem_zpowers _
    · refine ⟨c*(c*x),List.mem_map.mpr ⟨f (f i),z,move (move e)⟩,?_⟩
      symm
      rw [pt_eq,sg,← mul_assoc,mul_inv_cancel_right]
      exact (Subgroup.zpowers c).mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  · intro x hx y hy eq
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,g⟩ := List.mem_map.mp hy
    rw [pt_eq,sg] at eq
    rcases mem_three hc eq with z|z|z
    · exact (mul_inv_eq_one.mp z).symm
    · have h : c*x = y := by rw [← z,inv_mul_cancel_right]
      have he := move e
      rw [h] at he
      exact ((good.2 i hi).1 ((inj (he.trans g.symm)).symm ▸ hj)).elim
    · have h : c*(c*x) = y := by rw [← mul_assoc,cube_mul hc,← z,inv_mul_cancel_right]
      have he := move (move e)
      rw [h] at he
      exact ((good.2 i hi).2 ((inj (he.trans g.symm)).symm ▸ hj)).elim

theorem transversal {S : Set G} {s t : S} (p : Pentagon a b) (pair : Pair s t a b)
    (hc : (gGraph G S).Connected) (inj : Function.Injective (labels a b)) :
    Core.Transversal S (picked a b) := by
  obtain ⟨l,r⟩ := p.table
  have sl := trans inj (p.onto pair hc) s a pair.left p.ac sa l (by unfold Good;decide)
  have sr := trans inj (p.onto pair hc) t b pair.right p.bc sb r (by unfold Good;decide)
  constructor
  · intro u
    rcases pair.all u with e|e
    · rw [e];exact sl.1
    · rw [e];exact sr.1
  · intro u x y hx hy eq
    rcases pair.all u with e|e
    · rw [e] at eq; exact sl.2 x hx y hy eq
    · rw [e] at eq; exact sr.2 x hx y hy eq

end Gillibert.Two.Pentagon
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b : G}

theorem Pair.join_step (p : Pair s t a b) (x : G) : Core.CanJoin s x ((a*b)*x) := by
  refine ⟨t,p.ne,?_⟩
  rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
  exact ⟨p.ne.symm,a,Subgroup.mem_zpowers _,b,Subgroup.mem_zpowers _,rfl⟩

theorem Pair.seed_chain (p : Pair s t a b) : (Pentagon.seed a b).IsChain (Core.CanJoin s) := by
  refine List.isChain_cons_cons.mpr ⟨?_,List.isChain_cons_cons.mpr ⟨?_,
    List.isChain_cons_cons.mpr ⟨?_,by simp⟩⟩⟩
  · simpa only [mul_one] using p.right_inv.join_step 1
  · exact p.right_inv.join_step _
  · exact p.join_step _

variable [Finite G]

theorem cyclic_lists (d : G) : Core.Lists {d} (Subgroup.zpowers d) := by
  have one : Core.Lists {d} (⊥ : Subgroup G) :=
    ⟨[1],by simp,by simp,by simp⟩
  have norm : d ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,Subgroup.map_bot]
  simpa only [bot_sup_eq] using Core.extend_lists one (show d ∈ ({d} : Set G) from rfl) norm

theorem Pair.trace_pentagon (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (p : Pair s t a b) (h : a*b*a*b⁻¹*a*b*a*b⁻¹=1) : HasPath S := by
  have e : Pentagon a b := ⟨p.acube,p.bcube,h⟩
  by_cases na : a ∈ Subgroup.zpowers (a*b)
  · have c : Commute a (a*b) := setLike_mul_comm na (Subgroup.mem_zpowers _)
    apply p.trace_comm hc vt
    exact mul_left_cancel (a := a) (c.eq.trans (mul_assoc _ _ _))
  by_cases nc : (a*b)^3 = 1
  · apply p.trace_hex hc vt
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using nc
  have inj := e.distinct na nc
  have : Nontrivial S := ⟨s,t,p.ne⟩
  refine path_of_seed s (e.transversal p hc inj) (Pentagon.stable a b) (e.rows inj)
    p.seed_chain (a := 1) (b := (a*b)*((a*b⁻¹)*(a*b⁻¹))) rfl rfl ?_ (cyclic_lists (a*b))
  intro c hc
  change c = a*b at hc
  rw [one_mul,hc]
  simpa only [e.periodic] using p.left_inv.right_inv.join_step ((a*b)*((a*b⁻¹)*(a*b⁻¹)))


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G} {s t : S}

def Octagonal (S : Set G) : Prop :=
  ∃ (s t : S) (a b : G), Pair s t a b ∧ (a*b)^4 = 1

private theorem oct_rotate {x y : G} (h : x*y=1) : y*x=1 := by
  rw [← inv_eq_of_mul_eq_one_right h, inv_mul_cancel]

section
variable [Finite G] (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include conn vt

private theorem oct0 (p : Pair s t a b) (e f g j : G)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (hg : g = a ∨ g = a⁻¹)
    (hj : j = b ∨ j = b⁻¹)
    (rel : a*b*a*b*e*f*g*j = 1) : HasPath S ∨ Octagonal S := by
  rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rcases hg with hg|hg <;>
    rcases hj with hj|hj <;>
    rw [he,hf,hg,hj] at rel
  · exact .inr ⟨s,t,a,b,p,by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using rel⟩
  · apply Or.inl
    apply p.trace_a conn vt
    exact rel
  · apply Or.inl
    apply p.flip.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_b conn vt
    exact rel
  · apply Or.inl
    apply p.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_c conn vt
    exact rel
  · apply Or.inl
    apply p.flip.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_d conn vt
    exact rel
  · apply Or.inl
    apply p.flip.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_e conn vt
    exact rel
  · apply Or.inl
    apply p.flip.trace_c conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a⁻¹*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_f conn vt
    exact rel
  · apply Or.inl
    apply p.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.left_inv.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b*a⁻¹*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_72 conn vt
    exact rel

private theorem oct1 (p : Pair s t a b) (e f g j : G)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (hg : g = a ∨ g = a⁻¹)
    (hj : j = b ∨ j = b⁻¹)
    (rel : a*b*a*b⁻¹*e*f*g*j = 1) : HasPath S ∨ Octagonal S := by
  rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rcases hg with hg|hg <;>
    rcases hj with hj|hj <;>
    rw [he,hf,hg,hj] at rel
  · apply Or.inl
    apply p.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹) (y := a*b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_pentagon conn vt
    exact rel
  · apply Or.inl
    apply p.flip.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_g conn vt
    exact rel
  · apply Or.inl
    apply p.trace_c conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.right_inv.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b) (y := a*b⁻¹*a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.right_inv.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b) (y := a*b⁻¹*a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.right_inv.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a⁻¹*b) (y := a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.left_inv.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹) (y := a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_81 conn vt
    exact rel
  · apply Or.inl
    apply p.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.left_inv.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_72 conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a*b⁻¹*a⁻¹*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.left_inv.right_inv.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a) (y := b⁻¹*a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)

private theorem oct2 (p : Pair s t a b) (e f g j : G)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (hg : g = a ∨ g = a⁻¹)
    (hj : j = b ∨ j = b⁻¹)
    (rel : a*b*a⁻¹*b*e*f*g*j = 1) : HasPath S ∨ Octagonal S := by
  rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rcases hg with hg|hg <;>
    rcases hj with hj|hj <;>
    rw [he,hf,hg,hj] at rel
  · apply Or.inl
    apply p.flip.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹) (y := b*a*b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹) (y := b*a*b*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_pentagon conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹) (y := b*a*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.right_inv.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b) (y := a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_81 conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_c conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a⁻¹*b*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_a conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.left_inv.trace_72 conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)

private theorem oct3 (p : Pair s t a b) (e f g j : G)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (hg : g = a ∨ g = a⁻¹)
    (hj : j = b ∨ j = b⁻¹)
    (rel : a*b*a⁻¹*b⁻¹*e*f*g*j = 1) : HasPath S ∨ Octagonal S := by
  rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rcases hg with hg|hg <;>
    rcases hj with hj|hj <;>
    rw [he,hf,hg,hj] at rel
  · apply Or.inl
    apply p.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹) (y := a*b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹) (y := a*b*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.right_inv.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹*a) (y := b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_commutator conn vt
    exact rel
  · apply Or.inl
    apply p.flip.left_inv.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.left_inv.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_81 conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.left_inv.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.flip.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.right_inv.trace_81 conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹*a⁻¹*b) (y := a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.left_inv.trace_e conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹) (y := a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.left_inv.right_inv.trace_g conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.trace_72 conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.left_inv.right_inv.trace_f conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.left_inv.right_inv.trace_d conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply Or.inl
    apply p.left_inv.right_inv.trace_b conn vt
    simpa only [mul_assoc,inv_inv] using oct_rotate (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)

theorem Pair.trace_word8 (p : Pair s t a b) (c d e f g j : G)
    (hc : c = a ∨ c = a⁻¹) (hd : d = b ∨ d = b⁻¹)
    (he : e = a ∨ e = a⁻¹) (hf : f = b ∨ f = b⁻¹)
    (hg : g = a ∨ g = a⁻¹) (hj : j = b ∨ j = b⁻¹)
    (rel : a*b*c*d*e*f*g*j = 1) : HasPath S ∨ Octagonal S := by
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exact oct0 conn vt p e f g j he hf hg hj rel
  · exact oct1 conn vt p e f g j he hf hg hj rel
  · exact oct2 conn vt p e f g j he hf hg hj rel
  · exact oct3 conn vt p e f g j he hf hg hj rel


end
end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G}

/-- Subgroup contained in every vertex stabilizer. -/
def common (S : Set G) : Subgroup G := ⨅ s : S, Subgroup.zpowers (s : G)

theorem common_le (s : S) : common S ≤ Subgroup.zpowers (s : G) :=
  iInf_le (fun u : S => Subgroup.zpowers (u : G)) s

theorem common_central (hc : (gGraph G S).Connected) : common S ≤ Subgroup.center G := by
  intro k hk
  let C := Subgroup.centralizer ({k} : Set G)
  have incl : Subgroup.closure S ≤ C := by
    apply (Subgroup.closure_le C).mpr
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain rfl : y = k := hy
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (common_le (⟨x,hx⟩ : S) hk)
    change x ^ (i : ℤ) = y at hi
    rw [← hi]
    exact (Commute.refl x).zpow_left i
  rw [Core.generates hc] at incl
  exact Subgroup.mem_center_iff.mpr fun x =>
    (Subgroup.mem_centralizer_iff.mp (incl (show x ∈ (⊤ : Subgroup G) by trivial)) k rfl).symm

theorem common_normal (hc : (gGraph G S).Connected) : (common S).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_center_iff.mp (common_central hc hn) g, mul_inv_cancel_right]
  exact hn

variable {f : G →* H}

theorem image_zpowers (a x : G) (hk : f.ker ≤ Subgroup.zpowers a) :
    f x ∈ Subgroup.zpowers (f a) ↔ x ∈ Subgroup.zpowers a := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hx
    have mem : x * (a^i)⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
    simpa using (Subgroup.zpowers a).mul_mem (hk mem)
      ((Subgroup.zpowers a).zpow_mem (Subgroup.mem_zpowers a) i)
  · intro hx
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, (map_zpow f _ _).symm⟩

theorem common_image_bot (surj : Function.Surjective f) (ker : f.ker = common S) :
    common (f '' S) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := surj x
  apply MonoidHom.mem_ker.mp
  rw [ker]
  apply Subgroup.mem_iInf.mpr
  intro s
  apply (image_zpowers _ _ (ker.le.trans (common_le s))).mp
  exact common_le (⟨f s, Set.mem_image_of_mem f s.2⟩ : f '' S) hx

def tagMap (f : G →* H) (s : S) : f '' S := ⟨f s, Set.mem_image_of_mem f s.2⟩

noncomputable def vertexMap (f : G →* H) (v : Vertex G S) : Vertex H (f '' S) :=
  point (tagMap f v.1) (f (pt_covers v).choose)

theorem point_image_iff (ker : f.ker ≤ common S) (s : S) (x y : G) :
    point (tagMap f s) (f x) = point (tagMap f s) (f y) ↔ point s x = point s y := by
  rw [pt_eq, pt_eq, ← map_inv, ← map_mul]
  exact image_zpowers _ _ (ker.trans (common_le s))

theorem vertexMap_point (ker : f.ker ≤ common S) (s : S) (x : G) :
    vertexMap f (point s x) = point (tagMap f s) (f x) :=
  (point_image_iff ker _ _ _).mpr (pt_covers (point s x)).choose_spec

theorem vertex_as_point (v : Vertex G S) : ∃ s : S, ∃ x, point s x = v := ⟨v.1,pt_covers v⟩

theorem vertexMap_bijective (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) : Function.Bijective (vertexMap (S := S) f) := by
  constructor
  · intro v w h
    obtain ⟨s,x,rfl⟩ := vertex_as_point v
    obtain ⟨t,y,rfl⟩ := vertex_as_point w
    rw [vertexMap_point ker, vertexMap_point ker] at h
    have eq : s = t := Subtype.ext (inj s.2 t.2
      (congrArg (fun z : Vertex H (f '' S) => z.1.val) h))
    subst t
    exact (point_image_iff ker _ _ _).mp h
  · intro v
    obtain ⟨⟨_,u,hu,rfl⟩,x,rfl⟩ := vertex_as_point v
    obtain ⟨y,rfl⟩ := surj x
    exact ⟨point (⟨u,hu⟩ : S) y,vertexMap_point ker _ _⟩

theorem adj_iff_points (v w : Vertex G S) :
    (gGraph G S).Adj v w ↔
      v.1 ≠ w.1 ∧ ∃ x, point v.1 x = v ∧ point w.1 x = w := by
  change (_ ∧ ∃ _, _ ∧ _) ↔ _
  simp only [Core.pt_rep_iff]

theorem vertexMap_adj (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) (v w : Vertex G S) :
    (gGraph H (f '' S)).Adj (vertexMap f v) (vertexMap f w) ↔ (gGraph G S).Adj v w := by
  rw [adj_iff_points, adj_iff_points]
  change (tagMap f v.1 ≠ tagMap f w.1 ∧ ∃ x, point (tagMap f v.1) x = vertexMap f v ∧
    point (tagMap f w.1) x = vertexMap f w) ↔ _
  have b := vertexMap_bijective ker surj inj
  constructor
  · rintro ⟨hne,x,hv,hw⟩
    obtain ⟨y,rfl⟩ := surj x
    rw [← vertexMap_point ker] at hv hw
    exact ⟨fun h => hne (congrArg (tagMap f) h),y,b.1 hv,b.1 hw⟩
  · rintro ⟨hne,x,hv,hw⟩
    refine ⟨fun h => hne (Subtype.ext (inj v.1.2 w.1.2 (congrArg Subtype.val h))),f x,?_⟩
    rw [← vertexMap_point ker, ← vertexMap_point ker, hv, hw]
    simp

noncomputable def imageIso (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) : gGraph G S ≃g gGraph H (f '' S) :=
  ⟨Equiv.ofBijective _ (vertexMap_bijective ker surj inj), fun {_ _} => vertexMap_adj ker surj inj _ _⟩

theorem vt_transport {V W : Type} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (iso : Γ ≃g Δ) (vt : IsVertexTransitive Γ) : IsVertexTransitive Δ := by
  intro x y
  obtain ⟨φ,h⟩ := vt (iso.symm x) (iso.symm y)
  exact ⟨(iso.symm.trans φ).trans iso, by simpa using congrArg iso h⟩

theorem trace_transport {V W : Type} [DecidableEq V] [DecidableEq W]
    {Γ : SimpleGraph V} {Δ : SimpleGraph W} (iso : Γ ≃g Δ)
    (ht : ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ (u v : W) (p : Δ.Walk u v), p.IsHamiltonian := by
  obtain ⟨u,v,p,hp⟩ := ht
  exact ⟨iso u, iso v,p.map iso.toHom,hp.map _ iso.toEquiv.bijective⟩





end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S}

def Turn (u : S) (x : G) : Prop := x ≠ 1 ∧ x ∈ Subgroup.zpowers (u : G)

theorem turn_choice {u : S} {x : G} (cube : ∀ r : S, (r : G)^3 = 1)
    (hx : Turn u x) : x = (u : G) ∨ x = (u : G)⁻¹ :=
  (mem_three (cube u) hx.2).resolve_left hx.1

theorem turn_related {u : S} {x y : G} (cube : ∀ r : S, (r : G)^3 = 1)
    (hx : Turn u x) (hy : Turn u y) : x = y ∨ x = y⁻¹ := by
  rcases turn_choice cube hx with a|a <;> rcases turn_choice cube hy with b|b <;> simp [a,b]

theorem turn_pair {u v : S} {x y : G} (all : ∀ r : S, r = s ∨ r = t)
    (cube : ∀ r : S, (r : G)^3 = 1) (hne : u ≠ v)
    (hx : Turn u x) (hy : Turn v y) : Pair u v x y := by
  have p : Pair u v (u : G) (v : G) := by
    refine ⟨hne,?_,rfl,rfl,cube u,cube v⟩
    intro w
    rcases all u with a|a <;> rcases all v with b|b <;>
      rcases all w with c|c <;> exact (by grind)
  rcases turn_choice cube hx with a|a <;> rcases turn_choice cube hy with b|b <;> rw [a,b]
  · exact p
  · exact p.right_inv
  · exact p.left_inv
  · exact p.left_inv.right_inv

theorem repeat_tag (all : ∀ r : S, r = s ∨ r = t)
    {u v w : Vertex G S} (e : (gGraph G S).Adj u v) (f : (gGraph G S).Adj v w) : u.1 = w.1 := by
  have h := e.1
  have k := f.1
  rcases all u.1 with a|a <;> rcases all v.1 with b|b <;>
    rcases all w.1 with c|c <;> exact (by grind)

theorem turn_of_adj (all : ∀ r : S, r = s ∨ r = t)
    {u v w : Vertex G S} {x y : G} (e : (gGraph G S).Adj u v) (f : (gGraph G S).Adj v w)
    (ne : u ≠ w)
    (hx : point u.1 x = u ∧ point v.1 x = v) (hy : point v.1 y = v ∧ point w.1 y = w) :
    Turn v.1 (x*y⁻¹) := by
  refine ⟨fun h => ne ?_, (pt_eq v.1 y x).mp (hy.1.trans hx.2.symm)⟩
  exact hx.1.symm.trans (by rw [mul_inv_eq_one.mp h,repeat_tag all e f]; exact hy.2)

private theorem edge_label {v w : Vertex G S} (e : (gGraph G S).Adj v w) :
    ∃ x : G, point v.1 x = v ∧ point w.1 x = w := ((adj_iff_points _ _).mp e).2

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (all : ∀ r : S, r = s ∨ r = t) (cube : ∀ r : S, (r : G)^3 = 1)
include hc vt all cube

theorem trace_square {v0 v1 v2 v3 : Vertex G S}
    (e0 : (gGraph G S).Adj v0 v1) (e1 : (gGraph G S).Adj v1 v2)
    (e2 : (gGraph G S).Adj v2 v3) (e3 : (gGraph G S).Adj v3 v0)
    (n0 : v0 ≠ v2) (n1 : v1 ≠ v3) : HasPath S := by
  obtain ⟨x0,h0⟩ := edge_label e0
  obtain ⟨x1,h1⟩ := edge_label e1
  obtain ⟨x2,h2⟩ := edge_label e2
  obtain ⟨x3,h3⟩ := edge_label e3
  have a := turn_of_adj all e0 e1 n0 h0 h1
  have b := turn_of_adj all e1 e2 n1 h1 h2
  have c := turn_of_adj all e2 e3 n0.symm h2 h3
  have d := turn_of_adj all e3 e0 n1.symm h3 h0
  rw [← repeat_tag all e1 e2] at c
  rw [← repeat_tag all e2 e3] at d
  exact (turn_pair all cube e1.1 a b).trace_word4 hc vt _ _
    (turn_related cube c a) (turn_related cube d b) (by group)

theorem trace_hexagon {v0 v1 v2 v3 v4 v5 : Vertex G S}
    (e0 : (gGraph G S).Adj v0 v1) (e1 : (gGraph G S).Adj v1 v2)
    (e2 : (gGraph G S).Adj v2 v3) (e3 : (gGraph G S).Adj v3 v4)
    (e4 : (gGraph G S).Adj v4 v5) (e5 : (gGraph G S).Adj v5 v0)
    (n0 : v0 ≠ v2) (n1 : v1 ≠ v3) (n2 : v2 ≠ v4)
    (n3 : v3 ≠ v5) (n4 : v4 ≠ v0) (n5 : v5 ≠ v1) : HasPath S := by
  obtain ⟨x0,h0⟩ := edge_label e0
  obtain ⟨x1,h1⟩ := edge_label e1
  obtain ⟨x2,h2⟩ := edge_label e2
  obtain ⟨x3,h3⟩ := edge_label e3
  obtain ⟨x4,h4⟩ := edge_label e4
  obtain ⟨x5,h5⟩ := edge_label e5
  have a := turn_of_adj all e0 e1 n0 h0 h1
  have b := turn_of_adj all e1 e2 n1 h1 h2
  have c := turn_of_adj all e2 e3 n2 h2 h3
  have d := turn_of_adj all e3 e4 n3 h3 h4
  have e := turn_of_adj all e4 e5 n4 h4 h5
  have f := turn_of_adj all e5 e0 n5 h5 h0
  rw [← repeat_tag all e1 e2] at c
  rw [← repeat_tag all e2 e3] at d
  rw [repeat_tag all e5 e0] at e
  rw [repeat_tag all e0 e1] at f
  exact (turn_pair all cube e1.1 a b).trace_word6 hc vt _ _ _ _
    (turn_related cube c a) (turn_related cube d b) (turn_related cube e a)
    (turn_related cube f b) (by group)

theorem trace_short_cycle (ne : s ≠ t) {u : Vertex G S}
    (p : (gGraph G S).Walk u u) (cy : p.IsCycle) (bound : p.length ≤ 7) : HasPath S := by
  have lower := cy.three_le_length
  obtain ⟨k,hk⟩ := SimpleGraph.two_colorable_iff_forall_loop_even.mp
    (two_tags s t ne all).isBipartite u p
  have adj (i : ℕ) (hi : i < p.length) := p.adj_getVert_succ hi
  have last (i : ℕ) (hi : i+1 = p.length) :
      (gGraph G S).Adj (p.getVert i) (p.getVert 0) := by
    simpa only [hi,p.getVert_zero,p.getVert_length] using adj i (by omega)
  have different (i j : ℕ) (hi : i < p.length) (hj : j < p.length) (neq : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun h => neq (cy.getVert_injOn' (by simp; omega) (by simp; omega) h)
  rcases (show p.length = 4 ∨ p.length = 6 by omega) with len|len
  · exact trace_square hc vt all cube (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega))
      (last 3 (by omega)) (different 0 2 (by omega) (by omega) (by decide))
      (different 1 3 (by omega) (by omega) (by decide))
  · exact trace_hexagon hc vt all cube (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega))
      (adj 3 (by omega)) (adj 4 (by omega)) (last 5 (by omega))
      (different 0 2 (by omega) (by omega) (by decide))
      (different 1 3 (by omega) (by omega) (by decide))
      (different 2 4 (by omega) (by omega) (by decide))
      (different 3 5 (by omega) (by omega) (by decide))
      (different 4 0 (by omega) (by omega) (by decide))
      (different 5 1 (by omega) (by omega) (by decide))

theorem path_of_short_girth (ne : s ≠ t) (small : (gGraph G S).egirth < 8) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have hna : ¬ (gGraph G S).IsAcyclic := by
    intro ha
    rw [ha.egirth_eq_top] at small
    exact (not_lt_of_ge le_top) small
  obtain ⟨u,p,cy,len⟩ := SimpleGraph.exists_egirth_eq_length.mpr hna
  rw [len] at small
  have hn : p.length < 8 := by exact_mod_cast small
  exact trace_short_cycle hc vt all cube ne p cy (by omega)

end

end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S}

private theorem octEdge {v w : Vertex G S} (e : (gGraph G S).Adj v w) :
    ∃ x : G, point v.1 x = v ∧ point w.1 x = w := ((adj_iff_points _ _).mp e).2

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (all : ∀ r : S, r = s ∨ r = t) (cube : ∀ r : S, (r : G)^3 = 1)
include hc vt all cube

theorem trace_octagon {v0 v1 v2 v3 v4 v5 v6 v7 : Vertex G S}
    (e0 : (gGraph G S).Adj v0 v1) (e1 : (gGraph G S).Adj v1 v2)
    (e2 : (gGraph G S).Adj v2 v3) (e3 : (gGraph G S).Adj v3 v4)
    (e4 : (gGraph G S).Adj v4 v5) (e5 : (gGraph G S).Adj v5 v6)
    (e6 : (gGraph G S).Adj v6 v7) (e7 : (gGraph G S).Adj v7 v0)
    (n0 : v0 ≠ v2) (n1 : v1 ≠ v3) (n2 : v2 ≠ v4) (n3 : v3 ≠ v5)
    (n4 : v4 ≠ v6) (n5 : v5 ≠ v7) (n6 : v6 ≠ v0) (n7 : v7 ≠ v1) :
    HasPath S ∨ Octagonal S := by
  obtain ⟨x0,h0⟩ := octEdge e0
  obtain ⟨x1,h1⟩ := octEdge e1
  obtain ⟨x2,h2⟩ := octEdge e2
  obtain ⟨x3,h3⟩ := octEdge e3
  obtain ⟨x4,h4⟩ := octEdge e4
  obtain ⟨x5,h5⟩ := octEdge e5
  obtain ⟨x6,h6⟩ := octEdge e6
  obtain ⟨x7,h7⟩ := octEdge e7
  have a := turn_of_adj all e0 e1 n0 h0 h1
  have b := turn_of_adj all e1 e2 n1 h1 h2
  have c := turn_of_adj all e2 e3 n2 h2 h3
  have d := turn_of_adj all e3 e4 n3 h3 h4
  have e := turn_of_adj all e4 e5 n4 h4 h5
  have f := turn_of_adj all e5 e6 n5 h5 h6
  have g := turn_of_adj all e6 e7 n6 h6 h7
  have h := turn_of_adj all e7 e0 n7 h7 h0
  rw [← repeat_tag all e1 e2] at c
  rw [← repeat_tag all e2 e3] at d
  rw [← repeat_tag all e3 e4,← repeat_tag all e1 e2] at e
  rw [← repeat_tag all e4 e5,← repeat_tag all e2 e3] at f
  rw [repeat_tag all e7 e0] at g
  rw [repeat_tag all e0 e1] at h
  exact (turn_pair all cube e1.1 a b).trace_word8 hc vt _ _ _ _ _ _
    (turn_related cube c a) (turn_related cube d b) (turn_related cube e a)
    (turn_related cube f b) (turn_related cube g a) (turn_related cube h b) (by group)

theorem path_of_girth8 (ne : s ≠ t) (small : (gGraph G S).egirth < 10) :
    HasPath S ∨ Octagonal S := by
  have hna : ¬ (gGraph G S).IsAcyclic := by
    intro ha
    rw [ha.egirth_eq_top] at small
    exact (not_lt_of_ge le_top) small
  obtain ⟨u,p,cy,len⟩ := SimpleGraph.exists_egirth_eq_length.mpr hna
  rw [len] at small
  have hn : p.length < 10 := by exact_mod_cast small
  by_cases h : p.length ≤ 7
  · exact .inl (trace_short_cycle hc vt all cube ne p cy h)
  obtain ⟨k,hk⟩ := SimpleGraph.two_colorable_iff_forall_loop_even.mp
    (two_tags s t ne all).isBipartite u p
  have adj (i : ℕ) (hi : i < p.length) := p.adj_getVert_succ hi
  have last : (gGraph G S).Adj (p.getVert 7) (p.getVert 0) := by
    simpa only [show (7:ℕ)+1=p.length by omega,p.getVert_zero,p.getVert_length]
      using adj 7 (by omega)
  have different (i j : ℕ) (hi : i < p.length) (hj : j < p.length) (neq : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun h => neq (cy.getVert_injOn' (by simp; omega) (by simp; omega) h)
  exact trace_octagon hc vt all cube (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega))
    (adj 3 (by omega)) (adj 4 (by omega)) (adj 5 (by omega)) (adj 6 (by omega)) last
    (different 0 2 (by omega) (by omega) (by decide))
    (different 1 3 (by omega) (by omega) (by decide))
    (different 2 4 (by omega) (by omega) (by decide))
    (different 3 5 (by omega) (by omega) (by decide))
    (different 4 6 (by omega) (by omega) (by decide))
    (different 5 7 (by omega) (by omega) (by decide))
    (different 6 0 (by omega) (by omega) (by decide))
    (different 7 1 (by omega) (by omega) (by decide))

end

end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro G grp fin S hc vt s t ne pair disj hs ht girth bad
  have cube (r : S) : (r:G)^3 = 1 := by
    rw [← hs,General.equal_orders vt s r,pow_orderOf_eq_one]
  rcases Two.path_of_girth8 hc vt pair cube ne girth with done|⟨i,j,a,b,p,e⟩
  · exact done
  · exact (bad ⟨i,j,a,b,p.ne,p.all,p.left,p.right,p.acube,p.bcube,e⟩).elim
end
