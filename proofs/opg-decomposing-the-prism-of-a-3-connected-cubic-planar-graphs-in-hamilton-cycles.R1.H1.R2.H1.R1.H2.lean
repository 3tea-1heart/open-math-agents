import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1

/- Monochromatic square transfer. Structural proof and finite local certificates.
  Credits: @justinehler for Part 1 Hamilton cycle/2-factor equivalence from merged reduction PR #376017;
  Sadie and independent helper for generic path replacement and three-edge switch.
  Research: https://github.com/yaosio/open-math-agents/tree/cs-open-research/research/math/prism-hamilton
  Root notes #3319444, #3319563 and step plan #3319785. -/


-- Module Glue

namespace PrismGlue
open SimpleGraph

/-- Connectivity is preserved by a map that sends edges to paths and reaches every target vertex. -/
theorem connected_of_edge_paths {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hG : G.Connected)
    (hedge : ∀ u v, G.Adj u v → H.Reachable (f u) (f v))
    (hcover : ∀ w, ∃ v, H.Reachable w (f v)) : H.Connected := by
  have hm (u v : V) (p : G.Walk u v) : H.Reachable (f u) (f v) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h p ih => exact (hedge _ _ h).trans ih
  letI : Nonempty W := hG.nonempty.map f
  refine ⟨?_⟩
  intro a b
  obtain ⟨u, hu⟩ := hcover a
  obtain ⟨v, hv⟩ := hcover b
  obtain ⟨p⟩ := hG.preconnected u v
  exact hu.trans ((hm u v p).trans hv.symm)

/-- Gluing a finite local path cover to an exterior; the local map may move vertices
    invisible to the exterior. This statement is independent of graph cardinality. -/
theorem connected_replace {V W I J : Type*}
    (A : SimpleGraph V) (L₀ : SimpleGraph I) (L₁ : SimpleGraph J)
    (i : I ↪ V) (j : V ↪ W) (k : J ↪ W) (g : I → J)
    (hG : (A ⊔ L₀.map i).Connected)
    (hfix : ∀ x y, A.Adj (i x) y → k (g x) = j (i x))
    (hlocal : ∀ x y, L₀.Adj x y → L₁.Reachable (g x) (g y))
    (hcoverLocal : ∀ z, ∃ x, L₁.Reachable z (g x))
    (hi : ∀ x, ∃ z, k z = j (i x))
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    (A.map j ⊔ L₁.map k).Connected := by
  classical
  let f : V → W := fun v => if h : ∃ x, i x = v then k (g h.choose) else j v
  have hf (x : I) : f (i x) = k (g x) := by
    have h : ∃ y, i y = i x := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    rw [i.injective h.choose_spec]
  have hfa (u v : V) (h : A.Adj u v) : f u = j u := by
    by_cases hu : ∃ x, i x = u
    · obtain ⟨x, rfl⟩ := hu
      rw [hf]
      exact hfix x v h
    · simp [f, hu]
  have hmapL (x y : J) (h : L₁.Reachable x y) :
      (A.map j ⊔ L₁.map k).Reachable (k x) (k y) := by
    let hK : L₁ →g L₁.map k := ⟨k, fun {a b} hab => (SimpleGraph.map_adj k L₁ (k a) (k b)).2 ⟨a,b,hab,rfl,rfl⟩⟩
    exact (h.map hK).mono le_sup_right
  refine connected_of_edge_paths (A ⊔ L₀.map i) (A.map j ⊔ L₁.map k) f hG ?_ ?_
  · intro u v huv
    rcases huv with ha | hl
    · rw [hfa u v ha, hfa v u ha.symm]
      exact (show (A.map j ⊔ L₁.map k).Adj (j u) (j v) from
        Or.inl ((SimpleGraph.map_adj j A (j u) (j v)).2 ⟨u,v,ha,rfl,rfl⟩)).reachable
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i L₀ u v).1 hl
      rw [hf,hf]
      exact hmapL _ _ (hlocal x y hxy)
  · intro w
    rcases hcover w with ⟨v,rfl⟩ | ⟨z,rfl⟩
    · by_cases hv : ∃ x, i x = v
      · obtain ⟨x,rfl⟩ := hv
        obtain ⟨z,hz⟩ := hi x
        obtain ⟨a,ha⟩ := hcoverLocal z
        refine ⟨i a, ?_⟩
        rw [hf, ← hz]
        exact hmapL _ _ ha
      · exact ⟨v, by rw [show f v = j v by simp [f,hv]]⟩
    · obtain ⟨a,ha⟩ := hcoverLocal z
      refine ⟨i a, ?_⟩
      rw [hf]
      exact hmapL _ _ ha

end PrismGlue

namespace PrismGlue
open SimpleGraph

/-- Degree without decidability parameters, for clean transport lemmas. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ := Nat.card {u // G.Adj v u}

theorem deg_map {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) (v : V) :
    deg (G.map f) (f v) = deg G v := by
  unfold deg
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => (⟨f x, (SimpleGraph.map_adj_apply).2 x.property⟩ : {u // (G.map f).Adj (f v) u})) ?_
  constructor
  · intro x y h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · rintro ⟨u,hu⟩
    obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj f G (f v) u).1 hu
    have hav : a = v := f.injective ha
    subst a
    exact ⟨⟨b,hab⟩,Subtype.ext hb⟩

theorem deg_map_out {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) (w : W)
    (h : ¬ ∃ v, f v = w) : deg (G.map f) w = 0 := by
  haveI : IsEmpty {u // (G.map f).Adj w u} := ⟨fun u => by
    obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj f G w u).1 u.property
    exact h ⟨a,ha⟩⟩
  exact Nat.card_of_isEmpty

theorem deg_sup {V : Type*} [Finite V] (G H : SimpleGraph V) (v : V)
    (hdisj : ∀ u, ¬ (G.Adj v u ∧ H.Adj v u)) : deg (G ⊔ H) v = deg G v + deg H v := by
  unfold deg
  rw [← Nat.card_sum]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x : {u // G.Adj v u} ⊕ {u // H.Adj v u} =>
    match x with
    | Sum.inl u => (⟨u,Or.inl u.property⟩ : {u // (G ⊔ H).Adj v u})
    | Sum.inr u => ⟨u,Or.inr u.property⟩) ?_
  constructor
  · intro a b hab
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : {u // (G ⊔ H).Adj v u} => x.val) hab))
      | inr b => exact False.elim (hdisj a ⟨a.property, by have e : a.val = b.val := congrArg Subtype.val hab; exact e ▸ b.property⟩)
    | inr a => cases b with
      | inl b => exact False.elim (hdisj b ⟨b.property, by have e : a.val = b.val := congrArg Subtype.val hab; exact e ▸ a.property⟩)
      | inr b => exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : {u // (G ⊔ H).Adj v u} => x.val) hab))
  · rintro ⟨u,hu⟩
    exact hu.elim (fun hg => ⟨Sum.inl ⟨u,hg⟩,rfl⟩) (fun hh => ⟨Sum.inr ⟨u,hh⟩,rfl⟩)

/-- Degree-two is preserved by a local replacement whose degree contributions agree at
    common vertices and equal two at the new vertices. -/
theorem regular_replace {V W I J : Type*} [Finite V] [Finite W] [Finite I] [Finite J]
    (A : SimpleGraph V) (L₀ : SimpleGraph I) (L₁ : SimpleGraph J)
    (i : I ↪ V) (j : V ↪ W) (k : J ↪ W) (t : I ↪ J)
    (hG : ∀ v, deg (A ⊔ L₀.map i) v = 2)
    (hdisj₀ : ∀ u v, ¬ (A.Adj u v ∧ (L₀.map i).Adj u v))
    (hdisj₁ : ∀ u v, ¬ ((A.map j).Adj u v ∧ (L₁.map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hdeg : ∀ x, deg L₁ (t x) = deg L₀ x)
    (hnew : ∀ z, (¬ ∃ x, t x = z) → deg L₁ z = 2)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    ∀ w, deg (A.map j ⊔ L₁.map k) w = 2 := by
  intro w
  rw [deg_sup _ _ _ (hdisj₁ w)]
  by_cases hw : ∃ v, j v = w
  · obtain ⟨v,rfl⟩ := hw
    rw [deg_map]
    have hold := hG v
    rw [deg_sup _ _ _ (hdisj₀ v)] at hold
    by_cases hv : ∃ x, i x = v
    · obtain ⟨x,rfl⟩ := hv
      rw [← hident,deg_map,hdeg,← deg_map L₀ i x]
      exact hold
    · have hwk : ¬ ∃ z, k z = j v := by
        rintro ⟨z,hz⟩; exact hv (hinter v z hz.symm)
      rw [deg_map_out _ _ _ hwk]
      rw [deg_map_out _ _ _ hv] at hold
      exact hold
  · obtain ⟨z,rfl⟩ := (hcover w).resolve_left hw
    rw [deg_map_out _ _ _ hw,deg_map,zero_add]
    apply hnew
    rintro ⟨x,hx⟩
    exact hw ⟨i x, (hident x).symm.trans (congrArg k hx)⟩

end PrismGlue

namespace PrismGlue
open SimpleGraph

/-- If a spanning-degree graph embeds into a connected graph of the same degree,
    it must already span all vertices. -/
theorem surj_of_regular_embedding {V I : Type*} [Finite V] [Finite I] [Nonempty I]
    (H : SimpleGraph V) (L : SimpleGraph I) (f : I ↪ V) (d : ℕ)
    (hH : H.Connected) (hle : L.map f ≤ H)
    (hregH : ∀ v, deg H v = d) (hregL : ∀ x, deg L x = d) : Function.Surjective f := by
  classical
  let D := H \ L.map f
  have hs : H = L.map f ⊔ D := by
    ext u v
    change H.Adj u v ↔ (L.map f).Adj u v ∨ (H.Adj u v ∧ ¬ (L.map f).Adj u v)
    exact ⟨fun h => by by_cases hx : (L.map f).Adj u v <;> tauto,
      fun h => h.elim (fun h => hle h) And.left⟩
  have hd (x : I) : deg D (f x) = 0 := by
    have hr := hregH (f x)
    have hdj : ∀ u, ¬ ((L.map f).Adj (f x) u ∧ D.Adj (f x) u) := by
      intro u h; exact h.2.2 h.1
    rw [hs,deg_sup _ _ _ hdj,deg_map,hregL] at hr
    omega
  have hclosed (u v : V) (hu : ∃ x, f x = u) (h : H.Adj u v) : ∃ x, f x = v := by
    obtain ⟨x,rfl⟩ := hu
    have he : (L.map f).Adj (f x) v := by
      by_contra hh
      have hD : D.Adj (f x) v := ⟨h,hh⟩
      letI : Nonempty {u // D.Adj (f x) u} := ⟨⟨v,hD⟩⟩
      have hp : 0 < deg D (f x) := Nat.card_pos
      rw [hd x] at hp
      omega
    obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj f L (f x) v).1 he
    exact ⟨b,hb⟩
  have hwalk (u v : V) (p : H.Walk u v) (hu : ∃ x, f x = u) : ∃ x, f x = v := by
    induction p with
    | nil => exact hu
    | cons h p ih => exact ih (hclosed _ _ hu h)
  obtain ⟨x⟩ := ‹Nonempty I›
  intro v
  obtain ⟨p⟩ := hH (f x) v
  exact hwalk _ _ p ⟨x,rfl⟩

end PrismGlue

-- Module ThreeSwitch

namespace ThreeSwitch

abbrev Cut6 := Fin 6 → Bool

def cnt (x : Cut6) : Nat := (Finset.univ.filter fun i => x i = true).card

def proper (x : Cut6) : Prop := (∃ i, x i = true) ∧ ∃ i, x i = false

def E0 (x : Cut6) : Prop := x 0 = x 1 ∧ x 2 = x 3 ∧ x 4 = x 5
def E1 (x : Cut6) : Prop := x 0 = x 2 ∧ x 1 = x 5 ∧ x 3 = x 4
def E2 (x : Cut6) : Prop := x 0 = x 4 ∧ x 1 = x 3 ∧ x 2 = x 5
instance (x : Cut6) : Decidable (proper x) := by unfold proper; infer_instance
instance (x : Cut6) : Decidable (E0 x) := by unfold E0; infer_instance
instance (x : Cut6) : Decidable (E1 x) := by unfold E1; infer_instance
instance (x : Cut6) : Decidable (E2 x) := by unfold E2; infer_instance

-- The three possible choices of f suffice after allowing either orientation of each cut.
def comb (x y : Cut6) (a b : Bool) : Cut6 := fun i => (x i == a) && (y i == b)

-- A closed cut of E1 and a closed cut of E2 force a nontrivial E0-closed
-- Boolean combination, when all their common parts have even cardinality.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_cut : ∀ x y : Cut6,
    proper x → proper y → E1 x → E2 y →
    (∀ a b : Bool, cnt (comb x y a b) % 2 = 0) →
    ∃ a b : Bool, proper (comb x y a b) ∧ E0 (comb x y a b) := by
  intro x y hx hy hx1 hy2 hab
  obtain ⟨h01,h15,h34⟩ := hx1
  obtain ⟨h04,h13,h25⟩ := hy2
  have ex : x = ![x 0,x 1,x 0,x 3,x 3,x 1] := by
    funext i; fin_cases i <;> first | rfl | exact h01.symm | exact h15.symm | exact h34.symm
  have ey : y = ![y 0,y 1,y 2,y 1,y 0,y 2] := by
    funext i; fin_cases i <;> first | rfl | exact h04.symm | exact h13.symm | exact h25.symm
  have small : ∀ a b c d e f : Bool,
    proper ![a,b,a,c,c,b] → proper ![d,e,f,e,d,f] →
    (∀ s t : Bool, cnt (comb ![a,b,a,c,c,b] ![d,e,f,e,d,f] s t) % 2 = 0) →
    ∃ s t : Bool, proper (comb ![a,b,a,c,c,b] ![d,e,f,e,d,f] s t) ∧
      E0 (comb ![a,b,a,c,c,b] ![d,e,f,e,d,f] s t) := by decide
  rw [ex] at hx
  rw [ey] at hy
  rw [ex,ey] at hab ⊢
  exact small _ _ _ _ _ _ hx hy hab

open SimpleGraph

def Closed {V : Type*} (H : SimpleGraph V) (x : V → Bool) : Prop :=
  ∀ u v, H.Adj u v → x u = x v

lemma closed_constant {V : Type*} {H : SimpleGraph V} {x : V → Bool}
    (hx : Closed H x) {u v : V} (h : H.Reachable u v) : x u = x v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons ha _ ih => exact (hx _ _ ha).trans ih

lemma exists_closed {V : Type*} {H : SimpleGraph V} (h : ¬ H.Preconnected) :
    ∃ x : V → Bool, Closed H x ∧ ∃ u v, x u ≠ x v := by
  classical
  unfold SimpleGraph.Preconnected at h
  push Not at h
  obtain ⟨u,v,huv⟩ := h
  let x : V → Bool := fun w => if H.Reachable u w then true else false
  refine ⟨x, ?_, u,v,?_⟩
  · intro s t hst
    have he : H.Reachable u s ↔ H.Reachable u t :=
      ⟨fun hs => hs.trans hst.reachable, fun ht => ht.trans hst.symm.reachable⟩
    simp [x,he]
  · simp [x,huv]

def P0 {V : Type*} (p : Fin 6 ↪ V) : SimpleGraph V :=
  edge (p 0) (p 1) ⊔ edge (p 2) (p 3) ⊔ edge (p 4) (p 5)
def P1 {V : Type*} (p : Fin 6 ↪ V) : SimpleGraph V :=
  edge (p 0) (p 2) ⊔ edge (p 1) (p 5) ⊔ edge (p 3) (p 4)
def P2 {V : Type*} (p : Fin 6 ↪ V) : SimpleGraph V :=
  edge (p 0) (p 4) ⊔ edge (p 1) (p 3) ⊔ edge (p 2) (p 5)

lemma closed_sup {V : Type*} (H K : SimpleGraph V) (x : V → Bool) :
    Closed (H ⊔ K) x ↔ Closed H x ∧ Closed K x := by
  unfold Closed; simp only [sup_adj]; constructor
  · intro h; exact ⟨fun u v e => h u v (Or.inl e), fun u v e => h u v (Or.inr e)⟩
  · rintro ⟨h,k⟩ u v (e|e); exact h u v e; exact k u v e

lemma closed_edge {V : Type*} (a b : V) (x : V → Bool) (hab : a ≠ b) :
    Closed (edge a b) x ↔ x a = x b := by
  constructor
  · intro h; apply h; exact (edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
  · intro h u v e
    rcases ((edge_adj _ _ _ _).mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact h.symm

lemma closed_P0 {V : Type*} (p : Fin 6 ↪ V) (x : V → Bool) :
    Closed (P0 p) x ↔ E0 (x ∘ p) := by
  simp [P0, E0, closed_sup, closed_edge, p.injective.ne, and_assoc]
lemma closed_P1 {V : Type*} (p : Fin 6 ↪ V) (x : V → Bool) :
    Closed (P1 p) x ↔ E1 (x ∘ p) := by
  simp [P1, E1, closed_sup, closed_edge, p.injective.ne, and_assoc]
lemma closed_P2 {V : Type*} (p : Fin 6 ↪ V) (x : V → Bool) :
    Closed (P2 p) x ↔ E2 (x ∘ p) := by
  simp [P2, E2, closed_sup, closed_edge, p.injective.ne, and_assoc]

lemma proper_ports {V : Type*} (H : SimpleGraph V) (p : Fin 6 ↪ V)
    (h0 : (H ⊔ P0 p).Preconnected) (x : V → Bool) (hx : Closed H x)
    (hn : ∃ u v, x u ≠ x v) : proper (x ∘ p) := by
  classical
  by_contra hp
  unfold proper at hp
  have hE : E0 (x ∘ p) := by
    by_cases ht : ∃ i : Fin 6, (x ∘ p) i = true
    · have hf : ¬ ∃ i : Fin 6, (x ∘ p) i = false := fun hf => hp ⟨ht,hf⟩
      have hh : ∀ i : Fin 6, x (p i) = true := fun i => by
        cases h : x (p i) with
        | false => exact (hf ⟨i,h⟩).elim
        | true => rfl
      simp [E0,hh]
    · have hh : ∀ i : Fin 6, x (p i) = false := fun i => by
        cases h : x (p i) with
        | false => rfl
        | true => exact (ht ⟨i,h⟩).elim
      simp [E0,hh]
  obtain ⟨u,v,huv⟩ := hn
  exact huv (closed_constant ((closed_sup _ _ _).mpr ⟨hx,(closed_P0 _ _).mpr hE⟩) (h0 u v))

lemma closed_count_even {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : Fin 6 ↪ V)
    (hodd : ∀ v : V, Odd (H.degree v) ↔ ∃ i, p i = v)
    (x : V → Bool) (hx : Closed H x) : cnt (x ∘ p) % 2 = 0 := by
  classical
  let S : Set V := {v | x v = true}
  have hd (v : S) : (H.induce S).degree v = H.degree v.val := by
    apply degree_induce_of_neighborSet_subset
    intro w hw
    exact (hx v.val w hw).symm.trans v.property
  have he := (H.induce S).even_card_odd_degree_vertices
  have hc : cnt (x ∘ p) = (Finset.univ.filter fun v : S => Odd ((H.induce S).degree v)).card := by
    unfold cnt
    apply Finset.card_bij (fun i hi => (⟨p i, (Finset.mem_filter.mp hi).2⟩ : S))
    · intro i hi
      rw [Finset.mem_filter, hd]
      exact ⟨Finset.mem_univ _, (hodd _).mpr ⟨i,rfl⟩⟩
    · intro i hi j hj h
      exact p.injective (congrArg Subtype.val h)
    · intro v hv
      rw [Finset.mem_filter, hd] at hv
      obtain ⟨i,hi⟩ := (hodd _).mp hv.2
      have hi' : i ∈ Finset.univ.filter (fun i : Fin 6 => (x ∘ p) i = true) := by
        simp [Function.comp_apply,hi]
        exact v.property
      exact ⟨i,hi',Subtype.ext hi⟩
  rw [hc]
  exact Nat.even_iff.mp he

theorem three_switch {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : Fin 6 ↪ V) (hodd : ∀ v : V, Odd (H.degree v) ↔ ∃ i, p i = v)
    (h0 : (H ⊔ P0 p).Preconnected) :
    (H ⊔ P1 p).Preconnected ∨ (H ⊔ P2 p).Preconnected := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x,hx,hnx⟩ := exists_closed h.1
  obtain ⟨y,hy,hny⟩ := exists_closed h.2
  obtain ⟨hxH,hx1⟩ := (closed_sup _ _ _).mp hx
  obtain ⟨hyH,hy2⟩ := (closed_sup _ _ _).mp hy
  have hz (a b : Bool) : Closed H (fun v => (x v == a) && (y v == b)) := by
    intro u v e; simp only [hxH _ _ e,hyH _ _ e]
  obtain ⟨a,b,hab,hE⟩ := finite_cut (x ∘ p) (y ∘ p)
    (proper_ports H p h0 x hxH hnx) (proper_ports H p h0 y hyH hny)
    ((closed_P1 p x).mp hx1) ((closed_P2 p y).mp hy2)
    (fun a b => closed_count_even H p hodd _ (hz a b))
  let z : V → Bool := fun v => (x v == a) && (y v == b)
  have hcl : Closed (H ⊔ P0 p) z := (closed_sup _ _ _).mpr ⟨hz a b,(closed_P0 p z).mpr hE⟩
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hab
  have he := closed_constant hcl (h0 (p i) (p j))
  change z (p i) = true at hi
  change z (p j) = false at hj
  rw [hi,hj] at he
  contradiction

end ThreeSwitch

-- Module ChooseAlt

namespace PrismChooseAlt
open SimpleGraph ThreeSwitch

def tail : Fin 6 ↪ Fin 8 := ⟨fun x => ⟨x.val + 2, by omega⟩,
  fun x y h => Fin.ext (by have h' := congrArg Fin.val h; simp at h'; omega)⟩

def old : SimpleGraph (Fin 8) := edge 0 1 ⊔ edge 2 3 ⊔ edge 4 5 ⊔ edge 6 7
def alt1 : SimpleGraph (Fin 8) := edge 0 1 ⊔ edge 2 4 ⊔ edge 3 7 ⊔ edge 5 6
def alt2 : SimpleGraph (Fin 8) := edge 0 1 ⊔ edge 2 6 ⊔ edge 3 5 ⊔ edge 4 7

lemma map_sup_graph {U W : Type*} (i : U ↪ W) (G H : SimpleGraph U) :
    (G ⊔ H).map i = G.map i ⊔ H.map i := by
  ext u v; simp only [map_adj, sup_adj]; aesop

lemma map_edge_graph {U W : Type*} (i : U ↪ W) (a b : U) :
    (edge a b).map i = edge (i a) (i b) := by
  ext u v; simp only [map_adj,edge_adj]
  constructor
  · rintro ⟨x,y,⟨h,hne⟩,rfl,rfl⟩
    exact ⟨h.elim (fun ⟨e,f⟩ => Or.inl ⟨congrArg i e,congrArg i f⟩)
      (fun ⟨e,f⟩ => Or.inr ⟨congrArg i e,congrArg i f⟩),i.injective.ne hne⟩
  · rintro ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,h⟩
    · exact ⟨a,b,⟨Or.inl ⟨rfl,rfl⟩,fun e => h (congrArg i e)⟩,rfl,rfl⟩
    · exact ⟨b,a,⟨Or.inr ⟨rfl,rfl⟩,fun e => h (congrArg i e)⟩,rfl,rfl⟩

lemma old_map {W : Type*} (i : Fin 8 ↪ W) :
    old.map i = edge (i 0) (i 1) ⊔ P0 (tail.trans i) := by
  simp [old, P0, map_sup_graph,map_edge_graph,tail,sup_assoc] <;> rfl
lemma alt1_map {W : Type*} (i : Fin 8 ↪ W) :
    alt1.map i = edge (i 0) (i 1) ⊔ P1 (tail.trans i) := by
  simp [alt1, P1,map_sup_graph,map_edge_graph,tail,sup_assoc] <;> rfl
lemma alt2_map {W : Type*} (i : Fin 8 ↪ W) :
    alt2.map i = edge (i 0) (i 1) ⊔ P2 (tail.trans i) := by
  simp [alt2, P2,map_sup_graph,map_edge_graph,tail,sup_assoc] <;> rfl

lemma p0_map {W : Type*} (p : Fin 6 ↪ W) :
    (P0 (Function.Embedding.refl (Fin 6))).map p = P0 p := by
  simp [P0,map_sup_graph,map_edge_graph]

lemma p0_deg_refl (v : Fin 6) :
    PrismGlue.deg (P0 (Function.Embedding.refl (Fin 6))) v = 1 := by
  have h : ∃ k : Fin 6, ∀ l, (P0 (Function.Embedding.refl (Fin 6))).Adj v l ↔ l = k := by
    fin_cases v
    · refine ⟨1, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨0, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨3, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨2, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨5, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨4, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
  obtain ⟨k,hk⟩ := h
  unfold PrismGlue.deg
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨k,(hk k).mpr rfl⟩,
    fun w => Subtype.ext ((hk w.val).mp w.property)⟩

lemma deg_p0 {W : Type*} [DecidableEq W] (p : Fin 6 ↪ W) (w : W) :
    PrismGlue.deg (P0 p) w = if (∃ i, p i = w) then 1 else 0 := by
  rw [← p0_map p]
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    rw [PrismGlue.deg_map,p0_deg_refl]
  · exact PrismGlue.deg_map_out _ _ _ ‹_›

lemma disj_front_tail {W : Type*} (i : Fin 8 ↪ W) (u v : W) :
    ¬ ((edge (i 0) (i 1)).Adj u v ∧ (P0 (tail.trans i)).Adj u v) := by
  simp only [edge_adj,P0,sup_adj,tail,Function.Embedding.trans_apply]
  rintro ⟨⟨h|h,_⟩,k⟩ <;> rcases h with ⟨rfl,rfl⟩ <;>
    rcases k with (k|k)|k <;> rcases k.1 with h|h <;>
    have hh := i.injective h.1 <;> exact (by decide : ¬ _ = _) hh

lemma deg_eq {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    PrismGlue.deg H v = H.degree v := by
  unfold PrismGlue.deg
  rw [Nat.card_eq_fintype_card]
  exact H.card_neighborSet_eq_degree v

theorem choose {W : Type*} [Fintype W] (i : Fin 8 ↪ W) (A : SimpleGraph W)
    (hconn : (A ⊔ old.map i).Connected)
    (hdeg : ∀ v, PrismGlue.deg (A ⊔ old.map i) v = 2)
    (hdisj : ∀ u v, ¬ (A.Adj u v ∧ (old.map i).Adj u v)) :
    (A ⊔ alt1.map i).Connected ∨ (A ⊔ alt2.map i).Connected := by
  classical
  let H := A ⊔ edge (i 0) (i 1)
  let p := tail.trans i
  have hg : A ⊔ old.map i = H ⊔ P0 p := by rw [old_map]; simp [H,p,sup_assoc]
  have hd : ∀ u v, ¬ (H.Adj u v ∧ (P0 p).Adj u v) := by
    rintro u v ⟨ha|ha,hp⟩
    · exact hdisj u v ⟨ha,by rw [old_map]; exact Or.inr hp⟩
    · exact disj_front_tail i u v ⟨ha,hp⟩
  have hodd : ∀ v, Odd (H.degree v) ↔ ∃ j, p j = v := by
    intro v
    have hv := hdeg v
    rw [hg,PrismGlue.deg_sup _ _ _ (hd v),deg_p0,deg_eq] at hv
    split at hv
    · rename_i h
      have hh : H.degree v = 1 := by omega
      simp [hh,h]
    · rename_i h
      have hh : H.degree v = 2 := by omega
      simp [hh,h]
  have hc : (H ⊔ P0 p).Preconnected := hg ▸ hconn.preconnected
  haveI : Nonempty W := hconn.nonempty
  rcases three_switch H p hodd hc with h|h
  · left; rw [alt1_map,←sup_assoc]; exact ⟨h⟩
  · right; rw [alt2_map,←sup_assoc]; exact ⟨h⟩

end PrismChooseAlt

-- Module LocalData

namespace PrismLocal
open SimpleGraph
def patterns : List (List (Fin 4)) := [[], [], [2], [3], [0], [0, 2], [0, 3], [1], [1, 2], [1, 3]]
def shortTable : List (List (Fin 8 × Fin 8) × List (Fin 8 × Fin 8)) :=
[([(0, 1), (2, 4), (3, 7), (5, 6)], [(0, 4), (1, 5), (2, 6), (3, 7)]), ([(0, 1), (2, 6), (3, 5), (4, 7)], [(0, 4), (1, 5), (2, 6), (3, 7)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (2, 6)], [(0, 4), (1, 5), (3, 7)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (3, 7)], [(0, 4), (1, 5), (2, 6)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (0, 4)], [(1, 5), (2, 6), (3, 7)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (0, 4), (2, 6)], [(1, 5), (3, 7)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (0, 4), (3, 7)], [(1, 5), (2, 6)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (1, 5)], [(0, 4), (2, 6), (3, 7)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (1, 5), (2, 6)], [(0, 4), (3, 7)]), ([(0, 1), (2, 3), (4, 5), (6, 7), (1, 5), (3, 7)], [(0, 4), (2, 6)])]
def longTable : List (List (Fin 16 × Fin 16) × List (Fin 16 × Fin 16)) :=
[([(8, 9), (10, 11), (0, 8), (1, 9), (2, 10), (13, 14), (12, 15), (4, 12), (5, 13), (6, 14), (11, 15), (3, 7)], [(9, 10), (8, 11), (3, 11), (12, 13), (14, 15), (7, 15), (8, 12), (9, 13), (10, 14), (0, 4), (1, 5), (2, 6)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (3, 11), (13, 14), (12, 15), (4, 12), (5, 13), (7, 15), (10, 14), (2, 6)], [(9, 10), (8, 11), (2, 10), (12, 13), (14, 15), (6, 14), (8, 12), (9, 13), (11, 15), (0, 4), (1, 5), (3, 7)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (2, 10), (13, 14), (12, 15), (4, 12), (5, 13), (6, 14), (11, 15), (2, 6), (3, 7)], [(9, 10), (8, 11), (3, 11), (12, 13), (14, 15), (7, 15), (8, 12), (9, 13), (10, 14), (0, 4), (1, 5)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (3, 11), (13, 14), (12, 15), (4, 12), (5, 13), (7, 15), (10, 14), (2, 6), (3, 7)], [(9, 10), (8, 11), (2, 10), (12, 13), (14, 15), (6, 14), (8, 12), (9, 13), (11, 15), (0, 4), (1, 5)]), ([(8, 9), (10, 11), (0, 8), (2, 10), (3, 11), (13, 14), (12, 15), (4, 12), (6, 14), (7, 15), (9, 13), (0, 4), (1, 5)], [(9, 10), (8, 11), (1, 9), (12, 13), (14, 15), (5, 13), (8, 12), (10, 14), (11, 15), (2, 6), (3, 7)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (2, 10), (13, 14), (12, 15), (4, 12), (5, 13), (6, 14), (11, 15), (0, 4), (2, 6), (3, 7)], [(9, 10), (8, 11), (3, 11), (12, 13), (14, 15), (7, 15), (8, 12), (9, 13), (10, 14), (1, 5)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (3, 11), (13, 14), (12, 15), (4, 12), (5, 13), (7, 15), (10, 14), (0, 4), (2, 6), (3, 7)], [(9, 10), (8, 11), (2, 10), (12, 13), (14, 15), (6, 14), (8, 12), (9, 13), (11, 15), (1, 5)]), ([(8, 9), (10, 11), (1, 9), (2, 10), (3, 11), (13, 14), (12, 15), (5, 13), (6, 14), (7, 15), (8, 12), (0, 4), (1, 5)], [(9, 10), (8, 11), (0, 8), (12, 13), (14, 15), (4, 12), (9, 13), (10, 14), (11, 15), (2, 6), (3, 7)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (2, 10), (13, 14), (12, 15), (4, 12), (5, 13), (6, 14), (11, 15), (1, 5), (2, 6), (3, 7)], [(9, 10), (8, 11), (3, 11), (12, 13), (14, 15), (7, 15), (8, 12), (9, 13), (10, 14), (0, 4)]), ([(8, 9), (10, 11), (0, 8), (1, 9), (3, 11), (13, 14), (12, 15), (4, 12), (5, 13), (7, 15), (10, 14), (1, 5), (2, 6), (3, 7)], [(9, 10), (8, 11), (2, 10), (12, 13), (14, 15), (6, 14), (8, 12), (9, 13), (11, 15), (0, 4)])]
def fTable : List (List (Fin 16) × List (Fin 16)) :=
[([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([0, 1, 3, 3, 4, 5, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([0, 1, 2, 2, 4, 5, 6, 2], [0, 1, 2, 3, 4, 5, 6, 7]), ([1, 1, 2, 3, 1, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([1, 1, 3, 3, 1, 5, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([1, 1, 2, 2, 1, 5, 6, 2], [0, 1, 2, 3, 4, 5, 6, 7]), ([0, 0, 2, 3, 4, 0, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([0, 0, 3, 3, 4, 0, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7]), ([0, 0, 2, 2, 4, 0, 6, 2], [0, 1, 2, 3, 4, 5, 6, 7])]
def pathTable : List (List (List (Fin 16)) × List (List (Fin 16))) :=
[([[], [9, 8, 0], [], [], [12, 15, 11, 10, 2], [], [14, 13, 5], [3], [0], [8, 0], [2], [10, 2], [15, 11, 10, 2], [5], [13, 5], [11, 10, 2]], [[], [], [], [], [0], [1], [2], [15, 14, 10, 9, 13, 12, 8, 11, 3], [11, 3], [13, 12, 8, 11, 3], [9, 13, 12, 8, 11, 3], [3], [8, 11, 3], [12, 8, 11, 3], [10, 9, 13, 12, 8, 11, 3], [14, 10, 9, 13, 12, 8, 11, 3]]), ([[], [9, 8, 0], [], [], [], [13, 14, 10, 11, 3], [2], [15, 12, 4], [0], [8, 0], [11, 3], [3], [4], [14, 10, 11, 3], [10, 11, 3], [12, 4]], [[], [], [], [], [0], [1], [14, 15, 11, 8, 12, 13, 9, 10, 2], [3], [12, 13, 9, 10, 2], [10, 2], [2], [8, 12, 13, 9, 10, 2], [13, 9, 10, 2], [9, 10, 2], [15, 11, 8, 12, 13, 9, 10, 2], [11, 8, 12, 13, 9, 10, 2]]), ([[], [9, 8, 0], [], [], [12, 15, 11, 10, 2], [13, 14, 6, 2], [2], [3], [0], [8, 0], [2], [10, 2], [15, 11, 10, 2], [14, 6, 2], [6, 2], [11, 10, 2]], [[], [], [], [], [0], [1], [], [15, 14, 10, 9, 13, 12, 8, 11, 3], [11, 3], [13, 12, 8, 11, 3], [9, 13, 12, 8, 11, 3], [3], [8, 11, 3], [12, 8, 11, 3], [10, 9, 13, 12, 8, 11, 3], [14, 10, 9, 13, 12, 8, 11, 3]]), ([[], [9, 8, 0], [], [], [12, 15, 7, 3], [13, 14, 10, 11, 3], [2], [3], [0], [8, 0], [11, 3], [3], [15, 7, 3], [14, 10, 11, 3], [10, 11, 3], [7, 3]], [[], [], [], [], [0], [1], [14, 15, 11, 8, 12, 13, 9, 10, 2], [], [12, 13, 9, 10, 2], [10, 2], [2], [8, 12, 13, 9, 10, 2], [13, 9, 10, 2], [9, 10, 2], [15, 11, 8, 12, 13, 9, 10, 2], [11, 8, 12, 13, 9, 10, 2]]), ([[], [], [], [11, 10, 2], [0], [1], [14, 13, 9, 8, 0], [15, 12, 4, 0], [0], [8, 0], [2], [10, 2], [4, 0], [9, 8, 0], [13, 9, 8, 0], [12, 4, 0]], [[], [], [], [], [], [13, 12, 8, 11, 15, 14, 10, 9, 1], [2], [3], [11, 15, 14, 10, 9, 1], [1], [9, 1], [15, 14, 10, 9, 1], [8, 11, 15, 14, 10, 9, 1], [12, 8, 11, 15, 14, 10, 9, 1], [10, 9, 1], [14, 10, 9, 1]]), ([[], [9, 8, 0], [10, 11, 15, 12, 4, 0], [], [0], [13, 14, 6, 2, 10, 11, 15, 12, 4, 0], [2, 10, 11, 15, 12, 4, 0], [3], [0], [8, 0], [11, 15, 12, 4, 0], [15, 12, 4, 0], [4, 0], [14, 6, 2, 10, 11, 15, 12, 4, 0], [6, 2, 10, 11, 15, 12, 4, 0], [12, 4, 0]], [[], [], [], [], [], [1], [], [15, 14, 10, 9, 13, 12, 8, 11, 3], [11, 3], [13, 12, 8, 11, 3], [9, 13, 12, 8, 11, 3], [3], [8, 11, 3], [12, 8, 11, 3], [10, 9, 13, 12, 8, 11, 3], [14, 10, 9, 13, 12, 8, 11, 3]]), ([[], [9, 8, 0], [], [7, 15, 12, 4, 0], [0], [13, 14, 10, 11, 3, 7, 15, 12, 4, 0], [2], [15, 12, 4, 0], [0], [8, 0], [11, 3, 7, 15, 12, 4, 0], [3, 7, 15, 12, 4, 0], [4, 0], [14, 10, 11, 3, 7, 15, 12, 4, 0], [10, 11, 3, 7, 15, 12, 4, 0], [12, 4, 0]], [[], [], [], [], [], [1], [14, 15, 11, 8, 12, 13, 9, 10, 2], [], [12, 13, 9, 10, 2], [10, 2], [2], [8, 12, 13, 9, 10, 2], [13, 9, 10, 2], [9, 10, 2], [15, 11, 8, 12, 13, 9, 10, 2], [11, 8, 12, 13, 9, 10, 2]]), ([[], [], [], [11, 10, 2], [0], [1], [14, 13, 5, 1], [15, 12, 8, 9, 1], [9, 1], [1], [2], [10, 2], [8, 9, 1], [5, 1], [13, 5, 1], [12, 8, 9, 1]], [[], [], [], [], [12, 13, 9, 10, 14, 15, 11, 8, 0], [], [2], [3], [0], [10, 14, 15, 11, 8, 0], [14, 15, 11, 8, 0], [8, 0], [13, 9, 10, 14, 15, 11, 8, 0], [9, 10, 14, 15, 11, 8, 0], [15, 11, 8, 0], [11, 8, 0]]), ([[], [9, 8, 0], [6, 14, 13, 5, 1, 9, 8, 0], [], [12, 15, 11, 10, 2, 6, 14, 13, 5, 1, 9, 8, 0], [1, 9, 8, 0], [14, 13, 5, 1, 9, 8, 0], [3], [0], [8, 0], [2, 6, 14, 13, 5, 1, 9, 8, 0], [10, 2, 6, 14, 13, 5, 1, 9, 8, 0], [15, 11, 10, 2, 6, 14, 13, 5, 1, 9, 8, 0], [5, 1, 9, 8, 0], [13, 5, 1, 9, 8, 0], [11, 10, 2, 6, 14, 13, 5, 1, 9, 8, 0]], [[], [], [], [], [0], [], [], [15, 14, 10, 9, 13, 12, 8, 11, 3], [11, 3], [13, 12, 8, 11, 3], [9, 13, 12, 8, 11, 3], [3], [8, 11, 3], [12, 8, 11, 3], [10, 9, 13, 12, 8, 11, 3], [14, 10, 9, 13, 12, 8, 11, 3]]), ([[], [9, 8, 0], [], [11, 10, 14, 13, 5, 1, 9, 8, 0], [12, 15, 7, 3, 11, 10, 14, 13, 5, 1, 9, 8, 0], [1, 9, 8, 0], [2], [3, 11, 10, 14, 13, 5, 1, 9, 8, 0], [0], [8, 0], [14, 13, 5, 1, 9, 8, 0], [10, 14, 13, 5, 1, 9, 8, 0], [15, 7, 3, 11, 10, 14, 13, 5, 1, 9, 8, 0], [5, 1, 9, 8, 0], [13, 5, 1, 9, 8, 0], [7, 3, 11, 10, 14, 13, 5, 1, 9, 8, 0]], [[], [], [], [], [0], [], [14, 15, 11, 8, 12, 13, 9, 10, 2], [], [12, 13, 9, 10, 2], [10, 2], [2], [8, 12, 13, 9, 10, 2], [13, 9, 10, 2], [9, 10, 2], [15, 11, 8, 12, 13, 9, 10, 2], [11, 8, 12, 13, 9, 10, 2]])]
def coverTable : List (List (Fin 8) × List (Fin 8)) :=
[([0, 0, 2, 3, 2, 5, 5, 3, 0, 0, 2, 2, 2, 5, 5, 2], [0, 1, 2, 3, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3]), ([0, 0, 2, 3, 4, 3, 2, 4, 0, 0, 3, 3, 4, 3, 3, 4], [0, 1, 2, 3, 0, 1, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2]), ([0, 0, 4, 2, 4, 4, 4, 2, 0, 0, 4, 4, 4, 4, 4, 4], [0, 1, 2, 3, 0, 1, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3]), ([0, 0, 2, 4, 4, 4, 2, 4, 0, 0, 4, 4, 4, 4, 4, 4], [0, 1, 2, 3, 0, 1, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2]), ([6, 0, 2, 2, 6, 0, 6, 6, 6, 6, 2, 2, 6, 6, 6, 6], [0, 1, 2, 3, 4, 1, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1]), ([0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 1, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3]), ([0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 1, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2]), ([0, 6, 2, 2, 0, 6, 6, 6, 6, 6, 2, 2, 6, 6, 6, 6], [0, 1, 2, 3, 0, 5, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0]), ([0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 0, 5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3]), ([0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 0, 5, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2])]
end PrismLocal

-- Module LocalCheck

namespace PrismLocal
open SimpleGraph

abbrev Idx := Fin 10

def pick {α : Type} [Inhabited α] (tab : List (α × α)) (idx : Idx) (red : Bool) : α :=
  let row := tab.getD idx.val default
  if red then row.1 else row.2

def EGraph {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)
  symm := ⟨fun u v h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance {n : ℕ} (es : List (Fin n × Fin n)) : DecidableRel (EGraph es).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)))

def short (idx : Idx) (red : Bool) := EGraph (pick shortTable idx red)
def long (idx : Idx) (red : Bool) := EGraph (pick longTable idx red)
instance (idx : Idx) (red : Bool) : DecidableRel (short idx red).Adj := inferInstanceAs (DecidableRel (EGraph (pick shortTable idx red)).Adj)
instance (idx : Idx) (red : Bool) : DecidableRel (long idx red).Adj := inferInstanceAs (DecidableRel (EGraph (pick longTable idx red)).Adj)

def g (idx : Idx) (red : Bool) (x : Fin 8) : Fin 16 := (pick fTable idx red).getD x.val 0
def trail (idx : Idx) (red : Bool) (x : Fin 16) : List (Fin 16) := (pick pathTable idx red).getD x.val []
def cov (idx : Idx) (red : Bool) (x : Fin 16) : Fin 8 := (pick coverTable idx red).getD x.val 0

def t : Fin 8 ↪ Fin 16 := ⟨fun x => ⟨x.val,by omega⟩,fun x y h => Fin.ext (congrArg (fun z : Fin 16 => z.val) h)⟩

def walkOk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : List (Fin n) → Bool
  | [] => true
  | y::ys => decide (G.Adj x y) && walkOk G y ys

def endpoint {n : ℕ} (x : Fin n) : List (Fin n) → Fin n
  | [] => x
  | y::ys => endpoint y ys

theorem walkOk_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (p : List (Fin n)) (h : walkOk G x p = true) : G.Reachable x (endpoint x p) := by
  induction p generalizing x with
  | nil => exact Reachable.rfl
  | cons y ys ih =>
    simp [walkOk] at h
    exact h.1.reachable.trans (ih y h.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma trails_valid : ∀ (idx : Idx) (red : Bool) (x : Fin 16),
    walkOk (long idx red) x (trail idx red x) = true := by decide

lemma toRoot (idx : Idx) (red : Bool) (x : Fin 16) :
    (long idx red).Reachable x (endpoint x (trail idx red x)) :=
  walkOk_sound _ _ _ (trails_valid idx red x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_eq : ∀ (idx : Idx) (red : Bool) (x y : Fin 8),
    (short idx red).Adj x y → endpoint (g idx red x) (trail idx red (g idx red x)) =
      endpoint (g idx red y) (trail idx red (g idx red y)) := by decide

lemma local_reachable (idx : Idx) (red : Bool) (x y : Fin 8) (h : (short idx red).Adj x y) :
    (long idx red).Reachable (g idx red x) (g idx red y) := by
  have h1 := toRoot idx red (g idx red x)
  have h2 := toRoot idx red (g idx red y)
  rw [local_eq idx red x y h] at h1
  exact h1.trans h2.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma cover_eq : ∀ (idx : Idx) (red : Bool) (z : Fin 16),
    endpoint z (trail idx red z) = endpoint (g idx red (cov idx red z)) (trail idx red (g idx red (cov idx red z))) := by decide

lemma local_cover (idx : Idx) (red : Bool) (z : Fin 16) :
    ∃ x, (long idx red).Reachable z (g idx red x) := by
  refine ⟨cov idx red z,?_⟩
  have h1 := toRoot idx red z
  rw [cover_eq] at h1
  exact h1.trans (toRoot idx red (g idx red (cov idx red z))).symm

def dc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : ℕ :=
    (Finset.univ.filter (G.Adj x)).card

lemma deg_dc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : PrismGlue.deg G x = dc G x := by
  unfold PrismGlue.deg dc
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype (G.Adj x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_deg0 : ∀ (idx : Idx) (red : Bool) (x : Fin 8), dc (long idx red) (t x) = dc (short idx red) x := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_deg1 : ∀ (idx : Idx) (red : Bool) (z : Fin 16), 8 ≤ z.val → dc (long idx red) z = 2 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_fix : ∀ (idx : Idx) (red : Bool) (x : Fin 8), dc (short idx red) x < 2 → g idx red x = t x := by decide

end PrismLocal

namespace PrismLocal
open SimpleGraph

def oldBase := EGraph ([(0,1),(2,3),(4,5),(6,7),(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8))
def longBase := EGraph ([(0,4),(1,5),(2,6),(3,7),(0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15),(8,9),(9,10),(10,11),(8,11),(12,13),(13,14),(14,15),(12,15),(8,12),(9,13),(10,14),(11,15)] : List (Fin 16 × Fin 16))
def match0 := EGraph ([(0,1),(2,3),(4,5),(6,7)] : List (Fin 8 × Fin 8))
def rungAt (idx : Idx) (x : Fin 4) : Bool := ((patterns.getD idx.val []).contains x)
def oldRed (idx : Idx) := EGraph (([(0,1),(2,3),(4,5),(6,7)] : List (Fin 8 × Fin 8)) ++
  ([(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8)).filter (fun p => rungAt idx ⟨p.1.val%4,by omega⟩))
def oldBlue (idx : Idx) := EGraph (([(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8)).filter (fun p => !rungAt idx ⟨p.1.val%4,by omega⟩))
instance : DecidableRel oldBase.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance : DecidableRel longBase.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance : DecidableRel match0.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance (idx : Idx) : DecidableRel (oldRed idx).Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance (idx : Idx) : DecidableRel (oldBlue idx).Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)

def orig (idx : Idx) (red : Bool) := if red then oldRed idx else oldBlue idx
instance (idx : Idx) (red : Bool) : DecidableRel (orig idx red).Adj := by cases red <;> simp [orig] <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_blue_eq : ∀ idx : Idx, ∀ x y : Fin 8, (orig idx false).Adj x y ↔ (short idx false).Adj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_red_eq : ∀ idx : Idx, 2 ≤ idx.val → ∀ x y : Fin 8, (orig idx true).Adj x y ↔ (short idx true).Adj x y := by decide

lemma orig_blue_graph (idx : Idx) : orig idx false = short idx false := by ext x y; exact orig_blue_eq idx x y
lemma orig_red_graph (idx : Idx) (h : 2 ≤ idx.val) : orig idx true = short idx true := by ext x y; exact orig_red_eq idx h x y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_base : ∀ idx : Idx, ∀ x y : Fin 8, oldBase.Adj x y ↔ (orig idx true).Adj x y ∨ (orig idx false).Adj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma long_base : ∀ idx : Idx, ∀ x y : Fin 16, longBase.Adj x y ↔ (long idx true).Adj x y ∨ (long idx false).Adj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma long_disj : ∀ idx : Idx, ∀ x y : Fin 16, ¬ ((long idx true).Adj x y ∧ (long idx false).Adj x y) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma same_local_degree : ∀ idx : Idx, ∀ red : Bool, ∀ x : Fin 8, dc (orig idx red) x = dc (short idx red) x := by decide

lemma deg_orig_short (idx : Idx) (red : Bool) (x : Fin 8) : PrismGlue.deg (orig idx red) x = PrismGlue.deg (short idx red) x := by
  rw [deg_dc,deg_dc,same_local_degree]

lemma long_degree (idx : Idx) (red : Bool) (x : Fin 8) : PrismGlue.deg (long idx red) (t x) = PrismGlue.deg (orig idx red) x := by
  rw [deg_dc,deg_dc,local_deg0,same_local_degree]

lemma long_new_degree (idx : Idx) (red : Bool) (z : Fin 16) (h : ¬ ∃ x, t x = z) : PrismGlue.deg (long idx red) z = 2 := by
  rw [deg_dc]
  apply local_deg1
  by_contra hh
  have hlt : z.val < 8 := by omega
  exact h ⟨⟨z.val,hlt⟩,Fin.ext rfl⟩

lemma local_fix_deg (idx : Idx) (red : Bool) (x : Fin 8) (h : PrismGlue.deg (short idx red) x < 2) : g idx red x = t x := by
  apply local_fix
  rwa [deg_dc] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma long_old_only : ∀ x y : Fin 8, longBase.Adj (t x) (t y) → oldBase.Adj x y := by decide

-- Locate the nine feasible rung choices without constructing a search over graphs.
lemma choose_idx : ∀ r : Fin 4 → Bool, ¬ (r 0 = true ∧ r 1 = true) → ¬ (r 2 = true ∧ r 3 = true) →
  ∃ idx : Idx, (∀ x, rungAt idx x = r x) ∧ idx ≠ 1 := by decide

lemma idx_zero_or_large : ∀ idx : Idx, idx ≠ 1 → idx = 0 ∨ 2 ≤ idx.val := by decide

end PrismLocal

namespace PrismLocal
open SimpleGraph

def lo (x : Fin 4) : Fin 8 := ⟨x.val,by omega⟩
def hi (x : Fin 4) : Fin 8 := ⟨x.val+4,by omega⟩
def rungAdj (x y : Fin 8) : Prop := x.val%4 = y.val%4 ∧ x ≠ y
instance : DecidableRel rungAdj := fun x y => inferInstanceAs (Decidable (x.val%4 = y.val%4 ∧ x ≠ y))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma old_formula : ∀ x y : Fin 8, oldBase.Adj x y ↔ match0.Adj x y ∨ rungAdj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma rung_cases : ∀ x y : Fin 8, rungAdj x y → ∃ v : Fin 4,
    (x = lo v ∧ y = hi v) ∨ (x = hi v ∧ y = lo v) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_formula : ∀ idx : Idx, ∀ red : Bool, ∀ x y : Fin 8,
    (orig idx red).Adj x y ↔ (red = true ∧ match0.Adj x y) ∨
      (rungAdj x y ∧ rungAt idx ⟨x.val%4,by omega⟩ = red) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_disj : ∀ idx : Idx, ∀ x y : Fin 8, ¬ ((orig idx true).Adj x y ∧ (orig idx false).Adj x y) := by decide

end PrismLocal

-- Module Assemble

namespace PrismAssemble
open SimpleGraph PrismGlue PrismLocal

/-- The new local piece has the same degrees, and may replace a vertex-inside path cover. -/
theorem glue_one {V W : Type*} [Finite V] [Finite W]
    (A : SimpleGraph V) (i : Fin 8 ↪ V) (j : V ↪ W) (k : Fin 16 ↪ W)
    (idx : Idx) (red : Bool)
    (hreg : ∀ v, deg (A ⊔ (orig idx red).map i) v = 2)
    (hconn : (A ⊔ (short idx red).map i).Connected)
    (hdisj₀ : ∀ u v, ¬ (A.Adj u v ∧ ((orig idx red).map i).Adj u v))
    (hdisj₁ : ∀ u v, ¬ ((A.map j).Adj u v ∧ ((long idx red).map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    (A.map j ⊔ (long idx red).map k).Connected ∧
    (∀ w, deg (A.map j ⊔ (long idx red).map k) w = 2) := by
  constructor
  · refine connected_replace A (short idx red) (long idx red) i j k (g idx red) hconn ?_
      (local_reachable idx red) (local_cover idx red) (fun x => ⟨t x,hident x⟩) hcover
    intro x y h
    have hd : deg (A ⊔ (orig idx red).map i) (i x) = 2 := hreg (i x)
    rw [deg_sup _ _ _ (hdisj₀ (i x)),deg_map,deg_orig_short] at hd
    letI : Nonempty {u // A.Adj (i x) u} := ⟨⟨y,h⟩⟩
    have hp : 0 < deg A (i x) := Nat.card_pos
    rw [local_fix_deg idx red x (by omega),hident]
  · exact regular_replace A (orig idx red) (long idx red) i j k t hreg hdisj₀ hdisj₁ hident hinter
      (long_degree idx red) (long_new_degree idx red) hcover

/-- Split a graph into exterior edges and a prescribed finite restriction. -/
theorem split_graph {V I : Type*} (H : SimpleGraph V) (L F : SimpleGraph I) (i : I ↪ V)
    (hf : ∀ x y, F.Adj x y ↔ L.Adj x y ∧ H.Adj (i x) (i y)) :
    H = (H \ L.map i) ⊔ F.map i := by
  ext u v
  constructor
  · intro h
    by_cases hl : (L.map i).Adj u v
    · right
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i L u v).1 hl
      exact (SimpleGraph.map_adj i F (i x) (i y)).2 ⟨x,y,(hf x y).2 ⟨hxy,h⟩,rfl,rfl⟩
    · exact Or.inl ⟨h,hl⟩
  · rintro (⟨h,_⟩ | h)
    · exact h
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i F u v).1 h
      exact ((hf x y).1 hxy).2

/-- Two imported color factors glue to disjoint new factors of the expanded graph. -/
theorem glue_factors {V W : Type*} [Finite V] [Finite W]
    (A B : SimpleGraph V) (i : Fin 8 ↪ V) (j : V ↪ W) (k : Fin 16 ↪ W)
    (idx : Idx)
    (hregA : ∀ v, deg (A ⊔ (orig idx true).map i) v = 2)
    (hregB : ∀ v, deg (B ⊔ (orig idx false).map i) v = 2)
    (hconnA : (A ⊔ (short idx true).map i).Connected)
    (hconnB : (B ⊔ (short idx false).map i).Connected)
    (hdisjA : ∀ u v, ¬ (A.Adj u v ∧ ((orig idx true).map i).Adj u v))
    (hdisjB : ∀ u v, ¬ (B.Adj u v ∧ ((orig idx false).map i).Adj u v))
    (hAB : ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v))
    (hsep : ∀ u v, ¬ (((A ⊔ B).map j).Adj u v ∧ (longBase.map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    ∃ P Q : SimpleGraph W, P.Connected ∧ Q.Connected ∧ (∀ w, deg P w = 2) ∧
      (∀ w, deg Q w = 2) ∧ (∀ u v, ¬ (P.Adj u v ∧ Q.Adj u v)) ∧
      P ⊔ Q = (A ⊔ B).map j ⊔ longBase.map k := by
  have hsub (red : Bool) : long idx red ≤ longBase := by
    intro u v h
    apply (long_base idx u v).2
    cases red <;> simp_all
  have hdisjA' (u v : W) : ¬ ((A.map j).Adj u v ∧ ((long idx true).map k).Adj u v) := by
    rintro ⟨h1,h2⟩
    exact hsep u v ⟨(SimpleGraph.map_monotone j le_sup_left) h1,(SimpleGraph.map_monotone k (hsub true)) h2⟩
  have hdisjB' (u v : W) : ¬ ((B.map j).Adj u v ∧ ((long idx false).map k).Adj u v) := by
    rintro ⟨h1,h2⟩
    exact hsep u v ⟨(SimpleGraph.map_monotone j le_sup_right) h1,(SimpleGraph.map_monotone k (hsub false)) h2⟩
  obtain ⟨cA,dA⟩ := glue_one A i j k idx true hregA hconnA hdisjA hdisjA' hident hinter hcover
  obtain ⟨cB,dB⟩ := glue_one B i j k idx false hregB hconnB hdisjB hdisjB' hident hinter hcover
  refine ⟨_,_,cA,cB,dA,dB,?_,?_⟩
  · intro u v h
    rcases h with ⟨(a|a),(b|b)⟩
    · obtain ⟨a1,a2,ha,rfl,rfl⟩ := (SimpleGraph.map_adj j A u v).1 a
      obtain ⟨b1,b2,hb,hb1,hb2⟩ := (SimpleGraph.map_adj j B (j a1) (j a2)).1 b
      have h1 : b1 = a1 := j.injective hb1
      have h2 : b2 = a2 := j.injective hb2
      subst b1; subst b2
      exact hAB _ _ ⟨ha,hb⟩
    · exact hsep _ _ ⟨(SimpleGraph.map_monotone j le_sup_left) a,(SimpleGraph.map_monotone k (hsub false)) b⟩
    · exact hsep _ _ ⟨(SimpleGraph.map_monotone j le_sup_right) b,(SimpleGraph.map_monotone k (hsub true)) a⟩
    · obtain ⟨a1,a2,ha,rfl,rfl⟩ := (SimpleGraph.map_adj k (long idx true) u v).1 a
      have hb : (long idx false).Adj a1 a2 := (SimpleGraph.map_adj_apply).1 b
      exact long_disj idx _ _ ⟨ha,hb⟩
  · have hl : long idx true ⊔ long idx false = longBase := by ext u v; exact (long_base idx u v).symm
    rw [PrismChooseAlt.map_sup_graph, ← hl, PrismChooseAlt.map_sup_graph]
    ac_rfl

end PrismAssemble

-- Module FactorCore

namespace PrismCore
open SimpleGraph PrismGlue PrismLocal PrismAssemble

lemma map_adj_mono {V W : Type*} (i : V ↪ W) {G H : SimpleGraph V} (h : G ≤ H) : G.map i ≤ H.map i := SimpleGraph.map_monotone i h

def sq4 := EGraph ([(0,1),(2,3),(0,2),(1,3)] : List (Fin 4 × Fin 4))
instance : DecidableRel sq4.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
lemma sq4_dc : ∀ x, dc sq4 x = 2 := by decide
lemma sq4_deg (x : Fin 4) : deg sq4 x = 2 := by rw [deg_dc,sq4_dc]

lemma no_red_square {V : Type*} [Fintype V] (H : SimpleGraph V) (f : Fin 4 ↪ V)
    (hcard : 4 < Fintype.card V) (hreg : ∀ v, deg H v = 2) (hconn : H.Connected)
    (h01 : H.Adj (f 0) (f 1)) (h23 : H.Adj (f 2) (f 3))
    (h02 : H.Adj (f 0) (f 2)) (h13 : H.Adj (f 1) (f 3)) : False := by
  have hle : sq4.map f ≤ H := by
    intro u v h
    obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj f sq4 u v).1 h
    have hc : ∀ a b : Fin 4, sq4.Adj a b →
        (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨
        (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=1 ∧ b=3) ∨ (a=3 ∧ b=1) := by decide
    rcases hc a b hab with hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy <;>
      rcases hxy with ⟨rfl,rfl⟩ <;> first | exact h01 | exact h01.symm | exact h23 | exact h23.symm | exact h02 | exact h02.symm | exact h13 | exact h13.symm
  have hs := surj_of_regular_embedding H sq4 f 2 hconn hle hreg sq4_deg
  have hc := Fintype.card_le_of_surjective f hs
  simp at hc
  omega

def pickSquare (b : Bool) : Fin 4 ↪ Fin 8 :=
  ⟨fun x => ⟨x.val%2+4*(x.val/2)+(if b then 2 else 0),by cases b <;> simp <;> omega⟩,
   fun x y h => by cases b <;> apply Fin.ext <;> have hh := congrArg (fun z : Fin 8 => z.val) h <;> simp at hh <;> omega⟩

lemma no_pair {V : Type*} [Fintype V] (H : SimpleGraph V) (i : Fin 8 ↪ V)
    (hcard : 4 < Fintype.card V) (hreg : ∀ v, deg H v = 2) (hconn : H.Connected)
    (hm : match0.map i ≤ H) :
    (¬ (H.Adj (i (lo 0)) (i (hi 0)) ∧ H.Adj (i (lo 1)) (i (hi 1)))) ∧
    (¬ (H.Adj (i (lo 2)) (i (hi 2)) ∧ H.Adj (i (lo 3)) (i (hi 3)))) := by
  have hadj (x y : Fin 8) (h : match0.Adj x y) : H.Adj (i x) (i y) := hm ((SimpleGraph.map_adj_apply).2 h)
  constructor
  · rintro ⟨ha,hb⟩
    exact no_red_square H ((pickSquare false).trans i) hcard hreg hconn (hadj 0 1 (by decide))
      (hadj 4 5 (by decide)) ha hb
  · rintro ⟨ha,hb⟩
    exact no_red_square H ((pickSquare true).trans i) hcard hreg hconn (hadj 2 3 (by decide))
      (hadj 6 7 (by decide)) ha hb

lemma old_eq_match0 : orig 0 true = match0 := by ext x y; exact (by decide : ∀ u v : Fin 8, (orig 0 true).Adj u v ↔ match0.Adj u v) x y
local instance : DecidableRel PrismChooseAlt.alt1.Adj := by unfold PrismChooseAlt.alt1; infer_instance
local instance : DecidableRel PrismChooseAlt.alt2.Adj := by unfold PrismChooseAlt.alt2; infer_instance
local instance : DecidableRel PrismChooseAlt.old.Adj := by unfold PrismChooseAlt.old; infer_instance
lemma old_alt_eq0 : short 0 true = PrismChooseAlt.alt1 := by
  ext x y
  have h : ∀ u v : Fin 8, (short 0 true).Adj u v ↔ PrismChooseAlt.alt1.Adj u v := by simp only [PrismChooseAlt.alt1,SimpleGraph.sup_adj,SimpleGraph.edge_adj]; decide
  exact h x y
lemma old_alt_eq1 : short 1 true = PrismChooseAlt.alt2 := by
  ext x y
  have h : ∀ u v : Fin 8, (short 1 true).Adj u v ↔ PrismChooseAlt.alt2.Adj u v := by simp only [PrismChooseAlt.alt2,SimpleGraph.sup_adj,SimpleGraph.edge_adj]; decide
  exact h x y
lemma base_old_eq : match0 = PrismChooseAlt.old := by
  ext x y
  have h : ∀ u v : Fin 8, match0.Adj u v ↔ PrismChooseAlt.old.Adj u v := by simp only [PrismChooseAlt.old,SimpleGraph.sup_adj,SimpleGraph.edge_adj]; decide
  exact h x y
lemma orig0_1 (red : Bool) : orig 0 red = orig 1 red := by ext x y; exact (by decide : ∀ b : Bool, ∀ u v : Fin 8, (orig 0 b).Adj u v ↔ (orig 1 b).Adj u v) red x y

/-- General monochrome square patch, abstract graph interface. -/
theorem mono_square_factors {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (P : SimpleGraph V) (H K : SimpleGraph V) (i : Fin 8 ↪ V) (j : V ↪ W) (k : Fin 16 ↪ W)
    (hcard : 4 < Fintype.card V)
    (hHreg : ∀ v, deg H v = 2) (hKreg : ∀ v, deg K v = 2)
    (hHconn : H.Connected) (hKconn : K.Connected)
    (hHK : H ⊔ K = P) (hdisj : ∀ u v, ¬(H.Adj u v ∧ K.Adj u v))
    (hlocal : oldBase.map i ≤ P) (hmono : match0.map i ≤ H)
    (hsep : ∀ u v, ¬ (((P \ oldBase.map i).map j).Adj u v ∧ (longBase.map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    ∃ R B : SimpleGraph W, R.Connected ∧ B.Connected ∧ (∀ w, deg R w = 2) ∧
      (∀ w, deg B w = 2) ∧ (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) ∧
      R ⊔ B = (P \ oldBase.map i).map j ⊔ longBase.map k := by
  classical
  let r : Fin 4 → Bool := fun x => decide (H.Adj (i (lo x)) (i (hi x)))
  have hn := no_pair H i hcard hHreg hHconn hmono
  have hn0 : ¬(r 0 = true ∧ r 1 = true) := by intro h; apply hn.1; exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  have hn1 : ¬(r 2 = true ∧ r 3 = true) := by intro h; apply hn.2; exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  obtain ⟨idx,hr,hidx⟩ := choose_idx r hn0 hn1
  let A := H \ oldBase.map i
  let B := K \ oldBase.map i
  have hext : A ⊔ B = P \ oldBase.map i := by
    ext u v
    change (H.Adj u v ∧ ¬(oldBase.map i).Adj u v) ∨ (K.Adj u v ∧ ¬(oldBase.map i).Adj u v) ↔ _
    rw [← hHK]
    change _ ↔ (H.Adj u v ∨ K.Adj u v) ∧ ¬ (oldBase.map i).Adj u v
    tauto
  have hred (x y : Fin 8) : (orig idx true).Adj x y ↔ oldBase.Adj x y ∧ H.Adj (i x) (i y) := by
    rw [orig_formula,old_formula]
    simp only [true_and]
    by_cases hm : match0.Adj x y
    · have hh : H.Adj (i x) (i y) := hmono (SimpleGraph.map_adj_apply.mpr hm)
      simp [hm,hh]
    · simp only [hm,false_or]
      constructor
      · rintro ⟨hu,hv⟩
        refine ⟨hu,?_⟩
        obtain ⟨z,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := rung_cases x y hu
        · have hz := hr z; have hh : (⟨(lo z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [lo]
          rw [hh,hz] at hv
          exact of_decide_eq_true hv
        · have hz := hr z; have hh : (⟨(hi z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [hi]
          rw [hh,hz] at hv
          exact (of_decide_eq_true hv).symm
      · rintro ⟨hu,hv⟩
        refine ⟨hu,?_⟩
        obtain ⟨z,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := rung_cases x y hu
        · have hh : (⟨(lo z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [lo]
          rw [hh,hr]
          exact decide_eq_true hv
        · have hh : (⟨(hi z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [hi]
          rw [hh,hr]
          exact decide_eq_true hv.symm
  have hblue (x y : Fin 8) : (orig idx false).Adj x y ↔ oldBase.Adj x y ∧ K.Adj (i x) (i y) := by
    constructor
    · intro hb
      have hl := (orig_base idx x y).2 (Or.inr hb)
      have hp : P.Adj (i x) (i y) := hlocal (SimpleGraph.map_adj_apply.mpr hl)
      rw [← hHK] at hp
      refine ⟨hl,hp.resolve_left (fun h => ?_)⟩
      exact orig_disj idx x y ⟨(hred x y).2 ⟨hl,h⟩,hb⟩
    · rintro ⟨hl,hk⟩
      exact ((orig_base idx x y).1 hl).resolve_left (fun h => hdisj _ _ ⟨(hred x y).1 h |>.2,hk⟩)
  have hsplitH : H = A ⊔ (orig idx true).map i := split_graph H oldBase _ i hred
  have hsplitK : K = B ⊔ (orig idx false).map i := split_graph K oldBase _ i hblue
  have finish (ix : Idx) (heqA : orig ix true = orig idx true) (heqB : orig ix false = orig idx false)
      (hcA : (A ⊔ (short ix true).map i).Connected)
      (hcB : (B ⊔ (short ix false).map i).Connected) :
      ∃ R B : SimpleGraph W, R.Connected ∧ B.Connected ∧ (∀ w, deg R w = 2) ∧
      (∀ w, deg B w = 2) ∧ (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) ∧
      R ⊔ B = (P \ oldBase.map i).map j ⊔ longBase.map k := by
    have hdisjA (u v : V) : ¬ (A.Adj u v ∧ ((orig ix true).map i).Adj u v) := by
      rintro ⟨ha,hb⟩; rw [heqA] at hb
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i _ u v).1 hb
      exact ha.2 (SimpleGraph.map_adj_apply.mpr ((hred _ _).1 hxy).1)
    have hdisjB (u v : V) : ¬ (B.Adj u v ∧ ((orig ix false).map i).Adj u v) := by
      rintro ⟨ha,hb⟩; rw [heqB] at hb
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i _ u v).1 hb
      exact ha.2 (SimpleGraph.map_adj_apply.mpr ((hblue _ _).1 hxy).1)
    obtain ⟨R,T,hR,hT,dr,dt,hd,he⟩ := glue_factors A B i j k ix
      (fun v => by rw [heqA,← hsplitH]; exact hHreg v)
      (fun v => by rw [heqB,← hsplitK]; exact hKreg v) hcA hcB hdisjA hdisjB
      (fun u v h => hdisj _ _ ⟨h.1.1,h.2.1⟩) (by rw [hext]; exact hsep) hident hinter hcover
    exact ⟨R,T,hR,hT,dr,dt,hd,he.trans (by rw [hext])⟩
  rcases idx_zero_or_large idx hidx with rfl | hlarge
  · have hbase : orig 0 true = PrismChooseAlt.old := old_eq_match0.trans base_old_eq
    rw [hbase] at hsplitH
    have hA : (A ⊔ PrismChooseAlt.old.map i).Connected := hsplitH ▸ hHconn
    have hdeg : ∀ v, deg (A ⊔ PrismChooseAlt.old.map i) v = 2 := fun v => hsplitH ▸ hHreg v
    have hdis (u v : V) : ¬ (A.Adj u v ∧ (PrismChooseAlt.old.map i).Adj u v) := by
      rintro ⟨ha,hb⟩
      rw [← hbase] at hb
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i _ u v).1 hb
      exact ha.2 (SimpleGraph.map_adj_apply.mpr ((hred _ _).1 hxy).1)
    rcases PrismChooseAlt.choose i A hA hdeg hdis with hA1 | hA2
    · apply finish 0 rfl rfl
      · rwa [old_alt_eq0]
      · rwa [← orig_blue_graph,← hsplitK]
    · apply finish 1 (orig0_1 true).symm (orig0_1 false).symm
      · rwa [old_alt_eq1]
      · rwa [← orig_blue_graph,← orig0_1,← hsplitK]
  · apply finish idx rfl rfl
    · rwa [← orig_red_graph idx hlarge,← hsplitH]
    · rwa [← orig_blue_graph,← hsplitK]

end PrismCore

-- Module Interface

namespace PrismInterface
open SimpleGraph PrismLocal

abbrev P0Type (n : ℕ) := Fin n × Fin 2

def ports {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n) : Fin 8 → P0Type n :=
  ![(u₁,0),(v₁,0),(v₂,0),(u₂,0),(u₁,1),(v₁,1),(v₂,1),(u₂,1)]
def oldPort {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n) (h11 : u₁ ≠ v₁) (h22 : u₂ ≠ v₂)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂) : Fin 8 ↪ P0Type n :=
  ⟨ports u₁ v₁ u₂ v₂, by intro x y h; fin_cases x <;> fin_cases y <;> simp_all [ports,ne_comm]⟩

def oldEmb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) : P0Type n ↪ V × Fin 2 :=
  ⟨fun p => (e (Sum.inl p.1),p.2),by rintro ⟨a,b⟩ ⟨c,d⟩ h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; exact Prod.ext (Sum.inl.inj (e.injective h1)) h2⟩

def sqPorts : Fin 8 → Fin 4 × Fin 2 := ![(0,0),(1,0),(3,0),(2,0),(0,1),(1,1),(3,1),(2,1)]
def newEmb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) : Fin 8 ↪ V × Fin 2 :=
  ⟨fun x => (e (Sum.inr (sqPorts x).1),(sqPorts x).2), by
    intro x y h; have h1 := Sum.inr.inj (e.injective (congrArg Prod.fst h)); have h2 := congrArg Prod.snd h
    have h3 : sqPorts x = sqPorts y := Prod.ext h1 h2
    have hinj : Function.Injective sqPorts := by decide
    exact hinj h3⟩

lemma old_new_ne {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (p : P0Type n) (x : Fin 8) :
    oldEmb e p ≠ newEmb e x := by
  intro h; have h1 := e.injective (congrArg Prod.fst h); cases h1

def localEmb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) : Fin 16 ↪ V × Fin 2 :=
  ⟨fun z => if h : z.val < 8 then oldEmb e (i ⟨z.val,h⟩) else newEmb e ⟨z.val-8,by omega⟩,by
    intro x y h
    by_cases hx : x.val<8 <;> by_cases hy : y.val<8 <;> simp only [dif_pos,dif_neg,hx,hy] at h
    · have h1 := i.injective ((oldEmb e).injective h)
      exact Fin.ext (congrArg (fun z : Fin 8 => z.val) h1)
    · exact False.elim (old_new_ne e _ _ h)
    · exact False.elim (old_new_ne e _ _ h.symm)
    · have h1 := (newEmb e).injective h
      apply Fin.ext
      have hh := congrArg (fun z : Fin 8 => z.val) h1
      simp at hh
      omega⟩

lemma local_old {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (x : Fin 8) :
    localEmb e i (t x) = oldEmb e (i x) := by
  change (if h : (t x).val < 8 then oldEmb e (i ⟨(t x).val,h⟩) else newEmb e ⟨(t x).val-8,by omega⟩) = _
  have h : (t x).val < 8 := x.isLt
  rw [dif_pos h]
  rfl
lemma local_new {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (x : Fin 8) :
    localEmb e i (Fin.natAdd 8 x) = newEmb e x := by
  change (if h : (Fin.natAdd 8 x).val < 8 then oldEmb e (i ⟨(Fin.natAdd 8 x).val,h⟩) else newEmb e ⟨(Fin.natAdd 8 x).val-8,by omega⟩) = _
  have h : ¬ (Fin.natAdd 8 x).val < 8 := by simp [Fin.natAdd]
  rw [dif_neg h]
  congr 1
  apply Fin.ext
  simp [Fin.natAdd]

lemma local_old_iff {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n)
    (z : Fin 16) (p : P0Type n) :
    localEmb e i z = oldEmb e p ↔ ∃ x : Fin 8, z = t x ∧ i x = p := by
  constructor
  · intro h
    by_cases hz : z.val < 8
    · let x : Fin 8 := ⟨z.val,hz⟩
      have he : z = t x := Fin.ext rfl
      refine ⟨x,he,?_⟩
      rw [he,local_old] at h
      exact (oldEmb e).injective h
    · let x : Fin 8 := ⟨z.val-8,by omega⟩
      have he : z = Fin.natAdd 8 x := by apply Fin.ext; simp [x,Fin.natAdd]; omega
      rw [he,local_new] at h
      exact False.elim (old_new_ne e p x h.symm)
  · rintro ⟨x,rfl,rfl⟩; exact local_old e i x
lemma local_new_iff {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n)
    (z : Fin 16) (x : Fin 8) : localEmb e i z = newEmb e x ↔ z = Fin.natAdd 8 x := by
  rw [← local_new e i x]
  exact (localEmb e i).injective.eq_iff

lemma cover_emb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (w : V × Fin 2) :
    (∃ p, oldEmb e p = w) ∨ ∃ x, newEmb e x = w := by
  obtain ⟨v,l⟩ := w
  cases hv : e.symm v with
  | inl u => left; exact ⟨(u,l), Prod.ext (by change e (Sum.inl u) = v; rw [← hv]; simp) rfl⟩
  | inr q => right
             have hs : Function.Surjective sqPorts := by decide
             obtain ⟨x,hx⟩ := hs (q,l)
             exact ⟨x,by change (e (Sum.inr (sqPorts x).1),(sqPorts x).2) = (v,l); rw [hx]; simp [← hv]⟩

def rungGraph := EGraph ([(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8))
def squareGraph := EGraph ([(0,1),(1,2),(2,3),(0,3),(4,5),(5,6),(6,7),(4,7),(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8))
instance : DecidableRel rungGraph.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance : DecidableRel squareGraph.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
lemma base_union : oldBase = match0 ⊔ rungGraph := by ext x y; exact (by decide : ∀ u v : Fin 8, oldBase.Adj u v ↔ (match0 ⊔ rungGraph).Adj u v) x y
lemma long_old_iff : ∀ x y : Fin 8, longBase.Adj (t x) (t y) ↔ rungGraph.Adj x y := by decide
lemma long_mix_iff : ∀ x y : Fin 8, longBase.Adj (t x) (Fin.natAdd 8 y) ↔ x = y := by decide
lemma long_new_iff : ∀ x y : Fin 8, longBase.Adj (Fin.natAdd 8 x) (Fin.natAdd 8 y) ↔ squareGraph.Adj x y := by decide

lemma map_long_old {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (p q : P0Type n) :
    (longBase.map (localEmb e i)).Adj (oldEmb e p) (oldEmb e q) ↔ (rungGraph.map i).Adj p q := by
  rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    obtain ⟨x,rfl,hx⟩ := (local_old_iff e i a p).1 ha
    obtain ⟨y,rfl,hy⟩ := (local_old_iff e i b q).1 hb
    exact ⟨x,y,(long_old_iff x y).1 hab,hx,hy⟩
  · rintro ⟨x,y,hxy,hx,hy⟩
    exact ⟨t x,t y,(long_old_iff x y).2 hxy,(local_old_iff e i _ _).2 ⟨x,rfl,hx⟩,(local_old_iff e i _ _).2 ⟨y,rfl,hy⟩⟩
lemma map_long_mix {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (p : P0Type n) (y : Fin 8) :
    (longBase.map (localEmb e i)).Adj (oldEmb e p) (newEmb e y) ↔ i y = p := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    obtain ⟨x,rfl,hx⟩ := (local_old_iff e i a p).1 ha
    rw [(local_new_iff e i _ _).1 hb] at hab
    rwa [← (long_mix_iff x y).1 hab]
  · intro h
    exact ⟨t y,Fin.natAdd 8 y,(long_mix_iff y y).2 rfl,(local_old_iff e i _ _).2 ⟨y,rfl,h⟩,local_new e i y⟩
lemma map_long_new {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (x y : Fin 8) :
    (longBase.map (localEmb e i)).Adj (newEmb e x) (newEmb e y) ↔ squareGraph.Adj x y := by
  rw [← local_new e i x,← local_new e i y,SimpleGraph.map_adj_apply,long_new_iff]

end PrismInterface

namespace PrismInterface
open SimpleGraph PrismLocal

def ExpAdj {n : ℕ} (G₀ : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n) : (Fin n ⊕ Fin 4) → (Fin n ⊕ Fin 4) → Prop
  | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u,v) ≠ s(u₁,v₁) ∧ s(u,v) ≠ s(u₂,v₂)
  | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
  | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
  | Sum.inr j, Sum.inr k =>
    let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
    f j k ∨ f k j

lemma match_cases : ∀ a b : Fin 8, match0.Adj a b ↔
  (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨
  (a=4 ∧ b=5) ∨ (a=5 ∧ b=4) ∨ (a=6 ∧ b=7) ∨ (a=7 ∧ b=6) := by decide
lemma rung_cases' : ∀ a b : Fin 8, rungGraph.Adj a b ↔
  (a=0 ∧ b=4) ∨ (a=4 ∧ b=0) ∨ (a=1 ∧ b=5) ∨ (a=5 ∧ b=1) ∨
  (a=2 ∧ b=6) ∨ (a=6 ∧ b=2) ∨ (a=3 ∧ b=7) ∨ (a=7 ∧ b=3) := by decide

section Exp
variable {n : ℕ} {V : Type*} (G₀ : SimpleGraph (Fin n)) (G : SimpleGraph V)
  (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V)
  (h11 : u₁ ≠ v₁) (h22 : u₂ ≠ v₂) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)


lemma mapped_match (p q : P0Type n) : (match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q ↔
    p.2 = q.2 ∧ (s(p.1,q.1) = s(u₁,v₁) ∨ s(p.1,q.1) = s(u₂,v₂)) := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,hxy,rfl,rfl⟩
    rcases (match_cases x y).1 hxy with h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp [oldPort,ports,Sym2.eq_iff]
  · rintro ⟨hl,hp⟩
    rcases p with ⟨a,l⟩; rcases q with ⟨b,m⟩
    change l = m at hl; subst m
    change s(a,b)=s(u₁,v₁) ∨ s(a,b)=s(u₂,v₂) at hp
    simp only [Sym2.eq_iff] at hp
    rcases hp with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · fin_cases l
      · exact ⟨0,1,by decide,rfl,rfl⟩
      · exact ⟨4,5,by decide,rfl,rfl⟩
    · fin_cases l
      · exact ⟨1,0,by decide,rfl,rfl⟩
      · exact ⟨5,4,by decide,rfl,rfl⟩
    · fin_cases l
      · exact ⟨3,2,by decide,rfl,rfl⟩
      · exact ⟨7,6,by decide,rfl,rfl⟩
    · fin_cases l
      · exact ⟨2,3,by decide,rfl,rfl⟩
      · exact ⟨6,7,by decide,rfl,rfl⟩

lemma mapped_rungs (p q : P0Type n) : (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q → p.1 = q.1 ∧ p.2 ≠ q.2 := by
  intro h
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) rungGraph p q).1 h
  rcases (rung_cases' x y).1 hxy with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl⟩ <;> simp [oldPort,ports]

lemma local_le_prism (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂) : oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) ≤ (G₀ □ (⊤ : SimpleGraph (Fin 2))) := by
  rw [base_union,PrismChooseAlt.map_sup_graph]
  intro p q h
  rcases h with h|h
  · obtain ⟨hl,he⟩ := (mapped_match u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q).1 h
    apply Or.inl
    refine ⟨?_,hl⟩
    change s(p.1,q.1) ∈ G₀.edgeSet
    rcases he with he|he <;> rw [he] <;> assumption
  · exact Or.inr ((mapped_rungs u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q h).symm)

lemma oldold (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (p q : P0Type n) : ((G □ (⊤ : SimpleGraph (Fin 2)))).Adj ((oldEmb e) p) ((oldEmb e) q) ↔ ((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q ∧ ¬ (match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q := by
  rw [mapped_match u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q]
  change (G.Adj (e (Sum.inl p.1)) (e (Sum.inl q.1)) ∧ p.2 = q.2 ∨
      p.2 ≠ q.2 ∧ e (Sum.inl p.1) = e (Sum.inl q.1)) ↔ _
  rw [hadj]
  simp only [ExpAdj, Equiv.apply_eq_iff_eq,Sum.inl.injEq,SimpleGraph.boxProd_adj,SimpleGraph.top_adj]
  tauto

lemma oldnew (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (p : P0Type n) (x : Fin 8) : ((G □ (⊤ : SimpleGraph (Fin 2)))).Adj ((oldEmb e) p) ((newEmb e) x) ↔ (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) x = p := by
  rcases p with ⟨v,l⟩
  change (G.Adj (e (Sum.inl v)) (e (Sum.inr (sqPorts x).1)) ∧ l = (sqPorts x).2 ∨
      l ≠ (sqPorts x).2 ∧ e (Sum.inl v) = e (Sum.inr (sqPorts x).1)) ↔ ports u₁ v₁ u₂ v₂ x = (v,l)
  rw [hadj]
  simp only [Equiv.apply_eq_iff_eq,Sum.inl_ne_inr,and_false,or_false]
  fin_cases x <;> simp [ExpAdj,sqPorts,ports,Prod.ext_iff,eq_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma newnew (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (x y : Fin 8) : ((G □ (⊤ : SimpleGraph (Fin 2)))).Adj ((newEmb e) x) ((newEmb e) y) ↔ squareGraph.Adj x y := by
  change (G.Adj (e (Sum.inr (sqPorts x).1)) (e (Sum.inr (sqPorts y).1)) ∧ (sqPorts x).2 = (sqPorts y).2 ∨
    (sqPorts x).2 ≠ (sqPorts y).2 ∧ e (Sum.inr (sqPorts x).1) = e (Sum.inr (sqPorts y).1)) ↔ _
  rw [hadj]
  simp only [Equiv.apply_eq_iff_eq,Sum.inr.injEq,ExpAdj]
  have hn : ∀ x y : Fin 8, (((sqPorts x).1 = 0 ∧ ((sqPorts y).1 = 1 ∨ (sqPorts y).1 = 2)) ∨
      ((sqPorts x).1 = 3 ∧ ((sqPorts y).1 = 1 ∨ (sqPorts y).1 = 2)) ∨
      ((sqPorts y).1 = 0 ∧ ((sqPorts x).1 = 1 ∨ (sqPorts x).1 = 2)) ∨
      ((sqPorts y).1 = 3 ∧ ((sqPorts x).1 = 1 ∨ (sqPorts x).1 = 2))) ∧ (sqPorts x).2 = (sqPorts y).2 ∨
      (sqPorts x).2 ≠ (sqPorts y).2 ∧ (sqPorts x).1 = (sqPorts y).1 ↔ squareGraph.Adj x y := by decide
  have h := hn x y
  tauto

lemma exterior_ne_new (A : SimpleGraph (P0Type n)) (w : V × Fin 2) (x : Fin 8) : ¬ (A.map (oldEmb e)).Adj w ((newEmb e) x) := by
  intro h
  obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj (oldEmb e) A w ((newEmb e) x)).1 h
  exact old_new_ne e b x hb

lemma new_graph_eq (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (hle : oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) ≤ (G₀ □ (⊤ : SimpleGraph (Fin 2)))) : ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).map (oldEmb e) ⊔ longBase.map (localEmb e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) = (G □ (⊤ : SimpleGraph (Fin 2))) := by
  ext u v
  rcases cover_emb e u with ⟨p,rfl⟩ | ⟨x,rfl⟩ <;> rcases cover_emb e v with ⟨q,rfl⟩ | ⟨y,rfl⟩
  · rw [SimpleGraph.sup_adj,SimpleGraph.map_adj_apply,map_long_old e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) p q,
        oldold G₀ G u₁ v₁ u₂ v₂ e h11 h22 h12 h13 h21 h23 hadj p q]
    rw [base_union,PrismChooseAlt.map_sup_graph]
    change (((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q ∧ ¬((match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q ∨ (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q)) ∨ (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q ↔ ((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q ∧ ¬(match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q
    have hsub : (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q → ((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q := fun h => Or.inr ((mapped_rungs u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q h).symm)
    have hnot : (match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q → ¬(rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q := by
      intro h h'; exact (mapped_rungs u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q h').2 ((mapped_match u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q).1 h).1
    tauto
  · rw [SimpleGraph.sup_adj,map_long_mix e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) p y,oldnew G₀ G u₁ v₁ u₂ v₂ e h11 h22 h12 h13 h21 h23 hadj p y]
    simp [exterior_ne_new e ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) ((oldEmb e) p) y]
  · rw [SimpleGraph.adj_comm (G := ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).map (oldEmb e) ⊔ longBase.map (localEmb e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23))),SimpleGraph.adj_comm (G := (G □ (⊤ : SimpleGraph (Fin 2))))]
    rw [SimpleGraph.sup_adj,map_long_mix e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) q x,oldnew G₀ G u₁ v₁ u₂ v₂ e h11 h22 h12 h13 h21 h23 hadj q x]
    simp [exterior_ne_new e ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) ((oldEmb e) q) x]
  · rw [SimpleGraph.sup_adj,map_long_new e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) x y,newnew G₀ G u₁ v₁ u₂ v₂ e hadj x y]
    simp [exterior_ne_new e ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) ((newEmb e) x) y]

lemma exterior_separate (u v : V × Fin 2) : ¬ ((((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).map (oldEmb e)).Adj u v ∧ (longBase.map (localEmb e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23))).Adj u v) := by
  rintro ⟨ha,hb⟩
  obtain ⟨p,q,hpq,rfl,rfl⟩ := (SimpleGraph.map_adj (oldEmb e) ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) u v).1 ha
  have h := (map_long_old e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) p q).1 hb
  apply hpq.2
  rw [base_union,PrismChooseAlt.map_sup_graph]
  exact Or.inr h

end Exp
end PrismInterface

-- Module CycleHelpers

namespace PrismCycle
open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles
-- Credit: @justinehler (merged LTS reduction PR 376017, Part 1).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1.H1.R2.H1.R1.lean
private lemma card_filter_eq_of_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (i₁ i₂ : DecidablePred p) :
    (@Finset.filter _ p i₁ s).card = (@Finset.filter _ p i₂ s).card :=
  congrArg Finset.card (by ext x; simp)

private lemma ite_eq_of_dec {α : Type*} (p : Prop) (a b : α) (i₁ i₂ : Decidable p) :
    @ite α p i₁ a b = @ite α p i₂ a b := by
  by_cases h : p <;> simp [h]

-- ============================================================================
-- Part 1: Two-Factor <-> Hamilton Decomposition Equivalence
-- ============================================================================

private lemma two_reg_other_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {u v : W} (huv : H.Adj u v) :
    ∃! w : W, H.Adj v w ∧ w ≠ u := by
  have hcard : (H.neighborFinset v).card = 2 :=
    (H.card_neighborFinset_eq_degree v).trans (hreg v)
  have hu : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr huv.symm
  have herase : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ (H.neighborFinset v).erase u := by rw [hw]; exact Finset.mem_singleton_self w
    rw [Finset.mem_erase, H.mem_neighborFinset] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · intro x ⟨hvx, hxu⟩
    have hmem : x ∈ (H.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hxu, (H.mem_neighborFinset v x).mpr hvx⟩
    rw [hw, Finset.mem_singleton] at hmem
    exact hmem

private lemma two_reg_neighbor_eq_or {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {v a b c : W} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_cases hca : c = a
  · exact Or.inl hca
  · right
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg ha.symm
    exact (huniq c ⟨hc, hca⟩).trans (huniq b ⟨hb, hab.symm⟩).symm

private lemma walk_of_seq {W : Type*} {H : SimpleGraph W} (f : ℕ → W)
    (hadj : ∀ k, H.Adj (f k) (f (k + 1))) :
    ∀ a d : ℕ, ∃ p : H.Walk (f a) (f (a + d)),
      p.support = (List.range (d + 1)).map (fun k => f (a + k)) ∧
      p.edges = (List.range d).map (fun k => s(f (a + k), f (a + k + 1))) := by
  intro a d
  induction d with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨p, hsup, hedg⟩ := ih
    refine ⟨p.concat (hadj (a + d)), ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_concat, hsup]; simp [List.range_succ, Nat.add_assoc]
    · rw [SimpleGraph.Walk.edges_concat, hedg, List.range_succ, List.map_append]; simp [Nat.add_assoc]

private lemma exists_cycle_from_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2) (w₀ : W) :
    ∃ (L : ℕ) (f : ℕ → W), 3 ≤ L ∧ f 0 = w₀ ∧ f L = w₀ ∧
      (∀ k, H.Adj (f k) (f (k + 1))) ∧ (∀ k, f (k + 2) ≠ f k) ∧
      (∀ i j, i < L → j < L → f i = f j → i = j) ∧
      (∀ k < L, ∀ v, H.Adj (f k) v → ∃ j < L, f j = v) := by
  classical
  have hdeg0 : (H.neighborFinset w₀).card = 2 :=
    (H.card_neighborFinset_eq_degree w₀).trans (hreg w₀)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w₀).card)
  have hw01 : H.Adj w₀ w₁ := (H.mem_neighborFinset w₀ w₁).mp hw₁
  let D := {q : W × W // H.Adj q.1 q.2}
  let step : D → D := fun q =>
    ⟨(q.1.2, (two_reg_other_neighbor H hreg q.2).choose),
      (two_reg_other_neighbor H hreg q.2).choose_spec.1.1⟩
  have hstep_ne : ∀ q : D, (step q).1.2 ≠ q.1.1 := fun q =>
    (two_reg_other_neighbor H hreg q.2).choose_spec.1.2
  have hstep_inj : Function.Injective step := by
    intro q₁ q₂ hq
    have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun x => x.1.1) hq
    have h23 : (step q₁).1.2 = (step q₂).1.2 := congrArg (fun x => x.1.2) hq
    apply Subtype.ext; apply Prod.ext _ h12
    have hne1 : q₁.1.1 ≠ (step q₁).1.2 := (hstep_ne q₁).symm
    have hne2 : q₂.1.1 ≠ (step q₁).1.2 := by rw [h23]; exact (hstep_ne q₂).symm
    have hadj1 : H.Adj q₁.1.2 q₁.1.1 := q₁.2.symm
    have hadj2 : H.Adj q₁.1.2 q₂.1.1 := by rw [h12]; exact q₂.2.symm
    have hadj3 : H.Adj q₁.1.2 (step q₁).1.2 := (step q₁).2
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg hadj3.symm
    exact (huniq q₁.1.1 ⟨hadj1, hne1⟩).trans (huniq q₂.1.1 ⟨hadj2, hne2⟩).symm
  let q₀ : D := ⟨(w₀, w₁), hw01⟩
  let f : ℕ → W := fun k => (step^[k] q₀).1.1
  have hf_snd : ∀ k, (step^[k] q₀).1.2 = f (k + 1) := by
    intro k; change (step^[k] q₀).1.2 = (step^[k + 1] q₀).1.1
    rw [Function.iterate_succ_apply']
  have hf0 : f 0 = w₀ := rfl
  have hf1 : f 1 = w₁ := rfl
  have hf_adj : ∀ k, H.Adj (f k) (f (k + 1)) := fun k => by
    rw [← hf_snd k]; exact (step^[k] q₀).2
  have hf_ne2 : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 := hstep_ne (step^[k] q₀)
    have h2 : (step (step^[k] q₀)).1.2 = f (k + 2) := by
      have : step (step^[k] q₀) = step^[k + 1] q₀ := (Function.iterate_succ_apply' step k q₀).symm
      rw [this, hf_snd (k + 1)]
    rwa [h2] at h1
  have hex_ret : ∃ k : ℕ, 0 < k ∧ f k = w₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] q₀)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    have hdiff : step^[b - a] q₀ = q₀ := by
      have h1 : step^[a] (step^[b - a] q₀) = step^[a] q₀ := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, heq]
      exact (hstep_inj.iterate a) h1
    refine ⟨b - a, by omega, ?_⟩
    change (step^[b - a] q₀).1.1 = w₀
    rw [hdiff]
  let L : ℕ := Nat.find hex_ret
  have hL_pos : 0 < L := (Nat.find_spec hex_ret).1
  have hL_eq : f L = w₀ := (Nat.find_spec hex_ret).2
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt h =>
    Nat.find_min hex_ret hlt ⟨hk, h⟩
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1, hf1] at hL_eq; exact hw01.ne' hL_eq
    · have hne := hf_ne2 0; rw [hf0] at hne; rw [h2] at hL_eq; exact hne hL_eq
  have hf_inj : ∀ i j, i < L → j < L → f i = f j → i = j := by
    by_contra hno; push Not at hno
    have hex_j : ∃ j, j < L ∧ ∃ i, i < j ∧ f i = f j := by
      obtain ⟨i, j, hi, hj, heq, hne⟩ := hno
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j, hj, i, hlt, heq⟩
      · exact ⟨i, hi, j, hgt, heq.symm⟩
    set j := Nat.find hex_j
    have hj_lt : j < L := (Nat.find_spec hex_j).1
    obtain ⟨i, hij, hfi⟩ := (Nat.find_spec hex_j).2
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, hf0] at hfi; exact hL_min j (by omega) hj_lt hfi.symm
    have hadj_im1 : H.Adj (f i) (f (i - 1)) := by
      have := (hf_adj (i - 1)).symm; rwa [show i - 1 + 1 = i by omega] at this
    have hadj_ip1 : H.Adj (f i) (f (i + 1)) := hf_adj i
    have hadj_jm1 : H.Adj (f i) (f (j - 1)) := by
      rw [hfi]; have := (hf_adj (j - 1)).symm; rwa [show j - 1 + 1 = j by omega] at this
    have hne_im1_ip1 : f (i - 1) ≠ f (i + 1) := by
      have := hf_ne2 (i - 1); rw [show i - 1 + 2 = i + 1 by omega] at this; exact this.symm
    rcases two_reg_neighbor_eq_or H hreg hadj_im1 hadj_ip1 hadj_jm1 hne_im1_ip1 with hc1 | hc2
    · exact Nat.find_min hex_j (show j - 1 < j by omega) ⟨by omega, i - 1, by omega, hc1.symm⟩
    · by_cases heq_idx : i + 1 = j - 1
      · have hj_eq : Nat.find hex_j = i + 2 := by change j = i + 2; omega
        rw [hj_eq] at hfi; exact hf_ne2 i hfi.symm
      · rcases lt_or_gt_of_ne heq_idx with hlt | hgt
        · exact Nat.find_min hex_j (show j - 1 < j by omega) ⟨by omega, i + 1, hlt, hc2.symm⟩
        · have hj_eq : Nat.find hex_j = i + 1 := by change j = i + 1; omega
          rw [hj_eq] at hfi; exact (hf_adj i).ne hfi
  have hclosed : ∀ k < L, ∀ v, H.Adj (f k) v → ∃ j < L, f j = v := by
    intro k hk v huv
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]; have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h; omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨L - 1, by omega, rfl⟩
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm; rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · exact ⟨k - 1, by omega, rfl⟩
      · by_cases hlast : k + 1 = L
        · rw [hlast, hL_eq, ← hf0]; exact ⟨0, hL_pos, rfl⟩
        · exact ⟨k + 1, by omega, rfl⟩
  exact ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩

private lemma exists_ham_cycle_of_two_regular_connected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : 3 ≤ Fintype.card W)
    (hreg : H.IsRegularOfDegree 2) (hconn : H.Connected) :
    ∃ (w₀ : W) (p : H.Walk w₀ w₀),
      p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ H.edgeSet := by
  classical
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  obtain ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩ :=
    exists_cycle_from_two_regular H hreg w₀
  have hL_pos : 0 < L := by omega
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt h => by
    have := hf_inj k 0 hlt hL_pos (h.trans hf0.symm); omega
  have hf_surj : ∀ w : W, ∃ k < L, f k = w := by
    let S : Set W := {w | ∃ k < L, f k = w}
    have hS_closed : ∀ u v, u ∈ S → H.Adj u v → v ∈ S := by
      intro u v ⟨k, hk, hku⟩ huv; subst hku; exact hclosed k hk v huv
    intro w
    obtain ⟨walk⟩ := hconn w₀ w
    have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∈ S := by
      intro a b q; induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ _ ha hadj)
    exact hwalk walk ⟨0, hL_pos, hf0⟩
  obtain ⟨p0, hsup0, hedg0⟩ := walk_of_seq f hf_adj 0 L
  let p : H.Walk w₀ w₀ := p0.copy hf0 (by simpa using hL_eq)
  have hp_sup : p.support = (List.range (L + 1)).map f := by
    rw [SimpleGraph.Walk.support_copy, hsup0]; simp
  have hp_edg : p.edges = (List.range L).map (fun k => s(f k, f (k + 1))) := by
    rw [SimpleGraph.Walk.edges_copy, hedg0]; simp
  have hp_tail : p.support.tail = (List.range L).map (fun k => f (k + 1)) := by
    rw [hp_sup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]; rfl
  have hp_tail_nodup : p.support.tail.Nodup := by
    rw [hp_tail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb
    by_cases haL : a + 1 = L
    · by_cases hbL : b + 1 = L
      · omega
      · rw [haL, hL_eq] at hab; exact absurd hab.symm (hL_min (b + 1) (by omega) (by omega))
    · by_cases hbL : b + 1 = L
      · rw [hbL, hL_eq] at hab; exact absurd hab (hL_min (a + 1) (by omega) (by omega))
      · have := hf_inj (a + 1) (b + 1) (by omega) (by omega) hab; omega
  have hp_edg_nodup : p.edges.Nodup := by
    rw [hp_edg, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb; rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hf_inj a b ha hb h1
    · by_cases hb1 : b + 1 = L
      · rw [hb1, hL_eq, ← hf0] at h1
        have ha0 : a = 0 := hf_inj a 0 ha hL_pos h1
        rw [ha0, Nat.zero_add] at h2
        have := hf_inj 1 b (by omega) hb h2; omega
      · have hab1 : a = b + 1 := hf_inj a (b + 1) ha (by omega) h1
        by_cases ha1 : a + 1 = L
        · rw [ha1, hL_eq, ← hf0] at h2
          have hb0 : b = 0 := (hf_inj 0 b hL_pos hb h2).symm; omega
        · have := hf_inj (a + 1) b (by omega) hb h2; omega
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hlen : p.length = 0 := by rw [hnil]; rfl
    have hlen2 : p.length = L := by
      have := SimpleGraph.Walk.length_edges p
      rw [hp_edg, List.length_map, List.length_range] at this; exact this.symm
    omega
  have hp_cyc : p.IsCycle := ⟨⟨⟨hp_edg_nodup⟩, hp_ne_nil⟩, hp_tail_nodup⟩
  have hp_tail_sup : p.tail.support = p.support.tail :=
    p.support_tail_of_not_nil hp_cyc.not_nil
  have hp_ham : p.tail.IsHamiltonian := by
    intro v; rw [hp_tail_sup]
    obtain ⟨k, hk, hkv⟩ := hf_surj v
    have hmem : v ∈ p.support.tail := by
      rw [hp_tail, List.mem_map]
      by_cases hk0 : k = 0
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, ← hk0, hkv]
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, hkv]
    exact List.count_eq_one_of_mem hp_tail_nodup hmem
  refine ⟨w₀, p, ⟨hp_cyc, hp_ham⟩, fun e => ⟨fun he => p.edges_subset_edgeSet he, fun he => ?_⟩⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := H.mem_edgeSet.mp he
    obtain ⟨k, hk, rfl⟩ := hf_surj u
    rw [hp_edg, List.mem_map]
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]; have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h; omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨0, List.mem_range.mpr hL_pos, rfl⟩
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, Sym2.eq_swap]
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm; rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, Sym2.eq_swap]
      · exact ⟨k, List.mem_range.mpr hk, rfl⟩

private lemma mapLe_edges {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).edges = p.edges := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).edges = p.edges
  rw [SimpleGraph.Walk.edges_map]; simp

private lemma mapLe_support {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).support = p.support := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).support = p.support
  rw [SimpleGraph.Walk.support_map]; exact List.map_id p.support

private lemma walk_support_tail_map {W₁ W₂ : Type*} {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (f : P₁ →g P₂) {x y : W₁} (p : P₁.Walk x y) :
    (p.map f).tail.support = p.tail.support.map f := by
  cases p with
  | nil => rfl
  | cons _ q => simp [SimpleGraph.Walk.support_map]

private lemma mapLe_isHamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    {H P : SimpleGraph W} (hle : H ≤ P) {x : W} {p : H.Walk x x}
    (hp : p.IsHamiltonianCycle) : (p.mapLe hle).IsHamiltonianCycle := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [mapLe_edges]; exact hp.1.1.1.edges_nodup
    · intro hnil; apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp [SimpleGraph.Walk.mapLe] at hnil
    · rw [mapLe_support]; exact hp.1.2
  · intro v
    change List.count v (p.map (SimpleGraph.Hom.ofLE hle)).tail.support = 1
    rw [walk_support_tail_map]; simpa using hp.2 v

lemma hasHamiltonDecomposition_of_two_factors {W : Type} [Fintype W] [DecidableEq W]
    (P H₁ H₂ : SimpleGraph W) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hcard : 3 ≤ Fintype.card W)
    (hle₁ : H₁ ≤ P) (hle₂ : H₂ ≤ P)
    (hdisj : ∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v))
    (hcov : ∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)
    (hreg₁ : H₁.IsRegularOfDegree 2) (hreg₂ : H₂.IsRegularOfDegree 2)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) :
    HasHamiltonDecomposition P := by
  obtain ⟨x, a, ha_ham, ha_edg⟩ := exists_ham_cycle_of_two_regular_connected H₁ hcard hreg₁ hconn₁
  obtain ⟨y, b, hb_ham, hb_edg⟩ := exists_ham_cycle_of_two_regular_connected H₂ hcard hreg₂ hconn₂
  refine ⟨x, y, a.mapLe hle₁, b.mapLe hle₂,
    mapLe_isHamiltonianCycle hle₁ ha_ham, mapLe_isHamiltonianCycle hle₂ hb_ham, ?_⟩
  intro e he
  rw [mapLe_edges, mapLe_edges, ha_edg, hb_edg]
  induction e using Sym2.ind with
  | _ u v =>
    have hp : P.Adj u v := P.mem_edgeSet.mp he
    simp only [SimpleGraph.mem_edgeSet]
    exact ⟨fun h1 h2 => hdisj u v ⟨h1, h2⟩, fun hnot2 => (hcov u v hp).resolve_right hnot2⟩

private lemma hasHamiltonDecomposition_of_iso {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (e : P₁ ≃g P₂) (h : HasHamiltonDecomposition P₁) : HasHamiltonDecomposition P₂ := by
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := h
  have map_ham : ∀ {z : W₁} (p : P₁.Walk z z), p.IsHamiltonianCycle → (p.map e.toHom).IsHamiltonianCycle := by
    intro z p hp
    refine ⟨⟨⟨⟨?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_map]
      exact hp.1.1.1.edges_nodup.map (Sym2.map.injective e.injective)
    · intro hnil; apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp at hnil
    · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hp.1.2.map e.injective
    · intro v
      rw [walk_support_tail_map]
      have hcount := hp.2 (e.symm v)
      rw [← hcount]
      have h_eq : v = e (e.symm v) := (e.apply_symm_apply v).symm
      conv_lhs => rw [h_eq]
      exact List.count_map_of_injective p.tail.support e e.injective (e.symm v)
  refine ⟨e x, e y, a.map e.toHom, b.map e.toHom, map_ham a ha, map_ham b hb, ?_⟩
  intro ed hed
  induction ed using Sym2.ind with
  | _ u v =>
    have hpre : s(e.symm u, e.symm v) ∈ P₁.edgeSet := by
      rw [SimpleGraph.mem_edgeSet] at hed ⊢
      exact e.symm.map_rel_iff.mpr (by simpa using hed)
    have hmem_iff : ∀ {z : W₁} (p : P₁.Walk z z),
        s(u, v) ∈ (p.map e.toHom).edges ↔ s(e.symm u, e.symm v) ∈ p.edges := by
      intro z p; rw [SimpleGraph.Walk.edges_map, List.mem_map]
      exact ⟨fun ⟨ed', hed', heq⟩ => by
               have hinj : Sym2.map e ed' = Sym2.map e s(e.symm u, e.symm v) := by simpa using heq
               rwa [← Sym2.map.injective e.injective hinj],
             fun hmem => ⟨s(e.symm u, e.symm v), hmem, by simp⟩⟩
    rw [hmem_iff a, hmem_iff b]; exact hab _ hpre

-- Converse: a Hamiltonian cycle induces a connected 2-regular subgraph
def walkGraph {W : Type*} {P : SimpleGraph W} {z : W} (p : P.Walk z z) : SimpleGraph W where
  Adj u v := s(u, v) ∈ p.edges
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ h => P.irrefl (p.adj_of_mem_edges h)⟩

private lemma walk_exists_concat {W : Type*} {P : SimpleGraph W} :
    ∀ {a b : W} (q : P.Walk a b), ¬ q.Nil → ∃ (v : W) (q' : P.Walk a v) (h : P.Adj v b),
      q = q'.concat h := by
  intro a b q hne
  induction q with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hne
  | @cons u v w huv r ih =>
    cases r with
    | nil => exact ⟨u, SimpleGraph.Walk.nil, huv, rfl⟩
    | @cons _ v' _ hv' r' =>
      obtain ⟨t, q', ht, heq⟩ := ih (by intro h; cases h)
      refine ⟨t, SimpleGraph.Walk.cons huv q', ht, ?_⟩
      rw [heq]; rfl

private lemma walk_mem_support_of_mem_edges {W : Type*} {P : SimpleGraph W}
    {a b u v : W} (q : P.Walk a b) (he : s(u, v) ∈ q.edges) :
    u ∈ q.support ∧ v ∈ q.support := by
  induction q with
  | nil => simp at he
  | @cons x y z hxy r ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he
    rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hr
    · exact ⟨by simp, by simp [SimpleGraph.Walk.start_mem_support]⟩
    · exact ⟨by simp [SimpleGraph.Walk.start_mem_support], by simp⟩
    · obtain ⟨hu, hv⟩ := ih hr
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma walk_not_mem_edges_of_not_mem_support {W : Type*} {P : SimpleGraph W}
    {a b w z : W} (q : P.Walk a b) (hw : w ∉ q.support) : s(w, z) ∉ q.edges :=
  fun h => hw (walk_mem_support_of_mem_edges q h).1

private lemma walk_nil_of_closed_nodup {W : Type*} {P : SimpleGraph W} {a : W}
    (q : P.Walk a a) (hnd : q.support.Nodup) : q = SimpleGraph.Walk.nil := by
  cases q with
  | nil => rfl
  | cons h r =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact absurd r.end_mem_support hnd.1

private lemma walk_reachable_in_walkGraph {W : Type*} {P : SimpleGraph W} {z : W}
    (p : P.Walk z z) :
    ∀ {a b : W} (q : P.Walk a b), (∀ e ∈ q.edges, e ∈ p.edges) →
      (walkGraph p).Reachable a b := by
  intro a b q hsub
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv r ih =>
    have hadj : (walkGraph p).Adj u v := hsub s(u, v) (by simp)
    exact hadj.reachable.trans (ih fun e he => hsub e (by simp [he]))

lemma walkGraph_connected_of_ham {W : Type*} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} {z : W} (p : P.Walk z z) (hp : p.IsHamiltonianCycle) :
    (walkGraph p).Connected := by
  have : Nonempty W := ⟨z⟩
  refine ⟨fun u v => ?_⟩
  have reach_z : ∀ w : W, (walkGraph p).Reachable z w := by
    intro w
    have hcnt : List.count w p.tail.support = 1 := hp.2 w
    have hw_tail : w ∈ p.tail.support := List.count_pos_iff.mp (by omega)
    have hw : w ∈ p.support :=
      p.cons_support_tail hp.1.not_nil ▸ List.mem_cons_of_mem _ hw_tail
    have hsub : ∀ e ∈ (p.takeUntil w hw).edges, e ∈ p.edges := by
      intro e he
      have hspec := p.take_spec hw
      rw [← hspec, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    exact walk_reachable_in_walkGraph p (p.takeUntil w hw) hsub
  exact (reach_z u).symm.trans (reach_z v)

lemma walkGraph_regular_of_ham {W : Type*} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} {z : W} (p : P.Walk z z) [DecidableRel (walkGraph p).Adj]
    (hcard : 3 ≤ Fintype.card W) (hp : p.IsHamiltonianCycle) :
    (walkGraph p).IsRegularOfDegree 2 := by
  classical
  have hlen_tail : p.support.tail.length = Fintype.card W := by
    have hts : p.tail.support = p.support.tail :=
      p.support_tail_of_not_nil hp.1.not_nil
    rw [← hts]
    have hperm : p.tail.support.Nodup := by rw [hts]; exact hp.1.2
    have hall : ∀ w : W, w ∈ p.tail.support := fun w =>
      List.count_pos_iff.mp (by have := hp.2 w; omega)
    have hset : p.tail.support.toFinset = Finset.univ := by
      ext w; simp [hall w]
    rw [← List.toFinset_card_of_nodup hperm, hset, Finset.card_univ]
  intro w
  rw [← (walkGraph p).card_neighborFinset_eq_degree]
  by_cases hwz : w = z
  · subst hwz
    cases p with
    | nil => exact absurd rfl hp.1.1.2
    | @cons _ u _ hzu q₁ =>
      have hq₁_ne : ¬ q₁.Nil := fun h => hzu.ne h.eq.symm
      obtain ⟨v, q₂, hvz, rfl⟩ := walk_exists_concat q₁ hq₁_ne
      have hnd : (q₂.support ++ [w]).Nodup := by
        simpa [SimpleGraph.Walk.support_concat] using hp.1.2
      have hw_not_q2 : w ∉ q₂.support := by
        rw [List.nodup_append] at hnd
        intro h; exact hnd.2.2 w h w (by simp) rfl
      have huv : u ≠ v := by
        intro h; subst h
        have hq2_nd : q₂.support.Nodup := (List.nodup_append.mp hnd).1
        have hq2_nil := walk_nil_of_closed_nodup q₂ hq2_nd
        subst hq2_nil
        simp [SimpleGraph.Walk.support_concat] at hlen_tail
        omega
      have hnb : (walkGraph (SimpleGraph.Walk.cons hzu (q₂.concat hvz))).neighborFinset w = {u, v} := by
        ext t
        rw [(walkGraph _).mem_neighborFinset]
        simp only [walkGraph, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
          List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | hq | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inl rfl
            · exact absurd h1 hzu.ne
          · exact absurd hq (walk_not_mem_edges_of_not_mem_support q₂ hw_not_q2)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd h1 hvz.ne'
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
      rw [hnb, Finset.card_pair huv]
  · have hcnt : List.count w p.tail.support = 1 := hp.2 w
    have hw_tail : w ∈ p.tail.support := List.count_pos_iff.mp (by omega)
    have hw : w ∈ p.support :=
      p.cons_support_tail hp.1.not_nil ▸ List.mem_cons_of_mem _ hw_tail
    have hq₁_ne : ¬ (p.takeUntil w hw).Nil := fun h => hwz h.eq.symm
    have hq₂_ne : ¬ (p.dropUntil w hw).Nil := fun h => hwz h.eq
    obtain ⟨u, r₁, huw, hr₁⟩ := walk_exists_concat (p.takeUntil w hw) hq₁_ne
    have hspec : (r₁.concat huw).append (p.dropUntil w hw) = p := by
      rw [← hr₁]; exact p.take_spec hw
    generalize hq₂_def : p.dropUntil w hw = q₂ at hspec hq₂_ne
    cases q₂ with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hq₂_ne
    | @cons _ v _ hwv r₂ =>
      have hp_eq : p = (r₁.concat huw).append (SimpleGraph.Walk.cons hwv r₂) := hspec.symm
      have hsup_eq : p.support = r₁.support ++ w :: r₂.support := by
        rw [hp_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat]
        simp
      have hr1_cons : r₁.support = z :: r₁.support.tail := by
        cases r₁ <;> rfl
      have htail_eq : p.support.tail = r₁.support.tail ++ w :: r₂.support := by
        rw [hsup_eq, hr1_cons]; simp
      have hnd : (r₁.support.tail ++ w :: r₂.support).Nodup := by
        rw [← htail_eq]; exact hp.1.2
      have hnd_parts := List.nodup_append.mp hnd
      have hw_not_r1_tail : w ∉ r₁.support.tail := fun h =>
        hnd_parts.2.2 w h w (by simp) rfl
      have hw_not_r1 : w ∉ r₁.support := by
        rw [hr1_cons, List.mem_cons]; rintro (rfl | h)
        · exact hwz rfl
        · exact hw_not_r1_tail h
      have hw_not_r2 : w ∉ r₂.support := (List.nodup_cons.mp hnd_parts.2.1).1
      have huv : u ≠ v := by
        intro h; subst h
        by_cases huz : u = z
        · subst huz
          have hr1_nil : r₁ = SimpleGraph.Walk.nil := by
            cases r₁ with
            | nil => rfl
            | cons h' s =>
              have hmem1 : u ∈ (SimpleGraph.Walk.cons h' s).support.tail := s.end_mem_support
              have hmem2 : u ∈ r₂.support := r₂.start_mem_support
              exact absurd rfl (hnd_parts.2.2 u hmem1 u (List.mem_cons_of_mem _ hmem2))
          have hr2_nil : r₂ = SimpleGraph.Walk.nil :=
            walk_nil_of_closed_nodup r₂ (List.nodup_cons.mp hnd_parts.2.1).2
          rw [htail_eq, hr1_nil, hr2_nil] at hlen_tail
          simp at hlen_tail; omega
        · have hu_r1 : u ∈ r₁.support.tail := by
            have := r₁.end_mem_support
            rw [hr1_cons, List.mem_cons] at this
            exact this.resolve_left huz
          have hu_r2 : u ∈ r₂.support := r₂.start_mem_support
          exact hnd_parts.2.2 u hu_r1 u (List.mem_cons_of_mem _ hu_r2) rfl
      have hedg_eq : p.edges = r₁.edges ++ [s(u, w), s(w, v)] ++ r₂.edges := by
        rw [hp_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_concat,
          SimpleGraph.Walk.edges_cons]
        simp [List.append_assoc]
      have hnb : (walkGraph p).neighborFinset w = {u, v} := by
        ext t
        rw [(walkGraph p).mem_neighborFinset]
        simp only [walkGraph, hedg_eq, List.mem_append, List.mem_cons, List.mem_nil_iff,
          or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hr1 | h1 | h2) | hr2)
          · exact absurd hr1 (walk_not_mem_edges_of_not_mem_support r₁ hw_not_r1)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd h1 huw.ne'
            · exact Or.inl rfl
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inr rfl
            · exact absurd h1 hwv.ne
          · exact absurd hr2 (walk_not_mem_edges_of_not_mem_support r₂ hw_not_r2)
        · rintro (rfl | rfl)
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr rfl))
      rw [hnb, Finset.card_pair huv]

private lemma two_factors_of_hasHamiltonDecomposition {W : Type} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} (hcard : 3 ≤ Fintype.card W) (hdec : HasHamiltonDecomposition P) :
    ∃ (H₁ H₂ : SimpleGraph W),
      H₁ ≤ P ∧ H₂ ≤ P ∧
      (∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v)) ∧
      (∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v) ∧
      (letI := Classical.decRel H₁.Adj; H₁.IsRegularOfDegree 2) ∧
      (letI := Classical.decRel H₂.Adj; H₂.IsRegularOfDegree 2) ∧
      H₁.Connected ∧ H₂.Connected := by
  classical
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := hdec
  refine ⟨walkGraph a, walkGraph b,
    fun u v h => a.adj_of_mem_edges h, fun u v h => b.adj_of_mem_edges h,
    fun u v ⟨h1, h2⟩ => ((hab s(u, v) (a.edges_subset_edgeSet h1)).mp h1) h2,
    fun u v hp => by
      by_cases h1 : s(u, v) ∈ a.edges
      · exact Or.inl h1
      · right; by_contra h2; exact h1 ((hab s(u, v) hp).mpr h2),
    walkGraph_regular_of_ham a hcard ha, walkGraph_regular_of_ham b hcard hb,
    walkGraph_connected_of_ham a ha, walkGraph_connected_of_ham b hb⟩


end PrismCycle

-- Module Root

open SimpleGraph PrismGlue PrismLocal PrismCore PrismInterface PrismCycle
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

namespace PrismRoot

lemma deg_eq_degree {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) : deg G v = G.degree v := by
  unfold deg SimpleGraph.degree
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  congr 1
  ext u
  simp

lemma mono_subset {n : ℕ} (G₀ : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n)
    (h11 : u₁ ≠ v₁) (h22 : u₂ ≠ v₂) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    {x : Fin n × Fin 2} (a : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
    (h : s((u₁,0),(v₁,0)) ∈ a.edges ∧ s((u₁,1),(v₁,1)) ∈ a.edges ∧
      s((u₂,0),(v₂,0)) ∈ a.edges ∧ s((u₂,1),(v₂,1)) ∈ a.edges) :
    match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) ≤ walkGraph a := by
  intro p q hpq
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ p q).1 hpq
  rcases (match_cases x y).1 hxy with hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases hn with ⟨rfl,rfl⟩ <;> simp [walkGraph,oldPort,ports,Sym2.eq_swap] at h ⊢ <;> tauto

theorem monochrome_expansion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (G₀ : SimpleGraph (Fin n)) (hc₀ : 3 < n) (hcardV : 12 ≤ Fintype.card V)
    (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂)
    (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (x y : Fin n × Fin 2) (a : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
    (b : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk y y)
    (ha : a.IsHamiltonianCycle) (hb : b.IsHamiltonianCycle)
    (hab : ∀ ed ∈ (G₀ □ (⊤ : SimpleGraph (Fin 2))).edgeSet, ed ∈ a.edges ↔ ed ∉ b.edges)
    (hmono : (s((u₁,0),(v₁,0)) ∈ a.edges ∧ s((u₁,1),(v₁,1)) ∈ a.edges ∧
      s((u₂,0),(v₂,0)) ∈ a.edges ∧ s((u₂,1),(v₂,1)) ∈ a.edges) ∨
      (s((u₁,0),(v₁,0)) ∈ b.edges ∧ s((u₁,1),(v₁,1)) ∈ b.edges ∧
      s((u₂,0),(v₂,0)) ∈ b.edges ∧ s((u₂,1),(v₂,1)) ∈ b.edges)) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let P := G₀ □ (⊤ : SimpleGraph (Fin 2))
  let Q := G □ (⊤ : SimpleGraph (Fin 2))
  let i := oldPort u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23
  let j := oldEmb e
  let k := localEmb e i
  let H := walkGraph a
  let K := walkGraph b
  have hcard : 3 ≤ Fintype.card (Fin n × Fin 2) := by simp; omega
  have hcard' : 4 < Fintype.card (Fin n × Fin 2) := by simp; omega
  have hregH : ∀ v, deg H v = 2 := fun v => by rw [deg_eq_degree]; exact walkGraph_regular_of_ham a hcard ha v
  have hregK : ∀ v, deg K v = 2 := fun v => by rw [deg_eq_degree]; exact walkGraph_regular_of_ham b hcard hb v
  have hconnH : H.Connected := walkGraph_connected_of_ham a ha
  have hconnK : K.Connected := walkGraph_connected_of_ham b hb
  have hleH : H ≤ P := fun u v h => a.adj_of_mem_edges h
  have hleK : K ≤ P := fun u v h => b.adj_of_mem_edges h
  have hdisj : ∀ u v, ¬ (H.Adj u v ∧ K.Adj u v) := fun u v ⟨h1,h2⟩ => ((hab s(u,v) (a.edges_subset_edgeSet h1)).mp h1) h2
  have hcov : ∀ u v, P.Adj u v → H.Adj u v ∨ K.Adj u v := by
    intro u v h; by_cases h1 : s(u,v) ∈ a.edges
    · exact Or.inl h1
    · right; by_contra h2; exact h1 ((hab s(u,v) h).mpr h2)
  have hHK : H ⊔ K = P := by
    ext u v; exact ⟨fun h => h.elim (fun h => hleH h) (fun h => hleK h),hcov u v⟩
  have hlocal : oldBase.map i ≤ P := local_le_prism G₀ u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23 he₁ he₂
  have hsep := exterior_separate G₀ u₁ v₁ u₂ v₂ e he₁.ne he₂.ne h12 h13 h21 h23
  have hEq : (P \ oldBase.map i).map j ⊔ longBase.map k = Q :=
    new_graph_eq G₀ G u₁ v₁ u₂ v₂ e he₁.ne he₂.ne h12 h13 h21 h23 hadj hlocal
  have hident : ∀ (z : Fin 8), k (t z) = j (i z) := local_old e i
  have hinter : ∀ v z, j v = k z → ∃ w, i w = v := by
    intro v z hz
    obtain ⟨w,hw,hwi⟩ := (local_old_iff e i z v).1 hz.symm
    exact ⟨w,hwi⟩
  have hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w) := by
    intro w
    rcases cover_emb e w with h | ⟨z,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Fin.natAdd 8 z,(local_new e i z).trans h⟩
  have finish (R B : SimpleGraph (Fin n × Fin 2))
      (hr : ∀ v, deg R v = 2) (hb : ∀ v, deg B v = 2)
      (cr : R.Connected) (cb : B.Connected) (hRB : R ⊔ B = P)
      (hd : ∀ u v, ¬(R.Adj u v ∧ B.Adj u v)) (hm : match0.map i ≤ R) : HasHamiltonDecomposition Q := by
    obtain ⟨R',B',cr',cb',dr,db,hd',heq⟩ := mono_square_factors P R B i j k hcard' hr hb cr cb hRB hd hlocal hm hsep hident hinter hcover
    have hu : R' ⊔ B' = Q := heq.trans hEq
    letI : DecidableRel R'.Adj := Classical.decRel _
    letI : DecidableRel B'.Adj := Classical.decRel _
    have rr : R'.IsRegularOfDegree 2 := fun w => by rw [← deg_eq_degree]; exact dr w
    have rb : B'.IsRegularOfDegree 2 := fun w => by rw [← deg_eq_degree]; exact db w
    have hcardQ : 3 ≤ Fintype.card (V × Fin 2) := by simp; omega
    exact hasHamiltonDecomposition_of_two_factors Q R' B' hcardQ
      (by rw [← hu]; exact le_sup_left) (by rw [← hu]; exact le_sup_right) hd'
      (fun u v h => by rwa [← hu] at h) rr rb cr' cb'
  rcases hmono with ha'|hb'
  · exact finish H K hregH hregK hconnH hconnK hHK hdisj (mono_subset G₀ u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23 a ha')
  · exact finish K H hregK hregH hconnK hconnH ((sup_comm K H).trans hHK) (fun u v h => hdisj u v h.symm) (mono_subset G₀ u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23 b hb')

end PrismRoot

theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1.H2 := by
  intro V instF instD G instAdj hc hr hp hb hcard n G₀ instAdj₀ u₁ v₁ u₂ v₂ e hc₀ hr₀ hp₀ hb₀ h12 h13 h21 h23 he₁ he₂ hadj hex
  have hn : 3 < n := by simpa using hc₀.1
  obtain ⟨x,y,a,b,ha,hb,hab,hmono⟩ := hex
  exact PrismRoot.monochrome_expansion G G₀ hn hcard u₁ v₁ u₂ v₂ e h12 h13 h21 h23 he₁ he₂ hadj x y a b ha hb hab hmono

