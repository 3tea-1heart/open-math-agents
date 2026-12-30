import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R3

-- Credit: @dchaplinsky
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392830

/-!
The orbit argument in the parent reduction, using the number of ordered
agreeing pairs (including diagonal pairs) in place of a signed score.
Each cut-permutation preserves the partition into classes. Switching
at the root changes the score only on the root row and column.
Summing over all cards gives a common score since n ≥ 5. Non-isomorphism
then forces a second root outside its class, except at two central sizes.
-/

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}

def same (G : SimpleGraph V) (x y : V) := ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)
def opp (G : SimpleGraph V) (x y : V) := x ≠ y ∧
  ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z)
noncomputable def clan (G : SimpleGraph V) (x : V) := univ.filter fun y => same G x y ∨ opp G x y
noncomputable def pos (G : SimpleGraph V) (x : V) := univ.filter (same G x)
noncomputable def degreeS (G : SimpleGraph V) (x : V) := (pos G x).card
def cut (G H : SimpleGraph V) (e : V ≃ V) := ∃ b : V → Prop, ∀ i j, i ≠ j →
  (H.Adj (e i) (e j) ↔ if (b i ↔ b j) then G.Adj i j else ¬ G.Adj i j)
noncomputable def orbit (G H : SimpleGraph V) (v : V) := univ.filter fun y =>
  ∃ e : V ≃ V, e v = y ∧ cut G H e

theorem clan_iff : y ∈ clan G x ↔ same G x y ∨ opp G x y := by simp [clan]
theorem pos_iff : y ∈ pos G x ↔ same G x y := by simp [pos]
theorem orb_iff : y ∈ orbit G H x ↔ ∃ e : V ≃ V, e x = y ∧ cut G H e := by simp [orbit]
theorem eq_same (G : SimpleGraph V) (x : V) : same G x x := fun _ _ _ => Iff.rfl
theorem same_rev (h : same G x y) : same G y x := fun z hzy hzx => (h z hzx hzy).symm
theorem opp_rev (h : opp G x y) : opp G y x := by
  refine ⟨Ne.symm h.1, fun z hzy hzx => ?_⟩
  rw [h.2 z hzx hzy,not_not]
theorem clan_rev (h : y ∈ clan G x) : x ∈ clan G y := by
  rw [clan_iff] at *
  exact h.imp same_rev opp_rev

def linked (G : SimpleGraph V) (x y : V) (b : Prop) : Prop :=
  ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ (G.Adj y z ↔ b))

lemma belongs {b : Prop} (h : linked G x y b) : y ∈ clan G x := by
  apply clan_iff.mpr
  by_cases hb : b
  · exact Or.inl fun z i j => by simpa [hb] using h z i j
  by_cases e : x = y
  · subst y; exact Or.inl (eq_same G x)
  exact Or.inr ⟨e, fun z i j => by simpa [hb] using h z i j⟩
lemma linked_of (h : y ∈ clan G x) : ∃ b, linked G x y b := by
  rcases clan_iff.mp h with p|p
  · exact ⟨True, fun z i j => by simpa using p z i j⟩
  · exact ⟨False, fun z i j => by simpa using p.2 z i j⟩

lemma chain {b c : Prop} (e : x ≠ z) (h : linked G x y b) (g : linked G y z c) :
    linked G x z (b ↔ c) := by
  intro w hx hz
  by_cases hy : w = y
  · subst w
    have p := h z e.symm hz.symm
    have q := g x hx.symm e
    rw [G.adj_comm y x, G.adj_comm z x] at q
    rw [G.adj_comm y z] at p
    tauto
  · have p := h w hx hy
    have q := g w hy hz
    tauto

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


lemma clan_trans (h : y ∈ clan G x) (g : z ∈ clan G y) : z ∈ clan G x := by
  by_cases e : x = z
  · subst z; exact clan_iff.mpr (.inl (eq_same G x))
  obtain ⟨b,hb⟩ := linked_of h
  obtain ⟨c,hc⟩ := linked_of g
  exact belongs (chain e hb hc)

lemma same_trans (h : same G x y) (g : same G y z) : same G x z := by
  by_cases e : x = z
  · subst z; exact eq_same G x
  have p : linked G x y True := fun w i j => by simpa using h w i j
  have q : linked G y z True := fun w i j => by simpa using g w i j
  exact fun w i j => by simpa using chain e p q w i j

lemma opp_same (h : opp G x y) (g : opp G y z) : same G x z := by
  by_cases e : x = z
  · subst z; exact eq_same G x
  have p : linked G x y False := fun w i j => by simpa using h.2 w i j
  have q : linked G y z False := fun w i j => by simpa using g.2 w i j
  exact fun w i j => by simpa using chain e p q w i j

lemma pos_subset (G : SimpleGraph V) (x : V) : pos G x ⊆ clan G x :=
  fun _ h => clan_iff.mpr (.inl (pos_iff.mp h))

lemma same_degree (h : same G x y) : degreeS G x = degreeS G y := by
  unfold degreeS
  congr 1
  ext w
  rw [pos_iff, pos_iff]
  exact ⟨same_trans (same_rev h), same_trans h⟩

lemma incompatible (hn : 5 ≤ Fintype.card V) (h : opp G x y) (g : same G x y) : False := by
  have aux : ∃ z : V, z ≠ x ∧ z ≠ y := by
    by_contra! e
    have h1 : (univ : Finset V).card ≤ ({x,y}:Finset V).card := by
      apply card_le_card
      intro z _
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (e z)
    rw [card_univ] at h1
    have h2 := card_insert_le x ({y}:Finset V)
    rw [card_singleton] at h2
    omega
  obtain ⟨z,hx,hy⟩ := aux
  have hp := h.2 z hx hy
  have hq := g z hx hy
  tauto

lemma opp_degree (hn : 5 ≤ Fintype.card V) (h : opp G x y) :
    degreeS G y + degreeS G x = (clan G x).card := by
  have he : pos G y = clan G x \ pos G x := by
    ext w
    rw [pos_iff,mem_sdiff, pos_iff]
    constructor
    · intro g
      exact ⟨clan_trans (clan_iff.mpr (.inr h)) (clan_iff.mpr (.inl g)),
        fun p => incompatible hn h (same_trans p (same_rev g))⟩
    · rintro ⟨p,q⟩
      exact opp_same (opp_rev h) ((clan_iff.mp p).resolve_left q)
  unfold degreeS
  rw [he,card_sdiff_of_subset (pos_subset G x), Nat.sub_add_cancel (card_le_card (pos_subset G x))]

lemma other_side (hn : 5 ≤ Fintype.card V) (h : degreeS G x < (clan G x).card) :
    ∃ y ∈ clan G x, degreeS G y + degreeS G x = (clan G x).card := by
  have n : ¬ clan G x ⊆ pos G x := fun e => (not_le.mpr h) (card_le_card e)
  obtain ⟨y,hy,ny⟩ := not_subset.mp n
  exact ⟨y,hy,opp_degree hn ((clan_iff.mp hy).resolve_left (fun g => ny (pos_iff.mpr g)))⟩

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


variable {e f : V ≃ V}

lemma cut_alt : cut G H e ↔ ∃ b : V → Prop, ∀ i j, i ≠ j →
    (H.Adj (e i) (e j) ↔ (G.Adj i j ↔ (b i ↔ b j))) := by
  constructor <;> rintro ⟨b,h⟩ <;> refine ⟨b,fun i j hne => ?_⟩ <;>
    by_cases hb : b i ↔ b j <;> simpa [hb] using h i j hne

lemma cut_id (G : SimpleGraph V) : cut G G (Equiv.refl V) :=
  ⟨fun _ => True, fun _ _ _ => by simp⟩

lemma cut_symm (h : cut G H e) : cut H G e.symm := by
  obtain ⟨b,g⟩ := cut_alt.mp h
  apply cut_alt.mpr
  refine ⟨fun i => b (e.symm i), fun i j ne => ?_⟩
  have t := g (e.symm i) (e.symm j) (e.symm.injective.ne ne)
  rw [e.apply_symm_apply,e.apply_symm_apply] at t
  by_cases hb : b (e.symm i) ↔ b (e.symm j) <;> simp [hb] at t ⊢ <;> tauto

lemma cut_trans (h : cut G H e) (g : cut H K f) : cut G K (e.trans f) := by
  obtain ⟨b,p⟩ := cut_alt.mp h
  obtain ⟨c,q⟩ := cut_alt.mp g
  apply cut_alt.mpr
  refine ⟨fun i => b i ↔ c (e i), fun i j ne => ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply,q _ _ (e.injective.ne ne),p _ _ ne]
  by_cases a : b i <;> by_cases d : b j <;> by_cases r : c (e i) <;>
    by_cases s : c (e j) <;> simp [a,d,r,s]

lemma cut_iso (φ : G ≃g H) : cut G H φ.toEquiv := by
  refine ⟨fun _ => True,fun i j _ => ?_⟩
  rw [if_pos Iff.rfl]
  exact φ.map_rel_iff

lemma cut_switch (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    cut G (switch G x) (Equiv.refl V) := by
  refine ⟨fun i => i = x, fun i j ne => ?_⟩
  simp only [Equiv.refl_apply, sw147,ne,ne_eq,not_false_eq_true,true_and]
  by_cases hi : i = x
  · subst i; simp [ne, ne.symm]
  by_cases hj : j = x <;> simp [hi,hj,ne]

lemma orbit_map (K : SimpleGraph V) (v : V) (h : cut G H e) (x : V) :
    x ∈ orbit K G v ↔ e x ∈ orbit K H v := by
  rw [orb_iff, orb_iff]
  constructor
  · rintro ⟨r,p,g⟩
    exact ⟨r.trans e, by simp [p], cut_trans g h⟩
  · rintro ⟨r,p,g⟩
    exact ⟨r.trans e.symm, by simp [p], cut_trans g (cut_symm h)⟩

lemma clan_forward (h : cut G H e) (g : y ∈ clan G x) : e y ∈ clan H (e x) := by
  obtain ⟨b,p⟩ := cut_alt.mp h
  obtain ⟨a,q⟩ := linked_of g
  apply belongs (b := a ↔ (b x ↔ b y))
  intro z hx hy
  obtain ⟨w,rfl⟩ := e.surjective z
  have i : w ≠ x := fun t => hx (congrArg e t)
  have j : w ≠ y := fun t => hy (congrArg e t)
  rw [p _ _ i.symm,p _ _ j.symm,q w i j]
  by_cases r : b x <;> by_cases s : b y <;> by_cases t : b w <;>
    by_cases u : a <;> simp [r,s,t,u]

lemma clan_map (h : cut G H e) (x y : V) : y ∈ clan G x ↔ e y ∈ clan H (e x) :=
  ⟨clan_forward h, fun g => by simpa using clan_forward (cut_symm h) g⟩

lemma clan_card (h : cut G H e) (x : V) : (clan G x).card = (clan H (e x)).card :=
  card_equiv e (clan_map h x)

lemma orbit_clan_card (h : y ∈ orbit G H x) : (clan H y).card = (clan G x).card := by
  obtain ⟨e,rfl,g⟩ := orb_iff.mp h
  exact (clan_card g x).symm

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


lemma swap_formula {a : Prop} (p : linked G x y a) (i j : V) :
    G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔
      (G.Adj i j ↔ ((if i = x ∨ i = y then a else True) ↔
        (if j = x ∨ j = y then a else True))) := by
  by_cases ix : i = x
  · subst i
    by_cases jx : j = x
    · subst j; simp
    by_cases jy : j = y
    · subst j; simp [G.adj_comm]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne jx jy,p j jx jy]
    by_cases q : a <;> simp [q,jx,jy]
  by_cases iy : i = y
  · subst i
    by_cases jx : j = x
    · subst j; simp [G.adj_comm]
    by_cases jy : j = y
    · subst j; simp
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne jx jy,p j jx jy]
    simp [jx,jy]
  rw [Equiv.swap_apply_of_ne_of_ne ix iy]
  by_cases jx : j = x
  · subst j
    rw [Equiv.swap_apply_left,G.adj_comm i y,G.adj_comm i x,p i ix iy]
    by_cases q : a <;> simp [q,ix,iy]
  by_cases jy : j = y
  · subst j
    rw [Equiv.swap_apply_right,G.adj_comm i x,G.adj_comm i y,p i ix iy]
    simp [ix,iy]
  rw [Equiv.swap_apply_of_ne_of_ne jx jy]
  simp [ix,iy,jx,jy]

lemma clan_in_orbit (h : x ∈ orbit K G z) : clan G x ⊆ orbit K G z := by
  intro y hy
  obtain ⟨a,p⟩ := linked_of hy
  have c : cut G G (Equiv.swap x y) := cut_alt.mpr
    ⟨fun i => if i = x ∨ i = y then a else True, fun i j _ => swap_formula p i j⟩
  simpa using (orbit_map K z c x).mp h

lemma twin_swap (h : same G x y) : ∃ φ : G ≃g G, φ x = y := by
  have p : linked G x y True := fun w i j => by simpa using h w i j
  have r : ∀ i j, G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔ G.Adj i j :=
    fun i j => by simpa using swap_formula p i j
  exact ⟨⟨Equiv.swap x y, fun {i j} => r i j⟩, Equiv.swap_apply_left x y⟩

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


variable [DecidableRel G.Adj]

lemma clan_sw (G : SimpleGraph V) [DecidableRel G.Adj] (x i : V) :
    clan (switch G x) i = clan G i := by
  ext j
  exact (clan_map (cut_switch G x) i j).symm

lemma preserved {i j : V} (hi : i ≠ x) (hj : j ≠ x) :
    same (switch G x) i j ↔ same G i j := by
  unfold same
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hwi
  apply forall_congr'
  intro hwj
  by_cases e : w = x <;> simp [sw147,hi,hj,e,hwi.symm,hwj.symm] <;> tauto

lemma flips (h : y ≠ x) : same (switch G x) x y ↔ opp G x y := by
  unfold opp same
  rw [and_iff_right h.symm]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hx
  apply forall_congr'
  intro hy
  simp [sw147,h,hx,hx.symm,hy.symm]
  tauto

lemma new_root (hn : 5 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    degreeS (switch G x) x + degreeS G x = (clan G x).card + 1 := by
  have e : pos (switch G x) x = insert x (clan G x \ pos G x) := by
    ext y
    rw [pos_iff,mem_insert,mem_sdiff,clan_iff,pos_iff]
    by_cases h : y = x
    · subst y; simp [eq_same]
    rw [flips h]
    exact ⟨fun o => .inr ⟨.inr o, incompatible hn o⟩,
      fun q => let p := q.resolve_left h; p.1.resolve_left p.2⟩
  have nx : x ∉ clan G x \ pos G x := fun h => (mem_sdiff.mp h).2 (pos_iff.mpr (eq_same G x))
  unfold degreeS
  rw [e,card_insert_of_notMem nx,card_sdiff_of_subset (pos_subset G x)]
  have := card_le_card (pos_subset G x)
  omega

lemma away (h : y ∉ clan G x) : degreeS (switch G x) y = degreeS G y := by
  have ne : y ≠ x := by
    rintro rfl
    exact h (clan_iff.mpr (.inl (eq_same G y)))
  unfold degreeS
  congr 1
  ext i
  by_cases e : i = x
  · subst i
    have r : x ∉ clan G y := fun g => h (clan_rev g)
    have s : x ∉ clan (switch G x) y := by rw [clan_sw]; exact r
    exact iff_of_false (fun w => s (pos_subset _ _ w)) (fun w => r (pos_subset _ _ w))
  rw [pos_iff,pos_iff,preserved ne e]

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


noncomputable def score (G : SimpleGraph V) (O : Finset V) : ℤ :=
  ∑ i ∈ O, (degreeS G i : ℤ)

noncomputable def mark (G : SimpleGraph V) (i j : V) : ℤ :=
  if same G i j then 1 else 0

lemma mark_symm (G : SimpleGraph V) (i j : V) : mark G i j = mark G j i := by
  unfold mark
  rw [show same G i j ↔ same G j i from ⟨same_rev,same_rev⟩]

lemma row {O : Finset V} (h : clan G x ⊆ O) :
    ∑ j ∈ O, mark G x j = (degreeS G x : ℤ) := by
  have he : O.filter (same G x) = pos G x := by
    ext i
    rw [mem_filter,pos_iff]
    exact ⟨And.right, fun u => ⟨h (clan_iff.mpr (.inl u)),u⟩⟩
  unfold mark degreeS
  rw [← sum_filter, he]
  simp

variable [DecidableRel G.Adj]

lemma row_delta {O : Finset V} (hc : ∀ i ∈ O, clan G i ⊆ O) (hx : x ∈ O) (i : V) (hi : i ∈ O) :
    (degreeS (switch G x) i : ℤ) - degreeS G i =
      (if i = x then (degreeS (switch G x) x : ℤ) - degreeS G x else 0) +
        (mark (switch G x) x i - mark G x i) := by
  by_cases e : i = x
  · subst i
    simp [mark,eq_same]
  rw [if_neg e,zero_add,mark_symm _ x i, mark_symm G x i]
  have hc' : clan (switch G x) i ⊆ O := by rw [clan_sw]; exact hc i hi
  rw [← row hc', ← row (hc i hi), ← sum_sub_distrib]
  apply sum_eq_single_of_mem x hx
  intro j _ h
  simp [mark,preserved e h]

lemma delta (hn : 5 ≤ Fintype.card V) (O : Finset V)
    (hc : ∀ i ∈ O, clan G i ⊆ O) (t : ℕ) (ht : ∀ i ∈ O, (clan G i).card = t)
    (x : V) : score (switch G x) O =
      score G O + if x ∈ O then 2*((t : ℤ)+1-2*degreeS G x) else 0 := by
  by_cases hx : x ∈ O
  · rw [if_pos hx, add_comm, ← sub_eq_iff_eq_add]
    unfold score
    rw [← sum_sub_distrib,sum_congr rfl (row_delta hc hx),sum_add_distrib,
      sum_ite_eq',if_pos hx,sum_sub_distrib]
    have hc' : clan (switch G x) x ⊆ O := by rw [clan_sw]; exact hc x hx
    rw [row hc',row (hc x hx)]
    have e := new_root hn G x
    rw [ht x hx] at e
    omega
  · rw [if_neg hx, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [away (show i ∉ clan G x from fun p => hx (hc i hi (clan_rev p)))]

lemma total (hn : 5 ≤ Fintype.card V) (K G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ x : V, score (switch G x) (orbit K G v) =
      ((Fintype.card V : ℤ)-4)*score G (orbit K G v) +
      2*((orbit K G v).card : ℤ)*((clan K v).card+1) := by
  let O := orbit K G v
  have h (i) (hi : i ∈ O) := clan_in_orbit hi
  have ht (i) (hi : i ∈ O) := orbit_clan_card hi
  rw [sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => delta hn O h _ ht x)]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_mem,univ_inter,
    ← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  unfold score
  dsimp only [O]
  ring

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


lemma iso_degree (φ : G ≃g H) (x : V) : degreeS G x = degreeS H (φ x) := by
  apply card_equiv φ.toEquiv
  intro y
  change y ∈ pos G x ↔ φ y ∈ pos H (φ x)
  rw [pos_iff,pos_iff]
  constructor
  · intro h z hx hy
    obtain ⟨w,rfl⟩ := φ.surjective z
    rw [φ.map_rel_iff,φ.map_rel_iff]
    exact h w (fun e => hx (congrArg φ e)) (fun e => hy (congrArg φ e))
  · intro h w hx hy
    have p := h (φ w) (φ.injective.ne hx) (φ.injective.ne hy)
    rwa [φ.map_rel_iff,φ.map_rel_iff] at p

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma pull_card (φ : switch G x ≃g switch H y) : cut G H φ.toEquiv :=
  cut_trans (cut_trans (cut_switch G x) (cut_iso φ)) (cut_symm (cut_switch H y))

lemma score_iso (v : V) (φ : switch G x ≃g switch H y) :
    score (switch G x) (orbit G G v) = score (switch H y) (orbit G H v) := by
  unfold score
  exact sum_equiv φ.toEquiv (orbit_map G v (pull_card φ))
    (fun i _ => congrArg Nat.cast (iso_degree φ i))

lemma score_deck (hn : 5 ≤ Fintype.card V) (v : V) (σ : V ≃ V)
    (deck : ∀ x, Nonempty (switch G x ≃g switch H (σ x))) :
    score G (orbit G G v) = score H (orbit G H v) := by
  have a : ∑ x : V, score (switch G x) (orbit G G v) =
      ∑ y : V, score (switch H y) (orbit G H v) := by
    apply sum_equiv σ (fun i => by simp)
    intro i _
    obtain ⟨φ⟩ := deck i
    exact score_iso v φ
  obtain ⟨φ⟩ := deck v
  have eq : (orbit G G v).card = (orbit G H v).card :=
    card_equiv φ.toEquiv (orbit_map G v (pull_card φ))
  rw [total hn,total hn,eq] at a
  exact mul_left_cancel₀ (by omega : (Fintype.card V : ℤ)-4 ≠ 0) (add_right_cancel a)

lemma delta_orb (hn : 5 ≤ Fintype.card V) (K G : SimpleGraph V)
    [DecidableRel G.Adj] (v x : V) :
    score (switch G x) (orbit K G v) = score G (orbit K G v) +
      if x ∈ orbit K G v then 2*(((clan K v).card : ℤ)+1-2*degreeS G x) else 0 :=
  delta hn _ (fun _ h => clan_in_orbit h) _ (fun _ h => orbit_clan_card h) x

lemma forced (hn : 5 ≤ Fintype.card V) {v : V}
    (hs : score G (orbit G G v) = score H (orbit G H v))
    (hx : x ∈ orbit G G v)
    (h : 2*degreeS G x ≠ (clan G v).card + 1) (φ : switch G x ≃g switch H y) :
    y ∈ orbit G H v ∧ degreeS H y = degreeS G x := by
  have r := score_iso v φ
  rw [delta_orb hn,delta_orb hn,if_pos hx,hs] at r
  by_cases hy : y ∈ orbit G H v
  · rw [if_pos hy] at r
    exact ⟨hy,by omega⟩
  · rw [if_neg hy] at r
    omega

end SwitchSizes

namespace SwitchSizes

/-- The two complement rules force every strict majority size. Representatives
of different such sizes have disjoint sets, each of cardinality `t`. -/
theorem majority {V : Type} [Fintype V] [DecidableEq V]
    (O : Finset V) (C : V → Finset V) (d : V → ℕ) (t : ℕ) (hn : O.Nonempty)
    (hc : ∀ x ∈ O, C x ⊆ O ∧ (C x).card = t)
    (hd : ∀ x ∈ O, 1 ≤ d x ∧ d x ≤ t)
    (side : ∀ x ∈ O, d x < t → ∃ y ∈ O, d y + d x = t)
    (overlap : ∀ x ∈ O, ∀ y ∈ O, ∀ z, z ∈ C x → z ∈ C y →
      d x = d y ∨ d x + d y = t)
    (jump : ∀ x ∈ O, 2*d x ≠ t+1 → 2*d x ≠ t+2 → ∃ y ∈ O, d y + d x = t+1) :
    t * ((t+1)/2) ≤ O.card ∧ ∀ k ∈ Finset.Ioc (t/2) t, ∃ y ∈ O, d y = k := by
  obtain ⟨u, hu, hmax⟩ := O.exists_max_image d hn
  -- A maximum short of t has a small complement, whose jump exceeds that maximum.
  have top : d u = t := by
    apply (hd u hu).2.eq_of_not_lt
    intro h
    obtain ⟨v, hv, hvu⟩ := side u hu h
    have hvle := hmax v hv
    obtain ⟨w, hw, hwv⟩ := jump v hv (by omega) (by omega)
    have hwle := hmax w hw
    omega
  -- Starting from t, jump then take the ordinary complement to drop one level.
  have down (n : ℕ) : n < (t+1)/2 → ∃ x ∈ O, d x + n = t := by
    induction n with
    | zero => exact fun _ => ⟨u, hu, top⟩
    | succ n ih =>
      intro hn'
      obtain ⟨x, hx, hx'⟩ := ih (by omega)
      obtain ⟨y, hy, hy'⟩ := jump x hx (by omega) (by omega)
      obtain ⟨z, hz, hz'⟩ := side y hy (by omega)
      exact ⟨z, hz, by omega⟩
  let I := Finset.Ioc (t/2) t
  have levels (k : ℕ) (hk : k ∈ I) : ∃ y ∈ O, d y = k := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hk
    obtain ⟨x, hx, hx'⟩ := down (t-k) (by omega)
    exact ⟨x, hx, by omega⟩
  refine ⟨?_, levels⟩
  let f (k : ℕ) := if h : k ∈ I then (levels k h).choose else u
  have hf (k : ℕ) (hk : k ∈ I) : f k ∈ O ∧ d (f k) = k := by
    dsimp only [f]
    rw [dif_pos hk]
    exact (levels k hk).choose_spec
  have sep : (I : Set ℕ).PairwiseDisjoint (fun k => C (f k)) := by
    intro i hi j hj hne
    have hi' := (Finset.mem_Ioc.mp (show i ∈ I from hi)).1
    have hj' := (Finset.mem_Ioc.mp (show j ∈ I from hj)).1
    obtain ⟨hfi, di⟩ := hf i hi
    obtain ⟨hfj, dj⟩ := hf j hj
    refine Finset.disjoint_left.mpr ?_
    intro z hzi hzj
    have h := overlap _ hfi _ hfj z hzi hzj
    omega
  have size : I.card = (t+1)/2 := by
    dsimp only [I]
    rw [Nat.card_Ioc]
    omega
  have inside : (I.biUnion fun k => C (f k)) ⊆ O := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz
    exact (hc _ (hf k hk).1).1 hzk
  calc
    t * ((t+1)/2) = I.card * t := by rw [size, Nat.mul_comm]
    _ = ∑ k ∈ I, (C (f k)).card := by
      symm
      exact Finset.sum_const_nat fun k hk => (hc _ (hf k hk).1).2
    _ = (I.biUnion fun k => C (f k)).card := (Finset.card_biUnion sep).symm
    _ ≤ O.card := Finset.card_le_card inside

end SwitchSizes

namespace SwitchSizes
open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H K : SimpleGraph V}
variable {x y z u : V}


variable [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma jump (hn : 5 ≤ Fintype.card V) {v : V}
    (hs : score G (orbit G G v) = score H (orbit G H v))
    (neq : ¬Nonempty (G ≃g H)) (hx : x ∈ orbit G G v)
    (h : 2*degreeS G x ≠ (clan G v).card + 1)
    (h' : 2*degreeS G x ≠ (clan G v).card + 2)
    (φ : switch G x ≃g switch H y) :
    ∃ z ∈ orbit G G v, degreeS G z + degreeS G x = (clan G v).card + 1 := by
  obtain ⟨hy,d⟩ := forced hn hs hx h φ
  let z := φ.symm y
  have p : φ z = y := φ.apply_symm_apply y
  have hz : z ∈ orbit G G v := by
    apply (orbit_map G v (pull_card φ) z).mpr
    change φ z ∈ orbit G H v
    rwa [p]
  have hz' : ¬same (switch G x) x z := by
    intro bad
    obtain ⟨ψ,g⟩ := twin_swap bad
    apply neq
    apply un147 (a := x) (b := y) (ψ.trans φ)
    change φ (ψ x) = y
    rwa [g]
  have dx := new_root hn G x
  have dy := new_root hn H y
  have dz := iso_degree φ z
  rw [p] at dz
  rw [orbit_clan_card hx] at dx
  rw [orbit_clan_card hy,d,← dz] at dy
  have out : z ∉ clan G x := by
    intro f
    rw [← clan_sw G x x] at f
    have m := opp_degree hn ((clan_iff.mp f).resolve_left hz')
    rw [clan_sw,orbit_clan_card hx] at m
    omega
  exact ⟨z,hz, by rwa [away out] at dy⟩

theorem complete : H1 := by
  intro V fV dV G H rG rH hn deck neq P C d S v t0
  obtain ⟨σ,hd⟩ := deck
  let O := orbit G G v
  let t := (clan G v).card
  have fil (p : V → Prop) (a b : DecidablePred p) :
      @Finset.filter V p a univ = @Finset.filter V p b univ := by
    rw [Subsingleton.elim a b]
  have ha : C = clan G := by
    funext i
    exact fil (fun j => same G i j ∨ opp G i j) _ _
  have hb : d = degreeS G := by rfl
  have hc0 : S = orbit G G := by
    funext i
    exact fil (fun j => ∃ e : V ≃ V, e i = j ∧ cut G G e) _ _
  unfold t0
  rw [ha,hb,hc0]
  change t * ((t+1)/2) ≤ (O.filter (fun y => (clan G y).card = t)).card ∧
    ∀ k ∈ Ioc (t/2) t, ∃ y ∈ O, (clan G y).card = t ∧ degreeS G y = k
  have self : v ∈ O := orb_iff.mpr ⟨Equiv.refl V,rfl,cut_id G⟩
  have hc (i) (h : i ∈ O) : clan G i ⊆ O ∧ (clan G i).card = t :=
    ⟨clan_in_orbit h,orbit_clan_card h⟩
  have hdg (i) (h : i ∈ O) : 1 ≤ degreeS G i ∧ degreeS G i ≤ t := by
    refine ⟨card_pos.mpr ⟨i,pos_iff.mpr (eq_same G i)⟩,?_⟩
    rw [← (hc i h).2]
    exact card_le_card (pos_subset G i)
  have side (i) (h : i ∈ O) (g : degreeS G i < t) :
      ∃ y ∈ O, degreeS G y + degreeS G i = t := by
    rw [← (hc i h).2] at g ⊢
    obtain ⟨j,hj,d⟩ := other_side hn g
    exact ⟨j,(hc i h).1 hj,d⟩
  have shared (i) (h : i ∈ O) (j) (_ : j ∈ O) (u : V) (a : u ∈ clan G i) (b : u ∈ clan G j) :
      degreeS G i = degreeS G j ∨ degreeS G i + degreeS G j = t := by
    rcases clan_iff.mp (clan_trans a (clan_rev b)) with g|g
    · exact .inl (same_degree g)
    exact .inr (by rw [Nat.add_comm,opp_degree hn g,(hc i h).2])
  have hs := score_deck hn v σ hd
  have jumps (i) (hi : i ∈ O) (h1 : 2*degreeS G i ≠ t+1) (h2 : 2*degreeS G i ≠ t+2) :
      ∃ y ∈ O, degreeS G y + degreeS G i = t+1 := by
    obtain ⟨φ⟩ := hd i
    exact jump hn hs neq hi h1 h2 φ
  obtain ⟨hsize,levels⟩ :=
    majority O (clan G) (degreeS G) t ⟨v,self⟩ hc hdg side shared jumps
  rw [filter_true_of_mem (fun i hi => (hc i hi).2)]
  refine ⟨hsize, fun k hk => ?_⟩
  obtain ⟨y,hy,d⟩ := levels k hk
  exact ⟨y,hy,(hc y hy).2,d⟩

end SwitchSizes

theorem OMA.solution : OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R3.H1 :=
  SwitchSizes.complete
