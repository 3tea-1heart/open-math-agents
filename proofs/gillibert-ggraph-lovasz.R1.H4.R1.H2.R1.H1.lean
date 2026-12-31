import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1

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
/-! # Picking compatible linear constraints

The starting point is Chen, Folz and Shan, A Proof of Chvátal's Toughness
Conjecture (arXiv:2612.22466v1), Lemma 3.6. We replace forests with
common nullspaces. The induction minimizes the dimension left by the
currently unblocked constraints. This allows one exchange to add a new
constraint without specifying a fundamental circuit. -/

namespace Gillibert.General.Conflict
open Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {E V : Type} [AddCommGroup V] [Module Bit V]
    (κ : E → Space V) (R : E → E → Prop)

def flat (F : Finset E) : Space V := ⨅ e ∈ F, κ e
def Free (F : Finset E) : Prop := ∀ e ∈ F, ∀ f ∈ F, e ≠ f → R e f
def Avoid (F Y : Finset E) : Prop := ∀ e ∈ F, ∀ y ∈ Y, R e y
def Good (W : Space V) (Y F : Finset E) : Prop :=
  flat κ F = W ∧ Free R F ∧ Avoid R F Y

theorem flat_union (A B : Finset E) :
    flat κ (A ∪ B) = flat κ A ⊓ flat κ B := by
  ext x
  simp only [flat,Submodule.mem_iInf,Submodule.mem_inf,mem_union]
  grind

theorem flat_insert (a : E) (A : Finset E) :
    flat κ (insert a A) = κ a ⊓ flat κ A := by
  ext x
  simp only [flat,Submodule.mem_iInf,Submodule.mem_inf,mem_insert]
  grind

theorem flat_le {F : Finset E} {e : E} (he : e ∈ F) : flat κ F ≤ κ e :=
  iInf₂_le e he

theorem avoid_union {A B Y : Finset E} :
    Avoid R (A ∪ B) Y ↔ Avoid R A Y ∧ Avoid R B Y := by
  unfold Avoid
  simp only [mem_union]
  grind

theorem free_union {A B : Finset E} (sym : ∀ a b, R a b → R b a)
    (ha : Free R A) (hb : Free R B) (ok : Avoid R A B) : Free R (A ∪ B) := by
  unfold Free at *
  unfold Avoid at ok
  simp only [mem_union]
  grind

theorem free_insert {A : Finset E} {a : E} (sym : ∀ a b, R a b → R b a)
    (ha : Free R A) (ok : ∀ b ∈ A, R a b) : Free R (insert a A) := by
  unfold Free at *
  simp only [mem_insert]
  grind

variable [Finite V]

theorem smaller {A B : Space V} (h : ¬ A ≤ B) :
    finrank Bit (↥(B ⊓ A)) < finrank Bit A := by
  by_contra! hle
  have eq := Submodule.eq_of_le_of_finrank_le (inf_le_right : B ⊓ A ≤ A) hle
  exact h (eq.ge.trans inf_le_left)

/-- Throw away redundant constraints in B relative to the earlier A. -/
theorem thin (A B : Finset E) :
    ∃ D ⊆ B, flat κ (A ∪ D) = flat κ (A ∪ B) ∧
      D.card + finrank Bit (flat κ (A ∪ B)) ≤ finrank Bit (flat κ A) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,by simp,rfl,by rw [union_empty,card_empty,zero_add]⟩
  | @insert b B hb ih =>
    obtain ⟨D,hd,eq,le⟩ := ih
    rw [union_insert,flat_insert]
    by_cases h : flat κ (A ∪ B) ≤ κ b
    · rw [inf_eq_right.mpr h]
      exact ⟨D,hd.trans (subset_insert _ _),eq,le⟩
    · refine ⟨insert b D,insert_subset_insert _ hd,?_,?_⟩
      · rw [union_insert,flat_insert,eq]
      · have := smaller h
        have := card_insert_le b D
        omega

variable [Finite E]

def Plenty (r : ℕ) : Prop :=
  ∀ (W : Space V) (Y : Finset E), 2*r + Y.card < 2 * finrank Bit W →
    ∃ e, (¬ W ≤ κ e) ∧ ∀ y ∈ Y, R e y

theorem augment {r : ℕ} (sym : ∀ a b, R a b → R b a)
    (strong : Plenty κ R r) (W : Space V) (Y : Finset E)
    (budget : 2*r + Y.card < 2 * finrank Bit W)
    (available : ∃ F, Good κ R W Y F) :
    ∃ F e, Good κ R W Y F ∧ (¬ W ≤ κ e) ∧ (∀ y ∈ Y, R e y) ∧ ∀ f ∈ F, R e f := by
  let P := {p : Finset E × Finset E × E //
    Good κ R W Y (p.1 ∪ p.2.1) ∧ (¬ W ≤ κ p.2.2) ∧
    (∀ y ∈ Y, R p.2.2 y) ∧ ∀ f ∈ p.1, R p.2.2 f}
  have : Nonempty P := by
    obtain ⟨F,hF⟩ := available
    obtain ⟨e,he,ok⟩ := strong W Y budget
    exact ⟨⟨(∅,F,e),by simpa using hF,he,ok,by simp⟩⟩
  obtain ⟨⟨⟨A,B,e⟩,hp⟩,best⟩ := Finite.exists_min (fun p : P => finrank Bit (flat κ p.val.1))
  change Good κ R W Y (A ∪ B) ∧ (¬ W ≤ κ e) ∧ (∀ y ∈ Y, R e y) ∧ ∀ f ∈ A, R e f at hp
  obtain ⟨⟨eq,free,avoid⟩,he,ey,ea⟩ := hp
  let W' := flat κ A
  have sub : W ≤ W' := by rw [← eq,flat_union]; exact inf_le_left
  by_cases same : W' = W
  · exact ⟨A,e,⟨same,fun i hi j hj => free i (mem_union_left _ hi) j (mem_union_left _ hj),
      ((avoid_union R).mp avoid).1⟩,he,ey,ea⟩
  have grow : finrank Bit W < finrank Bit W' := by
    by_contra! h
    exact same (Submodule.eq_of_le_of_finrank_le sub h).symm
  obtain ⟨D,hd,eqd,le⟩ := thin κ A (B \ A)
  have disjoint : Disjoint A D := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hd hj)).2 hi
  have hd : D ⊆ B := hd.trans sdiff_subset
  rw [union_sdiff_self_eq_union] at eqd le
  rw [eq] at eqd le
  let Y' := insert e (D ∪ Y)
  have pay : 2*r + Y'.card < 2 * finrank Bit W' := by
    have := card_insert_le e (D ∪ Y)
    have := card_union_le D Y
    change D.card + finrank Bit W ≤ finrank Bit W' at le
    unfold Y'
    omega
  have avail : ∃ F, Good κ R W' Y' F := by
    refine ⟨A,rfl,fun i hi j hj => free i (mem_union_left _ hi) j (mem_union_left _ hj),?_⟩
    intro i hi y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact sym _ _ (ea i hi)
    rcases mem_union.mp hy with h|h
    · exact free i (mem_union_left _ hi) y (mem_union_right _ (hd h))
        (fun e => disjoint_left.mp disjoint hi (e.symm ▸ h))
    · exact avoid _ (mem_union_left _ hi) _ h
  obtain ⟨F,a,⟨hf,ff,fy⟩,ha,ay,af⟩ := augment sym strong W' Y' pay avail
  have newG : Good κ R W Y (F ∪ D) := by
    refine ⟨?_,?_,?_⟩
    · rw [flat_union,hf]
      rwa [flat_union] at eqd
    · exact free_union R sym ff
        (fun i hi j hj => free i (mem_union_right _ (hd hi)) j (mem_union_right _ (hd hj)))
        (fun i hi j hj => fy i hi j (mem_insert_of_mem (mem_union_left _ hj)))
    · exact (avoid_union R).mpr
        ⟨fun i hi j hj => fy i hi j (mem_insert_of_mem (mem_union_right _ hj)),
         fun i hi j hj => avoid i (mem_union_right _ (hd hi)) j hj⟩
  have ok : ∀ i ∈ F ∪ D, R a i := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact af i h
    · exact ay i (mem_insert_of_mem (mem_union_left _ h))
  have ay' : ∀ y ∈ Y, R a y :=
    fun y hy => ay y (mem_insert_of_mem (mem_union_right _ hy))
  by_cases outside : W ≤ κ a
  · exfalso
    have better : Good κ R W Y (insert a F ∪ D) := by
      rw [insert_union]
      refine ⟨by rw [flat_insert,newG.1,inf_eq_right.mpr outside],
        free_insert R sym newG.2.1 ok,?_⟩
      intro i hi y hy
      rcases mem_insert.mp hi with rfl|hi
      · exact ay' y hy
      exact newG.2.2 _ hi y hy
    have no : ∀ i ∈ insert a F, R e i := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact sym _ _ (ay _ (mem_insert_self _ _))
      exact sym _ _ (fy _ hi _ (mem_insert_self _ _))
    have worse := best ⟨(insert a F,D,e),better,he,ey,no⟩
    change finrank Bit W' ≤ finrank Bit (flat κ (insert a F)) at worse
    rw [flat_insert,hf] at worse
    exact (smaller ha).not_ge worse
  · exact ⟨_,_,newG,outside,ay',ok⟩
termination_by finrank Bit V - finrank Bit W
decreasing_by
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le grow (Submodule.finrank_le W')) grow


theorem select {r : ℕ} (sym : ∀ a b, R a b → R b a) (strong : Plenty κ R r) :
    ∃ F, Free R F ∧ finrank Bit (flat κ F) ≤ r := by
  let T := {F : Finset E // Free R F}
  have : Nonempty T := ⟨⟨∅,by simp [Free]⟩⟩
  obtain ⟨⟨F,hF⟩,best⟩ := Finite.exists_min (fun p : T => finrank Bit (flat κ p.val))
  refine ⟨F,hF,?_⟩
  by_contra! h
  have pay : 2*r + (∅ : Finset E).card < 2 * finrank Bit (flat κ F) := by simp; omega
  obtain ⟨D,e,⟨eq,hd,_⟩,he,_,ok⟩ := augment κ R sym strong (flat κ F) ∅ pay
    ⟨F,rfl,hF,by simp [Avoid]⟩
  have bad := best ⟨insert e D,free_insert R sym hd ok⟩
  change finrank Bit (flat κ F) ≤ finrank Bit (flat κ (insert e D)) at bad
  rw [flat_insert,eq] at bad
  exact (smaller he).not_ge bad




variable {A : Type} [Fintype A]

def vanish (tag : E → A) (e : E) : Space (A → Bit) :=
  LinearMap.ker (LinearMap.proj (tag e))

theorem transversal (tag : E → A) (sym : ∀ a b, R a b → R b a)
    (test : ∀ F : Finset A, ∀ Y : Finset E, Y.card < 2 * F.card →
      ∃ e, tag e ∈ F ∧ ∀ y ∈ Y, R e y) :
    ∃ c : A → E, (∀ a, tag (c a) = a) ∧ ∀ a b, a ≠ b → R (c a) (c b) := by
  have pay : Plenty (vanish tag) R 0 := by
    intro W Y size
    let F := univ.filter (fun a : A => ∃ f ∈ W, f a ≠ (0 : Bit))
    let res : W →ₗ[Bit] (F → Bit) :=
      { toFun := fun f a => f.val a
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective res := by
      intro f g he
      apply Subtype.ext
      ext a
      by_cases h : a ∈ F
      · exact congrFun he ⟨a,h⟩
      simp only [F,mem_filter,mem_univ,true_and,not_exists,not_and,not_not] at h
      exact (h f.val f.property).trans (h g.val g.property).symm
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Fintype.card_coe] at le
    obtain ⟨e,he,ok⟩ := test F Y (by omega)
    obtain ⟨f,hf,hn⟩ := (mem_filter.mp he).2
    exact ⟨e,fun h => hn (h hf),ok⟩
  obtain ⟨D,hd,le⟩ := select (vanish tag) R sym pay
  have full : ∀ a : A, ∃ e ∈ D, tag e = a := by
    intro a
    by_contra! h
    let f : A → Bit := fun b => if b = a then 1 else 0
    have hf : f ∈ flat (vanish tag) D := by
      rw [flat, Submodule.mem_iInf]; intro e; rw [Submodule.mem_iInf]; intro he
      exact (show f (tag e) = 0 from if_neg (h e he))
    have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    have ff := Submodule.mem_bot Bit (x := f)
    rw [bot] at hf
    have bad : f a = 0 := congrFun (ff.mp hf) a
    simp [f] at bad
  choose c hc he using full
  exact ⟨c,he,fun a b ne => hd _ (hc a) _ (hc b) fun h =>
    ne ((he a).symm.trans ((congrArg tag h).trans (he b)))⟩



end
end Gillibert.General.Conflict
end

section
/-! # A clique partition from large cliques in transitive graphs

Pack disjoint cliques of size 34. Group each uncovered vertex with 17
members of one large clique through it. Reserve the entire original block
of each donor so that each original block services at most one request. -/

namespace Gillibert.General.Pack
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

def Complete (C : Finset V) : Prop := ∀ v ∈ C, ∀ w ∈ C, v ≠ w → Γ.Adj v w
def Packed (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, C.card = 34 ∧ Complete Γ C) ∧
  ∀ C ∈ P, ∀ D ∈ P, ∀ x ∈ C, x ∈ D → C = D

def remnant (P : Finset (Finset V)) := univ.filter (fun v => ∀ C ∈ P, v ∉ C)

theorem maximal :
    ∃ P : Finset (Finset V), Packed Γ P ∧
      ∀ C, Complete Γ C → (C ∩ remnant P).card < 34 := by
  let T := {P : Finset (Finset V) // Packed Γ P}
  have : Nonempty T := ⟨⟨∅,by simp [Packed]⟩⟩
  obtain ⟨⟨P,hP⟩,best⟩ := Finite.exists_max (fun t : T => t.val.card)
  refine ⟨P,hP,?_⟩
  intro C hc
  by_contra! h
  obtain ⟨D,hd,size⟩ := exists_subset_card_eq h
  have apart (x : V) (hx : x ∈ D) (A : Finset V) (ha : A ∈ P) : x ∉ A :=
    (mem_filter.mp (mem_inter.mp (hd hx)).2).2 A ha
  have fresh : D ∉ P := by
    intro hp
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact apart x hx D hp hx
  have push : Packed Γ (insert D P) := by
    constructor
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨size,fun v hv w hw => hc _ (mem_inter.mp (hd hv)).1 _ (mem_inter.mp (hd hw)).1⟩
      exact hP.1 A ha
    · intro A ha B hb x hx hy
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · rfl
      · exact (apart x hx _ hb' hy).elim
      · exact (apart x hy _ ha' hx).elim
      exact hP.2 _ ha' _ hb' _ hx hy
  have bad := best ⟨_,push⟩
  change (insert D P).card ≤ P.card at bad
  rw [card_insert_of_notMem fresh] at bad
  omega

/-- Average a local comparison over all translates of one clique. -/
theorem average (vt : IsVertexTransitive Γ) (C : Finset V) (ne : C.Nonempty)
    (L D : Finset V) (a b : ℕ)
    (test : ∀ g : Γ ≃g Γ,
      a * (L.filter (fun v => g v ∈ C)).card ≤ b * (D.filter (fun v => g v ∈ C)).card) :
    a * L.card ≤ b * D.card := by
  let A := Γ ≃g Γ
  have : Finite A := DFunLike.finite _
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨u,hu⟩ := ne
  let w := fun v : V => if v ∈ C then 1 else 0
  let k := ∑ g : A, w (g u)
  have hk : 0 < k := by
    have le : w ((1 : A) u) ≤ k := single_le_sum (f := fun g : A => w (g u))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact lt_of_lt_of_le (by change 0 < w u; simp [w,hu]) le
  have count (T : Finset V) : ∑ g : A, (T.filter (fun v => g v ∈ C)).card = T.card * k := by
    simp only [card_filter]
    rw [sum_comm]
    have same (v : V) : ∑ g : A, w (g v) = k := by
      obtain ⟨h,rfl⟩ := vt u v
      exact Equiv.sum_comp (Equiv.mulRight h) (fun g : A => w (g u))
    change ∑ v ∈ T, (∑ g : A, w (g v)) = _
    simp only [same,sum_const,smul_eq_mul]
  have h := Finset.sum_le_sum (s := (univ : Finset A)) fun g _ => test g
  rw [← mul_sum,← mul_sum,count,count,← mul_assoc,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hk

variable (P : Finset (Finset V))

abbrev Request :=
  {p : remnant P × Finset V //
    p.2.card = 17 ∧ Disjoint p.2 (remnant P) ∧ Complete Γ (insert p.1.val p.2)}

def users (e : Request Γ P) : Finset (Finset V) :=
  P.filter (fun C => ∃ v ∈ e.val.2, v ∈ C)

theorem users_small (hp : Packed Γ P) (e : Request Γ P) : (users Γ P e).card ≤ 17 := by
  let f := fun C : users Γ P e => (mem_filter.mp C.property).2.choose
  have into (C : users Γ P e) : f C ∈ e.val.2 ∧ f C ∈ C.val :=
    (mem_filter.mp C.property).2.choose_spec
  let g := fun C : users Γ P e => (⟨f C,(into C).1⟩ : ↥e.val.2)
  have inj : Function.Injective g := by
    intro C D h
    have eq : f C = f D := congrArg Subtype.val h
    exact Subtype.ext (hp.2 _ (mem_filter.mp C.property).1 _ (mem_filter.mp D.property).1
      _ (into C).2 (eq.symm ▸ (into D).2))
  have le := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_coe,Fintype.card_coe,e.property.1] at le

def donate (Y : Finset (Request Γ P)) := (Y.biUnion (users Γ P)).biUnion id

theorem donate_small (hp : Packed Γ P) (Y : Finset (Request Γ P)) :
    (donate Γ P Y).card ≤ Y.card * 578 := by
  have a := card_biUnion_le_card_mul Y (users Γ P) 17 fun e _ => users_small Γ P hp e
  have b : (donate Γ P Y).card ≤ (Y.biUnion (users Γ P)).card * 34 := by
    apply card_biUnion_le_card_mul
    intro C hC
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hC
    exact (hp.1 C (mem_filter.mp he).1).1.le
  omega


def compatible (x y : Request Γ P) := Disjoint (users Γ P x) (users Γ P y)

theorem assignment (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 38198 ≤ C.card) (hp : Packed Γ P)
    (maxi : ∀ B, Complete Γ B → (B ∩ remnant P).card < 34) :
    ∃ c : remnant P → Request Γ P, (∀ a, (c a).val.1 = a) ∧
      ∀ a b, a ≠ b → compatible Γ P (c a) (c b) := by
  refine Conflict.transversal (compatible Γ P) (fun e => e.val.1) (fun _ _ h => h.symm) ?_
  intro F Y size
  let L : Finset V := F.image Subtype.val
  have card : L.card = F.card := card_image_of_injective _ Subtype.val_injective
  let D := donate Γ P Y
  have dsmall : D.card ≤ Y.card * 578 := donate_small Γ P hp Y
  by_contra no
  have h : 38148 * L.card ≤ 33 * D.card := by
    refine average Γ vt C (card_pos.mp (by omega)) L D _ _ ?_
    intro g
    let A := univ.filter (fun v => g v ∈ C)
    have ca : Complete Γ A := by
      intro v hv w hw ne
      exact g.map_adj_iff.mp (cl _ (mem_filter.mp hv).2 _ (mem_filter.mp hw).2 (g.injective.ne ne))
    have ea : A.card = C.card := by
      apply card_bij (fun v _ => g v)
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ he => g.injective he
      · intro w hw
        obtain ⟨v,rfl⟩ := g.surjective w
        exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
    have cap := maxi A ca
    let X := L.filter (fun v => g v ∈ C)
    have small : X.card ≤ 33 := by
      apply le_trans _ (Nat.le_of_lt_succ cap)
      apply card_le_card
      intro v hv
      obtain ⟨hL,hg⟩ := mem_filter.mp hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hL
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,i.property⟩
    by_cases ne : X.Nonempty
    · obtain ⟨v,hv⟩ := ne
      obtain ⟨hL,hg⟩ := mem_filter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hL
      let U := (A \ remnant P) \ D
      have few : U.card < 17 := by
        by_contra! h
        obtain ⟨B,hB,sz⟩ := exists_subset_card_eq h
        have sub : insert i.val B ⊆ A := by
          intro v hv
          rcases mem_insert.mp hv with rfl|hv
          · exact mem_filter.mpr ⟨mem_univ _,hg⟩
          exact (mem_sdiff.mp (mem_sdiff.mp (hB hv)).1).1
        let e : Request Γ P := ⟨(i,B),sz,disjoint_left.mpr
          (fun _ hv => (mem_sdiff.mp (mem_sdiff.mp (hB hv)).1).2),
          fun v hv w hw => ca v (sub hv) w (sub hw)⟩
        apply no
        refine ⟨e,hi,?_⟩
        intro y hy
        refine disjoint_left.mpr ?_
        intro Q he hq
        obtain ⟨x,hx,hxq⟩ := (mem_filter.mp he).2
        exact (mem_sdiff.mp (hB hx)).2
          (mem_biUnion.mpr ⟨Q,mem_biUnion.mpr ⟨y,hy,hq⟩,hxq⟩)
      have union : A ⊆ U ∪ (A ∩ remnant P) ∪ D.filter (fun v => g v ∈ C) := by
        intro v hv
        simp only [U,mem_union,mem_inter,mem_filter,mem_sdiff]
        have := (mem_filter.mp hv).2
        tauto
      have lower := (card_le_card union).trans (card_union_le _ _)
      have := card_union_le U (A ∩ remnant P)
      change 38148 * X.card ≤ _
      omega
    · change 38148 * X.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp ne]
  omega



end
end Gillibert.General.Pack
end

section
/-! # A packing of 65-cliques and a bound on poorly supported residual labels -/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Pack
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def Packed (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, C.card = 65 ∧ Complete Γ C) ∧
  ∀ C ∈ P, ∀ D ∈ P, ∀ x ∈ C, x ∈ D → C = D

def remnant (P : Finset (Finset V)) := univ.filter (fun v => ∀ C ∈ P, v ∉ C)

theorem maximal :
    ∃ P : Finset (Finset V), Packed Γ P ∧
      ∀ C, Complete Γ C → (C ∩ remnant P).card < 65 := by
  let T := {P : Finset (Finset V) // Packed Γ P}
  have : Nonempty T := ⟨⟨∅,by simp [Packed]⟩⟩
  obtain ⟨⟨P,hP⟩,best⟩ := Finite.exists_max (fun t : T => t.val.card)
  refine ⟨P,hP,?_⟩
  intro C hc
  by_contra! h
  obtain ⟨D,hd,size⟩ := exists_subset_card_eq h
  have apart (x : V) (hx : x ∈ D) (A : Finset V) (ha : A ∈ P) : x ∉ A :=
    (mem_filter.mp (mem_inter.mp (hd hx)).2).2 A ha
  have fresh : D ∉ P := by
    intro hp
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact apart x hx D hp hx
  have push : Packed Γ (insert D P) := by
    constructor
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨size,fun v hv w hw => hc _ (mem_inter.mp (hd hv)).1 _ (mem_inter.mp (hd hw)).1⟩
      exact hP.1 A ha
    · intro A ha B hb x hx hy
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · rfl
      · exact (apart x hx _ hb' hy).elim
      · exact (apart x hy _ ha' hx).elim
      exact hP.2 _ ha' _ hb' _ hx hy
  have bad := best ⟨_,push⟩
  change (insert D P).card ≤ P.card at bad
  rw [card_insert_of_notMem fresh] at bad
  omega

def Sparse (L : Finset V) := ∀ U, Complete Γ U → (U ∩ L).card ≤ 64

def Rooms {A : Type} (L : Finset V) (b : V → A) :=
  ∀ x ∉ L, ∀ y ∉ L, b x = b y → x ≠ y → Γ.Adj x y

def Large {A : Type} [DecidableEq A] (L : Finset V) (b : V → A) :=
  ∀ a, 65 ≤ (univ.filter (fun v => v ∉ L ∧ b v = a)).card

theorem pack (C : Finset V) (cl : Complete Γ C) (big : 680 ≤ C.card) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (L : Finset V) (b : V → A),
      Sparse Γ L ∧ Rooms Γ L b ∧ Large L b := by
  obtain ⟨P,hP,maxi⟩ := maximal Γ
  have ne : P.Nonempty := by
    by_contra hn
    have := maxi C cl
    simp [remnant,not_nonempty_iff_eq_empty.mp hn] at this
    omega
  let L := remnant P
  let A := ↥P
  have : Nonempty A := ne.to_subtype
  have cover (x : V) : ∃ a : A, x ∉ L → x ∈ a.val := by
    by_cases h : x ∈ L
    · exact ⟨Classical.arbitrary A,fun e => (e h).elim⟩
    by_contra! hn
    exact h (mem_filter.mpr ⟨mem_univ _,fun Q hQ => (hn ⟨Q,hQ⟩).2⟩)
  choose b hb using cover
  refine ⟨A,inferInstance,this,inferInstance,L,b,fun U h => Nat.le_of_lt_succ (maxi U h),?_,?_⟩
  · intro x hx y hy he
    exact (hP.1 _ (b y).property).2 _ (he ▸ hb x hx) _ (hb y hy)
  · intro a
    rw [← (hP.1 _ a.property).1]
    apply card_le_card
    intro x hx
    have out : x ∉ L := fun h => (mem_filter.mp h).2 _ a.property hx
    exact mem_filter.mpr ⟨mem_univ _,out,
      Subtype.ext (hP.2 _ (b x).property _ a.property x (hb x out) hx)⟩

theorem poor (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 680 ≤ C.card) (L : Finset V) (sp : Sparse Γ L) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) :
    615 * M.card ≤ 64 * B.card := by
  refine average Γ vt C (card_pos.mp (by omega)) M B _ _ ?_
  intro g
  let U := univ.filter (fun v => g v ∈ C)
  have complete : Complete Γ U := by
    intro x hx y hy ne
    exact g.map_adj_iff.mp (cl _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (g.injective.ne ne))
  have card : U.card = C.card := by
    apply card_bij (fun v _ => g v)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ he => g.injective he
    · intro w hw
      obtain ⟨v,rfl⟩ := g.surjective w
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  let X := M.filter (fun v => g v ∈ C)
  have cap := sp U complete
  have few : X.card ≤ 64 := by
    apply le_trans _ cap
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      sub (mem_filter.mp h).1⟩
  by_cases ne : X.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hu : z ∈ U := mem_filter.mpr ⟨mem_univ _,hc⟩
    let W := (U \ L) \ B
    have one : W.card ≤ 1 := by
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨h₅,h₆⟩ := mem_sdiff.mp hy
      obtain ⟨h₇,h₈⟩ := mem_sdiff.mp h₅
      exact failed z hm x h₄ h₂ y h₈ h₆
        (complete _ h₃ _ hu (fun e => h₄ (e.symm ▸ sub hm)))
        (complete _ hu _ h₇ (fun e => h₈ (e ▸ sub hm))) (complete _ h₃ _ h₇ ne)
    have incl : U ⊆ W ∪ (U ∩ L) ∪ B.filter (fun v => g v ∈ C) := by
      intro v hv
      simp only [W,mem_union,mem_inter,mem_filter,mem_sdiff]
      have := (mem_filter.mp hv).2
      tauto
    have := (card_le_card incl).trans (card_union_le _ _)
    have := card_union_le W (U ∩ L)
    change 615 * X.card ≤ _
    omega
  · change 615 * X.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]


end
end Gillibert.General.Route
end

section
/-! # Candidate connections between packed cliques

A connection either contributes to one of two spanning families or
reserves a place to insert a specified residual vertex later. -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {V A : Type} [DecidableEq V] (Γ : SimpleGraph V) (L : Finset V)

structure Event where
  l : V
  r : V
  middle : List V
  color : Bool
  ask : Option ↥L
  outL : l ∉ L
  outR : r ∉ L
  short : middle.length ≤ 2
  inside : ∀ z ∈ middle, z ∈ L
  distinct : l ≠ r
  clean : middle.Nodup
  along : (l :: (middle ++ [r])).IsChain Γ.Adj
  reserve : ∀ z, ask = some z → color = false ∧ middle = [] ∧ Γ.Adj l z.val ∧ Γ.Adj z.val r

variable {Γ L}
theorem Event.ext {e f : Event Γ L} (l : e.l = f.l) (r : e.r = f.r)
    (middle : e.middle = f.middle) (color : e.color = f.color) (ask : e.ask = f.ask) : e = f := by
  cases e
  cases f
  simp_all

instance [Finite V] : Finite (Event Γ L) := by
  let code := fun e : Event Γ L =>
    (e.l,e.r,e.color,e.ask,fun i : Fin 2 => e.middle[i.val]?)
  refine Finite.of_injective code ?_
  intro e d h
  simp only [code,Prod.mk.injEq] at h
  apply Event.ext
  · exact h.1
  · exact h.2.1
  · apply List.ext_getElem?'
    intro i hi
    have := e.short
    have := d.short
    exact congrFun h.2.2.2.2 ⟨i,by omega⟩
  · exact h.2.2.1
  · exact h.2.2.2.1

def Event.support (e : Event Γ L) : Finset V := insert e.l (insert e.r e.middle.toFinset)
def Event.port (e : Event Γ L) : Finset V := {e.l,e.r}

def Safe (e d : Event Γ L) : Prop := Disjoint e.support d.support

theorem mem_support (e : Event Γ L) (x : V) :
    x ∈ e.support ↔ x = e.l ∨ x = e.r ∨ x ∈ e.middle := by simp [Event.support]

theorem support_card (e : Event Γ L) : e.support.card ≤ 4 := by
  apply le_trans (card_insert_le _ _)
  have := card_insert_le e.r e.middle.toFinset
  have := List.toFinset_card_le (l := e.middle)
  have := e.short
  omega

theorem port_card (e : Event Γ L) : e.port.card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem port_of_support {e : Event Γ L} {x : V} (hx : x ∈ e.support) (out : x ∉ L) :
    x ∈ e.port := by
  rcases (mem_support e x).mp hx with rfl|rfl|hm
  · simp [Event.port]
  · simp [Event.port]
  exact (out (e.inside x hm)).elim

abbrev Tests (A : Type) (L : Finset V) := Signals A × (↥L → Bit)

def constraints (b : V → A) (e : Event Γ L) : Space (Tests A L) where
  carrier := {f | (e.ask = none → f.1 (b e.l) e.color = f.1 (b e.r) e.color) ∧
                  ∀ z, e.ask = some z → f.2 z = 0}
  add_mem' := by
    intro f g hf hg
    refine ⟨fun h => congrArg₂ (· + ·) (hf.1 h) (hg.1 h),?_⟩
    intro z h
    change f.2 z + g.2 z = 0
    rw [hf.2 z h,hg.2 z h,zero_add]
  zero_mem' := ⟨fun _ => rfl,fun _ _ => rfl⟩
  smul_mem' := by
    intro c f hf
    refine ⟨fun h => congrArg (c • ·) (hf.1 h),?_⟩
    intro z h
    change c • f.2 z = 0
    rw [hf.2 z h,smul_zero]

variable [Fintype V] [Fintype A] [Nonempty A] (b : V → A)

omit [DecidableEq V] in
theorem full {F : Finset (Event Γ L)} (low : finrank Bit (Conflict.flat (constraints b) F) ≤ 2)
    {f : Tests A L} (hf : f ∈ Conflict.flat (constraints b) F) :
    (∀ x y, f.1 x = f.1 y) ∧ ∀ z, f.2 z = 0 := by
  let k : (Bool → Bit) →ₗ[Bit] Tests A L :=
    { toFun := fun g => (fun _ => g,0)
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl }
  have inj : Function.Injective k :=
    fun _ _ he => congrFun (congrArg Prod.fst he) (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_bool]
  have sub : k.range ≤ Conflict.flat (constraints b) F := by
    intro g hg
    obtain ⟨a,rfl⟩ := hg
    simp only [Conflict.flat,Submodule.mem_iInf]
    intro e _
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_,rfl⟩ := (Submodule.eq_of_le_of_finrank_le sub (low.trans dim.ge)).ge hf
  exact ⟨fun _ _ => rfl,fun _ => rfl⟩

omit [DecidableEq V] in
theorem demands {F : Finset (Event Γ L)} (low : finrank Bit (Conflict.flat (constraints b) F) ≤ 2)
    (z : ↥L) : ∃ e ∈ F, e.ask = some z := by
  by_contra! h
  let f : Tests A L := (0,fun x => if x = z then 1 else 0)
  have hf : f ∈ Conflict.flat (constraints b) F := by
    simp only [Conflict.flat,Submodule.mem_iInf]
    intro e he
    refine ⟨fun _ => rfl,fun x hx => ?_⟩
    have ne : x ≠ z := fun eq => h e he (eq ▸ hx)
    simp [f,ne]
  have hz := (full b low hf).2 z
  simp [f] at hz

omit [DecidableEq V] in
theorem linked {F : Finset (Event Γ L)} (low : finrank Bit (Conflict.flat (constraints b) F) ≤ 2)
    (i : Bool) : LinkedBy (fun e : ↥F => e.val.color)
      (fun e => b e.val.l) (fun e => b e.val.r) i := by
  intro f hf x y
  let g : Tests A L := (fun a j => if j = i then f a else 0,0)
  have hg : g ∈ Conflict.flat (constraints b) F := by
    simp only [Conflict.flat,Submodule.mem_iInf]
    intro e he
    refine ⟨?_,fun _ _ => rfl⟩
    intro _
    by_cases h : e.color = i
    · have eq : f (b e.l) = f (b e.r) := hf ⟨e,he⟩ h
      simp [g,h,eq]
    · simp [g,h]
  simpa [g] using congrFun ((full b low hg).1 x y) i


end
end Gillibert.General.Route
end

section
/-! # What remains when a small set of connections blocks every useful test -/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {V A I : Type} [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (b : V → A) (W : Space (Tests A L)) (Y : Finset (Event Γ L))

def Obstruction := ∀ e, (∀ d ∈ Y, Safe e d) → W ≤ constraints b e

def blocked := Y.biUnion Event.support

theorem small : (blocked Y).card ≤ Y.card * 4 :=
  card_biUnion_le_card_mul _ _ _ (fun e _ => support_card e)

theorem few : (blocked Y \ L).card ≤ Y.card * 2 := by
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul Y Event.port 2
    (fun e _ => port_card e))
  intro x hx
  obtain ⟨hb,hl⟩ := mem_sdiff.mp hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨e,he,port_of_support hx hl⟩

theorem clear (e : Event Γ L) (hl : e.l ∉ blocked Y) (hr : e.r ∉ blocked Y)
    (mid : ∀ z ∈ e.middle, z ∉ blocked Y) : ∀ d ∈ Y, Safe e d := by
  intro d hd
  refine disjoint_left.mpr ?_
  intro x hx hy
  have hb : x ∈ blocked Y := mem_biUnion.mpr ⟨d,hd,hy⟩
  rcases (mem_support e x).mp hx with rfl|rfl|hm
  · exact hl hb
  · exact hr hb
  exact mid x hm hb

def misses := univ.filter (fun z : ↥L => ∃ f : W, f.val.2 z ≠ 0)
def stranded := L.filter (fun z => ∀ x ∉ L, x ∉ blocked Y → ¬Γ.Adj x z)
def profile (a : A) (f : W) := f.val.1 a

theorem short_join (ob : Obstruction b W Y)
    {x y : V} (xo : x ∉ L) (xf : x ∉ blocked Y) (yo : y ∉ L) (yf : y ∉ blocked Y)
    (m : List V) (size : m.length ≤ 2) (inside : ∀ z ∈ m, z ∈ L)
    (fresh : ∀ z ∈ m, z ∉ blocked Y) (clean : m.Nodup)
    (along : (x :: (m ++ [y])).IsChain Γ.Adj) :
    profile W (b x) = profile W (b y) := by
  by_cases ne : x = y
  · rw [ne]
  funext f i
  let e : Event Γ L := ⟨x,y,m,i,none,xo,yo,size,inside,ne,clean,along,by simp⟩
  exact (ob e (clear Y e xf yf fresh) f.property).1 rfl

omit [DecidableEq V] in
theorem mem_misses (z : ↥L) : z ∈ misses W ↔ ∃ f : W, f.val.2 z ≠ 0 := by
  simp [misses]

theorem mem_stranded (z : V) :
    z ∈ stranded Y ↔ z ∈ L ∧ ∀ x ∉ L, x ∉ blocked Y → ¬Γ.Adj x z := by
  simp [stranded]

variable [Fintype V]

theorem missed_bound (ob : Obstruction b W Y)
    (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 680 ≤ C.card) (sp : Sparse Γ L) :
    615 * (misses W).card ≤ 128 * Y.card := by
  let M := (misses W).image Subtype.val
  have size : M.card = (misses W).card := card_image_of_injective _ Subtype.val_injective
  have sub : M ⊆ L := by
    intro z hz
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    exact z.property
  have fail : 615 * M.card ≤ 64 * (blocked Y \ L).card := by
    apply poor Γ vt C cl big L sp M _ sub
    intro z hz x xo xb y yo yb xz zy xy
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨f,hf⟩ := (mem_misses W z).mp hm
    let e : Event Γ L := ⟨x,y,[],false,some z,xo,yo,by simp,by simp,
      xy.ne,by simp,by simpa using xy,by simp [xz,zy]⟩
    have xf : x ∉ blocked Y := fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)
    have yf : y ∉ blocked Y := fun h => yb (mem_sdiff.mpr ⟨h,yo⟩)
    exact hf ((ob e (clear Y e xf yf (by simp [e])) f.property).2 z rfl)
  have := few Y
  omega

theorem stranded_bound (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 680 ≤ C.card) (sp : Sparse Γ L) :
    615 * (stranded Y).card ≤ 128 * Y.card := by
  have fail : 615 * (stranded Y).card ≤ 64 * (blocked Y \ L).card := by
    apply poor Γ vt C cl big L sp (stranded Y) _ (fun z hz => ((mem_stranded Y z).mp hz).1)
    intro z hz x xo xb y yo yb xz _ _
    exact ((mem_stranded Y z).mp hz).2 x xo (fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)) xz
  have := few Y
  omega

omit [Fintype V] [DecidableEq V] in
theorem dim [Fintype I] (σ : A → I) (surj : Function.Surjective σ)
    (test : ∀ a c, σ a = σ c → profile W a = profile W c) :
    finrank Bit W ≤ 2 * Fintype.card I + (misses W).card := by
  choose r hr using surj
  let M : W →ₗ[Bit] (Signals I × (↥(misses W) → Bit)) :=
    { toFun := fun f => (fun i => f.val.1 (r i),fun z => f.val.2 z.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective M := by
    intro f g he
    apply Subtype.ext
    apply Prod.ext
    · funext a
      exact (congrFun (test _ a (hr (σ a))) f).symm.trans
        ((congrFun (congrArg Prod.fst he) (σ a)).trans (congrFun (test _ a (hr (σ a))) g))
    · funext z
      by_cases h : z ∈ misses W
      · exact congrFun (congrArg Prod.snd he) ⟨z,h⟩
      have zero (u : W) : u.val.2 z = 0 := by
        by_contra ne
        exact h ((mem_misses W z).mpr ⟨u,ne⟩)
      exact (zero f).trans (zero g).symm
  have le := LinearMap.finrank_le_finrank_of_injective inj
  unfold Signals at le
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi] at le
  simpa only [Module.finrank_pi,Fintype.card_bool,sum_const,card_univ,smul_eq_mul,
    Fintype.card_coe,mul_comm] using le


end
end Gillibert.General.Route
end

section
/-! # Edge boundary and translates -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def val (x y : V) : ℕ := if Γ.Adj x y then 1 else 0
def degree (x : V) := (univ.filter (Γ.Adj x)).card
def exterior (X : Finset V) (x : V) := (Xᶜ.filter (Γ.Adj x)).card
def bd (X : Finset V) := ∑ x ∈ X, exterior Γ X x
def flux (X : Finset V) (x y : V) := if x ∈ X ∧ y ∉ X then val Γ x y else 0

omit [Fintype V] [DecidableEq V] in
theorem val_symm (x y : V) : val Γ x y = val Γ y x := by
  simp only [val,Γ.adj_comm]

omit [DecidableEq V] in
theorem sum_val (x : V) : ∑ y, val Γ x y = degree Γ x := by
  simp only [degree,card_filter,val]

theorem bd_eq (X : Finset V) : bd Γ X = ∑ x, ∑ y, flux Γ X x y := by
  have eq : X = univ.filter (· ∈ X) := by ext; simp
  unfold bd
  conv_lhs => arg 1; rw [eq]
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ X
  · have eq' : Xᶜ = univ.filter (· ∉ X) := by ext; simp
    rw [if_pos hx,exterior,card_filter,eq',sum_filter]
    simp only [flux,hx,true_and,val]
  simp [flux,hx]

theorem bd_compl (X : Finset V) : bd Γ Xᶜ = bd Γ X := by
  rw [bd_eq,bd_eq,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [flux,mem_compl,not_not,val_symm Γ x y,and_comm]

theorem submodular (X Y : Finset V) :
    bd Γ (X ∩ Y) + bd Γ (X ∪ Y) ≤ bd Γ X + bd Γ Y := by
  simp only [bd_eq,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simp only [flux,mem_inter,mem_union]
  by_cases a : x ∈ X <;> by_cases b : x ∈ Y <;> by_cases c : y ∈ X <;> by_cases d : y ∈ Y <;>
    simp [a,b,c,d]

def pull (X : Finset V) (g : Γ ≃g Γ) := univ.filter (fun x => g x ∈ X)

theorem mem_pull (X : Finset V) (g : Γ ≃g Γ) (x : V) : x ∈ pull Γ X g ↔ g x ∈ X := by
  simp [pull]

theorem card_pull (X : Finset V) (g : Γ ≃g Γ) : (pull Γ X g).card = X.card := by
  apply card_bij (fun v _ => g v)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ he => g.injective he
  · intro w hw
    obtain ⟨v,rfl⟩ := g.surjective w
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩

theorem exterior_pull (X : Finset V) (g : Γ ≃g Γ) (x : V) :
    exterior Γ (pull Γ X g) x = exterior Γ X (g x) := by
  unfold exterior
  apply card_bij (fun v _ => g v)
  · intro v
    simp [mem_pull,g.map_adj_iff]
  · exact fun _ _ _ _ he => g.injective he
  · intro w hw
    obtain ⟨v,rfl⟩ := g.surjective w
    exact ⟨v,by simpa [mem_pull,g.map_adj_iff] using hw,rfl⟩

theorem bd_pull (X : Finset V) (g : Γ ≃g Γ) : bd Γ (pull Γ X g) = bd Γ X := by
  rw [bd_eq,bd_eq]
  refine Fintype.sum_equiv g.toEquiv _ _ fun x => Fintype.sum_equiv g.toEquiv _ _ fun y => ?_
  simp [flux,mem_pull,val,g.map_adj_iff]

omit [DecidableEq V] in
theorem degree_eq (vt : IsVertexTransitive Γ) (x y : V) : degree Γ x = degree Γ y := by
  obtain ⟨g,rfl⟩ := vt x y
  rw [← sum_val,← sum_val]
  refine Fintype.sum_equiv g.toEquiv _ _ fun v => ?_
  simp [val,g.map_adj_iff]

theorem degree_le (x : V) (X : Finset V) : degree Γ x ≤ X.card + exterior Γ X x := by
  let Z := Xᶜ.filter (Γ.Adj x)
  have incl : univ.filter (Γ.Adj x) ⊆ X ∪ Z := by
    intro v hv
    by_cases h : v ∈ X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,(mem_filter.mp hv).2⟩)
  exact (card_le_card incl).trans (card_union_le _ _)

end
end Gillibert.General.Cut
end

section
/-! # Small sides of minimum restricted cuts

If a smallest minimum fragment has at least twice the restricted size,
the fragment and each of its translates are either disjoint or equal. -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def Both (X : Finset V) := 17 ≤ X.card ∧ 17 ≤ Xᶜ.card

structure Atom (X : Finset V) : Prop where
  both : Both X
  min_bd : ∀ Y, Both Y → bd Γ X ≤ bd Γ Y
  min_card : ∀ Y, Both Y → bd Γ Y ≤ bd Γ X → X.card ≤ Y.card

theorem atom {X : Finset V} (hx : Both X) : ∃ Z, Atom Γ Z := by
  let T := {Y : Finset V // Both Y}
  have : Nonempty T := ⟨⟨X,hx⟩⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun p : T => bd Γ p.val)
  let U := {Y : Finset V // Both Y ∧ bd Γ Y ≤ bd Γ A}
  have : Nonempty U := ⟨⟨A,ha,le_rfl⟩⟩
  obtain ⟨⟨Z,hz,eq⟩,best⟩ := Finite.exists_min (fun p : U => p.val.card)
  exact ⟨Z,hz,fun B hb => eq.trans (le ⟨B,hb⟩),
    fun B hb h => best ⟨B,hb,h.trans eq⟩⟩

theorem half {X : Finset V} (a : Atom Γ X) : X.card + X.card ≤ Fintype.card V := by
  have hc : Both Xᶜ := ⟨a.both.2,by rw [compl_compl]; exact a.both.1⟩
  have := a.min_card _ hc (bd_compl Γ X).le
  have := card_add_card_compl X
  omega

theorem absorb {X Y : Finset V} (a : Atom Γ X) (cut : bd Γ Y = bd Γ X)
    (bounds : X.card + Y.card ≤ Fintype.card V) (mix : 17 ≤ (X ∩ Y).card) : X ⊆ Y := by
  have e := card_union_add_card_inter X Y
  have e₁ := card_add_card_compl (X ∩ Y)
  have e₂ := card_add_card_compl (X ∪ Y)
  have e₃ := card_le_card (inter_subset_left (s₁ := X) (s₂ := Y))
  have large := a.both.1
  have h := half Γ a
  have ab : Both (X ∩ Y) := ⟨mix,by omega⟩
  have cd : Both (X ∪ Y) := by
    have := card_le_card (subset_union_left (s₁ := X) (s₂ := Y))
    exact ⟨by omega,by omega⟩
  have low := a.min_bd _ cd
  have mid := submodular Γ X Y
  have high := a.min_card _ ab (by omega)
  have eq := eq_of_subset_of_card_le inter_subset_left high
  exact eq ▸ inter_subset_right

theorem blocks {X : Finset V} (a : Atom Γ X) (big : 34 ≤ X.card) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  let Y := pull Γ X g
  have same : Y.card = X.card := card_pull Γ X g
  have cut : bd Γ Y = bd Γ X := bd_pull Γ X g
  by_cases h : 17 ≤ (X ∩ Y).card
  · have := half Γ a
    exact .inl (eq_of_subset_of_card_le (absorb Γ (Y := Y) a cut (by omega) h) same.le)
  · have union := card_add_card_compl Y
    have eq : X ∩ Yᶜ = X \ Y := by ext; simp
    have := card_sdiff_add_card_inter X Y
    have sub := absorb Γ a ((bd_compl Γ Y).trans cut) (by omega) (by rw [eq]; omega)
    exact .inr (disjoint_left.mpr fun _ hx => mem_compl.mp (sub hx))

theorem crosses (conn : Γ.Connected) {X : Finset V} (hx : Both X) :
    ∃ x ∈ X, ∃ y ∉ X, Γ.Adj x y := by
  obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 17) hx.1)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 17) hx.2)
  by_contra! h
  have stay {u v : V} (p : Γ.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | cons h' _ ih =>
      apply ih
      by_contra hn
      exact h _ hu _ hn h'
  exact mem_compl.mp hy (stay (conn.preconnected x y).some hx')

end
end Gillibert.General.Cut
end

section
/-! # A restricted edge cut estimate for graphs with edges in large cliques -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

def Thick : Prop :=
  ∀ x y, Γ.Adj x y → ∃ C : Finset V, x ∈ C ∧ y ∈ C ∧ Pack.Complete Γ C ∧ 64 ≤ C.card

theorem wide_degree {C : Finset V} (cl : Pack.Complete Γ C) {x : V} (hx : x ∈ C) :
    C.card ≤ degree Γ x + 1 := by
  let N := univ.filter (Γ.Adj x)
  have incl : C ⊆ insert x N := by
    intro w hw
    by_cases h : x = w
    · exact mem_insert.mpr (.inl h.symm)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,cl _ hx _ hw h⟩)
  exact (card_le_card incl).trans (card_insert_le _ _)

theorem constant_exterior (vt : IsVertexTransitive Γ) {X : Finset V} (a : Atom Γ X)
    (big : 34 ≤ X.card) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    exterior Γ X x = exterior Γ X y := by
  obtain ⟨g,rfl⟩ := vt x y
  have eq := (blocks Γ a big g).resolve_right (fun h =>
    disjoint_left.mp h hx ((mem_pull Γ X g x).mpr hy))
  exact (congrArg (fun Z => exterior Γ Z x) eq).trans (exterior_pull Γ X g x)

theorem exterior_large (thick : Thick Γ) (vt : IsVertexTransitive Γ)
    {X : Finset V} (a : Atom Γ X) (big : 34 ≤ X.card)
    {x y : V} (hx : x ∈ X) (hy : y ∉ X) (adj : Γ.Adj x y) :
    32 ≤ exterior Γ X x := by
  obtain ⟨C,hxC,hyC,cl,large⟩ := thick x y adj
  obtain ⟨g,hg⟩ := vt y x
  let Y := pull Γ X g
  have hyY : y ∈ Y := (mem_pull Γ X g y).mpr (hg.symm ▸ hx)
  have apart : Disjoint X Y := (blocks Γ a big g).resolve_left (fun h => hy (h.symm ▸ hyY))
  have incl : C ⊆ Xᶜ.filter (Γ.Adj x) ∪ Yᶜ.filter (Γ.Adj y) := by
    intro z hz
    by_cases h : z ∈ X
    · have h' := disjoint_left.mp apart h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h',
        cl _ hyC _ hz (fun e => h' (e ▸ hyY))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr h,
      cl _ hxC _ hz (fun e => h (e ▸ hx))⟩)
  have h : 64 ≤ exterior Γ X x + exterior Γ Y y :=
    large.trans ((card_le_card incl).trans (card_union_le _ _))
  have eq : exterior Γ Y y = exterior Γ X x := (exterior_pull Γ X g y).trans
    (congrArg (exterior Γ X) hg)
  omega

theorem product (d n m : ℕ) (u : d ≤ n + m) (a : 32 ≤ n) (b : 32 ≤ m) :
    16 * d ≤ n * m := by
  have h := Nat.mul_le_mul_right m a
  have k := Nat.mul_le_mul_left n b
  omega

theorem boundary (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 561 ≤ degree Γ v) {T : Finset V} (ht : Both T) :
    16 * degree Γ v ≤ bd Γ T := by
  obtain ⟨X,a⟩ := atom Γ ht
  apply le_trans _ (a.min_bd _ ht)
  by_cases big : 34 ≤ X.card
  · obtain ⟨x,hx,y,hy,adj⟩ := crosses Γ conn a.both
    have large := exterior_large Γ thick vt a big hx hy adj
    have eq : bd Γ X = X.card * exterior Γ X x := by
      unfold bd
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun y h => constant_exterior Γ vt a big h hx
    rw [eq,degree_eq Γ vt v x]
    exact product _ _ _ (degree_le Γ x X) (by omega) large
  · have large := a.both.1
    calc
      _ ≤ 17 * (degree Γ v - 33) := by omega
      _ ≤ X.card * (degree Γ v - 33) := Nat.mul_le_mul_right _ large
      _ ≤ bd Γ X := by
        unfold bd
        rw [← smul_eq_mul,← sum_const]
        apply sum_le_sum
        intro x _
        have := degree_le Γ x X
        rw [degree_eq Γ vt v x]
        omega



end
end Gillibert.General.Cut
end

section
/-! # Vertex pt_covers of edges crossing a partition with large parts -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (Γ : SimpleGraph V)

def level (f : V → I) (i : I) := univ.filter (fun v => f v = i)
def incident (B : Finset V) (x y : V) := if x ∈ B then val Γ x y else 0

theorem sum_incident (vt : IsVertexTransitive Γ) (B : Finset V) (v : V) :
    ∑ x, ∑ y, incident Γ B x y = B.card * degree Γ v := by
  have eq (x : V) : ∑ y, incident Γ B x y = if x ∈ B then degree Γ v else 0 := by
    by_cases h : x ∈ B
    · simp [incident,h,sum_val,degree_eq Γ vt x v]
    simp [incident,h]
  simp only [eq,← sum_filter]
  simp

theorem one_charge (f : V → I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) (x y : V) :
    ∑ i, flux Γ (level f i) x y ≤ incident Γ B x y + incident Γ B y x := by
  rw [sum_eq_single (f x)]
  · simp only [level,flux,mem_filter,mem_univ,true_and,eq_self,incident,val_symm Γ y x]
    by_cases a : x ∈ B
    · simp [a]; split <;> omega
    by_cases b : y ∈ B
    · simp [b]; split <;> omega
    by_cases c : Γ.Adj x y
    · simp [h x a y b c]
    simp [val,c]
  · intro j _ hj
    simp [flux,level,Ne.symm hj]
  · simp

theorem sum_boundary (vt : IsVertexTransitive Γ) (v : V) (f : V → I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    ∑ i, bd Γ (level f i) ≤ 2 * B.card * degree Γ v := by
  have t := sum_incident Γ vt B v
  calc
    _ = ∑ x, ∑ y, ∑ i, flux Γ (level f i) x y := by
      simp only [bd_eq]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ x, ∑ y, (incident Γ B x y + incident Γ B y x) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => one_charge Γ f B h x y
    _ = _ := by
      simp only [sum_add_distrib]
      rw [t,sum_comm,t,← add_mul,← two_mul]

theorem many_blocked (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 561 ≤ degree Γ v) (f : V → I) (large : ∀ i, 17 ≤ (level f i).card)
    (two : 2 ≤ Fintype.card I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    8 * Fintype.card I ≤ B.card := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp two
  have bound (i : I) : 16 * degree Γ v ≤ bd Γ (level f i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    apply boundary Γ conn vt thick v high
    refine ⟨large i,(large j).trans (card_le_card ?_)⟩
    intro x hx
    exact mem_compl.mpr (fun k => hj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp k).2))
  have low := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at low
  have le := Nat.le_of_mul_le_mul_right (low.trans (sum_boundary Γ vt v f B h))
    (show 0 < degree Γ v by omega)
  omega


end
end Gillibert.General.Cut
end

section
/-! # Restricted edge cuts for the route construction

A smallest minimizing shore either forms a block with its translates or
has fewer than 130 vertices. The higher degree also controls small shores.
-/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def Both (X : Finset V) := 65 ≤ X.card ∧ 65 ≤ Xᶜ.card

structure Atom (X : Finset V) : Prop where
  both : Both X
  min_bd : ∀ Y, Both Y → bd Γ X ≤ bd Γ Y
  min_card : ∀ Y, Both Y → bd Γ Y ≤ bd Γ X → X.card ≤ Y.card

theorem atom {X : Finset V} (hx : Both X) : ∃ Z, Atom Γ Z := by
  let T := {Y : Finset V // Both Y}
  have : Nonempty T := ⟨⟨X,hx⟩⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun p : T => bd Γ p.val)
  let U := {Y : Finset V // Both Y ∧ bd Γ Y ≤ bd Γ A}
  have : Nonempty U := ⟨⟨A,ha,le_rfl⟩⟩
  obtain ⟨⟨Z,hz,eq⟩,best⟩ := Finite.exists_min (fun p : U => p.val.card)
  exact ⟨Z,hz,fun B hb => eq.trans (le ⟨B,hb⟩),
    fun B hb h => best ⟨B,hb,h.trans eq⟩⟩

theorem half {X : Finset V} (a : Atom Γ X) : X.card + X.card ≤ Fintype.card V := by
  have hc : Both Xᶜ := ⟨a.both.2,by rw [compl_compl]; exact a.both.1⟩
  have := a.min_card _ hc (bd_compl Γ X).le
  have := card_add_card_compl X
  omega

theorem absorb {X Y : Finset V} (a : Atom Γ X) (cut : bd Γ Y = bd Γ X)
    (bounds : X.card + Y.card ≤ Fintype.card V) (mix : 65 ≤ (X ∩ Y).card) : X ⊆ Y := by
  have e := card_union_add_card_inter X Y
  have e₁ := card_add_card_compl (X ∩ Y)
  have e₂ := card_add_card_compl (X ∪ Y)
  have e₃ := card_le_card (inter_subset_left (s₁ := X) (s₂ := Y))
  have large := a.both.1
  have h := half Γ a
  have ab : Both (X ∩ Y) := ⟨mix,by omega⟩
  have cd : Both (X ∪ Y) := by
    have := card_le_card (subset_union_left (s₁ := X) (s₂ := Y))
    exact ⟨by omega,by omega⟩
  have low := a.min_bd _ cd
  have mid := submodular Γ X Y
  have high := a.min_card _ ab (by omega)
  have eq := eq_of_subset_of_card_le inter_subset_left high
  exact eq ▸ inter_subset_right

theorem blocks {X : Finset V} (a : Atom Γ X) (big : 130 ≤ X.card) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  let Y := pull Γ X g
  have same : Y.card = X.card := card_pull Γ X g
  have cut : bd Γ Y = bd Γ X := bd_pull Γ X g
  by_cases h : 65 ≤ (X ∩ Y).card
  · have := half Γ a
    exact .inl (eq_of_subset_of_card_le (absorb Γ (Y := Y) a cut (by omega) h) same.le)
  · have union := card_add_card_compl Y
    have eq : X ∩ Yᶜ = X \ Y := by ext; simp
    have := card_sdiff_add_card_inter X Y
    have sub := absorb Γ a ((bd_compl Γ Y).trans cut) (by omega) (by rw [eq]; omega)
    exact .inr (disjoint_left.mpr fun _ hx => mem_compl.mp (sub hx))

theorem crosses (conn : Γ.Connected) {X : Finset V} (hx : Both X) :
    ∃ x ∈ X, ∃ y ∉ X, Γ.Adj x y := by
  obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 65) hx.1)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 65) hx.2)
  by_contra! h
  have stay {u v : V} (p : Γ.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | cons h' _ ih =>
      apply ih
      by_contra hn
      exact h _ hu _ hn h'
  exact mem_compl.mp hy (stay (conn.preconnected x y).some hx')
def Thick : Prop :=
  ∀ x y, Γ.Adj x y → ∃ C : Finset V, x ∈ C ∧ y ∈ C ∧ Pack.Complete Γ C ∧ 232 ≤ C.card

theorem constant_exterior (vt : IsVertexTransitive Γ) {X : Finset V} (a : Atom Γ X)
    (big : 130 ≤ X.card) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    exterior Γ X x = exterior Γ X y := by
  obtain ⟨g,rfl⟩ := vt x y
  have eq := (blocks Γ a big g).resolve_right (fun h =>
    disjoint_left.mp h hx ((mem_pull Γ X g x).mpr hy))
  exact (congrArg (fun Z => exterior Γ Z x) eq).trans (exterior_pull Γ X g x)

theorem exterior_large (thick : Thick Γ) (vt : IsVertexTransitive Γ)
    {X : Finset V} (a : Atom Γ X) (big : 130 ≤ X.card)
    {x y : V} (hx : x ∈ X) (hy : y ∉ X) (adj : Γ.Adj x y) :
    116 ≤ exterior Γ X x := by
  obtain ⟨C,hxC,hyC,cl,large⟩ := thick x y adj
  obtain ⟨g,hg⟩ := vt y x
  let Y := pull Γ X g
  have hyY : y ∈ Y := (mem_pull Γ X g y).mpr (hg.symm ▸ hx)
  have apart : Disjoint X Y := (blocks Γ a big g).resolve_left (fun h => hy (h.symm ▸ hyY))
  have incl : C ⊆ Xᶜ.filter (Γ.Adj x) ∪ Yᶜ.filter (Γ.Adj y) := by
    intro z hz
    by_cases h : z ∈ X
    · have h' := disjoint_left.mp apart h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h',
        cl _ hyC _ hz (fun e => h' (e ▸ hyY))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr h,
      cl _ hxC _ hz (fun e => h (e ▸ hx))⟩)
  have h : 232 ≤ exterior Γ X x + exterior Γ Y y :=
    large.trans ((card_le_card incl).trans (card_union_le _ _))
  have eq : exterior Γ Y y = exterior Γ X x := (exterior_pull Γ X g y).trans
    (congrArg (exterior Γ X) hg)
  omega

theorem product (d n m : ℕ) (u : d ≤ n + m) (a : 116 ≤ n) (b : 116 ≤ m) :
    58 * d ≤ n * m := by
  have h := Nat.mul_le_mul_right m a
  have k := Nat.mul_le_mul_left n b
  omega

theorem boundary (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 679 ≤ degree Γ v) {T : Finset V} (ht : Both T) :
    58 * degree Γ v ≤ bd Γ T := by
  obtain ⟨X,a⟩ := atom Γ ht
  apply le_trans _ (a.min_bd _ ht)
  by_cases big : 130 ≤ X.card
  · obtain ⟨x,hx,y,hy,adj⟩ := crosses Γ conn a.both
    have large := exterior_large Γ thick vt a big hx hy adj
    have eq : bd Γ X = X.card * exterior Γ X x := by
      unfold bd
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun y h => constant_exterior Γ vt a big h hx
    rw [eq,degree_eq Γ vt v x]
    exact product _ _ _ (degree_le Γ x X) (by omega) large
  · have large := a.both.1
    have low : 58 * degree Γ v ≤ X.card * (degree Γ v - X.card) := by
      have h := Nat.mul_le_mul_right (degree Γ v - X.card - 65) large
      have hd : 65 ≤ degree Γ v - X.card := by omega
      rw [Nat.mul_sub, Nat.mul_sub X.card] at h
      rw [mul_comm X.card 65] at h
      have u := Nat.mul_le_mul_left X.card hd
      have w := Nat.mul_le_mul_left 65 hd
      rw [mul_comm X.card 65] at u
      omega
    apply low.trans
    unfold bd
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    have := degree_le Γ x X
    rw [degree_eq Γ vt v x]
    omega

variable {I : Type} [Fintype I] [DecidableEq I]
theorem many_blocked (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 679 ≤ degree Γ v) (f : V → I) (large : ∀ i, 65 ≤ (level f i).card)
    (two : 2 ≤ Fintype.card I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    29 * Fintype.card I ≤ B.card := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp two
  have bound (i : I) : 58 * degree Γ v ≤ bd Γ (level f i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    apply boundary Γ conn vt thick v high
    refine ⟨large i,(large j).trans (card_le_card ?_)⟩
    intro x hx
    exact mem_compl.mpr (fun k => hj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp k).2))
  have low := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at low
  have le := Nat.le_of_mul_le_mul_right (low.trans (sum_boundary Γ vt v f B h))
    (show 0 < degree Γ v by omega)
  omega


end
end Gillibert.General.Route
end

section
/-! # A blocked test would induce an impossibly cheap partition cut -/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {V A I : Type} [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (b : V → A) (W : Space (Tests A L)) (Y : Finset (Event Γ L))

theorem lifted (ob : Obstruction b W Y) :
    ∃ c : V → A, (∀ x ∉ L, c x = b x) ∧
      ∀ x ∉ blocked Y ∪ stranded Y, ∀ y ∉ blocked Y ∪ stranded Y,
        Γ.Adj x y → profile W (c x) = profile W (c y) := by
  have pick (x : V) : ∃ u, (x ∉ L → u = x) ∧
      (x ∈ L → x ∉ stranded Y → u ∉ L ∧ u ∉ blocked Y ∧ Γ.Adj u x) := by
    by_cases h : x ∈ L
    · by_cases s : x ∈ stranded Y
      · exact ⟨x,fun _ => rfl,fun _ k => (k s).elim⟩
      rw [mem_stranded] at s
      have := not_and.mp s h
      push Not at this
      obtain ⟨u,hu⟩ := this
      exact ⟨u,fun k => (k h).elim,fun _ _ => hu⟩
    exact ⟨x,fun _ => rfl,fun k => (h k).elim⟩
  choose u hu using pick
  refine ⟨b ∘ u,fun x hx => congrArg b ((hu x).1 hx),?_⟩
  intro x hx y hy adj
  rw [mem_union,not_or] at hx hy
  simp only [Function.comp_apply]
  by_cases a : x ∈ L
  · obtain ⟨xo,xf,xa⟩ := (hu x).2 a hx.2
    by_cases d : y ∈ L
    · obtain ⟨yo,yf,ya⟩ := (hu y).2 d hy.2
      exact short_join b W Y ob xo xf yo yf [x,y] (by simp)
        (by simp [a,d]) (by simp [hx.1,hy.1]) (by simp [adj.ne])
        (by simp [xa,adj,ya.symm])
    rw [(hu y).1 d]
    exact short_join b W Y ob xo xf d hy.1 [x] (by simp) (by simp [a])
      (by simp [hx.1]) (by simp) (by simp [xa,adj])
  rw [(hu x).1 a]
  by_cases d : y ∈ L
  · obtain ⟨yo,yf,ya⟩ := (hu y).2 d hy.2
    exact short_join b W Y ob a hx.1 yo yf [y] (by simp) (by simp [d])
      (by simp [hy.1]) (by simp) (by simp [adj,ya.symm])
  rw [(hu y).1 d]
  exact short_join b W Y ob a hx.1 d hy.1 [] (by simp) (by simp)
    (by simp) (by simp) (by simpa using adj)

variable [Fintype V] [Fintype A] [DecidableEq A]

theorem enough (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 679 ≤ Cut.degree Γ v) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 680 ≤ C.card) (sp : Sparse Γ L) (large : Large L b) :
    Conflict.Plenty (constraints (Γ := Γ) (L := L) b) Safe 2 := by
  intro W Y size
  by_contra no
  have ob : Obstruction b W Y := by
    intro e ok
    by_contra bad
    exact no ⟨e,bad,ok⟩
  have pay := missed_bound b W Y ob vt C cl big sp
  have low := stranded_bound Y vt C cl big sp
  obtain ⟨c,agrees,respect⟩ := lifted b W Y ob
  let I := Set.range (profile W)
  let σ : A → I := Set.rangeFactorization (profile W)
  let _ : Fintype I := Fintype.ofFinite _
  have surj : Function.Surjective σ := Set.rangeFactorization_surjective
  have rank := dim W σ surj (fun _ _ h => congrArg Subtype.val h)
  have many : ∀ i, 65 ≤ (Cut.level (σ ∘ c) i).card := by
    intro i
    obtain ⟨a,rfl⟩ := surj i
    apply (large a).trans
    apply card_le_card
    intro x hx
    obtain ⟨out,eq⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,congrArg σ ((agrees x out).trans eq)⟩
  have le := many_blocked Γ conn vt thick v high (σ ∘ c) many (by omega)
    (blocked Y ∪ stranded Y) (fun x hx y hy h => Subtype.ext (respect x hx y hy h))
  have := small Y
  have := card_union_le (blocked Y) (stranded Y)
  omega


end
end Gillibert.General.Route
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
/-! # Subdivide each auxiliary Euler edge into as many edges as its list of labels -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

variable {E A : Type} (n : E → ℕ) (l r : E → A)

abbrev Step := Σ e, Fin (n e + 1)
abbrev Joint (A : Type) := A ⊕ Σ e, Fin (n e)

def start : Step n → Joint n A :=
  fun p => Fin.cons (α := fun _ => Joint n A) (.inl (l p.1)) (fun i => .inr ⟨p.1,i⟩) p.2
def stop : Step n → Joint n A :=
  fun p => Fin.snoc (α := fun _ => Joint n A) (fun i => .inr ⟨p.1,i⟩) (.inl (r p.1)) p.2

@[simp] theorem start_zero (e : E) : start n l ⟨e,0⟩ = .inl (l e) := by
  simp [start]
@[simp] theorem stop_last (e : E) : stop n r ⟨e,Fin.last _⟩ = .inl (r e) := by
  simp [stop]
@[simp] theorem start_succ (e : E) (i : Fin (n e)) :
    start n l ⟨e,i.succ⟩ = .inr ⟨e,i⟩ := by simp [start]
@[simp] theorem stop_prev (e : E) (i : Fin (n e)) :
    stop n r ⟨e,i.castSucc⟩ = .inr ⟨e,i⟩ := by simp [stop]

theorem linkage (h : Linked l r) : Linked (start n l) (stop n r) := by
  intro f hf
  have eq (e : E) (i : Fin (n e + 1)) : f (start n l ⟨e,i⟩) = f (.inl (l e)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => rw [hf,stop_prev] at ih; rwa [start_succ]
  have same := h (fun a => f (.inl a)) (fun e => by
    have := eq e (Fin.last _)
    rw [hf,stop_last] at this
    exact this.symm)
  have reduce (x : Joint n A) : ∃ a : A, f x = f (.inl a) := by
    rcases x with a|⟨e,i⟩
    · exact ⟨_,rfl⟩
    exact ⟨l e,by simpa using eq e i.succ⟩
  intro x y
  obtain ⟨a,ha⟩ := reduce x
  obtain ⟨b,hb⟩ := reduce y
  exact ha.trans ((same a b).trans hb.symm)

theorem balance [Fintype E] (h : Balanced l r) : Balanced (start n l) (stop n r) := by
  intro f
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (h (fun a => f (.inl a)))
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib,Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i => f (stop n r ⟨e,i⟩))]
  simp only [start_zero,stop_last,start_succ,stop_prev]
  rw [add_assoc,← add_assoc (∑ i : Fin (n e), f (.inr ⟨e,i⟩)),bit_add,zero_add]

theorem end_touch (a : A) (p : Step n) (h : Touch (start n l) (stop n r) p (.inl a)) :
    (p.2 = 0 ∧ l p.1 = a) ∨ (p.2 = Fin.last _ ∧ r p.1 = a) := by
  rcases p with ⟨e,i⟩
  rcases h with h|h
  · cases i using Fin.cases with
    | zero => exact Or.inl ⟨rfl,Sum.inl.inj ((start_zero n l e).symm.trans h)⟩
    | succ i => simp at h
  · cases i using Fin.lastCases with
    | last => exact Or.inr ⟨rfl,Sum.inl.inj ((stop_last n r e).symm.trans h)⟩
    | cast i => simp at h

theorem inner_touch (e : E) (j : Fin (n e)) (p : Step n)
    (h : Touch (start n l) (stop n r) p (.inr ⟨e,j⟩)) :
    p = ⟨e,j.castSucc⟩ ∨ p = ⟨e,j.succ⟩ := by
  rcases p with ⟨d,i⟩
  rcases h with h|h
  · cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      obtain ⟨eq,he⟩ := Sigma.mk.inj (Sum.inr.inj ((start_succ n l d i).symm.trans h))
      subst d
      rw [eq_of_heq he]
      exact Or.inr rfl
  · cases i using Fin.lastCases with
    | last => simp at h
    | cast i =>
      obtain ⟨eq,he⟩ := Sigma.mk.inj (Sum.inr.inj ((stop_prev n r d i).symm.trans h))
      subst d
      rw [eq_of_heq he]
      exact Or.inl rfl


end
end Gillibert.General.Route
end

section
/-! # Lifting an auxiliary Euler tour to an ordering of the original labels -/
namespace Gillibert.General.Route
open Gillibert.Clique
open scoped Classical
noncomputable section

variable {V A E : Type} [DecidableEq V] [Nonempty V] [Fintype E]
    {Γ : SimpleGraph V} {L : Finset V} (b : V → A) (l r : E → V)

theorem path_of_steps (rooms : Rooms Γ L b) (front : ∀ e, l e ∉ L) (back : ∀ e, r e ∉ L)
    (link : Linked (b ∘ l) (b ∘ r)) (even : Balanced (b ∘ l) (b ∘ r))
    (n : E → ℕ) (u : Step n → V) (bij : Function.Bijective u)
    (hl : ∀ e, u ⟨e,0⟩ = l e) (hr : ∀ e, u ⟨e,Fin.last _⟩ = r e)
    (adj : ∀ e (i : Fin (n e)), Γ.Adj (u ⟨e,i.castSucc⟩) (u ⟨e,i.succ⟩)) :
    ∃ (v w : V) (p : Γ.Walk v w), p.IsHamiltonian := by
  let f := start n (b ∘ l)
  let g := stop n (b ∘ r)
  have : Nonempty (Step n) := ⟨(bij.2 (Classical.arbitrary V)).choose⟩
  obtain ⟨_,s,hs,ns,cover⟩ := euler (linkage n _ _ link) (balance n _ _ even)
  have all (v : V) : v ∈ s.map u := by
    obtain ⟨i,rfl⟩ := bij.2 v
    exact List.mem_map.mpr ⟨i,cover i,rfl⟩
  refine path_of_order _ (List.ne_nil_of_mem (all (Classical.arbitrary V))) ?_
    (ns.map bij.1) all
  rw [List.isChain_map]
  apply hs.chain _ ns
  intro a i j hi hj ne
  rcases a with x|⟨e,k⟩
  · have place (p : Step n) (hp : Touch f g p (.inl x)) : u p ∉ L ∧ b (u p) = x := by
      rcases p with ⟨e,k⟩
      rcases end_touch n (b ∘ l) (b ∘ r) x _ hp with ⟨h,h'⟩|⟨h,h'⟩
      · change k = 0 at h
        rw [h,hl]
        exact ⟨front _,h'⟩
      · change k = Fin.last _ at h
        rw [h,hr]
        exact ⟨back _,h'⟩
    obtain ⟨il,ix⟩ := place i hi
    obtain ⟨jl,jx⟩ := place j hj
    exact rooms _ il _ jl (ix.trans jx.symm) (bij.1.ne ne)
  · rcases inner_touch n (b ∘ l) (b ∘ r) e k _ hi with rfl|rfl <;>
      rcases inner_touch n (b ∘ l) (b ∘ r) e k _ hj with rfl|rfl
    · contradiction
    · exact adj e k
    · exact (adj e k).symm
    · contradiction

theorem path_of_lists (rooms : Rooms Γ L b) (front : ∀ e, l e ∉ L) (back : ∀ e, r e ∉ L)
    (link : Linked (b ∘ l) (b ∘ r)) (even : Balanced (b ∘ l) (b ∘ r))
    (s : E → List V) (first : ∀ e, (s e).head? = some (l e))
    (last : ∀ e, (s e).getLast? = some (r e))
    (chain : ∀ e, (s e).IsChain Γ.Adj)
    (nd : ∀ e, (s e).Nodup)
    (sep : ∀ e d, ∀ x ∈ s e, x ∈ s d → e = d)
    (cover : ∀ x, ∃ e, x ∈ s e) :
    ∃ (v w : V) (p : Γ.Walk v w), p.IsHamiltonian := by
  have pos (e : E) : 0 < (s e).length := by
    have := first e
    cases h : s e <;> simp [h] at this ⊢
  let n := fun e => (s e).length - 1
  have len (e : E) : n e + 1 = (s e).length := Nat.sub_add_cancel (pos e)
  let k := fun e => finCongr (len e)
  let u := fun p : Step n => (s p.1).get (k p.1 p.2)
  have mem (p : Step n) : u p ∈ s p.1 := List.get_mem _ _
  apply path_of_steps b l r rooms front back link even n u
  · constructor
    · rintro ⟨e,i⟩ ⟨d,j⟩ h
      have he : e = d := sep e d _ (mem ⟨e,i⟩) (h.symm ▸ mem ⟨d,j⟩)
      subst d
      have hj : i = j := (k e).injective ((nd e).get_inj_iff.mp h)
      rw [hj]
    · intro v
      obtain ⟨e,he⟩ := cover v
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
      obtain ⟨j,rfl⟩ := (k e).surjective i
      exact ⟨⟨e,j⟩,hi⟩
  · intro e
    have := first e
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (pos e)] at this
    exact Option.some.inj this
  · intro e
    have := last e
    have he := pos e
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  · intro e i
    exact (chain e).getElem i.val (by have := len e; omega)


end
end Gillibert.General.Route
end

section
/-! # Retaining mandatory edges and adding unused packed vertices as loops -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

variable {V A E : Type} [Fintype E]

theorem active (c : E → Bool) (l r : E → A)
    (link : ∀ i, LinkedBy c l r i) :
    ∃ (D : E → Prop) (_ : DecidablePred D), (∀ e, c e = false → D e) ∧
      Linked (l ∘ (Subtype.val : Subtype D → E)) (r ∘ Subtype.val) ∧
      Balanced (l ∘ (Subtype.val : Subtype D → E)) (r ∘ Subtype.val) := by
  obtain ⟨a,ha⟩ := parity_correction c l r (link true)
  let D := fun e => ¬(c e = true ∧ a e = 0)
  have keep (e : E) (he : c e = false) : D e := by simp [D,he]
  refine ⟨D,inferInstance,keep,?_,?_⟩
  · intro f hf
    apply link false f
    intro e he
    exact hf ⟨e,keep e he⟩
  · intro f
    let w := fun e => if D e then f (l e) + f (r e) else 0
    have outs : ∀ e ∉ Set.range (@Subtype.val E D), w e = 0 := by
      intro e he
      have h : ¬ D e := fun k => he ⟨⟨e,k⟩,rfl⟩
      simp only [w,if_neg h]
    refine Eq.trans (Fintype.sum_of_injective (@Subtype.val E D) Subtype.val_injective _ w outs
      (fun e => (if_pos e.property).symm)) ?_
    rw [← ha f]
    apply sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [w,D,he,hz]
      · simp [w,D,he,bit_nonzero _ hz]
    · simp [w,D,he]

variable [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} {L : Finset V} (b : V → A) (l r : E → V)

theorem path_of_partial (rooms : Rooms Γ L b) (front : ∀ e, l e ∉ L) (back : ∀ e, r e ∉ L)
    (link : Linked (b ∘ l) (b ∘ r)) (even : Balanced (b ∘ l) (b ∘ r))
    (s : E → List V) (first : ∀ e, (s e).head? = some (l e))
    (last : ∀ e, (s e).getLast? = some (r e))
    (chain : ∀ e, (s e).IsChain Γ.Adj)
    (nd : ∀ e, (s e).Nodup)
    (sep : ∀ e d, ∀ x ∈ s e, x ∈ s d → e = d)
    (cover : ∀ x ∈ L, ∃ e, x ∈ s e) :
    ∃ (v w : V) (p : Γ.Walk v w), p.IsHamiltonian := by
  let U := {x : V // ∀ e, x ∉ s e}
  let l' : E ⊕ U → V := Sum.elim l Subtype.val
  let r' : E ⊕ U → V := Sum.elim r Subtype.val
  let t : E ⊕ U → List V := Sum.elim s (fun u => [u.val])
  have out (u : U) : u.val ∉ L := by
    intro h
    obtain ⟨e,he⟩ := cover _ h
    exact u.property e he
  refine path_of_lists b l' r' rooms ?_ ?_ ?_ ?_ t ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (e|u)
    · exact front e
    · exact out u
  · rintro (e|u)
    · exact back e
    · exact out u
  · exact fun f hf => link f (fun e => hf (.inl e))
  · intro f
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply,l',r',Sum.elim_inl,Sum.elim_inr,bit_add,sum_const_zero,add_zero]
    exact even f
  · rintro (e|u)
    · exact first e
    · rfl
  · rintro (e|u)
    · exact last e
    · rfl
  · rintro (e|u)
    · exact chain e
    · simp [t]
  · rintro (e|u)
    · exact nd e
    · simp [t]
  · rintro (e|u) (d|w) x hx hy <;> simp only [t,Sum.elim_inl,Sum.elim_inr,List.mem_singleton] at hx hy
    · exact congrArg Sum.inl (sep _ _ x hx hy)
    · exact (w.property e (hy ▸ hx)).elim
    · exact (u.property d (hx ▸ hy)).elim
    · exact congrArg Sum.inr (Subtype.ext (hx.symm.trans hy))
  · intro x
    by_cases h : ∀ e, x ∉ s e
    · exact ⟨.inr ⟨x,h⟩,by simp [t]⟩
    push Not at h
    obtain ⟨e,he⟩ := h
    exact ⟨.inl e,he⟩


end
end Gillibert.General.Route
end

section
/-! # Use a reserved edge precisely when its residual vertex is still absent -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

variable {V A E : Type} [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (v : E → Event Γ L) (owner : ↥L → E)

def Needed (e : E) (z : ↥L) := owner z = e ∧ ∀ d, z.val ∉ (v d).support

def line (e : E) : List V :=
  if h : ∃ z, Needed v owner e z then [(v e).l,h.choose.val,(v e).r]
  else (v e).l :: ((v e).middle ++ [(v e).r])

theorem first_line (e : E) : (line v owner e).head? = some (v e).l := by
  unfold line
  split <;> rfl

theorem last_line (e : E) : (line v owner e).getLast? = some (v e).r := by
  unfold line
  split
  · rfl
  · change (((v e).l :: (v e).middle) ++ [(v e).r]).getLast? = _
    rw [List.getLast?_append]; rfl

theorem chains (ho : ∀ z, (v (owner z)).ask = some z) (e : E) :
    (line v owner e).IsChain Γ.Adj := by
  unfold line
  split
  · rename_i h
    have eq := h.choose_spec.1
    have he := (v e).reserve _ (eq ▸ ho h.choose)
    simp [he.2.2.1,he.2.2.2]
  · exact (v e).along

theorem clean_line (e : E) : (line v owner e).Nodup := by
  have ne := (v e).distinct
  unfold line
  split
  · rename_i h
    have hl : (v e).l ≠ h.choose.val := fun he => (v e).outL (he.symm ▸ h.choose.property)
    have hr : h.choose.val ≠ (v e).r := fun he => (v e).outR (he ▸ h.choose.property)
    simp [hl,hr,ne]
  · have hl : (v e).l ∉ (v e).middle := fun h => (v e).outL ((v e).inside _ h)
    have hr : (v e).r ∉ (v e).middle := fun h => (v e).outR ((v e).inside _ h)
    simp [List.nodup_append,hl,ne,(v e).clean]
    exact fun a ha he => hr (he ▸ ha)

theorem line_mem (ho : ∀ z, (v (owner z)).ask = some z) (e : E) (x : V) :
    x ∈ line v owner e ↔ x ∈ (v e).support ∨ ∃ z, Needed v owner e z ∧ x = z.val := by
  rw [mem_support]
  unfold line
  split
  · rename_i h
    have eq := h.choose_spec.1
    have he := ho h.choose
    rw [eq] at he
    have ex : (∃ z, Needed v owner e z ∧ x = z.val) ↔ x = h.choose.val := by
      refine ⟨?_,fun hx => ⟨_,h.choose_spec,hx⟩⟩
      rintro ⟨z,hz,rfl⟩
      have ez : (v e).ask = some z := hz.1 ▸ ho z
      exact congrArg Subtype.val (Option.some.inj (ez.symm.trans he))
    rw [ex,((v e).reserve _ he).2.1]
    simp [or_assoc,or_comm]
  · rename_i h
    push Not at h
    simp [h,or_comm]

theorem separate (ho : ∀ z, (v (owner z)).ask = some z)
    (free : ∀ e d, e ≠ d → Safe (v e) (v d)) :
    ∀ e d, ∀ x ∈ line v owner e, x ∈ line v owner d → e = d := by
  intro e d x hx hy
  rw [line_mem v owner ho] at hx hy
  rcases hx with hx|⟨z,hz,rfl⟩ <;> rcases hy with hy|⟨w,hw,eq⟩
  · exact by_contra (fun hn => disjoint_left.mp (free e d hn) hx hy)
  · exact (hw.2 e (eq ▸ hx)).elim
  · exact (hz.2 d hy).elim
  · exact hz.1.symm.trans ((congrArg owner (Subtype.ext eq)).trans hw.1)

theorem covered (ho : ∀ z, (v (owner z)).ask = some z) (x : V) (hx : x ∈ L) :
    ∃ e, x ∈ line v owner e := by
  by_cases h : ∃ d, x ∈ (v d).support
  · obtain ⟨d,hd⟩ := h
    exact ⟨d,(line_mem v owner ho d x).mpr (.inl hd)⟩
  push Not at h
  let z : ↥L := ⟨x,hx⟩
  exact ⟨owner z,(line_mem v owner ho _ _).mpr (.inr ⟨z,⟨rfl,h⟩,rfl⟩)⟩


end
end Gillibert.General.Route
end

section
/-! # A Hamilton path from a large clique and a local clique condition

Pack 65-cliques greedily. Simultaneously choose two connected families on
the packed cliques, and reserve one edge for each vertex left outside.
Connections may already include one or two outside vertices. Retain one
connected family and every reservation, and use the other family to fix
parities. Each outside vertex still unused subdivides its reserved edge.
-/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

namespace Route
variable {V A : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [Nonempty A] {Γ : SimpleGraph V} {L : Finset V}

theorem construct (b : V → A) (rooms : Rooms Γ L b)
    (many : Conflict.Plenty (constraints (Γ := Γ) (L := L) b) Safe 2) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨F,free,low⟩ := Conflict.select _ _ (fun _ _ h => h.symm) many
  obtain ⟨D,dec,keep,link,even⟩ := active _ _ _ (linked b low)
  let v : Subtype D → Event Γ L := fun e => e.val.val
  have reserved (z : ↥L) : ∃ e, (v e).ask = some z := by
    obtain ⟨a,ha,eq⟩ := demands b low z
    exact ⟨⟨⟨a,ha⟩,keep ⟨a,ha⟩ (a.reserve z eq).1⟩,eq⟩
  choose owner ho using reserved
  have safe (e d : Subtype D) (ne : e ≠ d) : Safe (v e) (v d) :=
    free _ e.val.property _ d.val.property (fun h => ne (Subtype.ext (Subtype.ext h)))
  exact path_of_partial b (fun e => (v e).l) (fun e => (v e).r) rooms
    (fun e => (v e).outL) (fun e => (v e).outR) link even
    (line v owner) (first_line v owner) (last_line v owner)
    (chains v owner ho) (clean_line v owner)
    (separate v owner ho safe) (covered v owner ho)

end Route

theorem path_of_routes {V : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Route.Thick Γ)
    (C : Finset V) (cl : Pack.Complete Γ C) (big : 680 ≤ C.card) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have : Nonempty V := ⟨v⟩
  have high := Cut.wide_degree Γ cl hv
  obtain ⟨A,ft,ne,de,L,b,sp,rooms,large⟩ := Route.pack Γ C cl big
  exact Route.construct b rooms (Route.enough b conn vt thick v (by omega) C cl big sp large)

theorem route_tags {G : Type} [Group G] [Finite G] {S : Set G}
    (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (h : 680 ≤ Nat.card S) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ : Fintype (Vertex G S) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  let C := fun x : G => univ.image (fun s : S => point s x)
  have size (x : G) : 680 ≤ (C x).card := by
    have inj : Function.Injective (fun s : S => point s x) :=
      fun _ _ he => congrArg Sigma.fst he
    simpa only [C,card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card] using h
  have cl (x : G) : Pack.Complete (gGraph G S) (C x) := by
    intro v hv w hw ne
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    exact adj_pt _ _ _ (fun he => ne (he ▸ rfl))
  refine path_of_routes conn vt ?_ _ (cl 1) (size 1)
  rintro ⟨s,a⟩ ⟨t,b⟩ ⟨_,x,hx,hy⟩
  change Quotient.mk _ x = a at hx
  change Quotient.mk _ x = b at hy
  subst a b
  exact ⟨C x,mem_image.mpr ⟨s,mem_univ _,rfl⟩,mem_image.mpr ⟨t,mem_univ _,rfl⟩,
    cl x,le_trans (by decide) (size x)⟩


end
end Gillibert.General
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Pack
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

theorem greedy (U : Finset V) :
    ∃ a : V → Finset V,
      (∀ x ∈ U, x ∈ a x ∧ a x ⊆ U ∧ Complete Γ (a x) ∧ ∀ y ∈ a x, a y = a x) ∧
      ∀ C ⊆ U, Complete Γ C → ∀ p : ℕ, 0 < p → (C.filter (fun v => (a v).card < p)).card < p := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    swap
    · refine ⟨fun _ => ∅,?_,?_⟩
      · simp [not_nonempty_iff_eq_empty.mp ne]
      intro C sub _ p hp
      exact lt_of_le_of_lt ((card_filter_le _ _).trans (card_le_card sub))
        (by rwa [not_nonempty_iff_eq_empty.mp ne,card_empty])
    obtain ⟨x,hx⟩ := ne
    let T := {D : Finset V // D ⊆ U ∧ Complete Γ D}
    have : Nonempty T := ⟨⟨{x},singleton_subset_iff.mpr hx,by
      intro v hv w hw h
      rw [mem_singleton.mp hv,mem_singleton.mp hw] at h
      contradiction⟩⟩
    obtain ⟨⟨D,sub,cl⟩,best⟩ := Finite.exists_max (fun t : T => t.val.card)
    have max (C : Finset V) (sc : C ⊆ U) (hc : Complete Γ C) : C.card ≤ D.card :=
      best ⟨C,sc,hc⟩
    have dn : D.Nonempty := by
      obtain ⟨t⟩ := this
      have l := max {x} (singleton_subset_iff.mpr hx) (by
        intro v hv w hw h
        rw [mem_singleton.mp hv,mem_singleton.mp hw] at h
        contradiction)
      exact card_pos.mp (by simpa using l)
    have lt : U \ D ⊂ U := by
      refine ⟨sdiff_subset,fun e => ?_⟩
      obtain ⟨v,hv⟩ := dn
      exact (mem_sdiff.mp (e (sub hv))).2 hv
    obtain ⟨b,hb,sp⟩ := ih _ lt
    let a := fun v => if v ∈ D then D else b v
    refine ⟨a,?_,?_⟩
    · intro v hv
      by_cases vd : v ∈ D
      · rw [show a v = D from if_pos vd]
        exact ⟨vd,sub,cl,fun y hy => if_pos hy⟩
      rw [show a v = b v from if_neg vd]
      obtain ⟨m,s,h,e⟩ := hb v (mem_sdiff.mpr ⟨hv,vd⟩)
      exact ⟨m,s.trans sdiff_subset,h,fun y hy =>
        (if_neg (mem_sdiff.mp (s hy)).2).trans (e y hy)⟩
    intro C sc hc p hp
    by_cases big : D.card < p
    · exact lt_of_le_of_lt ((card_filter_le _ _).trans (max C sc hc)) big
    have incl : C \ D ⊆ U \ D := by
      intro v h
      exact mem_sdiff.mpr ⟨sc (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have h := sp (C \ D) incl (fun _ hx _ hy => hc _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1) p hp
    refine lt_of_le_of_lt (card_le_card ?_) h
    intro v hv
    obtain ⟨m,le⟩ := mem_filter.mp hv
    have vd : v ∉ D := by
      intro k
      rw [show a v = D from if_pos k] at le
      exact big le
    rw [show a v = b v from if_neg vd] at le
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,vd⟩,le⟩

def Graded (L : Finset V) (size : V → ℕ) :=
  (∀ U, Complete Γ U → ∀ p, 10 ≤ p → (U.filter (fun x => size x < p)).card < p) ∧
  ∀ x, x ∈ L ↔ size x < 10

def Full {A : Type} (L : Finset V) (size : V → ℕ) (b : V → A) :=
  ∀ i, ∃ U : Finset V, 10 ≤ U.card ∧ ∀ x ∈ U, x ∉ L ∧ b x = i ∧ size x = U.card

theorem graded (C : Finset V) (hc : Complete Γ C) (k : 81 ≤ C.card) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (L : Finset V)
      (size : V → ℕ) (b : V → A), Graded Γ L size ∧ Route.Rooms Γ L b ∧ Full L size b := by
  obtain ⟨a,good,sparse⟩ := greedy Γ univ
  let size := fun x => (a x).card
  let L := univ.filter (fun x => size x < 10)
  let A := {D : Finset V // D ∈ Set.range a ∧ 10 ≤ D.card}
  have : Nonempty A := by
    by_contra hn
    have e : C.filter (fun v => (a v).card < 10) = C := by
      apply filter_true_of_mem
      intro v _
      by_contra! h
      exact hn ⟨⟨a v,⟨v,rfl⟩,h⟩⟩
    have l := sparse _ (subset_univ C) hc 10 (by decide)
    rw [e] at l
    omega
  have pick (x : V) : ∃ t : A, x ∉ L → t.val = a x := by
    by_cases h : x ∈ L
    · exact ⟨Classical.arbitrary A,fun e => (e h).elim⟩
    exact ⟨⟨a x,⟨x,rfl⟩,by simpa [L,size] using h⟩,fun _ => rfl⟩
  choose b hb using pick
  refine ⟨A,Fintype.ofFinite _,this,inferInstance,L,size,b,⟨?_,?_⟩,?_,?_⟩
  · exact fun U h p hp => sparse _ (subset_univ U) h p (by omega)
  · simp [L]
  · intro x hx y hy he ne
    have e := (hb x hx).symm.trans ((congrArg Subtype.val he).trans (hb y hy))
    exact (good x (mem_univ _)).2.2.1 _ (good x (mem_univ _)).1 _
      (by rw [e];exact (good y (mem_univ _)).1) ne
  intro i
  obtain ⟨D,⟨x,rfl⟩,l⟩ := i
  refine ⟨a x,l,?_⟩
  intro y hy
  have ey := (good x (mem_univ _)).2.2.2 y hy
  have o : y ∉ L := by simp [L,size,ey,l]
  exact ⟨o,Subtype.ext ((hb y o).trans ey),congrArg Finset.card ey⟩

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Pack
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

def cost (n : ℕ) :=
  (if 14 ≤ n then 22 else 0) + (if 18 ≤ n then 13 else 0) + (if 24 ≤ n then 11 else 0) +
  (if 33 ≤ n then 9 else 0) + (if 45 ≤ n then 7 else 0) + (if 62 ≤ n then 5 else 0)

theorem cost_low (n : ℕ) : cost n ≤ 80 := by unfold cost; split_ifs <;> omega
theorem cost_high {n : ℕ} (h : 10 ≤ n) : 800 ≤ n * (80 - cost n) := by
  unfold cost; split_ifs <;> omega

variable {V A I : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    {L : Finset V} (size : V → ℕ) (B : Finset V)

def tall (p : ℕ) := B.filter (fun v => p ≤ size v)
def totalCost := ∑ x ∈ B, cost (size x)

theorem expand :
    totalCost size B = (tall size B 14).card*22 + (tall size B 18).card*13 +
      (tall size B 24).card*11 + (tall size B 33).card*9 +
      (tall size B 45).card*7 + (tall size B 62).card*5 := by
  simp only [totalCost,cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,tall]

theorem dead [Fintype I] [DecidableEq I] {b : V → A} (h : Full L size b)
    (f : V → I) (σ : A → I) (sur : Function.Surjective σ)
    (eq : ∀ x ∉ L, f x = σ (b x)) (T : Finset V) (incl : T \ L ⊆ B) :
    800 * (Tᶜ.image f)ᶜ.card + totalCost size B ≤ 80 * B.card := by
  let w := fun x => 80 - cost (size x)
  have pay : 800 * (Tᶜ.image f)ᶜ.card ≤ ∑ x ∈ B, w x := by
    have big (i : I) (hi : i ∈ (Tᶜ.image f)ᶜ) : 800 ≤ ∑ x ∈ B.filter (fun x => f x = i), w x := by
      obtain ⟨a,rfl⟩ := sur i
      obtain ⟨U,hu,fill⟩ := h a
      have sub : U ⊆ B.filter (fun x => f x = σ a) := by
        intro x hx
        obtain ⟨o,r,_⟩ := fill x hx
        have g : f x = σ a := (eq x o).trans (congrArg σ r)
        have t : x ∈ T := by
          by_contra n
          exact mem_compl.mp hi (mem_image.mpr ⟨x,mem_compl.mpr n,g⟩)
        exact mem_filter.mpr ⟨incl (mem_sdiff.mpr ⟨t,o⟩),g⟩
      refine le_trans ?_ (sum_le_sum_of_subset sub)
      have e : ∑ x ∈ U, w x = U.card * (80-cost U.card) := by
        calc
          _ = ∑ _x ∈ U, (80-cost U.card) := sum_congr rfl fun x hx => by
            simp only [w,(fill _ hx).2.2]
          _ = _ := by rw [sum_const,smul_eq_mul]
      exact (cost_high hu).trans e.ge
    have y := (sum_le_sum big).trans (sum_le_sum_of_subset (subset_univ _))
    rw [sum_fiberwise,sum_const,smul_eq_mul,mul_comm] at y
    exact y
  apply le_trans (Nat.add_le_add_right pay _)
  rw [totalCost,← sum_add_distrib]
  have z (x : V) : w x + cost (size x) = 80 := Nat.sub_add_cancel (cost_low _)
  simp only [z,sum_const,smul_eq_mul,mul_comm,le_refl]

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Pack
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} {size : V → ℕ} {L : Finset V}

theorem credit (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) (p : ℕ) (hp : 10 ≤ p) :
    (81 - p) * M.card ≤ 9 * (tall size B p).card := by
  refine average Γ vt C (card_pos.mp (by omega)) M (tall size B p) _ _ ?_
  intro g
  let U := univ.filter (fun v => g v ∈ C)
  have complete : Complete Γ U := by
    intro x hx y hy ne
    exact g.map_adj_iff.mp (cl _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (g.injective.ne ne))
  have card : U.card = C.card := by
    apply card_bij (fun v _ => g v)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ he => g.injective he
    · intro w hw
      obtain ⟨v,rfl⟩ := g.surjective w
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  let X := M.filter (fun v => g v ∈ C)
  have cap : (U ∩ L).card ≤ 9 := by
    have e : U ∩ L = U.filter (fun x => size x < 10) := by
      ext x
      simp only [mem_inter,mem_filter,sp.2 x]
    rw [e]
    exact Nat.le_of_lt_succ (sp.1 _ complete 10 (by decide))
  have few : X.card ≤ 9 := by
    apply le_trans _ cap
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      sub (mem_filter.mp h).1⟩
  by_cases ne : X.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hu : z ∈ U := mem_filter.mpr ⟨mem_univ _,hc⟩
    let W := (U \ L) \ B
    have one : W.card ≤ 1 := by
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨h₅,h₆⟩ := mem_sdiff.mp hy
      obtain ⟨h₇,h₈⟩ := mem_sdiff.mp h₅
      exact failed z hm x h₄ h₂ y h₈ h₆
        (complete _ h₃ _ hu (fun e => h₄ (e.symm ▸ sub hm)))
        (complete _ hu _ h₇ (fun e => h₈ (e ▸ sub hm))) (complete _ h₃ _ h₇ ne)
    let D := U.filter (fun v => size v < p)
    have capD : D.card < p := sp.1 U complete p hp
    have incl : U ⊆ W ∪ D ∪ (tall size B p).filter (fun v => g v ∈ C) := by
      intro v hv
      by_cases vd : size v < p
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv,vd⟩))
      by_cases vb : v ∈ B
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨vb,le_of_not_gt vd⟩,(mem_filter.mp hv).2⟩)
      have out : v ∉ L := fun e => vd ((sp.2 _ |>.mp e).trans_le hp)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,out⟩,vb⟩))
    have capU := (card_le_card incl).trans (card_union_le _ _)
    have := card_union_le W D
    change (81 - p) * X.card ≤ _
    rw [mul_comm 9]
    exact Nat.mul_le_mul (by omega) few
  · change (81 - p) * X.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem paid (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) :
    410 * M.card ≤ totalCost size B := by
  rw [expand]
  have h := credit vt C cl big sp M B sub failed
  have := h 14 (by decide)
  have := h 18 (by decide)
  have := h 24 (by decide)
  have := h 33 (by decide)
  have := h 45 (by decide)
  have := h 62 (by decide)
  omega

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

def touches (X : Finset V) (g : Γ ≃g Γ) : ℕ := if ∃ v ∈ C, g v ∈ X then 1 else 0
def count (X : Finset V) := ∑ g, touches Γ C X g
def score (X : Finset V) :=
  Fintype.card V ^ 2 * count Γ C X +
  Fintype.card (Γ ≃g Γ) * (Fintype.card V - (C.card - 1)) * Xᶜ.card

structure Atom (X : Finset V) : Prop where
  ne : X.Nonempty
  best : ∀ Y : Finset V, Y.Nonempty → score Γ C X ≤ score Γ C Y
  least : ∀ Y : Finset V, Y.Nonempty → score Γ C Y ≤ score Γ C X → X.card ≤ Y.card

theorem atom (v : V) : ∃ X, Atom Γ C X := by
  let T := {X : Finset V // X.Nonempty}
  have : Nonempty T := ⟨{v},singleton_nonempty _⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun x : T => score Γ C x.val)
  let U := {X : Finset V // X.Nonempty ∧ score Γ C X ≤ score Γ C A}
  have : Nonempty U := ⟨A,ha,le_rfl⟩
  obtain ⟨⟨X,hx,h⟩,best⟩ := Finite.exists_min (fun x : U => x.val.card)
  exact ⟨X,hx,fun Y hy => h.trans (le ⟨Y,hy⟩),fun Y hy n => best ⟨Y,hy,n.trans h⟩⟩

theorem subcount (X Y : Finset V) :
    count Γ C (X ∩ Y) + count Γ C (X ∪ Y) ≤ count Γ C X + count Γ C Y := by
  rw [count,count,count,count,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  have union : (∃ v ∈ C, g v ∈ X ∪ Y) ↔ (∃ v ∈ C, g v ∈ X) ∨ ∃ v ∈ C, g v ∈ Y := by
    simp only [mem_union,and_or_left,exists_or]
  have inter : (∃ v ∈ C, g v ∈ X ∩ Y) → (∃ v ∈ C, g v ∈ X) ∧ ∃ v ∈ C, g v ∈ Y := by
    rintro ⟨v,hv,h⟩
    exact ⟨⟨v,hv,(mem_inter.mp h).1⟩,⟨v,hv,(mem_inter.mp h).2⟩⟩
  simp only [touches,union]
  by_cases a : ∃ v ∈ C, g v ∈ X ∩ Y
  · rw [if_pos a,if_pos (inter a).1,if_pos (inter a).2, if_pos (Or.inl (inter a).1)]
  · rw [if_neg a]
    by_cases b : ∃ v ∈ C, g v ∈ X
    · rw [if_pos b,if_pos (Or.inl b)]; omega
    · simp [b]

theorem subscore (X Y : Finset V) :
    score Γ C (X ∩ Y) + score Γ C (X ∪ Y) ≤ score Γ C X + score Γ C Y := by
  have comp : (X ∩ Y)ᶜ.card + (X ∪ Y)ᶜ.card = Xᶜ.card + Yᶜ.card := by
    rw [compl_inter,compl_union,card_union_add_card_inter]
  have low := Nat.mul_le_mul_left (Fintype.card V ^ 2) (subcount Γ C X Y)
  simp only [score]
  rw [add_add_add_comm,← mul_add _ (X ∩ Y)ᶜ.card,comp]
  simpa only [mul_add,add_assoc,add_comm,add_left_comm] using Nat.add_le_add_right low
    (Fintype.card (Γ ≃g Γ) * (Fintype.card V - (C.card - 1)) * (Xᶜ.card + Yᶜ.card))

theorem score_eq (X : Finset V) (g : Γ ≃g Γ) :
    score Γ C (pull Γ X g) = score Γ C X := by
  have c : count Γ C (pull Γ X g) = count Γ C X := by
    refine (sum_congr rfl fun h _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft g) (touches Γ C X))
    simp [touches,mem_pull]
    rfl
  rw [score,score,c,card_compl,card_pull,card_compl]

theorem blocks {X : Finset V} (h : Atom Γ C X) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  by_cases a : (X ∩ pull Γ X g).Nonempty
  · have low := subscore Γ C X (pull Γ X g)
    rw [score_eq] at low
    have le := h.best (X ∪ pull Γ X g) (h.ne.mono subset_union_left)
    have m := h.least _ a (by omega)
    have eq := eq_of_subset_of_card_le inter_subset_left m
    have sub : X ∩ pull Γ X g ⊆ pull Γ X g := inter_subset_right
    rw [eq] at sub
    exact .inl (eq_of_subset_of_card_le sub (card_pull Γ X g).le)
  exact .inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp a))

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

structure Orbit : Prop where
  complete : General.Pack.Complete Γ C
  edges : ∀ x y, Γ.Adj x y → ∃ f : Γ ≃g Γ, f x ∈ C ∧ f y ∈ C
  move : ∀ v ∈ C, ∃ f : Γ ≃g Γ, f v = v ∧ ∀ u ∈ C, u ≠ v → f u ∉ C

def freq (X : Finset V) (x : V) := ∑ g : Γ ≃g Γ, if g x ∈ X then 1 else 0
theorem freq_card (vt : IsVertexTransitive Γ) (X : Finset V) (x : V) :
    Fintype.card V * freq Γ X x = Fintype.card (Γ ≃g Γ) * X.card := by
  let w := fun u => if u ∈ X then 1 else 0
  have eq (z : V) : freq Γ X z = freq Γ X x := by
    obtain ⟨g,rfl⟩ := vt x z
    exact Equiv.sum_comp (Equiv.mulRight g) (fun f : Γ ≃g Γ => w (f x))
  have p (g : Γ ≃g Γ) : ∑ z : V, (if g z ∈ X then 1 else 0) = X.card := by
    refine (Equiv.sum_comp g.toEquiv w).trans ?_
    simp [w]
  calc
    _ = ∑ z : V, freq Γ X z := by simp [eq]
    _ = _ := by unfold freq; rw [sum_comm];simp [p]

def spot (X : Finset V) (g : Γ ≃g Γ) := C.filter (fun v => g v ∈ X)
theorem spot_eq (X : Finset V) (g : Γ ≃g Γ) : spot Γ C X g = C ∩ pull Γ X g := by
  ext
  simp [spot,mem_pull]

theorem total (vt : IsVertexTransitive Γ) (X : Finset V) :
    Fintype.card V * (∑ g, (spot Γ C X g).card) =
      C.card * (Fintype.card (Γ ≃g Γ) * X.card) := by
  simp only [spot,card_filter]
  rw [sum_comm,mul_sum]
  change ∑ v ∈ C, Fintype.card V * freq Γ X v = _
  simp [freq_card Γ vt]

theorem meetings {X : Finset V} (h : Atom Γ C X) (g f : Γ ≃g Γ) :
    pull Γ X g = pull Γ X f ∨ Disjoint (pull Γ X g) (pull Γ X f) := by
  have n : (pull Γ X g).Nonempty := card_pos.mp (by rw [card_pull];exact card_pos.mpr h.ne)
  have a : Atom Γ C (pull Γ X g) :=
    ⟨n,by rw [score_eq];exact h.best,by rw [score_eq,card_pull];exact h.least⟩
  have eq : pull Γ (pull Γ X g) (g⁻¹*f) = pull Γ X f := by
    ext x; simp [mem_pull]
  rw [← eq]
  exact blocks Γ C a _

omit [Fintype (Γ ≃g Γ)] in
theorem coverage (vt : IsVertexTransitive Γ) {X : Finset V} (ne : X.Nonempty) (x : V) :
    ∃ g : Γ ≃g Γ, x ∈ pull Γ X g := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨g,rfl⟩ := vt x y
  exact ⟨g,(mem_pull _ _ _ _).mpr hy⟩

theorem crowded (o : Orbit Γ C) {X : Finset V} (h : Atom Γ C X)
    (g : Γ ≃g Γ) : 2 * (spot Γ C X g).card ≤ (X.card+1) * touches Γ C X g := by
  unfold touches
  split
  next p =>
    obtain ⟨v,hv,m⟩ := p
    have vmem := (mem_pull Γ X g v).mpr m
    obtain ⟨f,fix,away⟩ := o.move _ hv
    have shifted : pull Γ X g = pull Γ X (g*f) := by
      apply (meetings Γ C h _ _).resolve_right
      exact fun a => disjoint_left.mp a vmem ((mem_pull _ _ _ _).mpr (by simpa [fix]))
    let D := spot Γ C X g
    have inD : v ∈ D := mem_filter.mpr ⟨hv,m⟩
    have sm : D ∪ (D.erase v).image f ⊆ pull Γ X g := by
      apply union_subset (fun x hx => (mem_pull Γ X g x).mpr (mem_filter.mp hx).2)
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have z : u ∈ pull Γ X (g*f) := by
        rw [← shifted]
        exact (mem_pull _ _ _ _).mpr (mem_filter.mp (mem_of_mem_erase hu)).2
      exact (mem_pull _ _ _ _).mpr ((mem_pull Γ X (g*f) u).mp z)
    have dis : Disjoint D ((D.erase v).image f) := by
      apply disjoint_left.mpr
      intro x hx hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact away _ (mem_filter.mp (mem_of_mem_erase hu)).1 (ne_of_mem_erase hu) (mem_filter.mp hx).1
    have l := card_le_card sm
    rw [card_union_of_disjoint dis,card_image_of_injective _ f.injective,card_pull] at l
    have := card_erase_add_one inD
    change 2 * D.card ≤ _
    omega
  next p =>
    have e : spot Γ C X g = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v m
      exact p ⟨v,mem_filter.mp m⟩
    simp [e]

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

omit [Fintype (Γ ≃g Γ)] in
theorem crossing (conn : Γ.Connected) {X : Finset V} (hx : X.Nonempty) (ne : X ≠ univ) :
    ∃ x ∈ X, ∃ y ∉ X, Γ.Adj x y := by
  obtain ⟨x,hx'⟩ := hx
  obtain ⟨y,hy⟩ := not_forall.mp (mt eq_univ_of_forall ne)
  by_contra! h
  have stay {u v : V} (p : Γ.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | cons h' _ ih =>
      apply ih
      by_contra hn
      exact h _ hu _ hn h'
  exact hy (stay (conn.preconnected x y).some hx')

theorem broad (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    {X : Finset V} (h : Atom Γ C X) (ne : X ≠ univ) :
    2 * (Fintype.card (Γ ≃g Γ) * X.card) ≤ Fintype.card V * count Γ C X := by
  obtain ⟨x,hx,y,hy,a⟩ := crossing Γ conn h.ne ne
  obtain ⟨f,u,v⟩ := o.edges x y a
  have apart (g : Γ ≃g Γ) (p : g (f x) ∈ X) (q : g (f y) ∈ X) : False := by
    have r := (mem_pull Γ X (g*f) x).mpr p
    have s := (mem_pull Γ X (g*f) y).mpr q
    rcases blocks Γ C h (g*f) with e|d
    · exact hy (e.symm ▸ s)
    · exact disjoint_left.mp d hx r
  have le : freq Γ X (f x) + freq Γ X (f y) ≤ count Γ C X := by
    unfold freq count
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro g _
    unfold touches
    by_cases p : g (f x) ∈ X
    · rw [if_pos p,if_neg (apart g p),if_pos ⟨_,u,p⟩]
    rw [if_neg p,zero_add]
    by_cases q : g (f y) ∈ X
    · rw [if_pos q,if_pos ⟨_,v,q⟩]
    rw [if_neg q];exact Nat.zero_le _
  simpa only [mul_add,freq_card Γ vt,two_mul] using Nat.mul_le_mul_left (Fintype.card V) le

theorem narrow (o : Orbit Γ C) (vt : IsVertexTransitive Γ)
    {X : Finset V} (h : Atom Γ C X) (small : X.card ≤ C.card - 1) :
    Fintype.card (Γ ≃g Γ) * (X.card+(C.card-1)) ≤ Fintype.card V * count Γ C X := by
  have le := sum_le_sum (s := univ) (fun g _ => crowded Γ C o h g)
  rw [← mul_sum,← mul_sum] at le
  have bd : (X.card + 1) * (X.card + (C.card - 1)) ≤ 2 * (C.card * X.card) := by
    have pos := card_pos.mpr h.ne
    have e : C.card - 1 + 1 = C.card := by omega
    nlinarith only [Nat.mul_le_mul (show 1 ≤ X.card by omega) small,
      Nat.mul_le_mul_left (X.card-1) small,Nat.sub_add_cancel (show 1 ≤ X.card by omega),e,
      congrArg (· * X.card) e,congrArg (· * X.card) (Nat.sub_add_cancel (show 1 ≤ X.card by omega)),
      congrArg (· * (C.card - 1)) (Nat.sub_add_cancel (show 1 ≤ X.card by omega))]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card+1 by omega)
  calc
    _ = Fintype.card (Γ ≃g Γ) * ((X.card+1)*(X.card+(C.card-1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bd
    _ = 2 * (C.card * (Fintype.card (Γ ≃g Γ) * X.card)) := by ring
    _ = Fintype.card V * (2 * ∑ g, (spot Γ C X g).card) := by rw [← total Γ C vt];ring
    _ ≤ _ := Nat.mul_le_mul_left _ le
    _ = _ := by unfold count;ring

theorem proper (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    {X : Finset V} (h : Atom Γ C X) (ne : X ≠ univ) :
    Fintype.card (Γ ≃g Γ) * (X.card+(C.card-1)) ≤ Fintype.card V * count Γ C X := by
  by_cases a : X.card ≤ C.card-1
  · exact narrow Γ C o vt h a
  apply le_trans _ (broad Γ C o conn vt h ne)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem bound (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (cn : C.Nonempty) {X : Finset V} (ne : X.Nonempty) :
    Fintype.card (Γ ≃g Γ) *
      (Fintype.card V * X.card + (C.card - 1) * Xᶜ.card) ≤ Fintype.card V ^ 2 * count Γ C X := by
  obtain ⟨v,hv⟩ := cn
  obtain ⟨B,h⟩ := atom Γ C v
  let n := Fintype.card V
  let d := Fintype.card (Γ ≃g Γ)
  let k := C.card - 1
  have nk : n - k + k = n := Nat.sub_add_cancel ((Nat.sub_le _ _).trans (card_le_univ C))
  have eq (Y : Finset V) : Yᶜ.card + Y.card = n := by
    rw [card_compl];exact Nat.sub_add_cancel (card_le_univ Y)
  have low : d * n^2 ≤ score Γ C B := by
    by_cases b : B = univ
    · have a : count Γ C univ = d := by
        have p (g : Γ ≃g Γ) : ∃ w ∈ C, g w ∈ (univ : Finset V) := ⟨v,hv,mem_univ _⟩
        simp only [count,touches,if_pos (p _),sum_const,card_univ,smul_eq_mul,mul_one,d]
      simp only [b,score,a,compl_univ,card_empty,mul_zero,add_zero]
      exact le_of_eq (mul_comm _ _)
    have l := Nat.mul_le_mul_left n (proper Γ C o conn vt h b)
    have u := Nat.mul_le_mul_left (d * k) (card_le_univ Bᶜ)
    change n * (d * (B.card+k)) ≤ n * (n * count Γ C B) at l
    change d*k*Bᶜ.card ≤ d*k*n at u
    change d * n^2 ≤ n^2 * count Γ C B + d * (n-k) * Bᶜ.card
    nlinarith only [l,u,congrArg (· * (d*Bᶜ.card)) nk,congrArg (· * (d*n)) (eq B)]
  have l := low.trans (h.best X ne)
  change d * n^2 ≤ n^2 * count Γ C X + d * (n-k) * Xᶜ.card at l
  change d * (n*X.card+k*Xᶜ.card) ≤ n^2 * count Γ C X
  nlinarith only [l,congrArg (· * (d*Xᶜ.card)) nk,congrArg (· * (d*n)) (eq X)]
end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
variable (C : Finset V) [DecidableEq I] (B : Finset V) (f : V → I)

def level (i : I) := Bᶜ.filter (fun v => f v = i)

theorem mass : ∑ i ∈ Bᶜ.image f, (level B f i).card = Bᶜ.card := by
  have e := sum_fiberwise_of_maps_to (g := f) (s := Bᶜ) (t := Bᶜ.image f)
    (fun a ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,level] using e

theorem single (o : Orbit Γ C) (same : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y)
    (g : Γ ≃g Γ) : ∑ i ∈ Bᶜ.image f, touches Γ C (level B f i) g ≤ 1 := by
  by_cases ne : ∃ v ∈ C, g v ∉ B
  · obtain ⟨v,hv,m⟩ := ne
    rw [sum_eq_single (f (g v))]
    · unfold touches
      split <;> omega
    · intro i _ h
      rw [touches,if_neg]
      rintro ⟨w,hw,q⟩
      obtain ⟨mem,lab⟩ := mem_filter.mp q
      apply h
      rw [← lab]
      by_cases a : w = v
      · rw [a]
      exact same _ (mem_compl.mp mem) _ m (g.map_adj_iff.mpr (o.complete _ hw _ hv a))
    · intro nh
      exact (nh (mem_image_of_mem f (mem_compl.mpr m))).elim
  have e : ∑ i ∈ Bᶜ.image f, touches Γ C (level B f i) g = 0 := by
    apply sum_eq_zero
    intro i _
    rw [touches,if_neg]
    rintro ⟨v,hv,m⟩
    exact ne ⟨v,hv,mem_compl.mp (mem_filter.mp m).1⟩
  omega

theorem cut (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (cn : C.Nonempty) (same : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    (C.card-1) * (Bᶜ.image f).card ≤ B.card + (C.card-1) := by
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  let _ := Fintype.ofFinite (Γ ≃g Γ)
  let n := Fintype.card V
  let d := Fintype.card (Γ ≃g Γ)
  let k := C.card - 1
  let J := Bᶜ.image f
  have nk : n - k + k = n := Nat.sub_add_cancel ((Nat.sub_le _ _).trans (card_le_univ C))
  have eq (Y : Finset V) : Yᶜ.card + Y.card = n := by
    rw [card_compl];exact Nat.sub_add_cancel (card_le_univ Y)
  have l (i : I) (hi : i ∈ J) :
      d * ((n-k) * (level B f i).card + k*n) ≤ n^2 * count Γ C (level B f i) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    let T := level B f (f x)
    have ne : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    refine le_trans (le_of_eq ?_) (bound Γ C o conn vt cn ne)
    change d * ((n-k)*T.card+k*n) = d * (n*T.card+k*Tᶜ.card)
    congr 1
    nlinarith only [congrArg (· * T.card) nk,congrArg (· * k) (eq T)]
  have sum : ∑ i ∈ J, count Γ C (level B f i) ≤ d := by
    unfold count
    rw [sum_comm]
    have z := sum_le_sum (s := univ) (fun g _ => single Γ C B f o same g)
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,J,d] using z
  have tot := sum_le_sum (s := J) l
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at tot
  have m : ∑ i ∈ J, (level B f i).card = Bᶜ.card := mass _ _
  rw [m] at tot
  have pd : 0 < d := Fintype.card_pos
  have pn : 0 < n := lt_of_lt_of_le (card_pos.mpr cn) (card_le_univ C)
  have e : (n-k)*Bᶜ.card + J.card*(k*n) ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ pd
    rw [mul_comm d (n^2)]
    exact tot.trans (Nat.mul_le_mul_left _ sum)
  change k * J.card ≤ B.card + k
  apply Nat.le_of_mul_le_mul_left _ pn
  have u := Nat.mul_le_mul_left k (card_le_univ Bᶜ)
  change k*Bᶜ.card ≤ k*n at u
  nlinarith only [e,u,congrArg (· * Bᶜ.card) nk,congrArg (· * n) (eq B)]

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Route Gillibert.Clique
open Module Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V A I : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    {size : V → ℕ} (b : V → A) (W : Space (Tests A L)) (Y : Finset (Event Γ L))

theorem missed (ob : Obstruction b W Y)
    (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) :
    410 * (misses W).card ≤ totalCost size (blocked Y \ L) := by
  let M := (misses W).image Subtype.val
  have equal : M.card = (misses W).card := card_image_of_injective _ Subtype.val_injective
  have sub : M ⊆ L := by
    intro z hz
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    exact z.property
  have fail : 410 * M.card ≤ totalCost size (blocked Y \ L) := by
    apply paid vt C cl big sp M _ sub
    intro z hz x xo xb y yo yb xz zy xy
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨f,hf⟩ := (mem_misses W z).mp hm
    let e : Event Γ L := ⟨x,y,[],false,some z,xo,yo,by simp,by simp,
      xy.ne,by simp,by simpa using xy,by simp [xz,zy]⟩
    have xf : x ∉ blocked Y := fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)
    have yf : y ∉ blocked Y := fun h => yb (mem_sdiff.mpr ⟨h,yo⟩)
    exact hf ((ob e (clear Y e xf yf (by simp [e])) f.property).2 z rfl)
  omega

theorem stuck (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) :
    410 * (stranded Y).card ≤ totalCost size (blocked Y \ L) := by
  have fail : 410 * (stranded Y).card ≤ totalCost size (blocked Y \ L) := by
    apply paid vt C cl big sp (stranded Y) _ (fun z hz => ((mem_stranded Y z).mp hz).1)
    intro z hz x xo xb y yo yb xz _ _
    exact ((mem_stranded Y z).mp hz).2 x xo (fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)) xz
  omega


variable [Fintype A] [DecidableEq A]

theorem sufficient (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 81 ≤ C.card)
    (sp : Graded Γ L size) (large : Full L size b) :
    Conflict.Plenty (constraints (Γ := Γ) (L := L) b) Safe 2 := by
  intro W Y boundRank
  by_contra no
  have ob : Obstruction b W Y := by
    intro e ok
    by_contra bad
    exact no ⟨e,bad,ok⟩
  have pay := missed b W Y ob vt C o.complete big sp
  have low := stuck Y vt C o.complete big sp
  obtain ⟨c,agrees,respect⟩ := lifted b W Y ob
  let I := Set.range (profile W)
  let σ : A → I := Set.rangeFactorization (profile W)
  let _ : Fintype I := Fintype.ofFinite _
  have surj : Function.Surjective σ := Set.rangeFactorization_surjective
  have rank := dim W σ surj (fun _ _ h => congrArg Subtype.val h)
  let T := blocked Y ∪ stranded Y
  let f := σ ∘ c
  have incl : T \ L ⊆ blocked Y \ L := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp m).resolve_right (fun z => n ((mem_stranded _ _).mp z).1),n⟩
  have gone := dead size _ large f σ surj (fun x hx => congrArg σ (agrees x hx)) T incl
  have live := cut Γ C T f o conn vt (card_pos.mp (by omega))
    (fun x hx y hy a => Subtype.ext (respect x hx y hy a))
  have cap : 80 * (Tᶜ.image f).card ≤ T.card + 80 := by
    by_cases ne : (Tᶜ.image f).card = 0
    · simp [ne]
    have l := Nat.mul_le_mul_right ((Tᶜ.image f).card-1) (show 80 ≤ C.card-1 by omega)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at l
    omega
  have := card_add_card_compl (Tᶜ.image f)
  have := few Y
  have := small Y
  have t : T.card ≤ (blocked Y).card + (stranded Y).card := card_union_le _ _
  omega

theorem many (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 81 ≤ C.card) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have : Nonempty V := ⟨v⟩
  obtain ⟨A,ft,ne,de,L,s,b,sp,rooms,large⟩ := graded Γ C o.complete big
  exact Route.construct b rooms (sufficient b conn vt C o big sp large)


end
end Gillibert.Reach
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
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {f : G →* H}

theorem powers_eq_of_image_eq (ker : f.ker ≤ common S) (s t : S)
    (h : f s = f t) :
    Subgroup.zpowers (s : G) = Subgroup.zpowers (t : G) := by
  ext x
  rw [← image_zpowers _ _ (ker.trans (common_le s)),
    ← image_zpowers _ _ (ker.trans (common_le t)), h]

theorem injOn_tags (ker : f.ker ≤ common S)
    (distinct : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) : Set.InjOn f S := by
  intro a ha b hb h
  exact congrArg Subtype.val (distinct (powers_eq_of_image_eq ker ⟨a,ha⟩ ⟨b,hb⟩ h))

/-- Quotient transfer when tags stay distinct. The graph on their image has trivial common core. -/
theorem reduced_transfer (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ker : f.ker = common S)
    (surj : Function.Surjective f) (inj : Set.InjOn f S)
    (solve : (gGraph H (f '' S)).Connected → IsVertexTransitive (gGraph H (f '' S)) →
      common (f '' S) = ⊥ →
      ∃ (u v : Vertex H (f '' S)) (p : (gGraph H (f '' S)).Walk u v), p.IsHamiltonian) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let e := imageIso ker.le surj inj
  exact trace_transport e.symm (solve (e.connected_iff.mp hc)
    (vt_transport e vt) (common_image_bot surj ker))

theorem common_two_eq (s t : S) (all : ∀ u : S, u = s ∨ u = t) :
    common S = Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) := by
  refine le_antisymm (le_inf (common_le s) (common_le t)) ?_
  apply le_iInf
  intro u
  rcases all u with h|h
  · rw [h]; exact inf_le_left
  · rw [h]; exact inf_le_right

/-- The non-complete two-tag case reduces to edge-regular cyclic stabilizers. -/
def DisjointPairs : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ u : S, u = s ∨ u = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem path_of_disjoint_pairs [Finite G] (solve : DisjointPairs)
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (hne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := common_normal hc
  let q := QuotientGroup.mk' (common S)
  have ker : q.ker = common S := QuotientGroup.ker_mk' _
  by_cases same : q s = q t
  · have eq := powers_eq_of_image_eq ker.le s t same
    exact Core.path_of_two_permuting hc vt s t hne all (by rw [eq])
  have inj : Set.InjOn q S := by
    intro x hx y hy h
    have hu := all (⟨x,hx⟩ : S)
    have hv := all (⟨y,hy⟩ : S)
    change q (⟨x,hx⟩ : S).val = q (⟨y,hy⟩ : S).val at h
    rcases hu with hs|hs <;> rcases hv with ht|ht <;> rw [hs,ht] at h
    · exact congrArg Subtype.val (hs.trans ht.symm)
    · exact (same h).elim
    · exact (same h.symm).elim
    · exact congrArg Subtype.val (hs.trans ht.symm)
  apply reduced_transfer hc vt ker (QuotientGroup.mk'_surjective _) inj
  intro hc' vt' bot
  let u := tagMap q s
  let v := tagMap q t
  have ne : u ≠ v := fun e => same (congrArg Subtype.val e)
  have all' : ∀ a : q '' S, a = u ∨ a = v := by
    rintro ⟨_,x,hx,rfl⟩
    rcases all ⟨x,hx⟩ with e|e
    · exact Or.inl (congrArg (tagMap q) e)
    · exact Or.inr (congrArg (tagMap q) e)
  rw [common_two_eq u v all'] at bot
  exact solve _ _ hc' vt' u v ne all' bot



end Gillibert.Two
end

section
/-! # The common core of a three-tag system

For three tags, regularity forces the orders of the pairwise intersections
to agree. Since each pair lies in a fixed cyclic subgroup, the intersections
themselves agree. Thus factoring out the common central subgroup makes
the underlying triple system linear. -/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def shell (a b : S) : Set (Vertex G S) :=
  Set.range fun x : Subgroup.zpowers (a : G) => point b x

theorem shell_size (a b : S) :
    Nat.card ↥(Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G)) * (shell a b).ncard =
      orderOf (a : G) := by
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  let K := A ⊓ B
  let r (v : shell a b) : A := v.property.choose
  have rep (v : shell a b) : point b (r v) = v.val := v.property.choose_spec
  let f (z : K × shell a b) : A := ⟨z.1.val * (r z.2).val,A.mul_mem z.1.property.1 (r z.2).2⟩
  have tag (z : K × shell a b) : point b (f z) = z.2.val := by
    rw [← rep z.2,eq_comm,pt_eq]
    change z.1.val * (r z.2).val * (r z.2).val⁻¹ ∈ B
    rw [mul_inv_cancel_right]
    exact z.1.property.2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,v⟩ ⟨y,w⟩ h
      have eq : v = w := Subtype.ext ((tag (x,v)).symm.trans
        ((congrArg (fun z : A => point b z.val) h).trans (tag (y,w))))
      subst w
      exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h))) rfl
    · intro x
      let v : shell a b := ⟨point b x,⟨x,rfl⟩⟩
      have hx : x.val * (r v).val⁻¹ ∈ K :=
        ⟨A.mul_mem x.property (A.inv_mem (r v).property),(pt_eq b _ _).mp (rep v)⟩
      exact ⟨(⟨_,hx⟩,v),Subtype.ext (inv_mul_cancel_right _ _)⟩
  have eq := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_prod] at eq
  exact eq.trans (Nat.card_zpowers _)

variable [Finite G]

theorem shell_swap (vt : IsVertexTransitive (gGraph G S)) (a b : S) :
    (shell a b).ncard = (shell b a).ncard := by
  have eq := shell_size b a
  rw [inf_comm] at eq
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((shell_size a b).trans ((equal_orders vt a b).trans eq.symm))

theorem shell_sum (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c) :
    ((gGraph G S).neighborSet (point a 1)).ncard = (shell a b).ncard + (shell a c).ncard := by
  have := finite_vertex (S := S)
  have incl (u : S) (hne : a ≠ u) : shell a u ⊆ (gGraph G S).neighborSet (point a 1) := by
    rintro _ ⟨x,rfl⟩
    have eq : point a 1 = point a x := (pt_eq _ _ _).mpr (by simp)
    rw [eq]
    exact adj_pt a u x hne
  have eq : (gGraph G S).neighborSet (point a 1) = shell a b ∪ shell a c := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (incl b ab) (incl c ac))
    intro v hv
    obtain ⟨hne,x,hx,hv⟩ := (adj_iff_points _ _).mp hv
    have h : x ∈ Subgroup.zpowers (a : G) := by
      have h := (pt_eq a 1 x).mp hx.symm
      simpa using h
    rcases all v.1 with h'|h'|h'
    · exact (hne h'.symm).elim
    · exact Or.inl ⟨⟨x,h⟩,by rw [← h']; exact hv⟩
    · exact Or.inr ⟨⟨x,h⟩,by rw [← h']; exact hv⟩
  have dis : Disjoint (shell a b) (shell a c) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact bc (congrArg Sigma.fst h.symm)
  rw [eq,Set.ncard_union_eq dis]

theorem shell_same (vt : IsVertexTransitive (gGraph G S)) (a b c : S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (all : ∀ s : S, s = a ∨ s = b ∨ s = c) :
    (shell a b).ncard = (shell a c).ncard := by
  have e := shell_sum b a c ab.symm bc ac (by intro s; specialize all s; tauto)
  have f := shell_sum c a b ac.symm bc.symm ab (by intro s; specialize all s; tauto)
  rw [shell_swap vt b a] at e
  rw [shell_swap vt c a,shell_swap vt c b] at f
  obtain ⟨g,hg⟩ := vt (point b 1) (point c 1)
  have same := Nat.card_congr (g.mapNeighborSet (point b 1))
  rw [hg,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at same
  omega

end
end Gillibert.General.Tri
end

section
/-! # Reduction of three tags to disjoint cyclic subgroups -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

theorem unique_subgroup {A H K : Subgroup G} [IsCyclic A]
    (ha : H ≤ A) (ka : K ≤ A) (size : Nat.card H = Nat.card K) : H = K := by
  let _ := Fintype.ofFinite A
  let R := Finset.univ.filter (fun x : A => x ^ Nat.card K = 1)
  have incl (Q : Subgroup G) (h : Q ≤ A) (e : Nat.card Q = Nat.card K)
      (x : Q) : (⟨x.val,h x.property⟩ : A) ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ?_⟩
    rw [← e]
    exact congrArg (fun q : Q => q.val) (pow_card_eq_one' (x := x))
  let f (z : K) : ↥R := ⟨_,incl K ka rfl z⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥R => z.val.val) h)
  have le : Nat.card ↥R ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) le⟩).2
  apply Subgroup.eq_of_le_of_card_ge _ size.ge
  intro x hx
  obtain ⟨y,hy⟩ := surj ⟨_,incl H ha size ⟨x,hx⟩⟩
  have eq : y.val = x := congrArg (fun z : ↥R => z.val.val) hy
  exact eq ▸ y.property

theorem third {T : Type} [Finite T] (three : Nat.card T = 3) (a b : T) (ab : a ≠ b) :
    ∃ c : T, a ≠ c ∧ b ≠ c ∧ ∀ s : T, s = a ∨ s = b ∨ s = c := by
  let _ := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at three
  have pair : ({a,b} : Finset T).card = 2 := by simp [ab]
  have h : ∃ c : T, c ∉ ({a,b} : Finset T) := by
    by_contra! h
    have := Finset.card_le_card (show Finset.univ ⊆ ({a,b} : Finset T) from fun i _ => h i)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨c,hc⟩ := h
  have all := Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert c ({a,b} : Finset T)))
    (by rw [Finset.card_univ,Finset.card_insert_of_notMem hc,pair,three])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  refine ⟨c,Ne.symm hc.1,Ne.symm hc.2,?_⟩
  intro s
  have h := Finset.mem_univ s
  rw [← all] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  tauto

theorem intersection (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (a b : S) (ab : a ≠ b) :
    Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G) = common S := by
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  have eq := shell_size a c
  rw [← shell_same vt a b c ab ac bc all] at eq
  have : Nonempty (shell a b) := ⟨⟨point b 1,⟨1,rfl⟩⟩⟩
  have h := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(shell a b)))
    ((shell_size a b).trans eq.symm)
  have same := unique_subgroup inf_le_left inf_le_left h
  refine le_antisymm (le_iInf ?_) (le_inf (common_le a) (common_le b))
  intro t
  rcases all t with rfl|rfl|rfl
  · exact inf_le_left
  · exact inf_le_right
  · rw [same]
    exact inf_le_right

theorem reduced (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (T : Set H),
      Nat.card T = 3 ∧
      (∀ a b : T, a ≠ b → Subgroup.zpowers (a : H) ⊓ Subgroup.zpowers (b : H) = ⊥) ∧
      Nonempty (gGraph G S ≃g gGraph H T) := by
  have := common_normal hc
  let q := QuotientGroup.mk' (common S)
  have ker : q.ker = common S := QuotientGroup.ker_mk' _
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have qi := injOn_tags ker.le inj
  let e := imageIso ker.le surj qi
  have h : Nat.card (q '' S) = 3 := qi.ncard_image.trans three
  exact ⟨_,inferInstance,inferInstance,q '' S,h,
    fun a b ne => (intersection (vt_transport e vt) h a b ne).trans (common_image_bot surj ker),
    ⟨e⟩⟩


end
end Gillibert.General.Tri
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
/-! # Right translations and the sizes of the two parts of a neighborhood -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def nbr (b : S) (x : Vertex G S) : Set (Vertex G S) :=
  {y | y.1 = b ∧ (gGraph G S).Adj x y}

def Permute (a b : S) : Prop :=
  (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
  (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)

theorem Permute.symm {a b : S} (p : Permute a b) : Permute b a := Eq.symm p

theorem translate_point (g : G) (s : S) (x : G) :
    Clique.translate g (point s x) = point s (x*g) :=
  (Clique.translate_hit g (v := point s x) (x := x) rfl).symm

theorem translate_adj (g : G) (x y : Vertex G S) :
    (gGraph G S).Adj (Clique.translate g x) (Clique.translate g y) ↔ (gGraph G S).Adj x y := by
  obtain ⟨s,u,rfl⟩ := vertex_as_point x
  obtain ⟨t,v,rfl⟩ := vertex_as_point y
  rw [translate_point,translate_point,Core.adj_product,Core.adj_product]
  simp only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def move (g : G) : gGraph G S ≃g gGraph G S where
  toFun := Clique.translate g
  invFun := Clique.translate g⁻¹
  left_inv := by
    intro x
    obtain ⟨s,u,rfl⟩ := vertex_as_point x
    rw [translate_point,translate_point,mul_inv_cancel_right]
  right_inv := by
    intro x
    obtain ⟨s,u,rfl⟩ := vertex_as_point x
    rw [translate_point,translate_point,inv_mul_cancel_right]
  map_rel_iff' := translate_adj g _ _

theorem move_point (g : G) (s : S) (x : G) :
    move g (point s x) = point s (x*g) := translate_point _ _ _

theorem move_tag (g : G) (x : Vertex G S) : (move g x).1 = x.1 := rfl

theorem move_to (x y : Vertex G S) (eq : x.1 = y.1) : ∃ g : G, move g x = y := by
  obtain ⟨u,hu⟩ := pt_covers x
  obtain ⟨v,hv⟩ := pt_covers y
  exact ⟨u⁻¹*v,by rw [← hu,move_point,mul_inv_cancel_left,eq,hv]⟩

theorem move_nbr (g : G) (x : Vertex G S) (b : S) :
    nbr b (move g x) = move g '' (nbr b x) := by
  ext y
  obtain ⟨v,rfl⟩ := (move g).surjective y
  simp only [Set.mem_image,(move g).injective.eq_iff,exists_eq_right]
  exact and_congr Iff.rfl (move g).map_adj_iff

theorem shell_eq (a b : S) (ab : a ≠ b) : shell a b = nbr b (point a 1) := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    have eq : point a 1 = point a x := (pt_eq _ _ _).mpr (by simp)
    exact ⟨rfl,eq.symm ▸ adj_pt a b x ab⟩
  · rintro ⟨tag,h⟩
    obtain ⟨_,x,hx,hv⟩ := (adj_iff_points _ _).mp h
    have h : x ∈ Subgroup.zpowers (a : G) := by simpa using (pt_eq a 1 x).mp hx.symm
    exact ⟨⟨x,h⟩,by rw [← tag]; exact hv⟩

structure Frame (a b c : S) (r : ℕ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  all : ∀ s : S, s = a ∨ s = b ∨ s = c
  size : ∀ (t : S) (v : Vertex G S), v.1 ≠ t → (nbr t v).ncard = r

variable [Finite G]

theorem frame (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (a b : S) (ab : a ≠ b) : ∃ c r, Frame a b c r := by
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  refine ⟨c,(shell a b).ncard,ab,ac,bc,all,?_⟩
  intro t v ne
  obtain ⟨g,hg⟩ := move_to (point v.1 1) v rfl
  have eq : nbr t v = move g '' shell v.1 t := by rw [shell_eq _ _ ne,← move_nbr,hg]
  rw [eq,(move g).injective.injOn.ncard_image]
  have h := shell_size v.1 t
  have k := shell_size a b
  rw [intersection vt three v.1 t ne] at h
  rw [intersection vt three a b ab] at k
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans ((equal_orders vt v.1 a).trans k.symm))

theorem Frame.degree {a b c : S} {r : ℕ} (f : Frame a b c r) (v : Vertex G S) (tag : v.1 = c) :
    ((gGraph G S).neighborSet v).ncard = r + r := by
  have := finite_vertex (S := S)
  have eq : (gGraph G S).neighborSet v = nbr a v ∪ nbr b v := by
    ext w
    constructor
    · intro hw
      have adj : (gGraph G S).Adj v w := hw
      rcases f.all w.1 with h|h|h
      · exact .inl ⟨h,adj⟩
      · exact .inr ⟨h,adj⟩
      exact (adj.1 (tag.trans h.symm)).elim
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  have dis : Disjoint (nbr a v) (nbr b v) := Set.disjoint_left.mpr
    fun _ h k => f.ab (h.1.symm.trans k.1)
  rw [eq,Set.ncard_union_eq dis,f.size a v (tag.symm ▸ f.ac.symm),f.size b v (tag.symm ▸ f.bc.symm)]

end
end Gillibert.General.Tri
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} [Fintype S]

def anchor (G : Type) [Group G] (S : Set G) [Fintype S] :=
  univ.image (fun s : S => point s 1)

theorem circle (vt : IsVertexTransitive (gGraph G S))
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) :
    Orbit (gGraph G S) (anchor G S) := by
  constructor
  · intro v hv w hw ne
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    exact adj_pt _ _ _ (fun he => ne (he ▸ rfl))
  · rintro ⟨s,a⟩ ⟨t,b⟩ ⟨_,x,hx,hy⟩
    change Quotient.mk _ x = a at hx
    change Quotient.mk _ x = b at hy
    subst a b
    change ∃ f : gGraph G S ≃g gGraph G S, f (point s x) ∈ _ ∧ f (point t x) ∈ _
    refine ⟨Tri.move x⁻¹,?_⟩
    rw [Tri.move_point,Tri.move_point,mul_inv_cancel]
    exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  intro v hv
  obtain ⟨s,_,rfl⟩ := mem_image.mp hv
  refine ⟨Tri.move (s:G),?_,?_⟩
  · rw [Tri.move_point,one_mul,pt_eq,one_mul]
    exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  intro w hw ne hit
  obtain ⟨t,_,rfl⟩ := mem_image.mp hw
  obtain ⟨u,_,e⟩ := mem_image.mp hit
  rw [Tri.move_point,one_mul] at e
  have eq : u = t := congrArg Sigma.fst e
  subst u
  have m : (s:G) ∈ Subgroup.zpowers (t:G) := by
    simpa using (pt_eq t 1 (s:G)).mp e
  have h := inj (show Subgroup.zpowers (s:G) = Subgroup.zpowers (t:G) from
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr m)
      (by rw [Nat.card_zpowers,Nat.card_zpowers,equal_orders vt s t]))
  exact ne (h ▸ rfl)

theorem size_anchor (G : Type) [Group G] (S : Set G) [Fintype S] :
    (anchor G S).card = Nat.card S := by
  have inj : Function.Injective (fun s : S => point s 1) := fun _ _ he => congrArg Sigma.fst he
  rw [anchor,card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card]

omit [Fintype S] in
theorem spread (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) (k : 81 ≤ Nat.card S) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ : Fintype (Vertex G S) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  exact many conn vt _ (circle vt inj) (by rwa [size_anchor])


end
end Gillibert.Reach
end

section
/- Quantitative coset criterion. At least twice as many tags as the
maximum generator order suffice. Vertex-transitivity is unnecessary here. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Finite G]

abbrev Outside (S : Set G) (H : Subgroup G) := {s : S // (s : G) ∉ H}
abbrev OutsideVertices (S : Set G) (H : Subgroup G) :=
  Σ s : Outside S H, Cycles (s.val : G)

theorem dim_stable {U : Space (Signals G)} (hs : Stable U) :
    finrank Bit U ≤ 2 * Nat.card (G ⧸ constGroup hs) := by
  let H := constGroup hs
  let X := Quotient (QuotientGroup.rightRel H)
  let : Fintype X := Fintype.ofFinite _
  let M : U →ₗ[Bit] Signals X :=
    { toFun := fun f q => f.val q.out
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective M := by
    intro f g heq
    apply Subtype.ext
    ext x b
    let q : X := Quotient.mk _ x
    have mem : q.out * x⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (show q = ⟦q.out⟧ from q.out_eq.symm))
    exact congrFun ((const_right hs mem f.property).symm.trans
      ((congrFun heq q).trans (const_right hs mem g.property))) b
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have eq : Fintype.card X = Nat.card (G ⧸ H) :=
    (Nat.card_eq_fintype_card (α := X)).symm.trans
      (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H))
  unfold Signals at dim
  rw [Module.finrank_pi_fintype] at dim
  simp only [Module.finrank_pi,Fintype.card_bool,sum_const,card_univ,smul_eq_mul,eq] at dim
  exact dim.trans_eq (mul_comm _ _)

theorem outside_seen [Fintype (Vertex G S)] {U : Space (Signals G)} (hs : Stable U) :
    Nat.card (OutsideVertices S (constGroup hs)) ≤
      (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
  let H := constGroup hs
  let T := seen kernels (admissible (hit (G := G) (S := S))) U
  let f : OutsideVertices S H → T := fun a =>
    ⟨⟨a.1.val,a.2⟩,crossing_outside hs _ a.1.property⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨s,hs'⟩,a⟩ ⟨⟨t,ht'⟩,b⟩ h
    have eq := congrArg Subtype.val h
    change (⟨s,a⟩ : Vertex G S) = ⟨t,b⟩ at eq
    obtain ⟨rfl,rfl⟩ := Sigma.mk.inj eq
    rfl
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe] at h
  exact h

def Criterion (S : Set G) : Prop :=
  ∀ H : Subgroup G, 2 * Nat.card (G ⧸ H) ≤ Nat.card (OutsideVertices S H) + 2

/-- Only subgroup cuts have to be checked. -/
theorem bound_of_criterion [Fintype (Vertex G S)] (hc : Criterion S) :
    Bound kernels (admissible (hit (G := G) (S := S))) 2 := by
  apply bound_of_max
  intro m U hb hu hmax
  have hs : Stable U := stable_of_max hb hu hmax
  have hd := dim_stable hs
  have hw := hc (constGroup hs)
  have he := outside_seen (S := S) hs
  unfold Tight at hu
  omega

theorem path_of_criterion (hs : S.Nonempty) (hc : Criterion S) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (⟨hs.choose,hs.choose_spec⟩ : S) 1⟩
  exact path_of_incidence hit pt_covers (bound_of_criterion hc) _ hit_adj

theorem card_outside (hs : S.Nonempty) (h1 : 1 ∉ S) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hne : H ≠ ⊤) :
    Nat.card S ≤ Nat.card H * Nat.card (Outside S H) := by
  have hsub : ¬ S ⊆ H := fun h => hne (generated_by hs hc H h)
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hsub
  let t : Outside S H := ⟨⟨a,ha⟩,ha'⟩
  let f : S → H × Outside S H := fun b =>
    if h : (b : G) ∈ H then (⟨b,h⟩,t) else (1,⟨b,h⟩)
  have hf : Function.Injective f := by
    intro b c he
    have same := congrArg (fun p : H × Outside S H => (p.1 : G)) he
    have tags := congrArg (fun p : H × Outside S H => p.2.val) he
    by_cases hb : (b : G) ∈ H <;> by_cases hc' : (c : G) ∈ H
    · exact Subtype.ext (by simpa [f,hb,hc'] using same)
    · have eq : (b : G) = 1 := by simpa [f,hb,hc'] using same
      exact (h1 (eq ▸ b.property)).elim
    · have eq : (c : G) = 1 := by simpa [f,hb,hc'] using same.symm
      exact (h1 (eq ▸ c.property)).elim
    · simpa [f,hb,hc'] using tags
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hf

omit [Finite G] in
theorem card_cycles (s : G) : Nat.card (Cycles s) * orderOf s = Nat.card G := by
  rw [← Nat.card_zpowers,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (Subgroup.zpowers s))]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

theorem criterion_of_many (hs : S.Nonempty) (h1 : 1 ∉ S) (hc : (gGraph G S).Connected)
    (many : ∀ s : S, 2 * orderOf (s : G) ≤ Nat.card S) : Criterion S := by
  intro H
  by_cases he : H = ⊤
  · subst H
    have c := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊤ : Subgroup G)
    rw [Subgroup.card_top] at c
    have cg : 0 < Nat.card G := Nat.card_pos
    have hq : Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 := by
      exact Nat.eq_of_mul_eq_mul_right cg (c.symm.trans (one_mul _).symm)
    rw [hq]
    omega
  have nc := card_outside hs h1 hc H he
  let := Fintype.ofFinite (Outside S H)
  have count : Nat.card (Outside S H) * (2 * Nat.card G) ≤
                Nat.card S * Nat.card (OutsideVertices S H) := by
    unfold OutsideVertices
    rw [Nat.card_sigma,Finset.mul_sum]
    rw [Nat.card_eq_fintype_card (α := Outside S H),← Finset.card_univ,← smul_eq_mul,
        ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s _
    have h := Nat.mul_le_mul_right (Nat.card (Cycles (s.val : G))) (many s.val)
    rw [mul_assoc,mul_comm (orderOf _),card_cycles] at h
    exact h
  have cg : 0 < Nat.card S := by
    have : Nonempty S := ⟨⟨hs.choose,hs.choose_spec⟩⟩
    exact Nat.card_pos
  apply Nat.le_add_right_of_le
  apply Nat.le_of_mul_le_mul_left _ cg
  calc
    Nat.card S * (2 * Nat.card (G ⧸ H)) ≤
        (Nat.card H * Nat.card (Outside S H)) * (2 * Nat.card (G ⧸ H)) :=
          Nat.mul_le_mul_right _ nc
    _ = Nat.card (Outside S H) * (2 * Nat.card G) := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H]
        ring
    _ ≤ _ := count

/-- Connected G-graphs with at least twice as many tags as the maximum
generator order admit Hamiltonian paths without a transitivity assumption. -/
theorem many_tags (hs : S.Nonempty) (h1 : 1 ∉ S) (hc : (gGraph G S).Connected)
    (many : ∀ s : S, 2 * orderOf (s : G) ≤ Nat.card S) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian :=
  path_of_criterion hs (criterion_of_many hs h1 hc many)


end
end Gillibert.Clique
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
abbrev Cell (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

def cell (H : Subgroup G) (x : G) : Cell H := Quotient.mk _ x

theorem cell_eq (H : Subgroup G) (x y : G) : cell H x = cell H y ↔ y*x⁻¹ ∈ H := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

theorem cell_size (H : Subgroup G) :
    Nat.card (Cell H) * Nat.card H = Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup H).symm

theorem cell_slide (H : Subgroup G) {x y : G} (h : cell H x = cell H y) (g : G) :
    cell H (x*g) = cell H (y*g) := by
  rw [cell_eq] at h ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using h

def rot (H : Subgroup G) (g : G) (d : Cell H) := cell H (d.out*g)

theorem rot_cell (H : Subgroup G) (x g : G) : rot H g (cell H x) = cell H (x*g) :=
  cell_slide H (Quotient.out_eq _) g

theorem rot_inj (H : Subgroup G) (g : G) : Function.Injective (rot H g) := by
  intro d e h
  have eq := congrArg (rot H g⁻¹) h
  unfold rot at h
  change rot H g⁻¹ (cell H (d.out*g)) = rot H g⁻¹ (cell H (e.out*g)) at eq
  rw [rot_cell,rot_cell,mul_inv_cancel_right,mul_inv_cancel_right] at eq
  exact (Quotient.out_eq d).symm.trans (eq.trans (Quotient.out_eq e))

def generated (B : Finset S) := Subgroup.closure (Subtype.val '' (B : Set S))

theorem gen_mem {B : Finset S} {s : S} (hs : s ∈ B) : (s:G) ∈ generated B :=
  Subgroup.subset_closure ⟨s,hs,rfl⟩

theorem gen_le {B : Finset S} (H : Subgroup G)
    (h : ∀ s ∈ B, (s:G) ∈ H) : generated B ≤ H := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨s,hs,rfl⟩
  exact h _ hs

theorem hit_cell {B : Finset S} {v : Vertex G S} (hv : v.1 ∈ B)
    {x y : G} (hx : hit v x) (hy : hit v y) :
    cell (generated B) x = cell (generated B) y := by
  rw [cell_eq]
  exact (Subgroup.zpowers_le.mpr (gen_mem hv)) ((pt_eq v.1 _ _).mp (hx.trans hy.symm))

theorem reach {T : Type} {B : Finset S} (f : G → T)
    (eq : ∀ s ∈ B, ∀ x : G, f ((s : G) * x) = f x) {x y : G}
    (h : cell (generated B) x = cell (generated B) y) : f y = f x := by
  let L : Subgroup G :=
    { carrier := {g | ∀ w, f (g*w) = f w}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb w => by rw [mul_assoc,ha,hb]
      inv_mem' := fun {a} ha w => by simpa using (ha (a⁻¹*w)).symm }
  have m : y*x⁻¹ ∈ L := gen_le L eq ((cell_eq _ _ _).mp h)
  simpa using m x


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Fintype G] (B : Finset S) (d : Cell (generated B))

def sector := univ.filter (fun x : G => cell (generated B) x = d)

theorem mem_sector (x : G) : x ∈ sector B d ↔ cell (generated B) x = d := by simp [sector]

omit [Fintype G] in
theorem stepped {s : S} (hs : s ∈ B) (x : G) :
    cell (generated B) ((s:G)*x) = cell (generated B) x := by
  symm
  rw [cell_eq,mul_inv_cancel_right]
  exact gen_mem hs

theorem in_sector {s : S} (hs : s ∈ B) (x : G) :
    (s:G)*x ∈ sector B d ↔ x ∈ sector B d := by rw [mem_sector,stepped B hs,mem_sector]

def units (B : Finset S) (X : Finset G) (x : G) :=
  (B.filter fun s : S => x ∈ X ∧ (s:G)*x ∉ X).card
def boundary (B : Finset S) (X : Finset G) := ∑ x, units B X x

theorem formula (X : Finset G) :
    boundary B X = ∑ s ∈ B, (univ.filter fun x : G => x ∈ X ∧ (s:G)*x ∉ X).card := by
  simp only [boundary,units,card_filter]
  rw [sum_comm]

theorem convex (X Y : Finset G) :
    boundary B (X ∩ Y) + boundary B (X ∪ Y) ≤ boundary B X + boundary B Y := by
  simp only [boundary,units,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro s _
  by_cases a : x ∈ X <;> by_cases b : x ∈ Y <;> by_cases c : (s:G)*x ∈ X <;>
    by_cases e : (s:G)*x ∈ Y <;> simp [a,b,c,e]

theorem symmetric (X : Finset G) (sub : X ⊆ sector B d) :
    boundary B (sector B d \ X) = boundary B X := by
  rw [formula,formula]
  apply sum_congr rfl
  intro s hs
  have inv (x : G) : ((s:G)*x ∈ sector B d) ↔ x ∈ sector B d := in_sector B d hs x
  have eq (x : G) : (x ∈ sector B d \ X ∧ (s:G)*x ∉ sector B d \ X) ↔
      (s:G)*x ∈ X ∧ x ∉ X := by
    simp only [mem_sdiff,inv]
    have := @sub ((s:G)*x)
    rw [inv] at this
    tauto
  simp_rw [eq]
  rw [card_filter,card_filter]
  have bal : (∑ x : G, if (s:G)*x ∈ X then 1 else 0 : ℕ) =
      ∑ x : G, if x ∈ X then 1 else 0 :=
    Equiv.sum_comp (Equiv.mulLeft (s:G)) (fun x => if x ∈ X then (1:ℕ) else 0)
  apply add_right_cancel (b := ∑ x : G, if x ∈ X ∧ (s:G)*x ∈ X then (1:ℕ) else 0)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine Eq.trans ?_ (bal.trans ?_)
  · apply sum_congr rfl
    intro x _
    by_cases h : x ∈ X <;> by_cases k : (s:G)*x ∈ X <;> simp [h,k]
  · apply sum_congr rfl
    intro x _
    by_cases h : x ∈ X <;> by_cases k : (s:G)*x ∈ X <;> simp [h,k]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Fintype G] (B : Finset S) (d : Cell (generated B))

def Valid (X : Finset G) := X.Nonempty ∧ X ⊂ sector B d

structure Small (X : Finset G) : Prop where
  valid : Valid B d X
  bound : ∀ Z, Valid B d Z → boundary B X ≤ boundary B Z
  size : ∀ Z, Valid B d Z → boundary B Z ≤ boundary B X → X.card ≤ Z.card

theorem smallest {Y : Finset G} (h : Valid B d Y) : ∃ X, Small B d X := by
  let T := {X // Valid B d X}
  have : Nonempty T := ⟨Y,h⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun x : T => boundary B x.val)
  let U := {X // Valid B d X ∧ boundary B X ≤ boundary B A}
  have : Nonempty U := ⟨A,ha,le_rfl⟩
  obtain ⟨⟨X,hx,h⟩,best⟩ := Finite.exists_min (fun x : U => x.val.card)
  exact ⟨X,hx,fun Z hz => h.trans (le ⟨Z,hz⟩),fun Z hz n => best ⟨Z,hz,n.trans h⟩⟩

variable {B d} {X Y : Finset G}

theorem Small.half (h : Small B d X) : X.card + X.card ≤ (sector B d).card := by
  have h' := h.valid
  obtain ⟨x,hx⟩ := h'.1
  have ok : Valid B d (sector B d \ X) := by
    refine ⟨sdiff_nonempty.mpr h'.2.2,sdiff_subset,fun k => ?_⟩
    exact (mem_sdiff.mp (k (h'.2.1 hx))).2 hx
  have le := h.size _ ok (symmetric _ _ _ h'.2.1).le
  have e := card_sdiff_add_card_eq_card h'.2.1
  omega

theorem Small.same (h : Small B d X) (sub : Y ⊆ sector B d) (c : Y.card = X.card)
    (b : boundary B Y = boundary B X) (m : (X ∩ Y).Nonempty) : X = Y := by
  obtain ⟨x,hx,_⟩ := m.imp fun _ he => mem_inter.mp he
  have eq := card_union_add_card_inter X Y
  have le := h.half
  have a : Valid B d (X ∩ Y) := ⟨m,Finset.ssubset_of_subset_of_ssubset inter_subset_left h.valid.2⟩
  have u : Valid B d (X ∪ Y) := by
    refine ⟨⟨x,mem_union_left _ hx⟩,union_subset h.valid.2.1 sub,fun big => ?_⟩
    have := card_le_card big
    have := card_pos.mpr m
    omega
  have lb := h.bound _ u
  have cf := convex B X Y
  have z := h.size _ a (by omega)
  have ss : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left z
  exact eq_of_subset_of_card_le (ss ▸ (inter_subset_right : X ∩ Y ⊆ Y)) c.le

def moved (X : Finset G) (g : G) := X.map (Equiv.mulRight g).toEmbedding

omit [Fintype G] in
theorem moved_mem (g x : G) : x*g ∈ moved X g ↔ x ∈ X := by
  change Equiv.mulRight g x ∈ moved X g ↔ _
  exact mem_map' _

theorem moved_cost (g : G) : boundary B (moved X g) = boundary B X := by
  unfold boundary
  rw [← Equiv.sum_comp (Equiv.mulRight g) (units B (moved X g))]
  apply sum_congr rfl
  intro x _
  change units B _ (x*g) = _
  simp only [units,← mul_assoc,moved_mem]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Fintype G] {B : Finset S} {d : Cell (generated B)} {X : Finset G}

theorem Small.follows (h : Small B d X) {x y : G} (hx : x ∈ X) (hy : y ∈ X)
    (s : G) (step : s*x ∈ X) : s*y ∈ X := by
  let g := x⁻¹*y
  have move : x*g = y := mul_inv_cancel_left _ _
  have sub : moved X g ⊆ sector B d := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
    change z * g ∈ sector B d
    have same := fun u (hu : u ∈ X) => (mem_sector B d u).mp (h.valid.2.1 hu)
    apply (mem_sector _ _ _).mpr
    rw [cell_slide _ ((same z hz).trans (same x hx).symm) g,move,same y hy]
  have eq := h.same sub (card_map _) (moved_cost g) ⟨y,mem_inter.mpr ⟨hy,by
    rw [← move];exact (moved_mem _ _).mpr hx⟩⟩
  have mem := (moved_mem g _).mpr step
  rwa [← eq,mul_assoc,move] at mem

theorem Small.escapes (h : Small B d X) {x : G} (hx : x ∈ X) : 1 ≤ units B X x := by
  by_contra! h0
  have all (s : S) (hs : s ∈ B) (y : G) (hy : y ∈ X) : (s:G)*y ∈ X := by
    apply h.follows hx hy
    by_contra no
    exact h0.not_ge (card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hx,no⟩⟩)
  have both (s : S) (hs : s ∈ B) (y : G) : ((s:G)*y ∈ X) = (y ∈ X) := by
    refine propext ⟨fun hy => ?_,all s hs y⟩
    let m : X → X := fun z => ⟨(s:G)*z.val,all _ hs _ z.property⟩
    have inj : Function.Injective m := fun a b e =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨_,hy⟩
    have eq : z.val = y := mul_left_cancel (congrArg Subtype.val hz)
    exact eq ▸ z.property
  apply h.valid.2.2
  intro y hy
  have eq : cell (generated B) x = cell (generated B) y :=
    ((mem_sector _ _ _).mp (h.valid.2.1 hx)).trans ((mem_sector _ _ _).mp hy).symm
  exact (reach (fun z => z ∈ X) both eq).mpr hx

omit [Fintype G] in
theorem plenty (h1 : ∀ s ∈ B, (s:G) ≠ 1) {x : G} (hx : x ∈ X) :
    B.card ≤ units B X x + (X.erase x).card := by
  have le : (B.filter fun s : S => (s:G)*x ∈ X).card ≤ (X.erase x).card := by
    refine card_le_card_of_injOn (fun s : S => (s:G)*x) ?_
      (fun a _ b _ he => Subtype.ext (mul_right_cancel he))
    intro s h
    obtain ⟨hs,m⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨fun he => h1 s hs (mul_right_cancel (he.trans (one_mul x).symm)),m⟩
  have eq := card_filter_add_card_filter_not (s:=B) (fun s : S => (s:G)*x ∈ X)
  simp only [units,hx,true_and]
  omega

theorem expense (h1 : ∀ s ∈ B, (s:G) ≠ 1) (valid : Valid B d X) :
    B.card ≤ boundary B X := by
  obtain ⟨Y,h⟩ := smallest B d valid
  obtain ⟨x,hx⟩ := h.valid.1
  apply le_trans _ (h.bound X valid)
  apply le_trans (plenty h1 hx)
  have one : (Y.erase x).card ≤ ∑ y ∈ Y.erase x, units B Y y := by
    simpa using sum_le_sum (s:=Y.erase x) (fun y hy => h.escapes (mem_erase.mp hy).2)
  apply le_trans (Nat.add_le_add_left one _)
  rw [add_sum_erase _ _ hx]
  exact sum_le_sum_of_subset (subset_univ _)


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable (B : Finset S)

abbrev Item := Vertex G S ⊕ Cell (generated B) ⊕ (G × Bool)

def menu : Item B → Set (ChoiceEdge G)
  | .inl v => {i | hit v i.2.1 ∧ hit v i.2.2 ∧ (v.1 ∈ B → i.1 = true)}
  | .inr (.inl d) => {i | i.1 = false ∧ cell (generated B) i.2.1 = d ∧
                         ∃ s ∈ B, i.2.2 = (s:G) * i.2.1}
  | .inr (.inr _) => {i | i.1 = true ∧ cell (generated B) i.2.1 = cell (generated B) i.2.2}

theorem menu_ne (hn : B.Nonempty) (e : Item B) : (menu B e).Nonempty := by
  rcases e with v|d|t
  · obtain ⟨x,hx⟩ := pt_covers v
    exact ⟨(true,x,x),hx,hx,fun _ => rfl⟩
  · obtain ⟨s,hs⟩ := hn
    exact ⟨(false,d.out,(s:G)*d.out),rfl,Quotient.out_eq d,s,hs,rfl⟩
  · exact ⟨(true,1,1),rfl,rfl⟩

def move (g : G) : Item B → Item B :=
  Sum.map (translate g) (Sum.map (rot (generated B) g) id)

theorem move_inj (g : G) : Function.Injective (move B g) :=
  (translate_injective g).sumMap ((rot_inj _ g).sumMap Function.injective_id)

theorem move_menu (g : G) (e : Item B) (b : Bool) (x y : G)
    (hi : (b,x,y) ∈ menu B e) : (b,x*g,y*g) ∈ menu B (move B g e) := by
  rcases e with v|d|t
  · exact ⟨translate_hit g hi.1,translate_hit g hi.2.1,hi.2.2⟩
  · obtain ⟨hb,hd,s,hs,eq⟩ := hi
    change cell _ x = d at hd
    change y = (s:G) * x at eq
    exact ⟨hb,by rw [← hd]; exact (rot_cell _ _ _).symm,s,hs,by rw [eq,mul_assoc]⟩
  · exact ⟨hi.1,cell_slide _ hi.2 g⟩

variable [Fintype (Item B)] {U : Space (Signals G)}

theorem visible (e : Item B) :
    e ∈ seen kernels (menu B) U ↔
      ∃ (b : Bool) (x y : G), (b,x,y) ∈ menu B e ∧ ∃ f ∈ U, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,h,n⟩
    refine ⟨b,x,y,h,?_⟩
    by_contra! h
    exact n (fun f hf => h f hf)
  · rintro ⟨b,x,y,h,f,hf,ne⟩
    exact ⟨(b,x,y),h,fun le => ne (le hf)⟩

theorem stable {m : ℕ} (hb : Bound kernels (menu B) m) (hu : Tight kernels (menu B) m U)
    (hc : ∀ W, Tight kernels (menu B) m W → W ≤ U) : Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (menu B) W).card ≤ (seen kernels (menu B) U).card := by
    apply Finset.card_le_card_of_injOn (move B g) _ (move_inj B g).injOn
    intro e he
    obtain ⟨b,x,y,h,_,⟨p,hp,rfl⟩,ne⟩ := (visible B e).mp he
    exact (visible B _).mpr ⟨b,x*g,y*g,move_menu B g e b x y h,p,hp,ne⟩
  have hw : Tight kernels (menu B) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Finite G] {U : Space (Signals G)}

def Flat (U : Space (Signals G)) (b : Bool) (H : Subgroup G) :=
  ∀ x y, cell H x = cell H y → ∀ f ∈ U, f x b = f y b

omit [Finite G] in
theorem flat_bot (b : Bool) : Flat U b ⊥ := by
  intro x y he f hf
  rw [cell_eq,Subgroup.mem_bot,mul_inv_eq_one] at he
  rw [he]

omit [Finite G] in
theorem flat_const (hs : Stable U) (b : Bool) : Flat U b (constGroup hs) :=
  fun _ _ h _ hf => congrFun (const_right hs ((cell_eq _ _ _).mp h) hf).symm b

theorem dims {H K : Subgroup G} (h : Flat U false H) (k : Flat U true K) :
    finrank Bit U ≤ Nat.card (Cell H) + Nat.card (Cell K) := by
  let _ := Fintype.ofFinite (Cell H)
  let _ := Fintype.ofFinite (Cell K)
  let M : U →ₗ[Bit] ((Cell H → Bit) × (Cell K → Bit)) :=
    { toFun := fun f => (fun i => f.val i.out false,fun i => f.val i.out true)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective M := by
    intro f g e
    ext x b
    cases b
    · have eq : cell H x = cell H (cell H x).out := (Quotient.out_eq _).symm
      exact (h _ _ eq f f.property).trans ((congrFun (congrArg Prod.fst e) (cell H x)).trans
        (h _ _ eq g g.property).symm)
    · have eq : cell K x = cell K (cell K x).out := (Quotient.out_eq _).symm
      exact (k _ _ eq f f.property).trans ((congrFun (congrArg Prod.snd e) (cell K x)).trans
        (k _ _ eq g g.property).symm)
  simpa only [Module.finrank_prod,Module.finrank_pi,Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem cell_top : Nat.card (Cell (⊤ : Subgroup G)) = 1 := by
  have eq := cell_size (⊤ : Subgroup G)
  rw [Subgroup.card_top] at eq
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (eq.trans (one_mul _).symm)

omit [Finite G] in
theorem cell_bot : Nat.card (Cell (⊥ : Subgroup G)) = Nat.card G := by
  simpa only [Subgroup.card_bot,mul_one] using cell_size (⊥ : Subgroup G)

theorem cell_mono {H K : Subgroup G} (le : Nat.card H ≤ Nat.card K) :
    Nat.card (Cell K) ≤ Nat.card (Cell H) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  rw [cell_size]
  exact (Nat.mul_le_mul_left _ le).trans_eq (cell_size K)

omit [Finite G] in
theorem flat_gen (hs : Stable U) {B : Finset S} {b : Bool}
    (h : ∀ s ∈ B, (s:G) ∈ constGroup hs) :
    Flat U b (generated B) := by
  intro x y eq f hf
  exact congrFun (const_right hs (gen_le _ h ((cell_eq _ _ _).mp eq)) hf).symm b


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Finite G] (B : Finset S) [Fintype (Item B)] {U : Space (Signals G)}

theorem all_dummies (hn : ¬ Flat U true (generated B)) :
    finrank Bit U ≤ (seen kernels (menu B) U).card := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨x,y,hxy,f,hf,ne⟩ := hn
  let M : (G × Bool) → ↥(seen kernels (menu B) U) :=
    fun t => ⟨.inr (.inr t),(visible B _).mpr ⟨true,x,y,⟨rfl,hxy⟩,f,hf,ne⟩⟩
  have inj : Function.Injective M := fun _ _ h => Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
  have card := Nat.card_le_card_of_injective M inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
      Nat.card_eq_fintype_card (α := ↥(seen _ _ _)),Fintype.card_coe] at card
  have d := dims (U:=U) (flat_bot _) (flat_bot _)
  rw [cell_bot] at d
  omega

theorem regular_item (hs : Stable U) (v : Vertex G S) (hv : v.1 ∉ B)
    (out : (v.1:G) ∉ constGroup hs) : Sum.inl v ∈ seen kernels (menu B) U := by
  have := finite_vertex (S:=S)
  let _ := Fintype.ofFinite (Vertex G S)
  obtain ⟨x,y,hx,hy,f,hf,b,ne⟩ := crossed.mp (crossing_outside hs v out)
  exact (visible B _).mpr ⟨b,x,y,⟨hx,hy,fun h => (hv h).elim⟩,f,hf,ne⟩

theorem regular_bound (hs : Stable U) (D : Finset S)
    (sub : ∀ s ∈ D, s ∉ B ∧ (s:G) ∉ constGroup hs)
    {r : ℕ} (ord : ∀ s : S, orderOf (s:G) = r) :
    D.card * Nat.card G ≤ (seen kernels (menu B) U).card * r := by
  let T := Σ s : D, Cycles (s.val:G)
  let M : T → ↥(seen kernels (menu B) U) :=
    fun v => ⟨.inl ⟨v.1.val,v.2⟩,regular_item B hs _ (sub _ v.1.property).1 (sub _ v.1.property).2⟩
  have inj : Function.Injective M := by
    rintro ⟨⟨a,ha⟩,u⟩ ⟨⟨b,hb⟩,v⟩ he
    have e : (⟨a,u⟩ : Vertex G S) = ⟨b,v⟩ := Sum.inl.inj (congrArg Subtype.val he)
    cases e
    rfl
  have le := Nat.card_le_card_of_injective M inj
  rw [Nat.card_eq_fintype_card (α := ↥(seen _ _ _)), Fintype.card_coe] at le
  apply le_trans _ (Nat.mul_le_mul_right r le)
  unfold T
  rw [Nat.card_sigma,sum_mul]
  have h (s : D) : Nat.card (Cycles (s.val:G)) * r = Nat.card G := by
    rw [← ord s,card_cycles]
  simp only [h,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,le_refl]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Finite G] [Fintype S] (B : Finset S) [Fintype (Item B)] {U : Space (Signals G)}

omit [Finite G] [Fintype (Item B)] in
theorem mono_gen (gen : generated (univ : Finset S) = ⊤)
    (hs : Stable U) (ins : ∀ s ∈ Bᶜ, (s:G) ∈ constGroup hs)
    (flat : Flat U true (generated B)) : Flat U true ⊤ := by
  intro x y _ f hf
  let g := fun t => f t true
  apply reach (B:=(univ : Finset S)) (x:=y) (y:=x) g
  · intro s _ z
    by_cases h : s ∈ B
    · exact flat _ _ ((cell_eq _ _ _).mpr (by
        rw [mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
        exact (generated B).inv_mem (gen_mem h))) f hf
    exact congrFun (const_right hs (show (s:G)*z*z⁻¹ ∈ constGroup hs by
      rw [mul_inv_cancel_right]
      exact ins _ (mem_compl.mpr h)) hf) _
  rw [gen,cell_eq]
  trivial

omit [Fintype S] [Finite G] in
theorem reserved_item (hs : Stable U) (flat : Flat U true (generated B))
    (s : S) (h : s ∈ B) (out : (s:G) ∉ constGroup hs) :
    ∀ d : Cell (generated B),
      Sum.inr (Sum.inl d) ∈ seen kernels (menu B) U := by
    intro d
    by_contra hn
    apply out
    intro f hf
    ext b
    cases b
    · let x := d.out
      have agree : (fun y => f (y*x⁻¹)) x false =
          (fun y => f (y*x⁻¹)) ((s:G)*x) false :=
        Classical.byContradiction fun diff => hn ((visible B _).mpr
          ⟨false,x,(s:G)*x,⟨rfl,Quotient.out_eq d,s,h,rfl⟩,_,hs x⁻¹ f hf,diff⟩)
      simpa only [mul_inv_cancel,mul_inv_cancel_right] using agree.symm
    · exact (flat 1 s ((cell_eq _ _ _).mpr (by simpa using gen_mem h)) f hf).symm

omit [Fintype S] in
theorem reserved (hs : Stable U) (flat : Flat U true (generated B))
    (s : S) (h : s ∈ B) (out : (s:G) ∉ constGroup hs) :
    Nat.card (Cell (generated B)) ≤ (seen kernels (menu B) U).card := by
  have item := reserved_item B hs flat s h out
  let M : Cell (generated B) → ↥(seen kernels (menu B) U) :=
    fun d => ⟨.inr (.inl d),item d⟩
  have inj : Function.Injective M := fun _ _ h => Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
  have card := Nat.card_le_card_of_injective M inj
  rwa [Nat.card_eq_fintype_card (α := ↥(seen _ _ _)),Fintype.card_coe] at card

theorem joint_bound (hs : Stable U) (flat : Flat U true (generated B))
    (s : S) (h : s ∈ B) (out : (s:G) ∉ constGroup hs)
    {r : ℕ} (ord : ∀ a : S, orderOf (a:G) = r)
    (outAll : ∀ s ∈ Bᶜ, (s:G) ∉ constGroup hs) :
    Bᶜ.card * Nat.card G + Nat.card (Cell (generated B)) * r ≤
      (seen kernels (menu B) U).card * r := by
  have item := reserved_item B hs flat s h out
  let T := Σ i : ↥(Bᶜ), Cycles (i.val:G)
  let M : T ⊕ Cell (generated B) → ↥(seen kernels (menu B) U) :=
    Sum.elim (fun v => ⟨.inl ⟨v.1.val,v.2⟩,
      regular_item B hs _ (mem_compl.mp v.1.property) (outAll _ v.1.property)⟩)
      (fun d => ⟨.inr (.inl d),item d⟩)
  have inj : Function.Injective M := by
    rintro (⟨⟨a,ha⟩,x⟩|u) (⟨⟨b,hb⟩,y⟩|v) he
    · have e : (⟨a,x⟩ : Vertex G S) = ⟨b,y⟩ := Sum.inl.inj (congrArg Subtype.val he)
      cases e
      rfl
    · exact (Sum.inl_ne_inr (congrArg Subtype.val he)).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val he)).elim
    exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val he)))
  have le := Nat.card_le_card_of_injective M inj
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := ↥(seen _ _ _)), Fintype.card_coe] at le
  apply le_trans _ (Nat.mul_le_mul_right r le)
  unfold T
  rw [add_mul,Nat.card_sigma,sum_mul]
  have h (s : ↥(Bᶜ)) : Nat.card (Cycles (s.val:G)) * r = Nat.card G := by
    rw [← ord s,card_cycles]
  simp only [h,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,le_refl]

theorem inside (gen : generated (univ : Finset S) = ⊤)
    (big : Nat.card (generated B) ≤ Nat.card (generated Bᶜ))
    (hs : Stable U) (ins : ∀ s ∈ Bᶜ, (s:G) ∈ constGroup hs)
    (flat : Flat U true (generated B)) :
    finrank Bit U ≤ (seen kernels (menu B) U).card + 2 := by
  have h := mono_gen B gen hs ins flat
  by_cases all : ∀ s ∈ B, (s:G) ∈ constGroup hs
  · have eq : constGroup hs = ⊤ := top_unique (gen ▸ gen_le _ (B:=(univ : Finset S))
      (fun s _ => if h : s ∈ B then all s h else ins _ (mem_compl.mpr h)))
    have c := flat_const hs false
    rw [eq] at c
    have d := dims c h
    rw [cell_top] at d
    omega
  push Not at all
  obtain ⟨s,hb,n⟩ := all
  have d := dims (flat_gen hs (b:=false) ins) h
  rw [cell_top] at d
  have a := cell_mono big
  have t := reserved B hs flat s hb n
  omega


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Finite G] {K : Subgroup G} {r : ℕ}

theorem size_one (ord : ∀ s : S, orderOf (s:G) = r)
    {s : S} (hs : (s:G) ∈ K) : r ≤ Nat.card K := by
  rw [← ord s,← Nat.card_zpowers]
  exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr hs)

theorem size_two (ord : ∀ s : S, orderOf (s:G) = r)
    (inj : Function.Injective fun s : S => Subgroup.zpowers (s:G))
    {s t : S} (ne : s ≠ t) (hs : (s:G) ∈ K) (ht : (t:G) ∈ K) :
    2*r ≤ Nat.card K := by
  have large : r < Nat.card K := by
    by_contra! h
    exact ne (inj ((Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hs)
      (by rw [Nat.card_zpowers,ord];exact h)).trans
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ht)
      (by rw [Nat.card_zpowers,ord];exact h)).symm))
  have dv := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hs)
  rw [Nat.card_zpowers,ord] at dv
  obtain ⟨a,ha⟩ := dv
  have le : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  rw [ha,mul_comm 2]
  exact Nat.mul_le_mul_left _ le

variable [Fintype S] (B : Finset S) [Fintype (Item B)] {U : Space (Signals G)}

theorem outside (ord : ∀ s : S, orderOf (s:G) = r) (rr : 3 ≤ r)
    (inj : Function.Injective fun s : S => Subgroup.zpowers (s:G))
    (many : r ≤ Bᶜ.card) (hn : B.Nonempty)
    (hs : Stable U) (out : ¬∀ s ∈ Bᶜ, (s:G) ∈ constGroup hs)
    (flat : Flat U true (generated B)) :
    finrank Bit U ≤ (seen kernels (menu B) U).card := by
  let L := constGroup hs
  let J := Bᶜ.filter fun s : S => (s:G) ∈ L
  let D := Bᶜ \ J
  have avail := regular_bound B hs D (by
    intro s h
    obtain ⟨p,q⟩ := mem_sdiff.mp h
    exact ⟨mem_compl.mp p,fun k => q (mem_filter.mpr ⟨p,k⟩)⟩) ord
  have ds : D.card + J.card = Bᶜ.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have get (s : S) (h : s ∈ J) : (s:G) ∈ L := (mem_filter.mp h).2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
  by_cases zero : J.card = 0
  · have all : ∀ s ∈ Bᶜ, (s:G) ∉ L := by
      intro s hs hi
      have m : s ∈ J := mem_filter.mpr ⟨hs,hi⟩
      rw [card_eq_zero.mp zero] at m
      exact notMem_empty _ m
    by_cases ins : ∀ s ∈ B, (s:G) ∈ constGroup hs
    · obtain ⟨s,h⟩ := hn
      have d := dims (flat_gen hs (b:=false) ins) flat
      have le := size_one ord (gen_mem h)
      have half : Nat.card (Cell (generated B)) * 2 ≤ Nat.card G :=
        (Nat.mul_le_mul_left _ (show 2 ≤ Nat.card (generated B) by omega)).trans_eq (cell_size _)
      calc
        _ ≤ Nat.card G * r := Nat.mul_le_mul_right _ (by omega)
        _ ≤ D.card * Nat.card G := by rw [mul_comm];exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := avail
    push Not at ins
    obtain ⟨s,h,n⟩ := ins
    have d := dims (flat_bot _) flat
    rw [cell_bot] at d
    calc
      _ ≤ (Nat.card G + Nat.card (Cell (generated B))) * r := Nat.mul_le_mul_right _ d
      _ ≤ Bᶜ.card * Nat.card G + Nat.card (Cell (generated B)) * r := by
        rw [add_mul,mul_comm (Nat.card G)]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ many) _
      _ ≤ _ := joint_bound B hs flat s h n ord all
  apply le_trans _ avail
  have p : 0 < D.card := by
    push Not at out
    obtain ⟨s,h,n⟩ := out
    exact card_pos.mpr ⟨s,mem_sdiff.mpr ⟨h,fun k => n (get _ k)⟩⟩
  have d := dims (flat_const hs false) (flat_const hs true)
  change finrank Bit U ≤ Nat.card (Cell L) + Nat.card (Cell L) at d
  have lower : 2*r ≤ D.card * Nat.card L := by
    by_cases small : J.card = 1
    · obtain ⟨s,h⟩ := card_pos.mp (show 0 < J.card by omega)
      exact Nat.mul_le_mul (by omega) (size_one ord (get _ h))
    obtain ⟨s,u,t,v,ne⟩ := one_lt_card.mp (show 1 < J.card by omega)
    exact (size_two ord inj ne (get _ u) (get _ v)).trans (Nat.le_mul_of_pos_left _ p)
  calc
    _ ≤ (Nat.card (Cell L) + Nat.card (Cell L))*r := Nat.mul_le_mul_right r d
    _ = Nat.card (Cell L)*(2*r) := by ring
    _ ≤ Nat.card (Cell L)*(D.card*Nat.card L) := Nat.mul_le_mul_left _ lower
    _ = _ := by rw [mul_left_comm,cell_size]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable (B : Finset S)

def zone (v : Vertex G S) : Cell (generated B) := cell (generated B) (pt_covers v).choose

theorem zone_eq {v : Vertex G S} (hv : v.1 ∈ B) {x : G} (h : hit v x) :
    zone B v = cell (generated B) x := hit_cell hv (pt_covers v).choose_spec h

structure Plan (F : Finset (Vertex G S)) (l r : Vertex G S → G) : Prop where
  ok : ∀ v, hit v (l v) ∧ hit v (r v)
  conn : ∀ f : G → Bit, (∀ v ∈ F, f (l v) = f (r v)) → ∀ x y, f x = f y
  rare : ∀ v ∈ F, v.1 ∈ B → ∀ w ∈ F, w.1 ∈ B → zone B v = zone B w → v = w
  lift : ∀ f : G → Bit, (∀ x y, cell (generated B) x = cell (generated B) y → f x = f y) →
    (∀ v ∉ F, v.1 ∉ B → f (l v) = f (r v)) → ∀ x y, f x = f y

variable [Finite G] [Fintype S] [Fintype (Item B)] {r : ℕ}

theorem mixed (gen : generated (univ : Finset S) = ⊤)
    (big : Nat.card (generated B) ≤ Nat.card (generated Bᶜ))
    (ord : ∀ s : S, orderOf (s:G) = r) (rr : 3 ≤ r)
    (inj : Function.Injective fun s : S => Subgroup.zpowers (s:G))
    (many : r ≤ Bᶜ.card) (hn : B.Nonempty) :
    ∃ p : Item B → ChoiceEdge G, (∀ i, p i ∈ menu B i) ∧
      ∀ b, LinkedBy (fun i => (p i).1) (fun i => (p i).2.1) (fun i => (p i).2.2) b := by
  have bound : Bound kernels (menu B) 2 := by
    apply bound_of_max
    intro m U hb hu hc
    have hs := stable B hb hu hc
    unfold Tight at hu
    by_cases flat : Flat U true (generated B)
    swap
    · have := all_dummies B flat
      omega
    by_cases ins : ∀ s ∈ Bᶜ, (s:G) ∈ constGroup hs
    · have := inside B gen big hs ins flat
      omega
    have := outside B ord rr inj many hn hs ins flat
    omega
  obtain ⟨p,hp,hd⟩ := select _ _ bound (menu_ne B hn)
  exact ⟨p,hp,linked_of_dim p hd⟩


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset

abbrev Slots (E : Type) := E × Bool

variable {E W : Type}

def meet (H : W → A → Prop) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ∃ x, H u x ∧ H v x
  symm := ⟨by rintro u v ⟨h,x,a,b⟩; exact ⟨h.symm,x,b,a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pair_color [Fintype W] (H : W → A → Prop)
    (matchable : ∃ M : (meet H).Subgraph, M.IsPerfectMatching) :
    ∃ c : W → A, (∀ w, H w (c w)) ∧ ∀ g : A → Bit, ∑ w, g (c w) = 0 := by
  obtain ⟨M,hm⟩ := matchable
  choose t ht uniq using SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm
  have inv : Function.Involutive t := fun w => (uniq (t w) w (ht w).symm).symm
  have pair (w : W) := M.adj_sub (ht w)
  choose q hq hq' using fun w => (pair w).2
  let e := Fintype.equivFin W
  let c := fun w => if e w < e (t w) then q w else q (t w)
  have diff (w : W) : e w ≠ e (t w) := fun eq => (pair w).ne (e.injective eq)
  have agree (w : W) : c w = c (t w) := by
    unfold c
    rw [inv w]
    rcases (diff w).lt_or_gt with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le]
  refine ⟨c,fun w => ?_,fun g => ?_⟩
  · unfold c
    split
    · exact hq w
    · simpa only [inv w] using hq' (t w)
  exact sum_involution (fun w _ => t w)
    (fun w _ => by rw [← agree];exact bit_add _) (fun w _ _ => (pair w).ne.symm)
    (fun _ _ => mem_univ _) (fun w _ => inv w)

theorem balanced_slots [Fintype E] (H : Slots E → A → Prop)
    (matchable : ∃ M : (meet H).Subgraph, M.IsPerfectMatching) :
    ∃ l r : E → A, Balanced l r ∧ ∀ e, H (e,false) (l e) ∧ H (e,true) (r e) := by
  obtain ⟨c,hc,sum⟩ := pair_color H matchable
  refine ⟨fun e => c (e,false), fun e => c (e,true), fun g => ?_,fun e => ⟨hc _,hc _⟩⟩
  simpa only [Fintype.sum_prod_type,Fintype.sum_bool,add_comm] using sum g


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable {E : Type} [Fintype E]

def Coherent (l r : E → A) (X : Set A) :=
  ∀ g : A → Bit, (∀ e, g (l e) = g (r e)) → ∀ x ∈ X, ∀ y ∈ X, g x = g y

/-- All components apart from the one containing X can be moved onto X by loops. -/
theorem cull (I : E → A → Prop) (l r : E → A) (X : Set A)
    (b : Balanced l r) (ok : ∀ e, I e (l e) ∧ I e (r e))
    (ne : X.Nonempty) (hits : ∀ e, ∃ x ∈ X, I e x) (c : Coherent l r X) :
    ∃ (U : Set A) (_ : Nonempty U) (s t : E → U), Linked s t ∧ Balanced s t ∧
      ∀ e, I e (s e) ∧ I e (t e) := by
  obtain ⟨a,ha⟩ := ne
  let U := {x : A | ∀ g : A → Bit, (∀ e, g (l e) = g (r e)) → g x = g a}
  have sub : X ⊆ U := fun _ h g hg => c g hg _ h a ha
  have keep (e : E) : l e ∈ U ↔ r e ∈ U :=
    ⟨fun h g hg => (hg e).symm.trans (h g hg),fun h g hg => (hg e).trans (h g hg)⟩
  choose p hp hi using hits
  let s := fun e => if h : l e ∈ U then (⟨l e,h⟩ : U) else ⟨p e,sub (hp e)⟩
  let t := fun e => if h : r e ∈ U then (⟨r e,h⟩ : U) else ⟨p e,sub (hp e)⟩
  let extend := fun g : U → Bit => fun x : A => if h : x ∈ U then g ⟨x,h⟩ else 0
  refine ⟨U,⟨a,sub ha⟩,s,t,fun g hg x y => ?_,fun g => ?_,fun e => ?_⟩
  · have eq (e : E) : extend g (l e) = extend g (r e) := by
      by_cases h : l e ∈ U
      · simpa only [s,t,extend,dif_pos h,dif_pos ((keep e).mp h)] using hg e
      · simp only [extend,dif_neg h,dif_neg (mt (keep e).mpr h)]
    have reach (x : U) : g x = extend g a := by
      simpa only [extend,dif_pos x.property] using x.property (extend g) eq
    exact (reach x).trans (reach y).symm
  · rw [← b (extend g)]
    apply sum_congr rfl
    intro e _
    by_cases h : l e ∈ U
    · simp only [s,t,extend,dif_pos h,dif_pos ((keep e).mp h)]
    · simp only [s,t,extend,dif_neg h,dif_neg (mt (keep e).mpr h),bit_add]
  · constructor
    · unfold s; split
      · exact (ok e).1
      · exact hi e
    · unfold t; split
      · exact (ok e).2
      · exact hi e


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable {E : Type}

theorem extract {l r : E → A} {a b : A} {w : List E} (tr : Trace l r a b w)
    (e : E) (he : e ∈ w) :
    ∃ (s t : List E) (p q : A), w = s ++ e :: t ∧ Trace l r a p s ∧ Trace l r q b t := by
  induction tr with
  | nil => simp at he
  | @cons a b c i w hi h ih =>
    rcases List.mem_cons.mp he with rfl|hw
    · exact ⟨[],_,a,b,rfl,.nil _,h⟩
    obtain ⟨s,t,p,q,rfl,h1,h2⟩ := ih hw
    exact ⟨i::s,t,p,q,rfl,.cons hi h1,h2⟩

theorem strip {w : List (Option E)} (h : none ∉ w) : ∃ t : List E, t.map some = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    obtain ⟨ne,hn⟩ := not_or.mp (mt List.mem_cons.mpr h)
    obtain ⟨t,rfl⟩ := ih hn
    cases i with
    | none => exact (ne rfl).elim
    | some e => exact ⟨e::t,rfl⟩

theorem order_extra [Fintype V] [Nonempty V] [DecidableEq V]
    (l r : Option V → A) (hl : Linked l r) (hb : Balanced l r)
    (adj : ∀ a i j, Touch l r (some i) a → Touch l r (some j) a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨w,z,tr,nd,cover⟩ := euler hl hb
  obtain ⟨s,t,p,q,rfl,h1,h2⟩ := extract tr none (cover none)
  have perm : (s ++ none :: t).Perm (none :: (t ++ s)) := by
    simpa only [List.cons_append] using (List.perm_append_comm (l₁:=s) (l₂:=none :: t))
  obtain ⟨hn,nd'⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨a,ha⟩ := strip hn
  have full (v : V) : v ∈ a := by
    have := perm.mem_iff.mp (cover (some v))
    simpa [← ha] using this
  have nodup : a.Nodup := List.Nodup.of_map some (ha.symm ▸ nd')
  refine path_of_order a (List.ne_nil_of_mem (full (Classical.arbitrary V))) ?_ nodup full
  let R : Option V → Option V → Prop := fun i j => ∀ x y, i = some x → j = some y → Γ.Adj x y
  have chain : (t ++ s).IsChain R := by
    apply (h2.append h1).chain _ nd'
    rintro u i j hi hj ne x y rfl rfl
    exact adj u _ _ hi hj (fun h => ne (congrArg some h))
  rw [← ha,List.isChain_map] at chain
  exact chain.imp fun i j h => h _ _ rfl rfl


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset

def extra (I : V → A → Prop) : Option V → A → Prop
  | none, _ => True
  | some v, x => I v x

def free (H : Slots V → A → Prop) (s : Slots (Option V)) : A → Prop :=
  extra (fun e => H (e,s.2)) s.1

def Span (H : Slots V → A → Prop) (X : Set A) :=
  ∀ g : A → Bit, (∀ e, ∃ l r, H (e,false) l ∧ H (e,true) r ∧ g l = g r) →
    ∀ x ∈ X, ∀ y ∈ X, g x = g y

/-- Each slot supplies an endpoint for its label. An unrestricted extra label provides
the cut in the final circuit. We only require the covered points X to stay together. -/
theorem repair [Finite V] [Nonempty V] [DecidableEq V] (I : V → A → Prop)
    (adj : ∀ a i j, I i a → I j a → i ≠ j → Γ.Adj i j)
    (H : Slots V → A → Prop) (inc : ∀ e b x, H (e,b) x → I e x)
    (X : Set A) (ne : X.Nonempty) (hits : ∀ e, ∃ x ∈ X, I e x)
    (span : Span H X)
    (matchable : ∃ M : (meet (free H)).Subgraph, M.IsPerfectMatching) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite V
  obtain ⟨l,r,hb,h⟩ := balanced_slots _ matchable
  have ok (v : Option V) : extra I v (l v) ∧ extra I v (r v) := by
    cases v with
    | none => exact ⟨trivial,trivial⟩
    | some v => exact ⟨inc _ false _ (h (some v)).1,inc _ true _ (h (some v)).2⟩
  have cover (v : Option V) : ∃ x ∈ X, extra I v x := by
    cases v with
    | none => exact ⟨_,ne.choose_spec,trivial⟩
    | some v => exact hits v
  have coh : Coherent l r X :=
    fun g hg => span g (fun e => ⟨_,_,(h (some e)).1,(h (some e)).2,hg (some e)⟩)
  obtain ⟨U,nu,s,t,ls,bs,ad⟩ := cull _ _ _ _ hb ok ne cover coh
  have step (e : V) (a : U) (touch : Touch s t (some e) a) : I e a := by
    rcases touch with rfl|rfl
    · exact (ad (some e)).1
    · exact (ad (some e)).2
  exact order_extra s t ls bs fun a i j hi hj => adj _ _ _ (step i a hi) (step j a hj)


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable {W I : Type} [Fintype W]

def load (H : W → A → Prop) (Z : Set A) : ℕ :=
  (univ.filter fun w => ∀ x, H w x → x ∈ Z).card

def roundUp (n : ℕ) := n + n%2

theorem round_mono : Monotone roundUp := by
  intro a b h
  unfold roundUp
  omega

def Affordable (H : W → A → Prop) :=
  ∀ (I : Type) [Fintype I] (c : A → I),
    ∑ i, roundUp (load H {x | c x = i}) ≤ Fintype.card W

theorem round_components (B : SimpleGraph W) [Fintype B.ConnectedComponent] :
    ∑ i : B.ConnectedComponent, roundUp i.supp.ncard =
      Fintype.card W + B.oddComponents.ncard := by
  have cnt (i : B.ConnectedComponent) : i.supp.ncard =
      (univ.filter fun w => B.connectedComponentMk w = i).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have mass : ∑ i : B.ConnectedComponent, i.supp.ncard = Fintype.card W := by
    simp_rw [cnt]
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ] using
      sum_fiberwise (s:=univ) B.connectedComponentMk (fun _ => (1:ℕ))
  have par (i : B.ConnectedComponent) : i.supp.ncard % 2 =
      if i ∈ B.oddComponents then 1 else 0 := by
    change _ = if Odd i.supp.ncard then 1 else 0
    simp only [Nat.odd_iff];split <;> omega
  unfold roundUp
  rw [sum_add_distrib,mass]
  congr 1
  simp_rw [par]
  rw [← card_filter,Set.ncard_eq_toFinset_card']
  congr 1
  ext i; simp


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable {W : Type} [Fintype W]

theorem match_of_affordable (H : W → A → Prop) (h : Affordable H) :
    ∃ M : (meet H).Subgraph, M.IsPerfectMatching := by
  apply SimpleGraph.tutte.mpr
  intro U bad
  let D := (⊤ : (meet H).Subgraph).deleteVerts U
  let B := D.coe
  let _ := Fintype.ofFinite B.ConnectedComponent
  let _ := Fintype.ofFinite ↥D.verts
  change U.ncard < B.oddComponents.ncard at bad
  obtain ⟨i,_⟩ := Set.nonempty_of_ncard_ne_zero (show B.oddComponents.ncard ≠ 0 by omega)
  have pick (x : A) : ∃ j, ∀ w : ↥D.verts, H w.val x → B.connectedComponentMk w = j := by
    by_cases has : ∃ w : ↥D.verts, H w.val x
    swap
    · exact ⟨i,fun w hw => (has ⟨w,hw⟩).elim⟩
    obtain ⟨z,hz⟩ := has
    refine ⟨B.connectedComponentMk z,fun w hw => ?_⟩
    by_cases eq : w.val = z.val
    · exact congrArg B.connectedComponentMk (Subtype.ext eq)
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact SimpleGraph.Subgraph.Adj.coe (H:=D) (SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨by trivial,w.property.2,by trivial,z.property.2,eq,x,hw,hz⟩)
  choose c hc using pick
  have enough (j : B.ConnectedComponent) : j.supp.ncard ≤ load H {x | c x = j} := by
    rw [Set.ncard_eq_toFinset_card']
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro w hw
    have eq : B.connectedComponentMk w = j :=
      (j.mem_supp_iff w).mp (Set.mem_toFinset.mp hw)
    exact mem_filter.mpr ⟨mem_univ _,fun x hx => (hc x w hx).symm.trans eq⟩
  have le := le_trans (sum_le_sum (s:=univ) (fun j _ => round_mono (enough j))) (h _ c)
  rw [round_components B] at le
  have eq : D.verts = Uᶜ := by ext w; simp [D]
  have mass : Fintype.card ↥D.verts + U.ncard = Fintype.card W := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,eq]
    rw [add_comm,Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]
  omega


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable {W : Type} [Fintype W]

theorem affordable_of_matching (H : W → A → Prop)
    (matchable : ∃ M : (meet H).Subgraph, M.IsPerfectMatching) :
    Affordable H := by
  obtain ⟨p,hp,even⟩ := pair_color _ matchable
  intro I _ c
  let d := fun i => univ.filter (fun w => c (p w) = i)
  have mass : ∑ i, (d i).card = Fintype.card W := by
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,d] using
      sum_fiberwise (s:=univ) (fun w => c (p w)) (fun _ => (1:ℕ))
  rw [← mass]
  apply sum_le_sum
  intro i _
  have small : load H {x | c x = i} ≤ (d i).card := card_le_card (by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2 _ (hp w)⟩)
  have eq := even (fun x => if c x = i then 1 else 0)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at eq
  have dv : 2 ∣ (d i).card := (ZMod.natCast_eq_zero_iff _ _).mp eq
  apply (round_mono small).trans
  exact le_of_eq (by simp [roundUp,Nat.mod_eq_zero_of_dvd dv])


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable [Fintype V]

def Permit (H : Slots V → A → Prop) :=
  ∀ (I : Type) [Fintype I] (c : A → I),
    ∑ i, roundUp (load H {x | c x = i}) ≤ 2 * Fintype.card V + 2

theorem load_free [Inhabited V] (H : Slots V → A → Prop) {Z : Set A} (hz : Z ≠ Set.univ) :
    load (free H) Z = load H Z := by
  refine card_bij' (fun s _ => (s.1.get!,s.2)) (fun s _ => (some s.1,s.2)) ?_ ?_ ?_ ?_
  · rintro ⟨_|e,b⟩ h
    · exact (hz (Set.eq_univ_of_forall (fun x => (mem_filter.mp h).2 x trivial))).elim
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro s h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · rintro ⟨_|e,b⟩ h
    · exact (hz (Set.eq_univ_of_forall (fun x => (mem_filter.mp h).2 x trivial))).elim
    · rfl
  · intro s h; rfl

theorem affordable_free [Nonempty V] (H : Slots V → A → Prop)
    (hn : ∀ s, ∃ x, H s x) (h : Permit H) : Affordable (free H) := by
  intro I _ c
  have card : Fintype.card (Slots (Option V)) = 2*Fintype.card V+2 := by
    simp [Slots];omega
  rw [card]
  by_cases all : ∃ i, {x | c x = i} = (Set.univ : Set A)
  · obtain ⟨i,hi⟩ := all
    rw [sum_eq_single i]
    · rw [hi]
      simp only [load,Set.mem_univ,implies_true,filter_true_of_mem,card_univ,card,roundUp]
      omega
    · intro j _ ne
      have empty : (univ.filter fun s => ∀ x, free H s x → x ∈ {x | c x = j}) = ∅ := by
        ext s
        simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        intro hz
        obtain ⟨x,hx⟩ : ∃ x, free H s x := by
          rcases s with ⟨_|v,b⟩
          · obtain ⟨x,_⟩ := hn (Classical.arbitrary V,false)
            exact ⟨x,trivial⟩
          · exact hn (v,b)
        have eq : c x = i := Set.eq_univ_iff_forall.mp hi x
        exact ne ((show c x = j from hz x hx).symm.trans eq)
      unfold load
      rw [empty];rfl
    · simp
  let _ := Classical.inhabited_of_nonempty (inferInstance : Nonempty V)
  push Not at all
  simp_rw [fun i => load_free H (all i)]
  exact h _ c


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}
open Clique Finset
variable {W I : Type} [Fintype W]

def crossing (H : W → A → Prop) (c : A → I) : Finset W :=
  univ.filter (fun w => ∃ x y, H w x ∧ H w y ∧ c x ≠ c y)

def oddParts [Fintype I] (H : W → A → Prop) (c : A → I) :=
  univ.filter (fun i => Odd (load H {x | c x = i}))

theorem mem_cross (H : W → A → Prop) (c : A → I) (w : W) :
    w ∈ crossing H c ↔ ∃ x y, H w x ∧ H w y ∧ c x ≠ c y := by simp [crossing]

variable [Fintype I]

theorem sum_load (H : W → A → Prop) (hn : ∀ s, ∃ x, H s x) (c : A → I) :
    (∑ i, load H {x | c x = i}) + (crossing H c).card = Fintype.card W := by
  choose p hp using hn
  let Z := crossing H c
  have eq (i : I) : load H {x | c x = i} = (Zᶜ.filter fun w => c (p w) = i).card := by
    unfold load
    congr 1
    ext w
    simp only [mem_filter,mem_univ,true_and,Set.mem_ofPred,mem_compl,Z,mem_cross]
    refine ⟨fun h => ⟨?_,h _ (hp w)⟩,fun h x hx => ?_⟩
    · rintro ⟨x,y,hx,hy,ne⟩
      exact ne ((h x hx).trans (h y hy).symm)
    · exact (Classical.byContradiction fun ne => h.1 ⟨x,p w,hx,hp w,ne⟩ :
        c x = c (p w)).trans h.2
  simp_rw [eq]
  have z : ∑ i, (Zᶜ.filter fun w => c (p w) = i).card = Zᶜ.card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      sum_fiberwise (s:=Zᶜ) (fun w => c (p w)) (fun _ => (1:ℕ))
  rw [z]
  exact card_compl_add_card Z

theorem sum_tax (H : W → A → Prop) (hn : ∀ s, ∃ x, H s x) (c : A → I) :
    (∑ i, roundUp (load H {x | c x = i})) + (crossing H c).card =
      Fintype.card W + (oddParts H c).card := by
  have par (n : ℕ) : n % 2 = if Odd n then 1 else 0 := by
    simp only [Nat.odd_iff];split <;> omega
  unfold roundUp
  rw [sum_add_distrib,add_right_comm,sum_load H hn c]
  simp_rw [par]
  rw [← card_filter]
  rfl

theorem permit_iff [Fintype V] (H : Slots V → A → Prop) (hn : ∀ s, ∃ x, H s x) :
    Permit H ↔ ∀ (J : Type) [Fintype J] (c : A → J),
      (oddParts H c).card ≤ (crossing H c).card + 2 := by
  have card : Fintype.card (Slots V) = 2 * Fintype.card V := by simp [Slots,mul_comm]
  constructor <;> intro h J fj c <;> have t := sum_tax H hn c <;> have h' := h _ c <;> omega


end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
open Stitch
variable [Fintype G] {J : Type} (B : Finset S) (d : Cell (generated B)) (c : G → J)

def tones := (sector B d).image c
def layer (i : J) := (sector B d).filter fun x => c x = i

theorem layer_valid (many : 2 ≤ (tones B d c).card)
    (i : J) (hi : i ∈ tones B d c) : Valid B d (layer B d c i) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine ⟨⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,filter_subset _ _,fun h => ?_⟩
  have sm : (tones B d c).card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp (h hp)).2.trans (mem_filter.mp (h hq)).2.symm)
  omega

variable [Fintype (Vertex G S)]

def taxed := (crossing (hit (G:=G) (S:=S)) c).filter
    (fun v => v.1 ∈ B ∧ zone B v = d)

theorem at_point (x : G) : units B (layer B d c (c x)) x ≤
    ((taxed B d c).filter fun v => hit v x).card := by
  apply card_le_card_of_injOn (fun s : S => point s x) _
    (show Function.Injective (fun s : S => point s x) from fun a b e => congrArg Sigma.fst e).injOn
  intro s h
  obtain ⟨hs,hx,out⟩ := mem_filter.mp h
  have eq := (mem_filter.mp hx).1
  have bad : c x ≠ c ((s:G)*x) := fun e => out
    (mem_filter.mpr ⟨(in_sector B d hs x).mpr eq,e.symm⟩)
  have he : hit (point s x) ((s:G)*x) := by
    change point s _ = _
    symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  have paid : point s x ∈ crossing hit c := (mem_cross _ _ _).mpr ⟨x,_,rfl,he,bad⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨paid,hs,?_⟩,rfl⟩
  exact (zone_eq B (v:=point s x) hs (x:=x) rfl).trans ((mem_sector _ _ _).mp eq)

theorem by_point (x : G) : (∑ i ∈ tones B d c, units B (layer B d c i) x) ≤
    ((taxed B d c).filter fun v => hit v x).card := by
  refine le_trans ?_ (at_point B d c x)
  have empty (i : J) (ne : i ≠ c x) : units B (layer B d c i) x = 0 := by
    simp [units,layer,Ne.symm ne]
  by_cases h : c x ∈ tones B d c
  · rw [sum_eq_single_of_mem _ h (fun i _ ne => empty i ne)]
  rw [sum_eq_zero (fun i hi => empty i (fun e => h (e ▸ hi)))]
  exact Nat.zero_le _

theorem count_cross {r : ℕ} (ord : ∀ s : S, orderOf (s:G) = r)
    (one : ∀ s ∈ B, (s:G) ≠ 1) (many : 2 ≤ (tones B d c).card) :
    (tones B d c).card * B.card ≤ (taxed B d c).card * r := by
  have le := sum_le_sum (s:=tones B d c) (fun i hi => expense one (layer_valid B d c many i hi))
  simp only [sum_const,smul_eq_mul,boundary] at le
  rw [sum_comm] at le
  apply le_trans le
  apply le_trans (sum_le_sum (s:=univ) (fun x _ => by_point B d c x))
  simp only [card_filter]
  rw [sum_comm]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  apply le_of_eq
  apply sum_congr rfl
  intro v _
  rw [← card_filter]
  have eq : (univ.filter fun x => hit v x) =
      (univ.filter fun x : G => (Quotient.mk _ x : Cycles (v.1:G)) = v.2) := by
    ext x; simp [hit_iff]
  rw [eq,Core.count_coset,ord]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

variable [Fintype G] {B : Finset S} {d : Cell (generated B)}
variable {r : ℕ}

theorem mass_mod (X : Finset G) (s : S) (ord : orderOf (s:G) = r)
    (miss : Option (Cycles (s:G)))
    (uniform : ∀ i : Cycles (s:G), some i ≠ miss →
      ∀ x y, Quotient.mk _ x = i → Quotient.mk _ y = i → x ∈ X → y ∈ X) :
    r ∣ X.card - (X.filter fun x => some (Quotient.mk _ x) = miss).card := by
  let _ := Fintype.ofFinite (Cycles (s:G))
  let p : G → Cycles (s:G) := fun x => Quotient.mk _ x
  let Y := X.filter fun x => some (p x) ≠ miss
  have eq : X.card - (X.filter fun x => some (p x) = miss).card = Y.card := by
    have := card_filter_add_card_filter_not (s:=X) (fun x => some (p x) = miss)
    rw [← this,Nat.add_sub_cancel_left]
  rw [eq]
  have cnt : ∑ i, (Y.filter fun x => p x = i).card = Y.card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using sum_fiberwise (s:=Y) p (fun _ => (1:ℕ))
  rw [← cnt]
  apply dvd_sum
  intro i _
  by_cases hn : (Y.filter fun x => p x = i).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨h,ex⟩ := mem_filter.mp hx
    obtain ⟨m,ne⟩ := mem_filter.mp h
    rw [ex] at ne
    have full : (Y.filter fun x => p x = i) = univ.filter (fun x => p x = i) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      refine ⟨And.right,fun hy => ⟨mem_filter.mpr ⟨uniform i ne x y ex hy m,?_⟩,hy⟩⟩
      rwa [hy]
    rw [full]
    change r ∣ (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s:G)) = i).card
    rw [Core.count_coset,ord]
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact dvd_zero _

theorem uniform_div (X : Finset G) (s : S) (ord : orderOf (s:G) = r)
    (uniform : ∀ x y, point s x = point s y → x ∈ X → y ∈ X) : r ∣ X.card := by
  have h := mass_mod X s ord none (fun i _ x y hx hy =>
    uniform x y (by simp [point,hx,hy]))
  simpa using h


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable [Fintype G] [Fintype (Vertex G S)] {B : Finset S}
  {d : Cell (generated B)} {J : Type} {c : G → J} {r : ℕ}

theorem tax_mem {v : Vertex G S} {x y : G} (hv : v.1 ∈ B) (hx : hit v x) (hy : hit v y)
    (dx : x ∈ sector B d) (ne : c x ≠ c y) : v ∈ taxed B d c :=
  mem_filter.mpr ⟨(mem_cross _ _ _).mpr ⟨_,_,hx,hy,ne⟩,hv,
    (zone_eq B hv hx).trans ((mem_sector _ _ _).mp dx)⟩

theorem zone_mem {v : Vertex G S} (hv : v ∈ taxed B d c) {x : G} (h : hit v x) :
    x ∈ sector B d := by
  obtain ⟨_,hb,hg⟩ := mem_filter.mp hv
  exact (mem_sector _ _ _).mpr ((zone_eq B hb h).symm.trans hg)

theorem at_least_two (ord : ∀ s : S, orderOf (s:G) = r) (large : 2 ≤ B.card)
    {v : Vertex G S} (hv : v ∈ taxed B d c) : 2 ≤ (taxed B d c).card := by
  by_contra! h
  have uniq := card_le_one.mp (show (taxed B d c).card ≤ 1 by omega)
  obtain ⟨x,y,hx,hy,ne⟩ := (mem_cross _ _ _).mp (mem_filter.mp hv).1
  let X := layer B d c (c x)
  have no (s : S) (hs : s ∈ B) (p q : G) (eq : point s p = point s q)
      (hp : p ∈ X) (diff : point s p ≠ v) : q ∈ X := by
    obtain ⟨m,n⟩ := mem_filter.mp hp
    have hg : hit (point s p) q := eq.symm
    have same : c p = c q := Classical.byContradiction fun k =>
      diff (uniq _ (tax_mem (v:=point s p) hs rfl hg m k) _ hv)
    exact mem_filter.mpr ⟨(mem_sector B d _).mpr ((hit_cell (v:=point s p) hs rfl hg).symm.trans
      ((mem_sector _ _ _).mp m)),same.symm.trans n⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < B.card from large)
  obtain ⟨t,ht,td⟩ : ∃ t ∈ B, t ≠ v.1 := by
    by_cases h : a = v.1
    · exact ⟨b,hb,h ▸ ab.symm⟩
    exact ⟨a,ha,h⟩
  have dv := uniform_div X t (ord t) (fun p q eq hp =>
    no t ht p q eq hp (fun k => td (congrArg Sigma.fst k)))
  let Z := X.filter fun p => some (Quotient.mk _ p) = some v.2
  have sub : Z ⊆ X := filter_subset _ _
  have rem : r ∣ X.card - Z.card := by
    apply mass_mod X v.1 (ord v.1) (some v.2)
    intro i hi p q h₁ h₂ hp
    apply no v.1 (mem_filter.mp hv).2.1 p q (by simp [point,h₁,h₂]) hp
    intro he
    exact hi (congrArg some (h₁.symm.trans (hit_iff.mp he)))
  have dz : r ∣ Z.card := by
    have := Nat.dvd_sub dv rem
    rwa [Nat.sub_sub_self (card_le_card sub)] at this
  have pos : 0 < Z.card := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨mem_filter.mpr ⟨zone_mem hv hx,rfl⟩,congrArg some (hit_iff.mp hx)⟩⟩
  have small : Z ⊂ (univ.filter fun p : G => Quotient.mk _ p = v.2) := by
    refine ⟨fun p hp => mem_filter.mpr ⟨mem_univ _,Option.some.inj (mem_filter.mp hp).2⟩,?_⟩
    intro k
    exact ne (mem_filter.mp (sub (k (mem_filter.mpr ⟨mem_univ _,hit_iff.mp hy⟩)))).2.symm
  have lt := card_lt_card small
  rw [Core.count_coset,ord] at lt
  exact lt.not_ge (Nat.le_of_dvd pos dz)


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable [Fintype G] [Fintype (Vertex G S)] {B : Finset S}
  {d : Cell (generated B)} {J : Type} {c : G → J} {r : ℕ}

theorem tones_le (ord : ∀ s : S, orderOf (s:G) = r) (rr : 3 ≤ r)
    (wide : r ≤ 2 * B.card) (many : 2 ≤ (tones B d c).card) :
    (tones B d c).card ≤ 2 * (taxed B d c).card := by
  have one (s : S) (_ : s ∈ B) : (s:G) ≠ 1 := by
    intro he
    have := ord s
    rw [he,orderOf_one] at this
    omega
  have le := count_cross B d c ord one many
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B.card by omega)
  calc
    _ ≤ _ := le
    _ ≤ (taxed B d c).card * (2 * B.card) := Nat.mul_le_mul_left _ wide
    _ = _ := by ring

/-- If a crossing label sees only two colors, identify them. The number of
crossings decreases while the number of colors drops by at most one. -/
theorem saving (ord : ∀ s : S, orderOf (s:G) = r) (rr : 3 ≤ r)
    (wide : r ≤ 2 * B.card) {v : Vertex G S} (hv : v ∈ taxed B d c)
    (a b : J) (few : ∀ x, hit v x → c x = a ∨ c x = b) :
    (tones B d c).card + 1 ≤ 2 * (taxed B d c).card := by
  let m := fun i : J => if i = b then a else i
  have sz : (tones B d c).card ≤ (tones B d (m ∘ c)).card + 1 := by
    have sub : tones B d c ⊆ insert b (tones B d (m ∘ c)) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      by_cases h : c x = b
      · exact mem_insert.mpr (.inl h)
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨x,hx,if_neg h⟩))
    exact (card_le_card sub).trans (card_insert_le _ _)
  have tax : taxed B d (m ∘ c) ⊂ taxed B d c := by
    constructor
    · intro u hu
      obtain ⟨k,s,t⟩ := mem_filter.mp hu
      obtain ⟨x,y,hx,hy,n⟩ := (mem_cross _ _ _).mp k
      exact mem_filter.mpr ⟨(mem_cross _ _ _).mpr ⟨_,_,hx,hy,fun h => n (congrArg m h)⟩,s,t⟩
    intro h
    obtain ⟨x,y,hx,hy,n⟩ := (mem_cross _ _ _).mp (mem_filter.mp (h hv)).1
    have f (p : G) (hp : hit v p) : m (c p) = a := by
      rcases few p hp with h|h <;> simp [m,h]
    exact n ((f x hx).trans (f y hy).symm)
  have lt := card_lt_card tax
  by_cases many : 2 ≤ (tones B d (m ∘ c)).card
  · have := tones_le ord rr wide many;omega
  have := at_least_two ord (by omega) hv
  omega


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable (B : Finset S) (d : Cell (generated B))
  (F : Finset (Vertex G S)) (l r : Vertex G S → G)

def here (v : Vertex G S) := v.1 ∈ B ∧ zone B v = d

def secure (v : Vertex G S) (x y : G) :=
  ∀ f : G → Bit, (∀ w ∈ F, w ≠ v → f (l w) = f (r w)) → f x = f y

def lockedSlots (w : Slots (Vertex G S)) (x : G) : Prop :=
  let v := w.1
  let y := if w.2 then r v else l v
  hit v x ∧ (¬here B d v → x = y) ∧ (v ∈ F → secure F l r v x y)

structure State [Fintype (Vertex G S)] : Prop where
  ok : ∀ v, hit v (l v) ∧ hit v (r v)
  conn : ∀ f : G → Bit, (∀ v ∈ F, f (l v) = f (r v)) → ∀ x y, f x = f y
  rare : ∀ v ∈ F, v.1 ∈ B → ∀ w ∈ F, w.1 ∈ B → zone B v = zone B w → v = w
  even : Balanced (cell (generated B) ∘ l) (cell (generated B) ∘ r)

variable {B F l r} [Fintype (Vertex G S)] (s : State B F l r)

include s in
theorem State.home (v : Vertex G S) :
    lockedSlots B d F l r (v,false) (l v) ∧ lockedSlots B d F l r (v,true) (r v) :=
  ⟨⟨(s.ok _).1,fun _ => rfl,fun _ _ _ => rfl⟩,
   ⟨(s.ok _).2,fun _ => rfl,fun _ _ _ => rfl⟩⟩

include s in
theorem State.sides (v : Vertex G S) (x : G) :
    secure F l r v x (l v) ∨ secure F l r v x (r v) := by
  by_contra! h
  obtain ⟨a,b⟩ := h
  unfold secure at a b
  push Not at a b
  obtain ⟨f,hf,fn⟩ := a
  obtain ⟨g,hg,gn⟩ := b
  have sm (k : G → Bit) (hk : ∀ w ∈ F, w ≠ v → k (l w) = k (r w))
      (eq : k (l v) = k (r v)) : ∀ y z, k y = k z := by
    apply s.conn
    intro w hw
    by_cases h : w = v
    · rwa [h]
    exact hk w hw h
  have nf : f (l v) ≠ f (r v) := fun e => fn (sm f hf e _ _)
  have ng : g (l v) ≠ g (r v) := fun e => gn (sm g hg e _ _)
  have fixed : (f+g) (l v) = (f+g) (r v) :=
    (by decide : ∀ i j k l : Bit, i ≠ j → k ≠ l → i+k = j+l) _ _ _ _ nf ng
  have eq := sm (f+g) (fun w hw ne => congrArg₂ (· + ·) (hf w hw ne) (hg w hw ne))
    fixed x (l v)
  exact (by decide : ∀ a b c d e : Bit, a ≠ b → c ≠ d → e ≠ d → a+c = b+e → False)
    _ _ _ _ _ fn gn ng eq

include s in
theorem State.cover {v : Vertex G S} (hv : here B d v) {x : G} (hx : hit v x) :
    lockedSlots B d F l r (v,false) x ∨ lockedSlots B d F l r (v,true) x := by
  rcases s.sides v x with h|h
  · exact .inl ⟨hx,fun n => (n hv).elim,fun _ => h⟩
  exact .inr ⟨hx,fun n => (n hv).elim,fun _ => h⟩


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

variable [Fintype (Vertex G S)] {B : Finset S}
  {F : Finset (Vertex G S)} {l r : Vertex G S → G}

theorem initial (p : Plan B F l r) : ∃ t, State B F l t := by
  let c := fun v : Vertex G S => decide (v ∉ F ∧ v.1 ∉ B)
  let π := cell (generated B)
  have link : LinkedBy c (π ∘ l) (π ∘ r) true := by
    intro f h x y
    have eq := p.lift (fun x => f (π x)) (fun _ _ g => congrArg f g)
      (fun v i j => h v (by simp [c,i,j])) x.out y.out
    simpa only [π,cell,Quotient.out_eq] using eq
  obtain ⟨a,ha⟩ := parity_correction c _ _ link
  let t := fun v => if c v ∧ a v = 0 then l v else r v
  refine ⟨t,?_,?_,p.rare,?_⟩
  · intro v
    unfold t
    split
    · exact ⟨(p.ok v).1,(p.ok v).1⟩
    exact p.ok _
  · intro f hf
    apply p.conn
    intro v hv
    simpa only [t,c,hv,not_true_eq_false,false_and,decide_false,Bool.false_eq_true,if_false] using
      hf v hv
  intro f
  rw [← ha f]
  apply sum_congr rfl
  intro v _
  change f (π (l v)) + f (π (t v)) = _
  by_cases hv : c v = true
  · by_cases av : a v = 0
    · simp [t,hv,av,bit_add]
    simp [t,hv,bit_nonzero _ av]
  simp [t,hv]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable [Fintype (Vertex G S)] {B : Finset S}
  {F : Finset (Vertex G S)} {l r : Vertex G S → G} {d : Cell (generated B)}
  {a b : Vertex G S → G}
  (h : ∀ v, lockedSlots B d F l r (v,false) (a v) ∧ lockedSlots B d F l r (v,true) (b v))

include h in
theorem agree (s : State B F l r) (v : Vertex G S) :
    (l v = a v ∧ r v = b v) ∨
    (cell (generated B) (l v) = d ∧ cell (generated B) (a v) = d ∧
     cell (generated B) (r v) = d ∧ cell (generated B) (b v) = d) := by
  by_cases e : here B d v
  · have key (x : G) (hx : hit v x) : cell (generated B) x = d :=
      (zone_eq B e.1 hx).symm.trans e.2
    exact .inr ⟨key _ (s.ok v).1,key _ (h v).1.1,key _ (s.ok v).2,key _ (h v).2.1⟩
  exact .inl ⟨((h v).1.2.1 e).symm,((h v).2.2.1 e).symm⟩

include h in
theorem update (s : State B F l r) : State B F a b := by
  refine ⟨fun v => ⟨(h v).1.1,(h v).2.1⟩,?_,s.rare,?_⟩
  · intro f hf
    apply s.conn
    intro v hv
    by_cases hd : here B d v
    swap
    · have h₁ : a v = l v := (h v).1.2.1 hd
      have h₂ : b v = r v := (h v).2.2.1 hd
      rw [← h₁,← h₂,hf v hv]
    have same (u : Vertex G S) (hu : u ∈ F) (ne : u ≠ v) : f (l u) = f (r u) := by
      have no : ¬here B d u := fun ok => ne (s.rare _ hu ok.1 _ hv hd.1 (ok.2.trans hd.2.symm))
      have h₁ : a u = l u := (h u).1.2.1 no
      have h₂ : b u = r u := (h u).2.2.1 no
      rw [← h₁,← h₂,hf u hu]
    have e₁ : f (a v) = f (l v) := (h v).1.2.2 hv f same
    have e₂ : f (b v) = f (r v) := (h v).2.2.2 hv f same
    rw [← e₁,← e₂,hf v hv]
  intro f
  rw [← s.even f]
  apply sum_congr rfl
  intro v _
  simp only [Function.comp_apply]
  rcases agree h s v with ⟨e,g⟩|⟨e,g,i,j⟩
  · rw [e,g]
  rw [e,g,i,j]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable {A V : Type} [Fintype A] [Fintype V] (H : Slots V → A → Prop)

def mapped (p : A → A) (s : Slots V) (x : A) : Prop := ∃ y, H s y ∧ p y = x

omit [Fintype A] in
theorem vacant (hn : ∀ s, ∃ x, H s x) (p : A → A) (X : Set A)
    (miss : ∀ x, p x ∉ X) : load (mapped H p) X = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨x,hx⟩ := hn s
  exact miss x ((mem_filter.mp hs).2 _ ⟨x,hx,rfl⟩)

theorem reasonable (hn : ∀ s, ∃ x, H s x) (p : A → A)
    (room : ∀ (I : Type) [Fintype I] (c : A → I),
      (univ.image (c ∘ p)).card ≤ (crossing H (c ∘ p)).card + 1) :
    Affordable (mapped H p) := by
  intro I fi c
  have ok (s : Slots V) : ∃ x, mapped H p s x := by
    obtain ⟨x,hx⟩ := hn s
    exact ⟨_,x,hx,rfl⟩
  have sub : oddParts (mapped H p) c ⊆ univ.image (c ∘ p) := by
    intro i hi
    have h := (mem_filter.mp hi).2
    by_contra no
    have z : load (mapped H p) {x | c x = i} = 0 := by
      apply vacant H hn
      intro x e
      exact no (mem_image.mpr ⟨x,mem_univ _,e⟩)
    rw [z] at h
    simp at h
  have inc : crossing H (c ∘ p) ⊆ crossing (mapped H p) c := by
    intro s hs
    obtain ⟨x,y,hx,hy,ne⟩ := (mem_cross _ _ _).mp hs
    exact (mem_cross _ _ _).mpr ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,ne⟩
  have count := (card_le_card sub).trans (room _ c)
  have size := card_le_card inc
  have tax := sum_tax _ ok c
  have even : 2 ∣ ∑ i, roundUp (load (mapped H p) {x | c x = i}) := by
    apply dvd_sum
    intro i _
    unfold roundUp
    omega
  have card : Fintype.card (Slots V) = Fintype.card V * 2 := by simp [Slots]
  omega

theorem assign (hn : ∀ s, ∃ x, H s x) (p : A → A)
    (room : ∀ (I : Type) [Fintype I] (c : A → I),
      (univ.image (c ∘ p)).card ≤ (crossing H (c ∘ p)).card + 1) :
    ∃ l r : V → A, (∀ e, H (e,false) (l e) ∧ H (e,true) (r e)) ∧
      Balanced (p ∘ l) (p ∘ r) := by
  obtain ⟨a,b,bal,h⟩ := balanced_slots _ (match_of_affordable _ (reasonable H hn p room))
  choose l hl al using fun v => (h v).1
  choose r hr br using fun v => (h v).2
  exact ⟨l,r,fun v => ⟨hl v,hr v⟩,by rwa [show p ∘ l = a from funext al,show p ∘ r = b from funext br]⟩


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable [Fintype G] [Fintype (Vertex G S)] {B : Finset S}
  {F : Finset (Vertex G S)} {l r : Vertex G S → G} (s : State B F l r)
  (d : Cell (generated B)) {J : Type} (c : G → J) {t : ℕ}

include s in
theorem State.budget (ord : ∀ a : S, orderOf (a:G) = t) (rr : 3 ≤ t)
    (wide : t ≤ 2 * B.card) :
    (tones B d c).card ≤ (crossing (lockedSlots B d F l r) c).card + 1 := by
  by_cases many : 2 ≤ (tones B d c).card
  swap
  · omega
  have bound := tones_le ord rr wide many
  let E := (taxed B d c \ F) ×ˢ (univ : Finset Bool)
  let K := lockedSlots B d F l r
  let P := crossing K c
  have card : E.card = (taxed B d c \ F).card * 2 := by simp [E]
  have sub : E ⊆ P := by
    rintro ⟨v,b⟩ h
    obtain ⟨hv,hn⟩ := mem_sdiff.mp (mem_product.mp h).1
    obtain ⟨k,hd⟩ := mem_filter.mp hv
    obtain ⟨x,y,hx,hy,n⟩ := (mem_cross _ _ _).mp k
    exact (mem_cross _ _ _).mpr ⟨_,_,⟨hx,fun a => (a hd).elim,fun a => (hn a).elim⟩,
      ⟨hy,fun a => (a hd).elim,fun a => (hn a).elim⟩,n⟩
  have one : (taxed B d c ∩ F).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv u hu
    obtain ⟨i,j⟩ := mem_inter.mp hv
    obtain ⟨k,m⟩ := mem_inter.mp hu
    obtain ⟨_,a,b⟩ := mem_filter.mp i
    obtain ⟨_,g,h⟩ := mem_filter.mp k
    exact s.rare v j a u m g (b.trans h.symm)
  have size := card_le_card sub
  have cnt := card_sdiff_add_card_inter (taxed B d c) F
  change _ ≤ P.card + 1
  by_contra! h
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (taxed B d c ∩ F).card by omega)
  obtain ⟨i,j⟩ := mem_inter.mp hv
  have mono (b : Bool) (x y : G) (hx : K (v,b) x) (hy : K (v,b) y) : c x = c y := by
    by_contra k
    have mem : (v,b) ∈ P := (mem_cross _ _ _).mpr ⟨x,y,hx,hy,k⟩
    rw [← eq] at mem
    exact (mem_sdiff.mp (mem_product.mp mem).1).2 j
  have sm := saving ord rr wide i (c (l v)) (c (r v)) (fun x hx =>
    (s.cover d (mem_filter.mp i).2 hx).imp
      (fun a => mono false x _ a (s.home d v).1) (fun a => mono true x _ a (s.home d v).2))
  omega


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

open Stitch
variable [Fintype (Vertex G S)] {B : Finset S}
  {F : Finset (Vertex G S)} {l r : Vertex G S → G} {t : ℕ}

def focus (B : Finset S) (d : Cell (generated B)) (x : G) :=
  if cell (generated B) x = d then x else d.out

def Clear (B : Finset S) (d : Cell (generated B)) (l r : Vertex G S → G) :=
  ∀ f : G → Bit, (∀ x, cell (generated B) x ≠ d → f x = 0) →
    ∑ v, (f (l v) + f (r v)) = 0

theorem clear_of (s : State B F l r) (d : Cell (generated B))
    (p : Balanced (focus B d ∘ l) (focus B d ∘ r)) : Clear B d l r := by
  intro f hf
  let g := fun e => if e = d then (0 : Bit) else f d.out
  have eq (x : G) : f x = f (focus B d x) + g (cell (generated B) x) := by
    by_cases h : cell (generated B) x = d
    · simp [focus,g,h]
    simp [focus,g,h,hf x h,bit_add]
  have z : (∑ v, (f (focus B d (l v)) + f (focus B d (r v)))) +
      ∑ v, (g (cell (generated B) (l v)) + g (cell (generated B) (r v))) = 0 := by
    exact (congrArg₂ (· + ·) (p f) (s.even g)).trans (zero_add _)
  rw [← z,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [eq (l v),eq (r v)]
  ac_rfl

variable [Fintype G]

theorem local_step (s : State B F l r) (d : Cell (generated B))
    (ord : ∀ a : S, orderOf (a:G) = t) (rr : 3 ≤ t) (wide : t ≤ 2 * B.card) :
    ∃ a b, State B F a b ∧ Clear B d a b ∧
      ∀ e, e ≠ d → Clear B e l r → Clear B e a b := by
  let H := lockedSlots B d F l r
  have hn : ∀ u, ∃ x, H u x := by
    rintro ⟨v,b⟩
    cases b
    · exact ⟨_,(s.home d v).1⟩
    exact ⟨_,(s.home d v).2⟩
  have room (I : Type) [Fintype I] (c : G → I) :
      (univ.image (c ∘ focus B d)).card ≤ (crossing H (c ∘ focus B d)).card + 1 := by
    apply le_trans _ (s.budget d (c ∘ focus B d) ord rr wide)
    apply card_le_card
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    have q : cell (generated B) (focus B d x) = d := by
      unfold focus;split
      · assumption
      exact Quotient.out_eq d
    exact mem_image.mpr ⟨_,(mem_sector B d _).mpr q,
      congrArg c (if_pos q : focus B d (focus B d x) = focus B d x)⟩
  obtain ⟨a,b,ok,p⟩ := assign _ hn (focus B d) room
  have h := update ok s
  refine ⟨a,b,h,clear_of h d p,?_⟩
  intro e ne he f hf
  rw [← he f hf]
  apply sum_congr rfl
  intro v _
  rcases agree ok s v with ⟨i,j⟩|⟨i,j,k,m⟩
  · rw [i,j]
  rw [hf (l v) (i ▸ ne.symm),hf (a v) (j ▸ ne.symm),hf (r v) (k ▸ ne.symm),hf (b v) (m ▸ ne.symm)]


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}

variable [Fintype (Vertex G S)] {B : Finset S}
  {F : Finset (Vertex G S)} {l r : Vertex G S → G} {t : ℕ}

theorem even_all [Fintype (Cell (generated B))] (h : ∀ d, Clear B d l r) :
    Balanced l r := by
  intro f
  let g := fun d x => if cell (generated B) x = d then f x else 0
  have eq (d : Cell (generated B)) : ∑ v, (g d (l v) + g d (r v)) = 0 :=
    h d (g d) (fun x hx => if_neg hx)
  have w := sum_eq_zero (s:=univ) (fun d _ => eq d)
  rw [sum_comm] at w
  simp only [sum_add_distrib] at w
  simpa [g,sum_add_distrib] using w

variable [Fintype G]

theorem whole (s : State B F l r) (ord : ∀ a : S, orderOf (a:G) = t) (rr : 3 ≤ t)
    (wide : t ≤ 2 * B.card) (D : Finset (Cell (generated B))) :
    ∃ a b, State B F a b ∧ ∀ d ∈ D, Clear B d a b := by
  induction D using Finset.induction_on with
  | empty => exact ⟨l,r,s,by simp⟩
  | @insert d D h ih =>
    obtain ⟨a,b,k,p⟩ := ih
    obtain ⟨x,y,z,q,m⟩ := local_step k d ord rr wide
    refine ⟨x,y,z,?_⟩
    intro e he
    rcases mem_insert.mp he with rfl|u
    · exact q
    exact m e (by rintro rfl;contradiction) (p e u)

/-- One connection per coset of the reserve subgroup can be moved without
losing connectivity. All parity constraints can therefore be met at equality. -/
theorem finish (p : Plan B F l r) (ord : ∀ s : S, orderOf (s:G) = t)
    (rr : 3 ≤ t) (wide : t ≤ 2 * B.card) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (z : (gGraph G S).Walk u v), z.IsHamiltonian := by
  let _ := Fintype.ofFinite (Cell (generated B))
  have := hc.nonempty
  obtain ⟨_,s⟩ := initial p
  obtain ⟨a,b,k,ok⟩ := whole s ord rr wide univ
  have bal := even_all (B:=B) (fun d => ok d (mem_univ _))
  have conn : Linked a b := fun f hf => k.conn f (fun v _ => hf v)
  obtain ⟨x,w,tr,nd,cover⟩ := euler conn bal
  have touch (v : Vertex G S) (g : G) (h : Touch a b v g) : hit v g := by
    rcases h with rfl|rfl
    · exact (k.ok _).1
    exact (k.ok _).2
  exact path_of_order w (List.ne_nil_of_mem (cover (Classical.arbitrary _)))
    (tr.chain (fun g i j hi hj => hit_adj g _ _ (touch i _ hi) (touch j _ hj)) nd) nd cover


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable (B : Finset S) [Fintype (Vertex G S)]

theorem plan_of_choices (p : Item B → ChoiceEdge G) (hp : ∀ i, p i ∈ menu B i)
    (link : ∀ b, LinkedBy (fun i => (p i).1) (fun i => (p i).2.1) (fun i => (p i).2.2) b) :
    ∃ F l r, Plan B F l r := by
  let direct := fun v : Vertex G S => p (.inl v)
  let extra := fun d : Cell (generated B) => p (.inr (.inl d))
  have std (v : Vertex G S) : hit v (direct v).2.1 ∧ hit v (direct v).2.2 ∧
      (v.1 ∈ B → (direct v).1 = true) := hp (.inl v)
  have pick (d : Cell (generated B)) : ∃ v : Vertex G S, v.1 ∈ B ∧ zone B v = d ∧
      hit v (extra d).2.1 ∧ hit v (extra d).2.2 := by
    obtain ⟨_,hd,s,hs,h⟩ := hp (.inr (.inl d))
    let x := (extra d).2.1
    let y := (extra d).2.2
    have eq : point s x = point s y := by
      change y = (s:G) * x at h
      rw [pt_eq,h,mul_inv_cancel_right]
      exact Subgroup.mem_zpowers _
    exact ⟨point s x,hs,(zone_eq B (v:=point s x) hs (x:=x) rfl).trans hd,rfl,eq.symm⟩
  choose v hv hd hi hj using pick
  let F := univ.filter (fun w : Vertex G S =>
    if w.1 ∈ B then w = v (zone B w) else (direct w).1 = false)
  let use := fun w : Vertex G S => if w.1 ∈ B ∧ w = v (zone B w) then extra (zone B w) else direct w
  have mem (d : Cell (generated B)) : v d ∈ F :=
    mem_filter.mpr ⟨mem_univ _,by rw [if_pos (hv d),hd d]⟩
  have reserved (d : Cell (generated B)) : use (v d) = extra d := by
    unfold use;rw [hd,if_pos ⟨hv d,rfl⟩]
  have atMost (w : Vertex G S) (h : w ∈ F) (h' : w.1 ∈ B) :
      w = v (zone B w) := by simpa [h'] using (mem_filter.mp h).2
  refine ⟨F,fun w => (use w).2.1,fun w => (use w).2.2,?_⟩
  constructor
  · intro w
    by_cases e : w = v (zone B w)
    · rw [e,reserved]
      exact ⟨hi _,hj _⟩
    simp only [use,e,and_false,if_false]
    exact ⟨(std w).1,(std w).2.1⟩
  · intro f hf
    apply link false f
    rintro (w|d|t) h
    · have nb : w.1 ∉ B := fun a => by
        have := (std w).2.2 a
        exact Bool.false_ne_true (h.symm.trans this)
      have inF : w ∈ F := mem_filter.mpr ⟨mem_univ _,by rw [if_neg nb];exact h⟩
      simpa only [use,nb,false_and,if_false,direct] using hf w inF
    · have eq := hf _ (mem d)
      rw [reserved d] at eq
      exact eq
    · exact (Bool.false_ne_true (h.symm.trans (hp (.inr (.inr t))).1)).elim
  · intro a ha h b hb k e
    exact (atMost _ ha h).trans ((congrArg v e).trans (atMost _ hb k).symm)
  intro f cells hf
  apply link true f
  rintro (w|d|t) h
  · by_cases useB : w.1 ∈ B
    · exact cells _ _ (hit_cell useB (std w).1 (std w).2.1)
    have out : w ∉ F := by
      intro hx
      have n := (mem_filter.mp hx).2
      rw [if_neg useB] at n
      exact Bool.false_ne_true (n.symm.trans h)
    simpa only [use,useB,false_and,if_false,direct] using hf w out useB
  · exact (Bool.false_ne_true ((hp (.inr (.inl d))).1.symm.trans h)).elim
  · exact cells _ _ (hp (.inr (.inr t))).2


end
end Gillibert.Partition
end

section
open scoped Classical
namespace Gillibert.Partition
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
noncomputable section
variable {G : Type} [Group G] {S : Set G}
variable [Finite G] {t : ℕ}

theorem divide [Fintype S] (large : 3*t ≤ 2*Nat.card S) :
    ∃ B : Finset S, t ≤ Bᶜ.card ∧ t ≤ 2*B.card ∧
      Nat.card (generated B) ≤ Nat.card (generated Bᶜ) := by
  let k := (univ : Finset S).card
  let a := k - ((t+1)/2)
  have size : k = Nat.card S := by rw [Nat.card_eq_fintype_card]; exact card_univ
  have sm : a ≤ (univ : Finset S).card := Nat.sub_le _ _
  let T := {A : Finset S // A.card = a}
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq sm
  have : Nonempty T := ⟨A,ha⟩
  obtain ⟨⟨D,hd⟩,max⟩ := Finite.exists_max (fun A : T => Nat.card (generated A.val))
  change D.card = a at hd
  have co : Dᶜ.card = (t+1)/2 := by
    have eq : Dᶜ.card + D.card = k := card_compl_add_card D
    unfold a at hd
    omega
  have le : Dᶜ.card ≤ a := by unfold a;omega
  obtain ⟨M,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ Dᶜ) le sm
  refine ⟨Dᶜ,by rw [compl_compl,hd]; unfold a;omega,by omega,?_⟩
  rw [compl_compl]
  have subg : generated Dᶜ ≤ generated M := gen_le _ fun s hs => gen_mem (sub hs)
  exact (Subgroup.card_le_of_le subg).trans (max ⟨M,eq⟩)

/-- The connectivity and parity tests can use different amounts of the available
capacity. The conclusion needs no transitivity of the vertices. -/
theorem many (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s:G) = t) (rr : 3 ≤ t)
    (inj : Function.Injective fun s : S => Subgroup.zpowers (s:G))
    (large : 3*t ≤ 2*Nat.card S) :
    ∃ (u v : Vertex G S) (z : (gGraph G S).Walk u v), z.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite S
  have := finite_vertex (S:=S)
  let _ := Fintype.ofFinite (Vertex G S)
  obtain ⟨B,many,wide,big⟩ := divide large
  let _ := Fintype.ofFinite (Item B)
  have hn : B.Nonempty := card_pos.mp (by omega)
  have gen : generated (univ : Finset S) = ⊤ := by
    have all : S ⊆ generated (univ : Finset S) := fun s hs => gen_mem (s:=⟨s,hs⟩) (mem_univ _)
    exact generated_by ⟨_,hn.choose.property⟩ hc _ all
  obtain ⟨p,hp,link⟩ := mixed B gen big ord rr inj many hn
  obtain ⟨F,l,r,plan⟩ := plan_of_choices B p hp link
  exact finish plan ord rr wide hc


end
end Gillibert.Partition
end

section
theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1.H1 := by
  intro G grp fin S hc vt inj k
  rcases k with k|⟨t,rr,ord,large⟩
  · exact Gillibert.Reach.spread hc vt inj k
  · exact Gillibert.Partition.many hc ord rr inj large
end
