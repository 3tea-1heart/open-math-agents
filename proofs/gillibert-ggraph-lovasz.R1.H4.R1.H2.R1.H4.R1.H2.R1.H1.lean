import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- The degree rounding uses Király, Lau and Singh, Degree Bounded Matroids and Submodular Flows.
https://www.microsoft.com/en-us/research/wp-content/uploads/2017/01/degree_matroids.pdf -/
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
namespace Gillibert.Thin
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut Gillibert.Reach
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

def boundary (X : Finset V) := count Γ C X + count Γ C Xᶜ
def Proper (X : Finset V) := X.Nonempty ∧ X ≠ univ

structure Piece (X : Finset V) : Prop where
  ok : Proper X
  best : ∀ Y : Finset V, Proper Y → boundary Γ C X ≤ boundary Γ C Y
  least : ∀ Y : Finset V, Proper Y → boundary Γ C Y ≤ boundary Γ C X → X.card ≤ Y.card

theorem piece {Y : Finset V} (hy : Proper Y) : ∃ X, Piece Γ C X := by
  let T := {X : Finset V // Proper X}
  have : Nonempty T := ⟨Y,hy⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun x : T => boundary Γ C x.val)
  let U := {X : Finset V // Proper X ∧ boundary Γ C X ≤ boundary Γ C A}
  have : Nonempty U := ⟨A,ha,le_rfl⟩
  obtain ⟨⟨X,hx,h⟩,best⟩ := Finite.exists_min (fun x : U => x.val.card)
  exact ⟨X,hx,fun Y hy => h.trans (le ⟨Y,hy⟩),fun Y hy n => best ⟨Y,hy,n.trans h⟩⟩

theorem boundary_pull (X : Finset V) (g : Γ ≃g Γ) :
    boundary Γ C (pull Γ X g) = boundary Γ C X := by
  have v (U : Finset V) : count Γ C (pull Γ U g) = count Γ C U := by
    refine (sum_congr rfl fun h _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft g) (touches Γ C U))
    simp [touches,mem_pull]
    rfl
  have e : (pull Γ X g)ᶜ = pull Γ Xᶜ g := by ext; simp [mem_pull]
  rw [boundary,boundary,e,v,v]

theorem apart {X : Finset V} (h : Piece Γ C X) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  by_cases a : (X ∩ pull Γ X g).Nonempty
  swap
  · exact .inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp a))
  have small : X.card ≤ Xᶜ.card := h.least _ ⟨by
    obtain ⟨z,hz⟩ := not_forall.mp (mt eq_univ_of_forall h.ok.2)
    exact ⟨z,mem_compl.mpr hz⟩,
    fun k => h.ok.1.ne_empty (by simpa using congrArg (fun Z : Finset V => Zᶜ) k)⟩
      (by rw [boundary,boundary,compl_compl,add_comm])
  have eq := card_union_add_card_inter X (pull Γ X g)
  rw [card_pull] at eq
  have ne : Proper (X ∪ pull Γ X g) := by
    refine ⟨h.ok.1.mono subset_union_left,fun e => ?_⟩
    rw [e,card_univ] at eq
    have := card_pos.mpr a
    have := card_add_card_compl X
    omega
  have p : Proper (X ∩ pull Γ X g) := by
    refine ⟨a,fun e => h.ok.2 (eq_univ_of_forall (fun v => ?_))⟩
    exact (mem_inter.mp (show v ∈ X ∩ pull Γ X g by rw [e];exact mem_univ _)).1
  have low : boundary Γ C (X ∩ pull Γ X g) + boundary Γ C (X ∪ pull Γ X g) ≤
      boundary Γ C X + boundary Γ C (pull Γ X g) := by
    have i := subcount Γ C X (pull Γ X g)
    have j := subcount Γ C Xᶜ (pull Γ X g)ᶜ
    simp only [boundary,compl_inter,compl_union]
    omega
  rw [boundary_pull] at low
  have le := h.best _ ne
  have m := h.least _ p (by omega)
  have e := eq_of_subset_of_card_le inter_subset_left m
  have sub : X ∩ pull Γ X g ⊆ pull Γ X g := inter_subset_right
  rw [e] at sub
  exact .inl (eq_of_subset_of_card_le sub (card_pull Γ X g).le)

def splitBy (X : Finset V) (g : Γ ≃g Γ) : ℕ :=
  if (∃ v ∈ C, g v ∈ X) ∧ (∃ w ∈ C, g w ∉ X) then 1 else 0
def splits (X : Finset V) := ∑ g, splitBy Γ C X g
theorem splits_eq (ne : C.Nonempty) (X : Finset V) :
    splits Γ C X + Fintype.card (Γ ≃g Γ) = boundary Γ C X := by
  have c : Fintype.card (Γ ≃g Γ) = ∑ _g : Γ ≃g Γ, 1 := by simp
  rw [splits,boundary,count,count,c,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  have one : (∃ v ∈ C, g v ∈ X) ∨ ∃ w ∈ C, g w ∉ X := by
    obtain ⟨v,hv⟩ := ne
    by_cases h : g v ∈ X
    · exact .inl ⟨v,hv,h⟩
    exact .inr ⟨v,hv,h⟩
  simp only [splitBy,touches,mem_compl]
  by_cases a : ∃ v ∈ C, g v ∈ X
  · by_cases b : ∃ w ∈ C, g w ∉ X
    · simp [a,b]
    · simp [a,b]
  · have b := one.resolve_left a
    simp [a,b]

theorem lower (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (cn : C.Nonempty)
    (edges : ∀ x y, Γ.Adj x y → ∃ f : Γ ≃g Γ, f x ∈ C ∧ f y ∈ C)
    (Y : Finset V) (hy : Proper Y) :
    C.card * Fintype.card (Γ ≃g Γ) ≤ Fintype.card V * splits Γ C Y := by
  obtain ⟨X,h⟩ := piece Γ C hy
  obtain ⟨x,hx,y,hy',a⟩ := crossing Γ conn h.ok.1 h.ok.2
  obtain ⟨f,u,v⟩ := edges x y a
  have notall (g : Γ ≃g Γ) : ∃ w ∈ C, g w ∉ X := by
    by_contra! h'
    have r := (mem_pull Γ X (g*f) x).mpr (h' _ u)
    have s := (mem_pull Γ X (g*f) y).mpr (h' _ v)
    rcases apart Γ C h (g*f) with e|d
    · exact hy' (e.symm ▸ s)
    · exact disjoint_left.mp d hx r
  have local_bound (g : Γ ≃g Γ) :
      (spot Γ C X g).card ≤ splitBy Γ C X g * X.card := by
    unfold splitBy
    by_cases hit : ∃ v ∈ C, g v ∈ X
    · rw [if_pos ⟨hit,notall g⟩,one_mul,spot_eq,← card_pull Γ X g]
      exact card_le_card inter_subset_right
    · have e : spot Γ C X g = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        exact hit ⟨z,mem_filter.mp hz⟩
      simp [e]
  have low := Nat.mul_le_mul_left (Fintype.card V) (sum_le_sum (s := univ) (fun g _ => local_bound g))
  rw [total Γ C vt,← sum_mul,← mul_assoc,← mul_assoc] at low
  have b : C.card * Fintype.card (Γ ≃g Γ) ≤ Fintype.card V * splits Γ C X :=
    Nat.le_of_mul_le_mul_right low (card_pos.mpr h.ok.1)
  have best := h.best _ hy
  rw [← splits_eq Γ C cn,← splits_eq Γ C cn] at best
  exact b.trans (Nat.mul_le_mul_left _ (Nat.le_of_add_le_add_right best))

end
end Gillibert.Thin
end

section
namespace Gillibert.Thin
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut Gillibert.Reach
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (Γ : SimpleGraph V)
variable (C D : Finset V) (X : I → Finset V)

structure Parts : Prop where
  live : ∀ i, ∀ x ∈ X i, x ∉ D
  link : ∀ i, ∀ x ∈ X i, ∀ y ∉ D, Γ.Adj x y →
    y ∈ X i ∧ ∀ j, y ∈ X j → i = j
  cap : ∀ x, (univ.filter (fun i => x ∈ X i)).card ≤ 3

theorem charge (cl : General.Pack.Complete Γ C) (k : 4 ≤ C.card)
    (h : Parts Γ D X) (g : Γ ≃g Γ) :
    ∑ i, splitBy Γ C (X i) g ≤ (spot Γ C D g).card := by
  let T := univ.filter (fun i => (∃ v ∈ C, g v ∈ X i) ∧ (∃ w ∈ C, g w ∉ X i))
  have b : ∑ i, splitBy Γ C (X i) g = T.card := by
    simp only [T,splitBy,card_filter]
  rw [b]
  by_cases ne : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨i,hi⟩ := ne
  obtain ⟨⟨x,hx,xm⟩,⟨y,hy,ym⟩⟩ := (mem_filter.mp hi).2
  have adj (a b : V) (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b) : Γ.Adj (g a) (g b) :=
    g.map_adj_iff.mpr (cl _ ha _ hb ne)
  have pay : 0 < (spot Γ C D g).card := by
    refine card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩⟩
    by_contra hn
    exact ym (h.link i _ xm _ hn (adj x y hx hy (fun e => ym (e ▸ xm)))).1
  by_cases other : ∃ z ∈ C, z ≠ x ∧ g z ∉ D
  · obtain ⟨z,hz,zn,zl⟩ := other
    have iz := (h.link i _ xm _ zl (adj _ _ hx hz zn.symm)).1
    have sub : T ⊆ {i} := by
      intro j hj
      obtain ⟨v,hv,vm⟩ := (mem_filter.mp hj).2.1
      apply mem_singleton.mpr
      by_cases e : v = x
      · subst v
        exact ((h.link i _ iz _ (h.live _ _ xm) (adj _ _ hz hx zn)).2 _ vm).symm
      exact ((h.link i _ xm _ (h.live _ _ vm) (adj _ _ hx hv (Ne.symm e))).2 _ vm).symm
    exact le_trans (card_le_card sub) (by rwa [card_singleton])
  have forced (v : V) (hv : v ∈ C) (n : g v ∉ D) : v = x :=
    by_contra fun a => other ⟨v,hv,a,n⟩
  have sub : T ⊆ univ.filter (fun i => g x ∈ X i) := by
    intro j hj
    obtain ⟨v,hv,vm⟩ := (mem_filter.mp hj).2.1
    exact mem_filter.mpr ⟨mem_univ _,forced _ hv (h.live _ _ vm) ▸ vm⟩
  have inc : C.erase x ⊆ spot Γ C D g := by
    intro v hv
    have m := mem_of_mem_erase hv
    exact mem_filter.mpr ⟨m,by_contra (fun n => (ne_of_mem_erase hv) (forced v m n))⟩
  have := card_erase_add_one hx
  have := card_le_card inc
  exact ((card_le_card sub).trans (h.cap _)).trans (by omega)

theorem pay (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (cl : General.Pack.Complete Γ C) (k : 4 ≤ C.card)
    (edges : ∀ x y, Γ.Adj x y → ∃ f : Γ ≃g Γ, f x ∈ C ∧ f y ∈ C)
    (h : Parts Γ D X) (p : ∀ i, Proper (X i)) : Fintype.card I ≤ D.card := by
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  let _ := Fintype.ofFinite (Γ ≃g Γ)
  have l := sum_le_sum (s := univ) (fun i _ =>
    lower Γ C conn vt (card_pos.mp (by omega)) edges _ (p i))
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum] at l
  have ub := sum_le_sum (s := univ) (fun g _ => charge Γ C D X cl k h g)
  rw [sum_comm] at ub
  have e := l.trans (Nat.mul_le_mul_left _ ub)
  rw [total Γ C vt,mul_comm (Fintype.card I),← mul_assoc C.card] at e
  have pos : 0 < C.card * Fintype.card (Γ ≃g Γ) :=
    Nat.mul_pos (by omega) Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left e pos

end
end Gillibert.Thin
end

section
namespace Gillibert.Thin
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut Gillibert.Reach
open Finset
open scoped Classical
noncomputable section

variable {V I W : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype W]
    (Γ : SimpleGraph V) (C : Finset V)

structure Cover : Prop where
  conn : Γ.Connected
  vt : IsVertexTransitive Γ
  cl : General.Pack.Complete Γ C
  k : 4 ≤ C.card
  edges : ∀ x y, Γ.Adj x y → ∃ f : Γ ≃g Γ, f x ∈ C ∧ f y ∈ C

theorem classes [Nontrivial V] (h : Cover Γ C) (p : W → V) (f : W → I)
    (sur : Function.Surjective f) (agree : ∀ a b, Γ.Adj (p a) (p b) → f a = f b)
    (few : ∀ x, (univ.filter (fun w => p w = x)).card ≤ 3) :
    Fintype.card I ≤ (univ.image p)ᶜ.card ∨ Fintype.card I ≤ 1 := by
  let D := (univ.image p)ᶜ
  let X := fun i => univ.filter (fun x => ∃ a : W, p a = x ∧ f a = i)
  have mem (i : I) (x : V) : x ∈ X i ↔ ∃ a : W, p a = x ∧ f a = i := by simp [X]
  have ok : Parts Γ D X := by
    constructor
    · intro i x hx
      obtain ⟨a,rfl,_⟩ := (mem i x).mp hx
      exact fun q => mem_compl.mp q (mem_image_of_mem _ (mem_univ _))
    · intro i x hx y hy adj
      obtain ⟨a,rfl,rfl⟩ := (mem i x).mp hx
      have m : y ∈ univ.image p := by simpa [D] using hy
      obtain ⟨b,_,rfl⟩ := mem_image.mp m
      refine ⟨(mem _ _).mpr ⟨b,rfl,(agree _ _ adj).symm⟩,?_⟩
      intro j hj
      obtain ⟨c,e,rfl⟩ := (mem j _).mp hj
      exact agree _ _ (by rwa [e])
    intro x
    refine le_trans (card_le_card ?_) ((show ((univ.filter (fun w => p w = x)).image f).card ≤ _ from card_image_le).trans (few x))
    intro i hi
    obtain ⟨a,e,rfl⟩ := (mem i x).mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  by_cases all : ∃ i, X i = univ
  · obtain ⟨i,hi⟩ := all
    have single (j : I) : i = j := by
      obtain ⟨a,rfl⟩ := sur j
      obtain ⟨x,adj⟩ := h.conn.preconnected.exists_adj_of_nontrivial (p a)
      obtain ⟨b,e,r⟩ := (mem i x).mp (hi.symm ▸ mem_univ x)
      exact r.symm.trans (agree b a (by rw [e];exact adj.symm))
    exact .inr (Fintype.card_le_one_iff.mpr fun a b => (single a).symm.trans (single b))
  apply Or.inl
  apply pay Γ C D X h.conn h.vt h.cl h.k h.edges ok
  intro i
  obtain ⟨w,rfl⟩ := sur i
  exact ⟨⟨p w,(mem _ _).mpr ⟨w,rfl,rfl⟩⟩,fun e => all ⟨_,e⟩⟩

def clone (Γ : SimpleGraph V) (π : W → V) : SimpleGraph W where
  Adj x y := Γ.Adj (π x) (π y)
  symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

theorem all_paired [Nontrivial V] (h : Cover Γ C) (π : W → V)
    (sur : Function.Surjective π) (few : ∀ x, (univ.filter (fun w => π w = x)).card ≤ 3)
    (ev : Even (Nat.card W)) :
    ∃ t : W → W, Function.Involutive t ∧ ∀ w, Γ.Adj (π w) (π (t w)) := by
  let H := clone Γ π
  suffices ∃ M : H.Subgraph, M.IsPerfectMatching by
    obtain ⟨M,hm⟩ := this
    choose t ht uniq using SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm
    exact ⟨t,fun w => (uniq (t w) w (ht w).symm).symm,fun w => M.adj_sub (ht w)⟩
  apply SimpleGraph.tutte.mpr
  intro U bad
  let A := (⊤ : H.Subgraph).deleteVerts U
  let B := A.coe
  let p := fun w : ↥A.verts => π w.val
  let _ := Fintype.ofFinite B.ConnectedComponent
  let _ := Fintype.ofFinite ↥A.verts
  have full : Function.Surjective B.connectedComponentMk := fun c => c.exists_rep
  have agree (a b : ↥A.verts) (e : Γ.Adj (p a) (p b)) :
      B.connectedComponentMk a = B.connectedComponentMk b := by
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨by trivial,a.property.2,by trivial,b.property.2,e⟩)
  have tiny (x : V) : (univ.filter (fun w => p w = x)).card ≤ 3 := by
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (few x)
    exact fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  have le : B.oddComponents.ncard ≤ Fintype.card B.ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  change U.ncard < B.oddComponents.ncard at bad
  rcases classes Γ C h p B.connectedComponentMk full agree tiny with z|z
  · have sub : (univ.image p)ᶜ ⊆ U.toFinset.image π := by
      intro v hv
      obtain ⟨w,rfl⟩ := sur v
      have u : w ∈ U := by
        by_contra no
        exact mem_compl.mp hv (mem_image.mpr ⟨⟨w,by trivial,no⟩,mem_univ _,rfl⟩)
      exact mem_image.mpr ⟨w,Set.mem_toFinset.mpr u,rfl⟩
    have bd := (card_le_card sub).trans card_image_le
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bd
    omega
  have nul : U = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have one : B.oddComponents.ncard = 1 := by omega
  have odd := (SimpleGraph.odd_ncard_oddComponents B).mp (by rw [one];exact odd_one)
  change Odd (Nat.card ↥((⊤ : H.Subgraph).deleteVerts U).verts) at odd
  rw [nul] at odd
  exact (Nat.not_odd_iff_even.mpr ev) (by simpa using odd)

end
end Gillibert.Thin
end

section
/- Tight rank inequalities and their common refinement. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}

structure Rank (ρ : Finset E → ℕ) : Prop where
  empty : ρ ∅ = 0
  single : ∀ i, ρ {i} ≤ 1
  submod : ∀ A B, ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B

structure Base (ρ : Finset E → ℕ) (x : E → ℚ) : Prop where
  pos : ∀ i, 0 ≤ x i
  bound : ∀ A, ∑ i ∈ A, x i ≤ ρ A
  full : ∑ i, x i = ρ univ

def active (x : E → ℚ) := univ.filter (fun i => 0 < x i)
def frozen (x : E → ℚ) := univ.filter (fun i => ¬0 < x i)

def exacts (ρ : Finset E → ℕ) (x : E → ℚ) :=
  univ.filter (fun A => ∑ i ∈ A, x i = (ρ A : ℚ))

def pattern (ρ : Finset E → ℕ) (x : E → ℚ) (i : E) :=
  (exacts ρ x).filter (fun A => i ∈ A)

@[simp] theorem mem_active {i : E} : i ∈ active x ↔ 0 < x i := by simp [active]
@[simp] theorem mem_frozen {i : E} : i ∈ frozen x ↔ ¬0 < x i := by simp [frozen]
@[simp] theorem mem_exacts {A : Finset E} :
    A ∈ exacts ρ x ↔ ∑ i ∈ A, x i = ρ A := by simp [exacts]

theorem Base.le_one (h : Base ρ x) (r : Rank ρ) (i : E) : x i ≤ 1 := by
  have := h.bound {i}
  rw [sum_singleton] at this
  exact this.trans (by exact_mod_cast r.single i)

theorem Base.subset (h : Base ρ x) {A B : Finset E}
    (eq : ∀ i ∈ active x, i ∈ A ↔ i ∈ B) :
    ∑ i ∈ A, x i = ∑ i ∈ B, x i := by
  have sub : ∀ C : Finset E, ∑ i ∈ C ∩ active x, x i = ∑ i ∈ C, x i := by
    intro C
    apply sum_subset inter_subset_left
    intro i hi hn
    exact le_antisymm (le_of_not_gt (fun t => hn (mem_inter.mpr ⟨hi,mem_active.mpr t⟩))) (h.pos i)
  have he : A ∩ active x = B ∩ active x := by
    ext i
    by_cases hi : i ∈ active x
    · simp only [mem_inter,hi,and_true,eq i hi]
    · simp only [mem_inter,hi,and_false]
  rw [← sub A,← sub B,he]

theorem uncross (r : Rank ρ) (h : Base ρ x) {A B : Finset E}
    (ha : A ∈ exacts ρ x) (hb : B ∈ exacts ρ x) :
    A ∪ B ∈ exacts ρ x ∧ A ∩ B ∈ exacts ρ x := by
  have sub : (ρ (A ∪ B) : ℚ) + ρ (A ∩ B) ≤ ρ A + ρ B := by exact_mod_cast r.submod A B
  have e := sum_union_inter (f := x) (s₁ := A) (s₂ := B)
  rw [mem_exacts] at ha hb
  rw [mem_exacts,mem_exacts]
  constructor <;> linarith [h.bound (A ∪ B),h.bound (A ∩ B)]

theorem class_mass (r : Rank ρ) (h : Base ρ x) (i : E) (hi : i ∈ active x) :
    1 ≤ ∑ j ∈ active x with pattern ρ x j = pattern ρ x i, x j := by
  let S := (exacts ρ x).filter (fun A => i ∈ A)
  let T := (exacts ρ x).filter (fun A => i ∉ A)
  have S₀ : univ ∈ S := mem_filter.mpr ⟨mem_exacts.mpr h.full,mem_univ i⟩
  have T₀ : ∅ ∈ T := mem_filter.mpr ⟨mem_exacts.mpr (by simp [r.empty]),notMem_empty _⟩
  obtain ⟨A,hA,hmin⟩ := S.exists_min_image card ⟨_,S₀⟩
  obtain ⟨B,hB,hmax⟩ := T.exists_max_image card ⟨_,T₀⟩
  obtain ⟨ha,hia⟩ := mem_filter.mp hA
  obtain ⟨hb,hib⟩ := mem_filter.mp hB
  have small : ∀ C ∈ exacts ρ x, i ∈ C → A ⊆ C := by
    intro C hc hi
    have e := eq_of_subset_of_card_le inter_subset_left (hmin (A ∩ C)
      (mem_filter.mpr ⟨(uncross r h ha hc).2,mem_inter.mpr ⟨hia,hi⟩⟩))
    exact e ▸ (inter_subset_right (s₁ := A) (s₂ := C))
  have large : ∀ C ∈ exacts ρ x, i ∉ C → C ⊆ B := by
    intro C hc hi
    have e := eq_of_subset_of_card_le subset_union_left (hmax (B ∪ C)
      (mem_filter.mpr ⟨(uncross r h hb hc).1,fun t => (mem_union.mp t).elim hib hi⟩))
    exact e.symm ▸ (subset_union_right (s₁ := B) (s₂ := C))
  let D := A ∩ B
  have hd : D ∈ exacts ρ x := (uncross r h ha hb).2
  have eq : ∀ j ∈ active x,
      j ∈ (active x).filter (fun t => pattern ρ x t = pattern ρ x i) ↔ j ∈ A \ D := by
    intro j hj
    rw [mem_filter,and_iff_right hj,mem_sdiff]
    constructor
    · intro he
      have ha' : A ∈ pattern ρ x j := he.symm ▸ mem_filter.mpr ⟨ha,hia⟩
      have hb' : B ∉ pattern ρ x j := by
        rw [he]
        exact fun t => hib (mem_filter.mp t).2
      exact ⟨(mem_filter.mp ha').2,fun t => hb' (mem_filter.mpr ⟨hb,(mem_inter.mp t).2⟩)⟩
    · rintro ⟨hjA,hjD⟩
      ext C
      simp only [pattern,mem_filter]
      constructor
      · rintro ⟨hc,hjc⟩
        exact ⟨hc,by_contra fun hn => hjD (mem_inter.mpr ⟨hjA,large C hc hn hjc⟩)⟩
      · exact fun ⟨hc,hic⟩ => ⟨hc,small C hc hic hjA⟩
  have pos : 0 < ∑ j ∈ A \ D, x j :=
    sum_pos' (fun j _ => h.pos j)
      ⟨i,mem_sdiff.mpr ⟨hia,fun t => hib (mem_inter.mp t).2⟩,mem_active.mp hi⟩
  have ht := sum_sdiff (f := x) (show D ⊆ A from inter_subset_left)
  rw [mem_exacts.mp hd,mem_exacts.mp ha] at ht
  have lt : ρ D < ρ A := by
    have t : (ρ D : ℚ) < ρ A := by linarith
    exact_mod_cast t
  have t : (ρ D : ℚ) + 1 ≤ ρ A := by exact_mod_cast lt
  rw [h.subset eq]
  linarith

theorem classes_le_mass (r : Rank ρ) (h : Base ρ x) :
    (((active x).image (pattern ρ x)).card : ℚ) ≤ ∑ i ∈ active x, x i := by
  have maps : ∀ i ∈ active x, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps x]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := (active x).image (pattern ρ x)) (f := fun _ => (1 : ℚ))
      (g := fun j => ∑ i ∈ active x with pattern ρ x i = j, x i)
      (by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact class_mass r h i hi)

end
end Gillibert.Clique.Round
end

section
/- A dimension count for iterative rounding with degree constraints.
The upper bounds are strictly less than four, so the token count is strict. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem count_free (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ((active x).image (pattern ρ x)).card + U.card + (frozen x).card < Fintype.card E := by
  have pos : (0 : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    obtain ⟨i,hi,lt⟩ := frac
    exact sum_pos' (fun j _ => sub_nonneg.mpr (h.le_one r j)) ⟨i,hi,sub_pos.mpr lt⟩
  have div : (U.card : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    rcases U.eq_empty_or_nonempty with hu|hu
    · simpa [hu] using pos
    have low : ∀ v ∈ U, (2 : ℚ) < ∑ i ∈ active x ∩ D v, (1 - x i) := by
      intro v hv
      have l : (6 : ℚ) ≤ (active x ∩ D v).card := by exact_mod_cast large v hv
      have f := h.subset (A := active x ∩ D v) (B := D v) (by
        intro i hi
        rw [mem_inter,and_iff_right hi])
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,f]
      linarith [cap v hv]
    have lower := sum_lt_sum_of_nonempty hu low
    have high : ∑ v ∈ U, ∑ i ∈ active x ∩ D v, (1 - x i) ≤
        2 * ∑ i ∈ active x, (1 - x i) := by
      simp only [← filter_mem_eq_inter,sum_filter]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few i)
        (sub_nonneg.mpr (h.le_one r i))
    rw [sum_const,nsmul_eq_mul] at lower
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at div
  have t := classes_le_mass r h
  have l : (((active x).image (pattern ρ x)).card : ℚ) + U.card < (active x).card := by
    linarith
  have l' : ((active x).image (pattern ρ x)).card + U.card < (active x).card := by
    exact_mod_cast l
  have add : (active x).card + (frozen x).card = Fintype.card E := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun i => 0 < x i)
  omega

theorem vanish_on_exacts {d : E → ℚ}
    (hz : ∀ i ∈ frozen x, d i = 0)
    (hf : ∀ p ∈ (active x).image (pattern ρ x),
      ∑ i ∈ active x with pattern ρ x i = p, d i = 0) :
    ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  intro A hA
  have sub : ∑ i ∈ active x ∩ A, d i = ∑ i ∈ A, d i := by
    apply sum_subset inter_subset_right
    intro i hi hn
    exact hz i (mem_frozen.mpr (fun hp => hn (mem_inter.mpr ⟨mem_active.mpr hp,hi⟩)))
  rw [← sub]
  have maps : ∀ i ∈ active x ∩ A, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ (mem_inter.mp hi).1
  rw [← sum_fiberwise_of_maps_to maps d]
  apply sum_eq_zero
  intro p hp
  by_cases hm : A ∈ p
  · have eq : (active x ∩ A).filter (fun i => pattern ρ x i = p) =
        (active x).filter (fun i => pattern ρ x i = p) := by
      ext i
      by_cases hi : pattern ρ x i = p
      · have hai : i ∈ A := (mem_filter.mp (show A ∈ pattern ρ x i by rw [hi]; exact hm)).2
        simp only [mem_filter,mem_inter,hai,and_true]
      · simp only [mem_filter,hi,and_false]
    rw [eq]
    exact hf p hp
  · apply sum_eq_zero
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha : A ∈ pattern ρ x i := mem_filter.mpr ⟨hA,(mem_inter.mp hi).2⟩
    exact (hm (he ▸ ha)).elim

theorem direction (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ d : E → ℚ, (∃ i, d i < 0) ∧ (∀ i ∈ frozen x, d i = 0) ∧
      (∀ v ∈ U, ∑ i ∈ D v, d i = 0) ∧ ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  let K := (active x).image (pattern ρ x)
  let F : (E → ℚ) →ₗ[ℚ] ((↥K → ℚ) × (↥U → ℚ) × (↥(frozen x) → ℚ)) :=
    { toFun := fun d =>
        (fun p => ∑ i ∈ active x with pattern ρ x i = p.val, d i,
         fun v => ∑ i ∈ D v.val, d i, fun i => d i.val)
      map_add' := by intro a b; ext <;> simp [sum_add_distrib]
      map_smul' := by intro c a; ext <;> simp [mul_sum] }
  have ne : ¬Function.Injective F := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,K,← Nat.add_assoc] at le
    exact (not_le_of_gt (count_free r h frac few cap large)) le
  have diff : ∃ a b : E → ℚ, F a = F b ∧ ∃ i, a i < b i := by
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨a,b,he,hne⟩ := ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hlt|hlt
    · exact ⟨a,b,he,i,hlt⟩
    · exact ⟨b,a,he.symm,i,hlt⟩
  obtain ⟨a,b,he,i,lt⟩ := diff
  have zero : F (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hz : ∀ j ∈ frozen x, (a-b) j = 0 :=
    fun j hj => congrFun (congrArg (fun z => z.2.2) zero) ⟨j,hj⟩
  exact ⟨a-b,⟨i,sub_neg.mpr lt⟩,hz,
    fun v hv => congrFun (congrArg (fun z => z.2.1) zero) ⟨v,hv⟩,
    vanish_on_exacts hz (fun p hp => congrFun (congrArg Prod.fst zero) ⟨p,hp⟩)⟩

end
end Gillibert.Clique.Round
end

section
/- Degree-bounded rounding in the case of two incidences and a strict bound.
This uses the iterative relaxation argument of Király, Lau and Singh. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

theorem reach {I : Type} [Fintype I] (s d : I → ℚ) (pos : ∀ i, 0 ≤ s i)
    (fix : ∀ i, s i = 0 → d i = 0) (neg : ∃ i, d i < 0) :
    ∃ t : ℚ, (∀ i, 0 ≤ s i + t * d i) ∧ ∃ i, s i ≠ 0 ∧ s i + t * d i = 0 := by
  let A := univ.filter (fun i => d i < 0)
  obtain ⟨i,hi⟩ := neg
  obtain ⟨j,hj,hmin⟩ := A.exists_min_image (fun k => s k / -d k)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have dj := (mem_filter.mp hj).2
  have z : 0 < -d j := neg_pos.mpr dj
  refine ⟨s j / -d j,?_,j,fun e => (ne_of_lt dj) (fix j e),?_⟩
  · intro k
    by_cases hk : d k < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hk)).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩))
      linarith
    · exact add_nonneg (pos k) (mul_nonneg (div_nonneg (pos j) z.le) (le_of_not_gt hk))
  · have e := div_mul_cancel₀ (s j) z.ne'
    linarith

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem improve (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ y : E → ℚ, Base ρ y ∧ (∀ v ∈ U, ∑ i ∈ D v, y i < 4) ∧ active y ⊆ active x ∧
      (frozen x).card + (exacts ρ x).card < (frozen y).card + (exacts ρ y).card := by
  obtain ⟨d,⟨j,hj⟩,hz,hc,he⟩ := direction r h frac few cap large
  let s : E ⊕ Finset E → ℚ := Sum.elim x (fun A => ρ A - ∑ i ∈ A, x i)
  let a : E ⊕ Finset E → ℚ := Sum.elim d (fun A => - ∑ i ∈ A, d i)
  have ps : ∀ i, 0 ≤ s i := by
    rintro (i|A)
    · exact h.pos i
    · exact sub_nonneg.mpr (h.bound A)
  have fix : ∀ i, s i = 0 → a i = 0 := by
    rintro (i|A) hi
    · exact hz i (mem_frozen.mpr (not_lt.mpr (le_of_eq hi)))
    · have ha := he A (mem_exacts.mpr (sub_eq_zero.mp hi).symm)
      exact neg_eq_zero.mpr ha
  obtain ⟨t,hp,i,hi,ht⟩ := reach s a ps fix ⟨.inl j,hj⟩
  let y := fun j => x j + t * d j
  have eq : ∀ A : Finset E, ∑ j ∈ A, y j =
      (∑ j ∈ A, x j) + t * ∑ j ∈ A, d j := by
    intro A
    simp [y,sum_add_distrib,mul_sum]
  have sub : frozen x ⊆ frozen y := by
    intro j hj
    have := hz j hj
    simpa [y,this] using (mem_frozen.mp hj)
  have sub' : exacts ρ x ⊆ exacts ρ y := by
    intro A hA
    rw [mem_exacts,eq,he A hA,mul_zero,add_zero]
    exact mem_exacts.mp hA
  have base : Base ρ y := by
    refine ⟨fun j => hp (.inl j),?_,mem_exacts.mp (sub' (mem_exacts.mpr h.full))⟩
    intro A
    have hA := hp (.inr A)
    change 0 ≤ (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) at hA
    rw [eq]
    linarith
  refine ⟨y,base,?_,?_,?_⟩
  · intro v hv
    rw [eq,hc v hv,mul_zero,add_zero]
    exact cap v hv
  · intro j hj
    by_contra hn
    exact (mem_frozen.mp (sub (mem_frozen.mpr (fun k => hn (mem_active.mpr k))))) (mem_active.mp hj)
  · rcases i with i|A
    · have ne : i ∉ frozen x := by
        intro h'
        change x i ≠ 0 at hi
        exact hi (le_antisymm (le_of_not_gt (mem_frozen.mp h')) (h.pos i))
      have lt := card_lt_card (show frozen x ⊂ frozen y from
        ⟨sub,fun hn => ne (hn (mem_frozen.mpr (not_lt.mpr (le_of_eq ht))))⟩)
      exact Nat.add_lt_add_of_lt_of_le lt (card_le_card sub')
    · have ne : A ∉ exacts ρ x := fun h' => hi (sub_eq_zero.mpr (mem_exacts.mp h').symm)
      have done : A ∈ exacts ρ y := by
        change (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) = 0 at ht
        rw [mem_exacts,eq]
        linarith
      have lt := card_lt_card (show exacts ρ x ⊂ exacts ρ y from ⟨sub',fun hn => ne (hn done)⟩)
      exact Nat.add_lt_add_of_le_of_lt (card_le_card sub) lt

/-- Two occurrences per column, strict fractional degrees below four.
The selected columns span and have degree at most five. -/
theorem round [Fintype V] (r : Rank ρ) (h : Base ρ x)
    (few : ∀ i, (univ.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v, ∑ i ∈ D v, x i < 4) :
    ∃ S : Finset E, ρ univ ≤ ρ S ∧ ∀ v, (S ∩ D v).card ≤ 5 := by
  let ok (y : E → ℚ) := Base ρ y ∧ ∀ v, 5 < (active y ∩ D v).card → ∑ i ∈ D v, y i < 4
  let P := {p : Finset E × Finset (Finset E) // ∃ y, ok y ∧ frozen y = p.1 ∧ exacts ρ y = p.2}
  have : Nonempty P := ⟨⟨(frozen x, exacts ρ x),x,⟨h,fun v _ => cap v⟩,rfl,rfl⟩⟩
  obtain ⟨p,hmax⟩ := Finite.exists_max (fun p : P => p.val.1.card + p.val.2.card)
  obtain ⟨y,⟨base,hw⟩,hy,hz⟩ := p.property
  refine ⟨active y,?_,?_⟩
  · have e : ∑ i ∈ active y, y i = ∑ i, y i :=
      base.subset (fun i hi => iff_of_true hi (mem_univ _))
    have l := base.bound (active y)
    rw [e,base.full] at l
    exact_mod_cast l
  · by_contra hn
    push Not at hn
    obtain ⟨v,hv⟩ := hn
    let U := univ.filter (fun w => 5 < (active y ∩ D w).card)
    have bound : ∀ w ∈ U, ∑ i ∈ D w, y i < 4 := fun w h' => hw w (mem_filter.mp h').2
    have few' : ∀ i, (U.filter (fun w => i ∈ D w)).card ≤ 2 :=
      fun i => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (few i)
    have frac : ∃ i ∈ active y, y i < 1 := by
      by_contra ht
      push Not at ht
      have l : ((active y ∩ D v).card : ℚ) ≤ ∑ i ∈ D v, y i := by
        have eq := base.subset (A := active y ∩ D v) (B := D v) (by
          intro i hi
          rw [mem_inter,and_iff_right hi])
        rw [← eq]
        simpa using sum_le_sum (s := active y ∩ D v) (f := fun _ => (1 : ℚ))
          (g := y) (fun i hi => ht i (mem_inter.mp hi).1)
      have t : (5 : ℚ) < (active y ∩ D v).card := by exact_mod_cast hv
      linarith [hw v hv]
    obtain ⟨z,hz',cap',sub,lt⟩ := improve r base frac few' bound (fun _ hw => (mem_filter.mp hw).2)
    have ho : ok z := by
      refine ⟨hz',fun w lt => cap' w (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      exact lt_of_lt_of_le lt (card_le_card (inter_subset_inter sub (Subset.refl _)))
    rw [hy,hz] at lt
    exact (not_le_of_gt lt) (hmax ⟨(frozen z,exacts ρ z),z,ho,rfl,rfl⟩)


end
end Gillibert.Clique.Round
end

section
/- Two graphic matroids encoded by endpoint equalities. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E A : Type} [Fintype A] (p : E → ChoiceEdge A)

def flat (F : Finset E) : Space (Signals A) := ⨅ e ∈ F, kernels e (p e)

omit [Fintype A] in
theorem mem_flat {f : Signals A} {F : Finset E} : f ∈ flat p F ↔
    ∀ e ∈ F, f (p e).2.1 (p e).1 = f (p e).2.2 (p e).1 := by
  simp only [flat,Submodule.mem_iInf]
  rfl

def rk (F : Finset E) := finrank Bit (Signals A) - finrank Bit (flat p F)

omit [Fintype A] in
theorem flat_anti {F H : Finset E} (le : F ⊆ H) : flat p H ≤ flat p F := by
  intro f hf
  exact (mem_flat p).mpr (fun e he => (mem_flat p).mp hf e (le he))

theorem rk_mono {F H : Finset E} (le : F ⊆ H) : rk p F ≤ rk p H :=
  Nat.sub_le_sub_left (Submodule.finrank_mono (flat_anti p le)) _

theorem flat_eq_of_le {F H : Finset E} (le : F ⊆ H) (lr : rk p H ≤ rk p F) :
    flat p H = flat p F := by
  apply Submodule.eq_of_le_of_finrank_le (flat_anti p le)
  unfold rk at lr
  have := (flat p F).finrank_le
  omega

theorem rk_rank : Rank (rk p) := by
  constructor
  · have eq : flat p ∅ = ⊤ := by ext f; simp [mem_flat]
    rw [rk,eq]
    simp
  · intro i
    let a := p i
    let L : Signals A →ₗ[Bit] Bit :=
      { toFun := fun f => f a.2.1 a.1 - f a.2.2 a.1
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp [mul_sub] }
    have eq : flat p {i} = L.ker := by
      ext f
      simp only [mem_flat,mem_singleton,forall_eq,LinearMap.mem_ker]
      exact sub_eq_zero.symm
    have le := L.range.finrank_le
    rw [finrank_self] at le
    unfold rk
    rw [eq,← L.finrank_range_add_finrank_ker]
    omega
  · intro F H
    have eq : flat p (F ∪ H) = flat p F ⊓ flat p H := by
      ext f
      simp only [mem_flat,Submodule.mem_inf,mem_union]
      grind
    have le : flat p F ⊔ flat p H ≤ flat p (F ∩ H) :=
      sup_le (flat_anti p inter_subset_left) (flat_anti p inter_subset_right)
    have h := Submodule.finrank_mono le
    have t := Submodule.finrank_sup_add_finrank_inf_eq (flat p F) (flat p H)
    have a := (flat p F).finrank_le
    have b := (flat p H).finrank_le
    have c := (flat p (F ∩ H)).finrank_le
    have d := (flat p (F ∪ H)).finrank_le
    unfold rk
    rw [eq] at d ⊢
    omega

theorem rk_insert (e : E) (F : Finset E) : rk p (insert e F) ≤ rk p F + 1 := by
  have t := (rk_rank p).submod {e} F
  rw [singleton_union] at t
  have := (rk_rank p).single e
  omega

theorem rk_union (F H : Finset E) : rk p (F ∪ H) ≤ rk p F + H.card := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert e H he ih =>
    rw [union_insert,card_insert_of_notMem he]
    exact (rk_insert p _ _).trans (by omega)

/-- A family with full rank and as many constraints as its rank is independent. -/
theorem subset_le_rk {F H : Finset E} (le : H ⊆ F) (full : F.card ≤ rk p F) :
    H.card ≤ rk p H := by
  have t := rk_union p H (F \ H)
  rw [union_sdiff_of_subset le,card_sdiff_of_subset le] at t
  have := card_le_card le
  omega

variable [Fintype E]

theorem basis_exists : ∃ F : Finset E, F.card = rk p univ ∧ flat p F = flat p univ := by
  let T := {F : Finset E // F.card = rk p F}
  have : Nonempty T := ⟨⟨∅,by rw [card_empty,(rk_rank p).empty]⟩⟩
  obtain ⟨F,hF⟩ := Finite.exists_max (fun S : T => S.val.card)
  have he : flat p F.val = flat p univ := by
    refine le_antisymm ?_ (flat_anti p (subset_univ _))
    intro f hf
    apply (mem_flat p).mpr
    intro e _
    by_cases h : e ∈ F.val
    · exact (mem_flat p).mp hf e h
    have le : rk p (insert e F.val) ≤ rk p F.val := by
      by_contra hn
      have := rk_insert p e F.val
      have eq := F.property
      have hi := card_insert_of_notMem h
      have ht := hF ⟨insert e F.val,hi.trans (by omega)⟩
      change (insert e F.val).card ≤ F.val.card at ht
      omega
    have eq := flat_eq_of_le p (subset_insert e F.val) le
    exact (mem_flat p).mp (eq.symm ▸ hf) e (mem_insert_self _ _)
  exact ⟨F.val,F.property.trans (by unfold rk; rw [he]),he⟩

def constants (A : Type) : Space (Signals A) where
  carrier := {f | ∀ x y, f x = f y}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} hf hg x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  smul_mem' := fun c _ hf x y => congrArg (c • ·) (hf x y)

omit [Fintype E] [Fintype A] in
theorem constants_le (F : Finset E) : constants A ≤ flat p F := by
  intro f hf
  exact (mem_flat p).mpr (fun e _ => congrFun (hf _ _) _)

omit [Fintype E] in
theorem rk_lt [Nonempty A] (F : Finset E) : rk p F < Fintype.card A * 2 := by
  have n : flat p F ≠ ⊥ := by
    intro hn
    have h : (fun _ _ => (1 : Bit)) ∈ flat p F :=
      (mem_flat p).mpr (fun _ _ => rfl)
    rw [hn,Submodule.mem_bot] at h
    exact one_ne_zero (congrFun (congrFun h (Classical.arbitrary A)) true)
  have ht : 0 < finrank Bit (flat p F) := by
    by_contra hn
    exact n (Submodule.eq_of_le_of_finrank_le bot_le (by rw [finrank_bot];omega)).symm
  have dim : finrank Bit (Signals A) = Fintype.card A * 2 := by
    simp [Signals,finrank_pi_fintype]
  unfold rk
  rw [dim]
  have := Fintype.card_pos (α := A)
  omega

end
end Gillibert.Clique.Round
end

section
/- Average independent bases over a transitive permutation family. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {E A P I : Type} [Fintype E] [Fintype A] [Fintype P] [Fintype I]

def edges (p : E → ChoiceEdge A) (a : A) :=
  univ.filter (fun e => (p e).2.1 = a ∨ (p e).2.2 = a)

omit [Fintype A] in
@[simp] theorem mem_edges {p : E → ChoiceEdge A} {a : A} {e : E} :
    e ∈ edges p a ↔ (p e).2.1 = a ∨ (p e).2.2 = a := by
  simp [edges]

theorem few_edges (p : E → ChoiceEdge A) (e : E) :
    (univ.filter (fun a => e ∈ edges p a)).card ≤ 2 := by
  have sub : univ.filter (fun a => e ∈ edges p a) ⊆ {(p e).2.1,(p e).2.2} := by
    intro a ha
    simpa [eq_comm] using (mem_filter.mp ha).2
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem double_count (p : E → ChoiceEdge A) :
    ∑ a, (edges p a).card ≤ Fintype.card E * 2 := by
  have eq : ∑ a, (edges p a).card = ∑ e, (univ.filter (fun a => e ∈ edges p a)).card := by
    have e : ∀ a, (edges p a).card = ∑ i, if i ∈ edges p a then (1 : ℕ) else 0 := by
      intro a
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      simp
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    simp
  rw [eq]
  simpa using sum_le_sum (s := (univ : Finset E)) (f := fun e => (univ.filter (fun a => e ∈ edges p a)).card)
    (g := fun _ => 2) (fun e _ => few_edges p e)

def liftEdges (t : P → A ≃ A) (q : I → ChoiceEdge A) (e : P × I) : ChoiceEdge A :=
  ((q e.2).1,t e.1 (q e.2).2.1,t e.1 (q e.2).2.2)

def Uniform (t : P → A ≃ A) : Prop :=
  ∀ a b, ∃ σ : P ≃ P, ∀ g z, t g z = a ↔ t (σ g) z = b

omit [Fintype A] in
theorem same_degree (t : P → A ≃ A) (q : I → ChoiceEdge A) (h : Uniform t) (a b : A) :
    (edges (liftEdges t q) a).card = (edges (liftEdges t q) b).card := by
  obtain ⟨σ,hs⟩ := h a b
  let e := σ.prodCongr (Equiv.refl I)
  apply card_equiv e
  intro i
  simp only [mem_edges,liftEdges,e,Equiv.prodCongr_apply]
  exact or_congr (hs _ _) (hs _ _)

variable [Nonempty P]

theorem degree_bound [Nonempty A] (t : P → A ≃ A) (q : I → ChoiceEdge A)
    (h : Uniform t) (small : Fintype.card I < Fintype.card A * 2) (a : A) :
    (∑ _i ∈ edges (liftEdges t q) a, (1 : ℚ) / Fintype.card P) < 4 := by
  let p := liftEdges t q
  have le := double_count p
  have eq : ∑ b, (edges p b).card = Fintype.card A * (edges p a).card := by
    rw [← card_univ (α := A),← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun b _ => same_degree t q h b a)
  rw [eq,Fintype.card_prod] at le
  have lt : (edges p a).card < 4 * Fintype.card P := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card A))
    refine lt_of_le_of_lt le ?_
    have l := Nat.mul_lt_mul_of_pos_left small (Fintype.card_pos (α := P))
    exact (Nat.mul_lt_mul_of_pos_right l (by decide : 0 < 2)).trans_eq (by ring)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_lt_iff₀ (by exact_mod_cast Fintype.card_pos (α := P))).mpr (by exact_mod_cast lt)

def block (g : P) : Finset (P × I) := ({g} : Finset P) ×ˢ univ

omit [Fintype P] [Nonempty P] in
@[simp] theorem block_mem {g : P} {e : P × I} : e ∈ block g ↔ e.1 = g := by
  simp only [block,mem_product,mem_singleton,mem_univ,and_true]

omit [Fintype P] [Nonempty P] in
@[simp] theorem block_card (g : P) : (block (I := I) g).card = Fintype.card I := by
  simp [block]

theorem average (p : P × I → ChoiceEdge A) (total : rk p univ = Fintype.card I)
    (ind : ∀ g : P, (block (I := I) g).card ≤ rk p (block g)) :
    Base (rk p) (fun _ => (1 : ℚ) / Fintype.card P) := by
  have pos : (0 : ℚ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => by positivity,?_,?_⟩
  · intro S
    have le : S.card ≤ Fintype.card P * rk p S := by
      have l : ∀ g : P, (S.filter (fun e => e.1 = g)).card ≤ rk p S := by
        intro g
        have sub : S.filter (fun e => e.1 = g) ⊆ block g :=
          fun _ h => block_mem.mpr (mem_filter.mp h).2
        exact (subset_le_rk p sub (ind g)).trans (rk_mono p (filter_subset _ _))
      have ht := sum_le_sum (s := (univ : Finset P)) (f := fun g => (S.filter (fun e => e.1 = g)).card)
        (g := fun _ => rk p S) (fun g _ => l g)
      have eq := sum_fiberwise S Prod.fst (fun _ => (1 : ℕ))
      simp only [sum_const,smul_eq_mul,mul_one] at eq
      simpa using eq.symm.trans_le ht
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm]
    exact_mod_cast le
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,total,Nat.cast_mul]
    field_simp

end
end Gillibert.Clique.Round
end

section
/- Two connected families with at most five incidences in total per vertex. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {E A P I : Type} [Fintype E] [Fintype A] [Fintype P] [Fintype I]

def Conn (R : A → A → Prop) : Prop :=
  ∀ f : A → Bit, (∀ a b, R a b → f a = f b) → ∀ a b, f a = f b

omit [Fintype A] in
theorem linked_of_flat (p : E → ChoiceEdge A) (full : flat p univ = constants A) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  intro f hf a z
  let g : Signals A := fun x j => if j = b then f x else 0
  have hg : g ∈ flat p univ := by
    apply (mem_flat p).mpr
    intro e _
    by_cases h : (p e).1 = b
    · simp [g,h,hf e h]
    · simp [g,h]
  have hg' : g ∈ constants A := full ▸ hg
  simpa [g] using congrFun (hg' a z) b

theorem basis (R : A → A → Prop) (h : Conn R) :
    ∃ (I : Type) (_ : Fintype I) (q : I → ChoiceEdge A),
      (∀ i, R (q i).2.1 (q i).2.2) ∧ flat q univ = constants A ∧
        rk q univ = Fintype.card I := by
  let E := {e : ChoiceEdge A // R e.2.1 e.2.2}
  let p : E → ChoiceEdge A := Subtype.val
  have eq : flat p univ = constants A := by
    refine le_antisymm ?_ (constants_le p _)
    intro f hf a b
    ext j
    apply h (fun x => f x j) _ a b
    intro x y he
    exact (mem_flat p).mp hf ⟨(j,x,y),he⟩ (mem_univ _)
  obtain ⟨F,hF,hflat⟩ := basis_exists p
  let q : ↥F → ChoiceEdge A := fun i => p i.val
  have same : flat q univ = flat p F := by
    ext f
    rw [mem_flat,mem_flat]
    exact ⟨fun hf e he => hf ⟨e,he⟩ (mem_univ _),fun hf i _ => hf i.val i.property⟩
  refine ⟨↥F,inferInstance,q,fun i => i.val.property,same.trans (hflat.trans eq),?_⟩
  rw [Fintype.card_coe,hF,rk,rk,same,hflat]

omit [Fintype A] [Fintype P] in
theorem block_full (t : P → A ≃ A) (q : I → ChoiceEdge A)
    (full : flat q univ = constants A) (g : P) :
    flat (liftEdges t q) (block g) = constants A := by
  refine le_antisymm ?_ (constants_le _ _)
  intro f hf a b
  have h : f ∘ t g ∈ flat q univ := by
    apply (mem_flat q).mpr
    intro i _
    exact (mem_flat (liftEdges t q)).mp hf (g,i) (block_mem.mpr rfl)
  have hc : f ∘ t g ∈ constants A := full ▸ h
  simpa using hc ((t g).symm a) ((t g).symm b)

omit [Fintype A] in
theorem selected (p : E → ChoiceEdge A) (S : Finset E)
    (full : flat p S = constants A) (cap : ∀ a, (S ∩ edges p a).card ≤ 5) :
    ∃ q : ↥S → ChoiceEdge A, (∀ i, q i = p i.val) ∧
      flat q univ = constants A ∧ ∀ a, (edges q a).card ≤ 5 := by
  let q : ↥S → ChoiceEdge A := fun i => p i.val
  refine ⟨q,fun _ => rfl,?_,?_⟩
  · rw [← full]
    ext f
    rw [mem_flat,mem_flat]
    exact ⟨fun hf e he => hf ⟨e,he⟩ (mem_univ _),fun hf i _ => hf i.val i.property⟩
  · intro a
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (cap a)
    exact fun i hi => mem_inter.mpr ⟨i.property,mem_edges.mpr ((mem_edges (p := q)).mp hi)⟩

/-- Average a pair of forests over the action, then round their fractional
incidences to get spanning families of bounded total degree. -/
theorem double [Nonempty A] [Nonempty P] (R : A → A → Prop) (h : Conn R)
    (t : P → A ≃ A) (hu : Uniform t) (keep : ∀ g a b, R a b → R (t g a) (t g b)) :
    ∃ (E : Type) (_ : Fintype E) (p : E → ChoiceEdge A),
      (∀ e, R (p e).2.1 (p e).2.2) ∧ flat p univ = constants A ∧
        ∀ a, (edges p a).card ≤ 5 := by
  obtain ⟨I,fi,q,hq,hflat,hcard⟩ := basis R h
  let p := liftEdges t q
  have eq : flat p univ = constants A := by
    let g := Classical.arbitrary P
    exact le_antisymm ((flat_anti p (subset_univ (block g))).trans
      (block_full t q hflat g).le) (constants_le _ _)
  have total : rk p univ = Fintype.card I := by rw [← hcard,rk,rk,eq,hflat]
  have each : ∀ g : P, (block (I := I) g).card ≤ rk p (block g) := by
    intro g
    rw [block_card,← hcard,rk,rk,hflat,block_full t q hflat g]
  have small : Fintype.card I < Fintype.card A * 2 := hcard.symm.trans_lt (rk_lt q univ)
  obtain ⟨S,hS,cap⟩ := round (rk_rank p) (average p total each) (few_edges p)
    (degree_bound t q hu small)
  have hs : flat p S = constants A :=
    (flat_eq_of_le p (subset_univ _) hS).symm.trans eq
  obtain ⟨u,ux,uy,uz⟩ := selected p S hs cap
  refine ⟨↥S,inferInstance,u,?_,uy,uz⟩
  intro i
  rw [ux]
  exact keep _ _ _ (hq i.val.2)


end
end Gillibert.Clique.Round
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
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {E A P : Type}

theorem touches [Nontrivial A] {l r : E → A} (h : Linked l r) (a : A) :
    ∃ e, Touch l r e a := by
  by_contra hn
  push Not at hn
  let f : A → Bit := fun z => if z = a then 1 else 0
  have eq : ∀ i, f (l i) = f (r i) := by
    intro i
    have hl : l i ≠ a := fun e => hn i (.inl e)
    have hr : r i ≠ a := fun e => hn i (.inr e)
    simp [f,hl,hr]
  obtain ⟨b,hb⟩ := exists_ne a
  have := h f eq a b
  simp [f,hb] at this

variable [Fintype E]

theorem corrected_small (p : E → ChoiceEdge A) (R : A → A → Prop)
    (adj : ∀ e, R (p e).2.1 (p e).2.2) (full : flat p univ = constants A)
    (cap : ∀ a, (edges p a).card ≤ 5) :
    ∃ (I : Type) (_ : Fintype I) (l r : I → A), Linked l r ∧ Balanced l r ∧
      (∀ i, R (l i) (r i)) ∧ (∀ i, l i ≠ r i) ∧
        ∀ a, (univ.filter (fun i => Touch l r i a)).card ≤ 5 := by
  let l := fun e => (p e).2.1
  obtain ⟨r,hl,hb,hr⟩ := corrected _ _ _ (linked_of_flat p full false) (linked_of_flat p full true)
  let T := univ.filter (fun i => l i ≠ r i)
  have he : ∀ i ∈ T, r i = (p i).2.2 :=
    fun i hi => (hr i).resolve_left (Ne.symm (mem_filter.mp hi).2)
  let L : ↥T → A := fun i => l i.val
  let M : ↥T → A := fun i => r i.val
  refine ⟨↥T,inferInstance,L,M,?_,?_,?_,fun i => (mem_filter.mp i.property).2,?_⟩
  · intro f hf
    apply hl f
    intro i
    by_cases h : l i = r i
    · exact congrArg f h
    · exact hf ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · intro f
    have eq : ∑ i ∈ T, (f (l i) + f (r i)) = ∑ i, (f (l i) + f (r i)) := by
      apply sum_subset (subset_univ _)
      intro i hi hn
      have e : l i = r i := by_contra (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
      rw [e,bit_add]
    rw [sum_subtype T (fun i => Iff.rfl)] at eq
    exact eq.trans (hb f)
  · intro i
    change R (l i.val) (r i.val)
    rw [he i.val i.property]
    exact adj _
  · intro a
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (cap a)
    intro i hi
    have h : l i.val = a ∨ r i.val = a := (mem_filter.mp hi).2
    rw [he i.val i.property] at h
    exact mem_edges.mpr h

variable [DecidableEq A] [DecidableEq E]

omit [Fintype E] in
theorem arrivals (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    {l r : E → A} (adj : ∀ e, R (l e) (r e)) (ne : ∀ e, l e ≠ r e)
    {x y : A} {s : List E} (h : Trace l r x y s) (nd : s.Nodup) :
    ∃ w : List A, (x :: w).IsChain R ∧ ∀ a,
      2 * w.count a + (if x = a then 1 else 0) =
        (s.toFinset.filter (fun e => Touch l r e a)).card + (if y = a then 1 else 0) := by
  induction h with
  | nil => exact ⟨[],by simp,by simp⟩
  | @cons x y z e s he _ ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp nd
    obtain ⟨w,hw,hc⟩ := ih h₂
    have ha : R x y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact adj _
      · exact sym _ _ (adj _)
    have hne : x ≠ y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ne _
      · exact (ne _).symm
    refine ⟨y :: w,List.isChain_cons_cons.mpr ⟨ha,hw⟩,?_⟩
    intro a
    have hx : Touch l r e a ↔ x = a ∨ y = a := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Iff.rfl
      · exact or_comm
    have hn : e ∉ s.toFinset.filter (fun i => Touch l r i a) := by
      intro h
      exact h₁ (List.mem_toFinset.mp (mem_filter.mp h).1)
    have hh := hc a
    rw [List.toFinset_cons,filter_insert,List.count_cons]
    by_cases x' : x = a
    · have y' : y ≠ a := fun hy => hne (x'.trans hy.symm)
      simp only [hx,x',y',true_or,if_true,beq_iff_eq,if_false,card_insert_of_notMem hn] at hh ⊢
      omega
    · by_cases y' : y = a
      · simp only [hx,x',y',or_true,if_true,beq_iff_eq,if_false,card_insert_of_notMem hn] at hh ⊢
        omega
      · simp only [hx,x',y',or_false,if_false,beq_iff_eq] at hh ⊢
        omega

omit [DecidableEq E] in
theorem visit_twice [Nontrivial A] {l r : E → A}
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (hl : Linked l r) (hb : Balanced l r) (adj : ∀ e, R (l e) (r e))
    (ne : ∀ e, l e ≠ r e) (cap : ∀ a, (univ.filter (fun i => Touch l r i a)).card ≤ 5) :
    ∃ w : List A, w.IsChain R ∧ ∀ a, a ∈ w ∧ w.count a ≤ 2 := by
  obtain ⟨e,_⟩ := touches hl (Classical.arbitrary A)
  have : Nonempty E := ⟨e⟩
  obtain ⟨x,s,hs,ns,all⟩ := euler hl hb
  obtain ⟨w,hw,hc⟩ := arrivals R sym adj ne hs ns
  refine ⟨w,hw.tail,?_⟩
  intro a
  have eq : s.toFinset = univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
  have he := hc a
  rw [eq] at he
  obtain ⟨j,hj⟩ := touches hl a
  have pos : 0 < (univ.filter (fun i => Touch l r i a)).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have le := cap a
  exact ⟨List.count_pos_iff.mp (by omega),by omega⟩

omit [DecidableEq E] in
theorem twice [Fintype A] [Nonempty A] [Fintype P] [Nonempty P]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (h : Conn R)
    (t : P → A ≃ A) (hu : Uniform t) (keep : ∀ g a b, R a b → R (t g a) (t g b)) :
    ∃ w : List A, w.IsChain R ∧ ∀ a, a ∈ w ∧ w.count a ≤ 2 := by
  rcases subsingleton_or_nontrivial A with sub|nt
  · let a := Classical.arbitrary A
    exact ⟨[a],by simp,fun b => by rw [Subsingleton.elim b a]; simp⟩
  obtain ⟨I,fi,p,hp,hf,cap⟩ := double R h t hu keep
  obtain ⟨J,fj,l,r,hl,hb,adj,ne,le⟩ := corrected_small p R hp hf cap
  exact visit_twice R sym hl hb adj ne le


end
end Gillibert.Clique.Round
end

section
/-! # Filling a demand on a transitive graph with a triangle

Each vertex asks for m-1 or m-2 visits. For m at least three, the demand
on a single vertex of a triangle fits on the other two vertices. If two
vertices ask simultaneously, all three are in their neighborhood.
Averaging this local Hall inequality gives a permutation of all tickets. -/
namespace Gillibert.General.Tickets
open Gillibert.Clique Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {A P : Type} [Fintype A] [Fintype P] (t : P → A ≃ A)

theorem average (h : Uniform t) (u : A) (f : A → ℕ) :
    Fintype.card A * (∑ g, f (t g u)) = Fintype.card P * (∑ v, f v) := by
  let k := (univ.filter (fun g => t g u = u)).card
  have count (v : A) : (univ.filter (fun g => t g u = v)).card = k := by
    obtain ⟨e,he⟩ := h v u
    apply card_equiv e
    intro g
    simp only [mem_filter,mem_univ,true_and]
    exact he _ _
  have sum (w : A → ℕ) : ∑ g, w (t g u) = k * (∑ v, w v) := by
    rw [← sum_fiberwise univ (fun g => t g u),mul_sum]
    apply sum_congr rfl
    intro v _
    rw [← count v,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro g hg
    rw [(mem_filter.mp hg).2]
  have size := sum (fun _ => 1)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at size
  rw [sum f,← mul_assoc,mul_comm (Fintype.card A),← size]

variable [Nonempty P]

theorem inequality (h : Uniform t) {R : A → A → Prop} (sym : ∀ i j, R i j → R j i)
    (keep : ∀ g i j, R i j → R (t g i) (t g j))
    {a b c : A} (ab : R a b) (ac : R a c) (bc : R b c)
    {m : ℕ} (hm : 3 ≤ m) (x y : A → ℕ) (upper : ∀ i, x i ≤ m - 1)
    (paid : ∀ i j, R i j → 0 < x i → m - 2 ≤ y j ∧ x j ≤ y j) :
    ∑ i, x i ≤ ∑ j, y j := by
  have local_bound (g : P) :
      x (t g a) + x (t g b) + x (t g c) ≤ y (t g a) + y (t g b) + y (t g c) := by
    have e := keep g _ _ ab
    have f := keep g _ _ ac
    have k := keep g _ _ bc
    have := paid _ _ e
    have := paid _ _ (sym _ _ e)
    have := paid _ _ f
    have := paid _ _ (sym _ _ f)
    have := paid _ _ k
    have := paid _ _ (sym _ _ k)
    have := upper (t g a)
    have := upper (t g b)
    have := upper (t g c)
    omega
  have le := Nat.mul_le_mul_left (Fintype.card A)
    (sum_le_sum (s := univ) (fun g _ => local_bound g))
  simp only [sum_add_distrib,mul_add,average t h] at le
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := P))
  omega

abbrev Supply (d : A → ℕ) := Σ a, Fin (d a)

variable (d : A → ℕ)

def load (X : Finset (Supply d)) (a : A) := (X.filter (fun z => z.1 = a)).card

theorem sum_load (X : Finset (Supply d)) : ∑ a, load d X a = X.card := by
  simpa only [sum_const,smul_eq_mul,mul_one,load] using sum_fiberwise X Sigma.fst (fun _ => (1 : ℕ))

theorem total_load (a : A) : load d univ a = d a := by
  unfold load
  rw [← Fintype.card_fin (d a),← card_univ]
  symm
  apply card_bij (fun i _ => (⟨a,i⟩ : Supply d))
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro i _ j _ e
    exact sigma_mk_injective (β := fun k => Fin (d k)) e
  · rintro ⟨b,i⟩ hv
    have e : b = a := (mem_filter.mp hv).2
    subst b
    exact ⟨i,mem_univ _,rfl⟩

theorem exchange (h : Uniform t) {R : A → A → Prop} (sym : ∀ i j, R i j → R j i)
    (keep : ∀ g i j, R i j → R (t g i) (t g j))
    {a b c : A} (ab : R a b) (ac : R a c) (bc : R b c)
    {m : ℕ} (hm : 3 ≤ m) (demand : ∀ i, m - 2 ≤ d i ∧ d i ≤ m - 1) :
    ∃ p : Equiv.Perm (Supply d), ∀ z, R z.1 (p z).1 := by
  let F (z w : Supply d) := R z.1 w.1
  suffices ∃ p, Function.Injective p ∧ ∀ z, F z (p z) by
    obtain ⟨p,hp,e⟩ := this
    exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,e⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective F).mp
  intro X
  let Y := univ.filter (fun w => ∃ z ∈ X, F z w)
  have upper (i : A) : load d X i ≤ d i := by
    rw [← total_load d i]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have pays (i j : A) (ij : R i j) (hi : 0 < load d X i) :
      m - 2 ≤ load d Y j ∧ load d X j ≤ load d Y j := by
    obtain ⟨z,hz⟩ := card_pos.mp hi
    have eq : d j ≤ load d Y j := by
      rw [← total_load d j]
      apply card_le_card
      intro w hw
      obtain ⟨zw,zi⟩ := mem_filter.mp hz
      obtain ⟨wy,wj⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨wy,z,zw,show R z.1 w.1 by rwa [zi,wj]⟩,wj⟩
    exact ⟨(demand j).1.trans eq,(upper j).trans eq⟩
  rw [← sum_load d X,← sum_load d Y]
  exact inequality t h sym keep ab ac bc hm _ _ (fun i => (upper i).trans (demand i).2) pays


end
end Gillibert.General.Tickets
end

section
/-! # Exact multiplicities on a vertex-transitive graph with a triangle -/
namespace Gillibert.General.Tickets
open Gillibert.Clique Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {A E P : Type} [Fintype E] {R : A → A → Prop} {l r : E → A}

def degree (l r : E → A) (a : A) := (univ.filter (fun e => Touch l r e a)).card

theorem visits [DecidableEq A] [Nontrivial A]
    (sym : ∀ i j, R i j → R j i) (link : Linked l r) (even : Balanced l r)
    (adj : ∀ e, R (l e) (r e)) (ne : ∀ e, l e ≠ r e) :
    ∃ w : List A, w.IsChain R ∧ ∀ a, a ∈ w ∧ 2 * w.count a = degree l r a := by
  obtain ⟨e,_⟩ := touches link (Classical.arbitrary A)
  have : Nonempty E := ⟨e⟩
  obtain ⟨x,s,hs,ns,all⟩ := euler link even
  obtain ⟨w,hw,hc⟩ := arrivals R sym adj ne hs ns
  refine ⟨w,hw.tail,?_⟩
  intro a
  have eq : s.toFinset = univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
  have he := hc a
  rw [eq] at he
  obtain ⟨j,hj⟩ := touches link a
  have pos : 0 < (univ.filter (fun i => Touch l r i a)).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨List.count_pos_iff.mp (by omega),Nat.add_right_cancel he⟩

variable [Fintype A]

theorem added (d : A → ℕ) (p : Equiv.Perm (Supply d)) (diff : ∀ z, z.1 ≠ (p z).1)
    (l r : E → A) (a : A) :
    degree (Sum.elim l Sigma.fst) (Sum.elim r (fun z => (p z).1)) a = degree l r a + 2*d a := by
  let w (z : Supply d) := if z.1 = a then 1 else 0
  have total : ∑ z, w z = d a := by
    simpa only [load,card_filter,w] using total_load d a
  simp only [degree,card_filter,Fintype.sum_sum_type]
  refine congrArg (_ + ·) ?_
  calc
    _ = ∑ z, (w z + w (p z)) := by
      apply sum_congr rfl
      intro z _
      have h := diff z
      simp only [Touch,Sum.elim_inr,w]
      by_cases hz : z.1 = a
      · have : (p z).1 ≠ a := fun e => h (hz.trans e.symm)
        simp [hz,this]
      · simp [hz]
    _ = _ := by rw [sum_add_distrib,Equiv.sum_comp p w,total,two_mul]

variable [Nontrivial A] [DecidableEq A] [Fintype P] [Nonempty P]

theorem exact_degree (sym : ∀ i j, R i j → R j i) (loop : ∀ i, ¬R i i)
    (t : P → A ≃ A) (h : Uniform t) (keep : ∀ g i j, R i j → R (t g i) (t g j))
    {a b c : A} (ab : R a b) (ac : R a c) (bc : R b c) {m : ℕ} (hm : 3 ≤ m)
    (link : Linked l r) (even : Balanced l r) (adj : ∀ e, R (l e) (r e))
    (ne : ∀ e, l e ≠ r e) (small : ∀ i, degree l r i ≤ 5) :
    ∃ w : List A, w.IsChain R ∧ ∀ i, w.count i = m := by
  obtain ⟨w,_,cover⟩ := visits sym link even adj ne
  let d (i : A) := m - w.count i
  have size (i : A) : 1 ≤ w.count i ∧ w.count i ≤ 2 := by
    have := small i
    have := (cover i).2
    exact ⟨List.count_pos_iff.mpr (cover i).1,by omega⟩
  have demand (i : A) : m - 2 ≤ d i ∧ d i ≤ m - 1 := by
    have := size i
    unfold d
    omega
  obtain ⟨p,hp⟩ := exchange t d h sym keep ab ac bc hm demand
  let L : E ⊕ Supply d → A := Sum.elim l Sigma.fst
  let M : E ⊕ Supply d → A := Sum.elim r (fun z => (p z).1)
  have linked : Linked L M := fun f hf => link f fun e => hf (.inl e)
  have bal : Balanced L M := by
    intro f
    rw [Fintype.sum_sum_type]
    change ∑ e, (f (l e) + f (r e)) + ∑ z : Supply d, (f z.1 + f (p z).1) = 0
    rw [even f,zero_add,sum_add_distrib,Equiv.sum_comp p (fun z => f z.1),bit_add]
  have edges : ∀ e, R (L e) (M e) := by
    rintro (e|z)
    · exact adj e
    · exact hp z
  have neq : ∀ e, L e ≠ M e := by
    intro e eq
    exact loop _ (eq ▸ edges e)
  obtain ⟨s,hs,vis⟩ := visits sym linked bal edges neq
  refine ⟨s,hs,fun i => ?_⟩
  have h := (vis i).2
  have diff : ∀ z, z.1 ≠ (p z).1 := fun z => neq (.inr z)
  have eq : degree L M i = degree l r i + 2*d i := added d p diff _ _ i
  rw [eq,← (cover i).2] at h
  have := size i
  unfold d at h
  omega

omit [Fintype E] in
theorem exact_tour (sym : ∀ i j, R i j → R j i) (loop : ∀ i, ¬R i i) (conn : Conn R)
    (t : P → A ≃ A) (h : Uniform t) (keep : ∀ g i j, R i j → R (t g i) (t g j))
    {a b c : A} (ab : R a b) (ac : R a c) (bc : R b c) {m : ℕ} (hm : 3 ≤ m) :
    ∃ w : List A, w.IsChain R ∧ ∀ i, w.count i = m := by
  obtain ⟨I,fi,q,hq,hf,cap⟩ := double R conn t h keep
  obtain ⟨J,fj,l,r,hl,hb,adj,ne,le⟩ := corrected_small q R hq hf cap
  exact exact_degree sym loop t h keep ab ac bc hm hl hb adj ne le


end
end Gillibert.General.Tickets
end

section
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {V A : Type} [DecidableEq A] (π : V → A)

theorem two_copies {x y : V} {a : A} {l : List V} (ne : x ≠ y)
    (hx : x ∈ l) (hy : y ∈ l) (fx : π x = a) (fy : π y = a) :
    2 ≤ (l.map π).count a := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hx
  rw [List.map_append,List.count_append,List.map_cons,fx,List.count_cons_self]
  have h : y ∈ s ++ t := by
    simpa [List.mem_append,ne.symm] using hy
  have hp := List.count_pos_iff.mpr (List.mem_map_of_mem (f := π) h)
  rw [fy,List.map_append,List.count_append] at hp
  omega

theorem lift_list (two : ∀ a, ∃ x y, x ≠ y ∧ π x = a ∧ π y = a)
    (w : List A) (le : ∀ a, w.count a ≤ 2) :
    ∃ l : List V, l.Nodup ∧ l.map π = w := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons a w ih =>
    obtain ⟨l,hl,e⟩ := ih (fun b => by
      have := le b
      rw [List.count_cons] at this
      omega)
    obtain ⟨x,y,n,hx,hy⟩ := two a
    have ex : ∃ z, z ∉ l ∧ π z = a := by
      by_cases h : x ∈ l
      · refine ⟨y,?_,hy⟩
        intro h'
        have ht := two_copies π n h h' hx hy
        have hn := le a
        rw [e] at ht
        rw [List.count_cons_self] at hn
        omega
      · exact ⟨x,h,hx⟩
    obtain ⟨z,hz,hz'⟩ := ex
    exact ⟨z :: l,List.nodup_cons.mpr ⟨hz,hl⟩,by rw [List.map_cons,e,hz']⟩

omit [DecidableEq A] in
theorem insert_copy (R : A → A → Prop) (refl : ∀ a, R a a)
    {l : List V} {x : V} (nx : x ∉ l) (seen : π x ∈ l.map π)
    (nd : l.Nodup) (chain : (l.map π).IsChain R) :
    ∃ m : List V, m.Nodup ∧ (m.map π).IsChain R ∧ x ∈ m ∧ ∀ y ∈ l, y ∈ m := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp seen
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hz
  obtain ⟨hs,ht,hne⟩ := List.nodup_append.mp nd
  rw [List.map_append,List.map_cons,List.isChain_append] at chain
  refine ⟨s ++ x :: z :: t,?_,?_,by simp,?_⟩
  · rw [List.nodup_append,List.nodup_cons]
    refine ⟨hs,⟨fun h => nx (List.mem_append.mpr (.inr h)),ht⟩,?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact fun he => nx (List.mem_append.mpr (.inl (he ▸ ha)))
    · exact hne _ ha _ hb
  · rw [List.map_append,List.map_cons,List.map_cons,List.isChain_append]
    refine ⟨chain.1,List.isChain_cons_cons.mpr ⟨by rw [eq]; exact refl _,chain.2.1⟩,?_⟩
    simpa only [List.head?_cons,eq] using chain.2.2
  · intro y hy
    exact List.mem_append.mpr ((List.mem_append.mp hy).imp_right (List.mem_cons_of_mem _))

omit [DecidableEq A] in
theorem drop_equal (Γ : SimpleGraph V) (R : A → A → Prop)
    (adj : ∀ x y, R (π x) (π y) → x ≠ y → Γ.Adj x y)
    (l : List V) (nd : l.Nodup) (chain : (l.map π).IsChain R) : l.IsChain Γ.Adj := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.map_cons,List.map_cons,List.isChain_cons_cons] at chain
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      exact List.isChain_cons_cons.mpr ⟨adj _ _ chain.1
        (fun h => ne (List.mem_cons.mpr (.inl h))),ih nd chain.2⟩

theorem path_of_twice [Finite V] [DecidableEq V] [Nonempty V]
    (Γ : SimpleGraph V) (R : A → A → Prop) (refl : ∀ a, R a a)
    (adj : ∀ x y, R (π x) (π y) → x ≠ y → Γ.Adj x y)
    (two : ∀ a, ∃ x y, x ≠ y ∧ π x = a ∧ π y = a)
    (w : List A) (chain : w.IsChain R) (visits : ∀ a, a ∈ w ∧ w.count a ≤ 2) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,nd,eq⟩ := lift_list π two w (fun a => (visits a).2)
  let T := {F : Finset V // ∃ m : List V, m.toFinset = F ∧ m.Nodup ∧
    (m.map π).IsChain R ∧ ∀ a, a ∈ m.map π}
  have : Nonempty T := ⟨⟨l.toFinset,l,rfl,nd,eq.symm ▸ chain,fun a => eq.symm ▸ (visits a).1⟩⟩
  obtain ⟨F,hF⟩ := Finite.exists_max (fun S : T => S.val.card)
  obtain ⟨m,hm,md,mc,all⟩ := F.property
  have cover : ∀ x, x ∈ m := by
    intro x
    by_contra hn
    obtain ⟨t,td,tc,tx,sub⟩ := insert_copy π R refl hn (all _) md mc
    have eq : ∀ a, a ∈ t.map π := by
      intro a
      obtain ⟨y,hy,he⟩ := List.mem_map.mp (all a)
      exact List.mem_map.mpr ⟨y,sub y hy,he⟩
    have ss : F.val ⊂ t.toFinset := by
      rw [← hm]
      exact ⟨fun i hi => List.mem_toFinset.mpr (sub i (List.mem_toFinset.mp hi)),
        fun h => hn (List.mem_toFinset.mp (h (List.mem_toFinset.mpr tx)))⟩
    exact (not_le_of_gt (card_lt_card ss)) (hF ⟨t.toFinset,t,rfl,td,tc,eq⟩)
  exact path_of_order m (List.ne_nil_of_mem (cover (Classical.arbitrary V)))
    (drop_equal π Γ R adj m md mc) md cover

end
end Gillibert.Clique.Round
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

namespace Twins
variable {V : Type} (Γ : SimpleGraph V)

def near (x y : V) := x = y ∨ Γ.Adj x y

theorem near_symm (x y : V) : near Γ x y ↔ near Γ y x :=
  or_congr eq_comm ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩

def same : Setoid V where
  r := fun x y => ∀ z, near Γ x z ↔ near Γ y z
  iseqv := ⟨fun _ _ => Iff.rfl,fun h z => (h z).symm,fun h k z => (h z).trans (k z)⟩

abbrev Class := Quotient (same Γ)
def π (x : V) : Class Γ := Quotient.mk _ x

def relation : Class Γ → Class Γ → Prop :=
  Quotient.lift₂ (near Γ) (by
    intro x y x' y' hx hy
    exact propext ((hx y).trans ((near_symm _ _ _).trans ((hy x').trans (near_symm _ _ _)))))

theorem refl : ∀ a, relation Γ a a := by
  intro a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  exact Or.inl rfl

theorem symm : ∀ a b, relation Γ a b → relation Γ b a := by
  intro a b
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  exact (near_symm Γ x y).mp

theorem conn (hc : Γ.Connected) : Round.Conn (relation Γ) := by
  intro f hf a b
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨p⟩ := hc.preconnected x y
  induction p with
  | nil => rfl
  | @cons x z y h p ih => exact (hf (π Γ x) (π Γ z) (.inr h)).trans ih

theorem near_move (g : Γ ≃g Γ) (x y : V) : near Γ (g x) (g y) ↔ near Γ x y :=
  or_congr g.injective.eq_iff g.map_adj_iff

theorem same_move (g : Γ ≃g Γ) (x y : V) :
    (same Γ).r x y ↔ (same Γ).r (g x) (g y) := by
  constructor
  · intro h z
    obtain ⟨w,rfl⟩ := g.surjective z
    exact (near_move Γ g x w).trans ((h w).trans (near_move Γ g y w).symm)
  · intro h z
    exact (near_move Γ g x z).symm.trans ((h (g z)).trans (near_move Γ g y z))

def act (g : Γ ≃g Γ) : Class Γ ≃ Class Γ := Quotient.congr g.toEquiv (same_move Γ g)

theorem keep (g : Γ ≃g Γ) (a b : Class Γ) :
    relation Γ a b → relation Γ (act Γ g a) (act Γ g b) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  exact (near_move Γ g x y).mpr

def post (g : Γ ≃g Γ) : (Γ ≃g Γ) ≃ (Γ ≃g Γ) where
  toFun := fun h => h.trans g
  invFun := fun h => h.trans g.symm
  left_inv := fun _ => RelIso.ext (fun _ => g.symm_apply_apply _)
  right_inv := fun _ => RelIso.ext (fun _ => g.apply_symm_apply _)

theorem uniform (vt : IsVertexTransitive Γ) : Round.Uniform (act Γ) := by
  intro a b
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨g,rfl⟩ := vt x y
  refine ⟨post Γ g,?_⟩
  intro h c
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  exact ((act Γ g).injective.eq_iff (a := π Γ (h z)) (b := π Γ x)).symm

/-- True twins allow lifting a two-visit walk on the quotient.
Vertex transitivity propagates one pair to every equivalence class. -/
theorem path [Finite V] [DecidableEq V] (hc : Γ.Connected) (vt : IsVertexTransitive Γ)
    (x y : V) (ne : x ≠ y) (eq : (same Γ).r x y) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  have : Nonempty V := hc.nonempty
  have : Finite (Γ ≃g Γ) := Finite.of_injective (fun g : Γ ≃g Γ => (g : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  let _ := Fintype.ofFinite (Γ ≃g Γ)
  let _ := Fintype.ofFinite (Class Γ)
  have : Nonempty (Class Γ) := ⟨π Γ x⟩
  have two : ∀ a, ∃ u v, u ≠ v ∧ π Γ u = a ∧ π Γ v = a := by
    intro a
    obtain ⟨z,rfl⟩ := Quotient.exists_rep a
    obtain ⟨g,rfl⟩ := vt x z
    exact ⟨g x,g y,g.injective.ne ne,rfl,Quotient.sound ((same_move Γ g x y).mp eq) |>.symm⟩
  obtain ⟨w,hw,hh⟩ := Round.twice (relation Γ) (symm Γ) (conn Γ hc) (act Γ)
    (uniform Γ vt) (keep Γ)
  exact Round.path_of_twice (π Γ) Γ (relation Γ) (refl Γ)
    (fun _ _ h n => Or.resolve_left h n) two w hw hh

end Twins

variable {G : Type} [Group G] {S : Set G}

theorem point_near (s : S) (x : G) (v : Vertex G S) :
    Twins.near (gGraph G S) (point s x) v ↔
      ∃ g : G, point s g = point s x ∧ point v.1 g = v := by
  constructor
  · rintro (rfl|⟨_,g,hg,hv⟩)
    · exact ⟨x,rfl,rfl⟩
    · exact ⟨g,congrArg (fun c => Sigma.mk s c) hg,congrArg (fun c => Sigma.mk v.1 c) hv⟩
  · rintro ⟨g,hg,hv⟩
    by_cases h : s = v.1
    · exact Or.inl (hg.symm.trans ((congrArg (fun t => point t g) h).trans hv))
    · have a := adj_pt _ _ g h
      rw [hg,hv] at a
      exact Or.inr a

theorem repeated_tags [Finite G] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (s t : S) (ne : s ≠ t)
    (eq : Subgroup.zpowers (s : G) = Subgroup.zpowers (t : G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  apply Twins.path _ hc vt (point s 1) (point t 1) (fun h => ne (congrArg Sigma.fst h))
  intro v
  simp only [point_near,pt_eq,eq]


end
end Gillibert.Clique
end

section
/-! # Lifting an exact traversal to independent twin classes -/
namespace Gillibert.General.Tickets
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {V A : Type} [Fintype V] [DecidableEq V] [DecidableEq A] (Γ : SimpleGraph V)

theorem lift [Nonempty V] (π : V → A) {m : ℕ} (size : ∀ a, (univ.filter (fun v => π v = a)).card = m)
    (R : A → A → Prop) (adj : ∀ x y, R (π x) (π y) → Γ.Adj x y)
    (w : List A) (chain : w.IsChain R) (visits : ∀ i, w.count i = m) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  let l := (univ : Finset V).toList
  have nd : l.Nodup := nodup_toList _
  have perm : w.Perm (l.map π) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [visits,← size i]
    have h := nd.card_eq_countP (P := fun x => π x = i)
    simp only [l,toList_toFinset] at h
    rw [h]
    simp [List.count,List.countP_map,l,Function.comp_def]
    congr 1
  obtain ⟨s,e,p⟩ : ∃ s : List V, w = s.map π ∧ s.Perm l := by
    change Relation.Comp (fun x y => x = List.map π y) List.Perm w l
    rw [List.eq_map_comp_perm]
    exact perm
  have cover : ∀ v, v ∈ s := fun v => p.mem_iff.mpr (by simp [l])
  rw [e,List.isChain_map] at chain
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary V)))
    (chain.imp (fun {_ _} h => adj _ _ h)) (p.nodup_iff.mpr nd) cover

abbrev Class := Twins.Class Γᶜ
def project (x : V) : Class Γ := Twins.π Γᶜ x
def Edge (a b : Class Γ) : Prop := ¬ Twins.relation Γᶜ a b

omit [Fintype V] [DecidableEq V] in
theorem near_iff (x y : V) : Twins.near Γᶜ x y ↔ ¬Γ.Adj x y := by
  by_cases e : x = y
  · subst y; simp [Twins.near]
  · simp [Twins.near,SimpleGraph.compl_adj,e]

omit [Fintype V] [DecidableEq V] in
theorem edge_iff (x y : V) : Edge Γ (project Γ x) (project Γ y) ↔ Γ.Adj x y :=
  (near_iff _ _ _).not.trans not_not

omit [Fintype V] [DecidableEq V] in
theorem project_eq (x y : V) : project Γ x = project Γ y ↔ Γ.neighborSet x = Γ.neighborSet y := by
  change Quotient.mk (Twins.same Γᶜ) x = Quotient.mk _ y ↔ _
  rw [Quotient.eq,Set.ext_iff]
  change (∀ z, Twins.near Γᶜ x z ↔ Twins.near Γᶜ y z) ↔ (∀ z, Γ.Adj x z ↔ Γ.Adj y z)
  simp only [near_iff,not_iff_not]

omit [Fintype V] [DecidableEq V] in
theorem complement (vt : IsVertexTransitive Γ) : IsVertexTransitive Γᶜ := by
  intro x y
  obtain ⟨g,hg⟩ := vt x y
  refine ⟨⟨g.toEquiv,?_⟩,hg⟩
  intro u v
  change Γᶜ.Adj (g u) (g v) ↔ Γᶜ.Adj u v
  simp only [SimpleGraph.compl_adj,g.injective.eq_iff,g.map_adj_iff,ne_eq]

omit [Fintype V] [DecidableEq V] in
theorem connected (hc : Γ.Connected) : Conn (Edge Γ) := by
  intro f hf a b
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨p⟩ := hc.preconnected x y
  induction p with
  | nil => rfl
  | @cons x z y h p ih => exact (hf _ _ ((edge_iff Γ _ _).mpr h)).trans ih

omit [DecidableEq V] in
theorem same_size (vt : IsVertexTransitive Γ) (x : V) (a : Class Γ) :
    (univ.filter (fun v => project Γ v = a)).card =
      {y | Γ.neighborSet y = Γ.neighborSet x}.ncard := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep a
  obtain ⟨g,rfl⟩ := complement Γ vt x z
  have eq : {y | Γ.neighborSet y = Γ.neighborSet x} =
      (↑(univ.filter (fun v => project Γ v = project Γ x)) : Set V) := by
    ext; simp [project_eq]
  rw [eq,Set.ncard_coe_finset]
  symm
  apply card_equiv g.toEquiv
  intro v
  simp only [mem_filter,mem_univ,true_and]
  exact ((Twins.act Γᶜ g).injective.eq_iff (a := project Γ v) (b := project Γ x)).symm

end
end Gillibert.General.Tickets
end

section
/-! # Independent twin classes of size at least three -/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open scoped Classical
noncomputable section

namespace Tickets
variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

theorem path (hc : Γ.Connected) (vt : IsVertexTransitive Γ)
    (u v w : V) (uv : Γ.Adj u v) (uw : Γ.Adj u w) (vw : Γ.Adj v w)
    (x : V) (many : 3 ≤ {y | Γ.neighborSet y = Γ.neighborSet x}.ncard) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  have : Nonempty V := hc.nonempty
  have : Finite (Γᶜ ≃g Γᶜ) := Finite.of_injective (fun g : Γᶜ ≃g Γᶜ => (g : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  let _ := Fintype.ofFinite (Γᶜ ≃g Γᶜ)
  let _ := Fintype.ofFinite (Class Γ)
  have loop : ∀ a, ¬ Edge Γ a a := fun a k => k (Twins.refl Γᶜ a)
  have sym : ∀ a b, Edge Γ a b → Edge Γ b a :=
    fun a b h k => h (Twins.symm Γᶜ b a k)
  have ab := (edge_iff Γ u v).mpr uv
  have : Nontrivial (Class Γ) := ⟨project Γ u,project Γ v,fun e => loop _ (e ▸ ab)⟩
  have keep : ∀ g a b, Edge Γ a b → Edge Γ (Twins.act Γᶜ g a) (Twins.act Γᶜ g b) := by
    intro g a b
    obtain ⟨y,rfl⟩ := Quotient.exists_rep a
    obtain ⟨z,rfl⟩ := Quotient.exists_rep b
    exact fun h k => h ((Twins.near_move Γᶜ g y z).mp k)
  obtain ⟨s,hs,n⟩ := exact_tour sym loop (connected Γ hc) (Twins.act Γᶜ)
    (Twins.uniform Γᶜ (complement Γ vt)) keep ab
    ((edge_iff Γ u w).mpr uw) ((edge_iff Γ v w).mpr vw) many
  exact lift Γ (project Γ) (same_size Γ vt x) (Edge Γ) (fun y z => (edge_iff Γ y z).mp) s hs n

end Tickets

theorem false_twins {G : Type} [Group G] [Finite G] {S : Set G}
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (tags : 3 ≤ Nat.card S) (x : Vertex G S)
    (many : 3 ≤ {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard) :
    ∃ (a b : Vertex G S) (p : (gGraph G S).Walk a b), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ : Fintype (Vertex G S) := Fintype.ofFinite _
  let E := Finite.equivFin S
  let a := E.symm ⟨0,by omega⟩
  let b := E.symm ⟨1,by omega⟩
  let c := E.symm ⟨2,by omega⟩
  have ab : a ≠ b := E.symm.injective.ne (by simp [Fin.ext_iff])
  have ac : a ≠ c := E.symm.injective.ne (by simp [Fin.ext_iff])
  have bc : b ≠ c := E.symm.injective.ne (by simp [Fin.ext_iff])
  exact Tickets.path _ hc vt _ _ _ (adj_pt a b 1 ab) (adj_pt a c 1 ac)
    (adj_pt b c 1 bc) x many


end
end Gillibert.General
end

section
/- One tree version of Clique.Round's iterative relaxation after Király, Lau and Singh. -/
namespace Gillibert.Thin
open Gillibert.Clique Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem light_count_free (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 2)
    (large : ∀ v ∈ U, 3 < (active x ∩ D v).card) :
    ((active x).image (pattern ρ x)).card + U.card + (frozen x).card < Fintype.card E := by
  have pos : (0 : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    obtain ⟨i,hi,lt⟩ := frac
    exact sum_pos' (fun j _ => sub_nonneg.mpr (h.le_one r j)) ⟨i,hi,sub_pos.mpr lt⟩
  have div : (U.card : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    rcases U.eq_empty_or_nonempty with hu|hu
    · simpa [hu] using pos
    have low : ∀ v ∈ U, (2 : ℚ) < ∑ i ∈ active x ∩ D v, (1 - x i) := by
      intro v hv
      have l : (4 : ℚ) ≤ (active x ∩ D v).card := by exact_mod_cast large v hv
      have f := h.subset (A := active x ∩ D v) (B := D v) (by
        intro i hi
        rw [mem_inter,and_iff_right hi])
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,f]
      linarith [cap v hv]
    have lower := sum_lt_sum_of_nonempty hu low
    have high : ∑ v ∈ U, ∑ i ∈ active x ∩ D v, (1 - x i) ≤
        2 * ∑ i ∈ active x, (1 - x i) := by
      simp only [← filter_mem_eq_inter,sum_filter]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few i)
        (sub_nonneg.mpr (h.le_one r i))
    rw [sum_const,nsmul_eq_mul] at lower
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at div
  have t := classes_le_mass r h
  have l : (((active x).image (pattern ρ x)).card : ℚ) + U.card < (active x).card := by
    linarith
  have l' : ((active x).image (pattern ρ x)).card + U.card < (active x).card := by
    exact_mod_cast l
  have add : (active x).card + (frozen x).card = Fintype.card E := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun i => 0 < x i)
  omega

theorem light_direction (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 2)
    (large : ∀ v ∈ U, 3 < (active x ∩ D v).card) :
    ∃ d : E → ℚ, (∃ i, d i < 0) ∧ (∀ i ∈ frozen x, d i = 0) ∧
      (∀ v ∈ U, ∑ i ∈ D v, d i = 0) ∧ ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  let K := (active x).image (pattern ρ x)
  let F : (E → ℚ) →ₗ[ℚ] ((↥K → ℚ) × (↥U → ℚ) × (↥(frozen x) → ℚ)) :=
    { toFun := fun d =>
        (fun p => ∑ i ∈ active x with pattern ρ x i = p.val, d i,
         fun v => ∑ i ∈ D v.val, d i, fun i => d i.val)
      map_add' := by intro a b; ext <;> simp [sum_add_distrib]
      map_smul' := by intro c a; ext <;> simp [mul_sum] }
  have ne : ¬Function.Injective F := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,K,← Nat.add_assoc] at le
    exact (not_le_of_gt (light_count_free r h frac few cap large)) le
  have diff : ∃ a b : E → ℚ, F a = F b ∧ ∃ i, a i < b i := by
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨a,b,he,hne⟩ := ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hlt|hlt
    · exact ⟨a,b,he,i,hlt⟩
    · exact ⟨b,a,he.symm,i,hlt⟩
  obtain ⟨a,b,he,i,lt⟩ := diff
  have zero : F (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hz : ∀ j ∈ frozen x, (a-b) j = 0 :=
    fun j hj => congrFun (congrArg (fun z => z.2.2) zero) ⟨j,hj⟩
  exact ⟨a-b,⟨i,sub_neg.mpr lt⟩,hz,
    fun v hv => congrFun (congrArg (fun z => z.2.1) zero) ⟨v,hv⟩,
    vanish_on_exacts hz (fun p hp => congrFun (congrArg Prod.fst zero) ⟨p,hp⟩)⟩

theorem light_improve (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 2)
    (large : ∀ v ∈ U, 3 < (active x ∩ D v).card) :
    ∃ y : E → ℚ, Base ρ y ∧ (∀ v ∈ U, ∑ i ∈ D v, y i < 2) ∧ active y ⊆ active x ∧
      (frozen x).card + (exacts ρ x).card < (frozen y).card + (exacts ρ y).card := by
  obtain ⟨d,⟨j,hj⟩,hz,hc,he⟩ := light_direction r h frac few cap large
  let s : E ⊕ Finset E → ℚ := Sum.elim x (fun A => ρ A - ∑ i ∈ A, x i)
  let a : E ⊕ Finset E → ℚ := Sum.elim d (fun A => - ∑ i ∈ A, d i)
  have ps : ∀ i, 0 ≤ s i := by
    rintro (i|A)
    · exact h.pos i
    · exact sub_nonneg.mpr (h.bound A)
  have fix : ∀ i, s i = 0 → a i = 0 := by
    rintro (i|A) hi
    · exact hz i (mem_frozen.mpr (not_lt.mpr (le_of_eq hi)))
    · have ha := he A (mem_exacts.mpr (sub_eq_zero.mp hi).symm)
      exact neg_eq_zero.mpr ha
  obtain ⟨t,hp,i,hi,ht⟩ := reach s a ps fix ⟨.inl j,hj⟩
  let y := fun j => x j + t * d j
  have eq : ∀ A : Finset E, ∑ j ∈ A, y j =
      (∑ j ∈ A, x j) + t * ∑ j ∈ A, d j := by
    intro A
    simp [y,sum_add_distrib,mul_sum]
  have sub : frozen x ⊆ frozen y := by
    intro j hj
    have := hz j hj
    simpa [y,this] using (mem_frozen.mp hj)
  have sub' : exacts ρ x ⊆ exacts ρ y := by
    intro A hA
    rw [mem_exacts,eq,he A hA,mul_zero,add_zero]
    exact mem_exacts.mp hA
  have base : Base ρ y := by
    refine ⟨fun j => hp (.inl j),?_,mem_exacts.mp (sub' (mem_exacts.mpr h.full))⟩
    intro A
    have hA := hp (.inr A)
    change 0 ≤ (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) at hA
    rw [eq]
    linarith
  refine ⟨y,base,?_,?_,?_⟩
  · intro v hv
    rw [eq,hc v hv,mul_zero,add_zero]
    exact cap v hv
  · intro j hj
    by_contra hn
    exact (mem_frozen.mp (sub (mem_frozen.mpr (fun k => hn (mem_active.mpr k))))) (mem_active.mp hj)
  · rcases i with i|A
    · have ne : i ∉ frozen x := by
        intro h'
        change x i ≠ 0 at hi
        exact hi (le_antisymm (le_of_not_gt (mem_frozen.mp h')) (h.pos i))
      have lt := card_lt_card (show frozen x ⊂ frozen y from
        ⟨sub,fun hn => ne (hn (mem_frozen.mpr (not_lt.mpr (le_of_eq ht))))⟩)
      exact Nat.add_lt_add_of_lt_of_le lt (card_le_card sub')
    · have ne : A ∉ exacts ρ x := fun h' => hi (sub_eq_zero.mpr (mem_exacts.mp h').symm)
      have done : A ∈ exacts ρ y := by
        change (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) = 0 at ht
        rw [mem_exacts,eq]
        linarith
      have lt := card_lt_card (show exacts ρ x ⊂ exacts ρ y from ⟨sub',fun hn => ne (hn done)⟩)
      exact Nat.add_lt_add_of_le_of_lt (card_le_card sub) lt

/-- Two occurrences per column, strict fractional degrees below two.
The selected columns span and have degree at most three. -/
theorem light_round [Fintype V] (r : Rank ρ) (h : Base ρ x)
    (few : ∀ i, (univ.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v, ∑ i ∈ D v, x i < 2) :
    ∃ S : Finset E, ρ univ ≤ ρ S ∧ ∀ v, (S ∩ D v).card ≤ 3 := by
  let ok (y : E → ℚ) := Base ρ y ∧ ∀ v, 3 < (active y ∩ D v).card → ∑ i ∈ D v, y i < 2
  let P := {p : Finset E × Finset (Finset E) // ∃ y, ok y ∧ frozen y = p.1 ∧ exacts ρ y = p.2}
  have : Nonempty P := ⟨⟨(frozen x, exacts ρ x),x,⟨h,fun v _ => cap v⟩,rfl,rfl⟩⟩
  obtain ⟨p,hmax⟩ := Finite.exists_max (fun p : P => p.val.1.card + p.val.2.card)
  obtain ⟨y,⟨base,hw⟩,hy,hz⟩ := p.property
  refine ⟨active y,?_,?_⟩
  · have e : ∑ i ∈ active y, y i = ∑ i, y i :=
      base.subset (fun i hi => iff_of_true hi (mem_univ _))
    have l := base.bound (active y)
    rw [e,base.full] at l
    exact_mod_cast l
  · by_contra hn
    push Not at hn
    obtain ⟨v,hv⟩ := hn
    let U := univ.filter (fun w => 3 < (active y ∩ D w).card)
    have bound : ∀ w ∈ U, ∑ i ∈ D w, y i < 2 := fun w h' => hw w (mem_filter.mp h').2
    have few' : ∀ i, (U.filter (fun w => i ∈ D w)).card ≤ 2 :=
      fun i => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (few i)
    have frac : ∃ i ∈ active y, y i < 1 := by
      by_contra ht
      push Not at ht
      have l : ((active y ∩ D v).card : ℚ) ≤ ∑ i ∈ D v, y i := by
        have eq := base.subset (A := active y ∩ D v) (B := D v) (by
          intro i hi
          rw [mem_inter,and_iff_right hi])
        rw [← eq]
        simpa using sum_le_sum (s := active y ∩ D v) (f := fun _ => (1 : ℚ))
          (g := y) (fun i hi => ht i (mem_inter.mp hi).1)
      have t : (3 : ℚ) < (active y ∩ D v).card := by exact_mod_cast hv
      linarith [hw v hv]
    obtain ⟨z,hz',cap',sub,lt⟩ := light_improve r base frac few' bound (fun _ hw => (mem_filter.mp hw).2)
    have ho : ok z := by
      refine ⟨hz',fun w lt => cap' w (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      exact lt_of_lt_of_le lt (card_le_card (inter_subset_inter sub (Subset.refl _)))
    rw [hy,hz] at lt
    exact (not_le_of_gt lt) (hmax ⟨(frozen z,exacts ρ z),z,ho,rfl,rfl⟩)

end
end Gillibert.Thin
end

section
namespace Gillibert.Thin
open Gillibert.Clique Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

variable {E A P I : Type} [Fintype E] [Fintype A] [Fintype P] [Fintype I]

theorem minor [Nonempty A] (R : A → A → Prop) (h : Conn R) :
    ∃ (I : Type) (_ : Fintype I) (q : I → ChoiceEdge A) (b : Bool),
      (∀ i, R (q i).2.1 (q i).2.2) ∧ (∀ i, (q i).1 = b) ∧
        Linked (fun i => (q i).2.1) (fun i => (q i).2.2) ∧
        rk q univ = Fintype.card I ∧ Fintype.card I < Fintype.card A := by
  obtain ⟨E,fe,p,pe,pf,pc⟩ := basis R h
  have sm : Fintype.card E < Fintype.card A * 2 := pc.symm.trans_lt (rk_lt _ _)
  have ex : ∃ b : Bool, (univ.filter (fun i => (p i).1 = b)).card < Fintype.card A := by
    have e := card_filter_add_card_filter_not (s := univ) (fun i => (p i).1 = true)
    simp only [card_univ,Bool.not_eq_true] at e
    by_contra! no
    have := no false
    have := no true
    omega
  obtain ⟨b,hb⟩ := ex
  let F := univ.filter (fun i => (p i).1 = b)
  let q := fun i : ↥F => p i.val
  have same : flat q univ = flat p F := by
    ext f
    rw [mem_flat,mem_flat]
    exact ⟨fun hf e he => hf ⟨e,he⟩ (mem_univ _),fun hf i _ => hf i.val i.property⟩
  have full : F.card = rk p F := by
    refine le_antisymm (subset_le_rk p (subset_univ _) (by rw [pc,card_univ])) ?_
    have le := rk_union p ∅ F
    rwa [empty_union,(rk_rank p).empty,zero_add] at le
  refine ⟨↥F,inferInstance,q,b,fun i => pe i.val,fun i => (mem_filter.mp i.property).2,?_,?_,?_⟩
  · intro f hf
    apply linked_of_flat p pf b f
    exact fun i hi => hf ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · rw [Fintype.card_coe,full,rk,rk,same]
  · rwa [Fintype.card_coe]

theorem strict [Nonempty A] [Nonempty P] (t : P → A ≃ A) (q : I → ChoiceEdge A)
    (h : Uniform t) (small : Fintype.card I < Fintype.card A) (a : A) :
    (∑ _i ∈ edges (liftEdges t q) a, (1 : ℚ) / Fintype.card P) < 2 := by
  let p := liftEdges t q
  have le := double_count p
  have eq : ∑ b, (edges p b).card = Fintype.card A * (edges p a).card := by
    rw [← card_univ (α := A),← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun b _ => same_degree t q h b a)
  rw [eq,Fintype.card_prod] at le
  have lt : (edges p a).card < 2 * Fintype.card P := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card A))
    refine lt_of_le_of_lt le ?_
    have l := Nat.mul_lt_mul_of_pos_left small (Fintype.card_pos (α := P))
    exact (Nat.mul_lt_mul_of_pos_right l (by decide : 0 < 2)).trans_eq (by ring)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_lt_iff₀ (by exact_mod_cast Fintype.card_pos (α := P))).mpr (by exact_mod_cast lt)

theorem cap_on (p : E → ChoiceEdge A) (S : Finset E)
    (cap : ∀ a, (S ∩ edges p a).card ≤ 3) (a : A) :
    General.Tickets.degree (fun e : ↥S => (p e.val).2.1) (fun e : ↥S => (p e.val).2.2) a ≤ 3 := by
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (cap a)
  exact fun e he => mem_inter.mpr ⟨e.property,mem_edges.mpr (mem_filter.mp he).2⟩

theorem subcubic [Nonempty A] [Nonempty P] (R : A → A → Prop) (h : Conn R)
    (t : P → A ≃ A) (hu : Uniform t) (keep : ∀ g a b, R a b → R (t g a) (t g b)) :
    ∃ (E : Type) (_ : Fintype E) (l r : E → A), (∀ e, R (l e) (r e)) ∧ Linked l r ∧
        ∀ a, General.Tickets.degree l r a ≤ 3 := by
  obtain ⟨I,fi,q,b,hq,hb,hf,hcard,small⟩ := minor R h
  let p := liftEdges t q
  have test (f : Signals A) (g : P) :
      f ∈ flat p (block g) ↔ ∀ x y, f x b = f y b := by
    rw [mem_flat]
    constructor
    · intro he x y
      have u := hf (fun z => f (t g z) b) (fun i => by
        have a := he (g,i) (block_mem.mpr rfl)
        simp only [p,liftEdges,hb] at a
        exact a) ((t g).symm x) ((t g).symm y)
      simpa using u
    intro he e _
    simp only [p,liftEdges,hb];apply he
  have same (g : P) : flat p (block g) = flat q univ := by
    ext f
    rw [test,mem_flat]
    simp only [hb]
    exact ⟨fun he e _ => he _ _,fun h => hf (fun x => f x b) (fun i => h i (mem_univ _))⟩
  have eq : flat p univ = flat q univ := by
    refine le_antisymm ((flat_anti p (subset_univ (block (Classical.arbitrary P)))).trans
      (same _).le) ?_
    intro f he
    apply (mem_flat p).mpr
    intro e _
    exact (mem_flat p).mp ((same e.1).ge he) e (block_mem.mpr rfl)
  have total : rk p univ = Fintype.card I := by rw [← hcard,rk,rk,eq]
  have each : ∀ g : P, (block (I := I) g).card ≤ rk p (block g) := by
    intro g
    rw [block_card,← hcard,rk,rk,same]
  obtain ⟨S,hS,cap⟩ := light_round (rk_rank p) (Round.average p total each)
    (few_edges p) (strict t q hu small)
  have hs : flat p S = flat q univ := (flat_eq_of_le p (subset_univ _) hS).symm.trans eq
  let l := fun e : ↥S => (p e.val).2.1
  let r := fun e : ↥S => (p e.val).2.2
  refine ⟨↥S,inferInstance,l,r,fun e => keep _ _ _ (hq e.val.2),?_,?_⟩
  · intro f ok
    have a : (fun x _ => f x) ∈ flat q univ := by
      rw [← hs]
      exact (mem_flat p).mpr fun e he => ok ⟨e,he⟩
    exact hf f fun e => (mem_flat q).mp a e (mem_univ _)
  exact cap_on p S cap


end
end Gillibert.Thin
end

section
namespace Gillibert.Thin
open Gillibert.Clique Gillibert.General.Tickets
open scoped Classical
open Finset
noncomputable section

variable {W A E F : Type} [Fintype W] [Fintype E] [Fintype F] [Fintype A]

theorem half (π : W → A) (t : W → W) (inv : Function.Involutive t)
    {R : A → A → Prop} (loop : ∀ a, ¬R a a) (adj : ∀ w, R (π w) (π (t w))) :
    ∃ (F : Type) (_ : Fintype F) (l r : F → A), (∀ e, R (l e) (r e)) ∧
      ∀ a, degree l r a = (univ.filter (fun w => π w = a)).card := by
  let f := Fintype.equivFin W
  let B := {w : W // f w < f (t w)}
  let l := fun e : B => π e.val
  let r := fun e : B => π (t e.val)
  have diff (w : W) : π w ≠ π (t w) := fun h => loop _ (h ▸ adj w)
  have back (e : B) : ¬ f (t e.val) < f (t (t e.val)) := by
    rw [inv _]
    exact not_lt.mpr e.property.le
  let _ := Fintype.ofFinite B
  refine ⟨B,inferInstance,l,r,fun e => adj e.val,?_⟩
  intro a
  let u := fun e : B => if l e = a then e.val else t e.val
  have two (e : B) : u e = e.val ∨ u e = t e.val := by unfold u;split <;> simp
  have inj : Function.Injective u := by
    intro e z eq
    rcases two e with h|h <;> rcases two z with k|k <;> rw [h,k] at eq
    · exact Subtype.ext eq
    · exact (back z (eq ▸ e.property)).elim
    · exact (back e (eq.symm ▸ z.property)).elim
    · exact Subtype.ext (inv.injective eq)
  refine card_bij (fun e _ => u e) ?_ (fun _ _ _ _ h => inj h) ?_
  · intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold u
    split
    next h => exact h
    next h => exact (mem_filter.mp he).2.resolve_left h
  intro w hw
  have v := (mem_filter.mp hw).2
  rcases lt_or_ge (f w) (f (t w)) with h|h
  · let e : B := ⟨w,h⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,.inl v⟩,if_pos (show l e = a from v)⟩
  have n : f w ≠ f (t w) := fun eq => diff w (congrArg π (f.injective eq))
  let e : B := ⟨t w,by rw [inv w];exact lt_of_le_of_ne h (Ne.symm n)⟩
  have ne : l e ≠ a := fun eq => diff w (v.trans eq.symm)
  have ea : r e = a := by change π (t (t w)) = a; rwa [inv w]
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,.inr ea⟩,(if_neg ne).trans (inv w)⟩

theorem distribute {K : Type} [AddCommMonoid K] (l r : E → A) (ne : ∀ e, l e ≠ r e)
    (f : A → K) : ∑ a, degree l r a • f a = ∑ e, (f (l e) + f (r e)) := by
  have d (a : A) : degree l r a • f a = ∑ e, if Touch l r e a then f a else 0 := by
    rw [← sum_filter,sum_const];rfl
  simp_rw [d]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have s (a : A) : (if Touch l r e a then f a else 0) =
      (if l e = a then f a else 0) + (if r e = a then f a else 0) := by
    by_cases h : l e = a
    · have h' : r e ≠ a := fun q => ne e (h.trans q.symm)
      simp [Touch,h,h']
    · simp [Touch,h]
  simp_rw [s,sum_add_distrib]
  simp

theorem degrees_even (l r : E → A) (ne : ∀ e, l e ≠ r e) :
    ∑ a, degree l r a = Fintype.card E * 2 := by
  simpa only [smul_eq_mul,mul_one,sum_const,card_univ] using
    distribute l r ne (fun _ => (1 : ℕ))

theorem balanced_four (l r : E → A) (ne : ∀ e, l e ≠ r e) (full : ∀ a, degree l r a = 4) :
    Balanced l r := by
  intro f
  rw [← distribute l r ne f]
  apply sum_eq_zero
  intro a _
  rw [full,show (4:ℕ) = 2+2 by decide,add_smul,two_smul,bit_add]

theorem concat (l r : E → A) (s z : F → A) (a : A) :
    degree (Sum.elim l s) (Sum.elim r z) a = degree l r a + degree s z a := by
  simp only [degree,card_filter,Fintype.sum_sum_type]
  rfl

end
end Gillibert.Thin
end

section
namespace Gillibert.Thin
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.General.Tickets
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]
    (Γ : SimpleGraph V) (C : Finset V)

theorem finish (h : Cover Γ C) (l r : E → V) (adj : ∀ i, Γ.Adj (l i) (r i))
    (link : Linked l r) (cap : ∀ a, degree l r a ≤ 3) :
    ∃ w : List V, w.IsChain Γ.Adj ∧ ∀ a, w.count a = 2 := by
  let d := fun a => 4 - degree l r a
  have pos (a : V) : 0 < d a := by
    have := cap a
    unfold d
    omega
  have need (a : V) : d a ≤ 3 := by
    obtain ⟨e,he⟩ := Round.touches link a
    have z : 0 < degree l r a := card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    unfold d
    omega
  let π := fun w : Supply d => w.1
  have sur : Function.Surjective π := fun a => ⟨⟨a,⟨0,pos a⟩⟩,rfl⟩
  have qty (a : V) : (univ.filter (fun w => π w = a)).card = d a := by
    refine Eq.trans ?_ (total_load d a)
    apply congrArg Finset.card
    ext x; simp only [π,load,mem_filter]
  have few (a : V) : (univ.filter (fun w => π w = a)).card ≤ 3 := (qty a).trans_le (need a)
  have ev : Even (Nat.card (Supply d)) := by
    have eq (a : V) : d a + degree l r a = 4 := Nat.sub_add_cancel ((cap a).trans (by decide))
    have s := sum_congr (s₁ := univ) rfl (fun a _ => eq a)
    rw [sum_add_distrib,degrees_even l r (fun i => (adj i).ne),sum_const,card_univ,smul_eq_mul] at s
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact ⟨2 * Fintype.card V - Fintype.card E,by omega⟩
  obtain ⟨t,inv,ht⟩ := all_paired Γ C h π sur few ev
  obtain ⟨F,ff,p,q,hp,deg⟩ := half π t inv (R := Γ.Adj) (fun _ a => a.ne rfl) ht
  let L : E ⊕ F → V := Sum.elim l p
  let M : E ⊕ F → V := Sum.elim r q
  have full (a : V) : degree L M a = 4 := by
    rw [show degree L M a = _ from concat l r p q a,deg]
    change degree l r a + load d univ a = 4
    rw [total_load]
    exact Nat.add_sub_of_le ((cap a).trans (by decide))
  have edge : ∀ i, Γ.Adj (L i) (M i) := by
    rintro (e|i)
    · exact adj _
    · exact hp _
  have lk : Linked L M := fun f hf => link f fun e => hf (.inl e)
  have ne := fun i => (edge i).ne
  obtain ⟨w,ok,use⟩ := visits (R := Γ.Adj) (fun _ _ g => g.symm) lk
    (balanced_four L M ne full) edge ne
  exact ⟨w,ok,fun a => by have := (use a).2.trans (full a);omega⟩

theorem tour (h : Cover Γ C) :
    ∃ w : List V, w.IsChain Γ.Adj ∧ ∀ a, w.count a = 2 := by
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  let _ := Fintype.ofFinite (Γ ≃g Γ)
  have conn : Round.Conn Γ.Adj := by
    intro f hf a b
    obtain ⟨p⟩ := h.conn.preconnected a b
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hf _ _ h).trans ih
  let t := fun g : Γ ≃g Γ => g.toEquiv
  have hu : Round.Uniform t := by
    intro a b
    obtain ⟨g,rfl⟩ := h.vt a b
    exact ⟨Twins.post Γ g,fun f z => (g.injective.eq_iff (a := f z) (b := a)).symm⟩
  obtain ⟨E,fe,l,r,ad,lk,cp⟩ := subcubic Γ.Adj conn t hu (fun g _ _ a => g.map_adj_iff.mpr a)
  exact finish Γ C h l r ad lk cp


end
end Gillibert.Thin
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
namespace Gillibert.Thin
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.General.Tickets
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

def base (Γ : SimpleGraph V) : SimpleGraph (Class Γ) where
  Adj := Edge Γ
  symm := ⟨fun a b h k => h (Twins.symm Γᶜ b a k)⟩
  loopless := ⟨fun a k => k (Twins.refl Γᶜ a)⟩

def down (g : Γ ≃g Γ) : base Γ ≃g base Γ where
  toEquiv := Twins.act Γᶜ (⟨g.toEquiv,by
    intro u v
    change Γᶜ.Adj (g u) (g v) ↔ Γᶜ.Adj u v
    simp only [SimpleGraph.compl_adj,g.injective.eq_iff,g.map_adj_iff,ne_eq]⟩ : Γᶜ ≃g Γᶜ)
  map_rel_iff' := by
    intro a b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    change Edge Γ (project Γ (g x)) (project Γ (g y)) ↔ Edge Γ (project Γ x) (project Γ y)
    rw [edge_iff,edge_iff,g.map_adj_iff]

theorem descend (C : Finset V) (h : Cover Γ C) :
    Cover (base Γ) (C.image (project Γ)) := by
  constructor
  · let f : Γ →g base Γ := ⟨project Γ,fun a => (edge_iff Γ _ _).mpr a⟩
    exact h.conn.map f (fun a => Quotient.exists_rep a)
  · intro a b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    obtain ⟨g,rfl⟩ := h.vt x y
    exact ⟨down Γ g,rfl⟩
  · intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (edge_iff Γ x y).mpr (h.cl x hx y hy (fun k => ne (k ▸ rfl)))
  · suffices Set.InjOn (project Γ) C by rw [card_image_of_injOn this];exact h.k
    intro x hx y hy e
    by_contra n
    have a : (base Γ).Adj (project Γ x) (project Γ y) := (edge_iff Γ _ _).mpr (h.cl x hx y hy n)
    exact a.ne e
  intro a b e
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨g,u,v⟩ := h.edges _ _ ((edge_iff Γ x y).mp e)
  exact ⟨down Γ g,mem_image_of_mem _ u,mem_image_of_mem _ v⟩

theorem two (C : Finset V) (h : Cover Γ C)
    (x : V) (sz : {y | Γ.neighborSet y = Γ.neighborSet x}.ncard = 2) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  have : Nonempty V := ⟨x⟩
  let _ := Fintype.ofFinite (Class Γ)
  have hc := descend Γ C h
  have : Nontrivial (Class Γ) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    have := hc.k.trans (card_le_univ _)
    omega
  obtain ⟨w,ok,d⟩ := tour _ _ hc
  exact lift Γ (project Γ) (fun a => (same_size Γ h.vt x a).trans sz)
    (base Γ).Adj (fun _ _ => (edge_iff Γ _ _).mp) w ok d

theorem doubled {G : Type} [Group G] [Finite G] {S : Set G}
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (tags : 4 ≤ Nat.card S) (x : Vertex G S)
    (sz : {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard = 2) :
    ∃ (a b : Vertex G S) (p : (gGraph G S).Walk a b), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  let _ := Fintype.ofFinite S
  let C := univ.image (fun s : S => point s 1)
  apply two _ C _ x sz
  refine ⟨hc,vt,?_,?_,?_⟩
  · intro a ha b hb ne
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp hb
    exact adj_pt _ _ _ (fun he => ne (he ▸ rfl))
  · have inj : Function.Injective (fun s : S => point s 1) := fun _ _ he => congrArg Sigma.fst he
    simpa only [C,card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card] using tags
  rintro ⟨s,a⟩ ⟨t,b⟩ ⟨_,u,hu,hv⟩
  change Quotient.mk _ u = a at hu
  change Quotient.mk _ u = b at hv
  subst a b
  change ∃ g : gGraph G S ≃g gGraph G S, g (point s u) ∈ C ∧ g (point t u) ∈ C
  refine ⟨General.Tri.move u⁻¹,?_⟩
  rw [General.Tri.move_point,General.Tri.move_point,mul_inv_cancel]
  exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩


end
end Gillibert.Thin
end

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
/-! # The translation subgroup for the (3,3,3) relations

For a, b and (a*b)⁻¹ of order three, the kernel from the two-tag
calculation has two commuting generators. The third generator gives
the same quotient element as the other two. -/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem connected (s : S) (gen : Subgroup.closure S = ⊤) : (gGraph G S).Connected := by
  let R := (gGraph G S).Reachable
  have join (t u : S) (x : G) : R (point t x) (point u x) := by
    by_cases h : t = u
    · subst u; exact .rfl
    exact (adj_pt _ _ _ h).reachable
  have go (y : G) : ∀ x : G, R (point s x) (point s (y*x)) := by
    have mem : y ∈ Subgroup.closure S := gen.symm ▸ (Subgroup.mem_top y)
    refine Subgroup.closure_induction (p := fun y _ => ∀ x : G, R (point s x) (point s (y*x)))
      ?_ ?_ ?_ ?_ mem
    · intro a ha x
      let t : S := ⟨a,ha⟩
      have eq : point t x = point t (a*x) :=
        (pt_eq _ _ _).mpr (by rw [mul_inv_cancel_right]; exact Subgroup.mem_zpowers _)
      exact (join s t x).trans (eq.symm ▸ join t s (a*x))
    · intro x; rw [one_mul]
    · intro a b _ _ ha hb x
      rw [mul_assoc]
      exact (hb x).trans (ha _)
    · intro a _ ha x
      simpa using (ha (a⁻¹*x)).symm
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨point s 1,?_⟩
  intro v
  obtain ⟨x,hx⟩ := pt_covers v
  exact (show R (point s 1) (point s x) by simpa using go x 1).trans
    ((join s v.1 x).trans (by rw [hx]))

theorem kernel_comm {a b : G} (h : a⁻¹*b * (a*b⁻¹) = a*b⁻¹ * (a⁻¹*b)) :
    ∀ x ∈ kernelPair a b, ∀ y ∈ kernelPair a b, x*y = y*x := by
  let P := ({a*b⁻¹,a⁻¹*b} : Set G)
  have he : kernelPair a b = Subgroup.closure P := by
    rw [kernelPair,Subgroup.zpowers_eq_closure,Subgroup.zpowers_eq_closure,← Subgroup.closure_union]
    rfl
  have hc : IsMulCommutative (Subgroup.closure P) := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy
    simp only [P,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact h.symm
    · exact h
    · rfl
  rw [he]
  exact fun _ hx _ hy => setLike_mul_comm hx hy

theorem cube_transversal (hc : (gGraph G S).Connected)
    (cube : ∀ s : S, (s : G) ^ 3 = 1) (K : Subgroup G) [K.Normal]
    (a : G) (outside : a ∉ K)
    (images : ∀ s : S, Subgroup.zpowers (QuotientGroup.mk' K s) =
      Subgroup.zpowers (QuotientGroup.mk' K a)) :
    Core.Transversal S K := by
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  constructor
  · intro s x
    let L := Subgroup.comap q (Subgroup.zpowers (q s))
    have top : L = ⊤ := by
      apply top_unique
      rw [← Core.generates hc,Subgroup.closure_le]
      intro t ht
      apply Subgroup.mem_comap.mpr
      rw [images s,← images ⟨t,ht⟩]
      exact Subgroup.mem_zpowers _
    have hx : q x ∈ Subgroup.zpowers (q s) :=
      Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro s x y hx hy e
    have out : (s : G) ∉ K := by
      intro h
      have hs : q s = 1 := MonoidHom.mem_ker.mp (ker.symm ▸ h)
      have ha := Subgroup.mem_zpowers (q a)
      rw [← images s,hs,Subgroup.zpowers_one_eq_bot,Subgroup.mem_bot] at ha
      exact outside (ker ▸ MonoidHom.mem_ker.mpr ha)
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases mem_three (cube s) ((pt_eq _ _ _).mp e) with h|h|h
    · exact h
    · exact (out (h ▸ hK)).elim
    · exact (out (K.inv_mem_iff.mp (h ▸ hK))).elim

end
end Gillibert.General.Tri
end

section
/-! # A Hamiltonian path from a three-term relation between cubic generators -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem generator {a x : G} (h : a^3 = 1) (hx : x ∈ Subgroup.zpowers a) (ne : x ≠ 1) :
    Subgroup.zpowers a = Subgroup.zpowers x ∧ x^3 = 1 := by
  rcases (mem_three h hx).resolve_left ne with rfl|rfl
  · exact ⟨rfl,h⟩
  · exact ⟨Subgroup.zpowers_inv.symm,by rw [inv_pow,h,inv_one]⟩

theorem cube_relation [Finite G] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (cube : ∀ s : S, (s : G) ^ 3 = 1)
    (a b c : S) (ab : a ≠ b) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (x y z : G) (hx : x ∈ Subgroup.zpowers (a : G)) (hy : y ∈ Subgroup.zpowers (b : G))
    (hz : z ∈ Subgroup.zpowers (c : G)) (nx : x ≠ 1) (ny : y ≠ 1) (nz : z ≠ 1)
    (rel : x*y*z=1) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  obtain ⟨ax,cx⟩ := generator (cube a) hx nx
  obtain ⟨by',cy⟩ := generator (cube b) hy ny
  obtain ⟨cz,cub⟩ := generator (cube c) hz nz
  have inv : z = (x*y)⁻¹ := (inv_eq_of_mul_eq_one_right rel).symm
  let T := ({(a : G),(b : G)} : Set G)
  let A : T := ⟨a,by simp [T]⟩
  let B : T := ⟨b,by simp [T]⟩
  have nt : Nontrivial S := ⟨a,b,ab⟩
  have pair : Pair A B x y := by
    refine ⟨fun h => ab (Subtype.ext (congrArg (fun t : T => t.val) h)),?_,ax,by',cx,cy⟩
    intro t
    have d := t.property
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at d
    exact d.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have gen : Subgroup.closure T = ⊤ := by
    have ha := Subgroup.subset_closure A.property
    have hb := Subgroup.subset_closure B.property
    have h₁ := (Subgroup.zpowers_le.mpr ha) hx
    have h₂ := (Subgroup.zpowers_le.mpr hb) hy
    have h₃ : z ∈ Subgroup.closure T := by
      rw [inv]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _ h₁ h₂)
    apply top_unique
    rw [← Core.generates hc,Subgroup.closure_le]
    intro t ht
    change (⟨t,ht⟩ : S).val ∈ Subgroup.closure T
    rcases all ⟨t,ht⟩ with e|e|e
    · rw [e]; exact ha
    · rw [e]; exact hb
    · rw [e,← Subgroup.zpowers_le,cz]
      exact Subgroup.zpowers_le.mpr h₃
  have conn := connected A gen
  have hxy : x*y*x*y*x*y=1 := by
    rw [inv,inv_pow,inv_eq_one] at cub
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using cub
  let K := kernelPair x y
  have comm := kernel_comm (pair.hex_normal hxy)
  by_cases inside : x ∈ K
  · have yi : y ∈ K := by simpa using K.mul_mem inside right_step
    have eq := pair.ambient conn K inside yi
    exact Core.path_of_comm hc vt (fun u v =>
      comm u (show u ∈ K by rw [eq];trivial) v (show v ∈ K by rw [eq];trivial))
  have normal : K.Normal := pair.kernel_normal conn
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have same : q x = q y := by
    have h : q (x*y⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have same' : q z = q x := by
    rw [inv,map_inv,map_mul,← same,← map_mul,cube_mul cx,map_inv,inv_inv]
  apply Core.path_of_transversal hc _ a comm
  apply cube_transversal hc cube K x inside
  intro s
  rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers]
  rcases all s with e|e|e
  · rw [e,ax]
  · rw [e,by',MonoidHom.map_zpowers,MonoidHom.map_zpowers,same]
  · rw [e,cz,MonoidHom.map_zpowers,MonoidHom.map_zpowers,same']


end
end Gillibert.General.Tri
end

section
/-! # Triangles that are not induced by a single point -/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Finite G]

theorem extra (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 3)
    (u v w : Vertex G S) (uv : (gGraph G S).Adj u v) (vw : (gGraph G S).Adj v w)
    (wu : (gGraph G S).Adj w u)
    (absent : ¬∃ x : G, point u.1 x = u ∧ point v.1 x = v ∧ point w.1 x = w) :
    ∃ (a b : Vertex G S) (p : (gGraph G S).Walk a b), p.IsHamiltonian := by
  obtain ⟨ab,x,xu,xv⟩ := (adj_iff_points _ _).mp uv
  obtain ⟨bc,y,yv,yw⟩ := (adj_iff_points _ _).mp vw
  obtain ⟨ca,z,zw,zu⟩ := (adj_iff_points _ _).mp wu
  have xz : x ≠ z := fun e => absent ⟨x,xu,xv,e.symm ▸ zw⟩
  have zy : z ≠ y := fun e => absent ⟨z,zu,e.symm ▸ yv,zw⟩
  have yx : y ≠ x := fun e => absent ⟨y,e.symm ▸ xu,yv,yw⟩
  have all : ∀ s : S, s = u.1 ∨ s = w.1 ∨ s = v.1 := by
    obtain ⟨t,_,_,h⟩ := third three u.1 w.1 ca.symm
    have eq := ((h v.1).resolve_left ab.symm).resolve_left bc
    rwa [eq]
  have cube (s : S) : (s : G)^3 = 1 := by rw [← ord s,pow_orderOf_eq_one]
  refine cube_relation hc vt cube u.1 w.1 v.1 ca.symm all (x*z⁻¹) (z*y⁻¹) (y*x⁻¹)
    ((pt_eq _ _ _).mp (zu.trans xu.symm)) ((pt_eq _ _ _).mp (yw.trans zw.symm))
    ((pt_eq _ _ _).mp (xv.trans yv.symm)) (fun e => xz (mul_inv_eq_one.mp e))
    (fun e => zy (mul_inv_eq_one.mp e)) (fun e => yx (mul_inv_eq_one.mp e)) ?_
  group


end
end Gillibert.General.Tri
end

section
/-! # Rectangles and permuting pairs of layers -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {x y : Vertex G S}

theorem rectangular (p : Permute a b) (hx : x.1 = a) (hy : y.1 = b)
    (adj : (gGraph G S).Adj x y) (u : Vertex G S) (hu : u ∈ nbr a y)
    (v : Vertex G S) (hv : v ∈ nbr b x) : (gGraph G S).Adj u v := by
  apply Core.square_of_permute (hu.1.trans hx.symm) (hy.trans hv.1.symm) _ hu.2.symm adj hv.2
  rw [hu.1,hy]
  exact p

theorem permute_of_rect (hx : x.1 = a) (hy : y.1 = b) (adj : (gGraph G S).Adj x y)
    (rect : ∀ u ∈ nbr a y, ∀ v ∈ nbr b x, (gGraph G S).Adj u v) : Permute a b := by
  obtain ⟨hne,t,ht,hv⟩ := (adj_iff_points _ _).mp adj
  rw [hx,hy] at hne
  rw [hx] at ht
  rw [hy] at hv
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  have incl (u : G) (hu : u ∈ A) (v : G) (h : v ∈ B) :
      u*v ∈ (B : Set G) * (A : Set G) := by
    have e : y = point b (v⁻¹*t) := by
      rw [← hv,pt_eq,mul_inv_cancel_right]
      exact B.inv_mem h
    have f : x = point a (u*t) := by rw [← ht,pt_eq,mul_inv_cancel_right]; exact hu
    have p := rect (point a (v⁻¹*t)) ⟨rfl,by rw [e]; exact adj_pt _ _ _ hne.symm⟩
      (point b (u*t)) ⟨rfl,by rw [f]; exact adj_pt _ _ _ hne⟩
    have k := ((Core.adj_product _ _ _ _).mp p).2
    rwa [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at k
  apply Set.Subset.antisymm
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    exact incl _ hu _ hv
  · rintro _ ⟨v,hv,u,hu,rfl⟩
    obtain ⟨v',hv',u',hu',e⟩ := incl _ (A.inv_mem hu) _ (B.inv_mem hv)
    exact ⟨u'⁻¹,A.inv_mem hu',v'⁻¹,B.inv_mem hv',by simpa only [mul_inv_rev,inv_inv] using congrArg Inv.inv e⟩

theorem neighbor_other (hx : x.1 ≠ b) : ∃ y, y ∈ nbr b x := by
  obtain ⟨t,ht⟩ := pt_covers x
  exact ⟨point b t,rfl,ht ▸ adj_pt _ _ _ hx⟩

theorem matching_nbr {x' : Vertex G S} (e : x.1 = x'.1)
    (same : nbr c x = nbr c y) : ∃ y', y'.1 = y.1 ∧ nbr c x' = nbr c y' := by
  obtain ⟨g,rfl⟩ := move_to _ _ e
  exact ⟨move g y,move_tag _ _,by rw [move_nbr,move_nbr,same]⟩

theorem Permute.transfer (p : Permute a b) (ne : c ≠ b)
    (hx : x.1 = a) (hy : y.1 = c) (same : nbr b x = nbr b y) : Permute c b := by
  obtain ⟨w,hw⟩ := neighbor_other (x := y) (b := b) (by rwa [hy])
  apply permute_of_rect hy hw.1 hw.2
  intro u hu v hv
  obtain ⟨z,hz,hz'⟩ := matching_nbr (hy.trans hu.1.symm) same.symm
  have hw' : w ∈ nbr b z := by rw [← hz']; exact ⟨hw.1,hu.2.symm⟩
  have hxw : w ∈ nbr b x := same.symm ▸ hw
  have sub : z ∈ nbr a w := ⟨hz.trans hx,hw'.2.symm⟩
  have h : v ∈ nbr b z := ⟨hv.1,rectangular p hx hw.1 hxw.2 z sub v (same.symm ▸ hv)⟩
  rw [← hz'] at h
  exact h.2

variable [Finite G] {r : ℕ}

theorem Frame.full (f : Frame a b c r) (t : S) (v : Vertex G S) (ne : v.1 ≠ t)
    {D : Set (Vertex G S)} (size : D.ncard = r) (incl : D ⊆ nbr t v) : nbr t v = D := by
  have := finite_vertex (S := S)
  exact (Set.eq_of_subset_of_ncard_le incl (by rw [size,f.size t v ne])).symm

theorem Frame.other (f : Frame a b c r) (p : Permute a b) (hx : x.1 = a) (hy : y.1 = b)
    (adj : (gGraph G S).Adj x y) (same : nbr c x = nbr c y) : Permute c a := by
  obtain ⟨_,u,ux,uy⟩ := (adj_iff_points _ _).mp adj
  rw [hx] at ux
  rw [hy] at uy
  have eq (z : G) : nbr c (point a z) = nbr c (point b z) := by
    have h : nbr c (move (u⁻¹*z) x) = nbr c (move (u⁻¹*z) y) := by
      rw [move_nbr,move_nbr,same]
    rwa [← ux,← uy,move_point,move_point,mul_inv_cancel_left] at h
  obtain ⟨w,hw⟩ := neighbor_other (x := y) (b := c) (by rw [hy];exact f.bc)
  apply p.symm.transfer f.ac.symm hy hw.1
  apply Eq.symm
  apply f.full a w (by rw [hw.1];exact f.ac.symm) (f.size a y (by rw [hy];exact f.ab.symm))
  intro z hz
  obtain ⟨_,t,hz',hy'⟩ := (adj_iff_points z y).mp hz.2.symm
  rw [hz.1] at hz'
  rw [hy] at hy'
  have h := eq t
  rw [hz',hy'] at h
  exact ⟨hz.1, (show w ∈ nbr c z by rwa [h]).2.symm⟩

end
end Gillibert.General.Tri
end

section
/-! # The shape of a translated complete bipartite graph

Place a vertex of the third layer on the left of the rectangle supplied
by the first two layers. Unless another pair permutes, the left side must
be monochromatic and the right side must use both remaining colors. -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}

def Rectangle (L R : Set (Vertex G S)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ R, (gGraph G S).Adj x y

theorem Frame.block (f : Frame a b c r) (p : Permute a b)
    (vt : IsVertexTransitive (gGraph G S)) :
    ∃ L R : Set (Vertex G S), point c 1 ∈ L ∧ L.ncard = r ∧ R.ncard = r ∧ R.Nonempty ∧
      Rectangle L R := by
  let x := point a 1
  let y := point b 1
  have adj : (gGraph G S).Adj x y := adj_pt _ _ _ f.ab
  obtain ⟨g,hg⟩ := vt x (point c 1)
  refine ⟨g '' (nbr a y),g '' (nbr b x),⟨x,⟨rfl,adj.symm⟩,hg⟩,?_,?_,
    ⟨g y,y,⟨rfl,adj⟩,rfl⟩,?_⟩
  · rw [g.injective.injOn.ncard_image,f.size _ y f.ab.symm]
  · rw [g.injective.injOn.ncard_image,f.size _ x f.ab]
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    exact g.map_adj_iff.mpr (rectangular p rfl rfl adj v hv w hw)

variable [Finite G]

theorem Frame.mono {L R : Set (Vertex G S)} (f : Frame a b c r) {s t : S}
    (l : L.ncard = r) (k : R.ncard = r) (left : ∀ x ∈ L, x.1 = s) (right : ∀ y ∈ R, y.1 = t)
    (ne : L.Nonempty) (ne' : R.Nonempty) (rect : Rectangle L R) : Permute s t := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := ne'
  have adj := rect _ hx _ hy
  apply permute_of_rect (left _ hx) (right _ hy) adj
  have hl := f.full s y (by rw [← left _ hx]; exact adj.1.symm) l
    fun u hu => ⟨left _ hu,(rect _ hu _ hy).symm⟩
  have hr := f.full t x (by rw [← right _ hy]; exact adj.1) k
    fun v hv => ⟨right _ hv,rect _ hx _ hv⟩
  rwa [hl,hr]

theorem Frame.mixed (f : Frame a b c r) (p : Permute a b)
    (vt : IsVertexTransitive (gGraph G S)) (ca : ¬Permute c a) (cb : ¬Permute c b) :
    ∃ R : Set (Vertex G S), R.ncard = r ∧ (∃ x ∈ R, x.1 = a) ∧ (∃ y ∈ R, y.1 = b) ∧
      (∀ x ∈ R, x.1 ≠ c) ∧ ∀ x ∈ R, ∀ y ∈ R, nbr c x = nbr c y := by
  obtain ⟨L,R,hc,l,k,ne,rect⟩ := f.block p vt
  have no (x : Vertex G S) (hx : x ∈ R) : x.1 ≠ c := (rect _ hc _ hx).1.symm
  have two (x : Vertex G S) (hx : x ∈ R) : x.1 = a ∨ x.1 = b := by
    rcases f.all x.1 with h|h|h
    · exact .inl h
    · exact .inr h
    exact (no _ hx h).elim
  have all' {t : S} (tag : ∀ v ∈ R, v.1 = t) (u : Vertex G S) (hu : u ∈ L) :
      nbr t u = R := by
    obtain ⟨v,hv⟩ := ne
    exact f.full _ _ (by rw [← tag _ hv];exact (rect _ hu _ hv).1) k
      fun w hw => ⟨tag _ hw,rect _ hu _ hw⟩
  have left (u : Vertex G S) (hu : u ∈ L) : u.1 = c := by
    rcases f.all u.1 with h|h|h
    · have tag : ∀ v ∈ R, v.1 = b :=
        fun v hv => (two _ hv).resolve_left (fun e => (rect _ hu _ hv).1 (h.trans e.symm))
      exact (cb (p.transfer f.bc.symm h (y := point c 1) rfl
        ((all' tag _ hu).trans (all' tag _ hc).symm))).elim
    · have tag : ∀ v ∈ R, v.1 = a :=
        fun v hv => (two _ hv).resolve_right (fun e => (rect _ hu _ hv).1 (h.trans e.symm))
      exact (ca (p.symm.transfer f.ac.symm h (y := point c 1) rfl
        ((all' tag _ hu).trans (all' tag _ hc).symm))).elim
    · exact h
  have fixed (v : Vertex G S) (hv : v ∈ R) : nbr c v = L :=
    f.full _ _ (no _ hv) l fun u hu => ⟨left _ hu,(rect _ hu _ hv).symm⟩
  refine ⟨R,k,?_,?_,no,fun x hx y hy => (fixed _ hx).trans (fixed _ hy).symm⟩
  · by_contra! h
    exact cb (f.mono l k left (fun v hv => (two _ hv).resolve_left (h _ hv)) ⟨_,hc⟩ ne rect)
  · by_contra! h
    exact ca (f.mono l k left (fun v hv => (two _ hv).resolve_right (h _ hv)) ⟨_,hc⟩ ne rect)


end
end Gillibert.General.Tri
end

section
/-! # Matching two layers within classes with equal neighborhoods

A single pair with equal third neighborhoods gives a matching of the
two layers within those classes, by applying Hall's theorem to their
simultaneous translates. -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
open Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}

structure Tour (a b c : S) (p : Equiv.Perm (Vertex G S)) : Prop where
  first : ∀ x : Vertex G S, x.1 = a → (p x).1 = c
  second : ∀ x : Vertex G S, x.1 = c → (p x).1 = b
  third : ∀ x : Vertex G S, x.1 = b → (p x).1 = a
  adj : ∀ x, (gGraph G S).Adj x (p x)
  same : ∀ x : Vertex G S, x.1 = a → nbr c x = nbr c (p (p x))

variable [Finite G]

theorem match_layers (vt : IsVertexTransitive (gGraph G S))
    {x y : Vertex G S} (ha : x.1 = a) (hb : y.1 = b) (same : nbr c x = nbr c y) :
    ∃ J : Vertex G S → Vertex G S, Set.InjOn J {u | u.1 = a} ∧
      ∀ u : Vertex G S, u.1 = a → (J u).1 = b ∧ nbr c u = nbr c (J u) := by
  obtain ⟨m,hm⟩ := pt_covers x
  obtain ⟨n,hn⟩ := pt_covers y
  rw [ha] at hm
  rw [hb] at hn
  let k := n*m⁻¹
  have shift (z : G) : nbr c (point a z) = nbr c (point b (k*z)) := by
    have h : nbr c (move (m⁻¹*z) x) = nbr c (move (m⁻¹*z) y) := by
      rw [move_nbr,move_nbr,same]
    rwa [← hm,← hn,move_point,move_point,mul_inv_cancel_left,← mul_assoc] at h
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (b:G))
  let R (i : Cycles (a:G)) (j : Cycles (b:G)) := nbr c ⟨a,i⟩ = nbr c ⟨b,j⟩
  have hall : ∃ e, Function.Injective e ∧ ∀ i, R i (e i) := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
    intro D
    apply Nat.le_of_mul_le_mul_right _ (orderOf_pos (a : G))
    rw [← Core.count_layer a D,equal_orders vt a b,← Core.count_layer b]
    apply card_le_card_of_injOn (k * ·) _ (mul_right_injective k).injOn
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,Quotient.mk _ z,(mem_filter.mp hz).2,shift z⟩⟩
  obtain ⟨e,inj,he⟩ := hall
  let i (u : Vertex G S) : Cycles (a : G) := Quotient.mk _ (pt_covers u).choose
  have eq (u : Vertex G S) (h : u.1 = a) : (⟨a,i u⟩ : Vertex G S) = u := by
    have h' := (pt_covers u).choose_spec
    exact (congrArg (fun t : S => point t (pt_covers u).choose) h.symm).trans h'
  refine ⟨fun u => ⟨b,e (i u)⟩,?_,?_⟩
  · intro u hu v hv h
    have h' := inj (sigma_mk_injective (β := fun s : S => Cycles (s : G)) h)
    exact (eq _ hu).symm.trans ((congrArg (fun j => (⟨a,j⟩ : Vertex G S)) h').trans (eq _ hv))
  · intro u hu
    exact ⟨rfl,(congrArg (nbr c) (eq u hu).symm).trans (he (i u))⟩

theorem Frame.tour (f : Frame a b c r) (vt : IsVertexTransitive (gGraph G S))
    {x y : Vertex G S} (ha : x.1 = a) (hb : y.1 = b) (same : nbr c x = nbr c y) :
    ∃ p, Tour a b c p := by
  have := finite_vertex (S := S)
  obtain ⟨J,inj,hJ⟩ := match_layers vt ha hb same
  let σ := Equiv.swap a c * Equiv.swap c b
  have aa : σ a = c := by simp [σ,Equiv.swap_apply_def,f.ac,f.ab]
  have cc : σ c = b := by simp [σ,Equiv.swap_apply_def,f.ab.symm,f.bc]
  have bb : σ b = a := by simp [σ]
  have ne (s : S) : σ s ≠ s := by
    rcases f.all s with rfl|rfl|rfl
    · rw [aa]; exact f.ac.symm
    · rw [bb]; exact f.ab
    · rw [cc]; exact f.bc
  obtain ⟨g,hg⟩ := Core.layer_permutation σ (fun s => equal_orders vt _ _) ne
  have pre (v : Vertex G S) (h : v.1 = c) : (g.symm v).1 = a :=
    σ.injective (by rw [← (hg (g.symm v)).1,g.apply_symm_apply,h,aa])
  let p := fun u : Vertex G S => if u.1 = c then J (g.symm u) else g u
  have tag (u : Vertex G S) : (p u).1 = σ u.1 := by
    by_cases h : u.1 = c
    · rw [show p u = J (g.symm u) from if_pos h,(hJ _ (pre u h)).1,h,cc]
    · rw [show p u = g u from if_neg h,(hg _).1]
  have pinj : Function.Injective p := by
    intro u v eq
    have same := σ.injective ((tag u).symm.trans ((congrArg Sigma.fst eq).trans (tag v)))
    by_cases h : v.1 = c
    · rw [show p u = J (g.symm u) from if_pos (same.trans h),
        show p v = J (g.symm v) from if_pos h] at eq
      exact g.symm.injective (inj (pre _ (same.trans h)) (pre v h) eq)
    · rw [show p u = g u from if_neg (fun e => h (same.symm.trans e)),
        show p v = g v from if_neg h] at eq
      exact g.injective eq
  refine ⟨Equiv.ofBijective p ⟨pinj,Finite.surjective_of_injective pinj⟩,
    fun u hu => (tag u).trans (by rw [hu,aa]),
    fun u hu => (tag u).trans (by rw [hu,cc]),
    fun u hu => (tag u).trans (by rw [hu,bb]),?_,?_⟩
  · intro u
    change (gGraph G S).Adj u (p u)
    by_cases h : u.1 = c
    · have h' : u ∈ nbr c (g.symm u) := ⟨h,by simpa using (hg (g.symm u)).2⟩
      rw [(hJ _ (pre _ h)).2] at h'
      rw [show p u = J (g.symm u) from if_pos h]
      exact h'.2.symm
    · rw [show p u = g u from if_neg h]
      exact (hg u).2
  · intro u h
    change nbr c u = nbr c (p (p u))
    have tag' : (g u).1 = c := (hg u).1.trans (by rw [h,aa])
    rw [show p u = g u from if_neg (by rw [h];exact f.ac),
      show p (g u) = J (g.symm (g u)) from if_pos tag',g.symm_apply_apply]
    exact (hJ _ h).2


end
end Gillibert.General.Tri
end

section
/-! # The mixed classes cover each third-layer neighborhood -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}

def Split (a b c : S) : Prop :=
  ∀ (z : G) (v : Vertex G S), (gGraph G S).Adj (point c z) v →
    nbr c v = nbr c (point a z) ∨ nbr c v = nbr c (point b z)

variable [Finite G]

theorem Frame.classes (f : Frame a b c r) (p : Permute a b)
    (vt : IsVertexTransitive (gGraph G S)) (ca : ¬Permute c a) (cb : ¬Permute c b) :
    Split a b c ∧ ∃ q, Tour a b c q := by
  have := finite_vertex (S := S)
  obtain ⟨R,k,⟨x,hx,tx⟩,⟨y,hy,ty⟩,_,eq⟩ := f.mixed p vt ca cb
  refine ⟨?_,f.tour vt tx ty (eq _ hx _ hy)⟩
  intro z v hv
  let N := (gGraph G S).neighborSet (point c z)
  have construct (t : S) (ne : t ≠ c) (u : Vertex G S) (hu : u ∈ R) (tu : u.1 = t) :
      ∃ D : Set (Vertex G S), D ⊆ N ∧ D.ncard = r ∧ ∀ w ∈ D, nbr c w = nbr c (point t z) := by
    obtain ⟨g,hg⟩ := move_to u (point t z) tu
    have same (w : Vertex G S) (hw : w ∈ move g '' R) : nbr c w = nbr c (point t z) := by
      obtain ⟨s,hs,rfl⟩ := hw
      rw [← hg,move_nbr,move_nbr,eq _ hs _ hu]
    refine ⟨move g '' R,?_,(move g).injective.injOn.ncard_image.trans k,same⟩
    intro w hw
    have h : point c z ∈ nbr c w := by rw [same _ hw]; exact ⟨rfl,adj_pt _ _ _ ne⟩
    exact h.2.symm
  obtain ⟨D,d,dk,hd⟩ := construct _ f.ac x hx tx
  obtain ⟨E,e,ek,he⟩ := construct _ f.bc y hy ty
  have dis : Disjoint D E := Set.disjoint_left.mpr fun w hw hw' =>
    ca (f.other p rfl rfl (adj_pt a b z f.ab) ((hd _ hw).symm.trans (he _ hw')))
  have all : D ∪ E = N := by
    apply Set.eq_of_subset_of_ncard_le (Set.union_subset d e)
    rw [Set.ncard_union_eq dis,dk,ek]
    exact (f.degree (point c z) rfl).le
  have h : v ∈ D ∪ E := all.symm ▸ (show v ∈ N from hv)
  exact h.imp (hd v) (he v)


end
end Gillibert.General.Tri
end

section
/-! # The mixed classes give interchangeable departures -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S} {r : ℕ}
    {q : Equiv.Perm (Vertex G S)}

theorem Tour.back (t : Tour a b c q) (f : Frame a b c r) (u : Vertex G S) :
    (u.1 = a → (q.symm u).1 = b) ∧ (u.1 = b → (q.symm u).1 = c) ∧
    (u.1 = c → (q.symm u).1 = a) := by
  obtain ⟨v,rfl⟩ := q.surjective u
  rw [q.symm_apply_apply]
  rcases f.all v.1 with h|h|h
  · simp [t.first _ h,h,f.ac.symm,f.bc.symm]
  · simp [t.third _ h,h,f.ab,f.ac]
  · simp [t.second _ h,h,f.ab.symm,f.bc]

def code (a b c : S) (q : Equiv.Perm (Vertex G S)) (u : Vertex G S) :=
  (u.1, if u.1 = c then nbr c (q u) else if u.1 = b then nbr a u else nbr c u)

theorem Tour.edge (t : Tour a b c q) (f : Frame a b c r)
    (u v : Vertex G S) (same : code a b c q u = code a b c q v) :
    (gGraph G S).Adj u (q v) := by
  have tag : u.1 = v.1 := congrArg Prod.fst same
  rcases f.all v.1 with h|h|h
  · have eq : nbr c u = nbr c v := by
      simpa [code,tag,h,f.ac,f.ab] using same
    have mem : q v ∈ nbr c u := by rw [eq]; exact ⟨t.first _ h,t.adj _⟩
    exact mem.2
  · have eq : nbr a u = nbr a v := by
      simpa [code,tag,h,f.bc] using same
    have mem : q v ∈ nbr a u := by rw [eq]; exact ⟨t.third _ h,t.adj _⟩
    exact mem.2
  · have eq : nbr c (q u) = nbr c (q v) := by
      simpa [code,tag,h] using same
    have mem : u ∈ nbr c (q v) := by rw [← eq]; exact ⟨tag.trans h,(t.adj _).symm⟩
    exact mem.2.symm

theorem Tour.uniform (t : Tour a b c q) (f : Frame a b c r) (P : Vertex G S → Prop)
    (step : ∀ u, P u ↔ P (q u))
    (same : ∀ u v, code a b c q u = code a b c q v → (P u ↔ P v))
    (x y : Vertex G S) (hx : x.1 ≠ c) (hy : y.1 ≠ c)
    (equiv : nbr c x = nbr c y) : P x ↔ P y := by
  have reduce (u : Vertex G S) (hu : u.1 ≠ c) :
      ∃ v, code a b c q v = (a,nbr c u) ∧ (P u ↔ P v) := by
    rcases f.all u.1 with h|h|h
    · exact ⟨u,by simp [code,h,f.ac,f.ab],Iff.rfl⟩
    · let v := q.symm (q.symm u)
      have tv := (t.back f u).2.1 h
      have tag : v.1 = a := (t.back f _).2.2 tv
      have eq : q (q v) = u := by simp [v]
      have ne := t.same v tag
      rw [eq] at ne
      refine ⟨v,by simp [code,tag,f.ac,f.ab,ne],?_⟩
      exact ((step _).trans ((step (q v)).trans (by rw [eq]))).symm
    · exact (hu h).elim
  obtain ⟨s,hs,us⟩ := reduce _ hx
  obtain ⟨v,hv,yv⟩ := reduce _ hy
  exact us.trans ((same _ _ (by rw [hs,hv,equiv])).trans yv.symm)

theorem Tour.pair (t : Tour a b c q) (f : Frame a b c r) (p : Permute a b)
    (P : Vertex G S → Prop) (step : ∀ u, P u ↔ P (q u))
    (same : ∀ u v, code a b c q u = code a b c q v → (P u ↔ P v))
    (z : G) : P (point a z) ↔ P (point b z) := by
  let x := point a z
  let y := point b z
  let v := q.symm x
  have h : v.1 = b := (t.back f x).1 rfl
  have eq : q v = x := q.apply_symm_apply x
  have e : (gGraph G S).Adj v x := eq ▸ t.adj v
  have d : (gGraph G S).Adj y x := adj_pt _ _ _ f.ab.symm
  have sub (j k : Vertex G S) (hj : j.1 = b) (hk : k.1 = b)
      (jx : (gGraph G S).Adj j x) (kx : (gGraph G S).Adj k x) : nbr a j ⊆ nbr a k := by
    intro w hw
    exact ⟨hw.1,rectangular p.symm hj rfl jx k ⟨hk,kx.symm⟩ w hw⟩
  have cov : nbr a v = nbr a y :=
    Set.Subset.antisymm (sub _ _ h rfl e d) (sub _ _ rfl h d e)
  have he : code a b c q v = code a b c q y := by
    have hy : y.1 = b := rfl
    simp [code,h,hy,f.bc,cov]
  exact ((step v).trans (by rw [eq])).symm.trans (same _ _ he)

theorem Tour.path [Finite G] (t : Tour a b c q) (f : Frame a b c r) (p : Permute a b)
    (split : Split a b c) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  apply Core.switch_path q (code a b c q) (t.edge f)
  intro P step same
  refine Core.at_witness P ?_ hc
  intro z s u
  have ab := t.pair f p P step same z
  have ca : P (point c z) ↔ P (point a z) := by
    have tag : (q (point c z)).1 ≠ c := by rw [t.second _ rfl]; exact f.bc
    apply (step _).trans
    rcases split z _ (t.adj _) with h|h
    · exact t.uniform f P step same _ _ tag f.ac h
    · exact (t.uniform f P step same _ _ tag f.bc h).trans ab.symm
  have each (s : S) : P (point s z) ↔ P (point a z) := by
    rcases f.all s with h|h|h
    · rw [h]
    · rw [h]; exact ab.symm
    · rw [h]; exact ca
  exact (each _).trans (each _).symm


end
end Gillibert.General.Tri
end

section
/-! # One permuting pair suffices for three tags -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Finite G] {a b c : S} {r : ℕ}

theorem two_perm (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : Permute a b) (q : Permute a c) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  have : Nontrivial S := ⟨a,b,ab⟩
  obtain ⟨d,_,_,all⟩ := third three a b ab
  have e := ((all c).resolve_left ac.symm).resolve_left bc.symm
  subst d
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  apply Core.path_of_schedule hc vt σ cyc (σ a)
  intro s hs
  have out : s = a ∨ σ s = a := by
    by_cases h : s = a
    · exact .inl h
    have d := σ.injective.ne h
    have t := all s
    have u := all (σ s)
    have v := all (σ a)
    have := ne a
    have := ne s
    grind
  have both (t : S) (nt : t ≠ a) : Permute a t := by
    rcases (all t).resolve_left nt with h|h
    · rw [h]; exact p
    · rw [h]; exact q
  rcases out with h|h
  · subst s; exact both _ (ne _)
  · rw [h]
    exact (both _ (fun e => ne s (h.trans e.symm))).symm

theorem one_perm (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (a b : S) (ab : a ≠ b)
    (p : (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
      (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  obtain ⟨c,r,f⟩ := frame vt three a b ab
  change Permute a b at p
  by_cases ca : Permute c a
  · exact two_perm hc vt three ab f.ac f.bc p ca.symm
  by_cases cb : Permute c b
  · exact two_perm hc vt three ab.symm f.bc f.ac p.symm cb.symm
  obtain ⟨split,q,t⟩ := f.classes p vt ca cb
  exact t.path f p split hc


end
end Gillibert.General.Tri
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro G grp fin S r hc vt ord arg
  rcases arg with ⟨k,x,hx⟩ | ⟨three,h⟩
  · exact Thin.doubled hc vt k x hx
  rcases h with ⟨a,b,ab,perm⟩|⟨rfl,u,v,w,uv,vw,wu,absent⟩
  · exact General.Tri.one_perm hc vt three a b ab perm
  · apply General.Tri.extra hc vt three ord u v w uv vw wu
    rintro ⟨x,xu,xv,xw⟩
    exact absent ⟨x,(Core.pt_rep_iff u x).mp xu,
      (Core.pt_rep_iff v x).mp xv,(Core.pt_rep_iff w x).mp xw⟩
end
