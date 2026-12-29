import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- Iterative rounding adapted from Király, Lau and Singh, Degree Bounded Matroids and Submodular Flows.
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
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1.H2 := by
  intro G grp fin S hc vt k
  by_cases inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))
  · by_cases sep : ∀ x, {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard < 3
    · exact .inr ⟨inj,sep,fun three => General.Tri.reduced hc vt three inj⟩
    push Not at sep
    obtain ⟨x,hx⟩ := sep
    exact .inl (General.false_twins hc vt k x hx)
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨s,t,eq,neq⟩ := inj
  exact .inl (Clique.repeated_tags hc vt s t neq eq)
end
