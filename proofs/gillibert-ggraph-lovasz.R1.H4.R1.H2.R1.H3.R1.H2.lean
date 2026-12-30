import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1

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
      (fun {_ _} h => adj_point _ _ _ h)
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
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {K : Subgroup G}

theorem even_transversal (hc : (gGraph G S).Connected)
    (ord : ∀ t : S, orderOf (t : G) = 2)
    (inside : ∀ s t : S, (s:G) * t ∈ K) (proper : K ≠ ⊤) :
    Core.Transversal S K := by
  have out (t : S) : (t:G) ∉ K := by
    intro ht
    refine proper (top_unique ((Core.generates hc).ge.trans ((Subgroup.closure_le _).mpr ?_)))
    intro x hx
    exact (K.mul_mem_cancel_right ht).mp (inside ⟨x,hx⟩ t)
  constructor
  · intro s x
    let U := {z | z ∈ K ∨ ∀ t : S, (t:G) * z ∈ K}
    have keep (t : S) (h : G) (hh : h ∈ Subgroup.zpowers (t:G)) (y : G) (hy : y ∈ U) :
        h*y ∈ U := by
      have z := (pt_eq t y (h*y)).mpr (by rwa [mul_inv_cancel_right])
      rcases point_pair t (ord t) y (h*y) z with eq|eq
      · rwa [eq]
      rw [eq]
      rcases hy with hy|hy
      · exact Or.inr (fun u => by rw [← mul_assoc];exact K.mul_mem (inside u t) hy)
      · exact Or.inl (hy t)
    rcases Core.mem_of_connected hc U (.inl K.one_mem) keep x with hx|hx
    · exact ⟨x,hx,rfl⟩
    · exact ⟨_,hx s,(point_step s x).symm⟩
  · intro s x y hx hy e
    rcases point_pair s (ord s) x y e with rfl|rfl
    · rfl
    · exact (out s ((K.mul_mem_cancel_right hx).mp hy)).elim

def rotations (a b c : G) := Subgroup.zpowers (a*b) ⊔ Subgroup.zpowers (a*c)

/-- For three involutions, the even subgroup is generated by two products.
If this subgroup is nilpotent, a directed path in it suffices. -/
theorem nilpotent_rotations (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ t : S, orderOf (t : G) = 2)
    (nilp : Group.IsNilpotent (rotations (a:G) b c)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let K := rotations (a:G) b c
  by_cases top : K = ⊤
  · have : Group.IsNilpotent G := Group.isNilpotent_top.mp (top ▸ (show Group.IsNilpotent K from nilp))
    exact nilpotent_involutions hc ord
  have sq (s : S) : (s:G) * s = 1 := by rw [← pow_two,← ord s,pow_orderOf_eq_one]
  have inv (s : S) : (s:G)⁻¹ = s := inv_eq_of_mul_eq_one_left (sq s)
  have incl (s : S) : (a:G) * s ∈ K := by
    rcases all s with rfl|rfl|rfl
    · rw [sq];exact K.one_mem
    · exact (show Subgroup.zpowers ((a:G)*s) ≤ K from le_sup_left) (Subgroup.mem_zpowers _)
    · exact (show Subgroup.zpowers ((a:G)*s) ≤ K from le_sup_right) (Subgroup.mem_zpowers _)
  have inside (s t : S) : (s:G) * t ∈ K := by
    simpa [mul_assoc,inv s] using K.mul_mem (K.inv_mem (incl s)) (incl t)
  have tr := even_transversal hc ord inside top
  have : Nontrivial S := ⟨a,b,ab⟩
  have step (s : S) (ne : a ≠ s) : (a:G)*s ∈ Core.moves a K :=
    ⟨incl s,s,ne,a,Subgroup.mem_zpowers _,s,Subgroup.mem_zpowers _,rfl⟩
  obtain ⟨l,nd,ch,mem⟩ := Two.two_nilpotent_subgroup (K := K) rfl (step b ab) (step c ac)
  exact Core.lift_blocks a tr l nd (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem


end
end Gillibert.Clique
end

section
open Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro G grp fin S hc ord h
  rcases h with nilp|⟨a,b,c,ab,ac,all,rot⟩|⟨l,nd,ch,span⟩
  · exact Clique.nilpotent_involutions hc ord
  · exact Clique.nilpotent_rotations hc a b c ab ac all ord rot
  obtain ⟨s,_⟩ := hc.nonempty.some
  exact Clique.path_of_involution_lists S Set.Subset.rfl (fun x hx => ord ⟨x,hx⟩)
    ⟨l,nd,ch,fun x => iff_of_true (span x) (Set.mem_univ _)⟩ ⟨s,s.2⟩
end
