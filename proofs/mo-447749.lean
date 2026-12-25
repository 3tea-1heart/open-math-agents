import OMAStatements.S_mo_447749

-- Problem: Universe V = Ultimate L inside set theoretic multiverse
-- Upstream: formal-conjectures statements/mo-447749.lean:0 (declaration OMA.S_mo_447749.main)
-- Credit: @SirMacke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P447749

open FirstOrder FirstOrder.Language Cardinal OMA.S_mo_447749

universe u w

/-- Membership as a relation symbol. -/
def memR : LSet.Relations 2 := MemRel.mem

theorem vec_comp {M : Type u} {N : Type w} (f : M → N) (x y : M) :
    f ∘ ![x, y] = ![f x, f y] := by
  funext i; fin_cases i <;> rfl

theorem mem_equiv {M : Type u} {N : Type w} [LSet.Structure M] [LSet.Structure N]
    (f : M ≃[LSet] N) (x y : M) : Mem (f x) (f y) ↔ Mem x y := by
  have h := f.map_rel (MemRel.mem : LSet.Relations 2) ![x, y]
  rw [vec_comp] at h
  exact h

/-- `x` is the `n`-th Zermelo numeral. -/
def IsNum {M : Type u} [LSet.Structure M] : ℕ → M → Prop
  | 0, x => ∀ u, ¬ Mem u x
  | n + 1, x => ∃ y, IsNum n y ∧ ∀ u, Mem u x ↔ u = y

def Ext (M : Type u) [LSet.Structure M] : Prop := ∀ x y : M, (∀ z, Mem z x ↔ Mem z y) → x = y

theorem isNum_unique {M : Type u} [LSet.Structure M] (hM : Ext M) :
    ∀ (n : ℕ) (x y : M), IsNum n x → IsNum n y → x = y
  | 0, x, y, hx, hy => hM x y fun z => ⟨fun h => (hx z h).elim, fun h => (hy z h).elim⟩
  | n + 1, x, y, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩ => by
      have := isNum_unique hM n a b ha hb
      subst this
      exact hM x y fun z => (hx z).trans (hy z).symm

theorem isNum_inj {M : Type u} [LSet.Structure M] :
    ∀ (m n : ℕ) (x : M), IsNum m x → IsNum n x → m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h, ⟨b, _, hb⟩ => (h b ((hb b).2 rfl)).elim
  | _ + 1, 0, _, ⟨b, _, hb⟩, h => (h b ((hb b).2 rfl)).elim
  | m + 1, n + 1, x, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩ => by
      have : a = b := (hy a).1 ((hx a).2 rfl)
      subst this
      rw [isNum_inj m n a ha hb]

theorem isNum_equiv {M : Type u} {N : Type w} [LSet.Structure M] [LSet.Structure N]
    (f : M ≃[LSet] N) : ∀ (n : ℕ) (x : M), IsNum n x → IsNum n (f x)
  | 0, x, h => fun v hv => h (f.symm v) (by
      rw [← mem_equiv f]; simpa using hv)
  | n + 1, x, ⟨y, hy, hx⟩ => ⟨f y, isNum_equiv f n y hy, fun v => by
      have h1 := mem_equiv f (f.symm v) x
      rw [f.apply_symm_apply] at h1
      rw [h1, hx]
      constructor
      · rintro h; rw [← h, f.apply_symm_apply]
      · rintro h; rw [h, f.symm_apply_apply]⟩

/-- A sequence of numerals. -/
def Nums {M : Type u} [LSet.Structure M] (z : ℕ → M) : Prop :=
  (∀ u, ¬ Mem u (z 0)) ∧ ∀ n u, Mem u (z (n + 1)) ↔ u = z n

theorem Nums.isNum {M : Type u} [LSet.Structure M] {z : ℕ → M} (hz : Nums z) :
    ∀ n, IsNum n (z n)
  | 0 => hz.1
  | n + 1 => ⟨z n, hz.isNum n, hz.2 n⟩

theorem Nums.inj {M : Type u} [LSet.Structure M] {z : ℕ → M} (hz : Nums z) :
    Function.Injective z := fun m n h =>
  isNum_inj m n (z m) (hz.isNum m) (h ▸ hz.isNum n)

theorem exists_nums {M : Type u} [LSet.Structure M] (hM : Basic M) : ∃ z : ℕ → M, Nums z := by
  obtain ⟨_, ⟨e, he⟩, h⟩ := hM
  choose f hf using h
  refine ⟨fun n => (f e)^[n] e, he, fun n v => ?_⟩
  change Mem v ((f e)^[n + 1] e) ↔ v = (f e)^[n] e
  rw [Function.iterate_succ_apply', hf]
  exact ⟨fun h => h.resolve_left (he v), Or.inr⟩

theorem exists_finset {M : Type u} [LSet.Structure M] (hM : Basic M) (s : Finset M) :
    ∃ a : M, ∀ v, Mem v a ↔ v ∈ s := by
  classical
  obtain ⟨_, ⟨e, he⟩, h⟩ := hM
  induction s using Finset.induction_on with
  | empty => exact ⟨e, fun v => by simp [he v]⟩
  | insert b s _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨c, hc⟩ := h a b
    exact ⟨c, fun v => by rw [hc, ha, Finset.mem_insert, or_comm]⟩

section ultra

variable (V : Type u) [LSet.Structure V] [Nonempty V]

abbrev W : Type u := (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ => V)

variable {V}

noncomputable def cls (f : ℕ → V) : W V := (f : (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ => V))

theorem cls_surj (x : W V) : ∃ f, cls f = x := Quotient.exists_rep x

theorem cls_eq (f g : ℕ → V) :
    cls f = cls g ↔ ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), f k = g k := Quotient.eq''

theorem mem_cls (f g : ℕ → V) :
    Mem (cls f) (cls g) ↔ ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), Mem (f k) (g k) := by
  have h := Ultraproduct.realize_formula_cast (M := fun _ : ℕ => V) (u := Filter.hyperfilter ℕ)
    (memR.formula₂ (Term.var 0) (Term.var 1) : LSet.Formula (Fin 2))
    ![f, g]
  simp only [Formula.realize_rel₂, Term.realize_var] at h
  exact h

theorem ev_of_ge {p : ℕ → Prop} (n : ℕ) (h : ∀ k, n ≤ k → p k) :
    ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), p k :=
  Nat.hyperfilter_le_atTop (Filter.eventually_atTop.2 ⟨n, h⟩)

theorem ultra (hV : Basic V) : ∃ z : ℕ → W V, Nums z ∧ (∃ s : ℕ → W V, ∀ n, Mem (s (n + 1)) (s n)) ∧
    ∃ a : Set ℕ → W V, ∀ A n, Mem (z n) (a A) ↔ n ∈ A := by
  classical
  obtain ⟨z, hz⟩ := exists_nums hV
  choose F hF using exists_finset hV
  refine ⟨fun n => cls fun _ => z n, ⟨fun v => ?_, fun n v => ?_⟩, ⟨fun n => cls fun k => z (k - n), fun n => ?_⟩,
    fun A => cls fun k => F (((Finset.range k).filter (· ∈ A)).image z), fun A n => ?_⟩
  · obtain ⟨f, rfl⟩ := cls_surj v
    rw [mem_cls]
    intro h
    obtain ⟨k, hk⟩ := h.exists
    exact hz.1 _ hk
  · obtain ⟨f, rfl⟩ := cls_surj v
    rw [mem_cls, cls_eq]
    simp only [hz.2]
  · rw [mem_cls]
    refine ev_of_ge (n + 1) fun k hk => ?_
    have : k - n = (k - (n + 1)) + 1 := by omega
    rw [this, hz.2]
  · rw [mem_cls]
    have key : ∀ k, n + 1 ≤ k → (Mem (z n) (F (((Finset.range k).filter (· ∈ A)).image z)) ↔ n ∈ A) := by
      intro k hk
      rw [hF, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, h⟩
        rw [← hz.inj h]
        exact (Finset.mem_filter.1 hi).2
      · intro h
        exact ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩, rfl⟩
    constructor
    · intro h
      obtain ⟨k, hk, hk'⟩ := (h.and (ev_of_ge (n + 1) key)).exists
      exact hk'.1 hk
    · intro h
      exact ev_of_ge (n + 1) fun k hk => (key k hk).2 h

theorem ultra_equiv : W V ≅[LSet] V := by
  rw [elementarilyEquivalent_iff]
  intro φ
  exact (Ultraproduct.sentence_realize (M := fun _ : ℕ => V) (u := Filter.hyperfilter ℕ) φ).trans
    Filter.eventually_const

end ultra

/-- Extensionality as a sentence. -/
def extS : LSet.Sentence :=
  ∀' ∀' ((∀' ((memR.boundedFormula₂ (&2) (&0)) ⇔
    (memR.boundedFormula₂ (&2) (&1)))) ⟹ ((&0) =' (&1)))

theorem realize_extS (M : Type u) [LSet.Structure M] : M ⊨ extS ↔ Ext M := by
  simp only [extS, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rfl

instance (n : ℕ) : Countable (LSet.Functions n) := inferInstanceAs (Countable Empty)

instance (n : ℕ) : Countable (LSet.Relations n) :=
  haveI : Subsingleton (LSet.Relations n) := ⟨fun a b => by cases a; cases b; rfl⟩
  inferInstance

theorem card_LSet : LSet.card ≤ ℵ₀ := by
  haveI : Countable LSet.Symbols := inferInstanceAs (Countable ((Σ l, LSet.Functions l) ⊕ Σ l, LSet.Relations l))
  exact Cardinal.mk_le_aleph0

/-- The countable model in which `A` is coded. -/
theorem exists_countable (V : Type u) [LSet.Structure V] [Nonempty V] (hV : Basic V) (A : Set ℕ) :
    ∃ N : Theory.ModelType.{0, 0, 0} (∅ : LSet.Theory), Countable N ∧ IllFounded N ∧ (N ≅[LSet] V) ∧
      ∃ z : ℕ → N, Nums z ∧ ∃ a : N, ∀ n, Mem (z n) a ↔ n ∈ A := by
  obtain ⟨z, hz, ⟨s, hs⟩, a, ha⟩ := ultra hV
  let X : Set (W V) := Set.range z ∪ Set.range s ∪ {a A}
  have hX : X.Countable :=
    ((Set.countable_range z).union (Set.countable_range s)).union (Set.countable_singleton _)
  haveI : Infinite (W V) := Infinite.of_injective z hz.inj
  obtain ⟨S, hXS, hS⟩ := exists_elementarySubstructure_card_eq LSet X (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa using Cardinal.le_aleph0_iff_set_countable.2 hX) (by simpa using card_LSet)
    (by simpa using Cardinal.aleph0_le_mk (W V))
  haveI : Countable S := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa using hS.le
  have mz : ∀ n, z n ∈ S := fun n => hXS (Or.inl (Or.inl ⟨n, rfl⟩))
  have ms : ∀ n, s n ∈ S := fun n => hXS (Or.inl (Or.inr ⟨n, rfl⟩))
  have ma : a A ∈ S := hXS (Or.inr rfl)
  have memS : ∀ x y : S, Mem x y ↔ Mem (x : W V) (y : W V) := by
    intro x y
    have h := S.subtype.map_rel (MemRel.mem : LSet.Relations 2) ![x, y]
    rw [vec_comp] at h
    exact h.symm
  haveI : Nonempty S := ⟨⟨_, ma⟩⟩
  haveI : Small.{0} S := Countable.toSmall _
  letI : LSet.Structure (Shrink.{0} S) := (equivShrink S).inducedStructure
  let e : S ≃[LSet] Shrink.{0} S := (equivShrink S).inducedStructureEquiv
  haveI : Nonempty (Shrink.{0} S) := ⟨e ⟨_, ma⟩⟩
  have hcs : Countable (Shrink.{0} S) := (equivShrink S).symm.injective.countable
  refine ⟨Theory.ModelType.of (∅ : LSet.Theory) (Shrink.{0} S), hcs,
    ⟨fun n => e ⟨s n, ms n⟩, fun n => ?_⟩, ?_, fun n => e ⟨z n, mz n⟩, ⟨fun v hv => ?_, fun n v => ?_⟩,
    e ⟨a A, ma⟩, fun n => ?_⟩
  · exact (mem_equiv e _ _).2 ((memS _ _).2 (hs n))
  · exact ((StrongHomClass.elementarilyEquivalent e).symm.trans S.elementarilyEquivalent).trans ultra_equiv
  · obtain ⟨v, rfl⟩ := e.surjective v
    exact hz.1 _ ((memS _ _).1 ((mem_equiv e _ _).1 hv))
  · obtain ⟨v, rfl⟩ := e.surjective v
    refine (mem_equiv e _ _).trans ((memS _ _).trans ((hz.2 n _).trans ?_))
    exact ⟨fun h => congrArg e (Subtype.ext h), fun h => congrArg Subtype.val (e.injective h)⟩
  · exact (mem_equiv e _ _).trans ((memS _ _).trans (ha A n))

/-- The set coded by an element. -/
def code {N : Type u} [LSet.Structure N] (a : N) : Set ℕ := {n | ∃ x, IsNum n x ∧ Mem x a}

theorem code_equiv {M : Type u} {N : Type w} [LSet.Structure M] [LSet.Structure N]
    (f : M ≃[LSet] N) (a : M) : code (f a) = code a := by
  ext n
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨f.symm x, isNum_equiv f.symm n x hx, ?_⟩
    rw [← mem_equiv f, f.apply_symm_apply]
    exact h
  · rintro ⟨x, hx, h⟩
    exact ⟨f x, isNum_equiv f n x hx, (mem_equiv f _ _).2 h⟩

/-- An equivalence relation with countable classes on the continuum has continuum many classes. -/
theorem select (r : Setoid (Set ℕ)) (hr : ∀ A, {B | r.r B A}.Countable) :
    ∃ g : Set ℕ → Set ℕ, ∀ A B, A ≠ B → ¬ r.r (g A) (g B) := by
  have h1 : #(Set ℕ) ≤ #(Quotient r) * ℵ₀ := by
    rw [← Cardinal.mk_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)), Cardinal.mk_sigma,
      ← Cardinal.sum_const']
    refine Cardinal.sum_le_sum _ _ fun q => ?_
    induction q using Quotient.inductionOn with
    | h A =>
      haveI := (hr A).to_subtype
      refine Cardinal.mk_le_aleph0_iff.2 (Function.Injective.countable
        (f := fun x : {x // Quotient.mk r x = Quotient.mk r A} =>
          (⟨x.1, Quotient.exact x.2⟩ : {B | r.r B A})) fun x y h => ?_)
      exact Subtype.ext (congrArg (fun t => t.1) h)
  have h2 : #(Set ℕ) ≤ #(Quotient r) := by
    by_contra h
    rw [not_le] at h
    have hc : ℵ₀ < #(Set ℕ) := by
      rw [Cardinal.mk_set_nat]; exact Cardinal.aleph0_lt_continuum
    exact absurd h1 (not_le.2 (Cardinal.mul_lt_of_lt hc.le h hc))
  obtain ⟨j⟩ := Cardinal.le_def _ _ |>.1 h2
  refine ⟨fun A => (j A).out, fun A B hAB h => hAB (j.injective ?_)⟩
  rw [← Quotient.out_eq (j A), ← Quotient.out_eq (j B)]
  exact Quotient.sound h

theorem family (V : Type u) [LSet.Structure V] [Nonempty V] (hV : Basic V) :
    ∃ U : Set ℕ → Theory.ModelType.{0, 0, 0} (∅ : LSet.Theory),
      (∀ A, Countable (U A) ∧ IllFounded (U A) ∧ (U A ≅[LSet] V)) ∧
        ∀ A B, A ≠ B → IsEmpty (U A ≃[LSet] U B) := by
  choose N hc hi he z hz a ha using exists_countable V hV
  have hext : ∀ A, Ext (N A) := fun A =>
    (realize_extS _).1 ((elementarilyEquivalent_iff.1 (he A) extS).2 ((realize_extS V).2 hV.1))
  have hcode : ∀ A, code (a A) = A := by
    intro A
    ext n
    constructor
    · rintro ⟨x, hx, h⟩
      rw [isNum_unique (hext A) n x (z A n) hx ((hz A).isNum n)] at h
      exact (ha A n).1 h
    · intro h
      exact ⟨z A n, (hz A).isNum n, (ha A n).2 h⟩
  let r : Setoid (Set ℕ) :=
    { r := fun A B => Nonempty (N A ≃[LSet] N B)
      iseqv := ⟨fun _ => ⟨Language.Equiv.refl _ _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨g.comp f⟩⟩ }
  obtain ⟨g, hg⟩ := select r (fun A => by
    haveI := hc A
    refine (Set.countable_range (fun x : N A => code x)).mono ?_
    rintro B ⟨f⟩
    exact ⟨f (a B), by change code (f (a B)) = B; rw [code_equiv, hcode]⟩)
  exact ⟨fun A => N (g A), fun A => ⟨hc _, hi _, he _⟩, fun A B h => not_nonempty_iff.1 (hg A B h)⟩

end OMA.P447749

open FirstOrder FirstOrder.Language Cardinal OMA.S_mo_447749 OMA.P447749 in
theorem OMA.solution : type_of% @OMA.S_mo_447749.main := by
  refine ⟨fun T hT hB => ?_, fun V _ _ hV => ?_⟩
  · obtain ⟨M⟩ := hT
    have hM : Basic M := hB M M.is_model
    obtain ⟨z, hz⟩ := exists_nums hM
    refine ⟨fun κ hκ => ?_, ?_⟩
    · exact Theory.exists_model_card_eq ⟨M, Infinite.of_injective z hz.inj⟩ κ hκ
        (by simpa using card_LSet.trans hκ)
    · obtain ⟨U, h1, h2⟩ := family M hM
      have hU : ∀ A, U A ⊨ T := fun A => (h1 A).2.2.symm.theory_model
      exact ⟨fun A => haveI := hU A; Theory.ModelType.of T (U A),
        fun A => ⟨(h1 A).1, (h1 A).2.1⟩, h2⟩
  · obtain ⟨U, h1, h2⟩ := family V hV
    exact ⟨U, fun A => ⟨(h1 A).1, (h1 A).2.1, elementarilyEquivalent_iff.1 (h1 A).2.2⟩, h2⟩
