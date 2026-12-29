import OMAStatements.S_mo_294561

-- Being an element u that contains a, or that reflects φ, is expressed by a formula χ (relativization), so both sides
-- say that a set of formulas in u is finitely satisfiable; an ultrapower along the finite sets realizes all of it.
open FirstOrder FirstOrder.Language OMA.S_mo_294561 Filter

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (E : L.Relations 2)

lemma rl {α n} (φ : L.BoundedFormula α n) : ∃ ψ : L.BoundedFormula (Unit ⊕ α) n,
    ∀ (M : Type) [L.Structure M] (u : M) (v : α → inner E u) (x : Fin n → inner E u),
      ψ.Realize (Sum.elim (fun _ => u) (Subtype.val ∘ v)) (Subtype.val ∘ x) ↔ φ.Realize v x := by
  have T {n} (t : L.Term (α ⊕ Fin n)) {M : Type} [L.Structure M] (u : M) (v : α → inner E u) (x : Fin n → inner E u) :
      (t.relabel (Sum.map .inr id)).realize (Sum.elim (Sum.elim (fun _ : Unit => u) (Subtype.val ∘ v)) (Subtype.val ∘ x)) =
        (t.realize (Sum.elim v x)).1 := by
    obtain (_ | _) | f := t
    · rfl
    · rfl
    · exact isEmptyElim f
  induction φ with
  | falsum => exact ⟨.falsum, fun _ _ _ _ _ => .rfl⟩
  | equal s t =>
    refine ⟨.equal (s.relabel (Sum.map .inr id)) (t.relabel (Sum.map .inr id)), fun _ _ _ _ _ => ?_⟩
    simp only [BoundedFormula.Realize, T]
    exact Subtype.val_injective.eq_iff
  | rel R t =>
    refine ⟨.rel R fun i => (t i).relabel (Sum.map .inr id), fun _ _ _ _ _ => ?_⟩
    simp only [BoundedFormula.Realize, T]
    rfl
  | imp _ _ a b =>
    obtain ⟨a, p⟩ := a
    obtain ⟨b, q⟩ := b
    exact ⟨a.imp b, by simp [p, q]⟩
  | all _ a =>
    obtain ⟨a, p⟩ := a
    refine ⟨.all (.imp (E.boundedFormula₂ (.var (.inr (Fin.last _))) (.var (.inl (.inl ())))) a), fun _ _ _ _ _ => ?_⟩
    simp [← p, Fin.comp_snoc]
    rfl

lemma re {n} (φ : L.Formula (Fin n)) : ∃ ψ : L.Formula Unit, ∀ (M : Type) [L.Structure M] (u : M),
    ψ.Realize (fun _ => u) ↔ Reflects E u φ := by
  obtain ⟨ψ, h⟩ := rl E φ
  refine ⟨((Formula.iInf fun k => E.formula₂ (.var (.inr k)) (.var (.inl ()))).imp
    ((φ.relabel Sum.inr).iff ψ)).iAlls (Fin n), fun M _ u => ?_⟩
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf, Formula.realize_rel₂,
    Formula.realize_iff, Formula.realize_relabel]
  have g (x : Fin n → inner E u) : Formula.Realize ψ (Sum.elim (fun _ => u) (Subtype.val ∘ x)) ↔ φ.Realize x := by
    unfold Formula.Realize
    convert h M u x default
  exact ⟨fun k x => (k _ fun i => (x i).2).trans (g x), fun k x i => (k _).trans (g fun j => ⟨x j, i j⟩).symm⟩

lemma key (M : Type) [L.Structure M] [Nonempty M] : ReflectionScheme E M ↔
    ∃ (N : Type) (_ : L.Structure N) (j : M ↪ₑ[L] N) (U : N), IsUniverse E U ∧ ∀ a : M, Structure.RelMap E ![j a, U] := by
  choose ψ h using fun p : Σ n : ℕ, L.Formula (Fin n) => re E p.2
  let χ : M ⊕ (Σ n : ℕ, L.Formula (Fin n)) → L.Formula (M ⊕ Unit) :=
    Sum.elim (fun a => E.formula₂ (.var (.inl a)) (.var (.inr ()))) fun p => (ψ p).relabel Sum.inr
  have a {K : Type} [L.Structure K] (v : M → K) (u : K) m :
      (χ (.inl m)).Realize (Sum.elim v fun _ => u) ↔ Structure.RelMap E ![v m, u] := Formula.realize_rel₂
  have b {K : Type} [L.Structure K] (v : M → K) (u : K) p :
      (χ (.inr p)).Realize (Sum.elim v fun _ => u) ↔ Reflects E u p.2 := Formula.realize_relabel.trans (h p K u)
  constructor
  · intro r
    classical
    let I := Finset (M ⊕ Σ n : ℕ, L.Formula (Fin n))
    choose u c d using fun i : I => r i.toLeft i.toRight
    let W := Ultrafilter.of (atTop (α := I))
    let q (x : I → M) : W.toFilter.Product fun _ => M := x
    have t {β} (φ : L.Formula β) (x : β → _) : (φ.Realize fun i => q (x i)) ↔ _ := Ultraproduct.realize_formula_cast φ x
    let j : M ↪ₑ[L] W.toFilter.Product fun _ => M :=
      ⟨fun a => q fun _ => a, fun n φ x => (t φ fun k _ => x k).trans (by simp)⟩
    have e x : (χ x).Realize (Sum.elim j fun _ => q u) := by
      convert (t (χ x) (Sum.elim (fun a _ => a) fun _ => u)).2 ?_ using 1
      · ext (_ | _) <;> rfl
      · filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop {x})] with i k
        convert (?_ : (χ x).Realize (Sum.elim id fun _ => u i)) using 1
        · ext (_ | _) <;> rfl
        cases x
        · exact (a _ _ _).2 (c i _ (Finset.mem_toLeft.2 (Finset.singleton_subset_iff.1 k)))
        · exact (b _ _ _).2 (d i _ (Finset.mem_toRight.2 (Finset.singleton_subset_iff.1 k)))
    exact ⟨_, _, j, _, fun n φ => (b _ _ ⟨n, φ⟩).1 (e _), fun m => (a _ _ _).1 (e _)⟩
  · rintro ⟨N, _, j, U, c, d⟩ A D
    have := j.map_formula ((Formula.iInf fun x : A.disjSum D => χ x).iExs Unit) id
    simp only [Formula.realize_iExs, Formula.realize_iInf] at this
    obtain ⟨w, i⟩ := this.1 ⟨fun _ => U, fun ⟨x, _⟩ => by
      cases x
      · exact (a _ _ _).2 (d _)
      · exact (b _ _ _).2 (c _)⟩
    exact ⟨w (), fun m k => (a id _ _).1 (i ⟨.inl m, by simpa⟩), fun m k => (b id _ _).1 (i ⟨.inr m, by simpa⟩)⟩

theorem OMA.solution : type_of% @OMA.S_mo_294561.main := by
  intro L _ E
  have e {N : Type} [L.Structure N] {U : N} (h : IsUniverse E U) : L.ElementarilyEquivalent (inner E U) N :=
    ElementarySubstructure.elementarilyEquivalent ⟨_, h⟩
  refine ⟨key E, fun T t φ => ⟨fun h N _ _ _ U k => (elementarilyEquivalent_iff.1 (e k) φ).2 (h.realize_sentence N),
    fun h => Theory.models_sentence_iff.2 fun M => ?_⟩, fun N _ U V h k => (e h).trans (e k).symm⟩
  obtain ⟨N, _, j, U, k, -⟩ := (key E M).1 (t M M.is_model)
  have : Nonempty N := ⟨U⟩
  exact (j.map_sentence φ).2 ((elementarilyEquivalent_iff.1 (e k) φ).1 (h N ((j.theory_model_iff T).1 M.is_model) U k))
