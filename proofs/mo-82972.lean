import OMAStatements.S_mo_82972
-- Earlier partial proof by: claude-opus-5-6
namespace Red
open FirstOrder
open OMA.S_mo_82972 hiding main
def Trunc : Prop :=
  ∀ (k : ℕ) (F : Finset ℕ), 1 ∈ F → 0 ∉ F → (∃ n ∈ F, 1 < n) →
    ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
      ∀ n, n ≤ k → (HasMaximalAntichainOfSize E n ↔ n ∈ F)
section Singleton
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-82972.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
open FirstOrder.Language
universe u v
section Formulas
variable {M : Type u} {N : Type v} {E : M → M → Prop} {D : N → N → Prop}
variable {α : Type}
private def Enc (E : M → M → Prop) (D : N → N → Prop)
    (P : (α → M) → Prop) (Q : (α → N) → Prop) : Prop :=
  ∃ φ : setLanguage.Formula α,
    (∀ w, (letI := setStructure E; φ.Realize w) ↔ P w) ∧
    (∀ w, (letI := setStructure D; φ.Realize w) ↔ Q w)
private theorem enc_mem (i j : α) : Enc E D (fun w => E (w i) (w j)) (fun w => D (w i) (w j)) :=
  ⟨Relations.formula₂ (L := setLanguage) MemSymbol.mem (.var i) (.var j), fun _ => Iff.rfl, fun _ => Iff.rfl⟩
private theorem enc_eq (i j : α) : Enc E D (fun w => w i = w j) (fun w => w i = w j) :=
  ⟨Term.equal (.var i) (.var j), fun _ => Iff.rfl, fun _ => Iff.rfl⟩
variable {P R : (α → M) → Prop} {Q T : (α → N) → Prop}
private theorem enc_and (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w ∧ R w) (fun w => Q w ∧ T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p ⊓ q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_inf.trans (and_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_inf.trans (and_congr (hp' w) (hq' w))
private theorem enc_or (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w ∨ R w) (fun w => Q w ∨ T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p ⊔ q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_sup.trans (or_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_sup.trans (or_congr (hp' w) (hq' w))
private theorem enc_imp (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w → R w) (fun w => Q w → T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p.imp q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_imp.trans (imp_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_imp.trans (imp_congr (hp' w) (hq' w))
private theorem enc_iff (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w ↔ R w) (fun w => Q w ↔ T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p.iff q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_iff.trans (iff_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_iff.trans (iff_congr (hp' w) (hq' w))
private theorem enc_not (h : Enc E D P Q) : Enc E D (fun w => ¬ P w) (fun w => ¬ Q w) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.not, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_not.trans (not_congr (hp w))
  · letI := setStructure D
    exact Formula.realize_not.trans (not_congr (hp' w))
variable {B : (α → M) → M → Prop} {C : (α → N) → N → Prop}
private theorem enc_all (h : Enc E D
    (fun w => B (w ∘ Sum.inl) (w (.inr ()))) (fun w => C (w ∘ Sum.inl) (w (.inr ())))) :
    Enc E D (fun w => ∀ x, B w x) (fun w => ∀ x, C w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iAlls, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    refine BoundedFormula.realize_iAlls.trans ?_
    exact ⟨fun h x => (hp (Sum.elim w (fun _ => x))).mp (h _),
      fun h x => (hp (Sum.elim w x)).mpr (h (x ()))⟩
  · letI := setStructure D
    refine BoundedFormula.realize_iAlls.trans ?_
    exact ⟨fun h x => (hp' (Sum.elim w (fun _ => x))).mp (h _),
      fun h x => (hp' (Sum.elim w x)).mpr (h (x ()))⟩
private theorem enc_ex (h : Enc E D
    (fun w => B (w ∘ Sum.inl) (w (.inr ()))) (fun w => C (w ∘ Sum.inl) (w (.inr ())))) :
    Enc E D (fun w => ∃ x, B w x) (fun w => ∃ x, C w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iExs, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    refine BoundedFormula.realize_iExs.trans ?_
    exact ⟨fun ⟨x, hx⟩ => ⟨x (), (hp _).mp hx⟩,
      fun ⟨x, hx⟩ => ⟨fun _ => x, (hp _).mpr hx⟩⟩
  · letI := setStructure D
    refine BoundedFormula.realize_iExs.trans ?_
    exact ⟨fun ⟨x, hx⟩ => ⟨x (), (hp' _).mp hx⟩,
      fun ⟨x, hx⟩ => ⟨fun _ => x, (hp' _).mpr hx⟩⟩
private theorem enc_unique (h : Enc E D
    (fun w => B (w ∘ Sum.inl) (w (.inr ()))) (fun w => C (w ∘ Sum.inl) (w (.inr ())))) :
    Enc E D (fun w => ∃! x, B w x) (fun w => ∃! x, C w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iExsUnique, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    refine BoundedFormula.realize_iExsUnique.trans ?_
    exact ⟨fun ⟨x,hx,hu⟩ => ⟨x (), (hp _).mp hx,
      fun y hy => congrFun (hu (fun _ => y) ((hp _).mpr hy)) ()⟩,
      fun ⟨x,hx,hu⟩ => ⟨fun _ => x, (hp _).mpr hx,
        fun y hy => funext fun i => by cases i; exact hu _ ((hp _).mp hy)⟩⟩
  · letI := setStructure D
    refine BoundedFormula.realize_iExsUnique.trans ?_
    exact ⟨fun ⟨x,hx,hu⟩ => ⟨x (), (hp' _).mp hx,
      fun y hy => congrFun (hu (fun _ => y) ((hp' _).mpr hy)) ()⟩,
      fun ⟨x,hx,hu⟩ => ⟨fun _ => x, (hp' _).mpr hx,
        fun y hy => funext fun i => by cases i; exact hu _ ((hp' _).mp hy)⟩⟩
private theorem enc_sat {n : ℕ} (φ : setLanguage.Formula (Fin n)) (f : Fin n → α) :
    Enc E D (fun w => Satisfies E φ (w ∘ f)) (fun w => Satisfies D φ (w ∘ f)) := by
  refine ⟨φ.relabel f, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_relabel
  · letI := setStructure D
    exact Formula.realize_relabel
private theorem enc_sat_cons {n : ℕ} (φ : setLanguage.Formula (Fin (n+1))) (i : α) (f : Fin n → α) :
    Enc E D (fun w => Satisfies E φ (Fin.cons (w i) (w ∘ f)))
      (fun w => Satisfies D φ (Fin.cons (w i) (w ∘ f))) := by
  simpa only [Fin.comp_cons] using (enc_sat (E := E) (D := D) φ (Fin.cons i f))
private theorem enc_sat_cons₂ {n : ℕ} (φ : setLanguage.Formula (Fin (n+2))) (i j : α) (f : Fin n → α) :
    Enc E D (fun w => Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f))))
      (fun w => Satisfies D φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f)))) := by
  simpa only [Fin.comp_cons] using (enc_sat_cons (E := E) (D := D) φ i (Fin.cons j f))
end Formulas
end Singleton
section Compactness
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-82972.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
universe u v
section Formulas
variable {α β : Type}
variable {P Q : (M : Type u) → (M → M → Prop) → (α → M) → Prop}
variable {P' Q' : (M : Type v) → (M → M → Prop) → (α → M) → Prop}
private lemma mem_formula (i j : α) :
    ∃ φ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; φ.Realize w) ↔ E (w i) (w j)) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; φ.Realize w) ↔ E (w i) (w j)) := by
  refine ⟨Language.Relations.formula₂ MemSymbol.mem (.var i) (.var j), ?_, ?_⟩
  all_goals
    intro M E w
    letI := setStructure E
    exact Language.Formula.realize_rel₂
private lemma eq_formula (i j : α) :
    ∃ φ : setLanguage.Formula α,
      (∀ (M : Type u) (E : M → M → Prop) (w : α → M), (letI := setStructure E; φ.Realize w) ↔ w i = w j) ∧
      (∀ (M : Type v) (E : M → M → Prop) (w : α → M), (letI := setStructure E; φ.Realize w) ↔ w i = w j) := by
  refine ⟨Language.Term.equal (.var i) (.var j), ?_, ?_⟩
  all_goals
    intro M E w
    letI := setStructure E
    exact Language.Formula.realize_equal
private lemma input_formula {n : ℕ} (φ : setLanguage.Formula (Fin n)) (f : Fin n → α) :
    ∃ ψ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (w ∘ f)) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (w ∘ f)) := by
  refine ⟨φ.relabel f, ?_, ?_⟩
  all_goals
    intro M E w
    letI := setStructure E
    exact Language.Formula.realize_relabel
private lemma and_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w ∧ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w ∧ Q' M E w) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p ⊓ q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_inf.trans ((hp M E w).and (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_inf.trans ((hp' M E w).and (hq' M E w))
private lemma or_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w ∨ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w ∨ Q' M E w) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p ⊔ q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_sup.trans ((hp M E w).or (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_sup.trans ((hp' M E w).or (hq' M E w))
private lemma imp_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P M E w → Q M E w)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P' M E w → Q' M E w)) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p.imp q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_imp.trans (imp_congr (hp M E w) (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_imp.trans (imp_congr (hp' M E w) (hq' M E w))
private lemma iff_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P M E w ↔ Q M E w)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P' M E w ↔ Q' M E w)) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p.iff q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iff.trans (iff_congr (hp M E w) (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iff.trans (iff_congr (hp' M E w) (hq' M E w))
private lemma not_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ¬ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ¬ P' M E w) := by
  obtain ⟨p, hp, hp'⟩ := hP
  refine ⟨p.not, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_not.trans (not_congr (hp M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_not.trans (not_congr (hp' M E w))
variable {R : (M : Type u) → (M → M → Prop) → (α → M) → (β → M) → Prop}
variable {R' : (M : Type v) → (M → M → Prop) → (α → M) → (β → M) → Prop}
private lemma alls_formula [Finite β]
    (h : ∃ φ : setLanguage.Formula (α ⊕ β),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R M E (w ∘ Sum.inl) (w ∘ Sum.inr)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R' M E (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, R M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, R' M E w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iAlls β, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iAlls]
    exact forall_congr' fun x => by simpa [Function.comp_def] using hp M E (Sum.elim w x)
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iAlls]
    exact forall_congr' fun x => by simpa [Function.comp_def] using hp' M E (Sum.elim w x)
private lemma exs_formula [Finite β]
    (h : ∃ φ : setLanguage.Formula (α ⊕ β),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R M E (w ∘ Sum.inl) (w ∘ Sum.inr)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R' M E (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, R M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, R' M E w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iExs β, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iExs]
    exact exists_congr fun x => by simpa [Function.comp_def] using hp M E (Sum.elim w x)
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iExs]
    exact exists_congr fun x => by simpa [Function.comp_def] using hp' M E (Sum.elim w x)
variable {T : (M : Type u) → (M → M → Prop) → (α → M) → M → Prop}
variable {T' : (M : Type v) → (M → M → Prop) → (α → M) → M → Prop}
private lemma all_formula
    (h : ∃ φ : setLanguage.Formula (α ⊕ Unit),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T M E (w ∘ Sum.inl) (w (.inr ()))) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T' M E (w ∘ Sum.inl) (w (.inr ())))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, T M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, T' M E w x) := by
  obtain ⟨φ, hp, hp'⟩ := alls_formula (R := fun M E w x => T M E w (x ()))
    (R' := fun M E w x => T' M E w (x ())) h
  refine ⟨φ, ?_, ?_⟩
  · intro M E w
    exact (hp M E w).trans ⟨fun h x => h (fun _ => x), fun h x => h (x ())⟩
  · intro M E w
    exact (hp' M E w).trans ⟨fun h x => h (fun _ => x), fun h x => h (x ())⟩
private lemma ex_formula
    (h : ∃ φ : setLanguage.Formula (α ⊕ Unit),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T M E (w ∘ Sum.inl) (w (.inr ()))) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T' M E (w ∘ Sum.inl) (w (.inr ())))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, T M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, T' M E w x) := by
  obtain ⟨φ, hp, hp'⟩ := exs_formula (R := fun M E w x => T M E w (x ()))
    (R' := fun M E w x => T' M E w (x ())) h
  refine ⟨φ, ?_, ?_⟩
  · intro M E w
    exact (hp M E w).trans ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
  · intro M E w
    exact (hp' M E w).trans ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
private lemma finall_formula [Finite β]
    {B : β → (M : Type u) → (M → M → Prop) → (α → M) → Prop}
    {B' : β → (M : Type v) → (M → M → Prop) → (α → M) → Prop}
    (h : ∀ i, ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B' i M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ i, B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ i, B' i M E w) := by
  choose φ hp hp' using h
  refine ⟨Language.Formula.iInf φ, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iInf.trans (forall_congr' fun i => hp i M E w)
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iInf.trans (forall_congr' fun i => hp' i M E w)
private lemma finex_formula [Finite β]
    {B : β → (M : Type u) → (M → M → Prop) → (α → M) → Prop}
    {B' : β → (M : Type v) → (M → M → Prop) → (α → M) → Prop}
    (h : ∀ i, ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B' i M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ i, B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ i, B' i M E w) := by
  choose φ hp hp' using h
  refine ⟨Language.Formula.iSup φ, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iSup.trans (exists_congr fun i => hp i M E w)
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iSup.trans (exists_congr fun i => hp' i M E w)
end Formulas
open Language
private lemma incomparable_pairs {n : ℕ} {M : Type u} (E : M → M → Prop) (A : Fin n → M) :
    (∀ i j, i ≠ j → ¬ CardLE E (A i) (A j)) ↔
    ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, ¬ CardLE E (A p.1.1) (A p.1.2) :=
  ⟨fun h p => h _ _ p.property, fun h i j hij => h ⟨(i,j),hij⟩⟩
set_option maxHeartbeats 2000000 in
private lemma spectrum_sentence (n : ℕ) :
    ∃ σ : setLanguage.Sentence,
      (∀ (M : Type u) (E : M → M → Prop), (letI := setStructure E; M ⊨ σ) ↔ HasMaximalAntichainOfSize E n) ∧
      (∀ (M : Type v) (E : M → M → Prop), (letI := setStructure E; M ⊨ σ) ↔ HasMaximalAntichainOfSize E n) := by
  suffices h : ∃ σ : setLanguage.Formula Empty, (∀ (M : Type u) E (w : Empty → M),
      (letI := setStructure E; σ.Realize w) ↔ HasMaximalAntichainOfSize E n) ∧
      (∀ (M : Type v) E (w : Empty → M),
      (letI := setStructure E; σ.Realize w) ↔ HasMaximalAntichainOfSize E n) by
    obtain ⟨σ, h, h'⟩ := h
    exact ⟨σ, fun M E => h M E _, fun M E => h' M E _⟩
  simp only [HasMaximalAntichainOfSize]
  simp_rw [incomparable_pairs]
  simp only [CardLE, IsInjection, IsFunctionOn, Related, IsOrderedPair, IsPair, ExistsUnique]
  apply exs_formula (β := Fin n)
  repeat' first
    | apply and_formula
    | apply or_formula
    | apply not_formula
    | apply iff_formula
    | apply imp_formula
    | apply all_formula
    | apply ex_formula
    | (apply finall_formula; intro)
    | (apply finex_formula; intro)
    | apply mem_formula
    | apply eq_formula
private lemma input_cons_formula {α : Type} {n : ℕ}
    (φ : setLanguage.Formula (Fin (n + 1))) (i : α) (f : Fin n → α) :
    ∃ ψ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (w ∘ f))) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (w ∘ f))) := by
  simpa only [Fin.comp_cons] using (input_formula.{u,v} φ (Fin.cons i f))
private lemma input_cons₂_formula {α : Type} {n : ℕ}
    (φ : setLanguage.Formula (Fin (n + 2))) (i j : α) (f : Fin n → α) :
    ∃ ψ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f)))) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f)))) := by
  simpa only [Fin.comp_cons] using (input_formula.{u,v} φ (Fin.cons i (Fin.cons j f)))
set_option maxHeartbeats 2000000 in
private lemma zf_theory :
    ∃ Z : setLanguage.Theory,
      (∀ (M : Type u) (E : M → M → Prop), (letI := setStructure E; M ⊨ Z) ↔ ModelsZF E) ∧
      (∀ (M : Type v) (E : M → M → Prop), (letI := setStructure E; M ⊨ Z) ↔ ModelsZF E) := by
  let P := fun (M : Type u) (E : M → M → Prop) =>
    Extensionality E ∧ EmptySet E ∧ Pairing E ∧ OMA.S_mo_82972.Union E ∧ PowerSet E ∧
      Infinity E ∧ Foundation E
  let P' := fun (M : Type v) (E : M → M → Prop) =>
    Extensionality E ∧ EmptySet E ∧ Pairing E ∧ OMA.S_mo_82972.Union E ∧ PowerSet E ∧
      Infinity E ∧ Foundation E
  have basic : ∃ σ : setLanguage.Formula Empty,
      (∀ (M : Type u) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔ P M E) ∧
      (∀ (M : Type v) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔ P' M E) := by
    simp only [P, P', Extensionality, EmptySet, Pairing, OMA.S_mo_82972.Union, PowerSet,
      Infinity, Foundation, IsEmptySet, IsPair, IsSubset, IsInductive, IsSuccessor]
    repeat' first
      | apply and_formula
      | apply or_formula
      | apply not_formula
      | apply iff_formula
      | apply imp_formula
      | apply all_formula
      | apply ex_formula
      | apply mem_formula
      | apply eq_formula
  have sep (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) :
      ∃ σ : setLanguage.Formula Empty,
        (∀ (M : Type u) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (x : Fin n → M) a, ∃ b, ∀ y, E y b ↔ E y a ∧ Satisfies E φ (Fin.cons y x)) ∧
        (∀ (M : Type v) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (x : Fin n → M) a, ∃ b, ∀ y, E y b ↔ E y a ∧ Satisfies E φ (Fin.cons y x)) := by
    apply alls_formula (β := Fin n)
    apply all_formula
    apply ex_formula
    apply all_formula
    apply iff_formula
    · exact mem_formula _ _
    apply and_formula
    · exact mem_formula _ _
    exact input_cons_formula φ (.inr ()) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
  have repl (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) :
      ∃ σ : setLanguage.Formula Empty,
        (∀ (M : Type u) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (p : Fin n → M) a, (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y p))) →
            ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y p))) ∧
        (∀ (M : Type v) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (p : Fin n → M) a, (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y p))) →
            ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y p))) := by
    simp only [ExistsUnique]
    apply alls_formula (β := Fin n)
    repeat' first
      | apply and_formula
      | apply iff_formula
      | apply imp_formula
      | apply all_formula
      | apply ex_formula
      | apply mem_formula
      | apply eq_formula
    · exact input_cons₂_formula φ (.inl (.inr ())) (.inr ())
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
    · exact input_cons₂_formula φ (.inl (.inl (.inr ()))) (.inr ())
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
    · exact input_cons₂_formula φ (.inr ()) (.inl (.inr ()))
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
  obtain ⟨base, hb, hb'⟩ := basic
  choose s hs hs' using sep
  choose r hr hr' using repl
  let Se : setLanguage.Theory := Set.range fun t : Σ n, setLanguage.Formula (Fin (n + 1)) => s t.1 t.2
  let Re : setLanguage.Theory := Set.range fun t : Σ n, setLanguage.Formula (Fin (n + 2)) => r t.1 t.2
  refine ⟨{base} ∪ (Se ∪ Re), ?_, ?_⟩
  all_goals
    intro M E
    letI := setStructure E
    rw [Theory.model_union_iff, Theory.model_singleton_iff, Theory.model_union_iff]
    have hS : (M ⊨ Se) ↔ ∀ n φ, M ⊨ s n φ := by
      constructor
      · intro h n φ
        exact h.realize_of_mem _ ⟨⟨n, φ⟩, rfl⟩
      · exact fun h => ⟨fun _ ⟨⟨n, φ⟩, eq⟩ => eq ▸ h n φ⟩
    have hR : (M ⊨ Re) ↔ ∀ n φ, M ⊨ r n φ := by
      constructor
      · intro h n φ
        exact h.realize_of_mem _ ⟨⟨n, φ⟩, rfl⟩
      · exact fun h => ⟨fun _ ⟨⟨n, φ⟩, eq⟩ => eq ▸ h n φ⟩
    rw [hS, hR]
    first
    | simpa only [Sentence.Realize, hb, hs, hr, ModelsZF, Separation, Replacement, P, and_assoc]
    | simpa only [Sentence.Realize, hb', hs', hr', ModelsZF, Separation, Replacement, P', and_assoc]
private lemma membership_structure (M : Type u) [s : setLanguage.Structure M] :
    ∃ E : M → M → Prop, setStructure E = s := by
  refine ⟨fun x y => s.RelMap MemSymbol.mem ![x,y], ?_⟩
  cases s with
  | mk f r =>
    unfold setStructure
    congr 1
    · funext n i w
      exact Empty.elim i
    · funext n i w
      change MemSymbol n at i
      cases i
      change r MemSymbol.mem ![w 0, w 1] = r MemSymbol.mem w
      apply congrArg (r MemSymbol.mem)
      funext j
      fin_cases j <;> rfl
theorem main_of_trunc : Trunc → type_of% @OMA.S_mo_82972.main := by
  classical
  intro h2 S hOne hZero
  obtain ⟨Z, hZ, _⟩ := zf_theory.{0, 1}
  choose a ha ha' using fun n => spectrum_sentence.{0, 1} n
  let σ : ℕ → setLanguage.Sentence := fun n => if n ∈ S then a n else (a n).not
  let T : ℕ → setLanguage.Theory := fun n => Z ∪ {σ n}
  let U : setLanguage.Theory := ⋃ n, T n
  have hSat : U.IsSatisfiable := by
    apply (Theory.isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset T).2
    intro t
    let F : Finset ℕ := insert 1 (t.filter fun n => n ∈ S)
    have hAgree (n : ℕ) (hn : n ∈ t) : n ∈ F ↔ n ∈ S := by
      simp [F, hn, or_iff_right_of_imp (fun e : n = 1 => e ▸ hOne)]
    have h0 : 0 ∉ F := by simp [F, hZero]
    have hF : ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
        ∀ n ∈ t, (HasMaximalAntichainOfSize E n ↔ n ∈ F) := by
      let a := t.sup id + 2
      have ha : 1 < a := by unfold a; omega
      obtain ⟨M, E, hM, hspec⟩ := h2 (t.sup id) (insert a F) (Finset.mem_insert_of_mem (by simp [F]))
        (by simp [h0, show 0 ≠ a by omega]) ⟨a, by simp, ha⟩
      refine ⟨M, E, hM, fun n hn => ?_⟩
      have hn' : n ≤ t.sup id := Finset.le_sup (f := id) hn
      exact (hspec n hn').trans (by simp [show n ≠ a by unfold a; omega])
    obtain ⟨M, E, hM, hspec⟩ := hF
    letI := setStructure E
    letI : Nonempty M := by
      obtain ⟨m, _⟩ := hM.2.1
      exact ⟨m⟩
    let V : setLanguage.Theory := ⋃ n ∈ t, T n
    haveI : M ⊨ V := ⟨by
      intro ψ hψ
      simp only [V, T, Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff, exists_prop] at hψ
      obtain ⟨n, hn, hz | rfl⟩ := hψ
      · letI : M ⊨ Z := (hZ M E).2 hM
        exact Theory.realize_sentence_of_mem Z hz
      · have hiff := (ha n M E).trans ((hspec n hn).trans (hAgree n hn))
        by_cases hns : n ∈ S
        · simpa [σ, hns] using hiff.mpr hns
        · have hneg : ¬ M ⊨ a n := fun h => hns (hiff.mp h)
          simpa [σ, hns, Sentence.realize_not] using hneg⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨M⟩ := hSat
  obtain ⟨E, hE⟩ := membership_structure M
  refine ⟨M, E, (hZ M E).mp ?_, fun n => ?_⟩
  · rw [hE]
    exact ⟨fun ψ hψ => Theory.realize_sentence_of_mem U
      (Set.mem_iUnion.2 ⟨0, Or.inl hψ⟩)⟩
  · have hn : M ⊨ σ n := Theory.realize_sentence_of_mem U
      (Set.mem_iUnion.2 ⟨n, Or.inr rfl⟩)
    have h := ha n M E
    rw [hE] at h
    by_cases hs : n ∈ S
    · exact ⟨fun _ => hs, fun _ => h.mp (by simpa [σ, hs] using hn)⟩
    · have hnot : ¬ M ⊨ a n := by simpa [σ, hs, Sentence.realize_not] using hn
      exact ⟨fun ht => (hnot (h.mpr ht)).elim, fun ht => (hs ht).elim⟩
end Compactness
section Models
universe u
variable {M : Type u} {E : M → M → Prop}
theorem cardLE_of_empty {e : M} (he : IsEmptySet E e) (b : M) : CardLE E e b :=
  ⟨e, ⟨fun p hp => (he p hp).elim, fun x hx => (he x hx).elim⟩,
    fun _ _ ⟨p, _, hp⟩ => (he p hp).elim, fun _ _ _ ⟨p, _, hp⟩ => (he p hp).elim⟩
theorem op_inj {p a b c d : M} (h : IsOrderedPair E p a b) (h' : IsOrderedPair E p c d) :
    a = c ∧ b = d := by
  obtain ⟨l, r, hl, hr, hp⟩ := h
  obtain ⟨l', r', hl', hr', hp'⟩ := h'
  have hcl' : E c l' := (hl' c).2 (.inl rfl)
  have hcr' : E c r' := (hr' c).2 (.inl rfl)
  have hdr' : E d r' := (hr' d).2 (.inr rfl)
  have hbr : E b r := (hr b).2 (.inr rfl)
  have h1 : l = l' ∨ l = r' := (hp' l).1 ((hp l).2 (.inl rfl))
  have h2 : r = l' ∨ r = r' := (hp' r).1 ((hp r).2 (.inr rfl))
  have h3 : r' = l ∨ r' = r := (hp r').1 ((hp' r').2 (.inr rfl))
  have hac : a = c := by
    have hc : E c l := by
      rcases h1 with h | h
      · exact h ▸ hcl'
      · exact h ▸ hcr'
    exact (or_self_iff.1 ((hl c).1 hc)).symm
  subst hac
  refine ⟨rfl, ?_⟩
  rcases h2 with h | h
  · have hb : b = a := or_self_iff.1 ((hl' b).1 (h ▸ hbr))
    have hd : d = a := by
      rcases h3 with h | h
      · exact or_self_iff.1 ((hl d).1 (h ▸ hdr'))
      · rcases (hr d).1 (h ▸ hdr') with h | h
        · exact h
        · exact h.trans hb
    exact hb.trans hd.symm
  · have hb := (hr' b).1 (h ▸ hbr)
    have hd := (hr d).1 (h.symm ▸ hdr')
    rcases hb with hb | hb
    · rcases hd with hd | hd
      · exact hb.trans hd.symm
      · exact hd.symm
    · exact hb
theorem op_exists (hM : ModelsZF E) (a b : M) : ∃ p, IsOrderedPair E p a b := by
  obtain ⟨l, hl⟩ := hM.2.2.1 a a
  obtain ⟨r, hr⟩ := hM.2.2.1 a b
  obtain ⟨p, hp⟩ := hM.2.2.1 l r
  exact ⟨p, l, r, hl, hr, hp⟩
theorem op_unique (hM : ModelsZF E) {p q a b : M} (h : IsOrderedPair E p a b)
    (h' : IsOrderedPair E q a b) : p = q := by
  obtain ⟨l, r, hl, hr, hp⟩ := h
  obtain ⟨l', r', hl', hr', hp'⟩ := h'
  obtain rfl : l = l' := hM.1 _ _ fun x => (hl x).trans (hl' x).symm
  obtain rfl : r = r' := hM.1 _ _ fun x => (hr x).trans (hr' x).symm
  exact hM.1 _ _ fun x => (hp x).trans (hp' x).symm
def Defn (E : M → M → Prop) (R : M → M → Prop) : Prop :=
  ∃ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → M),
    ∀ x y, Satisfies E φ (Fin.cons x (Fin.cons y v)) ↔ R x y
private theorem defn_of_enc {n : ℕ} {P : (Fin (n + 2) → M) → Prop} (h : Enc E E P P)
    (v : Fin n → M) : Defn E (fun x y => P (Fin.cons x (Fin.cons y v))) := by
  obtain ⟨φ, hφ, -⟩ := h
  exact ⟨n, φ, v, fun x y => hφ _⟩
theorem image_exists (hM : ModelsZF E) {R : M → M → Prop} (hR : Defn E R) (a : M)
    (hu : ∀ x, E x a → ∃! y, R x y) : ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  obtain ⟨n, φ, v, h⟩ := hR
  have hr := hM.2.2.2.2.2.2.2.2 n φ v a
  simp only [h] at hr
  exact hr hu
private theorem defn_graph {R : M → M → Prop} (hR : Defn E R) :
    Defn E (fun x p => ∃ y, R x y ∧ IsOrderedPair E p x y) := by
  obtain ⟨n, φ, v, h⟩ := hR
  have key : Enc (α := Fin (n + 2)) E E
      (fun w => ∃ y, Satisfies E φ (Fin.cons (w 0) (Fin.cons y (w ∘ (Fin.succ ∘ Fin.succ)))) ∧
        IsOrderedPair E (w 1) (w 0) y)
      (fun w => ∃ y, Satisfies E φ (Fin.cons (w 0) (Fin.cons y (w ∘ (Fin.succ ∘ Fin.succ)))) ∧
        IsOrderedPair E (w 1) (w 0) y) := by
    apply enc_ex
    apply enc_and
    · exact enc_sat_cons₂ φ (.inl 0) (.inr ()) (Sum.inl ∘ (Fin.succ ∘ Fin.succ))
    · unfold IsOrderedPair IsPair
      repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff | apply enc_and |
        apply enc_all | apply enc_ex
  obtain ⟨m, ψ, u, hψ⟩ := defn_of_enc key v
  refine ⟨m, ψ, u, fun x p => (hψ x p).trans (exists_congr fun y => and_congr_left' ?_)⟩
  exact h x y
theorem exists_injection (hM : ModelsZF E) {R : M → M → Prop} (hR : Defn E R) {a b : M}
    (htot : ∀ x, E x a → ∃ y, E y b ∧ R x y)
    (huniq : ∀ x y y', E x a → R x y → R x y' → y = y')
    (hinj : ∀ x x' y, E x a → E x' a → R x y → R x' y → x = x') :
    ∃ f, IsInjection E f a b ∧ ∀ x y, Related E f x y ↔ E x a ∧ R x y := by
  obtain ⟨f, hf⟩ := image_exists hM (defn_graph hR) a (by
    intro x hx
    obtain ⟨y, _, hy⟩ := htot x hx
    obtain ⟨p, hp⟩ := op_exists hM x y
    refine ⟨p, ⟨y, hy, hp⟩, ?_⟩
    rintro q ⟨y', hy', hq⟩
    obtain rfl := huniq x y y' hx hy hy'
    exact op_unique hM hq hp)
  have hrel : ∀ x y, Related E f x y ↔ E x a ∧ R x y := by
    intro x y
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain ⟨x', hx', y', hy', hp'⟩ := (hf p).1 hpf
      obtain ⟨rfl, rfl⟩ := op_inj hp hp'
      exact ⟨hx', hy'⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨p, hp⟩ := op_exists hM x y
      exact ⟨p, hp, (hf p).2 ⟨x, hx, y, hy, hp⟩⟩
  refine ⟨f, ⟨⟨?_, ?_⟩, ?_, ?_⟩, hrel⟩
  · intro p hp
    obtain ⟨x, hx, y, _, h⟩ := (hf p).1 hp
    exact ⟨x, y, hx, h⟩
  · intro x hx
    obtain ⟨y, _, hy⟩ := htot x hx
    exact ⟨y, (hrel x y).2 ⟨hx, hy⟩, fun y' h => huniq x y' y hx ((hrel x y').1 h).2 hy⟩
  · intro x y h
    obtain ⟨hx, hy⟩ := (hrel x y).1 h
    obtain ⟨y', hb, hy'⟩ := htot x hx
    exact huniq x y y' hx hy hy' ▸ hb
  · intro x x' y h h'
    exact hinj x x' y ((hrel x y).1 h).1 ((hrel x' y).1 h').1 ((hrel x y).1 h).2 ((hrel x' y).1 h').2
theorem inj_dom {f a b x y : M} (h : IsInjection E f a b) (hx : Related E f x y) : E x a := by
  obtain ⟨p, hp, hpf⟩ := hx
  obtain ⟨x', y', hx', hp'⟩ := h.1.1 p hpf
  exact (op_inj hp hp').1 ▸ hx'
theorem inj_fun {f a b x y y' : M} (h : IsInjection E f a b) (hy : Related E f x y)
    (hy' : Related E f x y') : y = y' :=
  (h.1.2 x (inj_dom h hy)).unique hy hy'
theorem inj_tot {f a b x : M} (h : IsInjection E f a b) (hx : E x a) :
    ∃ y, Related E f x y ∧ E y b := by
  obtain ⟨y, hy, _⟩ := h.1.2 x hx
  exact ⟨y, hy, h.2.1 x y hy⟩
private theorem defn_eq : Defn E (fun x y => x = y) :=
  defn_of_enc (n := 0) (P := fun w => w 0 = w 1) (enc_eq 0 1) Fin.elim0
theorem inclusion (hM : ModelsZF E) {a b : M} (h : IsSubset E a b) :
    ∃ f, IsInjection E f a b ∧ ∀ x y, Related E f x y ↔ E x a ∧ x = y :=
  exists_injection hM defn_eq (fun x hx => ⟨x, h x hx, rfl⟩) (fun _ _ _ _ h h' => h.symm.trans h')
    (fun _ _ _ _ _ h h' => h.trans h'.symm)
theorem cardLE_of_subset (hM : ModelsZF E) {a b : M} (h : IsSubset E a b) : CardLE E a b :=
  let ⟨f, hf, _⟩ := inclusion hM h
  ⟨f, hf⟩
theorem cardLE_refl (hM : ModelsZF E) (a : M) : CardLE E a a :=
  cardLE_of_subset hM fun _ h => h
theorem cardLE_trans (hM : ModelsZF E) {a b c : M} (h : CardLE E a b) (h' : CardLE E b c) :
    CardLE E a c := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  have hd : Defn E (fun x z => ∃ y, Related E f x y ∧ Related E g y z) := by
    refine defn_of_enc (n := 2)
      (P := fun w => ∃ y, Related E (w 2) (w 0) y ∧ Related E (w 3) y (w 1)) ?_ ![f, g]
    unfold Related IsOrderedPair IsPair
    repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff | apply enc_and |
      apply enc_all | apply enc_ex
  refine (exists_injection hM hd (a := a) (b := c) ?_ ?_ ?_).imp fun _ h => h.1
  · intro x hx
    obtain ⟨y, hy, hyb⟩ := inj_tot hf hx
    obtain ⟨z, hz, hzc⟩ := inj_tot hg hyb
    exact ⟨z, hzc, y, hy, hz⟩
  · rintro x z z' _ ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩
    obtain rfl := inj_fun hf hy hy'
    exact inj_fun hg hz hz'
  · rintro x x' z _ _ ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩
    obtain rfl := hg.2.2 _ _ _ hz hz'
    exact hf.2.2 _ _ _ hy hy'
end Models
namespace WOrd
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-489972.lean (via LTS Wiki) (Apache-2.0)
universe u
abbrev ZLang : FirstOrder.Language.{0,0} := setLanguage
abbrev interpretation {M : Type u} (E : M → M → Prop) : ZLang.Structure M := setStructure E
def realizes {M : Type u} (E : M → M → Prop) {n k : ℕ}
    (φ : ZLang.BoundedFormula (Fin n) k) (p : Fin n → M) (v : Fin k → M) : Prop :=
  @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) (Fin n) k φ p v
section Definitions
variable {M : Type u} (E : M → M → Prop)
def sub (a b : M) : Prop := ∀ x, E x a → E x b
def powers (a b : M) : Prop := ∀ x, E x b ↔ sub E x a
def empty (a : M) : Prop := ∀ x, ¬ E x a
def upair (a b c : M) : Prop := ∀ x, E x c ↔ x = a ∨ x = b
def successor (a b : M) : Prop := ∀ x, E x b ↔ E x a ∨ x = a
def modelsZF : Prop :=
  Nonempty M ∧
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, empty E a) ∧
  (∀ a b, ∃ c, upair E a b c) ∧
  (∀ a, ∃ b, ∀ x, E x b ↔ ∃ z, E z a ∧ E x z) ∧
  (∀ a, ∃ b, powers E a b) ∧
  (∃ a, (∃ z, empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, successor E x y ∧ E y a) ∧
  (∀ a, (∃ x, E x a) → ∃ b, E b a ∧ ∀ x, E x a → ¬ E x b) ∧
  (∀ (n : ℕ) (φ : ZLang.BoundedFormula (Fin n) 1) (p : Fin n → M) (a : M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ realizes E φ p ![x]) ∧
  (∀ (n : ℕ) (φ : ZLang.BoundedFormula (Fin n) 2) (p : Fin n → M) (a : M),
    (∀ x, E x a → ∃! y, realizes E φ p ![x,y]) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ realizes E φ p ![x,y])
def pair (a b t : M) : Prop :=
  ∃ s d, upair E a a s ∧ upair E a b d ∧ upair E s d t
def val (f a b : M) : Prop := ∃ t, E t f ∧ pair E a b t
def graph (f a : M) : Prop :=
  (∀ x, E x a → ∃! y, val E f x y) ∧
  (∀ t, E t f → ∃ x y, E x a ∧ pair E x y t)
def injects (a b : M) : Prop :=
  ∃ f, graph E f a ∧ (∀ x y, val E f x y → E y b) ∧
    ∀ x x' y, val E f x y → val E f x' y → x = x'
def ordinal (a : M) : Prop :=
  (∀ x, E x a → sub E x a) ∧
  (∀ x y z, E x a → E y a → E z a → E x y → E y z → E x z) ∧
  (∀ x y, E x a → E y a → E x y ∨ x = y ∨ E y x)
end Definitions
section Definability
variable {M : Type u} (E : M → M → Prop)
private def mapTerm {α β : Type} (f : α → β) : ZLang.Term α → ZLang.Term β
  | .var x => .var (f x)
  | .func fn _ => nomatch fn
private lemma realize_mapTerm {α β : Type} (f : α → β) (g : β → M) (t : ZLang.Term α) :
    @FirstOrder.Language.Term.realize ZLang M (interpretation E) β g (mapTerm f t) =
    @FirstOrder.Language.Term.realize ZLang M (interpretation E) α (g ∘ f) t := by
  cases t with
  | var x => rfl
  | func fn _ => exact nomatch fn
private def mapBF {α β : Type} : ∀ {k m : ℕ}, (α → β) → (Fin k → Fin m) →
    ZLang.BoundedFormula α k → ZLang.BoundedFormula β m
  | _, _, _, _, .falsum => .falsum
  | _, _, fp, fv, .equal t₁ t₂ =>
      .equal (mapTerm (Sum.map fp fv) t₁) (mapTerm (Sum.map fp fv) t₂)
  | _, _, fp, fv, .rel r ts =>
      .rel r (fun i => mapTerm (Sum.map fp fv) (ts i))
  | _, _, fp, fv, .imp φ ψ => .imp (mapBF fp fv φ) (mapBF fp fv ψ)
  | _, _, fp, fv, .all φ =>
      .all (mapBF fp (Fin.snoc (Fin.castSucc ∘ fv) (Fin.last _)) φ)
private lemma realize_mapBF {α β : Type} {k m : ℕ} (fp : α → β) (fv : Fin k → Fin m)
    (φ : ZLang.BoundedFormula α k) (p : β → M) (v : Fin m → M) :
    @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) β m
      (mapBF fp fv φ) p v ↔
    @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) α k
      φ (p ∘ fp) (v ∘ fv) := by
  let _ : ZLang.Structure M := interpretation E
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
      change (mapTerm (Sum.map fp fv) t₁).realize (Sum.elim p v) =
             (mapTerm (Sum.map fp fv) t₂).realize (Sum.elim p v) ↔
             t₁.realize (Sum.elim (p ∘ fp) (v ∘ fv)) =
             t₂.realize (Sum.elim (p ∘ fp) (v ∘ fv))
      have heq : Sum.elim p v ∘ Sum.map fp fv = Sum.elim (p ∘ fp) (v ∘ fv) := by
        ext x; cases x <;> rfl
      rw [realize_mapTerm E, realize_mapTerm E, heq]
  | rel r ts =>
      cases r
      change E ((mapTerm (Sum.map fp fv) (ts 0)).realize (Sum.elim p v))
               ((mapTerm (Sum.map fp fv) (ts 1)).realize (Sum.elim p v)) ↔
             E ((ts 0).realize (Sum.elim (p ∘ fp) (v ∘ fv)))
               ((ts 1).realize (Sum.elim (p ∘ fp) (v ∘ fv)))
      have heq : Sum.elim p v ∘ Sum.map fp fv = Sum.elim (p ∘ fp) (v ∘ fv) := by
        ext x; cases x <;> rfl
      rw [realize_mapTerm E, realize_mapTerm E, heq]
  | imp φ ψ ih₁ ih₂ =>
      exact imp_congr (ih₁ fv v) (ih₂ fv v)
  | all φ ih =>
      refine forall_congr' (fun a => ?_)
      have hcomp : Fin.snoc v a ∘ Fin.snoc (Fin.castSucc ∘ fv) (Fin.last _) = Fin.snoc (v ∘ fv) a := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Function.comp]
      simpa [hcomp] using ih (Fin.snoc (Fin.castSucc ∘ fv) (Fin.last _)) (Fin.snoc v a)
def Definable (k : ℕ) (P : (Fin k → M) → Prop) : Prop :=
  ∃ (n : ℕ) (φ : ZLang.BoundedFormula (Fin n) k) (p : Fin n → M),
    ∀ v, realizes E φ p v ↔ P v
variable {E}
lemma Definable.iff {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (h : ∀ v, P v ↔ Q v) : Definable E k Q := by
  rcases hP with ⟨n, φ, p, hφ⟩
  exact ⟨n, φ, p, fun v => (hφ v).trans (h v)⟩
lemma Definable.comp {k m : ℕ} {P : (Fin k → M) → Prop} (σ : Fin k → Fin m)
    (hP : Definable E k P) : Definable E m (fun v => P (v ∘ σ)) := by
  rcases hP with ⟨n, φ, p, hφ⟩
  refine ⟨n, mapBF id σ φ, p, fun v => ?_⟩
  rw [realizes, realize_mapBF]
  exact hφ (v ∘ σ)
lemma Definable.false (k : ℕ) : Definable E k (fun _ => False) :=
  ⟨0, .falsum, Fin.elim0, fun _ => Iff.rfl⟩
lemma Definable.true (k : ℕ) : Definable E k (fun _ => True) :=
  ⟨0, .imp .falsum .falsum, Fin.elim0, fun _ => by simp [realizes, FirstOrder.Language.BoundedFormula.Realize]⟩
lemma Definable.mem {k : ℕ} (i j : Fin k) : Definable E k (fun v => E (v i) (v j)) :=
  ⟨0, .rel MemSymbol.mem ![.var (.inr i), .var (.inr j)], Fin.elim0, fun _ => Iff.rfl⟩
lemma Definable.eq {k : ℕ} (i j : Fin k) : Definable E k (fun v => v i = v j) :=
  ⟨0, .equal (.var (.inr i)) (.var (.inr j)), Fin.elim0, fun _ => Iff.rfl⟩
lemma Definable.const_eq {k : ℕ} (i : Fin k) (c : M) : Definable E k (fun v => v i = c) :=
  ⟨1, .equal (.var (.inr i)) (.var (.inl 0)), ![c], fun _ => Iff.rfl⟩
lemma Definable.const_mem_l {k : ℕ} (c : M) (i : Fin k) : Definable E k (fun v => E c (v i)) :=
  ⟨1, .rel MemSymbol.mem ![.var (.inl 0), .var (.inr i)], ![c], fun _ => Iff.rfl⟩
lemma Definable.const_mem_r {k : ℕ} (i : Fin k) (c : M) : Definable E k (fun v => E (v i) c) :=
  ⟨1, .rel MemSymbol.mem ![.var (.inr i), .var (.inl 0)], ![c], fun _ => Iff.rfl⟩
lemma Definable.imp {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v → Q v) := by
  rcases hP with ⟨n₁, φ₁, p₁, h₁⟩
  rcases hQ with ⟨n₂, φ₂, p₂, h₂⟩
  let p : Fin (n₁ + n₂) → M := Fin.append p₁ p₂
  let φ₁' := mapBF (Fin.castAdd n₂) id φ₁
  let φ₂' := mapBF (Fin.natAdd n₁) id φ₂
  refine ⟨n₁ + n₂, .imp φ₁' φ₂', p, fun v => ?_⟩
  change (@FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) _ _ φ₁' p v →
          @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) _ _ φ₂' p v) ↔
         (P v → Q v)
  simp only [φ₁', φ₂', realize_mapBF]
  have hp1 : p ∘ Fin.castAdd n₂ = p₁ := by ext i; simp [p]
  have hp2 : p ∘ Fin.natAdd n₁ = p₂ := by ext i; simp [p]
  rw [hp1, hp2]
  exact imp_congr (h₁ v) (h₂ v)
lemma Definable.not {k : ℕ} {P : (Fin k → M) → Prop}
    (hP : Definable E k P) : Definable E k (fun v => ¬ P v) :=
  hP.imp (Definable.false k)
lemma Definable.and {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v ∧ Q v) :=
  (hP.imp hQ.not).not.iff (fun _ => by tauto)
lemma Definable.or {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v ∨ Q v) :=
  (hP.not.imp hQ).iff (fun _ => by tauto)
lemma Definable.biimp {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v ↔ Q v) :=
  ((hP.imp hQ).and (hQ.imp hP)).iff (fun _ => by tauto)
lemma Definable.all {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) : Definable E k (fun v => ∀ x, P (Fin.snoc v x)) := by
  rcases hP with ⟨n, φ, p, hφ⟩
  refine ⟨n, .all φ, p, fun v => ?_⟩
  exact forall_congr' (fun x => hφ (Fin.snoc v x))
lemma Definable.ex {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) : Definable E k (fun v => ∃ x, P (Fin.snoc v x)) :=
  (hP.not.all.not).iff (fun _ => by push Not; rfl)
lemma Definable.fixLast {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) (c : M) : Definable E k (fun v => P (Fin.snoc v c)) := by
  have h := (Definable.const_eq (Fin.last k) c).and hP
  refine h.ex.iff (fun v => ?_)
  constructor
  · rintro ⟨x, hx, hPx⟩
    have hxc : x = c := by simpa using hx
    rwa [hxc] at hPx
  · intro hPc
    exact ⟨c, by simp, hPc⟩
lemma Definable.exUnique {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) : Definable E k (fun v => ∃! x, P (Fin.snoc v x)) := by
  have h1 : Definable E (k + 1) (fun v => P v ∧ ∀ y, P (Fin.snoc (Fin.init v) y) → y = v (Fin.last k)) := by
    refine hP.and ?_
    have hPy : Definable E (k + 2) (fun w => P (Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (k + 1))))) := by
      let σ : Fin (k + 1) → Fin (k + 2) :=
        Fin.snoc (fun i : Fin k => (i.castSucc).castSucc) (Fin.last (k + 1))
      refine (hP.comp σ).iff (fun w => ?_)
      have hcomp : w ∘ σ = Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (k + 1))) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [σ]
        · intro j; simp [σ, Fin.init]
      rw [hcomp]
    have heq : Definable E (k + 2) (fun w => w (Fin.last (k + 1)) = w ((Fin.last k).castSucc)) :=
      Definable.eq (Fin.last (k + 1)) ((Fin.last k).castSucc)
    refine (hPy.imp heq).all.iff (fun v => ?_)
    refine forall_congr' (fun y => ?_)
    have hinit : Fin.init (Fin.snoc (α := fun _ => M) v y) = v := by ext i; simp [Fin.init]
    simp [hinit]
  refine h1.ex.iff (fun v => ?_)
  constructor
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, hx, fun y hy => by
      have hinit : Fin.init (Fin.snoc (α := fun _ => M) v x) = v := by ext i; simp [Fin.init]
      have := huniq y (by rwa [hinit])
      simpa using this⟩
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, hx, fun y hy => by
      have hinit : Fin.init (Fin.snoc (α := fun _ => M) v x) = v := by ext i; simp [Fin.init]
      rw [hinit] at hy
      simpa using huniq y hy⟩
lemma Definable.rel1 {k : ℕ} {P : M → Prop}
    (hP : Definable E 1 (fun v => P (v 0))) (i : Fin k) :
    Definable E k (fun v => P (v i)) :=
  (hP.comp ![i]).iff (fun _ => by simp [Function.comp])
lemma Definable.rel2 {k : ℕ} {R : M → M → Prop}
    (hR : Definable E 2 (fun v => R (v 0) (v 1))) (i j : Fin k) :
    Definable E k (fun v => R (v i) (v j)) :=
  (hR.comp ![i, j]).iff (fun _ => by simp [Function.comp])
lemma Definable.rel3 {k : ℕ} {R : M → M → M → Prop}
    (hR : Definable E 3 (fun v => R (v 0) (v 1) (v 2))) (i j l : Fin k) :
    Definable E k (fun v => R (v i) (v j) (v l)) :=
  (hR.comp ![i, j, l]).iff (fun _ => by simp [Function.comp])
lemma Definable.rel4 {k : ℕ} {R : M → M → M → M → Prop}
    (hR : Definable E 4 (fun v => R (v 0) (v 1) (v 2) (v 3))) (i₁ i₂ i₃ i₄ : Fin k) :
    Definable E k (fun v => R (v i₁) (v i₂) (v i₃) (v i₄)) :=
  (hR.comp ![i₁, i₂, i₃, i₄]).iff (fun _ => by simp [Function.comp])
end Definability
section BasicZF
variable {M : Type u} {E : M → M → Prop}
lemma zf_ext (hZF : modelsZF E) {a b : M} (h : ∀ x, E x a ↔ E x b) : a = b :=
  hZF.2.1 a b h
lemma zf_exists_empty (hZF : modelsZF E) : ∃ a, empty E a := hZF.2.2.1
lemma zf_exists_upair (hZF : modelsZF E) (a b : M) : ∃ c, upair E a b c := hZF.2.2.2.1 a b
lemma zf_exists_union (hZF : modelsZF E) (a : M) : ∃ b, ∀ x, E x b ↔ ∃ z, E z a ∧ E x z :=
  hZF.2.2.2.2.1 a
lemma zf_exists_powers (hZF : modelsZF E) (a : M) : ∃ b, powers E a b := hZF.2.2.2.2.2.1 a
lemma zf_exists_inf (hZF : modelsZF E) :
    ∃ a, (∃ z, empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, successor E x y ∧ E y a :=
  hZF.2.2.2.2.2.2.1
lemma zf_reg (hZF : modelsZF E) {a : M} (hne : ∃ x, E x a) :
    ∃ b, E b a ∧ ∀ x, E x a → ¬ E x b :=
  hZF.2.2.2.2.2.2.2.1 a hne
lemma zf_sep (hZF : modelsZF E) (P : M → Prop)
    (hP : Definable E 1 (fun v => P (v 0))) (a : M) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  rcases hP with ⟨n, φ, p, hφ⟩
  obtain ⟨b, hb⟩ := hZF.2.2.2.2.2.2.2.2.1 n φ p a
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => hφ ![x])⟩
lemma zf_repl (hZF : modelsZF E) (R : M → M → Prop)
    (hR : Definable E 2 (fun v => R (v 0) (v 1))) (a : M)
    (hfun : ∀ x, E x a → ∃! y, R x y) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  rcases hR with ⟨n, φ, p, hφ⟩
  obtain ⟨b, hb⟩ := hZF.2.2.2.2.2.2.2.2.2 n φ p a (fun x hx => by
    obtain ⟨y, hy, huniq⟩ := hfun x hx
    exact ⟨y, (hφ ![x, y]).mpr hy, fun y' hy' => huniq y' ((hφ ![x, y']).mp hy')⟩)
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => hφ ![x, y])⟩
lemma def_sub : Definable E 2 (fun v => sub E (v 0) (v 1)) := by
  have h : Definable E 3 (fun v => E (v 2) (v 0) → E (v 2) (v 1)) :=
    (Definable.mem 2 0).imp (Definable.mem 2 1)
  exact h.all.iff (fun v => by simp [sub, Fin.snoc])
lemma def_upair : Definable E 3 (fun v => upair E (v 0) (v 1) (v 2)) := by
  have h : Definable E 4 (fun v => E (v 3) (v 2) ↔ v 3 = v 0 ∨ v 3 = v 1) :=
    (Definable.mem 3 2).biimp ((Definable.eq 3 0).or (Definable.eq 3 1))
  exact h.all.iff (fun v => by simp [upair, Fin.snoc]; rfl)
lemma def_pair : Definable E 3 (fun v => pair E (v 0) (v 1) (v 2)) := by
  have h : Definable E 5 (fun v => upair E (v 0) (v 0) (v 3) ∧ upair E (v 0) (v 1) (v 4) ∧ upair E (v 3) (v 4) (v 2)) :=
    (def_upair.rel3 0 0 3).and ((def_upair.rel3 0 1 4).and (def_upair.rel3 3 4 2))
  exact h.ex.ex.iff (fun v => by simp [pair, Fin.snoc]; rfl)
lemma def_val : Definable E 3 (fun v => val E (v 0) (v 1) (v 2)) := by
  have h : Definable E 4 (fun v => E (v 3) (v 0) ∧ pair E (v 1) (v 2) (v 3)) :=
    (Definable.mem 3 0).and (def_pair.rel3 1 2 3)
  exact h.ex.iff (fun v => by simp [val, Fin.snoc]; rfl)
lemma def_graph : Definable E 2 (fun v => graph E (v 0) (v 1)) := by
  have h1 : Definable E 2 (fun v => ∀ x, E x (v 1) → ∃! y, val E (v 0) x y) := by
    have inner : Definable E 3 (fun w => E (w 2) (w 1) → ∃! y, val E (w 0) (w 2) y) := by
      refine (Definable.mem 2 1).imp ?_
      have hval : Definable E 4 (fun u => val E (u 0) (u 2) (u 3)) := def_val.rel3 0 2 3
      exact hval.exUnique.iff (fun w => by simp [Fin.snoc]; rfl)
    exact inner.all.iff (fun v => by simp [Fin.snoc])
  have h2 : Definable E 2 (fun v => ∀ t, E t (v 0) → ∃ x, ∃ y, E x (v 1) ∧ pair E x y t) := by
    have inner : Definable E 5 (fun u => E (u 3) (u 1) ∧ pair E (u 3) (u 4) (u 2)) :=
      (Definable.mem 3 1).and (def_pair.rel3 3 4 2)
    have h2' : Definable E 3 (fun w => E (w 2) (w 0) → ∃ x, ∃ y, E x (w 1) ∧ pair E x y (w 2)) :=
      (Definable.mem 2 0).imp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))
    exact h2'.all.iff (fun v => by simp [Fin.snoc])
  exact (h1.and h2).iff (fun v => by simp [graph])
lemma def_ordinal : Definable E 1 (fun v => ordinal E (v 0)) := by
  have h1 : Definable E 1 (fun v => ∀ x, E x (v 0) → sub E x (v 0)) :=
    ((Definable.mem 1 0).imp (def_sub.rel2 1 0)).all.iff (fun v => by simp [Fin.snoc])
  have h2 : Definable E 1 (fun v => ∀ x, ∀ y, ∀ z, E x (v 0) → E y (v 0) → E z (v 0) → E x y → E y z → E x z) := by
    have inner : Definable E 4 (fun u => E (u 1) (u 0) → E (u 2) (u 0) → E (u 3) (u 0) → E (u 1) (u 2) → E (u 2) (u 3) → E (u 1) (u 3)) :=
      (Definable.mem 1 0).imp ((Definable.mem 2 0).imp ((Definable.mem 3 0).imp
        ((Definable.mem 1 2).imp ((Definable.mem 2 3).imp (Definable.mem 1 3)))))
    exact inner.all.all.all.iff (fun v => by simp [Fin.snoc])
  have h3 : Definable E 1 (fun v => ∀ x, ∀ y, E x (v 0) → E y (v 0) → E x y ∨ x = y ∨ E y x) := by
    have inner : Definable E 3 (fun u => E (u 1) (u 0) → E (u 2) (u 0) → E (u 1) (u 2) ∨ u 1 = u 2 ∨ E (u 2) (u 1)) :=
      (Definable.mem 1 0).imp ((Definable.mem 2 0).imp
        ((Definable.mem 1 2).or ((Definable.eq 1 2).or (Definable.mem 2 1))))
    exact inner.all.all.iff (fun v => by simp [Fin.snoc])
  exact (h1.and (h2.and h3)).iff (fun v => by simp [ordinal])
noncomputable def emp (hZF : modelsZF E) : M := (zf_exists_empty hZF).choose
lemma emp_spec (hZF : modelsZF E) : ∀ x, ¬ E x (emp hZF) := (zf_exists_empty hZF).choose_spec
noncomputable def up (hZF : modelsZF E) (a b : M) : M := (zf_exists_upair hZF a b).choose
lemma mem_up (hZF : modelsZF E) {a b x : M} : E x (up hZF a b) ↔ x = a ∨ x = b :=
  (zf_exists_upair hZF a b).choose_spec x
noncomputable def sng (hZF : modelsZF E) (a : M) : M := up hZF a a
lemma mem_sng (hZF : modelsZF E) {a x : M} : E x (sng hZF a) ↔ x = a := by
  rw [sng, mem_up hZF, or_self]
noncomputable def pr (hZF : modelsZF E) (a b : M) : M := up hZF (sng hZF a) (up hZF a b)
lemma pr_pair (hZF : modelsZF E) (a b : M) : pair E a b (pr hZF a b) :=
  ⟨sng hZF a, up hZF a b, fun _ => mem_up hZF, fun _ => mem_up hZF, fun _ => mem_up hZF⟩
lemma pair_eq (hZF : modelsZF E) {a b t : M} (h : pair E a b t) : t = pr hZF a b := by
  rcases h with ⟨s, d, hs, hd, ht⟩
  have hs' : s = sng hZF a := zf_ext hZF (fun x => (hs x).trans (mem_up hZF).symm)
  have hd' : d = up hZF a b := zf_ext hZF (fun x => (hd x).trans (mem_up hZF).symm)
  subst hs'; subst hd'
  exact zf_ext hZF (fun x => (ht x).trans (mem_up hZF).symm)
lemma pair_iff (hZF : modelsZF E) {a b t : M} : pair E a b t ↔ t = pr hZF a b :=
  ⟨pair_eq hZF, fun h => h ▸ pr_pair hZF a b⟩
lemma pair_inj (hZF : modelsZF E) {a b a' b' : M} (h : pr hZF a b = pr hZF a' b') :
    a = a' ∧ b = b' := by
  have h1 : E (sng hZF a) (pr hZF a' b') := h ▸ (mem_up hZF).mpr (Or.inl rfl)
  have h2 : E (up hZF a b) (pr hZF a' b') := h ▸ (mem_up hZF).mpr (Or.inr rfl)
  have h3 : E (sng hZF a') (pr hZF a b) := h.symm ▸ (mem_up hZF).mpr (Or.inl rfl)
  have h4 : E (up hZF a' b') (pr hZF a b) := h.symm ▸ (mem_up hZF).mpr (Or.inr rfl)
  rw [pr, mem_up hZF] at h1 h2 h3 h4
  have ha : a = a' := by
    rcases h1 with h1 | h1
    · have : E a (sng hZF a') := h1 ▸ (mem_sng hZF).mpr rfl
      exact (mem_sng hZF).mp this
    · have : E a' (sng hZF a) := h1.symm ▸ (mem_up hZF).mpr (Or.inl rfl)
      exact ((mem_sng hZF).mp this).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases h2 with h2 | h2
  · have hb : b = a := by
      have : E b (sng hZF a) := h2 ▸ (mem_up hZF).mpr (Or.inr rfl)
      exact (mem_sng hZF).mp this
    subst hb
    rcases h4 with h4 | h4
    · have : E b' (sng hZF b) := h4 ▸ (mem_up hZF).mpr (Or.inr rfl)
      exact ((mem_sng hZF).mp this).symm
    · have : E b' (up hZF b b) := h4 ▸ (mem_up hZF).mpr (Or.inr rfl)
      rw [mem_up hZF, or_self] at this; exact this.symm
  · have : E b (up hZF a b') := h2 ▸ (mem_up hZF).mpr (Or.inr rfl)
    rw [mem_up hZF] at this
    rcases this with rfl | rfl
    · have : E b' (up hZF b b) := h2.symm ▸ (mem_up hZF).mpr (Or.inr rfl)
      rw [mem_up hZF, or_self] at this; exact this.symm
    · rfl
lemma val_iff (hZF : modelsZF E) {f a b : M} : val E f a b ↔ E (pr hZF a b) f := by
  constructor
  · rintro ⟨t, ht, hp⟩; rwa [pair_eq hZF hp] at ht
  · intro h; exact ⟨pr hZF a b, h, pr_pair hZF a b⟩
noncomputable def un (hZF : modelsZF E) (a : M) : M := (zf_exists_union hZF a).choose
lemma mem_un (hZF : modelsZF E) {a x : M} : E x (un hZF a) ↔ ∃ z, E z a ∧ E x z :=
  (zf_exists_union hZF a).choose_spec x
noncomputable def bun (hZF : modelsZF E) (a b : M) : M := un hZF (up hZF a b)
lemma mem_bun (hZF : modelsZF E) {a b x : M} : E x (bun hZF a b) ↔ E x a ∨ E x b := by
  rw [bun, mem_un hZF]
  constructor
  · rintro ⟨z, hz, hx⟩; rw [mem_up hZF] at hz; rcases hz with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
  · rintro (h | h)
    · exact ⟨a, (mem_up hZF).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (mem_up hZF).mpr (Or.inr rfl), h⟩
noncomputable def pow (hZF : modelsZF E) (a : M) : M := (zf_exists_powers hZF a).choose
lemma mem_pow (hZF : modelsZF E) {a x : M} : E x (pow hZF a) ↔ sub E x a :=
  (zf_exists_powers hZF a).choose_spec x
noncomputable def suc (hZF : modelsZF E) (a : M) : M := bun hZF a (sng hZF a)
lemma mem_suc (hZF : modelsZF E) {a x : M} : E x (suc hZF a) ↔ E x a ∨ x = a := by
  rw [suc, mem_bun hZF, mem_sng hZF]
lemma suc_successor (hZF : modelsZF E) (a : M) : successor E a (suc hZF a) :=
  fun _ => mem_suc hZF
lemma zf_exists_cart (hZF : modelsZF E) (a b : M) :
    ∃ c, ∀ t, E t c ↔ ∃ x y, E x a ∧ E y b ∧ t = pr hZF x y := by
  let P : M → Prop := fun t => ∃ x, ∃ y, E x a ∧ E y b ∧ pair E x y t
  have hP : Definable E 1 (fun v => P (v 0)) := by
    have inner : Definable E 3 (fun w => E (w 1) a ∧ E (w 2) b ∧ pair E (w 1) (w 2) (w 0)) :=
      (Definable.const_mem_r 1 a).and ((Definable.const_mem_r 2 b).and (def_pair.rel3 1 2 0))
    exact inner.ex.ex.iff (fun v => by simp [P, Fin.snoc])
  obtain ⟨c, hc⟩ := zf_sep hZF P hP (pow hZF (pow hZF (bun hZF a b)))
  refine ⟨c, fun t => ?_⟩
  rw [hc]
  constructor
  · rintro ⟨_, x, y, hx, hy, hp⟩
    exact ⟨x, y, hx, hy, pair_eq hZF hp⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨?_, x, y, hx, hy, pr_pair hZF x y⟩
    rw [mem_pow hZF]
    intro u hu
    rw [pr, mem_up hZF] at hu
    rw [mem_pow hZF]
    intro z hz
    rcases hu with rfl | rfl
    · rw [mem_sng hZF] at hz; subst hz; exact (mem_bun hZF).mpr (Or.inl hx)
    · rw [mem_up hZF] at hz; rcases hz with rfl | rfl
      · exact (mem_bun hZF).mpr (Or.inl hx)
      · exact (mem_bun hZF).mpr (Or.inr hy)
noncomputable def cart (hZF : modelsZF E) (a b : M) : M := (zf_exists_cart hZF a b).choose
lemma mem_cart (hZF : modelsZF E) {a b t : M} :
    E t (cart hZF a b) ↔ ∃ x y, E x a ∧ E y b ∧ t = pr hZF x y :=
  (zf_exists_cart hZF a b).choose_spec t
lemma pr_mem_cart (hZF : modelsZF E) {a b x y : M} (hx : E x a) (hy : E y b) :
    E (pr hZF x y) (cart hZF a b) :=
  (mem_cart hZF).mpr ⟨x, y, hx, hy, rfl⟩
lemma zf_repl_graph (hZF : modelsZF E) (R : M → M → Prop)
    (hR : Definable E 2 (fun v => R (v 0) (v 1))) (a : M)
    (hfun : ∀ x, E x a → ∃! y, R x y) :
    ∃ f, graph E f a ∧ ∀ x y, val E f x y ↔ E x a ∧ R x y := by
  let R' : M → M → Prop := fun x t => ∃ y, R x y ∧ pair E x y t
  have hR' : Definable E 2 (fun v => R' (v 0) (v 1)) := by
    have inner : Definable E 3 (fun w => R (w 0) (w 2) ∧ pair E (w 0) (w 2) (w 1)) :=
      (hR.rel2 0 2).and (def_pair.rel3 0 2 1)
    exact inner.ex.iff (fun v => by simp [R', Fin.snoc])
  obtain ⟨f, hf⟩ := zf_repl hZF R' hR' a (fun x hx => by
    obtain ⟨y, hy, huniq⟩ := hfun x hx
    refine ⟨pr hZF x y, ⟨y, hy, pr_pair hZF x y⟩, ?_⟩
    rintro t ⟨y', hy', hp⟩
    rw [pair_eq hZF hp, huniq y' hy'])
  have hval : ∀ x y, val E f x y ↔ E x a ∧ R x y := by
    intro x y
    rw [val_iff hZF, hf]
    constructor
    · rintro ⟨x', hx', y', hy', hp⟩
      have hpeq := pair_eq hZF hp
      obtain ⟨rfl, rfl⟩ := pair_inj hZF hpeq
      exact ⟨hx', hy'⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x, hx, y, hy, pr_pair hZF x y⟩
  refine ⟨f, ⟨?_, ?_⟩, hval⟩
  · intro x hx
    obtain ⟨y, hy, huniq⟩ := hfun x hx
    exact ⟨y, (hval x y).mpr ⟨hx, hy⟩, fun y' hy' => huniq y' ((hval x y').mp hy').2⟩
  · intro t ht
    rw [hf] at ht
    rcases ht with ⟨x, hx, y, _, hp⟩
    exact ⟨x, y, hx, hp⟩
lemma graph_val_dom (hZF : modelsZF E) {f a x y : M} (hg : graph E f a) (hv : val E f x y) :
    E x a := by
  rcases hv with ⟨t, ht, hp⟩
  obtain ⟨x', y', hx', hp'⟩ := hg.2 t ht
  have heq : pr hZF x y = pr hZF x' y' := (pair_eq hZF hp).symm.trans (pair_eq hZF hp')
  obtain ⟨rfl, _⟩ := pair_inj hZF heq
  exact hx'
lemma graph_val_uniq (hZF : modelsZF E) {f a x y y' : M} (hg : graph E f a)
    (h1 : val E f x y) (h2 : val E f x y') : y = y' := by
  have hx := graph_val_dom hZF hg h1
  obtain ⟨z, _, huniq⟩ := hg.1 x hx
  exact (huniq y h1).trans (huniq y' h2).symm
lemma graph_ext (hZF : modelsZF E) {f g a : M} (hf : graph E f a) (hg : graph E g a)
    (h : ∀ x y, val E f x y ↔ val E g x y) : f = g := by
  refine zf_ext hZF (fun t => ⟨?_, ?_⟩)
  · intro ht
    obtain ⟨x, y, _, hp⟩ := hf.2 t ht
    have hv : val E f x y := ⟨t, ht, hp⟩
    rw [h, val_iff hZF] at hv
    rwa [pair_eq hZF hp]
  · intro ht
    obtain ⟨x, y, _, hp⟩ := hg.2 t ht
    have hv : val E g x y := ⟨t, ht, hp⟩
    rw [← h, val_iff hZF] at hv
    rwa [pair_eq hZF hp]
end BasicZF
section OrdinalsAndWO
variable {M : Type u} {E : M → M → Prop}
lemma E_irrefl (hZF : modelsZF E) (x : M) : ¬ E x x := by
  intro hxx
  obtain ⟨b, hb, hmin⟩ := zf_reg hZF (a := sng hZF x) ⟨x, (mem_sng hZF).mpr rfl⟩
  rw [mem_sng hZF] at hb; rw [hb] at hmin
  exact hmin x ((mem_sng hZF).mpr rfl) hxx
lemma E_asymm (hZF : modelsZF E) {x y : M} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨b, hb, hmin⟩ := zf_reg hZF (a := up hZF x y) ⟨x, (mem_up hZF).mpr (Or.inl rfl)⟩
  rw [mem_up hZF] at hb
  rcases hb with hb | hb
  · rw [hb] at hmin; exact hmin y ((mem_up hZF).mpr (Or.inr rfl)) hyx
  · rw [hb] at hmin; exact hmin x ((mem_up hZF).mpr (Or.inl rfl)) hxy
lemma ordinal_emp (hZF : modelsZF E) : ordinal E (emp hZF) :=
  ⟨fun _ h => (emp_spec hZF _ h).elim, fun _ _ _ h => (emp_spec hZF _ h).elim,
   fun _ _ h => (emp_spec hZF _ h).elim⟩
lemma ordinal_mem (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβα : E β α) :
    ordinal E β := by
  have hsub : sub E β α := hα.1 β hβα
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    have hxα := hsub x hx
    have hyα := hα.1 x hxα y hy
    rcases hα.2.2 y β hyα hβα with h | rfl | h
    · exact h
    · exfalso; exact E_irrefl hZF y (hα.2.1 y x y hyα hxα hyα hy hx)
    · exfalso; exact E_irrefl hZF β (hα.2.1 β y β hβα hyα hβα h (hα.2.1 y x β hyα hxα hβα hy hx))
  · intro x y z hx hy hz hxy hyz
    exact hα.2.1 x y z (hsub x hx) (hsub y hy) (hsub z hz) hxy hyz
  · intro x y hx hy
    exact hα.2.2 x y (hsub x hx) (hsub y hy)
lemma ordinal_suc (hZF : modelsZF E) {α : M} (hα : ordinal E α) : ordinal E (suc hZF α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    rw [mem_suc hZF] at hx ⊢
    rcases hx with hx | rfl
    · exact Or.inl (hα.1 x hx y hy)
    · exact Or.inl hy
  · intro x y z hx hy hz hxy hyz
    rw [mem_suc hZF] at hx hy hz
    rcases hz with hz | rfl
    · rcases hy with hy | rfl
      · rcases hx with hx | rfl
        · exact hα.2.1 x y z hx hy hz hxy hyz
        · exact (E_asymm hZF hxy hy).elim
      · exact (E_asymm hZF hz hyz).elim
    · rcases hy with hy | rfl
      · exact hα.1 y hy x hxy
      · exact hxy
  · intro x y hx hy
    rw [mem_suc hZF] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hα.2.2 x y hx hy
    · exact Or.inl hx
    · exact Or.inr (Or.inr hy)
    · exact Or.inr (Or.inl rfl)
lemma ordinal_sub_or_mem (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β)
    (hsub : sub E α β) (hne : α ≠ β) : E α β := by
  let P : M → Prop := fun x => ¬ E x α
  have hP : Definable E 1 (fun v => P (v 0)) := (Definable.const_mem_r 0 α).not
  obtain ⟨d, hd⟩ := zf_sep hZF P hP β
  have hdne : ∃ x, E x d := by
    by_contra h
    push Not at h
    apply hne
    refine zf_ext hZF (fun x => ⟨hsub x, fun hx => ?_⟩)
    by_contra hxα
    exact h x ((hd x).mpr ⟨hx, hxα⟩)
  obtain ⟨m, hm, hmin⟩ := zf_reg hZF hdne
  obtain ⟨hmβ, hmα⟩ := (hd m).mp hm
  have hmeq : m = α := by
    refine zf_ext hZF (fun x => ⟨?_, ?_⟩)
    · intro hxm
      have hxβ : E x β := hβ.1 m hmβ x hxm
      by_contra hxα
      exact hmin x ((hd x).mpr ⟨hxβ, hxα⟩) hxm
    · intro hxα
      have hxβ : E x β := hsub x hxα
      rcases hβ.2.2 x m hxβ hmβ with h | rfl | h
      · exact h
      · exact (hmα hxα).elim
      · exact (hmα (hα.1 x hxα m h)).elim
  rwa [← hmeq]
lemma ordinal_trichotomy (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β) :
    E α β ∨ α = β ∨ E β α := by
  let P : M → Prop := fun x => E x β
  have hP : Definable E 1 (fun v => P (v 0)) := Definable.const_mem_r 0 β
  obtain ⟨γ, hγ⟩ := zf_sep hZF P hP α
  have hγord : ordinal E γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨hxα, hxβ⟩ := (hγ x).mp hx
      exact (hγ y).mpr ⟨hα.1 x hxα y hy, hβ.1 x hxβ y hy⟩
    · intro x y z hx hy hz hxy hyz
      exact hα.2.1 x y z ((hγ x).mp hx).1 ((hγ y).mp hy).1 ((hγ z).mp hz).1 hxy hyz
    · intro x y hx hy
      exact hα.2.2 x y ((hγ x).mp hx).1 ((hγ y).mp hy).1
  have hγα : sub E γ α := fun x hx => ((hγ x).mp hx).1
  have hγβ : sub E γ β := fun x hx => ((hγ x).mp hx).2
  by_cases h1 : γ = α
  · subst h1
    by_cases h2 : γ = β
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (ordinal_sub_or_mem hZF hγord hβ hγβ h2)
  · by_cases h2 : γ = β
    · subst h2
      exact Or.inr (Or.inr (ordinal_sub_or_mem hZF hγord hα hγα h1))
    · exfalso
      have h3 := ordinal_sub_or_mem hZF hγord hα hγα h1
      have h4 := ordinal_sub_or_mem hZF hγord hβ hγβ h2
      exact E_irrefl hZF γ ((hγ γ).mpr ⟨h3, h4⟩)
lemma ordinal_sub_iff (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β) :
    sub E α β ↔ E α β ∨ α = β := by
  constructor
  · intro hsub
    by_cases h : α = β
    · exact Or.inr h
    · exact Or.inl (ordinal_sub_or_mem hZF hα hβ hsub h)
  · rintro (h | rfl)
    · exact hβ.1 α h
    · exact fun _ hx => hx
lemma ordinal_least (hZF : modelsZF E) {s : M} (hord : ∀ x, E x s → ordinal E x)
    (hne : ∃ x, E x s) : ∃! m, E m s ∧ ∀ x, E x s → m = x ∨ E m x := by
  obtain ⟨m, hm, hmin⟩ := zf_reg hZF hne
  refine ⟨m, ⟨hm, fun x hx => ?_⟩, ?_⟩
  · rcases ordinal_trichotomy hZF (hord m hm) (hord x hx) with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact (hmin x hx h).elim
  · rintro m' ⟨hm', hmin'⟩
    rcases hmin' m hm with rfl | h
    · rfl
    · exact (hmin m' hm' h).elim
lemma ordinal_un (hZF : modelsZF E) {s : M} (hord : ∀ x, E x s → ordinal E x) :
    ordinal E (un hZF s) := by
  have helem : ∀ x, E x (un hZF s) → ordinal E x := by
    intro x hx
    obtain ⟨z, hzs, hxz⟩ := (mem_un hZF).mp hx
    exact ordinal_mem hZF (hord z hzs) hxz
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨z, hzs, hxz⟩ := (mem_un hZF).mp hx
    exact (mem_un hZF).mpr ⟨z, hzs, (hord z hzs).1 x hxz y hy⟩
  · intro x y z hx hy hz hxy hyz
    have hzord := helem z hz
    exact hzord.1 y hyz x hxy
  · intro x y hx hy
    exact ordinal_trichotomy hZF (helem x hx) (helem y hy)
def isWO (E : M → M → Prop) (a r : M) : Prop :=
  (∀ t, E t r → ∃ x y, E x a ∧ E y a ∧ pair E x y t) ∧
  (∀ x, E x a → ¬ val E r x x) ∧
  (∀ x y z, E x a → E y a → E z a → val E r x y → val E r y z → val E r x z) ∧
  (∀ x y, E x a → E y a → val E r x y ∨ x = y ∨ val E r y x) ∧
  (∀ s, sub E s a → (∃ x, E x s) → ∃ m, E m s ∧ ∀ x, E x s → ¬ val E r x m)
def isOrdIso (E : M → M → Prop) (a r α f : M) : Prop :=
  ordinal E α ∧ graph E f a ∧
  (∀ x y, val E f x y → E y α) ∧
  (∀ y, E y α → ∃ x, E x a ∧ val E f x y) ∧
  (∀ x₁ x₂ y₁ y₂, val E f x₁ y₁ → val E f x₂ y₂ → (val E r x₁ x₂ ↔ E y₁ y₂))
lemma def_isOrdIso : Definable E 4 (fun v => isOrdIso E (v 0) (v 1) (v 2) (v 3)) := by
  have h1 : Definable E 4 (fun v => ordinal E (v 2)) := def_ordinal.rel1 2
  have h2 : Definable E 4 (fun v => graph E (v 3) (v 0)) := def_graph.rel2 3 0
  have h3 : Definable E 4 (fun v => ∀ x, ∀ y, val E (v 3) x y → E y (v 2)) :=
    ((def_val.rel3 3 4 5).imp (Definable.mem 5 2)).all.all.iff (fun v => by simp [Fin.snoc]; rfl)
  have h4 : Definable E 4 (fun v => ∀ y, E y (v 2) → ∃ x, E x (v 0) ∧ val E (v 3) x y) := by
    have inner : Definable E 6 (fun u => E (u 5) (u 0) ∧ val E (u 3) (u 5) (u 4)) :=
      (Definable.mem 5 0).and (def_val.rel3 3 5 4)
    exact ((Definable.mem 4 2).imp (inner.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
      (fun v => by simp [Fin.snoc]; rfl)
  have h5 : Definable E 4 (fun v => ∀ x₁, ∀ x₂, ∀ y₁, ∀ y₂,
      val E (v 3) x₁ y₁ → val E (v 3) x₂ y₂ → (val E (v 1) x₁ x₂ ↔ E y₁ y₂)) := by
    have inner : Definable E 8 (fun u => val E (u 3) (u 4) (u 6) → val E (u 3) (u 5) (u 7) →
        (val E (u 1) (u 4) (u 5) ↔ E (u 6) (u 7))) :=
      (def_val.rel3 3 4 6).imp ((def_val.rel3 3 5 7).imp
        ((def_val.rel3 1 4 5).biimp (Definable.mem 6 7)))
    exact inner.all.all.all.all.iff (fun v => by simp [Fin.snoc]; rfl)
  exact (h1.and (h2.and (h3.and (h4.and h5)))).iff (fun v => by simp [isOrdIso])
lemma ordIso_uniq (hZF : modelsZF E) {a r α₁ f₁ α₂ f₂ : M}
    (hwo : isWO E a r) (hi1 : isOrdIso E a r α₁ f₁) (hi2 : isOrdIso E a r α₂ f₂) :
    α₁ = α₂ ∧ f₁ = f₂ := by
  let D : M → Prop := fun x => ∃ y₁, ∃ y₂, val E f₁ x y₁ ∧ val E f₂ x y₂ ∧ y₁ ≠ y₂
  have hD : Definable E 1 (fun v => D (v 0)) := by
    have h1 : Definable E 3 (fun w => val E f₁ (w 0) (w 1)) :=
      ((def_val.rel3 3 0 1).fixLast f₁).iff (fun w => by simp [Fin.snoc])
    have h2 : Definable E 3 (fun w => val E f₂ (w 0) (w 2)) :=
      ((def_val.rel3 3 0 2).fixLast f₂).iff (fun w => by simp [Fin.snoc]; rfl)
    exact (h1.and (h2.and (Definable.eq 1 2).not)).ex.ex.iff (fun v => by simp [D, Fin.snoc])
  obtain ⟨d, hd⟩ := zf_sep hZF D hD a
  have hd_emp : ∀ x, ¬ E x d := by
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 d (fun x hx => ((hd x).mp hx).1) hne
    obtain ⟨hma, y₁, y₂, h1, h2, hne12⟩ := (hd m).mp hm
    apply hne12
    refine zf_ext hZF (fun z => ⟨?_, ?_⟩)
    · intro hzy1
      have hzα1 : E z α₁ := hi1.1.1 y₁ (hi1.2.2.1 m y₁ h1) z hzy1
      obtain ⟨u, hua, huz⟩ := hi1.2.2.2.1 z hzα1
      have hrum : val E r u m := (hi1.2.2.2.2 u m z y₁ huz h1).mpr hzy1
      obtain ⟨z', hz', _⟩ := hi2.2.1.1 u hua
      have hzeq : z = z' := by
        by_contra hzz'
        exact hmin u ((hd u).mpr ⟨hua, z, z', huz, hz', hzz'⟩) hrum
      subst hzeq
      exact (hi2.2.2.2.2 u m z y₂ hz' h2).mp hrum
    · intro hzy2
      have hzα2 : E z α₂ := hi2.1.1 y₂ (hi2.2.2.1 m y₂ h2) z hzy2
      obtain ⟨u, hua, huz⟩ := hi2.2.2.2.1 z hzα2
      have hrum : val E r u m := (hi2.2.2.2.2 u m z y₂ huz h2).mpr hzy2
      obtain ⟨z', hz', _⟩ := hi1.2.1.1 u hua
      have hzeq : z' = z := by
        by_contra hzz'
        exact hmin u ((hd u).mpr ⟨hua, z', z, hz', huz, hzz'⟩) hrum
      subst hzeq
      exact (hi1.2.2.2.2 u m z' y₁ hz' h1).mp hrum
  have hfeq : f₁ = f₂ := by
    refine graph_ext hZF hi1.2.1 hi2.2.1 (fun x y => ⟨?_, ?_⟩)
    · intro h1
      have hxa := graph_val_dom hZF hi1.2.1 h1
      obtain ⟨y', h2, _⟩ := hi2.2.1.1 x hxa
      have : y = y' := by
        by_contra hne; exact hd_emp x ((hd x).mpr ⟨hxa, y, y', h1, h2, hne⟩)
      rwa [this]
    · intro h2
      have hxa := graph_val_dom hZF hi2.2.1 h2
      obtain ⟨y', h1, _⟩ := hi1.2.1.1 x hxa
      have : y' = y := by
        by_contra hne; exact hd_emp x ((hd x).mpr ⟨hxa, y', y, h1, h2, hne⟩)
      rwa [← this]
  subst hfeq
  refine ⟨zf_ext hZF (fun y => ⟨?_, ?_⟩), rfl⟩
  · intro hy1
    obtain ⟨x, _, hxy⟩ := hi1.2.2.2.1 y hy1
    exact hi2.2.2.1 x y hxy
  · intro hy2
    obtain ⟨x, _, hxy⟩ := hi2.2.2.2.1 y hy2
    exact hi1.2.2.1 x y hxy
lemma isWO_sub (hZF : modelsZF E) {a r s : M} (hwo : isWO E a r) (hsub : sub E s a) :
    ∃ r', isWO E s r' ∧ ∀ x y, E x s → E y s → (val E r' x y ↔ val E r x y) := by
  let P : M → Prop := fun t => ∃ x, ∃ y, E x s ∧ E y s ∧ pair E x y t
  have hP : Definable E 1 (fun v => P (v 0)) :=
    ((Definable.const_mem_r 1 s).and ((Definable.const_mem_r 2 s).and (def_pair.rel3 1 2 0))).ex.ex.iff
      (fun v => by simp [P, Fin.snoc])
  obtain ⟨r', hr'⟩ := zf_sep hZF P hP r
  have hval : ∀ x y, E x s → E y s → (val E r' x y ↔ val E r x y) := by
    intro x y hx hy
    rw [val_iff hZF, val_iff hZF, hr']
    exact ⟨fun h => h.1, fun h => ⟨h, x, y, hx, hy, pr_pair hZF x y⟩⟩
  refine ⟨r', ⟨?_, ?_, ?_, ?_, ?_⟩, hval⟩
  · intro t ht; exact ((hr' t).mp ht).2
  · intro x hx hxx; exact hwo.2.1 x (hsub x hx) ((hval x x hx hx).mp hxx)
  · intro x y z hx hy hz hxy hyz
    exact (hval x z hx hz).mpr (hwo.2.2.1 x y z (hsub x hx) (hsub y hy) (hsub z hz)
      ((hval x y hx hy).mp hxy) ((hval y z hy hz).mp hyz))
  · intro x y hx hy
    rcases hwo.2.2.2.1 x y (hsub x hx) (hsub y hy) with h | h | h
    · exact Or.inl ((hval x y hx hy).mpr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hval y x hy hx).mpr h))
  · intro t ht hne
    obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 t (fun x hx => hsub x (ht x hx)) hne
    exact ⟨m, hm, fun x hx hxm => hmin x hx ((hval x m (ht x hx) (ht m hm)).mp hxm)⟩
lemma wo_iso_ordinal (hZF : modelsZF E) {a r : M} (hwo : isWO E a r) :
    ∃! α, ∃ f, isOrdIso E a r α f := by
  let InitSeg : M → M → Prop := fun x s => ∀ y, E y s ↔ E y a ∧ val E r y x
  have hInitSeg : Definable E 2 (fun v => InitSeg (v 0) (v 1)) := by
    have hval : Definable E 3 (fun w => val E r (w 2) (w 0)) :=
      ((def_val.rel3 3 2 0).fixLast r).iff (fun w => by simp [Fin.snoc]; rfl)
    have inner : Definable E 3 (fun w => E (w 2) (w 1) ↔ E (w 2) a ∧ val E r (w 2) (w 0)) :=
      (Definable.mem 2 1).biimp ((Definable.const_mem_r 2 a).and hval)
    exact inner.all.iff (fun v => by simp [InitSeg, Fin.snoc])
  let R : M → M → Prop := fun x β => ∃ s, ∃ f, InitSeg x s ∧ isOrdIso E s r β f
  have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
    have hiso : Definable E 4 (fun w => isOrdIso E (w 2) r (w 1) (w 3)) :=
      ((def_isOrdIso.rel4 2 4 1 3).fixLast r).iff (fun w => by simp [Fin.snoc]; rfl)
    exact ((hInitSeg.rel2 0 2).and hiso).ex.ex.iff (fun v => by simp [R, Fin.snoc])
  have build_iso : ∀ u, sub E u a →
      (∀ x y, E x u → E y a → val E r y x → E y u) →
      (∀ x, E x u → ∃ β, R x β) →
      ∃ β₀ f₀, isOrdIso E u r β₀ f₀ := by
    intro u hu hdown hgood
    have hRuniq : ∀ x, E x u → ∃! β, R x β := by
      intro x hxu
      obtain ⟨β, s, f, hs, hf⟩ := hgood x hxu
      refine ⟨β, ⟨s, f, hs, hf⟩, ?_⟩
      rintro β' ⟨s', f', hs', hf'⟩
      have hss' : s = s' := zf_ext hZF (fun y => (hs y).trans (hs' y).symm)
      subst hss'
      obtain ⟨r', hwo', hr'⟩ := isWO_sub hZF hwo (fun y hy => ((hs y).mp hy).1)
      have hf1 : isOrdIso E s r' β f :=
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun x₁ x₂ y₁ y₂ h1 h2 =>
          (hr' x₁ x₂ (graph_val_dom hZF hf.2.1 h1) (graph_val_dom hZF hf.2.1 h2)).trans
            (hf.2.2.2.2 x₁ x₂ y₁ y₂ h1 h2)⟩
      have hf2 : isOrdIso E s r' β' f' :=
        ⟨hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, fun x₁ x₂ y₁ y₂ h1 h2 =>
          (hr' x₁ x₂ (graph_val_dom hZF hf'.2.1 h1) (graph_val_dom hZF hf'.2.1 h2)).trans
            (hf'.2.2.2.2 x₁ x₂ y₁ y₂ h1 h2)⟩
      exact (ordIso_uniq hZF hwo' hf2 hf1).1
    obtain ⟨f₀, hgf₀, hvf₀⟩ := zf_repl_graph hZF R hR u hRuniq
    obtain ⟨β₀, hβ₀⟩ := zf_repl hZF R hR u hRuniq
    have hcompat : ∀ x₁ x₂ β₁ β₂ s₂ g₂, E x₁ u → E x₂ u → val E r x₁ x₂ →
        R x₁ β₁ → InitSeg x₂ s₂ → isOrdIso E s₂ r β₂ g₂ →
        val E g₂ x₁ β₁ ∧ E β₁ β₂ := by
      intro x₁ x₂ β₁ β₂ s₂ g₂ hx1 hx2 hr12 hR1 hs2 hg2
      have hx1s2 : E x₁ s₂ := (hs2 x₁).mpr ⟨hu x₁ hx1, hr12⟩
      obtain ⟨γ, hg2x1, _⟩ := hg2.2.1.1 x₁ hx1s2
      have hγβ2 : E γ β₂ := hg2.2.2.1 x₁ γ hg2x1
      obtain ⟨s₁, hs₁⟩ := zf_sep hZF (fun y => val E r y x₁)
        (((def_val.rel3 1 0 2).fixLast x₁).fixLast r |>.iff (fun v => by simp [Fin.snoc])) a
      have hs1_init : InitSeg x₁ s₁ := fun y => hs₁ y
      have hs1_sub : sub E s₁ s₂ := fun y hy => by
        obtain ⟨hya, hry1⟩ := (hs₁ y).mp hy
        exact (hs2 y).mpr ⟨hya, hwo.2.2.1 y x₁ x₂ hya (hu x₁ hx1) (hu x₂ hx2) hry1 hr12⟩
      let Rg : M → M → Prop := fun y z => val E g₂ y z
      have hRg : Definable E 2 (fun v => Rg (v 0) (v 1)) :=
        ((def_val.rel3 2 0 1).fixLast g₂).iff (fun v => by simp [Rg, Fin.snoc])
      obtain ⟨g₁, hgg₁, hvg₁⟩ := zf_repl_graph hZF Rg hRg s₁ (fun y hy => hg2.2.1.1 y (hs1_sub y hy))
      have hg1_iso : isOrdIso E s₁ r γ g₁ := by
        refine ⟨ordinal_mem hZF hg2.1 hγβ2, hgg₁, ?_, ?_, ?_⟩
        · intro y z hyz
          obtain ⟨hys1, hg2yz⟩ := (hvg₁ y z).mp hyz
          have hry1 : val E r y x₁ := ((hs₁ y).mp hys1).2
          exact (hg2.2.2.2.2 y x₁ z γ hg2yz hg2x1).mp hry1
        · intro z hzγ
          have hzβ2 : E z β₂ := hg2.1.1 γ hγβ2 z hzγ
          obtain ⟨y, hys2, hg2yz⟩ := hg2.2.2.2.1 z hzβ2
          have hry1 : val E r y x₁ := (hg2.2.2.2.2 y x₁ z γ hg2yz hg2x1).mpr hzγ
          have hys1 : E y s₁ := (hs₁ y).mpr ⟨((hs2 y).mp hys2).1, hry1⟩
          exact ⟨y, hys1, (hvg₁ y z).mpr ⟨hys1, hg2yz⟩⟩
        · intro y₁ y₂ z₁ z₂ h1 h2
          exact hg2.2.2.2.2 y₁ y₂ z₁ z₂ ((hvg₁ y₁ z₁).mp h1).2 ((hvg₁ y₂ z₂).mp h2).2
      have hR1γ : R x₁ γ := ⟨s₁, g₁, hs1_init, hg1_iso⟩
      have hβ1eq : β₁ = γ := by
        obtain ⟨β, _, huniq⟩ := hRuniq x₁ hx1
        exact (huniq β₁ hR1).trans (huniq γ hR1γ).symm
      subst hβ1eq
      exact ⟨hg2x1, hγβ2⟩
    have hβ0_el_ord : ∀ y, E y β₀ → ordinal E y := by
      intro y hy
      obtain ⟨x, _, _, _, _, hf⟩ := (hβ₀ y).mp hy
      exact hf.1
    have hβ0_trans : ∀ y, E y β₀ → sub E y β₀ := by
      intro y hy z hz
      obtain ⟨x, hxu, s, g, hs, hg⟩ := (hβ₀ y).mp hy
      obtain ⟨x', hx's, hgxz⟩ := hg.2.2.2.1 z hz
      obtain ⟨hx'a, hrx'x⟩ := (hs x').mp hx's
      have hx'u : E x' u := hdown x x' hxu hx'a hrx'x
      obtain ⟨β', hR'⟩ := hgood x' hx'u
      have ⟨hgx'β', _⟩ := hcompat x' x β' y s g hx'u hxu hrx'x hR' hs hg
      have hzeq : z = β' := graph_val_uniq hZF hg.2.1 hgxz hgx'β'
      subst hzeq
      exact (hβ₀ z).mpr ⟨x', hx'u, hR'⟩
    have hβ0_ord : ordinal E β₀ :=
      ⟨hβ0_trans,
       fun x y z _ _ hz hxy hyz => (hβ0_el_ord z hz).1 y hyz x hxy,
       fun x y hx hy => ordinal_trichotomy hZF (hβ0_el_ord x hx) (hβ0_el_ord y hy)⟩
    refine ⟨β₀, f₀, hβ0_ord, hgf₀, ?_, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨hxu, hRx⟩ := (hvf₀ x y).mp hxy
      exact (hβ₀ y).mpr ⟨x, hxu, hRx⟩
    · intro y hy
      obtain ⟨x, hxu, hRx⟩ := (hβ₀ y).mp hy
      exact ⟨x, hxu, (hvf₀ x y).mpr ⟨hxu, hRx⟩⟩
    · intro x₁ x₂ y₁ y₂ h1 h2
      obtain ⟨hx1, hR1⟩ := (hvf₀ x₁ y₁).mp h1
      obtain ⟨hx2, hR2⟩ := (hvf₀ x₂ y₂).mp h2
      constructor
      · intro hr12
        rcases hR2 with ⟨s₂, g₂, hs₂, hg₂⟩
        exact (hcompat x₁ x₂ y₁ y₂ s₂ g₂ hx1 hx2 hr12 hR1 hs₂ hg₂).2
      · intro hy12
        rcases hwo.2.2.2.1 x₁ x₂ (hu x₁ hx1) (hu x₂ hx2) with h | rfl | h
        · exact h
        · exfalso
          have : y₁ = y₂ := graph_val_uniq hZF hgf₀ h1 h2
          subst this; exact E_irrefl hZF y₁ hy12
        · exfalso
          rcases hR1 with ⟨s₁, g₁, hs₁, hg₁⟩
          have hy21 := (hcompat x₂ x₁ y₂ y₁ s₁ g₁ hx2 hx1 h hR2 hs₁ hg₁).2
          exact E_asymm hZF hy12 hy21
  have hall : ∀ x, E x a → ∃ β, R x β := by
    let Bad : M → Prop := fun x => ¬ ∃ β, R x β
    have hBad : Definable E 1 (fun v => Bad (v 0)) := (hR.ex.iff (fun v => by simp [Fin.snoc])).not
    obtain ⟨bad, hbad⟩ := zf_sep hZF Bad hBad a
    by_contra h
    push Not at h
    obtain ⟨x, hxa, hxbad⟩ := h
    obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 bad (fun y hy => ((hbad y).mp hy).1) ⟨x, (hbad x).mpr ⟨hxa, fun ⟨β, hβ⟩ => hxbad β hβ⟩⟩
    obtain ⟨hma, hmbad⟩ := (hbad m).mp hm
    obtain ⟨s, hs⟩ := zf_sep hZF (fun y => val E r y m)
      (((def_val.rel3 1 0 2).fixLast m).fixLast r |>.iff (fun v => by simp [Fin.snoc])) a
    have hgood_s : ∀ y, E y s → ∃ β, R y β := by
      intro y hy
      obtain ⟨hya, hrym⟩ := (hs y).mp hy
      by_contra hybad
      exact hmin y ((hbad y).mpr ⟨hya, hybad⟩) hrym
    obtain ⟨β₀, f₀, hiso⟩ := build_iso s (fun y hy => ((hs y).mp hy).1)
      (fun x y hx hy hrx => (hs y).mpr ⟨hy, hwo.2.2.1 y x m hy ((hs x).mp hx).1 hma hrx ((hs x).mp hx).2⟩)
      hgood_s
    exact hmbad ⟨β₀, s, f₀, fun y => hs y, hiso⟩
  obtain ⟨α, f, hiso⟩ := build_iso a (fun _ hx => hx) (fun _ _ _ hy _ => hy) hall
  exact ⟨α, ⟨f, hiso⟩, fun α' ⟨f', hiso'⟩ => (ordIso_uniq hZF hwo hiso' hiso).1⟩
end OrdinalsAndWO
section Bridge
variable {M : Type u} {E : M → M → Prop}
theorem modelsZF_of (hM : ModelsZF E) : modelsZF E := by
  refine ⟨⟨hM.2.1.choose⟩, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro n φ p a
    obtain ⟨b, hb⟩ := hM.2.2.2.2.2.2.2.1 n
      (φ.toFormula.relabel (Sum.elim Fin.succ fun _ => 0)) p a
    refine ⟨b, fun x => (hb x).trans (and_congr_right' ?_)⟩
    letI := setStructure E
    refine Language.Formula.realize_relabel.trans
      ((Language.BoundedFormula.realize_toFormula φ _).trans (iff_of_eq ?_))
    refine congrArg₂ (fun u v => φ.Realize u v) rfl ?_
    funext i
    fin_cases i
    rfl
  · intro n φ p a
    have key (x y : M) : Satisfies E (φ.toFormula.relabel
        (Sum.elim (fun i : Fin n => i.succ.succ) ![0, 1])) (Fin.cons x (Fin.cons y p)) ↔
        realizes E φ p ![x, y] := by
      letI := setStructure E
      refine Language.Formula.realize_relabel.trans
        ((Language.BoundedFormula.realize_toFormula φ _).trans (iff_of_eq ?_))
      refine congrArg₂ (fun u v => φ.Realize u v) rfl ?_
      funext i
      fin_cases i <;> rfl
    have h := hM.2.2.2.2.2.2.2.2 n (φ.toFormula.relabel
        (Sum.elim (fun i : Fin n => i.succ.succ) ![0, 1])) p a
    simp only [key] at h
    exact h
theorem val_related {f a b : M} : val E f a b ↔ Related E f a b :=
  exists_congr fun _ => and_comm
theorem injects_iff {a b : M} : injects E a b ↔ CardLE E a b := by
  have h (f : M) : graph E f a ↔ IsFunctionOn E f a := by
    unfold graph
    simp only [val_related]
    exact and_comm
  unfold injects
  simp only [h, val_related]
  exact Iff.rfl
end Bridge
end WOrd
section WellOrders
universe u
variable {M : Type u} {E : M → M → Prop}
def IsWellOrder (E : M → M → Prop) (r a : M) : Prop :=
  (∀ x, E x a → ¬ Related E r x x) ∧
  (∀ x y z, E x a → E y a → E z a → Related E r x y → Related E r y z → Related E r x z) ∧
  (∀ x y, E x a → E y a → Related E r x y ∨ x = y ∨ Related E r y x) ∧
  ∀ s, IsSubset E s a → (∃ x, E x s) → ∃ m, E m s ∧ ∀ x, E x s → m = x ∨ Related E r m x
def WO (E : M → M → Prop) (a : M) : Prop := ∃ r, IsWellOrder E r a
open WOrd in
theorem wo_equiv (hM : ModelsZF E) {a : M} (h : WO E a) :
    ∃ α, ordinal E α ∧ CardLE E a α ∧ CardLE E α a := by
  have hZF := modelsZF_of hM
  obtain ⟨r, h1, h2, h3, h4⟩ := h
  obtain ⟨r', hr'⟩ := zf_sep hZF (fun t => E t r) (Definable.const_mem_r 0 r) (cart hZF a a)
  have hv (x y : M) (hx : E x a) (hy : E y a) : val E r' x y ↔ Related E r x y := by
    rw [← val_related, val_iff hZF, val_iff hZF, hr']
    exact and_iff_right (pr_mem_cart hZF hx hy)
  have hwo : isWO E a r' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cart hZF).mp ((hr' t).mp ht).1
      exact ⟨x, y, hx, hy, pr_pair hZF x y⟩
    · exact fun x hx h => h1 x hx ((hv x x hx hx).1 h)
    · exact fun x y z hx hy hz h h' => (hv x z hx hz).2
        (h2 x y z hx hy hz ((hv x y hx hy).1 h) ((hv y z hy hz).1 h'))
    · exact fun x y hx hy => (h3 x y hx hy).imp (hv x y hx hy).2 (Or.imp_right (hv y x hy hx).2)
    · intro s hs hne
      obtain ⟨m, hm, hmin⟩ := h4 s hs hne
      refine ⟨m, hm, fun x hx h => ?_⟩
      have h' := (hv x m (hs x hx) (hs m hm)).1 h
      rcases hmin x hx with rfl | h''
      · exact h1 m (hs m hm) h'
      · exact h1 m (hs m hm) (h2 m x m (hs m hm) (hs x hx) (hs m hm) h'' h')
  obtain ⟨α, ⟨f, hα, hg, hran, hsur, hiso⟩, _⟩ := wo_iso_ordinal hZF hwo
  have hinj : ∀ x₁ x₂ y, val E f x₁ y → val E f x₂ y → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    rcases hwo.2.2.2.1 x₁ x₂ (graph_val_dom hZF hg h1) (graph_val_dom hZF hg h2) with h | h | h
    · exact (E_irrefl hZF y ((hiso x₁ x₂ y y h1 h2).mp h)).elim
    · exact h
    · exact (E_irrefl hZF y ((hiso x₂ x₁ y y h2 h1).mp h)).elim
  have hd : Definable E 2 (fun v => val E f (v 1) (v 0)) :=
    ((def_val.rel3 2 1 0).fixLast f).iff (fun v => by simp [Fin.snoc] <;> rfl)
  obtain ⟨g, hgg, hvg⟩ := zf_repl_graph hZF (fun y x => val E f x y) hd α (fun y hy => by
    obtain ⟨x, _, hxy⟩ := hsur y hy
    exact ⟨x, hxy, fun x' hx'y => hinj x' x y hx'y hxy⟩)
  refine ⟨α, hα, injects_iff.1 ⟨f, hg, hran, hinj⟩, injects_iff.1 ⟨g, hgg, ?_, ?_⟩⟩
  · exact fun y x h => graph_val_dom hZF hg ((hvg y x).1 h).2
  · exact fun y y' x h h' => graph_val_uniq hZF hg ((hvg y x).1 h).2 ((hvg y' x).1 h').2
open WOrd in
theorem wo_of_ordinal (hM : ModelsZF E) {a δ : M} (hδ : ordinal E δ) (h : CardLE E a δ) :
    WO E a := by
  have hZF := modelsZF_of hM
  obtain ⟨f, hg, hran, hinj⟩ := injects_iff.2 h
  have hP : Definable E 1 (fun w => ∃ x, ∃ y, ∃ u, ∃ v,
      pair E x y (w 0) ∧ val E f x u ∧ val E f y v ∧ E u v) := by
    have inner : Definable E 5 (fun w =>
        pair E (w 1) (w 2) (w 0) ∧ val E f (w 1) (w 3) ∧ val E f (w 2) (w 4) ∧ E (w 3) (w 4)) :=
      (def_pair.rel3 1 2 0).and
        ((((def_val.rel3 5 1 3).fixLast f).iff (fun u => by simp [Fin.snoc] <;> rfl)).and
          ((((def_val.rel3 5 2 4).fixLast f).iff (fun u => by simp [Fin.snoc] <;> rfl)).and
            (Definable.mem 3 4)))
    exact inner.ex.ex.ex.ex.iff (fun w => by simp [Fin.snoc] <;> rfl)
  obtain ⟨r, hr⟩ := zf_sep hZF (fun t => ∃ x, ∃ y, ∃ u, ∃ v,
      pair E x y t ∧ val E f x u ∧ val E f y v ∧ E u v) hP (cart hZF a a)
  have hv (x y u v : M) (hx : val E f x u) (hy : val E f y v) : Related E r x y ↔ E u v := by
    rw [← val_related, val_iff hZF, hr]
    constructor
    · rintro ⟨_, x', y', u', v', hp, hx', hy', h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
      rw [graph_val_uniq hZF hg hx hx', graph_val_uniq hZF hg hy hy']
      exact h
    · exact fun h => ⟨pr_mem_cart hZF (graph_val_dom hZF hg hx) (graph_val_dom hZF hg hy),
        x, y, u, v, pr_pair hZF x y, hx, hy, h⟩
  have tot (x : M) (hx : E x a) : ∃ u, val E f x u := (hg.1 x hx).exists
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro x hx h
    obtain ⟨u, hu⟩ := tot x hx
    exact E_irrefl hZF u ((hv x x u u hu hu).1 h)
  · intro x y z hx hy hz h h'
    obtain ⟨u, hu⟩ := tot x hx
    obtain ⟨v, hv'⟩ := tot y hy
    obtain ⟨w, hw⟩ := tot z hz
    exact (hv x z u w hu hw).2 (hδ.2.1 u v w (hran x u hu) (hran y v hv') (hran z w hw)
      ((hv x y u v hu hv').1 h) ((hv y z v w hv' hw).1 h'))
  · intro x y hx hy
    obtain ⟨u, hu⟩ := tot x hx
    obtain ⟨v, hv'⟩ := tot y hy
    rcases hδ.2.2 u v (hran x u hu) (hran y v hv') with h | h | h
    · exact .inl ((hv x y u v hu hv').2 h)
    · exact .inr (.inl (hinj x y v (h ▸ hu) hv'))
    · exact .inr (.inr ((hv y x v u hv' hu).2 h))
  · rintro s hs ⟨x₀, hx₀⟩
    have hd : Definable E 1 (fun w => ∃ x, E x s ∧ val E f x (w 0)) :=
      ((Definable.const_mem_r 1 s).and (((def_val.rel3 2 1 0).fixLast f).iff
        (fun w => by simp [Fin.snoc] <;> rfl))).ex.iff (fun w => by simp [Fin.snoc] <;> rfl)
    obtain ⟨t, ht⟩ := zf_sep hZF (fun u => ∃ x, E x s ∧ val E f x u) hd δ
    obtain ⟨u₀, hu₀⟩ := tot x₀ (hs x₀ hx₀)
    obtain ⟨m, ⟨hm, hmin⟩, _⟩ := ordinal_least hZF
      (fun x hx => ordinal_mem hZF hδ ((ht x).1 hx).1)
      ⟨u₀, (ht u₀).2 ⟨hran _ _ hu₀, x₀, hx₀, hu₀⟩⟩
    obtain ⟨_, x, hx, hxm⟩ := (ht m).1 hm
    refine ⟨x, hx, fun y hy => ?_⟩
    obtain ⟨v, hv'⟩ := tot y (hs y hy)
    rcases hmin v ((ht v).2 ⟨hran _ _ hv', y, hy, hv'⟩) with h | h
    · exact .inl (hinj x y v (h ▸ hxm) hv')
    · exact .inr ((hv x y m v hxm hv').2 h)
theorem wo_down (hM : ModelsZF E) {a b : M} (hb : WO E b) (h : CardLE E a b) : WO E a := by
  obtain ⟨β, hβ, h1, _⟩ := wo_equiv hM hb
  exact wo_of_ordinal hM hβ (cardLE_trans hM h h1)
theorem wo_total (hM : ModelsZF E) {a b : M} (ha : WO E a) (hb : WO E b) :
    CardLE E a b ∨ CardLE E b a := by
  obtain ⟨α, hα, h1, h2⟩ := wo_equiv hM ha
  obtain ⟨β, hβ, h3, h4⟩ := wo_equiv hM hb
  have h : CardLE E α β ∨ CardLE E β α := by
    rcases WOrd.ordinal_trichotomy (WOrd.modelsZF_of hM) hα hβ with h | rfl | h
    · exact .inl (cardLE_of_subset hM (hβ.1 α h))
    · exact .inl (cardLE_refl hM _)
    · exact .inr (cardLE_of_subset hM (hα.1 β h))
  exact h.imp (fun h => cardLE_trans hM h1 (cardLE_trans hM h h4))
    (fun h => cardLE_trans hM h3 (cardLE_trans hM h h2))
end WellOrders
section Surjections
universe u
variable {M : Type u} {E : M → M → Prop}
theorem wo_surj (hM : ModelsZF E) {a b g : M} (h : WO E a)
    (hfun : ∀ x y y', E x a → Related E g x y → Related E g x y' → y = y')
    (hsur : ∀ y, E y b → ∃ x, E x a ∧ Related E g x y) : WO E b := by
  refine wo_down hM h ?_
  obtain ⟨r, h1, h2, -, h4⟩ := h
  have hd : Defn E (fun y x => E x a ∧ Related E g x y ∧
      ∀ x', E x' a → Related E g x' y → x = x' ∨ Related E r x x') := by
    refine defn_of_enc (n := 3) (P := fun w => E (w 1) (w 2) ∧ Related E (w 3) (w 1) (w 0) ∧
      ∀ x', E x' (w 2) → Related E (w 3) x' (w 0) → w 1 = x' ∨ Related E (w 4) (w 1) x') ?_ ![a, g, r]
    unfold Related IsOrderedPair IsPair
    repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff | apply enc_and |
      apply enc_imp | apply enc_all | apply enc_ex
  refine (exists_injection hM hd (a := b) (b := a) ?_ ?_ ?_).imp fun _ h => h.1
  · intro y hy
    have henc : Enc (α := Fin 3) E E (fun w => Related E (w 1) (w 0) (w 2))
        (fun w => Related E (w 1) (w 0) (w 2)) := by
      unfold Related IsOrderedPair IsPair
      repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff |
        apply enc_and | apply enc_all | apply enc_ex
    obtain ⟨φ, hφ, -⟩ := henc
    obtain ⟨s, hs⟩ := hM.2.2.2.2.2.2.2.1 2 φ ![g, y] a
    have hs' : ∀ z, E z s ↔ E z a ∧ Related E g z y := fun z =>
      (hs z).trans (and_congr_right' (hφ _))
    obtain ⟨x₀, hx₀, hg₀⟩ := hsur y hy
    obtain ⟨m, hm, hmin⟩ := h4 s (fun z hz => ((hs' z).1 hz).1) ⟨x₀, (hs' x₀).2 ⟨hx₀, hg₀⟩⟩
    obtain ⟨hma, hmg⟩ := (hs' m).1 hm
    exact ⟨m, hma, hma, hmg, fun x' hx' hg' => hmin x' ((hs' x').2 ⟨hx', hg'⟩)⟩
  · rintro y x x' _ ⟨hx, hg, hl⟩ ⟨hx', hg', hl'⟩
    rcases hl x' hx' hg' with h | h
    · exact h
    · rcases hl' x hx hg with h' | h'
      · exact h'.symm
      · exact (h1 x hx (h2 x x' x hx hx' hx h h')).elim
  · rintro y y' x _ _ ⟨hx, hg, _⟩ ⟨_, hg', _⟩
    exact hfun x y y' hx hg hg'
end Surjections
end Red
namespace Core
structure Data (P : Type) (le : P → P → Prop) (B : Type) (r : ℕ) (l : B → ℕ) where
  W : P → Prop
  V : B → P
  k : ℕ → P
  t : P
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  bot : ∃ e, ∀ x, le e x
  wtot : ∀ a b, W a → W b → le a b ∨ le b a
  wdown : ∀ a b, W b → le a b → W a
  lr : ∀ b, l b < r
  kW : ∀ i, i < r → W (k i)
  tW : W t
  kt : ∀ i, i < r → le (k i) t
  kmono : ∀ i j, i ≤ j → j < r → le (k i) (k j)
  kstrict : ∀ i j, i < j → j < r → ¬ le (k j) (k i)
  bW : ∀ b, ¬ W (V b)
  indep : ∀ b b', le (V b) (V b') → b = b'
  kV : ∀ b, ¬ le (k (l b)) (V b)
  small : ∀ b w, W w → ¬ le (k (l b)) w → le w (V b)
  min : ∀ X, ¬ W X → (∃ b, le (V b) X) ∨ le t X
  wild : ∀ (s : Finset P) (b : B), ∃ Y, ∀ X ∈ s, ¬ le Y X ∧ (le X Y → le X (V b))
  wildtop : ∀ s : Finset P, ∃ U, (∀ w, W w → le w U → le w t) ∧ ∀ X ∈ s, ¬ le U X ∧ (le X U → W X)
variable {P : Type} {le : P → P → Prop} {B : Type} {r : ℕ} {l : B → ℕ}
theorem Data.spectrum [Fintype B] (D : Data P le B r l) (n : ℕ) :
    (∃ A : Fin n → P, (∀ i j, i ≠ j → ¬ le (A i) (A j)) ∧ ∀ b, ∃ i, le b (A i) ∨ le (A i) b) ↔
      n = 1 ∨ ∃ i < r, n = (Finset.univ.filter (fun b => l b ≤ i)).card + 1 := by
  classical
  constructor
  · rintro ⟨A, hA, hmax⟩
    by_cases hn : n = 1
    · exact Or.inl hn
    right
    let s : Finset P := Finset.univ.image A
    have hs : ∀ i, A i ∈ s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨U, hU, hUs⟩ := D.wildtop s
    obtain ⟨i0, h | h⟩ := hmax U
    · exact ((hUs _ (hs i0)).1 h).elim
    have h0 := (hUs _ (hs i0)).2 h
    have hκt := hU _ h0 h
    have hW : ∀ j, D.W (A j) → j = i0 := by
      intro j hj
      by_contra hne
      exact (D.wtot _ _ hj h0).elim (hA _ _ hne) (hA _ _ (Ne.symm hne))
    have hf : ∀ j : {j // j ≠ i0}, ∃ b, le (D.V b) (A j.1) := by
      rintro ⟨j, hj⟩
      rcases D.min (A j) (fun h => hj (hW j h)) with h | h
      · exact h
      · exact (hA _ _ (Ne.symm hj) (D.trans _ _ _ hκt h)).elim
    choose f hf using hf
    have hfI : ∀ j, ¬ le (A i0) (D.V (f j)) := fun j h =>
      hA _ _ (Ne.symm j.2) (D.trans _ _ _ h (hf j))
    have hback : ∀ b, ¬ le (A i0) (D.V b) → ∃ j : {j // j ≠ i0}, le (A j.1) (D.V b) ∧ f j = b := by
      intro b hb
      obtain ⟨Y, hY⟩ := D.wild s b
      obtain ⟨i, h | h⟩ := hmax Y
      · exact ((hY _ (hs i)).1 h).elim
      · have h1 := (hY _ (hs i)).2 h
        have hi : i ≠ i0 := by rintro rfl; exact hb h1
        exact ⟨⟨i, hi⟩, h1, D.indep _ _ (D.trans _ _ _ (hf ⟨i, hi⟩) h1)⟩
    have hinj : Function.Injective f := by
      intro j j' hjj
      obtain ⟨i, h1, _⟩ := hback (f j) (hfI j)
      have key : ∀ q : {j // j ≠ i0}, f q = f j → i = q := by
        intro q hq
        by_contra hne
        refine hA i.1 q.1 (fun h => hne (Subtype.ext h)) (D.trans _ _ _ h1 ?_)
        rw [← hq]; exact hf q
      exact (key j rfl).symm.trans (key j' hjj.symm)
    have hlev : ∀ b, ¬ le (A i0) (D.V b) ↔ le (D.k (l b)) (A i0) := by
      intro b
      constructor
      · intro h
        by_contra h'
        exact h (D.small b _ h0 h')
      · exact fun h h' => D.kV b (D.trans _ _ _ h h')
    have hcard : Fintype.card {j // j ≠ i0} =
        (Finset.univ.filter (fun b => ¬ le (A i0) (D.V b))).card := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
      congr 1
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; exact hfI j
      · intro h
        obtain ⟨j, _, hj⟩ := hback b h
        exact ⟨j, hj⟩
    have hn1 : Fintype.card {j // j ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    have hpos : 0 < n := i0.pos
    let T : Finset ℕ := (Finset.range r).filter (fun i => le (D.k i) (A i0))
    have hT : T.Nonempty := by
      have : 0 < (Finset.univ.filter (fun b => ¬ le (A i0) (D.V b))).card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.1 this
      exact ⟨l b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (D.lr b),
        (hlev b).1 (Finset.mem_filter.1 hb).2⟩⟩
    have hmem := Finset.mem_filter.1 (T.max'_mem hT)
    refine ⟨T.max' hT, Finset.mem_range.1 hmem.1, ?_⟩
    have hset : (Finset.univ.filter (fun b => ¬ le (A i0) (D.V b))) =
        Finset.univ.filter (fun b => l b ≤ T.max' hT) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlev b]
      constructor
      · intro h
        exact T.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (D.lr b), h⟩)
      · intro h
        exact D.trans _ _ _ (D.kmono _ _ h (Finset.mem_range.1 hmem.1)) hmem.2
    rw [← hset]
    omega
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · obtain ⟨e, he⟩ := D.bot
      exact ⟨fun _ => e, fun i j h => (h (Subsingleton.elim i j)).elim, fun b => ⟨0, Or.inr (he b)⟩⟩
    · let I := Finset.univ.filter (fun b => l b ≤ i)
      let e : Fin I.card ≃ {b // b ∈ I} := (Finset.equivFin I).symm
      have hI : ∀ j, l (e j).1 ≤ i := fun j => (Finset.mem_filter.1 (e j).2).2
      have hkV : ∀ b, l b ≤ i → ¬ le (D.k i) (D.V b) := fun b hb h =>
        D.kV b (D.trans _ _ _ (D.kmono _ _ hb hi) h)
      refine ⟨Fin.cons (D.k i) (fun j => D.V (e j).1), ?_, ?_⟩
      · intro a b
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · exact fun h => (h rfl).elim
        · intro _
          simpa using hkV _ (hI b)
        · intro _ h
          exact D.bW _ (D.wdown _ _ (D.kW i hi) (by simpa using h))
        · intro hne h
          have h1 := D.indep _ _ (by simpa using h)
          exact hne (congrArg Fin.succ (e.injective (Subtype.ext h1)))
      · intro X
        by_cases hX : D.W X
        · exact ⟨0, by simpa using D.wtot X _ hX (D.kW i hi)⟩
        by_cases hk : le (D.k i) X
        · exact ⟨0, Or.inr (by simpa using hk)⟩
        rcases D.min X hX with ⟨b, hb⟩ | h
        · have hbi : l b ≤ i := by
            by_contra hlt
            exact hk (D.trans _ _ _ (D.small b _ (D.kW i hi)
              (D.kstrict i (l b) (by omega) (D.lr b))) hb)
          refine ⟨(e.symm ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbi⟩⟩).succ, Or.inr ?_⟩
          simpa using hb
        · exact (hk (D.trans _ _ _ (D.kt i hi) h)).elim
theorem exists_levels (F : Finset ℕ) (h1 : 1 ∈ F) (h0 : 0 ∉ F) :
    ∃ (m r : ℕ) (l : Fin m → ℕ), (∀ b, l b < r) ∧ ∀ n : ℕ,
      (n = 1 ∨ ∃ i < r, n = (Finset.univ.filter (fun b => l b ≤ i)).card + 1) ↔ n ∈ F := by
  classical
  let G := F.erase 1
  have hG : ∀ n, n ∈ G ↔ n ≠ 1 ∧ n ∈ F := fun n => Finset.mem_erase
  have hG2 : ∀ n ∈ G, 2 ≤ n := by
    intro n hn
    have := (hG n).1 hn
    rcases n with _ | _ | n
    · exact (h0 this.2).elim
    · exact (this.1 rfl).elim
    · omega
  let c : ℕ → ℕ := fun x => (G.filter (fun s => s ≤ x)).card
  let M := G.sup id
  have hM : ∀ n ∈ G, n ≤ M := fun n hn => Finset.le_sup (f := id) hn
  have hcmono : ∀ {x y}, x ≤ y → c x ≤ c y := fun {x y} h =>
    Finset.card_le_card fun s hs => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.trans h⟩
  have hclt : ∀ {x s}, s ∈ G → x < s → c x < c s := by
    intro x s hs hx
    refine Finset.card_lt_card ⟨fun a ha => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.trans hx.le⟩, fun h => ?_⟩
    have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hs, le_rfl⟩))).2
    omega
  have hcount : ∀ s ∈ G, (Finset.univ.filter (fun b : Fin (M - 1) => c (b.1 + 1) ≤ c s - 1)).card
      = s - 1 := by
    intro s hs
    have h2 := hG2 s hs
    have hsM := hM s hs
    have : (Finset.univ.filter (fun b : Fin (M - 1) => c (b.1 + 1) ≤ c s - 1)) =
        Finset.univ.filter (fun b : Fin (M - 1) => b.1 < s - 1) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_contra hb
        have h3 := hcmono (show s ≤ b.1 + 1 by omega)
        have h4 := hclt hs (show 0 < s by omega)
        omega
      · intro h
        have := hclt hs (show b.1 + 1 < s by omega)
        omega
    rw [this, Fin.card_filter_val_lt]
    omega
  refine ⟨M - 1, G.card, fun b => c (b.1 + 1), ?_, ?_⟩
  · intro b
    have hb := b.2
    have hne : G.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : M = 0 := by simp [M, h]
      omega
    obtain ⟨s, hs, hsM⟩ := Finset.exists_mem_eq_sup G hne id
    have hsM' : M = s := hsM
    exact (hclt hs (show b.1 + 1 < s by omega)).trans_le (Finset.card_filter_le _ _)
  · intro n
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact h1
      · -- the element of `G` with exactly `i` smaller elements
        let e := G.orderEmbOfFin rfl
        let s := e ⟨i, hi⟩
        have hs : s ∈ G := G.orderEmbOfFin_mem rfl _
        have hcs : c s = i + 1 := by
          have : G.filter (fun x => x ≤ s) = (Finset.Iic (⟨i, hi⟩ : Fin G.card)).map e.toEmbedding := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iic]
            constructor
            · rintro ⟨hx, hxs⟩
              have : x ∈ Set.range (G.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact hx
              obtain ⟨j, rfl⟩ := this
              exact ⟨j, e.le_iff_le.1 hxs, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              exact ⟨G.orderEmbOfFin_mem rfl _, e.le_iff_le.2 hj⟩
          show (G.filter (fun x => x ≤ s)).card = i + 1
          rw [this, Finset.card_map, Fin.card_Iic]
        have h3 := hcount s hs
        have h2 := hG2 s hs
        rw [hcs] at h3
        simp only [Nat.add_sub_cancel] at h3
        rw [h3, Nat.sub_add_cancel (by omega)]
        exact ((hG s).1 hs).2
    · intro hn
      by_cases h : n = 1
      · exact Or.inl h
      right
      have hs : n ∈ G := (hG n).2 ⟨h, hn⟩
      have h2 := hG2 n hs
      have h4 := hclt hs (show 0 < n by omega)
      refine ⟨c n - 1, ?_, ?_⟩
      · have : c n ≤ G.card := Finset.card_filter_le _ _
        omega
      · rw [hcount n hs]; omega
end Core
namespace SymZF
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-464376.lean (via LTS Wiki)
inductive Formula : ℕ → Type 0
  | mem {n : ℕ} : Fin n → Fin n → Formula n
  | eq {n : ℕ} : Fin n → Fin n → Formula n
  | bot {n : ℕ} : Formula n
  | imp {n : ℕ} : Formula n → Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n
def Sat (V : Set ZFSet.{0}) : {n : ℕ} → Formula n → (Fin n → ZFSet.{0}) → Prop
  | _, .mem i j, ρ => ρ i ∈ ρ j
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => Sat V φ ρ → Sat V ψ ρ
  | _, .all φ, ρ => ∀ x ∈ V, Sat V φ (Fin.snoc ρ x)
def IsTransitiveModel (V : Set ZFSet.{0}) : Prop :=
  ∀ ⦃x y : ZFSet.{0}⦄, y ∈ V → x ∈ y → x ∈ V
def ModelsZF (V : Set ZFSet.{0}) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, (∀ z ∈ V, z ∈ x ↔ z ∈ y) → x = y) ∧
  (∃ e ∈ V, ∀ z ∈ V, z ∉ e) ∧
  (∀ x ∈ V, ∀ y ∈ V, ∃ u ∈ V, ∀ z ∈ V, z ∈ u ↔ z = x ∨ z = y) ∧
  (∀ x ∈ V, ∃ u ∈ V, ∀ z ∈ V, z ∈ u ↔ ∃ w ∈ V, w ∈ x ∧ z ∈ w) ∧
  (∀ x ∈ V, ∃ p ∈ V, ∀ z ∈ V, z ∈ p ↔ ∀ w ∈ V, w ∈ z → w ∈ x) ∧
  (∃ w ∈ V,
    (∃ e ∈ V, (∀ z ∈ V, z ∉ e) ∧ e ∈ w) ∧
    (∀ x ∈ V, x ∈ w → ∃ s ∈ V, (∀ z ∈ V, z ∈ s ↔ z ∈ x ∨ z = x) ∧ s ∈ w)) ∧
  (∀ x ∈ V, (∃ y ∈ V, y ∈ x) → ∃ y ∈ V, y ∈ x ∧ ¬ ∃ z ∈ V, z ∈ y ∧ z ∈ x) ∧
  (∀ (n : ℕ) (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0}),
    (∀ i : Fin n, ρ i ∈ V) →
    ∀ a ∈ V, ∃ b ∈ V, ∀ x ∈ V, x ∈ b ↔ x ∈ a ∧ Sat V φ (Fin.snoc ρ x)) ∧
  (∀ (n : ℕ) (φ : Formula (n + 2)) (ρ : Fin n → ZFSet.{0}),
    (∀ i : Fin n, ρ i ∈ V) →
    ∀ a ∈ V,
      (∀ x ∈ V, x ∈ a → ∀ y₁ ∈ V, ∀ y₂ ∈ V,
        Sat V φ (Fin.snoc (Fin.snoc ρ x) y₁) →
        Sat V φ (Fin.snoc (Fin.snoc ρ x) y₂) → y₁ = y₂) →
      ∃ b ∈ V, ∀ y ∈ V, y ∈ b ↔ ∃ x ∈ V, x ∈ a ∧ Sat V φ (Fin.snoc (Fin.snoc ρ x) y))
inductive Name (Q : Type 1) : Type 1
  | mk (ι : Type) (σ : ι → Name Q) (p : ι → Q) : Name Q
namespace Name
variable {Q : Type 1}
def I : Name Q → Type
  | mk ι _ _ => ι
def c : (τ : Name Q) → τ.I → Name Q
  | mk _ σ _ => σ
def w : (τ : Name Q) → τ.I → Q
  | mk _ _ p => p
end Name
section general
variable {Q : Type 1} [PartialOrder Q]
def FEq : Name Q → Name Q → Q → Prop
  | .mk ι σ p, .mk κ τ r, q =>
    (∀ i : ι, ∀ q' ≤ q, q' ≤ p i → ∃ q'' ≤ q', ∃ j : κ, q'' ≤ r j ∧ FEq (σ i) (τ j) q'') ∧
    (∀ j : κ, ∀ q' ≤ q, q' ≤ r j → ∃ q'' ≤ q', ∃ i : ι, q'' ≤ p i ∧ FEq (σ i) (τ j) q'')
def FMem (x τ : Name Q) (q : Q) : Prop :=
  ∀ q' ≤ q, ∃ q'' ≤ q', ∃ j : τ.I, q'' ≤ τ.w j ∧ FEq x (τ.c j) q''
def Forces (K : Set (Name Q)) : {n : ℕ} → Formula n → (Fin n → Name Q) → Q → Prop
  | _, .mem i j, ρ, q => FMem (ρ i) (ρ j) q
  | _, .eq i j, ρ, q => FEq (ρ i) (ρ j) q
  | _, .bot, _, _ => False
  | _, .imp φ ψ, ρ, q => ∀ q' ≤ q, Forces K φ ρ q' → Forces K ψ ρ q'
  | _, .all φ, ρ, q => ∀ x ∈ K, Forces K φ (Fin.snoc ρ x) q
def Name.map (g : Q ≃o Q) : Name Q → Name Q
  | .mk ι σ p => .mk ι (fun i => Name.map g (σ i)) (fun i => g (p i))
def SEq : Name Q → Name Q → Prop
  | .mk ι σ p, .mk κ τ r =>
    (∀ i : ι, ∃ j : κ, p i = r j ∧ SEq (σ i) (τ j)) ∧
    (∀ j : κ, ∃ i : ι, p i = r j ∧ SEq (σ i) (τ j))
structure Supp (Q : Type 1) [PartialOrder Q] where
  D : Type 1
  ne : Nonempty D
  H : D → Set (Q ≃o Q)
  G : Set (Q ≃o Q)
  refl_mem : ∀ e, OrderIso.refl Q ∈ H e
  symm_mem : ∀ e, ∀ g ∈ H e, g.symm ∈ H e
  trans_mem : ∀ e, ∀ g ∈ H e, ∀ h ∈ H e, g.trans h ∈ H e
  sub : ∀ e, H e ⊆ G
  G_symm : ∀ g ∈ G, g.symm ∈ G
  G_trans : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G
  dir : ∀ e e', ∃ e'', H e'' ⊆ H e ∧ H e'' ⊆ H e'
  conj : ∀ g ∈ G, ∀ e, ∃ e', ∀ h ∈ H e', (g.trans h).trans g.symm ∈ H e
def HS (S : Supp Q) : Name Q → Prop
  | .mk ι σ p => (∃ e, ∀ g ∈ S.H e, SEq (Name.map g (.mk ι σ p)) (.mk ι σ p)) ∧ ∀ i, HS S (σ i)
noncomputable def val (N : Set (Name Q)) (G : Set Q) : Name Q → ZFSet.{0}
  | .mk ι σ p => ZFSet.range (fun i : {i : ι // p i ∈ G ∧ σ i ∈ N} => val N G (σ i.1))
def Vof (S : Supp Q) (N : Set (Name Q)) (G : Set Q) : Set ZFSet.{0} :=
  {x | ∃ τ ∈ N, HS S τ ∧ x = val N G τ}
structure Filt (G : Set Q) : Prop where
  ne : G.Nonempty
  up : ∀ p ∈ G, ∀ q, p ≤ q → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q
def Sk (N : Set (Name Q)) (R : List (Name Q) → Name Q → Prop) : Prop :=
  ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → (∃ y, R l y) → ∃ y ∈ N, R l y
def Dc (N : Set (Name Q)) (G : Set Q) (E : List (Name Q) → Q → Prop) : Prop :=
  ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → ∃ p ∈ G, E l p ∨ ∀ q ≤ p, ¬ E l q
def qn (q : Q) : Name Q :=
  .mk Unit (fun _ => .mk Empty (fun i => i.elim) (fun i => i.elim)) (fun _ => q)
def Cf (N : Set (Name Q)) (G : Set Q) : Prop := ∀ p ∈ G, ∃ q ∈ G, q ≤ p ∧ qn q ∈ N
def Ev (P : Set (Name Q) → Set Q → Prop) : Prop :=
  ∃ (R : Set (List (Name Q) → Name Q → Prop)) (E : Set (List (Name Q) → Q → Prop)),
    R.Countable ∧ E.Countable ∧
    ∀ N G, Filt G → Cf N G → (∀ r ∈ R, Sk N r) → (∀ e ∈ E, Dc N G e) → P N G
variable [OrderTop Q]
def chk : PSet.{0} → Name Q
  | .mk α A => .mk α (fun a => chk (A a)) (fun _ => ⊤)
def upr (σ τ : Name Q) : Name Q := .mk Bool (fun b => cond b σ τ) (fun _ => ⊤)
def pr (σ τ : Name Q) : Name Q := upr (upr σ σ) (upr σ τ)
end general
def p1_enc : {n : ℕ} → Formula n → ℕ
  | _, .mem i j => Nat.pair 0 (Nat.pair i j)
  | _, .eq i j => Nat.pair 1 (Nat.pair i j)
  | _, .bot => Nat.pair 2 0
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (p1_enc φ) (p1_enc ψ))
  | _, .all φ => Nat.pair 4 (p1_enc φ)
theorem p1_enc_inj {n : ℕ} (φ : Formula n) : ∀ ψ : Formula n, p1_enc φ = p1_enc ψ → φ = ψ := by
  induction φ with
  | mem i j =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair, Fin.val_inj] at h ⊢
    exact h
  | eq i j =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair, Fin.val_inj] at h ⊢
    exact h
  | bot =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair] at h ⊢
  | imp a b iha ihb =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩
  | all a ih =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair] at h ⊢
    exact ih _ h
instance instCountableFormula (n : ℕ) : Countable (Formula n) :=
  ⟨⟨p1_enc, fun a b h => p1_enc_inj a b h⟩⟩
section general1
variable {Q : Type 1} [PartialOrder Q]
theorem mk_eta (τ : Name Q) : Name.mk τ.I τ.c τ.w = τ := by cases τ; rfl
theorem p1_FEq_def (σ τ : Name Q) (q : Q) : FEq σ τ q ↔
    (∀ i : σ.I, ∀ q' ≤ q, q' ≤ σ.w i → ∃ q'' ≤ q', ∃ j : τ.I, q'' ≤ τ.w j ∧
      FEq (σ.c i) (τ.c j) q'') ∧
    (∀ j : τ.I, ∀ q' ≤ q, q' ≤ τ.w j → ∃ q'' ≤ q', ∃ i : σ.I, q'' ≤ σ.w i ∧
      FEq (σ.c i) (τ.c j) q'') := by
  cases σ; cases τ; exact Iff.rfl
theorem p1_SEq_def (σ τ : Name Q) : SEq σ τ ↔
    (∀ i : σ.I, ∃ j : τ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) ∧
    (∀ j : τ.I, ∃ i : σ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) := by
  cases σ; cases τ; exact Iff.rfl
theorem p1_ind {P : Name Q → Prop} (h : ∀ τ : Name Q, (∀ i, P (τ.c i)) → P τ) (τ : Name Q) :
    P τ := by
  induction τ with
  | mk ι σ p ih => exact h _ ih
theorem p1_symm_le (g : Q ≃o Q) {x y : Q} : g.symm y ≤ x ↔ y ≤ g x := by
  rw [← g.le_iff_le, g.apply_symm_apply]
theorem FEq.refl (σ : Name Q) (q : Q) : FEq σ σ q := by
  induction σ using p1_ind generalizing q with
  | h σ ih =>
    exact (p1_FEq_def _ _ _).2 ⟨fun i q' _ h => ⟨q', le_rfl, i, h, ih i _⟩,
      fun i q' _ h => ⟨q', le_rfl, i, h, ih i _⟩⟩
theorem FEq.symm {σ τ : Name Q} {q : Q} (h : FEq σ τ q) : FEq τ σ q := by
  induction σ using p1_ind generalizing τ q with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
    refine (p1_FEq_def _ _ _).2 ⟨fun j q' hq hj => ?_, fun i q' hq hi => ?_⟩
    · obtain ⟨r, hr, i, h3, h4⟩ := h2 j q' hq hj
      exact ⟨r, hr, i, h3, ih i h4⟩
    · obtain ⟨r, hr, i', h3, h4⟩ := h1 i q' hq hi
      exact ⟨r, hr, i', h3, ih i h4⟩
theorem FEq.mono {σ τ : Name Q} {q r : Q} (h : FEq σ τ q) (hr : r ≤ q) : FEq σ τ r := by
  obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
  exact (p1_FEq_def _ _ _).2 ⟨fun i q' hq => h1 i q' (hq.trans hr),
    fun i q' hq => h2 i q' (hq.trans hr)⟩
theorem FEq.trans {σ τ υ : Name Q} {q : Q} (h : FEq σ τ q) (h' : FEq τ υ q) : FEq σ υ q := by
  induction σ using p1_ind generalizing τ υ q with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
    obtain ⟨h1', h2'⟩ := (p1_FEq_def _ _ _).1 h'
    refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun k q' hq hk => ?_⟩
    · obtain ⟨r, hr, j, h3, h4⟩ := h1 i q' hq hi
      obtain ⟨s, hs, k, h5, h6⟩ := h1' j r (hr.trans hq) h3
      exact ⟨s, hs.trans hr, k, h5, ih i (h4.mono hs) h6⟩
    · obtain ⟨r, hr, j, h3, h4⟩ := h2' k q' hq hk
      obtain ⟨s, hs, i, h5, h6⟩ := h2 j r (hr.trans hq) h3
      exact ⟨s, hs.trans hr, i, h5, ih i h6 (h4.mono hs)⟩
theorem FEq.loc {σ τ : Name Q} {q : Q} (h : ∀ q' ≤ q, ∃ q'' ≤ q', FEq σ τ q'') : FEq σ τ q := by
  refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun i q' hq hi => ?_⟩
  · obtain ⟨r, hr, h1⟩ := h q' hq
    obtain ⟨s, hs, h2⟩ := ((p1_FEq_def _ _ _).1 h1).1 i r le_rfl (hr.trans hi)
    exact ⟨s, hs.trans hr, h2⟩
  · obtain ⟨r, hr, h1⟩ := h q' hq
    obtain ⟨s, hs, h2⟩ := ((p1_FEq_def _ _ _).1 h1).2 i r le_rfl (hr.trans hi)
    exact ⟨s, hs.trans hr, h2⟩
theorem FEq_iff (σ τ : Name Q) (q : Q) : FEq σ τ q ↔
    (∀ i : σ.I, ∀ q' ≤ q, q' ≤ σ.w i → FMem (σ.c i) τ q') ∧
    (∀ j : τ.I, ∀ q' ≤ q, q' ≤ τ.w j → FMem (τ.c j) σ q') := by
  rw [p1_FEq_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i q' hq hi r hr => h1 i r (hr.trans hq) (hr.trans hi), fun j q' hq hj r hr => ?_⟩
    obtain ⟨s, hs, i, h3, h4⟩ := h2 j r (hr.trans hq) (hr.trans hj)
    exact ⟨s, hs, i, h3, h4.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i q' hq hi => h1 i q' hq hi q' le_rfl, fun j q' hq hj => ?_⟩
    obtain ⟨s, hs, i, h3, h4⟩ := h2 j q' hq hj q' le_rfl
    exact ⟨s, hs, i, h3, h4.symm⟩
theorem FMem.mono {σ τ : Name Q} {q r : Q} (h : FMem σ τ q) (hr : r ≤ q) : FMem σ τ r :=
  fun q' hq => h q' (hq.trans hr)
theorem FMem.loc {σ τ : Name Q} {q : Q} (h : ∀ q' ≤ q, ∃ q'' ≤ q', FMem σ τ q'') :
    FMem σ τ q := by
  intro q' hq
  obtain ⟨r, hr, h1⟩ := h q' hq
  obtain ⟨s, hs, h2⟩ := h1 r le_rfl
  exact ⟨s, hs.trans hr, h2⟩
theorem FMem.congr {σ τ σ' τ' : Name Q} {q : Q} (h : FMem σ τ q) (h1 : FEq σ σ' q)
    (h2 : FEq τ τ' q) : FMem σ' τ' q := by
  intro q' hq
  obtain ⟨r, hr, j, h3, h4⟩ := h q' hq
  obtain ⟨s, hs, k, h5, h6⟩ := ((p1_FEq_def _ _ _).1 h2).1 j r (hr.trans hq) h3
  exact ⟨s, hs.trans hr, k, h5, (h1.mono (hs.trans (hr.trans hq))).symm.trans ((h4.mono hs).trans h6)⟩
theorem FMem.child (τ : Name Q) (i : τ.I) {q : Q} (h : q ≤ τ.w i) : FMem (τ.c i) τ q :=
  fun q' hq => ⟨q', le_rfl, i, hq.trans h, FEq.refl _ _⟩
theorem Forces.mono {K : Set (Name Q)} {n : ℕ} {φ : Formula n} {ρ : Fin n → Name Q} {q r : Q}
    (h : Forces K φ ρ q) (hr : r ≤ q) : Forces K φ ρ r := by
  induction φ generalizing q r with
  | mem i j => exact FMem.mono h hr
  | eq i j => exact FEq.mono h hr
  | bot => exact h
  | imp φ ψ _ _ => exact fun q' hq h' => h q' (hq.trans hr) h'
  | all φ ih => exact fun x hx => ih (h x hx) hr
theorem Forces.loc {K : Set (Name Q)} {n : ℕ} {φ : Formula n} {ρ : Fin n → Name Q} {q : Q}
    (h : ∀ q' ≤ q, ∃ q'' ≤ q', Forces K φ ρ q'') : Forces K φ ρ q := by
  induction φ generalizing q with
  | mem i j => exact FMem.loc h
  | eq i j => exact FEq.loc h
  | bot => obtain ⟨_, _, h1⟩ := h q le_rfl; exact h1
  | imp φ ψ _ ih =>
    intro q' hq h'
    refine ih (fun r hr => ?_)
    obtain ⟨s, hs, h1⟩ := h r (hr.trans hq)
    exact ⟨s, hs, h1 s le_rfl (Forces.mono h' (hs.trans hr))⟩
  | all φ ih =>
    intro x hx
    refine ih (fun r hr => ?_)
    obtain ⟨s, hs, h1⟩ := h r hr
    exact ⟨s, hs, h1 x hx⟩
theorem Forces.congr {K : Set (Name Q)} {n : ℕ} {φ : Formula n} {ρ ρ' : Fin n → Name Q} {q : Q}
    (h : Forces K φ ρ q) (h' : ∀ i, FEq (ρ i) (ρ' i) q) : Forces K φ ρ' q := by
  induction φ generalizing q with
  | mem i j => exact FMem.congr h (h' i) (h' j)
  | eq i j => exact ((h' i).symm.trans h).trans (h' j)
  | bot => exact h
  | imp φ ψ ih1 ih2 =>
    intro q' hq h1
    exact ih2 (h q' hq (ih1 h1 (fun i => ((h' i).mono hq).symm))) (fun i => (h' i).mono hq)
  | all φ ih =>
    intro x hx
    refine ih (h x hx) (fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact FEq.refl _ _
    · simp only [Fin.snoc_castSucc]; exact h' i
theorem SEq.refl (σ : Name Q) : SEq σ σ := by
  induction σ using p1_ind with
  | h σ ih => exact (p1_SEq_def _ _).2 ⟨fun i => ⟨i, rfl, ih i⟩, fun i => ⟨i, rfl, ih i⟩⟩
theorem SEq.symm {σ τ : Name Q} (h : SEq σ τ) : SEq τ σ := by
  induction σ using p1_ind generalizing τ with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    refine (p1_SEq_def _ _).2 ⟨fun j => ?_, fun i => ?_⟩
    · obtain ⟨i, h3, h4⟩ := h2 j; exact ⟨i, h3.symm, ih i h4⟩
    · obtain ⟨j, h3, h4⟩ := h1 i; exact ⟨j, h3.symm, ih i h4⟩
theorem SEq.trans {σ τ υ : Name Q} (h : SEq σ τ) (h' : SEq τ υ) : SEq σ υ := by
  induction σ using p1_ind generalizing τ υ with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    obtain ⟨h1', h2'⟩ := (p1_SEq_def _ _).1 h'
    refine (p1_SEq_def _ _).2 ⟨fun i => ?_, fun k => ?_⟩
    · obtain ⟨j, h3, h4⟩ := h1 i
      obtain ⟨k, h5, h6⟩ := h1' j
      exact ⟨k, h3.trans h5, ih i h4 h6⟩
    · obtain ⟨j, h3, h4⟩ := h2' k
      obtain ⟨i, h5, h6⟩ := h2 j
      exact ⟨i, h5.trans h3, ih i h6 h4⟩
theorem SEq.feq {σ τ : Name Q} (h : SEq σ τ) (q : Q) : FEq σ τ q := by
  induction σ using p1_ind generalizing τ q with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun j q' hq hj => ?_⟩
    · obtain ⟨j, h3, h4⟩ := h1 i
      exact ⟨q', le_rfl, j, h3 ▸ hi, ih i h4 _⟩
    · obtain ⟨i, h3, h4⟩ := h2 j
      exact ⟨q', le_rfl, i, h3 ▸ hj, ih i h4 _⟩
theorem SEq.map (g : Q ≃o Q) {σ τ : Name Q} (h : SEq σ τ) : SEq (σ.map g) (τ.map g) := by
  induction σ generalizing τ with
  | mk ι σ p ih =>
    obtain ⟨κ, τ, r⟩ := τ
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    refine (p1_SEq_def _ _).2 ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, h3, h4⟩ := h1 i; exact ⟨j, congrArg g h3, ih i h4⟩
    · obtain ⟨i, h3, h4⟩ := h2 j; exact ⟨i, congrArg g h3, ih i h4⟩
theorem map_map (g h : Q ≃o Q) (σ : Name Q) : (σ.map g).map h = σ.map (g.trans h) := by
  induction σ with
  | mk ι σ p ih =>
    show Name.mk ι (fun i => ((σ i).map g).map h) (fun i => h (g (p i))) =
      Name.mk ι (fun i => (σ i).map (g.trans h)) (fun i => (g.trans h) (p i))
    simp only [ih, OrderIso.trans_apply]
theorem map_refl (σ : Name Q) : σ.map (OrderIso.refl Q) = σ := by
  induction σ with
  | mk ι σ p ih =>
    show Name.mk ι (fun i => (σ i).map (OrderIso.refl Q)) (fun i => OrderIso.refl Q (p i)) = _
    simp only [ih, OrderIso.refl_apply]
theorem p1_map_symm (g : Q ≃o Q) (σ : Name Q) : (σ.map g).map g.symm = σ := by
  rw [map_map, OrderIso.self_trans_symm, map_refl]
theorem p1_symm_map (g : Q ≃o Q) (σ : Name Q) : (σ.map g.symm).map g = σ := by
  rw [map_map, OrderIso.symm_trans_self, map_refl]
theorem FEq.map (g : Q ≃o Q) {σ τ : Name Q} {q : Q} (h : FEq σ τ q) :
    FEq (σ.map g) (τ.map g) (g q) := by
  induction σ generalizing τ q with
  | mk ι σ p ih =>
    obtain ⟨κ, τ, r⟩ := τ
    obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
    refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun j q' hq hj => ?_⟩
    · obtain ⟨s, hs, j, h3, h4⟩ := h1 i (g.symm q') ((p1_symm_le g).2 hq) ((p1_symm_le g).2 hi)
      exact ⟨g s, g.le_symm_apply.1 hs, j, g.monotone h3, ih i h4⟩
    · obtain ⟨s, hs, i, h3, h4⟩ := h2 j (g.symm q') ((p1_symm_le g).2 hq) ((p1_symm_le g).2 hj)
      exact ⟨g s, g.le_symm_apply.1 hs, i, g.monotone h3, ih i h4⟩
theorem FMem.map (g : Q ≃o Q) {σ τ : Name Q} {q : Q} (h : FMem σ τ q) :
    FMem (σ.map g) (τ.map g) (g q) := by
  obtain ⟨κ, τ, r⟩ := τ
  intro q' hq
  obtain ⟨s, hs, j, h3, h4⟩ := h (g.symm q') ((p1_symm_le g).2 hq)
  exact ⟨g s, g.le_symm_apply.1 hs, j, g.monotone h3, FEq.map g h4⟩
theorem Forces.map (g : Q ≃o Q) {K : Set (Name Q)} (hK : ∀ τ ∈ K, τ.map g ∈ K)
    (hK' : ∀ τ ∈ K, τ.map g.symm ∈ K) {n : ℕ} {φ : Formula n} {ρ : Fin n → Name Q} {q : Q}
    (h : Forces K φ ρ q) : Forces K φ (fun i => (ρ i).map g) (g q) := by
  induction φ generalizing g q with
  | mem i j => exact FMem.map g h
  | eq i j => exact FEq.map g h
  | bot => exact h
  | @imp n φ ψ ih1 ih2 =>
    intro q' hq h1
    have h2 := ih1 g.symm hK' (by rwa [OrderIso.symm_symm]) h1
    simp only [p1_map_symm] at h2
    have h3 := ih2 g hK hK' (h _ ((p1_symm_le g).2 hq) h2)
    rwa [g.apply_symm_apply] at h3
  | @all n φ ih =>
    intro x hx
    have h1 := ih g hK hK' (h _ (hK' x hx))
    have h2 : (fun i => Name.map g ((Fin.snoc ρ (x.map g.symm) : Fin (n + 1) → Name Q) i)) =
        (Fin.snoc (fun i => (ρ i).map g) x : Fin (n + 1) → Name Q) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last, p1_symm_map]
      · simp only [Fin.snoc_castSucc]
    rw [← h2]; exact h1
theorem p1_lists {α : Type*} {s : Set α} (hs : s.Countable) :
    {l : List α | ∀ x ∈ l, x ∈ s}.Countable := by
  have := hs.to_subtype
  rw [← Set.range_list_map_coe]
  exact Set.countable_range _
theorem p1_closed (R : Set (List (Name Q) → Name Q → Prop)) (hR : R.Countable) :
    ∃ N : Set (Name Q), N.Countable ∧ ∀ r ∈ R, Sk N r := by
  classical
  let d : Name Q := .mk Empty (fun i => i.elim) (fun i => i.elim)
  let W : (List (Name Q) → Name Q → Prop) → List (Name Q) → Name Q := fun r l =>
    if h : ∃ y, r l y then h.choose else d
  let S : Set (Name Q) → Set (Name Q) := fun N => N ∪ ⋃ r ∈ R, (W r) '' {l | ∀ x ∈ l, x ∈ N}
  let F : ℕ → Set (Name Q) := fun k => S^[k] ∅
  have hF : ∀ k, F (k+1) = S (F k) := fun k => Function.iterate_succ_apply' _ _ _
  have hc : ∀ k, (F k).Countable := by
    intro k
    induction k with
    | zero => exact Set.countable_empty
    | succ k ih => rw [hF]; exact ih.union (hR.biUnion fun r _ => (p1_lists ih).image _)
  have hm : Monotone F := monotone_nat_of_le_succ
    (fun k => by rw [hF]; exact Set.subset_union_left)
  refine ⟨⋃ k, F k, Set.countable_iUnion hc, ?_⟩
  intro r hr l hl hy
  have : ∃ k, ∀ x ∈ l, x ∈ F k := by
    clear hy
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨k, hk⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.1 (hl a List.mem_cons_self)
      refine ⟨max k m, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hm (le_max_right _ _) hm'
      · exact hm (le_max_left _ _) (hk x hx)
  obtain ⟨k, hk⟩ := this
  refine ⟨W r l, Set.mem_iUnion.2 ⟨k+1, ?_⟩, ?_⟩
  · rw [hF]; exact Or.inr (Set.mem_biUnion hr ⟨l, hk, rfl⟩)
  · have : W r l = hy.choose := dif_pos hy
    rw [this]; exact hy.choose_spec
theorem p1_generic (C : Set Q) (hC : C.Nonempty) (D : Set (Q → Prop)) (hD : D.Countable)
    (hs : ∀ d ∈ D, ∀ p ∈ C, ∃ q ∈ C, q ≤ p ∧ (d q ∨ ∀ r ≤ q, ¬ d r)) :
    ∃ G : Set Q, Filt G ∧ (∀ p ∈ G, ∃ q ∈ G, q ≤ p ∧ q ∈ C) ∧
      ∀ d ∈ D, ∃ p ∈ G, d p ∨ ∀ q ≤ p, ¬ d q := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hD
  have step : ∀ (d : Q → Prop) (p : C), ∃ q : C, q.1 ≤ p.1 ∧
      (d ∈ D → d q.1 ∨ ∀ r ≤ q.1, ¬ d r) := by
    intro d p
    by_cases h : d ∈ D
    · obtain ⟨q, h1, h2, h3⟩ := hs d h p.1 p.2
      exact ⟨⟨q, h1⟩, h2, fun _ => h3⟩
    · exact ⟨p, le_rfl, fun h' => absurd h' h⟩
  choose st h1 h2 using step
  obtain ⟨p0, hp0⟩ := hC
  let s : ℕ → C := fun k => Nat.rec ⟨p0, hp0⟩ (fun k p => st (f k) p) k
  have hs : ∀ k, s (k+1) = st (f k) (s k) := fun k => rfl
  have ha : Antitone (fun k => (s k).1) :=
    antitone_nat_of_succ_le (fun k => by rw [hs]; exact h1 _ _)
  refine ⟨{q | ∃ k, (s k).1 ≤ q}, ⟨⟨(s 0).1, 0, le_rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro p ⟨k, hk⟩ q hq; exact ⟨k, hk.trans hq⟩
  · rintro p ⟨k, hk⟩ q ⟨m, hm⟩
    exact ⟨(s (max k m)).1, ⟨_, le_rfl⟩, (ha (le_max_left _ _)).trans hk,
      (ha (le_max_right _ _)).trans hm⟩
  · rintro p ⟨k, hk⟩
    exact ⟨(s k).1, ⟨k, le_rfl⟩, hk, (s k).2⟩
  · intro d hd
    obtain ⟨k, rfl⟩ := hf hd
    exact ⟨(s (k+1)).1, ⟨k+1, le_rfl⟩, by rw [hs]; exact h2 _ _ hd⟩
theorem qn_inj {p q : Q} (h : qn p = qn q) : p = q := by
  have h1 : ∃ i : (qn p).I, (qn p).w i = p := ⟨(), rfl⟩
  rw [h] at h1
  obtain ⟨_, h2⟩ := h1
  exact h2.symm
theorem Ev.exists_countable [Nonempty Q] {P : Set (Name Q) → Set Q → Prop}
    (h : Ev P) : ∃ N G, N.Countable ∧ P N G := by
  obtain ⟨R, E, hR, hE, h⟩ := h
  obtain ⟨q0⟩ := ‹Nonempty Q›
  let T : (List (Name Q) → Q → Prop) → List (Name Q) → Name Q → Prop := fun e l y =>
    ∃ p l' q, l = qn p :: l' ∧ y = qn q ∧ q ≤ p ∧ (e l' q ∨ ∀ r ≤ q, ¬ e l' r)
  obtain ⟨N, hN, hS⟩ := p1_closed (R ∪ (T '' E ∪ {fun _ y => y = qn q0}))
    (hR.union ((hE.image T).union (Set.countable_singleton _)))
  have h0 : qn q0 ∈ N := by
    obtain ⟨y, hy, rfl⟩ := hS (fun _ y => y = qn q0) (Or.inr (Or.inr rfl)) [] (by simp) ⟨_, rfl⟩
    exact hy
  obtain ⟨G, hG, hC, hd⟩ := p1_generic {q | qn q ∈ N} ⟨q0, h0⟩
    (⋃ e ∈ E, e '' {l | ∀ x ∈ l, x ∈ N}) (hE.biUnion fun e _ => (p1_lists hN).image _) (by
      intro d hd p hp
      obtain ⟨e, he, l, hl, rfl⟩ := Set.mem_iUnion₂.1 hd
      have h1 : ∃ q ≤ p, e l q ∨ ∀ r ≤ q, ¬ e l r := by
        by_cases h : ∃ q ≤ p, e l q
        · obtain ⟨q, h1, h2⟩ := h; exact ⟨q, h1, Or.inl h2⟩
        · exact ⟨p, le_rfl, Or.inr fun r hr hd => h ⟨r, hr, hd⟩⟩
      obtain ⟨q, h1, h2⟩ := h1
      obtain ⟨_, hy, p', l', q', h3, rfl, h4, h5⟩ := hS (T e) (Or.inr (Or.inl ⟨e, he, rfl⟩))
        (qn p :: l) (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hp
          · exact hl x hx) ⟨_, p, l, q, rfl, rfl, h1, h2⟩
      obtain ⟨h6, rfl⟩ := List.cons.inj h3
      obtain rfl := qn_inj h6
      exact ⟨q', hy, h4, h5⟩)
  exact ⟨N, G, hN, h N G hG hC (fun r hr => hS r (Or.inl hr))
    (fun e he l hl => hd _ (Set.mem_biUnion he ⟨l, hl, rfl⟩))⟩
theorem Ev.mono {P P' : Set (Name Q) → Set Q → Prop} (h : Ev P) (h' : ∀ N G, P N G → P' N G) :
    Ev P' := by
  obtain ⟨R, E, hR, hE, h⟩ := h
  exact ⟨R, E, hR, hE, fun N G a a' b c => h' N G (h N G a a' b c)⟩
theorem Ev.and {P P' : Set (Name Q) → Set Q → Prop} (h : Ev P) (h' : Ev P') :
    Ev (fun N G => P N G ∧ P' N G) := by
  obtain ⟨R, E, hR, hE, h⟩ := h
  obtain ⟨R', E', hR', hE', h'⟩ := h'
  exact ⟨R ∪ R', E ∪ E', hR.union hR', hE.union hE', fun N G a a' b c =>
    ⟨h N G a a' (fun r hr => b r (Or.inl hr)) (fun r hr => c r (Or.inl hr)),
      h' N G a a' (fun r hr => b r (Or.inr hr)) (fun r hr => c r (Or.inr hr))⟩⟩
theorem Ev.all {ι : Sort*} [Countable ι] {P : ι → Set (Name Q) → Set Q → Prop}
    (h : ∀ i, Ev (P i)) : Ev (fun N G => ∀ i, P i N G) := by
  choose R E hR hE h using h
  exact ⟨⋃ i, R i, ⋃ i, E i, Set.countable_iUnion hR, Set.countable_iUnion hE,
    fun N G a a' b c i => h i N G a a' (fun r hr => b r (Set.mem_iUnion.2 ⟨i, hr⟩))
      (fun r hr => c r (Set.mem_iUnion.2 ⟨i, hr⟩))⟩
theorem Ev.filt : Ev (fun (_ : Set (Name Q)) G => Filt G) :=
  ⟨∅, ∅, Set.countable_empty, Set.countable_empty, fun _ _ h _ _ _ => h⟩
theorem Ev.cf : Ev (fun (N : Set (Name Q)) G => Cf N G) :=
  ⟨∅, ∅, Set.countable_empty, Set.countable_empty, fun _ _ _ h _ _ => h⟩
theorem Ev.sk (R : List (Name Q) → Name Q → Prop) : Ev (fun N _ => Sk N R) :=
  ⟨{R}, ∅, Set.countable_singleton _, Set.countable_empty, fun _ _ _ _ h _ => h R rfl⟩
theorem Ev.dc (E : List (Name Q) → Q → Prop) : Ev (fun N G => Dc N G E) :=
  ⟨∅, {E}, Set.countable_empty, Set.countable_singleton _, fun _ _ _ _ _ h => h E rfl⟩
theorem Ev.skg (R : Q → List (Name Q) → Name Q → Prop)
    (hR : ∀ l y p q, q ≤ p → R p l y → R q l y) :
    Ev (fun N G => ∀ p ∈ G, ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → (∃ y, R p l y) →
      ∃ q ∈ G, q ≤ p ∧ ∃ y ∈ N, R q l y) :=
  (Ev.cf.and (Ev.sk (fun l y => ∃ q l', l = qn q :: l' ∧ R q l' y))).mono
    fun N G ⟨hc, h⟩ p hp l hl ⟨y, hy⟩ => by
    obtain ⟨q, hq, h1, h2⟩ := hc p hp
    obtain ⟨y', hy', q', l', h3, h4⟩ := h (qn q :: l) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2
      · exact hl x hx) ⟨y, q, l, rfl, hR _ _ _ _ h1 hy⟩
    obtain ⟨h5, rfl⟩ := List.cons.inj h3
    obtain rfl := qn_inj h5
    exact ⟨q, hq, h1, y', hy', h4⟩
theorem Ev.const (c : Name Q) : Ev (fun N _ => c ∈ N) :=
  (Ev.sk (fun _ y => y = c)).mono fun N _ h => by
    obtain ⟨y, hy, rfl⟩ := h [] (by simp) ⟨c, rfl⟩
    exact hy
theorem Ev.op (F : List (Name Q) → Name Q) :
    Ev (fun N _ => ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → F l ∈ N) :=
  (Ev.sk (fun l y => y = F l)).mono fun N _ h l hl => by
    obtain ⟨y, hy, rfl⟩ := h l hl ⟨_, rfl⟩
    exact hy
theorem p1_dc {n : ℕ} (E : (Fin n → Name Q) → Q → Prop) : Ev (fun N G =>
    ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → ∃ p ∈ G, E ρ p ∨ ∀ q ≤ p, ¬ E ρ q) :=
  (Ev.dc (fun l q => ∃ ρ : Fin n → Name Q, l = List.ofFn ρ ∧ E ρ q)).mono fun N G h ρ hρ => by
    obtain ⟨p, hp, h1⟩ := h (List.ofFn ρ) (by
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact hρ i)
    refine ⟨p, hp, h1.imp ?_ ?_⟩
    · rintro ⟨ρ', h2, h3⟩
      rwa [List.ofFn_injective h2]
    · exact fun h2 q hq h3 => h2 q hq ⟨ρ, rfl, h3⟩
theorem p1_sk {n : ℕ} (R : (Fin n → Name Q) → Name Q → Prop) : Ev (fun N (_ : Set Q) =>
    ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → (∃ y, R ρ y) → ∃ y ∈ N, R ρ y) :=
  (Ev.sk (fun l y => ∃ ρ : Fin n → Name Q, l = List.ofFn ρ ∧ R ρ y)).mono fun N G h ρ hρ hy => by
    obtain ⟨y, hy, ρ', h2, h3⟩ := h (List.ofFn ρ) (by
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact hρ i) (by obtain ⟨y, hy⟩ := hy; exact ⟨y, ρ, rfl, hy⟩)
    exact ⟨y, hy, by rwa [List.ofFn_injective h2]⟩
theorem p1_skg {n : ℕ} (R : Q → (Fin n → Name Q) → Name Q → Prop)
    (hR : ∀ ρ y p q, q ≤ p → R p ρ y → R q ρ y) : Ev (fun N G =>
    ∀ p ∈ G, ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → (∃ y, R p ρ y) →
      ∃ q ∈ G, q ≤ p ∧ ∃ y ∈ N, R q ρ y) :=
  (Ev.skg (fun q l y => ∃ ρ : Fin n → Name Q, l = List.ofFn ρ ∧ R q ρ y)
    (fun _ _ p q h ⟨ρ, h1, h2⟩ => ⟨ρ, h1, hR _ _ p q h h2⟩)).mono fun N G h p hp ρ hρ hy => by
    obtain ⟨q, hq, h1, y, hy, ρ', h2, h3⟩ := h p hp (List.ofFn ρ) (by
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact hρ i) (by obtain ⟨y, hy⟩ := hy; exact ⟨y, ρ, rfl, hy⟩)
    exact ⟨q, hq, h1, y, hy, by rwa [List.ofFn_injective h2]⟩
theorem p1_dense {n : ℕ} (E : (Fin n → Name Q) → Q → Prop) : Ev (fun N G =>
    ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → (∃ p ∈ G, ∀ q ≤ p, ∃ r ≤ q, E ρ r) → ∃ r ∈ G, E ρ r) :=
  (Ev.filt.and (p1_dc E)).mono fun N G ⟨hG, h⟩ ρ hρ ⟨p, hp, h1⟩ => by
    obtain ⟨q, hq, h2 | h2⟩ := h ρ hρ
    · exact ⟨q, hq, h2⟩
    · obtain ⟨r, hr, h3, h4⟩ := hG.dir p hp q hq
      obtain ⟨s, hs, h5⟩ := h1 r h3
      exact (h2 s (hs.trans h4) h5).elim
theorem val_mem (N : Set (Name Q)) (G : Set Q) (τ : Name Q) (z : ZFSet.{0}) :
    z ∈ val N G τ ↔ ∃ i : τ.I, τ.w i ∈ G ∧ τ.c i ∈ N ∧ z = val N G (τ.c i) := by
  obtain ⟨ι, σ, p⟩ := τ
  show z ∈ ZFSet.range (fun i : {i : ι // p i ∈ G ∧ σ i ∈ N} => val N G (σ i.1)) ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i, h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨⟨i, h1, h2⟩, rfl⟩
theorem p1_ev_ext : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ x ∈ N, ∀ τ ∈ N,
    ∀ p ∈ G, FMem x τ p → ∃ q ∈ G, q ≤ p ∧ ∃ j : τ.I, τ.c j ∈ N ∧ q ≤ τ.w j ∧ FEq x (τ.c j) q) := by
  refine (Ev.filt.and ((p1_dense (Q := Q) (n := 2) (fun ρ q => ∃ j : (ρ 1).I, q ≤ (ρ 1).w j ∧
    FEq (ρ 0) ((ρ 1).c j) q)).and (p1_skg (n := 2) (fun r ρ y =>
      ∃ j : (ρ 1).I, y = (ρ 1).c j ∧ r ≤ (ρ 1).w j ∧ FEq (ρ 0) y r)
      (fun _ _ _ _ h ⟨j, h1, h2, h3⟩ => ⟨j, h1, h.trans h2, h3.mono h⟩)))).mono ?_
  rintro N G ⟨hG, h1, h2⟩ x hx τ hτ p hp h
  have hN : ∀ i, (![x, τ] : Fin 2 → Name Q) i ∈ N := by
    intro i; fin_cases i <;> assumption
  obtain ⟨r, hr, j, h3, h4⟩ := h1 ![x, τ] hN ⟨p, hp, h⟩
  obtain ⟨r', hr', -, _, hy, j', rfl, h5, h6⟩ := h2 r hr ![x, τ] hN ⟨_, j, rfl, h3, h4⟩
  obtain ⟨s, hs, h7, h8⟩ := hG.dir p hp r' hr'
  exact ⟨s, hs, h7, j', hy, h8.trans h5, FEq.mono h6 h8⟩
theorem p1_ev_sub : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ σ ∈ N, ∀ τ ∈ N,
    (∃ p ∈ G, ∀ i, ∀ q ≤ p, q ≤ σ.w i → FMem (σ.c i) τ q) ∨
    ∃ q ∈ G, ∃ i, σ.c i ∈ N ∧ q ≤ σ.w i ∧ ∀ q' ≤ q, ¬ FMem (σ.c i) τ q') := by
  refine ((p1_dc (Q := Q) (n := 2) (fun ρ q => ∃ i : (ρ 0).I, q ≤ (ρ 0).w i ∧
    ∀ q' ≤ q, ¬ FMem ((ρ 0).c i) (ρ 1) q')).and (p1_skg (n := 2) (fun r ρ y =>
      ∃ i : (ρ 0).I, y = (ρ 0).c i ∧ r ≤ (ρ 0).w i ∧ ∀ q' ≤ r, ¬ FMem y (ρ 1) q')
      (fun _ _ _ _ h ⟨i, h1, h2, h3⟩ =>
        ⟨i, h1, h.trans h2, fun q' hq' => h3 q' (hq'.trans h)⟩))).mono ?_
  rintro N G ⟨h1, h2⟩ σ hσ τ hτ
  have hN : ∀ i, (![σ, τ] : Fin 2 → Name Q) i ∈ N := by
    intro i; fin_cases i <;> assumption
  obtain ⟨p, hp, ⟨i, h3, h4⟩ | h3⟩ := h1 ![σ, τ] hN
  · obtain ⟨p', hp', -, _, hy, i', rfl, h5, h6⟩ := h2 p hp ![σ, τ] hN ⟨_, i, rfl, h3, h4⟩
    exact Or.inr ⟨p', hp', i', hy, h5, h6⟩
  · refine Or.inl ⟨p, hp, fun i q hq hi => FMem.loc fun q' hq' => ?_⟩
    by_contra h5
    exact h3 q' (hq'.trans hq) ⟨i, hq'.trans hi, fun r hr hf => h5 ⟨r, hr, hf⟩⟩
theorem ev_eq : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ x ∈ N, ∀ τ ∈ N,
    (val N G x = val N G τ ↔ ∃ p ∈ G, FEq x τ p)) := by
  refine (Ev.filt.and (p1_ev_ext.and p1_ev_sub)).mono ?_
  rintro N G ⟨hG, hA, hB⟩ σ
  induction σ using p1_ind with
  | h σ ih =>
    intro hσ τ hτ
    constructor
    · intro h
      obtain ⟨p1, hp1, h1⟩ | ⟨q, hq, i, h1, h2, h3⟩ := hB σ hσ τ hτ
      · obtain ⟨p2, hp2, h2⟩ | ⟨q, hq, j, h2, h3, h4⟩ := hB τ hτ σ hσ
        · obtain ⟨r, hr, h3, h4⟩ := hG.dir p1 hp1 p2 hp2
          exact ⟨r, hr, (FEq_iff _ _ _).2 ⟨fun i q hq => h1 i q (hq.trans h3),
            fun i q hq => h2 i q (hq.trans h4)⟩⟩
        · exfalso
          have h5 : val N G (τ.c j) ∈ val N G σ := by
            rw [h, val_mem]; exact ⟨j, hG.up _ hq _ h3, h2, rfl⟩
          obtain ⟨i, h6, h7, h8⟩ := (val_mem _ _ _ _).1 h5
          obtain ⟨p, hp, h9⟩ := (ih i h7 _ h2).1 h8.symm
          obtain ⟨r, hr, h10, h11⟩ := hG.dir p hp q hq
          obtain ⟨s, hs, h12, h13⟩ := hG.dir r hr _ h6
          exact h4 s (h12.trans h11) ((FMem.child σ i h13).congr (h9.mono (h12.trans h10))
            (FEq.refl _ _))
      · exfalso
        have h5 : val N G (σ.c i) ∈ val N G τ := by
          rw [← h, val_mem]; exact ⟨i, hG.up _ hq _ h2, h1, rfl⟩
        obtain ⟨j, h6, h7, h8⟩ := (val_mem _ _ _ _).1 h5
        obtain ⟨p, hp, h9⟩ := (ih i h1 _ h7).1 h8
        obtain ⟨r, hr, h10, h11⟩ := hG.dir p hp q hq
        obtain ⟨s, hs, h12, h13⟩ := hG.dir r hr _ h6
        exact h3 s (h12.trans h11) ((FMem.child τ j h13).congr (h9.mono (h12.trans h10)).symm
          (FEq.refl _ _))
    · rintro ⟨p, hp, h⟩
      obtain ⟨h1, h2⟩ := (FEq_iff _ _ _).1 h
      ext z
      rw [val_mem, val_mem]
      constructor
      · rintro ⟨i, h3, h4, rfl⟩
        obtain ⟨q, hq, h5, h6⟩ := hG.dir p hp _ h3
        obtain ⟨r, hr, _, j, h7, h8, h9⟩ := hA _ h4 _ hτ q hq (h1 i q h5 h6)
        exact ⟨j, hG.up _ hr _ h8, h7, (ih i h4 _ h7).2 ⟨r, hr, h9⟩⟩
      · rintro ⟨j, h3, h4, rfl⟩
        obtain ⟨q, hq, h5, h6⟩ := hG.dir p hp _ h3
        obtain ⟨r, hr, _, i, h7, h8, h9⟩ := hA _ h4 _ hσ q hq (h2 j q h5 h6)
        exact ⟨i, hG.up _ hr _ h8, h7, ((ih i h7 _ h4).2 ⟨r, hr, h9.symm⟩).symm⟩
theorem ev_mem : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ x ∈ N, ∀ τ ∈ N,
    (val N G x ∈ val N G τ ↔ ∃ p ∈ G, FMem x τ p)) := by
  refine (Ev.filt.and (p1_ev_ext.and ev_eq)).mono ?_
  rintro N G ⟨hG, hA, hE⟩ x hx τ hτ
  constructor
  · intro h
    obtain ⟨j, h1, h2, h3⟩ := (val_mem _ _ _ _).1 h
    obtain ⟨p, hp, h4⟩ := (hE x hx _ h2).1 h3
    obtain ⟨r, hr, h5, h6⟩ := hG.dir p hp _ h1
    exact ⟨r, hr, (FMem.child τ j h6).congr (h4.mono h5).symm (FEq.refl _ _)⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨r, hr, _, j, h7, h8, h9⟩ := hA x hx _ hτ p hp h
    exact (val_mem _ _ _ _).2 ⟨j, hG.up _ hr _ h8, h7, (hE x hx _ h7).2 ⟨r, hr, h9⟩⟩
theorem p1_val_snoc (N : Set (Name Q)) (G : Set Q) {n : ℕ} (ρ : Fin n → Name Q) (x : Name Q) :
    (fun i => val N G ((Fin.snoc ρ x : Fin (n + 1) → Name Q) i)) =
      (Fin.snoc (fun i => val N G (ρ i)) (val N G x) : Fin (n + 1) → ZFSet.{0}) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
theorem ev_sat (S : Supp Q) : Ev (fun (N : Set (Name Q)) (G : Set Q) =>
    ∀ (n : ℕ) (φ : Formula n) (ρ : Fin n → Name Q), (∀ i, ρ i ∈ N ∧ HS S (ρ i)) →
      (Sat (Vof S N G) φ (fun i => val N G (ρ i)) ↔
        ∃ p ∈ G, Forces {τ | HS S τ} φ ρ p)) := by
  have hC := Ev.all fun n : ℕ => Ev.all fun φ : Formula n =>
    p1_dc (Q := Q) (n := n) (fun ρ q => Forces {τ | HS S τ} φ ρ q)
  have hD := Ev.all fun n : ℕ => Ev.all fun φ : Formula (n + 1) =>
    p1_dc (Q := Q) (n := n) (fun ρ q => ∃ x, HS S x ∧
      ∀ q' ≤ q, ¬ Forces {τ | HS S τ} φ (Fin.snoc ρ x) q')
  have hS := Ev.all fun n : ℕ => Ev.all fun φ : Formula (n + 1) =>
    p1_skg (Q := Q) (n := n) (fun q ρ x => HS S x ∧
      ∀ q' ≤ q, ¬ Forces {τ | HS S τ} φ (Fin.snoc ρ x) q')
      (fun _ _ _ _ h ⟨h1, h2⟩ => ⟨h1, fun q' hq' => h2 q' (hq'.trans h)⟩)
  refine (Ev.filt.and (ev_mem.and (ev_eq.and (hC.and (hD.and hS))))).mono ?_
  rintro N G ⟨hG, hM, hE, hC, hD, hS⟩ n φ
  induction φ with
  | mem i j => exact fun ρ hρ => hM _ (hρ i).1 _ (hρ j).1
  | eq i j => exact fun ρ hρ => hE _ (hρ i).1 _ (hρ j).1
  | bot => exact fun ρ hρ => ⟨fun h => h.elim, fun ⟨_, _, h⟩ => h.elim⟩
  | @imp n φ ψ ih1 ih2 =>
    intro ρ hρ
    constructor
    · intro h
      obtain ⟨p, hp, h1 | h1⟩ := hC n φ ρ (fun i => (hρ i).1)
      · obtain ⟨q, hq, h2⟩ := (ih2 ρ hρ).1 (h ((ih1 ρ hρ).2 ⟨p, hp, h1⟩))
        exact ⟨q, hq, fun r hr _ => h2.mono hr⟩
      · exact ⟨p, hp, fun r hr h2 => (h1 r hr h2).elim⟩
    · rintro ⟨p, hp, h⟩ h1
      obtain ⟨q, hq, h2⟩ := (ih1 ρ hρ).1 h1
      obtain ⟨r, hr, h3, h4⟩ := hG.dir p hp q hq
      exact (ih2 ρ hρ).2 ⟨r, hr, h r h3 (h2.mono h4)⟩
  | @all n φ ih =>
    intro ρ hρ
    have hs : ∀ x, x ∈ N → HS S x → ∀ i, (Fin.snoc ρ x : Fin (n + 1) → Name Q) i ∈ N ∧
        HS S ((Fin.snoc ρ x : Fin (n + 1) → Name Q) i) := by
      intro x h1 h2 i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact ⟨h1, h2⟩
      · simp only [Fin.snoc_castSucc]; exact hρ i
    constructor
    · intro h
      obtain ⟨p, hp, h1 | h1⟩ := hD n φ ρ (fun i => (hρ i).1)
      · exfalso
        obtain ⟨p', hp', -, x, hx, h2, h3⟩ := hS n φ p hp ρ (fun i => (hρ i).1) h1
        have h4 : Sat (Vof S N G) φ (Fin.snoc (fun i => val N G (ρ i)) (val N G x)) :=
          h _ ⟨x, hx, h2, rfl⟩
        rw [← p1_val_snoc] at h4
        obtain ⟨q, hq, h5⟩ := (ih _ (hs x hx h2)).1 h4
        obtain ⟨r, hr, h6, h7⟩ := hG.dir p' hp' q hq
        exact h3 r h6 (h5.mono h7)
      · refine ⟨p, hp, fun x hx => Forces.loc fun q hq => ?_⟩
        by_contra h2
        exact h1 q hq ⟨x, hx, fun r hr h3 => h2 ⟨r, hr, h3⟩⟩
    · rintro ⟨p, hp, h⟩ z ⟨x, hx, h2, rfl⟩
      rw [← p1_val_snoc]
      exact (ih _ (hs x hx h2)).2 ⟨p, hp, h x h2⟩
theorem p1_HS_def (S : Supp Q) (τ : Name Q) : HS S τ ↔
    (∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ) ∧ ∀ i, HS S (τ.c i) := by
  cases τ; exact Iff.rfl
theorem HS.child {S : Supp Q} {τ : Name Q} (h : HS S τ) (i : τ.I) : HS S (τ.c i) :=
  ((p1_HS_def S τ).1 h).2 i
theorem HS.supp {S : Supp Q} {τ : Name Q} (h : HS S τ) :
    ∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ := ((p1_HS_def S τ).1 h).1
theorem HS.intro {S : Supp Q} {τ : Name Q} (e : S.D)
    (h : ∀ g ∈ S.H e, ∀ i : τ.I, ∃ j : τ.I, g (τ.w i) = τ.w j ∧ SEq ((τ.c i).map g) (τ.c j))
    (h' : ∀ i : τ.I, HS S (τ.c i)) : HS S τ := by
  refine (p1_HS_def S τ).2 ⟨⟨e, fun g hg => ?_⟩, h'⟩
  have h2 := h g hg
  have h3 := h g.symm (S.symm_mem e g hg)
  clear h h'
  obtain ⟨ι, σ, p⟩ := τ
  refine (p1_SEq_def _ _).2 ⟨h2, fun j => ?_⟩
  obtain ⟨i, h4, h5⟩ := h3 j
  refine ⟨i, (g.symm_apply_eq.1 h4).symm, ?_⟩
  have h6 := SEq.map g h5
  rw [p1_symm_map] at h6
  exact h6.symm
theorem Vof_transitive (S : Supp Q) (N : Set (Name Q)) (G : Set Q) :
    IsTransitiveModel (Vof S N G) := by
  rintro x _ ⟨τ, h1, h2, rfl⟩ hx
  obtain ⟨i, h3, h4, rfl⟩ := (val_mem _ _ _ _).1 hx
  exact ⟨_, h4, h2.child i, rfl⟩
variable [OrderTop Q]
theorem Filt.top {G : Set Q} (h : Filt G) : (⊤ : Q) ∈ G := by
  obtain ⟨p, hp⟩ := h.ne
  exact h.up p hp _ le_top
theorem map_chk (g : Q ≃o Q) (x : PSet.{0}) : (chk x).map g = chk x := by
  induction x with
  | mk α A ih =>
    show Name.mk α (fun a => (chk (A a)).map g) (fun _ => g ⊤) =
      Name.mk α (fun a => chk (A a)) (fun _ => ⊤)
    simp only [ih, OrderIso.map_top]
theorem map_upr (g : Q ≃o Q) (σ τ : Name Q) : (upr σ τ).map g = upr (σ.map g) (τ.map g) := by
  show Name.mk Bool (fun b => (cond b σ τ).map g) (fun _ => g ⊤) =
    Name.mk Bool (fun b => cond b (σ.map g) (τ.map g)) (fun _ => ⊤)
  have : (fun b => (cond b σ τ).map g) = fun b => cond b (σ.map g) (τ.map g) := by
    funext b; cases b <;> rfl
  rw [this, OrderIso.map_top]
theorem map_pr (g : Q ≃o Q) (σ τ : Name Q) : (pr σ τ).map g = pr (σ.map g) (τ.map g) := by
  simp only [SymZF.pr, map_upr]
theorem SEq.upr {σ τ σ' τ' : Name Q} (h : SEq σ σ') (h' : SEq τ τ') :
    SEq (upr σ τ) (upr σ' τ') := by
  have h1 : ∀ b : Bool, SEq (cond b σ τ) (cond b σ' τ') := by
    intro b; cases b
    · exact h'
    · exact h
  exact (p1_SEq_def _ _).2 ⟨fun b => ⟨b, rfl, h1 b⟩, fun b => ⟨b, rfl, h1 b⟩⟩
theorem SEq.pr {σ τ σ' τ' : Name Q} (h : SEq σ σ') (h' : SEq τ τ') : SEq (pr σ τ) (pr σ' τ') :=
  SEq.upr (SEq.upr h h) (SEq.upr h h')
theorem HS.chk (S : Supp Q) (x : PSet.{0}) : HS S (chk x) := by
  induction x with
  | mk α A ih =>
    exact (p1_HS_def S _).2 ⟨⟨S.ne.some, fun g _ => by rw [map_chk]; exact SEq.refl _⟩, ih⟩
theorem HS.upr {S : Supp Q} {σ τ : Name Q} (h : HS S σ) (h' : HS S τ) : HS S (upr σ τ) := by
  obtain ⟨e, he⟩ := h.supp
  obtain ⟨e', he'⟩ := h'.supp
  obtain ⟨d, hd, hd'⟩ := S.dir e e'
  refine (p1_HS_def S _).2 ⟨⟨d, fun g hg => ?_⟩, fun b => ?_⟩
  · rw [map_upr]
    exact SEq.upr (he g (hd hg)) (he' g (hd' hg))
  · cases b
    · exact h'
    · exact h
theorem HS.pr {S : Supp Q} {σ τ : Name Q} (h : HS S σ) (h' : HS S τ) : HS S (pr σ τ) :=
  HS.upr (HS.upr h h) (HS.upr h h')
theorem ev_upr_mem : Ev (fun (N : Set (Name Q)) (_ : Set Q) =>
    ∀ σ ∈ N, ∀ τ ∈ N, upr σ τ ∈ N ∧ pr σ τ ∈ N) := by
  refine ((p1_sk (Q := Q) (n := 2) (fun ρ y => y = upr (ρ 0) (ρ 1))).and
    (p1_sk (Q := Q) (n := 2) (fun ρ y => y = pr (ρ 0) (ρ 1)))).mono ?_
  rintro N G ⟨h1, h2⟩ σ hσ τ hτ
  have hN : ∀ i, (![σ, τ] : Fin 2 → Name Q) i ∈ N := by
    intro i; fin_cases i <;> assumption
  obtain ⟨y, hy, rfl⟩ := h1 ![σ, τ] hN ⟨_, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h2 ![σ, τ] hN ⟨_, rfl⟩
  exact ⟨hy, hz⟩
theorem p1_val_upr {N : Set (Name Q)} {G : Set Q} (hG : Filt G) {σ τ : Name Q} (hσ : σ ∈ N)
    (hτ : τ ∈ N) : val N G (upr σ τ) = {val N G σ, val N G τ} := by
  ext z
  rw [val_mem, ZFSet.mem_pair]
  constructor
  · rintro ⟨b, _, _, rfl⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨true, hG.top, hσ, rfl⟩
    · exact ⟨false, hG.top, hτ, rfl⟩
theorem ev_val_upr : Ev (fun (N : Set (Name Q)) (G : Set Q) =>
    ∀ σ ∈ N, ∀ τ ∈ N, val N G (upr σ τ) = {val N G σ, val N G τ}) :=
  Ev.filt.mono fun _ _ hG _ hσ _ hτ => p1_val_upr hG hσ hτ
theorem ev_val_pr : Ev (fun (N : Set (Name Q)) (G : Set Q) =>
    ∀ σ ∈ N, ∀ τ ∈ N, val N G (pr σ τ) = ZFSet.pair (val N G σ) (val N G τ)) := by
  refine (Ev.filt.and ev_upr_mem).mono ?_
  rintro N G ⟨hG, h⟩ σ hσ τ hτ
  show val N G (upr (upr σ σ) (upr σ τ)) = {{val N G σ}, {val N G σ, val N G τ}}
  rw [p1_val_upr hG (h σ hσ σ hσ).1 (h σ hσ τ hτ).1, p1_val_upr hG hσ hσ, p1_val_upr hG hσ hτ,
    ZFSet.pair_eq_singleton]
theorem ev_val_nat : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ k : ℕ,
    (SymZF.chk (PSet.ofNat k) : Name Q) ∈ N ∧
      val N G (SymZF.chk (PSet.ofNat k)) = ZFSet.mk (PSet.ofNat k)) := by
  refine (Ev.filt.and (Ev.all fun k : ℕ => Ev.const (SymZF.chk (PSet.ofNat k) : Name Q))).mono ?_
  rintro N G ⟨hG, h⟩ k
  refine ⟨h k, ?_⟩
  induction k with
  | zero =>
    ext z
    rw [val_mem]
    constructor
    · rintro ⟨i, _⟩; exact PEmpty.elim i
    · intro hz; exact (ZFSet.notMem_empty z hz).elim
  | succ k ih =>
    have key : ∀ y : PSet.{0}, (SymZF.chk y : Name Q) ∈ N → val N G (SymZF.chk y) = ZFSet.mk y →
        val N G (SymZF.chk (insert y y)) = insert (ZFSet.mk y) (ZFSet.mk y) := by
      rintro ⟨α, A⟩ hy h1
      ext z
      rw [val_mem, ZFSet.mem_insert_iff, ← h1]
      constructor
      · rintro ⟨i, h2, h3, h4⟩
        cases i with
        | none => exact Or.inl h4
        | some i => exact Or.inr ((val_mem _ _ _ _).2 ⟨i, h2, h3, h4⟩)
      · rintro (h2 | h2)
        · exact ⟨none, hG.top, hy, h2⟩
        · obtain ⟨i, h4, h5, h6⟩ := (val_mem _ _ _ _).1 h2
          exact ⟨some i, h4, h5, h6⟩
    exact key _ (h k) ih
end general1
section general2
variable {Q : Type 1} [PartialOrder Q]
theorem p2_HS_iff (S : Supp Q) (τ : Name Q) :
    HS S τ ↔ (∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ) ∧ ∀ i : τ.I, HS S (τ.c i) := by
  cases τ; exact Iff.rfl
omit [PartialOrder Q] in
theorem p2_SEq_iff (σ τ : Name Q) : SEq σ τ ↔
    (∀ i : σ.I, ∃ j : τ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) ∧
    (∀ j : τ.I, ∃ i : σ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) := by
  cases σ; cases τ; exact Iff.rfl
theorem HS.map {S : Supp Q} {τ : Name Q} (h : HS S τ) {g : Q ≃o Q} (hg : g ∈ S.G) :
    HS S (τ.map g) := by
  induction τ with
  | mk ι σ p ih =>
    obtain ⟨⟨e, he⟩, hc⟩ := h
    obtain ⟨e', he'⟩ := S.conj g hg e
    refine ⟨⟨e', fun h hh => ?_⟩, fun i => ih i (hc i)⟩
    have h1 := (he _ (he' h hh)).map g
    have h2 : ((g.trans h).trans g.symm).trans g = g.trans h := by
      apply OrderIso.ext; funext q
      simp [OrderIso.trans_apply]
    show SEq (((Name.mk ι σ p).map g).map h) ((Name.mk ι σ p).map g)
    rw [map_map] at h1 ⊢
    rw [h2] at h1
    exact h1
theorem p2_supp {a : Name Q} {g : Q ≃o Q} (h : SEq (a.map g) a) (i : a.I) :
    ∃ j : a.I, g (a.w i) = a.w j ∧ SEq ((a.c i).map g) (a.c j) := by
  cases a; exact h.1 i
theorem p2_HS_congr {S : Supp Q} {σ τ : Name Q} (h : SEq σ τ) (hσ : HS S σ) : HS S τ := by
  induction σ generalizing τ with
  | mk ι σ p ih =>
    obtain ⟨⟨e, he⟩, hc⟩ := hσ
    rw [p2_HS_iff]
    refine ⟨⟨e, fun g hg => (h.symm.map g).trans ((he g hg).trans h)⟩, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := ((p2_SEq_iff _ _).1 h).2 j
    exact ih i hi (hc i)
theorem p2_forces_map {S : Supp Q} {g : Q ≃o Q} (hg : g ∈ S.G) {n : ℕ} {φ : Formula n}
    {ρ ρ' : Fin n → Name Q} {q : Q} (h : Forces {τ | HS S τ} φ ρ q)
    (h' : ∀ i, SEq ((ρ i).map g) (ρ' i)) : Forces {τ | HS S τ} φ ρ' (g q) :=
  (Forces.map (K := {τ | HS S τ}) g (fun _ hτ => HS.map (S := S) hτ hg)
    (fun _ hτ => HS.map (S := S) hτ (S.G_symm _ hg)) h).congr (fun i => (h' i).feq _)
omit [PartialOrder Q] in
theorem p2_snoc {n : ℕ} (R : Name Q → Name Q → Prop) {ρ ρ' : Fin n → Name Q} {x x' : Name Q}
    (h : ∀ i, R (ρ i) (ρ' i)) (hx : R x x') :
    ∀ i, R ((Fin.snoc ρ x : Fin (n+1) → Name Q) i) ((Fin.snoc ρ' x' : Fin (n+1) → Name Q) i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using h j
theorem p2_supp_fin {S : Supp Q} {n : ℕ} {σ : Fin n → Name Q} (h : ∀ i, HS S (σ i)) :
    ∃ e, ∀ g ∈ S.H e, ∀ i, SEq ((σ i).map g) (σ i) := by
  induction n with
  | zero => exact ⟨S.ne.some, fun g _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih (σ := fun i => σ i.succ) (fun i => h _)
    obtain ⟨e', he'⟩ := (h 0).supp
    obtain ⟨d, hd, hd'⟩ := S.dir e e'
    exact ⟨d, fun g hg i => Fin.cases (he' g (hd' hg)) (fun i => he g (hd hg) i) i⟩
def cs : Name Q → Set Q
  | .mk _ σ p => Set.range p ∪ ⋃ i, cs (σ i)
omit [PartialOrder Q] in
theorem cs_small (τ : Name Q) : Small.{0} (cs τ) := by
  induction τ with
  | mk ι σ p ih =>
    show Small.{0} ↥(Set.range p ∪ ⋃ i, cs (σ i))
    infer_instance
omit [PartialOrder Q] in
theorem cs_child (τ : Name Q) (i : τ.I) : cs (τ.c i) ⊆ cs τ := by
  cases τ
  exact fun x hx => Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩)
theorem map_eq {τ : Name Q} {g h : Q ≃o Q} (hc : ∀ c ∈ cs τ, g c = h c) :
    τ.map g = τ.map h := by
  induction τ with
  | mk ι σ p ih =>
    have h1 : (fun i => (σ i).map g) = fun i => (σ i).map h :=
      funext fun i => ih i fun c hc' => hc c (Or.inr (Set.mem_iUnion.2 ⟨i, hc'⟩))
    have h2 : (fun i => g (p i)) = fun i => h (p i) := funext fun i => hc _ (Or.inl ⟨i, rfl⟩)
    show Name.mk ι (fun i => (σ i).map g) (fun i => g (p i)) = Name.mk ι (fun i => (σ i).map h)
      (fun i => h (p i))
    rw [h1, h2]
theorem map_fix {τ : Name Q} {g : Q ≃o Q} (hc : ∀ c ∈ cs τ, g c = c) : τ.map g = τ := by
  have := map_eq (h := OrderIso.refl Q) hc
  rwa [map_refl] at this
structure p2_Good (S : Supp Q) (C : Set Q) (T : Name Q → Q → Prop) : Prop where
  mono : ∀ x q r, T x q → r ≤ q → T x r
  loc : ∀ x q, (∀ q' ≤ q, ∃ q'' ≤ q', T x q'') → T x q
  congr : ∀ x y q, FEq x y q → T x q → T y q
  supp : ∃ e, ∀ g ∈ S.H e, ∀ x q, T x q → T (x.map g) (g q)
  fix : ∀ g ∈ S.G, (∀ c ∈ C, g c = c) → ∀ x q, T x q → T (x.map g) (g q)
def cv {n : ℕ} (σ : Fin n → Name Q) : Set Q := ⋃ i, cs (σ i)
omit [PartialOrder Q] in
theorem cv_small {n : ℕ} (σ : Fin n → Name Q) : Small.{0} (cv σ) := by
  have := fun i => cs_small (σ i)
  show Small.{0} ↥(⋃ i, cs (σ i))
  infer_instance
theorem cv_fix {n : ℕ} {σ : Fin n → Name Q} {g : Q ≃o Q} (h : ∀ c ∈ cv σ, g c = c) (i : Fin n) :
    SEq ((σ i).map g) (σ i) := by
  rw [map_fix fun c hc => h c (Set.mem_iUnion.2 ⟨i, hc⟩)]; exact SEq.refl _
theorem p2_good_forces {S : Supp Q} {n : ℕ} (φ : Formula (n+1)) {σ : Fin n → Name Q}
    (h : ∀ i, HS S (σ i)) :
    p2_Good S (cv σ) (fun x q => Forces {τ | HS S τ} φ (Fin.snoc σ x) q) where
  mono _ _ _ h hr := Forces.mono h hr
  loc _ _ h := Forces.loc h
  congr x y q hxy hx := Forces.congr hx (p2_snoc (fun a b => FEq a b q) (fun i => FEq.refl _ _) hxy)
  supp := by
    obtain ⟨e, he⟩ := p2_supp_fin h
    exact ⟨e, fun g hg x q hx => p2_forces_map (S.sub _ hg) hx
      (p2_snoc (fun a b => SEq (a.map g) b) (he g hg) (SEq.refl _))⟩
  fix g hg hc x q hx := p2_forces_map hg hx
      (p2_snoc (fun a b => SEq (a.map g) b) (cv_fix hc) (SEq.refl _))
theorem p2_good_mem {S : Supp Q} {b : Name Q} (h : HS S b) :
    p2_Good S (cs b) (fun x q => FMem x b q) where
  mono _ _ _ h hr := FMem.mono h hr
  loc _ _ h := FMem.loc h
  congr x y q hxy hx := FMem.congr hx hxy (FEq.refl _ _)
  supp := by
    obtain ⟨e, he⟩ := h.supp
    exact ⟨e, fun g hg x q hx => (FMem.map g hx).congr (FEq.refl _ _) ((he g hg).feq _)⟩
  fix g hg hc x q hx := by
    have h1 := FMem.map g hx
    rwa [map_fix hc] at h1
structure Tame (S : Supp Q) where
  part : Set Q → Prop
  small : ∀ R, part R → Small.{0} R
  inv : ∀ R, part R → ∀ g ∈ S.G, ∀ r ∈ R, g r ∈ R
  cover : ∀ C : Set Q, Small.{0} C → ∃ R, part R ∧ C ⊆ R
  res : ∀ R, part R → ∀ p, ∃ r ∈ R, p ≤ r ∧ ∀ q ≤ r, ∃ g ∈ S.G, (∀ c ∈ R, g c = c) ∧
    ∃ s ≤ q, s ≤ g p
theorem p2_Good.local {S : Supp Q} {C R : Set Q} {P : Name Q → Q → Prop} (hP : p2_Good S C P)
    (hC : C ⊆ R) {x : Name Q} (hx : cs x ⊆ R) {p r : Q}
    (hr : ∀ q ≤ r, ∃ g ∈ S.G, (∀ c ∈ R, g c = c) ∧ ∃ s ≤ q, s ≤ g p) (h : P x p) : P x r := by
  refine hP.loc _ _ fun q hq => ?_
  obtain ⟨g, hg, hc, s, hs, hs'⟩ := hr q hq
  have h1 := hP.fix g hg (fun c h => hc c (hC h)) x p h
  rw [map_fix fun c h => hc c (hx h)] at h1
  exact ⟨s, hs, hP.mono _ _ _ h1 hs'⟩
noncomputable def p2_nm (a : Name Q) (R : Set Q) [Small.{0} R] (E : a.I → Set (Shrink.{0} R)) :
    Name Q :=
  .mk {x : a.I × Shrink.{0} R // x.2 ∈ E x.1} (fun x => a.c x.1.1)
    (fun x => ((equivShrink.{0} R).symm x.1.2).1)
theorem p2_sep_ex {S : Supp Q} (T : Tame S) {C R : Set Q} [Small.{0} R] {P : Name Q → Q → Prop}
    (hP : p2_Good S C P) {a : Name Q} (ha : HS S a) (hR : T.part R) (hC : C ⊆ R) (haR : cs a ⊆ R) :
    ∃ E, HS S (p2_nm a R E) ∧ ∀ x q, FMem x (p2_nm a R E) q ↔ FMem x a q ∧ P x q := by
  have hM := p2_good_mem ha
  refine ⟨fun i => {u | FMem (a.c i) a ((equivShrink.{0} R).symm u).1 ∧
    P (a.c i) ((equivShrink.{0} R).symm u).1}, ?_, fun x q => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := hP.supp
    obtain ⟨e', he'⟩ := ha.supp
    obtain ⟨d, hd, hd'⟩ := S.dir e e'
    refine HS.intro d (fun g hg => ?_) (fun x => ha.child x.1.1)
    rintro ⟨⟨i, u⟩, h1, h2⟩
    have hga := he' g (hd' hg)
    obtain ⟨j, -, h4⟩ := p2_supp hga i
    have hu : g ((equivShrink.{0} R).symm u).1 ∈ R :=
      T.inv R hR g (S.sub _ hg) _ ((equivShrink.{0} R).symm u).2
    have h5 : ((equivShrink.{0} R).symm (equivShrink.{0} R ⟨_, hu⟩)).1 =
        g ((equivShrink.{0} R).symm u).1 := by rw [Equiv.symm_apply_apply]
    refine ⟨⟨(j, equivShrink.{0} R ⟨_, hu⟩), ?_, ?_⟩, h5.symm, h4⟩
    · show FMem (a.c j) a _
      rw [h5]
      exact (FMem.map g h1).congr (h4.feq _) (hga.feq _)
    · show P (a.c j) _
      rw [h5]
      exact hP.congr _ _ _ (h4.feq _) (he g (hd hg) _ _ h2)
  · refine ⟨FMem.loc fun q' hq' => ?_, hP.loc _ _ fun q' hq' => ?_⟩
    · obtain ⟨q'', h1, ⟨⟨i, r⟩, hr⟩, h2, h3⟩ := h q' hq'
      exact ⟨q'', h1, (FMem.mono hr.1 h2).congr (FEq.symm h3) (FEq.refl _ _)⟩
    · obtain ⟨q'', h1, ⟨⟨i, r⟩, hr⟩, h2, h3⟩ := h q' hq'
      exact ⟨q'', h1, hP.congr _ _ _ (FEq.symm h3) (hP.mono _ _ _ hr.2 h2)⟩
  · rintro ⟨h, h'⟩ q' hq'
    obtain ⟨q'', h1, i, h2, h3⟩ := h q' hq'
    obtain ⟨r, hr, h4, h5⟩ := T.res R hR q''
    have hi : cs (a.c i) ⊆ R := (cs_child a i).trans haR
    have h6 := hM.local haR hi h5 (FMem.child a i h2)
    have h7 := hP.local hC hi h5 (hP.congr _ _ _ h3 (hP.mono _ _ _ h' (h1.trans hq')))
    have h8 : ((equivShrink.{0} R).symm (equivShrink.{0} R ⟨r, hr⟩)).1 = r := by
      rw [Equiv.symm_apply_apply]
    refine ⟨q'', h1, ⟨(i, equivShrink.{0} R ⟨r, hr⟩), ?_, ?_⟩, ?_, h3⟩
    · show FMem (a.c i) a _
      rw [h8]; exact h6
    · show P (a.c i) _
      rw [h8]; exact h7
    · show q'' ≤ ((equivShrink.{0} R).symm (equivShrink.{0} R ⟨r, hr⟩)).1
      rw [h8]; exact h4
theorem p2_sep_ex' {S : Supp Q} (T : Tame S) {C : Set Q} [Small.{0} C] {P : Name Q → Q → Prop}
    (hP : p2_Good S C P) {a : Name Q} (ha : HS S a) :
    ∃ b, HS S b ∧ ∀ x q, FMem x b q ↔ FMem x a q ∧ P x q := by
  have := cs_small a
  obtain ⟨R, hR, h⟩ := T.cover (C ∪ cs a) inferInstance
  have := T.small R hR
  obtain ⟨E, h1, h2⟩ := p2_sep_ex T hP ha hR (Set.subset_union_left.trans h)
    (Set.subset_union_right.trans h)
  exact ⟨_, h1, h2⟩
def p2_s2 {n : ℕ} (σ : Fin n → Name Q) (x y : Name Q) : Fin (n+2) → Name Q :=
  Fin.snoc (Fin.snoc σ x : Fin (n+1) → Name Q) y
def p2_rT (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q)
    (y : Name Q) (q : Q) : Prop :=
  ∀ q' ≤ q, ∃ q'' ≤ q', ∃ i : a.I, q'' ≤ a.w i ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q''
theorem p2_rT_map {S : Supp Q} {n : ℕ} {φ : Formula (n+2)} {a : Name Q} {σ : Fin n → Name Q}
    {g : Q ≃o Q} (hg : g ∈ S.G) (ha : SEq (a.map g) a) (hσ : ∀ i, SEq ((σ i).map g) (σ i))
    {x : Name Q} {q : Q} (hx : p2_rT S φ a σ x q) : p2_rT S φ a σ (x.map g) (g q) := by
  intro q' hq'
  obtain ⟨r, hr, i, h1, h2⟩ := hx (g.symm q') (by
    rw [← g.symm_apply_apply q]; exact g.symm.monotone hq')
  obtain ⟨j, h3, h4⟩ := p2_supp ha i
  refine ⟨g r, ?_, j, ?_, p2_forces_map hg h2 ?_⟩
  · rw [← g.apply_symm_apply q']; exact g.monotone hr
  · rw [← h3]; exact g.monotone h1
  · exact p2_snoc (fun a b => SEq (a.map g) b) (p2_snoc (fun a b => SEq (a.map g) b)
      hσ h4) (SEq.refl _)
theorem p2_good_rT {S : Supp Q} {n : ℕ} (φ : Formula (n+2)) {a : Name Q} (ha : HS S a)
    {σ : Fin n → Name Q} (h : ∀ i, HS S (σ i)) : p2_Good S (cs a ∪ cv σ) (p2_rT S φ a σ) where
  mono _ _ _ h hr := fun q' hq' => h q' (hq'.trans hr)
  loc _ _ h := fun q' hq' => by
    obtain ⟨r, hr, h1⟩ := h q' hq'
    obtain ⟨r', hr', h2⟩ := h1 r le_rfl
    exact ⟨r', hr'.trans hr, h2⟩
  congr x y q hxy hx := fun q' hq' => by
    obtain ⟨r, hr, i, h1, h2⟩ := hx q' hq'
    exact ⟨r, hr, i, h1, Forces.congr h2 (p2_snoc (fun a b => FEq a b r)
      (fun i => FEq.refl _ _) (hxy.mono (hr.trans hq')))⟩
  supp := by
    obtain ⟨e, he⟩ := p2_supp_fin h
    obtain ⟨e', he'⟩ := ha.supp
    obtain ⟨d, hd, hd'⟩ := S.dir e e'
    exact ⟨d, fun g hg x q hx => p2_rT_map (S.sub _ hg) (he' g (hd' hg)) (he g (hd hg)) hx⟩
  fix g hg hc x q hx := p2_rT_map hg
    (by rw [map_fix fun c h => hc c (Or.inl h)]; exact SEq.refl _)
    (cv_fix fun c h => hc c (Or.inr h)) hx
theorem p2_sk {n : ℕ} (R : Name Q → Name Q → (Fin n → Name Q) → Name Q → Prop) :
    Ev (fun N (_ : Set Q) => ∀ a ∈ N, ∀ b ∈ N, ∀ σ : Fin n → Name Q, (∀ i, σ i ∈ N) →
      (∃ y, R a b σ y) → ∃ y ∈ N, R a b σ y) :=
  (Ev.sk (fun l y => ∃ a b σ, l = a :: b :: List.ofFn σ ∧ R a b σ y)).mono
    fun N G h a ha b hb σ hσ ⟨y, hy⟩ => by
    obtain ⟨y, hy, a', b', σ', h1, h2⟩ := h (a :: b :: List.ofFn σ) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hσ i) ⟨y, a, b, σ, rfl, hy⟩
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl, h1⟩ := h1
    obtain rfl := List.ofFn_injective h1
    exact ⟨y, hy, h2⟩
theorem p2_skg {n : ℕ} (R : Q → Name Q → Name Q → (Fin n → Name Q) → Name Q → Prop)
    (hR : ∀ a b σ y p q, q ≤ p → R p a b σ y → R q a b σ y) :
    Ev (fun N G => ∀ p ∈ G, ∀ a ∈ N, ∀ b ∈ N, ∀ σ : Fin n → Name Q, (∀ i, σ i ∈ N) →
      (∃ y, R p a b σ y) → ∃ q ∈ G, q ≤ p ∧ ∃ y ∈ N, R q a b σ y) :=
  (p1_skg (n := n + 2) (fun q ρ y => R q (ρ 0) (ρ 1) (fun i => ρ i.succ.succ) y)
    (fun _ _ _ _ h h' => hR _ _ _ _ _ _ h h')).mono fun N G h p hp a ha b hb σ hσ hy =>
    h p hp (Fin.cons a (Fin.cons b σ : Fin (n + 1) → Name Q)) (by
      intro i
      refine Fin.cases ha (fun i => ?_) i
      exact Fin.cases hb hσ i) hy
theorem p2_dc {n : ℕ} (E : Name Q → Name Q → (Fin n → Name Q) → Q → Prop) :
    Ev (fun N (G : Set Q) => ∀ a ∈ N, ∀ b ∈ N, ∀ σ : Fin n → Name Q, (∀ i, σ i ∈ N) →
      ∃ p ∈ G, E a b σ p ∨ ∀ q ≤ p, ¬ E a b σ q) :=
  (Ev.dc (fun l y => ∃ a b σ, l = a :: b :: List.ofFn σ ∧ E a b σ y)).mono
    fun N G h a ha b hb σ hσ => by
    obtain ⟨p, hp, h1⟩ := h (a :: b :: List.ofFn σ) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hσ i)
    refine ⟨p, hp, ?_⟩
    rcases h1 with ⟨a', b', σ', h1, h2⟩ | h1
    · simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl, h1⟩ := h1
      obtain rfl := List.ofFn_injective h1
      exact Or.inl h2
    · exact Or.inr fun q hq h2 => h1 q hq ⟨a, b, σ, rfl, h2⟩
omit [PartialOrder Q] in
theorem p2_val_snoc (N : Set (Name Q)) (G : Set Q) {n : ℕ} (σ : Fin n → Name Q) (x : Name Q) :
    (fun i => val N G ((Fin.snoc σ x : Fin (n+1) → Name Q) i)) =
      Fin.snoc (fun i => val N G (σ i)) (val N G x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
omit [PartialOrder Q] in
theorem p2_snoc_all {n : ℕ} (P : Name Q → Prop) {σ : Fin n → Name Q} {x : Name Q}
    (h : ∀ i, P (σ i)) (hx : P x) : ∀ i, P ((Fin.snoc σ x : Fin (n+1) → Name Q) i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using h j
variable [OrderTop Q]
omit [OrderTop Q] in
theorem p2_ax_ext (S : Supp Q) (N : Set (Name Q)) (G : Set Q) : ∀ x ∈ Vof S N G, ∀ y ∈ Vof S N G,
    (∀ z ∈ Vof S N G, z ∈ x ↔ z ∈ y) → x = y := by
  intro x hx y hy h
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => (h z (Vof_transitive S N G hx hz)).1 hz,
    fun hz => (h z (Vof_transitive S N G hy hz)).2 hz⟩
theorem p2_ax_pair (S : Supp Q) : Ev (fun N G => ∀ x ∈ Vof S N G, ∀ y ∈ Vof S N G,
    ∃ u ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ u ↔ z = x ∨ z = y) := by
  refine (ev_upr_mem.and ev_val_upr).mono ?_
  rintro N G ⟨h1, h2⟩ _ ⟨x, hx, hx', rfl⟩ _ ⟨y, hy, hy', rfl⟩
  refine ⟨_, ⟨_, (h1 x hx y hy).1, HS.upr hx' hy', rfl⟩, fun z _ => ?_⟩
  rw [h2 x hx y hy, ZFSet.mem_pair]
def p2_om : Name Q := .mk ℕ (fun k => chk (PSet.ofNat k)) (fun _ => ⊤)
theorem p2_om_HS (S : Supp Q) : HS S (p2_om : Name Q) := by
  refine HS.intro S.ne.some (fun g _ i => ⟨i, g.map_top, ?_⟩) (fun i => HS.chk _ _)
  show SEq ((chk (PSet.ofNat i)).map g) (chk (PSet.ofNat i))
  rw [map_chk]; exact SEq.refl _
theorem p2_ax_inf (S : Supp Q) : Ev (fun N G => (∃ e ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∉ e) ∧
    ∃ w ∈ Vof S N G, (∃ e ∈ Vof S N G, (∀ z ∈ Vof S N G, z ∉ e) ∧ e ∈ w) ∧
    (∀ x ∈ Vof S N G, x ∈ w → ∃ s ∈ Vof S N G, (∀ z ∈ Vof S N G, z ∈ s ↔ z ∈ x ∨ z = x) ∧ s ∈ w)) := by
  refine (Ev.filt.and (ev_val_nat.and (Ev.const p2_om))).mono ?_
  rintro N G ⟨hf, hn, ho⟩
  have hV : ∀ k, ZFSet.mk (PSet.ofNat k) ∈ Vof S N G := fun k =>
    ⟨_, (hn k).1, HS.chk _ _, (hn k).2.symm⟩
  have hw : ∀ z, z ∈ val N G p2_om ↔ ∃ k, z = ZFSet.mk (PSet.ofNat k) := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨k, -, -, rfl⟩; exact ⟨k, (hn k).2⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hf.top, (hn k).1, (hn k).2.symm⟩
  have h0 : ∀ z ∈ Vof S N G, z ∉ ZFSet.mk (PSet.ofNat 0) := fun z _ => ZFSet.notMem_empty z
  refine ⟨⟨_, hV 0, h0⟩, _, ⟨_, ho, p2_om_HS S, rfl⟩, ⟨_, hV 0, h0, (hw _).2 ⟨0, rfl⟩⟩, ?_⟩
  intro x _ hx
  obtain ⟨k, rfl⟩ := (hw x).1 hx
  refine ⟨_, hV (k+1), fun z _ => ?_, (hw _).2 ⟨k+1, rfl⟩⟩
  have : ZFSet.mk (PSet.ofNat (k+1)) =
    insert (ZFSet.mk (PSet.ofNat k)) (ZFSet.mk (PSet.ofNat k)) := rfl
  rw [this, ZFSet.mem_insert_iff, or_comm]
omit [OrderTop Q] in
theorem p2_ax_reg (S : Supp Q) (N : Set (Name Q)) (G : Set Q) :
    ∀ x ∈ Vof S N G, (∃ y ∈ Vof S N G, y ∈ x) →
      ∃ y ∈ Vof S N G, y ∈ x ∧ ¬ ∃ z ∈ Vof S N G, z ∈ y ∧ z ∈ x := by
  rintro x hx ⟨y, -, hy⟩
  obtain ⟨z, hz, h⟩ := ZFSet.regularity x (by rintro rfl; exact ZFSet.notMem_empty _ hy)
  refine ⟨z, Vof_transitive S N G hx hz, hz, ?_⟩
  rintro ⟨u, -, h1, h2⟩
  have : u ∈ x ∩ z := ZFSet.mem_inter.2 ⟨h2, h1⟩
  rw [h] at this
  exact ZFSet.notMem_empty _ this
omit [OrderTop Q] in
theorem p2_ax_sep {S : Supp Q} (T : Tame S) : Ev (fun N G => ∀ (n : ℕ) (φ : Formula (n + 1))
    (ρ : Fin n → ZFSet.{0}), (∀ i : Fin n, ρ i ∈ Vof S N G) →
    ∀ a ∈ Vof S N G, ∃ b ∈ Vof S N G, ∀ x ∈ Vof S N G,
      x ∈ b ↔ x ∈ a ∧ Sat (Vof S N G) φ (Fin.snoc ρ x)) := by
  refine Ev.all fun n => Ev.all fun φ => ?_
  refine ((ev_mem.and (ev_sat S)).and (Ev.filt.and (p2_sk (n := n) (fun a _ σ y =>
    HS S y ∧ ∀ x q, FMem x y q ↔ FMem x a q ∧
      Forces {τ | HS S τ} φ (Fin.snoc σ x) q)))).mono ?_
  rintro N G ⟨⟨hm, hs⟩, hf, hc⟩ ρ hρ _ ⟨a, ha, ha', rfl⟩
  choose σ hσ hσ' hσv using hρ
  obtain rfl : ρ = fun i => val N G (σ i) := funext hσv
  have := cv_small σ
  obtain ⟨b, hy, hb, hb'⟩ := hc a ha a ha σ hσ (p2_sep_ex' T (p2_good_forces φ hσ') ha')
  refine ⟨_, ⟨_, hy, hb, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, hx', rfl⟩
  rw [hm x hx _ hy, hm x hx a ha, ← p2_val_snoc, hs _ φ _ (p2_snoc_all (fun τ => τ ∈ N ∧ HS S τ)
    (fun i => ⟨hσ i, hσ' i⟩) ⟨hx, hx'⟩)]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [hb'] at h
    exact ⟨⟨p, hp, h.1⟩, p, hp, h.2⟩
  · rintro ⟨⟨p, hp, h⟩, q, hq, h'⟩
    obtain ⟨r, hr, h1, h2⟩ := hf.dir p hp q hq
    exact ⟨r, hr, (hb' _ _).2 ⟨FMem.mono h h1, Forces.mono h' h2⟩⟩
def p2_U (a : Name Q) : Name Q :=
  .mk ((i : a.I) × (a.c i).I) (fun x => (a.c x.1).c x.2) (fun _ => ⊤)
theorem p2_U_HS {S : Supp Q} {a : Name Q} (ha : HS S a) : HS S (p2_U a) := by
  obtain ⟨e, he⟩ := ha.supp
  refine HS.intro e (fun g hg => ?_) (fun x => (ha.child _).child _)
  rintro ⟨i, j⟩
  obtain ⟨i', h3, h4⟩ := p2_supp (he g hg) i
  have h5 : ∃ j' : (a.c i').I, SEq (((a.c i).c j).map g) ((a.c i').c j') := by
    clear h3
    generalize a.c i = u at *
    cases u
    generalize a.c i' = v at *
    cases v
    obtain ⟨j', _, h⟩ := h4.1 j
    exact ⟨j', h⟩
  obtain ⟨j', h7⟩ := h5
  exact ⟨⟨i', j'⟩, g.map_top, h7⟩
theorem p2_ax_union {S : Supp Q} (T : Tame S) : Ev (fun N G => ∀ x ∈ Vof S N G,
    ∃ u ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ u ↔ ∃ w ∈ Vof S N G, w ∈ x ∧ z ∈ w) := by
  refine ((Ev.filt.and (p2_sk (n := 0) (fun a _ _ y => y = p2_U a))).and (p2_ax_sep T)).mono ?_
  rintro N G ⟨⟨hf, h1⟩, h2⟩ _ ⟨a, ha, ha', rfl⟩
  obtain ⟨_, hU, rfl⟩ := h1 a ha a ha Fin.elim0 (fun i => i.elim0) ⟨_, rfl⟩
  have hx : val N G a ∈ Vof S N G := ⟨a, ha, ha', rfl⟩
  obtain ⟨u, hu, h3⟩ := h2 1
    (.imp (.all (.imp (.mem 2 0) (.imp (.mem 1 2) .bot))) .bot) (fun _ => val N G a)
    (fun _ => hx) _ ⟨_, hU, p2_U_HS ha', rfl⟩
  refine ⟨u, hu, fun z hz => (h3 z hz).trans ?_⟩
  have h4 : Sat (Vof S N G) (.imp (.all (.imp (.mem 2 0) (.imp (.mem 1 2) .bot))) .bot : Formula 2)
      (Fin.snoc (fun _ => val N G a) z : Fin 2 → ZFSet.{0}) ↔
      ((∀ w ∈ Vof S N G, w ∈ val N G a → z ∈ w → False) → False) := Iff.rfl
  rw [h4]
  constructor
  · rintro ⟨-, h⟩
    by_contra h5
    exact h fun w hw h6 h7 => h5 ⟨w, hw, h6, h7⟩
  · rintro ⟨w, hw, h6, h7⟩
    refine ⟨?_, fun h => h w hw h6 h7⟩
    obtain ⟨i, h3, h4, rfl⟩ := (val_mem _ _ _ _).1 h6
    obtain ⟨j, h5, h6, rfl⟩ := (val_mem _ _ _ _).1 h7
    exact (val_mem _ _ _ _).2 ⟨⟨i, j⟩, hf.top, h6, rfl⟩
noncomputable def nmS (Z : Set (Name Q)) [Small.{0} Z] : Name Q :=
  .mk (Shrink.{0} Z) (fun i => ((equivShrink.{0} Z).symm i).1) (fun _ => ⊤)
theorem nmS_HS {S : Supp Q} {Z : Set (Name Q)} [Small.{0} Z] (e : S.D)
    (h : ∀ g ∈ S.H e, ∀ z ∈ Z, ∃ z' ∈ Z, SEq (z.map g) z') (h' : ∀ z ∈ Z, HS S z) :
    HS S (nmS Z) := by
  refine HS.intro e (fun g hg i => ?_) (fun i => h' _ ((equivShrink.{0} Z).symm i).2)
  obtain ⟨z', hz, h1⟩ := h g hg _ ((equivShrink.{0} Z).symm i).2
  refine ⟨equivShrink.{0} Z ⟨z', hz⟩, g.map_top, ?_⟩
  show SEq (((equivShrink.{0} Z).symm i).1.map g)
    ((equivShrink.{0} Z).symm (equivShrink.{0} Z ⟨z', hz⟩)).1
  rw [Equiv.symm_apply_apply]; exact h1
theorem nmS_mem {Z : Set (Name Q)} [Small.{0} Z] {z : Name Q} (hz : z ∈ Z) (q : Q) :
    FMem z (nmS Z) q := by
  have := FMem.child (nmS Z) (equivShrink.{0} Z ⟨z, hz⟩) (q := q) le_top
  have h : (nmS Z).c (equivShrink.{0} Z ⟨z, hz⟩) = z := by
    show ((equivShrink.{0} Z).symm (equivShrink.{0} Z ⟨z, hz⟩)).1 = z
    rw [Equiv.symm_apply_apply]
  rwa [h] at this
omit [OrderTop Q] in
theorem orbit_small {S : Supp Q} (T : Tame S) (y : Name Q) :
    Small.{0} {z | ∃ g ∈ S.G, z = y.map g} := by
  obtain ⟨R, hR, hy⟩ := T.cover (cs y) (cs_small y)
  have := T.small R hR
  choose g hg hz using fun z : {z | ∃ g ∈ S.G, z = y.map g} => z.2
  refine small_of_injective (β := R → R) (f := fun z r => ⟨g z r.1, T.inv R hR _ (hg z) _ r.2⟩) ?_
  intro z z' h
  apply Subtype.ext
  rw [hz z, hz z']
  exact map_eq fun c hc => congrArg Subtype.val (congrFun h ⟨c, hy hc⟩)
theorem p2_coll {S : Supp Q} (T : Tame S) {n : ℕ} (φ : Formula (n+2)) (a : Name Q)
    (σ : Fin n → Name Q) :
    ∃ B, HS S B ∧ ∀ i q, (∃ y, HS S y ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q) →
      ∃ s ≤ q, ∃ y, HS S y ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) s ∧ FMem y B s := by
  have := cs_small a
  have := cv_small σ
  obtain ⟨R, hR, h⟩ := T.cover (cs a ∪ cv σ) inferInstance
  have := T.small R hR
  have hY : ∀ (i : a.I) (r : R), ∃ y, HS S y ∧ ((∃ y p, HS S y ∧
      (∀ q ≤ r.1, ∃ g ∈ S.G, (∀ c ∈ R, g c = c) ∧ ∃ s ≤ q, s ≤ g p) ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) p) → ∃ p,
      (∀ q ≤ r.1, ∃ g ∈ S.G, (∀ c ∈ R, g c = c) ∧ ∃ s ≤ q, s ≤ g p) ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) p) := by
    intro i r
    by_cases h : ∃ y p, HS S y ∧
      (∀ q ≤ r.1, ∃ g ∈ S.G, (∀ c ∈ R, g c = c) ∧ ∃ s ≤ q, s ≤ g p) ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) p
    · obtain ⟨y, p, h1, h2⟩ := h
      exact ⟨y, h1, fun _ => ⟨p, h2⟩⟩
    · exact ⟨chk ∅, HS.chk _ _, fun h' => absurd h' h⟩
  choose Y hY1 hY2 using hY
  have := fun i r => orbit_small T (Y i r)
  let Z : Set (Name Q) := ⋃ i : a.I, ⋃ r : R, {z | ∃ g ∈ S.G, z = (Y i r).map g}
  have hZs : Small.{0} Z := by
    show Small.{0} ↥(⋃ i : a.I, ⋃ r : R, {z | ∃ g ∈ S.G, z = (Y i r).map g})
    infer_instance
  have hZ : ∀ z, z ∈ Z ↔ ∃ i r, ∃ g ∈ S.G, z = (Y i r).map g := by
    intro z; simp only [Z, Set.mem_iUnion]; exact Iff.rfl
  refine ⟨nmS Z, nmS_HS S.ne.some ?_ ?_, ?_⟩
  · intro g hg z hz
    obtain ⟨i, r, k, hk, rfl⟩ := (hZ z).1 hz
    refine ⟨_, (hZ _).2 ⟨i, r, k.trans g, S.G_trans _ hk _ (S.sub _ hg), rfl⟩, ?_⟩
    rw [map_map]; exact SEq.refl _
  · intro z hz
    obtain ⟨i, r, k, hk, rfl⟩ := (hZ z).1 hz
    exact HS.map (hY1 i r) hk
  · rintro i q ⟨y, h1, h2⟩
    obtain ⟨r, hr, h3, h4⟩ := T.res R hR q
    obtain ⟨p, h5, h6⟩ := hY2 i ⟨r, hr⟩ ⟨y, q, h1, h4, h2⟩
    obtain ⟨g, hg, hc, s, hs, hs'⟩ := h5 q h3
    refine ⟨s, hs, (Y i ⟨r, hr⟩).map g, HS.map (hY1 _ _) hg, ?_,
      nmS_mem ((hZ _).2 ⟨i, ⟨r, hr⟩, g, hg, rfl⟩) _⟩
    refine Forces.mono (p2_forces_map hg h6 ?_) hs'
    refine p2_snoc (fun a b => SEq (a.map g) b) (p2_snoc (fun a b => SEq (a.map g) b)
      (cv_fix fun c hc' => hc c (h (Or.inr hc'))) ?_) (SEq.refl _)
    rw [map_fix fun c hc' => hc c (h (Or.inl (cs_child a i hc')))]; exact SEq.refl _
theorem p2_ax_repl {S : Supp Q} (T : Tame S) : Ev (fun N G => ∀ (n : ℕ) (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}), (∀ i : Fin n, ρ i ∈ Vof S N G) →
    ∀ a ∈ Vof S N G,
      (∀ x ∈ Vof S N G, x ∈ a → ∀ y₁ ∈ Vof S N G, ∀ y₂ ∈ Vof S N G,
        Sat (Vof S N G) φ (Fin.snoc (Fin.snoc ρ x) y₁) →
        Sat (Vof S N G) φ (Fin.snoc (Fin.snoc ρ x) y₂) → y₁ = y₂) →
      ∃ b ∈ Vof S N G, ∀ y ∈ Vof S N G, y ∈ b ↔ ∃ x ∈ Vof S N G, x ∈ a ∧
        Sat (Vof S N G) φ (Fin.snoc (Fin.snoc ρ x) y)) := by
  refine Ev.all fun n => Ev.all fun φ => ?_
  refine (((ev_mem.and (ev_sat S)).and (Ev.filt.and
    ((p2_sk (n := n) (fun a _ σ B => HS S B ∧ ∀ i q,
      (∃ y, HS S y ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q) →
      ∃ s ≤ q, ∃ y, HS S y ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) s ∧ FMem y B s)).and
    (p2_sk (n := n) (fun a B σ b => HS S b ∧ ∀ x q, FMem x b q ↔
      FMem x B q ∧ p2_rT S φ a σ x q))))).and
    (((p2_dc (n := n) (fun a y σ q => ∃ i, q ≤ a.w i ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q)).and
    (p2_dc (n := n) (fun B x σ q => ∃ y, HS S y ∧
      Forces {τ | HS S τ} φ (p2_s2 σ x y) q ∧ FMem y B q))).and
    ((p2_skg (n := n) (fun q a y σ x => ∃ i, x = a.c i ∧ q ≤ a.w i ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q)
      (fun _ _ _ _ _ _ h ⟨i, h1, h2, h3⟩ => ⟨i, h1, h.trans h2, h3.mono h⟩)).and
    (p2_skg (n := n) (fun q B x σ y => HS S y ∧
      Forces {τ | HS S τ} φ (p2_s2 σ x y) q ∧ FMem y B q)
      (fun _ _ _ _ _ _ h ⟨h1, h2, h3⟩ => ⟨h1, h2.mono h, h3.mono h⟩))))).mono ?_
  rintro N G ⟨⟨⟨hm, hs⟩, hf, hcB, hc⟩, ⟨hd, hd2⟩, hk1, hk2⟩ ρ hρ _ ⟨a, ha, ha', rfl⟩ hfun
  choose σ hσ hσ' hσv using hρ
  obtain rfl : ρ = fun i => val N G (σ i) := funext hσv
  have hS : ∀ x ∈ N, HS S x → ∀ y ∈ N, HS S y → (Sat (Vof S N G) φ
      (Fin.snoc (Fin.snoc (fun i => val N G (σ i)) (val N G x)) (val N G y)) ↔
      ∃ p ∈ G, Forces {τ | HS S τ} φ (p2_s2 σ x y) p) := by
    intro x hx hx' y hy hy'
    have h := hs _ φ (p2_s2 σ x y) (p2_snoc_all (fun τ => τ ∈ N ∧ HS S τ)
      (p2_snoc_all (fun τ => τ ∈ N ∧ HS S τ) (fun i => ⟨hσ i, hσ' i⟩) ⟨hx, hx'⟩) ⟨hy, hy'⟩)
    have h' : (fun i => val N G (p2_s2 σ x y i)) =
        Fin.snoc (Fin.snoc (fun i => val N G (σ i)) (val N G x)) (val N G y) := by
      unfold p2_s2
      rw [p2_val_snoc, p2_val_snoc]
    rw [h'] at h
    exact h
  obtain ⟨B, hBN, hB, hB'⟩ := hcB a ha a ha σ hσ (p2_coll T φ a σ)
  have := cs_small a
  have := cv_small σ
  obtain ⟨b, hy, hb, hb'⟩ := hc a ha B hBN σ hσ (p2_sep_ex' T (p2_good_rT φ ha' hσ') hB)
  refine ⟨_, ⟨_, hy, hb, rfl⟩, ?_⟩
  rintro _ ⟨y, hy1, hy2, rfl⟩
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := (hm y hy1 _ hy).1 h
    have hT := ((hb' _ _).1 h).2
    obtain ⟨p', hp', h1 | h1⟩ := hd a ha y hy1 σ hσ
    · obtain ⟨i, h1, h2⟩ := h1
      obtain ⟨p2, hp2, -, _, hx, j, rfl, h3, h4⟩ := hk1 p' hp' a ha y hy1 σ hσ ⟨_, i, rfl, h1, h2⟩
      refine ⟨val N G (a.c j), ⟨_, hx, ha'.child j, rfl⟩,
        (val_mem _ _ _ _).2 ⟨j, hf.up _ hp2 _ h3, hx, rfl⟩, ?_⟩
      exact (hS _ hx (ha'.child j) _ hy1 hy2).2 ⟨p2, hp2, h4⟩
    · obtain ⟨r, -, hr1, hr2⟩ := hf.dir p hp p' hp'
      obtain ⟨r', hr', i, h2, h3⟩ := hT r hr1
      exact absurd ⟨i, h2, h3⟩ (h1 r' (hr'.trans hr2))
  · rintro ⟨x, -, hxa, hsat⟩
    obtain ⟨i, h1, h2, rfl⟩ := (val_mem _ _ _ _).1 hxa
    obtain ⟨q, hq, h3⟩ := (hS _ h2 (ha'.child i) _ hy1 hy2).1 hsat
    obtain ⟨p1, hp1, h4 | h4⟩ := hd2 B hBN _ h2 σ hσ
    · obtain ⟨p', hp', -, y', h7, h8, h9, h10⟩ := hk2 p1 hp1 B hBN _ h2 σ hσ h4
      obtain ⟨p, hp, h5, h6⟩ := hf.dir _ h1 _ hp'
      have h11 := hfun _ ⟨_, h2, ha'.child i, rfl⟩ hxa _ ⟨y, hy1, hy2, rfl⟩ _ ⟨y', h7, h8, rfl⟩
        hsat ((hS _ h2 (ha'.child i) _ h7 h8).2 ⟨p', hp', h9⟩)
      rw [h11, hm y' h7 _ hy]
      exact ⟨p, hp, (hb' _ _).2 ⟨h10.mono h6, fun q' hq' =>
        ⟨q', le_rfl, i, hq'.trans h5, Forces.mono h9 (hq'.trans h6)⟩⟩⟩
    · obtain ⟨r, -, hr1, hr2⟩ := hf.dir q hq p1 hp1
      obtain ⟨s, hs, h5⟩ := hB' i r ⟨y, hy2, Forces.mono h3 hr1⟩
      exact absurd h5 (h4 s (hs.trans hr2))
def FSub (S : Supp Q) (x a : Name Q) (q : Q) : Prop :=
  ∀ w, HS S w → ∀ r ≤ q, FMem w x r → FMem w a r
def PowSmall (S : Supp Q) : Prop :=
  ∀ a, HS S a → ∃ C : Set Q, Small.{0} C ∧ ∀ x, HS S x → ∀ q, FSub S x a q →
    ∃ s ≤ q, ∃ x', HS S x' ∧ cs x' ⊆ C ∧ FEq x x' s
theorem p2_pw_ex {S : Supp Q} (T : Tame S) (hP : PowSmall S) {a : Name Q} (ha : HS S a) :
    ∃ W, HS S W ∧ ∀ x, HS S x → ∀ q, FSub S x a q → ∃ s ≤ q, FMem x W s := by
  obtain ⟨C, hCs, hC⟩ := hP a ha
  have := cs_small a
  obtain ⟨R, hR, h⟩ := T.cover (cs a ∪ C) inferInstance
  have := T.small R hR
  let Z : Set (Name Q) := {z | HS S z} ∩ Set.range (p2_nm a R)
  have hZs : Small.{0} Z := small_subset (Set.inter_subset_right (s := {z | HS S z}))
  obtain ⟨e, he⟩ := ha.supp
  refine ⟨nmS Z, nmS_HS e ?_ (fun z hz => hz.1), ?_⟩
  · rintro g hg _ ⟨hz, E, rfl⟩
    have h0 : SEq ((p2_nm a R E).map g) (p2_nm a R (fun j => {u | ∃ i, SEq ((a.c i).map g) (a.c j) ∧
        ∃ v ∈ E i, g ((equivShrink.{0} R).symm v).1 = ((equivShrink.{0} R).symm u).1})) := by
      constructor
      · rintro ⟨⟨i, v⟩, hv⟩
        obtain ⟨j, -, h2⟩ := p2_supp (he g hg) i
        have hu : g ((equivShrink.{0} R).symm v).1 ∈ R :=
          T.inv R hR g (S.sub _ hg) _ ((equivShrink.{0} R).symm v).2
        have h5 : g ((equivShrink.{0} R).symm v).1 =
          ((equivShrink.{0} R).symm (equivShrink.{0} R ⟨_, hu⟩)).1 := by
            rw [Equiv.symm_apply_apply]
        exact ⟨⟨(j, equivShrink.{0} R ⟨_, hu⟩), i, h2, v, hv, h5⟩, h5, h2⟩
      · rintro ⟨⟨j, u⟩, i, h1, v, hv, h2⟩
        exact ⟨⟨(i, v), hv⟩, h2, h1⟩
    exact ⟨_, ⟨p2_HS_congr h0 (HS.map hz (S.sub _ hg)), _, rfl⟩, h0⟩
  · intro x hx q hq
    obtain ⟨s, hs, x', hx', hcs, hxx⟩ := hC x hx q hq
    obtain ⟨E, hE, hE'⟩ := p2_sep_ex T (p2_good_mem hx') ha hR
      (hcs.trans (Set.subset_union_right.trans h)) (Set.subset_union_left.trans h)
    refine ⟨s, hs, (nmS_mem (Z := Z) ⟨hE, E, rfl⟩ s).congr (FEq.symm ?_) (FEq.refl _ _)⟩
    refine (FEq_iff _ _ _).2 ⟨fun i r hr hi => ?_, fun i r hr hi => ?_⟩
    · have h1 := FMem.child x i hi
      exact (hE' _ _).2 ⟨hq _ (hx.child i) r (hr.trans hs) h1, h1.congr (FEq.refl _ _) (hxx.mono hr)⟩
    · have h1 := ((hE' _ _).1 (FMem.child (p2_nm a R E) i hi)).2
      exact h1.congr (FEq.refl _ _) (hxx.mono hr).symm
theorem p2_ax_pow {S : Supp Q} (T : Tame S) (hP : PowSmall S) : Ev (fun N G => ∀ x ∈ Vof S N G,
    ∃ p ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ p ↔ ∀ w ∈ Vof S N G, w ∈ z → w ∈ x) := by
  refine (((Ev.filt.and (p2_sk (n := 0) (fun a _ _ W => HS S W ∧ ∀ x, HS S x → ∀ q,
    FSub S x a q → ∃ s ≤ q, FMem x W s))).and (p2_ax_sep T)).and
    ((ev_mem.and (ev_sat S)).and (p2_dc (n := 0) (fun x W _ q => FMem x W q)))).mono ?_
  rintro N G ⟨⟨⟨hf, h1⟩, h2⟩, ⟨hm, hs⟩, hd⟩ _ ⟨a, ha, ha', rfl⟩
  obtain ⟨W, hW, hW', hW2⟩ := h1 a ha a ha Fin.elim0 (fun i => i.elim0) (p2_pw_ex T hP ha')
  have hx : val N G a ∈ Vof S N G := ⟨a, ha, ha', rfl⟩
  obtain ⟨u, hu, h3⟩ := h2 1 (.all (.imp (.mem 2 1) (.mem 2 0))) (fun _ => val N G a)
    (fun _ => hx) _ ⟨_, hW, hW', rfl⟩
  refine ⟨u, hu, fun z hz => (h3 z hz).trans ?_⟩
  have h4 : Sat (Vof S N G) (.all (.imp (.mem 2 1) (.mem 2 0)) : Formula 2)
      (Fin.snoc (fun _ => val N G a) z : Fin 2 → ZFSet.{0}) ↔
      (∀ w ∈ Vof S N G, w ∈ z → w ∈ val N G a) := Iff.rfl
  rw [h4]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, hx, hx', rfl⟩ := hz
  have h5 : Sat (Vof S N G) (.all (.imp (.mem 2 1) (.mem 2 0)) : Formula 2)
      (fun i => val N G ((![a, x] : Fin 2 → Name Q) i)) := fun w hw hw' => h w hw hw'
  obtain ⟨p, hp, h6⟩ := (hs 2 _ ![a, x] (by
    intro i
    fin_cases i
    · exact ⟨ha, ha'⟩
    · exact ⟨hx, hx'⟩)).1 h5
  have h7 : FSub S x a p := fun w hw q hq h => h6 w hw q hq h
  obtain ⟨p', hp', h8 | h8⟩ := hd x hx W hW Fin.elim0 (fun i => i.elim0)
  · exact (hm x hx _ hW).2 ⟨p', hp', h8⟩
  · obtain ⟨r, -, hr1, hr2⟩ := hf.dir p hp p' hp'
    obtain ⟨s, hs, h9⟩ := hW2 x hx' r (fun w hw q hq h => h7 w hw q (hq.trans hr1) h)
    exact absurd h9 (h8 s (hs.trans hr2))
theorem ev_ZF_of_pow {S : Supp Q} (T : Tame S) (hpow : Ev (fun N G => ∀ x ∈ Vof S N G,
    ∃ p ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ p ↔ ∀ w ∈ Vof S N G, w ∈ z → w ∈ x)) :
    Ev (fun N G => ModelsZF (Vof S N G)) := by
  refine (((p2_ax_pair S).and ((p2_ax_union T).and hpow)).and
    ((p2_ax_inf S).and ((p2_ax_sep T).and (p2_ax_repl T)))).mono ?_
  rintro N G ⟨⟨h1, h2, h3⟩, ⟨h0, h4⟩, h5, h6⟩
  exact ⟨p2_ax_ext S N G, h0, h1, h2, h3, h4, p2_ax_reg S N G, h5, h6⟩
theorem ev_ZF {S : Supp Q} (T : Tame S) (hP : PowSmall S) :
    Ev (fun N G => ModelsZF (Vof S N G)) := ev_ZF_of_pow T (p2_ax_pow T hP)
structure Blk (S : Supp Q) where
  ι : Type 1
  L : ι → Set Q
  ρ : ι → Q → Q
  small : ∀ i, Small.{0} (L i)
  inv : ∀ i, ∀ g ∈ S.G, ∀ r ∈ L i, g r ∈ L i
  cover : ∀ C : Set Q, Small.{0} C → ∃ i, C ⊆ L i
  ρ_mem : ∀ i q, ρ i q ∈ L i
  le_ρ : ∀ i q, q ≤ ρ i q
  ρ_min : ∀ i q, ∀ r ∈ L i, q ≤ r → ρ i q ≤ r
  homog : ∀ i p, ∀ q ≤ ρ i p, ∃ g ∈ S.G, (∀ c ∈ L i, g c = c) ∧ ∃ s ≤ q, s ≤ g p
structure BlkPow (S : Supp Q) extends Blk S where
  dist : ∀ (I : Type) (C : Set Q), Small.{0} C → ∃ i, C ⊆ L i ∧
    ∀ D : I → Q → Prop, (∀ j p, ∃ q ≤ p, D j q) → (∀ j p q, q ≤ p → D j p → D j q) →
      ∀ q, ∃ s ≤ q, ∀ j, ∀ r ∈ L i, r ≤ ρ i s → ∃ r' ∈ L i, r' ≤ r ∧
        ∃ u, D j u ∧ ∀ t, t ≤ r' → t ≤ s → t ≤ u
  amal : ∀ i s e, ∃ e', ∀ g ∈ S.H e', ∀ t ∈ L i, t ≤ ρ i s → t ≤ g (ρ i s) →
    ∃ g' ∈ S.H e, (∀ c ∈ L i, g' c = g c) ∧ ∃ v ≤ t, v ≤ s ∧ v ≤ g' s
def Blk.tame {S : Supp Q} (T : Blk S) : Tame S where
  part R := ∃ i, R = T.L i
  small := by rintro _ ⟨i, rfl⟩; exact T.small i
  inv := by rintro _ ⟨i, rfl⟩; exact T.inv i
  cover C hC := by
    obtain ⟨i, hi⟩ := T.cover C hC
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  res := by
    rintro _ ⟨i, rfl⟩ p
    exact ⟨T.ρ i p, T.ρ_mem i p, T.le_ρ i p, T.homog i p⟩
omit [OrderTop Q] in
theorem Blk.compat {S : Supp Q} (T : Blk S) {i : T.ι} {r q : Q} (hr : r ∈ T.L i)
    (h : r ≤ T.ρ i q) : ∃ v ≤ r, v ≤ q := by
  obtain ⟨g, -, hc, s, h1, h2⟩ := T.homog i q r h
  refine ⟨g.symm s, ?_, ?_⟩
  · rw [show r = g.symm r from ((g.symm_apply_eq).2 (hc r hr).symm).symm]
    exact g.symm.monotone h1
  · rw [show q = g.symm (g q) from (g.symm_apply_apply q).symm]
    exact g.symm.monotone h2
omit [OrderTop Q] in
theorem Blk.forces_iff {S : Supp Q} (T : Blk S) (i : T.ι) {n : ℕ} (φ : Formula n)
    {σ : Fin n → Name Q} (hσ : ∀ j, cs (σ j) ⊆ T.L i) (q : Q) :
    Forces {τ | HS S τ} φ σ q ↔ Forces {τ | HS S τ} φ σ (T.ρ i q) := by
  refine ⟨fun h => Forces.loc fun r hr => ?_, fun h => h.mono (T.le_ρ i q)⟩
  obtain ⟨g, hg, hc, s, hs, hs'⟩ := T.homog i q r hr
  refine ⟨s, hs, (p2_forces_map hg h fun j => ?_).mono hs'⟩
  rw [map_fix fun c h => hc c (hσ j h)]; exact SEq.refl _
omit [OrderTop Q] in
theorem mem_mv {x y y' : Name Q} {g : Q ≃o Q} (hx : SEq (x.map g) x)
    (hy : SEq (y.map g) y') {t : Q} (h : FMem y x (g.symm t)) : FMem y' x t := by
  have h1 := (FMem.map g h).congr (hy.feq _) (hx.feq _)
  rwa [g.apply_symm_apply] at h1
theorem BlkPow.powSmall {S : Supp Q} (T : BlkPow S) : PowSmall S := by
  intro a ha
  obtain ⟨i0, haR, hD⟩ := T.dist a.I (cs a) (cs_small a)
  have := T.small i0
  refine ⟨T.L i0, T.small i0, fun x hx q hq => ?_⟩
  obtain ⟨s, hs, hd⟩ := hD (fun i t => FMem (a.c i) x t ∨ ∀ t' ≤ t, ¬ FMem (a.c i) x t')
    (fun i p => by
      by_cases h : ∃ q ≤ p, FMem (a.c i) x q
      · obtain ⟨q, h1, h2⟩ := h; exact ⟨q, h1, Or.inl h2⟩
      · exact ⟨p, le_rfl, Or.inr fun t ht h' => h ⟨t, ht, h'⟩⟩)
    (fun i p q hqp h => h.imp (fun h => h.mono hqp) (fun h t ht => h t (ht.trans hqp))) q
  have hcR : ∀ i, cs (a.c i) ⊆ T.L i0 := fun i => (cs_child a i).trans haR
  obtain ⟨e, he⟩ := hx.supp
  obtain ⟨ea, hea⟩ := ha.supp
  obtain ⟨e', he'⟩ := T.amal i0 s e
  obtain ⟨d0, hd0, hd0'⟩ := S.dir e ea
  obtain ⟨d, hdd, hdd'⟩ := S.dir d0 e'
  let E : a.I → Set (Shrink.{0} (T.L i0)) := fun i => {u | ∃ g ∈ S.H d,
    ((equivShrink.{0} (T.L i0)).symm u).1 ≤ g (T.ρ i0 s) ∧
    ∀ t ≤ ((equivShrink.{0} (T.L i0)).symm u).1, t ≤ g s → FMem (a.c i) x t}
  refine ⟨s, hs, p2_nm a (T.L i0) E, ?_, ?_, ?_⟩
  · refine HS.intro d (fun k hk => ?_) (fun x => ha.child x.1.1)
    rintro ⟨⟨i, u⟩, g, hg, h1, h2⟩
    obtain ⟨j, -, h4⟩ := p2_supp (hea k (hd0' (hdd hk))) i
    have hu : k ((equivShrink.{0} (T.L i0)).symm u).1 ∈ T.L i0 :=
      T.inv i0 k (S.sub _ hk) _ ((equivShrink.{0} (T.L i0)).symm u).2
    have h5 : ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨_, hu⟩)).1 =
        k ((equivShrink.{0} (T.L i0)).symm u).1 := by rw [Equiv.symm_apply_apply]
    refine ⟨⟨(j, equivShrink.{0} (T.L i0) ⟨_, hu⟩), g.trans k, S.trans_mem _ _ hg _ hk, ?_, ?_⟩,
      h5.symm, h4⟩
    · show ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨_, hu⟩)).1 ≤ k (g _)
      rw [h5]; exact k.monotone h1
    · intro t ht ht'
      change t ≤ ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨_, hu⟩)).1 at ht
      rw [h5] at ht
      refine mem_mv (he k (hd0 (hdd hk))) h4 (h2 _ ((p1_symm_le k).2 ht) ((p1_symm_le k).2 ht'))
  · rintro c (⟨y, rfl⟩ | hc)
    · exact ((equivShrink.{0} (T.L i0)).symm y.1.2).2
    · obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hc
      exact hcR y.1.1 hy
  · refine (FEq_iff _ _ _).2 ⟨fun i q' hq' hi q1 hq1 => ?_, ?_⟩
    · have h1 : FMem (x.c i) x q1 := FMem.child x i (hq1.trans hi)
      obtain ⟨q2, h2, j, -, h4⟩ := hq _ (hx.child i) q1 (hq1.trans (hq'.trans hs)) h1 q1 le_rfl
      have h5 : FMem (a.c j) x q2 := (h1.mono h2).congr h4 (FEq.refl _ _)
      have h6 : q2 ≤ s := h2.trans (hq1.trans hq')
      have h7 : T.ρ i0 q2 ≤ T.ρ i0 s := T.ρ_min i0 q2 _ (T.ρ_mem _ _) (h6.trans (T.le_ρ i0 s))
      obtain ⟨r', hr', h8, u, h9, h10⟩ := hd j _ (T.ρ_mem i0 q2) h7
      obtain ⟨v, hv, hv'⟩ := T.compat hr' h8
      have h11 : FMem (a.c j) x u := by
        refine h9.resolve_right fun h => h v (h10 v hv (hv'.trans h6)) (h5.mono hv')
      have h12 : ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨r', hr'⟩)).1 = r' := by
        rw [Equiv.symm_apply_apply]
      refine ⟨v, hv'.trans h2, ⟨(j, equivShrink.{0} (T.L i0) ⟨r', hr'⟩), OrderIso.refl Q,
        S.refl_mem _, ?_, ?_⟩, ?_, h4.mono hv'⟩
      · show ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨r', hr'⟩)).1 ≤ T.ρ i0 s
        rw [h12]; exact h8.trans h7
      · intro t ht ht'
        change t ≤ ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨r', hr'⟩)).1 at ht
        rw [h12] at ht
        exact h11.mono (h10 t ht ht')
      · show v ≤ ((equivShrink.{0} (T.L i0)).symm (equivShrink.{0} (T.L i0) ⟨r', hr'⟩)).1
        rw [h12]; exact hv
    · rintro ⟨⟨i, w⟩, g, hg, h1, h2⟩ q' hq' hi
      change q' ≤ ((equivShrink.{0} (T.L i0)).symm w).1 at hi
      show FMem (a.c i) x q'
      have hwR := ((equivShrink.{0} (T.L i0)).symm w).2
      generalize ((equivShrink.{0} (T.L i0)).symm w).1 = r at h1 h2 hi hwR
      refine FMem.loc fun q1 hq1 => ?_
      have h3 : q1 ≤ s := hq1.trans hq'
      have h7 : T.ρ i0 q1 ≤ T.ρ i0 s := T.ρ_min i0 q1 _ (T.ρ_mem _ _) (h3.trans (T.le_ρ i0 s))
      have h8 : T.ρ i0 q1 ≤ r := T.ρ_min i0 q1 _ hwR (hq1.trans hi)
      obtain ⟨t1, ht1, h9, u, h10, h11⟩ := hd i _ (T.ρ_mem i0 q1) h7
      rcases h10 with h10 | h10
      · obtain ⟨v, hv, hv'⟩ := T.compat ht1 h9
        exact ⟨v, hv', h10.mono (h11 v hv (hv'.trans h3))⟩
      · exfalso
        obtain ⟨g', hg', h12, v, h13, h14, h15⟩ :=
          he' g (hdd' hg) t1 ht1 (h9.trans h7) ((h9.trans h8).trans h1)
        have hge : g ∈ S.H e := hd0 (hdd hg)
        have hk : g.symm.trans g' ∈ S.H e := S.trans_mem _ _ (S.symm_mem _ _ hge) _ hg'
        have hkc : ∀ c ∈ T.L i0, (g.symm.trans g') c = c := by
          intro c hc
          have h16 := T.inv i0 g.symm (S.G_symm _ (S.sub _ hge)) c hc
          show g' (g.symm c) = c
          rw [h12 _ h16, g.apply_symm_apply]
        refine h10 v (h11 v h13 h14) (mem_mv (he _ hk) (y := a.c i) ?_ (h2 _ ?_ ?_))
        · rw [map_fix fun c hc => hkc c (hcR i hc)]; exact SEq.refl _
        · rw [p1_symm_le, hkc r hwR]; exact h13.trans (h9.trans h8)
        · rw [p1_symm_le]
          show v ≤ g' (g.symm (g s))
          rw [g.symm_apply_apply]; exact h15
theorem BlkPow.ev_ZF {S : Supp Q} (T : BlkPow S) : Ev (fun N G => ModelsZF (Vof S N G)) :=
  SymZF.ev_ZF T.toBlk.tame T.powSmall
end general2
section transl
open FirstOrder FirstOrder.Language
open OMA.S_mo_82972 (setLanguage MemSymbol setStructure Satisfies)
def tv {β : Type} : setLanguage.Term β → β
  | .var b => b
  | .func f _ => Empty.elim f
def rv : {l : ℕ} → MemSymbol l → Fin l × Fin l
  | _, .mem => (0, 1)
def lft {α : Type} {k m : ℕ} (g : α ⊕ Fin k → Fin m) : α ⊕ Fin (k + 1) → Fin (m + 1) :=
  Sum.elim (fun a => (g (.inl a)).castSucc)
    (Fin.lastCases (Fin.last m) (fun i => (g (.inr i)).castSucc))
def tr {α : Type} : {k : ℕ} → setLanguage.BoundedFormula α k → {m : ℕ} →
    (α ⊕ Fin k → Fin m) → Formula m
  | _, .falsum, _, _ => .bot
  | _, .equal t s, _, g => .eq (g (tv t)) (g (tv s))
  | _, .rel R ts, _, g => .mem (g (tv (ts (rv R).1))) (g (tv (ts (rv R).2)))
  | _, .imp a b, _, g => .imp (tr a g) (tr b g)
  | _, .all a, _, g => .all (tr a (lft g))
universe u
variable {M : Type u} {V : Set ZFSet.{0}}
def Mem' (j : M ≃ V) (x y : M) : Prop := (j x).1 ∈ (j y).1
theorem tv_realize (E : M → M → Prop) {β : Type} (t : setLanguage.Term β) (w : β → M) :
    (letI := setStructure E; t.realize w) = w (tv t) := by
  cases t with
  | var b => rfl
  | func f _ => exact Empty.elim f
theorem tr_sat (j : M ≃ V) {α : Type} {k : ℕ} (φ : setLanguage.BoundedFormula α k) :
    ∀ {m : ℕ} (g : α ⊕ Fin k → Fin m) (ρ : Fin m → ZFSet.{0}) (v : α → M) (xs : Fin k → M),
      (∀ s, ρ (g s) = (j (Sum.elim v xs s)).1) →
      (Sat V (tr φ g) ρ ↔ (letI := setStructure (Mem' j); φ.Realize v xs)) := by
  induction φ with
  | falsum => intro m g ρ v xs h; exact Iff.rfl
  | equal t s =>
    intro m g ρ v xs h
    have h1 := tv_realize (Mem' j) t (Sum.elim v xs)
    have h2 := tv_realize (Mem' j) s (Sum.elim v xs)
    show ρ (g (tv t)) = ρ (g (tv s)) ↔ (letI := setStructure (Mem' j);
      t.realize (Sum.elim v xs) = s.realize (Sum.elim v xs))
    rw [h, h, h1, h2, ← Subtype.ext_iff, j.injective.eq_iff]
  | rel R ts =>
    intro m g ρ v xs h
    cases R
    have h1 := tv_realize (Mem' j) (ts 0) (Sum.elim v xs)
    have h2 := tv_realize (Mem' j) (ts 1) (Sum.elim v xs)
    show ρ (g (tv (ts 0))) ∈ ρ (g (tv (ts 1))) ↔ (letI := setStructure (Mem' j);
      Mem' j ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs)))
    rw [h, h, h1, h2]
    exact Iff.rfl
  | imp a b iha ihb =>
    intro m g ρ v xs h
    exact imp_congr (iha g ρ v xs h) (ihb g ρ v xs h)
  | all a ih =>
    intro m g ρ v xs h
    have hs : ∀ x : M, ∀ s, (Fin.snoc ρ (j x).1 : Fin (m + 1) → ZFSet.{0}) (lft g s) =
        (j (Sum.elim v (Fin.snoc xs x : Fin (_ + 1) → M) s)).1 := by
      intro x s
      rcases s with a | i
      · simpa [lft] using h (.inl a)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [lft]
        · simpa [lft] using h (.inr i)
    constructor
    · intro H x
      exact (ih _ _ v (Fin.snoc xs x) (hs x)).1 (H _ (j x).2)
    · intro H x hx
      have h3 := (ih _ _ v (Fin.snoc xs (j.symm ⟨x, hx⟩)) (hs _)).2 (H (j.symm ⟨x, hx⟩))
      simpa using h3
def trF {n m : ℕ} (φ : setLanguage.Formula (Fin n)) (g : Fin n → Fin m) : Formula m :=
  tr φ (Sum.elim g Fin.elim0)
theorem trF_sat (j : M ≃ V) {n m : ℕ} (φ : setLanguage.Formula (Fin n)) (g : Fin n → Fin m)
    (ρ : Fin m → ZFSet.{0}) (v : Fin n → M) (h : ∀ i, ρ (g i) = (j (v i)).1) :
    Sat V (trF φ g) ρ ↔ Satisfies (Mem' j) φ v :=
  tr_sat j φ _ ρ v default (by
    rintro (i | i)
    · exact h i
    · exact i.elim0)
theorem models_of (j : M ≃ V) (h : ModelsZF V) : OMA.S_mo_82972.ModelsZF (Mem' j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have all : ∀ {p : ZFSet.{0} → Prop}, (∀ x : M, p (j x).1) → ∀ x ∈ V, p x := by
    intro p hp x hx
    have := hp (j.symm ⟨x, hx⟩)
    simpa using this
  have ex : ∀ {p : ZFSet.{0} → Prop}, (∃ x ∈ V, p x) → ∃ x : M, p (j x).1 := by
    rintro p ⟨x, hx, hp⟩
    exact ⟨j.symm ⟨x, hx⟩, by simpa using hp⟩
  have inj : ∀ {x y : M}, (j x).1 = (j y).1 ↔ x = y := fun {x y} => by
    rw [← Subtype.ext_iff, j.injective.eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact inj.1 (h1 _ (j a).2 _ (j b).2 (all hab))
  · obtain ⟨e, he⟩ := ex h2
    exact ⟨e, fun x => he _ (j x).2⟩
  · intro a b
    obtain ⟨p, hp⟩ := ex (h3 _ (j a).2 _ (j b).2)
    exact ⟨p, fun x => (hp _ (j x).2).trans (or_congr inj inj)⟩
  · intro a
    obtain ⟨u, hu⟩ := ex (h4 _ (j a).2)
    refine ⟨u, fun x => (hu _ (j x).2).trans ⟨fun h => ex h, ?_⟩⟩
    rintro ⟨y, hy⟩
    exact ⟨_, (j y).2, hy⟩
  · intro a
    obtain ⟨p, hp⟩ := ex (h5 _ (j a).2)
    exact ⟨p, fun x => (hp _ (j x).2).trans ⟨fun h y => h _ (j y).2, fun h => all h⟩⟩
  · obtain ⟨w, hw1, hw2⟩ := ex h6
    obtain ⟨e, he⟩ := ex hw1
    refine ⟨w, ⟨e, fun x => he.1 _ (j x).2, he.2⟩, fun x hx => ?_⟩
    obtain ⟨s, hs⟩ := ex (hw2 _ (j x).2 hx)
    exact ⟨s, fun y => (hs.1 _ (j y).2).trans (or_congr Iff.rfl inj), hs.2⟩
  · rintro a ⟨x, hx⟩
    obtain ⟨y, hy⟩ := ex (h7 _ (j a).2 ⟨_, (j x).2, hx⟩)
    exact ⟨y, hy.1, fun z hz hzy => hy.2 ⟨_, (j z).2, hzy, hz⟩⟩
  · intro n φ v a
    obtain ⟨b, hb⟩ := ex (h8 n (trF φ (Fin.cons (Fin.last n) Fin.castSucc))
      (fun i => (j (v i)).1) (fun i => (j (v i)).2) _ (j a).2)
    refine ⟨b, fun x => (hb _ (j x).2).trans (and_congr Iff.rfl (trF_sat j φ _ _ _ ?_))⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · intro n φ v a hf
    have key : ∀ x y : M, Sat V (trF φ (Fin.cons (Fin.last n).castSucc
        (Fin.cons (Fin.last (n + 1)) (fun i : Fin n => i.castSucc.castSucc))))
        (Fin.snoc (Fin.snoc (fun i => (j (v i)).1) (j x).1 : Fin (n + 1) → ZFSet.{0}) (j y).1) ↔
        Satisfies (Mem' j) φ (Fin.cons x (Fin.cons y v)) := by
      intro x y
      refine trF_sat j φ _ _ _ ?_
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp
    obtain ⟨b, hb⟩ := ex (h9 n _ (fun i => (j (v i)).1) (fun i => (j (v i)).2) _ (j a).2
      (by
        refine all fun x hx => all fun y1 => all fun y2 => ?_
        intro k1 k2
        exact inj.2 ((hf x hx).unique ((key x y1).1 k1) ((key x y2).1 k2))))
    refine ⟨b, fun y => (hb _ (j y).2).trans ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨x, hx, hs⟩ := ex h
      exact ⟨x, hx, (key x y).1 hs⟩
    · rintro ⟨x, hx, hs⟩
      exact ⟨_, (j x).2, hx, (key x y).2 hs⟩
end transl
section gate
variable {Q : Type 1} [PartialOrder Q]
theorem Vof_countable (S : Supp Q) {N : Set (Name Q)} (hN : N.Countable) (G : Set Q) :
    (Vof S N G).Countable :=
  (hN.image (val N G)).mono (by rintro _ ⟨τ, h, _, rfl⟩; exact ⟨τ, h, rfl⟩)
theorem gateway_of [Nonempty Q] {S : Supp Q} (hZ : Ev (fun N G => ModelsZF (Vof S N G)))
    {P : Set ZFSet.{0} → Prop} (h : Ev (fun N G => P (Vof S N G))) :
    ∃ V : Set ZFSet.{0}, V.Countable ∧ (∀ x ∈ V, ∀ y ∈ x, y ∈ V) ∧ ModelsZF V ∧ P V := by
  obtain ⟨N, G, hN, h1, h2⟩ := (h.and hZ).exists_countable
  exact ⟨_, Vof_countable S hN G, fun x hx y hy => Vof_transitive S N G hx hy, h2, h1⟩
end gate
end SymZF
namespace PF
universe u
structure Idl (K : Type u) where
  S : Set (Set K)
  empty : ∅ ∈ S
  down : ∀ A B, B ∈ S → A ⊆ B → A ∈ S
  union : ∀ A B, A ∈ S → B ∈ S → A ∪ B ∈ S
variable {K : Type u}
def Cd (I : Idl K) : Type u := {p : K → Option Bool // {x | p x ≠ none} ∈ I.S}
variable {I : Idl K}
namespace Cd
def dom (p : Cd I) : Set K := {x | p.1 x ≠ none}
theorem dom_mem (p : Cd I) : p.dom ∈ I.S := p.2
instance : PartialOrder (Cd I) where
  le p q := ∀ x b, q.1 x = some b → p.1 x = some b
  le_refl p x b h := h
  le_trans p q r h h' x b hx := h x b (h' x b hx)
  le_antisymm p q h h' := by
    apply Subtype.ext
    funext x
    cases hp : p.1 x with
    | none =>
      cases hq : q.1 x with
      | none => rfl
      | some b => rw [h x b hq] at hp; exact hp.symm ▸ rfl
    | some b => exact (h' x b hp).symm
theorem le_def (p q : Cd I) : p ≤ q ↔ ∀ x b, q.1 x = some b → p.1 x = some b := Iff.rfl
instance : OrderTop (Cd I) where
  top := ⟨fun _ => none, by simpa using I.empty⟩
  le_top p x b h := by simp at h
theorem top_apply (x : K) : (⊤ : Cd I).1 x = none := rfl
theorem dom_mono {p q : Cd I} (h : p ≤ q) : q.dom ⊆ p.dom := by
  intro x hx
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hx
  show p.1 x ≠ none
  rw [h x b hb]; simp
def Agree (p q : Cd I) : Prop := ∀ x b c, p.1 x = some b → q.1 x = some c → b = c
def join (p q : Cd I) : Cd I :=
  ⟨fun x => (p.1 x).orElse (fun _ => q.1 x), I.down _ _ (I.union _ _ p.2 q.2) (by
    intro x hx
    by_cases h : p.1 x = none
    · right
      simpa [h] using hx
    · exact Or.inl h)⟩
theorem join_left (p q : Cd I) : join p q ≤ p := by
  intro x b h
  show (p.1 x).orElse _ = some b
  rw [h]; rfl
theorem join_right {p q : Cd I} (h : Agree p q) : join p q ≤ q := by
  intro x b hx
  show (p.1 x).orElse _ = some b
  cases hp : p.1 x with
  | none => exact hx
  | some c => rw [h x c b hp hx]; rfl
theorem le_join {p q r : Cd I} (h : r ≤ p) (h' : r ≤ q) : r ≤ join p q := by
  intro x b hx
  change (p.1 x).orElse (fun _ => q.1 x) = some b at hx
  cases hp : p.1 x with
  | none => rw [hp] at hx; exact h' x b hx
  | some c => rw [hp] at hx; exact h x b (hp.trans hx)
theorem agree_of_le {p q r : Cd I} (h : r ≤ p) (h' : r ≤ q) : Agree p q := by
  intro x b c hb hc
  have := (h x b hb).symm.trans (h' x c hc)
  exact Option.some.inj this
noncomputable def res (B : Set K) (p : Cd I) : Cd I := by
  classical
  exact ⟨fun x => if x ∈ B then p.1 x else none, I.down _ _ p.2 (by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    split at hx
    · exact hx
    · exact (hx rfl).elim)⟩
theorem res_mem {B : Set K} (p : Cd I) {x : K} (h : x ∈ B) : (res B p).1 x = p.1 x := by
  classical
  exact if_pos h
theorem res_not {B : Set K} (p : Cd I) {x : K} (h : x ∉ B) : (res B p).1 x = none := by
  classical
  exact if_neg h
theorem res_some {B : Set K} {p : Cd I} {x : K} {b : Bool} :
    (res B p).1 x = some b ↔ x ∈ B ∧ p.1 x = some b := by
  by_cases h : x ∈ B
  · simp [res_mem p h, h]
  · simp [res_not p h, h]
theorem le_res (B : Set K) (p : Cd I) : p ≤ res B p := fun _ _ h => (res_some.1 h).2
theorem res_mono (B : Set K) {p q : Cd I} (h : p ≤ q) : res B p ≤ res B q :=
  fun x b hx => res_some.2 ⟨(res_some.1 hx).1, h x b (res_some.1 hx).2⟩
theorem dom_res (B : Set K) (p : Cd I) : (res B p).dom ⊆ B := by
  intro x hx
  by_contra h
  exact hx (res_not p h)
theorem res_eq {B : Set K} {p : Cd I} (h : p.dom ⊆ B) : res B p = p := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ B
  · exact res_mem p hx
  · rw [res_not p hx]
    by_contra hne
    exact hx (h (fun h0 => hne h0.symm))
theorem res_agree {B : Set K} {r q : Cd I} (hr : r.dom ⊆ B) (h : r ≤ res B q) : Agree r q := by
  intro x b c hb hc
  have hx : x ∈ B := hr (show r.1 x ≠ none by rw [hb]; simp)
  exact Option.some.inj (hb.symm.trans (h x c (res_some.2 ⟨hx, hc⟩)))
theorem res_join {B : Set K} {r q : Cd I} (hr : r.dom ⊆ B) (h : r ≤ res B q) :
    res B (join r q) = r := by
  apply le_antisymm
  · intro x b hx
    exact res_some.2 ⟨hr (show r.1 x ≠ none by rw [hx]; simp), join_left r q x b hx⟩
  · intro x b hx
    obtain ⟨h1, h2⟩ := res_some.1 hx
    change (r.1 x).orElse (fun _ => q.1 x) = some b at h2
    cases hp : r.1 x with
    | none => rw [hp] at h2; exact hp.symm.trans (h x b (res_some.2 ⟨h1, h2⟩))
    | some c => rw [hp] at h2; exact h2
end Cd
def Pres (I : Idl K) (σ : Equiv.Perm K) : Prop := ∀ A, σ '' A ∈ I.S ↔ A ∈ I.S
theorem Pres.symm {σ : Equiv.Perm K} (h : Pres I σ) : Pres I σ.symm := by
  intro A
  rw [← h (σ.symm '' A), ← Set.image_comp]
  simp
theorem Pres.trans {σ τ : Equiv.Perm K} (h : Pres I σ) (h' : Pres I τ) : Pres I (σ.trans τ) := by
  intro A
  have : (σ.trans τ) '' A = τ '' (σ '' A) := by rw [← Set.image_comp]; rfl
  rw [this, h', h]
theorem Pres.refl : Pres I (Equiv.refl K) := by intro A; simp
def actFun {σ : Equiv.Perm K} (h : Pres I σ) (p : Cd I) : Cd I :=
  ⟨fun x => p.1 (σ.symm x), by
    have : {x | p.1 (σ.symm x) ≠ none} = σ '' {x | p.1 x ≠ none} := by
      ext x
      constructor
      · intro hx; exact ⟨σ.symm x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [this]; exact (h _).2 p.2⟩
def act {σ : Equiv.Perm K} (h : Pres I σ) : Cd I ≃o Cd I where
  toFun := actFun h
  invFun := actFun h.symm
  left_inv p := by apply Subtype.ext; funext x; simp [actFun]
  right_inv p := by apply Subtype.ext; funext x; simp [actFun]
  map_rel_iff' := by
    intro p q
    constructor
    · intro hh x b hx
      have hx' : q.1 (σ.symm (σ x)) = some b := by rw [Equiv.symm_apply_apply]; exact hx
      have h1 : p.1 (σ.symm (σ x)) = some b := hh (σ x) b hx'
      rwa [Equiv.symm_apply_apply] at h1
    · intro hh x b hx
      exact hh _ b hx
theorem act_apply {σ : Equiv.Perm K} (h : Pres I σ) (p : Cd I) (x : K) :
    (act h p).1 x = p.1 (σ.symm x) := rfl
theorem act_symm {σ : Equiv.Perm K} (h : Pres I σ) : (act h).symm = act h.symm := rfl
theorem act_trans {σ τ : Equiv.Perm K} (h : Pres I σ) (h' : Pres I τ) :
    (act h).trans (act h') = act (h.trans h') := by
  apply OrderIso.ext; funext p; apply Subtype.ext; funext x; rfl
theorem act_refl : act (Pres.refl (I := I)) = OrderIso.refl (Cd I) := by
  apply OrderIso.ext; funext p; apply Subtype.ext; funext x; rfl
theorem act_fix {σ : Equiv.Perm K} (h : Pres I σ) {B : Set K} (hB : ∀ x ∈ B, σ x = x)
    {p : Cd I} (hp : p.dom ⊆ B) : act h p = p := by
  apply Subtype.ext
  funext x
  rw [act_apply]
  by_cases hx : x ∈ B
  · rw [show σ.symm x = x from σ.symm_apply_eq.2 (hB x hx).symm]
  · have h1 : p.1 x = none := by by_contra hne; exact hx (hp hne)
    have h2 : σ.symm x ∉ B := fun h2 => hx (by
      have := hB _ h2
      rw [Equiv.apply_symm_apply] at this
      rw [this]; exact h2)
    have h3 : p.1 (σ.symm x) = none := by by_contra hne; exact h2 (hp hne)
    rw [h1, h3]
theorem act_agree {σ : Equiv.Perm K} (h : Pres I σ) {B : Set K} (hB : ∀ x ∈ B, σ x = x)
    {p q : Cd I} (hq : q ≤ Cd.res B p) (hd : ∀ x ∈ p.dom, x ∉ B → σ x ∉ q.dom) :
    Cd.Agree (act h p) q := by
  intro x b c hb hc
  rw [act_apply] at hb
  have h1 : σ.symm x ∈ p.dom := by show p.1 _ ≠ none; rw [hb]; simp
  by_cases hx : σ.symm x ∈ B
  · have h2 := hB _ hx
    rw [Equiv.apply_symm_apply] at h2
    rw [← h2] at hb hx
    exact Option.some.inj ((hq x b (Cd.res_some.2 ⟨hx, hb⟩)).symm.trans hc)
  · refine (hd _ h1 hx ?_).elim
    rw [Equiv.apply_symm_apply]
    show q.1 x ≠ none
    rw [hc]; simp
theorem chain_bound {ι : Type*} (p : ι → Cd I) (hc : ∀ i j, p i ≤ p j ∨ p j ≤ p i)
    (hU : (⋃ i, (p i).dom) ∈ I.S) : ∃ q : Cd I, (∀ i, q ≤ p i) ∧ q.dom ⊆ ⋃ i, (p i).dom := by
  classical
  let f : K → Option Bool := fun x => if h : ∃ i, (p i).1 x ≠ none then (p h.choose).1 x else none
  have hf : ∀ x i b, (p i).1 x = some b → f x = some b := by
    intro x i b hb
    have h : ∃ i, (p i).1 x ≠ none := ⟨i, by rw [hb]; simp⟩
    have h1 : f x = (p h.choose).1 x := dif_pos h
    obtain ⟨c, h2⟩ := Option.ne_none_iff_exists'.1 h.choose_spec
    rw [h1]
    rcases hc i h.choose with h3 | h3
    · rw [h2, ← hb, h3 x c h2]
    · exact h3 x b hb
  have hd : {x | f x ≠ none} ⊆ ⋃ i, (p i).dom := by
    intro x hx
    by_cases h : ∃ i, (p i).1 x ≠ none
    · obtain ⟨i, hi⟩ := h; exact Set.mem_iUnion.2 ⟨i, hi⟩
    · exact (hx (dif_neg h)).elim
  exact ⟨⟨f, I.down _ _ hU hd⟩, fun i x b hb => hf x i b hb, hd⟩
theorem fusion {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (hI : ∀ (i : ι) (p : Set.Iio i → Cd I), (∀ a b, a ≤ b → p b ≤ p a) →
      (⋃ a, (p a).dom) ∈ I.S)
    (hI' : ∀ p : ι → Cd I, (∀ a b, a ≤ b → p b ≤ p a) → (⋃ a, (p a).dom) ∈ I.S)
    (D : ι → Cd I → Prop) (hD : ∀ i p, ∃ q ≤ p, D i q) (hDm : ∀ i p q, q ≤ p → D i p → D i q)
    (p0 : Cd I) : ∃ q ≤ p0, ∀ i, D i q := by
  classical
  let step : (i : ι) → ((j : ι) → j < i → Cd I) → Cd I := fun i f =>
    if h : ∃ q, q ≤ p0 ∧ (∀ j hj, q ≤ f j hj) ∧ D i q then h.choose else p0
  let s : ι → Cd I := fun i => (wellFounded_lt (α := ι)).fix step i
  have hs : ∀ i, s i = step i (fun j _ => s j) := fun i => WellFounded.fix_eq _ _ _
  have key : ∀ i, s i ≤ p0 ∧ (∀ j < i, s i ≤ s j) ∧ D i (s i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hanti : ∀ a b : Set.Iio i, a ≤ b → s b.1 ≤ s a.1 := by
        intro a b hab
        rcases hab.lt_or_eq with h | h
        · exact (ih b.1 b.2).2.1 a.1 h
        · rw [h]
      have h : ∃ q, q ≤ p0 ∧ (∀ j, j < i → q ≤ s j) ∧ D i q := by
        by_cases hne : Nonempty (Set.Iio i)
        · obtain ⟨q, hq, _⟩ := chain_bound (fun a : Set.Iio i => s a.1)
            (fun a b => (le_total a b).elim (fun h => Or.inr (hanti a b h))
              (fun h => Or.inl (hanti b a h))) (hI i _ hanti)
          obtain ⟨q', h1, h2⟩ := hD i q
          obtain ⟨a⟩ := hne
          exact ⟨q', h1.trans ((hq a).trans (ih a.1 a.2).1), fun j hj => h1.trans (hq ⟨j, hj⟩), h2⟩
        · obtain ⟨q', h1, h2⟩ := hD i p0
          exact ⟨q', h1, fun j hj => (hne ⟨⟨j, hj⟩⟩).elim, h2⟩
      have h1 : s i = h.choose := (hs i).trans (dif_pos h)
      rw [h1]
      exact h.choose_spec
  have hanti : ∀ a b : ι, a ≤ b → s b ≤ s a := by
    intro a b hab
    rcases hab.lt_or_eq with h | h
    · exact (key b).2.1 a h
    · rw [h]
  by_cases hne : Nonempty ι
  · obtain ⟨q, hq, _⟩ := chain_bound s (fun a b => (le_total a b).elim (fun h => Or.inr (hanti a b h))
      (fun h => Or.inl (hanti b a h))) (hI' s hanti)
    obtain ⟨i⟩ := hne
    exact ⟨q, (hq i).trans (key i).1, fun j => hDm j _ _ (hq j) (key j).2.2⟩
  · exact ⟨p0, le_rfl, fun i => (hne ⟨i⟩).elim⟩
end PF
namespace Cloud
open Cardinal
universe u
theorem exists_perm {X : Type} [Infinite X] (C P Q : Set X) (hC : #C < #X) (hP : #P < #X)
    (hQ : #Q < #X) : ∃ π : Equiv.Perm X, (∀ x ∈ C, π x = x) ∧ ∀ x ∈ P, x ∉ C → π x ∉ Q := by
  classical
  have hω : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  let U : Set X := C ∪ (P ∪ Q)
  have hU : #U < #X := (mk_union_le _ _).trans_lt (add_lt_of_lt hω hC
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hω hP hQ)))
  have hUc : #(Uᶜ : Set X) = #X := mk_compl_of_infinite U hU
  have hle : #(P \ C : Set X) ≤ #(Uᶜ : Set X) := by
    rw [hUc]; exact ((mk_le_mk_of_subset Set.sdiff_subset).trans hP.le)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
  have hfU : ∀ x, (f x).1 ∉ U := fun x => (f x).2
  let fw : X → X := fun x =>
    if h : x ∈ P \ C then (f ⟨x, h⟩).1 else
      if h' : ∃ y, (f y).1 = x then h'.choose.1 else x
  have h1 : ∀ x (h : x ∈ P \ C), fw x = (f ⟨x, h⟩).1 := fun x h => dif_pos h
  have hnot : ∀ y, (f y).1 ∉ P \ C := fun y hy => hfU y (Or.inr (Or.inl hy.1))
  have h2 : ∀ y : (P \ C : Set X), fw (f y).1 = y.1 := by
    intro y
    have h' : ∃ z, (f z).1 = (f y).1 := ⟨y, rfl⟩
    have : fw (f y).1 = h'.choose.1 := (dif_neg (hnot y)).trans (dif_pos h')
    rw [this, f.injective (Subtype.ext h'.choose_spec)]
  have h3 : ∀ x, x ∉ P \ C → (¬ ∃ y, (f y).1 = x) → fw x = x := fun x h h' =>
    (dif_neg h).trans (dif_neg h')
  have hinv : ∀ x, fw (fw x) = x := by
    intro x
    by_cases h : x ∈ P \ C
    · rw [h1 x h]; exact h2 ⟨x, h⟩
    · by_cases h' : ∃ y, (f y).1 = x
      · obtain ⟨y, rfl⟩ := h'
        rw [h2 y]; exact h1 y.1 y.2
      · rw [h3 x h h', h3 x h h']
  refine ⟨⟨fw, fw, hinv, hinv⟩, ?_, ?_⟩
  · intro x hx
    refine h3 x (fun h => h.2 hx) ?_
    rintro ⟨y, rfl⟩
    exact hfU y (Or.inl hx)
  · intro x hx hxC hQ'
    have h : x ∈ P \ C := ⟨hx, hxC⟩
    change fw x ∈ Q at hQ'
    rw [h1 x h] at hQ'
    exact hfU ⟨x, h⟩ (Or.inr (Or.inr hQ'))
structure Sys where
  L : Type 1
  A : L → Type
  T : L → Type
  inf : ∀ b, Infinite (T b)
  Gp : Type 1
  [grp : Group Gp]
  [act : ∀ b, MulAction Gp (A b)]
variable (Y : Sys)
abbrev K : Type 1 := Σ b : Y.L, Y.A b × Y.T b × Y.T b
def J : PF.Idl (K Y) where
  S := {D | Small.{0} {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ D} ∧
    ∀ b, #{x : Y.A b × Y.T b × Y.T b | (⟨b, x⟩ : K Y) ∈ D} < #(Y.T b)}
  empty := by
    refine ⟨?_, fun b => ?_⟩
    · have : {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ (∅ : Set (K Y))} = ∅ := by ext; simp
      rw [this]; infer_instance
    · haveI := Y.inf b
      have : {x : Y.A b × Y.T b × Y.T b | (⟨b, x⟩ : K Y) ∈ (∅ : Set (K Y))} = ∅ := by ext; simp
      rw [this]; rw [mk_eq_zero]; exact aleph0_pos.trans_le (aleph0_le_mk (Y.T b))
  down := by
    rintro A B ⟨h1, h2⟩ h
    refine ⟨?_, fun b => lt_of_le_of_lt (mk_le_mk_of_subset fun x hx => h hx) (h2 b)⟩
    haveI := h1
    refine small_subset (t := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ A})
      (s := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ B}) ?_
    rintro b ⟨x, hx⟩
    exact ⟨x, h hx⟩
  union := by
    rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, fun b => ?_⟩
    · haveI := h1; haveI := h3
      refine small_subset (t := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ A ∪ B})
        (s := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ A} ∪ {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ B}) ?_
      rintro b ⟨x, hx⟩
      exact hx.imp (fun h => ⟨x, h⟩) (fun h => ⟨x, h⟩)
    · haveI := Y.inf b
      exact (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk _) (h2 b) (h4 b))
def mv (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) : Equiv.Perm (K Y) :=
  letI := Y.grp
  letI := Y.act
  { toFun := fun x => ⟨x.1, g • x.2.1, π x.1 x.2.1 x.2.2.1, x.2.2.2⟩
    invFun := fun x => ⟨x.1, g⁻¹ • x.2.1, (π x.1 (g⁻¹ • x.2.1)).symm x.2.2.1, x.2.2.2⟩
    left_inv := by rintro ⟨b, a, ξ, η⟩; simp
    right_inv := by rintro ⟨b, a, ξ, η⟩; simp }
theorem mv_level (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (x : K Y) :
    (mv Y g π x).1 = x.1 := rfl
theorem mv_symm_level (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (x : K Y) :
    ((mv Y g π).symm x).1 = x.1 := rfl
def mvl (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (b : Y.L) :
    Y.A b × Y.T b × Y.T b → Y.A b × Y.T b × Y.T b :=
  letI := Y.grp
  letI := Y.act
  fun x => (g • x.1, π b x.1 x.2.1, x.2.2)
theorem mv_apply (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (b : Y.L)
    (x : Y.A b × Y.T b × Y.T b) : mv Y g π ⟨b, x⟩ = ⟨b, mvl Y g π b x⟩ := rfl
theorem mv_ideal (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) {D : Set (K Y)}
    (hD : D ∈ (J Y).S) : mv Y g π '' D ∈ (J Y).S := by
  obtain ⟨h1, h2⟩ := hD
  refine ⟨?_, fun b => ?_⟩
  · have := h1
    refine small_subset (t := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ mv Y g π '' D})
      (s := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ D}) ?_
    rintro b ⟨x, ⟨c, y⟩, hy, hxy⟩
    obtain rfl : c = b := congrArg Sigma.fst hxy
    exact ⟨y, hy⟩
  · refine lt_of_le_of_lt ?_ (h2 b)
    refine (mk_le_mk_of_subset ?_).trans
      (mk_image_le (f := mvl Y g π b) (s := {x | (⟨b, x⟩ : K Y) ∈ D}))
    rintro x ⟨⟨c, y⟩, hy, hxy⟩
    rw [mv_apply] at hxy
    obtain rfl : c = b := congrArg Sigma.fst hxy
    exact ⟨y, hy, by simpa using hxy⟩
theorem exists_mv_symm (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) :
    ∃ g' π', (mv Y g π).symm = mv Y g' π' := by
  letI := Y.grp
  letI := Y.act
  refine ⟨g⁻¹, fun b a => (π b (g⁻¹ • a)).symm, ?_⟩
  ext1 ⟨b, a, ξ, η⟩
  rfl
theorem mv_pres (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) : PF.Pres (J Y) (mv Y g π) := by
  intro D
  constructor
  · intro hD
    obtain ⟨g', π', h⟩ := exists_mv_symm Y g π
    have := mv_ideal Y g' π' hD
    rwa [← h, ← Set.image_comp, Equiv.symm_comp_self, Set.image_id] at this
  · exact mv_ideal Y g π
theorem exists_move (g : Y.Gp) (C : ∀ b, Y.A b → Set (Y.T b)) {P D : Set (K Y)}
    (hC : ∀ b a, #(C b a) < #(Y.T b)) (hP : P ∈ (J Y).S) (hD : D ∈ (J Y).S) :
    ∃ π : ∀ b, Y.A b → Equiv.Perm (Y.T b), (∀ b a, ∀ ξ ∈ C b a, π b a ξ = ξ) ∧
      ∀ b a ξ η, (⟨b, a, ξ, η⟩ : K Y) ∈ P → ξ ∉ C b a → mv Y g π ⟨b, a, ξ, η⟩ ∉ D := by
  letI := Y.grp
  letI := Y.act
  have h : ∀ b a, ∃ π : Equiv.Perm (Y.T b), (∀ x ∈ C b a, π x = x) ∧
      ∀ x ∈ {ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ P}, x ∉ C b a →
        π x ∉ {ξ | ∃ η, (⟨b, g • a, ξ, η⟩ : K Y) ∈ D} := by
    intro b a
    have := Y.inf b
    have key : ∀ (E : Set (K Y)) (a : Y.A b), E ∈ (J Y).S →
        #{ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ E} < #(Y.T b) := by
      intro E a hE
      refine lt_of_le_of_lt ((mk_le_mk_of_subset ?_).trans
        (mk_image_le (f := fun x : Y.A b × Y.T b × Y.T b => x.2.1)
          (s := {x | (⟨b, x⟩ : K Y) ∈ E}))) (hE.2 b)
      rintro ξ ⟨η, hη⟩
      exact ⟨(a, ξ, η), hη, rfl⟩
    exact exists_perm _ _ _ (hC b a) (key P a hP) (key D (g • a) hD)
  choose π h1 h2 using h
  exact ⟨π, h1, fun b a ξ η hp hξ hd => h2 b a ξ ⟨η, hp⟩ hξ ⟨η, hd⟩⟩
end Cloud
namespace Cloud
open Cardinal SymZF
structure Sup (Y : Sys) where
  DA : Type 1
  ne : Nonempty DA
  HA : letI := Y.grp; DA → Subgroup Y.Gp
  dir : letI := Y.grp; ∀ d d', ∃ d'', HA d'' ≤ HA d ∧ HA d'' ≤ HA d'
  nor : letI := Y.grp; ∀ (g : Y.Gp) (d : DA), ∃ d', ∀ h ∈ HA d', g⁻¹ * h * g ∈ HA d
  mu : Cardinal.{0}
  om : ℵ₀ ≤ mu
  lt : ∀ b, mu < #(Y.T b)
  reg : ∀ b, (#(Y.T b)).IsRegular
variable {Y : Sys} (Z : Sup Y)
abbrev Pt (Y : Sys) : Type 1 := Σ b : Y.L, Y.A b × Y.T b
def Fx (d : Z.DA) {b : Y.L} (a : Y.A b) : Prop :=
  letI := Y.grp; letI := Y.act; ∀ h ∈ Z.HA d, h • a = a
def Kp (d : Z.DA) (C : Set (Pt Y)) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) : Prop :=
  ∀ b a ξ, (⟨b, a, ξ⟩ : Pt Y) ∈ C → Fx Z d a → π b a ξ = ξ
abbrev Q (Y : Sys) : Type 1 := PF.Cd (J Y)
def au (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) : Q Y ≃o Q Y := PF.act (mv_pres Y g π)
theorem au_congr {g g' : Y.Gp} {π π' : ∀ b, Y.A b → Equiv.Perm (Y.T b)}
    {σ : Equiv.Perm (K Y)} (h : PF.Pres (J Y) σ) (e : σ = mv Y g π) : PF.act h = au g π := by
  subst e; rfl
theorem au_refl : letI := Y.grp; au (1 : Y.Gp) (fun _ _ => Equiv.refl _) = OrderIso.refl (Q Y) := by
  letI := Y.grp
  letI := Y.act
  rw [← PF.act_refl]
  refine (au_congr (g' := 1) (π' := fun _ _ => Equiv.refl _) _ ?_).symm
  ext1 ⟨b, a, ξ, η⟩
  show _ = (⟨b, (1 : Y.Gp) • a, ξ, η⟩ : K Y)
  rw [one_smul]; rfl
theorem au_trans (g g' : Y.Gp) (π π' : ∀ b, Y.A b → Equiv.Perm (Y.T b)) :
    letI := Y.grp; letI := Y.act
    (au g π).trans (au g' π') = au (g' * g) (fun b a => (π b a).trans (π' b (g • a))) := by
  letI := Y.grp
  letI := Y.act
  unfold au
  rw [PF.act_trans]
  refine au_congr (g' := 1) (π' := fun _ _ => Equiv.refl _) _ ?_
  ext1 ⟨b, a, ξ, η⟩
  show (⟨b, g' • g • a, _, η⟩ : K Y) = ⟨b, (g' * g) • a, _, η⟩
  rw [mul_smul]; rfl
theorem au_symm (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) :
    letI := Y.grp; letI := Y.act
    (au g π).symm = au g⁻¹ (fun b a => (π b (g⁻¹ • a)).symm) := by
  letI := Y.grp
  letI := Y.act
  unfold au
  rw [PF.act_symm]
  refine au_congr (g' := 1) (π' := fun _ _ => Equiv.refl _) _ ?_
  ext1 ⟨b, a, ξ, η⟩
  rfl
def SS : Supp (Q Y) :=
  letI := Y.grp
  letI := Y.act
  { D := Z.DA × {C : Set (Pt Y) // #C ≤ lift.{1} Z.mu}
    ne := by
      obtain ⟨d⟩ := Z.ne
      exact ⟨d, ∅, by rw [mk_eq_zero]; exact bot_le⟩
    H := fun e => {f | ∃ g ∈ Z.HA e.1, ∃ π, Kp Z e.1 e.2.1 π ∧ f = au g π}
    G := {f | ∃ g π, f = au g π}
    refl_mem := fun e => ⟨1, one_mem _, fun _ _ => Equiv.refl _, fun _ _ _ _ _ => rfl, au_refl.symm⟩
    symm_mem := by
      rintro e f ⟨g, hg, π, hπ, rfl⟩
      refine ⟨g⁻¹, inv_mem hg, _, ?_, au_symm g π⟩
      intro b a ξ hC ha
      show (π b (g⁻¹ • a)).symm ξ = ξ
      rw [ha _ (inv_mem hg), Equiv.symm_apply_eq]
      exact (hπ b a ξ hC ha).symm
    trans_mem := by
      rintro e f ⟨g, hg, π, hπ, rfl⟩ f' ⟨g', hg', π', hπ', rfl⟩
      refine ⟨g' * g, mul_mem hg' hg, _, ?_, au_trans g g' π π'⟩
      intro b a ξ hC ha
      show π' b (g • a) (π b a ξ) = ξ
      rw [ha g hg, hπ b a ξ hC ha, hπ' b a ξ hC ha]
    sub := by rintro e f ⟨g, _, π, _, rfl⟩; exact ⟨g, π, rfl⟩
    G_symm := by rintro f ⟨g, π, rfl⟩; exact ⟨_, _, au_symm g π⟩
    G_trans := by rintro f ⟨g, π, rfl⟩ f' ⟨g', π', rfl⟩; exact ⟨_, _, au_trans g g' π π'⟩
    dir := by
      rintro ⟨d, C, hC⟩ ⟨d', C', hC'⟩
      obtain ⟨d'', h, h'⟩ := Z.dir d d'
      refine ⟨⟨d'', C ∪ C', (mk_union_le _ _).trans
        (add_le_of_le (by simpa using Z.om) hC hC')⟩, ?_, ?_⟩
      · rintro f ⟨g, hg, π, hπ, rfl⟩
        exact ⟨g, h hg, π, fun b a ξ hc ha => hπ b a ξ (Or.inl hc) (fun k hk => ha k (h hk)), rfl⟩
      · rintro f ⟨g, hg, π, hπ, rfl⟩
        exact ⟨g, h' hg, π, fun b a ξ hc ha => hπ b a ξ (Or.inr hc) (fun k hk => ha k (h' hk)), rfl⟩
    conj := by
      rintro f ⟨g, π, rfl⟩ ⟨d, C, hC⟩
      obtain ⟨d', hd'⟩ := Z.nor g d
      refine ⟨⟨d', (fun x : Pt Y => (⟨x.1, g • x.2.1, π x.1 x.2.1 x.2.2⟩ : Pt Y)) '' C,
        mk_image_le.trans hC⟩, ?_⟩
      rintro f ⟨k, hk, ρ, hρ, rfl⟩
      refine ⟨g⁻¹ * (k * g), by rw [← mul_assoc]; exact hd' k hk,
        fun b a => ((π b a).trans (ρ b (g • a))).trans (π b (g⁻¹ • (k * g) • a)).symm, ?_, ?_⟩
      · intro b a ξ hc ha
        have hka : k • g • a = g • a := by
          have := ha _ (hd' k hk)
          rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
          exact this
        have h1 : ρ b (g • a) (π b a ξ) = π b a ξ := by
          refine hρ b (g • a) _ ⟨⟨b, a, ξ⟩, hc, rfl⟩ fun k' hk' => ?_
          have := ha _ (hd' k' hk')
          rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
          exact this
        show (π b (g⁻¹ • (k * g) • a)).symm (ρ b (g • a) (π b a ξ)) = ξ
        rw [h1, mul_smul, hka, inv_smul_smul, Equiv.symm_apply_apply]
      · rw [au_symm, au_trans, au_trans] }
def lv (B : Set Y.L) : Set (K Y) := {x | x.1 ∈ B}
def Rp (B : Set Y.L) : Set (Q Y) := {p | p.dom ⊆ lv B}
theorem Rp_small (B : Set Y.L) (hB : Small.{0} B) : Small.{0} (Rp B) := by
  have : Small.{0} ((Σ b : B, Y.A b.1 × Y.T b.1 × Y.T b.1) → Option Bool) := inferInstance
  refine small_of_injective (f := fun p : Rp B => fun x : (Σ b : B, Y.A b.1 × Y.T b.1 × Y.T b.1) =>
    p.1.1 ⟨x.1.1, x.2⟩) ?_
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  funext ⟨b, x⟩
  by_cases hb : b ∈ B
  · exact congrFun h ⟨⟨b, hb⟩, x⟩
  · have h1 : p.1.1 ⟨b, x⟩ = none := by by_contra hne; exact hb (p.2 hne)
    have h2 : q.1.1 ⟨b, x⟩ = none := by by_contra hne; exact hb (q.2 hne)
    rw [h1, h2]
theorem Rp_inv (B : Set Y.L) (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) {p : Q Y}
    (hp : p ∈ Rp B) : au g π p ∈ Rp B := by
  intro x hx
  exact hp (a := (mv Y g π).symm x) hx
theorem Rp_cover (C : Set (Q Y)) (hC : Small.{0} C) : ∃ B : Set Y.L, Small.{0} B ∧ C ⊆ Rp B := by
  refine ⟨⋃ p : C, {b | ∃ x, (⟨b, x⟩ : K Y) ∈ p.1.dom}, ?_, ?_⟩
  · have : ∀ p : C, Small.{0} {b | ∃ x, (⟨b, x⟩ : K Y) ∈ p.1.dom} := fun p => p.1.2.1
    exact small_iUnion _
  · rintro p hp ⟨b, x⟩ hx
    exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, x, hx⟩
theorem Rp_res (B : Set Y.L) (p : Q Y) : ∃ r ∈ Rp B, p ≤ r ∧ ∀ q ≤ r, ∃ f ∈ (SS Z).G,
    (∀ c ∈ Rp B, f c = c) ∧ ∃ s ≤ q, s ≤ f p := by
  classical
  letI := Y.grp
  letI := Y.act
  refine ⟨PF.Cd.res (lv B) p, PF.Cd.dom_res _ _, PF.Cd.le_res _ _, fun q hq => ?_⟩
  obtain ⟨π, -, hπ⟩ := exists_move Y 1 (fun _ _ => ∅) (P := p.dom) (D := q.dom)
    (fun b a => by rw [mk_eq_zero]; exact aleph0_pos.trans_le (Z.om.trans (Z.lt b).le)) p.2 q.2
  let π' : ∀ b, Y.A b → Equiv.Perm (Y.T b) := fun b a => if b ∈ B then Equiv.refl _ else π b a
  have hB : ∀ x ∈ lv B, mv Y 1 π' x = x := by
    rintro ⟨b, a, ξ, η⟩ hb
    have hb' : b ∈ B := hb
    show (⟨b, (1 : Y.Gp) • a, π' b a ξ, η⟩ : K Y) = _
    simp [π', hb']
  refine ⟨au 1 π', ⟨1, π', rfl⟩, fun c hc => PF.act_fix _ hB hc, ?_⟩
  have hag := PF.act_agree (mv_pres Y 1 π') hB hq (by
    rintro ⟨b, a, ξ, η⟩ hx hb
    have hb' : b ∉ B := hb
    have := hπ b a ξ η hx (by simp)
    have h1 : mv Y 1 π' ⟨b, a, ξ, η⟩ = mv Y 1 π ⟨b, a, ξ, η⟩ := by
      show (⟨b, (1 : Y.Gp) • a, π' b a ξ, η⟩ : K Y) = ⟨b, (1 : Y.Gp) • a, π b a ξ, η⟩
      simp [π', hb']
    rwa [h1])
  exact ⟨PF.Cd.join _ q, PF.Cd.join_right hag, PF.Cd.join_left _ _⟩
end Cloud
namespace SymZF
open PF
structure Coord {K : Type 1} (I : Idl K) (S : Supp (Cd I)) where
  ι : Type 1
  B : ι → Set K
  small : ∀ i, Small.{0} (B i)
  dom_small : ∀ D ∈ I.S, Small.{0} D
  cover : ∀ C : Set K, Small.{0} C → ∃ i, C ⊆ B i
  perm : ∀ g ∈ S.G, ∃ (σ : Equiv.Perm K) (h : Pres I σ), g = act h ∧ ∀ i x, σ x ∈ B i ↔ x ∈ B i
  shift : ∀ i, ∀ P ∈ I.S, ∀ D ∈ I.S, ∃ (σ : Equiv.Perm K) (h : Pres I σ), act h ∈ S.G ∧
    (∀ x ∈ B i, σ x = x) ∧ ∀ x ∈ P, x ∉ B i → σ x ∉ D
  closed : ∀ (J : Type) (C : Set K), Small.{0} C → ∃ i, C ⊆ B i ∧
    ∀ f : J × {p : Cd I | p.dom ⊆ B i} → Set K,
      (∀ w, f w ∈ I.S) → (∀ w, ∀ x ∈ f w, x ∉ B i) → (⋃ w, f w) ∈ I.S
  alter : ∀ i, ∀ P ∈ I.S, ∀ e, ∃ e', ∀ g ∈ S.H e', ∃ (σ : Equiv.Perm K) (h : Pres I σ),
    act h ∈ S.H e ∧ (∀ c : Cd I, c.dom ⊆ B i → act h c = g c) ∧ (∀ x, σ x ∈ B i ↔ x ∈ B i) ∧
    ∀ x ∈ P, x ∉ B i → σ x ∈ P → σ x = x
variable {K : Type 1} {I : Idl K} {S : Supp (Cd I)}
theorem cd_small (B : Set K) [Small.{0} B] : Small.{0} {p : Cd I | p.dom ⊆ B} := by
  refine small_of_injective (β := B → Option Bool) (f := fun p x => p.1.1 x.1) ?_
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ B
  · exact congrFun h ⟨x, hx⟩
  · have h1 : p.1.1 x = none := by by_contra hne; exact hx (p.2 hne)
    have h2 : q.1.1 x = none := by by_contra hne; exact hx (q.2 hne)
    rw [h1, h2]
noncomputable def Coord.blk (T : Coord I S) : Blk S where
  ι := T.ι
  L i := {p | p.dom ⊆ T.B i}
  ρ i := Cd.res (T.B i)
  small i := by have := T.small i; exact cd_small _
  inv i g hg r hr := by
    obtain ⟨σ, h, rfl, hB⟩ := T.perm g hg
    intro x hx
    have h1 : σ.symm x ∈ T.B i := hr hx
    have := (hB i (σ.symm x)).2 h1
    rwa [Equiv.apply_symm_apply] at this
  cover C hC := by
    have : ∀ p : C, Small.{0} p.1.dom := fun p => T.dom_small _ p.1.dom_mem
    obtain ⟨i, hi⟩ := T.cover (⋃ p : C, p.1.dom) inferInstance
    exact ⟨i, fun p hp x hx => hi (Set.mem_iUnion.2 ⟨⟨p, hp⟩, hx⟩)⟩
  ρ_mem i q := Cd.dom_res _ _
  le_ρ i q := Cd.le_res _ _
  ρ_min i q r hr h := by
    have := Cd.res_mono (T.B i) h
    rwa [Cd.res_eq hr] at this
  homog i p q hq := by
    obtain ⟨σ, h, h1, h2, h3⟩ := T.shift i p.dom p.dom_mem q.dom q.dom_mem
    have h4 := act_agree h h2 hq h3
    exact ⟨act h, h1, fun c hc => act_fix h h2 hc, Cd.join (act h p) q, Cd.join_right h4,
      Cd.join_left _ _⟩
def out (I : Idl K) (B : Set K) : Idl K where
  S := {D | D ∈ I.S ∧ ∀ x ∈ D, x ∉ B}
  empty := ⟨I.empty, fun x hx => hx.elim⟩
  down A A' h h' := ⟨I.down _ _ h.1 h', fun x hx => h.2 x (h' hx)⟩
  union A A' h h' := ⟨I.union _ _ h.1 h'.1, fun x hx => hx.elim (h.2 x) (h'.2 x)⟩
def out.up {B : Set K} (t : Cd (out I B)) : Cd I := ⟨t.1, t.2.1⟩
theorem out.none {B : Set K} (t : Cd (out I B)) {x : K} (hx : x ∈ B) : (out.up t).1 x = none := by
  by_contra h
  exact t.2.2 x h hx
theorem out.agree {B : Set K} (t : Cd (out I B)) {r : Cd I} (hr : r.dom ⊆ B) :
    Cd.Agree r (out.up t) := by
  intro x b c hb hc
  have hx : x ∈ B := hr (show r.1 x ≠ Option.none by rw [hb]; simp)
  rw [out.none t hx] at hc
  exact absurd hc (by simp)
theorem out.le_res {B : Set K} (t : Cd (out I B)) (r : Cd I) : r ≤ Cd.res B (out.up t) := by
  intro x b hx
  obtain ⟨h1, h2⟩ := Cd.res_some.1 hx
  rw [out.none t h1] at h2
  exact absurd h2 (by simp)
noncomputable def out.dn (B : Set K) (p : Cd I) : Cd (out I B) :=
  ⟨(Cd.res Bᶜ p).1, (Cd.res Bᶜ p).2, fun _ hx => Cd.dom_res Bᶜ p hx⟩
theorem out.dn_some {B : Set K} {p : Cd I} {x : K} {b : Bool} :
    (out.dn B p).1 x = some b ↔ x ∉ B ∧ p.1 x = some b := Cd.res_some
theorem out.join_le {B : Set K} {r p : Cd I} {t : Cd (out I B)} (hr : r.dom ⊆ B)
    (h1 : r ≤ Cd.res B p) (h2 : t ≤ out.dn B p) : Cd.join r (out.up t) ≤ p := by
  intro x b hx
  by_cases hB : x ∈ B
  · exact Cd.join_left r (out.up t) x b (h1 x b (Cd.res_some.2 ⟨hB, hx⟩))
  · exact Cd.join_right (out.agree t hr) x b (h2 x b (out.dn_some.2 ⟨hB, hx⟩))
theorem Coord.dist (T : Coord I S) (J : Type) (C : Set (Cd I)) (hC : Small.{0} C) :
    ∃ i, C ⊆ T.blk.L i ∧ ∀ D : J → Cd I → Prop, (∀ j p, ∃ q ≤ p, D j q) →
      (∀ j p q, q ≤ p → D j p → D j q) →
      ∀ q, ∃ s ≤ q, ∀ j, ∀ r ∈ T.blk.L i, r ≤ T.blk.ρ i s → ∃ r' ∈ T.blk.L i, r' ≤ r ∧
        ∃ u, D j u ∧ ∀ t, t ≤ r' → t ≤ s → t ≤ u := by
  have : ∀ p : C, Small.{0} p.1.dom := fun p => T.dom_small _ p.1.dom_mem
  obtain ⟨i, hi, hcl⟩ := T.closed J (⋃ p : C, p.1.dom) inferInstance
  refine ⟨i, fun p hp x hx => hi (Set.mem_iUnion.2 ⟨⟨p, hp⟩, hx⟩), fun D hD hDm q => ?_⟩
  have := T.small i
  have hLs := cd_small (I := I) (T.B i)
  let e := equivShrink.{0} {p : Cd I | p.dom ⊆ T.B i}
  let W : Type := J × Shrink.{0} {p : Cd I | p.dom ⊆ T.B i}
  obtain ⟨_, _⟩ := exists_wellFoundedLT W
  have hU : ∀ f : W → Set K, (∀ w, f w ∈ (out I (T.B i)).S) → (⋃ w, f w) ∈ (out I (T.B i)).S := by
    intro f hf
    have h1 := hcl (fun w => f (w.1, e w.2)) (fun w => (hf _).1) (fun w => (hf _).2)
    refine ⟨I.down _ _ h1 ?_, ?_⟩
    · intro x hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨(w.1, e.symm w.2), ?_⟩
      show x ∈ f (w.1, e (e.symm w.2))
      rw [Equiv.apply_symm_apply]; exact hw
    · intro x hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      exact (hf w).2 x hw
  have key := fusion (I := out I (T.B i)) (ι := W)
    (by
      intro w p _
      classical
      have h1 := hU (fun v => if h : v ∈ Set.Iio w then (p ⟨v, h⟩).dom else ∅) (by
        intro v
        by_cases h : v ∈ Set.Iio w
        · rw [dif_pos h]; exact (p ⟨v, h⟩).2
        · rw [dif_neg h]; exact (out I (T.B i)).empty)
      refine (out I (T.B i)).down _ _ h1 ?_
      intro x hx
      obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨v.1, ?_⟩
      rw [dif_pos v.2]; exact hv)
    (fun p _ => hU _ fun v => (p v).2)
    (fun w t => ∃ r' : Cd I, r'.dom ⊆ T.B i ∧ r' ≤ (e.symm w.2).1 ∧
      D w.1 (Cd.join r' (out.up t)))
    (by
      rintro ⟨j, w⟩ t
      obtain ⟨p, h1, h2⟩ := hD j (Cd.join (e.symm w).1 (out.up t))
      have hr : (e.symm w).1.dom ⊆ T.B i := (e.symm w).2
      refine ⟨out.dn (T.B i) p, ?_, Cd.res (T.B i) p, Cd.dom_res _ _, ?_, ?_⟩
      · intro x b hx
        have hxB : x ∉ T.B i := fun hB => by
          have := out.none t hB
          rw [show (out.up t).1 x = some b from hx] at this
          exact absurd this (by simp)
        exact out.dn_some.2 ⟨hxB, h1 x b (Cd.join_right (out.agree t hr) x b hx)⟩
      · have h3 := Cd.res_mono (T.B i) h1
        rwa [Cd.res_join hr (out.le_res t _)] at h3
      · exact hDm j _ _ (out.join_le (Cd.dom_res _ _) le_rfl le_rfl) h2)
    (by
      rintro ⟨j, w⟩ t t' htt ⟨r', h1, h2, h3⟩
      refine ⟨r', h1, h2, hDm j _ _ (Cd.le_join (Cd.join_left _ _) ?_) h3⟩
      exact (Cd.join_right (out.agree t' h1)).trans htt)
    (out.dn (T.B i) q)
  obtain ⟨t, ht, hall⟩ := key
  have hs : Cd.join (Cd.res (T.B i) q) (out.up t) ≤ q := out.join_le (Cd.dom_res _ _) le_rfl ht
  refine ⟨_, hs, fun j r hr _ => ?_⟩
  obtain ⟨r', h1, h2, h3⟩ := hall (j, e ⟨r, hr⟩)
  rw [Equiv.symm_apply_apply] at h2
  exact ⟨r', h1, h2, _, h3, fun v hv hv' =>
    Cd.le_join hv (hv'.trans (Cd.join_right (out.agree t (Cd.dom_res _ _))))⟩
theorem Coord.amal (T : Coord I S) (i : T.ι) (s : Cd I) (e : S.D) :
    ∃ e', ∀ g ∈ S.H e', ∀ t ∈ T.blk.L i, t ≤ T.blk.ρ i s → t ≤ g (T.blk.ρ i s) →
      ∃ g' ∈ S.H e, (∀ c ∈ T.blk.L i, g' c = g c) ∧ ∃ v ≤ t, v ≤ s ∧ v ≤ g' s := by
  obtain ⟨e', he'⟩ := T.alter i s.dom s.dom_mem e
  refine ⟨e', fun g hg t ht h1 h2 => ?_⟩
  obtain ⟨σ, h, h3, h4, h5, h6⟩ := he' g hg
  have h2' : t ≤ act h (Cd.res (T.B i) s) := by
    rw [h4 _ (Cd.dom_res _ _)]; exact h2
  have hB : ∀ x, x ∈ T.B i ↔ σ.symm x ∈ T.B i := fun x => by
    rw [← h5 (σ.symm x), Equiv.apply_symm_apply]
  have h7 : ∀ x c, x ∈ T.B i → (act h s).1 x = some c → t.1 x = some c := fun x c hx hc =>
    h2' x c (Cd.res_some.2 ⟨(hB x).1 hx, hc⟩)
  have h8 : ∀ x b, x ∈ T.B i → s.1 x = some b → t.1 x = some b := fun x b hx hb =>
    h1 x b (Cd.res_some.2 ⟨hx, hb⟩)
  have h9 : Cd.Agree s (act h s) := by
    intro x b c hb hc
    by_cases hx : x ∈ T.B i
    · exact Option.some.inj ((h8 x b hx hb).symm.trans (h7 x c hx hc))
    · have h10 : σ.symm x ∈ s.dom := by
        show s.1 _ ≠ none
        rw [show s.1 (σ.symm x) = some c from hc]; simp
      have h11 := h6 _ h10 (fun h => hx ((hB x).2 h)) (by
        rw [Equiv.apply_symm_apply]; show s.1 x ≠ none; rw [hb]; simp)
      rw [Equiv.apply_symm_apply] at h11
      have hc' : s.1 (σ.symm x) = some c := hc
      rw [← h11, hb] at hc'
      exact Option.some.inj hc'
  have h12 : Cd.Agree t (Cd.join s (act h s)) := by
    intro x b c hb hc
    have hx : x ∈ T.B i := ht (show t.1 x ≠ none by rw [hb]; simp)
    cases hs : s.1 x with
    | some b' =>
      have h13 := Cd.join_left s (act h s) x b' hs
      rw [hc] at h13
      rw [h8 x b' hx hs] at hb
      exact (Option.some.inj hb).symm.trans (Option.some.inj h13).symm
    | none =>
      have h13 : (act h s).1 x = some c := by
        have h14 : (s.1 x).orElse (fun _ => (act h s).1 x) = some c := hc
        rwa [hs] at h14
      exact Option.some.inj (hb.symm.trans (h7 x c hx h13))
  have h13 := Cd.join_right h12
  exact ⟨act h, h3, fun c hc => h4 c hc, _, Cd.join_left _ _, h13.trans (Cd.join_left _ _),
    h13.trans (Cd.join_right h9)⟩
noncomputable def Coord.blkPow (T : Coord I S) : BlkPow S where
  toBlk := T.blk
  dist := T.dist
  amal := T.amal
theorem Coord.ev_ZF (T : Coord I S) : Ev (fun N G => ModelsZF (Vof S N G)) :=
  T.blkPow.ev_ZF
end SymZF
namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
def Grow (Y : Sys) : Prop := ∀ (κ : Cardinal.{0}) (C : Set Y.L), Small.{0} C → ∃ P : Set Y.L,
  C ⊆ P ∧ Small.{0} P ∧ ∀ b, b ∉ P → κ < #(Y.T b) ∧
    ∃ μ : Cardinal.{0}, μ < #(Y.T b) ∧ #{p : Q Y | p.dom ⊆ lv P} ≤ Cardinal.lift.{1} μ
theorem lv_small (B : Set Y.L) (hB : Small.{0} B) : Small.{0} (lv B) := by
  refine small_of_injective (β := Σ b : B, Y.A b.1 × Y.T b.1 × Y.T b.1)
    (f := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩) ?_
  intro x y h
  exact Subtype.ext (congrArg (fun z : (Σ b : B, Y.A b.1 × Y.T b.1 × Y.T b.1) =>
    (⟨z.1.1, z.2⟩ : K Y)) h)
theorem Rp_card (B : Set Y.L) (θ : Cardinal.{0}) (hθ : ℵ₀ ≤ θ) (h : #(lv B) ≤ lift.{1} θ) :
    #{p : Q Y | p.dom ⊆ lv B} ≤ lift.{1} (2 ^ θ) := by
  have h3 : #{p : Q Y | p.dom ⊆ lv B} ≤ #(lv B → Option Bool) := by
    refine mk_le_of_injective (f := fun p x => p.1.1 x.1) ?_
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ lv B
    · exact congrFun hpq ⟨x, hx⟩
    · have h1 : p.1.1 x = none := by by_contra hne; exact hx (p.2 hne)
      have h2 : q.1.1 x = none := by by_contra hne; exact hx (q.2 hne)
      rw [h1, h2]
  have h4 : #(lv B → Option Bool) = ((3 : ℕ) : Cardinal) ^ #(lv B) := by simp
  have h5 : ℵ₀ ≤ lift.{1} θ := by simpa using hθ
  calc #{p : Q Y | p.dom ⊆ lv B} ≤ ((3 : ℕ) : Cardinal) ^ #(lv B) := h3.trans h4.le
    _ ≤ ((3 : ℕ) : Cardinal) ^ lift.{1} θ := Cardinal.power_le_power_left (by simp) h
    _ = 2 ^ lift.{1} θ := Cardinal.nat_power_eq h5 (by norm_num)
    _ = lift.{1} (2 ^ θ) := by simp
include Z in
theorem un_mem {ι : Type} (hι : ∀ b, #ι < #(Y.T b)) (f : ι → Set (K Y))
    (hf : ∀ i, f i ∈ (J Y).S) : (⋃ i, f i) ∈ (J Y).S := by
  refine ⟨?_, fun b => ?_⟩
  · have : ∀ i, Small.{0} {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ f i} := fun i => (hf i).1
    refine small_subset (t := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ ⋃ i, f i})
      (s := ⋃ i, {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ f i}) ?_
    rintro b ⟨x, hx⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨w, x, hw⟩
  · have h9 : {x : Y.A b × Y.T b × Y.T b | (⟨b, x⟩ : K Y) ∈ ⋃ w, f w} =
        ⋃ w, {x | (⟨b, x⟩ : K Y) ∈ f w} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [h9]
    exact (card_iUnion_lt_iff_forall_of_isRegular (Z.reg b) (hι b)).2 fun w => (hf w).2 b
include Z in
theorem closed_aux (N : Type) (B : Set Y.L) (hB : Small.{0} B)
    (hG : ∀ b, b ∉ B → #N < #(Y.T b) ∧
      ∃ μ : Cardinal.{0}, μ < #(Y.T b) ∧ #{p : Q Y | p.dom ⊆ lv B} ≤ Cardinal.lift.{1} μ)
    (f : N × {p : Q Y | p.dom ⊆ lv B} → Set (K Y)) (hf : ∀ w, f w ∈ (J Y).S)
    (hf' : ∀ w, ∀ x ∈ f w, x ∉ lv B) : (⋃ w, f w) ∈ (J Y).S := by
  have hR : Small.{0} {p : Q Y | p.dom ⊆ lv B} := Rp_small B hB
  let e := equivShrink.{0} {p : Q Y | p.dom ⊆ lv B}
  let W : Type := N × Shrink.{0} {p : Q Y | p.dom ⊆ lv B}
  have hU : (⋃ w, f w) = ⋃ w : W, f (w.1, e.symm w.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨(w.1, e w.2), ?_⟩
      show x ∈ f (w.1, e.symm (e w.2))
      rw [Equiv.symm_apply_apply]; exact hw
    · intro hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨_, hw⟩
  refine ⟨?_, fun b => ?_⟩
  · have : ∀ w, Small.{0} {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ f w} := fun w => (hf w).1
    refine small_subset (t := {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ ⋃ i, f i})
      (s := ⋃ i, {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ f i}) ?_
    rintro b ⟨x, hx⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨w, x, hw⟩
  · by_cases hb : b ∈ B
    · have : {x : Y.A b × Y.T b × Y.T b | (⟨b, x⟩ : K Y) ∈ ⋃ w, f w} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
        exact hf' w _ hw hb
      rw [this, mk_eq_zero]
      exact aleph0_pos.trans_le (Z.om.trans (Z.lt b).le)
    · obtain ⟨h1, μ, h2, h3⟩ := hG b hb
      have h4 : #(Shrink.{0} {p : Q Y | p.dom ⊆ lv B}) ≤ μ := by
        have h5 : lift.{1} #(Shrink.{0} {p : Q Y | p.dom ⊆ lv B}) =
            lift.{0} #{p : Q Y | p.dom ⊆ lv B} := Cardinal.mk_congr_lift e.symm
        rw [← Cardinal.lift_le.{1}, h5]; simpa using h3
      have hW : #W < #(Y.T b) := by
        have h7 : #W = #N * #(Shrink.{0} {p : Q Y | p.dom ⊆ lv B}) := by simp [W]
        rw [h7]
        exact mul_lt_of_lt (Z.reg b).aleph0_le h1 (h4.trans_lt h2)
      have h9 : {x : Y.A b × Y.T b × Y.T b | (⟨b, x⟩ : K Y) ∈ ⋃ w, f w} =
          ⋃ w : W, {x | (⟨b, x⟩ : K Y) ∈ f (w.1, e.symm w.2)} := by
        rw [hU]; ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [h9]
      exact (card_iUnion_lt_iff_forall_of_isRegular (Z.reg b) hW).2 fun w => (hf _).2 b
noncomputable def coord (hG : Grow Y) : Coord (J Y) (SS Z) where
  ι := {B : Set Y.L // Small.{0} B}
  B i := lv i.1
  small i := lv_small i.1 i.2
  dom_small D hD := by
    have := lv_small _ hD.1
    refine small_subset (t := D) (s := lv {b : Y.L | ∃ x, (⟨b, x⟩ : K Y) ∈ D}) ?_
    intro x hx
    exact ⟨x.2, hx⟩
  cover C hC := ⟨(⟨Sigma.fst '' C, inferInstance⟩ : {B : Set Y.L // Small.{0} B}),
    fun x hx => ⟨x, hx, rfl⟩⟩
  perm := by
    rintro f ⟨g, π, rfl⟩
    exact ⟨mv Y g π, mv_pres Y g π, rfl, fun i x => Iff.rfl⟩
  shift := by
    classical
    letI := Y.grp
    letI := Y.act
    rintro ⟨B, hB⟩ P hP D hD
    obtain ⟨π, -, hπ⟩ := exists_move Y 1 (fun _ _ => ∅) (P := P) (D := D)
      (fun b a => by rw [mk_eq_zero]; exact aleph0_pos.trans_le (Z.om.trans (Z.lt b).le)) hP hD
    let π' : ∀ b, Y.A b → Equiv.Perm (Y.T b) := fun b a => if b ∈ B then Equiv.refl _ else π b a
    refine ⟨mv Y 1 π', mv_pres Y 1 π', ⟨1, π', rfl⟩, ?_, ?_⟩
    · rintro ⟨b, a, ξ, η⟩ hb
      have hb' : b ∈ B := hb
      show (⟨b, (1 : Y.Gp) • a, π' b a ξ, η⟩ : K Y) = _
      simp [π', hb']
    · rintro ⟨b, a, ξ, η⟩ hx hb
      have hb' : b ∉ B := hb
      have := hπ b a ξ η hx (by simp)
      have h1 : mv Y 1 π' ⟨b, a, ξ, η⟩ = mv Y 1 π ⟨b, a, ξ, η⟩ := by
        show (⟨b, (1 : Y.Gp) • a, π' b a ξ, η⟩ : K Y) = ⟨b, (1 : Y.Gp) • a, π b a ξ, η⟩
        simp [π', hb']
      rwa [h1]
  closed := by
    intro N C hC
    obtain ⟨B, h1, h2, h3⟩ := hG #N (Sigma.fst '' C) inferInstance
    exact ⟨⟨B, h2⟩, fun x hx => h1 ⟨x, hx, rfl⟩, closed_aux Z N B h2 h3⟩
  alter := by
    classical
    letI := Y.grp
    letI := Y.act
    rintro ⟨B, hB⟩ P hP e
    refine ⟨e, ?_⟩
    rintro f ⟨g, hg, π, hπ, rfl⟩
    obtain ⟨π₀, -, h0⟩ := exists_move Y g (fun _ _ => ∅) (P := P) (D := P)
      (fun b a => by rw [mk_eq_zero]; exact aleph0_pos.trans_le (Z.om.trans (Z.lt b).le)) hP hP
    let π' : ∀ b, Y.A b → Equiv.Perm (Y.T b) := fun b a =>
      if b ∈ B then π b a else if Fx Z e.1 a then Equiv.refl _ else π₀ b a
    refine ⟨mv Y g π', mv_pres Y g π', ⟨g, hg, π', ?_, rfl⟩, ?_, fun x => Iff.rfl, ?_⟩
    · intro b a ξ hC ha
      by_cases hb : b ∈ B
      · simpa [π', hb] using hπ b a ξ hC ha
      · simp [π', hb, ha]
    · intro c hc
      apply Subtype.ext
      funext ⟨b, a, ξ, η⟩
      show c.1 ⟨b, g⁻¹ • a, (π' b (g⁻¹ • a)).symm ξ, η⟩ = c.1 ⟨b, g⁻¹ • a, (π b (g⁻¹ • a)).symm ξ, η⟩
      by_cases hb : b ∈ B
      · simp [π', hb]
      · have h1 : ∀ x, c.1 ⟨b, x⟩ = none := fun x => by
          by_contra hne; exact hb (hc hne)
        rw [h1, h1]
    · rintro ⟨b, a, ξ, η⟩ hx hb hx'
      have hb' : b ∉ B := hb
      by_cases ha : Fx Z e.1 a
      · show (⟨b, g • a, π' b a ξ, η⟩ : K Y) = _
        rw [ha g hg]
        simp [π', hb', ha]
      · exfalso
        have h1 : mv Y g π' ⟨b, a, ξ, η⟩ = mv Y g π₀ ⟨b, a, ξ, η⟩ := by
          show (⟨b, g • a, π' b a ξ, η⟩ : K Y) = ⟨b, g • a, π₀ b a ξ, η⟩
          simp [π', hb', ha]
        rw [h1] at hx'
        exact h0 b a ξ η hx (by simp) hx'
theorem powSmall (hG : Grow Y) : PowSmall (SS Z) := (coord Z hG).blkPow.powSmall
theorem ev_ZF (hG : Grow Y) : Ev (fun N G => ModelsZF (Vof (SS Z) N G)) :=
  (coord Z hG).ev_ZF
end Cloud
namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
theorem fuse {X : Type} (hX : #X ≤ Z.mu) (D : X → Q Y → Prop) (hD : ∀ x p, ∃ q ≤ p, D x q)
    (hDm : ∀ x p q, q ≤ p → D x p → D x q) (p : Q Y) : ∃ q ≤ p, ∀ x, D x q := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT X
  refine PF.fusion (I := J Y) (ι := X) ?_ ?_ D hD hDm p
  · intro i f _
    exact un_mem Z (fun b => ((mk_set_le _).trans hX).trans_lt (Z.lt b)) _ fun a => (f a).dom_mem
  · intro f _
    exact un_mem Z (fun b => hX.trans_lt (Z.lt b)) _ fun a => (f a).dom_mem
end Cloud
namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
noncomputable def cd {X : Type} (x : X) : PSet.{0} :=
  (Ordinal.typein (WellOrderingRel (α := X)) x).toPSet
theorem cd_inj {X : Type} {x y : X} (h : ZFSet.mk (cd x) = ZFSet.mk (cd y)) : x = y :=
  Ordinal.typein_injective _ (Ordinal.toZFSet_injective h)
noncomputable def pt (b : Y.L) (a : Y.A b) (ξ η : Y.T b) : Q Y := by
  classical
  refine ⟨fun x => if x = ⟨b, a, ξ, η⟩ then some true else none, ?_⟩
  have h : {x : K Y | (if x = ⟨b, a, ξ, η⟩ then some true else none) ≠ none} ⊆
      {(⟨b, a, ξ, η⟩ : K Y)} := by
    intro x hx
    by_contra hne
    exact hx (if_neg hne)
  refine (J Y).down _ _ ⟨?_, fun b' => ?_⟩ h
  · have hs : ∀ c ∈ {c : Y.L | ∃ x, (⟨c, x⟩ : K Y) ∈ ({(⟨b, a, ξ, η⟩ : K Y)} : Set (K Y))}, c = b := by
      rintro c ⟨x, hx⟩
      exact congrArg Sigma.fst hx
    haveI : Subsingleton {c : Y.L | ∃ x, (⟨c, x⟩ : K Y) ∈ ({(⟨b, a, ξ, η⟩ : K Y)} : Set (K Y))} :=
      ⟨fun c c' => Subtype.ext ((hs _ c.2).trans (hs _ c'.2).symm)⟩
    exact small_subsingleton _
  · have := Y.inf b'
    refine lt_of_lt_of_le (Set.Finite.lt_aleph0 (Set.Subsingleton.finite ?_)) (aleph0_le_mk _)
    intro x hx y hy
    have := hx.trans hy.symm
    simpa using this
theorem pt_some {b : Y.L} {a : Y.A b} {ξ η : Y.T b} {x : K Y} {c : Bool} :
    (pt b a ξ η).1 x = some c ↔ x = ⟨b, a, ξ, η⟩ ∧ c = true := by
  classical
  show (if x = ⟨b, a, ξ, η⟩ then some true else none) = some c ↔ _
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]
theorem le_pt {p : Q Y} {b : Y.L} {a : Y.A b} {ξ η : Y.T b} :
    p ≤ pt b a ξ η ↔ p.1 ⟨b, a, ξ, η⟩ = some true := by
  constructor
  · intro h
    exact h _ _ (pt_some.2 ⟨rfl, rfl⟩)
  · rintro h x c hx
    obtain ⟨rfl, rfl⟩ := pt_some.1 hx
    exact h
theorem au_pt (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (b : Y.L) (a : Y.A b)
    (ξ η : Y.T b) : letI := Y.grp; letI := Y.act
    au g π (pt b a ξ η) = pt b (g • a) (π b a ξ) η := by
  letI := Y.grp
  letI := Y.act
  apply Subtype.ext
  funext x
  apply Option.ext
  intro c
  rw [pt_some]
  show (pt b a ξ η).1 ((mv Y g π).symm x) = some c ↔ _
  rw [pt_some, Equiv.symm_apply_eq]
  rfl
noncomputable def co (b : Y.L) (a : Y.A b) (ξ : Y.T b) : Name (Q Y) :=
  .mk (Y.T b) (fun η => chk (cd η)) (fun η => pt b a ξ η)
noncomputable def cl (b : Y.L) (a : Y.A b) : Name (Q Y) :=
  .mk (Y.T b) (fun ξ => co b a ξ) (fun _ => ⊤)
theorem map_co (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (b : Y.L) (a : Y.A b)
    (ξ : Y.T b) : letI := Y.grp; letI := Y.act
    (co b a ξ).map (au g π) = co b (g • a) (π b a ξ) := by
  show Name.mk _ _ _ = Name.mk _ _ _
  congr 1
  · funext η; exact map_chk _ _
  · funext η; exact au_pt g π b a ξ η
theorem SEq.reindex {Q : Type 1} [PartialOrder Q] {ι : Type} (e : Equiv.Perm ι) {σ τ : ι → Name Q}
    {p r : ι → Q} (h : ∀ i, p i = r (e i)) (h' : ∀ i, SEq (σ i) (τ (e i))) :
    SEq (Name.mk ι σ p) (Name.mk ι τ r) := by
  refine (p1_SEq_def _ _).2 ⟨fun i => ⟨e i, h i, h' i⟩, fun j => ⟨e.symm j, ?_, ?_⟩⟩
  · exact (h (e.symm j)).trans (congrArg r (e.apply_symm_apply j))
  · have := h' (e.symm j)
    rwa [show e (e.symm j) = j from e.apply_symm_apply j] at this
theorem map_cl (g : Y.Gp) (π : ∀ b, Y.A b → Equiv.Perm (Y.T b)) (b : Y.L) (a : Y.A b) :
    letI := Y.grp; letI := Y.act
    SEq ((cl b a).map (au g π)) (cl b (g • a)) := by
  letI := Y.grp
  letI := Y.act
  refine SEq.reindex (π b a) (fun _ => (au g π).map_top) fun ξ => ?_
  rw [map_co]
  exact SEq.refl _
def Cts : Prop := letI := Y.grp; letI := Y.act; ∀ (b : Y.L) (a : Y.A b), ∃ d, Fx Z d a
theorem co_HS (hc : Cts Z) (b : Y.L) (a : Y.A b) (ξ : Y.T b) : HS (SS Z) (co b a ξ) := by
  letI := Y.grp
  letI := Y.act
  obtain ⟨d, hd⟩ := hc b a
  have h1 : #({(⟨b, a, ξ⟩ : Pt Y)} : Set (Pt Y)) ≤ lift.{1} Z.mu := by
    rw [mk_singleton]
    exact one_le_aleph0.trans (by simpa using Z.om)
  refine HS.intro (S := SS Z) (⟨d, ⟨{⟨b, a, ξ⟩}, h1⟩⟩ : Z.DA × _) ?_ fun η => HS.chk _ _
  rintro f ⟨g, hg, π, hπ, rfl⟩ (η : Y.T b)
  refine ⟨η, ?_, ?_⟩
  · show au g π (pt b a ξ η) = pt b a ξ η
    rw [au_pt, hd g hg, hπ b a ξ rfl hd]
  · show SEq ((chk (cd η)).map _) (chk (cd η))
    rw [map_chk]; exact SEq.refl _
theorem cl_HS (hc : Cts Z) (b : Y.L) (a : Y.A b) : HS (SS Z) (cl b a) := by
  letI := Y.grp
  letI := Y.act
  obtain ⟨d, hd⟩ := hc b a
  refine HS.intro (S := SS Z) (⟨d, ⟨∅, by rw [mk_eq_zero]; exact bot_le⟩⟩ : Z.DA × _) ?_
    fun ξ => co_HS Z hc b a ξ
  rintro f ⟨g, hg, π, hπ, rfl⟩ (ξ : Y.T b)
  refine ⟨(π b a ξ : Y.T b), (au g π).map_top, ?_⟩
  show SEq ((co b a ξ).map (au g π)) (co b a (π b a ξ))
  rw [map_co, hd g hg]; exact SEq.refl _
theorem chk_feq {Q : Type 1} [PartialOrder Q] [OrderTop Q] (s : PSet.{0}) : ∀ (s' : PSet.{0}) (q : Q),
    FEq (chk s) (chk s') q → s.Equiv s' := by
  induction s with
  | mk α A ih =>
    rintro ⟨β, B⟩ q ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨q', -, b, -, h⟩ := h1 a q le_rfl le_top
      exact ⟨b, ih a _ _ h⟩
    · obtain ⟨q', -, a, -, h⟩ := h2 b q le_rfl le_top
      exact ⟨a, ih a _ _ h⟩
theorem free_coord (p : Q Y) (b : Y.L) (F : Finset (Y.A b × Y.T b)) :
    ∃ η : Y.T b, ∀ x ∈ F, p.1 ⟨b, x.1, x.2, η⟩ = none := by
  classical
  have := Y.inf b
  let E : Set (Y.T b) := {η | ∃ x ∈ F, p.1 ⟨b, x.1, x.2, η⟩ ≠ none}
  have hE : #E < #(Y.T b) := by
    refine lt_of_le_of_lt ?_ (p.2.2 b)
    refine mk_le_of_injective (f := fun η : E => ⟨(η.2.choose.1, η.2.choose.2, η.1),
      η.2.choose_spec.2⟩) ?_
    intro η η' h
    have := congrArg (fun z => z.1.2.2) h
    exact Subtype.ext this
  obtain ⟨η, hη⟩ : ∃ η, η ∉ E := by
    by_contra hne
    push_neg at hne
    have : E = Set.univ := Set.eq_univ_of_forall hne
    rw [this, mk_univ] at hE
    exact lt_irrefl _ hE
  exact ⟨η, fun x hx => by by_contra hne; exact hη ⟨x, hx, hne⟩⟩
theorem sing_mem (x : K Y) : ({x} : Set (K Y)) ∈ (J Y).S := by
  refine (J Y).down _ _ (pt x.1 x.2.1 x.2.2.1 x.2.2.2).2 ?_
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]
  show (pt x.1 x.2.1 x.2.2.1 x.2.2.2).1 x ≠ none
  rw [(pt_some (c := true)).2 ⟨rfl, rfl⟩]; simp
theorem extend (p : Q Y) (x : K Y) (c : Bool) (h : p.1 x = none) :
    ∃ q ≤ p, q.1 x = some c ∧ ∀ y, y ≠ x → q.1 y = p.1 y := by
  classical
  refine ⟨⟨fun y => if y = x then some c else p.1 y, ?_⟩, ?_, if_pos rfl, fun y hy => if_neg hy⟩
  · refine (J Y).down _ _ ((J Y).union _ _ p.2 (sing_mem x)) ?_
    intro y hy
    by_cases hyx : y = x
    · exact Or.inr hyx
    · refine Or.inl ?_
      have h1 : (if y = x then some c else p.1 y) ≠ none := hy
      rwa [if_neg hyx] at h1
  · intro y d hy
    show (if y = x then some c else p.1 y) = some d
    rw [if_neg, hy]
    rintro rfl
    rw [h] at hy; cases hy
theorem co_ne {b : Y.L} {a a' : Y.A b} {ξ ξ' : Y.T b} (h : (a, ξ) ≠ (a', ξ')) (p : Q Y) :
    ¬ FEq (co b a ξ) (co b a' ξ') p := by
  classical
  intro hf
  obtain ⟨η, hη⟩ := free_coord p b {(a, ξ), (a', ξ')}
  obtain ⟨q, hq, h1, h2⟩ := extend p ⟨b, a, ξ, η⟩ true (hη (a, ξ) (by simp))
  have hne : (⟨b, a', ξ', η⟩ : K Y) ≠ ⟨b, a, ξ, η⟩ := by
    intro he
    apply h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at he
    rw [he.1, he.2.1]
  obtain ⟨q', hq', h3, h4⟩ := extend q ⟨b, a', ξ', η⟩ false
    (by rw [h2 _ hne]; exact hη (a', ξ') (by simp))
  have h5 : q' ≤ pt b a ξ η := le_pt.2 (hq' _ _ h1)
  obtain ⟨q2, hq2, j, hj, he⟩ := hf.1 η q' (hq'.trans hq) h5
  have h6 : η = j := cd_inj (Quotient.sound (chk_feq _ _ _ he))
  subst h6
  have h7 := le_pt.1 hj
  rw [hq2 _ _ h3] at h7
  cases h7
end Cloud
namespace SymZF
section sym
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
theorem Ev.skv {m : ℕ} (R : Q → List (Name Q) → (Fin m → Name Q) → Prop)
    (hR : ∀ l y p q, q ≤ p → R p l y → R q l y) :
    Ev (fun N G => ∀ p ∈ G, ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → (∃ y, R p l y) →
      ∃ q ∈ G, q ≤ p ∧ ∃ y : Fin m → Name Q, (∀ i, y i ∈ N) ∧ R q l y) := by
  have h1 := Ev.skg (Q := Q) (fun q l z => ∃ y : Fin m → Name Q, R q l y ∧
    z = .mk (ULift.{0} (Fin m)) (fun i => y i.down) (fun _ => ⊤))
    (fun l z p q h ⟨y, h1, h2⟩ => ⟨y, hR _ _ _ _ h h1, h2⟩)
  have h2 := Ev.all fun k : Fin m => Ev.sk (Q := Q) (fun l z => ∃ y : Fin m → Name Q,
    l = [.mk (ULift.{0} (Fin m)) (fun i => y i.down) (fun _ => ⊤)] ∧ z = y k)
  refine (h1.and h2).mono ?_
  rintro N G ⟨h1, h2⟩ p hp l hl ⟨y, hy⟩
  obtain ⟨q, hq, hqp, z, hz, y, h3, rfl⟩ := h1 p hp l hl ⟨_, y, hy, rfl⟩
  refine ⟨q, hq, hqp, y, fun k => ?_, h3⟩
  obtain ⟨z', hz', y', h4, rfl⟩ := h2 k [_] (by simpa using hz) ⟨_, y, rfl, rfl⟩
  have h5 := (List.cons.inj h4).1
  injection h5 with _ h6 _
  have h7 : y k = y' k := congrFun h6 (ULift.up k)
  rw [h7]; exact hz'
theorem ev_sym (S : Supp Q) {n : ℕ} (ψ : Formula n) (R : List (Name Q) → (Q ≃o Q) → Prop) :
    Ev (fun N G => ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N ∧ HS S (ρ i)) →
      ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) →
      Sat (Vof S N G) ψ (fun i => val N G (ρ i)) →
      (∀ q : Q, ∃ h ∈ S.G, R l h ∧ ∃ s ≤ q, s ≤ h q) →
      ∃ h ∈ S.G, R l h ∧ ∃ ρ' : Fin n → Name Q, (∀ i, ρ' i ∈ N ∧ HS S (ρ' i)) ∧
        (∀ i, ρ' i = (ρ i).map h) ∧ Sat (Vof S N G) ψ (fun i => val N G (ρ' i))) := by
  have h1 := Ev.dc (Q := Q) (fun L q => ∃ (ρ : Fin n → Name Q) (l : List (Name Q)),
    L = List.ofFn ρ ++ l ∧ ∃ h ∈ S.G, R l h ∧
      Forces {τ | HS S τ} ψ (fun i => (ρ i).map h) q)
  have h2 := Ev.skv (Q := Q) (m := n) (fun q L ρ' => ∃ (ρ : Fin n → Name Q) (l : List (Name Q)),
    L = List.ofFn ρ ++ l ∧ ∃ h ∈ S.G, R l h ∧ (∀ i, ρ' i = (ρ i).map h) ∧
      Forces {τ | HS S τ} ψ ρ' q) (by
    rintro L ρ' p q hq ⟨ρ, l, h1, h, h2, h3, h4, h5⟩
    exact ⟨ρ, l, h1, h, h2, h3, h4, h5.mono hq⟩)
  have hinj : ∀ (ρ ρ' : Fin n → Name Q) (l l' : List (Name Q)),
      List.ofFn ρ ++ l = List.ofFn ρ' ++ l' → ρ = ρ' ∧ l = l' := by
    intro ρ ρ' l l' h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨List.ofFn_injective h1, h2⟩
  refine (Ev.filt.and ((ev_sat S).and (h1.and h2))).mono ?_
  rintro N G ⟨hG, hs, h1, h2⟩ ρ hρ l hl hsat hd
  obtain ⟨p, hp, hf⟩ := (hs n ψ ρ hρ).1 hsat
  have hL : ∀ x ∈ List.ofFn ρ ++ l, x ∈ N := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact (hρ i).1
    · exact hl x hx
  have h3 : ∃ q ∈ G, ∃ h ∈ S.G, R l h ∧ Forces {τ | HS S τ} ψ (fun i => (ρ i).map h) q := by
    obtain ⟨q, hq, h3 | h3⟩ := h1 _ hL
    · obtain ⟨ρ', l', h4, h, h5, h6, h7⟩ := h3
      obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ h4
      exact ⟨q, hq, h, h5, h6, h7⟩
    · obtain ⟨r, hr, hrp, hrq⟩ := hG.dir p hp q hq
      obtain ⟨h, h4, h5, s, hsr, hsh⟩ := hd r
      refine (h3 s (hsr.trans hrq) ⟨ρ, l, rfl, h, h4, h5, ?_⟩).elim
      exact (p2_forces_map h4 (hf.mono hrp) (fun i => SEq.refl _)).mono hsh
  obtain ⟨q, hq, h, h4, h5, h6⟩ := h3
  obtain ⟨q', hq', -, ρ', h7, ρ1, l1, h8, h', h9, h10, h11, h12⟩ :=
    h2 q hq _ hL ⟨_, ρ, l, rfl, h, h4, h5, fun _ => rfl, h6⟩
  obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ h8
  have h13 : ∀ i, ρ' i ∈ N ∧ HS S (ρ' i) := fun i => ⟨h7 i, by rw [h11 i]; exact (hρ i).2.map h9⟩
  exact ⟨h', h9, h10, ρ', h13, h11, (hs n ψ ρ' h13).2 ⟨q', hq', h12⟩⟩
end sym
namespace Formula
def neg {n} (φ : Formula n) : Formula n := .imp φ .bot
def conj {n} (φ ψ : Formula n) : Formula n := neg (.imp φ (neg ψ))
def disj {n} (φ ψ : Formula n) : Formula n := .imp (neg φ) ψ
def iff {n} (φ ψ : Formula n) : Formula n := conj (.imp φ ψ) (.imp ψ φ)
def ex {n} (φ : Formula (n+1)) : Formula n := neg (.all (neg φ))
def upair {n} (z x y : Fin n) : Formula n :=
  .all (iff (.mem (Fin.last n) z.castSucc) (disj (.eq (Fin.last n) x.castSucc)
    (.eq (Fin.last n) y.castSucc)))
def rel {n} (r x y : Fin n) : Formula n :=
  ex (ex (ex (conj (upair (Fin.last n).castSucc.castSucc x.castSucc.castSucc.castSucc
      x.castSucc.castSucc.castSucc)
    (conj (upair (Fin.last (n+1)).castSucc x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc)
      (conj (upair (Fin.last (n+2)) (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc)
        (.mem (Fin.last (n+2)) r.castSucc.castSucc.castSucc))))))
end Formula
section sat
variable {V : Set ZFSet.{0}} {n : ℕ} {ρ : Fin n → ZFSet.{0}}
open Formula
theorem sat_mem (i j : Fin n) : Sat V (.mem i j) ρ ↔ ρ i ∈ ρ j := Iff.rfl
theorem sat_eq (i j : Fin n) : Sat V (.eq i j) ρ ↔ ρ i = ρ j := Iff.rfl
theorem sat_imp (φ ψ : Formula n) : Sat V (.imp φ ψ) ρ ↔ (Sat V φ ρ → Sat V ψ ρ) := Iff.rfl
theorem sat_all (φ : Formula (n+1)) : Sat V (.all φ) ρ ↔ ∀ x ∈ V, Sat V φ (Fin.snoc ρ x) := Iff.rfl
theorem sat_neg (φ : Formula n) : Sat V (neg φ) ρ ↔ ¬ Sat V φ ρ := Iff.rfl
theorem sat_conj (φ ψ : Formula n) : Sat V (conj φ ψ) ρ ↔ Sat V φ ρ ∧ Sat V ψ ρ := by
  show ¬ (_ → ¬ _) ↔ _
  tauto
theorem sat_disj (φ ψ : Formula n) : Sat V (disj φ ψ) ρ ↔ Sat V φ ρ ∨ Sat V ψ ρ := by
  show (¬ _ → _) ↔ _
  tauto
theorem sat_iff (φ ψ : Formula n) : Sat V (Formula.iff φ ψ) ρ ↔ (Sat V φ ρ ↔ Sat V ψ ρ) := by
  rw [Formula.iff, sat_conj, sat_imp, sat_imp]; tauto
theorem sat_ex (φ : Formula (n+1)) : Sat V (ex φ) ρ ↔ ∃ x ∈ V, Sat V φ (Fin.snoc ρ x) := by
  show ¬ (∀ x ∈ V, ¬ _) ↔ _
  push_neg; rfl
theorem sat_upair (hV : IsTransitiveModel V) (hρ : ∀ i, ρ i ∈ V) (z x y : Fin n) :
    Sat V (upair z x y) ρ ↔ ρ z = {ρ x, ρ y} := by
  rw [upair, sat_all]
  simp only [sat_iff, sat_disj, sat_mem, sat_eq, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    ext t
    rw [ZFSet.mem_pair]
    constructor
    · intro ht; exact (h t (hV (hρ z) ht)).1 ht
    · intro ht
      refine (h t ?_).2 ht
      rcases ht with rfl | rfl
      · exact hρ x
      · exact hρ y
  · intro h t _
    rw [h, ZFSet.mem_pair]
theorem snoc_mem (hρ : ∀ i, ρ i ∈ V) {x : ZFSet.{0}} (hx : x ∈ V) :
    ∀ i, (Fin.snoc ρ x : Fin (n+1) → ZFSet.{0}) i ∈ V := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; exact hx
  · rw [Fin.snoc_castSucc]; exact hρ i
theorem sat_rel (hV : IsTransitiveModel V) (hρ : ∀ i, ρ i ∈ V) (r x y : Fin n) :
    Sat V (rel r x y) ρ ↔ ZFSet.pair (ρ x) (ρ y) ∈ ρ r := by
  simp only [rel, sat_ex, sat_conj]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩
    have hv := snoc_mem (snoc_mem (snoc_mem hρ ha) hb) hc
    rw [sat_upair hV hv] at h1 h2 h3
    simp only [sat_mem, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2 h3 h4
    rw [h3, h1, h2, ZFSet.pair_eq_singleton] at h4
    exact h4
  · intro h
    have h1 : ZFSet.pair (ρ x) (ρ y) ∈ V := hV (hρ r) h
    have h2 : ({ρ x} : ZFSet.{0}) ∈ V := hV h1 (ZFSet.mem_pair.2 (Or.inl rfl))
    have h3 : ({ρ x, ρ y} : ZFSet.{0}) ∈ V := hV h1 (ZFSet.mem_pair.2 (Or.inr rfl))
    have hv := snoc_mem (snoc_mem (snoc_mem hρ h2) h3) h1
    refine ⟨_, h2, _, h3, _, h1, ?_, ?_, ?_, ?_⟩
    · rw [sat_upair hV hv]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, ZFSet.pair_eq_singleton]
    · rw [sat_upair hV hv]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · rw [sat_upair hV hv]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    · simp only [sat_mem, Fin.snoc_last, Fin.snoc_castSucc]
      exact h
end sat
end SymZF
namespace Gate
def ZInj (f x y : ZFSet.{0}) : Prop :=
  (∀ z ∈ f, ∃ u ∈ x, ∃ v ∈ y, z = ZFSet.pair u v) ∧
  (∀ u ∈ x, ∃ v, ZFSet.pair u v ∈ f) ∧
  (∀ u v v', ZFSet.pair u v ∈ f → ZFSet.pair u v' ∈ f → v = v') ∧
  ∀ u u' v, ZFSet.pair u v ∈ f → ZFSet.pair u' v ∈ f → u = u'
def Le (V : Set ZFSet.{0}) (x y : ZFSet.{0}) : Prop := ∃ f ∈ V, ZInj f x y
def IsWO (V : Set ZFSet.{0}) (r x : ZFSet.{0}) : Prop :=
  (∀ u ∈ x, ZFSet.pair u u ∉ r) ∧
    (∀ u ∈ x, ∀ v ∈ x, ∀ w ∈ x, ZFSet.pair u v ∈ r → ZFSet.pair v w ∈ r → ZFSet.pair u w ∈ r) ∧
    (∀ u ∈ x, ∀ v ∈ x, ZFSet.pair u v ∈ r ∨ u = v ∨ ZFSet.pair v u ∈ r) ∧
    ∀ s ∈ V, s ⊆ x → (∃ u, u ∈ s) → ∃ m ∈ s, ∀ u ∈ s, m = u ∨ ZFSet.pair m u ∈ r
end Gate
namespace SymZF
open Gate Formula
def minF : Formula 6 :=
  conj (.mem 4 1) (conj (rel 0 4 5) (conj (neg (.mem 5 3)) (.all (.all (.imp (.mem 6 1)
    (.imp (rel 0 6 7) (.imp (neg (.mem 7 3)) (disj (.eq 4 6) (rel 2 4 6)))))))))
theorem sat_minF {V : Set ZFSet.{0}} (hV : IsTransitiveModel V) {ρ : Fin 6 → ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ V) : Sat V minF ρ ↔ ρ 4 ∈ ρ 1 ∧ ZFSet.pair (ρ 4) (ρ 5) ∈ ρ 0 ∧ ρ 5 ∉ ρ 3 ∧
      ∀ x ∈ V, ∀ v ∈ V, x ∈ ρ 1 → ZFSet.pair x v ∈ ρ 0 → v ∉ ρ 3 →
        (ρ 4 = x ∨ ZFSet.pair (ρ 4) x ∈ ρ 2) := by
  rw [minF, sat_conj, sat_conj, sat_conj]
  refine and_congr Iff.rfl (and_congr (sat_rel hV hρ 0 4 5) (and_congr Iff.rfl ?_))
  refine forall₂_congr fun x hx => forall₂_congr fun v hv => ?_
  have h := snoc_mem (snoc_mem hρ hx) hv
  rw [sat_imp, sat_imp, sat_imp, sat_disj]
  exact imp_congr Iff.rfl (imp_congr (sat_rel hV h 0 6 7) (imp_congr Iff.rfl
    (or_congr Iff.rfl (sat_rel hV h 2 4 6))))
theorem sep_out {V : Set ZFSet.{0}} (hV : IsTransitiveModel V) (hZ : ModelsZF V)
    {f w d : ZFSet.{0}} (hf : f ∈ V) (hw : w ∈ V) (hd : d ∈ V) :
    ∃ s ∈ V, ∀ x, x ∈ s ↔ x ∈ w ∧ ∃ v ∈ V, ZFSet.pair x v ∈ f ∧ v ∉ d := by
  have hρ : ∀ i, (![f, d] : Fin 2 → ZFSet.{0}) i ∈ V := by
    intro i; fin_cases i
    · exact hf
    · exact hd
  obtain ⟨s, hs, h⟩ := hZ.2.2.2.2.2.2.2.1 2 (ex (conj (rel 0 2 3) (neg (.mem 3 1)))) _ hρ w hw
  refine ⟨s, hs, fun x => ?_⟩
  have key : ∀ x ∈ V, (Sat V (ex (conj (rel 0 2 3) (neg (.mem 3 1))))
      (Fin.snoc (![f, d] : Fin 2 → ZFSet.{0}) x) ↔ ∃ v ∈ V, ZFSet.pair x v ∈ f ∧ v ∉ d) := by
    intro x hx
    rw [sat_ex]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [sat_conj]
    exact and_congr (sat_rel hV (snoc_mem (snoc_mem hρ hx) hv) 0 2 3) Iff.rfl
  constructor
  · intro hx
    have hxV := hV hs hx
    have := (h x hxV).1 hx
    exact ⟨this.1, (key x hxV).1 this.2⟩
  · rintro ⟨hx, h1⟩
    have hxV := hV hw hx
    exact (h x hxV).2 ⟨hx, (key x hxV).2 h1⟩
end SymZF
namespace SymZF
open Gate
section fam
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
def Gr (D J : Name Q) (I : Type) (x y : I → Name Q) : Prop :=
  D = .mk I x (fun _ => ⊤) ∧ J = .mk I (fun i => pr (x i) (y i)) (fun _ => ⊤)
theorem ev_graph' : Ev (fun N G => ∀ D T J : Name Q, D ∈ N → T ∈ N → J ∈ N →
    (∃ s ∈ G, ∃ (I : Type) (x y : I → Name Q), Gr D J I x y ∧ (∀ i, FMem (y i) T s) ∧
      (∀ i j q, FEq (x i) (x j) q → i = j) ∧ (∀ i j, ∀ q ≤ s, FEq (y i) (y j) q → i = j)) →
    ZInj (val N G J) (val N G D) (val N G T)) := by
  have h1 := Ev.sk (Q := Q) (fun l z => ∃ (D J : Name Q) (I : Type) (x y : I → Name Q) (i : I),
    Gr D J I x y ∧ l = [D, J, x i] ∧ z = y i)
  have h2 := Ev.sk (Q := Q) (fun l z => ∃ (D J : Name Q) (I : Type) (x y : I → Name Q) (i : I),
    Gr D J I x y ∧ l = [D, J, pr (x i) (y i)] ∧ z = x i)
  have h3 := Ev.sk (Q := Q) (fun l z => ∃ (D J : Name Q) (I : Type) (x y : I → Name Q) (i : I),
    Gr D J I x y ∧ (∀ i j q, FEq (x i) (x j) q → i = j) ∧ l = [D, J, x i, pr (x i) (y i)] ∧ z = y i)
  have h4 := Ev.op (Q := Q) (fun l => pr (l.getD 0 (.mk Empty (fun e => e.elim) (fun e => e.elim)))
    (l.getD 1 (.mk Empty (fun e => e.elim) (fun e => e.elim))))
  refine (Ev.filt.and (ev_eq.and (ev_mem.and (ev_val_pr.and (h1.and (h2.and (h3.and h4))))))).mono ?_
  rintro N G ⟨hG, hE, hM, hP, h1, h2, h3, h4⟩ D T J hD hT hJ ⟨s, hs, I, x, y, hgr, hyT, hx, hy⟩
  have top := hG.top
  have eqx : ∀ {I' : Type} {x' y' : I' → Name Q}, Gr D J I' x' y' → ∀ i' : I', ∃ i : I,
      x' i' = x i ∧ pr (x' i') (y' i') = pr (x i) (y i) := by
    rintro I' x' y' ⟨e1, e2⟩ i'
    obtain ⟨e3, e4⟩ := hgr
    rw [e3] at e1; rw [e4] at e2
    injection e1 with e5 e6 _
    subst e5
    injection e2 with _ e7 _
    exact ⟨i', (congrFun (eq_of_heq e6) i').symm, (congrFun e7 i').symm⟩
  have prinj : ∀ {a b c d : Name Q}, pr a b = pr c d → b = d := by
    intro a b c d h
    unfold pr upr at h
    injection h with _ h1 _
    have h2 := congrFun h1 false
    simp only [cond_false] at h2
    injection h2 with _ h3 _
    have h4 := congrFun h3 false
    simpa using h4
  have yN : ∀ i, x i ∈ N → y i ∈ N ∧ pr (x i) (y i) ∈ N := by
    intro i hi
    obtain ⟨z, hz, D', J', I', x', y', i', g1, g2, rfl⟩ := h1 [D, J, x i] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hD, hJ, hi⟩) ⟨y i, D, J, I, x, y, i, hgr, rfl, rfl⟩
    simp only [List.cons.injEq, and_true] at g2
    obtain ⟨rfl, rfl, g3⟩ := g2
    obtain ⟨i2, g4, g5⟩ := eqx g1 i'
    have g6 : i = i2 := hx _ _ ⊤ (by rw [g3, g4]; exact FEq.refl _ _)
    subst g6
    have g7 : y' i' = y i := prinj g5
    rw [g7] at hz
    refine ⟨hz, h4 [x i, y i] ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hi, hz⟩
  have xN : ∀ i, pr (x i) (y i) ∈ N → x i ∈ N ∧ y i ∈ N := by
    intro i hi
    obtain ⟨z, hz, D', J', I', x', y', i', g1, g2, rfl⟩ := h2 [D, J, pr (x i) (y i)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hD, hJ, hi⟩) ⟨x i, D, J, I, x, y, i, hgr, rfl, rfl⟩
    simp only [List.cons.injEq, and_true] at g2
    obtain ⟨rfl, rfl, g3⟩ := g2
    obtain ⟨i2, g4, g5⟩ := eqx g1 i'
    have g6 : i = i2 := hy _ _ s le_rfl (by rw [prinj (g3.trans g5)]; exact FEq.refl _ _)
    subst g6
    rw [g4] at hz
    exact ⟨hz, (yN i hz).1⟩
  have memJ : ∀ z, z ∈ val N G J ↔ ∃ i, x i ∈ N ∧ y i ∈ N ∧
      z = ZFSet.pair (val N G (x i)) (val N G (y i)) := by
    intro z
    rw [hgr.2, val_mem]
    constructor
    · rintro ⟨i, _, h5, rfl⟩
      obtain ⟨h6, h7⟩ := xN i h5
      exact ⟨i, h6, h7, hP _ h6 _ h7⟩
    · rintro ⟨i, h5, h6, rfl⟩
      exact ⟨i, top, (yN i h5).2, (hP _ h5 _ h6).symm⟩
  have memD : ∀ z, z ∈ val N G D ↔ ∃ i, x i ∈ N ∧ z = val N G (x i) := by
    intro z
    rw [hgr.1, val_mem]
    exact ⟨fun ⟨i, _, h5, h6⟩ => ⟨i, h5, h6⟩, fun ⟨i, h5, h6⟩ => ⟨i, top, h5, h6⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, h5, h6, rfl⟩ := (memJ z).1 hz
    exact ⟨_, (memD _).2 ⟨i, h5, rfl⟩, _, (hM _ h6 _ hT).2 ⟨s, hs, hyT i⟩, rfl⟩
  · intro u hu
    obtain ⟨i, h5, rfl⟩ := (memD u).1 hu
    exact ⟨_, (memJ _).2 ⟨i, h5, (yN i h5).1, rfl⟩⟩
  · intro u v v' h5 h6
    obtain ⟨i, h7, h8, h9⟩ := (memJ _).1 h5
    obtain ⟨j, h10, h11, h12⟩ := (memJ _).1 h6
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h9
    obtain ⟨h13, rfl⟩ := ZFSet.pair_injective h12
    obtain ⟨p, _, h14⟩ := (hE _ h7 _ h10).1 h13
    rw [hx _ _ _ h14]
  · intro u u' v h5 h6
    obtain ⟨i, h7, h8, h9⟩ := (memJ _).1 h5
    obtain ⟨j, h10, h11, h12⟩ := (memJ _).1 h6
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h9
    obtain ⟨rfl, h13⟩ := ZFSet.pair_injective h12
    obtain ⟨p, hp, h14⟩ := (hE _ h8 _ h11).1 h13
    obtain ⟨u, _, hu, hu'⟩ := hG.dir p hp s hs
    rw [hy _ _ u hu' (h14.mono hu)]
theorem ev_graph : Ev (fun N G => ∀ D T J : Name Q, D ∈ N → T ∈ N → J ∈ N →
    (∃ (I : Type) (x y : I → Name Q), Gr D J I x y ∧ (∀ i q, FMem (y i) T q) ∧
      (∀ i j q, FEq (x i) (x j) q → i = j) ∧ (∀ i j q, FEq (y i) (y j) q → i = j)) →
    ZInj (val N G J) (val N G D) (val N G T)) := by
  refine (Ev.filt.and ev_graph').mono ?_
  rintro N G ⟨hf,hx⟩ D T J hD hT hJ ⟨I, x, y, hgr, hm, ha, hb⟩
  apply hx D T J hD hT hJ
  exact ⟨⊤, hf.top, I, x, y, hgr, fun i => hm i _, ha, fun i j q _ => hb i j q⟩
end fam
end SymZF
namespace Alg
abbrev V (F : Type) [Field F] : Type := (ℕ × Bool) →₀ F
variable {F : Type} [Field F]
def sgn (b : Bool) : F := if b then -1 else 1
noncomputable def om : V F →ₗ[F] V F →ₗ[F] F :=
  Finsupp.lsum F fun i : ℕ × Bool =>
    LinearMap.toSpanSingleton F (V F →ₗ[F] F) ((sgn i.2 : F) • Finsupp.lapply (i.1, !i.2))
theorem om_single (i : ℕ × Bool) (a : F) (y : V F) :
    om (Finsupp.single i a) y = a * (sgn i.2 * y (i.1, !i.2)) := by
  simp [om]
theorem om_skew (x y : V F) : om x y = - om y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]; ring
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]; ring
    | single j b =>
      rw [om_single, om_single]
      obtain ⟨i, u⟩ := i
      obtain ⟨j, v⟩ := j
      by_cases h : i = j
      · subst h
        cases u <;> cases v <;> simp [sgn] <;> ring
      · have h' : ¬ j = i := fun e => h e.symm
        simp [h, h']
theorem om_self [CharZero F] (x : V F) : om x x = 0 := by
  have := om_skew x x
  exact self_eq_neg.mp this
def P (n : ℕ) : Submodule F (V F) where
  carrier := {v | ∀ i : ℕ × Bool, n ≤ i.1 → v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]
def W (n : ℕ) : Submodule F (V F) where
  carrier := {v | ∀ i : ℕ × Bool, i.1 < n → v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]
theorem mem_P {n : ℕ} {v : V F} : v ∈ P n ↔ ∀ i : ℕ × Bool, n ≤ i.1 → v i = 0 := Iff.rfl
theorem mem_W {n : ℕ} {v : V F} : v ∈ W n ↔ ∀ i : ℕ × Bool, i.1 < n → v i = 0 := Iff.rfl
theorem W_anti {m n : ℕ} (h : m ≤ n) : (W n : Submodule F (V F)) ≤ W m :=
  fun _ hv i hi => hv i (lt_of_lt_of_le hi h)
theorem P_mono {m n : ℕ} (h : m ≤ n) : (P m : Submodule F (V F)) ≤ P n :=
  fun _ hv i hi => hv i (le_trans h hi)
theorem mem_W_zero (v : V F) : v ∈ W 0 := fun i hi => absurd hi (Nat.not_lt_zero _)
theorem exists_P (v : V F) : ∃ n, v ∈ P n := by
  refine ⟨v.support.sup (fun i => i.1 + 1), fun i _ => ?_⟩
  by_contra h
  have := Finset.le_sup (f := fun i : ℕ × Bool => i.1 + 1) (Finsupp.mem_support_iff.mpr h)
  omega
noncomputable def lo (n : ℕ) (v : V F) : V F := v.filter (fun i => i.1 < n)
noncomputable def hi (n : ℕ) (v : V F) : V F := v.filter (fun i => ¬ i.1 < n)
theorem lo_add_hi (n : ℕ) (v : V F) : lo n v + hi n v = v := Finsupp.filter_add_filter_not v _
theorem lo_mem (n : ℕ) (v : V F) : lo n v ∈ P n := by
  intro i h
  exact Finsupp.filter_apply_neg _ _ (by omega)
theorem hi_mem (n : ℕ) (v : V F) : hi n v ∈ W n := by
  intro i h
  exact Finsupp.filter_apply_neg _ _ (by simpa using h)
theorem lo_mem_W {k n : ℕ} {v : V F} (h : v ∈ W k) : lo n v ∈ W k := by
  intro i hi
  by_cases h' : i.1 < n
  · exact (Finsupp.filter_apply_pos (fun i : ℕ × Bool => i.1 < n) v h').trans (h i hi)
  · exact Finsupp.filter_apply_neg _ _ h'
theorem om_PW {n : ℕ} {x y : V F} (hx : x ∈ P n) (hy : y ∈ W n) : om x y = 0 := by
  have : om x y = x.sum fun i a => a * (sgn i.2 * y (i.1, !i.2)) := by
    simp only [om, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [this]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i.1 < n
  · simp [hy (i.1, !i.2) h]
  · simp [hx i (by omega)]
theorem om_WP {n : ℕ} {x y : V F} (hx : x ∈ W n) (hy : y ∈ P n) : om x y = 0 := by
  rw [om_skew, om_PW hy hx, neg_zero]
theorem exists_om_ne {n : ℕ} {w : V F} (hw : w ∈ W n) (h : w ≠ 0) : ∃ q ∈ W n, om w q ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
  have hi' : w i ≠ 0 := by simpa using hi
  have hn : n ≤ i.1 := by
    by_contra h'
    exact hi' (hw i (by omega))
  refine ⟨Finsupp.single (i.1, !i.2) 1, ?_, ?_⟩
  · intro j hj
    refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    simp at hj
    omega
  · rw [om_skew, om_single]
    obtain ⟨i, b⟩ := i
    cases b <;> simpa [sgn] using hi'
variable [CharZero F]
noncomputable def tv (p : V F) (t : F) : V F ≃ₗ[F] V F where
  toFun x := x + (t * om x p) • p
  invFun x := x - (t * om x p) • p
  map_add' x y := by simp only [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2; ring
  left_inv x := by simp [om_self]
  right_inv x := by simp [om_self]
theorem tv_apply (p : V F) (t : F) (x : V F) : tv p t x = x + (t * om x p) • p := rfl
noncomputable def Sp (F : Type) [Field F] [CharZero F] : Subgroup (V F ≃ₗ[F] V F) :=
  Subgroup.closure {g | ∃ (p : V F) (t : F), g = tv p t}
noncomputable def T (p : V F) (t : F) : Sp F := ⟨tv p t, Subgroup.subset_closure ⟨p, t, rfl⟩⟩
theorem T_smul (p : V F) (t : F) (x : V F) : T p t • x = x + (t * om x p) • p := rfl
theorem sp_ext {g h : Sp F} (H : ∀ x : V F, g • x = h • x) : g = h :=
  Subtype.ext (LinearEquiv.ext H)
noncomputable def H (n : ℕ) : Subgroup (Sp F) := Subgroup.closure {g | ∃ p ∈ (W n : Submodule F (V F)), ∃ t : F, g = T p t}
theorem T_mem {n : ℕ} {p : V F} (hp : p ∈ W n) (t : F) : T p t ∈ H n :=
  Subgroup.subset_closure ⟨p, hp, t, rfl⟩
theorem H_anti {m n : ℕ} (h : m ≤ n) : (H n : Subgroup (Sp F)) ≤ H m := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨p, hp, t, rfl⟩
  exact T_mem (W_anti h hp) t
theorem H_zero : (H 0 : Subgroup (Sp F)) = ⊤ := by
  rw [eq_top_iff]
  refine (Subgroup.closure_closure_coe_preimage (k := {g | ∃ (p : V F) (t : F), g = tv p t})).ge.trans ?_
  refine (Subgroup.closure_le _).mpr ?_
  rintro ⟨_, _⟩ ⟨p, t, rfl⟩
  exact T_mem (mem_W_zero p) t
theorem sp_ind {p : Sp F → Prop} (hT : ∀ q t, p (T q t)) (h1 : p 1) (hm : ∀ a b, p a → p b → p (a * b))
    (hi : ∀ a, p a → p a⁻¹) (g : Sp F) : p g := by
  have : g ∈ (H 0 : Subgroup (Sp F)) := by rw [H_zero]; trivial
  refine Subgroup.closure_induction (p := fun g _ => p g) ?_ h1 (fun a b _ _ => hm a b) (fun a _ => hi a) this
  rintro _ ⟨q, _, t, rfl⟩
  exact hT q t
theorem om_smul (g : Sp F) (x y : V F) : om (g • x) (g • y) = om x y := by
  revert x y
  refine sp_ind (p := fun g => ∀ x y : V F, om (g • x) (g • y) = om x y) ?_ ?_ ?_ ?_ g
  · intro q t x y
    simp only [T_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, om_self]
    rw [om_skew q y]; ring
  · simp
  · intro a b ha hb x y
    rw [mul_smul, mul_smul, ha, hb]
  · intro a ha x y
    rw [← ha (a⁻¹ • x), smul_inv_smul, smul_inv_smul]
theorem conj_T (g : Sp F) (p : V F) (t : F) : g * T p t * g⁻¹ = T (g • p) t := by
  refine sp_ext fun x => ?_
  rw [mul_smul, mul_smul, T_smul, T_smul, smul_add, smul_inv_smul, smul_comm g, ← om_smul g, smul_inv_smul]
theorem H_fix_P {n : ℕ} {h : Sp F} (hh : h ∈ (H n : Subgroup (Sp F))) {v : V F} (hv : v ∈ P n) : h • v = v := by
  refine Subgroup.closure_induction (p := fun h _ => h • v = v) ?_ (one_smul _ _) ?_ ?_ hh
  · rintro _ ⟨p, hp, t, rfl⟩
    rw [T_smul, om_PW hv hp]; simp
  · intro a b _ _ ha hb; rw [mul_smul, hb, ha]
  · intro a _ ha; rw [inv_smul_eq_iff, ha]
theorem H_W {n k : ℕ} (hk : k ≤ n) {h : Sp F} (hh : h ∈ (H n : Subgroup (Sp F))) :
    ∀ {v : V F}, v ∈ W k → h • v ∈ W k := by
  suffices key : ∀ v : V F, v ∈ W k → h • v ∈ W k ∧ h⁻¹ • v ∈ W k from fun {v} hv => (key v hv).1
  refine Subgroup.closure_induction (p := fun h _ => ∀ v : V F, v ∈ W k → h • v ∈ W k ∧ h⁻¹ • v ∈ W k)
    ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨p, hp, t, rfl⟩ v hv
    have hp' := W_anti hk hp
    refine ⟨(W k).add_mem hv ((W k).smul_mem _ hp'), ?_⟩
    have : (T p t)⁻¹ • v = v - (t * om v p) • p := rfl
    rw [this]
    exact sub_mem hv ((W k).smul_mem _ hp')
  · intro v hv; simpa using hv
  · intro a b _ _ ha hb v hv
    rw [mul_smul, mul_inv_rev, mul_smul]
    exact ⟨(ha _ (hb _ hv).1).1, (hb _ (ha _ hv).2).2⟩
  · intro a _ ha v hv
    rw [inv_inv]
    exact ⟨(ha _ hv).2, (ha _ hv).1⟩
theorem exists_fix_W (g : Sp F) : ∃ k, ∀ v ∈ (W k : Submodule F (V F)), g • v = v := by
  refine sp_ind (p := fun g => ∃ k, ∀ v ∈ (W k : Submodule F (V F)), g • v = v) ?_ ⟨0, fun _ _ => one_smul _ _⟩ ?_ ?_ g
  · intro q t
    obtain ⟨k, hk⟩ := exists_P q
    refine ⟨k, fun v hv => ?_⟩
    rw [T_smul, om_WP hv hk]; simp
  · rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, fun v hv => ?_⟩
    rw [mul_smul, hl v (W_anti (le_max_right _ _) hv), hk v (W_anti (le_max_left _ _) hv)]
  · rintro a ⟨k, hk⟩
    exact ⟨k, fun v hv => by rw [inv_smul_eq_iff, hk v hv]⟩
theorem exists_comm (g : Sp F) : ∃ k, ∀ h ∈ (H k : Subgroup (Sp F)), g * h * g⁻¹ = h := by
  obtain ⟨k, hk⟩ := exists_fix_W g
  refine ⟨k, fun h hh => ?_⟩
  refine Subgroup.closure_induction (p := fun h _ => g * h * g⁻¹ = h) ?_ (by group) ?_ ?_ hh
  · rintro _ ⟨p, hp, t, rfl⟩
    rw [conj_T, hk p hp]
  · intro a b _ _ ha hb
    calc g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      _ = a * b := by rw [ha, hb]
  · intro a _ ha
    calc g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      _ = a⁻¹ := by rw [ha]
theorem normal_filter (g : Sp F) (n : ℕ) : ∃ k, n ≤ k ∧ ∀ h ∈ (H k : Subgroup (Sp F)), g * h * g⁻¹ ∈ H n := by
  obtain ⟨k, hk⟩ := exists_comm g
  refine ⟨max n k, le_max_left _ _, fun h hh => ?_⟩
  rw [hk h (H_anti (le_max_right _ _) hh)]
  exact H_anti (le_max_left _ _) hh
noncomputable def E (p w : V F) : Sp F := T (p + w) 1 * T p (-1) * T w (-1)
theorem E_smul {p w : V F} (h : om p w = 0) (x : V F) : E p w • x = x + om x p • w + om x w • p := by
  have h' : om w p = 0 := by rw [om_skew, h, neg_zero]
  simp only [E, mul_smul, T_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    om_self, h, h']
  module
theorem E_mem {k : ℕ} {p w : V F} (hp : p ∈ W k) (hw : w ∈ W k) : E p w ∈ H k :=
  mul_mem (mul_mem (T_mem ((W k).add_mem hp hw) _) (T_mem hp _)) (T_mem hw _)
theorem conj_E (g : Sp F) (p w : V F) : g * E p w * g⁻¹ = E (g • p) (g • w) := by
  rw [E, E, ← smul_add, ← conj_T, ← conj_T, ← conj_T]; group
theorem T_add (p : V F) (s t : F) : T p s * T p t = T p (s + t) := by
  refine sp_ext fun x => ?_
  simp only [mul_smul, T_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, om_self]
  module
theorem T_zero (p : V F) : T p 0 = 1 := by
  refine sp_ext fun x => ?_
  rw [T_smul, one_smul]; simp
theorem T_inv (p : V F) (s : F) : (T p s)⁻¹ = T p (-s) := by
  rw [inv_eq_iff_mul_eq_one, T_add, add_neg_cancel, T_zero]
theorem T_scale (p : V F) (c s : F) : T (c • p) s = T p (c * c * s) := by
  refine sp_ext fun x => ?_
  simp only [T_smul, map_smul, smul_eq_mul]
  module
theorem E_mul {p w w' : V F} (h : om p w = 0) (h' : om p w' = 0) :
    E p w * E p w' = E p (w + w') * T p (om w' w) := by
  have h1 : om p (w + w') = 0 := by rw [map_add, h, h', add_zero]
  refine sp_ext fun x => ?_
  simp only [mul_smul, E_smul h, E_smul h', E_smul h1, T_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, om_self, h, h', om_skew w' p]
  module
theorem E_T_comm {p w : V F} (h : om p w = 0) (s : F) : T p s * E p w = E p w * T p s := by
  have h' : om w p = 0 := by rw [om_skew, h, neg_zero]
  refine sp_ext fun x => ?_
  simp only [mul_smul, E_smul h, T_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, om_self, h, h']
  module
theorem E_zero (p : V F) : E p 0 = 1 := by
  refine sp_ext fun x => ?_
  rw [E_smul (map_zero _)]; simp
theorem E_inv {p w : V F} (h : om p w = 0) : (E p w)⁻¹ = E p (-w) := by
  have h' : om p (-w) = 0 := by rw [map_neg, h, neg_zero]
  rw [inv_eq_iff_mul_eq_one, E_mul h h', add_neg_cancel, E_zero, map_neg, LinearMap.neg_apply, om_self]
  simp [T_zero]
theorem T_split {p w : V F} (h : om p w = 0) (t : F) : T (p + w) t = E p (t • w) * T p t * T w t := by
  have h' : om w p = 0 := by rw [om_skew, h, neg_zero]
  have h1 : om p (t • w) = 0 := by rw [map_smul, h, smul_zero]
  refine sp_ext fun x => ?_
  simp only [mul_smul, E_smul h1, T_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, om_self, h, h']
  module
theorem key (L : Subgroup (Sp F)) (k : ℕ) (hHL : H (k + 1) ≤ L) (h2 : ¬ H k ≤ L) :
    ∃ p : V F, p ∈ P (k + 1) ∧ p ∈ W k ∧
      ∀ w ∈ (W (k + 1) : Submodule F (V F)), ∀ w' ∈ (W (k + 1) : Submodule F (V F)), (E p w')⁻¹ * E p w ∈ L → w = w' := by
  by_contra hcon
  push Not at hcon
  apply h2
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨q, hq, t, rfl⟩
  have hpP : lo (k + 1) q ∈ P (k + 1) := lo_mem _ _
  have hpW : lo (k + 1) q ∈ W k := lo_mem_W hq
  have hr : hi (k + 1) q ∈ W (k + 1) := hi_mem _ _
  rw [← lo_add_hi (k + 1) q]
  generalize lo (k + 1) q = p at hpP hpW
  generalize hi (k + 1) q = r at hr
  have o : ∀ {w : V F}, w ∈ W (k + 1) → om p w = 0 := fun hw => om_PW hpP hw
  let D : V F → Prop := fun w => w ∈ W (k + 1) ∧ ∃ s, E p w * T p s ∈ L
  have Dadd : ∀ {a b}, D a → D b → D (a + b) := by
    rintro a b ⟨ha, s, hs⟩ ⟨hb, t, ht⟩
    refine ⟨(W _).add_mem ha hb, om b a + s + t, ?_⟩
    have := mul_mem hs ht
    have e : E p a * T p s * (E p b * T p t) = E p (a + b) * T p (om b a + s + t) := by
      rw [mul_assoc, ← mul_assoc (T p s), E_T_comm (o hb), mul_assoc, ← mul_assoc, E_mul (o ha) (o hb),
        T_add, mul_assoc, T_add, add_assoc]
    rwa [e] at this
  have Dneg : ∀ {a}, D a → D (-a) := by
    rintro a ⟨ha, s, hs⟩
    refine ⟨neg_mem ha, -s, ?_⟩
    have := inv_mem hs
    rwa [mul_inv_rev, T_inv, E_inv (o ha), E_T_comm (o (neg_mem ha))] at this
  have Dact : ∀ {a h}, h ∈ (H (k + 1) : Subgroup (Sp F)) → D a → D (h • a) := by
    rintro a h hh ⟨ha, s, hs⟩
    refine ⟨H_W le_rfl hh ha, s, ?_⟩
    have := mul_mem (mul_mem (hHL hh) hs) (inv_mem (hHL hh))
    have e : h * (E p a * T p s) * h⁻¹ = E p (h • a) * T p s := by
      calc h * (E p a * T p s) * h⁻¹ = (h * E p a * h⁻¹) * (h * T p s * h⁻¹) := by group
        _ = _ := by rw [conj_E, conj_T, H_fix_P hh hpP]
    rwa [e] at this
  obtain ⟨w, hw, w', hw', he, hne⟩ := hcon p hpP hpW
  have D0 : D (w - w') := by
    refine ⟨sub_mem hw hw', om w (-w'), ?_⟩
    have hn := neg_mem hw'
    rwa [E_inv (o hw'), E_mul (o hn) (o hw), neg_add_eq_sub] at he
  have hw0 : w - w' ∈ W (k + 1) := D0.1
  have hw0' : w - w' ≠ 0 := sub_ne_zero.mpr hne
  generalize w - w' = z at D0 hw0 hw0'
  have D1 : ∀ q ∈ (W (k + 1) : Submodule F (V F)), om z q ≠ 0 → D q := by
    intro q hq hzq
    have := Dadd (Dact (T_mem hq ((om z q)⁻¹)) D0) (Dneg D0)
    rw [T_smul, inv_mul_cancel₀ hzq, one_smul] at this
    simpa using this
  have D2 : ∀ q ∈ (W (k + 1) : Submodule F (V F)), D q := by
    intro q hq
    by_cases hzq : om z q = 0
    · obtain ⟨q1, hq1, hz1⟩ := exists_om_ne hw0 hw0'
      have a := D1 q1 hq1 hz1
      have b := D1 (q + q1) ((W _).add_mem hq hq1) (by rw [map_add, hzq, zero_add]; exact hz1)
      simpa using Dadd b (Dneg a)
    · exact D1 q hq hzq
  have T1 : ∀ s, T p s ∈ L := by
    intro s
    have ha : (Finsupp.single (k + 1, false) (s / 2) : V F) ∈ W (k + 1) := by
      intro j hj
      refine Finsupp.single_eq_of_ne ?_
      rintro rfl
      simp at hj
    have hb : (Finsupp.single (k + 1, true) 1 : V F) ∈ W (k + 1) := by
      intro j hj
      refine Finsupp.single_eq_of_ne ?_
      rintro rfl
      simp at hj
    have hab : om (Finsupp.single (k + 1, false) (s / 2) : V F) (Finsupp.single (k + 1, true) 1) = s / 2 := by
      rw [om_single]; simp [sgn]
    generalize (Finsupp.single (k + 1, false) (s / 2) : V F) = a at ha hab
    generalize (Finsupp.single (k + 1, true) 1 : V F) = b at hb hab
    obtain ⟨-, u, hu⟩ := D2 a ha
    obtain ⟨-, v, hv⟩ := D2 b hb
    have e1 : E p b * T p v * (E p a * T p u) = E p (a + b) * T p (s / 2 + v + u) := by
      rw [mul_assoc, ← mul_assoc (T p v), E_T_comm (o ha), mul_assoc, ← mul_assoc, E_mul (o hb) (o ha),
        T_add, mul_assoc, T_add, add_assoc, hab, add_comm b a]
    have e2 : E p a * T p u * (E p b * T p v) = E p (a + b) * T p (-(s / 2) + u + v) := by
      rw [mul_assoc, ← mul_assoc (T p u), E_T_comm (o hb), mul_assoc, ← mul_assoc, E_mul (o ha) (o hb),
        T_add, mul_assoc, T_add, add_assoc, om_skew b a, hab]
    have h3 := mul_mem (inv_mem (mul_mem hu hv)) (mul_mem hv hu)
    rw [e1, e2, mul_inv_rev, T_inv, mul_assoc, inv_mul_cancel_left, T_add] at h3
    have e3 : -(-(s / 2) + u + v) + (s / 2 + v + u) = s := by ring
    rwa [e3] at h3
  obtain ⟨-, s, hs⟩ := D2 (t • r) ((W _).smul_mem t hr)
  have hE : E p (t • r) ∈ L := by
    have := mul_mem hs (T1 (-s))
    rwa [mul_assoc, T_add, add_neg_cancel, T_zero, mul_one] at this
  change T (p + r) t ∈ L
  rw [T_split (o hr)]
  exact mul_mem (mul_mem hE (T1 t)) (hHL (T_mem hr t))
omit [CharZero F] in
theorem lo_add {n : ℕ} {a b : V F} (ha : a ∈ P n) (hb : b ∈ W n) : lo n (a + b) = a := by
  ext i
  by_cases h : i.1 < n
  · refine (Finsupp.filter_apply_pos (fun i : ℕ × Bool => i.1 < n) _ h).trans ?_
    simp [hb i h]
  · refine (Finsupp.filter_apply_neg (fun i : ℕ × Bool => i.1 < n) _ h).trans ?_
    exact (ha i (by omega)).symm
theorem hi_add {n : ℕ} {a b : V F} (ha : a ∈ P n) (hb : b ∈ W n) : hi n (a + b) = b := by
  have := lo_add_hi n (a + b)
  rw [lo_add ha hb] at this
  exact add_left_cancel this
theorem lo_smul {n : ℕ} {h : Sp F} (hh : h ∈ (H n : Subgroup (Sp F))) (v : V F) : lo n (h • v) = lo n v := by
  conv_lhs => rw [← lo_add_hi n v, smul_add, H_fix_P hh (lo_mem n v)]
  exact lo_add (lo_mem n v) (H_W le_rfl hh (hi_mem n v))
theorem hi_smul {n : ℕ} {h : Sp F} (hh : h ∈ (H n : Subgroup (Sp F))) (v : V F) : hi n (h • v) = h • hi n v := by
  conv_lhs => rw [← lo_add_hi n v, smul_add, H_fix_P hh (lo_mem n v)]
  exact hi_add (lo_mem n v) (H_W le_rfl hh (hi_mem n v))
theorem fixed_iff (n : ℕ) (v : V F) : (∀ h ∈ (H n : Subgroup (Sp F)), h • v = v) ↔ v ∈ P n := by
  refine ⟨fun h => ?_, fun hv h hh => H_fix_P hh hv⟩
  by_cases h0 : hi n v = 0
  · rw [← lo_add_hi n v, h0, add_zero]; exact lo_mem n v
  · exfalso
    obtain ⟨q, hq, hne⟩ := exists_om_ne (hi_mem n v) h0
    have h1 := h _ (T_mem hq 1)
    have h2 : om v q = om (hi n v) q := by
      conv_lhs => rw [← lo_add_hi n v, map_add, LinearMap.add_apply, om_PW (lo_mem n v) hq, zero_add]
    rw [T_smul, one_mul, h2, add_eq_left, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hne h1
    · exact hne (by rw [h1, map_zero])
theorem exists_moved (n : ℕ) : ∃ h ∈ (H n : Subgroup (Sp F)), ∃ v : V F, h • v ≠ v := by
  by_contra hc
  push Not at hc
  have := (fixed_iff n (Finsupp.single (n, false) 1 : V F)).mp (fun h hh => hc h hh _) (n, false) le_rfl
  simp at this
theorem card_V : Cardinal.mk (V F) = Cardinal.mk F := by
  have : Infinite F := CharZero.infinite F
  rw [Cardinal.mk_finsupp_of_infinite]
  refine max_eq_right ?_
  rw [Cardinal.mk_eq_aleph0]
  exact Cardinal.aleph0_le_mk F
theorem exists_code : ∃ j : V F × F → F, Function.Injective j := by
  have : Infinite F := CharZero.infinite F
  have : Cardinal.mk (V F × F) = Cardinal.mk F := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, card_V]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk F)
  obtain ⟨e⟩ := Cardinal.eq.mp this
  exact ⟨e, e.injective⟩
theorem enc (m : ℕ) : ∃ e : V F × F → V F, Function.Injective e ∧ (∀ a, e a ∈ W m) ∧
    ∀ h ∈ (H (m + 1) : Subgroup (Sp F)), ∀ v c, e (h • v, c) = h • e (v, c) := by
  obtain ⟨j, hj⟩ := exists_code (F := F)
  have hP : ∀ c : F, (Finsupp.single (m, false) c : V F) ∈ P (m + 1) := by
    intro c i hi
    refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    simp at hi
  have hW : ∀ c : F, (Finsupp.single (m, false) c : V F) ∈ W m := by
    intro c i hi
    refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    simp at hi
  refine ⟨fun a => Finsupp.single (m, false) (j (lo (m + 1) a.1, a.2)) + hi (m + 1) a.1, ?_, ?_, ?_⟩
  · rintro ⟨v, c⟩ ⟨v', c'⟩ h
    dsimp only at h
    have h1 := congrArg (lo (m + 1)) h
    have h2 := congrArg (hi (m + 1)) h
    rw [lo_add (hP _) (hi_mem _ _), lo_add (hP _) (hi_mem _ _)] at h1
    rw [hi_add (hP _) (hi_mem _ _), hi_add (hP _) (hi_mem _ _)] at h2
    have h3 := hj (Finsupp.single_injective _ h1)
    rw [Prod.mk.injEq] at h3
    rw [Prod.mk.injEq]
    exact ⟨by rw [← lo_add_hi (m + 1) v, h3.1, h2, lo_add_hi], h3.2⟩
  · intro a
    exact (W m).add_mem (hW _) (W_anti (Nat.le_succ m) (hi_mem _ _))
  · intro h hh v c
    dsimp only
    rw [lo_smul hh, hi_smul hh, smul_add, H_fix_P hh (hP _)]
theorem V_equiv : ∃ e : V F ≃ V F × F, ∀ h ∈ (H 1 : Subgroup (Sp F)), ∀ v, e (h • v) = (h • (e v).1, (e v).2) := by
  have : Infinite F := CharZero.infinite F
  have hc : Cardinal.mk (P 1 : Submodule F (V F)) = Cardinal.mk F := by
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans card_V.le) ?_
    refine Cardinal.mk_le_of_injective (f := fun c : F => (⟨Finsupp.single (0, false) c, ?_⟩ : (P 1 : Submodule F (V F)))) ?_
    · intro i hi
      refine Finsupp.single_eq_of_ne ?_
      rintro rfl
      simp at hi
    · intro a b h
      exact Finsupp.single_injective _ (congrArg Subtype.val h)
  have hc' : Cardinal.mk (P 1 : Submodule F (V F)) = Cardinal.mk ((P 1 : Submodule F (V F)) × F) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hc]
    exact (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk F)).symm
  obtain ⟨s⟩ := Cardinal.eq.mp hc'
  refine ⟨⟨fun v => ((s ⟨lo 1 v, lo_mem 1 v⟩).1 + hi 1 v, (s ⟨lo 1 v, lo_mem 1 v⟩).2),
    fun a => s.symm (⟨lo 1 a.1, lo_mem 1 a.1⟩, a.2) + hi 1 a.1, ?_, ?_⟩, ?_⟩
  · intro v
    have h1 := lo_add (s ⟨lo 1 v, lo_mem 1 v⟩).1.2 (hi_mem 1 v)
    have h2 := hi_add (s ⟨lo 1 v, lo_mem 1 v⟩).1.2 (hi_mem 1 v)
    simp only [h1, h2, Subtype.coe_eta, Prod.mk.eta, Equiv.symm_apply_apply]
    exact lo_add_hi 1 v
  · rintro ⟨v, c⟩
    have h1 := lo_add (s.symm (⟨lo 1 v, lo_mem 1 v⟩, c)).2 (hi_mem 1 v)
    have h2 := hi_add (s.symm (⟨lo 1 v, lo_mem 1 v⟩, c)).2 (hi_mem 1 v)
    simp only [h1, h2, Subtype.coe_eta, Equiv.apply_symm_apply]
    rw [lo_add_hi]
  · intro h hh v
    simp only [Equiv.coe_fn_mk, lo_smul hh, hi_smul hh, smul_add]
    rw [H_fix_P hh (s ⟨lo 1 v, lo_mem 1 v⟩).1.2]
theorem orbit_on {U : Type*} (act : Sp F → U → U) {n : ℕ} (h1 : ∀ u, act 1 u = u)
    (hmul : ∀ g ∈ (H n : Subgroup (Sp F)), ∀ h ∈ (H n : Subgroup (Sp F)), ∀ u, act (g * h) u = act g (act h u))
    {x : U} {m : ℕ} (hm : ∀ h ∈ (H m : Subgroup (Sp F)), h ∈ (H n : Subgroup (Sp F)) → act h x = x)
    (hn : ¬ ∀ h ∈ (H n : Subgroup (Sp F)), act h x = x) :
    ∃ k, n ≤ k ∧ ∃ f : V F × F → U, Function.Injective f ∧
      (∀ h ∈ (H k : Subgroup (Sp F)), ∀ v c, f (h • v, c) = act h (f (v, c))) ∧
      ∀ a, ∃ g ∈ (H n : Subgroup (Sp F)), f a = act g x := by
  classical
  let L : Subgroup (Sp F) :=
    { carrier := {g | g ∈ (H n : Subgroup (Sp F)) ∧ act g x = x}
      one_mem' := ⟨one_mem _, h1 x⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hmul a ha.1 b hb.1, hb.2, ha.2]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hmul a⁻¹ (inv_mem ha.1) a ha.1 x
        rw [inv_mul_cancel, h1, ha.2] at this
        exact this.symm⟩ }
  have hL : ∀ g, g ∈ L ↔ g ∈ (H n : Subgroup (Sp F)) ∧ act g x = x := fun g => Iff.rfl
  have hex : ∃ m, H m ≤ L :=
    ⟨max m n, fun h hh => ⟨H_anti (le_max_right _ _) hh, hm h (H_anti (le_max_left _ _) hh) (H_anti (le_max_right _ _) hh)⟩⟩
  obtain ⟨l, hl, hl'⟩ : ∃ l, H l ≤ L ∧ ∀ j < l, ¬ H j ≤ L :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hnl : n < l := by
    by_contra hc
    exact hn fun h hh => (hl (H_anti (by omega) hh)).2
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  obtain ⟨p, hpP, hpW, hinj⟩ := key L k hl (hl' k (Nat.lt_succ_self k))
  obtain ⟨e, he, heW, hee⟩ := enc (F := F) (k + 1)
  have hE : ∀ a, E p (e a) ∈ H n := fun a => H_anti (by omega) (E_mem hpW (W_anti (Nat.le_succ k) (heW a)))
  refine ⟨k + 1 + 1, by omega, fun a => act (E p (e a)) x, ?_, ?_, fun a => ⟨_, hE a, rfl⟩⟩
  · intro a b hab
    refine he (hinj _ (heW a) _ (heW b) ⟨mul_mem (inv_mem (hE b)) (hE a), ?_⟩)
    dsimp only at hab
    rw [hmul _ (inv_mem (hE b)) _ (hE a), hab, ← hmul _ (inv_mem (hE b)) _ (hE b), inv_mul_cancel, h1]
  · intro h hh v c
    have hh' : h ∈ (H (k + 1) : Subgroup (Sp F)) := H_anti (Nat.le_succ _) hh
    have hhn : h ∈ (H n : Subgroup (Sp F)) := H_anti (by omega) hh
    have e1 := conj_E h p (e (v, c))
    rw [H_fix_P hh' hpP, ← hee h hh, mul_inv_eq_iff_eq_mul] at e1
    dsimp only
    rw [← hmul h hhn _ (hE _), e1, hmul _ (hE _) h hhn, (hl hh').2]
theorem transitive {u w : V F} (hu : u ≠ 0) (hw : w ≠ 0) : ∃ d : Sp F, d • w = u := by
  have step : ∀ {a b : V F}, om a b ≠ 0 → ∃ d : Sp F, d • a = b := by
    intro a b h
    refine ⟨T (b - a) (om a b)⁻¹, ?_⟩
    rw [T_smul, map_sub, om_self, sub_zero, inv_mul_cancel₀ h, one_smul, add_sub_cancel]
  suffices hv : ∃ v, om w v ≠ 0 ∧ om v u ≠ 0 by
    obtain ⟨v, h1, h2⟩ := hv
    obtain ⟨d, hd⟩ := step h1
    obtain ⟨e, he⟩ := step h2
    exact ⟨e * d, by rw [mul_smul, hd, he]⟩
  obtain ⟨a, -, ha⟩ := exists_om_ne (mem_W_zero w) hw
  obtain ⟨b, -, hb⟩ := exists_om_ne (mem_W_zero u) hu
  have hb' : om b u ≠ 0 := by rw [om_skew]; exact neg_ne_zero.mpr hb
  by_cases h1 : om a u = 0
  · by_cases h2 : om w b = 0
    · refine ⟨a + b, ?_, ?_⟩
      · rwa [map_add, h2, add_zero]
      · rwa [map_add, LinearMap.add_apply, h1, zero_add]
    · exact ⟨b, h2, hb'⟩
  · exact ⟨a, ha, h1⟩
theorem eq_top_of_cosets (D : Subgroup (Sp F)) (n : ℕ)
    (hD : ∀ h ∈ (H n : Subgroup (Sp F)), ∀ d : Sp F, d⁻¹ * (h * d * h⁻¹) ∈ D) : D = ⊤ := by
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (W n : Submodule F (V F)), w ≠ 0 := by
    refine ⟨Finsupp.single (n, false) 1, ?_, by simp⟩
    intro j hj
    refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    simp at hj
  have h2 : ∀ (d : Sp F) (s : F), T (d • w) s * T w (-s) ∈ D := by
    intro d s
    have h3 := hD (T w s) (T_mem hw _) d⁻¹
    have e : d⁻¹⁻¹ * (T w s * d⁻¹ * (T w s)⁻¹) = T (d • w) s * T w (-s) := by
      rw [← conj_T, T_inv]; group
    rwa [e] at h3
  have h3 : ∀ s, T w s ∈ D := by
    intro s
    obtain ⟨d, hd⟩ := transitive (smul_ne_zero (two_ne_zero (α := F)) hw0) hw0
    have h4 := h2 d (s / 3)
    rw [hd, T_scale, T_add] at h4
    have e : 2 * 2 * (s / 3) + -(s / 3) = s := by ring
    rwa [e] at h4
  rw [eq_top_iff]
  rintro g -
  refine sp_ind (p := fun g => g ∈ D) ?_ (one_mem _) (fun _ _ => mul_mem) (fun _ => inv_mem) g
  intro q t
  by_cases hq : q = 0
  · have : T q t = 1 := by
      refine sp_ext fun v => ?_
      rw [T_smul, hq]; simp
    rw [this]; exact one_mem _
  · obtain ⟨d, hd⟩ := transitive hq hw0
    have := mul_mem (h2 d t) (h3 t)
    rwa [hd, mul_assoc, T_add, neg_add_cancel, T_zero, mul_one] at this
theorem exists_field (c : Cardinal.{0}) (hc : Cardinal.aleph0 ≤ c) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), Cardinal.mk K = c := by
  induction c using Cardinal.inductionOn with
  | mk s =>
    have hs : Infinite s := Cardinal.infinite_iff.mpr hc
    refine ⟨FractionRing (MvPolynomial s ℚ), inferInstance, ?_, ?_⟩
    · exact charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial s ℚ) _)
    · rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max, Cardinal.mk_eq_aleph0 ℚ, max_eq_right hc, max_eq_left hc]
section blocks
variable {ι : Type} [Finite ι] [DecidableEq ι] {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
noncomputable def K (n : ℕ) : Subgroup (∀ i, Sp (F i)) := Subgroup.pi Set.univ (fun _ => H n)
omit [Finite ι] [DecidableEq ι] in
theorem mem_K {n : ℕ} {g : ∀ i, Sp (F i)} : g ∈ K n ↔ ∀ i, g i ∈ (H n : Subgroup (Sp (F i))) :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩
omit [Finite ι] [DecidableEq ι] in
theorem K_anti {m n : ℕ} (h : m ≤ n) : (K n : Subgroup (∀ i, Sp (F i))) ≤ K m :=
  fun _ hg => mem_K.mpr fun i => H_anti h (mem_K.mp hg i)
omit [Finite ι] in
theorem single_mem {n : ℕ} {i : ι} {g : Sp (F i)} (hg : g ∈ (H n : Subgroup (Sp (F i)))) :
    (Pi.mulSingle i g : ∀ i, Sp (F i)) ∈ K n := by
  refine mem_K.mpr fun j => ?_
  by_cases h : j = i
  · subst h; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
omit [DecidableEq ι] in
theorem K_normal (g : ∀ i, Sp (F i)) (n : ℕ) : ∃ k, n ≤ k ∧ ∀ h ∈ (K k : Subgroup (∀ i, Sp (F i))), g * h * g⁻¹ ∈ K n := by
  have := Fintype.ofFinite ι
  choose k hk hk' using fun i => normal_filter (g i) n
  refine ⟨max n (Finset.univ.sup k), le_max_left _ _, fun h hh => mem_K.mpr fun i => hk' i _ ?_⟩
  exact H_anti (le_trans (Finset.le_sup (f := k) (Finset.mem_univ i)) (le_max_right _ _)) (mem_K.mp hh i)
omit [Finite ι] in
theorem split_at (g : ∀ i, Sp (F i)) (i : ι) : ∃ g' : ∀ i, Sp (F i), g = Pi.mulSingle i (g i) * g' ∧ g' i = 1 ∧
    (∀ n, g ∈ K n → g' ∈ K n) ∧ ∀ e : Sp (F i), g' * Pi.mulSingle i e = Pi.mulSingle i e * g' := by
  refine ⟨Function.update g i 1, ?_, Function.update_self _ _ _, ?_, ?_⟩
  · ext1 j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · intro n hg
    refine mem_K.mpr fun j => ?_
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact one_mem _
    · rw [Function.update_of_ne h]; exact mem_K.mp hg j
  · intro e
    ext1 j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
theorem block_orbit {U : Type*} (act : (∀ i, Sp (F i)) → U → U) {n : ℕ} (h1 : ∀ u, act 1 u = u)
    (hmul : ∀ g ∈ (K n : Subgroup (∀ i, Sp (F i))), ∀ h ∈ (K n : Subgroup (∀ i, Sp (F i))), ∀ u, act (g * h) u = act g (act h u))
    {x : U} {m : ℕ} (hm : ∀ h ∈ (K m : Subgroup (∀ i, Sp (F i))), h ∈ (K n : Subgroup (∀ i, Sp (F i))) → act h x = x)
    (hn : ¬ ∀ h ∈ (K n : Subgroup (∀ i, Sp (F i))), act h x = x) :
    ∃ i k, n ≤ k ∧ ∃ f : V (F i) × F i → U, Function.Injective f ∧
      (∀ h ∈ (K k : Subgroup (∀ i, Sp (F i))), ∀ v c, f (h i • v, c) = act h (f (v, c))) ∧
      ∀ a, ∃ g ∈ (K n : Subgroup (∀ i, Sp (F i))), f a = act g x := by
  let L : Subgroup (∀ i, Sp (F i)) :=
    { carrier := {g | g ∈ (K n : Subgroup (∀ i, Sp (F i))) ∧ act g x = x}
      one_mem' := ⟨one_mem _, h1 x⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hmul a ha.1 b hb.1, hb.2, ha.2]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hmul a⁻¹ (inv_mem ha.1) a ha.1 x
        rw [inv_mul_cancel, h1, ha.2] at this
        exact this.symm⟩ }
  obtain ⟨i, hi⟩ : ∃ i, ¬ ∀ h ∈ (H n : Subgroup (Sp (F i))), act (Pi.mulSingle i h) x = x := by
    by_contra hc
    push Not at hc
    refine hn fun h hh => ?_
    have : h ∈ L := Subgroup.pi_mem_of_mulSingle_mem h fun i =>
      ⟨single_mem (mem_K.mp hh i), hc i _ (mem_K.mp hh i)⟩
    exact this.2
  obtain ⟨k, hk, f, hf, hfe, hfr⟩ := orbit_on (fun h : Sp (F i) => act (Pi.mulSingle i h)) (n := n) (m := m) (x := x)
    (fun u => by rw [Pi.mulSingle_one, h1])
    (fun g hg h hh u => by rw [Pi.mulSingle_mul, hmul _ (single_mem hg) _ (single_mem hh)])
    (fun h hh hhn => hm _ (single_mem hh) (single_mem hhn)) hi
  refine ⟨i, max k m, le_trans hk (le_max_left _ _), f, hf, ?_, fun a => ?_⟩
  · intro h hh v c
    have hhn : h ∈ (K n : Subgroup (∀ i, Sp (F i))) := K_anti (le_trans hk (le_max_left _ _)) hh
    obtain ⟨h', e, -, hK, hcomm⟩ := split_at h i
    obtain ⟨g, hg, hfg⟩ := hfr (v, c)
    have h3 : act h' (f (v, c)) = f (v, c) := by
      rw [hfg, ← hmul _ (hK n hhn) _ (single_mem hg), hcomm, hmul _ (single_mem hg) _ (hK n hhn),
        hm h' (hK m (K_anti (le_max_right _ _) hh)) (hK n hhn)]
    rw [hfe _ (H_anti (le_max_left _ _) (mem_K.mp hh i))]
    conv_rhs => rw [e, hmul _ (single_mem (mem_K.mp hhn i)) _ (hK n hhn), h3]
  · obtain ⟨g, hg, h⟩ := hfr a
    exact ⟨_, single_mem hg, h⟩
end blocks
end Alg
namespace Conc
open Cardinal
structure Par where
  m : ℕ
  r : ℕ
  l : Fin m → ℕ
  hl : ∀ b, l b < r
  F : Fin m → Type
  fld : ∀ b, Field (F b)
  ch : letI := fld; ∀ b, CharZero (F b)
  card : ∀ b, #(F b) = ℵ_ (l b)
theorem exists_par (m r : ℕ) (l : Fin m → ℕ) (hl : ∀ b, l b < r) :
    ∃ p : Par, ∃ h : p.m = m, p.r = r ∧ ∀ b, p.l b = l (Fin.cast h b) := by
  choose F h1 h2 h3 using fun b => Alg.exists_field (ℵ_ (l b)) (aleph0_le_aleph _)
  exact ⟨⟨m, r, l, hl, F, h1, h2, h3⟩, rfl, rfl, fun b => rfl⟩
variable (p : Par)
instance (b : Fin p.m) : Field (p.F b) := p.fld b
instance (b : Fin p.m) : CharZero (p.F b) := p.ch b
abbrev G (b : Fin p.m) : Type := Alg.Sp (p.F b)
noncomputable def ex (r : ℕ) (α : Ordinal.{0}) : Cardinal.{0} :=
  max (2 ^ (ℵ_ (r + 1))) (max α.card (⨆ β : Set.Iio α, Order.succ (2 ^ ex r β.1)))
termination_by α
decreasing_by exact β.2
theorem ex_base (r : ℕ) (α : Ordinal.{0}) : 2 ^ (ℵ_ (r + 1)) ≤ ex r α := by
  rw [ex]; exact le_max_left _ _
theorem ex_card (r : ℕ) (α : Ordinal.{0}) : α.card ≤ ex r α := by
  rw [ex]; exact (le_max_left _ _).trans (le_max_right _ _)
theorem ex_lt (r : ℕ) {α β : Ordinal.{0}} (h : β < α) : Order.succ (2 ^ ex r β) ≤ ex r α := by
  conv_rhs => rw [ex]
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  exact le_ciSup (f := fun β : Set.Iio α => Order.succ (2 ^ ex r β.1)) (bddAbove_of_small) ⟨β, h⟩
noncomputable def ka (r : ℕ) : Option Ordinal.{0} → Cardinal.{0}
  | none => Order.succ (ℵ_ r)
  | some α => Order.succ (2 ^ ex r α)
theorem aleph_lt_two (r : ℕ) : (ℵ_ r : Cardinal.{0}) < 2 ^ (ℵ_ (r + 1)) :=
  (aleph_lt_aleph.2 (by exact_mod_cast Nat.lt_succ_self r)).trans (cantor _)
theorem ex_inf (r : ℕ) (α : Ordinal.{0}) : ℵ₀ ≤ ex r α :=
  (aleph0_le_aleph _).trans ((aleph_lt_two r).le.trans (ex_base r α))
theorem ka_reg (r : ℕ) (b : Option Ordinal.{0}) : (ka r b).IsRegular := by
  cases b with
  | none => exact isRegular_succ (aleph0_le_aleph _)
  | some α => exact isRegular_succ ((ex_inf r α).trans (cantor _).le)
theorem ka_lt (r : ℕ) (b : Option Ordinal.{0}) : ℵ_ r < ka r b := by
  cases b with
  | none => exact Order.lt_succ _
  | some α => exact (aleph_lt_two r).trans_le ((ex_base r α).trans ((cantor _).le.trans (Order.le_succ _)))
def At : Option Ordinal.{0} → Type
  | none => Σ b : Fin p.m, Alg.V (p.F b)
  | some _ => Σ b : Fin p.m, ℕ × G p b
abbrev Gr : Type 1 := (∀ b, G p b) × (Ordinal.{0} → ∀ b, ℕ → G p b)
noncomputable instance actNone : MulAction (Gr p) (At p none) where
  smul g a := ⟨a.1, g.1 a.1 • a.2⟩
  one_smul a := by
    obtain ⟨b, v⟩ := a
    exact congrArg (Sigma.mk b) (one_smul (G p b) v)
  mul_smul g h a := by
    obtain ⟨b, v⟩ := a
    exact congrArg (Sigma.mk b) (mul_smul (g.1 b) (h.1 b) v)
noncomputable instance actSome (α : Ordinal.{0}) : MulAction (Gr p) (At p (some α)) where
  smul g a := ⟨a.1, a.2.1, g.1 a.1 * a.2.2 * (g.2 α a.1 a.2.1)⁻¹⟩
  one_smul a := by
    obtain ⟨b, q, t⟩ := a
    refine congrArg (fun t => (⟨b, q, t⟩ : Σ b : Fin p.m, ℕ × G p b)) ?_
    show (1 : G p b) * t * (1 : G p b)⁻¹ = t
    simp
  mul_smul g h a := by
    obtain ⟨b, q, t⟩ := a
    refine congrArg (fun t => (⟨b, q, t⟩ : Σ b : Fin p.m, ℕ × G p b)) ?_
    show (g.1 b * h.1 b) * t * (g.2 α b q * h.2 α b q)⁻¹ = g.1 b * (h.1 b * t * (h.2 α b q)⁻¹) * (g.2 α b q)⁻¹
    group
theorem smul_none (g : Gr p) (b : Fin p.m) (v : Alg.V (p.F b)) :
    g • (show At p none from ⟨b, v⟩) = (show At p none from ⟨b, g.1 b • v⟩) := rfl
theorem smul_some (g : Gr p) (α : Ordinal.{0}) (b : Fin p.m) (q : ℕ) (t : G p b) :
    g • (show At p (some α) from ⟨b, q, t⟩) = (show At p (some α) from ⟨b, q, g.1 b * t * (g.2 α b q)⁻¹⟩) := rfl
noncomputable instance actAt : ∀ b, MulAction (Gr p) (At p b)
  | none => actNone p
  | some α => actSome p α
noncomputable def Y : Cloud.Sys where
  L := Option Ordinal.{0}
  A := At p
  T b := (ka p.r b).out
  inf b := by rw [infinite_iff, mk_out]; exact (ka_reg p.r b).aleph0_le
  Gp := Gr p
  grp := inferInstance
  act := actAt p
theorem mk_T (b : Option Ordinal.{0}) : #((Y p).T b) = ka p.r b := mk_out _
abbrev Tp : Type 1 := Σ _ : Ordinal.{0}, Σ b : Fin p.m, ℕ × G p b
noncomputable def HA (d : ℕ × Finset (Tp p)) : Subgroup (Gr p) where
  carrier := {g | g.1 ∈ Alg.K d.1 ∧ ∀ e ∈ d.2, g.2 e.1 e.2.1 e.2.2.1 = e.2.2.2⁻¹ * g.1 e.2.1 * e.2.2.2}
  one_mem' := ⟨one_mem _, fun e _ => by
    show (1 : G p e.2.1) = e.2.2.2⁻¹ * 1 * e.2.2.2
    group⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨mul_mem h1 h3, fun e he => ?_⟩
    show g.2 e.1 e.2.1 e.2.2.1 * h.2 e.1 e.2.1 e.2.2.1 = e.2.2.2⁻¹ * (g.1 e.2.1 * h.1 e.2.1) * e.2.2.2
    rw [h2 e he, h4 e he]; group
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨inv_mem h1, fun e he => ?_⟩
    show (g.2 e.1 e.2.1 e.2.2.1)⁻¹ = e.2.2.2⁻¹ * (g.1 e.2.1)⁻¹ * e.2.2.2
    rw [h2 e he]; group
theorem mem_HA {n : ℕ} {E : Finset (Tp p)} {g : Gr p} : g ∈ HA p (n, E) ↔
    g.1 ∈ Alg.K n ∧ ∀ e ∈ E, g.2 e.1 e.2.1 e.2.2.1 = e.2.2.2⁻¹ * g.1 e.2.1 * e.2.2.2 := Iff.rfl
theorem HA_anti {n k : ℕ} {E E' : Finset (Tp p)} (h : n ≤ k) (hE : E ⊆ E') : HA p (k, E') ≤ HA p (n, E) :=
  fun _ hg => ⟨Alg.K_anti h hg.1, fun e he => hg.2 e (hE he)⟩
theorem HA_nor (g : Gr p) (d : ℕ × Finset (Tp p)) : ∃ d', ∀ h ∈ HA p d', g⁻¹ * h * g ∈ HA p d := by
  classical
  obtain ⟨n, E⟩ := d
  obtain ⟨k, -, hk⟩ := Alg.K_normal g.1⁻¹ n
  let f : Tp p → Tp p := fun e => ⟨e.1, e.2.1, e.2.2.1, g.1 e.2.1 * e.2.2.2 * (g.2 e.1 e.2.1 e.2.2.1)⁻¹⟩
  refine ⟨(k, E.image f), fun h hh => ⟨?_, fun e he => ?_⟩⟩
  · have := hk h.1 hh.1
    rwa [inv_inv] at this
  · have h1 := hh.2 (f e) (Finset.mem_image_of_mem f he)
    change h.2 e.1 e.2.1 e.2.2.1 = (g.1 e.2.1 * e.2.2.2 * (g.2 e.1 e.2.1 e.2.2.1)⁻¹)⁻¹ * h.1 e.2.1 *
      (g.1 e.2.1 * e.2.2.2 * (g.2 e.1 e.2.1 e.2.2.1)⁻¹) at h1
    show (g.2 e.1 e.2.1 e.2.2.1)⁻¹ * h.2 e.1 e.2.1 e.2.2.1 * g.2 e.1 e.2.1 e.2.2.1 =
      e.2.2.2⁻¹ * ((g.1 e.2.1)⁻¹ * h.1 e.2.1 * g.1 e.2.1) * e.2.2.2
    rw [h1]; group
noncomputable def sup : Cloud.Sup (Y p) where
  DA := ℕ × Finset (Tp p)
  ne := ⟨(0, ∅)⟩
  HA := HA p
  dir := by
    classical
    rintro ⟨n, E⟩ ⟨n', E'⟩
    exact ⟨(max n n', E ∪ E'), HA_anti p (le_max_left _ _) Finset.subset_union_left,
      HA_anti p (le_max_right _ _) Finset.subset_union_right⟩
  nor := HA_nor p
  mu := ℵ_ p.r
  om := aleph0_le_aleph _
  lt := fun b => (ka_lt p.r b).trans_eq (mk_T p b).symm
  reg := fun b => by have h := ka_reg p.r b; rw [← mk_T p b] at h; exact h
def Grow (Y : Cloud.Sys) : Prop :=
  ∀ (κ : Cardinal.{0}) (C : Set Y.L), Small.{0} C → ∃ P : Set Y.L, C ⊆ P ∧ Small.{0} P ∧ ∀ b ∉ P, κ < #(Y.T b) ∧
    ∃ μ : Cardinal.{0}, μ < #(Y.T b) ∧ #{q : PF.Cd (Cloud.J Y) // q.dom ⊆ {x | x.1 ∈ P}} ≤ lift.{1} μ
theorem card_Sp (b : Fin p.m) : #(G p b) ≤ 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := by
  have hF : #(Alg.V (p.F b)) ≤ ℵ_ (p.r + 1) := by
    rw [Alg.card_V, p.card]
    exact aleph_le_aleph.2 (by exact_mod_cast (p.hl b).le.trans (Nat.le_succ _))
  have h1 : #(G p b) ≤ #(Alg.V (p.F b) → Alg.V (p.F b)) :=
    mk_le_of_injective (f := fun g : G p b => fun v => g • v) (fun g h e => Alg.sp_ext fun v => congrFun e v)
  refine h1.trans ?_
  rw [← power_def]
  have h0 : ℵ₀ ≤ (ℵ_ (p.r + 1) : Cardinal.{0}) := aleph0_le_aleph _
  calc #(Alg.V (p.F b)) ^ #(Alg.V (p.F b)) ≤ (ℵ_ (p.r + 1)) ^ #(Alg.V (p.F b)) := power_le_power_right hF
    _ ≤ (ℵ_ (p.r + 1)) ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := power_le_power_left (aleph0_pos.trans_le h0).ne' hF
    _ = 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := power_self_eq h0
theorem card_At (b : Option Ordinal.{0}) : #(At p b) ≤ 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := by
  have hc : ℵ₀ ≤ 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := (aleph0_le_aleph _).trans (aleph_lt_two p.r).le
  have hm : #(Fin p.m) ≤ 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := (mk_fin p.m ▸ (natCast_lt_aleph0).le).trans hc
  have key : ∀ X : Fin p.m → Type, (∀ b, #(X b) ≤ 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0})) →
      #(Σ b, X b) ≤ 2 ^ (ℵ_ (p.r + 1) : Cardinal.{0}) := by
    intro X hX
    rw [mk_sigma]
    refine (sum_le_sum _ _ hX).trans ?_
    rw [sum_const']
    exact mul_le_of_le hc hm le_rfl
  cases b with
  | none =>
    refine key _ fun b => ?_
    rw [Alg.card_V, p.card]
    exact (aleph_le_aleph.2 (by exact_mod_cast (p.hl b).le)).trans (aleph_lt_two p.r).le
  | some α =>
    refine key _ fun b => ?_
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hc (mk_nat.le.trans hc) (card_Sp p b)
theorem ka_le (r : ℕ) (α : Ordinal.{0}) (b : Option Ordinal.{0}) (h : b = none ∨ ∃ β < α, b = some β) :
    ka r b ≤ ex r α := by
  rcases h with rfl | ⟨β, hβ, rfl⟩
  · exact (Order.succ_le_of_lt (aleph_lt_two r)).trans (ex_base r α)
  · exact ex_lt r hβ
theorem grow : Grow (Y p) := by
  classical
  intro κ C hC
  have hB : Small.{0} {β : Ordinal.{0} | (some β : Option Ordinal.{0}) ∈ C} :=
    small_of_injective (β := C) (f := fun β => ⟨some β.1, β.2⟩) (fun a b h => by
      have := congrArg Subtype.val h
      exact Subtype.ext (Option.some.inj this))
  obtain ⟨δ, hδ⟩ := Ordinal.bddAbove_of_small (s := {β : Ordinal.{0} | (some β : Option Ordinal.{0}) ∈ C})
  let γ : Ordinal.{0} := max κ.ord (Order.succ δ)
  let S : Type := Shrink.{0} (Set.Iio γ)
  let g : Option S → Option Ordinal.{0} := Option.map fun x => ((equivShrink (Set.Iio γ)).symm x).1
  have hg : ∀ b, b ∈ Set.range g ↔ (b = none ∨ ∃ β < γ, b = some β) := by
    intro b
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | none => exact Or.inl rfl
      | some x => exact Or.inr ⟨_, ((equivShrink (Set.Iio γ)).symm x).2, rfl⟩
    · rintro (rfl | ⟨β, hβ, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some (equivShrink (Set.Iio γ) ⟨β, hβ⟩), by simp [g]⟩
  refine ⟨Set.range g, ?_, small_range g, ?_⟩
  · rintro (_ | β) hb
    · exact (hg none).2 (Or.inl rfl)
    · exact (hg (some β)).2 (Or.inr ⟨β, lt_of_lt_of_le (Order.lt_succ_of_le (hδ hb)) (le_max_right _ _), rfl⟩)
  · rintro (_ | α) hb'
    · exact absurd ((hg none).2 (Or.inl rfl)) hb'
    have hb : ¬ ((some α : Option Ordinal.{0}) = none ∨ ∃ β < γ, some α = some β) := fun h => hb' ((hg (some α)).2 h)
    have hγ : γ ≤ α := by
      by_contra h
      exact hb (Or.inr ⟨α, not_le.1 h, rfl⟩)
    have hT : #((Y p).T (some α)) = Order.succ (2 ^ ex p.r α) := mk_T p (some α)
    rw [hT]
    have hex : ℵ₀ ≤ ex p.r α := ex_inf p.r α
    have hκ : κ ≤ ex p.r α :=
      (ord_le.1 (le_max_left _ _)).trans ((Ordinal.card_le_card hγ).trans (ex_card p.r α))
    refine ⟨hκ.trans_lt ((cantor _).trans (Order.lt_succ _)), 2 ^ ex p.r α, Order.lt_succ _, ?_⟩
    let X : Type := Σ o : Option S, At p (g o) × (Y p).T (g o) × (Y p).T (g o)
    have hS : #(Option S) ≤ ex p.r α := by
      rw [mk_option]
      refine add_le_of_le hex ?_ (one_le_aleph0.trans hex)
      have h1 : lift.{1} #S = lift.{1} γ.card := by
        rw [← Cardinal.mk_Iio_ordinal]
        exact Cardinal.lift_mk_shrink''.{1, 0} (Set.Iio γ)
      rw [lift_inj.1 h1]
      exact (Ordinal.card_le_card hγ).trans (ex_card p.r α)
    have hX : #X ≤ ex p.r α := by
      rw [mk_sigma]
      refine (sum_le_sum _ (fun _ => ex p.r α) fun o => ?_).trans ?_
      · have hT' : #((Y p).T (g o)) ≤ ex p.r α := by
          refine (mk_T p (g o)).le.trans (ka_le p.r α (g o) ?_)
          rcases (hg (g o)).1 ⟨o, rfl⟩ with h | ⟨β, hβ, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨β, hβ.trans_le hγ, h⟩
        simp only [mk_prod, lift_id]
        exact mul_le_of_le hex ((card_At p _).trans (ex_base p.r α)) (mul_le_of_le hex hT' hT')
      · rw [sum_const']
        exact mul_le_of_le hex hS le_rfl
    have hfun : #(X → Option Bool) ≤ 2 ^ ex p.r α := by
      rw [← power_def]
      have h1 : #(Option Bool) ≤ 2 ^ ex p.r α := mk_le_aleph0.trans (hex.trans (cantor _).le)
      calc #(Option Bool) ^ #X ≤ (2 ^ ex p.r α) ^ #X := power_le_power_right h1
        _ ≤ (2 ^ ex p.r α) ^ ex p.r α := power_le_power_left (aleph0_pos.trans_le (hex.trans (cantor _).le)).ne' hX
        _ = 2 ^ ex p.r α := by rw [← power_mul, mul_eq_self hex]
    let f : {q : PF.Cd (Cloud.J (Y p)) // q.dom ⊆ {x | x.1 ∈ Set.range g}} → (X → Option Bool) :=
      fun q x => q.1.1 ⟨g x.1, x.2⟩
    have hf : Function.Injective f := by
      intro q q' h
      apply Subtype.ext
      apply Subtype.ext
      funext ⟨b, x⟩
      by_cases hb : b ∈ Set.range g
      · obtain ⟨o, rfl⟩ := hb
        exact congrFun h ⟨o, x⟩
      · have h1 : q.1.1 ⟨b, x⟩ = none := by by_contra hne; exact hb (q.2 hne)
        have h2 : q'.1.1 ⟨b, x⟩ = none := by by_contra hne; exact hb (q'.2 hne)
        rw [h1, h2]
    have := lift_mk_le_lift_mk_of_injective hf
    rw [lift_id'.{0, 1}] at this
    exact this.trans (lift_le.2 hfun)
def Fnl (E : Finset (Tp p)) : Prop :=
  ∀ α b q t t', (⟨α, b, q, t⟩ : Tp p) ∈ E → (⟨α, b, q, t'⟩ : Tp p) ∈ E → t = t'
theorem exists_lift {n : ℕ} {E : Finset (Tp p)} (hE : Fnl p E) {u : ∀ b, G p b} (hu : u ∈ Alg.K n)
    (w : Ordinal.{0} → ∀ b, ℕ → G p b) : ∃ h ∈ HA p (n, E), h.1 = u ∧
      ∀ α b q, (∀ t, (⟨α, b, q, t⟩ : Tp p) ∉ E) → h.2 α b q = w α b q := by
  classical
  let d : Ordinal.{0} → ∀ b, ℕ → G p b := fun α b q =>
    if H : ∃ t, (⟨α, b, q, t⟩ : Tp p) ∈ E then H.choose⁻¹ * u b * H.choose else w α b q
  refine ⟨(u, d), ⟨hu, ?_⟩, rfl, ?_⟩
  · rintro ⟨α, b, q, t⟩ he
    have H : ∃ t, (⟨α, b, q, t⟩ : Tp p) ∈ E := ⟨t, he⟩
    show d α b q = t⁻¹ * u b * t
    have h1 : d α b q = H.choose⁻¹ * u b * H.choose := dif_pos H
    rw [h1, hE α b q _ t H.choose_spec he]
  · intro α b q h
    exact dif_neg (fun ⟨t, ht⟩ => h t ht)
theorem reduce (n : ℕ) (E : Finset (Tp p)) : ∃ k, n ≤ k ∧ ∃ E' ⊆ E, Fnl p E' ∧ HA p (k, E') ≤ HA p (n, E) ∧
    ∀ α b q t, (⟨α, b, q, t⟩ : Tp p) ∈ E → ∃ t', (⟨α, b, q, t'⟩ : Tp p) ∈ E' := by
  classical
  let c : ∀ (_ : Ordinal.{0}) (b : Fin p.m) (_ : ℕ), G p b := fun α b q =>
    if H : ∃ t, (⟨α, b, q, t⟩ : Tp p) ∈ E then H.choose else 1
  have hc : ∀ α b q t, (⟨α, b, q, t⟩ : Tp p) ∈ E → (⟨α, b, q, c α b q⟩ : Tp p) ∈ E := by
    intro α b q t he
    have H : ∃ t, (⟨α, b, q, t⟩ : Tp p) ∈ E := ⟨t, he⟩
    have h1 : c α b q = H.choose := dif_pos H
    rw [h1]; exact H.choose_spec
  choose k hk using fun e : Tp p => Alg.exists_comm (e.2.2.2 * (c e.1 e.2.1 e.2.2.1)⁻¹)
  let E' : Finset (Tp p) := E.filter fun e => e.2.2.2 = c e.1 e.2.1 e.2.2.1
  have hE' : ∀ α b q t, (⟨α, b, q, t⟩ : Tp p) ∈ E → (⟨α, b, q, c α b q⟩ : Tp p) ∈ E' := fun α b q t he =>
    Finset.mem_filter.2 ⟨hc α b q t he, rfl⟩
  refine ⟨max n (E.sup k), le_max_left _ _, E', Finset.filter_subset _ _, ?_, ?_, fun α b q t he => ⟨_, hE' α b q t he⟩⟩
  · intro α b q t t' h h'
    exact (Finset.mem_filter.1 h).2.trans (Finset.mem_filter.1 h').2.symm
  · rintro h ⟨h1, h2⟩
    refine ⟨Alg.K_anti (le_max_left _ _) h1, ?_⟩
    rintro ⟨α, b, q, t⟩ he
    have h3 : h.2 α b q = (c α b q)⁻¹ * h.1 b * c α b q := h2 _ (hE' α b q t he)
    have h4 := hk ⟨α, b, q, t⟩ (h.1 b) (Alg.H_anti ((Finset.le_sup (f := k) he).trans (le_max_right _ _)) (Alg.mem_K.1 h1 b))
    change t * (c α b q)⁻¹ * h.1 b * (t * (c α b q)⁻¹)⁻¹ = h.1 b at h4
    show h.2 α b q = t⁻¹ * h.1 b * t
    calc h.2 α b q = t⁻¹ * (t * (c α b q)⁻¹ * h.1 b * (t * (c α b q)⁻¹)⁻¹) * t := by rw [h3]; group
      _ = t⁻¹ * h.1 b * t := by rw [h4]
theorem sigma_inj {b : Fin p.m} {X : Fin p.m → Type} {x y : X b} (h : (⟨b, x⟩ : Σ b, X b) = ⟨b, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2
theorem fix_none_of {n : ℕ} {E : Finset (Tp p)} {b : Fin p.m} {v : Alg.V (p.F b)} (hv : v ∈ Alg.P n) :
    ∀ h ∈ HA p (n, E), h • (show At p none from ⟨b, v⟩) = (show At p none from ⟨b, v⟩) := by
  intro h hh
  rw [smul_none, Alg.H_fix_P (Alg.mem_K.1 hh.1 b) hv]
theorem fix_some_of {n : ℕ} {E : Finset (Tp p)} {α : Ordinal.{0}} {b : Fin p.m} {q : ℕ} {t t' : G p b}
    (ht : (⟨α, b, q, t'⟩ : Tp p) ∈ E) (hc : ∀ g ∈ (Alg.H n : Subgroup (G p b)), g * (t * t'⁻¹) = t * t'⁻¹ * g) :
    ∀ h ∈ HA p (n, E), h • (show At p (some α) from ⟨b, q, t⟩) = (show At p (some α) from ⟨b, q, t⟩) := by
  intro h hh
  have h1 : h.2 α b q = t'⁻¹ * h.1 b * t' := hh.2 _ ht
  have h2 := hc (h.1 b) (Alg.mem_K.1 hh.1 b)
  have h3 : h.1 b * t * (h.2 α b q)⁻¹ = t := by
    calc h.1 b * t * (h.2 α b q)⁻¹ = h.1 b * (t * t'⁻¹) * (h.1 b)⁻¹ * t' := by rw [h1]; group
      _ = t := by rw [h2]; group
  rw [smul_some, h3]
end Conc
namespace Gate
open OMA.S_mo_82972 hiding main ModelsZF
universe u
def ZWO (V : Set ZFSet.{0}) (x : ZFSet.{0}) : Prop :=
  ∃ r ∈ V, (∀ u ∈ x, ZFSet.pair u u ∉ r) ∧
    (∀ u ∈ x, ∀ v ∈ x, ∀ w ∈ x, ZFSet.pair u v ∈ r → ZFSet.pair v w ∈ r → ZFSet.pair u w ∈ r) ∧
    (∀ u ∈ x, ∀ v ∈ x, ZFSet.pair u v ∈ r ∨ u = v ∨ ZFSet.pair v u ∈ r) ∧
    ∀ s ∈ V, s ⊆ x → (∃ u, u ∈ s) → ∃ m ∈ s, ∀ u ∈ s, m = u ∨ ZFSet.pair m u ∈ r
structure Rep {M : Type u} (V : Set ZFSet.{0}) (j : M ≃ V) (E : M → M → Prop) : Prop where
  tr : ∀ x ∈ V, ∀ y ∈ x, y ∈ V
  mem : ∀ x y, E x y ↔ (j x).1 ∈ (j y).1
section Transfer
variable {M : Type u} {V : Set ZFSet.{0}} {j : M ≃ V} {E : M → M → Prop}
theorem Rep.surj (j : M ≃ V) {x : ZFSet.{0}} (hx : x ∈ V) : ∃ a, (j a).1 = x :=
  ⟨j.symm ⟨x, hx⟩, by simp⟩
theorem Rep.inj (j : M ≃ V) {a b : M} : (j a).1 = (j b).1 ↔ a = b := by
  rw [← Subtype.ext_iff, j.injective.eq_iff]
theorem Rep.elem (R : Rep V j E) {a : M} {x : ZFSet.{0}} (hx : x ∈ (j a).1) :
    ∃ b, (j b).1 = x ∧ E b a := by
  obtain ⟨b, rfl⟩ := Rep.surj j (R.tr _ (j a).2 _ hx)
  exact ⟨b, rfl, (R.mem _ _).2 hx⟩
theorem Rep.isPair (R : Rep V j E) {p a b : M} :
    IsPair E p a b ↔ (j p).1 = {(j a).1, (j b).1} := by
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      obtain ⟨c, rfl, hc⟩ := R.elem hz
      exact ((h c).1 hc).imp (congrArg fun x => (j x).1) (congrArg fun x => (j x).1)
    · rintro (rfl | rfl)
      · exact (R.mem _ _).1 ((h a).2 (.inl rfl))
      · exact (R.mem _ _).1 ((h b).2 (.inr rfl))
  · intro h x
    rw [R.mem, h, ZFSet.mem_pair, Rep.inj, Rep.inj]
theorem Rep.isOrderedPair (R : Rep V j E) {p a b : M} :
    IsOrderedPair E p a b ↔ (j p).1 = ZFSet.pair (j a).1 (j b).1 := by
  constructor
  · rintro ⟨l, r, hl, hr, hp⟩
    rw [R.isPair] at hl hr hp
    rw [hp, hl, hr, ZFSet.pair_eq_singleton]
    rfl
  · intro h
    have h1 : ({(j a).1} : ZFSet.{0}) ∈ (j p).1 := by
      rw [h]; exact ZFSet.mem_pair.2 (.inl rfl)
    have h2 : ({(j a).1, (j b).1} : ZFSet.{0}) ∈ (j p).1 := by
      rw [h]; exact ZFSet.mem_pair.2 (.inr rfl)
    obtain ⟨l, hl, _⟩ := R.elem h1
    obtain ⟨r, hr, _⟩ := R.elem h2
    refine ⟨l, r, R.isPair.2 ?_, R.isPair.2 hr, R.isPair.2 ?_⟩
    · rw [hl, ZFSet.pair_eq_singleton]
    · rw [h, hl, hr]
      rfl
theorem Rep.related (R : Rep V j E) {f a b : M} :
    Related E f a b ↔ ZFSet.pair (j a).1 (j b).1 ∈ (j f).1 := by
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [← R.isOrderedPair.1 hp]
    exact (R.mem _ _).1 hpf
  · intro h
    obtain ⟨p, hp, hpf⟩ := R.elem h
    exact ⟨p, R.isOrderedPair.2 hp, hpf⟩
theorem pair_mem_left {V : Set ZFSet.{0}} (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) {f u v : ZFSet.{0}}
    (hf : f ∈ V) (h : ZFSet.pair u v ∈ f) : u ∈ V ∧ v ∈ V := by
  have h1 := hV _ (hV _ hf _ h) {u, v} (ZFSet.mem_pair.2 (.inr rfl))
  exact ⟨hV _ h1 _ (ZFSet.mem_pair.2 (.inl rfl)), hV _ h1 _ (ZFSet.mem_pair.2 (.inr rfl))⟩
theorem Rep.isInjection (R : Rep V j E) {f a b : M} :
    IsInjection E f a b ↔ ZInj (j f).1 (j a).1 (j b).1 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨p, rfl, hp⟩ := R.elem hz
      obtain ⟨x, y, hx, hxy⟩ := h.1.1 p hp
      exact ⟨_, (R.mem _ _).1 hx, _, (R.mem _ _).1 (h.2.1 x y ⟨p, hxy, hp⟩),
        R.isOrderedPair.1 hxy⟩
    · intro u hu
      obtain ⟨x, rfl, hx⟩ := R.elem hu
      obtain ⟨y, hy, _⟩ := h.1.2 x hx
      exact ⟨_, R.related.1 hy⟩
    · intro u v v' hv hv'
      obtain ⟨hu, hv1⟩ := pair_mem_left R.tr (j f).2 hv
      obtain ⟨x, rfl⟩ := Rep.surj j hu
      obtain ⟨y, rfl⟩ := Rep.surj j hv1
      obtain ⟨y', rfl⟩ := Rep.surj j (pair_mem_left R.tr (j f).2 hv').2
      rw [Red.inj_fun h (R.related.2 hv) (R.related.2 hv')]
    · intro u u' v hv hv'
      obtain ⟨hu, hv1⟩ := pair_mem_left R.tr (j f).2 hv
      obtain ⟨x, rfl⟩ := Rep.surj j hu
      obtain ⟨y, rfl⟩ := Rep.surj j hv1
      obtain ⟨x', rfl⟩ := Rep.surj j (pair_mem_left R.tr (j f).2 hv').1
      rw [h.2.2 _ _ _ (R.related.2 hv) (R.related.2 hv')]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, v, hv, hz⟩ := h1 _ ((R.mem _ _).1 hp)
      obtain ⟨x, rfl, hx⟩ := R.elem hu
      obtain ⟨y, rfl, hy⟩ := R.elem hv
      exact ⟨x, y, hx, R.isOrderedPair.2 hz⟩
    · intro x hx
      obtain ⟨v, hv⟩ := h2 _ ((R.mem _ _).1 hx)
      obtain ⟨y, rfl⟩ := Rep.surj j (pair_mem_left R.tr (j f).2 hv).2
      exact ⟨y, R.related.2 hv, fun y' hy' => (Rep.inj j).1 (h3 _ _ _ (R.related.1 hy') hv)⟩
    · intro x y hxy
      obtain ⟨u, hu, v, hv, hz⟩ := h1 _ (R.related.1 hxy)
      exact (R.mem _ _).2 ((ZFSet.pair_inj.1 hz).2 ▸ hv)
    · intro x x' y hx hx'
      exact (Rep.inj j).1 (h4 _ _ _ (R.related.1 hx) (R.related.1 hx'))
theorem Rep.le_iff (R : Rep V j E) {a b : M} : CardLE E a b ↔ Le V (j a).1 (j b).1 := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, (j f).2, R.isInjection.1 hf⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨f, rfl⟩ := Rep.surj j hf
    exact ⟨f, R.isInjection.2 h⟩
theorem Rep.subset (R : Rep V j E) {a b : M} : IsSubset E a b ↔ (j a).1 ⊆ (j b).1 := by
  constructor
  · intro h z hz
    obtain ⟨x, rfl, hx⟩ := R.elem hz
    exact (R.mem _ _).1 (h x hx)
  · exact fun h x hx => (R.mem _ _).2 (h ((R.mem _ _).1 hx))
theorem Rep.wo_iff (R : Rep V j E) {a : M} : Red.WO E a ↔ ZWO V (j a).1 := by
  constructor
  · rintro ⟨r, h1, h2, h3, h4⟩
    refine ⟨_, (j r).2, ?_, ?_, ?_, ?_⟩
    · intro u hu h
      obtain ⟨x, rfl, hx⟩ := R.elem hu
      exact h1 x hx (R.related.2 h)
    · intro u hu v hv w hw h h'
      obtain ⟨x, rfl, hx⟩ := R.elem hu
      obtain ⟨y, rfl, hy⟩ := R.elem hv
      obtain ⟨z, rfl, hz⟩ := R.elem hw
      exact R.related.1 (h2 x y z hx hy hz (R.related.2 h) (R.related.2 h'))
    · intro u hu v hv
      obtain ⟨x, rfl, hx⟩ := R.elem hu
      obtain ⟨y, rfl, hy⟩ := R.elem hv
      exact (h3 x y hx hy).imp R.related.1 (Or.imp (Rep.inj j).2 R.related.1)
    · rintro s hs hsx ⟨u, hu⟩
      obtain ⟨s, rfl⟩ := Rep.surj j hs
      obtain ⟨x, rfl, hx⟩ := R.elem hu
      obtain ⟨m, hm, hmin⟩ := h4 s (R.subset.2 hsx) ⟨x, hx⟩
      refine ⟨_, (R.mem _ _).1 hm, fun v hv => ?_⟩
      obtain ⟨y, rfl, hy⟩ := R.elem hv
      exact (hmin y hy).imp (Rep.inj j).2 R.related.1
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    obtain ⟨r, rfl⟩ := Rep.surj j hr
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · exact fun x hx h => h1 _ ((R.mem _ _).1 hx) (R.related.1 h)
    · exact fun x y z hx hy hz h h' => R.related.2 (h2 _ ((R.mem _ _).1 hx) _ ((R.mem _ _).1 hy)
        _ ((R.mem _ _).1 hz) (R.related.1 h) (R.related.1 h'))
    · exact fun x y hx hy => (h3 _ ((R.mem _ _).1 hx) _ ((R.mem _ _).1 hy)).imp R.related.2
        (Or.imp (Rep.inj j).1 R.related.2)
    · rintro s hs ⟨x, hx⟩
      obtain ⟨m, hm, hmin⟩ := h4 _ (j s).2 (R.subset.1 hs) ⟨_, (R.mem _ _).1 hx⟩
      obtain ⟨m', rfl, hm'⟩ := R.elem hm
      exact ⟨m', hm', fun y hy => (hmin _ ((R.mem _ _).1 hy)).imp (Rep.inj j).1 R.related.2⟩
end Transfer
section SetLevel
variable {V : Set ZFSet.{0}}
theorem rep_self (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) :
    Rep V (Equiv.refl V) (SymZF.Mem' (Equiv.refl V)) := ⟨hV, fun _ _ => Iff.rfl⟩
theorem le_refl (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V) {x : ZFSet.{0}}
    (hx : x ∈ V) : Le V x x :=
  (rep_self hV).le_iff.1 (Red.cardLE_refl (SymZF.models_of _ hZ) (⟨x, hx⟩ : V))
theorem le_trans (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V) {x y z : ZFSet.{0}}
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (h : Le V x y) (h' : Le V y z) : Le V x z :=
  (rep_self hV).le_iff.1 (Red.cardLE_trans (SymZF.models_of _ hZ)
    ((rep_self hV).le_iff (a := (⟨x, hx⟩ : V)) (b := (⟨y, hy⟩ : V)) |>.2 h)
    ((rep_self hV).le_iff (a := (⟨y, hy⟩ : V)) (b := (⟨z, hz⟩ : V)) |>.2 h'))
theorem le_of_subset (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V) {x y : ZFSet.{0}}
    (hx : x ∈ V) (hy : y ∈ V) (h : x ⊆ y) : Le V x y :=
  (rep_self hV).le_iff.1 (Red.cardLE_of_subset (SymZF.models_of _ hZ)
    ((rep_self hV).subset (a := (⟨x, hx⟩ : V)) (b := (⟨y, hy⟩ : V)) |>.2 h))
theorem zwo_down (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V) {x y : ZFSet.{0}}
    (hx : x ∈ V) (hy : y ∈ V) (hw : ZWO V y) (h : Le V x y) : ZWO V x :=
  (rep_self hV).wo_iff.1 (Red.wo_down (SymZF.models_of _ hZ)
    ((rep_self hV).wo_iff (a := (⟨y, hy⟩ : V)) |>.2 hw)
    ((rep_self hV).le_iff (a := (⟨x, hx⟩ : V)) (b := (⟨y, hy⟩ : V)) |>.2 h))
theorem zwo_total (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V) {x y : ZFSet.{0}}
    (hx : x ∈ V) (hy : y ∈ V) (h : ZWO V x) (h' : ZWO V y) : Le V x y ∨ Le V y x :=
  (Red.wo_total (SymZF.models_of _ hZ) ((rep_self hV).wo_iff (a := (⟨x, hx⟩ : V)) |>.2 h)
    ((rep_self hV).wo_iff (a := (⟨y, hy⟩ : V)) |>.2 h')).imp
    (rep_self hV).le_iff.1 (rep_self hV).le_iff.1
theorem zwo_surj (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V) {x y g : ZFSet.{0}}
    (hx : x ∈ V) (hy : y ∈ V) (hg : g ∈ V)
    (hfun : ∀ u ∈ x, ∀ v v', ZFSet.pair u v ∈ g → ZFSet.pair u v' ∈ g → v = v')
    (hsur : ∀ v ∈ y, ∃ u ∈ x, ZFSet.pair u v ∈ g) (h : ZWO V x) : ZWO V y := by
  have R := rep_self hV
  refine R.wo_iff.1 (Red.wo_surj (SymZF.models_of _ hZ) (a := (⟨x, hx⟩ : V)) (b := (⟨y, hy⟩ : V))
    (g := (⟨g, hg⟩ : V)) (R.wo_iff.2 h) ?_ ?_)
  · intro u v v' hu hv hv'
    exact Subtype.ext (hfun _ ((R.mem _ _).1 hu) _ _ (R.related.1 hv) (R.related.1 hv'))
  · intro v hv
    obtain ⟨u, hu, huv⟩ := hsur _ ((R.mem _ _).1 hv)
    exact ⟨⟨u, hV _ hx _ hu⟩, (R.mem _ _).2 hu, R.related.2 huv⟩
end SetLevel
structure ZData (V : Set ZFSet.{0}) (m r : ℕ) (l : Fin m → ℕ) where
  blk : Fin m → ZFSet.{0}
  k : ℕ → ZFSet.{0}
  t : ZFSet.{0}
  blk_mem : ∀ b, blk b ∈ V
  k_mem : ∀ i, k i ∈ V
  t_mem : t ∈ V
  kW : ∀ i, i < r → ZWO V (k i)
  tW : ZWO V t
  kt : ∀ i, i < r → Le V (k i) t
  kmono : ∀ i j, i ≤ j → j < r → Le V (k i) (k j)
  kstrict : ∀ i j, i < j → j < r → ¬ Le V (k j) (k i)
  bW : ∀ b, ¬ ZWO V (blk b)
  indep : ∀ b b', Le V (blk b) (blk b') → b = b'
  kV : ∀ b, ¬ Le V (k (l b)) (blk b)
  small : ∀ b, ∀ w ∈ V, ZWO V w → ¬ Le V (k (l b)) w → Le V w (blk b)
  min : ∀ X ∈ V, ¬ ZWO V X → (∃ b, Le V (blk b) X) ∨ Le V t X
  wild : ∀ (s : Finset ZFSet.{0}) (b : Fin m), (∀ X ∈ s, X ∈ V) →
    ∃ Y ∈ V, ∀ X ∈ s, ¬ Le V Y X ∧ (Le V X Y → Le V X (blk b))
  wildtop : ∀ s : Finset ZFSet.{0}, (∀ X ∈ s, X ∈ V) →
    ∃ U ∈ V, (∀ w ∈ V, ZWO V w → Le V w U → Le V w t) ∧
      ∀ X ∈ s, ¬ Le V U X ∧ (Le V X U → ZWO V X)
def ZData.toData {M : Type} {V : Set ZFSet.{0}} {j : M ≃ V} {E : M → M → Prop} {m r : ℕ}
    {l : Fin m → ℕ} (D : ZData V m r l) (R : Rep V j E) (hM : OMA.S_mo_82972.ModelsZF E)
    (hl : ∀ b, l b < r) : Core.Data M (CardLE E) (Fin m) r l where
  W := Red.WO E
  V b := j.symm ⟨D.blk b, D.blk_mem b⟩
  k i := j.symm ⟨D.k i, D.k_mem i⟩
  t := j.symm ⟨D.t, D.t_mem⟩
  refl := Red.cardLE_refl hM
  trans _ _ _ := Red.cardLE_trans hM
  bot := let ⟨e, he⟩ := hM.2.1; ⟨e, Red.cardLE_of_empty he⟩
  wtot _ _ := Red.wo_total hM
  wdown _ _ := Red.wo_down hM
  lr := hl
  kW i hi := by simpa only [R.wo_iff, Equiv.apply_symm_apply] using D.kW i hi
  tW := by simpa only [R.wo_iff, Equiv.apply_symm_apply] using D.tW
  kt i hi := by simpa only [R.le_iff, Equiv.apply_symm_apply] using D.kt i hi
  kmono i i' h hi := by simpa only [R.le_iff, Equiv.apply_symm_apply] using D.kmono i i' h hi
  kstrict i i' h hi := by simpa only [R.le_iff, Equiv.apply_symm_apply] using D.kstrict i i' h hi
  bW b := by simpa only [R.wo_iff, Equiv.apply_symm_apply] using D.bW b
  indep b b' := by simpa only [R.le_iff, Equiv.apply_symm_apply] using D.indep b b'
  kV b := by simpa only [R.le_iff, Equiv.apply_symm_apply] using D.kV b
  small b w := by
    simpa only [R.wo_iff, R.le_iff, Equiv.apply_symm_apply] using D.small b _ (j w).2
  min X := by
    simpa only [R.wo_iff, R.le_iff, Equiv.apply_symm_apply] using D.min _ (j X).2
  wild s b := by
    classical
    obtain ⟨Y, hY, h⟩ := D.wild (s.image fun a => (j a).1) b (by
      intro X hX
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hX
      exact (j a).2)
    refine ⟨j.symm ⟨Y, hY⟩, fun X hX => ?_⟩
    simpa only [R.le_iff, Equiv.apply_symm_apply] using h _ (Finset.mem_image_of_mem _ hX)
  wildtop s := by
    classical
    obtain ⟨U, hU, h1, h2⟩ := D.wildtop (s.image fun a => (j a).1) (by
      intro X hX
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hX
      exact (j a).2)
    refine ⟨j.symm ⟨U, hU⟩, fun w => ?_, fun X hX => ?_⟩
    · simpa only [R.wo_iff, R.le_iff, Equiv.apply_symm_apply] using h1 _ (j w).2
    · simpa only [R.wo_iff, R.le_iff, Equiv.apply_symm_apply] using
        h2 _ (Finset.mem_image_of_mem _ hX)
theorem main_of_ZData : (∀ (m r : ℕ) (l : Fin m → ℕ), 0 < m → (∀ b, l b < r) →
    ∃ V : Set ZFSet.{0}, V.Countable ∧ (∀ x ∈ V, ∀ y ∈ x, y ∈ V) ∧ SymZF.ModelsZF V ∧
      Nonempty (ZData V m r l)) → type_of% @OMA.S_mo_82972.main := by
  intro h
  refine Red.main_of_trunc ?_
  intro k F h1 h0 ⟨n, hn, hn1⟩
  obtain ⟨m, r, l, hl, hs⟩ := Core.exists_levels F h1 h0
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases (hs n).2 hn with h | ⟨i, _, h⟩
      · omega
      · rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty] at h
        omega
    · exact hm
  obtain ⟨V, hc, hV, hZ, ⟨D⟩⟩ := h m r l hm hl
  have := hc.to_subtype
  let j : Shrink.{0} V ≃ V := (equivShrink.{0} V).symm
  have hM : OMA.S_mo_82972.ModelsZF (SymZF.Mem' j) := SymZF.models_of j hZ
  exact ⟨Shrink.{0} V, SymZF.Mem' j, hM, fun n _ =>
    ((D.toData (j := j) ⟨hV, fun _ _ => Iff.rfl⟩ hM hl).spectrum n).trans (hs n)⟩
end Gate
namespace Grd
open SymZF Gate
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
theorem feq_chk (s s' : PSet.{0}) (p : Q) : FEq (chk s : Name Q) (chk s') p ↔ s.Equiv s' := by
  induction s generalizing s' p with
  | mk α A ih =>
    obtain ⟨β, B⟩ := s'
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · obtain ⟨q, _, j, _, h3⟩ := h1 a p le_rfl le_top
        exact ⟨j, (ih a _ _).1 h3⟩
      · obtain ⟨q, _, i, _, h3⟩ := h2 b p le_rfl le_top
        exact ⟨i, (ih i _ _).1 h3⟩
    · rintro ⟨h1, h2⟩
      refine (p1_FEq_def _ _ _).2 ⟨fun a q _ _ => ?_, fun b q _ _ => ?_⟩
      · obtain ⟨b, hb⟩ := h1 a
        exact ⟨q, le_rfl, b, le_top, (ih a _ _).2 hb⟩
      · obtain ⟨a, ha⟩ := h2 b
        exact ⟨q, le_rfl, a, le_top, (ih a _ _).2 ha⟩
theorem upr_inj {σ τ σ' τ' : Name Q} (h : upr σ τ = upr σ' τ') : σ = σ' ∧ τ = τ' := by
  simp only [upr, Name.mk.injEq, heq_eq_eq, true_and, and_true] at h
  exact ⟨congrFun h true, congrFun h false⟩
theorem pr_inj {σ τ σ' τ' : Name Q} (h : pr σ τ = pr σ' τ') : σ = σ' ∧ τ = τ' :=
  upr_inj (upr_inj h).2
def fam {X : Type} (a : X → Name Q) : Name Q := .mk X a (fun _ => ⊤)
def gname {X : Type} (a b : X → Name Q) : Name Q := fam (fun x => pr (a x) (b x))
def Dis {X : Type} (a : X → Name Q) : Prop := ∀ x x' p, FEq (a x) (a x') p → x = x'
theorem Dis.inj {X : Type} {a : X → Name Q} (h : Dis a) : Function.Injective a := fun x x' e =>
  h x x' ⊤ (e ▸ FEq.refl _ _)
structure Bas (N : Set (Name Q)) (G : Set Q) : Prop where
  filt : Filt G
  eq : ∀ x ∈ N, ∀ τ ∈ N, (val N G x = val N G τ ↔ ∃ p ∈ G, FEq x τ p)
  mem : ∀ x ∈ N, ∀ τ ∈ N, (val N G x ∈ val N G τ ↔ ∃ p ∈ G, FMem x τ p)
  prN : ∀ σ ∈ N, ∀ τ ∈ N, pr σ τ ∈ N
  prV : ∀ σ ∈ N, ∀ τ ∈ N, val N G (pr σ τ) = ZFSet.pair (val N G σ) (val N G τ)
  inv : ∀ σ τ : Name Q, pr σ τ ∈ N → σ ∈ N ∧ τ ∈ N
  ch : ∀ y ∈ N, ∀ a ∈ N, (∃ (j : y.I) (b : Name Q), y.c j = pr a b) →
    ∃ (j : y.I) (b : Name Q), y.c j = pr a b ∧ pr a b ∈ N
theorem ev_bas : Ev (fun (N : Set (Name Q)) (G : Set Q) => Bas N G) := by
  refine (Ev.filt.and (ev_eq.and (ev_mem.and (ev_upr_mem.and (ev_val_pr.and
    ((p1_sk (n := 1) (fun ρ y => ∃ τ, ρ 0 = pr y τ)).and
    ((p1_sk (n := 1) (fun ρ y => ∃ σ, ρ 0 = pr σ y)).and
    (p1_sk (n := 2) (fun ρ y => ∃ (j : (ρ 0).I) (b : Name Q), (ρ 0).c j = pr (ρ 1) b ∧
      y = pr (ρ 1) b))))))))).mono ?_
  rintro N G ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, fun σ hσ τ hτ => (h4 σ hσ τ hτ).2, h5, fun σ τ h => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, τ', h⟩ := h6 (fun _ => pr σ τ) (fun _ => h) ⟨σ, τ, rfl⟩
    rw [(pr_inj h).1]; exact hy
  · obtain ⟨y, hy, σ', h⟩ := h7 (fun _ => pr σ τ) (fun _ => h) ⟨τ, σ, rfl⟩
    rw [(pr_inj h).2]; exact hy
  · rintro y hy a ha ⟨j, b, h⟩
    have hN : ∀ i, (![y, a] : Fin 2 → Name Q) i ∈ N := by
      intro i; fin_cases i <;> assumption
    obtain ⟨z, hz, j', b', h9, rfl⟩ := h8 ![y, a] hN ⟨_, j, b, h, rfl⟩
    exact ⟨j', b', h9, hz⟩
section Basic
variable {N : Set (Name Q)} {G : Set Q} (B : Bas N G) {X : Type} {a b : X → Name Q}
include B
theorem Bas.mem_fam {z : ZFSet.{0}} : z ∈ val N G (fam a) ↔ ∃ x, a x ∈ N ∧ z = val N G (a x) := by
  rw [val_mem]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, B.filt.top, h⟩⟩
theorem Bas.dis (da : Dis a) {x x' : X} (h : a x ∈ N) (h' : a x' ∈ N)
    (e : val N G (a x) = val N G (a x')) : x = x' := by
  obtain ⟨p, _, hp⟩ := (B.eq _ h _ h').1 e
  exact da _ _ _ hp
theorem Bas.mem_gname {z : ZFSet.{0}} : z ∈ val N G (gname a b) ↔
    ∃ x, a x ∈ N ∧ b x ∈ N ∧ z = ZFSet.pair (val N G (a x)) (val N G (b x)) := by
  rw [gname, B.mem_fam]
  constructor
  · rintro ⟨x, h, rfl⟩
    obtain ⟨h1, h2⟩ := B.inv _ _ h
    exact ⟨x, h1, h2, B.prV _ h1 _ h2⟩
  · rintro ⟨x, h1, h2, rfl⟩
    exact ⟨x, B.prN _ h1 _ h2, (B.prV _ h1 _ h2).symm⟩
theorem Bas.pair_mem {u v : ZFSet.{0}} : ZFSet.pair u v ∈ val N G (gname a b) ↔
    ∃ x, a x ∈ N ∧ b x ∈ N ∧ u = val N G (a x) ∧ v = val N G (b x) := by
  rw [B.mem_gname]
  simp only [ZFSet.pair_inj]
theorem Bas.graph (da : Dis a) (hN : gname a b ∈ N) {x : X} (hx : a x ∈ N) : b x ∈ N := by
  obtain ⟨j, c, h1, h2⟩ := B.ch _ hN _ hx ⟨x, b x, rfl⟩
  have h3 := pr_inj (show pr (a j) (b j) = pr (a x) c from h1)
  have h4 : j = x := da.inj h3.1
  have h5 := (B.inv _ _ h2).2
  rw [← h3.2, h4] at h5
  exact h5
theorem Bas.zinj (da : Dis a) (db : Dis b) (hN : gname a b ∈ N) {A A' : ZFSet.{0}}
    (hA : ∀ u ∈ A, ∃ x, a x ∈ N ∧ u = val N G (a x)) (hA' : ∀ x, a x ∈ N → val N G (a x) ∈ A)
    (hB : ∀ x, b x ∈ N → val N G (b x) ∈ A') : ZInj (val N G (gname a b)) A A' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, h1, h2, h3⟩ := B.mem_gname.1 hz
    exact ⟨_, hA' x h1, _, hB x h2, h3⟩
  · intro u hu
    obtain ⟨x, h1, rfl⟩ := hA u hu
    exact ⟨_, B.pair_mem.2 ⟨x, h1, B.graph da hN h1, rfl, rfl⟩⟩
  · intro u v v' h h'
    obtain ⟨x, h1, h2, rfl, rfl⟩ := B.pair_mem.1 h
    obtain ⟨x', h1', h2', h3, rfl⟩ := B.pair_mem.1 h'
    rw [B.dis da h1 h1' h3]
  · intro u u' v h h'
    obtain ⟨x, h1, h2, rfl, rfl⟩ := B.pair_mem.1 h
    obtain ⟨x', h1', h2', rfl, h3⟩ := B.pair_mem.1 h'
    rw [B.dis db h2 h2' h3]
end Basic
noncomputable def gc {X : Type} (x : X) : Name Q := chk (Cloud.cd x)
noncomputable def gs (X : Type) : Name Q := fam (fun x : X => gc x)
theorem gc_dis {X : Type} : Dis (fun x : X => (gc x : Name Q)) := fun _ _ _ h =>
  Cloud.cd_inj (ZFSet.sound ((feq_chk _ _ _).1 h))
theorem Dis.comp {X X' : Type} {a : X' → Name Q} (h : Dis a) {i : X → X'}
    (hi : Function.Injective i) : Dis (fun x => a (i x)) := fun _ _ p e => hi (h _ _ p e)
theorem gc_HS (S : Supp Q) {X : Type} (x : X) : HS S (gc x : Name Q) := HS.chk S _
theorem gs_HS (S : Supp Q) (X : Type) : HS S (gs X : Name Q) := by
  refine HS.intro S.ne.some (fun g _ x => ⟨x, g.map_top, ?_⟩) (fun x => gc_HS S x)
  show SEq ((chk _).map g) (chk _)
  rw [map_chk]; exact SEq.refl _
theorem gname_HS (S : Supp Q) {X Y Z : Type} (f : Z → X) (h : Z → Y) :
    HS S (gname (fun z => (gc (f z) : Name Q)) (fun z => gc (h z))) := by
  refine HS.intro S.ne.some (fun g _ x => ⟨x, g.map_top, ?_⟩)
    (fun x => HS.pr (gc_HS S _) (gc_HS S _))
  show SEq ((pr (chk _) (chk _)).map g) (pr (chk _) (chk _))
  rw [map_pr, map_chk, map_chk]; exact SEq.refl _
theorem le_of_embedding (S : Supp Q) {X X' : Type} (i : X ↪ X') :
    Ev (fun (N : Set (Name Q)) G => Le (Vof S N G) (val N G (gs X)) (val N G (gs X'))) := by
  refine (ev_bas.and (Ev.const (gname (fun x : X => (gc x : Name Q)) (fun x => gc (i x))))).mono ?_
  rintro N G ⟨B, hN⟩
  refine ⟨_, ⟨_, hN, gname_HS S _ _, rfl⟩, B.zinj gc_dis (gc_dis.comp i.injective) hN ?_ ?_ ?_⟩
  · exact fun u hu => B.mem_fam.1 hu
  · exact fun x hx => B.mem_fam.2 ⟨x, hx, rfl⟩
  · exact fun x hx => B.mem_fam.2 ⟨i x, hx, rfl⟩
noncomputable def gr {X : Type} (R : X → X → Prop) : Name Q :=
  gname (fun z : {z : X × X // R z.1 z.2} => gc z.1.1) (fun z => gc z.1.2)
theorem Bas.mem_gr {N : Set (Name Q)} {G : Set Q} (B : Bas N G) {X : Type} (R : X → X → Prop)
    {x y : X} (hx : (gc x : Name Q) ∈ N) (hy : (gc y : Name Q) ∈ N) :
    ZFSet.pair (val N G (gc x)) (val N G (gc y)) ∈ val N G (gr R) ↔ R x y := by
  rw [gr, B.pair_mem]
  constructor
  · rintro ⟨⟨⟨x', y'⟩, h⟩, h1, h2, h3, h4⟩
    obtain rfl := B.dis gc_dis hx h1 h3
    obtain rfl := B.dis gc_dis hy h2 h4
    exact h
  · exact fun h => ⟨⟨(x, y), h⟩, hx, hy, rfl, rfl⟩
theorem zwo_of_gr (S : Supp Q) {X : Type} [LinearOrder X] [WellFoundedLT X]
    {N : Set (Name Q)} {G : Set Q} (B : Bas N G)
    (hN : gr (Q := Q) (fun x y : X => x < y) ∈ N) :
    ZWO (Vof S N G) (val N G (gs X)) := by
  refine ⟨_, ⟨_, hN, gname_HS S _ _, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := B.mem_fam.1 hu
    rw [B.mem_gr _ hx hx]
    exact lt_irrefl x
  · intro u hu v hv w hw
    obtain ⟨x, hx, rfl⟩ := B.mem_fam.1 hu
    obtain ⟨y, hy, rfl⟩ := B.mem_fam.1 hv
    obtain ⟨z, hz, rfl⟩ := B.mem_fam.1 hw
    rw [B.mem_gr _ hx hy, B.mem_gr _ hy hz, B.mem_gr _ hx hz]
    exact lt_trans
  · intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := B.mem_fam.1 hu
    obtain ⟨y, hy, rfl⟩ := B.mem_fam.1 hv
    rw [B.mem_gr _ hx hy, B.mem_gr _ hy hx]
    rcases lt_trichotomy x y with h | rfl | h
    · exact .inl h
    · exact .inr (.inl rfl)
    · exact .inr (.inr h)
  · rintro _ ⟨σ, hσ, _, rfl⟩ hs ⟨u, hu⟩
    obtain ⟨x₀, hx₀, rfl⟩ := B.mem_fam.1 (hs hu)
    let A := {x : X | (gc x : Name Q) ∈ N ∧ val N G (gc x) ∈ val N G σ}
    have hn : A.Nonempty := ⟨x₀, hx₀, hu⟩
    let x := WellFounded.min wellFounded_lt A hn
    have hx := (show x ∈ A from WellFounded.min_mem wellFounded_lt A hn).1
    have h1 := (show x ∈ A from WellFounded.min_mem wellFounded_lt A hn).2
    have h2 : ∀ y : X, (gc y : Name Q) ∈ N → val N G (gc y) ∈ val N G σ → x ≤ y :=
      fun y hy hz => le_of_not_gt (WellFounded.not_lt_min wellFounded_lt A ⟨hy,hz⟩)
    refine ⟨_, h1, fun v hv => ?_⟩
    obtain ⟨y, hy, rfl⟩ := B.mem_fam.1 (hs hv)
    rcases (h2 y hy hv).lt_or_eq with h | rfl
    · exact .inr ((B.mem_gr _ hx hy).2 h)
    · exact .inl rfl
theorem zwo_gs (S : Supp Q) (X : Type) :
    Ev (fun (N : Set (Name Q)) G => ZWO (Vof S N G) (val N G (gs X))) := by
  obtain ⟨_, _⟩ : ∃ _ : LinearOrder X, WellFoundedLT X := by
    first | exact exists_wellFoundedLT | exact exists_wellFoundedLT _ | exact Cardinal.exists_wellFoundedLT
  exact (ev_bas.and (Ev.const (gr (fun x y : X => x < y)))).mono fun _ _ h =>
    zwo_of_gr S h.1 h.2
def Dist (Q : Type 1) [PartialOrder Q] (X : Type) : Prop :=
  ∀ D : X → Q → Prop, (∀ x p, ∃ q ≤ p, D x q) → (∀ x p q, q ≤ p → D x p → D x q) →
    ∀ p, ∃ q ≤ p, ∀ x, D x q
theorem not_le (S : Supp Q) {X X' : Type} (hD : Dist Q X) (hX : ¬ Nonempty (X ↪ X'))
    (b : X' → Name Q) (w : X' → Q) :
    Ev (fun (N : Set (Name Q)) G => ¬ Le (Vof S N G) (val N G (gs X)) (val N G (.mk X' b w))) := by
  refine (ev_bas.and (((p1_dc (n := 1) (fun ρ q => ∃ x : X, ∀ r ≤ q, ∀ x' : X',
      ¬ FMem (pr (gc x) (b x')) (ρ 0) r)).and
    (p1_skg (n := 1) (fun q ρ y => ∃ x : X, y = gc x ∧ ∀ r ≤ q, ∀ x' : X',
      ¬ FMem (pr (gc x) (b x')) (ρ 0) r) (by
        rintro ρ y p q hq ⟨x, h1, h2⟩
        exact ⟨x, h1, fun r hr => h2 r (hr.trans hq)⟩))).and
    ((p1_dc (n := 1) (fun ρ q => ∃ (x y : X) (x' : X'), x ≠ y ∧
      FMem (pr (gc x) (b x')) (ρ 0) q ∧ FMem (pr (gc y) (b x')) (ρ 0) q)).and
    (p1_skg (n := 1) (fun q ρ z => ∃ (x y : X) (x' : X'), z = pr (gc x) (pr (gc y) (b x')) ∧ x ≠ y ∧
      FMem (pr (gc x) (b x')) (ρ 0) q ∧ FMem (pr (gc y) (b x')) (ρ 0) q) (by
        rintro ρ y p q hq ⟨x, y, x', h1, h2, h3, h4⟩
        exact ⟨x, y, x', h1, h2, h3.mono hq, h4.mono hq⟩))))).mono ?_
  rintro N G ⟨B, ⟨h1, h2⟩, h3, h4⟩ ⟨_, ⟨φ, hφ, _, rfl⟩, hf1, hf2, _, hf4⟩
  obtain ⟨p1, hp1, hE1⟩ : ∃ p ∈ G, ∀ q ≤ p, ∀ x : X, ∃ r ≤ q, ∃ x' : X',
      FMem (pr (gc x) (b x')) φ r := by
    obtain ⟨p, hp, h | h⟩ := h1 (fun _ => φ) (fun _ => hφ)
    · exfalso
      obtain ⟨q, hq, _, _, hy, x, rfl, h5⟩ := h2 p hp (fun _ => φ) (fun _ => hφ)
        (let ⟨x, hx⟩ := h; ⟨_, x, rfl, hx⟩)
      obtain ⟨v, hv⟩ := hf2 _ (B.mem_fam.2 ⟨x, hy, rfl⟩)
      obtain ⟨u', _, v', hv', e⟩ := hf1 _ hv
      obtain ⟨_, rfl⟩ := ZFSet.pair_inj.1 e
      obtain ⟨x', _, h6, rfl⟩ := (val_mem _ _ _ _).1 hv'
      have h6' : b x' ∈ N := h6
      have hv2 : ZFSet.pair (val N G (gc x)) (val N G (b x')) ∈ val N G φ := hv
      rw [← B.prV _ hy _ h6', B.mem _ (B.prN _ hy _ h6') _ hφ] at hv2
      obtain ⟨s, hs, h7⟩ := hv2
      obtain ⟨t, _, h8, h9⟩ := B.filt.dir q hq s hs
      exact h5 t h8 x' (h7.mono h9)
    · refine ⟨p, hp, fun q hq x => ?_⟩
      by_contra hcon
      exact h q hq ⟨x, fun r hr x' h5 => hcon ⟨r, hr, x', h5⟩⟩
  obtain ⟨p2, hp2, hE2⟩ : ∃ p ∈ G, ∀ q ≤ p, ∀ (x y : X) (x' : X'),
      FMem (pr (gc x) (b x')) φ q → FMem (pr (gc y) (b x')) φ q → x = y := by
    obtain ⟨p, hp, h | h⟩ := h3 (fun _ => φ) (fun _ => hφ)
    · exfalso
      obtain ⟨q, hq, _, _, hz, x, y, x', rfl, hne, h5, h6⟩ := h4 p hp (fun _ => φ) (fun _ => hφ)
        (let ⟨x, y, x', h⟩ := h; ⟨_, x, y, x', rfl, h⟩)
      obtain ⟨hx, hz⟩ := B.inv _ _ hz
      obtain ⟨hy, hb⟩ := B.inv _ _ hz
      have h7 := (B.mem _ (B.prN _ hx _ hb) _ hφ).2 ⟨q, hq, h5⟩
      have h8 := (B.mem _ (B.prN _ hy _ hb) _ hφ).2 ⟨q, hq, h6⟩
      rw [B.prV _ hx _ hb] at h7
      rw [B.prV _ hy _ hb] at h8
      exact hne (B.dis gc_dis hx hy (hf4 _ _ _ h7 h8))
    · refine ⟨p, hp, fun q hq x y x' h5 h6 => ?_⟩
      by_contra hne
      exact h q hq ⟨x, y, x', hne, h5, h6⟩
  obtain ⟨p, _, hpp1, hpp2⟩ := B.filt.dir p1 hp1 p2 hp2
  obtain ⟨q, hq, h⟩ := hD (fun x q => (∃ x' : X', FMem (pr (gc x) (b x')) φ q) ∨
      ∀ r ≤ q, ¬ r ≤ p) (by
    intro x q
    by_cases hc : ∃ r ≤ q, r ≤ p
    · obtain ⟨r, hr, hrp⟩ := hc
      obtain ⟨s, hs, h5⟩ := hE1 r (hrp.trans hpp1) x
      exact ⟨s, hs.trans hr, .inl h5⟩
    · exact ⟨q, le_rfl, .inr fun r hr h5 => hc ⟨r, hr, h5⟩⟩) (by
    rintro x q r hr (⟨x', h5⟩ | h5)
    · exact .inl ⟨x', h5.mono hr⟩
    · exact .inr fun s hs => h5 s (hs.trans hr)) p
  have h' : ∀ x : X, ∃ x' : X', FMem (pr (gc x) (b x')) φ q := fun x =>
    (h x).resolve_right fun h5 => h5 q le_rfl hq
  choose g hg using h'
  exact hX ⟨g, fun x y e => hE2 q (hq.trans hpp2) x y (g x) (hg x) (by rw [e]; exact hg y)⟩
theorem not_le_gs (S : Supp Q) {X X' : Type} (hD : Dist Q X) (hX : ¬ Nonempty (X ↪ X')) :
    Ev (fun (N : Set (Name Q)) G => ¬ Le (Vof S N G) (val N G (gs X)) (val N G (gs X'))) :=
  not_le S hD hX _ _
theorem subset_gs (S : Supp Q) {X Λ : Type} (hD : Dist Q X)
    (hX : ∀ A : Set X, Nonempty (X ↪ A) ∨ Nonempty (A ↪ Λ)) :
    Ev (fun (N : Set (Name Q)) G => ∀ s ∈ Vof S N G, s ⊆ val N G (gs X) →
      Le (Vof S N G) (val N G (gs X)) s ∨ Le (Vof S N G) s (val N G (gs Λ))) := by
  let Dc' : Name Q → Q → Prop := fun σ q => ∀ x : X, FMem (gc x) σ q ∨ ∀ r ≤ q, ¬ FMem (gc x) σ r
  have hmono : ∀ σ p q, q ≤ p → Dc' σ p → Dc' σ q := fun σ p q hq h x =>
    (h x).imp (fun h => h.mono hq) fun h r hr => h r (hr.trans hq)
  refine (ev_bas.and ((p1_dense (n := 1) (fun ρ q => Dc' (ρ 0) q)).and
    ((p1_skg (n := 1) (fun q ρ y => Dc' (ρ 0) q ∧ ∃ i : X ↪ X, (∀ x, FMem (gc (i x)) (ρ 0) q) ∧
      y = gname (fun x : X => gc x) (fun x => gc (i x))) (by
        rintro ρ y p q hq ⟨h1, i, h2, h3⟩
        exact ⟨hmono _ _ _ hq h1, i, fun x => (h2 x).mono hq, h3⟩)).and
    (p1_skg (n := 1) (fun q ρ y => Dc' (ρ 0) q ∧ ∃ (A : Set X) (i : A ↪ Λ),
      (∀ x ∈ A, FMem (gc x) (ρ 0) q) ∧ (∀ x ∉ A, ∀ r ≤ q, ¬ FMem (gc x) (ρ 0) r) ∧
      y = gname (fun x : A => gc x.1) (fun x => gc (i x))) (by
        rintro ρ y p q hq ⟨h1, A, i, h2, h3, h4⟩
        exact ⟨hmono _ _ _ hq h1, A, i, fun x hx => (h2 x hx).mono hq,
          fun x hx r hr => h3 x hx r (hr.trans hq), h4⟩))))).mono ?_
  rintro N G ⟨B, h1, h2, h3⟩ _ ⟨σ, hσ, _, rfl⟩ hs
  obtain ⟨q, hq, hd⟩ := h1 (fun _ => σ) (fun _ => hσ) ⟨⊤, B.filt.top, fun p _ => by
    refine hD (fun x q => FMem (gc x) σ q ∨ ∀ r ≤ q, ¬ FMem (gc x) σ r) (fun x p => ?_)
      (fun x p q hq h => h.imp (fun h => h.mono hq) fun h r hr => h r (hr.trans hq)) p
    by_cases hc : ∃ r ≤ p, FMem (gc x) σ r
    · obtain ⟨r, hr, h⟩ := hc
      exact ⟨r, hr, .inl h⟩
    · exact ⟨p, le_rfl, .inr fun r hr h => hc ⟨r, hr, h⟩⟩⟩
  let A : Set X := {x | FMem (gc x) σ q}
  have hA : ∀ x ∉ A, ∀ r ≤ q, ¬ FMem (gc x) σ r := fun x hx => (hd x).resolve_left hx
  rcases hX A with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · left
    obtain ⟨r, hr, _, y, hy, _, i, h4, rfl⟩ := h2 q hq (fun _ => σ) (fun _ => hσ)
      ⟨_, hd, i.trans (Function.Embedding.subtype _), fun x => (i x).2, rfl⟩
    refine ⟨_, ⟨_, hy, gname_HS S _ _, rfl⟩, B.zinj gc_dis (gc_dis.comp i.injective) hy ?_ ?_ ?_⟩
    · exact fun u hu => B.mem_fam.1 hu
    · exact fun x hx => B.mem_fam.2 ⟨x, hx, rfl⟩
    · exact fun x hx => (B.mem _ hx _ hσ).2 ⟨r, hr, h4 x⟩
  · right
    obtain ⟨r, hr, _, y, hy, _, A, i, h4, h5, rfl⟩ := h3 q hq (fun _ => σ) (fun _ => hσ)
      ⟨_, hd, A, i, fun x hx => hx, hA, rfl⟩
    refine ⟨_, ⟨_, hy, gname_HS S _ _, rfl⟩, B.zinj (gc_dis.comp Subtype.val_injective)
      (gc_dis.comp i.injective) hy ?_ ?_ ?_⟩
    · intro u hu
      obtain ⟨x, hx, rfl⟩ := B.mem_fam.1 (hs hu)
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      by_contra hxA
      obtain ⟨p, hp, h6⟩ := (B.mem _ hx _ hσ).1 hu
      obtain ⟨t, _, h7, h8⟩ := B.filt.dir r hr p hp
      exact h5 x hxA t h7 (h6.mono h8)
    · exact fun x hx => (B.mem _ hx _ hσ).2 ⟨r, hr, h4 x.1 x.2⟩
    · exact fun x hx => B.mem_fam.2 ⟨i x, hx, rfl⟩
theorem le_of_fam (S : Supp Q) {X X' : Type} {a : X → Name Q} {b : X' → Name Q} (da : Dis a)
    (db : Dis b) (i : X ↪ X') (hS : HS S (gname a (fun x => b (i x)))) :
    Ev (fun (N : Set (Name Q)) G => Le (Vof S N G) (val N G (fam a)) (val N G (fam b))) := by
  refine (ev_bas.and (Ev.const (gname a (fun x => b (i x))))).mono ?_
  rintro N G ⟨B, hN⟩
  refine ⟨_, ⟨_, hN, hS, rfl⟩, B.zinj da (db.comp i.injective) hN ?_ ?_ ?_⟩
  · exact fun u hu => B.mem_fam.1 hu
  · exact fun x hx => B.mem_fam.2 ⟨x, hx, rfl⟩
  · exact fun x hx => B.mem_fam.2 ⟨i x, hx, rfl⟩
theorem ev_gs_mem (S : Supp Q) (X : Type) :
    Ev (fun (N : Set (Name Q)) G => val N G (gs X) ∈ Vof S N G) :=
  (Ev.const (gs X)).mono fun _ _ h => ⟨_, h, gs_HS S X, rfl⟩
theorem dich {X Λ : Type} (h : Cardinal.mk X ≤ Order.succ (Cardinal.mk Λ)) (A : Set X) :
    Nonempty (X ↪ A) ∨ Nonempty (A ↪ Λ) := by
  rcases le_or_gt (Cardinal.mk X) (Cardinal.mk A) with h1 | h1
  · exact .inl ((Cardinal.le_def _ _).1 h1)
  · exact .inr ((Cardinal.le_def _ _).1 (Order.lt_succ_iff.1 (h1.trans_le h)))
theorem ev_alephs (S : Supp Q) (r : ℕ) (K : ℕ → Type) (T : Type)
    (hT : ∀ i, i < r → Nonempty (K i ↪ T)) (hK : ∀ i j, i ≤ j → j < r → Nonempty (K i ↪ K j))
    (hK' : ∀ i j, i < j → j < r → ¬ Nonempty (K j ↪ K i)) (hD : ∀ i, i < r → Dist Q (K i)) :
    Ev (fun (N : Set (Name Q)) G => (∀ i, val N G (gs (K i)) ∈ Vof S N G) ∧
      val N G (gs T) ∈ Vof S N G ∧ (∀ i, ZWO (Vof S N G) (val N G (gs (K i)))) ∧
      ZWO (Vof S N G) (val N G (gs T)) ∧
      (∀ i, i < r → Le (Vof S N G) (val N G (gs (K i))) (val N G (gs T))) ∧
      (∀ i j, i ≤ j → j < r → Le (Vof S N G) (val N G (gs (K i))) (val N G (gs (K j)))) ∧
      ∀ i j, i < j → j < r → ¬ Le (Vof S N G) (val N G (gs (K j))) (val N G (gs (K i)))) :=
  (Ev.all fun i => ev_gs_mem S (K i)).and ((ev_gs_mem S T).and
    ((Ev.all fun i => zwo_gs S (K i)).and ((zwo_gs S T).and
    ((Ev.all fun i => Ev.all fun h => le_of_embedding S (hT i h).some).and
    ((Ev.all fun i => Ev.all fun j => Ev.all fun h => Ev.all fun h' =>
      le_of_embedding S (hK i j h h').some).and
    (Ev.all fun i => Ev.all fun j => Ev.all fun h => Ev.all fun h' =>
      not_le_gs S (hD j h') (hK' i j h h')))))))
end Grd
namespace Red
open OMA.S_mo_82972 hiding main
theorem exists_range {M : Type*} {E : M → M → Prop} (hM : ModelsZF E) {a b : M}
    (h : CardLE E a b) : ∃ s, IsSubset E s b ∧ CardLE E a s ∧ CardLE E s a := by
  obtain ⟨f, hf⟩ := h
  have h1 : Defn E (fun x y => Related E f x y) := by
    refine defn_of_enc (n := 1) (P := fun w => Related E (w 2) (w 0) (w 1)) ?_ ![f]
    unfold Related IsOrderedPair IsPair
    repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff | apply enc_and |
      apply enc_all | apply enc_ex
  have h2 : Defn E (fun y x => Related E f x y) := by
    refine defn_of_enc (n := 1) (P := fun w => Related E (w 2) (w 1) (w 0)) ?_ ![f]
    unfold Related IsOrderedPair IsPair
    repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff | apply enc_and |
      apply enc_all | apply enc_ex
  obtain ⟨s, hs⟩ := image_exists hM h1 a hf.1.2
  refine ⟨s, ?_, ⟨f, hf.1, fun x y h => (hs y).2 ⟨x, inj_dom hf h, h⟩, hf.2.2⟩, ?_⟩
  · intro y hy
    obtain ⟨x, _, h⟩ := (hs y).1 hy
    exact hf.2.1 x y h
  · refine (exists_injection hM h2 (a := s) (b := a) ?_ ?_ ?_).imp fun _ h => h.1
    · intro y hy
      exact (hs y).1 hy
    · exact fun y x x' _ h h' => hf.2.2 _ _ _ h h'
    · exact fun y y' x _ _ h h' => inj_fun hf h h'
end Red
namespace Gate
theorem exists_range {V : Set ZFSet.{0}} (hV : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hZ : SymZF.ModelsZF V)
    {x y : ZFSet.{0}} (hx : x ∈ V) (hy : y ∈ V) (h : Le V x y) :
    ∃ s ∈ V, s ⊆ y ∧ Le V x s ∧ Le V s x := by
  have R := rep_self hV
  obtain ⟨s, h1, h2, h3⟩ := Red.exists_range (SymZF.models_of _ hZ) (a := (⟨x, hx⟩ : V))
    (b := (⟨y, hy⟩ : V)) (R.le_iff.2 h)
  exact ⟨s.1, s.2, R.subset.1 h1, R.le_iff.1 h2, R.le_iff.1 h3⟩
end Gate
namespace Grd
open SymZF Gate
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
omit [OrderTop Q] in
theorem Vof_tr (S : Supp Q) (N : Set (Name Q)) (G : Set Q) :
    ∀ x ∈ Vof S N G, ∀ y ∈ x, y ∈ Vof S N G := fun _ hx _ hy => Vof_transitive S N G hx hy
theorem small_gs (S : Supp Q) (hZ : Ev (fun N G => ModelsZF (Vof S N G))) {X Λ : Type}
    (hD : Dist Q X) (hX : ∀ A : Set X, Nonempty (X ↪ A) ∨ Nonempty (A ↪ Λ)) :
    Ev (fun (N : Set (Name Q)) G => ∀ w ∈ Vof S N G, ZWO (Vof S N G) w →
      ¬ Le (Vof S N G) (val N G (gs X)) w → Le (Vof S N G) w (val N G (gs Λ))) := by
  refine (hZ.and ((ev_gs_mem S X).and ((ev_gs_mem S Λ).and
    ((zwo_gs S X).and (subset_gs S hD hX))))).mono ?_
  rintro N G ⟨hZ, hx, hl, hwo, hsub⟩ w hw hww hn
  have hV := Vof_tr S N G
  have h1 := (zwo_total hV hZ hw hx hww hwo).resolve_right hn
  obtain ⟨s, hs, h2, h3, h4⟩ := exists_range hV hZ hw hx h1
  rcases hsub s hs h2 with h5 | h5
  · exact (hn (Gate.le_trans hV hZ hx hs hw h5 h4)).elim
  · exact Gate.le_trans hV hZ hw hs hl h3 h5
theorem small_blk (S : Supp Q) (hZ : Ev (fun N G => ModelsZF (Vof S N G))) {X Λ : Type}
    (hD : Dist Q X) (hX : Cardinal.mk X ≤ Order.succ (Cardinal.mk Λ)) {β : Name Q} (hβ : HS S β)
    (hl : Ev (fun N G => Le (Vof S N G) (val N G (gs Λ)) (val N G β))) :
    Ev (fun (N : Set (Name Q)) G => ∀ w ∈ Vof S N G, ZWO (Vof S N G) w →
      ¬ Le (Vof S N G) (val N G (gs X)) w → Le (Vof S N G) w (val N G β)) := by
  refine (hZ.and ((Ev.const β).and ((ev_gs_mem S Λ).and (hl.and
    (small_gs S hZ hD (dich hX)))))).mono ?_
  rintro N G ⟨hZ, hb, hΛ, h1, h2⟩ w hw hww hn
  exact Gate.le_trans (Vof_tr S N G) hZ hw hΛ ⟨_, hb, hβ, rfl⟩ (h2 w hw hww hn) h1
end Grd
namespace Asm
open Cardinal SymZF Grd
theorem zwo_iff {V : Set ZFSet.{0}} {x : ZFSet.{0}} : Gate.ZWO V x ↔ ∃ r ∈ V, Gate.IsWO V r x := Iff.rfl
variable (p : Conc.Par)
noncomputable abbrev S : Supp (Cloud.Q (Conc.Y p)) := Cloud.SS (Conc.sup p)
theorem cts : Cloud.Cts (Conc.sup p) := by
  rintro (_ | α) a
  · obtain ⟨b, v⟩ : Σ b : Fin p.m, Alg.V (p.F b) := a
    obtain ⟨n, hn⟩ := Alg.exists_P v
    exact ⟨((n, ∅) : ℕ × Finset (Conc.Tp p)), Conc.fix_none_of p hn⟩
  · obtain ⟨b, q, t⟩ : Σ b : Fin p.m, ℕ × Conc.G p b := a
    exact ⟨((0, {⟨α, b, q, t⟩}) : ℕ × Finset (Conc.Tp p)),
      Conc.fix_some_of p (t' := t) (Finset.mem_singleton_self _) (fun g _ => by
        rw [mul_inv_cancel, mul_one, one_mul])⟩
noncomputable def el (b : Fin p.m) (v : Alg.V (p.F b)) : Name (Cloud.Q (Conc.Y p)) :=
  Cloud.cl (Y := Conc.Y p) none (show Conc.At p none from ⟨b, v⟩)
noncomputable def blk (b : Fin p.m) : Name (Cloud.Q (Conc.Y p)) :=
  .mk (Alg.V (p.F b)) (fun v => el p b v) (fun _ => ⊤)
theorem cl_ne {Y : Cloud.Sys} {b : Y.L} {a a' : Y.A b} {q : Cloud.Q Y}
    (h : FEq (Cloud.cl b a) (Cloud.cl b a') q) : a = a' := by
  by_contra hne
  have := Y.inf b
  obtain ⟨ξ⟩ : Nonempty (Y.T b) := inferInstance
  obtain ⟨r, _, ξ', _, h1⟩ := ((p1_FEq_def _ _ _).1 h).1 ξ q le_rfl le_top
  exact Cloud.co_ne (fun e => hne (congrArg Prod.fst e)) r h1
theorem el_dis (b : Fin p.m) : Dis (el p b) := fun _ _ _ h =>
  Conc.sigma_inj p (cl_ne h)
theorem el_HS (b : Fin p.m) (v : Alg.V (p.F b)) : HS (S p) (el p b v) :=
  Cloud.cl_HS (Conc.sup p) (cts p) none _
theorem blk_HS (b : Fin p.m) : HS (S p) (blk p b) := by
  letI := (Conc.Y p).grp
  letI := (Conc.Y p).act
  refine HS.intro (S := S p) (S p).ne.some ?_ (fun v => el_HS p b v)
  rintro f ⟨g, hg, π, hπ, rfl⟩ (v : Alg.V (p.F b))
  refine ⟨(g.1 b • v : Alg.V (p.F b)), (Cloud.au g π).map_top, ?_⟩
  exact Cloud.map_cl g π none (show Conc.At p none from ⟨b, v⟩)
def K (i : ℕ) : Type := (ℵ_ ((i + 1 : ℕ) : Ordinal.{0}) : Cardinal.{0}).out
def T (r : ℕ) : Type := (ℵ_ (r : Ordinal.{0}) : Cardinal.{0}).out
theorem mk_K (i : ℕ) : #(K i) = ℵ_ ((i + 1 : ℕ) : Ordinal.{0}) := mk_out _
theorem mk_T (r : ℕ) : #(T r) = ℵ_ (r : Ordinal.{0}) := mk_out _
theorem dist {X : Type} (hX : #X ≤ ℵ_ (p.r : Ordinal.{0})) : Dist (Cloud.Q (Conc.Y p)) X :=
  fun D h h' q => Cloud.fuse (Conc.sup p) hX D h h' q
theorem dist_K {i : ℕ} (hi : i < p.r) : Dist (Cloud.Q (Conc.Y p)) (K i) :=
  dist p ((mk_K i).trans_le (aleph_le_aleph.2 (by exact_mod_cast hi)))
theorem hZ : Ev (fun N G => ModelsZF (Vof (S p) N G)) := Cloud.ev_ZF (Conc.sup p) (Conc.grow p)
theorem alephs : Ev (fun (N : Set (Name (Cloud.Q (Conc.Y p)))) G =>
    (∀ i, val N G (gs (K i)) ∈ Vof (S p) N G) ∧
      val N G (gs (T p.r)) ∈ Vof (S p) N G ∧
      (∀ i, Gate.ZWO (Vof (S p) N G) (val N G (gs (K i)))) ∧
      Gate.ZWO (Vof (S p) N G) (val N G (gs (T p.r))) ∧
      (∀ i, i < p.r → Gate.Le (Vof (S p) N G) (val N G (gs (K i))) (val N G (gs (T p.r)))) ∧
      (∀ i j, i ≤ j → j < p.r →
        Gate.Le (Vof (S p) N G) (val N G (gs (K i))) (val N G (gs (K j)))) ∧
      ∀ i j, i < j → j < p.r →
        ¬ Gate.Le (Vof (S p) N G) (val N G (gs (K j))) (val N G (gs (K i)))) := by
  refine ev_alephs (S p) p.r K (T p.r) (fun i hi => ?_) (fun i j h _ => ?_) (fun i j h _ => ?_)
    (fun i hi => dist_K p hi)
  · rw [← Cardinal.le_def, mk_K, mk_T]
    exact aleph_le_aleph.2 (by exact_mod_cast hi)
  · rw [← Cardinal.le_def, mk_K, mk_K]
    exact aleph_le_aleph.2 (by exact_mod_cast Nat.succ_le_succ h)
  · rw [← Cardinal.le_def, mk_K, mk_K, _root_.not_le]
    exact aleph_lt_aleph.2 (by exact_mod_cast Nat.succ_lt_succ h)
noncomputable def line (b : Fin p.m) : p.F b ↪ Alg.V (p.F b) :=
  ⟨fun c => Finsupp.single (0, true) c, Finsupp.single_injective _⟩
theorem line_mem (b : Fin p.m) (c : p.F b) : line p b c ∈ Alg.P 1 := by
  intro i hi
  show (Finsupp.single ((0, true) : ℕ × Bool) c) i = 0
  rw [Finsupp.single_apply, if_neg]
  rintro rfl
  exact absurd hi (by decide)
theorem line_fix (b : Fin p.m) (x : p.F b) {g : Conc.Gr p} (hg : g.1 ∈ Alg.K 1)
    (π : ∀ b, (Conc.Y p).A b → Equiv.Perm ((Conc.Y p).T b)) :
    SEq ((el p b (line p b x)).map (Cloud.au (Y := Conc.Y p) g π)) (el p b (line p b x)) := by
  have e : g.1 b • line p b x = line p b x := Alg.H_fix_P (Alg.mem_K.1 hg b) (line_mem p b x)
  have h : SEq ((el p b (line p b x)).map (Cloud.au (Y := Conc.Y p) g π)) (el p b (g.1 b • line p b x)) :=
    Cloud.map_cl (Y := Conc.Y p) g π none (show Conc.At p none from ⟨b, line p b x⟩)
  exact Eq.mp (congrArg (fun w => SEq ((el p b (line p b x)).map (Cloud.au (Y := Conc.Y p) g π)) (el p b w)) e) h
theorem field_le (b : Fin p.m) : Ev (fun N G =>
    Gate.Le (Vof (S p) N G) (val N G (gs (p.F b))) (val N G (blk p b))) := by
  refine le_of_fam (S p) (a := fun x : p.F b => gc x) (b := el p b) gc_dis (el_dis p b) (line p b) ?_
  letI := (Conc.Y p).grp
  letI := (Conc.Y p).act
  refine HS.intro (S := S p) (⟨((1, ∅) : ℕ × Finset (Conc.Tp p)),
    ⟨∅, by rw [mk_eq_zero]; exact bot_le⟩⟩ : (Conc.sup p).DA × _) ?_
    (fun x => HS.pr (gc_HS (S p) x) (el_HS p b _))
  rintro f ⟨g, hg, π, -, rfl⟩ (x : p.F b)
  refine ⟨x, (Cloud.au g π).map_top, ?_⟩
  show SEq ((pr (gc x) (el p b (line p b x))).map (Cloud.au g π)) (pr (gc x) (el p b (line p b x)))
  rw [map_pr]
  refine SEq.pr ?_ ?_
  · show SEq ((chk _).map _) (chk _)
    rw [map_chk]; exact SEq.refl _
  · exact line_fix p b x hg.1 π
theorem kV (b : Fin p.m) : Ev (fun N G =>
    ¬ Gate.Le (Vof (S p) N G) (val N G (gs (K (p.l b)))) (val N G (blk p b))) := by
  refine not_le (S p) (dist_K p (p.hl b)) ?_ _ _
  rw [← Cardinal.le_def, mk_K, Alg.card_V, p.card b, _root_.not_le]
  exact aleph_lt_aleph.2 (by exact_mod_cast Nat.lt_succ_self _)
theorem small (b : Fin p.m) : Ev (fun N G => ∀ w ∈ Vof (S p) N G, Gate.ZWO (Vof (S p) N G) w →
    ¬ Gate.Le (Vof (S p) N G) (val N G (gs (K (p.l b)))) w →
      Gate.Le (Vof (S p) N G) w (val N G (blk p b))) := by
  refine small_blk (S p) (hZ p) (dist_K p (p.hl b)) ?_ (blk_HS p b) (field_le p b)
  rw [mk_K, p.card b, succ_aleph]
  exact aleph_le_aleph.2 (Nat.cast_succ _).le
def HBW : Prop := Ev (fun N G => ∀ b, ¬ Gate.ZWO (Vof (S p) N G) (val N G (blk p b)))
def HIndep : Prop := Ev (fun N G => ∀ b b',
  Gate.Le (Vof (S p) N G) (val N G (blk p b)) (val N G (blk p b')) → b = b')
def HMin : Prop := Ev (fun N G => ∀ X ∈ Vof (S p) N G, ¬ Gate.ZWO (Vof (S p) N G) X →
  (∃ b, Gate.Le (Vof (S p) N G) (val N G (blk p b)) X) ∨
    Gate.Le (Vof (S p) N G) (val N G (gs (T p.r))) X)
def HWild : Prop := Ev (fun N G => ∀ (s : Finset ZFSet.{0}) (b : Fin p.m),
  (∀ X ∈ s, X ∈ Vof (S p) N G) → ∃ Y ∈ Vof (S p) N G, ∀ X ∈ s, ¬ Gate.Le (Vof (S p) N G) Y X ∧
    (Gate.Le (Vof (S p) N G) X Y → Gate.Le (Vof (S p) N G) X (val N G (blk p b))))
def HWildtop : Prop := Ev (fun N G => ∀ s : Finset ZFSet.{0},
  (∀ X ∈ s, X ∈ Vof (S p) N G) → ∃ U ∈ Vof (S p) N G,
    (∀ w ∈ Vof (S p) N G, Gate.ZWO (Vof (S p) N G) w → Gate.Le (Vof (S p) N G) w U →
      Gate.Le (Vof (S p) N G) w (val N G (gs (T p.r)))) ∧
    ∀ X ∈ s, ¬ Gate.Le (Vof (S p) N G) U X ∧
      (Gate.Le (Vof (S p) N G) X U → Gate.ZWO (Vof (S p) N G) X))
theorem zdata (h_bW : HBW p) (h_indep : HIndep p) (h_min : HMin p) (h_wild : HWild p)
    (h_wildtop : HWildtop p) :
    Ev (fun N G => Nonempty (Gate.ZData (Vof (S p) N G) p.m p.r p.l)) := by
  refine ((alephs p).and ((Ev.all fun b => Ev.const (blk p b)).and ((Ev.all fun b => kV p b).and
    ((Ev.all fun b => small p b).and (h_bW.and (h_indep.and (h_min.and
      (h_wild.and h_wildtop)))))))).mono ?_
  rintro N G ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩
  exact ⟨{
    blk := fun b => val N G (blk p b)
    k := fun i => val N G (gs (K i))
    t := val N G (gs (T p.r))
    blk_mem := fun b => ⟨_, b1 b, blk_HS p b, rfl⟩
    k_mem := a1
    t_mem := a2
    kW := fun i _ => a3 i
    tW := a4
    kt := a5
    kmono := a6
    kstrict := a7
    bW := b4
    indep := b5
    kV := b2
    small := b3
    min := b6
    wild := b7
    wildtop := b8 }⟩
end Asm
namespace SymZF
open Gate Formula
section wo1
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
theorem ev_wo' (S : Supp Q) (hZ : Ev (fun N G => ModelsZF (Vof S N G))) :
    Ev (fun N G => ∀ f w r d : Name Q, (f ∈ N ∧ HS S f) → (w ∈ N ∧ HS S w) → (r ∈ N ∧ HS S r) →
      (d ∈ N ∧ HS S d) → IsWO (Vof S N G) (val N G r) (val N G w) →
      (∀ u v v', ZFSet.pair u v ∈ val N G f → ZFSet.pair u v' ∈ val N G f → v = v') →
      (∀ v, v ∉ val N G d → (∃ m ∈ val N G w, ZFSet.pair m v ∈ val N G f) →
        ∃ τ ∈ N, HS S τ ∧ v = val N G τ ∧
        ∀ q : Q, ∃ h ∈ S.G, (SEq (f.map h) f ∧ SEq (w.map h) w ∧ SEq (r.map h) r ∧
          SEq (d.map h) d ∧ ∀ p, ¬ FEq τ (τ.map h) p) ∧ ∃ s ≤ q, s ≤ h q) →
      ∀ m ∈ val N G w, ∀ v, ZFSet.pair m v ∈ val N G f → v ∈ val N G d) := by
  have h1 := ev_sym S minF (fun l h => ∃ f w r d τ, l = [f, w, r, d, τ] ∧ SEq (f.map h) f ∧
    SEq (w.map h) w ∧ SEq (r.map h) r ∧ SEq (d.map h) d ∧ ∀ p, ¬ FEq τ (τ.map h) p)
  refine (hZ.and (Ev.filt.and (ev_eq.and h1))).mono ?_
  rintro N G ⟨hZ, hG, hE, h1⟩ f w r d hf hw hr hd ⟨i1, i2, i3, i4⟩ hfun hmove m0 hm0 v0 hv0
  have hV := Vof_transitive S N G
  have mem : ∀ {τ : Name Q}, τ ∈ N ∧ HS S τ → val N G τ ∈ Vof S N G := fun h => ⟨_, h.1, h.2, rfl⟩
  by_contra hcon
  have hpV : ∀ {x v}, ZFSet.pair x v ∈ val N G f → v ∈ Vof S N G := by
    intro x v h
    have h2 := hV (mem hf) h
    have h3 : ({x, v} : ZFSet.{0}) ∈ Vof S N G := hV h2 (ZFSet.mem_pair.2 (Or.inr rfl))
    exact hV h3 (ZFSet.mem_pair.2 (Or.inr rfl))
  obtain ⟨s, hs, h2⟩ := sep_out hV hZ (mem hf) (mem hw) (mem hd)
  obtain ⟨m, hm, hmin⟩ := i4 s hs (fun x hx => ((h2 x).1 hx).1)
    ⟨m0, (h2 _).2 ⟨hm0, v0, hpV hv0, hv0, hcon⟩⟩
  obtain ⟨hmw, v, hvV, hmv, hvd⟩ := (h2 m).1 hm
  obtain ⟨μ, hμ, hμS, rfl⟩ := hV (mem hw) hmw
  obtain ⟨τ, hτ, hτS, rfl, hmove'⟩ := hmove v hvd ⟨_, hmw, hmv⟩
  let ρ : Fin 6 → Name Q := ![f, w, r, d, μ, τ]
  have hρ : ∀ i, ρ i ∈ N ∧ HS S (ρ i) := by
    intro i; fin_cases i
    exacts [hf, hw, hr, hd, ⟨hμ, hμS⟩, ⟨hτ, hτS⟩]
  have hρV : ∀ i, val N G (ρ i) ∈ Vof S N G := fun i => mem (hρ i)
  have hsat : Sat (Vof S N G) minF (fun i => val N G (ρ i)) := by
    refine (sat_minF hV hρV).2 ⟨hmw, hmv, hvd, fun x hx v hv hxw hxv hvd => ?_⟩
    exact hmin x ((h2 x).2 ⟨hxw, v, hv, hxv, hvd⟩)
  obtain ⟨h, hh, ⟨f', w', r', d', τ', hl, k1, k2, k3, k4, k5⟩, ρ', hρ', hm', hsat'⟩ :=
    h1 ρ hρ [f, w, r, d, τ] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hf.1, hw.1, hr.1, hd.1, hτ⟩) hsat (fun q => by
      obtain ⟨h, hh, h3, h4⟩ := hmove' q
      exact ⟨h, hh, ⟨f, w, r, d, τ, rfl, h3⟩, h4⟩)
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
  have hsame : ∀ i : Fin 6, SEq ((ρ i).map h) (ρ i) → val N G (ρ' i) = val N G (ρ i) := by
    intro i hi
    refine (hE _ (hρ' i).1 _ (hρ i).1).2 ⟨⊤, hG.top, ?_⟩
    rw [hm' i]; exact hi.feq _
  have e0 := hsame 0 k1
  have e1 := hsame 1 k2
  have e2 := hsame 2 k3
  have e3 := hsame 3 k4
  obtain ⟨j1, j2, j3, j4⟩ := (sat_minF hV fun i => mem (hρ' i)).1 hsat'
  obtain ⟨-, -, -, j5⟩ := (sat_minF hV hρV).1 hsat
  rw [e0] at j2 j4
  rw [e1] at j1 j4
  rw [e2] at j4
  rw [e3] at j3 j4
  have hmm : val N G (ρ 4) = val N G (ρ' 4) := by
    rcases j5 _ (mem (hρ' 4)) _ (mem (hρ' 5)) j1 j2 j3 with h5 | h5
    · exact h5
    · rcases j4 _ (hρV 4) _ (hρV 5) hmw hmv hvd with h6 | h6
      · exact h6.symm
      · exact (i1 _ hmw (i2 _ hmw _ j1 _ hmw h5 h6)).elim
  rw [← hmm] at j2
  have h7 : val N G (ρ 5) = val N G (ρ' 5) := hfun _ _ _ hmv j2
  obtain ⟨p, -, hp⟩ := (hE _ hτ _ (hρ' 5).1).1 h7
  rw [hm' 5] at hp
  exact k5 p hp
end wo1
end SymZF
namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
theorem cmp (Λ : Set Y.L) (g : Y.Gp) (hΛ : letI := Y.act; ∀ b ∉ Λ, ∀ a : Y.A b, g • a = a)
    (d : Z.DA) (hg : letI := Y.grp; g ∈ Z.HA d) (C : Set (Pt Y)) (hC : #C ≤ lift.{1} Z.mu)
    (P : Set (K Y)) (hP : P ∈ (J Y).S) (q : Q Y) :
    ∃ π : ∀ b, Y.A b → Equiv.Perm (Y.T b), Kp Z d C π ∧ (∀ b ∉ Λ, ∀ a, π b a = Equiv.refl _) ∧
      (∀ b ∈ Λ, ∀ a ξ η, (⟨b, a, ξ, η⟩ : K Y) ∈ P → ¬ ((⟨b, a, ξ⟩ : Pt Y) ∈ C ∧ Fx Z d a) →
        mv Y g π ⟨b, a, ξ, η⟩ ∉ P) ∧ ∃ s ≤ q, s ≤ au g π q := by
  classical
  letI := Y.grp
  letI := Y.act
  let C0 : ∀ b, Y.A b → Set (Y.T b) := fun b a => {ξ | (⟨b, a, ξ⟩ : Pt Y) ∈ C ∧ Fx Z d a}
  have hC0 : ∀ b a, #(C0 b a) < #(Y.T b) := by
    intro b a
    refine lt_of_le_of_lt ?_ (Z.lt b)
    rw [← lift_le.{1}]
    refine le_trans ?_ hC
    have h := lift_mk_le_lift_mk_of_injective (f := fun ξ : C0 b a => (⟨⟨b, a, ξ.1⟩, ξ.2.1⟩ : C)) (by
      intro ξ ξ' h
      have h' := congrArg Subtype.val h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h'
      exact Subtype.ext h')
    simpa using h
  obtain ⟨π, h1, h2⟩ := exists_move Y g C0 hC0 ((J Y).union _ _ hP q.2) ((J Y).union _ _ hP q.2)
  let π' : ∀ b, Y.A b → Equiv.Perm (Y.T b) := fun b a => if b ∈ Λ then π b a else Equiv.refl _
  have hin : ∀ b ∈ Λ, ∀ a, π' b a = π b a := fun b hb a => if_pos hb
  have hout : ∀ b ∉ Λ, ∀ a, π' b a = Equiv.refl _ := fun b hb a => if_neg hb
  have hmv : ∀ b ∈ Λ, ∀ a ξ η, mv Y g π' ⟨b, a, ξ, η⟩ = mv Y g π ⟨b, a, ξ, η⟩ := by
    intro b hb a ξ η
    show (⟨b, g • a, π' b a ξ, η⟩ : K Y) = ⟨b, g • a, π b a ξ, η⟩
    rw [hin b hb]
  refine ⟨π', ?_, hout, ?_, ?_⟩
  · intro b a ξ hc hf
    by_cases hb : b ∈ Λ
    · rw [hin b hb]; exact h1 b a ξ ⟨hc, hf⟩
    · rw [hout b hb]; rfl
  · intro b hb a ξ η hp hn hq
    rw [hmv b hb] at hq
    exact h2 b a ξ η (Or.inl hp) hn (Or.inl hq)
  · have hag := PF.act_agree (mv_pres Y g π') (B := {x | mv Y g π' x = x}) (p := q) (q := q)
      (fun x hx => hx) (PF.Cd.le_res _ _) (by
      rintro ⟨b, a, ξ, η⟩ hx hB
      by_cases hb : b ∈ Λ
      · rw [hmv b hb]
        refine fun hq => h2 b a ξ η (Or.inr hx) ?_ (Or.inr hq)
        intro hc
        apply hB
        show mv Y g π' _ = _
        rw [hmv b hb]
        show (⟨b, g • a, π b a ξ, η⟩ : K Y) = ⟨b, a, ξ, η⟩
        rw [h1 b a ξ hc, hc.2 g hg]
      · refine (hB ?_).elim
        show (⟨b, g • a, π' b a ξ, η⟩ : K Y) = ⟨b, a, ξ, η⟩
        rw [hout b hb, hΛ b hb]; rfl)
    exact ⟨PF.Cd.join _ q, PF.Cd.join_right hag, PF.Cd.join_left _ _⟩
theorem au_off {Λ : Set Y.L} {g : Y.Gp} (hΛ : letI := Y.act; ∀ b ∉ Λ, ∀ a : Y.A b, g • a = a)
    {π : ∀ b, Y.A b → Equiv.Perm (Y.T b)} (hπ : ∀ b ∉ Λ, ∀ a, π b a = Equiv.refl _) {c : Q Y}
    (hc : ∀ x ∈ c.dom, x.1 ∉ Λ) : au g π c = c := by
  letI := Y.grp
  letI := Y.act
  refine PF.act_fix (mv_pres Y g π) (B := {x | x.1 ∉ Λ}) ?_ hc
  rintro ⟨b, a, ξ, η⟩ hb
  show (⟨b, g • a, π b a ξ, η⟩ : K Y) = ⟨b, a, ξ, η⟩
  rw [hπ b hb, hΛ b hb]; rfl
theorem csupp {Q : Type 1} [PartialOrder Q] {S : Supp Q} (l : List (Name Q)) (h : ∀ τ ∈ l, HS S τ) :
    ∃ e, ∀ g ∈ S.H e, ∀ τ ∈ l, SEq (τ.map g) τ := by
  induction l with
  | nil => obtain ⟨e⟩ := S.ne; exact ⟨e, by simp⟩
  | cons τ l ih =>
    obtain ⟨e, he⟩ := ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
    obtain ⟨e', he'⟩ := (h τ List.mem_cons_self).supp
    obtain ⟨e2, h1, h2⟩ := S.dir e e'
    refine ⟨e2, fun g hg σ hσ => ?_⟩
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact he' g (h2 hg)
    · exact he g (h1 hg) σ hσ
end Cloud
namespace SymZF
section mvs
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
theorem ev_fun (S : Supp Q) : Ev (fun N G => ∀ f σ τ : Name Q, (f ∈ N ∧ HS S f) → (σ ∈ N ∧ HS S σ) →
    (τ ∈ N ∧ HS S τ) → ZFSet.pair (val N G σ) (val N G τ) ∈ val N G f →
    (∀ u v v', ZFSet.pair u v ∈ val N G f → ZFSet.pair u v' ∈ val N G f → v = v') →
    ¬ ∀ q : Q, ∃ h ∈ S.G, (SEq (f.map h) f ∧ SEq (σ.map h) σ ∧ ∀ p, ¬ FEq τ (τ.map h) p) ∧
      ∃ s ≤ q, s ≤ h q) := by
  have h1 := ev_sym S (n := 3) (.rel 0 1 2) (fun l h => ∃ f σ τ, l = [f, σ, τ] ∧ SEq (f.map h) f ∧
    SEq (σ.map h) σ ∧ ∀ p, ¬ FEq τ (τ.map h) p)
  refine (Ev.filt.and (ev_eq.and h1)).mono ?_
  rintro N G ⟨hG, hE, h1⟩ f σ τ hf hσ hτ hpr hfun hmove
  have hV := Vof_transitive S N G
  let ρ : Fin 3 → Name Q := ![f, σ, τ]
  have hρ : ∀ i, ρ i ∈ N ∧ HS S (ρ i) := by
    intro i; fin_cases i
    exacts [hf, hσ, hτ]
  have mem : ∀ {τ : Name Q}, τ ∈ N ∧ HS S τ → val N G τ ∈ Vof S N G := fun h => ⟨_, h.1, h.2, rfl⟩
  obtain ⟨h, hh, ⟨f', σ', τ', hl, k1, k2, k3⟩, ρ', hρ', hm', hsat'⟩ :=
    h1 ρ hρ [f, σ, τ] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hf.1, hσ.1, hτ.1⟩) ((sat_rel hV (fun i => mem (hρ i)) 0 1 2).2 hpr) (fun q => by
      obtain ⟨h, hh, h3, h4⟩ := hmove q
      exact ⟨h, hh, ⟨f, σ, τ, rfl, h3⟩, h4⟩)
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  have hsame : ∀ i : Fin 3, SEq ((ρ i).map h) (ρ i) → val N G (ρ' i) = val N G (ρ i) := by
    intro i hi
    refine (hE _ (hρ' i).1 _ (hρ i).1).2 ⟨⊤, hG.top, ?_⟩
    rw [hm' i]; exact hi.feq _
  have j2 := (sat_rel hV (fun i => mem (hρ' i)) 0 1 2).1 hsat'
  rw [hsame 0 k1, hsame 1 k2] at j2
  have h7 : val N G (ρ 2) = val N G (ρ' 2) := hfun _ _ _ hpr j2
  obtain ⟨p, -, hp⟩ := (hE _ hτ.1 _ (hρ' 2).1).1 h7
  rw [hm' 2] at hp
  exact k3 p hp
theorem ev_inj (S : Supp Q) : Ev (fun N G => ∀ f σ τ : Name Q, (f ∈ N ∧ HS S f) → (σ ∈ N ∧ HS S σ) →
    (τ ∈ N ∧ HS S τ) → ZFSet.pair (val N G σ) (val N G τ) ∈ val N G f →
    (∀ u u' v, ZFSet.pair u v ∈ val N G f → ZFSet.pair u' v ∈ val N G f → u = u') →
    ¬ ∀ q : Q, ∃ h ∈ S.G, (SEq (f.map h) f ∧ SEq (τ.map h) τ ∧ ∀ p, ¬ FEq σ (σ.map h) p) ∧
      ∃ s ≤ q, s ≤ h q) := by
  have h1 := ev_sym S (n := 3) (.rel 0 1 2) (fun l h => ∃ f σ τ, l = [f, σ, τ] ∧ SEq (f.map h) f ∧
    SEq (τ.map h) τ ∧ ∀ p, ¬ FEq σ (σ.map h) p)
  refine (Ev.filt.and (ev_eq.and h1)).mono ?_
  rintro N G ⟨hG, hE, h1⟩ f σ τ hf hσ hτ hpr hfun hmove
  have hV := Vof_transitive S N G
  let ρ : Fin 3 → Name Q := ![f, σ, τ]
  have hρ : ∀ i, ρ i ∈ N ∧ HS S (ρ i) := by
    intro i; fin_cases i
    exacts [hf, hσ, hτ]
  have mem : ∀ {τ : Name Q}, τ ∈ N ∧ HS S τ → val N G τ ∈ Vof S N G := fun h => ⟨_, h.1, h.2, rfl⟩
  obtain ⟨h, hh, ⟨f', σ', τ', hl, k1, k2, k3⟩, ρ', hρ', hm', hsat'⟩ :=
    h1 ρ hρ [f, σ, τ] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hf.1, hσ.1, hτ.1⟩) ((sat_rel hV (fun i => mem (hρ i)) 0 1 2).2 hpr) (fun q => by
      obtain ⟨h, hh, h3, h4⟩ := hmove q
      exact ⟨h, hh, ⟨f, σ, τ, rfl, h3⟩, h4⟩)
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  have hsame : ∀ i : Fin 3, SEq ((ρ i).map h) (ρ i) → val N G (ρ' i) = val N G (ρ i) := by
    intro i hi
    refine (hE _ (hρ' i).1 _ (hρ i).1).2 ⟨⊤, hG.top, ?_⟩
    rw [hm' i]; exact hi.feq _
  have j2 := (sat_rel hV (fun i => mem (hρ' i)) 0 1 2).1 hsat'
  rw [hsame 0 k1, hsame 2 k2] at j2
  have h7 : val N G (ρ 1) = val N G (ρ' 1) := hfun _ _ _ hpr j2
  obtain ⟨p, -, hp⟩ := (hE _ hσ.1 _ (hρ' 1).1).1 h7
  rw [hm' 1] at hp
  exact k3 p hp
end mvs
end SymZF
namespace Cloud
open Cardinal SymZF Gate
variable {Y : Sys} (Z : Sup Y)
noncomputable def gt (X : Type) : Name (Q Y) := .mk X (fun x => chk (cd x)) (fun _ => ⊤)
def Off (b : Y.L) (τ : Name (Q Y)) : Prop := ∀ c ∈ cs τ, ∀ x ∈ c.dom, x.1 ≠ b
theorem Off.child {b : Y.L} {τ : Name (Q Y)} (h : Off b τ) (i : τ.I) : Off b (τ.c i) :=
  fun c hc => h c (cs_child τ i hc)
theorem exists_off (l : List (Name (Q Y))) : ∃ C : Set Y.L, Small.{0} C ∧ ∀ b ∉ C, ∀ τ ∈ l, Off b τ := by
  induction l with
  | nil => exact ⟨∅, inferInstance, by simp⟩
  | cons τ l ih =>
    obtain ⟨C, hC, h⟩ := ih
    haveI := cs_small τ
    haveI : ∀ c : cs τ, Small.{0} {b | ∃ x, (⟨b, x⟩ : K Y) ∈ c.1.dom} := fun c => c.1.2.1
    refine ⟨C ∪ ⋃ c : cs τ, {b | ∃ x, (⟨b, x⟩ : K Y) ∈ c.1.dom}, small_union _ _, ?_⟩
    intro b hb σ hσ
    rcases List.mem_cons.1 hσ with rfl | hσ
    · rintro c hc ⟨b', x⟩ hx rfl
      exact hb (Or.inr (Set.mem_iUnion.2 ⟨⟨c, hc⟩, x, hx⟩))
    · exact h b (fun hb' => hb (Or.inl hb')) σ hσ
def Mvt (b : Y.L) (l : List (Name (Q Y))) (τ : Name (Q Y)) : Prop :=
  ∀ q : Q Y, ∃ h ∈ (SS Z).G, ((∀ σ ∈ l, SEq (σ.map h) σ) ∧ (∀ σ, Off b σ → σ.map h = σ) ∧
    ∀ p, ¬ FEq τ (τ.map h) p) ∧ ∃ s ≤ q, s ≤ h q
theorem mvt_of {l : List (Name (Q Y))} {d : Z.DA} {C : Set (Pt Y)} (hC : #C ≤ lift.{1} Z.mu)
    (hl : ∀ g ∈ (SS Z).H (⟨d, ⟨C, hC⟩⟩ : Z.DA × _), ∀ τ ∈ l, SEq (τ.map g) τ) (b : Y.L) (a : Y.A b)
    (ξ : Y.T b) (hξ : (⟨b, a, ξ⟩ : Pt Y) ∉ C) : Mvt Z b l (co b a ξ) := by
  letI := Y.grp
  letI := Y.act
  intro q
  obtain ⟨η⟩ : Nonempty (Y.T b) := by have := Y.inf b; infer_instance
  obtain ⟨π, h1, h2, h3, h4⟩ := cmp Z {b} (1 : Y.Gp) (fun _ _ a => one_smul _ a) d (one_mem _) C hC
    {(⟨b, a, ξ, η⟩ : K Y)} (sing_mem _) q
  refine ⟨au 1 π, ⟨1, π, rfl⟩, ⟨hl _ ⟨1, one_mem _, π, h1, rfl⟩, ?_, ?_⟩, h4⟩
  · intro σ hσ
    exact map_fix fun c hc => au_off (Λ := {b}) (fun _ _ a => one_smul _ a) h2 (hσ c hc)
  · intro p hp
    rw [map_co] at hp
    refine co_ne ?_ p hp
    intro he
    refine h3 b rfl a ξ η rfl (fun hc => hξ hc.1) ?_
    show (⟨b, (1 : Y.Gp) • a, π b a ξ, η⟩ : K Y) = ⟨b, a, ξ, η⟩
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only at e1 e2
    rw [← e2, ← e1]
theorem cs_chk (s : PSet.{0}) : ∀ c ∈ cs (chk s : Name (Q Y)), c = ⊤ := by
  induction s with
  | mk α A ih =>
    rintro c (⟨i, rfl⟩ | hc)
    · rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hc
      exact ih i c hi
theorem cl_inj {b b' : Y.L} {a : Y.A b} {a' : Y.A b'} (h : cl b a = cl b' a') :
    (⟨b, a⟩ : Σ b, Y.A b) = ⟨b', a'⟩ := by
  obtain ⟨η⟩ : Nonempty (Y.T b) := by have := Y.inf b; infer_instance
  have h1 : pt b a η η ∈ cs (cl b a) :=
    Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl ⟨η, rfl⟩⟩)
  have h0 : (pt b a η η).1 ⟨b, a, η, η⟩ = some true := pt_some.2 ⟨rfl, rfl⟩
  have key : ∀ c ∈ cs (cl b' a'), c = ⊤ ∨ ∃ ξ η, c = pt b' a' ξ η := by
    rintro c (⟨i, rfl⟩ | hc)
    · exact Or.inl rfl
    · obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hc
      rcases hξ with ⟨η, rfl⟩ | hη
      · exact Or.inr ⟨ξ, η, rfl⟩
      · obtain ⟨η, hη⟩ := Set.mem_iUnion.1 hη
        exact Or.inl (cs_chk _ c hη)
  rw [h] at h1
  rcases key _ h1 with h2 | ⟨ξ, η', h2⟩
  · rw [h2] at h0; cases h0
  · rw [h2] at h0
    have h3 := (pt_some.1 h0).1
    exact congrArg (fun x : K Y => (⟨x.1, x.2.1⟩ : Σ b, Y.A b)) h3
theorem ev_cover (hc : Cts Z) (X : Type) (hX : #X = Z.mu) : Ev (fun N G =>
    ∀ (l : List (Name (Q Y))), (∀ τ ∈ l, τ ∈ N ∧ HS (SS Z) τ) → ∀ (b : Y.L) (a : Y.A b), cl b a ∈ N →
      ∃ D ∈ N, HS (SS Z) D ∧ Le (Vof (SS Z) N G) (val N G D) (val N G (gt X)) ∧
        ∀ ξ, co b a ξ ∈ N → val N G (co b a ξ) ∉ val N G D → Mvt Z b (D :: l) (co b a ξ)) := by
  have h1 := Ev.skv (Q := Q Y) (m := 2) (fun _ L DJ => ∃ (b : Y.L) (a : Y.A b) (l : List (Name (Q Y)))
    (C' : Set (Y.T b)) (ι : C' → X), L = cl b a :: l ∧ Function.Injective ι ∧
      Gr (DJ 0) (DJ 1) C' (fun ξ => co b a ξ.1) (fun ξ => chk (cd (ι ξ))) ∧
      HS (SS Z) (DJ 0) ∧ HS (SS Z) (DJ 1) ∧ ∀ ξ ∉ C', Mvt Z b (DJ 0 :: l) (co b a ξ))
    (fun _ _ _ _ _ h => h)
  refine (Ev.filt.and ((ev_graph (Q := Q Y)).and ((Ev.const (gt X)).and (ev_mem.and h1)))).mono ?_
  rintro N G ⟨hG, hgr, hX', hM, h1⟩ l hl b a hcl
  letI := Y.grp
  letI := Y.act
  obtain ⟨⟨d0, C0, hC0⟩, he⟩ := csupp (S := SS Z) l (fun τ hτ => (hl τ hτ).2)
  obtain ⟨da, hda⟩ := hc b a
  obtain ⟨d, hd1, hd2⟩ := Z.dir d0 da
  let C' : Set (Y.T b) := {ξ | (⟨b, a, ξ⟩ : Pt Y) ∈ C0}
  have hC' : #C' ≤ Z.mu := by
    rw [← lift_le.{1}]
    refine le_trans ?_ hC0
    have h := lift_mk_le_lift_mk_of_injective (f := fun ξ : C' => (⟨⟨b, a, ξ.1⟩, ξ.2⟩ : C0)) (by
      intro ξ ξ' h
      have h' := congrArg Subtype.val h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h'
      exact Subtype.ext h')
    simpa using h
  obtain ⟨ι, hι⟩ : ∃ ι : C' → X, Function.Injective ι := by
    rw [← hX] at hC'
    obtain ⟨f⟩ := hC'
    exact ⟨f, f.injective⟩
  let D : Name (Q Y) := .mk C' (fun ξ => co b a ξ.1) (fun _ => ⊤)
  let J' : Name (Q Y) := .mk C' (fun ξ => pr (co b a ξ.1) (chk (cd (ι ξ)))) (fun _ => ⊤)
  have hfix : ∀ g ∈ (SS Z).H (⟨d, ⟨C0, hC0⟩⟩ : Z.DA × _), ∀ ξ : C', (co b a ξ.1).map g = co b a ξ.1 := by
    rintro f ⟨g, hg, π, hπ, rfl⟩ ξ
    rw [map_co, hda g (hd2 hg), hπ b a ξ.1 ξ.2 (fun k hk => hda k (hd2 hk))]
  have hDf : ∀ g ∈ (SS Z).H (⟨d, ⟨C0, hC0⟩⟩ : Z.DA × _), D.map g = D := by
    intro g hg
    show Name.mk _ _ _ = Name.mk _ _ _
    congr 1
    · funext ξ; exact hfix g hg ξ
    · funext ξ; exact g.map_top
  have hJf : ∀ g ∈ (SS Z).H (⟨d, ⟨C0, hC0⟩⟩ : Z.DA × _), J'.map g = J' := by
    intro g hg
    show Name.mk _ _ _ = Name.mk _ _ _
    congr 1
    · funext ξ
      show (pr (co b a ξ.1) (chk (cd (ι ξ)))).map g = _
      rw [map_pr, hfix g hg ξ, map_chk]
    · funext ξ; exact g.map_top
  have hDS : HS (SS Z) D := (p2_HS_iff _ _).2
    ⟨⟨(⟨d, ⟨C0, hC0⟩⟩ : Z.DA × _), fun g hg => by rw [hDf g hg]; exact SEq.refl _⟩, fun ξ => co_HS Z hc _ _ _⟩
  have hJS : HS (SS Z) J' := (p2_HS_iff _ _).2
    ⟨⟨(⟨d, ⟨C0, hC0⟩⟩ : Z.DA × _), fun g hg => by rw [hJf g hg]; exact SEq.refl _⟩,
      fun ξ => HS.pr (co_HS Z hc _ _ _) (HS.chk _ _)⟩
  have hle : ∀ g ∈ (SS Z).H (⟨d, ⟨C0, hC0⟩⟩ : Z.DA × _), ∀ τ ∈ D :: l, SEq (τ.map g) τ := by
    intro g hg τ hτ
    rcases List.mem_cons.1 hτ with rfl | hτ
    · rw [hDf g hg]; exact SEq.refl _
    · obtain ⟨g', hg', π, hπ, rfl⟩ := hg
      refine he _ ⟨g', hd1 hg', π, fun b a ξ hc ha => hπ b a ξ hc (fun k hk => ha k (hd1 hk)), rfl⟩ τ hτ
  obtain ⟨p, hp, -, DJ, hDJ, b', a', l', C2, ι2, e1, e2, e3, e4, e5, e6⟩ := h1 ⊤ hG.top (cl b a :: l) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hcl
    · exact (hl x hx).1) ⟨![D, J'], b, a, l, C', ι, rfl, hι, ⟨rfl, rfl⟩, hDS, hJS, fun ξ hξ =>
      mvt_of Z hC0 hle b a ξ hξ⟩
  obtain ⟨e7, rfl⟩ := List.cons.inj e1
  cases cl_inj e7
  have hDN := hDJ 0
  have hJN := hDJ 1
  refine ⟨DJ 0, hDN, e4, ⟨val N G (DJ 1), ⟨_, hJN, e5, rfl⟩, hgr (DJ 0) (gt X) (DJ 1) hDN hX' hJN
    ⟨C2, _, _, e3, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro i q
    exact FMem.child (gt X) (ι2 i) le_top
  · intro i j q hq
    by_contra hne
    exact co_ne (fun he => hne (Subtype.ext (congrArg Prod.snd he))) q hq
  · intro i j q hq
    exact e2 (cd_inj (Quotient.sound (chk_feq _ _ _ hq)))
  · intro ξ hξ hnot
    refine e6 ξ fun hC2 => hnot ?_
    rw [e3.1, val_mem]
    exact ⟨⟨ξ, hC2⟩, hG.top, hξ, rfl⟩
theorem ev_moved (hc : Cts Z) : Ev (fun N G =>
    ∀ (l : List (Name (Q Y))), (∀ τ ∈ l, τ ∈ N ∧ HS (SS Z) τ) → ∀ (b : Y.L) (a : Y.A b), cl b a ∈ N →
      ∃ ξ, co b a ξ ∈ N ∧ Mvt Z b l (co b a ξ)) := by
  refine (Ev.sk (Q := Q Y) (fun L y => ∃ (b : Y.L) (a : Y.A b) (l : List (Name (Q Y))) (ξ : Y.T b),
    L = cl b a :: l ∧ y = co b a ξ ∧ Mvt Z b l (co b a ξ))).mono ?_
  intro N G h l hl b a hcl
  obtain ⟨⟨d0, C0, hC0⟩, he⟩ := csupp (S := SS Z) l (fun τ hτ => (hl τ hτ).2)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, (⟨b, a, ξ⟩ : Pt Y) ∉ C0 := by
    by_contra hcon
    push_neg at hcon
    have h := lift_mk_le_lift_mk_of_injective (f := fun ξ : Y.T b => (⟨⟨b, a, ξ⟩, hcon ξ⟩ : C0)) (by
      intro ξ ξ' h
      have h' := congrArg Subtype.val h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h'
      exact h')
    have h2 : lift.{1} #(Y.T b) ≤ lift.{1} Z.mu := le_trans (by simpa using h) hC0
    exact (Z.lt b).not_ge (lift_le.1 h2)
  obtain ⟨y, hy, b', a', l', ξ', e1, rfl, e2⟩ := h (cl b a :: l) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hcl
    · exact (hl x hx).1) ⟨_, b, a, l, ξ, rfl, rfl, mvt_of Z hC0 he b a ξ hξ⟩
  obtain ⟨e7, rfl⟩ := List.cons.inj e1
  cases cl_inj e7
  exact ⟨ξ', hy, e2⟩
theorem exists_names {S : Supp (Q Y)} {N : Set (Name (Q Y))} {G : Set (Q Y)} (s : Finset ZFSet.{0})
    (h : ∀ X ∈ s, X ∈ Vof S N G) : ∃ l : List (Name (Q Y)), (∀ τ ∈ l, τ ∈ N ∧ HS S τ) ∧
      ∀ X ∈ s, ∃ τ ∈ l, X = val N G τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert X s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih fun Y hY => h Y (Finset.mem_insert_of_mem hY)
    obtain ⟨τ, h3, h4, h5⟩ := h X (Finset.mem_insert_self _ _)
    refine ⟨τ :: l, fun σ hσ => ?_, fun Y hY => ?_⟩
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact ⟨h3, h4⟩
      · exact h1 σ hσ
    · rcases Finset.mem_insert.1 hY with rfl | hY
      · exact ⟨τ, List.mem_cons_self, h5⟩
      · obtain ⟨σ, h6, h7⟩ := h2 Y hY
        exact ⟨σ, List.mem_cons_of_mem _ h6, h7⟩
theorem ev_wildtop (hc : Cts Z) (hZ : Ev (fun N G => ModelsZF (Vof (SS Z) N G)))
    (hW : ∀ C : Set Y.L, Small.{0} C → ∃ b ∉ C, Nonempty (Y.A b)) (X : Type) (hX : #X = Z.mu)
    (htr : Ev (fun N G => ∀ x ∈ Vof (SS Z) N G, ∀ y ∈ Vof (SS Z) N G, ∀ z ∈ Vof (SS Z) N G,
      Le (Vof (SS Z) N G) x y → Le (Vof (SS Z) N G) y z → Le (Vof (SS Z) N G) x z)) :
    Ev (fun N G => ∀ s : Finset ZFSet.{0}, (∀ X ∈ s, X ∈ Vof (SS Z) N G) →
      ∃ U ∈ Vof (SS Z) N G,
        (∀ w ∈ Vof (SS Z) N G, (∃ r ∈ Vof (SS Z) N G, IsWO (Vof (SS Z) N G) r w) →
          Le (Vof (SS Z) N G) w U → Le (Vof (SS Z) N G) w (val N G (gt X))) ∧
        ∀ x ∈ s, ¬ Le (Vof (SS Z) N G) U x ∧
          (Le (Vof (SS Z) N G) x U → Le (Vof (SS Z) N G) x (val N G (gt X)))) := by
  have h1 := Ev.sk (Q := Q Y) (fun l y => ∃ (b : Y.L) (a : Y.A b), y = cl b a ∧ ∀ τ ∈ l, Off b τ)
  have hgtS : HS (SS Z) (gt X : Name (Q Y)) := by
    refine (p2_HS_iff _ _).2 ⟨?_, fun x => HS.chk _ _⟩
    obtain ⟨e⟩ := (SS Z).ne
    refine ⟨e, fun g _ => SEq.reindex (Equiv.refl _) (fun _ => g.map_top) fun x => ?_⟩
    rw [map_chk]; exact SEq.refl _
  refine (Ev.filt.and (h1.and ((ev_cover Z hc X hX).and ((ev_moved Z hc).and ((ev_wo' (SS Z) hZ).and
    ((ev_fun (SS Z)).and ((ev_inj (SS Z)).and (htr.and (Ev.const (gt X)))))))))).mono ?_
  rintro N G ⟨hG, h1, hcov, hmv, hwo, hfun, hinj, htr, hgt⟩ s hs
  obtain ⟨l, hl, hls⟩ := exists_names s hs
  obtain ⟨C, hC, hoff⟩ := exists_off l
  obtain ⟨b0, hb0, ⟨a0⟩⟩ := hW C hC
  obtain ⟨_, hU, b, a, rfl, hb⟩ := h1 l (fun τ hτ => (hl τ hτ).1) ⟨_, b0, a0, rfl, hoff b0 hb0⟩
  have hUS := cl_HS Z hc b a
  have hUV : val N G (cl b a) ∈ Vof (SS Z) N G := ⟨_, hU, hUS, rfl⟩
  have memU : ∀ v ∈ val N G (cl b a), ∃ ξ : Y.T b, co b a ξ ∈ N ∧ v = val N G (co b a ξ) := by
    intro v hv
    obtain ⟨ξ, _, h2, h3⟩ := (val_mem _ _ _ _).1 hv
    exact ⟨ξ, h2, h3⟩
  have pairU : ∀ {f x m v : ZFSet.{0}}, ZInj f x (val N G (cl b a)) → ZFSet.pair m v ∈ f →
      m ∈ x ∧ v ∈ val N G (cl b a) := by
    intro f x m v hf hmv
    obtain ⟨u, hu, w, hw, e⟩ := hf.1 _ hmv
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
    exact ⟨hu, hw⟩
  refine ⟨_, hUV, ?_, ?_⟩
  · rintro _ ⟨w, hw, hwS, rfl⟩ ⟨_, ⟨r, hr, hrS, rfl⟩, hro⟩ ⟨_, ⟨f, hf, hfS, rfl⟩, hinjf⟩
    obtain ⟨D, hD, hDS, hDle, hDm⟩ := hcov [f, w, r] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hf, hfS⟩, ⟨hw, hwS⟩, hr, hrS⟩) b a hU
    have h2 := hwo f w r D ⟨hf, hfS⟩ ⟨hw, hwS⟩ ⟨hr, hrS⟩ ⟨hD, hDS⟩ hro hinjf.2.2.1 (by
      rintro v hv ⟨m, hm, hmv⟩
      obtain ⟨ξ, hξ, rfl⟩ := memU v (pairU hinjf hmv).2
      refine ⟨_, hξ, co_HS Z hc b a ξ, rfl, fun q => ?_⟩
      obtain ⟨h, hh, ⟨h3, -, h4⟩, h5⟩ := hDm ξ hξ hv q
      exact ⟨h, hh, ⟨h3 f (by simp), h3 w (by simp), h3 r (by simp), h3 D (by simp), h4⟩, h5⟩)
    refine htr _ ⟨w, hw, hwS, rfl⟩ _ ⟨D, hD, hDS, rfl⟩ _ ⟨_, hgt, hgtS, rfl⟩
      ⟨_, ⟨f, hf, hfS, rfl⟩, ?_, hinjf.2⟩ hDle
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hinjf.1 z hz
    exact ⟨u, hu, v, h2 u hu v hz, rfl⟩
  · intro x hx
    obtain ⟨τ, hτ, rfl⟩ := hls x hx
    have hoffc : ∀ u ∈ val N G τ, ∃ σ ∈ N, HS (SS Z) σ ∧ Off b σ ∧ u = val N G σ := by
      intro u hu
      obtain ⟨i, _, h2, h3⟩ := (val_mem _ _ _ _).1 hu
      exact ⟨_, h2, (hl τ hτ).2.child i, (hb τ hτ).child i, h3⟩
    constructor
    · rintro ⟨_, ⟨f, hf, hfS, rfl⟩, hinjf⟩
      obtain ⟨ξ, hξ, hξm⟩ := hmv [f] (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact ⟨hf, hfS⟩) b a hU
      obtain ⟨v, hv⟩ := hinjf.2.1 (val N G (co b a ξ)) ((val_mem _ _ _ _).2 ⟨ξ, hG.top, hξ, rfl⟩)
      obtain ⟨u', -, v', hv', e⟩ := hinjf.1 _ hv
      obtain ⟨-, rfl⟩ := ZFSet.pair_injective e
      obtain ⟨σ, hσ, hσS, hσo, rfl⟩ := hoffc v hv'
      refine hinj f (co b a ξ) σ ⟨hf, hfS⟩ ⟨hξ, co_HS Z hc b a ξ⟩ ⟨hσ, hσS⟩ hv hinjf.2.2.2 fun q => ?_
      obtain ⟨h, hh, ⟨h3, h4, h5⟩, h6⟩ := hξm q
      exact ⟨h, hh, ⟨h3 f (by simp), by rw [h4 σ hσo]; exact SEq.refl _, h5⟩, h6⟩
    · rintro ⟨_, ⟨f, hf, hfS, rfl⟩, hinjf⟩
      obtain ⟨D, hD, hDS, hDle, hDm⟩ := hcov [f] (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact ⟨hf, hfS⟩) b a hU
      refine htr _ (hs _ hx) _ ⟨D, hD, hDS, rfl⟩ _ ⟨_, hgt, hgtS, rfl⟩
        ⟨_, ⟨f, hf, hfS, rfl⟩, ?_, hinjf.2⟩ hDle
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := hinjf.1 z hz
      refine ⟨u, hu, v, ?_, rfl⟩
      by_contra hvD
      obtain ⟨ξ, hξ, rfl⟩ := memU v hv
      obtain ⟨σ, hσ, hσS, hσo, rfl⟩ := hoffc u hu
      refine hfun f σ (co b a ξ) ⟨hf, hfS⟩ ⟨hσ, hσS⟩ ⟨hξ, co_HS Z hc b a ξ⟩ hz hinjf.2.2.1 fun q => ?_
      obtain ⟨h, hh, ⟨h3, h4, h5⟩, h6⟩ := hDm ξ hξ hvD q
      exact ⟨h, hh, ⟨h3 f (by simp), by rw [h4 σ hσo]; exact SEq.refl _, h5⟩, h6⟩
end Cloud
namespace SymZF
section prs
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
theorem feq_upr {a b c d : Name Q} {q : Q} (h : FEq (upr a b) (upr c d) q) :
    (∃ r ≤ q, FEq a c r ∨ FEq a d r) ∧ (∃ r ≤ q, FEq b c r ∨ FEq b d r) ∧
    (∃ r ≤ q, FEq a c r ∨ FEq b c r) ∧ ∃ r ≤ q, FEq a d r ∨ FEq b d r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, j, -, hj⟩ := h.1 true q le_rfl le_top
    cases j
    · exact ⟨r, hr, Or.inr hj⟩
    · exact ⟨r, hr, Or.inl hj⟩
  · obtain ⟨r, hr, j, -, hj⟩ := h.1 false q le_rfl le_top
    cases j
    · exact ⟨r, hr, Or.inr hj⟩
    · exact ⟨r, hr, Or.inl hj⟩
  · obtain ⟨r, hr, j, -, hj⟩ := h.2 true q le_rfl le_top
    cases j
    · exact ⟨r, hr, Or.inr hj⟩
    · exact ⟨r, hr, Or.inl hj⟩
  · obtain ⟨r, hr, j, -, hj⟩ := h.2 false q le_rfl le_top
    cases j
    · exact ⟨r, hr, Or.inr hj⟩
    · exact ⟨r, hr, Or.inl hj⟩
theorem feq_pr {a b c d : Name Q} {q : Q} (h : FEq (pr a b) (pr c d) q) :
    ∃ r ≤ q, FEq a c r ∧ FEq b d r := by
  obtain ⟨r1, hr1, h1⟩ := (feq_upr h).1
  have h2 : ∃ r ≤ r1, FEq a c r := by
    rcases h1 with h1 | h1
    · obtain ⟨r, hr, h2 | h2⟩ := (feq_upr h1).1 <;> exact ⟨r, hr, h2⟩
    · obtain ⟨r, hr, h2 | h2⟩ := (feq_upr h1).2.2.1 <;> exact ⟨r, hr, h2⟩
  obtain ⟨r2, hr2, hac⟩ := h2
  have h' : FEq (upr (upr a a) (upr a b)) (upr (upr c c) (upr c d)) r2 := h.mono (hr2.trans hr1)
  obtain ⟨r3, hr3, h3⟩ := (feq_upr h').2.1
  suffices hs : ∃ r ≤ r3, FEq b d r by
    obtain ⟨r, hr, hbd⟩ := hs
    exact ⟨r, (hr.trans hr3).trans (hr2.trans hr1), hac.mono (hr.trans hr3), hbd⟩
  have hac3 := hac.mono hr3
  rcases h3 with h3 | h3
  · -- `{a, b} = {c, c}`
    have hbc : ∃ r ≤ r3, FEq b c r := by
      obtain ⟨r, hr, h4 | h4⟩ := (feq_upr h3).2.1 <;> exact ⟨r, hr, h4⟩
    obtain ⟨r4, hr4, hbc⟩ := hbc
    obtain ⟨r5, hr5, h5⟩ := (feq_upr (h'.mono (hr4.trans hr3))).2.2.2
    have hda : ∃ r ≤ r5, FEq a d r ∨ FEq b d r := by
      rcases h5 with h5 | h5
      · obtain ⟨r, hr, h6 | h6⟩ := (feq_upr h5).2.2.2 <;> exact ⟨r, hr, Or.inl h6⟩
      · exact (feq_upr h5).2.2.2
    obtain ⟨r6, hr6, h6 | h6⟩ := hda
    · have e := hr6.trans hr5
      exact ⟨r6, e.trans hr4, ((hbc.mono e).trans (hac3.mono (e.trans hr4)).symm).trans h6⟩
    · exact ⟨r6, (hr6.trans hr5).trans hr4, h6⟩
  · -- `{a, b} = {c, d}`
    obtain ⟨r4, hr4, h4 | h4⟩ := (feq_upr h3).2.1
    · obtain ⟨r5, hr5, h5 | h5⟩ := (feq_upr (h3.mono hr4)).2.2.2
      · have e := hr5.trans hr4
        exact ⟨r5, e, ((h4.mono hr5).trans (hac3.mono e).symm).trans h5⟩
      · exact ⟨r5, hr5.trans hr4, h5⟩
    · exact ⟨r4, hr4, h4⟩
end prs
end SymZF
namespace Cloud
open Cardinal SymZF
theorem cl_ne {Y : Sys} {b : Y.L} {a a' : Y.A b} (h : a ≠ a') (q : Q Y) : ¬ FEq (cl b a) (cl b a') q := by
  intro hf
  have := Y.inf b
  obtain ⟨ξ⟩ : Nonempty (Y.T b) := inferInstance
  obtain ⟨q', -, ξ', -, he⟩ := hf.1 ξ q le_rfl le_top
  exact co_ne (fun e => h (congrArg Prod.fst e)) q' he
end Cloud
namespace Conc
open Cardinal SymZF Gate
variable (p : Par)
theorem cts : Cloud.Cts (sup p) := by
  rintro (_ | α) ⟨b, x⟩
  · obtain ⟨n, hn⟩ := Alg.exists_P x
    exact ⟨((n, ∅) : ℕ × Finset (Tp p)), fun h hh => fix_none_of p hn h hh⟩
  · obtain ⟨q, t⟩ := x
    let E : Finset (Tp p) := {⟨α, b, q, t⟩}
    have hE : (⟨α, b, q, t⟩ : Tp p) ∈ E := Finset.mem_singleton_self _
    exact ⟨((0, E) : ℕ × Finset (Tp p)), fun h hh => fix_some_of p (n := 0) (E := E) (t' := t) hE (by intro g _; simp) h hh⟩
noncomputable def av (b : Fin p.m) (v : Alg.V (p.F b)) : Name (Cloud.Q (Y p)) :=
  Cloud.cl (Y := Y p) none (show At p none from ⟨b, v⟩)
noncomputable def blk (b : Fin p.m) : Name (Cloud.Q (Y p)) := .mk (Alg.V (p.F b)) (fun v => av p b v) (fun _ => ⊤)
noncomputable def idn (b : Fin p.m) : Name (Cloud.Q (Y p)) :=
  .mk (Alg.V (p.F b)) (fun v => pr (av p b v) (av p b v)) (fun _ => ⊤)
noncomputable def dn (b : Fin p.m) (n : ℕ) : Name (Cloud.Q (Y p)) :=
  .mk (Alg.P n : Submodule (p.F b) (Alg.V (p.F b))) (fun v => av p b v.1) (fun _ => ⊤)
noncomputable abbrev SY : Supp (Cloud.Q (Y p)) := Cloud.SS (sup p)
abbrev Pm : Type 1 := ∀ b, (Y p).A b → Equiv.Perm ((Y p).T b)
noncomputable abbrev aut (g : Gr p) (π : Pm p) : Cloud.Q (Y p) ≃o Cloud.Q (Y p) := Cloud.au (Y := Y p) g π
theorem av_HS (b : Fin p.m) (v : Alg.V (p.F b)) : HS (SY p) (av p b v) := Cloud.cl_HS (sup p) (cts p) none _
theorem av_ne {b b' : Fin p.m} {v : Alg.V (p.F b)} {v' : Alg.V (p.F b')} {q : Cloud.Q (Y p)}
    (h : FEq (av p b v) (av p b' v') q) : (⟨b, v⟩ : Σ b, Alg.V (p.F b)) = ⟨b', v'⟩ := by
  by_contra hne
  exact Cloud.cl_ne (Y := Y p) (b := none) hne q h
theorem map_av (g : Gr p) (π : Pm p) (b : Fin p.m) (v : Alg.V (p.F b)) :
    SEq ((av p b v).map (aut p g π)) (av p b (g.1 b • v)) := Cloud.map_cl (Y := Y p) g π none _
theorem map_blk (g : Gr p) (π : Pm p) (b : Fin p.m) : SEq ((blk p b).map (aut p g π)) (blk p b) :=
  Cloud.SEq.reindex (MulAction.toPerm (g.1 b)) (fun _ => (aut p g π).map_top) (fun v => map_av p g π b v)
theorem map_idn (g : Gr p) (π : Pm p) (b : Fin p.m) : SEq ((idn p b).map (aut p g π)) (idn p b) :=
  Cloud.SEq.reindex (MulAction.toPerm (g.1 b)) (fun _ => (aut p g π).map_top) (fun v => by
    rw [map_pr]; exact SEq.pr (map_av p g π b v) (map_av p g π b v))
theorem map_dn {g : Gr p} {n : ℕ} (hg : g.1 ∈ Alg.K n) (π : Pm p) (b : Fin p.m) :
    SEq ((dn p b n).map (aut p g π)) (dn p b n) :=
  Cloud.SEq.reindex (Equiv.refl _) (fun _ => (aut p g π).map_top) (fun v => by
    have := map_av p g π b v.1
    rwa [Alg.H_fix_P (Alg.mem_K.1 hg b) v.2] at this)
theorem HS_of {τ : Name (Cloud.Q (Y p))} (n : ℕ) (h : ∀ g : Gr p, g.1 ∈ Alg.K n → ∀ π, SEq (τ.map (aut p g π)) τ)
    (hc : ∀ i, HS (SY p) (τ.c i)) : HS (SY p) τ := by
  refine (p1_HS_def (SY p) τ).2 ⟨⟨(((n, ∅) : ℕ × Finset (Tp p)), ⟨∅, by rw [mk_eq_zero]; exact bot_le⟩), ?_⟩, hc⟩
  rintro f ⟨g, hg, π, -, rfl⟩
  exact h g hg.1 π
theorem blk_HS (b : Fin p.m) : HS (SY p) (blk p b) :=
  HS_of p 0 (fun g _ π => map_blk p g π b) (fun v => av_HS p b v)
theorem idn_HS (b : Fin p.m) : HS (SY p) (idn p b) :=
  HS_of p 0 (fun g _ π => map_idn p g π b) (fun v => HS.pr (av_HS p b v) (av_HS p b v))
theorem dn_HS (b : Fin p.m) (n : ℕ) : HS (SY p) (dn p b n) :=
  HS_of p n (fun _ hg π => map_dn p hg π b) (fun v => av_HS p b v.1)
theorem exists_sym (l : List (Name (Cloud.Q (Y p)))) (hl : ∀ τ ∈ l, HS (SY p) τ) : ∃ n, ∀ u : ∀ b, G p b,
    u ∈ Alg.K n → ∀ q : Cloud.Q (Y p), ∃ (g : Gr p) (π : Pm p), g.1 = u ∧ aut p g π ∈ (SY p).G ∧
      (∀ τ ∈ l, SEq (τ.map (aut p g π)) τ) ∧ ∃ s ≤ q, s ≤ aut p g π q := by
  obtain ⟨⟨⟨n0, E0⟩, C, hC⟩, he⟩ := Cloud.csupp l hl
  obtain ⟨k, -, E', -, hE', hle, -⟩ := reduce p n0 E0
  refine ⟨k, fun u hu q => ?_⟩
  obtain ⟨g, hg, h1, -⟩ := exists_lift p hE' hu 1
  obtain ⟨π, hπ, -, -, hs⟩ := Cloud.cmp (sup p) Set.univ g (fun b hb => absurd (Set.mem_univ b) hb)
    ((n0, E0) : ℕ × Finset (Tp p)) (hle hg) C hC ∅ (Cloud.J (Y p)).empty q
  have hH : aut p g π ∈ (SY p).H (((n0, E0) : ℕ × Finset (Tp p)), ⟨C, hC⟩) := ⟨g, hle hg, π, hπ, rfl⟩
  exact ⟨g, π, h1, (SY p).sub _ hH, he _ hH, hs⟩
noncomputable def en (b : Fin p.m) (n : ℕ) : Alg.V (p.F b) := Finsupp.single (n, false) 1
theorem en_not (b : Fin p.m) (n : ℕ) : en p b n ∉ Alg.P n := by
  intro h
  have := h (n, false) le_rfl
  simp [en] at this
theorem exists_mover {b : Fin p.m} {n : ℕ} {v : Alg.V (p.F b)} (hv : v ∉ Alg.P n) :
    ∃ u : ∀ b, G p b, u ∈ Alg.K n ∧ u b • v ≠ v ∧ ∀ b' ≠ b, u b' = 1 := by
  by_contra hc
  push Not at hc
  apply hv
  refine (Alg.fixed_iff n v).1 fun g hg => ?_
  by_contra hne
  obtain ⟨b', hb', h⟩ := hc (Pi.mulSingle b g) (Alg.single_mem hg) (by rwa [Pi.mulSingle_eq_same])
  exact h (Pi.mulSingle_eq_of_ne hb' _)
theorem av_moved {b : Fin p.m} {v : Alg.V (p.F b)} {g : Gr p} (h : g.1 b • v ≠ v) (π : Pm p) (q : Cloud.Q (Y p)) :
    ¬ FEq (av p b v) ((av p b v).map (aut p g π)) q := by
  intro hf
  exact h (sigma_inj p (X := fun b => Alg.V (p.F b)) (av_ne p (hf.trans ((map_av p g π b v).feq q)))).symm
theorem ev_names : Ev (fun N (_ : Set (Cloud.Q (Y p))) => ∀ b, blk p b ∈ N ∧ idn p b ∈ N ∧
    ∀ n, dn p b n ∈ N ∧ av p b (en p b n) ∈ N) :=
  Ev.all fun _ => (Ev.const _).and ((Ev.const _).and (Ev.all fun _ => (Ev.const _).and (Ev.const _)))
theorem bW : Ev (fun N G => ∀ b, ¬ ∃ r ∈ Vof (SY p) N G, IsWO (Vof (SY p) N G) r (val N G (blk p b))) := by
  refine ((ev_names p).and (Ev.filt.and (ev_eq.and (ev_val_pr.and (ev_upr_mem.and (ev_graph.and
    (ev_wo' (SY p) (Cloud.ev_ZF (sup p) (grow p))))))))).mono ?_
  rintro N G ⟨hN, hG, hE, hP, hU, hgr, hwo⟩ b ⟨_, ⟨r, hr, hrS, rfl⟩, hw⟩
  obtain ⟨hb, hi, hd⟩ := hN b
  have hinj : ZInj (val N G (idn p b)) (val N G (blk p b)) (val N G (blk p b)) :=
    hgr (blk p b) (blk p b) (idn p b) hb hb hi ⟨_, av p b, av p b, ⟨rfl, rfl⟩,
      fun i q => FMem.child (blk p b) i le_top,
      fun i j q h => sigma_inj p (X := fun b => Alg.V (p.F b)) (av_ne p h),
      fun i j q h => sigma_inj p (X := fun b => Alg.V (p.F b)) (av_ne p h)⟩
  have hid : ∀ v, av p b v ∈ N → ZFSet.pair (val N G (av p b v)) (val N G (av p b v)) ∈ val N G (idn p b) := by
    intro v hv
    rw [val_mem]
    exact ⟨v, hG.top, (hU _ hv _ hv).2, (hP _ hv _ hv).symm⟩
  obtain ⟨n, hn⟩ := exists_sym p [r] (by simpa using hrS)
  have hmem := hwo (idn p b) (blk p b) r (dn p b n) ⟨hi, idn_HS p b⟩ ⟨hb, blk_HS p b⟩ ⟨hr, hrS⟩ ⟨(hd n).1, dn_HS p b n⟩ hw
    hinj.2.2.1 (by
      rintro y hy ⟨m, hm, hmy⟩
      obtain ⟨v, -, hv, rfl⟩ := (val_mem _ _ _ _).1 hm
      change Alg.V (p.F b) at v
      change av p b v ∈ N at hv
      obtain rfl : val N G (av p b v) = y := hinj.2.2.1 _ _ _ (hid v hv) hmy
      refine ⟨av p b v, hv, av_HS p b v, rfl, fun q => ?_⟩
      have hvP : v ∉ Alg.P n := fun h => hy ((val_mem _ _ _ _).2 ⟨⟨v, h⟩, hG.top, hv, rfl⟩)
      obtain ⟨u, hu, hmv, -⟩ := exists_mover p hvP
      obtain ⟨g, π, rfl, hgG, hfix, hs⟩ := hn u hu q
      exact ⟨aut p g π, hgG, ⟨map_idn p g π b, map_blk p g π b, hfix r (by simp), map_dn p hu π b,
        fun q' => av_moved p hmv π q'⟩, hs⟩)
    (val N G (av p b (en p b n))) ((val_mem _ _ _ _).2 ⟨en p b n, hG.top, (hd n).2, rfl⟩) _ (hid _ (hd n).2)
  obtain ⟨⟨v, hv⟩, -, hvN, he⟩ := (val_mem _ _ _ _).1 hmem
  obtain ⟨q, -, hq⟩ := (hE _ (hd n).2 _ hvN).1 he
  have := sigma_inj p (X := fun b => Alg.V (p.F b)) (av_ne p hq)
  exact en_not p b n (this ▸ hv)
theorem indep : Ev (fun N G => ∀ b b', b ≠ b' → ¬ Le (Vof (SY p) N G) (val N G (blk p b)) (val N G (blk p b'))) := by
  refine ((ev_names p).and (Ev.filt.and (ev_inj (SY p)))).mono ?_
  rintro N G ⟨hN, hG, hI⟩ b b' hbb ⟨_, ⟨f, hf, hfS, rfl⟩, h1, h2, h3, h4⟩
  obtain ⟨hb, -, hd⟩ := hN b
  obtain ⟨n, hn⟩ := exists_sym p [f] (by simpa using hfS)
  obtain ⟨y, hy⟩ := h2 (val N G (av p b (en p b n))) ((val_mem _ _ _ _).2 ⟨en p b n, hG.top, (hd n).2, rfl⟩)
  obtain ⟨u', hu', v', hv', he⟩ := h1 _ hy
  obtain ⟨-, rfl⟩ := ZFSet.pair_injective he
  obtain ⟨v, -, hv, rfl⟩ := (val_mem _ _ _ _).1 hv'
  change Alg.V (p.F b') at v
  change av p b' v ∈ N at hv
  refine hI f (av p b (en p b n)) (av p b' v) ⟨hf, hfS⟩ ⟨(hd n).2, av_HS p b _⟩ ⟨hv, av_HS p b' v⟩ hy h4 fun q => ?_
  obtain ⟨u, hu, hmv, h1u⟩ := exists_mover p (en_not p b n)
  obtain ⟨g, π, rfl, hgG, hfix, hs⟩ := hn u hu q
  refine ⟨aut p g π, hgG, ⟨hfix f (by simp), ?_, fun q' => av_moved p hmv π q'⟩, hs⟩
  have := map_av p g π b' v
  rwa [h1u b' hbb.symm, one_smul] at this
end Conc
namespace SymZF
theorem supp_of {Q : Type 1} [PartialOrder Q] {S : Supp Q} {τ : Name Q} (e : S.D)
    (h : ∀ g ∈ S.H e, ∀ i : τ.I, ∃ j : τ.I, g (τ.w i) = τ.w j ∧ SEq ((τ.c i).map g) (τ.c j)) :
    ∀ g ∈ S.H e, SEq (τ.map g) τ := by
  intro g hg
  have h2 := h g hg
  have h3 := h g.symm (S.symm_mem e g hg)
  clear h
  obtain ⟨ι, σ, p⟩ := τ
  refine (p1_SEq_def _ _).2 ⟨h2, fun j => ?_⟩
  obtain ⟨i, h4, h5⟩ := h3 j
  refine ⟨i, (g.symm_apply_eq.1 h4).symm, ?_⟩
  have h6 := SEq.map g h5
  rw [p1_symm_map] at h6
  exact h6.symm
end SymZF
namespace Conc
open Cardinal SymZF Gate
variable (p : Par)
noncomputable def tv (α : Ordinal.{0}) (b : Fin p.m) (q : ℕ) (t : G p b) : Name (Cloud.Q (Y p)) :=
  Cloud.cl (Y := Y p) (some α) (show At p (some α) from ⟨b, q, t⟩)
noncomputable def yy (α : Ordinal.{0}) (b : Fin p.m) (q : ℕ) (u : Alg.V (p.F b)) : Name (Cloud.Q (Y p)) :=
  .mk (G p b) (fun t => pr (tv p α b q t) (av p b (t • u))) (fun _ => ⊤)
theorem map_yy (α : Ordinal.{0}) (b : Fin p.m) (q : ℕ) (u : Alg.V (p.F b)) (g : Gr p) (π : Pm p) :
    SEq ((yy p α b q u).map (aut p g π)) (yy p α b q (g.2 α b q • u)) := by
  refine Cloud.SEq.reindex ((Equiv.mulLeft (g.1 b)).trans (Equiv.mulRight (g.2 α b q)⁻¹))
    (fun _ => (aut p g π).map_top) fun t => ?_
  have h1 : SEq ((tv p α b q t).map (aut p g π)) (tv p α b q (g.1 b * t * (g.2 α b q)⁻¹)) :=
    Cloud.map_cl (Y := Y p) g π (some α) (show At p (some α) from ⟨b, q, t⟩)
  have h2 := map_av p g π b (t • u)
  have h3 : (g.1 b * t * (g.2 α b q)⁻¹) • g.2 α b q • u = g.1 b • t • u := by
    rw [mul_smul, inv_smul_smul, mul_smul]
  show SEq ((pr (tv p α b q t) (av p b (t • u))).map (aut p g π))
    (pr (tv p α b q (g.1 b * t * (g.2 α b q)⁻¹)) (av p b ((g.1 b * t * (g.2 α b q)⁻¹) • g.2 α b q • u)))
  rw [map_pr, h3]
  exact SEq.pr h1 h2
theorem yy_ne {α : Ordinal.{0}} {b : Fin p.m} {q q' : ℕ} {u u' : Alg.V (p.F b)} {c : Cloud.Q (Y p)}
    (h : FEq (yy p α b q u) (yy p α b q' u') c) : q = q' ∧ u = u' := by
  obtain ⟨c1, -, t', -, h1⟩ := h.1 (1 : G p b) c le_rfl le_top
  obtain ⟨c2, -, h2, h3⟩ := feq_pr h1
  have e1 : (show At p (some α) from ⟨b, q, (1 : G p b)⟩) = (show At p (some α) from ⟨b, q', t'⟩) := by
    by_contra hne
    exact Cloud.cl_ne (Y := Y p) (b := some α) hne c2 h2
  have e2 : ((q, (1 : G p b)) : ℕ × G p b) = (q', t') := sigma_inj p e1
  have e3 := congrArg Prod.fst e2
  have e4 := congrArg Prod.snd e2
  simp only at e3 e4
  have e5 := sigma_inj p (av_ne p h3)
  subst e4
  rw [one_smul, one_smul] at e5
  exact ⟨e3, e5⟩
theorem yy_HS (α : Ordinal.{0}) (b : Fin p.m) (q : ℕ) (u : Alg.V (p.F b)) : HS (SY p) (yy p α b q u) := by
  obtain ⟨n, hn⟩ := Alg.exists_P u
  let E : Finset (Tp p) := {⟨α, b, q, 1⟩}
  have h0 : #((∅ : Set (Cloud.Pt (Y p)))) ≤ lift.{1} (sup p).mu := by rw [mk_eq_zero]; exact bot_le
  refine (p2_HS_iff (SY p) _).2 ⟨⟨(((n, E) : ℕ × Finset (Tp p)), ⟨∅, h0⟩), ?_⟩, fun t => ?_⟩
  · rintro f ⟨g, hg, π, -, rfl⟩
    have h1 : g.2 α b q = g.1 b := by
      have := hg.2 ⟨α, b, q, 1⟩ (Finset.mem_singleton_self _)
      simpa using this
    have h2 : g.2 α b q • u = u := by
      rw [h1]; exact Alg.H_fix_P (Alg.mem_K.1 hg.1 b) hn
    have h3 := map_yy p α b q u g π
    rwa [h2] at h3
  · exact HS.pr (Cloud.cl_HS (sup p) (cts p) (some α) _) (av_HS p b _)
noncomputable def wd (α : Ordinal.{0}) (b : Fin p.m) : Name (Cloud.Q (Y p)) :=
  .mk (ℕ × {u : Alg.V (p.F b) // u ≠ 0}) (fun z => yy p α b z.1 z.2.1) (fun _ => ⊤)
theorem wd_HS (α : Ordinal.{0}) (b : Fin p.m) : HS (SY p) (wd p α b) := by
  obtain ⟨e⟩ := (SY p).ne
  refine HS.intro (S := SY p) e ?_ fun z => yy_HS p _ _ _ _
  rintro f ⟨g, hg, π, -, rfl⟩ ⟨q, u, hu⟩
  exact ⟨(q, ⟨g.2 α b q • u, (smul_ne_zero_iff_ne _).2 hu⟩), (aut p g π).map_top, map_yy p α b q u g π⟩
theorem exists_mv {b : Fin p.m} {u : Alg.V (p.F b)} (hu : u ≠ 0) : ∃ d : G p b, d • u ≠ u := by
  by_contra hcon
  push_neg at hcon
  apply hu
  have h := (Alg.fixed_iff 0 u).1 fun h _ => hcon h
  ext i
  exact h i (Nat.zero_le _)
theorem wmvt {l : List (Name (Cloud.Q (Y p)))} {n : ℕ} {E : Finset (Tp p)} {C : Set (Cloud.Pt (Y p))}
    (hC : #C ≤ lift.{1} (sup p).mu)
    (hl : ∀ g ∈ (SY p).H (((n, E) : ℕ × Finset (Tp p)), ⟨C, hC⟩), ∀ τ ∈ l, SEq (τ.map g) τ)
    (α : Ordinal.{0}) (b : Fin p.m) (q : ℕ) (hq : ∀ t, (⟨α, b, q, t⟩ : Tp p) ∉ E)
    {u : Alg.V (p.F b)} (hu : u ≠ 0) : Cloud.Mvt (sup p) (some α) l (yy p α b q u) := by
  classical
  intro c
  obtain ⟨d, hd⟩ := exists_mv p hu
  let g : Gr p := (1, fun α' b' q' => if α' = α ∧ q' = q then (Pi.mulSingle b d : ∀ b, G p b) b' else 1)
  have hg2 : g.2 α b q = d := by
    show (if α = α ∧ q = q then (Pi.mulSingle b d : ∀ b, G p b) b else 1) = d
    rw [if_pos ⟨rfl, rfl⟩, Pi.mulSingle_eq_same]
  have hg : g ∈ HA p (n, E) := by
    refine ⟨one_mem _, fun e he => ?_⟩
    have h1 : g.2 e.1 e.2.1 e.2.2.1 = 1 := by
      show (if e.1 = α ∧ e.2.2.1 = q then (Pi.mulSingle b d : ∀ b, G p b) e.2.1 else 1) = 1
      split_ifs with h
      · refine Pi.mulSingle_eq_of_ne ?_ _
        rintro rfl
        obtain ⟨α', b', q', t'⟩ := e
        obtain ⟨rfl, rfl⟩ := h
        exact hq _ he
      · rfl
    rw [h1]
    show (1 : G p e.2.1) = e.2.2.2⁻¹ * 1 * e.2.2.2
    group
  have hΛ : ∀ b' ∉ ({some α} : Set (Option Ordinal.{0})), ∀ a : At p b', g • a = a := by
    rintro (_ | β) hb' ⟨b1, a⟩
    · show (⟨b1, (1 : G p b1) • a⟩ : Σ b : Fin p.m, Alg.V (p.F b)) = ⟨b1, a⟩
      rw [one_smul]
    · obtain ⟨q', t⟩ := a
      have hne : β ≠ α := fun h => hb' (by rw [h]; rfl)
      have h1 : g.2 β b1 q' = 1 := if_neg fun h => hne h.1
      show (⟨b1, q', (1 : G p b1) * t * (g.2 β b1 q')⁻¹⟩ : Σ b : Fin p.m, ℕ × G p b) = ⟨b1, q', t⟩
      rw [h1]; simp
  obtain ⟨π, h1, h2, -, h4⟩ := Cloud.cmp (sup p) {some α} g hΛ (n, E) hg C hC ∅ (Cloud.J (Y p)).empty c
  refine ⟨aut p g π, ⟨g, π, rfl⟩, ⟨hl _ ⟨g, hg, π, h1, rfl⟩, ?_, ?_⟩, h4⟩
  · intro σ hσ
    exact map_fix fun c hc => Cloud.au_off (Y := Y p) (Λ := {some α}) hΛ h2 (hσ c hc)
  · intro c hc
    have h5 := hc.trans ((map_yy p α b q u g π).feq c)
    rw [hg2] at h5
    exact hd (yy_ne p h5).2.symm
theorem ev_wcover : Ev (fun N G => ∀ (l : List (Name (Cloud.Q (Y p)))), (∀ τ ∈ l, τ ∈ N ∧ HS (SY p) τ) →
    ∀ (α : Ordinal.{0}) (b : Fin p.m), tv p α b 0 1 ∈ N →
      ∃ D ∈ N, HS (SY p) D ∧ Le (Vof (SY p) N G) (val N G D) (val N G (blk p b)) ∧
        ∀ q u, u ≠ 0 → yy p α b q u ∈ N → val N G (yy p α b q u) ∉ val N G D →
          Cloud.Mvt (sup p) (some α) (D :: l) (yy p α b q u)) := by
  have h1 := Ev.skv (Q := Cloud.Q (Y p)) (m := 2) (fun _ L DJ => ∃ (α : Ordinal.{0}) (b : Fin p.m)
    (l : List (Name (Cloud.Q (Y p)))) (I : Type) (x y : I → Name (Cloud.Q (Y p))),
    L = tv p α b 0 1 :: l ∧ SymZF.Gr (DJ 0) (DJ 1) I x y ∧ (∀ i q, FMem (y i) (blk p b) q) ∧
      (∀ i j q, FEq (x i) (x j) q → i = j) ∧ (∀ i j q, FEq (y i) (y j) q → i = j) ∧
      HS (SY p) (DJ 0) ∧ HS (SY p) (DJ 1) ∧ ∀ q u, u ≠ 0 → (¬ ∃ i, x i = yy p α b q u) →
        Cloud.Mvt (sup p) (some α) (DJ 0 :: l) (yy p α b q u))
    (fun _ _ _ _ _ h => h)
  refine (Ev.filt.and ((ev_graph (Q := Cloud.Q (Y p))).and
    ((Ev.all fun b => Ev.const (blk p b)).and h1))).mono ?_
  rintro N G ⟨hG, hgr, hB, h1⟩ l hl α b hcl
  obtain ⟨⟨⟨n, E⟩, C, hC⟩, he⟩ := Cloud.csupp (S := SY p) l (fun τ hτ => (hl τ hτ).2)
  obtain ⟨e, hev⟩ := Alg.V_equiv (F := p.F b)
  have : Infinite (p.F b) := CharZero.infinite _
  let c : ℕ → p.F b := Infinite.natEmbedding (p.F b)
  have hcinj : Function.Injective c := (Infinite.natEmbedding (p.F b)).injective
  let Q0 := {q : ℕ // ∃ t, (⟨α, b, q, t⟩ : Tp p) ∈ E}
  let tq : Q0 → Conc.G p b := fun q => q.2.choose
  have htq : ∀ q : Q0, (⟨α, b, q.1, tq q⟩ : Tp p) ∈ E := fun q => q.2.choose_spec
  let I : Type := Q0 × {u : Alg.V (p.F b) // u ≠ 0}
  let x : I → Name (Cloud.Q (Y p)) := fun i => yy p α b i.1.1 i.2.1
  let y : I → Name (Cloud.Q (Y p)) := fun i => av p b (e.symm (tq i.1 • i.2.1, c i.1.1))
  let D : Name (Cloud.Q (Y p)) := .mk I x (fun _ => ⊤)
  let J : Name (Cloud.Q (Y p)) := .mk I (fun i => pr (x i) (y i)) (fun _ => ⊤)
  have hsm : HA p (max n 1, E) ≤ HA p (n, E) := HA_anti p (le_max_left _ _) (Finset.Subset.refl _)
  have hd : ∀ g ∈ HA p (max n 1, E), ∀ i : I, tq i.1 • g.2 α b i.1.1 • i.2.1 = g.1 b • tq i.1 • i.2.1 := by
    intro g hg i
    have h2 := hg.2 _ (htq i.1)
    simp only at h2
    rw [h2, mul_smul, mul_smul, smul_inv_smul]
  have hD : ∀ f ∈ (SY p).H (((max n 1, E) : ℕ × Finset (Tp p)), ⟨C, hC⟩), SEq (D.map f) D := by
    refine supp_of (S := SY p) (((max n 1, E) : ℕ × Finset (Tp p)), ⟨C, hC⟩) ?_
    rintro f ⟨g, hg, π, -, rfl⟩ ⟨q, u, hu⟩
    exact ⟨(q, ⟨g.2 α b q.1 • u, (smul_ne_zero_iff_ne _).2 hu⟩), (aut p g π).map_top,
      map_yy p α b q.1 u g π⟩
  have hJ : ∀ f ∈ (SY p).H (((max n 1, E) : ℕ × Finset (Tp p)), ⟨C, hC⟩), SEq (J.map f) J := by
    refine supp_of (S := SY p) (((max n 1, E) : ℕ × Finset (Tp p)), ⟨C, hC⟩) ?_
    rintro f ⟨g, hg, π, -, rfl⟩ ⟨q, u, hu⟩
    refine ⟨(q, ⟨g.2 α b q.1 • u, (smul_ne_zero_iff_ne _).2 hu⟩), (aut p g π).map_top, ?_⟩
    show SEq ((pr (yy p α b q.1 u) (av p b (e.symm (tq q • u, c q.1)))).map (aut p g π))
      (pr (yy p α b q.1 (g.2 α b q.1 • u)) (av p b (e.symm (tq q • g.2 α b q.1 • u, c q.1))))
    rw [map_pr]
    refine SEq.pr (map_yy p α b q.1 u g π) ?_
    have h2 := map_av p g π b (e.symm (tq q • u, c q.1))
    have h3 : g.1 b • e.symm (tq q • u, c q.1) = e.symm (tq q • g.2 α b q.1 • u, c q.1) := by
      rw [hd g hg (q, ⟨u, hu⟩), Equiv.eq_symm_apply,
        hev _ (Alg.H_anti (le_max_right _ _) (Alg.mem_K.1 hg.1 b)), Equiv.apply_symm_apply]
    rwa [h3] at h2
  have hDS : HS (SY p) D := (p2_HS_iff _ _).2 ⟨⟨_, hD⟩, fun i => yy_HS p _ _ _ _⟩
  have hJS : HS (SY p) J := (p2_HS_iff _ _).2 ⟨⟨_, hJ⟩, fun i => HS.pr (yy_HS p _ _ _ _) (av_HS p _ _)⟩
  have c1 : ∀ (i j : I) (q : Cloud.Q (Y p)), FEq (x i) (x j) q → i = j := by
    rintro ⟨q, u⟩ ⟨q', u'⟩ r hr
    obtain ⟨h2, h3⟩ := yy_ne p hr
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
  have c2 : ∀ (i j : I) (q : Cloud.Q (Y p)), FEq (y i) (y j) q → i = j := by
    rintro ⟨q, u⟩ ⟨q', u'⟩ r hr
    have h2 := e.symm.injective (sigma_inj p (av_ne p hr))
    have h3 : q = q' := Subtype.ext (hcinj (congrArg Prod.snd h2))
    subst h3
    have h4 : tq q • u.1 = tq q • u'.1 := congrArg Prod.fst h2
    exact Prod.ext rfl (Subtype.ext (smul_left_cancel _ h4))
  have c3 : ∀ q u, u ≠ 0 → (¬ ∃ i, x i = yy p α b q u) → Cloud.Mvt (sup p) (some α) (D :: l) (yy p α b q u) := by
    intro q u hu hno
    refine wmvt p hC (n := max n 1) (E := E) ?_ α b q ?_ hu
    · intro g hg τ hτ
      rcases List.mem_cons.1 hτ with rfl | hτ
      · exact hD g hg
      · obtain ⟨g', hg', π, hπ, rfl⟩ := hg
        refine he _ ⟨g', hsm hg', π, fun b a ξ hc ha => hπ b a ξ hc (fun k hk => ha k (hsm hk)), rfl⟩ τ hτ
    · intro t ht
      exact hno ⟨(⟨q, t, ht⟩, ⟨u, hu⟩), rfl⟩
  obtain ⟨_, -, -, DJ, hDJ, α', b', l', I', x', y', e1, e3, e4, e5, e6, e7, e8, e9⟩ :=
    h1 ⊤ hG.top (tv p α b 0 1 :: l) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hcl
      · exact (hl x hx).1) ⟨![D, J], α, b, l, I, x, y, rfl, ⟨rfl, rfl⟩,
        fun i q => FMem.child (blk p b) (e.symm (tq i.1 • i.2.1, c i.1.1)) le_top, c1, c2, hDS, hJS, c3⟩
  obtain ⟨e10, rfl⟩ := List.cons.inj e1
  have e11 := Cloud.cl_inj (Y := Y p) e10
  obtain ⟨rfl, rfl⟩ : α = α' ∧ b = b' := by
    have h2 := congrArg Sigma.fst e11
    have h3 : α = α' := Option.some.inj h2
    subst h3
    have h4 : (show At p (some α) from ⟨b, 0, 1⟩) = (show At p (some α) from ⟨b', 0, 1⟩) :=
      eq_of_heq (Sigma.mk.inj_iff.1 e11).2
    exact ⟨rfl, congrArg Sigma.fst h4⟩
  refine ⟨DJ 0, hDJ 0, e7, ⟨val N G (DJ 1), ⟨_, hDJ 1, e8, rfl⟩,
    hgr (DJ 0) (blk p b) (DJ 1) (hDJ 0) (hB b) (hDJ 1) ⟨I', x', y', e3, e4, e5, e6⟩⟩, ?_⟩
  intro q u hu hN hnot
  refine e9 q u hu ?_
  rintro ⟨i, hi⟩
  apply hnot
  rw [e3.1, val_mem]
  refine ⟨i, hG.top, ?_, ?_⟩
  · show x' i ∈ N; rw [hi]; exact hN
  · show _ = val N G (x' i); rw [hi]
theorem ev_wmoved : Ev (fun N _ => ∀ (l : List (Name (Cloud.Q (Y p)))), (∀ τ ∈ l, τ ∈ N ∧ HS (SY p) τ) →
    ∀ (α : Ordinal.{0}) (b : Fin p.m), tv p α b 0 1 ∈ N →
      ∃ q u, u ≠ 0 ∧ yy p α b q u ∈ N ∧ Cloud.Mvt (sup p) (some α) l (yy p α b q u)) := by
  classical
  refine (Ev.sk (Q := Cloud.Q (Y p)) (fun L z => ∃ (α : Ordinal.{0}) (b : Fin p.m)
    (l : List (Name (Cloud.Q (Y p)))) (q : ℕ) (u : Alg.V (p.F b)), L = tv p α b 0 1 :: l ∧
      z = yy p α b q u ∧ u ≠ 0 ∧ Cloud.Mvt (sup p) (some α) l (yy p α b q u))).mono ?_
  intro N _ h l hl α b hcl
  obtain ⟨⟨⟨n, E⟩, C, hC⟩, he⟩ := Cloud.csupp (S := SY p) l (fun τ hτ => (hl τ hτ).2)
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (E.image fun e => e.2.2.1)
  have hu : (Finsupp.single (0, false) 1 : Alg.V (p.F b)) ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]; exact one_ne_zero
  obtain ⟨z, hz, α', b', l', q', u', e1, rfl, e2, e3⟩ := h (tv p α b 0 1 :: l) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hcl
    · exact (hl x hx).1) ⟨_, α, b, l, q, _, rfl, rfl, hu,
      wmvt p hC he α b q (fun t ht => hq (Finset.mem_image.2 ⟨_, ht, rfl⟩)) hu⟩
  obtain ⟨e10, rfl⟩ := List.cons.inj e1
  have e11 := Cloud.cl_inj (Y := Y p) e10
  obtain ⟨rfl, rfl⟩ : α = α' ∧ b = b' := by
    have h2 := congrArg Sigma.fst e11
    have h3 : α = α' := Option.some.inj h2
    subst h3
    have h4 : (show At p (some α) from ⟨b, 0, 1⟩) = (show At p (some α) from ⟨b', 0, 1⟩) :=
      eq_of_heq (Sigma.mk.inj_iff.1 e11).2
    exact ⟨rfl, congrArg Sigma.fst h4⟩
  exact ⟨q', u', e2, hz, e3⟩
theorem ev_wild
    (htr : Ev (fun N G => ∀ x ∈ Vof (SY p) N G, ∀ y ∈ Vof (SY p) N G, ∀ z ∈ Vof (SY p) N G,
      Le (Vof (SY p) N G) x y → Le (Vof (SY p) N G) y z → Le (Vof (SY p) N G) x z)) :
    Ev (fun N G => ∀ (s : Finset ZFSet.{0}) (b : Fin p.m), (∀ X ∈ s, X ∈ Vof (SY p) N G) →
      ∃ U ∈ Vof (SY p) N G, ∀ x ∈ s, ¬ Le (Vof (SY p) N G) U x ∧
          (Le (Vof (SY p) N G) x U → Le (Vof (SY p) N G) x (val N G (blk p b)))) := by
  have h1 := Ev.all fun b : Fin p.m => Ev.skv (Q := Cloud.Q (Y p)) (m := 2) (fun _ l y =>
    ∃ α : Ordinal.{0}, y 0 = wd p α b ∧ y 1 = tv p α b 0 1 ∧ ∀ τ ∈ l, Cloud.Off (Y := Y p) (some α) τ)
    (fun _ _ _ _ _ h => h)
  refine (Ev.filt.and (h1.and ((ev_wcover p).and ((ev_wmoved p).and
    ((ev_fun (SY p)).and ((ev_inj (SY p)).and (htr.and (Ev.all fun b => Ev.const (blk p b))))))))).mono ?_
  rintro N G ⟨hG, h1, hcov, hmv, hfun, hinj, htr, hB⟩ s b hs
  obtain ⟨l, hl, hls⟩ := Cloud.exists_names s hs
  obtain ⟨C, hC, hoff⟩ := Cloud.exists_off l
  obtain ⟨α0, hα0⟩ : ∃ α : Ordinal.{0}, (some α : Option Ordinal.{0}) ∉ C := by
    by_contra hcon
    push_neg at hcon
    haveI : Small.{0} C := hC
    have : Small.{0} Ordinal.{0} :=
      small_of_injective (f := fun α : Ordinal.{0} => (⟨some α, hcon α⟩ : C)) (by
        intro α β h
        exact Option.some.inj (congrArg Subtype.val h))
    exact not_small_ordinal.{0} this
  obtain ⟨_, -, -, yv, hyN, α, e1, e2, hb⟩ := h1 b ⊤ hG.top l (fun τ hτ => (hl τ hτ).1)
    ⟨![wd p α0 b, tv p α0 b 0 1], α0, rfl, rfl, hoff _ hα0⟩
  have hU : wd p α b ∈ N := e1 ▸ hyN 0
  have ht : tv p α b 0 1 ∈ N := e2 ▸ hyN 1
  have hUV : val N G (wd p α b) ∈ Vof (SY p) N G := ⟨_, hU, wd_HS p α b, rfl⟩
  have hBV : val N G (blk p b) ∈ Vof (SY p) N G := ⟨_, hB b, blk_HS p b, rfl⟩
  have memU : ∀ v ∈ val N G (wd p α b), ∃ q u, u ≠ 0 ∧ yy p α b q u ∈ N ∧ v = val N G (yy p α b q u) := by
    intro v hv
    obtain ⟨⟨q, u, hu⟩, _, h2, h3⟩ := (val_mem _ _ _ _).1 hv
    exact ⟨q, u, hu, h2, h3⟩
  refine ⟨_, hUV, ?_⟩
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := hls x hx
  have hoffc : ∀ u ∈ val N G τ, ∃ σ ∈ N, HS (SY p) σ ∧ Cloud.Off (Y := Y p) (some α) σ ∧ u = val N G σ := by
    intro u hu
    obtain ⟨i, _, h2, h3⟩ := (val_mem _ _ _ _).1 hu
    exact ⟨_, h2, (hl τ hτ).2.child i, (hb τ hτ).child i, h3⟩
  constructor
  · rintro ⟨_, ⟨f, hf, hfS, rfl⟩, hinjf⟩
    obtain ⟨q, u, hu, hξ, hξm⟩ := hmv [f] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨hf, hfS⟩) α b ht
    obtain ⟨v, hv⟩ := hinjf.2.1 (val N G (yy p α b q u))
      ((val_mem _ _ _ _).2 ⟨(q, ⟨u, hu⟩), hG.top, hξ, rfl⟩)
    obtain ⟨u', -, v', hv', e⟩ := hinjf.1 _ hv
    obtain ⟨-, rfl⟩ := ZFSet.pair_injective e
    obtain ⟨σ, hσ, hσS, hσo, rfl⟩ := hoffc v hv'
    refine hinj f (yy p α b q u) σ ⟨hf, hfS⟩ ⟨hξ, yy_HS p _ _ _ _⟩ ⟨hσ, hσS⟩ hv hinjf.2.2.2 fun q => ?_
    obtain ⟨h, hh, ⟨h3, h4, h5⟩, h6⟩ := hξm q
    exact ⟨h, hh, ⟨h3 f (by simp), by rw [h4 σ hσo]; exact SEq.refl _, h5⟩, h6⟩
  · rintro ⟨_, ⟨f, hf, hfS, rfl⟩, hinjf⟩
    obtain ⟨D, hD, hDS, hDle, hDm⟩ := hcov [f] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨hf, hfS⟩) α b ht
    refine htr _ (hs _ hx) _ ⟨D, hD, hDS, rfl⟩ _ hBV ⟨_, ⟨f, hf, hfS, rfl⟩, ?_, hinjf.2⟩ hDle
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hinjf.1 z hz
    refine ⟨u, hu, v, ?_, rfl⟩
    by_contra hvD
    obtain ⟨q, w, hw, hξ, rfl⟩ := memU v hv
    obtain ⟨σ, hσ, hσS, hσo, rfl⟩ := hoffc u hu
    refine hfun f σ (yy p α b q w) ⟨hf, hfS⟩ ⟨hσ, hσS⟩ ⟨hξ, yy_HS p _ _ _ _⟩ hz hinjf.2.2.1 fun c => ?_
    obtain ⟨h, hh, ⟨h3, h4, h5⟩, h6⟩ := hDm q w hw hξ hvD c
    exact ⟨h, hh, ⟨h3 f (by simp), by rw [h4 σ hσo]; exact SEq.refl _, h5⟩, h6⟩
end Conc
namespace Fin1
open SymZF Cloud
theorem htr (p : Conc.Par) : Ev (fun N G => ∀ x ∈ Vof (Asm.S p) N G, ∀ y ∈ Vof (Asm.S p) N G,
    ∀ z ∈ Vof (Asm.S p) N G, Gate.Le (Vof (Asm.S p) N G) x y → Gate.Le (Vof (Asm.S p) N G) y z →
      Gate.Le (Vof (Asm.S p) N G) x z) :=
  (Asm.hZ p).mono fun N G h x hx y hy z hz h1 h2 =>
    Gate.le_trans (fun _ ha _ hb => Vof_transitive _ _ _ ha hb) h hx hy hz h1 h2
theorem wildtop (p : Conc.Par) (hm : 0 < p.m) : Asm.HWildtop p := by
  have h := ev_wildtop (Conc.sup p) (Conc.cts p) (Asm.hZ p) (by
    intro C hC
    haveI : Small.{0} C := hC
    by_contra hcon
    push Not at hcon
    have hin : ∀ α : Ordinal.{0}, (some α : Option Ordinal.{0}) ∈ C := by
      intro α
      by_contra hα
      exact (hcon (some α) hα).false (show Conc.At p (some α) from ⟨⟨0, hm⟩, 0, 1⟩)
    have : Small.{0} Ordinal.{0} :=
      small_of_injective (f := fun α : Ordinal.{0} => (⟨some α, hin α⟩ : C)) (by
        intro α β h
        exact Option.some.inj (congrArg Subtype.val h))
    exact not_small_ordinal.{0} this) (Asm.T p.r) (Cardinal.mk_out _) (htr p)
  refine ((Asm.hZ p).and ((Asm.alephs p).and h)).mono ?_
  rintro N G ⟨hZ, ⟨-, ht, -, htW, -⟩, h⟩ s hs
  obtain ⟨U, hU, h1, h2⟩ := h s hs
  refine ⟨U, hU, h1, fun X hX => ⟨(h2 X hX).1, fun hl => ?_⟩⟩
  exact Gate.zwo_down (fun _ ha _ hb => Vof_transitive _ _ _ ha hb) hZ (hs X hX) ht htW ((h2 X hX).2 hl)
theorem final (h_min : ∀ p, Asm.HMin p) : type_of% @OMA.S_mo_82972.main := by
  refine Gate.main_of_ZData ?_
  intro m r l hm0 hl
  obtain ⟨p, hm, hr, hl'⟩ := Conc.exists_par m r l hl
  subst hm
  subst hr
  obtain rfl : l = p.l := funext fun b => (hl' b).symm
  exact gateway_of (Asm.hZ p) (P := fun V => Nonempty (Gate.ZData V p.m p.r p.l))
    (Asm.zdata p (Conc.bW p) ((Conc.indep p).mono fun N G h b b' hl => by_contra fun hne => h b b' hne hl) (h_min p) (Conc.ev_wild p (htr p)) (wildtop p hm0))
end Fin1
namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
def Fp (d : Z.DA) (C : Set (Pt Y)) (b : Y.L) (a : Y.A b) : Set (Y.T b) :=
  {ξ | (⟨b, a, ξ⟩ : Pt Y) ∈ C ∧ Fx Z d a}
theorem Fp_lt (d : Z.DA) (C : Set (Pt Y)) (hC : #C ≤ lift.{1} Z.mu) (b : Y.L) (a : Y.A b) :
    #(Fp Z d C b a) < #(Y.T b) := by
  refine lt_of_le_of_lt ?_ (Z.lt b)
  have h : lift.{1} #(Fp Z d C b a) ≤ lift.{0} #C := by
    refine Cardinal.lift_mk_le_lift_mk_of_injective (f := fun ξ : Fp Z d C b a =>
      (⟨⟨b, a, ξ.1⟩, ξ.2.1⟩ : C)) ?_
    intro ξ ξ' h
    have h1 := congrArg Subtype.val h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h1
    exact Subtype.ext h1
  rw [← Cardinal.lift_le.{1}]
  exact h.trans (by simpa using hC)
abbrev Pm (Y : Sys) : Type 1 := ∀ b, Y.A b → Equiv.Perm (Y.T b)
def ap (π : Pm Y) : Q Y ≃o Q Y := letI := Y.grp; au (1 : Y.Gp) π
theorem ap_apply (π : Pm Y) (p : Q Y) (b : Y.L) (a : Y.A b) (ξ η : Y.T b) :
    (ap π p).1 ⟨b, a, ξ, η⟩ = p.1 ⟨b, a, (π b a).symm ξ, η⟩ := by
  letI := Y.grp
  letI := Y.act
  show p.1 ⟨b, (1 : Y.Gp)⁻¹ • a, (π b ((1 : Y.Gp)⁻¹ • a)).symm ξ, η⟩ = _
  rw [inv_one, one_smul]
theorem au_apply (g : Y.Gp) (π : Pm Y) (p : Q Y) (b : Y.L) (a : Y.A b) (ξ η : Y.T b) :
    letI := Y.grp; letI := Y.act
    (au g π p).1 ⟨b, a, ξ, η⟩ = p.1 ⟨b, g⁻¹ • a, (π b (g⁻¹ • a)).symm ξ, η⟩ := rfl
theorem ap_au (π : Pm Y) (g : Y.Gp) (ρ : Pm Y) :
    (ap π).trans (au g ρ) = au g (fun b a => (π b a).trans (ρ b a)) := by
  letI := Y.grp
  letI := Y.act
  unfold ap
  rw [au_trans, mul_one]
  congr 1
  funext b a
  rw [one_smul]
theorem au_ap (g : Y.Gp) (ρ : Pm Y) (π : Pm Y) : letI := Y.grp; letI := Y.act
    (au g ρ).trans (ap π) = au g (fun b a => (ρ b a).trans (π b (g • a))) := by
  letI := Y.grp
  letI := Y.act
  unfold ap
  rw [au_trans, one_mul]
theorem ap_trans (π ρ : Pm Y) : (ap π).trans (ap ρ) = ap (fun b a => (π b a).trans (ρ b a)) :=
  ap_au π _ ρ
theorem ap_symm (π : Pm Y) : (ap π).symm = ap (fun b a => (π b a).symm) := by
  letI := Y.grp
  letI := Y.act
  unfold ap
  rw [au_symm, inv_one]
  congr 1
  funext b a
  rw [one_smul]
theorem ap_mem {d : Z.DA} {C : Set (Pt Y)} {hC : #C ≤ lift.{1} Z.mu} {π : Pm Y}
    (h : Kp Z d C π) : ap π ∈ (SS Z).H (d, ⟨C, hC⟩) := by
  letI := Y.grp
  exact ⟨1, one_mem _, π, h, rfl⟩
theorem ap_G (π : Pm Y) : ap π ∈ (SS Z).G := ⟨_, π, rfl⟩
def Ps (A : ∀ b, Y.A b → Set (Y.T b)) : Set (K Y) := {x | x.2.2.1 ∈ A x.1 x.2.1}
include Z in
theorem feq_res {A : ∀ b, Y.A b → Set (Y.T b)} (hA : ∀ b a, #(A b a) < #(Y.T b))
    {σ τ : Name (Q Y)} (hσ : ∀ π : Pm Y, (∀ b a, ∀ ξ ∈ A b a, π b a ξ = ξ) → SEq (σ.map (ap π)) σ)
    (hτ : ∀ π : Pm Y, (∀ b a, ∀ ξ ∈ A b a, π b a ξ = ξ) → SEq (τ.map (ap π)) τ) {q : Q Y}
    (h : FEq σ τ q) : FEq σ τ (PF.Cd.res (Ps A) q) := by
  letI := Y.grp
  letI := Y.act
  refine FEq.loc fun t ht => ?_
  obtain ⟨π, h1, h2⟩ := exists_move Y 1 A (P := q.dom) (D := t.dom) hA q.2 t.2
  have hag : PF.Cd.Agree (ap π q) t := by
    refine PF.act_agree (mv_pres Y 1 π) (B := Ps A) ?_ ht ?_
    · rintro ⟨b, a, ξ, η⟩ hx
      show (⟨b, (1 : Y.Gp) • a, π b a ξ, η⟩ : K Y) = _
      rw [one_smul, h1 b a ξ hx]
    · rintro ⟨b, a, ξ, η⟩ hx hB
      exact h2 b a ξ η hx hB
  refine ⟨PF.Cd.join (ap π q) t, PF.Cd.join_right hag, ?_⟩
  have h3 := (FEq.map (ap π) h).mono (PF.Cd.join_left (ap π q) t)
  exact ((hσ π h1).symm.feq _).trans (h3.trans ((hτ π h1).feq _))
include Z in
theorem fmem_res {A : ∀ b, Y.A b → Set (Y.T b)} (hA : ∀ b a, #(A b a) < #(Y.T b))
    {σ τ : Name (Q Y)} (hσ : ∀ π : Pm Y, (∀ b a, ∀ ξ ∈ A b a, π b a ξ = ξ) → SEq (σ.map (ap π)) σ)
    (hτ : ∀ π : Pm Y, (∀ b a, ∀ ξ ∈ A b a, π b a ξ = ξ) → SEq (τ.map (ap π)) τ) {q : Q Y}
    (h : FMem σ τ q) : FMem σ τ (PF.Cd.res (Ps A) q) := by
  letI := Y.grp
  letI := Y.act
  refine FMem.loc fun t ht => ?_
  obtain ⟨π, h1, h2⟩ := exists_move Y 1 A (P := q.dom) (D := t.dom) hA q.2 t.2
  have hag : PF.Cd.Agree (ap π q) t := by
    refine PF.act_agree (mv_pres Y 1 π) (B := Ps A) ?_ ht ?_
    · rintro ⟨b, a, ξ, η⟩ hx
      show (⟨b, (1 : Y.Gp) • a, π b a ξ, η⟩ : K Y) = _
      rw [one_smul, h1 b a ξ hx]
    · rintro ⟨b, a, ξ, η⟩ hx hB
      exact h2 b a ξ η hx hB
  refine ⟨PF.Cd.join (ap π q) t, PF.Cd.join_right hag, ?_⟩
  have h3 := (FMem.map (ap π) h).mono (PF.Cd.join_left (ap π q) t)
  exact h3.congr ((hσ π h1).feq _) ((hτ π h1).feq _)
theorem swap_perm {X : Type} (A : Set X) (ω : Equiv.Perm X) (hd : ∀ x ∈ A, ω x ∉ A) :
    ∃ σ : Equiv.Perm X, (∀ x ∈ A, σ x = ω x) ∧ ∀ x, x ∉ A → (∀ y ∈ A, ω y ≠ x) → σ x = x := by
  classical
  let f : X → X := fun x => if x ∈ A then ω x else if ω.symm x ∈ A then ω.symm x else x
  have h1 : ∀ x ∈ A, f x = ω x := fun x hx => if_pos hx
  have h2 : ∀ x ∈ A, f (ω x) = x := fun x hx => by
    show (if ω x ∈ A then _ else if ω.symm (ω x) ∈ A then ω.symm (ω x) else ω x) = x
    rw [if_neg (hd x hx), ω.symm_apply_apply, if_pos hx]
  have h3 : ∀ x, x ∉ A → ω.symm x ∉ A → f x = x := fun x hx hx' =>
    (if_neg hx).trans (if_neg hx')
  have hf : ∀ x, f (f x) = x := by
    intro x
    by_cases hx : x ∈ A
    · rw [h1 x hx, h2 x hx]
    · by_cases hx' : ω.symm x ∈ A
      · have h4 := h2 _ hx'
        rw [ω.apply_symm_apply] at h4
        rw [h4, h1 _ hx', ω.apply_symm_apply]
      · rw [h3 x hx hx', h3 x hx hx']
  exact ⟨⟨f, f, hf, hf⟩, h1, fun x hx hy => h3 x hx fun h =>
    hy _ h (ω.apply_symm_apply x)⟩
theorem agree_join {K : Type 1} {I : PF.Idl K} {p q r : PF.Cd I} (h : PF.Cd.Agree p r)
    (h' : PF.Cd.Agree q r) : PF.Cd.Agree (PF.Cd.join p q) r := by
  intro x b c hb hc
  have hb' : (p.1 x).orElse (fun _ => q.1 x) = some b := hb
  cases hp : p.1 x with
  | none => rw [hp] at hb'; exact h' x b c hb' hc
  | some b' =>
    rw [hp] at hb'
    exact h x b c (hp.trans hb') hc
theorem all_eq {d : Z.DA} {C C' : Set (Pt Y)} {hC : #C ≤ lift.{1} Z.mu}
    {hC' : #C' ≤ lift.{1} Z.mu} (hCC : C ⊆ C') {τ : Name (Q Y)}
    (hτ : ∀ h ∈ (SS Z).H (d, ⟨C', hC'⟩), SEq (τ.map h) τ) {π₀ : Pm Y} (h0 : Kp Z d C π₀)
    (hgen : ∀ b a ξ, ξ ∈ Fp Z d C' b a → ξ ∉ Fp Z d C b a → π₀ b a ξ ∉ Fp Z d C' b a) {q : Q Y}
    (hq : FEq τ (τ.map (ap π₀)) q) :
    ∀ h ∈ (SS Z).H (d, ⟨C, hC⟩), ∀ t ≤ q, t ≤ h q → FEq τ (τ.map h) t := by
  letI := Y.grp
  letI := Y.act
  rintro h ⟨γ, hγ, ρ, hρ, rfl⟩ t ht ht'
  let F := Fp Z d C
  let F' := Fp Z d C'
  have hFF : ∀ b a, F b a ⊆ F' b a := fun b a ξ h => ⟨hCC h.1, h.2⟩
  let A : ∀ b, Y.A b → Set (Y.T b) := fun b a => π₀ b a '' (F' b a \ F b a)
  have hF' : ∀ b a, #(F' b a) < #(Y.T b) := Fp_lt Z d C' hC'
  have hA : ∀ b a, #(A b a) < #(Y.T b) := fun b a =>
    (mk_image_le.trans (mk_le_mk_of_subset Set.diff_subset)).trans_lt (hF' b a)
  have hAF : ∀ b a, ∀ x ∈ A b a, x ∉ F' b a := by
    rintro b a _ ⟨ξ, hξ, rfl⟩; exact hgen b a ξ hξ.1 hξ.2
  have hAfx : ∀ b a, ∀ x ∈ A b a, Fx Z d a := by
    rintro b a _ ⟨ξ, hξ, rfl⟩; exact hξ.1.2
  let B : ∀ b, Y.A b → Set (Y.T b) := fun b a => F' b a ∪ A b a
  have hB : ∀ b a, #(B b a) < #(Y.T b) := fun b a => by
    have := Y.inf b
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk _) (hF' b a) (hA b a))
  have hq' : FEq τ (τ.map (ap π₀)) (PF.Cd.res (Ps B) q) := by
    refine feq_res Z hB (fun π hπ => hτ _ (ap_mem Z fun b a ξ hc ha => hπ b a ξ (Or.inl ⟨hc, ha⟩)))
      (fun π hπ => ?_) hq
    have h1 : (ap π₀).trans (ap π) =
        (ap (fun b a => ((π₀ b a).trans (π b a)).trans (π₀ b a).symm)).trans (ap π₀) := by
      rw [ap_trans, ap_trans]
      congr 1
      funext b a
      ext x; simp
    rw [map_map, h1, ← map_map]
    refine SEq.map _ (hτ _ (ap_mem Z fun b a ξ hc ha => ?_))
    show (π₀ b a).symm (π b a (π₀ b a ξ)) = ξ
    rw [Equiv.symm_apply_eq]
    by_cases hξ : ξ ∈ F b a
    · have h2 : π₀ b a ξ = ξ := h0 b a ξ hξ.1 ha
      rw [h2]; exact hπ b a ξ (Or.inl ⟨hc, ha⟩)
    · exact hπ b a _ (Or.inr ⟨ξ, ⟨⟨hc, ha⟩, hξ⟩, rfl⟩)
  refine FEq.loc fun t₁ ht₁ => ?_
  have hκ : ∀ b a, ∃ κ : Equiv.Perm (Y.T b), (∀ x ∈ ρ b a '' F' b a, κ x = x) ∧
      ∀ x ∈ ρ b a '' A b a, x ∉ ρ b a '' F' b a →
        κ x ∉ B b a ∪ {ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ t₁.dom} := by
    intro b a
    have := Y.inf b
    refine exists_perm _ _ _ (mk_image_le.trans_lt (hF' b a)) (mk_image_le.trans_lt (hA b a)) ?_
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk _) (hB b a) ?_)
    refine lt_of_le_of_lt ((mk_le_mk_of_subset ?_).trans
      (mk_image_le (f := fun x : Y.A b × Y.T b × Y.T b => x.2.1)
        (s := {x | (⟨b, x⟩ : K Y) ∈ t₁.dom}))) (t₁.2.2 b)
    rintro ξ ⟨η, hη⟩
    exact ⟨(a, ξ, η), hη, rfl⟩
  choose κ hκ1 hκ2 using hκ
  let ω : Pm Y := fun b a => (ρ b a).trans (κ b a)
  have hω1 : ∀ b a, ∀ ξ ∈ F' b a, ω b a ξ = ρ b a ξ := fun b a ξ hξ => hκ1 b a _ ⟨ξ, hξ, rfl⟩
  have hω2 : ∀ b a, ∀ ξ ∈ A b a, ω b a ξ ∉ B b a ∪ {ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ t₁.dom} := by
    intro b a ξ hξ
    refine hκ2 b a _ ⟨ξ, hξ, rfl⟩ ?_
    rintro ⟨ξ', h1, h2⟩
    rw [(ρ b a).injective h2] at h1
    exact hAF b a ξ hξ h1
  have hσ : ∀ b a, ∃ σ : Equiv.Perm (Y.T b), (∀ x ∈ A b a, σ x = ω b a x) ∧
      ∀ x, x ∉ A b a → (∀ y ∈ A b a, ω b a y ≠ x) → σ x = x := fun b a =>
    swap_perm _ _ fun x hx h => hω2 b a x hx (Or.inl (Or.inr h))
  choose σ hσ1 hσ2 using hσ
  have hσF : ∀ b a, ∀ ξ ∈ F' b a, σ b a ξ = ξ := fun b a ξ hξ =>
    hσ2 b a ξ (fun h => hAF b a ξ h hξ) fun y hy h => hω2 b a y hy (Or.inl (Or.inl (by rw [h]; exact hξ)))
  have e1 : SEq (τ.map (ap σ)) τ := hτ _ (ap_mem Z fun b a ξ hc ha => hσF b a ξ ⟨hc, ha⟩)
  have e2 : SEq (τ.map (au γ ω)) (τ.map (au γ ρ)) := by
    have h1 : au γ ω = (ap (fun b a => (ω b a).trans (ρ b a).symm)).trans (au γ ρ) := by
      rw [ap_au]; congr 1; funext b a; ext x; simp
    rw [h1, ← map_map]
    refine SEq.map _ (hτ _ (ap_mem Z fun b a ξ hc ha => ?_))
    show (ρ b a).symm (ω b a ξ) = ξ
    rw [Equiv.symm_apply_eq]; exact hω1 b a ξ ⟨hc, ha⟩
  have e3 : SEq ((τ.map (ap π₀)).map (au γ ω)) ((τ.map (ap π₀)).map (ap σ)) := by
    let κ2 : Pm Y := fun b a => ((π₀ b a).trans (ω b a)).trans
      ((π₀ b (γ • a)).trans (σ b (γ • a))).symm
    have h1 : (ap π₀).trans (au γ ω) = (au γ κ2).trans ((ap π₀).trans (ap σ)) := by
      rw [ap_au, ap_trans, au_ap]; congr 1; funext b a; ext x; simp [κ2]
    rw [map_map, map_map, h1, ← map_map]
    refine SEq.map _ (hτ _ ⟨γ, hγ, κ2, fun b a ξ hc ha => ?_, rfl⟩)
    show ((π₀ b (γ • a)).trans (σ b (γ • a))).symm (ω b a (π₀ b a ξ)) = ξ
    rw [ha γ hγ, Equiv.symm_apply_eq]
    show ω b a (π₀ b a ξ) = σ b a (π₀ b a ξ)
    by_cases hξ : ξ ∈ F b a
    · have h2 : π₀ b a ξ = ξ := h0 b a ξ hξ.1 ha
      rw [h2, hσF b a ξ ⟨hc, ha⟩, hω1 b a ξ ⟨hc, ha⟩]; exact hρ b a ξ hξ.1 ha
    · exact (hσ1 b a _ ⟨ξ, ⟨⟨hc, ha⟩, hξ⟩, rfl⟩).symm
  set q₁ := PF.Cd.res (Ps B) q with hq₁
  have t1q : ∀ x c, q.1 x = some c → t₁.1 x = some c := fun x c h => (ht₁.trans ht) x c h
  have t1h : ∀ x c, (au γ ρ q).1 x = some c → t₁.1 x = some c := fun x c h => (ht₁.trans ht') x c h
  have a1 : PF.Cd.Agree t₁ (ap σ q₁) := by
    rintro ⟨b, a, ξ, η⟩ c c' hc hc'
    rw [ap_apply] at hc'
    obtain ⟨h1, h2⟩ := PF.Cd.res_some.1 hc'
    have h1' : (σ b a).symm ξ ∈ B b a := h1
    rcases h1' with h1' | h1'
    · have h3 := hσF b a _ h1'
      rw [Equiv.apply_symm_apply] at h3
      rw [← h3] at h2
      exact Option.some.inj (hc.symm.trans (t1q _ _ h2))
    · have h3 := hσ1 b a _ h1'
      rw [Equiv.apply_symm_apply] at h3
      refine (hω2 b a _ h1' (Or.inr ⟨η, ?_⟩)).elim
      rw [← h3]; show t₁.1 _ ≠ none; rw [hc]; simp
  have key : ∀ b a ξ η c, (au γ ω q₁).1 ⟨b, a, ξ, η⟩ = some c → ∃ ζ, ω b a ζ = ξ ∧ ζ ∈ B b a ∧
      Fx Z d a ∧ q.1 ⟨b, a, ζ, η⟩ = some c := by
    intro b a ξ η c hc
    have hc' : q₁.1 ⟨b, γ⁻¹ • a, (ω b (γ⁻¹ • a)).symm ξ, η⟩ = some c := hc
    obtain ⟨h1, h2⟩ := PF.Cd.res_some.1 hc'
    have h1' : (ω b (γ⁻¹ • a)).symm ξ ∈ B b (γ⁻¹ • a) := h1
    have hfx : Fx Z d (γ⁻¹ • a) := h1'.elim (fun h => h.2) (fun h => hAfx _ _ _ h)
    have h3 : γ⁻¹ • a = a := by
      have := hfx γ hγ
      rw [smul_inv_smul] at this
      exact this.symm
    rw [h3] at h1' h2 hfx
    exact ⟨_, Equiv.apply_symm_apply _ _, h1', hfx, h2⟩
  have tρ : ∀ b a ζ η c, Fx Z d a → q.1 ⟨b, a, ζ, η⟩ = some c →
      t₁.1 ⟨b, a, ρ b a ζ, η⟩ = some c := by
    intro b a ζ η c h2 h3
    refine t1h _ _ ?_
    rw [au_apply, h2 _ (inv_mem hγ), Equiv.symm_apply_apply]; exact h3
  have a2 : PF.Cd.Agree t₁ (au γ ω q₁) := by
    rintro ⟨b, a, ξ, η⟩ c c' hc hc'
    obtain ⟨ζ, rfl, h1, h2, h3⟩ := key b a ξ η c' hc'
    rcases h1 with h1 | h1
    · rw [hω1 b a ζ h1] at hc
      exact Option.some.inj (hc.symm.trans (tρ b a ζ η c' h2 h3))
    · refine (hω2 b a _ h1 (Or.inr ⟨η, ?_⟩)).elim
      show t₁.1 _ ≠ none; rw [hc]; simp
  have a3 : PF.Cd.Agree (ap σ q₁) (au γ ω q₁) := by
    rintro ⟨b, a, ξ, η⟩ c c' hc hc'
    obtain ⟨ζ, rfl, h1, h2, h3⟩ := key b a ξ η c' hc'
    rw [ap_apply] at hc
    rcases h1 with h1 | h1
    · obtain ⟨h4, h5⟩ := PF.Cd.res_some.1 hc
      have h4' : (σ b a).symm (ω b a ζ) ∈ B b a := h4
      rcases h4' with h4' | h4'
      · have h6 := hσF b a _ h4'
        rw [Equiv.apply_symm_apply] at h6
        rw [← h6, hω1 b a ζ h1] at h5
        exact Option.some.inj ((t1q _ _ h5).symm.trans (tρ b a ζ η c' h2 h3))
      · have h6 := hσ1 b a _ h4'
        rw [Equiv.apply_symm_apply] at h6
        rw [← (ω b a).injective h6] at h4'
        exact (hAF b a _ h4' h1).elim
    · rw [← hσ1 b a ζ h1, Equiv.symm_apply_apply] at hc
      exact Option.some.inj ((PF.Cd.res_some.1 hc).2.symm.trans h3)
  have a4 := agree_join a2 a3
  have l1 : PF.Cd.join (PF.Cd.join t₁ (ap σ q₁)) (au γ ω q₁) ≤ PF.Cd.join t₁ (ap σ q₁) :=
    PF.Cd.join_left _ _
  refine ⟨_, l1.trans (PF.Cd.join_left _ _), ?_⟩
  have f1 := (FEq.map (ap σ) hq').mono (l1.trans (PF.Cd.join_right a1))
  have f2 := (FEq.map (au γ ω) hq').mono (PF.Cd.join_right a4)
  exact (e1.symm.feq _).trans (f1.trans ((e3.symm.feq _).trans (f2.symm.trans (e2.feq _))))
theorem dom_pts_lt (t : Q Y) (b : Y.L) (a : Y.A b) :
    #{ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ t.dom} < #(Y.T b) := by
  refine lt_of_le_of_lt ((mk_le_mk_of_subset ?_).trans
    (mk_image_le (f := fun x : Y.A b × Y.T b × Y.T b => x.2.1)
      (s := {x | (⟨b, x⟩ : K Y) ∈ t.dom}))) (t.2.2 b)
  rintro ξ ⟨η, hη⟩
  exact ⟨(a, ξ, η), hη, rfl⟩
theorem fam_perm {X I : Type} [Infinite X] (hX : (#X).IsRegular) (hI : #I < #X) (F U R : Set X)
    (hF : #F < #X) (hU : #U < #X) (hR : #R < #X) : ∃ π : I → Equiv.Perm X,
      (∀ i, ∀ x ∈ F, π i x = x) ∧ (∀ i, ∀ x ∈ U, x ∉ F → π i x ∉ R) ∧
      ∀ i j, i ≠ j → ∀ x ∈ U, x ∉ F → ∀ y ∈ U, π i x ≠ π j y := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  have ex : ∀ (i : I) (f : (j : I) → j < i → Equiv.Perm X), ∃ π : Equiv.Perm X,
      (∀ x ∈ F, π x = x) ∧ ∀ x ∈ U, x ∉ F → π x ∉ R ∪ ⋃ j : Set.Iio i, f j.1 j.2 '' U := by
    intro i f
    refine exists_perm F U _ hF hU ((mk_union_le _ _).trans_lt
      (add_lt_of_lt (aleph0_le_mk X) hR ?_))
    exact (card_iUnion_lt_iff_forall_of_isRegular hX ((mk_set_le _).trans_lt hI)).2 fun j =>
      mk_image_le.trans_lt hU
  choose step h1 h2 using ex
  let s : I → Equiv.Perm X := fun i => (wellFounded_lt (α := I)).fix step i
  have hs : ∀ i, s i = step i (fun j _ => s j) := fun i => WellFounded.fix_eq _ _ _
  have k1 : ∀ i, ∀ x ∈ F, s i x = x := fun i x hx => by rw [hs]; exact h1 _ _ x hx
  have k2 : ∀ i, ∀ x ∈ U, x ∉ F → s i x ∉ R ∪ ⋃ j : Set.Iio i, s j.1 '' U := fun i x hx hx' => by
    have := h2 i (fun j _ => s j) x hx hx'
    rwa [← hs] at this
  have k3 : ∀ i j, j < i → ∀ x ∈ U, x ∉ F → ∀ y ∈ U, s i x ≠ s j y := fun i j hj x hx hx' y hy h =>
    k2 i x hx hx' (Or.inr (Set.mem_iUnion.2 ⟨⟨j, hj⟩, y, hy, h.symm⟩))
  refine ⟨s, k1, fun i x hx hx' h => k2 i x hx hx' (Or.inl h), fun i j hij x hx hx' y hy h => ?_⟩
  rcases lt_or_gt_of_ne hij with h3 | h3
  · by_cases hyF : y ∈ F
    · rw [k1 j y hyF, ← k1 i y hyF] at h
      exact hx' (by rw [(s i).injective h]; exact hyF)
    · exact k3 j i h3 y hy hyF x hx h.symm
  · exact k3 i j h3 x hx hx' y hy h
theorem agree_bound {K : Type 1} {I : PF.Idl K} {ι : Type} (p : ι → PF.Cd I)
    (hc : ∀ i j, PF.Cd.Agree (p i) (p j)) (hU : (⋃ i, (p i).dom) ∈ I.S) :
    ∃ q : PF.Cd I, ∀ i, q ≤ p i := by
  classical
  let f : K → Option Bool := fun x => if h : ∃ i, (p i).1 x ≠ none then (p h.choose).1 x else none
  have hf : ∀ x i b, (p i).1 x = some b → f x = some b := by
    intro x i b hb
    have h : ∃ i, (p i).1 x ≠ none := ⟨i, by rw [hb]; simp⟩
    have h1 : f x = (p h.choose).1 x := dif_pos h
    obtain ⟨c, h2⟩ := Option.ne_none_iff_exists'.1 h.choose_spec
    rw [h1, h2, hc _ _ x c b h2 hb]
  have hd : {x | f x ≠ none} ⊆ ⋃ i, (p i).dom := by
    intro x hx
    by_cases h : ∃ i, (p i).1 x ≠ none
    · obtain ⟨i, hi⟩ := h; exact Set.mem_iUnion.2 ⟨i, hi⟩
    · exact (hx (dif_neg h)).elim
  exact ⟨⟨f, I.down _ _ hU hd⟩, fun i x b hb => hf x i b hb⟩
theorem agree_symm {K : Type 1} {I : PF.Idl K} {p q : PF.Cd I} (h : PF.Cd.Agree p q) :
    PF.Cd.Agree q p := fun x b c hb hc => (h x c b hc hb).symm
theorem cloud_dich {d : Z.DA} {C C' : Set (Pt Y)} {hC : #C ≤ lift.{1} Z.mu}
    {hC' : #C' ≤ lift.{1} Z.mu} (hCC : C ⊆ C') {τ : Name (Q Y)}
    (hτ : ∀ h ∈ (SS Z).H (d, ⟨C', hC'⟩), SEq (τ.map h) τ) (p : Q Y) :
    (∀ I : Type, #I ≤ Z.mu → ∀ r ≤ p, ∃ s ≤ r, ∃ π : I → Pm Y, (∀ i, Kp Z d C (π i)) ∧
      (∀ i, s ≤ ap (π i) p) ∧
      ∀ i j, ∀ q ≤ s, FEq (τ.map (ap (π i))) (τ.map (ap (π j))) q → i = j) ∨
    ∃ q ≤ p, ∀ h ∈ (SS Z).H (d, ⟨C, hC⟩), ∀ t ≤ q, t ≤ h q → FEq τ (τ.map h) t := by
  by_cases hB : ∃ q ≤ p, ∀ h ∈ (SS Z).H (d, ⟨C, hC⟩), ∀ t ≤ q, t ≤ h q → FEq τ (τ.map h) t
  · exact Or.inr hB
  refine Or.inl fun I hI r hr => ?_
  let F := Fp Z d C
  let F' := Fp Z d C'
  let U : ∀ b, Y.A b → Set (Y.T b) := fun b a => F' b a ∪ {ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ p.dom}
  have hfam := fun (b : Y.L) (a : Y.A b) => by
    have := Y.inf b
    exact fam_perm (Z.reg b) (hI.trans_lt (Z.lt b)) (F b a) (U b a)
      {ξ | ∃ η, (⟨b, a, ξ, η⟩ : K Y) ∈ r.dom} (Fp_lt Z d C hC b a)
      ((mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk _) (Fp_lt Z d C' hC' b a)
        (dom_pts_lt p b a))) (dom_pts_lt r b a)
  choose π' h1 h2 h3 using hfam
  let π : I → Pm Y := fun i b a => π' b a i
  have hK : ∀ i, Kp Z d C (π i) := fun i b a ξ hc ha => h1 b a i ξ ⟨hc, ha⟩
  have hcop : ∀ i b a ξ η c, (ap (π i) p).1 ⟨b, a, ξ, η⟩ = some c → ∃ ζ ∈ U b a, π i b a ζ = ξ ∧
      p.1 ⟨b, a, ζ, η⟩ = some c := by
    intro i b a ξ η c hc
    rw [ap_apply] at hc
    exact ⟨_, Or.inr ⟨η, show p.1 _ ≠ none by rw [hc]; simp⟩, Equiv.apply_symm_apply _ _, hc⟩
  have a1 : ∀ i, PF.Cd.Agree r (ap (π i) p) := by
    rintro i ⟨b, a, ξ, η⟩ c c' hc hc'
    obtain ⟨ζ, hζ, rfl, h4⟩ := hcop i b a ξ η c' hc'
    by_cases hF : ζ ∈ F b a
    · have h5 : π i b a ζ = ζ := h1 b a i ζ hF
      rw [h5] at hc
      exact Option.some.inj (hc.symm.trans (hr _ _ h4))
    · exact (h2 b a i ζ hζ hF ⟨η, show r.1 _ ≠ none by rw [hc]; simp⟩).elim
  have a2 : ∀ i j, PF.Cd.Agree (ap (π i) p) (ap (π j) p) := by
    rintro i j ⟨b, a, ξ, η⟩ c c' hc hc'
    by_cases hij : i = j
    · subst hij; exact Option.some.inj (hc.symm.trans hc')
    obtain ⟨ζ, hζ, h4, h5⟩ := hcop i b a ξ η c hc
    obtain ⟨ζ', hζ', h6, h7⟩ := hcop j b a ξ η c' hc'
    by_cases hF : ζ ∈ F b a
    · by_cases hF' : ζ' ∈ F b a
      · have h8 : π i b a ζ = ζ := h1 b a i ζ hF
        have h9 : π j b a ζ' = ζ' := h1 b a j ζ' hF'
        rw [h8] at h4; rw [h9] at h6
        rw [h4] at h5; rw [h6] at h7
        exact Option.some.inj (h5.symm.trans h7)
      · exact (h3 b a j i (Ne.symm hij) ζ' hζ' hF' ζ hζ (h6.trans h4.symm)).elim
    · exact (h3 b a i j hij ζ hζ hF ζ' hζ' (h4.trans h6.symm)).elim
  let c : Option I → Q Y := fun o => o.elim r (fun i => ap (π i) p)
  obtain ⟨s, hs⟩ := agree_bound c (by
      rintro (_ | i) (_ | j)
      · exact fun x b c hb hc => Option.some.inj (hb.symm.trans hc)
      · exact a1 j
      · exact agree_symm (a1 i)
      · exact a2 i j)
    (un_mem Z (fun b => by
      have := Y.inf b
      rw [mk_option]
      exact add_lt_of_lt (aleph0_le_mk _) (hI.trans_lt (Z.lt b))
        (one_lt_aleph0.trans_le (aleph0_le_mk _))) _ fun o => (c o).dom_mem)
  refine ⟨s, hs none, π, hK, fun i => hs (some i), fun i j q hq he => ?_⟩
  by_contra hij
  apply hB
  have h4 := FEq.map (ap (π j)).symm he
  rw [p1_map_symm, map_map, ap_symm, ap_trans, ← ap_symm] at h4
  have h5 : (ap (π j)).symm q ≤ p := (p1_symm_le _).2 (hq.trans (hs (some j)))
  refine ⟨_, h5, all_eq Z (hC := hC) (hC' := hC') hCC hτ ?_ ?_ h4.symm⟩
  · intro b a ξ hc ha
    show (π j b a).symm (π i b a ξ) = ξ
    rw [Equiv.symm_apply_eq, hK i b a ξ hc ha, hK j b a ξ hc ha]
  · intro b a ξ hξ hξ' h6
    refine h3 b a i j hij ξ (Or.inl hξ) hξ' ((π j b a).symm (π i b a ξ)) (Or.inl h6) ?_
    exact (Equiv.apply_symm_apply (π j b a) _).symm
end Cloud
namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
noncomputable def tmu (X : Type) : Name (Q Y) :=
  .mk X (fun i => chk (cd i)) (fun _ => ⊤)
def Cop (X : Type) (ξ J : Name (Q Y)) (s : Q Y) : Prop := ∃ y : X → Name (Q Y),
  J = .mk X (fun i => pr (chk (cd i)) (y i)) (fun _ => ⊤) ∧ HS (SS Z) J ∧
    (∀ i, FMem (y i) ξ s) ∧ ∀ i j, ∀ q ≤ s, FEq (y i) (y j) q → i = j
theorem Cop.mono {X : Type} {ξ J : Name (Q Y)} {p q : Q Y} (h : q ≤ p) (hc : Cop Z X ξ J p) : Cop Z X ξ J q := by
  obtain ⟨y, h1, h2, h3, h4⟩ := hc
  exact ⟨y, h1, h2, fun i => (h3 i).mono h, fun i j r hr => h4 i j r (hr.trans h)⟩
theorem ev_copies (X : Type) : Ev (fun N G => ∀ ξ ∈ N,
    (∃ p ∈ G, ∀ r ≤ p, ∃ s ≤ r, ∃ J, Cop Z X ξ J s) →
      Gate.Le (Vof (SS Z) N G) (val N G (tmu X)) (val N G ξ)) := by
  refine ((Ev.const (tmu X)).and (ev_graph'.and ((p1_dense (Q := Q Y) (n := 1)
    (fun ρ q => ∃ J, Cop Z X (ρ 0) J q)).and (p1_skg (Q := Q Y) (n := 1)
      (fun q ρ J => Cop Z X (ρ 0) J q) (fun _ _ _ _ h h' => h'.mono Z h))))).mono ?_
  rintro N G ⟨hT, hgr, hd, hk⟩ ξ hξ hp
  obtain ⟨r, hr, h1⟩ := hd (fun _ => ξ) (fun _ => hξ) hp
  obtain ⟨s, hs, -, J, hJ, y, h2, h3, h4, h5⟩ := hk r hr (fun _ => ξ) (fun _ => hξ) h1
  refine ⟨_, ⟨J, hJ, h3, rfl⟩, hgr (tmu X) ξ J hT hξ hJ ⟨s, hs, X, fun i => chk (cd i), y,
    ⟨rfl, h2⟩, h4, fun i j q h => cd_inj (Quotient.sound (chk_feq _ _ _ h)), h5⟩⟩
theorem H_mono {d d' : Z.DA} (hd : letI := Y.grp; Z.HA d' ≤ Z.HA d) {C : Set (Pt Y)}
    {hC : #C ≤ lift.{1} Z.mu} : (SS Z).H (d', ⟨C, hC⟩) ⊆ (SS Z).H (d, ⟨C, hC⟩) := by
  letI := Y.grp
  letI := Y.act
  rintro f ⟨g, hg, π, hπ, rfl⟩
  exact ⟨g, hd hg, π, fun b a ξ hc ha => hπ b a ξ hc fun k hk => ha k (hd hk), rfl⟩
theorem cop_of_copies {X : Type} (hX : #X ≤ Z.mu) {d d' : Z.DA} (hd : letI := Y.grp; Z.HA d' ≤ Z.HA d) {C C' : Set (Pt Y)}
    {hC : #C ≤ lift.{1} Z.mu} {hC' : #C' ≤ lift.{1} Z.mu} {ξ τ : Name (Q Y)}
    (hξ : ∀ h ∈ (SS Z).H (d, ⟨C, hC⟩), SEq (ξ.map h) ξ) (hτS : HS (SS Z) τ)
    (hτ : ∀ h ∈ (SS Z).H (d', ⟨C', hC'⟩), SEq (τ.map h) τ) {p : Q Y} (hp : FMem τ ξ p) {s : Q Y}
    {π : X → Pm Y} (h1 : ∀ i, Kp Z d' C (π i)) (h2 : ∀ i, s ≤ ap (π i) p)
    (h3 : ∀ i j, ∀ q ≤ s, FEq (τ.map (ap (π i))) (τ.map (ap (π j))) q → i = j) :
    ∃ J, Cop Z X ξ J s := by
  letI := Y.grp
  letI := Y.act
  let y : X → Name (Q Y) := fun i => τ.map (ap (π i))
  refine ⟨_, y, rfl, ?_, fun i => ?_, h3⟩
  · let C2 : Set (Pt Y) := ⋃ i, (fun x : Pt Y => (⟨x.1, x.2.1, π i x.1 x.2.1 x.2.2⟩ : Pt Y)) '' C'
    have hC2 : #C2 ≤ lift.{1} Z.mu := by
      let f : X × C' → C2 := fun w => ⟨⟨w.2.1.1, w.2.1.2.1, π w.1 w.2.1.1 w.2.1.2.1 w.2.1.2.2⟩,
        Set.mem_iUnion.2 ⟨w.1, w.2.1, w.2.2, rfl⟩⟩
      have hf : Function.Surjective f := by
        rintro ⟨x, hx⟩
        obtain ⟨i, x', hx', rfl⟩ := Set.mem_iUnion.1 hx
        exact ⟨(i, ⟨x', hx'⟩), rfl⟩
      refine (mk_le_of_surjective hf).trans ?_
      rw [mk_prod]
      exact (mul_le_mul' (lift_le.2 hX) (by simpa using hC')).trans (mul_eq_self (by simpa using Z.om)).le
    refine HS.intro (S := SS Z) ((d', ⟨C2, hC2⟩) : Z.DA × _) ?_ fun i =>
      HS.pr (HS.chk _ _) (HS.map hτS (ap_G Z _))
    rintro f ⟨γ, hγ, ρ, hρ, rfl⟩ i
    refine ⟨i, (au γ ρ).map_top, ?_⟩
    show SEq ((pr (chk (cd i)) (y i)).map (au γ ρ)) (pr (chk (cd i)) (y i))
    rw [map_pr, map_chk]
    refine SEq.pr (SEq.refl _) ?_
    let κ : Pm Y := fun b a => ((π i b a).trans (ρ b a)).trans (π i b (γ • a)).symm
    have h5 : (ap (π i)).trans (au γ ρ) = (au γ κ).trans (ap (π i)) := by
      rw [ap_au, au_ap]; congr 1; funext b a; ext x; simp [κ]
    show SEq ((τ.map (ap (π i))).map (au γ ρ)) (τ.map (ap (π i)))
    rw [map_map, h5, ← map_map]
    refine SEq.map _ (hτ _ ⟨γ, hγ, κ, fun b a x hc ha => ?_, rfl⟩)
    show (π i b (γ • a)).symm (ρ b a (π i b a x)) = x
    rw [ha γ hγ, Equiv.symm_apply_eq]
    exact hρ b a _ (Set.mem_iUnion.2 ⟨i, ⟨b, a, x⟩, hc, rfl⟩) ha
  · have h4 := (FMem.map (ap (π i)) hp).mono (h2 i)
    exact h4.congr (FEq.refl _ _) ((hξ _ (H_mono Z hd (ap_mem Z (h1 i)))).feq _)
open Classical in
noncomputable def raw (ξ : Name (Q Y)) : (SS Z).D :=
  if h : HS (SS Z) ξ then h.supp.choose else (SS Z).ne.some
noncomputable def sup (ξ : Name (Q Y)) : (SS Z).D :=
  let e := raw Z ξ
  (e.1, ⟨{x | x ∈ e.2.1 ∧ Fx Z e.1 x.2.1}, (mk_le_mk_of_subset
    (show {x : Pt Y | x ∈ e.2.1 ∧ Fx Z e.1 x.2.1} ⊆ e.2.1 from fun _ h => h.1)).trans e.2.2⟩)
theorem clean (ξ : Name (Q Y)) {x : Pt Y} (h : x ∈ (sup Z ξ).2.1) :
    Fx Z (sup Z ξ).1 x.2.1 := h.2
theorem sup_spec {ξ : Name (Q Y)} (h : HS (SS Z) ξ) :
    ∀ f ∈ (SS Z).H (sup Z ξ), SEq (ξ.map f) ξ := by
  have hr : ∀ f ∈ (SS Z).H (raw Z ξ), SEq (ξ.map f) ξ := by
    unfold raw
    rw [dif_pos h]
    exact h.supp.choose_spec
  rintro f ⟨g, hg, π, hπ, rfl⟩
  exact hr _ ⟨g, hg, π, fun b a z hz ha => hπ b a z ⟨hz, ha⟩ ha, rfl⟩
def Bfix (d' : Z.DA) (C : {C : Set (Pt Y) // #C ≤ lift.{1} Z.mu}) (τ : Name (Q Y)) (q : Q Y) : Prop :=
  ∀ h ∈ (SS Z).H (d', C), ∀ t ≤ q, t ≤ h q → FEq τ (τ.map h) t
theorem ev_cloud (X : Type) (hX : #X ≤ Z.mu) : Ev (fun N G => ∀ ξ ∈ N, HS (SS Z) ξ →
    ¬ Gate.Le (Vof (SS Z) N G) (val N G (tmu X)) (val N G ξ) →
    ∀ τ ∈ N, HS (SS Z) τ → val N G τ ∈ val N G ξ →
      ∃ q ∈ G, ∃ d' : Z.DA, (letI := Y.grp; Z.HA d' ≤ Z.HA (sup Z ξ).1) ∧
        Bfix Z d' (sup Z ξ).2 τ q) := by
  letI := Y.grp
  refine (Ev.filt.and (ev_mem.and ((ev_copies Z X).and (p1_dense (Q := Q Y) (n := 2) (fun ρ q =>
    (∀ r ≤ q, ∃ s ≤ r, ∃ J, Cop Z X (ρ 0) J s) ∨ ∃ d' : Z.DA, Z.HA d' ≤ Z.HA (sup Z (ρ 0)).1 ∧
      Bfix Z d' (sup Z (ρ 0)).2 (ρ 1) q))))).mono ?_
  rintro N G ⟨hG, hM, hcop, hd⟩ ξ hξ hξS hle τ hτ hτS hmem
  obtain ⟨p, hp, h1⟩ := (hM τ hτ ξ hξ).1 hmem
  obtain ⟨r, hr, h2 | h2⟩ := hd ![ξ, τ] (by intro i; fin_cases i <;> assumption) ⟨p, hp, fun q hq => by
    obtain ⟨e, he⟩ := hτS.supp
    obtain ⟨⟨d', C', hC'⟩, h3, h4⟩ : ∃ e' : (SS Z).D, (Z.HA e'.1 ≤ Z.HA (sup Z ξ).1 ∧
        (sup Z ξ).2.1 ⊆ e'.2.1) ∧ (SS Z).H e' ⊆ (SS Z).H e := by
      obtain ⟨d'', h5, h6⟩ := Z.dir (sup Z ξ).1 e.1
      refine ⟨(d'', ⟨(sup Z ξ).2.1 ∪ e.2.1, (mk_union_le _ _).trans
        (add_le_of_le (by simpa using Z.om) (sup Z ξ).2.2 e.2.2)⟩), ⟨h5, Set.subset_union_left⟩, ?_⟩
      rintro f ⟨g, hg, π, hπ, rfl⟩
      exact ⟨g, h6 hg, π, fun b a x hc ha => hπ b a x (Or.inr hc) fun k hk => ha k (h6 hk), rfl⟩
    rcases cloud_dich Z (d := d') (hC := (sup Z ξ).2.2) (hC' := hC') h3.2
      (fun h hh => he h (h4 hh)) q with h5 | ⟨q', hq', h5⟩
    · refine ⟨q, le_rfl, Or.inl fun r hr => ?_⟩
      obtain ⟨s, hs, π, k1, k2, k3⟩ := h5 X hX r hr
      exact ⟨s, hs, cop_of_copies Z hX h3.1 (hC := (sup Z ξ).2.2) (hC' := hC') (sup_spec Z hξS) hτS
        (fun h hh => he h (h4 hh)) (h1.mono hq) k1 k2 k3⟩
    · exact ⟨q', hq', Or.inr ⟨d', h3.1, h5⟩⟩⟩
  · exact (hle (hcop ξ hξ ⟨r, hr, h2⟩)).elim
  · exact ⟨r, hr, h2⟩
end Cloud

namespace Cloud
open Cardinal SymZF
variable {Y : Sys} (Z : Sup Y)
theorem mix (grow : Grow Y) (e : (SS Z).D) {τ : Name (Q Y)} {q : Q Y}
    (hc : ∀ i, HS (SS Z) (τ.c i))
    (he : ∀ h ∈ (SS Z).H e, ∀ t ≤ q, t ≤ h q → FEq τ (τ.map h) t) :
    ∃ σ, HS (SS Z) σ ∧ (∀ h ∈ (SS Z).H e, SEq (σ.map h) σ) ∧ FEq τ σ q := by
  let S := SS Z
  let T := (coord Z grow).blk.tame
  let w (i : τ.I) := PF.Cd.join q (τ.w i)
  obtain ⟨R, hR, hr⟩ := T.cover (Set.range w) inferInstance
  haveI := T.small R hR
  let A := {x : Name (Q Y) × Q Y | ∃ i : τ.I, ∃ g ∈ S.H e,
    x.1 = (τ.c i).map g ∧ x.2 = g (w i) ∧ PF.Cd.Agree q (τ.w i)}
  haveI : Small.{0} A := by
    let U := fun i : τ.I => {z | ∃ g ∈ S.G, z = (τ.c i).map g}
    haveI : ∀ i, Small.{0} (U i) := fun i => orbit_small T _
    haveI : Small.{0} (⋃ i, U i) := small_iUnion _
    have hsub : A ⊆ (⋃ i, U i) ×ˢ R := by
      rintro ⟨z, r⟩ ⟨i, g, hg, hz, hw, -⟩
      refine ⟨Set.mem_iUnion.2 ⟨i, g, S.sub e hg, hz⟩, ?_⟩
      rw [hw]
      exact T.inv R hR g (S.sub e hg) _ (hr ⟨i, rfl⟩)
    exact small_subset hsub
  let u := (equivShrink.{0} A).symm
  let σ := Name.mk (Shrink.{0} A) (fun i => (u i).1.1) (fun i => (u i).1.2)
  have hu : ∀ a : A, ∃ j : σ.I, σ.c j = a.1.1 ∧ σ.w j = a.1.2 := by
    intro a
    obtain ⟨j, rfl⟩ := u.surjective a
    exact ⟨j, rfl, rfl⟩
  have hv : ∀ j : σ.I, ∃ i : τ.I, ∃ g ∈ S.H e, σ.c j = (τ.c i).map g ∧
      σ.w j = g (w i) ∧ PF.Cd.Agree q (τ.w i) := fun j => (u j).2
  have hf : ∀ h ∈ S.H e, SEq (σ.map h) σ := by
    apply supp_of e
    intro h hh j
    obtain ⟨i,g,hg,hw,ha,hb⟩ := hv j
    obtain ⟨k, hk, hk'⟩ := hu ⟨(_, _), i, g.trans h, S.trans_mem e g hg h hh, rfl, rfl, hb⟩
    refine ⟨k, ?_, ?_⟩
    · rw [ha, hk']
      rfl
    · rw [hw, map_map, hk]
      exact SEq.refl _
  refine ⟨σ, (p1_HS_def _ _).2 ⟨⟨e, hf⟩, ?_⟩, hf, (FEq_iff _ _ _).2 ⟨?_, ?_⟩⟩
  · intro j
    obtain ⟨i,g,hg,hw,-⟩ := hv j
    rw [hw]
    exact (hc i).map (S.sub e hg)
  · intro i t ht hi
    obtain ⟨j, hj, hj'⟩ := hu ⟨(_, _), i, OrderIso.refl _, S.refl_mem e, rfl, rfl,
      PF.Cd.agree_of_le ht hi⟩
    have hj1 : σ.c j = τ.c i := hj.trans (map_refl _)
    rw [← hj1]
    exact FMem.child σ j (by rw [hj']; exact PF.Cd.le_join ht hi)
  · intro j t ht hj
    obtain ⟨i,g,hg,hw,ha,hb⟩ := hv j
    rw [ha] at hj
    rw [hw]
    exact ((FMem.map g (FMem.child τ i (PF.Cd.join_right hb))).mono hj).congr
      (FEq.refl _ _) (he g hg _ ht (hj.trans (g.monotone (PF.Cd.join_left _ _)))).symm
end Cloud

namespace Cloud
open Cardinal SymZF Grd
variable {Y : Sys} (Z : Sup Y)
def Fixed (e : (SS Z).D) (τ : Name (Q Y)) : Prop :=
  HS (SS Z) τ ∧ ∀ h ∈ (SS Z).H e, SEq (τ.map h) τ
theorem pt_small (e : (SS Z).D) : Small.{0} e.2.1 := by
  rw [small_iff_lift_mk_lt_univ]
  simpa using e.2.2.trans_lt (lift_lt_univ' Z.mu)
theorem fix_list (e : (SS Z).D) (τ : Name (Q Y)) :
    ∃ (I : Type) (y : I → Name (Q Y)), (∀ i, Fixed Z e (y i)) ∧
      ∀ q, HS (SS Z) τ → (∃ σ, Fixed Z e σ ∧ FEq τ σ q) → ∃ i, FEq τ (y i) q := by
  let d := sup Z τ
  haveI := pt_small Z e
  haveI : Small.{0} d.2.1 := pt_small Z d
  let B := Sigma.fst '' (d.2.1 ∪ e.2.1)
  haveI := Rp_small B inferInstance
  let P (r : Q Y) := ∃ σ, Fixed Z e σ ∧ FEq τ σ r
  let A := {r : Rp B // P r.1}
  let u := (equivShrink.{0} A).symm
  choose y hy hy' using fun i : Shrink.{0} A => (show P (u i).1.1 from (u i).2)
  refine ⟨_, y, hy, ?_⟩
  rintro q hτ ⟨σ,hσ,hq⟩
  let C := fun b a => Fp Z d.1 d.2.1 b a ∪ Fp Z e.1 e.2.1 b a
  have hc : ∀ b a, #(C b a) < #(Y.T b) := fun b a => (mk_union_le _ _).trans_lt
    (add_lt_of_lt (Z.om.trans (Z.lt b).le) (Fp_lt Z d.1 _ d.2.2 b a) (Fp_lt Z e.1 _ e.2.2 b a))
  have hres := feq_res Z hc (fun π hπ => sup_spec Z hτ _ (ap_mem Z
    (fun b a z hz ha => hπ b a z (.inl ⟨hz, ha⟩)))) (fun π hπ => hσ.2 _ (ap_mem Z
    (fun b a z hz ha => hπ b a z (.inr ⟨hz, ha⟩)))) hq
  have hr : PF.Cd.res (Ps C) q ∈ Rp B := by
    intro x hx
    have h := PF.Cd.dom_res (Ps C) q hx
    exact ⟨⟨x.1, x.2.1, x.2.2.1⟩, Or.imp And.left And.left h, rfl⟩
  obtain ⟨i, hi⟩ := u.surjective (⟨⟨_,hr⟩, σ,hσ,hres⟩ : A)
  have h := hy' i
  rw [hi] at h
  exact ⟨i, h.mono (PF.Cd.le_res _ _)⟩
theorem fixed_fam (e : (SS Z).D) (ξ : Name (Q Y)) :
    ∃ (I : Type) (y : I → Name (Q Y)), (∀ i, Fixed Z e (y i)) ∧
      ∀ j : ξ.I, ∀ q, HS (SS Z) (ξ.c j) → (∃ σ, Fixed Z e σ ∧ FEq (ξ.c j) σ q) →
        ∃ i, FEq (ξ.c j) (y i) q := by
  choose I y h h' using fun j => fix_list Z e (ξ.c j)
  refine ⟨Σ j, I j, fun i => y i.1 i.2, fun i => h _ _, ?_⟩
  intro j q hj hq
  obtain ⟨i, hi⟩ := h' j q hj hq
  exact ⟨⟨j,i⟩, hi⟩
theorem ev_op {Q : Type 1} [PartialOrder Q] (F : Name Q → Name Q) :
    Ev (fun N _ => ∀ τ ∈ N, F τ ∈ N) := by
  refine (p1_sk (n := 1) (fun ρ z => z = F (ρ 0))).mono ?_
  intro N G h τ hτ
  obtain ⟨_, h1, rfl⟩ := h (fun _ => τ) (fun _ => hτ) ⟨_,rfl⟩
  exact h1
def Covered (e : (SS Z).D) (ξ : Name (Q Y)) (N : Set (Name (Q Y))) (G : Set (Q Y)) : Prop :=
  ∀ j : ξ.I, ξ.w j ∈ G → ξ.c j ∈ N → ∃ q ∈ G, ∃ σ, Fixed Z e σ ∧ FEq (ξ.c j) σ q
theorem ev_fixed (hZ : Ev (fun N G => ModelsZF (Vof (SS Z) N G))) (e : Name (Q Y) → (SS Z).D) :
    Ev (fun N G => ∀ ξ ∈ N, HS (SS Z) ξ → Covered Z (e ξ) ξ N G →
      Gate.ZWO (Vof (SS Z) N G) (val N G ξ)) := by
  choose I y h h' using fun ξ => fixed_fam Z (e ξ) ξ
  choose L hl using fun ξ => (show ∃ _ : LinearOrder (I ξ), WellFoundedLT (I ξ) from
    by first | exact exists_wellFoundedLT | exact exists_wellFoundedLT _ | exact Cardinal.exists_wellFoundedLT)
  letI := L
  letI := hl
  let J := fun ξ => gname (fun i : I ξ => gc i) (y ξ)
  refine (ev_bas.and (hZ.and ((ev_op J).and ((ev_op (fun ξ => gs (I ξ))).and
    ((ev_op (fun ξ => gr (fun i j : I ξ => i < j))).and
    (p1_skg (Q := Q Y) (n := 2) (fun q ρ z => ∃ i : I (ρ 0), z = gc i ∧ FEq (ρ 1) (y (ρ 0) i) q)
      (by rintro ρ z p q hq ⟨i,hz,hi⟩; exact ⟨i,hz,hi.mono hq⟩))))))).mono ?_
  rintro N G ⟨B,hM,hJ,hs,hr,hop⟩ ξ hξ hS hc
  have hJS : HS (SS Z) (J ξ) := by
    refine HS.intro (e ξ) (fun g hg i => ⟨i,g.map_top,?_⟩)
      (fun i => HS.pr (gc_HS _ _) (h ξ i).1)
    show SEq ((pr (chk _) (y ξ i)).map g) (pr (chk _) (y ξ i))
    rw [map_pr, map_chk]
    exact (SEq.refl _).pr ((h ξ i).2 _ hg)
  apply Gate.zwo_surj (Vof_tr _ _ _) hM ⟨_,hs ξ hξ,gs_HS _ _,rfl⟩ ⟨_,hξ,hS,rfl⟩
    ⟨_,hJ ξ hξ,hJS,rfl⟩ _ _ (zwo_of_gr _ B (hr ξ hξ))
  · intro u _ v v' hv hv'
    obtain ⟨i,hi,_,rfl,rfl⟩ := B.pair_mem.1 hv
    obtain ⟨i',hi',_,he,rfl⟩ := B.pair_mem.1 hv'
    rw [B.dis gc_dis hi hi' he]
  · intro v hv
    obtain ⟨j,hj,hn,rfl⟩ := (val_mem _ _ _ _).1 hv
    obtain ⟨q,hq,hσ⟩ := hc j hj hn
    obtain ⟨i,hi⟩ := h' ξ j q (hS.child j) hσ
    obtain ⟨r,hr',_,_,hz,k,he,hk⟩ := hop q hq ![ξ,ξ.c j]
      (by intro i; fin_cases i <;> assumption) ⟨gc i,i,rfl,hi⟩
    rw [he] at hz
    have hy := B.graph gc_dis (hJ ξ hξ) hz
    exact ⟨_, B.mem_fam.2 ⟨k,hz,rfl⟩, B.pair_mem.2 ⟨k,hz,hy,rfl,
      (B.eq _ hn _ hy).2 ⟨r,hr',hk⟩⟩⟩
end Cloud

namespace Conc
open Cardinal
variable (p : Par)
abbrev Dg := ∀ b, G p b
abbrev Dt := ℕ × Finset (Tp p)
theorem mk_sp {F : Type} [Field F] [CharZero F] : #(Alg.Sp F) ≤ #F := by
  let f := fun l : List (Alg.V F × F) => (l.map (fun a => Alg.T a.1 a.2)).prod
  have hm : ∀ a b, f (a ++ b) = f a * f b := by
    intro a b
    simp only [f, List.map_append, List.prod_append]
  have hs : Function.Surjective f := by
    intro g
    refine (show (∃ a, f a = g) ∧ (∃ a, f a = g⁻¹) from ?_).1
    induction g using Alg.sp_ind with
    | hT q t =>
      rw [Alg.T_inv]
      exact ⟨⟨[(q,t)], mul_one _⟩, ⟨[(q,-t)], mul_one _⟩⟩
    | h1 => exact ⟨⟨[],rfl⟩,⟨[],inv_one.symm⟩⟩
    | hm a b ha hb =>
      obtain ⟨⟨u,rfl⟩,⟨u',hu⟩⟩ := ha
      obtain ⟨⟨v,rfl⟩,⟨v',hv⟩⟩ := hb
      exact ⟨⟨_, hm u v⟩,⟨v' ++ u', by rw [hm,hv,hu,mul_inv_rev]⟩⟩
    | hi a ha => rw [inv_inv]; exact ha.symm
  have hi : ℵ₀ ≤ #F := aleph0_le_mk _
  refine (mk_le_of_surjective hs).trans ?_
  rw [mk_list_eq_max_mk_aleph0, mk_prod, lift_id, lift_id, Alg.card_V, mul_eq_self hi, max_eq_left hi]
theorem mk_dg : #(Dg p × Dg p) ≤ ℵ_ p.r := by
  have he : ∀ b, Nonempty (G p b ↪ (ℵ_ p.r : Cardinal.{0}).out) := by
    intro b
    rw [← Cardinal.le_def, mk_out]
    refine mk_sp.trans ?_
    rw [p.card]
    exact (aleph_lt_aleph.2 (by exact_mod_cast p.hl b)).le
  let i (b : Fin p.m) := (he b).some
  have h : #(Dg p) ≤ ℵ_ p.r := by
    refine (mk_le_of_injective (f := fun g : Dg p => fun b => i b (g b)) ?_).trans ?_
    · intro g h e
      exact funext fun b => (i b).injective (congrFun e b)
    · rw [mk_arrow, lift_id, lift_id, mk_out, mk_fintype]
      exact power_nat_le (aleph0_le_aleph _)
  rw [mk_prod,lift_id]
  exact (mul_le_mul' h h).trans (mul_eq_self (aleph0_le_aleph _)).le
noncomputable def diag (u : Dg p) : Gr p := (u, fun _ b _ => u b)
theorem diag_one : diag p 1 = 1 := rfl
theorem diag_mul (u v : Dg p) : diag p (u * v) = diag p u * diag p v := rfl
theorem deep (d : Dt p) : ∃ k, d.1 ≤ k ∧ ∀ u ∈ (Alg.K k : Subgroup (Dg p)), diag p u ∈ HA p d := by
  choose l hl using fun e : Tp p => Alg.exists_comm e.2.2.2⁻¹
  refine ⟨max d.1 (d.2.sup l), le_max_left _ _, fun u hu => ⟨Alg.K_anti (le_max_left _ _) hu, ?_⟩⟩
  intro e he
  have h := hl e _ (Alg.H_anti ((Finset.le_sup (f := l) he).trans (le_max_right d.1 _))
    (Alg.mem_K.mp hu e.2.1))
  rw [inv_inv] at h
  exact h.symm
noncomputable def dep (d : Dt p) := (deep p d).choose
theorem dep_le (d : Dt p) : d.1 ≤ dep p d := (deep p d).choose_spec.1
theorem dep_mem (d : Dt p) {u : Dg p} (hu : u ∈ Alg.K (dep p d)) :
    diag p u ∈ HA p d := (deep p d).choose_spec.2 u hu
abbrev Co := Ordinal.{0} × Fin p.m × ℕ
def co (e : Tp p) : Co p := (e.1,e.2.1,e.2.2.1)
def off (w : Gr p) (e : Tp p) := w.2 e.1 e.2.1 e.2.2.1
theorem zero_mem {w : Gr p} (hw : w.1 = 1) (d : Dt p) (h : ∀ e ∈ d.2, off p w e = 1) :
    w ∈ HA p d := by
  refine ⟨hw.symm ▸ (one_mem _), fun e he => ?_⟩
  rw [hw]
  simpa [off] using h e he
theorem off_one {w : Gr p} (hw : w.1 = 1) {d : Dt p} (h : w ∈ HA p d) (e : Tp p) (he : e ∈ d.2) :
    off p w e = 1 := by
  have hv := h.2 e he
  rw [hw] at hv
  simpa [off] using hv
noncomputable def atom (e : Tp p) (a : G p e.2.1) : Gr p :=
  (1, fun α b j => if α = e.1 ∧ j = e.2.2.1 then Pi.mulSingle e.2.1 a b else 1)
theorem off_atom (e : Tp p) (a : G p e.2.1) : off p (atom p e a) e = a := by
  simp [off,atom]
theorem off_atom_ne (e e' : Tp p) (a : G p e.2.1) (h : co p e' ≠ co p e) :
    off p (atom p e a) e' = 1 := by
  unfold off atom
  dsimp
  split
  · rename_i he
    apply Pi.mulSingle_eq_of_ne
    intro he'
    exact h (Prod.ext he.1 (Prod.ext he' he.2))
  · rfl
theorem atom_one (e : Tp p) : atom p e 1 = 1 := by
  refine Prod.ext rfl ?_
  funext α b j
  simp [atom]
theorem atom_mul (e : Tp p) (a b : G p e.2.1) : atom p e (a*b) = atom p e a * atom p e b := by
  refine Prod.ext (one_mul _).symm ?_
  funext α c j
  by_cases hc : c = e.2.1
  · subst c
    by_cases hd : α = e.1 ∧ j = e.2.2.1 <;> simp [atom,hd]
  · simp [atom, Pi.mulSingle_eq_of_ne hc]
theorem atom_conj (e : Tp p) (a : G p e.2.1) (u : Dg p) :
    atom p e (u e.2.1 * a * (u e.2.1)⁻¹) = diag p u * atom p e a * (diag p u)⁻¹ := by
  refine Prod.ext (by simp [diag,atom]) ?_
  funext α c j
  by_cases hc : c = e.2.1
  · subst c
    by_cases hd : α = e.1 ∧ j = e.2.2.1 <;> simp [atom,diag,hd]
  · simp [atom,diag,Pi.mulSingle_eq_of_ne hc]
theorem off_same {e e' : Tp p} (h : co p e = co p e') (w : Gr p) (he : off p w e = 1) :
    off p w e' = 1 := by
  obtain ⟨α,b,j,a⟩ := e
  obtain ⟨α',b',j',a'⟩ := e'
  simp only [co,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact he
section
variable {U : Type*} (A : Gr p → U → U)
  (h1 : ∀ x, A 1 x = x) (hm : ∀ g h x, A (g*h) x = A g (A h x))
include h1 hm
theorem atom_fixes {d : Dt p} {x : U}
    (hh : ∀ u ∈ (Alg.K (dep p d) : Subgroup (Dg p)), ∀ g ∈ HA p d, A (diag p u) (A g x) = A g x)
    (e : Tp p) (he : ∀ e' ∈ d.2, co p e' ≠ co p e) (a : G p e.2.1) :
    A (atom p e a) x = x := by
  have ha : ∀ b, atom p e b ∈ HA p d := fun b =>
    zero_mem p rfl d fun e' he' => off_atom_ne p e e' b (he e' he')
  let L : Subgroup (G p e.2.1) :=
    { carrier := {b | A (atom p e b) x = x}
      one_mem' := by rw [Set.mem_setOf_eq,atom_one,h1]
      mul_mem' := by
        intro a b ha hb
        change A (atom p e a) x = x at ha
        change A (atom p e b) x = x at hb
        change A (atom p e (a*b)) x = x
        rw [atom_mul,hm,hb,ha]
      inv_mem' := by
        intro a ha
        change A (atom p e a) x = x at ha
        have h := hm (atom p e a⁻¹) (atom p e a) x
        rw [← atom_mul,inv_mul_cancel,atom_one,h1,ha] at h
        exact h.symm }
  have hL : L = ⊤ := by
    apply Alg.eq_top_of_cosets L (dep p d)
    intro b hb c
    let u : Dg p := Pi.mulSingle e.2.1 b
    have hu : u ∈ Alg.K (dep p d) := Alg.single_mem hb
    have hv := hh u hu (atom p e c) (ha c)
    have hu' := hh u hu 1 (one_mem _)
    rw [h1] at hu'
    have hi : A (diag p u)⁻¹ x = x := by
      have h := hm (diag p u)⁻¹ (diag p u) x
      rw [inv_mul_cancel,h1,hu'] at h
      exact h.symm
    have hco := atom_conj p e c u
    rw [show u e.2.1 = b from Pi.mulSingle_eq_same _ _] at hco
    change A (atom p e (c⁻¹ * (b*c*b⁻¹))) x = x
    rw [atom_mul,hco,hm,hm,hi,hm,hv,← hm,← atom_mul,inv_mul_cancel,atom_one,h1]
  exact show a ∈ L from hL.symm ▸ Subgroup.mem_top a
theorem rigid {d d' : Dt p} {x : U}
    (hs : ∀ g ∈ HA p d', A g x = x)
    (hh : ∀ u ∈ (Alg.K (dep p d) : Subgroup (Dg p)), ∀ g ∈ HA p d, A (diag p u) (A g x) = A g x)
    (w : Gr p) (hw : w ∈ HA p (dep p d,d.2)) : A w x = x := by
  classical
  have key : ∀ F : Finset (Tp p),
      (∀ z : Gr p, z.1 = 1 → z ∈ HA p d → (∀ e ∈ F, off p z e = 1) → A z x = x) →
      ∀ z : Gr p, z.1 = 1 → z ∈ HA p d → A z x = x := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun h z hz hz' => h z hz hz' (by simp)
    | @insert e F he ih =>
      intro h
      apply ih
      intro z hz hz' hf
      by_cases hco : ∃ e' ∈ d.2, co p e' = co p e
      · obtain ⟨e',he',hc⟩ := hco
        exact h z hz hz' ((Finset.forall_mem_insert _ _ _).2
          ⟨off_same p hc z (off_one p hz hz' e' he'), hf⟩)
      push Not at hco
      let a := (off p z e)⁻¹
      let y := atom p e a
      have hy : y ∈ HA p d := zero_mem p rfl d fun e' he' => off_atom_ne p e e' a (hco e' he')
      have hy1 : y.1 = 1 := rfl
      have hf' : ∀ e' ∈ insert e F, off p (z*y) e' = 1 := by
        intro e' he'
        change off p z e' * off p (atom p e a) e' = 1
        rcases Finset.mem_insert.1 he' with rfl | he'
        · rw [off_atom]; exact mul_inv_cancel _
        by_cases hh' : co p e' = co p e
        · have hx := off_same p hh' z (hf e' he')
          rw [hf e' he', show a = 1 by unfold a; rw [hx,inv_one], atom_one]
          exact one_mul _
        · rw [hf e' he',off_atom_ne p e e' _ hh',one_mul]
      have hzy := h (z*y) (by rw [Prod.fst_mul,hz,hy1,one_mul]) (mul_mem hz' hy) hf'
      rw [hm, show A y x = x from atom_fixes p A h1 hm hh e hco a] at hzy
      exact hzy
  have h0 : w ∈ HA p d := HA_anti p (dep_le p d) (Finset.Subset.refl _) hw
  have h1w := dep_mem p d hw.1
  have hu := hh w.1 hw.1 1 (one_mem _)
  rw [h1] at hu
  have hz := key d'.2 (fun z hz _ hf => hs z (zero_mem p hz d' hf))
    (w*(diag p w.1)⁻¹) (mul_inv_cancel _) (mul_mem h0 (inv_mem h1w))
  have ht := hm (w*(diag p w.1)⁻¹) (diag p w.1) x
  rw [inv_mul_cancel_right, hu, hz] at ht
  exact ht
end
end Conc

namespace SymZF
variable {Q : Type 1} [PartialOrder Q] [OrderTop Q]
theorem FEq.upr' {a b c d : Name Q} {q : Q} (h : FEq a c q) (h' : FEq b d q) :
    FEq (upr a b) (upr c d) q := by
  have hx : ∀ i : Bool, FEq (cond i a b) (cond i c d) q := by
    intro i
    cases i
    · exact h'
    · exact h
  exact (p1_FEq_def _ _ _).2 ⟨fun i t ht _ => ⟨t,le_rfl,i,le_top,(hx i).mono ht⟩,
    fun i t ht _ => ⟨t,le_rfl,i,le_top,(hx i).mono ht⟩⟩
theorem FEq.pr' {a b c d : Name Q} {q : Q} (h : FEq a c q) (h' : FEq b d q) :
    FEq (pr a b) (pr c d) q := (h.upr' h).upr' (h.upr' h')
theorem feq_reindex {I : Type} (e : Equiv.Perm I) {a : I → Name Q} {g : Q ≃o Q} {q : Q}
    (h : ∀ i, FEq ((a i).map g) (a (e i)) q) :
    FEq ((Grd.fam a).map g) (Grd.fam a) q := by
  refine (p1_FEq_def _ _ _).2 ⟨fun i t ht _ => ⟨t,le_rfl,e i,le_top,(h i).mono ht⟩,?_⟩
  intro j t ht _
  obtain ⟨i, rfl⟩ := e.surjective j
  exact ⟨t, le_rfl, i, by change t ≤ g ⊤; rw [g.map_top]; exact le_top, (h i).mono ht⟩
end SymZF
namespace Conc
open SymZF
variable (p : Par)
abbrev Cq := Cloud.Q (Y p)
abbrev Nm := Name (Cq p)
noncomputable def pureAut (g : Gr p) := aut p g (fun _ _ => Equiv.refl _)
noncomputable def move (g : Gr p) (τ : Nm p) := τ.map (pureAut p g)
theorem move_one (τ : Nm p) : move p 1 τ = τ := by
  have h : pureAut p 1 = OrderIso.refl _ := Cloud.au_refl (Y := Y p)
  rw [move,h,map_refl]
theorem move_mul (g h : Gr p) (τ : Nm p) : move p (g*h) τ = move p g (move p h τ) := by
  have ht : (pureAut p h).trans (pureAut p g) = pureAut p (g*h) :=
    Cloud.au_trans (Y := Y p) h g (fun _ _ => Equiv.refl _) (fun _ _ => Equiv.refl _)
  unfold move
  rw [map_map,ht]
def clss (r : Cq p) (τ : Nm p) : Set (Nm p) := {z | FEq τ z r}
theorem clss_eq {r : Cq p} {τ σ : Nm p} : clss p r τ = clss p r σ ↔ FEq τ σ r := by
  constructor
  · intro h
    have hv : σ ∈ clss p r σ := FEq.refl _ _
    rwa [← h] at hv
  · intro h
    exact Set.ext fun _ => ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩
noncomputable def ac (g : Gr p) (x : Set (Nm p)) := {z | move p g⁻¹ z ∈ x}
theorem ac_one (x : Set (Nm p)) : ac p 1 x = x := by
  ext z
  simp [ac,move_one]
theorem ac_mul (g h : Gr p) (x : Set (Nm p)) : ac p (g*h) x = ac p g (ac p h x) := by
  ext z
  simp only [ac,Set.mem_setOf_eq,mul_inv_rev,move_mul]
theorem ac_move {r : Cq p} {g : Gr p} (hg : pureAut p g r = r) (τ : Nm p) :
    ac p g (clss p r τ) = clss p r (move p g τ) := by
  ext z
  change FEq τ (move p g⁻¹ z) r ↔ FEq (move p g τ) z r
  have hp : ∀ σ σ' : Nm p, FEq (move p g σ) (move p g σ') r ↔ FEq σ σ' r := by
    intro σ σ'
    constructor
    · intro h
      have e := FEq.map (pureAut p g).symm h
      unfold move at e
      rw [p1_map_symm,p1_map_symm,(pureAut p g).symm_apply_eq.mpr hg.symm] at e
      exact e
    · intro h
      have e := FEq.map (pureAut p g) h
      rwa [hg] at e
  rw [← hp τ (move p g⁻¹ z), ← move_mul, mul_inv_cancel,move_one]
def Pure (e : (SY p).D) (τ : Nm p) : Prop :=
  ∀ π : Pm p, Cloud.Kp (sup p) e.1 e.2.1 π → SEq (τ.map (Cloud.ap π)) τ
noncomputable def cut (e : (SY p).D) (s : Cq p) :=
  PF.Cd.res (Cloud.Ps (Cloud.Fp (sup p) e.1 e.2.1)) s
theorem le_cut (e : (SY p).D) (s : Cq p) : s ≤ cut p e s := PF.Cd.le_res _ _
theorem cut_eq {e : (SY p).D} {σ τ : Nm p} (hσ : Pure p e σ) (hτ : Pure p e τ)
    {s : Cq p} (h : FEq σ τ s) : FEq σ τ (cut p e s) :=
  Cloud.feq_res (sup p) (Cloud.Fp_lt (sup p) e.1 _ e.2.2)
    (fun π hp => hσ π (fun b a z hz ha => hp b a z ⟨hz,ha⟩))
    (fun π hp => hτ π (fun b a z hz ha => hp b a z ⟨hz,ha⟩)) h
theorem cut_mem {e : (SY p).D} {σ τ : Nm p} (hσ : Pure p e σ) (hτ : Pure p e τ)
    {s : Cq p} (h : FMem σ τ s) : FMem σ τ (cut p e s) :=
  Cloud.fmem_res (sup p) (Cloud.Fp_lt (sup p) e.1 _ e.2.2)
    (fun π hp => hσ π (fun b a z hz ha => hp b a z ⟨hz,ha⟩))
    (fun π hp => hτ π (fun b a z hz ha => hp b a z ⟨hz,ha⟩)) h
theorem cut_fix {e : (SY p).D} {g : Gr p} (hg : g ∈ HA p e.1) (s : Cq p) :
    pureAut p g (cut p e s) = cut p e s := by
  letI := (Y p).grp
  letI := (Y p).act
  refine PF.act_fix (Cloud.mv_pres (Y p) g (fun _ _ => Equiv.refl _)) ?_ (PF.Cd.dom_res _ _)
  rintro ⟨b,a,z,w⟩ ha
  have hf : Cloud.Fx (sup p) e.1 a := ha.2
  show (⟨b,(show (Y p).Gp from g) • a,z,w⟩ : Cloud.K (Y p)) = _
  rw [hf g hg]
theorem ac_cut {e : (SY p).D} {g : Gr p} (hg : g ∈ HA p e.1) (s : Cq p) (τ : Nm p) :
    ac p g (clss p (cut p e s) τ) = clss p (cut p e s) (move p g τ) :=
  ac_move p (cut_fix p hg s) τ
theorem move_pure {e : (SY p).D} {τ : Nm p} (ht : Pure p e τ) {g : Gr p}
    (hg : g ∈ HA p e.1) : Pure p e (move p g τ) := by
  letI := (Y p).grp
  letI := (Y p).act
  intro π hπ
  let ρ : Pm p := fun b a => π b ((show (Y p).Gp from g) • a)
  have hρ : Cloud.Kp (sup p) e.1 e.2.1 ρ := by
    intro b a z hz ha
    unfold ρ
    rw [ha g hg]
    exact hπ b a z hz ha
  have h := SEq.map (pureAut p g) (ht ρ hρ)
  have he : (pureAut p g).trans (Cloud.ap π) = (Cloud.ap ρ).trans (pureAut p g) :=
    (Cloud.au_ap (Y := Y p) g (fun _ _ => Equiv.refl _) π).trans
      (Cloud.ap_au (Y := Y p) ρ g (fun _ _ => Equiv.refl _)).symm
  rw [map_map] at h
  unfold move
  rw [map_map,he]
  exact h
theorem move_HS {τ : Nm p} (ht : HS (SY p) τ) (g : Gr p) : HS (SY p) (move p g τ) :=
  ht.map (show pureAut p g ∈ (SY p).G from ⟨g,_,rfl⟩)
theorem move_mem {e : (SY p).D} {ξ τ : Nm p} {r : Cq p}
    (hξ : Cloud.Fixed (sup p) e ξ) (h : FMem τ ξ r) {g : Gr p} (hg : g ∈ HA p e.1)
    (hr : pureAut p g r = r) : FMem (move p g τ) ξ r := by
  have h1 := FMem.map (pureAut p g) h
  rw [hr] at h1
  exact h1.congr (FEq.refl _ _) ((hξ.2 _ ⟨g,hg,_,fun _ _ _ _ _ => rfl,rfl⟩).feq _)
theorem pure_fixed {e : (SY p).D} {ξ : Nm p} (h : Cloud.Fixed (sup p) e ξ) : Pure p e ξ :=
  fun _ hp => h.2 _ (Cloud.ap_mem (sup p) hp)
theorem pure_aut {e : (SY p).D} {τ : Nm p} (ht : Pure p e τ) (g : Gr p) (π : Pm p)
    (hp : Cloud.Kp (sup p) e.1 e.2.1 π) :
    SEq (τ.map (aut p g π)) (move p g τ) := by
  have h := SEq.map (pureAut p g) (ht π hp)
  have he : (Cloud.ap π).trans (pureAut p g) = aut p g π :=
    Cloud.ap_au (Y := Y p) π g (fun _ _ => Equiv.refl _)
  rw [map_map,he] at h
  exact h
end Conc

namespace Conc
open SymZF Grd
variable (p : Par)
def Cert (ξ J : Nm p) (s : Cq p) : Prop :=
  (∃ σ, HS (SY p) σ ∧ FEq J σ s) ∧
  ∃ b, ∃ y : Alg.V (p.F b) → Nm p, J = gname (av p b) y ∧
    (∀ i, FMem (y i) ξ s) ∧ ∀ i j, ∀ q ≤ s, FEq (y i) (y j) q → i = j
def NoCopy (ξ : Nm p) (s : Cq p) : Prop := ∀ t ≤ s, ∀ J, ¬ Cert p ξ J t
theorem Cert.down {ξ J : Nm p} {s t : Cq p} (ht : t ≤ s) (h : Cert p ξ J s) :
    Cert p ξ J t := by
  obtain ⟨⟨σ,hσ,he⟩,b,y,hJ,h1,h2⟩ := h
  exact ⟨⟨σ,hσ,he.mono ht⟩,b,y,hJ,fun i => (h1 i).mono ht,fun i j q hq => h2 i j q (hq.trans ht)⟩
theorem ev_block : Ev (fun N G => ∀ ξ ∈ N,
    (∃ b, Gate.Le (Vof (SY p) N G) (val N G (blk p b)) (val N G ξ)) ∨ ∃ s ∈ G, NoCopy p ξ s) := by
  refine (ev_graph'.and (ev_eq.and ((Ev.all fun b => Ev.const (blk p b)).and
    ((p1_dc (n := 1) (fun ρ q => ∃ J, Cert p (ρ 0) J q)).and
    ((p1_skg (n := 1) (fun q ρ J => Cert p (ρ 0) J q)
      (fun _ _ _ _ h h' => Cert.down p h h')).and
    (p1_skg (n := 1) (fun q ρ σ => HS (SY p) σ ∧ FEq (ρ 0) σ q)
      (fun _ _ _ _ h h' => ⟨h'.1,h'.2.mono h⟩))))))).mono ?_
  rintro N G ⟨hgr,he,hb,hd,hj,hk⟩ ξ hξ
  obtain ⟨s,hs,h | h⟩ := hd (fun _ => ξ) (fun _ => hξ)
  · obtain ⟨t,ht,_,J,hJ,h1,b,y,h2,h3,h4⟩ := hj s hs (fun _ => ξ) (fun _ => hξ) h
    obtain ⟨u,hu,_,σ,hσ,hS,h5⟩ := hk t ht (fun _ => J) (fun _ => hJ) h1
    refine .inl ⟨b,_,⟨σ,hσ,hS,?_⟩,hgr (blk p b) ξ J (hb b) hξ hJ
      ⟨t,ht,_,av p b,y,⟨rfl,h2⟩,h3,Asm.el_dis p b,h4⟩⟩
    exact (he J hJ σ hσ).2 ⟨u,hu,h5⟩
  · exact .inr ⟨s,hs,fun t ht J hc => h t ht ⟨J,hc⟩⟩
theorem has_support {e : (SY p).D} {τ : Nm p} (hτ : HS (SY p) τ) (s : Cq p) :
    ∃ d' : Dt p, ∀ h ∈ HA p d', ac p h (clss p (cut p e s) τ) = clss p (cut p e s) τ := by
  obtain ⟨d, hd⟩ := hτ.supp
  obtain ⟨d',h1,h2⟩ := (sup p).dir e.1 d.1
  refine ⟨d',fun h hh => ?_⟩
  rw [ac_cut p (e := e) (h1 hh)]
  exact (clss_eq p).2 ((hd (pureAut p h)
    ⟨h,h2 hh,fun _ _ => Equiv.refl _,fun _ _ _ _ _ => rfl,rfl⟩).feq _)
noncomputable def pin (z : Tp p) : Tp p := ⟨z.1,z.2.1,z.2.2.1,1⟩
theorem ac_pin {d' : Dt p} {x : Set (Nm p)} (hs : ∀ h ∈ HA p d', ac p h x = x)
    {h : Gr p} (hh : ∀ z ∈ d'.2, off p h z = h.1 z.2.1) (g : Gr p) :
    ac p h (ac p g x) = ac p (diag p h.1) (ac p g x) := by
  let u := diag p h.1
  have hw : (g⁻¹ * (u⁻¹ * h) * g) ∈ HA p d' := by
    refine zero_mem p ?_ _ ?_
    · change g.1⁻¹ * (h.1⁻¹ * h.1) * g.1 = 1
      rw [inv_mul_cancel,mul_one,inv_mul_cancel]
    · intro z hz
      change (off p g z)⁻¹ * ((h.1 z.2.1)⁻¹ * off p h z) * off p g z = 1
      rw [hh z hz,inv_mul_cancel,mul_one,inv_mul_cancel]
  have hm := congrArg (ac p (u*g)) (hs _ hw)
  rw [← ac_mul, show u*g*(g⁻¹*(u⁻¹*h)*g) = h*g by group, ac_mul,ac_mul] at hm
  exact hm
theorem graph_sym {e : (SY p).D} {d' : Dt p} {r : Cq p} {b : Fin p.m}
    {k : ℕ} (hk : dep p e.1 ≤ k) {τ : Nm p} (ht : HS (SY p) τ)
    (htp : Pure p e τ) (hr : ∀ h ∈ HA p e.1, pureAut p h r = r)
    (hs : ∀ h ∈ HA p d', ac p h (clss p r τ) = clss p r τ)
    (g : Alg.V (p.F b) → Dg p) (hg : ∀ i, g i ∈ Alg.K (dep p e.1))
    (heq : ∀ h ∈ (Alg.K k : Subgroup (Dg p)), ∀ v,
      ac p (diag p h) (ac p (diag p (g v)) (clss p r τ)) =
        ac p (diag p (g (h b • v))) (clss p r τ)) :
    ∃ σ, HS (SY p) σ ∧ FEq (gname (av p b) (fun v => move p (diag p (g v)) τ)) σ r := by
  classical
  let y := fun v => move p (diag p (g v)) τ
  let d : Dt p := (k, e.1.2 ∪ d'.2.image (pin p))
  have hd : HA p d ≤ HA p e.1 := HA_anti p ((dep_le p e.1).trans hk) Finset.subset_union_left
  have hy : ∀ v, clss p r (y v) = ac p (diag p (g v)) (clss p r τ) :=
    fun v => (ac_move p (hr _ (dep_mem p e.1 (hg v))) _).symm
  have hc : ∀ i, HS (SY p) ((gname (av p b) y).c i) :=
    fun i => HS.pr (av_HS p b i) (move_HS p ht _)
  have he : ∀ f ∈ (SY p).H (d,e.2), ∀ t ≤ r, t ≤ f r →
      FEq (gname (av p b) y) ((gname (av p b) y).map f) t := by
    rintro f ⟨h,hh,π,hπ,rfl⟩ t ht' _
    have hh' := hd hh
    have hπ' : Cloud.Kp (sup p) e.1 e.2.1 π :=
      fun b a z hz ha => hπ b a z hz (fun w hw => ha w (hd hw))
    have hc' : ∀ z ∈ d'.2, off p h z = h.1 z.2.1 := by
      intro z hz
      have hw := hh.2 (pin p z) (Finset.mem_union_right _ (Finset.mem_image_of_mem (pin p) hz))
      change off p h z = (1 : G p z.2.1)⁻¹ * h.1 z.2.1 * 1 at hw
      simpa only [inv_one,one_mul,mul_one] using hw
    apply FEq.symm
    apply feq_reindex (MulAction.toPerm (h.1 b))
    intro v
    change FEq ((pr (av p b v) (y v)).map (aut p h π)) (pr (av p b (h.1 b • v)) (y (h.1 b • v))) t
    rw [map_pr]
    refine ((map_av p h π b v).feq _).pr' ?_
    have hP := move_pure p htp (dep_mem p e.1 (hg v))
    apply ((pure_aut p hP h π hπ').feq t).trans
    apply FEq.mono _ ht'
    apply (clss_eq p).1
    change clss p r (move p h (y v)) = _
    rw [← ac_move p (hr h hh') (y v), hy, hy, ac_pin p hs hc', heq _ hh.1]
  obtain ⟨σ,hσ,_,h⟩ := Cloud.mix (sup p) (grow p) (d,e.2) hc he
  exact ⟨σ,hσ,h⟩
def Resolves (τ : Nm p) (s : Cq p) : Prop := ∀ u v : Dg p, ∀ t ≤ s,
  FEq (move p (diag p u) τ) (move p (diag p v) τ) t →
  FEq (move p (diag p u) τ) (move p (diag p v) τ) s
theorem resolve (τ : Nm p) (q : Cq p) : ∃ s ≤ q, Resolves p τ s := by
  let P := fun a : Dg p × Dg p => FEq (move p (diag p a.1) τ) (move p (diag p a.2) τ)
  let D := fun a s => P a s ∨ ∀ t ≤ s, ¬ P a t
  have hd : ∀ a q, ∃ s ≤ q, D a s := by
    intro a q
    by_cases h : ∃ s ≤ q, P a s
    · obtain ⟨s,hs,h⟩ := h
      exact ⟨s,hs,.inl h⟩
    · exact ⟨q,le_rfl,.inr (fun t ht he => h ⟨t,ht,he⟩)⟩
  have hm : ∀ a q s, s ≤ q → D a q → D a s :=
    fun _ _ _ h he => he.imp (fun h' => FEq.mono h' h) (fun h' t ht => h' t (ht.trans h))
  obtain ⟨s,hs,h⟩ := Cloud.fuse (sup p) (mk_dg p) D hd hm q
  exact ⟨s,hs,fun u v t ht h' => (h (u,v)).resolve_right (fun hn => hn t ht h')⟩
theorem no_orbit {e : (SY p).D} {ξ τ : Nm p} (hξ : Cloud.Fixed (sup p) e ξ)
    (ht : HS (SY p) τ) (hp : Pure p e τ) {s : Cq p} (hmem : FMem τ ξ s)
    (hd : Resolves p τ s) (hn : ∀ J, ¬ Cert p ξ J s) :
    ∀ u ∈ (Alg.K (dep p e.1) : Subgroup (Dg p)),
      ac p (diag p u) (clss p (cut p e s) τ) = clss p (cut p e s) τ := by
  let r := cut p e s
  let x := clss p r τ
  let A := fun u => ac p (diag p u)
  obtain ⟨d',hs⟩ := has_support p (e := e) ht s
  have hm : ∀ u ∈ (Alg.K (dep p d') : Subgroup (Dg p)),
      u ∈ Alg.K (dep p e.1) → A u x = x := fun _ hu _ => hs _ (dep_mem p d' hu)
  by_contra h
  obtain ⟨b,k,hk,f,hf,hact,hf'⟩ := Alg.block_orbit A (n := dep p e.1)
    (fun u => ac_one p u) (fun g _ h _ => ac_mul p (diag p g) (diag p h)) hm h
  choose g hg hg' using fun v : Alg.V (p.F b) => hf' (v,0)
  let y := fun v => move p (diag p (g v)) τ
  have hys : ∀ v, clss p r (y v) = f (v,0) := by
    intro v
    rw [hg' v]
    exact (ac_cut p (e := e) (dep_mem p e.1 (hg v)) s τ).symm
  have he : ∀ u ∈ (Alg.K k : Subgroup (Dg p)), ∀ v,
      ac p (diag p u) (ac p (diag p (g v)) x) = ac p (diag p (g (u b • v))) x := by
    intro u hu v
    have ht' := hact u hu v 0
    rw [hg',hg'] at ht'
    exact ht'.symm
  have hJ := graph_sym p (e := e) hk ht hp (fun _ hh => cut_fix p (e := e) hh s) hs g hg he
  obtain ⟨σ,hσ,heq⟩ := hJ
  refine hn (gname (av p b) y) ⟨⟨σ,hσ,heq.mono (le_cut p e s)⟩,b,y,rfl,?_,?_⟩
  · intro i
    have hi := dep_mem p e.1 (hg i)
    exact (move_mem p hξ (cut_mem p hp (pure_fixed p hξ) hmem) hi
      (cut_fix p (e := e) hi s)).mono (le_cut p e s)
  · intro i j t ht' he'
    have hd' := hd (g i) (g j) t ht' he'
    have hP := fun v => move_pure p hp (dep_mem p e.1 (hg v))
    have hc : clss p r (y i) = clss p r (y j) :=
      (clss_eq p).2 (cut_eq p (hP i) (hP j) hd')
    rw [hys,hys] at hc
    exact congrArg Prod.fst (hf hc)
theorem diagonal_fixed {e : (SY p).D} {ξ τ : Nm p} (hξ : Cloud.Fixed (sup p) e ξ)
    (ht : HS (SY p) τ) (hp : Pure p e τ) {s : Cq p} (hmem : FMem τ ξ s)
    (hn : NoCopy p ξ s) (u : Dg p) (hu : u ∈ Alg.K (dep p e.1)) :
    FEq (move p (diag p u) τ) τ (cut p e s) := by
  have hgu := dep_mem p e.1 hu
  apply cut_eq p (move_pure p hp hgu) hp
  apply FEq.loc
  intro q hq
  obtain ⟨t,ht',hd⟩ := resolve p τ q
  have hts := ht'.trans hq
  have hx := no_orbit p hξ ht hp (hmem.mono hts) hd (hn t hts) u hu
  rw [ac_cut p (e := e) hgu] at hx
  exact ⟨t,ht',((clss_eq p).1 hx).mono (le_cut p e t)⟩
noncomputable def common (e : (SY p).D) : (SY p).D := ((dep p e.1,e.1.2),e.2)
theorem common_fixed {e : (SY p).D} {ξ τ : Nm p} (hξ : Cloud.Fixed (sup p) e ξ)
    (ht : HS (SY p) τ) (hp : Pure p e τ) {s : Cq p} (hmem : FMem τ ξ s) (hn : NoCopy p ξ s) :
    ∃ σ, Cloud.Fixed (sup p) (common p e) σ ∧ FEq τ σ s := by
  let r := cut p e s
  let x := clss p r τ
  obtain ⟨d',hs⟩ := has_support p (e := e) ht s
  have hh : ∀ u ∈ (Alg.K (dep p e.1) : Subgroup (Dg p)), ∀ g ∈ HA p e.1,
      ac p (diag p u) (ac p g x) = ac p g x := by
    intro u hu g hg
    have hm := move_mem p hξ (cut_mem p hp (pure_fixed p hξ) hmem) hg (cut_fix p (e := e) hg s)
    have h := diagonal_fixed p hξ (move_HS p ht g) (move_pure p hp hg) (hm.mono (le_cut p e s)) hn u hu
    unfold x r
    rw [ac_cut p (e := e) hg,ac_cut p (e := e) (dep_mem p e.1 hu)]
    exact (clss_eq p).2 h
  have hd : HA p (common p e).1 ≤ HA p e.1 := HA_anti p (dep_le p e.1) (Finset.Subset.refl _)
  have he : ∀ f ∈ (SY p).H (common p e), ∀ t ≤ r, t ≤ f r → FEq τ (τ.map f) t := by
    rintro f ⟨g,hg,π,hπ,rfl⟩ t ht' _
    have ha := rigid p (ac p) (ac_one p) (ac_mul p) (d := e.1) hs hh g hg
    rw [ac_cut p (e := e) (hd hg)] at ha
    have hπ' : Cloud.Kp (sup p) e.1 e.2.1 π :=
      fun b a z hz ha => hπ b a z hz (fun w hw => ha w (hd hw))
    exact (((clss_eq p).1 ha).symm.mono ht').trans ((pure_aut p hp g π hπ').symm.feq _)
  obtain ⟨σ,hσ,hσ',heq⟩ := Cloud.mix (sup p) (grow p) (common p e) ht.child he
  exact ⟨σ,⟨hσ,hσ'⟩,heq.mono (le_cut p e s)⟩
end Conc

namespace Conc
open SymZF
variable (p : Par)
noncomputable def root (ξ : Nm p) : (SY p).D := Cloud.sup (sup p) ξ
theorem local_rep {ξ : Nm p} (hξ : HS (SY p) ξ) {τ : Nm p} (hτ : HS (SY p) τ)
    {s q : Cq p} {d : Dt p} (h : Cloud.Bfix (sup p) d (root p ξ).2 τ q)
    (hs : s ≤ q) (hm : FMem τ ξ s) (hn : NoCopy p ξ s) :
    ∃ σ, Cloud.Fixed (sup p) (common p (root p ξ)) σ ∧ FEq τ σ s := by
  obtain ⟨ρ,hρ,hf,he⟩ := Cloud.mix (sup p) (grow p) (d,(root p ξ).2) hτ.child h
  have hp : Pure p (root p ξ) ρ := by
    intro π hπ
    exact hf _ (Cloud.ap_mem (sup p)
      (fun b a z hz _ => hπ b a z hz (Cloud.clean (sup p) ξ hz)))
  have hξ' : Cloud.Fixed (sup p) (root p ξ) ξ := ⟨hξ,Cloud.sup_spec (sup p) hξ⟩
  obtain ⟨σ,hσ,h'⟩ := common_fixed p hξ' hρ hp (hm.congr (he.mono hs) (FEq.refl _ _)) hn
  exact ⟨σ,hσ,(he.mono hs).trans h'⟩
theorem finish : Asm.HMin p := by
  have hcloud := Cloud.ev_cloud (sup p) (Asm.T p.r) (Asm.mk_T p.r).le
  have horbit := ev_block p
  have hfixed := Cloud.ev_fixed (sup p) (Asm.hZ p) (fun ξ => common p (root p ξ))
  refine (Ev.filt.and (hcloud.and (horbit.and hfixed))).mono ?_
  rintro N G ⟨hf,hc,ho,hw⟩ X ⟨ξ,hξ,hS,rfl⟩ hn
  rcases ho ξ hξ with h | ⟨s,hs,hns⟩
  · exact .inl h
  right
  by_contra hle
  apply hn
  apply hw ξ hξ hS
  intro i hi hi'
  have hm := (val_mem N G ξ (val N G (ξ.c i))).2 ⟨i,hi,hi',rfl⟩
  obtain ⟨q,hq,d,_,hb⟩ := hc ξ hξ hS hle (ξ.c i) hi' (hS.child i) hm
  obtain ⟨t,ht,hts,htq⟩ := hf.dir s hs q hq
  obtain ⟨u,hu,hut,hui⟩ := hf.dir t ht (ξ.w i) hi
  refine ⟨u,hu,local_rep p hS (hS.child i) hb (hut.trans htq) (FMem.child ξ i hui) ?_⟩
  exact fun v hv => hns v ((hv.trans hut).trans hts)
end Conc

open OMA.S_mo_82972
theorem OMA.solution : type_of% @OMA.S_mo_82972.main := by
  have hmin : ∀ p, Asm.HMin p := Conc.finish
  exact Fin1.final hmin
