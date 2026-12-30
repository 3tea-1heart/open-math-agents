import OMAStatements.S_mo_511107

namespace OMA.S_mo_511107

open Set FirstOrder FirstOrder.Language

variable {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}

private theorem part_ext {f g : Part R} (h : ∀ x y, f.graph x y ↔ g.graph x y) : f = g := by
  cases f; cases g; congr; ext; apply h

private theorem mul_graph (f g : Part R) (x z : X) :
    (f * g).graph x z ↔ ∃ y, g.graph x y ∧ f.graph y z := Iff.rfl

private theorem zero_left (f : Part R) : diag R ∅ * f = diag R ∅ :=
  part_ext fun x y => by simp [mul_graph, diag]

private theorem zero_right (f : Part R) : f * diag R ∅ = diag R ∅ :=
  part_ext fun x y => by simp [mul_graph, diag]

private theorem diag_mul (s t : Set X) : diag R s * diag R t = diag R (s ∩ t) :=
  part_ext fun x y => by
    simp [mul_graph, diag]
    aesop

private theorem diag_inj : Function.Injective (diag R) := fun s t h => by
  ext x
  simpa [diag] using congrArg (·.graph x x) h

private theorem ne_zero_iff (f : Part R) : f ≠ diag R ∅ ↔ ∃ x y, f.graph x y := by
  refine ⟨fun h => ?_, fun ⟨x, y, h⟩ e => (e ▸ h : (diag R ∅).graph x y).2⟩
  contrapose! h
  exact part_ext fun x y => by simp [h, diag]

private theorem map_zero (F : Part R ≃ Part S) (h : RespectsMul F) : F (diag R ∅) = diag S ∅ := by
  obtain ⟨a, ha⟩ := F.surjective (diag S ∅)
  rw [← zero_left a, h, ha, zero_right]

private theorem idem_diag {f : Part R} (hf : f * f = f) : f = diag R {x | f.graph x x} := by
  have h {x y} (h : f.graph x y) : x = y := by
    obtain ⟨z, hxz, hzy⟩ : (f * f).graph x y := hf.symm ▸ h
    exact f.injective h (f.functional hxz h ▸ hzy)
  refine part_ext fun x y => ⟨fun hxy => ?_, fun ⟨e, hx⟩ => e ▸ hx⟩
  obtain rfl := h hxy
  exact ⟨rfl, hxy⟩

private def Atom (f : Part R) : Prop :=
  f * f = f ∧ f ≠ diag R ∅ ∧ ∀ g, g * g = g → g * f = g → g ≠ diag R ∅ → g = f

private theorem atom_point (x : X) : Atom (diag R {x}) := by
  refine ⟨by simp [diag_mul], diag_inj.ne (singleton_ne_empty x), fun g hg hgp hgz => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, g = diag R s := ⟨_, idem_diag hg⟩
  rw [diag_mul, diag_inj.eq_iff, inter_eq_left] at hgp
  obtain rfl | rfl := subset_singleton_iff_eq.1 hgp
  exacts [(hgz rfl).elim, rfl]

private theorem atom_iff (f : Part R) : Atom f ↔ ∃ x, diag R {x} = f := by
  refine ⟨fun ⟨hf, hfz, hmin⟩ => ?_, fun ⟨x, e⟩ => e ▸ atom_point x⟩
  obtain ⟨s, rfl⟩ : ∃ s, f = diag R s := ⟨_, idem_diag hf⟩
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (ne_of_apply_ne (diag R) hfz)
  exact ⟨x, hmin _ (atom_point x).1 (by rw [diag_mul, singleton_inter_of_mem hx])
    (atom_point x).2.1⟩

private theorem atom_map (F : Part R ≃ Part S) (h : RespectsMul F) {f : Part R} (hf : Atom f) :
    Atom (F f) := by
  have h0 := map_zero F h
  refine ⟨by rw [← h, hf.1], h0 ▸ F.injective.ne hf.2.1, fun g hg hgf hgz => ?_⟩
  obtain ⟨p, rfl⟩ := F.surjective g
  rw [← h, F.injective.eq_iff] at hg hgf
  rw [hf.2.2 p hg hgf fun e => hgz (e ▸ h0)]

private theorem sandwich (f : Part R) (x y : X) :
    diag R {y} * f * diag R {x} ≠ diag R ∅ ↔ f.graph x y := by
  rw [ne_zero_iff]
  simp [mul_graph, diag, and_assoc]

private theorem reconstruct (F : Part R ≃ Part S) (h : RespectsMul F) :
    ∃! e : X ≃ Y, ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y := by
  choose p hp using fun x => (atom_iff _).1 (atom_map F h (atom_point (R := R) x))
  have hpi : Function.Injective p := fun x y he =>
    singleton_injective (diag_inj (F.injective (by rw [← hp x, ← hp y, he])))
  have hps : Function.Surjective p := fun y => by
    have h' : RespectsMul F.symm := fun a b => F.injective (by simp [h _ _])
    obtain ⟨x, hx⟩ := (atom_iff _).1 (atom_map F.symm h' (atom_point y))
    exact ⟨x, singleton_injective (diag_inj (by rw [hp, hx, F.apply_symm_apply]))⟩
  have he (f : Part R) (x y : X) : (F f).graph (p x) (p y) ↔ f.graph x y := by
    rw [← sandwich, ← sandwich, hp, hp, ← h, ← h, ← map_zero F h]
    exact F.injective.ne_iff
  refine ⟨Equiv.ofBijective p ⟨hpi, hps⟩, he, fun e' he' => ?_⟩
  ext x
  have hh := (he' (diag R {x}) x x).2 ⟨rfl, rfl⟩
  rw [← hp x] at hh
  exact hh.2

private theorem qf_iff_graph {n : ℕ} (a b : Fin n → X) :
    SameQF R a b ↔ ∃ f : Part R, ∀ i, f.graph (a i) (b i) := by
  constructor
  · rintro ⟨he, hr⟩
    refine ⟨⟨fun x y => ∃ i, a i = x ∧ b i = y, ?_, ?_, fun k r hk c d h => ?_⟩,
      fun i => ⟨i, rfl, rfl⟩⟩
    · rintro _ _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      exact (he i j).1 (hi.trans hj.symm)
    · rintro _ _ _ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
      exact (he i j).2 (hi.trans hj.symm)
    · choose s hs ht using h
      obtain rfl : a ∘ s = c := funext hs
      obtain rfl : b ∘ s = d := funext ht
      exact hr k r hk s
  · rintro ⟨f, hf⟩
    exact ⟨fun i j => ⟨fun h => f.functional (h ▸ hf i) (hf j),
        fun h => f.injective (h ▸ hf i) (hf j)⟩,
      fun k r hr s => f.preserves k r hr _ _ fun i => hf (s i)⟩

private theorem transfer (F : Part R ≃ Part S) (h : RespectsMul F) :
    ∃ e : X ≃ Y, ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b) := by
  obtain ⟨e, he, -⟩ := reconstruct F h
  refine ⟨e, fun n a b => ?_⟩
  rw [qf_iff_graph, qf_iff_graph, F.surjective.exists]
  simp [he]

private def relabel (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b → SameQF S (e ∘ a) (e ∘ b))
    (f : Part R) : Part S where
  graph x y := f.graph (e.symm x) (e.symm y)
  functional h₁ h₂ := e.symm.injective (f.functional h₁ h₂)
  injective h₁ h₂ := e.symm.injective (f.injective h₁ h₂)
  preserves n r hr a b hab := by
    simpa [Function.comp_def] using (h n _ _ ((qf_iff_graph _ _).2 ⟨f, hab⟩)).2 n r hr id

private def relabelEquiv (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b)) :
    Part R ≃ Part S where
  toFun := relabel e fun n a b => (h n a b).1
  invFun := relabel e.symm fun n a b hab => (h n _ _).2 (by simpa [Function.comp_def])
  left_inv f := part_ext fun x y => by simp [relabel]
  right_inv f := part_ext fun x y => by simp [relabel]

private theorem graph_continuous (F : Part R → Part S) (e : X ≃ Y)
    (h : ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y) (t : Bool) :
    @Continuous _ _ (partTopology R t) (partTopology S t) F := by
  have hh f x y : (F f).graph x y ↔ f.graph (e.symm x) (e.symm y) := by
    simpa using h f (e.symm x) (e.symm y)
  refine continuous_generateFrom_iff.2 fun U hU => TopologicalSpace.isOpen_generateFrom_of_mem ?_
  obtain ⟨x, y, rfl⟩ | hn := hU
  · exact Or.inl ⟨_, _, Set.ext fun f => hh f x y⟩
  · refine Or.inr ?_
    cases t
    · obtain ⟨x, y, rfl⟩ := hn
      exact ⟨_, _, Set.ext fun f => not_congr (hh f x y)⟩
    · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hn
      · exact Or.inl ⟨_, Set.ext fun f => not_congr (e.symm.exists_congr (hh f x))⟩
      · exact Or.inr ⟨_, Set.ext fun f => not_congr (e.symm.exists_congr fun x => hh f x y)⟩

private theorem aut_qf (g : X ≃ X) :
    IsAut R g ↔ ∀ (n : ℕ) (a : Fin n → X), SameQF R a (g ∘ a) :=
  ⟨fun hg _ _ => ⟨fun _ _ => g.injective.eq_iff.symm, fun k r hr _ => hg k r hr _ _ fun _ => rfl⟩,
    fun h n r hr a b hab => (funext hab : g ∘ a = b) ▸ (h n a).2 n r hr id⟩

private theorem aut_conjugate (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b)) (g : X ≃ X) :
    IsAut R g ↔ IsAut S ((e.symm.trans g).trans e) := by
  rw [aut_qf, aut_qf]
  exact forall_congr' fun n => (forall_congr' fun a => (h n _ _).trans
    (by simp [Function.comp_def])).trans e.surjective.comp_left.forall.symm

private theorem unary_realize_iff (X : Type*) [(oneRel 1).Structure X] :
    X ⊨ unarySentence ↔ ∃ z : X, ∀ x : X, Structure.RelMap (relation 1) ![x] ↔ x = z := by
  simp [Sentence.Realize, Formula.Realize, unarySentence]
  rfl

private theorem binary_realize_iff (X : Type*) [(oneRel 2).Structure X] :
    X ⊨ binarySentence ↔
      ∃ z : X, ∀ x y : X, Structure.RelMap (relation 2) ![x, y] ↔ x = z ∧ x ≠ y := by
  simp [Sentence.Realize, Formula.Realize, binarySentence]
  rfl

private theorem pointed (X : Type) [Countable X] [Infinite X] (z : X) : ∃ e : ℕ ≃ X, e 0 = z := by
  classical
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := X)
  exact ⟨e.trans (_root_.Equiv.swap (e 0) z), by simp⟩

end OMA.S_mo_511107

open OMA.S_mo_511107 FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_511107.main := by
  refine ⟨fun X Y R S => ⟨⟨fun ⟨F, hF⟩ => transfer F hF, fun ⟨e, he⟩ => ?_⟩, fun F hF => ?_,
    aut_conjugate⟩, ?_, ?_, fun X _ _ s h => ?_, fun X _ _ s h => ?_, fun a => ?_, fun a => ?_, ?_⟩
  · exact ⟨relabelEquiv e he, fun f g => part_ext fun x y => e.symm.surjective.exists⟩
  · refine ⟨reconstruct F hF, fun t => ?_⟩
    obtain ⟨e, he, -⟩ := reconstruct F hF
    exact ⟨graph_continuous F e he t, graph_continuous F.symm e.symm
      (fun f x y => by simpa using (he (F.symm f) (e.symm x) (e.symm y)).symm) t⟩
  · letI := oneRelStructure marker
    exact (unary_realize_iff ℕ).2 ⟨0, fun _ => Iff.rfl⟩
  · letI := oneRelStructure arrows
    exact (binary_realize_iff ℕ).2 ⟨0, fun _ _ => Iff.rfl⟩
  · letI := oneRelStructure marker
    obtain ⟨z, hz⟩ := (unary_realize_iff X).1 h
    obtain ⟨e, he⟩ := pointed X z
    refine ⟨⟨e, nofun, ?_⟩⟩
    rintro n ⟨rfl⟩ a
    have ha : e ∘ a = ![e (a 0)] := funext fun i => by fin_cases i; rfl
    change Structure.RelMap (relation 1) (e ∘ a) ↔ marker a
    rw [ha, hz, ← he]
    exact e.injective.eq_iff
  · letI := oneRelStructure arrows
    obtain ⟨z, hz⟩ := (binary_realize_iff X).1 h
    obtain ⟨e, he⟩ := pointed X z
    refine ⟨⟨e, nofun, ?_⟩⟩
    rintro n ⟨rfl⟩ a
    have ha : e ∘ a = ![e (a 0), e (a 1)] := funext fun i => by fin_cases i <;> rfl
    change Structure.RelMap (relation 2) (e ∘ a) ↔ arrows a
    rw [ha, hz, ← he]
    exact and_congr e.injective.eq_iff (not_congr e.injective.eq_iff)
  · letI := oneRelStructure marker
    exact Formula.realize_inf
  · letI := oneRelStructure arrows
    exact BoundedFormula.realize_ex.trans ⟨fun ⟨_, h, _⟩ => h,
      fun h => ⟨1, h, fun e => Nat.zero_ne_one (h.symm.trans e)⟩⟩
  · rintro ⟨F, hF⟩
    obtain ⟨e, he⟩ := transfer F hF
    have h := (he 1 (fun _ => e.symm 0) fun _ => e.symm 1).1
      ⟨fun _ _ => by simp, fun k r hr s => by
        obtain ⟨⟨rfl⟩, rfl⟩ := hr
        exact iff_of_false (fun h => h.2 rfl) fun h => h.2 rfl⟩
    exact Nat.one_ne_zero ((e.apply_symm_apply 1).symm.trans
      ((h.2 1 marker ⟨relation 1, rfl⟩ id).1 (e.apply_symm_apply 0)))
