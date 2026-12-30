import OMAStatements.S_mo_458470_c2

namespace OMA.P_mo_458470_c2

/-- `T` is a filling of the diagram `μ` by `Fin n`: `T p` is the cell of `p`. -/
def IsTab {n : ℕ} (μ : YoungDiagram) (T : Fin n → ℕ × ℕ) : Prop :=
  Function.Injective T ∧ ∀ c, c ∈ μ ↔ ∃ p, T p = c

lemma exists_tab {n : ℕ} (μ : YoungDiagram) (h : μ.cells.card = n) :
    ∃ T : Fin n → ℕ × ℕ, IsTab μ T := by
  let e := μ.cells.equivFinOfCardEq h
  refine ⟨fun p => (e.symm p).1, fun p q hpq => e.symm.injective (Subtype.ext hpq), fun c => ?_⟩
  constructor
  · intro hc
    exact ⟨e ⟨c, hc⟩, by simp⟩
  · rintro ⟨p, rfl⟩
    exact (e.symm p).2

lemma count_col {n : ℕ} {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T) (i j : ℕ) :
    (Finset.univ.filter fun p => (T p).2 = j ∧ (T p).1 < i).card = min i (μ.colLen j) := by
  rw [← Finset.card_range (min i (μ.colLen j))]
  apply Finset.card_bij (fun p _ => (T p).1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : ((T p).1, j) ∈ μ := (hT.2 _).2 ⟨p, by rw [← hp.1]⟩
    rw [YoungDiagram.mem_iff_lt_colLen] at h1
    simp [hp.2, h1]
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hT.1 (Prod.ext h (hp.1.trans hq.1.symm))
  · intro b hb
    simp only [Finset.mem_range, lt_min_iff] at hb
    obtain ⟨p, hp⟩ := (hT.2 (b, j)).1 (YoungDiagram.mem_iff_lt_colLen.2 hb.2)
    exact ⟨p, by simp [hp, hb.1], by simp [hp]⟩

lemma count_row {n : ℕ} {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T) (i : ℕ) :
    (Finset.univ.filter fun p => (T p).1 = i).card = μ.rowLen i := by
  rw [← Finset.card_range (μ.rowLen i)]
  apply Finset.card_bij (fun p _ => (T p).2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : (i, (T p).2) ∈ μ := (hT.2 _).2 ⟨p, by rw [← hp]⟩
    rw [YoungDiagram.mem_iff_lt_rowLen] at h1
    simp [h1]
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hT.1 (Prod.ext (hp.trans hq.symm) h)
  · intro b hb
    simp only [Finset.mem_range] at hb
    obtain ⟨p, hp⟩ := (hT.2 (i, b)).1 (YoungDiagram.mem_iff_lt_rowLen.2 hb)
    exact ⟨p, by simp [hp], by simp [hp]⟩

lemma count_le {n : ℕ} {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T) (S : Fin n → ℕ)
    (hS : ∀ p q, p ≠ q → (T p).2 = (T q).2 → S p ≠ S q) (i j : ℕ) :
    (Finset.univ.filter fun p => (T p).2 = j ∧ S p < i).card ≤
      (Finset.univ.filter fun p => (T p).2 = j ∧ (T p).1 < i).card := by
  rw [count_col hT, le_min_iff]
  constructor
  · conv_rhs => rw [← Finset.card_range i]
    apply Finset.card_le_card_of_injOn S
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp [hp.2]
    · intro p hp q hq h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      by_contra hne
      exact hS p q hne (hp.1.trans hq.1.symm) h
  · calc _ ≤ (Finset.univ.filter fun p => (T p).2 = j ∧ (T p).1 < μ.colLen j).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          rw [← YoungDiagram.mem_iff_lt_colLen]
          exact (hT.2 _).2 ⟨p, by rw [← hp.1]⟩
      _ = _ := by rw [count_col hT, min_self]

lemma sum_fib {n : ℕ} (T : Fin n → ℕ × ℕ) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ j ∈ Finset.univ.image (fun p => (T p).2),
        (Finset.univ.filter fun p => (T p).2 = j ∧ P p).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (T p).2)
    (t := Finset.univ.image (fun p => (T p).2))]
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext p
    simp [and_comm]
  · intro p _
    simp

lemma dom_le {n : ℕ} {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T) (S : Fin n → ℕ)
    (hS : ∀ p q, p ≠ q → (T p).2 = (T q).2 → S p ≠ S q) (i : ℕ) :
    (Finset.univ.filter fun p => S p < i).card ≤
      (Finset.univ.filter fun p => (T p).1 < i).card := by
  rw [sum_fib T, sum_fib T (fun p => (T p).1 < i)]
  exact Finset.sum_le_sum fun j _ => count_le hT S hS i j

lemma dom_eq {n : ℕ} {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T) (S : Fin n → ℕ)
    (hS : ∀ p q, p ≠ q → (T p).2 = (T q).2 → S p ≠ S q)
    (he : ∀ i, (Finset.univ.filter fun p => S p < i).card =
      (Finset.univ.filter fun p => (T p).1 < i).card) (p : Fin n) :
    (S p, (T p).2) ∈ μ := by
  rw [YoungDiagram.mem_iff_lt_colLen]
  set j := (T p).2 with hj
  have h := he (μ.colLen j)
  rw [sum_fib T, sum_fib T (fun p => (T p).1 < μ.colLen j),
    Finset.sum_eq_sum_iff_of_le fun j' _ => count_le hT S hS _ j'] at h
  have h1 := h j (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have h2 : (Finset.univ.filter fun q => (T q).2 = j ∧ S q < μ.colLen j) =
      Finset.univ.filter fun q => (T q).2 = j := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.1
    · rw [h1]
      apply Finset.card_le_card
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq, ?_⟩
      rw [← YoungDiagram.mem_iff_lt_colLen]
      exact (hT.2 _).2 ⟨q, by rw [← hq]⟩
  have h3 : p ∈ Finset.univ.filter fun q => (T q).2 = j := by simp [hj]
  rw [← h2] at h3
  simpa using (Finset.mem_filter.1 h3).2.2

lemma count_perm {n : ℕ} (g : Equiv.Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p => P (g p)).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun p _ => g p)
  · intro p hp; simpa using hp
  · intro p _ q _ h; exact g.injective h
  · intro q hq; exact ⟨g⁻¹ q, by simpa using hq, by simp⟩

lemma factor {n : ℕ} {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T)
    (g : Equiv.Perm (Fin n))
    (hS : ∀ p q, p ≠ q → (T p).2 = (T q).2 → (T (g⁻¹ p)).1 ≠ (T (g⁻¹ q)).1) :
    ∃ c r : Equiv.Perm (Fin n), (∀ p, (T (c p)).2 = (T p).2) ∧ (∀ p, (T (r p)).1 = (T p).1) ∧
      g = c * r := by
  have h := dom_eq hT (fun p => (T (g⁻¹ p)).1) hS
    (fun i => count_perm g⁻¹ (fun p => (T p).1 < i))
  choose f hf using fun p => (hT.2 _).1 (h p)
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have h1 := hf p
    rw [hpq, hf q] at h1
    simp only [Prod.mk.injEq] at h1
    exact hS p q hne h1.2.symm h1.1.symm
  let c := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hc : ∀ p, c p = f p := fun p => rfl
  refine ⟨c⁻¹, c * g, fun p => ?_, fun p => ?_, by simp⟩
  · have := hf (c⁻¹ p)
    rw [show f (c⁻¹ p) = p from c.apply_symm_apply p] at this
    rw [this]
  · rw [Equiv.Perm.mul_apply, hc, hf]
    simp

lemma diag_eq {n : ℕ} {μ ν : YoungDiagram} {T U : Fin n → ℕ × ℕ} (hT : IsTab μ T)
    (hU : IsTab ν U)
    (he : ∀ i, (Finset.univ.filter fun p => (U p).1 < i).card =
      (Finset.univ.filter fun p => (T p).1 < i).card) : μ = ν := by
  have key : ∀ (T : Fin n → ℕ × ℕ) i, (Finset.univ.filter fun p => (T p).1 < i + 1).card =
      (Finset.univ.filter fun p => (T p).1 < i).card +
        (Finset.univ.filter fun p => (T p).1 = i).card := by
    intro T i
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · rw [Finset.disjoint_filter]
      intro p _ h
      omega
  have hr : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    have h1 := he (i + 1)
    rw [key, key, he i, count_row hT, count_row hU] at h1
    omega
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hr]

lemma card_cellsOfRowLens (w : List ℕ) : (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a w ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint, Finset.card_map, ih]
    · simp
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp at h1 h2
      omega

/-- The diagram of a partition. -/
noncomputable def diag {n : ℕ} (P : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (P.parts.sort (· ≥ ·)) (by
    exact (Multiset.pairwise_sort _ _).sortedGE)

lemma card_diag {n : ℕ} (P : n.Partition) : (diag P).cells.card = n := by
  have h : (diag P).cells = YoungDiagram.cellsOfRowLens (P.parts.sort (· ≥ ·)) := rfl
  rw [h, card_cellsOfRowLens, ← Multiset.sum_coe, Multiset.sort_eq, P.parts_sum]

lemma diag_injective {n : ℕ} : Function.Injective (diag (n := n)) := by
  intro P Q h
  have h1 := congrArg YoungDiagram.rowLens h
  unfold diag at h1
  rw [YoungDiagram.rowLens_ofRowLens_eq_self, YoungDiagram.rowLens_ofRowLens_eq_self] at h1
  · apply Nat.Partition.ext
    rw [← Multiset.sort_eq P.parts (· ≥ ·), h1, Multiset.sort_eq]
  · intro x hx; exact Q.parts_pos ((Multiset.mem_sort _).1 hx)
  · intro x hx; exact P.parts_pos ((Multiset.mem_sort _).1 hx)

open Representation

section Ops

variable {k : Type*} [Field k] {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- The row symmetrizer. -/
noncomputable def aOp (T : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V) :
    Module.End k V :=
  ∑ r ∈ Finset.univ.filter (fun r : Equiv.Perm (Fin n) => ∀ p, (T (r p)).1 = (T p).1), ρ r

/-- The signed column symmetrizer. -/
noncomputable def bOp (T : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V) :
    Module.End k V :=
  ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin n) => ∀ p, (T (c p)).2 = (T p).2),
    ((Equiv.Perm.sign c : ℤ) : k) • ρ c

lemma rho_mul_aOp (T : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V)
    (s : Equiv.Perm (Fin n)) (hs : ∀ p, (T (s p)).1 = (T p).1) : ρ s * aOp T ρ = aOp T ρ := by
  unfold aOp
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun r _ => s * r)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro p
    rw [Equiv.Perm.mul_apply, hs, hr]
  · intro r _ r' _ h
    exact mul_left_cancel h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨s⁻¹ * r, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p
    rw [← hr p, ← hs, Equiv.Perm.mul_apply]
    congr 2
    exact s.apply_symm_apply (r p)
  · intro r _
    rw [map_mul]

lemma bOp_mul_rho (T : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V)
    (s : Equiv.Perm (Fin n)) (hs : ∀ p, (T (s p)).2 = (T p).2) :
    bOp T ρ * ρ s = ((Equiv.Perm.sign s : ℤ) : k) • bOp T ρ := by
  unfold bOp
  rw [Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_bij (fun r _ => r * s)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro p
    rw [Equiv.Perm.mul_apply, hr, hs]
  · intro r _ r' _ h
    exact mul_right_cancel h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r * s⁻¹, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p
    rw [Equiv.Perm.mul_apply, hr, ← hs]
    congr 2
    exact s.apply_symm_apply p
  · intro r _
    rw [map_mul, smul_mul_assoc, smul_smul]
    congr 1
    · rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    · exact (map_mul ρ r s).symm

variable [CharZero k]

lemma mid_zero (T U : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V)
    (g : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p ≠ q) (h1 : (T p).2 = (T q).2)
    (h2 : (U (g⁻¹ p)).1 = (U (g⁻¹ q)).1) : bOp T ρ * ρ g * aOp U ρ = 0 := by
  have ha := rho_mul_aOp U ρ (Equiv.swap (g⁻¹ p) (g⁻¹ q)) (by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h2]
    · rw [h4, h2]
    · rfl)
  have hb := bOp_mul_rho T ρ (Equiv.swap p q) (by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h1]
    · rw [h4, h1]
    · rfl)
  rw [Equiv.Perm.sign_swap hpq] at hb
  have hg : g * Equiv.swap (g⁻¹ p) (g⁻¹ q) = Equiv.swap p q * g := by
    rw [Equiv.mul_swap_eq_swap_mul]
    congr 2
    · exact g.apply_symm_apply p
    · exact g.apply_symm_apply q
  have h : bOp T ρ * ρ g * aOp U ρ = - (bOp T ρ * ρ g * aOp U ρ) := by
    calc bOp T ρ * ρ g * aOp U ρ
        = bOp T ρ * ρ (g * Equiv.swap (g⁻¹ p) (g⁻¹ q)) * aOp U ρ := by
          rw [map_mul, ← mul_assoc, mul_assoc (bOp T ρ * ρ g), ha]
      _ = (bOp T ρ * ρ (Equiv.swap p q)) * ρ g * aOp U ρ := by
          rw [hg, map_mul, ← mul_assoc]
      _ = _ := by
          rw [hb]
          simp
  have h2 : (2 : k) • (bOp T ρ * ρ g * aOp U ρ) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma mid_scalar {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T)
    (ρ : Representation k (Equiv.Perm (Fin n)) V) (g : Equiv.Perm (Fin n)) :
    ∃ χ : k, bOp T ρ * ρ g * aOp T ρ = χ • (bOp T ρ * aOp T ρ) := by
  by_cases h : ∃ p q, p ≠ q ∧ (T p).2 = (T q).2 ∧ (T (g⁻¹ p)).1 = (T (g⁻¹ q)).1
  · obtain ⟨p, q, h1, h2, h3⟩ := h
    exact ⟨0, by rw [mid_zero T T ρ g p q h1 h2 h3, zero_smul]⟩
  · push Not at h
    obtain ⟨c, r, hc, hr, rfl⟩ := factor hT g h
    refine ⟨((Equiv.Perm.sign c : ℤ) : k), ?_⟩
    rw [map_mul, ← mul_assoc, bOp_mul_rho T ρ c hc, mul_assoc, rho_mul_aOp T ρ r hr,
      smul_mul_assoc]

/-- The operators coming from the group algebra. -/
noncomputable abbrev RR (ρ : Representation k (Equiv.Perm (Fin n)) V) :
    Subalgebra k (Module.End k V) := ρ.asAlgebraHom.range

omit [CharZero k] in
lemma rho_mem (ρ : Representation k (Equiv.Perm (Fin n)) V) (g : Equiv.Perm (Fin n)) :
    ρ g ∈ RR ρ := ⟨MonoidAlgebra.single g 1, by simp⟩

omit [CharZero k] in
lemma aOp_mem (T : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V) :
    aOp T ρ ∈ RR ρ := Subalgebra.sum_mem _ fun g _ => rho_mem ρ g

omit [CharZero k] in
lemma bOp_mem (T : Fin n → ℕ × ℕ) (ρ : Representation k (Equiv.Perm (Fin n)) V) :
    bOp T ρ ∈ RR ρ := Subalgebra.sum_mem _ fun g _ => Subalgebra.smul_mem _ (rho_mem ρ g) _

omit [CharZero k] in
lemma RR_ind (ρ : Representation k (Equiv.Perm (Fin n)) V) (M : Submodule k (Module.End k V))
    (h : ∀ g, ρ g ∈ M) (y : Module.End k V) (hy : y ∈ RR ρ) : y ∈ M := by
  obtain ⟨x, rfl⟩ := hy
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have := M.add_mem hx hy
    simpa using this
  | single g a => simpa using M.smul_mem a (h g)

lemma mid_scalar' {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T)
    (ρ : Representation k (Equiv.Perm (Fin n)) V) (y : Module.End k V) (hy : y ∈ RR ρ) :
    ∃ χ : k, bOp T ρ * y * aOp T ρ = χ • (bOp T ρ * aOp T ρ) := by
  have := RR_ind ρ ((Submodule.span k {bOp T ρ * aOp T ρ}).comap
    ((LinearMap.mulRight k (aOp T ρ)).comp (LinearMap.mulLeft k (bOp T ρ)))) (by
      intro g
      obtain ⟨χ, h⟩ := mid_scalar hT ρ g
      rw [Submodule.mem_comap, Submodule.mem_span_singleton]
      exact ⟨χ, h.symm⟩) y hy
  rw [Submodule.mem_comap, Submodule.mem_span_singleton] at this
  obtain ⟨χ, h⟩ := this
  exact ⟨χ, h.symm⟩

omit [CharZero k] in
lemma gen (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible] (w : V)
    (hw : w ≠ 0) (x : V) : ∃ y ∈ RR ρ, y w = x := by
  let S : Subrepresentation ρ :=
    ⟨(Subalgebra.toSubmodule (RR ρ)).map (LinearMap.applyₗ w), by
      rintro g _ ⟨y, hy, rfl⟩
      exact ⟨ρ g * y, (RR ρ).mul_mem (rho_mem ρ g) hy, rfl⟩⟩
  have hw' : w ∈ S := ⟨1, (RR ρ).one_mem, rfl⟩
  rcases hρ.eq_bot_or_eq_top S with h | h
  · rw [h] at hw'
    exact absurd hw' hw
  · have hx : x ∈ S := by rw [h]; trivial
    obtain ⟨y, hy, e⟩ := hx
    exact ⟨y, hy, e⟩

omit [CharZero k] in
lemma inter {V' : Type*} [AddCommGroup V'] [Module k V']
    {ρ : Representation k (Equiv.Perm (Fin n)) V} {σ : Representation k (Equiv.Perm (Fin n)) V'}
    (f : IntertwiningMap ρ σ) (T : Fin n → ℕ × ℕ) (v : V) :
    f ((bOp T ρ * aOp T ρ) v) = (bOp T σ * aOp T σ) (f v) := by
  simp only [aOp, bOp, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, f.isIntertwining]

lemma scalar_of_ne {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T)
    (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible]
    (h0 : bOp T ρ * aOp T ρ ≠ 0) (f : IntertwiningMap ρ ρ) :
    ∃ c : k, f = c • (1 : IntertwiningMap ρ ρ) := by
  obtain ⟨v, hv⟩ : ∃ v, (bOp T ρ * aOp T ρ) v ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (LinearMap.ext h)
  obtain ⟨y, hy, e⟩ := gen ρ _ hv (f v)
  obtain ⟨χ, hχ⟩ := mid_scalar' hT ρ (aOp T ρ * y * bOp T ρ)
    ((RR ρ).mul_mem ((RR ρ).mul_mem (aOp_mem T ρ) hy) (bOp_mem T ρ))
  refine ⟨χ, ?_⟩
  have h1 : f ((bOp T ρ * aOp T ρ) v) = χ • (bOp T ρ * aOp T ρ) v := by
    rw [inter, ← e, ← LinearMap.smul_apply, ← hχ]
    rfl
  have h2 : f - χ • (1 : IntertwiningMap ρ ρ) = 0 := by
    apply (IsIrreducible.injective_or_eq_zero (f - χ • (1 : IntertwiningMap ρ ρ))).resolve_left
    intro hi
    apply hv
    apply hi
    rw [map_zero]
    change f _ - χ • _ = 0
    rw [h1]
    exact sub_self _
  exact sub_eq_zero.1 h2

lemma dom_of_ne {μ : YoungDiagram} {T U : Fin n → ℕ × ℕ} (hT : IsTab μ T)
    (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible]
    (h0 : bOp T ρ * aOp T ρ ≠ 0) (h1 : bOp U ρ * aOp U ρ ≠ 0) (i : ℕ) :
    (Finset.univ.filter fun p => (U p).1 < i).card ≤
      (Finset.univ.filter fun p => (T p).1 < i).card := by
  obtain ⟨v, hv⟩ : ∃ v, aOp U ρ v ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (by rw [show aOp U ρ = 0 from LinearMap.ext h, mul_zero])
  obtain ⟨x, hx⟩ : ∃ v, bOp T ρ v ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by rw [show bOp T ρ = 0 from LinearMap.ext h, zero_mul])
  obtain ⟨y, hy, rfl⟩ := gen ρ _ hv x
  obtain ⟨g, hg⟩ : ∃ g, bOp T ρ * ρ g * aOp U ρ ≠ 0 := by
    by_contra h
    push Not at h
    have := RR_ind ρ (LinearMap.ker
      ((LinearMap.mulRight k (aOp U ρ)).comp (LinearMap.mulLeft k (bOp T ρ)))) (fun g => h g) y hy
    exact hx (congrArg (fun z : Module.End k V => z v) this)
  rw [← count_perm g⁻¹ (fun p => (U p).1 < i)]
  apply dom_le hT (fun p => (U (g⁻¹ p)).1)
  intro p q hpq h2 h3
  exact hg (mid_zero T U ρ g p q hpq h2 h3)

lemma eq_of_ne {μ ν : YoungDiagram} {T U : Fin n → ℕ × ℕ} (hT : IsTab μ T) (hU : IsTab ν U)
    (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible]
    (h0 : bOp T ρ * aOp T ρ ≠ 0) (h1 : bOp U ρ * aOp U ρ ≠ 0) : μ = ν :=
  diag_eq hT hU fun i => le_antisymm (dom_of_ne hT ρ h0 h1 i) (dom_of_ne hU ρ h1 h0 i)

lemma regular_ne {μ : YoungDiagram} {T : Fin n → ℕ × ℕ} (hT : IsTab μ T) :
    bOp T (leftRegular k (Equiv.Perm (Fin n))) * aOp T (leftRegular k (Equiv.Perm (Fin n))) ≠ 0 := by
  intro h
  have h1 := congrArg (fun z => (z (MonoidAlgebra.single 1 1)).coeff 1) h
  simp only [aOp, bOp, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply, ofMulAction_single,
    smul_eq_mul, mul_one, LinearMap.zero_apply, Finsupp.zero_apply] at h1
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1] at h1
  · simp at h1
  · intro c hc hne
    simp [hne]
  · simp
  · intro r hr hne
    apply Finset.sum_eq_zero
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
    rw [Finsupp.single_apply, if_neg, mul_zero]
    intro hcr
    apply hne
    ext p
    have h2 : c (r p) = p := by rw [← Equiv.Perm.mul_apply, hcr]; rfl
    have h3 := hc (r p)
    rw [h2] at h3
    exact congrArg Fin.val (hT.1 (Prod.ext (hr p) h3.symm))
  · simp

end Ops

section Count

open scoped MonoidAlgebra

variable {k : Type*} [Field k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]

/-- The module of a subrepresentation is the corresponding submodule. -/
noncomputable def subEquiv {ρ : Representation k G V} (W : Subrepresentation ρ) :
    W.toRepresentation.asModule ≃ₗ[k[G]] W.asSubmodule where
  toFun x := ⟨(W.toRepresentation.asModuleEquiv x : V), (W.toRepresentation.asModuleEquiv x).2⟩
  invFun x := W.toRepresentation.asModuleEquiv.symm ⟨x.1, x.2⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := by
    apply Subtype.ext
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp; rfl
    | add a b ha hb =>
      simp only [add_smul, map_add] at ha hb ⊢
      exact congrArg₂ (· + ·) ha hb
    | single g a =>
      exact (congrArg (fun y => ((W.toRepresentation.asModuleEquiv y : W.toSubmodule) : V))
        (Representation.single_smul W.toRepresentation a g x)).trans
        (Representation.single_smul ρ a g _).symm

lemma irr_iff {ρ : Representation k G V} (W : Subrepresentation ρ) :
    W.toRepresentation.IsIrreducible ↔ IsSimpleModule k[G] W.asSubmodule := by
  rw [irreducible_iff_isSimpleModule_asModule]
  exact (subEquiv W).isSimpleModule_iff

variable [CharZero k]

lemma semis [Finite G] (ρ : Representation k G V) : IsSemisimpleModule k[G] ρ.asModule := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 inferInstance

lemma exists_irr [Finite G] (ρ : Representation k G V) (z : Module.End k V) (hz : z ≠ 0) :
    ∃ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible ∧ ∃ v ∈ W, z v ≠ 0 := by
  have := semis ρ
  by_contra! h
  apply hz
  ext v
  have hv : (ρ.asModuleEquiv.symm v) ∈
      sSup {m : Submodule k[G] ρ.asModule | IsSimpleModule k[G] m} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
  rw [sSup_eq_iSup'] at hv
  change z (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v)) = 0
  generalize ρ.asModuleEquiv.symm v = u at hv ⊢
  induction hv using Submodule.iSup_induction' with
  | mem i x hx =>
    exact h (Subrepresentation.ofSubmodule' i.1) ((irr_iff _).2 i.2) x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

variable {V' : Type*} [AddCommGroup V'] [Module k V']

lemma pair_zero [Fintype G] [FiniteDimensional k V] [FiniteDimensional k V']
    (ρ : Representation k G V) (σ : Representation k G V')
    (h : ∀ f : IntertwiningMap ρ σ, f = 0) :
    ∑ g : G, σ.character g * ρ.character g⁻¹ = 0 := by
  have h0 : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card G : k) := invertibleOfNonzero h0
  have h1 := card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have : Subsingleton (IntertwiningMap ρ σ) := ⟨fun a b => by rw [h a, h b]⟩
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero h0)

lemma pair_ne [Fintype G] [FiniteDimensional k V] (ρ : Representation k G V)
    [hρ : ρ.IsIrreducible] : ∑ g : G, ρ.character g * ρ.character g⁻¹ ≠ 0 := by
  have h0 : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card G : k) := invertibleOfNonzero h0
  have h1 := card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  intro h
  rw [h, mul_zero, eq_comm, Nat.cast_eq_zero] at h1
  have : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    apply bot_ne_top (α := Subrepresentation ρ)
    apply SetLike.ext
    intro x
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  have : Nontrivial (IntertwiningMap ρ ρ) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨1, 0, fun e => hv (congrArg (fun f : IntertwiningMap ρ ρ => f v) e)⟩
  exact (Module.finrank_pos (R := k) (M := IntertwiningMap ρ ρ)).ne' h1

end Count

lemma lin_indep {k ι G : Type*} [Field k] [Fintype ι] [Fintype G] [Group G] (χ : ι → G → k)
    (h0 : ∀ i j, i ≠ j → ∑ g : G, χ i g * χ j g⁻¹ = 0) (h1 : ∀ i, ∑ g : G, χ i g * χ i g⁻¹ ≠ 0) :
    LinearIndependent k χ := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h : ∑ g : G, (∑ i, c i • χ i) g * χ j g⁻¹ = c j * ∑ g : G, χ j g * χ j g⁻¹ := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => mul_assoc _ _ _
    · intro i _ hij
      simp only [mul_assoc]
      rw [← Finset.mul_sum, h0 i j hij, mul_zero]
    · simp
  rw [hc] at h
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (h1 j)

lemma card_le_of_class {k ι : Type*} [Field k] [Fintype ι] {n : ℕ}
    (χ : ι → Equiv.Perm (Fin n) → k) (hχ : LinearIndependent k χ)
    (hc : ∀ i (g h : Equiv.Perm (Fin n)), χ i (h * g * h⁻¹) = χ i g) :
    Fintype.card ι ≤ Fintype.card (Fintype.card (Fin n)).Partition := by
  classical
  have h : ∀ i, ∃ f : (Fintype.card (Fin n)).Partition → k, ∀ g, f (Equiv.Perm.partition g) = χ i g := by
    intro i
    refine ⟨fun P => if hP : ∃ g : Equiv.Perm (Fin n), Equiv.Perm.partition g = P then
      χ i hP.choose else 0, fun g => ?_⟩
    have hP : ∃ g' : Equiv.Perm (Fin n), Equiv.Perm.partition g' = Equiv.Perm.partition g := ⟨g, rfl⟩
    beta_reduce
    rw [dif_pos hP]
    have h2 := Equiv.Perm.partition_eq_of_isConj.2 hP.choose_spec
    rw [isConj_iff] at h2
    obtain ⟨h, hh⟩ := h2
    rw [← hc i _ h, hh]
  choose f hf using h
  have hi : LinearIndependent k f := by
    apply LinearIndependent.of_comp (LinearMap.funLeft k k
      (Equiv.Perm.partition : Equiv.Perm (Fin n) → (Fintype.card (Fin n)).Partition))
    convert hχ using 1
    ext i g
    exact hf i g
  have := hi.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card] at this

section Main

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

omit [CharZero k] in
lemma hom_zero {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {ρ : Representation k (Equiv.Perm (Fin n)) V} {σ : Representation k (Equiv.Perm (Fin n)) V'}
    [ρ.IsIrreducible] [σ.IsIrreducible] (T : Fin n → ℕ × ℕ)
    (h : (bOp T ρ * aOp T ρ = 0 ∧ bOp T σ * aOp T σ ≠ 0) ∨
      (bOp T ρ * aOp T ρ ≠ 0 ∧ bOp T σ * aOp T σ = 0))
    (f : IntertwiningMap ρ σ) : f = 0 := by
  apply (IsIrreducible.bijective_or_eq_zero f).resolve_left
  intro hf
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply h2
    ext w
    obtain ⟨v, rfl⟩ := hf.2 w
    rw [← inter, h1]
    simp
  · apply h1
    ext v
    apply hf.1
    rw [inter, h2]
    simp

theorem exists_tab_ne (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible] :
    ∃ (μ : YoungDiagram) (T : Fin n → ℕ × ℕ), IsTab μ T ∧ bOp T ρ * aOp T ρ ≠ 0 := by
  classical
  by_contra! hcon
  have ht : ∀ P : (Fintype.card (Fin n)).Partition, ∃ T : Fin n → ℕ × ℕ, IsTab (diag P) T :=
    fun P => exists_tab _ (by rw [card_diag, Fintype.card_fin])
  choose T hT using ht
  let R := leftRegular k (Equiv.Perm (Fin n))
  have hW : ∀ P, ∃ W : Subrepresentation R, W.toRepresentation.IsIrreducible ∧
      bOp (T P) W.toRepresentation * aOp (T P) W.toRepresentation ≠ 0 := by
    intro P
    obtain ⟨W, h1, v, hv, h2⟩ := exists_irr R _ (regular_ne (k := k) (hT P))
    refine ⟨W, h1, fun h => h2 ?_⟩
    have h3 : ((bOp (T P) W.toRepresentation * aOp (T P) W.toRepresentation) ⟨v, hv⟩ : W.toSubmodule)
        = 0 := by rw [h]; rfl
    let ι : IntertwiningMap W.toRepresentation R := ⟨W.toSubmodule.subtype, fun g => rfl⟩
    have h4 := inter ι (T P) ⟨v, hv⟩
    rw [h3, map_zero] at h4
    exact h4.symm
  choose W hW1 hW2 using hW
  let χ : Option (Fintype.card (Fin n)).Partition → Equiv.Perm (Fin n) → k := fun o =>
    o.elim ρ.character fun P => (W P).toRepresentation.character
  have hz : ∀ P Q, P ≠ Q → bOp (T Q) (W P).toRepresentation * aOp (T Q) (W P).toRepresentation = 0 := by
    intro P Q hPQ
    by_contra h
    exact hPQ (diag_injective (eq_of_ne (hT P) (hT Q) (W P).toRepresentation (hW2 P) h))
  have hli : LinearIndependent k χ := by
    apply lin_indep
    · rintro (_ | P) (_ | Q) h
      · exact absurd rfl h
      · exact pair_zero (W Q).toRepresentation ρ
          (hom_zero (T Q) (Or.inr ⟨hW2 Q, hcon _ _ (hT Q)⟩))
      · exact pair_zero ρ (W P).toRepresentation
          (hom_zero (T P) (Or.inl ⟨hcon _ _ (hT P), hW2 P⟩))
      · have hPQ : P ≠ Q := fun e => h (congrArg some e)
        exact pair_zero (W Q).toRepresentation (W P).toRepresentation
          (hom_zero (T Q) (Or.inr ⟨hW2 Q, hz P Q hPQ⟩))
    · rintro (_ | P)
      · exact pair_ne ρ
      · exact pair_ne (W P).toRepresentation
  have := card_le_of_class χ hli (by
    rintro (_ | P) g h
    · exact char_conj ρ g h
    · exact char_conj (W P).toRepresentation g h)
  rw [Fintype.card_option] at this
  omega

theorem scalar (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible]
    (f : IntertwiningMap ρ ρ) : ∃ c : k, f = c • (1 : IntertwiningMap ρ ρ) := by
  obtain ⟨μ, T, hT, h⟩ := exists_tab_ne ρ
  exact scalar_of_ne hT ρ h f

end Main

section Decomp

open scoped MonoidAlgebra

/-- Maps from `X` into `M` that land in `c ≃ X ^ d`. -/
noncomputable def homEquiv {k A M X : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module k M] [Module A M] [IsScalarTower k A M] [AddCommGroup X] [Module k X] [Module A X]
    [IsScalarTower k A X] (c : Submodule A M) (d : ℕ) (e : c ≃ₗ[A] (Fin d → X))
    (h : ∀ (f : X →ₗ[A] M) (x : X), f x ∈ c) :
    (X →ₗ[A] M) ≃ₗ[k] (Fin d → Module.End A X) where
  toFun f j := LinearMap.proj j ∘ₗ e.toLinearMap ∘ₗ f.codRestrict c (h f)
  invFun g := c.subtype ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.pi g
  left_inv f := by
    ext x
    have : (LinearMap.pi fun j => LinearMap.proj j ∘ₗ e.toLinearMap ∘ₗ f.codRestrict c (h f)) x =
        e (f.codRestrict c (h f) x) := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [this, e.symm_apply_apply]
    rfl
  right_inv g := by
    funext j
    ext x
    have : LinearMap.codRestrict c (c.subtype ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.pi g) (h _) x =
        e.symm (LinearMap.pi g x) := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [this, e.apply_symm_apply]
    rfl
  map_add' f g := by
    funext j
    ext x
    have : LinearMap.codRestrict c (f + g) (h _) x =
        LinearMap.codRestrict c f (h _) x + LinearMap.codRestrict c g (h _) x := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.add_apply, LinearMap.add_apply]
    rw [this, map_add]
    rfl
  map_smul' a f := by
    funext j
    ext x
    have : LinearMap.codRestrict c (a • f) (h _) x =
        algebraMap k A a • LinearMap.codRestrict c f (h _) x :=
      Subtype.ext (algebraMap_smul A a (f x)).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.smul_apply, LinearMap.smul_apply,
      RingHom.id_apply]
    rw [this, map_smul, LinearMap.proj_apply, Pi.smul_apply, algebraMap_smul]
    rfl

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

omit [CharZero k] in
lemma nontriv {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible] : ∃ v : V, v ≠ 0 := by
  by_contra! hV
  apply bot_ne_top (α := Subrepresentation ρ)
  apply SetLike.ext
  intro x
  rw [hV x]
  exact ⟨fun _ => trivial, fun _ => rfl⟩

lemma scalar_unique (ρ : Representation k (Equiv.Perm (Fin n)) V) [hρ : ρ.IsIrreducible]
    (f : IntertwiningMap ρ ρ) : ∃! c : k, f = c • (1 : IntertwiningMap ρ ρ) := by
  obtain ⟨c, hc⟩ := scalar ρ f
  refine ⟨c, hc, fun c' hc' => ?_⟩
  obtain ⟨v, hv⟩ := nontriv ρ
  have h : c' • v = c • v := congrArg (fun f : IntertwiningMap ρ ρ => f v) (hc'.symm.trans hc)
  exact smul_left_injective k hv h

/-- The commutant of an irreducible representation is `k`. -/
noncomputable def endK (ρ : Representation k (Equiv.Perm (Fin n)) V) (hρ : ρ.IsIrreducible) :
    k ≃ₐ[k] IntertwiningMap ρ ρ :=
  AlgEquiv.ofBijective (Algebra.ofId k _) (by
    constructor
    · intro a b h
      exact (scalar_unique ρ (a • (1 : IntertwiningMap ρ ρ))).unique rfl h
    · intro f
      obtain ⟨c, hc⟩ := scalar ρ f
      exact ⟨c, hc.symm⟩)

lemma finrank_end (ρ : Representation k (Equiv.Perm (Fin n)) V) (hρ : ρ.IsIrreducible) :
    Module.finrank k (IntertwiningMap ρ ρ) = 1 := by
  rw [← (endK ρ hρ).toLinearEquiv.finrank_eq, Module.finrank_self]

theorem decomp (ρ : Representation k (Equiv.Perm (Fin n)) V) :
    ∃ (m : ℕ) (W : Fin m → Subrepresentation ρ) (d : Fin m → ℕ),
      (∀ i, (W i).toRepresentation.IsIrreducible) ∧
      (∀ i j, Nonempty ((W i).toRepresentation.Equiv (W j).toRepresentation) → i = j) ∧
      (∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
        ∃ i, Nonempty (U.toRepresentation.Equiv (W i).toRepresentation)) ∧
      (∀ i, 0 < d i ∧ d i = Module.finrank k (IntertwiningMap (W i).toRepresentation ρ)) ∧
      Nonempty (IntertwiningMap ρ ρ ≃ₐ[k] (Π i, Matrix (Fin (d i)) (Fin (d i)) k)) := by
  classical
  have := semis ρ
  let A := k[Equiv.Perm (Fin n)]
  let M := ρ.asModule
  have hfin : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  choose d pos S hle simple e using fun c : isotypicComponents A M ↦
    (IsIsotypic.isotypicComponents c.2).submodule_linearEquiv_fun
  let W : isotypicComponents A M → Subrepresentation ρ := fun c => Subrepresentation.ofSubmodule' (S c)
  have hW : ∀ c, (W c).toRepresentation.IsIrreducible := fun c => (irr_iff (W c)).2 (simple c)
  let ε := Finite.equivFin (isotypicComponents A M)
  have hcomp : ∀ c : isotypicComponents A M, c.1 = isotypicComponent A M (S c) := fun c =>
    haveI := simple c
    eq_isotypicComponent_of_le c.2 (hle c)
  let e' : ∀ c : isotypicComponents A M, c.1 ≃ₗ[A] (Fin (d c) → (W c).toRepresentation.asModule) :=
    fun c => (e c).some.trans (LinearEquiv.piCongrRight fun _ => (subEquiv (W c)).symm)
  let toLin : ∀ {U U' : Subrepresentation ρ}, U.toRepresentation.Equiv U'.toRepresentation →
      (U.asSubmodule ≃ₗ[A] U'.asSubmodule) := fun {U U'} φ =>
    (subEquiv U).symm.trans ((LinearEquiv.ofBijective
      (IntertwiningMap.equivLinearMapAsModule _ _ φ.toIntertwiningMap)
        φ.toLinearEquiv.bijective).trans (subEquiv U'))
  let ofLin : ∀ {U U' : Subrepresentation ρ}, (U.asSubmodule ≃ₗ[A] U'.asSubmodule) →
      U.toRepresentation.Equiv U'.toRepresentation := fun {U U'} φ =>
    IntertwiningMap.ofBijective ((IntertwiningMap.equivLinearMapAsModule _ _).symm
      ((subEquiv U).trans (φ.trans (subEquiv U').symm)).toLinearMap)
      ((subEquiv U).trans (φ.trans (subEquiv U').symm)).bijective
  refine ⟨_, fun i => W (ε.symm i), fun i => d (ε.symm i), fun i => hW _, ?_, ?_, ?_, ?_⟩
  · rintro i j ⟨φ⟩
    apply ε.symm.injective
    apply Subtype.ext
    rw [hcomp, hcomp (ε.symm j)]
    exact (toLin φ).isotypicComponent_eq
  · intro U hU
    have hs := (irr_iff U).1 hU
    let c : isotypicComponents A M := ⟨isotypicComponent A M U.asSubmodule, U.asSubmodule, hs, rfl⟩
    have := simple c
    obtain ⟨φ⟩ := isIsotypicOfType_submodule_iff.1
      (IsIsotypicOfType.isotypicComponent A M U.asSubmodule) (S c) (hle c)
    refine ⟨ε c, ?_⟩
    beta_reduce
    rw [ε.symm_apply_apply]
    exact ⟨ofLin (U := U) (U' := W c) φ.symm⟩
  · intro i
    beta_reduce
    generalize ε.symm i = c
    refine ⟨Nat.pos_of_ne_zero (pos c).1, ?_⟩
    have hsi : IsSimpleModule A (W c).toRepresentation.asModule :=
      (irreducible_iff_isSimpleModule_asModule _).1 (hW c)
    have hmem : ∀ (f : (W c).toRepresentation.asModule →ₗ[A] M) x, f x ∈ c.1 := by
      intro f x
      rcases f.injective_or_eq_zero with hf | hf
      · rw [hcomp c]
        have hl : LinearMap.range f ≤ isotypicComponent A M (S c) :=
          le_sSup ⟨(LinearEquiv.ofInjective f hf).symm.trans (subEquiv (W c))⟩
        exact hl ⟨x, rfl⟩
      · rw [hf]; exact zero_mem _
    rw [(IntertwiningMap.equivLinearMapAsModule (W c).toRepresentation ρ).finrank_eq,
      (homEquiv (k := k) c.1 (d c) (e' c) hmem).finrank_eq, Module.finrank_pi_fintype]
    have h1 : Module.finrank k (Module.End A (W c).toRepresentation.asModule) = 1 := by
      rw [← (IntertwiningMap.equivAlgEnd (ρ := (W c).toRepresentation)).toLinearEquiv.finrank_eq]
      exact finrank_end _ (hW c)
    rw [Finset.sum_congr rfl fun _ _ => h1]
    simp
  · exact ⟨(IntertwiningMap.equivAlgEnd (ρ := ρ)).trans <|
      (IsSemisimpleModule.endAlgEquiv k A M).trans <|
      (AlgEquiv.piCongrRight fun c => ((e' c).conjAlgEquiv k).trans <|
        (endVecAlgEquivMatrixEnd (Fin (d c)) k A _).trans <|
        (((endK _ (hW c)).trans (IntertwiningMap.equivAlgEnd _)).symm.mapMatrix)).trans <|
      AlgEquiv.piCongrLeft' k _ ε⟩

end Decomp

end OMA.P_mo_458470_c2

theorem OMA.solution : type_of% @OMA.S_mo_458470_c2.main := by
  intro k _ _ n V _ _ _ ρ
  exact ⟨fun hρ => ⟨fun f => OMA.P_mo_458470_c2.scalar_unique ρ f,
    OMA.P_mo_458470_c2.finrank_end ρ hρ⟩, OMA.P_mo_458470_c2.decomp ρ⟩
