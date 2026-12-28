import OMAReductions.R_mo_408178_R1

-- Step mo-408178.R1.H1: hypothesis H1 of reduction mo-408178.R1
-- Credit: @ordinarybob
-- Countable saturation of free ultrapowers over Nat: every countable partial
-- elementary correspondence extends by one element via finite conjunctions,
-- existential projection, Los's theorem, and a decreasing chain of sets in U.

open FirstOrder FirstOrder.Language Filter

private lemma realize_ex_unit {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    {ι : Type} (φ : L.Formula (ι ⊕ Unit)) (v : ι → M) :
    Formula.Realize
      ((BoundedFormula.relabel (Sum.map id (fun _ => (0 : Fin 1))) φ).ex : L.Formula ι) v ↔
      ∃ y : M, φ.Realize (Sum.elim v (fun _ => y)) := by
  change BoundedFormula.Realize
      (BoundedFormula.relabel (Sum.map id (fun _ => (0 : Fin 1))) φ).ex v default ↔ _
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun y => ?_
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congr (congrArg (BoundedFormula.Realize φ) ?_) (Subsingleton.elim _ _))
  ext x
  cases x with
  | inl i => rfl
  | inr u =>
    simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.castAdd_zero,
      Fin.cast_refl, id_eq]
    exact Fin.snoc_last (α := fun _ => M) y (default : Fin 0 → M)

theorem OMA.solution : OMA.R_mo_408178_R1.H1 := by
  intro L _ M _ hM hInf U hU
  dsimp only
  intro ι _ v w hvw a
  classical
  let _ : Countable M := hM
  let _ : Infinite M := hInf
  let enc : Encodable (L.Formula (ι ⊕ Unit)) := Encodable.ofCountable _
  let ψ (j : ℕ) : L.Formula (ι ⊕ Unit) :=
    match enc.decode j with
    | none => ⊤
    | some φ => if φ.Realize (Sum.elim v (fun _ => a)) then φ else φ.not
  have hψ_va (j : ℕ) : (ψ j).Realize (Sum.elim v (fun _ => a)) := by
    dsimp only [ψ]
    cases hdec : enc.decode j with
    | none => exact Formula.realize_top.mpr trivial
    | some φ =>
      by_cases h : φ.Realize (Sum.elim v (fun _ => a))
      · simp [h]
      · simp [h]
  let Ψ (k : ℕ) : L.Formula (ι ⊕ Unit) :=
    ((List.range k).map ψ).foldr (· ⊓ ·) ⊤
  have realize_Ψ : ∀ {X : Type} [L.Structure X] (k : ℕ) (f : ι ⊕ Unit → X),
      (Ψ k).Realize f ↔ ∀ j < k, (ψ j).Realize f := by
    intro X _ k f
    change BoundedFormula.Realize (((List.range k).map ψ).foldr (· ⊓ ·) ⊤) f default ↔ _
    rw [BoundedFormula.realize_foldr_inf]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Formula.Realize]
  let θ (k : ℕ) : L.Formula ι :=
    (BoundedFormula.relabel (Sum.map id (fun _ => (0 : Fin 1))) (Ψ k)).ex
  have hθ_w (k : ℕ) : (θ k).Realize w := by
    rw [← hvw (θ k), realize_ex_unit]
    exact ⟨a, (realize_Ψ k _).mpr fun j _ => hψ_va j⟩
  let wrep (i : ι) : ℕ → M :=
    @Quotient.out _ (Filter.productSetoid (U : Filter ℕ) fun _ => M) (w i)
  have hw_eq : (fun i => (wrep i : (U : Filter ℕ).Product fun _ : ℕ => M)) = w := by
    funext i
    exact @Quotient.out_eq _ (Filter.productSetoid (U : Filter ℕ) fun _ => M) (w i)
  have hS (k : ℕ) : ∀ᶠ n : ℕ in U,
      ∃ y : M, ∀ j < k, (ψ j).Realize (Sum.elim (fun i => wrep i n) (fun _ => y)) := by
    have hlos := FirstOrder.Language.Ultraproduct.realize_formula_cast
      (u := U) (M := fun _ : ℕ => M) (θ k) wrep
    have htw : (θ k).Realize (fun i => (wrep i : (U : Filter ℕ).Product fun _ : ℕ => M)) := by
      rw [hw_eq]
      exact hθ_w k
    filter_upwards [hlos.mp htw] with n hn
    obtain ⟨y, hy⟩ := (realize_ex_unit (Ψ k) _).mp hn
    exact ⟨y, (realize_Ψ k _).mp hy⟩
  let P (n k : ℕ) : Prop :=
    k ≤ n ∧ ∃ y : M, ∀ j < k, (ψ j).Realize (Sum.elim (fun i => wrep i n) (fun _ => y))
  have hP0 (n : ℕ) : P n 0 :=
    ⟨Nat.zero_le n, Classical.arbitrary M, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  let S (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun k => P n k)
  have hS_ne (n : ℕ) : (S n).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hP0 n⟩⟩
  let kmax (n : ℕ) : ℕ := (S n).max' (hS_ne n)
  have hkmax_P (n : ℕ) : P n (kmax n) :=
    (Finset.mem_filter.mp (Finset.max'_mem (S n) (hS_ne n))).2
  have hle_kmax (n k : ℕ) (hk : P n k) : k ≤ kmax n :=
    Finset.le_max' (S n) k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk.1), hk⟩)
  choose brep hbrep using fun n => (hkmax_P n).2
  let b : (U : Filter ℕ).Product fun _ : ℕ => M := brep
  refine ⟨b, fun φ => ?_⟩
  let j := enc.encode φ
  have hwb_eq : Sum.elim w (fun _ => b) =
      fun x : ι ⊕ Unit => ((Sum.elim wrep (fun _ : Unit => brep) x : ℕ → M) :
        (U : Filter ℕ).Product fun _ : ℕ => M) := by
    funext x
    cases x with
    | inl i => exact (congrFun hw_eq i).symm
    | inr u => rfl
  have hψ_wb : (ψ j).Realize (Sum.elim w (fun _ => b)) := by
    rw [hwb_eq]
    refine (FirstOrder.Language.Ultraproduct.realize_formula_cast
      (u := U) (M := fun _ : ℕ => M) (ψ j) (Sum.elim wrep (fun _ => brep))).mpr ?_
    filter_upwards [hU (Filter.eventually_ge_atTop (j + 1)), hS (j + 1)] with n hn hSn
    have hk : j + 1 ≤ kmax n := hle_kmax n (j + 1) ⟨hn, hSn⟩
    have hfn : (fun x : ι ⊕ Unit => Sum.elim wrep (fun _ => brep) x n) =
        Sum.elim (fun i => wrep i n) (fun _ => brep n) := by
      funext x
      cases x <;> rfl
    rw [hfn]
    exact hbrep n j (Nat.lt_of_succ_le hk)
  have hdec : enc.decode j = some φ := enc.encodek φ
  dsimp only [ψ] at hψ_wb
  rw [hdec] at hψ_wb
  dsimp only at hψ_wb
  by_cases h : φ.Realize (Sum.elim v (fun _ => a))
  · rw [if_pos h] at hψ_wb
    exact iff_of_true h hψ_wb
  · rw [if_neg h, Formula.realize_not] at hψ_wb
    exact iff_of_false h hψ_wb
