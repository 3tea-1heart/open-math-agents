import OMAStatements.S_mo_403875

namespace OMA.S_mo_403875

open Matrix Topology
open scoped ComplexConjugate

noncomputable section

variable {m n : ℕ} {t : ℂ}

/- Traces of words BA^k descend to the quotient. On the regular slice
they recover the diagonal entries of B by a Vandermonde system. -/
private def words (p : TraceLevel n t) (k : Fin n) : ℂ :=
  trace (p.val.2 * p.val.1 ^ (k : ℕ))

private lemma words_invariant (p q : TraceLevel n t) (h : simultaneous p q) :
    words p = words q := by
  obtain ⟨U, hU, ha, hb⟩ := h
  have hu : U ∈ unitaryGroup (Fin n) ℂ := (mem_specialUnitaryGroup_iff.mp hU).1
  funext k
  have hw := SemiconjBy.mul_right hb (SemiconjBy.pow_right ha (k : ℕ))
  unfold words
  calc
    _ = trace (U * (p.val.2 * p.val.1 ^ (k : ℕ)) * star U) := by
      rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp hu, one_mul]
    _ = _ := by rw [hw.eq, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hu, mul_one]

private def characters : Quot (simultaneous (n := n) (t := t)) → (Fin n → ℂ) :=
  Quot.lift words words_invariant

private lemma continuous_characters :
    Continuous (characters (n := n) (t := t)) := by
  apply continuous_quot_lift
  refine continuous_pi fun k => ?_
  unfold words
  exact (continuous_subtype_val.snd.mul (continuous_subtype_val.fst.pow (k : ℕ))).matrix_trace

/- The first coordinate is determined by the determinant constraint. -/
private def entries (z : Fin m → Circle) (i : Fin (m + 1)) : ℂ :=
  ↑(Fin.cons (α := fun _ => Circle) (∏ j, z j)⁻¹ z i : Circle)

private lemma entries_prod (z : Fin m → Circle) : ∏ i, entries z i = 1 := by
  change ∏ i : Fin (m + 1), Circle.coeHom (Fin.cons (α := fun _ => Circle) (∏ j, z j)⁻¹ z i) = 1
  rw [← map_prod, Fin.prod_univ_succ]
  simp

private lemma entries_su (z : Fin m → Circle) :
    diagonal (entries z) ∈ specialUnitaryGroup (Fin (m + 1)) ℂ := by
  rw [mem_specialUnitaryGroup_iff, det_diagonal, mem_unitaryGroup_iff]
  refine ⟨?_, entries_prod z⟩
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  have h (i : Fin (m + 1)) : entries z i * star (entries z) i = 1 := by
    change entries z i * conj (entries z i) = 1
    rw [Complex.mul_conj]
    simp only [entries, Circle.normSq_coe, Complex.ofReal_one]
  simp_rw [h, diagonal_one]

private lemma continuous_val : Continuous (fun z : Circle => (z : ℂ)) :=
  continuous_subtype_val

private lemma continuous_entries : Continuous (entries (m := m)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [entries, Fin.cons_zero]
    apply continuous_val.comp
    apply Continuous.inv
    exact continuous_finsetProd _ fun j _ => continuous_apply j
  | succ j =>
    simp only [entries, Fin.cons_succ]
    exact continuous_val.comp (continuous_apply j : Continuous (fun z : Fin m → Circle => z j))

private lemma commuting_diag {d : Fin n → ℂ} (hd : Function.Injective d)
    {B : Matrix (Fin n) (Fin n) ℂ} (h : Commute (diagonal d) B) : B.IsDiag := by
  intro i j hij
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h.eq
  simp only [diagonal_mul, mul_diagonal] at e
  by_contra hn
  exact hij (hd (mul_right_cancel₀ hn (e.trans (mul_comm _ _))))

private lemma entries_of_su {v : Fin (m + 1) → ℂ}
    (hv : diagonal v ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) :
    ∃ z : Fin m → Circle, entries z = v := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, det_diagonal] at hv
  have hn (i : Fin (m + 1)) : ‖v i‖ = 1 := by
    have hi := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => M i i) hv.1
    simp only [diagonal_apply_eq, Pi.star_apply, one_apply_eq] at hi
    have hh := congrArg norm hi
    rw [norm_mul, norm_star, norm_one] at hh
    nlinarith [norm_nonneg (v i)]
  let z : Fin m → Circle := fun j => ⟨v j.succ, mem_sphere_zero_iff_norm.mpr (hn _)⟩
  have hs (j : Fin m) : entries z j.succ = v j.succ := by
    simp only [entries, Fin.cons_succ]
    rfl
  refine ⟨z, funext fun i => ?_⟩
  cases i using Fin.cases with
  | succ j => exact hs j
  | zero =>
    have hp := (entries_prod z).trans hv.2.symm
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at hp
    simp_rw [hs] at hp
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ =>
      norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) hp

variable {d : Fin (m + 1) → ℂ}
    (hD : diagonal d ∈ specialUnitaryGroup (Fin (m + 1)) ℂ)

private def representative (z : Fin m → Circle) : TraceLevel (m + 1) (∑ i, d i) :=
  ⟨(diagonal d, diagonal (entries z)), hD, entries_su z, commute_diagonal _ _, trace_diagonal d⟩

private def glue (z : Fin m → Circle) :
    Quot (simultaneous (n := m + 1) (t := ∑ i, d i)) :=
  Quot.mk simultaneous (representative hD z)

private lemma continuous_glue : Continuous (glue hD) := by
  have hr : Continuous (representative hD) := by
    unfold representative
    exact (continuous_const.prodMk continuous_entries.matrix_diagonal).subtype_mk _
  exact continuous_quot_mk.comp hr

private lemma glue_range (hd : Function.Injective d) : Set.range (glue hD) = cutFiber d := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨representative hD z, rfl, rfl⟩
  · rintro ⟨⟨⟨A, B⟩, _, hB, hc, _⟩, he, rfl⟩
    change A = diagonal d at he
    subst A
    have hdB := (commuting_diag hd hc).diagonal_diag
    obtain ⟨z, hz⟩ := entries_of_su (v := diag B) (hdB.symm ▸ hB)
    refine ⟨z, congrArg (Quot.mk simultaneous) (Subtype.ext ?_)⟩
    change (diagonal d, diagonal (entries z)) = (diagonal d, B)
    rw [hz, hdB]

private lemma characters_glue (z : Fin m → Circle) (k : Fin (m + 1)) :
    characters (glue hD z) k = ∑ j, entries z j * d j ^ (k : ℕ) := by
  change trace (diagonal (entries z) * diagonal d ^ (k : ℕ)) = _
  rw [diagonal_pow, diagonal_mul_diagonal, trace_diagonal]
  rfl

private lemma glue_embedding (hd : Function.Injective d) : IsEmbedding (glue hD) := by
  refine IsEmbedding.of_comp (continuous_glue hD) continuous_characters ?_
  refine ((continuous_characters.comp (continuous_glue hD)).isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  have hz : entries x - entries y = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hd
    intro k
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← characters_glue hD, ← characters_glue hD, sub_eq_zero]
    exact congrFun hxy k
  funext j
  apply Circle.ext
  simpa only [entries, Fin.cons_succ] using congrFun (sub_eq_zero.mp hz) j.succ

/- A real-valued continuous function identifies some antipodal pair. -/
private lemma antipodal (f : Circle → ℝ) (hf : Continuous f) : ∃ z, f z = f (-z) := by
  obtain ⟨x, hx⟩ : ∃ x : Circle, f x ≤ f (-x) := by
    rcases le_total (f 1) (f (-1)) with h | h
    · exact ⟨1, h⟩
    · exact ⟨-1, by simpa using h⟩
  exact intermediate_value_univ₂ (a := x) (b := -x) hf (hf.comp continuous_neg)
    hx (by simpa using hx)

/- If an injective circle map missed a point, move that point to -1
and take a continuous argument to get a real-valued injection. -/
private lemma circle_onto {f : Circle → Circle} (hf : Continuous f)
    (hi : Function.Injective f) : Function.Surjective f := by
  intro p
  by_contra hp
  let g : Circle → Circle := fun z => -(f z / p)
  have hg : Continuous g := (hf.div' (continuous_const (y := p))).neg
  have hs (z : Circle) : (g z : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, Circle.coe_ne_zero _⟩
    intro h
    have he : g z = -1 := Circle.injective_arg (by simpa using h)
    exact hp ⟨z, div_eq_one.mp (neg_inj.mp he)⟩
  have ha : Continuous (fun z => Complex.arg (g z : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (Complex.continuousAt_arg (hs z)).comp (f := fun w => (g w : ℂ))
        (continuous_val.comp hg).continuousAt
  obtain ⟨z, hz⟩ := antipodal _ ha
  have he : g z = g (-z) := Circle.injective_arg hz
  exact Circle.neg_ne_self z (hi (div_left_inj.mp (neg_inj.mp he))).symm

private lemma no_circle_injection (hm : 2 ≤ m) (f : (Fin m → Circle) → Circle)
    (hf : Continuous f) (hi : Function.Injective f) : False := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hba : b ≠ a := by simp [a, b]
  let line : Circle → Fin m → Circle := fun z i => if i = a then z else 1
  have hl : Continuous line := continuous_pi fun i => continuous_id.if_const _ continuous_const
  have hinj : Function.Injective line := by
    intro x y e
    simpa [line] using congrFun e a
  obtain ⟨z, hz⟩ := circle_onto (hf.comp hl) (hi.comp hinj) (f (fun _ => -1))
  have he : line z = fun _ => -1 := hi hz
  exact Circle.neg_ne_self 1 (by simpa [line, hba] using (congrFun he b).symm)

end

end OMA.S_mo_403875

open OMA.S_mo_403875

theorem OMA.solution : type_of% @OMA.S_mo_403875.main := by
  intro m d hd hD
  let e := (glue_embedding hD hd).toHomeomorph.trans (Homeomorph.setCongr (glue_range hD hd))
  refine ⟨⟨e.symm⟩, ?_⟩
  intro hm f hf hi
  exact no_circle_injection hm (f ∘ e) (hf.comp e.continuous) (hi.comp e.injective)
