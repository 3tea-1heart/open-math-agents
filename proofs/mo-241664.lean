import OMAStatements.S_mo_241664

private lemma parseval_norm_sq {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun i => (inner ℝ (b i) x) ^ 2) (‖x‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (b.hasSum_inner_mul_inner x x).congr_fun fun i => by rw [sq, real_inner_comm (b i) x]

private lemma summable_inner_sq_prod {E H α μ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →L[ℝ] H) (e : HilbertBasis α ℝ E) (h : HilbertBasis μ ℝ H)
    (hA : Summable (fun k => ‖A (e k)‖ ^ 2)) :
    Summable (fun p : α × μ => (inner ℝ (h p.2) (A (e p.1))) ^ 2) := by
  refine (summable_prod_of_nonneg fun _ => sq_nonneg _).2
    ⟨fun k => (parseval_norm_sq h (A (e k))).summable,
      hA.congr fun k => (parseval_norm_sq h (A (e k))).tsum_eq.symm⟩

private lemma summable_adjoint_norm_sq {E H α μ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →L[ℝ] H) (e : HilbertBasis α ℝ E) (h : HilbertBasis μ ℝ H)
    (hA : Summable (fun k => ‖A (e k)‖ ^ 2)) :
    Summable (fun j => ‖A.adjoint (h j)‖ ^ 2) :=
  (summable_inner_sq_prod A e h hA).prod_symm.prod.congr fun j =>
    ((parseval_norm_sq e (A.adjoint (h j))).congr_fun fun k => by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]; rfl).tsum_eq

private lemma summable_bilinear_diag {H α : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] H) (u : α → H) (hu : Summable (fun k => ‖u k‖ ^ 2)) :
    Summable (fun k => B (u k) (u k)) :=
  Summable.of_norm_bounded (hu.mul_left ‖B‖) fun _ => by
    rw [sq, ← mul_assoc]; exact B.le_opNorm₂ _ _

private lemma trace_eq_inner {E H α μ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →L[ℝ] H) (e : HilbertBasis α ℝ E) (h : HilbertBasis μ ℝ H)
    (hA : Summable (fun k => ‖A (e k)‖ ^ 2)) (T : H →L[ℝ] H)
    (B : H →L[ℝ] H →L[ℝ] H) (x : H) (hT : ∀ a b, inner ℝ (T a) b = inner ℝ (B a b) x) :
    (∑' j, inner ℝ (T (A (A.adjoint (h j)))) (h j)) =
      inner ℝ (∑' k, B (A (e k)) (A (e k))) x := by
  have hTA : Summable (fun k => ‖(T.comp A) (e k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => by
      rw [← mul_pow]; gcongr; exact T.le_opNorm _) (hA.mul_left (‖T‖ ^ 2))
  have key : ∀ a b : ℝ, ‖a * b‖ ≤ a ^ 2 + b ^ 2 := fun a b =>
    abs_le.2 ⟨by nlinarith [sq_nonneg (a + b)], by nlinarith [sq_nonneg (a - b)]⟩
  have hf : Summable (Function.uncurry fun k j =>
      inner ℝ (h j) (T (A (e k))) * inner ℝ (h j) (A (e k))) :=
    Summable.of_norm_bounded ((summable_inner_sq_prod _ e h hTA).add
      (summable_inner_sq_prod A e h hA)) fun _ => key _ _
  have hrow : ∀ k, (∑' j, inner ℝ (h j) (T (A (e k))) * inner ℝ (h j) (A (e k))) =
      inner ℝ (B (A (e k)) (A (e k))) x := fun k => by
    rw [← hT, ← h.tsum_inner_mul_inner]
    simp only [real_inner_comm]
  have hcol : ∀ j, (∑' k, inner ℝ (h j) (T (A (e k))) * inner ℝ (h j) (A (e k))) =
      inner ℝ (T (A (A.adjoint (h j)))) (h j) := fun j => by
    rw [real_inner_comm, ← T.adjoint_inner_left, ← A.adjoint_inner_left, ← e.tsum_inner_mul_inner]
    simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
  have hc := hf.tsum_comm
  simp only [hrow, hcol] at hc
  exact hc.trans (((innerSL ℝ).flip x).map_tsum (summable_bilinear_diag B _ hA)).symm

private lemma comp_adjoint_apply {V V₀ : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    {S : V →L[ℝ] V} {J : V →L[ℝ] V₀} {incl : V₀ →L[ℝ] V}
    (hCM : OMA.S_mo_241664.IsCameronMartinSpace S J incl) (u : V₀) : J (J.adjoint u) = u := by
  have hJ : ∀ a ∈ S.ker, J a = 0 := fun a ha => hCM.1 (by rw [hCM.2.1, map_zero]; exact ha)
  obtain ⟨v, rfl⟩ := hCM.2.2.1 u
  obtain ⟨a, ha, b, hb, rfl⟩ := S.ker.exists_add_mem_mem_orthogonal v
  rw [map_add, hJ a ha, zero_add]
  refine congrArg J (ext_inner_right ℝ fun z => ?_)
  obtain ⟨c, hc, d, hd, rfl⟩ := S.ker.exists_add_mem_mem_orthogonal z
  rw [ContinuousLinearMap.adjoint_inner_left, map_add, hJ c hc, zero_add, hCM.2.2.2 b d hb hd,
    inner_add_right, Submodule.inner_left_of_mem_orthogonal hc hb, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_241664.main := by
  intro V V₀ H ι κ μ _ _ _ _ _ _ _ _ _ S _ _ J incl hCM Φ hΦ B v w h
  have hΦw : Summable (fun k => ‖Φ (w k)‖ ^ 2) := hΦ κ w
  have hAA : ∀ y, (Φ.comp J) ((Φ.comp J).adjoint y) = Φ (Φ.adjoint y) := fun y => by
    simp [ContinuousLinearMap.adjoint_comp, comp_adjoint_apply hCM]
  have hΦJv : Summable (fun k => ‖(Φ.comp J) (v k)‖ ^ 2) := by
    have h1 : Summable (fun j => ‖(Φ.comp J).adjoint (h j)‖ ^ 2) :=
      (summable_adjoint_norm_sq Φ w h hΦw).congr fun j => by
        simp only [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, hAA]
    simpa only [ContinuousLinearMap.adjoint_adjoint] using summable_adjoint_norm_sq _ h v h1
  have htr : ∀ (x : H) (Tx : H →L[ℝ] H), (∀ a b, inner ℝ (Tx a) b = inner ℝ (B a b) x) →
      (∑' j, inner ℝ (Tx ((Φ.comp J) ((Φ.comp J).adjoint (h j)))) (h j)) =
        inner ℝ (∑' k, B (Φ (w k)) (Φ (w k))) x := fun x Tx hTx => by
    simp only [hAA]
    exact trace_eq_inner Φ w h hΦw Tx B x hTx
  refine ⟨summable_bilinear_diag B _ hΦJv, summable_bilinear_diag B _ hΦw,
    ext_inner_right ℝ fun x => ?_, htr⟩
  have hTx : ∀ a b, inner ℝ (InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ)
      ((ContinuousLinearMap.compL ℝ H H ℝ (innerSL ℝ x)).comp B) a) b = inner ℝ (B a b) x :=
    fun a b => (InnerProductSpace.continuousLinearMapOfBilin_apply _ a b).trans (real_inner_comm _ _)
  exact (trace_eq_inner _ v h hΦJv _ B x hTx).symm.trans (htr x _ hTx)
