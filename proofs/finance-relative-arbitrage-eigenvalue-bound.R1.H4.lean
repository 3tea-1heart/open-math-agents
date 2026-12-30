-- Credit: @amp2600
-- Credit: @longvvy
import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

noncomputable section
open Matrix Set
open scoped Matrix.Norms.Elementwise MatrixOrder Topology
open OMA.S_finance_relative_arbitrage_eigenvalue_bound (pdeF pdeFLower pdeFUpper)
namespace CapTransfer

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n k : ℕ} {L : ℝ} {p : Vec n} {M : Mat n}

private def Admissible (k : ℕ) (L : ℝ) (p : Vec n) (a : Mat n) : Prop :=
  aᵀ = a ∧
  (∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  a *ᵥ p = 0 ∧
  (∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = n - k ∧
    ∀ v ∈ W, v ⬝ᵥ v ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  ∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)

private lemma sq_nonneg_vec (x : Vec n) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Let P be the orthogonal projection onto a(W). For y = Px = aw we have w·y ≤ y·y by the lower
bound on W. Positivity on x-w then gives x·ax ≥ 2 x·y - w·y ≥ x·Px. -/
private lemma compress {a : Mat n} (ha : Admissible k L p a) :
    ∃ P : Mat n, Admissible k 1 p P ∧ ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (a *ᵥ x) := by
  obtain ⟨hs, hpos, hker, ⟨W, hdim, hw⟩, -⟩ := ha
  let f := a.toLin'.domRestrict W
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w h
    change a *ᵥ (w : Vec n) = 0 at h
    have hb := hw w w.property
    rw [h, dotProduct_zero] at hb
    exact Subtype.ext (dotProduct_self_eq_zero.mp (le_antisymm hb (sq_nonneg_vec (w : Vec n))))
  let V := (LinearMap.range f).comap (WithLp.linearEquiv 2 ℝ (Vec n)).toLinearMap
  let T := toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let P := T.symm V.starProjection
  have hm x : P *ᵥ x = (V.starProjection (WithLp.toLp 2 x)).ofLp := by
    rw [← T.apply_symm_apply V.starProjection]; rfl
  have hsym : Pᵀ = P :=
    (map_star T.symm _).symm.trans (congrArg T.symm (isSelfAdjoint_starProjection V))
  have hp x : x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    have h : P * P = P :=
      (map_mul T.symm _ _).symm.trans (congrArg T.symm V.isIdempotentElem_starProjection)
    conv_lhs => rw [← h, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hsym]
  have hle x : x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (a *ᵥ x) := by
    obtain ⟨w, h⟩ : P *ᵥ x ∈ LinearMap.range f := by
      rw [hm]; exact V.starProjection_apply_mem _
    change a *ᵥ (w : Vec n) = P *ᵥ x at h
    have h₁ := hw w w.property
    rw [h] at h₁
    have h₂ := sq_nonneg_vec ((w : Vec n) - P *ᵥ x)
    have h₃ := hpos (x - w)
    rw [mulVec_sub, h, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec (w : Vec n), ← mulVec_transpose, hs, h] at h₃
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ x) (w : Vec n)] at h₂
    linarith [hp x, h₁, h₂, h₃, dotProduct_comm x (P *ᵥ x)]
  refine ⟨P, ⟨hsym, fun x => hp x ▸ sq_nonneg_vec _, ?_, ⟨LinearMap.range f,
    (LinearMap.finrank_range_of_inj hf).trans hdim, fun x hx => ?_⟩, fun x => ?_⟩, hle⟩
  · have h := hle p
    rw [hp, hker, dotProduct_zero] at h
    exact dotProduct_self_eq_zero.mp (le_antisymm h (sq_nonneg_vec _))
  · rw [hm, Submodule.starProjection_eq_self_iff.mpr (show WithLp.toLp 2 x ∈ V from hx)]
  · have h := sq_nonneg_vec (x - P *ᵥ x)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ x) x] at h
    rw [one_mul]
    linarith [hp x]

private def cost (M a : Mat n) : ℝ := -(1 / 2 : ℝ) * (M * a).trace

/-- Factor every capped positive form through a fixed compact ball.
The cap bounds the squared norm of every column of the factor. -/
private lemma factor {a : Mat n} (hs : aᵀ = a)
    (hpos : ∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) (hker : a *ᵥ p = 0)
    (hcap : ∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)) :
    ∃ B : Mat n, B ∈ Metric.closedBall (0 : Mat n) (Real.sqrt L) ∧
      B *ᵥ p = 0 ∧ a = Bᵀ * B := by
  have hps : a.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, hpos⟩
  obtain ⟨B, hB⟩ : ∃ B : Mat n, a = Bᵀ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hps.nonneg
  have h x : x ⬝ᵥ (a *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨B, ?_, ?_, hB⟩
  · rw [mem_closedBall_zero_iff, Matrix.norm_le_iff (Real.sqrt_nonneg _)]
    intro i j
    refine Real.abs_le_sqrt ?_
    have hx := hcap (Pi.single j 1)
    rw [h, mulVec_single_one, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at hx
    rw [sq]
    exact (Finset.single_le_sum (f := fun t => B t j * B t j) (fun t _ => mul_self_nonneg _)
      (Finset.mem_univ i)).trans hx
  · rw [← dotProduct_self_eq_zero, ← h, hker, dotProduct_zero]

private lemma cost_continuous :
    Continuous (fun z : Mat n × Mat n => cost z.1 (z.2ᵀ * z.2)) :=
  continuous_const.mul (continuous_fst.matrix_mul
    (continuous_snd.matrix_transpose.matrix_mul continuous_snd)).matrix_trace

private lemma tangent_cost (ht : ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ (M *ᵥ v) ≤ 0)
    (B : Mat n) (hB : B *ᵥ p = 0) : 0 ≤ cost M (Bᵀ * B) := by
  unfold cost
  apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
  rw [trace_mul_cycle']
  exact Finset.sum_nonpos fun i _ => ht (B i) (congrFun hB i)

private def costs (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {r | ∃ a : Mat n, Admissible k L p a ∧ r = cost M a}

private lemma pdeF_eq : pdeF n k L p M = sInf (costs k L p M) := by
  simp only [pdeF, costs, Admissible, cost, and_assoc]

private lemma cost_bound (M : Mat n) (L d : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ N ∈ Metric.closedBall M d, ∀ q, costs k L q N ⊆ Icc (-C) C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall M d).prod
    (isCompact_closedBall (0 : Mat n) (Real.sqrt L))).exists_bound_of_continuousOn
    cost_continuous.continuousOn
  refine ⟨|C|, abs_nonneg _, ?_⟩
  rintro N hN q r ⟨a, ⟨hs, hpos, hker, -, hcap⟩, rfl⟩
  obtain ⟨B, hb, -, rfl⟩ := factor hs hpos hker hcap
  exact abs_le.mp ((hC (N, B) ⟨hN, hb⟩).trans (le_abs_self C))

private lemma costs_bdd : BddBelow (costs k L p M) := by
  obtain ⟨C, -, hC⟩ := cost_bound (k := k) M L 0
  exact bddBelow_Icc.mono (hC M (Metric.mem_closedBall_self le_rfl) p)

private lemma costs_mono (hL : 1 ≤ L) : costs k 1 p M ⊆ costs k L p M := by
  rintro r ⟨a, ⟨hs, hpos, hker, hw, hcap⟩, he⟩
  exact ⟨a, ⟨hs, hpos, hker, hw, fun x =>
    (hcap x).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg_vec x))⟩, he⟩

private lemma pdeF_mono (hL : 1 ≤ L) : pdeF n k L p M ≤ pdeF n k 1 p M := by
  rw [pdeF_eq, pdeF_eq]
  rcases (costs k L p M).eq_empty_or_nonempty with h | ⟨_, a, ha, -⟩
  · rw [h, subset_eq_empty (costs_mono hL) h]
  · obtain ⟨P, hP, -⟩ := compress ha
    exact csInf_le_csInf costs_bdd ⟨_, P, hP, rfl⟩ (costs_mono hL)

/-- Uniform control as both arguments move. For each factor either the kernel constraint fails
or the cost is strictly above -ε, so compactness gives a single neighborhood valid for all
the factors. -/
private lemma pdeF_near (hL : 1 ≤ L) (ht : ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ (M *ᵥ v) ≤ 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : Vec n × Mat n in 𝓝 (p, M),
      pdeF n k 1 x.1 x.2 ≤ pdeF n k L x.1 x.2 + ε := by
  intro ε hε
  have hu : ∀ᶠ x : Vec n × Mat n in 𝓝 (p, M), ∀ B ∈ Metric.closedBall (0 : Mat n) (Real.sqrt L),
      B *ᵥ x.1 = 0 → -ε ≤ cost x.2 (Bᵀ * B) := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun B _ => ?_
    by_cases h : B *ᵥ p = 0
    · exact (((cost_continuous.comp (continuous_fst.snd.prodMk continuous_snd)).tendsto
        ((p, M), B)).eventually_const_lt ((neg_neg_of_pos hε).trans_le
        (tangent_cost ht B h))).mono fun _ h _ => h.le
    · exact ((continuous_snd.matrix_mulVec continuous_fst.fst).continuousAt.eventually_ne h).mono
        fun _ h e => (h e).elim
  filter_upwards [hu] with ⟨q, N⟩ hu
  rw [pdeF_eq, pdeF_eq, ← sub_le_iff_le_add]
  rcases (costs k L q N).eq_empty_or_nonempty with h | h
  · simp [h, subset_eq_empty (costs_mono hL) h, hε.le]
  refine le_csInf h ?_
  rintro r ⟨a, ha, rfl⟩
  obtain ⟨P, hP, hle⟩ := compress ha
  have h₁ : sInf (costs k 1 q N) ≤ cost N P := csInf_le costs_bdd ⟨P, hP, rfl⟩
  obtain ⟨hs, -, hker, -, hcap⟩ := ha
  obtain ⟨hsP, hposP, hkerP, -⟩ := hP
  obtain ⟨B, hb, he, hB⟩ := factor (a := a - P) (p := q) (by rw [transpose_sub, hs, hsP])
    (fun v => by rw [sub_mulVec, dotProduct_sub]; exact sub_nonneg.mpr (hle v))
    (by rw [sub_mulVec, hker, hkerP, sub_zero])
    (fun v => by rw [sub_mulVec, dotProduct_sub]; exact (sub_le_self _ (hposP v)).trans (hcap v))
  have h₂ := hu B hb he
  unfold cost at *
  rw [← hB, Matrix.mul_sub, trace_sub] at h₂
  linarith

private def nearby (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) (d : ℝ) : Set ℝ :=
  {r | ∃ (q : Vec n) (N : Mat n), Nᵀ = N ∧
    (∀ i, |q i - p i| < d) ∧ (∀ i j, |N i j - M i j| < d) ∧ r = pdeF n k L q N}

private lemma center {d : ℝ} (hs : Mᵀ = M) (hd : 0 < d) :
    pdeF n k L p M ∈ nearby k L p M d :=
  ⟨p, M, hs, fun _ => by simpa using hd, fun _ _ => by simpa using hd, rfl⟩

private lemma nearby_bdd {d : ℝ} (hd : 0 < d) :
    BddBelow (nearby k L p M d) ∧ BddAbove (nearby k L p M d) := by
  obtain ⟨C, hc, hb⟩ := cost_bound (k := k) M L d
  refine bddBelow_bddAbove_iff_subset_Icc.mpr ⟨-C, C, ?_⟩
  rintro r ⟨q, N, -, -, hN, rfl⟩
  have ht := hb N (mem_closedBall_iff_norm.mpr
    ((Matrix.norm_le_iff hd.le).mpr fun i j => (hN i j).le)) q
  rw [pdeF_eq]
  exact ⟨Real.le_sInf (fun r hr => (ht hr).1) (neg_nonpos.mpr hc),
    (Real.sInf_le_sSup _ (bddBelow_Icc.mono ht) (bddAbove_Icc.mono ht)).trans
      (Real.sSup_le (fun r hr => (ht hr).2) hc)⟩

private lemma lower_mono (hL : 1 ≤ L) (hs : Mᵀ = M) :
    pdeFLower n k L p M ≤ pdeFLower n k 1 p M := by
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨d, hd, rfl⟩
  refine le_csSup_of_le ⟨pdeF n k 1 p M, ?_⟩ ⟨d, hd, rfl⟩ (le_csInf ⟨_, center hs hd⟩ ?_)
  · rintro r ⟨e, he, rfl⟩
    exact csInf_le (nearby_bdd he).1 (center hs he)
  · rintro s ⟨q, N, hN, hq, hNM, rfl⟩
    exact (csInf_le (nearby_bdd hd).1 ⟨q, N, hN, hq, hNM, rfl⟩).trans (pdeF_mono hL)

/-- Shrink the radius to enforce the pointwise comparison with error ε,
then let ε decrease to zero before taking the outer infimum. -/
private lemma upper_le {A B : ℝ} (hs : Mᵀ = M)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x : Vec n × Mat n in 𝓝 (p, M),
      pdeF n k A x.1 x.2 ≤ pdeF n k B x.1 x.2 + ε) :
    pdeFUpper n k A p M ≤ pdeFUpper n k B p M := by
  refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨d, hd, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
  have hm := lt_min hd hδ
  refine csInf_le_of_le ⟨pdeF n k A p M, ?_⟩ ⟨_, hm, rfl⟩ (csSup_le ⟨_, center hs hm⟩ ?_)
  · rintro r ⟨e, he, rfl⟩
    exact le_csSup (nearby_bdd he).2 (center hs he)
  · rintro s ⟨q, N, hN, hq, hNM, rfl⟩
    simp only [lt_min_iff] at hq hNM
    refine (@hu (q, N) ?_).trans (add_le_add_left (le_csSup (nearby_bdd hd).2
      ⟨q, N, hN, fun i => (hq i).1, fun i j => (hNM i j).1, rfl⟩) _)
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_eq_norm_sub, Matrix.norm_lt_iff hδ]
    exact ⟨fun i => (hq i).2, fun i j => (hNM i j).2⟩

end CapTransfer

open CapTransfer

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H4 := by
  intro n k _ _ _ L hL p M hs
  exact ⟨lower_mono hL hs, fun ht => le_antisymm
    (upper_le hs fun _ hε => .of_forall fun _ => (pdeF_mono hL).trans (le_add_of_nonneg_right hε.le))
    (upper_le hs (pdeF_near hL ht))⟩

end
