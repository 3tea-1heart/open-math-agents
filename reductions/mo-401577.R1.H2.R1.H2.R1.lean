import OMAReductions.R_mo_401577_R1_H2_R1

-- Reduction mo-401577.R1.H2.R1.H2.R1 of step mo-401577.R1.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_mo_401577_R1_H2_R1_H2_R1

open OMA.S_mo_401577 Finset
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

/-- Flat critical points of infinite order. -/
def H1 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ), IsSmoothDomain Ω → (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
    1 < p → p < (n : ℝ) → IsPHarmonicOn Ω p u →
    dimH {x ∈ criticalSet Ω u | ∀ k : ℕ, ∀ᶠ y in 𝓝 x, ‖gradient u y‖ ≤ ‖y-x‖^k} ≤
      ENNReal.ofReal ((n:ℝ)-2)

/-- Nonflat critical points with no nonzero continuous gradient profile
under any choice of positive normalizations at all sufficiently small scales. -/
def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ), IsSmoothDomain Ω → (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
    1 < p → p < (n : ℝ) → IsPHarmonicOn Ω p u →
    dimH {x ∈ criticalSet Ω u |
      (∃ k : ℕ, ∃ᶠ y in 𝓝 x, ‖y-x‖^k < ‖gradient u y‖) ∧
      ¬ ∃ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), Continuous F ∧ (∃ z, F z ≠ 0) ∧
        ∃ a : ℝ → ℝ, (∀ r > 0, 0 < a r) ∧
          TendstoLocallyUniformly (fun r z => a r • gradient u (x + r • z)) F (𝓝[>] (0:ℝ))} ≤
      ENNReal.ofReal ((n:ℝ)-2)

theorem cone155 {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (hn : 2 ≤ n)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)))
    (δ R : ℝ) (hd : 0 < δ) (hr : 0 < R)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y < R → δ * ‖y-x‖ ≤ ‖P (y-x)‖) :
    dimH S ≤ ENNReal.ofReal ((n:ℝ)-2) := by
  by_contra! hdim
  obtain ⟨x, _, hlocal⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hdim
  let T := S ∩ Metric.ball x (R/2)
  have ht : T ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)))
  let f : T → EuclideanSpace ℝ (Fin (n-2)) := fun a => P a
  have anti : AntilipschitzWith (⟨δ⁻¹, by positivity⟩ : ℝ≥0) f := by
    refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
    change dist a.val b.val ≤ δ⁻¹ * dist (P a.val) (P b.val)
    by_cases ne : b.val = a.val
    · simp [ne]
    have close : dist b.val a.val < R := by
      have h1 := Metric.mem_ball.mp b.property.2
      have h2 := Metric.mem_ball.mp a.property.2
      linarith [dist_triangle_right b.val a.val x]
    rw [le_inv_mul_iff₀ hd, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h b.val b.property.1 a.val a.property.1 ne close
  have dim : dimH T = dimH (Set.univ : Set T) := by
    simpa only [Set.image_univ, Subtype.range_val] using
      (isometry_subtype_coe (s := T)).dimH_image Set.univ
  apply (hlocal T ht).not_ge
  calc
    dimH T = dimH (Set.univ : Set T) := dim
    _ ≤ dimH (f '' Set.univ) := anti.le_dimH_image _
    _ ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin (n-2)))) :=
      dimH_mono (Set.subset_univ _)
    _ = _ := by
      rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin,
        ← Nat.cast_two (R := ℝ), ← Nat.cast_sub hn, ENNReal.ofReal_natCast]

/-- Uniform test for possible translation and rescaling of a profile. -/
theorem sep155 {n : ℕ} (F : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)))
    (free : ∀ v, ‖v‖ = 1 → P v = 0 → ∀ s ∈ Icc (0:ℝ) 1, ∃ z, F (z+v) ≠ s • F z) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ v, ‖v‖ = 1 → ‖P v‖ < δ → ∀ s ∈ Icc (0:ℝ) 1,
        ∃ z, ‖z‖ ≤ R ∧ δ < dist (F (z+v)) (s • F z) := by
  let K := sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (0:ℝ) 1
  let Q (A : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ ∀ w ∈ A, ‖P w.1‖ < δ →
      ∃ z, ‖z‖ ≤ R ∧ δ < dist (F (z+w.1)) (w.2 • F z)
  have comp : IsCompact K := (isCompact_sphere _ _).prod isCompact_Icc
  have work : Q K := by
    refine comp.induction_on (p := Q) ⟨1,1,by norm_num,by norm_num,by simp⟩ ?_ ?_ ?_
    · rintro A B sub ⟨d,r,hd,hr,h⟩
      exact ⟨d,r,hd,hr,fun w hw => h w (sub hw)⟩
    · rintro A B ⟨d,r,hd,hr,h⟩ ⟨e,q,he,hq,k⟩
      refine ⟨min d e,max r q,lt_min hd he,lt_max_of_lt_left hr,?_⟩
      rintro w (ha|hb) lt
      · obtain ⟨z,hz,dz⟩ := h w ha (lt_min_iff.mp lt).1
        exact ⟨z,hz.trans (le_max_left _ _),lt_of_le_of_lt (min_le_left _ _) dz⟩
      · obtain ⟨z,hz,dz⟩ := k w hb (lt_min_iff.mp lt).2
        exact ⟨z,hz.trans (le_max_right _ _),lt_of_le_of_lt (min_le_right _ _) dz⟩
    · intro w hw
      by_cases zero : P w.1 = 0
      · obtain ⟨z,dz⟩ := free w.1 (by simpa [mem_sphere] using hw.1) zero w.2 hw.2
        let g (t : EuclideanSpace ℝ (Fin n) × ℝ) := dist (F (z+t.1)) (t.2 • F z)
        have h : 0 < g w := dist_pos.mpr dz
        have cg : Continuous g := by unfold g; fun_prop
        refine ⟨{t | g w / 2 < g t},
          mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const cg).mem_nhds (half_lt_self h)),
          g w / 2,‖z‖+1,half_pos h,by positivity,?_⟩
        exact fun t ht _ => ⟨z,by linarith,ht⟩
      · let d := ‖P w.1‖
        have hd : 0 < d := norm_pos_iff.mpr zero
        refine ⟨{t | d/2 < ‖P t.1‖},mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const (P.continuous.comp continuous_fst).norm).mem_nhds
            (half_lt_self hd)),d/2,1,half_pos hd,by norm_num,?_⟩
        exact fun t ht lt => False.elim (lt_asymm lt ht)
  obtain ⟨d,r,hd,hr,h⟩ := work
  exact ⟨d,r,hd,hr,fun v hv hP s hs => h (v,s) ⟨by simpa [mem_sphere] using hv,hs⟩ hP⟩

theorem pair155 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)))
    (δ R : ℝ) (_hd : 0 < δ)
    (test : ∀ v, ‖v‖ = 1 → ‖P v‖ < δ → ∀ s ∈ Icc (0:ℝ) 1,
      ∃ z, ‖z‖ ≤ R ∧ δ < dist (F (z+v)) (s • F z))
    (x y : EuclideanSpace ℝ (Fin n)) (ne : x ≠ y) (r : ℝ) (hr : ‖y-x‖ = r)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ab : a ≤ b)
    (hx : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R+1),
      dist (F z) (a • f (x + r • z)) < δ/2)
    (hy : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R+1),
      dist (F z) (b • f (y + r • z)) < δ/2) :
    δ * ‖y-x‖ ≤ ‖P (y-x)‖ := by
  let v := r⁻¹ • (y-x)
  have rp : 0 < r := hr ▸ norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  have unit : ‖v‖ = 1 := by
    rw [show v = r⁻¹ • (y-x) from rfl, norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      hr,inv_mul_cancel₀ rp.ne']
  have rv : r • v = y-x := smul_inv_smul₀ rp.ne' _
  by_contra! h
  have sm : ‖P v‖ < δ := by
    dsimp only [v]
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      inv_mul_lt_iff₀ rp, mul_comm,← hr]
    exact h
  have s : a/b ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos ha hb).le, (div_le_one hb).mpr ab⟩
  obtain ⟨z,hz,dz⟩ := test v unit sm _ s
  have add : x + r • (z+v) = y + r • z := by rw [smul_add,rv];abel
  have za := hx (z+v) (by
    simp only [mem_closedBall,dist_zero_right]
    exact (norm_add_le z v).trans (add_le_add hz unit.le))
  rw [add] at za
  have zb := hy z (by simp only [mem_closedBall,dist_zero_right];linarith)
  have sc := dist_smul₀ (a/b) (F z) (b • f (y + r • z))
  rw [smul_smul,div_mul_cancel₀ _ hb.ne', Real.norm_eq_abs, abs_of_nonneg s.1] at sc
  have small : dist ((a/b) • F z) (a • f (y + r • z)) < δ/2 := by
    rw [sc]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg s.2) zb
  have tri := dist_triangle_right (F (z+v)) ((a/b) • F z) (a • f (y + r • z))
  linarith

theorem region155 {n : ℕ} (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)))
    (δ R : ℝ) (hd : 0 < δ)
    (test : ∀ v, ‖v‖ = 1 → ‖P v‖ < δ → ∀ s ∈ Icc (0:ℝ) 1,
      ∃ z, ‖z‖ ≤ R ∧ δ < dist (F (z+v)) (s • F z)) :
    dimH {x | ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ a : ℝ, 0 < a ∧
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R+1),
        dist (F z) (a • f (x + r • z)) < δ/2} ≤ ENNReal.ofReal ((n:ℝ)-2) := by
  let S (i : ℕ) := {x | ∀ r ∈ Ioo (0:ℝ) (1/(i+1:ℝ)), ∃ a : ℝ, 0 < a ∧
    ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R+1),
      dist (F z) (a • f (x + r • z)) < δ/2}
  apply le_trans (dimH_mono (t := ⋃ i, S i) ?_)
  · rw [dimH_iUnion]
    refine iSup_le fun i => cone155 _ hn P δ (1/(i+1:ℝ)) hd (by positivity) ?_
    intro x hx y hy ne near
    let r := dist x y
    have hr : r ∈ Ioo (0:ℝ) (1/(i+1:ℝ)) := ⟨dist_pos.mpr ne,near⟩
    obtain ⟨a,ha,xa⟩ := hx r hr
    obtain ⟨b,hb,yb⟩ := hy r hr
    rcases le_total a b with h|h
    · exact pair155 f F P δ R hd test x y ne r (dist_eq_norm_sub' x y).symm a b ha hb h xa yb
    · have h' := pair155 f F P δ R hd test y x ne.symm r (dist_eq_norm_sub x y).symm b a hb ha h yb xa
      rw [← neg_sub x y,map_neg,norm_neg,norm_neg]
      exact h'
  · intro x hx
    obtain ⟨r,hr,incl⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hx
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt hr
    exact mem_iUnion.mpr ⟨i, fun s hs => incl ⟨hs.1,hs.2.trans hi⟩⟩

open TopologicalSpace in
theorem area155 {n : ℕ} (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (models : ∀ x ∈ S, ∃ F : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)),
      (∃ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)),
        ∀ v, ‖v‖ = 1 → P v = 0 → ∀ s ∈ Icc (0:ℝ) 1, ∃ z, F (z+v) ≠ s • F z) ∧
      ∃ a : ℝ → ℝ, (∀ r > 0, 0 < a r) ∧
        TendstoLocallyUniformly (fun r z => a r • f (x + r • z)) F (𝓝[>] (0:ℝ))) :
    dimH S ≤ ENNReal.ofReal ((n:ℝ)-2) := by
  let A := {F : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) |
    ∃ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)),
      ∀ v, ‖v‖ = 1 → P v = 0 → ∀ s ∈ Icc (0:ℝ) 1, ∃ z, F (z+v) ≠ s • F z}
  let B (U : Set C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) :=
    {x | ∃ G ∈ U, ∃ a : ℝ → ℝ, (∀ r > 0, 0 < a r) ∧
      TendstoLocallyUniformly (fun r z => a r • f (x + r • z)) G (𝓝[>] (0:ℝ))}
  have localDim : ∀ F ∈ A, ∃ U ∈ 𝓝[A] F, dimH (B U) ≤ ENNReal.ofReal ((n:ℝ)-2) := by
    rintro F ⟨P,free⟩
    obtain ⟨d,r,hd,_,test⟩ := sep155 F P free
    let K := closedBall (0 : EuclideanSpace ℝ (Fin n)) (r+1)
    have hc : IsCompact K := isCompact_closedBall _ _
    let U := {G : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) |
      ∀ z ∈ K, dist (F z) (G z) < d/4}
    have hU : U ∈ 𝓝 F := by
      have tend : Tendsto id (𝓝 F) (𝓝 F) := tendsto_id
      have conv := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tend K hc
      exact Metric.tendstoUniformlyOn_iff.mp conv (d/4) (by positivity)
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,
      (dimH_mono ?_).trans (region155 hn f F P d r hd test)⟩
    rintro x ⟨G,hG,a,ha,lim⟩
    have conv := tendstoLocallyUniformly_iff_forall_isCompact.mp lim K hc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv (d/4) (by positivity),
      self_mem_nhdsWithin] with t ht pt
    refine ⟨a t,ha t pt,fun z hz => ?_⟩
    exact (dist_triangle _ (G z) _).trans_lt
      (by have a1 := hG z hz;have b1 := ht z hz;linarith)
  choose! U hU hdim using localDim
  obtain ⟨T,sub,ct,cov⟩ := countable_cover_nhdsWithin hU
  refine (dimH_mono (t := ⋃ F ∈ T, B (U F)) ?_).trans ?_
  · intro x hx
    obtain ⟨F,hF,h⟩ := models x hx
    obtain ⟨G,g,fg⟩ := mem_iUnion₂.mp (cov (show F ∈ A from hF))
    exact mem_iUnion₂.mpr ⟨G,g,F,fg,h⟩
  · rw [dimH_bUnion ct]
    exact iSup₂_le fun F h => hdim F (sub h)

lemma formula155 {n : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    pFlux p v = ‖v‖ ^ (p - 2) • v := by
  by_cases hv : v = 0 <;> simp [pFlux, hv]

lemma fluxNorm155 {n : ℕ} {p : ℝ} (hp : 1 < p) (v : EuclideanSpace ℝ (Fin n)) :
    ‖pFlux p v‖ = ‖v‖ ^ (p - 1) := by
  rw [formula155, norm_smul, Real.norm_rpow_of_nonneg (norm_nonneg _), norm_norm,
      ← Real.rpow_add_one' (norm_nonneg _) (by linarith)]
  ring_nf

lemma fluxContinuous155 {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (pFlux (n := n) p) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst v
    rw [ContinuousAt, show pFlux p (0 : EuclideanSpace ℝ (Fin n)) = 0 by simp [pFlux],
        tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [fluxNorm155 hp]
    have h : Continuous (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ (p - 1)) :=
      continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using h.tendsto 0
  · rw [show pFlux (n := n) p = (fun z => ‖z‖ ^ (p - 2) • z) from funext (formula155 p)]
    exact (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hv))).smul continuousAt_id

lemma fluxScale155 {n : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    pFlux p (s • v) = (s ^ (p-2) * s) • pFlux p v := by
  rw [formula155, formula155, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    Real.mul_rpow hs.le (norm_nonneg _), smul_smul, smul_smul, mul_right_comm]

lemma smallSupport155 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (ho : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hk : IsCompact K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ K, x + r • z ∈ Ω := by
  let g := fun t : ℝ × EuclideanSpace ℝ (Fin n) => x + t.1 • t.2
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ g ⁻¹' Ω := by
    rintro ⟨r,z⟩ ⟨hr,_⟩
    have e : r = 0 := hr
    simpa [g,e] using hx
  obtain ⟨u,v,ou,_,zu,kv,uv⟩ :=
    generalized_tube_lemma isCompact_singleton hk (ho.preimage (show Continuous g by
      unfold g; fun_prop)) sub
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ u :=
    mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (zu (mem_singleton _)))
  exact near.mono fun r hr z hz => uv (show (r,z) ∈ u ×ˢ v from ⟨hr,kv hz⟩)

lemma testGradient155 {n : ℕ} (x z v : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ENat)) φ) :
    inner ℝ v (gradient (fun y => φ (r⁻¹ • (y - x))) (x + r • z)) =
      r⁻¹ * inner ℝ v (gradient φ z) := by
  let g := fun y => r⁻¹ • (y - x)
  have hg : HasFDerivAt g (r⁻¹ • ContinuousLinearMap.id ℝ _) (x + r • z) :=
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x + r • z) x).const_smul r⁻¹
  have comp := ((hφ.differentiable (by simp) _).hasFDerivAt.comp (x + r • z) hg).fderiv
  rw [real_inner_comm, inner_gradient_left, real_inner_comm, inner_gradient_left]
  change fderiv ℝ (φ ∘ g) _ v = _
  rw [comp, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  simp [g, inv_smul_smul₀ hr.ne']

lemma gradientOff155 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∉ tsupport φ) :
    gradient φ z = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hz, map_zero]

lemma weakScale155 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPHarmonicOn Ω p u)
    (x : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ENat)) φ)
    (hk : HasCompactSupport φ) (inside : ∀ z ∈ tsupport φ, x + r • z ∈ Ω) :
    (∫ z, inner ℝ (pFlux p (s • gradient u (x + r • z))) (gradient φ z)) = 0 := by
  let ψ := fun y => φ (r⁻¹ • (y - x))
  have hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ := by
    unfold ψ
    fun_prop
  have cmp : IsCompact ((fun z => x + r • z) '' tsupport φ) :=
    (show IsCompact (tsupport φ) from hk).image (by fun_prop)
  have incl : tsupport ψ ⊆ (fun z => x + r • z) '' tsupport φ := by
    apply closure_minimal _ cmp.isClosed
    intro y hy
    refine ⟨r⁻¹ • (y-x), subset_closure hy, ?_⟩
    simp [smul_inv_smul₀ hr.ne']
  have cψ : HasCompactSupport ψ := cmp.of_isClosed_subset (isClosed_tsupport _) incl
  have sub : tsupport ψ ⊆ Ω := incl.trans (image_subset_iff.mpr inside)
  let f := fun y => inner ℝ (pFlux p (gradient u y)) (gradient ψ y)
  have zero : (∫ y, f y) = 0 := by
    have weak : (∫ y in Ω, f y) = 0 := (hu.2.2.2 ψ hψ cψ sub).2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
    · exact weak
    · intro y hy
      simp only [f, gradientOff155 ψ y (fun h => hy (sub h)), inner_zero_right]
  have changeVar : (∫ z, f (x + r • z)) = 0 := by
    rw [Measure.integral_comp_smul volume (fun z => f (x+z)) r,
      integral_add_left_eq_self f x, zero, smul_zero]
  let C := (s ^ (p-2) * s) * r
  calc
    _ = ∫ z, C * f (x + r • z) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      dsimp only [f,ψ,C]
      rw [fluxScale155 p _ hs, real_inner_smul_left, testGradient155 x z _ hr φ hφ]
      field_simp
    _ = 0 := by rw [integral_const_mul, changeVar, mul_zero]

theorem weak155 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (ho : IsOpen Ω) (hp : 1 < p)
    (hu : IsPHarmonicOn Ω p u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hc : Continuous F)
    (a : ℝ → ℝ) (ha : ∀ r > 0, 0 < a r)
    (lim : TendstoLocallyUniformly (fun r z => a r • gradient u (x + r • z)) F (𝓝[>] (0:ℝ)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ENat)) φ) (hs : HasCompactSupport φ) :
    (∫ z, inner ℝ (pFlux p (F z)) (gradient φ z)) = 0 := by
  let K := tsupport φ
  have hk : IsCompact K := hs
  have km : MeasurableSet K := hk.measurableSet
  let G := fun r : ℝ => fun z => a r • gradient u (x + r • z)
  have incl : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ K, x + r • z ∈ Ω :=
    smallSupport155 ho hx hk
  have gφ : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have gu : ContinuousOn (gradient u) Ω :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hu.1.continuousOn_fderiv_of_isOpen ho le_rfl)
  let f := fun (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z =>
    inner ℝ (pFlux p (V z)) (gradient φ z)
  have same (V) : (∫ z in K, f V z) = ∫ z, f V z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    simp only [f, gradientOff155 φ z hz, inner_zero_right]
  have zero : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ z in K, f (G r) z) = 0 := by
    filter_upwards [incl, self_mem_nhdsWithin] with r inside hr
    rw [same]
    exact weakScale155 hu x hr (ha r hr) φ hφ hs inside
  let B := fun z => (‖F z‖ + 1) ^ (p - 1) * ‖gradient φ z‖
  have ib : IntegrableOn B K := by
    have cont : Continuous B :=
      ((hc.norm.add continuous_const).rpow_const (fun _ => Or.inr (by linarith))).mul gφ.norm
    exact cont.continuousOn.integrableOn_compact hk
  have unif : TendstoUniformlyOn G F (𝓝[>] 0) K :=
    tendstoLocallyUniformly_iff_forall_isCompact.mp lim K hk
  have pass : Tendsto (fun r : ℝ => ∫ z in K, f (G r) z) (𝓝[>] 0)
      (𝓝 (∫ z in K, f F z)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ ib ?_
    · filter_upwards [incl] with r inside
      have cont : ContinuousOn (G r) K :=
        (gu.comp (show ContinuousOn (fun z => x + r • z) K by
          fun_prop) inside).const_smul (a r)
      have cf : ContinuousOn (f (G r)) K :=
        ((fluxContinuous155 hp).comp_continuousOn cont).inner gφ.continuousOn
      exact cf.aestronglyMeasurable km
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 one_pos] with r close
      filter_upwards [ae_restrict_mem km] with z hz
      have hdist : dist (G r z) (F z) ≤ 1 := by rw [dist_comm]; exact (close z hz).le
      refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
      rw [fluxNorm155 hp]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (norm_le_norm_add_const_of_dist_le hdist)
          (by linarith)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem km] with z hz
      exact (((fluxContinuous155 hp).tendsto _).comp (unif.tendsto_at hz)).inner
        tendsto_const_nhds
  rw [← same F]
  exact tendsto_nhds_unique pass (tendsto_const_nhds.congr' (zero.mono fun _ h => h.symm))

open scoped Convolution in
theorem flow155 {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : Continuous g)
    (eq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ENat)) φ →
      HasCompactSupport φ → (∫ z, g z * (fderiv ℝ φ z e)) = 0) :
    ∀ (t : ℝ) z, g (z + t • e) = g z := by
  intro t
  have ht : Continuous (fun z => g (z + t • e)) := hg.comp (continuous_add_const _)
  suffices heq : (fun z => g (z + t • e)) = g from congrFun heq
  apply (ht.ae_eq_iff_eq volume hg).mp
  apply ae_eq_of_integral_contDiff_smul_eq ht.locallyIntegrable hg.locallyIntegrable
  intro φ hφ compact
  let G (z : EuclideanSpace ℝ (Fin n)) := g (-z)
  have loc : LocallyIntegrable G volume := (hg.comp continuous_neg).locallyIntegrable
  have c1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  let L := ContinuousLinearMap.mul ℝ ℝ
  let H (s : ℝ) := (G ⋆[L, volume] φ) (s • e)
  have der (s : ℝ) : HasDerivAt H 0 s := by
    have line : HasDerivAt (fun r : ℝ => r • e) e s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const e
    have chain := (compact.hasFDerivAt_convolution_right L loc c1 (s • e)).comp_hasDerivAt s line
    rw [convolution_precompR_apply L loc (compact.fderiv ℝ) (c1.continuous_fderiv one_ne_zero)] at chain
    have zero : (G ⋆[L, volume] (fun a => fderiv ℝ φ a e)) (s • e) = 0 := by
      have test := eq (fun z => φ (s • e + z)) (hφ.comp (contDiff_const.add contDiff_id))
        (compact.comp_homeomorph (Homeomorph.addLeft (s • e)))
      unfold L
      rw [convolution_mul, ← integral_neg_eq_self]
      simpa only [G, neg_neg, sub_neg_eq_add, fderiv_comp_add_left] using test
    rw [zero] at chain
    exact chain
  have same := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) (-t) 0
  unfold H L at same
  rw [convolution_mul_swap, convolution_mul_swap] at same
  simpa only [G, neg_smul, neg_sub, sub_neg_eq_add, zero_smul, sub_zero, smul_eq_mul,
    mul_comm (φ _)] using same


-- Apply Rolle's theorem to a signed sum of the four side potentials.
-- At the limit the two parallel z-derivatives cancel, and the difference
-- of the v-derivatives is constant along the parameter interval.
theorem rect155 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (ho : IsOpen Ω)
    (hu : IsPHarmonicOn Ω p u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ)
    (lim : TendstoLocallyUniformly (fun r z => a r • gradient u (x + r • z)) F (𝓝[>] (0:ℝ)))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (inv : ∀ v, L v = 0 → ∀ z, F (z+v) = F z) (zero : F 0 = 0) :
    ∀ z v, L v = 0 → inner ℝ (F z) v = 0 := by
  intro z v hv
  let G := fun (y w : EuclideanSpace ℝ (Fin n)) (r t : ℝ) =>
    a r * u (x + r • (y + t • w))
  let H := fun (y w : EuclideanSpace ℝ (Fin n)) (r t : ℝ) =>
    inner ℝ (a r • gradient u (x + r • (y + t • w))) w
  have side (y w : EuclideanSpace ℝ (Fin n)) :
      ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
        HasDerivAt (G y w r) (r * H y w r t) t := by
    have inside : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
        x + r • (y + t • w) ∈ Ω := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t _
      have ct : Continuous (fun q : ℝ × ℝ => x + q.1 • (y + q.2 • w)) := by fun_prop
      exact (ct.tendsto (0,t)).eventually (ho.eventually_mem (by simpa using hx))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds inside] with r hr
    intro t ht
    have hu' := ((hu.1.contDiffAt (ho.mem_nhds (hr t ht))).differentiableAt one_ne_zero).hasFDerivAt
    have hw : HasDerivAt (fun s : ℝ => x + r • (y + s • w)) (r • w) t := by
      simpa only [one_smul, Pi.smul_apply] using
        ((((hasDerivAt_id' t).smul_const w).const_add y).const_smul r).const_add x
    have hd := (hu'.comp_hasDerivAt t hw).const_mul (a r)
    simpa only [G, H, Function.comp_def, map_smul, smul_eq_mul, real_inner_smul_left,
      inner_gradient_left, mul_left_comm, mul_assoc, mul_comm] using hd
  let Q := fun r t => (H z v r t - H 0 v r t) - (H v z r t - H 0 z r t)
  have van : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∃ t ∈ Set.Icc (0:ℝ) 1, Q r t = 0 := by
    filter_upwards [side z v, side 0 v, side v z, side 0 z, self_mem_nhdsWithin]
      with r h1 h2 h3 h4 hr
    let W := fun t => (G z v r t - G 0 v r t) - (G v z r t - G 0 z r t)
    have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        HasDerivAt W (r * Q r t) t := by
      simp only [Q, mul_sub]
      exact ((h1 t ht).sub (h2 t ht)).sub ((h3 t ht).sub (h4 t ht))
    have cont : ContinuousOn W (Set.Icc (0:ℝ) 1) :=
      fun t ht => (der t ht).continuousAt.continuousWithinAt
    have ends : W 0 = W 1 := by
      simp only [W, G, zero_smul, one_smul, add_zero, zero_add, add_comm v z]
      ring
    obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_zero (f' := fun t => r * Q r t)
      zero_lt_one cont ends (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
    exact ⟨t, Set.Ioo_subset_Icc_self ht, (mul_eq_zero.mp eq).resolve_left
      (ne_of_gt (show 0 < r from hr))⟩
  have line (y w : EuclideanSpace ℝ (Fin n)) :
      TendstoLocallyUniformly (H y w) (fun t : ℝ => inner ℝ (F (y + t • w)) w)
        (𝓝[>] (0:ℝ)) :=
    (innerSLFlip ℝ w).uniformContinuous.comp_tendstoLocallyUniformly
      (lim.comp (fun t : ℝ => y + t • w) (by fun_prop))
  have conv : TendstoLocallyUniformly Q (fun _ => inner ℝ (F z) v) (𝓝[>] (0:ℝ)) := by
    refine (((line z v).sub (line 0 v)).sub ((line v z).sub (line 0 z))).congr_right ?_
    intro t
    have ht : L (t • v) = 0 := by rw [map_smul, hv, smul_zero]
    have ft : F (t • v) = 0 := by simpa only [zero_add, zero] using inv (t • v) ht 0
    simp only [Pi.sub_apply, inv (t • v) ht z, ft, add_comm v (t • z),
      inv v hv, inner_zero_left, zero_add, sub_self, sub_zero]
  have unif : TendstoUniformlyOn Q (fun _ => inner ℝ (F z) v) (𝓝[>] (0:ℝ)) (Set.Icc 0 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      conv.tendstoLocallyUniformlyOn
  by_contra hn
  have near := Metric.tendstoUniformlyOn_iff.mp unif _ (abs_pos.mpr hn)
  obtain ⟨r, hr, t, ht, eq⟩ := (near.and van).exists
  have contra := hr t ht
  rw [eq, Real.dist_eq, sub_zero] at contra
  exact lt_irrefl _ contra

theorem noLine155 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (ho : IsOpen Ω) (hp : 1 < p)
    (hu : IsPHarmonicOn Ω p u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hc : Continuous F)
    (a : ℝ → ℝ) (ha : ∀ r > 0, 0 < a r)
    (lim : TendstoLocallyUniformly (fun r z => a r • gradient u (x + r • z)) F (𝓝[>] (0:ℝ)))
    (zero : F 0 = 0) (nz : ∃ z, F z ≠ 0) :
    ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∃ v z, L v = 0 ∧ F (z+v) ≠ F z := by
  intro L
  by_contra! h
  have inv (v) (hv : L v = 0) (z) : F (z+v) = F z := h v z hv
  have ortho := rect155 ho hu hx F a lim L inv zero
  obtain ⟨z,hz⟩ := nz
  let e := F z
  have he : L e ≠ 0 := by
    intro he
    exact hz (inner_self_eq_zero.mp (ortho z e he))
  let G := fun w => pFlux p (F w)
  let g := fun w => L (G w) / L e
  have hg : Continuous g := (L.continuous.comp ((fluxContinuous155 hp).comp hc)).div_const _
  have ge (w) : G w = g w • e := by
    let d := G w - g w • e
    have ker : L d = 0 := by
      dsimp only [d,g]
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]
    have first : inner ℝ (G w) d = 0 := by
      rw [show G w = _ from formula155 p (F w),real_inner_smul_left,ortho w d ker,mul_zero]
    have sq : inner ℝ d d = 0 := by
      change inner ℝ (G w - g w • e) d = 0
      rw [inner_sub_left,first,real_inner_smul_left,show inner ℝ e d = 0 from ortho z d ker]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp sq)
  have trans : ∀ (t : ℝ) w, g (w + t • e) = g w := by
    apply flow155 e g hg
    intro φ hφ hs
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_))
      (weak155 ho hp hu hx F hc a ha lim φ hφ hs)
    change g w * fderiv ℝ φ w e = inner ℝ (G w) (gradient φ w)
    rw [ge w,real_inner_smul_left,real_inner_comm,inner_gradient_left]
  let t := L z / L e
  have le : L (z - t • e) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,show t * L e = L z from div_mul_cancel₀ _ he,sub_self]
  have eq := inv _ le (t • e)
  rw [add_sub_cancel] at eq
  have gone : G z = 0 := by
    have z0 : g 0 = 0 := by simp [g,G,zero,pFlux]
    change pFlux p (F z) = 0
    rw [eq]
    change G (t • e) = _
    rw [ge,← zero_add (t • e),trans,z0,zero_smul]
  have big : 0 < ‖G z‖ := by
    rw [show G z = pFlux p (F z) from rfl,fluxNorm155 hp]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
  simp [gone] at big

theorem periodPlane155 {n : ℕ} (hn : 2 ≤ n)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∃ v z, L v = 0 ∧ F (z+v) ≠ F z)
    (scale : ∀ v, (∀ z, F (z+v) = F z) → ∀ (r : ℝ) z, F (z + r • v) = F z) :
    ∃ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)),
      ∀ v, ‖v‖ = 1 → P v = 0 → ∃ z, F (z+v) ≠ F z := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {v | ∀ z, F (z+v) = F z}
      zero_mem' := fun z => by rw [add_zero]
      add_mem' := fun {v w} hv hw z => by rw [← add_assoc, hw, hv]
      smul_mem' := fun r v hv => scale v hv r }
  have codim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n) ⧸ V) := by
    by_contra! low
    have le : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) ⧸ V) ≤ Module.finrank ℝ ℝ := by
      rw [Module.finrank_self]
      omega
    obtain ⟨L, inj⟩ := finrank_le_iff_exists_linearMap.mp le
    obtain ⟨v,z,zero,ne⟩ := h (L.comp V.mkQ).toContinuousLinearMap
    change L (V.mkQ v) = 0 at zero
    have mem : v ∈ V := (Submodule.Quotient.mk_eq_zero V).mp (inj (zero.trans (map_zero L).symm))
    exact ne (mem z)
  have size : Module.finrank ℝ V ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n-2))) := by
    have eq := V.finrank_quotient_add_finrank
    rw [finrank_euclideanSpace_fin] at eq ⊢
    omega
  obtain ⟨Q, inj⟩ := finrank_le_iff_exists_linearMap.mp size
  obtain ⟨P, extend⟩ := Q.exists_extend
  refine ⟨P.toContinuousLinearMap, ?_⟩
  intro v unit zero
  by_contra! period
  have mem : v ∈ V := period
  have qzero : Q ⟨v,mem⟩ = 0 := by
    rw [← extend]
    exact zero
  have vz : v = 0 := congrArg Subtype.val (inj (qzero.trans (map_zero Q).symm))
  rw [vz, norm_zero] at unit
  exact zero_ne_one unit


theorem point155 {n : ℕ} (f F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ)
    (lim : TendstoLocallyUniformly (fun r z => a r • f (x + r • z)) F (𝓝[>] (0:ℝ)))
    (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun r => a r • f (x + r • z)) (𝓝[>] (0:ℝ)) (𝓝 (F z)) :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp lim {z} isCompact_singleton).tendsto_at
    (mem_singleton _)

theorem zoom155 {n : ℕ} (f F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ) (ha : ∀ r > 0, 0 < a r)
    (lim : TendstoLocallyUniformly (fun r z => a r • f (x + r • z)) F (𝓝[>] (0:ℝ)))
    (nz : ∃ z, F z ≠ 0) (t : ℝ) (ht : 0 < t) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ z, F (t • z) = b • F z := by
  obtain ⟨u,hu⟩ := nz
  have pos : 0 < ‖F u‖ := norm_pos_iff.mpr hu
  let G (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) := a r • f (x + r • z)
  have st : Tendsto (fun r => r*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul, id_eq] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const t
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hr ht
  have b (z) : Tendsto (fun r => G (r*t) z) (𝓝[>] (0:ℝ)) (𝓝 (F z)) :=
    (point155 f F x a lim z).comp st
  have eq (z) : ‖F u‖ • F (t • z) = ‖F (t • u)‖ • F z := by
    refine tendsto_nhds_unique ((b u).norm.smul (point155 f F x a lim (t • z)))
      (((point155 f F x a lim (t • u)).norm.smul (b z)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    change ‖G r (t • u)‖ • G (r*t) z = ‖G (r*t) u‖ • G r (t • z)
    simp only [G,norm_smul,Real.norm_eq_abs,abs_of_pos (ha r hr),
      abs_of_pos (ha _ (mul_pos hr ht)),smul_smul]
    ring_nf
  let c := ‖F (t • u)‖ / ‖F u‖
  have scale (z) : F (t • z) = c • F z := by
    apply (smul_right_inj pos.ne').mp
    rw [eq, smul_smul, show ‖F u‖ * c = ‖F (t • u)‖ from mul_div_cancel₀ _ pos.ne']
  refine ⟨c,?_,scale⟩
  intro hc
  have bad := scale (t⁻¹ • u)
  rw [smul_inv_smul₀ ht.ne',hc,zero_smul] at bad
  exact hu bad

theorem unique155 {n : ℕ} (hn : 2 ≤ n)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : Continuous F) (nz : ∃ z, F z ≠ 0)
    (zoom : ∀ t : ℝ, 0 < t → ∃ b : ℝ, b ≠ 0 ∧ ∀ z, F (t • z) = b • F z)
    (line : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∃ v z, L v = 0 ∧ F (z+v) ≠ F z) :
    ∃ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n-2)),
      ∀ v, ‖v‖ = 1 → P v = 0 → ∀ s ∈ Icc (0:ℝ) 1, ∃ z, F (z+v) ≠ s • F z := by
  have move (v) (s : ℝ) (eq : ∀ z, F (z+v) = s • F z)
      (t : ℝ) (ht : 0 < t) (z) : F (z + t • v) = s • F z := by
    obtain ⟨b,_,h⟩ := zoom t ht
    calc
      _ = F (t • (t⁻¹ • z + v)) := by rw [smul_add,smul_inv_smul₀ ht.ne']
      _ = s • F z := by rw [h,eq,smul_comm b s,← h,smul_inv_smul₀ ht.ne']
  have scale (v) (eq : ∀ z, F (z+v) = F z) (r : ℝ) (z) : F (z+r • v) = F z := by
    have pos (t : ℝ) (ht : 0 < t) (w) : F (w+t • v) = F w := by
      simpa only [one_smul] using move v 1 (by simpa only [one_smul] using eq) t ht w
    rcases lt_trichotomy r 0 with neg|zero|gt
    · have h := pos (-r) (by linarith) (z+r • v)
      rw [neg_smul,add_neg_cancel_right] at h
      exact h.symm
    · simp [zero]
    · exact pos r gt z
  obtain ⟨P,hP⟩ := periodPlane155 hn F line scale
  refine ⟨P,fun v hv pv s _ => ?_⟩
  by_contra! h
  obtain ⟨u,hu⟩ := nz
  have cont : Continuous (fun t : ℝ => F (u+t • v)) := by fun_prop
  have lim : Tendsto (fun t : ℝ => F (u+t • v)) (𝓝[>] 0) (𝓝 (F u)) :=
    by simpa using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have eqs : F u = s • F u := by
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (move v s h t ht u).symm
  have s1 : s = 1 := (smul_left_inj hu).mp (eqs.symm.trans (one_smul ℝ (F u)).symm)
  obtain ⟨w,hw⟩ := hP v hv pv
  exact hw (by simpa [s1] using h w)

theorem analytic155 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (an : AnalyticAt ℝ f x)
    (nz : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), Continuous F ∧ (∃ z, F z ≠ 0) ∧
      ∃ a : ℝ → ℝ, (∀ r > 0, 0 < a r) ∧
        TendstoLocallyUniformly (fun r z => a r • f (x + r • z)) F (𝓝[>] (0:ℝ)) := by
  classical
  obtain ⟨p,hp⟩ := an
  have some : ∃ k : ℕ, ∃ z, (p k fun _ => z) ≠ 0 := by
    by_contra! h
    apply nz
    filter_upwards [hp.eventually_hasSum_sub] with y hy
    exact hy.unique (by simp only [h]; exact hasSum_zero)
  let j := Nat.find some
  let F (z : EuclideanSpace ℝ (Fin n)) := p j fun _ => z
  have leading : p.partialSum (j+1) = F := by
    funext z
    unfold F FormalMultilinearSeries.partialSum
    refine sum_eq_single j (fun k hk ne => ?_) (fun h => absurd (mem_range.mpr (lt_add_one j)) h)
    have kj := (mem_range_succ_iff.mp hk).lt_of_ne ne
    exact not_ne_iff.mp (fun h => Nat.find_min some kj ⟨z,h⟩)
  have scale (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      p.partialSum (j+1) (r • z) = r^j • F z := by
    rw [leading]
    simpa only [F, prod_const, card_univ, Fintype.card_fin] using
      (p j).map_smul_univ (fun _ => r) (fun _ => z)
  refine ⟨F, by rw [← leading]; exact p.partialSum_continuous _, Nat.find_spec some,
    fun r => (r^j)⁻¹, fun r hr => by positivity, ?_⟩
  obtain ⟨C,bound⟩ := (hp.isBigO_sub_partialSum_pow (j+1)).bound
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro y
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 y
  have tr : Tendsto Prod.fst l (𝓝[>] (0:ℝ)) := tendsto_fst
  have tr₀ : Tendsto Prod.fst l (𝓝 (0:ℝ)) := tr.mono_right nhdsWithin_le_nhds
  have tz : Tendsto Prod.snd l (𝓝 y) := tendsto_snd
  have sc : Tendsto (fun u => u.1 • u.2) l (𝓝 0) := by
    simpa only [zero_smul] using tr₀.smul tz
  have small : Tendsto (fun u => C*u.1*‖u.2‖^(j+1)) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (tr₀.const_mul C).mul (tz.norm.pow (j+1))
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [tr.eventually self_mem_nhdsWithin, sc.eventually bound] with u pos hu
  obtain ⟨r,z⟩ := u
  change 0 < r at pos
  change ‖f (x + r • z) - p.partialSum (j+1) (r • z)‖ ≤ C * ‖‖r • z‖^(j+1)‖ at hu
  change dist (F z) ((r^j)⁻¹ • f (x + r • z)) ≤ C*r*‖z‖^(j+1)
  calc
    _ = ‖(r^j)⁻¹ • (f (x + r • z) - p.partialSum (j+1) (r • z))‖ := by
      rw [dist_eq_norm',smul_sub,scale,inv_smul_smul₀ (pow_pos pos j).ne']
    _ ≤ ‖(r^j)⁻¹‖ * (C * ‖‖r • z‖^(j+1)‖) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = _ := by
      rw [norm_inv, norm_pow, Real.norm_of_nonneg pos.le, norm_pow, norm_norm,
        norm_smul, Real.norm_of_nonneg pos.le, mul_pow, pow_succ r]
      field_simp


theorem first155 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : HasFDerivAt f L x) (hz : f x = 0) :
    TendstoLocallyUniformly (fun (r : ℝ) z => r⁻¹ • f (x + r • z)) L (𝓝[>] (0:ℝ)) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hk
  obtain ⟨R,hR,bound⟩ := hk.isBounded.exists_pos_norm_lt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have pos := div_pos hε hR
  have rem := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).bound pos
  obtain ⟨δ,hδ,est⟩ := Metric.mem_nhds_iff.mp rem
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ / R :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hδ hR))
  filter_upwards [small, self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  intro z hzK
  have near : r • z ∈ ball 0 δ := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact (mul_lt_mul_of_pos_left (bound z hzK) hpos).trans ((lt_div_iff₀ hR).mp hr)
  have he : ‖f (x + r • z) - f x - L (r • z)‖ ≤ ε/R * ‖r • z‖ := est near
  rw [hz, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at he
  rw [dist_comm, dist_eq_norm]
  calc
    _ = ‖r⁻¹ • (f (x + r • z) - L (r • z))‖ := by
      rw [smul_sub, map_smul, inv_smul_smul₀ hpos.ne']
    _ = r⁻¹ * ‖f (x + r • z) - L (r • z)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    _ ≤ r⁻¹ * (ε/R * (r * ‖z‖)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = ε/R * ‖z‖ := by field_simp
    _ < ε/R * R := mul_lt_mul_of_pos_left (bound z hzK) pos
    _ = ε := div_mul_cancel₀ _ hR.ne'

theorem nonzero155 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (ho : IsOpen Ω)
    (hc : IsConnected Ω) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (an : AnalyticOnNhd ℝ u Ω) (nc : ∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
    AnalyticAt ℝ (gradient u) x ∧ ¬ ∀ᶠ y in 𝓝 x, gradient u y = 0 := by
  constructor
  · let e : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    exact (e.analyticAt _).comp (an x hx).fderiv
  · intro h
    have hz : fderiv ℝ u =ᶠ[𝓝 x] 0 := by
      filter_upwards [h] with y hy
      rw [← toDual_gradient, hy, map_zero, Pi.zero_apply]
    have hΩ := an.fderiv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected hx hz
    obtain ⟨y, hy, z, hz', hne⟩ := nc
    exact hne (ho.is_const_of_fderiv_eq_zero hc.isPreconnected an.differentiableOn hΩ hy hz')

/-- No analyticity or a priori power law is required. The normalization may
depend on the point, and only convergence on compact sets is needed. -/
theorem regular155 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (ho : IsOpen Ω) (hp : 1 < p)
    (hu : IsPHarmonicOn Ω p u) (S : Set (EuclideanSpace ℝ (Fin n))) (crit : S ⊆ criticalSet Ω u)
    (models : ∀ x ∈ S,
      ∃ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), Continuous F ∧ (∃ z, F z ≠ 0) ∧
        ∃ a : ℝ → ℝ, (∀ r > 0, 0 < a r) ∧
          TendstoLocallyUniformly (fun r z => a r • gradient u (x + r • z)) F (𝓝[>] (0:ℝ))) :
    dimH S ≤ ENNReal.ofReal ((n:ℝ)-2) := by
  apply area155 hn (gradient u) S
  intro x hx
  obtain ⟨ox,gx⟩ := crit hx
  obtain ⟨F,hF,nz,a,ha,lim⟩ := models x hx
  have zero : F 0 = 0 := by
    refine tendsto_nhds_unique (point155 _ _ _ _ lim 0) ?_
    simp only [smul_zero,add_zero,gx]
    exact tendsto_const_nhds
  refine ⟨⟨F,hF⟩,?_,a,ha,lim⟩
  exact unique155 hn F hF nz (zoom155 _ _ _ _ ha lim nz)
    (noLine155 ho hp hu ox F hF a ha lim zero nz)

theorem realAnalytic155 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hp : 1 < p) (hu : IsPHarmonicOn Ω p u) (an : AnalyticOnNhd ℝ u Ω)
    (nc : ∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) :
    dimH (criticalSet Ω u) ≤ ENNReal.ofReal ((n:ℝ)-2) := by
  refine regular155 hn ho hp hu _ (Subset.rfl) ?_
  intro x hx
  obtain ⟨h,nz⟩ := nonzero155 ho hc u an nc x hx.1
  exact analytic155 _ _ h nz

theorem nonzeroDerivative155 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (ho : IsOpen Ω) (hp : 1 < p)
    (hu : IsPHarmonicOn Ω p u) :
    dimH {x ∈ criticalSet Ω u | ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      L ≠ 0 ∧ HasFDerivAt (gradient u) L x} ≤ ENNReal.ofReal ((n:ℝ)-2) := by
  refine regular155 hn ho hp hu _ (fun x hx => hx.1) ?_
  rintro x ⟨hx,L,nz,der⟩
  refine ⟨L,L.continuous,?_,fun r => r⁻¹,fun _ hr => inv_pos.mpr hr,first155 _ _ L der hx.2⟩
  by_contra! h
  exact nz (ContinuousLinearMap.ext h)

theorem main : H1 → H2 → OMA.R_mo_401577_R1_H2_R1.H2 := by
  intro flat rough n hn Ω u p smooth nc hp pn hu
  let S := {x ∈ criticalSet Ω u |
    ∃ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), Continuous F ∧ (∃ z, F z ≠ 0) ∧
      ∃ a : ℝ → ℝ, (∀ r > 0, 0 < a r) ∧
        TendstoLocallyUniformly (fun r z => a r • gradient u (x + r • z)) F (𝓝[>] (0:ℝ))}
  have good := regular155 (by omega : 2 ≤ n) smooth.1 hp hu S (fun _ hx => hx.1) (fun _ hx => hx.2)
  have link {A B : Set (EuclideanSpace ℝ (Fin n))} {d : ℝ≥0∞}
      (a : dimH A ≤ d) (b : dimH B ≤ d) : dimH (A ∪ B) ≤ d := by
    rw [dimH_union]
    exact max_le a b
  refine (dimH_mono ?_).trans (link good (link (flat n hn Ω u p smooth nc hp pn hu)
    (rough n hn Ω u p smooth nc hp pn hu)))
  rintro x ⟨hx,_⟩
  by_cases hs : x ∈ S
  · exact Or.inl hs
  right
  by_cases f : ∀ k : ℕ, ∀ᶠ y in 𝓝 x, ‖gradient u y‖ ≤ ‖y-x‖^k
  · exact Or.inl ⟨hx,f⟩
  refine Or.inr ⟨hx,?_,fun m => hs ⟨hx,m⟩⟩
  obtain ⟨k,hk⟩ := not_forall.mp f
  refine ⟨k,?_⟩
  exact fun h => hk (h.mono fun _ hy => le_of_not_gt hy)


end OMA.R_mo_401577_R1_H2_R1_H2_R1
