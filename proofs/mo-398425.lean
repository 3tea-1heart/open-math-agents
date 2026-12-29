import OMAStatements.S_mo_398425
import Mathlib

-- Problem: mo-398425
-- Upstream: https://mathoverflow.net/questions/398425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_398425

open OMA.S_mo_398425 Filter Topology

variable {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

-- Farkas' lemma, by Bartl's induction on the number of functionals.
private theorem farkas {V : Type*} [AddCommGroup V] [Module K V] (G : Finset ι)
    (f : ι → Module.Dual K V) (g : Module.Dual K V)
    (h : ∀ v, (∀ i ∈ G, 0 ≤ f i v) → 0 ≤ g v) :
    ∃ c : ι → K, (∀ i ∈ G, 0 ≤ c i) ∧ g = ∑ i ∈ G, c i • f i := by
  classical
  induction G using Finset.induction_on generalizing f g with
  | empty =>
    refine ⟨0, by simp, LinearMap.ext fun v => ?_⟩
    have h' := h (-v) (by simp)
    rw [map_neg, neg_nonneg] at h'
    simpa using h'.antisymm (h v (by simp))
  | @insert j G hj ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨c, t, hc, ht, he⟩ : ∃ (c : ι → K) (t : K), (∀ i ∈ G, 0 ≤ c i) ∧ 0 ≤ t ∧
        g = t • f j + ∑ i ∈ G, c i • f i := by
      by_cases! hg : ∀ v, (∀ i ∈ G, 0 ≤ f i v) → 0 ≤ g v
      · obtain ⟨c, hc, he⟩ := ih f g hg
        exact ⟨c, 0, hc, le_rfl, by simpa⟩
      obtain ⟨x, hx, hgx⟩ := hg
      have hjx : f j x < 0 := lt_of_not_ge fun hh => hgx.not_ge (h x ⟨hh, hx⟩)
      -- Project along `x` onto the kernel of `f j`.
      obtain ⟨c, hc, he⟩ := ih (fun i => f i - (f i x / f j x) • f j) (g - (g x / f j x) • f j)
        fun y hy => by
          have := h (y - (f j y / f j x) • x) ⟨by simp [hjx.ne], fun i hi => by
            convert hy i hi using 1; simp; ring⟩
          convert this using 1; simp; ring
      refine ⟨c, g x / f j x - ∑ i ∈ G, c i * (f i x / f j x), hc, sub_nonneg.2
        ((Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hc i hi)
          (div_nonpos_of_nonneg_of_nonpos (hx i hi) hjx.le)).trans
          (div_pos_of_neg_of_neg hgx hjx).le), ?_⟩
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at he
      linear_combination (norm := module) he
    have hu : ∀ i ∈ G, Function.update c j t i = c i := fun i hi =>
      Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
    refine ⟨Function.update c j t, ⟨by simpa, fun i hi => (hc i hi).trans_eq (hu i hi).symm⟩, ?_⟩
    rw [Finset.sum_insert hj, Function.update_self, he]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [hu i hi])

private theorem energy_nonneg (X : Finset α) (v : α → K) : 0 ≤ energy X v :=
  Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)

private theorem length_add_smul (X : Finset α) (w v d : α → K) (t : K) :
    curveLen X w (fun x => v x + t * d x) = curveLen X w v + t * curveLen X w d := by
  simp only [curveLen, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem energy_add_smul (X : Finset α) (v d : α → K) (t : K) :
    energy X (fun x => v x + t * d x) =
      energy X v + 2 * t * curveLen X v d + t ^ 2 * energy X d := by
  unfold curveLen energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem length_scale (X : Finset α) (G : Finset ι) (hG : G.Nonempty)
    (w : ι → α → K) (v : α → K) (t : K) (ht : 0 < t) :
    familyLen X G hG w (fun x => t * v x) = t * familyLen X G hG w v := by
  have he (i : ι) : curveLen X (w i) (fun x => t * v x) = t * curveLen X (w i) v := by
    simp only [curveLen, Finset.mul_sum, mul_assoc]
  simp only [familyLen, he]
  exact (map_finset_inf' (OrderIso.mulLeft₀ t ht) hG _).symm

private theorem energy_scale (X : Finset α) (v : α → K) (t : K) :
    energy X (fun x => t * v x) = t ^ 2 * energy X v := by
  simp only [energy, ← sq, mul_pow, Finset.mul_sum]

private theorem small_step [TopologicalSpace K] [OrderTopology K] {a b : K}
    (ha : 0 ≤ a) (hb : a = 0 → 0 ≤ b) : ∀ᶠ t in 𝓝[>] 0, 0 ≤ a + t * b := by
  rcases ha.eq_or_lt with h | h
  · exact eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by
      simpa [← h] using mul_nonneg ht.le (hb h.symm)
  · have : Tendsto (fun t => a + t * b) (𝓝 0) (𝓝 a) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (this.eventually_const_le h).filter_mono nhdsWithin_le_nhds

private theorem extremal_dual {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x) (he : IsExtremal X G hG w ρ)
    (hL : 0 < familyLen X G hG w ρ) : SatisfiesBeurlingDual X G hG w ρ := by
  classical
  let _ : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  intro f hf
  by_contra hn
  -- At a zero coordinate, clipping negative values preserves the energy derivative.
  let d := fun x => if ρ x = 0 then max (f x) 0 else f x
  have hdf (x : α) : f x ≤ d x := by dsimp [d]; split <;> simp
  have hdot : curveLen X ρ d < 0 := by
    convert lt_of_not_ge hn using 1
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : ρ x = 0 <;> simp [d, hx]
  obtain ⟨t, ⟨hv, htG⟩, hneg, ht⟩ := (((X.eventually_all.2 fun x hx =>
    small_step (he.1 x hx) (b := d x) fun h => by simp [d, h]).and
    (G.eventually_all.2 fun i hi => small_step (b := curveLen X (w i) d)
      (sub_nonneg.2 (Finset.inf'_le (fun i => curveLen X (w i) ρ) hi)) fun h =>
      (hf i hi (sub_eq_zero.1 h)).trans (Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hdf x) (hw i hi x hx)))).and
    ((small_step (b := -energy X d) (neg_pos.2 hdot).le
      fun h => ((neg_pos.2 hdot).ne' h).elim).and eventually_mem_nhdsWithin)).exists
  have hLv : familyLen X G hG w ρ ≤ familyLen X G hG w (fun x => ρ x + t * d x) :=
    Finset.le_inf' _ _ fun i hi => by
      rw [length_add_smul]
      linarith only [htG i hi]
  have hEv : 0 < energy X (fun x => ρ x + t * d x) := by
    refine (energy_nonneg _ _).lt_of_ne' fun h0 => (hL.trans_le hLv).not_ge ?_
    obtain ⟨i, hi⟩ := id hG
    exact (Finset.inf'_le _ hi).trans_eq (Finset.sum_eq_zero fun x hx =>
      mul_eq_zero_of_left ((Finset.sum_mul_self_eq_zero_iff _ _).1 h0 x hx) _)
  have hE : energy X ρ ≤ energy X (fun x => ρ x + t * d x) :=
    le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hLv 2)
      he.2.1.le).trans ((div_le_div_iff₀ hEv he.2.1).1 (he.2.2 _ hv hEv))) (pow_pos hL 2)
  rw [energy_add_smul] at hE
  linarith only [hE, mul_nonneg (le_of_lt ht) hneg, mul_pos ht (neg_pos.2 hdot)]

private theorem dual_energy_bound {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ v : α → K} (h : SatisfiesBeurlingDual X G hG w ρ)
    (hLv : familyLen X G hG w ρ ≤ familyLen X G hG w v) :
    energy X ρ + energy X (fun x => v x - ρ x) ≤ energy X v := by
  have hv : (fun x => ρ x + 1 * (v x - ρ x)) = v := by simp
  have hd : 0 ≤ curveLen X ρ fun x => v x - ρ x := h _ fun i hi hmin => by
    have hh := hLv.trans (Finset.inf'_le (fun i => curveLen X (w i) v) hi)
    have hsum := length_add_smul X (w i) ρ (fun x => v x - ρ x) 1
    rw [hv, hmin, one_mul] at hsum
    linarith only [hh, hsum]
  have he := energy_add_smul X ρ (fun x => v x - ρ x) 1
  rw [hv] at he
  linarith only [he, hd]

private theorem dual_extremal {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x) (hρ : ∀ x ∈ X, 0 ≤ ρ x)
    (hE : 0 < energy X ρ) (hL : 0 < familyLen X G hG w ρ)
    (h : SatisfiesBeurlingDual X G hG w ρ) : IsExtremal X G hG w ρ := by
  refine ⟨hρ, hE, fun σ hσ hEσ => ?_⟩
  set a := familyLen X G hG w ρ
  set b := familyLen X G hG w σ
  have hb : 0 ≤ b := Finset.le_inf' _ _ fun i hi =>
    Finset.sum_nonneg fun x hx => mul_nonneg (hσ x hx) (hw i hi x hx)
  rcases hb.eq_or_lt with hz | hp
  · simp [← hz, div_nonneg (sq_nonneg a) hE.le]
  have hh := dual_energy_bound h (v := fun x => a / b * σ x)
    (by rw [length_scale X G hG w σ _ (div_pos hL hp), div_mul_cancel₀ _ hp.ne'])
  rw [energy_scale, div_pow] at hh
  rw [div_le_div_iff₀ hEσ hE, ← le_div_iff₀' (pow_pos hp 2), ← div_mul_eq_mul_div]
  linarith only [hh, energy_nonneg X fun x => a / b * σ x - ρ x]

private theorem extremal_unique {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ σ : α → K} (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x)
    (hρ : IsExtremal X G hG w ρ) (hσ : IsExtremal X G hG w σ)
    (hLρ : 0 < familyLen X G hG w ρ) (hLσ : 0 < familyLen X G hG w σ) :
    ∀ x ∈ X, σ x = (familyLen X G hG w σ / familyLen X G hG w ρ) * ρ x := by
  intro x hx
  set a := familyLen X G hG w ρ
  set b := familyLen X G hG w σ
  have hh := dual_energy_bound (extremal_dual hw hσ hLσ) (v := fun x => b / a * ρ x)
    (by rw [length_scale X G hG w ρ _ (div_pos hLσ hLρ), div_mul_cancel₀ _ hLρ.ne'])
  have hev : energy X (fun x => b / a * ρ x) ≤ energy X σ := by
    rw [energy_scale, div_pow, div_mul_eq_mul_div, div_le_iff₀' (pow_pos hLρ 2)]
    exact (div_le_div_iff₀ hσ.2.1 hρ.2.1).1 (hρ.2.2 σ hσ.1 hσ.2.1)
  have h0 : energy X (fun x => b / a * ρ x - σ x) ≤ 0 := by linarith only [hh, hev]
  exact (sub_eq_zero.1 ((Finset.sum_mul_self_eq_zero_iff _ _).1
    (h0.antisymm (energy_nonneg _ _)) x hx)).symm

private theorem dual_conic {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (h : SatisfiesBeurlingDual X G hG w ρ) : InMinimalConicHull X G hG w ρ := by
  classical
  let φ : (α → K) → Module.Dual K (α → K) := fun u => ∑ x ∈ X, u x • LinearMap.proj x
  have hφ (u v : α → K) : φ u v = curveLen X u v := by simp [φ, curveLen, mul_comm]
  obtain ⟨c, hc, he⟩ := farkas (G.filter fun i => curveLen X (w i) ρ = familyLen X G hG w ρ)
    (fun i => φ (w i)) (φ ρ) fun v hv => by
      rw [hφ]
      exact h v fun i hi hm => (hv i (Finset.mem_filter.2 ⟨hi, hm⟩)).trans_eq (hφ _ _)
  refine ⟨fun i => if curveLen X (w i) ρ = familyLen X G hG w ρ then c i else 0,
    fun i hi => ?_, fun i _ hn => if_neg hn, fun x hx => ?_⟩
  · dsimp only
    split_ifs with hm
    · exact hc i (Finset.mem_filter.2 ⟨hi, hm⟩)
    · exact le_rfl
  · have hx1 (u : α → K) : φ u (Pi.single x 1) = u x := by simp [φ, Pi.single_apply, hx]
    have := LinearMap.congr_fun he (Pi.single x 1)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hx1, smul_eq_mul] at this
    simp only [this, Finset.sum_filter, ite_mul, zero_mul]

private theorem conic_pairing {X : Finset α} {G : Finset ι} {w : ι → α → K}
    {c : ι → K} {r : α → K} (v : α → K)
    (hrep : ∀ x ∈ X, r x = ∑ i ∈ G, c i * w i x) :
    curveLen X r v = ∑ i ∈ G, c i * curveLen X (w i) v := by
  simp only [curveLen, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx => by simp only [hrep x hx, Finset.mul_sum, mul_left_comm]

private theorem conic_dual {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (h : InMinimalConicHull X G hG w ρ) : SatisfiesBeurlingDual X G hG w ρ := by
  obtain ⟨c, hc, hs, hrep⟩ := h
  intro v hv
  refine (Finset.sum_nonneg fun i hi => ?_).trans_eq (conic_pairing v hrep).symm
  by_cases hm : curveLen X (w i) ρ = familyLen X G hG w ρ
  · exact mul_nonneg (hc i hi) (hv i hi hm)
  · rw [hs i hi hm, zero_mul]

end OMA.Aux_mo_398425

open OMA.S_mo_398425 OMA.Aux_mo_398425 in
theorem OMA.solution : type_of% @OMA.S_mo_398425.main := by
  intro α ι K _ _ _ X G hG w hw
  refine ⟨?_, fun ρ σ => extremal_unique hw⟩
  intro ρ hρ hE hL
  refine ⟨⟨fun h => extremal_dual hw h hL, dual_extremal hw hρ hE hL⟩,
    ⟨dual_conic, conic_dual⟩, ?_⟩
  rintro ⟨c, hc, hs, hrep⟩
  have hmass : (∑ i ∈ G, c i) = energy X ρ / familyLen X G hG w ρ := by
    rw [eq_div_iff hL.ne', Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (conic_pairing ρ hrep).symm
    by_cases hm : curveLen X (w i) ρ = familyLen X G hG w ρ
    · rw [hm]
    · simp only [hs i hi hm, zero_mul]
  refine ⟨c, hc, hs, fun x hx => ?_, hmass, fun he => ?_⟩
  · simp only [mul_left_comm (c _), ← Finset.mul_sum, ← hrep x hx]
  · rw [hmass, he, div_self hL.ne']
