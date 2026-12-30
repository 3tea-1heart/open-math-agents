import OMAStatements.S_mo_395813_c2

open Metric Filter Topology OMA.S_mo_395813_c2

namespace OMA.P_mo_395813_c2

theorem complete_of_sc (K : Type) [NormedField K] (h : SphericallyComplete K) : CompleteSpace K := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1/2:ℝ)^(n+1))
    (fun n => by positivity) ?_
  intro u hu
  obtain ⟨y, hy⟩ := h u (fun n => (1/2:ℝ)^n) (fun n => by positivity) (by
    intro n
    refine closedBall_subset_closedBall' ?_
    have := hu n (n+1) n (by omega) le_rfl
    simp only [pow_succ] at this ⊢
    linarith)
  refine ⟨y, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  have := Set.mem_iInter.1 hy n
  rwa [mem_closedBall, dist_comm] at this

theorem exists_exponent (K : Type) [NormedField K] (h : ¬ IsUltrametricDist K) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, ‖(q : K)‖ ^ c = |(q:ℝ)| := by
  rw [isUltrametricDist_iff_forall_norm_natCast_le_one] at h
  push Not at h
  obtain ⟨m, hm⟩ := h
  have hch : CharZero K := by
    obtain ⟨p, hp⟩ := CharP.exists K
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact CharP.charP_to_charZero K
    exfalso
    have hfin : (Set.range (fun n : ℕ => ‖(n:K)‖)).Finite := by
      refine ((Finset.range p).finite_toSet.image (fun n : ℕ => ‖(n:K)‖)).subset ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨n % p, by simpa using Nat.mod_lt _ hp0, ?_⟩
      simp only
      rw [← CharP.cast_eq_mod]
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hm
    have := hB ⟨m^k, rfl⟩
    simp only [Nat.cast_pow, norm_pow] at this
    linarith
  let f : AbsoluteValue ℚ ℝ :=
    { toFun := fun q => ‖(q:K)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a:K) (b:K) }
  have hf : f.IsEquiv Rat.AbsoluteValue.real := by
    apply Rat.AbsoluteValue.equiv_real_of_unbounded
    push Not
    exact ⟨m, by simpa [f] using hm⟩
  obtain ⟨c, hc, he⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hf
  refine ⟨c, hc, fun q => ?_⟩
  have := congrFun he q
  simpa [f] using this

theorem key (K : Type) [NormedField K] {c : ℝ} (hc : 0 < c)
    (hq : ∀ q : ℚ, ‖(q : K)‖ ^ c = |(q:ℝ)|) {a a' : K} {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : closedBall a' r' ⊆ closedBall a r) : ‖a' - a‖ ^ c + r' ^ c ≤ r ^ c := by
  have hch : CharZero K := by
    refine charZero_of_inj_zero fun n hn => ?_
    have := hq n
    rw [Rat.cast_natCast, hn, norm_zero, Real.zero_rpow hc.ne'] at this
    simpa using this.symm
  have H : ∀ x : K, ‖x - a'‖ ^ c ≤ r' ^ c → ‖x - a‖ ^ c ≤ r ^ c := by
    intro x hx
    rw [Real.rpow_le_rpow_iff (norm_nonneg _) hr' hc] at hx
    have := h (mem_closedBall_iff_norm.2 hx)
    exact Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.1 this) hc.le
  have hR' : 0 ≤ r' ^ c := by positivity
  have hR : 0 ≤ r ^ c := by positivity
  by_contra hlt
  push Not at hlt
  rcases (norm_nonneg (a' - a)).eq_or_lt with h0 | h0
  · have haa : a' = a := by rw [← sub_eq_zero, ← norm_eq_zero]; exact h0.symm
    subst haa
    rw [← h0, Real.zero_rpow hc.ne', zero_add] at hlt
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    have := H (a' + t) (by
      rw [add_sub_cancel_left, hq, abs_of_nonneg (hR.trans ht1.le)]; exact ht2.le)
    rw [add_sub_cancel_left, hq, abs_of_nonneg (hR.trans ht1.le)] at this
    linarith
  · have hD : 0 < ‖a' - a‖ ^ c := Real.rpow_pos_of_pos h0 c
    have h1 := H a' (by simpa [Real.zero_rpow hc.ne'] using hR')
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn
      (show (r^c - ‖a' - a‖^c) / ‖a' - a‖^c < r'^c / ‖a' - a‖^c by gcongr; linarith)
    have ht0 : (0:ℝ) ≤ t := le_trans (div_nonneg (by linarith) hD.le) ht1.le
    rw [div_lt_iff₀ hD] at ht1
    rw [lt_div_iff₀ hD] at ht2
    have := H (a' + t * (a' - a)) (by
      rw [add_sub_cancel_left, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hq,
        abs_of_nonneg ht0]
      exact ht2.le)
    rw [show a' + t * (a' - a) - a = ((1 + t : ℚ) : K) * (a' - a) by push_cast; ring,
      norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hq,
      abs_of_nonneg (by push_cast; linarith)] at this
    push_cast at this
    linarith

theorem sc_of_complete (K : Type) [NormedField K] (hK : ¬ IsUltrametricDist K)
    [CompleteSpace K] : SphericallyComplete K := by
  obtain ⟨e, he, hq⟩ := exists_exponent K hK
  intro c r hr hsub
  have hanti : Antitone (fun n => closedBall (c n) (r n)) := antitone_nat_of_succ_le hsub
  have hk : ∀ n m, n ≤ m → ‖c m - c n‖ ^ e + r m ^ e ≤ r n ^ e := fun n m hnm =>
    key K he hq (hr n) (hr m) (hanti hnm)
  have hRa : Antitone (fun n => r n ^ e) := fun n m hnm => by
    have := hk n m hnm
    have : 0 ≤ ‖c m - c n‖ ^ e := by positivity
    simp only
    linarith [hk n m hnm]
  have hRc : CauchySeq (fun n => r n ^ e) :=
    (tendsto_atTop_ciInf hRa ⟨0, by rintro _ ⟨n, rfl⟩; have := hr n; positivity⟩).cauchySeq
  have hcc : CauchySeq c := by
    rw [Metric.cauchySeq_iff'] at hRc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hRc (ε ^ e) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hk N n hn
    rw [dist_eq_norm, ← Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le he]
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcc
  refine ⟨x, Set.mem_iInter.2 fun n => ?_⟩
  refine isClosed_closedBall.mem_of_tendsto hx ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hanti hm (mem_closedBall_self (hr m))

theorem not_sc (K : Type) [NormedField K] [IsUltrametricDist K] [TopologicalSpace.SeparableSpace K]
    (a : ℕ → K) (ha : ∀ n, ‖a (n+1)‖ < ‖a n‖) (h1 : ∀ n, 1 ≤ ‖a n‖) : ¬ SphericallyComplete K := by
  intro h
  let q := TopologicalSpace.denseSeq K
  have step : ∀ (k : ℕ) (x : K), ∃ y : K, closedBall y ‖a (k+1)‖ ⊆ closedBall x ‖a k‖ ∧
      q k ∉ closedBall y ‖a (k+1)‖ := by
    intro k x
    by_cases hx : q k ∈ closedBall x ‖a (k+1)‖
    · refine ⟨x + a k, ?_, ?_⟩
      · intro z hz
        rw [mem_closedBall] at hz ⊢
        refine (dist_triangle_max z (x + a k) x).trans (max_le (hz.trans (ha k).le) ?_)
        simp
      · intro hx'
        rw [mem_closedBall] at hx hx'
        have := dist_triangle_max (x + a k) (q k) x
        rw [dist_comm _ (q k)] at this
        have h3 : dist (x + a k) x = ‖a k‖ := by simp
        rw [h3] at this
        exact absurd (this.trans (max_le hx' hx)) (not_le.2 (ha k))
    · exact ⟨x, closedBall_subset_closedBall (ha k).le, hx⟩
  choose g hg1 hg2 using step
  let c : ℕ → K := fun n => Nat.rec 0 (fun k x => g k x) n
  obtain ⟨y, hy⟩ := h c (fun n => ‖a n‖) (fun n => norm_nonneg _) (fun n => hg1 n (c n))
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_dist_lt y one_pos
  apply hg2 k (c k)
  have h2 := Set.mem_iInter.1 hy (k+1)
  rw [mem_closedBall] at h2 ⊢
  refine (dist_triangle_max _ y _).trans (max_le ?_ h2)
  rw [dist_comm]
  exact hk.le.trans (h1 _)

theorem example_field : ∃ (K : Type) (_ : NormedField K),
    IsUltrametricDist K ∧ CompleteSpace K ∧ ¬ SphericallyComplete K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Subfield ℂ_[2] := (algebraicClosure ℚ ℂ_[2]).toSubfield
  let K : Subfield ℂ_[2] := F.topologicalClosure
  have hFc : (F : Set ℂ_[2]).Countable := by
    have := Algebraic.countable ℚ ℂ_[2]
    exact this.mono fun x hx => (mem_algebraicClosure_iff (F := ℚ) (E := ℂ_[2])).1 hx
  have hK : (K : Set ℂ_[2]) = closure (F : Set ℂ_[2]) := rfl
  have hu : IsUltrametricDist K := IsUltrametricDist.subtype _
  have hcs : CompleteSpace K := by
    have : IsClosed (K : Set ℂ_[2]) := by rw [hK]; exact isClosed_closure
    exact this.completeSpace_coe
  have hsep : TopologicalSpace.SeparableSpace K := by
    have : TopologicalSpace.IsSeparable (K : Set ℂ_[2]) := by
      rw [hK]; exact hFc.isSeparable.closure
    exact this.separableSpace
  have hroot : ∀ k : ℕ, ∃ a : K, ‖a‖ ^ (k+1) = 2 := by
    intro k
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((2:ℂ_[2])⁻¹) (Nat.succ_pos k)
    have hzF : z ∈ F := by
      refine (mem_algebraicClosure_iff (F := ℚ) (E := ℂ_[2])).2 ?_
      refine IsAlgebraic.of_pow (Nat.succ_pos k) ?_
      rw [hz]
      have h2 := isAlgebraic_algebraMap (R := ℚ) (A := ℂ_[2]) (2 : ℚ)
      rw [map_ofNat] at h2
      exact h2.inv
    refine ⟨⟨z, subset_closure hzF⟩, ?_⟩
    change ‖z‖ ^ (k+1) = 2
    rw [← norm_pow, hz, norm_inv]
    have : ‖(2:ℂ_[2])‖ = 2⁻¹ := by
      have h := norm_algebraMap' ℂ_[2] (2:ℚ_[2])
      rw [map_ofNat] at h
      rw [h]
      simpa using Padic.norm_p (p := 2)
    rw [this, inv_inv]
  choose a ha using hroot
  refine ⟨K, inferInstance, hu, hcs, not_sc K a ?_ ?_⟩
  · intro n
    by_contra hle
    push Not at hle
    have h1 : 1 < ‖a n‖ := by
      by_contra h
      have := pow_le_one₀ (n := n+1) (norm_nonneg (a n)) (not_lt.1 h)
      rw [ha] at this; norm_num at this
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hle (n+2)
    have h3 := pow_lt_pow_right₀ h1 (show n+1 < n+2 by omega)
    rw [ha] at h3
    have h4 := ha (n+1)
    linarith
  · intro n
    by_contra h
    have := pow_le_one₀ (n := n+1) (norm_nonneg (a n)) (not_le.1 h).le
    rw [ha] at this; norm_num at this

end OMA.P_mo_395813_c2

theorem OMA.solution : type_of% @OMA.S_mo_395813_c2.main := by
  refine ⟨fun K _ hK => ⟨OMA.P_mo_395813_c2.complete_of_sc K, fun h => ?_⟩,
    OMA.P_mo_395813_c2.example_field⟩
  have := h
  exact OMA.P_mo_395813_c2.sc_of_complete K hK
