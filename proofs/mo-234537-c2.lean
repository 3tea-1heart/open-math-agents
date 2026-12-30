import OMAStatements.S_mo_234537_c2
open Filter Topology
namespace OMA.P_mo_234537_c2
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

abbrev WX (X : Type*) [AddCommGroup X] [Module ℝ X] := WeakBilin (Module.Dual.eval ℝ X)

theorem cont (f : X →ₗ[ℝ] ℝ) : Continuous (fun x : WX X => f x) :=
  WeakBilin.eval_continuous (Module.Dual.eval ℝ X) f

theorem tends {u : ℕ → WX X} {x : WX X}
    (h : ∀ f : X →ₗ[ℝ] ℝ, Tendsto (fun k => f (u k)) atTop (𝓝 (f x))) :
    Tendsto u atTop (𝓝 x) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact h

/-- weakly convergent sequences have uniformly bounded support -/
theorem supp (b : Module.Basis ℕ ℝ X) {u : ℕ → WX X} {x : WX X} (h : Tendsto u atTop (𝓝 x)) :
    ∃ N : ℕ, ∀ k, ∀ i ≥ N, b.repr (u k) i = 0 := by
  let w : ℕ → X := fun k => u k
  change ∃ N : ℕ, ∀ k, ∀ i ≥ N, b.repr (w k) i = 0
  let F : (ℕ → ℝ) → X → ℝ := fun g y => (b.repr y).sum fun i c => c * g i
  have hF : ∀ g y, F g y = b.constr ℝ g y := by
    intro g y; simp [F, Module.Basis.constr_apply]
  have hFc : ∀ y, Continuous fun g => F g y := by
    intro y
    simp only [F, Finsupp.sum]
    fun_prop
  let A : ℕ → Set (ℕ → ℝ) := fun M => {g | ∀ k, |F g (w k)| ≤ M}
  have hA : ∀ M, IsClosed (A M) := by
    intro M
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (hFc _).abs continuous_const
  have hU : ⋃ M, A M = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro g
    have h1 := (((cont (b.constr ℝ g)).tendsto x).comp h).abs.bddAbove_range
    obtain ⟨B, hB⟩ := h1
    obtain ⟨M, hM⟩ := exists_nat_ge B
    refine Set.mem_iUnion.2 ⟨M, fun k => ?_⟩
    rw [hF]
    exact (hB ⟨k, rfl⟩).trans hM
  obtain ⟨M, g, hg⟩ := nonempty_interior_of_iUnion_of_closed hA hU
  obtain ⟨I, v, hv, hIv⟩ := isOpen_pi_iff.1 isOpen_interior g hg
  refine ⟨I.sup id + 1, fun k i hi => ?_⟩
  have hiI : i ∉ I := fun hI => by
    have := Finset.le_sup (f := id) hI
    simp at this; omega
  by_contra hne
  have key : ∀ t : ℝ, |F g (w k) + t * b.repr (w k) i| ≤ M := by
    intro t
    have hm : g + t • Pi.single i (1:ℝ) ∈ A M := by
      apply interior_subset
      apply hIv
      intro j hj
      have : j ≠ i := fun e => hiI (e ▸ hj)
      simpa [this] using (hv j hj).2
    have := hm k
    rw [hF, map_add, map_smul] at this
    rw [hF]
    have e : (b.constr ℝ (Pi.single i (1:ℝ))) (w k) = b.repr (w k) i := by
      rw [Module.Basis.constr_apply, Finsupp.sum]
      simp only [Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finsupp.mem_support_iff]
      split_ifs with h0
      · rfl
      · simpa using (not_not.1 h0).symm
    simpa [e] using this
  have h1 := key (((M:ℝ) + 1 - F g (w k)) / b.repr (w k) i)
  rw [div_mul_cancel₀ _ hne] at h1
  have := le_abs_self (F g (w k) + (↑M + 1 - F g (w k)))
  linarith

theorem notSeq (b : Module.Basis ℕ ℝ X) : ¬ SequentialSpace (WX X) := by
  intro hS
  let S : Set (WX X) := {x | ∃ n, 1 ≤ |b.repr x n|}
  have hs : IsSeqClosed S := by
    intro u x hu hx
    obtain ⟨N, hN⟩ := supp b hx
    choose n hn using hu
    have hlt : ∀ k, n k < N := by
      intro k
      by_contra hc
      have := hn k
      rw [hN k _ (not_lt.1 hc)] at this
      norm_num at this
    by_contra hxS
    have hxS' : ∀ i, |b.repr x i| < 1 := by
      intro i; by_contra hc; exact hxS ⟨i, not_lt.1 hc⟩
    have ev : ∀ᶠ k in atTop, ∀ i ∈ Finset.range N, |b.repr (u k) i| < 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact (((cont (b.coord i)).tendsto x).comp hx).abs.eventually (gt_mem_nhds (hxS' i))
    obtain ⟨k, hk⟩ := ev.exists
    exact absurd (hn k) (not_le.2 (hk _ (Finset.mem_range.2 (hlt k))))
  have hcl : IsClosed S := hs.isClosed
  have h0 : (0 : WX X) ∈ Sᶜ := by
    rintro ⟨n, hn⟩
    have : b.repr (0 : X) n = 0 := by simp
    have h2 : 1 ≤ |b.repr (0 : X) n| := hn
    rw [this] at h2
    norm_num at h2
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.1 hcl.isOpen_compl
  rw [← hVS] at h0
  obtain ⟨I, v, hv, hIv⟩ := isOpen_pi_iff.1 hV _ h0
  let T : X →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun f => f.1
  have hT : ¬ Function.Injective T := by
    intro hi
    have := Module.Finite.of_injective T hi
    have := Module.Finite.finite_basis b
    exact not_finite ℕ
  obtain ⟨y, hy, hy0⟩ : ∃ y, T y = 0 ∧ y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hT ((injective_iff_map_eq_zero T).2 hc)
  obtain ⟨n, hn⟩ : ∃ n, b.repr y n ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext hc))
  let z : X := (b.repr y n)⁻¹ • y
  have hz : (show WX X from z) ∈ Sᶜ := by
    rw [← hVS]
    apply hIv
    intro f hf
    have h1 : f y = 0 := congrFun hy ⟨f, hf⟩
    have h2 := (hv f hf).2
    have h3 : f z = f 0 := by simp [z, h1]
    change f z ∈ v f
    rw [h3]
    exact h2
  apply hz
  refine ⟨n, ?_⟩
  change 1 ≤ |b.repr z n|
  simp [z, hn]

/-- The box with half-widths `e i`, `i < n`, misses `C`. -/
def Miss (b : Module.Basis ℕ ℝ X) (C : Set (WX X)) (n : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ y : X, (show WX X from y) ∈ C → (∀ i ≥ n, b.repr y i = 0) → ∃ i < n, e i < |b.repr y i|

theorem expand (b : Module.Basis ℕ ℝ X) (n : ℕ) (y : X) (h : ∀ i ≥ n, b.repr y i = 0) :
    y = ∑ i ∈ Finset.range n, b.repr y i • b i := by
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply]
  apply Finsupp.sum_of_support_subset
  · intro i hi
    rw [Finset.mem_range]
    by_contra hc
    exact (Finsupp.mem_support_iff.1 hi) (h i (not_lt.1 hc))
  · simp

theorem step (b : Module.Basis ℕ ℝ X) {C : Set (WX X)} (hC : IsSeqClosed C) (n : ℕ) (e : ℕ → ℝ)
    (h : Miss b C n e) : ∃ d > 0, Miss b C (n + 1) (Function.update e n d) := by
  by_contra hc
  push Not at hc
  have h1 : ∀ k : ℕ, ∃ y : X, (show WX X from y) ∈ C ∧ (∀ i ≥ n + 1, b.repr y i = 0) ∧
      (∀ i < n, |b.repr y i| ≤ e i) ∧ |b.repr y n| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have h2 := hc (1 / ((k : ℝ) + 1)) (by positivity)
    unfold Miss at h2
    push Not at h2
    obtain ⟨y, hy, hs, hb⟩ := h2
    refine ⟨y, hy, hs, fun i hi => ?_, ?_⟩
    · have := hb i (by omega)
      rwa [Function.update_of_ne (by omega)] at this
    · have := hb n (by omega)
      rwa [Function.update_self] at this
  choose y hy hs hb hn using h1
  let B : ℕ → ℝ := fun i => if i < n then e i else 1
  have hK : IsCompact (Set.univ.pi fun i => Set.Icc (-B i) (B i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hmem : ∀ k, (fun i => b.repr (y k) i) ∈ Set.univ.pi fun i => Set.Icc (-B i) (B i) := by
    intro k i _
    change b.repr (y k) i ∈ Set.Icc (-B i) (B i)
    rw [Set.mem_Icc, ← abs_le]
    simp only [B]
    split_ifs with hi
    · exact hb k i hi
    · rcases eq_or_ne i n with rfl | hne
      · refine (hn k).trans ?_
        rw [div_le_one (by positivity)]
        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      · rw [hs k i (by omega)]; norm_num
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  rw [tendsto_pi_nhds] at hlim
  let z : X := ∑ i ∈ Finset.range (n + 1), a i • b i
  have hzr : ∀ i, b.repr z i = if i < n + 1 then a i else 0 := by
    intro i
    simp [z, Finsupp.single_apply]
  have hzC : (show WX X from z) ∈ C := by
    refine hC (x := fun k => (show WX X from y (φ k))) (fun k => hy (φ k)) (tends fun f => ?_)
    have h3 : ∀ k, f (y (φ k)) = ∑ i ∈ Finset.range (n + 1), b.repr (y (φ k)) i * f (b i) := by
      intro k
      conv_lhs => rw [expand b (n + 1) (y (φ k)) (hs _)]
      simp
    have h4 : f z = ∑ i ∈ Finset.range (n + 1), a i * f (b i) := by simp [z]
    change Tendsto (fun k => f (y (φ k))) atTop (𝓝 (f z))
    rw [h4]
    simp only [h3]
    exact tendsto_finsetSum _ fun i _ => (hlim i).mul_const _
  have han : a n = 0 := by
    have h5 : Tendsto (fun k => |b.repr (y (φ k)) n|) atTop (𝓝 |a n|) := (hlim n).abs
    have h6 : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h7 := le_of_tendsto_of_tendsto' h5 h6 fun k => hn (φ k)
    exact abs_eq_zero.1 (le_antisymm h7 (abs_nonneg _))
  obtain ⟨i, hi, hlt⟩ := h z hzC (by
    intro i hi
    rw [hzr]
    split_ifs with h8
    · have : i = n := by omega
      rw [this, han]
    · rfl)
  rw [hzr, if_pos (by omega)] at hlt
  have h9 : |a i| ≤ e i := le_of_tendsto' (hlim i).abs fun k => hb (φ k) i hi
  linarith

theorem box (b : Module.Basis ℕ ℝ X) {C : Set (WX X)} (hC : IsSeqClosed C)
    (h0 : (0 : WX X) ∉ C) :
    ∃ e : ℕ → ℝ, (∀ i, 0 < e i) ∧ ∀ y : X, (show WX X from y) ∈ C → ∃ i, e i < |b.repr y i| := by
  let T : ℕ → Type := fun n => {e : ℕ → ℝ // (∀ i, 0 < e i) ∧ Miss b C n e}
  have h00 : Miss b C 0 (fun _ => 1) := by
    intro y hy hs
    have : y = 0 := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => hs i (Nat.zero_le _))
    subst this
    exact absurd hy h0
  have hstep : ∀ n (t : T n), ∃ t' : T (n + 1), ∀ i, i ≠ n → t'.1 i = t.1 i := by
    rintro n ⟨e, he, hm⟩
    obtain ⟨d, hd, hm'⟩ := step b hC n e hm
    refine ⟨⟨Function.update e n d, fun i => ?_, hm'⟩, fun i hi => Function.update_of_ne hi _ _⟩
    rcases eq_or_ne i n with rfl | hi
    · simpa using hd
    · rw [Function.update_of_ne hi]; exact he i
  choose g hg using hstep
  let s : ∀ n, T n := fun n => Nat.rec ⟨fun _ => 1, fun _ => one_pos, h00⟩ g n
  have hs : ∀ n i, i ≠ n → (s (n + 1)).1 i = (s n).1 i := fun n i hi => hg n (s n) i hi
  have hst : ∀ i k, (s (i + 1 + k)).1 i = (s (i + 1)).1 i := by
    intro i k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih]; exact hs (i + 1 + k) i (by omega)
  refine ⟨fun i => (s (i + 1)).1 i, fun i => (s (i + 1)).2.1 i, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ i ≥ n, b.repr y i = 0 := by
    refine ⟨(b.repr y).support.sup id + 1, fun i hi => ?_⟩
    by_contra hc
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hc)
    simp only [id] at this
    omega
  obtain ⟨i, hi, hlt⟩ := (s n).2.2 y hy hn
  refine ⟨i, ?_⟩
  have := hst i (n - (i + 1))
  rw [show i + 1 + (n - (i + 1)) = n by omega] at this
  change (s (i + 1)).1 i < _
  rwa [← this]

theorem sep0 (b : Module.Basis ℕ ℝ X) {C : Set (WX X)} (hconv : Convex ℝ C) (hC : IsSeqClosed C)
    (h0 : (0 : WX X) ∉ C) : ∃ (f : X →ₗ[ℝ] ℝ) (u : ℝ), 0 < u ∧ ∀ y ∈ C, u ≤ f y := by
  obtain ⟨e, he, hbox⟩ := box b hC h0
  let L : X →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 := b.constr ℝ fun i => lp.single 2 i (e i)⁻¹
  have hL : ∀ y i, (L y : ℕ → ℝ) i = b.repr y i * (e i)⁻¹ := by
    intro y i
    let c : X →ₗ[ℝ] ℝ := 
      { toFun := fun y => (L y : ℕ → ℝ) i
        map_add' := fun y z => by simp
        map_smul' := fun r y => by simp }
    have : c = (e i)⁻¹ • b.coord i := by
      apply b.ext
      intro j
      by_cases hij : j = i
      · subst hij
        simp [c, L]
      · simp [c, L, Ne.symm hij]
    have h2 := LinearMap.congr_fun this y
    simpa [c, mul_comm] using h2
  have hdisj : Disjoint (Metric.ball (0 : lp (fun _ : ℕ => ℝ) 2) 1) (L '' C) := by
    rw [Set.disjoint_right]
    rintro _ ⟨y, hy, rfl⟩ hb
    rw [mem_ball_zero_iff] at hb
    obtain ⟨i, hi⟩ := hbox y hy
    have h1 := lp.norm_apply_le_norm (by norm_num) (L y) i
    rw [hL, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (he i)), ← div_eq_mul_inv] at h1
    have h2 : 1 < |b.repr y i| / e i := by rwa [one_lt_div (he i)]
    linarith
  obtain ⟨g, u, hg1, hg2⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball
    (hconv.linear_image L) hdisj
  refine ⟨g.toLinearMap.comp L, u, ?_, fun y hy => hg2 _ ⟨y, hy, rfl⟩⟩
  simpa using hg1 0 (by simp)

theorem convSeq (b : Module.Basis ℕ ℝ X) (C : Set (WX X)) (hconv : Convex ℝ C)
    (hC : IsSeqClosed C) : IsClosed C := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let D : Set (WX X) := (fun y => y + x) ⁻¹' C
  have hD1 : Convex ℝ D := hconv.translate_preimage_left x
  have hD2 : IsSeqClosed D := hC.preimage (continuous_id.add continuous_const).seqContinuous
  have hD0 : (0 : WX X) ∉ D := by
    intro h
    apply hx
    simpa [D] using h
  obtain ⟨f, u, hu, hf⟩ := sep0 b hD1 hD2 hD0
  have : {y : WX X | f y < f x + u} ∈ 𝓝 x :=
    (isOpen_lt (cont f) continuous_const).mem_nhds (by simpa using hu)
  filter_upwards [this] with y hy hyC
  have h1 := hf (y - x) (by simpa [D] using hyC)
  have h2 : f (y - x) = f y - f x := map_sub f y x
  have h3 : f y < f x + u := hy
  linarith

theorem example_ (h : Module.rank ℝ X = Cardinal.aleph0) :
    OMA.S_mo_234537_c2.ConvexSequential (WX X) ∧ ¬ SequentialSpace (WX X) := by
  let b0 := Module.Free.chooseBasis ℝ X
  have hc : Cardinal.mk (Module.Free.ChooseBasisIndex ℝ X) = Cardinal.aleph0 := by
    rw [← h, Module.Free.rank_eq_card_chooseBasisIndex]
  obtain ⟨hd⟩ := Cardinal.denumerable_iff.2 hc
  let e := Denumerable.eqv (Module.Free.ChooseBasisIndex ℝ X)
  exact ⟨convSeq (b0.reindex e), notSeq (b0.reindex e)⟩

end OMA.P_mo_234537_c2

theorem OMA.solution : type_of% @OMA.S_mo_234537_c2.main := by
  refine ⟨?_, fun X _ _ h => OMA.P_mo_234537_c2.example_ h⟩
  have h : Module.rank ℝ (ℕ →₀ ℝ) = Cardinal.aleph0 := by simp
  have h2 := OMA.P_mo_234537_c2.example_ h
  exact ⟨OMA.P_mo_234537_c2.WX (ℕ →₀ ℝ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun f => OMA.P_mo_234537_c2.cont f, h2.1, h2.2⟩
