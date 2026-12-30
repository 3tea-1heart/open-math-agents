import OMAStatements.S_mo_265387_c2

open OMA.S_mo_265387_c2 Filter Topology

namespace OMA.P_mo_265387_c2

variable (𝕜 : Type) [RCLike 𝕜]

/-- if the dual is spanned by one functional `p` with `p e = 1`, then `V` is the tensor product -/
theorem tensor_of_one {V : Type} [AddCommGroup V] [Module 𝕜 V] (β : Set (Set V))
    (hβ : IsCompleteBornology 𝕜 β) (e : V) (p : V →ₗ[𝕜] 𝕜) (hp : p ∈ Dual 𝕜 β) (hpe : p e = 1)
    (h : ∀ f ∈ Dual 𝕜 β, f = f e • p)
    (hs : ∀ S ∈ β, ∀ C : ℝ, {w | ∃ c : 𝕜, ∃ v ∈ S, ‖c‖ ≤ C ∧ w = c • v} ∈ β) :
    ∃ τ : V →ₗ[𝕜] Dual 𝕜 β →ₗ[𝕜] V, IsCompletedTensor 𝕜 β (dualBorn 𝕜 β) β τ := by
  let τ : V →ₗ[𝕜] Dual 𝕜 β →ₗ[𝕜] V := LinearMap.mk₂ 𝕜 (fun v f => f.1 e • v)
    (by intros; simp) (by intro c v f; exact smul_comm _ _ _) (by intros; simp [add_smul])
    (by intros; simp [mul_smul])
  have hτ : ∀ v f, τ v f = f.1 e • v := fun _ _ => rfl
  refine ⟨τ, hβ, ?_, ?_⟩
  · intro S hS F hF
    obtain ⟨C, hC⟩ := hF {e} (hβ.singleton e)
    refine hβ.mono _ (hs S hS C) _ ?_
    rintro _ ⟨v, hv, f, hf, rfl⟩
    exact ⟨f.1 e, v, hv, hC f hf e rfl, rfl⟩
  · intro Y _ _ η hη b hb
    refine ⟨b.flip ⟨p, hp⟩, ⟨?_, ?_⟩, ?_⟩
    · intro S hS
      refine hη.mono _ (hb S hS {⟨p, hp⟩} ?_) _ ?_
      · intro S' hS'
        obtain ⟨C, hC⟩ := hp S' hS'
        exact ⟨C, by rintro _ rfl v hv; exact hC v hv⟩
      · rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv, _, rfl, rfl⟩
    · intro v f
      have : f = f.1 e • (⟨p, hp⟩ : Dual 𝕜 β) := Subtype.ext (h f.1 f.2)
      rw [hτ]
      conv_rhs => rw [this, map_smul]
      rw [map_smul]; rfl
    · rintro φ ⟨_, hφ⟩
      ext v
      have := hφ v ⟨p, hp⟩
      rw [hτ] at this
      simpa [hpe] using this

abbrev X : Type := ℕ → Bool

abbrev x0 : X := fun _ => false

/-- sets that contain `x0` and have countable complement -/
noncomputable def l : Filter X := cocountable ⊔ pure x0

instance : CountableInterFilter l := by
  have h1 : CountableInterFilter (cocountable : Filter X) := by
    refine ⟨fun S hS h => mem_cocountable.2 ?_⟩
    rw [Set.compl_sInter, Set.sUnion_image]
    exact hS.biUnion fun t ht => mem_cocountable.1 (h t ht)
  have h2 : CountableInterFilter (pure x0 : Filter X) := by
    rw [← principal_singleton]; infer_instance
  unfold l; exact countableInterFilter_sup _ _

theorem ev_l {p : X → Prop} : (∀ᶠ x in l, p x) ↔ {x | ¬ p x}.Countable ∧ p x0 := by
  unfold l
  rw [eventually_sup, eventually_pure]
  exact and_congr_left fun _ => mem_cocountable

abbrev V : Type := Germ l 𝕜

def B (g : X → ℝ) : Set (V 𝕜) := {v | ∃ f : X → 𝕜, (f : V 𝕜) = v ∧ ∀ᶠ x in l, ‖f x‖ ≤ g x}

variable {𝕜}

theorem mem_B {g : X → ℝ} {f : X → 𝕜} : (f : V 𝕜) ∈ B 𝕜 g ↔ ∀ᶠ x in l, ‖f x‖ ≤ g x := by
  constructor
  · rintro ⟨f', h, h'⟩
    filter_upwards [Germ.coe_eq.1 h, h'] with x h1 h2
    rwa [← h1]
  · intro h; exact ⟨f, rfl, h⟩

theorem mem_eps {g : X → ℝ} {f : X → 𝕜} {ε : ℝ} (hε : 0 < ε) :
    (∃ d ∈ B 𝕜 g, (f : V 𝕜) = (ε : 𝕜) • d) ↔ ∀ᶠ x in l, ‖f x‖ ≤ ε * g x := by
  constructor
  · rintro ⟨_, ⟨f', rfl, h'⟩, h⟩
    rw [← Germ.coe_smul] at h
    filter_upwards [Germ.coe_eq.1 h, h'] with x h1 h2
    rw [h1, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hε]
    gcongr
  · intro h
    have h0 : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε.ne'
    refine ⟨((fun x => (ε : 𝕜)⁻¹ * f x : X → 𝕜) : V 𝕜), mem_B.2 ?_, ?_⟩
    · filter_upwards [h] with x hx
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hε, inv_mul_le_iff₀ hε]
      exact hx
    · rw [← Germ.coe_smul]
      congr 1
      ext x
      simp [h0]

theorem disk_B (g : X → ℝ) : IsDisk 𝕜 (B 𝕜 g) := by
  rintro _ ⟨f, rfl, hf⟩ _ ⟨h, rfl, hh⟩ a b hab
  rw [← Germ.coe_smul, ← Germ.coe_smul, ← Germ.coe_add]
  refine mem_B.2 ?_
  filter_upwards [hf, hh] with x h1 h2
  have hg : 0 ≤ g x := (norm_nonneg _).trans h1
  calc ‖a • f x + b • h x‖ ≤ ‖a‖ * ‖f x‖ + ‖b‖ * ‖h x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ ‖a‖ * g x + ‖b‖ * g x := by gcongr
    _ = (‖a‖ + ‖b‖) * g x := by ring
    _ ≤ 1 * g x := by gcongr
    _ = g x := one_mul _

theorem banach_B (g : X → ℝ) : IsBanachDisk 𝕜 (B 𝕜 g) := by
  refine ⟨disk_B g, ?_, ?_⟩
  · intro v hv
    induction v using Germ.inductionOn with | _ f => ?_
    have h : ∀ᶠ x in l, ∀ n : ℕ, ‖f x‖ ≤ 1 / ((n : ℝ) + 1) * g x :=
      eventually_countable_forall.2 fun n => (mem_eps (by positivity)).1 (hv _ (by positivity))
    refine Germ.coe_eq.2 ?_
    filter_upwards [h] with x hx
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * g x) atTop (𝓝 (0 * g x)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    have := ge_of_tendsto' ht hx
    rw [zero_mul] at this
    simpa using this
  · intro u hu hc
    have hf : ∀ n, ∃ f : X → 𝕜, (f : V 𝕜) = u n := fun n => by
      induction u n using Germ.inductionOn with | _ f => exact ⟨f, rfl⟩
    choose f hf using hf
    have hN : ∀ k : ℕ, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ᶠ x in l,
        ‖f m x - f n x‖ ≤ 1 / ((k : ℝ) + 1) * g x := by
      intro k
      obtain ⟨N, hN⟩ := hc (1 / ((k : ℝ) + 1)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m hm n hn
      rw [← hf, ← hf, ← Germ.coe_sub] at this
      exact (mem_eps (by positivity)).1 this
    choose N hN using hN
    have hall : ∀ᶠ x in l, ∀ k m n : ℕ, m ≥ N k → n ≥ N k →
        ‖f m x - f n x‖ ≤ 1 / ((k : ℝ) + 1) * g x := by
      refine eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun m =>
        eventually_countable_forall.2 fun n => ?_
      by_cases h1 : m ≥ N k
      · by_cases h2 : n ≥ N k
        · filter_upwards [hN k m h1 n h2] with x hx _ _ using hx
        · exact Eventually.of_forall fun x _ h => absurd h h2
      · exact Eventually.of_forall fun x h => absurd h h1
    have hL : ∃ L : X → 𝕜, ∀ᶠ x in l, ∀ k n : ℕ, n ≥ N k →
        ‖f n x - L x‖ ≤ 1 / ((k : ℝ) + 1) * g x := by
      have : ∀ x, ∃ a : 𝕜, CauchySeq (fun n => f n x) → Tendsto (fun n => f n x) atTop (𝓝 a) := by
        intro x
        by_cases h : CauchySeq (fun n => f n x)
        · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h
          exact ⟨a, fun _ => ha⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      choose L hL using this
      refine ⟨L, ?_⟩
      filter_upwards [hall] with x hx
      have hca : CauchySeq (fun n => f n x) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * g x) atTop (𝓝 (0 * g x)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
        rw [zero_mul] at ht
        obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
        exact ⟨N k, fun m hm n hn => by
          rw [dist_eq_norm]; exact (hx k m n hm hn).trans_lt hk⟩
      intro k n hn
      have ht : Tendsto (fun m => ‖f n x - f m x‖) atTop (𝓝 ‖f n x - L x‖) :=
        (tendsto_const_nhds.sub (hL x hca)).norm
      exact le_of_tendsto ht (eventually_atTop.2 ⟨N k, fun m hm => hx k n m hn hm⟩)
    obtain ⟨L, hL⟩ := hL
    have hconv : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∃ d ∈ B 𝕜 g, u n - (L : V 𝕜) = (ε : 𝕜) • d := by
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨N k, fun n hn => ?_⟩
      rw [← hf, ← Germ.coe_sub]
      refine (mem_eps hε).2 ?_
      filter_upwards [hL] with x hx
      have h1 := hx k n hn
      have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hg : 0 ≤ g x := by
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_pos_of_neg hp hneg
        linarith [norm_nonneg (f n x - L x)]
      exact h1.trans (by gcongr)
    refine ⟨L, ?_, hconv⟩
    obtain ⟨M, hM⟩ := hconv 1 one_pos
    obtain ⟨d, hd, hd'⟩ := hM M le_rfl
    have : (L : V 𝕜) = u M - ((1 : ℝ) : 𝕜) • d := by rw [← hd']; abel
    rw [this]
    exact Submodule.sub_mem _ (hu M) (Submodule.smul_mem _ _ (Submodule.subset_span hd))

variable (𝕜) in
def bor : Set (Set (V 𝕜)) := {S | ∃ g, S ⊆ B 𝕜 g}

theorem bor_scal (S : Set (V 𝕜)) (hS : S ∈ bor 𝕜) (C : ℝ) :
    {w | ∃ c : 𝕜, ∃ v ∈ S, ‖c‖ ≤ C ∧ w = c • v} ∈ bor 𝕜 := by
  obtain ⟨g, hg⟩ := hS
  refine ⟨fun x => C * g x, ?_⟩
  rintro _ ⟨c, v, hv, hc, rfl⟩
  obtain ⟨f, rfl, hf⟩ := hg hv
  rw [← Germ.coe_smul]
  refine mem_B.2 ?_
  filter_upwards [hf] with x hx
  rw [Pi.smul_apply, norm_smul]
  have := (norm_nonneg _).trans hc
  gcongr

theorem bor_complete : IsCompleteBornology 𝕜 (bor 𝕜) where
  singleton v := by
    induction v using Germ.inductionOn with | _ f => ?_
    refine ⟨fun x => ‖f x‖, ?_⟩
    rintro _ rfl
    exact mem_B.2 (Eventually.of_forall fun _ => le_rfl)
  mono := fun S ⟨g, hg⟩ S' h => ⟨g, h.trans hg⟩
  union := by
    rintro S ⟨g, hg⟩ S' ⟨g', hg'⟩
    refine ⟨fun x => max (g x) (g' x), ?_⟩
    rintro v (hv | hv)
    · obtain ⟨f, rfl, hf⟩ := hg hv
      exact mem_B.2 (hf.mono fun x hx => hx.trans (le_max_left _ _))
    · obtain ⟨f, rfl, hf⟩ := hg' hv
      exact mem_B.2 (hf.mono fun x hx => hx.trans (le_max_right _ _))
  smul := by
    intro S hS c
    obtain ⟨g, hg⟩ := bor_scal S hS ‖c‖
    refine ⟨g, fun w hw => hg ?_⟩
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨c, v, hv, le_rfl, rfl⟩
  disk := fun S ⟨g, hg⟩ => ⟨B 𝕜 g, ⟨g, subset_rfl⟩, hg, disk_B g⟩
  complete := fun S ⟨g, hg⟩ => ⟨B 𝕜 g, ⟨g, subset_rfl⟩, hg, banach_B g⟩

variable (𝕜) in
/-- evaluation at `x0` -/
noncomputable def p : V 𝕜 →ₗ[𝕜] 𝕜 where
  toFun v := Germ.liftOn v (fun f => f x0) (fun _ _ h => (ev_l.1 h).2)
  map_add' v w := by
    induction v using Germ.inductionOn with | _ f => ?_
    induction w using Germ.inductionOn with | _ g => ?_
    rfl
  map_smul' c v := by
    induction v using Germ.inductionOn with | _ f => ?_
    rfl

theorem p_coe (f : X → 𝕜) : p 𝕜 (f : V 𝕜) = f x0 := rfl

theorem p_mem : p 𝕜 ∈ Dual 𝕜 (bor 𝕜) := by
  rintro S ⟨g, hg⟩
  refine ⟨g x0, fun v hv => ?_⟩
  obtain ⟨f, rfl, hf⟩ := hg hv
  exact (ev_l.1 hf).2

theorem dual_zero (φ : V 𝕜 →ₗ[𝕜] 𝕜) (hφ : φ ∈ Dual 𝕜 (bor 𝕜)) (f : X → 𝕜) (hf : f x0 = 0) :
    φ (f : V 𝕜) = 0 := by
  classical
  by_contra hne
  let m : Set X → 𝕜 := fun A => φ ((A.indicator f : X → 𝕜) : V 𝕜)
  have step : ∀ (n : ℕ) (A : {A : Set X // m A ≠ 0}),
      ∃ b : Bool, m (A.1 ∩ {x | x n = b}) ≠ 0 := by
    rintro n ⟨A, hA⟩
    by_contra hcon
    push Not at hcon
    apply hA
    have : (A.indicator f : X → 𝕜) =
        (A ∩ {x | x n = true}).indicator f + (A ∩ {x | x n = false}).indicator f := by
      ext x
      by_cases hx : x ∈ A <;> cases h : x n <;> simp [Set.indicator, hx, h]
    change φ _ = 0
    rw [this, Germ.coe_add, map_add]
    have h1 := hcon true
    have h2 := hcon false
    change φ _ = 0 at h1
    change φ _ = 0 at h2
    rw [h1, h2, add_zero]
  choose b hb using step
  let A : ℕ → {A : Set X // m A ≠ 0} := fun n =>
    Nat.rec ⟨Set.univ, by change φ _ ≠ 0; rwa [Set.indicator_univ]⟩
      (fun n A => ⟨A.1 ∩ {x | x n = b n A}, hb n A⟩) n
  let s : X := fun n => b n (A n)
  have hAs : ∀ n, (A (n + 1)).1 = (A n).1 ∩ {x | x n = s n} := fun n => rfl
  have hA : ∀ n x, x ∈ (A n).1 → ∀ i < n, x i = s i := by
    intro n
    induction n with
    | zero => intro x _ i hi; omega
    | succ n ih =>
      intro x hx i hi
      rw [hAs] at hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact ih x hx.1 i h
      · exact hx.2
  let F : ℕ → X → 𝕜 := fun n => ((n : 𝕜) / m (A n).1) • (A n).1.indicator f
  have hF : ∀ n, φ (F n : V 𝕜) = n := by
    intro n
    change φ (((((n : 𝕜) / m (A n).1) • (A n).1.indicator f : X → 𝕜)) : V 𝕜) = n
    rw [Germ.coe_smul, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ (A n).2
  have hbd : ∀ᶠ x in l, BddAbove (Set.range fun n => ‖F n x‖) := by
    have : ∀ᶠ x in l, x ≠ s ∨ f x = 0 := by
      refine ev_l.2 ⟨(Set.countable_singleton s).mono ?_, Or.inr hf⟩
      intro x hx
      simp only [Set.mem_ofPred_eq, not_or, not_not] at hx
      exact hx.1
    filter_upwards [this] with x hx
    have h0 : ∀ᶠ n in atTop, ‖F n x‖ = 0 := by
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        filter_upwards [eventually_gt_atTop i] with n hn
        have : x ∉ (A n).1 := fun h => hi (hA n x h i hn)
        simp [F, this]
      · refine Eventually.of_forall fun n => ?_
        by_cases h : x ∈ (A n).1 <;> simp [F, h, hx]
    exact (tendsto_const_nhds.congr' (h0.mono fun n h => h.symm)).bddAbove_range
  obtain ⟨C, hC⟩ := hφ (Set.range fun n => (F n : V 𝕜)) ⟨fun x => ⨆ n, ‖F n x‖, by
    rintro _ ⟨n, rfl⟩
    refine mem_B.2 ?_
    filter_upwards [hbd] with x hx
    exact le_ciSup hx n⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have := hC _ ⟨n, rfl⟩
  change ‖φ (F n : V 𝕜)‖ ≤ C at this
  rw [hF, RCLike.norm_natCast] at this
  linarith

variable (𝕜) in
open Classical in
noncomputable def e : X → 𝕜 := Pi.single x0 1

theorem dual_eq (φ : V 𝕜 →ₗ[𝕜] 𝕜) (hφ : φ ∈ Dual 𝕜 (bor 𝕜)) :
    φ = φ (e 𝕜 : V 𝕜) • p 𝕜 := by
  ext v
  induction v using Germ.inductionOn with | _ f => ?_
  have := dual_zero φ hφ (f - f x0 • e 𝕜) (by simp [e])
  rw [Germ.coe_sub, Germ.coe_smul, map_sub, map_smul, sub_eq_zero] at this
  rw [this, LinearMap.smul_apply, p_coe, smul_eq_mul, smul_eq_mul, mul_comm]

variable (𝕜) in
open Classical in
noncomputable def z : X → 𝕜 := fun x => if x = x0 then 0 else 1

theorem z_ne : (z 𝕜 : V 𝕜) ≠ 0 := by
  intro h
  have h1 := (ev_l.1 (Germ.coe_eq.1 h)).1
  have h2 : (Set.univ : Set X).Countable := by
    refine (h1.union (Set.countable_singleton x0)).mono fun x _ => ?_
    by_cases hx : x = x0
    · exact Or.inr hx
    · left; simp [z, hx]
  have : Countable X := Set.countable_univ_iff.1 h2
  obtain ⟨g, hg⟩ := exists_surjective_nat X
  obtain ⟨n, hn⟩ := hg fun n => !(g n n)
  have := congrFun hn n
  simp at this

end OMA.P_mo_265387_c2

open OMA.P_mo_265387_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_265387_c2.main := by
  intro 𝕜 _
  obtain ⟨τ, hτ⟩ := tensor_of_one 𝕜 (bor 𝕜) bor_complete (e 𝕜 : V 𝕜) (p 𝕜) p_mem
    (by rw [p_coe]; simp [e]) dual_eq bor_scal
  refine ⟨V 𝕜, inferInstance, inferInstance, bor 𝕜, bor_complete,
    V 𝕜, inferInstance, inferInstance, bor 𝕜, τ, hτ, (z 𝕜 : V 𝕜), z_ne, fun A hA => ?_⟩
  exact dual_zero A hA _ (by simp [z])
