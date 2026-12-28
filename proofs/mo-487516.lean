import OMAStatements.S_mo_487516
import Mathlib.Analysis.SpecificLimits.Basic

section

open OMA.S_mo_487516 TopologicalSpace Set Filter Topology

namespace JoinProof

variable {G : Type}

lemma onto (G : Type) (n : ℕ) : Function.Surjective (stageQuotMap G n) := by
  rintro ⟨z, hz⟩
  obtain ⟨r, rfl⟩ := Quot.exists_rep z
  have hs : ∑ j : Fin (n + 2), (r.t j.val : ℝ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (r.t i : ℝ)), ← r.sum_eq_one]
    exact Finset.sum_congr_of_eq_on_inter (fun i _ h => r.supp i (by simp at h; omega))
      (fun i _ h => hz i (by simp at h; omega)) fun _ _ _ => rfl
  refine ⟨⟨(fun j => r.t j.val, fun j => r.g j.val), hs⟩,
    Subtype.ext (Quot.sound ⟨fun i => ?_, fun i hi => ?_⟩)⟩
  · by_cases h : i < n + 2 <;> simp [h]
    exact (Subtype.ext (hz i (by omega))).symm
  · by_cases h : i < n + 2 <;> simp [h] at hi ⊢

def cyl (i : ℕ) (U : Set G) : Set (MilnorEG G) :=
  {x | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U}

variable [TopologicalSpace G]

lemma weight (G : Type) [TopologicalSpace G] (i : ℕ) :
    @Continuous _ _ (milnorStrongTop G) _ (fun x => coordT x i) :=
  continuous_def.mpr fun V hV => isOpen_generateFrom_of_mem (Or.inl ⟨i,V,hV,rfl⟩)

lemma cylinder (i : ℕ) (U : Set G) (hU : IsOpen U) :
    @IsOpen _ (milnorStrongTop G) (cyl i U) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨i,U,hU,rfl⟩)

lemma haus (G : Type) [TopologicalSpace G] [T2Space G] :
    @T2Space (MilnorEG G) (milnorStrongTop G) := by
  let := milnorStrongTop G
  constructor
  intro x y h
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  by_cases ht : ∀ i, a.t i = b.t i
  · obtain ⟨i, hi⟩ := not_forall.mp fun he => h (Quot.sound ⟨ht, he⟩)
    obtain ⟨hi, hne⟩ := not_forall.mp hi
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hne
    exact ⟨_,_,cylinder i U hU, cylinder i V hV, ⟨hi,hu⟩, ⟨show 0 < (b.t i : ℝ) from ht i ▸ hi,hv⟩,
      disjoint_left.mpr fun _ ⟨_,hu'⟩ ⟨_,hv'⟩ => disjoint_left.mp hd hu' hv'⟩
  · obtain ⟨i, hi⟩ := not_forall.mp ht
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hi
    exact ⟨_,_,hU.preimage (weight G i),hV.preimage (weight G i),hu,hv,hd.preimage _⟩

noncomputable instance stageTop (G : Type) [TopologicalSpace G] (n : ℕ) :
    TopologicalSpace (EGStage G n) := stageJoinTop G n

instance stageCompact (G : Type) [TopologicalSpace G] [CompactSpace G] (n : ℕ) :
    CompactSpace (EGStage G n) := by
  have : CompactSpace (StageParam G n) := isCompact_iff_compactSpace.mp
    (isClosed_eq (by fun_prop) continuous_const).isCompact
  exact (onto G n).compactSpace continuous_coinduced_rng

lemma strongIncl (G : Type) [TopologicalSpace G] (n : ℕ) :
    @Continuous _ _ (stageJoinTop G n) (milnorStrongTop G) (stageIncl G n) := by
  rw [continuous_coinduced_dom, continuous_generateFrom_iff]
  rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,hU,rfl⟩)
  · refine hV.preimage (f := fun p : StageParam G n => if h : i < n + 2 then p.1.1 ⟨i,h⟩ else 0) ?_
    split_ifs <;> fun_prop
  · by_cases h : i < n + 2
    · convert (isOpen_lt (continuous_const (y := (0 : ℝ)))
        (by fun_prop : Continuous fun p : StageParam G n => (p.1.1 ⟨i,h⟩ : ℝ))).inter
        (hU.preimage (by fun_prop : Continuous fun p : StageParam G n => p.1.2 ⟨i,h⟩)) using 1
      ext p
      change (∃ _ : 0 < ((dite _ _ _ : unitInterval) : ℝ), dite _ _ _ ∈ U) ↔ _
      simp [h]
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun p ⟨hp,_⟩ => hp.ne' ((stageQuotMap G n p).2 i (by omega))

lemma directIncl (G : Type) [TopologicalSpace G] (n : ℕ) :
    @Continuous _ _ (stageJoinTop G n) (milnorDirectLimitTop G) (stageIncl G n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

lemma finer (G : Type) [TopologicalSpace G] : milnorDirectLimitTop G ≤ milnorStrongTop G :=
  iSup_le fun n => continuous_iff_coinduced_le.mp (strongIncl G n)

lemma directHaus (G : Type) [TopologicalSpace G] [T2Space G] :
    @T2Space (MilnorEG G) (milnorDirectLimitTop G) :=
  t2Space_antitone (finer G) (haus G)

lemma inclInj (G : Type) (n : ℕ) : Function.Injective (stageIncl G n) :=
  fun _ _ h => Subtype.ext h

variable [CompactSpace G] [T2Space G]

instance stageHaus (G : Type) [TopologicalSpace G] [T2Space G] (n : ℕ) :
    T2Space (EGStage G n) :=
  @T2Space.of_injective_continuous _ _ _ (milnorStrongTop G) (haus G) _ (inclInj G n) (strongIncl G n)

lemma emb (τ : TopologicalSpace (MilnorEG G)) (h : T2Space (MilnorEG G)) (n : ℕ)
    (hc : Continuous (stageIncl G n)) : IsClosedEmbedding (stageIncl G n) :=
  hc.isClosedEmbedding (inclInj G n)

def shift {m n : ℕ} (h : m ≤ n) (x : EGStage G m) : EGStage G n :=
  ⟨x.1, fun i hi => x.2 i (by omega)⟩

lemma shiftEmb (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] {m n : ℕ} (h : m ≤ n) :
    IsClosedEmbedding (shift h : EGStage G m → EGStage G n) := by
  let := milnorStrongTop G
  have hc : Continuous (shift h : EGStage G m → EGStage G n) :=
    (emb _ (haus G) n (strongIncl G n)).isInducing.continuous_iff.mpr (strongIncl G m)
  exact hc.isClosedEmbedding fun _ _ e => inclInj G m (congrArg (stageIncl G n) e)

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
lemma cover (x : MilnorEG G) : ∃ n, x ∈ range (stageIncl G n) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep x
  exact ⟨r.bound, ⟨milnorMk r, fun i hi => r.supp i (by omega)⟩, rfl⟩

omit [T2Space G] in
lemma sigmaC {τ : TopologicalSpace (MilnorEG G)}
    (hc : ∀ n, @Continuous _ _ (stageJoinTop G n) τ (stageIncl G n)) :
    @SigmaCompactSpace (MilnorEG G) τ :=
  ⟨⟨_, fun n => isCompact_range (hc n), eq_univ_of_forall fun x => mem_iUnion.mpr (cover x)⟩⟩

omit [CompactSpace G] in
lemma strict (hG : Nonempty G) : milnorDirectLimitTop G ≠ milnorStrongTop G := by
  obtain ⟨g⟩ := hG
  let u (k : ℕ) : unitInterval :=
    ⟨1 / (k + 1), unitInterval.div_mem zero_le_one (by positivity) (by simp)⟩
  let e : MilnorRep G :=
    { t := fun i => if i = 0 then 1 else 0
      g := fun _ => g
      bound := 0
      supp := fun i hi => by simp [hi.ne']
      sum_eq_one := by simp }
  let a (k : ℕ) : MilnorRep G :=
    { t := fun i => if i = k+1 then u k else if i = 0 then unitInterval.symm (u k) else 0
      g := fun _ => g
      bound := k+1
      supp := fun i hi => by simp [hi.ne', show i ≠ 0 by omega]
      sum_eq_one := by simp [Finset.sum_range_succ', apply_ite Subtype.val] }
  let f (k : ℕ) := milnorMk (a k)
  have spike (k : ℕ) : 0 < (coordT (f k) (k+1) : ℝ) := by
    change 0 < ((a k).t (k+1) : ℝ)
    simp only [a, if_true]
    exact Nat.one_div_pos_of_nat
  have hc : @IsClosed _ (milnorDirectLimitTop G) (range f) := by
    rw [isClosed_iSup_iff]
    intro m
    rw [isClosed_coinduced]
    refine ((((finite_Iic m).image f).preimage (inclInj G m).injOn).subset ?_).isClosed
    rintro x ⟨k,hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra h
    exact (spike k).ne' (hk ▸ x.2 _ (by simp at h; omega))
  have ht (i : ℕ) : Tendsto (fun k => (a k).t i) atTop (𝓝 (e.t i)) := by
    by_cases h : i = 0
    · subst i
      have h0 : Tendsto u atTop (𝓝 0) :=
        tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [a,e,Function.comp_def] using (unitInterval.continuous_symm.tendsto 0).comp h0
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop i] with k hk
      simp [a,e,h,show i ≠ k+1 by omega]
  have hf : Tendsto f atTop (@nhds _ (milnorStrongTop G) (milnorMk e)) := by
    rw [tendsto_nhds_generateFrom_iff]
    rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,_,rfl⟩) he
    · exact ht i (hV.mem_nhds he)
    · obtain ⟨hp,hg⟩ := he
      filter_upwards [ht i ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hp)] with k hk
      exact ⟨hk,hg⟩
  intro heq
  rw [heq] at hc
  let _ := milnorStrongTop G
  obtain ⟨k,hk⟩ := hc.mem_of_tendsto hf (Eventually.of_forall mem_range_self)
  have hp : (0 : ℝ) < e.t (k+1) := by
    have := spike k
    rwa [hk] at this
  simp [e] at hp

lemma separate {X : Type} [TopologicalSpace X] [NormalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ Disjoint (closure U) (closure V) := by
  obtain ⟨U,hu,hku,hus⟩ := normal_exists_closure_subset hK hL.isOpen_compl hd.subset_compl_right
  obtain ⟨V,hv,hlv,hvt⟩ := normal_exists_closure_subset hL isClosed_closure.isOpen_compl
    (subset_compl_comm.mp hus)
  exact ⟨U,V,hu,hv,hku,hlv,subset_compl_iff_disjoint_left.mp hvt⟩

structure Pair (A B : Set (MilnorEG G)) (n : ℕ) where
  U : Set (EGStage G n)
  V : Set (EGStage G n)
  ou : IsOpen U
  ov : IsOpen V
  su : stageIncl G n ⁻¹' A ⊆ U
  sv : stageIncl G n ⁻¹' B ⊆ V
  dis : Disjoint (closure U) (closure V)

lemma unionOpen (W : ∀ n, Set (EGStage G n))
    (ho : ∀ n, IsOpen (W n)) (hs : Monotone fun n => stageIncl G n '' W n) :
    @IsOpen _ (milnorDirectLimitTop G) (⋃ n, stageIncl G n '' W n) := by
  rw [isOpen_iSup_iff]
  intro m
  rw [isOpen_coinduced, ← hs.iUnion_nat_add m, preimage_iUnion]
  refine isOpen_iUnion fun n => ?_
  change IsOpen (shift (Nat.le_add_left m n) ⁻¹' (stageIncl G _ ⁻¹' (stageIncl G _ '' W (n+m))))
  rw [preimage_image_eq _ (inclInj G _)]
  exact (ho _).preimage (shiftEmb G _).continuous

lemma normal (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] :
    @NormalSpace (MilnorEG G) (milnorDirectLimitTop G) := by
  let _ := milnorDirectLimitTop G
  constructor
  intro A B hA hB hd
  have ha (n : ℕ) := hA.preimage (directIncl G n)
  have hb (n : ℕ) := hB.preimage (directIncl G n)
  obtain ⟨U,V,hu,hv,hau,hbv,hd₀⟩ := separate (ha 0) (hb 0) (hd.preimage _)
  have step (n : ℕ) (p : Pair A B n) : ∃ q : Pair A B (n+1),
      stageStep G n '' p.U ⊆ q.U ∧ stageStep G n '' p.V ⊆ q.V := by
    have e := shiftEmb G n.le_succ
    have d : Disjoint (stageIncl G (n+1) ⁻¹' A ∪ stageStep G n '' closure p.U)
        (stageIncl G (n+1) ⁻¹' B ∪ stageStep G n '' closure p.V) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd.preimage _,
        disjoint_image_right.mpr (p.dis.mono_left (p.su.trans subset_closure))⟩,
        disjoint_union_right.mpr ⟨disjoint_image_left.mpr (p.dis.mono_right (p.sv.trans subset_closure)),
          disjoint_image_of_injective e.injective p.dis⟩⟩
    obtain ⟨S,T,hS,hT,hs,ht,hst⟩ := separate
      ((ha _).union (e.isClosedMap _ isClosed_closure))
      ((hb _).union (e.isClosedMap _ isClosed_closure)) d
    exact ⟨⟨S,T,hS,hT,subset_union_left.trans hs,subset_union_left.trans ht,hst⟩,
      (image_mono subset_closure).trans (subset_union_right.trans hs),
      (image_mono subset_closure).trans (subset_union_right.trans ht)⟩
  choose q hq using step
  let p : ∀ n, Pair A B n := Nat.rec ⟨U,V,hu,hv,hau,hbv,hd₀⟩ q
  have mono (W : ∀ n, Set (EGStage G n)) (h : ∀ n, stageStep G n '' W n ⊆ W (n+1)) :
      Monotone fun n => stageIncl G n '' W n := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h n (mem_image_of_mem _ hx), rfl⟩
  have su := mono (fun n => (p n).U) fun n => (hq n (p n)).1
  have sv := mono (fun n => (p n).V) fun n => (hq n (p n)).2
  refine ⟨_,_,unionOpen _ (fun n => (p n).ou) su, unionOpen _ (fun n => (p n).ov) sv, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n,y,rfl⟩ := cover x
    exact mem_iUnion.mpr ⟨n,y,(p n).su hx,rfl⟩
  · intro x hx
    obtain ⟨n,y,rfl⟩ := cover x
    exact mem_iUnion.mpr ⟨n,y,(p n).sv hx,rfl⟩
  · refine disjoint_left.mpr fun x h₁ h₂ => ?_
    obtain ⟨m,hm⟩ := mem_iUnion.mp h₁
    obtain ⟨n,hn⟩ := mem_iUnion.mp h₂
    obtain ⟨y,hy,rfl⟩ := su (le_max_left m n) hm
    obtain ⟨z,hz,h⟩ := sv (le_max_right m n) hn
    exact (p _).dis.le_bot ⟨subset_closure hy, subset_closure (inclInj G _ h ▸ hz)⟩

section Action
variable [Group G]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
lemma free (x : MilnorEG G) (h : G) (hx : milnorAct x h = x) : h = 1 := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep x
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (r.sum_eq_one.trans_ne one_ne_zero)
  replace hi := (r.t i).2.1.lt_of_ne' hi
  have key : ∀ y, y = milnorMk r → ∀ h', coordG y i h' = r.g i := by rintro _ rfl _; rfl
  have hm : r.g i * h = r.g i := key _ hx hi
  exact mul_eq_left.mp hm

omit [CompactSpace G] [T2Space G] in
lemma joint (hm : Continuous (fun p : G × G => p.1 * p.2)) :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (milnorStrongTop G) inferInstance)
      (milnorStrongTop G) (fun p : MilnorEG G × G => milnorAct p.1 p.2) := by
  let _ := milnorStrongTop G
  rw [continuous_generateFrom_iff]
  rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,hU,rfl⟩)
  · convert hV.preimage ((weight G i).comp continuous_fst) using 1
    ext ⟨x,h⟩
    obtain ⟨r,rfl⟩ := Quot.exists_rep x
    rfl
  · rw [isOpen_prod_iff]
    rintro x h ⟨hi,hg⟩
    obtain ⟨r,rfl⟩ := Quot.exists_rep x
    obtain ⟨V,W,hV,hW,hv,hw,hs⟩ := isOpen_prod_iff.mp (hU.preimage hm) (r.g i) h hg
    refine ⟨_,_,cylinder i V hV,hW,⟨hi,hv⟩,hw,?_⟩
    rintro ⟨y,k⟩ ⟨⟨hy,hy'⟩,hk⟩
    obtain ⟨s,rfl⟩ := Quot.exists_rep y
    exact ⟨hy,hs (mk_mem_prod hy' hk)⟩

lemma stageJoint (hm : Continuous (fun p : G × G => p.1 * p.2)) (n : ℕ) :
    Continuous (fun p : EGStage G n × G => stageAct n p.1 p.2) := by
  let _ := milnorStrongTop G
  exact (emb _ (haus G) n (strongIncl G n)).isInducing.continuous_iff.mpr
    ((joint hm).comp ((strongIncl G n).prodMap continuous_id))

lemma directAct (hm : Continuous (fun p : G × G => p.1 * p.2)) (h : G) :
    @Continuous _ _ (milnorDirectLimitTop G) (milnorDirectLimitTop G) (fun x => milnorAct x h) := by
  let _ := milnorDirectLimitTop G
  rw [continuous_iSup_dom]
  intro n
  rw [continuous_coinduced_dom]
  exact (directIncl G n).comp ((stageJoint hm n).comp (.prodMk_left h))

end Action

end JoinProof

open JoinProof

theorem OMA.solution : type_of% @OMA.S_mo_487516.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ n
    have e := shiftEmb G n.le_succ
    exact ⟨stageCompact G n, stageHaus G n, e.continuous, e.injective,
      e.isClosed_range, e.eq_induced.symm⟩
  · intro G _ _ _
    refine ⟨?_, weight G, cylinder, finer G, fun n => ⟨?_, ?_⟩, strict⟩
    · intro τ ht hg
      apply le_generateFrom
      rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,hU,rfl⟩)
      · exact hV.preimage (ht i)
      · exact hg i U hU
    · let _ := milnorStrongTop G
      exact (emb _ (haus G) n (strongIncl G n)).1.1.1.symm
    · let _ := milnorDirectLimitTop G
      exact (emb _ (directHaus G) n (directIncl G n)).1.1.1.symm
  · intro G _ _ _
    let _ := milnorDirectLimitTop G
    have h₂ := directHaus G
    have hn := JoinProof.normal G
    exact ⟨h₂, sigmaC (directIncl G), hn, inferInstance, haus G, sigmaC (strongIncl G)⟩
  · intro G _ _ _ _ hm
    refine ⟨Quot.ind fun r => Quot.sound ⟨fun _ => rfl, fun _ _ => mul_one _⟩,
      Quot.ind fun r h k => Quot.sound ⟨fun _ => rfl, fun _ _ => mul_assoc _ h k⟩, free, ?_,
      stageJoint hm⟩
    intro h
    let _ := milnorStrongTop G
    exact ⟨(joint hm).comp (.prodMk_left h), directAct hm h⟩

end
