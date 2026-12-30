import OMAStatements.S_mo_222327

namespace OMA.S_mo_222327

section Linear

variable {F ι V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {T : ι → Module.End F V} {χ : ι → F}

private def Factor (T : ι → Module.End F V) (χ : ι → F)
    (L M : Submodule F V) : Prop :=
  L < M ∧ ∀ i, ∀ v ∈ M, T i v - χ i • v ∈ L

-- 等变映射把子商送到非零子商，或在核中留下同一特征。
private theorem splitFactor {L M : Submodule F V} (h : Factor T χ L M)
    {S : ι → Module.End F W} (p : V →ₗ[F] W)
    (hp : ∀ i v, p (T i v) = S i (p v)) :
    Factor T χ (L ⊓ p.ker) (M ⊓ p.ker) ∨ Factor S χ (L.map p) (M.map p) := by
  by_cases hle : M.map p ≤ L.map p
  · left
    refine ⟨⟨inf_le_inf h.1.le le_rfl, ?_⟩, ?_⟩
    · intro hrev
      obtain ⟨x, hx, hxl⟩ := SetLike.exists_of_lt h.1
      obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (hle (Submodule.mem_map_of_mem hx))
      have hk : x - y ∈ p.ker := by
        rw [LinearMap.mem_ker, map_sub, he, sub_self]
      have hxy : x - y ∈ M ⊓ p.ker := ⟨M.sub_mem hx (h.1.le hy), hk⟩
      exact hxl (by simpa using L.add_mem (hrev hxy).1 hy)
    · intro i v hv
      refine ⟨h.2 i v hv.1, ?_⟩
      have hv0 : p v = 0 := hv.2
      change p (T i v - χ i • v) = 0
      rw [map_sub, hp, map_smul, hv0, map_zero, smul_zero, sub_zero]
  · right
    refine ⟨⟨Submodule.map_mono h.1.le, hle⟩, ?_⟩
    intro i w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    exact Submodule.mem_map.mpr
      ⟨_, h.2 i v hv, by rw [map_sub, hp, map_smul]⟩

-- 选取实现 χ 的最小上层 M。每个偏差算子的像落在 L 中，
-- 因而不可能承载这个特征。由核与像的二择性，整个 M 都在核中。
private theorem eigen_of_occurs [FiniteDimensional F V]
    (hc : ∀ i j, Commute (T i) (T j)) (h : Occurs T χ) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, T i v = χ i • v := by
  obtain ⟨L₀, M₀, h₀⟩ := h
  obtain ⟨M, ⟨L, hLM⟩, hmin⟩ := wellFounded_lt.has_min
    {N : Submodule F V | ∃ P, Factor T χ P N} ⟨M₀, L₀, h₀⟩
  obtain ⟨v, hv, hn⟩ := SetLike.exists_of_lt hLM.1
  refine ⟨v, fun e => hn (e.symm ▸ L.zero_mem), ?_⟩
  intro i
  let D : V →ₗ[F] V := T i - χ i • LinearMap.id
  have hD (j : ι) (w : V) : D (T j w) = T j (D w) := by
    change T i (T j w) - χ i • T j w = T j (T i w - χ i • w)
    have he : T i (T j w) = T j (T i w) := DFunLike.congr_fun (hc i j).eq w
    rw [map_sub, map_smul, he]
  rcases splitFactor hLM D hD with hk | him
  · have he : M ⊓ D.ker = M :=
      (show M ⊓ D.ker ≤ M from inf_le_left).eq_of_not_lt (hmin _ ⟨_, hk⟩)
    have hm : v ∈ M ⊓ D.ker := he.symm ▸ hv
    exact sub_eq_zero.mp (show D v = 0 from LinearMap.mem_ker.mp hm.2)
  · have hi : M.map D ≤ L := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
      exact hLM.2 i x hx
    exact (hmin _ ⟨_, him⟩ (lt_of_le_of_lt hi hLM.1)).elim

private theorem occurs_of_eigen {v : V} (hv : v ≠ 0)
    (he : ∀ i, T i v = χ i • v) : Occurs T χ := by
  refine ⟨⊥, Submodule.span F {v}, bot_lt_iff_ne_bot.mpr ?_, ?_⟩
  · exact fun h => hv (Submodule.span_singleton_eq_bot.mp h)
  · intro i x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, he, smul_comm a (χ i), sub_self]
    exact Submodule.zero_mem _

private theorem occurs_of_exact {A : Type} [AddCommGroup A] [Module F A]
    {P : ι → Module.End F A} {S : ι → Module.End F W}
    {j : A →ₗ[F] V} {δ : V →ₗ[F] W} (hex : Function.Exact j δ)
    (hj : ∀ i v, j (P i v) = T i (j v)) (hδ : ∀ i v, δ (T i v) = S i (δ v))
    (h : Occurs T χ) : Occurs P χ ∨ Occurs S χ := by
  obtain ⟨L, M, hLM⟩ := h
  rcases splitFactor (show Factor T χ L M from hLM) δ hδ with hk | him
  · left
    obtain ⟨v, hv, hn⟩ := SetLike.exists_of_lt hk.1
    obtain ⟨a, ha⟩ := (hex v).mp (LinearMap.mem_ker.mp hv.2)
    refine ⟨L.comap j, M.comap j, ⟨Submodule.comap_mono hLM.1.le, ?_⟩, ?_⟩
    · intro hle
      have hm : a ∈ M.comap j := Submodule.mem_comap.mpr (ha.symm ▸ hv.1)
      have hl : j a ∈ L := hle hm
      exact hn ⟨ha ▸ hl, hv.2⟩
    · intro i x hx
      rw [Submodule.mem_comap, map_sub, hj, map_smul]
      exact hLM.2 i _ hx
  · exact Or.inr ⟨_, _, him⟩

end Linear

section Cosets

variable {G F : Type} [Group G] [Field F] {Γ K : Subgroup G} {t : G}

private theorem mul_mem_double {k x : G} (hk : k ∈ K)
    (hx : x ∈ DoubleCoset.doubleCoset t K K) :
    k * x ∈ DoubleCoset.doubleCoset t K K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨k * a, K.mul_mem hk ha, b, hb, by simp only [mul_assoc]⟩

-- 左乘 k 将 R 中的陪集置换到 S 中。左乘 k⁻¹ 给出逆置换。
private theorem change_reps {R S : Finset G} (hR : IsReps K t R) (hS : IsReps K t S)
    (φ : DoubleCoset.Quotient (Γ : Set G) K → F) (g : G) {γ k : G}
    (hγ : γ ∈ Γ) (hk : k ∈ K) :
    (∑ r ∈ R, φ (DoubleCoset.mk Γ K (γ * g * k * r))) =
      ∑ s ∈ S, φ (DoubleCoset.mk Γ K (g * s)) := by
  have hf : ∀ r ∈ R, ∃ s ∈ S, s⁻¹ * (k * r) ∈ K :=
    fun r hr => (hS.2 _ (mul_mem_double hk (hR.1 r hr))).exists
  have hb : ∀ s ∈ S, ∃ r ∈ R, r⁻¹ * (k⁻¹ * s) ∈ K :=
    fun s hs => (hR.2 _ (mul_mem_double (K.inv_mem hk) (hS.1 s hs))).exists
  choose u hu hku using hf
  choose v hv hkv using hb
  refine Finset.sum_bij' u v hu hv ?_ ?_ ?_
  · intro r hr
    apply (hR.2 _ (mul_mem_double (K.inv_mem hk) (hS.1 _ (hu r hr)))).unique
    · exact ⟨hv _ (hu r hr), hkv _ (hu r hr)⟩
    · refine ⟨hr, ?_⟩
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using K.inv_mem (hku r hr)
  · intro s hs
    apply (hS.2 _ (mul_mem_double hk (hR.1 _ (hv s hs)))).unique
    · exact ⟨hu _ (hv s hs), hku _ (hv s hs)⟩
    · refine ⟨hs, ?_⟩
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using K.inv_mem (hkv s hs)
  · intro r hr
    apply congrArg φ
    symm
    exact (DoubleCoset.eq Γ K _ _).mpr
      ⟨γ, hγ, _, hku r hr, by simp only [mul_assoc, mul_inv_cancel_left]⟩

end Cosets

end OMA.S_mo_222327

open OMA.S_mo_222327

theorem OMA.solution : type_of% @OMA.S_mo_222327.main := by
  intro F ι G instF instG Γ K instFin t R hR Tss hc χ forms
  have hiff : Occurs Tss χ ↔ forms := by
    constructor
    · intro h
      obtain ⟨φ, hφ, he⟩ := eigen_of_occurs hc h
      refine ⟨fun g => φ (DoubleCoset.mk Γ K g), ?_, ?_, ?_⟩
      · intro hz
        apply hφ
        funext x
        have hx : φ (DoubleCoset.mk Γ K x.out) = 0 := congrFun hz x.out
        rwa [DoubleCoset.out_eq'] at hx
      · intro g γ hγ k hk
        exact congrArg φ ((DoubleCoset.eq Γ K _ _).mpr ⟨γ, hγ, k, hk, rfl⟩).symm
      · intro i S hS g
        obtain ⟨γ, k, hγ, hk, hg⟩ := DoubleCoset.mk_out_eq_mul Γ K g
        have hx := congrFun (he i) (DoubleCoset.mk Γ K g)
        change (∑ r ∈ R i, φ (DoubleCoset.mk Γ K ((DoubleCoset.mk Γ K g).out * r))) =
          χ i * φ (DoubleCoset.mk Γ K g) at hx
        rw [hg, change_reps (hR i) hS φ g hγ hk] at hx
        exact hx
    · rintro ⟨f, hf, hinv, he⟩
      let φ : DoubleCoset.Quotient (Γ : Set G) K → F := fun x => f x.out
      have hmk (g : G) : φ (DoubleCoset.mk Γ K g) = f g := by
        obtain ⟨γ, k, hγ, hk, hg⟩ := DoubleCoset.mk_out_eq_mul Γ K g
        change f (DoubleCoset.mk Γ K g).out = f g
        rw [hg, hinv g γ hγ k hk]
      have hφ : φ ≠ 0 := by
        intro hz
        apply hf
        funext g
        exact (hmk g).symm.trans (congrFun hz _)
      apply occurs_of_eigen hφ
      intro i
      funext x
      change (∑ r ∈ R i, φ (DoubleCoset.mk Γ K (x.out * r))) = χ i * f x.out
      simp_rw [hmk]
      exact he i (R i) (hR i) x.out
  refine ⟨hiff, ?_⟩
  intro A B instA modA finA instB modB Tfull Tord j δ hex hfull hj hδ hord
  exact (occurs_of_exact hex hj hδ hord).imp (eigen_of_occurs hfull) hiff.mp
