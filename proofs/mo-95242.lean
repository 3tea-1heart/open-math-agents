import OMAStatements.S_mo_95242

open OMA.S_mo_95242
open Filter Topology

namespace TropicalModification

variable {n : ℕ} {s : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℝ}
  {m k : Fin n → ℤ} {x : Fin n → ℝ}

private lemma continuous_monomial (c : (Fin n → ℤ) → ℝ) (m : Fin n → ℤ) :
    Continuous (monomial c m) := by
  unfold monomial
  fun_prop

private lemma continuous_polynomial (hs : s.Nonempty) (c : (Fin n → ℤ) → ℝ) :
    Continuous (polynomial s hs c) :=
  Continuous.finset_sup'_apply (f := monomial c) hs fun m _ => continuous_monomial c m

private lemma strict_near
    (h : ∀ k ∈ s, k ≠ m → monomial c k x < monomial c m x) :
    ∀ᶠ y in 𝓝 x, ∀ k ∈ s, k ≠ m → monomial c k y < monomial c m y := by
  apply (eventually_all_finset s).2
  intro k hk
  by_cases hkm : k = m
  · exact Eventually.of_forall fun _ hne => (hne hkm).elim
  · have hlt := (continuous_monomial c k).continuousAt.eventually_lt
      (continuous_monomial c m).continuousAt (h k hk hkm)
    exact hlt.mono fun _ hy _ => hy

private lemma poly_eq (hs : s.Nonempty) (hm : m ∈ s)
    (h : ∀ k ∈ s, k ≠ m → monomial c k x < monomial c m x) :
    polynomial s hs c x = monomial c m x := by
  refine le_antisymm (Finset.sup'_le hs _ ?_) (Finset.le_sup' (fun k => monomial c k x) hm)
  intro k hk
  by_cases he : k = m
  · subst k
    exact le_rfl
  · exact (h k hk he).le

-- 沿第 i 个坐标方向移动，斜率恰为 m i。
private lemma shift (c : (Fin n → ℤ) → ℝ) (m : Fin n → ℤ) (x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    monomial c m (x + t • Pi.single i (1 : ℝ)) = monomial c m x + (m i : ℝ) * t := by
  simp [monomial, Pi.single_apply, mul_add, Finset.sum_add_distrib, ← add_assoc]

private lemma dense_ne (c : (Fin n → ℤ) → ℝ) (hmk : m ≠ k) :
    Dense {x | monomial c m x ≠ monomial c k x} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hmk
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  by_cases he : monomial c m x = monomial c k x
  · have hc : Continuous (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) := by fun_prop
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • Pi.single i (1 : ℝ) ∈ U :=
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx))
    obtain ⟨t, ht, hy⟩ := hnear.exists_gt
    refine ⟨_, hy, ?_⟩
    change monomial c m (x + t • Pi.single i (1 : ℝ)) ≠ monomial c k _
    rw [shift, shift, he]
    exact fun h => hi (Int.cast_injective (mul_right_cancel₀ ht.ne' (add_left_cancel h)))
  · exact ⟨x, hx, he⟩

-- 同时避开所有两项相等的超平面，此时最大项必然唯一。
private lemma dense_regular (hs : s.Nonempty) (c : (Fin n → ℤ) → ℝ) :
    Dense (regular s c) := by
  let A := fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
    {x | monomial c p.1 x ≠ monomial c p.2 x}
  have hd : Dense (⋂ p ∈ (s.offDiag : Set _), A p) :=
    dense_biInter_of_isOpen
      (fun p _ => isOpen_ne_fun (continuous_monomial c p.1) (continuous_monomial c p.2))
      s.offDiag.finite_toSet.countable
      (fun _ hp => dense_ne c (Finset.mem_offDiag.mp hp).2.2)
  refine hd.mono ?_
  intro x hx
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun m => monomial c m x) hs
  refine ⟨m, hm, fun k hk hne => lt_of_le_of_ne (hmax k hk) ?_⟩
  exact Set.mem_iInter₂.mp hx (k, m) (Finset.mem_offDiag.mpr ⟨hk, hm, hne⟩)

private lemma local_inverse (hs : s.Nonempty) (hx : x ∈ regular s c) :
    ∃ m ∈ s, ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      (y, t) ∈ modification s hs c ↔ t = monomial c m y := by
  obtain ⟨m, hm, h⟩ := hx
  refine ⟨m, hm, (strict_near h).mono ?_⟩
  intro y hy t
  have hr : y ∈ regular s c := ⟨m, hm, hy⟩
  simp [modification, hr, poly_eq hs hm hy]

-- 若每一点都有唯一最大项，则使某个固定项最大的区域既开又闭。
-- 由连通性，原点的最大项处处严格占优，但任意两个不同斜率的项都有相等点。
private lemma singleton_of_regular (hs : s.Nonempty) (h : ∀ x, x ∈ regular s c) :
    s.card = 1 := by
  obtain ⟨m, hm, h0⟩ := h 0
  let W : Set (Fin n → ℝ) := {x | ∀ k ∈ s, k ≠ m → monomial c k x < monomial c m x}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun _ hx => strict_near hx
  have he : W = {x | polynomial s hs c x = monomial c m x} := by
    ext x
    refine ⟨fun hx => poly_eq hs hm hx, ?_⟩
    intro hx
    change polynomial s hs c x = monomial c m x at hx
    obtain ⟨k, hk, hmax⟩ := h x
    have hkm : k = m := by
      by_contra hne
      exact (hmax m hm (Ne.symm hne)).ne (hx.symm.trans (poly_eq hs hk hmax))
    subst k
    exact hmax
  have hc : IsClosed W := he.symm ▸
    isClosed_eq (continuous_polynomial hs c) (continuous_monomial c m)
  have hw : W = Set.univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, h0⟩
  refine Finset.card_eq_one_iff_existsUnique.mpr ⟨m, hm, ?_⟩
  intro k hk
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hd : (k i : ℝ) - (m i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
  let t := (monomial c m 0 - monomial c k 0) / ((k i : ℝ) - (m i : ℝ))
  have ht : ((k i : ℝ) - (m i : ℝ)) * t = monomial c m 0 - monomial c k 0 :=
    mul_div_cancel₀ _ hd
  have hy : (0 : Fin n → ℝ) + t • Pi.single i (1 : ℝ) ∈ W := hw.symm ▸ Set.mem_univ _
  have hlt := hy k hk hne
  rw [shift, shift] at hlt
  linarith

-- 射线除去顶点后形成相对开集。任意稠密开集都必须包含某条射线上的两个点。
private lemma regular_of_dense_inj (hs : s.Nonempty) (V : Set (modification s hs c))
    (ho : IsOpen V) (hd : Dense V) (hinj : Set.InjOn (fun p => p.val.1) V) :
    ∀ x, x ∈ regular s c := by
  intro x
  by_contra hx
  let B : Set (modification s hs c) := {p | p.val.2 < polynomial s hs c p.val.1}
  have hB : IsOpen B :=
    isOpen_lt continuous_subtype_val.snd
      ((continuous_polynomial hs c).comp continuous_subtype_val.fst)
  have hne : B.Nonempty := by
    have hl : polynomial s hs c x - 1 < polynomial s hs c x := sub_one_lt _
    exact ⟨⟨(x, polynomial s hs c x - 1), Or.inr ⟨hl, hx⟩⟩, hl⟩
  obtain ⟨p, hp, hpB⟩ := hd.exists_mem_open hB hne
  change p.val.2 < polynomial s hs c p.val.1 at hpB
  have hbad : p.val.1 ∉ regular s c := (p.property.resolve_left hpB.ne).2
  obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp ho
  have hnear : ∀ᶠ t in 𝓝 p.val.2, (p.val.1, t) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hu.mem_nhds hp)
  obtain ⟨t, ht, hU⟩ := hnear.exists_lt
  let q : modification s hs c := ⟨(p.val.1, t), Or.inr ⟨ht.trans hpB, hbad⟩⟩
  have he : q = p := hinj (show q.val ∈ U from hU) hp rfl
  exact ht.ne (congrArg (fun z : modification s hs c => z.val.2) he)

private lemma inj_of_singleton (hs : s.Nonempty) (c : (Fin n → ℤ) → ℝ)
    (h : s.card = 1) : Function.Injective (fun p : modification s hs c => p.val.1) := by
  obtain ⟨m, hm, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp h
  have hr : ∀ x, x ∈ regular s c :=
    fun _ => ⟨m, hm, fun k hk hne => (hne (hu k hk)).elim⟩
  have graph (p : modification s hs c) : p.val.2 = polynomial s hs c p.val.1 :=
    p.property.resolve_right fun hp => hp.2 (hr _)
  intro p q he
  change p.val.1 = q.val.1 at he
  exact Subtype.ext (Prod.ext he (by rw [graph p, graph q, he]))

end TropicalModification

open TropicalModification

theorem OMA.solution : type_of% @OMA.S_mo_95242.main := by
  intro n s hs c
  refine ⟨?_, dense_regular hs c, fun _ hx => local_inverse hs hx, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨m, hm, h⟩
    exact (strict_near h).mono fun _ hy => ⟨m, hm, hy⟩
  · constructor
    · rintro ⟨V, ho, hd, hinj⟩
      exact singleton_of_regular hs (regular_of_dense_inj hs V ho hd hinj)
    · intro h
      exact ⟨Set.univ, isOpen_univ, dense_univ, (inj_of_singleton hs c h).injOn⟩
