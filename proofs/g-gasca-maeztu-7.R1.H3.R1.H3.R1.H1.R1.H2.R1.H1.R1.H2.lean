import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Real-to-rational lift and extra-intercept disjointness

First shows that in any real realization `(X, Y, c, t, P, S)`, the two extra
intercepts of matching `h` cannot be extra for any other matching `k ≠ h`, using
the invariance of the first and second power sums of `u h i = t * X i + Y (P h i)`.
Then builds a `ℚ`-linear projection `φ : ℝ →+ ℚ` preserving all equalities and
strict inequalities on the finite set of coordinates and sums, via a finite basis
of their `ℚ`-span and rational approximation of the basis elements.
-/

namespace GascaMaeztuH2Lift
open Finset
open scoped Classical

private lemma no_shared_extra_real (X Y : Fin 7 → ℝ) (c : Fin 6 → ℝ) (t : ℝ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (hc : Function.Injective c)
    (hS_eq : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (hmiss : ∀ h j, (∃ i, t * X i + Y (P h i) = c j) ↔ j ≠ h) :
    let u := fun h i => t * X i + Y (P h i)
    let extra := fun h z => (∃ i, u h i = z) ∧
      ((∀ j, c j ≠ z) ∨ ∃ i j, i ≠ j ∧ u h i = z ∧ u h j = z)
    ∀ h k, h ≠ k → ∀ z, extra h z → extra k z → False := by
  intro u extra h k hhk z hzh hzk
  have hXY_const (m : Fin 6) : ∑ i : Fin 7, X i * Y (P m i) = ∑ i : Fin 7, X i * Y i := by
    have hsq : ∑ i : Fin 7, (X i + Y (P m i)) ^ 2 = ∑ i : Fin 7, (X i + Y i) ^ 2 := by
      calc ∑ i : Fin 7, (X i + Y (P m i)) ^ 2
          = ∑ i : Fin 7, (X (S m i) + Y (S m i)) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => by rw [hS_eq m i])
        _ = ∑ i : Fin 7, (X i + Y i) ^ 2 :=
            Equiv.sum_comp (S m) (fun i => (X i + Y i) ^ 2)
    have hexp_m : ∑ i : Fin 7, (X i + Y (P m i)) ^ 2 =
        (∑ i : Fin 7, (X i) ^ 2) + 2 * (∑ i : Fin 7, X i * Y (P m i)) +
        ∑ i : Fin 7, (Y (P m i)) ^ 2 := by
      have hpt : ∀ i : Fin 7, (X i + Y (P m i)) ^ 2 =
          (X i) ^ 2 + 2 * (X i * Y (P m i)) + (Y (P m i)) ^ 2 := fun i => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hexp_0 : ∑ i : Fin 7, (X i + Y i) ^ 2 =
        (∑ i : Fin 7, (X i) ^ 2) + 2 * (∑ i : Fin 7, X i * Y i) +
        ∑ i : Fin 7, (Y i) ^ 2 := by
      have hpt : ∀ i : Fin 7, (X i + Y i) ^ 2 =
          (X i) ^ 2 + 2 * (X i * Y i) + (Y i) ^ 2 := fun i => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hY2 : ∑ i : Fin 7, (Y (P m i)) ^ 2 = ∑ i : Fin 7, (Y i) ^ 2 :=
      Equiv.sum_comp (P m) (fun i => (Y i) ^ 2)
    linarith
  let S₁ : ℝ := t * (∑ i : Fin 7, X i) + ∑ i : Fin 7, Y i
  let S₂ : ℝ := t ^ 2 * (∑ i : Fin 7, (X i) ^ 2) +
      2 * t * (∑ i : Fin 7, X i * Y i) + ∑ i : Fin 7, (Y i) ^ 2
  have hu1 (m : Fin 6) : ∑ i : Fin 7, u m i = S₁ := by
    dsimp only [u, S₁]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp (P m) Y]
  have hu2 (m : Fin 6) : ∑ i : Fin 7, (u m i) ^ 2 = S₂ := by
    have hpt : ∀ i : Fin 7, (u m i) ^ 2 =
        t ^ 2 * (X i) ^ 2 + 2 * t * (X i * Y (P m i)) + (Y (P m i)) ^ 2 := fun i => by
      dsimp only [u]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hXY_const m, Equiv.sum_comp (P m) (fun i => (Y i) ^ 2)]
  have hextra_pair (m : Fin 6) (hm : extra m z) :
      ∃ e : ℝ, e ≠ c m ∧
        z + e + (∑ j : Fin 6, c j) - c m = S₁ ∧
        z ^ 2 + e ^ 2 + (∑ j : Fin 6, (c j) ^ 2) - (c m) ^ 2 = S₂ := by
    let Jc : Finset (Fin 6) := Finset.univ.erase m
    have hJc_card : Jc.card = 5 := by simp [Jc]
    let φ : Fin 6 → Fin 7 := fun j =>
      if hj : j ≠ m then Classical.choose ((hmiss m j).mpr hj) else 0
    have hφ_val : ∀ j ∈ Jc, u m (φ j) = c j := by
      intro j hj
      have hne : j ≠ m := Finset.ne_of_mem_erase hj
      simp only [φ, dif_pos hne]
      exact Classical.choose_spec ((hmiss m j).mpr hne)
    have hφ_inj : Set.InjOn φ ↑Jc := by
      intro j₁ hj₁ j₂ hj₂ hEq
      apply hc
      rw [← hφ_val j₁ hj₁, ← hφ_val j₂ hj₂, hEq]
    let K : Finset (Fin 7) := Jc.image φ
    have hK_card : K.card = 5 := by
      rw [Finset.card_image_of_injOn hφ_inj, hJc_card]
    let rem : Finset (Fin 7) := Finset.univ \ K
    have hrem_union : rem ∪ K = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ K)
    have hrem_disj : Disjoint rem K := disjoint_sdiff_self_left
    have hrem_card : rem.card = 2 := by
      have hc' := Finset.card_union_of_disjoint hrem_disj
      rw [hrem_union, Finset.card_univ, Fintype.card_fin, hK_card] at hc'
      omega
    have ha_ex : ∃ a ∈ rem, u m a = z := by
      rcases hm with ⟨⟨i₀, hi₀⟩, hnc | ⟨i₁, i₂, hne12, hi₁, hi₂⟩⟩
      · refine ⟨i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hi₀⟩
        intro hmem
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
        exact hnc j ((hφ_val j hj).symm.trans hi₀)
      · by_cases h1 : i₁ ∈ K
        · obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.mem_image.mp h1
          refine ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hi₂⟩
          intro h2
          obtain ⟨j₂, hj₂, hj₂_eq⟩ := Finset.mem_image.mp h2
          have hcj : c j₁ = c j₂ := by
            rw [← hφ_val j₁ hj₁, ← hφ_val j₂ hj₂, hj₁_eq, hj₂_eq, hi₁, hi₂]
          have hj12 : j₁ = j₂ := hc hcj
          exact hne12 (hj₁_eq.symm.trans (by rw [hj12, hj₂_eq]))
        · exact ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, hi₁⟩
    obtain ⟨a, ha_rem, ha_val⟩ := ha_ex
    have herase_card : (rem.erase a).card = 1 := by
      rw [Finset.card_erase_of_mem ha_rem, hrem_card]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp herase_card
    have hb_mem : b ∈ rem.erase a := hb_eq ▸ Finset.mem_singleton_self b
    have hsum_F (F : ℝ → ℝ) :
        ∑ i : Fin 7, F (u m i) =
          F z + F (u m b) + (∑ j : Fin 6, F (c j)) - F (c m) := by
      have hrem_sum : ∑ i ∈ rem, F (u m i) = F z + F (u m b) := by
        have h1 := (Finset.add_sum_erase rem (fun i => F (u m i)) ha_rem).symm
        rw [h1, hb_eq, Finset.sum_singleton, ha_val]
      have hK_sum : ∑ i ∈ K, F (u m i) = ∑ j ∈ Jc, F (c j) := by
        rw [Finset.sum_image hφ_inj]
        exact Finset.sum_congr rfl (fun j hj => by rw [hφ_val j hj])
      have hJc_sum : F (c m) + ∑ j ∈ Jc, F (c j) = ∑ j : Fin 6, F (c j) :=
        Finset.add_sum_erase Finset.univ (fun j => F (c j)) (Finset.mem_univ m)
      have hall : ∑ i : Fin 7, F (u m i) =
          (∑ i ∈ rem, F (u m i)) + ∑ i ∈ K, F (u m i) := by
        rw [← Finset.sum_union hrem_disj, hrem_union]
      linarith
    refine ⟨u m b, ?_, ?_, ?_⟩
    · intro heq
      exact ((hmiss m m).mp ⟨b, heq⟩) rfl
    · have := hsum_F id
      dsimp only [id] at this
      rw [hu1 m] at this
      linarith
    · have := hsum_F (fun x => x ^ 2)
      rw [hu2 m] at this
      linarith
  obtain ⟨eh, heh_ne, hh1, hh2⟩ := hextra_pair h hzh
  obtain ⟨ek, hek_ne, hk1, hk2⟩ := hextra_pair k hzk
  let K₁ : ℝ := S₁ - ∑ j : Fin 6, c j
  have heh_eq : eh = K₁ + c h - z := by dsimp only [K₁]; linarith
  have hek_eq : ek = K₁ + c k - z := by dsimp only [K₁]; linarith
  have hsq_diff : (z ^ 2 + eh ^ 2 - (c h) ^ 2) - (z ^ 2 + ek ^ 2 - (c k) ^ 2) = 0 := by linarith
  rw [heh_eq, hek_eq] at hsq_diff
  have hprod : 2 * (K₁ - z) * (c h - c k) = 0 := by
    have hid : 2 * (K₁ - z) * (c h - c k) =
        (z ^ 2 + (K₁ + c h - z) ^ 2 - (c h) ^ 2) -
        (z ^ 2 + (K₁ + c k - z) ^ 2 - (c k) ^ 2) := by ring
    linarith
  rcases mul_eq_zero.mp hprod with h2 | hchk
  · rcases mul_eq_zero.mp h2 with h20 | hKz
    · norm_num at h20
    · have hzK : z = K₁ := by linarith
      exact heh_ne (by linarith)
  · exact hhk (hc (sub_eq_zero.mp hchk))

private lemma exists_rat_hom_preserving_order (F : Finset ℝ) :
    ∃ φ : ℝ →+ ℚ, ∀ x ∈ F, ∀ y ∈ F, (x = y ↔ φ x = φ y) ∧ (x < y ↔ φ x < φ y) := by
  let E : Submodule ℚ ℝ := Submodule.span ℚ (F : Set ℝ)
  have : Module.Finite ℚ E := Module.Finite.span_of_finite ℚ F.finite_toSet
  let n : ℕ := Module.finrank ℚ E
  let b : Module.Basis (Fin n) ℚ E := Module.finBasis ℚ E
  have hmemE : ∀ x ∈ F, x ∈ E := fun x hx => Submodule.subset_span hx
  let P : Finset (ℝ × ℝ) := (F ×ˢ F).filter (fun p => p.1 < p.2)
  have hsubE : ∀ p ∈ P, p.2 - p.1 ∈ E := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have h1 := (Finset.mem_product.mp hmem).1
    have h2 := (Finset.mem_product.mp hmem).2
    exact E.sub_mem (hmemE p.2 h2) (hmemE p.1 h1)
  have hφE_ex : ∃ φE : E →ₗ[ℚ] ℚ, ∀ (x : ℝ) (hx : x ∈ F) (y : ℝ) (hy : y ∈ F), x < y →
      φE ⟨x, hmemE x hx⟩ < φE ⟨y, hmemE y hy⟩ := by
    by_cases hP : P.Nonempty
    · let M : E → ℝ := fun v => ∑ k : Fin n, |(b.repr v k : ℝ)|
      have hM_nonneg : ∀ v : E, 0 ≤ M v := fun v =>
        Finset.sum_nonneg (fun k _ => abs_nonneg _)
      let D : Finset E := P.attach.image (fun p => ⟨p.1.2 - p.1.1, hsubE p.1 p.2⟩)
      have hD_ne : D.Nonempty := by
        obtain ⟨p, hp⟩ := hP
        exact ⟨⟨p.2 - p.1, hsubE p hp⟩, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
      let M_max : ℝ := 1 + ∑ v ∈ D, M v
      have hM_max_pos : 0 < M_max := by
        have hsum_nn : 0 ≤ ∑ v ∈ D, M v := Finset.sum_nonneg (fun v _ => hM_nonneg v)
        linarith
      have hM_le : ∀ v ∈ D, M v ≤ M_max := by
        intro v hv
        have h1 : M v ≤ ∑ w ∈ D, M w := Finset.single_le_sum (fun w _ => hM_nonneg w) hv
        linarith
      let vals : Finset ℝ := D.image (fun v : E => (v : ℝ))
      have hvals_ne : vals.Nonempty := hD_ne.image _
      let m_min : ℝ := vals.min' hvals_ne
      have hm_pos : 0 < m_min := by
        have hmin_mem : m_min ∈ vals := Finset.min'_mem vals hvals_ne
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hmin_mem
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hv
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        change p.2 - p.1 = m_min at hveq
        linarith
      have hm_le : ∀ v ∈ D, m_min ≤ (v : ℝ) := fun v hv =>
        Finset.min'_le vals (v : ℝ) (Finset.mem_image_of_mem _ hv)
      let δ : ℝ := m_min / (2 * M_max)
      have hδ_pos : 0 < δ := div_pos hm_pos (by linarith)
      have hq_ex : ∀ k : Fin n, ∃ q : ℚ, (b k : ℝ) - δ < (q : ℝ) ∧ (q : ℝ) < (b k : ℝ) + δ :=
        fun k => exists_rat_btwn (by linarith)
      let q : Fin n → ℚ := fun k => Classical.choose (hq_ex k)
      have hq_abs (k : Fin n) : |(q k : ℝ) - (b k : ℝ)| ≤ δ := by
        have hsp := Classical.choose_spec (hq_ex k)
        exact (abs_le.mpr ⟨by linarith, by linarith⟩)
      let φE : E →ₗ[ℚ] ℚ :=
        { toFun := fun v => ∑ k : Fin n, b.repr v k * q k
          map_add' := fun u v => by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
              ← Finset.mul_sum, RingHom.id_apply] }
      have hφE_val (v : E) : (φE v : ℝ) = ∑ k : Fin n, (b.repr v k : ℝ) * (q k : ℝ) := by
        change ((∑ k : Fin n, b.repr v k * q k : ℚ) : ℝ) = _
        push_cast
        rfl
      have hcoe_val (v : E) : (v : ℝ) = ∑ k : Fin n, (b.repr v k : ℝ) * (b k : ℝ) := by
        have h1 := congrArg (fun w : E => (w : ℝ)) (b.sum_repr v).symm
        rw [h1]
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Rat.smul_def]
      refine ⟨φE, fun x hx y hy hxy => ?_⟩
      have hp_mem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
      let v : E := ⟨y - x, hsubE (x, y) hp_mem⟩
      have hvD : v ∈ D := Finset.mem_image.mpr ⟨⟨(x, y), hp_mem⟩, Finset.mem_attach _ _, rfl⟩
      have hdiff_bound : |(φE v : ℝ) - (v : ℝ)| ≤ m_min / 2 := by
        have hsub_eq : (φE v : ℝ) - (v : ℝ) =
            ∑ k : Fin n, (b.repr v k : ℝ) * ((q k : ℝ) - (b k : ℝ)) := by
          rw [hφE_val v, hcoe_val v, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [hsub_eq]
        calc |∑ k : Fin n, (b.repr v k : ℝ) * ((q k : ℝ) - (b k : ℝ))|
            ≤ ∑ k : Fin n, |(b.repr v k : ℝ) * ((q k : ℝ) - (b k : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin n, |(b.repr v k : ℝ)| * |(q k : ℝ) - (b k : ℝ)| :=
              Finset.sum_congr rfl (fun k _ => abs_mul _ _)
          _ ≤ ∑ k : Fin n, |(b.repr v k : ℝ)| * δ :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hq_abs k) (abs_nonneg _))
          _ = M v * δ := by rw [← Finset.sum_mul]
          _ ≤ M_max * δ := mul_le_mul_of_nonneg_right (hM_le v hvD) hδ_pos.le
          _ = m_min / 2 := by
              dsimp only [δ]
              have hM_ne : M_max ≠ 0 := hM_max_pos.ne'
              field_simp [hM_ne]
      have hv_ge : m_min ≤ (v : ℝ) := hm_le v hvD
      have hφ_pos_R : 0 < (φE v : ℝ) := by
        have habs := (abs_le.mp hdiff_bound).1
        linarith
      have hφ_pos : 0 < φE v := Rat.cast_pos.mp hφ_pos_R
      have hv_eq : v = ⟨y, hmemE y hy⟩ - ⟨x, hmemE x hx⟩ := rfl
      rw [hv_eq, map_sub] at hφ_pos
      exact sub_pos.mp hφ_pos
    · refine ⟨0, fun x hx y hy hxy => ?_⟩
      exfalso
      exact hP ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩
  obtain ⟨φE, hφE_lt⟩ := hφE_ex
  obtain ⟨E', hcompl⟩ := Submodule.exists_isCompl E
  let proj : ℝ →ₗ[ℚ] E := E.projectionOnto E' hcompl
  let φ : ℝ →+ ℚ := (φE.comp proj).toAddMonoidHom
  have hφ_on (x : ℝ) (hx : x ∈ F) : φ x = φE ⟨x, hmemE x hx⟩ := by
    change φE (proj x) = φE ⟨x, hmemE x hx⟩
    have hp : proj x = ⟨x, hmemE x hx⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨x, hmemE x hx⟩
    rw [hp]
  have hlt_imp : ∀ x ∈ F, ∀ y ∈ F, x < y → φ x < φ y := by
    intro x hx y hy hxy
    rw [hφ_on x hx, hφ_on y hy]
    exact hφE_lt x hx y hy hxy
  refine ⟨φ, fun x hx y hy => ?_⟩
  constructor
  · constructor
    · intro h; rw [h]
    · intro h
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd h (hlt_imp x hx y hy hlt).ne
      · exact heq
      · exact absurd h.symm (hlt_imp y hy x hx hgt).ne
  · constructor
    · exact hlt_imp x hx y hy
    · intro h
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact hlt
      · subst heq; exact absurd h (lt_irrefl _)
      · exact absurd (lt_trans h (hlt_imp y hy x hx hgt)) (lt_irrefl _)

private lemma twin_from_scale (φ : ℝ →+ ℚ) (F : Finset ℝ)
    (hφ : ∀ x ∈ F, ∀ y ∈ F, (x = y ↔ φ x = φ y) ∧ (x < y ↔ φ x < φ y))
    (A : Fin 7 → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hA : ∀ i : Fin 7, A i ∈ F) (hB : ∀ i : Fin 7, t * A i ∈ F) :
    ∀ i j : Fin 7,
      (φ (A i) = φ (A j) ↔ φ (t * A i) = φ (t * A j)) ∧
      (φ (A i) < φ (A j) →
        (decide (0 < t) = true → φ (t * A i) < φ (t * A j)) ∧
        (decide (0 < t) = false → φ (t * A j) < φ (t * A i))) := by
  intro i j
  constructor
  · rw [← (hφ _ (hA i) _ (hA j)).1, ← (hφ _ (hB i) _ (hB j)).1]
    constructor
    · intro h; rw [h]
    · exact mul_left_cancel₀ ht
  · intro hlt
    have hltR : A i < A j := (hφ _ (hA i) _ (hA j)).2.mpr hlt
    constructor
    · intro hpos
      have ht_pos : 0 < t := of_decide_eq_true hpos
      exact (hφ _ (hB i) _ (hB j)).2.mp (mul_lt_mul_of_pos_left hltR ht_pos)
    · intro hneg
      have ht_le : ¬ (0 < t) := of_decide_eq_false hneg
      have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp ht_le) ht
      exact (hφ _ (hB j) _ (hB i)).2.mp (mul_lt_mul_of_neg_left hltR ht_neg)

private theorem main_impl : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨X, Y, c, t, P, S, hX, hY, hc, ht0, ht1, hP0, hS0, hcard6, hS_eq, hmiss, hnofix⟩
  let Zr : Fin 7 → ℝ := fun i => t * X i
  let Wr : Fin 7 → ℝ := fun i => t * Y i
  let ur : Fin 6 → Fin 7 → ℝ := fun h i => Zr i + Y (P h i)
  let F : Finset ℝ :=
    (Finset.univ.image X) ∪
    (Finset.univ.image Y) ∪
    (Finset.univ.image Zr) ∪
    (Finset.univ.image Wr) ∪
    (Finset.univ.image (fun i => X i + Y i)) ∪
    (Finset.univ.image (fun i => Zr i + Wr i)) ∪
    (Finset.univ.image (fun i => X i - Zr i)) ∪
    (Finset.univ.image c) ∪
    ((Finset.univ : Finset (Fin 6 × Fin 7)).image (fun p => ur p.1 p.2))
  have hFX (i : Fin 7) : X i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))))))
  have hFY (i : Fin 7) : Y i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))))
  have hFZr (i : Fin 7) : Zr i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))))
  have hFWr (i : Fin 7) : Wr i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
  have hFXY (i : Fin 7) : X i + Y i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
  have hFZW (i : Fin 7) : Zr i + Wr i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hFXZ (i : Fin 7) : X i - Zr i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  have hFc (j : Fin 6) : c j ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨j, rfl⟩)
  have hFur (h : Fin 6) (i : Fin 7) : ur h i ∈ F := by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(h, i), rfl⟩
  obtain ⟨φ, hφ⟩ := exists_rat_hom_preserving_order F
  let Xq : Fin 7 → ℚ := fun i => φ (X i)
  let Yq : Fin 7 → ℚ := fun i => φ (Y i)
  let Zq : Fin 7 → ℚ := fun i => φ (Zr i)
  let Wq : Fin 7 → ℚ := fun i => φ (Wr i)
  let cq : Fin 6 → ℚ := fun j => φ (c j)
  let pos : Bool := decide (0 < t)
  have hXq_inj : Function.Injective Xq := fun i j hij =>
    hX ((hφ _ (hFX i) _ (hFX j)).1.mpr hij)
  have hYq_inj : Function.Injective Yq := fun i j hij =>
    hY ((hφ _ (hFY i) _ (hFY j)).1.mpr hij)
  have hcq_inj : Function.Injective cq := fun i j hij =>
    hc ((hφ _ (hFc i) _ (hFc j)).1.mpr hij)
  have hXZq_inj : Function.Injective (fun i => Xq i - Zq i) := by
    intro i j hij
    have h1 : φ (X i - Zr i) = φ (X j - Zr j) := by
      simpa only [Xq, Zq, map_sub] using hij
    have h2 : X i - Zr i = X j - Zr j := (hφ _ (hFXZ i) _ (hFXZ j)).1.mpr h1
    have h3 : (1 - t) * X i = (1 - t) * X j := by
      dsimp only [Zr] at h2; linarith
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    exact hX (mul_left_cancel₀ h1t h3)
  have htwin_XZ := twin_from_scale φ F hφ X t ht0 hFX hFZr
  have htwin_YW := twin_from_scale φ F hφ Y t ht0 hFY hFWr
  have htwin_XYZW : ∀ i j : Fin 7,
      (Xq i + Yq i = Xq j + Yq j ↔ Zq i + Wq i = Zq j + Wq j) ∧
      (Xq i + Yq i < Xq j + Yq j →
        (pos = true → Zq i + Wq i < Zq j + Wq j) ∧
        (pos = false → Zq j + Wq j < Zq i + Wq i)) := by
    have hFscale : ∀ i : Fin 7, t * (X i + Y i) ∈ F := fun i => by
      have heq : t * (X i + Y i) = Zr i + Wr i := by dsimp only [Zr, Wr]; ring
      rw [heq]; exact hFZW i
    have hraw := twin_from_scale φ F hφ (fun i => X i + Y i) t ht0 hFXY hFscale
    intro i j
    have h1 (k : Fin 7) : φ (X k + Y k) = Xq k + Yq k := map_add φ (X k) (Y k)
    have h2 (k : Fin 7) : φ (t * (X k + Y k)) = Zq k + Wq k := by
      have heq : t * (X k + Y k) = Zr k + Wr k := by dsimp only [Zr, Wr]; ring
      rw [heq, map_add]
    simpa only [h1, h2] using hraw i j
  have hcard6q : 6 ≤ (Finset.univ.image (fun i : Fin 7 => Xq i + Yq i)).card := by
    have himg : Finset.univ.image (fun i : Fin 7 => Xq i + Yq i) =
        (Finset.univ.image (fun i : Fin 7 => X i + Y i)).image φ := by
      rw [Finset.image_image]
      exact Finset.image_congr (fun i _ => (map_add φ (X i) (Y i)).symm)
    rw [himg, Finset.card_image_of_injOn]
    · exact hcard6
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hφ _ (hFXY i) _ (hFXY j)).1.mpr hxy
  have hSq_XY (h : Fin 6) (i : Fin 7) : Xq i + Yq (P h i) = Xq (S h i) + Yq (S h i) := by
    dsimp only [Xq, Yq]
    rw [← map_add, ← map_add, hS_eq h i]
  have hSq_ZW (h : Fin 6) (i : Fin 7) : Zq i + Wq (P h i) = Zq (S h i) + Wq (S h i) := by
    dsimp only [Zq, Wq]
    rw [← map_add, ← map_add]
    have heq : Zr i + Wr (P h i) = Zr (S h i) + Wr (S h i) := by
      dsimp only [Zr, Wr]
      linear_combination t * hS_eq h i
    rw [heq]
  have huq_eq (h : Fin 6) (i : Fin 7) : Zq i + Yq (P h i) = φ (ur h i) :=
    (map_add φ (Zr i) (Y (P h i))).symm
  have hmissq (h j : Fin 6) : (∃ i : Fin 7, Zq i + Yq (P h i) = cq j) ↔ j ≠ h := by
    rw [← hmiss h j]
    constructor
    · rintro ⟨i, hi⟩
      rw [huq_eq] at hi
      exact ⟨i, (hφ _ (hFur h i) _ (hFc j)).1.mpr hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [huq_eq]
      exact (hφ _ (hFur h i) _ (hFc j)).1.mp hi
  have hextraq : ∀ h k : Fin 6, h ≠ k → ∀ i : Fin 7,
      ((∃ i', Zq i' + Yq (P h i') = Zq i + Yq (P h i)) ∧
        ((∀ j, cq j ≠ Zq i + Yq (P h i)) ∨
          ∃ i₁ i₂, i₁ ≠ i₂ ∧ Zq i₁ + Yq (P h i₁) = Zq i + Yq (P h i) ∧
            Zq i₂ + Yq (P h i₂) = Zq i + Yq (P h i))) →
      ((∃ i', Zq i' + Yq (P k i') = Zq i + Yq (P h i)) ∧
        ((∀ j, cq j ≠ Zq i + Yq (P h i)) ∨
          ∃ i₁ i₂, i₁ ≠ i₂ ∧ Zq i₁ + Yq (P k i₁) = Zq i + Yq (P h i) ∧
            Zq i₂ + Yq (P k i₂) = Zq i + Yq (P h i))) → False := by
    intro h k hhk i heh hek
    have hback (m : Fin 6)
        (hm : (∃ i', Zq i' + Yq (P m i') = Zq i + Yq (P h i)) ∧
          ((∀ j, cq j ≠ Zq i + Yq (P h i)) ∨
            ∃ i₁ i₂, i₁ ≠ i₂ ∧ Zq i₁ + Yq (P m i₁) = Zq i + Yq (P h i) ∧
              Zq i₂ + Yq (P m i₂) = Zq i + Yq (P h i))) :
        (∃ i', ur m i' = ur h i) ∧
          ((∀ j, c j ≠ ur h i) ∨
            ∃ i₁ i₂, i₁ ≠ i₂ ∧ ur m i₁ = ur h i ∧ ur m i₂ = ur h i) := by
      rcases hm with ⟨⟨i', hi'⟩, hnc | ⟨i₁, i₂, hne, h1, h2⟩⟩
      · refine ⟨⟨i', ?_⟩, Or.inl ?_⟩
        · rw [huq_eq, huq_eq] at hi'
          exact (hφ _ (hFur m i') _ (hFur h i)).1.mpr hi'
        · intro j hj
          exact hnc j (by rw [huq_eq]; exact (hφ _ (hFc j) _ (hFur h i)).1.mp hj)
      · refine ⟨⟨i', ?_⟩, Or.inr ⟨i₁, i₂, hne, ?_, ?_⟩⟩
        · rw [huq_eq, huq_eq] at hi'
          exact (hφ _ (hFur m i') _ (hFur h i)).1.mpr hi'
        · rw [huq_eq, huq_eq] at h1
          exact (hφ _ (hFur m i₁) _ (hFur h i)).1.mpr h1
        · rw [huq_eq, huq_eq] at h2
          exact (hφ _ (hFur m i₂) _ (hFur h i)).1.mpr h2
    exact no_shared_extra_real X Y c t P S hc hS_eq hmiss h k hhk (ur h i) (hback h heh) (hback k hek)
  exact ⟨Xq, Yq, Zq, Wq, cq, P, S, pos, hXq_inj, hYq_inj, hcq_inj, hXZq_inj,
    htwin_XZ, htwin_YW, htwin_XYZW, hP0, hS0, hcard6q, hSq_XY, hSq_ZW, hmissq, hnofix, hextraq⟩

end GascaMaeztuH2Lift

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 :=
  GascaMaeztuH2Lift.main_impl
