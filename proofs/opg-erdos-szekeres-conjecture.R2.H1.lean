import OMAReductions.R_opg_erdos_szekeres_conjecture_R2

namespace OMA.P_opg_erdos_szekeres_conjecture_R2_H1

open Filter Finset OMA.S_opg_erdos_szekeres_conjecture OMA.R_opg_erdos_szekeres_conjecture_R2
open scoped Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def quad (a b c d : Plane) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

private lemma quad_nonneg (w : Fin 4 → Plane) {T : Finset Plane} (hw : w.Injective)
    (hm : ∀ i, w i ∈ T) (h : InConvexPosition T) : 0 ≤ quad (w 0) (w 1) (w 2) (w 3) := by
  classical
  by_contra! hq
  let α : Fin 4 → ℝ := ![orient (w 1) (w 2) (w 3), -orient (w 0) (w 2) (w 3),
    orient (w 0) (w 1) (w 3), -orient (w 0) (w 1) (w 2)]
  have h0 : ∑ i, α i = 0 := by simp [α, orient, Fin.sum_univ_four]; ring
  have hv : ∑ i, α i • w i = 0 := by
    ext k
    fin_cases k <;> simp [α, orient, Fin.sum_univ_four] <;> ring
  have odd : ∀ s : Fin 4 → SignType, s 0 * s 1 * s 2 * s 3 = -1 →
      ∃ i, ∀ j, j ≠ i → s i * s j = -1 := by decide
  obtain ⟨i, hi⟩ := odd (fun i => SignType.sign (α i)) (by
    simp only [← sign_mul]
    refine sign_neg (Eq.trans_lt ?_ hq)
    simp [α, quad]
    ring)
  simp only [← sign_mul, sign_eq_neg_one_iff] at hi
  have hp : ∀ j ∈ univ.erase i, 0 < -α i * α j := fun j hj => by
    linarith [hi j (ne_of_mem_erase hj)]
  obtain ⟨j, hj⟩ := exists_ne i
  have hα : α i ≠ 0 := left_ne_zero_of_mul (hi j hj).ne
  apply h _ (hm i)
  convert (univ.erase i).centerMass_mem_convexHull (fun j hj => (hp j hj).le)
    (sum_pos hp ⟨j, by simpa⟩) (z := w) (s := ↑(T.erase (w i)))
    (fun j hj => by simpa [hm, hw.eq_iff] using hj)
  simp [centerMass, mul_smul, ← smul_sum, ← mul_sum, sum_erase_eq_sub, h0, hv, hα]

private lemma flim (r : ℝ) : Tendsto (fun t : ℝ => (⌊t * r⌋ : ℝ) / t) atTop (𝓝 r) := by
  have := (tendsto_bdd_div_atTop_nhds_zero (f := fun t : ℝ => Int.fract (t * r)) (b := 0) (B := 1)
    (.of_forall fun _ => Int.fract_nonneg _) (.of_forall fun _ => (Int.fract_lt_one _).le)
    tendsto_id).const_sub r
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  simp only [Int.fract, id]
  field_simp
  ring

private noncomputable def snap (t : ℝ) (a : Plane) : Plane := WithLp.toLp 2 fun i => (⌊t * a i⌋ : ℝ)

private lemma sign_ev {a b c : Plane} (hne : orient a b c ≠ 0) :
    ∀ᶠ t in atTop, 0 < orient a b c * orient (snap t a) (snap t b) (snap t c) := by
  have h (a : Plane) (i) : Tendsto (fun t => snap t a i / t) atTop (𝓝 (a i)) := flim _
  have := ((((h b 0).sub (h a 0)).mul ((h c 1).sub (h a 1))).sub
    (((h b 1).sub (h a 1)).mul ((h c 0).sub (h a 0)))).const_mul (orient a b c)
  filter_upwards [this.eventually_const_lt (mul_self_pos.2 hne), eventually_gt_atTop 0] with t ht t0
  refine (mul_pos ht (pow_pos t0 2)).trans_eq ?_
  simp only [orient]
  field_simp

theorem h1_proof : H1 := by
  classical
  intro S gp
  have ev : ∀ᶠ t in atTop, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → snap t a ≠ snap t b) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
        0 < orient a b c * orient (snap t a) (snap t b) (snap t c) := by
    simp only [eventually_and, eventually_all_finset, eventually_imp_distrib_left]
    refine ⟨fun a _ b _ hab => ?_, fun a ha b hb c hc h1 h2 h3 =>
      sign_ev (orient_ne (fun _ _ _ => rfl) h1 (gp a ha b hb c hc h1 h2 h3))⟩
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      contrapose! hab
      exact PiLp.ext hab
    filter_upwards [((flim (a i)).sub (flim (b i))).eventually_ne (sub_ne_zero.2 hi)] with t ht he
    exact ht (sub_eq_zero.2 (congrArg (fun x : Plane => x i / t) he))
  obtain ⟨t, hne, hs⟩ := ev.exists
  have hinj : Set.InjOn (snap t) S := fun a ha b hb h => by_contra fun hab => hne a ha b hb hab h
  have left := hinj.leftInvOn_invFunOn
  refine ⟨S.image (snap t), card_image_of_injOn hinj, ?_, ?_, Function.invFunOn (snap t) S,
    ?_, ?_, ?_⟩
  · simp only [IsGeneralPosition, forall_mem_image]
    intro a ha b hb c hc h1 h2 h3 hcol
    refine right_ne_zero_of_mul (hs a ha b hb c hc (ne_of_apply_ne _ h1) (ne_of_apply_ne _ h2)
      (ne_of_apply_ne _ h3)).ne' ?_
    obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
    obtain ⟨x, hx⟩ := hv (snap t a) (by simp)
    obtain ⟨y, hy⟩ := hv (snap t b) (by simp)
    obtain ⟨z, hz⟩ := hv (snap t c) (by simp)
    simp [orient, hx, hy, hz]
    ring
  · simp only [forall_mem_image]
    exact fun a _ i => ⟨_, rfl⟩
  · rw [coe_image]
    exact Function.invFunOn_injOn_image _ _
  · simp only [forall_mem_image]
    intro a ha
    rwa [left ha]
  · intro U hU hcard hconv
    obtain ⟨K, hK, rfl⟩ := subset_image_iff.1 hU
    rw [image_image, image_congr (left.eqOn.mono (coe_subset.2 hK)), image_id]
    rw [card_image_of_injOn (hinj.mono hK)] at hcard
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 hcard
    simp only [insert_subset_iff, singleton_subset_iff] at hK
    obtain ⟨ha, hb, hc, hd⟩ := hK
    refine convex_four (quad := quad) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (pos_of_mul_pos_left ?_ (quad_nonneg ![snap t a, snap t b, snap t c, snap t d]
        (List.nodup_ofFn.1 (by simp [hinj.eq_iff, *])) (by simp [Fin.forall_fin_succ]) hconv))
    refine (mul_pos (mul_pos (mul_pos (hs a ha b hb c hc hab hbc hac)
      (hs a ha b hb d hd hab hbd had)) (hs a ha c hc d hd hac hcd had))
      (hs b hb c hc d hd hbc hcd hbd)).trans_eq ?_
    simp [quad]
    ring

end OMA.P_opg_erdos_szekeres_conjecture_R2_H1

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R2.H1 :=
  OMA.P_opg_erdos_szekeres_conjecture_R2_H1.h1_proof
