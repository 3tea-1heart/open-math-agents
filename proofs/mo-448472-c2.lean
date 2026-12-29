import OMAStatements.S_mo_448472_c2

namespace OMA.P_mo_448472_c2

open OMA.S_mo_448472_c2 Matrix
open scoped RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `u` is the normal vector of the affine span of `S`, inside the linear span. -/
def Nor {n : ℕ} (S : Set (E n)) (u : E n) : Prop :=
  u ∈ Submodule.span ℝ S ∧ ∀ x ∈ S, ⟪u, x⟫ = 1

def V (n : ℕ) : Set (E n) := {x | ∀ j, x j = 1 ∨ x j = -1}

lemma nor_unique {n : ℕ} {S : Set (E n)} {u v : E n} (hu : Nor S u) (hv : Nor S v) : u = v := by
  have h1 : ∀ x ∈ Submodule.span ℝ S, ⟪u - v, x⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => rw [inner_sub_left, hu.2 x hx, hv.2 x hx, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h2 := h1 (u - v) (Submodule.sub_mem _ hu.1 hv.1)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

lemma aff_one {n : ℕ} {S : Set (E n)} {u : E n} (hu : ∀ x ∈ S, ⟪u, x⟫ = 1) :
    ∀ x ∈ affineSpan ℝ S, ⟪u, x⟫ = 1 := by
  intro x hx
  refine affineSpan_induction (p := fun x => ⟪u, x⟫ = 1) hx hu ?_
  · intro c a b e ha hb he
    simp only [vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right, inner_sub_right,
      ha, hb, he]
    ring

lemma exists_nor {n : ℕ} {S : Set (E n)} (hS : S.Nonempty) (h0 : (0 : E n) ∉ affineSpan ℝ S) :
    ∃ u, Nor S u ∧ u ≠ 0 ∧ Metric.infDist 0 (affineSpan ℝ S : Set (E n)) = 1 / ‖u‖ := by
  have hne : ((affineSpan ℝ S : AffineSubspace ℝ (E n)) : Set (E n)).Nonempty :=
    (affineSpan_nonempty ℝ).2 hS
  obtain ⟨p, hp, hd⟩ := (AffineSubspace.closed_of_finiteDimensional
    (affineSpan ℝ S)).exists_infDist_eq_dist hne 0
  rw [dist_zero_left] at hd
  have hp0 : p ≠ 0 := by rintro rfl; exact h0 hp
  have hpp : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hmin : ∀ x ∈ affineSpan ℝ S, ‖p‖ ≤ ‖x‖ := by
    intro x hx
    rw [← hd, ← dist_zero_left x]
    exact Metric.infDist_le_dist_of_mem hx
  have horth : ∀ x ∈ affineSpan ℝ S, ⟪p, x - p⟫ = 0 := by
    intro x hx
    have key : ∀ t : ℝ, 0 ≤ ‖x - p‖ ^ 2 * (t * t) + 2 * ⟪p, x - p⟫ * t + 0 := by
      intro t
      have h1 : t • (x - p) + p ∈ affineSpan ℝ S := by
        have := AffineMap.lineMap_mem t hp hx
        simpa [AffineMap.lineMap_apply] using this
      have h2 := hmin _ h1
      have h3 : ‖p‖ ^ 2 ≤ ‖t • (x - p) + p‖ ^ 2 := by gcongr
      rw [norm_add_sq_real, norm_smul, inner_smul_left, real_inner_comm, mul_pow] at h3
      simp only [Real.norm_eq_abs, sq_abs, conj_trivial] at h3
      nlinarith
    have := discrim_le_zero key
    unfold discrim at this
    nlinarith [sq_nonneg ⟪p, x - p⟫]
  have hps : p ∈ Submodule.span ℝ S := by
    have := affineSpan_le_toAffineSubspace_span (k := ℝ) (s := S) hp
    simpa using this
  refine ⟨(‖p‖ ^ 2)⁻¹ • p, ⟨Submodule.smul_mem _ _ hps, ?_⟩, ?_, ?_⟩
  · intro x hx
    have h1 := horth x (subset_affineSpan ℝ S hx)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
    have h2 : ⟪p, x⟫ = ‖p‖ ^ 2 := by linarith
    rw [inner_smul_left, h2]
    simp only [conj_trivial]
    field_simp
  · exact smul_ne_zero (by positivity) hp0
  · rw [hd, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

lemma dist_eq {n : ℕ} {S : Set (E n)} {u : E n} (hS : S.Nonempty) (hu : Nor S u) :
    (0 : E n) ∉ affineSpan ℝ S ∧ Metric.infDist 0 (affineSpan ℝ S : Set (E n)) = 1 / ‖u‖ := by
  have h0 : (0 : E n) ∉ affineSpan ℝ S := by
    intro h
    have := aff_one hu.2 0 h
    simp at this
  refine ⟨h0, ?_⟩
  obtain ⟨v, hv, _, h⟩ := exists_nor hS h0
  rw [h, nor_unique hv hu]

lemma span_V (n : ℕ) : Submodule.span ℝ (V n) = ⊤ := by
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h1 : (WithLp.toLp 2 (fun _ => (1 : ℝ)) : E n) ∈ V n := fun j => Or.inl rfl
  have h2 : (WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else -1) : E n) ∈ V n := by
    intro j
    by_cases h : j = i <;> simp [h]
  have h3 := Submodule.smul_mem (Submodule.span ℝ (V n)) (1 / 2 : ℝ)
    (Submodule.add_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2))
  have h4 : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i = (1 / 2 : ℝ) •
      ((WithLp.toLp 2 (fun _ => (1 : ℝ)) : E n) +
        WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else -1)) := by
    ext j
    by_cases h : j = i <;> simp [h] <;> norm_num
  rw [h4]
  exact h3

lemma neg_V {n : ℕ} {v : E n} (hv : v ∈ V n) : -v ∈ V n := by
  intro j
  rcases hv j with h | h <;> simp [h]

lemma step {n : ℕ} {S : Set (E n)} {u : E n} (hu : Nor S u)
    (hV : S ⊆ V n) (ht : Submodule.span ℝ S ≠ ⊤) :
    ∃ S' u', S'.Nonempty ∧ S' ⊆ V n ∧ Nor S' u' ∧ ‖u‖ < ‖u'‖ ∧
      Submodule.span ℝ S < Submodule.span ℝ S' := by
  have h1 : ∃ v ∈ V n, v ∉ Submodule.span ℝ S := by
    by_contra! h
    exact ht (top_le_iff.1 (span_V n ▸ Submodule.span_le.2 h))
  have h2 : ∃ v ∈ V n, v ∉ Submodule.span ℝ S ∧ ⟪u, v⟫ ≠ 1 := by
    obtain ⟨v, hv, hvs⟩ := h1
    by_cases h : ⟪u, v⟫ = 1
    · refine ⟨-v, neg_V hv, fun h' => hvs (by simpa using Submodule.neg_mem _ h'), ?_⟩
      rw [inner_neg_right, h]; norm_num
    · exact ⟨v, hv, hvs, h⟩
  obtain ⟨v, hv, hvs, huv⟩ := h2
  obtain ⟨a, ha, w, hw, hvw⟩ := (Submodule.span ℝ S).exists_add_mem_mem_orthogonal v
  have hw' : ∀ x ∈ Submodule.span ℝ S, ⟪w, x⟫ = 0 := fun x hx => by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hw x hx
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hvs (by rw [hvw, add_zero]; exact ha)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwv : ⟪w, v⟫ = ‖w‖ ^ 2 := by
    rw [hvw, inner_add_right, hw' a ha, real_inner_self_eq_norm_sq, zero_add]
  have hle : Submodule.span ℝ S ≤ Submodule.span ℝ (insert v S) :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hvm : v ∈ Submodule.span ℝ (insert v S) := Submodule.subset_span (Set.mem_insert _ _)
  have hwm : w ∈ Submodule.span ℝ (insert v S) := by
    have : w = v - a := by rw [hvw]; abel
    rw [this]; exact Submodule.sub_mem _ hvm (hle ha)
  set t : ℝ := (1 - ⟪u, v⟫) / ‖w‖ ^ 2 with htdef
  have ht0 : t ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm huv)) (by positivity)
  refine ⟨insert v S, u + t • w, Set.insert_nonempty _ _, Set.insert_subset hv hV,
    ⟨Submodule.add_mem _ (hle hu.1) (Submodule.smul_mem _ _ hwm), ?_⟩, ?_,
    lt_of_le_of_ne hle (fun h => hvs (h ▸ hvm))⟩
  · intro x hx
    rw [inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    rcases hx with rfl | hx
    · rw [hwv, htdef]; field_simp; ring
    · rw [hu.2 x hx, hw' x (Submodule.subset_span hx)]; simp
  · have h3 : ‖u + t • w‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hw' u hu.1, norm_smul, mul_pow]
      simp
    have h4 : 0 < t ^ 2 * ‖w‖ ^ 2 := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma extend {n : ℕ} : ∀ (c : ℕ) (S : Set (E n)) (u : E n), S.Nonempty → S ⊆ V n → Nor S u →
    n ≤ Module.finrank ℝ (Submodule.span ℝ S) + c →
    ∃ S' u', S'.Nonempty ∧ S' ⊆ V n ∧ Nor S' u' ∧ Submodule.span ℝ S' = ⊤ ∧ ‖u‖ ≤ ‖u'‖ := by
  intro c
  induction c with
  | zero =>
    intro S u hS hV hu hc
    refine ⟨S, u, hS, hV, hu, ?_, le_rfl⟩
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (Submodule.span ℝ S)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at this ⊢
    omega
  | succ c ih =>
    intro S u hS hV hu hc
    by_cases ht : Submodule.span ℝ S = ⊤
    · exact ⟨S, u, hS, hV, hu, ht, le_rfl⟩
    · obtain ⟨S1, u1, h1, h2, h3, h4, h5⟩ := step hu hV ht
      have := Submodule.finrank_lt_finrank_of_lt h5
      obtain ⟨S2, u2, a1, a2, a3, a4, a5⟩ := ih S1 u1 h1 h2 h3 (by omega)
      exact ⟨S2, u2, a1, a2, a3, a4, h4.le.trans a5⟩

/-- The set of values defining `d n`. -/
def vals (n : ℕ) : Set ℝ := {r : ℝ | ∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ m.det ≠ 0 ∧
    r = 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖}

lemma inner_row {k n : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) (u : E n) (i : Fin k) :
    ⟪u, rowPoint m i⟫ = (m *ᵥ u.ofLp) i := by
  simp [rowPoint, PiLp.inner_apply, Matrix.mulVec, dotProduct]

lemma mem_vals {n : ℕ} {S : Set (E n)} {u : E n} (hV : S ⊆ V n) (hu : Nor S u)
    (ht : Submodule.span ℝ S = ⊤) : 1 / ‖u‖ ∈ vals n := by
  obtain ⟨b, hbS, hbs, hbl⟩ := exists_linearIndependent ℝ S
  have hbt : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : b → E n)) := by
    rw [Subtype.range_coe, hbs, ht]
  let B := Module.Basis.mk hbl hbt
  let e : Fin n ≃ b := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).indexEquiv B
  let m : Matrix (Fin n) (Fin n) ℝ := fun i j => (e i : E n) j
  have hr : ∀ i, rowPoint m i = (e i : E n) := fun i => rfl
  have hli : LinearIndependent ℝ (rowPoint m) := hbl.comp e e.injective
  have hli' : LinearIndependent ℝ m.row := by
    have := hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (LinearEquiv.ker _)
    exact this
  have hun : IsUnit m := Matrix.linearIndependent_rows_iff_isUnit.1 hli'
  have hdet : IsUnit m.det := (Matrix.isUnit_iff_isUnit_det m).1 hun
  have hmu : m *ᵥ u.ofLp = fun _ => (1 : ℝ) := by
    ext i
    rw [← inner_row, hr]
    exact hu.2 _ (hbS (e i).2)
  refine ⟨m, fun i j => hV (hbS (e i).2) j, hdet.ne_zero, ?_⟩
  rw [← hmu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma vals_finite (n : ℕ) : (vals n).Finite := by
  have h : {m : Matrix (Fin n) (Fin n) ℝ | IsSignMatrix m}.Finite := by
    have : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => ({1, -1} : Set ℝ)).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.toFinite _
    refine this.subset fun m hm i _ j _ => ?_
    simpa using hm i j
  refine (h.image fun m => 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : E n)‖).subset ?_
  rintro r ⟨m, hm, _, rfl⟩
  exact ⟨m, hm, rfl⟩

lemma vals_bdd (n : ℕ) : BddBelow (vals n) := (vals_finite n).bddBelow

lemma range_V {k n : ℕ} {m : Matrix (Fin k) (Fin n) ℝ} (hm : IsSignMatrix m) :
    Set.range (rowPoint m) ⊆ V n := by
  rintro _ ⟨i, rfl⟩ j
  exact hm i j

lemma d_le {n : ℕ} {S : Set (E n)} {u : E n} (hS : S.Nonempty) (hV : S ⊆ V n) (hu : Nor S u)
    (hu0 : u ≠ 0) : d n ≤ 1 / ‖u‖ := by
  obtain ⟨S', u', -, h2, h3, h4, h5⟩ := extend n S u hS hV hu (by omega)
  have : 0 < ‖u‖ := norm_pos_iff.2 hu0
  exact (csInf_le (vals_bdd n) (mem_vals h2 h3 h4)).trans (by gcongr)

end OMA.P_mo_448472_c2

open OMA.S_mo_448472_c2 OMA.P_mo_448472_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_448472_c2.main := by
  intro n hn
  have second : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ m : Matrix (Fin k) (Fin n) ℝ, IsSignMatrix m →
      0 ∉ rowSpan m → d n ≤ rowDist m ∧
      (rowDist m = d n → k = n ∧ LinearIndependent ℝ (rowPoint m)) := by
    intro k hk hkn m hm h0
    have hS : (Set.range (rowPoint m)).Nonempty := ⟨_, ⟨⟨0, hk⟩, rfl⟩⟩
    obtain ⟨u, hu, hu0, hd⟩ := exists_nor hS h0
    have hd' : rowDist m = 1 / ‖u‖ := hd
    rw [hd']
    refine ⟨d_le hS (range_V hm) hu hu0, fun heq => ?_⟩
    have ht : Submodule.span ℝ (Set.range (rowPoint m)) = ⊤ := by
      by_contra ht
      obtain ⟨S', u', h1, h2, h3, h4, -⟩ := step hu (range_V hm) ht
      have hp : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have h5 := d_le h1 h2 h3 (norm_pos_iff.1 (hp.trans h4))
      have h6 : 1 / ‖u'‖ < 1 / ‖u‖ := one_div_lt_one_div_of_lt hp h4
      linarith
    have hc : n ≤ k := by
      have := finrank_range_le_card (R := ℝ) (rowPoint m)
      rw [Set.finrank, ht, finrank_top] at this
      simpa using this
    have hkn' : k = n := le_antisymm hkn hc
    refine ⟨hkn', linearIndependent_of_top_le_span_of_card_eq_finrank ht.ge ?_⟩
    simp [hkn']
  refine ⟨?_, second⟩
  have hne : (vals n).Nonempty := by
    let x : E n := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hx : ({x} : Set (E n)) ⊆ V n := by
      rintro _ rfl j; exact Or.inl rfl
    have hx0 : (0 : E n) ∉ affineSpan ℝ ({x} : Set (E n)) := by
      rw [AffineSubspace.mem_affineSpan_singleton]
      intro h
      have := congrArg (fun y : E n => y ⟨0, hn⟩) h
      simp [x] at this
    obtain ⟨u, hu, -, -⟩ := exists_nor (Set.singleton_nonempty x) hx0
    obtain ⟨S', u', -, h2, h3, h4, -⟩ := extend n _ u (Set.singleton_nonempty x) hx hu (by omega)
    exact ⟨_, mem_vals h2 h3 h4⟩
  obtain ⟨m, hm, hdet, hr⟩ := hne.csInf_mem (vals_finite n)
  have hun : IsUnit m.det := isUnit_iff_ne_zero.2 hdet
  set u : E n := WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) with hudef
  have hli' : LinearIndependent ℝ m.row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det m).2 hun)
  have hli : LinearIndependent ℝ (rowPoint m) :=
    hli'.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have ht : Submodule.span ℝ (Set.range (rowPoint m)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hu : Nor (Set.range (rowPoint m)) u := by
    refine ⟨by rw [ht]; trivial, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [inner_row, hudef]
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hun]
  have hS : (Set.range (rowPoint m)).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  obtain ⟨h0, hd⟩ := dist_eq hS hu
  exact ⟨m, hm, h0, hd.trans hr.symm⟩
