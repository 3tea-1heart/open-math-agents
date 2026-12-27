import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2
-- Credit: @minimumnz

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R1


open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

/-!
The uniqueness part of Moulton's collinear theorem below uses equal inertia
even when the angular speeds differ. It works for every positive μ.
For the remaining configurations measure radii from body 5. Only one radius
and, at fixed radii, one chord are needed by symmetry of the first five labels.
-/

private lemma finite_vectors {α : Type} [Finite α] {S : Set ℝ} (hs : S.Finite) :
    {v : α → ℝ | ∀ i, v i ∈ S}.Finite := by
  classical
  letI := hs.to_subtype
  refine (Set.finite_range (fun w : α → S => fun i => (w i : ℝ))).subset ?_
  intro v hv
  exact ⟨fun i => ⟨v i, hv i⟩, rfl⟩

private lemma project_line {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    {e : Vec2} {x : Fin 6 → ℝ} (he : ‖e‖ = 1) (hx : ∀ i, q i = x i • e) :
    Function.Injective x ∧ (∑ i, mass μ i * |x i| ^ 2 = 1) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / |x j - x i| ^ 3) * (x j - x i) = -a * x i := by
  obtain ⟨hinj, _, hI, ω, hω, hf⟩ := hq
  refine ⟨fun i j hij => hinj (by rw [hx, hx, hij]), ?_, ω ^ 2, sq_pos_of_pos hω, ?_⟩
  · simpa only [hx, norm_smul, he, mul_one, Real.norm_eq_abs] using hI
  · intro i
    have hne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    apply smul_left_injective ℝ hne
    simpa only [hx, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      Finset.sum_smul, mul_smul] using hf i

/-- On either half-line the scalar inverse-square force decreases. -/
private lemma line_force_sign (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (ho : 0 < s ↔ 0 < t) :
    0 ≤ (t - s) * (s / |s| ^ 3 - t / |t| ^ 3) := by
  by_cases h : 0 < s
  · have k := ho.mp h
    rw [abs_of_pos h, abs_of_pos k]
    have id : (t - s) * (s / s ^ 3 - t / t ^ 3) =
        (t - s) ^ 2 * (s + t) / (s ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [id]
    positivity
  · have h' : s < 0 := lt_of_le_of_ne (le_of_not_gt h) hs
    have k : t < 0 := lt_of_le_of_ne (le_of_not_gt (mt ho.mpr h)) ht
    rw [abs_of_neg h', abs_of_neg k]
    have id : (t - s) * (s / (-s) ^ 3 - t / (-t) ^ 3) =
        (t - s) ^ 2 * (-s + -t) / (s ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [id]
    have ps : 0 < -s := neg_pos.mpr h'
    have pt : 0 < -t := neg_pos.mpr k
    positivity

/-- The uniqueness part of Moulton's theorem. Pair opposite directed force
terms first, then use equal moments of inertia to compare possibly different
positive rotation parameters. -/
private lemma line_unique (m x y : Fin 6 → ℝ) (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ho : ∀ i j, x i < x j ↔ y i < y j)
    (ix : ∑ i, m i * |x i| ^ 2 = 1) (iy : ∑ i, m i * |y i| ^ 2 = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (fx : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / |x j - x i| ^ 3) * (x j - x i) = -a * x i)
    (fy : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / |y j - y i| ^ 3) * (y j - y i) = -b * y i) :
    x = y := by
  let K (i j : Fin 6) := m i * (x i - y i) *
    ((m j / |x j - x i| ^ 3) * (x j - x i) - (m j / |y j - y i| ^ 3) * (y j - y i))
  have pair (i j : Fin 6) : 0 ≤ K i j + K j i := by
    by_cases hij : j = i
    · subst j
      simp [K]
    have h := line_force_sign (x j - x i) (y j - y i)
      (sub_ne_zero.mpr (hx.ne hij)) (sub_ne_zero.mpr (hy.ne hij))
      (by simpa only [sub_pos] using ho i j)
    refine (mul_nonneg (mul_pos (hm i) (hm j)).le h).trans_eq ?_
    unfold K
    rw [abs_sub_comm (x i) (x j), abs_sub_comm (y i) (y j)]
    ring
  have paired : 0 ≤ 2 * ∑ i, ∑ j, K i j := by
    have h : 0 ≤ ∑ i, ∑ j, (K i j + K j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair i j
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j => K j i), ← two_mul] at h
    exact h
  have row (i : Fin 6) :
      ∑ j, K i j = m i * (x i - y i) * (-a * x i - -b * y i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show K i i = 0 by simp [K], add_zero]
    dsimp only [K]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, fx i, fy i]
  have balance : 2 * ∑ i, ∑ j, K i j =
      (b - a) * ((∑ i, m i * |x i| ^ 2) - ∑ i, m i * |y i| ^ 2) -
        (a + b) * ∑ i, m i * (x i - y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row, sq_abs, sq_abs]
    ring
  rw [balance, ix, iy, sub_self, mul_zero, zero_sub, neg_nonneg] at paired
  have hsum : (∑ i, m i * (x i - y i) ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right paired (add_pos ha hb)
  funext i
  have hi := (Finset.single_le_sum
    (f := fun j => m j * (x j - y j) ^ 2)
    (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)).trans hsum
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hi (hm i)) (sq_nonneg _)))

/-- Each strict order contributes at most one labelled vector. -/
private lemma line_finite {μ : ℝ} (hμ : 0 < μ) :
    {d : PairIdx → ℝ | ∃ (q : Fin 6 → Vec2) (e : Vec2) (x : Fin 6 → ℝ),
      IsCentralConfig μ q ∧ ‖e‖ = 1 ∧ (∀ i, q i = x i • e) ∧
      d = squaredDistanceVector q}.Finite := by
  classical
  let S := fun o : Fin 6 → Fin 6 → Bool =>
    {d : PairIdx → ℝ | ∃ (q : Fin 6 → Vec2) (e : Vec2) (x : Fin 6 → ℝ),
      IsCentralConfig μ q ∧ ‖e‖ = 1 ∧ (∀ i, q i = x i • e) ∧
      (∀ i j, x i < x j ↔ o i j = true) ∧ d = squaredDistanceVector q}
  have hS : ∀ o, (S o).Finite := by
    intro o
    apply Set.Subsingleton.finite
    rintro _ ⟨q, e, x, hq, he, hx, ox, rfl⟩ _ ⟨p, f, y, hp, hf, hy, oy, rfl⟩
    obtain ⟨ix, ux, a, ha, fx⟩ := project_line hq he hx
    obtain ⟨iy, uy, b, hb, fy⟩ := project_line hp hf hy
    have hm : ∀ i, 0 < mass μ i := by
      intro i
      unfold mass
      split <;> positivity
    have hxy := line_unique (mass μ) x y hm ix iy
      (fun i j => (ox i j).trans (oy i j).symm) ux uy a b ha hb fx fy
    subst y
    funext k
    simp only [squaredDistanceVector, hx, hy, ← sub_smul, norm_smul, he, hf]
  refine (Set.finite_iUnion hS).subset ?_
  rintro _ ⟨q, e, x, hq, he, hx, rfl⟩
  exact Set.mem_iUnion.mpr ⟨fun i j => decide (x i < x j), q, e, x, hq, he, hx,
    fun i j => by simp, rfl⟩

private lemma relabel {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (σ : Equiv.Perm (Fin 6)) (hσ : σ 5 = 5) : IsCentralConfig μ (q ∘ σ) := by
  have hm (i : Fin 6) : mass μ (σ i) = mass μ i := by
    have h : σ i = 5 ↔ i = 5 := by
      simpa only [hσ] using (σ.injective.eq_iff : σ i = σ 5 ↔ i = 5)
    have hlt (k : Fin 6) : k.val < 5 ↔ k ≠ 5 := by omega
    simp only [mass, hlt, ne_eq, h]
  obtain ⟨hinj, hcm, hmoi, ω, hω, hf⟩ := hq
  refine ⟨hinj.comp σ.injective, ?_, ?_, ω, hω, ?_⟩
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp σ (fun i => mass μ i • q i)).trans hcm
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp σ (fun i => mass μ i * ‖q i‖ ^ 2)).trans hmoi
  · intro i
    refine Eq.trans ?_ (hf (σ i))
    refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj
      simpa only [Finset.mem_erase, Finset.mem_univ, σ.injective.ne_iff] using hj
    · exact fun _ _ _ _ h => σ.injective h
    · intro j hj
      obtain ⟨k, rfl⟩ := σ.surjective j
      exact ⟨k, by simpa only [Finset.mem_erase, Finset.mem_univ, σ.injective.ne_iff]
        using hj, rfl⟩
    · intro j _
      simp only [Function.comp_apply, hm]

private lemma move_pair (i j : Fin 6) (hi : i ≠ 5) (hj : j ≠ 5) (hne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 6), σ 5 = 5 ∧ σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have h₀ : τ 0 = i := Equiv.swap_apply_left _ _
  have h₅ : τ 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have ha : τ 5 ≠ τ 1 := τ.injective.ne (by decide)
  have hb : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  refine ⟨τ.trans (Equiv.swap (τ 1) j), ?_, ?_, ?_⟩
  · exact (Equiv.swap_apply_of_ne_of_ne ha (by rw [h₅]; exact hj.symm : τ 5 ≠ j)).trans h₅
  · exact (Equiv.swap_apply_of_ne_of_ne hb (by rw [h₀]; exact hne : τ 0 ≠ j)).trans h₀
  · exact Equiv.swap_apply_left _ _

private lemma off_line {q : Fin 6 → Vec2}
    (hn : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e)
    (σ : Equiv.Perm (Fin 6)) :
    ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, (q ∘ σ) i = x i • e := by
  rintro ⟨e, x, he, hx⟩
  exact hn ⟨e, x ∘ σ.symm, he, fun i => by simpa using hx (σ.symm i)⟩

/-- Squared radius of body 0 about body 5 away from the line case. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 → ∃ R : Set ℝ, R.Finite ∧
    ∀ q : Fin 6 → Vec2, IsCentralConfig μ q →
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
      ‖q 0 - q 5‖ ^ 2 ∈ R

/-- One chord at prescribed squared radii. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ r : Fin 6 → ℝ, ∃ C : Set ℝ, C.Finite ∧
    ∀ q : Fin 6 → Vec2, IsCentralConfig μ q →
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
      (∀ i, ‖q i - q 5‖ ^ 2 = r i) → ‖q 0 - q 1‖ ^ 2 ∈ C

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H2 := by
  classical
  intro h1 h2 μ hμ hlt
  obtain ⟨R, hR, radius⟩ := h1 μ hμ hlt
  choose C hc using h2 μ hμ hlt
  let P := {r : Fin 6 → ℝ | ∀ i, r i ∈ insert (0 : ℝ) R}
  have hP : P.Finite := finite_vectors (hR.insert 0)
  have hC : (⋃ r ∈ P, C r).Finite := hP.biUnion (fun r _ => (hc r).1)
  refine ((line_finite hμ).union (finite_vectors (hR.union hC))).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  by_cases hn : ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e
  · obtain ⟨e, x, he, hx⟩ := hn
    exact Or.inl ⟨q, e, x, hq, he, hx, rfl⟩
  have hr (i : Fin 6) (hi : i ≠ 5) : ‖q i - q 5‖ ^ 2 ∈ R := by
    let σ := Equiv.swap (0 : Fin 6) i
    have hσ : σ 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
    have h0 : σ 0 = i := Equiv.swap_apply_left _ _
    simpa only [Function.comp_apply, h0, hσ] using
      radius _ (relabel hq σ hσ) (off_line hn σ)
  right
  rintro ⟨⟨i, j⟩, hij⟩
  change i < j at hij
  change ‖q i - q j‖ ^ 2 ∈ R ∪ ⋃ r ∈ P, C r
  have hi : i ≠ 5 := by omega
  by_cases hj : j = 5
  · subst j
    exact Or.inl (hr i hi)
  obtain ⟨σ, hσ, h0, h1'⟩ := move_pair i j hi hj hij.ne
  let r := fun k => ‖q (σ k) - q 5‖ ^ 2
  have hp : r ∈ P := by
    intro k
    by_cases hk : σ k = 5
    · simp [r, hk]
    · exact Set.mem_insert_of_mem _ (hr _ hk)
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨r, hp, ?_⟩)
  have hh := (hc r).2 _ (relabel hq σ hσ) (off_line hn σ)
    (fun k => by simp only [Function.comp_apply, hσ, r])
  simpa only [Function.comp_apply, h0, h1'] using hh

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R1
