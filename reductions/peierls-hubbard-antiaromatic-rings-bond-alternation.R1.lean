import OMAStatements.S_peierls_hubbard_antiaromatic_rings_bond_alternation

-- Reduction peierls-hubbard-antiaromatic-rings-bond-alternation.R1 of Do rings with 4k carbon atoms always choose alternating bonds when electrons repel each other?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1

open Matrix OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

/- Lieb and Nachtergaele, arXiv:cond-mat/9410100, §2, Lemma 6 motivates
   H1. Only a variational consequence for connected rings is needed:
   interaction one, all bonds strictly positive, no uniqueness assertion. -/
def H1 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L % 4 = 0 → ∀ t : Fin L → ℝ, (∀ j, 0 < t j) →
    ∀ x : State L → ℝ, x ⬝ᵥ x = 1 →
      ∃ y : State L → ℝ, y ⬝ᵥ y = 1 ∧
        (∀ s, y s ≠ 0 → ∀ σ : Fin 2, (Finset.univ.filter fun j => s σ j = true).card = L / 2) ∧
        y ⬝ᵥ hubbard t 1 *ᵥ y ≤ x ⬝ᵥ hubbard t 1 *ᵥ x

/- H2 is a two-dimensional convex comparison solely on spin-balanced
   amplitudes. At threshold c, compare centered interaction D and the
   sum of clipped squares of the bond correlations B. For the two
   witnesses, first average B on each parity class. No hopping vector,
   elastic coefficient, repulsion strength or ground energy occurs.
   Mixing allows distinct witnesses to trade the two coordinates. -/
def H2 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L % 4 = 0 →
    let unit := fun x : State L → ℝ => x ⬝ᵥ x = 1 ∧
      ∀ s, x s ≠ 0 → ∀ σ : Fin 2, (Finset.univ.filter fun j => s σ j = true).card = L / 2
    let D := fun x : State L → ℝ =>
      x ⬝ᵥ (∑ j : Fin L, (number 0 j - (1 / 2 : ℝ) • 1) *
        (number 1 j - (1 / 2 : ℝ) • 1)) *ᵥ x
    let B := fun (x : State L → ℝ) (j : Fin L) =>
      ∑ σ : Fin 2, x ⬝ᵥ (create σ (next j) * annih σ j + create σ j * annih σ (next j)) *ᵥ x
    let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
    let P := fun x i => (∑ j ∈ S i, B x j) / ((S i).card : ℝ)
    ∀ c : ℝ, 0 < c →
      let A := fun x => ∑ j, max 0 (c + P x j) ^ 2
      ∀ y, unit y →
        ∃ z w, unit z ∧ unit w ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * D z + (1-θ) * D w ≤ D y ∧
          (∑ j, max 0 (c + B y j) ^ 2) ≤ θ * A z + (1-θ) * A w


/- The infimum in the question is attained on the unit sphere, including
   for singular matrices. The argument does not require simplicity. -/
lemma unit_compact (ι : Type) [Fintype ι] :
    IsCompact {x : ι → ℝ | x ⬝ᵥ x = 1} := by
  have hcont : Continuous (fun x : ι → ℝ => x ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  apply (isCompact_Icc (a := fun _ : ι => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq hcont continuous_const)
  intro x hx
  change ∑ i, x i * x i = 1 at hx
  have h (i : ι) : x i * x i ≤ 1 :=
    (Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq hx
  exact ⟨fun i => by change -1 ≤ x i; nlinarith [h i],
    fun i => by change x i ≤ 1; nlinarith [h i]⟩

lemma unit_nonempty (ι : Type) [Fintype ι] [Nonempty ι] :
    {x : ι → ℝ | x ⬝ᵥ x = 1}.Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i 1, ?_⟩
  change Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i 1 = 1
  rw [dotProduct_single, Pi.single_eq_same, one_mul]

lemma continuous_expectation {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) :
    Continuous (fun x : ι → ℝ => x ⬝ᵥ A *ᵥ x) := by
  unfold Matrix.mulVec dotProduct
  fun_prop

lemma ground_state {ι : Type} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    (∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ lowestEigenvalue A = x ⬝ᵥ A *ᵥ x) ∧
      ∀ x : ι → ℝ, x ⬝ᵥ x = 1 → lowestEigenvalue A ≤ x ⬝ᵥ A *ᵥ x := by
  obtain ⟨x, hx, hm⟩ := (unit_compact ι).exists_isMinOn (unit_nonempty ι)
    (continuous_expectation A).continuousOn
  change x ⬝ᵥ x = 1 at hx
  have hx0 : x ≠ 0 := by
    intro hh
    rw [hh, zero_dotProduct] at hx
    exact zero_ne_one hx
  have he : lowestEigenvalue A = x ⬝ᵥ A *ᵥ x := by
    unfold lowestEigenvalue
    apply IsLeast.csInf_eq
    refine ⟨⟨x, hx0, by rw [hx, div_one]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hpos : 0 < y ⬝ᵥ y := by
      apply lt_of_le_of_ne
      · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      · exact Ne.symm (mt dotProduct_self_eq_zero.mp hy)
    let r := Real.sqrt (y ⬝ᵥ y)
    have hsq : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hpos.le
    have hinv : r⁻¹ * r⁻¹ = (y ⬝ᵥ y)⁻¹ := by rw [← mul_inv, ← sq, hsq]
    have hu : (r⁻¹ • y) ⬝ᵥ (r⁻¹ • y) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        hinv, inv_mul_cancel₀ hpos.ne']
    have hval : (r⁻¹ • y) ⬝ᵥ A *ᵥ (r⁻¹ • y) = (y ⬝ᵥ A *ᵥ y) / (y ⬝ᵥ y) := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hinv, div_eq_mul_inv, mul_comm]
    rw [← hval]
    exact hm (show r⁻¹ • y ∈ {z : ι → ℝ | z ⬝ᵥ z = 1} from hu)
  refine ⟨⟨x, hx, he⟩, ?_⟩
  intro y hy
  rw [he]
  exact hm (show y ∈ {z : ι → ℝ | z ⬝ᵥ z = 1} from hy)


/- Minimize each nonnegative hopping exactly, including the clipped case.
   The factor 4k clears the denominator uniformly across all sites. -/
lemma clipped_bound (k a b s : ℝ) (hk : 0 < k) (hs : 0 ≤ s) :
    4 * k ^ 2 * a ^ 2 - max 0 (2*k*a + b) ^ 2 ≤
      4*k * (k * (s-a)^2 - s*b) := by
  rcases le_total 0 (2*k*a+b) with h | h
  · rw [max_eq_right h]
    nlinarith only [sq_nonneg (2*k*s - (2*k*a+b))]
  · rw [max_eq_left h]
    nlinarith only [sq_nonneg (2*k*s), mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le hs) h]

lemma clipped_exact (k a b : ℝ) (hk : 0 < k) :
    let t := max 0 (2*k*a+b) / (2*k)
    4*k * (k * (t-a)^2 - t*b) = 4 * k ^ 2 * a ^ 2 - max 0 (2*k*a+b) ^ 2 := by
  dsimp only
  rcases le_total 0 (2*k*a+b) with h | h
  · rw [max_eq_right h]
    field_simp
    ring
  · rw [max_eq_left h, zero_div]
    ring

lemma parity_next {L : ℕ} (hL : L % 4 = 0) (j : Fin L) :
    (next (next j)).val % 2 = j.val % 2 := by
  have rot (i : Fin L) : (next i).val = i.val + 1 ∨
      ((next i).val = 0 ∧ i.val + 1 = L) := by
    change (i.val + 1) % L = i.val + 1 ∨ ((i.val + 1) % L = 0 ∧ i.val + 1 = L)
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · change i.val + 1 = L at h
      exact Or.inr ⟨by rw [h, Nat.mod_self], h⟩
  have h := rot j
  have h' := rot (next j)
  omega


/- Project the bond correlations onto the two parity classes. No factor
   from their cardinalities is lost: the inner product against every
   function of the projection is unchanged. -/
lemma fiber_moment {ι : Type} (s : Finset ι) (b m : ι → ℝ) (F : ℝ → ℝ)
    (hm : ∀ i ∈ s, m i = (∑ j ∈ s, b j) / (s.card : ℝ)) :
    ∑ i ∈ s, F (m i) * b i = ∑ i ∈ s, F (m i) * m i := by
  rcases s.eq_empty_or_nonempty with he | he
  · simp [he]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast he.card_pos.ne'
  let v := (∑ j ∈ s, b j) / (s.card : ℝ)
  calc
    _ = ∑ i ∈ s, F v * b i := Finset.sum_congr rfl fun i hi => by rw [hm i hi]
    _ = ∑ _ ∈ s, F v * v := by
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      dsimp [v]
      field_simp
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [hm i hi]

lemma parity_moment {L : ℕ} (b : Fin L → ℝ) (F : ℝ → ℝ) :
    let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
    let m := fun i => (∑ j ∈ S i, b j) / ((S i).card : ℝ)
    ∑ i, F (m i) * b i = ∑ i, F (m i) * m i := by
  intro S m
  let p (i : Fin L) := i.val % 2 = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i => F (m i) * b i),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i => F (m i) * m i)]
  congr 1
  · apply fiber_moment
    intro i hi
    have hi' : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
    have he : S i = Finset.univ.filter p := by simp only [S, p, hi']
    dsimp only [m]
    rw [he]
  · apply fiber_moment
    intro i hi
    have hi' : i.val % 2 ≠ 0 := (Finset.mem_filter.mp hi).2
    have he : S i = Finset.univ.filter (fun j => ¬p j) := by
      ext j
      simp only [S, p, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    dsimp only [m]
    rw [he]


lemma field_lower {L : ℕ} (U k a d : ℝ) (hk : 0 < k) (b s : Fin L → ℝ)
    (hs : ∀ j, 0 ≤ s j) :
    L * (4*k^2*a^2) - ((∑ j, max 0 (2*k*a + b j)^2) - 4*k*U*d) ≤
      4*k * ((-(∑ j, s j * b j) + U*d) + k * ∑ j, (s j - a)^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => clipped_bound k a (b j) (s j) hk (hs j)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  linarith only [h]

lemma field_exact {L : ℕ} (hL : L % 4 = 0) (U k a d : ℝ) (hk : 0 < k)
    (b : Fin L → ℝ) :
    let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
    let m := fun i => (∑ j ∈ S i, b j) / ((S i).card : ℝ)
    ∃ t : Fin L → ℝ, (∀ j, 0 ≤ t j) ∧ (∀ j, t (next (next j)) = t j) ∧
      4*k * ((-(∑ j, t j * b j) + U*d) + k * ∑ j, (t j - a)^2) =
        L * (4*k^2*a^2) - ((∑ j, max 0 (2*k*a + m j)^2) - 4*k*U*d) := by
  intro S m
  let f (v : ℝ) := max 0 (2*k*a+v) / (2*k)
  let t (i : Fin L) := f (m i)
  refine ⟨t, fun i => div_nonneg (le_max_left _ _) (by positivity), ?_, ?_⟩
  · intro j
    have h : S (next (next j)) = S j := by simp only [S, parity_next hL]
    dsimp only [t, m]
    rw [h]
  · have hproj : (∑ i, t i * b i) = ∑ i, t i * m i := parity_moment b f
    rw [hproj]
    have point (j : Fin L) :
        4*k * (k * (t j-a)^2 - t j * m j) = 4 * k ^ 2 * a ^ 2 - max 0 (2*k*a+m j) ^ 2 :=
      clipped_exact k a (m j) hk
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => point j)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
    linarith only [h]

lemma support_bound (c r u v d e f θ M : ℝ)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hd : θ * e + (1-θ) * f ≤ d) (hr : r ≤ θ * u + (1-θ) * v)
    (hu : u - c*e ≤ M) (hv : v - c*f ≤ M) :
    r - c*d ≤ M := by
  linarith only [mul_le_mul_of_nonneg_left hd hc, hr,
    mul_le_mul_of_nonneg_left hu hθ, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ')]


lemma hubbard_expectation {L : ℕ} (s : Fin L → ℝ) (U : ℝ) (x : State L → ℝ) :
    x ⬝ᵥ hubbard s U *ᵥ x =
      -(∑ j : Fin L, s j * ∑ σ : Fin 2,
        x ⬝ᵥ (create σ (next j) * annih σ j + create σ j * annih σ (next j)) *ᵥ x) +
      U * (x ⬝ᵥ (∑ j : Fin L, (number 0 j - (1 / 2 : ℝ) • 1) *
        (number 1 j - (1 / 2 : ℝ) • 1)) *ᵥ x) := by
  simp only [hubbard, add_mulVec, neg_mulVec, sum_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]

lemma repulsion_scale {L : ℕ} (s : Fin L → ℝ) (U : ℝ) (hU : 0 < U) (x : State L → ℝ) :
    U * (x ⬝ᵥ hubbard (fun j => s j / U) 1 *ᵥ x) = x ⬝ᵥ hubbard s U *ᵥ x := by
  rw [hubbard_expectation, hubbard_expectation, mul_add, one_mul, mul_neg, Finset.mul_sum]
  simp only [← mul_assoc, mul_div_cancel₀ _ hU.ne']


/- Pass to zero bonds by testing a fixed vector along s + ε. This keeps
   all spectral or spin assumptions away from disconnected rings. -/
lemma extend_to_boundary {L : ℕ} (U k a C : ℝ)
    (h : ∀ s : Fin L → ℝ, (∀ j, 0 < s j) →
      ∀ x : State L → ℝ, x ⬝ᵥ x = 1 →
        C ≤ x ⬝ᵥ hubbard s U *ᵥ x + k * ∑ j, (s j - a)^2)
    (s : Fin L → ℝ) (hs : ∀ j, 0 ≤ s j) : C ≤ energy U k a s := by
  obtain ⟨x, hx, he⟩ := (ground_state (hubbard s U)).1
  let f (ε : ℝ) := x ⬝ᵥ hubbard (fun j => s j + ε) U *ᵥ x + k * ∑ j, (s j + ε - a)^2
  have hc : Continuous f := by
    simp only [f, hubbard_expectation]
    fun_prop
  have sub : Set.Ioi (0 : ℝ) ⊆ {ε | C ≤ f ε} := by
    intro ε hε
    exact h (fun j => s j + ε) (fun j => add_pos_of_nonneg_of_pos (hs j) hε) x hx
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp only [closure_Ioi, Set.mem_Ici, le_refl]
  have hb : C ≤ f 0 := closure_minimal sub (isClosed_le continuous_const hc) h0
  simpa only [f, energy, he, add_zero] using hb


lemma alternating_max {L : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (B : (ι → ℝ) → Fin L → ℝ) (D : (ι → ℝ) → ℝ)
    (hB : ∀ j, Continuous fun x => B x j) (hD : Continuous D) (c u : ℝ) :
    let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
    let P := fun x i => (∑ j ∈ S i, B x j) / ((S i).card : ℝ)
    let A := fun x => ∑ j, max 0 (c + P x j) ^ 2
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ ∀ z, z ⬝ᵥ z = 1 → A z - u * D z ≤ A x - u * D x := by
  intro S P A
  have hP (j : Fin L) : Continuous fun x => P x j :=
    (continuous_finsetSum (S j) fun i _ => hB i).div_const _
  have hA : Continuous A := by
    dsimp only [A]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_const.max (continuous_const.add (hP i))).pow 2
  have hc : Continuous fun x => A x - u * D x := hA.sub (continuous_const.mul hD)
  obtain ⟨x, hx, hm⟩ := (unit_compact ι).exists_isMaxOn (unit_nonempty ι) hc.continuousOn
  exact ⟨x, hx, fun z hz => hm (show z ∈ {w : ι → ℝ | w ⬝ᵥ w = 1} from hz)⟩


/- Choose the alternating field once, before considering competitors.
   Its test state maximizes the projected score on the entire sphere.
   The H2 comparison at c = 2ka works in every support direction 4kU. -/
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation.main := by
  intro hfill hmix L hL h4 U k a hU hk ha
  let D := fun x : State L → ℝ =>
    x ⬝ᵥ (∑ j : Fin L, (number 0 j - (1 / 2 : ℝ) • 1) *
      (number 1 j - (1 / 2 : ℝ) • 1)) *ᵥ x
  let B := fun (x : State L → ℝ) (j : Fin L) =>
    ∑ σ : Fin 2, x ⬝ᵥ (create σ (next j) * annih σ j + create σ j * annih σ (next j)) *ᵥ x
  let S := fun i : Fin L => Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
  let P := fun x i => (∑ j ∈ S i, B x j) / ((S i).card : ℝ)
  let A := fun x => ∑ j, max 0 (2*k*a + P x j) ^ 2
  have hD : Continuous D := continuous_expectation _
  have hB (j : Fin L) : Continuous fun x => B x j := by
    dsimp only [B]
    exact continuous_finsetSum Finset.univ fun σ _ => continuous_expectation _
  have hform (s : Fin L → ℝ) (x : State L → ℝ) :
      x ⬝ᵥ hubbard s U *ᵥ x = -(∑ j, s j * B x j) + U * D x :=
    hubbard_expectation s U x
  obtain ⟨x, hx, hmax⟩ := alternating_max B D hB hD (2*k*a) (4*k*U)
  obtain ⟨t, ht, hper, hval⟩ := field_exact h4 U k a (D x) hk (B x)
  refine ⟨t, ht, hper, ?_⟩
  apply extend_to_boundary
  intro s hs v hv
  obtain ⟨y, hy, hbal, hcmp⟩ := hfill L hL h4 (fun j => s j / U) (fun j => div_pos (hs j) hU) v hv
  have henergy := mul_le_mul_of_nonneg_left hcmp hU.le
  rw [repulsion_scale s U hU y, repulsion_scale s U hU v] at henergy
  obtain ⟨z, w, hz, hw, θ, hθ, hθ', hd, hr⟩ := hmix L hL h4 (2*k*a) (by positivity) y ⟨hy, hbal⟩
  have hsupport : (∑ j, max 0 (2*k*a + B y j)^2) - 4*k*U * D y ≤ A x - 4*k*U * D x :=
    support_bound (4*k*U) _ (A z) (A w) (D y) (D z) (D w) θ _ (by positivity)
      hθ hθ' hd hr (hmax z hz.1) (hmax w hw.1)
  have htUpper := (ground_state (hubbard t U)).2 x hx
  refine le_trans (add_le_add_left htUpper _) (le_trans ?_ (add_le_add_left henergy _))
  rw [hform t x, hform s y]
  apply (mul_le_mul_iff_right₀ (show 0 < 4*k by positivity)).mp
  rw [hval]
  exact (sub_le_sub_left hsupport _).trans (field_lower U k a (D y) hk (B y) s (fun j => (hs j).le))

end OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1
