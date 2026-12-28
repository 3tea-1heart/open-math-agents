import OMAStatements.S_overcharged_atoms_have_no_bound_state

-- Reduction overcharged-atoms-have-no-bound-state.R1: Nam's Conjecture 7 (arXiv:2206.15393) on the
-- non-existence of eigenvalues (including embedded eigenvalues) for strongly overcharged atoms
-- H_{N,Z}, via Coulomb scaling/permutation symmetries, the Virial / Froese-Herbst negative-energy
-- theorem (H1), Lenzmann-Lewin's (2013) radial-weight |x|^3 commutator inequality (H2) combined
-- with an unconditional Lean proof of the N >= 4Z + 2 algebraic and measure-theoretic exclusion,
-- and the bounded-ratio negative-energy open core Z + C < N <= 4Z + 1 (H3).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION.
-- For the N-electron atomic Coulomb Hamiltonian H_{N,Z} = sum_i (-1/2 Delta_i - Z/|x_i|) +
-- sum_{i<j} 1/|x_i - x_j| on the antisymmetric subspace of L^2((R^3 x {up, down})^N), the known
-- theory of all eigenvalues (below and embedded in the essential spectrum) splits cleanly into:
-- 1. H1 (PROVED: Froese-Herbst 1982 / Virial Theorem): every eigenvalue E of H_{N,Z} (Z, N >= 1)
--    is strictly negative (E < 0).
-- 2. H2 (PROVED: Lenzmann-Lewin, Analysis & PDE 6, 2013) + UNCONDITIONAL GLUE: using the radial
--    weight f(x) = (1/3) sum_i |x_i|^3 and commutator generator A = (1/2) sum_i (|x_i| x_i . p_i +
--    p_i . |x_i| x_i), weighted 3D Hardy positivity gives i[T, A] >= 0, so every negative-energy
--    eigenfunction satisfies the non-positivity of the integrated Coulomb commutator (H2):
--      sum_s int ((sum_{i<j} < |x_i| x_i - |x_j| x_j, x_i - x_j > / |x_i - x_j|^3) - N Z) |psi|^2 <= 0.
--    In the glue below, we prove UNCONDITIONALLY:
--    * Exact inner-product identity:
--        < |x| x - |y| y, x - y > = ((|x| + |y|) / 2) * (|x - y|^2 + (|x| - |y|)^2),
--      yielding the sharp pointwise pair lower bound >= 1/2 for all x != y in R^3.
--    * Summing over all N(N-1)/2 pairs: the Coulomb commutator weight is >= N(N - 4Z - 1) / 4
--      everywhere off the collision hyperplanes {x_i = x_j}.
--    * Every collision hyperplane {x | x_i = x_j} (i != j) is a proper linear subspace of (R^3)^N,
--      hence has Lebesgue measure zero (Measure.addHaar_submodule).
--    * Any nonzero L^2 wave function has strictly positive total L^2 norm sum_s int |psi s|^2 > 0,
--      immediately closing ALL N >= 4Z + 2 from H1 + H2.
-- 3. H3 (EXACT OPEN CORE of Nam's Conjecture 7): there exists C > 0 such that for all Z >= 1 and
--    Z + C < N <= 4Z + 1, H_{N,Z} has no negative-energy eigenvalue E < 0.

namespace OMA.R_overcharged_atoms_have_no_bound_state_R1

open BigOperators MeasureTheory
open OMA.S_overcharged_atoms_have_no_bound_state hiding H1

/- ### Part 1: Coulomb potential symmetries and Lenzmann–Lewin inner-product algebra -/

private lemma potential_smul {N : ℕ} (Z c : ℝ) (hc : 0 < c) (x : Fin N → E3) :
    potential Z (fun i => c • x i) = c⁻¹ * potential Z x := by
  unfold potential
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    field_simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    · ring

private lemma lenzmann_lewin_pair_identity (x y : E3) :
    inner ℝ (‖x‖ • x - ‖y‖ • y) (x - y) =
      ((‖x‖ + ‖y‖) / 2) * (‖x - y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2) := by
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hlhs : inner ℝ (‖x‖ • x - ‖y‖ • y) (x - y) =
      ‖x‖ ^ 3 + ‖y‖ ^ 3 - (‖x‖ + ‖y‖) * inner ℝ x y := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [hlhs, hsub]
  ring

private lemma lenzmann_lewin_pair_ge_half {x y : E3} (hne : x ≠ y) :
    (1 / 2 : ℝ) ≤ inner ℝ (‖x‖ • x - ‖y‖ • y) (x - y) / ‖x - y‖ ^ 3 := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpos3 : 0 < ‖x - y‖ ^ 3 := pow_pos hpos 3
  rw [le_div_iff₀ hpos3, lenzmann_lewin_pair_identity]
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hsq : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  have h1 : ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2 := by linarith
  have h2 : (‖x - y‖ / 2) * ‖x - y‖ ^ 2 ≤ ((‖x‖ + ‖y‖) / 2) * (‖x - y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2) := by
    nlinarith [sq_nonneg ‖x - y‖]
  linarith

private lemma card_lt_pairs (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat : 2 * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℕ) else 0) = N * (N - 1) := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then (1 : ℕ) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℕ) else 0) + n := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (∑ j : Fin (n + 1), if Fin.last n < j then (1 : ℕ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hnot : ¬ Fin.last n < j := not_lt.mpr (Fin.le_last j)
          simp [hnot]
        rw [hlast, add_zero]
        have hinner : ∀ i : Fin n,
            (∑ j : Fin (n + 1), if i.castSucc < j then (1 : ℕ) else 0) =
            (∑ j : Fin n, if i < j then (1 : ℕ) else 0) + 1 := by
          intro i
          rw [Fin.sum_univ_castSucc]
          have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
          simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
        simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          mul_one]
      rw [hsplit, mul_add, ih]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  have hcast : (2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) =
      (N : ℝ) * ((N : ℝ) - 1) := by
    have h1 : ((2 * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℕ) else 0) : ℕ) : ℝ) =
        ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : ((∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℕ) else 0 : ℕ) : ℝ) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0 := by
      push_cast
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp
    cases N with
    | zero => simp
    | succ m =>
      rw [Nat.cast_mul, h2] at h1
      simp only [Nat.add_sub_cancel] at h1
      push_cast at h1 ⊢
      linarith
  linarith

private lemma lenzmann_lewin_commutator_lower_bound {N : ℕ} (Z : ℝ) {x : Fin N → E3}
    (hdist : ∀ i j : Fin N, i ≠ j → x i ≠ x j) :
    (N : ℝ) * ((N : ℝ) - 4 * Z - 1) / 4 ≤
      (∑ i : Fin N, ∑ j : Fin N, if i < j then
          inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0) - (N : ℝ) * Z := by
  have hsum : (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 / 2 : ℝ) else 0) ≤
      ∑ i : Fin N, ∑ j : Fin N, if i < j then
        inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
      else 0 := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    split_ifs with hij
    · exact lenzmann_lewin_pair_ge_half (hdist i j (ne_of_lt hij))
    · exact le_rfl
  have hhalf : (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  rw [hhalf, card_lt_pairs] at hsum
  linarith

/- ### Part 2: Measure-zero collision hyperplanes and strict positivity of `L²` norm -/

private lemma volume_collision_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume {x : Fin N → E3 | x i = x j} = 0 := by
  let L : (Fin N → E3) →ₗ[ℝ] E3 :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j
  have hset : {x : Fin N → E3 | x i = x j} = (LinearMap.ker L : Set (Fin N → E3)) := by
    ext x
    simp [L, LinearMap.mem_ker, sub_eq_zero]
  have hne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : dir i 0 ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have h0 : L (dir i 0) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      simp [L, dir, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    rw [h0] at hmem
    have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = (0 : ℝ) := by
      rw [hmem]; rfl
    simp at h1
  rw [hset]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hne_top

private lemma ae_pairwise_distinct (N : ℕ) :
    ∀ᵐ x : Fin N → E3 ∂volume, ∀ i j : Fin N, i ≠ j → x i ≠ x j := by
  have hpair : ∀ i j : Fin N, i ≠ j → ∀ᵐ x : Fin N → E3 ∂volume, x i ≠ x j := by
    intro i j hij
    rw [ae_iff]
    simpa [not_not] using volume_collision_eq_zero hij
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Filter.Eventually.of_forall (fun _ h => (h rfl).elim)
  · filter_upwards [hpair i j hij] with x hx _
    exact hx

private lemma integral_norm_sq_pos_of_not_ae_zero {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hmem : MemLp f 2) (hne : ¬ f =ᵐ[volume] 0) :
    0 < ∫ x : Fin N → E3, ‖f x‖ ^ 2 := by
  have hint : Integrable (fun x : Fin N → E3 => ‖f x‖ ^ 2) := hmem.norm.integrable_sq
  have hnn : 0 ≤ᵐ[volume] fun x : Fin N → E3 => ‖f x‖ ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg ‖f x‖)
  have hge : 0 ≤ ∫ x : Fin N → E3, ‖f x‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg ‖f x‖)
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    have hae0 : (fun x : Fin N → E3 => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
    apply hne
    filter_upwards [hae0] with x hx
    change ‖f x‖ ^ 2 = 0 at hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · exact hpos

/- ### Hypotheses H1, H2, and H3 -/

/-- **Negative energy of all eigenvalues (PROVED: Froese–Herbst 1982 / Virial Theorem).**
Every eigenvalue `E` of the atomic Coulomb Hamiltonian `H_{N,Z}` (with `Z >= 1`, `N >= 1`),
whether below or embedded in the continuous spectrum, is strictly negative (`E < 0`). -/
def H1 : Prop :=
  ∀ (Z N : ℕ), 1 ≤ Z → 1 ≤ N →
    ∀ (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ),
      IsEigenfunction (Z : ℝ) E ψ → E < 0

/-- **Lenzmann–Lewin radial-weight `|x|^3` commutator inequality (PROVED: Lenzmann–Lewin,
*Analysis & PDE* 6, 2013).** For every `Z >= 1`, `N >= 1`, `E < 0`, and eigenfunction `ψ` of
`H_{N,Z}`, the weighted 3D Hardy positivity of the kinetic commutator `i[T, A] >= 0` implies that
the integrated Coulomb potential commutator with radial weight `|x_i| x_i` is integrable and
non-positive. Combined with the unconditional algebraic lower bound `>= N(N - 4Z - 1)/4` proved in
the glue, this eliminates all eigenvalues for `N >= 4Z + 2`. -/
def H2 : Prop :=
  ∀ (Z N : ℕ), 1 ≤ Z → 1 ≤ N →
    ∀ (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ),
      E < 0 → IsEigenfunction (Z : ℝ) E ψ →
      (∀ s : Fin N → Fin 2, Integrable (fun x : Fin N → E3 =>
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then
            inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
          else 0) - (N : ℝ) * (Z : ℝ)) * ‖ψ s x‖ ^ 2)) ∧
      ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3,
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then
            inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
          else 0) - (N : ℝ) * (Z : ℝ)) * ‖ψ s x‖ ^ 2 ≤ 0

/-- **Bounded-ratio negative-energy core (EXACT OPEN CORE of Nam's Conjecture 7,
arXiv:2206.15393).** There exists an absolute constant `C > 0` (independent of `Z`) such that for
all integers `Z >= 1` and `Z + C < N <= 4Z + 1`, the atomic Hamiltonian `H_{N,Z}` has no negative
eigenvalue `E < 0` (below or embedded in the continuous spectrum). -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z N : ℕ, 1 ≤ Z → (Z : ℝ) + C < N → N ≤ 4 * Z + 1 →
    ∀ (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ),
      E < 0 → ¬ IsEigenfunction (Z : ℝ) E ψ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_overcharged_atoms_have_no_bound_state.main := by
  rintro h1 h2 ⟨C, hC_pos, h3⟩
  refine ⟨C, hC_pos, fun Z N hZ hNC E ψ heig => ?_⟩
  have hN1 : 1 ≤ N := by
    have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    have hNgt : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hNgt.le
  have hE : E < 0 := h1 Z N hZ hN1 E ψ heig
  by_cases hle : N ≤ 4 * Z + 1
  · exact h3 Z N hZ hNC hle E ψ hE heig
  · have hNge : 4 * Z + 2 ≤ N := by omega
    obtain ⟨hint_comm, hcomm_le⟩ := h2 Z N hZ hN1 E ψ hE heig
    rcases heig with ⟨⟨s₀, hs₀⟩, _, g, hmem, _, _, _⟩
    let c : ℝ := (N : ℝ) * ((N : ℝ) - 4 * (Z : ℝ) - 1) / 4
    have hc_pos : 0 < c := by
      have hN_cast : (4 * (Z : ℝ) + 2) ≤ (N : ℝ) := by exact_mod_cast hNge
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      dsimp [c]
      nlinarith
    have hsum_le : c * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) ≤
        ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3,
          ((∑ i : Fin N, ∑ j : Fin N, if i < j then
              inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
            else 0) - (N : ℝ) * (Z : ℝ)) * ‖ψ s x‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      rw [← integral_const_mul]
      apply integral_mono_ae ((hmem s).norm.integrable_sq.const_mul c) (hint_comm s)
      filter_upwards [ae_pairwise_distinct N] with x hdist
      exact mul_le_mul_of_nonneg_right
        (lenzmann_lewin_commutator_lower_bound (Z : ℝ) hdist) (sq_nonneg ‖ψ s x‖)
    have hnorm_pos : 0 < ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 := by
      have hs₀_pos : 0 < ∫ x : Fin N → E3, ‖ψ s₀ x‖ ^ 2 :=
        integral_norm_sq_pos_of_not_ae_zero (hmem s₀) hs₀
      have hother_nn : ∀ s ∈ (Finset.univ : Finset (Fin N → Fin 2)),
          0 ≤ ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 :=
        fun s _ => integral_nonneg (fun x => sq_nonneg ‖ψ s x‖)
      exact lt_of_lt_of_le hs₀_pos
        (Finset.single_le_sum hother_nn (Finset.mem_univ s₀))
    have hprod_pos : 0 < c * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) :=
      mul_pos hc_pos hnorm_pos
    linarith

end OMA.R_overcharged_atoms_have_no_bound_state_R1
